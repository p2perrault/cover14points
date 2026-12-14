import FourteenCover.OvlK
import FourteenCover.BBN
import FourteenCover.KSweepFO

/-!
# The overlap interface `OvlSpecN`

* `Ω̄ = ` (average of the K part) `+` (average of the M part);
* `ovlTot` over a range of apex angles bounds `Ω̄` below (`ovlM_sound`, `ovlK_sound`);
* `ovlGamma` is at most `ovlTot` of the sub-range containing the apex angle;
* `gammaRange` contains the apex angle (law of cosines);
* the apex angle is `±ψ`, `ψ = arccos c(‖v‖, ‖w‖, ‖w − v‖)`; the sign `−` reduces to `+` by conjugation.
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open CA CK
open FourteenCover.T64 (ang)

/-! ### The splitting of `Ω̄` -/

lemma intervalIntegrable_OKf (v w : ℂ) :
    IntervalIntegrable (fun α => OKf (rot α v) (rot α w)) volume 0 (2 * π) := by
  have e : (fun α => OKf (rot α v) (rot α w)) =
      fun α => ∫ θ, (fun α θ => D2 (rot α v) (rot α w) θ) α θ ∂(volume.restrict (Ico 0 (2 * π))) := by
    ext α; rw [OKf_eq]
  rw [e]
  have hm := ((measurable_D2_rot v w).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ico 0 (2 * π)))).measurable
  apply (intervalIntegrable_const (c := 3 * (2 * π))).mono_fun hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun α => ?_
  have hb := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Ico 0 (2 * π)) (C := 3)
    (f := fun θ => D2 (rot α v) (rot α w) θ) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (Filter.Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs] using abs_D2_le (rot α v) (rot α w) θ)
  rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)] at hb
  have hpos : (0 : ℝ) < 3 * (2 * π) := by positivity
  rw [Real.norm_eq_abs (3 * (2 * π)), abs_of_pos hpos]
  exact hb

lemma OKf_nonneg (x y : ℂ) : 0 ≤ OKf x y := by
  rw [OKf_eq]; exact setIntegral_nonneg measurableSet_Ico (fun θ _ => D2_nonneg x y θ)

/-- **The splitting of `Ω̄`.** -/
lemma Obar_split (v w : ℂ) : Obar v w =
    (2 * π)⁻¹ * (∫ α in (0 : ℝ)..(2 * π), OKf (rot α v) (rot α w)) +
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OMf (rot α v) (rot α w) := by
  unfold Obar
  have e : ∀ α, Omega (rot α v) (rot α w) = OKf (rot α v) (rot α w) + OMf (rot α v) (rot α w) := by
    intro α; unfold Omega ffun f2fun OKf OMf; ring
  have h2 : ∫ α in (0 : ℝ)..(2 * π), Omega (rot α v) (rot α w) =
      (∫ α in (0 : ℝ)..(2 * π), OKf (rot α v) (rot α w)) + ∫ α in (0 : ℝ)..(2 * π), OMf (rot α v) (rot α w) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_OKf v w) (intervalIntegrable_OMf v w)]
    exact intervalIntegral.integral_congr (fun α _ => e α)
  rw [h2]
  ring

lemma avgK_nonneg (v w : ℂ) : 0 ≤ (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OKf (rot α v) (rot α w) :=
  mul_nonneg (inv_nonneg.mpr (by positivity))
    (intervalIntegral.integral_nonneg (by positivity) (fun α _ => OKf_nonneg _ _))

/-! ### `ovlTot` over one range of apex angles -/

lemma ovlK_sideK_nonneg {a1 a2 b1 b2 step nlev ga gb : ℤ} (hs : 0 < step) :
    0 ≤ ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb := by
  rw [sideK_eq, sideK_eq, ovlK_map, list_range_sum]
  apply Finset.sum_nonneg
  intro q _
  have h1 : (karcOf a1 a2 step nlev q).len = step := rfl
  have h2 : (karcOf a1 a2 step nlev q).P = CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)) := rfl
  rw [h1, h2]
  have := price_nonnegZ (binOf ((q : ℤ) * step) ((q : ℤ) * step + step))
  have := le_max_left (0 : ℤ) (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
    ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev)
  positivity

lemma piLo_le : (piLo : ℝ) ≤ 10 ^ 15 * π := by
  have := Real.pi_gt_d20
  unfold piLo
  push_cast
  linarith

/-- The hypotheses on the two sides of an apex. -/
structure SidesOK (a1 a2 b1 b2 : ℤ) (v w : ℂ) : Prop where
  ha0 : 0 ≤ a1
  ha : a1 ≤ a2
  ha2 : a2 ≤ 2 ^ 40
  hb0 : 0 ≤ b1
  hb : b1 ≤ b2
  hb2 : b2 ≤ 2 ^ 40
  hv : v ≠ 0
  hv1 : sc a1 ≤ ‖v‖
  hv2 : ‖v‖ ≤ sc a2
  hw : w ≠ 0
  hw1 : sc b1 ≤ ‖w‖
  hw2 : ‖w‖ ≤ sc b2

lemma ovlTot_le_K {a1 a2 b1 b2 step nlev ga gb : ℤ} {v w : ℂ} (S : SidesOK a1 a2 b1 b2 v w)
    (hstep : step = 524288 ∨ step = 262144 ∨ step = 131072) (hnl : nlev = 12 ∨ nlev = 20 ∨ nlev = 40)
    (hg : ga ≤ gb) {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    (ovlTot (sideM a1 a2) (sideM b1 b2) (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb : ℝ) /
      ((nlev : ℝ) * G * G * 2 ^ 40 * 10 ^ 15) ≤ Obar v w := by
  have hM := ovlM_sound S.ha0 S.ha S.ha2 S.hb0 S.hb S.hb2 (norm_pos_iff.mpr S.hv) S.hv1 S.hv2
    (norm_pos_iff.mpr S.hw) S.hw1 S.hw2 hγ0 hγ1 hrv hrw
  have hK := ovlK_sound hstep hnl S.ha0 S.ha S.ha2 S.hb0 S.hb S.hb2 hg S.hv S.hv1 S.hv2 S.hw S.hw1 S.hw2
    hγ0 hγ1 hrv hrw
  have hs : 0 < step := by rcases hstep with rfl | rfl | rfl <;> norm_num
  have hn : (0 : ℝ) < nlev := by rcases hnl with rfl | rfl | rfl <;> norm_num
  have hK0 : (0 : ℝ) ≤ ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb := by
    exact_mod_cast ovlK_sideK_nonneg hs
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  have hpi := piLo_le
  rw [Obar_split]
  unfold ovlTot
  have e0 : ((ovlM (sideM a1 a2) (sideM b1 b2) ga gb * nlev * G * 1000000000000000 +
      12 * piLo * ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb : ℤ) : ℝ) =
      (ovlM (sideM a1 a2) (sideM b1 b2) ga gb : ℝ) * nlev * G * 10 ^ 15 +
        12 * (piLo : ℝ) * (ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb : ℝ) := by
    push_cast; ring
  rw [e0]
  generalize (ovlM (sideM a1 a2) (sideM b1 b2) ga gb : ℝ) = M at hM ⊢
  generalize (ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb : ℝ) = K at hK hK0 ⊢
  have e : (M * nlev * G * 10 ^ 15 + 12 * piLo * K) / ((nlev : ℝ) * G * G * 2 ^ 40 * 10 ^ 15) =
      M / (G * 2 ^ 40) + 12 * ((piLo : ℝ) / 10 ^ 15) * K / ((G : ℝ) * G * nlev * 2 ^ 40) := by
    field_simp; ring
  rw [e]
  have h2 : 12 * ((piLo : ℝ) / 10 ^ 15) * K / ((G : ℝ) * G * nlev * 2 ^ 40) ≤
      12 * π * K / ((G : ℝ) * G * nlev * 2 ^ 40) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hK0
    have : (piLo : ℝ) / 10 ^ 15 ≤ π := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  linarith

lemma ovlTot_le {e : ℤ × ℤ} (he : e ∈ engines) {a1 a2 b1 b2 ga gb : ℤ} {v w : ℂ}
    (S : SidesOK a1 a2 b1 b2 v w) (hg : ga ≤ gb) {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    (ovlTot (sideM a1 a2) (sideM b1 b2) (if e.1 ≤ 0 then [] else sideK a1 a2 e.1 e.2)
      (if e.1 ≤ 0 then [] else sideK b1 b2 e.1 e.2) e.2 ga gb : ℝ) /
      ((e.2 : ℝ) * G * G * 2 ^ 40 * 10 ^ 15) ≤ Obar v w := by
  simp only [engines, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp only [le_refl, ite_true]
    have hM := ovlM_sound S.ha0 S.ha S.ha2 S.hb0 S.hb S.hb2 (norm_pos_iff.mpr S.hv) S.hv1 S.hv2
      (norm_pos_iff.mpr S.hw) S.hw1 S.hw2 hγ0 hγ1 hrv hrw
    have hK := avgK_nonneg v w
    have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
    rw [Obar_split]
    unfold ovlTot
    rw [ovlK_nil]
    have e0 : ((ovlM (sideM a1 a2) (sideM b1 b2) ga gb * 1 * G * 1000000000000000 + 12 * piLo * 0 : ℤ) : ℝ) /
        (((1 : ℤ) : ℝ) * G * G * 2 ^ 40 * 10 ^ 15) = (ovlM (sideM a1 a2) (sideM b1 b2) ga gb : ℝ) / (G * 2 ^ 40) := by
      push_cast; field_simp; ring
    rw [e0]
    linarith
  · exact ovlTot_le_K S (Or.inl rfl) (Or.inl rfl) hg hγ0 hγ1 hrv hrw
  · exact ovlTot_le_K S (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hg hγ0 hγ1 hrv hrw
  · exact ovlTot_le_K S (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) hg hγ0 hγ1 hrv hrw

end FourteenCover
