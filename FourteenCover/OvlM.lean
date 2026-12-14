import FourteenCover.OvlSym
import FourteenCover.KPart

/-!
# The M part of the overlap: soundness of `ovlM`

`M(x) + M(y) − M₂(x, y)` is the weight of the test points covered by both `x` and `y`. Its rotation
average is a sum over the representatives of the rotation classes of the test points; for each,
the rotations covering it by both points contain the rotations in the arcs computed by `sideM`.
-/

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

open CA

/-! ### Arc lists: complements and endpoints, for all reals -/

lemma ends_periodic (L : ArcL) (g : ℝ) (j : ℤ) : g + j * G ∈ ends L ↔ g ∈ ends L := by
  constructor
  · rintro ⟨p, hp, k, h⟩
    exact ⟨p, hp, j + k, by push_cast; rcases h with h | h <;> [left; right] <;> linarith⟩
  · rintro ⟨p, hp, k, h⟩
    exact ⟨p, hp, k - j, by push_cast; rcases h with h | h <;> [left; right] <;> linarith⟩

/-- A point of the closed gaps that is not an endpoint is outside the arcs. -/
lemma not_setC_of_compl {O : ArcL} (hO : Merged O) {g : ℝ} (h1 : g ∈ setC (compl O)) (h2 : g ∉ ends O) :
    g ∉ setC O := by
  intro h3
  obtain ⟨j, hj⟩ := exists_red g
  exact h2 ((ends_periodic O g j).mp (compl_disj hO hj ((setC_periodic _ g j).mpr h1)
    ((setC_periodic _ g j).mpr h3)))

/-- A point outside the arcs is in the closed gaps. -/
lemma compl_of_not_setC {O : ArcL} (hO : Merged O) {g : ℝ} (h : g ∉ setC O) : g ∈ setC (compl O) := by
  obtain ⟨j, hj⟩ := exists_red g
  exact (setC_periodic _ g j).mp (compl_cover hO hj (fun h' => h ((setC_periodic O g j).mp h')))

lemma countable_gridOf_preimage {C : Set ℝ} (hC : C.Countable) (φ γ : ℝ) :
    {α : ℝ | gridOf (α + φ) + γ ∈ C}.Countable := by
  have hinj : Function.Injective fun α : ℝ => gridOf (α + φ) + γ := by
    intro a b h
    simp only [gridOf_eq] at h
    have hc : (0 : ℝ) < 754974720 / π := by positivity
    have : (754974720 / π) * (a - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hc.ne'
    · linarith
  exact hC.preimage hinj

/-! ### The M part of `Ω` -/

/-- The M part of the overlap. -/
def OMf (x y : ℂ) : ℝ := Mfun x + Mfun y - M2fun x y

lemma OMf_eq (x y : ℂ) : OMf x y = ∑ i : TY, if CovY i x ∧ CovY i y then wY i else 0 := by
  unfold OMf Mfun M2fun
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : CovY i x <;> by_cases h2 : CovY i y <;> simp [h1, h2]

/-- The rotations covering `y` by both `v` and `w`. -/
def J2 (v w y : ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..(2 * π), {α : ℝ | CovP y (rot α v) ∧ CovP y (rot α w)}.indicator 1 α

lemma measurableSet_CovP_rot (y v : ℂ) : MeasurableSet {α : ℝ | CovP y (rot α v)} := by
  have hc : Continuous fun α : ℝ => torusDist (rot α v) y := (continuous_torusDist y).comp (continuous_rot v)
  have : {α : ℝ | CovP y (rot α v)} = {α : ℝ | 1 < torusDist (rot α v) y} := by
    ext α; simp only [CovP, mem_setOf_eq, torusDist_comm]
  rw [this]
  exact measurableSet_lt measurable_const hc.measurable

lemma measurableSet_J2 (v w y : ℂ) :
    MeasurableSet {α : ℝ | CovP y (rot α v) ∧ CovP y (rot α w)} :=
  (measurableSet_CovP_rot y v).inter (measurableSet_CovP_rot y w)

lemma J2_nonneg (v w y : ℂ) : 0 ≤ J2 v w y := by
  unfold J2
  apply intervalIntegral.integral_nonneg (by positivity)
  intro α _
  by_cases h : α ∈ {α : ℝ | CovP y (rot α v) ∧ CovP y (rot α w)} <;> simp [h]

lemma CovP_rot_left (y x : ℂ) : CovP (rot (π / 3) y) x ↔ CovP y (rot (-(π / 3)) x) := by
  unfold CovP; rw [torusDist_rot_left]

lemma indicator_congr_mem2 {S T : Set ℝ} {a b : ℝ} (h : a ∈ S ↔ b ∈ T) :
    S.indicator (1 : ℝ → ℝ) a = T.indicator 1 b := by
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha, indicator_of_mem (h.mp ha)]; rfl
  · rw [indicator_of_not_mem ha, indicator_of_not_mem (fun hb => ha (h.mpr hb))]

lemma J2_rot (v w y : ℂ) : J2 v w (rot (π / 3) y) = J2 v w y := by
  unfold J2
  set f : ℝ → ℝ := fun α => {α : ℝ | CovP y (rot α v) ∧ CovP y (rot α w)}.indicator 1 α with hf
  have hper : Function.Periodic f (2 * π) := by
    intro α
    have h1 := rot_periodic v α
    have h2 := rot_periodic w α
    simp only at h1 h2
    simp only [hf]
    exact indicator_congr_mem2 (by simp only [mem_setOf_eq, h1, h2])
  have h : ∀ α : ℝ, {α : ℝ | CovP (rot (π / 3) y) (rot α v) ∧ CovP (rot (π / 3) y) (rot α w)}.indicator 1 α
      = f (α + -(π / 3)) := by
    intro α
    simp only [hf]
    refine indicator_congr_mem2 ?_
    simp only [mem_setOf_eq]
    rw [CovP_rot_left, CovP_rot_left, rot_rot, rot_rot, show -(π / 3) + α = α + -(π / 3) by ring]
  simp_rw [h]
  exact integral_periodic_shift hper _

lemma intervalIntegrable_covTerm (v w : ℂ) (i : TY) : IntervalIntegrable (fun α : ℝ =>
    (if CovY i (rot α v) ∧ CovY i (rot α w) then wY i else 0)) volume 0 (2 * π) := by
  apply (intervalIntegrable_const (c := wY i)).mono_fun
  · exact (Measurable.ite (measurableSet_J2 v w (yPt i)) measurable_const
      measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α => by
      have := wY_nonneg i
      dsimp only
      split_ifs <;> simp [abs_of_nonneg this, this]

lemma intervalIntegrable_OMf (v w : ℂ) :
    IntervalIntegrable (fun α => OMf (rot α v) (rot α w)) volume 0 (2 * π) := by
  have h := IntervalIntegrable.sum (Finset.univ : Finset TY) (fun i _ => intervalIntegrable_covTerm v w i)
  refine h.congr (Filter.Eventually.of_forall fun α => ?_)
  simp only [Finset.sum_apply]
  rw [OMf_eq]

/-- **The average of the M part as a sum over the representatives.** -/
lemma avg_OMf_eq (v w : ℂ) :
    (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OMf (rot α v) (rot α w) =
      (2 * π)⁻¹ * (6 * (reps.map fun t => ((t.2.2 : ℝ) / 2 ^ 40) * J2 v w (tpt t)).sum) := by
  congr 1
  have hint := intervalIntegrable_covTerm v w
  simp_rw [OMf_eq]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hint i)]
  have hterm : ∀ i : TY, ∫ α in (0 : ℝ)..(2 * π),
      (if CovY i (rot α v) ∧ CovY i (rot α w) then wY i else 0) =
      (fun t : ℤ × ℤ × ℕ => ((t.2.2 : ℝ) / 2 ^ 40) * J2 v w (tpt t)) (testData.get i) := by
    intro i
    simp only
    rw [← wY_eq, ← yPt_eq]
    unfold J2
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext α
    simp only [indicator, mem_setOf_eq, CovP, CovY, Pi.one_apply]
    split_ifs <;> simp
  simp_rw [hterm, List.get_eq_getElem]
  rw [Fin.sum_univ_get' testData (fun t => ((t.2.2 : ℝ) / 2 ^ 40) * J2 v w (tpt t))]
  unfold reps
  exact sum_blocks _ (fun t => by simp only [tpt_rotk, J2_rot]; rfl) testData testData_blocks

/-! ### The arcs of one representative -/

/-- The outer list of the family of the representative `t` for the radii `[r1, r2]`. -/
def outerM (r1 r2 : ℤ) (t : ℤ × ℤ × ℕ) : Option ArcL :=
  (family r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1 (tpBox t.1 t.2.1).2.2.1
    (tpBox t.1 t.2.1).2.2.2 SC SC false true none).outer

lemma sideM_eq (r1 r2 : ℤ) : sideM r1 r2 = reps.map fun t => ((t.2.2 : ℤ), (outerM r1 r2 t).map compl) := rfl

lemma covP_of_out {y x : ℂ} (h : ∀ m n : ℤ, 1 < ‖x - (y + latticePt m n)‖) : CovP y x := by
  obtain ⟨m, n, e⟩ := exists_torusDist_eq y x
  unfold CovP
  rw [e]
  have := h (-m) (-n)
  have e2 : x - (y + latticePt (-m) (-n)) = -(y - x - latticePt m n) := by
    rw [← latticePt_neg]; ring
  rwa [e2, norm_neg] at this

/-- Outside the outer arcs, a point of the circle covers the representative. -/
lemma outerM_spec {r1 r2 : ℤ} (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 ≤ 2 ^ 40) {t : ℤ × ℤ × ℕ}
    (ht : t ∈ reps) {O : ArcL} (hO : outerM r1 r2 t = some O) :
    Merged O ∧ ∀ g : ℝ, g ∉ setC O → ∀ r : ℝ, 0 < r → sc r1 ≤ r → r ≤ sc r2 → CovP (tpt t) (ptR r g) := by
  obtain ⟨s1, s2⟩ := reps_small ht
  obtain ⟨b0, b1, b2, b3, bx, by'⟩ := tpBox_bounds s1 s2
  obtain ⟨c0, c1, c2, c3⟩ := tpBox_spec t
  have hSC : (0 : ℤ) < SC := SC_posZ
  have hs := (family_spec (wi := false) (wo := true) (dir := none) h0 h12 h2 hSC.le le_rfl
    (by rw [SC_eq]; norm_num) b0 b1 b2 b3 bx by' (fun _ _ h => by simp at h) (fun h => by simp at h)
    (fun _ => hSC)).2 rfl O hO
  refine ⟨hs.1, fun g hg r hr hr1 hr2 => ?_⟩
  have hF : FAdm r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1 (tpBox t.1 t.2.1).2.2.1
      (tpBox t.1 t.2.1).2.2.2 SC SC none r (tpt t) 1 :=
    ⟨⟨hr, hr1, hr2, c0, c1, c2, c3, zero_le_one, by unfold sc; rw [div_self SC_pos.ne'],
      by unfold sc; rw [div_self SC_pos.ne']⟩, fun _ _ h => by simp at h⟩
  exact covP_of_out fun m n => hs.2 g hg m n r (tpt t) 1 hF

/-- **Lower bound of one representative.** -/
theorem J2_ge {a1 a2 b1 b2 : ℤ} (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (ha2 : a2 ≤ 2 ^ 40)
    (hb0 : 0 ≤ b1) (hb : b1 ≤ b2) (hb2 : b2 ≤ 2 ^ 40) {t : ℤ × ℤ × ℕ} (ht : t ∈ reps)
    {O1 O2 : ArcL} (hO1 : outerM a1 a2 t = some O1) (hO2 : outerM b1 b2 t = some O2)
    {v w : ℂ} (hv : 0 < ‖v‖) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : 0 < ‖w‖) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {ga gb : ℤ} {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    (2 * π / G) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ) ≤ J2 v w (tpt t) := by
  obtain ⟨m1, s1⟩ := outerM_spec ha0 ha ha2 ht hO1
  obtain ⟨m2, s2⟩ := outerM_spec hb0 hb hb2 ht hO2
  have mc1 := compl_merged m1
  have msh := shiftL_merged (compl O2) ga gb false
  rw [← volume_inter mc1 msh]
  unfold J2
  refine le_integral_event (measurableSet_J2 v w (tpt t)) _
    ((measurableSet_setC _).inter (measurableSet_setC _))
    (fun x => by
      simp only [mem_inter_iff]
      rw [show x + (G : ℝ) = x + ((1 : ℤ) : ℝ) * G by simp, setC_periodic, setC_periodic])
    ({α : ℝ | gridOf (α + φ) + 0 ∈ ends O1} ∪ {α : ℝ | gridOf (α + φ) + γ ∈ ends O2})
    ((countable_gridOf_preimage (ends_countable O1) φ 0).union
      (countable_gridOf_preimage (ends_countable O2) φ γ)) φ ?_
  intro α hS hN
  simp only [mem_union, mem_setOf_eq, add_zero, not_or] at hN
  obtain ⟨hS1, hS2⟩ := hS
  refine ⟨?_, ?_⟩
  · rw [hrv]
    exact s1 _ (not_setC_of_compl m1 hS1 hN.1) ‖v‖ hv hv1 hv2
  · rw [hrw]
    have h3 := shiftL_shrink hS2 hγ0 hγ1
    exact s2 _ (not_setC_of_compl m2 h3 hN.2) ‖w‖ hw hw1 hw2

/-! ### Assembly of the M part -/

/-- One term of `ovlM`. -/
def ovlTermM (ga gb : ℤ) (a b : ℤ × Option ArcL) : ℤ :=
  match a.2, b.2 with
  | some n1, some n2 => 6 * a.1 * interM n1 (shiftL n2 ga gb false)
  | _, _ => 0

lemma ovlM_map {β : Type*} (F1 F2 : β → ℤ × Option ArcL) (ga gb : ℤ) : ∀ l : List β,
    ovlM (l.map F1) (l.map F2) ga gb = (l.map fun t => ovlTermM ga gb (F1 t) (F2 t)).sum
  | [] => by simp [ovlM]
  | t :: l => by
    have ih := ovlM_map F1 F2 ga gb l
    simp only [List.map_cons, List.sum_cons]
    rcases h1 : F1 t with ⟨w1, _ | n1⟩ <;> rcases h2 : F2 t with ⟨w2, _ | n2⟩ <;>
      simp [ovlM, ovlTermM, ih]

lemma list_sum_le_of_le {β : Type*} (l : List β) (f g : β → ℝ) (h : ∀ t ∈ l, f t ≤ g t) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

/-- **Soundness of the M part of the overlap.** -/
theorem ovlM_sound {a1 a2 b1 b2 : ℤ} (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (ha2 : a2 ≤ 2 ^ 40)
    (hb0 : 0 ≤ b1) (hb : b1 ≤ b2) (hb2 : b2 ≤ 2 ^ 40)
    {v w : ℂ} (hv : 0 < ‖v‖) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : 0 < ‖w‖) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {ga gb : ℤ} {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    (ovlM (sideM a1 a2) (sideM b1 b2) ga gb : ℝ) / (G * 2 ^ 40) ≤
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OMf (rot α v) (rot α w) := by
  rw [avg_OMf_eq, sideM_eq, sideM_eq, ovlM_map]
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  have hpi := Real.pi_pos
  rw [Int.cast_list_sum, List.map_map, list_sum_div, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro t ht
  simp only [Function.comp_apply]
  have hJ0 := J2_nonneg v w (tpt t)
  have hw0 : (0 : ℝ) ≤ (t.2.2 : ℝ) := by positivity
  unfold ovlTermM
  simp only
  rcases h1 : outerM a1 a2 t with _ | O1 <;> rcases h2 : outerM b1 b2 t with _ | O2
  · simp only [Option.map_none', Int.cast_zero, zero_div]; positivity
  · simp only [Option.map_none', Option.map_some', Int.cast_zero, zero_div]; positivity
  · simp only [Option.map_none', Option.map_some', Int.cast_zero, zero_div]; positivity
  · simp only [Option.map_some']
    have hJ := J2_ge ha0 ha ha2 hb0 hb hb2 ht h1 h2 hv hv1 hv2 hw hw1 hw2 hγ0 hγ1 hrv hrw
    push_cast
    calc (6 * (t.2.2 : ℝ) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ)) / (G * 2 ^ 40)
        = (2 * π)⁻¹ * (6 * ((t.2.2 : ℝ) / 2 ^ 40 *
            ((2 * π / G) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ)))) := by
          field_simp; ring
      _ ≤ (2 * π)⁻¹ * (6 * ((t.2.2 : ℝ) / 2 ^ 40 * J2 v w (tpt t))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hJ (div_nonneg hw0 (by norm_num))

end FourteenCover
