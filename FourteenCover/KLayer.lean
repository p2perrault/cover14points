import FourteenCover.KPart

/-!
# The layer cake bound of the K integrand
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Real ENNReal

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-- `#{i < J : i + 1 ≤ y} ≤ y`. -/
lemma count_le (y : ℝ) (hy : 0 ≤ y) : ∀ J : ℕ,
    ∑ i ∈ range J, (if ((i : ℝ) + 1 ≤ y) then (1 : ℝ) else 0) ≤ y ∧
    ∑ i ∈ range J, (if ((i : ℝ) + 1 ≤ y) then (1 : ℝ) else 0) ≤ J
  | 0 => by simp [hy]
  | J + 1 => by
    obtain ⟨ih1, ih2⟩ := count_le y hy J
    rw [sum_range_succ]
    split_ifs with h
    · constructor <;> push_cast <;> linarith
    · constructor <;> push_cast <;> linarith

/-- **Layer cake.** -/
lemma layer_cake (p Φ : ℝ) (hp : 0 ≤ p) (hΦ : 0 ≤ Φ) (nlev : ℕ) (hn : 0 < nlev) (J : ℕ) (hJ : J ≤ nlev)
    (a : ℕ → ℝ) (ha : ∀ i < J, a i = 0 ∨ (a i = 1 ∧ p * ((i : ℝ) + 1) / nlev ≤ Φ)) :
    max (p - Φ) 0 ≤ (p / nlev) * (nlev - ∑ i ∈ range J, a i) := by
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  have hsum1 : ∑ i ∈ range J, a i ≤ J := by
    calc ∑ i ∈ range J, a i ≤ ∑ i ∈ range J, (1 : ℝ) := by
          apply sum_le_sum; intro i hi
          rcases ha i (mem_range.mp hi) with h | ⟨h, _⟩ <;> rw [h] <;> norm_num
      _ = J := by simp
  have hsum0 : 0 ≤ ∑ i ∈ range J, a i := by
    apply sum_nonneg; intro i hi
    rcases ha i (mem_range.mp hi) with h | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hJ' : (J : ℝ) ≤ nlev := by exact_mod_cast hJ
  -- `(p / nlev) Σ a ≤ Φ`
  have hkey : (p / nlev) * ∑ i ∈ range J, a i ≤ Φ := by
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · rw [← hp0]; simp [hΦ]
    · set y := Φ * nlev / p with hy
      have hy0 : 0 ≤ y := by positivity
      have hle : ∑ i ∈ range J, a i ≤ ∑ i ∈ range J, (if ((i : ℝ) + 1 ≤ y) then (1 : ℝ) else 0) := by
        apply sum_le_sum; intro i hi
        rcases ha i (mem_range.mp hi) with h | ⟨h, h2⟩
        · rw [h]; split_ifs <;> norm_num
        · rw [h, if_pos]
          rw [hy, le_div_iff₀ hp0]
          rw [div_le_iff₀ hn'] at h2
          linarith
      have := (count_le y hy0 J).1
      calc (p / nlev) * ∑ i ∈ range J, a i ≤ (p / nlev) * y :=
            mul_le_mul_of_nonneg_left (hle.trans this) (by positivity)
        _ = Φ := by rw [hy]; field_simp; ring
  have hpos : 0 ≤ (p / nlev) * (nlev - ∑ i ∈ range J, a i) :=
    mul_nonneg (by positivity) (by linarith)
  have e : (p / nlev) * (nlev - ∑ i ∈ range J, a i) = p - (p / nlev) * ∑ i ∈ range J, a i := by
    field_simp; ring
  rw [e] at hpos ⊢
  exact max_le (by linarith) hpos

/-! ### `PhiF` on the levels -/

lemma PhiF_ge_level {θ : ℝ} {ρ : ℝ≥0∞} {t : ℝ} (ht : 1 ≤ t) (hρ : ENNReal.ofReal t < ρ)
    (hh : t ≤ hexR θ) : (t ^ 2 - 1) / 2 ≤ PhiF θ ρ := by
  unfold PhiF
  have hm : ENNReal.ofReal t ≤ min ρ (ENNReal.ofReal (hexR θ)) :=
    le_min hρ.le (ENNReal.ofReal_le_ofReal hh)
  have hfin : min ρ (ENNReal.ofReal (hexR θ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have h1 : t ≤ (min ρ (ENNReal.ofReal (hexR θ))).toReal := by
    rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ t)]
    exact ENNReal.toReal_mono hfin hm
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_max_of_le_left
  have : t ^ 2 ≤ (min ρ (ENNReal.ofReal (hexR θ))).toReal ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  linarith

lemma PhiF_nonneg' (θ : ℝ) (ρ : ℝ≥0∞) : 0 ≤ PhiF θ ρ := by
  unfold PhiF; exact div_nonneg (le_max_right _ _) (by norm_num)

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### The levels of `singleKArc` -/

def kLo (P j nlev : ℤ) : ℤ := isqrtLoZ (t2lo P j nlev)
def kHi (P j nlev : ℤ) : ℤ := isqrtHiZ (t2hi P j nlev)
def kMo (r1 r2 P nlev k0 k1 j : ℤ) : ℤ :=
  outerMeas (family r1 r2 (thetaBox k0 k1 (kLo P j nlev) (kHi P j nlev)).1
    (thetaBox k0 k1 (kLo P j nlev) (kHi P j nlev)).2.1 (thetaBox k0 k1 (kLo P j nlev) (kHi P j nlev)).2.2.1
    (thetaBox k0 k1 (kLo P j nlev) (kHi P j nlev)).2.2.2 (kLo P j nlev) (kHi P j nlev) false true (some (k0, k1)))

lemma go_spec (r1 r2 P nlev k0 k1 ch0 : ℤ) : ∀ (n : ℕ) (j acc : ℤ), ∃ J ≤ n,
    singleKArc.go r1 r2 P nlev k0 k1 ch0 j n acc =
      acc + ∑ i ∈ Finset.range J, (G - kMo r1 r2 P nlev k0 k1 (j + i)) ∧
    ∀ i < J, kHi P (j + i) nlev * ch0 ≤ SC * SC
  | 0, j, acc => ⟨0, le_rfl, by simp [singleKArc.go], fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, j, acc => by
    rw [singleKArc.go]
    simp only
    by_cases h : SC * SC < isqrtHiZ (t2hi P j nlev) * ch0
    · rw [if_pos h]
      exact ⟨0, Nat.zero_le _, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [if_neg h]
      obtain ⟨J, hJ, e, hv⟩ := go_spec r1 r2 P nlev k0 k1 ch0 n (j + 1)
        (acc + (G - outerMeas (family r1 r2 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.2.1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.2.2 (isqrtLoZ (t2lo P j nlev)) (isqrtHiZ (t2hi P j nlev))
          false true (some (k0, k1)))))
      refine ⟨J + 1, by omega, ?_, ?_⟩
      · change singleKArc.go r1 r2 P nlev k0 k1 ch0 (j + 1) n (acc + (G - kMo r1 r2 P nlev k0 k1 j)) = _
        have e3 : outerMeas (family r1 r2 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.2.1 (thetaBox k0 k1 (isqrtLoZ (t2lo P j nlev))
          (isqrtHiZ (t2hi P j nlev))).2.2.2 (isqrtLoZ (t2lo P j nlev)) (isqrtHiZ (t2hi P j nlev))
          false true (some (k0, k1))) = kMo r1 r2 P nlev k0 k1 j := rfl
        rw [e3] at e
        rw [e, Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero]
        have : ∀ i : ℕ, (j + 1 + (i : ℤ)) = j + ((i + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
        simp only [this]
        ring
      · intro i hi
        rcases i with _ | i
        · simp only [Nat.cast_zero, add_zero]; push_neg at h; exact h
        · have := hv i (by omega)
          rwa [show j + 1 + (i : ℤ) = j + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-- The real level `t_j = √(1 + 2 p j / nlev)`, `p = P / 2⁴⁰`. -/
def tLev (P j nlev : ℤ) : ℝ := Real.sqrt (1 + 2 * ((P : ℝ) / 2 ^ 40) * j / nlev)

lemma tLev_bounds {P j nlev : ℤ} (hP : 0 ≤ P) (hj : 0 ≤ j) (hn : 0 < nlev) :
    sc (kLo P j nlev) ≤ tLev P j nlev ∧ tLev P j nlev ≤ sc (kHi P j nlev) ∧ 1 ≤ tLev P j nlev ∧
    tLev P j nlev ^ 2 = 1 + 2 * ((P : ℝ) / 2 ^ 40) * j / nlev := by
  have hS := SC_pos
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  set X : ℝ := 1 + 2 * ((P : ℝ) / 2 ^ 40) * j / nlev with hX
  have hT : (0 : ℝ) ≤ 2 * ((P : ℝ) / 2 ^ 40) * j / nlev := by
    have : (0 : ℝ) ≤ P := by exact_mod_cast hP
    have : (0 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have eX : (2 : ℝ) ^ 60 * X = 1152921504606846976 + 2 * P * j * 1048576 / nlev := by
    rw [hX]; field_simp; ring
  have hlo : ((t2lo P j nlev : ℤ) : ℝ) ≤ 2 ^ 60 * X := by
    unfold t2lo; rw [eX]; push_cast
    have := ediv_le (2 * P * j * 1048576) nlev hn
    push_cast at this; linarith
  have hhi : 2 ^ 60 * X ≤ ((t2hi P j nlev : ℤ) : ℝ) := by
    unfold t2hi; rw [eX]; push_cast
    have := cdivZ_ge (2 * P * j * 1048576) nlev hn
    push_cast at this; linarith
  have hlo0 : (0 : ℝ) ≤ (t2lo P j nlev : ℤ) := by
    have : 0 ≤ (2 * P * j * 1048576) / nlev := Int.ediv_nonneg (by positivity) hn.le
    have h : (0 : ℤ) ≤ t2lo P j nlev := by unfold t2lo; omega
    exact_mod_cast h
  have hsq : Real.sqrt ((2 : ℝ) ^ 60 * X) = SC * Real.sqrt X := by
    rw [Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 60 = (SC : ℝ) ^ 2 by rw [SC_eq]; norm_num,
      Real.sqrt_sq hS.le]
  refine ⟨?_, ?_, Real.one_le_sqrt.mpr hX1, Real.sq_sqrt (by linarith)⟩
  · unfold kLo sc tLev
    rw [div_le_iff₀ hS, mul_comm, ← hX, ← hsq]
    refine (isqrtLoZ_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
    push_cast
    exact max_le hlo (by positivity)
  · unfold kHi sc tLev
    rw [le_div_iff₀ hS, mul_comm, ← hX, ← hsq]
    exact (Real.sqrt_le_sqrt hhi).trans (sqrt_le_isqrtHiZ _)

lemma foldAngle_small {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 6) : foldAngle θ = θ := by
  rw [foldAngle_eq_of_near θ 0 (by simp [abs_of_nonneg h0, h1])]
  simp [abs_of_nonneg h0]

lemma ang_G12 : ang 125829120 = π / 6 := by unfold ang; ring

lemma cos_pi6_gt : (0.86 : ℝ) < Real.cos (π / 6) := by
  rw [Real.cos_pi_div_six]
  have : (1.72 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

lemma KIntegrand_le_price' (x : ℂ) (θ : ℝ) : |KIntegrand (x, θ)| ≤ 1 := by
  rw [abs_of_nonneg (KIntegrand_nonneg _)]
  exact (KIntegrand_le_price _).trans ((price_le θ).trans (by norm_num))

lemma intervalIntegrable_KI (v : ℂ) (θ : ℝ) :
    IntervalIntegrable (fun α => KIntegrand (rot α v, θ)) volume 0 (2 * π) := by
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
  · exact (measurable_KIntegrand.comp ((continuous_rot v).measurable.prod_mk
      measurable_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α => by
      simpa [Real.norm_eq_abs] using KIntegrand_le_price' (rot α v) θ

lemma intervalIntegrable_ind {E : Set ℝ} (hE : MeasurableSet E) :
    IntervalIntegrable (E.indicator (1 : ℝ → ℝ)) volume 0 (2 * π) :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_one.indicator hE).aestronglyMeasurable
    (Filter.Eventually.of_forall fun α => by by_cases h : α ∈ E <;> simp [h])

set_option maxHeartbeats 2000000 in
/-- **The K bound of one direction.** -/
theorem singleKArc_bound {r1 r2 P nlev k0 k1 : ℤ} (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (hr2 : r2 ≤ 2 ^ 40)
    (hP : 0 ≤ P) (hn : 0 < nlev) (hk0 : 0 ≤ k0) (hk : k0 ≤ k1) (hk1 : k1 ≤ 125829120)
    {v : ℂ} (hv : v ≠ 0) (hv1 : sc r1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc r2) {θ : ℝ} (hθ0 : ang k0 ≤ θ)
    (hθ1 : θ ≤ ang k1) (hprice : price θ = (P : ℝ) / 2 ^ 40) :
    ∫ α in (0 : ℝ)..(2 * π), KIntegrand (rot α v, θ) ≤
      (2 * π / G) * ((P : ℝ) / 2 ^ 40 / nlev) * singleKArc r1 r2 P nlev k0 k1 := by
  have hS := SC_pos
  have hSZ := SC_posZ
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  set p : ℝ := (P : ℝ) / 2 ^ 40 with hp
  have hp0 : 0 ≤ p := by rw [hp]; have : (0 : ℝ) ≤ P := by exact_mod_cast hP
                         positivity
  have hθ : 0 ≤ θ := le_trans (by unfold ang; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                  positivity) hθ0
  have hk1R : (k1 : ℝ) ≤ 125829120 := by exact_mod_cast hk1
  have hθ6 : θ ≤ π / 6 := hθ1.trans (by rw [← ang_G12]; unfold ang; gcongr)
  have hk0' : ang k0 ≤ π / 6 := hθ0.trans hθ6
  have hk0'' : 0 ≤ ang k0 := by unfold ang; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                positivity
  -- `ch0 ≥ SC cos(ang k0) ≥ 0.86 SC`
  have cosk0 : Real.cos (π / 6) ≤ Real.cos (ang k0) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hk0'' (by linarith [Real.pi_pos]) hk0'
  have hch0 : SC * Real.cos (ang k0) ≤ ((cosZ k0).2 : ℝ) := (cosZ_spec k0).2
  have hch0' : (0.86 : ℝ) * SC < (cosZ k0).2 := by nlinarith [cos_pi6_gt]
  -- `hexR θ = 1 / cos θ ≥ 1 / cos(ang k0)`
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcθ : Real.cos θ ≤ Real.cos (ang k0) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hk0'' (by linarith [Real.pi_pos]) hθ0
  have hhex : SC / ((cosZ k0).2 : ℝ) ≤ hexR θ := by
    unfold hexR; rw [foldAngle_small hθ hθ6]
    rw [div_le_div_iff₀ (by linarith) hcosθ]
    nlinarith
  -- the levels
  have hN : (nlev.toNat : ℤ) = nlev := Int.toNat_of_nonneg hn.le
  obtain ⟨J, hJ, hsub, hvalid⟩ := go_spec r1 r2 P nlev k0 k1 (cosZ k0).2 nlev.toNat 1 0
  have hJ' : (J : ℝ) ≤ nlev := by
    have : (J : ℤ) ≤ nlev := by rw [← hN]; exact_mod_cast hJ
    exact_mod_cast this
  -- facts on each included level
  have lev : ∀ i < J, sc (kLo P (1 + i) nlev) ≤ tLev P (1 + i) nlev ∧
      tLev P (1 + i) nlev ≤ sc (kHi P (1 + i) nlev) ∧ 1 ≤ tLev P (1 + i) nlev ∧
      tLev P (1 + i) nlev ≤ hexR θ ∧ DirData r1 r2 k0 k1 (kLo P (1 + i) nlev) (kHi P (1 + i) nlev) ∧
      0 < kHi P (1 + i) nlev ∧
      tLev P (1 + i) nlev ^ 2 = 1 + 2 * p * ((1 + i : ℕ) : ℤ) / nlev := by
    intro i hi
    obtain ⟨a1, a2, a3, a4⟩ := tLev_bounds (j := 1 + i) hP (by positivity) hn
    have hv' := hvalid i hi
    have hv'' : (kHi P (1 + i) nlev : ℝ) * (cosZ k0).2 ≤ SC * SC := by exact_mod_cast hv'
    have hkhi : sc (kHi P (1 + i) nlev) ≤ SC / ((cosZ k0).2 : ℝ) := by
      unfold sc; rw [div_le_div_iff₀ hS (by linarith)]; linarith
    have hkhi0 : 0 < kHi P (1 + i) nlev := by
      have : (1 : ℝ) ≤ sc (kHi P (1 + i) nlev) := a3.trans a2
      unfold sc at this; rw [le_div_iff₀ hS, one_mul] at this
      have : (SC : ℝ) ≤ kHi P (1 + i) nlev := this
      have : SC ≤ kHi P (1 + i) nlev := by exact_mod_cast this
      omega
    refine ⟨a1, a2, a3, a2.trans (hkhi.trans hhex), ⟨hk0, hk, hk1.trans (by rw [G4]; norm_num), hr1, hr12, hr2,
      (isqrtLoZ_spec _).1, ?_, ?_⟩, hkhi0, by push_cast; rw [a4, hp]; push_cast; ring⟩
    · have : sc (kLo P (1 + i) nlev) ≤ sc (kHi P (1 + i) nlev) := a1.trans a2
      exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
    · -- `kHi ≤ SC / 0.86 < 2³¹`
      have hk0R : (0 : ℝ) ≤ kHi P (1 + i) nlev := by exact_mod_cast hkhi0.le
      have h1 : (kHi P (1 + i) nlev : ℝ) * (0.86 * SC) ≤ SC * SC :=
        (mul_le_mul_of_nonneg_left hch0'.le hk0R).trans hv''
      have h2 : (kHi P (1 + i) nlev : ℝ) ≤ SC / 0.86 := by
        rw [le_div_iff₀ (by norm_num)]
        have : (kHi P (1 + i) nlev : ℝ) * 0.86 * SC ≤ SC * SC := by linarith
        exact le_of_mul_le_mul_right this hS
      have h3 : (SC : ℝ) / 0.86 < 2 ^ 31 := by rw [SC_eq]; norm_num
      have : (kHi P (1 + i) nlev : ℝ) < 2 ^ 31 := h2.trans_lt h3
      exact_mod_cast this.le
  -- the events
  set E0 : Set ℝ := {α : ℝ | ENNReal.ofReal 1 < rho (rot α v) θ} with hE0
  set E : ℕ → Set ℝ := fun i => {α : ℝ | ENNReal.ofReal (tLev P (1 + i) nlev) < rho (rot α v) θ} with hE
  -- pointwise layer cake
  have hpt : ∀ α : ℝ, KIntegrand (rot α v, θ) ≤
      (p / nlev) * (nlev * E0.indicator 1 α - ∑ i ∈ Finset.range J, (E i).indicator 1 α) := by
    intro α
    unfold KIntegrand
    simp only
    rw [hprice]
    by_cases h1 : 1 < rho (rot α v) θ
    · rw [if_pos h1, indicator_of_mem (show α ∈ E0 by simpa [hE0] using h1)]
      simp only [Pi.one_apply, mul_one]
      have hNR : ((nlev.toNat : ℕ) : ℝ) = (nlev : ℝ) := by exact_mod_cast hN
      rw [← hNR]
      apply layer_cake p _ hp0 (PhiF_nonneg' _ _) nlev.toNat (by omega) J hJ
      intro i hi
      by_cases hα : α ∈ E i
      · right
        refine ⟨by rw [indicator_of_mem hα]; rfl, ?_⟩
        obtain ⟨_, _, l3, l4, _, _, l7⟩ := lev i hi
        have := PhiF_ge_level l3 hα l4
        rw [l7] at this
        rw [show ((nlev.toNat : ℕ) : ℝ) = nlev by exact_mod_cast hN]
        calc p * ((i : ℝ) + 1) / nlev = (1 + 2 * p * ((1 + i : ℕ) : ℤ) / nlev - 1) / 2 := by
              push_cast; field_simp; ring
          _ ≤ _ := this
      · left; rw [indicator_of_not_mem hα]
    · rw [if_neg h1, indicator_of_not_mem (show α ∉ E0 by simpa [hE0] using h1)]
      have hz : ∀ i ∈ Finset.range J, (E i).indicator (1 : ℝ → ℝ) α = 0 := by
        intro i hi
        apply indicator_of_not_mem
        intro hα
        obtain ⟨_, _, l3, _⟩ := lev i (Finset.mem_range.mp hi)
        apply h1
        exact lt_of_le_of_lt (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal l3) hα
      rw [Finset.sum_eq_zero hz]
      simp
  -- integration
  have hmE0 : MeasurableSet E0 := measurableSet_rho_gt v θ 1
  have hmE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_rho_gt v θ _
  have hint : ∫ α in (0 : ℝ)..(2 * π), KIntegrand (rot α v, θ) ≤
      (p / nlev) * (nlev * (∫ α in (0 : ℝ)..(2 * π), E0.indicator 1 α) -
        ∑ i ∈ Finset.range J, ∫ α in (0 : ℝ)..(2 * π), (E i).indicator 1 α) := by
    have hI0 := intervalIntegrable_ind hmE0
    have hIs : IntervalIntegrable (fun α => ∑ i ∈ Finset.range J, (E i).indicator (1 : ℝ → ℝ) α)
        volume 0 (2 * π) := by
      have := IntervalIntegrable.sum (Finset.range J) (fun i _ => intervalIntegrable_ind (hmE i))
      convert this using 1
      ext α; simp [Finset.sum_apply]
    have h1 : ∫ α in (0 : ℝ)..(2 * π), KIntegrand (rot α v, θ) ≤
        ∫ α in (0 : ℝ)..(2 * π), (p / nlev) * (nlev * E0.indicator 1 α -
          ∑ i ∈ Finset.range J, (E i).indicator 1 α) :=
      intervalIntegral.integral_mono_on (by positivity) (intervalIntegrable_KI v θ)
        (((hI0.const_mul _).sub hIs).const_mul _) (fun α _ => hpt α)
    have h2 : ∫ α in (0 : ℝ)..(2 * π), (p / nlev) * (nlev * E0.indicator 1 α -
          ∑ i ∈ Finset.range J, (E i).indicator 1 α) =
        (p / nlev) * (nlev * (∫ α in (0 : ℝ)..(2 * π), E0.indicator 1 α) -
          ∑ i ∈ Finset.range J, ∫ α in (0 : ℝ)..(2 * π), (E i).indicator 1 α) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hI0.const_mul _) hIs,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum (fun i _ => intervalIntegrable_ind (hmE i))]
    rw [← h2]; exact h1
  -- the bounds of the arcs
  have hD1 : DirData r1 r2 k0 k1 SC SC := ⟨hk0, hk, hk1.trans (by rw [G4]; norm_num), hr1, hr12, hr2,
    hSZ.le, le_rfl, by rw [SC_eq]; norm_num⟩
  have hfirst := ind_rho_le_inner hD1 (wo := false) hSZ (fun h => by simp at h) hv hv1 hv2 hθ0 hθ1
    (t := 1) (by unfold sc; rw [div_self hS.ne']) (by unfold sc; rw [div_self hS.ne'])
  have hsubs : ∀ i ∈ Finset.range J, (2 * π / G) * (G - kMo r1 r2 P nlev k0 k1 (1 + i)) ≤
      ∫ α in (0 : ℝ)..(2 * π), (E i).indicator 1 α := by
    intro i hi
    obtain ⟨l1, l2, l3, _, l5, l6, _⟩ := lev i (Finset.mem_range.mp hi)
    exact ind_rho_ge_outer l5 (wi := false) (fun h => by simp at h) l6 hv hv1 hv2 hθ0 hθ1
      (by linarith) l1 l2
  -- conclusion
  refine hint.trans ?_
  unfold singleKArc
  simp only
  rw [hsub, zero_add]
  have hsum := Finset.sum_le_sum hsubs
  rw [← Finset.mul_sum] at hsum
  have hmax : ((max 0 (nlev * (G - innerMeas (family r1 r2 (thetaBox k0 k1 SC SC).1
      (thetaBox k0 k1 SC SC).2.1 (thetaBox k0 k1 SC SC).2.2.1 (thetaBox k0 k1 SC SC).2.2.2 SC SC true false
      (some (k0, k1)))) - ∑ i ∈ Finset.range J, (G - kMo r1 r2 P nlev k0 k1 (1 + i))) : ℤ) : ℝ) ≥
      (nlev * (G - innerMeas (family r1 r2 (thetaBox k0 k1 SC SC).1
      (thetaBox k0 k1 SC SC).2.1 (thetaBox k0 k1 SC SC).2.2.1 (thetaBox k0 k1 SC SC).2.2.2 SC SC true false
      (some (k0, k1)))) - ∑ i ∈ Finset.range J, (G - kMo r1 r2 P nlev k0 k1 (1 + i)) : ℤ) := by
    exact_mod_cast le_max_right _ _
  have hpn : 0 ≤ p / nlev := by positivity
  calc (p / nlev) * (nlev * (∫ α in (0 : ℝ)..(2 * π), E0.indicator 1 α) -
        ∑ i ∈ Finset.range J, ∫ α in (0 : ℝ)..(2 * π), (E i).indicator 1 α)
      ≤ (p / nlev) * (nlev * ((2 * π / G) * (G - innerMeas (family r1 r2 (thetaBox k0 k1 SC SC).1
          (thetaBox k0 k1 SC SC).2.1 (thetaBox k0 k1 SC SC).2.2.1 (thetaBox k0 k1 SC SC).2.2.2 SC SC true
          false (some (k0, k1))))) - (2 * π / G) * ∑ i ∈ Finset.range J,
          ((G : ℝ) - kMo r1 r2 P nlev k0 k1 (1 + i))) := by
        apply mul_le_mul_of_nonneg_left _ hpn
        have := mul_le_mul_of_nonneg_left hfirst hn'.le
        push_cast at hsum ⊢
        linarith
    _ = (2 * π / G) * (p / nlev) * ((nlev * (G - innerMeas (family r1 r2 (thetaBox k0 k1 SC SC).1
          (thetaBox k0 k1 SC SC).2.1 (thetaBox k0 k1 SC SC).2.2.1 (thetaBox k0 k1 SC SC).2.2.2 SC SC true false
          (some (k0, k1)))) - ∑ i ∈ Finset.range J, (G - kMo r1 r2 P nlev k0 k1 (1 + i)) : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ _ := by
        rw [hp]
        apply mul_le_mul_of_nonneg_left hmax (by positivity)

end FourteenCover
