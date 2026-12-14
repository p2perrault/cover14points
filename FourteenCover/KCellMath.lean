import FourteenCover.KFirst

/-!
# Pointwise bounds of the integrand of `K` and the trapezoid rule (mathematics of the cell bound)

* `KIntegrand` is invariant under lattice translations;
* `KI_le_of`: an upper bound `B ≥ 0` of `KIntegrand (x, θ)` from bounds of the cap
  `ϖ + 1/2 − h²/2` and of the lattice terms `ϖ + 1/2 − t²/2`, `t = |d|² / (2⟨u_θ, d⟩)`;
* `KI_eq_zero_of_term`: a term `t ≤ 1` kills the integrand;
* the term in polar coordinates, the tangent inequality of `sec²`;
* the trapezoid bound for functions below the chord.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real ENNReal

namespace FourteenCover

open FourteenCover.T64 (ang)

/-! ### Lattice translations -/

lemma rho_add_lattice (x : ℂ) (a b : ℤ) (θ : ℝ) : rho (x + latticePt a b) θ = rho x θ := by
  unfold rho
  have h : ∀ p : ℤ × ℤ, rhoTerm (x + latticePt a b + latticePt p.1 p.2) θ =
      rhoTerm (x + latticePt (Equiv.addLeft (a, b) p).1 (Equiv.addLeft (a, b) p).2) θ := by
    intro p
    congr 1
    rw [add_assoc, latticePt_add]
    rfl
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun q : ℤ × ℤ => rhoTerm (x + latticePt q.1 q.2) θ) (Equiv.addLeft (a, b))

lemma KIntegrand_add_lattice (x : ℂ) (a b : ℤ) (θ : ℝ) :
    KIntegrand (x + latticePt a b, θ) = KIntegrand (x, θ) := by
  unfold KIntegrand; simp only; rw [rho_add_lattice]

/-! ### The pointwise bound -/

/-- The value of a lattice term. -/
def tval (d : ℂ) (θ : ℝ) : ℝ := Complex.normSq d / (2 * inner2 (dir θ) d)

lemma rhoTerm_eq {d : ℂ} {θ : ℝ} (h : 0 < inner2 (dir θ) d) : rhoTerm d θ = ENNReal.ofReal (tval d θ) := by
  unfold rhoTerm tval; rw [if_pos h]

lemma tval_nonneg {d : ℂ} {θ : ℝ} (h : 0 < inner2 (dir θ) d) : 0 ≤ tval d θ := by
  unfold tval; have := Complex.normSq_nonneg d; positivity

/-- **Pointwise bound** of the integrand of `K`. -/
theorem KI_le_of {x : ℂ} {θ B : ℝ} (hB : 0 ≤ B)
    (hcap : price θ + 1 / 2 - hexR θ ^ 2 / 2 ≤ B)
    (hterm : ∀ q : ℤ × ℤ, 0 < inner2 (dir θ) (x + latticePt q.1 q.2) →
      1 < tval (x + latticePt q.1 q.2) θ → tval (x + latticePt q.1 q.2) θ < hexR θ →
      price θ + 1 / 2 - tval (x + latticePt q.1 q.2) θ ^ 2 / 2 ≤ B) :
    KIntegrand (x, θ) ≤ B := by
  unfold KIntegrand
  simp only
  split_ifs with h1
  · refine max_le ?_ hB
    have hh := hexR_pos θ
    rcases le_or_lt (ENNReal.ofReal (hexR θ)) (rho x θ) with h2 | h2
    · unfold PhiF
      rw [min_eq_right h2, ENNReal.toReal_ofReal hh.le]
      have : (hexR θ ^ 2 - 1) / 2 ≤ max (hexR θ ^ 2 - 1) 0 / 2 := by
        apply div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
      linarith
    · have hne : rho x θ ≠ ⊤ := ne_top_of_lt h2
      set r := (rho x θ).toReal with hr
      have hr1 : 1 < r := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hne).mpr h1
        simpa using this
      unfold PhiF
      rw [min_eq_left h2.le, ← hr, max_eq_left (by nlinarith)]
      by_contra hcon
      push_neg at hcon
      set c := Real.sqrt (2 * (price θ + 1 / 2 - B)) with hc
      have hc2 : c ^ 2 = 2 * (price θ + 1 / 2 - B) := by
        rw [hc, Real.sq_sqrt (by nlinarith)]
      have hrc : r < c := by
        have h0 : 0 ≤ c := Real.sqrt_nonneg _
        nlinarith
      have hlt : rho x θ < min (ENNReal.ofReal c) (ENNReal.ofReal (hexR θ)) := by
        apply lt_min _ h2
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hrc
      unfold rho at hlt
      obtain ⟨q, hq⟩ := iInf_lt_iff.mp hlt
      have hfin : rhoTerm (x + latticePt q.1 q.2) θ ≠ ⊤ := ne_top_of_lt hq
      have hin : 0 < inner2 (dir θ) (x + latticePt q.1 q.2) := by
        by_contra hn
        unfold rhoTerm at hfin
        rw [if_neg hn] at hfin
        exact hfin rfl
      rw [rhoTerm_eq hin] at hq
      have ht0 := tval_nonneg hin
      have htc : tval (x + latticePt q.1 q.2) θ < c :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp (lt_of_lt_of_le hq (min_le_left _ _))
      have hth : tval (x + latticePt q.1 q.2) θ < hexR θ :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp (lt_of_lt_of_le hq (min_le_right _ _))
      have hge : rho x θ ≤ ENNReal.ofReal (tval (x + latticePt q.1 q.2) θ) := by
        rw [← rhoTerm_eq hin]
        unfold rho
        exact iInf_le (fun p : ℤ × ℤ => rhoTerm (x + latticePt p.1 p.2) θ) q
      have ht1 : 1 < tval (x + latticePt q.1 q.2) θ := by
        have := lt_of_lt_of_le h1 hge
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at this
      have key := hterm q hin ht1 hth
      have : tval (x + latticePt q.1 q.2) θ ^ 2 < c ^ 2 := by nlinarith
      nlinarith
  · exact hB

/-- A lattice term `t ≤ 1` kills the integrand. -/
theorem KI_eq_zero_of_term {x : ℂ} {θ : ℝ} (q : ℤ × ℤ) (hin : 0 < inner2 (dir θ) (x + latticePt q.1 q.2))
    (ht : tval (x + latticePt q.1 q.2) θ ≤ 1) : KIntegrand (x, θ) = 0 := by
  unfold KIntegrand
  simp only
  rw [if_neg]
  intro h1
  have hge : rho x θ ≤ ENNReal.ofReal (tval (x + latticePt q.1 q.2) θ) := by
    rw [← rhoTerm_eq hin]
    unfold rho
    exact iInf_le (fun p : ℤ × ℤ => rhoTerm (x + latticePt p.1 p.2) θ) q
  have := lt_of_lt_of_le h1 hge
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)] at this
  linarith

/-! ### Terms in polar coordinates -/

lemma inner2_polar (θ R ψ : ℝ) : inner2 (dir θ) ⟨R * Real.cos ψ, R * Real.sin ψ⟩ = R * Real.cos (θ - ψ) := by
  unfold inner2 dir; simp only; rw [Real.cos_sub]; ring

lemma normSq_polar (R ψ : ℝ) : Complex.normSq ⟨R * Real.cos ψ, R * Real.sin ψ⟩ = R ^ 2 := by
  rw [Complex.normSq_mk]
  have := Real.sin_sq_add_cos_sq ψ
  nlinarith [this]

lemma tval_polar {θ R ψ : ℝ} (hR : 0 < R) (hc : 0 < Real.cos (θ - ψ)) :
    tval ⟨R * Real.cos ψ, R * Real.sin ψ⟩ θ = R / (2 * Real.cos (θ - ψ)) := by
  unfold tval; rw [inner2_polar, normSq_polar]; field_simp; ring

/-- The term value `ϖ + 1/2 − t²/2` in polar coordinates. -/
lemma term_polar {θ R ψ P : ℝ} (hR : 0 < R) (hc : 0 < Real.cos (θ - ψ)) :
    P + 1 / 2 - tval ⟨R * Real.cos ψ, R * Real.sin ψ⟩ θ ^ 2 / 2 =
      P + 1 / 2 - R ^ 2 / 8 * (1 / Real.cos (θ - ψ) ^ 2) := by
  rw [tval_polar hR hc]; field_simp; ring

/-! ### The tangent inequality of `sec²` on `[0, π/2)` -/

/-- `κ(δ) = sin δ / cos³ δ` (half the derivative of `sec²`). -/
def kap (δ : ℝ) : ℝ := Real.sin δ / Real.cos δ ^ 3

lemma kap_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < π / 2) : 0 ≤ kap δ := by
  unfold kap
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  positivity

lemma kap_mono {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b < π / 2) : kap a ≤ kap b := by
  unfold kap
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs : Real.sin a ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hab
  have hc : Real.cos b ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Real.cos b ^ 3 ≤ Real.cos a ^ 3 := pow_le_pow_left₀ hcb.le hc 3
  calc Real.sin a * Real.cos b ^ 3 ≤ Real.sin b * Real.cos b ^ 3 := by
        apply mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ Real.sin b * Real.cos a ^ 3 := by
        apply mul_le_mul_of_nonneg_left this
        exact hsa.trans hs

lemma hasDerivAt_sec2 {δ : ℝ} (hc : Real.cos δ ≠ 0) :
    HasDerivAt (fun t => 1 / Real.cos t ^ 2) (2 * kap δ) δ := by
  have h := ((Real.hasDerivAt_cos δ).pow 2).inv (pow_ne_zero 2 hc)
  have e : (fun t => 1 / Real.cos t ^ 2) = fun t => (Real.cos t ^ 2)⁻¹ := by
    funext t; rw [one_div]
  rw [e]
  convert h using 1
  unfold kap
  field_simp
  ring

/-- **Tangent inequality**: `sec² b ≥ sec² a + 2κ(a)(b − a)` for `a, b ∈ [0, π/2)`. -/
theorem sec2_tangent {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < π / 2) (hb0 : 0 ≤ b) (hb1 : b < π / 2) :
    1 / Real.cos a ^ 2 + 2 * kap a * (b - a) ≤ 1 / Real.cos b ^ 2 := by
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => 1 / Real.cos t ^ 2) (fun t => 2 * kap t) hab
      (by
        apply ContinuousOn.div continuousOn_const ((Real.continuous_cos.pow 2).continuousOn)
        intro t ht
        have : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
        positivity)
      (fun t ht => hasDerivAt_sec2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne')
    have hk := kap_mono ha0 hc.1.le (by linarith [hc.2])
    rw [eq_div_iff (by linarith)] at hd
    nlinarith
  · subst hab; simp
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => 1 / Real.cos t ^ 2) (fun t => 2 * kap t) hab
      (by
        apply ContinuousOn.div continuousOn_const ((Real.continuous_cos.pow 2).continuousOn)
        intro t ht
        have : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
        positivity)
      (fun t ht => hasDerivAt_sec2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne')
    have hk := kap_mono (le_trans hb0 hc.1.le) hc.2.le ha1
    rw [eq_div_iff (by linarith)] at hd
    nlinarith

lemma sec2_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < π / 2) :
    1 / Real.cos a ^ 2 ≤ 1 / Real.cos b ^ 2 := by
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb1⟩
  have hc : Real.cos b ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith) hab
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ hcb.le hc 2

/-! ### The trapezoid bound -/

/-- The chord through `(a, e0)`, `(b, e1)`. -/
def chord (a b e0 e1 t : ℝ) : ℝ := ((b - t) * e0 + (t - a) * e1) / (b - a)

lemma chord_mono {a b e0 e1 f0 f1 t : ℝ} (hab : a < b) (ht0 : a ≤ t) (ht1 : t ≤ b) (h0 : e0 ≤ f0)
    (h1 : e1 ≤ f1) : chord a b e0 e1 t ≤ chord a b f0 f1 t := by
  unfold chord
  apply div_le_div_of_nonneg_right _ (by linarith)
  have : 0 ≤ b - t := by linarith
  have : 0 ≤ t - a := by linarith
  nlinarith

lemma chord_nonneg {a b e0 e1 t : ℝ} (hab : a < b) (ht0 : a ≤ t) (ht1 : t ≤ b) (h0 : 0 ≤ e0)
    (h1 : 0 ≤ e1) : 0 ≤ chord a b e0 e1 t := by
  unfold chord
  apply div_nonneg _ (by linarith)
  have : 0 ≤ b - t := by linarith
  have : 0 ≤ t - a := by linarith
  positivity

/-- An affine function equals its chord. -/
lemma affine_eq_chord {a b t : ℝ} (hab : a < b) (c s : ℝ) :
    c + s * t = chord a b (c + s * a) (c + s * b) t := by
  unfold chord
  have hba : b - a ≠ 0 := by linarith
  field_simp
  ring

lemma integral_chord {a b e0 e1 : ℝ} (hab : a < b) :
    ∫ t in a..b, chord a b e0 e1 t = (b - a) * (e0 + e1) / 2 := by
  unfold chord
  have e : (fun t => ((b - t) * e0 + (t - a) * e1) / (b - a)) =
      fun t => (b * e0 - a * e1) / (b - a) + ((e1 - e0) / (b - a)) * t := by
    funext t; field_simp; ring
  rw [e, intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have hba : b - a ≠ 0 := by linarith
  field_simp
  ring

/-- **Trapezoid bound**: a function below the chord. -/
theorem integral_le_chord {f : ℝ → ℝ} {a b e0 e1 : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hle : ∀ t ∈ Ioo a b, f t ≤ chord a b e0 e1 t) : ∫ t in a..b, f t ≤ (b - a) * (e0 + e1) / 2 := by
  rw [← integral_chord hab]
  apply intervalIntegral.integral_mono_ae_restrict hab.le hf
  · unfold chord
    apply Continuous.intervalIntegrable
    fun_prop
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b := by
      have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
        rw [ae_iff]; simp
      have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
    filter_upwards [hn] with t ht hti
    exact hle t ⟨lt_of_le_of_ne hti.1 (Ne.symm ht.1), lt_of_le_of_ne hti.2 ht.2⟩

end FourteenCover
