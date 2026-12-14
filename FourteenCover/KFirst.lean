import FourteenCover.KLayer

/-!
# The K part of the first-order bound: soundness of `singleK`
-/

noncomputable section

open Set MeasureTheory Finset ComplexConjugate
open scoped Real ENNReal

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### Fubini on `[0, 2π] × [0, 2π)` -/

lemma fubini_swap {Ψ : ℝ → ℝ → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) {M : ℝ}
    (hM : ∀ a b, |Ψ a b| ≤ M) :
    ∫ α in (0 : ℝ)..(2 * π), (∫ θ in Ico 0 (2 * π), Ψ α θ) =
      ∫ θ in Ico 0 (2 * π), (∫ α in (0 : ℝ)..(2 * π), Ψ α θ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  simp_rw [intervalIntegral.integral_of_le h2π]
  have hint : Integrable (Function.uncurry Ψ)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ico 0 (2 * π)))) := by
    refine Integrable.mono' (g := fun _ => M) (integrable_const M) hΨ.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM p.1 p.2
  exact integral_integral_swap hint

/-- The rotation average of `Kfun`, after Fubini. -/
def FK (v : ℂ) (θ : ℝ) : ℝ := ∫ α in (0 : ℝ)..(2 * π), KIntegrand (rot α v, θ)

lemma measurable_KI_rot (v : ℂ) : Measurable (Function.uncurry fun α θ => KIntegrand (rot α v, θ)) :=
  measurable_KIntegrand.comp (((continuous_rot v).measurable.comp measurable_fst).prod_mk measurable_snd)

lemma avgRot_Kfun_eq (r : ℝ) :
    avgRot Kfun r = (2 * π)⁻¹ * ∫ θ in Ico 0 (2 * π), FK (r : ℂ) θ := by
  unfold avgRot FK
  congr 1
  have e : ∀ α : ℝ, Kfun ((r : ℂ) * Complex.exp (↑α * Complex.I)) =
      ∫ θ in Ico 0 (2 * π), KIntegrand (rot α (r : ℂ), θ) := by
    intro α
    have : rot α (r : ℂ) = (r : ℂ) * Complex.exp (↑α * Complex.I) := by unfold rot; ring
    unfold Kfun; rw [this]
  simp_rw [e]
  exact fubini_swap (measurable_KI_rot _) (fun a b => KIntegrand_le_price' _ _)

/-! ### Symmetries of `FK` -/

lemma FK_periodic (v : ℂ) : Function.Periodic (FK v) (2 * π) := by
  intro θ; unfold FK; congr 1; ext α; exact KIntegrand_periodic _ θ

lemma integral_rot_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), f (α + c) = ∫ α in (0 : ℝ)..(2 * π), f α :=
  integral_periodic_shift hf c

lemma rot_periodic (v : ℂ) : Function.Periodic (fun α => rot α v) (2 * π) := by
  intro α; simp only; unfold rot
  rw [show ((↑(α + 2 * π) : ℂ) * Complex.I) = ↑α * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma FK_add_pi3 (v : ℂ) (θ : ℝ) : FK v (θ + π / 3) = FK v θ := by
  unfold FK
  have h : ∀ α : ℝ, KIntegrand (rot α v, θ + π / 3) = KIntegrand (rot (α + -(π / 3)) v, θ) := by
    intro α
    rw [← KIntegrand_rot (rot (α + -(π / 3)) v) θ, rot_rot]
    congr 3; ring
  simp_rw [h]
  exact integral_rot_shift (f := fun α => KIntegrand (rot α v, θ))
    (fun α => by
      have hrp : rot (α + 2 * π) v = rot α v := rot_periodic v α
      simp only; rw [hrp]) _

lemma rot_conj_real (α r : ℝ) : conj (rot α (r : ℂ)) = rot (-α) (r : ℂ) := by
  unfold rot
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

lemma FK_neg (r θ : ℝ) : FK (r : ℂ) (-θ) = FK (r : ℂ) θ := by
  unfold FK
  have h : ∀ α : ℝ, KIntegrand (rot α (r : ℂ), -θ) = KIntegrand (rot (-α) (r : ℂ), θ) := by
    intro α
    rw [← KIntegrand_conj (rot (-α) (r : ℂ)) θ, rot_conj_real, neg_neg]
  simp_rw [h]
  -- `α ↦ -α` preserves the integral over a period
  have hp : Function.Periodic (fun α => KIntegrand (rot α (r : ℂ), θ)) (2 * π) :=
    fun α => by
      have hrp : rot (α + 2 * π) (r : ℂ) = rot α (r : ℂ) := rot_periodic _ α
      simp only; rw [hrp]
  rw [intervalIntegral.integral_comp_neg (fun α => KIntegrand (rot α (r : ℂ), θ))]
  have := hp.intervalIntegral_add_eq (-(2 * π)) 0
  rw [show -(2 * π) + 2 * π = 0 by ring, zero_add] at this
  rw [neg_zero, this]

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

lemma measurable_FK (v : ℂ) : Measurable (FK v) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have : FK v = fun θ => ∫ α, (fun α θ => KIntegrand (rot α v, θ)) α θ ∂(volume.restrict (Ioc 0 (2 * π))) := by
    ext θ; unfold FK; rw [intervalIntegral.integral_of_le h2π]
  rw [this]
  exact ((measurable_KI_rot v).stronglyMeasurable.integral_prod_left).measurable

lemma abs_FK_le (v : ℂ) (θ : ℝ) : |FK v θ| ≤ 2 * π := by
  unfold FK
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 1)
    (f := fun α => KIntegrand (rot α v, θ)) (fun α _ => by
      simpa [Real.norm_eq_abs] using KIntegrand_le_price' (rot α v) θ)
  simp only [Real.norm_eq_abs, sub_zero, one_mul] at this
  rwa [abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this

lemma intervalIntegrable_FK (v : ℂ) (a b : ℝ) : IntervalIntegrable (FK v) volume a b :=
  (intervalIntegrable_const (c := 2 * π)).mono_fun (measurable_FK v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using abs_FK_le v θ)

lemma setIntegral_Ico_eq_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in Ico a b, f θ = ∫ θ in a..b, f θ := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]

/-- **Reduction to `[0, π/6]`.** -/
lemma FK_reduce (r : ℝ) : ∫ θ in Ico 0 (2 * π), FK (r : ℂ) θ = 12 * ∫ θ in (0 : ℝ)..(π / 6), FK (r : ℂ) θ := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic (FK (r : ℂ)) (π / 3) := fun θ => FK_add_pi3 _ θ
  rw [setIntegral_Ico_eq_interval (by positivity)]
  have h6 := hper.intervalIntegral_add_zsmul_eq 6 0 (fun a b => intervalIntegrable_FK _ a b)
  rw [show (0 : ℝ) + (6 : ℤ) • (π / 3) = 2 * π by simp; ring, zero_add] at h6
  rw [h6]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_FK (r : ℂ) 0 (π / 6))
    (intervalIntegrable_FK (r : ℂ) (π / 6) (π / 3))
  have hrefl : ∫ θ in (π / 6)..(π / 3), FK (r : ℂ) θ = ∫ θ in (0 : ℝ)..(π / 6), FK (r : ℂ) θ := by
    have := intervalIntegral.integral_comp_sub_left (FK (r : ℂ)) (a := 0) (b := π / 6) (π / 3)
    rw [show π / 3 - π / 6 = π / 6 by ring, sub_zero] at this
    rw [← this]
    congr 1; ext θ
    rw [show π / 3 - θ = -θ + π / 3 by ring, FK_add_pi3, FK_neg]
  rw [← hsplit, hrefl]
  simp only [Int.cast_ofNat, zsmul_eq_mul]
  ring

lemma integral_le_of_Ioo {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Ioo a b, f x ≤ B) : ∫ x in a..b, f x ≤ (b - a) * B := by
  have : ∫ x in a..b, f x ≤ ∫ x in a..b, B := by
    apply intervalIntegral.integral_mono_ae_restrict hab hf intervalIntegrable_const
    have hab' : ∀ᵐ x ∂volume, x ≠ a ∧ x ≠ b := by
      have h1 : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
      have h2 : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
      exact h1.and h2
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact hab'.mono fun x hx hxI =>
      h x ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx.1), lt_of_le_of_ne hxI.2 hx.2⟩
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

lemma le_integral_of_Ioo {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Ioo a b, B ≤ f x) : (b - a) * B ≤ ∫ x in a..b, f x := by
  have : ∫ x in a..b, B ≤ ∫ x in a..b, f x := by
    apply intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const hf
    have hab' : ∀ᵐ x ∂volume, x ≠ a ∧ x ≠ b := by
      have h1 : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
      have h2 : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
      exact h1.and h2
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact hab'.mono fun x hx hxI =>
      h x ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx.1), lt_of_le_of_ne hxI.2 hx.2⟩
  rwa [intervalIntegral.integral_const, smul_eq_mul] at this

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

lemma foldl_range_add (f : ℕ → ℤ) : ∀ (m : ℕ) (a : ℤ),
    (List.range m).foldl (fun acc i => acc + f i) a = a + ∑ i ∈ Finset.range m, f i
  | 0, a => by simp
  | m + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_add f m a, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    ring

lemma sum_range_mul (g : ℕ → ℝ) (k : ℕ) : ∀ m : ℕ,
    ∑ n ∈ Finset.range (m * k), g n = ∑ b ∈ Finset.range m, ∑ q ∈ Finset.range k, g (b * k + q)
  | 0 => by simp
  | m + 1 => by
    rw [show (m + 1) * k = m * k + k by ring, Finset.sum_range_add, sum_range_mul g k m,
      Finset.sum_range_succ]

/-- The engine's `singleK` as a sum over the `θ`-arcs. -/
lemma singleK_eq (r1 r2 nlev : ℤ) :
    singleK r1 r2 65536 nlev = ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16,
      65536 * CA.price b * singleKArc r1 r2 (CA.price b) nlev ((b : ℤ) * 1048576 + (q : ℤ) * 65536)
        ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536) := by
  have e16 : ((1048576 : ℤ) / 65536).toNat = 16 := rfl
  have inner : ∀ (b : ℕ) (acc : ℤ), (List.range 16).foldl (fun acc (q : ℕ) =>
      acc + 65536 * CA.price b * singleKArc r1 r2 (CA.price b) nlev ((b : ℤ) * 1048576 + (q : ℤ) * 65536)
        ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536)) acc =
      acc + ∑ q ∈ Finset.range 16, 65536 * CA.price b * singleKArc r1 r2 (CA.price b) nlev
        ((b : ℤ) * 1048576 + (q : ℤ) * 65536) ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536) :=
    fun b acc => foldl_range_add (fun q => 65536 * CA.price b * singleKArc r1 r2 (CA.price b) nlev
        ((b : ℤ) * 1048576 + (q : ℤ) * 65536) ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536)) 16 acc
  have outer := foldl_range_add (fun b => ∑ q ∈ Finset.range 16, 65536 * CA.price b * singleKArc r1 r2
        (CA.price b) nlev ((b : ℤ) * 1048576 + (q : ℤ) * 65536) ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536))
        120 0
  rw [zero_add] at outer
  rw [← outer]
  unfold singleK
  simp only [e16]
  exact List.foldl_ext _ _ _ (fun acc b _ => inner b acc)

/-- The price on the arcs of the bin `b`. -/
lemma price_arc {b q : ℕ} (hb : b < 120) (hq : q < 16) {θ : ℝ}
    (h0 : ang ((b : ℤ) * 1048576 + (q : ℤ) * 65536) < θ)
    (h1 : θ < ang ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536)) :
    FourteenCover.price θ = (CA.price b : ℝ) / 2 ^ 40 := by
  have hpi := Real.pi_pos
  have hθ0 : 0 ≤ θ := le_trans (by unfold ang; push_cast; positivity) h0.le
  have hb' : (b : ℝ) ≤ 119 := by exact_mod_cast (by omega : b ≤ 119)
  have hq' : (q : ℝ) ≤ 15 := by exact_mod_cast (by omega : q ≤ 15)
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hθ6 : θ ≤ π / 6 := by
    refine h1.le.trans ?_
    unfold ang
    push_cast
    have : ((b : ℝ) * 1048576 + (q : ℝ) * 65536 + 65536) ≤ 125829120 := by linarith
    have e : π / 6 = π * 125829120 / 754974720 := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left this hpi.le
  unfold FourteenCover.price
  rw [foldAngle_small hθ0 hθ6]
  have hbin : binIdx θ = b := by
    apply binIdx_eq hb
    · refine lt_of_le_of_lt ?_ h0
      unfold binW ang; push_cast
      have e : (b : ℝ) * (π / 720) = π * ((b : ℝ) * 1048576) / 754974720 := by ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hpi.le
      linarith
    · refine lt_of_lt_of_le h1 ?_
      unfold binW ang; push_cast
      have e : ((b : ℝ) + 1) * (π / 720) = π * ((b : ℝ) * 1048576 + 1048576) / 754974720 := by ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hpi.le
      linarith
  rw [hbin]
  unfold prB CA.price
  push_cast
  rfl

/-- **Soundness of `singleK`** (`step = 65536`). -/
theorem singleK_sound {r1 r2 nlev : ℤ} (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 ≤ 2 ^ 40) (hn : 0 < nlev)
    {r : ℝ} (hr : 0 < r) (hr1 : sc r1 ≤ r) (hr2 : r ≤ sc r2) :
    avgRot Kfun r ≤ 24 * π * singleK r1 r2 65536 nlev / ((G : ℝ) * G * nlev * 2 ^ 40) := by
  have hpi := Real.pi_pos
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  have hv : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hvn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [avgRot_Kfun_eq, FK_reduce]
  -- the arcs
  set a : ℕ → ℝ := fun n => ang ((n : ℤ) * 65536) with ha
  have ha0 : a 0 = 0 := by simp [ha, ang]
  have ha1 : a (120 * 16) = π / 6 := by simp only [ha]; unfold ang; push_cast; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := FK (r : ℂ)) (a := a) (n := 120 * 16)
    (fun k _ => intervalIntegrable_FK _ _ _)
  rw [ha0, ha1] at hsum
  rw [← hsum, sum_range_mul (fun n => ∫ θ in (a n)..(a (n + 1)), FK (r : ℂ) θ) 16 120]
  -- the bound of one arc
  have harc : ∀ b ∈ Finset.range 120, ∀ q ∈ Finset.range 16,
      ∫ θ in (a (b * 16 + q))..(a (b * 16 + q + 1)), FK (r : ℂ) θ ≤
        (2 * π * 65536 / G) * ((2 * π / G) * ((CA.price b : ℝ) / 2 ^ 40 / nlev) *
          singleKArc r1 r2 (CA.price b) nlev ((b : ℤ) * 1048576 + (q : ℤ) * 65536)
            ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536)) := by
    intro b hb q hq
    have hb' := Finset.mem_range.mp hb
    have hq' := Finset.mem_range.mp hq
    have e0 : a (b * 16 + q) = ang ((b : ℤ) * 1048576 + (q : ℤ) * 65536) := by
      simp only [ha]; push_cast; ring_nf
    have e1 : a (b * 16 + q + 1) = ang ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536) := by
      simp only [ha]; push_cast; ring_nf
    have hlen : a (b * 16 + q + 1) - a (b * 16 + q) = 2 * π * 65536 / G := by
      rw [e0, e1]; unfold ang; rw [G_real]; push_cast; ring
    rw [← hlen]
    apply integral_le_of_Ioo (by
      rw [e0, e1]; unfold ang; push_cast
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hpi.le
      linarith) (intervalIntegrable_FK _ _ _)
    intro θ hθ
    rw [e0, e1] at hθ
    have hP : (0 : ℤ) ≤ CA.price b := by unfold CA.price; positivity
    exact singleKArc_bound h0 h12 h2 hP hn (by positivity) (by linarith)
      (by have : (b : ℤ) ≤ 119 := by exact_mod_cast (by omega : b ≤ 119)
          have : (q : ℤ) ≤ 15 := by exact_mod_cast (by omega : q ≤ 15)
          omega)
      hv (by rw [hvn]; exact hr1) (by rw [hvn]; exact hr2) hθ.1.le hθ.2.le (price_arc hb' hq' hθ.1 hθ.2)
  have hle := Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun q hq => harc b hb q hq
  rw [singleK_eq]
  push_cast
  calc (2 * π)⁻¹ * (12 * ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16,
        ∫ θ in (a (b * 16 + q))..(a (b * 16 + q + 1)), FK (r : ℂ) θ)
      ≤ (2 * π)⁻¹ * (12 * ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16,
        (2 * π * 65536 / G) * ((2 * π / G) * ((CA.price b : ℝ) / 2 ^ 40 / nlev) *
          singleKArc r1 r2 (CA.price b) nlev ((b : ℤ) * 1048576 + (q : ℤ) * 65536)
            ((b : ℤ) * 1048576 + (q : ℤ) * 65536 + 65536))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by
        have lhs : ∀ (f : ℕ → ℕ → ℝ) (c : ℝ), c * ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16, f b q =
            ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16, c * f b q := by
          intros; simp_rw [Finset.mul_sum]
        have rhs : ∀ (f : ℕ → ℕ → ℝ) (c d : ℝ), c * (∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16, f b q) / d =
            ∑ b ∈ Finset.range 120, ∑ q ∈ Finset.range 16, c * f b q / d := by
          intros; simp_rw [Finset.mul_sum, Finset.sum_div]
        rw [← mul_assoc, lhs, rhs]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro q _
        field_simp
        ring

end FourteenCover
