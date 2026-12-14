/-
# Rotations, rotation averages and the exceptional angles

* `rot α z = e^{iα} z` is the rotation of the plane `ℂ` by the angle `α`;
* `avgRot f r = (1/2π) ∫₀^{2π} f(r e^{iα}) dα` is the average of `f` over the circle of radius `r`;
* `integral_rot`: `∫₀^{2π} f(e^{iα} d) dα = 2π · avgRot f ‖d‖` (rotation invariance of the average);
* `excAngles_countable`: for pairwise distinct points, the angles for which two rotated points become
  congruent modulo `Λ` form a countable set.

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Lattice

noncomputable section

open MeasureTheory Set
open scoped Real

namespace FourteenCover

/-- The rotation of the plane `ℂ` by the angle `α`. -/
def rot (α : ℝ) (z : ℂ) : ℂ := Complex.exp (↑α * Complex.I) * z

@[simp] lemma norm_rot (α : ℝ) (z : ℂ) : ‖rot α z‖ = ‖z‖ := by
  simp [rot, norm_mul, Complex.norm_exp_ofReal_mul_I]

lemma rot_sub (α : ℝ) (z w : ℂ) : rot α (z - w) = rot α z - rot α w := by
  simp [rot, mul_sub]

lemma rot_add (α : ℝ) (z w : ℂ) : rot α (z + w) = rot α z + rot α w := by
  simp [rot, mul_add]

lemma rot_rot (α β : ℝ) (z : ℂ) : rot α (rot β z) = rot (α + β) z := by
  simp only [rot, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp] lemma rot_zero (z : ℂ) : rot 0 z = z := by simp [rot]

lemma rot_neg_rot (α : ℝ) (z : ℂ) : rot (-α) (rot α z) = z := by
  rw [rot_rot, neg_add_cancel, rot_zero]

lemma continuous_rot (z : ℂ) : Continuous fun α : ℝ => rot α z := by
  unfold rot
  fun_prop

/-- Polar form of a rotated vector: `e^{iα} d = ‖d‖ e^{i(α + arg d)}`. -/
lemma rot_eq_polar (α : ℝ) (d : ℂ) :
    rot α d = (‖d‖ : ℂ) * Complex.exp (↑(α + Complex.arg d) * Complex.I) := by
  conv_lhs => rw [rot, ← Complex.abs_mul_exp_arg_mul_I d]
  rw [Complex.norm_eq_abs]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The rotation average of `f : ℂ → ℝ` over the circle of radius `r`:
`avgRot f r = (1/2π) ∫₀^{2π} f(r e^{iα}) dα`. -/
def avgRot (f : ℂ → ℝ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), f ((r : ℂ) * Complex.exp (↑α * Complex.I))

lemma periodic_circle (f : ℂ → ℝ) (r : ℝ) :
    Function.Periodic (fun t : ℝ => f ((r : ℂ) * Complex.exp (↑t * Complex.I))) (2 * π) := by
  intro t
  simp only
  congr 2
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Rotation invariance of the average.** For every `d ∈ ℂ`,
`∫₀^{2π} f(e^{iα} d) dα = 2π · avgRot f ‖d‖`. -/
lemma integral_rot (f : ℂ → ℝ) (d : ℂ) :
    ∫ α in (0 : ℝ)..(2 * π), f (rot α d) = 2 * π * avgRot f ‖d‖ := by
  set g : ℝ → ℝ := fun t => f ((‖d‖ : ℂ) * Complex.exp (↑t * Complex.I)) with hg_def
  have hg : Function.Periodic g (2 * π) := periodic_circle f ‖d‖
  have h1 : ∀ α : ℝ, f (rot α d) = g (α + Complex.arg d) := by
    intro α
    simp only [hg_def, rot_eq_polar]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_right g (Complex.arg d), zero_add,
    show 2 * π + Complex.arg d = Complex.arg d + 2 * π by ring,
    hg.intervalIntegral_add_eq (Complex.arg d) 0, zero_add]
  simp only [avgRot, hg_def]
  have : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp

lemma avgRot_nonneg {f : ℂ → ℝ} (hf : ∀ x, 0 ≤ f x) (r : ℝ) : 0 ≤ avgRot f r := by
  unfold avgRot
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro α _
  exact hf _

/-- A bounded measurable function composed with a rotation is interval integrable. -/
lemma intervalIntegrable_comp_rot {f : ℂ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (d : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun α => f (rot α d)) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne
    (hf.comp (continuous_rot d).measurable).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun α => by simpa [Real.norm_eq_abs] using hM (rot α d)

/-! ### Exceptional angles -/

/-- The angles `α` for which two of the rotated points `e^{iα} p_j`, `e^{iα} p_k` (`j ≠ k`) are
congruent modulo `Λ`. -/
def excAngles {n : ℕ} (p : Fin n → ℂ) : Set ℝ :=
  {α | ∃ j k : Fin n, j ≠ k ∧ Congr (rot α (p j)) (rot α (p k))}

/-- For `d ≠ 0`, the angles `α` with `e^{iα} d = w` form a countable set. -/
lemma countable_angles_eq (d w : ℂ) (hd : d ≠ 0) : {α : ℝ | rot α d = w}.Countable := by
  by_cases h : ∃ α₀ : ℝ, rot α₀ d = w
  · obtain ⟨α₀, h0⟩ := h
    apply (Set.countable_range (fun n : ℤ => α₀ + n * (2 * π))).mono
    intro α hα
    have hexp : Complex.exp (↑α * Complex.I) = Complex.exp (↑α₀ * Complex.I) := by
      have h2 : rot α d = rot α₀ d := (show rot α d = w from hα).trans h0.symm
      simp only [rot] at h2
      exact mul_right_cancel₀ hd h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp at him
    simp only
    linarith
  · push_neg at h
    have : {α : ℝ | rot α d = w} = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun α hα => h α hα
    rw [this]
    exact Set.countable_empty

/-- For pairwise distinct points, the exceptional angles form a countable set. -/
lemma excAngles_countable {n : ℕ} (p : Fin n → ℂ) (hp : Function.Injective p) :
    (excAngles p).Countable := by
  have hsub : excAngles p ⊆ ⋃ (j : Fin n) (k : Fin n) (m : ℤ) (l : ℤ),
      {α : ℝ | j ≠ k ∧ rot α (p j - p k) = latticePt m l} := by
    rintro α ⟨j, k, hjk, m, l, hml⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨j, k, m, l, hjk, by rw [rot_sub]; exact hml⟩
  refine Set.Countable.mono hsub ?_
  refine Set.countable_iUnion fun j => Set.countable_iUnion fun k =>
    Set.countable_iUnion fun m => Set.countable_iUnion fun l => ?_
  by_cases hjk : j = k
  · have : {α : ℝ | j ≠ k ∧ rot α (p j - p k) = latticePt m l} = ∅ := by
      ext α; simp [hjk]
    rw [this]
    exact Set.countable_empty
  · have hd : p j - p k ≠ 0 := sub_ne_zero.mpr fun h => hjk (hp h)
    exact (countable_angles_eq (p j - p k) (latticePt m l) hd).mono fun α hα => hα.2

lemma ae_not_mem_excAngles {n : ℕ} (p : Fin n → ℂ) (hp : Function.Injective p) :
    ∀ᵐ α ∂(volume : Measure ℝ), α ∉ excAngles p := by
  have h0 : volume (excAngles p) = 0 := (excAngles_countable p hp).measure_zero volume
  exact measure_zero_iff_ae_nmem.mp h0

end FourteenCover
