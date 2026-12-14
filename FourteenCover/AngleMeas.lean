import FourteenCover.FamSem
import FourteenCover.Symm

/-!
# Angles and grid values: measures of sets of rotations

`gridOf ψ = ψ G / (2π)` is the grid value of the angle `ψ`.  For a `G`-periodic set `S` of
grid values, the rotations `α ∈ [0, 2π]` with `gridOf (α + φ) ∈ S` have measure
`(2π/G) |S ∩ [0, G)|`.
-/

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover.CA

lemma gridOf_eq (ψ : ℝ) : gridOf ψ = (754974720 / π) * ψ := by unfold gridOf; ring

lemma G_real : (G : ℝ) = 1509949440 := by rw [G_eq]; norm_num

lemma integral_indicator_gridOf {S : Set ℝ} (hS : MeasurableSet S) (hper : ∀ x : ℝ, x + (G : ℝ) ∈ S ↔ x ∈ S)
    (φ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), S.indicator 1 (gridOf (α + φ)) =
      (2 * π / G) * (volume (S ∩ Ico 0 (G : ℝ))).toReal := by
  set c : ℝ := 754974720 / π with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ α, gridOf (α + φ) = c * α + c * φ := fun α => by rw [gridOf_eq]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_mul_add (fun u => S.indicator 1 u) hc0.ne']
  have hper' : Function.Periodic (S.indicator (1 : ℝ → ℝ)) (G : ℝ) := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem ((hper x).mpr hx)]; rfl
    · rw [indicator_of_not_mem hx, indicator_of_not_mem (fun h => hx ((hper x).mp h))]
  have e1 : c * (2 * π) + c * φ = c * φ + G := by rw [G_real, hc]; field_simp; ring
  rw [mul_zero, zero_add, e1, hper'.intervalIntegral_add_eq (c * φ) 0, zero_add]
  rw [intervalIntegral.integral_of_le (by rw [G_real]; norm_num),
    integral_indicator_one hS, Measure.restrict_apply hS]
  have e2 : volume (S ∩ Ioc 0 (G : ℝ)) = volume (S ∩ Ico 0 (G : ℝ)) :=
    measure_congr ((ae_eq_refl S).inter Ico_ae_eq_Ioc.symm)
  rw [e2, smul_eq_mul]
  congr 1
  rw [hc, G_real]; field_simp; ring

/-- The measure of the rotations moving a point into a periodic set. -/
lemma integral_indicator_setC_gridOf (L : ArcL) (hL : Merged L) (φ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), (setC L).indicator 1 (gridOf (α + φ)) = (2 * π / G) * measure L := by
  rw [integral_indicator_gridOf (measurableSet_setC L) (fun x => by
    have := setC_periodic L x 1; simpa using this) φ, volume_setC hL,
    ENNReal.toReal_ofReal (by exact_mod_cast measure_nonneg_of_norm L (fun p hp => hL.norm p hp))]

lemma measurable_gridOf_add (φ : ℝ) : Measurable fun α : ℝ => gridOf (α + φ) := by
  unfold gridOf; fun_prop

/-- **Upper bound**: the rotations of an event that avoids `S`. -/
lemma integral_event_le {E : Set ℝ} (hE : MeasurableSet E) (L : ArcL) (hL : Merged L) (φ : ℝ)
    (h : ∀ α ∈ E, gridOf (α + φ) ∉ setC L) :
    ∫ α in (0 : ℝ)..(2 * π), E.indicator 1 α ≤ (2 * π / G) * (G - measure L) := by
  have hint1 : IntervalIntegrable (E.indicator (1 : ℝ → ℝ)) volume 0 (2 * π) := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    · exact (measurable_one.indicator hE).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun α => by
        by_cases hα : α ∈ E <;> simp [hα]
  have hmS : Measurable fun α : ℝ => (setC L).indicator (1 : ℝ → ℝ) (gridOf (α + φ)) :=
    (measurable_one.indicator (measurableSet_setC L)).comp (measurable_gridOf_add φ)
  have hint2 : IntervalIntegrable (fun α => 1 - (setC L).indicator (1 : ℝ → ℝ) (gridOf (α + φ)))
      volume 0 (2 * π) := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    · exact (measurable_const.sub hmS).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun α => by
        by_cases hα : gridOf (α + φ) ∈ setC L <;> simp [hα]
  calc ∫ α in (0 : ℝ)..(2 * π), E.indicator 1 α
      ≤ ∫ α in (0 : ℝ)..(2 * π), (1 - (setC L).indicator 1 (gridOf (α + φ))) := by
        apply intervalIntegral.integral_mono_on (by positivity) hint1 hint2
        intro α _
        by_cases hα : α ∈ E
        · rw [indicator_of_mem hα, indicator_of_not_mem (h α hα)]; simp
        · rw [indicator_of_not_mem hα]
          by_cases hs : gridOf (α + φ) ∈ setC L <;> simp [hs]
    _ = (2 * π / G) * (G - measure L) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmS.aestronglyMeasurable
            (Filter.Eventually.of_forall fun α => by
              by_cases hα : gridOf (α + φ) ∈ setC L <;> simp [hα])),
          intervalIntegral.integral_const, integral_indicator_setC_gridOf L hL φ]
        have : (G : ℝ) ≠ 0 := by rw [G_real]; norm_num
        simp only [sub_zero, smul_eq_mul, mul_one]
        field_simp
        ring

/-- **Lower bound**: an event containing the rotations into `S`, up to a countable set. -/
lemma le_integral_event {E : Set ℝ} (hE : MeasurableSet E) (S : Set ℝ) (hS : MeasurableSet S)
    (hper : ∀ x : ℝ, x + (G : ℝ) ∈ S ↔ x ∈ S) (N : Set ℝ) (hN : N.Countable) (φ : ℝ)
    (h : ∀ α, gridOf (α + φ) ∈ S → α ∉ N → α ∈ E) :
    (2 * π / G) * (volume (S ∩ Ico 0 (G : ℝ))).toReal ≤ ∫ α in (0 : ℝ)..(2 * π), E.indicator 1 α := by
  rw [← integral_indicator_gridOf hS hper φ]
  have hmS : Measurable fun α : ℝ => S.indicator (1 : ℝ → ℝ) (gridOf (α + φ)) :=
    (measurable_one.indicator hS).comp (measurable_gridOf_add φ)
  have hint1 : IntervalIntegrable (fun α => S.indicator (1 : ℝ → ℝ) (gridOf (α + φ))) volume 0 (2 * π) :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmS.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by by_cases hα : gridOf (α + φ) ∈ S <;> simp [hα])
  have hint2 : IntervalIntegrable (E.indicator (1 : ℝ → ℝ)) volume 0 (2 * π) :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_one.indicator hE).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by by_cases hα : α ∈ E <;> simp [hα])
  apply intervalIntegral.integral_mono_ae_restrict (by positivity) hint1 hint2
  have hNnull : volume N = 0 := hN.measure_zero volume
  have : ∀ᵐ α ∂volume, α ∉ N := by
    rw [ae_iff]; simpa using hNnull
  refine ae_restrict_of_ae (this.mono fun α hα => ?_)
  dsimp only
  by_cases hs : gridOf (α + φ) ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem (h α hs hα)]; simp
  · rw [indicator_of_not_mem hs]
    by_cases hα' : α ∈ E <;> simp [hα']

end FourteenCover.CA
