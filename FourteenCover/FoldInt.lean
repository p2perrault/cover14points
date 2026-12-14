/-
# Folding for interval-integrable functions

`integral_foldAngle'`: for `g` interval integrable on `[0, π/6]`,
`∫₀^{2π} g(φ(θ)) dθ = 12 ∫₀^{π/6} g` (the version of `integral_foldAngle` without continuity).

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Fold

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

/-- **Folding** for an interval-integrable `g`: `∫₀^{2π} g(φ(θ)) dθ = 12 ∫₀^{π/6} g`. -/
lemma integral_foldAngle' {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (π / 6)) :
    ∫ θ in (0 : ℝ)..(2 * π), g (foldAngle θ) = 12 * ∫ φ in (0 : ℝ)..(π / 6), g φ := by
  have hp : 0 < π / 6 := by positivity
  set a : ℕ → ℝ := fun m => m * (π / 6) with ha
  have hpiece : ∀ m : ℕ, (∫ θ in a m..a (m + 1), g (foldAngle θ)) = ∫ φ in (0 : ℝ)..(π / 6), g φ ∧
      IntervalIntegrable (fun θ => g (foldAngle θ)) volume (a m) (a (m + 1)) := by
    intro m
    have hle : a m ≤ a (m + 1) := by simp only [ha]; push_cast; nlinarith
    rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
    · -- even piece: φ(θ) = θ − jπ/3
      have hI : uIcc (a m) (a (m + 1)) = Icc ((j : ℤ) * (π / 3)) ((j : ℤ) * (π / 3) + π / 6) := by
        rw [uIcc_of_le hle]
        simp only [ha, hj]
        push_cast
        ring_nf
      have heq : EqOn (fun θ => g (foldAngle θ)) (fun θ => g (θ - (j : ℤ) * (π / 3)))
          (uIcc (a m) (a (m + 1))) := by
        rw [hI]
        intro θ hθ
        simp only
        rw [foldAngle_even_piece j hθ]
      have hint : IntervalIntegrable (fun θ => g (θ - (j : ℤ) * (π / 3))) volume (a m) (a (m + 1)) := by
        have h := hg.comp_sub_right ((j : ℤ) * (π / 3))
        have e1 : (0 : ℝ) + (j : ℤ) * (π / 3) = a m := by simp only [ha, hj]; push_cast; ring
        have e2 : π / 6 + (j : ℤ) * (π / 3) = a (m + 1) := by simp only [ha, hj]; push_cast; ring
        rwa [e1, e2] at h
      refine ⟨?_, hint.congr (heq.symm.mono Ioc_subset_Icc_self |>.eventuallyEq_of_mem ?_)⟩
      · rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_right]
        congr 1
        · simp only [ha, hj]; push_cast; ring
        · simp only [ha, hj]; push_cast; ring
      · exact self_mem_ae_restrict measurableSet_uIoc
    · -- odd piece: φ(θ) = (j+1)π/3 − θ
      have hI : uIcc (a m) (a (m + 1)) =
          Icc ((j : ℤ) * (π / 3) + π / 6) (((j : ℤ) + 1) * (π / 3)) := by
        rw [uIcc_of_le hle]
        simp only [ha, hj]
        push_cast
        ring_nf
      have heq : EqOn (fun θ => g (foldAngle θ)) (fun θ => g (((j : ℤ) + 1) * (π / 3) - θ))
          (uIcc (a m) (a (m + 1))) := by
        rw [hI]
        intro θ hθ
        simp only
        rw [foldAngle_odd_piece j hθ]
      have hint : IntervalIntegrable (fun θ => g (((j : ℤ) + 1) * (π / 3) - θ)) volume
          (a m) (a (m + 1)) := by
        have h := hg.comp_sub_left (((j : ℤ) + 1) * (π / 3))
        have e1 : ((j : ℤ) + 1) * (π / 3) - 0 = a (m + 1) := by simp only [ha, hj]; push_cast; ring
        have e2 : ((j : ℤ) + 1) * (π / 3) - π / 6 = a m := by simp only [ha, hj]; push_cast; ring
        rw [e1, e2] at h
        exact h.symm
      refine ⟨?_, hint.congr (heq.symm.mono Ioc_subset_Icc_self |>.eventuallyEq_of_mem ?_)⟩
      · rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_left]
        congr 1
        · simp only [ha, hj]; push_cast; ring
        · simp only [ha, hj]; push_cast; ring
      · exact self_mem_ae_restrict measurableSet_uIoc
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 12) (a := a)
    (fun m _ => (hpiece m).2)
  have h0 : a 0 = 0 := by simp [ha]
  have h12 : a 12 = 2 * π := by simp only [ha]; push_cast; ring
  rw [h0, h12] at hsum
  rw [← hsum, Finset.sum_congr rfl fun m _ => (hpiece m).1, Finset.sum_const, Finset.card_range]
  simp

end FourteenCover
