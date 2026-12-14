/-
# Taylor bounds for sin and cos (copied from TwelveCover)
-/
import FourteenCover.Imports

noncomputable section

open Set
open scoped Real

namespace FourteenCover

/-! ### Taylor bounds -/

/-- `x − x³/6 ≤ sin x` for `x ≥ 0`. -/
lemma sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : Monotone (fun y => Real.sin y - (y - y ^ 3 / 6)) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => Real.cos y - (1 - y ^ 2 / 2))
    · intro y
      have h := (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6))
      convert h using 1
      norm_num
      ring
    · exact Pi.le_def.mpr fun y => by
        simp only [Pi.zero_apply]; linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have := hmono hx
  simp only [Real.sin_zero] at this
  norm_num at this
  linarith

/-- `cos x ≤ 1 − x²/2 + x⁴/24`. -/
lemma cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun t => -t + t ^ 3 / 6 + Real.sin t)
      · exact (Continuous.continuousOn (by fun_prop))
      · intro t _
        have h := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))
        refine HasDerivAt.hasDerivWithinAt ?_
        convert h using 1
        norm_num
        ring
      · intro t ht
        rw [interior_Ici] at ht
        have := sin_ge_cubic (le_of_lt ht)
        linarith
    have := hmono (left_mem_Ici) (mem_Ici.mpr hy) hy
    simp only [Real.cos_zero] at this
    norm_num at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rw [Real.cos_neg] at this
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [e2, e4] at this
    exact this

/-- `sin x ≤ x − x³/6 + x⁵/120` for `x ≥ 0`. -/
lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : Monotone (fun y => y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
    · intro y
      have h := ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y))
      convert h using 1
      norm_num
      ring
    · exact Pi.le_def.mpr fun y => by
        simp only [Pi.zero_apply]; linarith [cos_le_quartic y]
  have := hmono hx
  simp only [Real.sin_zero] at this
  norm_num at this
  linarith

/-- `1 − x²/2 + x⁴/24 − x⁶/720 ≤ cos x`. -/
lemma cos_ge_sextic (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have key : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
    intro y hy
    have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
        (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
      · exact (Continuous.continuousOn (by fun_prop))
      · intro t _
        have h := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))
        refine HasDerivAt.hasDerivWithinAt ?_
        convert h using 1
        norm_num
        ring
      · intro t ht
        rw [interior_Ici] at ht
        have := sin_le_quintic (le_of_lt ht)
        linarith
    have := hmono (left_mem_Ici) (mem_Ici.mpr hy) hy
    simp only [Real.cos_zero] at this
    norm_num at this
    linarith
  rcases le_total 0 x with hx | hx
  · exact key x hx
  · have := key (-x) (by linarith)
    rw [Real.cos_neg] at this
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    have e6 : (-x) ^ 6 = x ^ 6 := by ring
    rw [e2, e4, e6] at this
    exact this


end FourteenCover
