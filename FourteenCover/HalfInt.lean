/-
# Integrals over the directions

* `integral_halfTanSq`: `∫₀^{2π} ½ tan² φ(θ) dθ = 2√3 − π`, the area of a hole;
* `integral_halfHexSq`: `∫₀^{2π} ½ h(θ)² dθ = 2√3`, the area of the hexagon `V`.

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Fold
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

lemma setIntegral_Ico_eq_intervalIntegral (f : ℝ → ℝ) {a b : ℝ} (h : a ≤ b) :
    ∫ x in Ico a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le h, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

lemma tan_nonneg_of_mem {φ : ℝ} (h0 : 0 ≤ φ) (h6 : φ ≤ π / 6) : 0 ≤ Real.tan φ :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [Real.pi_pos])

lemma continuousOn_tan_Icc : ContinuousOn Real.tan (Icc 0 (π / 6)) :=
  Real.continuousOn_tan_Ioo.mono fun x hx => ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩

/-- `∫₀^b tan² = tan b − b` for `0 ≤ b ≤ π/6`. -/
lemma integral_tan_sq {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ π / 6) :
    ∫ x in (0 : ℝ)..b, Real.tan x ^ 2 = Real.tan b - b := by
  have hderiv : ∀ x ∈ uIcc 0 b, HasDerivAt (fun x => Real.tan x - x) (Real.tan x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hb0] at hx
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩).ne'
    have h := (Real.hasDerivAt_tan hcos).sub (hasDerivAt_id x)
    convert h using 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    have := Real.sin_sq_add_cos_sq x
    linarith
  have hcont : ContinuousOn (fun x => Real.tan x ^ 2) (uIcc 0 b) := by
    rw [uIcc_of_le hb0]
    exact (continuousOn_tan_Icc.mono (Icc_subset_Icc le_rfl hb)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [Real.tan_zero]

lemma integral_halfTanSq_fold :
    ∫ φ in (0 : ℝ)..(π / 6), Real.tan φ ^ 2 / 2 = (Real.tan (π / 6) - π / 6) / 2 := by
  rw [intervalIntegral.integral_div, integral_tan_sq (by positivity) le_rfl]

/-- The area of a hole: `∫₀^{2π} ½ tan² φ(θ) dθ = 2√3 − π`. -/
lemma integral_halfTanSq :
    ∫ θ in Ico 0 (2 * π), Real.tan (foldAngle θ) ^ 2 / 2 = holeArea := by
  rw [setIntegral_Ico_eq_intervalIntegral _ (by positivity)]
  have hg : ContinuousOn (fun φ => Real.tan φ ^ 2 / 2) (Icc 0 (π / 6)) :=
    (continuousOn_tan_Icc.pow 2).div_const 2
  rw [integral_foldAngle hg, integral_halfTanSq_fold, Real.tan_pi_div_six]
  unfold holeArea
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith

/-- `∫₀^{2π} ½ h(θ)² dθ = 2√3`. -/
lemma integral_halfHexSq : ∫ θ in Ico 0 (2 * π), hexR θ ^ 2 / 2 = 2 * Real.sqrt 3 := by
  have hpt : ∀ θ, hexR θ ^ 2 / 2 = 1 / 2 + Real.tan (foldAngle θ) ^ 2 / 2 := by
    intro θ
    have hc := cos_foldAngle_pos θ
    unfold hexR
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  simp_rw [hpt]
  have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ) / 2) (Ico 0 (2 * π)) := by
    exact integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  have hint2 : IntegrableOn (fun θ => Real.tan (foldAngle θ) ^ 2 / 2) (Ico 0 (2 * π)) := by
    by_contra hni
    have := integral_halfTanSq
    rw [integral_undef hni] at this
    unfold holeArea at this
    have h3 : 1.7 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [Real.pi_lt_d6]
  rw [integral_add hint1 hint2, integral_halfTanSq, setIntegral_const, Real.volume_Ico]
  unfold holeArea
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

end FourteenCover
