/-
# Measurability of the radial function and bounds for the loss density

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.HalfInt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Set MeasureTheory
open scoped Real ENNReal

namespace FourteenCover

/-! ### Measurability -/

lemma measurable_round_real : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    funext x; rw [round_eq]
  rw [h]
  exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    (Int.measurable_floor.comp (measurable_id.add_const _))

lemma measurable_foldAngle : Measurable foldAngle := by
  unfold foldAngle
  exact continuous_abs.measurable.comp (measurable_id.sub (measurable_const.mul
    (measurable_round_real.comp (measurable_id.div_const _))))

lemma measurable_hexR : Measurable hexR := by
  unfold hexR
  exact measurable_const.div (Real.measurable_cos.comp measurable_foldAngle)

lemma measurable_tan : Measurable Real.tan := by
  have h : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.measurable_sin.div Real.measurable_cos

lemma continuous_inner2_dir (c : ℂ) : Continuous fun θ : ℝ => inner2 (dir θ) c := by
  unfold inner2 dir
  fun_prop

lemma measurable_rhoTerm_uncurry (l : ℂ) :
    Measurable fun p : ℂ × ℝ => rhoTerm (p.1 + l) p.2 := by
  have hI : Measurable fun p : ℂ × ℝ => inner2 (dir p.2) (p.1 + l) := by
    unfold inner2 dir
    simp only
    fun_prop
  have hN : Measurable fun p : ℂ × ℝ => Complex.normSq (p.1 + l) := by
    exact Complex.continuous_normSq.measurable.comp (measurable_fst.add_const l)
  unfold rhoTerm
  refine Measurable.ite (measurableSet_lt measurable_const hI) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (hN.div (measurable_const.mul hI))

lemma measurable_rho_uncurry : Measurable fun p : ℂ × ℝ => rho p.1 p.2 := by
  unfold rho
  exact Measurable.iInf fun q => measurable_rhoTerm_uncurry (latticePt q.1 q.2)

lemma measurable_rho (v : ℂ) : Measurable (rho v) := by
  have h := measurable_rho_uncurry.comp (measurable_const.prod_mk measurable_id (f := fun _ : ℝ => v))
  simpa only [Function.comp_def, id] using h

lemma measurable_PhiF_uncurry : Measurable fun p : ℝ × ℝ≥0∞ => PhiF p.1 p.2 := by
  unfold PhiF
  have h1 : Measurable fun p : ℝ × ℝ≥0∞ => (min p.2 (ENNReal.ofReal (hexR p.1))).toReal :=
    ENNReal.measurable_toReal.comp
      (measurable_snd.min (ENNReal.measurable_ofReal.comp (measurable_hexR.comp measurable_fst)))
  exact ((h1.pow_const 2).sub_const 1).max measurable_const |>.div_const 2

lemma measurable_PhiF_comp {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable fun θ => PhiF θ (f θ) := by
  have h := measurable_PhiF_uncurry.comp (measurable_id.prod_mk hf)
  simpa only [Function.comp_def, id] using h

/-! ### Bounds -/

lemma PhiF_nonneg (θ : ℝ) (r : ℝ≥0∞) : 0 ≤ PhiF θ r := by
  unfold PhiF
  exact div_nonneg (le_max_right _ _) (by norm_num)

lemma hexR_pos (θ : ℝ) : 0 < hexR θ := by
  unfold hexR
  exact one_div_pos.mpr (cos_foldAngle_pos θ)

lemma hexR_sq_sub_one (θ : ℝ) : hexR θ ^ 2 - 1 = Real.tan (foldAngle θ) ^ 2 := by
  have hc := cos_foldAngle_pos θ
  unfold hexR
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  have := Real.sin_sq_add_cos_sq (foldAngle θ)
  linarith

lemma PhiF_le_halfTanSq (θ : ℝ) (r : ℝ≥0∞) : PhiF θ r ≤ Real.tan (foldAngle θ) ^ 2 / 2 := by
  unfold PhiF
  have hh := hexR_pos θ
  have h1 : (min r (ENNReal.ofReal (hexR θ))).toReal ≤ hexR θ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right r (ENNReal.ofReal (hexR θ)))
    rwa [ENNReal.toReal_ofReal hh.le] at this
  have h0 : 0 ≤ (min r (ENNReal.ofReal (hexR θ))).toReal := ENNReal.toReal_nonneg
  have h2 : (min r (ENNReal.ofReal (hexR θ))).toReal ^ 2 - 1 ≤ Real.tan (foldAngle θ) ^ 2 := by
    rw [← hexR_sq_sub_one]; nlinarith
  have h3 : 0 ≤ Real.tan (foldAngle θ) ^ 2 := sq_nonneg _
  have : max ((min r (ENNReal.ofReal (hexR θ))).toReal ^ 2 - 1) 0 ≤ Real.tan (foldAngle θ) ^ 2 :=
    max_le h2 h3
  linarith

lemma tan_foldAngle_sq_le (θ : ℝ) : Real.tan (foldAngle θ) ^ 2 ≤ 1 := by
  have h0 := foldAngle_nonneg θ
  have h6 := foldAngle_le θ
  have ht0 := tan_nonneg_of_mem h0 h6
  have ht : Real.tan (foldAngle θ) ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    rcases (show foldAngle θ ≤ π / 4 by linarith [Real.pi_pos]).lt_or_eq with h | h
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h).le
    · rw [h]
  nlinarith

lemma integrableOn_Ico_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) :
    IntegrableOn f (Ico 0 (2 * π)) :=
  Measure.integrableOn_of_bounded (M := M) measure_Ico_lt_top.ne hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hM θ)

lemma integrableOn_halfTanSq : IntegrableOn (fun θ => Real.tan (foldAngle θ) ^ 2 / 2) (Ico 0 (2 * π)) :=
  integrableOn_Ico_of_bounded (((measurable_tan.comp measurable_foldAngle).pow_const 2).div_const 2)
    (M := 1) fun θ => by
      rw [abs_of_nonneg (by positivity)]
      have := tan_foldAngle_sq_le θ
      linarith

end FourteenCover
