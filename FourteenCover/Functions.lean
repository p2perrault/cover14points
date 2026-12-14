/-
# The functions of the pair bound (Section 6 of the paper)

For the certificate of `Certificate.lean`:
* `KIntegrand`, `Kfun x = ∫_{Cov_x} (ϖ − Φ(θ, ρ_x))₊`;
* `CovY i x`: the point `x` covers the test point `i` (`d(y_i, x) > 1`), `Mfun x = Σ_{i covered} μ_i`;
* `ffun = K + M`;
* `K2Integrand`, `K2fun`, `M2fun`, `f2fun`: the same for two points acting together;
* `Omega v w = f(v) + f(w) − f₂(v, w)`, the overlap.

Proved here: measurability and the bounds `0 ≤ f, f₂ ≤ P₀`.
-/
import FourteenCover.Certificate
import FourteenCover.LossIdentity

noncomputable section

open Set MeasureTheory
open scoped Real ENNReal

namespace FourteenCover

/-- The integrand of `K`, as a function of `(x, θ)`. -/
def KIntegrand (p : ℂ × ℝ) : ℝ :=
  if 1 < rho p.1 p.2 then max (price p.2 - PhiF p.2 (rho p.1 p.2)) 0 else 0

/-- The shortfall `K(x) = ∫_{Cov_x} (ϖ − Φ(θ, ρ_x(θ)))₊ dθ`. -/
def Kfun (x : ℂ) : ℝ := ∫ θ in Ico 0 (2 * π), KIntegrand (x, θ)

/-- The point `x` covers the test point `i`: `d(y_i, x) > 1`. -/
abbrev CovY (i : TY) (x : ℂ) : Prop := 1 < torusDist (yPt i) x

/-- `M(x)`: the total weight of the test points covered by `x`. -/
def Mfun (x : ℂ) : ℝ := ∑ i, if CovY i x then wY i else 0

/-- `f = K + M`. -/
def ffun (x : ℂ) : ℝ := Kfun x + Mfun x

/-- The integrand of `K₂`, as a function of `((v, w), θ)`. -/
def K2Integrand (p : (ℂ × ℂ) × ℝ) : ℝ :=
  if 1 < rho p.1.1 p.2 ∨ 1 < rho p.1.2 p.2 then
    max (price p.2 - PhiF p.2 (max (rho p.1.1 p.2) (rho p.1.2 p.2))) 0 else 0

/-- `K₂(v, w)`. -/
def K2fun (v w : ℂ) : ℝ := ∫ θ in Ico 0 (2 * π), K2Integrand ((v, w), θ)

/-- `M₂(v, w)`: the total weight of the test points covered by `v` or `w`. -/
def M2fun (v w : ℂ) : ℝ := ∑ i, if CovY i v ∨ CovY i w then wY i else 0

/-- `f₂ = K₂ + M₂`. -/
def f2fun (v w : ℂ) : ℝ := K2fun v w + M2fun v w

/-- The overlap `Ω(v, w) = f(v) + f(w) − f₂(v, w)`. -/
def Omega (v w : ℂ) : ℝ := ffun v + ffun w - f2fun v w

/-! ### Measurability -/

lemma measurable_KIntegrand : Measurable KIntegrand := by
  have hPhi : Measurable fun p : ℂ × ℝ => PhiF p.2 (rho p.1 p.2) := by
    have h := measurable_PhiF_uncurry.comp (measurable_snd.prod_mk measurable_rho_uncurry)
    simpa only [Function.comp_def] using h
  unfold KIntegrand
  exact Measurable.ite (measurableSet_lt measurable_const measurable_rho_uncurry)
    (((measurable_price.comp measurable_snd).sub hPhi).max measurable_const) measurable_const

lemma measurable_rho_fst : Measurable fun p : (ℂ × ℂ) × ℝ => rho p.1.1 p.2 := by
  have h1 : Measurable fun p : (ℂ × ℂ) × ℝ => ((p.1.1, p.2) : ℂ × ℝ) := by fun_prop
  have h := measurable_rho_uncurry.comp h1
  simpa only [Function.comp_def] using h

lemma measurable_rho_snd : Measurable fun p : (ℂ × ℂ) × ℝ => rho p.1.2 p.2 := by
  have h1 : Measurable fun p : (ℂ × ℂ) × ℝ => ((p.1.2, p.2) : ℂ × ℝ) := by fun_prop
  have h := measurable_rho_uncurry.comp h1
  simpa only [Function.comp_def] using h

lemma measurable_K2Integrand : Measurable K2Integrand := by
  have hPhi : Measurable fun p : (ℂ × ℂ) × ℝ => PhiF p.2 (max (rho p.1.1 p.2) (rho p.1.2 p.2)) := by
    have h1 : Measurable fun p : (ℂ × ℂ) × ℝ =>
        ((p.2, max (rho p.1.1 p.2) (rho p.1.2 p.2)) : ℝ × ℝ≥0∞) :=
      measurable_snd.prod_mk (measurable_rho_fst.max measurable_rho_snd)
    have h := measurable_PhiF_uncurry.comp h1
    simpa only [Function.comp_def] using h
  have hpr : Measurable fun p : (ℂ × ℂ) × ℝ => price p.2 := by
    have h1 : Measurable fun p : (ℂ × ℂ) × ℝ => p.2 := by fun_prop
    have h := measurable_price.comp h1
    simpa only [Function.comp_def] using h
  have hs : MeasurableSet {p : (ℂ × ℂ) × ℝ | 1 < rho p.1.1 p.2 ∨ 1 < rho p.1.2 p.2} := by
    rw [Set.setOf_or]
    exact (measurableSet_lt measurable_const measurable_rho_fst).union
      (measurableSet_lt measurable_const measurable_rho_snd)
  unfold K2Integrand
  exact Measurable.ite hs ((hpr.sub hPhi).max measurable_const) measurable_const

lemma measurable_Kfun : Measurable Kfun := by
  have h : Kfun = fun x => ∫ θ, KIntegrand (x, θ) ∂(volume.restrict (Ico 0 (2 * π))) := rfl
  rw [h]
  exact (measurable_KIntegrand.stronglyMeasurable.integral_prod_right').measurable

lemma measurable_K2fun_uncurry : Measurable fun p : ℂ × ℂ => K2fun p.1 p.2 := by
  have h : (fun p : ℂ × ℂ => K2fun p.1 p.2) =
      fun p => ∫ θ, K2Integrand (p, θ) ∂(volume.restrict (Ico 0 (2 * π))) := rfl
  rw [h]
  exact (measurable_K2Integrand.stronglyMeasurable.integral_prod_right').measurable

lemma measurableSet_CovY (i : TY) : MeasurableSet {x | CovY i x} := by
  have h : {x | CovY i x} = {x | 1 < torusDist x (yPt i)} := by
    ext x; simp only [CovY, Set.mem_setOf_eq, torusDist_comm]
  rw [h]
  exact measurableSet_lt measurable_const (measurable_torusDist _)

lemma measurable_Mfun : Measurable Mfun := by
  unfold Mfun
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_CovY i) measurable_const measurable_const

lemma measurable_M2fun_uncurry : Measurable fun p : ℂ × ℂ => M2fun p.1 p.2 := by
  unfold M2fun
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_fst (measurableSet_CovY i)).union (measurable_snd (measurableSet_CovY i))

lemma measurable_ffun : Measurable ffun := measurable_Kfun.add measurable_Mfun

lemma measurable_f2fun_uncurry : Measurable fun p : ℂ × ℂ => f2fun p.1 p.2 :=
  measurable_K2fun_uncurry.add measurable_M2fun_uncurry

lemma measurable_Omega_uncurry : Measurable fun p : ℂ × ℂ => Omega p.1 p.2 :=
  ((measurable_ffun.comp measurable_fst).add (measurable_ffun.comp measurable_snd)).sub
    measurable_f2fun_uncurry

/-! ### Bounds -/

lemma KIntegrand_nonneg (p : ℂ × ℝ) : 0 ≤ KIntegrand p := by
  unfold KIntegrand; split_ifs <;> simp

lemma KIntegrand_le_price (p : ℂ × ℝ) : KIntegrand p ≤ price p.2 := by
  have h1 := price_nonneg p.2
  have h2 := PhiF_nonneg p.2 (rho p.1 p.2)
  unfold KIntegrand
  split_ifs
  · exact max_le (by linarith) h1
  · exact h1

lemma K2Integrand_nonneg (p : (ℂ × ℂ) × ℝ) : 0 ≤ K2Integrand p := by
  unfold K2Integrand; split_ifs <;> simp

lemma K2Integrand_le_price (p : (ℂ × ℂ) × ℝ) : K2Integrand p ≤ price p.2 := by
  have h1 := price_nonneg p.2
  have h2 := PhiF_nonneg p.2 (max (rho p.1.1 p.2) (rho p.1.2 p.2))
  unfold K2Integrand
  split_ifs
  · exact max_le (by linarith) h1
  · exact h1

lemma integrableOn_KIntegrand (v : ℂ) : IntegrableOn (fun θ => KIntegrand (v, θ)) (Ico 0 (2 * π)) := by
  have hm : Measurable fun θ : ℝ => KIntegrand (v, θ) := by
    have h := measurable_KIntegrand.comp (measurable_const.prod_mk measurable_id (f := fun _ : ℝ => v))
    simpa only [Function.comp_def, id] using h
  refine integrableOn_Ico_of_bounded hm (M := 0.0662) fun θ => ?_
  rw [abs_of_nonneg (KIntegrand_nonneg _)]
  exact (KIntegrand_le_price _).trans (price_le θ)

lemma integrableOn_K2Integrand (v w : ℂ) :
    IntegrableOn (fun θ => K2Integrand ((v, w), θ)) (Ico 0 (2 * π)) := by
  have hm : Measurable fun θ : ℝ => K2Integrand ((v, w), θ) := by
    have h := measurable_K2Integrand.comp
      (measurable_const.prod_mk measurable_id (f := fun _ : ℝ => (v, w)))
    simpa only [Function.comp_def, id] using h
  refine integrableOn_Ico_of_bounded hm (M := 0.0662) fun θ => ?_
  rw [abs_of_nonneg (K2Integrand_nonneg _)]
  exact (K2Integrand_le_price _).trans (price_le θ)

lemma Kfun_nonneg (x : ℂ) : 0 ≤ Kfun x :=
  setIntegral_nonneg measurableSet_Ico fun θ _ => KIntegrand_nonneg _

lemma Kfun_le (x : ℂ) : Kfun x ≤ ∫ θ in Ico 0 (2 * π), price θ :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => KIntegrand_nonneg _)
    integrableOn_price (Filter.Eventually.of_forall fun θ => KIntegrand_le_price (x, θ))

lemma K2fun_nonneg (v w : ℂ) : 0 ≤ K2fun v w :=
  setIntegral_nonneg measurableSet_Ico fun θ _ => K2Integrand_nonneg _

lemma K2fun_le (v w : ℂ) : K2fun v w ≤ ∫ θ in Ico 0 (2 * π), price θ :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => K2Integrand_nonneg _)
    integrableOn_price (Filter.Eventually.of_forall fun θ => K2Integrand_le_price ((v, w), θ))

lemma Mfun_nonneg (x : ℂ) : 0 ≤ Mfun x :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [wY_nonneg]

lemma Mfun_le (x : ℂ) : Mfun x ≤ ∑ i, wY i :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp [wY_nonneg]

lemma M2fun_nonneg (v w : ℂ) : 0 ≤ M2fun v w :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [wY_nonneg]

lemma M2fun_le (v w : ℂ) : M2fun v w ≤ ∑ i, wY i :=
  Finset.sum_le_sum fun i _ => by split_ifs <;> simp [wY_nonneg]

lemma P0_eq : P0 = (∫ θ in Ico 0 (2 * π), price θ) + ∑ i, wY i := by
  rw [integral_price, sum_wY]; rfl

lemma ffun_nonneg (x : ℂ) : 0 ≤ ffun x := add_nonneg (Kfun_nonneg x) (Mfun_nonneg x)

lemma ffun_le (x : ℂ) : ffun x ≤ P0 := by
  rw [P0_eq]; exact add_le_add (Kfun_le x) (Mfun_le x)

lemma f2fun_nonneg (v w : ℂ) : 0 ≤ f2fun v w := add_nonneg (K2fun_nonneg v w) (M2fun_nonneg v w)

lemma f2fun_le (v w : ℂ) : f2fun v w ≤ P0 := by
  rw [P0_eq]; exact add_le_add (K2fun_le v w) (M2fun_le v w)

lemma P0_nonneg : 0 ≤ P0 := (ffun_nonneg 0).trans (ffun_le 0)

lemma abs_ffun_le (x : ℂ) : |ffun x| ≤ P0 :=
  abs_le.mpr ⟨by linarith [ffun_nonneg x, P0_nonneg], ffun_le x⟩

lemma abs_f2fun_le (v w : ℂ) : |f2fun v w| ≤ P0 :=
  abs_le.mpr ⟨by linarith [f2fun_nonneg v w, P0_nonneg], f2fun_le v w⟩

lemma abs_Omega_le (v w : ℂ) : |Omega v w| ≤ 2 * P0 := by
  unfold Omega
  have := ffun_nonneg v; have := ffun_le v; have := ffun_nonneg w; have := ffun_le w
  have := f2fun_nonneg v w; have := f2fun_le v w
  rw [abs_le]; constructor <;> linarith

end FourteenCover
