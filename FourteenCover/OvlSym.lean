import FourteenCover.BB
import FourteenCover.KSym
import FourteenCover.TestPts
import FCComp.Sym

/-!
# The conjugation symmetry of the overlap

The weighted set of test points is invariant under the complex conjugation (checked on the data),
hence so are `M` and `M₂`; `K` and `K₂` are invariant since the price and the loss density are.
So `Ω(v̄, w̄) = Ω(v, w)` and `Ω̄(v̄, w̄) = Ω̄(v, w)`.
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open CA

lemma tpt_conjT (t : ℤ × ℤ × ℕ) : tpt (conjT t) = conj (tpt t) := by
  apply Complex.ext
  · simp only [tpt, conjT, Complex.conj_re]; push_cast; ring
  · simp only [tpt, conjT, Complex.conj_im]; push_cast; ring

/-- The conjugated test points are a permutation of the test points (checked by evaluation). -/
theorem conjCheck_ok : conjCheck = true := by native_decide

lemma testData_conj_perm : (testData.map conjT).Perm testData := by
  have h := conjCheck_ok
  unfold conjCheck at h
  exact of_decide_eq_true h

/-- Sums over the test points are invariant under the conjugation of the points. -/
lemma sum_testData_conj (g : ℂ → ℕ → ℝ) :
    (testData.map fun t => g (conj (tpt t)) t.2.2).sum = (testData.map fun t => g (tpt t) t.2.2).sum := by
  have e : (testData.map fun t => g (conj (tpt t)) t.2.2) =
      ((testData.map conjT).map fun t => g (tpt t) t.2.2) := by
    rw [List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    simp only [Function.comp_apply, tpt_conjT]
    rfl
  rw [e]
  exact (List.Perm.map _ testData_conj_perm).sum_eq

/-- A sum over the test points as a list sum. -/
lemma sum_TY_eq (g : ℂ → ℕ → ℝ) :
    (∑ i : TY, g (yPt i) (testData.get i).2.2) = (testData.map fun t => g (tpt t) t.2.2).sum := by
  simp_rw [yPt_eq, List.get_eq_getElem]
  exact Fin.sum_univ_get' testData (fun t => g (tpt t) t.2.2)

lemma Mfun_eq_list (x : ℂ) :
    Mfun x = (testData.map fun t => if 1 < torusDist (tpt t) x then ((t.2.2 : ℕ) : ℝ) / 2 ^ 40 else 0).sum := by
  have h := sum_TY_eq (fun y n => if 1 < torusDist y x then (n : ℝ) / 2 ^ 40 else 0)
  simp only at h
  rw [← h]
  unfold Mfun
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CovY, wY_eq]

lemma M2fun_eq_list (v w : ℂ) :
    M2fun v w = (testData.map fun t =>
      if 1 < torusDist (tpt t) v ∨ 1 < torusDist (tpt t) w then ((t.2.2 : ℕ) : ℝ) / 2 ^ 40 else 0).sum := by
  have h := sum_TY_eq (fun y n => if 1 < torusDist y v ∨ 1 < torusDist y w then (n : ℝ) / 2 ^ 40 else 0)
  simp only at h
  rw [← h]
  unfold M2fun
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CovY, wY_eq]

lemma torusDist_conj_left (y x : ℂ) : torusDist y (conj x) = torusDist (conj y) x := by
  rw [← torusDist_conj (conj y) x, Complex.conj_conj]

lemma Mfun_conj (x : ℂ) : Mfun (conj x) = Mfun x := by
  rw [Mfun_eq_list, Mfun_eq_list]
  simp_rw [torusDist_conj_left]
  exact sum_testData_conj (fun y n => if 1 < torusDist y x then (n : ℝ) / 2 ^ 40 else 0)

lemma M2fun_conj (v w : ℂ) : M2fun (conj v) (conj w) = M2fun v w := by
  rw [M2fun_eq_list, M2fun_eq_list]
  simp_rw [torusDist_conj_left]
  exact sum_testData_conj (fun y n => if 1 < torusDist y v ∨ 1 < torusDist y w then (n : ℝ) / 2 ^ 40 else 0)

lemma K2fun_eq_interval (v w : ℂ) : K2fun v w = ∫ θ in (0 : ℝ)..(2 * π), K2Integrand ((v, w), θ) := by
  unfold K2fun; exact setIntegral_Ico_eq_interval (by positivity)

lemma K2fun_conj (v w : ℂ) : K2fun (conj v) (conj w) = K2fun v w := by
  rw [K2fun_eq_interval, K2fun_eq_interval]
  have h : ∀ θ : ℝ, K2Integrand ((conj v, conj w), θ) = K2Integrand ((v, w), -θ) := by
    intro θ; rw [← K2Integrand_conj v w (-θ), neg_neg]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg (fun θ => K2Integrand ((v, w), θ))]
  have := (K2Integrand_periodic v w).intervalIntegral_add_eq (-(2 * π)) 0
  rw [show -(2 * π) + 2 * π = 0 by ring, zero_add] at this
  rw [neg_zero, this]

lemma Omega_conj (v w : ℂ) : Omega (conj v) (conj w) = Omega v w := by
  unfold Omega ffun f2fun
  rw [Kfun_conj, Kfun_conj, Mfun_conj, Mfun_conj, K2fun_conj, M2fun_conj]

lemma conj_rot (α : ℝ) (z : ℂ) : conj (rot α z) = rot (-α) (conj z) := by
  unfold rot
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

lemma Omega_rot_periodic (v w : ℂ) :
    Function.Periodic (fun α => Omega (rot α v) (rot α w)) (2 * π) := by
  intro α
  have h1 := rot_periodic v α
  have h2 := rot_periodic w α
  simp only at h1 h2 ⊢
  rw [h1, h2]

/-- **The conjugation symmetry of the averaged overlap.** -/
theorem Obar_conj (v w : ℂ) : Obar (conj v) (conj w) = Obar v w := by
  unfold Obar
  congr 1
  have h : ∀ α : ℝ, Omega (rot α (conj v)) (rot α (conj w)) = Omega (rot (-α) v) (rot (-α) w) := by
    intro α
    rw [← Omega_conj (rot (-α) v) (rot (-α) w), conj_rot, conj_rot, neg_neg]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg (fun α => Omega (rot α v) (rot α w))]
  have := (Omega_rot_periodic v w).intervalIntegral_add_eq (-(2 * π)) 0
  rw [show -(2 * π) + 2 * π = 0 by ring, zero_add] at this
  rw [neg_zero, this]

end FourteenCover
