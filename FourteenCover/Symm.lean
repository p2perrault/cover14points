import FourteenCover.Average
import FourteenCover.Fold

/-!
# Symmetries: the rotation by `π/3` and the complex conjugation

Both map the lattice `Λ` onto itself, fix the price and the loss density, and (by the
structure of the certificate) the weighted set of test points.
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real ENNReal

namespace FourteenCover

/-- `e^{iπ/3} = 1/2 + i √3/2`. -/
lemma exp_pi_div_three : Complex.exp (↑(π / 3) * Complex.I) = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

lemma exp_neg_pi_div_three : Complex.exp (↑(-(π / 3)) * Complex.I) = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]

lemma rot_pi3_re (z : ℂ) : (rot (π / 3) z).re = z.re / 2 - Real.sqrt 3 / 2 * z.im := by
  unfold rot; rw [exp_pi_div_three]; simp; ring

lemma rot_pi3_im (z : ℂ) : (rot (π / 3) z).im = Real.sqrt 3 / 2 * z.re + z.im / 2 := by
  unfold rot; rw [exp_pi_div_three]; simp; ring

lemma rot_npi3_re (z : ℂ) : (rot (-(π / 3)) z).re = z.re / 2 + Real.sqrt 3 / 2 * z.im := by
  unfold rot; rw [exp_neg_pi_div_three]; simp; ring

lemma rot_npi3_im (z : ℂ) : (rot (-(π / 3)) z).im = -(Real.sqrt 3 / 2) * z.re + z.im / 2 := by
  unfold rot; rw [exp_neg_pi_div_three]; simp; ring

lemma rot_pi3_latticePt (m n : ℤ) : rot (π / 3) (latticePt m n) = latticePt (-n) (m + n) := by
  have h3 := sqrt3_mul_self
  apply Complex.ext
  · rw [rot_pi3_re]; simp only [latticePt_re, latticePt_im]; push_cast
    have : Real.sqrt 3 / 2 * (Real.sqrt 3 * n) = (Real.sqrt 3 * Real.sqrt 3) * n / 2 := by ring
    rw [this, h3]; ring
  · rw [rot_pi3_im]; simp only [latticePt_re, latticePt_im]; push_cast; ring

lemma rot_npi3_latticePt (m n : ℤ) : rot (-(π / 3)) (latticePt m n) = latticePt (m + n) (-m) := by
  have h3 := sqrt3_mul_self
  apply Complex.ext
  · rw [rot_npi3_re]; simp only [latticePt_re, latticePt_im]; push_cast
    have : Real.sqrt 3 / 2 * (Real.sqrt 3 * n) = (Real.sqrt 3 * Real.sqrt 3) * n / 2 := by ring
    rw [this, h3]; ring
  · rw [rot_npi3_im]; simp only [latticePt_re, latticePt_im]; push_cast; ring

lemma conj_latticePt (m n : ℤ) : conj (latticePt m n) = latticePt (m + n) (-n) := by
  apply Complex.ext <;> simp [latticePt_re, latticePt_im] <;> ring

lemma rot_inj (α : ℝ) {z w : ℂ} (h : rot α z = rot α w) : z = w := by
  have := congrArg (rot (-α)) h
  rwa [rot_neg_rot, rot_neg_rot] at this

/-! ### The torus distance -/

/-- The bijection of the lattice induced by the rotation by `π/3`. -/
def rotIdx : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The bijection of the lattice induced by the conjugation. -/
def conjIdx : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, -p.2)
  invFun p := (p.1 + p.2, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma torusDist_rot (x y : ℂ) : torusDist (rot (π / 3) x) (rot (π / 3) y) = torusDist x y := by
  unfold torusDist
  have h : ∀ p : ℤ × ℤ, ‖rot (π / 3) x - rot (π / 3) y - latticePt p.1 p.2‖ =
      ‖x - y - latticePt (rotIdx.symm p).1 (rotIdx.symm p).2‖ := by
    intro p
    have e : latticePt p.1 p.2 = rot (π / 3) (latticePt (rotIdx.symm p).1 (rotIdx.symm p).2) := by
      simp only [rotIdx, Equiv.coe_fn_symm_mk]; rw [rot_pi3_latticePt]; congr 1 <;> ring
    rw [e, ← rot_sub, ← rot_sub, norm_rot]
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun q : ℤ × ℤ => ‖x - y - latticePt q.1 q.2‖) rotIdx.symm

lemma torusDist_conj (x y : ℂ) : torusDist (conj x) (conj y) = torusDist x y := by
  unfold torusDist
  have h : ∀ p : ℤ × ℤ, ‖conj x - conj y - latticePt p.1 p.2‖ =
      ‖x - y - latticePt (conjIdx.symm p).1 (conjIdx.symm p).2‖ := by
    intro p
    have e : latticePt p.1 p.2 = conj (latticePt (conjIdx.symm p).1 (conjIdx.symm p).2) := by
      simp only [conjIdx, Equiv.coe_fn_symm_mk]; rw [conj_latticePt]; congr 1 <;> ring
    rw [e, ← map_sub, ← map_sub, Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.abs_conj]
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun q : ℤ × ℤ => ‖x - y - latticePt q.1 q.2‖) conjIdx.symm

/-! ### The radial function -/

lemma inner2_eq (u c : ℂ) : inner2 u c = (conj u * c).re := by
  unfold inner2; simp

lemma dir_eq_exp (θ : ℝ) : dir θ = Complex.exp (↑θ * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

lemma dir_add_rot (θ α : ℝ) : dir (θ + α) = rot α (dir θ) := by
  rw [dir_eq_exp, dir_eq_exp, rot, ← Complex.exp_add]; congr 1; push_cast; ring

lemma inner2_rot (α : ℝ) (u c : ℂ) : inner2 (rot α u) (rot α c) = inner2 u c := by
  rw [inner2_eq, inner2_eq, rot, rot, map_mul]
  have h : conj (Complex.exp (↑α * Complex.I)) * Complex.exp (↑α * Complex.I) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    rw [show (↑α * -Complex.I + ↑α * Complex.I : ℂ) = 0 by ring, Complex.exp_zero]
  calc (conj (Complex.exp (↑α * Complex.I)) * conj u * (Complex.exp (↑α * Complex.I) * c)).re
      = ((conj (Complex.exp (↑α * Complex.I)) * Complex.exp (↑α * Complex.I)) * (conj u * c)).re := by
        ring_nf
    _ = (conj u * c).re := by rw [h, one_mul]

lemma normSq_rot (α : ℝ) (c : ℂ) : Complex.normSq (rot α c) = Complex.normSq c := by
  rw [← Complex.sq_abs, ← Complex.sq_abs, ← Complex.norm_eq_abs, ← Complex.norm_eq_abs, norm_rot]

lemma rhoTerm_rot (α : ℝ) (c : ℂ) (θ : ℝ) : rhoTerm (rot α c) (θ + α) = rhoTerm c θ := by
  unfold rhoTerm; rw [dir_add_rot, inner2_rot, normSq_rot]

lemma dir_neg (θ : ℝ) : dir (-θ) = conj (dir θ) := by
  apply Complex.ext <;> simp [dir, Real.cos_neg, Real.sin_neg]

lemma inner2_conj (u c : ℂ) : inner2 (conj u) (conj c) = inner2 u c := by
  unfold inner2; simp

lemma rhoTerm_conj (c : ℂ) (θ : ℝ) : rhoTerm (conj c) (-θ) = rhoTerm c θ := by
  unfold rhoTerm; rw [dir_neg, inner2_conj, Complex.normSq_conj]

lemma rho_rot (v : ℂ) (θ : ℝ) : rho (rot (π / 3) v) (θ + π / 3) = rho v θ := by
  unfold rho
  have h : ∀ p : ℤ × ℤ, rhoTerm (rot (π / 3) v + latticePt p.1 p.2) (θ + π / 3) =
      rhoTerm (v + latticePt (rotIdx.symm p).1 (rotIdx.symm p).2) θ := by
    intro p
    have e : latticePt p.1 p.2 = rot (π / 3) (latticePt (rotIdx.symm p).1 (rotIdx.symm p).2) := by
      simp only [rotIdx, Equiv.coe_fn_symm_mk]; rw [rot_pi3_latticePt]; congr 1 <;> ring
    rw [e, ← rot_add, rhoTerm_rot]
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun q : ℤ × ℤ => rhoTerm (v + latticePt q.1 q.2) θ) rotIdx.symm

lemma rho_conj (v : ℂ) (θ : ℝ) : rho (conj v) (-θ) = rho v θ := by
  unfold rho
  have h : ∀ p : ℤ × ℤ, rhoTerm (conj v + latticePt p.1 p.2) (-θ) =
      rhoTerm (v + latticePt (conjIdx.symm p).1 (conjIdx.symm p).2) θ := by
    intro p
    have e : latticePt p.1 p.2 = conj (latticePt (conjIdx.symm p).1 (conjIdx.symm p).2) := by
      simp only [conjIdx, Equiv.coe_fn_symm_mk]; rw [conj_latticePt]; congr 1 <;> ring
    rw [e, ← map_add, rhoTerm_conj]
  simp_rw [h]
  exact Equiv.iInf_comp (g := fun q : ℤ × ℤ => rhoTerm (v + latticePt q.1 q.2) θ) conjIdx.symm

/-! ### Price and loss density -/

lemma foldAngle_add_pi3 (θ : ℝ) : foldAngle (θ + π / 3) = foldAngle θ := by
  have := foldAngle_add_int_mul θ 1
  rwa [Int.cast_one, one_mul] at this

lemma foldAngle_neg (θ : ℝ) : foldAngle (-θ) = foldAngle θ := by
  set j : ℤ := round (θ / (π / 3)) with hj
  have h1 : foldAngle θ = |θ - j * (π / 3)| := by
    unfold foldAngle; rw [← hj]; ring_nf
  have h2 : |θ - j * (π / 3)| ≤ π / 6 := h1 ▸ foldAngle_le θ
  have h3 : |-θ - ((-j : ℤ) : ℝ) * (π / 3)| ≤ π / 6 := by
    rw [show -θ - ((-j : ℤ) : ℝ) * (π / 3) = -(θ - j * (π / 3)) by push_cast; ring, abs_neg]; exact h2
  rw [foldAngle_eq_of_near (-θ) (-j) h3, h1,
    show -θ - ((-j : ℤ) : ℝ) * (π / 3) = -(θ - j * (π / 3)) by push_cast; ring, abs_neg]

lemma price_add_pi3 (θ : ℝ) : price (θ + π / 3) = price θ := by
  unfold price; rw [foldAngle_add_pi3]

lemma price_neg (θ : ℝ) : price (-θ) = price θ := by
  unfold price; rw [foldAngle_neg]

lemma hexR_add_pi3 (θ : ℝ) : hexR (θ + π / 3) = hexR θ := by
  unfold hexR; rw [foldAngle_add_pi3]

lemma hexR_neg (θ : ℝ) : hexR (-θ) = hexR θ := by
  unfold hexR; rw [foldAngle_neg]

lemma PhiF_add_pi3 (θ : ℝ) (r : ℝ≥0∞) : PhiF (θ + π / 3) r = PhiF θ r := by
  unfold PhiF; rw [hexR_add_pi3]

lemma PhiF_neg (θ : ℝ) (r : ℝ≥0∞) : PhiF (-θ) r = PhiF θ r := by
  unfold PhiF; rw [hexR_neg]

/-! ### The integrands -/

lemma KIntegrand_rot (x : ℂ) (θ : ℝ) :
    KIntegrand (rot (π / 3) x, θ + π / 3) = KIntegrand (x, θ) := by
  unfold KIntegrand; simp only; rw [rho_rot, price_add_pi3, PhiF_add_pi3]

lemma KIntegrand_conj (x : ℂ) (θ : ℝ) : KIntegrand (conj x, -θ) = KIntegrand (x, θ) := by
  unfold KIntegrand; simp only; rw [rho_conj, price_neg, PhiF_neg]

lemma K2Integrand_rot (x y : ℂ) (θ : ℝ) :
    K2Integrand ((rot (π / 3) x, rot (π / 3) y), θ + π / 3) = K2Integrand ((x, y), θ) := by
  unfold K2Integrand; simp only; rw [rho_rot, rho_rot, price_add_pi3, PhiF_add_pi3]

lemma K2Integrand_conj (x y : ℂ) (θ : ℝ) :
    K2Integrand ((conj x, conj y), -θ) = K2Integrand ((x, y), θ) := by
  unfold K2Integrand; simp only; rw [rho_conj, rho_conj, price_neg, PhiF_neg]

lemma price_periodic : Function.Periodic price (2 * π) := by
  intro θ; unfold price; rw [foldAngle_add_two_pi]

lemma PhiF_periodic (r : ℝ≥0∞) : Function.Periodic (fun θ => PhiF θ r) (2 * π) := by
  intro θ; simp only; unfold PhiF; rw [hexR_periodic]

lemma KIntegrand_periodic (x : ℂ) : Function.Periodic (fun θ => KIntegrand (x, θ)) (2 * π) := by
  intro θ; simp only; unfold KIntegrand; simp only; rw [rho_periodic, price_periodic]
  rw [show PhiF (θ + 2 * π) (rho x θ) = PhiF θ (rho x θ) from PhiF_periodic _ θ]

lemma K2Integrand_periodic (x y : ℂ) :
    Function.Periodic (fun θ => K2Integrand ((x, y), θ)) (2 * π) := by
  intro θ; simp only; unfold K2Integrand; simp only; rw [rho_periodic, rho_periodic, price_periodic]
  rw [show PhiF (θ + 2 * π) (max (rho x θ) (rho y θ)) = PhiF θ (max (rho x θ) (rho y θ)) from
    PhiF_periodic _ θ]

end FourteenCover
