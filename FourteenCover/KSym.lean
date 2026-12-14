import FourteenCover.KFirst
import FourteenCover.KTable
import FourteenCover.KPolar

/-!
# Symmetries of `K` and the folding of the sweep

* `Kfun` is invariant under the lattice translations, the conjugation and the rotation by `π/3`;
* `IsSym σ`: `σ` is an isometry of the plane that preserves `Kfun`;
* the folding steps of `foldLoop` act on the lattice coordinates `(a, b)` (point
  `Pt a b = (a (2, 0) + b (1, √3)) / 2²⁷`) as symmetries;
* every point has an image under the point group `D₆` in the sector `0 ≤ arg ≤ π/6`;
* the angle between nearby points.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open FourteenCover.C64 FourteenCover.I64 FourteenCover.KC

/-! ### Symmetries of `Kfun` -/

lemma Kfun_eq_interval (x : ℂ) : Kfun x = ∫ θ in (0 : ℝ)..(2 * π), KIntegrand (x, θ) := by
  unfold Kfun; exact setIntegral_Ico_eq_interval (by positivity)

lemma Kfun_add_lattice (x : ℂ) (m n : ℤ) : Kfun (x + latticePt m n) = Kfun x := by
  unfold Kfun
  congr 1; ext θ; exact KIntegrand_add_lattice x m n θ

lemma Kfun_conj (x : ℂ) : Kfun (conj x) = Kfun x := by
  rw [Kfun_eq_interval, Kfun_eq_interval]
  have h : ∀ θ : ℝ, KIntegrand (conj x, θ) = KIntegrand (x, -θ) := by
    intro θ; rw [← KIntegrand_conj x (-θ), neg_neg]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_neg (fun θ => KIntegrand (x, θ))]
  have := (KIntegrand_periodic x).intervalIntegral_add_eq (-(2 * π)) 0
  rw [show -(2 * π) + 2 * π = 0 by ring, zero_add] at this
  rw [neg_zero, this]

lemma Kfun_rot (x : ℂ) : Kfun (rot (π / 3) x) = Kfun x := by
  rw [Kfun_eq_interval, Kfun_eq_interval]
  have h : ∀ θ : ℝ, KIntegrand (rot (π / 3) x, θ) = KIntegrand (x, θ + -(π / 3)) := by
    intro θ; rw [← KIntegrand_rot x (θ + -(π / 3))]; congr 2; ring
  simp_rw [h]
  exact integral_rot_shift (f := fun θ => KIntegrand (x, θ)) (KIntegrand_periodic x) _

lemma Kfun_rot_neg (x : ℂ) : Kfun (rot (-(π / 3)) x) = Kfun x := by
  rw [← Kfun_rot (rot (-(π / 3)) x), rot_rot, add_neg_cancel, rot_zero]

lemma Kfun_rot_nat (x : ℂ) : ∀ n : ℕ, Kfun (rot (n * (π / 3)) x) = Kfun x
  | 0 => by simp
  | n + 1 => by
    rw [show ((n + 1 : ℕ) : ℝ) * (π / 3) = π / 3 + n * (π / 3) by push_cast; ring, ← rot_rot, Kfun_rot,
      Kfun_rot_nat x n]

lemma Kfun_rot_int (x : ℂ) (k : ℤ) : Kfun (rot (k * (π / 3)) x) = Kfun x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast Kfun_rot_nat x n
  · have := Kfun_rot_nat (rot (-(n * (π / 3))) x) n
    rw [rot_rot, add_neg_cancel, rot_zero] at this
    push_cast
    rw [neg_mul]
    exact this.symm

lemma rot_pi (z : ℂ) : rot π z = -z := by
  unfold rot; rw [Complex.exp_pi_mul_I]; ring

lemma Kfun_neg (x : ℂ) : Kfun (-x) = Kfun x := by
  rw [← rot_pi, show π = (3 : ℤ) * (π / 3) by push_cast; ring]
  exact Kfun_rot_int x 3

/-! ### Isometries preserving `Kfun` -/

def IsSym (σ : ℂ → ℂ) : Prop := (∀ u v, ‖σ u - σ v‖ = ‖u - v‖) ∧ ∀ u, Kfun (σ u) = Kfun u

lemma isSym_id : IsSym id := ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma IsSym.comp {σ τ : ℂ → ℂ} (hσ : IsSym σ) (hτ : IsSym τ) : IsSym (σ ∘ τ) :=
  ⟨fun u v => by simp only [Function.comp]; rw [hσ.1, hτ.1], fun u => by simp only [Function.comp]; rw [hσ.2, hτ.2]⟩

lemma isSym_conj : IsSym (fun z => conj z) :=
  ⟨fun u v => by rw [← map_sub, Complex.norm_eq_abs, Complex.abs_conj, ← Complex.norm_eq_abs], Kfun_conj⟩

lemma isSym_rot3 : IsSym (rot (π / 3)) :=
  ⟨fun u v => by rw [← rot_sub, norm_rot], Kfun_rot⟩

lemma isSym_transl (m n : ℤ) : IsSym (fun z => z + latticePt m n) :=
  ⟨fun u v => by congr 1; ring, fun u => Kfun_add_lattice u m n⟩

lemma isSym_neg : IsSym (fun z => -z) :=
  ⟨fun u v => by rw [show -u - -v = -(u - v) by ring, norm_neg], Kfun_neg⟩

lemma isSym_refl30 : IsSym (fun z => rot (π / 3) (conj z)) := isSym_rot3.comp isSym_conj

lemma isSym_reflx : IsSym (fun z => latticePt 1 0 - conj z) := by
  have h := (isSym_transl 1 0).comp (isSym_neg.comp isSym_conj)
  have e : (fun z => latticePt 1 0 - conj z) = (fun z => z + latticePt 1 0) ∘ ((fun z => -z) ∘ fun z => conj z) := by
    funext z; simp only [Function.comp]; ring
  rw [e]; exact h

/-! ### Lattice coordinates -/

/-- The point `(a (2, 0) + b (1, √3)) / 2²⁷`. -/
def Pt (a b : ℤ) : ℂ := ⟨(2 * a + b) / 2 ^ 27, Real.sqrt 3 * b / 2 ^ 27⟩

lemma Pt_re (a b : ℤ) : (Pt a b).re = (2 * a + b) / 2 ^ 27 := rfl
lemma Pt_im (a b : ℤ) : (Pt a b).im = Real.sqrt 3 * b / 2 ^ 27 := rfl

lemma conj_Pt (a b : ℤ) : conj (Pt a b) = Pt (a + b) (-b) := by
  apply Complex.ext
  · simp only [Complex.conj_re, Pt_re]; push_cast; ring
  · simp only [Complex.conj_im, Pt_im]; push_cast; ring

lemma refl30_Pt (a b : ℤ) : rot (π / 3) (conj (Pt a b)) = Pt b a := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · rw [rot_pi3_re]; simp only [Complex.conj_re, Complex.conj_im, Pt_re, Pt_im]
    have : Real.sqrt 3 / 2 * -(Real.sqrt 3 * b / 2 ^ 27) = -(Real.sqrt 3 * Real.sqrt 3) * b / 2 ^ 28 := by ring
    rw [this, h3]; ring
  · rw [rot_pi3_im]; simp only [Complex.conj_re, Complex.conj_im, Pt_re, Pt_im]; ring

lemma reflx_Pt (a b : ℤ) : latticePt 1 0 - conj (Pt a b) = Pt (2 ^ 27 - a - b) b := by
  apply Complex.ext
  · simp only [Complex.sub_re, latticePt_re, Complex.conj_re, Pt_re]; push_cast; ring
  · simp only [Complex.sub_im, latticePt_im, Complex.conj_im, Pt_im]; push_cast; ring

lemma transl_Pt (a b m n : ℤ) : Pt a b + latticePt m n = Pt (a + m * 2 ^ 27) (b + n * 2 ^ 27) := by
  apply Complex.ext
  · simp only [Complex.add_re, latticePt_re, Pt_re]; push_cast; ring
  · simp only [Complex.add_im, latticePt_im, Pt_im]; push_cast; ring

lemma norm_Pt_sq (a b : ℤ) : ‖Pt a b‖ ^ 2 = ((2 * a + b) ^ 2 + 3 * b ^ 2 : ℤ) / 2 ^ 54 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply, Pt_re, Pt_im]
  push_cast
  have : Real.sqrt 3 * b / 2 ^ 27 * (Real.sqrt 3 * b / 2 ^ 27) = (Real.sqrt 3 * Real.sqrt 3) * b ^ 2 / 2 ^ 54 := by ring
  rw [this, h3]; ring

/-! ### The folding loop -/

/-- `a² + ab + b²` (a quarter of the squared norm at scale `2²⁷`). -/
def Qf (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2

lemma Qf_nonneg (a b : ℤ) : 0 ≤ Qf a b := by unfold Qf; nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

lemma abs_le_of_Qf {a b : ℤ} (h : Qf a b ≤ 2 ^ 60) : -2 ^ 31 < a ∧ a < 2 ^ 31 ∧ -2 ^ 31 < b ∧ b < 2 ^ 31 := by
  unfold Qf at h
  have ha : 3 * a ^ 2 ≤ 2 ^ 62 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : 3 * b ^ 2 ≤ 2 ^ 62 := by nlinarith [sq_nonneg (2 * a + b)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma foldLoopA_eq : ∀ (n : ℕ) (a b : Int64), foldLoopA a b n = (foldLoop a b n).1
  | 0, a, b => rfl
  | n + 1, a, b => by
    unfold foldLoopA foldLoop
    split_ifs <;> first | rfl | exact foldLoopA_eq n _ _

lemma foldLoopB_eq : ∀ (n : ℕ) (a b : Int64), foldLoopB a b n = (foldLoop a b n).2
  | 0, a, b => rfl
  | n + 1, a, b => by
    unfold foldLoopB foldLoop
    split_ifs <;> first | rfl | exact foldLoopB_eq n _ _

theorem foldLoop_spec : ∀ (n : ℕ) (a b : Int64), Qf a.toInt b.toInt ≤ 2 ^ 60 →
    ∃ σ, IsSym σ ∧ σ (Pt a.toInt b.toInt) = Pt (foldLoop a b n).1.toInt (foldLoop a b n).2.toInt ∧
      Qf (foldLoop a b n).1.toInt (foldLoop a b n).2.toInt ≤ Qf a.toInt b.toInt
  | 0, a, b, _ => ⟨id, isSym_id, rfl, le_refl _⟩
  | n + 1, a, b, hQ => by
    obtain ⟨a1, a2, b1, b2⟩ := abs_le_of_Qf hQ
    unfold foldLoop
    by_cases h1 : b < 0
    · rw [if_pos h1]
      have ea : (a + b).toInt = a.toInt + b.toInt := toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
      have eb : (-b).toInt = -b.toInt := toInt_neg _ (by unfold T; omega)
      have hQ' : Qf (a + b).toInt (-b).toInt = Qf a.toInt b.toInt := by rw [ea, eb]; unfold Qf; ring
      obtain ⟨σ, hσ, h2, h3⟩ := foldLoop_spec n (a + b) (-b) (by rw [hQ']; exact hQ)
      refine ⟨σ ∘ (fun z => conj z), hσ.comp isSym_conj, ?_, by rw [← hQ']; exact h3⟩
      simp only [Function.comp]
      rw [conj_Pt, ← ea, ← eb, h2]
    rw [if_neg h1]
    by_cases h2 : a < b
    · rw [if_pos h2]
      have hQ' : Qf b.toInt a.toInt = Qf a.toInt b.toInt := by unfold Qf; ring
      obtain ⟨σ, hσ, h3, h4⟩ := foldLoop_spec n b a (by rw [hQ']; exact hQ)
      refine ⟨σ ∘ (fun z => rot (π / 3) (conj z)), hσ.comp isSym_refl30, ?_, by rw [← hQ']; exact h4⟩
      simp only [Function.comp]
      rw [refl30_Pt, h3]
    rw [if_neg h2]
    by_cases h3 : (134217728 : Int64) < 2 * a + b
    · rw [if_pos h3]
      have e2 : (2 : Int64).toInt = 2 := rfl
      have e27 : (134217728 : Int64).toInt = 134217728 := rfl
      have e2a : (2 * a).toInt = 2 * a.toInt := by
        rw [toInt_mul _ _ (by rw [e2]; unfold T; omega) (by rw [e2]; unfold T; omega), e2]
      have ex : (2 * a + b).toInt = 2 * a.toInt + b.toInt := by
        rw [toInt_add _ _ (by rw [e2a]; unfold T; omega) (by rw [e2a]; unfold T; omega), e2a]
      rw [lt_iff, e27, ex] at h3
      have es1 : (134217728 - a).toInt = 134217728 - a.toInt := by
        rw [toInt_sub _ _ (by rw [e27]; unfold T; omega) (by rw [e27]; unfold T; omega), e27]
      have es : (134217728 - a - b).toInt = 2 ^ 27 - a.toInt - b.toInt := by
        rw [toInt_sub _ _ (by rw [es1]; unfold T; omega) (by rw [es1]; unfold T; omega), es1]; ring
      have hQ' : Qf (134217728 - a - b).toInt b.toInt ≤ Qf a.toInt b.toInt := by
        clear h1 h2
        rw [es]; unfold Qf; nlinarith
      obtain ⟨σ, hσ, h4, h5⟩ := foldLoop_spec n (134217728 - a - b) b (le_trans hQ' hQ)
      refine ⟨σ ∘ (fun z => latticePt 1 0 - conj z), hσ.comp isSym_reflx, ?_, le_trans h5 hQ'⟩
      simp only [Function.comp]
      rw [reflx_Pt, ← es, h4]
    · rw [if_neg h3]
      exact ⟨id, isSym_id, rfl, le_refl _⟩

lemma Qf_small {x y : ℤ} (h1 : -2 ^ 27 ≤ 2 * x + y) (h2 : 2 * x + y < 2 ^ 27) (h3 : -2 ^ 26 ≤ y)
    (h4 : y < 2 ^ 26) : Qf x y ≤ 2 ^ 54 := by
  have s1 : (2 * x + y) ^ 2 ≤ 2 ^ 54 := by nlinarith
  have s2 : y ^ 2 ≤ 2 ^ 52 := by nlinarith
  have e : 4 * Qf x y = (2 * x + y) ^ 2 + 3 * y ^ 2 := by unfold Qf; ring
  linarith

lemma foldPreB_spec (b : Int64) (hb1 : -2 ^ 34 < b.toInt) (hb2 : b.toInt < 2 ^ 34) :
    ∃ kb : ℤ, (foldPreB b).toInt = b.toInt - kb * 2 ^ 27 ∧ -2 ^ 26 ≤ (foldPreB b).toInt ∧
      (foldPreB b).toInt < 2 ^ 26 := by
  have e26 : (67108864 : Int64).toInt = 67108864 := rfl
  have e27 : (134217728 : Int64).toInt = 134217728 := rfl
  unfold foldPreB
  have eb1 : (b + 67108864).toInt = b.toInt + 67108864 := by
    rw [toInt_add _ _ (by rw [e26]; unfold T; omega) (by rw [e26]; unfold T; omega), e26]
  have eb2 : ((b + 67108864) >>> 27).toInt = (b.toInt + 67108864) / 2 ^ 27 := by
    rw [toInt_shr_lit _ 27 (by norm_num), eb1]
  have hkb1 : (b.toInt + 67108864) / 2 ^ 27 * 2 ^ 27 ≤ b.toInt + 67108864 := Int.ediv_mul_le _ (by norm_num)
  have hkb2 : b.toInt + 67108864 < (b.toInt + 67108864) / 2 ^ 27 * 2 ^ 27 + 2 ^ 27 := by
    have := Int.lt_ediv_add_one_mul_self (b.toInt + 67108864) (show (0 : ℤ) < 2 ^ 27 by norm_num)
    linarith
  rw [← eb2] at hkb1 hkb2
  generalize ((b + 67108864) >>> 27) = kb at hkb1 hkb2 ⊢
  have hk1 : -2 ^ 8 ≤ kb.toInt := by
    by_contra hc; push_neg at hc
    have : kb.toInt * 2 ^ 27 ≤ (-2 ^ 8 - 1) * 2 ^ 27 := by nlinarith
    linarith
  have hk2 : kb.toInt ≤ 2 ^ 8 := by
    by_contra hc; push_neg at hc
    have : (2 ^ 8 + 1) * 2 ^ 27 ≤ kb.toInt * 2 ^ 27 := by nlinarith
    linarith
  have ekb : (kb * 134217728).toInt = kb.toInt * 134217728 := by
    rw [toInt_mul _ _ (by rw [e27]; unfold T; omega) (by rw [e27]; unfold T; omega), e27]
  have eB : (b - kb * 134217728).toInt = b.toInt - kb.toInt * 134217728 := by
    rw [toInt_sub _ _ (by rw [ekb]; unfold T; omega) (by rw [ekb]; unfold T; omega), ekb]
  exact ⟨kb.toInt, eB, by rw [eB]; linarith, by rw [eB]; linarith⟩

lemma foldPreA_spec (a b : Int64) (ha1 : -2 ^ 34 < a.toInt) (ha2 : a.toInt < 2 ^ 34)
    (hb1 : -2 ^ 26 ≤ (foldPreB b).toInt) (hb2 : (foldPreB b).toInt < 2 ^ 26) :
    ∃ ka : ℤ, (foldPreA a b).toInt = a.toInt - ka * 2 ^ 27 ∧
      -2 ^ 27 ≤ 2 * (foldPreA a b).toInt + (foldPreB b).toInt ∧
      2 * (foldPreA a b).toInt + (foldPreB b).toInt < 2 ^ 27 := by
  have e27 : (134217728 : Int64).toInt = 134217728 := rfl
  have e2 : (2 : Int64).toInt = 2 := rfl
  unfold foldPreA
  generalize foldPreB b = b0 at hb1 hb2 ⊢
  have e2a : (2 * a).toInt = 2 * a.toInt := by
    rw [toInt_mul _ _ (by rw [e2]; unfold T; omega) (by rw [e2]; unfold T; omega), e2]
  have ea1 : (2 * a + b0).toInt = 2 * a.toInt + b0.toInt := by
    rw [toInt_add _ _ (by rw [e2a]; unfold T; omega) (by rw [e2a]; unfold T; omega), e2a]
  have ea2 : (2 * a + b0 + 134217728).toInt = 2 * a.toInt + b0.toInt + 134217728 := by
    rw [toInt_add _ _ (by rw [ea1, e27]; unfold T; omega) (by rw [ea1, e27]; unfold T; omega), ea1, e27]
  have ea3 : ((2 * a + b0 + 134217728) >>> 28).toInt = (2 * a.toInt + b0.toInt + 134217728) / 2 ^ 28 := by
    rw [toInt_shr_lit _ 28 (by norm_num), ea2]
  have hka1 : (2 * a.toInt + b0.toInt + 134217728) / 2 ^ 28 * 2 ^ 28 ≤ 2 * a.toInt + b0.toInt + 134217728 :=
    Int.ediv_mul_le _ (by norm_num)
  have hka2 : 2 * a.toInt + b0.toInt + 134217728 < (2 * a.toInt + b0.toInt + 134217728) / 2 ^ 28 * 2 ^ 28 + 2 ^ 28 := by
    have := Int.lt_ediv_add_one_mul_self (2 * a.toInt + b0.toInt + 134217728) (show (0 : ℤ) < 2 ^ 28 by norm_num)
    linarith
  rw [← ea3] at hka1 hka2
  generalize ((2 * a + b0 + 134217728) >>> 28) = ka at hka1 hka2 ⊢
  have hk1 : -2 ^ 8 ≤ ka.toInt := by
    by_contra hc; push_neg at hc
    have : ka.toInt * 2 ^ 28 ≤ (-2 ^ 8 - 1) * 2 ^ 28 := by nlinarith
    linarith
  have hk2 : ka.toInt ≤ 2 ^ 8 := by
    by_contra hc; push_neg at hc
    have : (2 ^ 8 + 1) * 2 ^ 28 ≤ ka.toInt * 2 ^ 28 := by nlinarith
    linarith
  have eka : (ka * 134217728).toInt = ka.toInt * 134217728 := by
    rw [toInt_mul _ _ (by rw [e27]; unfold T; omega) (by rw [e27]; unfold T; omega), e27]
  have eA : (a - ka * 134217728).toInt = a.toInt - ka.toInt * 134217728 := by
    rw [toInt_sub _ _ (by rw [eka]; unfold T; omega) (by rw [eka]; unfold T; omega), eka]
  refine ⟨ka.toInt, eA, ?_, ?_⟩ <;> rw [eA] <;> linarith

/-- The first step of the folding (translations). -/
theorem foldPre_spec (a b : Int64) (ha1 : -2 ^ 34 < a.toInt) (ha2 : a.toInt < 2 ^ 34)
    (hb1 : -2 ^ 34 < b.toInt) (hb2 : b.toInt < 2 ^ 34) :
    ∃ m n : ℤ, Pt a.toInt b.toInt + latticePt m n = Pt (foldPreA a b).toInt (foldPreB b).toInt ∧
      Qf (foldPreA a b).toInt (foldPreB b).toInt ≤ 2 ^ 54 := by
  obtain ⟨kb, eB, hB1, hB2⟩ := foldPreB_spec b hb1 hb2
  obtain ⟨ka, eA, hA1, hA2⟩ := foldPreA_spec a b ha1 ha2 hB1 hB2
  refine ⟨-ka, -kb, ?_, Qf_small hA1 hA2 hB1 hB2⟩
  rw [transl_Pt, eA, eB]; congr 1 <;> ring

/-- **The folding** of `(ac, bc)` (the lattice coordinates of a centre). -/
theorem fold_spec (ac bc : Int64) (ha1 : -2 ^ 34 < ac.toInt) (ha2 : ac.toInt < 2 ^ 34)
    (hb1 : -2 ^ 34 < bc.toInt) (hb2 : bc.toInt < 2 ^ 34) :
    ∃ σ, IsSym σ ∧ σ (Pt ac.toInt bc.toInt) =
      Pt (foldLoopA (foldPreA ac bc) (foldPreB bc) 64).toInt (foldLoopB (foldPreA ac bc) (foldPreB bc) 64).toInt ∧
      Qf (foldLoopA (foldPreA ac bc) (foldPreB bc) 64).toInt (foldLoopB (foldPreA ac bc) (foldPreB bc) 64).toInt
        ≤ 2 ^ 54 := by
  obtain ⟨m, n, h1, h2⟩ := foldPre_spec ac bc ha1 ha2 hb1 hb2
  obtain ⟨σ, hσ, h3, h4⟩ := foldLoop_spec 64 (foldPreA ac bc) (foldPreB bc) (le_trans h2 (by norm_num))
  refine ⟨σ ∘ (fun z => z + latticePt m n), hσ.comp (isSym_transl m n), ?_, ?_⟩
  · simp only [Function.comp]; rw [h1, foldLoopA_eq, foldLoopB_eq, h3]
  · rw [foldLoopA_eq, foldLoopB_eq]; exact le_trans h4 h2

/-! ### Polar forms -/

lemma polar_of (x : ℂ) : x = ⟨‖x‖ * Real.cos (Complex.arg x), ‖x‖ * Real.sin (Complex.arg x)⟩ := by
  apply Complex.ext
  · simp only [Complex.norm_eq_abs]; rw [Complex.abs_mul_cos_arg]
  · simp only [Complex.norm_eq_abs]; rw [Complex.abs_mul_sin_arg]

lemma rot_polar (α R θ : ℝ) :
    rot α ⟨R * Real.cos θ, R * Real.sin θ⟩ = ⟨R * Real.cos (θ + α), R * Real.sin (θ + α)⟩ := by
  unfold rot
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [Real.cos_add]; ring
  · simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [Real.sin_add]; ring

lemma conj_polar (R θ : ℝ) : conj (⟨R * Real.cos θ, R * Real.sin θ⟩ : ℂ) = ⟨R * Real.cos (-θ), R * Real.sin (-θ)⟩ := by
  apply Complex.ext <;> simp [Real.cos_neg, Real.sin_neg]

/-- **The `D₆` image in the sector** `0 ≤ arg ≤ π/6`. -/
theorem d6_fold (x : ℂ) : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ π / 6 ∧
    Kfun ⟨‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ⟩ = Kfun x := by
  have hpi := Real.pi_pos
  set θ := Complex.arg x
  set k : ℤ := ⌊θ / (π / 3) + 1 / 2⌋ with hk
  have hk1 : (k : ℝ) ≤ θ / (π / 3) + 1 / 2 := Int.floor_le _
  have hk2 : θ / (π / 3) + 1 / 2 < k + 1 := Int.lt_floor_add_one _
  set φ1 := θ + (-k) * (π / 3) with hφ1
  have hφa : -(π / 6) ≤ φ1 := by
    rw [hφ1]
    have : (k : ℝ) * (π / 3) ≤ θ + π / 6 := by
      have := mul_le_mul_of_nonneg_right hk1 (le_of_lt (show (0 : ℝ) < π / 3 by positivity))
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this; linarith
    push_cast; linarith
  have hφb : φ1 ≤ π / 6 := by
    rw [hφ1]
    have : θ + π / 6 ≤ ((k : ℝ) + 1) * (π / 3) := by
      have := mul_le_mul_of_nonneg_right hk2.le (le_of_lt (show (0 : ℝ) < π / 3 by positivity))
      rw [add_mul, div_mul_cancel₀ _ (by positivity)] at this; linarith
    push_cast; nlinarith
  have hx1 : rot ((-k : ℤ) * (π / 3)) x = ⟨‖x‖ * Real.cos φ1, ‖x‖ * Real.sin φ1⟩ := by
    conv_lhs => rw [polar_of x]
    rw [rot_polar, hφ1, Int.cast_neg]
  have hK1 : Kfun ⟨‖x‖ * Real.cos φ1, ‖x‖ * Real.sin φ1⟩ = Kfun x := by
    rw [← hx1, Kfun_rot_int]
  by_cases h0 : 0 ≤ φ1
  · exact ⟨φ1, h0, hφb, hK1⟩
  · refine ⟨-φ1, by linarith, by linarith, ?_⟩
    rw [← conj_polar, Kfun_conj, hK1]

/-! ### The angle between nearby points -/

lemma abs_le_abs_tan {φ : ℝ} (h : |φ| < π / 2) : |φ| ≤ |Real.tan φ| := by
  rcases le_or_lt 0 φ with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    have := Real.le_tan h0 h
    rw [abs_of_nonneg (h0.trans this)]; exact this
  · rw [abs_of_neg h0] at h ⊢
    have := Real.le_tan (by linarith : 0 ≤ -φ) h
    rw [Real.tan_neg] at this
    rw [abs_of_nonpos (by linarith : Real.tan φ ≤ 0)]; exact this

/-- If `|x − R e^{iψ}| ≤ ε < R`, then `x = |x| e^{iφ}` with `|φ − ψ| √(R² − ε²) ≤ ε`. -/
theorem ang_dev {R ψ ε : ℝ} (hR : 0 < R) (hε0 : 0 ≤ ε) (hε : ε < R) {x : ℂ}
    (hx : ‖x - ⟨R * Real.cos ψ, R * Real.sin ψ⟩‖ ≤ ε) :
    ∃ φ, x = ⟨‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ⟩ ∧ |φ - ψ| * Real.sqrt (R ^ 2 - ε ^ 2) ≤ ε := by
  set w := rot (-ψ) x with hw
  have hq : rot (-ψ) ⟨R * Real.cos ψ, R * Real.sin ψ⟩ = (R : ℂ) := by
    rw [rot_polar, add_neg_cancel, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    apply Complex.ext <;> simp
  have hwR : ‖w - (R : ℂ)‖ ≤ ε := by
    rw [hw, ← hq, ← rot_sub, norm_rot]; exact hx
  have hab : (w.re - R) ^ 2 + w.im ^ 2 ≤ ε ^ 2 := by
    have h1 : ‖w - (R : ℂ)‖ ^ 2 = (w.re - R) ^ 2 + w.im ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; simp; ring
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hwR 2
  have ha : R - ε ≤ w.re := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - R + ε)]
  have ha0 : 0 < w.re := by linarith
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha0; exact lt_irrefl _ ha0
  set φ0 := Complex.arg w
  have hφ0 : |φ0| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha0)
  have htan : Real.tan φ0 = w.im / w.re := Complex.tan_arg w
  -- `|b| √(R² − ε²) ≤ ε a`
  have hS : 0 ≤ R ^ 2 - ε ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hS
  have hsq0 := Real.sqrt_nonneg (R ^ 2 - ε ^ 2)
  have key : |w.im| * Real.sqrt (R ^ 2 - ε ^ 2) ≤ ε * w.re := by
    have h1 : (|w.im| * Real.sqrt (R ^ 2 - ε ^ 2)) ^ 2 ≤ (ε * w.re) ^ 2 := by
      rw [mul_pow, mul_pow, hsq, sq_abs]
      have : w.im ^ 2 * (R ^ 2 - ε ^ 2) ≤ (ε ^ 2 - (w.re - R) ^ 2) * (R ^ 2 - ε ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hS
      nlinarith [sq_nonneg (w.re * R - (R ^ 2 - ε ^ 2))]
    have hX : 0 ≤ |w.im| * Real.sqrt (R ^ 2 - ε ^ 2) := by positivity
    have hY : 0 ≤ ε * w.re := by positivity
    nlinarith
  refine ⟨φ0 + ψ, ?_, ?_⟩
  · have hxw : x = rot ψ w := by rw [hw, rot_rot, add_neg_cancel, rot_zero]
    have hnw : ‖w‖ = ‖x‖ := by rw [hw, norm_rot]
    rw [hxw]
    conv_lhs => rw [polar_of w]
    rw [rot_polar, hnw, norm_rot, hnw]
  · rw [show φ0 + ψ - ψ = φ0 by ring]
    have h1 := abs_le_abs_tan hφ0
    rw [htan, abs_div, abs_of_pos ha0] at h1
    calc |φ0| * Real.sqrt (R ^ 2 - ε ^ 2) ≤ |w.im| / w.re * Real.sqrt (R ^ 2 - ε ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hsq0
      _ = (|w.im| * Real.sqrt (R ^ 2 - ε ^ 2)) / w.re := by ring
      _ ≤ ε * w.re / w.re := div_le_div_of_nonneg_right key ha0.le
      _ = ε := by field_simp

end FourteenCover
