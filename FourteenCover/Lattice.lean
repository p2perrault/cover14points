/-
Copyright (c) 2026. Released under the Apache 2.0 license.

# The hexagonal lattice, the honeycomb packing and the torus distance

The plane is modelled by `ℂ`. The lattice is `Λ = {m (2,0) + n (1,√3)}`; its point with
coordinates `(m, n)` is `latticePt m n`.

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Imports

noncomputable section

namespace FourteenCover

/-- The point `m • (2,0) + n • (1,√3)` of the hexagonal lattice `Λ`. -/
def latticePt (m n : ℤ) : ℂ := ⟨2 * m + n, Real.sqrt 3 * n⟩

@[simp] lemma latticePt_re (m n : ℤ) : (latticePt m n).re = 2 * m + n := rfl
@[simp] lemma latticePt_im (m n : ℤ) : (latticePt m n).im = Real.sqrt 3 * n := rfl

lemma latticePt_sub (m n m' n' : ℤ) :
    latticePt m n - latticePt m' n' = latticePt (m - m') (n - n') := by
  apply Complex.ext <;> simp <;> ring

lemma latticePt_add (m n m' n' : ℤ) :
    latticePt m n + latticePt m' n' = latticePt (m + m') (n + n') := by
  apply Complex.ext <;> simp <;> ring

lemma latticePt_neg (m n : ℤ) : -latticePt m n = latticePt (-m) (-n) := by
  apply Complex.ext
  · simp; ring
  · simp

@[simp] lemma latticePt_zero : latticePt 0 0 = 0 := by
  apply Complex.ext <;> simp

lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- `|m(2,0)+n(1,√3)|² = 4 (m² + m n + n²)`. -/
lemma normSq_latticePt (m n : ℤ) :
    Complex.normSq (latticePt m n) = 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by
  rw [Complex.normSq_apply, latticePt_re, latticePt_im]
  calc (2 * (m : ℝ) + n) * (2 * m + n) + Real.sqrt 3 * n * (Real.sqrt 3 * n)
      = (2 * (m : ℝ) + n) * (2 * m + n) + (Real.sqrt 3 * Real.sqrt 3) * (n * n) := by ring
    _ = 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by rw [sqrt3_mul_self]; ring

/-- The norm form `m² + mn + n²` never takes the value `2`
(so no lattice vector has length `2√2`). -/
lemma normForm_ne_two (m n : ℤ) : m ^ 2 + m * n + n ^ 2 ≠ 2 := by
  intro h
  have hn : n ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * m + n)]
  have hn1 : -1 ≤ n := by nlinarith [sq_nonneg n]
  have hn2 : n ≤ 1 := by nlinarith [sq_nonneg n]
  have hm1 : -2 ≤ m := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n, sq_nonneg m]
  have hm2 : m ≤ 2 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n, sq_nonneg m]
  interval_cases n <;> interval_cases m <;> norm_num at h

/-- The norm form is at least `1` away from the origin. -/
lemma normForm_pos (m n : ℤ) (h : (m, n) ≠ (0, 0)) : 1 ≤ m ^ 2 + m * n + n ^ 2 := by
  by_contra hlt
  push_neg at hlt
  have hle : m ^ 2 + m * n + n ^ 2 ≤ 0 := by linarith
  have hn2 : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
  have hn : n = 0 := by simpa using hn2
  subst hn
  have hm2 : m ^ 2 = 0 := by nlinarith [sq_nonneg m]
  have hm : m = 0 := by simpa using hm2
  exact h (by simp [hm])

lemma four_le_normSq_latticePt (m n : ℤ) (h : (m, n) ≠ (0, 0)) :
    4 ≤ Complex.normSq (latticePt m n) := by
  rw [normSq_latticePt]
  have h1 := normForm_pos m n h
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 + m * n + n ^ 2 := by exact_mod_cast h1
  linarith

/-- Distinct lattice points are at distance at least `2`. -/
lemma two_le_norm_latticePt (m n : ℤ) (h : (m, n) ≠ (0, 0)) : 2 ≤ ‖latticePt m n‖ := by
  have h4 := four_le_normSq_latticePt m n h
  rw [Complex.normSq_eq_norm_sq] at h4
  nlinarith [norm_nonneg (latticePt m n)]

lemma two_le_dist_latticePt {m n m' n' : ℤ} (h : (m, n) ≠ (m', n')) :
    2 ≤ ‖latticePt m n - latticePt m' n'‖ := by
  rw [latticePt_sub]
  apply two_le_norm_latticePt
  intro h0
  apply h
  simp only [Prod.mk.injEq] at h0 ⊢
  obtain ⟨h1, h2⟩ := h0
  exact ⟨by omega, by omega⟩

/-- Open unit disks whose centres are at distance at least `2` are disjoint. -/
lemma disjoint_open_disks {a b : ℂ} (hab : 2 ≤ ‖a - b‖) (z : ℂ) :
    ¬ (‖z - a‖ < 1 ∧ ‖z - b‖ < 1) := by
  rintro ⟨ha, hb⟩
  have : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
    calc ‖a - b‖ = ‖(z - b) - (z - a)‖ := by congr 1; ring
      _ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
      _ = ‖z - a‖ + ‖z - b‖ := add_comm _ _
  linarith

/-- Lattice vectors far from the origin: if `(m,n)` lies outside the box `[-B,B]²`, then
`|λ| ≥ 2 B'` for every `B' ≤ B`. -/
lemma norm_latticePt_ge_of_outside (m n : ℤ) (B : ℕ)
    (h : ¬ ((-(B : ℤ) ≤ m ∧ m ≤ B) ∧ (-(B : ℤ) ≤ n ∧ n ≤ B))) :
    2 * ((B : ℝ) + 1) ^ 2 ≤ ‖latticePt m n‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, normSq_latticePt]
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have key : ((B : ℤ) + 1) ^ 2 ≤ m ^ 2 ∨ ((B : ℤ) + 1) ^ 2 ≤ n ^ 2 := by
    by_cases hm : -(B : ℤ) ≤ m ∧ m ≤ B
    · right
      have hn : ¬ (-(B : ℤ) ≤ n ∧ n ≤ B) := fun hn => h ⟨hm, hn⟩
      rcases not_and_or.mp hn with hn | hn
      · push_neg at hn; nlinarith
      · push_neg at hn; nlinarith
    · left
      rcases not_and_or.mp hm with hm | hm
      · push_neg at hm; nlinarith
      · push_neg at hm; nlinarith
  have key' : ((B : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 ∨ ((B : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rcases key with k | k
    · left; exact_mod_cast k
    · right; exact_mod_cast k
  have hq : (m : ℝ) ^ 2 + n ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by
    nlinarith [sq_nonneg ((m : ℝ) + n)]
  rcases key' with k | k <;> nlinarith [sq_nonneg (m : ℝ), sq_nonneg (n : ℝ)]

/-- Every point has a nearest lattice point. -/
lemma exists_nearest (z : ℂ) :
    ∃ m n : ℤ, ∀ m' n' : ℤ, ‖z - latticePt m n‖ ≤ ‖z - latticePt m' n'‖ := by
  set B : ℕ := ⌈2 * ‖z‖⌉₊ with hB
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B with hbox
  have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ box := by simp [hbox]
  obtain ⟨⟨m, n⟩, _, hmin⟩ :=
    box.exists_min_image (fun p => ‖z - latticePt p.1 p.2‖) ⟨_, h0mem⟩
  refine ⟨m, n, fun m' n' => ?_⟩
  by_cases hin : (m', n') ∈ box
  · exact hmin (m', n') hin
  · have h0 : ‖z - latticePt m n‖ ≤ ‖z‖ := by
      have := hmin (0, 0) h0mem
      simpa using this
    have hout : ¬ ((-(B : ℤ) ≤ m' ∧ m' ≤ B) ∧ (-(B : ℤ) ≤ n' ∧ n' ≤ B)) := fun hh =>
      hin (by simp only [hbox, Finset.mem_product, Finset.mem_Icc]; exact hh)
    have hfar := norm_latticePt_ge_of_outside m' n' B hout
    have hBz : 2 * ‖z‖ ≤ (B : ℝ) := Nat.le_ceil _
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    have hl0 : 0 ≤ ‖latticePt m' n'‖ := norm_nonneg _
    have hlz : 2 * ‖z‖ ≤ ‖latticePt m' n'‖ := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_self_nonneg ((B : ℝ) - 2 * ‖z‖), (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
    have tri : ‖latticePt m' n'‖ - ‖z‖ ≤ ‖latticePt m' n' - z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at tri
    linarith

/-! ### The torus distance -/

/-- The distance on the torus `ℂ / Λ`: `d(x,y) = min_λ |x - y - λ|`. -/
def torusDist (x y : ℂ) : ℝ := ⨅ p : ℤ × ℤ, ‖x - y - latticePt p.1 p.2‖

lemma torusDist_bddBelow (x y : ℂ) :
    BddBelow (Set.range fun p : ℤ × ℤ => ‖x - y - latticePt p.1 p.2‖) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩

lemma torusDist_le (x y : ℂ) (m n : ℤ) : torusDist x y ≤ ‖x - y - latticePt m n‖ :=
  ciInf_le (torusDist_bddBelow x y) (m, n)

lemma torusDist_nonneg (x y : ℂ) : 0 ≤ torusDist x y :=
  le_ciInf fun _ => norm_nonneg _

/-- The infimum defining the torus distance is attained. -/
lemma exists_torusDist_eq (x y : ℂ) : ∃ m n : ℤ, torusDist x y = ‖x - y - latticePt m n‖ := by
  obtain ⟨m, n, h⟩ := exists_nearest (x - y)
  exact ⟨m, n, le_antisymm (torusDist_le x y m n) (le_ciInf fun p => h p.1 p.2)⟩

lemma le_torusDist {x y : ℂ} {r : ℝ} (h : ∀ m n : ℤ, r ≤ ‖x - y - latticePt m n‖) :
    r ≤ torusDist x y := le_ciInf fun p => h p.1 p.2

lemma torusDist_le_norm (x y : ℂ) : torusDist x y ≤ ‖x - y‖ := by
  simpa using torusDist_le x y 0 0

/-- Invariance under a common translation. -/
lemma torusDist_add_add (x y w : ℂ) : torusDist (x + w) (y + w) = torusDist x y := by
  simp only [torusDist, add_sub_add_right_eq_sub]

lemma torusDist_comm (x y : ℂ) : torusDist x y = torusDist y x := by
  apply le_antisymm
  · apply le_torusDist
    intro m n
    calc torusDist x y ≤ ‖x - y - latticePt (-m) (-n)‖ := torusDist_le _ _ _ _
      _ = ‖y - x - latticePt m n‖ := by
        rw [← latticePt_neg, ← norm_neg]; congr 1; ring
  · apply le_torusDist
    intro m n
    calc torusDist y x ≤ ‖y - x - latticePt (-m) (-n)‖ := torusDist_le _ _ _ _
      _ = ‖x - y - latticePt m n‖ := by
        rw [← latticePt_neg, ← norm_neg]; congr 1; ring

/-- Two points are congruent modulo `Λ`. -/
def Congr (x y : ℂ) : Prop := ∃ m n : ℤ, x - y = latticePt m n

lemma Congr.refl (x : ℂ) : Congr x x := ⟨0, 0, by simp⟩

lemma Congr.symm {x y : ℂ} (h : Congr x y) : Congr y x := by
  obtain ⟨m, n, h⟩ := h
  exact ⟨-m, -n, by rw [← latticePt_neg, ← h]; ring⟩

lemma Congr.trans {x y z : ℂ} (h1 : Congr x y) (h2 : Congr y z) : Congr x z := by
  obtain ⟨m, n, h1⟩ := h1
  obtain ⟨m', n', h2⟩ := h2
  exact ⟨m + m', n + n', by rw [← latticePt_add, ← h1, ← h2]; ring⟩

/-- The torus distance only depends on the classes modulo `Λ`. -/
lemma torusDist_congr_left {x x' : ℂ} (h : Congr x x') (y : ℂ) :
    torusDist x y = torusDist x' y := by
  obtain ⟨a, b, hab⟩ := h
  have key : ∀ m n : ℤ, x - y - latticePt m n = x' - y - latticePt (m - a) (n - b) := by
    intro m n
    rw [← latticePt_sub]
    have : x = x' + latticePt a b := by rw [← hab]; ring
    rw [this]; ring
  apply le_antisymm
  · apply le_torusDist
    intro m n
    calc torusDist x y ≤ ‖x - y - latticePt (m + a) (n + b)‖ := torusDist_le _ _ _ _
      _ = ‖x' - y - latticePt m n‖ := by rw [key]; simp
  · apply le_torusDist
    intro m n
    calc torusDist x' y ≤ ‖x' - y - latticePt (m - a) (n - b)‖ := torusDist_le _ _ _ _
      _ = ‖x - y - latticePt m n‖ := by rw [key]

/-- A point `p` is covered by the translate `c + Λ` of the packing iff `d(p, c) ≤ 1`. -/
lemma covered_iff (p c : ℂ) :
    (∃ m n : ℤ, ‖p - (c + latticePt m n)‖ ≤ 1) ↔ torusDist p c ≤ 1 := by
  constructor
  · rintro ⟨m, n, h⟩
    calc torusDist p c ≤ ‖p - c - latticePt m n‖ := torusDist_le _ _ _ _
      _ = ‖p - (c + latticePt m n)‖ := by congr 1; ring
      _ ≤ 1 := h
  · intro h
    obtain ⟨m, n, hmn⟩ := exists_torusDist_eq p c
    exact ⟨m, n, by rw [show p - (c + latticePt m n) = p - c - latticePt m n by ring, ← hmn]; exact h⟩

/-! ### From a good translate to disjoint glasses -/

/-- If a translate of the honeycomb packing covers the points, then the points can be covered
by closed unit disks with pairwise disjoint interiors (their centres are `≥ 2` apart). -/
theorem glasses_of_translate {ι : Type*} [Fintype ι] (p : ι → ℂ) (c : ℂ)
    (h : ∀ k, ∃ m n : ℤ, ‖p k - (c + latticePt m n)‖ ≤ 1) :
    ∃ centers : Finset ℂ,
      (∀ a ∈ centers, ∀ b ∈ centers, a ≠ b → 2 ≤ ‖a - b‖) ∧
      ∀ k, ∃ a ∈ centers, ‖p k - a‖ ≤ 1 := by
  classical
  choose m n hmn using h
  refine ⟨Finset.univ.image fun k => c + latticePt (m k) (n k), ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have hne : (m k, n k) ≠ (m j, n j) := by
      intro he
      simp only [Prod.mk.injEq] at he
      apply hab
      rw [he.1, he.2]
    calc (2 : ℝ) ≤ ‖latticePt (m k) (n k) - latticePt (m j) (n j)‖ := two_le_dist_latticePt hne
      _ = ‖c + latticePt (m k) (n k) - (c + latticePt (m j) (n j))‖ := by congr 1; ring
  · intro k
    exact ⟨c + latticePt (m k) (n k), Finset.mem_image_of_mem _ (Finset.mem_univ k), hmn k⟩

end FourteenCover
