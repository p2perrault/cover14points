/-
# The fold angle

Properties of the fold angle `φ(θ) = |θ − (π/3) round(θ/(π/3))|`:

* `φ` is `π/3`-periodic, `0 ≤ φ ≤ π/6`, and `φ(θ) = |θ − jπ/3|` whenever `|θ − jπ/3| ≤ π/6`;
* `integral_foldAngle`: `∫₀^{2π} g(φ(θ)) dθ = 12 ∫₀^{π/6} g` for `g` continuous on `[0, π/6]`;
* `cos_sub_le_cos_foldAngle`: `cos(θ − jπ/3) ≤ cos φ(θ)` for every integer `j`, with equality for
  `j = round(θ/(π/3))`.

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Basic

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

lemma pi_div_three_pos : 0 < π / 3 := by positivity

lemma foldAngle_eq_mul (θ : ℝ) :
    foldAngle θ = π / 3 * |θ / (π / 3) - round (θ / (π / 3))| := by
  unfold foldAngle
  have h : θ - π / 3 * (round (θ / (π / 3)) : ℝ) = π / 3 * (θ / (π / 3) - round (θ / (π / 3))) := by
    field_simp
    ring
  rw [h, abs_mul, abs_of_pos pi_div_three_pos]

lemma foldAngle_nonneg (θ : ℝ) : 0 ≤ foldAngle θ := abs_nonneg _

lemma foldAngle_le (θ : ℝ) : foldAngle θ ≤ π / 6 := by
  rw [foldAngle_eq_mul]
  have := abs_sub_round (θ / (π / 3))
  have hp := pi_div_three_pos
  calc π / 3 * |θ / (π / 3) - round (θ / (π / 3))| ≤ π / 3 * (1 / 2) :=
        mul_le_mul_of_nonneg_left this hp.le
    _ = π / 6 := by ring

/-- The fold angle is the distance to any multiple `jπ/3` that is within `π/6`. -/
lemma foldAngle_eq_of_near (θ : ℝ) (j : ℤ) (h : |θ - j * (π / 3)| ≤ π / 6) :
    foldAngle θ = |θ - j * (π / 3)| := by
  have hp := pi_div_three_pos
  set x := θ / (π / 3) with hx
  set k : ℤ := round x with hk
  have hθ : θ = x * (π / 3) := by rw [hx]; field_simp
  have h1 : |x - k| ≤ 1 / 2 := abs_sub_round x
  have h2 : |x - j| ≤ 1 / 2 := by
    have e : θ - j * (π / 3) = (x - j) * (π / 3) := by rw [hθ]; ring
    rw [e, abs_mul, abs_of_pos hp] at h
    have : |x - j| * (π / 3) ≤ (1 / 2) * (π / 3) := by linarith
    exact le_of_mul_le_mul_right this hp
  have key : |x - k| = |x - j| := by
    rw [abs_le] at h1 h2
    have hd1 : (j : ℝ) - k ≤ 1 := by linarith
    have hd2 : -1 ≤ (j : ℝ) - k := by linarith
    have hz1 : j - k ≤ 1 := by exact_mod_cast hd1
    have hz2 : -1 ≤ j - k := by exact_mod_cast hd2
    have hcases : j - k = -1 ∨ j - k = 0 ∨ j - k = 1 := by omega
    rcases hcases with hc | hc | hc
    · have hjk : (j : ℝ) = k - 1 := by
        have : ((j - k : ℤ) : ℝ) = -1 := by exact_mod_cast hc
        push_cast at this; linarith
      have hxk : x = k - 1 / 2 := by linarith
      rw [hxk, hjk]
      norm_num [abs_of_pos, abs_of_neg]
    · have hjk : (j : ℝ) = k := by
        have : ((j - k : ℤ) : ℝ) = 0 := by exact_mod_cast hc
        push_cast at this; linarith
      rw [hjk]
    · have hjk : (j : ℝ) = k + 1 := by
        have : ((j - k : ℤ) : ℝ) = 1 := by exact_mod_cast hc
        push_cast at this; linarith
      have hxk : x = k + 1 / 2 := by linarith
      rw [hxk, hjk]
      norm_num [abs_of_pos, abs_of_neg]
  rw [foldAngle_eq_mul, ← hx, ← hk, key]
  have e : θ - j * (π / 3) = (x - j) * (π / 3) := by rw [hθ]; ring
  rw [e, abs_mul, abs_of_pos hp, mul_comm]

lemma foldAngle_add_int_mul (θ : ℝ) (j : ℤ) : foldAngle (θ + j * (π / 3)) = foldAngle θ := by
  have hp := pi_div_three_pos
  unfold foldAngle
  have e : (θ + j * (π / 3)) / (π / 3) = θ / (π / 3) + j := by field_simp
  rw [e, round_add_int]
  push_cast
  ring_nf

lemma foldAngle_add_two_pi (θ : ℝ) : foldAngle (θ + 2 * π) = foldAngle θ := by
  have := foldAngle_add_int_mul θ 6
  rw [show ((6 : ℤ) : ℝ) * (π / 3) = 2 * π by push_cast; ring] at this
  exact this

lemma foldAngle_periodic : Function.Periodic foldAngle (2 * π) := foldAngle_add_two_pi

/-! ### The twelve pieces of `[0, 2π]` -/

lemma foldAngle_even_piece (j : ℤ) :
    EqOn foldAngle (fun θ => θ - j * (π / 3)) (Icc (j * (π / 3)) (j * (π / 3) + π / 6)) := by
  intro θ hθ
  obtain ⟨h1, h2⟩ := hθ
  have hnear : |θ - j * (π / 3)| ≤ π / 6 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [foldAngle_eq_of_near θ j hnear, abs_of_nonneg (by linarith)]

lemma foldAngle_odd_piece (j : ℤ) :
    EqOn foldAngle (fun θ => (j + 1) * (π / 3) - θ)
      (Icc (j * (π / 3) + π / 6) ((j + 1) * (π / 3))) := by
  intro θ hθ
  obtain ⟨h1, h2⟩ := hθ
  have hnear : |θ - ((j + 1 : ℤ) : ℝ) * (π / 3)| ≤ π / 6 := by
    push_cast
    rw [abs_of_nonpos (by linarith)]; linarith
  rw [foldAngle_eq_of_near θ (j + 1) hnear]
  push_cast
  rw [abs_of_nonpos (by linarith)]
  ring

/-- **Folding.** For `g` continuous on `[0, π/6]`, `∫₀^{2π} g(φ(θ)) dθ = 12 ∫₀^{π/6} g`. -/
lemma integral_foldAngle {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (π / 6))) :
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
      have hcont : ContinuousOn (fun θ => g (θ - (j : ℤ) * (π / 3))) (uIcc (a m) (a (m + 1))) := by
        rw [hI]
        refine hg.comp (continuousOn_id.sub continuousOn_const) ?_
        intro θ hθ
        obtain ⟨h1, h2⟩ := hθ
        constructor <;> (try simp only [id_eq]) <;> linarith
      refine ⟨?_, (hcont.congr heq).intervalIntegrable⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_right]
      congr 1
      · simp only [ha, hj]; push_cast; ring
      · simp only [ha, hj]; push_cast; ring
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
      have hcont : ContinuousOn (fun θ => g (((j : ℤ) + 1) * (π / 3) - θ))
          (uIcc (a m) (a (m + 1))) := by
        rw [hI]
        refine hg.comp (continuousOn_const.sub continuousOn_id) ?_
        intro θ hθ
        obtain ⟨h1, h2⟩ := hθ
        constructor <;> linarith
      refine ⟨?_, (hcont.congr heq).intervalIntegrable⟩
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_comp_sub_left]
      congr 1
      · simp only [ha, hj]; push_cast; ring
      · simp only [ha, hj]; push_cast; ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 12) (a := a)
    (fun m _ => (hpiece m).2)
  have h0 : a 0 = 0 := by simp [ha]
  have h12 : a 12 = 2 * π := by simp only [ha]; push_cast; ring
  rw [h0, h12] at hsum
  rw [← hsum, Finset.sum_congr rfl fun m _ => (hpiece m).1, Finset.sum_const, Finset.card_range]
  simp

/-! ### Cosines of the six directions -/

lemma trig_values :
    Real.cos (π / 3) = 1 / 2 ∧ Real.sin (π / 3) = Real.sqrt 3 / 2 ∧
    Real.cos (2 * (π / 3)) = -(1 / 2) ∧ Real.sin (2 * (π / 3)) = Real.sqrt 3 / 2 ∧
    Real.cos (3 * (π / 3)) = -1 ∧ Real.sin (3 * (π / 3)) = 0 ∧
    Real.cos (4 * (π / 3)) = -(1 / 2) ∧ Real.sin (4 * (π / 3)) = -(Real.sqrt 3 / 2) ∧
    Real.cos (5 * (π / 3)) = 1 / 2 ∧ Real.sin (5 * (π / 3)) = -(Real.sqrt 3 / 2) := by
  have e2 : 2 * (π / 3) = π - π / 3 := by ring
  have e3 : 3 * (π / 3) = π := by ring
  have e4 : 4 * (π / 3) = π / 3 + π := by ring
  have e5 : 5 * (π / 3) = -(π / 3) + 2 * π := by ring
  refine ⟨Real.cos_pi_div_three, Real.sin_pi_div_three, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2, Real.cos_pi_sub, Real.cos_pi_div_three]
  · rw [e2, Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [e3, Real.cos_pi]
  · rw [e3, Real.sin_pi]
  · rw [e4, Real.cos_add_pi, Real.cos_pi_div_three]
  · rw [e4, Real.sin_add_pi, Real.sin_pi_div_three]
  · rw [e5, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
  · rw [e5, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_three]

/-- For `|δ| ≤ π/6`, `√3 |sin δ| ≤ cos δ`. -/
lemma sqrt3_abs_sin_le_cos {δ : ℝ} (hδ : |δ| ≤ π / 6) : Real.sqrt 3 * |Real.sin δ| ≤ Real.cos δ := by
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ π / 6 → Real.sqrt 3 * Real.sin a ≤ Real.cos a := by
    intro a ha0 ha6
    have hc : 0 ≤ Real.cos (a + π / 3) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at hc
    linarith
  rcases le_or_lt 0 δ with h | h
  · rw [abs_of_nonneg h] at hδ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact key δ h hδ
  · rw [abs_of_neg h] at hδ
    have hs : Real.sin δ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -δ) (by linarith) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    have e1 : |Real.sin δ| = Real.sin (-δ) := by rw [abs_of_nonpos hs, Real.sin_neg]
    have e2 : Real.cos δ = Real.cos (-δ) := (Real.cos_neg δ).symm
    rw [e1, e2]
    exact key (-δ) (by linarith) hδ

/-- `cos(δ + mπ/3) ≤ cos δ` for `|δ| ≤ π/6` and every integer `m`. -/
lemma cos_add_int_mul_le {δ : ℝ} (hδ : |δ| ≤ π / 6) (m : ℤ) :
    Real.cos (δ + m * (π / 3)) ≤ Real.cos δ := by
  have key := sqrt3_abs_sin_le_cos hδ
  have hs1 := le_abs_self (Real.sin δ)
  have hs2 := neg_abs_le (Real.sin δ)
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcos0 : 0 ≤ Real.cos δ := by
    have := mul_nonneg h3 (abs_nonneg (Real.sin δ)); linarith
  obtain ⟨c1, s1, c2, s2, c3, s3, c4, s4, c5, s5⟩ := trig_values
  set r := m % 6 with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by norm_num)
  have hr6 : r < 6 := Int.emod_lt_of_pos m (by norm_num)
  have hm : (m : ℝ) * (π / 3) = (r : ℝ) * (π / 3) + ((m / 6 : ℤ) : ℝ) * (2 * π) := by
    have := Int.emod_add_ediv m 6
    have hR : (m : ℝ) = (r : ℝ) + 6 * ((m / 6 : ℤ) : ℝ) := by
      rw [hr]; exact_mod_cast this.symm
    rw [hR]; ring
  rw [hm, ← add_assoc, Real.cos_add_int_mul_two_pi]
  interval_cases r
  · simp
  · simp only [Int.cast_one, one_mul]
    rw [Real.cos_add, c1, s1]
    nlinarith
  · simp only [Int.cast_ofNat]
    rw [Real.cos_add, c2, s2]
    nlinarith
  · simp only [Int.cast_ofNat]
    rw [Real.cos_add, c3, s3]
    nlinarith
  · simp only [Int.cast_ofNat]
    rw [Real.cos_add, c4, s4]
    nlinarith
  · simp only [Int.cast_ofNat]
    rw [Real.cos_add, c5, s5]
    nlinarith

/-- `cos(θ − jπ/3) ≤ cos φ(θ)` for every integer `j`. -/
lemma cos_sub_le_cos_foldAngle (θ : ℝ) (j : ℤ) :
    Real.cos (θ - j * (π / 3)) ≤ Real.cos (foldAngle θ) := by
  set k : ℤ := round (θ / (π / 3)) with hk
  set δ : ℝ := θ - π / 3 * k with hδ
  have hfold : foldAngle θ = |δ| := rfl
  have hδ6 : |δ| ≤ π / 6 := hfold ▸ foldAngle_le θ
  have e : θ - j * (π / 3) = δ + ((k - j : ℤ) : ℝ) * (π / 3) := by
    rw [hδ]; push_cast; ring
  rw [e, hfold, Real.cos_abs]
  exact cos_add_int_mul_le hδ6 (k - j)

/-- Equality for `j = round(θ/(π/3))`. -/
lemma cos_foldAngle_eq (θ : ℝ) :
    Real.cos (θ - (round (θ / (π / 3)) : ℤ) * (π / 3)) = Real.cos (foldAngle θ) := by
  unfold foldAngle
  rw [Real.cos_abs]
  congr 1
  ring

lemma cos_foldAngle_ge (θ : ℝ) : Real.sqrt 3 / 2 ≤ Real.cos (foldAngle θ) := by
  rw [← Real.cos_pi_div_six]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (foldAngle_nonneg θ) (by linarith [Real.pi_pos])
    (foldAngle_le θ)

lemma cos_foldAngle_pos (θ : ℝ) : 0 < Real.cos (foldAngle θ) := by
  have := cos_foldAngle_ge θ
  have : 0 < Real.sqrt 3 := by positivity
  linarith

end FourteenCover
