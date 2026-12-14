import FourteenCover.AngleMeas

/-!
# The structure of the test points

* the test points come in blocks of six: entry `6b + k` is the rotation by `kπ/3` of entry `6b`;
* `reps` lists the first entry of each block;
* the boxes `tpBox` contain the test points;
* the weighted set of test points is invariant under the conjugation.
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

/-- The rotation by `π/3` in the coordinates of the test points. -/
def rotk (t : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ := (-t.2.1, t.1 + t.2.1, t.2.2)

/-- The point of the coordinates `(i, j)`. -/
def tpt (t : ℤ × ℤ × ℕ) : ℂ := ⟨0.035 * ((t.1 : ℝ) + (t.2.1 : ℝ) / 2), 0.035 * (Real.sqrt 3 / 2) * (t.2.1 : ℝ)⟩

lemma tpt_rotk (t : ℤ × ℤ × ℕ) : tpt (rotk t) = rot (π / 3) (tpt t) := by
  have h3 := sqrt3_mul_self
  apply Complex.ext
  · rw [rot_pi3_re]; simp only [tpt, rotk]; push_cast
    have : Real.sqrt 3 / 2 * (0.035 * (Real.sqrt 3 / 2) * (t.2.1 : ℝ)) =
      0.035 * (Real.sqrt 3 * Real.sqrt 3) * t.2.1 / 4 := by ring
    rw [this, h3]; ring
  · rw [rot_pi3_im]; simp only [tpt, rotk]; push_cast; ring

/-- Blocks of six rotated entries. -/
def blocksOK : List (ℤ × ℤ × ℕ) → Bool
  | a :: b :: c :: d :: e :: f :: rest =>
    b == rotk a && c == rotk b && d == rotk c && e == rotk d && f == rotk e && blocksOK rest
  | [] => true
  | _ => false

set_option maxRecDepth 100000 in
lemma testData_blocks : blocksOK testData = true := by decide

set_option maxRecDepth 100000 in
lemma testData_length : testData.length = 888 := by decide

lemma blocks_get : ∀ (l : List (ℤ × ℤ × ℕ)), blocksOK l = true → ∀ (b k : ℕ), k < 6 →
    (h : 6 * b + k < l.length) →
    l.get ⟨6 * b + k, h⟩ = rotk^[k] (l.get ⟨6 * b, by omega⟩)
  | a :: b' :: c :: d :: e :: f :: rest, hl, b, k, hk, h => by
    simp only [blocksOK, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hl
    rcases b with _ | b
    · interval_cases k <;> simp [h1, h2, h3, h4, h5]
    · have ih := blocks_get rest h6 b k hk (by simp at h; omega)
      have e1 : (a :: b' :: c :: d :: e :: f :: rest).get ⟨6 * (b + 1) + k, h⟩ =
          rest.get ⟨6 * b + k, by simp at h; omega⟩ := by
        simp only [List.get_eq_getElem,
          show 6 * (b + 1) + k = (6 * b + k) + 1 + 1 + 1 + 1 + 1 + 1 by ring, List.getElem_cons_succ]
      have e2 : (a :: b' :: c :: d :: e :: f :: rest).get ⟨6 * (b + 1), by omega⟩ =
          rest.get ⟨6 * b, by simp at h; omega⟩ := by
        simp only [List.get_eq_getElem,
          show 6 * (b + 1) = 6 * b + 1 + 1 + 1 + 1 + 1 + 1 by ring, List.getElem_cons_succ]
      rw [e1, e2, ih]
  | [], _, b, k, _, h => by simp at h
  | [_], hl, _, _, _, _ => by simp [blocksOK] at hl
  | [_, _], hl, _, _, _, _ => by simp [blocksOK] at hl
  | [_, _, _], hl, _, _, _, _ => by simp [blocksOK] at hl
  | [_, _, _, _], hl, _, _, _, _ => by simp [blocksOK] at hl
  | [_, _, _, _, _], hl, _, _, _, _ => by simp [blocksOK] at hl

lemma tpt_iter (t : ℤ × ℤ × ℕ) (k : ℕ) : tpt (rotk^[k] t) = rot (k * (π / 3)) (tpt t) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, CharP.cast_eq_zero, zero_mul]
    unfold rot; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', tpt_rotk, ih, rot_rot]
    congr 1; push_cast; ring

lemma weight_iter (t : ℤ × ℤ × ℕ) (k : ℕ) : (rotk^[k] t).2.2 = t.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih

lemma yPt_eq (i : TY) : yPt i = tpt (testData.get i) := by
  unfold yPt tpt; rfl

lemma wY_eq (i : TY) : wY i = ((testData.get i).2.2 : ℝ) / 2 ^ 40 := by
  unfold wY; rfl

/-! ### Representatives -/

lemma repsOf_get : ∀ (l : List (ℤ × ℤ × ℕ)) (b : ℕ) (h : b < (CA.repsOf l).length),
    ∃ h' : 6 * b < l.length, (CA.repsOf l).get ⟨b, h⟩ = l.get ⟨6 * b, h'⟩
  | a :: b' :: c :: d :: e :: f :: rest, b, h => by
    rcases b with _ | b
    · exact ⟨by simp, rfl⟩
    · simp only [CA.repsOf, List.length_cons] at h
      obtain ⟨h', ih⟩ := repsOf_get rest b (by omega)
      refine ⟨by simp; omega, ?_⟩
      simp only [CA.repsOf, List.get_eq_getElem, List.getElem_cons_succ] at ih ⊢
      rw [ih]
      simp only [show 6 * (b + 1) = 6 * b + 1 + 1 + 1 + 1 + 1 + 1 by ring, List.getElem_cons_succ]
  | [], b, h => by simp [CA.repsOf] at h
  | [_], b, h => by simp [CA.repsOf] at h
  | [_, _], b, h => by simp [CA.repsOf] at h
  | [_, _, _], b, h => by simp [CA.repsOf] at h
  | [_, _, _, _], b, h => by simp [CA.repsOf] at h
  | [_, _, _, _, _], b, h => by simp [CA.repsOf] at h

set_option maxRecDepth 100000 in
lemma reps_length : CA.reps.length = 148 := by decide

end FourteenCover
