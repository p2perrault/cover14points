/-
# `Int64` arithmetic: exactness lemmas

`Int64` operations are those of `BitVec 64`; their values `toInt` agree with the integer operations
whenever the exact result lies in `[−2⁶³, 2⁶³)`.
-/
import FourteenCover.Imports

namespace FourteenCover.I64

/-- `2⁶³`. -/
abbrev T : ℤ := 9223372036854775808

lemma bmod_self {x : ℤ} (h1 : -T ≤ x) (h2 : x < T) : x.bmod (2 ^ 64) = x := by
  unfold T at h1 h2
  rw [Int.bmod_def]
  norm_num
  split_ifs <;> omega

lemma toInt_ge (a : Int64) : -T ≤ a.toInt := by
  have h := Int.le_bmod (x := (a.toBitVec.toNat : ℤ)) (m := 2 ^ 64) (by norm_num)
  unfold Int64.toInt
  rw [BitVec.toInt_eq_toNat_bmod]
  norm_num at h ⊢
  linarith

lemma toInt_lt (a : Int64) : a.toInt < T := by
  have h := Int.bmod_lt (x := (a.toBitVec.toNat : ℤ)) (m := 2 ^ 64) (by norm_num)
  unfold Int64.toInt
  rw [BitVec.toInt_eq_toNat_bmod]
  norm_num at h ⊢
  linarith

lemma toInt_add (a b : Int64) (h1 : -T ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < T) :
    (a + b).toInt = a.toInt + b.toInt := by
  show (a.toBitVec + b.toBitVec).toInt = _
  rw [BitVec.toInt_add]
  exact bmod_self h1 h2

lemma toInt_sub (a b : Int64) (h1 : -T ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < T) :
    (a - b).toInt = a.toInt - b.toInt := by
  show (a.toBitVec - b.toBitVec).toInt = _
  rw [BitVec.toInt_sub]
  exact bmod_self h1 h2

lemma toInt_mul (a b : Int64) (h1 : -T ≤ a.toInt * b.toInt) (h2 : a.toInt * b.toInt < T) :
    (a * b).toInt = a.toInt * b.toInt := by
  show (a.toBitVec * b.toBitVec).toInt = _
  rw [BitVec.toInt_mul]
  exact bmod_self h1 h2

lemma toInt_neg (a : Int64) (h : -T < a.toInt) : (-a).toInt = -a.toInt := by
  have e : a.toInt = a.toBitVec.toInt := rfl
  have hl := toInt_lt a
  show (-a.toBitVec).toInt = _
  rw [BitVec.toInt_neg, ← e]
  exact bmod_self (by linarith) (by linarith)

lemma lt_iff (a b : Int64) : a < b ↔ a.toInt < b.toInt := by
  show (a.toBitVec.slt b.toBitVec = true) ↔ _
  simp [BitVec.slt, Int64.toInt]

lemma le_iff (a b : Int64) : a ≤ b ↔ a.toInt ≤ b.toInt := by
  show (a.toBitVec.sle b.toBitVec = true) ↔ _
  simp [BitVec.sle, Int64.toInt]

lemma decide_lt (a b : Int64) : decide (a < b) = decide (a.toInt < b.toInt) := by
  simp [lt_iff]

lemma decide_le (a b : Int64) : decide (a ≤ b) = decide (a.toInt ≤ b.toInt) := by
  simp [le_iff]

lemma toInt_max (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = _
  by_cases h : a ≤ b
  · rw [if_pos h, max_eq_right ((le_iff a b).mp h)]
  · rw [if_neg h, max_eq_left (le_of_lt (not_le.mp (fun h' => h ((le_iff a b).mpr h'))))]

lemma toInt_min (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  by_cases h : a ≤ b
  · rw [if_pos h, min_eq_left ((le_iff a b).mp h)]
  · rw [if_neg h, min_eq_right (le_of_lt (not_le.mp (fun h' => h ((le_iff a b).mpr h'))))]

lemma toInt_ofInt (x : ℤ) (h1 : -T ≤ x) (h2 : x < T) : (Int64.ofInt x).toInt = x := by
  show (BitVec.ofInt 64 x).toInt = x
  rw [BitVec.toInt_ofInt]
  exact bmod_self h1 h2

lemma toInt_ofNat (n : ℕ) (h : (n : ℤ) < T) : (Int64.ofNat n).toInt = n := by
  show (BitVec.ofNat 64 n).toInt = n
  rw [BitVec.toInt_ofNat]
  exact bmod_self (by omega) h

lemma toInt_lit (n : ℕ) (h : (n : ℤ) < T) : (OfNat.ofNat n : Int64).toInt = n :=
  toInt_ofNat n h

lemma toInt_shiftRight (a : Int64) (k : ℕ) (hk : k < 64) :
    (a >>> (OfNat.ofNat k : Int64)).toInt = a.toInt / 2 ^ k := by
  have hs : ((OfNat.ofNat k : Int64).toBitVec.smod 64).toNat = k := by
    interval_cases k <;> decide
  show (BitVec.sshiftRight' a.toBitVec ((OfNat.ofNat k : Int64).toBitVec.smod 64)).toInt = _
  rw [BitVec.sshiftRight_eq', hs, BitVec.sshiftRight_eq, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow]
  have e : a.toInt = a.toBitVec.toInt := rfl
  rw [← e]
  have hT := toInt_lt a
  have hT' := toInt_ge a
  have hp : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  push_cast
  apply bmod_self
  · rcases le_or_lt 0 a.toInt with h0 | h0
    · have := Int.ediv_nonneg h0 (by linarith : (0:ℤ) ≤ 2 ^ k)
      linarith
    · have h3 : a.toInt ≤ a.toInt / 2 ^ k := by
        rw [Int.le_ediv_iff_mul_le (by linarith)]
        nlinarith
      linarith
  · rcases le_or_lt 0 a.toInt with h0 | h0
    · have := Int.ediv_le_self (2 ^ k) h0
      linarith
    · have : a.toInt / 2 ^ k < 0 := Int.ediv_neg' h0 (by linarith)
      linarith

end FourteenCover.I64
