import FourteenCover.Trig64P
import FCComp.KSweep

/-!
# `Int64` helpers for the cell bound of `K`

General shifts, `ceilShr`, `mulShr`, `wrapd`, `normArc`.

Everything in this file is proved (no `sorry`).
-/

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64

lemma i64_ext {a b : Int64} (h : a.toInt = b.toInt) : a = b := by
  rcases a with ⟨⟨a⟩⟩
  rcases b with ⟨⟨b⟩⟩
  have : a = b := BitVec.toInt_inj.mp h
  subst this; rfl

lemma eq_lit_of_toInt {s : Int64} (h0 : 0 ≤ s.toInt) (h1 : s.toInt < 64) :
    s = (OfNat.ofNat s.toInt.toNat : Int64) := by
  apply i64_ext
  rw [toInt_lit _ (by unfold T; omega)]
  omega

lemma toInt_shr (a s : Int64) (h0 : 0 ≤ s.toInt) (h1 : s.toInt < 64) :
    (a >>> s).toInt = a.toInt / 2 ^ s.toInt.toNat := by
  rw [eq_lit_of_toInt h0 h1]
  rw [toInt_shiftRight a _ (by omega)]
  congr 2
  rw [toInt_lit _ (by unfold T; omega)]
  omega

/-- Literals. -/
lemma lt (n : ℕ) (h : (n : ℤ) < T) : (OfNat.ofNat n : Int64).toInt = n := toInt_lit n h

lemma toInt_shr_lit (a : Int64) (k : ℕ) (hk : k < 64) :
    (a >>> (OfNat.ofNat k : Int64)).toInt = a.toInt / 2 ^ k := toInt_shiftRight a k hk

lemma ceilShr_spec (a s : Int64) (ha : -T < a.toInt) (h0 : 0 ≤ s.toInt) (h1 : s.toInt < 64) :
    (ceilShr a s).toInt = -((-a.toInt) / 2 ^ s.toInt.toNat) := by
  unfold ceilShr
  have e1 : (-a).toInt = -a.toInt := toInt_neg a ha
  have e2 := toInt_shr (-a) s h0 h1
  rw [e1] at e2
  have hp : (1 : ℤ) ≤ 2 ^ s.toInt.toNat := one_le_pow₀ (by norm_num)
  have hb : -T < ((-a) >>> s).toInt := by
    rw [e2]
    have hl := toInt_lt a
    rcases le_or_lt 0 (-a.toInt) with h | h
    · have := Int.ediv_nonneg h (by linarith : (0 : ℤ) ≤ 2 ^ s.toInt.toNat)
      unfold T at *; omega
    · have h3 : -a.toInt ≤ -a.toInt / 2 ^ s.toInt.toNat := by
        rw [Int.le_ediv_iff_mul_le (by linarith)]
        nlinarith
      unfold T at *; omega
  rw [toInt_neg _ hb, e2]

/-- `ceilShr` is the ceiling of the quotient (real form). -/
lemma ceil_div_ge (x : ℤ) (n : ℕ) : (x : ℝ) / 2 ^ n ≤ ((-((-x) / 2 ^ n) : ℤ) : ℝ) :=
  FourteenCover.T64.real_le_ceil x n

lemma ediv_ediv' (a b c : ℤ) (hb : 0 < b) (hc : 0 < c) : a / b / c = a / (b * c) := by
  have key : ∀ x, x ≤ a / b / c ↔ x ≤ a / (b * c) := by
    intro x
    rw [Int.le_ediv_iff_mul_le hc, Int.le_ediv_iff_mul_le hb, Int.le_ediv_iff_mul_le (mul_pos hb hc)]
    constructor <;> intro h <;> linarith [show x * c * b = x * (b * c) by ring]
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

lemma mulShr_spec (a b k : Int64) (ha1 : -2 ^ 33 < a.toInt) (ha2 : a.toInt < 2 ^ 33)
    (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 2 ^ 44) (hk0 : 22 ≤ k.toInt) (hk1 : k.toInt < 64) :
    (mulShr a b k).toInt = a.toInt * b.toInt / 2 ^ k.toInt.toNat := by
  unfold mulShr
  simp only
  have c22 : (4194304 : Int64).toInt = 4194304 := lt _ (by unfold T; norm_num)
  have e1 : (b >>> 22).toInt = b.toInt / 2 ^ 22 := toInt_shr_lit b 22 (by norm_num)
  have hbh0 : 0 ≤ b.toInt / 2 ^ 22 := Int.ediv_nonneg hb0 (by norm_num)
  have hbh1 : b.toInt / 2 ^ 22 < 2 ^ 22 := by
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; norm_num; omega
  have e2 : (b >>> 22 * 4194304).toInt = b.toInt / 2 ^ 22 * 4194304 := by
    rw [toInt_mul _ _ (by rw [e1, c22]; unfold T; omega) (by rw [e1, c22]; unfold T; omega), e1, c22]
  have hmod : b.toInt - b.toInt / 2 ^ 22 * 4194304 = b.toInt % 2 ^ 22 := by
    rw [Int.emod_def]; norm_num; ring
  have hbl0 : 0 ≤ b.toInt % 2 ^ 22 := Int.emod_nonneg _ (by norm_num)
  have hbl1 : b.toInt % 2 ^ 22 < 2 ^ 22 := Int.emod_lt_of_pos _ (by norm_num)
  have e3 : (b - b >>> 22 * 4194304).toInt = b.toInt % 2 ^ 22 := by
    rw [toInt_sub _ _ (by rw [e2]; unfold T; omega) (by rw [e2]; unfold T; omega), e2, hmod]
  have m1 : |a.toInt * (b.toInt / 2 ^ 22)| < 2 ^ 55 := by
    rw [abs_mul, abs_of_nonneg hbh0]
    have : |a.toInt| < 2 ^ 33 := abs_lt.mpr ⟨by linarith, ha2⟩
    calc |a.toInt| * (b.toInt / 2 ^ 22) ≤ |a.toInt| * 2 ^ 22 := by
          apply mul_le_mul_of_nonneg_left hbh1.le (abs_nonneg _)
      _ < 2 ^ 33 * 2 ^ 22 := by apply mul_lt_mul_of_pos_right this (by norm_num)
      _ = 2 ^ 55 := by norm_num
  have m2 : |a.toInt * (b.toInt % 2 ^ 22)| < 2 ^ 55 := by
    rw [abs_mul, abs_of_nonneg hbl0]
    have : |a.toInt| < 2 ^ 33 := abs_lt.mpr ⟨by linarith, ha2⟩
    calc |a.toInt| * (b.toInt % 2 ^ 22) ≤ |a.toInt| * 2 ^ 22 := by
          apply mul_le_mul_of_nonneg_left hbl1.le (abs_nonneg _)
      _ < 2 ^ 33 * 2 ^ 22 := by apply mul_lt_mul_of_pos_right this (by norm_num)
      _ = 2 ^ 55 := by norm_num
  rw [abs_lt] at m1 m2
  have e4 : (a * b >>> 22).toInt = a.toInt * (b.toInt / 2 ^ 22) := by
    rw [toInt_mul _ _ (by rw [e1]; unfold T; omega) (by rw [e1]; unfold T; omega), e1]
  have e5 : (a * (b - b >>> 22 * 4194304)).toInt = a.toInt * (b.toInt % 2 ^ 22) := by
    rw [toInt_mul _ _ (by rw [e3]; unfold T; omega) (by rw [e3]; unfold T; omega), e3]
  have e6 : ((a * (b - b >>> 22 * 4194304)) >>> 22).toInt = a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 := by
    rw [toInt_shr_lit _ 22 (by norm_num), e5]
  have q2a : -2 ^ 33 ≤ a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 := by
    have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2 ^ 22) m2.1.le
    norm_num at this ⊢; omega
  have q2b : a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 ≤ 2 ^ 33 := by
    have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2 ^ 22) m2.2.le
    norm_num at this ⊢; omega
  have hsum : -T ≤ a.toInt * (b.toInt / 2 ^ 22) + a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 ∧
      a.toInt * (b.toInt / 2 ^ 22) + a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 < T := by
    unfold T; constructor <;> omega
  have e7 : (a * b >>> 22 + (a * (b - b >>> 22 * 4194304)) >>> 22).toInt =
      a.toInt * (b.toInt / 2 ^ 22) + a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 := by
    rw [toInt_add _ _ (by rw [e4, e6]; exact hsum.1) (by rw [e4, e6]; exact hsum.2), e4, e6]
  have ek : (k - 22).toInt = k.toInt - 22 := by
    rw [toInt_sub _ _ (by rw [lt 22 (by unfold T; norm_num)]; unfold T; omega)
      (by rw [lt 22 (by unfold T; norm_num)]; unfold T; omega), lt 22 (by unfold T; norm_num)]
    norm_num
  rw [toInt_shr _ _ (by rw [ek]; omega) (by rw [ek]; omega), e7, ek]
  -- arithmetic
  have hsplit : a.toInt * b.toInt = a.toInt * (b.toInt % 2 ^ 22) + (a.toInt * (b.toInt / 2 ^ 22)) * 2 ^ 22 := by
    have := Int.emod_add_ediv b.toInt (2 ^ 22)
    calc a.toInt * b.toInt = a.toInt * (b.toInt % 2 ^ 22 + 2 ^ 22 * (b.toInt / 2 ^ 22)) := by rw [this]
      _ = _ := by ring
  have hq : a.toInt * b.toInt / 2 ^ 22 = a.toInt * (b.toInt / 2 ^ 22) + a.toInt * (b.toInt % 2 ^ 22) / 2 ^ 22 := by
    rw [hsplit, Int.add_mul_ediv_right _ _ (by norm_num)]; ring
  rw [← hq, ediv_ediv' _ _ _ (by norm_num) (by positivity), ← pow_add]
  congr 2
  omega

lemma mulShrC_spec (a b k : Int64) (ha1 : -2 ^ 33 < a.toInt) (ha2 : a.toInt < 2 ^ 33)
    (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 2 ^ 44) (hk0 : 22 ≤ k.toInt) (hk1 : k.toInt < 64) :
    (mulShrC a b k).toInt = -((-a.toInt) * b.toInt / 2 ^ k.toInt.toNat) := by
  unfold mulShrC
  have ea : (-a).toInt = -a.toInt := toInt_neg a (by unfold T; omega)
  have h := mulShr_spec (-a) b k (by rw [ea]; omega) (by rw [ea]; omega) hb0 hb1 hk0 hk1
  rw [ea] at h
  have hb : -T < (mulShr (-a) b k).toInt := by
    rw [h]
    have : |(-a.toInt) * b.toInt| < 2 ^ 77 := by
      rw [abs_mul]
      have h1 : |-a.toInt| < 2 ^ 33 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith, ha2⟩
      have h2 : |b.toInt| < 2 ^ 44 := abs_lt.mpr ⟨by linarith, hb1⟩
      calc |-a.toInt| * |b.toInt| < 2 ^ 33 * 2 ^ 44 := by
            apply mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 ^ 77 := by norm_num
    rw [abs_lt] at this
    have hk : (2 : ℤ) ^ 22 ≤ 2 ^ k.toInt.toNat := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : -2 ^ 55 ≤ (-a.toInt) * b.toInt / 2 ^ k.toInt.toNat := by
      rw [Int.le_ediv_iff_mul_le (by positivity)]
      nlinarith
    unfold T; omega
  rw [toInt_neg _ hb, h]

/-! ### `wrapd` and `normArc` -/

@[simp] lemma FG_v : FG.toInt = 1509949440 := lt _ (by unfold T; norm_num)
@[simp] lemma HFG_v : HFG.toInt = 754974720 := lt _ (by unfold T; norm_num)
lemma FG2_v : (2 * FG).toInt = 3019898880 := by
  rw [toInt_mul _ _ (by rw [lt 2 (by unfold T; norm_num), FG_v]; unfold T; norm_num)
    (by rw [lt 2 (by unfold T; norm_num), FG_v]; unfold T; norm_num), lt 2 (by unfold T; norm_num), FG_v]; norm_num

/-- `wrapd d ≡ d (mod G)`, in `(−G/2, G/2]` for `d ∈ [−2G, 2G)`. -/
lemma wrapd_spec (d : Int64) (h1 : -6039797760 < d.toInt) (h2 : d.toInt < 6039797760) :
    ∃ j : ℤ, (wrapd d).toInt = d.toInt - j * 1509949440 ∧
      (-3019898880 ≤ d.toInt → d.toInt < 3019898880 →
        -754974720 < (wrapd d).toInt ∧ (wrapd d).toInt ≤ 754974720) := by
  unfold wrapd
  have nF : (-FG).toInt = -1509949440 := by rw [toInt_neg _ (by rw [FG_v]; unfold T; norm_num), FG_v]
  -- the first reduction
  obtain ⟨r, j1, hr, hrj, hrr⟩ : ∃ r : Int64, ∃ j1 : ℤ,
      (if 0 ≤ d ∧ d < FG then d else if -FG ≤ d ∧ d < 0 then d + FG
        else if FG ≤ d ∧ d < 2 * FG then d - FG else d + 2 * FG) = r ∧
      (r.toInt = d.toInt - j1 * 1509949440 ∧ -2 ≤ j1 ∧ j1 ≤ 1) ∧
      (-3019898880 ≤ d.toInt → d.toInt < 3019898880 → 0 ≤ r.toInt ∧ r.toInt < 1509949440) := by
    have z : (0 : Int64).toInt = 0 := rfl
    by_cases c1 : 0 ≤ d ∧ d < FG
    · rw [if_pos c1]
      rw [le_iff, lt_iff, z, FG_v] at c1
      exact ⟨d, 0, rfl, ⟨by ring, by norm_num, by norm_num⟩, fun _ _ => ⟨c1.1, c1.2⟩⟩
    rw [if_neg c1]
    rw [le_iff, lt_iff, z, FG_v] at c1
    by_cases c2 : -FG ≤ d ∧ d < 0
    · rw [if_pos c2]
      rw [le_iff, lt_iff, z, nF] at c2
      refine ⟨_, -1, rfl, ⟨?_, by norm_num, by norm_num⟩, ?_⟩
      · rw [toInt_add _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; ring
      · intro _ _
        rw [toInt_add _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; omega
    rw [if_neg c2]
    rw [le_iff, lt_iff, z, nF] at c2
    by_cases c3 : FG ≤ d ∧ d < 2 * FG
    · rw [if_pos c3]
      rw [le_iff, lt_iff, FG_v, FG2_v] at c3
      refine ⟨_, 1, rfl, ⟨?_, by norm_num, by norm_num⟩, ?_⟩
      · rw [toInt_sub _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; ring
      · intro _ _
        rw [toInt_sub _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; omega
    rw [if_neg c3]
    rw [le_iff, lt_iff, FG_v, FG2_v] at c3
    refine ⟨_, -2, rfl, ⟨?_, by norm_num, by norm_num⟩, ?_⟩
    · rw [toInt_add _ _ (by rw [FG2_v]; unfold T; omega) (by rw [FG2_v]; unfold T; omega), FG2_v]; ring
    · intro h3 h4
      rw [toInt_add _ _ (by rw [FG2_v]; unfold T; omega) (by rw [FG2_v]; unfold T; omega), FG2_v]; omega
  rw [hr]
  obtain ⟨hrj, hj1, hj2⟩ := hrj
  have hrb1 : -T < r.toInt - 1509949440 := by
    unfold T; omega
  by_cases hc : HFG < r
  · rw [if_pos hc]
    rw [lt_iff, HFG_v] at hc
    have hT := toInt_lt r
    refine ⟨j1 + 1, ?_, ?_⟩
    · rw [toInt_sub _ _ (by rw [FG_v]; unfold T at *; omega) (by rw [FG_v]; unfold T at *; omega), FG_v, hrj]
      ring
    · intro h3 h4
      have := hrr h3 h4
      rw [toInt_sub _ _ (by rw [FG_v]; unfold T at *; omega) (by rw [FG_v]; unfold T at *; omega), FG_v]
      omega
  · rw [if_neg hc]
    rw [lt_iff, HFG_v] at hc
    refine ⟨j1, hrj, fun h3 h4 => ?_⟩
    have := hrr h3 h4
    omega

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64

lemma mulShr_lit (a b : Int64) (k : ℕ) (hk0 : 22 ≤ k) (hk1 : k < 64)
    (ha1 : -2 ^ 33 < a.toInt) (ha2 : a.toInt < 2 ^ 33) (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 2 ^ 44) :
    (mulShr a b (OfNat.ofNat k)).toInt = a.toInt * b.toInt / 2 ^ k := by
  have e : (OfNat.ofNat k : Int64).toInt = k := lt k (by unfold T; omega)
  rw [mulShr_spec _ _ _ ha1 ha2 hb0 hb1 (by rw [e]; omega) (by rw [e]; omega), e, Int.toNat_natCast]

lemma mulShrC_lit (a b : Int64) (k : ℕ) (hk0 : 22 ≤ k) (hk1 : k < 64)
    (ha1 : -2 ^ 33 < a.toInt) (ha2 : a.toInt < 2 ^ 33) (hb0 : 0 ≤ b.toInt) (hb1 : b.toInt < 2 ^ 44) :
    (mulShrC a b (OfNat.ofNat k)).toInt = -((-a.toInt) * b.toInt / 2 ^ k) := by
  have e : (OfNat.ofNat k : Int64).toInt = k := lt k (by unfold T; omega)
  rw [mulShrC_spec _ _ _ ha1 ha2 hb0 hb1 (by rw [e]; omega) (by rw [e]; omega), e, Int.toNat_natCast]

end FourteenCover.KC
