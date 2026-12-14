import FourteenCover.Trig64P

/-!
# Size bounds of the cosine enclosures

The enclosures of `2³⁰ cos` computed by `cosQ` and `cosF` have entries of absolute value at most
`2³³`.
-/

namespace FourteenCover.T64

open FourteenCover.C FourteenCover.C64 FourteenCover.I64 FourteenCover.TT

lemma cosQcore_bnd (j : Int64) (hj0 : 0 ≤ j.toInt) (hj1 : j.toInt < 256) (c sv : Iv)
    (b1 : -2147483648 < c.lo ∧ c.lo < 2147483648) (b2 : -2147483648 < c.hi ∧ c.hi < 2147483648)
    (b3 : -2147483648 < sv.lo ∧ sv.lo < 2147483648) (b4 : -2147483648 < sv.hi ∧ sv.hi < 2147483648) :
    |(cosQcore j c sv).lo.toInt| ≤ 2 ^ 33 ∧ |(cosQcore j c sv).hi.toInt| ≤ 2 ^ 33 := by
  obtain ⟨hmx, heh, q1, q2, q3, q4⟩ := el_eh j hj0 hj1
  have a1 : |(toI c.lo).toInt| < 2 ^ 31 := by rw [toI_toInt _ b1.1 b1.2]; exact abs31 b1.1 b1.2
  have a2 : |(toI c.hi).toInt| < 2 ^ 31 := by rw [toI_toInt _ b2.1 b2.2]; exact abs31 b2.1 b2.2
  have a3 : |(toI sv.lo).toInt| < 2 ^ 31 := by rw [toI_toInt _ b3.1 b3.2]; exact abs31 b3.1 b3.2
  have a4 : |(toI sv.hi).toInt| < 2 ^ 31 := by rw [toI_toInt _ b4.1 b4.2]; exact abs31 b4.1 b4.2
  have a5 : |(S - 1).toInt| < 2 ^ 31 := by rw [show (S - 1).toInt = 1073741823 from rfl]; norm_num
  have a6 : |S.toInt| < 2 ^ 31 := by rw [S_toInt]; norm_num
  have a7 : |(max ((j * 4685082) >>> 20 - 1) 0).toInt| < 2 ^ 31 := by
    rw [hmx]; exact abs31 (by omega) (by omega)
  have a8 : |((j * 4685083) >>> 20 + 2).toInt| < 2 ^ 31 := by
    rw [heh]; exact abs31 (by omega) (by omega)
  have bb1 := ivMul30_bounds (a := ⟨toI c.lo, toI c.hi⟩) (b := ⟨S - 1, S⟩) a1 a2 a5 a6
  have bb2 := ivMul30_bounds (a := ⟨toI sv.lo, toI sv.hi⟩)
    (b := ⟨max ((j * 4685082) >>> 20 - 1) 0, (j * 4685083) >>> 20 + 2⟩) a3 a4 a7 a8
  unfold cosQcore
  simp only
  generalize ivMul30 ⟨toI c.lo, toI c.hi⟩ ⟨S - 1, S⟩ = cc at bb1 ⊢
  generalize ivMul30 ⟨toI sv.lo, toI sv.hi⟩ ⟨max ((j * 4685082) >>> 20 - 1) 0,
      (j * 4685083) >>> 20 + 2⟩ = ss at bb2 ⊢
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := bb1
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩⟩ := bb2
  generalize cc.lo = x1 at c1 c2 ⊢
  generalize cc.hi = x2 at c3 c4 ⊢
  generalize ss.lo = y1 at d1 d2 ⊢
  generalize ss.hi = y2 at d3 d4 ⊢
  have t1 := toInt_sub x1 y2 (by unfold T; omega) (by unfold T; omega)
  have t2 := toInt_sub x2 y1 (by unfold T; omega) (by unfold T; omega)
  rw [t1, t2, abs_le, abs_le]
  constructor <;> constructor <;> omega

lemma wideCos_bnd : |wideCos.lo.toInt| ≤ 2 ^ 33 ∧ |wideCos.hi.toInt| ≤ 2 ^ 33 := by
  rw [show wideCos.lo.toInt = -1073741832 from rfl, show wideCos.hi.toInt = 1073741832 from rfl]
  norm_num

lemma cosQ_bnd (K : Int64) : |(cosQ K).lo.toInt| ≤ 2 ^ 33 ∧ |(cosQ K).hi.toInt| ≤ 2 ^ 33 := by
  unfold cosQ
  by_cases g1 : (decide (0 ≤ K) && decide (K ≤ Q4)) = true
  · rw [g1]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    simp only [decide_le, Q4_toInt, Bool.and_eq_true, decide_eq_true_eq] at g1
    have h0 : 0 ≤ K.toInt := by have := g1.1; rwa [show (0 : Int64).toInt = 0 from rfl] at this
    have h1 : K.toInt ≤ 377487360 := g1.2
    have hk : (K >>> 8).toInt = K.toInt / 256 := by
      rw [toInt_shiftRight K 8 (by norm_num)]; norm_num
    have hk256 : ((K >>> 8) * 256).toInt = K.toInt / 256 * 256 := by
      rw [toInt_mul _ _ (by rw [hk, show (256 : Int64).toInt = 256 from rfl]; unfold T; omega)
        (by rw [hk, show (256 : Int64).toInt = 256 from rfl]; unfold T; omega), hk]
      rfl
    have hj : (K - (K >>> 8) * 256).toInt = K.toInt % 256 := by
      rw [toInt_sub _ _ (by rw [hk256]; unfold T; omega) (by rw [hk256]; unfold T; omega), hk256]
      omega
    have hjr0 : 0 ≤ K.toInt % 256 := Int.emod_nonneg _ (by norm_num)
    have hjr1 : K.toInt % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
    generalize cosTab[(K >>> 8).toNat]! = c
    generalize cosTab[1474560 - (K >>> 8).toNat]! = sv
    by_cases hg : (small c.lo && small c.hi && small sv.lo && small sv.hi) = true
    · rw [hg]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
      exact cosQcore_bnd _ (by rw [hj]; exact hjr0) (by rw [hj]; exact hjr1) c sv
        (small_spec g1) (small_spec g2) (small_spec g3) (small_spec g4)
    · simp only [Bool.not_eq_true] at hg
      rw [hg]
      simp only [Bool.not_false, if_true]
      exact wideCos_bnd
  · simp only [Bool.not_eq_true] at g1
    rw [g1]
    simp only [Bool.not_false, if_true]
    exact wideCos_bnd

lemma negC_bnd {v : Iv64} (h : |v.lo.toInt| ≤ 2 ^ 33 ∧ |v.hi.toInt| ≤ 2 ^ 33) :
    |(negC v).lo.toInt| ≤ 2 ^ 33 ∧ |(negC v).hi.toInt| ≤ 2 ^ 33 := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  unfold negC
  have e1 : (S + 8).toInt = 1073741832 := rfl
  have e2 : (-S - 8).toInt = -1073741832 := rfl
  have m1 : (min v.hi (S + 8)).toInt = min v.hi.toInt 1073741832 := by rw [toInt_min, e1]
  have m2 : (max v.lo (-S - 8)).toInt = max v.lo.toInt (-1073741832) := by rw [toInt_max, e2]
  simp only
  rw [toInt_neg _ (by rw [m1]; unfold T; omega), toInt_neg _ (by rw [m2]; unfold T; omega), m1, m2,
    abs_le, abs_le]
  constructor <;> constructor <;> omega

/-- **Size of the cosine enclosures.** -/
theorem cosF_bnd (K : Int64) : |(cosF K).lo.toInt| ≤ 2 ^ 33 ∧ |(cosF K).hi.toInt| ≤ 2 ^ 33 := by
  unfold cosF
  by_cases g : inB K (4 * FG) = true
  · rw [g]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    generalize redG K = r
    split_ifs
    · exact cosQ_bnd _
    · exact negC_bnd (cosQ_bnd _)
    · exact negC_bnd (cosQ_bnd _)
    · exact cosQ_bnd _
  · simp only [Bool.not_eq_true] at g
    rw [g]
    simp only [Bool.not_false, if_true]
    exact wideCos_bnd

end FourteenCover.T64
