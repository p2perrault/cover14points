import FourteenCover.KSeg

/-!
# The bound of `K` over a polar cell (`kpolarRaw`)

Near the origin the table is indexed by polar cells `|v| ∈ [p1, p2]`, `arg v ∈ [ang K1, ang K2]`.
The term `λ = 0` is handled with the exact polar data, the other terms with the bounding box.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (latticePt KIntegrand)
open FourteenCover.C (Iv cosTab)
open scoped Real

/-! ### Ranges of the trigonometric enclosures -/

/-- Both ends of the enclosure are at most `2³³` in absolute value. -/
def Bnd33 (v : Iv64) : Prop :=
  -2 ^ 33 ≤ v.lo.toInt ∧ v.lo.toInt ≤ 2 ^ 33 ∧ -2 ^ 33 ≤ v.hi.toInt ∧ v.hi.toInt ≤ 2 ^ 33

lemma wideCos_bnd : Bnd33 wideCos := by
  have e1 : wideCos.lo.toInt = -1073741832 := rfl
  have e2 : wideCos.hi.toInt = 1073741832 := rfl
  unfold Bnd33
  rw [e1, e2]
  norm_num

lemma cosQcore_bnd (j : Int64) (hj0 : 0 ≤ j.toInt) (hj1 : j.toInt < 256) (c sv : Iv)
    (b1 : -2147483648 < c.lo ∧ c.lo < 2147483648) (b2 : -2147483648 < c.hi ∧ c.hi < 2147483648)
    (b3 : -2147483648 < sv.lo ∧ sv.lo < 2147483648) (b4 : -2147483648 < sv.hi ∧ sv.hi < 2147483648) :
    Bnd33 (cosQcore j c sv) := by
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
  have t1 := toInt_sub cc.lo ss.hi (by unfold T; omega) (by unfold T; omega)
  have t2 := toInt_sub cc.hi ss.lo (by unfold T; omega) (by unfold T; omega)
  unfold Bnd33
  simp only
  rw [t1, t2]
  omega

lemma cosQ_bnd (K : Int64) : Bnd33 (cosQ K) := by
  unfold cosQ
  by_cases g1 : (decide (0 ≤ K) && decide (K ≤ Q4)) = true
  · rw [g1]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    simp only [decide_le, Q4_toInt, Bool.and_eq_true, decide_eq_true_eq] at g1
    have h0 : 0 ≤ K.toInt := by have := g1.1; rwa [show (0 : Int64).toInt = 0 from rfl] at this
    have h1 := g1.2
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

lemma negC_bnd {v : Iv64} (h : Bnd33 v) : Bnd33 (negC v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (S + 8).toInt = 1073741832 := rfl
  have e2 : (-S - 8).toInt = -1073741832 := rfl
  have m1 : (min v.hi (S + 8)).toInt = min v.hi.toInt 1073741832 := by rw [toInt_min, e1]
  have m2 : (max v.lo (-S - 8)).toInt = max v.lo.toInt (-1073741832) := by rw [toInt_max, e2]
  unfold negC Bnd33
  simp only
  rw [toInt_neg _ (by rw [m1]; unfold T; omega), toInt_neg _ (by rw [m2]; unfold T; omega), m1, m2]
  omega

lemma cosF_bnd (K : Int64) : Bnd33 (cosF K) := by
  unfold cosF
  by_cases g : inB K (4 * FG) = true
  · rw [g]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    generalize redG K = r
    by_cases c1 : r ≤ Q4
    · rw [if_pos c1]; exact cosQ_bnd _
    rw [if_neg c1]
    by_cases c2 : r ≤ 2 * Q4
    · rw [if_pos c2]; exact negC_bnd (cosQ_bnd _)
    rw [if_neg c2]
    by_cases c3 : r ≤ 3 * Q4
    · rw [if_pos c3]; exact negC_bnd (cosQ_bnd _)
    rw [if_neg c3]; exact cosQ_bnd _
  · simp only [Bool.not_eq_true] at g
    rw [g]
    simp only [Bool.not_false, if_true]
    exact wideCos_bnd

lemma sinF_bnd (K : Int64) : Bnd33 (sinF K) := by
  unfold sinF
  exact cosF_bnd _

/-! ### Rounded products -/

lemma prod_range {a b : ℤ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2 ^ 27) (hb1 : -2 ^ 33 ≤ b) (hb2 : b ≤ 2 ^ 33) :
    -2 ^ 60 ≤ a * b ∧ a * b ≤ 2 ^ 60 := by
  constructor
  · nlinarith [mul_nonneg ha0 (show 0 ≤ b + 2 ^ 33 by linarith)]
  · nlinarith [mul_nonneg ha0 (show 0 ≤ 2 ^ 33 - b by linarith)]

lemma div30_range {x : ℤ} (h1 : -2 ^ 60 ≤ x) (h2 : x ≤ 2 ^ 60) : -2 ^ 31 ≤ x / 2 ^ 30 ∧ x / 2 ^ 30 ≤ 2 ^ 31 := by
  constructor
  · have := Int.ediv_le_ediv (show (0 : ℤ) < 2 ^ 30 by norm_num) h1
    have e : (-2 ^ 60 : ℤ) / 2 ^ 30 = -2 ^ 30 := by norm_num
    rw [e] at this; linarith
  · have := Int.ediv_le_ediv (show (0 : ℤ) < 2 ^ 30 by norm_num) h2
    have e : (2 ^ 60 : ℤ) / 2 ^ 30 = 2 ^ 30 := by norm_num
    rw [e] at this; linarith

/-- `mulFl a b = ⌊a b / 2³⁰⌋`. -/
lemma mulFl_spec {a b : Int64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt ≤ 2 ^ 27)
    (hb1 : -2 ^ 33 ≤ b.toInt) (hb2 : b.toInt ≤ 2 ^ 33) :
    ((mulFl a b).toInt : ℝ) ≤ (a.toInt : ℝ) * b.toInt / 2 ^ 30 ∧
      -2 ^ 31 ≤ (mulFl a b).toInt ∧ (mulFl a b).toInt ≤ 2 ^ 31 := by
  have hv : (mulFl a b).toInt = a.toInt * b.toInt / 2 ^ 30 := by
    unfold mulFl
    split_ifs with hb
    · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at hb
      exact mulShr_lit a b 30 (by norm_num) (by norm_num) (by omega) (by omega) hb (by omega)
    · rw [le_iff, show (0 : Int64).toInt = 0 from rfl, not_le] at hb
      have eb : (-b).toInt = -b.toInt := toInt_neg b (by unfold T; omega)
      have h := mulShrC_lit a (-b) 30 (by norm_num) (by norm_num) (by omega) (by omega)
        (by rw [eb]; omega) (by rw [eb]; omega)
      rw [eb] at h
      have hr := div30_range (prod_range ha0 ha1 hb1 hb2).1 (prod_range ha0 ha1 hb1 hb2).2
      rw [toInt_neg _ (by rw [h, neg_mul_neg]; unfold T; omega), h, neg_mul_neg, neg_neg]
  rw [hv]
  refine ⟨?_, div30_range (prod_range ha0 ha1 hb1 hb2).1 (prod_range ha0 ha1 hb1 hb2).2⟩
  have := floor_le_real (a.toInt * b.toInt) 30
  push_cast at this ⊢
  exact this

/-- `mulCe a b = ⌈a b / 2³⁰⌉`. -/
lemma mulCe_spec {a b : Int64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt ≤ 2 ^ 27)
    (hb1 : -2 ^ 33 ≤ b.toInt) (hb2 : b.toInt ≤ 2 ^ 33) :
    (a.toInt : ℝ) * b.toInt / 2 ^ 30 ≤ (mulCe a b).toInt ∧
      -2 ^ 31 ≤ (mulCe a b).toInt ∧ (mulCe a b).toInt ≤ 2 ^ 31 := by
  have hr := prod_range ha0 ha1 hb1 hb2
  have hr' : -2 ^ 60 ≤ -(a.toInt * b.toInt) ∧ -(a.toInt * b.toInt) ≤ 2 ^ 60 := ⟨by linarith, by linarith⟩
  have hv : (mulCe a b).toInt = -((-(a.toInt * b.toInt)) / 2 ^ 30) := by
    unfold mulCe
    split_ifs with hb
    · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at hb
      rw [mulShrC_lit a b 30 (by norm_num) (by norm_num) (by omega) (by omega) hb (by omega), neg_mul]
    · rw [le_iff, show (0 : Int64).toInt = 0 from rfl, not_le] at hb
      have eb : (-b).toInt = -b.toInt := toInt_neg b (by unfold T; omega)
      have h := mulShr_lit a (-b) 30 (by norm_num) (by norm_num) (by omega) (by omega)
        (by rw [eb]; omega) (by rw [eb]; omega)
      rw [eb, mul_neg] at h
      have hd := div30_range hr'.1 hr'.2
      rw [toInt_neg _ (by rw [h]; unfold T; omega), h]
  rw [hv]
  have hd := div30_range hr'.1 hr'.2
  refine ⟨?_, by omega, by omega⟩
  have := real_le_ceil (a.toInt * b.toInt) 30
  push_cast at this ⊢
  exact this

/-! ### The bounding box of a polar cell -/

lemma ang_le_pi_div_six {K : ℤ} (h : K ≤ 125829120) : ang K ≤ π / 6 := by
  unfold ang
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : (K : ℝ) ≤ 125829120 := by exact_mod_cast h
  nlinarith

lemma box_lo {p c : ℤ} {R co cψ : ℝ} (hp : 0 ≤ (p : ℝ)) (hc : (c : ℝ) ≤ 2 ^ 30 * co) (hco : co ≤ cψ)
    (hcψ : 0 ≤ cψ) (hR : (p : ℝ) ≤ 2 ^ 27 * R) : (p : ℝ) * c / 2 ^ 30 ≤ 2 ^ 27 * (R * cψ) := by
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_left hco hp,
    mul_le_mul_of_nonneg_right hR hcψ]

lemma box_hi {p c : ℤ} {R co cψ : ℝ} (hp : 0 ≤ (p : ℝ)) (hc : 2 ^ 30 * co ≤ (c : ℝ)) (hco : cψ ≤ co)
    (hcψ : 0 ≤ cψ) (hR : 2 ^ 27 * R ≤ (p : ℝ)) : 2 ^ 27 * (R * cψ) ≤ (p : ℝ) * c / 2 ^ 30 := by
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_left hco hp,
    mul_le_mul_of_nonneg_right hR hcψ]

lemma box_lo_neg {p c : ℤ} {R s sψ : ℝ} (hc0 : (c : ℝ) < 0) (hR0 : 0 ≤ R) (hc : (c : ℝ) ≤ 2 ^ 30 * s)
    (hs : s ≤ sψ) (hR : 2 ^ 27 * R ≤ (p : ℝ)) : (p : ℝ) * c / 2 ^ 30 ≤ 2 ^ 27 * (R * sψ) := by
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_le_mul_of_nonpos_right hR hc0.le, mul_le_mul_of_nonneg_left hc hR0,
    mul_le_mul_of_nonneg_left hs hR0]

/-- The bounding box of the polar cell (in the scale `2²⁷`). -/
theorem polar_box {p1 p2 K1 K2 : Int64} (hp1 : 0 ≤ p1.toInt) (hp2 : p2.toInt ≤ 2 ^ 27)
    (hK1 : 0 ≤ K1.toInt) (hK12 : K1.toInt ≤ K2.toInt) (hK2 : K2.toInt ≤ 125829120)
    {R ψ : ℝ} (hR0 : 0 ≤ R) (hR1 : (p1.toInt : ℝ) ≤ 2 ^ 27 * R) (hR2 : 2 ^ 27 * R ≤ p2.toInt)
    (hψ1 : ang K1.toInt ≤ ψ) (hψ2 : ψ ≤ ang K2.toInt) :
    (-2 ^ 31 ≤ (mulFl p1 (cosF K2).lo).toInt ∧ (mulCe p2 (cosF K1).hi).toInt ≤ 2 ^ 31 ∧
      -2 ^ 31 ≤ (if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo).toInt ∧
      (mulCe p2 (sinF K2).hi).toInt ≤ 2 ^ 31) ∧
    ((mulFl p1 (cosF K2).lo).toInt : ℝ) ≤ 2 ^ 27 * (R * Real.cos ψ) ∧
    2 ^ 27 * (R * Real.cos ψ) ≤ (mulCe p2 (cosF K1).hi).toInt ∧
    ((if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo).toInt : ℝ) ≤
      2 ^ 27 * (R * Real.sin ψ) ∧
    2 ^ 27 * (R * Real.sin ψ) ≤ (mulCe p2 (sinF K2).hi).toInt := by
  have hpi := Real.pi_pos
  have a1 : 0 ≤ ang K1.toInt := ang_nonneg' hK1
  have a2 : ang K2.toInt ≤ π / 6 := ang_le_pi_div_six hK2
  have hψ0 : 0 ≤ ψ := a1.trans hψ1
  have hψπ : ψ ≤ π / 6 := hψ2.trans a2
  have hc0 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have cK2 : Real.cos (ang K2.toInt) ≤ Real.cos ψ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hψ0 (by linarith) hψ2
  have cK1 : Real.cos ψ ≤ Real.cos (ang K1.toInt) :=
    Real.cos_le_cos_of_nonneg_of_le_pi a1 (by linarith) hψ1
  have sK1 : Real.sin (ang K1.toInt) ≤ Real.sin ψ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hψ1
  have sK2 : Real.sin ψ ≤ Real.sin (ang K2.toInt) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hψ2
  have hpR : (p1.toInt : ℝ) ≤ p2.toInt := hR1.trans hR2
  have hp12 : p1.toInt ≤ p2.toInt := by exact_mod_cast hpR
  have hp1' : (0 : ℝ) ≤ p1.toInt := by exact_mod_cast hp1
  have hp2' : (0 : ℝ) ≤ p2.toInt := hp1'.trans hpR
  have hp2z : 0 ≤ p2.toInt := by exact_mod_cast hp2'
  have hc1 := cosF_has K1 (by omega) (by omega)
  have hc2 := cosF_has K2 (by omega) (by omega)
  have hs1 := sinF_has K1 (by omega) (by omega)
  have hs2 := sinF_has K2 (by omega) (by omega)
  obtain ⟨bc1a, bc1b, bc1c, bc1d⟩ := cosF_bnd K1
  obtain ⟨bc2a, bc2b, bc2c, bc2d⟩ := cosF_bnd K2
  obtain ⟨bs1a, bs1b, bs1c, bs1d⟩ := sinF_bnd K1
  obtain ⟨bs2a, bs2b, bs2c, bs2d⟩ := sinF_bnd K2
  obtain ⟨fx0, x0a, x0b⟩ := mulFl_spec hp1 (by omega) bc2a bc2b
  obtain ⟨fx1, x1a, x1b⟩ := mulCe_spec hp2z hp2 bc1c bc1d
  obtain ⟨fy1, y1a, y1b⟩ := mulCe_spec hp2z hp2 bs2c bs2d
  obtain ⟨fya, yaa, yab⟩ := mulFl_spec hp1 (by omega) bs1a bs1b
  obtain ⟨fyb, yba, ybb⟩ := mulFl_spec hp2z hp2 bs1a bs1b
  have hy0 : ((if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo).toInt : ℝ) ≤
      2 ^ 27 * (R * Real.sin ψ) ∧
      -2 ^ 31 ≤ (if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo).toInt := by
    by_cases hl : (0 : Int64) ≤ (sinF K1).lo
    · rw [if_pos hl]
      rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at hl
      have hl' : (0 : ℝ) ≤ (sinF K1).lo.toInt := by exact_mod_cast hl
      refine ⟨fya.trans ?_, yaa⟩
      exact box_lo hp1' hs1.1 sK1 hs0 hR1
    · rw [if_neg hl]
      rw [le_iff, show (0 : Int64).toInt = 0 from rfl, not_le] at hl
      have hl' : ((sinF K1).lo.toInt : ℝ) < 0 := by exact_mod_cast hl
      refine ⟨fyb.trans ?_, yba⟩
      exact box_lo_neg hl' hR0 hs1.1 sK1 hR2
  refine ⟨⟨x0a, x1b, hy0.2, y1b⟩, fx0.trans ?_, le_trans ?_ fx1, hy0.1, le_trans ?_ fy1⟩
  · exact box_lo hp1' hc2.1 cK2 hc0 hR1
  · exact box_hi hp2' hc1.2 cK1 hc0 hR2
  · exact box_hi hp2' hs2.2 sK2 hs0 hR2

/-! ### The polar cell bound -/

lemma add_latticePt_zero (x : ℂ) : x + latticePt 0 0 = x := by
  apply Complex.ext <;> simp

/-- **The polar cell bound**: `K(v) ≤ π · kpolarRaw / (754974720 · 2³¹)` for
`v = R e^{iψ}`, `p1 ≤ 2²⁷ R ≤ p2`, `ang K1 ≤ ψ ≤ ang K2`. -/
theorem kpolarRaw_spec {p1 p2 K1 K2 : Int64} (hp1 : 0 ≤ p1.toInt) (hp2 : p2.toInt ≤ 2 ^ 27)
    (hK1 : 0 ≤ K1.toInt) (hK12 : K1.toInt ≤ K2.toInt) (hK2 : K2.toInt ≤ 125829120)
    {R ψ : ℝ} (hR0 : 0 ≤ R) (hR1 : (p1.toInt : ℝ) ≤ 2 ^ 27 * R) (hR2 : 2 ^ 27 * R ≤ p2.toInt)
    (hψ1 : ang K1.toInt ≤ ψ) (hψ2 : ψ ≤ ang K2.toInt) :
    0 ≤ (kpolarRaw p1 p2 K1 K2).toInt ∧
    Kfun ⟨R * Real.cos ψ, R * Real.sin ψ⟩ ≤ π * (kpolarRaw p1 p2 K1 K2).toInt / (754974720 * 2 ^ 31) := by
  obtain ⟨⟨r1, r2, r3, r4⟩, hx0, hx1, hy0, hy1⟩ := polar_box hp1 hp2 hK1 hK12 hK2 hR0 hR1 hR2 hψ1 hψ2
  have e : kpolarRaw p1 p2 K1 K2 = sumSeg (pushOpt (lamBoxG (mulFl p1 (cosF K2).lo) (mulCe p2 (cosF K1).hi)
      (if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo) (mulCe p2 (sinF K2).hi) true)
      (mkLamCore (p1 * p1) p1 p2 (if 0 < p1 then some (K1, K2) else none))) 0 0 := rfl
  rw [e]
  set x : ℂ := ⟨R * Real.cos ψ, R * Real.sin ψ⟩ with hx
  have hxr : x.re = R * Real.cos ψ := rfl
  have hxi : x.im = R * Real.sin ψ := rfl
  have hnx : ‖x‖ = R := norm_polar hR0
  have hpR : (p1.toInt : ℝ) ≤ p2.toInt := hR1.trans hR2
  have hp12 : p1.toInt ≤ p2.toInt := by exact_mod_cast hpR
  have hp1' : (0 : ℝ) ≤ p1.toInt := by exact_mod_cast hp1
  have hp2r : (p2.toInt : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hp2
  have hR1' : R ≤ 1 := by linarith
  -- the box terms
  generalize mulFl p1 (cosF K2).lo = x0 at r1 hx0
  generalize mulCe p2 (cosF K1).hi = x1 at r2 hx1
  generalize (if 0 ≤ (sinF K1).lo then mulFl p1 (sinF K1).lo else mulFl p2 (sinF K1).lo) = y0 at r3 hy0
  generalize mulCe p2 (sinF K2).hi = y1 at r4 hy1
  rw [← hxr] at hx0 hx1
  rw [← hxi] at hy0 hy1
  have hB := lamBoxG_spec true (by omega) (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1
  -- the term `λ = 0`
  have hpp : (p1 * p1).toInt = p1.toInt * p1.toInt := by
    have : p1.toInt ≤ 2 ^ 27 := hp12.trans hp2
    exact toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)
  have hM := mkLamCore_spec (dlo2 := p1 * p1) (dlo := p1) (dhi := p2)
    (ar := if 0 < p1 then some (K1, K2) else none) (x := x) (q := (0, 0))
    (by
      simp only [add_latticePt_zero]
      rw [hpp, Complex.normSq_apply, hxr, hxi]
      push_cast
      have e2 : R * Real.cos ψ * (R * Real.cos ψ) + R * Real.sin ψ * (R * Real.sin ψ) = R ^ 2 := by
        have := Real.cos_sq_add_sin_sq ψ
        linear_combination R ^ 2 * this
      rw [e2]
      nlinarith)
    hp1 (by simp only [add_latticePt_zero]; rw [hnx]; exact hR1)
    (by simp only [add_latticePt_zero]; rw [hnx]; exact hR2)
    (by
      intro pl ph h
      split_ifs at h with hp
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [lt_iff, show (0 : Int64).toInt = 0 from rfl] at hp
        have hp' : (0 : ℝ) < p1.toInt := by exact_mod_cast hp
        refine ⟨hK12, by omega, R, by linarith, ψ, hψ1, hψ2, ?_⟩
        simp only [add_latticePt_zero])
  refine sumSeg_bound (fun l hl => ?_) (fun q => ?_)
  · rcases mem_pushOpt.mp hl with h | h
    · exact hB.1 l h
    · exact ⟨(0, 0), hM.2 l h⟩
  · by_cases hq0 : q = (0, 0)
    · subst hq0
      cases hml : mkLamCore (p1 * p1) p1 p2 (if 0 < p1 then some (K1, K2) else none) with
      | none => exact Or.inl (hM.1 hml)
      | some l => exact Or.inr ⟨l, mem_pushOpt.mpr (Or.inr rfl), hM.2 l hml⟩
    by_cases hw : -3 ≤ q.1 ∧ q.1 ≤ 3 ∧ -2 ≤ q.2 ∧ q.2 ≤ 2
    · have hs : ¬(true = true ∧ q.1 = 0 ∧ q.2 = 0) := by
        rintro ⟨-, h1, h2⟩
        exact hq0 (Prod.ext h1 h2)
      rcases hB.2 q.1 q.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hs with h | ⟨l, hl, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, mem_pushOpt.mpr (Or.inl hl), hv⟩
    · left
      have hc := Real.cos_le_one ψ
      have hc' := Real.neg_one_le_cos ψ
      have hs := Real.sin_le_one ψ
      have hs' := Real.neg_one_le_sin ψ
      exact far_irrel (by rw [hxr]; nlinarith) (by rw [hxr]; nlinarith) (by rw [hxi]; nlinarith)
        (by rw [hxi]; nlinarith) hw

end FourteenCover.KC
