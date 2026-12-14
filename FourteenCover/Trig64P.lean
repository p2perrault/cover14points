/-
# Correctness of the `Int64` trigonometric functions (`FCComp.Trig64`)

* `cosQ_has`: for `0 ≤ K ≤ Q4`, `cosQ K` encloses `2³⁰ cos(πK/754974720)` (`2πK/G`).
-/
import FourteenCover.I64
import FourteenCover.TrigTab
import FCComp.Trig64

noncomputable section

open scoped Real

namespace FourteenCover.T64

open FourteenCover.C FourteenCover.C64 FourteenCover.I64 FourteenCover.TT

/-- `v` encloses `σ x`. -/
def Has64 (v : Iv64) (σ x : ℝ) : Prop := (v.lo.toInt : ℝ) ≤ σ * x ∧ σ * x ≤ (v.hi.toInt : ℝ)

/-- The angle of a grid value `K` (radians). -/
def ang (K : ℤ) : ℝ := π * K / 754974720

lemma lit (n : ℕ) (h : (n : ℤ) < T) : (OfNat.ofNat n : Int64).toInt = n := toInt_lit n h

@[simp] lemma S_toInt : S.toInt = 1073741824 := lit _ (by norm_num)
@[simp] lemma FG_toInt : FG.toInt = 1509949440 := lit _ (by norm_num)
@[simp] lemma Q4_toInt : Q4.toInt = 377487360 := lit _ (by norm_num)
@[simp] lemma B31_toInt : B31.toInt = 2147483648 := lit _ (by norm_num)

lemma neg_lt_T {x : ℤ} (h : -T < x) (h' : x < T) : (-x : ℤ) < T ∧ -T < -x := ⟨by omega, by omega⟩

/-- `ceilShr x 30` is the ceiling of `x/2³⁰`. -/
lemma ceilShr30 (x : Int64) (h : -T < x.toInt) :
    (ceilShr x 30).toInt = -((-x.toInt) / 2 ^ 30) := by
  unfold ceilShr
  have hx := toInt_lt x
  have h1 : (-x).toInt = -x.toInt := toInt_neg x h
  have h2 := toInt_shiftRight (-x) 30 (by norm_num)
  rw [h1] at h2
  have h3 : -T < ((-x) >>> 30).toInt := by
    rw [h2]
    unfold T at *
    omega
  rw [toInt_neg _ h3, h2]

lemma floor_le_real (x : ℤ) (k : ℕ) : ((x / 2 ^ k : ℤ) : ℝ) ≤ (x : ℝ) / 2 ^ k := by
  have := ediv_le x (2 ^ k) (by positivity)
  push_cast at this
  exact this

lemma real_le_ceil (x : ℤ) (k : ℕ) : (x : ℝ) / 2 ^ k ≤ ((-((-x) / 2 ^ k) : ℤ) : ℝ) := by
  have := le_cdiv x (2 ^ k) (by positivity)
  unfold cdiv at this
  push_cast at this ⊢
  exact this

lemma abs_lt_of {x : ℤ} {B : ℤ} (h1 : -B < x) (h2 : x < B) : |x| < B := abs_lt.mpr ⟨h1, h2⟩

lemma mul_lt62 {a b : ℤ} (ha : |a| < 2 ^ 31) (hb : |b| < 2 ^ 31) : -T < a * b ∧ a * b < T := by
  have h : |a * b| < 2 ^ 62 := by
    rw [abs_mul]
    calc |a| * |b| < 2 ^ 31 * 2 ^ 31 := by
          apply mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 62 := by norm_num
  rw [abs_lt] at h
  unfold T
  constructor <;> linarith [h.1, h.2]

lemma toInt_mul31 (a b : Int64) (ha : |a.toInt| < 2 ^ 31) (hb : |b.toInt| < 2 ^ 31) :
    (a * b).toInt = a.toInt * b.toInt :=
  toInt_mul a b (mul_lt62 ha hb).1.le (mul_lt62 ha hb).2

/-- The interval product at scale `2³⁰`. -/
lemma ivMul30_has {a b : Iv64} {σ τ x y : ℝ} (ha : Has64 a σ x) (hb : Has64 b τ y)
    (h1 : |a.lo.toInt| < 2 ^ 31) (h2 : |a.hi.toInt| < 2 ^ 31)
    (h3 : |b.lo.toInt| < 2 ^ 31) (h4 : |b.hi.toInt| < 2 ^ 31) :
    Has64 (ivMul30 a b) (σ * τ / 2 ^ 30) (x * y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hm1, hm2⟩ := mul_between ha1 ha2 hb1 hb2
  have e1 := toInt_mul31 _ _ h1 h3
  have e2 := toInt_mul31 _ _ h1 h4
  have e3 := toInt_mul31 _ _ h2 h3
  have e4 := toInt_mul31 _ _ h2 h4
  have b1 := mul_lt62 h1 h3
  have b2 := mul_lt62 h1 h4
  have b3 := mul_lt62 h2 h3
  have b4 := mul_lt62 h2 h4
  have e : σ * τ / 2 ^ 30 * (x * y) = (σ * x) * (τ * y) / 2 ^ 30 := by ring
  unfold ivMul30
  simp only
  constructor
  · rw [toInt_shiftRight _ 30 (by norm_num), toInt_min, toInt_min, toInt_min, e1, e2, e3, e4]
    refine le_trans (floor_le_real _ 30) ?_
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    exact hm1
  · have hmax : -T < (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))).toInt := by
      rw [toInt_max, toInt_max, toInt_max, e1, e2, e3, e4]
      have := le_max_left (a.lo.toInt * b.lo.toInt) (a.lo.toInt * b.hi.toInt)
      have := le_max_left (max (a.lo.toInt * b.lo.toInt) (a.lo.toInt * b.hi.toInt))
        (max (a.hi.toInt * b.lo.toInt) (a.hi.toInt * b.hi.toInt))
      linarith [b1.1]
    rw [ceilShr30 _ hmax, toInt_max, toInt_max, toInt_max, e1, e2, e3, e4]
    refine le_trans ?_ (real_le_ceil _ 30)
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    exact hm2

lemma mul_abs62 {a b : ℤ} (ha : |a| < 2 ^ 31) (hb : |b| < 2 ^ 31) :
    -4611686018427387904 < a * b ∧ a * b < 4611686018427387904 := by
  have h : |a * b| < 2 ^ 62 := by
    rw [abs_mul]
    calc |a| * |b| < 2 ^ 31 * 2 ^ 31 := by
          apply mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 62 := by norm_num
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

lemma min4_range {a b c d : ℤ} (ha : -4611686018427387904 < a ∧ a < 4611686018427387904)
    (hb : -4611686018427387904 < b ∧ b < 4611686018427387904)
    (hc : -4611686018427387904 < c ∧ c < 4611686018427387904)
    (hd : -4611686018427387904 < d ∧ d < 4611686018427387904) :
    -4611686018427387904 < min (min a b) (min c d) ∧ min (min a b) (min c d) < 4611686018427387904 ∧
    -4611686018427387904 < max (max a b) (max c d) ∧ max (max a b) (max c d) < 4611686018427387904 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lt_min_iff]; omega
  · exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) ha.2
  · exact lt_of_lt_of_le ha.1 (le_trans (le_max_left _ _) (le_max_left _ _))
  · simp only [max_lt_iff]; omega

/-- Size of the interval product. -/
lemma ivMul30_bounds {a b : Iv64}
    (h1 : |a.lo.toInt| < 2 ^ 31) (h2 : |a.hi.toInt| < 2 ^ 31)
    (h3 : |b.lo.toInt| < 2 ^ 31) (h4 : |b.hi.toInt| < 2 ^ 31) :
    (-2 ^ 32 ≤ (ivMul30 a b).lo.toInt ∧ (ivMul30 a b).lo.toInt ≤ 2 ^ 32) ∧
    (-2 ^ 32 ≤ (ivMul30 a b).hi.toInt ∧ (ivMul30 a b).hi.toInt ≤ 2 ^ 32) := by
  have e1 := toInt_mul31 _ _ h1 h3
  have e2 := toInt_mul31 _ _ h1 h4
  have e3 := toInt_mul31 _ _ h2 h3
  have e4 := toInt_mul31 _ _ h2 h4
  obtain ⟨m1, m2, m3, m4⟩ := min4_range (mul_abs62 h1 h3) (mul_abs62 h1 h4) (mul_abs62 h2 h3)
    (mul_abs62 h2 h4)
  have hmax : -T < (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))).toInt := by
    rw [toInt_max, toInt_max, toInt_max, e1, e2, e3, e4]
    unfold T; omega
  unfold ivMul30
  simp only
  rw [toInt_shiftRight _ 30 (by norm_num), toInt_min, toInt_min, toInt_min, e1, e2, e3, e4,
    ceilShr30 _ hmax, toInt_max, toInt_max, toInt_max, e1, e2, e3, e4]
  generalize min (min (a.lo.toInt * b.lo.toInt) (a.lo.toInt * b.hi.toInt))
    (min (a.hi.toInt * b.lo.toInt) (a.hi.toInt * b.hi.toInt)) = mn at m1 m2 ⊢
  generalize max (max (a.lo.toInt * b.lo.toInt) (a.lo.toInt * b.hi.toInt))
    (max (a.hi.toInt * b.lo.toInt) (a.hi.toInt * b.hi.toInt)) = mx at m3 m4 ⊢
  norm_num
  omega

lemma wideCos_has (θ : ℝ) : Has64 wideCos (2 ^ 30) (Real.cos θ) := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  have e1 : wideCos.lo.toInt = -1073741832 := by rfl
  have e2 : wideCos.hi.toInt = 1073741832 := by rfl
  unfold Has64
  rw [e1, e2]
  push_cast
  constructor <;> nlinarith

/-- Bounds of the small angle `e = πj/754974720` (`0 ≤ j < 256`). -/
lemma small_angle (j : ℤ) (hj0 : 0 ≤ j) (hj : j < 256) :
    let e := π * j / 754974720
    ((1073741824 - 1 : ℤ) : ℝ) ≤ 2 ^ 30 * Real.cos e ∧ 2 ^ 30 * Real.cos e ≤ ((1073741824 : ℤ) : ℝ) ∧
    ((max (j * 4685082 / 2 ^ 20 - 1) 0 : ℤ) : ℝ) ≤ 2 ^ 30 * Real.sin e ∧
    2 ^ 30 * Real.sin e ≤ ((j * 4685083 / 2 ^ 20 + 2 : ℤ) : ℝ) := by
  intro e
  have hpi1 := Real.pi_gt_3141592
  have hpi2 := Real.pi_lt_3141593
  have hjr0 : (0 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjr : (j : ℝ) ≤ 255 := by exact_mod_cast (by omega : j ≤ 255)
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 / 900000 := by
    show π * j / 754974720 ≤ 1 / 900000
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := e)
  have hc2 := Real.cos_le_one e
  have hs1 := sin_ge_cubic he0
  have hs2 := Real.sin_le he0
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi he0 (by linarith [Real.pi_gt_three])
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hlo : (j : ℝ) * 4685082 / 2 ^ 20 ≤ 2 ^ 30 * e := by
    show (j : ℝ) * 4685082 / 2 ^ 20 ≤ 2 ^ 30 * (π * j / 754974720)
    have := mul_le_mul_of_nonneg_right hp1.le hjr0
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hhi : 2 ^ 30 * e ≤ (j : ℝ) * 4685083 / 2 ^ 20 := by
    show 2 ^ 30 * (π * j / 754974720) ≤ (j : ℝ) * 4685083 / 2 ^ 20
    have := mul_le_mul_of_nonneg_right hp2.le hjr0
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have he3 : 2 ^ 30 * (e ^ 3 / 6) ≤ 1 := by
    have : e ^ 3 ≤ (1 / 900000) ^ 3 := pow_le_pow_left he0 he1 3
    nlinarith
  have fl1 := floor_le_real (j * 4685082) 20
  have fl2 : ((j * 4685083 : ℤ) : ℝ) / 2 ^ 20 ≤ ((j * 4685083 / 2 ^ 20 : ℤ) : ℝ) + 1 := by
    have h := Int.lt_ediv_add_one_mul_self (j * 4685083) (by norm_num : (0 : ℤ) < 2 ^ 20)
    have h' : ((j * 4685083 : ℤ) : ℝ) < ((j * 4685083 / 2 ^ 20 + 1 : ℤ) : ℝ) * 2 ^ 20 := by
      exact_mod_cast h
    rw [div_le_iff₀ (by norm_num)]
    push_cast at h' ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    have : e ^ 2 ≤ (1 / 900000) ^ 2 := pow_le_pow_left he0 he1 2
    nlinarith
  · push_cast; linarith
  · rw [Int.cast_max]
    apply max_le
    · push_cast at fl1 ⊢
      nlinarith
    · push_cast; linarith
  · push_cast at fl2 ⊢
    nlinarith

lemma Has64_of_int {v : Iv64} {σ x : ℝ} {lo hi : ℤ} (h1 : v.lo.toInt = lo) (h2 : v.hi.toInt = hi)
    (h : (lo : ℝ) ≤ σ * x ∧ σ * x ≤ hi) : Has64 v σ x := by
  unfold Has64; rw [h1, h2]; exact h

lemma toI_toInt (x : ℤ) (h1 : -2147483648 < x) (h2 : x < 2147483648) : (toI x).toInt = x :=
  toInt_ofInt x (by unfold T; omega) (by unfold T; omega)

lemma small_spec {x : ℤ} (h : small x = true) : -2147483648 < x ∧ x < 2147483648 := by
  unfold small at h
  simpa using h

/-- The small-angle bounds in `Int64`. -/
lemma el_eh (j : Int64) (hj0 : 0 ≤ j.toInt) (hj1 : j.toInt < 256) :
    (max ((j * 4685082) >>> 20 - 1) 0).toInt = max (j.toInt * 4685082 / 2 ^ 20 - 1) 0 ∧
    ((j * 4685083) >>> 20 + 2).toInt = j.toInt * 4685083 / 2 ^ 20 + 2 ∧
    0 ≤ j.toInt * 4685082 / 2 ^ 20 ∧ j.toInt * 4685082 / 2 ^ 20 ≤ 1200 ∧
    0 ≤ j.toInt * 4685083 / 2 ^ 20 ∧ j.toInt * 4685083 / 2 ^ 20 ≤ 1200 := by
  have c1 : (4685082 : Int64).toInt = 4685082 := rfl
  have c2 : (4685083 : Int64).toInt = 4685083 := rfl
  have c3 : (1 : Int64).toInt = 1 := rfl
  have c4 : (2 : Int64).toInt = 2 := rfl
  have hm1 : (j * 4685082).toInt = j.toInt * 4685082 := by
    rw [toInt_mul _ _ (by rw [c1]; unfold T; omega) (by rw [c1]; unfold T; omega), c1]
  have hm2 : (j * 4685083).toInt = j.toInt * 4685083 := by
    rw [toInt_mul _ _ (by rw [c2]; unfold T; omega) (by rw [c2]; unfold T; omega), c2]
  have hs1 : ((j * 4685082) >>> 20).toInt = j.toInt * 4685082 / 2 ^ 20 := by
    rw [toInt_shiftRight _ 20 (by norm_num), hm1]
  have hs2 : ((j * 4685083) >>> 20).toInt = j.toInt * 4685083 / 2 ^ 20 := by
    rw [toInt_shiftRight _ 20 (by norm_num), hm2]
  have q1 : 0 ≤ j.toInt * 4685082 / 2 ^ 20 ∧ j.toInt * 4685082 / 2 ^ 20 ≤ 1200 := by
    constructor <;> omega
  have q2 : 0 ≤ j.toInt * 4685083 / 2 ^ 20 ∧ j.toInt * 4685083 / 2 ^ 20 ≤ 1200 := by
    constructor <;> omega
  refine ⟨?_, ?_, q1.1, q1.2, q2.1, q2.2⟩
  · rw [toInt_max, toInt_sub _ _ (by rw [hs1, c3]; unfold T; omega) (by rw [hs1, c3]; unfold T; omega),
      hs1, c3]
    rfl
  · rw [toInt_add _ _ (by rw [hs2, c4]; unfold T; omega) (by rw [hs2, c4]; unfold T; omega), hs2, c4]

lemma abs31 {x : ℤ} (h1 : -2147483648 < x) (h2 : x < 2147483648) : |x| < 2 ^ 31 :=
  abs_lt.mpr ⟨by norm_num; omega, by norm_num; omega⟩

/-- The core of `cosQ`: the angle addition `cos(φ + e) = cos φ cos e − sin φ sin e`. -/
lemma cosQcore_has (j : Int64) (hj0 : 0 ≤ j.toInt) (hj1 : j.toInt < 256) (c sv : Iv) (φ : ℝ)
    (hc : TT.Has c (2 ^ 30) (Real.cos φ)) (hs : TT.Has sv (2 ^ 30) (Real.sin φ))
    (b1 : -2147483648 < c.lo ∧ c.lo < 2147483648) (b2 : -2147483648 < c.hi ∧ c.hi < 2147483648)
    (b3 : -2147483648 < sv.lo ∧ sv.lo < 2147483648) (b4 : -2147483648 < sv.hi ∧ sv.hi < 2147483648) :
    Has64 (cosQcore j c sv) (2 ^ 30) (Real.cos (φ + π * (j.toInt : ℝ) / 754974720)) := by
  obtain ⟨ce1, ce2, se1, se2⟩ := small_angle j.toInt hj0 hj1
  obtain ⟨hmx, heh, q1, q2, q3, q4⟩ := el_eh j hj0 hj1
  have hcI : Has64 ⟨toI c.lo, toI c.hi⟩ (2 ^ 30) (Real.cos φ) :=
    Has64_of_int (toI_toInt _ b1.1 b1.2) (toI_toInt _ b2.1 b2.2) hc
  have hsI : Has64 ⟨toI sv.lo, toI sv.hi⟩ (2 ^ 30) (Real.sin φ) :=
    Has64_of_int (toI_toInt _ b3.1 b3.2) (toI_toInt _ b4.1 b4.2) hs
  have hcE : Has64 ⟨S - 1, S⟩ (2 ^ 30) (Real.cos (π * (j.toInt : ℝ) / 754974720)) :=
    Has64_of_int (show (S - 1).toInt = 1073741824 - 1 from rfl) S_toInt ⟨ce1, ce2⟩
  have hsE : Has64 ⟨max ((j * 4685082) >>> 20 - 1) 0, (j * 4685083) >>> 20 + 2⟩ (2 ^ 30)
      (Real.sin (π * (j.toInt : ℝ) / 754974720)) :=
    Has64_of_int hmx heh ⟨se1, se2⟩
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
  have m1 := ivMul30_has hcI hcE a1 a2 a5 a6
  have m2 := ivMul30_has hsI hsE a3 a4 a7 a8
  have bb1 := ivMul30_bounds (a := ⟨toI c.lo, toI c.hi⟩) (b := ⟨S - 1, S⟩) a1 a2 a5 a6
  have bb2 := ivMul30_bounds (a := ⟨toI sv.lo, toI sv.hi⟩)
    (b := ⟨max ((j * 4685082) >>> 20 - 1) 0, (j * 4685083) >>> 20 + 2⟩) a3 a4 a7 a8
  rw [show (2 : ℝ) ^ 30 * 2 ^ 30 / 2 ^ 30 = 2 ^ 30 by norm_num] at m1 m2
  unfold cosQcore
  simp only
  generalize ivMul30 ⟨toI c.lo, toI c.hi⟩ ⟨S - 1, S⟩ = cc at m1 bb1 ⊢
  generalize ivMul30 ⟨toI sv.lo, toI sv.hi⟩ ⟨max ((j * 4685082) >>> 20 - 1) 0,
      (j * 4685083) >>> 20 + 2⟩ = ss at m2 bb2 ⊢
  obtain ⟨m11, m12⟩ := m1
  obtain ⟨m21, m22⟩ := m2
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := bb1
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩⟩ := bb2
  generalize cc.lo = x1 at m11 c1 c2 ⊢
  generalize cc.hi = x2 at m12 c3 c4 ⊢
  generalize ss.lo = y1 at m21 d1 d2 ⊢
  generalize ss.hi = y2 at m22 d3 d4 ⊢
  have t1 := toInt_sub x1 y2 (by unfold T; omega) (by unfold T; omega)
  have t2 := toInt_sub x2 y1 (by unfold T; omega) (by unfold T; omega)
  refine Has64_of_int t1 t2 ?_
  rw [Real.cos_add]
  push_cast
  constructor <;> linarith

/-- **The cosine on the first quadrant.** -/
theorem cosQ_has (K : Int64) (h0 : 0 ≤ K.toInt) (h1 : K.toInt ≤ 377487360) :
    Has64 (cosQ K) (2 ^ 30) (Real.cos (ang K.toInt)) := by
  unfold cosQ
  have g1 : (decide (0 ≤ K) && decide (K ≤ Q4)) = true := by
    simp only [decide_le, Q4_toInt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [show (0 : Int64).toInt = 0 from rfl]; exact h0, h1⟩
  rw [g1]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have hk : (K >>> 8).toInt = K.toInt / 256 := by
    rw [toInt_shiftRight K 8 (by norm_num)]; norm_num
  have hkr0 : 0 ≤ K.toInt / 256 := Int.ediv_nonneg h0 (by norm_num)
  have hkr1 : K.toInt / 256 ≤ 1474560 := by omega
  have hk256 : ((K >>> 8) * 256).toInt = K.toInt / 256 * 256 := by
    rw [toInt_mul _ _ (by rw [hk, show (256 : Int64).toInt = 256 from rfl]; unfold T; omega)
      (by rw [hk, show (256 : Int64).toInt = 256 from rfl]; unfold T; omega), hk]
    rfl
  have hj : (K - (K >>> 8) * 256).toInt = K.toInt % 256 := by
    rw [toInt_sub _ _ (by rw [hk256]; unfold T; omega) (by rw [hk256]; unfold T; omega), hk256]
    omega
  have hjr0 : 0 ≤ K.toInt % 256 := Int.emod_nonneg _ (by norm_num)
  have hjr1 : K.toInt % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
  have hnat : (K >>> 8).toNat = (K.toInt / 256).toNat := by
    show (K >>> 8).toInt.toNat = _
    rw [hk]
  have hnat' : (((K >>> 8).toNat : ℕ) : ℤ) = K.toInt / 256 := by
    rw [hnat, Int.toNat_of_nonneg hkr0]
  have hnle : (K >>> 8).toNat ≤ 1474560 := by omega
  have hc := cosTab_has _ hnle
  have hs := cosTab_has _ (Nat.sub_le 1474560 (K >>> 8).toNat)
  have hsin : Real.cos (π * ((1474560 - (K >>> 8).toNat : ℕ) : ℝ) / 2949120)
      = Real.sin (π * ((K >>> 8).toNat : ℝ) / 2949120) := by
    rw [Nat.cast_sub hnle, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  rw [hsin] at hs
  have hang : ang K.toInt = π * ((K >>> 8).toNat : ℝ) / 2949120
      + π * ((K - (K >>> 8) * 256).toInt : ℝ) / 754974720 := by
    unfold ang
    rw [hj]
    have e : ((K >>> 8).toNat : ℝ) = ((K.toInt / 256 : ℤ) : ℝ) := by exact_mod_cast hnat'
    rw [e]
    have e2 : (K.toInt : ℝ) = 256 * ((K.toInt / 256 : ℤ) : ℝ) + ((K.toInt % 256 : ℤ) : ℝ) := by
      exact_mod_cast (Int.ediv_add_emod K.toInt 256).symm
    rw [e2]; ring
  rw [hang]
  generalize cosTab[(K >>> 8).toNat]! = c at hc ⊢
  generalize cosTab[1474560 - (K >>> 8).toNat]! = sv at hs ⊢
  by_cases hg : (small c.lo && small c.hi && small sv.lo && small sv.hi) = true
  · rw [hg]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
    exact cosQcore_has _ (by rw [hj]; exact hjr0) (by rw [hj]; exact hjr1) c sv _ hc hs
      (small_spec g1) (small_spec g2) (small_spec g3) (small_spec g4)
  · simp only [Bool.not_eq_true] at hg
    rw [hg]
    simp only [Bool.not_false, if_true]
    exact wideCos_has _

@[simp] lemma fourFG : (4 * FG).toInt = 6039797760 := rfl
@[simp] lemma twoFG : (2 * FG).toInt = 3019898880 := rfl
@[simp] lemma twoQ4 : (2 * Q4).toInt = 754974720 := rfl
@[simp] lemma threeQ4 : (3 * Q4).toInt = 1132462080 := rfl

lemma ang_add_period (x : ℤ) (n : ℤ) : Real.cos (ang (x + n * 1509949440)) = Real.cos (ang x) := by
  unfold ang
  have : π * ((x + n * 1509949440 : ℤ) : ℝ) / 754974720 = π * (x : ℝ) / 754974720 + (n : ℝ) * (2 * π) := by
    push_cast; ring
  rw [this, Real.cos_add_int_mul_two_pi]

lemma redG_spec (K : Int64) (h1 : -6039797760 < K.toInt) (h2 : K.toInt < 6039797760) :
    0 ≤ (redG K).toInt ∧ (redG K).toInt < 1509949440 ∧
    ∃ n : ℤ, K.toInt = (redG K).toInt + n * 1509949440 := by
  unfold redG
  simp only
  have e0 : (K + 4 * FG).toInt = K.toInt + 6039797760 := by
    rw [toInt_add _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), fourFG]
  generalize hr0 : K + 4 * FG = r0 at e0
  have s1 : ∀ r : Int64, 0 ≤ r.toInt → r.toInt < 12079595520 →
      0 ≤ (if r < 4 * FG then r else r - 4 * FG).toInt ∧
      (if r < 4 * FG then r else r - 4 * FG).toInt < 6039797760 ∧
      ∃ n : ℤ, r.toInt = (if r < 4 * FG then r else r - 4 * FG).toInt + n * 1509949440 := by
    intro r a b
    by_cases h : r < 4 * FG
    · rw [if_pos h]; rw [lt_iff, fourFG] at h; exact ⟨a, h, 0, by ring⟩
    · rw [if_neg h]; rw [lt_iff, fourFG] at h
      rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), fourFG]
      exact ⟨by omega, by omega, 4, by ring⟩
  have s2 : ∀ r : Int64, 0 ≤ r.toInt → r.toInt < 6039797760 →
      0 ≤ (if r < 2 * FG then r else r - 2 * FG).toInt ∧
      (if r < 2 * FG then r else r - 2 * FG).toInt < 3019898880 ∧
      ∃ n : ℤ, r.toInt = (if r < 2 * FG then r else r - 2 * FG).toInt + n * 1509949440 := by
    intro r a b
    by_cases h : r < 2 * FG
    · rw [if_pos h]; rw [lt_iff, twoFG] at h; exact ⟨a, h, 0, by ring⟩
    · rw [if_neg h]; rw [lt_iff, twoFG] at h
      rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), twoFG]
      exact ⟨by omega, by omega, 2, by ring⟩
  have s3 : ∀ r : Int64, 0 ≤ r.toInt → r.toInt < 3019898880 →
      0 ≤ (if r < FG then r else r - FG).toInt ∧
      (if r < FG then r else r - FG).toInt < 1509949440 ∧
      ∃ n : ℤ, r.toInt = (if r < FG then r else r - FG).toInt + n * 1509949440 := by
    intro r a b
    by_cases h : r < FG
    · rw [if_pos h]; rw [lt_iff, FG_toInt] at h; exact ⟨a, h, 0, by ring⟩
    · rw [if_neg h]; rw [lt_iff, FG_toInt] at h
      rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), FG_toInt]
      exact ⟨by omega, by omega, 1, by ring⟩
  obtain ⟨a1, b1, n1, c1⟩ := s1 r0 (by omega) (by omega)
  generalize (if r0 < 4 * FG then r0 else r0 - 4 * FG) = r1 at a1 b1 c1
  obtain ⟨a2, b2, n2, c2⟩ := s2 r1 a1 b1
  generalize (if r1 < 2 * FG then r1 else r1 - 2 * FG) = r2 at a2 b2 c2
  obtain ⟨a3, b3, n3, c3⟩ := s3 r2 a2 b2
  generalize (if r2 < FG then r2 else r2 - FG) = r3 at a3 b3 c3
  exact ⟨a3, b3, n1 + n2 + n3 - 4, by linarith⟩

lemma negC_has {v : Iv64} {y : ℝ} (h : Has64 v (2 ^ 30) y) (c1 : -1 ≤ y) (c2 : y ≤ 1) :
    Has64 (negC v) (2 ^ 30) (-y) := by
  obtain ⟨h1, h2⟩ := h
  unfold negC Has64
  have e1 : (S + 8).toInt = 1073741832 := rfl
  have e2 : (-S - 8).toInt = -1073741832 := rfl
  have m1 : (min v.hi (S + 8)).toInt = min v.hi.toInt 1073741832 := by rw [toInt_min, e1]
  have m2 : (max v.lo (-S - 8)).toInt = max v.lo.toInt (-1073741832) := by rw [toInt_max, e2]
  have hv1 : (v.lo.toInt : ℝ) ≤ 2 ^ 30 := by nlinarith
  have hv2 : -(2 : ℝ) ^ 30 ≤ v.hi.toInt := by nlinarith
  have hl1 : -2 ^ 30 ≤ v.hi.toInt := by exact_mod_cast hv2
  have hl2 : v.lo.toInt ≤ 2 ^ 30 := by exact_mod_cast hv1
  simp only
  rw [toInt_neg _ (by rw [m1]; unfold T; omega), toInt_neg _ (by rw [m2]; unfold T; omega), m1, m2]
  constructor
  · rw [Int.cast_neg, Int.cast_min]
    have : (min (v.hi.toInt : ℝ) ((1073741832 : ℤ) : ℝ)) ≥ 2 ^ 30 * y := by
      apply le_min h2; push_cast; nlinarith
    linarith
  · rw [Int.cast_neg, Int.cast_max]
    have : (max (v.lo.toInt : ℝ) ((-1073741832 : ℤ) : ℝ)) ≤ 2 ^ 30 * y := by
      apply max_le h1; push_cast; nlinarith
    linarith

/-- **The cosine of a grid angle.** -/
theorem cosF_has (K : Int64) (h1 : -6039797760 < K.toInt) (h2 : K.toInt < 6039797760) :
    Has64 (cosF K) (2 ^ 30) (Real.cos (ang K.toInt)) := by
  unfold cosF
  have g : inB K (4 * FG) = true := by
    unfold inB
    simp only [decide_lt, Bool.and_eq_true, decide_eq_true_eq]
    rw [toInt_neg _ (by simp; unfold T; omega), fourFG]
    exact ⟨h1, h2⟩
  rw [g]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  obtain ⟨r0, r1, n, hn⟩ := redG_spec K h1 h2
  have hcos : Real.cos (ang K.toInt) = Real.cos (ang (redG K).toInt) := by
    rw [hn, ang_add_period]
  rw [hcos]
  generalize redG K = r at r0 r1 hcos ⊢
  have angπ : ∀ x : ℤ, ang (754974720 - x) = π - ang x := by
    intro x; unfold ang; push_cast; field_simp; ring
  have angπ' : ∀ x : ℤ, ang (x - 754974720) = ang x - π := by
    intro x; unfold ang; push_cast; field_simp; ring
  have ang2π : ∀ x : ℤ, ang (1509949440 - x) = 2 * π - ang x := by
    intro x; unfold ang; push_cast; field_simp; ring
  by_cases c1 : r ≤ Q4
  · rw [if_pos c1]; rw [le_iff, Q4_toInt] at c1
    exact cosQ_has r r0 c1
  rw [if_neg c1]; rw [le_iff, Q4_toInt] at c1
  by_cases c2 : r ≤ 2 * Q4
  · rw [if_pos c2]; rw [le_iff, twoQ4] at c2
    have e : (2 * Q4 - r).toInt = 754974720 - r.toInt := by
      rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), twoQ4]
    have h := cosQ_has (2 * Q4 - r) (by rw [e]; omega) (by rw [e]; omega)
    rw [e, angπ, Real.cos_pi_sub] at h
    have := negC_has h (by linarith [Real.cos_le_one (ang r.toInt)]) (by linarith [Real.neg_one_le_cos (ang r.toInt)])
    rwa [neg_neg] at this
  rw [if_neg c2]; rw [le_iff, twoQ4] at c2
  by_cases c3 : r ≤ 3 * Q4
  · rw [if_pos c3]; rw [le_iff, threeQ4] at c3
    have e : (r - 2 * Q4).toInt = r.toInt - 754974720 := by
      rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), twoQ4]
    have h := cosQ_has (r - 2 * Q4) (by rw [e]; omega) (by rw [e]; omega)
    rw [e, angπ', Real.cos_sub_pi] at h
    have := negC_has h (by linarith [Real.cos_le_one (ang r.toInt)]) (by linarith [Real.neg_one_le_cos (ang r.toInt)])
    rwa [neg_neg] at this
  rw [if_neg c3]; rw [le_iff, threeQ4] at c3
  have e : (FG - r).toInt = 1509949440 - r.toInt := by
    rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), FG_toInt]
  have h := cosQ_has (FG - r) (by rw [e]; omega) (by rw [e]; omega)
  rw [e, ang2π, Real.cos_two_pi_sub] at h
  exact h

/-- **The sine of a grid angle.** -/
theorem sinF_has (K : Int64) (h1 : -5000000000 < K.toInt) (h2 : K.toInt < 5000000000) :
    Has64 (sinF K) (2 ^ 30) (Real.sin (ang K.toInt)) := by
  unfold sinF
  have e : (Q4 - K).toInt = 377487360 - K.toInt := by
    rw [toInt_sub _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), Q4_toInt]
  have h := cosF_has (Q4 - K) (by rw [e]; omega) (by rw [e]; omega)
  rw [e] at h
  have : ang (377487360 - K.toInt) = π / 2 - ang K.toInt := by
    unfold ang; push_cast; field_simp; ring
  rwa [this, Real.cos_pi_div_two_sub] at h

lemma ang_mem (K : ℤ) (h0 : 0 ≤ K) (h1 : K ≤ 754974720) : 0 ≤ ang K ∧ ang K ≤ π := by
  unfold ang
  have hk0 : (0 : ℝ) ≤ K := by exact_mod_cast h0
  have hk1 : (K : ℝ) ≤ 754974720 := by exact_mod_cast h1
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]

lemma arccos_anti {x y : ℝ} (h : x ≤ y) : Real.arccos y ≤ Real.arccos x := by
  rw [Real.arccos, Real.arccos]
  linarith [Real.monotone_arcsin h]

/-- A grid angle `K ∈ [0, π]` with `c ≤ 2³⁰ cos(ang K)` lies below `arccos(c/2³⁰)`. -/
lemma ang_le_arccos {K c : ℤ} (h0 : 0 ≤ K) (h1 : K ≤ 754974720) (hc : (c : ℝ) ≤ 2 ^ 30 * Real.cos (ang K)) :
    ang K ≤ Real.arccos ((c : ℝ) / 2 ^ 30) := by
  obtain ⟨a0, a1⟩ := ang_mem K h0 h1
  rw [← Real.arccos_cos a0 a1]
  apply arccos_anti
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma arccos_le_ang {K c : ℤ} (h0 : 0 ≤ K) (h1 : K ≤ 754974720) (hc : 2 ^ 30 * Real.cos (ang K) ≤ (c : ℝ)) :
    Real.arccos ((c : ℝ) / 2 ^ 30) ≤ ang K := by
  obtain ⟨a0, a1⟩ := ang_mem K h0 h1
  rw [← Real.arccos_cos a0 a1]
  apply arccos_anti
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- **Lower bound of `arccos`.** -/
theorem acosLo_spec (c : Int64) :
    0 ≤ (acosLo c).toInt ∧ (acosLo c).toInt ≤ 754974720 ∧
    ang (acosLo c).toInt ≤ Real.arccos ((c.toInt : ℝ) / 2 ^ 30) := by
  have z : (0 : Int64).toInt = 0 := rfl
  have az : ang 0 = 0 := by unfold ang; simp
  unfold acosLo
  by_cases hS : S ≤ c
  · rw [if_pos hS, z, az]; exact ⟨le_rfl, by norm_num, Real.arccos_nonneg _⟩
  rw [if_neg hS]
  clear hS
  simp only
  generalize acosProp c = K0
  split
  · rename_i o ho
    have hp := List.find?_some ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨p1, p2⟩ := hp
    have p3 : (min (K0 - o) (2 * Q4)).toInt ≤ 754974720 := by
      rw [toInt_min, twoQ4]; exact min_le_right _ _
    generalize min (K0 - o) (2 * Q4) = K at p1 p2 p3 ⊢
    rw [le_iff, z] at p1
    rw [le_iff] at p2
    have hcos := (cosF_has K (by omega) (by omega)).1
    refine ⟨p1, p3, ang_le_arccos p1 p3 ?_⟩
    have : (c.toInt : ℝ) ≤ (cosF K).lo.toInt := by exact_mod_cast p2
    linarith
  · rw [z, az]; exact ⟨le_rfl, by norm_num, Real.arccos_nonneg _⟩

/-- **Upper bound of `arccos`.** -/
theorem acosHi_spec (c : Int64) :
    0 ≤ (acosHi c).toInt ∧ (acosHi c).toInt ≤ 754974720 ∧
    Real.arccos ((c.toInt : ℝ) / 2 ^ 30) ≤ ang (acosHi c).toInt := by
  have z : (0 : Int64).toInt = 0 := rfl
  have aπ : ang 754974720 = π := by unfold ang; norm_num
  unfold acosHi
  by_cases hS : c ≤ -S
  · rw [if_pos hS, twoQ4, aπ]; exact ⟨by norm_num, le_rfl, Real.arccos_le_pi _⟩
  rw [if_neg hS]
  clear hS
  simp only
  generalize acosProp c = K0
  split
  · rename_i o ho
    have hp := List.find?_some ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨p1, p2⟩ := hp
    have p0 : 0 ≤ (max (K0 + 1 + o) 0).toInt := by
      rw [toInt_max, z]; exact le_max_right _ _
    generalize max (K0 + 1 + o) 0 = K at p0 p1 p2 ⊢
    rw [le_iff, twoQ4] at p1
    rw [le_iff] at p2
    have hcos := (cosF_has K (by omega) (by omega)).2
    refine ⟨p0, p1, arccos_le_ang p0 p1 ?_⟩
    have : ((cosF K).hi.toInt : ℝ) ≤ c.toInt := by exact_mod_cast p2
    linarith
  · rw [twoQ4, aπ]; exact ⟨by norm_num, le_rfl, Real.arccos_le_pi _⟩

/-- **Integer square root from below.** -/
theorem isqrtLo_spec (n : Int64) (h0 : 0 ≤ n.toInt) :
    0 ≤ (isqrtLo n).toInt ∧ (isqrtLo n).toInt * (isqrtLo n).toInt ≤ n.toInt := by
  have z : (0 : Int64).toInt = 0 := rfl
  have o : (1 : Int64).toInt = 1 := rfl
  unfold isqrtLo
  split
  · rw [z]; simp [h0]
  rename_i hg
  have hg' : (decide (0 ≤ n) && decide (n < 4611686018427387904)) = true := by
    revert hg; cases (decide (0 ≤ n) && decide (n < 4611686018427387904)) <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg'
  obtain ⟨_, hg2⟩ := hg'
  clear hg
  rw [lt_iff, show (4611686018427387904 : Int64).toInt = 4611686018427387904 from rfl] at hg2
  simp only
  generalize fromFloat (Float.sqrt (i64F n)) = s0
  have hs0 : 0 ≤ (max (min s0 2147483647) 0).toInt ∧ (max (min s0 2147483647) 0).toInt ≤ 2147483647 := by
    rw [toInt_max, toInt_min, z, show (2147483647 : Int64).toInt = 2147483647 from rfl]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by norm_num)
  generalize max (min s0 2147483647) 0 = s at hs0
  obtain ⟨hs1, hs2⟩ := hs0
  have hsq : (s * s).toInt = s.toInt * s.toInt := by
    apply toInt_mul <;> unfold T <;> nlinarith
  have hp1 : (s + 1).toInt = s.toInt + 1 := by
    rw [toInt_add _ _ (by rw [o]; unfold T; omega) (by rw [o]; unfold T; omega), o]
  have hm1 : (s - 1).toInt = s.toInt - 1 := by
    rw [toInt_sub _ _ (by rw [o]; unfold T; omega) (by rw [o]; unfold T; omega), o]
  have hsq1 : ((s + 1) * (s + 1)).toInt = (s.toInt + 1) * (s.toInt + 1) := by
    rw [toInt_mul _ _ (by rw [hp1]; unfold T; nlinarith) (by rw [hp1]; unfold T; nlinarith), hp1]
  have hsq2 : ((s - 1) * (s - 1)).toInt = (s.toInt - 1) * (s.toInt - 1) := by
    rw [toInt_mul _ _ (by rw [hm1]; unfold T; nlinarith) (by rw [hm1]; unfold T; nlinarith), hm1]
  split_ifs with h1 h2 h3
  · rw [le_iff, hsq1] at h2; rw [hp1]; exact ⟨by omega, h2⟩
  · rw [le_iff, hsq] at h1; exact ⟨hs1, h1⟩
  · obtain ⟨h3a, h3b⟩ := h3
    rw [le_iff, z, hm1] at h3a; rw [le_iff, hsq2] at h3b; rw [hm1]; exact ⟨h3a, h3b⟩
  · rw [z]; simp [h0]

/-- **Integer square root from above.** -/
theorem isqrtHi_spec (n : Int64) (h0 : 0 ≤ n.toInt) (h1 : n.toInt < 4611686018427387904) :
    0 ≤ (isqrtHi n).toInt ∧ n.toInt ≤ (isqrtHi n).toInt * (isqrtHi n).toInt ∧
    (isqrtHi n).toInt ≤ 2147483648 := by
  have z : (0 : Int64).toInt = 0 := rfl
  have o : (1 : Int64).toInt = 1 := rfl
  have big : (2147483648 : Int64).toInt = 2147483648 := rfl
  unfold isqrtHi
  have hg : (decide (0 ≤ n) && decide (n < 4611686018427387904)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, le_iff, lt_iff, z,
      show (4611686018427387904 : Int64).toInt = 4611686018427387904 from rfl]
    exact ⟨h0, h1⟩
  rw [hg]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  generalize fromFloat (Float.sqrt (i64F n)) = s0
  have hs0 : 0 ≤ (max (min s0 2147483646) 0).toInt ∧ (max (min s0 2147483646) 0).toInt ≤ 2147483646 := by
    rw [toInt_max, toInt_min, z, show (2147483646 : Int64).toInt = 2147483646 from rfl]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by norm_num)
  generalize max (min s0 2147483646) 0 = s at hs0
  obtain ⟨hs1, hs2⟩ := hs0
  have hsq : (s * s).toInt = s.toInt * s.toInt := by
    apply toInt_mul <;> unfold T <;> nlinarith
  have hp1 : (s + 1).toInt = s.toInt + 1 := by
    rw [toInt_add _ _ (by rw [o]; unfold T; omega) (by rw [o]; unfold T; omega), o]
  have hm1 : (s - 1).toInt = s.toInt - 1 := by
    rw [toInt_sub _ _ (by rw [o]; unfold T; omega) (by rw [o]; unfold T; omega), o]
  have hsq1 : ((s + 1) * (s + 1)).toInt = (s.toInt + 1) * (s.toInt + 1) := by
    rw [toInt_mul _ _ (by rw [hp1]; unfold T; nlinarith) (by rw [hp1]; unfold T; nlinarith), hp1]
  have hsq2 : ((s - 1) * (s - 1)).toInt = (s.toInt - 1) * (s.toInt - 1) := by
    rw [toInt_mul _ _ (by rw [hm1]; unfold T; nlinarith) (by rw [hm1]; unfold T; nlinarith), hm1]
  split_ifs with h2 h3 h4
  · obtain ⟨h3a, h3b⟩ := h3
    rw [le_iff, z, hm1] at h3a; rw [le_iff, hsq2] at h3b; rw [hm1]; exact ⟨h3a, h3b, by omega⟩
  · rw [le_iff, hsq] at h2; exact ⟨hs1, h2, by omega⟩
  · rw [le_iff, hsq1] at h4; rw [hp1]; exact ⟨by omega, h4, by omega⟩
  · rw [big]; refine ⟨by norm_num, ?_, le_rfl⟩; clear h2 h4; nlinarith

/-! ### Arguments -/

/-- A point in the cone `dot > 0`, `cross ≥ 0` relative to `u_φ` has polar angle `φ + δ`, `δ ∈ [0, π/2)`. -/
lemma polar_ge (x y φ : ℝ) (hdot : 0 < Real.cos φ * x + Real.sin φ * y)
    (hcross : 0 ≤ Real.cos φ * y - Real.sin φ * x) :
    ∃ r > 0, ∃ δ, 0 ≤ δ ∧ δ < π / 2 ∧ x = r * Real.cos (φ + δ) ∧ y = r * Real.sin (φ + δ) := by
  set a := Real.cos φ * x + Real.sin φ * y
  set b := Real.cos φ * y - Real.sin φ * x
  have hx : x = Real.cos φ * a - Real.sin φ * b := by
    simp only [a, b]; linear_combination (-x) * Real.sin_sq_add_cos_sq φ
  have hy : y = Real.sin φ * a + Real.cos φ * b := by
    simp only [a, b]; linear_combination (-y) * Real.sin_sq_add_cos_sq φ
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set δ := Real.arctan (b / a)
  have hc : r * Real.cos δ = a := by
    simp only [δ, r]
    rw [Real.cos_arctan, div_pow, ← Real.sqrt_div_self', show (1 : ℝ) + b ^ 2 / a ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by
      field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hdot.le]
    field_simp
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    ring
  have hs : r * Real.sin δ = b := by
    simp only [δ, r]
    rw [Real.sin_arctan, show (1 : ℝ) + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hdot.le]
    have : 0 < Real.sqrt (a ^ 2 + b ^ 2) := hr
    field_simp
  refine ⟨r, hr, δ, by rw [← Real.arctan_zero]; exact Real.arctan_le_arctan (div_nonneg hcross hdot.le), Real.arctan_lt_pi_div_two _, ?_, ?_⟩
  · rw [Real.cos_add, hx, ← hc, ← hs]; ring
  · rw [Real.sin_add, hy, ← hc, ← hs]; ring

/-- The mirror statement: `cross ≤ 0` gives `δ ∈ (−π/2, 0]`. -/
lemma polar_le (x y φ : ℝ) (hdot : 0 < Real.cos φ * x + Real.sin φ * y)
    (hcross : Real.cos φ * y - Real.sin φ * x ≤ 0) :
    ∃ r > 0, ∃ δ, -(π / 2) < δ ∧ δ ≤ 0 ∧ x = r * Real.cos (φ + δ) ∧ y = r * Real.sin (φ + δ) := by
  -- reflect: (x, y, φ) ↦ (x, -y, -φ)
  have h1 : 0 < Real.cos (-φ) * x + Real.sin (-φ) * (-y) := by
    rw [Real.cos_neg, Real.sin_neg]; linarith
  have h2 : 0 ≤ Real.cos (-φ) * (-y) - Real.sin (-φ) * x := by
    rw [Real.cos_neg, Real.sin_neg]; linarith
  obtain ⟨r, hr, δ, d0, d1, ex, ey⟩ := polar_ge x (-y) (-φ) h1 h2
  refine ⟨r, hr, -δ, by linarith, by linarith, ?_, ?_⟩
  · rw [ex, show -φ + δ = -(φ + -δ) by ring, Real.cos_neg]
  · have : y = -(r * Real.sin (-φ + δ)) := by linarith
    rw [this, show -φ + δ = -(φ + -δ) by ring, Real.sin_neg]; ring

/-- Interval bounds for a product with a sign-dependent choice of endpoint. -/
lemma prod_lo {lo hi : Int64} {v : ℝ} (hv : (lo.toInt : ℝ) ≤ 2 ^ 30 * v ∧ 2 ^ 30 * v ≤ hi.toInt)
    {y : Int64} (hl : |lo.toInt| < 2 ^ 31) (hh : |hi.toInt| < 2 ^ 31) (hy : |y.toInt| < 2 ^ 31) :
    ((if 0 ≤ y then lo * y else hi * y).toInt : ℝ) ≤ 2 ^ 30 * v * y.toInt := by
  split_ifs with h
  · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h
    rw [toInt_mul31 _ _ hl hy]; push_cast
    have : (0 : ℝ) ≤ y.toInt := by exact_mod_cast h
    nlinarith [hv.1]
  · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h
    rw [toInt_mul31 _ _ hh hy]; push_cast
    have : (y.toInt : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    nlinarith [hv.2]

lemma prod_hi {lo hi : Int64} {v : ℝ} (hv : (lo.toInt : ℝ) ≤ 2 ^ 30 * v ∧ 2 ^ 30 * v ≤ hi.toInt)
    {y : Int64} (hl : |lo.toInt| < 2 ^ 31) (hh : |hi.toInt| < 2 ^ 31) (hy : |y.toInt| < 2 ^ 31) :
    2 ^ 30 * v * y.toInt ≤ ((if 0 ≤ y then hi * y else lo * y).toInt : ℝ) := by
  split_ifs with h
  · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h
    rw [toInt_mul31 _ _ hh hy]; push_cast
    have : (0 : ℝ) ≤ y.toInt := by exact_mod_cast h
    nlinarith [hv.2]
  · rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h
    rw [toInt_mul31 _ _ hl hy]; push_cast
    have : (y.toInt : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    nlinarith [hv.1]

lemma prod_bound {a y : Int64} (ha : |a.toInt| < 2 ^ 31) (hy : |y.toInt| < 2 ^ 31) :
    -4611686018427387904 < (a * y).toInt ∧ (a * y).toInt < 4611686018427387904 := by
  rw [toInt_mul31 _ _ ha hy]; exact mul_abs62 ha hy

lemma ite_bound {p : Prop} [Decidable p] {a b : Int64}
    (ha : -4611686018427387904 < a.toInt ∧ a.toInt < 4611686018427387904)
    (hb : -4611686018427387904 < b.toInt ∧ b.toInt < 4611686018427387904) :
    -4611686018427387904 < (if p then a else b).toInt ∧ (if p then a else b).toInt < 4611686018427387904 := by
  split_ifs <;> assumption

lemma inB_spec {a B : Int64} (h : inB a B = true) (hB : 0 < B.toInt) (hB' : B.toInt < T) :
    -B.toInt < a.toInt ∧ a.toInt < B.toInt := by
  unfold inB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, lt_iff] at h
  rw [toInt_neg _ (by unfold T at *; omega)] at h
  exact h

lemma guard_true {b : Bool} {α : Type} {x y : α} {P : α → Prop} (hP : P (if !b then x else y)) (hx : ¬ P x) :
    b = true ∧ P y := by
  cases b
  · simp at hP; exact absurd hP hx
  · simp at hP; exact ⟨rfl, hP⟩

/-- **Certified argument, lower side.** -/
theorem argGe_spec (x y K : Int64) (h : argGe x y K = true) :
    ∃ r > 0, ∃ δ, 0 ≤ δ ∧ δ < π / 2 ∧ (x.toInt : ℝ) = r * Real.cos (ang K.toInt + δ) ∧
      (y.toInt : ℝ) = r * Real.sin (ang K.toInt + δ) := by
  unfold argGe at h
  obtain ⟨g1, h⟩ := guard_true (P := fun b => b = true) h (by simp)
  simp only [Bool.and_eq_true] at g1
  obtain ⟨⟨gx, gy⟩, gK⟩ := g1
  have bx := inB_spec gx (by simp) (by simp; unfold T; norm_num)
  have by' := inB_spec gy (by simp) (by simp; unfold T; norm_num)
  have bK := inB_spec gK (by rw [show (3 * FG).toInt = 4529848320 from rfl]; norm_num)
    (by rw [show (3 * FG).toInt = 4529848320 from rfl]; unfold T; norm_num)
  rw [B31_toInt] at bx by'
  rw [show (3 * FG).toInt = 4529848320 from rfl] at bK
  have hc := cosF_has K (by omega) (by omega)
  have hs := sinF_has K (by omega) (by omega)
  simp only at h
  generalize cosF K = c at hc h
  generalize sinF K = sv at hs h
  obtain ⟨g2, h⟩ := guard_true (P := fun b => b = true) h (by simp)
  simp only [Bool.and_eq_true] at g2
  obtain ⟨⟨⟨g3, g4⟩, g5⟩, g6⟩ := g2
  have b3 := inB_spec g3 (by simp) (by simp; unfold T; norm_num)
  have b4 := inB_spec g4 (by simp) (by simp; unfold T; norm_num)
  have b5 := inB_spec g5 (by simp) (by simp; unfold T; norm_num)
  have b6 := inB_spec g6 (by simp) (by simp; unfold T; norm_num)
  rw [B31_toInt] at b3 b4 b5 b6
  have a3 := abs31 (by omega) b3.2
  have a4 := abs31 (by omega) b4.2
  have a5 := abs31 (by omega) b5.2
  have a6 := abs31 (by omega) b6.2
  have ax := abs31 (by omega) bx.2
  have ay := abs31 (by omega) by'.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcr, hdt⟩ := h
  -- the cross product
  have p1 := prod_lo hc a3 a4 ay
  have p2 := prod_hi hs a5 a6 ax
  have q1 := prod_lo hc a3 a4 ax
  have q2 := prod_lo hs a5 a6 ay
  have r1 := ite_bound (p := 0 ≤ y) (prod_bound a3 ay) (prod_bound a4 ay)
  have r2 := ite_bound (p := 0 ≤ x) (prod_bound a6 ax) (prod_bound a5 ax)
  have r3 := ite_bound (p := 0 ≤ x) (prod_bound a3 ax) (prod_bound a4 ax)
  have r4 := ite_bound (p := 0 ≤ y) (prod_bound a5 ay) (prod_bound a6 ay)
  generalize (if 0 ≤ y then c.lo * y else c.hi * y) = cyl at p1 r1 hcr
  generalize (if 0 ≤ x then sv.hi * x else sv.lo * x) = sxh at p2 r2 hcr
  generalize (if 0 ≤ x then c.lo * x else c.hi * x) = cxl at q1 r3 hdt
  generalize (if 0 ≤ y then sv.lo * y else sv.hi * y) = syl at q2 r4 hdt
  rw [le_iff, show (0 : Int64).toInt = 0 from rfl,
    toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)] at hcr
  rw [lt_iff, show (0 : Int64).toInt = 0 from rfl,
    toInt_add _ _ (by unfold T; omega) (by unfold T; omega)] at hdt
  apply polar_ge
  · have : (0 : ℝ) < (cxl.toInt : ℝ) + syl.toInt := by exact_mod_cast hdt
    nlinarith
  · have : (0 : ℝ) ≤ (cyl.toInt : ℝ) - sxh.toInt := by exact_mod_cast hcr
    nlinarith

/-- **Certified argument, upper side.** -/
theorem argLe_spec (x y K : Int64) (h : argLe x y K = true) :
    ∃ r > 0, ∃ δ, -(π / 2) < δ ∧ δ ≤ 0 ∧ (x.toInt : ℝ) = r * Real.cos (ang K.toInt + δ) ∧
      (y.toInt : ℝ) = r * Real.sin (ang K.toInt + δ) := by
  unfold argLe at h
  obtain ⟨g1, h⟩ := guard_true (P := fun b => b = true) h (by simp)
  simp only [Bool.and_eq_true] at g1
  obtain ⟨⟨gx, gy⟩, gK⟩ := g1
  have bx := inB_spec gx (by simp) (by simp; unfold T; norm_num)
  have by' := inB_spec gy (by simp) (by simp; unfold T; norm_num)
  have bK := inB_spec gK (by rw [show (3 * FG).toInt = 4529848320 from rfl]; norm_num)
    (by rw [show (3 * FG).toInt = 4529848320 from rfl]; unfold T; norm_num)
  rw [B31_toInt] at bx by'
  rw [show (3 * FG).toInt = 4529848320 from rfl] at bK
  have hc := cosF_has K (by omega) (by omega)
  have hs := sinF_has K (by omega) (by omega)
  simp only at h
  generalize cosF K = c at hc h
  generalize sinF K = sv at hs h
  obtain ⟨g2, h⟩ := guard_true (P := fun b => b = true) h (by simp)
  simp only [Bool.and_eq_true] at g2
  obtain ⟨⟨⟨g3, g4⟩, g5⟩, g6⟩ := g2
  have b3 := inB_spec g3 (by simp) (by simp; unfold T; norm_num)
  have b4 := inB_spec g4 (by simp) (by simp; unfold T; norm_num)
  have b5 := inB_spec g5 (by simp) (by simp; unfold T; norm_num)
  have b6 := inB_spec g6 (by simp) (by simp; unfold T; norm_num)
  rw [B31_toInt] at b3 b4 b5 b6
  have a3 := abs31 (by omega) b3.2
  have a4 := abs31 (by omega) b4.2
  have a5 := abs31 (by omega) b5.2
  have a6 := abs31 (by omega) b6.2
  have ax := abs31 (by omega) bx.2
  have ay := abs31 (by omega) by'.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcr, hdt⟩ := h
  have p1 := prod_hi hc a3 a4 ay
  have p2 := prod_lo hs a5 a6 ax
  have q1 := prod_lo hc a3 a4 ax
  have q2 := prod_lo hs a5 a6 ay
  have r1 := ite_bound (p := 0 ≤ y) (prod_bound a4 ay) (prod_bound a3 ay)
  have r2 := ite_bound (p := 0 ≤ x) (prod_bound a5 ax) (prod_bound a6 ax)
  have r3 := ite_bound (p := 0 ≤ x) (prod_bound a3 ax) (prod_bound a4 ax)
  have r4 := ite_bound (p := 0 ≤ y) (prod_bound a5 ay) (prod_bound a6 ay)
  generalize (if 0 ≤ y then c.hi * y else c.lo * y) = cyh at p1 r1 hcr
  generalize (if 0 ≤ x then sv.lo * x else sv.hi * x) = sxl at p2 r2 hcr
  generalize (if 0 ≤ x then c.lo * x else c.hi * x) = cxl at q1 r3 hdt
  generalize (if 0 ≤ y then sv.lo * y else sv.hi * y) = syl at q2 r4 hdt
  rw [le_iff, show (0 : Int64).toInt = 0 from rfl,
    toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)] at hcr
  rw [lt_iff, show (0 : Int64).toInt = 0 from rfl,
    toInt_add _ _ (by unfold T; omega) (by unfold T; omega)] at hdt
  apply polar_le
  · have : (0 : ℝ) < (cxl.toInt : ℝ) + syl.toInt := by exact_mod_cast hdt
    nlinarith
  · have : (cyh.toInt : ℝ) - sxl.toInt ≤ 0 := by exact_mod_cast hcr
    nlinarith

/-- Two polar representations of the same point whose angles differ by less than `2π` agree. -/
lemma polar_unique {r1 r2 ψ1 ψ2 x y : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : x = r1 * Real.cos ψ1) (h2 : y = r1 * Real.sin ψ1)
    (h3 : x = r2 * Real.cos ψ2) (h4 : y = r2 * Real.sin ψ2) (hd : |ψ1 - ψ2| < 2 * π) : ψ1 = ψ2 := by
  have hr : r1 = r2 := by
    have e1 : x ^ 2 + y ^ 2 = r1 ^ 2 := by
      rw [h1, h2]; nlinarith [Real.sin_sq_add_cos_sq ψ1]
    have e2 : x ^ 2 + y ^ 2 = r2 ^ 2 := by
      rw [h3, h4]; nlinarith [Real.sin_sq_add_cos_sq ψ2]
    nlinarith
  subst hr
  have hc : Real.cos ψ1 = Real.cos ψ2 := by
    have := h1.symm.trans h3; exact mul_left_cancel₀ hr1.ne' this
  have hs : Real.sin ψ1 = Real.sin ψ2 := by
    have := h2.symm.trans h4; exact mul_left_cancel₀ hr1.ne' this
  have hcos : Real.cos (ψ1 - ψ2) = 1 := by
    rw [Real.cos_sub, hc, hs]; nlinarith [Real.sin_sq_add_cos_sq ψ2]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
  have : n = 0 := by
    rw [← hn] at hd
    have hpi := Real.pi_pos
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hd
    have : |(n : ℝ)| < 1 := by
      by_contra hc'
      push_neg at hc'
      nlinarith
    rw [abs_lt] at this
    have h1' : -1 < n := by exact_mod_cast this.1
    have h2' : n < 1 := by exact_mod_cast this.2
    omega
  rw [this] at hn
  simp at hn
  linarith

lemma ang_sub (a b : ℤ) : ang a - ang b = ang (a - b) := by unfold ang; push_cast; ring

/-- **Certified argument of a point.** -/
theorem argPt_spec (x y : Int64) {Kl Kh : Int64} (h : argPt x y = some (Kl, Kh)) :
    -4529848320 < Kl.toInt ∧ Kh.toInt < 4529848320 ∧
    Kl.toInt ≤ Kh.toInt ∧ Kh.toInt - Kl.toInt < 377487360 ∧
    ∃ r > 0, ∃ ψ, ang Kl.toInt ≤ ψ ∧ ψ ≤ ang Kh.toInt ∧ (x.toInt : ℝ) = r * Real.cos ψ ∧
      (y.toInt : ℝ) = r * Real.sin ψ := by
  unfold argPt at h
  simp only at h
  generalize atanProp x y = K0 at h
  split at h
  · rename_i a b ha hb
    have g1 := List.find?_some ha
    have g2 := List.find?_some hb
    simp only at g1 g2
    split at h
    · rename_i hc
      obtain ⟨c1, c2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [le_iff] at c1
      have bK1 : -4529848320 < (K0 - a).toInt ∧ (K0 - a).toInt < 4529848320 := by
        unfold argGe at g1
        obtain ⟨g, _⟩ := guard_true (P := fun b => b = true) g1 (by simp)
        simp only [Bool.and_eq_true] at g
        have := inB_spec g.2 (by rw [show (3 * FG).toInt = 4529848320 from rfl]; norm_num)
          (by rw [show (3 * FG).toInt = 4529848320 from rfl]; unfold T; norm_num)
        rwa [show (3 * FG).toInt = 4529848320 from rfl] at this
      have bK2 : -4529848320 < (K0 + b).toInt ∧ (K0 + b).toInt < 4529848320 := by
        unfold argLe at g2
        obtain ⟨g, _⟩ := guard_true (P := fun b => b = true) g2 (by simp)
        simp only [Bool.and_eq_true] at g
        have := inB_spec g.2 (by rw [show (3 * FG).toInt = 4529848320 from rfl]; norm_num)
          (by rw [show (3 * FG).toInt = 4529848320 from rfl]; unfold T; norm_num)
        rwa [show (3 * FG).toInt = 4529848320 from rfl] at this
      rw [lt_iff, toInt_sub _ _ (by unfold T; omega) (by unfold T; omega), Q4_toInt] at c2
      refine ⟨bK1.1, bK2.2, c1, c2, ?_⟩
      obtain ⟨r1, hr1, δ1, d1, d2, e1, e2⟩ := argGe_spec x y _ g1
      obtain ⟨r2, hr2, δ2, d3, d4, e3, e4⟩ := argLe_spec x y _ g2
      have hspan : ang (K0 + b).toInt - ang (K0 - a).toInt < π / 2 := by
        rw [ang_sub]; unfold ang
        have : (((K0 + b).toInt - (K0 - a).toInt : ℤ) : ℝ) < 377487360 := by exact_mod_cast c2
        rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
      have hspan0 : 0 ≤ ang (K0 + b).toInt - ang (K0 - a).toInt := by
        rw [ang_sub]; unfold ang
        have : (0 : ℝ) ≤ (((K0 + b).toInt - (K0 - a).toInt : ℤ) : ℝ) := by exact_mod_cast (by omega)
        positivity
      have hu := polar_unique hr1 hr2 e1 e2 e3 e4 (by rw [abs_lt]; constructor <;> linarith)
      refine ⟨r1, hr1, ang (K0 - a).toInt + δ1, by linarith, ?_, e1, e2⟩
      rw [hu]; linarith
    · simp at h
  · simp at h

/-! ### Sectors -/

/-- A point `P` with `cross(a, P) ≥ 0`, `cross(P, b) ≥ 0`, in the open half-plane of `a`, where `b` is at
angle `β = ψb − ψa ∈ [0, π/2)` from `a`, has a polar angle in `[ψa, ψb]`. -/
lemma sector {ra rb ψa ψb ν px py : ℝ} (hra : 0 < ra) (hrb : 0 < rb)
    (hβ0 : 0 ≤ ψb - ψa) (hβ1 : ψb - ψa < π / 2)
    (hna : 0 < Real.cos ν * Real.cos ψa + Real.sin ν * Real.sin ψa)
    (hnP : 0 < Real.cos ν * px + Real.sin ν * py)
    (hap : 0 ≤ ra * Real.cos ψa * py - ra * Real.sin ψa * px)
    (hpb : 0 ≤ px * (rb * Real.sin ψb) - py * (rb * Real.cos ψb)) :
    ∃ R > 0, ∃ ψ, ψa ≤ ψ ∧ ψ ≤ ψb ∧ px = R * Real.cos ψ ∧ py = R * Real.sin ψ := by
  set β := ψb - ψa
  set qx := Real.cos ψa * px + Real.sin ψa * py
  set qy := Real.cos ψa * py - Real.sin ψa * px
  have hqy : 0 ≤ qy := by
    have : ra * qy = ra * Real.cos ψa * py - ra * Real.sin ψa * px := by simp only [qy]; ring
    nlinarith
  have hψb : ψb = ψa + β := by simp only [β]; ring
  have hcb : Real.cos ψb = Real.cos ψa * Real.cos β - Real.sin ψa * Real.sin β := by
    rw [hψb, Real.cos_add]
  have hsb : Real.sin ψb = Real.sin ψa * Real.cos β + Real.cos ψa * Real.sin β := by
    rw [hψb, Real.sin_add]
  have hcross : 0 ≤ qx * Real.sin β - qy * Real.cos β := by
    have e : px * Real.sin ψb - py * Real.cos ψb = qx * Real.sin β - qy * Real.cos β := by
      rw [hcb, hsb]; simp only [qx, qy]; ring
    have h2 : 0 ≤ rb * (px * Real.sin ψb - py * Real.cos ψb) := by linarith
    rw [e] at h2
    by_contra hc
    push_neg at hc
    nlinarith
  have hcosβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ1⟩
  have hsinβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos])
  -- the inverse rotation
  have hpx : px = Real.cos ψa * qx - Real.sin ψa * qy := by
    simp only [qx, qy]; linear_combination (-px) * Real.sin_sq_add_cos_sq ψa
  have hpy : py = Real.sin ψa * qx + Real.cos ψa * qy := by
    simp only [qx, qy]; linear_combination (-py) * Real.sin_sq_add_cos_sq ψa
  -- qx > 0
  have hqx : 0 < qx := by
    rcases lt_or_le 0 qx with h | h
    · exact h
    · exfalso
      have hqy0 : qy * Real.cos β ≤ 0 := by nlinarith
      have hqy0' : qy = 0 := by
        have : qy ≤ 0 := by
          by_contra hc; push_neg at hc; nlinarith
        linarith
      -- P = qx u(ψa) with qx ≤ 0 contradicts the half-plane
      rw [hpx, hpy, hqy0'] at hnP
      have : (Real.cos ν * Real.cos ψa + Real.sin ν * Real.sin ψa) * qx ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hna.le h
      nlinarith
  clear_value β qx qy
  obtain ⟨R, hR, δ, d0, d1, ex, ey⟩ := polar_ge qx qy 0 (by simp; exact hqx) (by simp; exact hqy)
  simp only [zero_add] at ex ey
  have hδβ : δ ≤ β := by
    by_contra hc
    push_neg at hc
    have : Real.sin (δ - β) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have e : qx * Real.sin β - qy * Real.cos β = -(R * Real.sin (δ - β)) := by
      rw [ex, ey, Real.sin_sub]; ring
    nlinarith
  refine ⟨R, hR, ψa + δ, by linarith, by linarith, ?_, ?_⟩
  · rw [hpx, ex, ey, Real.cos_add]; ring
  · rw [hpy, ex, ey, Real.sin_add]; ring

lemma ang_FG (x : ℤ) : ang (x + 1509949440) = ang x + 2 * π := by unfold ang; push_cast; ring

lemma ang_mono {x y : ℤ} (h : x ≤ y) : ang x ≤ ang y := by
  unfold ang
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le

lemma ang_lt_add_pi2 {x y : ℤ} (h : y - x < 377487360) : ang y < ang x + π / 2 := by
  unfold ang
  have : ((y - x : ℤ) : ℝ) < 377487360 := by exact_mod_cast h
  push_cast at this
  rw [div_lt_iff₀ (by norm_num)]
  have := Real.pi_pos
  nlinarith

/-- Unwrapping by a full turn preserves a polar representation. -/
lemma unwrap_lo {al ah : Int64} {ψ : ℝ} (wrap : Bool) (hal : -4529848320 < al.toInt)
    (hah : ah.toInt < 4529848320) (hle : al.toInt ≤ ah.toInt) (h1 : ang al.toInt ≤ ψ) (h2 : ψ ≤ ang ah.toInt) (h3 : ah.toInt - al.toInt < 377487360) :
    ∃ ψ', (Real.cos ψ' = Real.cos ψ ∧ Real.sin ψ' = Real.sin ψ) ∧
      ang (if wrap && decide (al < 0) then al + FG else al).toInt ≤ ψ' ∧
      ψ' < ang (if wrap && decide (al < 0) then al + FG else al).toInt + π / 2 ∧
      -4529848320 < (if wrap && decide (al < 0) then al + FG else al).toInt ∧
      (if wrap && decide (al < 0) then al + FG else al).toInt < 4529848320 + 1509949440 := by
  have hlt : ψ < ang al.toInt + π / 2 := lt_of_le_of_lt h2 (ang_lt_add_pi2 h3)
  by_cases hc : (wrap && decide (al < 0)) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [lt_iff, show (0 : Int64).toInt = 0 from rfl] at hc
    have e : (al + FG).toInt = al.toInt + 1509949440 := by
      rw [toInt_add _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), FG_toInt]
    rw [e, ang_FG]
    refine ⟨ψ + 2 * π, ⟨Real.cos_add_two_pi ψ, Real.sin_add_two_pi ψ⟩, by linarith, by linarith,
      by omega, by omega⟩
  · rw [if_neg hc]
    exact ⟨ψ, ⟨rfl, rfl⟩, h1, hlt, hal, by omega⟩

lemma unwrap_hi {bl bh : Int64} {ψ : ℝ} (wrap : Bool) (hbh : bh.toInt < 4529848320)
    (hbl : -4529848320 < bl.toInt) (hle : bl.toInt ≤ bh.toInt)
    (h1 : ang bl.toInt ≤ ψ) (h2 : ψ ≤ ang bh.toInt) (h3 : bh.toInt - bl.toInt < 377487360) :
    ∃ ψ', (Real.cos ψ' = Real.cos ψ ∧ Real.sin ψ' = Real.sin ψ) ∧
      ang (if wrap && decide (bh < 0) then bh + FG else bh).toInt - π / 2 < ψ' ∧
      ψ' ≤ ang (if wrap && decide (bh < 0) then bh + FG else bh).toInt ∧
      -4529848320 < (if wrap && decide (bh < 0) then bh + FG else bh).toInt ∧
      (if wrap && decide (bh < 0) then bh + FG else bh).toInt < 4529848320 + 1509949440 := by
  have hgt : ang bh.toInt - π / 2 < ψ := by
    have := ang_lt_add_pi2 h3; linarith
  by_cases hc : (wrap && decide (bh < 0)) = true
  · rw [if_pos hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [lt_iff, show (0 : Int64).toInt = 0 from rfl] at hc
    have e : (bh + FG).toInt = bh.toInt + 1509949440 := by
      rw [toInt_add _ _ (by simp; unfold T; omega) (by simp; unfold T; omega), FG_toInt]
    rw [e, ang_FG]
    refine ⟨ψ + 2 * π, ⟨Real.cos_add_two_pi ψ, Real.sin_add_two_pi ψ⟩, by linarith, by linarith,
      by omega, by omega⟩
  · rw [if_neg hc]
    exact ⟨ψ, ⟨rfl, rfl⟩, hgt, h2, by omega, by omega⟩

/-- Cross product of `(ax, ay)` and `(bx, by)`. -/
def cross2 (ax ay bx by' : ℝ) : ℝ := ax * by' - ay * bx

/-- **Arguments of the points of a cone.** If `P` lies in the cone of two corners `a`, `b` (with `a`,
`b`, `P` in an open half-plane), `argPair` gives an interval of polar angles of `P`. -/
theorem argPair_spec {a b : Int64 × Int64} {wrap : Bool} {pl ph : Int64}
    (h : argPair a b wrap = some (pl, ph)) (ν px py : ℝ)
    (hna : 0 < Real.cos ν * a.1.toInt + Real.sin ν * a.2.toInt)
    (hnb : 0 < Real.cos ν * b.1.toInt + Real.sin ν * b.2.toInt)
    (hnP : 0 < Real.cos ν * px + Real.sin ν * py)
    (hab : 0 ≤ cross2 a.1.toInt a.2.toInt b.1.toInt b.2.toInt)
    (hap : 0 ≤ cross2 a.1.toInt a.2.toInt px py)
    (hpb : 0 ≤ cross2 px py b.1.toInt b.2.toInt) :
    pl.toInt ≤ ph.toInt ∧ ph.toInt - pl.toInt < 377487360 ∧
    -4529848320 < pl.toInt ∧ ph.toInt < 4529848320 + 1509949440 ∧
    ∃ R > 0, ∃ ψ, ang pl.toInt ≤ ψ ∧ ψ ≤ ang ph.toInt ∧ px = R * Real.cos ψ ∧ py = R * Real.sin ψ := by
  unfold argPair at h
  split at h
  · rename_i al ah bl bh ha hb
    obtain ⟨a1, a2, a3, a4, ra, hra, ψa, ψa1, ψa2, ea1, ea2⟩ := argPt_spec _ _ ha
    obtain ⟨b1, b2, b3, b4, rb, hrb, ψb, ψb1, ψb2, eb1, eb2⟩ := argPt_spec _ _ hb
    obtain ⟨ψa', ⟨ca, sa⟩, ga1, ga2, ga3, ga4⟩ := unwrap_lo wrap a1 a2 a3 ψa1 ψa2 a4
    obtain ⟨ψb', ⟨cb, sb⟩, gb1, gb2, gb3, gb4⟩ := unwrap_hi wrap b2 b1 b3 ψb1 ψb2 b4
    simp only at h
    generalize (if wrap && decide (al < 0) then al + FG else al) = al' at h ga1 ga2 ga3 ga4
    generalize (if wrap && decide (bh < 0) then bh + FG else bh) = bh' at h gb1 gb2 gb3 gb4
    split at h
    · rename_i hc
      obtain ⟨c1, c2⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [le_iff] at c1
      rw [lt_iff, toInt_sub _ _ (by unfold T; omega) (by unfold T; omega), Q4_toInt] at c2
      rw [← ca] at ea1; rw [← sa] at ea2
      rw [← cb] at eb1; rw [← sb] at eb2
      -- the angle from a to b is in [0, π/2)
      have hpl := ang_mono c1
      have hspan : ang bh'.toInt < ang al'.toInt + π / 2 := ang_lt_add_pi2 c2
      have hd1 : ψb' - ψa' < π / 2 := by linarith
      have hd2 : -π < ψb' - ψa' := by linarith
      have hsin : 0 ≤ Real.sin (ψb' - ψa') := by
        have e : cross2 a.1.toInt a.2.toInt b.1.toInt b.2.toInt = ra * rb * Real.sin (ψb' - ψa') := by
          unfold cross2; rw [ea1, ea2, eb1, eb2, Real.sin_sub]; ring
        rw [e] at hab
        exact nonneg_of_mul_nonneg_right hab (mul_pos hra hrb)
      have hd0 : 0 ≤ ψb' - ψa' := by
        by_contra hc
        push_neg at hc
        have := Real.sin_neg_of_neg_of_neg_pi_lt hc hd2
        linarith
      have hna' : 0 < Real.cos ν * Real.cos ψa' + Real.sin ν * Real.sin ψa' := by
        rw [ea1, ea2] at hna
        have : 0 < ra * (Real.cos ν * Real.cos ψa' + Real.sin ν * Real.sin ψa') := by linarith
        exact pos_of_mul_pos_right this hra.le
      have hap' : 0 ≤ ra * Real.cos ψa' * py - ra * Real.sin ψa' * px := by
        unfold cross2 at hap; rw [ea1, ea2] at hap; linarith
      have hpb' : 0 ≤ px * (rb * Real.sin ψb') - py * (rb * Real.cos ψb') := by
        unfold cross2 at hpb; rw [eb1, eb2] at hpb; linarith
      obtain ⟨R, hR, ψ, h1, h2, e1, e2⟩ := sector hra hrb hd0 hd1 hna' hnP hap' hpb'
      exact ⟨c1, c2, ga3, gb4, R, hR, ψ, by linarith, by linarith, e1, e2⟩
    · simp at h
  · simp at h

/-- **Argument range of a box.** If `argBox` succeeds on the box `[x0,x1]×[y0,y1]`, every point of
the box has a polar angle in the returned interval. -/
theorem argBox_spec {x0 x1 y0 y1 pl ph : Int64} (h : argBox x0 x1 y0 y1 = some (pl, ph))
    (px py : ℝ) (hx0 : (x0.toInt : ℝ) ≤ px) (hx1 : px ≤ x1.toInt) (hy0 : (y0.toInt : ℝ) ≤ py)
    (hy1 : py ≤ y1.toInt) :
    pl.toInt ≤ ph.toInt ∧ ph.toInt - pl.toInt < 377487360 ∧
    -4529848320 < pl.toInt ∧ ph.toInt < 4529848320 + 1509949440 ∧
    ∃ R > 0, ∃ ψ, ang pl.toInt ≤ ψ ∧ ψ ≤ ang ph.toInt ∧ px = R * Real.cos ψ ∧ py = R * Real.sin ψ := by
  have L : ∀ u v : Int64, (u < v) ↔ ((u.toInt : ℝ) < v.toInt) := fun u v => by
    rw [lt_iff]; exact Int.cast_lt.symm
  have LE : ∀ u v : Int64, (u ≤ v) ↔ ((u.toInt : ℝ) ≤ v.toInt) := fun u v => by
    rw [le_iff]; exact Int.cast_le.symm
  have Z : ((0 : Int64).toInt : ℝ) = 0 := by
    rw [show (0 : Int64).toInt = 0 from rfl]; simp
  unfold argBox pickCorners at h
  simp only [L, LE, Z] at h
  by_cases c1 : (0 : ℝ) < x0.toInt
  · rw [if_pos c1] at h
    split_ifs at h <;> dsimp only at h <;>
    exact argPair_spec h 0 px py
        (by simp only [Real.cos_zero, Real.sin_zero]; linarith)
        (by simp only [Real.cos_zero, Real.sin_zero]; linarith)
        (by simp only [Real.cos_zero, Real.sin_zero]; linarith)
        (by simp only [cross2]; nlinarith) (by simp only [cross2]; nlinarith)
        (by simp only [cross2]; nlinarith)
  · rw [if_neg c1] at h
    have c1' := not_lt.1 c1
    by_cases c2 : (x1.toInt : ℝ) < 0
    · rw [if_pos c2] at h
      split_ifs at h <;> dsimp only at h <;>
      exact argPair_spec h π px py
        (by simp only [Real.cos_pi, Real.sin_pi]; linarith)
        (by simp only [Real.cos_pi, Real.sin_pi]; linarith)
        (by simp only [Real.cos_pi, Real.sin_pi]; linarith)
        (by simp only [cross2]; nlinarith) (by simp only [cross2]; nlinarith)
        (by simp only [cross2]; nlinarith)
    · rw [if_neg c2] at h
      have c2' := not_lt.1 c2
      by_cases c3 : (0 : ℝ) < y0.toInt
      · rw [if_pos c3] at h
        dsimp only at h
        exact argPair_spec h (π / 2) px py
          (by simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
          (by simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
          (by simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
          (by simp only [cross2]; nlinarith) (by simp only [cross2]; nlinarith)
          (by simp only [cross2]; nlinarith)
      · rw [if_neg c3] at h
        by_cases c4 : (y1.toInt : ℝ) < 0
        · rw [if_pos c4] at h
          dsimp only at h
          exact argPair_spec h (-(π / 2)) px py
            (by simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
            (by simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
            (by simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith)
            (by simp only [cross2]; nlinarith) (by simp only [cross2]; nlinarith)
            (by simp only [cross2]; nlinarith)
        · rw [if_neg c4] at h
          simp at h

end FourteenCover.T64
