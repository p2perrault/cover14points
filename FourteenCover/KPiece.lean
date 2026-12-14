import FourteenCover.KLookup

/-!
# One piece of the sweep: `pieceMax`

A piece of the circle `|v| = r`, `r ∈ [rm − half, rm + half]` (scale `2²⁷`), around the direction
`φ_j = π j / 2949120`: every point within `half + rmdphi + 2` of `rm e^{iφ_j}` (scale `2²⁷`) has
`K ≤ π · pieceMax / (4 G)` when `pieceMax ≥ 0`.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open FourteenCover.C64 FourteenCover.I64 FourteenCover.KC FourteenCover.KT FourteenCover.T64
open FourteenCover.C (Iv cosTab)

/-! ### Rounded products with a radius -/

lemma prod_range' {a b : ℤ} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 33) (hb1 : -2 ^ 31 < b) (hb2 : b < 2 ^ 31) :
    -2 ^ 64 ≤ a * b ∧ a * b ≤ 2 ^ 64 := by
  constructor
  · nlinarith [mul_nonneg ha0 (show 0 ≤ b + 2 ^ 31 by linarith)]
  · nlinarith [mul_nonneg ha0 (show 0 ≤ 2 ^ 31 - b by linarith)]

lemma div30_range' {x : ℤ} (h1 : -2 ^ 64 ≤ x) (h2 : x ≤ 2 ^ 64) :
    -2 ^ 35 ≤ x / 2 ^ 30 ∧ x / 2 ^ 30 ≤ 2 ^ 35 := by
  constructor
  · have := Int.ediv_le_ediv (show (0 : ℤ) < 2 ^ 30 by norm_num) h1
    have e : (-2 ^ 64 : ℤ) / 2 ^ 30 = -2 ^ 34 := by norm_num
    rw [e] at this; linarith
  · have := Int.ediv_le_ediv (show (0 : ℤ) < 2 ^ 30 by norm_num) h2
    have e : (2 ^ 64 : ℤ) / 2 ^ 30 = 2 ^ 34 := by norm_num
    rw [e] at this; linarith

/-- `mulFl a b = ⌊a b / 2³⁰⌋` (radius `a < 2³³`, `|b| < 2³¹`). -/
lemma mulFl_spec' {a b : Int64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt < 2 ^ 33)
    (hb1 : -2 ^ 31 < b.toInt) (hb2 : b.toInt < 2 ^ 31) :
    ((mulFl a b).toInt : ℝ) ≤ (a.toInt : ℝ) * b.toInt / 2 ^ 30 ∧
      -2 ^ 35 ≤ (mulFl a b).toInt ∧ (mulFl a b).toInt ≤ 2 ^ 35 := by
  have hr := prod_range' ha0 ha1 hb1 hb2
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
      have hd := div30_range' hr.1 hr.2
      rw [toInt_neg _ (by rw [h, neg_mul_neg]; unfold T; omega), h, neg_mul_neg, neg_neg]
  rw [hv]
  refine ⟨?_, div30_range' hr.1 hr.2⟩
  have := floor_le_real (a.toInt * b.toInt) 30
  push_cast at this ⊢
  exact this

/-- `mulCe a b = ⌈a b / 2³⁰⌉` (radius `a < 2³³`, `|b| < 2³¹`). -/
lemma mulCe_spec' {a b : Int64} (ha0 : 0 ≤ a.toInt) (ha1 : a.toInt < 2 ^ 33)
    (hb1 : -2 ^ 31 < b.toInt) (hb2 : b.toInt < 2 ^ 31) :
    (a.toInt : ℝ) * b.toInt / 2 ^ 30 ≤ (mulCe a b).toInt ∧
      -2 ^ 35 ≤ (mulCe a b).toInt ∧ (mulCe a b).toInt ≤ 2 ^ 35 := by
  have hr := prod_range' ha0 ha1 hb1 hb2
  have hr' : -2 ^ 64 ≤ -(a.toInt * b.toInt) ∧ -(a.toInt * b.toInt) ≤ 2 ^ 64 := ⟨by linarith, by linarith⟩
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
      have hd := div30_range' hr'.1 hr'.2
      rw [toInt_neg _ (by rw [h]; unfold T; omega), h]
  rw [hv]
  have hd := div30_range' hr'.1 hr'.2
  refine ⟨?_, by omega, by omega⟩
  have := real_le_ceil (a.toInt * b.toInt) 30
  push_cast at this ⊢
  exact this

/-! ### `√3 b` at scale `2²⁷` -/

/-- The enclosure of `√3 b` used for the centres and the folded points. -/
theorem s3_box (b : Int64) (hb1 : -2 ^ 34 < b.toInt) (hb2 : b.toInt < 2 ^ 34) :
    ((s3lo b).toInt : ℝ) ≤ Real.sqrt 3 * b.toInt ∧ Real.sqrt 3 * b.toInt ≤ ((s3hi b).toInt : ℝ) ∧
    -2 * |b.toInt| - 1 ≤ (s3lo b).toInt ∧ (s3hi b).toInt ≤ 2 * |b.toInt| + 1 := by
  unfold s3lo s3hi
  obtain ⟨s1, s2⟩ := sqrt3_27
  have eL : S3LO27.toInt = 232471924 := rfl
  have eH : S3HI27.toInt = 232471925 := rfl
  have e27 : (27 : Int64).toInt = 27 := rfl
  have t27 : Int.toNat 27 = 27 := rfl
  have mL : (b * S3LO27).toInt = b.toInt * 232471924 := by
    rw [toInt_mul _ _ (by rw [eL]; unfold T; nlinarith) (by rw [eL]; unfold T; nlinarith), eL]
  have mH : (b * S3HI27).toInt = b.toInt * 232471925 := by
    rw [toInt_mul _ _ (by rw [eH]; unfold T; nlinarith) (by rw [eH]; unfold T; nlinarith), eH]
  have hbr1 : (-2 ^ 34 : ℝ) < b.toInt := by exact_mod_cast hb1
  have hbr2 : (b.toInt : ℝ) < 2 ^ 34 := by exact_mod_cast hb2
  by_cases h0 : (0 : Int64) ≤ b
  · rw [if_pos h0, if_pos h0]
    rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h0
    have h0' : (0 : ℝ) ≤ b.toInt := by exact_mod_cast h0
    rw [toInt_shr_lit _ 27 (by norm_num), mL,
      ceilShr_spec _ _ (by rw [mH]; unfold T; nlinarith) (by rw [e27]; norm_num) (by rw [e27]; norm_num), mH, e27, t27]
    have f1 := floor_le_real (b.toInt * 232471924) 27
    have f2 := real_le_ceil (b.toInt * 232471925) 27
    refine ⟨?_, ?_, ?_, ?_⟩
    · push_cast at f1 ⊢
      refine f1.trans ?_
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    · push_cast at f2 ⊢
      refine le_trans ?_ f2
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    · have : 0 ≤ b.toInt * 232471924 / 2 ^ 27 := Int.ediv_nonneg (by positivity) (by norm_num)
      rw [abs_of_nonneg h0]; omega
    · have : -(2 * b.toInt + 1) ≤ -(b.toInt * 232471925) / 2 ^ 27 := by
        rw [Int.le_ediv_iff_mul_le (by norm_num)]; omega
      rw [abs_of_nonneg h0]; omega
  · rw [if_neg h0, if_neg h0]
    rw [le_iff, show (0 : Int64).toInt = 0 from rfl, not_le] at h0
    have h0' : (b.toInt : ℝ) < 0 := by exact_mod_cast h0
    rw [toInt_shr_lit _ 27 (by norm_num), mH,
      ceilShr_spec _ _ (by rw [mL]; unfold T; nlinarith) (by rw [e27]; norm_num) (by rw [e27]; norm_num), mL, e27, t27]
    have f1 := floor_le_real (b.toInt * 232471925) 27
    have f2 := real_le_ceil (b.toInt * 232471924) 27
    refine ⟨?_, ?_, ?_, ?_⟩
    · push_cast at f1 ⊢
      refine f1.trans ?_
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    · push_cast at f2 ⊢
      refine le_trans ?_ f2
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    · have : 2 * b.toInt - 1 ≤ b.toInt * 232471925 / 2 ^ 27 := by
        rw [Int.le_ediv_iff_mul_le (by norm_num)]; omega
      rw [abs_of_neg h0]; omega
    · have : 0 ≤ -(b.toInt * 232471924) / 2 ^ 27 := Int.ediv_nonneg (by nlinarith) (by norm_num)
      rw [abs_of_neg h0]; omega

/-! ### The folded centre is in the sector -/

lemma sector_of_Pt {a b : ℤ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ ≤ π / 6 ∧ Pt a b = ⟨‖Pt a b‖ * Real.cos ψ, ‖Pt a b‖ * Real.sin ψ⟩ := by
  have hpi := Real.pi_pos
  have h3 := Real.sqrt_nonneg 3
  have h33 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  by_cases h0 : Pt a b = 0
  · refine ⟨0, le_refl _, by positivity, ?_⟩
    rw [h0]; apply Complex.ext <;> simp
  set z := Pt a b with hz
  have hre : 0 ≤ z.re := by rw [hz, Pt_re]; apply div_nonneg _ (by norm_num); linarith
  have him : 0 ≤ z.im := by rw [hz, Pt_im]; positivity
  refine ⟨Complex.arg z, Complex.arg_nonneg_iff.mpr him, ?_, polar_of z⟩
  -- `sin (arg z) = im / |z| ≤ 1/2`
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hsin : Real.sin (Complex.arg z) = z.im / ‖z‖ := by
    rw [Complex.sin_arg, Complex.norm_eq_abs]
  have h2 : 2 * z.im ≤ ‖z‖ := by
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring
    have hre2 : 3 * z.im ^ 2 ≤ z.re ^ 2 := by
      rw [hz, Pt_re, Pt_im]
      have : 3 * (Real.sqrt 3 * b / 2 ^ 27) ^ 2 = 9 * (b / 2 ^ 27) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, h33]; ring
      rw [this, div_pow]
      rw [div_pow]
      apply le_of_sub_nonneg
      have : ((2 * a + b : ℝ) ^ 2 / (2 ^ 27) ^ 2 - 9 * (b ^ 2 / (2 ^ 27) ^ 2)) =
          ((2 * a + b) ^ 2 - 9 * b ^ 2) / (2 ^ 27) ^ 2 := by ring
      push_cast
      rw [this]
      apply div_nonneg _ (by positivity)
      nlinarith
    nlinarith [norm_nonneg z]
  have hs : Real.sin (Complex.arg z) ≤ 1 / 2 := by
    rw [hsin, div_le_iff₀ hz0]; linarith
  have harg : Complex.arg z ≤ π / 2 := by
    have := Complex.abs_arg_le_pi_div_two_iff.mpr hre
    exact (abs_le.mp this).2
  by_contra hc
  push_neg at hc
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) harg hc
  rw [Real.sin_pi_div_six] at this
  linarith

/-! ### The piece -/

lemma piece_box {rm : Int64} {lo hi : ℤ} {t : ℝ} (hrm : 0 ≤ rm.toInt ∧ rm.toInt < 2 ^ 33)
    (h1 : -2147483648 < lo ∧ lo < 2147483648) (h2 : -2147483648 < hi ∧ hi < 2147483648)
    (hlo : (lo : ℝ) ≤ 2 ^ 30 * t) (hhi : 2 ^ 30 * t ≤ hi) :
    ((mulFl rm (toI lo)).toInt : ℝ) ≤ rm.toInt * t ∧ rm.toInt * t ≤ (mulCe rm (toI hi)).toInt ∧
      -2 ^ 35 ≤ (mulFl rm (toI lo)).toInt ∧ (mulFl rm (toI lo)).toInt ≤ 2 ^ 35 ∧
      -2 ^ 35 ≤ (mulCe rm (toI hi)).toInt ∧ (mulCe rm (toI hi)).toInt ≤ 2 ^ 35 := by
  have e1 := toI_toInt lo h1.1 h1.2
  have e2 := toI_toInt hi h2.1 h2.2
  obtain ⟨f1, f2, f3⟩ := mulFl_spec' hrm.1 hrm.2 (b := toI lo) (by rw [e1]; omega) (by rw [e1]; omega)
  obtain ⟨g1, g2, g3⟩ := mulCe_spec' hrm.1 hrm.2 (b := toI hi) (by rw [e2]; omega) (by rw [e2]; omega)
  rw [e1] at f1
  rw [e2] at g1
  have hr : (0 : ℝ) ≤ rm.toInt := by exact_mod_cast hrm.1
  refine ⟨f1.trans ?_, le_trans ?_ g1, f2, f3, g2, g3⟩
  · rw [div_le_iff₀ (by norm_num)]; nlinarith
  · rw [le_div_iff₀ (by norm_num)]; nlinarith

lemma norm_le_box {px py cx cy xl xh yl yh cyl cyh : ℝ} (h1 : xl ≤ px) (h2 : px ≤ xh) (h3 : yl ≤ py)
    (h4 : py ≤ yh) (h5 : cyl ≤ cy) (h6 : cy ≤ cyh) :
    ‖(⟨px, py⟩ : ℂ) - ⟨cx, cy⟩‖ ≤ max |xl - cx| |xh - cx| + max |yh - cyl| |cyh - yl| := by
  refine (Complex.abs_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have a1 : |px - cx| ≤ max |xl - cx| |xh - cx| := by
    rw [abs_le]; constructor
    · have := le_max_left |xl - cx| |xh - cx|; have := neg_abs_le (xl - cx); linarith
    · have := le_max_right |xl - cx| |xh - cx|; have := le_abs_self (xh - cx); linarith
  have a2 : |py - cy| ≤ max |yh - cyl| |cyh - yl| := by
    rw [abs_le]; constructor
    · have := le_max_right |yh - cyl| |cyh - yl|; have := le_abs_self (cyh - yl); linarith
    · have := le_max_left |yh - cyl| |cyh - yl|; have := le_abs_self (yh - cyl); linarith
  linarith

lemma Pt_scaled (a b : ℤ) : (2 ^ 27 : ℝ) • Pt a b = ⟨(2 * a + b : ℤ), Real.sqrt 3 * b⟩ := by
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Pt_re, Pt_im]
    push_cast; ring
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Pt_re, Pt_im]
    ring

lemma norm_smul27 (z : ℂ) : ‖(2 ^ 27 : ℝ) • z‖ = 2 ^ 27 * ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

lemma Qf_coords {a b : ℤ} (h : Qf a b ≤ 2 ^ 54) :
    -2 ^ 28 ≤ 2 * a + b ∧ 2 * a + b ≤ 2 ^ 28 ∧ -2 ^ 28 ≤ b ∧ b ≤ 2 ^ 28 ∧ -2 ^ 29 ≤ a ∧ a ≤ 2 ^ 29 := by
  unfold Qf at h
  have h1 : (2 * a + b) ^ 2 ≤ 2 ^ 56 := by nlinarith [sq_nonneg b]
  have h2 : 3 * b ^ 2 ≤ 2 ^ 56 := by nlinarith [sq_nonneg (2 * a + b)]
  have h3 : 3 * a ^ 2 ≤ 2 ^ 56 := by nlinarith [sq_nonneg (a + 2 * b)]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma sub_ok {a b : Int64} (ha1 : -2 ^ 40 ≤ a.toInt) (ha2 : a.toInt ≤ 2 ^ 40) (hb1 : -2 ^ 40 ≤ b.toInt)
    (hb2 : b.toInt ≤ 2 ^ 40) : (a - b).toInt = a.toInt - b.toInt :=
  toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)

lemma iabs_ok {a b : Int64} (ha1 : -2 ^ 40 ≤ a.toInt) (ha2 : a.toInt ≤ 2 ^ 40) (hb1 : -2 ^ 40 ≤ b.toInt)
    (hb2 : b.toInt ≤ 2 ^ 40) : (iabs (a - b)).toInt = |a.toInt - b.toInt| := by
  rw [iabs_spec _ (by rw [sub_ok ha1 ha2 hb1 hb2]; unfold T; omega), sub_ok ha1 ha2 hb1 hb2]

set_option maxHeartbeats 2000000 in
/-- The radius `pieceEps` covers the box around the centre `(ac, bc)`. -/
theorem pieceEps_spec {xl xh yl yh ac bc half rmdphi : Int64}
    (hx : -2 ^ 35 ≤ xl.toInt ∧ xl.toInt ≤ 2 ^ 35 ∧ -2 ^ 35 ≤ xh.toInt ∧ xh.toInt ≤ 2 ^ 35)
    (hy : -2 ^ 35 ≤ yl.toInt ∧ yl.toInt ≤ 2 ^ 35 ∧ -2 ^ 35 ≤ yh.toInt ∧ yh.toInt ≤ 2 ^ 35)
    (ha : -2 ^ 34 < ac.toInt ∧ ac.toInt < 2 ^ 34) (hb : -2 ^ 34 < bc.toInt ∧ bc.toInt < 2 ^ 34)
    (hh : 0 ≤ half.toInt ∧ half.toInt ≤ 2 ^ 34) (hd : 0 ≤ rmdphi.toInt ∧ rmdphi.toInt ≤ 2 ^ 34) :
    0 ≤ (pieceEps xl xh yl yh ac bc half rmdphi).toInt ∧ (pieceEps xl xh yl yh ac bc half rmdphi).toInt < 2 ^ 40 ∧
    ∀ p : ℂ, (xl.toInt : ℝ) ≤ p.re → p.re ≤ xh.toInt → (yl.toInt : ℝ) ≤ p.im → p.im ≤ yh.toInt →
      ‖p - (2 ^ 27 : ℝ) • Pt ac.toInt bc.toInt‖ + half.toInt + rmdphi.toInt + 2 ≤
        (pieceEps xl xh yl yh ac bc half rmdphi).toInt := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  unfold pieceEps
  simp only
  have e2 : (2 : Int64).toInt = 2 := rfl
  have e2a : (2 * ac).toInt = 2 * ac.toInt := by
    rw [toInt_mul _ _ (by rw [e2]; unfold T; omega) (by rw [e2]; unfold T; omega), e2]
  have ecx : (2 * ac + bc).toInt = 2 * ac.toInt + bc.toInt := by
    rw [toInt_add _ _ (by rw [e2a]; unfold T; omega) (by rw [e2a]; unfold T; omega), e2a]
  obtain ⟨cya, cyb, cyc, cyd⟩ := s3_box bc hb.1 hb.2
  generalize 2 * ac + bc = cx at ecx ⊢
  generalize s3lo bc = cyl at cya cyc ⊢
  generalize s3hi bc = cyh at cyb cyd ⊢
  have hcy : -2 ^ 36 ≤ cyl.toInt ∧ cyl.toInt ≤ 2 ^ 36 ∧ -2 ^ 36 ≤ cyh.toInt ∧ cyh.toInt ≤ 2 ^ 36 := by
    have hcl : cyl.toInt ≤ cyh.toInt := by
      have : (cyl.toInt : ℝ) ≤ cyh.toInt := cya.trans cyb
      exact_mod_cast this
    have : |bc.toInt| < 2 ^ 34 := abs_lt.mpr ⟨by omega, by omega⟩
    omega
  have hcx1 : -2 ^ 40 ≤ cx.toInt := by rw [ecx]; linarith
  have hcx2 : cx.toInt ≤ 2 ^ 40 := by rw [ecx]; linarith
  have edx1 := iabs_ok (a := xl) (b := cx) (by linarith) (by linarith) hcx1 hcx2
  have edx2 := iabs_ok (a := xh) (b := cx) (by linarith) (by linarith) hcx1 hcx2
  have edy1 := iabs_ok (a := yh) (b := cyl) (by linarith) (by linarith) (by linarith [hcy.1]) (by linarith [hcy.2.1])
  have edy2 := iabs_ok (a := cyh) (b := yl) (by linarith [hcy.2.2.1]) (by linarith [hcy.2.2.2]) (by linarith)
    (by linarith)
  have edx : (max (iabs (xl - cx)) (iabs (xh - cx))).toInt = max |xl.toInt - cx.toInt| |xh.toInt - cx.toInt| := by
    rw [max_toInt, edx1, edx2]
  have edy : (max (iabs (yh - cyl)) (iabs (cyh - yl))).toInt =
      max |yh.toInt - cyl.toInt| |cyh.toInt - yl.toInt| := by
    rw [max_toInt, edy1, edy2]
  generalize max (iabs (xl - cx)) (iabs (xh - cx)) = dx at edx ⊢
  generalize max (iabs (yh - cyl)) (iabs (cyh - yl)) = dy at edy ⊢
  have hdx : 0 ≤ dx.toInt ∧ dx.toInt ≤ 2 ^ 37 := by
    rw [edx]; constructor
    · exact le_trans (abs_nonneg _) (le_max_left _ _)
    · apply max_le <;> rw [abs_le] <;> constructor <;> linarith
  have hdy : 0 ≤ dy.toInt ∧ dy.toInt ≤ 2 ^ 38 := by
    rw [edy]; constructor
    · exact le_trans (abs_nonneg _) (le_max_left _ _)
    · apply max_le <;> rw [abs_le] <;> constructor <;> linarith [hcy.1, hcy.2.1, hcy.2.2.1, hcy.2.2.2]
  have e1 : (half + rmdphi).toInt = half.toInt + rmdphi.toInt :=
    toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
  have e3 : (half + rmdphi + dx).toInt = half.toInt + rmdphi.toInt + dx.toInt := by
    rw [toInt_add _ _ (by rw [e1]; unfold T; omega) (by rw [e1]; unfold T; omega), e1]
  have e4 : (half + rmdphi + dx + dy).toInt = half.toInt + rmdphi.toInt + dx.toInt + dy.toInt := by
    rw [toInt_add _ _ (by rw [e3]; unfold T; omega) (by rw [e3]; unfold T; omega), e3]
  have eeps : (half + rmdphi + dx + dy + 2).toInt = half.toInt + rmdphi.toInt + dx.toInt + dy.toInt + 2 := by
    rw [toInt_add _ _ (by rw [e4, e2]; unfold T; omega) (by rw [e4, e2]; unfold T; omega), e4, e2]
  rw [eeps]
  refine ⟨by omega, by omega, fun p h1 h2 h3 h4 => ?_⟩
  rw [Pt_scaled]
  have hbox := norm_le_box (px := p.re) (py := p.im) (cx := ((2 * ac.toInt + bc.toInt : ℤ) : ℝ))
    (cy := Real.sqrt 3 * bc.toInt) h1 h2 h3 h4 cya cyb
  have hdx' : max |(xl.toInt : ℝ) - ((2 * ac.toInt + bc.toInt : ℤ) : ℝ)|
      |(xh.toInt : ℝ) - ((2 * ac.toInt + bc.toInt : ℤ) : ℝ)| = dx.toInt := by
    rw [edx, ← ecx]; push_cast; rfl
  have hdy' : max |(yh.toInt : ℝ) - cyl.toInt| |(cyh.toInt : ℝ) - yl.toInt| = dy.toInt := by
    rw [edy]; push_cast; rfl
  rw [hdx', hdy'] at hbox
  have hp : (⟨p.re, p.im⟩ : ℂ) = p := rfl
  rw [hp] at hbox
  push_cast at hbox ⊢
  linarith

set_option maxHeartbeats 2000000 in
/-- **The tail of a piece**: the folded lookup bounds `K` within `eps` of the centre `(ac, bc)`. -/
theorem pieceTail_spec {g : TGeom} (hg : GeomOK g) {Tb DT PT RM : ByteArray}
    (hT : TabOK Tb (g.NI * g.NJ) (tabF g)) {W : ℕ} (hD : DilOK g Tb DT W) (hW : W ≤ 1000)
    (hWs : (Int64.ofNat W <<< g.cs).toInt = W * 8192)
    (hP : TabOK PT (983 * 512) polF) (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0))
    {eps ac bc : Int64} (ha : -2 ^ 34 < ac.toInt ∧ ac.toInt < 2 ^ 34) (hb : -2 ^ 34 < bc.toInt ∧ bc.toInt < 2 ^ 34)
    (he : 0 ≤ eps.toInt ∧ eps.toInt < 2 ^ 40)
    (hv : 0 ≤ (pieceTail g DT PT RM (Int64.ofNat W) eps ac bc).toInt) {y : ℂ}
    (hy : 2 ^ 27 * ‖y - Pt ac.toInt bc.toInt‖ ≤ eps.toInt) :
    Kfun y ≤ π * (pieceTail g DT PT RM (Int64.ofNat W) eps ac bc).toInt / 6039797760 := by
  unfold pieceTail at hv ⊢
  simp only at hv ⊢
  revert hv
  obtain ⟨σ, hσ, hσc, hQ⟩ := fold_spec ac bc ha.1 ha.2 hb.1 hb.2
  generalize foldLoopA (foldPreA ac bc) (foldPreB bc) 64 = qa at hσc hQ ⊢
  generalize foldLoopB (foldPreA ac bc) (foldPreB bc) 64 = qb at hσc hQ ⊢
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := Qf_coords hQ
  have hyq : 2 ^ 27 * ‖σ y - Pt qa.toInt qb.toInt‖ ≤ eps.toInt := by rw [← hσc, hσ.1]; exact hy
  rw [← hσ.2 y]
  generalize σ y = z at hyq ⊢
  have e2 : (2 : Int64).toInt = 2 := rfl
  have e2qa : (2 * qa).toInt = 2 * qa.toInt := by
    rw [toInt_mul _ _ (by rw [e2]; unfold T; omega) (by rw [e2]; unfold T; omega), e2]
  have eqx : (2 * qa + qb).toInt = 2 * qa.toInt + qb.toInt := by
    rw [toInt_add _ _ (by rw [e2qa]; unfold T; omega) (by rw [e2qa]; unfold T; omega), e2qa]
  obtain ⟨qya, qyb, qyc, qyd⟩ := s3_box qb (by omega) (by omega)
  have hqre : 2 ^ 27 * (Pt qa.toInt qb.toInt).re = ((2 * qa + qb).toInt : ℝ) := by
    rw [Pt_re, eqx]; push_cast; ring
  have hqim : 2 ^ 27 * (Pt qa.toInt qb.toInt).im = Real.sqrt 3 * qb.toInt := by rw [Pt_im]; ring
  have hqyb : |qb.toInt| ≤ 2 ^ 28 := abs_le.mpr ⟨q3, q4⟩
  have hqab : (0 ≤ qb ∧ qb ≤ qa) ↔ (0 ≤ qb.toInt ∧ qb.toInt ≤ qa.toInt) := by
    rw [le_iff, le_iff, show (0 : Int64).toInt = 0 from rfl]
  generalize 2 * qa + qb = qx at eqx hqre ⊢
  generalize s3lo qb = qyl at qya qyc ⊢
  generalize s3hi qb = qyh at qyb qyd ⊢
  have hqq : qyl.toInt ≤ qyh.toInt := by
    have : (qyl.toInt : ℝ) ≤ qyh.toInt := qya.trans qyb
    exact_mod_cast this
  have hqy : -2 ^ 30 < qyl.toInt ∧ qyh.toInt < 2 ^ 30 := by omega
  -- the real and imaginary parts of `z`
  have hre := Complex.abs_re_le_abs (z - Pt qa.toInt qb.toInt)
  have him := Complex.abs_im_le_abs (z - Pt qa.toInt qb.toInt)
  rw [← Complex.norm_eq_abs] at hre him
  simp only [Complex.sub_re, Complex.sub_im] at hre him
  have hzre1 : (qx.toInt : ℝ) - eps.toInt ≤ 2 ^ 27 * z.re := by
    have := (abs_le.mp hre).1; nlinarith
  have hzre2 : 2 ^ 27 * z.re ≤ (qx.toInt : ℝ) + eps.toInt := by
    have := (abs_le.mp hre).2; nlinarith
  have hzim1 : (qyl.toInt : ℝ) - eps.toInt ≤ 2 ^ 27 * z.im := by
    have := (abs_le.mp him).1; nlinarith
  have hzim2 : 2 ^ 27 * z.im ≤ (qyh.toInt : ℝ) + eps.toInt := by
    have := (abs_le.mp him).2; nlinarith
  by_cases hc1 : (0 ≤ qx && 0 ≤ qyl && isqrtHi (qx * qx + qyh * qyh) + eps < PR0) = true
  · rw [if_pos hc1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc1
    rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at c1 c2
    by_cases hc2 : (0 ≤ qb && qb ≤ qa) = true
    · rw [if_pos hc2]
      intro hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      obtain ⟨d1, d2⟩ := hqab.mp hc2
      obtain ⟨ψ, hψ0, hψ1, hψq⟩ := sector_of_Pt d1 d2
      -- the squares (for the radial bound)
      have sq1 : (qx * qx).toInt = qx.toInt ^ 2 := by
        rw [toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)]; ring
      have sq3 : (qyh * qyh).toInt = qyh.toInt ^ 2 := by
        rw [toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)]; ring
      have e22 : (qx * qx + qyh * qyh).toInt = qx.toInt ^ 2 + qyh.toInt ^ 2 := by
        rw [toInt_add _ _ (by rw [sq1, sq3]; unfold T; nlinarith) (by rw [sq1, sq3]; unfold T; nlinarith), sq1, sq3]
      have hhi := isqrtHi_spec (qx * qx + qyh * qyh) (by rw [e22]; positivity) (by rw [e22]; nlinarith)
      have hPR : (isqrtHi (qx * qx + qyh * qyh)).toInt + eps.toInt < 8052736 := by
        rw [lt_iff, toInt_add _ _ (by unfold T; omega) (by unfold T; omega),
          show PR0.toInt = 8052736 from rfl] at c3
        exact c3
      exact polarMax_spec hP hR ⟨c1, by omega⟩ c2 hqq hqy.2 he (q := Pt qa.toInt qb.toInt) hψq (norm_nonneg _)
        hψ0 hψ1 hqre (by rw [hqim]; exact qya) (by rw [hqim]; exact qyb) hPR hv hyq
    · rw [if_neg hc2]
      intro hv
      exact absurd hv (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  · rw [if_neg hc1]
    intro hv
    have hsub : (eps - Int64.ofNat W <<< g.cs).toInt = eps.toInt - W * 8192 := by
      rw [toInt_sub _ _ (by rw [hWs]; unfold T; omega) (by rw [hWs]; unfold T; omega), hWs]
    have he2 : (max 0 (eps - Int64.ofNat W <<< g.cs)).toInt = max 0 (eps.toInt - W * 8192) := by
      rw [max_toInt, hsub]; rfl
    have he2' : ((max 0 (eps - Int64.ofNat W <<< g.cs)).toInt : ℝ) ≥ eps.toInt - W * 8192 := by
      rw [he2]
      have : eps.toInt - W * 8192 ≤ max 0 (eps.toInt - W * 8192) := le_max_right _ _
      exact_mod_cast this
    refine cartMax_spec hg hT hD hW ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hqq
      ⟨by rw [he2]; exact le_max_left _ _, by rw [he2]; omega⟩ hv ?_ ?_ ?_ ?_
    · linarith
    · linarith
    · linarith
    · linarith

set_option maxHeartbeats 2000000 in
/-- **One piece.** If `pieceMax ≥ 0`, it bounds `K` (stored scale) at every point within
`half + rmdphi + 2` (scale `2²⁷`) of `rm e^{iφ_j}`. -/
theorem pieceMax_spec {g : TGeom} (hg : GeomOK g) {Tb DT PT RM : ByteArray}
    (hT : TabOK Tb (g.NI * g.NJ) (tabF g)) {W : ℕ} (hD : DilOK g Tb DT W) (hW : W ≤ 1000)
    (hWs : (Int64.ofNat W <<< g.cs).toInt = W * 8192)
    (hP : TabOK PT (983 * 512) polF) (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0))
    {rm half rmdphi : Int64} (hrm : 0 ≤ rm.toInt ∧ rm.toInt < 2 ^ 33)
    (hh : 0 ≤ half.toInt ∧ half.toInt ≤ 2 ^ 34) (hd : 0 ≤ rmdphi.toInt ∧ rmdphi.toInt ≤ 2 ^ 34)
    {j : ℕ} (hj : j ≤ 1474560) (hv : 0 ≤ (pieceMax g DT PT RM (Int64.ofNat W) rm half rmdphi j).toInt)
    {x : ℂ} (hx : ‖(2 ^ 27 : ℝ) • x - ⟨rm.toInt * Real.cos (π * j / 2949120), rm.toInt * Real.sin (π * j / 2949120)⟩‖ ≤
      half.toInt + rmdphi.toInt + 2) :
    Kfun x ≤ π * (pieceMax g DT PT RM (Int64.ofNat W) rm half rmdphi j).toInt / 6039797760 := by
  have hc := FourteenCover.TT.cosTab_has j hj
  have hsn := FourteenCover.TT.cosTab_has (1474560 - j) (by omega)
  have esin : Real.cos (π * ((1474560 - j : ℕ) : ℝ) / 2949120) = Real.sin (π * j / 2949120) := by
    rw [Nat.cast_sub hj, ← Real.cos_pi_div_two_sub]; congr 1; push_cast; ring
  rw [esin] at hsn
  unfold pieceMax at hv ⊢
  simp only at hv ⊢
  revert hv
  generalize cosTab[j]! = c at hc ⊢
  generalize cosTab[1474560 - j]! = sv at hsn ⊢
  by_cases g1 : (!(small c.lo && small c.hi && small sv.lo && small sv.hi)) = true
  · rw [if_pos g1]; intro hv
    exact absurd hv (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg g1]
  have gg : small c.lo = true ∧ small c.hi = true ∧ small sv.lo = true ∧ small sv.hi = true := by
    revert g1; cases small c.lo <;> cases small c.hi <;> cases small sv.lo <;> cases small sv.hi <;> simp
  obtain ⟨s1, s2, s3, s4⟩ := gg
  obtain ⟨xa, xb, xc, xd, xe, xf⟩ := piece_box hrm (small_spec s1) (small_spec s2) hc.1 hc.2
  obtain ⟨ya, yb, yc, yd, ye, yf⟩ := piece_box hrm (small_spec s3) (small_spec s4) hsn.1 hsn.2
  generalize mulFl rm (toI c.lo) = xl at xa xc xd ⊢
  generalize mulCe rm (toI c.hi) = xh at xb xe xf ⊢
  generalize mulFl rm (toI sv.lo) = yl at ya yc yd ⊢
  generalize mulCe rm (toI sv.hi) = yh at yb ye yf ⊢
  generalize pieceCentre xl xh yl yh = ab
  obtain ⟨ac, bc⟩ := ab
  simp only
  by_cases g2 : (!(inB ac 17179869184 && inB bc 17179869184)) = true
  · rw [if_pos g2]; intro hv
    exact absurd hv (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg g2]
  intro hv
  have g2' : inB ac 17179869184 = true ∧ inB bc 17179869184 = true := by
    revert g2; cases inB ac 17179869184 <;> cases inB bc 17179869184 <;> simp
  have hB : (17179869184 : Int64).toInt = 17179869184 := rfl
  obtain ⟨ha1, ha2⟩ := inB_spec g2'.1 (by rw [hB]; norm_num) (by rw [hB]; unfold T; norm_num)
  obtain ⟨hb1, hb2⟩ := inB_spec g2'.2 (by rw [hB]; norm_num) (by rw [hB]; unfold T; norm_num)
  rw [hB] at ha1 ha2 hb1 hb2
  obtain ⟨he1, he2, hcov⟩ := pieceEps_spec ⟨xc, xd, xe, xf⟩ ⟨yc, yd, ye, yf⟩ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hh hd
  refine pieceTail_spec hg hT hD hW hWs hP hR ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ⟨he1, he2⟩ hv ?_
  -- the distance from `x` to the centre
  have h1 := hcov ⟨rm.toInt * Real.cos (π * j / 2949120), rm.toInt * Real.sin (π * j / 2949120)⟩ xa xb ya yb
  have htri := norm_sub_le_norm_sub_add_norm_sub ((2 ^ 27 : ℝ) • x)
    (⟨rm.toInt * Real.cos (π * j / 2949120), rm.toInt * Real.sin (π * j / 2949120)⟩ : ℂ)
    ((2 ^ 27 : ℝ) • Pt ac.toInt bc.toInt)
  rw [← smul_sub, norm_smul27] at htri
  linarith

end FourteenCover
