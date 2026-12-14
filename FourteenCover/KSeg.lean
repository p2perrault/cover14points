import FourteenCover.KLam

/-!
# The integral of the integrand of `K` over one segment (`segC`) and over the circle (`kcellRaw`)

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

/-! ### Lines at integer points -/

lemma ceilShr18 (a : Int64) (h : -T < a.toInt) : (a.toInt : ℝ) / 2 ^ 18 ≤ (ceilShr a 18).toInt := by
  rw [ceilShr_spec a 18 h (by rw [lt 18 (by unfold T; norm_num)]; norm_num)
    (by rw [lt 18 (by unfold T; norm_num)]; norm_num), lt 18 (by unfold T; norm_num), Int.toNat_natCast]
  exact real_le_ceil a.toInt 18

lemma ceilShr18_le (a : Int64) (h : -T < a.toInt) (h2 : a.toInt < 2 ^ 52) : (ceilShr a 18).toInt ≤ 2 ^ 34 := by
  rw [ceilShr_spec a 18 h (by rw [lt 18 (by unfold T; norm_num)]; norm_num)
    (by rw [lt 18 (by unfold T; norm_num)]; norm_num), lt 18 (by unfold T; norm_num), Int.toNat_natCast]
  have : -(2 ^ 52 : ℤ) / 2 ^ 18 ≤ (-a.toInt) / 2 ^ 18 := Int.ediv_le_ediv (by norm_num) (by linarith)
  norm_num at this ⊢
  omega

/-- The value of a line at an integer point dominates the real line, and is small. -/
lemma val_spec {l : LnI} (hl : LineOK l) {m t : Int64} (hm : |m.toInt - t.toInt| ≤ 1048576) :
    l.R m.toInt t.toInt ≤ ((l.val m t).toInt : ℝ) ∧ -2 ^ 35 < (l.val m t).toInt ∧ (l.val m t).toInt < 2 ^ 35 := by
  obtain ⟨⟨hA1, hA2⟩, ⟨hl1, hl2⟩, ⟨hh1, hh2⟩, _⟩ := hl
  rw [abs_le] at hm
  unfold LnI.val LnI.R
  by_cases ht : t < m
  · rw [if_pos ht]
    rw [lt_iff] at ht
    have hmt : (m - t).toInt = m.toInt - t.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
    have hp1 : |l.qlo.toInt * (m.toInt - t.toInt)| ≤ 2147483648 * 1048576 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
    rw [abs_le] at hp1
    have hq : (l.qlo * (m - t)).toInt = l.qlo.toInt * (m.toInt - t.toInt) := by
      rw [toInt_mul _ _ (by rw [hmt]; unfold T; omega) (by rw [hmt]; unfold T; omega), hmt]
    have hc := ceilShr18 (l.qlo * (m - t)) (by rw [hq]; unfold T; omega)
    have hc2 := ceilShr18_le (l.qlo * (m - t)) (by rw [hq]; unfold T; omega) (by rw [hq]; omega)
    have hc3 : -(2 ^ 34) < (ceilShr (l.qlo * (m - t)) 18).toInt := by
      have : ((l.qlo * (m - t)).toInt : ℝ) / 2 ^ 18 > -(2 ^ 34) := by
        rw [hq, gt_iff_lt, lt_div_iff₀ (by norm_num)]; push_cast
        have : (-(2147483648 * 1048576) : ℝ) ≤ (l.qlo.toInt : ℝ) * (m.toInt - t.toInt) := by exact_mod_cast hp1.1
        linarith
      have := lt_of_lt_of_le this hc
      exact_mod_cast this
    have ev : (l.A + ceilShr (l.qlo * (m - t)) 18).toInt = l.A.toInt + (ceilShr (l.qlo * (m - t)) 18).toInt :=
      toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
    rw [ev]
    have htm : (t.toInt : ℝ) < m.toInt := by exact_mod_cast ht
    rw [if_pos htm]
    rw [hq] at hc
    push_cast at hc ⊢
    refine ⟨by linarith, by omega, by omega⟩
  · rw [if_neg ht]
    rw [lt_iff, not_lt] at ht
    have hmt : (t - m).toInt = t.toInt - m.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
    have hp1 : |l.qhi.toInt * (t.toInt - m.toInt)| ≤ 2147483648 * 1048576 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
    rw [abs_le] at hp1
    have hq : (l.qhi * (t - m)).toInt = l.qhi.toInt * (t.toInt - m.toInt) := by
      rw [toInt_mul _ _ (by rw [hmt]; unfold T; omega) (by rw [hmt]; unfold T; omega), hmt]
    have hc := ceilShr18 (l.qhi * (t - m)) (by rw [hq]; unfold T; omega)
    have hc2 := ceilShr18_le (l.qhi * (t - m)) (by rw [hq]; unfold T; omega) (by rw [hq]; omega)
    have hc3 : -(2 ^ 34) < (ceilShr (l.qhi * (t - m)) 18).toInt := by
      have : ((l.qhi * (t - m)).toInt : ℝ) / 2 ^ 18 > -(2 ^ 34) := by
        rw [hq, gt_iff_lt, lt_div_iff₀ (by norm_num)]; push_cast
        have : (-(2147483648 * 1048576) : ℝ) ≤ (l.qhi.toInt : ℝ) * (t.toInt - m.toInt) := by exact_mod_cast hp1.1
        linarith
      have := lt_of_lt_of_le this hc
      exact_mod_cast this
    have ev : (l.A + ceilShr (l.qhi * (t - m)) 18).toInt = l.A.toInt + (ceilShr (l.qhi * (t - m)) 18).toInt :=
      toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
    rw [ev]
    have htm : ¬ ((t.toInt : ℝ) < m.toInt) := by
      have : (m.toInt : ℝ) ≤ t.toInt := by exact_mod_cast ht
      linarith
    rw [if_neg htm]
    rw [hq] at hc
    push_cast at hc ⊢
    refine ⟨by linarith, by omega, by omega⟩

/-- A convex kinked line is below its chords. -/
lemma line_le_chord {l : LnI} (hl : LineOK l) (m : ℤ) {t0 t1 τ : ℝ} (h01 : t0 < t1) (h0 : t0 ≤ τ)
    (h1 : τ ≤ t1) : l.R m τ ≤ chord t0 t1 (l.R m t0) (l.R m t1) τ := by
  have hcvx := hl.cvx
  -- the two affine pieces
  set f1 : ℝ → ℝ := fun s => (l.A.toInt : ℝ) + l.qlo.toInt * (m - s) / 2 ^ 18 with hf1
  set f2 : ℝ → ℝ := fun s => (l.A.toInt : ℝ) + l.qhi.toInt * (s - m) / 2 ^ 18 with hf2
  have hR : ∀ s, l.R m s = max (f1 s) (f2 s) := by
    intro s
    unfold LnI.R
    have hc : (0 : ℝ) ≤ l.qlo.toInt + l.qhi.toInt := by exact_mod_cast hcvx
    split_ifs with hs
    · rw [max_eq_left]
      simp only [hf1, hf2]
      have : (l.qhi.toInt : ℝ) * (s - m) ≤ l.qlo.toInt * (m - s) := by nlinarith
      linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 18)]
    · rw [max_eq_right]
      simp only [hf1, hf2]
      push_neg at hs
      have : (l.qlo.toInt : ℝ) * (m - s) ≤ l.qhi.toInt * (s - m) := by nlinarith
      linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2 ^ 18)]
  have aff1 : ∀ s, f1 s = ((l.A.toInt : ℝ) + l.qlo.toInt * m / 2 ^ 18) + (-(l.qlo.toInt : ℝ) / 2 ^ 18) * s := by
    intro s; simp only [hf1]; ring
  have aff2 : ∀ s, f2 s = ((l.A.toInt : ℝ) - l.qhi.toInt * m / 2 ^ 18) + ((l.qhi.toInt : ℝ) / 2 ^ 18) * s := by
    intro s; simp only [hf2]; ring
  rw [hR τ, hR t0, hR t1]
  apply max_le
  · rw [aff1 τ, affine_eq_chord h01, ← aff1 t0, ← aff1 t1]
    exact chord_mono h01 h0 h1 (le_max_left _ _) (le_max_left _ _)
  · rw [aff2 τ, affine_eq_chord h01, ← aff2 t0, ← aff2 t1]
    exact chord_mono h01 h0 h1 (le_max_right _ _) (le_max_right _ _)

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

/-- The value chosen for a line at an end of `[t0, t1]` by `envE`. -/
def xval (l : LnI) (p m t0 t1 : Int64) (left : Bool) : Int64 :=
  if (l.capP && decide (2 * p < l.val m t0 + l.val m t1)) = true then p
  else if left then l.val m t0 else l.val m t1

/-- `envE` is the maximum of the accumulator and the chosen values. -/
lemma envE_spec (ls : Array LnI) (p m t0 t1 : Int64) (left : Bool) (B : ℤ)
    (hB : ∀ j (hj : j < ls.size), (xval ls[j] p m t0 t1 left).toInt ≤ B) :
    ∀ n i (acc : Int64), ls.size - i = n →
      acc.toInt ≤ (envE ls p m t0 t1 left i acc).toInt ∧
      (∀ j (hj : j < ls.size), i ≤ j → (xval ls[j] p m t0 t1 left).toInt ≤ (envE ls p m t0 t1 left i acc).toInt) ∧
      (envE ls p m t0 t1 left i acc).toInt ≤ max acc.toInt B
  | 0, i, acc, hn => by
    have hi : ¬ i < ls.size := by omega
    unfold envE
    rw [dif_neg hi]
    exact ⟨le_refl _, fun j hj hij => absurd hj (by omega), le_max_left _ _⟩
  | n + 1, i, acc, hn => by
    have hi : i < ls.size := by omega
    unfold envE
    rw [dif_pos hi]
    dsimp only
    have ih := envE_spec ls p m t0 t1 left B hB n (i + 1)
      (max acc (if (ls[i].capP && decide (2 * p < ls[i].val m t0 + ls[i].val m t1)) = true then p
        else if left then ls[i].val m t0 else ls[i].val m t1)) (by omega)
    have hx : (if (ls[i].capP && decide (2 * p < ls[i].val m t0 + ls[i].val m t1)) = true then p
        else if left then ls[i].val m t0 else ls[i].val m t1) = xval ls[i] p m t0 t1 left := rfl
    rw [hx] at ih
    rw [hx]
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [max_toInt] at ih1 ih3
    refine ⟨le_trans (le_max_left _ _) ih1, fun j hj hij => ?_, ?_⟩
    · rcases Nat.lt_or_ge i j with h | h
      · exact ih2 j hj (by omega)
      · have : j = i := by omega
        subst this
        exact le_trans (le_max_right _ _) ih1
    · refine ih3.trans (max_le (max_le (le_max_left _ _) ?_) (le_max_right _ _))
      exact (hB i hi).trans (le_max_right _ _)

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

/-- The sub-interval ends of `integ4`. -/
def T0 (u v : Int64) (t : ℕ) : Int64 := u + (((v - u) * Int64.ofNat t) >>> 2)
def T1 (u v : Int64) (t : ℕ) : Int64 := u + (((v - u) * (Int64.ofNat t + 1)) >>> 2)

/-- One term of `integ4`. -/
def I4 (p m u v : Int64) (ls : Array LnI) (t : ℕ) : Int64 :=
  (T1 u v t - T0 u v t) * (envE ls p m (T0 u v t) (T1 u v t) true 0 0 + envE ls p m (T0 u v t) (T1 u v t) false 0 0)

lemma integ4_unfold (p m u v : Int64) (ls : Array LnI) :
    integ4 p m u v ls 0 0 = 0 + I4 p m u v ls 0 + I4 p m u v ls 1 + I4 p m u v ls 2 + I4 p m u v ls 3 := by
  rw [integ4, if_pos (by norm_num)]
  rw [integ4, if_pos (by norm_num)]
  rw [integ4, if_pos (by norm_num)]
  rw [integ4, if_pos (by norm_num)]
  rw [integ4, if_neg (by norm_num)]
  rfl

lemma T_spec (u v : Int64) (huv : u.toInt ≤ v.toInt) (h1 : v.toInt - u.toInt ≤ 1048576)
    (hu0 : -2 ^ 40 ≤ u.toInt) (hv1 : v.toInt ≤ 2 ^ 40) (t : ℕ) (ht : t < 4) :
    (T0 u v t).toInt = u.toInt + (v.toInt - u.toInt) * t / 4 ∧
    (T1 u v t).toInt = u.toInt + (v.toInt - u.toInt) * (t + 1) / 4 := by
  have evu : (v - u).toInt = v.toInt - u.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
  have et : (Int64.ofNat t).toInt = t := toInt_ofNat t (by unfold T; omega)
  have o : (1 : Int64).toInt = 1 := rfl
  have et1 : (Int64.ofNat t + 1).toInt = t + 1 := by
    rw [toInt_add _ _ (by rw [et, o]; unfold T; omega) (by rw [et, o]; unfold T; omega), et, o]
  have hp0 : 0 ≤ (v.toInt - u.toInt) * t := mul_nonneg (by omega) (by positivity)
  have hp1 : (v.toInt - u.toInt) * t ≤ 1048576 * 4 := mul_le_mul h1 (by omega) (by positivity) (by norm_num)
  have hq0 : 0 ≤ (v.toInt - u.toInt) * (t + 1) := mul_nonneg (by omega) (by positivity)
  have hq1 : (v.toInt - u.toInt) * (t + 1) ≤ 1048576 * 4 := mul_le_mul h1 (by omega) (by positivity) (by norm_num)
  have em0 : ((v - u) * Int64.ofNat t).toInt = (v.toInt - u.toInt) * t := by
    rw [toInt_mul _ _ (by rw [evu, et]; unfold T; omega) (by rw [evu, et]; unfold T; omega), evu, et]
  have em1 : ((v - u) * (Int64.ofNat t + 1)).toInt = (v.toInt - u.toInt) * (t + 1) := by
    rw [toInt_mul _ _ (by rw [evu, et1]; unfold T; omega) (by rw [evu, et1]; unfold T; omega), evu, et1]
  have es0 : (((v - u) * Int64.ofNat t) >>> 2).toInt = (v.toInt - u.toInt) * t / 4 := by
    rw [toInt_shr_lit _ 2 (by norm_num), em0]; norm_num
  have es1 : (((v - u) * (Int64.ofNat t + 1)) >>> 2).toInt = (v.toInt - u.toInt) * (t + 1) / 4 := by
    rw [toInt_shr_lit _ 2 (by norm_num), em1]; norm_num
  have hd0 : (v.toInt - u.toInt) * t / 4 ≤ 1048576 := by omega
  have hd1 : (v.toInt - u.toInt) * (t + 1) / 4 ≤ 1048576 := by omega
  have hd0' : 0 ≤ (v.toInt - u.toInt) * t / 4 := by omega
  have hd1' : 0 ≤ (v.toInt - u.toInt) * (t + 1) / 4 := by omega
  unfold T0 T1
  constructor
  · rw [toInt_add _ _ (by rw [es0]; unfold T; omega) (by rw [es0]; unfold T; omega), es0]
  · rw [toInt_add _ _ (by rw [es1]; unfold T; omega) (by rw [es1]; unfold T; omega), es1]

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

/-- The covered set of a term. -/
lemma cov_shift {l : LamI} {x : ℂ} {q : ℤ × ℤ} (hl : LamValid l x q) (hc : l.hasCov = true) :
    (l.ca - FG).toInt = l.ca.toInt - 1509949440 ∧ (l.cb - FG).toInt = l.cb.toInt - 1509949440 := by
  obtain ⟨r1, r2, r3, r4⟩ := hl.covr hc
  exact ⟨by rw [toInt_sub _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v],
    by rw [toInt_sub _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]⟩

lemma cov_zero {l : LamI} {x : ℂ} {q : ℤ × ℤ} (hl : LamValid l x q) (hc : l.hasCov = true) {τ : ℝ}
    (h : ((l.ca.toInt : ℝ) ≤ τ ∧ τ ≤ l.cb.toInt) ∨
      ((l.ca.toInt : ℝ) - 1509949440 ≤ τ ∧ τ ≤ l.cb.toInt - 1509949440)) :
    KIntegrand (x, angR τ) = 0 := by
  rcases h with h | h
  · exact hl.cov hc τ 0 (by simpa using h.1) (by simpa using h.2)
  · exact hl.cov hc τ 1 (by push_cast; linarith) (by push_cast; linarith)

/-- `covFull`: a covered arc contains the segment. -/
lemma covFull_spec {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q) {sa sb : Int64} :
    ∀ n i, L.size - i = n → covFull L sa sb i = true →
      ∀ τ : ℝ, (sa.toInt : ℝ) ≤ τ → τ ≤ sb.toInt → KIntegrand (x, angR τ) = 0
  | 0, i, hn, h => by
    unfold covFull at h
    rw [dif_neg (by omega)] at h
    exact absurd h (by simp)
  | n + 1, i, hn, h => by
    have hi : i < L.size := by omega
    unfold covFull at h
    rw [dif_pos hi] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · intro τ h0 h1
      obtain ⟨q, hl⟩ := hV L[i] (Array.getElem_mem hi)
      obtain ⟨hc, h⟩ := h
      obtain ⟨e1, e2⟩ := cov_shift hl hc
      apply cov_zero hl hc
      rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [le_iff] at h2 h3
        left
        constructor
        · exact le_trans (by exact_mod_cast h2) h0
        · exact le_trans h1 (by exact_mod_cast h3)
      · rw [le_iff, e1] at h2
        rw [le_iff, e2] at h3
        right
        constructor
        · have : ((L[i].ca.toInt - 1509949440 : ℤ) : ℝ) ≤ sa.toInt := by exact_mod_cast h2
          push_cast at this; linarith
        · have : (sb.toInt : ℝ) ≤ ((L[i].cb.toInt - 1509949440 : ℤ) : ℝ) := by exact_mod_cast h3
          push_cast at this; linarith
    · exact covFull_spec hV n (i + 1) (by omega) h

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

lemma min_toInt (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = min a.toInt b.toInt
  split_ifs with h
  · rw [le_iff] at h; rw [min_eq_left h]
  · rw [le_iff, not_le] at h; rw [min_eq_right h.le]

/-- The invariant of `covU`. -/
def UInv (x : ℂ) (sa u : Int64) : Prop :=
  sa.toInt ≤ u.toInt ∧ u.toInt < 2 ^ 40 ∧ ∀ τ : ℝ, (sa.toInt : ℝ) ≤ τ → τ < u.toInt → KIntegrand (x, angR τ) = 0

lemma UInv_step {x : ℂ} {sa u : Int64} (hu : UInv x sa u) {lo hi : Int64}
    (hcov : ∀ τ : ℝ, (lo.toInt : ℝ) ≤ τ → τ ≤ hi.toInt → KIntegrand (x, angR τ) = 0)
    (hlo : lo.toInt ≤ sa.toInt) (hhi : hi.toInt < 2 ^ 40) : UInv x sa (max u hi) := by
  obtain ⟨h0, h1, h2⟩ := hu
  refine ⟨by rw [max_toInt]; exact le_max_of_le_left h0, by rw [max_toInt]; exact max_lt h1 hhi, ?_⟩
  intro τ hτ0 hτ1
  rw [max_toInt] at hτ1
  rcases lt_or_le τ u.toInt with hh | hh
  · exact h2 τ hτ0 hh
  · have : τ < hi.toInt := by
      rcases le_total u.toInt hi.toInt with h3 | h3
      · rw [max_eq_right h3] at hτ1; exact_mod_cast hτ1
      · rw [max_eq_left h3] at hτ1; push_cast at hτ1; linarith
    exact hcov τ (le_trans (by exact_mod_cast hlo) hτ0) this.le

lemma covU_spec {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q) {sa sb : Int64} :
    ∀ n i (u : Int64), L.size - i = n → UInv x sa u → UInv x sa (covU L sa sb i u)
  | 0, i, u, hn, h => by
    unfold covU; rw [dif_neg (by omega)]; exact h
  | n + 1, i, u, hn, h => by
    have hi : i < L.size := by omega
    unfold covU
    rw [dif_pos hi]
    dsimp only
    apply covU_spec hV n (i + 1) _ (by omega)
    obtain ⟨q, hl⟩ := hV L[i] (Array.getElem_mem hi)
    have h1 : UInv x sa (if (L[i].hasCov && decide (L[i].ca ≤ sa) && decide (sa < L[i].cb)) = true
        then max u L[i].cb else u) := by
      split_ifs with c
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨⟨hc, c1⟩, c2⟩ := c
        rw [le_iff] at c1
        obtain ⟨_, _, _, r4⟩ := hl.covr hc
        exact UInv_step h (fun τ h0 h1 => cov_zero hl hc (Or.inl ⟨h0, h1⟩)) c1 r4
      · exact h
    generalize (if (L[i].hasCov && decide (L[i].ca ≤ sa) && decide (sa < L[i].cb)) = true
        then max u L[i].cb else u) = u1 at h1 ⊢
    split_ifs with c
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨⟨hc, c1⟩, c2⟩ := c
      obtain ⟨e1, e2⟩ := cov_shift hl hc
      rw [le_iff, e1] at c1
      obtain ⟨_, _, _, r4⟩ := hl.covr hc
      refine UInv_step h1 (fun τ h0 h1' => cov_zero hl hc (Or.inr ⟨?_, ?_⟩)) (by rw [e1]; exact c1) (by rw [e2]; omega)
      · rw [e1] at h0; push_cast at h0; linarith
      · rw [e2] at h1'; push_cast at h1'; linarith
    · exact h1

/-- The invariant of `covV`. -/
def VInv (x : ℂ) (sb v : Int64) : Prop :=
  v.toInt ≤ sb.toInt ∧ -2 ^ 41 < v.toInt ∧ ∀ τ : ℝ, (v.toInt : ℝ) < τ → τ ≤ sb.toInt → KIntegrand (x, angR τ) = 0

lemma VInv_step {x : ℂ} {sb v : Int64} (hv : VInv x sb v) {lo hi : Int64}
    (hcov : ∀ τ : ℝ, (lo.toInt : ℝ) ≤ τ → τ ≤ hi.toInt → KIntegrand (x, angR τ) = 0)
    (hhi : sb.toInt ≤ hi.toInt) (hlo : -2 ^ 41 < lo.toInt) : VInv x sb (min v lo) := by
  obtain ⟨h0, h1, h2⟩ := hv
  refine ⟨by rw [min_toInt]; exact min_le_of_left_le h0, by rw [min_toInt]; exact lt_min h1 hlo, ?_⟩
  intro τ hτ0 hτ1
  rw [min_toInt] at hτ0
  rcases lt_or_le (v.toInt : ℝ) τ with hh | hh
  · exact h2 τ hh hτ1
  · have : (lo.toInt : ℝ) < τ := by
      rcases le_total v.toInt lo.toInt with h3 | h3
      · rw [min_eq_left h3] at hτ0; push_cast at hτ0
        have : ((v.toInt : ℤ) : ℝ) ≤ lo.toInt := by exact_mod_cast h3
        linarith
      · rw [min_eq_right h3] at hτ0; exact_mod_cast hτ0
    exact hcov τ this.le (le_trans hτ1 (by exact_mod_cast hhi))

lemma covV_spec {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q) {sa sb : Int64} :
    ∀ n i (v : Int64), L.size - i = n → VInv x sb v → VInv x sb (covV L sa sb i v)
  | 0, i, v, hn, h => by
    unfold covV; rw [dif_neg (by omega)]; exact h
  | n + 1, i, v, hn, h => by
    have hi : i < L.size := by omega
    unfold covV
    rw [dif_pos hi]
    dsimp only
    apply covV_spec hV n (i + 1) _ (by omega)
    obtain ⟨q, hl⟩ := hV L[i] (Array.getElem_mem hi)
    have h1 : VInv x sb (if (L[i].hasCov && decide (L[i].ca < sb) && decide (sb ≤ L[i].cb)) = true
        then min v L[i].ca else v) := by
      split_ifs with c
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨⟨hc, c1⟩, c2⟩ := c
        rw [le_iff] at c2
        obtain ⟨r1, _, _, _⟩ := hl.covr hc
        exact VInv_step h (fun τ h0 h1 => cov_zero hl hc (Or.inl ⟨h0, h1⟩)) c2 (by omega)
      · exact h
    generalize (if (L[i].hasCov && decide (L[i].ca < sb) && decide (sb ≤ L[i].cb)) = true
        then min v L[i].ca else v) = v1 at h1 ⊢
    split_ifs with c
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      obtain ⟨⟨hc, c1⟩, c2⟩ := c
      obtain ⟨e1, e2⟩ := cov_shift hl hc
      rw [le_iff, e2] at c2
      obtain ⟨r1, _, _, _⟩ := hl.covr hc
      refine VInv_step h1 (fun τ h0 h1' => cov_zero hl hc (Or.inr ⟨?_, ?_⟩)) (by rw [e2]; exact c2) (by rw [e1]; omega)
      · rw [e1] at h0; push_cast at h0; linarith
      · rw [e2] at h1'; push_cast at h1'; linarith
    · exact h1

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open scoped Real

/-- The lines of `actLines`. -/
lemma actLines_spec (L : Array LamI) (p m sa sb : Int64) :
    ∀ n i (ls : Array LnI), L.size - i = n →
      (∀ ln ∈ actLines L p m sa sb i ls, ln ∈ ls ∨ ∃ j, ∃ hj : j < L.size, i ≤ j ∧
        (L[j].hasWin && meetsSeg L[j] sa sb) = true ∧ lamLn p m L[j] = some ln) ∧
      (∀ ln ∈ ls, ln ∈ actLines L p m sa sb i ls) ∧
      (∀ j, ∀ hj : j < L.size, i ≤ j → (L[j].hasWin && meetsSeg L[j] sa sb) = true →
        ∀ ln, lamLn p m L[j] = some ln → ln ∈ actLines L p m sa sb i ls)
  | 0, i, ls, hn => by
    unfold actLines; rw [dif_neg (by omega)]
    exact ⟨fun ln h => Or.inl h, fun ln h => h, fun j hj hij => absurd hj (by omega)⟩
  | n + 1, i, ls, hn => by
    have hi : i < L.size := by omega
    unfold actLines
    rw [dif_pos hi]
    dsimp only
    set ls' := (if (L[i].hasWin && meetsSeg L[i] sa sb) = true then
      (match lamLn p m L[i] with | some ln => ls.push ln | none => ls) else ls) with hls'
    obtain ⟨ih1, ih2, ih3⟩ := actLines_spec L p m sa sb n (i + 1) ls' (by omega)
    have hsub : ∀ ln ∈ ls, ln ∈ ls' := by
      intro ln h
      rw [hls']
      split_ifs
      · cases lamLn p m L[i] with
        | none => exact h
        | some a => exact Array.mem_push_of_mem _ h
      · exact h
    refine ⟨fun ln h => ?_, fun ln h => ih2 ln (hsub ln h), fun j hj hij hw ln hl => ?_⟩
    · rcases ih1 ln h with h' | ⟨j, hj, hij, hw, hl⟩
      · rw [hls'] at h'
        split_ifs at h' with hc
        · cases hlam : lamLn p m L[i] with
          | none => rw [hlam] at h'; exact Or.inl h'
          | some a =>
            rw [hlam] at h'
            rcases Array.mem_push.mp h' with h'' | h''
            · exact Or.inl h''
            · subst h''; exact Or.inr ⟨i, hi, le_refl _, hc, hlam⟩
        · exact Or.inl h'
      · exact Or.inr ⟨j, hj, by omega, hw, hl⟩
    · rcases Nat.lt_or_ge i j with h | h
      · exact ih3 j hj (by omega) hw ln hl
      · have hji : j = i := by omega
        subst hji
        apply ih2
        rw [hls', if_pos hw, hl]
        exact Array.mem_push_self

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

lemma sa_toInt {k : ℕ} (hk : k < 1440) : (Int64.ofNat k * BW).toInt = k * 1048576 := by
  have e1 : (Int64.ofNat k).toInt = k := toInt_ofNat k (by unfold T; omega)
  have e2 : BW.toInt = 1048576 := lt _ (by unfold T; norm_num)
  rw [toInt_mul _ _ (by rw [e1, e2]; unfold T; omega) (by rw [e1, e2]; unfold T; omega), e1, e2]

lemma sb_toInt {k : ℕ} (hk : k < 1440) : (Int64.ofNat k * BW + BW).toInt = k * 1048576 + 1048576 := by
  have e2 : BW.toInt = 1048576 := lt _ (by unfold T; norm_num)
  rw [toInt_add _ _ (by rw [sa_toInt hk, e2]; unfold T; omega) (by rw [sa_toInt hk, e2]; unfold T; omega),
    sa_toInt hk, e2]

lemma m_toInt {k : ℕ} (hk : k < 1440) : (Int64.ofNat k * BW + HBW).toInt = k * 1048576 + 524288 := by
  have e2 : HBW.toInt = 524288 := lt _ (by unfold T; norm_num)
  rw [toInt_add _ _ (by rw [sa_toInt hk, e2]; unfold T; omega) (by rw [sa_toInt hk, e2]; unfold T; omega),
    sa_toInt hk, e2]

/-- Outside the window on the segment. -/
lemma win_seg {l : LamI} {x : ℂ} {q : ℤ × ℤ} (hl : LamValid l x q) {k : ℕ} (hk : k < 1440)
    (hms : meetsSeg l (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) = false) {τ : ℝ}
    (h0 : (k : ℝ) * 1048576 < τ) (h1 : τ < (k : ℝ) * 1048576 + 1048576)
    (hin : 0 < inner2 (dir (angR τ)) (x + latticePt q.1 q.2)) :
    price (angR τ) + 1 / 2 - tval (x + latticePt q.1 q.2) (angR τ) ^ 2 / 2 ≤ 0 := by
  unfold meetsSeg at hms
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hms
  obtain ⟨⟨halw, hw⟩, hG⟩ := hms
  have hw0 := hl.w0nn halw
  rw [le_iff, sb_toInt hk] at hw
  rw [le_iff, sa_toInt hk] at hw
  have esa : (Int64.ofNat k * BW + FG).toInt = k * 1048576 + 1509949440 := by
    rw [toInt_add _ _ (by rw [sa_toInt hk, FG_v]; unfold T; omega) (by rw [sa_toInt hk, FG_v]; unfold T; omega),
      sa_toInt hk, FG_v]
  rw [le_iff, esa] at hG
  apply hl.win halw τ _ hin
  intro j hj
  obtain ⟨hj0, hj1⟩ := hj
  have hkR : (k : ℝ) ≤ 1439 := by exact_mod_cast (by omega : k ≤ 1439)
  rcases lt_trichotomy j 0 with hjn | hj0' | hjp
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    have : (0 : ℝ) ≤ l.w0.toInt := by exact_mod_cast hw0
    clear hin hl
    linarith
  · subst hj0'
    simp only [Int.cast_zero, zero_mul, add_zero] at hj0 hj1
    rcases hw with hw | hw
    · apply hw
      have : (l.w0.toInt : ℝ) < (k : ℝ) * 1048576 + 1048576 := by linarith
      have : l.w0.toInt < (k : ℤ) * 1048576 + 1048576 := by exact_mod_cast this
      omega
    · apply hw
      have : (k : ℝ) * 1048576 < l.w1.toInt := by linarith
      have : (k : ℤ) * 1048576 < l.w1.toInt := by exact_mod_cast this
      omega
  · have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have : (l.w1.toInt : ℝ) < (k : ℝ) * 1048576 + 1509949440 := by
      have : l.w1.toInt < (k : ℤ) * 1048576 + 1509949440 := by omega
      exact_mod_cast this
    clear hin hl
    linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord)
open FourteenCover.C (cdiv)
open scoped Real

lemma capArr_spec {k : ℕ} (hk : k < 1440) :
    (∀ cl ∈ capArr k, LineOK cl ∧ ∀ τ : ℝ, (k : ℝ) * 1048576 < τ → τ < ((k : ℝ) + 1) * 1048576 →
      2 ^ 30 * (price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2) ≤ cl.R ((k : ℤ) * 1048576 + 524288) τ) ∧
    (capArr k = #[] → ∀ τ : ℝ, (k : ℝ) * 1048576 < τ → τ < ((k : ℝ) + 1) * 1048576 →
      price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2 ≤ 0) := by
  have e : capArr k = capArrOf capLn[k]! := rfl
  rw [e, capLn_get hk]
  obtain ⟨hn, hs⟩ := capLnF_spec hk
  generalize capLnF k = o at hn hs
  cases o with
  | none => exact ⟨fun cl hcl => absurd hcl (by simp [capArrOf]), fun _ => hn rfl⟩
  | some cl =>
    refine ⟨fun c hc => ?_, fun he => absurd he (by simp [capArrOf])⟩
    simp only [capArrOf, Array.mem_toArray, List.mem_singleton] at hc
    subst hc
    exact hs c rfl

lemma capArr_ne {k : ℕ} (hk : k < 1440) (he : capArr k ≠ #[]) : ∃ cl, cl ∈ capArr k := by
  have e : capArr k = capArrOf capLn[k]! := rfl
  rw [e] at he ⊢
  generalize capLn[k]! = o at he ⊢
  cases o with
  | none => exact absurd rfl he
  | some c => exact ⟨c, by simp [capArrOf]⟩

lemma prI_seg {k : ℕ} : (prI[(segInfo k).bin]!).toInt = prc (segInfo k).bin :=
  prI_get _ (segInfo_bin_lt k)

set_option maxHeartbeats 2000000 in
/-- **Pointwise bound** of the integrand on a segment by the lines of the segment. -/
theorem KI_le_lines {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q)
    {k : ℕ} (hk : k < 1440) {τ : ℝ} (h0 : (k : ℝ) * 1048576 < τ) (h1 : τ < (k : ℝ) * 1048576 + 1048576)
    {Hval : ℝ} (hH0 : 0 ≤ Hval)
    (hHl : ∀ ln ∈ actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k),
      min (ln.R ((k : ℤ) * 1048576 + 524288) τ) (prc (segInfo k).bin : ℝ) ≤ Hval) :
    2 ^ 30 * KIntegrand (x, angR τ) ≤ Hval := by
  have hb := segInfo_bin_lt k
  obtain ⟨hp0, hp1, hp2⟩ := prc_bounds _ hb
  have hP := (price_seg hk h0 (by linarith)).1
  have hpr : 2 ^ 30 * price (angR τ) ≤ (prc (segInfo k).bin : ℝ) := by rw [hP]; exact hp2
  have hpos := FourteenCover.price_nonneg (angR τ)
  obtain ⟨hA1, hA2, hA3⟩ := actLines_spec L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW)
    (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) L.size 0 (capArr k) (by omega)
  have em := m_toInt hk
  suffices hs : KIntegrand (x, angR τ) ≤ Hval / 2 ^ 30 by
    rw [le_div_iff₀ (by norm_num)] at hs; linarith
  apply KI_le_of (by positivity)
  · -- the cap
    obtain ⟨hc1, hc2⟩ := capArr_spec hk
    by_cases he : capArr k = #[]
    · exact (hc2 he τ h0 (by linarith)).trans (by positivity)
    · obtain ⟨cl, hcl⟩ := capArr_ne hk he
      obtain ⟨_, hb2⟩ := hc1 cl hcl
      have h3 := hb2 τ h0 (by linarith)
      have h4 := hHl cl (hA2 cl hcl)
      rw [le_div_iff₀' (by norm_num)]
      have hcap : price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2 ≤ price (angR τ) := by
        have h1' : 1 ≤ hexR (angR τ) := FourteenCover.hexR_ge_one _
        have : 1 ≤ hexR (angR τ) ^ 2 := one_le_pow₀ h1'
        linarith
      generalize price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2 = cp at h3 hcap ⊢
      generalize (prc (segInfo k).bin : ℝ) = P at hpr h4
      generalize cl.R ((k : ℤ) * 1048576 + 524288) τ = Rv at h3 h4
      rcases le_total Rv P with h5 | h5
      · rw [min_eq_left h5] at h4; linarith
      · rw [min_eq_right h5] at h4; linarith
  · -- the lattice terms
    intro q hin ht1 ht2
    rcases hC q with hirr | ⟨l, hl, hlv⟩
    · exact (hirr _ hin).trans (by positivity)
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hl
    by_cases hms : (L[j].hasWin && meetsSeg L[j] (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW)) = true
    · have hspec := lamLn_spec (p := prI[(segInfo k).bin]!) (m := Int64.ofNat k * BW + HBW)
        (by rw [prI_seg]; exact hp0) (by rw [prI_seg]; omega) (by rw [em]; omega) (by rw [em]; omega) hlv.arg
      cases hlam : lamLn (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) L[j] with
      | none =>
        have := hspec.1 hlam τ (by rw [em]; push_cast; linarith) (by rw [em]; push_cast; linarith) hin
          (by rw [prI_seg]; exact hpr)
        exact this.trans (by positivity)
      | some ln =>
        obtain ⟨_, hbound⟩ := hspec.2 ln hlam
        have h3 := hbound τ (by rw [em]; push_cast; linarith) (by rw [em]; push_cast; linarith) hin ht1
          (by rw [prI_seg]; exact hpr)
        rw [em] at h3
        have h4 := hHl ln (hA3 j hj (Nat.zero_le _) hms ln hlam)
        have hlt := term_lt_price ht1
        rw [le_div_iff₀' (by norm_num)]
        push_cast at h3
        generalize price (angR τ) + 1 / 2 - tval (x + latticePt q.1 q.2) (angR τ) ^ 2 / 2 = tv at h3 hlt ⊢
        generalize (prc (segInfo k).bin : ℝ) = P at hpr h4
        generalize ln.R ((k : ℤ) * 1048576 + 524288) τ = Rv at h3 h4
        rcases le_total Rv P with h5 | h5
        · rw [min_eq_left h5] at h4; linarith
        · rw [min_eq_right h5] at h4; linarith
    · have hw : L[j].hasWin = true := hlv.hw
      rw [hw, Bool.true_and] at hms
      simp only [Bool.not_eq_true] at hms
      exact (win_seg hlv hk hms h0 h1 hin).trans (by positivity)

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

lemma intervalIntegrable_KIang (x : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun τ => KIntegrand (x, angR τ)) volume a b := by
  have hm : Measurable angR := by unfold angR; fun_prop
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
  · exact (measurable_KIntegrand.comp (measurable_const.prod_mk hm)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun τ => by
      simpa [Real.norm_eq_abs] using KIntegrand_le_price' x (angR τ)

/-- An integral of a function `≤ 0` off two points. -/
lemma integral_nonpos_off {f : ℝ → ℝ} {a b c1 c2 : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ τ, a < τ → τ < b → τ ≠ c1 → τ ≠ c2 → f τ ≤ 0) : ∫ τ in a..b, f τ ≤ 0 := by
  have : ∫ τ in a..b, f τ ≤ ∫ τ in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hab hf intervalIntegrable_const
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b ∧ t ≠ c1 ∧ t ≠ c2 := by
      have h1 : ∀ c : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := fun c => by rw [ae_iff]; simp
      filter_upwards [h1 a, h1 b, h1 c1, h1 c2] with t ht1 ht2 ht3 ht4 using ⟨ht1, ht2, ht3, ht4⟩
    filter_upwards [hn] with t ht hti
    exact h t (lt_of_le_of_ne hti.1 (Ne.symm ht.1)) (lt_of_le_of_ne hti.2 ht.2.1) ht.2.2.1 ht.2.2.2
  simpa using this

/-- The lines of a segment are well formed. -/
lemma lines_ok {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q) {k : ℕ} (hk : k < 1440) :
    ∀ ln ∈ actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k), LineOK ln := by
  intro ln hln
  have hb := segInfo_bin_lt k
  obtain ⟨hp0, hp1, _⟩ := prc_bounds _ hb
  have em := m_toInt hk
  obtain ⟨hA1, _, _⟩ := actLines_spec L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW)
    (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) L.size 0 (capArr k) (by omega)
  rcases hA1 ln hln with h | ⟨j, hj, _, _, hl⟩
  · exact ((capArr_spec hk).1 ln h).1
  · obtain ⟨q, hlv⟩ := hV L[j] (Array.getElem_mem hj)
    exact ((lamLn_spec (p := prI[(segInfo k).bin]!) (m := Int64.ofNat k * BW + HBW)
      (by rw [prI_seg]; exact hp0) (by rw [prI_seg]; omega) (by rw [em]; omega) (by rw [em]; omega)
      hlv.arg).2 ln hl).1

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

lemma chord_const (a b p t : ℝ) (hab : a < b) : chord a b p p t = p := by
  unfold chord
  have : b - a ≠ 0 := by linarith
  field_simp; ring

lemma chord_scale (a b e0 e1 c t : ℝ) (hc : 0 < c) : chord a b e0 e1 t / c = chord a b (e0 / c) (e1 / c) t := by
  unfold chord; field_simp; ring

lemma xval_le {l : LnI} (hl : LineOK l) {p m t0 t1 : Int64} (hp1 : p.toInt ≤ 2 ^ 35)
    (hmt0 : |m.toInt - t0.toInt| ≤ 1048576) (hmt1 : |m.toInt - t1.toInt| ≤ 1048576) (left : Bool) :
    (xval l p m t0 t1 left).toInt ≤ 2 ^ 35 := by
  obtain ⟨_, _, v0⟩ := val_spec hl hmt0
  obtain ⟨_, _, v1⟩ := val_spec hl hmt1
  unfold xval
  split_ifs <;> omega

lemma xval_cases (l : LnI) (p m t0 t1 : Int64) :
    (xval l p m t0 t1 true = p ∧ xval l p m t0 t1 false = p) ∨
    (xval l p m t0 t1 true = l.val m t0 ∧ xval l p m t0 t1 false = l.val m t1) := by
  unfold xval
  by_cases hc : (l.capP && decide (2 * p < l.val m t0 + l.val m t1)) = true
  · left; rw [if_pos hc, if_pos hc]; exact ⟨rfl, rfl⟩
  · right; rw [if_neg hc, if_neg hc]; exact ⟨rfl, rfl⟩

lemma mt_bound {k : ℕ} {m t : Int64} (em : m.toInt = (k : ℤ) * 1048576 + 524288)
    (h0 : (k : ℤ) * 1048576 ≤ t.toInt) (h1 : t.toInt ≤ (k : ℤ) * 1048576 + 1048576) :
    |m.toInt - t.toInt| ≤ 1048576 := by
  rw [em, abs_le]; constructor <;> omega

set_option maxHeartbeats 2000000 in
/-- **The bound over one sub-interval** `[t0, t1]` of a segment. -/
theorem sub_bound {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q)
    {k : ℕ} (hk : k < 1440) {t0 t1 : Int64} (h0 : (k : ℤ) * 1048576 ≤ t0.toInt) (h01 : t0.toInt ≤ t1.toInt)
    (h1 : t1.toInt ≤ (k : ℤ) * 1048576 + 1048576) :
    0 ≤ (envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 true 0 0).toInt ∧
    (envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 true 0 0).toInt ≤ 2 ^ 35 ∧
    0 ≤ (envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 false 0 0).toInt ∧
    (envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 false 0 0).toInt ≤ 2 ^ 35 ∧
    ∫ τ in (t0.toInt : ℝ)..t1.toInt, KIntegrand (x, angR τ) ≤
      ((t1.toInt - t0.toInt : ℤ) : ℝ) *
        ((envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
          (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 true 0 0).toInt +
         (envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
          (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) t0 t1 false 0 0).toInt
          : ℤ) / 2 ^ 31 := by
  have hb := segInfo_bin_lt k
  obtain ⟨hp0, hp1, _⟩ := prc_bounds _ hb
  have hpI := @prI_seg k
  have em := m_toInt hk
  have hok := lines_ok hV hk
  have hKI := fun τ h0 h1 Hval hH0 hHl => KI_le_lines hV hC hk (τ := τ) h0 h1 (Hval := Hval) hH0 hHl
  generalize actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
    (Int64.ofNat k * BW + BW) 0 (capArr k) = ls at hok hKI ⊢
  generalize prI[(segInfo k).bin]! = p at hpI hKI ⊢
  generalize Int64.ofNat k * BW + HBW = m at em hKI ⊢
  rw [← hpI] at hp0 hp1 hKI
  -- bounds of the chosen values
  have hmt0 := mt_bound em h0 (by linarith)
  have hmt1 := mt_bound em (by linarith) h1
  have hp35 : p.toInt ≤ 2 ^ 35 := by linarith
  have hxB : ∀ left, ∀ j (hj : j < ls.size), (xval ls[j] p m t0 t1 left).toInt ≤ 2 ^ 35 :=
    fun left j hj => xval_le (hok ls[j] (Array.getElem_mem hj)) hp35 hmt0 hmt1 left
  obtain ⟨e0a, e0b, e0c⟩ := envE_spec ls p m t0 t1 true (2 ^ 35) (hxB true) ls.size 0 0 (by omega)
  obtain ⟨e1a, e1b, e1c⟩ := envE_spec ls p m t0 t1 false (2 ^ 35) (hxB false) ls.size 0 0 (by omega)
  have z : (0 : Int64).toInt = 0 := rfl
  rw [z] at e0a e0c e1a e1c
  generalize envE ls p m t0 t1 true 0 0 = E0 at e0a e0b e0c ⊢
  generalize envE ls p m t0 t1 false 0 0 = E1 at e1a e1b e1c ⊢
  refine ⟨e0a, by simpa using e0c, e1a, by simpa using e1c, ?_⟩
  rcases eq_or_lt_of_le h01 with heq | hlt
  · rw [heq]; simp
  have hlt' : (t0.toInt : ℝ) < t1.toInt := by exact_mod_cast hlt
  have hE0 : (0 : ℝ) ≤ E0.toInt := by exact_mod_cast e0a
  have hE1 : (0 : ℝ) ≤ E1.toInt := by exact_mod_cast e1a
  have key := integral_le_chord (f := fun τ => KIntegrand (x, angR τ)) (e0 := (E0.toInt : ℝ) / 2 ^ 30)
    (e1 := (E1.toInt : ℝ) / 2 ^ 30) hlt' (intervalIntegrable_KIang x _ _) ?_
  · push_cast
    have e : ((t1.toInt : ℝ) - t0.toInt) * ((E0.toInt : ℝ) / 2 ^ 30 + (E1.toInt : ℝ) / 2 ^ 30) / 2 =
        ((t1.toInt : ℝ) - t0.toInt) * ((E0.toInt : ℝ) + E1.toInt) / 2 ^ 31 := by ring
    rw [e] at key
    exact key
  intro τ hτ
  have hτ0 : (k : ℝ) * 1048576 < τ := by
    have : ((k : ℤ) * 1048576 : ℝ) ≤ t0.toInt := by exact_mod_cast h0
    push_cast at this; linarith [hτ.1]
  have hτ1 : τ < (k : ℝ) * 1048576 + 1048576 := by
    have : (t1.toInt : ℝ) ≤ ((k : ℤ) * 1048576 + 1048576 : ℤ) := by exact_mod_cast h1
    push_cast at this; linarith [hτ.2]
  rw [← chord_scale _ _ _ _ _ _ (by norm_num), le_div_iff₀ (by norm_num), mul_comm]
  apply hKI τ hτ0 hτ1 _ (chord_nonneg hlt' hτ.1.le hτ.2.le hE0 hE1)
  intro ln hln
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hln
  have hl := hok ls[j] hln
  have hx0 := e0b j hj (Nat.zero_le _)
  have hx1 := e1b j hj (Nat.zero_le _)
  obtain ⟨v0R, _, _⟩ := val_spec hl hmt0
  obtain ⟨v1R, _, _⟩ := val_spec hl hmt1
  rw [em] at v0R v1R
  rcases xval_cases ls[j] p m t0 t1 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rw [hc1] at hx0
    rw [hc2] at hx1
    have hp0' : (p.toInt : ℝ) ≤ E0.toInt := by exact_mod_cast hx0
    have hp1' : (p.toInt : ℝ) ≤ E1.toInt := by exact_mod_cast hx1
    refine le_trans (min_le_right _ _) ?_
    have hcc := chord_const (t0.toInt : ℝ) t1.toInt (p.toInt : ℝ) τ hlt'
    have := chord_mono hlt' hτ.1.le hτ.2.le hp0' hp1'
    linarith
  · rw [hc1] at hx0
    rw [hc2] at hx1
    have hv0 : (((ls[j].val m t0).toInt : ℤ) : ℝ) ≤ E0.toInt := by exact_mod_cast hx0
    have hv1 : (((ls[j].val m t1).toInt : ℤ) : ℝ) ≤ E1.toInt := by exact_mod_cast hx1
    refine le_trans (min_le_left _ _) ?_
    refine le_trans (line_le_chord hl _ hlt' hτ.1.le hτ.2.le) ?_
    refine le_trans (chord_mono hlt' hτ.1.le hτ.2.le v0R v1R) ?_
    exact chord_mono hlt' hτ.1.le hτ.2.le hv0 hv1

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

/-- Four adjacent sub-intervals. -/
lemma integral_four {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (a0 a1 a2 a3 a4 : ℝ) :
    ∫ τ in a0..a4, f τ = (∫ τ in a0..a1, f τ) + (∫ τ in a1..a2, f τ) + (∫ τ in a2..a3, f τ) +
      ∫ τ in a3..a4, f τ := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hf a0 a1) (hf a1 a2),
    intervalIntegral.integral_add_adjacent_intervals (hf a0 a2) (hf a2 a3),
    intervalIntegral.integral_add_adjacent_intervals (hf a0 a3) (hf a3 a4)]

lemma integral_three {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (a0 a1 a2 a3 : ℝ) :
    ∫ τ in a0..a3, f τ = (∫ τ in a0..a1, f τ) + (∫ τ in a1..a2, f τ) + ∫ τ in a2..a3, f τ := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hf a0 a1) (hf a1 a2),
    intervalIntegral.integral_add_adjacent_intervals (hf a0 a2) (hf a2 a3)]

/-- The price bound of the integrand on a segment. -/
lemma KI_le_p {x : ℂ} {k : ℕ} (hk : k < 1440) {τ : ℝ} (h0 : (k : ℝ) * 1048576 < τ)
    (h1 : τ < (k : ℝ) * 1048576 + 1048576) :
    KIntegrand (x, angR τ) ≤ ((prI[(segInfo k).bin]!).toInt : ℝ) / 2 ^ 30 := by
  rw [prI_seg]
  obtain ⟨_, _, hp2⟩ := prc_bounds _ (segInfo_bin_lt k)
  have hP := (price_seg hk h0 (by linarith)).1
  refine (KIntegrand_le_price _).trans ?_
  simp only
  rw [hP, le_div_iff₀ (by norm_num)]
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

set_option maxHeartbeats 2000000 in
/-- The facts of one term of `integ4`. -/
lemma sub_facts {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q)
    {k : ℕ} (hk : k < 1440) {u v : Int64} (hu0 : (k : ℤ) * 1048576 ≤ u.toInt) (huv : u.toInt ≤ v.toInt)
    (hv1 : v.toInt ≤ (k : ℤ) * 1048576 + 1048576) (t : ℕ) (ht : t < 4) :
    (T0 u v t).toInt = u.toInt + (v.toInt - u.toInt) * t / 4 ∧
    (T1 u v t).toInt = u.toInt + (v.toInt - u.toInt) * (t + 1) / 4 ∧
    0 ≤ (I4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
      (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) t).toInt ∧
    (I4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
      (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) t).toInt ≤ 2 ^ 56 ∧
    ∫ τ in ((T0 u v t).toInt : ℝ)..(T1 u v t).toInt, KIntegrand (x, angR τ) ≤
      ((I4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
        (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) t).toInt : ℝ) /
        2 ^ 31 := by
  obtain ⟨e0, e1⟩ := T_spec u v huv (by linarith) (by nlinarith) (by nlinarith) t ht
  have hd0 : 0 ≤ (v.toInt - u.toInt) * t / 4 := Int.ediv_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have hd1 : (v.toInt - u.toInt) * t / 4 ≤ (v.toInt - u.toInt) * (t + 1) / 4 :=
    Int.ediv_le_ediv (by norm_num) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hd2 : (v.toInt - u.toInt) * (t + 1) / 4 ≤ v.toInt - u.toInt := by
    have h4 : (v.toInt - u.toInt) * (t + 1) ≤ (v.toInt - u.toInt) * 4 :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 4) h4
    rwa [Int.mul_ediv_cancel _ (by norm_num)] at this
  have hT0 : (k : ℤ) * 1048576 ≤ (T0 u v t).toInt := by rw [e0]; linarith
  have hT01 : (T0 u v t).toInt ≤ (T1 u v t).toInt := by rw [e0, e1]; linarith
  have hT1 : (T1 u v t).toInt ≤ (k : ℤ) * 1048576 + 1048576 := by rw [e1]; linarith
  obtain ⟨a0, a1, b0, b1, hint⟩ := sub_bound hV hC hk hT0 hT01 hT1
  refine ⟨e0, e1, ?_⟩
  unfold I4
  generalize envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
    (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW)
    (T0 u v t) (T1 u v t) true 0 0 = E0 at a0 a1 hint ⊢
  generalize envE (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
    (Int64.ofNat k * BW + BW) 0 (capArr k)) (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW)
    (T0 u v t) (T1 u v t) false 0 0 = E1 at b0 b1 hint ⊢
  generalize T0 u v t = A0 at hT0 hT01 hint ⊢
  generalize T1 u v t = A1 at hT1 hT01 hint ⊢
  have es : (A1 - A0).toInt = A1.toInt - A0.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
  have ee : (E0 + E1).toInt = E0.toInt + E1.toInt := toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
  have hw : A1.toInt - A0.toInt ≤ 1048576 := by omega
  have hp0 : 0 ≤ (A1.toInt - A0.toInt) * (E0.toInt + E1.toInt) := mul_nonneg (by omega) (by omega)
  have hp1 : (A1.toInt - A0.toInt) * (E0.toInt + E1.toInt) ≤ 1048576 * 2 ^ 36 :=
    mul_le_mul hw (by omega) (by omega) (by norm_num)
  have em : ((A1 - A0) * (E0 + E1)).toInt = (A1.toInt - A0.toInt) * (E0.toInt + E1.toInt) := by
    rw [toInt_mul _ _ (by rw [es, ee]; unfold T; omega) (by rw [es, ee]; unfold T; omega), es, ee]
  rw [em]
  refine ⟨hp0, by linarith, ?_⟩
  push_cast at hint ⊢
  exact hint

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

set_option maxHeartbeats 4000000 in
/-- The main case of a segment. -/
theorem seg_main {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q)
    {k : ℕ} (hk : k < 1440) {u v : Int64} (hu : UInv x (Int64.ofNat k * BW) u)
    (hv : VInv x (Int64.ofNat k * BW + BW) v) (huv : u.toInt < v.toInt) :
    0 ≤ (min (integ4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
      (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) 0 0)
      (2 * BW * prI[(segInfo k).bin]!)).toInt ∧
    (min (integ4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
      (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) 0 0)
      (2 * BW * prI[(segInfo k).bin]!)).toInt ≤ 2 ^ 52 ∧
    ∫ τ in ((k : ℝ) * 1048576)..((k : ℝ) * 1048576 + 1048576), KIntegrand (x, angR τ) ≤
      ((min (integ4 (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) u v (actLines L (prI[(segInfo k).bin]!)
        (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (capArr k)) 0 0)
        (2 * BW * prI[(segInfo k).bin]!)).toInt : ℝ) / 2 ^ 31 := by
  have esa := sa_toInt hk
  have esb := sb_toInt hk
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hv0, hv1, hv2⟩ := hv
  rw [esa] at hu0 hu2
  rw [esb] at hv0 hv2
  -- the four terms
  obtain ⟨t00, t01, i0a, i0b, j0⟩ := sub_facts hV hC hk hu0 huv.le hv0 0 (by norm_num)
  obtain ⟨t10, t11, i1a, i1b, j1⟩ := sub_facts hV hC hk hu0 huv.le hv0 1 (by norm_num)
  obtain ⟨t20, t21, i2a, i2b, j2⟩ := sub_facts hV hC hk hu0 huv.le hv0 2 (by norm_num)
  obtain ⟨t30, t31, i3a, i3b, j3⟩ := sub_facts hV hC hk hu0 huv.le hv0 3 (by norm_num)
  have hpI := @prI_seg k
  obtain ⟨hp0, hp1, _⟩ := prc_bounds _ (segInfo_bin_lt k)
  have hKp := fun τ h0 h1 => @KI_le_p x k hk τ h0 h1
  rw [integ4_unfold]
  generalize actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
    (Int64.ofNat k * BW + BW) 0 (capArr k) = ls at i0a i0b j0 i1a i1b j1 i2a i2b j2 i3a i3b j3 ⊢
  generalize prI[(segInfo k).bin]! = p at hpI hKp i0a i0b j0 i1a i1b j1 i2a i2b j2 i3a i3b j3 ⊢
  rw [← hpI] at hp0 hp1
  generalize I4 p (Int64.ofNat k * BW + HBW) u v ls 0 = c0 at i0a i0b j0 ⊢
  generalize I4 p (Int64.ofNat k * BW + HBW) u v ls 1 = c1 at i1a i1b j1 ⊢
  generalize I4 p (Int64.ofNat k * BW + HBW) u v ls 2 = c2 at i2a i2b j2 ⊢
  generalize I4 p (Int64.ofNat k * BW + HBW) u v ls 3 = c3 at i3a i3b j3 ⊢
  -- the value of `integ4`
  have z : (0 : Int64).toInt = 0 := rfl
  have s1 : (0 + c0).toInt = c0.toInt := by
    rw [toInt_add _ _ (by rw [z]; unfold T; omega) (by rw [z]; unfold T; omega), z]; ring
  have s2 : (0 + c0 + c1).toInt = c0.toInt + c1.toInt := by
    rw [toInt_add _ _ (by rw [s1]; unfold T; omega) (by rw [s1]; unfold T; omega), s1]
  have s3 : (0 + c0 + c1 + c2).toInt = c0.toInt + c1.toInt + c2.toInt := by
    rw [toInt_add _ _ (by rw [s2]; unfold T; omega) (by rw [s2]; unfold T; omega), s2]
  have s4 : (0 + c0 + c1 + c2 + c3).toInt = c0.toInt + c1.toInt + c2.toInt + c3.toInt := by
    rw [toInt_add _ _ (by rw [s3]; unfold T; omega) (by rw [s3]; unfold T; omega), s3]
  have eBW : BW.toInt = 1048576 := lt _ (by unfold T; norm_num)
  have eB : (2 * BW).toInt = 2097152 := by
    rw [toInt_mul _ _ (by rw [lt 2 (by unfold T; norm_num), eBW]; unfold T; norm_num)
      (by rw [lt 2 (by unfold T; norm_num), eBW]; unfold T; norm_num), lt 2 (by unfold T; norm_num), eBW]
    norm_num
  have ebp : (2 * BW * p).toInt = 2097152 * p.toInt := by
    rw [toInt_mul _ _ (by rw [eB]; unfold T; omega) (by rw [eB]; unfold T; omega), eB]
  rw [min_toInt, s4, ebp]
  refine ⟨le_min (by omega) (by omega), (min_le_right _ _).trans (by omega), ?_⟩
  -- the integral
  have hf := intervalIntegrable_KIang x
  have hsau : ((k : ℝ) * 1048576) ≤ (u.toInt : ℝ) := by exact_mod_cast hu0
  have hvsb : (v.toInt : ℝ) ≤ (k : ℝ) * 1048576 + 1048576 := by exact_mod_cast hv0
  have huvR : (u.toInt : ℝ) < v.toInt := by exact_mod_cast huv
  rw [integral_three hf _ (u.toInt : ℝ) (v.toInt : ℝ)]
  have hA : ∫ τ in ((k : ℝ) * 1048576)..(u.toInt : ℝ), KIntegrand (x, angR τ) ≤ 0 :=
    integral_nonpos_off hsau (hf _ _) (c1 := 0) (c2 := 0)
      (fun τ h0 h1 _ _ => (hu2 τ (by push_cast; linarith) h1).le)
  have hB : ∫ τ in (v.toInt : ℝ)..((k : ℝ) * 1048576 + 1048576), KIntegrand (x, angR τ) ≤ 0 :=
    integral_nonpos_off hvsb (hf _ _) (c1 := 0) (c2 := 0)
      (fun τ h0 h1 _ _ => (hv2 τ h0 (by push_cast; linarith)).le)
  -- the middle part: four sub-intervals
  have h4 : ∫ τ in (u.toInt : ℝ)..(v.toInt : ℝ), KIntegrand (x, angR τ) ≤
      ((c0.toInt + c1.toInt + c2.toInt + c3.toInt : ℤ) : ℝ) / 2 ^ 31 := by
    have e0 : ((T0 u v 0).toInt : ℝ) = u.toInt := by rw [t00]; simp
    have e1 : ((T1 u v 0).toInt : ℝ) = (T0 u v 1).toInt := by rw [t01, t10]; push_cast; ring_nf
    have e2 : ((T1 u v 1).toInt : ℝ) = (T0 u v 2).toInt := by rw [t11, t20]; push_cast; ring_nf
    have e3 : ((T1 u v 2).toInt : ℝ) = (T0 u v 3).toInt := by rw [t21, t30]; push_cast; ring_nf
    have e4 : ((T1 u v 3).toInt : ℝ) = v.toInt := by
      rw [t31]
      have : (v.toInt - u.toInt) * ((3 : ℕ) + 1 : ℤ) / 4 = v.toInt - u.toInt := by
        rw [show ((3 : ℕ) + 1 : ℤ) = 4 by norm_num, Int.mul_ediv_cancel _ (by norm_num)]
      rw [this]; push_cast; ring
    have key := add_le_add (add_le_add (add_le_add j0 j1) j2) j3
    rw [e1, e2, e3] at key
    rw [← integral_four hf, e0, e4] at key
    push_cast
    linarith
  -- the price bound of the middle part
  have h5 : ∫ τ in (u.toInt : ℝ)..(v.toInt : ℝ), KIntegrand (x, angR τ) ≤
      ((2097152 * p.toInt : ℤ) : ℝ) / 2 ^ 31 := by
    have key := integral_le_chord (f := fun τ => KIntegrand (x, angR τ)) (e0 := (p.toInt : ℝ) / 2 ^ 30)
      (e1 := (p.toInt : ℝ) / 2 ^ 30) huvR (hf _ _) (fun τ hτ => by
        rw [chord_const _ _ _ _ huvR]
        exact hKp τ (by linarith [hτ.1]) (by linarith [hτ.2]))
    have hw : (v.toInt : ℝ) - u.toInt ≤ 1048576 := by linarith
    have hp0' : (0 : ℝ) ≤ p.toInt := by exact_mod_cast hp0
    push_cast
    have h6 : ((v.toInt : ℝ) - u.toInt) * p.toInt ≤ 1048576 * p.toInt := mul_le_mul_of_nonneg_right hw hp0'
    have e7 : ((v.toInt : ℝ) - u.toInt) * ((p.toInt : ℝ) / 2 ^ 30 + (p.toInt : ℝ) / 2 ^ 30) / 2 =
        ((v.toInt : ℝ) - u.toInt) * p.toInt / 2 ^ 30 := by ring
    have e8 : 2097152 * (p.toInt : ℝ) / 2 ^ 31 = 1048576 * p.toInt / 2 ^ 30 := by ring
    rw [e7] at key
    rw [e8]
    have : ((v.toInt : ℝ) - u.toInt) * p.toInt / 2 ^ 30 ≤ 1048576 * p.toInt / 2 ^ 30 :=
      div_le_div_of_nonneg_right h6 (by norm_num)
    linarith
  have h7 := le_min h4 h5
  rw [min_div_div_right (by norm_num)] at h7
  push_cast at h7 ⊢
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

set_option maxHeartbeats 4000000 in
/-- **The bound of one segment.** -/
theorem segC_spec {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q) {k : ℕ} (hk : k < 1440) :
    0 ≤ (segC L k).toInt ∧ (segC L k).toInt ≤ 2 ^ 52 ∧
    ∫ τ in ((k : ℝ) * 1048576)..((k : ℝ) * 1048576 + 1048576), KIntegrand (x, angR τ) ≤
      ((segC L k).toInt : ℝ) / 2 ^ 31 := by
  have esa := sa_toInt hk
  have esb := sb_toInt hk
  have hf := intervalIntegrable_KIang x
  have hab : (k : ℝ) * 1048576 ≤ (k : ℝ) * 1048576 + 1048576 := by linarith
  have z : (0 : Int64).toInt = 0 := rfl
  unfold segC
  dsimp only
  by_cases hcf : covFull L (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 = true
  · rw [if_pos hcf, z]
    refine ⟨le_refl _, by norm_num, ?_⟩
    simp only [Int.cast_zero, zero_div]
    exact integral_nonpos_off hab (hf _ _) (c1 := 0) (c2 := 0) (fun τ h0 h1 _ _ =>
      (covFull_spec hV L.size 0 (by omega) hcf τ (by rw [esa]; push_cast; linarith)
        (by rw [esb]; push_cast; linarith)).le)
  rw [if_neg hcf]
  have hu := covU_spec hV (sb := Int64.ofNat k * BW + BW) L.size 0 (Int64.ofNat k * BW) (by omega)
    ⟨le_refl _, by rw [esa]; omega, fun τ h0 h1 => absurd (lt_of_le_of_lt h0 h1) (lt_irrefl _)⟩
  have hv := covV_spec hV (sa := Int64.ofNat k * BW) L.size 0 (Int64.ofNat k * BW + BW) (by omega)
    ⟨le_refl _, by rw [esb]; omega, fun τ h0 h1 => absurd (lt_of_lt_of_le h0 h1) (lt_irrefl _)⟩
  generalize covU L (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (Int64.ofNat k * BW) = u at hu ⊢
  generalize covV L (Int64.ofNat k * BW) (Int64.ofNat k * BW + BW) 0 (Int64.ofNat k * BW + BW) = v at hv ⊢
  by_cases hvu : v ≤ u
  · rw [if_pos hvu, z]
    refine ⟨le_refl _, by norm_num, ?_⟩
    simp only [Int.cast_zero, zero_div]
    rw [le_iff] at hvu
    obtain ⟨_, _, hu2⟩ := hu
    obtain ⟨_, _, hv2⟩ := hv
    refine integral_nonpos_off hab (hf _ _) (c1 := u.toInt) (c2 := u.toInt) (fun τ h0 h1 hne _ => ?_)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hu2 τ (by rw [esa]; push_cast; linarith) h).le
    · have : (v.toInt : ℝ) ≤ u.toInt := by exact_mod_cast hvu
      exact (hv2 τ (by linarith) (by rw [esb]; push_cast; linarith)).le
  rw [if_neg hvu]
  rw [le_iff, not_le] at hvu
  by_cases hemp : (actLines L (prI[(segInfo k).bin]!) (Int64.ofNat k * BW + HBW) (Int64.ofNat k * BW)
      (Int64.ofNat k * BW + BW) 0 (capArr k)).isEmpty = true
  · rw [if_pos hemp, z]
    refine ⟨le_refl _, by norm_num, ?_⟩
    simp only [Int.cast_zero, zero_div]
    refine integral_nonpos_off hab (hf _ _) (c1 := 0) (c2 := 0) (fun τ h0 h1 _ _ => ?_)
    have h := KI_le_lines hV hC hk h0 h1 (Hval := 0) (le_refl _) (fun ln hln => by
      obtain ⟨j, hj, _⟩ := Array.getElem_of_mem hln
      have hs := hemp
      unfold Array.isEmpty at hs
      simp only [decide_eq_true_eq] at hs
      omega)
    linarith
  rw [if_neg hemp]
  exact seg_main hV hC hk hu hv hvu

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  KI_le_of chord chord_mono chord_nonneg affine_eq_chord integral_le_chord measurable_KIntegrand
  KIntegrand_le_price' KIntegrand_nonneg KIntegrand_le_price Kfun setIntegral_Ico_eq_interval)
open FourteenCover.C (cdiv)
open scoped Real
open MeasureTheory Set

/-- `sumSeg` accumulates the segment bounds. -/
lemma sumSeg_spec (L : Array LamI) (hS : ∀ k < 1440, 0 ≤ (segC L k).toInt ∧ (segC L k).toInt ≤ 2 ^ 52) :
    ∀ (n k : ℕ) (acc : Int64), 1440 - k = n → k ≤ 1440 → 0 ≤ acc.toInt → acc.toInt ≤ (k : ℤ) * 2 ^ 52 →
      (sumSeg L k acc).toInt = acc.toInt + ∑ j ∈ Finset.Ico k 1440, (segC L j).toInt
  | 0, k, acc, hn, hk, _, _ => by
    have : k = 1440 := by omega
    subst this
    unfold sumSeg; rw [if_neg (by norm_num)]; simp
  | n + 1, k, acc, hn, hk, ha0, ha1 => by
    have hk' : k < 1440 := by omega
    unfold sumSeg
    rw [if_pos hk']
    obtain ⟨s0, s1⟩ := hS k hk'
    have hk2 : (k : ℤ) ≤ 1439 := by omega
    have hb : acc.toInt + (segC L k).toInt ≤ 1440 * 2 ^ 52 := by nlinarith
    have e : (acc + segC L k).toInt = acc.toInt + (segC L k).toInt :=
      toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
    rw [sumSeg_spec L hS n (k + 1) _ (by omega) (by omega) (by rw [e]; omega) (by rw [e]; push_cast; nlinarith), e,
      Finset.sum_eq_sum_Ico_succ_bot hk']
    ring

/-- **The bound given by `sumSeg`** for any list of term data that is valid at `x` and covers every
relevant lattice term. -/
theorem sumSeg_bound {L : Array LamI} {x : ℂ} (hV : ∀ l ∈ L, ∃ q, LamValid l x q)
    (hC : ∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ L, LamValid l x q) :
    0 ≤ (sumSeg L 0 0).toInt ∧ Kfun x ≤ π * (sumSeg L 0 0).toInt / (754974720 * 2 ^ 31) := by
  have hS := fun k (hk : k < 1440) => segC_spec hV hC hk
  have z : (0 : Int64).toInt = 0 := rfl
  have hsum := sumSeg_spec L (fun k hk => ⟨(hS k hk).1, (hS k hk).2.1⟩) 1440 0 0
    (by norm_num) (by norm_num) (by rw [z]) (by rw [z]; norm_num)
  rw [hsum]
  rw [z, zero_add]
  refine ⟨Finset.sum_nonneg fun k hk => (hS k (Finset.mem_Ico.mp hk).2).1, ?_⟩
  -- the change of variables
  have hpi := Real.pi_pos
  unfold Kfun
  rw [setIntegral_Ico_eq_interval (by positivity)]
  have hcv : ∫ θ in (0 : ℝ)..(2 * π), KIntegrand (x, θ) =
      (π / 754974720) * ∫ τ in (0 : ℝ)..1509949440, KIntegrand (x, angR τ) := by
    have h := intervalIntegral.integral_comp_mul_left (fun θ => KIntegrand (x, θ)) (c := π / 754974720)
      (a := 0) (b := 1509949440) (by positivity)
    simp only at h
    have e1 : (π / 754974720) * 0 = 0 := by ring
    have e2 : (π / 754974720) * 1509949440 = 2 * π := by ring
    rw [e1, e2] at h
    have e3 : (fun τ => KIntegrand (x, π / 754974720 * τ)) = fun τ => KIntegrand (x, angR τ) := by
      funext τ; unfold angR; ring_nf
    rw [e3] at h
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hcv]
  -- the segments
  have hseg := intervalIntegral.sum_integral_adjacent_intervals (f := fun τ => KIntegrand (x, angR τ))
    (a := fun k : ℕ => (k : ℝ) * 1048576) (n := 1440) (fun k _ => intervalIntegrable_KIang x _ _)
  simp only [Nat.cast_zero, zero_mul] at hseg
  have e4 : ((1440 : ℕ) : ℝ) * 1048576 = 1509949440 := by norm_num
  rw [e4] at hseg
  rw [← hseg]
  have hle : ∑ k ∈ Finset.range 1440, ∫ τ in ((k : ℝ) * 1048576)..(((k + 1 : ℕ) : ℝ) * 1048576),
      KIntegrand (x, angR τ) ≤ ∑ k ∈ Finset.range 1440, ((segC L k).toInt : ℝ) / 2 ^ 31 := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have e5 : (((k + 1 : ℕ) : ℝ) * 1048576) = (k : ℝ) * 1048576 + 1048576 := by push_cast; ring
    rw [e5]
    exact (hS k hk').2.2
  have e6 : ∑ k ∈ Finset.range 1440, ((segC L k).toInt : ℝ) / 2 ^ 31 =
      ((∑ j ∈ Finset.Ico 0 1440, (segC L j).toInt : ℤ) : ℝ) / 2 ^ 31 := by
    rw [Finset.range_eq_Ico, ← Finset.sum_div]; push_cast; rfl
  rw [e6] at hle
  have : π / 754974720 * ∑ k ∈ Finset.range 1440, ∫ τ in ((k : ℝ) * 1048576)..(((k + 1 : ℕ) : ℝ) * 1048576),
      KIntegrand (x, angR τ) ≤ π / 754974720 *
        (((∑ j ∈ Finset.Ico 0 1440, (segC L j).toInt : ℤ) : ℝ) / 2 ^ 31) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The cell bound**: `K(x) ≤ π · kcellRaw / (754974720 · 2³¹)` on the cell. -/
theorem kcellRaw_spec {x0 x1 y0 y1 : Int64} (r1 : -134217728 ≤ x0.toInt) (r2 : x1.toInt ≤ 268435456)
    (r3 : -134217728 ≤ y0.toInt) (r4 : y1.toInt ≤ 134217728)
    {x : ℂ} (hx0 : (x0.toInt : ℝ) ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ x1.toInt)
    (hy0 : (y0.toInt : ℝ) ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ y1.toInt) :
    0 ≤ (kcellRaw x0 x1 y0 y1).toInt ∧
    Kfun x ≤ π * (kcellRaw x0 x1 y0 y1).toInt / (754974720 * 2 ^ 31) := by
  obtain ⟨hV, hC⟩ := cell_terms r1 r2 r3 r4 hx0 hx1 hy0 hy1
  unfold kcellRaw
  exact sumSeg_bound hV hC

end FourteenCover.KC
