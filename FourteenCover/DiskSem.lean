import FourteenCover.CFun
import FourteenCover.ArcSem

/-!
# Semantics of the one-disk computations (`Int` arithmetic of `FCComp/Arcs.lean`)
-/

noncomputable section

open Set

namespace FourteenCover.CA

lemma SC_eq : SC = 1073741824 := rfl
lemma SC_pos : (0 : ℝ) < SC := by rw [SC_eq]; norm_num
lemma SC_posZ : (0 : ℤ) < SC := by rw [SC_eq]; norm_num

/-! ### Square roots -/

lemma isqrtLoZ_spec (n : ℤ) : 0 ≤ isqrtLoZ n ∧ isqrtLoZ n * isqrtLoZ n ≤ max n 0 := by
  unfold isqrtLoZ
  split_ifs with h1
  · simp
  · dsimp only
    split_ifs with h2 h3 h4 h5 h6 h7 h8 <;> first
      | exact ⟨le_rfl, by simp⟩
      | exact ⟨by tauto, le_max_of_le_left (by tauto)⟩

lemma isqrtHiZ_spec (n : ℤ) : 0 ≤ isqrtHiZ n ∧ n ≤ isqrtHiZ n * isqrtHiZ n := by
  unfold isqrtHiZ
  split_ifs with h1
  · simp; omega
  · dsimp only
    split_ifs <;> first
      | tauto
      | (constructor <;> nlinarith)

/-- `isqrtLoZ n ≤ √n` as reals. -/
lemma isqrtLoZ_le_sqrt (n : ℤ) : (isqrtLoZ n : ℝ) ≤ Real.sqrt (max n 0) := by
  obtain ⟨h0, h1⟩ := isqrtLoZ_spec n
  apply Real.le_sqrt_of_sq_le
  have : ((isqrtLoZ n * isqrtLoZ n : ℤ) : ℝ) ≤ ((max n 0 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  nlinarith

/-- `√n ≤ isqrtHiZ n` as reals (`n ≥ 0`). -/
lemma sqrt_le_isqrtHiZ (n : ℤ) : Real.sqrt n ≤ isqrtHiZ n := by
  obtain ⟨h0, h1⟩ := isqrtHiZ_spec n
  have h0' : (0 : ℝ) ≤ isqrtHiZ n := by exact_mod_cast h0
  have : (n : ℝ) ≤ (isqrtHiZ n : ℝ) ^ 2 := by
    have : ((n : ℤ) : ℝ) ≤ ((isqrtHiZ n * isqrtHiZ n : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this; nlinarith
  calc Real.sqrt n ≤ Real.sqrt ((isqrtHiZ n : ℝ) ^ 2) := Real.sqrt_le_sqrt this
    _ = isqrtHiZ n := Real.sqrt_sq h0'

/-! ### The integer versions of `c` -/

lemma cdivZ_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ cdivZ a b := by
  unfold cdivZ
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have := Int.ediv_mul_le (-a) hb.ne'
  rw [div_le_iff₀ hb']
  push_cast
  have : ((-a / b : ℤ) : ℝ) * b ≤ -a := by exact_mod_cast this
  linarith

lemma ediv_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  have := Int.ediv_mul_le a hb.ne'
  exact_mod_cast this

/-- Scaled value of an integer. -/
abbrev sc (x : ℤ) : ℝ := (x : ℝ) / SC

lemma cfun_sc (r d t : ℤ) (hr : r ≠ 0) (hd : d ≠ 0) :
    cfun (sc r) (sc d) (sc t) = ((r ^ 2 + d ^ 2 - t ^ 2 : ℤ) : ℝ) / (2 * r * d) := by
  unfold cfun sc
  have := SC_pos.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp
  ring

lemma cUp_ge (r d t : ℤ) (hr : 0 < r) (hd : 0 < d) : SC * cfun (sc r) (sc d) (sc t) ≤ cUp r d t := by
  unfold cUp
  have h := cdivZ_ge ((r * r + d * d - t * t) * SC) (2 * r * d) (by positivity)
  rw [cfun_sc r d t hr.ne' hd.ne']
  have e : (SC : ℝ) * (((r ^ 2 + d ^ 2 - t ^ 2 : ℤ) : ℝ) / (2 * r * d)) =
      (((r * r + d * d - t * t) * SC : ℤ) : ℝ) / ((2 * r * d : ℤ) : ℝ) := by
    push_cast; ring
  rw [e]; exact h

lemma cDn_le (r d t : ℤ) (hr : 0 < r) (hd : 0 < d) : (cDn r d t : ℝ) ≤ SC * cfun (sc r) (sc d) (sc t) := by
  unfold cDn
  have h := ediv_le ((r * r + d * d - t * t) * SC) (2 * r * d) (by positivity)
  rw [cfun_sc r d t hr.ne' hd.ne']
  have e : (SC : ℝ) * (((r ^ 2 + d ^ 2 - t ^ 2 : ℤ) : ℝ) / (2 * r * d)) =
      (((r * r + d * d - t * t) * SC : ℤ) : ℝ) / ((2 * r * d : ℤ) : ℝ) := by
    push_cast; ring
  rw [e]; exact h

/-- `critLo2 x2 t ≤ 2³⁰ √(1 − t²/x2)` for `x2 > 0`. -/
lemma critLo2_le (x2 t : ℤ) (hx : 0 < x2) :
    (critLo2 x2 t : ℝ) ≤ SC * Real.sqrt (1 - (t : ℝ) ^ 2 / x2) := by
  unfold critLo2
  have h := isqrtLoZ_le_sqrt (((x2 - t * t) * (SC * SC)) / x2)
  refine h.trans ?_
  have hx' : (0 : ℝ) < x2 := by exact_mod_cast hx
  have hSC := SC_pos
  rcases le_total (((x2 - t * t) * (SC * SC)) / x2) 0 with hn | hn
  · have hn' : ((((x2 - t * t) * (SC * SC)) / x2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [max_eq_right hn']; simp; positivity
  · have hn' : (0 : ℝ) ≤ ((((x2 - t * t) * (SC * SC)) / x2 : ℤ) : ℝ) := by exact_mod_cast hn
    rw [max_eq_left hn']
    have e := ediv_le ((x2 - t * t) * (SC * SC)) x2 hx
    have e2 : (((x2 - t * t) * (SC * SC) : ℤ) : ℝ) / x2 = (SC * Real.sqrt (1 - (t : ℝ) ^ 2 / x2)) ^ 2 ∨
        (1 - (t : ℝ) ^ 2 / x2) < 0 := by
      by_cases hneg : 1 - (t : ℝ) ^ 2 / x2 < 0
      · exact Or.inr hneg
      · left; push_neg at hneg
        rw [mul_pow, Real.sq_sqrt hneg]
        push_cast; field_simp; ring
    rcases e2 with e2 | e2
    · rw [e2] at e
      calc Real.sqrt (((((x2 - t * t) * (SC * SC)) / x2 : ℤ)) : ℝ)
          ≤ Real.sqrt ((SC * Real.sqrt (1 - (t : ℝ) ^ 2 / x2)) ^ 2) := Real.sqrt_le_sqrt e
        _ = SC * Real.sqrt (1 - (t : ℝ) ^ 2 / x2) := Real.sqrt_sq (by positivity)
    · -- then the integer is negative: contradiction with hn
      exfalso
      have h1 : (1 : ℝ) < (t : ℝ) ^ 2 / x2 := by linarith
      rw [lt_div_iff₀ hx'] at h1
      have : (((x2 - t * t) * (SC * SC) : ℤ) : ℝ) / x2 < 0 := by
        push_cast
        apply div_neg_of_neg_of_pos _ hx'
        have : (0 : ℝ) < SC * SC := by positivity
        nlinarith
      linarith [e]

/-! ### Bounds of `c` over boxes -/

lemma sc_pos {x : ℤ} (h : 0 < x) : 0 < sc x := div_pos (by exact_mod_cast h) SC_pos

lemma sc_le {x y : ℤ} (h : x ≤ y) : sc x ≤ sc y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) SC_pos.le

/-- `c` at scaled integer points, bounded above by `cUp`. -/
lemma cfun_le_cUp {r d t : ℤ} (hr : 0 < r) (hd : 0 < d) : cfun (sc r) (sc d) (sc t) ≤ (cUp r d t : ℝ) / SC := by
  rw [le_div_iff₀ SC_pos, mul_comm]; exact cUp_ge r d t hr hd

lemma cDn_le' {r d t : ℤ} (hr : 0 < r) (hd : 0 < d) : (cDn r d t : ℝ) / SC ≤ cfun (sc r) (sc d) (sc t) := by
  rw [div_le_iff₀ SC_pos, mul_comm]; exact cDn_le r d t hr hd

/-- **Maximum of `c` over a box.** -/
lemma cMaxCorners_spec {r1 r2 dlo dhi tlo cm : ℤ} (h : cMaxCorners r1 r2 dlo dhi tlo = some cm)
    (hr1 : 0 ≤ r1) (hd : 0 < dlo) (ht : 0 < tlo)
    {r d t : ℝ} (hr : 0 < r) (h1 : sc r1 ≤ r) (h2 : r ≤ sc r2) (hd1 : sc dlo ≤ d) (hd2 : d ≤ sc dhi)
    (ht1 : sc tlo ≤ t) : cfun r d t ≤ (cm : ℝ) / SC := by
  have hd0 : 0 < d := (sc_pos hd).trans_le hd1
  have hr2 : 0 < r2 := by
    by_contra hc; push_neg at hc
    have : sc r2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) SC_pos.le
    linarith
  have hdhi : 0 < dhi := by
    by_contra hc; push_neg at hc
    have : sc dhi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) SC_pos.le
    linarith
  have htl := cfun_anti_t (r := r) (d := d) hr hd0 (sc_pos ht).le ht1
  -- the `d`-direction at fixed `ρ > 0`
  have dir : ∀ ρ : ℤ, 0 < ρ → cfun (sc ρ) d (sc tlo) ≤ max ((cUp ρ dlo tlo : ℝ) / SC) ((cUp ρ dhi tlo : ℝ) / SC) := by
    intro ρ hρ
    rw [cfun_symm]
    refine (cfun_le_max (sc_pos hd) hd1 hd2 (sc_pos hρ)).trans ?_
    rw [cfun_symm, cfun_symm (sc dhi)]
    exact max_le_max (cfun_le_cUp hρ hd) (cfun_le_cUp hρ hdhi)
  unfold cMaxCorners at h
  split_ifs at h with hpos hdt
  · simp only [Option.some.injEq] at h
    subst h
    have e := cfun_le_max (sc_pos hpos) h1 h2 hd0 (t := sc tlo)
    have e1 := dir r1 hpos
    have e2 := dir r2 hr2
    have : ((max (max (cUp r2 dlo tlo) (cUp r2 dhi tlo)) (max (cUp r1 dlo tlo) (cUp r1 dhi tlo)) : ℤ) : ℝ) / SC
        = max (max ((cUp r2 dlo tlo : ℝ) / SC) ((cUp r2 dhi tlo : ℝ) / SC))
            (max ((cUp r1 dlo tlo : ℝ) / SC) ((cUp r1 dhi tlo : ℝ) / SC)) := by
      push_cast
      simp only [max_div_div_right SC_pos.le]
    rw [this]
    calc cfun r d t ≤ cfun r d (sc tlo) := htl
      _ ≤ max (cfun (sc r1) d (sc tlo)) (cfun (sc r2) d (sc tlo)) := e
      _ ≤ _ := max_le (le_max_of_le_right e1) (le_max_of_le_left e2)
  · simp only [Option.some.injEq] at h
    subst h
    have hdt' : d < sc tlo := hd2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast hdt) SC_pos)
    have e := cfun_le_of_dt hr h2 hd0 hdt'.le
    have e2 := dir r2 hr2
    have : ((max (cUp r2 dlo tlo) (cUp r2 dhi tlo) : ℤ) : ℝ) / SC
        = max ((cUp r2 dlo tlo : ℝ) / SC) ((cUp r2 dhi tlo : ℝ) / SC) := by
      push_cast; rw [max_div_div_right SC_pos.le]
    rw [this]
    exact htl.trans (e.trans e2)

lemma scl1 {a b c S : ℝ} (hS : 0 < S) (h : a / S < b / S - c / S) : a < b - c := by
  rw [← sub_div] at h; exact (div_lt_div_iff_of_pos_right hS).mp h

lemma scl2 {a b c S : ℝ} (hS : 0 < S) (h : b / S - c / S < a / S) : b - c < a := by
  rw [← sub_div] at h; exact (div_lt_div_iff_of_pos_right hS).mp h

lemma lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hc; push_neg at hc; nlinarith

/-- The candidates of `cMinBox`. -/
lemma cMinBox_le {r1 r2 dlo dhi thi cm : ℤ} (h : cMinBox r1 r2 dlo dhi thi = some cm) :
    ¬(r1 ≤ 0 ∧ dlo ≤ thi) ∧ cm ≤ cDn r2 dlo thi ∧ cm ≤ cDn r2 dhi thi ∧
    (0 < r1 → cm ≤ cDn r1 dlo thi ∧ cm ≤ cDn r1 dhi thi) ∧
    (0 < r1 ∧ thi < r1 ∧ dlo * dlo ≤ r1 * r1 - thi * thi ∧ r1 * r1 - thi * thi ≤ dhi * dhi →
      cm ≤ critLo2 (r1 * r1) thi) ∧
    (thi < r2 ∧ dlo * dlo ≤ r2 * r2 - thi * thi ∧ r2 * r2 - thi * thi ≤ dhi * dhi →
      cm ≤ critLo2 (r2 * r2) thi) ∧
    (thi < dhi ∧ r1 * r1 + thi * thi ≤ dhi * dhi ∧ dlo * dlo ≤ r2 * r2 + thi * thi →
      cm ≤ critLo2 (max (dlo * dlo) (r1 * r1 + thi * thi)) thi) := by
  have k1 : ∀ (p : Prop) [Decidable p] (a b : ℤ), (if p then min a b else a) ≤ a := by
    intros; split_ifs <;> simp
  have k2 : ∀ (p : Prop) [Decidable p] (a b : ℤ), p → (if p then min a b else a) ≤ b := by
    intros _ _ _ _ hp; rw [if_pos hp]; exact min_le_right _ _
  unfold cMinBox at h
  by_cases h0 : r1 ≤ 0 ∧ dlo ≤ thi
  · rw [if_pos h0] at h; simp at h
  rw [if_neg h0] at h
  simp only [Option.some.injEq] at h
  subst h
  set c1 := min (cDn r2 dlo thi) (cDn r2 dhi thi) with hc1
  set c2 := (if 0 < r1 then min c1 (min (cDn r1 dlo thi) (cDn r1 dhi thi)) else c1) with hc2
  set f1 := (if 0 < r1 ∧ thi < r1 ∧ dlo * dlo ≤ r1 * r1 - thi * thi ∧ r1 * r1 - thi * thi ≤ dhi * dhi
    then min c2 (critLo2 (r1 * r1) thi) else c2) with hf1
  set f2 := (if thi < r2 ∧ dlo * dlo ≤ r2 * r2 - thi * thi ∧ r2 * r2 - thi * thi ≤ dhi * dhi
    then min f1 (critLo2 (r2 * r2) thi) else f1) with hf2
  have a3 := k1 (thi < dhi ∧ r1 * r1 + thi * thi ≤ dhi * dhi ∧ dlo * dlo ≤ r2 * r2 + thi * thi) f2
    (critLo2 (max (dlo * dlo) (r1 * r1 + thi * thi)) thi)
  have a2 : f2 ≤ f1 := k1 _ _ _
  have a1 : f1 ≤ c2 := k1 _ _ _
  have a0 : c2 ≤ c1 := k1 _ _ _
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a3.trans (a2.trans (a1.trans (a0.trans (min_le_left _ _))))
  · exact a3.trans (a2.trans (a1.trans (a0.trans (min_le_right _ _))))
  · intro hp
    have : c2 ≤ min (cDn r1 dlo thi) (cDn r1 dhi thi) := k2 _ _ _ hp
    exact ⟨a3.trans (a2.trans (a1.trans (this.trans (min_le_left _ _)))),
      a3.trans (a2.trans (a1.trans (this.trans (min_le_right _ _))))⟩
  · intro hp; exact a3.trans (a2.trans (k2 _ _ _ hp))
  · intro hp; exact a3.trans (k2 _ _ _ hp)
  · intro hp; exact k2 _ _ _ hp

/-- **Minimum of `c` over a box.** -/
lemma cMinBox_spec {r1 r2 dlo dhi thi cm : ℤ} (h : cMinBox r1 r2 dlo dhi thi = some cm)
    (hr1 : 0 ≤ r1) (hd : 0 < dlo) (ht : 0 ≤ thi)
    {r d t : ℝ} (hr : 0 < r) (h1 : sc r1 ≤ r) (h2 : r ≤ sc r2) (hd1 : sc dlo ≤ d) (hd2 : d ≤ sc dhi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ sc thi) : (cm : ℝ) / SC ≤ cfun r d t := by
  obtain ⟨g0, c21, c22, c1, e1, e2, e3⟩ := cMinBox_le h
  have hSC := SC_pos
  set T := sc thi with hT
  have hT0 : 0 ≤ T := div_nonneg (by exact_mod_cast ht) hSC.le
  have hd0 : 0 < d := (sc_pos hd).trans_le hd1
  have hanti := cfun_anti_t (r := r) (d := d) hr hd0 ht0 ht1
  -- scaled squares
  have sq : ∀ x : ℤ, sc x ^ 2 = ((x * x : ℤ) : ℝ) / SC ^ 2 := fun x => by
    unfold sc; push_cast; ring
  have hrt : 0 < sc r1 ∨ T ^ 2 < d ^ 2 := by
    rcases not_and_or.mp g0 with g | g
    · exact Or.inl (sc_pos (by omega))
    · right
      have : T < d := (div_lt_div_of_pos_right (by exact_mod_cast (not_le.mp g)) hSC).trans_le hd1
      nlinarith
  have hr1' : 0 ≤ sc r1 := div_nonneg (by exact_mod_cast hr1) hSC.le
  -- the value of a critical candidate
  have crit : ∀ x2 : ℤ, 0 < x2 → ∀ y : ℝ, 0 < y → ((x2 : ℝ) / SC ^ 2 ≤ y ^ 2) →
      (critLo2 x2 thi : ℝ) / SC ≤ Real.sqrt (y ^ 2 - T ^ 2) / y := by
    intro x2 hx y hy hxy
    have hx' : (0 : ℝ) < x2 := by exact_mod_cast hx
    rw [div_le_iff₀ hSC]
    refine (critLo2_le x2 thi hx).trans ?_
    have e : Real.sqrt (y ^ 2 - T ^ 2) / y = Real.sqrt (1 - T ^ 2 / y ^ 2) := by
      rw [show (1 : ℝ) - T ^ 2 / y ^ 2 = (y ^ 2 - T ^ 2) / y ^ 2 by field_simp]
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hy.le]
    rw [e, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hSC.le
    apply Real.sqrt_le_sqrt
    have : (thi : ℝ) ^ 2 / x2 = T ^ 2 / ((x2 : ℝ) / SC ^ 2) := by
      rw [hT]; unfold sc; field_simp
    rw [this]
    have hx2 : 0 < (x2 : ℝ) / SC ^ 2 := by positivity
    have : T ^ 2 / y ^ 2 ≤ T ^ 2 / ((x2 : ℝ) / SC ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hx2 hxy
    linarith
  refine le_trans ?_ hanti
  rcases cfun_ge_one hr1' hr h1 h2 hd0 hrt with ⟨hp, hK, hc⟩ | ⟨hK, hc⟩ | ⟨hK1, hK2, hc⟩
  · -- the end `r = r1`; now the `d`-direction
    have hp' : 0 < r1 := by
      by_contra hc'; push_neg at hc'
      have : sc r1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc') hSC.le
      linarith
    refine le_trans ?_ hc
    rw [cfun_symm]
    rcases cfun_ge_one (sc_pos hd).le hd0 hd1 hd2 hp (Or.inl (sc_pos hd)) with
      ⟨_, _, hc2⟩ | ⟨_, hc2⟩ | ⟨hL1, hL2, hc2⟩
    · refine le_trans ?_ hc2
      rw [cfun_symm]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast (c1 hp').1) hSC.le).trans (cDn_le' hp' hd)
    · refine le_trans ?_ hc2
      rw [cfun_symm]
      have hdhi : 0 < dhi := by
        have := (sc_pos hd).trans_le (hd1.trans hd2)
        by_contra hc'; push_neg at hc'
        have : sc dhi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc') hSC.le
        linarith
      exact (div_le_div_of_nonneg_right (by exact_mod_cast (c1 hp').2) hSC.le).trans (cDn_le' hp' hdhi)
    · refine le_trans ?_ hc2
      have cond : 0 < r1 ∧ thi < r1 ∧ dlo * dlo ≤ r1 * r1 - thi * thi ∧ r1 * r1 - thi * thi ≤ dhi * dhi := by
        rw [sq, sq, sq] at hL1 hL2
        have k1 := scl1 (pow_pos hSC 2) hL1
        have k2 := scl2 (pow_pos hSC 2) hL2
        have i1 : dlo * dlo < r1 * r1 - thi * thi := by exact_mod_cast k1
        have i2 : r1 * r1 - thi * thi < dhi * dhi := by exact_mod_cast k2
        refine ⟨hp', ?_, i1.le, i2.le⟩
        have : 0 < dlo * dlo := by positivity
        nlinarith
      refine (div_le_div_of_nonneg_right (show (cm : ℝ) ≤ (critLo2 (r1 * r1) thi : ℝ) by
        exact_mod_cast e1 cond) hSC.le).trans ?_
      exact crit (r1 * r1) (by positivity) (sc r1) (sc_pos hp') (by rw [sq])
  · -- the end `r = r2`
    have hr2 : 0 < r2 := by
      by_contra hc'; push_neg at hc'
      have : sc r2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc') hSC.le
      linarith
    refine le_trans ?_ hc
    rw [cfun_symm]
    rcases cfun_ge_one (sc_pos hd).le hd0 hd1 hd2 (sc_pos hr2) (Or.inl (sc_pos hd)) with
      ⟨_, _, hc2⟩ | ⟨_, hc2⟩ | ⟨hL1, hL2, hc2⟩
    · refine le_trans ?_ hc2
      rw [cfun_symm]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast c21) hSC.le).trans (cDn_le' hr2 hd)
    · refine le_trans ?_ hc2
      rw [cfun_symm]
      have hdhi : 0 < dhi := by
        have := (sc_pos hd).trans_le (hd1.trans hd2)
        by_contra hc'; push_neg at hc'
        have : sc dhi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc') hSC.le
        linarith
      exact (div_le_div_of_nonneg_right (by exact_mod_cast c22) hSC.le).trans (cDn_le' hr2 hdhi)
    · refine le_trans ?_ hc2
      have cond : thi < r2 ∧ dlo * dlo ≤ r2 * r2 - thi * thi ∧ r2 * r2 - thi * thi ≤ dhi * dhi := by
        rw [sq, sq, sq] at hL1 hL2
        have k1 := scl1 (pow_pos hSC 2) hL1
        have k2 := scl2 (pow_pos hSC 2) hL2
        have i1 : dlo * dlo < r2 * r2 - thi * thi := by exact_mod_cast k1
        have i2 : r2 * r2 - thi * thi < dhi * dhi := by exact_mod_cast k2
        refine ⟨?_, i1.le, i2.le⟩
        have : 0 < dlo * dlo := by positivity
        nlinarith
      refine (div_le_div_of_nonneg_right (show (cm : ℝ) ≤ (critLo2 (r2 * r2) thi : ℝ) by
        exact_mod_cast e2 cond) hSC.le).trans ?_
      exact crit (r2 * r2) (by positivity) (sc r2) (sc_pos hr2) (by rw [sq])
  · -- the critical point inside `[r1, r2]`
    refine le_trans ?_ hc
    have hdT : T ^ 2 < d ^ 2 := by have := sq_nonneg (sc r1); linarith
    have hd2' : d ^ 2 ≤ sc dhi ^ 2 := pow_le_pow_left₀ hd0.le hd2 2
    have hdl : sc dlo ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (sc_pos hd).le hd1 2
    have cond : thi < dhi ∧ r1 * r1 + thi * thi ≤ dhi * dhi ∧ dlo * dlo ≤ r2 * r2 + thi * thi := by
      have a1 : sc r1 ^ 2 + T ^ 2 < sc dhi ^ 2 := by linarith
      have a2 : sc dlo ^ 2 < sc r2 ^ 2 + T ^ 2 := by linarith
      have hdhi0 : 0 ≤ sc dhi := (sc_pos hd).le.trans (hd1.trans hd2)
      have a3 : T < sc dhi := lt_of_sq_lt hdhi0 (by linarith)
      have a3' : (thi : ℝ) / SC < (dhi : ℝ) / SC := a3
      have a1' : sc r1 ^ 2 + sc thi ^ 2 < sc dhi ^ 2 := a1
      have a2' : sc dlo ^ 2 < sc r2 ^ 2 + sc thi ^ 2 := a2
      rw [sq, sq, sq, ← add_div] at a1' a2'
      refine ⟨?_, ?_, ?_⟩
      · exact_mod_cast (div_lt_div_iff_of_pos_right hSC).mp a3'
      · have := (div_lt_div_iff_of_pos_right (pow_pos hSC 2)).mp a1'
        have : ((r1 * r1 + thi * thi : ℤ) : ℝ) < ((dhi * dhi : ℤ) : ℝ) := by push_cast at this ⊢; linarith
        exact_mod_cast this.le
      · have := (div_lt_div_iff_of_pos_right (pow_pos hSC 2)).mp a2'
        have : ((dlo * dlo : ℤ) : ℝ) < ((r2 * r2 + thi * thi : ℤ) : ℝ) := by push_cast at this ⊢; linarith
        exact_mod_cast this.le
    refine (div_le_div_of_nonneg_right (show (cm : ℝ) ≤
      (critLo2 (max (dlo * dlo) (r1 * r1 + thi * thi)) thi : ℝ) by exact_mod_cast e3 cond) hSC.le).trans ?_
    refine crit _ (lt_max_of_lt_left (by positivity)) d hd0 ?_
    have m1 : ((dlo * dlo : ℤ) : ℝ) / SC ^ 2 ≤ d ^ 2 := by rw [← sq]; exact hdl
    have m2 : ((r1 * r1 + thi * thi : ℤ) : ℝ) / SC ^ 2 ≤ d ^ 2 := by
      have e : ((r1 * r1 + thi * thi : ℤ) : ℝ) / SC ^ 2 = sc r1 ^ 2 + T ^ 2 := by
        rw [hT]; unfold sc; push_cast; field_simp; ring
      rw [e]; linarith
    rcases le_total (dlo * dlo) (r1 * r1 + thi * thi) with hm | hm
    · rw [max_eq_right hm]; exact m2
    · rw [max_eq_left hm]; exact m1

end FourteenCover.CA
