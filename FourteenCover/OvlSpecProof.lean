import FourteenCover.OvlFinal

/-!
# Proof of the overlap interface `OvlSpecN`

* the side ranges `side30` contain the side lengths;
* `gammaRange` contains the apex angle `ψ = arccos c(‖v‖, ‖w‖, ‖w − v‖)`;
* `ovlGamma` is at most the bound `ovlTot` of the sub-range containing `ψ`;
* the second point is at the angle `±ψ` from the first; `−` is reduced to `+` by conjugation.
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open CA CK
open FourteenCover.T64 (ang)

/-! ### The side ranges -/

lemma radii30' {k : ℕ} (hk : k < 56000) {s : ℝ} (hs1 : Rb k ≤ s) (hs2 : s < Rb (k + 1)) :
    0 ≤ lo30 (rMu k) ∧ lo30 (rMu k) ≤ hi30 (rMu (k + 1)) ∧ hi30 (rMu (k + 1)) ≤ 2 ^ 40 ∧
      sc (lo30 (rMu k)) ≤ s ∧ s ≤ sc (hi30 (rMu (k + 1))) := by
  have hm0 := rMu_nonneg k
  have hm1 := rMu_nonneg (k + 1)
  have hm2 := rMu_le_52 (show k + 1 ≤ 56000 by omega)
  have hRk : Rb k = (rMu k : ℝ) / 1000000 := rfl
  have hRk1 : Rb (k + 1) = (rMu (k + 1) : ℝ) / 1000000 := rfl
  have eSC : (SC : ℝ) = 1073741824 := by norm_num [SC]
  have h1 : sc (lo30 (rMu k)) ≤ s := by
    unfold sc lo30
    have := FourteenCover.TT.ediv_le (rMu k * SC) 1000000 (by norm_num)
    push_cast at this
    rw [eSC] at this ⊢
    rw [hRk] at hs1
    rw [div_le_iff₀ (by norm_num)]
    have : (rMu k : ℝ) * 1073741824 / 1000000 ≤ s * 1073741824 := by
      rw [div_le_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)] at hs1; nlinarith
    linarith
  have h2 : s ≤ sc (hi30 (rMu (k + 1))) := by
    unfold sc hi30
    have := cdivZ_ge (rMu (k + 1) * SC) 1000000 (by norm_num)
    push_cast at this
    rw [eSC] at this ⊢
    rw [hRk1] at hs2
    rw [le_div_iff₀ (by norm_num)]
    have : s * 1073741824 ≤ (rMu (k + 1) : ℝ) * 1073741824 / 1000000 := by
      rw [le_div_iff₀ (by norm_num)]; rw [lt_div_iff₀ (by norm_num)] at hs2; nlinarith
    linarith
  have h0 : 0 ≤ lo30 (rMu k) := by
    unfold lo30; exact Int.ediv_nonneg (by have : (0 : ℤ) ≤ SC := by norm_num [SC]
                                           positivity) (by norm_num)
  have h12 : lo30 (rMu k) ≤ hi30 (rMu (k + 1)) := by
    have : sc (lo30 (rMu k)) ≤ sc (hi30 (rMu (k + 1))) := h1.trans h2
    unfold sc at this
    rw [div_le_div_iff_of_pos_right (by rw [eSC]; norm_num)] at this
    exact_mod_cast this
  have h3 : hi30 (rMu (k + 1)) ≤ 2 ^ 40 := by
    unfold hi30 cdivZ
    have eS : SC = 1073741824 := rfl
    rw [eS]
    have : -(52000000 * 1073741824) / 1000000 ≤ -(rMu (k + 1) * 1073741824) / 1000000 :=
      Int.ediv_le_ediv (by norm_num) (by nlinarith)
    have e : (-(52000000 * 1073741824) : ℤ) / 1000000 = -55834574848 := by norm_num
    rw [e] at this
    omega
  exact ⟨h0, h12, h3, h1, h2⟩


lemma lo30_mono {m1 m2 : ℤ} (h : m1 ≤ m2) : lo30 m1 ≤ lo30 m2 := by
  unfold lo30; rw [SC_eq]; exact Int.ediv_le_ediv (by norm_num) (by omega)

lemma hi30_mono {m1 m2 : ℤ} (h : m1 ≤ m2) : hi30 m1 ≤ hi30 m2 := by
  unfold hi30 cdivZ; rw [SC_eq]; omega

lemma Rb_lt_succ (k : ℕ) : Rb k < Rb (k + 1) := by
  unfold Rb
  have := rMu_lt_succ k
  exact div_lt_div_of_pos_right (by exact_mod_cast this) (by norm_num)

lemma side30_spec {i0 i1 : ℕ} (hi1 : i1 < NB) {s : ℝ} (h0 : 0 ≤ s) (h52 : s < 52) (ha : i0 ≤ bidx s)
    (hb : bidx s ≤ i1) :
    0 ≤ (side30 i0 i1).1 ∧ (side30 i0 i1).1 ≤ (side30 i0 i1).2 ∧ (side30 i0 i1).2 ≤ 2 ^ 40 ∧
      sc (side30 i0 i1).1 ≤ s ∧ s ≤ sc (side30 i0 i1).2 := by
  have hk := bidx_lt h0 h52
  have hNB : NB = 56000 := rfl
  obtain ⟨-, -, -, a3, a4⟩ := radii30' (k := bidx s) (by omega) (Rb_bidx_le h0 h52) (lt_Rb_bidx h0 h52)
  obtain ⟨b0, -, -, -, -⟩ := radii30' (k := i0) (by omega) le_rfl (Rb_lt_succ i0)
  obtain ⟨-, -, c2, -, -⟩ := radii30' (k := i1) (by omega) le_rfl (Rb_lt_succ i1)
  have m1 : lo30 (rMu i0) ≤ lo30 (rMu (bidx s)) := lo30_mono (rMu_mono ha)
  have m2 : hi30 (rMu (bidx s + 1)) ≤ hi30 (rMu (i1 + 1)) := hi30_mono (rMu_mono (by omega))
  have m3 : sc (lo30 (rMu i0)) ≤ sc (hi30 (rMu (i1 + 1))) := ((sc_le m1).trans a3).trans (a4.trans (sc_le m2))
  refine ⟨b0, ?_, c2, (sc_le m1).trans a3, a4.trans (sc_le m2)⟩
  exact_mod_cast (div_le_div_iff_of_pos_right SC_pos).mp m3

/-! ### The range of apex angles -/

/-- `cMaxCorners_spec` for `tlo ≥ 0`. -/
lemma cMaxCorners_spec0 {r1 r2 dlo dhi tlo cm : ℤ} (h : cMaxCorners r1 r2 dlo dhi tlo = some cm)
    (hr1 : 0 ≤ r1) (hd : 0 < dlo) (ht : 0 ≤ tlo)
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
  have htl := cfun_anti_t (r := r) (d := d) hr hd0 (div_nonneg (by exact_mod_cast ht) SC_pos.le) ht1
  have dir : ∀ ρ : ℤ, 0 < ρ → cfun (sc ρ) d (sc tlo) ≤
      max ((cUp ρ dlo tlo : ℝ) / SC) ((cUp ρ dhi tlo : ℝ) / SC) := by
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

lemma arccos_anti {x y : ℝ} (h : x ≤ y) : Real.arccos y ≤ Real.arccos x := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.monotone_arcsin h]

/-- **`gammaRange` contains the apex angle.** -/
lemma gammaRange_spec {x0 x1 y0 y1 z0 z1 : ℤ} (hx0 : 0 ≤ x0) (hy0 : 0 ≤ y0) (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1)
    {r d t : ℝ} (hr : 0 < r) (hd : 0 < d) (hr1 : sc x0 ≤ r) (hr2 : r ≤ sc x1) (hd1 : sc y0 ≤ d)
    (hd2 : d ≤ sc y1) (ht0 : 0 ≤ t) (ht1 : sc z0 ≤ t) (ht2 : t ≤ sc z1) :
    ang (gammaRange x0 x1 y0 y1 z0 z1).1 ≤ Real.arccos (cfun r d t) ∧
      Real.arccos (cfun r d t) ≤ ang (gammaRange x0 x1 y0 y1 z0 z1).2 := by
  have a0 : ang 0 = 0 := by rw [ang_eq]; simp
  unfold gammaRange
  split_ifs with h
  · rw [a0, ang_G2]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  · push_neg at h
    obtain ⟨hx, hy⟩ := h
    constructor
    · rcases h1 : cMaxCorners x0 x1 y0 y1 z0 with _ | c
      · simp only; rw [a0]; exact Real.arccos_nonneg _
      · simp only
        split_ifs with h2
        · rw [a0]; exact Real.arccos_nonneg _
        · have hc := cMaxCorners_spec0 h1 hx0 hy hz0 hr hr1 hr2 hd1 hd2 ht1
          exact (acosLoZ_spec c).2.2.trans (arccos_anti hc)
    · rcases h1 : cMinBox x0 x1 y0 y1 z1 with _ | c
      · simp only; rw [ang_G2]; exact Real.arccos_le_pi _
      · simp only
        have hc := cMinBox_spec h1 hx0 hy hz1 hr hr1 hr2 hd1 hd2 ht0 ht2
        exact (arccos_anti hc).trans (acosHiZ_spec c).2.2

/-! ### The sub-ranges of `ovlGamma` -/

/-- The running minimum. -/
def minOpt (best : Option ℤ) (v : ℤ) : ℤ :=
  match best with
  | none => v
  | some b => min b v

lemma ovlGo_step (m1 m2 : List (ℤ × Option ArcL)) (k1 k2 : List KArc) (nlev g0 g1 nsub : ℤ) (u n : ℕ)
    (best : Option ℤ) :
    ovlGamma.go m1 m2 k1 k2 nlev g0 g1 nsub u (n + 1) best =
      ovlGamma.go m1 m2 k1 k2 nlev g0 g1 nsub (u + 1) n (some (minOpt best
        (ovlTot m1 m2 k1 k2 nlev (g0 + (g1 - g0) * u / nsub)
          (if n = 0 then g1 else g0 + cdivZ ((g1 - g0) * (u + 1)) nsub)))) := by
  cases best <;> rfl

lemma ovlGo_spec (m1 m2 : List (ℤ × Option ArcL)) (k1 k2 : List KArc) (nlev g0 g1 nsub : ℤ) :
    ∀ (n u : ℕ) (best : Option ℤ),
      (∀ b, best = some b → (ovlGamma.go m1 m2 k1 k2 nlev g0 g1 nsub u n best).getD 0 ≤ b) ∧
      (∀ i < n, (ovlGamma.go m1 m2 k1 k2 nlev g0 g1 nsub u n best).getD 0 ≤
        ovlTot m1 m2 k1 k2 nlev (g0 + (g1 - g0) * ((u + i : ℕ) : ℤ) / nsub)
          (if i + 1 = n then g1 else g0 + cdivZ ((g1 - g0) * (((u + i : ℕ) : ℤ) + 1)) nsub))
  | 0, u, best => by
    refine ⟨fun b hb => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have : ovlGamma.go m1 m2 k1 k2 nlev g0 g1 nsub u 0 best = best := by cases best <;> rfl
    rw [this, hb]; rfl
  | n + 1, u, best => by
    rw [ovlGo_step]
    set v := ovlTot m1 m2 k1 k2 nlev (g0 + (g1 - g0) * u / nsub)
      (if n = 0 then g1 else g0 + cdivZ ((g1 - g0) * (u + 1)) nsub) with hv
    obtain ⟨ih1, ih2⟩ := ovlGo_spec m1 m2 k1 k2 nlev g0 g1 nsub n (u + 1) (some (minOpt best v))
    have hm := ih1 _ rfl
    refine ⟨fun b hb => ?_, fun i hi => ?_⟩
    · subst hb
      exact hm.trans (min_le_left _ _)
    · rcases i with _ | i
      · have hmv : minOpt best v ≤ v := by
          unfold minOpt; cases best
          · exact le_rfl
          · exact min_le_right _ _
        refine hm.trans (hmv.trans (le_of_eq ?_))
        have e3 : ((u + 0 : ℕ) : ℤ) = (u : ℤ) := by simp
        have e4 : (if n = 0 then g1 else g0 + cdivZ ((g1 - g0) * ((u : ℤ) + 1)) nsub) =
            (if 0 + 1 = n + 1 then g1 else g0 + cdivZ ((g1 - g0) * (((u + 0 : ℕ) : ℤ) + 1)) nsub) := by
          rw [e3]
          by_cases h0 : n = 0
          · rw [if_pos h0, if_pos (by omega)]
          · rw [if_neg h0, if_neg (by omega)]
        rw [hv, e3, e4, e3]
      · have := ih2 i (by omega)
        refine this.trans (le_of_eq ?_)
        have e1 : ((u + 1 + i : ℕ) : ℤ) = ((u + (i + 1) : ℕ) : ℤ) := by push_cast; ring
        have e2 : (if i + 1 = n then g1 else g0 + cdivZ ((g1 - g0) * (((u + 1 + i : ℕ) : ℤ) + 1)) nsub) =
            (if i + 1 + 1 = n + 1 then g1 else g0 + cdivZ ((g1 - g0) * (((u + (i + 1) : ℕ) : ℤ) + 1)) nsub) := by
          by_cases h0 : i + 1 = n
          · rw [if_pos h0, if_pos (by omega)]
          · rw [if_neg h0, if_neg (by omega), e1]
        rw [e2, e1]

lemma ediv_le_cdivZ (x n : ℤ) (hn : 0 < n) : x / n ≤ cdivZ x n := by
  have h1 := ediv_le x n hn
  have h2 := cdivZ_ge x n hn
  exact_mod_cast h1.trans h2

/-- **The apex angle is in a sub-range of `ovlGamma`.** -/
lemma ovlGamma_le (m1 m2 : List (ℤ × Option ArcL)) (k1 k2 : List KArc) (nlev g0 g1 : ℤ) {γ : ℝ}
    (h0 : (g0 : ℝ) ≤ γ) (h1 : γ ≤ g1) :
    ∃ ga gb : ℤ, (ga : ℝ) ≤ γ ∧ γ ≤ gb ∧ ga ≤ gb ∧
      ovlGamma m1 m2 k1 k2 nlev g0 g1 ≤ ovlTot m1 m2 k1 k2 nlev ga gb := by
  unfold ovlGamma
  dsimp only
  set nsub := max 1 (min 4096 (cdivZ (g1 - g0) gmax)) with hns
  have hn1 : 1 ≤ nsub := le_max_left _ _
  set N := nsub.toNat with hN
  have hNn : (N : ℤ) = nsub := Int.toNat_of_nonneg (by omega)
  have hN1 : 1 ≤ N := by omega
  set P : ℕ → Prop := fun u => ((g0 + (g1 - g0) * (u : ℤ) / nsub : ℤ) : ℝ) ≤ γ with hP
  have hP0 : P 0 := by simp only [hP, Nat.cast_zero, mul_zero, Int.zero_ediv, add_zero]; exact h0
  set us := Nat.findGreatest P (N - 1) with hus
  have hPu : P us := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hus1 : us ≤ N - 1 := Nat.findGreatest_le _
  have hnsR : (0 : ℝ) < nsub := by exact_mod_cast (show (0 : ℤ) < nsub by omega)
  refine ⟨g0 + (g1 - g0) * (us : ℤ) / nsub,
    if us + 1 = N then g1 else g0 + cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub, hPu, ?_, ?_, ?_⟩
  · by_cases hl : us + 1 = N
    · rw [if_pos hl]; exact h1
    · rw [if_neg hl]
      have hnot : ¬ P (us + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self us) (by omega)
      simp only [hP, not_le] at hnot
      rw [show ((us + 1 : ℕ) : ℤ) = (us : ℤ) + 1 by push_cast; ring] at hnot
      have hc := ediv_le_cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub (by omega)
      have hc2 : ((g0 + (g1 - g0) * ((us : ℤ) + 1) / nsub : ℤ) : ℝ) ≤
          ((g0 + cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub : ℤ) : ℝ) := by
        exact_mod_cast add_le_add_left hc g0
      linarith
  · have hle : (((g0 + (g1 - g0) * (us : ℤ) / nsub : ℤ)) : ℝ) ≤
        ((if us + 1 = N then g1 else g0 + cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub : ℤ) : ℝ) := by
      refine hPu.trans ?_
      by_cases hl : us + 1 = N
      · rw [if_pos hl]; exact h1
      · rw [if_neg hl]
        have hnot : ¬ P (us + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self us) (by omega)
        simp only [hP, not_le] at hnot
        rw [show ((us + 1 : ℕ) : ℤ) = (us : ℤ) + 1 by push_cast; ring] at hnot
        have hc := ediv_le_cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub (by omega)
        have hc2 : ((g0 + (g1 - g0) * ((us : ℤ) + 1) / nsub : ℤ) : ℝ) ≤
            ((g0 + cdivZ ((g1 - g0) * ((us : ℤ) + 1)) nsub : ℤ) : ℝ) := by
          exact_mod_cast add_le_add_left hc g0
        linarith
    exact_mod_cast hle
  · have := (ovlGo_spec m1 m2 k1 k2 nlev g0 g1 nsub N 0 none).2 us (by omega)
    simp only [zero_add] at this
    exact this

/-! ### The apex angle -/

lemma gridOf_add (a b : ℝ) : gridOf (a + b) = gridOf a + gridOf b := by unfold gridOf; ring

lemma gridOf_neg (a : ℝ) : gridOf (-a) = -gridOf a := by unfold gridOf; ring

lemma gridOf_two_pi_mul (k : ℤ) : gridOf (2 * k * π) = k * G := by
  unfold gridOf; rw [G_real]; field_simp; ring

lemma cos_arg_sub {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Real.cos (Complex.arg w - Complex.arg v) = cfun ‖v‖ ‖w‖ ‖w - v‖ := by
  rw [Real.cos_sub, Complex.cos_arg hw, Complex.cos_arg hv, Complex.sin_arg, Complex.sin_arg]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [← Complex.norm_eq_abs, ← Complex.norm_eq_abs]
  unfold cfun
  have e1 : ‖w - v‖ ^ 2 = (w.re - v.re) ^ 2 + (w.im - v.im) ^ 2 := by rw [normSq_eq']; simp
  rw [e1, normSq_eq' v, normSq_eq' w]
  field_simp
  ring

/-- The second point is at the angle `±ψ` from the first. -/
lemma angle_rep {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    (∀ α, rot α w = ptR ‖w‖ (gridOf (α + Complex.arg v) + gridOf (Real.arccos (cfun ‖v‖ ‖w‖ ‖w - v‖)))) ∨
    (∀ α, rot α w = ptR ‖w‖ (gridOf (α + Complex.arg v) - gridOf (Real.arccos (cfun ‖v‖ ‖w‖ ‖w - v‖)))) := by
  set ψ := Real.arccos (cfun ‖v‖ ‖w‖ ‖w - v‖) with hψ
  have hc := cos_arg_sub hv hw
  have hc1 : -1 ≤ cfun ‖v‖ ‖w‖ ‖w - v‖ := hc ▸ Real.neg_one_le_cos _
  have hc2 : cfun ‖v‖ ‖w‖ ‖w - v‖ ≤ 1 := hc ▸ Real.cos_le_one _
  have hcos : Real.cos ψ = Real.cos (Complex.arg w - Complex.arg v) := by
    rw [hψ, Real.cos_arccos hc1 hc2, hc]
  have base : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + Complex.arg v) + gridOf (Complex.arg w - Complex.arg v)) := by
    intro α; rw [rot_eq_ptR, ← gridOf_add]; congr 2; ring
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · left
    intro α
    rw [base, hk, gridOf_add (2 * k * π) ψ, gridOf_two_pi_mul,
      show gridOf (α + Complex.arg v) + (k * G + gridOf ψ) = gridOf (α + Complex.arg v) + gridOf ψ + k * G by ring,
      ptR_add]
  · right
    intro α
    rw [base, hk, sub_eq_add_neg (2 * k * π), gridOf_add (2 * k * π) (-ψ), gridOf_two_pi_mul, gridOf_neg,
      show gridOf (α + Complex.arg v) + (k * G + -gridOf ψ) = gridOf (α + Complex.arg v) - gridOf ψ + k * G by ring,
      ptR_add]

lemma conj_ptR (r g : ℝ) : conj (ptR r g) = ptR r (-g) := by
  have e : gang (-g) = -gang g := by unfold gang; ring
  apply Complex.ext
  · simp only [ptR, Complex.conj_re]; rw [e, Real.cos_neg]
  · simp only [ptR, Complex.conj_im]; rw [e, Real.sin_neg]; ring

lemma norm_conj' (z : ℂ) : ‖conj z‖ = ‖z‖ := by
  rw [Complex.norm_eq_abs, Complex.norm_eq_abs, Complex.abs_conj]

lemma conj_rep {v w : ℂ} {ψ : ℝ} (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + Complex.arg v) - gridOf ψ)) :
    (∀ α, rot α (conj v) = ptR ‖conj v‖ (gridOf (α + -Complex.arg v))) ∧
    (∀ α, rot α (conj w) = ptR ‖conj w‖ (gridOf (α + -Complex.arg v) + gridOf ψ)) := by
  have hr : ∀ (z : ℂ) (α : ℝ), rot α (conj z) = conj (rot (-α) z) := fun z α => by rw [conj_rot, neg_neg]
  have e : ∀ α : ℝ, gridOf (-α + Complex.arg v) = -gridOf (α + -Complex.arg v) := by
    intro α; rw [← gridOf_neg]; congr 1; ring
  constructor
  · intro α
    rw [hr, rot_eq_ptR, conj_ptR, norm_conj', e, neg_neg]
  · intro α
    rw [hr, hrw, conj_ptR, norm_conj', e]
    congr 1; ring

/-! ### The overlap interface -/

/-- **The bound of one apex.** -/
theorem apex_core {x y z : ℕ × ℕ} {e : ℤ × ℤ} (he : e ∈ engines) (hx2 : x.2 < NB) (hy2 : y.2 < NB)
    (hz2 : z.2 < NB) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (h52v : ‖v‖ < 52) (h52w : ‖w‖ < 52)
    (h52d : ‖w - v‖ < 52) (hxa : x.1 ≤ bidx ‖v‖) (hxb : bidx ‖v‖ ≤ x.2) (hya : y.1 ≤ bidx ‖w‖)
    (hyb : bidx ‖w‖ ≤ y.2) (hza : z.1 ≤ bidx ‖w - v‖) (hzb : bidx ‖w - v‖ ≤ z.2) {φ : ℝ}
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + gridOf (Real.arccos (cfun ‖v‖ ‖w‖ ‖w - v‖)))) :
    (apexP x y z e.1 e.2 : ℝ) / 2 ^ 35 ≤ Obar v w := by
  obtain ⟨sx0, sx01, sx2, sxv1, sxv2⟩ := side30_spec hx2 (norm_nonneg v) h52v hxa hxb
  obtain ⟨sy0, sy01, sy2, syw1, syw2⟩ := side30_spec hy2 (norm_nonneg w) h52w hya hyb
  obtain ⟨sz0, sz01, _, szd1, szd2⟩ := side30_spec hz2 (norm_nonneg _) h52d hza hzb
  obtain ⟨g1, g2⟩ := gammaRange_spec sx0 sy0 sz0 (sz0.trans sz01) (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw)
    sxv1 sxv2 syw1 syw2 (norm_nonneg _) szd1 szd2
  set gr := gammaRange (side30 x.1 x.2).1 (side30 x.1 x.2).2 (side30 y.1 y.2).1 (side30 y.1 y.2).2
    (side30 z.1 z.2).1 (side30 z.1 z.2).2 with hgr
  set ψ := Real.arccos (cfun ‖v‖ ‖w‖ ‖w - v‖) with hψ
  have hg0 : (gr.1 : ℝ) ≤ gridOf ψ := by rw [← gridOf_ang gr.1]; exact gridOf_mono g1
  have hg1 : gridOf ψ ≤ (gr.2 : ℝ) := by rw [← gridOf_ang gr.2]; exact gridOf_mono g2
  set k1 := if e.1 ≤ 0 then [] else sideK (side30 x.1 x.2).1 (side30 x.1 x.2).2 e.1 e.2 with hk1
  set k2 := if e.1 ≤ 0 then [] else sideK (side30 y.1 y.2).1 (side30 y.1 y.2).2 e.1 e.2 with hk2
  obtain ⟨ga, gb, hga, hgb, hgab, hle⟩ := ovlGamma_le (sideM (side30 x.1 x.2).1 (side30 x.1 x.2).2)
    (sideM (side30 y.1 y.2).1 (side30 y.1 y.2).2) k1 k2 e.2 gr.1 gr.2 hg0 hg1
  have S : SidesOK (side30 x.1 x.2).1 (side30 x.1 x.2).2 (side30 y.1 y.2).1 (side30 y.1 y.2).2 v w :=
    ⟨sx0, sx01, sx2, sy0, sy01, sy2, hv, sxv1, sxv2, hw, syw1, syw2⟩
  have hT := ovlTot_le he S hgab hga hgb hrv hrw
  have hn : 0 < e.2 := by
    simp only [engines, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num
  have hD : (0 : ℤ) < 32 * e.2 * G * G * E15 := by
    have : (0 : ℤ) < G := by rw [G_eq]; norm_num
    unfold E15; positivity
  have hDR : (0 : ℝ) < ((32 * e.2 * G * G * E15 : ℤ) : ℝ) := by exact_mod_cast hD
  unfold apexP
  dsimp only
  rw [← hgr, ← hk1, ← hk2]
  calc ((ovlGamma (sideM (side30 x.1 x.2).1 (side30 x.1 x.2).2) (sideM (side30 y.1 y.2).1 (side30 y.1 y.2).2)
        k1 k2 e.2 gr.1 gr.2 / (32 * e.2 * G * G * E15) : ℤ) : ℝ) / 2 ^ 35
      ≤ ((ovlGamma (sideM (side30 x.1 x.2).1 (side30 x.1 x.2).2) (sideM (side30 y.1 y.2).1 (side30 y.1 y.2).2)
          k1 k2 e.2 gr.1 gr.2 : ℤ) : ℝ) / ((32 * e.2 * G * G * E15 : ℤ) : ℝ) / 2 ^ 35 :=
        div_le_div_of_nonneg_right (ediv_le _ _ hD) (by norm_num)
    _ ≤ ((ovlTot (sideM (side30 x.1 x.2).1 (side30 x.1 x.2).2) (sideM (side30 y.1 y.2).1 (side30 y.1 y.2).2)
          k1 k2 e.2 ga gb : ℤ) : ℝ) / ((32 * e.2 * G * G * E15 : ℤ) : ℝ) / 2 ^ 35 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hDR.le
    _ = ((ovlTot (sideM (side30 x.1 x.2).1 (side30 x.1 x.2).2) (sideM (side30 y.1 y.2).1 (side30 y.1 y.2).2)
          k1 k2 e.2 ga gb : ℤ) : ℝ) / ((e.2 : ℝ) * G * G * 2 ^ 40 * 10 ^ 15) := by
        unfold E15; push_cast; field_simp; ring
    _ ≤ Obar v w := hT

/-- **The overlap interface holds.** -/
theorem ovlSpecN_holds : OvlSpecN := by
  intro x y z e he hx2 hy2 hz2 v w hv hw _ h52v h52w h52d hxa hxb hya hyb hza hzb
  rcases angle_rep hv hw with h | h
  · exact apex_core he hx2 hy2 hz2 hv hw h52v h52w h52d hxa hxb hya hyb hza hzb
      (fun α => rot_eq_ptR α v) h
  · obtain ⟨h1, h2⟩ := conj_rep h
    have hd : ‖conj w - conj v‖ = ‖w - v‖ := by rw [← map_sub, norm_conj']
    have hcv : conj v ≠ 0 := (map_ne_zero _).mpr hv
    have hcw : conj w ≠ 0 := (map_ne_zero _).mpr hw
    rw [← Obar_conj v w]
    refine apex_core he hx2 hy2 hz2 hcv hcw (by rwa [norm_conj']) (by rwa [norm_conj']) (by rwa [hd])
      (by rwa [norm_conj']) (by rwa [norm_conj']) (by rwa [norm_conj']) (by rwa [norm_conj'])
      (by rwa [hd]) (by rwa [hd]) h1 ?_
    rw [norm_conj', norm_conj', hd]
    rw [norm_conj'] at h2
    exact h2

end FourteenCover
