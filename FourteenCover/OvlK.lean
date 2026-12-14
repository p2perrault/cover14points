import FourteenCover.OvlM
import FourteenCover.OvlData
import FourteenCover.KFirst

/-!
# The K part of the overlap: soundness of `ovlK`

* `D2 x y θ = K(x, θ) + K(y, θ) − K₂(x, y, θ)` equals `[ρ_x > 1, ρ_y > 1] (ϖ − min(Φ_x, Φ_y))₊`;
* a lower layer cake bounds it below by levels `t_j = √(1 + 2ϖ j/nlev)`;
* the rotations with both points beyond a level are bounded with the arcs of `sideK`.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Real ENNReal

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### The K integrand of the overlap -/

/-- The K part of the overlap integrand. -/
def D2 (x y : ℂ) (θ : ℝ) : ℝ := KIntegrand (x, θ) + KIntegrand (y, θ) - K2Integrand ((x, y), θ)

lemma D2_eq (x y : ℂ) (θ : ℝ) : D2 x y θ =
    if 1 < rho x θ ∧ 1 < rho y θ then max (price θ - min (PhiF θ (rho x θ)) (PhiF θ (rho y θ))) 0
    else 0 := by
  unfold D2 KIntegrand K2Integrand
  simp only
  by_cases h1 : 1 < rho x θ <;> by_cases h2 : 1 < rho y θ
  · rw [if_pos h1, if_pos h2, if_pos (Or.inl h1), if_pos ⟨h1, h2⟩]
    rcases le_total (rho x θ) (rho y θ) with h | h
    · rw [max_eq_right h, min_eq_left (PhiF_mono θ h)]; ring
    · rw [max_eq_left h, min_eq_right (PhiF_mono θ h)]; ring
  · rw [if_pos h1, if_neg h2, if_pos (Or.inl h1), if_neg (fun h => h2 h.2)]
    rw [max_eq_left (le_trans (not_lt.mp h2) h1.le)]; ring
  · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), if_neg (fun h => h1 h.1)]
    rw [max_eq_right (le_trans (not_lt.mp h1) h2.le)]; ring
  · rw [if_neg h1, if_neg h2, if_neg (by tauto), if_neg (by tauto)]; ring

lemma D2_nonneg (x y : ℂ) (θ : ℝ) : 0 ≤ D2 x y θ := by
  rw [D2_eq]; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma abs_D2_le (x y : ℂ) (θ : ℝ) : |D2 x y θ| ≤ 3 := by
  have h1 := KIntegrand_le_price' x θ
  have h2 := KIntegrand_le_price' y θ
  have h3 := K2Integrand_nonneg ((x, y), θ)
  have h4 := K2Integrand_le_price ((x, y), θ)
  have h5 := price_le θ
  unfold D2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> simp only at h4 <;> linarith

lemma measurable_D2_rot (v w : ℂ) :
    Measurable (Function.uncurry fun α θ => D2 (rot α v) (rot α w) θ) := by
  have h1 := measurable_KI_rot v
  have h2 := measurable_KI_rot w
  have h3 : Measurable fun p : ℝ × ℝ => K2Integrand ((rot p.1 v, rot p.1 w), p.2) :=
    measurable_K2Integrand.comp ((((continuous_rot v).measurable.comp measurable_fst).prod_mk
      ((continuous_rot w).measurable.comp measurable_fst)).prod_mk measurable_snd)
  exact (h1.add h2).sub h3

/-! ### A lower layer cake -/

lemma count_lo (p m N : ℝ) (hp : 0 ≤ p) (hN : 0 < N) : ∀ n : ℕ,
    ((∑ j ∈ range n, if p * j / N < m then (1 : ℝ) else 0) = n ∨
      m ≤ p * (∑ j ∈ range n, if p * j / N < m then (1 : ℝ) else 0) / N) ∧
    (∑ j ∈ range n, if p * j / N < m then (1 : ℝ) else 0) ≤ n
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := count_lo p m N hp hN n
    rw [sum_range_succ]
    set c := ∑ j ∈ range n, if p * j / N < m then (1 : ℝ) else 0 with hc
    push_cast
    rcases ih1 with h | h
    · by_cases hm : p * n / N < m
      · rw [if_pos hm]; exact ⟨Or.inl (by rw [h]), by linarith⟩
      · rw [if_neg hm, add_zero]
        refine ⟨Or.inr (by rw [h]; linarith [not_lt.mp hm]), by linarith⟩
    · have hle : p * c / N ≤ p * n / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih2 hp) hN.le
      have hm : ¬ p * n / N < m := by linarith
      rw [if_neg hm, add_zero]
      exact ⟨Or.inr h, by linarith⟩

/-- **Lower layer cake.** -/
lemma layer_cake_lo (p m : ℝ) (hp : 0 ≤ p) (nlev : ℕ) (hn : 0 < nlev) (J : ℕ) (hJ : J ≤ nlev)
    (b : ℕ → ℝ) (hb0 : ∀ j < J, 0 ≤ b j) (hb : ∀ j < J, p * j / nlev < m → 1 ≤ b j)
    (hcut : J < nlev → m ≤ p * J / nlev) :
    (p / nlev) * (nlev - ∑ j ∈ range J, b j) ≤ max (p - m) 0 := by
  have hN : (0 : ℝ) < nlev := by exact_mod_cast hn
  obtain ⟨hc, -⟩ := count_lo p m nlev hp hN J
  set c := ∑ j ∈ range J, if p * j / nlev < m then (1 : ℝ) else 0 with hcdef
  have hbc : c ≤ ∑ j ∈ range J, b j := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    split_ifs with h
    · exact hb j hj' h
    · exact hb0 j hj'
  have hpn : 0 ≤ p / nlev := div_nonneg hp hN.le
  have key : (p / nlev) * (nlev - c) ≤ max (p - m) 0 := by
    rcases hc with hc | hc
    · rw [hc]
      rcases Nat.lt_or_ge J nlev with hlt | hge
      · have h1 := hcut hlt
        have e : (p / nlev) * ((nlev : ℝ) - J) = p - p * J / nlev := by field_simp; ring
        rw [e]; exact le_max_of_le_left (by linarith)
      · have : J = nlev := le_antisymm hJ hge
        rw [this, sub_self, mul_zero]; exact le_max_right _ _
    · have e : (p / nlev) * ((nlev : ℝ) - c) = p - p * c / nlev := by field_simp; ring
      rw [e]; exact le_max_of_le_left (by linarith)
  calc (p / nlev) * (nlev - ∑ j ∈ range J, b j) ≤ (p / nlev) * (nlev - c) :=
        mul_le_mul_of_nonneg_left (by linarith) hpn
    _ ≤ max (p - m) 0 := key

lemma PhiF_le_of_rho_le {θ : ℝ} {ρ : ℝ≥0∞} {t : ℝ} (ht : 1 ≤ t) (h : ρ ≤ ENNReal.ofReal t) :
    PhiF θ ρ ≤ (t ^ 2 - 1) / 2 := by
  refine (PhiF_mono θ h).trans ?_
  unfold PhiF
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply max_le _ (by nlinarith)
  have h1 : (min (ENNReal.ofReal t) (ENNReal.ofReal (hexR θ))).toReal ≤ t := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (ENNReal.ofReal t) (ENNReal.ofReal (hexR θ)))
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have h0 : 0 ≤ (min (ENNReal.ofReal t) (ENNReal.ofReal (hexR θ))).toReal := ENNReal.toReal_nonneg
  have := pow_le_pow_left₀ h0 h1 2
  linarith

lemma PhiF_le_hex (θ : ℝ) (ρ : ℝ≥0∞) (hh : 1 ≤ hexR θ) : PhiF θ ρ ≤ (hexR θ ^ 2 - 1) / 2 := by
  unfold PhiF
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply max_le _ (by nlinarith)
  have h1 : (min ρ (ENNReal.ofReal (hexR θ))).toReal ≤ hexR θ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right ρ (ENNReal.ofReal (hexR θ)))
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have h0 : 0 ≤ (min ρ (ENNReal.ofReal (hexR θ))).toReal := ENNReal.toReal_nonneg
  have := pow_le_pow_left₀ h0 h1 2
  linarith

/-- **Pointwise lower bound** of the overlap integrand by levels. -/
lemma D2_ge (x y : ℂ) (θ p : ℝ) (hp : price θ = p) (hp0 : 0 ≤ p) (nlev J : ℕ) (hn : 0 < nlev)
    (hJ : J ≤ nlev) (t : ℕ → ℝ) (ht1 : ∀ j < J, 1 ≤ t j)
    (ht2 : ∀ j < J, (t j ^ 2 - 1) / 2 = p * j / nlev)
    (hcut : J < nlev → ∀ ρ : ℝ≥0∞, PhiF θ ρ ≤ p * J / nlev) :
    (p / nlev) * (nlev * (if 1 < rho x θ ∧ 1 < rho y θ then (1 : ℝ) else 0) -
      ∑ j ∈ range J, (if ENNReal.ofReal (t j) < rho x θ ∧ ENNReal.ofReal (t j) < rho y θ
        then (1 : ℝ) else 0)) ≤ D2 x y θ := by
  have hN : (0 : ℝ) < nlev := by exact_mod_cast hn
  rw [D2_eq, hp]
  by_cases hC : 1 < rho x θ ∧ 1 < rho y θ
  · rw [if_pos hC, if_pos hC, mul_one]
    apply layer_cake_lo p _ hp0 nlev hn J hJ
    · intro j _; split_ifs <;> norm_num
    · intro j hj hlt
      rw [if_pos]
      refine ⟨?_, ?_⟩
      · by_contra hle
        have := PhiF_le_of_rho_le (θ := θ) (ht1 j hj) (not_lt.mp hle)
        have := min_le_left (PhiF θ (rho x θ)) (PhiF θ (rho y θ))
        linarith [ht2 j hj]
      · by_contra hle
        have := PhiF_le_of_rho_le (θ := θ) (ht1 j hj) (not_lt.mp hle)
        have := min_le_right (PhiF θ (rho x θ)) (PhiF θ (rho y θ))
        linarith [ht2 j hj]
    · intro hlt
      exact (min_le_left _ _).trans (hcut hlt _)
  · rw [if_neg hC, if_neg hC, mul_zero, zero_sub]
    have : 0 ≤ ∑ j ∈ range J, (if ENNReal.ofReal (t j) < rho x θ ∧ ENNReal.ofReal (t j) < rho y θ
        then (1 : ℝ) else 0) := sum_nonneg fun j _ => by split_ifs <;> norm_num
    have : 0 ≤ p / nlev := div_nonneg hp0 hN.le
    nlinarith

/-! ### Measures of events of rotations -/

/-- **Upper bound** of the rotations of an event by a periodic set of grid values. -/
lemma integral_event_le_vol {E : Set ℝ} (hE : MeasurableSet E) {S : Set ℝ} (hS : MeasurableSet S)
    (hper : ∀ x : ℝ, x + (G : ℝ) ∈ S ↔ x ∈ S) (N : Set ℝ) (hN : N.Countable) (φ : ℝ)
    (h : ∀ α ∈ E, α ∉ N → gridOf (α + φ) ∈ S) :
    ∫ α in (0 : ℝ)..(2 * π), E.indicator 1 α ≤ (2 * π / G) * (volume (S ∩ Ico 0 (G : ℝ))).toReal := by
  rw [← integral_indicator_gridOf hS hper φ]
  have hmS : Measurable fun α : ℝ => S.indicator (1 : ℝ → ℝ) (gridOf (α + φ)) :=
    (measurable_one.indicator hS).comp (measurable_gridOf_add φ)
  have hint2 : IntervalIntegrable (fun α => S.indicator (1 : ℝ → ℝ) (gridOf (α + φ))) volume 0 (2 * π) :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmS.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by by_cases hα : gridOf (α + φ) ∈ S <;> simp [hα])
  apply intervalIntegral.integral_mono_ae_restrict (by positivity) (intervalIntegrable_ind hE) hint2
  have : ∀ᵐ α ∂volume, α ∉ N := by
    rw [ae_iff]; simpa using hN.measure_zero volume
  refine ae_restrict_of_ae (this.mono fun α hα => ?_)
  dsimp only
  by_cases hαE : α ∈ E
  · rw [indicator_of_mem hαE, indicator_of_mem (h α hαE hα)]; exact le_of_eq rfl
  · rw [indicator_of_not_mem hαE]
    by_cases hs : gridOf (α + φ) ∈ S <;> simp [hs]

lemma latAngles_eq (w : ℂ) : latAngles w = {α : ℝ | ∃ m n : ℤ, rot α w = latticePt m n} := rfl

/-- The events of the levels. -/
def Ev (v w : ℂ) (θ t : ℝ) : Set ℝ :=
  {α : ℝ | ENNReal.ofReal t < rho (rot α v) θ ∧ ENNReal.ofReal t < rho (rot α w) θ}

lemma measurableSet_Ev (v w : ℂ) (θ t : ℝ) : MeasurableSet (Ev v w θ t) :=
  (measurableSet_rho_gt v θ t).inter (measurableSet_rho_gt w θ t)

/-! ### The families of `sideK` -/

/-- The outer family (`t = 1`) of a `θ`-arc. -/
def holO (r1 r2 k0 k1 : ℤ) : Option ArcL :=
  (family r1 r2 (thetaBox k0 k1 SC SC).1 (thetaBox k0 k1 SC SC).2.1 (thetaBox k0 k1 SC SC).2.2.1
    (thetaBox k0 k1 SC SC).2.2.2 SC SC false true (some (k0, k1))).outer

/-- The inner family of a level, disk radii `[tlo, thi]`. -/
def levI (r1 r2 k0 k1 tlo thi : ℤ) : Option ArcL :=
  (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1 (thetaBox k0 k1 tlo thi).2.2.1
    (thetaBox k0 k1 tlo thi).2.2.2 tlo thi true false (some (k0, k1))).inner

/-- The may-avoid arcs of the level `j`. -/
def levD (r1 r2 nlev k0 k1 P j : ℤ) : Option ArcL :=
  (levI r1 r2 k0 k1 (tloL P nlev j) (thiL P nlev j)).map compl

lemma levs_succ (r1 r2 nlev k0 k1 P cmin j : ℤ) (n : ℕ) :
    sideK.levs r1 r2 nlev k0 k1 P cmin j (n + 1) =
      if SC * SC < tloL P nlev j * cmin then []
      else levD r1 r2 nlev k0 k1 P j :: sideK.levs r1 r2 nlev k0 k1 P cmin (j + 1) n := by
  rw [sideK.levs.eq_2]; rfl

lemma subs_cons (ga gb : ℤ) (x y : Option ArcL) (xs ys : List (Option ArcL)) :
    ovlK.subs ga gb (x :: xs) (y :: ys) = interUp x y ga gb + ovlK.subs ga gb xs ys := rfl

lemma subs_levs (a1 a2 b1 b2 nlev k0 k1 P cmin ga gb : ℤ) : ∀ (n : ℕ) (j : ℤ), ∃ J ≤ n,
    ovlK.subs ga gb (sideK.levs a1 a2 nlev k0 k1 P cmin j n) (sideK.levs b1 b2 nlev k0 k1 P cmin j n) =
      ∑ i ∈ range J, interUp (levD a1 a2 nlev k0 k1 P (j + i)) (levD b1 b2 nlev k0 k1 P (j + i)) ga gb ∧
    (J < n → SC * SC < tloL P nlev (j + J) * cmin)
  | 0, j => ⟨0, le_rfl, by rw [sideK.levs.eq_1, sideK.levs.eq_1]; rfl, fun h => absurd h (lt_irrefl 0)⟩
  | n + 1, j => by
    rw [levs_succ, levs_succ]
    by_cases h : SC * SC < tloL P nlev j * cmin
    · rw [if_pos h, if_pos h]
      exact ⟨0, Nat.zero_le _, rfl, fun _ => by simpa using h⟩
    · rw [if_neg h, if_neg h]
      obtain ⟨J, hJ, e, h2⟩ := subs_levs a1 a2 b1 b2 nlev k0 k1 P cmin ga gb n (j + 1)
      refine ⟨J + 1, by omega, ?_, ?_⟩
      · rw [subs_cons, e, sum_range_succ']
        have : ∀ i : ℕ, j + 1 + (i : ℤ) = j + ((i + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
        simp only [this, Nat.cast_zero, add_zero]
        ring
      · intro hlt
        have := h2 (by omega)
        rwa [show j + 1 + (J : ℤ) = j + ((J + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-! ### The events of the first term and of the levels -/

lemma one_eq_sc : sc SC = 1 := by unfold sc; rw [div_self SC_pos.ne']

/-- **Lower bound of the rotations with both points beyond `1`.** -/
theorem ev_first_ge {a1 a2 b1 b2 k0 k1 : ℤ} (Da : DirData a1 a2 k0 k1 SC SC) (Db : DirData b1 b2 k0 k1 SC SC)
    {O1 O2 : ArcL} (hO1 : holO a1 a2 k0 k1 = some O1) (hO2 : holO b1 b2 k0 k1 = some O2)
    {v w : ℂ} (hv : v ≠ 0) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : w ≠ 0) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {θ : ℝ} (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1)
    {ga gb : ℤ} {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    (2 * π / G) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ) ≤
      ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ 1).indicator 1 α := by
  have hSZ := SC_posZ
  obtain ⟨m1, s1⟩ := (Da.spec (wi := false) (wo := true) (fun h => by simp at h) (fun _ => hSZ)).2 rfl O1 hO1
  obtain ⟨m2, s2⟩ := (Db.spec (wi := false) (wo := true) (fun h => by simp at h) (fun _ => hSZ)).2 rfl O2 hO2
  have hFv := Da.fadm hv hv1 hv2 hθ0 hθ1 one_pos one_eq_sc.le one_eq_sc.ge
  have hFw := Db.fadm hw hw1 hw2 hθ0 hθ1 one_pos one_eq_sc.le one_eq_sc.ge
  have mc1 := compl_merged m1
  have msh := shiftL_merged (compl O2) ga gb false
  rw [← volume_inter mc1 msh]
  refine le_integral_event (measurableSet_Ev v w θ 1) _
    ((measurableSet_setC _).inter (measurableSet_setC _))
    (fun x => by
      simp only [mem_inter_iff]
      rw [show x + (G : ℝ) = x + ((1 : ℤ) : ℝ) * G by simp, setC_periodic, setC_periodic])
    ({α : ℝ | gridOf (α + φ) + 0 ∈ ends O1} ∪ {α : ℝ | gridOf (α + φ) + γ ∈ ends O2})
    ((countable_gridOf_preimage (ends_countable O1) φ 0).union
      (countable_gridOf_preimage (ends_countable O2) φ γ)) φ ?_
  intro α hS hN
  simp only [mem_union, mem_setOf_eq, add_zero, not_or] at hN
  obtain ⟨hS1, hS2⟩ := hS
  refine ⟨?_, ?_⟩
  · apply lt_rho_of_avoid zero_le_one
    intro m n
    have := s1 _ (not_setC_of_compl m1 hS1 hN.1) m n ‖v‖ _ 1 hFv
    rwa [← hrv, center_eq] at this
  · apply lt_rho_of_avoid zero_le_one
    have h3 := shiftL_shrink hS2 hγ0 hγ1
    intro m n
    have := s2 _ (not_setC_of_compl m2 h3 hN.2) m n ‖w‖ _ 1 hFw
    rwa [← hrw, center_eq] at this

/-- **Upper bound of the rotations with both points beyond a level `t`.** -/
theorem ev_level_le {a1 a2 b1 b2 k0 k1 tlo thi : ℤ} (Da : DirData a1 a2 k0 k1 tlo thi)
    (Db : DirData b1 b2 k0 k1 tlo thi) (htlo : 0 < tlo)
    {v w : ℂ} (hv : v ≠ 0) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : w ≠ 0) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {θ t : ℝ} (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1) (ht1 : sc tlo ≤ t) (ht2 : t ≤ sc thi)
    {ga gb : ℤ} (hg : ga ≤ gb) {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ t).indicator 1 α ≤
      (2 * π / G) * (interUp ((levI a1 a2 k0 k1 tlo thi).map compl)
        ((levI b1 b2 k0 k1 tlo thi).map compl) ga gb : ℝ) := by
  have ht : 0 < t := lt_of_lt_of_le (sc_pos htlo) ht1
  have hFv := Da.fadm hv hv1 hv2 hθ0 hθ1 ht ht1 ht2
  have hFw := Db.fadm hw hw1 hw2 hθ0 hθ1 ht ht1 ht2
  obtain ⟨hok1, hm1⟩ := (Da.spec (wi := true) (wo := false) (fun _ => htlo) (fun h => by simp at h)).1 rfl
  obtain ⟨hok2, hm2⟩ := (Db.spec (wi := true) (wo := false) (fun _ => htlo) (fun h => by simp at h)).1 rfl
  -- a point of a disk is not beyond the level
  have keyv : ∀ α : ℝ, α ∉ latAngles v → (∃ m n : ℤ, ‖ptR ‖v‖ (gridOf (α + φ)) -
      (⟨t * Real.cos θ, t * Real.sin θ⟩ + latticePt m n)‖ ≤ t) →
      ¬ ENNReal.ofReal t < rho (rot α v) θ := by
    rintro α hα ⟨m, n, h⟩ hlt
    rw [← hrv, center_eq] at h
    have hne : rot α v - latticePt m n ≠ 0 := fun h0 => hα ⟨m, n, sub_eq_zero.mp h0⟩
    exact absurd (rho_le_of_disk ht.le h hne) (not_le.mpr hlt)
  have keyw : ∀ α : ℝ, α ∉ latAngles w → (∃ m n : ℤ, ‖ptR ‖w‖ (gridOf (α + φ) + γ) -
      (⟨t * Real.cos θ, t * Real.sin θ⟩ + latticePt m n)‖ ≤ t) →
      ¬ ENNReal.ofReal t < rho (rot α w) θ := by
    rintro α hα ⟨m, n, h⟩ hlt
    rw [← hrw, center_eq] at h
    have hne : rot α w - latticePt m n ≠ 0 := fun h0 => hα ⟨m, n, sub_eq_zero.mp h0⟩
    exact absurd (rho_le_of_disk ht.le h hne) (not_le.mpr hlt)
  revert hok1 hm1 hok2 hm2
  unfold levI
  generalize (family a1 a2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
    (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi true false (some (k0, k1))).inner = o1
  generalize (family b1 b2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
    (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi true false (some (k0, k1))).inner = o2
  intro hok1 hm1 hok2 hm2
  cases o1 with
  | none =>
    simp only [Option.map_none', interUp, Int.cast_zero, mul_zero]
    exact le_of_eq (integral_event_null (latAngles v) (latAngles_countable hv) (fun α hα => by
      by_contra hn
      exact keyv α hn (hok1 _ ‖v‖ _ t hFv) hα.1))
  | some l1 =>
    cases o2 with
    | none =>
      simp only [Option.map_none', Option.map_some', interUp, Int.cast_zero, mul_zero]
      exact le_of_eq (integral_event_null (latAngles w) (latAngles_countable hw) (fun α hα => by
        by_contra hn
        exact keyw α hn (hok2 _ ‖w‖ _ t hFw) hα.2))
    | some l2 =>
      simp only [Option.map_some', interUp]
      have ml1 := hm1 l1 rfl
      have ml2 := hm2 l2 rfl
      have mc1 := compl_merged ml1
      have mc2 := compl_merged ml2
      have msh := shiftL_merged (compl l2) ga gb true
      rw [← volume_inter mc1 msh]
      refine integral_event_le_vol (measurableSet_Ev v w θ t)
        ((measurableSet_setC _).inter (measurableSet_setC _))
        (fun x => by
          simp only [mem_inter_iff]
          rw [show x + (G : ℝ) = x + ((1 : ℤ) : ℝ) * G by simp, setC_periodic, setC_periodic])
        (latAngles v ∪ latAngles w) ((latAngles_countable hv).union (latAngles_countable hw)) φ ?_
      intro α hα hN
      simp only [mem_union, not_or] at hN
      refine ⟨compl_of_not_setC ml1 (fun hg => keyv α hN.1 (hok1.2 _ hg ‖v‖ _ t hFv) hα.1), ?_⟩
      have h2 : gridOf (α + φ) + γ ∈ setC (compl l2) :=
        compl_of_not_setC ml2 (fun hg => keyw α hN.2 (hok2.2 _ hg ‖w‖ _ t hFw) hα.2)
      exact shiftL_grow hg (fun p hp => (mc2.norm p hp).2.1) h2 hγ0 hγ1

/-! ### The bound of one direction -/

/-- The first term of `ovlK`. -/
def firstK (nlev ga gb : ℤ) (h1 h2 : Option ArcL) : ℤ :=
  match h1, h2 with
  | some x, some y => nlev * interM x (shiftL y ga gb false)
  | _, _ => 0

/-- The rotation average of the overlap integrand in the direction `θ`. -/
def FK2 (v w : ℂ) (θ : ℝ) : ℝ := ∫ α in (0 : ℝ)..(2 * π), D2 (rot α v) (rot α w) θ

lemma intervalIntegrable_D2 (v w : ℂ) (θ : ℝ) :
    IntervalIntegrable (fun α => D2 (rot α v) (rot α w) θ) volume 0 (2 * π) := by
  have hm : Measurable fun α => D2 (rot α v) (rot α w) θ :=
    (measurable_D2_rot v w).of_uncurry_right
  apply (intervalIntegrable_const (c := (3 : ℝ))).mono_fun hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun α => by
    simpa [Real.norm_eq_abs] using abs_D2_le (rot α v) (rot α w) θ

lemma FK2_nonneg (v w : ℂ) (θ : ℝ) : 0 ≤ FK2 v w θ :=
  intervalIntegral.integral_nonneg (by positivity) (fun α _ => D2_nonneg _ _ _)

lemma ang_mono' {a b : ℤ} (h : a ≤ b) : ang a ≤ ang b := by
  unfold ang
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  have hpi := Real.pi_pos
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left this hpi.le

lemma ang_eq (K : ℤ) : ang K = π * K / 754974720 := rfl

/-- The lower bound of the cosine of the fold angle on a `θ`-arc of `[0, π/3]`. -/
lemma foldCos_le {k0 k1 : ℤ} (hk0 : 0 ≤ k0) (hk : k0 ≤ k1) (hk1 : k1 ≤ 251658240) {θ : ℝ}
    (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1) :
    ((foldCos k0 k1).1 : ℝ) ≤ SC * Real.cos (foldAngle θ) ∧ 0 < Real.cos (foldAngle θ) := by
  have hpi := Real.pi_pos
  have hθ : 0 ≤ θ := le_trans (by rw [ang_eq]; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                  positivity) hθ0
  have hθ3 : θ ≤ π / 3 := hθ1.trans (by
    have := ang_mono' hk1
    rw [show ang 251658240 = π / 3 by rw [ang_eq]; ring] at this; exact this)
  have hf0 := foldAngle_nonneg θ
  have hf6 := foldAngle_le θ
  have hcos : 0 < Real.cos (foldAngle θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- the fold angle is at most `π/3 − θ`, and equals `θ` below `π/6`
  have hfa : foldAngle θ ≤ π / 3 - θ ∧ (θ ≤ π / 6 → foldAngle θ = θ) := by
    rcases le_total θ (π / 6) with h | h
    · rw [foldAngle_small hθ h]; exact ⟨by linarith, fun _ => rfl⟩
    · have hnear : |θ - ((1 : ℤ) : ℝ) * (π / 3)| ≤ π / 6 := by
        rw [abs_le]; push_cast; constructor <;> linarith
      rw [foldAngle_eq_of_near θ 1 hnear]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      refine ⟨by linarith, fun h' => ?_⟩
      have : θ = π / 6 := le_antisymm h' h
      rw [this]; ring
  refine ⟨?_, hcos⟩
  unfold foldCos
  split_ifs with h
  · have hk1' : ang k1 ≤ π / 6 := by
      have := ang_mono' h
      rwa [show ang 125829120 = π / 6 by rw [ang_eq]; ring] at this
    rw [hfa.2 (hθ1.trans hk1')]
    have c1 := (cosZ_spec k1).1
    have c2 : Real.cos (ang k1) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith) hθ1
    have := SC_pos
    nlinarith
  · have e : ang (251658240 - k0) = π / 3 - ang k0 := by rw [ang_eq, ang_eq]; push_cast; ring
    have hle : foldAngle θ ≤ ang (251658240 - k0) := by rw [e]; linarith [hfa.1]
    have hk0' : ang (251658240 - k0) ≤ π := by
      rw [e]; have : 0 ≤ ang k0 := by rw [ang_eq]; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                      positivity
      linarith
    have c1 := (cosZ_spec (251658240 - k0)).1
    have c2 : Real.cos (ang (251658240 - k0)) ≤ Real.cos (foldAngle θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hf0 hk0' hle
    have := SC_pos
    nlinarith

lemma levOK_spec {P nlev : ℤ} (h : levOK P nlev = true) {j : ℕ} (hj : j < nlev.toNat) :
    0 < tloL P nlev j ∧ thiL P nlev j ≤ 2 ^ 31 := by
  unfold levOK at h
  rw [List.all_eq_true] at h
  have := h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

lemma tLev_levels {P nlev : ℤ} (hP : 0 ≤ P) (hn : 0 < nlev) (j : ℕ) :
    sc (tloL P nlev j) ≤ tLev P j nlev ∧ tLev P j nlev ≤ sc (thiL P nlev j) ∧ 1 ≤ tLev P j nlev ∧
    (tLev P j nlev ^ 2 - 1) / 2 = (P : ℝ) / 2 ^ 40 * j / nlev := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h1 : tLev P ((0 : ℕ) : ℤ) nlev = 1 := by unfold tLev; simp
    have h2 : tloL P nlev ((0 : ℕ) : ℤ) = SC := by unfold tloL; simp
    have h3 : thiL P nlev ((0 : ℕ) : ℤ) = SC := by unfold thiL; simp
    rw [h1, h2, h3, one_eq_sc]
    simp
  · have hj0 : ((j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
    have h2 : tloL P nlev j = kLo P j nlev := by unfold tloL kLo; rw [if_neg hj0]
    have h3 : thiL P nlev j = kHi P j nlev := by unfold thiL kHi; rw [if_neg hj0]
    obtain ⟨a1, a2, a3, a4⟩ := tLev_bounds (j := j) hP (by positivity) hn
    rw [h2, h3]
    refine ⟨a1, a2, a3, ?_⟩
    rw [a4]
    have : (0 : ℝ) < nlev := by exact_mod_cast hn
    field_simp
    ring

lemma ind_Ev (v w : ℂ) (θ t α : ℝ) :
    (if ENNReal.ofReal t < rho (rot α v) θ ∧ ENNReal.ofReal t < rho (rot α w) θ then (1 : ℝ) else 0) =
      (Ev v w θ t).indicator 1 α := by
  by_cases h : ENNReal.ofReal t < rho (rot α v) θ ∧ ENNReal.ofReal t < rho (rot α w) θ
  · rw [if_pos h, indicator_of_mem (show α ∈ Ev v w θ t from h)]; rfl
  · rw [if_neg h, indicator_of_not_mem (show α ∉ Ev v w θ t from h)]

lemma ind_Ev1 (v w : ℂ) (θ α : ℝ) :
    (if 1 < rho (rot α v) θ ∧ 1 < rho (rot α w) θ then (1 : ℝ) else 0) = (Ev v w θ 1).indicator 1 α := by
  rw [← ind_Ev, ENNReal.ofReal_one]

set_option maxHeartbeats 1000000 in
/-- **The overlap bound of one direction.** -/
theorem FK2_ge {a1 a2 b1 b2 P nlev k0 k1 ga gb : ℤ}
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (ha2 : a2 ≤ 2 ^ 40) (hb0 : 0 ≤ b1) (hb : b1 ≤ b2) (hb2 : b2 ≤ 2 ^ 40)
    (hP : 0 ≤ P) (hn : 0 < nlev) (hlev : levOK P nlev = true)
    (hk0 : 0 ≤ k0) (hk : k0 ≤ k1) (hk1 : k1 ≤ 251658240) (hg : ga ≤ gb)
    {v w : ℂ} (hv : v ≠ 0) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : w ≠ 0) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {φ γ θ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ))
    (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1) (hprice : price θ = (P : ℝ) / 2 ^ 40) :
    (2 * π / G) * ((P : ℝ) / 2 ^ 40 / nlev) *
      ((max 0 (firstK nlev ga gb ((holO a1 a2 k0 k1).map compl) ((holO b1 b2 k0 k1).map compl) -
        ovlK.subs ga gb (sideK.levs a1 a2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)
          (sideK.levs b1 b2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)) : ℤ) : ℝ) ≤ FK2 v w θ := by
  have hS := SC_pos
  have hSZ := SC_posZ
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  have hpi := Real.pi_pos
  set p : ℝ := (P : ℝ) / 2 ^ 40 with hp
  have hp0 : 0 ≤ p := by rw [hp]; have : (0 : ℝ) ≤ P := by exact_mod_cast hP
                         positivity
  have hN : (nlev.toNat : ℤ) = nlev := Int.toNat_of_nonneg hn.le
  have hNR : ((nlev.toNat : ℕ) : ℝ) = (nlev : ℝ) := by exact_mod_cast hN
  obtain ⟨hcf, hcos⟩ := foldCos_le hk0 hk hk1 hθ0 hθ1
  obtain ⟨J, hJ, hsubs, hcut⟩ := subs_levs a1 a2 b1 b2 nlev k0 k1 P (foldCos k0 k1).1 ga gb nlev.toNat 0
  simp only [zero_add] at hsubs hcut
  have hk1G : k1 ≤ G4 := hk1.trans (by rw [G4]; norm_num)
  have Da1 : DirData a1 a2 k0 k1 SC SC := ⟨hk0, hk, hk1G, ha0, ha, ha2, hSZ.le, le_rfl, by rw [SC_eq]; norm_num⟩
  have Db1 : DirData b1 b2 k0 k1 SC SC := ⟨hk0, hk, hk1G, hb0, hb, hb2, hSZ.le, le_rfl, by rw [SC_eq]; norm_num⟩
  -- the levels
  have lev : ∀ i < J, DirData a1 a2 k0 k1 (tloL P nlev i) (thiL P nlev i) ∧
      DirData b1 b2 k0 k1 (tloL P nlev i) (thiL P nlev i) ∧ 0 < tloL P nlev i ∧
      sc (tloL P nlev i) ≤ tLev P i nlev ∧ tLev P i nlev ≤ sc (thiL P nlev i) ∧ 1 ≤ tLev P i nlev ∧
      (tLev P i nlev ^ 2 - 1) / 2 = p * i / nlev := by
    intro i hi
    obtain ⟨l1, l2⟩ := levOK_spec hlev (j := i) (by omega)
    obtain ⟨t1, t2, t3, t4⟩ := tLev_levels hP hn i
    have hlh : tloL P nlev i ≤ thiL P nlev i := by
      have : sc (tloL P nlev i) ≤ sc (thiL P nlev i) := t1.trans t2
      exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
    exact ⟨⟨hk0, hk, hk1G, ha0, ha, ha2, l1.le, hlh, l2⟩, ⟨hk0, hk, hk1G, hb0, hb, hb2, l1.le, hlh, l2⟩,
      l1, t1, t2, t3, t4⟩
  -- the cut level
  have hcutΦ : J < nlev.toNat → ∀ ρ : ℝ≥0∞, PhiF θ ρ ≤ p * J / nlev := by
    intro hlt ρ
    have hc := hcut hlt
    obtain ⟨l1, _⟩ := levOK_spec hlev hlt
    obtain ⟨t1, _, _, t4⟩ := tLev_levels hP hn J
    have hcR : (SC : ℝ) * SC < (tloL P nlev J : ℝ) * (foldCos k0 k1).1 := by exact_mod_cast hc
    have htlo0 : (0 : ℝ) < tloL P nlev J := by exact_mod_cast l1
    have h1 : (SC : ℝ) * SC < tloL P nlev J * (SC * Real.cos (foldAngle θ)) :=
      hcR.trans_le (mul_le_mul_of_nonneg_left hcf htlo0.le)
    have h2 : 1 < sc (tloL P nlev J) * Real.cos (foldAngle θ) := by
      unfold sc
      rw [div_mul_eq_mul_div, lt_div_iff₀ hS]
      nlinarith
    have h3 : 1 < tLev P J nlev * Real.cos (foldAngle θ) :=
      h2.trans_le (mul_le_mul_of_nonneg_right t1 hcos.le)
    have hh : hexR θ < tLev P J nlev := by
      unfold hexR; rw [div_lt_iff₀ hcos]; linarith
    have h4 := PhiF_le_hex θ ρ (hexR_ge_one θ)
    have hh1 := hexR_ge_one θ
    have h5 : hexR θ ^ 2 < tLev P J nlev ^ 2 := by nlinarith
    rw [hp]
    linarith [t4]
  -- pointwise
  have hpt : ∀ α, (p / nlev) * (nlev * (Ev v w θ 1).indicator 1 α -
      ∑ i ∈ range J, (Ev v w θ (tLev P i nlev)).indicator 1 α) ≤ D2 (rot α v) (rot α w) θ := by
    intro α
    have h := D2_ge (rot α v) (rot α w) θ p hprice hp0 nlev.toNat J (by omega) hJ (fun i => tLev P i nlev)
      (fun i hi => (lev i hi).2.2.2.2.2.1) (fun i hi => by rw [hNR]; exact (lev i hi).2.2.2.2.2.2)
      (fun hlt ρ => by rw [hNR]; exact hcutΦ hlt ρ)
    rw [hNR, ind_Ev1] at h
    simp only [ind_Ev] at h
    exact h
  -- integration
  have hmE0 : MeasurableSet (Ev v w θ 1) := measurableSet_Ev v w θ 1
  have hmE : ∀ i : ℕ, MeasurableSet (Ev v w θ (tLev P i nlev)) := fun i => measurableSet_Ev v w θ _
  have hint : (p / nlev) * (nlev * (∫ α in (0 : ℝ)..(2 * π), (Ev v w θ 1).indicator 1 α) -
      ∑ i ∈ range J, ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ (tLev P i nlev)).indicator 1 α) ≤ FK2 v w θ := by
    have hI0 := intervalIntegrable_ind hmE0
    have hIs : IntervalIntegrable (fun α => ∑ i ∈ range J, (Ev v w θ (tLev P i nlev)).indicator (1 : ℝ → ℝ) α)
        volume 0 (2 * π) := by
      have := IntervalIntegrable.sum (range J) (fun i _ => intervalIntegrable_ind (hmE i))
      convert this using 1
      ext α; simp [Finset.sum_apply]
    have h1 : ∫ α in (0 : ℝ)..(2 * π), (p / nlev) * (nlev * (Ev v w θ 1).indicator 1 α -
          ∑ i ∈ range J, (Ev v w θ (tLev P i nlev)).indicator 1 α) ≤ FK2 v w θ :=
      intervalIntegral.integral_mono_on (by positivity) (((hI0.const_mul _).sub hIs).const_mul _)
        (intervalIntegrable_D2 v w θ) (fun α _ => hpt α)
    have h2 : ∫ α in (0 : ℝ)..(2 * π), (p / nlev) * (nlev * (Ev v w θ 1).indicator 1 α -
          ∑ i ∈ range J, (Ev v w θ (tLev P i nlev)).indicator 1 α) =
        (p / nlev) * (nlev * (∫ α in (0 : ℝ)..(2 * π), (Ev v w θ 1).indicator 1 α) -
          ∑ i ∈ range J, ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ (tLev P i nlev)).indicator 1 α) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hI0.const_mul _) hIs,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum (fun i _ => intervalIntegrable_ind (hmE i))]
    rw [← h2]; exact h1
  -- the first term
  have hfirst : (2 * π / G) * (firstK nlev ga gb ((holO a1 a2 k0 k1).map compl)
      ((holO b1 b2 k0 k1).map compl) : ℝ) ≤ nlev * ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ 1).indicator 1 α := by
    have h0 : 0 ≤ ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ 1).indicator (1 : ℝ → ℝ) α := by
      apply intervalIntegral.integral_nonneg (by positivity)
      intro α _; by_cases h : α ∈ Ev v w θ 1 <;> simp [h]
    rcases h1 : holO a1 a2 k0 k1 with _ | O1 <;> rcases h2 : holO b1 b2 k0 k1 with _ | O2
    · simp only [Option.map_none', firstK, Int.cast_zero, mul_zero]; positivity
    · simp only [Option.map_none', Option.map_some', firstK, Int.cast_zero, mul_zero]; positivity
    · simp only [Option.map_none', Option.map_some', firstK, Int.cast_zero, mul_zero]; positivity
    · simp only [Option.map_some', firstK]
      have := ev_first_ge Da1 Db1 h1 h2 hv hv1 hv2 hw hw1 hw2 hθ0 hθ1 hγ0 hγ1 hrv hrw
      push_cast
      calc (2 * π / G) * ((nlev : ℝ) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ))
          = nlev * ((2 * π / G) * (interM (compl O1) (shiftL (compl O2) ga gb false) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hn'.le
  -- the levels
  have hlevs : ∑ i ∈ range J, ∫ α in (0 : ℝ)..(2 * π), (Ev v w θ (tLev P i nlev)).indicator 1 α ≤
      (2 * π / G) * ((ovlK.subs ga gb (sideK.levs a1 a2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)
          (sideK.levs b1 b2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat) : ℤ) : ℝ) := by
    rw [hsubs, Int.cast_sum, Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨l1, l2, l3, l4, l5, _, _⟩ := lev i (mem_range.mp hi)
    exact ev_level_le l1 l2 l3 hv hv1 hv2 hw hw1 hw2 hθ0 hθ1 l4 l5 hg hγ0 hγ1 hrv hrw
  -- conclusion
  set X : ℤ := firstK nlev ga gb ((holO a1 a2 k0 k1).map compl) ((holO b1 b2 k0 k1).map compl) -
    ovlK.subs ga gb (sideK.levs a1 a2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)
      (sideK.levs b1 b2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat) with hX
  have hpn : 0 ≤ p / nlev := by positivity
  rcases le_total X 0 with hX0 | hX0
  · rw [max_eq_left hX0]; simp only [Int.cast_zero, mul_zero]; exact FK2_nonneg v w θ
  · rw [max_eq_right hX0]
    refine le_trans ?_ hint
    rw [hX]
    push_cast
    have e : (2 * π / G) * (p / nlev) * ((firstK nlev ga gb ((holO a1 a2 k0 k1).map compl)
        ((holO b1 b2 k0 k1).map compl) : ℝ) - (ovlK.subs ga gb
          (sideK.levs a1 a2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)
          (sideK.levs b1 b2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat) : ℝ)) =
        (p / nlev) * ((2 * π / G) * (firstK nlev ga gb ((holO a1 a2 k0 k1).map compl)
          ((holO b1 b2 k0 k1).map compl) : ℝ) - (2 * π / G) * (ovlK.subs ga gb
          (sideK.levs a1 a2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat)
          (sideK.levs b1 b2 nlev k0 k1 P (foldCos k0 k1).1 0 nlev.toNat) : ℝ)) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hpn
    linarith

/-! ### The price on the arcs -/

lemma ang_bin (b : ℤ) : ang (b * 1048576) = b * binW := by rw [ang_eq]; unfold binW; push_cast; ring

lemma ang_lt_ang {a b : ℤ} (h : ang a < ang b) : a < b := by
  by_contra hc
  exact absurd (ang_mono' (not_lt.mp hc)) (not_le.mpr h)

/-- The price on an arc inside a bin of the fold angle. -/
lemma price_on_arc {k0 k1 : ℤ} (hk0 : 0 ≤ k0) (hk1 : k1 ≤ 251658240)
    (hbin : (k1 ≤ 125829120 ∧ k0 / 1048576 * 1048576 ≤ k0 ∧ k1 ≤ (k0 / 1048576 + 1) * 1048576) ∨
      (125829120 ≤ k0 ∧ (251658240 - k1) / 1048576 * 1048576 ≤ 251658240 - k1 ∧
        251658240 - k0 ≤ ((251658240 - k1) / 1048576 + 1) * 1048576))
    (hb120 : binOf k0 k1 < 120) {θ : ℝ} (h0 : ang k0 < θ) (h1 : θ < ang k1) :
    FourteenCover.price θ = (CA.price (binOf k0 k1) : ℝ) / 2 ^ 40 := by
  have hpi := Real.pi_pos
  have hk : k0 < k1 := ang_lt_ang (h0.trans h1)
  have hθ : 0 ≤ θ := le_trans (by rw [ang_eq]; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                  positivity) h0.le
  have e6 : ang 125829120 = π / 6 := by rw [ang_eq]; ring
  have e3 : ang 251658240 = π / 3 := by rw [ang_eq]; ring
  have hθ3 : θ ≤ π / 3 := h1.le.trans (by rw [← e3]; exact ang_mono' hk1)
  have hfold : FourteenCover.price θ = prB (binOf k0 k1) := by
    unfold FourteenCover.price
    congr 1
    rcases hbin with ⟨hk', hlo, hhi⟩ | ⟨hk', hlo, hhi⟩
    · have hb : binOf k0 k1 = (k0 / 1048576).toNat := by unfold binOf; rw [if_pos hk']
      have hθ6 : θ ≤ π / 6 := h1.le.trans (by rw [← e6]; exact ang_mono' hk')
      rw [foldAngle_small hθ hθ6, hb]
      have hB0 : 0 ≤ k0 / 1048576 := Int.ediv_nonneg hk0 (by norm_num)
      have hcast : (((k0 / 1048576).toNat : ℕ) : ℝ) = ((k0 / 1048576 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hB0]
      apply binIdx_eq (by rw [← hb]; exact hb120)
      · rw [hcast, ← ang_bin]; exact lt_of_le_of_lt (ang_mono' hlo) h0
      · rw [hcast, show ((k0 / 1048576 : ℤ) : ℝ) + 1 = ((k0 / 1048576 + 1 : ℤ) : ℝ) by push_cast; ring,
          ← ang_bin]
        exact lt_of_lt_of_le h1 (ang_mono' hhi)
    · have hk'' : ¬ k1 ≤ 125829120 := by omega
      have hb : binOf k0 k1 = ((251658240 - k1) / 1048576).toNat := by unfold binOf; rw [if_neg hk'']
      have hθ6 : π / 6 ≤ θ := by rw [← e6]; exact le_trans (ang_mono' hk') h0.le
      have hnear : |θ - ((1 : ℤ) : ℝ) * (π / 3)| ≤ π / 6 := by
        rw [abs_le]; push_cast; constructor <;> linarith
      rw [foldAngle_eq_of_near θ 1 hnear, hb]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      have hB0 : 0 ≤ (251658240 - k1) / 1048576 := Int.ediv_nonneg (by omega) (by norm_num)
      have hcast : ((((251658240 - k1) / 1048576).toNat : ℕ) : ℝ) = (((251658240 - k1) / 1048576 : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hB0]
      have ea : ∀ K : ℤ, ang (251658240 - K) = π / 3 - ang K := fun K => by rw [ang_eq, ang_eq]; push_cast; ring
      apply binIdx_eq (by rw [← hb]; exact hb120)
      · rw [hcast, ← ang_bin]
        have := ang_mono' hlo
        rw [ea] at this
        linarith
      · rw [hcast, show (((251658240 - k1) / 1048576 : ℤ) : ℝ) + 1 =
          (((251658240 - k1) / 1048576 + 1 : ℤ) : ℝ) by push_cast; ring, ← ang_bin]
        have := ang_mono' hhi
        rw [ea] at this
        linarith
  rw [hfold]
  unfold prB CA.price
  push_cast
  rfl

/-! ### Fubini and the reduction to `[0, π/3]` -/

/-- The K part of the overlap. -/
def OKf (x y : ℂ) : ℝ := Kfun x + Kfun y - K2fun x y

lemma integrableOn_KI (x : ℂ) : IntegrableOn (fun θ => KIntegrand (x, θ)) (Ico 0 (2 * π)) := by
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
    (measurable_KIntegrand.comp (measurable_const.prod_mk measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using KIntegrand_le_price' x θ

lemma integrableOn_K2I (x y : ℂ) : IntegrableOn (fun θ => K2Integrand ((x, y), θ)) (Ico 0 (2 * π)) := by
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
    (measurable_K2Integrand.comp (measurable_const.prod_mk measurable_id)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun θ => ?_
  have h1 := K2Integrand_nonneg ((x, y), θ)
  have h2 := K2Integrand_le_price ((x, y), θ)
  have h3 := price_le θ
  simp only at h2
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

lemma OKf_eq (x y : ℂ) : OKf x y = ∫ θ in Ico 0 (2 * π), D2 x y θ := by
  unfold OKf Kfun K2fun D2
  have hadd : IntegrableOn (fun θ => KIntegrand (x, θ) + KIntegrand (y, θ)) (Ico 0 (2 * π)) :=
    (integrableOn_KI x).add (integrableOn_KI y)
  rw [integral_sub hadd (integrableOn_K2I x y), integral_add (integrableOn_KI x) (integrableOn_KI y)]

lemma avg_OKf_eq (v w : ℂ) :
    (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OKf (rot α v) (rot α w) =
      (2 * π)⁻¹ * ∫ θ in Ico 0 (2 * π), FK2 v w θ := by
  congr 1
  simp_rw [OKf_eq]
  exact fubini_swap (measurable_D2_rot v w) (fun a b => abs_D2_le _ _ _)

lemma D2_rot_shift (v w : ℂ) (α θ : ℝ) :
    D2 (rot α v) (rot α w) (θ + π / 3) = D2 (rot (α + -(π / 3)) v) (rot (α + -(π / 3)) w) θ := by
  have e : ∀ z : ℂ, rot α z = rot (π / 3) (rot (α + -(π / 3)) z) := by
    intro z; rw [rot_rot]; congr 1; ring
  unfold D2
  rw [e v, e w, KIntegrand_rot, KIntegrand_rot, K2Integrand_rot]

lemma FK2_add_pi3 (v w : ℂ) (θ : ℝ) : FK2 v w (θ + π / 3) = FK2 v w θ := by
  unfold FK2
  simp_rw [D2_rot_shift]
  refine integral_rot_shift (f := fun α => D2 (rot α v) (rot α w) θ) (fun α => ?_) _
  have h1 := rot_periodic v α
  have h2 := rot_periodic w α
  simp only at h1 h2 ⊢
  rw [h1, h2]

lemma measurable_FK2 (v w : ℂ) : Measurable (FK2 v w) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have : FK2 v w = fun θ => ∫ α, (fun α θ => D2 (rot α v) (rot α w) θ) α θ
      ∂(volume.restrict (Ioc 0 (2 * π))) := by
    ext θ; unfold FK2; rw [intervalIntegral.integral_of_le h2π]
  rw [this]
  exact ((measurable_D2_rot v w).stronglyMeasurable.integral_prod_left).measurable

lemma abs_FK2_le (v w : ℂ) (θ : ℝ) : |FK2 v w θ| ≤ 6 * π := by
  unfold FK2
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 3)
    (f := fun α => D2 (rot α v) (rot α w) θ) (fun α _ => by
      simpa [Real.norm_eq_abs] using abs_D2_le (rot α v) (rot α w) θ)
  simp only [Real.norm_eq_abs, sub_zero] at this
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
  linarith

lemma intervalIntegrable_FK2 (v w : ℂ) (a b : ℝ) : IntervalIntegrable (FK2 v w) volume a b :=
  (intervalIntegrable_const (c := 6 * π)).mono_fun (measurable_FK2 v w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using abs_FK2_le v w θ)

lemma FK2_reduce (v w : ℂ) : ∫ θ in Ico 0 (2 * π), FK2 v w θ = 6 * ∫ θ in (0 : ℝ)..(π / 3), FK2 v w θ := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic (FK2 v w) (π / 3) := fun θ => FK2_add_pi3 v w θ
  rw [setIntegral_Ico_eq_interval (by positivity)]
  have h6 := hper.intervalIntegral_add_zsmul_eq 6 0 (fun a b => intervalIntegrable_FK2 v w a b)
  rw [show (0 : ℝ) + (6 : ℤ) • (π / 3) = 2 * π by simp; ring, zero_add] at h6
  rw [h6]
  simp

/-! ### The arcs of `sideK` -/

/-- The data of the arc `q` of `sideK`. -/
def karcOf (r1 r2 step nlev : ℤ) (q : ℕ) : KArc :=
  ⟨step, CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)),
    (holO r1 r2 ((q : ℤ) * step) ((q : ℤ) * step + step)).map compl,
    sideK.levs r1 r2 nlev ((q : ℤ) * step) ((q : ℤ) * step + step)
      (CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)))
      (foldCos ((q : ℤ) * step) ((q : ℤ) * step + step)).1 0 nlev.toNat⟩

lemma sideK_eq (r1 r2 step nlev : ℤ) :
    sideK r1 r2 step nlev = (List.range (251658240 / step).toNat).map (karcOf r1 r2 step nlev) := rfl

lemma ovlK_nil (nlev ga gb : ℤ) : ovlK [] [] nlev ga gb = 0 := rfl

lemma ovlK_map {β : Type*} (F1 F2 : β → KArc) (nlev ga gb : ℤ) : ∀ l : List β,
    ovlK (l.map F1) (l.map F2) nlev ga gb = (l.map fun t => (F1 t).len * (F1 t).P *
      max 0 (firstK nlev ga gb (F1 t).hol (F2 t).hol - ovlK.subs ga gb (F1 t).lev (F2 t).lev)).sum
  | [] => rfl
  | t :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [ovlK.eq_1, ovlK_map F1 F2 nlev ga gb l]
    rfl

lemma list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, list_range_sum f n]
    simp

lemma integral_arcs (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (s : ℤ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..(ang ((n : ℤ) * s)), f θ =
      ∑ q ∈ range n, ∫ θ in (ang ((q : ℤ) * s))..(ang ((q : ℤ) * s + s)), f θ := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun q : ℕ => ang ((q : ℤ) * s)) (n := n) (fun k _ => hf _ _)
  simp only at h
  have e0 : ang (((0 : ℕ) : ℤ) * s) = 0 := by rw [ang_eq]; simp
  rw [e0] at h
  rw [← h]
  refine sum_congr rfl fun q _ => ?_
  congr 2
  push_cast; ring

/-! ### Assembly of the K part -/

lemma levOK_of_check {b : ℕ} (hb : b < 120) {nlev : ℤ} (hn : nlev = 12 ∨ nlev = 20 ∨ nlev = 40) :
    levOK (CA.price b) nlev = true := by
  have h := levelsCheck_ok
  unfold levelsCheck at h
  rw [List.all_eq_true] at h
  have h2 := h b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h2
  rcases hn with rfl | rfl | rfl
  · exact h2 12 (by simp)
  · exact h2 20 (by simp)
  · exact h2 40 (by simp)

lemma price_nonnegZ (b : ℕ) : 0 ≤ CA.price b := by unfold CA.price; positivity

lemma arc_facts {step : ℤ} (hstep : step = 524288 ∨ step = 262144 ∨ step = 131072) {q : ℕ}
    (hq : q < (251658240 / step).toNat) :
    0 ≤ (q : ℤ) * step ∧ (q : ℤ) * step ≤ (q : ℤ) * step + step ∧ (q : ℤ) * step + step ≤ 251658240 ∧
    (((q : ℤ) * step + step ≤ 125829120 ∧ (q : ℤ) * step / 1048576 * 1048576 ≤ (q : ℤ) * step ∧
        (q : ℤ) * step + step ≤ ((q : ℤ) * step / 1048576 + 1) * 1048576) ∨
      (125829120 ≤ (q : ℤ) * step ∧
        (251658240 - ((q : ℤ) * step + step)) / 1048576 * 1048576 ≤ 251658240 - ((q : ℤ) * step + step) ∧
        251658240 - (q : ℤ) * step ≤ ((251658240 - ((q : ℤ) * step + step)) / 1048576 + 1) * 1048576)) ∧
    binOf ((q : ℤ) * step) ((q : ℤ) * step + step) < 120 := by
  rcases hstep with rfl | rfl | rfl <;> (unfold binOf; norm_num at hq ⊢; split_ifs <;> omega)

set_option maxHeartbeats 2000000 in
/-- **Soundness of the K part of the overlap.** -/
theorem ovlK_sound {a1 a2 b1 b2 step nlev ga gb : ℤ}
    (hstep : step = 524288 ∨ step = 262144 ∨ step = 131072) (hnl : nlev = 12 ∨ nlev = 20 ∨ nlev = 40)
    (ha0 : 0 ≤ a1) (ha : a1 ≤ a2) (ha2 : a2 ≤ 2 ^ 40) (hb0 : 0 ≤ b1) (hb : b1 ≤ b2) (hb2 : b2 ≤ 2 ^ 40)
    (hg : ga ≤ gb) {v w : ℂ} (hv : v ≠ 0) (hv1 : sc a1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc a2)
    (hw : w ≠ 0) (hw1 : sc b1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ sc b2)
    {φ γ : ℝ} (hγ0 : (ga : ℝ) ≤ γ) (hγ1 : γ ≤ gb)
    (hrv : ∀ α, rot α v = ptR ‖v‖ (gridOf (α + φ)))
    (hrw : ∀ α, rot α w = ptR ‖w‖ (gridOf (α + φ) + γ)) :
    12 * π * (ovlK (sideK a1 a2 step nlev) (sideK b1 b2 step nlev) nlev ga gb : ℝ) /
        ((G : ℝ) * G * nlev * 2 ^ 40) ≤
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), OKf (rot α v) (rot α w) := by
  have hpi := Real.pi_pos
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  have hn : 0 < nlev := by rcases hnl with rfl | rfl | rfl <;> norm_num
  have hn' : (0 : ℝ) < nlev := by exact_mod_cast hn
  set na := (251658240 / step).toNat with hna
  have hnas : (na : ℤ) * step = 251658240 := by rw [hna]; rcases hstep with rfl | rfl | rfl <;> norm_num
  rw [avg_OKf_eq, FK2_reduce]
  have e3 : π / 3 = ang ((na : ℤ) * step) := by rw [hnas, ang_eq]; ring
  rw [e3, integral_arcs (FK2 v w) (intervalIntegrable_FK2 v w) step na]
  rw [sideK_eq, sideK_eq, ovlK_map, list_range_sum]
  -- term by term
  have key : ∀ q ∈ range na, 12 * π * (((karcOf a1 a2 step nlev q).len * (karcOf a1 a2 step nlev q).P *
      max 0 (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
        ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev) : ℤ) : ℝ) /
        ((G : ℝ) * G * nlev * 2 ^ 40) ≤
      (2 * π)⁻¹ * (6 * ∫ θ in (ang ((q : ℤ) * step))..(ang ((q : ℤ) * step + step)), FK2 v w θ) := by
    intro q hq
    obtain ⟨f0, f1, f2, f3, f4⟩ := arc_facts hstep (mem_range.mp hq)
    have hP := price_nonnegZ (binOf ((q : ℤ) * step) ((q : ℤ) * step + step))
    have hlev := levOK_of_check f4 hnl
    have hbound : ∀ θ ∈ Ioo (ang ((q : ℤ) * step)) (ang ((q : ℤ) * step + step)),
        (2 * π / G) * ((CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)) : ℝ) / 2 ^ 40 / nlev) *
          ((max 0 (firstK nlev ga gb ((holO a1 a2 ((q : ℤ) * step) ((q : ℤ) * step + step)).map compl)
            ((holO b1 b2 ((q : ℤ) * step) ((q : ℤ) * step + step)).map compl) -
            ovlK.subs ga gb (sideK.levs a1 a2 nlev ((q : ℤ) * step) ((q : ℤ) * step + step)
              (CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)))
              (foldCos ((q : ℤ) * step) ((q : ℤ) * step + step)).1 0 nlev.toNat)
              (sideK.levs b1 b2 nlev ((q : ℤ) * step) ((q : ℤ) * step + step)
              (CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)))
              (foldCos ((q : ℤ) * step) ((q : ℤ) * step + step)).1 0 nlev.toNat)) : ℤ) : ℝ) ≤ FK2 v w θ :=
      fun θ hθ => FK2_ge ha0 ha ha2 hb0 hb hb2 hP hn hlev f0 f1 f2 hg hv hv1 hv2 hw hw1 hw2 hγ0 hγ1 hrv hrw
        hθ.1.le hθ.2.le (price_on_arc f0 f2 f3 f4 hθ.1 hθ.2)
    have hI := le_integral_of_Ioo (ang_mono' f1) (intervalIntegrable_FK2 v w _ _) hbound
    revert hI
    change (ang ((q : ℤ) * step + step) - ang ((q : ℤ) * step)) *
        ((2 * π / G) * ((CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)) : ℝ) / 2 ^ 40 / nlev) *
          ((max 0 (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
            ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev) : ℤ) : ℝ)) ≤ _ → _
    generalize max 0 (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
      ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev) = M
    generalize ∫ θ in (ang ((q : ℤ) * step))..(ang ((q : ℤ) * step + step)), FK2 v w θ = I
    intro hI
    have hlen : (karcOf a1 a2 step nlev q).len = step := rfl
    have hPq : (karcOf a1 a2 step nlev q).P = CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)) := rfl
    rw [hlen, hPq]
    generalize CA.price (binOf ((q : ℤ) * step) ((q : ℤ) * step + step)) = P at hI ⊢
    have hd : ang ((q : ℤ) * step + step) - ang ((q : ℤ) * step) = π * step / 754974720 := by
      rw [ang_eq, ang_eq]; push_cast; ring
    rw [hd] at hI
    have e : 12 * π * ((step * P * M : ℤ) : ℝ) / ((G : ℝ) * G * nlev * 2 ^ 40) =
        (2 * π)⁻¹ * (6 * (π * step / 754974720 * ((2 * π / G) * ((P : ℝ) / 2 ^ 40 / nlev) * (M : ℝ)))) := by
      rw [G_real]; push_cast; field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
    linarith
  calc 12 * π * ((∑ q ∈ range na, ((karcOf a1 a2 step nlev q).len * (karcOf a1 a2 step nlev q).P *
        max 0 (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
          ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev)) : ℤ) : ℝ) /
        ((G : ℝ) * G * nlev * 2 ^ 40)
      = ∑ q ∈ range na, 12 * π * (((karcOf a1 a2 step nlev q).len * (karcOf a1 a2 step nlev q).P *
          max 0 (firstK nlev ga gb (karcOf a1 a2 step nlev q).hol (karcOf b1 b2 step nlev q).hol -
            ovlK.subs ga gb (karcOf a1 a2 step nlev q).lev (karcOf b1 b2 step nlev q).lev) : ℤ) : ℝ) /
          ((G : ℝ) * G * nlev * 2 ^ 40) := by
        rw [Int.cast_sum, Finset.mul_sum, Finset.sum_div]
    _ ≤ ∑ q ∈ range na, (2 * π)⁻¹ *
          (6 * ∫ θ in (ang ((q : ℤ) * step))..(ang ((q : ℤ) * step + step)), FK2 v w θ) := sum_le_sum key
    _ = (2 * π)⁻¹ * (6 * ∑ q ∈ range na,
          ∫ θ in (ang ((q : ℤ) * step))..(ang ((q : ℤ) * step + step)), FK2 v w θ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

end FourteenCover
