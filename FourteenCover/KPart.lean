import FourteenCover.MPart
import FourteenCover.TrigBnd

/-!
# The K part: cosine enclosures, direction boxes, level sets of `ρ`, layer cake
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real ENNReal

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### Cosine and sine enclosures on the grid -/

lemma ang_add_G (K q : ℤ) : ang (K + q * G) = ang K + q * (2 * π) := by
  unfold ang; rw [G_eq]; push_cast; ring

lemma cos_ang_emod (K : ℤ) : Real.cos (ang (K % G)) = Real.cos (ang K) := by
  have h : K % G = K + (-(K / G)) * G := by rw [Int.emod_def]; ring
  rw [h, ang_add_G]
  exact Real.cos_add_int_mul_two_pi _ _

theorem cosZ_spec (K : ℤ) : ((cosZ K).1 : ℝ) ≤ SC * Real.cos (ang K) ∧
    SC * Real.cos (ang K) ≤ (cosZ K).2 := by
  unfold cosZ
  have hG : (0 : ℤ) < G := by rw [G_eq]; norm_num
  have h0 := Int.emod_nonneg K hG.ne'
  have h1 := Int.emod_lt_of_pos K hG
  have hc : (Int64.ofInt (K % G)).toInt = K % G :=
    FourteenCover.I64.toInt_ofInt _ (by rw [G_eq] at *; norm_num; omega) (by rw [G_eq] at *; norm_num; omega)
  have := FourteenCover.T64.cosF_has (Int64.ofInt (K % G)) (by rw [hc]; rw [G_eq] at *; omega)
    (by rw [hc]; rw [G_eq] at *; omega)
  rw [hc, cos_ang_emod] at this
  unfold FourteenCover.T64.Has64 at this
  have e : ((SC : ℤ) : ℝ) = (2 : ℝ) ^ 30 := by rw [SC_eq]; norm_num
  rw [e]
  exact this

lemma ang_G4 : ang G4 = π / 2 := by unfold ang G4; ring

theorem sinZ_spec (K : ℤ) : ((sinZ K).1 : ℝ) ≤ SC * Real.sin (ang K) ∧
    SC * Real.sin (ang K) ≤ (sinZ K).2 := by
  unfold sinZ
  have := cosZ_spec (G4 - K)
  have e : Real.cos (ang (G4 - K)) = Real.sin (ang K) := by
    have : ang (G4 - K) = π / 2 - ang K := by rw [← ang_G4]; unfold ang; push_cast; ring
    rw [this, Real.cos_pi_div_two_sub]
  rwa [e] at this

/-- **The box of `t u_θ`.** -/
theorem thetaBox_spec {k0 k1 tlo thi : ℤ} (hk0 : 0 ≤ k0) (hk : k0 ≤ k1) (hk1 : k1 ≤ G4)
    (htlo : 0 ≤ tlo) {t θ : ℝ} (ht1 : sc tlo ≤ t) (ht2 : t ≤ sc thi) (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1) :
    sc (thetaBox k0 k1 tlo thi).1 ≤ t * Real.cos θ ∧ t * Real.cos θ ≤ sc (thetaBox k0 k1 tlo thi).2.1 ∧
    sc (thetaBox k0 k1 tlo thi).2.2.1 ≤ t * Real.sin θ ∧
    t * Real.sin θ ≤ sc (thetaBox k0 k1 tlo thi).2.2.2 := by
  have hS := SC_pos
  have ht0 : 0 ≤ t := le_trans (div_nonneg (by exact_mod_cast htlo) hS.le) ht1
  have hθ : 0 ≤ θ := le_trans (by unfold ang; positivity) hθ0
  have hk1R : (k1 : ℝ) ≤ G4 := by exact_mod_cast hk1
  have hθ' : θ ≤ π / 2 := hθ1.trans (by rw [← ang_G4]; unfold ang; gcongr)
  have hk0' : ang k0 ≤ π / 2 := hθ0.trans hθ'
  have hk1' : 0 ≤ ang k1 := hθ.trans hθ1
  have hk0'' : 0 ≤ ang k0 := by unfold ang; have : (0 : ℝ) ≤ k0 := by exact_mod_cast hk0
                                positivity
  have hk1'' : ang k1 ≤ π / 2 := by rw [← ang_G4]; unfold ang; gcongr
  -- monotonicity of `cos` and `sin` on `[0, π/2]`
  have cos1 : Real.cos (ang k1) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos]) hθ1
  have cos0 : Real.cos θ ≤ Real.cos (ang k0) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hk0'' (by linarith [Real.pi_pos]) hθ0
  have sin0 : Real.sin (ang k0) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ' hθ0
  have sin1 : Real.sin θ ≤ Real.sin (ang k1) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hk1'' hθ1
  have cθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ'⟩
  have sθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
  obtain ⟨c0l, c0h⟩ := cosZ_spec k0
  obtain ⟨c1l, c1h⟩ := cosZ_spec k1
  obtain ⟨s0l, s0h⟩ := sinZ_spec k0
  obtain ⟨s1l, s1h⟩ := sinZ_spec k1
  have ht1' : (tlo : ℝ) ≤ t * SC := by unfold sc at ht1; rwa [div_le_iff₀ hS] at ht1
  have ht2' : t * SC ≤ (thi : ℝ) := by unfold sc at ht2; rwa [le_div_iff₀ hS] at ht2
  have htS : 0 ≤ t * SC := mul_nonneg ht0 hS.le
  have hthi0 : (0 : ℝ) ≤ thi := htS.trans ht2'
  have cS : 0 ≤ SC * Real.cos θ := mul_nonneg hS.le cθ
  have sS : 0 ≤ SC * Real.sin θ := mul_nonneg hS.le sθ
  have c1' : ((cosZ k1).1 : ℝ) ≤ SC * Real.cos θ := c1l.trans (mul_le_mul_of_nonneg_left cos1 hS.le)
  have c0' : SC * Real.cos θ ≤ ((cosZ k0).2 : ℝ) := (mul_le_mul_of_nonneg_left cos0 hS.le).trans c0h
  have s0' : ((sinZ k0).1 : ℝ) ≤ SC * Real.sin θ := s0l.trans (mul_le_mul_of_nonneg_left sin0 hS.le)
  have s1' : SC * Real.sin θ ≤ ((sinZ k1).2 : ℝ) := (mul_le_mul_of_nonneg_left sin1 hS.le).trans s1h
  -- lower bounds of `t · c` from `c ≥ lo`
  have low : ∀ (lo : ℤ) (c : ℝ), (lo : ℝ) ≤ SC * c →
      ((if 0 ≤ lo then tlo * lo else thi * lo : ℤ) : ℝ) ≤ (t * SC) * (SC * c) := by
    intro lo c hc
    split_ifs with h
    · have h' : (0 : ℝ) ≤ lo := by exact_mod_cast h
      push_cast
      calc (tlo : ℝ) * lo ≤ (t * SC) * lo := mul_le_mul_of_nonneg_right ht1' h'
        _ ≤ (t * SC) * (SC * c) := mul_le_mul_of_nonneg_left hc htS
    · have h' : (lo : ℝ) < 0 := by push_neg at h; exact_mod_cast h
      push_cast
      calc (thi : ℝ) * lo ≤ (t * SC) * lo := mul_le_mul_of_nonpos_right ht2' h'.le
        _ ≤ (t * SC) * (SC * c) := mul_le_mul_of_nonneg_left hc htS
  have high : ∀ (hi : ℤ) (c : ℝ), 0 ≤ SC * c → SC * c ≤ (hi : ℝ) →
      (t * SC) * (SC * c) ≤ ((thi * hi : ℤ) : ℝ) := by
    intro hi c hc0 hc
    push_cast
    calc (t * SC) * (SC * c) ≤ thi * (SC * c) := mul_le_mul_of_nonneg_right ht2' hc0
      _ ≤ thi * hi := mul_le_mul_of_nonneg_left hc hthi0
  have key : ∀ x : ℝ, (t * SC) * (SC * x) = t * x * SC * SC := fun x => by ring
  unfold thetaBox sc
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hS]
    refine (ediv_le _ SC SC_posZ).trans ?_
    rw [div_le_iff₀ hS, ← key]
    exact low _ _ c1'
  · rw [le_div_iff₀ hS]
    refine le_trans ?_ (cdivZ_ge _ SC SC_posZ)
    rw [le_div_iff₀ hS, ← key]
    exact high _ _ cS c0'
  · rw [div_le_iff₀ hS]
    refine (ediv_le _ SC SC_posZ).trans ?_
    rw [div_le_iff₀ hS, ← key]
    exact low _ _ s0'
  · rw [le_div_iff₀ hS]
    refine le_trans ?_ (cdivZ_ge _ SC SC_posZ)
    rw [le_div_iff₀ hS, ← key]
    exact high _ _ sS s1'

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### Level sets of `ρ` and disks -/

lemma center_eq (t θ : ℝ) : (⟨t * Real.cos θ, t * Real.sin θ⟩ : ℂ) = (t : ℂ) * dir θ := by
  apply Complex.ext <;> simp [dir]

/-- A point in a closed disk `D(t u_θ + λ, t)` (other than `λ` itself) has `ρ ≤ t`. -/
lemma rho_le_of_disk {x : ℂ} {t θ : ℝ} (ht : 0 ≤ t) {m n : ℤ}
    (h : ‖x - ((t : ℂ) * dir θ + latticePt m n)‖ ≤ t) (hne : x - latticePt m n ≠ 0) :
    rho x θ ≤ ENNReal.ofReal t := by
  have hc : x + latticePt (-m) (-n) ≠ 0 := by rwa [← latticePt_neg, ← sub_eq_add_neg]
  have h1 : rho x θ ≤ rhoTerm (x + latticePt (-m) (-n)) θ :=
    iInf_le (fun p : ℤ × ℤ => rhoTerm (x + latticePt p.1 p.2) θ) (-m, -n)
  refine h1.trans (not_lt.mp fun hlt => ?_)
  have := (lt_norm_sub_iff_rhoTerm hc ht θ).mpr hlt
  rw [norm_ofReal_mul_dir ht] at this
  have e : (t : ℂ) * dir θ - (x + latticePt (-m) (-n)) = -(x - ((t : ℂ) * dir θ + latticePt m n)) := by
    rw [← latticePt_neg]; ring
  rw [e, norm_neg] at this
  linarith

/-- A point outside all closed disks `D(t u_θ + λ, t)` has `ρ > t`. -/
lemma lt_rho_of_avoid {x : ℂ} {t θ : ℝ} (ht : 0 ≤ t)
    (h : ∀ m n : ℤ, t < ‖x - ((t : ℂ) * dir θ + latticePt m n)‖) : ENNReal.ofReal t < rho x θ := by
  have hv : ∀ m n : ℤ, x + latticePt m n ≠ 0 := by
    intro m n hz
    have := h (-m) (-n)
    have e : x - ((t : ℂ) * dir θ + latticePt (-m) (-n)) = -((t : ℂ) * dir θ) := by
      rw [← latticePt_neg]; linear_combination hz
    rw [e, norm_neg, norm_ofReal_mul_dir ht] at this
    exact lt_irrefl _ this
  refine (mem_Wset_polar hv ht θ).mp fun m n => ?_
  rw [norm_ofReal_mul_dir ht]
  have := h (-m) (-n)
  have e : (t : ℂ) * dir θ - (x + latticePt m n) = -(x - ((t : ℂ) * dir θ + latticePt (-m) (-n))) := by
    rw [← latticePt_neg]; ring
  rw [e, norm_neg]
  exact this

/-! ### Rotated points as points of the circles -/

lemma rot_eq_ptR (α : ℝ) (v : ℂ) : rot α v = ptR ‖v‖ (gridOf (α + Complex.arg v)) := by
  rw [rot_eq_polar]
  apply Complex.ext
  · simp only [ptR, gang_gridOf]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp only [ptR, gang_gridOf]
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The rotations moving `v` onto the lattice. -/
def latAngles (v : ℂ) : Set ℝ := {α | ∃ m n : ℤ, rot α v = latticePt m n}

lemma latAngles_countable {v : ℂ} (hv : v ≠ 0) : (latAngles v).Countable := by
  have : latAngles v = ⋃ p : ℤ × ℤ, {α : ℝ | rot α v = latticePt p.1 p.2} := by
    ext α; simp [latAngles]
  rw [this]
  exact countable_iUnion fun p => countable_angles_eq v _ hv

/-! ### Measures of the rotations, with an exceptional countable set -/

lemma integral_event_le' {E : Set ℝ} (hE : MeasurableSet E) (L : ArcL) (hL : Merged L) (φ : ℝ)
    (N : Set ℝ) (hN : N.Countable) (h : ∀ α ∈ E, α ∉ N → gridOf (α + φ) ∉ setC L) :
    ∫ α in (0 : ℝ)..(2 * π), E.indicator 1 α ≤ (2 * π / G) * (G - CA.measure L) := by
  have hN' : MeasurableSet N := hN.measurableSet
  have e : ∫ α in (0 : ℝ)..(2 * π), E.indicator (1 : ℝ → ℝ) α =
      ∫ α in (0 : ℝ)..(2 * π), (E \ N).indicator 1 α := by
    apply intervalIntegral.integral_congr_ae
    have hz : ∀ᵐ α ∂volume, α ∉ N := by
      rw [ae_iff]; simpa using hN.measure_zero volume
    refine hz.mono fun α hα _ => ?_
    by_cases hαE : α ∈ E
    · rw [indicator_of_mem hαE, indicator_of_mem (show α ∈ E \ N from ⟨hαE, hα⟩)]
    · rw [indicator_of_not_mem hαE, indicator_of_not_mem (fun h => hαE h.1)]
  rw [e]
  exact integral_event_le (hE.diff hN') L hL φ (fun α hα => h α hα.1 hα.2)

lemma integral_event_null {E : Set ℝ} (N : Set ℝ) (hN : N.Countable) (h : E ⊆ N) :
    ∫ α in (0 : ℝ)..(2 * π), E.indicator (1 : ℝ → ℝ) α = 0 := by
  have : ∀ᵐ α ∂volume, α ∉ N := by
    rw [ae_iff]; simpa using hN.measure_zero volume
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  · refine this.mono fun α hα _ => ?_
    rw [indicator_of_not_mem (fun h' => hα (h h'))]

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### Sizes of the direction boxes -/

lemma cosZ_bnd (K : ℤ) : |(cosZ K).1| ≤ 2 ^ 33 ∧ |(cosZ K).2| ≤ 2 ^ 33 :=
  FourteenCover.T64.cosF_bnd _

lemma sinZ_bnd (K : ℤ) : |(sinZ K).1| ≤ 2 ^ 33 ∧ |(sinZ K).2| ≤ 2 ^ 33 := cosZ_bnd _

lemma thetaBox_bnd (k0 k1 tlo thi : ℤ) (h0 : 0 ≤ tlo) (h1 : tlo ≤ thi) (h2 : thi ≤ 2 ^ 31) :
    |(thetaBox k0 k1 tlo thi).1| ≤ 2 ^ 40 ∧ |(thetaBox k0 k1 tlo thi).2.1| ≤ 2 ^ 40 ∧
    |(thetaBox k0 k1 tlo thi).2.2.1| ≤ 2 ^ 40 ∧ |(thetaBox k0 k1 tlo thi).2.2.2| ≤ 2 ^ 40 := by
  obtain ⟨a1, a2⟩ := cosZ_bnd k0
  obtain ⟨b1, b2⟩ := cosZ_bnd k1
  obtain ⟨c1, c2⟩ := sinZ_bnd k0
  obtain ⟨d1, d2⟩ := sinZ_bnd k1
  rw [abs_le] at a1 a2 b1 b2 c1 c2 d1 d2
  have m : ∀ a b : ℤ, 0 ≤ a → a ≤ 2 ^ 31 → -2 ^ 33 ≤ b → b ≤ 2 ^ 33 → -2 ^ 64 ≤ a * b ∧ a * b ≤ 2 ^ 64 := by
    intro a b ha hb hc hd
    constructor <;> nlinarith
  obtain ⟨p1, p2⟩ := m tlo (cosZ k1).1 h0 (by omega) b1.1 b1.2
  obtain ⟨p3, p4⟩ := m thi (cosZ k1).1 (by omega) h2 b1.1 b1.2
  obtain ⟨p5, p6⟩ := m thi (cosZ k0).2 (by omega) h2 a2.1 a2.2
  obtain ⟨p7, p8⟩ := m tlo (sinZ k0).1 h0 (by omega) c1.1 c1.2
  obtain ⟨p9, p10⟩ := m thi (sinZ k0).1 (by omega) h2 c1.1 c1.2
  obtain ⟨p11, p12⟩ := m thi (sinZ k1).2 (by omega) h2 d2.1 d2.2
  unfold thetaBox cdivZ
  simp only [abs_le]
  rw [SC_eq]
  generalize tlo * (cosZ k1).1 = u1 at p1 p2
  generalize thi * (cosZ k1).1 = u2 at p3 p4
  generalize thi * (cosZ k0).2 = u3 at p5 p6
  generalize tlo * (sinZ k0).1 = u4 at p7 p8
  generalize thi * (sinZ k0).1 = u5 at p9 p10
  generalize thi * (sinZ k1).2 = u6 at p11 p12
  split_ifs <;> omega

end FourteenCover

namespace FourteenCover

open CA
open FourteenCover.T64 (ang)

/-! ### The rotations with `ρ > t` in a direction -/

lemma measurableSet_rho_gt (v : ℂ) (θ t : ℝ) :
    MeasurableSet {α : ℝ | ENNReal.ofReal t < rho (rot α v) θ} := by
  have h : Measurable fun α : ℝ => rho (rot α v) θ := by
    have := measurable_rho_uncurry.comp ((continuous_rot v).measurable.prod_mk
      (measurable_const (a := θ)))
    exact this
  exact h measurableSet_Ioi

/-- The direction data: a `θ`-arc, a radius range, a range of disk radii. -/
structure DirData (r1 r2 k0 k1 tlo thi : ℤ) : Prop where
  hk0 : 0 ≤ k0
  hk : k0 ≤ k1
  hk1 : k1 ≤ G4
  hr1 : 0 ≤ r1
  hr12 : r1 ≤ r2
  hr2 : r2 ≤ 2 ^ 40
  htlo : 0 ≤ tlo
  htt : tlo ≤ thi
  hthi : thi ≤ 2 ^ 31

lemma DirData.fadm {r1 r2 k0 k1 tlo thi : ℤ} (D : DirData r1 r2 k0 k1 tlo thi) {v : ℂ} (hv : v ≠ 0)
    (hv1 : sc r1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc r2) {θ t : ℝ} (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1)
    (ht : 0 < t) (ht1 : sc tlo ≤ t) (ht2 : t ≤ sc thi) :
    FAdm r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1 (thetaBox k0 k1 tlo thi).2.2.1
      (thetaBox k0 k1 tlo thi).2.2.2 tlo thi (some (k0, k1)) ‖v‖ ⟨t * Real.cos θ, t * Real.sin θ⟩ t := by
  have hb := thetaBox_spec D.hk0 D.hk D.hk1 D.htlo ht1 ht2 hθ0 hθ1
  generalize thetaBox k0 k1 tlo thi = bx at hb ⊢
  obtain ⟨b1, b2, b3, b4⟩ := hb
  constructor
  · exact ⟨norm_pos_iff.mpr hv, hv1, hv2, b1, b2, b3, b4, ht.le, ht1, ht2⟩
  · intro th0 th1 h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ht, θ, hθ0, hθ1, rfl⟩

/-- The hypotheses of `family_spec` for a direction box. -/
lemma DirData.box {r1 r2 k0 k1 tlo thi : ℤ} (D : DirData r1 r2 k0 k1 tlo thi) :
    |(thetaBox k0 k1 tlo thi).1| ≤ 2 ^ 40 ∧ |(thetaBox k0 k1 tlo thi).2.1| ≤ 2 ^ 40 ∧
    |(thetaBox k0 k1 tlo thi).2.2.1| ≤ 2 ^ 40 ∧ |(thetaBox k0 k1 tlo thi).2.2.2| ≤ 2 ^ 40 ∧
    (thetaBox k0 k1 tlo thi).1 ≤ (thetaBox k0 k1 tlo thi).2.1 ∧
    (thetaBox k0 k1 tlo thi).2.2.1 ≤ (thetaBox k0 k1 tlo thi).2.2.2 := by
  have hS := SC_pos
  have h := thetaBox_spec (t := sc tlo) (θ := ang k0) D.hk0 D.hk D.hk1 D.htlo le_rfl
    (div_le_div_of_nonneg_right (by exact_mod_cast D.htt) hS.le) le_rfl
    (by unfold ang; gcongr; exact_mod_cast D.hk)
  obtain ⟨a1, a2, a3, a4⟩ := thetaBox_bnd k0 k1 tlo thi D.htlo D.htt D.hthi
  generalize thetaBox k0 k1 tlo thi = bx at h a1 a2 a3 a4 ⊢
  obtain ⟨b1, b2, b3, b4⟩ := h
  refine ⟨a1, a2, a3, a4, ?_, ?_⟩
  · have : sc bx.1 ≤ sc bx.2.1 := b1.trans b2
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
  · have : sc bx.2.2.1 ≤ sc bx.2.2.2 := b3.trans b4
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this

lemma DirData.spec {r1 r2 k0 k1 tlo thi : ℤ} (D : DirData r1 r2 k0 k1 tlo thi) {wi wo : Bool}
    (hti : wi = true → 0 < tlo) (hto : wo = true → 0 < thi) :
    (wi = true → InnerOK (FAdm r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
        (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi (some (k0, k1)))
        (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
          (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi wi wo (some (k0, k1))).inner ∧
      ∀ l, (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
          (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi wi wo (some (k0, k1))).inner =
          some l → Merged l) ∧
    (wo = true → ∀ l, (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
          (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi wi wo (some (k0, k1))).outer =
          some l → Merged l ∧
      ∀ g, g ∉ setC l → ∀ m n, OutL (FAdm r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
        (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi (some (k0, k1))) m n g) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := D.box
  exact family_spec D.hr1 D.hr12 D.hr2 D.htlo D.htt (D.hthi.trans (by norm_num)) a1 a2 a3 a4 a5 a6
    (fun a b h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact D.hk)
    hti hto

/-- **Upper bound** of the rotations with `ρ > t`, from the inner arcs. -/
theorem ind_rho_le_inner {r1 r2 k0 k1 tlo thi : ℤ} (D : DirData r1 r2 k0 k1 tlo thi) {wo : Bool}
    (htlo : 0 < tlo) (hto : wo = true → 0 < thi) {v : ℂ} (hv : v ≠ 0)
    (hv1 : sc r1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc r2) {θ t : ℝ} (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1)
    (ht1 : sc tlo ≤ t) (ht2 : t ≤ sc thi) :
    ∫ α in (0 : ℝ)..(2 * π), {α : ℝ | ENNReal.ofReal t < rho (rot α v) θ}.indicator 1 α ≤
      (2 * π / G) * (G - innerMeas (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
        (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi true wo (some (k0, k1)))) := by
  have ht : 0 < t := lt_of_lt_of_le (sc_pos htlo) ht1
  have hF := D.fadm hv hv1 hv2 hθ0 hθ1 ht ht1 ht2
  obtain ⟨hok, hmerged⟩ := (D.spec (wi := true) (wo := wo) (fun _ => htlo) hto).1 rfl
  -- a rotation in an inner arc has `ρ ≤ t` (unless it is a lattice point)
  have key : ∀ α : ℝ, α ∉ latAngles v → (∃ m n : ℤ, ‖ptR ‖v‖ (gridOf (α + Complex.arg v)) -
      (⟨t * Real.cos θ, t * Real.sin θ⟩ + latticePt m n)‖ ≤ t) →
      ¬ ENNReal.ofReal t < rho (rot α v) θ := by
    rintro α hα ⟨m, n, h⟩ hlt
    rw [← rot_eq_ptR, center_eq] at h
    have hne : rot α v - latticePt m n ≠ 0 := fun h0 => hα ⟨m, n, sub_eq_zero.mp h0⟩
    exact absurd (rho_le_of_disk ht.le h hne) (not_le.mpr hlt)
  revert hok hmerged
  unfold innerMeas
  generalize (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
    (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi true wo (some (k0, k1))).inner = o
  intro hok hmerged
  cases o with
  | none =>
    simp only [sub_self, mul_zero]
    rw [integral_event_null (latAngles v) (latAngles_countable hv) (fun α hα => by
      by_contra hn
      exact key α hn (hok _ ‖v‖ _ t hF) hα)]
  | some L =>
    simp only
    obtain ⟨_, hin⟩ := hok
    exact integral_event_le' (measurableSet_rho_gt v θ t) L (hmerged L rfl) (Complex.arg v) (latAngles v)
      (latAngles_countable hv) (fun α hα hn hg => key α hn (hin _ hg ‖v‖ _ t hF) hα)

/-- The measure of the outer arcs (`G` if full). -/
def outerMeas (f : Fam) : ℤ :=
  match f.outer with
  | none => G
  | some l => CA.measure l

lemma volume_compl_setC {L : ArcL} (hL : Merged L) :
    (volume ((setC L)ᶜ ∩ Ico 0 (G : ℝ))).toReal = G - CA.measure L := by
  have hG : (0 : ℝ) ≤ G := by rw [G_real]; norm_num
  have e : (setC L)ᶜ ∩ Ico 0 (G : ℝ) = Ico 0 (G : ℝ) \ (setC L ∩ Ico 0 (G : ℝ)) := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_diff]; tauto
  have hfin : volume (setC L ∩ Ico 0 (G : ℝ)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ico_lt_top).ne
  have hle : volume (setC L ∩ Ico 0 (G : ℝ)) ≤ volume (Ico 0 (G : ℝ)) := measure_mono inter_subset_right
  rw [e, measure_diff inter_subset_right ((measurableSet_setC L).inter measurableSet_Ico).nullMeasurableSet
    hfin, ENNReal.toReal_sub_of_le hle measure_Ico_lt_top.ne, volume_setC hL, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hG, ENNReal.toReal_ofReal (by exact_mod_cast measure_nonneg_of_norm L hL.norm)]

/-- **Lower bound** of the rotations with `ρ > t`, from the outer arcs. -/
theorem ind_rho_ge_outer {r1 r2 k0 k1 tlo thi : ℤ} (D : DirData r1 r2 k0 k1 tlo thi) {wi : Bool}
    (hti : wi = true → 0 < tlo) (hthi : 0 < thi) {v : ℂ} (hv : v ≠ 0)
    (hv1 : sc r1 ≤ ‖v‖) (hv2 : ‖v‖ ≤ sc r2) {θ t : ℝ} (hθ0 : ang k0 ≤ θ) (hθ1 : θ ≤ ang k1)
    (ht : 0 < t) (ht1 : sc tlo ≤ t) (ht2 : t ≤ sc thi) :
    (2 * π / G) * (G - outerMeas (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
        (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi wi true (some (k0, k1)))) ≤
      ∫ α in (0 : ℝ)..(2 * π), {α : ℝ | ENNReal.ofReal t < rho (rot α v) θ}.indicator 1 α := by
  have hF := D.fadm hv hv1 hv2 hθ0 hθ1 ht ht1 ht2
  have hs := (D.spec (wi := wi) (wo := true) hti (fun _ => hthi)).2 rfl
  unfold outerMeas
  revert hs
  generalize (family r1 r2 (thetaBox k0 k1 tlo thi).1 (thetaBox k0 k1 tlo thi).2.1
    (thetaBox k0 k1 tlo thi).2.2.1 (thetaBox k0 k1 tlo thi).2.2.2 tlo thi wi true (some (k0, k1))).outer = o
  intro hs
  cases o with
  | none =>
    simp only [sub_self, mul_zero]
    apply intervalIntegral.integral_nonneg (by positivity)
    intro α _
    by_cases h : α ∈ {α : ℝ | ENNReal.ofReal t < rho (rot α v) θ} <;> simp [h]
  | some L =>
    simp only
    obtain ⟨hm, hout⟩ := hs L rfl
    rw [← volume_compl_setC hm]
    refine le_integral_event (measurableSet_rho_gt v θ t) _ (measurableSet_setC L).compl
      (fun x => by simp only [mem_compl_iff]; rw [show x + (G : ℝ) = x + ((1 : ℤ) : ℝ) * G by simp,
        setC_periodic]) ∅ countable_empty (Complex.arg v) (fun α hg _ => ?_)
    show ENNReal.ofReal t < rho (rot α v) θ
    apply lt_rho_of_avoid ht.le
    intro m n
    have := hout _ hg m n ‖v‖ _ t hF
    rwa [← rot_eq_ptR, center_eq] at this

end FourteenCover
