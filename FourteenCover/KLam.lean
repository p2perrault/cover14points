import FourteenCover.KCap

/-!
# The data of a lattice term on a cell (`mkLamCore`, `mkLam`, `lamBoxG`)

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar)
open FourteenCover.C (cdiv)
open scoped Real

/-- An irrelevant lattice term: its value is never positive. -/
def Irrel (d : ℂ) : Prop := ∀ θ, 0 < inner2 (dir θ) d → price θ + 1 / 2 - tval d θ ^ 2 / 2 ≤ 0

/-- The semantics of the data `l` of the lattice term `q` at the point `x`. -/
structure LamValid (l : LamI) (x : ℂ) (q : ℤ × ℤ) : Prop where
  arg : l.ok = true → LamArg l (x + latticePt q.1 q.2)
  cov : l.hasCov = true → ∀ τ : ℝ, ∀ j : ℤ, (l.ca.toInt : ℝ) ≤ τ + j * 1509949440 →
    τ + j * 1509949440 ≤ l.cb.toInt → KIntegrand (x, angR τ) = 0
  win : l.always = false → ∀ τ : ℝ,
    (∀ j : ℤ, ¬((l.w0.toInt : ℝ) ≤ τ + j * 1509949440 ∧ τ + j * 1509949440 ≤ l.w1.toInt)) →
    0 < inner2 (dir (angR τ)) (x + latticePt q.1 q.2) →
    price (angR τ) + 1 / 2 - tval (x + latticePt q.1 q.2) (angR τ) ^ 2 / 2 ≤ 0
  hw : l.hasWin = true
  w0nn : l.always = false → 0 ≤ l.w0.toInt
  covr : l.hasCov = true → -2 ^ 40 < l.ca.toInt ∧ l.ca.toInt < 2 ^ 40 ∧ -2 ^ 40 < l.cb.toInt ∧ l.cb.toInt < 2 ^ 40

/-! ### `normArc` -/

lemma normArc_spec (a b : Int64) (ha1 : -6039797760 < a.toInt) (ha2 : a.toInt < 6039797760)
    (hb1 : -6039797760 < b.toInt) (hb2 : b.toInt < 6039797760) :
    ∃ i : ℤ, (normArc a b).1.toInt = a.toInt + i * 1509949440 ∧
      (normArc a b).2.toInt = b.toInt + i * 1509949440 ∧
      (-3019898880 ≤ a.toInt → a.toInt < 4529848320 → 0 ≤ (normArc a b).1.toInt) ∧ -2 ≤ i ∧ i ≤ 2 := by
  have z : (0 : Int64).toInt = 0 := rfl
  have nF : (-FG).toInt = -1509949440 := by rw [toInt_neg _ (by rw [FG_v]; unfold T; norm_num), FG_v]
  have key : ∃ a' : Int64, ∃ i : ℤ, (if a < 0 then (if a < -FG then a + 2 * FG else a + FG)
        else (if a < FG then a else if a < 2 * FG then a - FG else a - 2 * FG)) = a' ∧
      a'.toInt = a.toInt + i * 1509949440 ∧ -2 ≤ i ∧ i ≤ 2 ∧
      (-3019898880 ≤ a.toInt → a.toInt < 4529848320 → 0 ≤ a'.toInt) := by
    by_cases c1 : a < 0
    · rw [if_pos c1]
      by_cases c2 : a < -FG
      · rw [if_pos c2]
        have e : (a + 2 * FG).toInt = a.toInt + 2 * 1509949440 := by
          rw [toInt_add _ _ (by rw [FG2_v]; unfold T; omega) (by rw [FG2_v]; unfold T; omega), FG2_v]; ring
        rw [lt_iff, nF] at c2
        exact ⟨_, 2, rfl, e, by norm_num, by norm_num, fun h1 _ => by rw [e]; omega⟩
      · rw [if_neg c2]
        have e : (a + FG).toInt = a.toInt + 1 * 1509949440 := by
          rw [toInt_add _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; ring
        rw [lt_iff, nF, not_lt] at c2
        exact ⟨_, 1, rfl, e, by norm_num, by norm_num, fun _ _ => by rw [e]; omega⟩
    · rw [if_neg c1]
      rw [lt_iff, z, not_lt] at c1
      by_cases c3 : a < FG
      · rw [if_pos c3]
        exact ⟨a, 0, rfl, by ring, by norm_num, by norm_num, fun _ _ => c1⟩
      · rw [if_neg c3]
        rw [lt_iff, FG_v, not_lt] at c3
        by_cases c4 : a < 2 * FG
        · rw [if_pos c4]
          have e : (a - FG).toInt = a.toInt + (-1) * 1509949440 := by
            rw [toInt_sub _ _ (by rw [FG_v]; unfold T; omega) (by rw [FG_v]; unfold T; omega), FG_v]; ring
          exact ⟨_, -1, rfl, e, by norm_num, by norm_num, fun _ _ => by rw [e]; omega⟩
        · rw [if_neg c4]
          rw [lt_iff, FG2_v, not_lt] at c4
          have e : (a - 2 * FG).toInt = a.toInt + (-2) * 1509949440 := by
            rw [toInt_sub _ _ (by rw [FG2_v]; unfold T; omega) (by rw [FG2_v]; unfold T; omega), FG2_v]; ring
          exact ⟨_, -2, rfl, e, by norm_num, by norm_num, fun _ _ => by rw [e]; omega⟩
  obtain ⟨a', i, ha', hai, hi1, hi2, hrng⟩ := key
  unfold normArc
  simp only
  rw [ha']
  refine ⟨i, hai, ?_, hrng, hi1, hi2⟩
  have e1 : (a' - a).toInt = i * 1509949440 := by
    rw [toInt_sub _ _ (by rw [hai]; unfold T; nlinarith) (by rw [hai]; unfold T; nlinarith), hai]; ring
  rw [toInt_add _ _ (by rw [e1]; unfold T; nlinarith) (by rw [e1]; unfold T; nlinarith), e1]

/-! ### Cosines of angles far from or near an arc -/

/-- If `y` is at distance `> a` from `2πℤ` (`0 ≤ a ≤ π`), then `cos y < cos a`. -/
lemma cos_lt_of_far {y a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π) (h : ∀ j : ℤ, a < |y - j * (2 * π)|) :
    Real.cos y < Real.cos a := by
  have hpi := Real.pi_pos
  set n := round (y / (2 * π)) with hn
  have hr := abs_sub_round (y / (2 * π))
  rw [← hn] at hr
  set y' := y - n * (2 * π) with hy'
  have hy'1 : |y'| ≤ π := by
    have e : y' = (y / (2 * π) - n) * (2 * π) := by rw [hy']; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [abs_nonneg (y / (2 * π) - n)]
  have hcy : Real.cos y = Real.cos |y'| := by
    rw [Real.cos_abs, hy', Real.cos_sub_int_mul_two_pi]
  rw [hcy]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi ha0 hy'1 (h n)

/-- Near an angle: `cos y ≥ cos a` when `|y| ≤ a ≤ π`. -/
lemma cos_ge_of_near {y a : ℝ} (ha1 : a ≤ π) (h : |y| ≤ a) : Real.cos a ≤ Real.cos y := by
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) ha1 h

/-! ### `t ≥ |d|/2` -/

lemma inner2_le_norm (θ : ℝ) (d : ℂ) : inner2 (dir θ) d ≤ ‖d‖ := by
  unfold inner2 dir
  simp only
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring
  have h3 : (Real.cos θ * d.re + Real.sin θ * d.im) ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (Real.cos θ * d.im - Real.sin θ * d.re)]
  have h4 : 0 ≤ ‖d‖ := norm_nonneg d
  nlinarith [sq_nonneg (Real.cos θ * d.re + Real.sin θ * d.im - ‖d‖)]

lemma tval_ge_half {d : ℂ} {θ : ℝ} (hin : 0 < inner2 (dir θ) d) : ‖d‖ / 2 ≤ tval d θ := by
  unfold FourteenCover.tval
  have h1 := inner2_le_norm θ d
  have h2 : Complex.normSq d = ‖d‖ ^ 2 := by rw [Complex.norm_eq_abs, Complex.sq_abs]
  rw [h2, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ ‖d‖ := norm_nonneg d
  nlinarith

/-- A term with `|d| ≥ 2 teMax` is irrelevant. -/
lemma irrel_of_far {d : ℂ} (h : 2 * ((teMaxZ : ℝ) / 2 ^ 30) ≤ ‖d‖) : Irrel d := by
  intro θ hin
  have h1 := tval_ge_half hin
  have h2 := price_le_teMax θ
  have h0 : (0 : ℝ) ≤ (teMaxZ : ℝ) / 2 ^ 30 := by
    have := teMaxZ_spec.2.1
    have : (0 : ℝ) ≤ teMaxZ := by exact_mod_cast (by omega : (0 : ℤ) ≤ teMaxZ)
    positivity
  have h3 : (teMaxZ : ℝ) / 2 ^ 30 ≤ tval d θ := by linarith
  have h4 : ((teMaxZ : ℝ) / 2 ^ 30) ^ 2 ≤ tval d θ ^ 2 := pow_le_pow_left₀ h0 h3 2
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma angR_int (K : ℤ) : angR (K : ℝ) = ang K := rfl

lemma ang_nonneg' {b : ℤ} (h : 0 ≤ b) : 0 ≤ ang b := by
  unfold ang; have := Real.pi_pos; have : (0 : ℝ) ≤ b := by exact_mod_cast h
  positivity

/-- A covered arc. -/
lemma cov_of_arc {x : ℂ} {q : ℤ × ℤ} {R ψ : ℝ} (hR : 0 < R)
    (hd : x + latticePt q.1 q.2 = ⟨R * Real.cos ψ, R * Real.sin ψ⟩) {pl ph be dhi i : ℤ}
    (hψ0 : ang pl ≤ ψ) (hψ1 : ψ ≤ ang ph) (hdhi : 2 ^ 27 * R ≤ dhi) (hdhi2 : dhi < 268435456)
    (hbe0 : 0 ≤ be) (hbe : ang be ≤ Real.arccos (((4 * dhi : ℤ) : ℝ) / 2 ^ 30)) :
    ∀ τ : ℝ, ∀ j : ℤ, ((ph - be + i * 1509949440 : ℤ) : ℝ) ≤ τ + j * 1509949440 →
      τ + j * 1509949440 ≤ ((pl + be + i * 1509949440 : ℤ) : ℝ) → KIntegrand (x, angR τ) = 0 := by
  intro τ j h0 h1
  have hpi := Real.pi_pos
  set τ' := τ + ((j - i : ℤ) : ℝ) * 1509949440 with hτ'
  have h0' : ((ph - be : ℤ) : ℝ) ≤ τ' := by rw [hτ']; push_cast at h0 ⊢; linarith
  have h1' : τ' ≤ ((pl + be : ℤ) : ℝ) := by rw [hτ']; push_cast at h1 ⊢; linarith
  have eθ : angR τ' = angR τ + ((j - i : ℤ) : ℝ) * (2 * π) := by rw [hτ']; unfold angR; ring
  -- `|θ' − ψ| ≤ ang be`
  have hnear : |angR τ' - ψ| ≤ ang be := by
    rw [abs_le]
    constructor
    · have : angR ((ph - be : ℤ) : ℝ) ≤ angR τ' := angR_mono h0'
      rw [angR_int] at this
      have e : ang (ph - be) = ang ph - ang be := by unfold ang; push_cast; ring
      linarith
    · have : angR τ' ≤ angR ((pl + be : ℤ) : ℝ) := angR_mono h1'
      rw [angR_int] at this
      have e : ang (pl + be) = ang pl + ang be := by unfold ang; push_cast; ring
      linarith
  have hbeπ : ang be ≤ π := hbe.trans (Real.arccos_le_pi _)
  have hc1 := cos_ge_of_near hbeπ hnear
  have hdhi0 : (0 : ℝ) < dhi := lt_of_lt_of_le (by positivity) hdhi
  have hx : ((4 * dhi : ℤ) : ℝ) / 2 ^ 30 ≤ 1 := by
    push_cast; rw [div_le_one (by positivity)]
    have : (dhi : ℝ) < 268435456 := by exact_mod_cast hdhi2
    linarith
  have hx0 : 0 ≤ ((4 * dhi : ℤ) : ℝ) / 2 ^ 30 := by push_cast; positivity
  have hc2 : ((4 * dhi : ℤ) : ℝ) / 2 ^ 30 ≤ Real.cos (ang be) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (ang_nonneg' hbe0) (Real.arccos_le_pi _) hbe
    rw [Real.cos_arccos (by linarith) hx] at this
    exact this
  have hcos : (dhi : ℝ) / 2 ^ 28 ≤ Real.cos (angR τ' - ψ) := by
    have e : ((4 * dhi : ℤ) : ℝ) / 2 ^ 30 = (dhi : ℝ) / 2 ^ 28 := by push_cast; ring
    linarith
  have hcpos : 0 < Real.cos (angR τ' - ψ) := lt_of_lt_of_le (by positivity) hcos
  have hin : 0 < inner2 (dir (angR τ')) (x + latticePt q.1 q.2) := by
    rw [hd, inner2_polar]; positivity
  have ht : tval (x + latticePt q.1 q.2) (angR τ') ≤ 1 := by
    rw [hd, tval_polar hR hcpos, div_le_one (by positivity)]
    have : R * 2 ^ 28 ≤ 2 * dhi := by linarith
    have : 2 * ((dhi : ℝ) / 2 ^ 28) ≤ 2 * Real.cos (angR τ' - ψ) := by linarith
    have e : 2 * ((dhi : ℝ) / 2 ^ 28) = dhi / 2 ^ 27 := by ring
    rw [e] at this
    have : R ≤ (dhi : ℝ) / 2 ^ 27 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h := KI_eq_zero_of_term q hin ht
  have hp := ((KIntegrand_periodic x).int_mul (j - i)) (angR τ)
  simp only at hp
  rw [eθ, hp] at h
  exact h

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma teMax_pos : 0 < (teMaxZ : ℝ) / 2 ^ 30 := by
  have := teMaxZ_spec.2.1
  have : (0 : ℝ) < teMaxZ := by exact_mod_cast (by omega : (0 : ℤ) < teMaxZ)
  positivity

/-- Outside the window the term is nonpositive. -/
lemma win_of_arc {x : ℂ} {q : ℤ × ℤ} {R ψ : ℝ} (hR : 0 < R)
    (hd : x + latticePt q.1 q.2 = ⟨R * Real.cos ψ, R * Real.sin ψ⟩) {pl ph A i : ℤ}
    (hψ0 : ang pl ≤ ψ) (hψ1 : ψ ≤ ang ph) (hA0 : 0 ≤ A) (hA1 : A ≤ 754974720) {cR dR : ℝ}
    (hAc : Real.arccos cR ≤ ang A) (hcR0 : 0 ≤ cR) (hcR : cR ≤ dR / (2 * ((teMaxZ : ℝ) / 2 ^ 30)))
    (hdR : dR ≤ R) :
    ∀ τ : ℝ, (∀ j : ℤ, ¬(((pl - A + i * 1509949440 : ℤ) : ℝ) ≤ τ + j * 1509949440 ∧
      τ + j * 1509949440 ≤ ((ph + A + i * 1509949440 : ℤ) : ℝ))) →
      0 < inner2 (dir (angR τ)) (x + latticePt q.1 q.2) →
      price (angR τ) + 1 / 2 - tval (x + latticePt q.1 q.2) (angR τ) ^ 2 / 2 ≤ 0 := by
  intro τ hout hin
  have hpi := Real.pi_pos
  have hAπ : ang A ≤ π := by
    unfold ang; rw [div_le_iff₀ (by norm_num)]
    have : (A : ℝ) ≤ 754974720 := by exact_mod_cast hA1
    nlinarith
  have hAnn : 0 ≤ ang A := ang_nonneg' hA0
  -- far from the arc
  have hfar : ∀ j : ℤ, ang A < |angR τ - ψ - j * (2 * π)| := by
    intro j
    have h := hout (i - j)
    push_cast at h
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have h' : angR (τ - j * 1509949440) < angR ((pl - A : ℤ) : ℝ) := by
        apply angR_strictMono; push_cast; linarith
      rw [angR_int] at h'
      have e1 : angR (τ - j * 1509949440) = angR τ - j * (2 * π) := by unfold angR; ring
      have e2 : ang (pl - A) = ang pl - ang A := by unfold ang; push_cast; ring
      rw [e1, e2] at h'
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    · have h' : angR ((ph + A : ℤ) : ℝ) < angR (τ - j * 1509949440) := by
        apply angR_strictMono; push_cast; linarith
      rw [angR_int] at h'
      have e1 : angR (τ - j * 1509949440) = angR τ - j * (2 * π) := by unfold angR; ring
      have e2 : ang (ph + A) = ang ph + ang A := by unfold ang; push_cast; ring
      rw [e1, e2] at h'
      rw [abs_of_pos (by linarith)]
      linarith
  have hc1 : Real.cos (angR τ - ψ) < Real.cos (ang A) :=
    cos_lt_of_far hAnn hAπ (fun j => by have := hfar j; rwa [show angR τ - ψ - j * (2 * π) = (angR τ - ψ) - j * (2 * π) from rfl] at this)
  have hc2 : Real.cos (ang A) ≤ cR := by
    rcases le_or_lt 1 cR with h | h
    · exact (Real.cos_le_one _).trans h
    · have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hAπ hAc
      rwa [Real.cos_arccos (by linarith) h.le] at this
  rw [hd, inner2_polar] at hin
  have hcpos : 0 < Real.cos (angR τ - ψ) := by
    rcases lt_or_le 0 (Real.cos (angR τ - ψ)) with h | h
    · exact h
    · exfalso; nlinarith
  have hT := teMax_pos
  set Tm := (teMaxZ : ℝ) / 2 ^ 30 with hTm
  have hlt : 2 * Tm * Real.cos (angR τ - ψ) < R := by
    have h1 : Real.cos (angR τ - ψ) < dR / (2 * Tm) := by linarith
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith
  rw [hd, tval_polar hR hcpos]
  have hgt : Tm < R / (2 * Real.cos (angR τ - ψ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hsq : Tm ^ 2 < (R / (2 * Real.cos (angR τ - ψ))) ^ 2 := by
    apply pow_lt_pow_left hgt hT.le (by norm_num)
  have := price_le_teMax (angR τ)
  rw [← hTm] at this
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma teMax27x2_spec : (teMaxZ : ℝ) / 4 ≤ teMax27x2.toInt ∧ teMax27x2.toInt ≤ 536870912 := by
  obtain ⟨_, h1, h2⟩ := teMaxZ_spec
  unfold teMax27x2
  generalize teMaxZ = M at h1 h2 ⊢
  have hc1 : M / 8 ≤ cdiv M 8 := by
    have := le_cdiv M 8 (by norm_num)
    unfold cdiv at *; omega
  have hc2 : cdiv M 8 ≤ 268435456 := by unfold cdiv; omega
  have ev : (toI (2 * cdiv M 8)).toInt = 2 * cdiv M 8 :=
    toInt_ofInt _ (by unfold T; unfold cdiv at *; omega) (by unfold T; omega)
  rw [ev]
  constructor
  · have := le_cdiv M 8 (by norm_num)
    push_cast at this ⊢
    linarith
  · omega

lemma Rinv_spec : 0 ≤ Rinv.toInt ∧ Rinv.toInt ≤ 536870912 ∧
    (Rinv.toInt : ℝ) ≤ 2 ^ 60 / (2 * (teMaxZ : ℝ)) := by
  obtain ⟨_, h1, h2⟩ := teMaxZ_spec
  unfold Rinv
  generalize teMaxZ = M at h1 h2 ⊢
  have hq0 : 0 ≤ 1152921504606846976 / (2 * M) := Int.ediv_nonneg (by norm_num) (by omega)
  have hq1 : 1152921504606846976 / (2 * M) < 536870913 := by
    rw [Int.ediv_lt_iff_lt_mul (by omega)]
    nlinarith
  have ev : (toI (1152921504606846976 / (2 * M))).toInt = 1152921504606846976 / (2 * M) :=
    toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)
  rw [ev]
  refine ⟨hq0, by omega, ?_⟩
  have := ediv_le (1152921504606846976 : ℤ) (2 * M) (by omega)
  push_cast at this ⊢
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma norm_polar {R ψ : ℝ} (hR : 0 ≤ R) : ‖(⟨R * Real.cos ψ, R * Real.sin ψ⟩ : ℂ)‖ = R := by
  have h := normSq_polar R ψ
  rw [Complex.norm_eq_abs, Complex.abs_apply, h, Real.sqrt_sq hR]

lemma trivialLam_valid (d2 : Int64) (x : ℂ) (q : ℤ × ℤ) :
    LamValid ⟨false, d2, 0, 0, false, 0, 0, true, true, 0, 0⟩ x q :=
  ⟨fun h => absurd h (by simp), fun h => absurd h (by simp), fun h => absurd h (by simp), rfl,
    fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

/-- The covered arc data. -/
lemma covArc_spec {pl ph dhi : Int64} (hpl : -1509949440 ≤ pl.toInt) (hph : ph.toInt < 3019898880)
    (hord : pl.toInt ≤ ph.toInt) (hd0 : 0 ≤ dhi.toInt) :
    (covArc pl ph dhi).1 = true → dhi.toInt < 268435456 ∧
      ∃ i : ℤ, (covArc pl ph dhi).2.1.toInt = ph.toInt - (acosLo (4 * dhi)).toInt + i * 1509949440 ∧
        (covArc pl ph dhi).2.2.toInt = pl.toInt + (acosLo (4 * dhi)).toInt + i * 1509949440 ∧
        -2 ≤ i ∧ i ≤ 2 := by
  intro h
  unfold covArc at h ⊢
  have eC : C27.toInt = 134217728 := by unfold C27; exact lt _ (by unfold T; norm_num)
  have e2C : (2 * C27).toInt = 268435456 := by
    rw [toInt_mul _ _ (by rw [lt 2 (by unfold T; norm_num), eC]; unfold T; norm_num)
      (by rw [lt 2 (by unfold T; norm_num), eC]; unfold T; norm_num), lt 2 (by unfold T; norm_num), eC]
    norm_num
  by_cases c1 : dhi < 2 * C27
  · rw [if_pos c1] at h ⊢
    simp only at h ⊢
    by_cases c2 : ph - acosLo (4 * dhi) < pl + acosLo (4 * dhi)
    · rw [if_pos c2]
      simp only
      rw [lt_iff, e2C] at c1
      refine ⟨c1, ?_⟩
      obtain ⟨b0, b1, _⟩ := acosLo_spec (4 * dhi)
      have es : (ph - acosLo (4 * dhi)).toInt = ph.toInt - (acosLo (4 * dhi)).toInt :=
        toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
      have ea : (pl + acosLo (4 * dhi)).toInt = pl.toInt + (acosLo (4 * dhi)).toInt :=
        toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
      obtain ⟨i, h1, h2, _, hi1, hi2⟩ := normArc_spec (ph - acosLo (4 * dhi)) (pl + acosLo (4 * dhi))
        (by rw [es]; omega) (by rw [es]; omega) (by rw [ea]; omega) (by rw [ea]; omega)
      exact ⟨i, by rw [h1, es], by rw [h2, ea], hi1, hi2⟩
    · rw [if_neg c2] at h; simp at h
  · rw [if_neg c1] at h; simp at h

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

set_option maxHeartbeats 1000000 in
/-- **The data of a lattice term.** -/
theorem mkLamCore_spec {dlo2 dlo dhi : Int64} {ar : Option (Int64 × Int64)} {x : ℂ} {q : ℤ × ℤ}
    (hd2 : (dlo2.toInt : ℝ) ≤ 2 ^ 54 * Complex.normSq (x + latticePt q.1 q.2))
    (hlo0 : 0 ≤ dlo.toInt) (hlo : (dlo.toInt : ℝ) ≤ 2 ^ 27 * ‖x + latticePt q.1 q.2‖)
    (hhi : 2 ^ 27 * ‖x + latticePt q.1 q.2‖ ≤ dhi.toInt)
    (har : ∀ pl ph, ar = some (pl, ph) → pl.toInt ≤ ph.toInt ∧ ph.toInt - pl.toInt < 377487360 ∧
      ∃ R > 0, ∃ ψ, ang pl.toInt ≤ ψ ∧ ψ ≤ ang ph.toInt ∧
        x + latticePt q.1 q.2 = ⟨R * Real.cos ψ, R * Real.sin ψ⟩) :
    (mkLamCore dlo2 dlo dhi ar = none → Irrel (x + latticePt q.1 q.2)) ∧
    (∀ l, mkLamCore dlo2 dlo dhi ar = some l → LamValid l x q) := by
  have hpi := Real.pi_pos
  have hdhi0 : (0 : ℝ) ≤ dhi.toInt := le_trans (by positivity) hhi
  unfold mkLamCore
  by_cases h1 : teMax27x2 ≤ dlo
  · rw [if_pos h1]
    refine ⟨fun _ => irrel_of_far ?_, fun l h => absurd h (by simp)⟩
    have h2 := teMax27x2_spec.1
    rw [le_iff] at h1
    have h1' : (teMax27x2.toInt : ℝ) ≤ dlo.toInt := by exact_mod_cast h1
    have : (teMaxZ : ℝ) / 4 ≤ 2 ^ 27 * ‖x + latticePt q.1 q.2‖ := by linarith
    have e : 2 * ((teMaxZ : ℝ) / 2 ^ 30) = ((teMaxZ : ℝ) / 4) / 2 ^ 27 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  rw [if_neg h1]
  rw [le_iff, not_le] at h1
  have hdlo1 : dlo.toInt < 536870912 := lt_of_lt_of_le h1 teMax27x2_spec.2
  -- `d2lo`
  have ed2 : (dlo2 >>> 24).toInt = dlo2.toInt / 2 ^ 24 := toInt_shr_lit _ 24 (by norm_num)
  have hd2lo : ((dlo2 >>> 24).toInt : ℝ) ≤ 2 ^ 30 * Complex.normSq (x + latticePt q.1 q.2) := by
    rw [ed2]
    have := ediv_le dlo2.toInt (2 ^ 24) (by norm_num)
    push_cast at this ⊢
    have e : (2 : ℝ) ^ 54 * Complex.normSq (x + latticePt q.1 q.2) / 2 ^ 24 =
        2 ^ 30 * Complex.normSq (x + latticePt q.1 q.2) := by ring
    have : (dlo2.toInt : ℝ) / 2 ^ 24 ≤ 2 ^ 54 * Complex.normSq (x + latticePt q.1 q.2) / 2 ^ 24 :=
      div_le_div_of_nonneg_right hd2 (by norm_num)
    linarith
  cases ar with
  | none =>
    simp only
    exact ⟨fun h => absurd h (by simp), fun l h => by cases h; exact trivialLam_valid _ x q⟩
  | some pp =>
    obtain ⟨pl, ph⟩ := pp
    simp only
    obtain ⟨hord, hwid, R, hR, ψ, hψ0, hψ1, hd⟩ := har pl ph rfl
    by_cases hg : (decide (-FG ≤ pl) && decide (ph < 2 * FG)) = true
    swap
    · rw [ite_not_false (by simpa using hg)]
      exact ⟨fun h => absurd h (by simp), fun l h => by cases h; exact trivialLam_valid _ x q⟩
    rw [ite_not_true hg]
    obtain ⟨hg1, hg2⟩ := and_dec hg
    have nF : (-FG).toInt = -1509949440 := by rw [toInt_neg _ (by rw [FG_v]; unfold T; norm_num), FG_v]
    rw [le_iff, nF] at hg1
    rw [lt_iff, FG2_v] at hg2
    refine ⟨fun h => absurd h (by simp), fun l h => ?_⟩
    cases h
    have hnorm : ‖x + latticePt q.1 q.2‖ = R := by rw [hd]; exact norm_polar hR.le
    refine ⟨fun _ => ⟨hd2lo, hg1, hg2, hord, hwid, ⟨R, hR, ψ, hψ0, hψ1, hd⟩⟩, ?_, ?_, rfl, ?_, ?_⟩
    · -- covered arc
      intro hc τ j h0 h1'
      have hdhi0' : 0 ≤ dhi.toInt := by exact_mod_cast hdhi0
      obtain ⟨hdhi2, i, eca, ecb, _⟩ := covArc_spec hg1 hg2 hord hdhi0' hc
      obtain ⟨b0, b1, b2⟩ := acosLo_spec (4 * dhi)
      have e4 : (4 * dhi).toInt = 4 * dhi.toInt := by
        rw [toInt_mul _ _ (by rw [lt 4 (by unfold T; norm_num)]; unfold T; omega)
          (by rw [lt 4 (by unfold T; norm_num)]; unfold T; omega), lt 4 (by unfold T; norm_num)]
        norm_num
      rw [e4] at b2
      have h0' : ((ph.toInt - (acosLo (4 * dhi)).toInt + i * 1509949440 : ℤ) : ℝ) ≤ τ + j * 1509949440 := by
        rw [← eca]; exact h0
      have h1'' : τ + j * 1509949440 ≤ ((pl.toInt + (acosLo (4 * dhi)).toInt + i * 1509949440 : ℤ) : ℝ) := by
        rw [← ecb]; exact h1'
      refine cov_of_arc hR hd hψ0 hψ1 ?_ hdhi2 b0 ?_ τ j h0' h1''
      · rw [← hnorm]; exact hhi
      · exact_mod_cast b2
    · -- window
      intro _ τ hout hin
      obtain ⟨r0, r1, r2⟩ := Rinv_spec
      generalize Rinv = Ri at r0 r1 r2 hout ⊢
      have e8 : (dlo * 8).toInt = dlo.toInt * 8 := by
        rw [toInt_mul _ _ (by rw [lt 8 (by unfold T; norm_num)]; unfold T; omega)
          (by rw [lt 8 (by unfold T; norm_num)]; unfold T; omega), lt 8 (by unfold T; norm_num)]
        norm_num
      have hpr0 : 0 ≤ dlo.toInt * 8 * Ri.toInt := mul_nonneg (mul_nonneg hlo0 (by norm_num)) r0
      have hpr1 : dlo.toInt * 8 * Ri.toInt ≤ 536870912 * 8 * 536870912 :=
        mul_le_mul (by omega) r1 r0 (by norm_num)
      have em : (dlo * 8 * Ri).toInt = dlo.toInt * 8 * Ri.toInt := by
        rw [toInt_mul _ _ (by rw [e8]; unfold T; linarith) (by rw [e8]; unfold T; linarith), e8]
      have ec : ((dlo * 8 * Ri) >>> 30).toInt = dlo.toInt * 8 * Ri.toInt / 2 ^ 30 := by
        rw [toInt_shr_lit _ 30 (by norm_num), em]
      obtain ⟨a0, a1, a2⟩ := acosHi_spec ((dlo * 8 * Ri) >>> 30)
      rw [ec] at a2
      have hcn : 0 ≤ dlo.toInt * 8 * Ri.toInt / 2 ^ 30 := Int.ediv_nonneg hpr0 (by norm_num)
      -- the window ends
      set A := acosHi ((dlo * 8 * Ri) >>> 30) with hA
      have es : (pl - A).toInt = pl.toInt - A.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
      have ea : (ph + A).toInt = ph.toInt + A.toInt := toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
      obtain ⟨i, h1w, h2w, _, _⟩ := normArc_spec (pl - A) (ph + A) (by rw [es]; omega) (by rw [es]; omega)
        (by rw [ea]; omega) (by rw [ea]; omega)
      rw [es] at h1w
      rw [ea] at h2w
      refine win_of_arc (i := i) hR hd hψ0 hψ1 a0 a1 a2 (div_nonneg (by exact_mod_cast hcn) (by norm_num)) ?_
        (dR := (dlo.toInt : ℝ) / 2 ^ 27) ?_ τ ?_ hin
      · -- `c / 2³⁰ ≤ (dlo/2²⁷) / (2 teMax)`
        have hT := teMaxZ_spec.2.1
        have hT' : (0 : ℝ) < teMaxZ := by exact_mod_cast (by omega : (0 : ℤ) < teMaxZ)
        have q1 := ediv_mul_le_R (dlo.toInt * 8 * Ri.toInt) (2 ^ 30) (by norm_num)
        generalize dlo.toInt * 8 * Ri.toInt / 2 ^ 30 = c at q1 ⊢
        have hdl : (0 : ℝ) ≤ dlo.toInt := by exact_mod_cast hlo0
        have q2 : (dlo.toInt : ℝ) * 8 * Ri.toInt ≤ (dlo.toInt : ℝ) * 8 * (2 ^ 60 / (2 * teMaxZ)) :=
          mul_le_mul_of_nonneg_left r2 (by linarith)
        push_cast at q1
        have e : (dlo.toInt : ℝ) / 2 ^ 27 / (2 * ((teMaxZ : ℝ) / 2 ^ 30)) =
            (dlo.toInt : ℝ) * 8 * (2 ^ 60 / (2 * teMaxZ)) / 2 ^ 30 / 2 ^ 30 := by
          field_simp; ring
        rw [e, div_le_iff₀ (by norm_num)]
        have e2 : (dlo.toInt : ℝ) * 8 * (2 ^ 60 / (2 * teMaxZ)) / 2 ^ 30 / 2 ^ 30 * 2 ^ 30 =
            (dlo.toInt : ℝ) * 8 * (2 ^ 60 / (2 * teMaxZ)) / 2 ^ 30 := by ring
        rw [e2, le_div_iff₀ (by norm_num)]
        linarith
      · rw [div_le_iff₀ (by norm_num), ← hnorm]; linarith
      · intro j hj
        apply hout j
        dsimp only
        rw [h1w, h2w]
        push_cast at hj ⊢
        exact hj
    · -- the window starts at a nonnegative angle
      intro _
      dsimp only
      obtain ⟨a0, a1, _⟩ := acosHi_spec ((dlo * 8 * Rinv) >>> 30)
      generalize acosHi ((dlo * 8 * Rinv) >>> 30) = A at a0 a1 ⊢
      have es : (pl - A).toInt = pl.toInt - A.toInt := toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)
      have ea : (ph + A).toInt = ph.toInt + A.toInt := toInt_add _ _ (by unfold T; omega) (by unfold T; omega)
      obtain ⟨i, _, _, hr, _⟩ := normArc_spec (pl - A) (ph + A) (by rw [es]; omega) (by rw [es]; omega)
        (by rw [ea]; omega) (by rw [ea]; omega)
      exact hr (by rw [es]; omega) (by rw [es]; omega)
    · -- ranges of the covered arc
      intro hc
      have hdhi0' : 0 ≤ dhi.toInt := by exact_mod_cast hdhi0
      obtain ⟨_, i, eca, ecb, hi1, hi2⟩ := covArc_spec hg1 hg2 hord hdhi0' hc
      obtain ⟨b0, b1, _⟩ := acosLo_spec (4 * dhi)
      dsimp only
      rw [eca, ecb]
      omega

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

/-- The distance from `0` to an interval `[a0, a1]`. -/
lemma dist0_spec {a0 a1 : Int64} {u : ℝ} (h0 : (a0.toInt : ℝ) ≤ u) (h1 : u ≤ a1.toInt)
    (r0 : -1518500249 < a0.toInt) (r1 : a1.toInt < 1518500249) :
    let dx := if 0 < a0 then a0 else if a1 < 0 then -a1 else 0
    0 ≤ dx.toInt ∧ dx.toInt < 1518500249 ∧ (dx.toInt : ℝ) ^ 2 ≤ u ^ 2 := by
  intro dx
  have z : (0 : Int64).toInt = 0 := rfl
  have hle : a0.toInt ≤ a1.toInt := by
    have : (a0.toInt : ℝ) ≤ a1.toInt := h0.trans h1
    exact_mod_cast this
  by_cases c1 : 0 < a0
  · have hd : dx = a0 := if_pos c1
    rw [hd]
    rw [lt_iff, z] at c1
    have : (0 : ℝ) < a0.toInt := by exact_mod_cast c1
    refine ⟨c1.le, by omega, ?_⟩
    nlinarith
  · have hd1 : dx = if a1 < 0 then -a1 else 0 := if_neg c1
    rw [lt_iff, z, not_lt] at c1
    by_cases c2 : a1 < 0
    · have hd : dx = -a1 := by rw [hd1, if_pos c2]
      rw [hd]
      rw [lt_iff, z] at c2
      have e : (-a1).toInt = -a1.toInt := toInt_neg a1 (by unfold T; omega)
      rw [e]
      have : (a1.toInt : ℝ) < 0 := by exact_mod_cast c2
      refine ⟨by omega, by omega, ?_⟩
      push_cast
      nlinarith
    · have hd : dx = 0 := by rw [hd1, if_neg c2]
      rw [hd, z]
      exact ⟨le_refl _, by norm_num, by simp; positivity⟩

lemma iabs_spec (a : Int64) (h : -T < a.toInt) : (iabs a).toInt = |a.toInt| := by
  unfold iabs
  have z : (0 : Int64).toInt = 0 := rfl
  split_ifs with c
  · rw [lt_iff, z] at c
    rw [toInt_neg a h, abs_of_neg c]
  · rw [lt_iff, z, not_lt] at c
    rw [abs_of_nonneg c]

lemma max_abs_ge {a0 a1 : Int64} {u : ℝ} (h0 : (a0.toInt : ℝ) ≤ u) (h1 : u ≤ a1.toInt) :
    |u| ≤ max |(a0.toInt : ℝ)| |(a1.toInt : ℝ)| := by
  rw [abs_le]
  constructor
  · have : -|(a0.toInt : ℝ)| ≤ a0.toInt := neg_abs_le _
    have : |(a0.toInt : ℝ)| ≤ max |(a0.toInt : ℝ)| |(a1.toInt : ℝ)| := le_max_left _ _
    linarith
  · have : (a1.toInt : ℝ) ≤ |(a1.toInt : ℝ)| := le_abs_self _
    have : |(a1.toInt : ℝ)| ≤ max |(a0.toInt : ℝ)| |(a1.toInt : ℝ)| := le_max_right _ _
    linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma max_toInt (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  show (if a ≤ b then b else a).toInt = max a.toInt b.toInt
  split_ifs with h
  · rw [le_iff] at h; rw [max_eq_right h]
  · rw [le_iff, not_le] at h; rw [max_eq_left h.le]

set_option maxHeartbeats 4000000 in
/-- **The data of a lattice term from a box of `2²⁷ d`.** -/
theorem mkLam_spec {a0 a1 b0 b1 : Int64} {x : ℂ} {q : ℤ × ℤ}
    (ha0 : (a0.toInt : ℝ) ≤ 2 ^ 27 * (x + latticePt q.1 q.2).re)
    (ha1 : 2 ^ 27 * (x + latticePt q.1 q.2).re ≤ a1.toInt)
    (hb0 : (b0.toInt : ℝ) ≤ 2 ^ 27 * (x + latticePt q.1 q.2).im)
    (hb1 : 2 ^ 27 * (x + latticePt q.1 q.2).im ≤ b1.toInt) :
    (mkLam a0 a1 b0 b1 = none → Irrel (x + latticePt q.1 q.2)) ∧
    (∀ l, mkLam a0 a1 b0 b1 = some l → LamValid l x q) := by
  unfold mkLam
  by_cases g : (inB a0 1518500249 && inB a1 1518500249 && inB b0 1518500249 && inB b1 1518500249) = true
  swap
  · rw [ite_not_false (by simpa using g)]
    exact ⟨fun h => absurd h (by simp), fun l h => by cases h; exact trivialLam_valid _ x q⟩
  rw [ite_not_true g]
  simp only [Bool.and_eq_true] at g
  obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := g
  have eB : (1518500249 : Int64).toInt = 1518500249 := lt _ (by unfold T; norm_num)
  obtain ⟨r0, r0'⟩ := inB_spec g0 (by rw [eB]; norm_num) (by rw [eB]; unfold T; norm_num)
  obtain ⟨r1, r1'⟩ := inB_spec g1 (by rw [eB]; norm_num) (by rw [eB]; unfold T; norm_num)
  obtain ⟨r2, r2'⟩ := inB_spec g2 (by rw [eB]; norm_num) (by rw [eB]; unfold T; norm_num)
  obtain ⟨r3, r3'⟩ := inB_spec g3 (by rw [eB]; norm_num) (by rw [eB]; unfold T; norm_num)
  rw [eB] at r0 r0' r1 r1' r2 r2' r3 r3'
  set d := x + latticePt q.1 q.2 with hd
  -- `dlo2`
  obtain ⟨dx0, dx1, dx2⟩ := dist0_spec ha0 ha1 (by omega) r1'
  obtain ⟨dy0, dy1, dy2⟩ := dist0_spec hb0 hb1 (by omega) r3'
  generalize (if 0 < a0 then a0 else if a1 < 0 then -a1 else 0) = dx at dx0 dx1 dx2 ⊢
  generalize (if 0 < b0 then b0 else if b1 < 0 then -b1 else 0) = dy at dy0 dy1 dy2 ⊢
  have sq1 : dx.toInt * dx.toInt < 2305843009213693952 := by
    have := mul_lt_mul'' dx1 dx1 dx0 dx0; linarith
  have sq2 : dy.toInt * dy.toInt < 2305843009213693952 := by
    have := mul_lt_mul'' dy1 dy1 dy0 dy0; linarith
  have sq1' : 0 ≤ dx.toInt * dx.toInt := mul_nonneg dx0 dx0
  have sq2' : 0 ≤ dy.toInt * dy.toInt := mul_nonneg dy0 dy0
  have ex : (dx * dx).toInt = dx.toInt * dx.toInt :=
    toInt_mul _ _ (by unfold T; linarith) (by unfold T; linarith)
  have ey : (dy * dy).toInt = dy.toInt * dy.toInt :=
    toInt_mul _ _ (by unfold T; linarith) (by unfold T; linarith)
  have e2 : (dx * dx + dy * dy).toInt = dx.toInt * dx.toInt + dy.toInt * dy.toInt := by
    rw [toInt_add _ _ (by rw [ex, ey]; unfold T; linarith) (by rw [ex, ey]; unfold T; linarith), ex, ey]
  have hns : Complex.normSq d = d.re ^ 2 + d.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hd2 : ((dx * dx + dy * dy).toInt : ℝ) ≤ 2 ^ 54 * Complex.normSq d := by
    rw [e2, hns]; push_cast
    nlinarith
  have hd20 : 0 ≤ (dx * dx + dy * dy).toInt := by rw [e2]; positivity
  -- `dlo`
  obtain ⟨l0, l1⟩ := isqrtLo_spec (dx * dx + dy * dy) hd20
  have hlo : ((isqrtLo (dx * dx + dy * dy)).toInt : ℝ) ≤ 2 ^ 27 * ‖d‖ := by
    have h1 : ((isqrtLo (dx * dx + dy * dy)).toInt : ℝ) * (isqrtLo (dx * dx + dy * dy)).toInt ≤
        2 ^ 54 * Complex.normSq d := by
      have : (((isqrtLo (dx * dx + dy * dy)).toInt * (isqrtLo (dx * dx + dy * dy)).toInt : ℤ) : ℝ) ≤
          ((dx * dx + dy * dy).toInt : ℝ) := by exact_mod_cast l1
      push_cast at this; linarith
    have hn : Complex.normSq d = ‖d‖ ^ 2 := by rw [Complex.norm_eq_abs, Complex.sq_abs]
    rw [hn] at h1
    have h0 : (0 : ℝ) ≤ (isqrtLo (dx * dx + dy * dy)).toInt := by exact_mod_cast l0
    nlinarith [norm_nonneg d]
  -- `dhi`
  have ea0 := iabs_spec a0 (by unfold T; omega)
  have ea1 := iabs_spec a1 (by unfold T; omega)
  have eb0 := iabs_spec b0 (by unfold T; omega)
  have eb1 := iabs_spec b1 (by unfold T; omega)
  have hmx : (max (iabs a0) (iabs a1)).toInt = max |a0.toInt| |a1.toInt| := by
    rw [max_toInt, ea0, ea1]
  have hmy : (max (iabs b0) (iabs b1)).toInt = max |b0.toInt| |b1.toInt| := by
    rw [max_toInt, eb0, eb1]
  generalize max (iabs a0) (iabs a1) = mx at hmx ⊢
  generalize max (iabs b0) (iabs b1) = my at hmy ⊢
  have hmx0 : 0 ≤ mx.toInt := by rw [hmx]; exact le_max_of_le_left (abs_nonneg _)
  have hmx1 : mx.toInt < 1518500249 := by rw [hmx]; apply max_lt <;> rw [abs_lt] <;> constructor <;> omega
  have hmy0 : 0 ≤ my.toInt := by rw [hmy]; exact le_max_of_le_left (abs_nonneg _)
  have hmy1 : my.toInt < 1518500249 := by rw [hmy]; apply max_lt <;> rw [abs_lt] <;> constructor <;> omega
  have sq3 : mx.toInt * mx.toInt < 2305843009213693952 := by
    have := mul_lt_mul'' hmx1 hmx1 hmx0 hmx0; linarith
  have sq4 : my.toInt * my.toInt < 2305843009213693952 := by
    have := mul_lt_mul'' hmy1 hmy1 hmy0 hmy0; linarith
  have sq3' : 0 ≤ mx.toInt * mx.toInt := mul_nonneg hmx0 hmx0
  have sq4' : 0 ≤ my.toInt * my.toInt := mul_nonneg hmy0 hmy0
  have emx : (mx * mx).toInt = mx.toInt * mx.toInt :=
    toInt_mul _ _ (by unfold T; linarith) (by unfold T; linarith)
  have emy : (my * my).toInt = my.toInt * my.toInt :=
    toInt_mul _ _ (by unfold T; linarith) (by unfold T; linarith)
  have em2 : (mx * mx + my * my).toInt = mx.toInt * mx.toInt + my.toInt * my.toInt := by
    rw [toInt_add _ _ (by rw [emx, emy]; unfold T; linarith) (by rw [emx, emy]; unfold T; linarith), emx, emy]
  obtain ⟨u0, u1, _⟩ := isqrtHi_spec (mx * mx + my * my) (by rw [em2]; linarith)
    (by rw [em2]; linarith)
  have hhi : 2 ^ 27 * ‖d‖ ≤ ((isqrtHi (mx * mx + my * my)).toInt : ℝ) := by
    have hx : |2 ^ 27 * d.re| ≤ (mx.toInt : ℝ) := by
      rw [hmx]; push_cast; exact max_abs_ge ha0 ha1
    have hy : |2 ^ 27 * d.im| ≤ (my.toInt : ℝ) := by
      rw [hmy]; push_cast; exact max_abs_ge hb0 hb1
    have h1 : (2 ^ 27 * ‖d‖) ^ 2 ≤ (mx.toInt : ℝ) ^ 2 + (my.toInt : ℝ) ^ 2 := by
      have hn : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
        rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring
      have a1' : (2 ^ 27 * d.re) ^ 2 ≤ (mx.toInt : ℝ) ^ 2 := by
        rw [← sq_abs (2 ^ 27 * d.re)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have a2' : (2 ^ 27 * d.im) ^ 2 ≤ (my.toInt : ℝ) ^ 2 := by
        rw [← sq_abs (2 ^ 27 * d.im)]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      nlinarith
    have h2 : (mx.toInt : ℝ) ^ 2 + (my.toInt : ℝ) ^ 2 ≤
        ((isqrtHi (mx * mx + my * my)).toInt : ℝ) * (isqrtHi (mx * mx + my * my)).toInt := by
      have : (((mx * mx + my * my).toInt : ℤ) : ℝ) ≤
          (((isqrtHi (mx * mx + my * my)).toInt * (isqrtHi (mx * mx + my * my)).toInt : ℤ) : ℝ) := by
        exact_mod_cast u1
      rw [em2] at this; push_cast at this; nlinarith
    have h0 : (0 : ℝ) ≤ (isqrtHi (mx * mx + my * my)).toInt := by exact_mod_cast u0
    nlinarith [norm_nonneg d]
  apply mkLamCore_spec hd2 l0 hlo hhi
  intro pl ph har
  split_ifs at har with hpos
  obtain ⟨o1, o2, _, _, R, hR, ψ, hψ0, hψ1, hx, hy⟩ := argBox_spec har (2 ^ 27 * d.re) (2 ^ 27 * d.im)
    ha0 ha1 hb0 hb1
  refine ⟨o1, o2, R / 2 ^ 27, by positivity, ψ, hψ0, hψ1, ?_⟩
  apply Complex.ext
  · show d.re = R / 2 ^ 27 * Real.cos ψ
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith
  · show d.im = R / 2 ^ 27 * Real.sin ψ
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma sqrt3_27 : (232471924 : ℝ) ≤ 2 ^ 27 * Real.sqrt 3 ∧ 2 ^ 27 * Real.sqrt 3 ≤ 232471925 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
/-- The data of the lattice term `(nn, mm)` (indices) at the cell `[x0, x1] × [y0, y1]` (scale `2²⁷`). -/
theorem lamTerm_spec {x0 x1 y0 y1 : Int64} {nm : ℕ × ℕ} (hn : nm.1 < 5) (hm : nm.2 < 7)
    (r1 : -2 ^ 40 < x0.toInt) (r2 : x1.toInt < 2 ^ 40) (r3 : -2 ^ 40 < y0.toInt) (r4 : y1.toInt < 2 ^ 40)
    {x : ℂ} (hx0 : (x0.toInt : ℝ) ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ x1.toInt)
    (hy0 : (y0.toInt : ℝ) ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ y1.toInt) :
    (lamTerm x0 x1 y0 y1 nm = none →
      Irrel (x + latticePt ((nm.2 : ℤ) - 3) ((nm.1 : ℤ) - 2))) ∧
    (∀ l, lamTerm x0 x1 y0 y1 nm = some l → LamValid l x ((nm.2 : ℤ) - 3, (nm.1 : ℤ) - 2)) := by
  unfold lamTerm
  dsimp only
  have h1 : (x0.toInt : ℝ) ≤ x1.toInt := hx0.trans hx1
  have h2 : (y0.toInt : ℝ) ≤ y1.toInt := hy0.trans hy1
  have h1' : x0.toInt ≤ x1.toInt := by exact_mod_cast h1
  have h2' : y0.toInt ≤ y1.toInt := by exact_mod_cast h2
  -- n, m
  have en : (Int64.ofNat nm.1 - 2).toInt = (nm.1 : ℤ) - 2 := by
    have e1 : (Int64.ofNat nm.1).toInt = nm.1 := toInt_ofNat _ (by unfold T; omega)
    rw [toInt_sub _ _ (by rw [e1, lt 2 (by unfold T; norm_num)]; unfold T; omega)
      (by rw [e1, lt 2 (by unfold T; norm_num)]; unfold T; omega), e1, lt 2 (by unfold T; norm_num)]
    norm_num
  have em : (Int64.ofNat nm.2 - 3).toInt = (nm.2 : ℤ) - 3 := by
    have e1 : (Int64.ofNat nm.2).toInt = nm.2 := toInt_ofNat _ (by unfold T; omega)
    rw [toInt_sub _ _ (by rw [e1, lt 3 (by unfold T; norm_num)]; unfold T; omega)
      (by rw [e1, lt 3 (by unfold T; norm_num)]; unfold T; omega), e1, lt 3 (by unfold T; norm_num)]
    norm_num
  generalize Int64.ofNat nm.1 - 2 = n at en ⊢
  generalize Int64.ofNat nm.2 - 3 = m at em ⊢
  have hn1 : -2 ≤ n.toInt ∧ n.toInt ≤ 2 := by rw [en]; omega
  have hm1 : -3 ≤ m.toInt ∧ m.toInt ≤ 3 := by rw [em]; omega
  have eC : C27.toInt = 134217728 := by unfold C27; exact lt _ (by unfold T; norm_num)
  have e2m : (2 * m).toInt = 2 * m.toInt := by
    rw [toInt_mul _ _ (by rw [lt 2 (by unfold T; norm_num)]; unfold T; omega)
      (by rw [lt 2 (by unfold T; norm_num)]; unfold T; omega), lt 2 (by unfold T; norm_num)]; norm_num
  have e2mn : (2 * m + n).toInt = 2 * m.toInt + n.toInt := by
    rw [toInt_add _ _ (by rw [e2m]; unfold T; omega) (by rw [e2m]; unfold T; omega), e2m]
  have elx : ((2 * m + n) * C27).toInt = (2 * m.toInt + n.toInt) * 134217728 := by
    rw [toInt_mul _ _ (by rw [e2mn, eC]; unfold T; omega) (by rw [e2mn, eC]; unfold T; omega), e2mn, eC]
  have ex0 : (x0 + (2 * m + n) * C27).toInt = x0.toInt + (2 * m.toInt + n.toInt) * 134217728 := by
    rw [toInt_add _ _ (by rw [elx]; unfold T; omega) (by rw [elx]; unfold T; omega), elx]
  have ex1 : (x1 + (2 * m + n) * C27).toInt = x1.toInt + (2 * m.toInt + n.toInt) * 134217728 := by
    rw [toInt_add _ _ (by rw [elx]; unfold T; omega) (by rw [elx]; unfold T; omega), elx]
  have eLO : S3LO27.toInt = 232471924 := by unfold S3LO27; exact lt _ (by unfold T; norm_num)
  have eHI : S3HI27.toInt = 232471925 := by unfold S3HI27; exact lt _ (by unfold T; norm_num)
  have enLO : (n * S3LO27).toInt = n.toInt * 232471924 := by
    rw [toInt_mul _ _ (by rw [eLO]; unfold T; omega) (by rw [eLO]; unfold T; omega), eLO]
  have enHI : (n * S3HI27).toInt = n.toInt * 232471925 := by
    rw [toInt_mul _ _ (by rw [eHI]; unfold T; omega) (by rw [eHI]; unfold T; omega), eHI]
  have z : (0 : Int64).toInt = 0 := rfl
  have hs := sqrt3_27
  -- the box of `2²⁷ d`
  set d := x + latticePt (m.toInt) (n.toInt) with hd
  have hdre : d.re = x.re + (2 * m.toInt + n.toInt) := by rw [hd]; simp
  have hdim : d.im = x.im + Real.sqrt 3 * n.toInt := by rw [hd]; simp
  have hn0R : -2 ≤ (n.toInt : ℝ) ∧ (n.toInt : ℝ) ≤ 2 :=
    ⟨by exact_mod_cast hn1.1, by exact_mod_cast hn1.2⟩
  have hbox := mkLam_spec (a0 := x0 + (2 * m + n) * C27) (a1 := x1 + (2 * m + n) * C27)
    (b0 := y0 + if 0 ≤ n then n * S3LO27 else n * S3HI27)
    (b1 := y1 + if 0 ≤ n then n * S3HI27 else n * S3LO27) (x := x) (q := (m.toInt, n.toInt)) ?_ ?_ ?_ ?_
  · rw [en, em] at hbox
    exact hbox
  · rw [ex0, hdre]; push_cast; linarith
  · rw [ex1, hdre]; push_cast; linarith
  · rw [hdim]
    by_cases hn0 : 0 ≤ n
    · rw [if_pos hn0]
      rw [le_iff, z] at hn0
      rw [toInt_add _ _ (by rw [enLO]; unfold T; omega) (by rw [enLO]; unfold T; omega), enLO]
      push_cast
      have : (n.toInt : ℝ) * 232471924 ≤ 2 ^ 27 * (Real.sqrt 3 * n.toInt) := by
        have h0 : (0 : ℝ) ≤ n.toInt := by exact_mod_cast hn0
        nlinarith
      linarith
    · rw [if_neg hn0]
      rw [le_iff, z, not_le] at hn0
      rw [toInt_add _ _ (by rw [enHI]; unfold T; omega) (by rw [enHI]; unfold T; omega), enHI]
      push_cast
      have : (n.toInt : ℝ) * 232471925 ≤ 2 ^ 27 * (Real.sqrt 3 * n.toInt) := by
        have h0 : (n.toInt : ℝ) < 0 := by exact_mod_cast hn0
        nlinarith
      linarith
  · rw [hdim]
    by_cases hn0 : 0 ≤ n
    · rw [if_pos hn0]
      rw [le_iff, z] at hn0
      rw [toInt_add _ _ (by rw [enHI]; unfold T; omega) (by rw [enHI]; unfold T; omega), enHI]
      push_cast
      have : 2 ^ 27 * (Real.sqrt 3 * n.toInt) ≤ (n.toInt : ℝ) * 232471925 := by
        have h0 : (0 : ℝ) ≤ n.toInt := by exact_mod_cast hn0
        nlinarith
      linarith
    · rw [if_neg hn0]
      rw [le_iff, z, not_le] at hn0
      rw [toInt_add _ _ (by rw [enLO]; unfold T; omega) (by rw [enLO]; unfold T; omega), enLO]
      push_cast
      have : 2 ^ 27 * (Real.sqrt 3 * n.toInt) ≤ (n.toInt : ℝ) * 232471924 := by
        have h0 : (n.toInt : ℝ) < 0 := by exact_mod_cast hn0
        nlinarith
      linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

lemma mem_pushOpt {out : Array LamI} {o : Option LamI} {l : LamI} :
    l ∈ pushOpt out o ↔ l ∈ out ∨ o = some l := by
  cases o with
  | none => simp [pushOpt]
  | some a => simp [pushOpt, eq_comm]

/-- Membership in a fold of optional pushes. -/
lemma foldl_pushOpt {β : Type} (f : β → Option LamI) (cond : β → Bool) :
    ∀ (L : List β) (out : Array LamI),
      (∀ l ∈ L.foldl (fun out nm => if cond nm = true then pushOpt out (f nm) else out) out,
        l ∈ out ∨ ∃ nm ∈ L, cond nm = true ∧ f nm = some l) ∧
      (∀ l ∈ out, l ∈ L.foldl (fun out nm => if cond nm = true then pushOpt out (f nm) else out) out) ∧
      (∀ nm ∈ L, cond nm = true → ∀ l, f nm = some l →
        l ∈ L.foldl (fun out nm => if cond nm = true then pushOpt out (f nm) else out) out)
  | [], out => ⟨fun l h => Or.inl h, fun l h => h, fun nm h => absurd h (by simp)⟩
  | a :: L, out => by
    simp only [List.foldl_cons]
    set out' := (if cond a = true then pushOpt out (f a) else out) with hout'
    obtain ⟨ih1, ih2, ih3⟩ := foldl_pushOpt f cond L out'
    have hsub : ∀ l ∈ out, l ∈ out' := by
      intro l hl; rw [hout']; split_ifs
      · exact mem_pushOpt.mpr (Or.inl hl)
      · exact hl
    refine ⟨fun l hl => ?_, fun l hl => ih2 l (hsub l hl), fun nm hnm hc l hf => ?_⟩
    · rcases ih1 l hl with h | ⟨nm, hnm, hc, hf⟩
      · rw [hout'] at h
        split_ifs at h with hca
        · rcases mem_pushOpt.mp h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨a, List.mem_cons_self _ _, hca, h⟩
        · exact Or.inl h
      · exact Or.inr ⟨nm, List.mem_cons_of_mem _ hnm, hc, hf⟩
    · rcases List.mem_cons.mp hnm with h | h
      · subst h
        apply ih2
        rw [hout', if_pos hc]
        exact mem_pushOpt.mpr (Or.inr hf)
      · exact ih3 nm h hc l hf

lemma mem_lamIdx {a b : ℕ} (ha : a < 5) (hb : b < 7) : (a, b) ∈ lamIdx := by
  unfold lamIdx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

lemma lamIdx_bounds {nm : ℕ × ℕ} (h : nm ∈ lamIdx) : nm.1 < 5 ∧ nm.2 < 7 := by
  unfold lamIdx at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

/-- **The lattice terms of a cell.** -/
theorem lamBoxG_spec {x0 x1 y0 y1 : Int64} (skip0 : Bool)
    (r1 : -2 ^ 40 < x0.toInt) (r2 : x1.toInt < 2 ^ 40) (r3 : -2 ^ 40 < y0.toInt) (r4 : y1.toInt < 2 ^ 40)
    {x : ℂ} (hx0 : (x0.toInt : ℝ) ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ x1.toInt)
    (hy0 : (y0.toInt : ℝ) ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ y1.toInt) :
    (∀ l ∈ lamBoxG x0 x1 y0 y1 skip0, ∃ q, LamValid l x q) ∧
    (∀ m n : ℤ, -3 ≤ m → m ≤ 3 → -2 ≤ n → n ≤ 2 → ¬(skip0 = true ∧ m = 0 ∧ n = 0) →
      Irrel (x + latticePt m n) ∨ ∃ l ∈ lamBoxG x0 x1 y0 y1 skip0, LamValid l x (m, n)) := by
  have hf := foldl_pushOpt (lamTerm x0 x1 y0 y1) (fun nm => !(skip0 && nm.1 == 2 && nm.2 == 3)) lamIdx #[]
  have e : lamBoxG x0 x1 y0 y1 skip0 = lamIdx.foldl (fun out nm =>
      if (!(skip0 && nm.1 == 2 && nm.2 == 3)) = true then pushOpt out (lamTerm x0 x1 y0 y1 nm) else out) #[] := rfl
  rw [e]
  obtain ⟨h1, _, h3⟩ := hf
  refine ⟨fun l hl => ?_, fun m n hm0 hm1 hn0 hn1 hskip => ?_⟩
  · rcases h1 l hl with h | ⟨nm, hnm, _, hfl⟩
    · simp at h
    · obtain ⟨hb1, hb2⟩ := lamIdx_bounds hnm
      exact ⟨_, (lamTerm_spec hb1 hb2 r1 r2 r3 r4 hx0 hx1 hy0 hy1).2 l hfl⟩
  · set nm : ℕ × ℕ := ((n + 2).toNat, (m + 3).toNat) with hnm
    have hb1 : nm.1 < 5 := by rw [hnm]; simp only; omega
    have hb2 : nm.2 < 7 := by rw [hnm]; simp only; omega
    have hq1 : ((nm.2 : ℤ) - 3) = m := by rw [hnm]; simp only; omega
    have hq2 : ((nm.1 : ℤ) - 2) = n := by rw [hnm]; simp only; omega
    have hc : (!(skip0 && nm.1 == 2 && nm.2 == 3)) = true := by
      rw [hnm]
      cases skip0
      · simp
      · simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hcon
        push_neg at hcon
        apply hskip
        exact ⟨rfl, by omega, by omega⟩
    have hT := lamTerm_spec hb1 hb2 r1 r2 r3 r4 hx0 hx1 hy0 hy1
    rw [hq1, hq2] at hT
    cases hlt : lamTerm x0 x1 y0 y1 nm with
    | none => exact Or.inl (hT.1 hlt)
    | some l => exact Or.inr ⟨l, h3 nm (mem_lamIdx hb1 hb2) hc l hlt, hT.2 l hlt⟩

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price hexR foldAngle prB latticePt KIntegrand KI_eq_zero_of_term
  inner2_polar normSq_polar tval_polar KIntegrand_periodic)
open FourteenCover.C (cdiv)
open scoped Real

/-- Lattice terms outside the `7 × 5` window are irrelevant near the fundamental domain. -/
lemma far_irrel {x : ℂ} (hx1 : -1 ≤ x.re) (hx2 : x.re ≤ 2) (hy1 : -1 ≤ x.im) (hy2 : x.im ≤ 1) {m n : ℤ}
    (h : ¬(-3 ≤ m ∧ m ≤ 3 ∧ -2 ≤ n ∧ n ≤ 2)) : Irrel (x + latticePt m n) := by
  apply irrel_of_far
  have hT : 2 * ((teMaxZ : ℝ) / 2 ^ 30) ≤ 4 := by
    have := teMaxZ_spec.2.2
    have : (teMaxZ : ℝ) ≤ 2147483648 := by exact_mod_cast this
    have e : (2147483648 : ℝ) = 2 * 2 ^ 30 := by norm_num
    rw [e] at this
    have : (teMaxZ : ℝ) / 2 ^ 30 ≤ 2 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  refine hT.trans ?_
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : (1.7 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  by_cases hn : -2 ≤ n ∧ n ≤ 2
  · -- `|m| ≥ 4`
    have hm : m ≤ -4 ∨ 4 ≤ m := by omega
    refine le_trans ?_ (Complex.abs_re_le_abs _)
    simp only [Complex.add_re, latticePt_re]
    have hnR : -2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 := ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    rcases hm with hm | hm
    · have : (m : ℝ) ≤ -4 := by exact_mod_cast hm
      rw [abs_of_neg (by linarith)]; linarith
    · have : (4 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_pos (by linarith)]; linarith
  · -- `|n| ≥ 3`
    have hn' : n ≤ -3 ∨ 3 ≤ n := by omega
    refine le_trans ?_ (Complex.abs_im_le_abs _)
    simp only [Complex.add_im, latticePt_im]
    rcases hn' with hn' | hn'
    · have : (n : ℝ) ≤ -3 := by exact_mod_cast hn'
      rw [abs_of_neg (by nlinarith)]; nlinarith
    · have : (3 : ℝ) ≤ n := by exact_mod_cast hn'
      rw [abs_of_pos (by nlinarith)]; nlinarith

/-- **All lattice terms at a point of a cell** near the fundamental domain. -/
theorem cell_terms {x0 x1 y0 y1 : Int64} (r1 : -134217728 ≤ x0.toInt) (r2 : x1.toInt ≤ 268435456)
    (r3 : -134217728 ≤ y0.toInt) (r4 : y1.toInt ≤ 134217728)
    {x : ℂ} (hx0 : (x0.toInt : ℝ) ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ x1.toInt)
    (hy0 : (y0.toInt : ℝ) ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ y1.toInt) :
    (∀ l ∈ lamBox x0 x1 y0 y1, ∃ q, LamValid l x q) ∧
    (∀ q : ℤ × ℤ, Irrel (x + latticePt q.1 q.2) ∨ ∃ l ∈ lamBox x0 x1 y0 y1, LamValid l x q) := by
  have h := lamBoxG_spec false (by omega) (by omega) (by omega) (by omega) hx0 hx1 hy0 hy1
  refine ⟨h.1, fun q => ?_⟩
  by_cases hq : -3 ≤ q.1 ∧ q.1 ≤ 3 ∧ -2 ≤ q.2 ∧ q.2 ≤ 2
  · exact h.2 q.1 q.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 (by simp)
  · left
    have r1' : (-134217728 : ℝ) ≤ x0.toInt := by exact_mod_cast r1
    have r2' : (x1.toInt : ℝ) ≤ 268435456 := by exact_mod_cast r2
    have r3' : (-134217728 : ℝ) ≤ y0.toInt := by exact_mod_cast r3
    have r4' : (y1.toInt : ℝ) ≤ 134217728 := by exact_mod_cast r4
    exact far_irrel (by linarith) (by linarith) (by linarith) (by linarith) hq

end FourteenCover.KC
