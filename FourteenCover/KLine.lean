import FourteenCover.KTabSpec

/-!
# The lines of the lattice terms on a segment (`lamLn`)

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar)
open FourteenCover.C (cdiv)
open scoped Real

/-! ### Geometry of a term on a segment -/

lemma sec2_lower {y z0 : ℝ} (hy0 : z0 ≤ y) (hz0 : -(π / 2) < z0) (hy1 : y < 3 * π / 2)
    (hc : 0 < Real.cos y) : max 0 z0 < π / 2 ∧ 1 / Real.cos (max 0 z0) ^ 2 ≤ 1 / Real.cos y ^ 2 := by
  have hpi := Real.pi_pos
  have hy2 : y < π / 2 := by
    by_contra h
    push_neg at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    linarith
  have hy3 : -(π / 2) < y := by linarith
  refine ⟨max_lt (by linarith) (by linarith), ?_⟩
  rcases le_or_lt z0 0 with h | h
  · rw [max_eq_left h, Real.cos_zero]
    have hc1 : Real.cos y ≤ 1 := Real.cos_le_one y
    rw [one_pow, div_one]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [max_eq_right h.le]
    exact sec2_mono h.le hy0 hy2

/-- Reduction of `cos(θ − ψ)` on a segment, increasing side. -/
lemma geom_inc {pl ph m e j : ℤ} (hj : m - ph = e + j * 1509949440) (hpl : pl ≤ ph)
    (he0 : -377487360 < e - 524288) (he1 : e + 524288 + (ph - pl) < 1132462080) {ψ τ : ℝ}
    (hψ0 : ang pl ≤ ψ) (hψ1 : ψ ≤ ang ph) (hτ0 : (m : ℝ) - 524288 ≤ τ) (hτ1 : τ ≤ m + 524288)
    (hc : 0 < Real.cos (angR τ - ψ)) :
    max 0 (angR (τ - m + e)) < π / 2 ∧
      1 / Real.cos (max 0 (angR (τ - m + e))) ^ 2 ≤ 1 / Real.cos (angR τ - ψ) ^ 2 := by
  have hpi := Real.pi_pos
  set y := angR τ - ψ - j * (2 * π) with hy
  have hcy : Real.cos (angR τ - ψ) = Real.cos y := by
    rw [hy, Real.cos_sub_int_mul_two_pi]
  have hmR : (m : ℝ) = ph + e + j * 1509949440 := by
    have : m = ph + e + j * 1509949440 := by linarith
    exact_mod_cast this
  have ey : y = angR (τ - m + e) + (ang ph - ψ) := by
    rw [hy, hmR]; unfold angR ang; ring
  rw [hcy] at hc ⊢
  apply sec2_lower _ _ _ hc
  · rw [ey]; linarith
  · unfold angR
    have : (e : ℝ) - 524288 > -377487360 := by exact_mod_cast he0
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [ey]
    have h1 : (e : ℝ) + 524288 + (ph - pl) < 1132462080 := by exact_mod_cast he1
    have h2 : ang ph - ψ ≤ ang ph - ang pl := by linarith
    unfold angR ang at *
    have : π * (τ - m + e) / 754974720 + (π * ph / 754974720 - π * pl / 754974720) < 3 * π / 2 := by
      rw [← sub_div, ← add_div, div_lt_iff₀ (by norm_num)]
      nlinarith
    linarith

/-- Reduction of `cos(θ − ψ)` on a segment, decreasing side. -/
lemma geom_dec {pl ph m e j : ℤ} (hj : pl - m = e + j * 1509949440) (hpl : pl ≤ ph)
    (he0 : -377487360 < e - 524288) (he1 : e + 524288 + (ph - pl) < 1132462080) {ψ τ : ℝ}
    (hψ0 : ang pl ≤ ψ) (hψ1 : ψ ≤ ang ph) (hτ0 : (m : ℝ) - 524288 ≤ τ) (hτ1 : τ ≤ m + 524288)
    (hc : 0 < Real.cos (angR τ - ψ)) :
    max 0 (angR (m - τ + e)) < π / 2 ∧
      1 / Real.cos (max 0 (angR (m - τ + e))) ^ 2 ≤ 1 / Real.cos (angR τ - ψ) ^ 2 := by
  have hpi := Real.pi_pos
  set y := ψ - angR τ - j * (2 * π) with hy
  have hcy : Real.cos (angR τ - ψ) = Real.cos y := by
    rw [hy, Real.cos_sub_int_mul_two_pi, ← Real.cos_neg]; ring_nf
  have hmR : (pl : ℝ) = m + e + j * 1509949440 := by
    have : pl = m + e + j * 1509949440 := by linarith
    exact_mod_cast this
  have ey : y = angR (m - τ + e) + (ψ - ang pl) := by
    rw [hy]; unfold angR ang; rw [hmR]; ring
  rw [hcy] at hc ⊢
  apply sec2_lower _ _ _ hc
  · rw [ey]; linarith
  · unfold angR
    have : (e : ℝ) - 524288 > -377487360 := by exact_mod_cast he0
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [ey]
    have h1 : (e : ℝ) + 524288 + (ph - pl) < 1132462080 := by exact_mod_cast he1
    have h2 : ψ - ang pl ≤ ang ph - ang pl := by linarith
    unfold angR ang at *
    have : π * (m - τ + e) / 754974720 + (π * ph / 754974720 - π * pl / 754974720) < 3 * π / 2 := by
      rw [← sub_div, ← add_div, div_lt_iff₀ (by norm_num)]
      nlinarith
    linarith

/-! ### The term value from a lower bound of `sec²` -/

/-- `S · (ϖ + 1/2 − t²/2) ≤ pS + S/2 − (D/8) s` when `D ≤ S R²`, `s ≤ sec²(θ − ψ)`, `S ϖ ≤ pS`. -/
lemma term_le {R ψ θ D s pS : ℝ} (hR : 0 < R) (hc : 0 < Real.cos (θ - ψ)) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 ^ 30 * R ^ 2) (hs : s ≤ 1 / Real.cos (θ - ψ) ^ 2) (hp : 2 ^ 30 * price θ ≤ pS) :
    2 ^ 30 * (price θ + 1 / 2 - tval ⟨R * Real.cos ψ, R * Real.sin ψ⟩ θ ^ 2 / 2) ≤
      pS + 2 ^ 29 - D / 8 * s := by
  rw [term_polar hR hc]
  have h1 : 0 ≤ 1 / Real.cos (θ - ψ) ^ 2 := by positivity
  have h2 : D / 8 * s ≤ D / 8 * (1 / Real.cos (θ - ψ) ^ 2) := mul_le_mul_of_nonneg_left hs (by positivity)
  have h3 : D / 8 * (1 / Real.cos (θ - ψ) ^ 2) ≤ 2 ^ 30 * (R ^ 2 / 8 * (1 / Real.cos (θ - ψ) ^ 2)) := by
    have : D / 8 ≤ 2 ^ 30 * (R ^ 2 / 8) := by linarith
    calc D / 8 * (1 / Real.cos (θ - ψ) ^ 2) ≤ 2 ^ 30 * (R ^ 2 / 8) * (1 / Real.cos (θ - ψ) ^ 2) :=
          mul_le_mul_of_nonneg_right this h1
      _ = _ := by ring
  nlinarith

/-- The tangent bound of `sec²` at `δ`, evaluated at `X ≥ σ + δ`. -/
lemma sec2_tangent_at {δ X σ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < π / 2) (hX0 : 0 ≤ X) (hX1 : X < π / 2)
    (hXσ : σ + δ ≤ X) :
    1 / Real.cos δ ^ 2 + 2 * kap δ * σ ≤ 1 / Real.cos X ^ 2 := by
  have h := sec2_tangent hδ0 hδ1 hX0 hX1
  have hk := kap_nonneg hδ0 hδ1
  have : 2 * kap δ * σ ≤ 2 * kap δ * (X - δ) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar)
open FourteenCover.C (cdiv)
open scoped Real

/-! ### Lines -/

/-- The real kinked line `A + q·|τ − m| / 2¹⁸` (slopes `qlo` left of `m`, `qhi` right of `m`). -/
def _root_.FourteenCover.C64.LnI.R (l : LnI) (m : ℤ) (τ : ℝ) : ℝ :=
  if τ < m then (l.A.toInt : ℝ) + l.qlo.toInt * (m - τ) / 2 ^ 18
  else (l.A.toInt : ℝ) + l.qhi.toInt * (τ - m) / 2 ^ 18

/-- Range and convexity of a line. -/
structure LineOK (l : LnI) : Prop where
  hA : -2147483648 < l.A.toInt ∧ l.A.toInt < 2147483648
  hlo : -2147483648 < l.qlo.toInt ∧ l.qlo.toInt < 2147483648
  hhi : -2147483648 < l.qhi.toInt ∧ l.qhi.toInt < 2147483648
  cvx : 0 ≤ l.qlo.toInt + l.qhi.toInt

/-- The argument data of a lattice term `d`. -/
structure LamArg (l : LamI) (d : ℂ) : Prop where
  d2lo : (l.d2lo.toInt : ℝ) ≤ 2 ^ 30 * Complex.normSq d
  plo : -1509949440 ≤ l.plo.toInt
  phi : l.phi.toInt < 3019898880
  ord : l.plo.toInt ≤ l.phi.toInt
  wid : l.phi.toInt - l.plo.toInt < 377487360
  polar : ∃ R > 0, ∃ ψ, ang l.plo.toInt ≤ ψ ∧ ψ ≤ ang l.phi.toInt ∧
    d = ⟨R * Real.cos ψ, R * Real.sin ψ⟩

lemma zero_toInt : (0 : Int64).toInt = 0 := rfl

lemma constLine_ok {c : Int64} (h1 : -2147483648 < c.toInt) (h2 : c.toInt < 2147483648) (b : Bool) :
    LineOK ⟨c, 0, 0, b⟩ :=
  ⟨⟨h1, h2⟩, by simp only [zero_toInt]; norm_num, by simp only [zero_toInt]; norm_num,
    by simp only [zero_toInt]; norm_num⟩

lemma constLine_R (c : Int64) (b : Bool) (m : ℤ) (τ : ℝ) : (LnI.R ⟨c, 0, 0, b⟩ m τ) = c.toInt := by
  unfold LnI.R; simp only [zero_toInt]; split_ifs <;> simp

/-- The term value is below the price when `t > 1`. -/
lemma term_lt_price {d : ℂ} {θ : ℝ} (ht : 1 < tval d θ) : price θ + 1 / 2 - tval d θ ^ 2 / 2 < price θ := by
  nlinarith

/-- Integer facts of the side selection. -/
lemma del_geom {m pl ph e1 e2 j1 j2 : ℤ} (h1 : e1 = m - ph - j1 * 1509949440)
    (h2 : e2 = pl - m - j2 * 1509949440) (r1 : -754974720 < e1 ∧ e1 ≤ 754974720)
    (r2 : -754974720 < e2 ∧ e2 ≤ 754974720) (hw0 : 0 ≤ ph - pl) (hw1 : ph - pl < 377487360)
    (hnot : ¬(e1 ≤ 0 ∧ e2 ≤ 0)) :
    ((e2 ≤ 0 ∨ (0 < e1 ∧ e1 ≤ e2)) → 0 < e1 ∧ e1 + 524288 + (ph - pl) < 1132462080) ∧
    (¬(e2 ≤ 0 ∨ (0 < e1 ∧ e1 ≤ e2)) → 0 < e2 ∧ e2 + 524288 + (ph - pl) < 1132462080) := by
  constructor
  · intro hC; omega
  · intro hC; omega

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar normSq_polar)
open FourteenCover.C (cdiv)
open scoped Real

/-- The term bound from a lower bound `s` of `sec²(θ − ψ)` valid for all polar forms of `d`. -/
lemma term_bound_s {l : LamI} {d : ℂ} (hA : LamArg l d) {τ : ℝ} (hin : 0 < inner2 (dir (angR τ)) d)
    {s pS : ℝ} (hs : ∀ R ψ : ℝ, 0 < R → ang l.plo.toInt ≤ ψ → ψ ≤ ang l.phi.toInt →
      0 < Real.cos (angR τ - ψ) → s ≤ 1 / Real.cos (angR τ - ψ) ^ 2)
    (hD0 : 0 ≤ l.d2lo.toInt) (hp : 2 ^ 30 * price (angR τ) ≤ pS) :
    2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ pS + 2 ^ 29 - (l.d2lo.toInt : ℝ) / 8 * s := by
  obtain ⟨R, hR, ψ, h0, h1, hd⟩ := hA.polar
  have hD := hA.d2lo
  subst hd
  rw [inner2_polar] at hin
  have hc : 0 < Real.cos (angR τ - ψ) := by
    rcases lt_or_le 0 (Real.cos (angR τ - ψ)) with h | h
    · exact h
    · exfalso; nlinarith
  rw [normSq_polar] at hD
  exact term_le hR hc (by exact_mod_cast hD0) hD (hs R ψ hR h0 h1 hc) hp

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar normSq_polar)
open FourteenCover.C (cdiv)
open scoped Real

lemma lamLn_eq_tail {p m : I} {l : LamI} (hok : l.ok = true)
    (hd : (decide (0 ≤ l.d2lo) && decide (l.d2lo < 8589934592)) = true)
    (hin : ¬(wrapd (m - l.phi) ≤ 0 ∧ wrapd (l.plo - m) ≤ 0)) :
    lamLn p m l = if wrapd (l.plo - m) ≤ 0 ∨ (0 < wrapd (m - l.phi) ∧ wrapd (m - l.phi) ≤ wrapd (l.plo - m))
      then lamTail p l (wrapd (m - l.phi)) true else lamTail p l (wrapd (l.plo - m)) false := by
  unfold lamLn
  rw [if_neg (by rw [hok]; decide), if_neg (by rw [hd]; decide)]
  dsimp only
  rw [if_neg hin]

lemma lamLn_eq_inside {p m : I} {l : LamI} (hok : l.ok = true)
    (hd : (decide (0 ≤ l.d2lo) && decide (l.d2lo < 8589934592)) = true)
    (hin : wrapd (m - l.phi) ≤ 0 ∧ wrapd (l.plo - m) ≤ 0) :
    lamLn p m l = some ⟨p + HS - (l.d2lo >>> 3), 0, 0, true⟩ := by
  unfold lamLn
  rw [if_neg (by rw [hok]; decide), if_neg (by rw [hd]; decide)]
  dsimp only
  rw [if_pos hin]

lemma lamLn_eq_const {p m : I} {l : LamI}
    (h : l.ok = false ∨ (decide (0 ≤ l.d2lo) && decide (l.d2lo < 8589934592)) = false) :
    lamLn p m l = some (constLn p) := by
  unfold lamLn
  rcases h with h | h
  · rw [if_pos (by rw [h]; decide)]
  · by_cases hok : l.ok = true
    · rw [if_neg (by rw [hok]; decide), if_pos (by rw [h]; decide)]
    · rw [if_pos (by simp only [Bool.not_eq_true'] ; simpa using hok)]

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar normSq_polar)
open FourteenCover.C (cdiv)
open scoped Real

lemma ite_not_true {α : Type} {b : Bool} (h : b = true) (x y : α) : (if (!b) = true then x else y) = y := by
  rw [h]; rfl

lemma ite_not_false {α : Type} {b : Bool} (h : b = false) (x y : α) : (if (!b) = true then x else y) = x := by
  rw [h]; rfl

lemma and_dec {p q : Prop} [Decidable p] [Decidable q] (h : (decide p && decide q) = true) : p ∧ q := by
  simpa using h

/-- Final step for `some`. -/
lemma fin_some {X : LnI} {P : Prop} {Q : LnI → Prop} (hX : Q X) :
    (some X = none → P) ∧ (∀ ln, some X = some ln → Q ln) :=
  ⟨fun h => absurd h (by simp), fun ln h => by cases h; exact hX⟩

lemma pi_lo : (4685082 : ℝ) ≤ 2 ^ 30 * π / 720 := by
  have := Real.pi_gt_d20; rw [le_div_iff₀ (by norm_num)]; nlinarith
lemma pi_hi : 2 ^ 30 * π / 720 ≤ (4685083 : ℝ) := by
  have := Real.pi_lt_d20; rw [div_le_iff₀ (by norm_num)]; nlinarith

@[simp] lemma HS_v : HS.toInt = 536870912 := lt _ (by unfold T; norm_num)
lemma NDT_v : NDT = 366592 := rfl

end FourteenCover.KC

namespace FourteenCover.KC

open scoped Real

lemma ediv_mul_le_R (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_cdiv_mul_R (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ ((-((-a) / b) : ℤ) : ℝ) * b := by
  have h := Int.ediv_mul_le (-a) hb.ne'
  have : a ≤ (-((-a) / b)) * b := by linarith [show (-((-a) / b)) * b = -((-a) / b * b) by ring]
  exact_mod_cast this

/-- The lower slope bound. -/
lemma gl_bound {D kl : ℤ} {κ : ℝ} (hD0 : 0 ≤ D) (hkl0 : 0 ≤ kl) (hkl : (kl : ℝ) ≤ 2 ^ 20 * κ) :
    (((D * 4685082 / 2 ^ 24) * kl / 2 ^ 30 : ℤ) : ℝ) ≤ D * κ * π / 11520 := by
  have q1 := ediv_mul_le_R (D * 4685082) (2 ^ 24) (by norm_num)
  have q2 := ediv_mul_le_R ((D * 4685082 / 2 ^ 24) * kl) (2 ^ 30) (by norm_num)
  have hX0 : 0 ≤ D * 4685082 / 2 ^ 24 := Int.ediv_nonneg (by positivity) (by norm_num)
  generalize D * 4685082 / 2 ^ 24 = X1 at q1 q2 hX0
  generalize X1 * kl / 2 ^ 30 = GL at q2
  have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
  have hkl0' : (0 : ℝ) ≤ kl := by exact_mod_cast hkl0
  have hX0' : (0 : ℝ) ≤ X1 := by exact_mod_cast hX0
  push_cast at q1 q2
  have hpi := pi_lo
  -- GL · 2³⁰ ≤ X1 kl ≤ (D 4685082 / 2²⁴) kl ≤ (D (2³⁰π/720)/2²⁴)(2²⁰ κ)
  have h1 : (X1 : ℝ) * kl ≤ (D * 4685082 / 2 ^ 24) * kl := by
    apply mul_le_mul_of_nonneg_right _ hkl0'
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h2 : (D * 4685082 / 2 ^ 24 : ℝ) * kl ≤ (D * (2 ^ 30 * π / 720) / 2 ^ 24) * (2 ^ 20 * κ) := by
    apply mul_le_mul _ hkl (by positivity) (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hpi hD0'
  have e : (D * (2 ^ 30 * π / 720) / 2 ^ 24 : ℝ) * (2 ^ 20 * κ) = (D * κ * π / 11520) * 2 ^ 30 := by ring
  have : (GL : ℝ) * 2 ^ 30 ≤ (D * κ * π / 11520) * 2 ^ 30 := by linarith
  linarith

/-- The upper slope bound. -/
lemma gh_bound {D kh : ℤ} {κ : ℝ} (hD0 : 0 ≤ D) (hκ : 0 ≤ κ) (hkh : 2 ^ 20 * κ ≤ (kh : ℝ)) :
    D * κ * π / 11520 ≤ ((-((-(-((-D) * 4685083 / 2 ^ 24))) * kh / 2 ^ 30) : ℤ) : ℝ) := by
  have q1 := le_cdiv_mul_R (D * 4685083) (2 ^ 24) (by norm_num)
  have e1 : -(D * 4685083) = (-D) * 4685083 := by ring
  rw [e1] at q1
  have hX0 : 0 ≤ -((-D) * 4685083 / 2 ^ 24) := by
    have h := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2 ^ 24) (show (-D) * 4685083 ≤ 0 by linarith)
    have : (0 : ℤ) / 2 ^ 24 = 0 := by norm_num
    linarith
  generalize -((-D) * 4685083 / 2 ^ 24) = X2 at q1 hX0
  have q2 := le_cdiv_mul_R (X2 * kh) (2 ^ 30) (by norm_num)
  have e3 : -(X2 * kh) = (-X2) * kh := by ring
  rw [e3] at q2
  generalize -((-X2) * kh / 2 ^ 30) = GH at q2
  have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
  have hX0' : (0 : ℝ) ≤ X2 := by exact_mod_cast hX0
  push_cast at q1 q2
  have hpi := pi_hi
  have h1 : (D * (2 ^ 30 * π / 720) / 2 ^ 24 : ℝ) * (2 ^ 20 * κ) ≤ (D * 4685083 / 2 ^ 24) * (2 ^ 20 * κ) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hpi hD0'
  have h2 : (D * 4685083 / 2 ^ 24 : ℝ) * (2 ^ 20 * κ) ≤ X2 * kh := by
    apply mul_le_mul _ hkh (by positivity) hX0'
    rw [div_le_iff₀ (by norm_num)]; linarith
  have e : (D * (2 ^ 30 * π / 720) / 2 ^ 24 : ℝ) * (2 ^ 20 * κ) = (D * κ * π / 11520) * 2 ^ 30 := by ring
  have : (D * κ * π / 11520) * 2 ^ 30 ≤ (GH : ℝ) * 2 ^ 30 := by linarith
  linarith

/-- The constant `A` of the tangent line. -/
lemma A_bound {p D sec2 : ℤ} {s : ℝ} (hD0 : 0 ≤ D) (hs : (sec2 : ℝ) ≤ 2 ^ 20 * s) :
    (p : ℝ) + 2 ^ 29 - D / 8 * s ≤ ((p + 536870912 - D * sec2 / 2 ^ 23 : ℤ) : ℝ) := by
  have q := ediv_mul_le_R (D * sec2) (2 ^ 23) (by norm_num)
  generalize D * sec2 / 2 ^ 23 = Q at q
  have hD0' : (0 : ℝ) ≤ D := by exact_mod_cast hD0
  push_cast at q ⊢
  have : (D : ℝ) * sec2 ≤ D * (2 ^ 20 * s) := mul_le_mul_of_nonneg_left hs hD0'
  have : (Q : ℝ) ≤ D / 8 * s := by
    have h8 : (Q : ℝ) * 2 ^ 23 ≤ D * (2 ^ 20 * s) := by linarith
    have e : (D : ℝ) * (2 ^ 20 * s) = (D / 8 * s) * 2 ^ 23 := by ring
    rw [e] at h8
    exact le_of_mul_le_mul_right h8 (by norm_num)
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar normSq_polar)
open FourteenCover.C (cdiv)
open scoped Real

set_option maxHeartbeats 4000000 in
/-- **The tail of `lamLn`** (after the choice of the side). -/
theorem lamTail_spec {p m : Int64} {l : LamI} {d : ℂ} {del : Int64} {sg : Bool}
    (hp0 : 0 ≤ p.toInt) (hp1 : p.toInt < 1073741824)
    (hA : LamArg l d) (hD0 : 0 ≤ l.d2lo.toInt) (hD1 : l.d2lo.toInt < 8589934592)
    (hdel : 0 < del.toInt)
    (hgeo : ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ → τ ≤ m.toInt + 524288 → ∀ R ψ : ℝ, 0 < R →
      ang l.plo.toInt ≤ ψ → ψ ≤ ang l.phi.toInt → 0 < Real.cos (angR τ - ψ) →
      max 0 (angR ((if sg then τ - m.toInt else m.toInt - τ) + del.toInt)) < π / 2 ∧
      1 / Real.cos (max 0 (angR ((if sg then τ - m.toInt else m.toInt - τ) + del.toInt))) ^ 2 ≤
        1 / Real.cos (angR τ - ψ) ^ 2) :
    (lamTail p l del sg = none → ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ → τ ≤ m.toInt + 524288 →
      0 < inner2 (dir (angR τ)) d → 2 ^ 30 * price (angR τ) ≤ p.toInt →
      price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2 ≤ 0) ∧
    (∀ ln, lamTail p l del sg = some ln → LineOK ln ∧ ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ →
      τ ≤ m.toInt + 524288 → 0 < inner2 (dir (angR τ)) d → 1 < tval d (angR τ) →
      2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ ln.R m.toInt τ) := by
  have hpi := Real.pi_pos
  -- the constant line `p`
  have hconst : LineOK (constLn p) ∧ ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ →
      τ ≤ m.toInt + 524288 → 0 < inner2 (dir (angR τ)) d → 1 < tval d (angR τ) →
      2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ (constLn p).R m.toInt τ := by
    refine ⟨constLine_ok (by omega) (by omega) false, ?_⟩
    intro τ _ _ _ ht hpr
    unfold constLn; rw [constLine_R]
    have := term_lt_price ht
    nlinarith
  unfold lamTail
  by_cases g1 : (decide (0 ≤ del) && decide (del < 1073741824)) = true
  swap
  · rw [ite_not_false (by simpa using g1)]; exact fin_some hconst
  rw [ite_not_true g1]
  obtain ⟨g1a, g1b⟩ := and_dec g1
  rw [lt_iff, lt 1073741824 (by unfold T; norm_num)] at g1b
  dsimp only
  -- the index `i`
  have ei : ((del >>> 10).toNat : ℤ) = del.toInt / 1024 := by
    unfold Int64.toNat
    rw [toInt_shr_lit del 10 (by norm_num)]
    have : 0 ≤ del.toInt / 2 ^ 10 := Int.ediv_nonneg (by omega) (by norm_num)
    rw [Int.toNat_of_nonneg this]; norm_num
  generalize (del >>> 10).toNat = i at ei ⊢
  have hi1 : 1024 * (i : ℤ) ≤ del.toInt := by rw [ei]; omega
  have hi2 : del.toInt < 1024 * ((i : ℤ) + 1) := by rw [ei]; omega
  -- `s0`
  have hi0N : min (i - 512) (NDT - 513) < NDT := by rw [NDT_v]; omega
  have hi0a : 1024 * ((min (i - 512) (NDT - 513) : ℕ) : ℤ) ≤ max 0 (del.toInt - 524288) := by
    rcases le_or_lt 512 i with h | h
    · have : (min (i - 512) (NDT - 513) : ℕ) ≤ i - 512 := min_le_left _ _
      have : ((min (i - 512) (NDT - 513) : ℕ) : ℤ) ≤ (i : ℤ) - 512 := by omega
      omega
    · have : min (i - 512) (NDT - 513) = 0 := by omega
      rw [this]; simp
  generalize min (i - 512) (NDT - 513) = i0 at hi0N hi0a ⊢
  by_cases g2 : (decide (0 ≤ sec2A[i0]!) && decide (sec2A[i0]! < 17592186044416)) = true
  swap
  · rw [ite_not_false (by simpa using g2)]; exact fin_some hconst
  rw [ite_not_true g2]
  obtain ⟨g2a, g2b⟩ := and_dec g2
  rw [le_iff, zero_toInt] at g2a
  rw [lt_iff, lt 17592186044416 (by unfold T; norm_num)] at g2b
  have hs0R := sec2A_spec i0 hi0N g2a
  clear g2
  generalize sec2A[i0]! = s0 at g2a g2b hs0R ⊢
  -- `Ac`
  have em0 : (mulShr l.d2lo s0 23).toInt = l.d2lo.toInt * s0.toInt / 2 ^ 23 :=
    mulShr_lit _ _ 23 (by norm_num) (by norm_num) (by omega) (by omega) g2a (by omega)
  have hm0a : 0 ≤ l.d2lo.toInt * s0.toInt / 2 ^ 23 := Int.ediv_nonneg (mul_nonneg hD0 g2a) (by norm_num)
  have hm0b : l.d2lo.toInt * s0.toInt / 2 ^ 23 < 2 ^ 54 + 1 := by
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]
    have : l.d2lo.toInt * s0.toInt ≤ 8589934592 * 17592186044416 :=
      mul_le_mul hD1.le g2b.le g2a (by norm_num)
    omega
  have eAc : (p + HS - mulShr l.d2lo s0 23).toInt = p.toInt + 536870912 - l.d2lo.toInt * s0.toInt / 2 ^ 23 := by
    have e1 : (p + HS).toInt = p.toInt + 536870912 := by
      rw [toInt_add _ _ (by rw [HS_v]; unfold T; linarith) (by rw [HS_v]; unfold T; linarith), HS_v]
    rw [toInt_sub _ _ (by rw [e1, em0]; unfold T; linarith) (by rw [e1, em0]; unfold T; linarith), e1, em0]
  -- the bound by `Ac`
  have hAc : ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ → τ ≤ m.toInt + 524288 →
      0 < inner2 (dir (angR τ)) d → 2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ (p + HS - mulShr l.d2lo s0 23).toInt := by
    intro τ hτ0 hτ1 hin hpr
    have hb := term_bound_s hA hin (s := (s0.toInt : ℝ) / 2 ^ 20) (pS := p.toInt) ?_ hD0 hpr
    · rw [eAc]
      have hfl := ediv_le (l.d2lo.toInt * s0.toInt) (2 ^ 23) (by norm_num)
      push_cast at hfl ⊢
      have : (l.d2lo.toInt : ℝ) / 8 * ((s0.toInt : ℝ) / 2 ^ 20) = (l.d2lo.toInt : ℝ) * s0.toInt / 2 ^ 23 := by
        ring
      linarith
    · intro R ψ hR hψ0 hψ1 hc
      obtain ⟨hX1, hX2⟩ := hgeo τ hτ0 hτ1 R ψ hR hψ0 hψ1 hc
      refine le_trans ?_ hX2
      have h1 : ((s0.toInt : ℝ)) / 2 ^ 20 ≤ 1 / Real.cos (ang (1024 * i0)) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      refine h1.trans (sec2_mono (ang_tab_nonneg i0) ?_ hX1)
      -- `ang (1024 i0) ≤ max 0 (angR (σ + del))`
      have hσ : (-524288 : ℝ) ≤ (if sg then τ - m.toInt else m.toInt - τ) := by
        split_ifs <;> linarith
      rw [ang_eq_angR]
      rcases le_or_lt (del.toInt - 524288) 0 with h | h
      · have : (1024 * (i0 : ℤ)) ≤ 0 := by rw [max_eq_left h] at hi0a; exact hi0a
        have : ((1024 * (i0 : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
        refine le_trans ?_ (le_max_left _ _)
        unfold angR; apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
        exact mul_nonpos_of_nonneg_of_nonpos hpi.le this
      · rw [max_eq_right h.le] at hi0a
        refine le_trans ?_ (le_max_right _ _)
        apply angR_mono
        have : ((1024 * (i0 : ℤ) : ℤ) : ℝ) ≤ ((del.toInt - 524288 : ℤ) : ℝ) := by exact_mod_cast hi0a
        push_cast at this ⊢
        linarith
  -- `Ac ≤ 0`: the term is nonpositive
  by_cases g3 : p + HS - mulShr l.d2lo s0 23 ≤ 0
  · rw [if_pos g3]
    refine ⟨fun _ τ hτ0 hτ1 hin hpr => ?_, fun ln h => absurd h (by simp)⟩
    have h1 := hAc τ hτ0 hτ1 hin hpr
    rw [le_iff, zero_toInt] at g3
    have h2 : (((p + HS - mulShr l.d2lo s0 23).toInt : ℤ) : ℝ) ≤ 0 := by exact_mod_cast g3
    linarith
  rw [if_neg g3]
  rw [le_iff, zero_toInt] at g3
  push_neg at g3
  have hAcfin : LineOK ⟨p + HS - mulShr l.d2lo s0 23, 0, 0, true⟩ ∧ ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ →
      τ ≤ m.toInt + 524288 → 0 < inner2 (dir (angR τ)) d → 1 < tval d (angR τ) →
      2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤
        LnI.R ⟨p + HS - mulShr l.d2lo s0 23, 0, 0, true⟩ m.toInt τ := by
    refine ⟨constLine_ok (by rw [eAc]; linarith) (by rw [eAc]; linarith) true, ?_⟩
    intro τ hτ0 hτ1 hin _ hpr
    rw [constLine_R]
    exact hAc τ hτ0 hτ1 hin hpr
  by_cases g4 : NDT ≤ i
  · rw [if_pos g4]; exact fin_some hAcfin
  rw [if_neg g4]
  push_neg at g4
  by_cases g5 : (decide (0 ≤ sec2A[i]!) && decide (sec2A[i]! < 17592186044416) && decide (0 ≤ kapLoA[i]!)
      && decide (0 ≤ kapHiA[i]!) && decide (kapHiA[i]! < 17592186044416)) = true
  swap
  · rw [ite_not_false (by simpa using g5)]; exact fin_some hAcfin
  rw [ite_not_true g5]
  have g5' : 0 ≤ sec2A[i]! ∧ sec2A[i]! < 17592186044416 ∧ 0 ≤ kapLoA[i]! ∧ 0 ≤ kapHiA[i]! ∧
      kapHiA[i]! < 17592186044416 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g5
    exact ⟨g5.1.1.1.1, g5.1.1.1.2, g5.1.1.2, g5.1.2, g5.2⟩
  clear g5
  obtain ⟨g5a, g5b, g5c, g5d, g5e⟩ := g5'
  rw [le_iff, zero_toInt] at g5a g5c g5d
  rw [lt_iff, lt 17592186044416 (by unfold T; norm_num)] at g5b g5e
  have hsec := sec2A_spec i g4 g5a
  have hklo := kapLoA_spec i g4 g5c
  have hkhi := kapHiA_spec i g4 (by push_cast at g5e; linarith)
  generalize sec2A[i]! = sec2 at g5a g5b hsec ⊢
  generalize kapLoA[i]! = kl at g5c hklo ⊢
  generalize kapHiA[i]! = kh at g5d g5e hkhi ⊢
  -- the angle `δ`
  have hpi := Real.pi_pos
  set δ := angR del.toInt with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; unfold angR; have : (0 : ℝ) < del.toInt := by exact_mod_cast hdel
    positivity
  have hδ1 : δ ≤ ang (1024 * ((i + 1 : ℕ) : ℤ)) := by
    rw [hδ, ang_eq_angR]; apply angR_mono; push_cast
    have : (del.toInt : ℝ) < 1024 * ((i : ℝ) + 1) := by exact_mod_cast hi2
    linarith
  have hδ2 : ang (1024 * (i : ℤ)) ≤ δ := by
    rw [hδ, ang_eq_angR]; apply angR_mono
    have : ((1024 * (i : ℤ) : ℤ) : ℝ) ≤ del.toInt := by exact_mod_cast hi1
    exact this
  have hiN : i + 1 ≤ NDT := g4
  have hδ3 : δ < π / 2 := lt_of_le_of_lt hδ1 (ang_tab_lt (i + 1) hiN)
  have hk0 := kap_nonneg hδ0.le hδ3
  have hkδ1 : kap (ang (1024 * (i : ℤ))) ≤ kap δ := kap_mono (ang_tab_nonneg i) hδ2 hδ3
  have hkδ2 : kap δ ≤ kap (ang (1024 * ((i + 1 : ℕ) : ℤ))) := kap_mono hδ0.le hδ1 (ang_tab_lt (i + 1) hiN)
  have hklR : (kl.toInt : ℝ) ≤ 2 ^ 20 * kap δ := hklo.trans (by linarith)
  have hkhR : 2 ^ 20 * kap δ ≤ (kh.toInt : ℝ) := by linarith
  have hkl44 : kl.toInt < 17592186044416 := by
    have : (kl.toInt : ℝ) < 17592186044416 := by
      have : (kh.toInt : ℝ) < 17592186044416 := by exact_mod_cast g5e
      linarith
    exact_mod_cast this
  -- values
  have eS : (mulShr l.d2lo sec2 23).toInt = l.d2lo.toInt * sec2.toInt / 2 ^ 23 :=
    mulShr_lit _ _ 23 (by norm_num) (by norm_num) (by linarith) (by linarith) g5a (by push_cast at g5b; linarith)
  have hSa : 0 ≤ l.d2lo.toInt * sec2.toInt / 2 ^ 23 := Int.ediv_nonneg (mul_nonneg hD0 g5a) (by norm_num)
  have hSb : l.d2lo.toInt * sec2.toInt / 2 ^ 23 < 2 ^ 54 + 1 := by
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]
    have : l.d2lo.toInt * sec2.toInt ≤ 8589934592 * 17592186044416 :=
      mul_le_mul hD1.le (by push_cast at g5b; linarith) g5a (by norm_num)
    linarith
  have eA : (p + HS - mulShr l.d2lo sec2 23).toInt = p.toInt + 536870912 - l.d2lo.toInt * sec2.toInt / 2 ^ 23 := by
    have e1 : (p + HS).toInt = p.toInt + 536870912 := by
      rw [toInt_add _ _ (by rw [HS_v]; unfold T; linarith) (by rw [HS_v]; unfold T; linarith), HS_v]
    rw [toInt_sub _ _ (by rw [e1, eS]; unfold T; linarith) (by rw [e1, eS]; unfold T; linarith), e1, eS]
  have eBL : BWRLO.toInt = 4685082 := lt _ (by unfold T; norm_num)
  have eBH : BWRHI.toInt = 4685083 := lt _ (by unfold T; norm_num)
  have eX1 : (mulShr l.d2lo BWRLO 24).toInt = l.d2lo.toInt * 4685082 / 2 ^ 24 := by
    rw [mulShr_lit _ _ 24 (by norm_num) (by norm_num) (by linarith) (by linarith) (by rw [eBL]; norm_num)
      (by rw [eBL]; norm_num), eBL]
  have hX1a : 0 ≤ l.d2lo.toInt * 4685082 / 2 ^ 24 := Int.ediv_nonneg (by linarith) (by norm_num)
  have hX1b : l.d2lo.toInt * 4685082 / 2 ^ 24 < 2 ^ 33 := by
    rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
  have eX2 : (mulShrC l.d2lo BWRHI 24).toInt = -((-l.d2lo.toInt) * 4685083 / 2 ^ 24) := by
    rw [mulShrC_lit _ _ 24 (by norm_num) (by norm_num) (by linarith) (by linarith) (by rw [eBH]; norm_num)
      (by rw [eBH]; norm_num), eBH]
  have hX2a : 0 ≤ -((-l.d2lo.toInt) * 4685083 / 2 ^ 24) := by
    have : (-l.d2lo.toInt) * 4685083 / 2 ^ 24 ≤ 0 := by
      have h := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2 ^ 24) (show (-l.d2lo.toInt) * 4685083 ≤ 0 by linarith)
      simpa using h
    linarith
  have hX2b : -((-l.d2lo.toInt) * 4685083 / 2 ^ 24) < 2 ^ 33 := by
    have : -2 ^ 33 + 1 ≤ (-l.d2lo.toInt) * 4685083 / 2 ^ 24 := by
      rw [Int.le_ediv_iff_mul_le (by norm_num)]
      linarith
    linarith
  have egl : (mulShr (mulShr l.d2lo BWRLO 24) kl 30).toInt =
      l.d2lo.toInt * 4685082 / 2 ^ 24 * kl.toInt / 2 ^ 30 := by
    rw [mulShr_lit _ _ 30 (by norm_num) (by norm_num) (by rw [eX1]; linarith) (by rw [eX1]; linarith) g5c
      hkl44, eX1]
  have egh : (mulShrC (mulShrC l.d2lo BWRHI 24) kh 30).toInt =
      -((-(-((-l.d2lo.toInt) * 4685083 / 2 ^ 24))) * kh.toInt / 2 ^ 30) := by
    rw [mulShrC_lit _ _ 30 (by norm_num) (by norm_num) (by rw [eX2]; linarith) (by rw [eX2]; linarith) g5d
      (by push_cast at g5e; linarith), eX2]
  -- the real slope `Kr`
  have hgl := gl_bound (κ := kap δ) hD0 g5c hklR
  have hgh := gh_bound (κ := kap δ) hD0 hk0 hkhR
  rw [← egl] at hgl
  rw [← egh] at hgh
  have hAb := A_bound (p := p.toInt) hD0 (hsec.trans
    (mul_le_mul_of_nonneg_left (sec2_mono (ang_tab_nonneg i) hδ2 hδ3) (by norm_num)))
  rw [← eA] at hAb
  -- the range check
  by_cases g6 : (inB (p + HS - mulShr l.d2lo sec2 23) 2147483648 &&
      inB (mulShr (mulShr l.d2lo BWRLO 24) kl 30) 2147483648 &&
      inB (mulShrC (mulShrC l.d2lo BWRHI 24) kh 30) 2147483648) = true
  swap
  · rw [ite_not_false (by simpa using g6)]; exact fin_some hAcfin
  rw [ite_not_true g6]
  simp only [Bool.and_eq_true] at g6
  obtain ⟨⟨g6a, g6b⟩, g6c⟩ := g6
  have e31 : (2147483648 : Int64).toInt = 2147483648 := lt _ (by unfold T; norm_num)
  have rA := inB_spec g6a (by rw [e31]; norm_num) (by rw [e31]; unfold T; norm_num)
  have rgl := inB_spec g6b (by rw [e31]; norm_num) (by rw [e31]; unfold T; norm_num)
  have rgh := inB_spec g6c (by rw [e31]; norm_num) (by rw [e31]; unfold T; norm_num)
  rw [e31] at rA rgl rgh
  clear eA egl egh eS eX1 eX2 hAcfin hconst
  generalize p + HS - mulShr l.d2lo sec2 23 = A at rA hAb ⊢
  generalize mulShr (mulShr l.d2lo BWRLO 24) kl 30 = gl at rgl hgl ⊢
  generalize mulShrC (mulShrC l.d2lo BWRHI 24) kh 30 = gh at rgh hgh ⊢
  set Dr : ℝ := (l.d2lo.toInt : ℝ) with hDr
  -- the key inequality
  have key : ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ → τ ≤ m.toInt + 524288 →
      0 < inner2 (dir (angR τ)) d → 2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤
        (A.toInt : ℝ) - Dr * kap δ * π / 11520 * (if sg then τ - m.toInt else m.toInt - τ) / 2 ^ 18 := by
    intro τ hτ0 hτ1 hin hpr
    have hb := term_bound_s hA hin
      (s := 1 / Real.cos δ ^ 2 + 2 * kap δ * angR (if sg then τ - m.toInt else m.toInt - τ))
      (pS := p.toInt) ?_ hD0 hpr
    · have e : (l.d2lo.toInt : ℝ) / 8 * (1 / Real.cos δ ^ 2 + 2 * kap δ * angR (if sg then τ - m.toInt else m.toInt - τ)) =
          (l.d2lo.toInt : ℝ) / 8 * (1 / Real.cos δ ^ 2) +
            Dr * kap δ * π / 11520 * (if sg then τ - m.toInt else m.toInt - τ) / 2 ^ 18 := by
        rw [hDr]; unfold angR; ring
      rw [e] at hb
      push_cast at hAb
      linarith
    · intro R ψ hR hψ0 hψ1 hc
      obtain ⟨hX1, hX2⟩ := hgeo τ hτ0 hτ1 R ψ hR hψ0 hψ1 hc
      refine le_trans ?_ hX2
      apply sec2_tangent_at hδ0.le hδ3 (le_max_left _ _) hX1
      rw [hδ, ← angR_add]
      exact le_max_right _ _
  have hglR : (gl.toInt : ℝ) ≤ Dr * kap δ * π / 11520 := hgl
  have hghR : Dr * kap δ * π / 11520 ≤ (gh.toInt : ℝ) := hgh
  have hcvx : gl.toInt ≤ gh.toInt := by
    have : (gl.toInt : ℝ) ≤ gh.toInt := hglR.trans hghR
    exact_mod_cast this
  have engl : (-gl).toInt = -gl.toInt := toInt_neg gl (by unfold T; linarith)
  cases sg
  · -- `m` left of the arc: line `(A, −gl, gh)`
    rw [if_neg (by decide)]
    refine fin_some ⟨⟨rA, by rw [engl]; constructor <;> linarith, rgh, by rw [engl]; linarith⟩, ?_⟩
    intro τ hτ0 hτ1 hin _ hpr
    have hk := key τ hτ0 hτ1 hin hpr
    simp only [Bool.false_eq_true, ite_false] at hk
    unfold LnI.R
    simp only
    split_ifs with hτm
    · rw [engl]; push_cast
      have h1 : 0 ≤ (m.toInt : ℝ) - τ := by linarith
      have : (gl.toInt : ℝ) * ((m.toInt : ℝ) - τ) ≤ Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ) :=
        mul_le_mul_of_nonneg_right hglR h1
      have e1 : -(gl.toInt : ℝ) * ((m.toInt : ℝ) - τ) / 2 ^ 18 = -((gl.toInt : ℝ) * ((m.toInt : ℝ) - τ)) / 2 ^ 18 := by ring
      rw [e1]
      have : -(Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ)) / 2 ^ 18 ≤ -((gl.toInt : ℝ) * ((m.toInt : ℝ) - τ)) / 2 ^ 18 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    · push_neg at hτm
      have h1 : 0 ≤ τ - (m.toInt : ℝ) := by linarith
      have : Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ)) ≤ (gh.toInt : ℝ) * (τ - m.toInt) :=
        mul_le_mul_of_nonneg_right hghR h1
      have e1 : -(Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ) / 2 ^ 18) =
          Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ)) / 2 ^ 18 := by ring
      have : Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ)) / 2 ^ 18 ≤ (gh.toInt : ℝ) * (τ - m.toInt) / 2 ^ 18 :=
        div_le_div_of_nonneg_right this (by norm_num)
      linarith
  · -- `m` right of the arc: line `(A, gh, −gl)`
    rw [if_pos rfl]
    refine fin_some ⟨⟨rA, rgh, by rw [engl]; constructor <;> linarith, by rw [engl]; linarith⟩, ?_⟩
    intro τ hτ0 hτ1 hin _ hpr
    have hk := key τ hτ0 hτ1 hin hpr
    simp only [ite_true] at hk
    unfold LnI.R
    simp only
    split_ifs with hτm
    · have h1 : 0 ≤ (m.toInt : ℝ) - τ := by linarith
      have : Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ) ≤ (gh.toInt : ℝ) * ((m.toInt : ℝ) - τ) :=
        mul_le_mul_of_nonneg_right hghR h1
      have e1 : -(Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ)) / 2 ^ 18) =
          Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ) / 2 ^ 18 := by ring
      have : Dr * kap δ * π / 11520 * ((m.toInt : ℝ) - τ) / 2 ^ 18 ≤ (gh.toInt : ℝ) * ((m.toInt : ℝ) - τ) / 2 ^ 18 :=
        div_le_div_of_nonneg_right this (by norm_num)
      linarith
    · push_neg at hτm
      rw [engl]; push_cast
      have h1 : 0 ≤ τ - (m.toInt : ℝ) := by linarith
      have : (gl.toInt : ℝ) * (τ - (m.toInt : ℝ)) ≤ Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ)) :=
        mul_le_mul_of_nonneg_right hglR h1
      have e1 : -(gl.toInt : ℝ) * (τ - (m.toInt : ℝ)) / 2 ^ 18 = -((gl.toInt : ℝ) * (τ - (m.toInt : ℝ))) / 2 ^ 18 := by ring
      rw [e1]
      have : -(Dr * kap δ * π / 11520 * (τ - (m.toInt : ℝ))) / 2 ^ 18 ≤ -((gl.toInt : ℝ) * (τ - (m.toInt : ℝ))) / 2 ^ 18 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg term_polar
  inner2_polar normSq_polar)
open FourteenCover.C (cdiv)
open scoped Real

lemma one_le_sec2 {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1) : 1 ≤ 1 / c ^ 2 := by
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The line of a lattice term on a segment.** -/
theorem lamLn_spec {p m : Int64} {l : LamI} {d : ℂ} (hp0 : 0 ≤ p.toInt) (hp1 : p.toInt < 1073741824)
    (hm0 : 524288 ≤ m.toInt) (hm1 : m.toInt < 1509949440) (hl : l.ok = true → LamArg l d) :
    (lamLn p m l = none → ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ → τ ≤ m.toInt + 524288 →
      0 < inner2 (dir (angR τ)) d → 2 ^ 30 * price (angR τ) ≤ p.toInt →
      price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2 ≤ 0) ∧
    (∀ ln, lamLn p m l = some ln → LineOK ln ∧ ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ →
      τ ≤ m.toInt + 524288 → 0 < inner2 (dir (angR τ)) d → 1 < tval d (angR τ) →
      2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ ln.R m.toInt τ) := by
  have hconst : LineOK (constLn p) ∧ ∀ τ : ℝ, (m.toInt : ℝ) - 524288 ≤ τ →
      τ ≤ m.toInt + 524288 → 0 < inner2 (dir (angR τ)) d → 1 < tval d (angR τ) →
      2 ^ 30 * price (angR τ) ≤ p.toInt →
      2 ^ 30 * (price (angR τ) + 1 / 2 - tval d (angR τ) ^ 2 / 2) ≤ (constLn p).R m.toInt τ := by
    refine ⟨constLine_ok (by linarith) (by linarith) false, ?_⟩
    intro τ _ _ _ ht hpr
    unfold constLn; rw [constLine_R]
    have := term_lt_price ht
    nlinarith
  by_cases hok : l.ok = true
  swap
  · rw [lamLn_eq_const (Or.inl (by simpa using hok))]; exact fin_some hconst
  by_cases hd : (decide (0 ≤ l.d2lo) && decide (l.d2lo < 8589934592)) = true
  swap
  · rw [lamLn_eq_const (Or.inr (by simpa using hd))]; exact fin_some hconst
  have hA := hl hok
  obtain ⟨hd0, hd1⟩ := and_dec hd
  rw [le_iff, zero_toInt] at hd0
  rw [lt_iff, lt 8589934592 (by unfold T; norm_num)] at hd1
  push_cast at hd1
  have hw0 := hA.ord
  have hw1 := hA.wid
  have hplo := hA.plo
  have hphi := hA.phi
  by_cases hin : wrapd (m - l.phi) ≤ 0 ∧ wrapd (l.plo - m) ≤ 0
  · rw [lamLn_eq_inside hok hd hin]
    have e3 : (l.d2lo >>> 3).toInt = l.d2lo.toInt / 2 ^ 3 := toInt_shr_lit _ 3 (by norm_num)
    have h30 : 0 ≤ l.d2lo.toInt / 2 ^ 3 := Int.ediv_nonneg hd0 (by norm_num)
    have h31 : l.d2lo.toInt / 2 ^ 3 ≤ l.d2lo.toInt := Int.ediv_le_self _ hd0
    have h32 : l.d2lo.toInt / 2 ^ 3 < 2 ^ 30 := by
      rw [Int.ediv_lt_iff_lt_mul (by norm_num)]; linarith
    have e1 : (p + HS).toInt = p.toInt + 536870912 := by
      rw [toInt_add _ _ (by rw [HS_v]; unfold T; linarith) (by rw [HS_v]; unfold T; linarith), HS_v]
    have eA : (p + HS - (l.d2lo >>> 3)).toInt = p.toInt + 536870912 - l.d2lo.toInt / 2 ^ 3 := by
      rw [toInt_sub _ _ (by rw [e1, e3]; unfold T; linarith) (by rw [e1, e3]; unfold T; linarith), e1, e3]
    refine fin_some ⟨constLine_ok (by rw [eA]; linarith) (by rw [eA]; linarith) true, ?_⟩
    intro τ hτ0 hτ1 hin' _ hpr
    rw [constLine_R, eA]
    have hb := term_bound_s hA hin' (s := 1) (pS := p.toInt) ?_ hd0 hpr
    · have q := ediv_mul_le_R l.d2lo.toInt (2 ^ 3) (by norm_num)
      push_cast at q ⊢
      linarith
    · intro R ψ _ _ _ hc
      exact one_le_sec2 hc (Real.cos_le_one _)
  -- the side
  have em1 : (m - l.phi).toInt = m.toInt - l.phi.toInt :=
    toInt_sub _ _ (by unfold T; linarith) (by unfold T; linarith)
  have em2 : (l.plo - m).toInt = l.plo.toInt - m.toInt :=
    toInt_sub _ _ (by unfold T; linarith) (by unfold T; linarith)
  obtain ⟨j1, ej1, rj1⟩ := wrapd_spec (m - l.phi) (by rw [em1]; linarith) (by rw [em1]; linarith)
  obtain ⟨j2, ej2, rj2⟩ := wrapd_spec (l.plo - m) (by rw [em2]; linarith) (by rw [em2]; linarith)
  rw [em1] at ej1 rj1
  rw [em2] at ej2 rj2
  have r1 := rj1 (by linarith) (by linarith)
  have r2 := rj2 (by linarith) (by linarith)
  have hin' : ¬((wrapd (m - l.phi)).toInt ≤ 0 ∧ (wrapd (l.plo - m)).toInt ≤ 0) := by
    rw [le_iff, le_iff, zero_toInt] at hin; exact hin
  have hg := del_geom ej1 ej2 r1 r2 (by linarith) hw1 hin'
  rw [lamLn_eq_tail hok hd hin]
  by_cases hC : wrapd (l.plo - m) ≤ 0 ∨ (0 < wrapd (m - l.phi) ∧ wrapd (m - l.phi) ≤ wrapd (l.plo - m))
  · rw [if_pos hC]
    have hC' : (wrapd (l.plo - m)).toInt ≤ 0 ∨ (0 < (wrapd (m - l.phi)).toInt ∧
        (wrapd (m - l.phi)).toInt ≤ (wrapd (l.plo - m)).toInt) := by
      rw [le_iff, lt_iff, le_iff, zero_toInt] at hC; exact hC
    obtain ⟨hpos, hlt⟩ := hg.1 hC'
    refine lamTail_spec hp0 hp1 hA hd0 (by exact_mod_cast hd1) hpos ?_
    intro τ hτ0 hτ1 R ψ hR hψ0 hψ1 hc
    simp only [ite_true]
    have := geom_inc (pl := l.plo.toInt) (ph := l.phi.toInt) (m := m.toInt) (e := (wrapd (m - l.phi)).toInt)
      (j := j1) (by linarith) hw0 (by linarith) hlt hψ0 hψ1 hτ0 hτ1 hc
    have e : τ - (m.toInt : ℝ) + ((wrapd (m - l.phi)).toInt : ℝ) =
        ((τ - m.toInt + (wrapd (m - l.phi)).toInt : ℝ)) := rfl
    exact this
  · rw [if_neg hC]
    have hC' : ¬((wrapd (l.plo - m)).toInt ≤ 0 ∨ (0 < (wrapd (m - l.phi)).toInt ∧
        (wrapd (m - l.phi)).toInt ≤ (wrapd (l.plo - m)).toInt)) := by
      rw [le_iff, lt_iff, le_iff, zero_toInt] at hC; exact hC
    obtain ⟨hpos, hlt⟩ := hg.2 hC'
    refine lamTail_spec hp0 hp1 hA hd0 (by exact_mod_cast hd1) hpos ?_
    intro τ hτ0 hτ1 R ψ hR hψ0 hψ1 hc
    simp only [Bool.false_eq_true, ite_false]
    exact geom_dec (pl := l.plo.toInt) (ph := l.phi.toInt) (m := m.toInt) (e := (wrapd (l.plo - m)).toInt)
      (j := j2) (by linarith) hw0 (by linarith) hlt hψ0 hψ1 hτ0 hτ1 hc

end FourteenCover.KC
