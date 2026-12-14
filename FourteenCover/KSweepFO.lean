import FourteenCover.KSweepSpec
import FourteenCover.BB

/-!
# The first-order bound of the `K` part for the large base intervals (`aKsweep`)

`avgRot Kfun s ≤ aKsweep k / 2³⁵` for `s ∈ [Rb k, Rb (k + 1))`, `k < 56000`.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

open FourteenCover.CK FourteenCover.CA FourteenCover.C64 FourteenCover.I64 FourteenCover.KT

lemma sweepK_nonneg (g : TGeom) (DT PT RM : ByteArray) (W : Int64) (r1 r2 : ℤ) :
    0 ≤ sweepK g DT PT RM W r1 r2 := by
  unfold sweepK
  dsimp only
  split_ifs with h
  · norm_num
  · rw [lt_iff, show (0 : Int64).toInt = 0 from rfl, not_lt] at h
    positivity

lemma rMu_nonneg (k : ℕ) : 0 ≤ rMu k := by
  unfold rMu; split_ifs <;> omega

lemma rMu_le_52 {k : ℕ} (hk : k ≤ 56000) : rMu k ≤ 52000000 := by
  unfold rMu; split_ifs <;> omega

lemma pi_le_piHi : π ≤ (piHi : ℝ) / (E15 : ℝ) := by
  have := Real.pi_lt_d20
  have e1 : (piHi : ℝ) = 3141592653589794 := by norm_num [piHi]
  have e2 : (E15 : ℝ) = 1000000000000000 := by norm_num [E15]
  rw [e1, e2]
  linarith

/-- **The sweep bound of the `K` part.** -/
theorem aKsweep_spec {g : TGeom} (hg : GeomOK g) {Tb DT PT RM : ByteArray}
    (hT : TabOK Tb (g.NI * g.NJ) (tabF g)) {W : ℕ} (hD : DilOK g Tb DT W) (hW : W ≤ 1000)
    (hWs : (Int64.ofNat W <<< g.cs).toInt = W * 8192)
    (hP : TabOK PT (983 * 512) polF) (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0))
    {k : ℕ} (hk : k < 56000) {s : ℝ} (hs1 : Rb k ≤ s) (hs2 : s < Rb (k + 1)) :
    avgRot Kfun s ≤ (aKsweep g DT PT RM (Int64.ofNat W) k : ℝ) / 2 ^ 35 := by
  have hpi := Real.pi_pos
  have hm0 := rMu_nonneg k
  have hm1 := rMu_nonneg (k + 1)
  have hm2 := rMu_le_52 (show k + 1 ≤ 56000 by omega)
  have hRk : Rb k = (rMu k : ℝ) / 1000000 := rfl
  have hRk1 : Rb (k + 1) = (rMu (k + 1) : ℝ) / 1000000 := rfl
  -- the radii at scale `2²⁷`
  have h0 : 0 ≤ lo27 (rMu k) := by unfold lo27; exact Int.ediv_nonneg (by positivity) (by norm_num)
  have hr1 : (lo27 (rMu k) : ℝ) ≤ 2 ^ 27 * s := by
    unfold lo27
    have := FourteenCover.TT.ediv_le (rMu k * 134217728) 1000000 (by norm_num)
    push_cast at this
    rw [hRk] at hs1
    have : (rMu k : ℝ) * 134217728 / 1000000 ≤ 2 ^ 27 * s := by
      rw [div_le_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)] at hs1; nlinarith
    linarith
  have hr2 : 2 ^ 27 * s ≤ (hi27 (rMu (k + 1)) : ℝ) := by
    unfold hi27
    have := cdivZ_ge (rMu (k + 1) * 134217728) 1000000 (by norm_num)
    push_cast at this
    rw [hRk1] at hs2
    have : 2 ^ 27 * s ≤ (rMu (k + 1) : ℝ) * 134217728 / 1000000 := by
      rw [le_div_iff₀ (by norm_num)]; rw [lt_div_iff₀ (by norm_num)] at hs2; nlinarith
    linarith
  have h12 : lo27 (rMu k) ≤ hi27 (rMu (k + 1)) := by
    have : (lo27 (rMu k) : ℝ) ≤ hi27 (rMu (k + 1)) := hr1.trans hr2
    exact_mod_cast this
  have h2 : hi27 (rMu (k + 1)) < 2 ^ 33 := by
    unfold hi27 cdivZ
    have : -(52000000 * 134217728) / 1000000 ≤ -(rMu (k + 1) * 134217728) / 1000000 :=
      Int.ediv_le_ediv (by norm_num) (by nlinarith)
    have e : (-(52000000 * 134217728) : ℤ) / 1000000 = -6979321856 := by norm_num
    rw [e] at this
    omega
  have hsw := sweepK_spec hg hT hD hW hWs hP hR h0 h12 h2 hr1 hr2
  have hnn := sweepK_nonneg g DT PT RM (Int64.ofNat W) (lo27 (rMu k)) (hi27 (rMu (k + 1)))
  -- the conversion to the scale `2³⁵`
  unfold aKsweep
  generalize sweepK g DT PT RM (Int64.ofNat W) (lo27 (rMu k)) (hi27 (rMu (k + 1))) = sw at hsw hnn ⊢
  have hc := cdivZ_ge (3 * piHi * sw * P35) (G * G * E15) (by norm_num [G, E15])
  have eG : (G : ℝ) = 1509949440 := by norm_num [G]
  have eP : (P35 : ℝ) = 2 ^ 35 := by norm_num [P35]
  have eE : (E15 : ℝ) = 1000000000000000 := by norm_num [E15]
  have hpp := pi_le_piHi
  push_cast at hc
  rw [eG, eP, eE] at hc
  rw [eE] at hpp
  have hsw0 : (0 : ℝ) ≤ sw := by exact_mod_cast hnn
  have h3 : 3 * π * (sw : ℝ) / 1509949440 ^ 2 ≤ 3 * (piHi : ℝ) * sw * 2 ^ 35 /
      (1509949440 * 1509949440 * 1000000000000000) / 2 ^ 35 := by
    have : π * (sw : ℝ) ≤ (piHi : ℝ) / 1000000000000000 * sw := mul_le_mul_of_nonneg_right hpp hsw0
    have e : 3 * (piHi : ℝ) * sw * 2 ^ 35 / (1509949440 * 1509949440 * 1000000000000000) / 2 ^ 35 =
        3 * ((piHi : ℝ) / 1000000000000000 * sw) / 1509949440 ^ 2 := by ring
    rw [e]
    have : 3 * π * (sw : ℝ) / 1509949440 ^ 2 = 3 * (π * sw) / 1509949440 ^ 2 := by ring
    rw [this]
    gcongr
  calc avgRot Kfun s ≤ 3 * π * (sw : ℝ) / 1509949440 ^ 2 := hsw
    _ ≤ 3 * (piHi : ℝ) * sw * 2 ^ 35 / (1509949440 * 1509949440 * 1000000000000000) / 2 ^ 35 := h3
    _ ≤ _ := by gcongr

end FourteenCover
