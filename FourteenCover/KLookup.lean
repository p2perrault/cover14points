import FourteenCover.KSym

/-!
# The lookups of the sweep: `cartMax` and `polarMax`

The stored values are `⌈raw / 2²⁸⌉`; a stored value `s` of a cell bounds `K` by
`π s / (4 G)` (`4 G = 6039797760`).

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open FourteenCover.C64 FourteenCover.I64 FourteenCover.KC FourteenCover.KT FourteenCover.T64

/-! ### Stored values -/

lemma UNK_toNat : UNK.toNat = 4294967295 := rfl

lemma toStored_spec (v : Int64) (h : (toStored v).toNat < 4294967295) :
    (v.toInt : ℝ) ≤ (toStored v).toNat * 2 ^ 28 := by
  unfold toStored at h ⊢
  by_cases h0 : v ≤ 0
  · rw [if_pos h0]
    rw [le_iff, show (0 : Int64).toInt = 0 from rfl] at h0
    have : (v.toInt : ℝ) ≤ 0 := by exact_mod_cast h0
    simp only [UInt32.toNat_zero, Nat.cast_zero, zero_mul]
    exact this
  rw [if_neg h0] at h ⊢
  rw [le_iff, show (0 : Int64).toInt = 0 from rfl, not_le] at h0
  simp only at h ⊢
  have e28 : (28 : Int64).toInt = 28 := rfl
  have hq := ceilShr_spec v 28 (by unfold T; omega) (by rw [e28]; norm_num) (by rw [e28]; norm_num)
  rw [e28] at hq
  have t28 : Int.toNat 28 = 28 := rfl
  have hq' : (ceilShr v 28).toInt = -((-v.toInt) / 2 ^ 28) := by rw [hq, t28]
  by_cases h1 : ceilShr v 28 < 4294967295
  · rw [if_pos h1] at h ⊢
    rw [lt_iff, show (4294967295 : Int64).toInt = 4294967295 from rfl, hq'] at h1
    have hpos : 0 ≤ -((-v.toInt) / 2 ^ 28) := by omega
    have hn : (ceilShr v 28).toNat = (-((-v.toInt) / 2 ^ 28)).toNat := by
      show (ceilShr v 28).toInt.toNat = _
      rw [hq']
    rw [toNat_toUInt32, hn, Nat.mod_eq_of_lt (by omega)]
    have hc := le_cdiv_mul_R v.toInt (2 ^ 28) (by norm_num)
    have e : (((-((-v.toInt) / 2 ^ 28)).toNat : ℕ) : ℝ) = ((-((-v.toInt) / 2 ^ 28) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    rw [e]
    push_cast at hc ⊢
    linarith
  · rw [if_neg h1] at h
    rw [UNK_toNat] at h
    exact absurd h (lt_irrefl _)

/-! ### Cells of the Cartesian table -/

lemma one_shl_13 (s : Int64) (hs : s.toInt = 13) : ((1 : Int64) <<< s).toInt = 8192 := by
  have : s = 13 := i64_ext (by rw [hs]; rfl)
  subst this
  rfl

lemma shr13 (a s : Int64) (hs : s.toInt = 13) : (a >>> s).toInt = a.toInt / 8192 := by
  have t13 : Int.toNat 13 = 13 := rfl
  rw [toInt_shr a s (by omega) (by omega), hs, t13]
  norm_num

/-- A known cell value bounds `K` on the cell. -/
theorem cellV_bound {g : TGeom} (hg : GeomOK g) {i j : ℤ} (hi1 : -24 ≤ i) (hi2 : i < 16408) (hj1 : -24 ≤ j)
    (hj2 : j < 9517) (hne : (cellV g (Int64.ofInt i) (Int64.ofInt j)).toNat < 4294967295) {x : ℂ}
    (hx0 : (i : ℝ) * 8192 ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ (i + 1) * 8192)
    (hy0 : (j : ℝ) * 8192 ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ (j + 1) * 8192) :
    Kfun x ≤ π * (cellV g (Int64.ofInt i) (Int64.ofInt j)).toNat / 6039797760 := by
  have hw := one_shl_13 g.cs hg.cs
  unfold cellV at hne ⊢
  simp only at hne ⊢
  generalize (1 : Int64) <<< g.cs = w at hw hne ⊢
  by_cases hv : tValid g (Int64.ofInt i) (Int64.ofInt j) = true
  · rw [if_pos hv] at hne ⊢
    have ei : (Int64.ofInt i).toInt = i := toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)
    have ej : (Int64.ofInt j).toInt = j := toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)
    have e1 : (1 : Int64).toInt = 1 := rfl
    have ei1 : (Int64.ofInt i + 1).toInt = i + 1 := by
      rw [toInt_add _ _ (by rw [ei, e1]; unfold T; omega) (by rw [ei, e1]; unfold T; omega), ei, e1]
    have ej1 : (Int64.ofInt j + 1).toInt = j + 1 := by
      rw [toInt_add _ _ (by rw [ej, e1]; unfold T; omega) (by rw [ej, e1]; unfold T; omega), ej, e1]
    have x0 : (Int64.ofInt i * w).toInt = i * 8192 := by
      rw [toInt_mul _ _ (by rw [ei, hw]; unfold T; omega) (by rw [ei, hw]; unfold T; omega), ei, hw]
    have x1 : ((Int64.ofInt i + 1) * w).toInt = (i + 1) * 8192 := by
      rw [toInt_mul _ _ (by rw [ei1, hw]; unfold T; omega) (by rw [ei1, hw]; unfold T; omega), ei1, hw]
    have y0 : (Int64.ofInt j * w).toInt = j * 8192 := by
      rw [toInt_mul _ _ (by rw [ej, hw]; unfold T; omega) (by rw [ej, hw]; unfold T; omega), ej, hw]
    have y1 : ((Int64.ofInt j + 1) * w).toInt = (j + 1) * 8192 := by
      rw [toInt_mul _ _ (by rw [ej1, hw]; unfold T; omega) (by rw [ej1, hw]; unfold T; omega), ej1, hw]
    have hK := kcellRaw_spec (x0 := Int64.ofInt i * w) (x1 := (Int64.ofInt i + 1) * w)
      (y0 := Int64.ofInt j * w) (y1 := (Int64.ofInt j + 1) * w) (by rw [x0]; omega) (by rw [x1]; omega)
      (by rw [y0]; omega) (by rw [y1]; omega) (x := x) (by rw [x0]; push_cast; exact hx0)
      (by rw [x1]; push_cast; exact hx1) (by rw [y0]; push_cast; exact hy0) (by rw [y1]; push_cast; exact hy1)
    have hs := toStored_spec _ hne
    have hpi := Real.pi_pos
    calc Kfun x ≤ π * (kcellRaw (Int64.ofInt i * w) ((Int64.ofInt i + 1) * w) (Int64.ofInt j * w)
          ((Int64.ofInt j + 1) * w)).toInt / (754974720 * 2 ^ 31) := hK.2
      _ ≤ π * ((toStored (kcellRaw (Int64.ofInt i * w) ((Int64.ofInt i + 1) * w) (Int64.ofInt j * w)
          ((Int64.ofInt j + 1) * w))).toNat * 2 ^ 28) / (754974720 * 2 ^ 31) := by gcongr
      _ = _ := by ring
  · rw [if_neg hv] at hne
    rw [UNK_toNat] at hne
    exact absurd hne (lt_irrefl _)

/-- The entry of the table at the cell `(i, j)`. -/
theorem tab_bound {g : TGeom} (hg : GeomOK g) {Tb : ByteArray} (hT : TabOK Tb (g.NI * g.NJ) (tabF g))
    {i j : ℤ} (hi1 : -24 ≤ i) (hi2 : i < 16408) (hj1 : -24 ≤ j) (hj2 : j < 9517)
    (hne : (getU32 Tb ((i + 24).toNat * g.NJ + (j + 24).toNat)).toNat < 4294967295) {x : ℂ}
    (hx0 : (i : ℝ) * 8192 ≤ 2 ^ 27 * x.re) (hx1 : 2 ^ 27 * x.re ≤ (i + 1) * 8192)
    (hy0 : (j : ℝ) * 8192 ≤ 2 ^ 27 * x.im) (hy1 : 2 ^ 27 * x.im ≤ (j + 1) * 8192) :
    Kfun x ≤ π * (getU32 Tb ((i + 24).toNat * g.NJ + (j + 24).toNat)).toNat / 6039797760 := by
  have hNJ := hg.NJ
  have hNI := hg.NI
  have hc : (j + 24).toNat < g.NJ := by omega
  rw [hT.2 _ (by rw [hNI, hNJ]; omega)] at hne ⊢
  unfold tabF at hne ⊢
  rw [idx_div _ _ _ hc, idx_mod _ _ _ hc] at hne ⊢
  have e1 : ((i + 24).toNat : ℤ) - 24 = i := by omega
  have e2 : ((j + 24).toNat : ℤ) - 24 = j := by omega
  rw [e1, e2] at hne ⊢
  exact cellV_bound hg hi1 hi2 hj1 hj2 hne hx0 hx1 hy0 hy1

/-! ### `cartMax` -/

lemma floor_cell (u : ℝ) : ∃ i : ℤ, (i : ℝ) * 8192 ≤ u ∧ u < (i + 1) * 8192 := by
  refine ⟨⌊u / 8192⌋, ?_, ?_⟩
  · have := Int.floor_le (u / 8192); rw [le_div_iff₀ (by norm_num)] at this; exact this
  · have := Int.lt_floor_add_one (u / 8192); rw [div_lt_iff₀ (by norm_num)] at this; exact this

lemma cell_idx {u : ℝ} {lo hi i0 i1 i' : ℤ} {W : ℕ} (hlo : i0 * 8192 ≤ lo) (hhi : hi < (i1 + 1) * 8192)
    (hu0 : (lo : ℝ) - W * 8192 ≤ u) (hu1 : u ≤ (hi : ℝ) + W * 8192) (hi'0 : (i' : ℝ) * 8192 ≤ u)
    (hi'1 : u < (i' + 1) * 8192) : i0 - W ≤ i' ∧ i' ≤ i1 + W := by
  have hlo' : ((i0 * 8192 : ℤ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hhi' : (hi : ℝ) < (((i1 + 1) * 8192 : ℤ) : ℝ) := by exact_mod_cast hhi
  push_cast at hlo' hhi'
  have a1 : ((i0 - W : ℤ) : ℝ) < i' + 1 := by push_cast; nlinarith
  have a2 : (i' : ℝ) < ((i1 + W + 1 : ℤ) : ℝ) := by push_cast; nlinarith
  have b1 : i0 - W < i' + 1 := by exact_mod_cast a1
  have b2 : i' < i1 + W + 1 := by exact_mod_cast a2
  omega

/-- The cell `(r', c')` (table indices) is covered by the rectangle of the dilated table. -/
lemma rect_cover {g : TGeom} {Tb DT : ByteArray} {W : ℕ} (hD : DilOK g Tb DT W) (hNI : g.NI = 16432)
    (hNJ : g.NJ = 9541) {a n b mm r' c' : ℕ} (hn : 0 < n) (hm : 0 < mm) (c1 : W ≤ a) (c2 : a + n - 1 + W < 16432)
    (c3 : W ≤ b) (c4 : b + mm - 1 + W < 9541) (ii0 : a ≤ r' + W) (ii1 : r' ≤ a + n - 1 + W)
    (jj0 : b ≤ c' + W) (jj1 : c' ≤ b + mm - 1 + W) :
    (getU32 Tb (r' * g.NJ + c')).toNat ≤ (maxRect DT g.NJ a n b mm 0).toNat := by
  set rr := max a (min r' (a + n - 1)) with hrr
  set cc := max b (min c' (b + mm - 1)) with hcc
  have hD' := hD.2 rr r' cc c' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hR := (maxRect_ge DT g.NJ b mm n a 0).2 (rr - a) (by omega) (cc - b) (by omega)
  rw [show a + (rr - a) = rr by omega, show b + (cc - b) = cc by omega] at hR
  exact le_trans hD' hR

lemma rect_args {i0 i1 j0 j1 i' j' : ℤ} {W : ℕ} (hij : i0 ≤ i1) (hjj : j0 ≤ j1) (c1 : ¬(i0 - W < -24))
    (c2 : ¬(16408 ≤ i1 + W)) (c3 : ¬(j0 - W < -24)) (c4 : ¬(9517 ≤ j1 + W)) (ii0 : i0 - W ≤ i')
    (ii1 : i' ≤ i1 + W) (jj0 : j0 - W ≤ j') (jj1 : j' ≤ j1 + W) :
    (0 < (i1 - i0 + 1).toNat ∧ 0 < (j1 - j0 + 1).toNat ∧ W ≤ (i0 + 24).toNat ∧
      (i0 + 24).toNat + (i1 - i0 + 1).toNat - 1 + W < 16432 ∧ W ≤ (j0 + 24).toNat ∧
      (j0 + 24).toNat + (j1 - j0 + 1).toNat - 1 + W < 9541 ∧ (i0 + 24).toNat ≤ (i' + 24).toNat + W ∧
      (i' + 24).toNat ≤ (i0 + 24).toNat + (i1 - i0 + 1).toNat - 1 + W ∧ (j0 + 24).toNat ≤ (j' + 24).toNat + W ∧
      (j' + 24).toNat ≤ (j0 + 24).toNat + (j1 - j0 + 1).toNat - 1 + W) ∧
    -24 ≤ i' ∧ i' < 16408 ∧ -24 ≤ j' ∧ j' < 9517 := by
  omega

set_option maxHeartbeats 2000000 in
/-- **The Cartesian lookup.** -/
theorem cartMax_spec {g : TGeom} (hg : GeomOK g) {Tb DT : ByteArray} (hT : TabOK Tb (g.NI * g.NJ) (tabF g))
    {W : ℕ} (hD : DilOK g Tb DT W) (hW : W ≤ 1000) {qx qyl qyh e2 : Int64}
    (hqx : -2 ^ 40 < qx.toInt ∧ qx.toInt < 2 ^ 40) (hqyl : -2 ^ 40 < qyl.toInt ∧ qyl.toInt < 2 ^ 40)
    (hqyh : -2 ^ 40 < qyh.toInt ∧ qyh.toInt < 2 ^ 40) (hqq : qyl.toInt ≤ qyh.toInt)
    (he : 0 ≤ e2.toInt ∧ e2.toInt < 2 ^ 40)
    (hm : 0 ≤ (cartMax g DT (Int64.ofNat W) qx qyl qyh e2).toInt) {x : ℂ}
    (hx0 : (qx.toInt : ℝ) - e2.toInt - W * 8192 ≤ 2 ^ 27 * x.re)
    (hx1 : 2 ^ 27 * x.re ≤ (qx.toInt : ℝ) + e2.toInt + W * 8192)
    (hy0 : (qyl.toInt : ℝ) - e2.toInt - W * 8192 ≤ 2 ^ 27 * x.im)
    (hy1 : 2 ^ 27 * x.im ≤ (qyh.toInt : ℝ) + e2.toInt + W * 8192) :
    Kfun x ≤ π * (cartMax g DT (Int64.ofNat W) qx qyl qyh e2).toInt / 6039797760 := by
  have hNJ := hg.NJ
  have hNI := hg.NI
  have eW : (Int64.ofNat W).toInt = W := toInt_ofNat _ (by unfold T; omega)
  -- the index ranges
  have ei0 : ((qx - e2) >>> g.cs).toInt = (qx.toInt - e2.toInt) / 8192 := by
    rw [shr13 _ _ hg.cs, toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)]
  have ei1 : ((qx + e2) >>> g.cs).toInt = (qx.toInt + e2.toInt) / 8192 := by
    rw [shr13 _ _ hg.cs, toInt_add _ _ (by unfold T; omega) (by unfold T; omega)]
  have ej0 : ((qyl - e2) >>> g.cs).toInt = (qyl.toInt - e2.toInt) / 8192 := by
    rw [shr13 _ _ hg.cs, toInt_sub _ _ (by unfold T; omega) (by unfold T; omega)]
  have ej1 : ((qyh + e2) >>> g.cs).toInt = (qyh.toInt + e2.toInt) / 8192 := by
    rw [shr13 _ _ hg.cs, toInt_add _ _ (by unfold T; omega) (by unfold T; omega)]
  unfold cartMax at hm ⊢
  simp only at hm ⊢
  generalize hI0 : (qx - e2) >>> g.cs = I0 at ei0 hm ⊢
  generalize hI1 : (qx + e2) >>> g.cs = I1 at ei1 hm ⊢
  generalize hJ0 : (qyl - e2) >>> g.cs = J0 at ej0 hm ⊢
  generalize hJ1 : (qyh + e2) >>> g.cs = J1 at ej1 hm ⊢
  set i0 := (qx.toInt - e2.toInt) / 8192 with hi0
  set i1 := (qx.toInt + e2.toInt) / 8192 with hi1
  set j0 := (qyl.toInt - e2.toInt) / 8192 with hj0
  set j1 := (qyh.toInt + e2.toInt) / 8192 with hj1
  have bi0 : i0 * 8192 ≤ qx.toInt - e2.toInt := Int.ediv_mul_le _ (by norm_num)
  have bi1 : qx.toInt + e2.toInt < (i1 + 1) * 8192 := by
    have := Int.lt_ediv_add_one_mul_self (qx.toInt + e2.toInt) (show (0 : ℤ) < 8192 by norm_num); linarith
  have bj0 : j0 * 8192 ≤ qyl.toInt - e2.toInt := Int.ediv_mul_le _ (by norm_num)
  have bj1 : qyh.toInt + e2.toInt < (j1 + 1) * 8192 := by
    have := Int.lt_ediv_add_one_mul_self (qyh.toInt + e2.toInt) (show (0 : ℤ) < 8192 by norm_num); linarith
  have hij : i0 ≤ i1 := Int.ediv_le_ediv (by norm_num) (by omega)
  have hjj : j0 ≤ j1 := Int.ediv_le_ediv (by norm_num) (by omega)
  have r0 : -2 ^ 29 < i0 ∧ i0 < 2 ^ 29 := by omega
  have r1 : -2 ^ 29 < i1 ∧ i1 < 2 ^ 29 := by omega
  have r2 : -2 ^ 29 < j0 ∧ j0 < 2 ^ 29 := by omega
  have r3 : -2 ^ 29 < j1 ∧ j1 < 2 ^ 29 := by omega
  -- the guard
  have eD : (-g.D).toInt = -24 := neg_D_toInt g hg
  have eND : (g.N + g.D).toInt = 16408 := by
    rw [toInt_add _ _ (by rw [hg.N, hg.D]; unfold T; norm_num) (by rw [hg.N, hg.D]; unfold T; norm_num), hg.N, hg.D]
    norm_num
  have g1 : (I0 - Int64.ofNat W).toInt = i0 - W := by
    rw [toInt_sub _ _ (by rw [ei0, eW]; unfold T; omega) (by rw [ei0, eW]; unfold T; omega), ei0, eW]
  have g2 : (I1 + Int64.ofNat W).toInt = i1 + W := by
    rw [toInt_add _ _ (by rw [ei1, eW]; unfold T; omega) (by rw [ei1, eW]; unfold T; omega), ei1, eW]
  have g3 : (J0 - Int64.ofNat W).toInt = j0 - W := by
    rw [toInt_sub _ _ (by rw [ej0, eW]; unfold T; omega) (by rw [ej0, eW]; unfold T; omega), ej0, eW]
  have g4 : (J1 + Int64.ofNat W).toInt = j1 + W := by
    rw [toInt_add _ _ (by rw [ej1, eW]; unfold T; omega) (by rw [ej1, eW]; unfold T; omega), ej1, eW]
  by_cases hg0 : (I0 - Int64.ofNat W < -g.D || g.N + g.D ≤ I1 + Int64.ofNat W || J0 - Int64.ofNat W < -g.D ||
      g.JM ≤ J1 + Int64.ofNat W) = true
  · rw [if_pos hg0] at hm
    exact absurd hm (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg hg0] at hm ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg0
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hg0
  rw [lt_iff, g1, eD] at c1
  rw [le_iff, g2, eND] at c2
  rw [lt_iff, g3, eD] at c3
  rw [le_iff, g4, hg.JM] at c4
  -- the maximum
  have eA : (I0 + g.D).toNat = (i0 + 24).toNat := by
    show (I0 + g.D).toInt.toNat = _
    rw [toInt_add _ _ (by rw [ei0, hg.D]; unfold T; omega) (by rw [ei0, hg.D]; unfold T; omega), ei0, hg.D]
  have eB : (I1 - I0 + 1).toNat = (i1 - i0 + 1).toNat := by
    show (I1 - I0 + 1).toInt.toNat = _
    have e1 : (1 : Int64).toInt = 1 := rfl
    have : (I1 - I0).toInt = i1 - i0 := by
      rw [toInt_sub _ _ (by rw [ei0, ei1]; unfold T; omega) (by rw [ei0, ei1]; unfold T; omega), ei0, ei1]
    rw [toInt_add _ _ (by rw [this, e1]; unfold T; omega) (by rw [this, e1]; unfold T; omega), this, e1]
  have eC : (J0 + g.D).toNat = (j0 + 24).toNat := by
    show (J0 + g.D).toInt.toNat = _
    rw [toInt_add _ _ (by rw [ej0, hg.D]; unfold T; omega) (by rw [ej0, hg.D]; unfold T; omega), ej0, hg.D]
  have eE : (J1 - J0 + 1).toNat = (j1 - j0 + 1).toNat := by
    show (J1 - J0 + 1).toInt.toNat = _
    have e1 : (1 : Int64).toInt = 1 := rfl
    have : (J1 - J0).toInt = j1 - j0 := by
      rw [toInt_sub _ _ (by rw [ej0, ej1]; unfold T; omega) (by rw [ej0, ej1]; unfold T; omega), ej0, ej1]
    rw [toInt_add _ _ (by rw [this, e1]; unfold T; omega) (by rw [this, e1]; unfold T; omega), this, e1]
  rw [eA, eB, eC, eE] at hm ⊢
  generalize hM : maxRect DT g.NJ (i0 + 24).toNat (i1 - i0 + 1).toNat (j0 + 24).toNat (j1 - j0 + 1).toNat 0 = m
    at hm ⊢
  by_cases hU : (m == UNK) = true
  · rw [if_pos hU] at hm
    exact absurd hm (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg hU] at hm ⊢
  have hmU : m.toNat < 4294967295 := by
    have h1 : m ≠ UNK := fun h => hU (by rw [h]; exact beq_self_eq_true _)
    have h2 := m.toNat_lt_size
    have h3 : m.toNat ≠ 4294967295 := fun h => h1 (UInt32.toNat.inj (by rw [h, UNK_toNat]))
    have : UInt32.size = 4294967296 := rfl
    omega
  have em : (Int64.ofNat m.toNat).toInt = m.toNat := toInt_ofNat _ (by unfold T; omega)
  rw [em]
  -- the cell of `x`
  obtain ⟨i', hi'0, hi'1⟩ := floor_cell (2 ^ 27 * x.re)
  obtain ⟨j', hj'0, hj'1⟩ := floor_cell (2 ^ 27 * x.im)
  obtain ⟨ii0, ii1⟩ := cell_idx (u := 2 ^ 27 * x.re) bi0 bi1 (by push_cast; linarith) (by push_cast; linarith)
    hi'0 hi'1
  obtain ⟨jj0, jj1⟩ := cell_idx (u := 2 ^ 27 * x.im) bj0 bj1 (by push_cast; linarith) (by push_cast; linarith)
    hj'0 hj'1
  -- the dilation and the rectangle
  obtain ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩, f1, f2, f3, f4⟩ :=
    rect_args hij hjj c1 c2 c3 c4 ii0 ii1 jj0 jj1
  have hle := rect_cover hD hNI hNJ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
  rw [hM] at hle
  have hK := tab_bound hg hT f1 f2 f3 f4 (lt_of_le_of_lt hle hmU) hi'0 hi'1.le hj'0 hj'1.le
  have hpi := Real.pi_pos
  calc Kfun x ≤ π * (getU32 Tb ((i' + 24).toNat * g.NJ + (j' + 24).toNat)).toNat / 6039797760 := hK
    _ ≤ π * (m.toNat : ℝ) / 6039797760 := by gcongr
    _ = _ := by push_cast; ring

/-! ### `polarMax` -/

lemma ang_eq (K : ℤ) : ang K = π * K / 754974720 := rfl

/-- The sector index of an angle `φ ∈ [0, π/6]`. -/
lemma sector_index {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 6) :
    ∃ j : ℕ, j < 512 ∧ ang (j * 245760) ≤ φ ∧ φ ≤ ang ((j + 1) * 245760) ∧
      (∀ L : ℤ, (L : ℝ) ≤ φ * 754974720 / π → L ≤ 125829120 → max 0 (L / 245760 - 1) ≤ (j : ℤ)) ∧
      (∀ U : ℤ, φ * 754974720 / π ≤ U → (j : ℤ) ≤ min 511 (U / 245760 + 1)) := by
  have hpi := Real.pi_pos
  set y := φ * 754974720 / π with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 125829120 := by
    rw [hy, div_le_iff₀ hpi]; nlinarith
  set j0 := ⌊y / 245760⌋ with hj0
  have hj0a : (j0 : ℝ) * 245760 ≤ y := by
    have := Int.floor_le (y / 245760); rw [le_div_iff₀ (by norm_num)] at this; exact this
  have hj0b : y < ((j0 : ℝ) + 1) * 245760 := by
    have := Int.lt_floor_add_one (y / 245760); rw [div_lt_iff₀ (by norm_num)] at this; exact this
  have hj00 : 0 ≤ j0 := Int.floor_nonneg.mpr (by positivity)
  have hj01 : j0 ≤ 512 := by
    have : (j0 : ℝ) ≤ 512 := by nlinarith
    exact_mod_cast this
  obtain ⟨jn, hjn⟩ : ∃ jn : ℕ, jn = min 511 j0.toNat := ⟨_, rfl⟩
  have hjn1 : (jn : ℤ) ≤ j0 := by omega
  have hjn2 : jn ≤ 511 := by omega
  have hjn3 : (jn : ℤ) = j0 ∨ (jn = 511 ∧ 511 < j0) := by omega
  have hjnR : (jn : ℝ) ≤ j0 := by exact_mod_cast hjn1
  have e : φ = y * π / 754974720 := by rw [hy]; field_simp
  refine ⟨jn, by omega, ?_, ?_, ?_, ?_⟩
  · rw [ang_eq, e]
    push_cast
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    nlinarith
  · rw [ang_eq, e]
    push_cast
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    rcases hjn3 with h | ⟨h1, h2⟩
    · have : (jn : ℝ) = j0 := by exact_mod_cast h
      rw [this]; nlinarith
    · rw [h1]; push_cast; nlinarith
  · intro L hL hL2
    have h1 : L / 245760 ≤ j0 := by
      apply Int.le_floor.mpr
      have h2 : ((L / 245760 * 245760 : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Int.ediv_mul_le L (by norm_num)
      push_cast at h2
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h2 : L / 245760 ≤ 512 := by omega
    omega
  · intro U hU
    have h1 : j0 * 245760 ≤ U := by
      have : ((j0 * 245760 : ℤ) : ℝ) ≤ (U : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : j0 ≤ U / 245760 := Int.le_ediv_of_mul_le (by norm_num) h1
    omega

/-- An entry of the polar table bounds `K` on its polar cell. -/
theorem polar_entry_bound {PT : ByteArray} (hP : TabOK PT (983 * 512) polF) {k j : ℕ} (hk : k < 983)
    (hj : j < 512) (hne : (getU32 PT (k * 512 + j)).toNat < 4294967295) {ρ φ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : (k : ℝ) * 8192 ≤ 2 ^ 27 * ρ) (hρ2 : 2 ^ 27 * ρ ≤ ((k : ℝ) + 1) * 8192)
    (hφ1 : ang ((j : ℤ) * 245760) ≤ φ) (hφ2 : φ ≤ ang (((j : ℤ) + 1) * 245760)) :
    Kfun ⟨ρ * Real.cos φ, ρ * Real.sin φ⟩ ≤ π * (getU32 PT (k * 512 + j)).toNat / 6039797760 := by
  rw [hP.2 _ (by omega)] at hne ⊢
  unfold polF at hne ⊢
  rw [idx_div 512 k j hj, idx_mod 512 k j hj] at hne ⊢
  unfold polV at hne ⊢
  have ek : (Int64.ofNat k).toInt = k := toInt_ofNat _ (by unfold T; omega)
  have ej : (Int64.ofNat j).toInt = j := toInt_ofNat _ (by unfold T; omega)
  have e1' : (1 : Int64).toInt = 1 := rfl
  have ePDR : PDR.toInt = 8192 := rfl
  have ePSEC : PSEC.toInt = 245760 := rfl
  have ek1 : (Int64.ofNat k + 1).toInt = k + 1 := by
    rw [toInt_add _ _ (by rw [ek, e1']; unfold T; omega) (by rw [ek, e1']; unfold T; omega), ek, e1']
  have ej1 : (Int64.ofNat j + 1).toInt = j + 1 := by
    rw [toInt_add _ _ (by rw [ej, e1']; unfold T; omega) (by rw [ej, e1']; unfold T; omega), ej, e1']
  have e1 : (Int64.ofNat k * PDR).toInt = k * 8192 := by
    rw [toInt_mul _ _ (by rw [ek, ePDR]; unfold T; omega) (by rw [ek, ePDR]; unfold T; omega), ek, ePDR]
  have e2 : ((Int64.ofNat k + 1) * PDR).toInt = (k + 1) * 8192 := by
    rw [toInt_mul _ _ (by rw [ek1, ePDR]; unfold T; omega) (by rw [ek1, ePDR]; unfold T; omega), ek1, ePDR]
  have e3 : (Int64.ofNat j * PSEC).toInt = j * 245760 := by
    rw [toInt_mul _ _ (by rw [ej, ePSEC]; unfold T; omega) (by rw [ej, ePSEC]; unfold T; omega), ej, ePSEC]
  have e4 : ((Int64.ofNat j + 1) * PSEC).toInt = (j + 1) * 245760 := by
    rw [toInt_mul _ _ (by rw [ej1, ePSEC]; unfold T; omega) (by rw [ej1, ePSEC]; unfold T; omega), ej1, ePSEC]
  have a1 : 0 ≤ (Int64.ofNat k * PDR).toInt := by rw [e1]; omega
  have a2 : ((Int64.ofNat k + 1) * PDR).toInt ≤ 2 ^ 27 := by rw [e2]; omega
  have a3 : 0 ≤ (Int64.ofNat j * PSEC).toInt := by rw [e3]; omega
  have a4 : (Int64.ofNat j * PSEC).toInt ≤ ((Int64.ofNat j + 1) * PSEC).toInt := by rw [e3, e4]; omega
  have a5 : ((Int64.ofNat j + 1) * PSEC).toInt ≤ 125829120 := by rw [e4]; omega
  have b1 : ((Int64.ofNat k * PDR).toInt : ℝ) ≤ 2 ^ 27 * ρ := by rw [e1]; push_cast; exact hρ1
  have b2 : 2 ^ 27 * ρ ≤ (((Int64.ofNat k + 1) * PDR).toInt : ℝ) := by rw [e2]; push_cast; exact hρ2
  have b3 : ang (Int64.ofNat j * PSEC).toInt ≤ φ := by rw [e3]; exact hφ1
  have b4 : φ ≤ ang ((Int64.ofNat j + 1) * PSEC).toInt := by rw [e4]; exact hφ2
  have hK := kpolarRaw_spec a1 a2 a3 a4 a5 hρ0 b1 b2 b3 b4
  have hs := toStored_spec _ hne
  have hpi := Real.pi_pos
  calc Kfun ⟨ρ * Real.cos φ, ρ * Real.sin φ⟩ ≤ π * (kpolarRaw (Int64.ofNat k * PDR) ((Int64.ofNat k + 1) * PDR)
        (Int64.ofNat j * PSEC) ((Int64.ofNat j + 1) * PSEC)).toInt / (754974720 * 2 ^ 31) := hK.2
    _ ≤ π * ((toStored (kpolarRaw (Int64.ofNat k * PDR) ((Int64.ofNat k + 1) * PDR) (Int64.ofNat j * PSEC)
        ((Int64.ofNat j + 1) * PSEC))).toNat * 2 ^ 28) / (754974720 * 2 ^ 31) := by gcongr
    _ = _ := by ring

lemma grid_const : (754974720 : ℝ) / π ≤ 240317185 := by
  have := Real.pi_gt_d6
  rw [div_le_iff₀ Real.pi_pos]; nlinarith

set_option maxHeartbeats 1000000 in
/-- The angle of a point near `q` (sector `[0, π/6]`), folded into the sector, when the angular
radius `bg` is smaller than `G/12`. -/
theorem polar_angle {q x : ℂ} {R ψ : ℝ} {pl ph e s bg : ℤ} (hq : q = ⟨R * Real.cos ψ, R * Real.sin ψ⟩)
    (hR : 0 < R) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ π / 6) (hpl : ang pl ≤ ψ) (hph : ψ ≤ ang ph) (he : 0 ≤ e)
    (hs : 0 < s) (hsR : (s : ℝ) ^ 2 ≤ (2 ^ 27 * R) ^ 2 - (e : ℝ) ^ 2) (hbg : (e : ℝ) * 240317185 / s ≤ bg)
    (hbg2 : bg < 125829120) (hx : 2 ^ 27 * ‖x - q‖ ≤ e) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ π / 6 ∧ Kfun ⟨‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ⟩ = Kfun x ∧
      ((pl - bg : ℤ) : ℝ) ≤ φ * 754974720 / π ∧ φ * 754974720 / π ≤ ((ph + bg : ℤ) : ℝ) := by
  have hpi := Real.pi_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
  set ε : ℝ := e / 2 ^ 27 with hε
  have hε0 : 0 ≤ ε := by positivity
  have heR : (e : ℝ) < 2 ^ 27 * R := by nlinarith
  have hεR : ε < R := by rw [hε, div_lt_iff₀ (by norm_num)]; linarith
  have hxq : ‖x - ⟨R * Real.cos ψ, R * Real.sin ψ⟩‖ ≤ ε := by
    rw [← hq, hε, le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨φx, hxφ, hdev⟩ := ang_dev hR hε0 hεR hxq
  -- `|φx − ψ| ≤ δ := bg π / 754974720 < π/6`
  have hsq : (s : ℝ) / 2 ^ 27 ≤ Real.sqrt (R ^ 2 - ε ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [hε, div_pow, div_pow]
    have : (2 : ℝ) ^ 27 ≠ 0 := by norm_num
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hdev2 : |φx - ψ| * s ≤ e := by
    have h1 : |φx - ψ| * (s / 2 ^ 27) ≤ ε := le_trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)) hdev
    rw [hε] at h1
    have : |φx - ψ| * (s / 2 ^ 27) = |φx - ψ| * s / 2 ^ 27 := by ring
    rw [this, div_le_div_iff_of_pos_right (by norm_num)] at h1
    exact h1
  set δ : ℝ := bg * π / 754974720 with hδ
  have hδd : |φx - ψ| ≤ δ := by
    have h1 : |φx - ψ| ≤ e / s := by rw [le_div_iff₀ hs']; exact hdev2
    have h2 : (e : ℝ) / s ≤ bg / 240317185 := by
      rw [div_le_div_iff₀ hs' (by norm_num)]; rw [div_le_iff₀ hs'] at hbg; linarith
    have h3 : (bg : ℝ) / 240317185 ≤ δ := by
      have hb0 : (0 : ℝ) ≤ bg := le_trans (by positivity) hbg
      rw [hδ, div_le_div_iff₀ (by norm_num) (by norm_num)]
      have := grid_const
      rw [div_le_iff₀ hpi] at this
      nlinarith
    linarith
  have hδ6 : δ < π / 6 := by
    rw [hδ, div_lt_iff₀ (by norm_num)]
    have : (bg : ℝ) < 125829120 := by exact_mod_cast hbg2
    nlinarith
  have hA : ang pl = pl * π / 754974720 := by rw [ang_eq]; ring
  have hB : ang ph = ph * π / 754974720 := by rw [ang_eq]; ring
  -- the bounds of the folded angle, in radians
  have conv : ∀ φ : ℝ, ang pl - δ ≤ φ → φ ≤ ang ph + δ →
      ((pl - bg : ℤ) : ℝ) ≤ φ * 754974720 / π ∧ φ * 754974720 / π ≤ ((ph + bg : ℤ) : ℝ) := by
    intro φ h1 h2
    rw [hA, hδ] at h1
    rw [hB, hδ] at h2
    push_cast
    constructor
    · rw [le_div_iff₀ hpi]
      have e1 : ((pl : ℝ) - bg) * π / 754974720 = pl * π / 754974720 - bg * π / 754974720 := by ring
      have : ((pl : ℝ) - bg) * π / 754974720 ≤ φ := by linarith
      rw [div_le_iff₀ (by norm_num)] at this; linarith
    · rw [div_le_iff₀ hpi]
      have e1 : ((ph : ℝ) + bg) * π / 754974720 = ph * π / 754974720 + bg * π / 754974720 := by ring
      have : φ ≤ ((ph : ℝ) + bg) * π / 754974720 := by linarith
      rw [le_div_iff₀ (by norm_num)] at this; linarith
  have hφa : ψ - δ ≤ φx := by have := abs_le.mp hδd; linarith
  have hφb : φx ≤ ψ + δ := by have := abs_le.mp hδd; linarith
  by_cases c1 : φx < 0
  · refine ⟨-φx, by linarith, by linarith, ?_, conv _ (by linarith) (by linarith)⟩
    rw [← conj_polar, Kfun_conj, ← hxφ]
  by_cases c2 : π / 6 < φx
  · refine ⟨π / 3 - φx, by linarith, by linarith, ?_, conv _ (by linarith) (by linarith)⟩
    have : (⟨‖x‖ * Real.cos (π / 3 - φx), ‖x‖ * Real.sin (π / 3 - φx)⟩ : ℂ) =
        rot (π / 3) (conj ⟨‖x‖ * Real.cos φx, ‖x‖ * Real.sin φx⟩) := by
      rw [conj_polar, rot_polar]; congr 2 <;> ring_nf
    rw [this, Kfun_rot, Kfun_conj, ← hxφ]
  push_neg at c1 c2
  exact ⟨φx, c1, c2, by rw [← hxφ], conv _ (by linarith) (by linarith)⟩

/-- The ring index of a radius. -/
lemma ring_index {ql qh e : ℤ} {u : ℝ} (hu0 : ((ql - e : ℤ) : ℝ) ≤ u) (hu1 : u ≤ ((qh + e : ℤ) : ℝ))
    (hu2 : u < 8052736) (hu3 : 0 ≤ u) :
    ∃ k : ℕ, k < 983 ∧ (k : ℝ) * 8192 ≤ u ∧ u ≤ ((k : ℝ) + 1) * 8192 ∧
      max 0 ((ql - e) / 8192 - 1) ≤ (k : ℤ) ∧ (k : ℤ) ≤ min 982 ((qh + e) / 8192 + 1) := by
  set k0 := ⌊u / 8192⌋ with hk0
  have ha : (k0 : ℝ) * 8192 ≤ u := by
    have := Int.floor_le (u / 8192); rw [le_div_iff₀ (by norm_num)] at this; exact this
  have hb : u < ((k0 : ℝ) + 1) * 8192 := by
    have := Int.lt_floor_add_one (u / 8192); rw [div_lt_iff₀ (by norm_num)] at this; exact this
  have h0 : 0 ≤ k0 := Int.floor_nonneg.mpr (by positivity)
  have h1 : k0 ≤ 982 := by
    have : (k0 : ℝ) < 983 := by nlinarith
    have : k0 < 983 := by exact_mod_cast this
    omega
  have hL : (ql - e) / 8192 ≤ k0 := by
    apply Int.le_floor.mpr
    have h2 : (((ql - e) / 8192 * 8192 : ℤ) : ℝ) ≤ ((ql - e : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (ql - e) (by norm_num)
    push_cast at h2 hu0
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hU : k0 ≤ (qh + e) / 8192 := by
    have h2 : k0 * 8192 ≤ qh + e := by
      have : ((k0 * 8192 : ℤ) : ℝ) ≤ ((qh + e : ℤ) : ℝ) := by push_cast at hu1 ⊢; linarith
      exact_mod_cast this
    exact Int.le_ediv_of_mul_le (by norm_num) h2
  refine ⟨k0.toNat, by omega, ?_, ?_, by omega, by omega⟩
  · have : ((k0.toNat : ℕ) : ℝ) = k0 := by
      have : ((k0.toNat : ℕ) : ℤ) = k0 := by omega
      exact_mod_cast this
    rw [this]; exact ha
  · have : ((k0.toNat : ℕ) : ℝ) = k0 := by
      have : ((k0.toNat : ℕ) : ℤ) = k0 := by omega
      exact_mod_cast this
    rw [this]; exact hb.le

lemma polarJ_cases (qx qyl qyh : Int64) (ql e : ℤ) :
    polarJ qx qyl qyh ql e = (0, 511) ∨
    (e < ql ∧ ∃ pl ph : Int64, argBox qx qx qyl qyh = some (pl, ph) ∧ -754974720 ≤ pl.toInt ∧
      ph.toInt ≤ 754974720 ∧ 0 < (isqrtLo (toI (ql * ql - e * e))).toInt ∧
      polarJ qx qyl qyh ql e =
        (max 0 ((pl.toInt - FourteenCover.C.cdiv (e * 240317185) (isqrtLo (toI (ql * ql - e * e))).toInt) / 245760 - 1),
         min 511 ((ph.toInt + FourteenCover.C.cdiv (e * 240317185) (isqrtLo (toI (ql * ql - e * e))).toInt) / 245760 + 1))) := by
  unfold polarJ
  by_cases h1 : ql ≤ e
  · left; rw [if_pos h1]; rfl
  rw [if_neg h1]
  cases hab : argBox qx qx qyl qyh with
  | none => left; rfl
  | some p =>
    obtain ⟨pl, ph⟩ := p
    simp only
    by_cases h2 : (pl < -754974720 || 754974720 < ph) = true
    · left; rw [if_pos h2]; rfl
    rw [if_neg h2]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
    rw [lt_iff, show (-754974720 : Int64).toInt = -754974720 from rfl] at h2
    rw [lt_iff, show (754974720 : Int64).toInt = 754974720 from rfl] at h2
    by_cases h3 : (isqrtLo (toI (ql * ql - e * e))).toInt ≤ 0
    · left; rw [if_pos h3]; rfl
    rw [if_neg h3]
    right
    exact ⟨by omega, pl, ph, rfl, by omega, by omega, by omega, rfl⟩

/-- The maximum of `polarMax` dominates the polar cell `(k, j)` when it is in the ranges. -/
lemma polar_m_ge {PT RM : ByteArray} (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0))
    {k0 k1 j0 j1 : ℤ} {k j : ℕ} (hk0 : 0 ≤ k0) (hkk0 : k0 ≤ k) (hkk1 : (k : ℤ) ≤ k1) (hk1 : k1 ≤ 982)
    (hj0 : 0 ≤ j0) (hjj0 : j0 ≤ j) (hjj1 : (j : ℤ) ≤ j1) (hj1 : j1 ≤ 511) :
    (getU32 PT (k * 512 + j)).toNat ≤ (if 4 * (j1 - j0 + 1) ≥ (PNS : ℤ) then maxRow RM 0 k0.toNat (k1 - k0 + 1).toNat 0
      else maxRect PT PNS k0.toNat (k1 - k0 + 1).toNat j0.toNat (j1 - j0 + 1).toNat 0).toNat := by
  have hPNS : PNS = 512 := rfl
  split_ifs
  · have h1 := (maxRow_ge RM 0 (k1 - k0 + 1).toNat k0.toNat 0).2 (k - k0.toNat) (by omega)
    rw [zero_add, show k0.toNat + (k - k0.toNat) = k by omega, hR.2 k (by omega)] at h1
    have h2 := (maxRow_ge PT (k * 512) 512 0 0).2 j (by omega)
    rw [zero_add] at h2
    exact le_trans h2 h1
  · have h1 := (maxRect_ge PT PNS j0.toNat (j1 - j0 + 1).toNat (k1 - k0 + 1).toNat k0.toNat 0).2 (k - k0.toNat)
      (by omega) (j - j0.toNat) (by omega)
    rw [show k0.toNat + (k - k0.toNat) = k by omega, show j0.toNat + (j - j0.toNat) = j by omega, hPNS] at h1
    exact h1

lemma polar_q_facts {qx qyl qyh ql qh : ℤ} {q : ℂ} {R ψ : ℝ} (hq : q = ⟨R * Real.cos ψ, R * Real.sin ψ⟩)
    (hR0 : 0 ≤ R) (hqyl : 0 ≤ qyl) (hqre : 2 ^ 27 * q.re = qx) (hqim1 : (qyl : ℝ) ≤ 2 ^ 27 * q.im)
    (hqim2 : 2 ^ 27 * q.im ≤ qyh) (hlo0 : 0 ≤ ql) (hlo : ql * ql ≤ qx ^ 2 + qyl ^ 2) (hhi0 : 0 ≤ qh)
    (hhi : qx ^ 2 + qyh ^ 2 ≤ qh * qh) : (ql : ℝ) ≤ 2 ^ 27 * R ∧ 2 ^ 27 * R ≤ qh := by
  have hnq : ‖q‖ = R := by rw [hq]; exact norm_polar hR0
  have hR2 : (2 ^ 27 * R) ^ 2 = (qx : ℝ) ^ 2 + (2 ^ 27 * q.im) ^ 2 := by
    rw [← hqre, ← hnq, Complex.norm_eq_abs, mul_pow, mul_pow, mul_pow, Complex.sq_abs, Complex.normSq_apply]
    ring
  have hqyl' : (0 : ℝ) ≤ qyl := by exact_mod_cast hqyl
  have hqim0 : (0 : ℝ) ≤ 2 ^ 27 * q.im := le_trans hqyl' hqim1
  have hR27 : 0 ≤ 2 ^ 27 * R := by positivity
  have h1 : ((ql * ql : ℤ) : ℝ) ≤ ((qx ^ 2 + qyl ^ 2 : ℤ) : ℝ) := by exact_mod_cast hlo
  have h3 : ((qx ^ 2 + qyh ^ 2 : ℤ) : ℝ) ≤ ((qh * qh : ℤ) : ℝ) := by exact_mod_cast hhi
  push_cast at h1 h3
  have hql0 : (0 : ℝ) ≤ ql := by exact_mod_cast hlo0
  have hqh0 : (0 : ℝ) ≤ qh := by exact_mod_cast hhi0
  have h2 : (qyl : ℝ) ^ 2 ≤ (2 ^ 27 * q.im) ^ 2 := by nlinarith
  have h4 : (2 ^ 27 * q.im) ^ 2 ≤ (qyh : ℝ) ^ 2 := by nlinarith
  constructor
  · nlinarith
  · nlinarith

lemma polar_x_radius {ql qh e : ℤ} {q x : ℂ} {R : ℝ} (hnq : ‖q‖ = R) (hqlR : (ql : ℝ) ≤ 2 ^ 27 * R)
    (hqhR : 2 ^ 27 * R ≤ qh) (hx : 2 ^ 27 * ‖x - q‖ ≤ e) (hPR : qh + e < 8052736) :
    ((ql - e : ℤ) : ℝ) ≤ 2 ^ 27 * ‖x‖ ∧ 2 ^ 27 * ‖x‖ ≤ ((qh + e : ℤ) : ℝ) ∧ 2 ^ 27 * ‖x‖ < 8052736 := by
  have hxn : |‖x‖ - ‖q‖| ≤ ‖x - q‖ := abs_norm_sub_norm_le x q
  rw [hnq] at hxn
  have h1 := (abs_le.mp hxn).1
  have h2 := (abs_le.mp hxn).2
  have hPR' : ((qh + e : ℤ) : ℝ) < 8052736 := by exact_mod_cast hPR
  push_cast at hPR' ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

lemma s_bound {ql qh e : ℤ} {R : ℝ} (hql0 : 0 ≤ ql) (hqlR : (ql : ℝ) ≤ 2 ^ 27 * R) (hqhR : 2 ^ 27 * R ≤ qh)
    (hqh : qh ≤ 2147483648) (he : 0 ≤ e) (hel : e < ql) :
    ((isqrtLo (toI (ql * ql - e * e))).toInt : ℝ) ^ 2 ≤ (2 ^ 27 * R) ^ 2 - (e : ℝ) ^ 2 := by
  have hqlb : ql ≤ 2147483648 := by
    have : (ql : ℝ) ≤ qh := hqlR.trans hqhR
    have : ql ≤ qh := by exact_mod_cast this
    omega
  have hn : (toI (ql * ql - e * e)).toInt = ql * ql - e * e := by
    unfold toI
    exact toInt_ofInt _ (by unfold T; nlinarith) (by unfold T; nlinarith)
  have h1 := isqrtLo_spec (toI (ql * ql - e * e)) (by rw [hn]; nlinarith)
  rw [hn] at h1
  generalize (isqrtLo (toI (ql * ql - e * e))).toInt = s at h1 ⊢
  have h2 : ((s * s : ℤ) : ℝ) ≤ ((ql * ql - e * e : ℤ) : ℝ) := by exact_mod_cast h1.2
  push_cast at h2
  have hql' : (0 : ℝ) ≤ ql := by exact_mod_cast hql0
  nlinarith

lemma ang_le_bounds {pl ph : ℤ} {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ π / 6) (h1 : ang pl ≤ ψ) (h2 : ψ ≤ ang ph) :
    pl ≤ 125829120 ∧ 0 ≤ ph := by
  have hpi := Real.pi_pos
  rw [ang_eq] at h1 h2
  constructor
  · rw [div_le_iff₀ (by norm_num)] at h1
    have : (pl : ℝ) ≤ 125829120 := by nlinarith
    exact_mod_cast this
  · have : (0 : ℝ) ≤ ph := by
      by_contra hc; push_neg at hc
      have : π * ph / 754974720 < 0 := div_neg_of_neg_of_pos (by nlinarith) (by norm_num)
      linarith
    exact_mod_cast this

/-- The angle of `q` given by `argBox` is the angle in the sector. -/
lemma argBox_angle {qx qyl qyh pl ph : Int64} {q : ℂ} {R ψ : ℝ} (hab : argBox qx qx qyl qyh = some (pl, ph))
    (hpl : -754974720 ≤ pl.toInt) (hph : ph.toInt ≤ 754974720) (hq : q = ⟨R * Real.cos ψ, R * Real.sin ψ⟩)
    (hR : 0 < R) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ π / 6) (hqre : 2 ^ 27 * q.re = qx.toInt)
    (hqim1 : (qyl.toInt : ℝ) ≤ 2 ^ 27 * q.im) (hqim2 : 2 ^ 27 * q.im ≤ qyh.toInt) :
    ang pl.toInt ≤ ψ ∧ ψ ≤ ang ph.toInt := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, -, R', hR', ψ', hψ'1, hψ'2, hpx, hpy⟩ := argBox_spec hab (qx.toInt : ℝ) (2 ^ 27 * q.im)
    le_rfl le_rfl hqim1 hqim2
  have hA : -π ≤ ang pl.toInt := by
    rw [ang_eq, le_div_iff₀ (by norm_num)]
    have : (-754974720 : ℝ) ≤ pl.toInt := by exact_mod_cast hpl
    nlinarith
  have hB : ang ph.toInt ≤ π := by
    rw [ang_eq, div_le_iff₀ (by norm_num)]
    have : (ph.toInt : ℝ) ≤ 754974720 := by exact_mod_cast hph
    nlinarith
  have hψeq : ψ' = ψ := by
    refine polar_unique hR' (show (0 : ℝ) < 2 ^ 27 * R by positivity) hpx hpy ?_ ?_ ?_
    · rw [← hqre, hq]; ring
    · rw [hq]; ring
    · rw [abs_lt]; constructor <;> linarith
  rw [hψeq] at hψ'1 hψ'2
  exact ⟨hψ'1, hψ'2⟩

set_option maxHeartbeats 1000000 in
/-- The sector of the folded image of `x` and its index, within the sector range of `polarMax`. -/
theorem polar_sector {qx qyl qyh : Int64} {ql qh e : ℤ} {q x : ℂ} {R ψ : ℝ}
    (hq : q = ⟨R * Real.cos ψ, R * Real.sin ψ⟩) (hR0 : 0 ≤ R) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ π / 6)
    (hqre : 2 ^ 27 * q.re = qx.toInt) (hqim1 : (qyl.toInt : ℝ) ≤ 2 ^ 27 * q.im)
    (hqim2 : 2 ^ 27 * q.im ≤ qyh.toInt) (hql0 : 0 ≤ ql) (hqlR : (ql : ℝ) ≤ 2 ^ 27 * R)
    (hqhR : 2 ^ 27 * R ≤ qh) (hqh : qh ≤ 2147483648) (he : 0 ≤ e) (hx : 2 ^ 27 * ‖x - q‖ ≤ e) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ π / 6 ∧ Kfun ⟨‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ⟩ = Kfun x ∧
      ∃ j : ℕ, j < 512 ∧ ang ((j : ℤ) * 245760) ≤ φ ∧ φ ≤ ang (((j : ℤ) + 1) * 245760) ∧
        0 ≤ (polarJ qx qyl qyh ql e).1 ∧ (polarJ qx qyl qyh ql e).1 ≤ j ∧
        (j : ℤ) ≤ (polarJ qx qyl qyh ql e).2 ∧ (polarJ qx qyl qyh ql e).2 ≤ 511 := by
  have full : polarJ qx qyl qyh ql e = (0, 511) → ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ π / 6 ∧
      Kfun ⟨‖x‖ * Real.cos φ, ‖x‖ * Real.sin φ⟩ = Kfun x ∧
      ∃ j : ℕ, j < 512 ∧ ang ((j : ℤ) * 245760) ≤ φ ∧ φ ≤ ang (((j : ℤ) + 1) * 245760) ∧
        0 ≤ (polarJ qx qyl qyh ql e).1 ∧ (polarJ qx qyl qyh ql e).1 ≤ j ∧
        (j : ℤ) ≤ (polarJ qx qyl qyh ql e).2 ∧ (polarJ qx qyl qyh ql e).2 ≤ 511 := by
    intro hJ
    obtain ⟨φ, hφ0, hφ1, hK⟩ := d6_fold x
    obtain ⟨j, hj, hj1, hj2, -, -⟩ := sector_index hφ0 hφ1
    refine ⟨φ, hφ0, hφ1, hK, j, hj, ?_, ?_, ?_⟩
    · exact_mod_cast hj1
    · exact_mod_cast hj2
    · rw [hJ]; simp only; omega
  rcases polarJ_cases qx qyl qyh ql e with hJ | ⟨hel, pl, ph, hab, hpl, hph, hs, hJ⟩
  · exact full hJ
  have hR0' : 0 < R := by
    have : (e : ℝ) < ql := by exact_mod_cast hel
    have : (0 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  obtain ⟨hψ'1, hψ'2⟩ := argBox_angle hab hpl hph hq hR0' hψ0 hψ1 hqre hqim1 hqim2
  have hs2 := s_bound hql0 hqlR hqhR hqh he hel
  generalize (isqrtLo (toI (ql * ql - e * e))).toInt = s at hs hs2 hJ
  have hbg := FourteenCover.TT.le_cdiv (e * 240317185) s hs
  push_cast at hbg
  generalize FourteenCover.C.cdiv (e * 240317185) s = bg at hbg hJ
  have he'' : (0 : ℝ) ≤ e := by exact_mod_cast he
  have hs'' : (0 : ℝ) < s := by exact_mod_cast hs
  have hbg0 : (0 : ℝ) ≤ bg := le_trans (by positivity) hbg
  have hbg0' : 0 ≤ bg := by exact_mod_cast hbg0
  obtain ⟨hpl6, hph0⟩ := ang_le_bounds hψ0 hψ1 hψ'1 hψ'2
  by_cases hbig : 125829120 ≤ bg
  · apply full
    rw [hJ]
    congr 1
    · omega
    · omega
  push_neg at hbig
  obtain ⟨φ, hφ0, hφ1, hK, hL, hU⟩ := polar_angle (pl := pl.toInt) (ph := ph.toInt) hq hR0' hψ0 hψ1 hψ'1 hψ'2
    he hs hs2 hbg hbig hx
  obtain ⟨j, hj, hj1, hj2, hjL, hjU⟩ := sector_index hφ0 hφ1
  refine ⟨φ, hφ0, hφ1, hK, j, hj, by exact_mod_cast hj1, by exact_mod_cast hj2, ?_⟩
  rw [hJ]
  simp only
  have a1 := hjL (pl.toInt - bg) hL (by omega)
  have a2 := hjU (ph.toInt + bg) hU
  omega

set_option maxHeartbeats 1000000 in
/-- **The polar lookup.** -/
theorem polarMax_spec {PT RM : ByteArray} (hP : TabOK PT (983 * 512) polF)
    (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0)) {qx qyl qyh eps : Int64}
    (hqx : 0 ≤ qx.toInt ∧ qx.toInt < 2 ^ 30) (hqyl : 0 ≤ qyl.toInt) (hqq : qyl.toInt ≤ qyh.toInt)
    (hqyh : qyh.toInt < 2 ^ 30) (he : 0 ≤ eps.toInt ∧ eps.toInt < 2 ^ 40)
    {q : ℂ} {R ψ : ℝ} (hq : q = ⟨R * Real.cos ψ, R * Real.sin ψ⟩) (hR0 : 0 ≤ R) (hψ0 : 0 ≤ ψ)
    (hψ1 : ψ ≤ π / 6) (hqre : 2 ^ 27 * q.re = qx.toInt) (hqim1 : (qyl.toInt : ℝ) ≤ 2 ^ 27 * q.im)
    (hqim2 : 2 ^ 27 * q.im ≤ qyh.toInt)
    (hPR : (isqrtHi (qx * qx + qyh * qyh)).toInt + eps.toInt < 8052736)
    (hm : 0 ≤ (polarMax PT RM qx qyl qyh eps).toInt) {x : ℂ} (hx : 2 ^ 27 * ‖x - q‖ ≤ eps.toInt) :
    Kfun x ≤ π * (polarMax PT RM qx qyl qyh eps).toInt / 6039797760 := by
  -- the squares
  have sq1 : (qx * qx).toInt = qx.toInt ^ 2 := by
    rw [toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)]; ring
  have sq2 : (qyl * qyl).toInt = qyl.toInt ^ 2 := by
    rw [toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)]; ring
  have sq3 : (qyh * qyh).toInt = qyh.toInt ^ 2 := by
    rw [toInt_mul _ _ (by unfold T; nlinarith) (by unfold T; nlinarith)]; ring
  have e1 : (qx * qx + qyl * qyl).toInt = qx.toInt ^ 2 + qyl.toInt ^ 2 := by
    rw [toInt_add _ _ (by rw [sq1, sq2]; unfold T; nlinarith) (by rw [sq1, sq2]; unfold T; nlinarith), sq1, sq2]
  have e2 : (qx * qx + qyh * qyh).toInt = qx.toInt ^ 2 + qyh.toInt ^ 2 := by
    rw [toInt_add _ _ (by rw [sq1, sq3]; unfold T; nlinarith) (by rw [sq1, sq3]; unfold T; nlinarith), sq1, sq3]
  have hlo := isqrtLo_spec (qx * qx + qyl * qyl) (by rw [e1]; positivity)
  have hhi := isqrtHi_spec (qx * qx + qyh * qyh) (by rw [e2]; positivity) (by rw [e2]; nlinarith)
  rw [e1] at hlo
  rw [e2] at hhi
  clear sq1 sq2 sq3 e1 e2
  unfold polarMax at hm ⊢
  have g1 : ¬((qx < 0 || qyl < 0) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    rw [lt_iff, lt_iff, show (0 : Int64).toInt = 0 from rfl]
    omega
  rw [if_neg g1] at hm ⊢
  simp only at hm ⊢
  generalize hql : (isqrtLo (qx * qx + qyl * qyl)).toInt = ql at hlo hm ⊢
  generalize hqh : (isqrtHi (qx * qx + qyh * qyh)).toInt = qh at hhi hm hPR ⊢
  generalize hE : eps.toInt = e at he hm hx hPR ⊢
  obtain ⟨hqlR, hqhR⟩ := polar_q_facts hq hR0 hqyl hqre hqim1 hqim2 hlo.1 hlo.2 hhi.1 hhi.2.1
  have hnq : ‖q‖ = R := by rw [hq]; exact norm_polar hR0
  obtain ⟨hu0, hu1, hu2⟩ := polar_x_radius hnq hqlR hqhR hx hPR
  obtain ⟨k, hk, hk1, hk2, hk3, hk4⟩ := ring_index hu0 hu1 hu2 (by positivity)
  have hPNR : PNR = 983 := rfl
  -- the guard on the rings
  by_cases hkk : min ((PNR : ℤ) - 1) ((qh + e) / 8192 + 1) < max 0 ((ql - e) / 8192 - 1)
  · rw [if_pos hkk] at hm
    exact absurd hm (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg hkk] at hm ⊢
  rw [hPNR] at hm ⊢
  push_cast at hm ⊢
  obtain ⟨φ, hφ0, hφ1, hK, j, hj, hj1, hj2, hJ0, hJ1, hJ2, hJ3⟩ :=
    polar_sector hq hR0 hψ0 hψ1 hqre hqim1 hqim2 hlo.1 hqlR hqhR hhi.2.2 he.1 hx
  -- the maximum
  have hge := polar_m_ge hR (k0 := max 0 ((ql - e) / 8192 - 1)) (k1 := min 982 ((qh + e) / 8192 + 1))
    (j0 := (polarJ qx qyl qyh ql e).1) (j1 := (polarJ qx qyl qyh ql e).2) (k := k) (j := j)
    (le_max_left _ _) hk3 hk4 (min_le_left _ _) hJ0 hJ1 hJ2 hJ3
  generalize hM : (if 4 * ((polarJ qx qyl qyh ql e).2 - (polarJ qx qyl qyh ql e).1 + 1) ≥ (PNS : ℤ) then
      maxRow RM 0 (max 0 ((ql - e) / 8192 - 1)).toNat
        (min 982 ((qh + e) / 8192 + 1) - max 0 ((ql - e) / 8192 - 1) + 1).toNat 0
    else maxRect PT PNS (max 0 ((ql - e) / 8192 - 1)).toNat
      (min 982 ((qh + e) / 8192 + 1) - max 0 ((ql - e) / 8192 - 1) + 1).toNat
      (polarJ qx qyl qyh ql e).1.toNat ((polarJ qx qyl qyh ql e).2 - (polarJ qx qyl qyh ql e).1 + 1).toNat 0) = m
    at hge hm ⊢
  by_cases hU : (m == UNK) = true
  · rw [if_pos hU] at hm
    exact absurd hm (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
  rw [if_neg hU] at hm ⊢
  have hmU : m.toNat < 4294967295 := by
    have h1 : m ≠ UNK := fun h => hU (by rw [h]; exact beq_self_eq_true _)
    have h2 := m.toNat_lt_size
    have h3 : m.toNat ≠ 4294967295 := fun h => h1 (UInt32.toNat.inj (by rw [h, UNK_toNat]))
    have : UInt32.size = 4294967296 := rfl
    omega
  have em : (Int64.ofNat m.toNat).toInt = m.toNat := toInt_ofNat _ (by unfold T; omega)
  rw [em]
  have hent := polar_entry_bound hP hk hj (lt_of_le_of_lt hge hmU) (norm_nonneg x) hk1 hk2 hj1 hj2
  rw [hK] at hent
  have hpi := Real.pi_pos
  calc Kfun x ≤ π * (getU32 PT (k * 512 + j)).toNat / 6039797760 := hent
    _ ≤ π * (m.toNat : ℝ) / 6039797760 := by gcongr
    _ = _ := by push_cast; ring

end FourteenCover
