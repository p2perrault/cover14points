import FourteenCover.KCellMath
import FourteenCover.KCellInt

/-!
# Specifications of the tables of the cell bound (`sec²`, `κ`, prices, teMax)

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap priceTab prB price foldAngle binIdx binW priceTab_getD_le)
open FourteenCover.C (cdiv)
open scoped Real

/-! ### Conversions -/

lemma bmod_le_self {v : ℤ} (hv : 0 ≤ v) : v.bmod (2 ^ 64) ≤ v := by
  rw [Int.bmod_def]
  have h1 : v % 2 ^ 64 ≤ v := by
    have e := Int.emod_def v (2 ^ 64)
    have := Int.ediv_nonneg hv (by norm_num : (0 : ℤ) ≤ 2 ^ 64)
    nlinarith
  split_ifs <;> push_cast at * <;> linarith

/-- `toI` of a nonnegative value is at most the value. -/
lemma toI_le {v : ℤ} (hv : 0 ≤ v) : (toI v).toInt ≤ v := by
  show (BitVec.ofInt 64 v).toInt ≤ v
  rw [BitVec.toInt_ofInt]
  exact bmod_le_self hv

lemma toIsat_spec {v : ℤ} (hv : 0 ≤ v) (h : (toIsat v).toInt < 2 ^ 44) : (toIsat v).toInt = v := by
  unfold toIsat at *
  split_ifs at h ⊢ with c
  · exact toInt_ofInt v (by unfold T; omega) (by unfold T; omega)
  · exfalso
    rw [lt _ (by unfold T; norm_num)] at h
    norm_num at h

/-! ### Angles of the table points -/

lemma toInt_mul1024 (i : ℕ) (hi : i ≤ NDT) : (Int64.ofNat i * 1024).toInt = 1024 * i := by
  unfold NDT at hi
  have e1 : (Int64.ofNat i).toInt = i := toInt_ofNat i (by unfold T; omega)
  rw [toInt_mul _ _ (by rw [e1, lt 1024 (by unfold T; norm_num)]; unfold T; omega)
    (by rw [e1, lt 1024 (by unfold T; norm_num)]; unfold T; omega), e1, lt 1024 (by unfold T; norm_num)]
  push_cast; ring

lemma ang_tab_lt (i : ℕ) (hi : i ≤ NDT) : ang (1024 * i) < π / 2 := by
  unfold NDT at hi
  unfold ang
  have : ((1024 * i : ℤ) : ℝ) ≤ 375390208 := by
    have : (1024 * (i : ℤ)) ≤ 375390208 := by omega
    exact_mod_cast this
  rw [div_lt_iff₀ (by norm_num)]
  have := Real.pi_pos
  nlinarith

lemma ang_tab_nonneg (i : ℕ) : 0 ≤ ang (1024 * i) := by
  unfold ang; have := Real.pi_pos; push_cast; positivity

lemma cos_tab_pos (i : ℕ) (hi : i ≤ NDT) : 0 < Real.cos (ang (1024 * i)) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ang_tab_nonneg i, Real.pi_pos], ang_tab_lt i hi⟩

lemma sin_tab_nonneg (i : ℕ) (hi : i ≤ NDT) : 0 ≤ Real.sin (ang (1024 * i)) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (ang_tab_nonneg i) (by linarith [ang_tab_lt i hi, Real.pi_pos])

lemma cosF_tab (i : ℕ) (hi : i ≤ NDT) :
    Has64 (cosF (Int64.ofNat i * 1024)) (2 ^ 30) (Real.cos (ang (1024 * i))) := by
  have h := cosF_has (Int64.ofNat i * 1024) (by rw [toInt_mul1024 i hi]; unfold NDT at hi; omega)
    (by rw [toInt_mul1024 i hi]; unfold NDT at hi; omega)
  rw [toInt_mul1024 i hi] at h
  exact h

lemma sinF_tab (i : ℕ) (hi : i ≤ NDT) :
    Has64 (sinF (Int64.ofNat i * 1024)) (2 ^ 30) (Real.sin (ang (1024 * i))) := by
  have h := sinF_has (Int64.ofNat i * 1024) (by rw [toInt_mul1024 i hi]; unfold NDT at hi; omega)
    (by rw [toInt_mul1024 i hi]; unfold NDT at hi; omega)
  rw [toInt_mul1024 i hi] at h
  exact h

/-! ### `sec²` -/

lemma sec2T_spec (i : ℕ) (hi : i ≤ NDT) :
    0 ≤ sec2T i ∧ (sec2T i : ℝ) ≤ 2 ^ 20 * (1 / Real.cos (ang (1024 * i)) ^ 2) := by
  have hc := cos_tab_pos i hi
  have hf := cosF_tab i hi
  unfold sec2T
  simp only
  split_ifs with h0
  · refine ⟨le_refl _, ?_⟩; push_cast; positivity
  · push_neg at h0
    set c := (cosF (Int64.ofNat i * 1024)).hi.toInt with hcdef
    have hcR : (2 : ℝ) ^ 30 * Real.cos (ang (1024 * i)) ≤ c := hf.2
    have hc0 : (0 : ℝ) < c := by exact_mod_cast h0
    set y := (1125899906842624 : ℤ) / c with hy
    have hy0 : 0 ≤ y := Int.ediv_nonneg (by norm_num) h0.le
    have hyR : (y : ℝ) ≤ 2 ^ 20 / Real.cos (ang (1024 * i)) := by
      refine (ediv_le _ _ h0).trans ?_
      rw [div_le_div_iff₀ hc0 hc]
      push_cast
      nlinarith
    refine ⟨Int.ediv_nonneg (mul_nonneg hy0 hy0) (by norm_num), ?_⟩
    refine (ediv_le _ _ (by norm_num)).trans ?_
    push_cast
    have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
    have : (y : ℝ) * y ≤ (2 ^ 20 / Real.cos (ang (1024 * i))) * (2 ^ 20 / Real.cos (ang (1024 * i))) :=
      mul_le_mul hyR hyR hy0' (by positivity)
    calc (y : ℝ) * y / 1048576 ≤ (2 ^ 20 / Real.cos (ang (1024 * i))) * (2 ^ 20 / Real.cos (ang (1024 * i)))
          / 1048576 := by gcongr
      _ = 2 ^ 20 * (1 / Real.cos (ang (1024 * i)) ^ 2) := by field_simp; ring

lemma sec2A_get (i : ℕ) (hi : i < NDT) : sec2A[i]! = toI (sec2T i) := by
  have e : sec2A = Array.ofFn (n := NDT) fun i => toI (sec2T i.1) := by unfold sec2A; rfl
  rw [e, getElem!_def, Array.getElem?_ofFn]
  simp only [hi, dite_true]

/-- A nonnegative entry of the `sec²` table is a lower bound. -/
lemma sec2A_spec (i : ℕ) (hi : i < NDT) (h0 : 0 ≤ (sec2A[i]!).toInt) :
    ((sec2A[i]!).toInt : ℝ) ≤ 2 ^ 20 * (1 / Real.cos (ang (1024 * i)) ^ 2) := by
  rw [sec2A_get i hi] at h0 ⊢
  obtain ⟨h1, h2⟩ := sec2T_spec i hi.le
  exact (Int.cast_le.mpr (toI_le h1)).trans h2

/-! ### `κ = sin / cos³` -/

lemma kapLoT_spec (i : ℕ) (hi : i ≤ NDT) :
    0 ≤ kapLoT i ∧ (kapLoT i : ℝ) ≤ 2 ^ 20 * kap (ang (1024 * i)) := by
  have hc := cos_tab_pos i hi
  have hs := sin_tab_nonneg i hi
  have hf := cosF_tab i hi
  have hg := sinF_tab i hi
  unfold kapLoT
  simp only
  split_ifs with h0
  · refine ⟨le_refl _, ?_⟩
    push_cast
    unfold kap
    positivity
  · push_neg at h0
    set c := (cosF (Int64.ofNat i * 1024)).hi.toInt with hcdef
    have hcR : (2 : ℝ) ^ 30 * Real.cos (ang (1024 * i)) ≤ c := hf.2
    have hc0 : (0 : ℝ) < c := by exact_mod_cast h0
    set y := (1125899906842624 : ℤ) / c with hy
    have hy0 : 0 ≤ y := Int.ediv_nonneg (by norm_num) h0.le
    have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
    have hyR : (y : ℝ) ≤ 2 ^ 20 / Real.cos (ang (1024 * i)) := by
      refine (ediv_le _ _ h0).trans ?_
      rw [div_le_div_iff₀ hc0 hc]
      push_cast
      nlinarith
    set s := max (sinF (Int64.ofNat i * 1024)).lo.toInt 0 with hsdef
    have hs0 : 0 ≤ s := le_max_right _ _
    have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
    have hsR : (s : ℝ) ≤ 2 ^ 30 * Real.sin (ang (1024 * i)) := by
      rw [hsdef]; push_cast
      apply max_le hg.1
      positivity
    set Y := 2 ^ 20 / Real.cos (ang (1024 * i)) with hY
    have hY0 : 0 ≤ Y := by positivity
    -- three floor steps
    have q1 : 0 ≤ s * y / 1073741824 := Int.ediv_nonneg (mul_nonneg hs0 hy0) (by norm_num)
    have r1 : ((s * y / 1073741824 : ℤ) : ℝ) ≤ 2 ^ 30 * Real.sin (ang (1024 * i)) * Y / 2 ^ 30 := by
      refine (ediv_le _ _ (by norm_num)).trans ?_
      push_cast
      have : (s : ℝ) * y ≤ 2 ^ 30 * Real.sin (ang (1024 * i)) * Y := mul_le_mul hsR hyR hy0' (by positivity)
      linarith
    have q2 : 0 ≤ s * y / 1073741824 * y / 1048576 := Int.ediv_nonneg (mul_nonneg q1 hy0) (by norm_num)
    have r2 : ((s * y / 1073741824 * y / 1048576 : ℤ) : ℝ) ≤
        2 ^ 30 * Real.sin (ang (1024 * i)) * Y / 2 ^ 30 * Y / 2 ^ 20 := by
      refine (ediv_le _ _ (by norm_num)).trans ?_
      push_cast
      have h1 : (0 : ℝ) ≤ ((s * y / 1073741824 : ℤ) : ℝ) := by exact_mod_cast q1
      have : ((s * y / 1073741824 : ℤ) : ℝ) * y ≤ 2 ^ 30 * Real.sin (ang (1024 * i)) * Y / 2 ^ 30 * Y :=
        mul_le_mul r1 hyR hy0' (by positivity)
      push_cast at this
      linarith
    refine ⟨Int.ediv_nonneg (mul_nonneg q2 hy0) (by norm_num), ?_⟩
    refine (ediv_le _ _ (by norm_num)).trans ?_
    push_cast
    have h2 : (0 : ℝ) ≤ ((s * y / 1073741824 * y / 1048576 : ℤ) : ℝ) := by exact_mod_cast q2
    have : ((s * y / 1073741824 * y / 1048576 : ℤ) : ℝ) * y ≤
        2 ^ 30 * Real.sin (ang (1024 * i)) * Y / 2 ^ 30 * Y / 2 ^ 20 * Y :=
      mul_le_mul r2 hyR hy0' (by positivity)
    push_cast at this
    calc _ ≤ 2 ^ 30 * Real.sin (ang (1024 * i)) * Y / 2 ^ 30 * Y / 2 ^ 20 * Y / 1048576 := by linarith
      _ = 2 ^ 20 * kap (ang (1024 * i)) := by rw [hY]; unfold kap; field_simp; ring

lemma kapHiT_spec (i : ℕ) (hi : i + 1 ≤ NDT) (hlt : kapHiT i < 4611686018427387904) :
    0 ≤ kapHiT i ∧ 2 ^ 20 * kap (ang (1024 * ((i + 1 : ℕ) : ℤ))) ≤ (kapHiT i : ℝ) := by
  have hc := cos_tab_pos (i + 1) hi
  have hs := sin_tab_nonneg (i + 1) hi
  have hf := cosF_tab (i + 1) hi
  have hg := sinF_tab (i + 1) hi
  generalize ang (1024 * ((i + 1 : ℕ) : ℤ)) = φ at hc hs hf hg ⊢
  unfold kapHiT at hlt ⊢
  simp only at hlt ⊢
  split_ifs at hlt ⊢ with h0
  · exact absurd hlt (lt_irrefl _)
  · push_neg at h0
    set c := (cosF (Int64.ofNat (i + 1) * 1024)).lo.toInt with hcdef
    have hcR : (c : ℝ) ≤ 2 ^ 30 * Real.cos φ := hf.1
    have hc0 : (0 : ℝ) < c := by exact_mod_cast h0
    set y := cdiv 1125899906842624 c with hy
    have hyR : 2 ^ 20 / Real.cos φ ≤ (y : ℝ) := by
      refine le_trans ?_ (le_cdiv _ _ h0)
      rw [div_le_div_iff₀ hc hc0]
      have h := mul_le_mul_of_nonneg_left hcR (by norm_num : (0 : ℝ) ≤ 2 ^ 20)
      have e : ((1125899906842624 : ℤ) : ℝ) = 2 ^ 20 * 2 ^ 30 := by norm_num
      rw [e]
      linarith
    set Y := 2 ^ 20 / Real.cos φ with hY
    have hY0 : 0 ≤ Y := by positivity
    have hy0' : (0 : ℝ) ≤ y := hY0.trans hyR
    set s := max (sinF (Int64.ofNat (i + 1) * 1024)).hi.toInt 0 with hsdef
    have hsR : 2 ^ 30 * Real.sin φ ≤ (s : ℝ) := by
      rw [hsdef]; push_cast
      exact le_trans hg.2 (le_max_left _ _)
    have hs0' : (0 : ℝ) ≤ s := le_trans (by positivity) hsR
    have r1 : 2 ^ 30 * Real.sin φ * Y / 2 ^ 30 ≤ ((cdiv (s * y) 1073741824 : ℤ) : ℝ) := by
      refine le_trans ?_ (le_cdiv _ _ (by norm_num))
      push_cast
      have : 2 ^ 30 * Real.sin φ * Y ≤ (s : ℝ) * y := mul_le_mul hsR hyR hY0 hs0'
      linarith
    have r1' : (0 : ℝ) ≤ ((cdiv (s * y) 1073741824 : ℤ) : ℝ) := le_trans (by positivity) r1
    have r2 : 2 ^ 30 * Real.sin φ * Y / 2 ^ 30 * Y / 2 ^ 20 ≤
        ((cdiv (cdiv (s * y) 1073741824 * y) 1048576 : ℤ) : ℝ) := by
      refine le_trans ?_ (le_cdiv _ _ (by norm_num))
      push_cast
      have : 2 ^ 30 * Real.sin φ * Y / 2 ^ 30 * Y ≤ ((cdiv (s * y) 1073741824 : ℤ) : ℝ) * y :=
        mul_le_mul r1 hyR hY0 r1'
      linarith
    have r2' : (0 : ℝ) ≤ ((cdiv (cdiv (s * y) 1073741824 * y) 1048576 : ℤ) : ℝ) :=
      le_trans (by positivity) r2
    have r3 : 2 ^ 30 * Real.sin φ * Y / 2 ^ 30 * Y / 2 ^ 20 * Y / 2 ^ 20 ≤
        ((cdiv (cdiv (cdiv (s * y) 1073741824 * y) 1048576 * y) 1048576 : ℤ) : ℝ) := by
      refine le_trans ?_ (le_cdiv _ _ (by norm_num))
      push_cast
      have : 2 ^ 30 * Real.sin φ * Y / 2 ^ 30 * Y / 2 ^ 20 * Y ≤
          ((cdiv (cdiv (s * y) 1073741824 * y) 1048576 : ℤ) : ℝ) * y := mul_le_mul r2 hyR hY0 r2'
      linarith
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ ((cdiv (cdiv (cdiv (s * y) 1073741824 * y) 1048576 * y) 1048576 : ℤ) : ℝ) :=
        le_trans (by positivity) r3
      exact_mod_cast this
    · refine le_trans (le_of_eq ?_) r3
      rw [hY]; unfold kap; field_simp; ring

lemma kapLoA_get (i : ℕ) (hi : i < NDT) : kapLoA[i]! = toI (kapLoT i) := by
  have e : kapLoA = Array.ofFn (n := NDT) fun i => toI (kapLoT i.1) := by unfold kapLoA; rfl
  rw [e, getElem!_def, Array.getElem?_ofFn]
  simp only [hi, dite_true]

lemma kapHiA_get (i : ℕ) (hi : i < NDT) : kapHiA[i]! = toIsat (kapHiT i) := by
  have e : kapHiA = Array.ofFn (n := NDT) fun i => toIsat (kapHiT i.1) := by unfold kapHiA; rfl
  rw [e, getElem!_def, Array.getElem?_ofFn]
  simp only [hi, dite_true]

lemma kapLoA_spec (i : ℕ) (hi : i < NDT) (h0 : 0 ≤ (kapLoA[i]!).toInt) :
    ((kapLoA[i]!).toInt : ℝ) ≤ 2 ^ 20 * kap (ang (1024 * i)) := by
  rw [kapLoA_get i hi] at h0 ⊢
  obtain ⟨h1, h2⟩ := kapLoT_spec i hi.le
  exact (Int.cast_le.mpr (toI_le h1)).trans h2

lemma kapHiA_spec (i : ℕ) (hi : i < NDT) (h1 : (kapHiA[i]!).toInt < 2 ^ 44) :
    2 ^ 20 * kap (ang (1024 * ((i + 1 : ℕ) : ℤ))) ≤ ((kapHiA[i]!).toInt : ℝ) := by
  rw [kapHiA_get i hi] at h1 ⊢
  have hlt : kapHiT i < 4611686018427387904 := by
    unfold toIsat at h1
    split_ifs at h1 with c
    · exact c
    · rw [lt _ (by unfold T; norm_num)] at h1; norm_num at h1
  obtain ⟨h2, h3⟩ := kapHiT_spec i (by omega) hlt
  rw [toIsat_spec h2 h1]
  exact h3


/-! ### Prices -/

lemma priceTab_length : priceTab.length = 120 := by decide

lemma prc_eq (b : ℕ) (hb : b < 120) : prc b = cdiv (priceTab.getD b 0 : ℤ) 1024 := by
  unfold prc prH
  rw [getElem!_def]
  have hl : b < (priceTab.map fun (p : Nat) => cdiv (Int.ofNat p) 1024).length := by
    rw [List.length_map, priceTab_length]; exact hb
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hl, List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [priceTab_length]; exact hb)]
  simp

lemma prc_bounds (b : ℕ) (hb : b < 120) : 0 ≤ prc b ∧ prc b ≤ 71000000 ∧
    (2 : ℝ) ^ 30 * prB b ≤ prc b := by
  rw [prc_eq b hb]
  have h1 := priceTab_getD_le b
  have hp : (0 : ℤ) ≤ priceTab.getD b 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold cdiv; omega
  · unfold cdiv; omega
  · refine le_trans (le_of_eq ?_) (le_cdiv _ _ (by norm_num))
    unfold prB
    push_cast
    ring

lemma prI_get (b : ℕ) (hb : b < 120) : (prI[b]!).toInt = prc b := by
  have hs : b < prH.size := by
    unfold prH; simp [priceTab_length, hb]
  have e : prI[b]! = toI (prc b) := by
    unfold prI prc
    rw [getElem!_def, getElem!_def, Array.getElem?_map, Array.getElem?_eq_getElem hs]
    rfl
  rw [e]
  obtain ⟨h1, h2, _⟩ := prc_bounds b hb
  exact toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)

/-! ### `teMax` -/

lemma teB_spec (b : ℕ) (hb : b < 120) :
    (2 : ℝ) ^ 60 * (1 + 2 * prB b) ≤ (teB b : ℝ) ^ 2 ∧ 2 ^ 30 ≤ teB b ∧ teB b ≤ 2147483648 := by
  obtain ⟨h1, h2, h3⟩ := prc_bounds b hb
  unfold teB
  generalize prc b = P at h1 h2 h3 ⊢
  generalize prB b = q at h3 ⊢
  have r1 : 0 ≤ (1073741824 + 2 * P) * 1073741824 := by positivity
  have r2 : (1073741824 + 2 * P) * 1073741824 < 4611686018427387904 := by
    have : (1073741824 + 2 * P) * 1073741824 ≤ (1073741824 + 2 * 71000000) * 1073741824 :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
    exact lt_of_le_of_lt this (by norm_num)
  have ev : (toI ((1073741824 + 2 * P) * 1073741824)).toInt = (1073741824 + 2 * P) * 1073741824 :=
    toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)
  have hs := isqrtHi_spec (toI ((1073741824 + 2 * P) * 1073741824)) (by rw [ev]; exact r1)
    (by rw [ev]; exact r2)
  rw [ev] at hs
  generalize (isqrtHi (toI ((1073741824 + 2 * P) * 1073741824))).toInt = t at hs ⊢
  obtain ⟨s0, s1, s2⟩ := hs
  refine ⟨?_, ?_, s2⟩
  · have hR : ((1073741824 + 2 * P) * 1073741824 : ℝ) ≤ (t : ℝ) * t := by exact_mod_cast s1
    have e : (1073741824 : ℝ) = 2 ^ 30 := by norm_num
    rw [e] at hR
    nlinarith
  · by_contra hc
    push_neg at hc
    have : t * t < 2 ^ 30 * 2 ^ 30 := by
      have ht : t < 2 ^ 30 := hc
      nlinarith
    have : (1073741824 + 2 * P) * 1073741824 < 2 ^ 30 * 2 ^ 30 := lt_of_le_of_lt s1 this
    nlinarith

lemma le_foldl_max (f : ℕ → ℤ) : ∀ (n : ℕ) (m : ℤ),
    m ≤ (List.range n).foldl (fun m b => max m (f b)) m ∧
    ∀ b < n, f b ≤ (List.range n).foldl (fun m b => max m (f b)) m
  | 0, m => ⟨le_refl _, fun b hb => absurd hb (Nat.not_lt_zero _)⟩
  | n + 1, m => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨ih1, ih2⟩ := le_foldl_max f n m
    refine ⟨ih1.trans (le_max_left _ _), fun b hb => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
    · exact (ih2 b hb).trans (le_max_left _ _)
    · subst hb; exact le_max_right _ _

lemma foldl_max_le (f : ℕ → ℤ) (B : ℤ) : ∀ (n : ℕ) (m : ℤ), m ≤ B → (∀ b < n, f b ≤ B) →
    (List.range n).foldl (fun m b => max m (f b)) m ≤ B
  | 0, m, hm, _ => hm
  | n + 1, m, hm, hf => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact max_le (foldl_max_le f B n m hm (fun b hb => hf b (by omega))) (hf n (by omega))

lemma teMaxZ_spec : (∀ b < 120, teB b ≤ teMaxZ) ∧ 2 ^ 30 ≤ teMaxZ ∧ teMaxZ ≤ 2147483648 := by
  have h := le_foldl_max teB 120 0
  refine ⟨fun b hb => h.2 b hb, (teB_spec 0 (by norm_num)).2.1.trans (h.2 0 (by norm_num)), ?_⟩
  unfold teMaxZ
  exact foldl_max_le teB 2147483648 120 0 (by norm_num) (fun b hb => (teB_spec b hb).2.2)

/-- `ϖ(θ) + 1/2 ≤ teMax² / 2` (`teMax = teMaxZ / 2³⁰`). -/
lemma price_le_teMax (θ : ℝ) : price θ + 1 / 2 ≤ ((teMaxZ : ℝ) / 2 ^ 30) ^ 2 / 2 := by
  unfold price
  have hb : binIdx (foldAngle θ) < 120 := by unfold binIdx; omega
  obtain ⟨h1, h0, _⟩ := teB_spec _ hb
  have h2 := teMaxZ_spec.1 _ hb
  generalize binIdx (foldAngle θ) = b at *
  generalize teMaxZ = M at *
  generalize teB b = t at *
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast (by omega : (0 : ℤ) ≤ t)
  have h2' : (t : ℝ) ≤ M := by exact_mod_cast h2
  have : (t : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ h0' h2' 2
  rw [div_pow]
  nlinarith

/-! ### Segments -/

/-- The angle (radians) of a real grid value. -/
def angR (τ : ℝ) : ℝ := π * τ / 754974720

lemma ang_eq_angR (K : ℤ) : ang K = angR K := rfl

lemma angR_add (a b : ℝ) : angR (a + b) = angR a + angR b := by unfold angR; ring
lemma angR_sub (a b : ℝ) : angR (a - b) = angR a - angR b := by unfold angR; ring
lemma angR_mono {a b : ℝ} (h : a ≤ b) : angR a ≤ angR b := by
  unfold angR; have := Real.pi_pos; apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
lemma angR_strictMono {a b : ℝ} (h : a < b) : angR a < angR b := by
  unfold angR; have := Real.pi_pos; apply div_lt_div_of_pos_right _ (by norm_num); nlinarith

lemma price_seg {k : ℕ} (hk : k < 1440) {τ : ℝ} (h0 : (k : ℝ) * 1048576 < τ)
    (h1 : τ < ((k : ℝ) + 1) * 1048576) :
    price (angR τ) = prB (segInfo k).bin ∧
    foldAngle (angR τ) = (if k % 240 < 120 then angR (τ - ((k / 240 * 240 : ℕ) : ℝ) * 1048576)
      else angR (((k / 240 + 1) * 240 : ℕ) * 1048576 - τ)) := by
  have hpi := Real.pi_pos
  set p6 := k / 240 with hp6
  set q6 := k % 240 with hq6
  have hk' : k = 240 * p6 + q6 := (Nat.div_add_mod k 240).symm
  have hq6l : q6 < 240 := Nat.mod_lt _ (by norm_num)
  have hkR : (k : ℝ) = 240 * p6 + q6 := by exact_mod_cast hk'
  set τ' := τ - ((p6 * 240 : ℕ) : ℝ) * 1048576 with hτ'
  have e1 : angR τ = angR τ' + (p6 : ℤ) * (π / 3) := by
    rw [hτ']; unfold angR; push_cast; ring
  have hf : foldAngle (angR τ) = foldAngle (angR τ') := by
    rw [e1, FourteenCover.foldAngle_add_int_mul]
  have hτ0 : (q6 : ℝ) * 1048576 < τ' := by rw [hτ']; push_cast; nlinarith
  have hτ1 : τ' < ((q6 : ℝ) + 1) * 1048576 := by rw [hτ']; push_cast; nlinarith
  have hbw : ∀ x : ℝ, x * binW = angR (x * 1048576) := by
    intro x; unfold binW angR; ring
  unfold segInfo
  simp only
  rw [← hp6, ← hq6]
  by_cases hc : q6 < 120
  · rw [if_pos hc, if_pos hc]
    have hq' : (q6 : ℝ) ≤ 119 := by exact_mod_cast (by omega : q6 ≤ 119)
    have hφ0 : 0 ≤ angR τ' := by
      unfold angR; apply div_nonneg _ (by norm_num)
      have : (0 : ℝ) ≤ τ' := le_trans (by positivity) hτ0.le
      positivity
    have hφ1 : angR τ' ≤ π / 6 := by
      unfold angR; rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hfold : foldAngle (angR τ') = angR τ' := FourteenCover.foldAngle_small hφ0 hφ1
    refine ⟨?_, by rw [hf, hfold]⟩
    unfold price
    rw [hf, hfold, FourteenCover.binIdx_eq hc]
    · rw [hbw]; exact angR_strictMono hτ0
    · rw [hbw]; exact angR_strictMono (by push_cast; linarith)
  · rw [if_neg hc, if_neg hc]
    push_neg at hc
    set u := ((p6 + 1) * 240 : ℕ) * 1048576 - τ with hu
    have hu' : angR u = π / 3 - angR τ' := by
      rw [hu, hτ']; unfold angR; push_cast; ring
    have hfold' : foldAngle (angR τ') = angR u := by
      have e2 : angR τ' = -(angR u) + (1 : ℤ) * (π / 3) := by rw [hu']; push_cast; ring
      have hu0 : 0 ≤ angR u := by
        rw [hu']; unfold angR
        have : τ' ≤ 251658240 := by
          have : (q6 : ℝ) ≤ 239 := by exact_mod_cast (by omega : q6 ≤ 239)
          linarith
        rw [sub_nonneg, div_le_iff₀ (by norm_num)]; nlinarith
      have hu1 : angR u ≤ π / 6 := by
        rw [hu']; unfold angR
        have : (125829120 : ℝ) ≤ τ' := by
          have : (120 : ℝ) ≤ q6 := by exact_mod_cast hc
          linarith
        have : π * 125829120 / 754974720 ≤ π * τ' / 754974720 := by
          apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
        have e3 : π * 125829120 / 754974720 = π / 6 := by ring
        linarith
      rw [e2, FourteenCover.foldAngle_add_int_mul, FourteenCover.foldAngle_neg,
        FourteenCover.foldAngle_small hu0 hu1]
    refine ⟨?_, by rw [hf, hfold']⟩
    unfold price
    have hc239 : ((239 - q6 : ℕ) : ℝ) = 239 - q6 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hf, hfold', FourteenCover.binIdx_eq (b := 239 - q6) (by omega)]
    · rw [hbw, hu, hc239]
      apply angR_strictMono
      push_cast; linarith
    · rw [hbw, hu, hc239]
      apply angR_strictMono
      push_cast; linarith

end FourteenCover.KC
