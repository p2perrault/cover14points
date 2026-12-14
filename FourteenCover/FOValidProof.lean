import FourteenCover.KSweepFO
import FourteenCover.MPart
import FCComp.FOCheck

/-!
# Valid first-order values from the check `foCheck`

`foCheck av = true → FOValid av`: the M part (`singleM_sound`), the K part (`singleK_sound` for
`k < 600`, `aKsweep_spec` for `k ≥ 600`) and the tables (`buildTable_spec`, `dilate_spec`, …).

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

open FourteenCover.CK FourteenCover.CA FourteenCover.C64 FourteenCover.I64 FourteenCover.KT

/-! ### The geometry -/

lemma g13_ok : GeomOK g13 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma g13_shl3 : (Int64.ofNat 3 <<< g13.cs).toInt = (3 : ℕ) * 8192 := by rfl

lemma g13_shl7 : (Int64.ofNat 7 <<< g13.cs).toInt = (7 : ℕ) * 8192 := by rfl

/-! ### Averages -/

lemma intervalIntegrable_Mfun_circle (r : ℝ) :
    IntervalIntegrable (fun α : ℝ => Mfun ((r : ℂ) * Complex.exp (↑α * Complex.I))) volume 0 (2 * π) := by
  have hint : ∀ i : TY, IntervalIntegrable (fun α : ℝ =>
      (if CovY i ((r : ℂ) * Complex.exp (↑α * Complex.I)) then wY i else 0)) volume 0 (2 * π) := by
    intro i
    apply (intervalIntegrable_const (c := wY i)).mono_fun
    · exact (Measurable.ite ((measurableSet_CovY i).preimage (by fun_prop)) measurable_const
        measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun α => by
        have := wY_nonneg i
        dsimp only
        split_ifs <;> simp [abs_of_nonneg this, this]
  unfold Mfun
  have e : (fun α : ℝ => ∑ i, if CovY i ((r : ℂ) * Complex.exp (↑α * Complex.I)) then wY i else 0) =
      ∑ i, fun α : ℝ => if CovY i ((r : ℂ) * Complex.exp (↑α * Complex.I)) then wY i else 0 := by
    ext α; simp [Finset.sum_apply]
  rw [e]
  exact IntervalIntegrable.sum _ (fun i _ => hint i)

lemma intervalIntegrable_Kfun_circle' (r : ℝ) :
    IntervalIntegrable (fun α : ℝ => Kfun ((r : ℂ) * Complex.exp (↑α * Complex.I))) volume 0 (2 * π) := by
  have := intervalIntegrable_Kfun_circle r 0 (2 * π)
  have e : (fun α : ℝ => Kfun (rot α (r : ℂ))) = fun α : ℝ => Kfun ((r : ℂ) * Complex.exp (↑α * Complex.I)) := by
    ext α; unfold rot; ring_nf
  rwa [e] at this

lemma Abar_eq (r : ℝ) : Abar r = avgRot Kfun r + avgRot Mfun r := by
  unfold Abar avgRot ffun
  rw [intervalIntegral.integral_add (intervalIntegrable_Kfun_circle' r) (intervalIntegrable_Mfun_circle r)]
  ring

/-! ### The radii of the base intervals -/

lemma radii30 {k : ℕ} (hk : k < 56000) {s : ℝ} (hs1 : Rb k ≤ s) (hs2 : s < Rb (k + 1)) :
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

/-! ### The M part and the arc K part -/

theorem aM_sound {k : ℕ} (hk : k < 56000) {s : ℝ} (hs0 : 0 < s) (hs1 : Rb k ≤ s) (hs2 : s < Rb (k + 1)) :
    avgRot Mfun s ≤ (aM k : ℝ) / 2 ^ 35 := by
  obtain ⟨h0, h12, h2, hr1, hr2⟩ := radii30 hk hs1 hs2
  have hb := singleM_sound h0 h12 h2 hs0 hr1 hr2
  unfold aM
  have hc := cdivZ_ge (singleM (lo30 (rMu k)) (hi30 (rMu (k + 1)))) (32 * G) (by norm_num [G])
  have eG : (G : ℝ) = 1509949440 := by norm_num [G]
  push_cast at hc
  rw [eG] at hb hc
  calc avgRot Mfun s ≤ (singleM (lo30 (rMu k)) (hi30 (rMu (k + 1))) : ℝ) / (1509949440 * 2 ^ 40) := hb
    _ = (singleM (lo30 (rMu k)) (hi30 (rMu (k + 1))) : ℝ) / (32 * 1509949440) / 2 ^ 35 := by ring
    _ ≤ _ := by gcongr

theorem aKarc_sound {k : ℕ} (hk : k < 56000) {s : ℝ} (hs0 : 0 < s) (hs1 : Rb k ≤ s) (hs2 : s < Rb (k + 1)) :
    avgRot Kfun s ≤ (aKarc k : ℝ) / 2 ^ 35 := by
  have hpi := Real.pi_pos
  obtain ⟨h0, h12, h2, hr1, hr2⟩ := radii30 hk hs1 hs2
  have hb := singleK_sound (nlev := 80) h0 h12 h2 (by norm_num) hs0 hr1 hr2
  unfold aKarc
  generalize singleK (lo30 (rMu k)) (hi30 (rMu (k + 1))) 65536 80 = X at hb ⊢
  have hc := cdivZ_ge (24 * piHi * X) (G * G * 80 * 32 * E15) (by norm_num [G, E15])
  have eG : (G : ℝ) = 1509949440 := by norm_num [G]
  have eE : (E15 : ℝ) = 1000000000000000 := by norm_num [E15]
  have hpp := pi_le_piHi
  push_cast at hc hb
  rw [eG, eE] at hc
  rw [eG] at hb
  rw [eE] at hpp
  have hnn := avgRot_nonneg Kfun_nonneg s
  have hX0 : (0 : ℝ) ≤ X := by
    by_contra hc'
    push_neg at hc'
    have : 24 * π * (X : ℝ) / (1509949440 * 1509949440 * 80 * 2 ^ 40) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith
  have h3 : 24 * π * (X : ℝ) / (1509949440 * 1509949440 * 80 * 2 ^ 40) ≤
      24 * (piHi : ℝ) * X / (1509949440 * 1509949440 * 80 * 32 * 1000000000000000) / 2 ^ 35 := by
    have : π * (X : ℝ) ≤ (piHi : ℝ) / 1000000000000000 * X := mul_le_mul_of_nonneg_right hpp hX0
    have e1 : 24 * (piHi : ℝ) * X / (1509949440 * 1509949440 * 80 * 32 * 1000000000000000) / 2 ^ 35 =
        24 * ((piHi : ℝ) / 1000000000000000 * X) / (1509949440 * 1509949440 * 80 * 2 ^ 40) := by ring
    have e2 : 24 * π * (X : ℝ) / (1509949440 * 1509949440 * 80 * 2 ^ 40) =
        24 * (π * X) / (1509949440 * 1509949440 * 80 * 2 ^ 40) := by ring
    rw [e1, e2]
    gcongr
  calc avgRot Kfun s ≤ 24 * π * (X : ℝ) / (1509949440 * 1509949440 * 80 * 2 ^ 40) := hb
    _ ≤ 24 * (piHi : ℝ) * X / (1509949440 * 1509949440 * 80 * 32 * 1000000000000000) / 2 ^ 35 := h3
    _ ≤ _ := by gcongr

/-! ### The check -/

lemma foRange_spec {av : Array ℤ} {D1 D2 PT RM : ByteArray} {k0 n : ℕ}
    (h : foRange av D1 D2 PT RM k0 n = true) :
    ∀ t < n, aM (k0 + t) + aKof D1 D2 PT RM (k0 + t) ≤ av[k0 + t]! := by
  intro t ht
  unfold foRange at h
  rw [List.all_eq_true] at h
  have := h t (List.mem_range.mpr ht)
  simpa using this

lemma task_get {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

/-- **Valid first-order values.** -/
theorem foValid_of_check {av : Array ℤ} (h : foCheck av = true) : FOValid av := by
  unfold foCheck at h
  dsimp only at h
  rw [task_get, task_get, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  have tT := buildTable_spec g13 g13_ok 2 (by norm_num)
  have tP := buildPolar_spec 2 (by norm_num)
  have tR := ringMax_spec (buildPolar 2)
  have hNJ : 0 < g13.NJ := by show 0 < 9541; norm_num
  have hNI : 0 < g13.NI := by show 0 < 16432; norm_num
  have tD1 := dilate_spec g13 (buildTable g13 2) 3 hNJ hNI
  have tD2' := dilate_spec g13 (dilate g13 (buildTable g13 2) 3) 4 hNJ hNI
  generalize buildTable g13 2 = T at h1 h2 tT tD1 tD2'
  generalize buildPolar 2 = PT at h1 h2 tP tR
  generalize ringMax PT = RM at h1 h2 tR
  generalize dilate g13 T 3 = D1 at h1 h2 tD1 tD2'
  generalize dilate g13 D1 4 = D2 at h1 h2 tD2'
  have tD2 : DilOK g13 T D2 7 := DilOK_trans tD1 tD2'
  have hall : ∀ k < 56000, aM k + aKof D1 D2 PT RM k ≤ av[k]! := by
    intro k hk
    by_cases hk1 : k < 35000
    · simpa using foRange_spec h1 k hk1
    · have := foRange_spec h2 (k - 35000) (by omega)
      rwa [show 35000 + (k - 35000) = k by omega] at this
  intro k hk s hs0 hs1 hs2
  have hNB : NB = 56000 := rfl
  rw [hNB] at hk
  have hb := hall k hk
  have hbR : ((aM k + aKof D1 D2 PT RM k : ℤ) : ℝ) ≤ (av[k]! : ℝ) := by exact_mod_cast hb
  push_cast at hbR
  have hM := aM_sound hk hs0 hs1 hs2
  have hK : avgRot Kfun s ≤ (aKof D1 D2 PT RM k : ℝ) / 2 ^ 35 := by
    unfold aKof
    by_cases c1 : k < 600
    · rw [if_pos c1]; exact aKarc_sound hk hs0 hs1 hs2
    rw [if_neg c1]
    by_cases c2 : k < 8000
    · rw [if_pos c2]
      exact aKsweep_spec g13_ok tT tD1 (by norm_num) g13_shl3 tP tR hk hs1 hs2
    · rw [if_neg c2]
      exact aKsweep_spec g13_ok tT tD2 (by norm_num) g13_shl7 tP tR hk hs1 hs2
  rw [Abar_eq]
  calc avgRot Kfun s + avgRot Mfun s ≤ (aKof D1 D2 PT RM k : ℝ) / 2 ^ 35 + (aM k : ℝ) / 2 ^ 35 :=
        add_le_add hK hM
    _ = ((aM k : ℝ) + aKof D1 D2 PT RM k) / 2 ^ 35 := by ring
    _ ≤ (av[k]! : ℝ) / 2 ^ 35 := by gcongr

end FourteenCover
