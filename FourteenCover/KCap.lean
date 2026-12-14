import FourteenCover.KLine

/-!
# The cap line (`capLnCore`, `capLnF`)

Everything in this file is proved (no `sorry`).
-/

noncomputable section

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg hexR foldAngle
  prB binIdx)
open FourteenCover.C (cdiv)
open scoped Real

lemma toI_exact {x : ℤ} (h1 : -2147483648 < x) (h2 : x < 2147483648) : (toI x).toInt = x :=
  toInt_ofInt x (by unfold T; omega) (by unfold T; omega)

/-- The cap at `φ` from the tangent at `φm`. -/
lemma cap_tangent {P φ φm : ℝ} (h0 : 0 ≤ φ) (h1 : φ < π / 2) (hm0 : 0 ≤ φm) (hm1 : φm < π / 2) :
    2 ^ 30 * (P + 1 / 2 - (1 / Real.cos φ) ^ 2 / 2) ≤
      2 ^ 30 * P + 2 ^ 29 - 2 ^ 29 * (1 / Real.cos φm ^ 2) - 2 ^ 30 * kap φm * (φ - φm) := by
  have h := sec2_tangent hm0 hm1 h0 h1
  rw [div_pow, one_pow]
  nlinarith

/-- The real chain for `xl ≤ 2³⁰ / cos`, `xh ≥ 2³⁰ / cos`. -/
lemma xl_le {ch : ℤ} {C : ℝ} (hC : 0 < C) (hch : 2 ^ 30 * C ≤ ch) :
    (((1073741824 * 1073741824 / ch : ℤ)) : ℝ) ≤ 2 ^ 30 / C := by
  have hch0 : (0 : ℝ) < ch := lt_of_lt_of_le (by positivity) hch
  have hch0' : 0 < ch := by exact_mod_cast hch0
  refine (ediv_le _ _ hch0').trans ?_
  rw [div_le_div_iff₀ hch0 hC]
  push_cast
  nlinarith

lemma xh_ge {cl : ℤ} {C : ℝ} (hC : 0 < C) (hcl0 : 0 < cl) (hcl : (cl : ℝ) ≤ 2 ^ 30 * C) :
    2 ^ 30 / C ≤ ((cdiv (1073741824 * 1073741824) cl : ℤ) : ℝ) := by
  have hcl0' : (0 : ℝ) < cl := by exact_mod_cast hcl0
  refine le_trans ?_ (le_cdiv _ _ hcl0)
  rw [div_le_div_iff₀ hC hcl0']
  push_cast
  nlinarith

lemma kl_le {sl xl : ℤ} {Sn C : ℝ} (hC : 0 < C) (hSn : 0 ≤ Sn) (hsl : (sl : ℝ) ≤ 2 ^ 30 * Sn)
    (hxl0 : 0 ≤ xl) (hxl : (xl : ℝ) ≤ 2 ^ 30 / C) :
    0 ≤ max sl 0 * xl / 1073741824 * xl / 1073741824 * xl / 1073741824 ∧
    ((max sl 0 * xl / 1073741824 * xl / 1073741824 * xl / 1073741824 : ℤ) : ℝ) ≤ 2 ^ 30 * (Sn / C ^ 3) := by
  have hs0 : 0 ≤ max sl 0 := le_max_right _ _
  have hsR : ((max sl 0 : ℤ) : ℝ) ≤ 2 ^ 30 * Sn := by
    push_cast; exact max_le hsl (by positivity)
  have hY : (0 : ℝ) ≤ 2 ^ 30 / C := by positivity
  have hxl0' : (0 : ℝ) ≤ xl := by exact_mod_cast hxl0
  have a1 : 0 ≤ max sl 0 * xl / 1073741824 := Int.ediv_nonneg (mul_nonneg hs0 hxl0) (by norm_num)
  have b1 : ((max sl 0 * xl / 1073741824 : ℤ) : ℝ) ≤ 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 := by
    refine (ediv_le _ _ (by norm_num)).trans ?_
    push_cast
    have : ((max sl 0 : ℤ) : ℝ) * xl ≤ 2 ^ 30 * Sn * (2 ^ 30 / C) := mul_le_mul hsR hxl hxl0' (by positivity)
    push_cast at this
    linarith
  have a2 : 0 ≤ max sl 0 * xl / 1073741824 * xl / 1073741824 :=
    Int.ediv_nonneg (mul_nonneg a1 hxl0) (by norm_num)
  have b2 : ((max sl 0 * xl / 1073741824 * xl / 1073741824 : ℤ) : ℝ) ≤
      2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 := by
    refine (ediv_le _ _ (by norm_num)).trans ?_
    have a1' : (0 : ℝ) ≤ ((max sl 0 * xl / 1073741824 : ℤ) : ℝ) := by exact_mod_cast a1
    have : ((max sl 0 * xl / 1073741824 : ℤ) : ℝ) * xl ≤ 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) :=
      mul_le_mul b1 hxl hxl0' (by positivity)
    push_cast at this ⊢
    linarith
  have a3 : 0 ≤ max sl 0 * xl / 1073741824 * xl / 1073741824 * xl / 1073741824 :=
    Int.ediv_nonneg (mul_nonneg a2 hxl0) (by norm_num)
  refine ⟨a3, (ediv_le _ _ (by norm_num)).trans ?_⟩
  have a2' : (0 : ℝ) ≤ ((max sl 0 * xl / 1073741824 * xl / 1073741824 : ℤ) : ℝ) := by exact_mod_cast a2
  have : ((max sl 0 * xl / 1073741824 * xl / 1073741824 : ℤ) : ℝ) * xl ≤
      2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) :=
    mul_le_mul b2 hxl hxl0' (by positivity)
  have e : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 1073741824 =
      2 ^ 30 * (Sn / C ^ 3) := by field_simp; ring
  push_cast at this ⊢
  rw [← e]
  linarith

lemma kh_ge {sh xh : ℤ} {Sn C : ℝ} (hC : 0 < C) (hSn : 0 ≤ Sn) (hsh : 2 ^ 30 * Sn ≤ (sh : ℝ))
    (hxh : 2 ^ 30 / C ≤ (xh : ℝ)) :
    2 ^ 30 * (Sn / C ^ 3) ≤
      ((cdiv (cdiv (cdiv (max sh 0 * xh) 1073741824 * xh) 1073741824 * xh) 1073741824 : ℤ) : ℝ) := by
  have hY : (0 : ℝ) ≤ 2 ^ 30 / C := by positivity
  have hxh0 : (0 : ℝ) ≤ xh := hY.trans hxh
  have hsR : 2 ^ 30 * Sn ≤ ((max sh 0 : ℤ) : ℝ) := by push_cast; exact hsh.trans (le_max_left _ _)
  have hs0 : (0 : ℝ) ≤ ((max sh 0 : ℤ) : ℝ) := le_trans (by positivity) hsR
  have b1 : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 ≤ ((cdiv (max sh 0 * xh) 1073741824 : ℤ) : ℝ) := by
    refine le_trans ?_ (le_cdiv _ _ (by norm_num))
    have : 2 ^ 30 * Sn * (2 ^ 30 / C) ≤ ((max sh 0 : ℤ) : ℝ) * xh := mul_le_mul hsR hxh hY hs0
    push_cast at this ⊢
    linarith
  have b1' : (0 : ℝ) ≤ ((cdiv (max sh 0 * xh) 1073741824 : ℤ) : ℝ) := le_trans (by positivity) b1
  have b2 : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 ≤
      ((cdiv (cdiv (max sh 0 * xh) 1073741824 * xh) 1073741824 : ℤ) : ℝ) := by
    refine le_trans ?_ (le_cdiv _ _ (by norm_num))
    have : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) ≤
        ((cdiv (max sh 0 * xh) 1073741824 : ℤ) : ℝ) * xh := mul_le_mul b1 hxh hY b1'
    push_cast at this ⊢
    linarith
  have b2' : (0 : ℝ) ≤ ((cdiv (cdiv (max sh 0 * xh) 1073741824 * xh) 1073741824 : ℤ) : ℝ) :=
    le_trans (by positivity) b2
  refine le_trans ?_ (le_cdiv _ _ (by norm_num))
  have : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) ≤
      ((cdiv (cdiv (max sh 0 * xh) 1073741824 * xh) 1073741824 : ℤ) : ℝ) * xh := mul_le_mul b2 hxh hY b2'
  have e : 2 ^ 30 * Sn * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 2 ^ 30 * (2 ^ 30 / C) / 1073741824 =
      2 ^ 30 * (Sn / C ^ 3) := by field_simp; ring
  push_cast at this ⊢
  rw [← e]
  linarith

lemma line_R_eval (A qlo qhi : ℤ) (b : Bool) (m : ℤ) (τ : ℝ)
    (h1 : -2147483648 < A) (h2 : A < 2147483648) (h3 : -2147483648 < qlo) (h4 : qlo < 2147483648)
    (h5 : -2147483648 < qhi) (h6 : qhi < 2147483648) :
    LnI.R ⟨toI A, toI qlo, toI qhi, b⟩ m τ =
      if τ < m then (A : ℝ) + qlo * (m - τ) / 2 ^ 18 else (A : ℝ) + qhi * (τ - m) / 2 ^ 18 := by
  unfold LnI.R
  simp only
  rw [toI_exact h1 h2, toI_exact h3 h4, toI_exact h5 h6]

set_option maxHeartbeats 1000000 in
/-- **The cap line.** -/
theorem capLnCore_spec {inc : Bool} {p f : ℤ} (hp0 : 0 ≤ p) (hp1 : p ≤ 71000000) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 125829120) {cl : LnI} (h : capLnCore inc p f = some cl) :
    LineOK cl ∧ ∀ (m : ℤ) (τ P φ : ℝ), 2 ^ 30 * P ≤ p → 0 ≤ φ → φ ≤ π / 6 →
      φ = ang f + angR (if inc then τ - m else m - τ) →
      2 ^ 30 * (P + 1 / 2 - (1 / Real.cos φ) ^ 2 / 2) ≤ cl.R m τ := by
  have hpi := Real.pi_pos
  have ef : (toI f).toInt = f := toI_exact (by omega) (by omega)
  have hcf := cosF_has (toI f) (by rw [ef]; omega) (by rw [ef]; omega)
  have hsf := sinF_has (toI f) (by rw [ef]; omega) (by rw [ef]; omega)
  rw [ef] at hcf hsf
  -- the angle
  set φm := ang f with hφm
  have hφm0 : 0 ≤ φm := by rw [hφm]; unfold ang; have : (0 : ℝ) ≤ f := by exact_mod_cast hf0
                           positivity
  have hφm1 : φm ≤ π / 6 := by
    rw [hφm]; unfold ang
    have : (f : ℝ) ≤ 125829120 := by exact_mod_cast hf1
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hC : 0 < Real.cos φm := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hSn : 0 ≤ Real.sin φm := Real.sin_nonneg_of_nonneg_of_le_pi hφm0 (by linarith)
  have hC1 : Real.cos φm ≤ 1 := Real.cos_le_one _
  -- the constant line `p`
  have hconst : LineOK (constLn (toI p)) ∧ ∀ (m : ℤ) (τ P φ : ℝ), 2 ^ 30 * P ≤ p → 0 ≤ φ → φ ≤ π / 6 →
      φ = ang f + angR (if inc then τ - m else m - τ) →
      2 ^ 30 * (P + 1 / 2 - (1 / Real.cos φ) ^ 2 / 2) ≤ (constLn (toI p)).R m τ := by
    have ep : (toI p).toInt = p := toI_exact (by omega) (by omega)
    refine ⟨constLine_ok (by rw [ep]; omega) (by rw [ep]; omega) false, ?_⟩
    intro m τ P φ hP hφ0 hφ1 _
    unfold constLn; rw [constLine_R, ep]
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 1 ≤ (1 / Real.cos φ) ^ 2 := by
      rw [div_pow, one_pow]; exact one_le_sec2 hc (Real.cos_le_one _)
    nlinarith
  unfold capLnCore at h
  dsimp only at h
  generalize cosF (toI f) = c at h hcf
  generalize sinF (toI f) = sv at h hsf
  obtain ⟨hcl, hch⟩ := hcf
  obtain ⟨hsl, hsh⟩ := hsf
  generalize c.lo.toInt = cL at h hcl
  generalize c.hi.toInt = cH at h hch
  generalize sv.lo.toInt = sL at h hsl
  generalize sv.hi.toInt = sH at h hsh
  by_cases h0 : cL ≤ 0
  · rw [if_pos h0] at h
    cases h
    exact hconst
  rw [if_neg h0] at h
  push_neg at h0
  -- `xl`, `xh`
  have hxl := xl_le hC hch
  have hxh := xh_ge hC h0 hcl
  have hch0 : 0 < cH := by
    have : (0 : ℝ) < cH := lt_of_lt_of_le (by positivity) hch
    exact_mod_cast this
  have hxl0 : 0 ≤ 1073741824 * 1073741824 / cH := Int.ediv_nonneg (by norm_num) hch0.le
  generalize 1073741824 * 1073741824 / cH = xl at h hxl hxl0
  generalize cdiv (1073741824 * 1073741824) cL = xh at h hxh
  -- `A`
  have hsec : ((xl * xl / 1073741824 : ℤ) : ℝ) ≤ 2 ^ 30 * (1 / Real.cos φm ^ 2) := by
    refine (ediv_le _ _ (by norm_num)).trans ?_
    have hxl0' : (0 : ℝ) ≤ xl := by exact_mod_cast hxl0
    have : (xl : ℝ) * xl ≤ (2 ^ 30 / Real.cos φm) * (2 ^ 30 / Real.cos φm) := mul_le_mul hxl hxl hxl0' (by positivity)
    have e : (2 ^ 30 / Real.cos φm) * (2 ^ 30 / Real.cos φm) / 1073741824 = 2 ^ 30 * (1 / Real.cos φm ^ 2) := by
      field_simp; ring
    push_cast at this ⊢
    rw [← e]
    linarith
  have hA : (p : ℝ) + 2 ^ 29 - 2 ^ 29 * (1 / Real.cos φm ^ 2) ≤
      ((p + 1073741824 / 2 - xl * xl / 1073741824 / 2 : ℤ) : ℝ) := by
    have q := ediv_le (xl * xl / 1073741824) 2 (by norm_num)
    push_cast at q hsec ⊢
    linarith
  generalize xl * xl / 1073741824 = sec2lo at h hsec hA
  generalize p + 1073741824 / 2 - sec2lo / 2 = A at h hA
  -- `kl`, `kh`, `gl`, `gh`
  obtain ⟨hkl0, hkl⟩ := kl_le hC hSn hsl hxl0 hxl
  have hkh := kh_ge hC hSn hsh hxh
  generalize max sL 0 * xl / 1073741824 * xl / 1073741824 * xl / 1073741824 = kl at h hkl0 hkl
  generalize cdiv (cdiv (cdiv (max sH 0 * xh) 1073741824 * xh) 1073741824 * xh) 1073741824 = kh at h hkh
  set κ := Real.sin φm / Real.cos φm ^ 3 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set Kc := κ * 2 ^ 30 * π / 720 with hKc
  have hgl : ((kl * 4685082 / 1073741824 : ℤ) : ℝ) ≤ Kc := by
    refine (ediv_le _ _ (by norm_num)).trans ?_
    have hkl0' : (0 : ℝ) ≤ kl := by exact_mod_cast hkl0
    have h1 : (kl : ℝ) * 4685082 ≤ 2 ^ 30 * κ * (2 ^ 30 * π / 720) :=
      mul_le_mul hkl pi_lo (by norm_num) (by positivity)
    rw [hKc]
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hgh : Kc ≤ ((cdiv (kh * 4685083) 1073741824 : ℤ) : ℝ) := by
    refine le_trans ?_ (le_cdiv _ _ (by norm_num))
    have h1 : 2 ^ 30 * κ * (2 ^ 30 * π / 720) ≤ (kh : ℝ) * 4685083 :=
      mul_le_mul hkh pi_hi (by positivity) (le_trans (by positivity) hkh)
    rw [hKc]
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  generalize kl * 4685082 / 1073741824 = gl at h hgl
  generalize cdiv (kh * 4685083) 1073741824 = gh at h hgh
  have hq1 : (gh : ℝ) / 4 ≤ ((cdiv gh 4 : ℤ) : ℝ) := le_cdiv _ _ (by norm_num)
  have hq2 : (-gl : ℝ) / 4 ≤ ((cdiv (-gl) 4 : ℤ) : ℝ) := by
    have := le_cdiv (-gl) 4 (by norm_num); push_cast at this; exact this
  -- the bound at `τ` in terms of `σ`
  have key : ∀ (m : ℤ) (τ P φ : ℝ), 2 ^ 30 * P ≤ p → 0 ≤ φ → φ ≤ π / 6 →
      φ = ang f + angR (if inc then τ - m else m - τ) →
      2 ^ 30 * (P + 1 / 2 - (1 / Real.cos φ) ^ 2 / 2) ≤
        (A : ℝ) - Kc / 4 * (if inc then τ - m else m - τ) / 2 ^ 18 := by
    intro m τ P φ hP hφ0 hφ1 hφ
    have h1 := cap_tangent (P := P) hφ0 (by linarith) hφm0 (by linarith)
    have e : 2 ^ 30 * kap φm * (φ - φm) = Kc / 4 * (if inc then τ - m else m - τ) / 2 ^ 18 := by
      rw [hφ, hKc, hκ, ← hφm]; unfold kap angR; ring
    rw [e] at h1
    linarith
  -- the line
  cases inc
  · -- decreasing fold angle: `(qlo, qhi) = (⌈−gl/4⌉, ⌈gh/4⌉)`
    simp only [Bool.false_eq_true, ite_false] at h key ⊢
    split_ifs at h with hr
    swap
    · cases h; exact hconst
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
    cases h
    refine ⟨⟨by rw [toI_exact r1 r2]; exact ⟨r1, r2⟩, by rw [toI_exact r3 r4]; exact ⟨r3, r4⟩,
      by rw [toI_exact r5 r6]; exact ⟨r5, r6⟩, ?_⟩, ?_⟩
    · rw [toI_exact r3 r4, toI_exact r5 r6]
      have : ((cdiv (-gl) 4 : ℤ) : ℝ) + ((cdiv gh 4 : ℤ) : ℝ) ≥ 0 := by
        have : (gl : ℝ) ≤ gh := hgl.trans hgh
        linarith
      exact_mod_cast this
    · intro m τ P φ hP hφ0 hφ1 hφ
      have hk := key m τ P φ hP hφ0 hφ1 hφ
      rw [line_R_eval _ _ _ _ _ _ r1 r2 r3 r4 r5 r6]
      split_ifs with hτ
      · have h1 : 0 ≤ (m : ℝ) - τ := by linarith
        have : -Kc / 4 * ((m : ℝ) - τ) ≤ ((cdiv (-gl) 4 : ℤ) : ℝ) * ((m : ℝ) - τ) :=
          mul_le_mul_of_nonneg_right (by linarith) h1
        have e : -(Kc / 4 * ((m : ℝ) - τ) / 2 ^ 18) = (-Kc / 4 * ((m : ℝ) - τ)) / 2 ^ 18 := by ring
        have : (-Kc / 4 * ((m : ℝ) - τ)) / 2 ^ 18 ≤ ((cdiv (-gl) 4 : ℤ) : ℝ) * ((m : ℝ) - τ) / 2 ^ 18 :=
          div_le_div_of_nonneg_right this (by norm_num)
        linarith
      · push_neg at hτ
        have h1 : 0 ≤ τ - (m : ℝ) := by linarith
        have : Kc / 4 * (τ - (m : ℝ)) ≤ ((cdiv gh 4 : ℤ) : ℝ) * (τ - (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h1
        have e : -(Kc / 4 * ((m : ℝ) - τ) / 2 ^ 18) = Kc / 4 * (τ - (m : ℝ)) / 2 ^ 18 := by ring
        have : Kc / 4 * (τ - (m : ℝ)) / 2 ^ 18 ≤ ((cdiv gh 4 : ℤ) : ℝ) * (τ - (m : ℝ)) / 2 ^ 18 :=
          div_le_div_of_nonneg_right this (by norm_num)
        linarith
  · -- increasing fold angle: `(qlo, qhi) = (⌈gh/4⌉, ⌈−gl/4⌉)`
    simp only [ite_true] at h key ⊢
    split_ifs at h with hr
    swap
    · cases h; exact hconst
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
    cases h
    refine ⟨⟨by rw [toI_exact r1 r2]; exact ⟨r1, r2⟩, by rw [toI_exact r3 r4]; exact ⟨r3, r4⟩,
      by rw [toI_exact r5 r6]; exact ⟨r5, r6⟩, ?_⟩, ?_⟩
    · rw [toI_exact r3 r4, toI_exact r5 r6]
      have : ((cdiv gh 4 : ℤ) : ℝ) + ((cdiv (-gl) 4 : ℤ) : ℝ) ≥ 0 := by
        have : (gl : ℝ) ≤ gh := hgl.trans hgh
        linarith
      exact_mod_cast this
    · intro m τ P φ hP hφ0 hφ1 hφ
      have hk := key m τ P φ hP hφ0 hφ1 hφ
      rw [line_R_eval _ _ _ _ _ _ r1 r2 r3 r4 r5 r6]
      split_ifs with hτ
      · have h1 : 0 ≤ (m : ℝ) - τ := by linarith
        have : Kc / 4 * ((m : ℝ) - τ) ≤ ((cdiv gh 4 : ℤ) : ℝ) * ((m : ℝ) - τ) :=
          mul_le_mul_of_nonneg_right (by linarith) h1
        have e : -(Kc / 4 * (τ - (m : ℝ)) / 2 ^ 18) = Kc / 4 * ((m : ℝ) - τ) / 2 ^ 18 := by ring
        have : Kc / 4 * ((m : ℝ) - τ) / 2 ^ 18 ≤ ((cdiv gh 4 : ℤ) : ℝ) * ((m : ℝ) - τ) / 2 ^ 18 :=
          div_le_div_of_nonneg_right this (by norm_num)
        linarith
      · push_neg at hτ
        have h1 : 0 ≤ τ - (m : ℝ) := by linarith
        have : -Kc / 4 * (τ - (m : ℝ)) ≤ ((cdiv (-gl) 4 : ℤ) : ℝ) * (τ - (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h1
        have e : -(Kc / 4 * (τ - (m : ℝ)) / 2 ^ 18) = (-Kc / 4 * (τ - (m : ℝ))) / 2 ^ 18 := by ring
        have : (-Kc / 4 * (τ - (m : ℝ))) / 2 ^ 18 ≤ ((cdiv (-gl) 4 : ℤ) : ℝ) * (τ - (m : ℝ)) / 2 ^ 18 :=
          div_le_div_of_nonneg_right this (by norm_num)
        linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg hexR foldAngle
  prB binIdx foldAngle_nonneg foldAngle_le)
open FourteenCover.C (cdiv)
open scoped Real

lemma range_map_get {α : Type} [Inhabited α] (f : ℕ → α) (n i : ℕ) (hi : i < n) :
    ((List.range n).toArray.map f)[i]! = f i := by
  rw [getElem!_def, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hi]
  rfl

lemma segInfo_bin_lt (k : ℕ) : (segInfo k).bin < 120 := by
  unfold segInfo; simp only; split_ifs <;> simp <;> omega

/-- The cap is nonpositive on a bin where `capOnF` is false. -/
lemma cap_nonpos_of_capOff {b : ℕ} (hb : b < 120) (hoff : capOnF b = false) {θ : ℝ}
    (hφ0 : (b : ℝ) * FourteenCover.binW ≤ foldAngle θ) (hP : price θ = prB b) :
    price θ + 1 / 2 - hexR θ ^ 2 / 2 ≤ 0 := by
  have hpi := Real.pi_pos
  unfold capOnF at hoff
  simp only [decide_eq_false_iff_not, not_lt] at hoff
  have hK : (Int64.ofNat b * BW).toInt = b * 1048576 := by
    have e1 : (Int64.ofNat b).toInt = b := toInt_ofNat b (by unfold T; omega)
    have e2 : BW.toInt = 1048576 := lt _ (by unfold T; norm_num)
    rw [toInt_mul _ _ (by rw [e1, e2]; unfold T; omega) (by rw [e1, e2]; unfold T; omega), e1, e2]
  have hc := cosF_has (Int64.ofNat b * BW) (by rw [hK]; omega) (by rw [hK]; omega)
  rw [hK] at hc
  obtain ⟨_, hch⟩ := hc
  generalize (cosF (Int64.ofNat b * BW)).hi.toInt = c at hoff hch
  obtain ⟨hp0, _, hp2⟩ := prc_bounds b hb
  generalize prc b = q at hoff hp0 hp2
  have hφ1 : foldAngle θ ≤ π / 6 := foldAngle_le θ
  have hφ00 : 0 ≤ foldAngle θ := foldAngle_nonneg θ
  have hβ0 : 0 ≤ ang ((b : ℤ) * 1048576) := by unfold ang; push_cast; positivity
  have hβφ : ang ((b : ℤ) * 1048576) ≤ foldAngle θ := by
    have e : ang ((b : ℤ) * 1048576) = (b : ℝ) * FourteenCover.binW := by
      unfold ang FourteenCover.binW; push_cast; ring
    rw [e]; exact hφ0
  have hcφ : 0 < Real.cos (foldAngle θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ : Real.cos (foldAngle θ) ≤ Real.cos (ang ((b : ℤ) * 1048576)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hβ0 (by linarith) hβφ
  have hcR : (2 : ℝ) ^ 30 * Real.cos (foldAngle θ) ≤ c :=
    le_trans (mul_le_mul_of_nonneg_left hcβ (by norm_num)) hch
  have hoffR : (c : ℝ) * c * (1073741824 + 2 * q) ≤ 1073741824 * 1073741824 * 1073741824 := by
    exact_mod_cast hoff
  have hP2 : (2 : ℝ) ^ 30 * prB b ≤ q := hp2
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hp0
  unfold hexR
  rw [hP]
  generalize Real.cos (foldAngle θ) = C at hcφ hcR ⊢
  generalize prB b = P at hP2 ⊢
  rw [div_pow, one_pow]
  have hC2 : (2 ^ 30 * C) * (2 ^ 30 * C) ≤ (c : ℝ) * c :=
    mul_self_le_mul_self (by positivity) hcR
  have hA0 : (0 : ℝ) ≤ 1073741824 + 2 * q := by positivity
  have h1 : (1073741824 + 2 * (q : ℝ)) * ((2 ^ 30 * C) * (2 ^ 30 * C)) ≤ 1073741824 * 1073741824 * 1073741824 := by
    calc (1073741824 + 2 * (q : ℝ)) * ((2 ^ 30 * C) * (2 ^ 30 * C))
        ≤ (1073741824 + 2 * (q : ℝ)) * ((c : ℝ) * c) := mul_le_mul_of_nonneg_left hC2 hA0
      _ = (c : ℝ) * c * (1073741824 + 2 * q) := by ring
      _ ≤ _ := hoffR
  have h2 : (1073741824 + 2 * (q : ℝ)) * C ^ 2 ≤ 1073741824 := by
    have e : (1073741824 + 2 * (q : ℝ)) * ((2 ^ 30 * C) * (2 ^ 30 * C)) =
        ((1073741824 + 2 * (q : ℝ)) * C ^ 2) * (1073741824 * 1073741824) := by ring
    rw [e] at h1
    have e2 : (1073741824 : ℝ) * 1073741824 * 1073741824 = 1073741824 * (1073741824 * 1073741824) := by ring
    rw [e2] at h1
    exact le_of_mul_le_mul_right h1 (by norm_num)
  have h3 : (1 + 2 * P) * C ^ 2 ≤ 1 := by
    have h4 : (2 ^ 30 * (1 + 2 * P)) * C ^ 2 ≤ (1073741824 + 2 * (q : ℝ)) * C ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : (2 ^ 30 * (1 + 2 * P)) * C ^ 2 = ((1 + 2 * P) * C ^ 2) * 1073741824 := by ring
    rw [e] at h4
    have h5 : ((1 + 2 * P) * C ^ 2) * 1073741824 ≤ 1 * 1073741824 := by linarith
    exact le_of_mul_le_mul_right h5 (by norm_num)
  have h6 : 1 + 2 * P ≤ 1 / C ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h3
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg hexR foldAngle
  prB binIdx foldAngle_nonneg foldAngle_le)
open FourteenCover.C (cdiv)
open scoped Real

/-- The fold angle of the midpoint of segment `k` (grid units). -/
def fmid (k : ℕ) : ℤ :=
  if k % 240 < 120 then ((k % 240 : ℕ) : ℤ) * 1048576 + 524288 else ((239 - k % 240 : ℕ) : ℤ) * 1048576 + 524288

lemma segInfo_inc (k : ℕ) : (segInfo k).inc = decide (k % 240 < 120) := by
  unfold segInfo; simp only; split_ifs with hq <;> simp [hq]

lemma segInfo_bin (k : ℕ) : (segInfo k).bin = if k % 240 < 120 then k % 240 else 239 - k % 240 := by
  unfold segInfo; simp only; split_ifs <;> rfl

lemma segInfo_ref (k : ℕ) : (segInfo k).ref =
    if k % 240 < 120 then ((k / 240 * 240 : ℕ) : ℤ) * 1048576 else (((k / 240 + 1) * 240 : ℕ) : ℤ) * 1048576 := by
  unfold segInfo; simp only; split_ifs <;> rfl

lemma fmid_eq (k : ℕ) : (if (segInfo k).inc then (k : ℤ) * 1048576 + 524288 - (segInfo k).ref
    else (segInfo k).ref - ((k : ℤ) * 1048576 + 524288)) = fmid k := by
  rw [segInfo_inc, segInfo_ref]
  unfold fmid
  obtain ⟨p6, q6, hq6, rfl⟩ : ∃ p6 q6, q6 < 240 ∧ k = 240 * p6 + q6 :=
    ⟨k / 240, k % 240, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 240).symm⟩
  have hd : (240 * p6 + q6) / 240 = p6 := by omega
  have hm : (240 * p6 + q6) % 240 = q6 := by omega
  rw [hd, hm]
  by_cases hq : q6 < 120
  · simp only [hq, decide_true, ite_true]
    push_cast; ring
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma fmid_bounds (k : ℕ) : 0 ≤ fmid k ∧ fmid k ≤ 125829120 := by
  unfold fmid
  split_ifs with hq
  · constructor <;> omega
  · have : (239 - k % 240 : ℕ) ≤ 119 := by omega
    constructor <;> omega

lemma fmid_bin (k : ℕ) : fmid k = ((segInfo k).bin : ℤ) * 1048576 + 524288 := by
  rw [segInfo_bin]; unfold fmid; split_ifs <;> rfl

lemma fold_seg {k : ℕ} (hk : k < 1440) {τ : ℝ} (h0 : (k : ℝ) * 1048576 < τ) (h1 : τ < ((k : ℝ) + 1) * 1048576) :
    foldAngle (angR τ) = ang (fmid k) +
      angR (if (segInfo k).inc then τ - ((k : ℤ) * 1048576 + 524288 : ℤ) else ((k : ℤ) * 1048576 + 524288 : ℤ) - τ) := by
  rw [(price_seg hk h0 h1).2, segInfo_inc]
  unfold fmid
  obtain ⟨p6, q6, hq6, rfl⟩ : ∃ p6 q6, q6 < 240 ∧ k = 240 * p6 + q6 :=
    ⟨k / 240, k % 240, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 240).symm⟩
  have hd : (240 * p6 + q6) / 240 = p6 := by omega
  have hm : (240 * p6 + q6) % 240 = q6 := by omega
  rw [hd, hm]
  by_cases hq : q6 < 120
  · simp only [hq, decide_true, ite_true]
    unfold ang angR; push_cast; ring
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    rw [Nat.cast_sub (by omega)]
    unfold ang angR; push_cast; ring

lemma bin_le_fold {k : ℕ} (hk : k < 1440) {τ : ℝ} (h0 : (k : ℝ) * 1048576 < τ)
    (h1 : τ < ((k : ℝ) + 1) * 1048576) : ((segInfo k).bin : ℝ) * FourteenCover.binW ≤ foldAngle (angR τ) := by
  rw [fold_seg hk h0 h1, fmid_bin]
  have hpi := Real.pi_pos
  have hσ : (-524288 : ℝ) ≤ (if (segInfo k).inc then τ - ((k : ℤ) * 1048576 + 524288 : ℤ)
      else ((k : ℤ) * 1048576 + 524288 : ℤ) - τ) := by
    push_cast; split_ifs <;> linarith
  unfold ang angR FourteenCover.binW
  push_cast
  have : ((segInfo k).bin : ℝ) * (π / 720) =
      π * (((segInfo k).bin : ℝ) * 1048576 + 524288) / 754974720 + π * (-524288) / 754974720 := by ring
  rw [this]
  have h2 : π * (-524288) / 754974720 ≤ π * (if (segInfo k).inc then τ - ((k : ℝ) * 1048576 + 524288)
      else (k : ℝ) * 1048576 + 524288 - τ) / 754974720 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hpi.le
    push_cast at hσ; exact hσ
  linarith

end FourteenCover.KC

namespace FourteenCover.KC

open FourteenCover.I64 FourteenCover.C64 FourteenCover.T64 FourteenCover.TT
open FourteenCover (kap tval inner2 dir price sec2_tangent sec2_mono kap_mono kap_nonneg hexR foldAngle
  prB binIdx foldAngle_nonneg foldAngle_le)
open FourteenCover.C (cdiv)
open scoped Real

lemma capLnCore_ne_none (inc : Bool) (p f : ℤ) : capLnCore inc p f ≠ none := by
  unfold capLnCore; dsimp only; split_ifs <;> simp

/-- **The cap line on segment `k`.** -/
theorem capLnF_spec {k : ℕ} (hk : k < 1440) :
    (capLnF k = none → ∀ τ : ℝ, (k : ℝ) * 1048576 < τ → τ < ((k : ℝ) + 1) * 1048576 →
      price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2 ≤ 0) ∧
    (∀ cl, capLnF k = some cl → LineOK cl ∧ ∀ τ : ℝ, (k : ℝ) * 1048576 < τ → τ < ((k : ℝ) + 1) * 1048576 →
      2 ^ 30 * (price (angR τ) + 1 / 2 - hexR (angR τ) ^ 2 / 2) ≤ cl.R ((k : ℤ) * 1048576 + 524288) τ) := by
  have hb := segInfo_bin_lt k
  unfold capLnF
  dsimp only
  rw [fmid_eq]
  by_cases hon : capOnArr[(segInfo k).bin]! = true
  swap
  · rw [if_pos (by simpa using hon)]
    refine ⟨fun _ τ h0 h1 => ?_, fun cl h => absurd h (by simp)⟩
    have hoff : capOnF (segInfo k).bin = false := by
      have e : capOnArr = (List.range 120).toArray.map capOnF := rfl
      rw [e, range_map_get capOnF 120 _ hb] at hon; simpa using hon
    exact cap_nonpos_of_capOff hb hoff (bin_le_fold hk h0 h1) (price_seg hk h0 h1).1
  rw [if_neg (by simpa using hon)]
  refine ⟨fun h => absurd h (capLnCore_ne_none _ _ _), fun cl h => ?_⟩
  obtain ⟨hp0, hp1, hp2⟩ := prc_bounds _ hb
  obtain ⟨hf0, hf1⟩ := fmid_bounds k
  obtain ⟨hok, hline⟩ := capLnCore_spec hp0 hp1 hf0 hf1 h
  refine ⟨hok, fun τ h0 h1 => ?_⟩
  unfold hexR
  exact hline _ τ (price (angR τ)) (foldAngle (angR τ)) (by rw [(price_seg hk h0 h1).1]; exact hp2)
    (foldAngle_nonneg _) (foldAngle_le _) (fold_seg hk h0 h1)

/-- The cap table. -/
lemma capLn_get {k : ℕ} (hk : k < 1440) : capLn[k]! = capLnF k := by
  have e : capLn = (List.range 1440).toArray.map capLnF := rfl
  rw [e]
  exact range_map_get capLnF 1440 k hk

end FourteenCover.KC
