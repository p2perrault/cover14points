/-
# Areas in polar coordinates

* `lintegral_polar`: `∫⁻ f = ∫⁻_{θ ∈ (−π,π)} ∫⁻_{r > 0} r f(r u_θ)`;
* `volume_polar_set`: the area of a set described in polar coordinates by
  `a < r ≤ h(θ), r < R(θ)` is `∫₀^{2π} ½ (min(R, h)² − a²)₊ dθ`;
* `mem_Wset_polar`: `r u_θ ∈ W_v ⟺ r < ρ_v(θ)` (Lemma 4.3(b));
* `volume_vor_zero = 2√3`, `volume_hole_zero = 2√3 − π` (Lemmas 2.4 and 2.6).

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Voronoi
import FourteenCover.RegBasic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section

open Set MeasureTheory
open scoped Real ENNReal

namespace FourteenCover

/-! ### Polar coordinates -/

lemma polarCoord_symm_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * dir p.2 := by
  rw [Complex.polarCoord_symm_apply]
  congr 1
  apply Complex.ext <;> simp [dir, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma continuous_dir : Continuous dir := by
  have h : dir = fun θ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    funext θ; apply Complex.ext <;> simp [dir, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h]
  fun_prop

lemma dir_add_two_pi (θ : ℝ) : dir (θ + 2 * π) = dir θ := by
  simp only [dir, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma lintegral_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi 0, ENNReal.ofReal r * f ((r : ℂ) * dir θ) := by
  rw [← Complex.lintegral_comp_polarCoord_symm f, polarCoord_target]
  simp_rw [polarCoord_symm_eq, smul_eq_mul]
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f ((p.1 : ℂ) * dir p.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp ?_)
    exact (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_dir.comp continuous_snd)
      |>.measurable
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  exact lintegral_lintegral_swap (f := fun r θ => ENNReal.ofReal r * f ((r : ℂ) * dir θ))
    hmeas.aemeasurable

/-! ### The radial integral -/

lemma lintegral_Ioc_ofReal_id {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    ∫⁻ r in Ioc a m, ENNReal.ofReal r = ENNReal.ofReal (max (m ^ 2 - a ^ 2) 0 / 2) := by
  rcases le_or_lt a m with h | h
  · rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le h, integral_id]
      congr 1
      rw [max_eq_left (by nlinarith)]
    · exact (continuous_id.integrableOn_Icc (a := a) (b := m)).mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun r hr => by simp only [Pi.zero_apply]; linarith [hr.1])
  · rw [Ioc_eq_empty (not_lt.mpr h.le), Measure.restrict_empty, lintegral_zero_measure]
    rw [max_eq_right (by nlinarith), zero_div, ENNReal.ofReal_zero]

/-- **The radial integral.** For `0 ≤ a` and `0 < h`,
`∫⁻_{r>0} r · 1[a < r ≤ h, r < R] dr = ½ (min(R, h)² − a²)₊`. -/
lemma lintegral_annulus {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (R : ℝ≥0∞) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal r *
        (if a < r ∧ r ≤ h ∧ ENNReal.ofReal r < R then (1 : ℝ≥0∞) else 0)
      = ENNReal.ofReal (max ((min R (ENNReal.ofReal h)).toReal ^ 2 - a ^ 2) 0 / 2) := by
  set m := (min R (ENNReal.ofReal h)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmh : m ≤ h := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right R (ENNReal.ofReal h))
    rwa [ENNReal.toReal_ofReal hh.le] at this
  -- the radial set is `Ioo a m` or `Ioc a m`, both a.e. equal to `Ioc a m`
  have hset : ∀ r, 0 < r → (a < r ∧ r ≤ h ∧ ENNReal.ofReal r < R) → r ∈ Ioc a m := by
    intro r hr ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have : ENNReal.ofReal r ≤ min R (ENNReal.ofReal h) :=
      le_min h3.le (ENNReal.ofReal_le_ofReal h2)
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)) this
    rwa [ENNReal.toReal_ofReal hr.le] at this
  have hset' : ∀ r, r ∈ Ioo a m → (a < r ∧ r ≤ h ∧ ENNReal.ofReal r < R) := by
    intro r ⟨h1, h2⟩
    refine ⟨h1, by linarith, ?_⟩
    have hr : 0 ≤ r := by linarith
    have hlt : ENNReal.ofReal r < min R (ENNReal.ofReal h) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h2
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  -- compare the integrand with the indicator of `Ioc a m`
  have hle : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r *
      (if a < r ∧ r ≤ h ∧ ENNReal.ofReal r < R then (1 : ℝ≥0∞) else 0)
        ≤ (Ioc a m).indicator (fun r => ENNReal.ofReal r) r := by
    intro r hr
    split_ifs with hc
    · rw [mul_one, indicator_of_mem (hset r hr hc)]
    · simp
  have hge : ∀ r ∈ Ioi (0 : ℝ), (Ioo a m).indicator (fun r => ENNReal.ofReal r) r ≤
      ENNReal.ofReal r * (if a < r ∧ r ≤ h ∧ ENNReal.ofReal r < R then (1 : ℝ≥0∞) else 0) := by
    intro r _
    by_cases hr : r ∈ Ioo a m
    · rw [indicator_of_mem hr, if_pos (hset' r hr), mul_one]
    · rw [indicator_of_not_mem hr]; exact zero_le _
  have hsub1 : Ioc a m ⊆ Ioi 0 := fun r hr => lt_of_le_of_lt ha hr.1
  have hsub2 : Ioo a m ⊆ Ioi 0 := fun r hr => lt_of_le_of_lt ha hr.1
  apply le_antisymm
  · calc _ ≤ ∫⁻ r in Ioi 0, (Ioc a m).indicator (fun r => ENNReal.ofReal r) r :=
          setLIntegral_mono' measurableSet_Ioi hle
      _ = ∫⁻ r in Ioc a m, ENNReal.ofReal r := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub1]
      _ = _ := lintegral_Ioc_ofReal_id ha hm0
  · calc _ = ∫⁻ r in Ioc a m, ENNReal.ofReal r := (lintegral_Ioc_ofReal_id ha hm0).symm
      _ = ∫⁻ r in Ioo a m, ENNReal.ofReal r := setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ = ∫⁻ r in Ioi 0, (Ioo a m).indicator (fun r => ENNReal.ofReal r) r := by
          rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.mpr hsub2]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi hge

/-! ### Sets described in polar coordinates -/

lemma integral_Ioo_eq_Ico_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    ∫ θ in Ioo (-π) π, f θ = ∫ θ in Ico 0 (2 * π), f θ := by
  rw [setIntegral_Ico_eq_intervalIntegral _ (by positivity), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have := hf.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

lemma hexR_periodic : Function.Periodic hexR (2 * π) := by
  intro θ; unfold hexR; rw [foldAngle_add_two_pi]

lemma hexR_le (θ : ℝ) : hexR θ ≤ 2 / Real.sqrt 3 := by
  unfold hexR
  have h := cos_foldAngle_ge θ
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [div_le_div_iff₀ (cos_foldAngle_pos θ) h3]
  linarith

lemma hexR_ge_one (θ : ℝ) : 1 ≤ hexR θ := by
  unfold hexR
  rw [le_div_iff₀ (cos_foldAngle_pos θ), one_mul]
  exact Real.cos_le_one _

/-- **Areas in polar coordinates.** If `S` is described in polar coordinates by
`a < r ≤ h(θ), r < R(θ)`, its area is `∫₀^{2π} ½ (min(R(θ), h(θ))² − a²)₊ dθ`. -/
lemma volume_polar_set {a : ℝ} (ha : 0 ≤ a) {R : ℝ → ℝ≥0∞} (hR : Measurable R)
    (hRper : Function.Periodic R (2 * π)) {S : Set ℂ} (hS : MeasurableSet S)
    (hmem : ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      ((r : ℂ) * dir θ ∈ S ↔ a < r ∧ r ≤ hexR θ ∧ ENNReal.ofReal r < R θ)) :
    volume S = ENNReal.ofReal
      (∫ θ in Ico 0 (2 * π), max ((min (R θ) (ENNReal.ofReal (hexR θ))).toReal ^ 2 - a ^ 2) 0 / 2) := by
  set F : ℝ → ℝ := fun θ => max ((min (R θ) (ENNReal.ofReal (hexR θ))).toReal ^ 2 - a ^ 2) 0 / 2
    with hF
  have hFmeas : Measurable F := by
    have h1 : Measurable fun θ => (min (R θ) (ENNReal.ofReal (hexR θ))).toReal :=
      ENNReal.measurable_toReal.comp (hR.min (ENNReal.measurable_ofReal.comp measurable_hexR))
    exact (((h1.pow_const 2).sub_const _).max measurable_const).div_const 2
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ => div_nonneg (le_max_right _ _) (by norm_num)
  have hFle : ∀ θ, F θ ≤ 1 := by
    intro θ
    have hh := hexR_le θ
    have hh0 : 0 < hexR θ := hexR_pos θ
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < Real.sqrt 3 := by positivity
    have hhsq : hexR θ ^ 2 ≤ 4 / 3 := by
      have : hexR θ * Real.sqrt 3 ≤ 2 := by rwa [le_div_iff₀ h3p] at hh
      nlinarith
    have hm : (min (R θ) (ENNReal.ofReal (hexR θ))).toReal ≤ hexR θ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right (R θ) (ENNReal.ofReal (hexR θ)))
      rwa [ENNReal.toReal_ofReal hh0.le] at this
    have hm0 : 0 ≤ (min (R θ) (ENNReal.ofReal (hexR θ))).toReal := ENNReal.toReal_nonneg
    simp only [hF]
    have : max ((min (R θ) (ENNReal.ofReal (hexR θ))).toReal ^ 2 - a ^ 2) 0 ≤ 2 :=
      max_le (by nlinarith) (by norm_num)
    linarith
  have hFint : IntegrableOn F (Ioo (-π) π) :=
    Measure.integrableOn_of_bounded (M := 1) measure_Ioo_lt_top.ne hFmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 θ)]; exact hFle θ)
  have hFper : Function.Periodic F (2 * π) := by
    intro θ; simp only [hF, hRper θ, hexR_periodic θ]
  -- polar coordinates
  rw [← lintegral_indicator_one hS, lintegral_polar (measurable_one.indicator hS)]
  have hinner : ∀ θ, ∫⁻ r in Ioi 0, ENNReal.ofReal r * S.indicator 1 ((r : ℂ) * dir θ)
      = ENNReal.ofReal (F θ) := by
    intro θ
    rw [← lintegral_annulus ha (hexR_pos θ) (R θ)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    refine Filter.Eventually.of_forall fun r hr => ?_
    congr 1
    by_cases hc : a < r ∧ r ≤ hexR θ ∧ ENNReal.ofReal r < R θ
    · rw [if_pos hc, indicator_of_mem ((hmem r hr θ).mpr hc), Pi.one_apply]
    · rw [if_neg hc, indicator_of_not_mem (fun h => hc ((hmem r hr θ).mp h))]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hFint
    (Filter.Eventually.of_forall fun θ => hF0 θ), integral_Ioo_eq_Ico_of_periodic hFper]

/-! ### The sets `W_v` -/

/-- `W_v`: the points that are closer to `0` than to every point of `v + Λ`. -/
def Wset (v : ℂ) : Set ℂ := {y | ∀ m n : ℤ, ‖y‖ < ‖y - (v + latticePt m n)‖}

lemma measurableSet_Wset (v : ℂ) : MeasurableSet (Wset v) := by
  have h : Wset v = ⋂ (m : ℤ) (n : ℤ), {y : ℂ | ‖y‖ < ‖y - (v + latticePt m n)‖} := by
    ext y; simp [Wset]
  rw [h]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
    measurableSet_lt (by fun_prop) (by fun_prop)

lemma mem_Wset_iff (v y : ℂ) : y ∈ Wset v ↔ ‖y‖ < torusDist y v := by
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := exists_torusDist_eq y v
    rw [hmn]
    have := h m n
    rwa [show y - (v + latticePt m n) = y - v - latticePt m n by ring] at this
  · intro h m n
    calc ‖y‖ < torusDist y v := h
      _ ≤ ‖y - v - latticePt m n‖ := torusDist_le y v m n
      _ = ‖y - (v + latticePt m n)‖ := by congr 1; ring

lemma inner2_le_norm (θ : ℝ) (c : ℂ) : inner2 (dir θ) c ≤ ‖c‖ := by
  unfold inner2
  rw [dir_re, dir_im]
  have h := norm_sq_eq c
  have hcs : (Real.cos θ * c.re + Real.sin θ * c.im) ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (Real.cos θ * c.im - Real.sin θ * c.re), Real.cos_sq_add_sin_sq θ]
  exact abs_le_of_sq_le_sq' hcs (norm_nonneg c) |>.2

/-- One term of the infimum: `‖r u_θ‖ < ‖r u_θ − c‖ ⟺ r < ‖c‖²/(2⟨u_θ, c⟩)` (for `c ≠ 0`). -/
lemma lt_norm_sub_iff_rhoTerm {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * dir θ‖ < ‖(r : ℂ) * dir θ - c‖ ↔ ENNReal.ofReal r < rhoTerm c θ := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hN : Complex.normSq c = ‖c‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  have key : ‖(r : ℂ) * dir θ‖ < ‖(r : ℂ) * dir θ - c‖ ↔ 2 * r * inner2 (dir θ) c < ‖c‖ ^ 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, norm_sq_eq c]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      dir_re, dir_im, inner2]
    constructor <;> intro h <;> nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [key]
  unfold rhoTerm
  split_ifs with hI
  · rw [hN, ENNReal.ofReal_lt_ofReal_iff (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · push_neg at hI
    simp only [ENNReal.ofReal_lt_top, iff_true]
    have : 2 * r * inner2 (dir θ) c ≤ 0 := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) (neg_nonneg.mpr hI)
      linarith
    nlinarith

lemma rhoTerm_ge_half_norm {c : ℂ} (θ : ℝ) : ENNReal.ofReal (‖c‖ / 2) ≤ rhoTerm c θ := by
  unfold rhoTerm
  split_ifs with hI
  · apply ENNReal.ofReal_le_ofReal
    have hle := inner2_le_norm θ c
    have hcn : 0 < ‖c‖ := lt_of_lt_of_le hI hle
    rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by positivity)]
    nlinarith
  · exact le_top

/-- **Lemma 4.3(b).** For `v ∉ Λ` and `r ≥ 0`: `r u_θ ∈ W_v ⟺ r < ρ_v(θ)`. -/
lemma mem_Wset_polar {v : ℂ} (hv : ∀ m n : ℤ, v + latticePt m n ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) : (r : ℂ) * dir θ ∈ Wset v ↔ ENNReal.ofReal r < rho v θ := by
  have hterm : ∀ m n : ℤ, (‖(r : ℂ) * dir θ‖ < ‖(r : ℂ) * dir θ - (v + latticePt m n)‖ ↔
      ENNReal.ofReal r < rhoTerm (v + latticePt m n) θ) :=
    fun m n => lt_norm_sub_iff_rhoTerm (hv m n) hr θ
  simp only [Wset, Set.mem_setOf_eq, hterm]
  constructor
  · intro h
    -- only finitely many terms are below `r + 1`
    set B : ℕ := ⌈‖v‖ + 2 * r + 2⌉₊ with hB
    set box : Finset (ℤ × ℤ) := Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B
    have hfar : ∀ p : ℤ × ℤ, p ∉ box → ENNReal.ofReal (r + 1) ≤ rhoTerm (v + latticePt p.1 p.2) θ := by
      intro p hp
      have hout : ¬ ((-(B : ℤ) ≤ p.1 ∧ p.1 ≤ B) ∧ (-(B : ℤ) ≤ p.2 ∧ p.2 ≤ B)) := by
        intro hh; apply hp
        simp only [box, Finset.mem_product, Finset.mem_Icc]; exact hh
      have h1 := norm_latticePt_ge_of_outside p.1 p.2 B hout
      have hBv : ‖v‖ + 2 * r + 2 ≤ (B : ℝ) := Nat.le_ceil _
      have hl : (B : ℝ) + 1 ≤ ‖latticePt p.1 p.2‖ := by
        have h0 : 0 ≤ (B : ℝ) + 1 := by positivity
        nlinarith [norm_nonneg (latticePt p.1 p.2)]
      have hc : 2 * (r + 1) ≤ ‖v + latticePt p.1 p.2‖ := by
        have := norm_sub_norm_le (latticePt p.1 p.2) (-v)
        rw [sub_neg_eq_add, add_comm, norm_neg] at this
        linarith
      calc ENNReal.ofReal (r + 1) ≤ ENNReal.ofReal (‖v + latticePt p.1 p.2‖ / 2) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ rhoTerm (v + latticePt p.1 p.2) θ := rhoTerm_ge_half_norm θ
    have hlt1 : ENNReal.ofReal r < box.inf fun p => rhoTerm (v + latticePt p.1 p.2) θ :=
      (Finset.lt_inf_iff ENNReal.ofReal_lt_top).mpr fun p _ => h p.1 p.2
    have hlt2 : ENNReal.ofReal r < ENNReal.ofReal (r + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    calc ENNReal.ofReal r < min (box.inf fun p => rhoTerm (v + latticePt p.1 p.2) θ)
          (ENNReal.ofReal (r + 1)) := lt_min hlt1 hlt2
      _ ≤ rho v θ := by
        unfold rho
        refine le_iInf fun p => ?_
        by_cases hp : p ∈ box
        · exact (min_le_left _ _).trans (Finset.inf_le hp)
        · exact (min_le_right _ _).trans (hfar p hp)
  · intro h m n
    exact lt_of_lt_of_le h (iInf_le (fun p : ℤ × ℤ => rhoTerm (v + latticePt p.1 p.2) θ) (m, n))

lemma rho_periodic (v : ℂ) : Function.Periodic (rho v) (2 * π) := by
  intro θ; unfold rho rhoTerm; simp only [dir_add_two_pi]

/-! ### The area of the hexagon and of a hole -/

lemma hexR_sub_ofReal (θ : ℝ) :
    (min ⊤ (ENNReal.ofReal (hexR θ))).toReal = hexR θ := by
  rw [min_eq_right le_top, ENNReal.toReal_ofReal (hexR_pos θ).le]

/-- **The area of the hexagon:** `|V| = 2√3`. -/
lemma volume_vor_zero : volume (vor 0) = ENNReal.ofReal (2 * Real.sqrt 3) := by
  have h := volume_polar_set (a := 0) le_rfl (R := fun _ => ⊤) measurable_const (fun _ => rfl)
    (measurableSet_vor 0) (fun r hr θ => by
      rw [mem_vor_zero_polar' hr.le]
      simp only [ENNReal.ofReal_lt_top, and_true]
      exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩)
  rw [h, ← integral_halfHexSq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ico
  intro θ _
  simp only [hexR_sub_ofReal]
  rw [max_eq_left (by nlinarith [hexR_pos θ])]
  ring

/-- **The area of a hole** (Lemma 2.6): `|{y ∈ V : ‖y‖ > 1}| = 2√3 − π`. -/
lemma volume_hole_zero : volume (vor 0 ∩ {y | 1 < ‖y‖}) = ENNReal.ofReal holeArea := by
  have h := volume_polar_set (a := 1) zero_le_one (R := fun _ => ⊤) measurable_const (fun _ => rfl)
    ((measurableSet_vor 0).inter (measurableSet_lt measurable_const measurable_norm))
    (fun r hr θ => by
      rw [Set.mem_inter_iff, mem_vor_zero_polar' hr.le, Set.mem_setOf_eq,
        norm_ofReal_mul_dir hr.le]
      simp only [ENNReal.ofReal_lt_top, and_true]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  rw [h, ← integral_halfTanSq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ico
  intro θ _
  simp only [hexR_sub_ofReal, one_pow]
  rw [max_eq_left (by nlinarith [hexR_ge_one θ]), hexR_sq_sub_one]

end FourteenCover
