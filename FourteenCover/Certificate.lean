/-
# The certificate (Section 8.1 of the paper)

* the price `ϖ(θ) = ϖ_b` when the fold angle `φ(θ)` lies in the bin `[bπ/720, (b+1)π/720)`,
  `ϖ_b = priceTab[b] / 2⁴⁰` (`b = 0, …, 119`; the last bin is closed);
* the test points `yPt i = 0.035 (i₁ + i₂/2, (√3/2) i₂)` with weights `wY i = W / 2⁴⁰`,
  `i = 0, …, 887` (`testData`);
* `P₀ = (π/60) Σ_b ϖ_b + Σ_i wY i`.

Proved here: `integral_price : ∫₀^{2π} ϖ = (π/60) Σ_b ϖ_b`, `sum_wY`, and bounds on the prices.
-/
import FCComp.CertData
import FourteenCover.FoldInt
import FourteenCover.RegBasic

noncomputable section

open Set MeasureTheory
open scoped Real

namespace FourteenCover

/-- The width `π/720` of a bin of the fold angle (a quarter of a degree). -/
def binW : ℝ := π / 720

lemma binW_pos : 0 < binW := by unfold binW; positivity

/-- The bin of a fold angle `φ ∈ [0, π/6]`. -/
def binIdx (φ : ℝ) : ℕ := min 119 ⌊φ / binW⌋₊

/-- The price of the bin `b`. -/
@[irreducible] def prB (b : ℕ) : ℝ := (priceTab.getD b 0 : ℝ) / 2 ^ 40

/-- **The price** `ϖ(θ)` of the direction `θ`. -/
def price (θ : ℝ) : ℝ := prB (binIdx (foldAngle θ))

/-- The index type of the test points. -/
abbrev TY : Type := Fin testData.length

/-- The test point of index `i`. -/
@[irreducible] def yPt (i : TY) : ℂ :=
  ⟨0.035 * (((testData.get i).1 : ℝ) + ((testData.get i).2.1 : ℝ) / 2),
    0.035 * (Real.sqrt 3 / 2) * ((testData.get i).2.1 : ℝ)⟩

/-- The weight of the test point of index `i`. -/
@[irreducible] def wY (i : TY) : ℝ := ((testData.get i).2.2 : ℝ) / 2 ^ 40

/-- The sum of the prices, scaled by `2⁴⁰`. -/
def sumPriceN : ℕ := 4345347233571

/-- The sum of the weights, scaled by `2⁴⁰`. -/
def sumWN : ℕ := 150534788808

/-- `P₀ = ∫₀^{2π} ϖ + Σ_y μ(y) = (π/60) Σ_b ϖ_b + Σ_y μ(y)`. -/
def P0 : ℝ := π / 60 * ((sumPriceN : ℝ) / 2 ^ 40) + (sumWN : ℝ) / 2 ^ 40

/-! ### Elementary facts -/

lemma prB_nonneg (b : ℕ) : 0 ≤ prB b := by unfold prB; positivity

lemma price_nonneg (θ : ℝ) : 0 ≤ price θ := prB_nonneg _

lemma wY_nonneg (i : TY) : 0 ≤ wY i := by unfold wY; positivity

set_option maxRecDepth 100000 in
lemma priceTab_mem_le : ∀ x ∈ priceTab, x ≤ 72700000000 := by decide

lemma priceTab_getD_le (b : ℕ) : priceTab.getD b 0 ≤ 72700000000 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : priceTab[b]? with
  | none => simp
  | some x => simpa using priceTab_mem_le x (List.mem_of_getElem? h)

/-- The prices are at most `0.0662`. -/
lemma prB_le (b : ℕ) : prB b ≤ 0.0662 := by
  unfold prB
  have h := priceTab_getD_le b
  have h' : (priceTab.getD b 0 : ℝ) ≤ 72700000000 := by exact_mod_cast h
  calc (priceTab.getD b 0 : ℝ) / 2 ^ 40 ≤ 72700000000 / 2 ^ 40 :=
        div_le_div_of_nonneg_right h' (by positivity)
    _ ≤ 0.0662 := by norm_num

lemma price_le (θ : ℝ) : price θ ≤ 0.0662 := prB_le _

lemma measurable_binIdx : Measurable binIdx := by
  unfold binIdx
  exact (measurable_const.min (Nat.measurable_floor.comp (measurable_id.div_const _)))

lemma measurable_prB : Measurable prB := measurable_from_nat

lemma measurable_price : Measurable price :=
  measurable_prB.comp (measurable_binIdx.comp measurable_foldAngle)

lemma integrableOn_price : IntegrableOn price (Ico 0 (2 * π)) :=
  integrableOn_Ico_of_bounded measurable_price (M := 0.0662) fun θ => by
    rw [abs_of_nonneg (price_nonneg θ)]; exact price_le θ

/-! ### The integral of the price -/

lemma binIdx_eq {b : ℕ} (hb : b < 120) {φ : ℝ} (h1 : b * binW < φ) (h2 : φ < (b + 1) * binW) :
    binIdx φ = b := by
  unfold binIdx
  have hw := binW_pos
  have hf : ⌊φ / binW⌋₊ = b := by
    have hb0 : (0 : ℝ) ≤ b * binW := by positivity
    rw [Nat.floor_eq_iff (div_nonneg (by linarith) hw.le)]
    constructor
    · rw [le_div_iff₀ hw]; linarith
    · rw [div_lt_iff₀ hw]; linarith
  rw [hf]
  omega

lemma integral_bin {b : ℕ} (hb : b < 120) :
    ∫ φ in (b * binW)..((b + 1) * binW), prB (binIdx φ) = binW * prB b := by
  have hw := binW_pos
  have hle : (b : ℝ) * binW ≤ (b + 1) * binW := by nlinarith
  have hae : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∈ Ι ((b : ℝ) * binW) ((b + 1) * binW) →
      prB (binIdx φ) = prB b := by
    have hne : ∀ᵐ φ ∂(volume : Measure ℝ), φ ≠ (b + 1) * binW := by
      rw [ae_iff]
      have : {a : ℝ | ¬a ≠ (b + 1) * binW} = {(b + 1) * binW} := by ext; simp
      rw [this]
      exact measure_singleton _
    filter_upwards [hne] with φ hφ hmem
    rw [uIoc_of_le hle] at hmem
    rw [binIdx_eq hb hmem.1 (lt_of_le_of_ne hmem.2 hφ)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma intervalIntegrable_prB_binIdx (a c : ℝ) :
    IntervalIntegrable (fun φ => prB (binIdx φ)) volume a c := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 0.0662) measure_Ioc_lt_top.ne
    (measurable_prB.comp measurable_binIdx).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun φ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (prB_nonneg _)]; exact prB_le _

set_option maxRecDepth 100000 in
lemma sum_priceTab : ∑ b ∈ Finset.range 120, priceTab.getD b 0 = sumPriceN := by
  decide

/-- `∫₀^{π/6} ϖ_bin(φ) dφ = (π/720) Σ_b ϖ_b`. -/
lemma integral_prB_fold :
    ∫ φ in (0 : ℝ)..(π / 6), prB (binIdx φ) = binW * ((sumPriceN : ℝ) / 2 ^ 40) := by
  set a : ℕ → ℝ := fun m => m * binW with ha
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 120) (a := a)
    (f := fun φ => prB (binIdx φ)) (fun m _ => intervalIntegrable_prB_binIdx _ _)
  have h0 : a 0 = 0 := by simp [ha]
  have h120 : a 120 = π / 6 := by simp only [ha, binW]; push_cast; ring
  rw [h0, h120] at hsum
  rw [← hsum]
  have hpiece : ∀ m ∈ Finset.range 120, ∫ φ in a m..a (m + 1), prB (binIdx φ) = binW * prB m := by
    intro m hm
    have := integral_bin (Finset.mem_range.mp hm)
    simpa [ha] using this
  rw [Finset.sum_congr rfl hpiece, ← Finset.mul_sum]
  congr 1
  unfold prB
  rw [← Finset.sum_div]
  congr 1
  rw [← sum_priceTab]
  push_cast
  rfl

/-- **The integral of the price:** `∫₀^{2π} ϖ = (π/60) Σ_b ϖ_b`. -/
lemma integral_price : ∫ θ in Ico 0 (2 * π), price θ = π / 60 * ((sumPriceN : ℝ) / 2 ^ 40) := by
  rw [setIntegral_Ico_eq_intervalIntegral _ (by positivity)]
  have h := integral_foldAngle' (g := fun φ => prB (binIdx φ)) (intervalIntegrable_prB_binIdx _ _)
  simp only at h
  rw [show (fun θ => price θ) = fun θ => prB (binIdx (foldAngle θ)) from rfl, h, integral_prB_fold]
  unfold binW
  ring

/-! ### The weights -/

set_option maxRecDepth 100000 in
lemma sum_testData_W : (testData.map fun t => t.2.2).sum = sumWN := by decide

/-- `Σ_y μ(y) = sumWN / 2⁴⁰`. -/
lemma sum_wY : ∑ i, wY i = (sumWN : ℝ) / 2 ^ 40 := by
  have h := Fin.sum_univ_get' testData (fun t => ((t.2.2 : ℕ) : ℝ))
  have h2 : (testData.map fun t => ((t.2.2 : ℕ) : ℝ)).sum = (sumWN : ℝ) := by
    rw [← sum_testData_W, Nat.cast_list_sum, List.map_map]
    rfl
  unfold wY
  rw [← Finset.sum_div, ← h2, ← h]
  simp only [List.get_eq_getElem]


end FourteenCover
