/-
# Averaging over rotations and the criterion (Section 7 of the paper)

* `Abar r = (2π)⁻¹ ∫ f(r e^{iα}) dα`, `Obar v w = (2π)⁻¹ ∫ Ω(e^{iα} v, e^{iα} w) dα`;
* `KeyIneq`: the key inequality (Proposition 8.1) in the form used by the criterion: for every
  triangle `PQS` with distinct vertices and sides `< 52`,
  `2 (A(|PQ|) + A(|QS|) + A(|PS|)) − (Ω̄_P + Ω̄_Q + Ω̄_S) ≤ t* = 0.1240464`;
* `final_ineq`: `P₀ − (13/6) t* > c₁₄`;
* `rigidCover_of_key` (Proposition 7.6, Theorem 1.1 from the key inequality): at most 14 distinct
  points with mutual distances `< 52` are covered by a rigid motion of the hexagonal packing.

Everything in this file is proved (no `sorry`); the key inequality is a hypothesis.
-/
import FourteenCover.PairBound
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Real.Cardinality

noncomputable section

open MeasureTheory Set Finset
open scoped Real

namespace FourteenCover

/-! ### Rigid covers -/

/-- A rigid motion of the hexagonal packing covers the points `p k`: there are an angle `α` and a
vector `c` such that every `p k` lies at distance at most `1` from `c + e^{iα} Λ`. -/
def RigidCover {n : ℕ} (p : Fin n → ℂ) : Prop :=
  ∃ (α : ℝ) (c : ℂ), ∀ k, ∃ m l : ℤ, ‖p k - (c + rot α (latticePt m l))‖ ≤ 1

/-- If no rigid motion covers the points, then for every angle `α` the holes of the rotated points
`e^{iα} p_k` cover the torus. -/
lemma holes_cover_of_not_rigidCover {n : ℕ} (p : Fin n → ℂ) (h : ¬ RigidCover p) (α : ℝ) :
    ∀ c : ℂ, ∃ k, 1 < torusDist (rot α (p k)) c := by
  intro c
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨-α, rot (-α) c, fun k => ?_⟩
  obtain ⟨m, l, hml⟩ := (covered_iff (rot α (p k)) c).mpr (hc k)
  refine ⟨m, l, ?_⟩
  calc ‖p k - (rot (-α) c + rot (-α) (latticePt m l))‖
      = ‖rot (-α) (rot α (p k) - (c + latticePt m l))‖ := by
        rw [rot_sub, rot_add, rot_neg_rot]
    _ = ‖rot α (p k) - (c + latticePt m l)‖ := norm_rot _ _
    _ ≤ 1 := hml

/-! ### Rotation averages -/

/-- `A(r)`: the average of `f` over the circle of radius `r`. -/
def Abar (r : ℝ) : ℝ := avgRot ffun r

/-- `Ω̄(v, w)`: the average of the overlap over the rotations. -/
def Obar (v w : ℂ) : ℝ := (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π), Omega (rot α v) (rot α w)

lemma intervalIntegrable_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext x
  simp [Finset.sum_apply]

lemma measurable_rot_pair (v w : ℂ) : Measurable fun α : ℝ => (rot α v, rot α w) :=
  ((continuous_rot v).prod_mk (continuous_rot w)).measurable

lemma intervalIntegrable_f2_rot (v w : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun α => f2fun (rot α v) (rot α w)) volume a b := by
  rw [intervalIntegrable_iff]
  have hm : Measurable fun α => f2fun (rot α v) (rot α w) := by
    have h := measurable_f2fun_uncurry.comp (measurable_rot_pair v w)
    simpa only [Function.comp_def] using h
  refine Measure.integrableOn_of_bounded (M := P0) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun α => by
    rw [Real.norm_eq_abs]; exact abs_f2fun_le _ _

lemma intervalIntegrable_Omega_rot (v w : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun α => Omega (rot α v) (rot α w)) volume a b := by
  rw [intervalIntegrable_iff]
  have hm : Measurable fun α => Omega (rot α v) (rot α w) := by
    have h := measurable_Omega_uncurry.comp (measurable_rot_pair v w)
    simpa only [Function.comp_def] using h
  refine Measure.integrableOn_of_bounded (M := 2 * P0) measure_Ioc_lt_top.ne
    hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun α => by
    rw [Real.norm_eq_abs]; exact abs_Omega_le _ _

lemma intervalIntegrable_f_rot (v : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun α => ffun (rot α v)) volume a b :=
  intervalIntegrable_comp_rot measurable_ffun abs_ffun_le v a b

/-- `(2π)⁻¹ ∫ f₂(e^{iα} v, e^{iα} w) dα = A(|v|) + A(|w|) − Ω̄(v, w)`. -/
lemma integral_f2_rot (v w : ℂ) :
    ∫ α in (0 : ℝ)..(2 * π), f2fun (rot α v) (rot α w)
      = 2 * π * (Abar ‖v‖ + Abar ‖w‖ - Obar v w) := by
  have hpt : (fun α => f2fun (rot α v) (rot α w)) =
      fun α => ffun (rot α v) + ffun (rot α w) - Omega (rot α v) (rot α w) := by
    funext α; unfold Omega; ring
  rw [hpt, intervalIntegral.integral_sub ((intervalIntegrable_f_rot v _ _).add
      (intervalIntegrable_f_rot w _ _)) (intervalIntegrable_Omega_rot v w _ _),
    intervalIntegral.integral_add (intervalIntegrable_f_rot v _ _) (intervalIntegrable_f_rot w _ _),
    integral_rot, integral_rot]
  unfold Obar Abar
  have : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ### Sums over ordered triples of distinct indices -/

section Triples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `g k i l` over the ordered triples of pairwise distinct indices. -/
def S3 (g : ι → ι → ι → ℝ) : ℝ :=
  ∑ k, ∑ i, ∑ l, if i ≠ k ∧ l ≠ k ∧ l ≠ i then g k i l else 0

lemma S3_eq_erase (g : ι → ι → ι → ℝ) :
    S3 g = ∑ k, ∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i, g k i l := by
  unfold S3
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_erase_add _ _ (mem_univ k)]
  have hk : ∑ l, (if k ≠ k ∧ l ≠ k ∧ l ≠ k then g k k l else 0) = 0 := by simp
  rw [hk, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l
  simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_erase]
  tauto

lemma S3_swap12 (g : ι → ι → ι → ℝ) : S3 (fun k i l => g i k l) = S3 g := by
  unfold S3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (i ≠ k ∧ l ≠ k ∧ l ≠ i) ↔ (k ≠ i ∧ l ≠ i ∧ l ≠ k) := by tauto
  simp only [this]

lemma S3_swap23 (g : ι → ι → ι → ℝ) : S3 (fun k i l => g k l i) = S3 g := by
  unfold S3
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  have : (l ≠ k ∧ i ≠ k ∧ i ≠ l) ↔ (i ≠ k ∧ l ≠ k ∧ l ≠ i) := by tauto
  simp only [this]

lemma S3_add (g h : ι → ι → ι → ℝ) : S3 (fun k i l => g k i l + h k i l) = S3 g + S3 h := by
  unfold S3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma S3_smul (c : ℝ) (g : ι → ι → ι → ℝ) : S3 (fun k i l => c * g k i l) = c * S3 g := by
  unfold S3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma S3_mono {g h : ι → ι → ι → ℝ} (hgh : ∀ k i l, i ≠ k → l ≠ k → l ≠ i → g k i l ≤ h k i l) :
    S3 g ≤ S3 h := by
  unfold S3
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
  split_ifs with hc
  · exact hgh k i l hc.1 hc.2.1 hc.2.2
  · exact le_rfl

lemma S3_const (c : ℝ) :
    S3 (fun (_ _ _ : ι) => c) = (Fintype.card ι) * ((Fintype.card ι : ℝ) - 1) *
      ((Fintype.card ι : ℝ) - 2) * c := by
  rw [S3_eq_erase]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h2 : ∀ k : ι, ∀ i ∈ univ.erase k,
      ∑ l ∈ (univ.erase k).erase i, c = ((Fintype.card ι : ℝ) - 2) * c := by
    intro k i hi
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Finset.card_erase_of_mem (mem_univ k), Finset.card_univ]
    have : 2 ≤ Fintype.card ι := by
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have := Finset.card_le_univ ({i, k} : Finset ι)
      rw [Finset.card_pair hik] at this
      exact this
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι - 1), Nat.cast_sub hN]
    push_cast
    ring
  have h1 : ∀ k : ι, ∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i, c =
      ((Fintype.card ι : ℝ) - 1) * (((Fintype.card ι : ℝ) - 2) * c) := by
    intro k
    rw [Finset.sum_congr rfl (h2 k), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Nat.cast_sub hN]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

end Triples

/-! ### The key inequality and the final numerical inequality -/

/-- `t* = 0.1240464`. -/
def tstar : ℝ := 0.1240464

/-- **The key inequality** (Proposition 8.1 of the paper, in the form used by the criterion). -/
def KeyIneq : Prop :=
  ∀ P Q S : ℂ, P ≠ Q → Q ≠ S → P ≠ S → ‖Q - P‖ < 52 → ‖S - Q‖ < 52 → ‖S - P‖ < 52 →
    2 * (Abar ‖Q - P‖ + Abar ‖S - Q‖ + Abar ‖S - P‖)
      - (Obar (Q - P) (S - P) + Obar (P - Q) (S - Q) + Obar (P - S) (Q - S)) ≤ tstar

lemma sqrt3_lt' : Real.sqrt 3 < 1.7320508075688773 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- **The final numerical inequality:** `P₀ − (13/6) t* > c₁₄`. -/
theorem final_ineq : cn 14 < P0 - 13 / 6 * tstar := by
  have hpi := Real.pi_gt_d20
  have h3 := sqrt3_lt'
  unfold cn P0 tstar sumPriceN sumWN
  push_cast
  nlinarith

lemma cn_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : cn m ≤ cn n := by
  unfold cn
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have : 2 * Real.sqrt 3 / n ≤ 2 * Real.sqrt 3 / m :=
    div_le_div_of_nonneg_left (by positivity) hm' hmn'
  linarith

lemma cn_neg_of_le_two {n : ℕ} (hn : 0 < n) (h2 : n ≤ 2) : cn n < 0 := by
  have := cn_mono hn h2
  have h2v : cn 2 < 0 := by
    unfold cn
    have h3 := sqrt3_lt'
    have hpi := Real.pi_gt_d6
    push_cast
    nlinarith
  linarith

/-! ### The averaged inequality and the criterion -/

lemma loss_nonneg {n : ℕ} (q : Fin n → ℂ) (k : Fin n) : 0 ≤ loss q k := ENNReal.toReal_nonneg

/-- **Averaging over rotations.** If `n ≥ 3` pairwise distinct points are covered by no rigid
motion of the packing, then `n cₙ ≥ n P₀ − (2(n−2))⁻¹ S₃(A(|p_i − p_k|) + A(|p_l − p_k|) − Ω̄)`. -/
theorem averaged_pair {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℂ) (hp : Function.Injective p)
    (hno : ¬ RigidCover p) :
    n * P0 - S3 (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖ - Obar (p i - p k) (p l - p k))
      / (2 * ((n : ℝ) - 2)) ≤ n * cn n := by
  have hD : 0 < 2 * ((n : ℝ) - 2) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set D := 2 * ((n : ℝ) - 2) with hDdef
  -- the integrand: the double sum of f₂ over ordered pairs, summed over k
  set SF : ℝ → ℝ := fun α => ∑ k, ∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i,
    f2fun (rot α (p i - p k)) (rot α (p l - p k)) with hSF
  have hpt : ∀ α, α ∉ excAngles p → n * P0 - SF α / D ≤ n * cn n := by
    intro α hα
    have hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (rot α (p j)) (rot α (p k)) :=
      fun j k hjk hcg => hα ⟨j, k, hjk, hcg⟩
    have hcov := holes_cover_of_not_rigidCover p hno α
    have hsum := loss_identity (fun k => rot α (p k)) hnc hcov
    have hk : ∀ k, P0 - (∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i,
        f2fun (rot α (p i) - rot α (p k)) (rot α (p l) - rot α (p k))) / D
        ≤ loss (fun k => rot α (p k)) k :=
      fun k => loss_ge_pair (q := fun k => rot α (p k)) hnc hcov hn k
    have hsk : ∑ k, (P0 - (∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i,
        f2fun (rot α (p i) - rot α (p k)) (rot α (p l) - rot α (p k))) / D)
        ≤ ∑ k, loss (fun k => rot α (p k)) k := Finset.sum_le_sum fun k _ => hk k
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div] at hsk
    simp only [hSF, rot_sub]
    exact hsk
  -- integrability
  have hSFint : IntervalIntegrable SF volume 0 (2 * π) := by
    simp only [hSF]
    refine intervalIntegrable_sum' _ fun k _ => intervalIntegrable_sum' _ fun i _ =>
      intervalIntegrable_sum' _ fun l _ => intervalIntegrable_f2_rot _ _ _ _
  have hint : ∫ α in (0 : ℝ)..(2 * π), (n * P0 - SF α / D) ≤ ∫ α in (0 : ℝ)..(2 * π), (n * cn n) := by
    apply intervalIntegral.integral_mono_ae_restrict (by positivity)
      (intervalIntegrable_const.sub (hSFint.div_const D)) intervalIntegrable_const
    filter_upwards [ae_restrict_of_ae (ae_not_mem_excAngles p hp)] with α hα
    exact hpt α hα
  have hSFval : ∫ α in (0 : ℝ)..(2 * π), SF α = 2 * π *
      S3 (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖ - Obar (p i - p k) (p l - p k)) := by
    rw [S3_eq_erase]
    simp only [hSF]
    rw [intervalIntegral.integral_finset_sum fun k _ => intervalIntegrable_sum' _ fun i _ =>
      intervalIntegrable_sum' _ fun l _ => intervalIntegrable_f2_rot _ _ _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finset_sum fun i _ => intervalIntegrable_sum' _ fun l _ =>
      intervalIntegrable_f2_rot _ _ _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun l _ => intervalIntegrable_f2_rot _ _ _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact integral_f2_rot _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hSFint.div_const D),
    intervalIntegral.integral_const, intervalIntegral.integral_const, intervalIntegral.integral_div,
    hSFval] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  have h2pi : 0 < 2 * π := by positivity
  have key : 2 * π * (n * P0 - S3 (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖
      - Obar (p i - p k) (p l - p k)) / D) ≤ 2 * π * (n * cn n) := by
    have : 2 * π * S3 (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖
        - Obar (p i - p k) (p l - p k)) / D = 2 * π * (S3 (fun k i l => Abar ‖p i - p k‖
        + Abar ‖p l - p k‖ - Obar (p i - p k) (p l - p k)) / D) := by ring
    rw [mul_sub, ← this]
    linarith
  exact le_of_mul_le_mul_left key h2pi

/-- **The criterion (Proposition 7.6)**: the key inequality implies Theorem 1.1 for pairwise
distinct points. -/
theorem rigidCover_of_key_injective (hkey : KeyIneq) {n : ℕ} (hn14 : n ≤ 14) (p : Fin n → ℂ)
    (hp : Function.Injective p) (hdiam : ∀ i j, ‖p i - p j‖ < 52) : RigidCover p := by
  by_contra hno
  rcases Nat.lt_or_ge n 3 with hn | hn
  · -- at most two points: the holes cannot cover the torus
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact hno ⟨0, 0, fun k => k.elim0⟩
    · obtain ⟨α, hα⟩ : ∃ α, α ∉ excAngles p := by
        by_contra h
        push_neg at h
        exact Cardinal.not_countable_real ((excAngles_countable p hp).mono fun α _ => h α)
      have hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (rot α (p j)) (rot α (p k)) :=
        fun j k hjk hcg => hα ⟨j, k, hjk, hcg⟩
      have hsum := loss_identity (fun k => rot α (p k)) hnc (holes_cover_of_not_rigidCover p hno α)
      have hnn : 0 ≤ ∑ k, loss (fun k => rot α (p k)) k :=
        Finset.sum_nonneg fun k _ => loss_nonneg _ k
      have hneg := cn_neg_of_le_two h0 (by omega)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
      nlinarith
  · have hav := averaged_pair hn p hp hno
    -- the key inequality summed over ordered triples
    set Ad : Fin n → Fin n → ℝ := fun k i => Abar ‖p i - p k‖ with hAd
    set T : Fin n → Fin n → Fin n → ℝ := fun k i l => Obar (p i - p k) (p l - p k) with hT
    have hkey3 : S3 (fun k i l => 2 * (Ad k i + Ad i l + Ad k l) - (T k i l + T i k l + T l k i))
        ≤ S3 (fun (_ _ _ : Fin n) => tstar) := by
      apply S3_mono
      intro k i l hik hlk hli
      have h := hkey (p k) (p i) (p l) (fun h => hik (hp h).symm) (fun h => hli (hp h).symm)
        (fun h => hlk (hp h).symm) (hdiam i k) (hdiam l i) (hdiam l k)
      simp only [hAd, hT]
      have e1 : ‖p l - p i‖ = ‖p l - p i‖ := rfl
      exact h
    -- symmetries of the sums over ordered triples
    have sA2 : S3 (fun k i l => Ad k l) = S3 (fun k i l => Ad k i) :=
      S3_swap23 (fun k i l => Ad k i)
    have sA1 : S3 (fun k i l => Ad i l) = S3 (fun k i l => Ad k i) :=
      (S3_swap12 (fun k i l => Ad k l)).trans sA2
    have sT1 : S3 (fun k i l => T i k l) = S3 T := S3_swap12 T
    have sT2 : S3 (fun k i l => T l k i) = S3 T :=
      (S3_swap23 (fun k i l => T i k l)).trans sT1
    have hexp : S3 (fun k i l => 2 * (Ad k i + Ad i l + Ad k l) - (T k i l + T i k l + T l k i))
        = 6 * S3 (fun k i l => Ad k i) - 3 * S3 T := by
      have : (fun k i l => 2 * (Ad k i + Ad i l + Ad k l) - (T k i l + T i k l + T l k i)) =
          fun k i l => (2 * Ad k i + (2 * Ad i l + (2 * Ad k l + ((-1) * T k i l +
            ((-1) * T i k l + (-1) * T l k i))))) := by
        funext k i l; ring
      rw [this, S3_add, S3_add, S3_add, S3_add, S3_add, S3_smul, S3_smul, S3_smul, S3_smul,
        S3_smul, S3_smul, sA1, sA2, sT1, sT2]
      ring
    have hF : S3 (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖ - Obar (p i - p k) (p l - p k))
        = 2 * S3 (fun k i l => Ad k i) - S3 T := by
      have : (fun k i l => Abar ‖p i - p k‖ + Abar ‖p l - p k‖ - Obar (p i - p k) (p l - p k)) =
          fun k i l => Ad k i + (Ad k l + (-1) * T k i l) := by
        funext k i l; simp only [hAd, hT]; ring
      rw [this, S3_add, S3_add, S3_smul, sA2]
      ring
    rw [hexp, S3_const, Fintype.card_fin] at hkey3
    rw [hF] at hav
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : 0 < 2 * ((n : ℝ) - 2) := by linarith
    -- n cₙ ≥ n P₀ − n (n − 1) t*/6
    have hbound : (2 * S3 (fun k i l => Ad k i) - S3 T) / (2 * ((n : ℝ) - 2))
        ≤ n * ((n : ℝ) - 1) * tstar / 6 := by
      rw [div_le_iff₀ hD]
      nlinarith
    have hcn : P0 - ((n : ℝ) - 1) * tstar / 6 ≤ cn n := by
      have hn0 : (0 : ℝ) < n := by linarith
      have : n * (P0 - ((n : ℝ) - 1) * tstar / 6) ≤ n * cn n := by nlinarith
      exact le_of_mul_le_mul_left this hn0
    have ht : 0 ≤ tstar := by unfold tstar; norm_num
    have hn14' : (n : ℝ) ≤ 14 := by exact_mod_cast hn14
    have h1 : P0 - 13 / 6 * tstar ≤ P0 - ((n : ℝ) - 1) * tstar / 6 := by nlinarith
    have h2 := cn_mono (by omega : 0 < n) hn14
    have h3 := final_ineq
    linarith

end FourteenCover
