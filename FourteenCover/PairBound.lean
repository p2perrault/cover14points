/-
# The polar formula and the pair bound (Sections 5 and 6 of the paper)

For `n` pairwise non-congruent points whose holes cover the torus:

* `loss_eq_integral` (Proposition 5.4, polar formula): `L_k = ∫₀^{2π} Φ(θ, R_k(θ)) dθ`, where
  `R_k(θ) = max_{j ≠ k} ρ_{q_j − q_k}(θ)`;
* `one_lt_Rk` (Lemma 5.5(b)): `R_k(θ) > 1` for every `θ`;
* `exists_covY` (Lemma 5.5(a)): every test point is covered by one of the other points;
* `loss_ge_pair` (Theorem 6.1, pair bound, with ordered pairs):
  `L_k ≥ P₀ − (2(n − 2))⁻¹ Σ_{i ≠ k} Σ_{l ≠ k, i} f₂(q_i − q_k, q_l − q_k)`.

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Functions

noncomputable section

open Set MeasureTheory Finset
open scoped Real ENNReal

namespace FourteenCover

lemma measurable_finset_sup {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable fun θ => s.sup fun i => f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact measurable_const
  | insert _ ih =>
    simp only [Finset.sup_insert]
    exact (hf _).sup ih

lemma PhiF_mono (θ : ℝ) {r r' : ℝ≥0∞} (h : r ≤ r') : PhiF θ r ≤ PhiF θ r' := by
  unfold PhiF
  have h1 : (min r (ENNReal.ofReal (hexR θ))).toReal ≤ (min r' (ENNReal.ofReal (hexR θ))).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
      (min_le_min_right _ h)
  have h0 : 0 ≤ (min r (ENNReal.ofReal (hexR θ))).toReal := ENNReal.toReal_nonneg
  have h2 : (min r (ENNReal.ofReal (hexR θ))).toReal ^ 2 ≤ (min r' (ENNReal.ofReal (hexR θ))).toReal ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have := max_le_max (by linarith : (min r (ENNReal.ofReal (hexR θ))).toReal ^ 2 - 1 ≤
    (min r' (ENNReal.ofReal (hexR θ))).toReal ^ 2 - 1) (le_refl (0 : ℝ))
  linarith

lemma PhiF_le_one (θ : ℝ) (r : ℝ≥0∞) : PhiF θ r ≤ 1 := by
  have := PhiF_le_halfTanSq θ r
  have := tan_foldAngle_sq_le θ
  linarith

section Configuration

variable {n : ℕ} (q : Fin n → ℂ)

/-- `R_k(θ) = max_{j ≠ k} ρ_{q_j − q_k}(θ)`. -/
def Rk (k : Fin n) (θ : ℝ) : ℝ≥0∞ := (univ.erase k).sup fun j => rho (q j - q k) θ

lemma measurable_Rk (k : Fin n) : Measurable (Rk q k) :=
  measurable_finset_sup _ fun j => measurable_rho (q j - q k)

lemma Rk_periodic (k : Fin n) : Function.Periodic (Rk q k) (2 * π) := by
  intro θ; simp only [Rk, rho_periodic _ θ]

variable {q}

lemma sub_not_mem_Lam (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k)) {j k : Fin n}
    (hjk : j ≠ k) (m n : ℤ) : q j - q k + latticePt m n ≠ 0 := by
  intro h
  apply hnc j k hjk
  refine ⟨-m, -n, ?_⟩
  rw [← latticePt_neg]
  linear_combination h

lemma not_congr_zero_sub (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k)) {j k : Fin n}
    (hjk : j ≠ k) : ¬ Congr 0 (q j - q k) := by
  rintro ⟨m, n, hmn⟩
  apply sub_not_mem_Lam hnc hjk m n
  linear_combination -hmn

/-- **Proposition 4.4 (polar formula).** `L_k = ∫₀^{2π} Φ(θ, R_k(θ)) dθ`. -/
theorem loss_eq_integral (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k)) (k : Fin n) :
    loss q k = ∫ θ in Ico 0 (2 * π), PhiF θ (Rk q k θ) := by
  set A : Set ℂ := holeSet (q k) \ cellSet q k with hA
  have hAmeas : MeasurableSet A := (measurableSet_holeSet _).diff (measurableSet_cellSet q k)
  have hAinv : ∀ g : Lam, (fun x => g +ᵥ x) ⁻¹' A = A := by
    intro g
    rw [hA, Set.preimage_diff, holeSet_invariant, cellSet_invariant]
  -- the translated set, in the fundamental domain `V`
  set S : Set ℂ := {y | y ∈ vor 0 ∧ 1 < ‖y‖ ∧
    ∃ j, j ≠ k ∧ ‖y‖ ≤ torusDist y (q j - q k)} with hS
  set P : Set ℂ := {y | y ∈ vor 0 ∧ 1 < ‖y‖ ∧ ∃ j, j ≠ k ∧ y ∈ Wset (q j - q k)} with hP
  have hstep1 : volume (vor 0 ∩ A) = volume S := by
    rw [inter_comm, (isAddFundamentalDomain_vor 0).measure_set_eq (isAddFundamentalDomain_vor (q k))
      hAmeas hAinv, ← measure_preimage_add_right volume (q k)]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, hA, Set.mem_diff, holeSet, cellSet,
      Set.mem_setOf_eq, hS]
    rw [mem_vor_sub, add_sub_cancel_right, torusDist_add_right, sub_self]
    simp only [torusDist_add_right]
    push_neg
    constructor
    · rintro ⟨⟨h1, j, hjk, hj⟩, hV⟩
      rw [torusDist_zero_of_mem_vor hV] at h1 hj
      exact ⟨hV, h1, j, hjk, hj⟩
    · rintro ⟨hV, h1, j, hjk, hj⟩
      rw [← torusDist_zero_of_mem_vor hV] at h1 hj
      exact ⟨⟨h1, j, hjk, hj⟩, hV⟩
  have hPS : P ⊆ S := by
    rintro y ⟨hV, h1, j, hj, hW⟩
    exact ⟨hV, h1, j, hj, ((mem_Wset_iff _ _).mp hW).le⟩
  set T : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ k), {y : ℂ | torusDist y 0 = torusDist y (q j - q k)}
    with hT
  have hTnull : volume T = 0 :=
    measure_iUnion_null fun j => measure_iUnion_null fun hj =>
      volume_ties 0 (q j - q k) (not_congr_zero_sub hnc hj)
  have hSPT : S ⊆ P ∪ T := by
    rintro y ⟨hV, h1, j, hj, hle⟩
    by_cases hlt : ‖y‖ < torusDist y (q j - q k)
    · exact Or.inl ⟨hV, h1, j, hj, (mem_Wset_iff _ _).mpr hlt⟩
    · right
      simp only [hT, Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨j, hj, ?_⟩
      rw [torusDist_zero_of_mem_vor hV]
      exact le_antisymm hle (not_lt.mp hlt)
  have hstep2 : volume S = volume P := by
    apply le_antisymm
    · calc volume S ≤ volume (P ∪ T) := measure_mono hSPT
        _ ≤ volume P + volume T := measure_union_le _ _
        _ = volume P := by rw [hTnull, add_zero]
    · exact measure_mono hPS
  have hPmeas : MeasurableSet P := by
    have : P = vor 0 ∩ {y | 1 < ‖y‖} ∩ ⋃ (j : Fin n) (_ : j ≠ k), Wset (q j - q k) := by
      ext y; simp only [hP, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      tauto
    rw [this]
    exact ((measurableSet_vor 0).inter (measurableSet_lt measurable_const measurable_norm)).inter
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_Wset _)
  have hstep3 := volume_polar_set (a := 1) zero_le_one (measurable_Rk q k) (Rk_periodic q k) hPmeas
    (fun r hr θ => by
      simp only [hP, Set.mem_setOf_eq, norm_ofReal_mul_dir hr.le, mem_vor_zero_polar' hr.le, Rk,
        Finset.lt_sup_iff]
      have hW : ∀ j, j ≠ k → ((r : ℂ) * dir θ ∈ Wset (q j - q k) ↔
          ENNReal.ofReal r < rho (q j - q k) θ) := fun j hj =>
        mem_Wset_polar (sub_not_mem_Lam hnc hj) hr.le θ
      constructor
      · rintro ⟨hh, h1, j, hj, hWj⟩
        exact ⟨h1, hh, j, mem_erase.mpr ⟨hj, mem_univ j⟩, (hW j hj).mp hWj⟩
      · rintro ⟨h1, hh, j, hj, hlt⟩
        exact ⟨hh, h1, j, (mem_erase.mp hj).1, (hW j (mem_erase.mp hj).1).mpr hlt⟩)
  unfold loss
  rw [← hA, hstep1, hstep2, hstep3, ENNReal.toReal_ofReal]
  · apply setIntegral_congr_fun measurableSet_Ico
    intro θ _
    simp only [one_pow, PhiF]
  · exact setIntegral_nonneg measurableSet_Ico fun θ _ =>
      div_nonneg (le_max_right _ _) (by norm_num)

/-- **Lemma 4.5 (what a covering forces).** `R_k(θ) > 1` for every direction `θ`. -/
lemma one_lt_Rk (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) (k : Fin n) (θ : ℝ) :
    1 < Rk q k θ := by
  have hu1 : ‖((1 : ℝ) : ℂ) * dir θ‖ = 1 := norm_ofReal_mul_dir zero_le_one θ
  have huV : ((1 : ℝ) : ℂ) * dir θ ∈ vor 0 := mem_vor_zero_of_norm_le_one hu1.le
  obtain ⟨j, hj⟩ := hcov (((1 : ℝ) : ℂ) * dir θ + q k)
  rw [torusDist_comm, torusDist_add_right] at hj
  have hjk : j ≠ k := by
    intro h
    rw [h, sub_self, torusDist_zero_of_mem_vor huV, hu1] at hj
    exact lt_irrefl 1 hj
  have hW : ((1 : ℝ) : ℂ) * dir θ ∈ Wset (q j - q k) := by
    rw [mem_Wset_iff, hu1]; exact hj
  have hnc' : ∀ m n : ℤ, q j - q k + latticePt m n ≠ 0 := by
    intro m n h
    have : ‖((1 : ℝ) : ℂ) * dir θ‖ < ‖((1 : ℝ) : ℂ) * dir θ - (q j - q k + latticePt m n)‖ := hW m n
    rw [h, sub_zero] at this
    exact lt_irrefl _ this
  have hlt := (mem_Wset_polar hnc' zero_le_one θ).mp hW
  rw [ENNReal.ofReal_one] at hlt
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun j => rho (q j - q k) θ)
    (mem_erase.mpr ⟨hjk, mem_univ j⟩))


/-! ### The test points lie in the unit disk -/

set_option maxRecDepth 100000 in
lemma testData_norm : ∀ t ∈ testData, t.1 ^ 2 + t.1 * t.2.1 + t.2.1 ^ 2 ≤ 813 := by decide

lemma norm_yPt_le (i : TY) : ‖yPt i‖ ≤ 1 := by
  have hmem : testData.get i ∈ testData := List.get_mem _ _
  have h := testData_norm _ hmem
  set a := (testData.get i).1 with ha
  set b := (testData.get i).2.1 with hb
  have h' : ((a : ℝ) ^ 2 + a * b + b ^ 2) ≤ 813 := by exact_mod_cast h
  have hsq : ‖yPt i‖ ^ 2 = 0.035 ^ 2 * ((a : ℝ) ^ 2 + a * b + b ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq]
    unfold yPt
    rw [Complex.normSq_mk, ← ha, ← hb]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [h3]
  have h1 : ‖yPt i‖ ^ 2 ≤ 1 := by
    rw [hsq]
    nlinarith
  have h0 : 0 ≤ ‖yPt i‖ := norm_nonneg _
  nlinarith

/-- **Lemma 5.5(a).** Under the covering hypothesis, every test point is covered by one of the
points other than `q_k` (seen from `q_k`). -/
lemma exists_covY (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) (k : Fin n) (i : TY) :
    ∃ j, j ≠ k ∧ CovY i (q j - q k) := by
  obtain ⟨j, hj⟩ := hcov (yPt i + q k)
  rw [torusDist_comm, torusDist_add_right] at hj
  have hjk : j ≠ k := by
    intro h
    rw [h, sub_self] at hj
    have := torusDist_le_norm (yPt i) 0
    rw [sub_zero] at this
    linarith [norm_yPt_le i]
  exact ⟨j, hjk, hj⟩

/-! ### Double counting -/

/-- If `F ≥ 0` and `F(j₀, l) = F(i, j₀) = c` for all `l, i ≠ j₀` in `E`, then the sum of `F` over the
ordered pairs of distinct elements of `E` is at least `2(|E| − 1) c`. -/
lemma double_count {ι : Type*} [DecidableEq ι] (E : Finset ι) (F : ι → ι → ℝ) (hF : ∀ i l, 0 ≤ F i l)
    {j0 : ι} (hj0 : j0 ∈ E) (c : ℝ) (h1 : ∀ l ∈ E.erase j0, F j0 l = c)
    (h2 : ∀ i ∈ E.erase j0, F i j0 = c) :
    2 * ((E.card : ℝ) - 1) * c ≤ ∑ i ∈ E, ∑ l ∈ E.erase i, F i l := by
  rw [← Finset.add_sum_erase E _ hj0]
  have hA : ∑ l ∈ E.erase j0, F j0 l = ((E.card : ℝ) - 1) * c := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hj0, nsmul_eq_mul]
    have : 1 ≤ E.card := Finset.card_pos.mpr ⟨j0, hj0⟩
    push_cast [Nat.cast_sub this]
    ring
  have hB : ((E.card : ℝ) - 1) * c ≤ ∑ i ∈ E.erase j0, ∑ l ∈ E.erase i, F i l := by
    have hle : ∀ i ∈ E.erase j0, F i j0 ≤ ∑ l ∈ E.erase i, F i l := by
      intro i hi
      have hmem : j0 ∈ E.erase i := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, hj0⟩
      exact Finset.single_le_sum (f := fun l => F i l) (fun l _ => hF i l) hmem
    calc ((E.card : ℝ) - 1) * c = ∑ i ∈ E.erase j0, F i j0 := by
          rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hj0, nsmul_eq_mul]
          have : 1 ≤ E.card := Finset.card_pos.mpr ⟨j0, hj0⟩
          push_cast [Nat.cast_sub this]
          ring
      _ ≤ _ := Finset.sum_le_sum hle
  rw [hA]
  linarith

/-! ### The pair bound -/

lemma card_erase_univ' (k : Fin n) : ((univ.erase k).card : ℝ) = n - 1 := by
  rw [Finset.card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  have : 1 ≤ n := k.pos
  push_cast [Nat.cast_sub this]
  ring

/-- The pointwise pair bound for the directions. -/
lemma pointwise_pair (k : Fin n) (θ : ℝ) (hR : 1 < Rk q k θ) :
    2 * ((n : ℝ) - 2) * (price θ - PhiF θ (Rk q k θ)) ≤
      ∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i, K2Integrand ((q i - q k, q l - q k), θ) := by
  have hne : (univ.erase k).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp only [Rk, h, Finset.sup_empty] at hR
    exact absurd hR (not_lt.mpr bot_le)
  obtain ⟨j0, hj0, hj0eq⟩ := Finset.exists_mem_eq_sup (univ.erase k) hne
    (fun j => rho (q j - q k) θ)
  have hRj0 : Rk q k θ = rho (q j0 - q k) θ := hj0eq
  set κ := max (price θ - PhiF θ (Rk q k θ)) 0 with hκ
  have hle : ∀ j ∈ univ.erase k, rho (q j - q k) θ ≤ rho (q j0 - q k) θ := by
    intro j hj
    rw [← hRj0]
    exact Finset.le_sup (f := fun j => rho (q j - q k) θ) hj
  have h1 : ∀ l ∈ (univ.erase k).erase j0, K2Integrand ((q j0 - q k, q l - q k), θ) = κ := by
    intro l hl
    have hl' := hle l (Finset.mem_of_mem_erase hl)
    unfold K2Integrand
    simp only
    rw [if_pos (Or.inl (hRj0 ▸ hR)), max_eq_left hl', ← hRj0]
  have h2 : ∀ i ∈ (univ.erase k).erase j0, K2Integrand ((q i - q k, q j0 - q k), θ) = κ := by
    intro i hi
    have hi' := hle i (Finset.mem_of_mem_erase hi)
    unfold K2Integrand
    simp only
    rw [if_pos (Or.inr (hRj0 ▸ hR)), max_eq_right hi', ← hRj0]
  have hdc := double_count (univ.erase k) (fun i l => K2Integrand ((q i - q k, q l - q k), θ))
    (fun i l => K2Integrand_nonneg _) hj0 κ h1 h2
  rw [card_erase_univ'] at hdc
  have hn2 : 0 ≤ (n : ℝ) - 2 := by
    have hcard := Finset.card_pos.mpr hne
    rw [Finset.card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at hcard
    by_cases h2n : 2 ≤ n
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h2n
      linarith
    · omega
  have hκge : price θ - PhiF θ (Rk q k θ) ≤ κ := le_max_left _ _
  calc 2 * ((n : ℝ) - 2) * (price θ - PhiF θ (Rk q k θ)) ≤ 2 * ((n : ℝ) - 2) * κ :=
        mul_le_mul_of_nonneg_left hκge (by linarith)
    _ = 2 * ((n : ℝ) - 1 - 1) * κ := by ring
    _ ≤ _ := hdc

/-- The pointwise pair bound for one test point. -/
lemma pointwise_pair_test (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) (k : Fin n) (t : TY) :
    2 * ((n : ℝ) - 2) * wY t ≤
      ∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i,
        (if CovY t (q i - q k) ∨ CovY t (q l - q k) then wY t else 0) := by
  obtain ⟨j0, hj0k, hcv⟩ := exists_covY hcov k t
  have hj0 : j0 ∈ univ.erase k := Finset.mem_erase.mpr ⟨hj0k, mem_univ j0⟩
  have hdc := double_count (univ.erase k)
    (fun i l => if CovY t (q i - q k) ∨ CovY t (q l - q k) then wY t else 0)
    (fun i l => by dsimp only; split_ifs <;> simp [wY_nonneg]) hj0 (wY t)
    (fun l _ => by dsimp only; rw [if_pos (Or.inl hcv)])
    (fun i _ => by dsimp only; rw [if_pos (Or.inr hcv)])
  rw [card_erase_univ'] at hdc
  calc 2 * ((n : ℝ) - 2) * wY t = 2 * ((n : ℝ) - 1 - 1) * wY t := by ring
    _ ≤ _ := hdc

/-- **Theorem 6.1 (pair bound)**, with ordered pairs:
`P₀ − (2(n − 2))⁻¹ Σ_{i ≠ k} Σ_{l ≠ k, i} f₂(q_i − q_k, q_l − q_k) ≤ L_k`. -/
theorem loss_ge_pair (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k))
    (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) (hn : 3 ≤ n) (k : Fin n) :
    P0 - (∑ i ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase i, f2fun (q i - q k) (q l - q k))
      / (2 * ((n : ℝ) - 2)) ≤ loss q k := by
  have hn2 : 0 < 2 * ((n : ℝ) - 2) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set E := univ.erase k with hE
  set D : ℝ := 2 * ((n : ℝ) - 2) with hD
  -- directions
  set S : ℝ → ℝ := fun θ => ∑ i ∈ E, ∑ l ∈ E.erase i, K2Integrand ((q i - q k, q l - q k), θ)
    with hS
  have hSint : IntegrableOn S (Ico 0 (2 * π)) :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => integrableOn_K2Integrand _ _
  have hPhi : IntegrableOn (fun θ => PhiF θ (Rk q k θ)) (Ico 0 (2 * π)) := by
    refine integrableOn_Ico_of_bounded (measurable_PhiF_comp (measurable_Rk q k)) (M := 1)
      fun θ => ?_
    rw [abs_of_nonneg (PhiF_nonneg _ _)]
    exact PhiF_le_one _ _
  have hdir : ∫ θ in Ico 0 (2 * π), price θ ≤ loss q k + (∑ i ∈ E, ∑ l ∈ E.erase i,
      K2fun (q i - q k) (q l - q k)) / D := by
    rw [loss_eq_integral hnc k]
    have hpt : ∀ θ ∈ Ico 0 (2 * π), price θ ≤ PhiF θ (Rk q k θ) + S θ / D := by
      intro θ _
      have h := pointwise_pair (q := q) k θ (one_lt_Rk hcov k θ)
      rw [← hE] at h
      have : price θ - PhiF θ (Rk q k θ) ≤ S θ / D := by
        rw [le_div_iff₀ hn2, hD]
        simp only [hS]
        linarith
      linarith
    have hSD : IntegrableOn (fun θ => PhiF θ (Rk q k θ) + S θ / D) (Ico 0 (2 * π)) :=
      hPhi.add (hSint.div_const D)
    calc ∫ θ in Ico 0 (2 * π), price θ ≤ ∫ θ in Ico 0 (2 * π), (PhiF θ (Rk q k θ) + S θ / D) :=
          setIntegral_mono_on integrableOn_price hSD measurableSet_Ico hpt
      _ = (∫ θ in Ico 0 (2 * π), PhiF θ (Rk q k θ)) + (∫ θ in Ico 0 (2 * π), S θ) / D := by
          rw [integral_add hPhi (hSint.div_const D), integral_div]
      _ = _ := by
          congr 2
          simp only [hS]
          rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ =>
            integrableOn_K2Integrand _ _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum _ fun l _ => integrableOn_K2Integrand _ _]
          rfl
  -- test points
  have htest : ∑ t, wY t ≤ (∑ i ∈ E, ∑ l ∈ E.erase i, M2fun (q i - q k) (q l - q k)) / D := by
    rw [le_div_iff₀ hn2]
    have hswap : ∑ i ∈ E, ∑ l ∈ E.erase i, M2fun (q i - q k) (q l - q k) =
        ∑ t, ∑ i ∈ E, ∑ l ∈ E.erase i,
          (if CovY t (q i - q k) ∨ CovY t (q l - q k) then wY t else 0) := by
      unfold M2fun
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [hswap, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    have := pointwise_pair_test (q := q) hcov k t
    rw [← hE] at this
    rw [hD]
    linarith
  -- conclusion
  have hf2 : ∑ i ∈ E, ∑ l ∈ E.erase i, f2fun (q i - q k) (q l - q k) =
      (∑ i ∈ E, ∑ l ∈ E.erase i, K2fun (q i - q k) (q l - q k)) +
      ∑ i ∈ E, ∑ l ∈ E.erase i, M2fun (q i - q k) (q l - q k) := by
    unfold f2fun
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [P0_eq, hf2, add_div]
  linarith

end Configuration

end FourteenCover
