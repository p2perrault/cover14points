/-
# The loss identity (Section 3 of the paper)

For `n` pairwise non-congruent points `q k` whose holes cover the torus, with the holes
`O_k = {d(·, q_k) > 1}` and the farthest-point cells `C_k = {d(·, q_k) > d(·, q_j) for all j ≠ k}`,
represented in the fundamental domain `V = vor 0`, the losses `L_k = |O_k ∖ C_k|` satisfy
`Σ_k L_k = n (2√3 − π) − 2√3 = n cₙ` (Proposition 4.2).

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Polar

noncomputable section

open Set MeasureTheory Finset
open scoped Real ENNReal

namespace FourteenCover

/-! ### The torus distance: continuity and invariance -/

lemma torusDist_le_add (x y p : ℂ) : torusDist x p ≤ torusDist y p + dist x y := by
  obtain ⟨m, n, h⟩ := exists_torusDist_eq y p
  calc torusDist x p ≤ ‖x - p - latticePt m n‖ := torusDist_le x p m n
    _ = ‖(y - p - latticePt m n) + (x - y)‖ := by congr 1; ring
    _ ≤ ‖y - p - latticePt m n‖ + ‖x - y‖ := norm_add_le _ _
    _ = torusDist y p + dist x y := by rw [← h, dist_eq_norm]

lemma continuous_torusDist (p : ℂ) : Continuous fun y => torusDist y p :=
  (LipschitzWith.of_le_add fun x y => torusDist_le_add x y p).continuous

lemma measurable_torusDist (p : ℂ) : Measurable fun y => torusDist y p :=
  (continuous_torusDist p).measurable

lemma torusDist_Lam_vadd (g : Lam) (x p : ℂ) : torusDist (g +ᵥ x) p = torusDist x p := by
  rw [Lam_vadd]
  obtain ⟨m, n, hmn⟩ := mem_Lam.mp g.2
  apply torusDist_congr_left
  exact ⟨m, n, by rw [hmn]; ring⟩

lemma torusDist_add_right (y p w : ℂ) : torusDist (y + w) p = torusDist y (p - w) := by
  have := torusDist_add_add y (p - w) w
  rwa [sub_add_cancel] at this

/-! ### Ties between two points are negligible -/

lemma volume_ties (a b : ℂ) (hab : ¬ Congr a b) :
    volume {y : ℂ | torusDist y a = torusDist y b} = 0 := by
  have hsub : {y : ℂ | torusDist y a = torusDist y b} ⊆
      ⋃ (m : ℤ) (n : ℤ) (m' : ℤ) (n' : ℤ),
        {y : ℂ | ‖y - (a + latticePt m n)‖ = ‖y - (b + latticePt m' n')‖} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    obtain ⟨m, n, hmn⟩ := exists_torusDist_eq y a
    obtain ⟨m', n', hmn'⟩ := exists_torusDist_eq y b
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨m, n, m', n', ?_⟩
    rw [show y - (a + latticePt m n) = y - a - latticePt m n by ring,
      show y - (b + latticePt m' n') = y - b - latticePt m' n' by ring, ← hmn, ← hmn', hy]
  refine measure_mono_null hsub (measure_iUnion_null fun m => measure_iUnion_null fun n =>
    measure_iUnion_null fun m' => measure_iUnion_null fun n' => ?_)
  apply volume_bisector
  intro h
  apply hab
  refine ⟨m' - m, n' - n, ?_⟩
  rw [← latticePt_sub]
  linear_combination h

/-! ### Holes and cells -/

/-- The hole of `p`: the points of the torus at distance `> 1` from `p` (as a `Λ`-periodic set). -/
def holeSet (p : ℂ) : Set ℂ := {y | 1 < torusDist y p}

/-- The farthest-point cell of `q k`. -/
def cellSet {n : ℕ} (q : Fin n → ℂ) (k : Fin n) : Set ℂ :=
  {y | ∀ j : Fin n, j ≠ k → torusDist y (q j) < torusDist y (q k)}

/-- The loss `L_k = |O_k ∖ C_k|`, computed in the fundamental domain `V`. -/
def loss {n : ℕ} (q : Fin n → ℂ) (k : Fin n) : ℝ :=
  (volume (vor 0 ∩ (holeSet (q k) \ cellSet q k))).toReal

lemma measurableSet_holeSet (p : ℂ) : MeasurableSet (holeSet p) :=
  measurableSet_lt measurable_const (measurable_torusDist p)

lemma measurableSet_cellSet {n : ℕ} (q : Fin n → ℂ) (k : Fin n) : MeasurableSet (cellSet q k) := by
  have h : cellSet q k = ⋂ j : Fin n, {y | j ≠ k → torusDist y (q j) < torusDist y (q k)} := by
    ext y; simp [cellSet]
  rw [h]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j = k
  · simp [hj]
  · simp only [hj, ne_eq, not_false_eq_true, forall_true_left]
    exact measurableSet_lt (measurable_torusDist _) (measurable_torusDist _)

lemma holeSet_invariant (p : ℂ) (g : Lam) : (fun x => g +ᵥ x) ⁻¹' holeSet p = holeSet p := by
  ext x; simp [holeSet, torusDist_Lam_vadd]

lemma cellSet_invariant {n : ℕ} (q : Fin n → ℂ) (k : Fin n) (g : Lam) :
    (fun x => g +ᵥ x) ⁻¹' cellSet q k = cellSet q k := by
  ext x; simp [cellSet, torusDist_Lam_vadd]

lemma volume_vor_ne_top (s : Set ℂ) : volume (vor 0 ∩ s) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
  rw [volume_vor_zero]; exact ENNReal.ofReal_ne_top

/-- **The area of every hole** (Lemma 2.6), computed in `V`: `|V ∩ O_p| = 2√3 − π`. -/
lemma volume_vor_inter_holeSet (p : ℂ) :
    volume (vor 0 ∩ holeSet p) = ENNReal.ofReal holeArea := by
  rw [inter_comm, (isAddFundamentalDomain_vor 0).measure_set_eq (isAddFundamentalDomain_vor p)
    (measurableSet_holeSet p) (holeSet_invariant p), ← measure_preimage_add_right volume p,
    ← volume_hole_zero]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, holeSet, Set.mem_setOf_eq]
  rw [mem_vor_sub, add_sub_cancel_right, torusDist_add_right, sub_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rwa [torusDist_zero_of_mem_vor h2] at h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [torusDist_zero_of_mem_vor h1], h1⟩

section Configuration

variable {n : ℕ} (q : Fin n → ℂ)

lemma cellSet_disjoint {k l : Fin n} (hkl : k ≠ l) : Disjoint (cellSet q k) (cellSet q l) := by
  rw [Set.disjoint_left]
  intro y hk hl
  have h1 := hk l hkl.symm
  have h2 := hl k hkl
  linarith

/-- The cells cover `V` up to a null set, so their areas add up to `|V| = 2√3`. -/
lemma sum_volume_cells (hn : 0 < n) (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k)) :
    ∑ k, volume (vor 0 ∩ cellSet q k) = ENNReal.ofReal (2 * Real.sqrt 3) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set T : Set ℂ := ⋃ (j : Fin n) (l : Fin n) (_ : j ≠ l),
    {y : ℂ | torusDist y (q j) = torusDist y (q l)} with hT
  have hTnull : volume T = 0 :=
    measure_iUnion_null fun j => measure_iUnion_null fun l => measure_iUnion_null fun hjl =>
      volume_ties (q j) (q l) (hnc j l hjl)
  have hcover : vor 0 \ T ⊆ ⋃ k, vor 0 ∩ cellSet q k := by
    intro y ⟨hyV, hyT⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => torusDist y (q j))
      Finset.univ_nonempty
    refine Set.mem_iUnion.mpr ⟨k, hyV, fun j hjk => ?_⟩
    refine lt_of_le_of_ne (hk j (Finset.mem_univ j)) fun heq => hyT ?_
    simp only [hT, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨j, k, hjk, heq⟩
  have hdisj : Pairwise (Disjoint on fun k => vor 0 ∩ cellSet q k) := by
    intro k l hkl
    exact Disjoint.mono inter_subset_right inter_subset_right (cellSet_disjoint q hkl)
  have hunion : volume (⋃ k, vor 0 ∩ cellSet q k) = ∑ k, volume (vor 0 ∩ cellSet q k) := by
    rw [measure_iUnion hdisj fun k => (measurableSet_vor 0).inter (measurableSet_cellSet q k),
      tsum_fintype]
  rw [← hunion, ← volume_vor_zero]
  apply le_antisymm
  · exact measure_mono (Set.iUnion_subset fun k => inter_subset_left)
  · calc volume (vor 0) ≤ volume (vor 0 \ T) + volume T := by
          calc volume (vor 0) ≤ volume ((vor 0 \ T) ∪ T) := measure_mono (by intro y hy; by_cases h : y ∈ T <;> simp [h, hy])
            _ ≤ _ := measure_union_le _ _
      _ = volume (vor 0 \ T) := by rw [hTnull, add_zero]
      _ ≤ _ := measure_mono hcover

/-- Under the covering hypothesis, every cell lies in the corresponding hole (Lemma 3.1(c)). -/
lemma cellSet_subset_holeSet (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) (k : Fin n) :
    cellSet q k ⊆ holeSet (q k) := by
  intro y hy
  obtain ⟨j, hj⟩ := hcov y
  rw [torusDist_comm] at hj
  show 1 < torusDist y (q k)
  by_cases hjk : j = k
  · rwa [← hjk]
  · exact lt_trans hj (hy j hjk)

/-- `cₙ = (2√3 − π) − 2√3/n`, the average loss forced by the loss identity for `n` points. -/
def cn (n : ℕ) : ℝ := (2 * Real.sqrt 3 - π) - 2 * Real.sqrt 3 / n

/-- **Proposition 4.2 (loss identity).** `Σ_k L_k = n (2√3 − π) − 2√3 = n cₙ`. -/
theorem loss_identity (hnc : ∀ j k : Fin n, j ≠ k → ¬ Congr (q j) (q k))
    (hcov : ∀ c : ℂ, ∃ k : Fin n, 1 < torusDist (q k) c) :
    ∑ k, loss q k = n * cn n := by
  have hn : 0 < n := by obtain ⟨k, -⟩ := hcov 0; exact k.pos
  have hk : ∀ k, loss q k = holeArea - (volume (vor 0 ∩ cellSet q k)).toReal := by
    intro k
    unfold loss
    have hsub : vor 0 ∩ cellSet q k ⊆ vor 0 ∩ holeSet (q k) :=
      inter_subset_inter_right _ (cellSet_subset_holeSet q hcov k)
    rw [show vor 0 ∩ (holeSet (q k) \ cellSet q k) = (vor 0 ∩ holeSet (q k)) \ (vor 0 ∩ cellSet q k) by
        ext y; simp only [Set.mem_inter_iff, Set.mem_diff]; tauto,
      measure_diff hsub ((measurableSet_vor 0).inter (measurableSet_cellSet q k)).nullMeasurableSet
        (volume_vor_ne_top _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_vor_ne_top _),
      volume_vor_inter_holeSet, ENNReal.toReal_ofReal]
    unfold holeArea
    have : 1.7 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith [Real.pi_lt_d6]
  simp_rw [hk]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.toReal_sum (fun k _ => volume_vor_ne_top _), sum_volume_cells q hn hnc,
    ENNReal.toReal_ofReal (by positivity)]
  unfold cn holeArea
  simp only [nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Configuration

end FourteenCover
