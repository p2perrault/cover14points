import FCComp.Engine
import FourteenCover.Imports

/-!
# Semantics of arc lists

An arc `(a, b)` (grid units, `G` per turn) stands for the closed arc `{g : a ≤ g + kG ≤ b for some k}`
or the open arc (strict inequalities) of the grid coordinate `g ∈ ℝ`. Inner and outer arcs are closed;
complements (holes, may-avoid arcs) are open.
-/

noncomputable section

open Set MeasureTheory

namespace FourteenCover.CA

/-- `G` as a real number. -/
lemma G_eq : G = 1509949440 := rfl

/-- The closed arc of `p` (periodic, period `G`). -/
def arcC (p : ℤ × ℤ) : Set ℝ := {g | ∃ k : ℤ, (p.1 : ℝ) ≤ g + k * G ∧ g + k * G ≤ p.2}

/-- The open arc of `p`. -/
def arcO (p : ℤ × ℤ) : Set ℝ := {g | ∃ k : ℤ, (p.1 : ℝ) < g + k * G ∧ g + k * G < p.2}

def setC (L : ArcL) : Set ℝ := {g | ∃ p ∈ L, g ∈ arcC p}
def setO (L : ArcL) : Set ℝ := {g | ∃ p ∈ L, g ∈ arcO p}

@[simp] lemma setC_nil : setC [] = ∅ := by ext g; simp [setC]
@[simp] lemma setO_nil : setO [] = ∅ := by ext g; simp [setO]

lemma setC_cons (p : ℤ × ℤ) (L : ArcL) : setC (p :: L) = arcC p ∪ setC L := by
  ext g; simp [setC]

lemma setO_cons (p : ℤ × ℤ) (L : ArcL) : setO (p :: L) = arcO p ∪ setO L := by
  ext g; simp [setO]

lemma setC_perm {L L' : ArcL} (h : L.Perm L') : setC L = setC L' := by
  ext g; simp only [setC, mem_setOf_eq]; exact ⟨fun ⟨p, hp, h'⟩ => ⟨p, h.mem_iff.mp hp, h'⟩,
    fun ⟨p, hp, h'⟩ => ⟨p, h.mem_iff.mpr hp, h'⟩⟩

lemma setO_perm {L L' : ArcL} (h : L.Perm L') : setO L = setO L' := by
  ext g; simp only [setO, mem_setOf_eq]; exact ⟨fun ⟨p, hp, h'⟩ => ⟨p, h.mem_iff.mp hp, h'⟩,
    fun ⟨p, hp, h'⟩ => ⟨p, h.mem_iff.mpr hp, h'⟩⟩

lemma arcO_subset_arcC (p : ℤ × ℤ) : arcO p ⊆ arcC p := fun g ⟨k, h1, h2⟩ => ⟨k, h1.le, h2.le⟩

lemma setO_subset_setC (L : ArcL) : setO L ⊆ setC L := fun g ⟨p, hp, h⟩ => ⟨p, hp, arcO_subset_arcC p h⟩

/-- Shifting an arc by a multiple of `G` does not change it. -/
lemma arcC_shift (a b j : ℤ) : arcC (a + j * G, b + j * G) = arcC (a, b) := by
  ext g; simp only [arcC, mem_setOf_eq]; push_cast
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨k - j, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k + j, by push_cast; linarith, by push_cast; linarith⟩

lemma arcO_shift (a b j : ℤ) : arcO (a + j * G, b + j * G) = arcO (a, b) := by
  ext g; simp only [arcO, mem_setOf_eq]; push_cast
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨k - j, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k + j, by push_cast; linarith, by push_cast; linarith⟩

/-- An arc of length at least `G` is everything. -/
lemma arcC_univ {a b : ℤ} (h : G ≤ b - a) : arcC (a, b) = univ := by
  ext g
  simp only [arcC, mem_setOf_eq, mem_univ, iff_true]
  refine ⟨⌈((a : ℝ) - g) / G⌉, ?_, ?_⟩
  · have := Int.le_ceil (((a : ℝ) - g) / G)
    have hG : (0 : ℝ) < G := by rw [G_eq]; norm_num
    rw [div_le_iff₀ hG] at this
    linarith
  · have := Int.ceil_lt_add_one (((a : ℝ) - g) / G)
    have hG : (0 : ℝ) < G := by rw [G_eq]; norm_num
    have h' : (G : ℝ) ≤ b - a := by exact_mod_cast h
    have : (⌈((a : ℝ) - g) / G⌉ : ℝ) * G < ((a : ℝ) - g) + G := by
      have := mul_lt_mul_of_pos_right this hG
      rw [add_mul, div_mul_cancel₀ _ hG.ne', one_mul] at this
      linarith
    linarith

/-- The union of two overlapping arcs. -/
lemma arcC_union {a1 a2 b1 b2 : ℤ} (h1 : a1 ≤ b1) (h2 : b1 ≤ a2) :
    arcC (a1, max a2 b2) = arcC (a1, a2) ∪ arcC (b1, b2) := by
  ext g
  simp only [arcC, mem_setOf_eq, mem_union]
  have h1' : (a1 : ℝ) ≤ b1 := by exact_mod_cast h1
  have h2' : (b1 : ℝ) ≤ a2 := by exact_mod_cast h2
  constructor
  · rintro ⟨k, e1, e2⟩
    push_cast at e2
    by_cases h : g + k * G ≤ a2
    · exact Or.inl ⟨k, e1, h⟩
    · push_neg at h
      refine Or.inr ⟨k, by linarith, ?_⟩
      rcases le_total (a2 : ℝ) b2 with h3 | h3
      · rw [max_eq_right h3] at e2; exact e2
      · rw [max_eq_left h3] at e2; linarith
  · rintro (⟨k, e1, e2⟩ | ⟨k, e1, e2⟩)
    · exact ⟨k, e1, by push_cast; exact e2.trans (le_max_left _ _)⟩
    · exact ⟨k, by linarith, by push_cast; exact e2.trans (le_max_right _ _)⟩

/-! ### `addArc` -/

lemma addArc_setC (lo hi : ℤ) (acc : ArcL) (h : lo ≤ hi) :
    setC (addArc lo hi acc) = arcC (lo, hi) ∪ setC acc := by
  unfold addArc
  dsimp only
  split_ifs with h1 h2
  · rw [setC_cons, arcC_univ (show G ≤ G - 0 by omega), arcC_univ h1]
  · rw [setC_cons]
    congr 1
    have := arcC_shift (lo - lo / G * G) (hi - lo / G * G) (lo / G)
    simp only [sub_add_cancel] at this
    exact this.symm
  · rw [setC_cons, setC_cons, ← union_assoc]
    congr 1
    have e := arcC_shift (lo - lo / G * G) (hi - lo / G * G) (lo / G)
    simp only [sub_add_cancel] at e
    rw [e]
    -- [a, b] = [a, G] ∪ [G, b] and [0, b − G] = [G, b] − G
    have hG : (0 : ℤ) < G := by rw [G_eq]; norm_num
    have ha : lo - lo / G * G < G := by
      have := Int.emod_lt_of_pos lo hG
      rw [Int.emod_def] at this; linarith [Int.mul_comm (lo / G) G]
    have ha0 : 0 ≤ lo - lo / G * G := by
      have := Int.emod_nonneg lo hG.ne'
      rw [Int.emod_def] at this; linarith [Int.mul_comm (lo / G) G]
    have hu := arcC_union (a1 := lo - lo / G * G) (a2 := G) (b1 := G) (b2 := hi - lo / G * G)
      ha.le le_rfl
    rw [max_eq_right (by omega)] at hu
    rw [hu]
    congr 1
    have := arcC_shift 0 (hi - lo / G * G - G) 1
    simp only [one_mul, zero_add, sub_add_cancel] at this
    rw [this]

/-! ### Sorted lists and `coalesce` -/

/-- Normalized arc: `0 ≤ a ≤ b ≤ G`. -/
def NormArc (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ G

/-- Merged list: normalized arcs, sorted, non-overlapping. -/
def Merged : ArcL → Prop
  | [] => True
  | [p] => NormArc p
  | p :: q :: rest => NormArc p ∧ p.2 ≤ q.1 ∧ Merged (q :: rest)

lemma addArc_norm (lo hi : ℤ) (acc : ArcL) (h : lo ≤ hi) (hacc : ∀ p ∈ acc, NormArc p) :
    ∀ p ∈ addArc lo hi acc, NormArc p := by
  have hG : (0 : ℤ) < G := by rw [G_eq]; norm_num
  have ha : lo - lo / G * G < G := by
    have := Int.emod_lt_of_pos lo hG
    rw [Int.emod_def] at this; linarith [Int.mul_comm (lo / G) G]
  have ha0 : 0 ≤ lo - lo / G * G := by
    have := Int.emod_nonneg lo hG.ne'
    rw [Int.emod_def] at this; linarith [Int.mul_comm (lo / G) G]
  unfold addArc
  dsimp only
  split_ifs with h1 h2
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact ⟨le_rfl, hG.le, le_rfl⟩
    · exact hacc p h
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact ⟨ha0, by simp only; omega, h2⟩
    · exact hacc p h
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst h; exact ⟨ha0, ha.le, le_rfl⟩
    rcases List.mem_cons.mp h with h | h
    · subst h; refine ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · exact hacc p h

/-- Sorted by left ends. -/
def SortedL (L : ArcL) : Prop := L.Pairwise fun a b => a.1 ≤ b.1

lemma coalesce_cons_head (p : ℤ × ℤ) (rest : ArcL) :
    ∃ q tail, coalesce (p :: rest) = q :: tail ∧ q.1 = p.1 := by
  induction rest generalizing p with
  | nil => exact ⟨p, [], by simp [coalesce], rfl⟩
  | cons b rest ih =>
    rw [coalesce]
    split_ifs with h
    · obtain ⟨q, tail, e, hq⟩ := ih (p.1, max p.2 b.2)
      exact ⟨q, tail, e, hq⟩
    · exact ⟨p, _, rfl, rfl⟩

lemma coalesce_spec : ∀ (n : ℕ) (L : ArcL), L.length ≤ n → SortedL L → (∀ p ∈ L, NormArc p) →
    setC (coalesce L) = setC L ∧ Merged (coalesce L) := by
  intro n
  induction n with
  | zero =>
    intro L hL _ _
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [coalesce, Merged]
  | succ n ih =>
    intro L hL hs hn
    match L, hL, hs, hn with
    | [], _, _, _ => simp [coalesce, Merged]
    | [a], _, _, hn => exact ⟨by simp [coalesce], by simpa [coalesce, Merged] using hn a (by simp)⟩
    | a :: b :: rest, hL, hs, hn =>
      have ha := hn a (by simp)
      have hb := hn b (by simp)
      have hs' : SortedL (b :: rest) := (List.pairwise_cons.mp hs).2
      have hab : a.1 ≤ b.1 := (List.pairwise_cons.mp hs).1 b (by simp)
      rw [coalesce]
      split_ifs with h
      · -- merge the first two arcs
        have hs2 : SortedL ((a.1, max a.2 b.2) :: rest) := by
          refine List.pairwise_cons.mpr ⟨fun c hc => ?_, (List.pairwise_cons.mp hs').2⟩
          exact (List.pairwise_cons.mp hs).1 c (by simp [hc])
        have hn2 : ∀ p ∈ (a.1, max a.2 b.2) :: rest, NormArc p := by
          intro p hp
          rcases List.mem_cons.mp hp with e | e
          · subst e; exact ⟨ha.1, le_max_of_le_left ha.2.1, max_le ha.2.2 hb.2.2⟩
          · exact hn p (by simp [e])
        obtain ⟨e1, e2⟩ := ih _ (by simp at hL ⊢; omega) hs2 hn2
        refine ⟨?_, e2⟩
        rw [e1, setC_cons, setC_cons, setC_cons, ← union_assoc]
        congr 1
        exact arcC_union hab h
      · -- keep the first arc
        push_neg at h
        obtain ⟨e1, e2⟩ := ih (b :: rest) (by simp at hL ⊢; omega) hs' (fun p hp => hn p (by simp [hp]))
        refine ⟨by rw [setC_cons, e1]; simp only [setC_cons], ?_⟩
        obtain ⟨q, tail, eq, hq⟩ := coalesce_cons_head b rest
        rw [eq] at e2 ⊢
        exact ⟨ha, by rw [hq]; exact h.le, e2⟩

lemma arcLe_trans (a b c : ℤ × ℤ) (h1 : arcLe a b = true) (h2 : arcLe b c = true) : arcLe a c = true := by
  simp only [arcLe, decide_eq_true_eq] at *; omega

lemma arcLe_total (a b : ℤ × ℤ) : (arcLe a b || arcLe b a) = true := by
  simp only [arcLe, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- `mergeArcs`: same closed set, merged. -/
lemma mergeArcs_spec (L : ArcL) (hn : ∀ p ∈ L, NormArc p) :
    setC (mergeArcs L) = setC L ∧ Merged (mergeArcs L) := by
  unfold mergeArcs
  have hp := List.mergeSort_perm L arcLe
  have hs : SortedL (L.mergeSort arcLe) := by
    have := List.sorted_mergeSort arcLe_trans arcLe_total L
    unfold SortedL
    exact this.imp (fun h => by simpa [arcLe] using h)
  obtain ⟨e1, e2⟩ := coalesce_spec _ _ le_rfl hs (fun p hp' => hn p (hp.mem_iff.mp hp'))
  exact ⟨e1.trans (setC_perm hp), e2⟩

/-! ### Measures of merged lists -/

lemma G_pos : (0 : ℝ) < G := by rw [G_eq]; norm_num

/-- Within `[0, G)`, a normalized closed arc lies in `[a, b] ∪ {0}`. -/
lemma arcC_inter_sub {p : ℤ × ℤ} (hp : NormArc p) :
    arcC p ∩ Ico 0 (G : ℝ) ⊆ Icc (p.1 : ℝ) p.2 ∪ {0} := by
  rintro g ⟨⟨k, h1, h2⟩, h3, h4⟩
  have hG := G_pos
  have e1 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have e2 : (p.2 : ℝ) ≤ G := by exact_mod_cast hp.2.2
  -- k ∈ {0, 1}
  have hk0 : 0 ≤ k := by
    by_contra hc; push_neg at hc
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith
  have hk1 : k ≤ 1 := by
    by_contra hc; push_neg at hc
    have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith
  interval_cases k
  · left; simp at h1 h2; exact ⟨h1, h2⟩
  · right; simp at h1 h2
    simp only [mem_singleton_iff]
    nlinarith

lemma arcO_inter_sub {p : ℤ × ℤ} (hp : NormArc p) :
    arcO p ∩ Ico 0 (G : ℝ) ⊆ Icc (p.1 : ℝ) p.2 ∪ {0} :=
  (inter_subset_inter_left _ (arcO_subset_arcC p)).trans (arcC_inter_sub hp)

lemma Ioo_sub_arcO (p : ℤ × ℤ) (hp : NormArc p) : Ioo (p.1 : ℝ) p.2 ⊆ arcO p ∩ Ico 0 (G : ℝ) := by
  rintro g ⟨h1, h2⟩
  have e1 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have e2 : (p.2 : ℝ) ≤ G := by exact_mod_cast hp.2.2
  exact ⟨⟨0, by simpa using h1, by simpa using h2⟩, by linarith, by linarith⟩

lemma Ioo_sub_arcC (p : ℤ × ℤ) (hp : NormArc p) : Ioo (p.1 : ℝ) p.2 ⊆ arcC p ∩ Ico 0 (G : ℝ) :=
  (Ioo_sub_arcO p hp).trans (inter_subset_inter_left _ (arcO_subset_arcC p))

/-- Total length of a list of arcs (as a real number). -/
lemma measure_cons (p : ℤ × ℤ) (L : ArcL) : measure (p :: L) = (p.2 - p.1) + measure L := rfl

lemma measure_nonneg_of_norm : ∀ L : ArcL, (∀ p ∈ L, NormArc p) → 0 ≤ measure L
  | [], _ => le_rfl
  | p :: L, h => by
    rw [measure_cons]
    have := (h p (by simp)).2.1
    have := measure_nonneg_of_norm L (fun q hq => h q (by simp [hq]))
    omega

lemma Merged.norm : ∀ {L : ArcL}, Merged L → ∀ p ∈ L, NormArc p
  | [], _ => by simp
  | [q], h => by intro p hp; simp at hp; subst hp; exact h
  | q :: q' :: r, h => by
    intro p hp
    rcases List.mem_cons.mp hp with e | e
    · subst e; exact h.1
    · exact Merged.norm h.2.2 p e

lemma Merged.head_le : ∀ {c : ℤ × ℤ} {r : ArcL}, Merged (c :: r) → ∀ b ∈ r, c.2 ≤ b.1
  | c, [], _ => by simp
  | c, d :: r', h => by
    intro b hb
    rcases List.mem_cons.mp hb with e | e
    · subst e; exact h.2.1
    · have h1 := Merged.head_le h.2.2 b e
      have h2 : NormArc d := Merged.norm h.2.2 d (by simp)
      have := h.2.1; have := h2.2.1; omega

lemma Merged.sortedL : ∀ {L : ArcL}, Merged L → SortedL L
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | c :: d :: r, h => by
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, Merged.sortedL h.2.2⟩
    have hc : NormArc c := h.1
    rcases List.mem_cons.mp hb with e | e
    · subst e; have := h.2.1; have := hc.2.1; omega
    · have := Merged.head_le h b (by simp [e]); have := hc.2.1; omega

/-- A set squeezed between `(a, b)` and `[a, b] ∪ {0}` has measure `b − a`. -/
lemma volume_squeeze {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h1 : Ioo a b ⊆ S) (h2 : S ⊆ Icc a b ∪ {0}) :
    volume S = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · calc volume S ≤ volume (Icc a b ∪ {0}) := measure_mono h2
      _ ≤ volume (Icc a b) + volume ({0} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal (b - a) := by rw [Real.volume_Icc, Real.volume_singleton, add_zero]
  · calc ENNReal.ofReal (b - a) = volume (Ioo a b) := (Real.volume_Ioo).symm
      _ ≤ volume S := measure_mono h1

/-- The sets of a merged list: closed or open arcs, measure of the union within `[0, G)`. -/
lemma volume_merged (S : ℤ × ℤ → Set ℝ)
    (hS1 : ∀ p, NormArc p → Ioo (p.1 : ℝ) p.2 ⊆ S p) (hS2 : ∀ p, NormArc p → S p ⊆ Icc (p.1 : ℝ) p.2 ∪ {0})
    (hmeas : ∀ p, MeasurableSet (S p)) :
    ∀ L : ArcL, Merged L →
      volume (⋃ p ∈ L, S p) = ENNReal.ofReal (measure L) ∧ (⋃ p ∈ L, S p) ⊆
        (match L with | [] => ∅ | q :: _ => Icc (q.1 : ℝ) G ∪ {0}) := by
  intro L
  induction L with
  | nil => intro _; simp [measure]
  | cons p rest ih =>
    intro hL
    have hp : NormArc p := by
      cases rest with
      | nil => exact hL
      | cons q r => exact hL.1
    have hpG : (p.2 : ℝ) ≤ G := by exact_mod_cast hp.2.2
    have hp0 : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.1
    have hvp := volume_squeeze hp0 (hS1 p hp) (hS2 p hp)
    cases rest with
    | nil =>
      simp only [List.mem_singleton, iUnion_iUnion_eq_left, measure, add_zero]
      refine ⟨by rw [hvp]; push_cast; rfl, (hS2 p hp).trans (union_subset_union_left _
        (Icc_subset_Icc_right hpG))⟩
    | cons q r =>
      obtain ⟨_, hpq, hL'⟩ := hL
      obtain ⟨ih1, ih2⟩ := ih hL'
      have hpq' : (p.2 : ℝ) ≤ q.1 := by exact_mod_cast hpq
      have hU : (⋃ x ∈ p :: q :: r, S x) = S p ∪ ⋃ x ∈ q :: r, S x := by
        ext g; simp only [mem_iUnion, List.mem_cons, exists_prop, mem_union]
        constructor
        · rintro ⟨x, hx | hx | hx, hg⟩
          · subst hx; exact Or.inl hg
          · subst hx; exact Or.inr ⟨x, Or.inl rfl, hg⟩
          · exact Or.inr ⟨x, Or.inr hx, hg⟩
        · rintro (hg | ⟨x, hx, hg⟩)
          · exact ⟨p, Or.inl rfl, hg⟩
          · exact ⟨x, Or.inr hx, hg⟩
      have hT : MeasurableSet (⋃ x ∈ q :: r, S x) :=
        MeasurableSet.biUnion (List.finite_toSet _).countable fun x _ => hmeas x
      have hnull : volume (S p ∩ ⋃ x ∈ q :: r, S x) = 0 := by
        have h2pts : volume ({(0 : ℝ), (p.2 : ℝ)} : Set ℝ) = 0 :=
          (Set.toFinite _).measure_zero _
        apply measure_mono_null _ h2pts
        intro g ⟨hg1, hg2⟩
        have a1 := hS2 p hp hg1
        have a2 := ih2 hg2
        simp only at a2
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases a1 with ⟨b1, b2⟩ | b
        · rcases a2 with ⟨c1, c2⟩ | c
          · right; linarith
          · left; exact c
        · left; exact b
      refine ⟨?_, ?_⟩
      · rw [hU, measure_union₀ hT.nullMeasurableSet hnull, hvp, ih1]
        have hm := measure_nonneg_of_norm _ (Merged.norm hL')
        have hm' : (0 : ℝ) ≤ measure (q :: r) := by exact_mod_cast hm
        rw [← ENNReal.ofReal_add (by linarith) hm']
        congr 1
        rw [measure_cons p (q :: r)]
        push_cast; ring
      · rw [hU]
        refine union_subset ((hS2 p hp).trans (union_subset_union_left _ (Icc_subset_Icc_right hpG))) ?_
        refine ih2.trans (union_subset_union_left _ (Icc_subset_Icc_left ?_))
        linarith

lemma arcC_eq_iUnion (p : ℤ × ℤ) : arcC p = ⋃ k : ℤ, Icc ((p.1 : ℝ) - k * G) (p.2 - k * G) := by
  ext g; simp only [arcC, mem_setOf_eq, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩

lemma arcO_eq_iUnion (p : ℤ × ℤ) : arcO p = ⋃ k : ℤ, Ioo ((p.1 : ℝ) - k * G) (p.2 - k * G) := by
  ext g; simp only [arcO, mem_setOf_eq, mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k, by linarith, by linarith⟩

lemma measurableSet_arcC (p : ℤ × ℤ) : MeasurableSet (arcC p) := by
  rw [arcC_eq_iUnion]; exact MeasurableSet.iUnion fun k => measurableSet_Icc

lemma measurableSet_arcO (p : ℤ × ℤ) : MeasurableSet (arcO p) := by
  rw [arcO_eq_iUnion]; exact MeasurableSet.iUnion fun k => measurableSet_Ioo

lemma setC_inter (L : ArcL) : setC L ∩ Ico 0 (G : ℝ) = ⋃ p ∈ L, (arcC p ∩ Ico 0 (G : ℝ)) := by
  ext g; simp only [setC, mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨p, hp, h⟩, h2⟩; exact ⟨p, hp, h, h2⟩
  · rintro ⟨p, hp, h, h2⟩; exact ⟨⟨p, hp, h⟩, h2⟩

lemma setO_inter (L : ArcL) : setO L ∩ Ico 0 (G : ℝ) = ⋃ p ∈ L, (arcO p ∩ Ico 0 (G : ℝ)) := by
  ext g; simp only [setO, mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨p, hp, h⟩, h2⟩; exact ⟨p, hp, h, h2⟩
  · rintro ⟨p, hp, h, h2⟩; exact ⟨⟨p, hp, h⟩, h2⟩

/-- **Measure of a merged list** (closed arcs). -/
theorem volume_setC {L : ArcL} (hL : Merged L) :
    volume (setC L ∩ Ico 0 (G : ℝ)) = ENNReal.ofReal (measure L) := by
  rw [setC_inter]
  exact (volume_merged (fun p => arcC p ∩ Ico 0 (G : ℝ)) (fun p hp => Ioo_sub_arcC p hp)
    (fun p hp => arcC_inter_sub hp) (fun p => (measurableSet_arcC p).inter measurableSet_Ico) L hL).1

/-- **Measure of a merged list** (open arcs). -/
theorem volume_setO {L : ArcL} (hL : Merged L) :
    volume (setO L ∩ Ico 0 (G : ℝ)) = ENNReal.ofReal (measure L) := by
  rw [setO_inter]
  exact (volume_merged (fun p => arcO p ∩ Ico 0 (G : ℝ)) (fun p hp => Ioo_sub_arcO p hp)
    (fun p hp => arcO_inter_sub hp) (fun p => (measurableSet_arcO p).inter measurableSet_Ico) L hL).1

lemma measurableSet_setC (L : ArcL) : MeasurableSet (setC L) := by
  have : setC L = ⋃ p ∈ L, arcC p := by
    ext g; simp [setC]
  rw [this]; exact MeasurableSet.biUnion (List.finite_toSet _).countable fun p _ => measurableSet_arcC p

lemma measurableSet_setO (L : ArcL) : MeasurableSet (setO L) := by
  have : setO L = ⋃ p ∈ L, arcO p := by
    ext g; simp [setO]
  rw [this]; exact MeasurableSet.biUnion (List.finite_toSet _).countable fun p _ => measurableSet_arcO p

/-! ### Periodicity and the reduction to `[0, G)` -/

lemma arcC_periodic (p : ℤ × ℤ) (g : ℝ) (j : ℤ) : g + j * G ∈ arcC p ↔ g ∈ arcC p := by
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨k + j, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k - j, by push_cast; linarith, by push_cast; linarith⟩

lemma setC_periodic (L : ArcL) (g : ℝ) (j : ℤ) : g + j * G ∈ setC L ↔ g ∈ setC L := by
  simp only [setC, mem_setOf_eq, arcC_periodic]

/-- Every real is congruent to a point of `[0, G)`. -/
lemma exists_red (g : ℝ) : ∃ j : ℤ, g + j * G ∈ Ico 0 (G : ℝ) := by
  have hG := G_pos
  refine ⟨-⌊g / G⌋, ?_, ?_⟩
  · have := Int.floor_le (g / G)
    rw [le_div_iff₀ hG] at this
    push_cast; linarith
  · have := Int.lt_floor_add_one (g / G)
    rw [div_lt_iff₀ hG] at this
    push_cast; linarith

/-- Membership in a normalized closed arc, for points of `[0, G)`. -/
lemma mem_arcC_red {p : ℤ × ℤ} (hp : NormArc p) {g : ℝ} (hg : g ∈ Ico 0 (G : ℝ)) :
    g ∈ arcC p ↔ ((p.1 : ℝ) ≤ g ∧ g ≤ p.2) ∨ (g = 0 ∧ p.2 = G) := by
  have hG := G_pos
  have e1 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have e2 : (p.2 : ℝ) ≤ G := by exact_mod_cast hp.2.2
  have e3 : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp.2.1
  obtain ⟨hg0, hgG⟩ := hg
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk0 : 0 ≤ k := by
      by_contra hc; push_neg at hc
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    have hk1 : k ≤ 1 := by
      by_contra hc; push_neg at hc
      have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      nlinarith
    interval_cases k
    · left; simp at h1 h2; exact ⟨h1, h2⟩
    · right; simp at h1 h2
      have hg : g = 0 := by nlinarith
      refine ⟨hg, ?_⟩
      have : (p.2 : ℝ) = G := by rw [hg] at h2; linarith
      exact_mod_cast this
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by simpa using h1, by simpa using h2⟩
    · have h2' : (p.2 : ℝ) = G := by exact_mod_cast h2
      refine ⟨1, ?_, ?_⟩
      · rw [h1]; simp; first | linarith | (have := hp.2.1; omega)
      · rw [h1]; simp; first | linarith | (have := hp.2.1; omega)

/-- The endpoints of the arcs of `L` (modulo `G`): a countable set. -/
def ends (L : ArcL) : Set ℝ := {g | ∃ p ∈ L, ∃ k : ℤ, g + k * G = p.1 ∨ g + k * G = p.2}

lemma ends_countable (L : ArcL) : (ends L).Countable := by
  have : ends L ⊆ ⋃ p ∈ L, ⋃ k : ℤ, ({(p.1 : ℝ) - k * G, (p.2 : ℝ) - k * G} : Set ℝ) := by
    rintro g ⟨p, hp, k, h | h⟩
    · simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff]
      exact ⟨p, hp, k, Or.inl (by linarith)⟩
    · simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff]
      exact ⟨p, hp, k, Or.inr (by linarith)⟩
  refine Set.Countable.mono this ?_
  exact Set.Countable.biUnion (List.finite_toSet _).countable fun p _ =>
    Set.countable_iUnion fun k => (Set.toFinite _).countable

/-! ### Complements -/

lemma complFrom_spec : ∀ (L : ArcL) (p : ℤ), 0 ≤ p → Merged L → (∀ a ∈ L, p ≤ a.1) →
    Merged (complFrom p L) ∧ (∀ q ∈ complFrom p L, p ≤ q.1) ∧
    (∀ g : ℝ, g ∈ Ico 0 (G : ℝ) → (p : ℝ) ≤ g → (∀ a ∈ L, ¬((a.1 : ℝ) ≤ g ∧ g ≤ a.2)) →
      ∃ q ∈ complFrom p L, (q.1 : ℝ) ≤ g ∧ g ≤ q.2) ∧
    (∀ q ∈ complFrom p L, ∀ g : ℝ, (q.1 : ℝ) ≤ g → g ≤ q.2 → ∀ a ∈ L, (a.1 : ℝ) ≤ g → g ≤ a.2 →
      g = a.1 ∨ g = a.2) := by
  intro L
  induction L with
  | nil =>
    intro p hp0 _ _
    unfold complFrom
    split_ifs with h
    · refine ⟨⟨hp0, h.le, le_rfl⟩, by simp, ?_, by simp⟩
      intro g hg hpg _
      exact ⟨(p, G), by simp, hpg, hg.2.le⟩
    · refine ⟨trivial, by simp, ?_, by simp⟩
      intro g hg hpg _
      exfalso
      have : (G : ℝ) ≤ p := by exact_mod_cast (not_lt.mp h)
      linarith [hg.2]
  | cons a rest ih =>
    intro p hp0 hL hp
    have ha : NormArc a := hL.norm a (by simp)
    have hrest : Merged rest := by
      cases rest with
      | nil => trivial
      | cons b r => exact hL.2.2
    have hpa : p ≤ a.1 := hp a (by simp)
    have hra : ∀ b ∈ rest, a.2 ≤ b.1 := Merged.head_le hL
    obtain ⟨m1, m2, m3, m4⟩ := ih a.2 (by have := ha.1; have := ha.2.1; omega) hrest hra
    unfold complFrom
    split_ifs with h
    · refine ⟨?_, ?_, ?_, ?_⟩
      · -- merged
        cases hc : complFrom a.2 rest with
        | nil => exact ⟨hp0, h.le, by have := ha.2.1; have := ha.2.2; omega⟩
        | cons q t =>
          rw [hc] at m1 m2
          refine ⟨⟨hp0, h.le, by have := ha.2.1; have := ha.2.2; omega⟩, ?_, m1⟩
          have := m2 q (by simp); have := ha.2.1; omega
      · intro q hq
        rcases List.mem_cons.mp hq with e | e
        · subst e; exact le_rfl
        · have := m2 q e; have := ha.2.1; omega
      · intro g hg hpg hnot
        by_cases hga : g < a.1
        · exact ⟨(p, a.1), by simp, hpg, hga.le⟩
        · push_neg at hga
          have hga2 : (a.2 : ℝ) < g := by
            by_contra hc; push_neg at hc
            exact hnot a (by simp) ⟨hga, hc⟩
          obtain ⟨q, hq, hq1, hq2⟩ := m3 g hg hga2.le (fun b hb => hnot b (by simp [hb]))
          exact ⟨q, by simp [hq], hq1, hq2⟩
      · intro q hq g hg1 hg2 b hb hb1 hb2
        have ea : (a.1 : ℝ) ≤ a.2 := by exact_mod_cast ha.2.1
        rcases List.mem_cons.mp hq with e | e
        · rw [e] at hg1 hg2
          simp only at hg1 hg2
          rcases List.mem_cons.mp hb with e' | e'
          · rw [e'] at hb1; left; rw [e']; linarith
          · have h1 := hra b e'
            have : (a.2 : ℝ) ≤ b.1 := by exact_mod_cast h1
            left; linarith
        · rcases List.mem_cons.mp hb with e' | e'
          · rw [e'] at hb2
            have h1 := m2 q e
            have : (a.2 : ℝ) ≤ q.1 := by exact_mod_cast h1
            right; rw [e']; linarith
          · exact m4 q e g hg1 hg2 b e' hb1 hb2
    · push_neg at h
      have hpa' : p = a.1 := le_antisymm hpa h
      refine ⟨m1, fun q hq => by have := m2 q hq; have := ha.2.1; omega, ?_, ?_⟩
      · intro g hg hpg hnot
        have hga2 : (a.2 : ℝ) < g := by
          by_contra hc; push_neg at hc
          exact hnot a (by simp) ⟨by rw [← hpa']; exact_mod_cast hpg, hc⟩
        obtain ⟨q, hq, hq1, hq2⟩ := m3 g hg hga2.le (fun b hb => hnot b (by simp [hb]))
        exact ⟨q, hq, hq1, hq2⟩
      · intro q hq g hg1 hg2 b hb hb1 hb2
        rcases List.mem_cons.mp hb with e' | e'
        · rw [e'] at hb2
          have h1 := m2 q hq
          have : (a.2 : ℝ) ≤ q.1 := by exact_mod_cast h1
          right; rw [e']; linarith
        · exact m4 q hq g hg1 hg2 b e' hb1 hb2

lemma compl_merged {O : ArcL} (hO : Merged O) : Merged (compl O) :=
  (complFrom_spec O 0 le_rfl hO (fun a ha => (hO.norm a ha).1)).1

/-- Points of `[0, G)` outside the closed arcs of `O` lie in the (closed) gaps. -/
lemma compl_cover {O : ArcL} (hO : Merged O) {g : ℝ} (hg : g ∈ Ico 0 (G : ℝ)) (h : g ∉ setC O) :
    g ∈ setC (compl O) := by
  obtain ⟨_, _, m3, _⟩ := complFrom_spec O 0 le_rfl hO (fun a ha => (hO.norm a ha).1)
  obtain ⟨q, hq, h1, h2⟩ := m3 g hg (by simpa using hg.1) (fun a ha hin =>
    h ⟨a, ha, (mem_arcC_red (hO.norm a ha) hg).mpr (Or.inl hin)⟩)
  exact ⟨q, hq, ⟨0, by simpa using h1, by simpa using h2⟩⟩

/-- The gaps meet the arcs only at endpoints. -/
lemma compl_disj {O : ArcL} (hO : Merged O) {g : ℝ} (hg : g ∈ Ico 0 (G : ℝ)) (h1 : g ∈ setC (compl O))
    (h2 : g ∈ setC O) : g ∈ ends O := by
  obtain ⟨m1, m2, _, m4⟩ := complFrom_spec O 0 le_rfl hO (fun a ha => (hO.norm a ha).1)
  obtain ⟨q, hq, hq'⟩ := h1
  obtain ⟨a, ha, ha'⟩ := h2
  have hqn : NormArc q := m1.norm q hq
  have han : NormArc a := hO.norm a ha
  rw [mem_arcC_red hqn hg] at hq'
  rw [mem_arcC_red han hg] at ha'
  rcases ha' with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rcases hq' with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rcases m4 q hq g q1 q2 a ha a1 a2 with e | e
      · exact ⟨a, ha, 0, Or.inl (by simp [e])⟩
      · exact ⟨a, ha, 0, Or.inr (by simp [e])⟩
    · -- g = 0 ∈ [a1, a2]: a1 = 0
      have : (a.1 : ℝ) = 0 := by have := (show (0:ℝ) ≤ a.1 by exact_mod_cast han.1); linarith
      exact ⟨a, ha, 0, Or.inl (by rw [q1, this]; simp)⟩
  · exact ⟨a, ha, 1, Or.inr (by rw [a1, a2]; simp)⟩

/-! ### Shifts -/

lemma foldArcs_spec (lo hi : ℤ × ℤ → ℤ) (l : ArcL) :
    (∀ p ∈ l.foldr (fun a acc => if lo a ≤ hi a then addArc (lo a) (hi a) acc else acc) [], NormArc p) ∧
    setC (l.foldr (fun a acc => if lo a ≤ hi a then addArc (lo a) (hi a) acc else acc) []) =
      {φ | ∃ a ∈ l, lo a ≤ hi a ∧ φ ∈ arcC (lo a, hi a)} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.foldr_cons]
    by_cases h : lo a ≤ hi a
    · rw [if_pos h]
      refine ⟨addArc_norm _ _ _ h ih1, ?_⟩
      rw [addArc_setC _ _ _ h, ih2]
      ext φ
      simp only [mem_union, mem_setOf_eq, List.mem_cons]
      constructor
      · rintro (hφ | ⟨b, hb, hb1, hb2⟩)
        · exact ⟨a, Or.inl rfl, h, hφ⟩
        · exact ⟨b, Or.inr hb, hb1, hb2⟩
      · rintro ⟨b, hb | hb, hb1, hb2⟩
        · subst hb; exact Or.inl hb2
        · exact Or.inr ⟨b, hb, hb1, hb2⟩
    · rw [if_neg h]
      refine ⟨ih1, ?_⟩
      rw [ih2]
      ext φ
      simp only [mem_setOf_eq, List.mem_cons]
      constructor
      · rintro ⟨b, hb, hb1, hb2⟩; exact ⟨b, Or.inr hb, hb1, hb2⟩
      · rintro ⟨b, hb | hb, hb1, hb2⟩
        · subst hb; exact absurd hb1 h
        · exact ⟨b, hb, hb1, hb2⟩

lemma shiftL_eq (l : ArcL) (g0 g1 : ℤ) (grow : Bool) :
    shiftL l g0 g1 grow = mergeArcs (l.foldr (fun a acc =>
      if (fun b : ℤ × ℤ => if grow then b.1 - g1 else b.1 - g0) a ≤
         (fun b : ℤ × ℤ => if grow then b.2 - g0 else b.2 - g1) a
      then addArc ((fun b : ℤ × ℤ => if grow then b.1 - g1 else b.1 - g0) a)
        ((fun b : ℤ × ℤ => if grow then b.2 - g0 else b.2 - g1) a) acc else acc) []) := rfl

lemma shiftL_spec (l : ArcL) (g0 g1 : ℤ) (grow : Bool) :
    Merged (shiftL l g0 g1 grow) ∧
    setC (shiftL l g0 g1 grow) = {φ | ∃ a ∈ l,
      (if grow then a.1 - g1 else a.1 - g0) ≤ (if grow then a.2 - g0 else a.2 - g1) ∧
      φ ∈ arcC (if grow then a.1 - g1 else a.1 - g0, if grow then a.2 - g0 else a.2 - g1)} := by
  rw [shiftL_eq]
  obtain ⟨h1, h2⟩ := foldArcs_spec (fun b : ℤ × ℤ => if grow then b.1 - g1 else b.1 - g0)
    (fun b : ℤ × ℤ => if grow then b.2 - g0 else b.2 - g1) l
  obtain ⟨m1, m2⟩ := mergeArcs_spec _ h1
  exact ⟨m2, m1.trans h2⟩

lemma shiftL_merged (l : ArcL) (g0 g1 : ℤ) (grow : Bool) : Merged (shiftL l g0 g1 grow) :=
  (shiftL_spec l g0 g1 grow).1

/-- Shrinking: a point of the shifted list is in `l` after every shift `γ ∈ [g0, g1]`. -/
lemma shiftL_shrink {l : ArcL} {g0 g1 : ℤ} {φ γ : ℝ} (hφ : φ ∈ setC (shiftL l g0 g1 false))
    (h0 : (g0 : ℝ) ≤ γ) (h1 : γ ≤ g1) : φ + γ ∈ setC l := by
  rw [(shiftL_spec l g0 g1 false).2] at hφ
  obtain ⟨a, ha, _, k, hk1, hk2⟩ := hφ
  simp only [Bool.false_eq_true, ↓reduceIte] at hk1 hk2
  push_cast at hk1 hk2
  exact ⟨a, ha, k, by linarith, by linarith⟩

/-- Growing: a point whose shift by some `γ ∈ [g0, g1]` is in `l` is in the shifted list. -/
lemma shiftL_grow {l : ArcL} {g0 g1 : ℤ} (hg : g0 ≤ g1) (hl : ∀ p ∈ l, p.1 ≤ p.2) {φ γ : ℝ}
    (hφ : φ + γ ∈ setC l) (h0 : (g0 : ℝ) ≤ γ) (h1 : γ ≤ g1) : φ ∈ setC (shiftL l g0 g1 true) := by
  rw [(shiftL_spec l g0 g1 true).2]
  obtain ⟨a, ha, k, hk1, hk2⟩ := hφ
  refine ⟨a, ha, ?_, k, ?_, ?_⟩
  · simp only [↓reduceIte]; have := hl a ha; omega
  · simp only [↓reduceIte]; push_cast; linarith
  · simp only [↓reduceIte]; push_cast; linarith

/-! ### Intersections -/

lemma merge_sorted {A B : ArcL} (hA : Merged A) (hB : Merged B) :
    SortedL (List.merge A B arcLe) := by
  have hs := List.sorted_merge arcLe_trans arcLe_total A B
    ((Merged.sortedL hA).imp (fun h => by simpa [arcLe] using h))
    ((Merged.sortedL hB).imp (fun h => by simpa [arcLe] using h))
  exact hs.imp (fun h => by simpa [arcLe] using h)

/-- **Measure of the intersection of two merged lists.** -/
theorem volume_inter {A B : ArcL} (hA : Merged A) (hB : Merged B) :
    (volume (setC A ∩ setC B ∩ Ico 0 (G : ℝ))).toReal = interM A B := by
  have hm := List.merge_perm_append (xs := A) (ys := B) (le := arcLe)
  have hn : ∀ p ∈ List.merge A B arcLe, NormArc p := by
    intro p hp
    rcases List.mem_append.mp (hm.mem_iff.mp hp) with h | h
    · exact hA.norm p h
    · exact hB.norm p h
  obtain ⟨e1, e2⟩ := coalesce_spec _ _ le_rfl (merge_sorted hA hB) hn
  have hU : setC (coalesce (List.merge A B arcLe)) = setC A ∪ setC B := by
    rw [e1, setC_perm hm]
    ext g; simp [setC, or_and_right, exists_or]
  have vA := volume_setC hA
  have vB := volume_setC hB
  have vU := volume_setC e2
  rw [hU] at vU
  have key := measure_union_add_inter (μ := volume) (setC A ∩ Ico 0 (G : ℝ))
    ((measurableSet_setC B).inter measurableSet_Ico) (t := setC B ∩ Ico 0 (G : ℝ))
  have hUi : (setC A ∩ Ico 0 (G : ℝ)) ∪ (setC B ∩ Ico 0 (G : ℝ)) = (setC A ∪ setC B) ∩ Ico 0 (G : ℝ) := by
    rw [union_inter_distrib_right]
  have hIi : (setC A ∩ Ico 0 (G : ℝ)) ∩ (setC B ∩ Ico 0 (G : ℝ)) = setC A ∩ setC B ∩ Ico 0 (G : ℝ) := by
    ext g; simp [and_assoc, and_left_comm]
  rw [hUi, hIi, vU, vA, vB] at key
  have mA := measure_nonneg_of_norm A hA.norm
  have mB := measure_nonneg_of_norm B hB.norm
  have mU := measure_nonneg_of_norm _ e2.norm
  have hfin : volume (setC A ∩ setC B ∩ Ico 0 (G : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_add ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by exact_mod_cast mU),
    ENNReal.toReal_ofReal (by exact_mod_cast mA), ENNReal.toReal_ofReal (by exact_mod_cast mB)] at this
  unfold interM
  push_cast
  linarith

end FourteenCover.CA
