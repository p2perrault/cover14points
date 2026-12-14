/-
# Splitting into groups and the main theorem (Section 2 of the paper)

* `Coverable S`: there is a finite set of centres at mutual distance `≥ 2` (closed unit disks with
  pairwise disjoint interiors) such that every point of `S` is within `1` of a centre, and every
  centre is within `1` of a point of `S`;
* `coverable_union` (Lemma 2.1, splitting): two coverable sets at distance `≥ 4` from each other have
  a coverable union;
* `reach`: the points reachable from `a` by chains of steps `< 4`; if `S` cannot be split, every
  point of `S` is reachable in at most `|S| − 1` steps, so the diameter of `S` is `< 4 (|S| − 1)`;
* `fourteen_points_of_key`: from the key inequality, every set of at most fourteen points is coverable.

Everything in this file is proved (no `sorry`); the key inequality is a hypothesis.
-/
import FourteenCover.Average

noncomputable section

open Finset
open scoped Classical

namespace FourteenCover

/-- `S` can be covered by closed unit disks with pairwise disjoint interiors (centres at mutual
distance at least `2`), each of which contains a point of `S`. -/
def Coverable (S : Finset ℂ) : Prop :=
  ∃ C : Finset ℂ, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ ‖a - b‖) ∧ (∀ p ∈ S, ∃ a ∈ C, ‖p - a‖ ≤ 1) ∧
    (∀ a ∈ C, ∃ p ∈ S, ‖p - a‖ ≤ 1)

/-- **Lemma 2.1 (splitting).** -/
lemma coverable_union {A B : Finset ℂ} (hA : Coverable A) (hB : Coverable B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, 4 ≤ ‖a - b‖) : Coverable (A ∪ B) := by
  obtain ⟨CA, hCA1, hCA2, hCA3⟩ := hA
  obtain ⟨CB, hCB1, hCB2, hCB3⟩ := hB
  have hfar : ∀ a ∈ CA, ∀ b ∈ CB, 2 ≤ ‖a - b‖ := by
    intro a ha b hb
    obtain ⟨p, hp, hpa⟩ := hCA3 a ha
    obtain ⟨q, hq, hqb⟩ := hCB3 b hb
    have h4 := hAB p hp q hq
    have : ‖p - q‖ ≤ ‖p - a‖ + ‖a - b‖ + ‖b - q‖ := by
      calc ‖p - q‖ = ‖(p - a) + (a - b) + (b - q)‖ := by congr 1; ring
        _ ≤ ‖(p - a) + (a - b)‖ + ‖b - q‖ := norm_add_le _ _
        _ ≤ ‖p - a‖ + ‖a - b‖ + ‖b - q‖ := by gcongr; exact norm_add_le _ _
    rw [← norm_neg (b - q), neg_sub] at this
    linarith
  refine ⟨CA ∪ CB, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hCA1 a ha b hb hab
    · exact hfar a ha b hb
    · rw [← norm_neg, neg_sub]; exact hfar b hb a ha
    · exact hCB1 a ha b hb hab
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨a, ha, h⟩ := hCA2 p hp; exact ⟨a, mem_union_left _ ha, h⟩
    · obtain ⟨a, ha, h⟩ := hCB2 p hp; exact ⟨a, mem_union_right _ ha, h⟩
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨p, hp, h⟩ := hCA3 a ha; exact ⟨p, mem_union_left _ hp, h⟩
    · obtain ⟨p, hp, h⟩ := hCB3 a ha; exact ⟨p, mem_union_right _ hp, h⟩

/-- A rigid cover of an enumeration of `S` gives a covering of `S`. -/
lemma coverable_of_rigidCover (S : Finset ℂ) {m : ℕ} (p : Fin m → ℂ) (hpS : ∀ k, p k ∈ S)
    (hSp : ∀ x ∈ S, ∃ k, p k = x) (h : RigidCover p) : Coverable S := by
  obtain ⟨α, c, hcov⟩ := h
  choose mm ll hml using hcov
  refine ⟨univ.image fun k => c + rot α (latticePt (mm k) (ll k)), ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨k, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    have hne : (mm k, ll k) ≠ (mm j, ll j) := by
      intro he
      simp only [Prod.mk.injEq] at he
      apply hab
      rw [he.1, he.2]
    calc (2 : ℝ) ≤ ‖latticePt (mm k) (ll k) - latticePt (mm j) (ll j)‖ := two_le_dist_latticePt hne
      _ = ‖rot α (latticePt (mm k) (ll k) - latticePt (mm j) (ll j))‖ := (norm_rot _ _).symm
      _ = ‖c + rot α (latticePt (mm k) (ll k)) - (c + rot α (latticePt (mm j) (ll j)))‖ := by
        rw [rot_sub]
        congr 1
        ring
  · intro x hx
    obtain ⟨k, rfl⟩ := hSp x hx
    exact ⟨_, mem_image_of_mem _ (mem_univ k), hml k⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp ha
    exact ⟨p k, hpS k, hml k⟩

/-! ### Reachability by steps of length `< 4` -/

/-- The points of `S` reachable from `a` in at most `k` steps of length `< 4` inside `S`. -/
def reach (S : Finset ℂ) (a : ℂ) : ℕ → Finset ℂ
  | 0 => {a}
  | k + 1 => reach S a k ∪ S.filter fun b => ∃ c ∈ reach S a k, ‖b - c‖ < 4

lemma reach_mono (S : Finset ℂ) (a : ℂ) (k : ℕ) : reach S a k ⊆ reach S a (k + 1) :=
  subset_union_left

lemma reach_subset {S : Finset ℂ} {a : ℂ} (ha : a ∈ S) (k : ℕ) : reach S a k ⊆ S := by
  induction k with
  | zero => simpa [reach] using ha
  | succ k ih =>
    simp only [reach]
    exact union_subset ih (filter_subset _ _)

lemma reach_dist (S : Finset ℂ) (a : ℂ) (k : ℕ) :
    ∀ b ∈ reach S a k, b = a ∨ ‖b - a‖ < 4 * k := by
  induction k with
  | zero => intro b hb; simp [reach] at hb; exact Or.inl hb
  | succ k ih =>
    intro b hb
    simp only [reach, mem_union, mem_filter] at hb
    rcases hb with hb | ⟨-, c, hc, hbc⟩
    · rcases ih b hb with h | h
      · exact Or.inl h
      · right; push_cast; linarith
    · right
      have hca : ‖c - a‖ ≤ 4 * k := by
        rcases ih c hc with h | h
        · rw [h, sub_self, norm_zero]; positivity
        · exact h.le
      calc ‖b - a‖ = ‖(b - c) + (c - a)‖ := by congr 1; ring
        _ ≤ ‖b - c‖ + ‖c - a‖ := norm_add_le _ _
        _ < 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- `S` cannot be split into two nonempty parts at distance `≥ 4` from each other. -/
def Unsplittable (S : Finset ℂ) : Prop :=
  ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ c ∈ A, ∃ b ∈ S, b ∉ A ∧ ‖b - c‖ < 4

lemma mem_reach_self (S : Finset ℂ) (a : ℂ) (k : ℕ) : a ∈ reach S a k := by
  induction k with
  | zero => simp [reach]
  | succ k ih => exact reach_mono S a k ih

lemma card_reach (S : Finset ℂ) (hS : Unsplittable S) {a : ℂ} (ha : a ∈ S) (k : ℕ) :
    min (k + 1) S.card ≤ (reach S a k).card := by
  induction k with
  | zero =>
    simp only [reach, card_singleton, zero_add]
    exact min_le_left _ _
  | succ k ih =>
    by_cases hk : reach S a k = S
    · have h1 : reach S a (k + 1) = S :=
        Finset.Subset.antisymm (reach_subset ha _)
          (fun x hx => reach_mono S a k (by rw [hk]; exact hx))
      rw [h1]; exact min_le_right _ _
    · obtain ⟨c, hc, b, hbS, hbn, hbc⟩ :=
        hS (reach S a k) (reach_subset ha k) ⟨a, mem_reach_self S a k⟩ hk
      have hb : b ∈ reach S a (k + 1) := by
        simp only [reach, mem_union, mem_filter]
        exact Or.inr ⟨hbS, c, hc, hbc⟩
      have hss : reach S a k ⊂ reach S a (k + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨reach_mono S a k, fun h => hbn (h ▸ hb)⟩
      have hlt := Finset.card_lt_card hss
      have : min (k + 1 + 1) S.card ≤ min (k + 1) S.card + 1 := by omega
      omega

/-- If `S` cannot be split and has at most fourteen points, its diameter is `< 52`. -/
lemma reach_eq_of_card_le {S : Finset ℂ} (hS : Unsplittable S) {a : ℂ} (ha : a ∈ S) {k : ℕ}
    (hk : S.card ≤ k + 1) : reach S a k = S := by
  have hc := card_reach S hS ha k
  apply Finset.eq_of_subset_of_card_le (reach_subset ha k)
  rw [min_eq_right hk] at hc
  exact hc

lemma dist_lt_of_unsplittable {S : Finset ℂ} (hS : Unsplittable S) (h14 : S.card ≤ 14)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : ‖b - a‖ < 52 := by
  have heq := reach_eq_of_card_le hS ha (k := 13) h14
  have hb' : b ∈ reach S a 13 := by rw [heq]; exact hb
  rcases reach_dist S a 13 b hb' with h | h
  · rw [h, sub_self, norm_zero]; norm_num
  · have : (4 : ℝ) * ((13 : ℕ) : ℝ) = 52 := by norm_num
    linarith

/-- **Theorem 1.2 from the key inequality.** Every set of at most fourteen points is coverable. -/
theorem coverable_of_key (hkey : KeyIneq) : ∀ S : Finset ℂ, S.card ≤ 14 → Coverable S := by
  intro S
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S
  intro h14
  by_cases hsp : Unsplittable S
  · -- one group: Theorem 1.1
    let p : Fin S.card → ℂ := fun k => (S.equivFin.symm k : ℂ)
    have hpinj : Function.Injective p := fun a b hab =>
      S.equivFin.symm.injective (Subtype.ext hab)
    have hpS : ∀ k, p k ∈ S := fun k => (S.equivFin.symm k).2
    have hSp : ∀ x ∈ S, ∃ k, p k = x := fun x hx => ⟨S.equivFin ⟨x, hx⟩, by simp [p]⟩
    have hdiam : ∀ i j, ‖p i - p j‖ < 52 := fun i j =>
      dist_lt_of_unsplittable hsp (hn ▸ h14) (hpS j) (hpS i)
    exact coverable_of_rigidCover S p hpS hSp
      (rigidCover_of_key_injective hkey (hn ▸ h14) p hpinj hdiam)
  · -- two groups at distance ≥ 4
    simp only [Unsplittable, not_forall, not_exists, not_and, not_lt] at hsp
    obtain ⟨A, hAS, hAne, hAneS, hfar⟩ := hsp
    have hA : A.card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAneS⟩)
    have hB : (S \ A).card < n := by
      rw [← hn, Finset.card_sdiff hAS]
      have := Finset.card_pos.mpr hAne
      have := Finset.card_le_card hAS
      omega
    have hcA := ih A.card hA A rfl (by omega)
    have hcB := ih (S \ A).card hB (S \ A) rfl (by omega)
    have hAB : ∀ a ∈ A, ∀ b ∈ S \ A, 4 ≤ ‖a - b‖ := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rw [← norm_neg, neg_sub]
      exact hfar a ha b hb.1 hb.2
    have := coverable_union hcA hcB hAB
    rwa [Finset.union_sdiff_of_subset hAS] at this

/-- **Main theorem (conditional on the key inequality).** Any set of at most fourteen points of the
plane can be covered by closed unit disks with pairwise disjoint interiors. -/
theorem fourteen_points_of_key (hkey : KeyIneq) (S : Finset ℂ) (hS : S.card ≤ 14) :
    ∃ C : Finset ℂ, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 2 ≤ ‖a - b‖) ∧ ∀ p ∈ S, ∃ a ∈ C, ‖p - a‖ ≤ 1 := by
  obtain ⟨C, h1, h2, -⟩ := coverable_of_key hkey S hS
  exact ⟨C, h1, h2⟩

end FourteenCover
