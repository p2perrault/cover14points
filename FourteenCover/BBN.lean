import FourteenCover.BB

/-!
# The branch and bound with bounded boxes

The same as `BB.lean`, with the overlap interface `OvlSpecN` required only for boxes of base
intervals below `NB` (the boxes of the branch and bound stay below `NB`).
-/

noncomputable section

open Set MeasureTheory
open scoped Real ENNReal

namespace FourteenCover

open FourteenCover.CK FourteenCover.CA

/-- The overlap bounds of the engines are valid (boxes below `NB`). -/
def OvlSpecN : Prop :=
  ∀ x y z : ℕ × ℕ, ∀ e ∈ engines, x.2 < NB → y.2 < NB → z.2 < NB → ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → v ≠ w →
    ‖v‖ < 52 → ‖w‖ < 52 → ‖w - v‖ < 52 →
    x.1 ≤ bidx ‖v‖ → bidx ‖v‖ ≤ x.2 → y.1 ≤ bidx ‖w‖ → bidx ‖w‖ ≤ y.2 →
    z.1 ≤ bidx ‖w - v‖ → bidx ‖w - v‖ ≤ z.2 → (apexP x y z e.1 e.2 : ℝ) / 2 ^ 35 ≤ Obar v w

lemma goodBox_ovlN {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpecN) {a0 a1 b0 b1 c0 c1 : ℕ}
    {e : ℤ × ℤ} (he : e ∈ engines) (hA1 : a1 < NB) (hB1 : b1 < NB) (hC1 : c1 < NB)
    (h : leT (2 * (rangeMax av a0 a1 + rangeMax av b0 b1 + rangeMax av c0 c1)
      - apexP (a0, a1) (b0, b1) (c0, c1) e.1 e.2 - apexP (a0, a1) (c0, c1) (b0, b1) e.1 e.2
      - apexP (b0, b1) (c0, c1) (a0, a1) e.1 e.2) = true) :
    GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ hQS hPS h1 h2 h3 ha0 ha1 hb0 hb1 hc0 hc1
  have e0 := TT_le_first hfo hPQ h1 h2 h3 ha0 ha1 hb0 hb1 hc0 hc1
  obtain ⟨h0, hq, hs, _, _, _⟩ := tri_facts hPQ h1 h2 h3
  have nPQ : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
  have nPS : S - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPS)
  have nQS : S - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hQS)
  -- apex P: v = Q − P, w = S − P, w − v = S − Q
  have o1 := hov (a0, a1) (b0, b1) (c0, c1) e he hA1 hB1 hC1 (Q - P) (S - P) nPQ nPS
    (fun h => hQS (by linear_combination h)) hq hs (by rw [show S - P - (Q - P) = S - Q by ring]; exact h3)
    ha0 ha1 hb0 hb1 (by rw [show S - P - (Q - P) = S - Q by ring]; exact hc0)
    (by rw [show S - P - (Q - P) = S - Q by ring]; exact hc1)
  -- apex Q: v = P − Q, w = S − Q, w − v = S − P
  have o2 := hov (a0, a1) (c0, c1) (b0, b1) e he hA1 hC1 hB1 (P - Q) (S - Q) (by rwa [← norm_pos_iff, norm_sub_rev, norm_pos_iff])
    nQS (fun h => hPS (by linear_combination h)) (by rw [norm_sub_rev]; exact hq) h3
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hs)
    (by rw [norm_sub_rev]; exact ha0) (by rw [norm_sub_rev]; exact ha1) hc0 hc1
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hb0)
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hb1)
  -- apex S: v = P − S, w = Q − S, w − v = Q − P
  have o3 := hov (b0, b1) (c0, c1) (a0, a1) e he hB1 hC1 hA1 (P - S) (Q - S)
    (by rwa [← norm_pos_iff, norm_sub_rev, norm_pos_iff]) (by rwa [← norm_pos_iff, norm_sub_rev, norm_pos_iff])
    (fun h => hPQ (by linear_combination h)) (by rw [norm_sub_rev]; exact hs) (by rw [norm_sub_rev]; exact h3)
    (by rw [show Q - S - (P - S) = Q - P by ring]; exact hq)
    (by rw [norm_sub_rev]; exact hb0) (by rw [norm_sub_rev]; exact hb1)
    (by rw [norm_sub_rev]; exact hc0) (by rw [norm_sub_rev]; exact hc1)
    (by rw [show Q - S - (P - S) = Q - P by ring]; exact ha0)
    (by rw [show Q - S - (P - S) = Q - P by ring]; exact ha1)
  have := leT_spec h
  unfold TT
  push_cast at this e0
  simp only [sub_div] at this
  linarith

theorem bbG_soundN {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpecN) (ws : ℤ) :
    ∀ (fuel : ℕ) (c : Cache) (a0 a1 b0 b1 c0 c1 : ℕ), CacheOK c → a1 < NB → b1 < NB → c1 < NB →
      BSpec a0 a1 b0 b1 c0 c1 (bbG av ws fuel c a0 a1 b0 b1 c0 c1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c a0 a1 b0 b1 c0 c1 hc ha1 hb1 hc1
    rw [bbG]
    exact BSpec_false hc
  | succ n ih =>
    intro c a0 a1 b0 b1 c0 c1 hc ha1 hb1 hc1
    rw [bbG]
    dsimp only
    refine BSpec_ite (fun g1 => BSpec_true hc ?_) (fun _ => BSpec_tighten ?_)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at g1
      rcases g1 with g | g
      · exact goodBox_of_ab g
      · exact goodBox_of_bc g
    -- the tightened box
    have ha1' : min a1 b1 < NB := lt_of_le_of_lt (min_le_left _ _) ha1
    have hb1' : min b1 c1 < NB := lt_of_le_of_lt (min_le_left _ _) hb1
    generalize max b0 a0 = b0' at *
    generalize max c0 b0' = c0' at *
    generalize min a1 b1 = a1' at *
    generalize min b1 c1 = b1' at *
    refine BSpec_ite (fun g2 => BSpec_true hc (goodBox_of_empty ?_)) (fun hne => ?_)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at g2
      omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hne
    refine BSpec_ite (fun g3 => BSpec_true hc (goodBox_of_tri g3)) (fun _ => ?_)
    refine BSpec_ite (fun g4 => BSpec_true hc (goodBox_first hfo g4)) (fun _ => ?_)
    split
    · next c' heq =>
      obtain ⟨h1, h2⟩ := tryBox_spec hc heq
      obtain ⟨e, he, hl⟩ := h1 rfl
      exact BSpec_true h2 (goodBox_ovlN hfo hov he ha1' hb1' hc1 hl)
    · next c' heq =>
      have hc' := (tryBox_spec hc heq).2
      simp only at hc'
      refine BSpec_ite (fun _ => BSpec_false hc') (fun _ => ?_)
      refine BSpec_ite (fun _ => ?_) (fun _ => BSpec_ite (fun _ => ?_) (fun _ => ?_))
      · -- split a
        split
        · next c'' heq2 =>
          have := ih c' a0 ((a0 + a1') / 2) b0' b1' c0' c1 hc' (by omega) hb1' hc1
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 ((a0 + a1') / 2) b0' b1' c0' c1 hc' (by omega) hb1' hc1
          rw [heq2] at h1
          have h2 := ih c'' ((a0 + a1') / 2 + 1) a1' b0' b1' c0' c1 h1.2 ha1' hb1' hc1
          exact ⟨fun hr => goodBox_split_a _ (h1.1 rfl) (h2.1 hr), h2.2⟩
      · -- split b
        split
        · next c'' heq2 =>
          have := ih c' a0 a1' b0' ((b0' + b1') / 2) c0' c1 hc' ha1' (by omega) hc1
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 a1' b0' ((b0' + b1') / 2) c0' c1 hc' ha1' (by omega) hc1
          rw [heq2] at h1
          have h2 := ih c'' a0 a1' ((b0' + b1') / 2 + 1) b1' c0' c1 h1.2 ha1' hb1' hc1
          exact ⟨fun hr => goodBox_split_b _ (h1.1 rfl) (h2.1 hr), h2.2⟩
      · -- split c
        split
        · next c'' heq2 =>
          have := ih c' a0 a1' b0' b1' c0' ((c0' + c1) / 2) hc' ha1' hb1' (by omega)
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 a1' b0' b1' c0' ((c0' + c1) / 2) hc' ha1' hb1' (by omega)
          rw [heq2] at h1
          have h2 := ih c'' a0 a1' b0' b1' ((c0' + c1) / 2 + 1) c1 h1.2 ha1' hb1' hc1
          exact ⟨fun hr => goodBox_split_c _ (h1.1 rfl) (h2.1 hr), h2.2⟩

/-- **The key inequality**, from valid first-order values, valid overlap bounds and the checks of
slices covering all largest sides. -/
theorem keyIneq_ofN {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpecN) (slices : List (ℕ × ℕ))
    (hslN : ∀ s ∈ slices, s.2 < NB)
    (hcov : ∀ k < NB, ∃ s ∈ slices, s.1 ≤ k ∧ k ≤ s.2)
    (hbb : ∀ s ∈ slices, bbCheck av s.1 s.2 = true) : KeyIneq := by
  intro P Q S hPQ hQS hPS d1 d2 d3
  obtain ⟨P', Q', S', h1, h2, h3, o1, o2, d, hT⟩ := exists_sorted P Q S hPQ hQS hPS d1 d2 d3
  change TT P Q S ≤ tstar
  rw [← hT]
  obtain ⟨h0, hq, hs, _, _, _⟩ := tri_facts h1 o1 o2 d
  obtain ⟨sl, hsl, hk1, hk2⟩ := hcov (bidx ‖S' - Q'‖) (bidx_lt (norm_nonneg _) d)
  have hchk := hbb sl hsl
  unfold bbCheck at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hg := (bbG_soundN hfo hov 8000 400 Cache.empty 0 (NB - 1) 0 (NB - 1) sl.1 sl.2 CacheOK_empty
    (by unfold NB; norm_num) (by unfold NB; norm_num) (hslN sl hsl)).1 hchk.2
  exact hg P' Q' S' h1 h2 h3 o1 o2 d (Nat.zero_le _) (by have := bidx_lt (norm_nonneg _) hq; omega)
    (Nat.zero_le _) (by have := bidx_lt (norm_nonneg _) hs; omega) hk1 hk2

end FourteenCover
