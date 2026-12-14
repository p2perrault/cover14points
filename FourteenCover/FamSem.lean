import FourteenCover.DiskArcs
import FourteenCover.Lattice

/-!
# Semantics of `family`: arcs of the lattice translates of a disk family

For a predicate `F r c t` (admissible radius `r`, centre `c`, disk radius `t`):
* inner lists: every point of the arcs lies in some closed disk `D(c + λ, t)`;
* outer lists: every point outside the arcs lies strictly outside all closed disks `D(c + λ, t)`.
-/

noncomputable section

open Set
open scoped Real

namespace FourteenCover.CA

open FourteenCover (latticePt)
open FourteenCover.T64 (ang)

/-- Inner property of `g` for the translate `latticePt m n`. -/
def InL (F : ℝ → ℂ → ℝ → Prop) (m n : ℤ) (g : ℝ) : Prop :=
  ∀ r c t, F r c t → ‖ptR r g - (c + latticePt m n)‖ ≤ t

/-- Outer property of `g` for the translate `latticePt m n`. -/
def OutL (F : ℝ → ℂ → ℝ → Prop) (m n : ℤ) (g : ℝ) : Prop :=
  ∀ r c t, F r c t → t < ‖ptR r g - (c + latticePt m n)‖

/-- Invariant of the inner accumulator. -/
def InnerOK (F : ℝ → ℂ → ℝ → Prop) : Option ArcL → Prop
  | none => ∀ g r c t, F r c t → ∃ m n : ℤ, ‖ptR r g - (c + latticePt m n)‖ ≤ t
  | some l => (∀ p ∈ l, NormArc p) ∧ ∀ g ∈ setC l, ∀ r c t, F r c t →
      ∃ m n : ℤ, ‖ptR r g - (c + latticePt m n)‖ ≤ t

/-- Invariant of the outer accumulator, for the processed translates `S`. -/
def OuterOK (F : ℝ → ℂ → ℝ → Prop) (S : ℤ → ℤ → Prop) : Option ArcL → Prop
  | none => True
  | some l => (∀ p ∈ l, NormArc p) ∧ ∀ g, g ∉ setC l → ∀ m n, S m n → OutL F m n g

/-- Specification of the arcs of one translate. -/
def InstOK (F : ℝ → ℂ → ℝ → Prop) (m n : ℤ) (wi wo : Bool) (d : DArc) : Prop :=
  (wi = true → (d.it = 2 → ∀ g, InL F m n g) ∧
      (d.it = 1 → d.ia ≤ d.ib ∧ ∀ g ∈ arcC (d.ia, d.ib), InL F m n g)) ∧
  (wo = true → d.ot ≤ 2 ∧ (d.ot = 0 → ∀ g, OutL F m n g) ∧
      (d.ot = 1 → d.oa ≤ d.ob ∧ ∀ g, g ∉ arcC (d.oa, d.ob) → OutL F m n g))

lemma InnerOK_nil (F : ℝ → ℂ → ℝ → Prop) : InnerOK F (some []) := ⟨by simp, by simp [setC]⟩

lemma OuterOK_nil (F : ℝ → ℂ → ℝ → Prop) (S : ℤ → ℤ → Prop) : OuterOK F (fun _ _ => False) (some []) :=
  ⟨by simp, fun _ _ _ _ h => h.elim⟩

lemma OuterOK_mono {F : ℝ → ℂ → ℝ → Prop} {S S' : ℤ → ℤ → Prop} (h : ∀ m n, S' m n → S m n) :
    ∀ {o : Option ArcL}, OuterOK F S o → OuterOK F S' o
  | none, _ => trivial
  | some _, ⟨h1, h2⟩ => ⟨h1, fun g hg m n hs => h2 g hg m n (h m n hs)⟩

/-- The update of the inner accumulator (as in `famRow`). -/
def stepI (d : DArc) (ins : Option ArcL) : Option ArcL :=
  match ins with
  | none => none
  | some l => if d.it == 2 then none else if d.it == 1 then some (addArc d.ia d.ib l) else some l

/-- The update of the outer accumulator. -/
def stepO (d : DArc) (outs : Option ArcL) : Option ArcL :=
  match outs with
  | none => none
  | some l => if d.ot == 2 then none else if d.ot == 1 then some (addArc d.oa d.ob l) else some l

/-- One step of the inner accumulator. -/
lemma step_ins {F : ℝ → ℂ → ℝ → Prop} {m n : ℤ} {wi wo : Bool} {d : DArc} (hwi : wi = true)
    (hd : InstOK F m n wi wo d) {ins : Option ArcL} (h : InnerOK F ins) :
    InnerOK F (stepI d ins) := by
  unfold stepI
  obtain ⟨hi2, hi1⟩ := hd.1 hwi
  cases ins with
  | none => exact h
  | some l =>
    obtain ⟨hn, hl⟩ := h
    simp only
    by_cases c2 : d.it = 2
    · rw [if_pos (by simp [c2])]
      intro g r c t hF
      exact ⟨m, n, hi2 c2 g r c t hF⟩
    rw [if_neg (by simp [c2])]
    by_cases c1 : d.it = 1
    · rw [if_pos (by simp [c1])]
      obtain ⟨hab, harc⟩ := hi1 c1
      refine ⟨addArc_norm _ _ _ hab hn, fun g hg r c t hF => ?_⟩
      rw [addArc_setC _ _ _ hab] at hg
      rcases hg with hg | hg
      · exact ⟨m, n, harc g hg r c t hF⟩
      · exact hl g hg r c t hF
    · rw [if_neg (by simp [c1])]
      exact ⟨hn, hl⟩

/-- One step of the outer accumulator. -/
lemma step_outs {F : ℝ → ℂ → ℝ → Prop} {m n : ℤ} {wi wo : Bool} {d : DArc} (hwo : wo = true)
    (hd : InstOK F m n wi wo d) {S : ℤ → ℤ → Prop} {outs : Option ArcL} (h : OuterOK F S outs) :
    OuterOK F (fun m' n' => S m' n' ∨ (m' = m ∧ n' = n)) (stepO d outs) := by
  unfold stepO
  obtain ⟨hle, ho0, ho1⟩ := hd.2 hwo
  cases outs with
  | none => trivial
  | some l =>
    obtain ⟨hn, hl⟩ := h
    simp only
    by_cases c2 : d.ot = 2
    · rw [if_pos (by simp [c2])]; trivial
    rw [if_neg (by simp [c2])]
    by_cases c1 : d.ot = 1
    · rw [if_pos (by simp [c1])]
      obtain ⟨hab, harc⟩ := ho1 c1
      refine ⟨addArc_norm _ _ _ hab hn, fun g hg m' n' hs => ?_⟩
      rw [addArc_setC _ _ _ hab] at hg
      simp only [mem_union, not_or] at hg
      rcases hs with hs | ⟨rfl, rfl⟩
      · exact hl g hg.2 m' n' hs
      · exact harc g hg.1
    · rw [if_neg (by simp [c1])]
      have c0 : d.ot = 0 := by omega
      refine ⟨hn, fun g hg m' n' hs => ?_⟩
      rcases hs with hs | ⟨rfl, rfl⟩
      · exact hl g hg m' n' hs
      · exact ho0 c0 g

/-- The arcs computed by `famRow` for the translate `(m, j)`. -/
def rowD (r1 r2 x0 x1 yy0 yy1 tlo thi j : ℤ) (wi wo : Bool) (dir : Option (ℤ × ℤ)) (m : ℤ) : DArc :=
  match dir with
  | some (th0, th1) =>
    if j == 0 && m == 0 then dirArcs r1 r2 tlo thi th0 th1 wi wo
    else diskArcs r1 r2 (x0 + (2 * m + j) * SC) (x1 + (2 * m + j) * SC) yy0 yy1 tlo thi wi wo
  | none => diskArcs r1 r2 (x0 + (2 * m + j) * SC) (x1 + (2 * m + j) * SC) yy0 yy1 tlo thi wi wo

lemma famRow_succ (r1 r2 x0 x1 yy0 yy1 tlo thi j : ℤ) (wi wo : Bool) (dir : Option (ℤ × ℤ)) (m : ℤ)
    (n : ℕ) (ins outs : Option ArcL) :
    famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m (n + 1) ins outs =
      famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir (m + 1) n
        (stepI (rowD r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m) ins)
        (stepO (rowD r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m) outs) := by
  rcases dir with _ | ⟨th0, th1⟩ <;> rfl

/-- **`famRow`**: processing the translates `m ∈ [m, m + n)` of row `j`. -/
theorem famRow_spec {F : ℝ → ℂ → ℝ → Prop} (r1 r2 x0 x1 yy0 yy1 tlo thi j : ℤ) (wi wo : Bool)
    (dir : Option (ℤ × ℤ)) :
    ∀ (n : ℕ) (m : ℤ) (ins outs : Option ArcL) (S : ℤ → ℤ → Prop),
    (∀ m', m ≤ m' → m' < m + n → InstOK F m' j wi wo (rowD r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m')) →
    (wi = true → InnerOK F ins) → (wo = true → OuterOK F S outs) →
    (wi = true → InnerOK F (famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m n ins outs).1) ∧
    (wo = true → OuterOK F (fun m' n' => S m' n' ∨ (n' = j ∧ m ≤ m' ∧ m' < m + n))
      (famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m n ins outs).2)
  | 0, m, ins, outs, S, _, hi, ho => by
    unfold famRow
    exact ⟨hi, fun hwo => OuterOK_mono (fun m' n' h => by
      rcases h with h | ⟨_, h1, h2⟩
      · exact h
      · push_cast at h2; omega) (ho hwo)⟩
  | n + 1, m, ins, outs, S, hall, hi, ho => by
    rw [famRow_succ]
    have hd : InstOK F m j wi wo (rowD r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m) :=
      hall m le_rfl (by push_cast; omega)
    have ih := famRow_spec r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir n (m + 1) _ _
      (fun m' n' => S m' n' ∨ (m' = m ∧ n' = j))
      (fun m' h1 h2 => hall m' (by omega) (by push_cast at h2 ⊢; omega))
      (fun hwi => step_ins hwi hd (hi hwi)) (fun hwo => step_outs hwo hd (ho hwo))
    refine ⟨ih.1, fun hwo => OuterOK_mono (fun m' n' h => ?_) (ih.2 hwo)⟩
    rcases h with h | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl h)
    · by_cases hm : m' = m
      · exact Or.inl (Or.inr ⟨hm, h1⟩)
      · exact Or.inr ⟨h1, by omega, by push_cast at h3 ⊢; omega⟩

/-! ### Rows -/

/-- `m` is in the range `rg` as processed by `famRows`. -/
def inRange (rg : ℤ × ℤ) (m : ℤ) : Prop := rg.1 ≤ m ∧ m < rg.1 + ((rg.2 - rg.1 + 1).toNat : ℤ)

/-- The folding over the ranges of a row. -/
theorem foldRanges_spec {F : ℝ → ℂ → ℝ → Prop} (r1 r2 x0 x1 yy0 yy1 tlo thi j : ℤ) (wi wo : Bool)
    (dir : Option (ℤ × ℤ)) :
    ∀ (rgs : List (ℤ × ℤ)) (acc : Option ArcL × Option ArcL) (S : ℤ → ℤ → Prop),
    (∀ rg ∈ rgs, ∀ m', inRange rg m' → InstOK F m' j wi wo (rowD r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir m')) →
    (wi = true → InnerOK F acc.1) → (wo = true → OuterOK F S acc.2) →
    (wi = true → InnerOK F (rgs.foldl (fun (acc : Option ArcL × Option ArcL) (rg : ℤ × ℤ) =>
        famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir rg.1 (rg.2 - rg.1 + 1).toNat acc.1 acc.2) acc).1) ∧
    (wo = true → OuterOK F (fun m' n' => S m' n' ∨ (n' = j ∧ ∃ rg ∈ rgs, inRange rg m'))
      (rgs.foldl (fun (acc : Option ArcL × Option ArcL) (rg : ℤ × ℤ) =>
        famRow r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir rg.1 (rg.2 - rg.1 + 1).toNat acc.1 acc.2) acc).2)
  | [], acc, S, _, hi, ho => ⟨hi, fun hwo => OuterOK_mono (fun m' n' h => by
      rcases h with h | ⟨_, rg, hrg, _⟩
      · exact h
      · simp at hrg) (ho hwo)⟩
  | rg :: rest, acc, S, hall, hi, ho => by
    simp only [List.foldl_cons]
    have hrow := famRow_spec (F := F) r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir (rg.2 - rg.1 + 1).toNat rg.1
      acc.1 acc.2 S (fun m' h1 h2 => hall rg (List.mem_cons_self _ _) m' ⟨h1, h2⟩) hi ho
    have ih := foldRanges_spec r1 r2 x0 x1 yy0 yy1 tlo thi j wi wo dir rest _ _
      (fun rg' hrg' m' hm => hall rg' (List.mem_cons_of_mem _ hrg') m' hm) hrow.1 hrow.2
    refine ⟨ih.1, fun hwo => OuterOK_mono (fun m' n' h => ?_) (ih.2 hwo)⟩
    rcases h with h | ⟨h1, rg', hrg', hm⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hrg' with e | e
      · subst e; exact Or.inl (Or.inr ⟨h1, hm.1, hm.2⟩)
      · exact Or.inr ⟨h1, rg', e, hm⟩

/-- The `y`-range of row `j`. -/
def yy0f (y0 j : ℤ) : ℤ := y0 + (if 0 ≤ j then j * S3LO else j * S3HI)
def yy1f (y1 j : ℤ) : ℤ := y1 + (if 0 ≤ j then j * S3HI else j * S3LO)

/-- The translates processed by `famRows` from row `j` on (`n` rows). -/
def Proc (x0 x1 y0 y1 Ro Ri j : ℤ) (n : ℕ) (m' j' : ℤ) : Prop :=
  j ≤ j' ∧ j' < j + n ∧ ¬ (Ro < yy0f y0 j' ∨ yy1f y1 j' < -Ro) ∧
    ∃ rg ∈ rowRanges x0 x1 (yy0f y0 j') (yy1f y1 j') Ro Ri j', inRange rg m'

/-- **`famRows`.** -/
theorem famRows_spec {F : ℝ → ℂ → ℝ → Prop} (r1 r2 x0 x1 y0 y1 tlo thi Ro Ri : ℤ) (wi wo : Bool)
    (dir : Option (ℤ × ℤ)) :
    ∀ (n : ℕ) (j : ℤ) (ins outs : Option ArcL) (S : ℤ → ℤ → Prop),
    (∀ m' j', Proc x0 x1 y0 y1 Ro Ri j n m' j' →
      InstOK F m' j' wi wo (rowD r1 r2 x0 x1 (yy0f y0 j') (yy1f y1 j') tlo thi j' wi wo dir m')) →
    (wi = true → InnerOK F ins) → (wo = true → OuterOK F S outs) →
    (wi = true → InnerOK F (famRows r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir j n ins outs).1) ∧
    (wo = true → OuterOK F (fun m' j' => S m' j' ∨ Proc x0 x1 y0 y1 Ro Ri j n m' j')
      (famRows r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir j n ins outs).2)
  | 0, j, ins, outs, S, _, hi, ho => by
    unfold famRows
    exact ⟨hi, fun hwo => OuterOK_mono (fun m' j' h => by
      rcases h with h | ⟨h1, h2, _⟩
      · exact h
      · push_cast at h2; omega) (ho hwo)⟩
  | n + 1, j, ins, outs, S, hall, hi, ho => by
    unfold famRows
    simp only
    -- the row `j`
    have hrow : (wi = true → InnerOK F (if Ro < yy0f y0 j ∨ yy1f y1 j < -Ro then (ins, outs) else
        (rowRanges x0 x1 (yy0f y0 j) (yy1f y1 j) Ro Ri j).foldl
          (fun (acc : Option ArcL × Option ArcL) (rg : ℤ × ℤ) =>
            famRow r1 r2 x0 x1 (yy0f y0 j) (yy1f y1 j) tlo thi j wi wo dir rg.1 (rg.2 - rg.1 + 1).toNat
              acc.1 acc.2) (ins, outs)).1) ∧
        (wo = true → OuterOK F (fun m' j' => S m' j' ∨ (j' = j ∧ ¬ (Ro < yy0f y0 j ∨ yy1f y1 j < -Ro) ∧
          ∃ rg ∈ rowRanges x0 x1 (yy0f y0 j) (yy1f y1 j) Ro Ri j, inRange rg m'))
          (if Ro < yy0f y0 j ∨ yy1f y1 j < -Ro then (ins, outs) else
          (rowRanges x0 x1 (yy0f y0 j) (yy1f y1 j) Ro Ri j).foldl
            (fun (acc : Option ArcL × Option ArcL) (rg : ℤ × ℤ) =>
              famRow r1 r2 x0 x1 (yy0f y0 j) (yy1f y1 j) tlo thi j wi wo dir rg.1 (rg.2 - rg.1 + 1).toNat
                acc.1 acc.2) (ins, outs)).2) := by
      by_cases hs : Ro < yy0f y0 j ∨ yy1f y1 j < -Ro
      · rw [if_pos hs]
        exact ⟨hi, fun hwo => OuterOK_mono (fun m' j' h => by
          rcases h with h | ⟨_, h2, _⟩
          · exact h
          · exact absurd hs h2) (ho hwo)⟩
      · rw [if_neg hs]
        have hf := foldRanges_spec (F := F) r1 r2 x0 x1 (yy0f y0 j) (yy1f y1 j) tlo thi j wi wo dir
          (rowRanges x0 x1 (yy0f y0 j) (yy1f y1 j) Ro Ri j) (ins, outs) S
          (fun rg hrg m' hm => hall m' j ⟨le_rfl, by push_cast; omega, hs, rg, hrg, hm⟩) hi ho
        exact ⟨hf.1, fun hwo => OuterOK_mono (fun m' j' h => by
          rcases h with h | ⟨h1, _, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h3⟩) (hf.2 hwo)⟩
    have e0 : y0 + (if 0 ≤ j then j * S3LO else j * S3HI) = yy0f y0 j := rfl
    have e1 : y1 + (if 0 ≤ j then j * S3HI else j * S3LO) = yy1f y1 j := rfl
    rw [e0, e1]
    have ih := famRows_spec r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir n (j + 1) _ _ _
      (fun m' j' h => hall m' j' ⟨by have := h.1; omega, by have := h.2.1; push_cast at this ⊢; omega, h.2.2⟩)
      hrow.1 hrow.2
    refine ⟨ih.1, fun hwo => OuterOK_mono (fun m' j' h => ?_) (ih.2 hwo)⟩
    rcases h with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl (Or.inl h)
    · by_cases hj : j' = j
      · subst hj; exact Or.inl (Or.inr ⟨rfl, h3, h4⟩)
      · exact Or.inr ⟨by omega, by push_cast at h2 ⊢; omega, h3, h4⟩

/-! ### Translates of the box -/

lemma S3LO_eq : S3LO = 1859775393 := rfl
lemma S3HI_eq : S3HI = 1859775394 := rfl

lemma S3LO_le : (S3LO : ℝ) / SC ≤ Real.sqrt 3 := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (pow_pos SC_pos 2), S3LO_eq, SC_eq]
  norm_num

lemma sqrt3_le_S3HI : Real.sqrt 3 ≤ (S3HI : ℝ) / SC := by
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (by rw [S3HI_eq]; norm_num) SC_pos.le, ?_⟩
  rw [div_pow, le_div_iff₀ (pow_pos SC_pos 2), S3HI_eq, SC_eq]
  norm_num

lemma sc_add_mul (x k : ℤ) : sc (x + k * SC) = sc x + k := by
  unfold sc; push_cast; rw [add_div, mul_div_cancel_right₀ _ SC_pos.ne']

lemma yy0f_le (y0 j : ℤ) (y : ℝ) (hy : sc y0 ≤ y) : sc (yy0f y0 j) ≤ y + Real.sqrt 3 * j := by
  unfold yy0f sc at *
  have hS := SC_pos
  split_ifs with h
  · push_cast
    rw [add_div, mul_div_assoc]
    have : (j : ℝ) * (S3LO / SC) ≤ j * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_left S3LO_le (by exact_mod_cast h)
    linarith
  · push_cast
    rw [add_div, mul_div_assoc]
    have : (j : ℝ) * (S3HI / SC) ≤ j * Real.sqrt 3 :=
      mul_le_mul_of_nonpos_left sqrt3_le_S3HI (by push_neg at h; exact_mod_cast h.le)
    linarith

lemma le_yy1f (y1 j : ℤ) (y : ℝ) (hy : y ≤ sc y1) : y + Real.sqrt 3 * j ≤ sc (yy1f y1 j) := by
  unfold yy1f sc at *
  have hS := SC_pos
  split_ifs with h
  · push_cast
    rw [add_div, mul_div_assoc]
    have : (j : ℝ) * Real.sqrt 3 ≤ j * (S3HI / SC) :=
      mul_le_mul_of_nonneg_left sqrt3_le_S3HI (by exact_mod_cast h)
    linarith
  · push_cast
    rw [add_div, mul_div_assoc]
    have : (j : ℝ) * Real.sqrt 3 ≤ j * (S3LO / SC) :=
      mul_le_mul_of_nonpos_left S3LO_le (by push_neg at h; exact_mod_cast h.le)
    linarith

lemma yy0f_le_yy1f {y0 y1 : ℤ} (h : y0 ≤ y1) (j : ℤ) : yy0f y0 j ≤ yy1f y1 j := by
  unfold yy0f yy1f
  have : S3LO ≤ S3HI := by norm_num [S3LO, S3HI]
  split_ifs with hj
  · nlinarith
  · push_neg at hj; nlinarith

lemma adm_translate {r1 r2 x0 x1 y0 y1 tlo thi : ℤ} {r : ℝ} {c : ℂ} {t : ℝ} (m j : ℤ)
    (h : Adm r1 r2 x0 x1 y0 y1 tlo thi r c t) :
    Adm r1 r2 (x0 + (2 * m + j) * SC) (x1 + (2 * m + j) * SC) (yy0f y0 j) (yy1f y1 j) tlo thi r
      (c + latticePt m j) t where
  hr := h.hr
  r1 := h.r1
  r2 := h.r2
  x0 := by
    rw [sc_add_mul]; simp only [Complex.add_re, FourteenCover.latticePt_re]; push_cast; linarith [h.x0]
  x1 := by
    rw [sc_add_mul]; simp only [Complex.add_re, FourteenCover.latticePt_re]; push_cast; linarith [h.x1]
  y0 := by
    simp only [Complex.add_im, FourteenCover.latticePt_im]; exact yy0f_le y0 j c.im h.y0
  y1 := by
    simp only [Complex.add_im, FourteenCover.latticePt_im]; exact le_yy1f y1 j c.im h.y1
  t0 := h.t0
  t1 := h.t1
  t2 := h.t2

/-! ### The arcs of one translate -/

/-- Admissible data of a family. -/
structure FAdm (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (dir : Option (ℤ × ℤ)) (r : ℝ) (c : ℂ) (t : ℝ) : Prop where
  adm : Adm r1 r2 x0 x1 y0 y1 tlo thi r c t
  hdir : ∀ th0 th1, dir = some (th0, th1) →
    0 < t ∧ ∃ θ, ang th0 ≤ θ ∧ θ ≤ ang th1 ∧ c = ⟨t * Real.cos θ, t * Real.sin θ⟩

lemma outerT_fst_le (r1 r2 dlo dhi thi plo phi : ℤ) (wo : Bool) : (outerT r1 r2 dlo dhi thi plo phi wo).1 ≤ 2 := by
  unfold outerT
  split_ifs
  · simp
  · split
    · simp
    · dsimp only
      split_ifs <;> simp

lemma diskArcs_ot_le (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (wi wo : Bool) :
    (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ot ≤ 2 := by
  rw [diskArcs_eq]; unfold diskArcsC
  split_ifs <;> (try split) <;> simp [DArc.none, outerT_fst_le]

lemma dirArcs_ot_le (r1 r2 tlo thi th0 th1 : ℤ) (wi wo : Bool) :
    (dirArcs r1 r2 tlo thi th0 th1 wi wo).ot ≤ 2 := by
  unfold dirArcs
  dsimp only
  split_ifs <;> simp

/-- The specification of the arcs of one translate. -/
theorem inst_ok {r1 r2 x0 x1 y0 y1 tlo thi : ℤ} {wi wo : Bool} {dir : Option (ℤ × ℤ)} (m j : ℤ)
    (hr1 : 0 ≤ r1) (htlo : wi = true → 0 < tlo) (hthi : wo = true → 0 < thi) (hx : x0 ≤ x1) (hy : y0 ≤ y1)
    (hdir : ∀ th0 th1, dir = some (th0, th1) → th0 ≤ th1)
    (hb0 : |x0 + (2 * m + j) * SC| < 2 ^ 90) (hb1 : |x1 + (2 * m + j) * SC| < 2 ^ 90)
    (hb2 : |yy0f y0 j| < 2 ^ 90) (hb3 : |yy1f y1 j| < 2 ^ 90) :
    InstOK (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) m j wi wo
      (rowD r1 r2 x0 x1 (yy0f y0 j) (yy1f y1 j) tlo thi j wi wo dir m) := by
  -- the translated box
  have hD : InstOK (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) m j wi wo
      (diskArcs r1 r2 (x0 + (2 * m + j) * SC) (x1 + (2 * m + j) * SC) (yy0f y0 j) (yy1f y1 j) tlo thi wi wo) := by
    have hs := diskArcs_spec (wi := wi) (wo := wo) (r2 := r2) (tlo := tlo) (thi := thi) hr1 hb0 hb1 hb2 hb3
      (by linarith) (yy0f_le_yy1f hy j)
    refine ⟨fun hwi => ?_, fun hwo => ?_⟩
    · obtain ⟨h2, h1⟩ := hs.1 hwi (htlo hwi)
      refine ⟨fun hit g r c t hF => h2 hit g r (c + latticePt m j) t (adm_translate m j hF.adm), fun hit => ?_⟩
      obtain ⟨hab, harc⟩ := h1 hit
      exact ⟨hab, fun g hg r c t hF => harc g hg r (c + latticePt m j) t (adm_translate m j hF.adm)⟩
    · obtain ⟨h0, h1⟩ := hs.2 hwo (hthi hwo).le
      refine ⟨diskArcs_ot_le _ _ _ _ _ _ _ _ _ _,
        fun hot g r c t hF => h0 hot g r (c + latticePt m j) t (adm_translate m j hF.adm), fun hot => ?_⟩
      obtain ⟨hab, harc⟩ := h1 hot
      exact ⟨hab, fun g hg r c t hF => harc g hg r (c + latticePt m j) t (adm_translate m j hF.adm)⟩
  rcases dir with _ | ⟨th0, th1⟩
  · exact hD
  simp only [rowD]
  by_cases hz : (j == 0 && m == 0) = true
  · rw [if_pos hz]
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    have hth := hdir th0 th1 rfl
    have hs := dirArcs_spec (wi := wi) (wo := wo) (r2 := r2) (tlo := tlo) (thi := thi) hr1 hth
    have e0 : latticePt 0 0 = 0 := by apply Complex.ext <;> simp
    -- admissible data of the direction disk
    have hA : ∀ r c t, FAdm r1 r2 x0 x1 y0 y1 tlo thi (some (th0, th1)) r c t →
        ∃ θ, AdmD r1 r2 tlo thi th0 th1 r t θ ∧ c + latticePt 0 0 = ⟨t * Real.cos θ, t * Real.sin θ⟩ := by
      intro r c t hF
      obtain ⟨ht, θ, h1, h2, hc⟩ := hF.hdir th0 th1 rfl
      exact ⟨θ, ⟨hF.adm.hr, hF.adm.r1, hF.adm.r2, ht, hF.adm.t1, hF.adm.t2, h1, h2⟩, by rw [e0, add_zero, hc]⟩
    refine ⟨fun hwi => ?_, fun hwo => ?_⟩
    · obtain ⟨hne, h1⟩ := hs.1 hwi (htlo hwi)
      refine ⟨fun hit => absurd hit hne, fun hit => ?_⟩
      obtain ⟨hab, harc⟩ := h1 hit
      refine ⟨hab, fun g hg r c t hF => ?_⟩
      obtain ⟨θ, hD', hc⟩ := hA r c t hF
      rw [hc]; exact harc g hg r t θ hD'
    · obtain ⟨h0, h1⟩ := hs.2 hwo (hthi hwo)
      refine ⟨dirArcs_ot_le _ _ _ _ _ _ _ _, fun hot g r c t hF => ?_, fun hot => ?_⟩
      · obtain ⟨θ, hD', hc⟩ := hA r c t hF
        rw [hc]; exact h0 hot g r t θ hD'
      · obtain ⟨hab, harc⟩ := h1 hot
        refine ⟨hab, fun g hg r c t hF => ?_⟩
        obtain ⟨θ, hD', hc⟩ := hA r c t hF
        rw [hc]; exact harc g hg r t θ hD'
  · rw [if_neg hz]; exact hD

/-! ### Ranges of a row -/

lemma sqrtProp_lt (n : ℤ) : sqrtProp n < 2 ^ 64 := by
  unfold sqrtProp
  have := (Float.floor (Float.sqrt (Float.ofInt n))).toUInt64.toNat_lt_size
  exact_mod_cast this

lemma sqrtProp_nonneg (n : ℤ) : 0 ≤ sqrtProp n := by unfold sqrtProp; positivity

lemma isqrtHiZ_le (n : ℤ) : isqrtHiZ n ≤ max (n + 1) (2 ^ 64 + 1) := by
  have h1 := sqrtProp_lt n
  have h0 := sqrtProp_nonneg n
  unfold isqrtHiZ
  split_ifs with hn
  · omega
  · dsimp only
    split_ifs <;> omega

lemma not_inRange {rg : ℤ × ℤ} {m : ℤ} (h : ¬ inRange rg m) : m < rg.1 ∨ rg.2 < m := by
  unfold inRange at h; omega

lemma inRange_le {rg : ℤ × ℤ} {m : ℤ} (h : inRange rg m) : rg.1 ≤ m ∧ m ≤ rg.2 := by
  unfold inRange at h; omega

/-- Every processed `m` of a row lies in `[lo0, hi1]`. -/
lemma rowRanges_mem {x0 x1 yy0 yy1 Ro Ri j m : ℤ} {rg : ℤ × ℤ}
    (hrg : rg ∈ rowRanges x0 x1 yy0 yy1 Ro Ri j) (hm : inRange rg m) :
    (-(isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0))) - x1 - j * SC) / (2 * SC) - 1 ≤ m ∧
    m ≤ cdivZ (isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0)) - x0 - j * SC) (2 * SC) + 1 := by
  have hm' := inRange_le hm
  unfold rowRanges at hrg
  dsimp only at hrg
  generalize isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0)) = Xo at hrg ⊢
  have hXo : 0 ≤ Xo ∨ True := Or.inr trivial
  split_ifs at hrg with h1 h2
  · simp only [List.mem_singleton] at hrg; subst hrg; exact hm'
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hrg
    have hXi := (isqrtLoZ_spec (Ri * Ri - (max yy0.natAbs yy1.natAbs : ℤ) * (max yy0.natAbs yy1.natAbs : ℤ))).1
    generalize isqrtLoZ (Ri * Ri - (max yy0.natAbs yy1.natAbs : ℤ) * (max yy0.natAbs yy1.natAbs : ℤ)) = Xi
      at hrg hXi h2
    unfold cdivZ at *
    rw [SC_eq] at *
    rcases hrg with hrg | hrg <;> subst hrg <;> simp only at hm' <;> constructor <;> omega
  · simp only [List.mem_singleton] at hrg; subst hrg; exact hm'

/-- The `x`-ranges of a row are complete. -/
lemma rowRanges_gap {x0 x1 yy0 yy1 Ro Ri j m : ℤ}
    (h : ∀ rg ∈ rowRanges x0 x1 yy0 yy1 Ro Ri j, ¬ inRange rg m) :
    x1 + (2 * m + j) * SC < -isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0)) ∨
    isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0)) < x0 + (2 * m + j) * SC ∨
    ((max yy0.natAbs yy1.natAbs : ℤ) < Ri ∧
      -isqrtLoZ (Ri * Ri - (max yy0.natAbs yy1.natAbs : ℤ) * (max yy0.natAbs yy1.natAbs : ℤ)) <
        x0 + (2 * m + j) * SC ∧
      x1 + (2 * m + j) * SC <
        isqrtLoZ (Ri * Ri - (max yy0.natAbs yy1.natAbs : ℤ) * (max yy0.natAbs yy1.natAbs : ℤ))) := by
  unfold rowRanges at h
  dsimp only at h
  generalize isqrtHiZ (Ro * Ro - (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0) *
        (if 0 < yy0 then yy0 else if yy1 < 0 then -yy1 else 0)) = Xo at h ⊢
  generalize isqrtLoZ (Ri * Ri - (max yy0.natAbs yy1.natAbs : ℤ) * (max yy0.natAbs yy1.natAbs : ℤ)) = Xi
    at h ⊢
  unfold cdivZ at *
  split_ifs at h with h1 h2
  · have := not_inRange (h _ (List.mem_singleton_self _))
    simp only at this
    rw [SC_eq] at *
    omega
  · have a := not_inRange (h _ (List.mem_cons_self _ _))
    have b := not_inRange (h (_, _) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    simp only at a b
    rw [SC_eq] at *
    omega
  · have := not_inRange (h _ (List.mem_singleton_self _))
    simp only at this
    rw [SC_eq] at *
    omega

/-! ### Norm estimates -/

lemma lt_norm_of_im {z : ℂ} {R : ℝ} (h : R < |z.im|) : R < ‖z‖ :=
  h.trans_le (by rw [Complex.norm_eq_abs]; exact Complex.abs_im_le_abs z)

lemma lt_norm_of_xy {z : ℂ} {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : A < |z.re|) (hy : B ≤ |z.im|)
    (hR : R ^ 2 ≤ A ^ 2 + B ^ 2) : R < ‖z‖ := by
  have e := normSq_eq' z
  have h1 : A ^ 2 < z.re ^ 2 := by rw [← sq_abs z.re]; exact pow_lt_pow_left₀ hx hA (by norm_num)
  have h2 : B ^ 2 ≤ z.im ^ 2 := by rw [← sq_abs z.im]; exact pow_le_pow_left₀ hB hy 2
  by_contra hc; push_neg at hc
  have h3 : ‖z‖ ^ 2 ≤ R ^ 2 := by
    rcases le_or_lt 0 R with hR0 | hR0
    · exact pow_le_pow_left₀ (norm_nonneg z) hc 2
    · nlinarith [norm_nonneg z]
  linarith

lemma norm_lt_of_xy {z : ℂ} {A B R : ℝ} (hR0 : 0 ≤ R) (hx : |z.re| < A) (hy : |z.im| ≤ B)
    (hR : A ^ 2 + B ^ 2 ≤ R ^ 2) : ‖z‖ < R := by
  have e := normSq_eq' z
  have h1 : z.re ^ 2 < A ^ 2 := by
    rw [← sq_abs z.re]; exact pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
  have h2 : z.im ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h3 : ‖z‖ ^ 2 < R ^ 2 := by linarith
  by_contra hc; push_neg at hc
  have := pow_le_pow_left₀ hR0 hc 2
  linarith

/-- Translates whose disks avoid all admissible circles. -/
lemma outL_of_norm {r1 r2 x0 x1 y0 y1 tlo thi : ℤ} {dir : Option (ℤ × ℤ)} {m n : ℤ}
    (h : ∀ r c t, FAdm r1 r2 x0 x1 y0 y1 tlo thi dir r c t →
      sc (r2 + thi) < ‖c + latticePt m n‖ ∨ ‖c + latticePt m n‖ < sc (r1 - thi)) :
    ∀ g, OutL (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) m n g := by
  intro g r c t hF
  have hA := hF.adm
  have e1 : sc (r2 + thi) = sc r2 + sc thi := by unfold sc; push_cast; ring
  have e2 : sc (r1 - thi) = sc r1 - sc thi := by unfold sc; push_cast; ring
  rcases h r c t hF with h | h
  · have e := norm_sub_norm_le (c + latticePt m n) (ptR r g)
    rw [norm_ptR hA.hr.le, norm_sub_rev] at e
    linarith [hA.r2, hA.t2]
  · have e := norm_sub_norm_le (ptR r g) (c + latticePt m n)
    rw [norm_ptR hA.hr.le] at e
    linarith [hA.r1, hA.t2]

/-! ### The family -/

lemma sc_isqrtHiZ_nonneg (n : ℤ) : 0 ≤ sc (isqrtHiZ n) :=
  div_nonneg (by exact_mod_cast (isqrtHiZ_spec n).1) SC_pos.le

lemma InnerOK_merge {F : ℝ → ℂ → ℝ → Prop} {o : Option ArcL} (h : InnerOK F o) :
    InnerOK F (o.map mergeArcs) ∧ ∀ l, o.map mergeArcs = some l → Merged l := by
  cases o with
  | none => exact ⟨h, fun l hl => by simp at hl⟩
  | some l0 =>
    obtain ⟨hn, hl⟩ := h
    obtain ⟨e, hm⟩ := mergeArcs_spec l0 hn
    refine ⟨⟨hm.norm, fun g hg => hl g (by rw [← e]; exact hg)⟩, fun l hl => ?_⟩
    simp only [Option.map_some', Option.some.injEq] at hl
    subst hl; exact hm

set_option maxHeartbeats 1000000 in
/-- **Semantics of `family`.** -/
theorem family_spec {r1 r2 x0 x1 y0 y1 tlo thi : ℤ} {wi wo : Bool} {dir : Option (ℤ × ℤ)}
    (hr1 : 0 ≤ r1) (hr12 : r1 ≤ r2) (hr2 : r2 ≤ 2 ^ 40) (htlo : 0 ≤ tlo) (htt : tlo ≤ thi)
    (hthi : thi ≤ 2 ^ 40)
    (hx0 : |x0| ≤ 2 ^ 40) (hx1 : |x1| ≤ 2 ^ 40) (hy0 : |y0| ≤ 2 ^ 40) (hy1 : |y1| ≤ 2 ^ 40)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hdir : ∀ th0 th1, dir = some (th0, th1) → th0 ≤ th1)
    (hti : wi = true → 0 < tlo) (hto : wo = true → 0 < thi) :
    (wi = true → InnerOK (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir)
        (family r1 r2 x0 x1 y0 y1 tlo thi wi wo dir).inner ∧
      ∀ l, (family r1 r2 x0 x1 y0 y1 tlo thi wi wo dir).inner = some l → Merged l) ∧
    (wo = true → ∀ l, (family r1 r2 x0 x1 y0 y1 tlo thi wi wo dir).outer = some l → Merged l ∧
      ∀ g, g ∉ setC l → ∀ m n, OutL (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) m n g) := by
  unfold family
  dsimp only
  generalize hRo : r2 + thi + 1 = Ro
  generalize hRi : max (r1 - thi - 1) 0 = Ri
  generalize hj0 : (-Ro - y1) / S3LO - 1 = j0
  generalize hj1 : cdivZ (Ro - y0) S3LO + 1 = j1
  generalize hN : (j1 - j0 + 1).toNat = N
  rw [abs_le] at hx0 hx1 hy0 hy1
  have hRo0 : 0 < Ro := by omega
  have hRo1 : Ro ≤ 2 ^ 41 + 1 := by omega
  -- bounds on the processed rows
  have jb : ∀ j', j0 ≤ j' → j' < j0 + N → -2 ^ 14 ≤ j' ∧ j' ≤ 2 ^ 14 := by
    intro j' a b
    subst hj0 hj1 hN
    unfold cdivZ at *
    rw [S3LO_eq] at *
    omega
  have yb : ∀ j', -2 ^ 14 ≤ j' → j' ≤ 2 ^ 14 → |yy0f y0 j'| < 2 ^ 90 ∧ |yy1f y1 j'| < 2 ^ 90 ∧
      |yy0f y0 j'| ≤ 2 ^ 46 ∧ |yy1f y1 j'| ≤ 2 ^ 46 := by
    intro j' a b
    unfold yy0f yy1f
    rw [S3LO_eq, S3HI_eq]
    simp only [abs_lt, abs_le]
    split_ifs <;> omega
  -- the processed translates satisfy the instance specification
  have hall : ∀ m' j', Proc x0 x1 y0 y1 Ro Ri j0 N m' j' →
      InstOK (FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) m' j' wi wo
        (rowD r1 r2 x0 x1 (yy0f y0 j') (yy1f y1 j') tlo thi j' wi wo dir m') := by
    intro m' j' hP
    obtain ⟨h1, h2, _, rg, hrg, hm⟩ := hP
    obtain ⟨jl, jh⟩ := jb j' h1 h2
    obtain ⟨b0, b1, b2, b3⟩ := yb j' jl jh
    obtain ⟨ml, mh⟩ := rowRanges_mem hrg hm
    have hXo := isqrtHiZ_le (Ro * Ro - (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then
      -yy1f y1 j' else 0) * (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then -yy1f y1 j' else 0))
    have hXo0 := (isqrtHiZ_spec (Ro * Ro - (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then
      -yy1f y1 j' else 0) * (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then -yy1f y1 j' else 0))).1
    have hsq := mul_self_nonneg (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then
      -yy1f y1 j' else 0)
    have hRR : Ro * Ro ≤ 2 ^ 84 := by nlinarith
    generalize isqrtHiZ (Ro * Ro - (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then
      -yy1f y1 j' else 0) * (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then
      -yy1f y1 j' else 0)) = Xo at hXo hXo0 ml mh
    generalize (if 0 < yy0f y0 j' then yy0f y0 j' else if yy1f y1 j' < 0 then -yy1f y1 j' else 0) = ym
      at hXo hsq
    have hXo' : Xo ≤ 2 ^ 85 := by
      rcases le_total (Ro * Ro - ym * ym + 1) (2 ^ 64 + 1) with h | h
      · rw [max_eq_right h] at hXo; omega
      · rw [max_eq_left h] at hXo; omega
    unfold cdivZ at mh
    rw [SC_eq] at ml mh
    refine inst_ok m' j' hr1 hti hto hx hy hdir ?_ ?_ b0 b1
    · rw [SC_eq, abs_lt]; constructor <;> omega
    · rw [SC_eq, abs_lt]; constructor <;> omega
  have hres := famRows_spec (F := FAdm r1 r2 x0 x1 y0 y1 tlo thi dir) r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir
    N j0 (some []) (some []) (fun _ _ => False) hall (fun _ => InnerOK_nil _) (fun _ => OuterOK_nil _ (fun _ _ => False))
  constructor
  · intro hwi
    rw [if_pos hwi]
    exact InnerOK_merge (hres.1 hwi)
  · intro hwo l hl
    rw [if_pos hwo] at hl
    have ho := hres.2 hwo
    generalize (famRows r1 r2 x0 x1 y0 y1 tlo thi Ro Ri wi wo dir j0 N (some []) (some [])).2 = o at ho hl
    cases o with
    | none => simp at hl
    | some l0 =>
      obtain ⟨hn, hout⟩ := ho
      obtain ⟨e, hm⟩ := mergeArcs_spec l0 hn
      simp only [Option.map_some', Option.some.injEq] at hl
      subst hl
      refine ⟨hm, fun g hg m n => ?_⟩
      rw [e] at hg
      by_cases hP : Proc x0 x1 y0 y1 Ro Ri j0 N m n
      · exact hout g hg m n (Or.inr hP)
      · -- the completeness of the enumeration
        refine outL_of_norm (fun r c t hF => ?_) g
        have hA := adm_translate m n hF.adm
        set z := c + latticePt m n with hz
        have hS := SC_pos
        have sclt : ∀ a b : ℤ, a < b → sc a < sc b := fun a b h =>
          div_lt_div_of_pos_right (by exact_mod_cast h) hS
        have scR : sc (r2 + thi) < sc Ro := sclt _ _ (by omega)
        unfold Proc at hP
        by_cases hrow : j0 ≤ n ∧ n < j0 + N ∧ ¬(Ro < yy0f y0 n ∨ yy1f y1 n < -Ro)
        · obtain ⟨h1, h2, h3⟩ := hrow
          have hnr : ∀ rg ∈ rowRanges x0 x1 (yy0f y0 n) (yy1f y1 n) Ro Ri n, ¬ inRange rg m :=
            fun rg hrg hm => hP ⟨h1, h2, h3, rg, hrg, hm⟩
          -- the bounds of the coordinates of `z`
          have zr0 : sc (x0 + (2 * m + n) * SC) ≤ z.re := hA.x0
          have zr1 : z.re ≤ sc (x1 + (2 * m + n) * SC) := hA.x1
          have zi0 : sc (yy0f y0 n) ≤ z.im := hA.y0
          have zi1 : z.im ≤ sc (yy1f y1 n) := hA.y1
          have hym : sc (if 0 < yy0f y0 n then yy0f y0 n else if yy1f y1 n < 0 then -yy1f y1 n else 0) ≤
              |z.im| := by
            split_ifs with k1 k2
            · exact zi0.trans (le_abs_self _)
            · have : sc (-yy1f y1 n) = -sc (yy1f y1 n) := by unfold sc; push_cast; ring
              rw [this]; exact (neg_le_neg zi1).trans (neg_le_abs _)
            · unfold sc; simp
          have hyM : |z.im| ≤ sc (max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℤ) := by
            have i0 : -((max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℕ) : ℤ) ≤ yy0f y0 n := by
              have := abs_le_natAbs_max_left (yy0f y0 n) (yy1f y1 n)
              have := neg_abs_le (yy0f y0 n)
              linarith
            have i1 : yy1f y1 n ≤ ((max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℕ) : ℤ) := by
              have := abs_le_natAbs_max_right (yy0f y0 n) (yy1f y1 n)
              have := le_abs_self (yy1f y1 n)
              linarith
            have a0 : sc (yy0f y0 n) ≥ -sc (max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℤ) := by
              unfold sc; rw [ge_iff_le, ← neg_div]
              apply div_le_div_of_nonneg_right _ hS.le
              exact_mod_cast i0
            have a1 : sc (yy1f y1 n) ≤ sc (max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℤ) := by
              apply div_le_div_of_nonneg_right _ hS.le
              exact_mod_cast i1
            rw [abs_le]; constructor <;> linarith
          set ym := (if 0 < yy0f y0 n then yy0f y0 n else if yy1f y1 n < 0 then -yy1f y1 n else 0)
            with hym_def
          have hym0 : 0 ≤ ym := by rw [hym_def]; split_ifs <;> omega
          have hXo0 := sc_isqrtHiZ_nonneg (Ro * Ro - ym * ym)
          have hR : sc Ro ^ 2 ≤ sc (isqrtHiZ (Ro * Ro - ym * ym)) ^ 2 + sc ym ^ 2 := by
            have hq := (isqrtHiZ_spec (Ro * Ro - ym * ym)).2
            unfold sc; rw [div_pow, div_pow, div_pow, ← add_div]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : ((Ro * Ro - ym * ym : ℤ) : ℝ) ≤
                ((isqrtHiZ (Ro * Ro - ym * ym) * isqrtHiZ (Ro * Ro - ym * ym) : ℤ) : ℝ) := by
              exact_mod_cast hq
            push_cast at this ⊢
            nlinarith
          have hym' : 0 ≤ sc ym := div_nonneg (by exact_mod_cast hym0) hS.le
          rcases rowRanges_gap hnr with k | k | ⟨k1, k2, k3⟩
          · -- far to the left
            left
            have hx' : sc (isqrtHiZ (Ro * Ro - ym * ym)) < |z.re| := by
              have := sclt _ _ k
              have e : sc (-isqrtHiZ (Ro * Ro - ym * ym)) = -sc (isqrtHiZ (Ro * Ro - ym * ym)) := by
                unfold sc; push_cast; ring
              rw [e] at this
              rw [lt_abs]; right; linarith
            exact scR.trans (lt_norm_of_xy hXo0 hym' hx' hym hR)
          · -- far to the right
            left
            have hx' : sc (isqrtHiZ (Ro * Ro - ym * ym)) < |z.re| := by
              have := sclt _ _ k
              rw [lt_abs]; left; linarith
            exact scR.trans (lt_norm_of_xy hXo0 hym' hx' hym hR)
          · -- inside the inner circle
            right
            have hRi0 : 0 < Ri := lt_of_le_of_lt (by positivity) k1
            have hRi' : Ri = r1 - thi - 1 := by
              rw [← hRi] at hRi0 ⊢; rcases le_total (r1 - thi - 1) 0 with h | h
              · rw [max_eq_right h] at hRi0; omega
              · rw [max_eq_left h]
            set yM : ℤ := (max (yy0f y0 n).natAbs (yy1f y1 n).natAbs : ℤ) with hyM_def
            have hyM0 : 0 ≤ yM := by rw [hyM_def]; positivity
            have hXi := isqrtLoZ_spec (Ri * Ri - yM * yM)
            have hx' : |z.re| < sc (isqrtLoZ (Ri * Ri - yM * yM)) := by
              have a := sclt _ _ k2
              have b := sclt _ _ k3
              have e : sc (-isqrtLoZ (Ri * Ri - yM * yM)) = -sc (isqrtLoZ (Ri * Ri - yM * yM)) := by
                unfold sc; push_cast; ring
              rw [e] at a
              rw [abs_lt]; constructor <;> linarith
            have hR2 : sc (isqrtLoZ (Ri * Ri - yM * yM)) ^ 2 + sc yM ^ 2 ≤ sc Ri ^ 2 := by
              have hm2 : max (Ri * Ri - yM * yM) 0 = Ri * Ri - yM * yM := by
                apply max_eq_left; nlinarith
              rw [hm2] at hXi
              unfold sc; rw [div_pow, div_pow, div_pow, ← add_div]
              apply div_le_div_of_nonneg_right _ (by positivity)
              have : ((isqrtLoZ (Ri * Ri - yM * yM) * isqrtLoZ (Ri * Ri - yM * yM) : ℤ) : ℝ) ≤
                  ((Ri * Ri - yM * yM : ℤ) : ℝ) := by
                exact_mod_cast hXi.2
              push_cast at this ⊢
              nlinarith
            refine lt_trans (norm_lt_of_xy (div_nonneg (by exact_mod_cast hRi0.le) hS.le) hx' hyM hR2) ?_
            · apply sclt; omega
        · -- a far row
          left
          have hfar : Ro < yy0f y0 n ∨ yy1f y1 n < -Ro := by
            by_contra hc
            apply hrow
            push_neg at hc
            refine ⟨?_, ?_, by push_neg; exact hc⟩
            · by_contra hn; push_neg at hn
              subst hj0
              unfold yy1f at hc
              rw [S3LO_eq, S3HI_eq] at *
              split_ifs at hc <;> omega
            · by_contra hn; push_neg at hn
              subst hj0 hj1 hN
              unfold yy0f at hc
              unfold cdivZ at *
              rw [S3LO_eq, S3HI_eq] at *
              split_ifs at hc <;> omega
          refine scR.trans (lt_norm_of_im ?_)
          rcases hfar with k | k
          · have := sclt _ _ k
            rw [lt_abs]; left; exact this.trans_le hA.y0
          · have := sclt _ _ k
            have e : sc (-Ro) = -sc Ro := by unfold sc; push_cast; ring
            rw [e] at this
            rw [lt_abs]; right; linarith [hA.y1]

end FourteenCover.CA
