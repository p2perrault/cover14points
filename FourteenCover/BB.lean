import FCComp.Check
import FourteenCover.Average

/-!
# The branch and bound over triangles

* base intervals `[Rb k, Rb (k+1))` and the index `bidx s` of the interval containing `s`;
* `TT P Q S`: the left-hand side of the key inequality, symmetric in `P, Q, S`;
* `GoodBox`: the key inequality for the triangles whose sorted sides lie in a box of base intervals;
* soundness of the checked branch and bound `bbG`, given valid first-order values and the overlap
  bounds (`OvlSpec`).
-/

noncomputable section

open Set MeasureTheory
open scoped Real ENNReal

namespace FourteenCover

open FourteenCover.CK FourteenCover.CA

/-! ### Base intervals -/

/-- Left end of the base interval `k`. -/
def Rb (k : ℕ) : ℝ := (rMu k : ℝ) / 1000000

lemma rMu_small {k : ℕ} (h : k ≤ 8000) : rMu k = 500 * (k : ℤ) := by
  unfold rMu; simp [h]

lemma rMu_big {k : ℕ} (h : 8000 ≤ k) : rMu k = 4000000 + 1000 * ((k : ℤ) - 8000) := by
  unfold rMu
  by_cases h' : k ≤ 8000
  · have : k = 8000 := le_antisymm h' h
    subst this; norm_num
  · simp [h']

lemma rMu_lt_succ (k : ℕ) : rMu k < rMu (k + 1) := by
  rcases Nat.lt_or_ge k 8000 with h | h
  · rw [rMu_small h.le, rMu_small (by omega)]; push_cast; omega
  · rw [rMu_big h, rMu_big (by omega)]; push_cast; omega

lemma rMu_mono {k l : ℕ} (h : k ≤ l) : rMu k ≤ rMu l := by
  induction l with
  | zero => have : k = 0 := by omega
            subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with h' | h'
    · exact (ih (by omega)).trans (rMu_lt_succ n).le
    · have : k = n + 1 := by omega
      subst this; exact le_rfl

lemma rMu_strict {k l : ℕ} (h : k < l) : rMu k < rMu l :=
  (rMu_lt_succ k).trans_le (rMu_mono h)

lemma Rb_mono {k l : ℕ} (h : k ≤ l) : Rb k ≤ Rb l := by
  unfold Rb
  have := rMu_mono h
  have : (rMu k : ℝ) ≤ rMu l := by exact_mod_cast this
  linarith

lemma Rb_zero : Rb 0 = 0 := by unfold Rb rMu; simp

lemma Rb_NB : Rb NB = 52 := by
  unfold Rb NB; rw [rMu_big (by norm_num)]; norm_num

/-- The base interval of `s ∈ [0, 52)`. -/
def bidx (s : ℝ) : ℕ := if s < 4 then ⌊2000 * s⌋₊ else 8000 + ⌊1000 * (s - 4)⌋₊

lemma bidx_spec {s : ℝ} (h0 : 0 ≤ s) (h52 : s < 52) :
    bidx s < NB ∧ Rb (bidx s) ≤ s ∧ s < Rb (bidx s + 1) := by
  unfold bidx
  split_ifs with h4
  · have hf := Nat.floor_le (show 0 ≤ 2000 * s by positivity)
    have hf2 := Nat.lt_floor_add_one (2000 * s)
    have hlt : ⌊2000 * s⌋₊ < 8000 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; linarith
    refine ⟨by unfold NB; omega, ?_, ?_⟩
    · unfold Rb; rw [rMu_small hlt.le]; push_cast; linarith
    · unfold Rb; rw [rMu_small (by omega)]; push_cast; linarith
  · push_neg at h4
    have hf := Nat.floor_le (show 0 ≤ 1000 * (s - 4) by nlinarith)
    have hf2 := Nat.lt_floor_add_one (1000 * (s - 4))
    have hlt : ⌊1000 * (s - 4)⌋₊ < 48000 := by
      rw [Nat.floor_lt (by nlinarith)]; push_cast; linarith
    refine ⟨by unfold NB; omega, ?_, ?_⟩
    · unfold Rb; rw [rMu_big (by omega)]; push_cast; linarith
    · unfold Rb; rw [rMu_big (by omega)]; push_cast; linarith

lemma bidx_lt {s : ℝ} (h0 : 0 ≤ s) (h52 : s < 52) : bidx s < NB := (bidx_spec h0 h52).1
lemma Rb_bidx_le {s : ℝ} (h0 : 0 ≤ s) (h52 : s < 52) : Rb (bidx s) ≤ s := (bidx_spec h0 h52).2.1
lemma lt_Rb_bidx {s : ℝ} (h0 : 0 ≤ s) (h52 : s < 52) : s < Rb (bidx s + 1) := (bidx_spec h0 h52).2.2

/-- `bidx` is monotone. -/
lemma bidx_mono {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t < 52) : bidx s ≤ bidx t := by
  by_contra hc
  push_neg at hc
  have h1 := lt_Rb_bidx (h0.trans hst) ht
  have h2 := Rb_bidx_le h0 (hst.trans_lt ht)
  have h3 := Rb_mono (show bidx t + 1 ≤ bidx s by omega)
  linarith

/-- An index below `bidx s` has its right end at most `s`. -/
lemma lt_of_bidx_lt {s : ℝ} {k : ℕ} (h0 : 0 ≤ s) (h52 : s < 52) (hk : bidx s ≤ k) :
    s < Rb (k + 1) :=
  (lt_Rb_bidx h0 h52).trans_le (Rb_mono (by omega))

lemma le_of_le_bidx {s : ℝ} {k : ℕ} (h0 : 0 ≤ s) (h52 : s < 52) (hk : k ≤ bidx s) : Rb k ≤ s :=
  (Rb_mono hk).trans (Rb_bidx_le h0 h52)

/-! ### The triangle function -/

/-- The left-hand side of the key inequality. -/
def TT (P Q S : ℂ) : ℝ :=
  2 * (Abar ‖Q - P‖ + Abar ‖S - Q‖ + Abar ‖S - P‖)
    - (Obar (Q - P) (S - P) + Obar (P - Q) (S - Q) + Obar (P - S) (Q - S))

lemma K2Integrand_comm (v w : ℂ) (θ : ℝ) : K2Integrand ((v, w), θ) = K2Integrand ((w, v), θ) := by
  unfold K2Integrand; simp only [or_comm, max_comm]

lemma K2fun_comm (v w : ℂ) : K2fun v w = K2fun w v := by
  unfold K2fun; simp_rw [K2Integrand_comm v w]

lemma M2fun_comm (v w : ℂ) : M2fun v w = M2fun w v := by
  unfold M2fun
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [or_comm]

lemma f2fun_comm (v w : ℂ) : f2fun v w = f2fun w v := by
  unfold f2fun; rw [K2fun_comm, M2fun_comm]

lemma Omega_comm (v w : ℂ) : Omega v w = Omega w v := by
  unfold Omega; rw [f2fun_comm]; ring

lemma Obar_comm (v w : ℂ) : Obar v w = Obar w v := by
  unfold Obar; congr 1; congr 1; ext α; exact Omega_comm _ _

lemma TT_swap12 (P Q S : ℂ) : TT Q P S = TT P Q S := by
  unfold TT
  rw [norm_sub_rev P Q, Obar_comm (Q - S) (P - S)]
  ring

lemma TT_swap23 (P Q S : ℂ) : TT P S Q = TT P Q S := by
  unfold TT
  rw [norm_sub_rev Q S, Obar_comm (S - P) (Q - P), Obar_comm (P - S) (Q - S),
    Obar_comm (P - Q) (S - Q)]
  ring

lemma TT_swap13 (P Q S : ℂ) : TT S Q P = TT P Q S := by
  rw [← TT_swap12, ← TT_swap23, TT_swap12, TT_swap23, TT_swap12]

/-! ### Boxes of triangles -/

/-- The key inequality for the triangles `PQS` with `|PQ| ≤ |PS| ≤ |QS| < 52` whose sides lie in the
base intervals `[a0, a1]`, `[b0, b1]`, `[c0, c1]`. -/
def GoodBox (a0 a1 b0 b1 c0 c1 : ℕ) : Prop :=
  ∀ P Q S : ℂ, P ≠ Q → Q ≠ S → P ≠ S → ‖Q - P‖ ≤ ‖S - P‖ → ‖S - P‖ ≤ ‖S - Q‖ → ‖S - Q‖ < 52 →
    a0 ≤ bidx ‖Q - P‖ → bidx ‖Q - P‖ ≤ a1 → b0 ≤ bidx ‖S - P‖ → bidx ‖S - P‖ ≤ b1 →
    c0 ≤ bidx ‖S - Q‖ → bidx ‖S - Q‖ ≤ c1 → TT P Q S ≤ tstar

/-! ### Interfaces: first-order values and overlap bounds -/

/-- Valid first-order values: `A(s) ≤ a[k] / 2³⁵` on the base interval `k`. -/
def FOValid (a : Array ℤ) : Prop :=
  ∀ k < NB, ∀ s : ℝ, 0 < s → Rb k ≤ s → s < Rb (k + 1) → Abar s ≤ (a[k]! : ℝ) / 2 ^ 35

/-- The overlap bound of an apex, computed from scratch. -/
def apexP (x y z : ℕ × ℕ) (step nlev : ℤ) : ℤ :=
  let sx := side30 x.1 x.2
  let sy := side30 y.1 y.2
  let sz := side30 z.1 z.2
  let gr := gammaRange sx.1 sx.2 sy.1 sy.2 sz.1 sz.2
  let k1 := if step ≤ 0 then [] else sideK sx.1 sx.2 step nlev
  let k2 := if step ≤ 0 then [] else sideK sy.1 sy.2 step nlev
  ovlGamma (sideM sx.1 sx.2) (sideM sy.1 sy.2) k1 k2 nlev gr.1 gr.2 / (32 * nlev * G * G * E15)

/-- The overlap bounds of the engines are valid. -/
def OvlSpec : Prop :=
  ∀ x y z : ℕ × ℕ, ∀ e ∈ engines, ∀ v w : ℂ, v ≠ 0 → w ≠ 0 → v ≠ w →
    ‖v‖ < 52 → ‖w‖ < 52 → ‖w - v‖ < 52 →
    x.1 ≤ bidx ‖v‖ → bidx ‖v‖ ≤ x.2 → y.1 ≤ bidx ‖w‖ → bidx ‖w‖ ≤ y.2 →
    z.1 ≤ bidx ‖w - v‖ → bidx ‖w - v‖ ≤ z.2 → (apexP x y z e.1 e.2 : ℝ) / 2 ^ 35 ≤ Obar v w

/-! ### The caches -/

/-- The caches hold the per-side data of their keys. -/
def CacheOK (c : Cache) : Prop :=
  (∀ e ∈ c.m, e.2 = sideM (side30 e.1.1 e.1.2).1 (side30 e.1.1 e.1.2).2) ∧
  (∀ e ∈ c.k, e.2 = sideK (side30 e.1.1 e.1.2.1).1 (side30 e.1.1 e.1.2.1).2 e.1.2.2.1 e.1.2.2.2)

lemma CacheOK_empty : CacheOK Cache.empty := ⟨by simp [Cache.empty], by simp [Cache.empty]⟩

lemma getM_spec {c : Cache} (hc : CacheOK c) (i0 i1 : ℕ) :
    (getM c i0 i1).1 = sideM (side30 i0 i1).1 (side30 i0 i1).2 ∧ CacheOK (getM c i0 i1).2 := by
  unfold getM
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hkey : e.1 = (i0, i1) := by
      have := List.find?_some he
      simpa using this
    refine ⟨?_, hc⟩
    rw [hc.1 e hmem, hkey]
  · refine ⟨rfl, ?_, hc.2⟩
    intro e he
    rcases List.mem_cons.mp he with h | h
    · subst h; rfl
    · exact hc.1 e h

lemma getK_spec {c : Cache} (hc : CacheOK c) (i0 i1 : ℕ) (step nlev : ℤ) :
    (getK c i0 i1 step nlev).1 =
      (if step ≤ 0 then [] else sideK (side30 i0 i1).1 (side30 i0 i1).2 step nlev) ∧
    CacheOK (getK c i0 i1 step nlev).2 := by
  unfold getK
  split_ifs with hs
  · exact ⟨rfl, hc⟩
  · split
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      have hkey : e.1 = (i0, i1, step, nlev) := by
        have := List.find?_some he
        simpa using this
      refine ⟨?_, hc⟩
      rw [hc.2 e hmem, hkey]
    · refine ⟨rfl, hc.1, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with h | h
      · subst h; rfl
      · exact hc.2 e h

lemma apexO_spec {c : Cache} (hc : CacheOK c) (x y z : ℕ × ℕ) (step nlev : ℤ) :
    (apexO c x y z step nlev).1 = apexP x y z step nlev ∧ CacheOK (apexO c x y z step nlev).2 := by
  unfold apexO apexP
  obtain ⟨e1, c1⟩ := getM_spec hc x.1 x.2
  obtain ⟨e2, c2⟩ := getM_spec c1 y.1 y.2
  obtain ⟨e3, c3⟩ := getK_spec c2 x.1 x.2 step nlev
  obtain ⟨e4, c4⟩ := getK_spec c3 y.1 y.2 step nlev
  simp only
  rw [e1, e2, e3, e4]
  exact ⟨rfl, c4⟩

lemma tryEng_spec {c : Cache} (hc : CacheOK c) (U : ℤ) (a b cc : ℕ × ℕ) (es : List (ℤ × ℤ)) :
    ((tryEng c U a b cc es).1 = true →
      ∃ e ∈ es, leT (U - apexP a b cc e.1 e.2 - apexP a cc b e.1 e.2 - apexP b cc a e.1 e.2) = true) ∧
    CacheOK (tryEng c U a b cc es).2 := by
  induction es generalizing c with
  | nil => exact ⟨fun h => by simp [tryEng] at h, hc⟩
  | cons e rest ih =>
    unfold tryEng
    obtain ⟨q1, h1⟩ := apexO_spec hc a b cc e.1 e.2
    obtain ⟨q2, h2⟩ := apexO_spec h1 a cc b e.1 e.2
    obtain ⟨q3, h3⟩ := apexO_spec h2 b cc a e.1 e.2
    simp only
    rw [q1, q2, q3]
    split_ifs with hl
    · exact ⟨fun _ => ⟨e, List.mem_cons_self _ _, hl⟩, h3⟩
    · obtain ⟨ih1, ih2⟩ := ih h3
      exact ⟨fun h => by
        obtain ⟨e', he, hle⟩ := ih1 h
        exact ⟨e', List.mem_cons_of_mem _ he, hle⟩, ih2⟩

/-! ### Range maxima -/

lemma rangeMaxAux_ge (a : Array ℤ) (n : ℕ) : ∀ (i : ℕ) (acc : ℤ),
    acc ≤ rangeMaxAux a i n acc ∧ ∀ k, i ≤ k → k < i + n → a[k]! ≤ rangeMaxAux a i n acc := by
  induction n with
  | zero => intro i acc; exact ⟨le_rfl, fun k h1 h2 => by omega⟩
  | succ n ih =>
    intro i acc
    unfold rangeMaxAux
    obtain ⟨h1, h2⟩ := ih (i + 1) (max acc a[i]!)
    refine ⟨(le_max_left _ _).trans h1, fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · subst h; exact (le_max_right _ _).trans h1
    · exact h2 k h (by omega)

lemma le_rangeMax (a : Array ℤ) {i j k : ℕ} (hik : i ≤ k) (hkj : k ≤ j) : a[k]! ≤ rangeMax a i j :=
  (rangeMaxAux_ge a (j + 1 - i) i a[i]!).2 k hik (by omega)

/-! ### The overlap is nonnegative -/

lemma K2Integrand_le (v w : ℂ) (θ : ℝ) :
    K2Integrand ((v, w), θ) ≤ KIntegrand (v, θ) + KIntegrand (w, θ) := by
  have hv := KIntegrand_nonneg (v, θ)
  have hw := KIntegrand_nonneg (w, θ)
  unfold K2Integrand
  split_ifs with h
  · rcases h with h | h
    · have e : KIntegrand (v, θ) = max (price θ - PhiF θ (rho v θ)) 0 := by
        unfold KIntegrand; simp [h]
      have := PhiF_mono θ (le_max_left (rho v θ) (rho w θ))
      have : max (price θ - PhiF θ (max (rho v θ) (rho w θ))) 0 ≤ KIntegrand (v, θ) := by
        rw [e]; exact max_le_max (by linarith) le_rfl
      linarith
    · have e : KIntegrand (w, θ) = max (price θ - PhiF θ (rho w θ)) 0 := by
        unfold KIntegrand; simp [h]
      have := PhiF_mono θ (le_max_right (rho v θ) (rho w θ))
      have : max (price θ - PhiF θ (max (rho v θ) (rho w θ))) 0 ≤ KIntegrand (w, θ) := by
        rw [e]; exact max_le_max (by linarith) le_rfl
      linarith
  · linarith

lemma K2fun_le_add (v w : ℂ) : K2fun v w ≤ Kfun v + Kfun w := by
  unfold K2fun Kfun
  rw [← integral_add (integrableOn_KIntegrand v) (integrableOn_KIntegrand w)]
  exact setIntegral_mono_on (integrableOn_K2Integrand v w)
    ((integrableOn_KIntegrand v).add (integrableOn_KIntegrand w)) measurableSet_Ico
    (fun θ _ => K2Integrand_le v w θ)

lemma M2fun_le_add (v w : ℂ) : M2fun v w ≤ Mfun v + Mfun w := by
  unfold M2fun Mfun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := wY_nonneg i
  by_cases h1 : CovY i v <;> by_cases h2 : CovY i w <;> simp [h1, h2, hw]

lemma Omega_nonneg (v w : ℂ) : 0 ≤ Omega v w := by
  unfold Omega ffun f2fun
  linarith [K2fun_le_add v w, M2fun_le_add v w]

lemma Obar_nonneg (v w : ℂ) : 0 ≤ Obar v w := by
  unfold Obar
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg (by positivity) fun α _ => Omega_nonneg _ _

/-! ### Boxes: elementary cases -/

lemma tri_facts {P Q S : ℂ} (hPQ : P ≠ Q) (h1 : ‖Q - P‖ ≤ ‖S - P‖) (h2 : ‖S - P‖ ≤ ‖S - Q‖)
    (h3 : ‖S - Q‖ < 52) :
    0 < ‖Q - P‖ ∧ ‖Q - P‖ < 52 ∧ ‖S - P‖ < 52 ∧ bidx ‖Q - P‖ ≤ bidx ‖S - P‖ ∧
      bidx ‖S - P‖ ≤ bidx ‖S - Q‖ ∧ ‖S - Q‖ ≤ ‖Q - P‖ + ‖S - P‖ := by
  have h0 : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hPQ))
  refine ⟨h0, by linarith, by linarith, bidx_mono (norm_nonneg _) h1 (by linarith),
    bidx_mono (norm_nonneg _) h2 h3, ?_⟩
  calc ‖S - Q‖ = ‖(S - P) - (Q - P)‖ := by congr 1; ring
    _ ≤ ‖S - P‖ + ‖Q - P‖ := norm_sub_le _ _
    _ = ‖Q - P‖ + ‖S - P‖ := add_comm _ _

lemma goodBox_of_ab {a0 a1 b0 b1 c0 c1 : ℕ} (h : b1 < a0) : GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ _ _ h1 h2 h3 ha0 _ _ hb1 _ _
  have := (tri_facts hPQ h1 h2 h3).2.2.2.1
  omega

lemma goodBox_of_bc {a0 a1 b0 b1 c0 c1 : ℕ} (h : c1 < b0) : GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ _ _ h1 h2 h3 _ _ hb0 _ _ hc1
  have := (tri_facts hPQ h1 h2 h3).2.2.2.2.1
  omega

lemma goodBox_tighten {a0 a1 b0 b1 c0 c1 : ℕ}
    (h : GoodBox a0 (min a1 b1) (max b0 a0) (min b1 c1) (max c0 (max b0 a0)) c1) :
    GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ hQS hPS h1 h2 h3 ha0 ha1 hb0 hb1 hc0 hc1
  obtain ⟨_, _, _, i1, i2, _⟩ := tri_facts hPQ h1 h2 h3
  exact h P Q S hPQ hQS hPS h1 h2 h3 ha0 (by omega) (by omega) (by omega) (by omega) hc1

lemma goodBox_of_empty {a0 a1 b0 b1 c0 c1 : ℕ} (h : a1 < a0 ∨ b1 < b0 ∨ c1 < c0) :
    GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S _ _ _ _ _ _ ha0 ha1 hb0 hb1 hc0 hc1
  omega

lemma goodBox_of_tri {a0 a1 b0 b1 c0 c1 : ℕ} (h : rMu (a1 + 1) + rMu (b1 + 1) < rMu c0) :
    GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ _ _ h1 h2 h3 _ ha1 _ hb1 hc0 _
  obtain ⟨h0, hq, hs, _, _, htri⟩ := tri_facts hPQ h1 h2 h3
  have e1 := lt_of_bidx_lt (norm_nonneg _) hq ha1
  have e2 := lt_of_bidx_lt (norm_nonneg _) hs hb1
  have e3 := le_of_le_bidx (norm_nonneg _) h3 hc0
  have : (rMu (a1 + 1) : ℝ) + rMu (b1 + 1) < rMu c0 := by exact_mod_cast h
  unfold Rb at e1 e2 e3
  linarith

lemma goodBox_split_a {a0 a1 b0 b1 c0 c1 : ℕ} (m : ℕ) (h1 : GoodBox a0 m b0 b1 c0 c1)
    (h2 : GoodBox (m + 1) a1 b0 b1 c0 c1) : GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 hb1 hc0 hc1
  rcases Nat.lt_or_ge m (bidx ‖Q - P‖) with h | h
  · exact h2 P Q S hPQ hQS hPS e1 e2 e3 h ha1 hb0 hb1 hc0 hc1
  · exact h1 P Q S hPQ hQS hPS e1 e2 e3 ha0 h hb0 hb1 hc0 hc1

lemma goodBox_split_b {a0 a1 b0 b1 c0 c1 : ℕ} (m : ℕ) (h1 : GoodBox a0 a1 b0 m c0 c1)
    (h2 : GoodBox a0 a1 (m + 1) b1 c0 c1) : GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 hb1 hc0 hc1
  rcases Nat.lt_or_ge m (bidx ‖S - P‖) with h | h
  · exact h2 P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 h hb1 hc0 hc1
  · exact h1 P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 h hc0 hc1

lemma goodBox_split_c {a0 a1 b0 b1 c0 c1 : ℕ} (m : ℕ) (h1 : GoodBox a0 a1 b0 b1 c0 m)
    (h2 : GoodBox a0 a1 b0 b1 (m + 1) c1) : GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 hb1 hc0 hc1
  rcases Nat.lt_or_ge m (bidx ‖S - Q‖) with h | h
  · exact h2 P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 hb1 h hc1
  · exact h1 P Q S hPQ hQS hPS e1 e2 e3 ha0 ha1 hb0 hb1 hc0 h

/-! ### Boxes: the first-order and overlap tests -/

lemma leT_spec {U : ℤ} (h : leT U = true) : (U : ℝ) / 2 ^ 35 ≤ tstar := by
  unfold leT P35 at h
  simp only [decide_eq_true_eq] at h
  have : (10000000 : ℝ) * U ≤ 1240464 * 34359738368 := by exact_mod_cast h
  unfold tstar
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The first-order bound on a box. -/
lemma Abar_le_box {av : Array ℤ} (hfo : FOValid av) {s : ℝ} (h0 : 0 < s) (h52 : s < 52) {i j : ℕ}
    (hi : i ≤ bidx s) (hj : bidx s ≤ j) : Abar s ≤ (rangeMax av i j : ℝ) / 2 ^ 35 := by
  have h := hfo (bidx s) (bidx_lt h0.le h52) s h0 (Rb_bidx_le h0.le h52) (lt_Rb_bidx h0.le h52)
  have h2 : (av[bidx s]! : ℝ) ≤ rangeMax av i j := by exact_mod_cast le_rangeMax av hi hj
  exact h.trans (div_le_div_of_nonneg_right h2 (by positivity))

lemma TT_le_first {av : Array ℤ} (hfo : FOValid av) {a0 a1 b0 b1 c0 c1 : ℕ} {P Q S : ℂ} (hPQ : P ≠ Q)
    (h1 : ‖Q - P‖ ≤ ‖S - P‖) (h2 : ‖S - P‖ ≤ ‖S - Q‖) (h3 : ‖S - Q‖ < 52)
    (ha0 : a0 ≤ bidx ‖Q - P‖) (ha1 : bidx ‖Q - P‖ ≤ a1) (hb0 : b0 ≤ bidx ‖S - P‖) (hb1 : bidx ‖S - P‖ ≤ b1)
    (hc0 : c0 ≤ bidx ‖S - Q‖) (hc1 : bidx ‖S - Q‖ ≤ c1) :
    2 * (Abar ‖Q - P‖ + Abar ‖S - Q‖ + Abar ‖S - P‖) ≤
      ((2 * (rangeMax av a0 a1 + rangeMax av b0 b1 + rangeMax av c0 c1) : ℤ) : ℝ) / 2 ^ 35 := by
  obtain ⟨h0, hq, hs, _, _, _⟩ := tri_facts hPQ h1 h2 h3
  have e1 := Abar_le_box hfo h0 hq ha0 ha1
  have e2 := Abar_le_box hfo (h0.trans_le h1) hs hb0 hb1
  have e3 := Abar_le_box hfo (h0.trans_le (h1.trans h2)) h3 hc0 hc1
  push_cast
  rw [mul_div_assoc, add_div, add_div]
  linarith

lemma goodBox_first {av : Array ℤ} (hfo : FOValid av) {a0 a1 b0 b1 c0 c1 : ℕ}
    (h : leT (2 * (rangeMax av a0 a1 + rangeMax av b0 b1 + rangeMax av c0 c1)) = true) :
    GoodBox a0 a1 b0 b1 c0 c1 := by
  intro P Q S hPQ _ _ h1 h2 h3 ha0 ha1 hb0 hb1 hc0 hc1
  have e := TT_le_first hfo hPQ h1 h2 h3 ha0 ha1 hb0 hb1 hc0 hc1
  have := leT_spec h
  unfold TT
  linarith [Obar_nonneg (Q - P) (S - P), Obar_nonneg (P - Q) (S - Q), Obar_nonneg (P - S) (Q - S)]

lemma goodBox_ovl {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpec) {a0 a1 b0 b1 c0 c1 : ℕ}
    {e : ℤ × ℤ} (he : e ∈ engines)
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
  have o1 := hov (a0, a1) (b0, b1) (c0, c1) e he (Q - P) (S - P) nPQ nPS
    (fun h => hQS (by linear_combination h)) hq hs (by rw [show S - P - (Q - P) = S - Q by ring]; exact h3)
    ha0 ha1 hb0 hb1 (by rw [show S - P - (Q - P) = S - Q by ring]; exact hc0)
    (by rw [show S - P - (Q - P) = S - Q by ring]; exact hc1)
  -- apex Q: v = P − Q, w = S − Q, w − v = S − P
  have o2 := hov (a0, a1) (c0, c1) (b0, b1) e he (P - Q) (S - Q) (by rwa [← norm_pos_iff, norm_sub_rev, norm_pos_iff])
    nQS (fun h => hPS (by linear_combination h)) (by rw [norm_sub_rev]; exact hq) h3
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hs)
    (by rw [norm_sub_rev]; exact ha0) (by rw [norm_sub_rev]; exact ha1) hc0 hc1
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hb0)
    (by rw [show S - Q - (P - Q) = S - P by ring]; exact hb1)
  -- apex S: v = P − S, w = Q − S, w − v = Q − P
  have o3 := hov (b0, b1) (c0, c1) (a0, a1) e he (P - S) (Q - S)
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

/-! ### Soundness of the branch and bound -/

/-- The specification of a result of `bbG` on a box. -/
def BSpec (a0 a1 b0 b1 c0 c1 : ℕ) (r : Bool × Cache) : Prop :=
  (r.1 = true → GoodBox a0 a1 b0 b1 c0 c1) ∧ CacheOK r.2

lemma BSpec_ite {a0 a1 b0 b1 c0 c1 : ℕ} {p : Prop} [Decidable p] {x y : Bool × Cache}
    (hx : p → BSpec a0 a1 b0 b1 c0 c1 x) (hy : ¬p → BSpec a0 a1 b0 b1 c0 c1 y) :
    BSpec a0 a1 b0 b1 c0 c1 (if p then x else y) := by
  split_ifs with h
  · exact hx h
  · exact hy h

lemma BSpec_true {a0 a1 b0 b1 c0 c1 : ℕ} {c : Cache} (hc : CacheOK c) (h : GoodBox a0 a1 b0 b1 c0 c1) :
    BSpec a0 a1 b0 b1 c0 c1 (true, c) := ⟨fun _ => h, hc⟩

lemma BSpec_false {a0 a1 b0 b1 c0 c1 : ℕ} {c : Cache} (hc : CacheOK c) :
    BSpec a0 a1 b0 b1 c0 c1 (false, c) := ⟨fun h => by simp at h, hc⟩

lemma BSpec_tighten {a0 a1 b0 b1 c0 c1 : ℕ} {r : Bool × Cache}
    (h : BSpec a0 (min a1 b1) (max b0 a0) (min b1 c1) (max c0 (max b0 a0)) c1 r) :
    BSpec a0 a1 b0 b1 c0 c1 r := ⟨fun hr => goodBox_tighten (h.1 hr), h.2⟩

lemma tryBox_spec {c : Cache} (hc : CacheOK c) {U : ℤ} {a b cc : ℕ × ℕ} {small : Bool}
    {t : Bool × Cache} (h : tryBox c U a b cc small = t) :
    (t.1 = true →
      ∃ e ∈ engines, leT (U - apexP a b cc e.1 e.2 - apexP a cc b e.1 e.2 - apexP b cc a e.1 e.2) = true) ∧
    CacheOK t.2 := by
  subst h
  unfold tryBox
  split_ifs
  · exact tryEng_spec hc U a b cc engines
  · exact ⟨fun h => by simp at h, hc⟩

theorem bbG_sound {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpec) (ws : ℤ) :
    ∀ (fuel : ℕ) (c : Cache) (a0 a1 b0 b1 c0 c1 : ℕ), CacheOK c →
      BSpec a0 a1 b0 b1 c0 c1 (bbG av ws fuel c a0 a1 b0 b1 c0 c1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c a0 a1 b0 b1 c0 c1 hc
    rw [bbG]
    exact BSpec_false hc
  | succ n ih =>
    intro c a0 a1 b0 b1 c0 c1 hc
    rw [bbG]
    dsimp only
    refine BSpec_ite (fun g1 => BSpec_true hc ?_) (fun _ => BSpec_tighten ?_)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at g1
      rcases g1 with g | g
      · exact goodBox_of_ab g
      · exact goodBox_of_bc g
    -- the tightened box
    generalize max b0 a0 = b0' at *
    generalize max c0 b0' = c0' at *
    generalize min a1 b1 = a1' at *
    generalize min b1 c1 = b1' at *
    refine BSpec_ite (fun g2 => BSpec_true hc (goodBox_of_empty ?_)) (fun _ => ?_)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at g2
      omega
    refine BSpec_ite (fun g3 => BSpec_true hc (goodBox_of_tri g3)) (fun _ => ?_)
    refine BSpec_ite (fun g4 => BSpec_true hc (goodBox_first hfo g4)) (fun _ => ?_)
    split
    · next c' heq =>
      obtain ⟨h1, h2⟩ := tryBox_spec hc heq
      obtain ⟨e, he, hl⟩ := h1 rfl
      exact BSpec_true h2 (goodBox_ovl hfo hov he hl)
    · next c' heq =>
      have hc' := (tryBox_spec hc heq).2
      simp only at hc'
      refine BSpec_ite (fun _ => BSpec_false hc') (fun _ => ?_)
      refine BSpec_ite (fun _ => ?_) (fun _ => BSpec_ite (fun _ => ?_) (fun _ => ?_))
      · -- split a
        split
        · next c'' heq2 =>
          have := ih c' a0 ((a0 + a1') / 2) b0' b1' c0' c1 hc'
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 ((a0 + a1') / 2) b0' b1' c0' c1 hc'
          rw [heq2] at h1
          have h2 := ih c'' ((a0 + a1') / 2 + 1) a1' b0' b1' c0' c1 h1.2
          exact ⟨fun hr => goodBox_split_a _ (h1.1 rfl) (h2.1 hr), h2.2⟩
      · -- split b
        split
        · next c'' heq2 =>
          have := ih c' a0 a1' b0' ((b0' + b1') / 2) c0' c1 hc'
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 a1' b0' ((b0' + b1') / 2) c0' c1 hc'
          rw [heq2] at h1
          have h2 := ih c'' a0 a1' ((b0' + b1') / 2 + 1) b1' c0' c1 h1.2
          exact ⟨fun hr => goodBox_split_b _ (h1.1 rfl) (h2.1 hr), h2.2⟩
      · -- split c
        split
        · next c'' heq2 =>
          have := ih c' a0 a1' b0' b1' c0' ((c0' + c1) / 2) hc'
          rw [heq2] at this
          exact BSpec_false this.2
        · next c'' heq2 =>
          have h1 := ih c' a0 a1' b0' b1' c0' ((c0' + c1) / 2) hc'
          rw [heq2] at h1
          have h2 := ih c'' a0 a1' b0' b1' ((c0' + c1) / 2 + 1) c1 h1.2
          exact ⟨fun hr => goodBox_split_c _ (h1.1 rfl) (h2.1 hr), h2.2⟩

/-! ### The key inequality from the checks -/

/-- Every triangle can be relabelled with `|PQ| ≤ |PS| ≤ |QS|`. -/
lemma exists_sorted (P Q S : ℂ) (hPQ : P ≠ Q) (hQS : Q ≠ S) (hPS : P ≠ S)
    (d1 : ‖Q - P‖ < 52) (d2 : ‖S - Q‖ < 52) (d3 : ‖S - P‖ < 52) :
    ∃ P' Q' S' : ℂ, P' ≠ Q' ∧ Q' ≠ S' ∧ P' ≠ S' ∧ ‖Q' - P'‖ ≤ ‖S' - P'‖ ∧ ‖S' - P'‖ ≤ ‖S' - Q'‖ ∧
      ‖S' - Q'‖ < 52 ∧ TT P' Q' S' = TT P Q S := by
  have n1 := norm_sub_rev P Q
  have n2 := norm_sub_rev P S
  have n3 := norm_sub_rev Q S
  have t1 := TT_swap12 P Q S
  have t2 := TT_swap23 P Q S
  have t3 := TT_swap13 P Q S
  have t4 : TT S P Q = TT P Q S := by rw [← TT_swap12 S P Q, t2]
  have t5 : TT Q S P = TT P Q S := by rw [← TT_swap12 Q S P, t3]
  rcases le_total ‖Q - P‖ ‖S - P‖ with h1 | h1 <;> rcases le_total ‖S - P‖ ‖S - Q‖ with h2 | h2 <;>
    rcases le_total ‖Q - P‖ ‖S - Q‖ with h3 | h3
  -- x = |PQ|, y = |PS|, z = |QS|
  · exact ⟨P, Q, S, hPQ, hQS, hPS, h1, h2, d2, rfl⟩
  · exact ⟨P, Q, S, hPQ, hQS, hPS, h1, h2, d2, rfl⟩
  · -- x ≤ z ≤ y : (Q, P, S)
    exact ⟨Q, P, S, hPQ.symm, hPS, hQS, by rw [n1]; exact h3, h2, d3, t1⟩
  · -- z ≤ x ≤ y : (Q, S, P)
    exact ⟨Q, S, P, hQS, hPS.symm, hPQ.symm, by rw [n1]; exact h3, by rw [n1, n2]; exact h1,
      by rw [n2]; exact d3, t5⟩
  · -- y ≤ x ≤ z : (P, S, Q)
    exact ⟨P, S, Q, hPS, hQS.symm, hPQ, h1, by rw [n3]; exact h3, by rw [n3]; exact d2, t2⟩
  · -- y ≤ z ≤ x : (S, P, Q)
    exact ⟨S, P, Q, hPS.symm, hPQ, hQS.symm, by rw [n2, n3]; exact h2, by rw [n3]; exact h3, d1, t4⟩
  · -- all equal : (P, S, Q)
    exact ⟨P, S, Q, hPS, hQS.symm, hPQ, h1, by rw [n3]; exact h3, by rw [n3]; exact d2, t2⟩
  · -- z ≤ y ≤ x : (S, Q, P)
    exact ⟨S, Q, P, hQS.symm, hPQ.symm, hPS.symm, by rw [n3, n2]; exact h2, by rw [n2, n1]; exact h1,
      by rw [n1]; exact d1, t3⟩

/-- **The key inequality**, from valid first-order values, valid overlap bounds and the checks of
slices covering all largest sides. -/
theorem keyIneq_of {av : Array ℤ} (hfo : FOValid av) (hov : OvlSpec) (slices : List (ℕ × ℕ))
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
  have hg := (bbG_sound hfo hov 8000 400 Cache.empty 0 (NB - 1) 0 (NB - 1) sl.1 sl.2 CacheOK_empty).1 hchk.2
  exact hg P' Q' S' h1 h2 h3 o1 o2 d (Nat.zero_le _) (by have := bidx_lt (norm_nonneg _) hq; omega)
    (Nat.zero_le _) (by have := bidx_lt (norm_nonneg _) hs; omega) hk1 hk2

end FourteenCover
