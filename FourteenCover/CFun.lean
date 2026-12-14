import FourteenCover.Imports

/-!
# The function `c(r, d, t) = (r² + d² − t²)/(2rd)`

`|r e^{iα} − d e^{iψ}|² ≤ t²` iff `cos(α − ψ) ≥ c(r, d, t)` (for `r, d > 0`). Bounds of `c` over boxes:
the maximum is attained at a corner; the minimum at a corner, or at a critical point
`r = √(d² − t²)` (value `√(1 − t²/d²)`), or symmetrically in `d`.
-/

noncomputable section

namespace FourteenCover.CA

/-- `c(r, d, t)`. -/
def cfun (r d t : ℝ) : ℝ := (r ^ 2 + d ^ 2 - t ^ 2) / (2 * r * d)

lemma cfun_symm (r d t : ℝ) : cfun r d t = cfun d r t := by
  unfold cfun; ring_nf

lemma cfun_anti_t {r d t t' : ℝ} (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t) (htt : t ≤ t') :
    cfun r d t' ≤ cfun r d t := by
  unfold cfun
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- `c(r, d) − c(r', d) = (r − r')(r r' − K)/(2 r r' d)` with `K = d² − t²`. -/
lemma cfun_sub (r r' d t : ℝ) (hr : 0 < r) (hr' : 0 < r') (hd : 0 < d) :
    cfun r d t - cfun r' d t = (r - r') * (r * r' - (d ^ 2 - t ^ 2)) / (2 * r * r' * d) := by
  unfold cfun
  field_simp
  ring

/-- **Maximum in one variable**: at an endpoint. -/
lemma cfun_le_max {r1 r2 r d t : ℝ} (h1 : 0 < r1) (hr1 : r1 ≤ r) (hr2 : r ≤ r2) (hd : 0 < d) :
    cfun r d t ≤ max (cfun r1 d t) (cfun r2 d t) := by
  have hr : 0 < r := h1.trans_le hr1
  have hr2' : 0 < r2 := hr.trans_le hr2
  by_contra hc
  push_neg at hc
  have a1 := cfun_sub r r1 d t hr h1 hd
  have a2 := cfun_sub r r2 d t hr hr2' hd
  have p1 : 0 < cfun r d t - cfun r1 d t := by linarith [le_max_left (cfun r1 d t) (cfun r2 d t)]
  have p2 : 0 < cfun r d t - cfun r2 d t := by linarith [le_max_right (cfun r1 d t) (cfun r2 d t)]
  rw [a1] at p1; rw [a2] at p2
  have q1 : 0 < (r - r1) * (r * r1 - (d ^ 2 - t ^ 2)) := by
    have := div_pos_iff.mp p1
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exfalso; have : 0 < 2 * r * r1 * d := by positivity
      linarith
  have q2 : 0 < (r - r2) * (r * r2 - (d ^ 2 - t ^ 2)) := by
    have := div_pos_iff.mp p2
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exfalso; have : 0 < 2 * r * r2 * d := by positivity
      linarith
  -- r > r1 and r r1 > K; r < r2 and r r2 < K
  have e1 : r1 < r := by
    rcases eq_or_lt_of_le hr1 with h | h
    · rw [h] at q1; simp at q1
    · exact h
  have e2 : r < r2 := by
    rcases eq_or_lt_of_le hr2 with h | h
    · rw [h] at q2; simp at q2
    · exact h
  have f1 : 0 < r * r1 - (d ^ 2 - t ^ 2) := by
    by_contra hc; push_neg at hc; nlinarith
  have f2 : r * r2 - (d ^ 2 - t ^ 2) < 0 := by
    by_contra hc; push_neg at hc; nlinarith
  nlinarith

/-- For `d ≤ t`, `c` is increasing in `r`. -/
lemma cfun_le_of_dt {r r2 d t : ℝ} (hr : 0 < r) (hr2 : r ≤ r2) (hd : 0 < d) (hdt : d ≤ t) :
    cfun r d t ≤ cfun r2 d t := by
  have hr2' : 0 < r2 := hr.trans_le hr2
  have a := cfun_sub r r2 d t hr hr2' hd
  have hK : d ^ 2 - t ^ 2 ≤ 0 := by nlinarith
  have : (r - r2) * (r * r2 - (d ^ 2 - t ^ 2)) / (2 * r * r2 * d) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    nlinarith [mul_pos hr hr2']
  linarith

/-- AM–GM: `c(r, d, t) ≥ √(d² − t²)/d` for `d > t`. -/
lemma cfun_ge_crit {r d t : ℝ} (hr : 0 < r) (hd : 0 < d) (hdt : t ^ 2 ≤ d ^ 2) :
    Real.sqrt (d ^ 2 - t ^ 2) / d ≤ cfun r d t := by
  unfold cfun
  set s := Real.sqrt (d ^ 2 - t ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = d ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  rw [div_le_div_iff₀ hd (by positivity)]
  nlinarith [sq_nonneg (r - s)]

/-- Increasing on `r ≥ √K`. -/
lemma cfun_ge_left {r1 r d t : ℝ} (h1 : 0 < r1) (hr : r1 ≤ r) (hd : 0 < d)
    (hK : d ^ 2 - t ^ 2 ≤ r1 ^ 2) : cfun r1 d t ≤ cfun r d t := by
  have hr' : 0 < r := h1.trans_le hr
  have a := cfun_sub r r1 d t hr' h1 hd
  have : 0 ≤ (r - r1) * (r * r1 - (d ^ 2 - t ^ 2)) / (2 * r * r1 * d) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by linarith)
    nlinarith
  linarith

/-- Decreasing on `r ≤ √K`. -/
lemma cfun_ge_right {r r2 d t : ℝ} (hr : 0 < r) (hr2 : r ≤ r2) (hd : 0 < d)
    (hK : r2 ^ 2 ≤ d ^ 2 - t ^ 2) : cfun r2 d t ≤ cfun r d t := by
  have hr2' : 0 < r2 := hr.trans_le hr2
  have a := cfun_sub r r2 d t hr hr2' hd
  have : 0 ≤ (r - r2) * (r * r2 - (d ^ 2 - t ^ 2)) / (2 * r * r2 * d) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    nlinarith
  linarith

/-- **Minimum in one variable.** For `r ∈ [r1, r2]` (`r1 ≥ 0`, `r > 0`) and `d > 0`: `c(r, d, t)` is at
least `c(r1, d, t)` (if `r1 > 0`, `K ≤ r1²`), or `c(r2, d, t)` (if `r2² ≤ K`), or `√K/d` (if
`r1² < K < r2²`), where `K = d² − t²`; if `K ≤ 0` and `r1 > 0`, the first case applies. -/
lemma cfun_ge_one {r1 r2 r d t : ℝ} (h0 : 0 ≤ r1) (hr : 0 < r) (hr1 : r1 ≤ r) (hr2 : r ≤ r2)
    (hd : 0 < d) (hrt : 0 < r1 ∨ t ^ 2 < d ^ 2) :
    (0 < r1 ∧ d ^ 2 - t ^ 2 ≤ r1 ^ 2 ∧ cfun r1 d t ≤ cfun r d t) ∨
    (r2 ^ 2 ≤ d ^ 2 - t ^ 2 ∧ cfun r2 d t ≤ cfun r d t) ∨
    (r1 ^ 2 < d ^ 2 - t ^ 2 ∧ d ^ 2 - t ^ 2 < r2 ^ 2 ∧ Real.sqrt (d ^ 2 - t ^ 2) / d ≤ cfun r d t) := by
  by_cases hA : d ^ 2 - t ^ 2 ≤ r1 ^ 2
  · by_cases hpos : 0 < r1
    · exact Or.inl ⟨hpos, hA, cfun_ge_left hpos hr1 hd hA⟩
    · -- r1 = 0, K ≤ 0: c is increasing, no lower bound from the left end; use the right end
      have hr10 : r1 = 0 := le_antisymm (not_lt.mp hpos) h0
      subst hr10
      exfalso
      rcases hrt with h | h
      · exact lt_irrefl _ h
      · simp at hA; linarith
  · push_neg at hA
    by_cases hB : r2 ^ 2 ≤ d ^ 2 - t ^ 2
    · exact Or.inr (Or.inl ⟨hB, cfun_ge_right hr hr2 hd hB⟩)
    · push_neg at hB
      exact Or.inr (Or.inr ⟨hA, hB, cfun_ge_crit hr hd (by nlinarith [sq_nonneg r1])⟩)

end FourteenCover.CA
