import FourteenCover.TestPts

/-!
# The M part of the first-order bound: soundness of `singleM`
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open CA

/-- The point `r e^{iα}`. -/
lemma circle_eq_ptR (r α : ℝ) : (r : ℂ) * Complex.exp (↑α * Complex.I) = ptR r (gridOf (α + 0)) := by
  rw [add_zero]
  apply Complex.ext
  · simp only [ptR, gang_gridOf]; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp only [ptR, gang_gridOf]; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `x` covers the point `y`. -/
def CovP (y x : ℂ) : Prop := 1 < torusDist y x

lemma measurableSet_CovP_circle (y : ℂ) (r : ℝ) :
    MeasurableSet {α : ℝ | CovP y ((r : ℂ) * Complex.exp (↑α * Complex.I))} := by
  have hc : Continuous fun α : ℝ => torusDist ((r : ℂ) * Complex.exp (↑α * Complex.I)) y :=
    (continuous_torusDist y).comp (by fun_prop)
  have : {α : ℝ | CovP y ((r : ℂ) * Complex.exp (↑α * Complex.I))} =
      {α : ℝ | 1 < torusDist ((r : ℂ) * Complex.exp (↑α * Complex.I)) y} := by
    ext α; simp only [CovP, mem_setOf_eq, torusDist_comm]
  rw [this]
  exact measurableSet_lt measurable_const hc.measurable

/-- The rotations of the circle of radius `r` covering `y` (`2π ×` probability). -/
def Jc (r : ℝ) (y : ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..(2 * π), {α : ℝ | CovP y ((r : ℂ) * Complex.exp (↑α * Complex.I))}.indicator 1 α

lemma integral_periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), f (α + c) = ∫ α in (0 : ℝ)..(2 * π), f α := by
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    show 2 * π + c = c + 2 * π by ring, hf.intervalIntegral_add_eq c 0, zero_add]

lemma torusDist_rot_left (y x : ℂ) : torusDist (rot (π / 3) y) x = torusDist y (rot (-(π / 3)) x) := by
  rw [← torusDist_rot y (rot (-(π / 3)) x), rot_rot]
  congr 1; rw [show π / 3 + -(π / 3) = 0 by ring]; unfold rot; simp

lemma Jc_rot (r : ℝ) (y : ℂ) : Jc r (rot (π / 3) y) = Jc r y := by
  unfold Jc
  set f : ℝ → ℝ := fun α => {α : ℝ | CovP y ((r : ℂ) * Complex.exp (↑α * Complex.I))}.indicator 1 α
    with hf
  have hper : Function.Periodic f (2 * π) := by
    intro α
    have e : Complex.exp (↑(α + 2 * π) * Complex.I) = Complex.exp (↑α * Complex.I) := by
      rw [show ((↑(α + 2 * π) : ℂ) * Complex.I) = ↑α * Complex.I + 2 * π * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hf, indicator, mem_setOf_eq, Pi.one_apply]
    by_cases hc : CovP y (↑r * Complex.exp (↑α * Complex.I))
    · rw [if_pos (by rw [e]; exact hc), if_pos hc]
    · rw [if_neg (by rw [e]; exact hc), if_neg hc]
  have h : ∀ α : ℝ, {α : ℝ | CovP (rot (π / 3) y) ((r : ℂ) * Complex.exp (↑α * Complex.I))}.indicator 1 α
      = f (α + -(π / 3)) := by
    intro α
    have e : rot (-(π / 3)) ((r : ℂ) * Complex.exp (↑α * Complex.I)) =
        (r : ℂ) * Complex.exp (↑(α + -(π / 3)) * Complex.I) := by
      unfold rot; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp only [hf, indicator, mem_setOf_eq, CovP, torusDist_rot_left, e, Pi.one_apply]
  simp_rw [h]
  exact integral_periodic_shift hper _

/-- Sums over the blocks of six. -/
lemma sum_blocks (φ : ℤ × ℤ × ℕ → ℝ) (hφ : ∀ t, φ (rotk t) = φ t) :
    ∀ l : List (ℤ × ℤ × ℕ), blocksOK l = true → (l.map φ).sum = 6 * ((repsOf l).map φ).sum
  | a :: b :: c :: d :: e :: f :: rest, hl => by
    simp only [blocksOK, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hl
    have ih := sum_blocks φ hφ rest h6
    subst h1 h2 h3 h4 h5
    simp only [List.map_cons, List.sum_cons, repsOf, hφ, ih]
    ring
  | [], _ => by simp [repsOf]
  | [_], hl => by simp [blocksOK] at hl
  | [_, _], hl => by simp [blocksOK] at hl
  | [_, _, _], hl => by simp [blocksOK] at hl
  | [_, _, _, _], hl => by simp [blocksOK] at hl
  | [_, _, _, _, _], hl => by simp [blocksOK] at hl

lemma Jc_nonneg (r : ℝ) (y : ℂ) : 0 ≤ Jc r y := by
  unfold Jc
  apply intervalIntegral.integral_nonneg (by positivity)
  intro α _
  by_cases h : α ∈ {α : ℝ | CovP y ((r : ℂ) * Complex.exp (↑α * Complex.I))} <;> simp [h]

/-- **The M average as a sum over the representatives.** -/
lemma avgRot_Mfun_eq (r : ℝ) :
    avgRot Mfun r = (2 * π)⁻¹ * (6 * (reps.map fun t => ((t.2.2 : ℝ) / 2 ^ 40) * Jc r (tpt t)).sum) := by
  unfold avgRot
  congr 1
  have hint : ∀ i : TY, IntervalIntegrable (fun α : ℝ =>
      (if CovY i ((r : ℂ) * Complex.exp (↑α * Complex.I)) then wY i else 0)) volume 0 (2 * π) := by
    intro i
    apply (intervalIntegrable_const (c := wY i)).mono_fun
    · exact (Measurable.ite ((measurableSet_CovY i).preimage (by fun_prop)) measurable_const
        measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun α => by
        have := wY_nonneg i
        dsimp only
        split_ifs <;> simp [abs_of_nonneg this, this]
  unfold Mfun
  rw [intervalIntegral.integral_finset_sum (fun i _ => hint i)]
  have hterm : ∀ i : TY, ∫ α in (0 : ℝ)..(2 * π),
      (if CovY i ((r : ℂ) * Complex.exp (↑α * Complex.I)) then wY i else 0) =
      (fun t : ℤ × ℤ × ℕ => ((t.2.2 : ℝ) / 2 ^ 40) * Jc r (tpt t)) (testData.get i) := by
    intro i
    simp only
    rw [← wY_eq, ← yPt_eq]
    unfold Jc
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext α
    simp only [indicator, mem_setOf_eq, CovP, CovY, Pi.one_apply]
    split_ifs <;> simp
  simp_rw [hterm, List.get_eq_getElem]
  rw [Fin.sum_univ_get' testData (fun t => ((t.2.2 : ℝ) / 2 ^ 40) * Jc r (tpt t))]
  unfold reps
  exact sum_blocks _ (fun t => by simp only [tpt_rotk, Jc_rot]; rfl) testData testData_blocks

end FourteenCover

namespace FourteenCover

open CA

/-! ### The boxes of the test points -/

/-- Coordinates of the test points are small. -/
def coordsSmall : List (ℤ × ℤ × ℕ) → Bool
  | [] => true
  | t :: l => decide (|t.1| ≤ 100) && decide (|t.2.1| ≤ 100) && coordsSmall l

set_option maxRecDepth 100000 in
lemma testData_small : coordsSmall testData = true := by decide

lemma small_of_mem : ∀ {l : List (ℤ × ℤ × ℕ)}, coordsSmall l = true → ∀ t ∈ l, |t.1| ≤ 100 ∧ |t.2.1| ≤ 100
  | [], _, t, ht => by simp at ht
  | s :: l, h, t, ht => by
    simp only [coordsSmall, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ht with e | e
    · subst e; exact ⟨h.1.1, h.1.2⟩
    · exact small_of_mem h.2 t e

lemma repsOf_sub : ∀ (l : List (ℤ × ℤ × ℕ)), ∀ t ∈ repsOf l, t ∈ l
  | a :: b :: c :: d :: e :: f :: rest, t, ht => by
    simp only [repsOf, List.mem_cons] at ht
    rcases ht with h | h
    · subst h; simp
    · simp [repsOf_sub rest t h]
  | [], t, ht => by simp [repsOf] at ht
  | [_], t, ht => by simp [repsOf] at ht
  | [_, _], t, ht => by simp [repsOf] at ht
  | [_, _, _], t, ht => by simp [repsOf] at ht
  | [_, _, _, _], t, ht => by simp [repsOf] at ht
  | [_, _, _, _, _], t, ht => by simp [repsOf] at ht

lemma reps_small {t : ℤ × ℤ × ℕ} (ht : t ∈ reps) : |t.1| ≤ 100 ∧ |t.2.1| ≤ 100 :=
  small_of_mem testData_small t (repsOf_sub testData t ht)

/-- The box of a test point contains it. -/
lemma tpBox_spec (t : ℤ × ℤ × ℕ) :
    sc (tpBox t.1 t.2.1).1 ≤ (tpt t).re ∧ (tpt t).re ≤ sc (tpBox t.1 t.2.1).2.1 ∧
    sc (tpBox t.1 t.2.1).2.2.1 ≤ (tpt t).im ∧ (tpt t).im ≤ sc (tpBox t.1 t.2.1).2.2.2 := by
  have hS := SC_pos
  have e1 : (tpt t).re = ((7 * (2 * t.1 + t.2.1) * 67108864 : ℤ) : ℝ) / 25 / SC := by
    simp only [tpt]; rw [SC_eq]; push_cast; ring
  have e2 : (tpt t).im = 7 * t.2.1 * (Real.sqrt 3 * SC) / 400 / SC := by
    simp only [tpt]; field_simp; ring
  have hl := S3LO_le
  have hh := sqrt3_le_S3HI
  rw [div_le_iff₀ hS] at hl
  rw [le_div_iff₀ hS] at hh
  unfold tpBox sc
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; apply div_le_div_of_nonneg_right _ hS.le
    exact ediv_le _ 25 (by norm_num) |>.trans (le_of_eq (by push_cast; ring))
  · rw [e1]; apply div_le_div_of_nonneg_right _ hS.le
    exact (le_of_eq (by push_cast; ring)).trans (cdivZ_ge _ 25 (by norm_num))
  · rw [e2]; apply div_le_div_of_nonneg_right _ hS.le
    split_ifs with hj
    · refine (ediv_le _ 400 (by norm_num)).trans ?_
      push_cast
      have : (0 : ℝ) ≤ t.2.1 := by exact_mod_cast hj
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    · refine (ediv_le _ 400 (by norm_num)).trans ?_
      push_cast
      have : (t.2.1 : ℝ) < 0 := by push_neg at hj; exact_mod_cast hj
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
  · rw [e2]; apply div_le_div_of_nonneg_right _ hS.le
    split_ifs with hj
    · refine le_trans ?_ (cdivZ_ge _ 400 (by norm_num))
      push_cast
      have : (0 : ℝ) ≤ t.2.1 := by exact_mod_cast hj
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    · refine le_trans ?_ (cdivZ_ge _ 400 (by norm_num))
      push_cast
      have : (t.2.1 : ℝ) < 0 := by push_neg at hj; exact_mod_cast hj
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith

end FourteenCover

namespace FourteenCover

open CA

lemma tpBox_bounds {t : ℤ × ℤ × ℕ} (h1 : |t.1| ≤ 100) (h2 : |t.2.1| ≤ 100) :
    |(tpBox t.1 t.2.1).1| ≤ 2 ^ 40 ∧ |(tpBox t.1 t.2.1).2.1| ≤ 2 ^ 40 ∧
    |(tpBox t.1 t.2.1).2.2.1| ≤ 2 ^ 40 ∧ |(tpBox t.1 t.2.1).2.2.2| ≤ 2 ^ 40 ∧
    (tpBox t.1 t.2.1).1 ≤ (tpBox t.1 t.2.1).2.1 ∧ (tpBox t.1 t.2.1).2.2.1 ≤ (tpBox t.1 t.2.1).2.2.2 := by
  rw [abs_le] at h1 h2
  unfold tpBox cdivZ
  simp only [abs_le]
  rw [S3LO_eq, S3HI_eq]
  split_ifs <;> omega

/-- **Soundness of the M part of one representative.** -/
lemma Jc_le {r1 r2 : ℤ} (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 ≤ 2 ^ 40) {t : ℤ × ℤ × ℕ}
    (ht : t ∈ reps) {r : ℝ} (hr : 0 < r) (hr1 : sc r1 ≤ r) (hr2 : r ≤ sc r2) :
    Jc r (tpt t) ≤ (2 * π / G) * (G - innerMeas (family r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1
      (tpBox t.1 t.2.1).2.2.1 (tpBox t.1 t.2.1).2.2.2 SC SC true false none)) := by
  obtain ⟨s1, s2⟩ := reps_small ht
  obtain ⟨b0, b1, b2, b3, bx,by'⟩ := tpBox_bounds s1 s2
  obtain ⟨c0, c1, c2, c3⟩ := tpBox_spec t
  have hSC : (0 : ℤ) < SC := SC_posZ
  have hs := (family_spec (wi := true) (wo := false) (dir := none) h0 h12 h2 hSC.le le_rfl
    (by rw [SC_eq]; norm_num) b0 b1 b2 b3 bx by' (fun _ _ h => by simp at h) (fun _ => hSC)
    (fun h => by simp at h)).1 rfl
  obtain ⟨hok, hmerged⟩ := hs
  -- the test point is admissible
  have hF : FAdm r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1 (tpBox t.1 t.2.1).2.2.1
      (tpBox t.1 t.2.1).2.2.2 SC SC none r (tpt t) 1 :=
    ⟨⟨hr, hr1, hr2, c0, c1, c2, c3, zero_le_one, by unfold sc; rw [div_self SC_pos.ne'],
      by unfold sc; rw [div_self SC_pos.ne']⟩, fun _ _ h => by simp at h⟩
  -- a point in a closed disk does not cover the test point
  have notcov : ∀ α : ℝ, ∀ m n : ℤ,
      ‖ptR r (gridOf (α + 0)) - (tpt t + latticePt m n)‖ ≤ 1 →
      ¬ CovP (tpt t) ((r : ℂ) * Complex.exp (↑α * Complex.I)) := by
    intro α m n hle hcov
    unfold CovP at hcov
    have := torusDist_le (tpt t) ((r : ℂ) * Complex.exp (↑α * Complex.I)) (-m) (-n)
    rw [circle_eq_ptR] at this hcov
    have e : tpt t - ptR r (gridOf (α + 0)) - latticePt (-m) (-n) =
        -(ptR r (gridOf (α + 0)) - (tpt t + latticePt m n)) := by
      rw [← latticePt_neg]; ring
    rw [e, norm_neg] at this
    linarith
  revert hok hmerged
  unfold innerMeas
  generalize (family r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1 (tpBox t.1 t.2.1).2.2.1
    (tpBox t.1 t.2.1).2.2.2 SC SC true false none).inner = o
  intro hok hmerged
  cases o with
  | none =>
    simp only [sub_self, mul_zero]
    have hz : ∀ α : ℝ, ¬ CovP (tpt t) ((r : ℂ) * Complex.exp (↑α * Complex.I)) := by
      intro α
      obtain ⟨m, n, h⟩ := hok (gridOf (α + 0)) r (tpt t) 1 hF
      exact notcov α m n h
    unfold Jc
    simp only [show {α : ℝ | CovP (tpt t) ((r : ℂ) * Complex.exp (↑α * Complex.I))} = ∅ from
      Set.eq_empty_of_forall_not_mem hz, indicator_empty, intervalIntegral.integral_zero, le_refl]
  | some L =>
    simp only
    have hL := hmerged L rfl
    obtain ⟨_, hin⟩ := hok
    refine le_of_eq_of_le ?_ (integral_event_le (measurableSet_CovP_circle (tpt t) r) L hL 0 ?_)
    · rfl
    · intro α hα hg
      obtain ⟨m, n, h⟩ := hin _ hg r (tpt t) 1 hF
      exact notcov α m n h hα

lemma list_sum_div {α : Type*} (f : α → ℝ) (c : ℝ) :
    ∀ l : List α, (l.map f).sum / c = (l.map fun t => f t / c).sum
  | [] => by simp
  | t :: l => by simp only [List.map_cons, List.sum_cons]; rw [add_div, list_sum_div f c l]

lemma foldl_add_eq {α : Type*} (F : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun acc t => acc + F t) a = a + (l.map F).sum
  | [], a => by simp
  | t :: l, a => by simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [foldl_add_eq F l]; ring

lemma arith_M (w X : ℝ) (hG : (0 : ℝ) < G) :
    (2 * π)⁻¹ * (6 * (w / 2 ^ 40 * ((2 * π / G) * X))) = 6 * w * X / ((G : ℝ) * 2 ^ 40) := by
  have hpi := Real.pi_pos
  field_simp
  ring

/-- **Soundness of `singleM`.** -/
theorem singleM_sound {r1 r2 : ℤ} (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 ≤ 2 ^ 40) {r : ℝ}
    (hr : 0 < r) (hr1 : sc r1 ≤ r) (hr2 : r ≤ sc r2) :
    avgRot Mfun r ≤ (singleM r1 r2 : ℝ) / (G * 2 ^ 40) := by
  rw [avgRot_Mfun_eq]
  have hG : (0 : ℝ) < G := by rw [G_real]; norm_num
  set iM : ℤ × ℤ × ℕ → ℤ := fun t => innerMeas (family r1 r2 (tpBox t.1 t.2.1).1 (tpBox t.1 t.2.1).2.1
    (tpBox t.1 t.2.1).2.2.1 (tpBox t.1 t.2.1).2.2.2 SC SC true false none) with hiM
  have e : singleM r1 r2 = (reps.map fun t => 6 * (t.2.2 : ℤ) * (G - iM t)).sum := by
    have := foldl_add_eq (fun t => 6 * (t.2.2 : ℤ) * (G - iM t)) reps 0
    rw [zero_add] at this
    rw [← this]
    rfl
  have hJall : ∀ t ∈ reps, Jc r (tpt t) ≤ (2 * π / G) * (G - (iM t : ℝ)) :=
    fun t ht => Jc_le h0 h12 h2 ht hr hr1 hr2
  clear_value iM
  have e2 : ((singleM r1 r2 : ℤ) : ℝ) / (G * 2 ^ 40) =
      (reps.map fun t => 6 * (t.2.2 : ℝ) * ((G : ℝ) - (iM t : ℝ)) / ((G : ℝ) * 2 ^ 40)).sum := by
    rw [e, Int.cast_list_sum, List.map_map, list_sum_div]
    refine congrArg List.sum (List.map_congr_left (fun t _ => ?_))
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [e2, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro t ht
  have hJ := hJall t ht
  have hw : (0 : ℝ) ≤ (t.2.2 : ℝ) := by positivity
  have hpi : 0 < π := Real.pi_pos
  calc (2 * π)⁻¹ * (6 * ((t.2.2 : ℝ) / 2 ^ 40 * Jc r (tpt t)))
      ≤ (2 * π)⁻¹ * (6 * ((t.2.2 : ℝ) / 2 ^ 40 * ((2 * π / G) * (G - (iM t : ℝ))))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith))
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hJ (div_nonneg hw (by norm_num))
    _ = 6 * (t.2.2 : ℝ) * ((G : ℝ) - (iM t : ℝ)) / ((G : ℝ) * 2 ^ 40) := arith_M _ _ hG

end FourteenCover
