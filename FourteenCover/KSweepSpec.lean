import FourteenCover.KPiece

/-!
# The sweep: `sweepK` bounds the rotation average of `K`

`avgRot Kfun r ≤ 3π · sweepK / G²` for `r1 ≤ 2²⁷ r ≤ r2`.

Everything in this file is proved (no `sorry`).
-/

noncomputable section

open Set MeasureTheory ComplexConjugate
open scoped Real

namespace FourteenCover

open FourteenCover.C64 FourteenCover.I64 FourteenCover.KC FourteenCover.KT FourteenCover.T64

/-! ### The piece lengths -/

lemma mem_evenDivs {d : ℕ} (h : d ∈ evenDivs) : 2 ≤ d ∧ d ∣ 491520 ∧ 2 ∣ d := by
  unfold evenDivs at h
  rw [List.mem_mergeSort] at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at h
  obtain ⟨e, he, f, hf, rfl⟩ := h
  have h15 : 2 ^ (e + 1) ∣ 2 ^ 15 := Nat.pow_dvd_pow 2 (by omega)
  have h2 : 2 ∣ 2 ^ (e + 1) := dvd_pow_self 2 (by omega)
  have hp : 2 ≤ 2 ^ (e + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e491 : (491520 : ℕ) = 2 ^ 15 * 15 := by norm_num
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by omega, by rw [e491]; exact Nat.mul_dvd_mul h15 (by norm_num), dvd_mul_of_dvd_left h2 _⟩
  · exact ⟨by omega, by rw [e491]; exact Nat.mul_dvd_mul h15 (by norm_num), dvd_mul_of_dvd_left h2 _⟩
  · exact ⟨by omega, by rw [e491]; exact Nat.mul_dvd_mul h15 (by norm_num), dvd_mul_of_dvd_left h2 _⟩
  · exact ⟨by omega, by rw [e491]; exact Nat.mul_dvd_mul h15 (by norm_num), dvd_mul_of_dvd_left h2 _⟩

lemma d_spec (Pneed : ℤ) :
    (2 ≤ ((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2 ∧
      ((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2 ∣ 491520 ∧
      2 ∣ ((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2) ∧
    (((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2 = 2 ∨
      Pneed * ((((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2 : ℕ) : ℤ)
        ≤ 491520) := by
  cases h : (evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head? with
  | none => exact ⟨⟨le_refl _, by norm_num, dvd_refl _⟩, Or.inl rfl⟩
  | some dd =>
    simp only [Option.getD_some]
    have hm := List.mem_of_mem_head? h
    rw [List.mem_filter] at hm
    obtain ⟨hm1, hm2⟩ := hm
    exact ⟨mem_evenDivs hm1, Or.inr (by simpa using hm2)⟩

/-! ### Values of the pieces -/

lemma ofNat_U32_lt (m : UInt32) : (Int64.ofNat m.toNat).toInt < 2 ^ 32 := by
  have h := m.toNat_lt_size
  have hs : UInt32.size = 4294967296 := rfl
  rw [toInt_ofNat _ (by unfold T; omega)]
  push_cast; omega

lemma neg_one_lt : ((-1 : Int64)).toInt < 2 ^ 32 := by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num

lemma cartMax_lt (g : TGeom) (DT : ByteArray) (W qx qyl qyh e2 : Int64) :
    (cartMax g DT W qx qyl qyh e2).toInt < 2 ^ 32 := by
  unfold cartMax
  simp only
  split_ifs
  · exact neg_one_lt
  · exact neg_one_lt
  · exact ofNat_U32_lt _

set_option maxHeartbeats 1000000 in
lemma polarMax_lt (PT RM : ByteArray) (qx qyl qyh eps : Int64) :
    (polarMax PT RM qx qyl qyh eps).toInt < 2 ^ 32 := by
  unfold polarMax
  by_cases h1 : (qx < 0 || qyl < 0) = true
  · rw [if_pos h1]; exact neg_one_lt
  rw [if_neg h1]
  generalize (isqrtLo (qx * qx + qyl * qyl)).toInt = ql
  generalize (isqrtHi (qx * qx + qyh * qyh)).toInt = qh
  generalize polarJ qx qyl qyh ql eps.toInt = jr
  dsimp only
  split_ifs
  all_goals first | exact neg_one_lt | exact ofNat_U32_lt _

lemma pieceTail_lt (g : TGeom) (DT PT RM : ByteArray) (W eps ac bc : Int64) :
    (pieceTail g DT PT RM W eps ac bc).toInt < 2 ^ 32 := by
  unfold pieceTail
  simp only
  split_ifs
  · exact polarMax_lt _ _ _ _ _ _
  · exact neg_one_lt
  · exact cartMax_lt _ _ _ _ _ _ _

lemma pieceMax_lt (g : TGeom) (DT PT RM : ByteArray) (W rm half rmdphi : Int64) (j : ℕ) :
    (pieceMax g DT PT RM W rm half rmdphi j).toInt < 2 ^ 32 := by
  unfold pieceMax
  simp only
  split_ifs
  · exact neg_one_lt
  · exact neg_one_lt
  · exact pieceTail_lt _ _ _ _ _ _ _ _

/-! ### The loop over the pieces -/

lemma sweep_go_spec (g : TGeom) (DT PT RM : ByteArray) (W : Int64) (d : ℕ) (rmI halfI rdI : Int64) :
    ∀ (n k : ℕ) (acc : Int64), 0 ≤ acc.toInt → acc.toInt + n * 2 ^ 32 < 2 ^ 62 →
      0 ≤ (sweepK.go g DT PT RM W d rmI halfI rdI k n acc).toInt →
      (∀ t < n, 0 ≤ (pieceMax g DT PT RM W rmI halfI rdI ((k + t) * d + d / 2)).toInt) ∧
      (sweepK.go g DT PT RM W d rmI halfI rdI k n acc).toInt =
        acc.toInt + ∑ t ∈ Finset.range n, (pieceMax g DT PT RM W rmI halfI rdI ((k + t) * d + d / 2)).toInt
  | 0, k, acc, _, _, _ => ⟨fun t ht => absurd ht (Nat.not_lt_zero t), by simp [sweepK.go]⟩
  | n + 1, k, acc, h0, h1, h2 => by
    rw [sweepK.go.eq_2] at h2 ⊢
    have hlt := pieceMax_lt g DT PT RM W rmI halfI rdI (k * d + d / 2)
    by_cases hv : pieceMax g DT PT RM W rmI halfI rdI (k * d + d / 2) < 0
    · rw [if_pos hv] at h2
      exact absurd h2 (by rw [show (-1 : Int64).toInt = -1 from rfl]; norm_num)
    rw [if_neg hv] at h2 ⊢
    rw [lt_iff, show (0 : Int64).toInt = 0 from rfl, not_lt] at hv
    have hacc : (acc + pieceMax g DT PT RM W rmI halfI rdI (k * d + d / 2)).toInt =
        acc.toInt + (pieceMax g DT PT RM W rmI halfI rdI (k * d + d / 2)).toInt :=
      toInt_add _ _ (by unfold T; push_cast at h1; omega) (by unfold T; push_cast at h1; omega)
    obtain ⟨ih1, ih2⟩ := sweep_go_spec g DT PT RM W d rmI halfI rdI n (k + 1) _ (by rw [hacc]; omega)
      (by rw [hacc]; push_cast at h1 ⊢; omega) h2
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases t with _ | t
      · simpa using hv
      · have := ih1 t (by omega)
        rwa [show k + 1 + t = k + (t + 1) by ring] at this
    · rw [ih2, hacc, Finset.sum_range_succ']
      simp only [add_zero]
      have : ∀ t, k + 1 + t = k + (t + 1) := fun t => by ring
      simp_rw [this]
      ring

/-! ### `K` on circles -/

lemma Kfun_rot_eq (r α : ℝ) : Kfun (rot α (r : ℂ)) = ∫ θ in Ico 0 (2 * π), KIntegrand (rot α (r : ℂ), θ) := rfl

lemma measurable_Kfun_circle (r : ℝ) : Measurable (fun α : ℝ => Kfun (rot α (r : ℂ))) := by
  have : (fun α : ℝ => Kfun (rot α (r : ℂ))) =
      fun α => ∫ θ, (fun α θ => KIntegrand (rot α (r : ℂ), θ)) α θ ∂(volume.restrict (Ico 0 (2 * π))) := by
    ext α; rfl
  rw [this]
  exact ((measurable_KI_rot (r : ℂ)).stronglyMeasurable.integral_prod_right).measurable

lemma abs_Kfun_le (x : ℂ) : |Kfun x| ≤ 2 * π := by
  unfold Kfun
  have := norm_setIntegral_le_of_norm_le_const_ae (s := Ico (0 : ℝ) (2 * π)) (C := 1) (μ := volume)
    (f := fun θ => KIntegrand (x, θ)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using KIntegrand_le_price' x θ)
  simp only [Real.norm_eq_abs, Real.volume_Ico, sub_zero, one_mul] at this
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

lemma intervalIntegrable_Kfun_circle (r a b : ℝ) :
    IntervalIntegrable (fun α : ℝ => Kfun (rot α (r : ℂ))) volume a b :=
  (intervalIntegrable_const (c := 2 * π)).mono_fun (measurable_Kfun_circle r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun α => by
      simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using abs_Kfun_le (rot α (r : ℂ)))

/-- **Reduction to `[0, π/6]`.** -/
lemma Kcircle_reduce (r : ℝ) :
    ∫ α in (0 : ℝ)..(2 * π), Kfun (rot α (r : ℂ)) = 12 * ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ)) := by
  have hpi := Real.pi_pos
  set f := fun α : ℝ => Kfun (rot α (r : ℂ)) with hf
  have hper : Function.Periodic f (π / 3) := fun α => by
    simp only [hf]
    rw [show α + π / 3 = π / 3 + α by ring, ← rot_rot, Kfun_rot]
  have hneg : ∀ α, f (-α) = f α := fun α => by
    simp only [hf]
    rw [← rot_conj_real, Kfun_conj]
  have h6 := hper.intervalIntegral_add_zsmul_eq 6 0 (fun a b => intervalIntegrable_Kfun_circle r a b)
  rw [show (0 : ℝ) + (6 : ℤ) • (π / 3) = 2 * π by simp; ring, zero_add] at h6
  show ∫ α in (0 : ℝ)..(2 * π), f α = 12 * ∫ α in (0 : ℝ)..(π / 6), f α
  rw [h6]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_Kfun_circle r 0 (π / 6))
    (intervalIntegrable_Kfun_circle r (π / 6) (π / 3))
  have hrefl : ∫ α in (π / 6)..(π / 3), f α = ∫ α in (0 : ℝ)..(π / 6), f α := by
    have := intervalIntegral.integral_comp_sub_left f (a := 0) (b := π / 6) (π / 3)
    rw [show π / 3 - π / 6 = π / 6 by ring, sub_zero] at this
    rw [← this]
    congr 1; ext α
    rw [show π / 3 - α = -α + π / 3 by ring, hper, hneg]
  rw [← hsplit, hrefl]
  simp only [Int.cast_ofNat, zsmul_eq_mul]
  ring

lemma avgRot_Kfun_reduce (r : ℝ) :
    avgRot Kfun r = (2 * π)⁻¹ * (12 * ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ))) := by
  unfold avgRot
  rw [← Kcircle_reduce]
  congr 2; ext α
  unfold rot; ring_nf

/-! ### Points of a piece -/

lemma chord_le (α φ : ℝ) :
    ‖(⟨Real.cos α, Real.sin α⟩ : ℂ) - ⟨Real.cos φ, Real.sin φ⟩‖ ≤ |α - φ| := by
  have h1 : ‖(⟨Real.cos α, Real.sin α⟩ : ℂ) - ⟨Real.cos φ, Real.sin φ⟩‖ ^ 2 = 2 - 2 * Real.cos (α - φ) := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [Real.cos_sub]
    have := Real.cos_sq_add_sin_sq α
    have := Real.cos_sq_add_sin_sq φ
    nlinarith
  have h2 := Real.one_sub_sq_div_two_le_cos (x := α - φ)
  have h3 : ‖(⟨Real.cos α, Real.sin α⟩ : ℂ) - ⟨Real.cos φ, Real.sin φ⟩‖ ^ 2 ≤ |α - φ| ^ 2 := by
    rw [h1, sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) (by norm_num)).mp h3

lemma rot_real (α r : ℝ) : rot α (r : ℂ) = ⟨r * Real.cos α, r * Real.sin α⟩ := by
  unfold rot
  apply Complex.ext
  · simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  · simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

/-- A point of the circle near the midpoint of a piece. -/
lemma piece_point {r R α φ ε : ℝ} (hR : 0 ≤ R) (hα : |α - φ| ≤ ε) :
    ‖(2 ^ 27 : ℝ) • rot α (r : ℂ) - ⟨R * Real.cos φ, R * Real.sin φ⟩‖ ≤ |2 ^ 27 * r - R| + R * ε := by
  rw [rot_real]
  have e : (2 ^ 27 : ℝ) • (⟨r * Real.cos α, r * Real.sin α⟩ : ℂ) - ⟨R * Real.cos φ, R * Real.sin φ⟩ =
      ((2 ^ 27 * r - R : ℝ) : ℂ) * ⟨Real.cos α, Real.sin α⟩ +
        (R : ℂ) * ((⟨Real.cos α, Real.sin α⟩ : ℂ) - ⟨Real.cos φ, Real.sin φ⟩) := by
    apply Complex.ext <;> simp <;> ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hR]
  have hu : ‖(⟨Real.cos α, Real.sin α⟩ : ℂ)‖ = 1 := by
    have := norm_polar (R := 1) (ψ := α) (by norm_num)
    simpa using this
  rw [hu, mul_one]
  have := chord_le α φ
  have : R * ‖(⟨Real.cos α, Real.sin α⟩ : ℂ) - ⟨Real.cos φ, Real.sin φ⟩‖ ≤ R * ε :=
    mul_le_mul_of_nonneg_left (this.trans hα) hR
  linarith

/-! ### The sweep -/

/-- The integral over `[0, π/6]` split into `P` pieces of length `π d / 2949120`. -/
lemma pieces_integral_le {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) {P d : ℕ}
    (hPd : P * d = 491520) (v : ℕ → ℝ)
    (hb : ∀ k < P, ∀ α ∈ Ioo (π * (k * d) / 2949120) (π * ((k + 1) * d) / 2949120), f α ≤ v k) :
    ∫ α in (0 : ℝ)..(π / 6), f α ≤ ∑ k ∈ Finset.range P, (π * d / 2949120) * v k := by
  have hpi := Real.pi_pos
  set a : ℕ → ℝ := fun k => π * (k * d) / 2949120 with ha
  have h0 : a 0 = 0 := by simp [ha]
  have hP : a P = π / 6 := by
    simp only [ha]
    have : ((P : ℝ) * d) = 491520 := by exact_mod_cast hPd
    rw [this]; ring
  rw [← h0, ← hP, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf (a k) (a (k + 1)))]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  have hle : a k ≤ a (k + 1) := by
    simp only [ha]; push_cast
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hpi.le
    nlinarith [show (0 : ℝ) ≤ d by positivity]
  have := integral_le_of_Ioo hle (hf _ _) (fun α hα => hb k hk α (by simpa [ha] using hα))
  calc ∫ x in a k..a (k + 1), f x ≤ (a (k + 1) - a k) * v k := this
    _ = (π * d / 2949120) * v k := by simp only [ha]; push_cast; ring

/-- The angular radius of a piece is covered by `rmdphi + 2`. -/
lemma rmdphi_ok {rm r2 : ℤ} {d : ℕ} (hrm0 : 0 ≤ rm) (hrm : rm ≤ r2) (hX : r2 * d ≤ 2 ^ 35) :
    (rm : ℝ) * (π * ((d : ℝ) / 2) / 2949120) ≤ (FourteenCover.C.cdiv (r2 * (128 * d) * 416118) 100000000000000 : ℤ) + 2 := by
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hc := FourteenCover.TT.le_cdiv (r2 * (128 * d) * 416118) 100000000000000 (by norm_num)
  have hX' : (r2 : ℝ) * d ≤ 2 ^ 35 := by exact_mod_cast hX
  have hrm' : (rm : ℝ) ≤ r2 := by exact_mod_cast hrm
  have hrm0' : (0 : ℝ) ≤ rm := by exact_mod_cast hrm0
  have hd : (0 : ℝ) ≤ d := by positivity
  have h1 : (rm : ℝ) * d ≤ r2 * d := mul_le_mul_of_nonneg_right hrm' hd
  have h2 : π * ((rm : ℝ) * d) ≤ 3.141593 * (r2 * d) := by
    have := mul_le_mul_of_nonneg_left h1 hpi0.le
    have : π * ((r2 : ℝ) * d) ≤ 3.141593 * (r2 * d) :=
      mul_le_mul_of_nonneg_right hpi.le (by nlinarith)
    linarith
  push_cast at hc
  have e : (rm : ℝ) * (π * ((d : ℝ) / 2) / 2949120) = π * ((rm : ℝ) * d) / 5898240 := by ring
  rw [e]
  have h3 : (r2 : ℝ) * (128 * d) * 416118 / 100000000000000 = (r2 * d) * (128 * 416118 / 100000000000000) := by ring
  rw [h3] at hc
  have h4 : (0 : ℝ) ≤ r2 * d := by nlinarith
  nlinarith

/-- The choice of the piece length: `r2 d ≤ 2³⁵`. -/
lemma rd_bound {r2 Pneed : ℤ} {d : ℕ} (h0 : 0 ≤ r2) (h2 : r2 < 2 ^ 33)
    (hP : FourteenCover.C.cdiv (355 * r2 * 16384) (113 * 12 * 134217728) ≤ Pneed)
    (hd : d = 2 ∨ Pneed * (d : ℤ) ≤ 491520) : r2 * d ≤ 2 ^ 35 := by
  rcases hd with rfl | hd
  · push_cast; omega
  · have hc : 355 * r2 * 16384 ≤ FourteenCover.C.cdiv (355 * r2 * 16384) (113 * 12 * 134217728) * (113 * 12 * 134217728) := by
      unfold FourteenCover.C.cdiv
      have := Int.ediv_mul_le (-(355 * r2 * 16384)) (show (113 * 12 * 134217728 : ℤ) ≠ 0 by norm_num)
      linarith
    have hd0 : (0 : ℤ) ≤ d := by positivity
    have h3 : 355 * r2 * 16384 * d ≤ Pneed * (113 * 12 * 134217728) * d := by
      have := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hP (by norm_num))) hd0
      linarith
    nlinarith

lemma toI_small (x : ℤ) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) : (toI x).toInt = x := by
  unfold toI; exact toInt_ofInt _ (by unfold T; omega) (by unfold T; omega)

lemma avgRot_Kfun_le (r : ℝ) : avgRot Kfun r ≤ 2 * π := by
  have hpi := Real.pi_pos
  rw [avgRot_Kfun_reduce]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 6) (C := 2 * π)
    (f := fun α => Kfun (rot α (r : ℂ))) (fun α _ => by
      simpa [Real.norm_eq_abs] using abs_Kfun_le (rot α (r : ℂ)))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 6)] at h
  have := (abs_le.mp h).2
  rw [show (2 * π)⁻¹ * (12 * ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ))) =
    (6 / π) * ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ)) by field_simp; ring]
  calc (6 / π) * ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ)) ≤ (6 / π) * (2 * π * (π / 6)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 * π := by field_simp; ring

set_option maxHeartbeats 4000000 in
/-- **The sweep**: `avgRot Kfun r ≤ 3π · sweepK / G²` for `r1 ≤ 2²⁷ r ≤ r2`. -/
theorem sweepK_spec {g : TGeom} (hg : GeomOK g) {Tb DT PT RM : ByteArray}
    (hT : TabOK Tb (g.NI * g.NJ) (tabF g)) {W : ℕ} (hD : DilOK g Tb DT W) (hW : W ≤ 1000)
    (hWs : (Int64.ofNat W <<< g.cs).toInt = W * 8192)
    (hP : TabOK PT (983 * 512) polF) (hR : TabOK RM 983 (fun k => maxRow PT (k * 512) 0 512 0))
    {r1 r2 : ℤ} (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) (h2 : r2 < 2 ^ 33) {r : ℝ} (hr1 : (r1 : ℝ) ≤ 2 ^ 27 * r)
    (hr2 : 2 ^ 27 * r ≤ r2) :
    avgRot Kfun r ≤ 3 * π * (sweepK g DT PT RM (Int64.ofNat W) r1 r2 : ℝ) / 1509949440 ^ 2 := by
  have hpi := Real.pi_pos
  have hN := hg.N
  unfold sweepK
  dsimp only
  rw [hN]
  generalize hPn : max 8 (FourteenCover.C.cdiv (355 * r2 * 16384) (113 * 12 * 134217728)) = Pneed
  obtain ⟨⟨hd2, hd491, hdev⟩, hdc⟩ := d_spec Pneed
  generalize ((evenDivs.filter fun (dd : ℕ) => decide (Pneed * (dd : ℤ) ≤ 491520)).head?).getD 2 = d
    at hd2 hd491 hdev hdc ⊢
  have hX : r2 * d ≤ 2 ^ 35 := rd_bound (by omega) h2 (by rw [← hPn]; exact le_max_right _ _) hdc
  have hPd : 491520 / d * d = 491520 := Nat.div_mul_cancel hd491
  have hd491' : d ≤ 491520 := Nat.le_of_dvd (by norm_num) hd491
  have hP' : (491520 / d : ℕ) ≤ 245760 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  generalize 491520 / d = P at hPd hP' ⊢
  -- the radius data
  set rm := (r1 + r2) / 2 with hrm
  have hrm1 : r1 ≤ rm := by omega
  have hrm2 : rm ≤ r2 := by omega
  set half := max (r2 - rm) (rm - r1) with hhalf
  have hh1 : 0 ≤ half := le_trans (by omega) (le_max_left _ _)
  have hh2 : half ≤ 2 ^ 34 := max_le (by omega) (by omega)
  set rmdphi := FourteenCover.C.cdiv (r2 * (128 * d) * 416118) 100000000000000 with hrmd
  have hrd1 : 0 ≤ rmdphi := by
    rw [hrmd]; unfold FourteenCover.C.cdiv
    have : 0 ≤ r2 * (128 * (d : ℤ)) * 416118 := by have : 0 ≤ r2 := by omega
                                                   positivity
    generalize r2 * (128 * (d : ℤ)) * 416118 = X at this ⊢
    omega
  have hrd2 : rmdphi ≤ 2 ^ 34 := by
    rw [hrmd]; unfold FourteenCover.C.cdiv
    have h1 : r2 * (128 * (d : ℤ)) * 416118 ≤ 2 ^ 35 * 128 * 416118 := by nlinarith
    have : -(2 ^ 35 * 128 * 416118) / 100000000000000 ≤ -(r2 * (128 * (d : ℤ)) * 416118) / 100000000000000 :=
      Int.ediv_le_ediv (by norm_num) (by linarith)
    have e : (-(2 ^ 35 * 128 * 416118) : ℤ) / 100000000000000 = -18302 := by norm_num
    rw [e] at this
    omega
  have erm : (toI rm).toInt = rm := toI_small rm (by omega) (by omega)
  have ehalf : (toI half).toInt = half := toI_small half (by omega) (by omega)
  have erd : (toI rmdphi).toInt = rmdphi := toI_small rmdphi (by omega) (by omega)
  -- the loop
  generalize hs : sweepK.go g DT PT RM (Int64.ofNat W) d (toI rm) (toI half) (toI rmdphi) 0 P 0 = s
  by_cases hneg : s < 0
  · rw [if_pos hneg]
    refine (avgRot_Kfun_le r).trans ?_
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  rw [if_neg hneg]
  rw [lt_iff, show (0 : Int64).toInt = 0 from rfl, not_lt] at hneg
  obtain ⟨hall, hsum⟩ := sweep_go_spec g DT PT RM (Int64.ofNat W) d (toI rm) (toI half) (toI rmdphi)
    P 0 0 (by rw [show (0 : Int64).toInt = 0 from rfl]) (by
      rw [show (0 : Int64).toInt = 0 from rfl]; omega) (by rw [hs]; exact hneg)
  rw [hs] at hsum
  simp only [zero_add, show (0 : Int64).toInt = 0 from rfl] at hall hsum
  -- the pointwise bound on each piece
  have hb : ∀ k < P, ∀ α ∈ Ioo (π * (k * d) / 2949120) (π * ((k + 1) * d) / 2949120),
      Kfun (rot α (r : ℂ)) ≤ π * (pieceMax g DT PT RM (Int64.ofNat W) (toI rm) (toI half) (toI rmdphi)
        (k * d + d / 2)).toInt / 6039797760 := by
    intro k hk α hα
    have hj : k * d + d / 2 ≤ 1474560 := by
      have : (k + 1) * d ≤ 491520 := by rw [← hPd]; exact Nat.mul_le_mul_right d hk
      rw [add_mul, one_mul] at this
      omega
    refine pieceMax_spec hg hT hD hW hWs hP hR (by rw [erm]; omega) (by rw [ehalf]; omega)
      (by rw [erd]; omega) hj (hall k hk) ?_
    have hjr : ((k * d + d / 2 : ℕ) : ℝ) = k * d + d / 2 := by
      obtain ⟨d2, rfl⟩ := hdev
      push_cast
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast; ring
    have hα' : |α - π * ((k * d + d / 2 : ℕ) : ℝ) / 2949120| ≤ π * ((d : ℝ) / 2) / 2949120 := by
      rw [hjr, abs_le]
      obtain ⟨h1, h2⟩ := hα
      constructor
      · have : π * (k * d) / 2949120 = π * (k * d + d / 2) / 2949120 - π * (d / 2) / 2949120 := by ring
        linarith
      · have : π * ((k + 1) * d) / 2949120 = π * (k * d + d / 2) / 2949120 + π * (d / 2) / 2949120 := by ring
        linarith
    have hrm0 : (0 : ℝ) ≤ ((toI rm).toInt : ℝ) := by
      rw [erm]; exact_mod_cast (show (0 : ℤ) ≤ rm by omega)
    have hpt := piece_point (r := r) (R := ((toI rm).toInt : ℝ)) hrm0 hα'
    refine hpt.trans ?_
    rw [erm, ehalf, erd]
    have i1 : r2 - rm ≤ half := by rw [hhalf]; exact le_max_left _ _
    have i2 : rm - r1 ≤ half := by rw [hhalf]; exact le_max_right _ _
    have i1' : (r2 : ℝ) - (rm : ℝ) ≤ (half : ℝ) := by exact_mod_cast i1
    have i2' : (rm : ℝ) - (r1 : ℝ) ≤ (half : ℝ) := by exact_mod_cast i2
    have h1 : |2 ^ 27 * r - (rm : ℝ)| ≤ (half : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have h2 := rmdphi_ok (rm := rm) (r2 := r2) (d := d) (by omega) hrm2 hX
    rw [← hrmd] at h2
    have h3 := add_le_add h1 h2
    refine le_trans h3 (le_of_eq ?_)
    ring
  -- the integral
  have hI := pieces_integral_le (f := fun α => Kfun (rot α (r : ℂ))) (fun a b => intervalIntegrable_Kfun_circle r a b)
    hPd _ hb
  have hsum' : ∑ k ∈ Finset.range P, π * d / 2949120 * (π * ((pieceMax g DT PT RM (Int64.ofNat W)
      (toI rm) (toI half) (toI rmdphi) (k * d + d / 2)).toInt : ℝ) / 6039797760) =
      (π * d / 2949120) * (π / 6039797760) * ∑ k ∈ Finset.range P,
        ((pieceMax g DT PT RM (Int64.ofNat W) (toI rm) (toI half) (toI rmdphi) (k * d + d / 2)).toInt : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  simp only at hI
  rw [hsum'] at hI
  rw [avgRot_Kfun_reduce, hsum]
  push_cast
  generalize ∑ k ∈ Finset.range P,
    ((pieceMax g DT PT RM (Int64.ofNat W) (toI rm) (toI half) (toI rmdphi) (k * d + d / 2)).toInt : ℝ) = S at hI ⊢
  generalize ∫ α in (0 : ℝ)..(π / 6), Kfun (rot α (r : ℂ)) = I at hI ⊢
  have hd0 : (0 : ℝ) ≤ d := by positivity
  calc (2 * π)⁻¹ * (12 * I) ≤ (2 * π)⁻¹ * (12 * ((π * d / 2949120) * (π / 6039797760) * S)) := by
        gcongr
    _ = 3 * π * (256 * d * S) / 1509949440 ^ 2 := by field_simp; ring

end FourteenCover
