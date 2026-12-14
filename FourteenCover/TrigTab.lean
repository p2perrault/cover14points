/-
# The cosine table (proofs about `FCComp.Trig`)

`cosTab_has`: for `k ≤ 1474560`, `cosTab[k]!` encloses `2³⁰ cos(π k / 2949120)`.
-/
import FourteenCover.Taylor
import FCComp.Trig

noncomputable section

open scoped Real

namespace FourteenCover.TT

open FourteenCover.C

/-- `v` encloses `σ x`. -/
def Has (v : Iv) (σ x : ℝ) : Prop := (v.lo : ℝ) ≤ σ * x ∧ σ * x ≤ (v.hi : ℝ)

lemma ediv_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma le_cdiv (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cdiv a b : ℤ) : ℝ) := by
  unfold cdiv
  have h := ediv_le (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma lin_between (c t p q : ℝ) (h1 : p ≤ t) (h2 : t ≤ q) :
    min (c * p) (c * q) ≤ c * t ∧ c * t ≤ max (c * p) (c * q) := by
  rcases le_total 0 c with hc | hc
  · constructor
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h1 hc)
    · exact le_trans (mul_le_mul_of_nonneg_left h2 hc) (le_max_right _ _)
  · constructor
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h2 hc)
    · exact le_trans (mul_le_mul_of_nonpos_left h1 hc) (le_max_left _ _)

lemma mul_between {u v a1 a2 b1 b2 : ℝ} (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
    u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  obtain ⟨h1, h2⟩ := lin_between v u a1 a2 hu1 hu2
  obtain ⟨h3, h4⟩ := lin_between a1 v b1 b2 hv1 hv2
  obtain ⟨h5, h6⟩ := lin_between a2 v b1 b2 hv1 hv2
  rw [mul_comm v a1, mul_comm v a2] at h1 h2
  rw [mul_comm u v]
  constructor
  · refine le_trans ?_ h1
    rcases min_choice (a1 * v) (a2 * v) with h | h <;> rw [h]
    · exact le_trans (min_le_left _ _) h3
    · exact le_trans (min_le_right _ _) h5
  · refine le_trans h2 ?_
    rcases max_choice (a1 * v) (a2 * v) with h | h <;> rw [h]
    · exact le_trans h4 (le_max_left _ _)
    · exact le_trans h6 (le_max_right _ _)

lemma ivMul_has {sc : ℤ} (hsc : 0 < sc) {a b : Iv} {σ τ x y : ℝ} (ha : Has a σ x) (hb : Has b τ y) :
    Has (ivMul sc a b) (σ * τ / sc) (x * y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hm1, hm2⟩ := mul_between ha1 ha2 hb1 hb2
  have hs : (0 : ℝ) < sc := by exact_mod_cast hsc
  have e : σ * τ / sc * (x * y) = (σ * x) * (τ * y) / sc := by ring
  unfold ivMul min4 max4
  constructor
  · refine le_trans (ediv_le _ _ hsc) ?_
    rw [e]
    apply div_le_div_of_nonneg_right _ hs.le
    push_cast
    exact hm1
  · refine le_trans ?_ (le_cdiv _ _ hsc)
    rw [e]
    apply div_le_div_of_nonneg_right _ hs.le
    push_cast
    exact hm2

lemma ivAdd_has {a b : Iv} {σ x y : ℝ} (ha : Has a σ x) (hb : Has b σ y) :
    Has (ivAdd a b) σ (x + y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold ivAdd
  constructor <;> push_cast <;> linarith

lemma ivSub_has {a b : Iv} {σ x y : ℝ} (ha : Has a σ x) (hb : Has b σ y) :
    Has (ivSub a b) σ (x - y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  unfold ivSub
  constructor <;> push_cast <;> linarith

lemma HP_pos : (0 : ℤ) < HP := by unfold HP; norm_num

lemma HP_real : ((HP : ℤ) : ℝ) = 2 ^ 90 := by unfold HP; norm_num

/-- `cs` encloses `(cos θ, sin θ)` at scale `2⁹⁰`. -/
def CS (cs : Iv × Iv) (θ : ℝ) : Prop := Has cs.1 (2 ^ 90) (Real.cos θ) ∧ Has cs.2 (2 ^ 90) (Real.sin θ)

lemma rotStep_cs {b cs : Iv × Iv} {α θ : ℝ} (hb : CS b α) (hcs : CS cs θ) :
    CS (rotStep b cs) (θ + α) := by
  have hs : (2 : ℝ) ^ 90 * 2 ^ 90 / ((HP : ℤ) : ℝ) = 2 ^ 90 := by rw [HP_real]; ring
  have m11 := ivMul_has HP_pos hcs.1 hb.1
  have m22 := ivMul_has HP_pos hcs.2 hb.2
  have m21 := ivMul_has HP_pos hcs.2 hb.1
  have m12 := ivMul_has HP_pos hcs.1 hb.2
  rw [hs] at m11 m22 m21 m12
  constructor
  · rw [Real.cos_add]; exact ivSub_has m11 m22
  · rw [Real.sin_add]; exact ivAdd_has m21 m12

lemma rotIter_cs {b : Iv × Iv} {α : ℝ} (hb : CS b α) (n : ℕ) : CS (rotIter b n) (n * α) := by
  induction n with
  | zero =>
    simp only [rotIter, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, CS, Has, HP_real]
    norm_num
  | succ n ih =>
    have h := rotStep_cs hb ih
    have e : (n : ℝ) * α + α = ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [e] at h
    exact h

/-! ### The base angles -/

lemma cosLoP_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 100) :
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have key : (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      = (y ^ 2 - x ^ 2) * (1 / 2 - (y ^ 2 + x ^ 2) / 24 + (y ^ 4 + x ^ 2 * y ^ 2 + x ^ 4) / 720) := by
    ring
  have h1 : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 / 2 - (y ^ 2 + x ^ 2) / 24 + (y ^ 4 + x ^ 2 * y ^ 2 + x ^ 4) / 720 := by
    have : y ^ 2 ≤ 1 / 10000 := by nlinarith
    have : x ^ 2 ≤ 1 / 10000 := by nlinarith
    have : 0 ≤ y ^ 4 + x ^ 2 * y ^ 2 + x ^ 4 := by positivity
    linarith
  nlinarith

lemma cosHiP_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 100) :
    1 - y ^ 2 / 2 + y ^ 4 / 24 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have key : (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2 + y ^ 4 / 24)
      = (y ^ 2 - x ^ 2) * (1 / 2 - (y ^ 2 + x ^ 2) / 24) := by ring
  have h1 : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 / 2 - (y ^ 2 + x ^ 2) / 24 := by nlinarith
  nlinarith

lemma sinLoP_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 100) :
    x - x ^ 3 / 6 ≤ y - y ^ 3 / 6 := by
  have key : (y - y ^ 3 / 6) - (x - x ^ 3 / 6) = (y - x) * (1 - (y ^ 2 + x * y + x ^ 2) / 6) := by ring
  have hy0 : 0 ≤ y := le_trans hx hxy
  have h2 : 0 ≤ 1 - (y ^ 2 + x * y + x ^ 2) / 6 := by nlinarith
  nlinarith

lemma sinHiP_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 100) :
    x - x ^ 3 / 6 + x ^ 5 / 120 ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have key : (y - y ^ 3 / 6 + y ^ 5 / 120) - (x - x ^ 3 / 6 + x ^ 5 / 120)
      = (y - x) * (1 - (y ^ 2 + x * y + x ^ 2) / 6
          + (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) / 120) := by ring
  have hy0 : 0 ≤ y := le_trans hx hxy
  have h2 : 0 ≤ 1 - (y ^ 2 + x * y + x ^ 2) / 6
      + (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) / 120 := by
    have : y ^ 2 + x * y + x ^ 2 ≤ 3 / 10000 := by nlinarith
    have : 0 ≤ y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4 := by positivity
    linarith
  nlinarith

/-- Enclosures of `cos(π/d)` and `sin(π/d)` from the Taylor bounds at the rational bounds of `π`. -/
lemma base_cs {d : ℝ} (hd : 1000 ≤ d) (b : Iv × Iv)
    (h1 : (b.1.lo : ℝ) ≤ 2 ^ 90 * (1 - (3.14159265358979323847 / d) ^ 2 / 2
      + (3.14159265358979323847 / d) ^ 4 / 24 - (3.14159265358979323847 / d) ^ 6 / 720))
    (h2 : 2 ^ 90 * (1 - (3.14159265358979323846 / d) ^ 2 / 2 + (3.14159265358979323846 / d) ^ 4 / 24)
      ≤ (b.1.hi : ℝ))
    (h3 : (b.2.lo : ℝ) ≤ 2 ^ 90 * (3.14159265358979323846 / d - (3.14159265358979323846 / d) ^ 3 / 6))
    (h4 : 2 ^ 90 * (3.14159265358979323847 / d - (3.14159265358979323847 / d) ^ 3 / 6
      + (3.14159265358979323847 / d) ^ 5 / 120) ≤ (b.2.hi : ℝ)) :
    CS b (π / d) := by
  have hd0 : 0 < d := by linarith
  have hpl := Real.pi_gt_d20
  have hph := Real.pi_lt_d20
  set x := π / d with hx
  set xl : ℝ := 3.14159265358979323846 / d
  set xh : ℝ := 3.14159265358979323847 / d
  have hxl : xl ≤ x := div_le_div_of_nonneg_right hpl.le hd0.le
  have hxh : x ≤ xh := div_le_div_of_nonneg_right hph.le hd0.le
  have hxl0 : 0 ≤ xl := by positivity
  have hxh1 : xh ≤ 1 / 100 := by
    rw [div_le_iff₀ hd0]; linarith
  have hx0 : 0 ≤ x := le_trans hxl0 hxl
  have hx1 : x ≤ 1 / 100 := le_trans hxh hxh1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := cos_ge_sextic x
    have := cosLoP_anti hx0 hxh hxh1
    nlinarith
  · have := cos_le_quartic x
    have := cosHiP_anti hxl0 hxl hx1
    nlinarith
  · have := sin_ge_cubic hx0
    have := sinLoP_mono hxl0 hxl hx1
    nlinarith
  · have := sin_le_quintic hx0
    have := sinHiP_mono hx0 hxh hxh1
    nlinarith

lemma baseA_cs : CS baseA (π / 2880) := by
  apply base_cs (by norm_num) baseA <;> simp only [baseA] <;> norm_num

lemma baseB_cs : CS baseB (π / 2949120) := by
  apply base_cs (by norm_num) baseB <;> simp only [baseB] <;> norm_num

/-! ### The table -/

lemma tabA_eq : tabA = Array.ofFn (n := 1441) fun j => rotIter baseA j.1 := by
  unfold tabA; rfl

lemma tabB_eq : tabB = Array.ofFn (n := 1024) fun j => rotIter baseB j.1 := by
  unfold tabB; rfl

lemma cosTab_eq : cosTab = Array.ofFn (n := 1474561) fun k => cosEnt k.1 := by
  unfold cosTab; rfl

lemma tabA_get (i : ℕ) (hi : i ≤ 1440) : tabA[i]! = rotIter baseA i := by
  rw [tabA_eq, getElem!_def, Array.getElem?_ofFn]
  simp only [show i < 1441 by omega, dite_true]

lemma tabB_get (j : ℕ) (hj : j < 1024) : tabB[j]! = rotIter baseB j := by
  rw [tabB_eq, getElem!_def, Array.getElem?_ofFn]
  simp only [hj, dite_true]

lemma cosEnt_has (k : ℕ) (hk : k ≤ 1474560) : Has (cosEnt k) (2 ^ 30) (Real.cos (π * k / 2949120)) := by
  have ha := rotIter_cs baseA_cs (k / 1024)
  have hb := rotIter_cs baseB_cs (k % 1024)
  rw [← tabA_get _ (by omega)] at ha
  rw [← tabB_get _ (Nat.mod_lt _ (by norm_num))] at hb
  have h1 := ivMul_has (by norm_num : (0 : ℤ) < 1) ha.1 hb.1
  have h2 := ivMul_has (by norm_num : (0 : ℤ) < 1) ha.2 hb.2
  have hv := ivSub_has h1 h2
  rw [← Real.cos_add] at hv
  have hang : ((k / 1024 : ℕ) : ℝ) * (π / 2880) + ((k % 1024 : ℕ) : ℝ) * (π / 2949120)
      = π * k / 2949120 := by
    have e : (k : ℝ) = 1024 * ((k / 1024 : ℕ) : ℝ) + ((k % 1024 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 1024).symm
    rw [e]; ring
  rw [hang] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hsc : (2 : ℝ) ^ 90 * 2 ^ 90 / ((1 : ℤ) : ℝ) = 2 ^ 150 * 2 ^ 30 := by norm_num
  rw [hsc] at hv1 hv2
  unfold cosEnt
  simp only
  have hp : (0 : ℤ) < 2 ^ 150 := by norm_num
  have hp' : ((2 ^ 150 : ℤ) : ℝ) = 2 ^ 150 := by norm_num
  constructor
  · refine le_trans (ediv_le _ _ hp) ?_
    rw [hp', div_le_iff₀ (by norm_num)]
    linarith
  · refine le_trans ?_ (le_cdiv _ _ hp)
    rw [hp', le_div_iff₀ (by norm_num)]
    linarith

lemma cosTab_has (k : ℕ) (hk : k ≤ 1474560) :
    Has cosTab[k]! (2 ^ 30) (Real.cos (π * k / 2949120)) := by
  have e : cosTab[k]! = cosEnt k := by
    rw [cosTab_eq, getElem!_def, Array.getElem?_ofFn]
    simp only [show k < 1474561 by omega, dite_true]
  rw [e]
  exact cosEnt_has k hk

end FourteenCover.TT
