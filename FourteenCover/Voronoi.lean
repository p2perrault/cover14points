/-
# The lattice as a group, Voronoi cells as fundamental domains, the hexagon

* `Lam`: the lattice `Λ` as an additive subgroup of `ℂ` (countable);
* `vor q`: the Voronoi cell of `q` (points at least as close to `q` as to the other points of
  `q + Λ`); `isAddFundamentalDomain_vor`: it is a fundamental domain of `Λ` (Lemma 2.4(a));
* `volume_bisector`: perpendicular bisectors are null sets;
* `mem_vor_zero_polar`: `r u_θ ∈ V ⟺ r ≤ h(θ)` (Lemma 2.4(c)); the closed unit disk lies in `V`;
  `d(ȳ, 0̄) = ‖y‖` on `V` (Lemma 2.4(b)).

Everything in this file is proved (no `sorry`).
-/
import FourteenCover.Fold
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open Set MeasureTheory
open scoped Real Pointwise

namespace FourteenCover

/-! ### The lattice as an additive subgroup -/

/-- `(m, n) ↦ m(2,0) + n(1,√3)` as an additive homomorphism. -/
def latHom : ℤ × ℤ →+ ℂ where
  toFun p := latticePt p.1 p.2
  map_zero' := latticePt_zero
  map_add' p q := (latticePt_add p.1 p.2 q.1 q.2).symm

/-- The lattice `Λ` as an additive subgroup of `ℂ`. -/
def Lam : AddSubgroup ℂ := latHom.range

lemma mem_Lam {z : ℂ} : z ∈ Lam ↔ ∃ m n : ℤ, latticePt m n = z := by
  simp only [Lam, AddMonoidHom.mem_range, latHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.exists]

lemma latticePt_mem_Lam (m n : ℤ) : latticePt m n ∈ Lam := mem_Lam.mpr ⟨m, n, rfl⟩

instance : Countable Lam := by
  have h : (Lam : Set ℂ) = Set.range latHom := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_range, Lam, AddMonoidHom.mem_range]
  have hc : (Lam : Set ℂ).Countable := h ▸ Set.countable_range latHom
  exact hc.to_subtype

lemma Lam_vadd (g : Lam) (x : ℂ) : g +ᵥ x = (g : ℂ) + x := rfl

/-! ### Squared norms -/

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring

lemma norm_le_norm_iff_sq {a b : ℂ} : ‖a‖ ≤ ‖b‖ ↔ ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg a) (norm_nonneg b)).symm

/-! ### Perpendicular bisectors are null -/

/-- The perpendicular bisector of two distinct points is a null set. -/
lemma volume_bisector (a b : ℂ) (hab : a ≠ b) : volume {y : ℂ | ‖y - a‖ = ‖y - b‖} = 0 := by
  let f : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun y => (b - a).re * y.re + (b - a).im * y.im
      map_add' := fun x y => by simp only [Complex.add_re, Complex.add_im]; ring
      map_smul' := fun c y => by
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]; ring }
  let s : AffineSubspace ℝ ℂ := AffineSubspace.mk' ((a + b) / 2) (LinearMap.ker f)
  have hsub : {y : ℂ | ‖y - a‖ = ‖y - b‖} ⊆ s := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    have h2 : ‖y - a‖ ^ 2 = ‖y - b‖ ^ 2 := by rw [hy]
    rw [norm_sq_eq, norm_sq_eq] at h2
    simp only [Complex.sub_re, Complex.sub_im] at h2
    show y ∈ AffineSubspace.mk' ((a + b) / 2) (LinearMap.ker f)
    rw [AffineSubspace.mem_mk'_iff_vsub_mem, vsub_eq_sub, LinearMap.mem_ker]
    show (b - a).re * (y - (a + b) / 2).re + (b - a).im * (y - (a + b) / 2).im = 0
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    nlinarith [h2]
  have hs : s ≠ ⊤ := by
    intro htop
    have hmem : (a + b) / 2 + (b - a) ∈ s := by rw [htop]; exact AffineSubspace.mem_top ℝ ℂ _
    have hk : f (b - a) = 0 := by
      have := (AffineSubspace.mem_mk'_iff_vsub_mem).mp hmem
      rw [vsub_eq_sub, add_sub_cancel_left] at this
      exact LinearMap.mem_ker.mp this
    have hk' : (b - a).re ^ 2 + (b - a).im ^ 2 = 0 := by
      have : (b - a).re * (b - a).re + (b - a).im * (b - a).im = 0 := hk
      nlinarith
    have hz : ‖b - a‖ = 0 := by
      have := norm_sq_eq (b - a)
      rw [hk'] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact hab (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume s hs)

/-! ### Voronoi cells -/

/-- The Voronoi cell of `q`: the points at least as close to `q` as to any point of `q + Λ`. -/
def vor (q : ℂ) : Set ℂ := {y | ∀ m n : ℤ, ‖y - q‖ ≤ ‖y - q - latticePt m n‖}

lemma isClosed_vor (q : ℂ) : IsClosed (vor q) := by
  have h : vor q = ⋂ (m : ℤ) (n : ℤ), {y : ℂ | ‖y - q‖ ≤ ‖y - q - latticePt m n‖} := by
    ext y; simp [vor]
  rw [h]
  exact isClosed_iInter fun m => isClosed_iInter fun n =>
    isClosed_le (by fun_prop) (by fun_prop)

lemma measurableSet_vor (q : ℂ) : MeasurableSet (vor q) := (isClosed_vor q).measurableSet

lemma mem_vor_sub {q y : ℂ} : y ∈ vor q ↔ y - q ∈ vor 0 := by
  simp only [vor, Set.mem_setOf_eq, sub_zero]

/-- **Lemma 2.4(a).** Every Voronoi cell `vor q` is a fundamental domain of `Λ`. -/
theorem isAddFundamentalDomain_vor (q : ℂ) : IsAddFundamentalDomain Lam (vor q) volume where
  nullMeasurableSet := (measurableSet_vor q).nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    obtain ⟨m, n, hmn⟩ := exists_nearest (x - q)
    refine ⟨⟨-latticePt m n, mem_Lam.mpr ⟨-m, -n, (latticePt_neg m n).symm⟩⟩, ?_⟩
    rw [Lam_vadd]
    intro m' n'
    have h := hmn (m + m') (n + n')
    rw [← latticePt_add] at h
    calc ‖(-latticePt m n + x) - q‖ = ‖x - q - latticePt m n‖ := by ring_nf
      _ ≤ ‖x - q - (latticePt m n + latticePt m' n')‖ := h
      _ = ‖(-latticePt m n + x) - q - latticePt m' n'‖ := by ring_nf
  aedisjoint := by
    intro g g' hgg'
    show volume ((g +ᵥ vor q) ∩ (g' +ᵥ vor q)) = 0
    have hne : q + (g : ℂ) ≠ q + (g' : ℂ) := fun h => hgg' (Subtype.ext (add_left_cancel h))
    refine measure_mono_null ?_ (volume_bisector (q + g) (q + g') hne)
    rintro y ⟨hy, hy'⟩
    obtain ⟨z, hz, rfl⟩ := Set.mem_vadd_set.mp hy
    obtain ⟨z', hz', hzz'⟩ := Set.mem_vadd_set.mp hy'
    rw [Lam_vadd] at hzz' ⊢
    rw [Lam_vadd] at hzz'
    obtain ⟨m, n, hmn⟩ := mem_Lam.mp (Lam.sub_mem g'.2 g.2)
    obtain ⟨m', n', hmn'⟩ := mem_Lam.mp (Lam.sub_mem g.2 g'.2)
    have h1 : ‖z - q‖ ≤ ‖z' - q‖ := by
      have := hz m n
      rw [hmn] at this
      calc ‖z - q‖ ≤ ‖z - q - ((g' : ℂ) - g)‖ := this
        _ = ‖z' - q‖ := by congr 1; rw [← sub_eq_zero]; linear_combination -hzz'
    have h2 : ‖z' - q‖ ≤ ‖z - q‖ := by
      have := hz' m' n'
      rw [hmn'] at this
      calc ‖z' - q‖ ≤ ‖z' - q - ((g : ℂ) - g')‖ := this
        _ = ‖z - q‖ := by congr 1; rw [← sub_eq_zero]; linear_combination hzz'
    simp only [Set.mem_setOf_eq]
    calc ‖(g : ℂ) + z - (q + g)‖ = ‖z - q‖ := by congr 1; ring
      _ = ‖z' - q‖ := le_antisymm h1 h2
      _ = ‖(g : ℂ) + z - (q + g')‖ := by congr 1; rw [← sub_eq_zero]; linear_combination hzz'

/-! ### The hexagon `V = vor 0` in polar coordinates -/

lemma dir_re (θ : ℝ) : (dir θ).re = Real.cos θ := rfl
lemma dir_im (θ : ℝ) : (dir θ).im = Real.sin θ := rfl

lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  have h := norm_sq_eq (dir θ)
  rw [dir_re, dir_im, Real.cos_sq_add_sin_sq] at h
  have h0 := norm_nonneg (dir θ)
  nlinarith

lemma norm_ofReal_mul_dir {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * dir θ‖ = r := by
  rw [norm_mul, norm_dir, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

lemma mem_vor_zero_iff (y : ℂ) :
    y ∈ vor 0 ↔ ∀ m n : ℤ, 2 * (y.re * (2 * m + n) + y.im * (Real.sqrt 3 * n)) ≤
      4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by
  simp only [vor, sub_zero, Set.mem_setOf_eq]
  refine forall_congr' fun m => forall_congr' fun n => ?_
  rw [norm_le_norm_iff_sq, norm_sq_eq, norm_sq_eq]
  simp only [Complex.sub_re, Complex.sub_im, latticePt_re, latticePt_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> intro h <;> nlinarith [h3]

/-- The inner products with the six shortest lattice vectors are `2 cos(θ − jπ/3)`. -/
lemma six_vectors (m n : ℤ) (hN : m ^ 2 + m * n + n ^ 2 = 1) :
    ∃ j : ℤ, ∀ θ : ℝ, (2 * m + n) * Real.cos θ + Real.sqrt 3 * n * Real.sin θ =
      2 * Real.cos (θ - j * (π / 3)) := by
  obtain ⟨c1, s1, c2, s2, c3, s3, c4, s4, c5, s5⟩ := trig_values
  have hn : n ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * m + n)]
  have hn1 : -2 ≤ n := by nlinarith [sq_nonneg n]
  have hn2 : n ≤ 2 := by nlinarith [sq_nonneg n]
  have hm1 : -2 ≤ m := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n, sq_nonneg m]
  have hm2 : m ≤ 2 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n, sq_nonneg m]
  interval_cases n <;> interval_cases m <;> norm_num at hN
  · -- (m, n) = (0, -1): j = 4
    refine ⟨4, fun θ => ?_⟩
    rw [Real.cos_sub]; push_cast; rw [c4, s4]; ring
  · -- (1, -1): j = 5
    refine ⟨5, fun θ => ?_⟩
    rw [Real.cos_sub]; push_cast; rw [c5, s5]; ring
  · -- (-1, 0): j = 3
    refine ⟨3, fun θ => ?_⟩
    rw [Real.cos_sub]; push_cast; rw [c3, s3]; ring
  · -- (1, 0): j = 0
    refine ⟨0, fun θ => ?_⟩
    simp
  · -- (-1, 1): j = 2
    refine ⟨2, fun θ => ?_⟩
    rw [Real.cos_sub]; push_cast; rw [c2, s2]; ring
  · -- (0, 1): j = 1
    refine ⟨1, fun θ => ?_⟩
    rw [Real.cos_sub]; push_cast; rw [one_mul, c1, s1]; ring

/-- Conversely, every direction `jπ/3` is that of one of the six shortest lattice vectors. -/
lemma six_vectors' (j : ℤ) :
    ∃ m n : ℤ, m ^ 2 + m * n + n ^ 2 = 1 ∧ ∀ θ : ℝ,
      (2 * m + n) * Real.cos θ + Real.sqrt 3 * n * Real.sin θ = 2 * Real.cos (θ - j * (π / 3)) := by
  obtain ⟨c1, s1, c2, s2, c3, s3, c4, s4, c5, s5⟩ := trig_values
  set r := j % 6 with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg j (by norm_num)
  have hr6 : r < 6 := Int.emod_lt_of_pos j (by norm_num)
  have hj : ∀ θ : ℝ, Real.cos (θ - j * (π / 3)) = Real.cos (θ - r * (π / 3)) := by
    intro θ
    have := Int.emod_add_ediv j 6
    have hR : (j : ℝ) = (r : ℝ) + 6 * ((j / 6 : ℤ) : ℝ) := by rw [hr]; exact_mod_cast this.symm
    rw [hR, show θ - ((r : ℝ) + 6 * ((j / 6 : ℤ) : ℝ)) * (π / 3)
        = θ - r * (π / 3) + ((-(j / 6) : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  simp_rw [hj]
  interval_cases r
  · exact ⟨1, 0, by norm_num, fun θ => by simp⟩
  · exact ⟨0, 1, by norm_num, fun θ => by rw [Real.cos_sub]; push_cast; rw [one_mul, c1, s1]; ring⟩
  · exact ⟨-1, 1, by norm_num, fun θ => by rw [Real.cos_sub]; push_cast; rw [c2, s2]; ring⟩
  · exact ⟨-1, 0, by norm_num, fun θ => by rw [Real.cos_sub]; push_cast; rw [c3, s3]; ring⟩
  · exact ⟨0, -1, by norm_num, fun θ => by rw [Real.cos_sub]; push_cast; rw [c4, s4]; ring⟩
  · exact ⟨1, -1, by norm_num, fun θ => by rw [Real.cos_sub]; push_cast; rw [c5, s5]; ring⟩

lemma normForm_cases (m n : ℤ) :
    m ^ 2 + m * n + n ^ 2 = 0 ∨ m ^ 2 + m * n + n ^ 2 = 1 ∨ 3 ≤ m ^ 2 + m * n + n ^ 2 := by
  have h2 := normForm_ne_two m n
  by_cases h0 : (m, n) = (0, 0)
  · left
    simp only [Prod.mk.injEq] at h0
    rw [h0.1, h0.2]; norm_num
  · have h1 := normForm_pos m n h0
    right
    omega

/-- **Lemma 2.4(c).** `r u_θ ∈ V` if and only if `r cos φ(θ) ≤ 1`. -/
lemma mem_vor_zero_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (r : ℂ) * dir θ ∈ vor 0 ↔ r * Real.cos (foldAngle θ) ≤ 1 := by
  rw [mem_vor_zero_iff]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, dir_re, dir_im]
  constructor
  · intro h
    set k : ℤ := round (θ / (π / 3))
    obtain ⟨m, n, hN, hmn⟩ := six_vectors' k
    have h1 := h m n
    have hN' : ((m : ℝ) ^ 2 + m * n + n ^ 2) = 1 := by exact_mod_cast hN
    rw [hN'] at h1
    have e : 2 * (r * Real.cos θ * (2 * m + n) + r * Real.sin θ * (Real.sqrt 3 * n))
        = 2 * r * ((2 * m + n) * Real.cos θ + Real.sqrt 3 * n * Real.sin θ) := by ring
    rw [e, hmn θ, cos_foldAngle_eq] at h1
    linarith
  · intro h m n
    have e : 2 * (r * Real.cos θ * (2 * m + n) + r * Real.sin θ * (Real.sqrt 3 * n))
        = 2 * r * ((2 * m + n) * Real.cos θ + Real.sqrt 3 * n * Real.sin θ) := by ring
    rw [e]
    rcases normForm_cases m n with hN | hN | hN
    · have hN' : ((m : ℝ) ^ 2 + m * n + n ^ 2) = 0 := by exact_mod_cast hN
      have hn2 : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
      have hn0 : n = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn2
      have hm2 : m ^ 2 = 0 := by rw [hn0] at hN; simpa using hN
      have hm : m = 0 ∧ n = 0 := ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hm2, hn0⟩
      rw [hm.1, hm.2]; simp
    · obtain ⟨j, hj⟩ := six_vectors m n hN
      have hN' : ((m : ℝ) ^ 2 + m * n + n ^ 2) = 1 := by exact_mod_cast hN
      rw [hj θ, hN']
      have hc := cos_sub_le_cos_foldAngle θ j
      nlinarith
    · have hN' : (3 : ℝ) ≤ ((m : ℝ) ^ 2 + m * n + n ^ 2) := by exact_mod_cast hN
      have hcos := cos_foldAngle_ge θ
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3pos : 0 < Real.sqrt 3 := by positivity
      have hr2 : r * Real.sqrt 3 ≤ 2 := by nlinarith
      set a : ℝ := 2 * m + n
      set b : ℝ := Real.sqrt 3 * n
      have hab : a ^ 2 + b ^ 2 = 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by
        simp only [a, b]; rw [mul_pow, h3]; ring
      have hcs : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
        nlinarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ), Real.cos_sq_add_sin_sq θ]
      have key : (2 * r * (a * Real.cos θ + b * Real.sin θ)) ^ 2 ≤
          (4 * ((m : ℝ) ^ 2 + m * n + n ^ 2)) ^ 2 := by
        have hr' : 3 * r ^ 2 ≤ 4 := by nlinarith
        calc (2 * r * (a * Real.cos θ + b * Real.sin θ)) ^ 2
            = 4 * r ^ 2 * (a * Real.cos θ + b * Real.sin θ) ^ 2 := by ring
          _ ≤ 4 * r ^ 2 * (a ^ 2 + b ^ 2) := by
            apply mul_le_mul_of_nonneg_left hcs; positivity
          _ ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith
          _ = (4 * ((m : ℝ) ^ 2 + m * n + n ^ 2)) ^ 2 := by rw [hab]
      have hpos : 0 ≤ 4 * ((m : ℝ) ^ 2 + m * n + n ^ 2) := by linarith
      exact abs_le_of_sq_le_sq' key hpos |>.2

/-- `r u_θ ∈ V` if and only if `r ≤ h(θ)`. -/
lemma mem_vor_zero_polar' {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (r : ℂ) * dir θ ∈ vor 0 ↔ r ≤ hexR θ := by
  rw [mem_vor_zero_polar hr, hexR, le_div_iff₀ (cos_foldAngle_pos θ)]

/-- The closed unit disk is contained in `V`. -/
lemma mem_vor_zero_of_norm_le_one {y : ℂ} (hy : ‖y‖ ≤ 1) : y ∈ vor 0 := by
  intro m n
  simp only [sub_zero]
  by_cases h0 : (m, n) = (0, 0)
  · simp only [Prod.mk.injEq] at h0
    rw [h0.1, h0.2, latticePt_zero, sub_zero]
  · have h2 := two_le_norm_latticePt m n h0
    have := norm_sub_norm_le (latticePt m n) y
    rw [norm_sub_rev] at this
    linarith

/-- **Lemma 2.4(b).** On `V`, the torus distance to `0̄` is the norm. -/
lemma torusDist_zero_of_mem_vor {y : ℂ} (hy : y ∈ vor 0) : torusDist y 0 = ‖y‖ := by
  apply le_antisymm
  · simpa using torusDist_le y 0 0 0
  · apply le_torusDist
    intro m n
    have := hy m n
    simpa using this

end FourteenCover
