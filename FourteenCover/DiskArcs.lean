import FourteenCover.DiskSem
import FourteenCover.Trig64P

/-!
# Semantics of `diskArcs` and `dirArcs`

Points of the circles are `ptR r g = r (cos θ, sin θ)` with `θ = gang g = 2πg/G` (`g` in grid units).
* inner arcs: every point of the arc lies in the closed disk;
* outer arcs: every point outside the arc lies strictly outside the disk.
-/

noncomputable section

open Set
open scoped Real

namespace FourteenCover.CA

open FourteenCover.T64 (ang)

/-- The angle (radians) of the grid value `g`. -/
def gang (g : ℝ) : ℝ := π * g / 754974720

lemma gang_int (K : ℤ) : gang K = ang K := rfl

lemma gang_add (g : ℝ) (k : ℤ) : gang (g + k * G) = gang g + 2 * π * k := by
  unfold gang; rw [G_eq]; push_cast; ring

lemma gang_sub (a b : ℝ) : gang a - gang b = gang (a - b) := by unfold gang; ring

lemma gang_mono {a b : ℝ} (h : a ≤ b) : gang a ≤ gang b := by
  unfold gang; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

lemma gang_lt {a b : ℝ} (h : a < b) : gang a < gang b := by
  unfold gang; apply div_lt_div_of_pos_right _ (by norm_num)
  exact mul_lt_mul_of_pos_left h Real.pi_pos

/-- The point of the circle of radius `r` at the grid angle `g`. -/
def ptR (r g : ℝ) : ℂ := ⟨r * Real.cos (gang g), r * Real.sin (gang g)⟩

lemma normSq_eq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring

lemma ptR_add (r g : ℝ) (k : ℤ) : ptR r (g + k * G) = ptR r g := by
  unfold ptR; rw [gang_add]
  have h1 : Real.cos (gang g + 2 * π * k) = Real.cos (gang g) := by
    rw [show gang g + 2 * π * k = gang g + (k : ℤ) * (2 * π) by ring]; exact Real.cos_add_int_mul_two_pi _ _
  have h2 : Real.sin (gang g + 2 * π * k) = Real.sin (gang g) := by
    rw [show gang g + 2 * π * k = gang g + (k : ℤ) * (2 * π) by ring]; exact Real.sin_add_int_mul_two_pi _ _
  rw [h1, h2]

/-- Distance from a point of the circle to `d (cos ψ, sin ψ)`. -/
lemma dist_ptR_sq (r g d ψ : ℝ) :
    ‖ptR r g - ⟨d * Real.cos ψ, d * Real.sin ψ⟩‖ ^ 2 = r ^ 2 + d ^ 2 - 2 * r * d * Real.cos (gang g - ψ) := by
  rw [normSq_eq']
  simp only [ptR, Complex.sub_re, Complex.sub_im]
  rw [Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq (gang g)
  have h2 := Real.cos_sq_add_sin_sq ψ
  nlinarith [h1, h2]

lemma norm_ptR {r : ℝ} (hr : 0 ≤ r) (g : ℝ) : ‖ptR r g‖ = r := by
  have : ‖ptR r g‖ ^ 2 = r ^ 2 := by
    rw [normSq_eq']; simp only [ptR]; have := Real.cos_sq_add_sin_sq (gang g); nlinarith
  have h0 := norm_nonneg (ptR r g)
  nlinarith [sq_nonneg (‖ptR r g‖ - r), sq_nonneg (‖ptR r g‖ + r)]

/-! ### Specifications of the `acos` and `argBox` wrappers -/

lemma G2_eq : G2 = 754974720 := rfl

lemma ang_G2 : ang G2 = π := by rw [G2_eq]; unfold ang; norm_num

lemma acosLoZ_spec (c : ℤ) :
    0 ≤ acosLoZ c ∧ acosLoZ c ≤ G2 ∧ ang (acosLoZ c) ≤ Real.arccos ((c : ℝ) / SC) := by
  unfold acosLoZ
  have az : ang 0 = 0 := by unfold ang; simp
  by_cases h1 : SC ≤ c
  · rw [if_pos h1, az]; exact ⟨le_rfl, by rw [G2_eq]; norm_num, Real.arccos_nonneg _⟩
  rw [if_neg h1]
  by_cases h2 : c ≤ -SC
  · rw [if_pos h2, ang_G2]
    refine ⟨by rw [G2_eq]; norm_num, le_rfl, ?_⟩
    rw [Real.arccos_eq_pi.mpr]
    rw [div_le_iff₀ SC_pos]; push_cast; have : (c : ℝ) ≤ -SC := by exact_mod_cast h2
    linarith
  rw [if_neg h2]
  push_neg at h1 h2
  rw [SC_eq] at h1 h2
  have hc : (Int64.ofInt c).toInt = c := FourteenCover.I64.toInt_ofInt c (by norm_num; omega) (by norm_num; omega)
  obtain ⟨a1, a2, a3⟩ := FourteenCover.T64.acosLo_spec (Int64.ofInt c)
  rw [hc] at a3
  refine ⟨a1, by rw [G2_eq]; exact a2, ?_⟩
  rw [SC_eq]; push_cast; convert a3 using 2; norm_num

lemma acosHiZ_spec (c : ℤ) :
    0 ≤ acosHiZ c ∧ acosHiZ c ≤ G2 ∧ Real.arccos ((c : ℝ) / SC) ≤ ang (acosHiZ c) := by
  unfold acosHiZ
  have az : ang 0 = 0 := by unfold ang; simp
  by_cases h1 : SC ≤ c
  · rw [if_pos h1, az]
    refine ⟨le_rfl, by rw [G2_eq]; norm_num, ?_⟩
    rw [Real.arccos_eq_zero.mpr]
    rw [le_div_iff₀ SC_pos]; have : (SC : ℝ) ≤ c := by exact_mod_cast h1
    linarith
  rw [if_neg h1]
  by_cases h2 : c ≤ -SC
  · rw [if_pos h2, ang_G2]
    exact ⟨by rw [G2_eq]; norm_num, le_rfl, Real.arccos_le_pi _⟩
  rw [if_neg h2]
  push_neg at h1 h2
  rw [SC_eq] at h1 h2
  have hc : (Int64.ofInt c).toInt = c := FourteenCover.I64.toInt_ofInt c (by norm_num; omega) (by norm_num; omega)
  obtain ⟨a1, a2, a3⟩ := FourteenCover.T64.acosHi_spec (Int64.ofInt c)
  rw [hc] at a3
  refine ⟨a1, by rw [G2_eq]; exact a2, ?_⟩
  rw [SC_eq]; push_cast; convert a3 using 2; norm_num

lemma shiftFor_spec : ∀ (fuel : ℕ) (m : ℤ) (k : ℕ), 0 ≤ m → m < 2 ^ (30 + fuel) →
    ∃ j : ℕ, shiftFor m k fuel = k + j ∧ m / 2 ^ j < 1073741824
  | 0, m, k, _, h2 => ⟨0, rfl, by simpa using h2⟩
  | fuel + 1, m, k, h1, h2 => by
    unfold shiftFor
    by_cases hm : m < 1073741824
    · rw [if_pos hm]; exact ⟨0, by simp, by simpa using hm⟩
    · rw [if_neg hm]
      have h3 : m / 2 < 2 ^ (30 + fuel) := by
        rw [Int.ediv_lt_iff_lt_mul (by norm_num)]
        rw [show 30 + (fuel + 1) = (30 + fuel) + 1 by ring, pow_succ] at h2; exact h2
      obtain ⟨j, hj1, hj2⟩ := shiftFor_spec fuel (m / 2) (k + 1) (Int.ediv_nonneg h1 (by norm_num)) h3
      refine ⟨j + 1, by rw [hj1]; ring, ?_⟩
      have hj0 : (0 : ℤ) < 2 ^ j := by positivity
      rw [Int.ediv_lt_iff_lt_mul hj0, Int.ediv_lt_iff_lt_mul (by norm_num)] at hj2
      rw [Int.ediv_lt_iff_lt_mul (by positivity), pow_succ]
      linarith

lemma floor_div_le (x p : ℤ) (hp : 0 < p) (px : ℝ) (h : (x : ℝ) ≤ px) : ((x / p : ℤ) : ℝ) ≤ px / p :=
  (ediv_le x p hp).trans (div_le_div_of_nonneg_right h (by exact_mod_cast hp.le))

lemma le_cdiv_div (x p : ℤ) (hp : 0 < p) (px : ℝ) (h : px ≤ (x : ℝ)) : px / p ≤ ((cdivZ x p : ℤ) : ℝ) :=
  (div_le_div_of_nonneg_right h (by exact_mod_cast hp.le)).trans (cdivZ_ge x p hp)

set_option maxRecDepth 4000 in
lemma argBoxZ_unfold (x0 x1 y0 y1 : ℤ)
    (hb : ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) < 2 ^ 94) :
    ∃ j : ℕ, ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) / 2 ^ j < 1073741824 ∧
    argBoxZ x0 x1 y0 y1 = (C64.argBox (Int64.ofInt (x0 / 2 ^ j)) (Int64.ofInt (cdivZ x1 (2 ^ j)))
      (Int64.ofInt (y0 / 2 ^ j)) (Int64.ofInt (cdivZ y1 (2 ^ j)))).map (fun ab => (ab.1.toInt, ab.2.toInt)) := by
  have hb' : ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) < 2 ^ (30 + 64) := by
    norm_num at hb ⊢; exact hb
  have h0 : (0 : ℤ) ≤ ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) := by positivity
  obtain ⟨j, hj1, hj2⟩ := shiftFor_spec 64 _ 0 h0 hb'
  refine ⟨j, hj2, ?_⟩
  unfold argBoxZ
  simp only
  rw [hj1, zero_add]
  split <;> simp_all

lemma scaled_abs {z m p : ℤ} (hp0 : 0 < p) (hz : |z| ≤ m) (hq : m / p < 1073741824) :
    |z / p| ≤ 1073741824 ∧ |cdivZ z p| ≤ 1073741824 := by
  have k1 : z / p ≤ m / p := Int.ediv_le_ediv hp0 (le_of_abs_le hz)
  have k2 : -m / p ≤ z / p := Int.ediv_le_ediv hp0 (neg_le_of_abs_le hz)
  have k3 : -(m / p) - 1 ≤ -m / p := by
    have := Int.ediv_add_emod (-m) p
    have := Int.emod_nonneg (-m) hp0.ne'
    have := Int.emod_lt_of_pos (-m) hp0
    have := Int.ediv_add_emod m p
    have := Int.emod_nonneg m hp0.ne'
    have := Int.emod_lt_of_pos m hp0
    nlinarith
  unfold cdivZ
  have k4 : (-z) / p ≤ m / p := Int.ediv_le_ediv hp0 (by have := neg_le_of_abs_le hz; linarith)
  have k5 : -m / p ≤ (-z) / p := Int.ediv_le_ediv hp0 (by have := le_of_abs_le hz; linarith)
  constructor <;> rw [abs_le] <;> constructor <;> omega

lemma cv64 (z : ℤ) (hz : |z| ≤ 1073741824) : (Int64.ofInt z).toInt = z := by
  rw [abs_le] at hz
  exact FourteenCover.I64.toInt_ofInt z (by norm_num; omega) (by norm_num; omega)

lemma abs_le_natAbs_max_left (a b : ℤ) : |a| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left _ _

lemma abs_le_natAbs_max_right (a b : ℤ) : |b| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right _ _

set_option maxRecDepth 4000 in
/-- **The argument range of a box.** -/
theorem argBoxZ_spec {x0 x1 y0 y1 plo phi : ℤ} (h : argBoxZ x0 x1 y0 y1 = some (plo, phi))
    (hb0 : |x0| < 2 ^ 90) (hb1 : |x1| < 2 ^ 90) (hb2 : |y0| < 2 ^ 90) (hb3 : |y1| < 2 ^ 90)
    {px py : ℝ} (hx0 : (x0 : ℝ) ≤ px) (hx1 : px ≤ x1) (hy0 : (y0 : ℝ) ≤ py) (hy1 : py ≤ y1) :
    plo ≤ phi ∧ phi - plo < 377487360 ∧
    ∃ R > 0, ∃ ψ, ang plo ≤ ψ ∧ ψ ≤ ang phi ∧ px = R * Real.cos ψ ∧ py = R * Real.sin ψ := by
  have e : ∀ z : ℤ, |z| < 2 ^ 90 → |z| < 2 ^ 94 := fun z hz => hz.trans (by norm_num)
  have hmb : ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) < 2 ^ 94 := by
    push_cast
    exact max_lt (max_lt (e x0 hb0) (e x1 hb1)) (max_lt (e y0 hb2) (e y1 hb3))
  obtain ⟨j, hj, hu⟩ := argBoxZ_unfold x0 x1 y0 y1 hmb
  rw [hu] at h
  have hp0 : (0 : ℤ) < 2 ^ j := by positivity
  rw [Option.map_eq_some'] at h
  obtain ⟨⟨a, b⟩, hab, hab'⟩ := h
  simp only [Prod.mk.injEq] at hab'
  obtain ⟨rfl, rfl⟩ := hab'
  have mle : ∀ z : ℤ, (|z| ≤ ((max x0.natAbs x1.natAbs : ℕ) : ℤ) ∨ |z| ≤ ((max y0.natAbs y1.natAbs : ℕ) : ℤ)) →
      |z| ≤ ((max (max x0.natAbs x1.natAbs) (max y0.natAbs y1.natAbs) : ℕ) : ℤ) := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.trans (by exact_mod_cast le_max_left _ _)
    · exact hz.trans (by exact_mod_cast le_max_right _ _)
  have e0 := scaled_abs hp0 (mle x0 (Or.inl (abs_le_natAbs_max_left _ _))) hj
  have e1 := scaled_abs hp0 (mle x1 (Or.inl (abs_le_natAbs_max_right _ _))) hj
  have e2 := scaled_abs hp0 (mle y0 (Or.inr (abs_le_natAbs_max_left _ _))) hj
  have e3 := scaled_abs hp0 (mle y1 (Or.inr (abs_le_natAbs_max_right _ _))) hj
  · have hpR : (0 : ℝ) < ((2 ^ j : ℤ) : ℝ) := by exact_mod_cast hp0
    have spec := FourteenCover.T64.argBox_spec hab (px / ((2 ^ j : ℤ) : ℝ)) (py / ((2 ^ j : ℤ) : ℝ))
      (by rw [cv64 _ e0.1]; exact floor_div_le x0 _ hp0 px hx0)
      (by rw [cv64 _ e1.2]; exact le_cdiv_div x1 _ hp0 px hx1)
      (by rw [cv64 _ e2.1]; exact floor_div_le y0 _ hp0 py hy0)
      (by rw [cv64 _ e3.2]; exact le_cdiv_div y1 _ hp0 py hy1)
    obtain ⟨s1, s2, _, _, R, hR, ψ, hψ1, hψ2, hpx, hpy⟩ := spec
    refine ⟨s1, s2, R * ((2 ^ j : ℤ) : ℝ), by positivity, ψ, hψ1, hψ2, ?_, ?_⟩
    · rw [div_eq_iff hpR.ne'] at hpx; rw [hpx]; ring
    · rw [div_eq_iff hpR.ne'] at hpy; rw [hpy]; ring

/-! ### Distances to the points of a box -/

/-- Lower bound of `|c|` on a box (the code of `diskArcs`). -/
lemma dlo_le_norm {x0 x1 y0 y1 : ℤ} {c : ℂ} (hx0 : sc x0 ≤ c.re) (hx1 : c.re ≤ sc x1)
    (hy0 : sc y0 ≤ c.im) (hy1 : c.im ≤ sc y1) :
    sc (isqrtLoZ ((if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) *
      (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) +
      (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0) *
      (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0))) ≤ ‖c‖ := by
  have hS := SC_pos
  have key : ∀ (a0 a1 : ℤ) (u : ℝ), sc a0 ≤ u → u ≤ sc a1 →
      0 ≤ ((if 0 < a0 then a0 else if a1 < 0 then -a1 else 0 : ℤ) : ℝ) ∧
      ((if 0 < a0 then a0 else if a1 < 0 then -a1 else 0 : ℤ) : ℝ) ≤ SC * |u| := by
    intro a0 a1 u h0 h1
    unfold sc at h0 h1
    rw [div_le_iff₀ hS] at h0
    rw [le_div_iff₀ hS] at h1
    split_ifs with c1 c2
    · have : (0 : ℝ) < a0 := by exact_mod_cast c1
      refine ⟨this.le, ?_⟩
      rw [abs_of_nonneg (by nlinarith)]; linarith
    · have : (a1 : ℝ) < 0 := by exact_mod_cast c2
      refine ⟨by push_cast; linarith, ?_⟩
      rw [abs_of_neg (by nlinarith)]; push_cast; linarith
    · simp only [Int.cast_zero, le_refl, true_and]; positivity
  obtain ⟨kx0, kx1⟩ := key x0 x1 c.re hx0 hx1
  obtain ⟨ky0, ky1⟩ := key y0 y1 c.im hy0 hy1
  set dx := (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0 : ℤ)
  set dy := (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0 : ℤ)
  have hn : (dx * dx + dy * dy : ℝ) ≤ SC ^ 2 * ‖c‖ ^ 2 := by
    rw [normSq_eq']
    have a := mul_le_mul kx1 kx1 kx0 (by positivity)
    have b := mul_le_mul ky1 ky1 ky0 (by positivity)
    have : |c.re| * |c.re| = c.re ^ 2 := by rw [← sq, sq_abs]
    have : |c.im| * |c.im| = c.im ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have hq := isqrtLoZ_le_sqrt (dx * dx + dy * dy)
  unfold sc
  rw [div_le_iff₀ hS]
  refine hq.trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  push_cast
  rw [max_le_iff]
  constructor
  · nlinarith
  · positivity

/-- Upper bound of `|c|` on a box. -/
lemma norm_le_dhi {x0 x1 y0 y1 : ℤ} {c : ℂ} (hx0 : sc x0 ≤ c.re) (hx1 : c.re ≤ sc x1)
    (hy0 : sc y0 ≤ c.im) (hy1 : c.im ≤ sc y1) :
    ‖c‖ ≤ sc (isqrtHiZ (((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
      (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ)) := by
  have hS := SC_pos
  have key : ∀ (a0 a1 : ℤ) (u : ℝ), sc a0 ≤ u → u ≤ sc a1 →
      SC * |u| ≤ ((max a0.natAbs a1.natAbs : ℕ) : ℝ) := by
    intro a0 a1 u h0 h1
    unfold sc at h0 h1
    rw [div_le_iff₀ hS] at h0
    rw [le_div_iff₀ hS] at h1
    have e0 : |(a0 : ℝ)| ≤ ((max a0.natAbs a1.natAbs : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (le_max_left a0.natAbs a1.natAbs)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    have e1 : |(a1 : ℝ)| ≤ ((max a0.natAbs a1.natAbs : ℕ) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr (le_max_right a0.natAbs a1.natAbs)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    rw [abs_le] at e0 e1
    have : |u * SC| ≤ ((max a0.natAbs a1.natAbs : ℕ) : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hS] at this
    linarith
  have kx := key x0 x1 c.re hx0 hx1
  have ky := key y0 y1 c.im hy0 hy1
  set mx := ((max x0.natAbs x1.natAbs : ℕ) : ℝ)
  set my := ((max y0.natAbs y1.natAbs : ℕ) : ℝ)
  have hq := sqrt_le_isqrtHiZ (((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
      (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ)
  unfold sc
  rw [le_div_iff₀ hS]
  refine le_trans ?_ hq
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have ecast : ((((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
      (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ) : ℝ) = mx * mx + my * my := by
    simp only [mx, my]; rw [Int.cast_natCast]; push_cast; ring
  rw [ecast, mul_pow, normSq_eq']
  have a : (SC * |c.re|) ^ 2 ≤ mx ^ 2 := by
    have := abs_nonneg c.re; exact pow_le_pow_left₀ (by positivity) kx 2
  have b : (SC * |c.im|) ^ 2 ≤ my ^ 2 := by
    have := abs_nonneg c.im; exact pow_le_pow_left₀ (by positivity) ky 2
  rw [mul_pow, sq_abs] at a b
  nlinarith

/-! ### The geometric cores -/

lemma cos_arccos_le {y : ℝ} (hy : -1 ≤ y) : Real.cos (Real.arccos y) ≤ y := by
  by_cases h1 : y ≤ 1
  · rw [Real.cos_arccos hy h1]
  · push_neg at h1
    rw [Real.arccos_eq_zero.mpr h1.le, Real.cos_zero]; exact h1.le

lemma le_cos_arccos {y : ℝ} (hy : y ≤ 1) : y ≤ Real.cos (Real.arccos y) := by
  by_cases h1 : -1 ≤ y
  · rw [Real.cos_arccos h1 hy]
  · push_neg at h1
    rw [Real.arccos_eq_pi.mpr h1.le, Real.cos_pi]; exact h1.le

lemma ang_nonneg {b : ℤ} (h : 0 ≤ b) : 0 ≤ ang b := by
  unfold ang; have : (0 : ℝ) ≤ b := by exact_mod_cast h
  positivity

lemma ang_le_pi {b : ℤ} (h : b ≤ G2) : ang b ≤ π := by
  rw [← ang_G2]; unfold ang
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) Real.pi_pos.le

/-- Points within `be` of the argument are in the closed disk. -/
lemma inner_core {r d t ψ x : ℝ} {be cm : ℤ} (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t)
    (hbe0 : 0 ≤ be) (hbe1 : ang be ≤ Real.arccos ((cm : ℝ) / SC)) (hcm : cm ≤ SC)
    (hc : cfun r d t ≤ (cm : ℝ) / SC) (hx : |x - ψ| ≤ ang be) :
    r ^ 2 + d ^ 2 - 2 * r * d * Real.cos (x - ψ) ≤ t ^ 2 := by
  have hpi : Real.arccos ((cm : ℝ) / SC) ≤ π := Real.arccos_le_pi _
  have c1 : Real.cos (ang be) ≤ Real.cos |x - ψ| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ((hbe1.trans hpi)) hx
  rw [Real.cos_abs] at c1
  have c2 : Real.cos (Real.arccos ((cm : ℝ) / SC)) ≤ Real.cos (ang be) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (ang_nonneg hbe0) hpi hbe1
  have c3 : (cm : ℝ) / SC ≤ Real.cos (Real.arccos ((cm : ℝ) / SC)) :=
    le_cos_arccos (by rw [div_le_one SC_pos]; exact_mod_cast hcm)
  have hcos : cfun r d t ≤ Real.cos (x - ψ) := by linarith
  unfold cfun at hcos
  rw [div_le_iff₀ (by positivity)] at hcos
  nlinarith

/-- Points farther than `be` from the argument are strictly outside the closed disk. -/
lemma outer_core {r d t ψ x : ℝ} {be cm : ℤ} (hr : 0 < r) (hd : 0 < d) (ht : 0 ≤ t)
    (hbe0 : 0 ≤ be) (hbe2 : be ≤ G2) (hbe1 : Real.arccos ((cm : ℝ) / SC) ≤ ang be) (hcm : -SC < cm)
    (hc : (cm : ℝ) / SC ≤ cfun r d t) (hx1 : ang be < |x - ψ|) (hx2 : |x - ψ| ≤ π) :
    t ^ 2 < r ^ 2 + d ^ 2 - 2 * r * d * Real.cos (x - ψ) := by
  have c1 : Real.cos |x - ψ| < Real.cos (ang be) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (ang_nonneg hbe0) hx2 hx1
  rw [Real.cos_abs] at c1
  have c2 : Real.cos (ang be) ≤ Real.cos (Real.arccos ((cm : ℝ) / SC)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (ang_le_pi hbe2) hbe1
  have c3 : Real.cos (Real.arccos ((cm : ℝ) / SC)) ≤ (cm : ℝ) / SC :=
    cos_arccos_le (by rw [le_div_iff₀ SC_pos]; have : (-SC : ℝ) < cm := by exact_mod_cast hcm
                      linarith)
  have hcos : Real.cos (x - ψ) < cfun r d t := by linarith
  unfold cfun at hcos
  rw [lt_div_iff₀ (by positivity)] at hcos
  nlinarith

lemma norm_of_sq_le {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ‖z‖ ^ 2 ≤ t ^ 2) : ‖z‖ ≤ t := by
  by_contra hc; push_neg at hc
  have := mul_self_lt_mul_self ht hc
  nlinarith

lemma lt_norm_of_sq_lt {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : t ^ 2 < ‖z‖ ^ 2) : t < ‖z‖ := by
  by_contra hc; push_neg at hc
  have := pow_le_pow_left₀ (norm_nonneg z) hc 2
  linarith

/-- The grid value of a real angle. -/
def gridOf (ψ : ℝ) : ℝ := ψ * 754974720 / π

lemma gang_gridOf (ψ : ℝ) : gang (gridOf ψ) = ψ := by
  unfold gang gridOf; field_simp

lemma gridOf_mono {a b : ℝ} (h : a ≤ b) : gridOf a ≤ gridOf b := by
  unfold gridOf; apply div_le_div_of_nonneg_right _ Real.pi_pos.le; linarith

lemma gridOf_ang (K : ℤ) : gridOf (ang K) = K := by
  unfold gridOf ang; field_simp

/-- Reduction of an angle difference to `(−π, π]`, or membership in an arc. -/
lemma outer_reduce {g ψ : ℝ} {plo phi be : ℤ} (hψ1 : ang plo ≤ ψ) (hψ2 : ψ ≤ ang phi)
    (hg : g ∉ arcC (plo - be, phi + be)) :
    ∃ k : ℤ, ang be < |gang (g + k * G) - ψ| ∧ |gang (g + k * G) - ψ| ≤ π := by
  set u := gridOf ψ with hu
  have hu1 : (plo : ℝ) ≤ u := by rw [← gridOf_ang plo]; exact gridOf_mono hψ1
  have hu2 : u ≤ (phi : ℝ) := by rw [← gridOf_ang phi]; exact gridOf_mono hψ2
  have hG : (0 : ℝ) < G := G_pos
  set k : ℤ := ⌊(u - g) / G + 1 / 2⌋ with hk
  have k1 := Int.floor_le ((u - g) / G + 1 / 2)
  have k2 := Int.lt_floor_add_one ((u - g) / G + 1 / 2)
  rw [← hk] at k1 k2
  have e1 : g + k * G - u ≤ G / 2 := by
    have : (k : ℝ) * G ≤ ((u - g) / G + 1 / 2) * G := mul_le_mul_of_nonneg_right k1 hG.le
    rw [add_mul, div_mul_cancel₀ _ hG.ne'] at this; linarith
  have e2 : -(G / 2) < g + k * G - u := by
    have : ((u - g) / G + 1 / 2) * G < ((k : ℝ) + 1) * G := mul_lt_mul_of_pos_right k2 hG
    rw [add_mul, div_mul_cancel₀ _ hG.ne'] at this; linarith
  have hdiff : gang (g + k * G) - ψ = gang (g + k * G - u) := by
    rw [← gang_sub, hu, gang_gridOf]
  refine ⟨k, ?_, ?_⟩
  · by_contra hc; push_neg at hc
    rw [hdiff] at hc
    apply hg
    refine ⟨k, ?_, ?_⟩
    · have : -(ang be) ≤ gang (g + k * G - u) := (neg_le_of_abs_le hc)
      have h2 : gang ((be : ℝ) * (-1)) ≤ gang (g + k * G - u) := by
        rw [show gang ((be : ℝ) * (-1)) = -(ang be) by unfold gang ang; ring]; exact this
      by_contra hc2; push_neg at hc2
      have := gang_lt (show g + k * G - u < (be : ℝ) * (-1) by push_cast at hc2; linarith)
      linarith
    · have : gang (g + k * G - u) ≤ ang be := le_of_abs_le hc
      by_contra hc2; push_neg at hc2
      have := gang_lt (show (be : ℝ) < g + k * G - u by push_cast at hc2; linarith)
      rw [gang_int] at this; linarith
  · rw [hdiff, abs_le]
    have hp : gang (G / 2) = π := by unfold gang; rw [G_eq]; push_cast; ring
    constructor
    · have := gang_lt e2
      rw [show gang (-(G / 2 : ℝ)) = -π by unfold gang; rw [G_eq]; push_cast; ring] at this; linarith
    · have := gang_mono e1; rw [hp] at this; exact this

lemma inner_reduce {g ψ : ℝ} {plo phi be : ℤ} (hψ1 : ang plo ≤ ψ) (hψ2 : ψ ≤ ang phi)
    (hg : g ∈ arcC (phi - be, plo + be)) : ∃ k : ℤ, |gang (g + k * G) - ψ| ≤ ang be := by
  obtain ⟨k, hk1, hk2⟩ := hg
  have hu1 : (plo : ℝ) ≤ gridOf ψ := by rw [← gridOf_ang plo]; exact gridOf_mono hψ1
  have hu2 : gridOf ψ ≤ (phi : ℝ) := by rw [← gridOf_ang phi]; exact gridOf_mono hψ2
  refine ⟨k, ?_⟩
  have hdiff : gang (g + k * G) - ψ = gang (g + k * G - gridOf ψ) := by
    rw [← gang_sub, gang_gridOf]
  rw [hdiff, abs_le]
  push_cast at hk1 hk2
  constructor
  · have := gang_mono (show (be : ℝ) * (-1) ≤ g + k * G - gridOf ψ by linarith)
    rw [show gang ((be : ℝ) * (-1)) = -(ang be) by unfold gang ang; ring] at this; exact this
  · have := gang_mono (show g + k * G - gridOf ψ ≤ (be : ℝ) by linarith)
    rw [gang_int] at this; exact this

/-! ### `diskArcs` -/

/-- Admissible data: `r ∈ [r1, r2]`, `c` in the box, `t ∈ [tlo, thi]` (all scaled by `SC`). -/
structure Adm (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (r : ℝ) (c : ℂ) (t : ℝ) : Prop where
  hr : 0 < r
  r1 : sc r1 ≤ r
  r2 : r ≤ sc r2
  x0 : sc x0 ≤ c.re
  x1 : c.re ≤ sc x1
  y0 : sc y0 ≤ c.im
  y1 : c.im ≤ sc y1
  t0 : 0 ≤ t
  t1 : sc tlo ≤ t
  t2 : t ≤ sc thi

/-- Inner tuple of `diskArcs`. -/
def innerT (r1 r2 dlo dhi tlo plo phi : ℤ) (wi : Bool) : ℕ × ℤ × ℤ :=
  if !wi then (0, 0, 0) else
  if r2 + dhi ≤ tlo then (2, 0, 0) else
  match cMaxCorners r1 r2 dlo dhi tlo with
  | none => (0, 0, 0)
  | some cm =>
    if SC < cm then (0, 0, 0) else
    if cm ≤ -SC then (2, 0, 0) else
    let be := acosLoZ cm
    if phi - be < plo + be then (1, phi - be, plo + be) else (0, 0, 0)

/-- Outer tuple of `diskArcs`. -/
def outerT (r1 r2 dlo dhi thi plo phi : ℤ) (wo : Bool) : ℕ × ℤ × ℤ :=
  if !wo then (0, 0, 0) else
  match cMinBox r1 r2 dlo dhi thi with
  | none => (2, 0, 0)
  | some cm =>
    if cm ≤ -SC then (2, 0, 0) else
    let be := acosHiZ cm
    if G ≤ (phi + be) - (plo - be) then (2, 0, 0) else (1, plo - be, phi + be)

/-- `diskArcs` with the distance bounds as parameters. -/
def diskArcsC (r1 r2 x0 x1 y0 y1 tlo thi dlo dhi : ℤ) (wi wo : Bool) : DArc :=
  if dhi + thi < r1 then DArc.none else
  if r2 + thi < dlo then DArc.none else
  if dlo ≤ 0 then
    if wi && decide (r2 + dhi ≤ tlo) then ⟨2, 0, 0, 2, 0, 0⟩ else ⟨0, 0, 0, if wo then 2 else 0, 0, 0⟩
  else
  match argBoxZ x0 x1 y0 y1 with
  | none => ⟨0, 0, 0, if wo then 2 else 0, 0, 0⟩
  | some (plo, phi) =>
    ⟨(innerT r1 r2 dlo dhi tlo plo phi wi).1, (innerT r1 r2 dlo dhi tlo plo phi wi).2.1,
     (innerT r1 r2 dlo dhi tlo plo phi wi).2.2, (outerT r1 r2 dlo dhi thi plo phi wo).1,
     (outerT r1 r2 dlo dhi thi plo phi wo).2.1, (outerT r1 r2 dlo dhi thi plo phi wo).2.2⟩

lemma diskArcs_eq (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (wi wo : Bool) :
    diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo = diskArcsC r1 r2 x0 x1 y0 y1 tlo thi
      (isqrtLoZ ((if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) *
        (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) +
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0) *
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0)))
      (isqrtHiZ (((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
        (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ)) wi wo := rfl

/-- The inner property of a grid angle. -/
def PIn (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (g : ℝ) : Prop :=
  ∀ r c t, Adm r1 r2 x0 x1 y0 y1 tlo thi r c t → ‖ptR r g - c‖ ≤ t

/-- The outer property of a grid angle. -/
def POut (r1 r2 x0 x1 y0 y1 tlo thi : ℤ) (g : ℝ) : Prop :=
  ∀ r c t, Adm r1 r2 x0 x1 y0 y1 tlo thi r c t → t < ‖ptR r g - c‖

set_option maxHeartbeats 4000000 in
/-- **Semantics of `diskArcs`.** -/
theorem diskArcs_spec {r1 r2 x0 x1 y0 y1 tlo thi : ℤ} {wi wo : Bool} (hr1 : 0 ≤ r1)
    (hb0 : |x0| < 2 ^ 90) (hb1 : |x1| < 2 ^ 90) (hb2 : |y0| < 2 ^ 90) (hb3 : |y1| < 2 ^ 90)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
    (wi = true → 0 < tlo →
      ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).it = 2 → ∀ g, PIn r1 r2 x0 x1 y0 y1 tlo thi g) ∧
      ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).it = 1 →
        (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ia ≤ (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ib ∧
        ∀ g ∈ arcC ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ia, (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ib),
          PIn r1 r2 x0 x1 y0 y1 tlo thi g)) ∧
    (wo = true → 0 ≤ thi →
      ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ot = 0 → ∀ g, POut r1 r2 x0 x1 y0 y1 tlo thi g) ∧
      ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ot = 1 →
        (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).oa ≤ (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ob ∧
        ∀ g, g ∉ arcC ((diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).oa, (diskArcs r1 r2 x0 x1 y0 y1 tlo thi wi wo).ob) →
          POut r1 r2 x0 x1 y0 y1 tlo thi g)) := by
  rw [diskArcs_eq]
  -- the distance bounds
  have hlo : ∀ c : ℂ, sc x0 ≤ c.re → c.re ≤ sc x1 → sc y0 ≤ c.im → c.im ≤ sc y1 →
      sc (isqrtLoZ ((if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) *
        (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) +
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0) *
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0))) ≤ ‖c‖ :=
    fun c a b c' d => dlo_le_norm a b c' d
  have hhi : ∀ c : ℂ, sc x0 ≤ c.re → c.re ≤ sc x1 → sc y0 ≤ c.im → c.im ≤ sc y1 →
      ‖c‖ ≤ sc (isqrtHiZ (((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
        (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ)) :=
    fun c a b c' d => norm_le_dhi a b c' d
  have hlo0 := (isqrtLoZ_spec ((if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) *
        (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) +
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0) *
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0))).1
  generalize isqrtLoZ ((if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) *
        (if 0 < x0 then x0 else if x1 < 0 then -x1 else 0) +
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0) *
        (if 0 < y0 then y0 else if y1 < 0 then -y1 else 0)) = dlo at hlo hlo0
  generalize isqrtHiZ (((max x0.natAbs x1.natAbs) * (max x0.natAbs x1.natAbs) +
        (max y0.natAbs y1.natAbs) * (max y0.natAbs y1.natAbs) : ℕ) : ℤ) = dhi at hhi
  have hS := SC_pos
  -- elementary bounds
  have never1 : dhi + thi < r1 → ∀ g, POut r1 r2 x0 x1 y0 y1 tlo thi g := by
    intro h g r c t ha
    have hc := hhi c ha.x0 ha.x1 ha.y0 ha.y1
    have e := norm_sub_norm_le (ptR r g) c
    rw [norm_ptR ha.hr.le] at e
    have : sc dhi + sc thi < sc r1 := by
      unfold sc; rw [← add_div]; exact div_lt_div_of_pos_right (by exact_mod_cast h) hS
    linarith [ha.r1, ha.t2]
  have never2 : r2 + thi < dlo → ∀ g, POut r1 r2 x0 x1 y0 y1 tlo thi g := by
    intro h g r c t ha
    have hc := hlo c ha.x0 ha.x1 ha.y0 ha.y1
    have e := norm_sub_norm_le c (ptR r g)
    rw [norm_ptR ha.hr.le, norm_sub_rev] at e
    have : sc r2 + sc thi < sc dlo := by
      unfold sc; rw [← add_div]; exact div_lt_div_of_pos_right (by exact_mod_cast h) hS
    linarith [ha.r2, ha.t2]
  have full : r2 + dhi ≤ tlo → ∀ g, PIn r1 r2 x0 x1 y0 y1 tlo thi g := by
    intro h g r c t ha
    have hc := hhi c ha.x0 ha.x1 ha.y0 ha.y1
    have e := norm_sub_le (ptR r g) c
    rw [norm_ptR ha.hr.le] at e
    have : sc r2 + sc dhi ≤ sc tlo := by
      unfold sc; rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) hS.le
    linarith [ha.r2, ha.t1]
  unfold diskArcsC
  by_cases c1 : dhi + thi < r1
  · rw [if_pos c1]
    simp only [DArc.none]
    exact ⟨fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩,
      fun _ _ => ⟨fun _ => never1 c1, fun h => by simp at h⟩⟩
  rw [if_neg c1]
  by_cases c2 : r2 + thi < dlo
  · rw [if_pos c2]
    simp only [DArc.none]
    exact ⟨fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩,
      fun _ _ => ⟨fun _ => never2 c2, fun h => by simp at h⟩⟩
  rw [if_neg c2]
  by_cases c3 : dlo ≤ 0
  · rw [if_pos c3]
    by_cases c4 : (wi && decide (r2 + dhi ≤ tlo)) = true
    · rw [if_pos c4]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
      exact ⟨fun _ _ => ⟨fun _ => full c4.2, fun h => by simp at h⟩,
        fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩⟩
    · rw [if_neg c4]
      refine ⟨fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩, fun hwo _ => ?_⟩
      subst hwo
      exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  rw [if_neg c3]
  push_neg at c3
  -- polar form of the centres
  have polar : ∀ {plo phi : ℤ}, argBoxZ x0 x1 y0 y1 = some (plo, phi) → ∀ c : ℂ, sc x0 ≤ c.re → c.re ≤ sc x1 →
      sc y0 ≤ c.im → c.im ≤ sc y1 → ∃ ψ, ang plo ≤ ψ ∧ ψ ≤ ang phi ∧
        c = ⟨‖c‖ * Real.cos ψ, ‖c‖ * Real.sin ψ⟩ := by
    intro plo phi hab c a b c' d
    have sx0 : (x0 : ℝ) ≤ c.re * SC := by unfold sc at a; rwa [div_le_iff₀ hS] at a
    have sx1 : c.re * SC ≤ x1 := by unfold sc at b; rwa [le_div_iff₀ hS] at b
    have sy0 : (y0 : ℝ) ≤ c.im * SC := by unfold sc at c'; rwa [div_le_iff₀ hS] at c'
    have sy1 : c.im * SC ≤ y1 := by unfold sc at d; rwa [le_div_iff₀ hS] at d
    obtain ⟨_, _, R, hR, ψ, h1, h2, hx, hy⟩ := argBoxZ_spec hab hb0 hb1 hb2 hb3 sx0 sx1 sy0 sy1
    have hc : c = ⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ := by
      apply Complex.ext
      · simp only; field_simp; linarith
      · simp only; field_simp; linarith
    have hn : ‖c‖ = R / SC := by
      rw [hc]
      have := normSq_eq' (⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ : ℂ)
      simp only at this
      have h3 := Real.cos_sq_add_sin_sq ψ
      have h4 : ‖(⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ : ℂ)‖ ^ 2 = (R / SC) ^ 2 := by
        rw [this]; nlinarith
      have h5 : 0 ≤ R / SC := div_nonneg hR.le hS.le
      nlinarith [norm_nonneg (⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ : ℂ),
        sq_nonneg (‖(⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ : ℂ)‖ - R / SC),
        sq_nonneg (‖(⟨(R / SC) * Real.cos ψ, (R / SC) * Real.sin ψ⟩ : ℂ)‖ + R / SC)]
    exact ⟨ψ, h1, h2, by rw [hn]; exact hc⟩
  split
  · refine ⟨fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩, fun hwo _ => ?_⟩
    subst hwo
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  rename_i plo phi hab
  constructor
  · -- inner
    intro hwi htlo
    simp only
    unfold innerT
    rw [hwi]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : r2 + dhi ≤ tlo
    · rw [if_pos c5]; exact ⟨fun _ => full c5, fun h => by simp at h⟩
    rw [if_neg c5]
    split
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rename_i cm hcm
    by_cases c6 : SC < cm
    · rw [if_pos c6]; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rw [if_neg c6]
    push_neg at c6
    -- the cosine bound
    have hcb : ∀ r c t, Adm r1 r2 x0 x1 y0 y1 tlo thi r c t →
        cfun r ‖c‖ t ≤ (cm : ℝ) / SC := by
      intro r c t ha
      exact cMaxCorners_spec hcm hr1 c3 htlo ha.hr ha.r1 ha.r2 (hlo c ha.x0 ha.x1 ha.y0 ha.y1)
        (hhi c ha.x0 ha.x1 ha.y0 ha.y1) ha.t1
    have cpos : ∀ r c t, Adm r1 r2 x0 x1 y0 y1 tlo thi r c t → 0 < ‖c‖ := fun r c t ha =>
      (sc_pos c3).trans_le (hlo c ha.x0 ha.x1 ha.y0 ha.y1)
    by_cases c7 : cm ≤ -SC
    · rw [if_pos c7]
      refine ⟨fun _ g r c t ha => ?_, fun h => by simp at h⟩
      obtain ⟨ψ, _, _, hc⟩ := polar hab c ha.x0 ha.x1 ha.y0 ha.y1
      have hd := cpos r c t ha
      have hcf := hcb r c t ha
      apply norm_of_sq_le ha.t0
      rw [hc, dist_ptR_sq]
      have hm1 : (cm : ℝ) / SC ≤ -1 := by
        rw [div_le_iff₀ hS]; have : (cm : ℝ) ≤ -SC := by exact_mod_cast c7
        linarith
      have hcos := Real.neg_one_le_cos (gang g - ψ)
      have : cfun r ‖c‖ t ≤ Real.cos (gang g - ψ) := by linarith
      unfold cfun at this
      rw [div_le_iff₀ (by have := ha.hr; positivity)] at this
      have := ha.hr
      nlinarith
    rw [if_neg c7]
    push_neg at c7
    obtain ⟨be0, be1, be2⟩ := acosLoZ_spec cm
    by_cases c8 : phi - acosLoZ cm < plo + acosLoZ cm
    · rw [if_pos c8]
      refine ⟨fun h => by simp at h, fun _ => ⟨c8.le, fun g hg r c t ha => ?_⟩⟩
      obtain ⟨ψ, hψ1, hψ2, hc⟩ := polar hab c ha.x0 ha.x1 ha.y0 ha.y1
      obtain ⟨k, hk⟩ := inner_reduce hψ1 hψ2 hg
      have hd := cpos r c t ha
      apply norm_of_sq_le ha.t0
      rw [hc, ← ptR_add r g k, dist_ptR_sq]
      exact inner_core ha.hr hd ha.t0 be0 be2 c6 (hcb r c t ha) hk
    · rw [if_neg c8]; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · -- outer
    intro hwo hthi
    simp only
    unfold outerT
    rw [hwo]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rename_i cm hcm
    by_cases c6 : cm ≤ -SC
    · rw [if_pos c6]; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rw [if_neg c6]
    push_neg at c6
    obtain ⟨be0, be1, be2⟩ := acosHiZ_spec cm
    by_cases c8 : G ≤ (phi + acosHiZ cm) - (plo - acosHiZ cm)
    · rw [if_pos c8]; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rw [if_neg c8]
    have hpp : plo ≤ phi := (argBoxZ_spec hab hb0 hb1 hb2 hb3 (le_refl (x0 : ℝ))
      (by exact_mod_cast hx) (le_refl (y0 : ℝ)) (by exact_mod_cast hy)).1
    refine ⟨fun h => by simp at h, fun _ => ⟨by simp only; linarith, fun g hg r c t ha => ?_⟩⟩
    obtain ⟨ψ, hψ1, hψ2, hc⟩ := polar hab c ha.x0 ha.x1 ha.y0 ha.y1
    obtain ⟨k, hk1, hk2⟩ := outer_reduce hψ1 hψ2 hg
    have hd : 0 < ‖c‖ := (sc_pos c3).trans_le (hlo c ha.x0 ha.x1 ha.y0 ha.y1)
    have hcf : (cm : ℝ) / SC ≤ cfun r ‖c‖ t :=
      cMinBox_spec hcm hr1 c3 hthi ha.hr ha.r1 ha.r2 (hlo c ha.x0 ha.x1 ha.y0 ha.y1)
        (hhi c ha.x0 ha.x1 ha.y0 ha.y1) ha.t0 ha.t2
    apply lt_norm_of_sq_lt ha.t0
    rw [hc, ← ptR_add r g k, dist_ptR_sq]
    exact outer_core ha.hr hd ha.t0 be0 be1 be2 c6 hcf hk1 hk2

/-! ### `dirArcs`: the disk `D(t u_θ, t)` -/

/-- Admissible data of a direction disk: `r ∈ [r1, r2]`, `t ∈ [tlo, thi]`, `θ ∈ [th0, th1]`. -/
structure AdmD (r1 r2 tlo thi th0 th1 : ℤ) (r t θ : ℝ) : Prop where
  hr : 0 < r
  r1 : sc r1 ≤ r
  r2 : r ≤ sc r2
  t0 : 0 < t
  t1 : sc tlo ≤ t
  t2 : t ≤ sc thi
  θ0 : ang th0 ≤ θ
  θ1 : θ ≤ ang th1

lemma cfun_self (r t : ℝ) (hr : 0 < r) (ht : 0 < t) : cfun r t t = r / (2 * t) := by
  unfold cfun; field_simp; ring

/-- **Semantics of `dirArcs`.** -/
theorem dirArcs_spec {r1 r2 tlo thi th0 th1 : ℤ} {wi wo : Bool} (hr1 : 0 ≤ r1) (hth : th0 ≤ th1) :
    (wi = true → 0 < tlo → (dirArcs r1 r2 tlo thi th0 th1 wi wo).it ≠ 2 ∧
      ((dirArcs r1 r2 tlo thi th0 th1 wi wo).it = 1 →
        (dirArcs r1 r2 tlo thi th0 th1 wi wo).ia ≤ (dirArcs r1 r2 tlo thi th0 th1 wi wo).ib ∧
        ∀ g ∈ arcC ((dirArcs r1 r2 tlo thi th0 th1 wi wo).ia, (dirArcs r1 r2 tlo thi th0 th1 wi wo).ib),
          ∀ r t θ, AdmD r1 r2 tlo thi th0 th1 r t θ →
            ‖ptR r g - ⟨t * Real.cos θ, t * Real.sin θ⟩‖ ≤ t)) ∧
    (wo = true → 0 < thi →
      ((dirArcs r1 r2 tlo thi th0 th1 wi wo).ot = 0 → ∀ g r t θ, AdmD r1 r2 tlo thi th0 th1 r t θ →
            t < ‖ptR r g - ⟨t * Real.cos θ, t * Real.sin θ⟩‖) ∧
      ((dirArcs r1 r2 tlo thi th0 th1 wi wo).ot = 1 →
        (dirArcs r1 r2 tlo thi th0 th1 wi wo).oa ≤ (dirArcs r1 r2 tlo thi th0 th1 wi wo).ob ∧
        ∀ g, g ∉ arcC ((dirArcs r1 r2 tlo thi th0 th1 wi wo).oa, (dirArcs r1 r2 tlo thi th0 th1 wi wo).ob) →
          ∀ r t θ, AdmD r1 r2 tlo thi th0 th1 r t θ →
            t < ‖ptR r g - ⟨t * Real.cos θ, t * Real.sin θ⟩‖)) := by
  have hS := SC_pos
  unfold dirArcs
  constructor
  · intro hwi htlo
    simp only [hwi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : SC < cdivZ (r2 * SC) (2 * tlo)
    · rw [if_pos c1]; exact ⟨by simp, fun h => by simp at h⟩
    rw [if_neg c1]
    push_neg at c1
    obtain ⟨be0, _, be2⟩ := acosLoZ_spec (cdivZ (r2 * SC) (2 * tlo))
    by_cases c2 : th1 - acosLoZ (cdivZ (r2 * SC) (2 * tlo)) < th0 + acosLoZ (cdivZ (r2 * SC) (2 * tlo))
    · rw [if_pos c2]
      refine ⟨by simp, fun _ => ⟨c2.le, fun g hg r t θ ha => ?_⟩⟩
      obtain ⟨k, hk⟩ := inner_reduce ha.θ0 ha.θ1 hg
      apply norm_of_sq_le ha.t0.le
      rw [← ptR_add r g k, dist_ptR_sq]
      refine inner_core ha.hr ha.t0 ha.t0.le be0 be2 c1 ?_ hk
      rw [cfun_self r t ha.hr ha.t0]
      have h1 := cdivZ_ge (r2 * SC) (2 * tlo) (by omega)
      have htl : (0 : ℝ) < tlo := by exact_mod_cast htlo
      have e : ((r2 * SC : ℤ) : ℝ) / ((2 * tlo : ℤ) : ℝ) / SC = sc r2 / (2 * sc tlo) := by
        unfold sc; push_cast; field_simp; ring
      have h2 : sc r2 / (2 * sc tlo) ≤ ((cdivZ (r2 * SC) (2 * tlo) : ℤ) : ℝ) / SC := by
        rw [← e]; exact div_le_div_of_nonneg_right h1 hS.le
      refine le_trans ?_ h2
      have hst : 0 < sc tlo := sc_pos htlo
      have ht0 := ha.t0
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := ha.r2; have := ha.t1; have := ha.hr
      nlinarith
    · rw [if_neg c2]; exact ⟨by simp, fun h => by simp at h⟩
  · intro hwo hthi
    simp only [hwo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hth' : (0 : ℝ) < thi := by exact_mod_cast hthi
    -- `cm/SC ≤ r1/(2 thi) ≤ r/(2t)`
    have hcm : ∀ r t : ℝ, 0 < r → 0 < t → sc r1 ≤ r → t ≤ sc thi →
        ((r1 * SC / (2 * thi) : ℤ) : ℝ) / SC ≤ cfun r t t := by
      intro r t hr ht h1 h2
      rw [cfun_self r t hr ht]
      have h0 := ediv_le (r1 * SC) (2 * thi) (by omega)
      have e : ((r1 * SC : ℤ) : ℝ) / ((2 * thi : ℤ) : ℝ) / SC = sc r1 / (2 * sc thi) := by
        unfold sc; push_cast; field_simp; ring
      have h3 : ((r1 * SC / (2 * thi) : ℤ) : ℝ) / SC ≤ sc r1 / (2 * sc thi) := by
        rw [← e]; exact div_le_div_of_nonneg_right h0 hS.le
      refine h3.trans ?_
      have hst : 0 < sc thi := sc_pos hthi
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ sc r1 := div_nonneg (by exact_mod_cast hr1) hS.le
      nlinarith
    by_cases c1 : SC < r1 * SC / (2 * thi)
    · rw [if_pos c1]
      refine ⟨fun _ g r t θ ha => ?_, fun h => by simp at h⟩
      -- the circle is beyond the diameter of the disk
      have h1 := hcm r t ha.hr ha.t0 ha.r1 ha.t2
      rw [cfun_self r t ha.hr ha.t0] at h1
      have h2 : (1 : ℝ) < ((r1 * SC / (2 * thi) : ℤ) : ℝ) / SC := by
        rw [lt_div_iff₀ hS, one_mul]; exact_mod_cast c1
      have h3 : 2 * t < r := by
        have := lt_of_lt_of_le h2 h1
        rw [lt_div_iff₀ (by linarith [ha.t0])] at this; linarith
      have e := norm_sub_norm_le (ptR r g) ⟨t * Real.cos θ, t * Real.sin θ⟩
      rw [norm_ptR ha.hr.le] at e
      have hn : ‖(⟨t * Real.cos θ, t * Real.sin θ⟩ : ℂ)‖ = t := by
        have := norm_ptR ha.t0.le (gridOf θ)
        unfold ptR at this; rw [gang_gridOf] at this; exact this
      rw [hn] at e
      linarith
    rw [if_neg c1]
    push_neg at c1
    have hcm0 : -SC < r1 * SC / (2 * thi) := by
      have : 0 ≤ r1 * SC / (2 * thi) := Int.ediv_nonneg (mul_nonneg hr1 SC_posZ.le) (by omega)
      have := SC_posZ; omega
    obtain ⟨be0, be1, be2⟩ := acosHiZ_spec (r1 * SC / (2 * thi))
    by_cases c2 : G ≤ th1 + acosHiZ (r1 * SC / (2 * thi)) - (th0 - acosHiZ (r1 * SC / (2 * thi)))
    · rw [if_pos c2]; exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    rw [if_neg c2]
    refine ⟨fun h => by simp at h, fun _ => ⟨by simp only; linarith, fun g hg r t θ ha => ?_⟩⟩
    obtain ⟨k, hk1, hk2⟩ := outer_reduce ha.θ0 ha.θ1 hg
    apply lt_norm_of_sq_lt ha.t0.le
    rw [← ptR_add r g k, dist_ptR_sq]
    exact outer_core ha.hr ha.t0 ha.t0.le be0 be1 be2 hcm0 (hcm r t ha.hr ha.t0 ha.r1 ha.t2) hk1 hk2

end FourteenCover.CA
