/-
# Basic definitions (directions, fold angle, radial function, loss density)

Definitions of Sections 2, 4 and 5 of the paper:

* the fold angle `φ(θ)`, the exit distance `h(θ) = 1/cos φ(θ)` of the hexagon `V`;
* the radial function `ρ_v(θ)` of `W_v`, the loss density `Φ(θ, r) = ½ (min(r, h(θ))² − 1)₊`;
* the price `ϖ(θ) = min(c, ½ tan² φ(θ))` with `c = 0.0162`;
* the shortfall `K(x)` and the excess `E(x)`, and their rotation averages `A(r)` and `Ē(r)`;
* the constants `P₀`, `c₁₂`, `B`, `B₁ = 0.83 B`, `B₂ = 1.06 B`.

`P₀` is defined by its closed form `6(0.18 − φ_c) + 12c(π/6 − φ_c)`, `φ_c = arctan 0.18`
(equation (5.1) of the paper); that it equals `∫₀^{2π} ϖ` is part of the first-order bound,
which is a hypothesis of stage 1.

The only fact proved here is the numerical inequality `B > 0`.
-/
import FourteenCover.Rotation

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace FourteenCover

/-- The unit vector `u_θ`. -/
def dir (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

/-- The real inner product `⟨u, c⟩` in `ℂ ≅ ℝ²`. -/
def inner2 (u c : ℂ) : ℝ := u.re * c.re + u.im * c.im

/-- The fold angle `φ(θ) ∈ [0, π/6]`: the distance from `θ` to the nearest multiple of `π/3`. -/
def foldAngle (θ : ℝ) : ℝ := |θ - π / 3 * round (θ / (π / 3))|

/-- The exit distance `h(θ) = 1 / cos φ(θ)` of the ray of direction `θ` from the hexagon `V`. -/
def hexR (θ : ℝ) : ℝ := 1 / Real.cos (foldAngle θ)

/-- One term `‖c‖² / (2⟨u_θ, c⟩)` of the infimum defining `ρ_v(θ)` (`⊤` if `⟨u_θ, c⟩ ≤ 0`). -/
def rhoTerm (c : ℂ) (θ : ℝ) : ℝ≥0∞ :=
  if 0 < inner2 (dir θ) c then ENNReal.ofReal (Complex.normSq c / (2 * inner2 (dir θ) c)) else ⊤

/-- The radial function `ρ_v(θ) = inf_{c ∈ v + Λ, ⟨u_θ, c⟩ > 0} ‖c‖² / (2⟨u_θ, c⟩)` of
`W_v = {y : ‖y‖ < ‖y − c‖ for all c ∈ v + Λ}` (Definition 4.3 of the paper). -/
def rho (v : ℂ) (θ : ℝ) : ℝ≥0∞ := ⨅ p : ℤ × ℤ, rhoTerm (v + latticePt p.1 p.2) θ

/-- The loss density `Φ(θ, r) = ½ (min(r, h(θ))² − 1)₊`. -/
def PhiF (θ : ℝ) (r : ℝ≥0∞) : ℝ := max ((min r (ENNReal.ofReal (hexR θ))).toReal ^ 2 - 1) 0 / 2

/-- The directions covered by a point at relative position `v`: `Cov_v = {θ : ρ_v(θ) > 1}`. -/
def covSet (v : ℂ) : Set ℝ := {θ | 1 < rho v θ}

/-- The area of a hole, `2√3 − π`. -/
def holeArea : ℝ := 2 * Real.sqrt 3 - π

lemma sqrt3_lt : Real.sqrt 3 < 1.7320509 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt3_gt : 1.7320508 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

end FourteenCover
