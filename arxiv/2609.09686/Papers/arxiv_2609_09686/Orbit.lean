module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Discrete Conjugate-Descent Orbit and Polyline Geometry

Formalization of the discrete conjugate-descent orbit in `EuclideanSpace ℝ (Fin 2)` and its
polyline separation and non-self-intersection properties (`\label{sec:orbit}`, Sections 3.1–3.3) of
Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Plane vectors and quarter-turn**: `mkVec2`, `quarterTurn`, with `@[simp]` coordinate,
  inner-product, and norm identities (`quarterTurn_quarterTurn`, `inner_quarterTurn_quarterTurn`,
  `inner_quarterTurn_self`, `norm_quarterTurn`).
- **Closed-form discrete orbit**: `headingAngle`, `stepDir`, `normalDir`, `orbitPt`, `orbitGrad`,
  `turnAngle`, `secantDiff`, `dirDeriv`, `secantCurv`, `zoutendijkCos`, and `vertexCurv`, together
  with unit-norm, angle, and vertex-curvature ratio bounds (`vertexCurv_lt_two_mul_succ`).
- **Secant decomposition, turn contraction, and orbit properties**: `secantDiff_eq_quarterTurn`,
  `inner_secantDiff_add`, `turnAngle_eq`, `turnAngle_succ`, `stepDir_add_eq`,
  `cos_half_turnAngle_ge`, `zoutendijkCos_eq_sin`, `secantCurv_eq_zoutendijkCos`,
  `inner_stepDir_succ_secantDiff`, `summable_zoutendijkCos_sq`, `tendsto_norm_orbitPt`.
- **Polyline non-self-intersection**: `headingAngle_mem_Icc`, `inner_stepDir_ge_half`,
  `orbitSegment`, `orbitPolyline`, `segment_separation`, `segment_inter_adjacent`,
  `polyline_non_self_intersecting`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 3
`\label{sec:orbit}`, lines 165–378, plus `\label{eq:alphak}` and `\label{eq:rk}`):
- `\label{eq:orbit}`, `\label{eq:rk}`: `headingAngle`,
  `stepDir`, `normalDir`, `orbitPt`, `orbitGrad`, `turnAngle`, `secantDiff`, `dirDeriv`,
  `secantCurv`, `zoutendijkCos`, `vertexCurv`, `vertexCurv_lt_two_mul_succ`.
- `\label{lem:angles}`:
  `secantDiff_eq_quarterTurn`, `inner_secantDiff_add`, `turnAngle_eq`, `turnAngle_succ`,
  `stepDir_add_eq`, `cos_half_turnAngle_ge`, `cos_half_turnAngle_pos`.
- `\label{lem:orbit}`:
  `inner_orbitGrad_succ_stepDir`, `zoutendijkCos_eq_sin`, `dirDeriv_eq_neg_zoutendijkCos`,
  `secantCurv_eq_zoutendijkCos`, `inner_stepDir_succ_secantDiff`,
  `inner_stepDir_succ_orbitGrad_succ`, `secantDiff_ne_zero`,
  `not_orbitGrad_succ_eq_smul_secantDiff`, `summable_zoutendijkCos_sq`, `tendsto_norm_orbitPt`.
- `\label{eq:acute-cone}`, `\label{cor:nonself}`: `headingAngle_mem_Icc`,
  `inner_stepDir_ge_half`, `segment_separation`, `segment_inter_adjacent`,
  `polyline_non_self_intersecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter Set
open scoped Topology

/-! ### 1. Plane Vectors and Quarter-Turn Operator -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two Cartesian coordinates. -/
def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional unfolding of `mkVec2`. -/
theorem mkVec2_def (x y : ℝ) : mkVec2 x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by
  rw [mkVec2]

@[simp] theorem mkVec2_zero (x y : ℝ) : mkVec2 x y 0 = x := by rw [mkVec2_def]; simp
@[simp] theorem mkVec2_one (x y : ℝ) : mkVec2 x y 1 = y := by rw [mkVec2_def]; simp

@[simp]
theorem inner_mkVec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, mkVec2_zero, mkVec2_one, RCLike.inner_apply,
    conj_trivial]
  ring

@[simp]
theorem norm_sq_mkVec2 (x y : ℝ) : ‖mkVec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mkVec2_zero, mkVec2_one]

/-- Coordinate expansion of a vector in `EuclideanSpace ℝ (Fin 2)` via `mkVec2`. -/
theorem vec2_eq_mkVec2 (u : EuclideanSpace ℝ (Fin 2)) : u = mkVec2 (u 0) (u 1) := by
  ext i; fin_cases i <;> simp

/-- Inner product expansion in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  conv_lhs => rw [vec2_eq_mkVec2 u, vec2_eq_mkVec2 v]
  exact inner_mkVec2 (u 0) (u 1) (v 0) (v 1)

/-- The standard counterclockwise quarter-turn operator `J(x, y) = (-y, x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quarterTurn (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (-u 1) (u 0)

/-- Definitional unfolding of `quarterTurn`. -/
theorem quarterTurn_def (u : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn u = mkVec2 (-u 1) (u 0) := by
  rw [quarterTurn]

@[simp]
theorem quarterTurn_zero_coord (u : EuclideanSpace ℝ (Fin 2)) : quarterTurn u 0 = -u 1 := by
  rw [quarterTurn_def, mkVec2_zero]

@[simp]
theorem quarterTurn_one_coord (u : EuclideanSpace ℝ (Fin 2)) : quarterTurn u 1 = u 0 := by
  rw [quarterTurn_def, mkVec2_one]

@[simp]
theorem quarterTurn_mkVec2 (x y : ℝ) : quarterTurn (mkVec2 x y) = mkVec2 (-y) x := by
  rw [quarterTurn_def, mkVec2_zero, mkVec2_one]

/-- Additivity of `quarterTurn`. -/
theorem quarterTurn_add (u v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (u + v) = quarterTurn u + quarterTurn v := by
  ext i; fin_cases i <;> simp; ring

/-- Subtraction preservation of `quarterTurn`. -/
theorem quarterTurn_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (u - v) = quarterTurn u - quarterTurn v := by
  ext i; fin_cases i <;> simp; ring

/-- Scalar homogeneity of `quarterTurn`. -/
theorem quarterTurn_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (c • u) = c • quarterTurn u := by
  ext i; fin_cases i <;> simp

/-- Negation preservation of `quarterTurn`. -/
theorem quarterTurn_neg (u : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (-u) = -quarterTurn u := by
  ext i; fin_cases i <;> simp

@[simp]
theorem quarterTurn_quarterTurn (u : EuclideanSpace ℝ (Fin 2)) :
    quarterTurn (quarterTurn u) = -u := by
  ext i; fin_cases i <;> simp

@[simp]
theorem inner_quarterTurn_quarterTurn (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (quarterTurn u) (quarterTurn v) = inner ℝ u v := by
  rw [inner_vec2, inner_vec2]; simp only [quarterTurn_zero_coord, quarterTurn_one_coord]; ring

@[simp]
theorem inner_quarterTurn_self (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (quarterTurn u) u = 0 := by
  rw [inner_vec2]; simp only [quarterTurn_zero_coord, quarterTurn_one_coord]; ring

@[simp]
theorem inner_self_quarterTurn (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (quarterTurn u) = 0 := by
  rw [real_inner_comm]; exact inner_quarterTurn_self u

@[simp]
theorem norm_quarterTurn (u : EuclideanSpace ℝ (Fin 2)) : ‖quarterTurn u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_quarterTurn_quarterTurn]

/-! ### 2. Closed-Form Discrete Orbit and Derived Quantities -/

/-- Closed-form heading angle `Θ_k = π / 6 + (-1)^(k+1) * π / (3 * 2^(k+1))`. -/
def headingAngle (k : ℕ) : ℝ :=
  Real.pi / 6 + (-1 : ℝ) ^ (k + 1) * (Real.pi / (3 * (2 : ℝ) ^ (k + 1)))

/-- Definitional unfolding of `headingAngle`. -/
theorem headingAngle_def (k : ℕ) :
    headingAngle k = Real.pi / 6 + (-1 : ℝ) ^ (k + 1) * (Real.pi / (3 * (2 : ℝ) ^ (k + 1))) := by
  rw [headingAngle]

@[simp] theorem headingAngle_zero : headingAngle 0 = 0 := by rw [headingAngle_def]; ring
@[simp] theorem headingAngle_one : headingAngle 1 = Real.pi / 4 := by rw [headingAngle_def]; ring

/-- Unit step direction `s_k = (cos Θ_k, sin Θ_k)`. -/
def stepDir (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (Real.cos (headingAngle k)) (Real.sin (headingAngle k))

/-- Definitional unfolding of `stepDir`. -/
theorem stepDir_def (k : ℕ) :
    stepDir k = mkVec2 (Real.cos (headingAngle k)) (Real.sin (headingAngle k)) := by
  rw [stepDir]

@[simp] theorem stepDir_zero : stepDir 0 = mkVec2 1 0 := by
  rw [stepDir_def, headingAngle_zero, Real.cos_zero, Real.sin_zero]

/-- Unit normal direction `ν_k = J s_k` along segment `k`. -/
def normalDir (k : ℕ) : EuclideanSpace ℝ (Fin 2) := quarterTurn (stepDir k)

/-- Definitional unfolding of `normalDir`. -/
theorem normalDir_def (k : ℕ) : normalDir k = quarterTurn (stepDir k) := by rw [normalDir]

/-- Orbit vertices `x_k` defined recursively by `x_0 = 0` and `x_{k+1} = x_k + s_k`. -/
def orbitPt : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | k + 1 => orbitPt k + stepDir k

/-- Base case `orbitPt 0 = 0`. -/
theorem orbitPt_zero : orbitPt 0 = 0 := by rw [orbitPt]

/-- Step recurrence `orbitPt (k + 1) = orbitPt k + stepDir k`. -/
theorem orbitPt_succ (k : ℕ) : orbitPt (k + 1) = orbitPt k + stepDir k := by rw [orbitPt]

/-- Prescribed unit gradients `g_k` at the orbit vertices. -/
def orbitGrad : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => -stepDir 0
  | k + 1 => ((-1 : ℝ) ^ (k + 1)) • quarterTurn (stepDir k)

@[simp]
theorem orbitGrad_zero : orbitGrad 0 = mkVec2 (-1) 0 := by
  change -stepDir 0 = mkVec2 (-1) 0
  rw [stepDir_zero]; ext i; fin_cases i <;> simp

/-- Base identity `orbitGrad 0 = -stepDir 0`. -/
theorem orbitGrad_zero_eq_neg_stepDir : orbitGrad 0 = -stepDir 0 := by rw [orbitGrad]

/-- Step formula for `orbitGrad (k + 1)`. -/
theorem orbitGrad_succ (k : ℕ) :
    orbitGrad (k + 1) = ((-1 : ℝ) ^ (k + 1)) • quarterTurn (stepDir k) := by
  rw [orbitGrad]

/-- Signed turn angle `ψ_k = Θ_k - Θ_{k-1}` from step `k - 1` to step `k` (for `k ≥ 1`). -/
def turnAngle (k : ℕ) : ℝ := headingAngle k - headingAngle (k - 1)

/-- Definitional unfolding of `turnAngle`. -/
theorem turnAngle_def (k : ℕ) : turnAngle k = headingAngle k - headingAngle (k - 1) := by
  rw [turnAngle]

/-- Secant gradient difference `y_k = g_{k+1} - g_k`. -/
def secantDiff (k : ℕ) : EuclideanSpace ℝ (Fin 2) := orbitGrad (k + 1) - orbitGrad k

/-- Definitional unfolding of `secantDiff`. -/
theorem secantDiff_def (k : ℕ) : secantDiff k = orbitGrad (k + 1) - orbitGrad k := by
  rw [secantDiff]

/-- Directional derivative `η_k = ⟨g_k, s_k⟩` along the step `s_k`. -/
def dirDeriv (k : ℕ) : ℝ := inner ℝ (orbitGrad k) (stepDir k)

/-- Definitional unfolding of `dirDeriv`. -/
theorem dirDeriv_def (k : ℕ) : dirDeriv k = inner ℝ (orbitGrad k) (stepDir k) := by
  rw [dirDeriv]

/-- Secant curvature `σ_k = ⟨s_k, y_k⟩`. -/
def secantCurv (k : ℕ) : ℝ := inner ℝ (stepDir k) (secantDiff k)

/-- Definitional unfolding of `secantCurv`. -/
theorem secantCurv_def (k : ℕ) : secantCurv k = inner ℝ (stepDir k) (secantDiff k) := by
  rw [secantCurv]

/-- Zoutendijk search-angle cosine `cos θ_k = ⟨-g_k, s_k⟩`. -/
def zoutendijkCos (k : ℕ) : ℝ := inner ℝ (-orbitGrad k) (stepDir k)

/-- Definitional unfolding of `zoutendijkCos`. -/
theorem zoutendijkCos_def (k : ℕ) : zoutendijkCos k = inner ℝ (-orbitGrad k) (stepDir k) := by
  rw [zoutendijkCos]

/-- Isotropic vertex Hessian curvature `α_k` with `α_0 = 0` and `α_{k+1} = cos θ_k`. -/
def vertexCurv : ℕ → ℝ
  | 0 => 0
  | k + 1 => zoutendijkCos k

@[simp] theorem vertexCurv_zero : vertexCurv 0 = 0 := by rw [vertexCurv]

/-- Step identity `vertexCurv (k + 1) = zoutendijkCos k`. -/
theorem vertexCurv_succ (k : ℕ) : vertexCurv (k + 1) = zoutendijkCos k := by rw [vertexCurv]

@[simp]
theorem norm_stepDir (k : ℕ) : ‖stepDir k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, stepDir_def, norm_sq_mkVec2,
    Real.cos_sq_add_sin_sq, one_pow]

@[simp] theorem norm_normalDir (k : ℕ) : ‖normalDir k‖ = 1 := by
  rw [normalDir_def, norm_quarterTurn, norm_stepDir]

@[simp] theorem inner_stepDir_normalDir (k : ℕ) : inner ℝ (stepDir k) (normalDir k) = 0 := by
  rw [normalDir_def, inner_self_quarterTurn]

@[simp] theorem inner_normalDir_stepDir (k : ℕ) : inner ℝ (normalDir k) (stepDir k) = 0 := by
  rw [normalDir_def, inner_quarterTurn_self]

@[simp]
theorem norm_orbitGrad (k : ℕ) : ‖orbitGrad k‖ = 1 := by
  cases k with
  | zero => rw [orbitGrad_zero_eq_neg_stepDir, norm_neg, norm_stepDir]
  | succ k =>
    rw [orbitGrad_succ, norm_smul, norm_quarterTurn, norm_stepDir, mul_one, Real.norm_eq_abs,
      abs_pow, abs_neg, abs_one, one_pow]

/-! ### 3. Secant Decomposition and Turn Contraction -/

private lemma neg_one_pow_succ_eq_neg (k : ℕ) : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k + 1)) := by
  rw [pow_succ]; ring

private lemma real_cos_add_cos (a b : ℝ) :
    Real.cos a + Real.cos b = 2 * Real.cos ((a - b) / 2) * Real.cos ((a + b) / 2) := by
  have ha := Real.cos_add ((a + b) / 2) ((a - b) / 2)
  have hb := Real.cos_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at ha
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at hb
  rw [ha, hb]; ring

private lemma real_sin_add_sin (a b : ℝ) :
    Real.sin a + Real.sin b = 2 * Real.cos ((a - b) / 2) * Real.sin ((a + b) / 2) := by
  have ha := Real.sin_add ((a + b) / 2) ((a - b) / 2)
  have hb := Real.sin_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at ha
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at hb
  rw [ha, hb]; ring

private lemma headingAngle_succ_eq_midpoint {k : ℕ} (hk : 1 ≤ k) :
    headingAngle (k + 1) = (headingAngle k + headingAngle (k - 1)) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, headingAngle_def]
  have h1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ (m + 2)) := neg_one_pow_succ_eq_neg (m + 1)
  have h2 : (-1 : ℝ) ^ (m + 3) = -((-1 : ℝ) ^ (m + 2)) := by rw [pow_succ]; ring
  rw [h1, h2, show (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) by rw [pow_succ]; ring,
    show (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]
  ring

/-- Secant decomposition `y_k = (-1)^(k+1) J (s_k + s_{k-1})` for `k ≥ 1`. -/
theorem secantDiff_eq_quarterTurn {k : ℕ} (hk : 1 ≤ k) :
    secantDiff k = ((-1 : ℝ) ^ (k + 1)) • quarterTurn (stepDir k + stepDir (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, secantDiff_def, orbitGrad_succ]
  rw [quarterTurn_add, smul_add, neg_one_pow_succ_eq_neg (m + 1), neg_smul, sub_neg_eq_add]

/-- Orthogonality of `y_k` to `s_k + s_{k-1}` for `k ≥ 1`. -/
theorem inner_secantDiff_add {k : ℕ} (hk : 1 ≤ k) :
    inner ℝ (secantDiff k) (stepDir k + stepDir (k - 1)) = 0 := by
  rw [secantDiff_eq_quarterTurn hk, real_inner_smul_left, inner_quarterTurn_self, mul_zero]

/-- Closed form `ψ_k = (-1)^(k+1) * π / 2^(k+1)` for `k ≥ 1`. -/
theorem turnAngle_eq {k : ℕ} (hk : 1 ≤ k) :
    turnAngle k = (-1 : ℝ) ^ (k + 1) * (Real.pi / (2 : ℝ) ^ (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, turnAngle_def, headingAngle_def]
  rw [neg_one_pow_succ_eq_neg (m + 1),
    show (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]
  ring

/-- Turn contraction `ψ_{k+1} = -(1/2) * ψ_k` for `k ≥ 1`. -/
theorem turnAngle_succ {k : ℕ} (hk : 1 ≤ k) :
    turnAngle (k + 1) = -(1 / 2) * turnAngle k := by
  rw [turnAngle_eq hk, turnAngle_eq (by omega), pow_succ (-1 : ℝ) (k + 1),
    pow_succ (2 : ℝ) (k + 1)]
  ring

/-- Step alignment `s_k + s_{k-1} = (2 cos (ψ_k / 2)) s_{k+1}` for `k ≥ 1`. -/
theorem stepDir_add_eq {k : ℕ} (hk : 1 ≤ k) :
    stepDir k + stepDir (k - 1) = (2 * Real.cos (turnAngle k / 2)) • stepDir (k + 1) := by
  have hmid := headingAngle_succ_eq_midpoint hk
  ext i
  fin_cases i
  · change Real.cos (headingAngle k) + Real.cos (headingAngle (k - 1)) =
      2 * Real.cos (turnAngle k / 2) * Real.cos (headingAngle (k + 1))
    rw [real_cos_add_cos, ← hmid, ← turnAngle_def]
  · change Real.sin (headingAngle k) + Real.sin (headingAngle (k - 1)) =
      2 * Real.cos (turnAngle k / 2) * Real.sin (headingAngle (k + 1))
    rw [real_sin_add_sin, ← hmid, ← turnAngle_def]

/-- Uniform lower bound `cos (π / 8) ≤ cos (ψ_k / 2)` for `k ≥ 1`. -/
theorem cos_half_turnAngle_ge {k : ℕ} (hk : 1 ≤ k) :
    Real.cos (Real.pi / 8) ≤ Real.cos (turnAngle k / 2) := by
  have habs : |turnAngle k / 2| = Real.pi / (2 : ℝ) ^ (k + 2) := by
    rw [turnAngle_eq hk, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), pow_succ]
    ring
  rw [← Real.cos_abs (turnAngle k / 2), habs]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have h3 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

/-- Positivity `0 < cos (ψ_k / 2)` for `k ≥ 1`. -/
theorem cos_half_turnAngle_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.cos (turnAngle k / 2) := by
  have hpi8 : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact hpi8.trans_le (cos_half_turnAngle_ge hk)

/-! ### 4. Properties of the Orbit and Vertex Curvatures -/

/-- Exact line-search orthogonality `⟨g_{k+1}, s_k⟩ = 0` for all `k ≥ 0`. -/
@[simp]
theorem inner_orbitGrad_succ_stepDir (k : ℕ) :
    inner ℝ (orbitGrad (k + 1)) (stepDir k) = 0 := by
  rw [orbitGrad_succ, real_inner_smul_left, inner_quarterTurn_self, mul_zero]

private lemma neg_one_pow_mul_sin (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ n * Real.sin ((-1 : ℝ) ^ n * x) = Real.sin x := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h, one_mul, one_mul]
  · have h : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [h, neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]

/-- Closed form `cos θ_k = sin (π / 2^(k+1))` for all `k ≥ 0`. -/
theorem zoutendijkCos_eq_sin (k : ℕ) :
    zoutendijkCos k = Real.sin (Real.pi / (2 : ℝ) ^ (k + 1)) := by
  cases k with
  | zero =>
    rw [zoutendijkCos_def, orbitGrad_zero_eq_neg_stepDir, neg_neg, real_inner_self_eq_norm_sq,
      norm_stepDir, one_pow, pow_one, Real.sin_pi_div_two]
  | succ m =>
    rw [zoutendijkCos_def, orbitGrad_succ, ← neg_smul, real_inner_smul_left,
      neg_one_pow_succ_eq_neg (m + 1), neg_neg]
    have hsin : inner ℝ (quarterTurn (stepDir m)) (stepDir (m + 1)) =
        Real.sin (turnAngle (m + 1)) := by
      rw [turnAngle_def, Nat.add_sub_cancel, stepDir_def m, stepDir_def (m + 1),
        quarterTurn_mkVec2, inner_mkVec2, Real.sin_sub]
      ring
    rw [hsin, turnAngle_eq (by omega)]
    exact neg_one_pow_mul_sin (m + 2) (Real.pi / (2 : ℝ) ^ (m + 2))

/-- Strict positivity `0 < cos θ_k` for all `k ≥ 0`. -/
theorem zoutendijkCos_pos (k : ℕ) : 0 < zoutendijkCos k := by
  rw [zoutendijkCos_eq_sin]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
  have hle : Real.pi / (2 : ℝ) ^ (k + 1) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- Upper bound `cos θ_k ≤ π / 2^(k+1)` for all `k ≥ 0`. -/
theorem zoutendijkCos_le_pi_div (k : ℕ) : zoutendijkCos k ≤ Real.pi / (2 : ℝ) ^ (k + 1) := by
  rw [zoutendijkCos_eq_sin]; exact Real.sin_le (by positivity)

/-- Relation `η_k = -cos θ_k`. -/
theorem dirDeriv_eq_neg_zoutendijkCos (k : ℕ) : dirDeriv k = -zoutendijkCos k := by
  rw [zoutendijkCos_def, inner_neg_left, dirDeriv_def, neg_neg]

/-- Strict descent `η_k < 0` along each step `s_k`. -/
theorem dirDeriv_neg (k : ℕ) : dirDeriv k < 0 := by
  rw [dirDeriv_eq_neg_zoutendijkCos]; exact neg_lt_zero.mpr (zoutendijkCos_pos k)

/-- Secant curvature equality `σ_k = cos θ_k`. -/
theorem secantCurv_eq_zoutendijkCos (k : ℕ) : secantCurv k = zoutendijkCos k := by
  have h1 : inner ℝ (stepDir k) (orbitGrad (k + 1)) = 0 := by
    rw [real_inner_comm]; exact inner_orbitGrad_succ_stepDir k
  have h2 : inner ℝ (stepDir k) (orbitGrad k) = dirDeriv k := by
    rw [real_inner_comm, dirDeriv_def]
  rw [secantCurv_def, secantDiff_def, inner_sub_right, h1, zero_sub, h2,
    dirDeriv_eq_neg_zoutendijkCos, neg_neg]

/-- Strict curvature condition `0 < σ_k` along each step. -/
theorem secantCurv_pos (k : ℕ) : 0 < secantCurv k := by
  rw [secantCurv_eq_zoutendijkCos]; exact zoutendijkCos_pos k

/-- Conjugacy of the next step `⟨s_{k+1}, y_k⟩ = 0` for all `k ≥ 0`. -/
@[simp]
theorem inner_stepDir_succ_secantDiff (k : ℕ) :
    inner ℝ (stepDir (k + 1)) (secantDiff k) = 0 := by
  cases k with
  | zero =>
    rw [secantDiff_def, orbitGrad_succ, orbitGrad_zero, stepDir_def 1, headingAngle_one,
      Real.cos_pi_div_four, Real.sin_pi_div_four, stepDir_zero, quarterTurn_mkVec2]
    simp only [inner_vec2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkVec2_zero, mkVec2_one]
    ring
  | succ m =>
    have hc : 2 * Real.cos (turnAngle (m + 1) / 2) ≠ 0 :=
      (mul_pos zero_lt_two (cos_half_turnAngle_pos (by omega))).ne'
    have halign : stepDir (m + 1) + stepDir m =
        (2 * Real.cos (turnAngle (m + 1) / 2)) • stepDir (m + 2) := by
      simpa using stepDir_add_eq (k := m + 1) (by omega)
    have hstep : stepDir (m + 2) =
        (2 * Real.cos (turnAngle (m + 1) / 2))⁻¹ • (stepDir (m + 1) + stepDir m) := by
      rw [halign, inv_smul_smul₀ hc]
    have h0 : inner ℝ (stepDir (m + 1) + stepDir m) (secantDiff (m + 1)) = 0 := by
      rw [real_inner_comm]
      simpa using inner_secantDiff_add (k := m + 1) (by omega)
    rw [hstep, real_inner_smul_left, h0, mul_zero]

/-- Strict descent of the next step: `⟨s_{k+1}, g_{k+1}⟩ < 0`. -/
theorem inner_stepDir_succ_orbitGrad_succ (k : ℕ) :
    inner ℝ (stepDir (k + 1)) (orbitGrad (k + 1)) < 0 := by
  rw [real_inner_comm, ← dirDeriv_def]; exact dirDeriv_neg (k + 1)

/-- Nonvanishing of the secant difference `y_k ≠ 0`. -/
theorem secantDiff_ne_zero (k : ℕ) : secantDiff k ≠ 0 := by
  intro h; have hcurv := secantCurv_pos k
  rw [secantCurv_def, h, inner_zero_right] at hcurv; exact lt_irrefl 0 hcurv

/-- Non-collinearity of `g_{k+1}` and `y_k`: `g_{k+1} ≠ c • y_k` for all `c : ℝ`. -/
theorem not_orbitGrad_succ_eq_smul_secantDiff (k : ℕ) (c : ℝ) :
    orbitGrad (k + 1) ≠ c • secantDiff k := by
  intro h; have hlt := inner_stepDir_succ_orbitGrad_succ k
  rw [h, real_inner_smul_right, inner_stepDir_succ_secantDiff, mul_zero] at hlt
  exact lt_irrefl 0 hlt

@[simp]
theorem vertexCurv_one : vertexCurv 1 = 1 := by
  rw [vertexCurv_succ, zoutendijkCos_eq_sin, pow_one, Real.sin_pi_div_two]

/-- Strict positivity `0 < α_{k+1}` of vertex curvatures for `k ≥ 0`. -/
theorem vertexCurv_pos (k : ℕ) : 0 < vertexCurv (k + 1) := by
  rw [vertexCurv_succ]; exact zoutendijkCos_pos k

/-- Nonnegativity `0 ≤ α_k` of all vertex curvatures. -/
theorem vertexCurv_nonneg (k : ℕ) : 0 ≤ vertexCurv k := by
  cases k with | zero => simp [vertexCurv_zero] | succ k => exact (vertexCurv_pos k).le

/-- Upper bound `α_k ≤ 1` for all `k ≥ 0`. -/
theorem vertexCurv_le_one (k : ℕ) : vertexCurv k ≤ 1 := by
  cases k with
  | zero => simp [vertexCurv_zero]
  | succ k => rw [vertexCurv_succ, zoutendijkCos_eq_sin]; exact Real.sin_le_one _

/-- Vertex curvature growth ratio bound `α_k < 2 α_{k+1}` for all `k ≥ 0`. -/
theorem vertexCurv_lt_two_mul_succ (k : ℕ) : vertexCurv k < 2 * vertexCurv (k + 1) := by
  cases k with
  | zero => rw [vertexCurv_zero, vertexCurv_one]; norm_num
  | succ m =>
    rw [vertexCurv_succ, vertexCurv_succ, zoutendijkCos_eq_sin, zoutendijkCos_eq_sin]
    let θ := Real.pi / (2 : ℝ) ^ (m + 2)
    have hθ_pos : 0 < θ := by positivity
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ m + 2)
      norm_num at h; exact h
    have hθ_le : θ ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
    have htwo : Real.pi / (2 : ℝ) ^ (m + 1) = 2 * θ := by
      dsimp only [θ]
      rw [show (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) by rw [pow_succ]; ring]; ring
    rw [htwo, Real.sin_two_mul]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
    nlinarith

/-- Convergence of the Zoutendijk series `∑_{k=0}^∞ cos² θ_k < ∞`. -/
theorem summable_zoutendijkCos_sq : Summable (fun k ↦ (zoutendijkCos k) ^ 2) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.pi ^ 2 / 4) * ((1 / 4 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) (fun k ↦ ?_) hgeom
  calc
    (zoutendijkCos k) ^ 2 ≤ (Real.pi / (2 : ℝ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (zoutendijkCos_pos k).le (zoutendijkCos_le_pi_div k) 2
    _ = (Real.pi ^ 2 / 4) * ((1 / 4 : ℝ) ^ k) := by
      rw [div_pow, pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div_pow]
      norm_num; ring

/-! ### 5. Polyline Geometry and Non-Self-Intersection -/

/-- All heading angles lie in `[0, π / 3]`. -/
theorem headingAngle_mem_Icc (k : ℕ) : headingAngle k ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := by
  rw [headingAngle_def]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
  have hbound : Real.pi / (3 * (2 : ℝ) ^ (k + 1)) ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have habs : |(-1 : ℝ) ^ (k + 1) * (Real.pi / (3 * (2 : ℝ) ^ (k + 1)))| ≤ Real.pi / 6 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    exact hbound
  rcases abs_le.mp habs with ⟨hl, hr⟩
  constructor <;> linarith

/-- Acute-cone property: `1 / 2 ≤ ⟨s_i, s_j⟩` for all `i, j`. -/
theorem inner_stepDir_ge_half (i j : ℕ) : (1 / 2 : ℝ) ≤ inner ℝ (stepDir i) (stepDir j) := by
  have hcos : inner ℝ (stepDir i) (stepDir j) = Real.cos (headingAngle i - headingAngle j) := by
    rw [stepDir_def, stepDir_def, inner_mkVec2, Real.cos_sub]
  rw [hcos, ← Real.cos_abs, ← Real.cos_pi_div_three]
  have hi := headingAngle_mem_Icc i
  have hj := headingAngle_mem_Icc j
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (by rw [abs_le]; constructor <;> linarith [hi.1, hi.2, hj.1, hj.2])

private lemma inner_orbitPt_sub_ge_zero {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ m, 0 ≤ inner ℝ (stepDir m) v) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ inner ℝ (orbitPt b - orbitPt a) v := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have heq : orbitPt (m + 1) - orbitPt a = (orbitPt m - orbitPt a) + stepDir m := by
        rw [orbitPt_succ]; abel
      rw [heq, inner_add_left]
      exact add_nonneg (ih (by omega)) (hv m)

/-- Linear escape lower bound `(k : ℝ) / 2 ≤ ‖orbitPt k‖`. -/
theorem norm_orbitPt_ge (k : ℕ) : (k : ℝ) / 2 ≤ ‖orbitPt k‖ := by
  have hge : (k : ℝ) / 2 ≤ inner ℝ (orbitPt k) (stepDir 0) := by
    induction k with
    | zero => simp [orbitPt_zero]
    | succ m ih =>
      rw [orbitPt_succ, inner_add_left, Nat.cast_add, Nat.cast_one, add_div]
      linarith [inner_stepDir_ge_half m 0]
  have hcs := real_inner_le_norm (orbitPt k) (stepDir 0)
  rw [norm_stepDir, mul_one] at hcs
  exact hge.trans hcs

/-- The discrete orbit diverges linearly to infinity (`‖x_k‖ → ∞`). -/
theorem tendsto_norm_orbitPt : Filter.Tendsto (fun k ↦ ‖orbitPt k‖) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil (2 * max b 0), fun k hk ↦ ?_⟩
  have h1 : 2 * max b 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have h2 : b ≤ (k : ℝ) / 2 := by linarith [le_max_left b 0]
  exact h2.trans (norm_orbitPt_ge k)

/-- The `k`-th closed line segment `[x_k, x_{k+1}]` of the discrete orbit polyline. -/
def orbitSegment (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ τ ∈ Set.Icc (0 : ℝ) 1, x = orbitPt k + τ • stepDir k}

/-- Definitional unfolding of `orbitSegment`. -/
theorem orbitSegment_def (k : ℕ) :
    orbitSegment k = {x | ∃ τ ∈ Set.Icc (0 : ℝ) 1, x = orbitPt k + τ • stepDir k} := by
  rw [orbitSegment]

/-- Membership characterization for `orbitSegment`. -/
theorem mem_orbitSegment_iff (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ orbitSegment k ↔ ∃ τ ∈ Set.Icc (0 : ℝ) 1, x = orbitPt k + τ • stepDir k := by
  rw [orbitSegment_def]; rfl

/-- Starting vertex `x_k` lies on segment `k`. -/
theorem orbitPt_mem_orbitSegment (k : ℕ) : orbitPt k ∈ orbitSegment k :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- Ending vertex `x_{k+1}` lies on segment `k`. -/
theorem orbitPt_succ_mem_orbitSegment (k : ℕ) : orbitPt (k + 1) ∈ orbitSegment k :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [orbitPt_succ, one_smul]⟩

/-- The infinite orbit polyline `P = ⋃_{k ≥ 0} [x_k, x_{k+1}]`. -/
def orbitPolyline : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k : ℕ, orbitSegment k

/-- Definitional unfolding of `orbitPolyline`. -/
theorem orbitPolyline_def : orbitPolyline = ⋃ k : ℕ, orbitSegment k := by rw [orbitPolyline]

/-- Membership characterization for `orbitPolyline`. -/
theorem mem_orbitPolyline_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ orbitPolyline ↔ ∃ k : ℕ, x ∈ orbitSegment k := Set.mem_iUnion

private lemma segment_separation_ordered {i j : ℕ} (hij : i + 2 ≤ j)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hz₁ : z₁ ∈ orbitSegment i) (hz₂ : z₂ ∈ orbitSegment j) :
    1 ≤ ‖z₂ - z₁‖ := by
  rcases hz₁ with ⟨τ₁, hτ₁, rfl⟩
  rcases hz₂ with ⟨τ₂, hτ₂, rfl⟩
  have h2 : orbitPt (i + 2) = orbitPt i + stepDir i + stepDir (i + 1) := by
    rw [orbitPt_succ (i + 1), orbitPt_succ i]
  have hdiff : (orbitPt j + τ₂ • stepDir j) - (orbitPt i + τ₁ • stepDir i) =
      (1 - τ₁) • stepDir i + stepDir (i + 1) + (orbitPt j - orbitPt (i + 2)) +
        τ₂ • stepDir j := by
    rw [h2, sub_smul, one_smul]; abel
  have hinner : 1 ≤ inner ℝ ((orbitPt j + τ₂ • stepDir j) - (orbitPt i + τ₁ • stepDir i))
      (stepDir (i + 1)) := by
    rw [hdiff, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_stepDir, one_pow]
    have ha : 0 ≤ (1 - τ₁) * inner ℝ (stepDir i) (stepDir (i + 1)) :=
      mul_nonneg (sub_nonneg.mpr hτ₁.2)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (inner_stepDir_ge_half i (i + 1)))
    have hb : 0 ≤ τ₂ * inner ℝ (stepDir j) (stepDir (i + 1)) :=
      mul_nonneg hτ₂.1
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (inner_stepDir_ge_half j (i + 1)))
    have hmid : 0 ≤ inner ℝ (orbitPt j - orbitPt (i + 2)) (stepDir (i + 1)) :=
      inner_orbitPt_sub_ge_zero
        (fun m ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (inner_stepDir_ge_half m (i + 1))) hij
    linarith
  have hcs := real_inner_le_norm
    ((orbitPt j + τ₂ • stepDir j) - (orbitPt i + τ₁ • stepDir i)) (stepDir (i + 1))
  rw [norm_stepDir, mul_one] at hcs
  exact hinner.trans hcs

/-- Every pair of non-adjacent segments (`|i - j| ≥ 2`) has Euclidean distance at least `1`. -/
theorem segment_separation {i j : ℕ} (hij : 2 ≤ Int.natAbs ((i : ℤ) - j))
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hz₁ : z₁ ∈ orbitSegment i) (hz₂ : z₂ ∈ orbitSegment j) :
    1 ≤ ‖z₂ - z₁‖ := by
  by_cases h1 : i + 2 ≤ j
  · exact segment_separation_ordered h1 hz₁ hz₂
  · rw [norm_sub_rev]
    exact segment_separation_ordered (by omega) hz₂ hz₁

/-- Distance lower bound `1 ≤ ‖orbitPt j - orbitPt k‖` between distinct orbit vertices. -/
theorem norm_orbitPt_sub_ge_one {k j : ℕ} (hkj : k ≠ j) :
    1 ≤ ‖orbitPt j - orbitPt k‖ := by
  by_cases hgap : 2 ≤ Int.natAbs ((k : ℤ) - j)
  · exact segment_separation hgap (orbitPt_mem_orbitSegment k) (orbitPt_mem_orbitSegment j)
  · have hdiff : j = k + 1 ∨ k = j + 1 := by omega
    rcases hdiff with rfl | rfl
    · rw [orbitPt_succ, add_sub_cancel_left, norm_stepDir]
    · have hsub : orbitPt j - orbitPt (j + 1) = -stepDir j := by rw [orbitPt_succ]; abel
      rw [hsub, norm_neg, norm_stepDir]

/-- Adjacent segments `[x_k, x_{k+1}]` and `[x_{k+1}, x_{k+2}]` intersect solely at `x_{k+1}`. -/
theorem segment_inter_adjacent (k : ℕ) :
    orbitSegment k ∩ orbitSegment (k + 1) = {orbitPt (k + 1)} := by
  ext z
  constructor
  · rintro ⟨⟨τ₁, _, rfl⟩, ⟨τ₂, _, hz2⟩⟩
    have hlin : τ₂ • stepDir (k + 1) + (1 - τ₁) • stepDir k = 0 := by
      have h : orbitPt k + τ₁ • stepDir k = orbitPt (k + 1) + τ₂ • stepDir (k + 1) := hz2
      rw [orbitPt_succ k] at h
      calc
        τ₂ • stepDir (k + 1) + (1 - τ₁) • stepDir k
          = (orbitPt k + stepDir k + τ₂ • stepDir (k + 1)) - (orbitPt k + τ₁ • stepDir k) := by
            rw [sub_smul, one_smul]; abel
        _ = 0 := by rw [← h, sub_self]
    have hinner := congrArg (fun u ↦ inner ℝ u (normalDir k)) hlin
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_stepDir_normalDir,
      mul_zero, add_zero, inner_zero_left] at hinner
    have hne : inner ℝ (stepDir (k + 1)) (normalDir k) ≠ 0 := by
      intro h0
      have hlt := inner_stepDir_succ_orbitGrad_succ k
      rw [orbitGrad_succ, real_inner_smul_right, ← normalDir_def, h0, mul_zero] at hlt
      exact lt_irrefl 0 hlt
    have hτ₂0 : τ₂ = 0 := (mul_eq_zero.mp hinner).resolve_right hne
    rw [hτ₂0, zero_smul, add_zero] at hz2
    exact hz2
  · rintro rfl
    exact ⟨orbitPt_succ_mem_orbitSegment k, orbitPt_mem_orbitSegment (k + 1)⟩

/-- Distinct segments `i ≠ j` of the polyline intersect iff they are adjacent (`|i - j| = 1`). -/
theorem polyline_non_self_intersecting {i j : ℕ} (hne : i ≠ j) :
    (orbitSegment i ∩ orbitSegment j).Nonempty ↔ (j = i + 1 ∨ i = j + 1) := by
  constructor
  · rintro ⟨z, hzi, hzj⟩
    by_contra hnot
    have hsep := segment_separation (by omega) hzi hzj
    rw [sub_self, norm_zero] at hsep
    linarith
  · rintro (rfl | rfl)
    · rw [segment_inter_adjacent i]; exact ⟨orbitPt (i + 1), rfl⟩
    · rw [Set.inter_comm, segment_inter_adjacent j]; exact ⟨orbitPt (j + 1), rfl⟩

end

end Papers.arxiv_2609_09686
