module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miraj Samarakkody, "Formalizing the
   Classical Isoperimetric Inequality in the Two-Dimensional Case", arXiv:2603.14663,
   https://arxiv.org/abs/2603.14663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simple Closed Planar Curves, Arc-Length Parametrization, and Area

This module formalizes under standard Lean axioms the curve-geometric foundations and the
first three analytic steps of Hurwitz's proof of the planar isoperimetric inequality from
`arXiv:2603.14663` (Section 6 and Section 7, Steps 1–3), together with rigid translation of
curves and the canonical arc-length-parametrized circle benchmark.

## Main declarations

- `Papers.arxiv_2603_14663.SimpleClosedC1Curve`: structure for globally differentiable,
  periodic, closed curves in `ℝⁿ` that are injective on `(0, length)`.
- `Papers.arxiv_2603_14663.arcLength`, `Papers.arxiv_2603_14663.perimeter`,
  `Papers.arxiv_2603_14663.IsArcLengthParametrized`: arc-length integral, total perimeter,
  and unit-speed parametrization predicate.
- `Papers.arxiv_2603_14663.xCoord`, `Papers.arxiv_2603_14663.yCoord`,
  `Papers.arxiv_2603_14663.fParm`, `Papers.arxiv_2603_14663.gParm`: planar coordinate
  projections and `[0, 2π]`-reparametrized coordinate functions.
- `Papers.arxiv_2603_14663.fParm_deriv`, `Papers.arxiv_2603_14663.gParm_deriv`,
  `Papers.arxiv_2603_14663.fParm_gParm_deriv_eq_sum_const`: chain-rule derivatives of the
  reparametrized coordinates and the unit-speed sum-of-squares identity.
- `Papers.arxiv_2603_14663.area`, `Papers.arxiv_2603_14663.area_parametrized`,
  `Papers.arxiv_2603_14663.ibp_to_fParm_gParm`, `Papers.arxiv_2603_14663.area_simplified`,
  `Papers.arxiv_2603_14663.fParm_gParm_ineq`, `Papers.arxiv_2603_14663.area_inequality`:
  shoelace signed area, `[0, 2π]` reparametrization, integration by parts, simplified area
  integral, and the arithmetic-mean–geometric-mean integral upper bound.
- `Papers.arxiv_2603_14663.translateCurve`, `Papers.arxiv_2603_14663.circleCurve`:
  translation invariance of simple closed curves and their enclosed area, and the canonical
  unit-speed circle of radius `r > 0` achieving perimeter `2πr` and enclosed area `πr²`.

## Source correspondence

All source citations refer to `main.tex`:

- Section 6.3 (`main.tex:851-891`): `SimpleClosedC1Curve`, `arcLength`, `perimeter`,
  `IsArcLengthParametrized`.
- Section 6.4 (`main.tex:899-929`): `xCoord`, `yCoord`, `fParm`, `gParm`, `fParm_periodic`,
  `gParm_periodic`.
- Lemma `lem:reparam-deriv` (`main.tex:935-955`): `fParm_deriv`, `gParm_deriv`.
- Lemma `lem:arc-constraint` (`main.tex:959-995`): `fParm_gParm_deriv_sq_sum`,
  `due_to_arc_length_parametrization`, `fParm_gParm_deriv_eq_sum_const`.
- Equation `eq:shoelace` (`main.tex:1017-1027`): `area`.
- Equation `eq:area-reparam` (`main.tex:1033-1046`): `area_parametrized`.
- Lemma `lem:ibp` (`main.tex:1050-1070`): `ibp_to_fParm_gParm`.
- Lemma `lem:area-simple` (`main.tex:1073-1081`): `area_simplified`.
- Lemma `lem:amgm` (`main.tex:1085-1094`): `fParm_gParm_ineq`.
- Corollary `cor:area-ineq` (`main.tex:1096-1120`): `area_inequality`.
- Centroid-shift invariance (`main.tex:1124`) and circle equality benchmark (`main.tex:158`):
  `translateCurve`, `area_translateCurve`, `circleCurve`, `circleCurve_perimeter`,
  `circleCurve_area`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14663

/-! ### Simple Closed `C¹` Curves and Arc Length -/

/-- A simple closed `C¹` curve in Euclidean `n`-space, represented as a globally continuous and
pointwise differentiable `length`-periodic map `γ : ℝ → ℝⁿ` whose endpoints on `[0, length]`
coincide and whose restriction to `(0, length)` is injective. -/
@[ext]
structure SimpleClosedC1Curve (n : ℕ) where
  /-- The parametrization map into Euclidean `n`-space. -/
  curve : ℝ → EuclideanSpace ℝ (Fin n)
  /-- The fundamental period of the parametrization. -/
  length : ℝ
  /-- Positivity of the period. -/
  length_pos : 0 < length
  /-- Global continuity of the parametrization. -/
  continuous : Continuous curve
  /-- Pointwise differentiability of the parametrization at every real parameter. -/
  has_deriv : ∀ t : ℝ, ∃ f : EuclideanSpace ℝ (Fin n), HasDerivAt curve f t
  /-- Coincidence of endpoints over `[0, length]`. -/
  closed : curve 0 = curve length
  /-- Global `length`-periodicity of the parametrization. -/
  periodic : ∀ t : ℝ, curve (t + length) = curve t
  /-- Simplicity on the open period interval `(0, length)`. -/
  simple : ∀ t s : ℝ, t ∈ Set.Ioo 0 length → s ∈ Set.Ioo 0 length → curve t = curve s → t = s

/-- The parametrization of a `SimpleClosedC1Curve` is globally differentiable over `ℝ`. -/
lemma differentiable_curve {n : ℕ} (γ : SimpleClosedC1Curve n) :
    Differentiable ℝ γ.curve :=
  fun t ↦ let ⟨_, hf⟩ := γ.has_deriv t; hf.differentiableAt

/-- At every parameter `t : ℝ`, `γ.curve` has derivative `deriv γ.curve t`. -/
lemma hasDerivAt_curve {n : ℕ} (γ : SimpleClosedC1Curve n) (t : ℝ) :
    HasDerivAt γ.curve (deriv γ.curve t) t :=
  (differentiable_curve γ t).hasDerivAt

/-- The velocity vector `deriv γ.curve` inherits `γ.length`-periodicity from `γ.curve`. -/
lemma deriv_curve_periodic {n : ℕ} (γ : SimpleClosedC1Curve n) :
    Function.Periodic (deriv γ.curve) γ.length := by
  intro t
  rw [← deriv_comp_add_const, funext γ.periodic]

/-- By `γ.length`-periodicity and positivity of `γ.length`, the global image of `γ.curve`
coincides with its image over `[0, γ.length]`. -/
lemma range_curve_eq_image_Icc {n : ℕ} (γ : SimpleClosedC1Curve n) :
    Set.range γ.curve = γ.curve '' Set.Icc 0 γ.length := by
  simpa only [zero_add] using
    (Function.Periodic.image_Icc γ.periodic γ.length_pos (0 : ℝ)).symm

/-- The arc length of `γ` over the parameter interval `[a, b]`, defined by integrating the
Euclidean speed `‖deriv γ.curve t‖`. -/
@[expose]
noncomputable def arcLength {n : ℕ} (γ : SimpleClosedC1Curve n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv γ.curve t‖

/-- Definitional unfolding of `arcLength`. -/
lemma arcLength_def {n : ℕ} (γ : SimpleClosedC1Curve n) (a b : ℝ) :
    arcLength γ a b = ∫ t in a..b, ‖deriv γ.curve t‖ :=
  rfl

/-- Total perimeter of `γ` over one fundamental period `[0, γ.length]`. -/
@[expose]
noncomputable def perimeter {n : ℕ} (γ : SimpleClosedC1Curve n) : ℝ :=
  arcLength γ 0 γ.length

/-- Definitional unfolding of `perimeter`. -/
lemma perimeter_def {n : ℕ} (γ : SimpleClosedC1Curve n) :
    perimeter γ = arcLength γ 0 γ.length :=
  rfl

/-- Predicate stating that `γ` is parametrized by arc length (unit speed everywhere on `ℝ`). -/
@[expose]
def IsArcLengthParametrized {n : ℕ} (γ : SimpleClosedC1Curve n) : Prop :=
  ∀ t : ℝ, ‖deriv γ.curve t‖ = 1

/-- Unfolding equivalence for `IsArcLengthParametrized`. -/
@[simp, grind =]
lemma isArcLengthParametrized_iff {n : ℕ} (γ : SimpleClosedC1Curve n) :
    IsArcLengthParametrized γ ↔ ∀ t : ℝ, ‖deriv γ.curve t‖ = 1 :=
  Iff.rfl

/-- For a unit-speed curve `γ`, the total perimeter equals the period `γ.length`. -/
lemma perimeter_eq_length {n : ℕ} (γ : SimpleClosedC1Curve n)
    (h : IsArcLengthParametrized γ) : perimeter γ = γ.length := by
  rw [perimeter_def, arcLength_def]
  simp only [(isArcLengthParametrized_iff γ).mp h, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

/-! ### Planar Coordinates and `[0, 2π]` Reparametrization -/

/-- First Cartesian coordinate function `s ↦ γ(s)₀` of a planar curve `γ`. -/
@[expose]
noncomputable def xCoord (γ : SimpleClosedC1Curve 2) (s : ℝ) : ℝ :=
  γ.curve s 0

/-- Function-level definitional unfolding of `xCoord`. -/
lemma xCoord_def (γ : SimpleClosedC1Curve 2) :
    xCoord γ = fun s ↦ γ.curve s 0 :=
  rfl

@[simp, grind =]
lemma xCoord_apply (γ : SimpleClosedC1Curve 2) (s : ℝ) :
    xCoord γ s = γ.curve s 0 :=
  rfl

/-- Second Cartesian coordinate function `s ↦ γ(s)₁` of a planar curve `γ`. -/
@[expose]
noncomputable def yCoord (γ : SimpleClosedC1Curve 2) (s : ℝ) : ℝ :=
  γ.curve s 1

/-- Function-level definitional unfolding of `yCoord`. -/
lemma yCoord_def (γ : SimpleClosedC1Curve 2) :
    yCoord γ = fun s ↦ γ.curve s 1 :=
  rfl

@[simp, grind =]
lemma yCoord_apply (γ : SimpleClosedC1Curve 2) (s : ℝ) :
    yCoord γ s = γ.curve s 1 :=
  rfl

/-- First coordinate of `γ` reparametrized over `[0, 2π]` via `θ ↦ xCoord γ (L θ / (2π))`. -/
@[expose]
noncomputable def fParm (γ : SimpleClosedC1Curve 2) (θ : ℝ) : ℝ :=
  xCoord γ (γ.length * θ / (2 * Real.pi))

/-- Definitional unfolding of `fParm`. -/
lemma fParm_def (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    fParm γ θ = xCoord γ (γ.length * θ / (2 * Real.pi)) :=
  rfl

/-- Second coordinate of `γ` reparametrized over `[0, 2π]` via `θ ↦ yCoord γ (L θ / (2π))`. -/
@[expose]
noncomputable def gParm (γ : SimpleClosedC1Curve 2) (θ : ℝ) : ℝ :=
  yCoord γ (γ.length * θ / (2 * Real.pi))

/-- Definitional unfolding of `gParm`. -/
lemma gParm_def (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    gParm γ θ = yCoord γ (γ.length * θ / (2 * Real.pi)) :=
  rfl

private lemma coord_reparam_periodic (γ : SimpleClosedC1Curve 2) (i : Fin 2) :
    Function.Periodic (fun θ ↦ γ.curve (γ.length * θ / (2 * Real.pi)) i) (2 * Real.pi) := by
  intro θ
  have h : γ.length * (θ + 2 * Real.pi) / (2 * Real.pi) =
      γ.length * θ / (2 * Real.pi) + γ.length := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  dsimp only
  rw [h, γ.periodic]

/-- The reparametrized first coordinate `fParm γ` is `2π`-periodic. -/
lemma fParm_periodic (γ : SimpleClosedC1Curve 2) :
    Function.Periodic (fParm γ) (2 * Real.pi) :=
  coord_reparam_periodic γ 0

/-- The reparametrized second coordinate `gParm γ` is `2π`-periodic. -/
lemma gParm_periodic (γ : SimpleClosedC1Curve 2) :
    Function.Periodic (gParm γ) (2 * Real.pi) :=
  coord_reparam_periodic γ 1

/-! ### Derivatives of Planar and Reparametrized Coordinates -/

private lemma hasDerivAt_coord {n : ℕ} (γ : SimpleClosedC1Curve n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ γ.curve s i) (deriv γ.curve t i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_curve γ t)

private lemma hasDerivAt_reparamScale (L θ : ℝ) :
    HasDerivAt (fun t ↦ L * t / (2 * Real.pi)) (L / (2 * Real.pi)) θ := by
  convert (hasDerivAt_id' θ).mul_const (L / (2 * Real.pi)) using 1
  · ext t; ring
  · ring

private lemma hasDerivAt_coord_reparam (γ : SimpleClosedC1Curve 2) (i : Fin 2) (θ : ℝ) :
    HasDerivAt (fun t ↦ γ.curve (γ.length * t / (2 * Real.pi)) i)
      (deriv γ.curve (γ.length * θ / (2 * Real.pi)) i * (γ.length / (2 * Real.pi))) θ := by
  change HasDerivAt
    ((fun s ↦ γ.curve s i) ∘ fun t ↦ γ.length * t / (2 * Real.pi))
    (deriv γ.curve (γ.length * θ / (2 * Real.pi)) i * (γ.length / (2 * Real.pi))) θ
  exact (hasDerivAt_coord γ i (γ.length * θ / (2 * Real.pi))).comp θ
    (hasDerivAt_reparamScale γ.length θ)

private lemma continuous_coord_reparam (γ : SimpleClosedC1Curve 2) (i : Fin 2) :
    Continuous (fun θ ↦ γ.curve (γ.length * θ / (2 * Real.pi)) i) :=
  (PiLp.continuous_apply 2 _ i).comp
    (γ.continuous.comp ((continuous_const.mul continuous_id).div_const (2 * Real.pi)))

private lemma continuous_deriv_coord_reparam (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) (i : Fin 2) :
    Continuous (deriv (fun θ ↦ γ.curve (γ.length * θ / (2 * Real.pi)) i)) := by
  have hfun : deriv (fun θ ↦ γ.curve (γ.length * θ / (2 * Real.pi)) i) =
      fun θ ↦ deriv γ.curve (γ.length * θ / (2 * Real.pi)) i * (γ.length / (2 * Real.pi)) :=
    funext fun θ ↦ (hasDerivAt_coord_reparam γ i θ).deriv
  rw [hfun]
  exact ((PiLp.continuous_apply 2 _ i).comp
    (hdc.comp ((continuous_const.mul continuous_id).div_const (2 * Real.pi)))).mul
    continuous_const

/-- Pointwise derivative of `xCoord γ` as the `0`-th component of `deriv γ.curve`. -/
lemma hasDerivAt_xCoord (γ : SimpleClosedC1Curve 2) (t : ℝ) :
    HasDerivAt (xCoord γ) (deriv γ.curve t 0) t :=
  hasDerivAt_coord γ 0 t

/-- Pointwise derivative of `yCoord γ` as the `1`-st component of `deriv γ.curve`. -/
lemma hasDerivAt_yCoord (γ : SimpleClosedC1Curve 2) (t : ℝ) :
    HasDerivAt (yCoord γ) (deriv γ.curve t 1) t :=
  hasDerivAt_coord γ 1 t

/-- The derivative of `xCoord γ` at `t` equals `deriv γ.curve t 0`. -/
lemma deriv_xCoord (γ : SimpleClosedC1Curve 2) (t : ℝ) :
    deriv (xCoord γ) t = deriv γ.curve t 0 :=
  (hasDerivAt_xCoord γ t).deriv

/-- The derivative of `yCoord γ` at `t` equals `deriv γ.curve t 1`. -/
lemma deriv_yCoord (γ : SimpleClosedC1Curve 2) (t : ℝ) :
    deriv (yCoord γ) t = deriv γ.curve t 1 :=
  (hasDerivAt_yCoord γ t).deriv

/-- Global continuity of the reparametrized first coordinate `fParm γ`. -/
lemma continuous_fParm (γ : SimpleClosedC1Curve 2) :
    Continuous (fParm γ) :=
  continuous_coord_reparam γ 0

/-- Global continuity of the reparametrized second coordinate `gParm γ`. -/
lemma continuous_gParm (γ : SimpleClosedC1Curve 2) :
    Continuous (gParm γ) :=
  continuous_coord_reparam γ 1

/-- Global differentiability of `fParm γ` over `ℝ`. -/
lemma differentiable_fParm (γ : SimpleClosedC1Curve 2) :
    Differentiable ℝ (fParm γ) :=
  fun θ ↦ (hasDerivAt_coord_reparam γ 0 θ).differentiableAt

/-- Global differentiability of `gParm γ` over `ℝ`. -/
lemma differentiable_gParm (γ : SimpleClosedC1Curve 2) :
    Differentiable ℝ (gParm γ) :=
  fun θ ↦ (hasDerivAt_coord_reparam γ 1 θ).differentiableAt

/-- Chain-rule formula for the derivative of `fParm γ` at `θ`. -/
lemma fParm_deriv (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    deriv (fParm γ) θ =
      deriv (xCoord γ) (γ.length * θ / (2 * Real.pi)) * (γ.length / (2 * Real.pi)) := by
  rw [deriv_xCoord]
  exact (hasDerivAt_coord_reparam γ 0 θ).deriv

/-- Chain-rule formula for the derivative of `gParm γ` at `θ`. -/
lemma gParm_deriv (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    deriv (gParm γ) θ =
      deriv (yCoord γ) (γ.length * θ / (2 * Real.pi)) * (γ.length / (2 * Real.pi)) := by
  rw [deriv_yCoord]
  exact (hasDerivAt_coord_reparam γ 1 θ).deriv

/-- Continuity of `deriv (fParm γ)` whenever `deriv γ.curve` is continuous. -/
lemma continuous_deriv_fParm (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) : Continuous (deriv (fParm γ)) :=
  continuous_deriv_coord_reparam γ hdc 0

/-- Continuity of `deriv (gParm γ)` whenever `deriv γ.curve` is continuous. -/
lemma continuous_deriv_gParm (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) : Continuous (deriv (gParm γ)) :=
  continuous_deriv_coord_reparam γ hdc 1

/-! ### The Arc-Length Constraint -/

/-- Sum of squares of `deriv (fParm γ)` and `deriv (gParm γ)` factored via the chain rule. -/
lemma fParm_gParm_deriv_sq_sum (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    deriv (fParm γ) θ ^ 2 + deriv (gParm γ) θ ^ 2 =
      (deriv (xCoord γ) (γ.length * θ / (2 * Real.pi)) ^ 2 +
        deriv (yCoord γ) (γ.length * θ / (2 * Real.pi)) ^ 2) *
        (γ.length / (2 * Real.pi)) ^ 2 := by
  rw [fParm_deriv, gParm_deriv]
  ring

/-- Under unit-speed parametrization, the squared coordinate derivatives of `γ` sum to `1` at
every reparametrized point `γ.length * θ / (2π)`. -/
lemma due_to_arc_length_parametrization (γ : SimpleClosedC1Curve 2)
    (h : IsArcLengthParametrized γ) (θ : ℝ) :
    deriv (xCoord γ) (γ.length * θ / (2 * Real.pi)) ^ 2 +
      deriv (yCoord γ) (γ.length * θ / (2 * Real.pi)) ^ 2 = 1 := by
  set t := γ.length * θ / (2 * Real.pi)
  rw [deriv_xCoord, deriv_yCoord]
  have hsq : deriv γ.curve t 0 ^ 2 + deriv γ.curve t 1 ^ 2 = ‖deriv γ.curve t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hsq, (isArcLengthParametrized_iff γ).mp h t, one_pow]

/-- Under unit-speed parametrization, the reparametrized velocity components satisfy
`deriv (fParm γ) θ ^ 2 + deriv (gParm γ) θ ^ 2 = (γ.length / (2π)) ^ 2` for all `θ`. -/
lemma fParm_gParm_deriv_eq_sum_const (γ : SimpleClosedC1Curve 2)
    (h : IsArcLengthParametrized γ) (θ : ℝ) :
    deriv (fParm γ) θ ^ 2 + deriv (gParm γ) θ ^ 2 =
      (γ.length / (2 * Real.pi)) ^ 2 := by
  rw [fParm_gParm_deriv_sq_sum, due_to_arc_length_parametrization γ h, one_mul]

/-! ### Shoelace Area Formula, Reparametrization, Integration by Parts, and AM–GM -/

/-- Signed area functional of a planar curve `γ` over `[a, b]` given by the shoelace integral
`(1 / 2) * ∫ t in a..b, (x(t) y'(t) - y(t) x'(t))`. -/
@[expose]
noncomputable def area (γ : SimpleClosedC1Curve 2) (a b : ℝ) : ℝ :=
  (1 / 2) * ∫ t in a..b,
    (γ.curve t 0 * deriv γ.curve t 1 - γ.curve t 1 * deriv γ.curve t 0)

/-- Definitional unfolding of `area`. -/
lemma area_def (γ : SimpleClosedC1Curve 2) (a b : ℝ) :
    area γ a b =
      (1 / 2) * ∫ t in a..b,
        (γ.curve t 0 * deriv γ.curve t 1 - γ.curve t 1 * deriv γ.curve t 0) :=
  rfl

/-- Change-of-variables formula expressing `area γ 0 γ.length` over `[0, 2π]` in terms of the
reparametrized coordinates `fParm γ` and `gParm γ`. -/
lemma area_parametrized (γ : SimpleClosedC1Curve 2) :
    area γ 0 γ.length =
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (fParm γ θ * deriv (gParm γ) θ - gParm γ θ * deriv (fParm γ) θ) := by
  set c : ℝ := γ.length / (2 * Real.pi)
  let F : ℝ → ℝ := fun t ↦ γ.curve t 0 * deriv γ.curve t 1 - γ.curve t 1 * deriv γ.curve t 0
  have hpoint : ∀ θ : ℝ,
      fParm γ θ * deriv (gParm γ) θ - gParm γ θ * deriv (fParm γ) θ = c • F (c * θ) := by
    intro θ
    have hmul : γ.length * θ / (2 * Real.pi) = c * θ := div_mul_eq_mul_div₀ _ _ _ |>.symm
    rw [fParm_def, gParm_def, fParm_deriv, gParm_deriv, xCoord_apply, yCoord_apply,
      deriv_xCoord, deriv_yCoord, hmul]
    simp only [F, c, smul_eq_mul]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left]
  have hc0 : c * 0 = 0 := mul_zero c
  have hc2pi : c * (2 * Real.pi) = γ.length := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp [c]
    field_simp
  rw [hc0, hc2pi, area_def]

/-- Integration-by-parts identity for the `2π`-periodic coordinate functions `fParm γ` and
`gParm γ` over `[0, 2π]` when `deriv γ.curve` is continuous. -/
lemma ibp_to_fParm_gParm (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ * deriv (gParm γ) θ =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), gParm γ θ * deriv (fParm γ) θ := by
  have hf : Continuous (fParm γ) := continuous_fParm γ
  have hg : Continuous (gParm γ) := continuous_gParm γ
  have hdf : Continuous (deriv (fParm γ)) := continuous_deriv_fParm γ hdc
  have hdg : Continuous (deriv (gParm γ)) := continuous_deriv_gParm γ hdc
  have hprod : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ fParm γ t * gParm γ t)
        (gParm γ θ * deriv (fParm γ) θ + fParm γ θ * deriv (gParm γ) θ) θ := by
    intro θ _
    convert ((differentiable_fParm γ θ).hasDerivAt).mul
      ((differentiable_gParm γ θ).hasDerivAt) using 2
    ring
  have hint1 : IntervalIntegrable (fun θ ↦ gParm γ θ * deriv (fParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) := (hg.mul hdf).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ fParm γ θ * deriv (gParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) := (hf.mul hdg).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
  have hper_f : fParm γ (2 * Real.pi) = fParm γ 0 := by
    simpa only [zero_add] using fParm_periodic γ 0
  have hper_g : gParm γ (2 * Real.pi) = gParm γ 0 := by
    simpa only [zero_add] using gParm_periodic γ 0
  rw [hper_f, hper_g, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- Simplified formula `area γ 0 γ.length = ∫ θ in 0..(2π), fParm γ θ * deriv (gParm γ) θ`
obtained by combining the reparametrized shoelace integral with integration by parts. -/
lemma area_simplified (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    area γ 0 γ.length =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fParm γ θ * deriv (gParm γ) θ := by
  have hint1 : IntervalIntegrable (fun θ ↦ fParm γ θ * deriv (gParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_fParm γ).mul (continuous_deriv_gParm γ hdc)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ gParm γ θ * deriv (fParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_gParm γ).mul (continuous_deriv_fParm γ hdc)).intervalIntegrable _ _
  rw [area_parametrized γ, intervalIntegral.integral_sub hint1 hint2]
  linarith [ibp_to_fParm_gParm γ hdc]

/-- Pointwise arithmetic-mean–geometric-mean inequality bounding `2 * fParm γ θ * deriv (gParm γ) θ`
by `(fParm γ θ) ^ 2 + (deriv (gParm γ) θ) ^ 2`. -/
lemma fParm_gParm_ineq (γ : SimpleClosedC1Curve 2) (θ : ℝ) :
    2 * fParm γ θ * deriv (gParm γ) θ ≤
      (fParm γ θ) ^ 2 + (deriv (gParm γ) θ) ^ 2 := by
  nlinarith [sq_nonneg (fParm γ θ - deriv (gParm γ) θ)]

/-- Integral upper bound `area γ 0 γ.length ≤ (1 / 2) * ∫ t in 0..(2π), (f(t)² + g'(t)²)`
for a simple closed planar curve with continuous derivative. -/
lemma area_inequality (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    area γ 0 γ.length ≤
      (1 / 2) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((fParm γ t) ^ 2 + (deriv (gParm γ) t) ^ 2) := by
  rw [area_simplified γ hdc]
  have hpw : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      fParm γ t * deriv (gParm γ) t ≤
        (1 / 2) * ((fParm γ t) ^ 2 + (deriv (gParm γ) t) ^ 2) :=
    fun t _ ↦ by linarith [fParm_gParm_ineq γ t]
  have hint_l : IntervalIntegrable (fun t ↦ fParm γ t * deriv (gParm γ) t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_fParm γ).mul (continuous_deriv_gParm γ hdc)).intervalIntegrable _ _
  have hint_r : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * ((fParm γ t) ^ 2 + (deriv (gParm γ) t) ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (((continuous_fParm γ).pow 2).add
        ((continuous_deriv_gParm γ hdc).pow 2))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by positivity) hint_l hint_r hpw
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-! ### Translation of Simple Closed Curves -/

/-- Rigid translation of a simple closed `C¹` curve `γ` in `ℝⁿ` by a vector `v`. -/
@[expose]
def translateCurve {n : ℕ} (γ : SimpleClosedC1Curve n)
    (v : EuclideanSpace ℝ (Fin n)) : SimpleClosedC1Curve n where
  curve t := γ.curve t + v
  length := γ.length
  length_pos := by exact γ.length_pos
  continuous := by exact γ.continuous.add continuous_const
  has_deriv t := by
    obtain ⟨f, hf⟩ := γ.has_deriv t
    exact ⟨f, hf.add_const v⟩
  closed := by rw [γ.closed]
  periodic t := by rw [γ.periodic]
  simple t s ht hs hts := by exact γ.simple t s ht hs (add_right_cancel hts)

@[simp, grind =]
lemma translateCurve_length {n : ℕ} (γ : SimpleClosedC1Curve n)
    (v : EuclideanSpace ℝ (Fin n)) :
    (translateCurve γ v).length = γ.length :=
  rfl

@[simp, grind =]
lemma translateCurve_curve_apply {n : ℕ} (γ : SimpleClosedC1Curve n)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (translateCurve γ v).curve t = γ.curve t + v :=
  rfl

@[simp, grind =]
lemma deriv_translateCurve_curve {n : ℕ} (γ : SimpleClosedC1Curve n)
    (v : EuclideanSpace ℝ (Fin n)) :
    deriv (translateCurve γ v).curve = deriv γ.curve := by
  ext t i
  exact congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
    (((hasDerivAt_curve γ t).add_const v).deriv)

/-- Unit-speed parametrization is invariant under rigid translation. -/
@[simp high, grind =]
lemma isArcLengthParametrized_translateCurve {n : ℕ} (γ : SimpleClosedC1Curve n)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsArcLengthParametrized (translateCurve γ v) ↔ IsArcLengthParametrized γ := by
  simp only [isArcLengthParametrized_iff, deriv_translateCurve_curve]

/-- Reparametrized first coordinate of a translated planar curve. -/
lemma fParm_translateCurve (γ : SimpleClosedC1Curve 2)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    fParm (translateCurve γ v) θ = fParm γ θ + v 0 :=
  rfl

/-- Reparametrized second coordinate of a translated planar curve. -/
lemma gParm_translateCurve (γ : SimpleClosedC1Curve 2)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    gParm (translateCurve γ v) θ = gParm γ θ + v 1 :=
  rfl

/-- Translation leaves `deriv (fParm γ)` unchanged. -/
lemma deriv_fParm_translateCurve (γ : SimpleClosedC1Curve 2)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    deriv (fParm (translateCurve γ v)) θ = deriv (fParm γ) θ := by
  have heq : fParm (translateCurve γ v) = fun t ↦ fParm γ t + v 0 :=
    funext (fParm_translateCurve γ v)
  rw [heq, deriv_add_const]

/-- Translation leaves `deriv (gParm γ)` unchanged. -/
lemma deriv_gParm_translateCurve (γ : SimpleClosedC1Curve 2)
    (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    deriv (gParm (translateCurve γ v)) θ = deriv (gParm γ) θ := by
  have heq : gParm (translateCurve γ v) = fun t ↦ gParm γ t + v 1 :=
    funext (gParm_translateCurve γ v)
  rw [heq, deriv_add_const]

/-- The shoelace enclosed area over `[0, length]` is invariant under rigid translation when
`deriv γ.curve` is continuous. -/
lemma area_translateCurve (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) (v : EuclideanSpace ℝ (Fin 2)) :
    area (translateCurve γ v) 0 (translateCurve γ v).length = area γ 0 γ.length := by
  have hdc' : Continuous (deriv (translateCurve γ v).curve) := by
    simpa only [deriv_translateCurve_curve] using hdc
  rw [area_simplified (translateCurve γ v) hdc', area_simplified γ hdc]
  have hpoint : ∀ θ : ℝ,
      fParm (translateCurve γ v) θ * deriv (gParm (translateCurve γ v)) θ =
        fParm γ θ * deriv (gParm γ) θ + v 0 * deriv (gParm γ) θ := by
    intro θ
    rw [fParm_translateCurve, deriv_gParm_translateCurve, add_mul]
  simp_rw [hpoint]
  have hdg : Continuous (deriv (gParm γ)) := continuous_deriv_gParm γ hdc
  have hint1 : IntervalIntegrable (fun θ ↦ fParm γ θ * deriv (gParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_fParm γ).mul hdg).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ v 0 * deriv (gParm γ) θ)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hdg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hg_ftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (gParm γ) θ =
      gParm γ (2 * Real.pi) - gParm γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (differentiable_gParm γ θ).hasDerivAt)
      (hdg.intervalIntegrable _ _)
  have hper : gParm γ (2 * Real.pi) = gParm γ 0 := by
    simpa only [zero_add] using gParm_periodic γ 0
  rw [hg_ftc, hper, sub_self, mul_zero, add_zero]

/-! ### Canonical Unit-Speed Circle Instantiation -/

private noncomputable def circleVel (r : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin (t / r), Real.cos (t / r)]

private lemma hasDerivAt_circleMap (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ c + WithLp.toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)])
      (circleVel r t) t := by
  have h0 : HasDerivAt (fun s ↦ r * Real.cos (s / r)) (-Real.sin (t / r)) t := by
    convert (((hasDerivAt_id' t).div_const r).cos).const_mul r using 2
    field_simp
  have h1 : HasDerivAt (fun s ↦ r * Real.sin (s / r)) (Real.cos (t / r)) t := by
    convert (((hasDerivAt_id' t).div_const r).sin).const_mul r using 2
    field_simp
  have hpi : HasDerivAt (fun s ↦ ![r * Real.cos (s / r), r * Real.sin (s / r)])
      ![-Real.sin (t / r), Real.cos (t / r)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hlp : HasDerivAt
      (fun s ↦ WithLp.toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)])
      (circleVel r t) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  exact hlp.const_add c

private lemma circleMap_injOn_Ico (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    Set.InjOn
      (fun s ↦ c + WithLp.toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)])
      (Set.Ico 0 (2 * Real.pi * r)) := by
  intro t ht s hs hts
  have hne : r ≠ 0 := hr.ne'
  have heq : WithLp.toLp 2 ![r * Real.cos (t / r), r * Real.sin (t / r)] =
      WithLp.toLp 2 ![r * Real.cos (s / r), r * Real.sin (s / r)] :=
    add_left_cancel hts
  have hcos : Real.cos (t / r) = Real.cos (s / r) := by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    exact mul_left_cancel₀ hne (by simpa using h0)
  have hsin : Real.sin (t / r) = Real.sin (s / r) := by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
    exact mul_left_cancel₀ hne (by simpa using h1)
  have hcos_sub : Real.cos (t / r - s / r) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    linear_combination Real.cos_sq_add_sin_sq (s / r)
  have ht0 : 0 ≤ t / r := div_nonneg ht.1 hr.le
  have ht1 : t / r < 2 * Real.pi := (div_lt_iff₀ hr).mpr ht.2
  have hs0 : 0 ≤ s / r := div_nonneg hs.1 hr.le
  have hs1 : s / r < 2 * Real.pi := (div_lt_iff₀ hr).mpr hs.2
  have hsub_eq : t / r - s / r = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos_sub
  have hdiv_eq : t / r = s / r := sub_eq_zero.mp hsub_eq
  exact (div_left_inj₀ hne).mp hdiv_eq

/-- The canonical counterclockwise arc-length-parametrized circle of center `c` and radius `r > 0`
in `ℝ²`, given by `t ↦ c + (r cos(t / r), r sin(t / r))` over `[0, 2πr]`. -/
@[expose]
noncomputable def circleCurve (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r) : SimpleClosedC1Curve 2 where
  curve t := c + WithLp.toLp 2 ![r * Real.cos (t / r), r * Real.sin (t / r)]
  length := 2 * Real.pi * r
  length_pos := by positivity
  continuous := by
    refine continuous_const.add ?_
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const r))
    · exact continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const r))
  has_deriv t := by exact ⟨circleVel r t, hasDerivAt_circleMap c hr.ne' t⟩
  closed := by
    have hdiv : 2 * Real.pi * r / r = 2 * Real.pi := mul_div_cancel_right₀ _ hr.ne'
    simp [hdiv, Real.cos_two_pi, Real.sin_two_pi]
  periodic t := by
    have hdiv : (t + 2 * Real.pi * r) / r = t / r + 2 * Real.pi := by
      have hne : r ≠ 0 := hr.ne'
      field_simp
    simp [hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simple t s ht hs hts := by
    exact circleMap_injOn_Ico c hr (Set.Ioo_subset_Ico_self ht) (Set.Ioo_subset_Ico_self hs) hts

@[simp, grind =]
lemma circleCurve_length (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    (circleCurve c r hr).length = 2 * Real.pi * r :=
  rfl

/-- Explicit coordinate formula for `circleCurve c r hr` at parameter `t`. -/
lemma circleCurve_curve_apply (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (circleCurve c r hr).curve t =
      c + WithLp.toLp 2 ![r * Real.cos (t / r), r * Real.sin (t / r)] :=
  rfl

private lemma deriv_circleCurve_curve_apply (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r) (t : ℝ) :
    deriv (circleCurve c r hr).curve t = circleVel r t :=
  (hasDerivAt_circleMap c hr.ne' t).deriv

/-- The velocity map `deriv (circleCurve c r hr).curve` is globally continuous on `ℝ`. -/
lemma circleCurve_continuous_deriv (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    Continuous (deriv (circleCurve c r hr).curve) := by
  have heq : deriv (circleCurve c r hr).curve = circleVel r :=
    funext (deriv_circleCurve_curve_apply c r hr)
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (Real.continuous_sin.comp (continuous_id.div_const r)).neg
  · exact Real.continuous_cos.comp (continuous_id.div_const r)

/-- The canonical circle parametrization `circleCurve c r hr` has unit speed everywhere. -/
lemma circleCurve_isArcLengthParametrized (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    IsArcLengthParametrized (circleCurve c r hr) := by
  rw [isArcLengthParametrized_iff]
  intro t
  rw [deriv_circleCurve_curve_apply]
  have hsq : ‖circleVel r t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [circleVel]
    rw [neg_sq, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (circleVel r t)]

/-- The perimeter of `circleCurve c r hr` is `2πr`. -/
lemma circleCurve_perimeter (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    perimeter (circleCurve c r hr) = 2 * Real.pi * r := by
  rw [perimeter_eq_length _ (circleCurve_isArcLengthParametrized c r hr), circleCurve_length]

/-- The shoelace enclosed area of `circleCurve c r hr` over one period `[0, 2πr]` is `πr²`. -/
lemma circleCurve_area (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    area (circleCurve c r hr) 0 (circleCurve c r hr).length = Real.pi * r ^ 2 := by
  have htrans : circleCurve c r hr = translateCurve (circleCurve 0 r hr) c := by
    ext t i
    · simp [circleCurve_curve_apply, add_comm]
    · rfl
  rw [htrans, area_translateCurve (circleCurve 0 r hr) (circleCurve_continuous_deriv 0 r hr) c,
    area_def, circleCurve_length]
  have hint : ∀ t : ℝ,
      (circleCurve 0 r hr).curve t 0 * deriv (circleCurve 0 r hr).curve t 1 -
        (circleCurve 0 r hr).curve t 1 * deriv (circleCurve 0 r hr).curve t 0 = r := by
    intro t
    rw [circleCurve_curve_apply, deriv_circleCurve_curve_apply]
    dsimp [circleVel]
    have htrig := Real.cos_sq_add_sin_sq (t / r)
    linear_combination r * htrig
  simp_rw [hint]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The image of `circleCurve c r hr` is the Euclidean circle `Metric.sphere c r`. -/
lemma circleCurve_range (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    Set.range (circleCurve c r hr).curve = Metric.sphere c r := by
  ext p
  simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [circleCurve_curve_apply, add_sub_cancel_left]
    set w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![r * Real.cos (t / r), r * Real.sin (t / r)]
    have hsq : ‖w‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      dsimp [w]
      have htrig := Real.cos_sq_add_sin_sq (t / r)
      linear_combination r ^ 2 * htrig
    nlinarith [norm_nonneg w, hr]
  · intro hp
    set v : EuclideanSpace ℝ (Fin 2) := p - c
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = r ^ 2 := by
      have hnorm := EuclideanSpace.real_norm_sq_eq v
      rw [Fin.sum_univ_two, hp] at hnorm
      exact hnorm.symm
    let z : ℂ := ⟨v 0, v 1⟩
    have hz_norm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk]
      have hsq : v 0 * v 0 + v 1 * v 1 = r ^ 2 := by linear_combination hv_sq
      rw [hsq, Real.sqrt_sq hr.le]
    refine ⟨r * Complex.arg z, ?_⟩
    have hdiv : r * Complex.arg z / r = Complex.arg z := mul_div_cancel_left₀ _ hr.ne'
    have hcos : r * Real.cos (Complex.arg z) = v 0 := by
      simpa only [hz_norm] using Complex.norm_mul_cos_arg z
    have hsin : r * Real.sin (Complex.arg z) = v 1 := by
      simpa only [hz_norm] using Complex.norm_mul_sin_arg z
    ext i
    fin_cases i
    · simp [circleCurve_curve_apply, hdiv, hcos, v]
    · simp [circleCurve_curve_apply, hdiv, hsin, v]

/-- The circle parametrization `circleCurve c r hr` is injective on `[0, 2πr)`. -/
lemma circleCurve_injOn_Ico (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    Set.InjOn (circleCurve c r hr).curve (Set.Ico 0 (circleCurve c r hr).length) :=
  circleMap_injOn_Ico c hr

end Papers.arxiv_2603_14663

end
