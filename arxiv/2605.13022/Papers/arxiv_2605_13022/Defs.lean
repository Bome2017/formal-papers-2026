module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic

/-!
# Definitions and Algebraic Elimination Polynomials for Cylindrical Curves

This module defines the circular cylinder, Frenet direction cosines, fundamental angle function
$\psi = \sin^2 \alpha$, the eighth-degree polynomial $\mathcal{P}(\psi)$ (`cylindricalPoly`),
its differential elimination polynomial `cylindricalDiffPoly`, the resultant ODE
$\mathcal{E}(\rho, \kappa, \kappa', \kappa'', \tau, \tau') = 0$ (`cylindricalElimODE`), the
first-order ODE forms for $\psi$, and the classical spherical curve invariant for space curves in
`EuclideanSpace ℝ (Fin 3)` (`ℝ³`), built on
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and
`Mathlib.RingTheory.Polynomial.Resultant.Basic`.

## Main declarations

- `Papers.«arxiv-2605.13022».circularCylinder`, `Papers.«arxiv-2605.13022».circularCylinderAt`:
  circular cylinder of radius $\rho$ and unit axis $\mathbf{a}$ (through the origin or $p_0$).
- `Papers.«arxiv-2605.13022».cosAlpha`, `Papers.«arxiv-2605.13022».cosBeta`,
  `Papers.«arxiv-2605.13022».cosGamma`, `Papers.«arxiv-2605.13022».fundamentalPsi`:
  Frenet direction cosines of $\mathbf{a}$ and
  $\psi(s) = 1 - \langle \mathbf{t}(s), \mathbf{a} \rangle^2$.
- `Papers.«arxiv-2605.13022».cylindricalPoly`,
  `Papers.«arxiv-2605.13022».cylindricalDiffPoly`,
  `Papers.«arxiv-2605.13022».cylindricalElimODE`:
  degree-$8$ compatibility polynomial $\mathcal{P}$, degree-$16$ differential polynomial, and
  Sylvester resultant ODE $\mathcal{E} = 0$.
- `Papers.«arxiv-2605.13022».cylindricalPsiSqODE`,
  `Papers.«arxiv-2605.13022».cylindricalPsiSignODE`: algebraic and signed $\pm\sqrt{\cdot}$
  first-order ODE relations for $\psi$.
- `Papers.«arxiv-2605.13022».sphericalInvariant`: classical spherical invariant
  $\kappa^{-2} + (\kappa' / (\kappa^2 \tau))^2$.

## Source correspondence

- `\eqref{eq00}` (`cylindrical-curve-revised.tex:132`):
  `Papers.«arxiv-2605.13022».circularCylinder`, `Papers.«arxiv-2605.13022».circularCylinderAt`
- `\eqref{eqa}` (`cylindrical-curve-revised.tex:149`):
  `Papers.«arxiv-2605.13022».cosAlpha`, `Papers.«arxiv-2605.13022».cosBeta`,
  `Papers.«arxiv-2605.13022».cosGamma`
- `Definition` `\label{def}` / `\eqref{def}` (`cylindrical-curve-revised.tex:245-250`):
  `Papers.«arxiv-2605.13022».fundamentalPsi`
- `\eqref{eq5}`, `\eqref{p1}` (`cylindrical-curve-revised.tex:255-261`):
  `Papers.«arxiv-2605.13022».cylindricalPsiSqODE`,
  `Papers.«arxiv-2605.13022».cylindricalPsiSignODE`
- `\eqref{eq7}`, `\eqref{e1}` (`cylindrical-curve-revised.tex:298-318`):
  `Papers.«arxiv-2605.13022».cylindricalPoly`,
  `Papers.«arxiv-2605.13022».cylindricalDiffPoly`,
  `Papers.«arxiv-2605.13022».cylindricalElimODE`
- `\eqref{es}` (`cylindrical-curve-revised.tex:90`):
  `Papers.«arxiv-2605.13022».sphericalInvariant`
-/

public section

open InnerProductGeometry Polynomial
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Circular Cylinders and Frenet Frame Components -/

/-- The circular cylinder $\mathcal{C} = \{\mathbf{x} \in \mathbb{R}^3 \mid
\|\mathbf{x}\|^2 - \langle \mathbf{x}, \mathbf{a} \rangle^2 = \rho^2\}$ of radius $\rho$
around the line through the origin in direction $\mathbf{a}$. -/
def circularCylinder (a : ℝ³) (ρ : ℝ) : Set ℝ³ :=
  {x : ℝ³ | ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2 = ρ ^ 2}

/-- Definitional unfolding of `circularCylinder`. -/
lemma circularCylinder_def (a : ℝ³) (ρ : ℝ) :
    circularCylinder a ρ = {x : ℝ³ | ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2 = ρ ^ 2} := by
  rfl

/-- Membership characterization for `circularCylinder`. -/
@[simp, grind =]
lemma mem_circularCylinder_iff {a x : ℝ³} {ρ : ℝ} :
    x ∈ circularCylinder a ρ ↔ ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2 = ρ ^ 2 := by
  rfl

/-- The circular cylinder of radius $\rho$ with axis passing through $p_0 \in \mathbb{R}^3$ in
direction $\mathbf{a}$. -/
def circularCylinderAt (p₀ a : ℝ³) (ρ : ℝ) : Set ℝ³ :=
  {x : ℝ³ | ‖x - p₀‖ ^ 2 - ⟪x - p₀, a⟫ ^ 2 = ρ ^ 2}

/-- Definitional unfolding of `circularCylinderAt`. -/
lemma circularCylinderAt_def (p₀ a : ℝ³) (ρ : ℝ) :
    circularCylinderAt p₀ a ρ = {x : ℝ³ | ‖x - p₀‖ ^ 2 - ⟪x - p₀, a⟫ ^ 2 = ρ ^ 2} := by
  rfl

/-- Membership characterization for `circularCylinderAt`. -/
@[simp, grind =]
lemma mem_circularCylinderAt_iff {p₀ a x : ℝ³} {ρ : ℝ} :
    x ∈ circularCylinderAt p₀ a ρ ↔ ‖x - p₀‖ ^ 2 - ⟪x - p₀, a⟫ ^ 2 = ρ ^ 2 := by
  rfl

/-- A cylinder centered at the origin coincides with `circularCylinder`. -/
@[simp]
lemma circularCylinderAt_zero (a : ℝ³) (ρ : ℝ) :
    circularCylinderAt 0 a ρ = circularCylinder a ρ := by
  ext x; simp

/-- A point lies on `circularCylinderAt p₀ a ρ` iff its translate lies on `circularCylinder`. -/
lemma sub_mem_circularCylinder_iff {p₀ a x : ℝ³} {ρ : ℝ} :
    x - p₀ ∈ circularCylinder a ρ ↔ x ∈ circularCylinderAt p₀ a ρ := by
  rfl

/-- Shifting the axis point along the axis preserves `circularCylinderAt`. -/
lemma circularCylinderAt_add_smul {p₀ a : ℝ³} (ha : ‖a‖ = 1) (c ρ : ℝ) :
    circularCylinderAt (p₀ + c • a) a ρ = circularCylinderAt p₀ a ρ := by
  ext x
  simp only [mem_circularCylinderAt_iff]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hnorm : ‖x - (p₀ + c • a)‖ ^ 2 = ‖x - p₀ - c • a‖ ^ 2 := by
    rw [sub_add_eq_sub_sub]
  have hin : ⟪x - (p₀ + c • a), a⟫ = ⟪x - p₀, a⟫ - c := by
    rw [sub_add_eq_sub_sub, inner_sub_left, real_inner_smul_left, haa, mul_one]
  rw [hnorm, norm_sub_sq_real, hin, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs]
  simp only [real_inner_smul_right]
  ring_nf

/-- Direction cosine $\cos \alpha(s) = \langle \mathbf{t}(s), \mathbf{a} \rangle$ of the axis
$\mathbf{a}$ with respect to the unit tangent $\mathbf{t}(s)$. -/
noncomputable def cosAlpha (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  ⟪curveTangent r s, a⟫

/-- Definitional unfolding of `cosAlpha`. -/
lemma cosAlpha_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cosAlpha r a s = ⟪curveTangent r s, a⟫ := by
  rfl

/-- Direction cosine $\cos \beta(s) = \langle \mathbf{n}(s), \mathbf{a} \rangle$ of the axis
$\mathbf{a}$ with respect to the principal normal $\mathbf{n}(s)$. -/
noncomputable def cosBeta (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  ⟪principalNormal r s, a⟫

/-- Definitional unfolding of `cosBeta`. -/
lemma cosBeta_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cosBeta r a s = ⟪principalNormal r s, a⟫ := by
  rfl

/-- Direction cosine $\cos \gamma(s) = \langle \mathbf{b}(s), \mathbf{a} \rangle$ of the axis
$\mathbf{a}$ with respect to the binormal $\mathbf{b}(s)$. -/
noncomputable def cosGamma (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  ⟪curveBinormal r s, a⟫

/-- Definitional unfolding of `cosGamma`. -/
lemma cosGamma_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    cosGamma r a s = ⟪curveBinormal r s, a⟫ := by
  rfl

/-- The fundamental function $\psi(s) = \sin^2 \alpha(s) = 1 - \langle \mathbf{t}(s),
\mathbf{a} \rangle^2$ for a space curve `r` and axis vector `a`. -/
noncomputable def fundamentalPsi (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) : ℝ :=
  1 - (cosAlpha r a s) ^ 2

/-- Definitional unfolding of `fundamentalPsi`. -/
lemma fundamentalPsi_def (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    fundamentalPsi r a s = 1 - (cosAlpha r a s) ^ 2 := by
  rfl

/-- Evaluating `fundamentalPsi` in terms of `curveTangent`. -/
lemma fundamentalPsi_eq (r : ℝ → ℝ³) (a : ℝ³) (s : ℝ) :
    fundamentalPsi r a s = 1 - ⟪curveTangent r s, a⟫ ^ 2 := by
  rfl

/-- Rigid translation of `r` leaves `cosAlpha` unchanged. -/
lemma cosAlpha_sub_const {r : ℝ → ℝ³} {p₀ a : ℝ³} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    cosAlpha (fun t ↦ r t - p₀) a s = cosAlpha r a s := by
  have h := curveTangent_rigidMotion (LinearIsometry.id : ℝ³ →ₗᵢ[ℝ] ℝ³) (-p₀) hr
  simp only [LinearIsometry.id_apply, ← sub_eq_add_neg] at h
  rw [cosAlpha_def, cosAlpha_def, h]

/-- Rigid translation of `r` leaves `cosBeta` unchanged. -/
lemma cosBeta_sub_const {r : ℝ → ℝ³} {p₀ a : ℝ³} {s : ℝ} (hr : ContDiffAt ℝ 2 r s) :
    cosBeta (fun t ↦ r t - p₀) a s = cosBeta r a s := by
  have h := principalNormal_rigidMotion (LinearIsometry.id : ℝ³ →ₗᵢ[ℝ] ℝ³) (-p₀) hr
  simp only [LinearIsometry.id_apply, ← sub_eq_add_neg] at h
  rw [cosBeta_def, cosBeta_def, h]

/-- Rigid translation of `r` leaves `fundamentalPsi` unchanged. -/
lemma fundamentalPsi_sub_const {r : ℝ → ℝ³} {p₀ a : ℝ³} {s : ℝ} (hr : DifferentiableAt ℝ r s) :
    fundamentalPsi (fun t ↦ r t - p₀) a s = fundamentalPsi r a s := by
  rw [fundamentalPsi_def, fundamentalPsi_def, cosAlpha_sub_const hr]

/-! ### Degree-8 Compatibility Polynomial and Differential Elimination Resultant -/

/-- The eighth-degree compatibility polynomial $\mathcal{P}(\psi)$ in `X` parametrized by
$(\rho, \kappa, \kappa', \tau)$. -/
noncomputable def cylindricalPoly (ρ κ κ' τ : ℝ) : ℝ[X] :=
  C (4 * ρ ^ 4 * κ ^ 2 * τ ^ 2 * κ' ^ 2) * X ^ 2 * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) -
    (C (ρ ^ 2 * κ' ^ 2) * X ^ 2 +
      C (κ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) * (C (ρ ^ 2 * τ ^ 2) + 9 * X * (X - 1))) ^ 2

/-- Definitional unfolding of `cylindricalPoly`. -/
lemma cylindricalPoly_def (ρ κ κ' τ : ℝ) :
    cylindricalPoly ρ κ κ' τ =
      C (4 * ρ ^ 4 * κ ^ 2 * τ ^ 2 * κ' ^ 2) * X ^ 2 * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) -
        (C (ρ ^ 2 * κ' ^ 2) * X ^ 2 +
          C (κ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) *
            (C (ρ ^ 2 * τ ^ 2) + 9 * X * (X - 1))) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `cylindricalPoly`. -/
@[simp]
lemma eval_cylindricalPoly (ρ κ κ' τ ψ : ℝ) :
    (cylindricalPoly ρ κ κ' τ).eval ψ =
      4 * ρ ^ 4 * κ ^ 2 * τ ^ 2 * ψ ^ 2 * κ' ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) -
        (ρ ^ 2 * ψ ^ 2 * κ' ^ 2 +
          κ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) * (ρ ^ 2 * τ ^ 2 + 9 * ψ * (ψ - 1))) ^ 2 := by
  rw [cylindricalPoly_def]
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat, eval_one]
  ring

/-- Explicit coefficients $P_0, \dots, P_8$ of `cylindricalPoly ρ κ κ' τ`. -/
def cylindricalPolyCoeff (ρ κ κ' τ : ℝ) : ℕ → ℝ
  | 0 => -(κ ^ 8 * ρ ^ 8 * τ ^ 4)
  | 1 => 18 * κ ^ 8 * ρ ^ 6 * τ ^ 2
  | 2 => -(κ ^ 4 * ρ ^ 4 *
      (18 * κ ^ 4 * ρ ^ 2 * τ ^ 2 + 81 * κ ^ 4 - 2 * κ ^ 2 * ρ ^ 2 * τ ^ 4 -
        2 * κ' ^ 2 * ρ ^ 2 * τ ^ 2))
  | 3 => 18 * κ ^ 4 * ρ ^ 4 * (9 * κ ^ 4 - 2 * κ ^ 2 * τ ^ 2 + κ' ^ 2)
  | 4 => -(ρ ^ 2 *
      (81 * κ ^ 8 * ρ ^ 2 - 36 * κ ^ 6 * ρ ^ 2 * τ ^ 2 - 162 * κ ^ 6 +
        18 * κ ^ 4 * κ' ^ 2 * ρ ^ 2 + κ ^ 4 * ρ ^ 2 * τ ^ 4 +
        2 * κ ^ 2 * κ' ^ 2 * ρ ^ 2 * τ ^ 2 + κ' ^ 4 * ρ ^ 2))
  | 5 => -(18 * κ ^ 2 * ρ ^ 2 * (18 * κ ^ 4 - κ ^ 2 * τ ^ 2 + κ' ^ 2))
  | 6 => 9 * κ ^ 2 * (18 * κ ^ 4 * ρ ^ 2 - 2 * κ ^ 2 * ρ ^ 2 * τ ^ 2 - 9 * κ ^ 2 +
      2 * κ' ^ 2 * ρ ^ 2)
  | 7 => 162 * κ ^ 4
  | 8 => -(81 * κ ^ 4)
  | _ => 0

/-- Evaluates `cylindricalPolyCoeff` at `n = 0`. -/
@[simp]
lemma cylindricalPolyCoeff_zero (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 0 = -(κ ^ 8 * ρ ^ 8 * τ ^ 4) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 1`. -/
@[simp]
lemma cylindricalPolyCoeff_one (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 1 = 18 * κ ^ 8 * ρ ^ 6 * τ ^ 2 := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 2`. -/
@[simp]
lemma cylindricalPolyCoeff_two (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 2 = -(κ ^ 4 * ρ ^ 4 *
      (18 * κ ^ 4 * ρ ^ 2 * τ ^ 2 + 81 * κ ^ 4 - 2 * κ ^ 2 * ρ ^ 2 * τ ^ 4 -
        2 * κ' ^ 2 * ρ ^ 2 * τ ^ 2)) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 3`. -/
@[simp]
lemma cylindricalPolyCoeff_three (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 3 =
      18 * κ ^ 4 * ρ ^ 4 * (9 * κ ^ 4 - 2 * κ ^ 2 * τ ^ 2 + κ' ^ 2) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 4`. -/
@[simp]
lemma cylindricalPolyCoeff_four (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 4 = -(ρ ^ 2 *
      (81 * κ ^ 8 * ρ ^ 2 - 36 * κ ^ 6 * ρ ^ 2 * τ ^ 2 - 162 * κ ^ 6 +
        18 * κ ^ 4 * κ' ^ 2 * ρ ^ 2 + κ ^ 4 * ρ ^ 2 * τ ^ 4 +
        2 * κ ^ 2 * κ' ^ 2 * ρ ^ 2 * τ ^ 2 + κ' ^ 4 * ρ ^ 2)) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 5`. -/
@[simp]
lemma cylindricalPolyCoeff_five (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 5 =
      -(18 * κ ^ 2 * ρ ^ 2 * (18 * κ ^ 4 - κ ^ 2 * τ ^ 2 + κ' ^ 2)) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 6`. -/
@[simp]
lemma cylindricalPolyCoeff_six (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 6 = 9 * κ ^ 2 * (18 * κ ^ 4 * ρ ^ 2 -
      2 * κ ^ 2 * ρ ^ 2 * τ ^ 2 - 9 * κ ^ 2 + 2 * κ' ^ 2 * ρ ^ 2) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 7`. -/
@[simp]
lemma cylindricalPolyCoeff_seven (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 7 = 162 * κ ^ 4 := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n = 8`. -/
@[simp]
lemma cylindricalPolyCoeff_eight (ρ κ κ' τ : ℝ) :
    cylindricalPolyCoeff ρ κ κ' τ 8 = -(81 * κ ^ 4) := by
  rfl

/-- Evaluates `cylindricalPolyCoeff` at `n ≥ 9`. -/
@[simp]
lemma cylindricalPolyCoeff_of_nine_le (ρ κ κ' τ : ℝ) {n : ℕ} (hn : 9 ≤ n) :
    cylindricalPolyCoeff ρ κ κ' τ n = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  simp [cylindricalPolyCoeff, add_comm 9 k]

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Expansion of `cylindricalPoly` as $\sum_{n=0}^8 P_n X^n$. -/
lemma cylindricalPoly_eq_sum (ρ κ κ' τ : ℝ) :
    cylindricalPoly ρ κ κ' τ =
      ∑ n ∈ Finset.range 9, C (cylindricalPolyCoeff ρ κ κ' τ n) * X ^ n := by
  rw [cylindricalPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [cylindricalPolyCoeff, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

/-- Evaluation of `cylindricalPoly` as $\sum_{n=0}^8 P_n \psi^n$. -/
lemma eval_cylindricalPoly_eq_sum (ρ κ κ' τ ψ : ℝ) :
    (cylindricalPoly ρ κ κ' τ).eval ψ =
      ∑ n ∈ Finset.range 9, cylindricalPolyCoeff ρ κ κ' τ n * ψ ^ n := by
  rw [cylindricalPoly_eq_sum, eval_finset_sum_poly]
  simp

/-- Evaluation of `(cylindricalPoly ρ κ κ' τ).derivative` as a finite sum over `Finset.range 9`. -/
lemma eval_derivative_cylindricalPoly_eq_sum (ρ κ κ' τ ψ : ℝ) :
    (cylindricalPoly ρ κ κ' τ).derivative.eval ψ =
      ∑ n ∈ Finset.range 9, cylindricalPolyCoeff ρ κ κ' τ n * (n : ℝ) * ψ ^ (n - 1) := by
  rw [cylindricalPoly_eq_sum, derivative_sum]
  simp only [derivative_C_mul_X_pow, eval_finset_sum_poly, eval_mul, eval_C, eval_X_pow,
    mul_assoc]

/-- Coefficient of `cylindricalPoly` at `n`. -/
lemma coeff_cylindricalPoly (ρ κ κ' τ : ℝ) (n : ℕ) :
    (cylindricalPoly ρ κ κ' τ).coeff n = cylindricalPolyCoeff ρ κ κ' τ n := by
  rw [cylindricalPoly_eq_sum, coeff_finset_sum_poly]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · exact (cylindricalPolyCoeff_of_nine_le ρ κ κ' τ (not_lt.mp hn)).symm

/-- For nonzero curvature $\kappa$, `cylindricalPoly` has degree exactly $8$. -/
lemma natDegree_cylindricalPoly {ρ κ κ' τ : ℝ} (hκ : κ ≠ 0) :
    (cylindricalPoly ρ κ κ' τ).natDegree = 8 := by
  have hle : (cylindricalPoly ρ κ κ' τ).natDegree ≤ 8 := by
    rw [cylindricalPoly_def]; compute_degree!
  have hc8 : (cylindricalPoly ρ κ κ' τ).coeff 8 ≠ 0 := by
    rw [coeff_cylindricalPoly, cylindricalPolyCoeff_eight]
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 hκ))
  exact le_antisymm hle (le_natDegree_of_ne_zero hc8)

/-- Negating $\tau$ leaves `cylindricalPoly` unchanged. -/
@[simp]
lemma cylindricalPoly_neg_torsion (ρ κ κ' τ : ℝ) :
    cylindricalPoly ρ κ κ' (-τ) = cylindricalPoly ρ κ κ' τ := by
  simp only [cylindricalPoly_def, neg_sq]

/-- Total arc-length derivative of each coefficient `cylindricalPolyCoeff ρ κ κ' τ n` with
respect to $s$, given `κ'`, `κ''`, `τ'`. -/
def cylindricalPolyDerivCoeff (ρ κ κ' κ'' τ τ' : ℝ) : ℕ → ℝ
  | 0 => -(4 * κ ^ 8 * ρ ^ 8 * τ ^ 3 * τ' + 8 * κ ^ 7 * κ' * ρ ^ 8 * τ ^ 4)
  | 1 => 36 * κ ^ 8 * ρ ^ 6 * τ * τ' + 144 * κ ^ 7 * κ' * ρ ^ 6 * τ ^ 2
  | 2 => -(36 * κ ^ 8 * ρ ^ 6 * τ * τ' + 144 * κ ^ 7 * κ' * ρ ^ 6 * τ ^ 2 +
      648 * κ ^ 7 * κ' * ρ ^ 4 - 8 * κ ^ 6 * ρ ^ 6 * τ ^ 3 * τ' -
      12 * κ ^ 5 * κ' * ρ ^ 6 * τ ^ 4 - 4 * κ ^ 4 * κ' ^ 2 * ρ ^ 6 * τ * τ' -
      4 * κ ^ 4 * κ' * κ'' * ρ ^ 6 * τ ^ 2 - 8 * κ ^ 3 * κ' ^ 3 * ρ ^ 6 * τ ^ 2)
  | 3 => 1296 * κ ^ 7 * κ' * ρ ^ 4 - 72 * κ ^ 6 * ρ ^ 4 * τ * τ' -
      216 * κ ^ 5 * κ' * ρ ^ 4 * τ ^ 2 + 36 * κ ^ 4 * κ' * κ'' * ρ ^ 4 +
      72 * κ ^ 3 * κ' ^ 3 * ρ ^ 4
  | 4 => -(648 * κ ^ 7 * κ' * ρ ^ 4 - 72 * κ ^ 6 * ρ ^ 4 * τ * τ' -
      216 * κ ^ 5 * κ' * ρ ^ 4 * τ ^ 2 - 972 * κ ^ 5 * κ' * ρ ^ 2 +
      36 * κ ^ 4 * κ' * κ'' * ρ ^ 4 + 4 * κ ^ 4 * ρ ^ 4 * τ ^ 3 * τ' +
      72 * κ ^ 3 * κ' ^ 3 * ρ ^ 4 + 4 * κ ^ 3 * κ' * ρ ^ 4 * τ ^ 4 +
      4 * κ ^ 2 * κ' ^ 2 * ρ ^ 4 * τ * τ' + 4 * κ ^ 2 * κ' * κ'' * ρ ^ 4 * τ ^ 2 +
      4 * κ * κ' ^ 3 * ρ ^ 4 * τ ^ 2 + 4 * κ' ^ 3 * κ'' * ρ ^ 4)
  | 5 => -(1944 * κ ^ 5 * κ' * ρ ^ 2 - 36 * κ ^ 4 * ρ ^ 2 * τ * τ' -
      72 * κ ^ 3 * κ' * ρ ^ 2 * τ ^ 2 + 36 * κ ^ 2 * κ' * κ'' * ρ ^ 2 +
      36 * κ * κ' ^ 3 * ρ ^ 2)
  | 6 => 972 * κ ^ 5 * κ' * ρ ^ 2 - 36 * κ ^ 4 * ρ ^ 2 * τ * τ' -
      72 * κ ^ 3 * κ' * ρ ^ 2 * τ ^ 2 - 324 * κ ^ 3 * κ' +
      36 * κ ^ 2 * κ' * κ'' * ρ ^ 2 + 36 * κ * κ' ^ 3 * ρ ^ 2
  | 7 => 648 * κ ^ 3 * κ'
  | 8 => -(324 * κ ^ 3 * κ')
  | _ => 0

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 0`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_zero (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 0 =
      -(4 * κ ^ 8 * ρ ^ 8 * τ ^ 3 * τ' + 8 * κ ^ 7 * κ' * ρ ^ 8 * τ ^ 4) := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 1`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_one (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 1 =
      36 * κ ^ 8 * ρ ^ 6 * τ * τ' + 144 * κ ^ 7 * κ' * ρ ^ 6 * τ ^ 2 := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 2`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_two (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 2 =
      -(36 * κ ^ 8 * ρ ^ 6 * τ * τ' + 144 * κ ^ 7 * κ' * ρ ^ 6 * τ ^ 2 +
        648 * κ ^ 7 * κ' * ρ ^ 4 - 8 * κ ^ 6 * ρ ^ 6 * τ ^ 3 * τ' -
        12 * κ ^ 5 * κ' * ρ ^ 6 * τ ^ 4 - 4 * κ ^ 4 * κ' ^ 2 * ρ ^ 6 * τ * τ' -
        4 * κ ^ 4 * κ' * κ'' * ρ ^ 6 * τ ^ 2 - 8 * κ ^ 3 * κ' ^ 3 * ρ ^ 6 * τ ^ 2) := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 3`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_three (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 3 =
      1296 * κ ^ 7 * κ' * ρ ^ 4 - 72 * κ ^ 6 * ρ ^ 4 * τ * τ' -
        216 * κ ^ 5 * κ' * ρ ^ 4 * τ ^ 2 + 36 * κ ^ 4 * κ' * κ'' * ρ ^ 4 +
        72 * κ ^ 3 * κ' ^ 3 * ρ ^ 4 := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 4`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_four (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 4 =
      -(648 * κ ^ 7 * κ' * ρ ^ 4 - 72 * κ ^ 6 * ρ ^ 4 * τ * τ' -
        216 * κ ^ 5 * κ' * ρ ^ 4 * τ ^ 2 - 972 * κ ^ 5 * κ' * ρ ^ 2 +
        36 * κ ^ 4 * κ' * κ'' * ρ ^ 4 + 4 * κ ^ 4 * ρ ^ 4 * τ ^ 3 * τ' +
        72 * κ ^ 3 * κ' ^ 3 * ρ ^ 4 + 4 * κ ^ 3 * κ' * ρ ^ 4 * τ ^ 4 +
        4 * κ ^ 2 * κ' ^ 2 * ρ ^ 4 * τ * τ' + 4 * κ ^ 2 * κ' * κ'' * ρ ^ 4 * τ ^ 2 +
        4 * κ * κ' ^ 3 * ρ ^ 4 * τ ^ 2 + 4 * κ' ^ 3 * κ'' * ρ ^ 4) := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 5`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_five (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 5 =
      -(1944 * κ ^ 5 * κ' * ρ ^ 2 - 36 * κ ^ 4 * ρ ^ 2 * τ * τ' -
        72 * κ ^ 3 * κ' * ρ ^ 2 * τ ^ 2 + 36 * κ ^ 2 * κ' * κ'' * ρ ^ 2 +
        36 * κ * κ' ^ 3 * ρ ^ 2) := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 6`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_six (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 6 =
      972 * κ ^ 5 * κ' * ρ ^ 2 - 36 * κ ^ 4 * ρ ^ 2 * τ * τ' -
        72 * κ ^ 3 * κ' * ρ ^ 2 * τ ^ 2 - 324 * κ ^ 3 * κ' +
        36 * κ ^ 2 * κ' * κ'' * ρ ^ 2 + 36 * κ * κ' ^ 3 * ρ ^ 2 := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 7`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_seven (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 7 = 648 * κ ^ 3 * κ' := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n = 8`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_eight (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' 8 = -(324 * κ ^ 3 * κ') := by
  rfl

/-- Evaluates `cylindricalPolyDerivCoeff` at `n ≥ 9`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_of_nine_le (ρ κ κ' κ'' τ τ' : ℝ) {n : ℕ} (hn : 9 ≤ n) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  simp [cylindricalPolyDerivCoeff, add_comm 9 k]

/-- Negating $(\tau, \tau')$ preserves `cylindricalPolyDerivCoeff`. -/
@[simp]
lemma cylindricalPolyDerivCoeff_neg_torsion (ρ κ κ' κ'' τ τ' : ℝ) (n : ℕ) :
    cylindricalPolyDerivCoeff ρ κ κ' κ'' (-τ) (-τ') n =
      cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp [cylindricalPolyDerivCoeff] <;> ring

/-- Arc-length coefficient-derivative polynomial $\sum_{n=0}^8 P_n'(s) X^n$. -/
noncomputable def cylindricalPolyArcDeriv (ρ κ κ' κ'' τ τ' : ℝ) : ℝ[X] :=
  ∑ n ∈ Finset.range 9, C (cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n) * X ^ n

/-- Definitional unfolding of `cylindricalPolyArcDeriv`. -/
lemma cylindricalPolyArcDeriv_def (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ' =
      ∑ n ∈ Finset.range 9, C (cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n) * X ^ n := by
  rfl

/-- Evaluation of `cylindricalPolyArcDeriv` as a finite sum over `Finset.range 9`. -/
lemma eval_cylindricalPolyArcDeriv (ρ κ κ' κ'' τ τ' ψ : ℝ) :
    (cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ').eval ψ =
      ∑ n ∈ Finset.range 9, cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n * ψ ^ n := by
  rw [cylindricalPolyArcDeriv_def, eval_finset_sum_poly]
  simp

/-- Coefficient of `cylindricalPolyArcDeriv` at `n`. -/
lemma coeff_cylindricalPolyArcDeriv (ρ κ κ' κ'' τ τ' : ℝ) (n : ℕ) :
    (cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ').coeff n =
      cylindricalPolyDerivCoeff ρ κ κ' κ'' τ τ' n := by
  rw [cylindricalPolyArcDeriv_def, coeff_finset_sum_poly]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · exact (cylindricalPolyDerivCoeff_of_nine_le ρ κ κ' κ'' τ τ' (not_lt.mp hn)).symm

/-- Degree bound for `cylindricalPolyArcDeriv`. -/
lemma natDegree_cylindricalPolyArcDeriv_le (ρ κ κ' κ'' τ τ' : ℝ) :
    (cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ').natDegree ≤ 8 := by
  rw [cylindricalPolyArcDeriv_def]
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)

/-- The coefficient at `n = 8` of `cylindricalPolyArcDeriv` is `-324 * κ ^ 3 * κ'`. -/
lemma coeff_cylindricalPolyArcDeriv_eight (ρ κ κ' κ'' τ τ' : ℝ) :
    (cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ').coeff 8 = -(324 * κ ^ 3 * κ') := by
  rw [coeff_cylindricalPolyArcDeriv, cylindricalPolyDerivCoeff_eight]

/-- Negating $(\tau, \tau')$ leaves `cylindricalPolyArcDeriv` unchanged. -/
@[simp]
lemma cylindricalPolyArcDeriv_neg_torsion (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalPolyArcDeriv ρ κ κ' κ'' (-τ) (-τ') =
      cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ' := by
  simp [cylindricalPolyArcDeriv_def]

/-- The degree-$16$ polynomial in $\psi$ obtained by differentiating $\mathcal{P}(\psi(s)) = 0$
with respect to arc length and eliminating $\psi'$ using the squared first-order ODE. -/
noncomputable def cylindricalDiffPoly (ρ κ κ' κ'' τ τ' : ℝ) : ℝ[X] :=
  (C (3 * κ) * cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ' +
      C (2 * κ') * X * (cylindricalPoly ρ κ κ' τ).derivative) ^ 2 -
    C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) *
      (cylindricalPoly ρ κ κ' τ).derivative ^ 2

/-- Definitional unfolding of `cylindricalDiffPoly`. -/
lemma cylindricalDiffPoly_def (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalDiffPoly ρ κ κ' κ'' τ τ' =
      (C (3 * κ) * cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ' +
          C (2 * κ') * X * (cylindricalPoly ρ κ κ' τ).derivative) ^ 2 -
        C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) *
          (cylindricalPoly ρ κ κ' τ).derivative ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `cylindricalDiffPoly`. -/
@[simp]
lemma eval_cylindricalDiffPoly (ρ κ κ' κ'' τ τ' ψ : ℝ) :
    (cylindricalDiffPoly ρ κ κ' κ'' τ τ').eval ψ =
      (3 * κ * (cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ').eval ψ +
          2 * κ' * ψ * (cylindricalPoly ρ κ κ' τ).derivative.eval ψ) ^ 2 -
        4 * κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2) *
          ((cylindricalPoly ρ κ κ' τ).derivative.eval ψ) ^ 2 := by
  rw [cylindricalDiffPoly_def]
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]

/-- Negating $(\tau, \tau')$ leaves `cylindricalDiffPoly` unchanged. -/
@[simp]
lemma cylindricalDiffPoly_neg_torsion (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalDiffPoly ρ κ κ' κ'' (-τ) (-τ') = cylindricalDiffPoly ρ κ κ' κ'' τ τ' := by
  simp [cylindricalDiffPoly_def]

/-- For $\kappa \neq 0$ and $\tau \neq 0$, `cylindricalDiffPoly` has degree exactly $16$. -/
lemma natDegree_cylindricalDiffPoly {ρ κ κ' κ'' τ τ' : ℝ} (hκ : κ ≠ 0) (hτ : τ ≠ 0) :
    (cylindricalDiffPoly ρ κ κ' κ'' τ τ').natDegree = 16 := by
  set P := cylindricalPoly ρ κ κ' τ
  set Pt := cylindricalPolyArcDeriv ρ κ κ' κ'' τ τ'
  set A := C (3 * κ) * Pt + C (2 * κ') * X * P.derivative
  set B := C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) * P.derivative ^ 2
  have hPdeg : P.natDegree = 8 := natDegree_cylindricalPoly hκ
  have hPd : P.derivative.natDegree = 7 := by
    have hle : P.derivative.natDegree ≤ 7 :=
      le_trans (natDegree_derivative_le (p := P)) (by rw [hPdeg])
    have hc7 : P.derivative.coeff 7 ≠ 0 := by
      rw [coeff_derivative, coeff_cylindricalPoly, cylindricalPolyCoeff_eight]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 hκ)))
        (by norm_num)
    exact le_antisymm hle (le_natDegree_of_ne_zero hc7)
  have hPt8 : Pt.natDegree ≤ 8 := natDegree_cylindricalPolyArcDeriv_le ρ κ κ' κ'' τ τ'
  have hCX1 : (C (2 * κ') * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hA8 : A.natDegree ≤ 8 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) hPt8
    · exact le_trans natDegree_mul_le (by omega)
  have hA2_16 : (A ^ 2).natDegree ≤ 16 := le_trans natDegree_pow_le (by omega)
  have hquad : (C (ρ ^ 2 * κ ^ 2) - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
  have hCquad : (C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2)).natDegree ≤ 2 :=
    le_trans (natDegree_C_mul_le _ _) hquad
  have hP2_14 : (P.derivative ^ 2).natDegree ≤ 14 := le_trans natDegree_pow_le (by omega)
  have hB16 : B.natDegree ≤ 16 := le_trans natDegree_mul_le (add_le_add hCquad hP2_14)
  have hdeg_le : (cylindricalDiffPoly ρ κ κ' κ'' τ τ').natDegree ≤ 16 := by
    rw [cylindricalDiffPoly_def]
    exact le_trans (natDegree_sub_le _ _) (max_le hA2_16 hB16)
  have hcA8 : A.coeff 8 = -(2268 * κ ^ 4 * κ') := by
    dsimp only [A, Pt, P]
    simp only [coeff_add, coeff_C_mul, coeff_cylindricalPolyArcDeriv_eight, mul_assoc,
      coeff_X_mul, coeff_derivative, coeff_cylindricalPoly]
    rw [cylindricalPolyCoeff_eight]
    ring
  have hA2_c16 : (A ^ 2).coeff 16 = (2268 * κ ^ 4 * κ') ^ 2 := by
    rw [sq, show (16 : ℕ) = 8 + 8 from rfl, coeff_mul_add_eq_of_natDegree_le hA8 hA8, hcA8]
    ring
  have hB_c16 : B.coeff 16 = -(1679616 * κ ^ 10 * τ ^ 2) := by
    have hcoeff_q : (C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2)).coeff 2 =
        -(4 * κ ^ 2 * τ ^ 2) := by
      rw [coeff_C_mul, coeff_sub, coeff_C, coeff_X_pow]
      norm_num
    have hcoeff_d : (P.derivative ^ 2).coeff 14 = (-(648 * κ ^ 4)) ^ 2 := by
      rw [sq, show (14 : ℕ) = 7 + 7 from rfl, coeff_mul_add_eq_of_natDegree_le hPd.le hPd.le,
        coeff_derivative, coeff_cylindricalPoly, cylindricalPolyCoeff_eight]
      ring
    change (C (4 * κ ^ 2 * τ ^ 2) * (C (ρ ^ 2 * κ ^ 2) - X ^ 2) * P.derivative ^ 2).coeff
        (2 + 14) = _
    rw [coeff_mul_add_eq_of_natDegree_le hCquad hP2_14, hcoeff_q, hcoeff_d]
    ring
  have hc16 : (cylindricalDiffPoly ρ κ κ' κ'' τ τ').coeff 16 =
      (2268 * κ ^ 4 * κ') ^ 2 + 1679616 * κ ^ 10 * τ ^ 2 := by
    rw [cylindricalDiffPoly_def]
    change (A ^ 2 - B).coeff 16 = _
    rw [coeff_sub, hA2_c16, hB_c16]
    ring
  have hc16_pos : 0 < (cylindricalDiffPoly ρ κ κ' κ'' τ τ').coeff 16 := by
    rw [hc16]
    have h1 : 0 ≤ (2268 * κ ^ 4 * κ') ^ 2 := sq_nonneg _
    have h2 : 0 < 1679616 * κ ^ 10 * τ ^ 2 := by positivity
    linarith
  exact le_antisymm hdeg_le (le_natDegree_of_ne_zero hc16_pos.ne')

/-- The eliminated ordinary differential expression
$\mathcal{E}(\rho, \kappa, \kappa', \kappa'', \tau, \tau')$, defined as the Sylvester resultant
eliminating $\psi$ between `cylindricalPoly` and `cylindricalDiffPoly`. -/
noncomputable def cylindricalElimODE (ρ κ κ' κ'' τ τ' : ℝ) : ℝ :=
  (cylindricalPoly ρ κ κ' τ).resultant (cylindricalDiffPoly ρ κ κ' κ'' τ τ') 8 16

/-- Definitional unfolding of `cylindricalElimODE`. -/
lemma cylindricalElimODE_def (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalElimODE ρ κ κ' κ'' τ τ' =
      (cylindricalPoly ρ κ κ' τ).resultant (cylindricalDiffPoly ρ κ κ' κ'' τ τ') 8 16 := by
  rfl

/-- Negating $(\tau, \tau')$ leaves `cylindricalElimODE` invariant. -/
@[simp]
lemma cylindricalElimODE_neg_torsion (ρ κ κ' κ'' τ τ' : ℝ) :
    cylindricalElimODE ρ κ κ' κ'' (-τ) (-τ') = cylindricalElimODE ρ κ κ' κ'' τ τ' := by
  rw [cylindricalElimODE_def, cylindricalPoly_neg_torsion, cylindricalDiffPoly_neg_torsion,
    cylindricalElimODE_def]

/-! ### Non-triviality of `cylindricalElimODE` via Integer-to-Mod-7 Bézout Identity -/

private noncomputable def polyInt1111 : ℤ[X] :=
  C 4 * X ^ 2 * (1 - X ^ 2) - (X ^ 2 + (1 - X ^ 2) * (1 + 9 * X * (X - 1))) ^ 2

private noncomputable def polyArcDerivInt111111 : ℤ[X] :=
  C (-12) + C 180 * X + C (-792) * X ^ 2 + C 1116 * X ^ 3 + C 480 * X ^ 4 +
    C (-1908) * X ^ 5 + C 612 * X ^ 6 + C 648 * X ^ 7 + C (-324) * X ^ 8

private noncomputable def diffPolyInt111111 : ℤ[X] :=
  (3 * polyArcDerivInt111111 + 2 * X * polyInt1111.derivative) ^ 2 -
    4 * (1 - X ^ 2) * polyInt1111.derivative ^ 2

private lemma polyInt1111_expanded :
    polyInt1111 = C (-1) + C 18 * X + C (-95) * X ^ 2 + C 144 * X ^ 3 + C 95 * X ^ 4 +
      C (-324) * X ^ 5 + C 81 * X ^ 6 + C 162 * X ^ 7 + C (-81) * X ^ 8 := by
  rw [polyInt1111]
  simp only [map_neg, map_one, map_ofNat]
  ring

private lemma deriv_polyInt1111 :
    polyInt1111.derivative = C 18 + C (-190) * X + C 432 * X ^ 2 + C 380 * X ^ 3 +
      C (-1620) * X ^ 4 + C 486 * X ^ 5 + C 1134 * X ^ 6 + C (-648) * X ^ 7 := by
  rw [polyInt1111_expanded]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_X_pow,
    zero_add, zero_mul, mul_one, Nat.cast_ofNat]
  simp only [map_neg, Polynomial.C_ofNat]
  ring

private lemma diffPolyInt111111_expanded :
    diffPolyInt111111 = C (-14112) * X + C 324896 * X ^ 2 + C (-2903616) * X ^ 3 +
      C 12560352 * X ^ 4 + C (-24484320) * X ^ 5 + C 618000 * X ^ 6 +
      C 79781760 * X ^ 7 + C (-103610560) * X ^ 8 + C (-41587776) * X ^ 9 +
      C 173292480 * X ^ 10 + C (-68812416) * X ^ 11 + C (-95953248) * X ^ 12 +
      C 83001024 * X ^ 13 + C 5948640 * X ^ 14 + C (-24984288) * X ^ 15 +
      C 6823440 * X ^ 16 := by
  rw [diffPolyInt111111, deriv_polyInt1111, polyArcDerivInt111111]
  simp only [map_neg, Polynomial.C_ofNat]
  ring

private lemma polyInt1111_map_real :
    polyInt1111.map (Int.castRingHom ℝ) = cylindricalPoly 1 1 1 1 := by
  rw [polyInt1111, cylindricalPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X,
    eq_intCast, Int.cast_ofNat, mul_one, one_pow, Polynomial.C_ofNat, C_1]
  ring

private lemma polyArcDerivInt111111_map_real :
    polyArcDerivInt111111.map (Int.castRingHom ℝ) = cylindricalPolyArcDeriv 1 1 1 1 1 1 := by
  rw [cylindricalPolyArcDeriv_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [polyArcDerivInt111111, cylindricalPolyDerivCoeff, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    eq_intCast, Int.cast_neg, Int.cast_ofNat]
  norm_num
  simp only [Polynomial.C_ofNat]

private lemma diffPolyInt111111_map_real :
    diffPolyInt111111.map (Int.castRingHom ℝ) = cylindricalDiffPoly 1 1 1 1 1 1 := by
  rw [diffPolyInt111111, cylindricalDiffPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_X, ← Polynomial.derivative_map,
    polyInt1111_map_real, polyArcDerivInt111111_map_real, mul_one, one_pow,
    Polynomial.C_ofNat, C_1]

private noncomputable def bezoutUInt : ℤ[X] :=
  C 6 + C 3 * X + C 4 * X ^ 2 + C 2 * X ^ 3 + C 5 * X ^ 4 + C 4 * X ^ 6 +
    C 3 * X ^ 9 + C 5 * X ^ 10 + C 2 * X ^ 11 + C 3 * X ^ 12 + C 4 * X ^ 13 +
    C 3 * X ^ 14 + C 4 * X ^ 15

private noncomputable def bezoutVInt : ℤ[X] :=
  C 6 + C 1 * X ^ 2 + C 6 * X ^ 3 + C 4 * X ^ 4 + C 1 * X ^ 5 + C 1 * X ^ 6 + C 2 * X ^ 7

private noncomputable def bezoutWInt : ℤ[X] :=
  C (-1) + C (-12081) * X + C 278408 * X ^ 2 + C (-2490737) * X ^ 3 + C 10800427 * X ^ 4 +
    C (-21131113) * X ^ 5 + C 18833 * X ^ 6 + C 74037939 * X ^ 7 + C (-102902435) * X ^ 8 +
    C (-36238304) * X ^ 9 + C 199939502 * X ^ 10 + C (-107963579) * X ^ 11 +
    C (-147852125) * X ^ 12 + C 182858031 * X ^ 13 + C 33485493 * X ^ 14 +
    C (-141913051) * X ^ 15 + C 26055405 * X ^ 16 + C 74933019 * X ^ 17 +
    C (-38552151) * X ^ 18 + C (-23136184) * X ^ 19 + C 24894216 * X ^ 20 +
    C (-894726) * X ^ 21 + C (-6163533) * X ^ 22 + C 1949508 * X ^ 23

private lemma bezout_int_identity :
    polyInt1111 * bezoutUInt + diffPolyInt111111 * bezoutVInt = 1 + C 7 * bezoutWInt := by
  rw [polyInt1111_expanded, diffPolyInt111111_expanded, bezoutUInt, bezoutVInt, bezoutWInt]
  simp only [map_neg, Polynomial.C_ofNat, C_1]
  ring

private lemma zmod7_resultant_ne_zero :
    (polyInt1111.map (Int.castRingHom (ZMod 7))).resultant
      (diffPolyInt111111.map (Int.castRingHom (ZMod 7))) 8 16 ≠ 0 := by
  set P7 := polyInt1111.map (Int.castRingHom (ZMod 7))
  set R7 := diffPolyInt111111.map (Int.castRingHom (ZMod 7))
  have hP_le : P7.natDegree ≤ 8 := by
    dsimp [P7]
    rw [polyInt1111_expanded]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    compute_degree!
  have hP_c8 : P7.coeff 8 = (3 : ZMod 7) := by
    dsimp [P7]
    rw [coeff_map, polyInt1111_expanded]
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero,
      coeff_X_pow]
    decide
  have hP8 : P7.natDegree = 8 :=
    le_antisymm hP_le (le_natDegree_of_ne_zero (by rw [hP_c8]; decide))
  have hR_le : R7.natDegree ≤ 16 := by
    dsimp [R7]
    rw [diffPolyInt111111_expanded]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    compute_degree!
  have hR_c16 : R7.coeff 16 = (1 : ZMod 7) := by
    dsimp [R7]
    rw [coeff_map, diffPolyInt111111_expanded]
    simp only [coeff_add, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero, coeff_X_pow]
    decide
  have hR16 : R7.natDegree = 16 :=
    le_antisymm hR_le (le_natDegree_of_ne_zero (by rw [hR_c16]; decide))
  have hM_le : (C (5 : ZMod 7) * P7).natDegree ≤ 8 :=
    le_trans (natDegree_C_mul_le _ _) hP_le
  have hM_c8 : (C (5 : ZMod 7) * P7).coeff 8 = (1 : ZMod 7) := by
    rw [coeff_C_mul, hP_c8]
    decide
  have hM_deg : (C (5 : ZMod 7) * P7).natDegree = 8 :=
    le_antisymm hM_le (le_natDegree_of_ne_zero (by rw [hM_c8]; decide))
  have hM_monic : (C (5 : ZMod 7) * P7).Monic := by
    rw [Monic, leadingCoeff, hM_deg, hM_c8]
  have hcop : IsCoprime (C (5 : ZMod 7) * P7) R7 := by
    refine ⟨C (3 : ZMod 7) * bezoutUInt.map (Int.castRingHom (ZMod 7)),
      bezoutVInt.map (Int.castRingHom (ZMod 7)), ?_⟩
    have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod 7))) bezout_int_identity
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C] at hm
    change P7 * bezoutUInt.map (Int.castRingHom (ZMod 7)) +
        R7 * bezoutVInt.map (Int.castRingHom (ZMod 7)) =
      1 + C ((7 : ℤ) : ZMod 7) * bezoutWInt.map (Int.castRingHom (ZMod 7)) at hm
    have h7z : ((7 : ℤ) : ZMod 7) = 0 := by decide
    have h35 : C (3 : ZMod 7) * C (5 : ZMod 7) = (1 : (ZMod 7)[X]) := by
      rw [← C_mul]
      have h : (3 : ZMod 7) * 5 = 1 := by decide
      rw [h, C_1]
    rw [h7z, C_0, zero_mul, add_zero] at hm
    calc
      C (3 : ZMod 7) * bezoutUInt.map (Int.castRingHom (ZMod 7)) * (C (5 : ZMod 7) * P7) +
          bezoutVInt.map (Int.castRingHom (ZMod 7)) * R7
        = (C (3 : ZMod 7) * C (5 : ZMod 7)) *
            (P7 * bezoutUInt.map (Int.castRingHom (ZMod 7))) +
            R7 * bezoutVInt.map (Int.castRingHom (ZMod 7)) := by ring
      _ = 1 := by rw [h35, one_mul, hm]
  have hunit := (isUnit_resultant_iff_isCoprime (g := R7) hM_monic).mpr hcop
  rw [resultant_C_mul_left, hM_deg, hR16] at hunit
  intro hzero
  rw [hzero, mul_zero] at hunit
  rcases hunit with ⟨u, hu⟩
  have h10 : (1 : ZMod 7) = 0 := by
    calc (1 : ZMod 7) = (u : ZMod 7) * (u⁻¹ : (ZMod 7)ˣ) := by simp
      _ = 0 * (u⁻¹ : (ZMod 7)ˣ) := by rw [hu]
      _ = 0 := zero_mul _
  exact absurd h10 (by decide)

/-- Non-triviality of `cylindricalElimODE`: the resultant ODE does not vanish identically
on $\mathbb{R}^6$, witnessed at
$(\rho, \kappa, \kappa', \kappa'', \tau, \tau') = (1, 1, 1, 1, 1, 1)$. -/
theorem cylindricalElimODE_one_ne_zero :
    cylindricalElimODE 1 1 1 1 1 1 ≠ 0 := by
  rw [cylindricalElimODE_def, ← polyInt1111_map_real, ← diffPolyInt111111_map_real,
    resultant_map_map]
  intro hzero
  have hresZ : polyInt1111.resultant diffPolyInt111111 8 16 = 0 := Int.cast_eq_zero.mp hzero
  have h7zero : (polyInt1111.map (Int.castRingHom (ZMod 7))).resultant
      (diffPolyInt111111.map (Int.castRingHom (ZMod 7))) 8 16 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 7)) hresZ
    rw [← resultant_map_map (f := polyInt1111) (g := diffPolyInt111111) (m := 8) (n := 16)
      (Int.castRingHom (ZMod 7)), map_zero] at h
    exact h
  exact zmod7_resultant_ne_zero h7zero

/-! ### First-Order ODE Predicates and Spherical Invariant -/

/-- The radical-free first-order differential relation relating $\psi, \psi'$ with
$\rho, \kappa, \kappa', \tau$:
$(3 \kappa \psi' - 2 \psi \kappa')^2 = 4 \kappa^2 \tau^2 (\rho^2 \kappa^2 - \psi^2)$. -/
def cylindricalPsiSqODE (ρ κ κ' τ ψ ψ' : ℝ) : Prop :=
  (3 * κ * ψ' - 2 * ψ * κ') ^ 2 = 4 * κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2)

/-- Definitional unfolding of `cylindricalPsiSqODE`. -/
lemma cylindricalPsiSqODE_def (ρ κ κ' τ ψ ψ' : ℝ) :
    cylindricalPsiSqODE ρ κ κ' τ ψ ψ' =
      ((3 * κ * ψ' - 2 * ψ * κ') ^ 2 = 4 * κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - ψ ^ 2)) := by
  rfl

/-- Negating $\tau$ preserves `cylindricalPsiSqODE`. -/
@[simp]
lemma cylindricalPsiSqODE_neg_torsion (ρ κ κ' τ ψ ψ' : ℝ) :
    cylindricalPsiSqODE ρ κ κ' (-τ) ψ ψ' ↔ cylindricalPsiSqODE ρ κ κ' τ ψ ψ' := by
  simp [cylindricalPsiSqODE_def]

/-- The signed first-order differential equation for $\psi$:
$\psi^2 \le \rho^2 \kappa^2$ and there exists $\sigma \in \{1, -1\}$ such that
$\psi' = \frac{2}{3}\left(\frac{\psi \kappa'}{\kappa} +
\sigma \tau \sqrt{\rho^2 \kappa^2 - \psi^2}\right)$. -/
def cylindricalPsiSignODE (ρ κ κ' τ ψ ψ' : ℝ) : Prop :=
  ψ ^ 2 ≤ ρ ^ 2 * κ ^ 2 ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ψ' = (2 / 3 : ℝ) * (ψ * κ' / κ + σ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2))

/-- Definitional unfolding of `cylindricalPsiSignODE`. -/
lemma cylindricalPsiSignODE_def (ρ κ κ' τ ψ ψ' : ℝ) :
    cylindricalPsiSignODE ρ κ κ' τ ψ ψ' =
      (ψ ^ 2 ≤ ρ ^ 2 * κ ^ 2 ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ψ' = (2 / 3 : ℝ) * (ψ * κ' / κ + σ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2))) := by
  rfl

/-- Negating $\tau$ preserves `cylindricalPsiSignODE`. -/
@[simp]
lemma cylindricalPsiSignODE_neg_torsion (ρ κ κ' τ ψ ψ' : ℝ) :
    cylindricalPsiSignODE ρ κ κ' (-τ) ψ ψ' ↔ cylindricalPsiSignODE ρ κ κ' τ ψ ψ' := by
  constructor <;> rintro ⟨hle, σ, hσ, heq⟩ <;> refine ⟨hle, -σ, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> simp
  · rw [heq]; ring
  · rcases hσ with rfl | rfl <;> simp
  · rw [heq]; ring

/-- For $\kappa \neq 0$, `cylindricalPsiSignODE` implies `cylindricalPsiSqODE`. -/
lemma cylindricalPsiSignODE.toSqODE {ρ κ κ' τ ψ ψ' : ℝ} (hκ : κ ≠ 0)
    (h : cylindricalPsiSignODE ρ κ κ' τ ψ ψ') :
    cylindricalPsiSqODE ρ κ κ' τ ψ ψ' := by
  rcases h with ⟨hle, σ, hσ, heq⟩
  rw [cylindricalPsiSqODE_def, heq]
  have hdiff : 3 * κ * ((2 / 3 : ℝ) * (ψ * κ' / κ + σ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2))) -
      2 * ψ * κ' = 2 * κ * σ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2) := by
    field_simp [hκ]; ring
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hdiff, mul_pow, mul_pow, mul_pow, mul_pow, hσ2,
    Real.sq_sqrt (sub_nonneg.mpr hle)]
  ring

/-- For $\kappa \neq 0$, `cylindricalPsiSqODE` implies `cylindricalPsiSignODE`. -/
lemma cylindricalPsiSqODE.toSignODE {ρ κ κ' τ ψ ψ' : ℝ} (hκ : κ ≠ 0)
    (hle : ψ ^ 2 ≤ ρ ^ 2 * κ ^ 2) (h : cylindricalPsiSqODE ρ κ κ' τ ψ ψ') :
    cylindricalPsiSignODE ρ κ κ' τ ψ ψ' := by
  rw [cylindricalPsiSqODE_def] at h
  refine ⟨hle, ?_⟩
  have hsq : (3 * κ * ψ' - 2 * ψ * κ') ^ 2 =
      (2 * κ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2)) ^ 2 := by
    rw [h, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hle)]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    have h1 : 3 * κ * ψ' = 2 * ψ * κ' + 2 * κ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2) := by linarith
    have h2 : ψ' = (3 * κ * ψ') / (3 * κ) := by field_simp [hκ]
    rw [h2, h1]; field_simp [hκ]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 : 3 * κ * ψ' = 2 * ψ * κ' - 2 * κ * τ * √(ρ ^ 2 * κ ^ 2 - ψ ^ 2) := by linarith
    have h2 : ψ' = (3 * κ * ψ') / (3 * κ) := by field_simp [hκ]
    rw [h2, h1]; field_simp [hκ]; ring

/-- Equivalence between `cylindricalPsiSignODE` and `cylindricalPsiSqODE` (together with
$\psi^2 \le \rho^2 \kappa^2$) when $\kappa \neq 0$. -/
lemma cylindricalPsiSignODE_iff_sqODE {ρ κ κ' τ ψ ψ' : ℝ} (hκ : κ ≠ 0) :
    cylindricalPsiSignODE ρ κ κ' τ ψ ψ' ↔
      ψ ^ 2 ≤ ρ ^ 2 * κ ^ 2 ∧ cylindricalPsiSqODE ρ κ κ' τ ψ ψ' :=
  ⟨fun h ↦ ⟨h.1, h.toSqODE hκ⟩, fun ⟨hle, h⟩ ↦ h.toSignODE hκ hle⟩

/-- The classical spherical curve invariant
$\frac{1}{\kappa^2} + \left(\frac{\kappa'}{\kappa^2 \tau}\right)^2$. -/
noncomputable def sphericalInvariant (κ κ' τ : ℝ) : ℝ :=
  1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2

/-- Definitional unfolding of `sphericalInvariant`. -/
lemma sphericalInvariant_def (κ κ' τ : ℝ) :
    sphericalInvariant κ κ' τ = 1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2 := by
  rfl

/-- Evaluating `cylindricalPoly` at $\psi = 1$ recovers the spherical invariant equation
$-\rho^4 (\kappa'^2 - \kappa^2 \tau^2 (\rho^2 \kappa^2 - 1))^2$. -/
lemma eval_one_cylindricalPoly (ρ κ κ' τ : ℝ) :
    (cylindricalPoly ρ κ κ' τ).eval 1 =
      -(ρ ^ 4 * (κ' ^ 2 - κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - 1)) ^ 2) := by
  rw [eval_cylindricalPoly]
  ring

/-- Vanishing of `cylindricalPoly` at $\psi = 1$ for $\rho \neq 0, \kappa \neq 0, \tau \neq 0$
is equivalent to `sphericalInvariant κ κ' τ = ρ ^ 2`. -/
lemma eval_one_cylindricalPoly_eq_zero_iff {ρ κ κ' τ : ℝ}
    (hρ : ρ ≠ 0) (hκ : κ ≠ 0) (hτ : τ ≠ 0) :
    (cylindricalPoly ρ κ κ' τ).eval 1 = 0 ↔ sphericalInvariant κ κ' τ = ρ ^ 2 := by
  rw [eval_one_cylindricalPoly, sphericalInvariant_def]
  have hr4 : ρ ^ 4 ≠ 0 := pow_ne_zero 4 hρ
  rw [neg_eq_zero, mul_eq_zero, or_iff_right hr4, sq_eq_zero_iff]
  constructor <;> intro h
  · have : κ' ^ 2 = κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - 1) := sub_eq_zero.mp h
    field_simp [hκ, hτ]; linarith
  · have h1 : (1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2) * (κ ^ 4 * τ ^ 2) =
        ρ ^ 2 * (κ ^ 4 * τ ^ 2) := by rw [h]
    have h2 : (1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2) * (κ ^ 4 * τ ^ 2) =
        κ ^ 2 * τ ^ 2 + κ' ^ 2 := by field_simp [hκ, hτ]
    linarith

end Papers.arxiv_2605_13022
