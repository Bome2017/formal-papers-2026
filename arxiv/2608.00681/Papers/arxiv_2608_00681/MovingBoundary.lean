module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Sandra Carillo,
   "Ermakov-Painleve' II Symmetry Reduction of a Class of Moving Boundary Problems for a
   Reciprocal Extended mKdV Equation", arXiv:2608.00681 (v1), https://arxiv.org/abs/2608.00681.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00681.Equations
public import Papers.arxiv_2608_00681.SymmetryReduction

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Moving Boundary Problems of Stefan Type and Ermakov–Painlevé II Reduction

Moving boundary problems of Stefan type for the specialized extended mKdV equation `(3.1)` and
its reciprocal associate `(3.2)`–`(3.3)`, reciprocal equivalence of the Stefan boundary operators,
exact solution via the Ermakov–Painlevé II similarity reduction `(3.4)`–`(3.9)`, uniqueness of the
boundary exponents and parameters, and concrete non-vacuity verification.

## Main declarations

* `Papers.arxiv_2608_00681.movingBoundaryCurve`, `movingBoundaryInit`,
  `hasDerivAt_movingBoundaryCurve`, `deriv_movingBoundaryCurve`,
  `movingBoundaryCurve_inv_mul_deriv`:
  the moving boundary `S(t) = γ (t + a) ^ (1 / 3)` and initial position `S_0 = γ a ^ (1 / 3)`.
* `Papers.arxiv_2608_00681.stefanBoundaryOperator`, `reciprocalStefanOperator`,
  `reciprocalStefanOperator_eq_stefanBoundaryOperator`:
  Stefan-type boundary differential operators and their equivalence under the reciprocal map.
* `Papers.arxiv_2608_00681.IsExtendedMKdVMovingBoundarySol`,
  `IsReciprocalMovingBoundarySol`:
  moving boundary problem predicates for Systems `(3.1)` and `(3.2)`–`(3.3)`.
* `Papers.arxiv_2608_00681.ermakovPainleveII_solves_extendedMKdVMovingBoundary`,
  `ermakovPainleveII_solves_reciprocalMovingBoundary`:
  exact solutions to `(3.1)` and `(3.2)`–`(3.3)` via Ermakov–Painlevé II reduction `(3.4)`–`(3.9)`.
* `Papers.arxiv_2608_00681.movingBoundary_exponents_and_params_unique`,
  `movingBoundary_consistent_parameter_witness`:
  uniqueness of `j = -1`, `L_m = P_m = γ Ψ(γ)`, `H_0 = 0`, and non-vacuous parameter witness.

## Source correspondence

* `Colin-San-22ago.tex` (`arXiv:2608.00681v1`, Section 3):
  * Equation `(3.1)`: `movingBoundaryCurve`, `movingBoundaryInit`, `stefanBoundaryOperator`,
    `IsExtendedMKdVMovingBoundarySol`.
  * Equations `(3.2)`–`(3.3)`: `reciprocalStefanOperator`, `IsReciprocalMovingBoundarySol`,
    `reciprocalStefanOperator_eq_stefanBoundaryOperator`.
  * Equations `(3.4)`–`(3.9)`: `ermakovPainleveII_solves_extendedMKdVMovingBoundary`,
    `ermakovPainleveII_solves_reciprocalMovingBoundary`,
    `movingBoundary_exponents_and_params_unique`, `movingBoundary_consistent_parameter_witness`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_00681

/-! ### 1. Moving Boundary Curve and Initial Condition -/

/-- The moving boundary curve `S(t) = γ * (t + a) ^ (1 / 3)` of Section 3. -/
noncomputable def movingBoundaryCurve (gamma a t : ℝ) : ℝ :=
  gamma * Real.rpow (t + a) (1 / 3 : ℝ)

/-- Definitional unfolding of `movingBoundaryCurve`. -/
theorem movingBoundaryCurve_def (gamma a : ℝ) :
    movingBoundaryCurve gamma a = fun t ↦ gamma * Real.rpow (t + a) (1 / 3 : ℝ) := rfl

/-- Evaluation lemma for `movingBoundaryCurve`. -/
@[simp]
theorem movingBoundaryCurve_apply (gamma a t : ℝ) :
    movingBoundaryCurve gamma a t = gamma * Real.rpow (t + a) (1 / 3 : ℝ) := rfl

/-- The initial moving boundary position `S_0 = γ * a ^ (1 / 3)`. -/
noncomputable def movingBoundaryInit (gamma a : ℝ) : ℝ :=
  gamma * Real.rpow a (1 / 3 : ℝ)

/-- Definitional unfolding of `movingBoundaryInit`. -/
theorem movingBoundaryInit_def (gamma a : ℝ) :
    movingBoundaryInit gamma a = gamma * Real.rpow a (1 / 3 : ℝ) := rfl

/-- Evaluation lemma for `movingBoundaryInit`. -/
@[simp]
theorem movingBoundaryInit_apply (gamma a : ℝ) :
    movingBoundaryInit gamma a = gamma * Real.rpow a (1 / 3 : ℝ) := rfl

/-- At `t = 0`, `movingBoundaryCurve gamma a 0 = movingBoundaryInit gamma a`. -/
theorem movingBoundaryCurve_zero (gamma a : ℝ) :
    movingBoundaryCurve gamma a 0 = movingBoundaryInit gamma a := by
  simp [movingBoundaryCurve, movingBoundaryInit]

/-- Positivity of `movingBoundaryCurve` when `0 < γ` and `0 < t + a`. -/
theorem movingBoundaryCurve_pos {gamma a t : ℝ} (hgamma : 0 < gamma) (hta : 0 < t + a) :
    0 < movingBoundaryCurve gamma a t :=
  mul_pos hgamma (Real.rpow_pos_of_pos hta _)

/-- Derivative `HasDerivAt` of `S(t) = γ * (t + a) ^ (1 / 3)` for `0 < t + a`. -/
theorem hasDerivAt_movingBoundaryCurve (gamma a : ℝ) {t : ℝ} (hta : 0 < t + a) :
    HasDerivAt (movingBoundaryCurve gamma a)
      ((1 / 3 : ℝ) * gamma * Real.rpow (t + a) (-2 / 3 : ℝ)) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by
    simpa using (hasDerivAt_id t).add_const a
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.rpow u (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * Real.rpow (t + a) ((1 / 3 : ℝ) - 1)) (t + a) :=
    Real.hasDerivAt_rpow_const (Or.inl hta.ne')
  have h3 : HasDerivAt (fun τ ↦ gamma * Real.rpow (τ + a) (1 / 3 : ℝ))
      (gamma * ((1 / 3 : ℝ) * Real.rpow (t + a) ((1 / 3 : ℝ) - 1) * 1)) t :=
    show HasDerivAt (fun τ ↦ gamma * ((fun u ↦ Real.rpow u (1 / 3 : ℝ)) ∘ fun τ : ℝ ↦ τ + a) τ)
      _ t from (h2.comp t h1).const_mul gamma
  have hexp : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
  rw [hexp] at h3
  refine h3.congr_deriv ?_
  ring

/-- Time derivative `S'(t) = (1 / 3) * γ * (t + a) ^ (-2 / 3)` for `0 < t + a`. -/
theorem deriv_movingBoundaryCurve (gamma a : ℝ) {t : ℝ} (hta : 0 < t + a) :
    deriv (movingBoundaryCurve gamma a) t =
      (1 / 3 : ℝ) * gamma * Real.rpow (t + a) (-2 / 3 : ℝ) :=
  (hasDerivAt_movingBoundaryCurve gamma a hta).deriv

/-- Logarithmic derivative identity `S(t)⁻¹ * S'(t) = (1 / 3) * (t + a)⁻¹`. -/
theorem movingBoundaryCurve_inv_mul_deriv {gamma a t : ℝ} (hgamma : gamma ≠ 0) (hta : 0 < t + a) :
    (movingBoundaryCurve gamma a t)⁻¹ * deriv (movingBoundaryCurve gamma a) t =
      (1 / 3 : ℝ) * (t + a)⁻¹ := by
  rw [deriv_movingBoundaryCurve gamma a hta, movingBoundaryCurve_apply]
  have hr : Real.rpow (t + a) (-2 / 3 : ℝ) =
      Real.rpow (t + a) (1 / 3 : ℝ) * (t + a)⁻¹ := by
    have hsub := Real.rpow_sub hta (1 / 3 : ℝ) 1
    have hexp : (1 / 3 : ℝ) - 1 = -2 / 3 := by norm_num
    rw [hexp, Real.rpow_one, div_eq_mul_inv] at hsub
    exact hsub
  have hpos : Real.rpow (t + a) (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hta _).ne'
  rw [hr]
  field_simp

/-! ### 2. Stefan-Type Boundary Operators and Moving Boundary Systems -/

/-- Stefan-type boundary differential operator in physical coordinates `(y, t)`:
`x_yy - 2 * x ^ 3 - (λ / 3) * (t + a) ^ (-2) * x ^ (-3)`. -/
noncomputable def stefanBoundaryOperator (lam a : ℝ) (x : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ :=
  dyy x y t - 2 * (x y t) ^ 3 - (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x y t) ^ (-3 : ℤ)

/-- Definitional unfolding of `stefanBoundaryOperator`. -/
theorem stefanBoundaryOperator_def (lam a : ℝ) (x : ℝ → ℝ → ℝ) :
    stefanBoundaryOperator lam a x = fun y t ↦
      dyy x y t - 2 * (x y t) ^ 3 -
        (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x y t) ^ (-3 : ℤ) := rfl

/-- Evaluation lemma for `stefanBoundaryOperator`. -/
@[simp]
theorem stefanBoundaryOperator_apply (lam a : ℝ) (x : ℝ → ℝ → ℝ) (y t : ℝ) :
    stefanBoundaryOperator lam a x y t =
      dyy x y t - 2 * (x y t) ^ 3 -
        (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x y t) ^ (-3 : ℤ) := rfl

/-- Stefan-type boundary differential operator in reciprocal coordinates `(ξ, t)`:
`Φ⁻¹ * (Φ⁻¹)_ξ - 2 * x ^ 3 - (λ / 3) * (t + a) ^ (-2) * x ^ (-3)`. -/
noncomputable def reciprocalStefanOperator (lam a : ℝ) (Φ x : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  (Φ ξ t)⁻¹ * dx (fun u τ ↦ (Φ u τ)⁻¹) ξ t - 2 * (x ξ t) ^ 3 -
    (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x ξ t) ^ (-3 : ℤ)

/-- Definitional unfolding of `reciprocalStefanOperator`. -/
theorem reciprocalStefanOperator_def (lam a : ℝ) (Φ x : ℝ → ℝ → ℝ) :
    reciprocalStefanOperator lam a Φ x = fun ξ t ↦
      (Φ ξ t)⁻¹ * dx (fun u τ ↦ (Φ u τ)⁻¹) ξ t - 2 * (x ξ t) ^ 3 -
        (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x ξ t) ^ (-3 : ℤ) := rfl

/-- Evaluation lemma for `reciprocalStefanOperator`. -/
@[simp]
theorem reciprocalStefanOperator_apply (lam a : ℝ) (Φ x : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    reciprocalStefanOperator lam a Φ x ξ t =
      (Φ ξ t)⁻¹ * dx (fun u τ ↦ (Φ u τ)⁻¹) ξ t - 2 * (x ξ t) ^ 3 -
        (lam / 3 : ℝ) * (t + a) ^ (-2 : ℤ) * (x ξ t) ^ (-3 : ℤ) := rfl

/-- Classical solution predicate for the extended mKdV Stefan-type moving boundary problem
`(3.1)` on `0 < y < S(t)`, `t > 0`. -/
def IsExtendedMKdVMovingBoundarySol (lam a gamma S0 L_m P_m H_0 j k : ℝ)
    (x : ℝ → ℝ → ℝ) : Prop :=
  IsSpecializedExtendedMKdVSolOn lam a x
    {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < movingBoundaryCurve gamma a p.2} ∧
  movingBoundaryCurve gamma a 0 = S0 ∧
  ∀ t : ℝ, 0 < t →
    x (movingBoundaryCurve gamma a t) t ≠ 0 ∧
    x 0 t ≠ 0 ∧
    DifferentiableAt ℝ (fun η ↦ x η t) (movingBoundaryCurve gamma a t) ∧
    DifferentiableAt ℝ (fun η ↦ dy x η t) (movingBoundaryCurve gamma a t) ∧
    DifferentiableAt ℝ (fun η ↦ x η t) 0 ∧
    DifferentiableAt ℝ (fun η ↦ dy x η t) 0 ∧
    stefanBoundaryOperator lam a x (movingBoundaryCurve gamma a t) t =
      L_m * deriv (movingBoundaryCurve gamma a) t *
        Real.rpow (movingBoundaryCurve gamma a t) j ∧
    x (movingBoundaryCurve gamma a t) t =
      P_m * Real.rpow (movingBoundaryCurve gamma a t) j ∧
    stefanBoundaryOperator lam a x 0 t = H_0 * Real.rpow (t + a) k

/-- Characterization lemma for `IsExtendedMKdVMovingBoundarySol`. -/
@[simp]
theorem isExtendedMKdVMovingBoundarySol_iff {lam a gamma S0 L_m P_m H_0 j k : ℝ}
    {x : ℝ → ℝ → ℝ} :
    IsExtendedMKdVMovingBoundarySol lam a gamma S0 L_m P_m H_0 j k x ↔
      IsSpecializedExtendedMKdVSolOn lam a x
        {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < movingBoundaryCurve gamma a p.2} ∧
      movingBoundaryCurve gamma a 0 = S0 ∧
      ∀ t : ℝ, 0 < t →
        x (movingBoundaryCurve gamma a t) t ≠ 0 ∧
        x 0 t ≠ 0 ∧
        DifferentiableAt ℝ (fun η ↦ x η t) (movingBoundaryCurve gamma a t) ∧
        DifferentiableAt ℝ (fun η ↦ dy x η t) (movingBoundaryCurve gamma a t) ∧
        DifferentiableAt ℝ (fun η ↦ x η t) 0 ∧
        DifferentiableAt ℝ (fun η ↦ dy x η t) 0 ∧
        stefanBoundaryOperator lam a x (movingBoundaryCurve gamma a t) t =
          L_m * deriv (movingBoundaryCurve gamma a) t *
            Real.rpow (movingBoundaryCurve gamma a t) j ∧
        x (movingBoundaryCurve gamma a t) t =
          P_m * Real.rpow (movingBoundaryCurve gamma a t) j ∧
        stefanBoundaryOperator lam a x 0 t = H_0 * Real.rpow (t + a) k :=
  Iff.rfl

/-- Classical solution predicate for the reciprocal extended mKdV moving boundary problem
`(3.2)`–`(3.3)` on `x|_{y=0} < ξ < x|_{y=S(t)}`, `t > 0`. -/
def IsReciprocalMovingBoundarySol (lam a gamma S0 L_m P_m H_0 j k : ℝ)
    (Φ x : ℝ → ℝ → ℝ) : Prop :=
  IsReciprocalExtendedMKdVSolOn (-12) lam (-2) a Φ
    {p : ℝ × ℝ | 0 < p.2 ∧ x 0 p.2 < p.1 ∧ p.1 < x (movingBoundaryCurve gamma a p.2) p.2} ∧
  movingBoundaryCurve gamma a 0 = S0 ∧
  ∀ t : ℝ, 0 < t →
    Φ (x (movingBoundaryCurve gamma a t) t) t ≠ 0 ∧
    Φ (x 0 t) t ≠ 0 ∧
    x (movingBoundaryCurve gamma a t) t ≠ 0 ∧
    x 0 t ≠ 0 ∧
    DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x (movingBoundaryCurve gamma a t) t) ∧
    DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x 0 t) ∧
    reciprocalStefanOperator lam a Φ (fun u _ ↦ u) (x (movingBoundaryCurve gamma a t) t) t =
      L_m * Real.rpow (movingBoundaryCurve gamma a t) j *
        deriv (movingBoundaryCurve gamma a) t ∧
    x (movingBoundaryCurve gamma a t) t =
      P_m * Real.rpow (movingBoundaryCurve gamma a t) j ∧
    reciprocalStefanOperator lam a Φ (fun u _ ↦ u) (x 0 t) t = H_0 * Real.rpow (t + a) k

/-- Characterization lemma for `IsReciprocalMovingBoundarySol`. -/
@[simp]
theorem isReciprocalMovingBoundarySol_iff {lam a gamma S0 L_m P_m H_0 j k : ℝ}
    {Φ x : ℝ → ℝ → ℝ} :
    IsReciprocalMovingBoundarySol lam a gamma S0 L_m P_m H_0 j k Φ x ↔
      IsReciprocalExtendedMKdVSolOn (-12) lam (-2) a Φ
        {p : ℝ × ℝ | 0 < p.2 ∧ x 0 p.2 < p.1 ∧ p.1 < x (movingBoundaryCurve gamma a p.2) p.2} ∧
      movingBoundaryCurve gamma a 0 = S0 ∧
      ∀ t : ℝ, 0 < t →
        Φ (x (movingBoundaryCurve gamma a t) t) t ≠ 0 ∧
        Φ (x 0 t) t ≠ 0 ∧
        x (movingBoundaryCurve gamma a t) t ≠ 0 ∧
        x 0 t ≠ 0 ∧
        DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x (movingBoundaryCurve gamma a t) t) ∧
        DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x 0 t) ∧
        reciprocalStefanOperator lam a Φ (fun u _ ↦ u) (x (movingBoundaryCurve gamma a t) t) t =
          L_m * Real.rpow (movingBoundaryCurve gamma a t) j *
            deriv (movingBoundaryCurve gamma a) t ∧
        x (movingBoundaryCurve gamma a t) t =
          P_m * Real.rpow (movingBoundaryCurve gamma a t) j ∧
        reciprocalStefanOperator lam a Φ (fun u _ ↦ u) (x 0 t) t = H_0 * Real.rpow (t + a) k :=
  Iff.rfl

/-- Derivative of a local spatial inverse `Y(·, t)` at `x(y, t)`. -/
theorem hasDerivAt_spatialInverse {x Y : ℝ → ℝ → ℝ} {y t : ℝ}
    (hdy_ne : dy x y t ≠ 0)
    (hx_diff : DifferentiableAt ℝ (fun η ↦ x η t) y)
    (hY_inv : Y (x y t) t = y)
    (hY_cont : ContinuousAt (fun u ↦ Y u t) (x y t))
    (hxY : ∀ᶠ u in 𝓝 (x y t), x (Y u t) t = u) :
    HasDerivAt (fun u ↦ Y u t) (dy x y t)⁻¹ (x y t) := by
  have hx' : HasDerivAt (fun η ↦ x η t) (dy x y t) (Y (x y t) t) := by
    rw [hY_inv]
    exact hx_diff.hasDerivAt
  exact HasDerivAt.of_local_left_inverse hY_cont hx' hdy_ne hxY

/-- Equivalence between the reciprocal Stefan boundary operator and the physical Stefan boundary
operator under `Φ(x(y, t), t) = (x_y(y, t))⁻¹` and spatial inverse `Y`. -/
theorem reciprocalStefanOperator_eq_stefanBoundaryOperator {lam a y t : ℝ}
    {Φ x_recip x Y : ℝ → ℝ → ℝ}
    (hdy_ne : dy x y t ≠ 0)
    (hdy_diff : DifferentiableAt ℝ (fun η ↦ dy x η t) y)
    (hY_inv : Y (x y t) t = y)
    (hY_deriv : HasDerivAt (fun u ↦ Y u t) (dy x y t)⁻¹ (x y t))
    (hΦ_rel : ∀ᶠ u in 𝓝 (x y t), Φ u t = (dy x (Y u t) t)⁻¹)
    (hx_recip : x_recip (x y t) t = x y t) :
    reciprocalStefanOperator lam a Φ x_recip (x y t) t = stefanBoundaryOperator lam a x y t := by
  have hΦ_inv_ev : (fun u ↦ (Φ u t)⁻¹) =ᶠ[𝓝 (x y t)] (fun u ↦ dy x (Y u t) t) := by
    filter_upwards [hΦ_rel] with u hu
    rw [hu, inv_inv]
  have hΦ_inv_at : (Φ (x y t) t)⁻¹ = dy x y t := by
    rw [hΦ_inv_ev.eq_of_nhds, hY_inv]
  have hdy_at : HasDerivAt (fun η ↦ dy x η t) (dyy x y t) (Y (x y t) t) := by
    rw [hY_inv]
    exact hdy_diff.hasDerivAt
  have hcomp : HasDerivAt (fun u ↦ dy x (Y u t) t) (dyy x y t * (dy x y t)⁻¹) (x y t) :=
    hdy_at.comp (x y t) hY_deriv
  have hderiv_Φ_inv :
      HasDerivAt (fun u ↦ (Φ u t)⁻¹) (dyy x y t * (dy x y t)⁻¹) (x y t) :=
    hcomp.congr_of_eventuallyEq hΦ_inv_ev
  have hdx : dx (fun u τ ↦ (Φ u τ)⁻¹) (x y t) t = dyy x y t * (dy x y t)⁻¹ :=
    hderiv_Φ_inv.deriv
  simp only [reciprocalStefanOperator_apply, stefanBoundaryOperator_apply, hΦ_inv_at, hdx,
    hx_recip]
  rw [mul_left_comm, mul_inv_cancel₀ hdy_ne, mul_one]

/-! ### 3. Similarity Profile Derivatives and Ermakov–Painlevé II Reduction -/

/-! ### 3. Exact Solutions via Ermakov–Painlevé II Reduction (Eqs. (3.4)–(3.9)) -/

private theorem rpow_mul_rpow_eq' {x : ℝ} (hx : 0 < x) {p q r : ℝ} (h : p + q = r) :
    Real.rpow x p * Real.rpow x q = Real.rpow x r := by
  subst h
  exact (Real.rpow_add hx p q).symm

private theorem simProfile_arg_at_boundary {gamma a t : ℝ} (hta : 0 < t + a) :
    similarityVar a (1 / 3 : ℝ) (movingBoundaryCurve gamma a t) t = gamma := by
  rw [movingBoundaryCurve_apply]
  exact similarityVar_mul_rpow a (1 / 3 : ℝ) gamma t hta

private theorem simProfile_at_boundary {gamma a : ℝ} (Ψ : ℝ → ℝ) {t : ℝ} (hta : 0 < t + a) :
    similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t =
      Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ gamma := by
  rw [movingBoundaryCurve_apply]
  exact similarityAnsatz_at_scaled a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ gamma t hta

private theorem stefanBoundaryOperator_similarity {lam a y t : ℝ} {Ψ : ℝ → ℝ}
    (hta : 0 < t + a) :
    stefanBoundaryOperator lam a (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y t =
      (t + a)⁻¹ *
        (deriv (deriv Ψ) (similarityVar a (1 / 3 : ℝ) y t) -
          2 * (Ψ (similarityVar a (1 / 3 : ℝ) y t)) ^ 3 -
          (lam / 3 : ℝ) * (Ψ (similarityVar a (1 / 3 : ℝ) y t)) ^ (-3 : ℤ)) := by
  set ξ := similarityVar a (1 / 3 : ℝ) y t
  rw [stefanBoundaryOperator_apply, dyy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t hta,
    similarityAnsatz_apply]
  have h1 : (-1 / 3 : ℝ) - 2 * (1 / 3 : ℝ) = -1 := by norm_num
  have hdyy : Real.rpow (t + a) ((-1 / 3 : ℝ) - 2 * (1 / 3 : ℝ)) = (t + a)⁻¹ := by
    simp only [Real.rpow_eq_pow, h1, Real.rpow_neg_one]
  have hp3 : (Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ ξ) ^ 3 = (t + a)⁻¹ * (Ψ ξ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (Real.rpow (t + a) (-1 / 3 : ℝ)) 3]
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul hta.le]
    norm_num
    exact Or.inl (Real.rpow_neg_one (t + a))
  have hzp3 : (t + a) ^ (-2 : ℤ) * (Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ ξ) ^ (-3 : ℤ) =
      (t + a)⁻¹ * (Ψ ξ) ^ (-3 : ℤ) := by
    rw [mul_zpow, ← Real.rpow_intCast (t + a) (-2 : ℤ),
      ← Real.rpow_intCast (Real.rpow (t + a) (-1 / 3 : ℝ)) (-3 : ℤ)]
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul hta.le, ← mul_assoc, ← Real.rpow_add hta]
    norm_num
    exact Or.inl (Real.rpow_neg_one (t + a))
  rw [hdyy, hp3]
  calc (t + a)⁻¹ * deriv (deriv Ψ) ξ - 2 * ((t + a)⁻¹ * Ψ ξ ^ 3) -
        lam / 3 * (t + a) ^ (-2 : ℤ) * (Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ ξ) ^ (-3 : ℤ)
      = (t + a)⁻¹ * deriv (deriv Ψ) ξ - 2 * ((t + a)⁻¹ * Ψ ξ ^ 3) -
          lam / 3 * ((t + a) ^ (-2 : ℤ) * (Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ ξ) ^ (-3 : ℤ)) := by
          ring
    _ = (t + a)⁻¹ * deriv (deriv Ψ) ξ - 2 * ((t + a)⁻¹ * Ψ ξ ^ 3) -
          lam / 3 * ((t + a)⁻¹ * Ψ ξ ^ (-3 : ℤ)) := by rw [hzp3]
    _ = (t + a)⁻¹ * (deriv (deriv Ψ) ξ - 2 * Ψ ξ ^ 3 - lam / 3 * Ψ ξ ^ (-3 : ℤ)) := by ring

private theorem contDiffOn_four_of_ermakovPainleveII {lam : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hΨ : IsErmakovPainleveIIProfileOn lam 0 Ψ I) :
    ContDiffOn ℝ 4 Ψ I ∧ ContDiffOn ℝ 3 (deriv Ψ) I := by
  have hΨ_ne : ∀ ξ ∈ I, Ψ ξ ≠ 0 := fun ξ hξ ↦ (hΨ ξ hξ).1
  have hΨ_diff : DifferentiableOn ℝ Ψ I := fun ξ hξ ↦ (hΨ ξ hξ).2.1.differentiableWithinAt
  have hdΨ_diff : DifferentiableOn ℝ (deriv Ψ) I :=
    fun ξ hξ ↦ (hΨ ξ hξ).2.2.1.differentiableWithinAt
  have hode_eq : ∀ ξ ∈ I,
      deriv (deriv Ψ) ξ =
        2 * (Ψ ξ) ^ 3 + (1 / 3 : ℝ) * ξ * Ψ ξ + (lam / 3 : ℝ) * ((Ψ ξ) ^ 3)⁻¹ := by
    intro ξ hξ
    have h := (hΨ ξ hξ).2.2.2
    rw [zpow_neg (Ψ ξ) 3] at h
    exact sub_eq_zero.mp (by rw [← h]; ring_nf; rw [inv_pow]; rfl)
  have hrhs_smooth : ∀ {n : WithTop ℕ∞},
      ContDiffOn ℝ n Ψ I → ContDiffOn ℝ n (deriv (deriv Ψ)) I := by
    intro n hn
    have h1 : ContDiffOn ℝ n (fun ξ ↦ 2 * (Ψ ξ) ^ 3) I := contDiffOn_const.mul (hn.pow 3)
    have h2 : ContDiffOn ℝ n (fun ξ ↦ (1 / 3 : ℝ) * ξ * Ψ ξ) I :=
      (contDiffOn_const.mul contDiffOn_id).mul hn
    have h3 : ContDiffOn ℝ n (fun ξ ↦ (lam / 3 : ℝ) * ((Ψ ξ) ^ 3)⁻¹) I :=
      contDiffOn_const.mul ((hn.pow 3).inv fun ξ hξ ↦ pow_ne_zero 3 (hΨ_ne ξ hξ))
    exact ((h1.add h2).add h3).congr hode_eq
  have hc0 : ContDiffOn ℝ 0 Ψ I := contDiffOn_zero.mpr hΨ_diff.continuousOn
  have hc1' : ContDiffOn ℝ 1 (deriv Ψ) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).2 ⟨hdΨ_diff, by simp, hrhs_smooth hc0⟩
  have hc2 : ContDiffOn ℝ 2 Ψ I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).2 ⟨hΨ_diff, by simp, hc1'⟩
  have hc3' : ContDiffOn ℝ 3 (deriv Ψ) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).2 ⟨hdΨ_diff, by simp, hrhs_smooth hc2⟩
  have hc4 : ContDiffOn ℝ 4 Ψ I :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI).2 ⟨hΨ_diff, by simp, hc3'⟩
  exact ⟨hc4, hc3'⟩

private theorem differentiableAt_simProfile_spatial {lam a y t : ℝ} {Ψ : ℝ → ℝ} {I : Set ℝ}
    (hta : 0 < t + a) (hΨ : IsErmakovPainleveIIProfileOn lam 0 Ψ I)
    (hξ : similarityVar a (1 / 3 : ℝ) y t ∈ I) :
    DifferentiableAt ℝ (fun η ↦ similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ η t) y ∧
    DifferentiableAt ℝ (fun η ↦ dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) η t) y := by
  have hΨ_at := hΨ (similarityVar a (1 / 3 : ℝ) y t) hξ
  have hlin : DifferentiableAt ℝ (fun η : ℝ ↦ similarityVar a (1 / 3 : ℝ) η t) y :=
    differentiableAt_id.mul (differentiableAt_const _)
  have h1 : DifferentiableAt ℝ (fun η ↦ similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ η t) y :=
    (hΨ_at.2.1.comp y hlin).const_mul _
  have heq : (fun η ↦ dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) η t) =
      fun η ↦ Real.rpow (t + a) (-2 / 3 : ℝ) * deriv Ψ (similarityVar a (1 / 3 : ℝ) η t) := by
    ext η
    rw [dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ η t hta]
    norm_num
  have h2 :
      DifferentiableAt ℝ (fun η ↦ dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) η t) y := by
    rw [heq]
    exact (hΨ_at.2.2.1.comp y hlin).const_mul _
  exact ⟨h1, h2⟩

/-- Exact solution to the extended mKdV moving boundary problem `(3.1)` generated by the
Ermakov–Painlevé II similarity profile `(3.5)` with `L_m = P_m = γ Ψ(γ)`, `H_0 = 0`, `j = -1`,
`k = -1` (Equations `(3.7)`–`(3.9)`). -/
theorem ermakovPainleveII_solves_extendedMKdVMovingBoundary {lam a gamma : ℝ} {Ψ : ℝ → ℝ}
    {I : Set ℝ} (ha : 0 < a) (hgamma : 0 < gamma) (hI_open : IsOpen I)
    (hI_sub : Set.Icc 0 gamma ⊆ I) (hΨ_ode : IsErmakovPainleveIIProfileOn lam 0 Ψ I) :
    IsExtendedMKdVMovingBoundarySol lam a gamma (movingBoundaryInit gamma a)
      (gamma * Ψ gamma) (gamma * Ψ gamma) 0 (-1) (-1)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) := by
  have hΨ0 : (0 : ℝ) ∈ I := hI_sub ⟨le_rfl, hgamma.le⟩
  have hΨg : gamma ∈ I := hI_sub ⟨hgamma.le, le_rfl⟩
  refine ⟨?_, movingBoundaryCurve_zero gamma a, ?_⟩
  · refine similarityAnsatz_solves_specialized_mkdv_of_ermakovPainleveII hI_open hΨ_ode
      (fun p hp ↦ by linarith [hp.1]) (fun p hp ↦ ?_)
    have hta : 0 < p.2 + a := by linarith [hp.1]
    have hs_pos : 0 < Real.rpow (p.2 + a) (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hta _
    have hξ0 : 0 < similarityVar a (1 / 3 : ℝ) p.1 p.2 := by
      rw [similarityVar_apply]
      exact mul_pos hp.2.1 hs_pos
    have hξg : similarityVar a (1 / 3 : ℝ) p.1 p.2 < gamma := by
      rw [similarityVar_apply, ← simProfile_arg_at_boundary (gamma := gamma) hta,
        similarityVar_apply]
      exact mul_lt_mul_of_pos_right hp.2.2 hs_pos
    exact hI_sub ⟨hξ0.le, hξg.le⟩
  · intro t ht
    have hta : 0 < t + a := by linarith
    have hs_pos : 0 < Real.rpow (t + a) (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hta _
    have harg_S : similarityVar a (1 / 3 : ℝ) (movingBoundaryCurve gamma a t) t = gamma :=
      simProfile_arg_at_boundary hta
    have harg_0 : similarityVar a (1 / 3 : ℝ) 0 t = 0 := by
      rw [similarityVar_apply, zero_mul]
    obtain ⟨hxS_diff, hxS_dy_diff⟩ :=
      differentiableAt_simProfile_spatial hta hΨ_ode (harg_S.symm ▸ hΨg)
    obtain ⟨hx0_diff, hx0_dy_diff⟩ :=
      differentiableAt_simProfile_spatial hta hΨ_ode (harg_0.symm ▸ hΨ0)
    have hxS_eq : similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t =
        Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ gamma := simProfile_at_boundary Ψ hta
    have hx0_eq : similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 t =
        Real.rpow (t + a) (-1 / 3 : ℝ) * Ψ 0 := by
      rw [similarityAnsatz_apply, harg_0]
    have hode_g : deriv (deriv Ψ) gamma - 2 * (Ψ gamma) ^ 3 -
        (lam / 3 : ℝ) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3 : ℝ) * gamma * Ψ gamma := by
      linarith [(hΨ_ode gamma hΨg).2.2.2]
    have hode_0 : deriv (deriv Ψ) 0 - 2 * (Ψ 0) ^ 3 -
        (lam / 3 : ℝ) * (Ψ 0) ^ (-3 : ℤ) = 0 := by
      linarith [(hΨ_ode 0 hΨ0).2.2.2]
    have hrS : Real.rpow (movingBoundaryCurve gamma a t) (-1 : ℝ) =
        (movingBoundaryCurve gamma a t)⁻¹ := Real.rpow_neg_one _
    refine ⟨?_, ?_, hxS_diff, hxS_dy_diff, hx0_diff, hx0_dy_diff, ?_, ?_, ?_⟩
    · rw [hxS_eq]
      exact mul_ne_zero hs_pos.ne' (hΨ_ode gamma hΨg).1
    · rw [hx0_eq]
      exact mul_ne_zero hs_pos.ne' (hΨ_ode 0 hΨ0).1
    · rw [stefanBoundaryOperator_similarity hta, harg_S, hode_g, hrS]
      calc (t + a)⁻¹ * ((1 / 3 : ℝ) * gamma * Ψ gamma)
          = gamma * Ψ gamma * ((1 / 3 : ℝ) * (t + a)⁻¹) := by ring
        _ = gamma * Ψ gamma *
              ((movingBoundaryCurve gamma a t)⁻¹ * deriv (movingBoundaryCurve gamma a) t) := by
            rw [movingBoundaryCurve_inv_mul_deriv hgamma.ne' hta]
        _ = gamma * Ψ gamma * deriv (movingBoundaryCurve gamma a) t *
              (movingBoundaryCurve gamma a t)⁻¹ := by ring
    · rw [hxS_eq, hrS, movingBoundaryCurve_apply, mul_inv]
      have hp : (Real.rpow (t + a) (1 / 3 : ℝ))⁻¹ = Real.rpow (t + a) (-1 / 3 : ℝ) := by
        rw [← Real.rpow_neg_one (x := Real.rpow (t + a) (1 / 3 : ℝ))]
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_mul hta.le]
        norm_num
      rw [hp]
      field_simp [hgamma.ne']
    · rw [stefanBoundaryOperator_similarity hta, harg_0, hode_0]
      ring

private theorem contDiffAt_inv_simProfile_of_local_inv {lam a ξ t : ℝ} {Ψ : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} {I : Set ℝ} (hta : 0 < t + a) (hI_open : IsOpen I)
    (hΨ_ode : IsErmakovPainleveIIProfileOn lam 0 Ψ I)
    (hΨ_deriv_ne : ∀ η ∈ I, deriv Ψ η ≠ 0)
    (hξ_mem : similarityVar a (1 / 3 : ℝ) (Y ξ t) t ∈ I)
    (hY_cont_x : ContinuousAt (fun u ↦ Y u t) ξ)
    (hxY_x : ∀ᶠ u in 𝓝 ξ, similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y u t) t = u) :
    ContDiffAt ℝ 3 (fun u ↦ Y u t) ξ := by
  obtain ⟨hc4, _⟩ := contDiffOn_four_of_ermakovPainleveII hI_open hΨ_ode
  let y₀ : ℝ := Y ξ t
  let f : ℝ → ℝ := fun y ↦ similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y t
  have hξ₀ : similarityVar a (1 / 3 : ℝ) y₀ t ∈ I := hξ_mem
  have hf_c3 : ContDiffAt ℝ 3 f y₀ := by
    have hc4_at : ContDiffAt ℝ 4 Ψ (similarityVar a (1 / 3 : ℝ) y₀ t) :=
      hc4.contDiffAt (hI_open.mem_nhds hξ₀)
    have hlin : ContDiff ℝ 4 (fun y : ℝ ↦ similarityVar a (1 / 3 : ℝ) y t) := by
      have heq : (fun y : ℝ ↦ similarityVar a (1 / 3 : ℝ) y t) =
          fun y ↦ y * Real.rpow (t + a) (-(1 / 3 : ℝ)) := by
        ext y
        rw [similarityVar_apply]
      rw [heq]
      exact contDiff_id.mul contDiff_const
    have hcomp : ContDiffAt ℝ 4 (fun y ↦ Ψ (similarityVar a (1 / 3 : ℝ) y t)) y₀ :=
      hc4_at.comp y₀ hlin.contDiffAt
    have hmul : ContDiffAt ℝ 4 f y₀ :=
      (contDiffAt_const (c := Real.rpow (t + a) (-1 / 3 : ℝ))).mul hcomp
    exact hmul.of_le (by decide : (3 : WithTop ℕ∞) ≤ 4)
  have hf'_val : dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y₀ t =
      Real.rpow (t + a) (-2 / 3 : ℝ) * deriv Ψ (similarityVar a (1 / 3 : ℝ) y₀ t) := by
    rw [dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y₀ t hta]
    norm_num
  have hf'_ne : dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y₀ t ≠ 0 := by
    rw [hf'_val]
    exact mul_ne_zero (Real.rpow_pos_of_pos hta _).ne' (hΨ_deriv_ne _ hξ₀)
  have hf_deriv : HasDerivAt f (dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y₀ t) y₀ :=
    (hf_c3.differentiableAt (by decide)).hasDerivAt
  let f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hf'_ne)
  have hf_fderiv : HasFDerivAt f (f' : ℝ →L[ℝ] ℝ) y₀ := hf_deriv.hasFDerivAt_equiv hf'_ne
  have hf_strict : HasStrictFDerivAt f (f' : ℝ →L[ℝ] ℝ) y₀ :=
    hf_c3.hasStrictFDerivAt hf_fderiv (by decide)
  have hfy₀ : f y₀ = ξ := hxY_x.self_of_nhds
  let g := hf_c3.localInverse hf_fderiv (by decide)
  have hinv_c3 : ContDiffAt ℝ 3 g ξ := by
    rw [← hfy₀]
    exact hf_c3.to_localInverse hf_fderiv (by decide)
  have hg_def : g = hf_strict.localInverse f f' y₀ := rfl
  have hg_right : ∀ᶠ u in 𝓝 ξ, f (g u) = u := by
    rw [← hfy₀, hg_def]
    exact hf_strict.eventually_right_inverse
  have hY_eq_g : ∀ᶠ u in 𝓝 ξ, Y u t = g u := by
    let φ := hf_c3.toOpenPartialHomeomorph f hf_fderiv (by decide)
    have hsrc : φ.source ∈ 𝓝 y₀ :=
      φ.open_source.mem_nhds (hf_c3.mem_toOpenPartialHomeomorph_source hf_fderiv (by decide))
    have hgt : g = φ.symm := rfl
    have hmemY : ∀ᶠ u in 𝓝 ξ, Y u t ∈ φ.source := hY_cont_x.preimage_mem_nhds hsrc
    have hmemg : ∀ᶠ u in 𝓝 ξ, g u ∈ φ.source := by
      have hg_tend : Tendsto g (𝓝 ξ) (𝓝 y₀) := by
        rw [← hfy₀, hg_def]
        exact hf_strict.localInverse_tendsto
      exact hg_tend.eventually hsrc
    filter_upwards [hxY_x, hg_right, hmemY, hmemg] with u huY hug huYs hugs
    exact φ.injOn huYs hugs (huY.trans hug.symm)
  exact hinv_c3.congr_of_eventuallyEq hY_eq_g

private theorem differentiableAt_time_inv_simProfile {lam a ξ t : ℝ} {Ψ : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} {I : Set ℝ} (hta : 0 < t + a) (hI_open : IsOpen I)
    (hΨ_ode : IsErmakovPainleveIIProfileOn lam 0 Ψ I)
    (hΨ_deriv_ne : ∀ η ∈ I, deriv Ψ η ≠ 0)
    (hξ_mem : similarityVar a (1 / 3 : ℝ) (Y ξ t) t ∈ I)
    (hY_cont_t : ContinuousAt (fun τ ↦ Y ξ τ) t)
    (hY_local : ∀ᶠ p in 𝓝 (ξ, t),
      similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y p.1 p.2) p.2 = p.1) :
    DifferentiableAt ℝ (fun τ ↦ Y ξ τ) t := by
  obtain ⟨hc4, _⟩ := contDiffOn_four_of_ermakovPainleveII hI_open hΨ_ode
  let y₀ : ℝ := Y ξ t
  let x := similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (x q.1 q.2, q.2)
  have hx_c1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ x q.1 q.2) (y₀, t) := by
    have hr_neg : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.rpow (q.2 + a) (-1 / 3 : ℝ)) (y₀, t) := by
      have h1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ Real.rpow s (-1 / 3 : ℝ)) (t + a) :=
        Real.contDiffAt_rpow_const (x := t + a) (p := (-1 / 3 : ℝ)) (n := 1) (Or.inl hta.ne')
      have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.2 + a) (y₀, t) :=
        contDiffAt_snd.add contDiffAt_const
      exact show ContDiffAt ℝ 1 ((fun s : ℝ ↦ Real.rpow s (-1 / 3 : ℝ)) ∘ fun q : ℝ × ℝ ↦ q.2 + a)
        (y₀, t) from h1.comp (y₀, t) h2
    have harg_c1 :
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ similarityVar a (1 / 3 : ℝ) q.1 q.2) (y₀, t) := by
      have heq : (fun q : ℝ × ℝ ↦ similarityVar a (1 / 3 : ℝ) q.1 q.2) =
          fun q ↦ q.1 * Real.rpow (q.2 + a) (-1 / 3 : ℝ) := by
        ext q
        rw [similarityVar_apply]
        norm_num
      rw [heq]
      exact contDiffAt_fst.mul hr_neg
    have hc1_Ψ : ContDiffAt ℝ 1 Ψ (similarityVar a (1 / 3 : ℝ) y₀ t) :=
      (hc4.contDiffAt (hI_open.mem_nhds hξ_mem)).of_le (by decide : (1 : WithTop ℕ∞) ≤ 4)
    have heqx : (fun q : ℝ × ℝ ↦ x q.1 q.2) =
        fun q ↦ Real.rpow (q.2 + a) (-1 / 3 : ℝ) * Ψ (similarityVar a (1 / 3 : ℝ) q.1 q.2) := by
      ext q
      rfl
    rw [heqx]
    exact hr_neg.mul (hc1_Ψ.comp (y₀, t) harg_c1)
  have hF_c1 : ContDiffAt ℝ 1 F (y₀, t) := hx_c1.prodMk contDiffAt_snd
  have hx_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ x q.1 q.2) (y₀, t) :=
    hx_c1.differentiableAt (by decide)
  let Lx := fderiv ℝ (fun q : ℝ × ℝ ↦ x q.1 q.2) (y₀, t)
  have hLx_10 : Lx (1, 0) = dy x y₀ t := by
    have hline : HasDerivAt (fun η : ℝ ↦ (η, t)) (1, 0) y₀ :=
      (hasDerivAt_id y₀).prodMk (hasDerivAt_const y₀ t)
    have hcomp : HasDerivAt (fun η : ℝ ↦ x η t) (Lx (1, 0)) y₀ :=
      show HasDerivAt ((fun q : ℝ × ℝ ↦ x q.1 q.2) ∘ fun η : ℝ ↦ (η, t)) (Lx (1, 0)) y₀ from
        hx_diff.hasFDerivAt.comp_hasDerivAt y₀ hline
    rw [dy_apply, hcomp.deriv]
  have hLx_01 : Lx (0, 1) = dt x y₀ t := by
    have hline : HasDerivAt (fun τ : ℝ ↦ (y₀, τ)) (0, 1) t :=
      (hasDerivAt_const t y₀).prodMk (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun τ : ℝ ↦ x y₀ τ) (Lx (0, 1)) t :=
      show HasDerivAt ((fun q : ℝ × ℝ ↦ x q.1 q.2) ∘ fun τ : ℝ ↦ (y₀, τ)) (Lx (0, 1)) t from
        hx_diff.hasFDerivAt.comp_hasDerivAt t hline
    rw [dt_apply, hcomp.deriv]
  have hLx_eval : ∀ v : ℝ × ℝ, Lx v = dy x y₀ t * v.1 + dt x y₀ t * v.2 := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hLx_10, hLx_01, smul_eq_mul, smul_eq_mul]
    ring
  let A : ℝ := dy x y₀ t
  let B : ℝ := dt x y₀ t
  have hA_ne : A ≠ 0 := by
    change dy (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) y₀ t ≠ 0
    rw [dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ y₀ t hta]
    norm_num
    exact ⟨(Real.rpow_pos_of_pos hta _).ne', hΨ_deriv_ne _ hξ_mem⟩
  let linEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (A * v.1 + B * v.2, v.2)
      invFun := fun w ↦ (A⁻¹ * (w.1 - B * w.2), w.2)
      map_add' := fun u v ↦ by
        ext <;> simp; ring
      map_smul' := fun c v ↦ by
        ext <;> simp; ring
      left_inv := fun v ↦ by
        ext <;> dsimp
        field_simp [hA_ne]
        ring
      right_inv := fun w ↦ by
        ext <;> dsimp
        field_simp [hA_ne]
        ring }
  let F' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := linEquiv.toContinuousLinearEquiv
  have hF_fderiv : HasFDerivAt F (F' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (y₀, t) := by
    have hraw : HasFDerivAt F (Lx.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (y₀, t) :=
      hx_diff.hasFDerivAt.prodMk hasFDerivAt_snd
    refine hraw.congr_fderiv ?_
    ext <;> simp [F', linEquiv, hLx_eval, A, B]
  have hF_strict : HasStrictFDerivAt F (F' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (y₀, t) :=
    hF_c1.hasStrictFDerivAt hF_fderiv (by decide)
  let G := hF_c1.localInverse hF_fderiv (by decide)
  have hG_diff : DifferentiableAt ℝ G (F (y₀, t)) :=
    (hF_c1.to_localInverse hF_fderiv (by decide)).differentiableAt (by decide)
  have hFy₀ : F (y₀, t) = (ξ, t) := by
    ext
    · exact hY_local.self_of_nhds
    · rfl
  rw [hFy₀] at hG_diff
  have hG_left : ∀ᶠ q in 𝓝 (y₀, t), G (F q) = q :=
    hF_strict.eventually_left_inverse
  have hYt_eq : ∀ᶠ τ in 𝓝 t, Y ξ τ = (G (ξ, τ)).1 := by
    have hcurve_tend : Tendsto (fun τ : ℝ ↦ (Y ξ τ, τ)) (𝓝 t) (𝓝 (y₀, t)) :=
      hY_cont_t.prodMk continuousAt_id
    have hGF : ∀ᶠ τ in 𝓝 t, G (F (Y ξ τ, τ)) = (Y ξ τ, τ) :=
      hcurve_tend.eventually hG_left
    have hFY : ∀ᶠ τ in 𝓝 t, F (Y ξ τ, τ) = (ξ, τ) := by
      have hloc_t : ∀ᶠ τ in 𝓝 t, x (Y ξ τ) τ = ξ :=
        ((continuous_const.prodMk continuous_id).tendsto t).eventually hY_local
      filter_upwards [hloc_t] with τ hτ
      ext
      · exact hτ
      · rfl
    filter_upwards [hGF, hFY] with τ h1 h2
    rw [h2] at h1
    exact (congrArg Prod.fst h1).symm
  have hG_line : DifferentiableAt ℝ (fun τ : ℝ ↦ (G (ξ, τ)).1) t :=
    (hG_diff.comp t ((differentiableAt_const ξ).prodMk differentiableAt_id)).fst
  exact hG_line.congr_of_eventuallyEq hYt_eq

private theorem open_reciprocal_wedge {a gamma : ℝ} {Ψ : ℝ → ℝ} (ha : 0 < a) :
    let x := similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ
    IsOpen
      {p : ℝ × ℝ | 0 < p.2 ∧ x 0 p.2 < p.1 ∧ p.1 < x (movingBoundaryCurve gamma a p.2) p.2} := by
  intro x
  have hcont_r : ContinuousOn (fun τ : ℝ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ)) {τ : ℝ | 0 < τ} := by
    intro τ hτ
    have ht_pos : 0 < τ := hτ
    have hta : (τ + a) ≠ 0 := by linarith
    have hr1 : ContinuousAt (fun s : ℝ ↦ Real.rpow s (-1 / 3 : ℝ)) (τ + a) :=
      Real.continuousAt_rpow_const (x := τ + a) (q := (-1 / 3 : ℝ)) (Or.inl hta)
    have hr2 : ContinuousAt (fun u : ℝ ↦ u + a) τ :=
      continuousAt_id.add continuousAt_const
    exact (ContinuousAt.comp (x := τ) hr1 hr2).continuousWithinAt
  have hcont_0 : ContinuousOn (fun τ : ℝ ↦ x 0 τ) {τ : ℝ | 0 < τ} := by
    have heq : (fun τ : ℝ ↦ x 0 τ) = fun τ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ) * Ψ 0 := by
      ext τ
      rw [show x 0 τ = similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 τ from rfl,
        similarityAnsatz_apply, similarityVar_apply, zero_mul]
    rw [heq]
    exact hcont_r.mul continuousOn_const
  have hcont_S :
      ContinuousOn (fun τ : ℝ ↦ x (movingBoundaryCurve gamma a τ) τ) {τ : ℝ | 0 < τ} := by
    have heq : Set.EqOn (fun τ : ℝ ↦ x (movingBoundaryCurve gamma a τ) τ)
        (fun τ ↦ Real.rpow (τ + a) (-1 / 3 : ℝ) * Ψ gamma) {τ : ℝ | 0 < τ} := by
      intro τ hτ
      have hta : 0 < τ + a := by linarith [show 0 < τ from hτ]
      dsimp only
      rw [show x (movingBoundaryCurve gamma a τ) τ =
          similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a τ) τ from rfl,
        similarityAnsatz_apply, movingBoundaryCurve_apply, similarityVar_apply, mul_assoc]
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add hta]
      norm_num
    exact (hcont_r.mul continuousOn_const).congr heq
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases hp with ⟨ht, h1, h2⟩
  have hopen_t : IsOpen {τ : ℝ | 0 < τ} := isOpen_lt continuous_const continuous_id
  have hnhds_t : {τ : ℝ | 0 < τ} ∈ 𝓝 p.2 := hopen_t.mem_nhds ht
  have hc0_at : ContinuousAt (fun τ : ℝ ↦ x 0 τ) p.2 := hcont_0.continuousAt hnhds_t
  have hcS_at : ContinuousAt (fun τ : ℝ ↦ x (movingBoundaryCurve gamma a τ) τ) p.2 :=
    hcont_S.continuousAt hnhds_t
  have hs0 : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds ht
  have hs1 : ∀ᶠ q in 𝓝 p, x 0 q.2 < q.1 :=
    (hc0_at.comp continuousAt_snd).eventually_lt continuousAt_fst h1
  have hs2 : ∀ᶠ q in 𝓝 p, q.1 < x (movingBoundaryCurve gamma a q.2) q.2 :=
    continuousAt_fst.eventually_lt (hcS_at.comp continuousAt_snd) h2
  filter_upwards [hs0, hs1, hs2] with q hq0 hq1 hq2
  exact ⟨hq0, hq1, hq2⟩

/-- Exact solution to the reciprocal moving boundary problem `(3.2)`–`(3.3)` induced by the
Ermakov–Painlevé II similarity reduction `(3.4)`–`(3.5)` and spatial inverse `Y`. -/
theorem ermakovPainleveII_solves_reciprocalMovingBoundary {lam a gamma : ℝ} {Ψ : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} {I : Set ℝ} (ha : 0 < a) (hgamma : 0 < gamma) (hI_open : IsOpen I)
    (hI_sub : Set.Icc 0 gamma ⊆ I) (hΨ_ode : IsErmakovPainleveIIProfileOn lam 0 Ψ I)
    (hΨ_deriv_ne : ∀ ξ ∈ I, deriv Ψ ξ ≠ 0)
    (hY_inv_zero : ∀ t : ℝ, 0 < t →
      Y (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 t) t = 0)
    (hY_inv_moving : ∀ t : ℝ, 0 < t →
      Y (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t) t =
        movingBoundaryCurve gamma a t)
    (hY_local : ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ Set.uIcc
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 t)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t),
        (∀ᶠ p in 𝓝 (ξ, t),
          similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y p.1 p.2) p.2 = p.1) ∧
        similarityVar a (1 / 3 : ℝ) (Y ξ t) t ∈ I)
    (hY_cont_x : ∀ t : ℝ, 0 < t → Continuous (fun u ↦ Y u t))
    (hY_cont_t : ∀ ξ t : ℝ, 0 < t → ContinuousAt (fun τ ↦ Y ξ τ) t) :
    IsReciprocalMovingBoundarySol lam a gamma (movingBoundaryInit gamma a)
      (gamma * Ψ gamma) (gamma * Ψ gamma) 0 (-1) (-1)
      (reciprocalSimilarityProfile a Ψ Y)
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) := by
  let x := similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ
  let Φ := reciprocalSimilarityProfile a Ψ Y
  have hExt := ermakovPainleveII_solves_extendedMKdVMovingBoundary ha hgamma hI_open hI_sub hΨ_ode
  obtain ⟨_, hS0, hExt_bc⟩ := hExt
  have hΨ0 : (0 : ℝ) ∈ I := hI_sub ⟨le_rfl, hgamma.le⟩
  have hΨg : gamma ∈ I := hI_sub ⟨hgamma.le, le_rfl⟩
  let Ω : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.2 ∧ x 0 p.2 < p.1 ∧ p.1 < x (movingBoundaryCurve gamma a p.2) p.2}
  have hΩ_open : IsOpen Ω := open_reciprocal_wedge ha
  refine ⟨?_, hS0, ?_⟩
  · refine reciprocalSimilarityProfile_solves_pde hΩ_open hI_open hΨ_ode hΨ_deriv_ne
      (fun p hp ↦ by linarith [hp.1]) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_)
    · have hp_uIcc : p.1 ∈ Set.uIcc (x 0 p.2) (x (movingBoundaryCurve gamma a p.2) p.2) :=
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ⟨hp.2.1, hp.2.2⟩)
      exact (hY_local p.2 hp.1 p.1 hp_uIcc).2
    · have hp_uIcc : p.1 ∈ Set.uIcc (x 0 p.2) (x (movingBoundaryCurve gamma a p.2) p.2) :=
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ⟨hp.2.1, hp.2.2⟩)
      exact (hY_local p.2 hp.1 p.1 hp_uIcc).1.self_of_nhds
    · have hp_uIcc : p.1 ∈ Set.uIcc (x 0 p.2) (x (movingBoundaryCurve gamma a p.2) p.2) :=
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ⟨hp.2.1, hp.2.2⟩)
      obtain ⟨hloc, hζp⟩ := hY_local p.2 hp.1 p.1 hp_uIcc
      have hxY_x : ∀ᶠ u in 𝓝 p.1, x (Y u p.2) p.2 = u :=
        ((continuous_id.prodMk continuous_const).tendsto p.1).eventually hloc
      exact contDiffAt_inv_simProfile_of_local_inv (by linarith [hp.1]) hI_open hΨ_ode
        hΨ_deriv_ne hζp (hY_cont_x p.2 hp.1).continuousAt hxY_x
    · have hp_uIcc : p.1 ∈ Set.uIcc (x 0 p.2) (x (movingBoundaryCurve gamma a p.2) p.2) :=
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ⟨hp.2.1, hp.2.2⟩)
      obtain ⟨hloc, hζp⟩ := hY_local p.2 hp.1 p.1 hp_uIcc
      exact differentiableAt_time_inv_simProfile (by linarith [hp.1]) hI_open hΨ_ode
        hΨ_deriv_ne hζp (hY_cont_t p.1 p.2 hp.1) hloc
  · intro t ht
    have hta : 0 < t + a := by linarith
    have harg_S : similarityVar a (1 / 3 : ℝ) (movingBoundaryCurve gamma a t) t = gamma :=
      simProfile_arg_at_boundary hta
    have harg_0 : similarityVar a (1 / 3 : ℝ) 0 t = 0 := by
      rw [similarityVar_apply, zero_mul]
    obtain ⟨hxS_ne, hx0_ne, hxS_diff, hxS_dy_diff, hx0_diff, hx0_dy_diff, hbc_S, hxS_pm, hbc_0⟩ :=
      hExt_bc t ht
    have hdy_S_ne : dy x (movingBoundaryCurve gamma a t) t ≠ 0 := by
      rw [dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t hta,
        harg_S]
      norm_num
      refine ⟨(Real.rpow_pos_of_pos hta _).ne', hΨ_deriv_ne gamma hΨg⟩
    have hdy_0_ne : dy x 0 t ≠ 0 := by
      rw [dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ 0 t hta, harg_0]
      norm_num
      refine ⟨(Real.rpow_pos_of_pos hta _).ne', hΨ_deriv_ne 0 hΨ0⟩
    have hmem_S : x (movingBoundaryCurve gamma a t) t ∈
        Set.uIcc (x 0 t) (x (movingBoundaryCurve gamma a t) t) := Set.right_mem_uIcc
    have hmem_0 : x 0 t ∈
        Set.uIcc (x 0 t) (x (movingBoundaryCurve gamma a t) t) := Set.left_mem_uIcc
    obtain ⟨hloc_S, _⟩ := hY_local t ht (x (movingBoundaryCurve gamma a t) t) hmem_S
    obtain ⟨hloc_0, _⟩ := hY_local t ht (x 0 t) hmem_0
    have hxY_S : ∀ᶠ u in 𝓝 (x (movingBoundaryCurve gamma a t) t), x (Y u t) t = u :=
      ((continuous_id.prodMk continuous_const).tendsto _).eventually hloc_S
    have hxY_0 : ∀ᶠ u in 𝓝 (x 0 t), x (Y u t) t = u :=
      ((continuous_id.prodMk continuous_const).tendsto _).eventually hloc_0
    have hYS_deriv : HasDerivAt (fun u ↦ Y u t) (dy x (movingBoundaryCurve gamma a t) t)⁻¹
        (x (movingBoundaryCurve gamma a t) t) :=
      hasDerivAt_spatialInverse hdy_S_ne hxS_diff (hY_inv_moving t ht)
        (hY_cont_x t ht).continuousAt hxY_S
    have hY0_deriv : HasDerivAt (fun u ↦ Y u t) (dy x 0 t)⁻¹ (x 0 t) :=
      hasDerivAt_spatialInverse hdy_0_ne hx0_diff (hY_inv_zero t ht)
        (hY_cont_x t ht).continuousAt hxY_0
    have hΦ_rel_S :
        ∀ᶠ u in 𝓝 (x (movingBoundaryCurve gamma a t) t), Φ u t = (dy x (Y u t) t)⁻¹ := by
      refine Eventually.of_forall fun u ↦ ?_
      rw [show Φ u t = reciprocalSimilarityProfile a Ψ Y u t from rfl,
        reciprocalSimilarityProfile_apply,
        dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y u t) t hta, mul_inv, div_eq_mul_inv]
      have hp : (Real.rpow (t + a) ((-1 / 3 : ℝ) - 1 / 3))⁻¹ = Real.rpow (t + a) (2 / 3 : ℝ) := by
        rw [← Real.rpow_neg_one (x := Real.rpow (t + a) ((-1 / 3 : ℝ) - 1 / 3))]
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_mul hta.le]
        ring_nf
      rw [hp]
    have hΦ_rel_0 : ∀ᶠ u in 𝓝 (x 0 t), Φ u t = (dy x (Y u t) t)⁻¹ := by
      refine Eventually.of_forall fun u ↦ ?_
      rw [show Φ u t = reciprocalSimilarityProfile a Ψ Y u t from rfl,
        reciprocalSimilarityProfile_apply,
        dy_similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (Y u t) t hta, mul_inv, div_eq_mul_inv]
      have hp : (Real.rpow (t + a) ((-1 / 3 : ℝ) - 1 / 3))⁻¹ = Real.rpow (t + a) (2 / 3 : ℝ) := by
        rw [← Real.rpow_neg_one (x := Real.rpow (t + a) ((-1 / 3 : ℝ) - 1 / 3))]
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_mul hta.le]
        ring_nf
      rw [hp]
    have hΦS_ne : Φ (x (movingBoundaryCurve gamma a t) t) t ≠ 0 := by
      rw [hΦ_rel_S.self_of_nhds, hY_inv_moving t ht]
      exact inv_ne_zero hdy_S_ne
    have hΦ0_ne : Φ (x 0 t) t ≠ 0 := by
      rw [hΦ_rel_0.self_of_nhds, hY_inv_zero t ht]
      exact inv_ne_zero hdy_0_ne
    have hdiff_ΦS :
        DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x (movingBoundaryCurve gamma a t) t) := by
      have hcongr : (fun u ↦ (Φ u t)⁻¹) =ᶠ[𝓝 (x (movingBoundaryCurve gamma a t) t)]
          (fun u ↦ dy x (Y u t) t) := by
        filter_upwards [hΦ_rel_S] with u hu
        rw [hu, inv_inv]
      have hdy_at : HasDerivAt (fun η ↦ dy x η t) (dyy x (movingBoundaryCurve gamma a t) t)
          (Y (x (movingBoundaryCurve gamma a t) t) t) := by
        rw [hY_inv_moving t ht]
        exact hxS_dy_diff.hasDerivAt
      exact ((hdy_at.comp (x (movingBoundaryCurve gamma a t) t)
        hYS_deriv).congr_of_eventuallyEq hcongr).differentiableAt
    have hdiff_Φ0 : DifferentiableAt ℝ (fun u ↦ (Φ u t)⁻¹) (x 0 t) := by
      have hcongr : (fun u ↦ (Φ u t)⁻¹) =ᶠ[𝓝 (x 0 t)] (fun u ↦ dy x (Y u t) t) := by
        filter_upwards [hΦ_rel_0] with u hu
        rw [hu, inv_inv]
      have hdy_at : HasDerivAt (fun η ↦ dy x η t) (dyy x 0 t) (Y (x 0 t) t) := by
        rw [hY_inv_zero t ht]
        exact hx0_dy_diff.hasDerivAt
      exact ((hdy_at.comp (x 0 t) hY0_deriv).congr_of_eventuallyEq hcongr).differentiableAt
    have hrec_S := reciprocalStefanOperator_eq_stefanBoundaryOperator (lam := lam) (a := a)
      (x_recip := fun u _ ↦ u) hdy_S_ne hxS_dy_diff (hY_inv_moving t ht) hYS_deriv hΦ_rel_S rfl
    have hrec_0 := reciprocalStefanOperator_eq_stefanBoundaryOperator (lam := lam) (a := a)
      (x_recip := fun u _ ↦ u) hdy_0_ne hx0_dy_diff (hY_inv_zero t ht) hY0_deriv hΦ_rel_0 rfl
    refine ⟨hΦS_ne, hΦ0_ne, hxS_ne, hx0_ne, hdiff_ΦS, hdiff_Φ0, ?_, hxS_pm, ?_⟩
    · rw [hrec_S, hbc_S]
      ring
    · rw [hrec_0, hbc_0]

/-! ### 4. Uniqueness of Exponents and Boundary Parameters, and Non-Vacuity Witness -/

/-- Uniqueness of the boundary exponent `j = -1` and boundary parameters
`L_m = γ Ψ(γ)`, `P_m = γ Ψ(γ)`, `H_0 = 0` for similarity solutions of `(3.1)`. -/
theorem movingBoundary_exponents_and_params_unique {lam a gamma S0 L_m P_m H_0 j k : ℝ}
    {Ψ : ℝ → ℝ} {I : Set ℝ} (ha : 0 < a) (hgamma : 0 < gamma)
    (hI_sub : Set.Icc 0 gamma ⊆ I) (hΨ_ode : IsErmakovPainleveIIProfileOn lam 0 Ψ I)
    (hPm_ne : P_m ≠ 0) (hΨg_ne : Ψ gamma ≠ 0)
    (hsol : IsExtendedMKdVMovingBoundarySol lam a gamma S0 L_m P_m H_0 j k
      (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ)) :
    j = -1 ∧ L_m = gamma * Ψ gamma ∧ P_m = gamma * Ψ gamma ∧ H_0 = 0 := by
  obtain ⟨_, _, hbc⟩ := hsol
  have hΨ0 : (0 : ℝ) ∈ I := hI_sub ⟨le_rfl, hgamma.le⟩
  have hΨg : gamma ∈ I := hI_sub ⟨hgamma.le, le_rfl⟩
  have hxS_id : ∀ t : ℝ, 0 < t →
      similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ (movingBoundaryCurve gamma a t) t =
        (gamma * Ψ gamma) * Real.rpow (movingBoundaryCurve gamma a t) (-1 : ℝ) := by
    intro t ht
    have hta : 0 < t + a := by linarith
    have hrS : Real.rpow (movingBoundaryCurve gamma a t) (-1 : ℝ) =
        (movingBoundaryCurve gamma a t)⁻¹ := Real.rpow_neg_one _
    rw [simProfile_at_boundary Ψ hta, hrS, movingBoundaryCurve_apply, mul_inv]
    have hp : (Real.rpow (t + a) (1 / 3 : ℝ))⁻¹ = Real.rpow (t + a) (-1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one (x := Real.rpow (t + a) (1 / 3 : ℝ))]
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_mul hta.le]
      norm_num
    rw [hp]
    field_simp [hgamma.ne']
  have hS1_pos : 0 < movingBoundaryCurve gamma a 1 :=
    movingBoundaryCurve_pos hgamma (by linarith)
  have hS2_pos : 0 < movingBoundaryCurve gamma a 2 :=
    movingBoundaryCurve_pos hgamma (by linarith)
  have hS1_ne_S2 : movingBoundaryCurve gamma a 1 ≠ movingBoundaryCurve gamma a 2 := by
    intro heq
    rw [movingBoundaryCurve_apply, movingBoundaryCurve_apply,
      mul_right_inj' hgamma.ne'] at heq
    have hlt : Real.rpow (1 + a) (1 / 3 : ℝ) < Real.rpow (2 + a) (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  have hratio_pos : 0 < movingBoundaryCurve gamma a 1 / movingBoundaryCurve gamma a 2 :=
    div_pos hS1_pos hS2_pos
  have hratio_ne_one : movingBoundaryCurve gamma a 1 / movingBoundaryCurve gamma a 2 ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hS2_pos.ne']
    exact hS1_ne_S2
  have h1 := (hbc 1 zero_lt_one).2.2.2.2.2.2.2.1
  have h2 := (hbc 2 (by norm_num)).2.2.2.2.2.2.2.1
  rw [hxS_id 1 zero_lt_one] at h1
  rw [hxS_id 2 (by norm_num)] at h2
  have hratio_pow :
      Real.rpow (movingBoundaryCurve gamma a 1 / movingBoundaryCurve gamma a 2) j =
        Real.rpow (movingBoundaryCurve gamma a 1 / movingBoundaryCurve gamma a 2) (-1 : ℝ) := by
    simp only [Real.rpow_eq_pow] at h1 h2 ⊢
    rw [Real.div_rpow hS1_pos.le hS2_pos.le, Real.div_rpow hS1_pos.le hS2_pos.le]
    have hgΨ_ne : gamma * Ψ gamma ≠ 0 := mul_ne_zero hgamma.ne' hΨg_ne
    have hdiv := congrArg₂ (· / ·) h1 h2
    dsimp at hdiv
    rwa [mul_div_mul_left _ _ hgΨ_ne, mul_div_mul_left _ _ hPm_ne, eq_comm] at hdiv
  have hj : j = -1 := (Real.rpow_right_inj hratio_pos hratio_ne_one).mp hratio_pow
  have hPm : P_m = gamma * Ψ gamma := by
    rw [hj] at h1
    have hr_ne : Real.rpow (movingBoundaryCurve gamma a 1) (-1 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hS1_pos _).ne'
    exact mul_right_cancel₀ hr_ne h1.symm
  have hta1 : 0 < (1 : ℝ) + a := by linarith
  have hbcS1 := (hbc 1 zero_lt_one).2.2.2.2.2.2.1
  have harg_S1 : similarityVar a (1 / 3 : ℝ) (movingBoundaryCurve gamma a 1) 1 = gamma :=
    simProfile_arg_at_boundary hta1
  have hode_g : deriv (deriv Ψ) gamma - 2 * (Ψ gamma) ^ 3 -
      (lam / 3 : ℝ) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3 : ℝ) * gamma * Ψ gamma := by
    linarith [(hΨ_ode gamma hΨg).2.2.2]
  have hr1 : Real.rpow (movingBoundaryCurve gamma a 1) (-1 : ℝ) =
      (movingBoundaryCurve gamma a 1)⁻¹ := Real.rpow_neg_one _
  have hLm : L_m = gamma * Ψ gamma := by
    rw [stefanBoundaryOperator_similarity hta1, harg_S1, hode_g, hj, hr1] at hbcS1
    rw [mul_assoc L_m (deriv (movingBoundaryCurve gamma a) 1) ((movingBoundaryCurve gamma a 1)⁻¹),
      mul_comm (deriv (movingBoundaryCurve gamma a) 1) ((movingBoundaryCurve gamma a 1)⁻¹),
      movingBoundaryCurve_inv_mul_deriv hgamma.ne' hta1] at hbcS1
    have hfac : (1 / 3 : ℝ) * ((1 : ℝ) + a)⁻¹ ≠ 0 :=
      mul_ne_zero (by norm_num) (inv_ne_zero hta1.ne')
    have heq : ((1 / 3 : ℝ) * ((1 : ℝ) + a)⁻¹) * (gamma * Ψ gamma) =
        ((1 / 3 : ℝ) * ((1 : ℝ) + a)⁻¹) * L_m := by
      linarith
    exact (mul_left_cancel₀ hfac heq).symm
  have hbc01 := (hbc 1 zero_lt_one).2.2.2.2.2.2.2.2
  have harg_01 : similarityVar a (1 / 3 : ℝ) 0 1 = 0 := by
    rw [similarityVar_apply, zero_mul]
  have hode_0 : deriv (deriv Ψ) 0 - 2 * (Ψ 0) ^ 3 -
      (lam / 3 : ℝ) * (Ψ 0) ^ (-3 : ℤ) = 0 := by
    linarith [(hΨ_ode 0 hΨ0).2.2.2]
  have hH0 : H_0 = 0 := by
    rw [stefanBoundaryOperator_similarity hta1, harg_01, hode_0, mul_zero] at hbc01
    exact (mul_eq_zero.mp hbc01.symm).resolve_right (Real.rpow_pos_of_pos hta1 _).ne'
  exact ⟨hj, hLm, hPm, hH0⟩

/-- Non-vacuity witness: there exist positive `a, γ`, parameters `λ, S_0, L_m, P_m, H_0, j, k`,
and a smooth profile `Ψ` strictly positive on `[0, γ]` with `Ψ'(0) ≠ 0` and `Ψ'(γ) ≠ 0` such
that all algebraic moving-boundary relations `(3.7)`–`(3.9)` hold jointly without degeneracy. -/
theorem movingBoundary_consistent_parameter_witness :
    ∃ (lam a gamma S0 L_m P_m H_0 j k : ℝ) (Ψ : ℝ → ℝ),
      0 < a ∧ 0 < gamma ∧ S0 ≠ 0 ∧ L_m ≠ 0 ∧ P_m ≠ 0 ∧
      (∀ ξ ∈ Set.Icc 0 gamma, 0 < Ψ ξ) ∧
      deriv Ψ 0 ≠ 0 ∧ deriv Ψ gamma ≠ 0 ∧
      S0 = movingBoundaryInit gamma a ∧
      L_m = 3 * (deriv (deriv Ψ) gamma - 2 * (Ψ gamma) ^ 3 -
        (lam / 3 : ℝ) * (Ψ gamma) ^ (-3 : ℤ)) ∧
      L_m = gamma * Ψ gamma ∧
      P_m = gamma * Ψ gamma ∧
      deriv (deriv Ψ) 0 - 2 * (Ψ 0) ^ 3 - (lam / 3 : ℝ) * (Ψ 0) ^ (-3 : ℤ) = H_0 ∧
      H_0 = 0 ∧ j = -1 ∧ k = -1 := by
  let Ψ : ℝ → ℝ := fun ξ ↦ 1 - (19 / 18 : ℝ) * ξ + ξ ^ 2 + (1 / 18 : ℝ) * ξ ^ 3
  let Ψ' : ℝ → ℝ := fun ξ ↦ -19 / 18 + 2 * ξ + (1 / 6 : ℝ) * ξ ^ 2
  let Ψ'' : ℝ → ℝ := fun ξ ↦ 2 + (1 / 3 : ℝ) * ξ
  have hd1 : ∀ ξ : ℝ, HasDerivAt Ψ (Ψ' ξ) ξ := by
    intro ξ
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 ξ := hasDerivAt_const ξ 1
    have h1 : HasDerivAt (fun u : ℝ ↦ (19 / 18 : ℝ) * u) (19 / 18 : ℝ) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (19 / 18 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * ξ) ξ := by
      simpa using hasDerivAt_pow 2 ξ
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 18 : ℝ) * u ^ 3) ((1 / 18 : ℝ) * (3 * ξ ^ 2)) ξ := by
      simpa using (hasDerivAt_pow 3 ξ).const_mul (1 / 18 : ℝ)
    convert (((h0.sub h1).add h2).add h3) using 1
    dsimp [Ψ']
    ring
  have hd2 : ∀ ξ : ℝ, HasDerivAt (deriv Ψ) (Ψ'' ξ) ξ := by
    have hfun : deriv Ψ = Ψ' := funext fun ξ ↦ (hd1 ξ).deriv
    intro ξ
    rw [hfun]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (-19 / 18 : ℝ)) 0 ξ := hasDerivAt_const ξ _
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 2) ((1 / 6 : ℝ) * (2 * ξ)) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).const_mul (1 / 6 : ℝ)
    convert ((h0.add h1).add h2) using 1
    dsimp [Ψ'']
    ring
  refine ⟨0, 1, 1, 1, 1, 1, 0, -1, -1, Ψ,
    zero_lt_one, zero_lt_one, one_ne_zero, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl, rfl, rfl⟩
  · intro ξ hξ
    rcases hξ with ⟨h0, h1⟩
    dsimp [Ψ]
    nlinarith [sq_nonneg (ξ - 1 / 2), mul_nonneg h0 (sub_nonneg.mpr h1)]
  · rw [(hd1 0).deriv]
    dsimp [Ψ']
    norm_num
  · rw [(hd1 1).deriv]
    dsimp [Ψ']
    norm_num
  · simp [movingBoundaryInit]
  · rw [(hd2 1).deriv]
    dsimp [Ψ, Ψ'']
    norm_num
  · dsimp [Ψ]
    norm_num
  · dsimp [Ψ]
    norm_num
  · rw [(hd2 0).deriv]
    dsimp [Ψ, Ψ'']
    norm_num

end Papers.arxiv_2608_00681
