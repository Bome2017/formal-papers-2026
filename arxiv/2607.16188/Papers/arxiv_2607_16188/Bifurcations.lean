module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Analysis of the Weak-Control Reduced Hamiltonian Flow

Formalization of Section 4 (Bifurcation analysis) of Pearson W. Miller, *"Optimal control of
symmetry-breaking dynamics near criticality"* (`arXiv:2607.16188`), under standard Lean axioms.

## Main declarations & source correspondence (`sec4_bifurcations.tex`, `\label{sec:bifurcation}`)

- Canonical parameters & coordinate maps: `canonS`, `canonKappa`, `canonXc`, `canonMub`,
  `canonLambda`, `weakToCanonX`, `weakToCanonP`, `canonToWeakA`, `canonToWeakQ`,
  `terminal_bc_iff`, `canonTransformJac`, `canonTransformJac_det`.
- Canonical potential, reduced Hamiltonian & ODE equivalence: `canonPotentialV0`,
  `canonPotentialV1`, `canonPotential`, `canonHam`, `canonFlowHam`, `weakReducedHam`,
  `canonPotentialDeriv`, `canonPotentialSecondDeriv`, `canonPotentialThirdDeriv`,
  `weakReducedHam_eq_canonHam`, `hasDerivAt_canon_iff_weak`,
  `hasDerivAt_deriv_canon_eq_second_order`, `canonHam_const_on_Icc`.
- Linearization, convexity, equilibria, fold/cusp & resultant: `canonFlowJacobian`,
  `canonParams_sign_invariance`, `canonPotentialSecondDeriv_ge`,
  `strictMono_canonPotentialDeriv_of_ge`, `strictConvexOn_canonPotential_of_gt`,
  `existsUnique_equilibrium_of_ge`, `unique_saddle_zero_xc_of_gt`, `equilibria_double_fold`,
  `symEquilCenter`, `symEquilSaddle`, `equilibria_sym_five`, `sym_five_classification`,
  `foldKappa`, `foldXc`, `fold_eq_iff_ne_zero`, `cusp_classification`, `vXPoly`, `vXXPoly`,
  `resultant_vX_vXX_eq_zero_of_fold`, `resultant_vX_vXX_eq_zero_iff_common_complex_root`.
- Heteroclinic exchange & codimension-2 interaction: `IsHeteroclinicExchange`,
  `canonPotential_gt_of_heteroclinic`, `heteroclinic_orbit_momentum`,
  `sym_xc_zero_not_heteroclinic`, `isHeteroclinicExchange_parametric`,
  `isHeteroclinicExchange_rational_witness`, `isHeteroclinicExchange_untilted`,
  `exists_codim2_saddle_heteroclinic`.

## Formalization notes

- `sec4_bifurcations.tex` (lines 15–21) omits `S = |μ| T_τ`, equating `H_canon = S * H_canon`
  (forcing `S = 1` when `H ≠ 0`) and writing `X' = -P, P' = -V_X` instead of `X' = -S P,
  P' = -S V_X` (Sec 5 uses `S ≈ 59.22`); also `H_reduced = (canonLambda / T_τ) * canonHam`.
  Witnessed by `sec4_eq_15_16_contradiction`, `sec4_eq_20_21_ne_corrected`,
  `sec4_erratum_explicit_heteroclinic_witness`, and `sec4_erratum_ode_witness_kappa_one`.
-/

@[expose] public section
namespace Papers.arxiv_2607_16188
open Polynomial

/-! ### 1. Canonical Parameters and Radical Identities -/

/-- Rescaled timescale parameter `S = |μ| * T_τ` in the canonical coordinates. -/
noncomputable def canonS (μ T_τ : ℝ) : ℝ := |μ| * T_τ
lemma canonS_def (μ T_τ : ℝ) : canonS μ T_τ = |μ| * T_τ := rfl
lemma canonS_pos {μ T_τ : ℝ} (hμ : μ ≠ 0) (hT : 0 < T_τ) : 0 < canonS μ T_τ :=
  mul_pos (abs_pos.mpr hμ) hT
lemma canonS_ne_zero {μ T_τ : ℝ} (hμ : μ ≠ 0) (hT : T_τ ≠ 0) : canonS μ T_τ ≠ 0 :=
  mul_ne_zero (abs_ne_zero.mpr hμ) hT
@[simp] lemma canonS_neg_mu (μ T_τ : ℝ) : canonS (-μ) T_τ = canonS μ T_τ := by simp [canonS]
/-- Canonical tracking stiffness parameter `κ = zetaTilde * β_c / μ^2`. -/
noncomputable def canonKappa (zetaTilde β_c μ : ℝ) : ℝ := zetaTilde * β_c / μ ^ 2
lemma canonKappa_def (z b m : ℝ) : canonKappa z b m = z * b / m ^ 2 := rfl
lemma canonKappa_nonneg {z b m : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) : 0 ≤ canonKappa z b m :=
  div_nonneg (mul_nonneg hz hb) (sq_nonneg m)
lemma canonKappa_pos {z b m : ℝ} (hz : 0 < z) (hb : 0 < b) (hm : m ≠ 0) :
    0 < canonKappa z b m := div_pos (mul_pos hz hb) (sq_pos_of_ne_zero hm)
@[simp] lemma canonKappa_neg_mu (z b m : ℝ) :
    canonKappa z b (-m) = canonKappa z b m := by simp [canonKappa]
/-- Canonical target state `X_c = √(-ν / μ) * A_star`. -/
noncomputable def canonXc (μ ν A_star : ℝ) : ℝ := Real.sqrt (-ν / μ) * A_star
lemma canonXc_def (μ ν A_star : ℝ) : canonXc μ ν A_star = Real.sqrt (-ν / μ) * A_star := rfl
@[simp] lemma canonXc_neg (μ ν A_star : ℝ) : canonXc (-μ) (-ν) A_star = canonXc μ ν A_star := by
  rw [canonXc, canonXc, neg_div_neg_eq]
/-- Canonical terminal penalty parameter `μ_b = β_c * chiTilde / |μ|`. -/
noncomputable def canonMub (β_c chiTilde μ : ℝ) : ℝ := β_c * chiTilde / |μ|
lemma canonMub_def (b c m : ℝ) : canonMub b c m = b * c / |m| := rfl
lemma canonMub_nonneg {b c m : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ canonMub b c m :=
  div_nonneg (mul_nonneg hb hc) (abs_nonneg m)
/-- Canonical Hamiltonian and Lagrangian scale factor `Λ = -(μ^3 * T_τ) / (ν * β_c)`. -/
noncomputable def canonLambda (μ ν β_c T_τ : ℝ) : ℝ := -(μ ^ 3 * T_τ) / (ν * β_c)
lemma canonLambda_def (μ ν β_c T_τ : ℝ) :
    canonLambda μ ν β_c T_τ = -(μ ^ 3 * T_τ) / (ν * β_c) := rfl
lemma mu_ne_zero_of_mul_neg {μ ν : ℝ} (hμν : μ * ν < 0) : μ ≠ 0 := fun h ↦ by simp [h] at hμν
lemma nu_ne_zero_of_mul_neg {μ ν : ℝ} (hμν : μ * ν < 0) : ν ≠ 0 := fun h ↦ by simp [h] at hμν
lemma neg_nu_div_mu_pos {μ ν : ℝ} (hμν : μ * ν < 0) : 0 < -ν / μ := by
  have hμ := mu_ne_zero_of_mul_neg hμν; rw [show -ν / μ = -(μ * ν) / μ ^ 2 by field_simp]
  exact div_pos (neg_pos.mpr hμν) (sq_pos_of_ne_zero hμ)
lemma neg_mu_div_nu_pos {μ ν : ℝ} (hμν : μ * ν < 0) : 0 < -μ / ν := by
  have hν := nu_ne_zero_of_mul_neg hμν; rw [show -μ / ν = -(μ * ν) / ν ^ 2 by field_simp]
  exact div_pos (neg_pos.mpr hμν) (sq_pos_of_ne_zero hν)
lemma neg_nu_div_mu_cube_pos {μ ν : ℝ} (hμν : μ * ν < 0) : 0 < -ν / μ ^ 3 := by
  have hμ := mu_ne_zero_of_mul_neg hμν; rw [show -ν / μ ^ 3 = (-ν / μ) / μ ^ 2 by field_simp]
  exact div_pos (neg_nu_div_mu_pos hμν) (sq_pos_of_ne_zero hμ)
lemma neg_mu_cube_div_nu_pos {μ ν : ℝ} (hμν : μ * ν < 0) : 0 < -μ ^ 3 / ν := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  rw [show -μ ^ 3 / ν = μ ^ 2 * (-μ / ν) by field_simp]
  exact mul_pos (sq_pos_of_ne_zero hμ) (neg_mu_div_nu_pos hμν)
lemma canonLambda_pos {μ ν β_c T_τ : ℝ} (hμν : μ * ν < 0) (hβ : 0 < β_c) (hT : 0 < T_τ) :
    0 < canonLambda μ ν β_c T_τ := by
  have hν := nu_ne_zero_of_mul_neg hμν
  rw [canonLambda, show -(μ ^ 3 * T_τ) / (ν * β_c) = (-μ ^ 3 / ν) * (T_τ / β_c) by field_simp]
  exact mul_pos (neg_mu_cube_div_nu_pos hμν) (div_pos hT hβ)
lemma canonLambda_div_T {μ ν β_c T_τ : ℝ} (hT : T_τ ≠ 0) :
    canonLambda μ ν β_c T_τ / T_τ = -(μ ^ 3) / (ν * β_c) := by rw [canonLambda]; field_simp
lemma canonLambda_div_T_alt {μ ν β_c T_τ : ℝ} (hμ : μ ≠ 0) (hT : T_τ ≠ 0) :
    canonLambda μ ν β_c T_τ / T_τ = μ ^ 4 / (-ν * μ * β_c) := by
  rw [canonLambda_div_T hT]; field_simp
private lemma sqrt_neg_mu_div_nu_mul {μ ν : ℝ} (hμν : μ * ν < 0) :
    Real.sqrt (-μ / ν) * Real.sqrt (-ν / μ) = 1 := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  rw [← Real.sqrt_mul (neg_mu_div_nu_pos hμν).le, show (-μ / ν) * (-ν / μ) = 1 by field_simp,
    Real.sqrt_one]
private lemma sqrt_neg_mu_cube_div_nu_mul {μ ν : ℝ} (hμν : μ * ν < 0) :
    Real.sqrt (-μ ^ 3 / ν) * Real.sqrt (-ν / μ ^ 3) = 1 := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  rw [← Real.sqrt_mul (neg_mu_cube_div_nu_pos hμν).le,
    show (-μ ^ 3 / ν) * (-ν / μ ^ 3) = 1 by field_simp, Real.sqrt_one]
private lemma sqrt_neg_nu_div_mu_cube_eq {μ ν : ℝ} (hμν : μ * ν < 0) :
    Real.sqrt (-ν / μ ^ 3) = Real.sqrt (-ν / μ) / |μ| := by
  have hμ := mu_ne_zero_of_mul_neg hμν
  rw [show -ν / μ ^ 3 = (-ν / μ) / μ ^ 2 by field_simp,
    Real.sqrt_div (neg_nu_div_mu_pos hμν).le, Real.sqrt_sq_eq_abs]
private lemma sqrt_neg_mu_cube_div_nu_eq {μ ν : ℝ} (hμν : μ * ν < 0) :
    Real.sqrt (-μ ^ 3 / ν) = |μ| * Real.sqrt (-μ / ν) := by
  have hν := nu_ne_zero_of_mul_neg hμν
  rw [show -μ ^ 3 / ν = μ ^ 2 * (-μ / ν) by field_simp,
    Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq_eq_abs]
private lemma mu_div_abs_eq_sign {μ : ℝ} (hμ : μ ≠ 0) : μ / |μ| = Real.sign μ := by
  obtain h | h := lt_or_gt_of_ne hμ
  · rw [abs_of_neg h, Real.sign_of_neg h, div_neg, div_self h.ne]
  · rw [abs_of_pos h, Real.sign_of_pos h, div_self h.ne']

/-! ### 2. Canonical Coordinate Transformation and Conformal Symplecticity -/

/-- Forward coordinate map `X = √(-ν / μ) * A`. -/
noncomputable def weakToCanonX (μ ν A : ℝ) : ℝ := Real.sqrt (-ν / μ) * A
/-- Forward momentum map `P = √(-ν / μ^3) * (β_c * Q - μ * A - ν * A^3)`. -/
noncomputable def weakToCanonP (μ ν β_c A Q : ℝ) : ℝ :=
  Real.sqrt (-ν / μ ^ 3) * (β_c * Q - μ * A - ν * A ^ 3)
/-- Inverse coordinate map `A = √(-μ / ν) * X`. -/
noncomputable def canonToWeakA (μ ν X : ℝ) : ℝ := Real.sqrt (-μ / ν) * X
/-- Inverse costate map recovering `Q` from `(X, P)`. -/
noncomputable def canonToWeakQ (μ ν β_c X P : ℝ) : ℝ :=
  (μ * canonToWeakA μ ν X + ν * canonToWeakA μ ν X ^ 3 + Real.sqrt (-μ ^ 3 / ν) * P) / β_c
lemma weakToCanonX_def (μ ν A : ℝ) : weakToCanonX μ ν A = Real.sqrt (-ν / μ) * A := rfl
lemma weakToCanonP_def (μ ν β_c A Q : ℝ) :
    weakToCanonP μ ν β_c A Q = Real.sqrt (-ν / μ ^ 3) * (β_c * Q - μ * A - ν * A ^ 3) := rfl
lemma canonToWeakA_def (μ ν X : ℝ) : canonToWeakA μ ν X = Real.sqrt (-μ / ν) * X := rfl
lemma canonToWeakQ_def (μ ν β_c X P : ℝ) : canonToWeakQ μ ν β_c X P =
    (μ * canonToWeakA μ ν X + ν * canonToWeakA μ ν X ^ 3 + Real.sqrt (-μ ^ 3 / ν) * P) / β_c := rfl
@[simp] lemma canonToWeakA_weakToCanonX {μ ν : ℝ} (hμν : μ * ν < 0) (A : ℝ) :
    canonToWeakA μ ν (weakToCanonX μ ν A) = A := by
  rw [canonToWeakA, weakToCanonX, ← mul_assoc, sqrt_neg_mu_div_nu_mul hμν, one_mul]
@[simp] lemma weakToCanonX_canonToWeakA {μ ν : ℝ} (hμν : μ * ν < 0) (X : ℝ) :
    weakToCanonX μ ν (canonToWeakA μ ν X) = X := by
  rw [weakToCanonX, canonToWeakA, ← mul_assoc, mul_comm (Real.sqrt (-ν / μ)),
    sqrt_neg_mu_div_nu_mul hμν, one_mul]
@[simp] lemma canonToWeakQ_weakToCanon {μ ν β_c : ℝ} (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (A Q : ℝ) :
    canonToWeakQ μ ν β_c (weakToCanonX μ ν A) (weakToCanonP μ ν β_c A Q) = Q := by
  rw [canonToWeakQ, canonToWeakA_weakToCanonX hμν, weakToCanonP, ← mul_assoc,
    sqrt_neg_mu_cube_div_nu_mul hμν, one_mul]; field_simp; ring
@[simp] lemma weakToCanonP_canonToWeak {μ ν β_c : ℝ} (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (X P : ℝ) :
    weakToCanonP μ ν β_c (canonToWeakA μ ν X) (canonToWeakQ μ ν β_c X P) = P := by
  rw [weakToCanonP, canonToWeakQ,
    show β_c * ((μ * canonToWeakA μ ν X + ν * canonToWeakA μ ν X ^ 3 +
      Real.sqrt (-μ ^ 3 / ν) * P) / β_c) - μ * canonToWeakA μ ν X -
      ν * canonToWeakA μ ν X ^ 3 = Real.sqrt (-μ ^ 3 / ν) * P by field_simp; ring,
    ← mul_assoc, mul_comm (Real.sqrt (-ν / μ ^ 3)), sqrt_neg_mu_cube_div_nu_mul hμν, one_mul]
lemma mu_canonToWeakA_add_nu_cube {μ ν : ℝ} (hμν : μ * ν < 0) (X : ℝ) :
    μ * canonToWeakA μ ν X + ν * canonToWeakA μ ν X ^ 3 =
      μ * Real.sqrt (-μ / ν) * (X - X ^ 3) := by
  have hν := nu_ne_zero_of_mul_neg hμν
  have hsq : Real.sqrt (-μ / ν) ^ 2 = -μ / ν := Real.sq_sqrt (neg_mu_div_nu_pos hμν).le
  rw [canonToWeakA, show μ * (Real.sqrt (-μ / ν) * X) + ν * (Real.sqrt (-μ / ν) * X) ^ 3 =
    μ * Real.sqrt (-μ / ν) * X + ν * Real.sqrt (-μ / ν) ^ 2 * Real.sqrt (-μ / ν) * X ^ 3 by ring,
    hsq]; field_simp; ring
lemma weakToCanonP_eq_sign {μ ν β_c : ℝ} (hμν : μ * ν < 0) (A Q : ℝ) :
    weakToCanonP μ ν β_c A Q = (β_c / |μ|) * Real.sqrt (-ν / μ) * Q -
      Real.sign μ * (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3) := by
  have hμ := mu_ne_zero_of_mul_neg hμν
  have hdrift : μ * A + ν * A ^ 3 =
      μ * Real.sqrt (-μ / ν) * (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3) := by
    conv_lhs => rw [← canonToWeakA_weakToCanonX hμν A]
    exact mu_canonToWeakA_add_nu_cube hμν (weakToCanonX μ ν A)
  have hmul : Real.sqrt (-ν / μ) * Real.sqrt (-μ / ν) = 1 := by
    rw [mul_comm]; exact sqrt_neg_mu_div_nu_mul hμν
  rw [weakToCanonP, sqrt_neg_nu_div_mu_cube_eq hμν,
    show β_c * Q - μ * A - ν * A ^ 3 = β_c * Q - (μ * A + ν * A ^ 3) by ring, hdrift, mul_sub,
    show Real.sqrt (-ν / μ) / |μ| * (μ * Real.sqrt (-μ / ν) *
        (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3)) = (μ / |μ|) * (Real.sqrt (-ν / μ) *
        Real.sqrt (-μ / ν)) * (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3) by ring,
    mu_div_abs_eq_sign hμ, hmul, mul_one]; ring
lemma weakToCanonP_supercritical {μ ν β_c : ℝ} (hμ : 0 < μ) (hν : ν < 0) (A Q : ℝ) :
    weakToCanonP μ ν β_c A Q =
      (β_c / μ) * Real.sqrt (-ν / μ) * Q - (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3) := by
  rw [weakToCanonP_eq_sign (mul_neg_of_pos_of_neg hμ hν), abs_of_pos hμ,
    Real.sign_of_pos hμ, one_mul]
lemma weakToCanonP_subcritical {μ ν β_c : ℝ} (hμ : μ < 0) (hν : 0 < ν) (A Q : ℝ) :
    weakToCanonP μ ν β_c A Q =
      (β_c / (-μ)) * Real.sqrt (-ν / μ) * Q + (weakToCanonX μ ν A - weakToCanonX μ ν A ^ 3) := by
  rw [weakToCanonP_eq_sign (mul_neg_of_neg_of_pos hμ hν), abs_of_neg hμ, Real.sign_of_neg hμ]; ring

/-- Terminal boundary condition equivalence between `(A, Q)` and `(X, P)` frames. -/
theorem terminal_bc_iff {μ ν β_c chiTilde A_star A Q : ℝ}
    (hμν : μ * ν < 0) (hβ : β_c ≠ 0) :
    weakToCanonP μ ν β_c A Q =
        canonMub β_c chiTilde μ * (weakToCanonX μ ν A - canonXc μ ν A_star) -
          Real.sign μ * weakToCanonX μ ν A * (1 - weakToCanonX μ ν A ^ 2) ↔
      Q = chiTilde * (A - A_star) := by
  have hμ := mu_ne_zero_of_mul_neg hμν
  have hfactor : β_c / |μ| * Real.sqrt (-ν / μ) ≠ 0 := mul_ne_zero
    (div_ne_zero hβ (abs_ne_zero.mpr hμ)) (Real.sqrt_pos.mpr (neg_nu_div_mu_pos hμν)).ne'
  rw [weakToCanonP_eq_sign hμν, canonMub, canonXc, weakToCanonX,
    show β_c * chiTilde / |μ| * (Real.sqrt (-ν / μ) * A - Real.sqrt (-ν / μ) * A_star) -
        Real.sign μ * (Real.sqrt (-ν / μ) * A) * (1 - (Real.sqrt (-ν / μ) * A) ^ 2) =
      (β_c / |μ| * Real.sqrt (-ν / μ)) * (chiTilde * (A - A_star)) -
        Real.sign μ * (Real.sqrt (-ν / μ) * A - (Real.sqrt (-ν / μ) * A) ^ 3) by ring,
    sub_left_inj, mul_eq_mul_left_iff]; simp [hfactor]

/-- Jacobian matrix of `(A, Q) ↦ (X, P)` at `A`. -/
noncomputable def canonTransformJac (μ ν β_c A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (-ν / μ), 0;
    -Real.sqrt (-ν / μ ^ 3) * (μ + 3 * ν * A ^ 2), β_c * Real.sqrt (-ν / μ ^ 3)]

/-- Conformal symplecticity factor: `det D(X, P)/D(A, Q) = S / Λ = -ν * β_c / (μ * |μ|)`. -/
theorem canonTransformJac_det {μ ν β_c T_τ : ℝ}
    (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (hT : T_τ ≠ 0) (A : ℝ) :
    (canonTransformJac μ ν β_c A).det = canonS μ T_τ / canonLambda μ ν β_c T_τ := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  have hsq : Real.sqrt (-ν / μ) ^ 2 = -ν / μ := Real.sq_sqrt (neg_nu_div_mu_pos hμν).le
  rw [canonTransformJac, Matrix.det_fin_two_of, sqrt_neg_nu_div_mu_cube_eq hμν, canonS, canonLambda,
    show Real.sqrt (-ν / μ) * (β_c * (Real.sqrt (-ν / μ) / |μ|)) -
      0 * (-(Real.sqrt (-ν / μ) / |μ|) * (μ + 3 * ν * A ^ 2)) =
      (β_c / |μ|) * Real.sqrt (-ν / μ) ^ 2 by ring, hsq]
  have habs : |μ| ^ 2 = μ ^ 2 := sq_abs μ; field_simp; nlinarith [habs]

/-! ### 3. Canonical Potential, Reduced Hamiltonian, and ODE Equivalence -/

/-- Untilted double-well potential `V₀(X) = (1/2) * (X - X^3)^2`. -/
noncomputable def canonPotentialV0 (X : ℝ) : ℝ := (1 / 2) * (X - X ^ 3) ^ 2
/-- Quadratic tracking tilt `V₁(X_c, X) = (1/2) * (X - X_c)^2`. -/
noncomputable def canonPotentialV1 (X_c X : ℝ) : ℝ := (1 / 2) * (X - X_c) ^ 2
/-- Canonical potential `V(X; κ, X_c) = (κ / 2) * (X - X_c)^2 + (1/2) * (X - X^3)^2`. -/
noncomputable def canonPotential (κ X_c X : ℝ) : ℝ :=
  (κ / 2) * (X - X_c) ^ 2 + (1 / 2) * (X - X ^ 3) ^ 2
lemma canonPotential_def (κ X_c X : ℝ) :
    canonPotential κ X_c X = (κ / 2) * (X - X_c) ^ 2 + (1 / 2) * (X - X ^ 3) ^ 2 := rfl
lemma canonPotential_eq_split (κ X_c X : ℝ) :
    canonPotential κ X_c X = canonPotentialV0 X + κ * canonPotentialV1 X_c X := by
  rw [canonPotential, canonPotentialV0, canonPotentialV1]; ring
/-- Dimensionless canonical Hamiltonian `H_canon(X, P) = -(1/2) * P^2 + V(X; κ, X_c)`. -/
noncomputable def canonHam (κ X_c X P : ℝ) : ℝ := -(1 / 2) * P ^ 2 + canonPotential κ X_c X
lemma canonHam_def (κ X_c X P : ℝ) :
    canonHam κ X_c X P = -(1 / 2) * P ^ 2 + canonPotential κ X_c X := rfl
/-- Rescaled canonical flow Hamiltonian `S * H_canon(X, P)`. -/
noncomputable def canonFlowHam (κ X_c S X P : ℝ) : ℝ := S * canonHam κ X_c X P
lemma canonFlowHam_def (κ X_c S X P : ℝ) :
    canonFlowHam κ X_c S X P = S * canonHam κ X_c X P := rfl
/-- Weak-regime reduced Hamiltonian in `(A, Q)` coordinates. -/
noncomputable def weakReducedHam (μ ν β_c zetaTilde A_star A Q : ℝ) : ℝ :=
  (zetaTilde / 2) * (A - A_star) ^ 2 - (β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3)
lemma weakReducedHam_def (μ ν β_c z A_star A Q : ℝ) : weakReducedHam μ ν β_c z A_star A Q =
    (z / 2) * (A - A_star) ^ 2 - (β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3) := rfl
/-- First derivative `V_X(X; κ, X_c) = κ * (X - X_c) + (X - X^3) * (1 - 3 * X^2)`. -/
noncomputable def canonPotentialDeriv (κ X_c X : ℝ) : ℝ :=
  κ * (X - X_c) + (X - X ^ 3) * (1 - 3 * X ^ 2)
lemma canonPotentialDeriv_def (κ X_c X : ℝ) :
    canonPotentialDeriv κ X_c X = κ * (X - X_c) + (X - X ^ 3) * (1 - 3 * X ^ 2) := rfl
/-- Second derivative `V_XX(X; κ) = κ + (1 - 3 * X^2)^2 - 6 * X * (X - X^3)`. -/
noncomputable def canonPotentialSecondDeriv (κ X : ℝ) : ℝ :=
  κ + (1 - 3 * X ^ 2) ^ 2 - 6 * X * (X - X ^ 3)
lemma canonPotentialSecondDeriv_def (κ X : ℝ) :
    canonPotentialSecondDeriv κ X = κ + (1 - 3 * X ^ 2) ^ 2 - 6 * X * (X - X ^ 3) := rfl
/-- Third derivative `V_XXX(X) = 12 * X * (5 * X^2 - 2)`. -/
noncomputable def canonPotentialThirdDeriv (X : ℝ) : ℝ := 12 * X * (5 * X ^ 2 - 2)
lemma canonPotentialThirdDeriv_def (X : ℝ) :
    canonPotentialThirdDeriv X = 12 * X * (5 * X ^ 2 - 2) := rfl
lemma canonPotentialDeriv_expanded (κ X_c X : ℝ) :
    canonPotentialDeriv κ X_c X = 3 * X ^ 5 - 4 * X ^ 3 + (1 + κ) * X - κ * X_c := by
  rw [canonPotentialDeriv]; ring
lemma canonPotentialSecondDeriv_expanded (κ X : ℝ) :
    canonPotentialSecondDeriv κ X = 15 * X ^ 4 - 12 * X ^ 2 + (1 + κ) := by
  rw [canonPotentialSecondDeriv]; ring
lemma hasDerivAt_canonPotential (κ X_c X : ℝ) :
    HasDerivAt (canonPotential κ X_c) (canonPotentialDeriv κ X_c X) X := by
  have h1 := (((hasDerivAt_id' X).sub_const X_c).fun_pow 2).const_mul (κ / 2)
  have h2 := (((hasDerivAt_id' X).fun_sub ((hasDerivAt_id' X).fun_pow 3)).fun_pow 2).const_mul
    (1 / 2)
  refine ((h1.fun_add h2).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl); rw [canonPotentialDeriv]; ring
@[simp] lemma deriv_canonPotential (κ X_c X : ℝ) :
    deriv (canonPotential κ X_c) X = canonPotentialDeriv κ X_c X :=
  (hasDerivAt_canonPotential κ X_c X).deriv
lemma hasDerivAt_canonPotentialDeriv (κ X_c X : ℝ) :
    HasDerivAt (canonPotentialDeriv κ X_c) (canonPotentialSecondDeriv κ X) X := by
  have h1 := ((hasDerivAt_id' X).sub_const X_c).const_mul κ
  have h2 := (hasDerivAt_id' X).fun_sub ((hasDerivAt_id' X).fun_pow 3)
  have h3 := (hasDerivAt_const X 1).fun_sub (((hasDerivAt_id' X).fun_pow 2).const_mul 3)
  refine ((h1.fun_add (h2.fun_mul h3)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl); rw [canonPotentialSecondDeriv]; ring
@[simp] lemma deriv_canonPotentialDeriv (κ X_c X : ℝ) :
    deriv (canonPotentialDeriv κ X_c) X = canonPotentialSecondDeriv κ X :=
  (hasDerivAt_canonPotentialDeriv κ X_c X).deriv
lemma hasDerivAt_canonPotentialSecondDeriv (κ X : ℝ) :
    HasDerivAt (canonPotentialSecondDeriv κ) (canonPotentialThirdDeriv X) X := by
  have h4 := ((hasDerivAt_id' X).fun_pow 4).const_mul 15
  have h2 := ((hasDerivAt_id' X).fun_pow 2).const_mul 12
  refine (((h4.fun_sub h2).add_const (1 + κ)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ canonPotentialSecondDeriv_expanded κ x)
  rw [canonPotentialThirdDeriv]; ring
@[simp] lemma deriv_canonPotentialSecondDeriv (κ X : ℝ) :
    deriv (canonPotentialSecondDeriv κ) X = canonPotentialThirdDeriv X :=
  (hasDerivAt_canonPotentialSecondDeriv κ X).deriv

/-- Exact Hamiltonian transformation identity `H_reduced = -(μ^3 / (ν * β_c)) * H_canon`. -/
theorem weakReducedHam_eq_canonHam {μ ν β_c zetaTilde A_star : ℝ}
    (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (A Q : ℝ) :
    weakReducedHam μ ν β_c zetaTilde A_star A Q = -(μ ^ 3 / (ν * β_c)) * canonHam
      (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (weakToCanonX μ ν A)
      (weakToCanonP μ ν β_c A Q) := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  have hsqX := Real.sq_sqrt (neg_nu_div_mu_pos hμν).le
  have hsqP := Real.sq_sqrt (neg_nu_div_mu_cube_pos hμν).le
  rw [canonHam, canonPotential, weakToCanonP, weakToCanonX, canonXc, canonKappa, weakReducedHam,
    show (Real.sqrt (-ν / μ ^ 3) * (β_c * Q - μ * A - ν * A ^ 3)) ^ 2 =
      Real.sqrt (-ν / μ ^ 3) ^ 2 * (β_c * Q - (μ * A + ν * A ^ 3)) ^ 2 by ring,
    show (Real.sqrt (-ν / μ) * A - Real.sqrt (-ν / μ) * A_star) ^ 2 =
      Real.sqrt (-ν / μ) ^ 2 * (A - A_star) ^ 2 by ring,
    show (Real.sqrt (-ν / μ) * A - (Real.sqrt (-ν / μ) * A) ^ 3) ^ 2 =
      Real.sqrt (-ν / μ) ^ 2 * (A - Real.sqrt (-ν / μ) ^ 2 * A ^ 3) ^ 2 by ring,
    hsqP, hsqX]; field_simp; ring

theorem weakReducedHam_eq_canonLambda_div_T {μ ν β_c zetaTilde A_star T_τ : ℝ}
    (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (hT : T_τ ≠ 0) (A Q : ℝ) :
    weakReducedHam μ ν β_c zetaTilde A_star A Q = (canonLambda μ ν β_c T_τ / T_τ) * canonHam
      (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (weakToCanonX μ ν A)
      (weakToCanonP μ ν β_c A Q) := by
  rw [canonLambda_div_T hT, neg_div]; exact weakReducedHam_eq_canonHam hμν hβ A Q

theorem weakReducedHam_canonToWeak {μ ν β_c zetaTilde A_star : ℝ}
    (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (X P : ℝ) :
    weakReducedHam μ ν β_c zetaTilde A_star (canonToWeakA μ ν X) (canonToWeakQ μ ν β_c X P) =
      -(μ ^ 3 / (ν * β_c)) * canonHam (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) X P := by
  rw [weakReducedHam_eq_canonHam hμν hβ, weakToCanonX_canonToWeakA hμν,
    weakToCanonP_canonToWeak hμν hβ]

/-- Forward implication: a weak-regime ODE solution transforms to a canonical ODE solution. -/
theorem hasDerivAt_canon_of_weak {μ ν β_c zetaTilde A_star T_τ : ℝ}
    {A Q X P : ℝ → ℝ} (hμν : μ * ν < 0) (hX : ∀ t, X t = weakToCanonX μ ν (A (T_τ * t)))
    (hP : ∀ t, P t = weakToCanonP μ ν β_c (A (T_τ * t)) (Q (T_τ * t))) {s : ℝ}
    (hA' : HasDerivAt A (μ * A (T_τ * s) + ν * A (T_τ * s) ^ 3 - β_c * Q (T_τ * s))
      (T_τ * s))
    (hQ' : HasDerivAt Q (zetaTilde * (A_star - A (T_τ * s)) -
      3 * ν * A (T_τ * s) ^ 2 * Q (T_τ * s) - μ * Q (T_τ * s)) (T_τ * s)) :
    HasDerivAt X (-canonS μ T_τ * P s) s ∧ HasDerivAt P (-canonS μ T_τ *
      canonPotentialDeriv (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (X s)) s := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  have hτ : HasDerivAt (fun t : ℝ ↦ T_τ * t) T_τ s := by
    simpa using (hasDerivAt_id' s).const_mul T_τ
  have hAs := hA'.comp s hτ; have hQs := hQ'.comp s hτ
  refine ⟨?_, ?_⟩
  · rw [show X = fun t ↦ Real.sqrt (-ν / μ) * A (T_τ * t) from funext hX]
    refine (hAs.const_mul (Real.sqrt (-ν / μ))).congr_deriv ?_
    rw [hP s, weakToCanonP, canonS, sqrt_neg_nu_div_mu_cube_eq hμν]
    have habs : |μ| ≠ 0 := abs_ne_zero.mpr hμ; field_simp; ring
  · rw [show P = fun t ↦ Real.sqrt (-ν / μ ^ 3) *
        (β_c * Q (T_τ * t) - μ * A (T_τ * t) - ν * A (T_τ * t) ^ 3) from funext hP]
    refine ((((hQs.const_mul β_c).fun_sub (hAs.const_mul μ)).fun_sub
      ((hAs.fun_pow 3).const_mul ν)).const_mul (Real.sqrt (-ν / μ ^ 3))).congr_deriv ?_
    rw [hX s, weakToCanonX, canonS, canonPotentialDeriv, canonKappa, canonXc,
      sqrt_neg_nu_div_mu_cube_eq hμν]
    have hsq := Real.sq_sqrt (neg_nu_div_mu_pos hμν).le
    rw [show (Real.sqrt (-ν / μ) * A (T_τ * s)) ^ 3 =
        Real.sqrt (-ν / μ) ^ 2 * Real.sqrt (-ν / μ) * A (T_τ * s) ^ 3 by ring,
      show (Real.sqrt (-ν / μ) * A (T_τ * s)) ^ 2 =
        Real.sqrt (-ν / μ) ^ 2 * A (T_τ * s) ^ 2 by ring, hsq]
    have hdiv : |μ| ≠ 0 := abs_ne_zero.mpr hμ; norm_num; field_simp; rw [sq_abs μ]; ring

/-- Reverse implication: a canonical ODE solution pulls back to a weak-regime ODE solution. -/
theorem hasDerivAt_weak_of_canon {μ ν β_c zetaTilde A_star T_τ : ℝ}
    {A Q X P : ℝ → ℝ} (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (hT : T_τ ≠ 0)
    (hX : ∀ t, X t = weakToCanonX μ ν (A (T_τ * t)))
    (hP : ∀ t, P t = weakToCanonP μ ν β_c (A (T_τ * t)) (Q (T_τ * t))) {s : ℝ}
    (hX' : HasDerivAt X (-canonS μ T_τ * P s) s) (hP' : HasDerivAt P (-canonS μ T_τ *
      canonPotentialDeriv (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (X s)) s) :
    HasDerivAt A (μ * A (T_τ * s) + ν * A (T_τ * s) ^ 3 - β_c * Q (T_τ * s)) (T_τ * s) ∧
      HasDerivAt Q (zetaTilde * (A_star - A (T_τ * s)) -
        3 * ν * A (T_τ * s) ^ 2 * Q (T_τ * s) - μ * Q (T_τ * s)) (T_τ * s) := by
  have hμ := mu_ne_zero_of_mul_neg hμν; have hν := nu_ne_zero_of_mul_neg hμν
  have hA_val : ∀ τ, canonToWeakA μ ν (X (τ / T_τ)) = A τ := fun τ ↦ by
    rw [hX (τ / T_τ), mul_div_cancel₀ τ hT, canonToWeakA_weakToCanonX hμν]
  have hQ_fn : Q = fun τ ↦
      (μ * A τ + ν * A τ ^ 3 + Real.sqrt (-μ ^ 3 / ν) * P (τ / T_τ)) / β_c := by
    ext τ; rw [show Q τ = canonToWeakQ μ ν β_c (X (τ / T_τ)) (P (τ / T_τ)) by
      rw [hX (τ / T_τ), hP (τ / T_τ), mul_div_cancel₀ τ hT, canonToWeakQ_weakToCanon hμν hβ],
      canonToWeakQ, hA_val τ]
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / T_τ) T_τ⁻¹ (T_τ * s) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' (T_τ * s)).mul_const T_τ⁻¹
  have hXs := hX'.comp_of_eq (T_τ * s) hdiv (mul_div_cancel_left₀ s hT).symm
  have hPs := hP'.comp_of_eq (T_τ * s) hdiv (mul_div_cancel_left₀ s hT).symm
  have hAd : HasDerivAt A (Real.sqrt (-μ / ν) * ((-canonS μ T_τ * P s) * T_τ⁻¹)) (T_τ * s) := by
    rw [show A = fun τ ↦ canonToWeakA μ ν (X (τ / T_τ)) from funext fun τ ↦ (hA_val τ).symm]
    exact hXs.const_mul (Real.sqrt (-μ / ν))
  have hP_eq : Real.sqrt (-μ ^ 3 / ν) * P s =
      β_c * Q (T_τ * s) - μ * A (T_τ * s) - ν * A (T_τ * s) ^ 3 := by
    rw [hP s, weakToCanonP, ← mul_assoc, sqrt_neg_mu_cube_div_nu_mul hμν, one_mul]
  have h1 : Real.sqrt (-μ / ν) * (-canonS μ T_τ * P s * T_τ⁻¹) =
      μ * A (T_τ * s) + ν * A (T_τ * s) ^ 3 - β_c * Q (T_τ * s) := by
    rw [canonS, show Real.sqrt (-μ / ν) * (-(|μ| * T_τ) * P s * T_τ⁻¹) =
        -(T_τ * T_τ⁻¹) * ((|μ| * Real.sqrt (-μ / ν)) * P s) by ring,
      ← sqrt_neg_mu_cube_div_nu_eq hμν, mul_inv_cancel₀ hT, hP_eq]; ring
  refine ⟨hAd.congr_deriv h1, ?_⟩
  have hAd3 : HasDerivAt (fun x ↦ A x ^ 3) (3 * A (T_τ * s) ^ 2 *
      (Real.sqrt (-μ / ν) * (-canonS μ T_τ * P s * T_τ⁻¹))) (T_τ * s) :=
    (hAd.fun_pow 3).congr_deriv (by norm_num)
  have hQder := (((hAd.const_mul μ).fun_add (hAd3.const_mul ν)).fun_add
    (hPs.const_mul (Real.sqrt (-μ ^ 3 / ν)))).div_const β_c
  dsimp only [Function.comp_apply] at hQder
  rw [← hQ_fn] at hQder; refine hQder.congr_deriv ?_
  have hsq := Real.sq_sqrt (neg_nu_div_mu_pos hμν).le
  have h2 : Real.sqrt (-μ ^ 3 / ν) * (-canonS μ T_τ * canonPotentialDeriv
        (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (X s) * T_τ⁻¹) =
      -(β_c * zetaTilde * (A (T_τ * s) - A_star) +
        μ * (μ + 3 * ν * A (T_τ * s) ^ 2) * (A (T_τ * s) - (-ν / μ) * A (T_τ * s) ^ 3)) := by
    rw [canonS, sqrt_neg_mu_cube_div_nu_eq hμν, canonPotentialDeriv, canonKappa, canonXc,
      hX s, weakToCanonX]; let sv := Real.sqrt (-ν / μ)
    calc |μ| * Real.sqrt (-μ / ν) * (-(|μ| * T_τ) * (zetaTilde * β_c / μ ^ 2 *
            (sv * A (T_τ * s) - sv * A_star) + (sv * A (T_τ * s) - (sv * A (T_τ * s)) ^ 3) *
            (1 - 3 * (sv * A (T_τ * s)) ^ 2)) * T_τ⁻¹)
        = -(T_τ * T_τ⁻¹) * |μ| ^ 2 * (Real.sqrt (-μ / ν) * sv) *
            (zetaTilde * β_c / μ ^ 2 * (A (T_τ * s) - A_star) +
              (A (T_τ * s) - sv ^ 2 * A (T_τ * s) ^ 3) *
                (1 - 3 * sv ^ 2 * A (T_τ * s) ^ 2)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hT, sq_abs, sqrt_neg_mu_div_nu_mul hμν, hsq]; field_simp; ring
  rw [show μ * (Real.sqrt (-μ / ν) * (-canonS μ T_τ * P s * T_τ⁻¹)) +
      ν * (3 * A (T_τ * s) ^ 2 * (Real.sqrt (-μ / ν) * (-canonS μ T_τ * P s * T_τ⁻¹))) =
      (μ + 3 * ν * A (T_τ * s) ^ 2) *
        (Real.sqrt (-μ / ν) * (-canonS μ T_τ * P s * T_τ⁻¹)) by ring, h1, h2]
  field_simp; ring

/-- Full ODE equivalence between the weak-regime `(A, Q)` system and canonical `(X, P)` flow. -/
theorem hasDerivAt_canon_iff_weak {μ ν β_c zetaTilde A_star T_τ : ℝ}
    {A Q X P : ℝ → ℝ} (hμν : μ * ν < 0) (hβ : β_c ≠ 0) (hT : T_τ ≠ 0)
    (hX : ∀ t, X t = weakToCanonX μ ν (A (T_τ * t)))
    (hP : ∀ t, P t = weakToCanonP μ ν β_c (A (T_τ * t)) (Q (T_τ * t))) (s : ℝ) :
    (HasDerivAt X (-canonS μ T_τ * P s) s ∧ HasDerivAt P (-canonS μ T_τ *
      canonPotentialDeriv (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (X s)) s) ↔
    (HasDerivAt A (μ * A (T_τ * s) + ν * A (T_τ * s) ^ 3 - β_c * Q (T_τ * s)) (T_τ * s) ∧
      HasDerivAt Q (zetaTilde * (A_star - A (T_τ * s)) -
        3 * ν * A (T_τ * s) ^ 2 * Q (T_τ * s) - μ * Q (T_τ * s)) (T_τ * s)) :=
  ⟨fun h ↦ hasDerivAt_weak_of_canon hμν hβ hT hX hP h.1 h.2,
    fun h ↦ hasDerivAt_canon_of_weak hμν hX hP h.1 h.2⟩

/-- Second-order Euler–Lagrange equation `X''(s) = S^2 * V_X(X(s))` on an open interval. -/
theorem hasDerivAt_deriv_canon_eq_second_order {S κ X_c a b : ℝ} {X P : ℝ → ℝ}
    (hode : ∀ s ∈ Set.Ioo a b,
      HasDerivAt X (-S * P s) s ∧ HasDerivAt P (-S * canonPotentialDeriv κ X_c (X s)) s)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (deriv X) (S ^ 2 * canonPotentialDeriv κ X_c (X s)) s := by
  have heq : (fun t ↦ -S * P t) =ᶠ[nhds s] deriv X := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht; exact (hode t ht).1.deriv.symm
  convert ((hode s hs).2.const_mul (-S)).congr_of_eventuallyEq heq.symm using 1; ring
theorem canonHam_deriv_eq_zero {S κ X_c : ℝ} {X P : ℝ → ℝ} {s : ℝ}
    (hX : HasDerivAt X (-S * P s) s) (hP : HasDerivAt P (-S * canonPotentialDeriv κ X_c (X s)) s) :
    HasDerivAt (fun t ↦ canonHam κ X_c (X t) (P t)) 0 s := by
  refine ((((hP.fun_pow 2).const_mul (-(1 / 2))).fun_add
    ((hasDerivAt_canonPotential κ X_c (X s)).comp s hX)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (canonHam_def κ X_c (X t) (P t)).symm); norm_num; ring

/-- Conservation of the canonical Hamiltonian along solutions on `[a, b]`. -/
theorem canonHam_const_on_Icc {S κ X_c a b : ℝ} {X P : ℝ → ℝ}
    (hode : ∀ s ∈ Set.Icc a b,
      HasDerivAt X (-S * P s) s ∧ HasDerivAt P (-S * canonPotentialDeriv κ X_c (X s)) s)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    canonHam κ X_c (X s) (P s) = canonHam κ X_c (X a) (P a) := by
  obtain rfl | hlt := eq_or_lt_of_le hs.1; · rfl
  let f : ℝ → ℝ := fun t ↦ canonHam κ X_c (X t) (P t)
  have hder : ∀ t ∈ Set.Icc a s, HasDerivAt f 0 t := fun t ht ↦ canonHam_deriv_eq_zero
    (hode t ⟨ht.1, ht.2.trans hs.2⟩).1 (hode t ⟨ht.1, ht.2.trans hs.2⟩).2
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-! ### 4. Section 4 Erratum Witnesses (`S` Prefactor Omission) -/

/-- Algebraic contradiction in the unscaled identity `H_canon = S * H_canon` when `S ≠ 1`. -/
theorem sec4_eq_15_16_contradiction {S κ X_c X P : ℝ} (hS : S ≠ 1)
    (heq : canonHam κ X_c X P = S * canonHam κ X_c X P) : canonHam κ X_c X P = 0 :=
  (mul_eq_zero.mp (show (1 - S) * canonHam κ X_c X P = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hS.symm)
theorem sec4_eq_15_16_counterexample :
    canonHam 1 0 0 1 ≠ (2 : ℝ) * canonHam 1 0 0 1 := by norm_num [canonHam, canonPotential]

/-- Nontrivial solutions of the rescaled ODE with `S ≠ 1` violate the unscaled ODE. -/
theorem sec4_eq_20_21_ne_corrected {S κ X_c : ℝ} {X P : ℝ → ℝ} {s : ℝ} (hS : S ≠ 1)
    (hX : HasDerivAt X (-S * P s) s) (hP : HasDerivAt P (-S * canonPotentialDeriv κ X_c (X s)) s)
    (hne : P s ≠ 0 ∨ canonPotentialDeriv κ X_c (X s) ≠ 0) :
    ¬ (HasDerivAt X (-P s) s ∧ HasDerivAt P (-canonPotentialDeriv κ X_c (X s)) s) := by
  rintro ⟨hX', hP'⟩
  rcases hne with hPs | hVx
  · have := hX.unique hX'
    exact hPs ((mul_eq_zero.mp (show (1 - S) * P s = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hS.symm))
  · have := hP.unique hP'
    exact hVx ((mul_eq_zero.mp (show (1 - S) * canonPotentialDeriv κ X_c (X s) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr hS.symm))

/-- Explicit global closed-form solution for `S = 2, κ = 0, X_c = 0` violating `X' = -P`. -/
theorem sec4_erratum_explicit_heteroclinic_witness :
    let X : ℝ → ℝ := fun s ↦ (Real.sqrt (1 + Real.exp (-4 * s)))⁻¹
    let P : ℝ → ℝ := fun s ↦
      -(Real.exp (-4 * s)) / ((1 + Real.exp (-4 * s)) * Real.sqrt (1 + Real.exp (-4 * s)))
    (∀ s : ℝ, HasDerivAt X (-2 * P s) s ∧
      HasDerivAt P (-2 * canonPotentialDeriv 0 0 (X s)) s) ∧ ¬ HasDerivAt X (-P 0) 0 := by
  intro X P
  have hXder : ∀ s : ℝ, HasDerivAt X (-2 * P s) s := fun s ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-4 * t)) (-4 * Real.exp (-4 * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id' s).const_mul (-4)).exp).const_add 1
    have hpos : 0 < 1 + Real.exp (-4 * s) := by positivity
    refine ((hu.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
    have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.exp (-(4 * s)) by positivity)
    simp only [P]; field_simp; rw [hsq2]; ring
  have hPeq : ∀ s : ℝ, P s = -(X s - X s ^ 3) := fun s ↦ by
    have hpos : 0 < 1 + Real.exp (-4 * s) := by positivity
    have hsq_ne : Real.sqrt (1 + Real.exp (-4 * s)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.exp (-(4 * s)) by positivity)
    simp only [X, P]; field_simp; rw [hsq2]; ring
  refine ⟨fun s ↦ ⟨hXder s, ?_⟩, fun hbad ↦ ?_⟩
  · rw [show P = fun t ↦ -(X t - X t ^ 3) from funext hPeq]
    refine (((hXder s).fun_sub ((hXder s).fun_pow 3)).neg).congr_deriv ?_
    rw [canonPotentialDeriv, hPeq s]; norm_num; ring
  · have := (hXder 0).unique hbad
    have hP0 : P 0 < 0 := by
      dsimp [P]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (by positivity)
    linarith

/-- Local ODE witness at `S = 2, κ = 1, X_c = 0` via Picard–Lindelöf. -/
theorem sec4_erratum_ode_witness_kappa_one :
    ∃ (X P : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ X 0 = 0 ∧ P 0 = 1 ∧
      (∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt X (-2 * P s) s ∧
        HasDerivAt P (-2 * canonPotentialDeriv 1 0 (X s)) s) ∧
      ¬ HasDerivAt X (-P 0) 0 ∧ canonHam 1 0 (X 0) (P 0) ≠ 2 * canonHam 1 0 (X 0) (P 0) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-2 * p.2, -2 * canonPotentialDeriv 1 0 p.1)
  have hf2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -2 * canonPotentialDeriv 1 0 p.1) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      -2 * (1 * (p.1 - 0) + (p.1 - p.1 ^ 3) * (1 - 3 * p.1 ^ 2))); fun_prop
  have hf : ContDiffAt ℝ 1 f (0, 1) := ((contDiff_const.mul contDiff_snd).prodMk hf2).contDiffAt
  obtain ⟨γ, hγ0, ε, hε, hode⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let X : ℝ → ℝ := Prod.fst ∘ γ; let P : ℝ → ℝ := Prod.snd ∘ γ
  have hX0 : X 0 = 0 := congrArg Prod.fst hγ0; have hP0 : P 0 = 1 := congrArg Prod.snd hγ0
  have hode_pair : ∀ s ∈ Set.Ioo (-ε) ε,
      HasDerivAt X (-2 * P s) s ∧ HasDerivAt P (-2 * canonPotentialDeriv 1 0 (X s)) s := fun s hs ↦
    let h := hode s (by simpa using hs)
    ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s h,
      (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s h⟩
  refine ⟨X, P, ε, hε, hX0, hP0, hode_pair, fun hbad ↦ ?_, ?_⟩
  · have := (hode_pair 0 ⟨neg_lt_zero.mpr hε, hε⟩).1.unique hbad; linarith [hP0]
  · rw [hX0, hP0]; norm_num [canonHam, canonPotential]

/-! ### 5. Linearization, Spectral Classification, and `Real.sign μ` Invariance -/

/-- Jacobian matrix of `(X, P) ↦ (-S P, -S V_X(X))` at `(X, 0)`. -/
noncomputable def canonFlowJacobian (S κ X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -S; -S * canonPotentialSecondDeriv κ X, 0]
lemma canonFlowJacobian_def (S κ X : ℝ) :
    canonFlowJacobian S κ X = !![0, -S; -S * canonPotentialSecondDeriv κ X, 0] := rfl
@[simp] lemma canonFlowJacobian_trace (S κ X : ℝ) : (canonFlowJacobian S κ X).trace = 0 := by
  simp [canonFlowJacobian, Matrix.trace, Matrix.diag]
@[simp] lemma canonFlowJacobian_det (S κ X : ℝ) :
    (canonFlowJacobian S κ X).det = -(S ^ 2 * canonPotentialSecondDeriv κ X) := by
  rw [canonFlowJacobian, Matrix.det_fin_two_of]; ring
lemma canonFlowJacobian_charpoly (S κ X : ℝ) : (canonFlowJacobian S κ X).charpoly =
    Polynomial.X ^ 2 - Polynomial.C (S ^ 2 * canonPotentialSecondDeriv κ X) := by
  rw [Matrix.charpoly_fin_two, canonFlowJacobian_trace, canonFlowJacobian_det]
  simp [sub_eq_add_neg]
lemma canonFlowJacobian_saddle_mulVec_pos {S κ X : ℝ} (hV : 0 ≤ canonPotentialSecondDeriv κ X) :
    (canonFlowJacobian S κ X).mulVec ![1, -Real.sqrt (canonPotentialSecondDeriv κ X)] =
      (S * Real.sqrt (canonPotentialSecondDeriv κ X)) •
        ![1, -Real.sqrt (canonPotentialSecondDeriv κ X)] := by
  have hsq := Real.sq_sqrt hV; ext i; fin_cases i
  · simp [canonFlowJacobian, Matrix.mulVec, dotProduct]
  · have hrow : -S * canonPotentialSecondDeriv κ X * 1 +
        0 * (-Real.sqrt (canonPotentialSecondDeriv κ X)) =
        (S * Real.sqrt (canonPotentialSecondDeriv κ X)) *
          (-Real.sqrt (canonPotentialSecondDeriv κ X)) := by
      calc -S * canonPotentialSecondDeriv κ X * 1 + 0 * (-Real.sqrt (canonPotentialSecondDeriv κ X))
          = -S * Real.sqrt (canonPotentialSecondDeriv κ X) ^ 2 := by rw [hsq]; ring
        _ = _ := by ring
    simpa [canonFlowJacobian, Matrix.mulVec, dotProduct] using hrow
lemma canonFlowJacobian_saddle_mulVec_neg {S κ X : ℝ} (hV : 0 ≤ canonPotentialSecondDeriv κ X) :
    (canonFlowJacobian S κ X).mulVec ![1, Real.sqrt (canonPotentialSecondDeriv κ X)] =
      (-S * Real.sqrt (canonPotentialSecondDeriv κ X)) •
        ![1, Real.sqrt (canonPotentialSecondDeriv κ X)] := by
  have hsq := Real.sq_sqrt hV; ext i; fin_cases i
  · simp [canonFlowJacobian, Matrix.mulVec, dotProduct]
  · have hrow : -S * canonPotentialSecondDeriv κ X * 1 +
        0 * Real.sqrt (canonPotentialSecondDeriv κ X) =
        (-S * Real.sqrt (canonPotentialSecondDeriv κ X)) *
          Real.sqrt (canonPotentialSecondDeriv κ X) := by
      calc -S * canonPotentialSecondDeriv κ X * 1 + 0 * Real.sqrt (canonPotentialSecondDeriv κ X)
          = -S * Real.sqrt (canonPotentialSecondDeriv κ X) ^ 2 := by rw [hsq]; ring
        _ = _ := by ring
    simpa [canonFlowJacobian, Matrix.mulVec, dotProduct] using hrow
lemma canonFlowJacobian_saddle_linearIndependent {κ X : ℝ}
    (hV : 0 < canonPotentialSecondDeriv κ X) :
    LinearIndependent ℝ ![
      ![1, -Real.sqrt (canonPotentialSecondDeriv κ X)],
      ![1, Real.sqrt (canonPotentialSecondDeriv κ X)]] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 : c 0 + c 1 = 0 := by simpa using congrFun hc 0
  have h1 : c 0 * (-Real.sqrt (canonPotentialSecondDeriv κ X)) +
      c 1 * Real.sqrt (canonPotentialSecondDeriv κ X) = 0 := by
    simpa [smul_eq_mul] using congrFun hc 1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (show (2 * Real.sqrt (canonPotentialSecondDeriv κ X)) *
      c 0 = 0 by
    linear_combination -h1 + Real.sqrt (canonPotentialSecondDeriv κ X) * h0)).resolve_left
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hV).ne')
  have hc1 : c 1 = 0 := by linarith
  fin_cases i <;> assumption
lemma canonFlowJacobian_saddle_det_neg {S κ X : ℝ} (hS : S ≠ 0)
    (hV : 0 < canonPotentialSecondDeriv κ X) : (canonFlowJacobian S κ X).det < 0 := by
  rw [canonFlowJacobian_det]; exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hS) hV)
lemma canonFlowJacobian_center_no_real_root {S κ X : ℝ} (hS : S ≠ 0)
    (hV : canonPotentialSecondDeriv κ X < 0) (r : ℝ) :
    (canonFlowJacobian S κ X).charpoly.eval r ≠ 0 := by
  rw [canonFlowJacobian_charpoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact (by linarith [sq_nonneg r, neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hS) hV)] :
    0 < r ^ 2 - S ^ 2 * canonPotentialSecondDeriv κ X).ne'
private lemma canonFlowJacobian_center_complex_mulVec (S κ X sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) (hV : canonPotentialSecondDeriv κ X ≤ 0) :
    ((canonFlowJacobian S κ X).map (algebraMap ℝ ℂ)).mulVec
        ![1, (sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] =
      ((-sgn : ℂ) * Complex.I * ((S * Real.sqrt (-canonPotentialSecondDeriv κ X) : ℝ) : ℂ)) •
        ![1, (sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] := by
  have hsqC : (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ) ^ 2 =
      -(canonPotentialSecondDeriv κ X : ℂ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr hV)
  have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  ext i; fin_cases i
  · have hrow0 : (algebraMap ℝ ℂ 0) * 1 + (algebraMap ℝ ℂ (-S)) *
        ((sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)) =
        ((-sgn : ℂ) * Complex.I *
          ((S * Real.sqrt (-canonPotentialSecondDeriv κ X) : ℝ) : ℂ)) * 1 := by simp; ring
    simpa [canonFlowJacobian, Matrix.mulVec, dotProduct] using hrow0
  · have hrow : -(S : ℂ) * (canonPotentialSecondDeriv κ X : ℂ) * 1 +
        0 * ((sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)) =
        ((-sgn : ℂ) * Complex.I * ((S * Real.sqrt (-canonPotentialSecondDeriv κ X) : ℝ) : ℂ)) *
          ((sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)) := by
      calc -(S : ℂ) * (canonPotentialSecondDeriv κ X : ℂ) * 1 +
            0 * ((sgn : ℂ) * Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ))
          = (S : ℂ) * -(canonPotentialSecondDeriv κ X : ℂ) := by ring
        _ = (S : ℂ) * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ) ^ 2 := by rw [← hsqC]
        _ = -(S : ℂ) * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ) ^ 2 *
              (sgn : ℂ) ^ 2 * Complex.I ^ 2 := by rw [hsgnC, Complex.I_sq]; ring
        _ = _ := by push_cast; ring
    simpa [canonFlowJacobian, Matrix.mulVec, dotProduct] using hrow
lemma canonFlowJacobian_center_complex_mulVec_pos {S κ X : ℝ}
    (hV : canonPotentialSecondDeriv κ X ≤ 0) :
    ((canonFlowJacobian S κ X).map (algebraMap ℝ ℂ)).mulVec
        ![1, -Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] =
      (Complex.I * ((S * Real.sqrt (-canonPotentialSecondDeriv κ X) : ℝ) : ℂ)) •
        ![1, -Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] := by
  simpa using canonFlowJacobian_center_complex_mulVec S κ X (-1) (by norm_num) hV
lemma canonFlowJacobian_center_complex_mulVec_neg {S κ X : ℝ}
    (hV : canonPotentialSecondDeriv κ X ≤ 0) :
    ((canonFlowJacobian S κ X).map (algebraMap ℝ ℂ)).mulVec
        ![1, Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] =
      (-Complex.I * ((S * Real.sqrt (-canonPotentialSecondDeriv κ X) : ℝ) : ℂ)) •
        ![1, Complex.I * (Real.sqrt (-canonPotentialSecondDeriv κ X) : ℂ)] := by
  simpa using canonFlowJacobian_center_complex_mulVec S κ X 1 (by norm_num) hV

/-- Invariance of `(S, κ, X_c)` and the canonical flow under `(μ, ν) ↦ (-μ, -ν)`. -/
theorem canonParams_sign_invariance (μ ν β_c zetaTilde A_star T_τ X P : ℝ) :
    canonS (-μ) T_τ = canonS μ T_τ ∧ canonKappa zetaTilde β_c (-μ) = canonKappa zetaTilde β_c μ ∧
    canonXc (-μ) (-ν) A_star = canonXc μ ν A_star ∧
    canonFlowHam (canonKappa zetaTilde β_c (-μ)) (canonXc (-μ) (-ν) A_star)
      (canonS (-μ) T_τ) X P =
      canonFlowHam (canonKappa zetaTilde β_c μ) (canonXc μ ν A_star) (canonS μ T_τ) X P := by
  rw [canonS_neg_mu, canonKappa_neg_mu, canonXc_neg]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 6. Global Convexity (`κ ≥ 7/5`) and Symmetric `X_c = 0` Bifurcations -/

lemma canonPotentialSecondDeriv_eq_sq (κ X : ℝ) :
    canonPotentialSecondDeriv κ X = κ - 7 / 5 + 15 * (X ^ 2 - 2 / 5) ^ 2 := by
  rw [canonPotentialSecondDeriv_expanded]; ring
theorem canonPotentialSecondDeriv_ge (κ X : ℝ) : κ - 7 / 5 ≤ canonPotentialSecondDeriv κ X := by
  rw [canonPotentialSecondDeriv_eq_sq]; linarith [sq_nonneg (X ^ 2 - 2 / 5)]
theorem canonPotentialSecondDeriv_eq_iff (κ X : ℝ) :
    canonPotentialSecondDeriv κ X = κ - 7 / 5 ↔ X ^ 2 = 2 / 5 := by
  rw [canonPotentialSecondDeriv_eq_sq]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ by rw [h]; ring⟩
theorem canonPotentialSecondDeriv_pos_of_gt {κ : ℝ} (hκ : 7 / 5 < κ) (X : ℝ) :
    0 < canonPotentialSecondDeriv κ X :=
  lt_of_lt_of_le (sub_pos.mpr hκ) (canonPotentialSecondDeriv_ge κ X)

private lemma mono_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : Continuous f)
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ f' x) {a b : ℝ} (hab : a ≤ b) :
    f a ≤ f b := by
  obtain rfl | hlt := eq_or_lt_of_le hab; · exact le_rfl
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hlt hf.continuousOn (fun t _ ↦ hf' t)
  by_contra! hgt; linarith [hnn c, div_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hlt)]

theorem strictMono_canonPotentialDeriv_of_ge {κ : ℝ} (hκ : 7 / 5 ≤ κ) (X_c : ℝ) :
    StrictMono (canonPotentialDeriv κ X_c) := by
  intro x y hxy
  let z1 := (2 * x + y) / 3; let z2 := (x + y) / 2; let z3 := (x + 2 * y) / 3
  have hz_exists : ∃ z ∈ Set.Ioo x y, z ^ 2 ≠ 2 / 5 := by
    by_contra! h
    have h1 := h z1 ⟨by dsimp [z1]; linarith, by dsimp [z1]; linarith⟩
    have h2 := h z2 ⟨by dsimp [z2]; linarith, by dsimp [z2]; linarith⟩
    have h3 := h z3 ⟨by dsimp [z3]; linarith, by dsimp [z3]; linarith⟩
    have e12 : z1 + z2 = 0 := (mul_eq_zero.mp (by nlinarith [h1, h2] :
      (z1 - z2) * (z1 + z2) = 0)).resolve_left (sub_ne_zero.mpr (by dsimp [z1, z2]; linarith))
    have e23 : z2 + z3 = 0 := (mul_eq_zero.mp (by nlinarith [h2, h3] :
      (z2 - z3) * (z2 + z3) = 0)).resolve_left (sub_ne_zero.mpr (by dsimp [z2, z3]; linarith))
    dsimp [z1, z2, z3] at e12 e23; linarith
  obtain ⟨z, hz, hz_ne⟩ := hz_exists
  have hVzz : 0 < canonPotentialSecondDeriv κ z := by
    linarith [lt_of_le_of_ne (canonPotentialSecondDeriv_ge κ z)
      (Ne.symm ((canonPotentialSecondDeriv_eq_iff κ z).not.mpr hz_ne))]
  have hcont_Vxx : Continuous (canonPotentialSecondDeriv κ) := by
    change Continuous (fun t ↦ κ + (1 - 3 * t ^ 2) ^ 2 - 6 * t * (t - t ^ 3)); fun_prop
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont_Vxx.continuousAt.eventually (lt_mem_nhds hVzz))
  let δ' := min (δ / 2) (min ((z - x) / 2) ((y - z) / 2))
  have hδ' : 0 < δ' := lt_min (half_pos hδ)
    (lt_min (half_pos (sub_pos.mpr hz.1)) (half_pos (sub_pos.mpr hz.2)))
  let u := z - δ'; let v := z + δ'
  have hxu : x ≤ u := by
    have := (min_le_right (δ / 2) (min ((z - x) / 2) ((y - z) / 2))).trans (min_le_left _ _)
    linarith [hz.1]
  have huv : u < v := by dsimp [u, v]; linarith
  have hvy : v ≤ y := by
    have := (min_le_right (δ / 2) (min ((z - x) / 2) ((y - z) / 2))).trans (min_le_right _ _)
    linarith [hz.2]
  have hcont_Vx : Continuous (canonPotentialDeriv κ X_c) := by
    change Continuous (fun t ↦ κ * (t - X_c) + (t - t ^ 3) * (1 - 3 * t ^ 2)); fun_prop
  have hnn : ∀ t, 0 ≤ canonPotentialSecondDeriv κ t := fun t ↦ by
    linarith [canonPotentialSecondDeriv_ge κ t]
  have hfu := mono_of_hasDerivAt_nonneg hcont_Vx (hasDerivAt_canonPotentialDeriv κ X_c) hnn hxu
  have hfvy := mono_of_hasDerivAt_nonneg hcont_Vx (hasDerivAt_canonPotentialDeriv κ X_c) hnn hvy
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (canonPotentialDeriv κ X_c)
    (canonPotentialSecondDeriv κ) huv hcont_Vx.continuousOn
    (fun t _ ↦ hasDerivAt_canonPotentialDeriv κ X_c t)
  have hfc : 0 < canonPotentialSecondDeriv κ c := hball (by
    rw [Real.dist_eq, abs_lt]; have : δ' ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith [hc.1, hc.2])
  have hfuv : canonPotentialDeriv κ X_c u < canonPotentialDeriv κ X_c v := by
    by_contra! hle
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr huv).le]
  linarith
theorem strictConvexOn_canonPotential_of_ge {κ : ℝ} (hκ : 7 / 5 ≤ κ) (X_c : ℝ) :
    StrictConvexOn ℝ Set.univ (canonPotential κ X_c) := by
  have hcont : ContinuousOn (canonPotential κ X_c) Set.univ := by
    change ContinuousOn (fun x ↦ (κ / 2) * (x - X_c) ^ 2 + (1 / 2) * (x - x ^ 3) ^ 2) Set.univ
    fun_prop
  have hmono : StrictMono (deriv (canonPotential κ X_c)) := by
    rw [show deriv (canonPotential κ X_c) = canonPotentialDeriv κ X_c from
      funext (deriv_canonPotential κ X_c)]; exact strictMono_canonPotentialDeriv_of_ge hκ X_c
  exact (hmono.strictMonoOn _).strictConvexOn_of_deriv convex_univ hcont
theorem strictConvexOn_canonPotential_of_gt {κ : ℝ} (hκ : 7 / 5 < κ) (X_c : ℝ) :
    StrictConvexOn ℝ Set.univ (canonPotential κ X_c) :=
  strictConvexOn_canonPotential_of_ge hκ.le X_c
theorem existsUnique_equilibrium_of_ge {κ : ℝ} (hκ : 7 / 5 ≤ κ) (X_c : ℝ) :
    ∃! X : ℝ, canonPotentialDeriv κ X_c X = 0 := by
  have hmono := strictMono_canonPotentialDeriv_of_ge hκ X_c
  let b := 2 + |κ * X_c|; let a := -b
  have hb2 : 2 ≤ b := by dsimp [b]; linarith [abs_nonneg (κ * X_c)]
  have ha2 : a ≤ -2 := by dsimp [a]; linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hfa : canonPotentialDeriv κ X_c a ≤ 0 := by
    rw [canonPotentialDeriv_expanded]
    have h2 : 4 ≤ a ^ 2 := (by nlinarith); have h3 : a ^ 3 ≤ -8 := (by nlinarith)
    have h5 : a ^ 3 * (3 * a ^ 2 - 4) ≤ -64 := by nlinarith
    have hκa : κ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ0 (by linarith)
    nlinarith [neg_abs_le (κ * X_c), show a + |κ * X_c| = -2 by dsimp [a, b]; ring]
  have hfb : 0 ≤ canonPotentialDeriv κ X_c b := by
    rw [canonPotentialDeriv_expanded]
    have h2 : 4 ≤ b ^ 2 := (by nlinarith); have h3 : 8 ≤ b ^ 3 := (by nlinarith)
    have h5 : 64 ≤ b ^ 3 * (3 * b ^ 2 - 4) := by nlinarith
    have hκb : 0 ≤ κ * b := mul_nonneg hκ0 (by linarith)
    nlinarith [le_abs_self (κ * X_c), show b - |κ * X_c| = 2 by dsimp [b]; ring]
  have hcont : ContinuousOn (canonPotentialDeriv κ X_c) (Set.Icc a b) := by
    change ContinuousOn (fun t ↦ κ * (t - X_c) + (t - t ^ 3) * (1 - 3 * t ^ 2)) (Set.Icc a b)
    fun_prop
  obtain ⟨X, _, hX⟩ := intermediate_value_Icc (by linarith : a ≤ b) hcont ⟨hfa, hfb⟩
  refine ⟨X, hX, fun Y hY ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith [hmono (by assumption)]
theorem unique_equilibrium_is_saddle_of_gt {κ : ℝ} (hκ : 7 / 5 < κ) (X_c : ℝ) :
    ∃! X : ℝ, canonPotentialDeriv κ X_c X = 0 ∧ 0 < canonPotentialSecondDeriv κ X :=
  let ⟨X, hX, hu⟩ := existsUnique_equilibrium_of_ge hκ.le X_c
  ⟨X, ⟨hX, canonPotentialSecondDeriv_pos_of_gt hκ X⟩, fun Y hY ↦ hu Y hY.1⟩
lemma canonPotentialDeriv_zero_xc (κ X : ℝ) :
    canonPotentialDeriv κ 0 X = X * (3 * (X ^ 2 - 2 / 3) ^ 2 + (κ - 1 / 3)) := by
  rw [canonPotentialDeriv_expanded]; ring
theorem unique_saddle_zero_xc_of_gt {κ : ℝ} (hκ : 1 / 3 < κ) :
    (∀ X : ℝ, canonPotentialDeriv κ 0 X = 0 ↔ X = 0) ∧ 0 < canonPotentialSecondDeriv κ 0 := by
  refine ⟨fun X ↦ ?_, by rw [canonPotentialSecondDeriv_expanded]; linarith⟩
  rw [canonPotentialDeriv_zero_xc, mul_eq_zero]
  have hpos : 0 < 3 * (X ^ 2 - 2 / 3) ^ 2 + (κ - 1 / 3) := by linarith [sq_nonneg (X ^ 2 - 2 / 3)]
  exact ⟨fun h ↦ h.resolve_right hpos.ne', fun h ↦ Or.inl h⟩

/-- At the double fold `(κ, X_c) = (1/3, 0)`, there are exactly three equilibria `0, ±√(2/3)`. -/
theorem equilibria_double_fold (X : ℝ) : canonPotentialDeriv (1 / 3) 0 X = 0 ↔
    X = 0 ∨ X = Real.sqrt (2 / 3) ∨ X = -Real.sqrt (2 / 3) := by
  rw [canonPotentialDeriv_zero_xc, show (1 / 3 : ℝ) - 1 / 3 = 0 by norm_num, add_zero,
    mul_eq_zero, mul_eq_zero]
  have hsq : (X ^ 2 - 2 / 3) ^ 2 = 0 ↔ X = Real.sqrt (2 / 3) ∨ X = -Real.sqrt (2 / 3) := by
    rw [sq_eq_zero_iff, sub_eq_zero]
    conv_lhs => rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact sq_eq_sq_iff_eq_or_eq_neg
  simp [show (3 : ℝ) ≠ 0 by norm_num, hsq]
theorem double_fold_degenerate_points :
    canonPotentialDeriv (1 / 3) 0 (Real.sqrt (2 / 3)) = 0 ∧
    canonPotentialDeriv (1 / 3) 0 (-Real.sqrt (2 / 3)) = 0 ∧
    canonPotentialSecondDeriv (1 / 3) (Real.sqrt (2 / 3)) = 0 ∧
    canonPotentialSecondDeriv (1 / 3) (-Real.sqrt (2 / 3)) = 0 ∧
    canonPotentialThirdDeriv (Real.sqrt (2 / 3)) ≠ 0 ∧
    canonPotentialThirdDeriv (-Real.sqrt (2 / 3)) ≠ 0 ∧
    0 < canonPotentialSecondDeriv (1 / 3) 0 := by
  have hsq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨(equilibria_double_fold _).mpr (Or.inr (Or.inl rfl)),
    (equilibria_double_fold _).mpr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [canonPotentialSecondDeriv_expanded, show Real.sqrt (2 / 3) ^ 4 =
      (Real.sqrt (2 / 3) ^ 2) ^ 2 by ring, hsq]; norm_num
  · rw [canonPotentialSecondDeriv_expanded, show (-Real.sqrt (2 / 3)) ^ 4 =
      (Real.sqrt (2 / 3) ^ 2) ^ 2 by ring, neg_sq, hsq]; norm_num
  · rw [canonPotentialThirdDeriv, hsq]; norm_num [hpos.ne']
  · rw [canonPotentialThirdDeriv, neg_sq, hsq]; norm_num [hpos.ne']
  · rw [canonPotentialSecondDeriv_expanded]; norm_num

/-- Positive inner center equilibrium `√((2 - √(1 - 3κ))/3)` for `X_c = 0, 0 < κ < 1/3`. -/
noncomputable def symEquilCenter (κ : ℝ) : ℝ := Real.sqrt ((2 - Real.sqrt (1 - 3 * κ)) / 3)
/-- Positive outer saddle equilibrium `√((2 + √(1 - 3κ))/3)` for `X_c = 0, 0 < κ < 1/3`. -/
noncomputable def symEquilSaddle (κ : ℝ) : ℝ := Real.sqrt ((2 + Real.sqrt (1 - 3 * κ)) / 3)
lemma symEquilCenter_sq {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 3) :
    symEquilCenter κ ^ 2 = (2 - Real.sqrt (1 - 3 * κ)) / 3 := by
  have hlt : Real.sqrt (1 - 3 * κ) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  exact Real.sq_sqrt (by linarith)
lemma symEquilSaddle_sq (κ : ℝ) : symEquilSaddle κ ^ 2 = (2 + Real.sqrt (1 - 3 * κ)) / 3 :=
  Real.sq_sqrt (by linarith [Real.sqrt_nonneg (1 - 3 * κ)])
theorem symEquil_ordering {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 3) :
    0 < symEquilCenter κ ∧ symEquilCenter κ < Real.sqrt (2 / 3) ∧
    Real.sqrt (2 / 3) < symEquilSaddle κ ∧ symEquilSaddle κ < 1 := by
  have hsqrt_pos : 0 < Real.sqrt (1 - 3 * κ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (1 - 3 * κ) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  refine ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith),
    Real.sqrt_lt_sqrt (by norm_num) (by linarith), ?_⟩
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
theorem equilibria_sym_five {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 3) (X : ℝ) :
    canonPotentialDeriv κ 0 X = 0 ↔ X = 0 ∨ X = symEquilCenter κ ∨ X = -symEquilCenter κ ∨
      X = symEquilSaddle κ ∨ X = -symEquilSaddle κ := by
  have hdisc_sq : Real.sqrt (1 - 3 * κ) ^ 2 = 1 - 3 * κ := Real.sq_sqrt (by linarith)
  have hfact : canonPotentialDeriv κ 0 X =
      3 * X * (X ^ 2 - symEquilCenter κ ^ 2) * (X ^ 2 - symEquilSaddle κ ^ 2) := by
    rw [canonPotentialDeriv_expanded, symEquilCenter_sq hκ0 hκ1, symEquilSaddle_sq κ]
    calc 3 * X ^ 5 - 4 * X ^ 3 + (1 + κ) * X - κ * 0
        = 3 * X * ((X ^ 2 - 2 / 3) ^ 2 - Real.sqrt (1 - 3 * κ) ^ 2 / 9) := by rw [hdisc_sq]; ring
      _ = _ := by ring
  rw [hfact]
  have hc : X ^ 2 - symEquilCenter κ ^ 2 = 0 ↔ X = symEquilCenter κ ∨ X = -symEquilCenter κ := by
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  have hs : X ^ 2 - symEquilSaddle κ ^ 2 = 0 ↔ X = symEquilSaddle κ ∨ X = -symEquilSaddle κ := by
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [mul_eq_zero, show (3 : ℝ) ≠ 0 by norm_num, false_or, hc, hs]; tauto
theorem sym_five_classification {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 3) :
    0 < canonPotentialSecondDeriv κ 0 ∧ canonPotentialSecondDeriv κ (symEquilCenter κ) < 0 ∧
    canonPotentialSecondDeriv κ (-symEquilCenter κ) < 0 ∧
    0 < canonPotentialSecondDeriv κ (symEquilSaddle κ) ∧
    0 < canonPotentialSecondDeriv κ (-symEquilSaddle κ) := by
  have hsqrt_pos : 0 < Real.sqrt (1 - 3 * κ) := Real.sqrt_pos.mpr (by linarith)
  have hdisc_sq : Real.sqrt (1 - 3 * κ) ^ 2 = 1 - 3 * κ := Real.sq_sqrt (by linarith)
  have hord := symEquil_ordering hκ0 hκ1
  have hVxx_c : canonPotentialSecondDeriv κ (symEquilCenter κ) =
      -4 * symEquilCenter κ ^ 2 * Real.sqrt (1 - 3 * κ) := by
    rw [canonPotentialSecondDeriv_expanded,
      show symEquilCenter κ ^ 4 = (symEquilCenter κ ^ 2) ^ 2 by ring, symEquilCenter_sq hκ0 hκ1]
    nlinarith [hdisc_sq]
  have hVxx_s : canonPotentialSecondDeriv κ (symEquilSaddle κ) =
      4 * symEquilSaddle κ ^ 2 * Real.sqrt (1 - 3 * κ) := by
    rw [canonPotentialSecondDeriv_expanded,
      show symEquilSaddle κ ^ 4 = (symEquilSaddle κ ^ 2) ^ 2 by ring, symEquilSaddle_sq κ]
    nlinarith [hdisc_sq]
  have heven : ∀ x : ℝ, canonPotentialSecondDeriv κ (-x) = canonPotentialSecondDeriv κ x :=
    fun x ↦ by rw [canonPotentialSecondDeriv_expanded, canonPotentialSecondDeriv_expanded]; ring
  have hs_pos : 0 < symEquilSaddle κ := by linarith [hord.1, hord.2.1, hord.2.2.1]
  refine ⟨by rw [canonPotentialSecondDeriv_expanded]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [hVxx_c]; nlinarith [sq_pos_of_pos hord.1, hsqrt_pos]
  · rw [heven, hVxx_c]; nlinarith [sq_pos_of_pos hord.1, hsqrt_pos]
  · rw [hVxx_s]; nlinarith [sq_pos_of_pos hs_pos, hsqrt_pos]
  · rw [heven, hVxx_s]; nlinarith [sq_pos_of_pos hs_pos, hsqrt_pos]

/-! ### 7. Fold Curve, Cusp Codimension-2 Points, and Resultant Elimination -/

/-- Parametric saddle-node (fold) stiffness `κ(X) = 12 X^2 - 15 X^4 - 1`. -/
noncomputable def foldKappa (X : ℝ) : ℝ := 12 * X ^ 2 - 15 * X ^ 4 - 1
/-- Parametric saddle-node target `X_c(X) = 4 X^3 (2 - 3 X^2) / foldKappa X`. -/
noncomputable def foldXc (X : ℝ) : ℝ := 4 * X ^ 3 * (2 - 3 * X ^ 2) / foldKappa X
theorem fold_eq_iff (κ X_c X : ℝ) :
    canonPotentialDeriv κ X_c X = 0 ∧ canonPotentialSecondDeriv κ X = 0 ↔
      κ = foldKappa X ∧ κ * (X - X_c) = -(X - X ^ 3) * (1 - 3 * X ^ 2) := by
  rw [canonPotentialDeriv, canonPotentialSecondDeriv_expanded, foldKappa]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
theorem fold_eq_iff_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (X_c X : ℝ) :
    canonPotentialDeriv κ X_c X = 0 ∧ canonPotentialSecondDeriv κ X = 0 ↔
      κ = foldKappa X ∧ X_c = foldXc X := by
  rw [fold_eq_iff]
  have hnum : foldKappa X * X + (X - X ^ 3) * (1 - 3 * X ^ 2) =
      4 * X ^ 3 * (2 - 3 * X ^ 2) := by rw [foldKappa]; ring
  constructor
  · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; rw [foldXc]; field_simp; linarith [hnum]
  · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩; rw [h, foldXc]; field_simp; linarith [hnum]
theorem fold_eq_add_div {κ : ℝ} (hκ : κ ≠ 0) {X_c X : ℝ}
    (h1 : canonPotentialDeriv κ X_c X = 0) : X_c = X + (X - X ^ 3) * (1 - 3 * X ^ 2) / κ := by
  rw [canonPotentialDeriv] at h1; field_simp; linarith
theorem fold_kappa_le_seven_fifths {κ X : ℝ} (h2 : canonPotentialSecondDeriv κ X = 0) :
    κ ≤ 7 / 5 := by linarith [canonPotentialSecondDeriv_ge κ X]
lemma hasDerivAt_foldKappa (X : ℝ) : HasDerivAt foldKappa (-canonPotentialThirdDeriv X) X := by
  refine (((((hasDerivAt_id' X).fun_pow 2).const_mul 12).fun_sub
    (((hasDerivAt_id' X).fun_pow 4).const_mul 15)).sub_const 1).congr_deriv (by
      rw [canonPotentialThirdDeriv]; ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun _ ↦ rfl)
lemma hasDerivAt_foldXc_num (X : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 * (2 - 3 * t ^ 2)) (-X * canonPotentialThirdDeriv X) X := by
  refine ((((hasDerivAt_id' X).fun_pow 3).const_mul 8).fun_sub
    (((hasDerivAt_id' X).fun_pow 5).const_mul 12)).congr_deriv (by
      rw [canonPotentialThirdDeriv]; ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t ↦ by ring)

/-- Codimension-two cusp classification (`V_X = V_XX = V_XXX = 0`) for `κ ≥ 0`. -/
theorem cusp_classification {κ : ℝ} (hκ : 0 ≤ κ) (X_c X : ℝ) :
    (canonPotentialDeriv κ X_c X = 0 ∧ canonPotentialSecondDeriv κ X = 0 ∧
      canonPotentialThirdDeriv X = 0) ↔
    (κ = 7 / 5 ∧ ((X = Real.sqrt (2 / 5) ∧ X_c = (32 / 35) * Real.sqrt (2 / 5)) ∨
       (X = -Real.sqrt (2 / 5) ∧ X_c = -(32 / 35) * Real.sqrt (2 / 5)))) := by
  have hsq : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [canonPotentialThirdDeriv, mul_eq_zero, mul_eq_zero] at h3
    have hX2 : X ^ 2 = 2 / 5 := by
      rcases h3 with (h12 | rfl) | h5
      · norm_num at h12
      · rw [canonPotentialSecondDeriv_expanded] at h2; linarith
      · linarith
    have hκ_eq : κ = 7 / 5 := by linarith [(canonPotentialSecondDeriv_eq_iff κ X).mpr hX2]
    have hX_eq := sq_eq_sq_iff_eq_or_eq_neg.mp (hX2.trans hsq.symm)
    have hXc_eq : X_c = (32 / 35) * X := by
      rw [hκ_eq, canonPotentialDeriv] at h1
      have hX3 : X ^ 3 = (2 / 5) * X := (by linear_combination X * hX2); nlinarith [hX2, hX3]
    refine ⟨hκ_eq, ?_⟩
    rcases hX_eq with rfl | rfl
    · exact Or.inl ⟨rfl, hXc_eq⟩
    · exact Or.inr ⟨rfl, by linarith⟩
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · have hX3 : Real.sqrt (2 / 5) ^ 3 = (2 / 5) * Real.sqrt (2 / 5) := (by rw [pow_succ, hsq])
      refine ⟨?_, (canonPotentialSecondDeriv_eq_iff (7 / 5) _).mpr hsq |>.trans (by norm_num),
        by rw [canonPotentialThirdDeriv, hsq]; ring⟩
      rw [canonPotentialDeriv]; nlinarith [hsq, hX3]
    · have hX2 : (-Real.sqrt (2 / 5)) ^ 2 = 2 / 5 := (by rw [neg_sq, hsq])
      have hX3 : (-Real.sqrt (2 / 5)) ^ 3 = (2 / 5) * (-Real.sqrt (2 / 5)) :=
        (by rw [pow_succ, hX2])
      refine ⟨?_, (canonPotentialSecondDeriv_eq_iff (7 / 5) _).mpr hX2 |>.trans (by norm_num),
        by rw [canonPotentialThirdDeriv, hX2]; ring⟩
      rw [canonPotentialDeriv]; nlinarith [hX2, hX3]

/-- Polynomial form of `V_X(X; κ, X_c)` in `ℝ[X]`. -/
noncomputable def vXPoly (κ X_c : ℝ) : ℝ[X] :=
  C 3 * X ^ 5 - C 4 * X ^ 3 + C (1 + κ) * X - C (κ * X_c)
/-- Polynomial form of `V_XX(X; κ)` in `ℝ[X]`. -/
noncomputable def vXXPoly (κ : ℝ) : ℝ[X] := C 15 * X ^ 4 - C 12 * X ^ 2 + C (1 + κ)
@[simp] lemma vXPoly_eval (κ X_c x : ℝ) : (vXPoly κ X_c).eval x = canonPotentialDeriv κ X_c x := by
  rw [vXPoly, canonPotentialDeriv_expanded]; simp [sub_eq_add_neg]
@[simp] lemma vXXPoly_eval (κ x : ℝ) : (vXXPoly κ).eval x = canonPotentialSecondDeriv κ x := by
  rw [vXXPoly, canonPotentialSecondDeriv_expanded]; simp [sub_eq_add_neg]
lemma vXPoly_derivative (κ X_c : ℝ) : (vXPoly κ X_c).derivative = vXXPoly κ := by
  rw [vXPoly, vXXPoly]
  simp only [derivative_sub, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X,
    derivative_C, mul_one, sub_zero, Nat.cast_ofNat]
  ext n; rcases n with _ | _ | _ | _ | _ | n <;>
    simp [coeff_C_mul, coeff_X_pow, coeff_C] <;> norm_num
lemma vXPoly_ne_zero (κ X_c : ℝ) : vXPoly κ X_c ≠ 0 := fun h ↦ by
  have h5 := congrArg (fun p : ℝ[X] ↦ p.coeff 5) h; rw [vXPoly] at h5
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_mul_X, coeff_zero] at h5
  norm_num at h5
lemma vXXPoly_ne_zero (κ : ℝ) : vXXPoly κ ≠ 0 := fun h ↦ by
  have h4 := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h; rw [vXXPoly] at h4
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at h4
  norm_num at h4

/-- Algebraic resultant elimination: `V_X = V_XX = 0` at `x` forces `Res_X(V_X, V_XX) = 0`. -/
theorem resultant_vX_vXX_eq_zero_of_fold {κ X_c x : ℝ}
    (h1 : canonPotentialDeriv κ X_c x = 0) (h2 : canonPotentialSecondDeriv κ x = 0) :
    Polynomial.resultant (vXPoly κ X_c) (vXXPoly κ) = 0 := by
  rw [Polynomial.resultant_eq_zero_iff]
  refine ⟨Or.inl (vXPoly_ne_zero κ X_c), fun ⟨a, b, hab⟩ ↦ ?_⟩
  have hev := congrArg (Polynomial.eval x) hab; simp [h1, h2] at hev

/-- Exact characterization: `Res_X(V_X, V_XX) = 0` iff `V_X` and `V_XX` share a complex root. -/
theorem resultant_vX_vXX_eq_zero_iff_common_complex_root (κ X_c : ℝ) :
    Polynomial.resultant (vXPoly κ X_c) (vXXPoly κ) = 0 ↔
      ∃ z : ℂ, ((vXPoly κ X_c).map (algebraMap ℝ ℂ)).eval z = 0 ∧
        ((vXXPoly κ).map (algebraMap ℝ ℂ)).eval z = 0 := by
  have hφ : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective _
  let p := (vXPoly κ X_c).map (algebraMap ℝ ℂ); let q := (vXXPoly κ).map (algebraMap ℝ ℂ)
  have hres : Polynomial.resultant p q =
      (algebraMap ℝ ℂ) (Polynomial.resultant (vXPoly κ X_c) (vXXPoly κ)) := by
    change Polynomial.resultant p q p.natDegree q.natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_map_eq_of_injective hφ,
      Polynomial.resultant_map_map]
  have hne : p ≠ 0 := by simpa [p] using (Polynomial.map_injective _ hφ).ne (vXPoly_ne_zero κ X_c)
  constructor
  · intro hzero
    have hzeroC : Polynomial.resultant p q = 0 := by rw [hres, hzero, map_zero]
    rw [Polynomial.resultant_eq_zero_iff] at hzeroC
    let d := EuclideanDomain.gcd p q
    have hd_not_unit : ¬ IsUnit d := fun ⟨u, hu'⟩ ↦ hzeroC.2
      ⟨u⁻¹.1 • EuclideanDomain.gcdA p q, u⁻¹.1 • EuclideanDomain.gcdB p q, by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
        calc u⁻¹.1 • EuclideanDomain.gcdA p q * p + u⁻¹.1 • EuclideanDomain.gcdB p q * q
            = u⁻¹.1 • (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by
              simp; ring
          _ = u⁻¹.1 • d := by rw [← hbez]
          _ = 1 := by rw [← hu', smul_eq_mul]; exact u.inv_val⟩
    have hd_ne : d ≠ 0 := fun hd0 ↦ hne (EuclideanDomain.gcd_eq_zero_iff.mp hd0).1
    have hd_deg : d.degree ≠ 0 := fun h0 ↦ hd_not_unit (by
      have hnat : d.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some (by rw [h0]; rfl)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnat]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 ↦ hd_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hnat, hc0, map_zero])))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hd_deg
    exact ⟨z, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hz,
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hz⟩
  · rintro ⟨z, hz1, hz2⟩
    apply hφ; rw [map_zero, ← hres, Polynomial.resultant_eq_zero_iff]
    refine ⟨Or.inl hne, fun ⟨a, b, hab⟩ ↦ ?_⟩
    have hev := congrArg (Polynomial.eval z) hab
    rw [eval_add, eval_mul, eval_mul, hz1, hz2, mul_zero, mul_zero, add_zero, eval_one] at hev
    exact zero_ne_one hev
theorem resultant_vX_vXX_double_fold_eq_zero :
    Polynomial.resultant (vXPoly (1 / 3) 0) (vXXPoly (1 / 3)) = 0 :=
  resultant_vX_vXX_eq_zero_of_fold double_fold_degenerate_points.1
    double_fold_degenerate_points.2.2.1
theorem resultant_vX_vXX_cusp_eq_zero :
    Polynomial.resultant (vXPoly (7 / 5) ((32 / 35) * Real.sqrt (2 / 5))) (vXXPoly (7 / 5)) = 0 :=
  let h := (cusp_classification (by norm_num) ((32 / 35) * Real.sqrt (2 / 5))
    (Real.sqrt (2 / 5))).mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  resultant_vX_vXX_eq_zero_of_fold h.1 h.2.1
theorem resultant_vX_vXX_convex_ne_zero :
    Polynomial.resultant (vXPoly 2 0) (vXXPoly 2) ≠ 0 := by
  intro hzero; rw [resultant_vX_vXX_eq_zero_iff_common_complex_root] at hzero
  obtain ⟨z, hz1, hz2⟩ := hzero
  have h1' : 3 * z ^ 5 - 4 * z ^ 3 + (1 + 2) * z = 0 := by simpa [vXPoly] using hz1
  have h2' : 15 * z ^ 4 - 12 * z ^ 2 + (1 + 2) = 0 := by simpa [vXXPoly] using hz2
  have h1 : 3 * z ^ 5 - 4 * z ^ 3 + 3 * z = 0 := by linear_combination h1'
  have h2 : 15 * z ^ 4 - 12 * z ^ 2 + 3 = 0 := by linear_combination h2'
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; norm_num at h2
  have h1r : 3 * z ^ 4 - 4 * z ^ 2 + 3 = 0 := (mul_eq_zero.mp (by
    linear_combination h1 : z * (3 * z ^ 4 - 4 * z ^ 2 + 3) = 0)).resolve_left hz0
  have hz2_eq : z ^ 2 = 3 / 2 := by linear_combination (1 / 8 : ℂ) * (h2 - 5 * h1r)
  have hcontra : (15 / 4 : ℂ) = 0 := by linear_combination h1r - (3 * z ^ 2 + 1 / 2) * hz2_eq
  norm_num at hcontra

/-! ### 8. Heteroclinic-Exchange Curves and Phase-Plane Orbits -/

/-- Heteroclinic-exchange condition: two neighboring saddles `x₁ < x₂` at equal potential energy
with a unique critical point strictly between them. -/
def IsHeteroclinicExchange (κ X_c x₁ x₂ : ℝ) : Prop :=
  x₁ < x₂ ∧ canonPotentialDeriv κ X_c x₁ = 0 ∧ canonPotentialDeriv κ X_c x₂ = 0 ∧
  0 < canonPotentialSecondDeriv κ x₁ ∧ 0 < canonPotentialSecondDeriv κ x₂ ∧
  canonPotential κ X_c x₁ = canonPotential κ X_c x₂ ∧
  ∃! xₘ ∈ Set.Ioo x₁ x₂, canonPotentialDeriv κ X_c xₘ = 0
lemma isHeteroclinicExchange_def (κ X_c x₁ x₂ : ℝ) : IsHeteroclinicExchange κ X_c x₁ x₂ =
    (x₁ < x₂ ∧ canonPotentialDeriv κ X_c x₁ = 0 ∧ canonPotentialDeriv κ X_c x₂ = 0 ∧
      0 < canonPotentialSecondDeriv κ x₁ ∧ 0 < canonPotentialSecondDeriv κ x₂ ∧
      canonPotential κ X_c x₁ = canonPotential κ X_c x₂ ∧
      ∃! xₘ ∈ Set.Ioo x₁ x₂, canonPotentialDeriv κ X_c xₘ = 0) := rfl
private lemma continuous_canonPotentialDeriv (κ X_c : ℝ) : Continuous (canonPotentialDeriv κ X_c) :=
  by change Continuous (fun t ↦ κ * (t - X_c) + (t - t ^ 3) * (1 - 3 * t ^ 2)); fun_prop
private lemma deriv_pos_left_of_saddle {κ X_c x₁ xₘ : ℝ}
    (hx₁ : canonPotentialDeriv κ X_c x₁ = 0) (hVxx₁ : 0 < canonPotentialSecondDeriv κ x₁)
    (hno : ∀ x ∈ Set.Ioo x₁ xₘ, canonPotentialDeriv κ X_c x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo x₁ xₘ) : 0 < canonPotentialDeriv κ X_c x := by
  have hs := ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_canonPotentialDeriv κ X_c x₁)).mono_left
    (nhdsWithin_mono x₁ fun _ hy ↦ ne_of_gt (Set.mem_Ioi.mp hy))).congr
    fun t ↦ by rw [slope_def_field, hx₁, sub_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hs.eventually (lt_mem_nhds hVxx₁)))
  let y := min ((x₁ + x) / 2) (x₁ + δ / 2)
  have hy1 : x₁ < y := lt_min (by linarith [hx.1]) (by linarith)
  have hyx : y < x := lt_of_le_of_lt (min_le_left _ _) (by linarith [hx.1])
  have hy_pos : 0 < canonPotentialDeriv κ X_c y := by
    have hdiv := hball (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
      linarith [min_le_right ((x₁ + x) / 2) (x₁ + δ / 2)]) hy1
    by_contra! hle; linarith [div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hy1).le]
  by_contra! hle
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hyx.le
    (continuous_canonPotentialDeriv κ X_c).continuousOn
    ⟨(lt_of_le_of_ne hle (hno x hx)).le, hy_pos.le⟩
  exact hno c ⟨hy1.trans_le hc.1, hc.2.trans_lt hx.2⟩ hce
private lemma deriv_neg_right_of_saddle {κ X_c xₘ x₂ : ℝ}
    (hx₂ : canonPotentialDeriv κ X_c x₂ = 0) (hVxx₂ : 0 < canonPotentialSecondDeriv κ x₂)
    (hno : ∀ x ∈ Set.Ioo xₘ x₂, canonPotentialDeriv κ X_c x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo xₘ x₂) : canonPotentialDeriv κ X_c x < 0 := by
  have hs := ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_canonPotentialDeriv κ X_c x₂)).mono_left
    (nhdsWithin_mono x₂ fun _ hy ↦ ne_of_lt (Set.mem_Iio.mp hy))).congr
    fun t ↦ by rw [slope_def_field, hx₂, sub_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hs.eventually (lt_mem_nhds hVxx₂)))
  let y := max ((x + x₂) / 2) (x₂ - δ / 2)
  have hy2 : y < x₂ := max_lt (by linarith [hx.2]) (by linarith)
  have hxy : x < y := lt_of_lt_of_le (by linarith [hx.2]) (le_max_left _ _)
  have hy_neg : canonPotentialDeriv κ X_c y < 0 := by
    have hdiv := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy2)]
      linarith [le_max_right ((x + x₂) / 2) (x₂ - δ / 2)]) hy2
    by_contra! hge; linarith [div_nonpos_of_nonneg_of_nonpos hge (sub_neg.mpr hy2).le]
  by_contra! hge
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hxy.le
    (continuous_canonPotentialDeriv κ X_c).continuousOn
    ⟨hy_neg.le, (lt_of_le_of_ne hge (hno x hx).symm).le⟩
  exact hno c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hy2⟩ hce

/-- Under `IsHeteroclinicExchange κ X_c x₁ x₂`, `V` exceeds `V(x₁) = V(x₂)` on `(x₁, x₂)`. -/
theorem canonPotential_gt_of_heteroclinic {κ X_c x₁ x₂ : ℝ}
    (h : IsHeteroclinicExchange κ X_c x₁ x₂) {x : ℝ} (hx : x ∈ Set.Ioo x₁ x₂) :
    canonPotential κ X_c x₁ < canonPotential κ X_c x := by
  rcases h with ⟨_, hx₁, hx₂, hVxx₁, hVxx₂, heq, ⟨xₘ, ⟨hxm_mem, _⟩, hxm_uniq⟩⟩
  have hcont : Continuous (canonPotential κ X_c) := by
    change Continuous (fun t ↦ (κ / 2) * (t - X_c) ^ 2 + (1 / 2) * (t - t ^ 3) ^ 2); fun_prop
  have hnoL : ∀ t ∈ Set.Ioo x₁ xₘ, canonPotentialDeriv κ X_c t ≠ 0 := fun t ht ht0 ↦ by
    linarith [ht.2, hxm_uniq t ⟨⟨ht.1, ht.2.trans hxm_mem.2⟩, ht0⟩]
  have hnoR : ∀ t ∈ Set.Ioo xₘ x₂, canonPotentialDeriv κ X_c t ≠ 0 := fun t ht ht0 ↦ by
    linarith [ht.1, hxm_uniq t ⟨⟨hxm_mem.1.trans ht.1, ht.2⟩, ht0⟩]
  rcases le_or_gt x xₘ with hle_m | hgt
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (canonPotential κ X_c)
      (canonPotentialDeriv κ X_c) hx.1 hcont.continuousOn
      (fun t _ ↦ hasDerivAt_canonPotential κ X_c t)
    have hc_pos := deriv_pos_left_of_saddle hx₁ hVxx₁ hnoL ⟨hc.1, hc.2.trans_le hle_m⟩
    rw [hce] at hc_pos; by_contra! hle
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hx.1).le]
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (canonPotential κ X_c)
      (canonPotentialDeriv κ X_c) hx.2 hcont.continuousOn
      (fun t _ ↦ hasDerivAt_canonPotential κ X_c t)
    have hc_neg := deriv_neg_right_of_saddle hx₂ hVxx₂ hnoR ⟨hgt.trans hc.1, hc.2⟩
    rw [hce] at hc_neg; by_contra! hle
    linarith [div_nonneg (sub_nonneg.mpr (by linarith : canonPotential κ X_c x ≤
      canonPotential κ X_c x₂)) (sub_pos.mpr hx.2).le]
theorem canonPotential_ge_on_Icc_of_heteroclinic {κ X_c x₁ x₂ : ℝ}
    (h : IsHeteroclinicExchange κ X_c x₁ x₂) {x : ℝ} (hx : x ∈ Set.Icc x₁ x₂) :
    canonPotential κ X_c x₁ ≤ canonPotential κ X_c x := by
  obtain rfl | hlt := eq_or_lt_of_le hx.1; · exact le_rfl
  obtain rfl | hgt := eq_or_lt_of_le hx.2; · exact h.2.2.2.2.2.1.le
  exact (canonPotential_gt_of_heteroclinic h ⟨hlt, hgt⟩).le

/-- Phase-plane heteroclinic orbit formula `P(s) = ± √(2 (V(X(s)) - E))`. -/
theorem heteroclinic_orbit_momentum {κ X_c X P E : ℝ}
    (hHam : canonHam κ X_c X P = E) (hV : E ≤ canonPotential κ X_c X) :
    P ^ 2 = 2 * (canonPotential κ X_c X - E) ∧
      (P = Real.sqrt (2 * (canonPotential κ X_c X - E)) ∨
       P = -Real.sqrt (2 * (canonPotential κ X_c X - E))) := by
  have hsq : P ^ 2 = 2 * (canonPotential κ X_c X - E) := by rw [canonHam] at hHam; linarith
  refine ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩; rw [hsq, Real.sq_sqrt (by linarith)]
theorem canonPotential_sym_xc_zero (κ x : ℝ) :
    canonPotential κ 0 (-x) = canonPotential κ 0 x := by rw [canonPotential, canonPotential]; ring
theorem canonPotential_reflect (κ X_c x : ℝ) : canonPotential κ (-X_c) (-x) =
    canonPotential κ X_c x := by rw [canonPotential, canonPotential]; ring
theorem isHeteroclinicExchange_neg_iff (κ X_c x₁ x₂ : ℝ) :
    IsHeteroclinicExchange κ (-X_c) (-x₂) (-x₁) ↔ IsHeteroclinicExchange κ X_c x₁ x₂ := by
  have hVx : ∀ t, canonPotentialDeriv κ (-X_c) (-t) = -canonPotentialDeriv κ X_c t := fun t ↦ by
    rw [canonPotentialDeriv_expanded, canonPotentialDeriv_expanded]; ring
  have hVxx : ∀ t, canonPotentialSecondDeriv κ (-t) = canonPotentialSecondDeriv κ t := fun t ↦ by
    rw [canonPotentialSecondDeriv_expanded, canonPotentialSecondDeriv_expanded]; ring
  constructor
  · rintro ⟨hlt, hx2, hx1, h2, h1, heq, ⟨m, ⟨hm, hm0⟩, hmu⟩⟩
    refine ⟨by linarith, by linarith [hVx x₁], by linarith [hVx x₂], by rwa [← hVxx x₁],
      by rwa [← hVxx x₂], by simpa [canonPotential_reflect] using heq.symm, ⟨-m, ⟨⟨by
        linarith [hm.2], by linarith [hm.1]⟩,
      by have := hVx (-m); rw [neg_neg, hm0] at this; linarith⟩, fun y hy ↦ ?_⟩⟩
    linarith [hmu (-y) ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, by rw [hVx, hy.2, neg_zero]⟩]
  · rintro ⟨hlt, hx1, hx2, h1, h2, heq, ⟨m, ⟨hm, hm0⟩, hmu⟩⟩
    refine ⟨by linarith, by rw [hVx, hx2, neg_zero], by rw [hVx, hx1, neg_zero], by rwa [hVxx],
      by rwa [hVxx], by simpa [canonPotential_reflect] using heq.symm, ⟨-m, ⟨⟨by linarith [hm.2],
        by linarith [hm.1]⟩, by rw [hVx, hm0, neg_zero]⟩, fun y hy ↦ ?_⟩⟩
    have hm' := hVx (-y); rw [neg_neg, hy.2] at hm'
    linarith [hmu (-y) ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, by linarith⟩]

/-- At `X_c = 0` and `0 < κ < 1/3`, `V(0) < V(±symEquilSaddle κ)` and `(-symEquilSaddle κ,
symEquilSaddle κ)` contains three interior critical points. -/
theorem sym_xc_zero_not_heteroclinic {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1 / 3) :
    canonPotential κ 0 (-symEquilSaddle κ) = canonPotential κ 0 (symEquilSaddle κ) ∧
    canonPotential κ 0 0 < canonPotential κ 0 (symEquilSaddle κ) ∧
    ¬ IsHeteroclinicExchange κ 0 (-symEquilSaddle κ) (symEquilSaddle κ) := by
  have hord := symEquil_ordering hκ0 hκ1
  have hs_pos : 0 < symEquilSaddle κ := by linarith [hord.1, hord.2.1, hord.2.2.1]
  refine ⟨canonPotential_sym_xc_zero κ _, ?_, fun ⟨_, _, _, _, _, _, ⟨m, _, hmu⟩⟩ ↦ ?_⟩
  · rw [show canonPotential κ 0 0 = 0 by norm_num [canonPotential], canonPotential]
    have h1 : 0 < (κ / 2) * (symEquilSaddle κ - 0) ^ 2 := by
      rw [sub_zero]; exact mul_pos (half_pos hκ0) (sq_pos_of_pos hs_pos)
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (symEquilSaddle κ -
      symEquilSaddle κ ^ 3))]
  · have hm0 := hmu 0 ⟨⟨by linarith, hs_pos⟩, (equilibria_sym_five hκ0 hκ1 0).mpr (Or.inl rfl)⟩
    have hmc := hmu (symEquilCenter κ) ⟨⟨by linarith, by linarith [hord.2.1, hord.2.2.1]⟩,
      (equilibria_sym_five hκ0 hκ1 _).mpr (Or.inr (Or.inl rfl))⟩
    linarith [hord.1]

/-- Parametric heteroclinic-exchange stiffness `κ(s) = (5 s^2 - 1)(s^2 - 1) / 3`. -/
noncomputable def heteroclinicKappa (s : ℝ) : ℝ := (5 * s ^ 2 - 1) * (s ^ 2 - 1) / 3
/-- Parametric heteroclinic-exchange target `X_c(s) = 2 s^3 / (5 s^2 - 1)`. -/
noncomputable def heteroclinicXc (s : ℝ) : ℝ := 2 * s ^ 3 / (5 * s ^ 2 - 1)
/-- Lower saddle `X_{s,1}(s)` along the parametric heteroclinic-exchange branch. -/
noncomputable def heteroclinicSaddle1 (s : ℝ) : ℝ := (s - Real.sqrt ((8 - 5 * s ^ 2) / 3)) / 2
/-- Upper saddle `X_{s,2}(s)` along the parametric heteroclinic-exchange branch. -/
noncomputable def heteroclinicSaddle2 (s : ℝ) : ℝ := (s + Real.sqrt ((8 - 5 * s ^ 2) / 3)) / 2
private lemma heteroclinic_poly_factor (s x : ℝ) (hs_ne : 5 * s ^ 2 - 1 ≠ 0) :
    canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s) x =
      (x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3) *
        (3 * x ^ 3 + 3 * s * x ^ 2 + (s ^ 2 - 2) * x - s ^ 3) := by
  rw [canonPotentialDeriv_expanded, heteroclinicKappa, heteroclinicXc]; field_simp; ring
private lemma heteroclinic_saddle_quad {s : ℝ} (hs8 : 5 * s ^ 2 < 8) (x : ℝ) :
    x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3 =
      (x - heteroclinicSaddle1 s) * (x - heteroclinicSaddle2 s) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (8 - 5 * s ^ 2) / 3 by linarith)
  simp only [heteroclinicSaddle1, heteroclinicSaddle2]
  calc x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3 = (x - s / 2) ^ 2 - ((8 - 5 * s ^ 2) / 3) / 4 := by ring
    _ = (x - s / 2) ^ 2 - Real.sqrt ((8 - 5 * s ^ 2) / 3) ^ 2 / 4 := by rw [hsq]
    _ = _ := by ring
private lemma heteroclinic_energy_factor (s x : ℝ) (hs_ne : 5 * s ^ 2 - 1 ≠ 0) :
    2 * (canonPotential (heteroclinicKappa s) (heteroclinicXc s) x - (heteroclinicKappa s *
      heteroclinicXc s ^ 2 - ((2 * s ^ 2 - 2) / 3) ^ 2 * ((5 * s ^ 2 - 2) / 3)) / 2) =
      (x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3) ^ 2 * (x ^ 2 + 2 * s * x + (5 * s ^ 2 - 2) / 3) := by
  rw [canonPotential, heteroclinicKappa, heteroclinicXc]; field_simp; ring
private lemma heteroclinic_secondDeriv_eq (s x : ℝ) (hs_ne : 5 * s ^ 2 - 1 ≠ 0) :
    canonPotentialSecondDeriv (heteroclinicKappa s) x =
      (2 * x - s) * (3 * x ^ 3 + 3 * s * x ^ 2 + (s ^ 2 - 2) * x - s ^ 3) +
        (x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3) * ((3 * x + s) ^ 2 - 2) := by
  have hdq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - s * t + (2 * s ^ 2 - 2) / 3) (2 * x - s) x := by
    refine (((hasDerivAt_id' x).fun_pow 2).fun_sub ((hasDerivAt_id' x).const_mul s)
      |>.add_const ((2 * s ^ 2 - 2) / 3)).congr_deriv ?_; norm_num
  have hdC : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 3 + 3 * s * t ^ 2 + (s ^ 2 - 2) * t - s ^ 3)
      ((3 * x + s) ^ 2 - 2) x := by
    have h3 := ((hasDerivAt_id' x).fun_pow 3).const_mul 3
    have h2 := ((hasDerivAt_id' x).fun_pow 2).const_mul (3 * s)
    have h1 := (hasDerivAt_id' x).const_mul (s ^ 2 - 2)
    refine (((h3.fun_add h2).fun_add h1).sub_const (s ^ 3)).congr_deriv ?_; norm_num; ring
  have hd1 := hasDerivAt_canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s) x
  rw [show canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s) = fun t ↦
      (t ^ 2 - s * t + (2 * s ^ 2 - 2) / 3) * (3 * t ^ 3 + 3 * s * t ^ 2 +
        (s ^ 2 - 2) * t - s ^ 3) from funext fun t ↦ heteroclinic_poly_factor s t hs_ne] at hd1
  exact hd1.unique (hdq.fun_mul hdC)
private lemma cubic_factor_unique_pos_root {s x₁ x₂ : ℝ} (hs1 : 1 < s) (hx1_pos : 0 < x₁)
    (hx12 : x₁ < x₂) (hCx1 : 3 * x₁ ^ 3 + 3 * s * x₁ ^ 2 + (s ^ 2 - 2) * x₁ - s ^ 3 < 0)
    (hCx2 : 0 < 3 * x₂ ^ 3 + 3 * s * x₂ ^ 2 + (s ^ 2 - 2) * x₂ - s ^ 3) :
    ∃! xₘ ∈ Set.Ioo x₁ x₂, 3 * xₘ ^ 3 + 3 * s * xₘ ^ 2 + (s ^ 2 - 2) * xₘ - s ^ 3 = 0 := by
  let C : ℝ → ℝ := fun x ↦ 3 * x ^ 3 + 3 * s * x ^ 2 + (s ^ 2 - 2) * x - s ^ 3
  have hcontC : Continuous C := by dsimp [C]; fun_prop
  have hC_deriv : ∀ x : ℝ, HasDerivAt C ((3 * x + s) ^ 2 - 2) x := fun x ↦ by
    refine (((((hasDerivAt_id' x).fun_pow 3).const_mul 3).fun_add
      (((hasDerivAt_id' x).fun_pow 2).const_mul (3 * s))).fun_add
      ((hasDerivAt_id' x).const_mul (s ^ 2 - 2)) |>.sub_const (s ^ 3)).congr_deriv ?_
    norm_num; ring
  obtain ⟨xₘ, hxm_mem, hxm_C⟩ := intermediate_value_Ioo hx12.le hcontC.continuousOn ⟨hCx1, hCx2⟩
  let xstar := (Real.sqrt 2 - s) / 3
  have hleft : ∀ x : ℝ, 0 ≤ x → x ≤ xstar → C x < 0 := fun x hx0 hxxs ↦ by
    have hC0 : C 0 < 0 := by dsimp [C]; nlinarith
    obtain rfl | hx_pos := eq_or_lt_of_le hx0; · exact hC0
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope C (fun t ↦ (3 * t + s) ^ 2 - 2)
      hx_pos hcontC.continuousOn (fun t _ ↦ hC_deriv t)
    have hc_lt : 3 * c + s < Real.sqrt 2 := by
      have : c < xstar := hc.2.trans_le hxxs; dsimp [xstar] at this; linarith
    have hder_neg : (3 * c + s) ^ 2 - 2 < 0 := by
      linarith [(sq_lt_sq₀ (by linarith [hc.1]) (by positivity)).mpr hc_lt,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hce, sub_zero] at hder_neg
    by_contra! hge; linarith [div_nonneg (sub_nonneg.mpr (by linarith : C 0 ≤ C x)) hx_pos.le]
  have hmono_right : ∀ a b : ℝ, max 0 xstar ≤ a → a < b → C a < C b := fun a b ha hab ↦ by
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope C (fun t ↦ (3 * t + s) ^ 2 - 2)
      hab hcontC.continuousOn (fun t _ ↦ hC_deriv t)
    have hcs : Real.sqrt 2 < 3 * c + s := by
      have : xstar < c := ((le_max_right 0 xstar).trans ha).trans_lt hc.1
      dsimp [xstar] at this; linarith
    have hder_pos : 0 < (3 * c + s) ^ 2 - 2 := by
      linarith [(sq_lt_sq₀ (by positivity) ((Real.sqrt_nonneg 2).trans hcs.le)).mpr hcs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hce] at hder_pos; by_contra! hle
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hab).le]
  have hge_max : ∀ z ∈ Set.Ioo x₁ x₂, C z = 0 → max 0 xstar ≤ z := fun z hz hz0 ↦ by
    by_contra! hlt; rcases lt_max_iff.mp hlt with h0 | hxs
    · linarith [hx1_pos.trans hz.1]
    · linarith [hleft z (hx1_pos.trans hz.1).le hxs.le]
  refine ⟨xₘ, ⟨hxm_mem, hxm_C⟩, fun y ⟨hy, hy0⟩ ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · linarith [hmono_right y xₘ (hge_max y hy hy0) hlt']
  · linarith [hmono_right xₘ y (hge_max xₘ hxm_mem hxm_C) hgt']
private lemma heteroclinicSaddle1_pos {s : ℝ} (hs1 : 1 < s) (hs8 : 5 * s ^ 2 < 8) :
    0 < heteroclinicSaddle1 s := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (8 - 5 * s ^ 2) / 3 by linarith)
  have hs2 : 1 < s ^ 2 := by nlinarith
  have hr_lt_s : Real.sqrt ((8 - 5 * s ^ 2) / 3) < s :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (by rw [hsq]; linarith)
  rw [heteroclinicSaddle1]; linarith

/-- Exact parametric family of heteroclinic-exchange parameters for `1 < s` and `5 s^2 < 8`. -/
theorem isHeteroclinicExchange_parametric {s : ℝ} (hs1 : 1 < s) (hs8 : 5 * s ^ 2 < 8) :
    IsHeteroclinicExchange (heteroclinicKappa s) (heteroclinicXc s)
      (heteroclinicSaddle1 s) (heteroclinicSaddle2 s) := by
  have h5s : 0 < 5 * s ^ 2 - 1 := (by nlinarith)
  have hdisc : 0 < (8 - 5 * s ^ 2) / 3 := (by linarith)
  have hsqrt_pos := Real.sqrt_pos.mpr hdisc; have hsq := Real.sq_sqrt hdisc.le
  have hlt : heteroclinicSaddle1 s < heteroclinicSaddle2 s := by
    dsimp [heteroclinicSaddle1, heteroclinicSaddle2]; linarith
  have hq := heteroclinic_saddle_quad hs8
  have hq1 : heteroclinicSaddle1 s ^ 2 - s * heteroclinicSaddle1 s + (2 * s ^ 2 - 2) / 3 = 0 :=
    (by rw [hq]; ring)
  have hq2 : heteroclinicSaddle2 s ^ 2 - s * heteroclinicSaddle2 s + (2 * s ^ 2 - 2) / 3 = 0 :=
    (by rw [hq]; ring)
  have hVx1 : canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s)
      (heteroclinicSaddle1 s) = 0 := (by rw [heteroclinic_poly_factor s _ h5s.ne', hq1, zero_mul])
  have hVx2 : canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s)
      (heteroclinicSaddle2 s) = 0 := (by rw [heteroclinic_poly_factor s _ h5s.ne', hq2, zero_mul])
  have heq : canonPotential (heteroclinicKappa s) (heteroclinicXc s) (heteroclinicSaddle1 s) =
      canonPotential (heteroclinicKappa s) (heteroclinicXc s) (heteroclinicSaddle2 s) := by
    have e1 := heteroclinic_energy_factor s (heteroclinicSaddle1 s) h5s.ne'
    have e2 := heteroclinic_energy_factor s (heteroclinicSaddle2 s) h5s.ne'
    rw [hq1] at e1; rw [hq2] at e2; linarith
  let r := Real.sqrt ((8 - 5 * s ^ 2) / 3)
  have hr2 : 8 - 5 * s ^ 2 = 3 * r ^ 2 := by dsimp [r]; rw [hsq]; ring
  have hC_rem : ∀ x : ℝ, 3 * x ^ 3 + 3 * s * x ^ 2 + (s ^ 2 - 2) * x - s ^ 3 =
      (3 * x + 6 * s) * (x ^ 2 - s * x + (2 * s ^ 2 - 2) / 3) +
        (5 * s ^ 2 * (x - s) + 4 * s) := fun x ↦ by ring
  have hCx1_eq : 2 * (3 * heteroclinicSaddle1 s ^ 3 + 3 * s * heteroclinicSaddle1 s ^ 2 +
      (s ^ 2 - 2) * heteroclinicSaddle1 s - s ^ 3) = r * (3 * s * r - 5 * s ^ 2) := by
    rw [hC_rem, hq1, mul_zero, zero_add,
      show heteroclinicSaddle1 s - s = (-s - r) / 2 by dsimp [heteroclinicSaddle1, r]; ring]
    nlinarith [hr2]
  have hCx2_eq : 2 * (3 * heteroclinicSaddle2 s ^ 3 + 3 * s * heteroclinicSaddle2 s ^ 2 +
      (s ^ 2 - 2) * heteroclinicSaddle2 s - s ^ 3) = r * (3 * s * r + 5 * s ^ 2) := by
    rw [hC_rem, hq2, mul_zero, zero_add,
      show heteroclinicSaddle2 s - s = (-s + r) / 2 by dsimp [heteroclinicSaddle2, r]; ring]
    nlinarith [hr2]
  have hCx1 : 3 * heteroclinicSaddle1 s ^ 3 + 3 * s * heteroclinicSaddle1 s ^ 2 +
      (s ^ 2 - 2) * heteroclinicSaddle1 s - s ^ 3 < 0 := by
    have hsr : 3 * s * r < 5 * s ^ 2 := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      have hr2' : r ^ 2 = (8 - 5 * s ^ 2) / 3 := hsq; have hs2 : 1 < s ^ 2 := by nlinarith
      nlinarith [hr2', hs2])
    nlinarith [hCx1_eq, hsqrt_pos]
  have hCx2 : 0 < 3 * heteroclinicSaddle2 s ^ 3 + 3 * s * heteroclinicSaddle2 s ^ 2 +
      (s ^ 2 - 2) * heteroclinicSaddle2 s - s ^ 3 := by
    have : 0 < 3 * s * r + 5 * s ^ 2 := (by positivity); nlinarith [hCx2_eq, hsqrt_pos]
  have hVxx1 : 0 < canonPotentialSecondDeriv (heteroclinicKappa s) (heteroclinicSaddle1 s) := by
    rw [heteroclinic_secondDeriv_eq s _ h5s.ne', hq1, zero_mul, add_zero,
      show 2 * heteroclinicSaddle1 s - s = -r by dsimp [heteroclinicSaddle1, r]; ring]
    nlinarith [hsqrt_pos, hCx1]
  have hVxx2 : 0 < canonPotentialSecondDeriv (heteroclinicKappa s) (heteroclinicSaddle2 s) := by
    rw [heteroclinic_secondDeriv_eq s _ h5s.ne', hq2, zero_mul, add_zero,
      show 2 * heteroclinicSaddle2 s - s = r by dsimp [heteroclinicSaddle2, r]; ring]
    nlinarith [hsqrt_pos, hCx2]
  obtain ⟨xₘ, ⟨hxm_mem, hxm_C⟩, hxm_uniq⟩ :=
    cubic_factor_unique_pos_root hs1 (heteroclinicSaddle1_pos hs1 hs8) hlt hCx1 hCx2
  refine ⟨hlt, hVx1, hVx2, hVxx1, hVxx2, heq, ⟨xₘ, ⟨hxm_mem, ?_⟩, ?_⟩⟩
  · rw [heteroclinic_poly_factor s xₘ h5s.ne', hxm_C, mul_zero]
  · intro y ⟨hy, hy0⟩
    rw [heteroclinic_poly_factor s y h5s.ne', hq y, mul_eq_zero, mul_eq_zero] at hy0
    exact hxm_uniq y ⟨hy, hy0.resolve_left (by rintro (h1 | h2) <;> linarith [hy.1, hy.2])⟩

/-- Explicit rational heteroclinic-exchange witness at `(κ, X_c) = (327/256, 125/218)`. -/
theorem isHeteroclinicExchange_rational_witness :
    IsHeteroclinicExchange (327 / 256) (125 / 218) (1 / 2) (3 / 4) ∧
    IsHeteroclinicExchange (327 / 256) (-(125 / 218)) (-(3 / 4)) (-(1 / 2)) := by
  have h := isHeteroclinicExchange_parametric (s := 5 / 4) (by norm_num) (by norm_num)
  have hκ : heteroclinicKappa (5 / 4) = 327 / 256 := (by rw [heteroclinicKappa]; norm_num)
  have hXc : heteroclinicXc (5 / 4) = 125 / 218 := (by rw [heteroclinicXc]; norm_num)
  have hr : Real.sqrt ((8 - 5 * (5 / 4 : ℝ) ^ 2) / 3) = 1 / 4 := by
    rw [show (8 - 5 * (5 / 4 : ℝ) ^ 2) / 3 = (1 / 4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hx1 : heteroclinicSaddle1 (5 / 4) = 1 / 2 := (by rw [heteroclinicSaddle1, hr]; norm_num)
  have hx2 : heteroclinicSaddle2 (5 / 4) = 3 / 4 := (by rw [heteroclinicSaddle2, hr]; norm_num)
  rw [hκ, hXc, hx1, hx2] at h
  exact ⟨h, (isHeteroclinicExchange_neg_iff (327 / 256) (125 / 218) (1 / 2) (3 / 4)).mpr h⟩

/-- Untilted (`κ = 0`) heteroclinic-exchange witnesses on `(-1, 0)` and `(0, 1)`, plus
equal-energy target selection `V(0) = V(1) ↔ X_c = 1/2`. -/
theorem isHeteroclinicExchange_untilted (X_c : ℝ) :
    IsHeteroclinicExchange 0 X_c 0 1 ∧ IsHeteroclinicExchange 0 X_c (-1) 0 ∧
    ∀ {κ : ℝ}, κ ≠ 0 → (canonPotential κ X_c 0 = canonPotential κ X_c 1 ↔ X_c = 1 / 2) := by
  have h01_all : ∀ c : ℝ, IsHeteroclinicExchange 0 c 0 1 := fun c ↦ by
    refine ⟨by norm_num, by norm_num [canonPotentialDeriv], by norm_num [canonPotentialDeriv],
      by norm_num [canonPotentialSecondDeriv], by norm_num [canonPotentialSecondDeriv],
      by norm_num [canonPotential], ?_⟩
    have hsq : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    refine ⟨Real.sqrt (1 / 3), ⟨⟨Real.sqrt_pos.mpr (by norm_num),
      by simpa using Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) / 3 < 1 by norm_num)⟩, ?_⟩, ?_⟩
    · rw [canonPotentialDeriv, zero_mul, zero_add,
        show 1 - 3 * Real.sqrt (1 / 3) ^ 2 = 0 by rw [hsq]; ring, mul_zero]
    · intro y ⟨hy, hy0⟩
      rw [canonPotentialDeriv, zero_mul, zero_add, mul_eq_zero] at hy0
      have hne0 : y - y ^ 3 ≠ 0 := by
        rw [show y - y ^ 3 = y * (1 - y ^ 2) by ring]
        exact mul_ne_zero hy.1.ne' (sub_ne_zero.mpr (by nlinarith [hy.1, hy.2]))
      have hy2 : y ^ 2 = Real.sqrt (1 / 3) ^ 2 := (by rw [hsq]; linarith [hy0.resolve_left hne0])
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | hneg; · rfl
      · exfalso; linarith [hy.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)]
  have hm10 : IsHeteroclinicExchange 0 X_c (-1) 0 := by
    simpa using (isHeteroclinicExchange_neg_iff 0 (-X_c) 0 1).mpr (h01_all (-X_c))
  refine ⟨h01_all X_c, hm10, fun {κ} hκ ↦ ?_⟩
  rw [canonPotential, canonPotential]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have h0 : κ * (2 * X_c - 1) = 0 := by linarith
  linarith [(mul_eq_zero.mp h0).resolve_left hκ]

/-- Existence of the codimension-two saddle-heteroclinic interaction point where a parametric
heteroclinic-exchange branch simultaneously intersects a fold bifurcation. -/
theorem exists_codim2_saddle_heteroclinic :
    ∃ s : ℝ, 1 < s ∧ 5 * s ^ 2 < 8 ∧
      IsHeteroclinicExchange (heteroclinicKappa s) (heteroclinicXc s)
        (heteroclinicSaddle1 s) (heteroclinicSaddle2 s) ∧
      ∃ x_fold : ℝ, x_fold < heteroclinicSaddle1 s ∧
        canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s) x_fold = 0 ∧
        canonPotentialSecondDeriv (heteroclinicKappa s) x_fold = 0 := by
  let g : ℝ → ℝ := fun s ↦ 10 * s ^ 3 - 6 * s - 4 * Real.sqrt 2
  have hg_cont : ContinuousOn g (Set.Icc 1 (6 / 5)) := by dsimp [g]; fun_prop
  have hg1 : g 1 < 0 := by
    dsimp [g]; linarith [show (1 : ℝ) < Real.sqrt 2 by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
  have hg2 : 0 < g (6 / 5) := by
    dsimp [g]; linarith [(sq_lt_sq₀ (by positivity) (by norm_num)).mp (by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num : (4 * Real.sqrt 2) ^ 2 < (252 / 25) ^ 2)]
  obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 6 / 5)
    hg_cont ⟨hg1.le, hg2.le⟩
  have hs1 : 1 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by rw [← h] at hs0; linarith
  have hs2 : s < 6 / 5 := lt_of_le_of_ne hs_mem.2 fun h ↦ by rw [h] at hs0; linarith
  have hs8 : 5 * s ^ 2 < 8 := (by nlinarith); have h5s : 0 < 5 * s ^ 2 - 1 := (by nlinarith)
  let x_fold := (-s - Real.sqrt 2) / 3
  have hxf_lt : x_fold < heteroclinicSaddle1 s := by
    have : x_fold < 0 := by dsimp [x_fold]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [heteroclinicSaddle1_pos hs1 hs8]
  have hC_fold : 3 * x_fold ^ 3 + 3 * s * x_fold ^ 2 + (s ^ 2 - 2) * x_fold - s ^ 3 = 0 := by
    have hsq2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hg_eq : 10 * s ^ 3 - 6 * s = 4 * Real.sqrt 2 := by dsimp [g] at hs0; linarith
    rw [show 3 * x_fold ^ 3 + 3 * s * x_fold ^ 2 + (s ^ 2 - 2) * x_fold - s ^ 3 =
        (-(Real.sqrt 2 ^ 2 * Real.sqrt 2) + 6 * Real.sqrt 2 - (10 * s ^ 3 - 6 * s)) / 9 by
      dsimp [x_fold]; ring, hsq2, hg_eq]; ring
  have hVx_fold : canonPotentialDeriv (heteroclinicKappa s) (heteroclinicXc s) x_fold = 0 :=
    (by rw [heteroclinic_poly_factor s x_fold h5s.ne', hC_fold, mul_zero])
  have hVxx_fold : canonPotentialSecondDeriv (heteroclinicKappa s) x_fold = 0 := by
    rw [heteroclinic_secondDeriv_eq s x_fold h5s.ne', hC_fold, mul_zero, zero_add,
      show (3 * x_fold + s) ^ 2 - 2 = 0 by
        rw [show 3 * x_fold + s = -Real.sqrt 2 by dsimp [x_fold]; ring, neg_sq,
          Real.sq_sqrt (by norm_num)]; norm_num, mul_zero]
  exact ⟨s, hs1, hs8, isHeteroclinicExchange_parametric hs1 hs8,
    ⟨x_fold, hxf_lt, hVx_fold, hVxx_fold⟩⟩

end Papers.arxiv_2607_16188
