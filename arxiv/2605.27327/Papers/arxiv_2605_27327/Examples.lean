module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Hicken, "A collocation scheme that is
   equivalent to discontinuous Galerkin discretizations", arXiv:2605.27327v1,
   https://arxiv.org/abs/2605.27327v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27327.Stabilization

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Triangular Element Constructions, Advection, Negative Weights, and Multi-Element Burgers'

Formalization of Section 4 (`\label{sec:results}`) and the multi-element Remark of Section 3.1 of
Hicken (`arXiv:2605.27327`):

1. **Reference right triangle, Duffy map, PKD $P=1$ orthonormal basis, and SBP non-converse**
   (`\label{sec:results}` §4.1, `\label{thm:mc_are_sbp}`): `referenceRightTriangle`,
   `duffyTriangleMap`, `duffyTriangleMap_mem_referenceRightTriangle`, `duffyTriangleJacobianDet`,
   `pkdTriangleP1`, `pkdTriangleP1_orthonormal`, and `exists_diagonalNormSBP_not_mcOperator`.
2. **Constant-coefficient advection boundary flux partition and spectral equivalence**
   (`\label{eq:advection}`–`\label{eq:advection_semidis}`, `\label{eq:boundary_partition}`):
   `advectionBoundaryFlux`, `normalNegDiag`, `normalPosDiag`,
   `advection_boundary_partition`, `advectionMcMatrix`, `advectionDgMatrix`,
   `advectionMcForcing`, `advection_rhs_eq_linear`, and `advection_charpoly_eq`.
3. **Negative-weight quadrature witness (Liu & Vinokur 1998, Table 4, Quadrature 4c)**
   (`\label{sec:generalizations}`, `\label{sec:results}` §4.2): `liuVinokur4cNodes`,
   `liuVinokur4cWeights`, `liuVinokur4cWeights_ne_zero`, `liuVinokur4cWeights_has_neg`, and
   `liuVinokur4c_exact_monomials_deg4`.
4. **Multi-element 2D Burgers' equation: Standard MC, Entropy-Conservative MC, and Projected-EC**
   (`\label{sec:analysis}` §3.1 Remark, `\label{sec:results}` §4.3, `\label{eq:burgers}`):
   `multiElemMcStrongRhs`, `multiElemModalDGRhs`, `multiElem_standard_mc_eq_dg`,
   `burgersEcFlux`, `burgersEcFlux_entropy_identity`, `skewSbpOp`,
   `burgers_ec_volume_entropy_balance`, `multiElem_burgers_ec_entropy_conserved`,
   `burgers_ec_not_equiv_dg_witness`, and `multiElem_projected_ec_eq_dg`.

## Main declarations

- `Papers.arxiv_2605_27327`: `referenceRightTriangle`, `duffyTriangleMap`,
  `duffyTriangleMap_mem_referenceRightTriangle`, `duffyTriangleJacobianDet`, `pkdTriangleP1`,
  `pkdTriangleP1_orthonormal`, `exists_diagonalNormSBP_not_mcOperator`,
  `advectionBoundaryFlux`, `normalNegDiag`, `normalPosDiag`, `advection_boundary_partition`,
  `advectionMcMatrix`, `advectionDgMatrix`, `advectionMcForcing`, `advection_rhs_eq_linear`,
  `advection_charpoly_eq`, `liuVinokur4cNodes`, `liuVinokur4cWeights`,
  `liuVinokur4cWeights_ne_zero`, `liuVinokur4cWeights_has_neg`,
  `liuVinokur4c_exact_monomials_deg4`,
  `multiElemMcStrongRhs`, `multiElemModalDGRhs`, `multiElem_standard_mc_eq_dg`,
  `burgersEcFlux`, `burgersEcFlux_entropy_identity`, `skewSbpOp`,
  `burgers_ec_volume_entropy_balance`, `multiElem_burgers_ec_entropy_conserved`,
  `burgers_ec_not_equiv_dg_witness`, `multiElem_projected_ec_eq_dg`.

## Source correspondence

- `mc-sbp.tex` (`arXiv:2605.27327`):
  - `\label{sec:results}` §4.1 & `\label{thm:mc_are_sbp}` non-converse:
    `referenceRightTriangle`, `duffyTriangleMap`, `duffyTriangleMap_mem_referenceRightTriangle`,
    `duffyTriangleJacobianDet`, `pkdTriangleP1`, `pkdTriangleP1_orthonormal`,
    `exists_diagonalNormSBP_not_mcOperator`.
  - `\label{eq:advection}`–`\label{eq:advection_semidis}` (`\label{eq:boundary_partition}`):
    `advectionBoundaryFlux`, `normalNegDiag`, `normalPosDiag`, `advection_boundary_partition`,
    `advectionMcMatrix`, `advectionDgMatrix`, `advectionMcForcing`, `advection_rhs_eq_linear`,
    `advection_charpoly_eq`.
  - `\label{sec:results}` §4.2 negative-weight quadrature (`Liu1998exact` Table 4, Rule 4c):
    `liuVinokur4cNodes`, `liuVinokur4cWeights`, `liuVinokur4cWeights_ne_zero`,
    `liuVinokur4cWeights_has_neg`, `liuVinokur4c_exact_monomials_deg4`.
  - `\label{sec:analysis}` §3.1 Remark & `\label{sec:results}` §4.3 (`\label{eq:burgers}`):
    `multiElemMcStrongRhs`, `multiElemModalDGRhs`, `multiElem_standard_mc_eq_dg`,
    `burgersEcFlux`, `burgersEcFlux_entropy_identity`, `skewSbpOp`,
    `burgers_ec_volume_entropy_balance`, `multiElem_burgers_ec_entropy_conserved`,
    `burgers_ec_not_equiv_dg_witness`, `multiElem_projected_ec_eq_dg`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27327

open scoped Matrix

/-! ### 1. Reference Right Triangle, Duffy Map, PKD Basis, and SBP Non-Converse (§4.1) -/

section TriangleAndPKD

/-- Reference right triangle $\Omega = \{\bm{x} \in \mathbb{R}^2 : -1 \le x_1 \le 1,\;
-1 \le x_2 \le -x_1\}$ used in Section 4.1 and Section 4.2. -/
def referenceRightTriangle : Set (Fin 2 → ℝ) :=
  {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ -x 0}

/-- Collapsed-coordinate (Duffy) mapping
$\bm{x}(\bm{\xi}) = [\frac{1}{2}(1 + \xi_1)(1 - \xi_2) - 1,\; \xi_2]^T$ from $[-1, 1]^2$ to
`referenceRightTriangle` (`Dubiner1991spectral`). -/
noncomputable def duffyTriangleMap (ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 / 2 * (1 + ξ 0) * (1 - ξ 1) - 1, ξ 1]

/-- The Duffy mapping sends $[-1, 1]^2$ into `referenceRightTriangle`. -/
theorem duffyTriangleMap_mem_referenceRightTriangle {ξ : Fin 2 → ℝ}
    (hξ0 : ξ 0 ∈ Set.Icc (-1 : ℝ) 1) (hξ1 : ξ 1 ∈ Set.Icc (-1 : ℝ) 1) :
    duffyTriangleMap ξ ∈ referenceRightTriangle := by
  simp only [referenceRightTriangle, Set.mem_ofPred_eq, duffyTriangleMap, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rcases hξ0 with ⟨h0l, h0u⟩
  rcases hξ1 with ⟨h1l, h1u⟩
  have h1 : 0 ≤ 1 + ξ 0 := by linarith
  have h2 : 0 ≤ 1 - ξ 1 := by linarith
  refine ⟨?_, ?_, h1l, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Jacobian determinant $\det(D\bm{x}(\bm{\xi})) = \frac{1}{2}(1 - \xi_2)$ of the Duffy mapping,
which is nonnegative on $[-1, 1]^2$. -/
noncomputable def duffyTriangleJacobianDet (ξ : Fin 2 → ℝ) : ℝ :=
  1 / 2 * (1 - ξ 1)

theorem duffyTriangleJacobianDet_nonneg {ξ : Fin 2 → ℝ} (hξ1 : ξ 1 ≤ 1) :
    0 ≤ duffyTriangleJacobianDet ξ := by
  simp only [duffyTriangleJacobianDet]
  linarith

/-- Explicit degree-$P=1$ Proriol–Koornwinder–Dubiner (PKD) $L^2(\Omega)$-orthonormal basis
$\{\mathcal{V}_0, \mathcal{V}_1, \mathcal{V}_2\}$ on `referenceRightTriangle`:
$\mathcal{V}_0(x_1, x_2) = \frac{1}{\sqrt{2}}$,
$\mathcal{V}_1(x_1, x_2) = \frac{\sqrt{3}}{2}(2x_1 + x_2 + 1)$,
$\mathcal{V}_2(x_1, x_2) = \frac{3x_2 + 1}{2}$. -/
noncomputable def pkdTriangleP1 (j : Fin 3) (x : Fin 2 → ℝ) : ℝ :=
  match j with
  | 0 => 1 / Real.sqrt 2
  | 1 => Real.sqrt 3 / 2 * (2 * x 0 + x 1 + 1)
  | 2 => (3 * x 1 + 1) / 2

/-- The PKD degree-$P=1$ basis is $L^2$-orthonormal with respect to the Duffy-mapped measure on
$[-1, 1]^2$:
$\int_{-1}^1 \int_{-1}^1 \mathcal{V}_i(\bm{x}(\xi_1, \xi_2))
\mathcal{V}_j(\bm{x}(\xi_1, \xi_2)) \frac{1 - \xi_2}{2} \, d\xi_1 \, d\xi_2 = \delta_{ij}$. -/
theorem pkdTriangleP1_orthonormal (i j : Fin 3) :
    (∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
      pkdTriangleP1 i (duffyTriangleMap ![ξ₁, ξ₂]) *
        pkdTriangleP1 j (duffyTriangleMap ![ξ₁, ξ₂]) *
        duffyTriangleJacobianDet ![ξ₁, ξ₂]) =
      if i = j then 1 else 0 := by
  have hint : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume (-1) 1 := fun hf ↦ hf.intervalIntegrable _ _
  have hpoly : ∀ (a b c d : ℝ),
      (∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        (a * ξ₁ ^ 2 + b * ξ₁ + c) * (1 - ξ₂) ^ 3 + d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂)) =
      (2 * a / 3 + 2 * c) * 4 + d * 8 := by
    intro a b c d
    have hinner : ∀ ξ₂ : ℝ,
        (∫ ξ₁ in (-1 : ℝ)..1,
          (a * ξ₁ ^ 2 + b * ξ₁ + c) * (1 - ξ₂) ^ 3 + d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂)) =
        (2 * a / 3 + 2 * c) * (1 - ξ₂) ^ 3 + 2 * d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂) := by
      intro ξ₂
      have heq : (fun ξ₁ : ℝ ↦
          (a * ξ₁ ^ 2 + b * ξ₁ + c) * (1 - ξ₂) ^ 3 + d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂)) =
          (fun ξ₁ : ℝ ↦
            (a * (1 - ξ₂) ^ 3) * ξ₁ ^ 2 + (b * (1 - ξ₂) ^ 3) * ξ₁ +
              (c * (1 - ξ₂) ^ 3 + d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂))) := by
        ext ξ₁; ring
      rw [heq, intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
        intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      norm_num
      ring
    simp_rw [hinner]
    have houter : (fun ξ₂ : ℝ ↦
        (2 * a / 3 + 2 * c) * (1 - ξ₂) ^ 3 + 2 * d * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂)) =
        (fun ξ₂ : ℝ ↦
          (-(2 * a / 3 + 2 * c) - 18 * d) * ξ₂ ^ 3 +
          (3 * (2 * a / 3 + 2 * c) + 6 * d) * ξ₂ ^ 2 +
          (-3 * (2 * a / 3 + 2 * c) + 10 * d) * ξ₂ +
          ((2 * a / 3 + 2 * c) + 2 * d)) := by
      ext ξ₂; ring
    rw [houter, intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id,
      intervalIntegral.integral_const]
    norm_num
    ring
  have hcross : ∀ (e f : ℝ),
      (∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        (e * ξ₁ * (1 - ξ₂) ^ 2 + f * (3 * ξ₂ + 1) * (1 - ξ₂))) = 0 := by
    intro e f
    have hinner : ∀ ξ₂ : ℝ,
        (∫ ξ₁ in (-1 : ℝ)..1,
          (e * ξ₁ * (1 - ξ₂) ^ 2 + f * (3 * ξ₂ + 1) * (1 - ξ₂))) =
        2 * f * (3 * ξ₂ + 1) * (1 - ξ₂) := by
      intro ξ₂
      have heq : (fun ξ₁ : ℝ ↦
          e * ξ₁ * (1 - ξ₂) ^ 2 + f * (3 * ξ₂ + 1) * (1 - ξ₂)) =
          (fun ξ₁ : ℝ ↦ (e * (1 - ξ₂) ^ 2) * ξ₁ + f * (3 * ξ₂ + 1) * (1 - ξ₂)) := by
        ext ξ₁; ring
      rw [heq, intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
      ring
    simp_rw [hinner]
    have houter : (fun ξ₂ : ℝ ↦ 2 * f * (3 * ξ₂ + 1) * (1 - ξ₂)) =
        (fun ξ₂ : ℝ ↦ (-6 * f) * ξ₂ ^ 2 + (4 * f) * ξ₂ + 2 * f) := by
      ext ξ₂; ring
    rw [houter, intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const]
    norm_num
    ring
  fin_cases i <;> fin_cases j
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 1
    have h00 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        1 / 4 * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq]; ring
    simp_rw [h00, intervalIntegral.integral_const]
    have houter00 : (fun ξ₂ : ℝ ↦ (1 - -1 : ℝ) • (1 / 4 * (1 - ξ₂))) =
        (fun ξ₂ : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * ξ₂) := by
      ext ξ₂; rw [smul_eq_mul]; ring
    rw [houter00, intervalIntegral.integral_sub (hint (by fun_prop)) (hint (by fun_prop)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h01 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        (1 / Real.sqrt 2 * (Real.sqrt 3 / 2) / 2) * ξ₁ * (1 - ξ₂) ^ 2 +
          0 * (3 * ξ₂ + 1) * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h01]
    rw [hcross]
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h02 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        0 * ξ₁ * (1 - ξ₂) ^ 2 + (1 / Real.sqrt 2 / 4) * (3 * ξ₂ + 1) * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h02]
    rw [hcross]
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h10 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        (1 / Real.sqrt 2 * (Real.sqrt 3 / 2) / 2) * ξ₁ * (1 - ξ₂) ^ 2 +
          0 * (3 * ξ₂ + 1) * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h10]
    rw [hcross]
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 1
    have h11 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        ((3 / 8) * ξ₁ ^ 2 + 0 * ξ₁ + 0) * (1 - ξ₂) ^ 3 +
          0 * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt 3 / 2 * (2 * (1 / 2 * (1 + ξ₁) * (1 - ξ₂) - 1) + ξ₂ + 1)) *
            (Real.sqrt 3 / 2 * (2 * (1 / 2 * (1 + ξ₁) * (1 - ξ₂) - 1) + ξ₂ + 1)) *
            (1 / 2 * (1 - ξ₂))
          = (Real.sqrt 3 * Real.sqrt 3) / 8 * ξ₁ ^ 2 * (1 - ξ₂) ^ 3 := by ring
        _ = ((3 / 8) * ξ₁ ^ 2 + 0 * ξ₁ + 0) * (1 - ξ₂) ^ 3 +
              0 * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂) := by rw [hsq]; ring
    simp_rw [h11]
    rw [hpoly]
    norm_num
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h12 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2 := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h12]
    have hinner0 : ∀ ξ₂ : ℝ,
        (∫ ξ₁ in (-1 : ℝ)..1, (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2) = 0 := by
      intro ξ₂
      have heq : (fun ξ₁ : ℝ ↦ (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2) =
          (fun ξ₁ : ℝ ↦ (Real.sqrt 3 / 8 * (3 * ξ₂ + 1) * (1 - ξ₂) ^ 2) * ξ₁) := by
        ext ξ₁; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    simp_rw [hinner0]
    simp
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h20 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 0 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        0 * ξ₁ * (1 - ξ₂) ^ 2 + (1 / Real.sqrt 2 / 4) * (3 * ξ₂ + 1) * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h20]
    rw [hcross]
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 0
    have h21 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 1 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2 := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h21]
    have hinner0 : ∀ ξ₂ : ℝ,
        (∫ ξ₁ in (-1 : ℝ)..1, (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2) = 0 := by
      intro ξ₂
      have heq : (fun ξ₁ : ℝ ↦ (Real.sqrt 3 / 8 * (3 * ξ₂ + 1)) * ξ₁ * (1 - ξ₂) ^ 2) =
          (fun ξ₁ : ℝ ↦ (Real.sqrt 3 / 8 * (3 * ξ₂ + 1) * (1 - ξ₂) ^ 2) * ξ₁) := by
        ext ξ₁; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    simp_rw [hinner0]
    simp
  · change ∫ ξ₂ in (-1 : ℝ)..1, ∫ ξ₁ in (-1 : ℝ)..1,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] = 1
    have h22 : ∀ ξ₂ ξ₁ : ℝ,
        pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          pkdTriangleP1 2 (duffyTriangleMap ![ξ₁, ξ₂]) *
          duffyTriangleJacobianDet ![ξ₁, ξ₂] =
        (0 * ξ₁ ^ 2 + 0 * ξ₁ + 0) * (1 - ξ₂) ^ 3 +
          (1 / 8) * (3 * ξ₂ + 1) ^ 2 * (1 - ξ₂) := by
      intro ξ₂ ξ₁
      simp only [pkdTriangleP1, duffyTriangleMap, duffyTriangleJacobianDet,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h22]
    rw [hpoly]
    norm_num

/-- **Non-converse of Theorem 1 (`\label{thm:mc_are_sbp}`, Section 2.2 & Section 4.1)**:
There exists a degree-$P=0$, diagonal-norm SBP operator (`IsDiagonalNormSBP`) that is not a
modal-collocation operator (`¬ IsModalCollocationOp`). Specifically, for $N = 3$, $N_P = 1$,
equal positive weights $w = (1/3, 1/3, 1/3)$, and orthonormal constant Vandermonde matrix
$\mat{V} = [1, 1, 1]^T$, the skew-symmetric circulant operator $\mat{D}_{\mathrm{SBP}}$ is a
diagonal-norm SBP operator, whereas the unique MC operator is $\mat{0}_{3 \times 3}$. -/
theorem exists_diagonalNormSBP_not_mcOperator :
    let w : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let V : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 1]
    let V_x : Matrix (Fin 3) (Fin 1) ℝ := 0
    let D_sbp : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]
    IsDiagonalNormSBP V V_x w 0 D_sbp ∧ ¬ IsModalCollocationOp V V_x w D_sbp := by
  intro w V V_x D_sbp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, V_x, D_sbp, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [w]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [w, V, D_sbp, weightDiag_def, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro ⟨_, _, hD⟩
    have h01 := congrFun (congrFun hD 0) 1
    norm_num [w, V, V_x, D_sbp, mcOperator_def, weightDiag_def, Matrix.mul_apply,
      Fin.sum_univ_three] at h01

end TriangleAndPKD

/-! ### 2. Constant-Coefficient Advection Boundary Partition & Spectrum (§4.2) -/

section ConstantCoeffAdvection

/-- Upwind numerical boundary flux `\label{eq:advection_dis}` at boundary quadrature nodes:
$[\bm{f}_n^*(\bm{u}_-, \bm{g})]_m = \alpha_n(\hat{\bm{x}}_m) g_m$ if
$\alpha_n(\hat{\bm{x}}_m) \le 0$ (inflow $\Gamma^-$), and
$\alpha_n(\hat{\bm{x}}_m) u_{-,m}$ if $\alpha_n(\hat{\bm{x}}_m) > 0$ (outflow). -/
noncomputable def advectionBoundaryFlux {M : ℕ} (α_n u_minus g : Fin M → ℝ) : Fin M → ℝ :=
  fun m ↦ if α_n m ≤ 0 then α_n m * g m else α_n m * u_minus m

/-- Diagonal inflow normal-velocity matrix $[\mat{N}_-]_{mm} = \min(0, \alpha_n(\hat{\bm{x}}_m))$
(`\label{eq:boundary_partition}`). -/
def normalNegDiag {M : ℕ} (α_n : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun m ↦ min 0 (α_n m)

/-- Diagonal outflow normal-velocity matrix $[\mat{N}_+]_{mm} = \max(0, \alpha_n(\hat{\bm{x}}_m))$
(`\label{eq:boundary_partition}`). -/
def normalPosDiag {M : ℕ} (α_n : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun m ↦ max 0 (α_n m)

/-- Decomposition $\sum_{d=1}^D \alpha_d \mat{N}_{x_d} = \mat{N}_- + \mat{N}_+$ when
$[\mat{N}_{x_d}]_{mm} = n_{x_d}(\hat{\bm{x}}_m)$ and
$\alpha_n(\hat{\bm{x}}_m) = \sum_{d=1}^D \alpha_d n_{x_d}(\hat{\bm{x}}_m)$. -/
theorem sum_alpha_mul_normalDiag_eq_neg_add_pos {D M : ℕ}
    (α : Fin D → ℝ) (n_x : Fin D → Fin M → ℝ) :
    (∑ d : Fin D, α d • Matrix.diagonal (n_x d)) =
      normalNegDiag (fun m ↦ ∑ d : Fin D, α d * n_x d m) +
        normalPosDiag (fun m ↦ ∑ d : Fin D, α d * n_x d m) := by
  ext m₁ m₂
  simp only [normalNegDiag, normalPosDiag, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · rw [min_add_max, zero_add]
  · simp

/-- **Equation `\label{eq:boundary_partition}` (repaired sign)**: Boundary flux partition identity
for constant-coefficient advection:
$\mat{W}^{-1}\mat{R}_\Gamma^T \mat{W}_\Gamma
(\bm{f}_n^*(\mat{R}_\Gamma \bm{u}, \bm{g}) - \bm{f}_n(\bm{u})) =
\mat{W}^{-1}\mat{R}_\Gamma^T \mat{W}_\Gamma \mat{N}_- \bm{g} -
\mat{W}^{-1}\mat{R}_\Gamma^T \mat{W}_\Gamma \mat{N}_- \mat{R}_\Gamma \bm{u}$
(fixing the $+\mat{N}_+$ sign/subscript slip in `mc-sbp.tex` line 736 so that subtracting this
term yields `\label{eq:advection_semidis}` identically). -/
theorem advection_boundary_partition {D N M : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (R_Γ : Matrix (Fin M) (Fin N) ℝ)
    (W_Γ : Matrix (Fin M) (Fin M) ℝ) (α : Fin D → ℝ) (n_x : Fin D → Fin M → ℝ)
    (u : Fin N → ℝ) (g : Fin M → ℝ) :
    let α_n : Fin M → ℝ := fun m ↦ ∑ d : Fin D, α d * n_x d m
    (W⁻¹ * (R_Γ)ᵀ * W_Γ) *ᵥ
        (advectionBoundaryFlux α_n (R_Γ *ᵥ u) g -
          mcNormalFlux R_Γ (fun d ↦ Matrix.diagonal (n_x d)) (fun d y ↦ α d • y) u) =
      (W⁻¹ * (R_Γ)ᵀ * W_Γ * normalNegDiag α_n) *ᵥ g -
        (W⁻¹ * (R_Γ)ᵀ * W_Γ * normalNegDiag α_n * R_Γ) *ᵥ u := by
  intro α_n
  have hfn : mcNormalFlux R_Γ (fun d ↦ Matrix.diagonal (n_x d)) (fun d y ↦ α d • y) u =
      (normalNegDiag α_n + normalPosDiag α_n) *ᵥ (R_Γ *ᵥ u) := by
    have hsum : mcNormalFlux R_Γ (fun d ↦ Matrix.diagonal (n_x d)) (fun d y ↦ α d • y) u =
        (∑ d : Fin D, α d • Matrix.diagonal (n_x d)) *ᵥ (R_Γ *ᵥ u) := by
      simp only [mcNormalFlux_def, Matrix.sum_mulVec, Matrix.smul_mulVec]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
    rw [hsum, sum_alpha_mul_normalDiag_eq_neg_add_pos]
  have hdiff : advectionBoundaryFlux α_n (R_Γ *ᵥ u) g -
      (normalNegDiag α_n + normalPosDiag α_n) *ᵥ (R_Γ *ᵥ u) =
      normalNegDiag α_n *ᵥ g - normalNegDiag α_n *ᵥ (R_Γ *ᵥ u) := by
    ext m
    simp only [Pi.sub_apply, advectionBoundaryFlux, Matrix.add_mulVec, Pi.add_apply,
      normalNegDiag, normalPosDiag, Matrix.mulVec_diagonal]
    split_ifs with h
    · rw [min_eq_right h, max_eq_left h]
      ring
    · push Not at h
      rw [min_eq_left h.le, max_eq_right h.le]
      ring
  rw [hfn, hdiff, Matrix.mulVec_sub]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Linear MC advection system matrix
$\mat{A} = -\sum_{d=1}^D \alpha_d \mat{D}_{x_d} +
\mat{W}^{-1}\mat{R}_\Gamma^T \mat{W}_\Gamma \mat{N}_- \mat{R}_\Gamma$
(`\label{eq:advection_semidis}`). -/
noncomputable def advectionMcMatrix {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ : Matrix (Fin M) (Fin M) ℝ) (α : Fin D → ℝ) (n_x : Fin D → Fin M → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let R_Γ := mcBoundaryProj V_Γ V W;
  let α_n : Fin M → ℝ := fun m ↦ ∑ d : Fin D, α d * n_x d m;
  -(∑ d : Fin D, α d • mcOperator V (V_x d) W) +
    W⁻¹ * (R_Γ)ᵀ * W_Γ * normalNegDiag α_n * R_Γ

/-- Linear modal DG advection system matrix $\tilde{\mat{A}}$ associated with
`advectionMcMatrix`. -/
noncomputable def advectionDgMatrix {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (V_Γ : Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ : Matrix (Fin M) (Fin M) ℝ) (α : Fin D → ℝ) (n_x : Fin D → Fin M → ℝ) :
    Matrix (Fin NP) (Fin NP) ℝ :=
  let α_n : Fin M → ℝ := fun m ↦ ∑ d : Fin D, α d * n_x d m;
  (∑ d : Fin D, α d • ((V_x d)ᵀ * W * V)) - (V_Γ)ᵀ * W_Γ * normalPosDiag α_n * V_Γ

/-- Time-dependent advection boundary forcing $\bm{b}(t) = -\mat{W}^{-1}\mat{R}_\Gamma^T
\mat{W}_\Gamma \mat{N}_- \bm{g}(t)$ (`\label{eq:advection_semidis}`). -/
noncomputable def advectionMcForcing {N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (α_n : Fin M → ℝ) (g : ℝ → Fin M → ℝ) (t : ℝ) : Fin N → ℝ :=
  let R_Γ := mcBoundaryProj V_Γ V W;
  -((W⁻¹ * (R_Γ)ᵀ * W_Γ * normalNegDiag α_n) *ᵥ g t)

/-- **Equation `\label{eq:advection_semidis}`**: The constant-coefficient advection MC right-hand
side `\label{eq:advection_dis}` equals $\mat{A}\bm{u} + \bm{b}(t)$ where $\mat{A}$ is
`advectionMcMatrix` (`genLinearMcMatrix` with $\mat{C}_d = \alpha_d \mat{I}_N$ and
$\mat{F}^* = \mat{N}_+$). -/
theorem advection_rhs_eq_linear {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    (horth : massMatrix V (weightDiag w) = 1)
    (α : Fin D → ℝ) (n_x : Fin D → Fin M → ℝ)
    (g : ℝ → Fin M → ℝ) (u : Fin N → ℝ) (t : ℝ) :
    let W := weightDiag w
    let α_n : Fin M → ℝ := fun m ↦ ∑ d : Fin D, α d * n_x d m
    mcStrongRhs V V_x W V_Γ W_Γ (fun d ↦ Matrix.diagonal (n_x d))
        (fun d y ↦ α d • y) (advectionBoundaryFlux α_n) g (fun _ _ ↦ 0) u t =
      genLinearMcMatrix V V_x W V_Γ W_Γ (fun d ↦ Matrix.diagonal (n_x d))
        (fun d ↦ α d • (1 : Matrix (Fin N) (Fin N) ℝ)) (normalPosDiag α_n) *ᵥ u +
      advectionMcForcing V W V_Γ W_Γ α_n g t := by
  intro W α_n
  have horthW : massMatrix V W = 1 := horth
  have hpart := advection_boundary_partition W (mcBoundaryProj V_Γ V W) W_Γ α n_x u (g t)
  simp only [mcStrongRhs_def, genLinearMcMatrix_def, advectionMcForcing, mcOperator_def,
    mcBoundaryProj_def, genMcBoundaryProj_def, genMcOperator_def, horthW, inv_one,
    Matrix.mul_one] at hpart ⊢
  rw [hpart]
  have hsum_dir :
      (∑ d : Fin D, (V_x d * Vᵀ * W) *ᵥ (α d • u)) =
      (∑ d : Fin D, (V_x d * Vᵀ * W) * (α d • (1 : Matrix (Fin N) (Fin N) ℝ))) *ᵥ u := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  have hfn_mat :
      (∑ d : Fin D, Matrix.diagonal (n_x d) * (V_Γ * Vᵀ * W) *
        (α d • (1 : Matrix (Fin N) (Fin N) ℝ))) =
      (normalNegDiag α_n + normalPosDiag α_n) * (V_Γ * Vᵀ * W) := by
    rw [← sum_alpha_mul_normalDiag_eq_neg_add_pos, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hbnd_lin :
      (W⁻¹ * (V_Γ * Vᵀ * W)ᵀ * W_Γ *
        (normalPosDiag α_n * (V_Γ * Vᵀ * W) -
          ∑ d : Fin D, Matrix.diagonal (n_x d) * (V_Γ * Vᵀ * W) *
            (α d • (1 : Matrix (Fin N) (Fin N) ℝ)))) *ᵥ u =
      -((W⁻¹ * (V_Γ * Vᵀ * W)ᵀ * W_Γ * normalNegDiag α_n * (V_Γ * Vᵀ * W)) *ᵥ u) := by
    have hmat_eq :
        W⁻¹ * (V_Γ * Vᵀ * W)ᵀ * W_Γ *
          (normalPosDiag α_n * (V_Γ * Vᵀ * W) -
            ∑ d : Fin D, Matrix.diagonal (n_x d) * (V_Γ * Vᵀ * W) *
              (α d • (1 : Matrix (Fin N) (Fin N) ℝ))) =
        -(W⁻¹ * (V_Γ * Vᵀ * W)ᵀ * W_Γ * normalNegDiag α_n * (V_Γ * Vᵀ * W)) := by
      rw [hfn_mat, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      abel
    rw [hmat_eq, Matrix.neg_mulVec]
  rw [hsum_dir, Matrix.sub_mulVec, Matrix.neg_mulVec, hbnd_lin]
  simp only [Matrix.mulVec_zero, Matrix.mul_assoc, add_zero]
  abel

/-- **Spectral partitioning for constant-coefficient advection (`\label{cor:spectrum}`, §4.2)**:
For positive-interior compatible quadratures, the advection MC system matrix has characteristic
polynomial $\chi_{\mat{A}}(X) = \chi_{\tilde{\mat{A}}}(X) \cdot X^{N - N_P}$. -/
theorem advection_charpoly_eq {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (n_x : Fin D → Fin M → ℝ)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (Matrix.diagonal (n_x d)))
    (α : Fin D → ℝ) :
    let α_n : Fin M → ℝ := fun m ↦ ∑ d : Fin D, α d * n_x d m
    (genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ (fun d ↦ Matrix.diagonal (n_x d))
        (fun d ↦ α d • (1 : Matrix (Fin N) (Fin N) ℝ)) (normalPosDiag α_n)).charpoly =
      (genLinearDgMatrix V V_x (weightDiag w) V_Γ W_Γ
        (fun d ↦ α d • (1 : Matrix (Fin N) (Fin N) ℝ)) (normalPosDiag α_n)).charpoly *
        Polynomial.X ^ (N - NP) :=
  mc_linear_charpoly_eq hw horth hsub hcompat _ _

end ConstantCoeffAdvection

/-! ### 3. Negative-Weight Quadrature Witness (Liu & Vinokur 1998, Table 4, Rule 4c) -/

section NegativeWeightQuadrature

/-- The $N = 10$ nodes on `referenceRightTriangle` for the symmetric degree-$4$ exact quadrature
rule 4c of Liu & Vinokur (1998, Table 4), used in Section 4.2 (`P = 2`):
- nodes `0, 1, 2`: the three triangle vertices `(-1, -1)`, `(1, -1)`, `(-1, 1)`;
- node `3`: the triangle centroid `(-1/3, -1/3)`;
- nodes `4..9`: the 6 edge points with barycentric coordinates $(a, 1-a, 0)$ where
  $a = \frac{1}{2} + \frac{1}{2\sqrt{3}}$, $1-a = \frac{1}{2} - \frac{1}{2\sqrt{3}}$
  ($a(1-a) = 1/6$). -/
noncomputable def liuVinokur4cNodes (k : Fin 10) : Fin 2 → ℝ :=
  let a : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 3)
  let b : ℝ := 1 / 2 - 1 / (2 * Real.sqrt 3)
  match k with
  | 0 => ![-1, -1]
  | 1 => ![1, -1]
  | 2 => ![-1, 1]
  | 3 => ![-1 / 3, -1 / 3]
  | 4 => ![2 * a - 1, -1]
  | 5 => ![2 * b - 1, -1]
  | 6 => ![-1, 2 * a - 1]
  | 7 => ![-1, 2 * b - 1]
  | 8 => ![2 * a - 1, 2 * b - 1]
  | 9 => ![2 * b - 1, 2 * a - 1]

/-- Quadrature weights on `referenceRightTriangle` (area $2$) for Liu & Vinokur Rule 4c:
vertex weights $-1/30 < 0$, centroid weight $9/10$, and edge weights $1/5$. -/
noncomputable def liuVinokur4cWeights (k : Fin 10) : ℝ :=
  match k with
  | 0 | 1 | 2 => -1 / 30
  | 3 => 9 / 10
  | 4 | 5 | 6 | 7 | 8 | 9 => 1 / 5

/-- Every weight in Liu & Vinokur Rule 4c is strictly nonzero (`w k ≠ 0`), so $\mat{W}$ is
invertible (`\label{sec:generalizations}`). -/
theorem liuVinokur4cWeights_ne_zero (k : Fin 10) : liuVinokur4cWeights k ≠ 0 := by
  fin_cases k <;> norm_num [liuVinokur4cWeights]

/-- Liu & Vinokur Rule 4c has strictly negative vertex weights $-1/30 < 0$ (Section 4.2). -/
theorem liuVinokur4cWeights_has_neg :
    liuVinokur4cWeights 0 = -1 / 30 ∧ liuVinokur4cWeights 0 < 0 := by
  norm_num [liuVinokur4cWeights]

/-- Exact integration of all bivariate monomials $x_1^p x_2^q$ of total degree $p + q \le 4$ on
`referenceRightTriangle` by the 10-point negative-weight quadrature `liuVinokur4cNodes`,
`liuVinokur4cWeights`. -/
theorem liuVinokur4c_exact_monomials_deg4 (p q : ℕ) (hpq : p + q ≤ 4) :
    ∑ k : Fin 10, liuVinokur4cWeights k *
        (liuVinokur4cNodes k 0) ^ p * (liuVinokur4cNodes k 1) ^ q =
      ∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..(-y), x ^ p * y ^ q := by
  have hint : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume (-1) 1 := fun hf ↦ hf.intervalIntegrable _ _
  have hinner_int : ∀ (a b : ℕ),
      (∫ y in (-1 : ℝ)..1, ∫ x in (-1 : ℝ)..(-y), x ^ a * y ^ b) =
      ∫ y in (-1 : ℝ)..1, (((-y) ^ (a + 1) - (-1 : ℝ) ^ (a + 1)) / (a + 1 : ℝ)) * y ^ b := by
    intro a b
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, integral_pow]
  have hneg_int : ∀ (a b : ℕ),
      (∫ y in (-1 : ℝ)..1, (-y) ^ (a + 1) * y ^ b) =
        (-1 : ℝ) ^ (a + 1) * ∫ y in (-1 : ℝ)..1, y ^ (a + 1 + b) := by
    intro a b
    have heq : (fun y : ℝ ↦ (-y) ^ (a + 1) * y ^ b) =
        (fun y : ℝ ↦ (-1 : ℝ) ^ (a + 1) * y ^ (a + 1 + b)) := by
      ext y; rw [neg_pow, mul_assoc, ← pow_add]
    rw [heq, intervalIntegral.integral_const_mul]
  have hsqrt3_2 : (Real.sqrt 3 ^ 2)⁻¹ = 1 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt3_4 : (Real.sqrt 3 ^ 4)⁻¹ = 1 / 9 := by
    have h4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [h4]; norm_num
  have ha : 2 * (1 / 2 + 1 / (2 * Real.sqrt 3)) - 1 = 1 / Real.sqrt 3 := by ring
  have hb : 2 * (1 / 2 - 1 / (2 * Real.sqrt 3)) - 1 = -(1 / Real.sqrt 3) := by ring
  rw [hinner_int, Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLT, ↓reduceDIte,
    liuVinokur4cWeights, liuVinokur4cNodes,
    Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> try omega
  all_goals
    simp only [sub_div, sub_mul, div_mul_eq_mul_div]
    rw [intervalIntegral.integral_sub (hint (by fun_prop)) (hint (by fun_prop))]
    simp only [intervalIntegral.integral_div, hneg_int, intervalIntegral.integral_const_mul,
      integral_pow]
    ring_nf
  all_goals
    norm_num [hsqrt3_2, hsqrt3_4]

end NegativeWeightQuadrature

/-! ### 4. Multi-Element 2D Burgers' Equation: Standard, EC, and Projected-EC (§4.3) -/

section MultiElementBurgers

private theorem hasDerivWithinAt_pi_apply {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin n → E} {v : Fin n → E}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f v s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ f τ i) (v i) s t := by
  have h1 : ∀ j : Fin n, HasFDerivWithinAt (fun τ ↦ f τ j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j).comp
        (ContinuousLinearMap.toSpanSingleton ℝ v)) s t :=
    hasFDerivWithinAt_pi.mp hf.hasFDerivWithinAt
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using (h1 i).hasDerivWithinAt

private theorem hasDerivWithinAt_pi_of_apply {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin n → E} {v : Fin n → E}
    {s : Set ℝ} {t : ℝ} (hf : ∀ i : Fin n, HasDerivWithinAt (fun τ ↦ f τ i) (v i) s t) :
    HasDerivWithinAt f v s t := by
  have h1 : HasFDerivWithinAt (fun τ i ↦ f τ i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i)) s t :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (hf i).hasFDerivWithinAt
  have h2 : v =
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i)) 1 :=
    funext fun i ↦ by simp
  rw [h2]
  exact h1.hasDerivWithinAt

/-- Multi-element strong-form MC right-hand side on $K$ elements (`\label{sec:analysis}` §3.1
Remark & `\label{sec:results}` §4.3): elementwise MC volume/interface residual with element
coupling encoded in `f_star_elem`. -/
noncomputable def multiElemMcStrongRhs {K D N M NP : ℕ}
    (V : Fin K → Matrix (Fin N) (Fin NP) ℝ)
    (V_x : Fin K → Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Fin K → Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ : Fin K → Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin K → Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin K → Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star_elem : Fin K → (Fin K → Fin N → ℝ) → (Fin M → ℝ))
    (s : Fin K → (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin K → Fin N → ℝ) (t : ℝ) : Fin K → Fin N → ℝ :=
  fun k ↦
    let R_Γ := mcBoundaryProj (V_Γ k) (V k) (W k);
    -(∑ d : Fin D, mcOperator (V k) (V_x k d) (W k) *ᵥ f k d (u k)) -
      ((W k)⁻¹ * (R_Γ)ᵀ * (W_Γ k)) *ᵥ
        (f_star_elem k u - mcNormalFlux R_Γ (N_x k) (f k) (u k)) +
      (V k * (V k)ᵀ * W k) *ᵥ s k (u k) t

/-- Multi-element modal DG right-hand side on $K$ elements (`\label{sec:analysis}` §3.1 Remark &
`\label{sec:results}` §4.3). -/
def multiElemModalDGRhs {K D N M NP : ℕ}
    (V : Fin K → Matrix (Fin N) (Fin NP) ℝ)
    (V_x : Fin K → Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Fin K → Matrix (Fin M) (Fin NP) ℝ)
    (W_Γ : Fin K → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin K → Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star_elem : Fin K → (Fin K → Fin N → ℝ) → (Fin M → ℝ))
    (s : Fin K → (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u_tilde : Fin K → Fin NP → ℝ) (t : ℝ) : Fin K → Fin NP → ℝ :=
  fun k ↦
    (∑ d : Fin D, ((V_x k d)ᵀ * W k) *ᵥ f k d (V k *ᵥ u_tilde k)) -
      ((V_Γ k)ᵀ * W_Γ k) *ᵥ f_star_elem k (fun l ↦ V l *ᵥ u_tilde l) +
      ((V k)ᵀ * W k) *ᵥ s k (V k *ᵥ u_tilde k) t

/-- **Multi-element MC-DG equivalence (`\label{sec:analysis}` §3.1 Remark & Standard Burgers'
in §4.3)**: On a $K$-element mesh with elementwise positive-interior compatible quadratures,
if the coupled multi-element modal DG IVP has a unique solution $\tilde{\bm{u}}_k(t)$ on $[0, T]$,
then every coupled multi-element MC solution satisfies $\bm{u}_k(t) = \mat{V}_k \tilde{\bm{u}}_k(t)$
for all $k \in \mathrm{Fin}\, K$ and $t \in [0, T]$. -/
theorem multiElem_standard_mc_eq_dg {K D N M NP : ℕ}
    {V : Fin K → Matrix (Fin N) (Fin NP) ℝ}
    {V_x : Fin K → Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin K → Fin N → ℝ}
    {V_Γ : Fin K → Matrix (Fin M) (Fin NP) ℝ}
    {W_Γ : Fin K → Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin K → Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin K → Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star_elem : Fin K → (Fin K → Fin N → ℝ) → (Fin M → ℝ)}
    {s : Fin K → (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin K → Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ k : Fin K, ∀ i : Fin N, 0 < w k i)
    (horth : ∀ k : Fin K, massMatrix (V k) (weightDiag (w k)) = 1)
    (hsub : ∀ k : Fin K, ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x k d = V k * C)
    (hcompat : ∀ k : Fin K, ∀ d : Fin D,
      AreCompatibleQuadratures (V k) (V_x k d) (weightDiag (w k)) (V_Γ k) (W_Γ k) (N_x k d))
    {u_tilde : ℝ → Fin K → Fin NP → ℝ}
    (hdg_uniq : ∀ v : ℝ → Fin K → Fin NP → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt v
          (multiElemModalDGRhs V V_x (fun k ↦ weightDiag (w k)) V_Γ W_Γ f f_star_elem s
            (v t) t)
          (Set.Icc (0 : ℝ) T) t) →
      (∀ k : Fin K, v 0 k = ((V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t)
    {u : ℝ → Fin K → Fin N → ℝ}
    (hmc_ode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u
        (multiElemMcStrongRhs V V_x (fun k ↦ weightDiag (w k)) V_Γ W_Γ N_x f f_star_elem s
          (u t) t)
        (Set.Icc (0 : ℝ) T) t)
    (hmc_ic : ∀ k : Fin K, u 0 k = (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K, u t k = V k *ᵥ u_tilde t k := by
  let u_V : ℝ → Fin K → Fin NP → ℝ := fun t k ↦ ((V k)ᵀ * weightDiag (w k)) *ᵥ u t k
  have hu_eq_V : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K, u t k = V k *ᵥ u_V t k := by
    intro t ht k
    obtain ⟨_, Z, L_Z, _, hLZ_V, _, hdecomp⟩ :=
      exists_nullspace_complement_of_isUnit_mass
        (by rw [horth k, Matrix.det_one]; exact isUnit_one :
          IsUnit (massMatrix (V k) (weightDiag (w k))).det)
    have hode_k : ∀ τ ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s_t ↦ u s_t k)
          (mcStrongRhs (V k) (V_x k) (weightDiag (w k)) (V_Γ k) (W_Γ k) (N_x k) (f k)
            (fun _ _ ↦ f_star_elem k (u τ)) (fun _ ↦ 0) (s k) (u τ k) τ)
          (Set.Icc (0 : ℝ) T) τ := by
      intro τ hτ
      have h1 := hasDerivWithinAt_pi_apply (hmc_ode τ hτ) k
      simpa only [multiElemMcStrongRhs, mcStrongRhs_def] using h1
    have hLZ_const : ∀ τ ∈ Set.Icc (0 : ℝ) T, L_Z *ᵥ u τ k = L_Z *ᵥ u 0 k := by
      have hw0 : ∀ i : Fin N, w k i ≠ 0 := fun i ↦ (hw k i).ne'
      have hW_det : IsUnit (weightDiag (w k)).det := by
        rw [weightDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw0 i
      have hWT : (weightDiag (w k))ᵀ = weightDiag (w k) := Matrix.diagonal_transpose (w k)
      have hLZ_W : L_Z * (weightDiag (w k))⁻¹ * weightDiag (w k) = L_Z := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]
      have hd : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt (fun s_t ↦ L_Z *ᵥ u s_t k) 0 (Set.Icc (0 : ℝ) T) τ := by
        intro τ hτ
        have h2 := hasDerivWithinAt_mulVec L_Z (hode_k τ hτ)
        have h0 : L_Z *ᵥ mcStrongRhs (V k) (V_x k) (weightDiag (w k)) (V_Γ k) (W_Γ k) (N_x k)
            (f k) (fun _ _ ↦ f_star_elem k (u τ)) (fun _ ↦ 0) (s k) (u τ k) τ = 0 := by
          calc L_Z *ᵥ mcStrongRhs _ _ _ _ _ _ _ _ _ _ _ _
              = (L_Z * (weightDiag (w k))⁻¹) *ᵥ (weightDiag (w k) *ᵥ
                  mcStrongRhs _ _ _ _ _ _ _ _ _ _ _ _) := by
                rw [Matrix.mulVec_mulVec, hLZ_W]
            _ = (L_Z * (weightDiag (w k))⁻¹) *ᵥ
                  mcWeakRhs (V k) (V_x k) (weightDiag (w k)) (V_Γ k) (W_Γ k) (f k)
                    (fun _ _ ↦ f_star_elem k (u τ)) (fun _ ↦ 0) (s k) (u τ k) τ := by
                rw [weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs hw0 (horth k) (hsub k) (hcompat k)]
            _ = 0 := by
                have hpref : (L_Z * (weightDiag (w k))⁻¹) * (weightDiag (w k) * V k) = 0 := by
                  rw [← Matrix.mul_assoc, hLZ_W, hLZ_V]
                have hR : (L_Z * (weightDiag (w k))⁻¹) *
                    (mcBoundaryProj (V_Γ k) (V k) (weightDiag (w k)))ᵀ = 0 := by
                  calc (L_Z * (weightDiag (w k))⁻¹) *
                        (mcBoundaryProj (V_Γ k) (V k) (weightDiag (w k)))ᵀ
                      = ((L_Z * (weightDiag (w k))⁻¹) * (weightDiag (w k) * V k)) *
                          (V_Γ k)ᵀ := by
                        simp only [mcBoundaryProj_def, Matrix.transpose_mul,
                          Matrix.transpose_transpose, hWT, Matrix.mul_assoc]
                    _ = 0 := by rw [hpref, Matrix.zero_mul]
                rw [mcWeakRhs_def]
                dsimp only
                rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum]
                simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
                rw [hR, Matrix.zero_mul, Matrix.zero_mulVec, sub_zero]
                have hsum0 : ∑ d : Fin D, (L_Z * (weightDiag (w k))⁻¹ *
                    weightDiag (w k) * V k * (V_x k d)ᵀ * weightDiag (w k)) *ᵥ
                      f k d (u τ k) = 0 := by
                  refine Finset.sum_eq_zero fun d _ ↦ ?_
                  have hterm : L_Z * (weightDiag (w k))⁻¹ *
                      weightDiag (w k) * V k * (V_x k d)ᵀ * weightDiag (w k) = 0 := by
                    rw [hLZ_W, hLZ_V, Matrix.zero_mul, Matrix.zero_mul]
                  rw [hterm, Matrix.zero_mulVec]
                have hsrc0 : L_Z * (weightDiag (w k))⁻¹ *
                    weightDiag (w k) * V k * (V k)ᵀ * weightDiag (w k) = 0 := by
                  rw [hLZ_W, hLZ_V, Matrix.zero_mul, Matrix.zero_mul]
                rw [hsum0, hsrc0, Matrix.zero_mulVec, add_zero]
        simpa only [h0] using h2
      intro τ hτ
      have hnorm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
        (fun s_t hs_t ↦ (hd s_t hs_t).hasFDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ hτ
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      exact hnorm
    have hLZ_0 : L_Z *ᵥ u t k = 0 := by
      rw [hLZ_const t ht, hmc_ic k, Matrix.mulVec_mulVec]
      have h0 : L_Z * (V k * (V k)ᵀ * weightDiag (w k)) = 0 := by
        simp only [← Matrix.mul_assoc, hLZ_V, Matrix.zero_mul]
      rw [h0, Matrix.zero_mulVec]
    have hd_sim : V k * (massMatrix (V k) (weightDiag (w k)))⁻¹ * (V k)ᵀ * weightDiag (w k) +
        Z * L_Z = 1 := hdecomp
    rw [horth k, inv_one, Matrix.mul_one] at hd_sim
    calc u t k = 1 *ᵥ u t k := (Matrix.one_mulVec _).symm
      _ = (V k * (V k)ᵀ * weightDiag (w k) + Z * L_Z) *ᵥ u t k := by rw [hd_sim]
      _ = V k *ᵥ u_V t k + Z *ᵥ (L_Z *ᵥ u t k) := by
          simp only [u_V, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = V k *ᵥ u_V t k := by rw [hLZ_0, Matrix.mulVec_zero, add_zero]
  have huV_ode : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u_V
        (multiElemModalDGRhs V V_x (fun k ↦ weightDiag (w k)) V_Γ W_Γ f f_star_elem s
          (u_V t) t)
        (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    refine hasDerivWithinAt_pi_of_apply fun k ↦ ?_
    have hw0 : ∀ i : Fin N, w k i ≠ 0 := fun i ↦ (hw k i).ne'
    have hW_det : IsUnit (weightDiag (w k)).det := by
      rw [weightDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw0 i
    have hWT : (weightDiag (w k))ᵀ = weightDiag (w k) := Matrix.diagonal_transpose (w k)
    have hVW_W : ((V k)ᵀ * weightDiag (w k)) * (weightDiag (w k))⁻¹ * weightDiag (w k) =
        (V k)ᵀ * weightDiag (w k) := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]
    have h1 := hasDerivWithinAt_mulVec
      (u := fun τ ↦ u τ k)
      (u' := fun _ ↦ multiElemMcStrongRhs V V_x (fun l ↦ weightDiag (w l)) V_Γ W_Γ N_x f
        f_star_elem s (u t) t k)
      ((V k)ᵀ * weightDiag (w k))
      (hasDerivWithinAt_pi_apply (hmc_ode t ht) k)
    have hrhs_k : ((V k)ᵀ * weightDiag (w k)) *ᵥ
        multiElemMcStrongRhs V V_x (fun l ↦ weightDiag (w l)) V_Γ W_Γ N_x f f_star_elem s
          (u t) t k =
        multiElemModalDGRhs V V_x (fun l ↦ weightDiag (w l)) V_Γ W_Γ f f_star_elem s
          (u_V t) t k := by
      have hweak := weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs hw0 (horth k) (hsub k) (hcompat k)
        (f k) (fun _ _ ↦ f_star_elem k (u t)) (fun _ ↦ 0) (s k) (u t k) t
      have hpref : ((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *
          (weightDiag (w k) * V k) = 1 := by
        rw [← Matrix.mul_assoc, hVW_W, ← massMatrix_def, horth k]
      have hR_pref : ((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *
          (mcBoundaryProj (V_Γ k) (V k) (weightDiag (w k)))ᵀ = (V_Γ k)ᵀ := by
        calc ((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *
              (mcBoundaryProj (V_Γ k) (V k) (weightDiag (w k)))ᵀ
            = (((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *
                (weightDiag (w k) * V k)) * (V_Γ k)ᵀ := by
              simp only [mcBoundaryProj_def, Matrix.transpose_mul, Matrix.transpose_transpose,
                hWT, Matrix.mul_assoc]
          _ = (V_Γ k)ᵀ := by rw [hpref, Matrix.one_mul]
      have hfu : u t = fun l ↦ V l *ᵥ u_V t l := funext (hu_eq_V t ht)
      have huk_proj : (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ u t k = u t k := by
        simpa only [u_V, Matrix.mulVec_mulVec, Matrix.mul_assoc] using (hu_eq_V t ht k).symm
      calc ((V k)ᵀ * weightDiag (w k)) *ᵥ multiElemMcStrongRhs _ _ _ _ _ _ _ _ _ _ _ k
          = ((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *ᵥ
              (weightDiag (w k) *ᵥ mcStrongRhs (V k) (V_x k) (weightDiag (w k)) (V_Γ k) (W_Γ k)
                (N_x k) (f k) (fun _ _ ↦ f_star_elem k (u t)) (fun _ ↦ 0) (s k) (u t k) t) := by
            simp only [multiElemMcStrongRhs, mcStrongRhs_def, Matrix.mulVec_mulVec, hVW_W]
        _ = ((V k)ᵀ * weightDiag (w k) * (weightDiag (w k))⁻¹) *ᵥ
              mcWeakRhs (V k) (V_x k) (weightDiag (w k)) (V_Γ k) (W_Γ k) (f k)
                (fun _ _ ↦ f_star_elem k (u t)) (fun _ ↦ 0) (s k) (u t k) t := by
            rw [hweak]
        _ = multiElemModalDGRhs _ _ _ _ _ _ _ _ _ _ k := by
            rw [mcWeakRhs_def]
            dsimp only [multiElemModalDGRhs]
            rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp only [← Matrix.mul_assoc]
            rw [hR_pref, huk_proj, hfu]
            simp only [Matrix.mulVec_mulVec, hVW_W, ← Matrix.mul_assoc, ← massMatrix_def,
              horth k, Matrix.one_mul]
    simpa only [u_V, hrhs_k] using h1
  have huV_ic : ∀ k : Fin K, u_V 0 k = ((V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k := by
    intro k
    simp only [u_V, hmc_ic k, Matrix.mulVec_mulVec]
    have hidem : ((V k)ᵀ * weightDiag (w k)) * (V k * (V k)ᵀ * weightDiag (w k)) =
        (V k)ᵀ * weightDiag (w k) := by
      simp only [← Matrix.mul_assoc, ← massMatrix_def, horth k, Matrix.one_mul]
    rw [hidem]
  have huV_eq := hdg_uniq u_V huV_ode huV_ic
  intro t ht k
  rw [hu_eq_V t ht k, congrFun (huV_eq t ht) k]

/-- Two-point entropy-conservative Burgers' numerical flux (`Crean2018entropy`, Eq. (8),
Section 4.3): $\mathcal{F}_{x_1}^*(u_L, u_R) = \frac{u_L^2 + u_L u_R + u_R^2}{6}$. -/
noncomputable def burgersEcFlux (uL uR : ℝ) : ℝ :=
  (uL ^ 2 + uL * uR + uR ^ 2) / 6

/-- **Tadmor entropy-conservation identity for `burgersEcFlux`**:
$(u_L - u_R) \mathcal{F}_{x_1}^*(u_L, u_R) = \frac{u_L^3 - u_R^3}{6}$, equivalently
$u_L \mathcal{F}_{x_1}^*(u_L, u_R) - u_R \mathcal{F}_{x_1}^*(u_L, u_R) =
\frac{u_L^3}{6} - \frac{u_R^3}{6}$. -/
theorem burgersEcFlux_entropy_identity (uL uR : ℝ) :
    (uL - uR) * burgersEcFlux uL uR = (uL ^ 3 - uR ^ 3) / 6 := by
  simp only [burgersEcFlux]
  ring

/-- Skew-symmetric SBP volume matrix $\mat{S}_{x_d} = \frac{1}{2}(\mat{Q}_{x_d} - \mat{Q}_{x_d}^T)$
used in split-form entropy-conservative discretizations (`Crean2018entropy`). -/
noncomputable def skewSbpOp {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (Q - Qᵀ)

/-- **Elementwise volume entropy balance for the split-form Burgers' operator**:
For $\mat{Q}_{x_1} = \mat{S}_{x_1} + \frac{1}{2}\mat{E}_{x_1}$ with
$\mat{S}_{x_1}^T = -\mat{S}_{x_1}$ and $\mat{E}_{x_1}^T = \mat{E}_{x_1}$, the split-form
Hadamard volume derivative
$[\bm{r}_{\mathrm{vol}}(\bm{u})]_i = 2 \sum_{j=1}^N [\mat{S}_{x_1}]_{ij}
\mathcal{F}_{x_1}^*(u_i, u_j)$ satisfies
$-\bm{u} \cdot \bm{r}_{\mathrm{vol}}(\bm{u}) =
\frac{1}{6} \bm{1}^T \mat{E}_{x_1} (\bm{u} \circ \bm{u} \circ \bm{u})$ whenever
$\mat{Q}_{x_1} \bm{1} = \bm{0}$ (i.e., exact differentiation of constants). -/
theorem burgers_ec_volume_entropy_balance {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ_const : Q *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (u : Fin N → ℝ) :
    -(∑ i : Fin N, u i * (2 * ∑ j : Fin N, skewSbpOp Q i j * burgersEcFlux (u i) (u j))) =
      (1 / 6 : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N, (Q + Qᵀ) i j * u j ^ 3 := by
  have hS_skew : ∀ i j : Fin N, skewSbpOp Q j i = -skewSbpOp Q i j := by
    intro i j
    simp only [skewSbpOp, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hS_row : ∀ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j = -(1 / 2 : ℝ) * ∑ j : Fin N, Qᵀ i j := by
    intro i
    have hQi : ∑ j : Fin N, Q i j = 0 := by
      have h := congrFun hQ_const i
      simpa [Matrix.mulVec, dotProduct] using h
    simp only [skewSbpOp, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hQi, zero_sub]
    ring
  have hsym_sum :
      (∑ i : Fin N, u i * (2 * ∑ j : Fin N, skewSbpOp Q i j * burgersEcFlux (u i) (u j))) =
      ∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * ((u i - u j) * burgersEcFlux (u i) (u j)) := by
    have h1 :
        (∑ i : Fin N, u i * (2 * ∑ j : Fin N, skewSbpOp Q i j * burgersEcFlux (u i) (u j))) =
        (∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j))) +
          (∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc u i * (2 * ∑ j : Fin N, skewSbpOp Q i j * burgersEcFlux (u i) (u j))
          = 2 * ∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j))) +
              (∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j))) := two_mul _
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * (u i * burgersEcFlux (u i) (u j))) =
        -(∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * (u j * burgersEcFlux (u i) (u j))) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hflux_sym : burgersEcFlux (u j) (u i) = burgersEcFlux (u i) (u j) := by
        simp only [burgersEcFlux]; ring
      rw [hS_skew i j, hflux_sym]
      ring
    rw [h1]
    conv_lhs =>
      arg 2
      rw [hswap]
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsym_sum]
  simp_rw [burgersEcFlux_entropy_identity]
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * ((u i ^ 3 - u j ^ 3) / 6)) =
      (1 / 6 : ℝ) *
        ((∑ i : Fin N, u i ^ 3 * ∑ j : Fin N, skewSbpOp Q i j) -
          (∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * u j ^ 3)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have hterm1 : (∑ i : Fin N, u i ^ 3 * ∑ j : Fin N, skewSbpOp Q i j) =
      -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Qᵀ i j * u i ^ 3 := by
    simp_rw [hS_row]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm1_swap : (∑ i : Fin N, ∑ j : Fin N, Qᵀ i j * u i ^ 3) =
      ∑ i : Fin N, ∑ j : Fin N, Q i j * u j ^ 3 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply]
  have hQT_sum : ∑ i : Fin N, ∑ j : Fin N, Qᵀ i j * u j ^ 3 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have hQj : ∑ i : Fin N, Q j i = 0 := by
      have h := congrFun hQ_const j
      simpa [Matrix.mulVec, dotProduct] using h
    simp only [Matrix.transpose_apply, hQj, zero_mul]
  rw [hterm1, hterm1_swap]
  calc -((1 / 6 : ℝ) *
          (-(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Q i j * u j ^ 3 -
            ∑ i : Fin N, ∑ j : Fin N, skewSbpOp Q i j * u j ^ 3))
      = (1 / 6 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (Q i j - (1 / 2 : ℝ) * Qᵀ i j) * u j ^ 3 := by
        simp only [sub_eq_add_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [skewSbpOp, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        ring
    _ = (1 / 6 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (Q + Qᵀ) i j * u j ^ 3 := by
        have hdiff :
            (∑ i : Fin N, ∑ j : Fin N, (Q + Qᵀ) i j * u j ^ 3) -
            (∑ i : Fin N, ∑ j : Fin N, (Q i j - (1 / 2 : ℝ) * Qᵀ i j) * u j ^ 3) =
            (3 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Qᵀ i j * u j ^ 3 := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.add_apply]
          ring
        linarith [hQT_sum]

/-- **Global discrete $L^2$ entropy conservation (`\label{sec:results}` §4.3)**:
If $\bm{u}_k(t)$ solves a multi-element semi-discretization
$\frac{d\bm{u}_k}{dt} = \bm{f}_k(\bm{u}(t))$ with $\mat{W}_k = \mat{W}_k^T$ whose weak
residual $\bm{r}_k(\bm{u}) = \mat{W}_k \bm{f}_k(\bm{u})$ satisfies global skew-symmetry
$\sum_{k=1}^K \bm{u}_k \cdot \bm{r}_k(\bm{u}) = 0$, then the discrete $L^2$ norm
$\sum_{k=1}^K \bm{u}_k(t)^T \mat{W}_k \bm{u}_k(t)$ is constant in time:
$\frac{d}{dt} \sum_{k=1}^K \bm{u}_k(t)^T \mat{W}_k \bm{u}_k(t) = 0$. -/
theorem multiElem_burgers_ec_entropy_conserved {K N : ℕ}
    (W : Fin K → Matrix (Fin N) (Fin N) ℝ) (hW : ∀ k : Fin K, (W k)ᵀ = W k)
    (f_rhs : (Fin K → Fin N → ℝ) → (Fin K → Fin N → ℝ))
    (hcons : ∀ u : Fin K → Fin N → ℝ, ∑ k : Fin K, u k ⬝ᵥ (W k *ᵥ f_rhs u k) = 0)
    {T : ℝ} {u : ℝ → Fin K → Fin N → ℝ}
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K,
      HasDerivWithinAt (fun τ ↦ u τ k) (f_rhs (u t) k) (Set.Icc (0 : ℝ) T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ ∑ k : Fin K, u τ k ⬝ᵥ (W k *ᵥ u τ k)) 0 (Set.Icc (0 : ℝ) T) t := by
  intro t ht
  have hk_deriv : ∀ k : Fin K,
      HasDerivWithinAt (fun τ ↦ u τ k ⬝ᵥ (W k *ᵥ u τ k))
        ((2 : ℝ) * (u t k ⬝ᵥ (W k *ᵥ f_rhs (u t) k))) (Set.Icc (0 : ℝ) T) t := by
    intro k
    have hu_pi : ∀ i : Fin N,
        HasDerivWithinAt (fun τ ↦ u τ k i) (f_rhs (u t) k i) (Set.Icc (0 : ℝ) T) t := fun i ↦
      hasDerivWithinAt_pi_apply (hode t ht k) i
    have hWu_pi : ∀ i : Fin N,
        HasDerivWithinAt (fun τ ↦ (W k *ᵥ u τ k) i) ((W k *ᵥ f_rhs (u t) k) i)
          (Set.Icc (0 : ℝ) T) t := fun i ↦
      hasDerivWithinAt_pi_apply
        (hasDerivWithinAt_mulVec (u := fun τ ↦ u τ k) (u' := fun _ ↦ f_rhs (u t) k)
          (W k) (hode t ht k)) i
    simp only [dotProduct]
    have hterm : ∀ i : Fin N,
        HasDerivWithinAt (fun τ ↦ u τ k i * (W k *ᵥ u τ k) i)
          (f_rhs (u t) k i * (W k *ᵥ u t k) i + u t k i * (W k *ᵥ f_rhs (u t) k) i)
          (Set.Icc (0 : ℝ) T) t := fun i ↦
      (hu_pi i).mul (hWu_pi i)
    convert HasDerivWithinAt.fun_sum fun i _ ↦ hterm i using 1
    have hsym : ∑ i : Fin N, f_rhs (u t) k i * (W k *ᵥ u t k) i =
        ∑ i : Fin N, u t k i * (W k *ᵥ f_rhs (u t) k) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hWij : W k j i = W k i j := by
        simpa only [Matrix.transpose_apply] using congrFun (congrFun (hW k) i) j
      rw [hWij]
      ring
    rw [Finset.sum_add_distrib, hsym, ← two_mul, Finset.mul_sum]
  convert HasDerivWithinAt.fun_sum fun k _ ↦ hk_deriv k using 1
  rw [← Finset.mul_sum, hcons (u t), mul_zero]

/-- **Non-equivalence witness for the Entropy-Conservative Burgers' scheme (`\label{sec:results}`
§4.3)**: On the 3-point Simpson quadrature $w = (1/3, 4/3, 1/3)$ on $[-1, 1]$ with $P = 1$
orthonormal basis $\mat{V}$ ($N = 3, N_P = 2$), evaluating the split-form EC Burgers' volume
residual $-\mat{W}^{-1} (2 \mat{S}_{x_1} \odot \mathcal{F}_{x_1}^*)(\bm{u})$ at the linear
polynomial state $\bm{u} = [0, 1, 2]^T = \mat{V} [\sqrt{2}, \sqrt{2/3}]^T \in \mathrm{col}(\mat{V})$
yields a nonzero nullspace projection $\bm{z}^T \mat{W} \bm{r}_{\mathrm{EC}} = 1 \neq 0$ for
$\bm{z} = [1, -1/2, 1]^T \in \ker(\mat{V}^T \mat{W})$, proving that the EC MC residual does not
lie in the polynomial space $\mathrm{col}(\mat{V})$ and therefore fails MC-DG equivalence. -/
theorem burgers_ec_not_equiv_dg_witness :
    let w : Fin 3 → ℝ := fun k ↦ match k with | 0 => 1 / 3 | 1 => 4 / 3 | 2 => 1 / 3
    let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / Real.sqrt 2
      | 0, 1 => -Real.sqrt (3 / 2)
      | 1, 0 => 1 / Real.sqrt 2
      | 1, 1 => 0
      | 2, 0 => 1 / Real.sqrt 2
      | 2, 1 => Real.sqrt (3 / 2)
    let V_x : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ j ↦
      match j with
      | 0 => 0
      | 1 => Real.sqrt (3 / 2)
    let z : Fin 3 → ℝ := fun k ↦ match k with | 0 => 1 | 1 => -1 / 2 | 2 => 1
    let u : Fin 3 → ℝ := fun k ↦ match k with | 0 => 0 | 1 => 1 | 2 => 2
    let Q := mcStiffness (weightDiag w) (mcOperator V V_x (weightDiag w))
    let r_ec : Fin 3 → ℝ := fun i ↦
      -(w i)⁻¹ * (2 * ∑ j : Fin 3, skewSbpOp Q i j * burgersEcFlux (u i) (u j))
    massMatrix V (weightDiag w) = 1 ∧
      (Vᵀ * weightDiag w) *ᵥ z = 0 ∧
      V *ᵥ ![Real.sqrt 2, Real.sqrt (2 / 3)] = u ∧
      z ⬝ᵥ (weightDiag w *ᵥ r_ec) ≠ 0 := by
  intro w V V_x z u Q r_ec
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, V, massMatrix_def, weightDiag_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;>
      simp only [inv_pow, hsqrt2, hsqrt3] <;>
      norm_num
  · ext i
    fin_cases i <;>
      simp [w, V, z, weightDiag_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Fin.sum_univ_three];
      ring
  · ext i
    fin_cases i <;>
      simp [V, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
      norm_num
  · have hQ_entries :
        Q 0 1 = 0 ∧ Q 0 2 = 1 / 6 ∧ Q 1 0 = -2 / 3 ∧ Q 1 2 = 2 / 3 ∧
        Q 2 0 = -1 / 6 ∧ Q 2 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Q, w, V, V_x, mcStiffness_def, mcOperator_def, weightDiag_def,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
        ring_nf <;>
        simp only [hsqrt3] <;>
        norm_num
    rcases hQ_entries with ⟨h01, h02, h10, h12, h20, h21⟩
    simp [r_ec, w, z, u, skewSbpOp, burgersEcFlux, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    norm_num [h01, h02, h10, h12, h20, h21]

/-- **Projected Entropy-Conservative MC-DG equivalence recovery (`\label{sec:results}` §4.3,
Table 3)**: Projecting the spatial residual of a multi-element discretization by
$\mat{V}_k \mat{V}_k^T \mat{W}_k$ on every element $k$ restores exact equivalence
$\bm{u}_k(t) = \mat{V}_k \tilde{\bm{u}}_k(t)$ with the corresponding modal DG scheme. -/
theorem multiElem_projected_ec_eq_dg {K N NP : ℕ}
    {V : Fin K → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin K → Fin N → ℝ}
    (horth : ∀ k : Fin K, massMatrix (V k) (weightDiag (w k)) = 1)
    (ec_res : (Fin K → Fin N → ℝ) → ℝ → (Fin K → Fin N → ℝ))
    {u₀ : Fin K → Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {u_tilde : ℝ → Fin K → Fin NP → ℝ}
    (hdg_uniq : ∀ v : ℝ → Fin K → Fin NP → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K,
        HasDerivWithinAt (fun τ ↦ v τ k)
          (((V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (fun l ↦ V l *ᵥ v t l) t k)
          (Set.Icc (0 : ℝ) T) t) →
      (∀ k : Fin K, v 0 k = ((V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t)
    {u : ℝ → Fin K → Fin N → ℝ}
    (hmc_ode : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K,
      HasDerivWithinAt (fun τ ↦ u τ k)
        ((V k * (V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (u t) t k)
        (Set.Icc (0 : ℝ) T) t)
    (hmc_ic : ∀ k : Fin K, u 0 k = (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K, u t k = V k *ᵥ u_tilde t k := by
  let u_V : ℝ → Fin K → Fin NP → ℝ := fun t k ↦ ((V k)ᵀ * weightDiag (w k)) *ᵥ u t k
  have hu_eq_V : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K, u t k = V k *ᵥ u_V t k := by
    intro t ht k
    obtain ⟨_, Z, L_Z, _, hLZ_V, _, hdecomp⟩ :=
      exists_nullspace_complement_of_isUnit_mass
        (by rw [horth k, Matrix.det_one]; exact isUnit_one :
          IsUnit (massMatrix (V k) (weightDiag (w k))).det)
    have hLZ_proj : L_Z * (V k * (V k)ᵀ * weightDiag (w k)) = 0 := by
      calc _ = (L_Z * V k) * (V k)ᵀ * weightDiag (w k) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hLZ_V, Matrix.zero_mul, Matrix.zero_mul]
    have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s_t ↦ L_Z *ᵥ u s_t k) 0 (Set.Icc (0 : ℝ) T) τ := by
      intro τ hτ
      have hd := hasDerivWithinAt_mulVec
        (u := fun s_t ↦ u s_t k)
        (u' := fun _ ↦ (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (u τ) τ k)
        L_Z (hmc_ode τ hτ k)
      have h0 : L_Z *ᵥ ((V k * (V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (u τ) τ k) = 0 := by
        rw [Matrix.mulVec_mulVec, hLZ_proj, Matrix.zero_mulVec]
      simpa only [h0] using hd
    have hLZ_0 : L_Z *ᵥ u t k = 0 := by
      have hnorm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
        (fun τ hτ ↦ (hderiv τ hτ).hasFDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      rw [hnorm, hmc_ic k, Matrix.mulVec_mulVec, hLZ_proj, Matrix.zero_mulVec]
    have hd_sim : V k * (massMatrix (V k) (weightDiag (w k)))⁻¹ * (V k)ᵀ * weightDiag (w k) +
        Z * L_Z = 1 := hdecomp
    rw [horth k, inv_one, Matrix.mul_one] at hd_sim
    calc u t k = 1 *ᵥ u t k := (Matrix.one_mulVec _).symm
      _ = (V k * (V k)ᵀ * weightDiag (w k) + Z * L_Z) *ᵥ u t k := by rw [hd_sim]
      _ = (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ u t k + (Z * L_Z) *ᵥ u t k :=
            Matrix.add_mulVec _ _ _
      _ = V k *ᵥ u_V t k + Z *ᵥ (L_Z *ᵥ u t k) := by
            simp only [u_V, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = V k *ᵥ u_V t k := by rw [hLZ_0, Matrix.mulVec_zero, add_zero]
  have huV_ode : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Fin K,
      HasDerivWithinAt (fun τ ↦ u_V τ k)
        (((V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (fun l ↦ V l *ᵥ u_V t l) t k)
        (Set.Icc (0 : ℝ) T) t := by
    intro t ht k
    have hd := hasDerivWithinAt_mulVec
      (u := fun τ ↦ u τ k)
      (u' := fun _ ↦ (V k * (V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (u t) t k)
      ((V k)ᵀ * weightDiag (w k)) (hmc_ode t ht k)
    have hidem : ((V k)ᵀ * weightDiag (w k)) * (V k * (V k)ᵀ * weightDiag (w k)) =
        (V k)ᵀ * weightDiag (w k) := by
      calc _ = ((V k)ᵀ * weightDiag (w k) * V k) * (V k)ᵀ * weightDiag (w k) := by
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin NP) (Fin NP) ℝ) * (V k)ᵀ * weightDiag (w k) := by
            rw [← massMatrix_def, horth k]
        _ = (V k)ᵀ * weightDiag (w k) := by rw [Matrix.one_mul]
    have hfu : u t = fun l ↦ V l *ᵥ u_V t l := funext (hu_eq_V t ht)
    have hrhs : ((V k)ᵀ * weightDiag (w k)) *ᵥ
        ((V k * (V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (u t) t k) =
        ((V k)ᵀ * weightDiag (w k)) *ᵥ ec_res (fun l ↦ V l *ᵥ u_V t l) t k := by
      rw [Matrix.mulVec_mulVec, hidem, hfu]
    simpa only [u_V, hrhs] using hd
  have huV_ic : ∀ k : Fin K, u_V 0 k = ((V k)ᵀ * weightDiag (w k)) *ᵥ u₀ k := by
    intro k
    simp only [u_V, hmc_ic k, Matrix.mulVec_mulVec]
    have hidem : ((V k)ᵀ * weightDiag (w k)) * (V k * (V k)ᵀ * weightDiag (w k)) =
        (V k)ᵀ * weightDiag (w k) := by
      calc _ = ((V k)ᵀ * weightDiag (w k) * V k) * (V k)ᵀ * weightDiag (w k) := by
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin NP) (Fin NP) ℝ) * (V k)ᵀ * weightDiag (w k) := by
            rw [← massMatrix_def, horth k]
        _ = (V k)ᵀ * weightDiag (w k) := by rw [Matrix.one_mul]
    rw [hidem]
  have huV_eq := hdg_uniq u_V huV_ode huV_ic
  intro t ht k
  rw [hu_eq_V t ht k, congrFun (huV_eq t ht) k]

end MultiElementBurgers

end Papers.arxiv_2605_27327
