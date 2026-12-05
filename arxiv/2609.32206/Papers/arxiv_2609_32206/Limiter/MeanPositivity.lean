module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32206.SLDG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity-in-the-Mean Conditions for Semi-Lagrangian Discontinuous Galerkin Updates

Formalizes Sections 3.4.1–3.4.2 (`main.tex` lines 990–1096 and
1372–1391, ignoring the `\begin{comment}` block) of Gambo and Rossmanith, *Positivity-preserving
semi-Lagrangian discontinuous Galerkin methods for multi-species Vlasov–Ampère models of plasma*
(`arXiv:2609.32206v1`).

## Main declarations

* **Minimal positivity quadrature (`\lceil (Mdeg + 1) / 2 \rceil` points)**:
  `posQuadOrder`, `posQuadNode`, `posQuadWeight`, `posQuadNode_mem_Icc`, `posQuadWeight_pos`,
  `posQuadWeight_le_two`, `sum_posQuadWeight`, `Mdeg_le_two_posQuadOrder_add_one`,
  `posQuadOrder_three`, `posQuadWeight_three`, `posQuadNode_three_zero`,
  `posQuadNode_three_one`.
* **Quadrature-exact mean updates (`\eqref{eqn:ave_update_gauss_x}`)**:
  `posPointALeft`, `posPointARight`, `posPointALeft_mem_Icc`, `posPointARight_mem_Icc`,
  `posPointBLeft`, `posPointBRight`, `posPointBLeft_mem_Icc`, `posPointBRight_mem_Icc`,
  `sldgLineProjX_zero_eq_gauss`, `sldgLineProjVPeriodic_zero_eq_gauss`,
  `sldgLineProjV_zero_eq_gauss_of_interior`.
* **Repaired positivity-in-the-mean theorems (Problems $\mathcal{A}$ and $\mathcal{B}$)**:
  `sldgUpdateX_positivity_mean`, `sldgUpdateVPeriodic_positivity_mean`,
  `sldgUpdateV_positivity_mean_of_interior`.
* **Cubic (`Mdeg = 3`) counterexamples on `twoSpeciesWitnessMesh`**:
  `counterexampleCellPolyX`, `counterexampleCellPolyV`, `sldgUpdateX_paper_sign_counterexample`,
  `sldgUpdateVPeriodic_paper_sign_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Sections 3.4.1–3.4.2:
  - Minimal Gauss–Legendre positivity quadrature `\eqref{eqn:pos_points}` and `M_deg = 3`
    specialization: `posQuadOrder`, `posQuadNode`, `posQuadWeight`, `posQuadWeight_le_two`,
    `posQuadOrder_three`, `posQuadWeight_three`, `posQuadNode_three_zero`,
    `posQuadNode_three_one`.
  - Exact quadrature form of the 1D cell-mean update `\eqref{eqn:ave_update_gauss_x}`:
    `sldgLineProjX_zero_eq_gauss`, `sldgLineProjVPeriodic_zero_eq_gauss`,
    `sldgLineProjV_zero_eq_gauss_of_interior`.
  - Repaired Lemma 3 and Lemma 4:
    `sldgUpdateX_positivity_mean`, `sldgUpdateVPeriodic_positivity_mean`,
    `sldgUpdateV_positivity_mean_of_interior`.

## Formalization Notes

* In `main.tex` (`arXiv:2609.32206v1`), the statements of Lemma 3 (`\label{thm:positivity_mean}`,
  lines 1080–1081) and Lemma 4 (`\label{thm:positivity_mean_v}`, lines 1386–1387) list the
  target-cell integration substitutions `(-1 + \mu(\alpha_\ell + 1), \eta_k)` /
  `(\mu + \alpha_\ell(1 - \mu), \eta_k)` (and the `\nu` analogs in `\eta`) rather than the
  source-cell points `(1 + \mu(\alpha_\ell - 1), \eta_k)` and
  `(-\mu + \alpha_\ell(1 - \mu), \eta_k)` from `\eqref{eqn:ave_update_gauss_x}`.
  `sldgUpdateX_paper_sign_counterexample` and `sldgUpdateVPeriodic_paper_sign_counterexample`
  exhibit `Mdeg = 3` counterexamples.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped BigOperators

namespace Papers.arxiv_2609_32206

/-! ### 1. Minimal Positivity Gauss–Legendre Quadrature (`⌈(Mdeg + 1) / 2⌉` Points) -/

section PositivityQuadrature

/-- Order parameter `Mdeg / 2` so that `posQuadOrder Mdeg + 1 = ⌈(Mdeg + 1) / 2⌉` is the minimal
number of Gauss–Legendre points integrating polynomials of degree `≤ Mdeg` exactly. -/
def posQuadOrder (Mdeg : ℕ) : ℕ := Mdeg / 2

/-- Definitional equation for `posQuadOrder`. -/
theorem posQuadOrder_def (Mdeg : ℕ) : posQuadOrder Mdeg = Mdeg / 2 := rfl

/-- Degree bound `Mdeg ≤ 2 * posQuadOrder Mdeg + 1` ensuring exactness of the
`(posQuadOrder Mdeg + 1)`-point Gauss–Legendre quadrature for polynomials of degree `≤ Mdeg`. -/
theorem Mdeg_le_two_posQuadOrder_add_one (Mdeg : ℕ) : Mdeg ≤ 2 * posQuadOrder Mdeg + 1 := by
  rw [posQuadOrder_def]; omega

/-- Minimal positivity Gauss–Legendre quadrature node `α_ℓ` on `[-1, 1]`. -/
noncomputable def posQuadNode (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) : ℝ :=
  gaussLegendreRefNodes (posQuadOrder Mdeg) ℓ

/-- Definitional equation for `posQuadNode`. -/
theorem posQuadNode_def (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) :
    posQuadNode Mdeg ℓ = gaussLegendreRefNodes (posQuadOrder Mdeg) ℓ := rfl

/-- Minimal positivity Gauss–Legendre quadrature weight `ϖ_ℓ` on `[-1, 1]`. -/
noncomputable def posQuadWeight (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) : ℝ :=
  gaussLegendreRefWeights (posQuadOrder Mdeg) ℓ

/-- Definitional equation for `posQuadWeight`. -/
theorem posQuadWeight_def (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) :
    posQuadWeight Mdeg ℓ = gaussLegendreRefWeights (posQuadOrder Mdeg) ℓ := rfl

/-- Every minimal positivity Gauss–Legendre node lies in `[-1, 1]`. -/
theorem posQuadNode_mem_Icc (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) :
    posQuadNode Mdeg ℓ ∈ Set.Icc (-1 : ℝ) 1 :=
  gaussLegendreRefNodes_mem_Icc (posQuadOrder Mdeg) ℓ

/-- Every minimal positivity Gauss–Legendre weight is strictly positive (`0 < ϖ_ℓ`). -/
theorem posQuadWeight_pos (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) :
    0 < posQuadWeight Mdeg ℓ :=
  gaussLegendreRefWeights_pos (posQuadOrder Mdeg) ℓ

/-- Minimal positivity Gauss–Legendre weights on `[-1, 1]` sum to `2`. -/
theorem sum_posQuadWeight (Mdeg : ℕ) :
    ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ = 2 :=
  sum_gaussLegendreRefWeights (posQuadOrder Mdeg)

/-- Every minimal positivity Gauss–Legendre weight satisfies `ϖ_ℓ ≤ 2`. -/
theorem posQuadWeight_le_two (Mdeg : ℕ) (ℓ : Fin (posQuadOrder Mdeg + 1)) :
    posQuadWeight Mdeg ℓ ≤ 2 :=
  (Finset.single_le_sum (fun k _ ↦ (posQuadWeight_pos Mdeg k).le)
    (Finset.mem_univ ℓ)).trans_eq (sum_posQuadWeight Mdeg)

/-- For cubic DG (`Mdeg = 3`, `M_o = 4`), `posQuadOrder 3 = 1` (two quadrature points). -/
theorem posQuadOrder_three : posQuadOrder 3 = 1 := rfl

/-- For `Mdeg = 3`, both minimal positivity Gauss–Legendre weights equal `1`. -/
theorem posQuadWeight_three (ℓ : Fin (posQuadOrder 3 + 1)) : posQuadWeight 3 ℓ = 1 := by
  rw [posQuadWeight_def, gaussLegendreRefWeights_def]
  fin_cases ℓ
  · change 2 * (Quadrature.gaussLegendreUnitRule 1).weights 0 = 1
    rw [Quadrature.gaussLegendreUnitRule_one_weights_zero]; norm_num
  · change 2 * (Quadrature.gaussLegendreUnitRule 1).weights 1 = 1
    rw [Quadrature.gaussLegendreUnitRule_one_weights_one]; norm_num

/-- For `Mdeg = 3`, the first minimal positivity Gauss–Legendre node is `-1 / √3`. -/
theorem posQuadNode_three_zero : posQuadNode 3 0 = -1 / Real.sqrt 3 := by
  rw [posQuadNode_def, gaussLegendreRefNodes_def]
  change 2 * Quadrature.gaussLegendreUnitNodes 1 0 - 1 = -1 / Real.sqrt 3
  rw [Quadrature.gaussLegendreUnitNodes_one_zero]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; ring

/-- For `Mdeg = 3`, the second minimal positivity Gauss–Legendre node is `1 / √3`. -/
theorem posQuadNode_three_one : posQuadNode 3 1 = 1 / Real.sqrt 3 := by
  rw [posQuadNode_def, gaussLegendreRefNodes_def]
  change 2 * Quadrature.gaussLegendreUnitNodes 1 1 - 1 = 1 / Real.sqrt 3
  rw [Quadrature.gaussLegendreUnitNodes_one_one]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; ring

end PositivityQuadrature

/-! ### 2. Quadrature-Exact Mean Update Formulas (`\eqref{eqn:ave_update_gauss_x}`) -/

section QuadratureExactMean

/-- Left source-cell evaluation point `(1 + μ * (α - 1), η_k)` for Problem $\mathcal{A}$. -/
def posPointALeft (μ ηk α : ℝ) : ℝ × ℝ := (1 + μ * (α - 1), ηk)

/-- Definitional equation for `posPointALeft`. -/
theorem posPointALeft_def (μ ηk α : ℝ) : posPointALeft μ ηk α = (1 + μ * (α - 1), ηk) := rfl

/-- Right source-cell evaluation point `(-μ + α * (1 - μ), η_k)` for Problem $\mathcal{A}$. -/
def posPointARight (μ ηk α : ℝ) : ℝ × ℝ := (-μ + α * (1 - μ), ηk)

/-- Definitional equation for `posPointARight`. -/
theorem posPointARight_def (μ ηk α : ℝ) : posPointARight μ ηk α = (-μ + α * (1 - μ), ηk) := rfl

/-- Left source-cell evaluation point `(ξ_k, 1 + ν * (α - 1))` for Problem $\mathcal{B}$. -/
def posPointBLeft (ν ξk α : ℝ) : ℝ × ℝ := (ξk, 1 + ν * (α - 1))

/-- Definitional equation for `posPointBLeft`. -/
theorem posPointBLeft_def (ν ξk α : ℝ) : posPointBLeft ν ξk α = (ξk, 1 + ν * (α - 1)) := rfl

/-- Right source-cell evaluation point `(ξ_k, -ν + α * (1 - ν))` for Problem $\mathcal{B}$. -/
def posPointBRight (ν ξk α : ℝ) : ℝ × ℝ := (ξk, -ν + α * (1 - ν))

/-- Definitional equation for `posPointBRight`. -/
theorem posPointBRight_def (ν ξk α : ℝ) : posPointBRight ν ξk α = (ξk, -ν + α * (1 - ν)) := rfl

private lemma affine_left_mem_Icc {μ α : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) : 1 + μ * (α - 1) ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc] at hμ hα ⊢; exact ⟨by nlinarith, by nlinarith⟩

private lemma affine_right_mem_Icc {μ α : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) : -μ + α * (1 - μ) ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc] at hμ hα ⊢; exact ⟨by nlinarith, by nlinarith⟩

/-- For `μ ∈ [0, 1]`, `η_k ∈ [-1, 1]`, and `α ∈ [-1, 1]`,
`posPointALeft μ ηk α` lies in `[-1, 1]^2`. -/
theorem posPointALeft_mem_Icc {μ ηk α : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hη : ηk ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    posPointALeft μ ηk α ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  ⟨affine_left_mem_Icc hμ hα, hη⟩

/-- For `μ ∈ [0, 1]`, `η_k ∈ [-1, 1]`, and `α ∈ [-1, 1]`,
`posPointARight μ ηk α` lies in `[-1, 1]^2`. -/
theorem posPointARight_mem_Icc {μ ηk α : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hη : ηk ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    posPointARight μ ηk α ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  ⟨affine_right_mem_Icc hμ hα, hη⟩

/-- For `ν ∈ [0, 1]`, `ξ_k ∈ [-1, 1]`, and `α ∈ [-1, 1]`,
`posPointBLeft ν ξk α` lies in `[-1, 1]^2`. -/
theorem posPointBLeft_mem_Icc {ν ξk α : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hξ : ξk ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    posPointBLeft ν ξk α ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  ⟨hξ, affine_left_mem_Icc hν hα⟩

/-- For `ν ∈ [0, 1]`, `ξ_k ∈ [-1, 1]`, and `α ∈ [-1, 1]`,
`posPointBRight ν ξk α` lies in `[-1, 1]^2`. -/
theorem posPointBRight_mem_Icc {ν ξk α : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hξ : ξk ∈ Set.Icc (-1 : ℝ) 1) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    posPointBRight ν ξk α ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  ⟨hξ, affine_right_mem_Icc hν hα⟩

private lemma integral_affine_sum_phi1D {Mdeg : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (d : ι → ℕ) (hd : ∀ p, d p ≤ Mdeg) (a b : ℝ) :
    ∫ α in (-1 : ℝ)..1, (∑ p : ι, c p * phi1D (d p) (a * α + b)) =
      ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
        posQuadWeight Mdeg ℓ * (∑ p : ι, c p * phi1D (d p) (a * posQuadNode Mdeg ℓ + b)) := by
  let lin : ℝ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  let poly : ℝ[X] := ∑ p : ι, Polynomial.C (c p) * (phi1DPoly (d p)).comp lin
  have hlin_deg : lin.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)) (by simp))
  have hpoly_deg : poly.natDegree ≤ 2 * posQuadOrder Mdeg + 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun p _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le (c p) _).trans ?_
    have hcomp : ((phi1DPoly (d p)).comp lin).natDegree ≤ d p :=
      Polynomial.natDegree_comp_le.trans
        (by
          rw [natDegree_phi1DPoly]
          exact (Nat.mul_le_mul_left (d p) hlin_deg).trans_eq (mul_one _))
    exact hcomp.trans ((hd p).trans (Mdeg_le_two_posQuadOrder_add_one Mdeg))
  have heval : ∀ u : ℝ, poly.eval u = ∑ p : ι, c p * phi1D (d p) (a * u + b) := fun u ↦ by
    dsimp only [poly, lin]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Polynomial.eval_comp, Polynomial.coe_evalRingHom]
  have hcongr : ∫ α in (-1 : ℝ)..1, (∑ p : ι, c p * phi1D (d p) (a * α + b)) =
      ∫ α in (-1 : ℝ)..1, poly.eval α :=
    intervalIntegral.integral_congr fun α _ ↦ (heval α).symm
  rw [hcongr, integral_eq_sum_gaussLegendreRefWeights (posQuadOrder Mdeg) poly hpoly_deg]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [posQuadWeight_def, posQuadNode_def, heval]

private lemma integral_dgCellEval_affine_xi {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (a b η : ℝ) :
    ∫ α in (-1 : ℝ)..1, dgCellEval Q (a * α + b) η =
      ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
        posQuadWeight Mdeg ℓ * dgCellEval Q (a * posQuadNode Mdeg ℓ + b) η := by
  have hfun : ∀ u : ℝ, dgCellEval Q u η =
      ∑ p : MultiIdx2D Mdeg, (Q p * phi1D p.1.2 η) * phi1D p.1.1 u := fun u ↦ by
    simp only [dgCellEval_def, phi2D_def]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hfun]
  exact integral_affine_sum_phi1D (fun p : MultiIdx2D Mdeg ↦ Q p * phi1D p.1.2 η)
    (fun p ↦ p.1.1) (fun p ↦ by have := p.2; omega) a b

private lemma integral_dgCellEval_affine_eta {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) (ξ a b : ℝ) :
    ∫ α in (-1 : ℝ)..1, dgCellEval Q ξ (a * α + b) =
      ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
        posQuadWeight Mdeg ℓ * dgCellEval Q ξ (a * posQuadNode Mdeg ℓ + b) := by
  have hfun : ∀ u : ℝ, dgCellEval Q ξ u =
      ∑ p : MultiIdx2D Mdeg, (Q p * phi1D p.1.1 ξ) * phi1D p.1.2 u := fun u ↦ by
    simp only [dgCellEval_def, phi2D_def]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hfun]
  exact integral_affine_sum_phi1D (fun p : MultiIdx2D Mdeg ↦ Q p * phi1D p.1.1 ξ)
    (fun p ↦ p.1.2) (fun p ↦ by have := p.2; omega) a b

/-- The 1D cell mean `sldgLineProjX ... i 0 k` equals the exact `(posQuadOrder Mdeg + 1)`-point
Gauss–Legendre quadrature sum at `(1 + μ k * (α_ℓ - 1), η_k)` and `(-μ k + α_ℓ * (1 - μ k), η_k)`.
-/
theorem sldgLineProjX_zero_eq_gauss {Nx : ℕ} (hNx : 0 < Nx) {Mdeg : ℕ}
    (Q : Fin Nx → MultiIdx2D Mdeg → ℝ) (Ishift : Fin (Mdeg + 1) → ℤ)
    (μ : Fin (Mdeg + 1) → ℝ) (i : Fin Nx) (k : Fin (Mdeg + 1)) :
    let iL := periodicWrap Nx hNx ((i : ℤ) - 1 - Ishift k)
    let iR := periodicWrap Nx hNx ((i : ℤ) - Ishift k)
    let ηk := gaussLegendreRefNodes Mdeg k
    sldgLineProjX hNx Q Ishift μ i 0 k =
      ((μ k / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q iL) (1 + μ k * (posQuadNode Mdeg ℓ - 1)) ηk) +
        (((1 - μ k) / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q iR) (-μ k + posQuadNode Mdeg ℓ * (1 - μ k)) ηk) := by
  intro iL iR ηk
  rw [sldgLineProjX_zero_eq_mean_integral]
  have hargL : ∀ α : ℝ, 1 + μ k * (α - 1) = μ k * α + (1 - μ k) := fun α ↦ by ring
  have hargR : ∀ α : ℝ, -μ k + α * (1 - μ k) = (1 - μ k) * α + (-μ k) := fun α ↦ by ring
  simp_rw [hargL, hargR]
  rw [integral_dgCellEval_affine_xi (Q iL) (μ k) (1 - μ k) ηk,
    integral_dgCellEval_affine_xi (Q iR) (1 - μ k) (-μ k) ηk]

/-- Dual quadrature-exact 1D cell mean formula for periodic velocity advection
`sldgLineProjVPeriodic`. -/
theorem sldgLineProjVPeriodic_zero_eq_gauss {Nv : ℕ} (hNv : 0 < Nv) {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ)
    (ν : Fin (Mdeg + 1) → ℝ) (j : Fin Nv) (k : Fin (Mdeg + 1)) :
    let jL := periodicWrap Nv hNv ((j : ℤ) - 1 - Jshift k)
    let jR := periodicWrap Nv hNv ((j : ℤ) - Jshift k)
    let ξk := gaussLegendreRefNodes Mdeg k
    sldgLineProjVPeriodic hNv Q Jshift ν j 0 k =
      ((ν k / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q jL) ξk (1 + ν k * (posQuadNode Mdeg ℓ - 1))) +
        (((1 - ν k) / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q jR) ξk (-ν k + posQuadNode Mdeg ℓ * (1 - ν k))) := by
  intro jL jR ξk
  rw [sldgLineProjVPeriodic_zero_eq_mean_integral]
  have hargL : ∀ α : ℝ, 1 + ν k * (α - 1) = ν k * α + (1 - ν k) := fun α ↦ by ring
  have hargR : ∀ α : ℝ, -ν k + α * (1 - ν k) = (1 - ν k) * α + (-ν k) := fun α ↦ by ring
  simp_rw [hargL, hargR]
  rw [integral_dgCellEval_affine_eta (Q jL) ξk (ν k) (1 - ν k),
    integral_dgCellEval_affine_eta (Q jR) ξk (1 - ν k) (-ν k)]

private lemma periodicWrap_eq_of_in_range {N : ℕ} (hN : 0 < N) {idx : ℤ} (h0 : 0 ≤ idx)
    (h1 : idx < (N : ℤ)) : periodicWrap N hN idx = ⟨idx.toNat, by omega⟩ := by
  ext; rw [periodicWrap_def, Int.emod_eq_of_lt h0 h1]

private lemma sldgLineProjV_eq_sldgLineProjVPeriodic_of_interior {Nv : ℕ} (hNv : 0 < Nv)
    {Mdeg : ℕ} (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ)
    (ν : Fin (Mdeg + 1) → ℝ) (j : Fin Nv) (m k : Fin (Mdeg + 1))
    (hlo : 0 ≤ (j : ℤ) - 1 - Jshift k) (hhi : (j : ℤ) - Jshift k < (Nv : ℤ)) :
    sldgLineProjV Q Jshift ν j m k = sldgLineProjVPeriodic hNv Q Jshift ν j m k := by
  let idxL : ℤ := (j : ℤ) - 1 - Jshift k
  let idxR : ℤ := (j : ℤ) - Jshift k
  have hL : 0 ≤ idxL ∧ idxL < (Nv : ℤ) := ⟨hlo, by omega⟩
  have hR : 0 ≤ idxR ∧ idxR < (Nv : ℤ) := ⟨by omega, hhi⟩
  have hsumL : (∑ ℓ : Fin (Mdeg + 1),
        (if h : 0 ≤ idxL ∧ idxL < (Nv : ℤ) then sldgCoeff1DV (Q ⟨idxL.toNat, by omega⟩) ℓ k
         else 0) *
          ∫ η in (-1 : ℝ)..(-1 + 2 * ν k), phi1D ℓ.1 (η + 2 - 2 * ν k) * phi1D m.1 η) =
      ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DV (Q (periodicWrap Nv hNv idxL)) ℓ k *
        ∫ η in (-1 : ℝ)..(-1 + 2 * ν k), phi1D ℓ.1 (η + 2 - 2 * ν k) * phi1D m.1 η := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hL), periodicWrap_eq_of_in_range hNv hL.1 hL.2]
  have hsumR : (∑ ℓ : Fin (Mdeg + 1),
        (if h : 0 ≤ idxR ∧ idxR < (Nv : ℤ) then sldgCoeff1DV (Q ⟨idxR.toNat, by omega⟩) ℓ k
         else 0) *
          ∫ η in (-1 + 2 * ν k)..1, phi1D ℓ.1 (η - 2 * ν k) * phi1D m.1 η) =
      ∑ ℓ : Fin (Mdeg + 1), sldgCoeff1DV (Q (periodicWrap Nv hNv idxR)) ℓ k *
        ∫ η in (-1 + 2 * ν k)..1, phi1D ℓ.1 (η - 2 * ν k) * phi1D m.1 η := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hR), periodicWrap_eq_of_in_range hNv hR.1 hR.2]
  exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) hsumL) (congrArg ((1 / 2 : ℝ) * ·) hsumR)

/-- Quadrature-exact 1D cell mean formula for zero-extrapolation velocity advection `sldgLineProjV`
at an interior velocity cell where `0 ≤ (j : ℤ) - 1 - Jshift k` and `(j : ℤ) - Jshift k < Nv`. -/
theorem sldgLineProjV_zero_eq_gauss_of_interior {Nv : ℕ} {Mdeg : ℕ}
    (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (Jshift : Fin (Mdeg + 1) → ℤ)
    (ν : Fin (Mdeg + 1) → ℝ) (j : Fin Nv) (k : Fin (Mdeg + 1))
    (hlo : 0 ≤ (j : ℤ) - 1 - Jshift k) (hhi : (j : ℤ) - Jshift k < (Nv : ℤ)) :
    let jL : Fin Nv := ⟨((j : ℤ) - 1 - Jshift k).toNat, by omega⟩
    let jR : Fin Nv := ⟨((j : ℤ) - Jshift k).toNat, by omega⟩
    let ξk := gaussLegendreRefNodes Mdeg k
    sldgLineProjV Q Jshift ν j 0 k =
      ((ν k / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q jL) ξk (1 + ν k * (posQuadNode Mdeg ℓ - 1))) +
        (((1 - ν k) / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1),
          posQuadWeight Mdeg ℓ *
            dgCellEval (Q jR) ξk (-ν k + posQuadNode Mdeg ℓ * (1 - ν k))) := by
  intro jL jR ξk
  have hNv : 0 < Nv := Fin.pos j
  rw [sldgLineProjV_eq_sldgLineProjVPeriodic_of_interior hNv Q Jshift ν j 0 k hlo hhi,
    sldgLineProjVPeriodic_zero_eq_gauss hNv,
    periodicWrap_eq_of_in_range hNv hlo (by omega),
    periodicWrap_eq_of_in_range hNv (by omega) hhi]

end QuadratureExactMean

/-! ### 3. Repaired Positivity-in-the-Mean Lemmas (Problems A and B) -/

section PositivityInTheMean

private lemma convex_two_piece_quad_ge {Mdeg : ℕ} {μ ε : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {fL fR : Fin (posQuadOrder Mdeg + 1) → ℝ} (hfL : ∀ ℓ, ε ≤ fL ℓ) (hfR : ∀ ℓ, ε ≤ fR ℓ) :
    ε ≤ ((μ / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ * fL ℓ) +
      (((1 - μ) / 2) * ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ * fR ℓ) := by
  have hsum : ∀ f : Fin (posQuadOrder Mdeg + 1) → ℝ, (∀ ℓ, ε ≤ f ℓ) →
      2 * ε ≤ ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ * f ℓ := fun f hf ↦ by
    calc 2 * ε = (∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ) * ε := by
            rw [sum_posQuadWeight]
      _ = ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ * ε := Finset.sum_mul _ _ _
      _ ≤ ∑ ℓ : Fin (posQuadOrder Mdeg + 1), posQuadWeight Mdeg ℓ * f ℓ :=
          Finset.sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left (hf ℓ) (posQuadWeight_pos Mdeg ℓ).le
  have h1 := mul_le_mul_of_nonneg_left (hsum fL hfL) (by linarith : 0 ≤ μ / 2)
  have h2 := mul_le_mul_of_nonneg_left (hsum fR hfR) (by linarith : 0 ≤ (1 - μ) / 2)
  linarith

private lemma gl_weighted_mean_ge {Mdeg : ℕ} {ε : ℝ} {q : Fin (Mdeg + 1) → ℝ}
    (hq : ∀ k, ε ≤ q k) :
    ε ≤ ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) * q k := by
  calc ε = ((∑ k : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg k) / 2) * ε := by
        rw [sum_gaussLegendreRefWeights]; norm_num
    _ = ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) * ε := by
        rw [Finset.sum_div, Finset.sum_mul]
    _ ≤ ∑ k : Fin (Mdeg + 1), (gaussLegendreRefWeights Mdeg k / 2) * q k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hq k) (by linarith [gaussLegendreRefWeights_pos Mdeg k])

/-- Positivity in the mean for Problem $\mathcal{A}$: if `ε ≤ F^n_{(i, j, s)}(ξ, η)` at the
source-cell quadrature points `(1 + μ * (α_ℓ - 1), η_k)` and `(-μ + α_ℓ * (1 - μ), η_k)` across
all cells `i`, `j`, then `ε ≤ sldgUpdateX M s Q dt i j ⟨(0,0), _⟩`. -/
theorem sldgUpdateX_positivity_mean {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ)
    (hL : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin (Mdeg + 1))
        (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let μ := shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg k * (M.dv s / 2)) dt M.dx
      ε ≤ dgCellEval (Q i j) (1 + μ * (posQuadNode Mdeg ℓ - 1)) (gaussLegendreRefNodes Mdeg k))
    (hR : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin (Mdeg + 1))
        (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let μ := shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg k * (M.dv s / 2)) dt M.dx
      ε ≤ dgCellEval (Q i j) (-μ + posQuadNode Mdeg ℓ * (1 - μ)) (gaussLegendreRefNodes Mdeg k)) :
    ∀ (i : Fin M.Nx) (j : Fin M.Nv),
      ε ≤ sldgUpdateX M s Q dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  intro i j
  rw [sldgUpdateX_zero_eq]
  refine gl_weighted_mean_ge fun k ↦ ?_
  let vQuad : Fin (Mdeg + 1) → ℝ :=
    fun k' ↦ M.vCenter s j + gaussLegendreRefNodes Mdeg k' * (M.dv s / 2)
  let Ishift : Fin (Mdeg + 1) → ℤ := fun k' ↦ shiftInt (vQuad k') dt M.dx
  let μ : Fin (Mdeg + 1) → ℝ := fun k' ↦ shiftFrac (vQuad k') dt M.dx
  rw [sldgLineProjX_zero_eq_gauss M.hNx (fun i' ↦ Q i' j) Ishift μ i k]
  exact convex_two_piece_quad_ge
    (shiftFrac_nonneg (vQuad k) dt M.dx) (shiftFrac_lt_one (vQuad k) dt M.dx).le
    (fun ℓ ↦ hL (periodicWrap M.Nx M.hNx ((i : ℤ) - 1 - Ishift k)) j k ℓ)
    (fun ℓ ↦ hR (periodicWrap M.Nx M.hNx ((i : ℤ) - Ishift k)) j k ℓ)

/-- Positivity in the mean for Problem $\mathcal{B}$ under periodic velocity boundary conditions:
if `ε ≤ F^n_{(i, j, s)}(ξ_k, η)` at `1 + ν * (α_ℓ - 1)` and `-ν + α_ℓ * (1 - ν)`, then
`ε ≤ sldgUpdateVPeriodic M s Q Estar qm dt i j ⟨(0,0), _⟩`. -/
theorem sldgUpdateVPeriodic_positivity_mean {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ)
    (hL : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin (Mdeg + 1))
        (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s)
      ε ≤ dgCellEval (Q i j) (gaussLegendreRefNodes Mdeg k) (1 + ν * (posQuadNode Mdeg ℓ - 1)))
    (hR : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin (Mdeg + 1))
        (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s)
      ε ≤ dgCellEval (Q i j) (gaussLegendreRefNodes Mdeg k)
        (-ν + posQuadNode Mdeg ℓ * (1 - ν))) :
    ∀ (i : Fin M.Nx) (j : Fin M.Nv),
      ε ≤ sldgUpdateVPeriodic M s Q Estar qm dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  intro i j
  rw [sldgUpdateVPeriodic_zero_eq]
  refine gl_weighted_mean_ge fun k ↦ ?_
  let accel : Fin (Mdeg + 1) → ℝ :=
    fun k' ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')
  let Jshift : Fin (Mdeg + 1) → ℤ := fun k' ↦ shiftInt (accel k') dt (M.dv s)
  let ν : Fin (Mdeg + 1) → ℝ := fun k' ↦ shiftFrac (accel k') dt (M.dv s)
  rw [sldgLineProjVPeriodic_zero_eq_gauss M.hNv (Q i) Jshift ν j k]
  exact convex_two_piece_quad_ge
    (shiftFrac_nonneg (accel k) dt (M.dv s)) (shiftFrac_lt_one (accel k) dt (M.dv s)).le
    (fun ℓ ↦ hL i (periodicWrap M.Nv M.hNv ((j : ℤ) - 1 - Jshift k)) k ℓ)
    (fun ℓ ↦ hR i (periodicWrap M.Nv M.hNv ((j : ℤ) - Jshift k)) k ℓ)

/-- Positivity in the mean for Problem $\mathcal{B}$ at an interior velocity cell `(i, j)` whose
shifts remain inside `0..M.Nv - 1`: pointwise positivity at the upstream source-cell points
implies `ε ≤ sldgUpdateV M s Q Estar qm dt i j ⟨(0, 0), _⟩`. -/
theorem sldgUpdateV_positivity_mean_of_interior {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ) (i : Fin M.Nx) (j : Fin M.Nv)
    (hlo : ∀ k : Fin (Mdeg + 1),
      0 ≤ (j : ℤ) - 1 -
        shiftInt (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s))
    (hhi : ∀ k : Fin (Mdeg + 1),
      (j : ℤ) - shiftInt (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s) <
        (M.Nv : ℤ))
    (hL : ∀ (j' : Fin M.Nv) (k : Fin (Mdeg + 1)) (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s)
      ε ≤ dgCellEval (Q i j') (gaussLegendreRefNodes Mdeg k) (1 + ν * (posQuadNode Mdeg ℓ - 1)))
    (hR : ∀ (j' : Fin M.Nv) (k : Fin (Mdeg + 1)) (ℓ : Fin (posQuadOrder Mdeg + 1)),
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s)
      ε ≤ dgCellEval (Q i j') (gaussLegendreRefNodes Mdeg k)
        (-ν + posQuadNode Mdeg ℓ * (1 - ν))) :
    ε ≤ sldgUpdateV M s Q Estar qm dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  rw [sldgUpdateV_zero_eq]
  refine gl_weighted_mean_ge fun k ↦ ?_
  let accel : Fin (Mdeg + 1) → ℝ :=
    fun k' ↦ qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k')
  let Jshift : Fin (Mdeg + 1) → ℤ := fun k' ↦ shiftInt (accel k') dt (M.dv s)
  let ν : Fin (Mdeg + 1) → ℝ := fun k' ↦ shiftFrac (accel k') dt (M.dv s)
  have hlo_k : 0 ≤ (j : ℤ) - 1 - Jshift k := hlo k
  have hhi_k : (j : ℤ) - Jshift k < (M.Nv : ℤ) := hhi k
  rw [sldgLineProjV_zero_eq_gauss_of_interior (Q i) Jshift ν j k hlo_k hhi_k]
  exact convex_two_piece_quad_ge
    (shiftFrac_nonneg (accel k) dt (M.dv s)) (shiftFrac_lt_one (accel k) dt (M.dv s)).le
    (fun ℓ ↦ hL ⟨((j : ℤ) - 1 - Jshift k).toNat, by omega⟩ k ℓ)
    (fun ℓ ↦ hR ⟨((j : ℤ) - Jshift k).toNat, by omega⟩ k ℓ)

end PositivityInTheMean

/-! ### 4. Cubic (`Mdeg = 3`) Counterexamples to the Compiled Sign Typos -/

section Counterexamples

/-- Cubic (`Mdeg = 3`) DG modal coefficients representing
`F_0(ξ, η) = 1 + 200 * (ξ + 1)^2 * (3 / 4 - ξ)`. -/
noncomputable def counterexampleCellPolyX (p : MultiIdx2D 3) : ℝ :=
  if p = basisIdx3Equiv 0 then 203 / 3
  else if p = basisIdx3Equiv 1 then -20 / Real.sqrt 3
  else if p = basisIdx3Equiv 3 then -500 / (3 * Real.sqrt 5)
  else if p = basisIdx3Equiv 6 then -80 / Real.sqrt 7
  else 0

/-- Dual cubic (`Mdeg = 3`) DG modal coefficients representing
`G_0(ξ, η) = 1 + 200 * (η + 1)^2 * (3 / 4 - η)`. -/
noncomputable def counterexampleCellPolyV (p : MultiIdx2D 3) : ℝ :=
  if p = basisIdx3Equiv 0 then 203 / 3
  else if p = basisIdx3Equiv 2 then -20 / Real.sqrt 3
  else if p = basisIdx3Equiv 5 then -500 / (3 * Real.sqrt 5)
  else if p = basisIdx3Equiv 9 then -80 / Real.sqrt 7
  else 0

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ m : Fin 10, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Exact formula `dgCellEval counterexampleCellPolyX ξ η = 1 + 200 * (ξ + 1)^2 * (3 / 4 - ξ)`. -/
theorem dgCellEval_counterexampleCellPolyX (ξ η : ℝ) :
    dgCellEval counterexampleCellPolyX ξ η = 1 + 200 * (ξ + 1) ^ 2 * (3 / 4 - ξ) := by
  rw [dgCellEval_def, ← Fintype.sum_equiv basisIdx3Equiv _ _ fun _ ↦ rfl, sum_fin_ten]
  simp only [counterexampleCellPolyX, phi2D_basisIdx3Equiv_0, phi2D_basisIdx3Equiv_1,
    phi2D_basisIdx3Equiv_3, phi2D_basisIdx3Equiv_6, basisIdx3Equiv.apply_eq_iff_eq,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  field_simp [h3, h5, h7]; ring

/-- Exact formula `dgCellEval counterexampleCellPolyV ξ η = 1 + 200 * (η + 1)^2 * (3 / 4 - η)`. -/
theorem dgCellEval_counterexampleCellPolyV (ξ η : ℝ) :
    dgCellEval counterexampleCellPolyV ξ η = 1 + 200 * (η + 1) ^ 2 * (3 / 4 - η) := by
  rw [dgCellEval_def, ← Fintype.sum_equiv basisIdx3Equiv _ _ fun _ ↦ rfl, sum_fin_ten]
  simp only [counterexampleCellPolyV, phi2D_basisIdx3Equiv_0, phi2D_basisIdx3Equiv_2,
    phi2D_basisIdx3Equiv_5, phi2D_basisIdx3Equiv_9, basisIdx3Equiv.apply_eq_iff_eq,
    Fin.reduceEq, ↓reduceIte, zero_mul, add_zero]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h7 : Real.sqrt 7 ≠ 0 := by positivity
  field_simp [h3, h5, h7]; ring

private lemma dgCellEval_constOne (ξ η : ℝ) :
    dgCellEval (fun p : MultiIdx2D 3 ↦ if p = basisIdx3Equiv 0 then (1 : ℝ) else 0) ξ η = 1 := by
  rw [dgCellEval_def, Finset.sum_eq_single (basisIdx3Equiv 0)]
  · simp
  · intro p _ hp; simp [hp]
  · intro hn; exact absurd (Finset.mem_univ (basisIdx3Equiv 0)) hn

private lemma sum_posQuad_three (f : Fin (posQuadOrder 3 + 1) → ℝ) :
    ∑ ℓ : Fin (posQuadOrder 3 + 1), f ℓ = f 0 + f 1 := by
  have he : posQuadOrder 3 + 1 = 2 := posQuadOrder_three ▸ rfl
  rw [Fintype.sum_equiv (finCongr he) f (fun i ↦ f ((finCongr he).symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_two]
  rfl

private lemma two_point_sum_counterPoly_eq (μ : ℝ) :
    ((μ / 2) * ∑ ℓ : Fin (posQuadOrder 3 + 1), posQuadWeight 3 ℓ *
        (1 + 200 * ((1 + μ * (posQuadNode 3 ℓ - 1)) + 1) ^ 2 *
          (3 / 4 - (1 + μ * (posQuadNode 3 ℓ - 1))))) +
      (((1 - μ) / 2) * ∑ ℓ : Fin (posQuadOrder 3 + 1), posQuadWeight 3 ℓ * (1 : ℝ)) =
      1 - 200 * μ + 1000 * μ ^ 2 - (3400 / 3) * μ ^ 3 + 400 * μ ^ 4 := by
  rw [sum_posQuad_three, sum_posQuad_three, posQuadWeight_three 0, posQuadWeight_three 1,
    posQuadNode_three_zero, posQuadNode_three_one]
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, h3sq]
  have hneg : (-1 / Real.sqrt 3 : ℝ) = -(1 / Real.sqrt 3) := neg_div _ _
  have hL : (1 + 200 * (1 + μ * (-1 / Real.sqrt 3 - 1) + 1) ^ 2 *
        (3 / 4 - (1 + μ * (-1 / Real.sqrt 3 - 1)))) +
      (1 + 200 * (1 + μ * (1 / Real.sqrt 3 - 1) + 1) ^ 2 *
        (3 / 4 - (1 + μ * (1 / Real.sqrt 3 - 1)))) =
      -398 + 2000 * μ - (6800 / 3) * μ ^ 2 + 800 * μ ^ 3 := by
    rw [hneg]
    linear_combination (1200 * μ ^ 3 - 1700 * μ ^ 2) * hinv
  have hsumL : 1 * (1 + 200 * (1 + μ * (-1 / Real.sqrt 3 - 1) + 1) ^ 2 *
        (3 / 4 - (1 + μ * (-1 / Real.sqrt 3 - 1)))) +
      1 * (1 + 200 * (1 + μ * (1 / Real.sqrt 3 - 1) + 1) ^ 2 *
        (3 / 4 - (1 + μ * (1 / Real.sqrt 3 - 1)))) =
      -398 + 2000 * μ - (6800 / 3) * μ ^ 2 + 800 * μ ^ 3 := by
    simpa only [one_mul] using hL
  rw [hsumL]
  ring

private lemma counterPoly_update_neg {μ : ℝ} (hlo : 1 / 125 ≤ μ) (hhi : μ ≤ 1 / 8) :
    1 - 200 * μ + 1000 * μ ^ 2 - (3400 / 3) * μ ^ 3 + 400 * μ ^ 4 < 0 := by
  have h1 : 0 < 67 * μ := by linarith
  have h2 : 0 ≤ 1000 * (1 / 8 - μ) * (μ - 1 / 125) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have h3 : 0 ≤ μ ^ 3 * (3400 / 3 - 400 * μ) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  linarith

private lemma buggy_points_ge_one {μ α : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 8)
    (hα_lo : -2 / 3 ≤ α) (hα_hi : α ≤ 2 / 3) :
    1 ≤ 1 + 200 * ((-1 + μ * (α + 1)) + 1) ^ 2 * (3 / 4 - (-1 + μ * (α + 1))) ∧
      1 ≤ 1 + 200 * ((μ + α * (1 - μ)) + 1) ^ 2 * (3 / 4 - (μ + α * (1 - μ))) := by
  have hL : -1 + μ * (α + 1) ≤ 3 / 4 := by nlinarith
  have hR : μ + α * (1 - μ) ≤ 3 / 4 := by nlinarith
  exact ⟨by nlinarith [sq_nonneg ((-1 + μ * (α + 1)) + 1)],
    by nlinarith [sq_nonneg ((μ + α * (1 - μ)) + 1)]⟩

private lemma posQuadNode_three_bounds (ℓ : Fin (posQuadOrder 3 + 1)) :
    -2 / 3 ≤ posQuadNode 3 ℓ ∧ posQuadNode 3 ℓ ≤ 2 / 3 := by
  have h3gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv : 1 / Real.sqrt 3 < 2 / 3 :=
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  rcases ℓ with ⟨ℓ, hℓ⟩
  have hℓ2 : ℓ < 2 := hℓ
  interval_cases ℓ
  · change -2 / 3 ≤ posQuadNode 3 0 ∧ posQuadNode 3 0 ≤ 2 / 3
    rw [posQuadNode_three_zero]; simp_rw [neg_div]; exact ⟨by linarith, by linarith⟩
  · change -2 / 3 ≤ posQuadNode 3 1 ∧ posQuadNode 3 1 ≤ 2 / 3
    rw [posQuadNode_three_one]; simp_rw [neg_div]; exact ⟨by linarith, by linarith⟩

/-- Cubic (`Mdeg = 3`) counterexample for Problem $\mathcal{A}$ on `twoSpeciesWitnessMesh` with
`dt = 1 / 24`: when cell `(0, 1)` carries `counterexampleCellPolyX` and remaining cells equal `1`,
every cell average is `≥ 1` and `dgCellEval ≥ 1` at all sign-reversed points
`(-1 + μ(α_ℓ + 1), η_k)` and `(μ + α_ℓ(1 - μ), η_k)` across every `i, j, k, ℓ`, yet the updated
cell average at `(1, 1)` is strictly negative (`< 0 < 1`). -/
theorem sldgUpdateX_paper_sign_counterexample :
    let M := twoSpeciesWitnessMesh
    let Q : Fin M.Nx → Fin M.Nv → MultiIdx2D 3 → ℝ :=
      fun i j ↦
        if i.1 = 0 ∧ j.1 = 1 then counterexampleCellPolyX
        else fun p ↦ if p = basisIdx3Equiv 0 then 1 else 0
    let zeroIdx : MultiIdx2D 3 := ⟨(0, 0), Nat.zero_le 3⟩
    (∀ i : Fin M.Nx, ∀ j : Fin M.Nv, 1 ≤ Q i j zeroIdx) ∧
      (∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin 4) (ℓ : Fin (posQuadOrder 3 + 1)),
        let μ := shiftFrac (M.vCenter 0 j + gaussLegendreRefNodes 3 k * (M.dv 0 / 2))
          (1 / 24) M.dx
        1 ≤ dgCellEval (Q i j) (-1 + μ * (posQuadNode 3 ℓ + 1)) (gaussLegendreRefNodes 3 k) ∧
          1 ≤ dgCellEval (Q i j) (μ + posQuadNode 3 ℓ * (1 - μ)) (gaussLegendreRefNodes 3 k)) ∧
      sldgUpdateX M 0 Q (1 / 24) ⟨1, by decide⟩ ⟨1, by decide⟩ zeroIdx < 0 ∧
      sldgUpdateX M 0 Q (1 / 24) ⟨1, by decide⟩ ⟨1, by decide⟩ zeroIdx < 1 := by
  intro M Q zeroIdx
  have hdx : M.dx = 2 := by
    rw [PhaseMesh1D1V.dx_def]; change ((4 : ℝ) - 0) / (2 : ℕ) = 2; norm_num
  have hdv : M.dv 0 = 6 := by
    rw [PhaseMesh1D1V.dv_def]
    change ((![(6 : ℝ), 4] 0) - (![(-6 : ℝ), -4] 0)) / (2 : ℕ) = 6; norm_num
  have hv1 : M.vCenter 0 ⟨1, by decide⟩ = 3 := by
    rw [PhaseMesh1D1V.vCenter_def, hdv]
    change (![(-6 : ℝ), -4] 0) + (((1 : ℕ) : ℝ) + 1 / 2) * 6 = 3; norm_num
  have hη_ge : ∀ k : Fin 4, -87 / 100 < gaussLegendreRefNodes 3 k := fun k ↦ by
    obtain ⟨_, _, _, _, _, _, hsq0, _⟩ := gaussLegendreRefNodes_deg3_sq
    have h65 : Real.sqrt (6 / 5) < 11 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h0 : -87 / 100 < gaussLegendreRefNodes 3 0 := by nlinarith
    by_cases hk0 : k = 0
    · exact hk0 ▸ h0
    · exact h0.trans (strictMono_gaussLegendreRefNodes 3 (Fin.pos_iff_ne_zero.mpr hk0))
  have hμ1_val : ∀ k : Fin 4,
      shiftInt (M.vCenter 0 ⟨1, by decide⟩ + gaussLegendreRefNodes 3 k * (M.dv 0 / 2))
          (1 / 24) M.dx = 0 ∧
        shiftFrac (M.vCenter 0 ⟨1, by decide⟩ + gaussLegendreRefNodes 3 k * (M.dv 0 / 2))
          (1 / 24) M.dx = (1 + gaussLegendreRefNodes 3 k) / 16 := fun k ↦ by
    have hIoo := gaussLegendreRefNodes_mem_Ioo 3 k
    simp only [Set.mem_Ioo] at hIoo
    have hratio : (M.vCenter 0 ⟨1, by decide⟩ + gaussLegendreRefNodes 3 k * (M.dv 0 / 2)) *
        (1 / 24) / M.dx = (1 + gaussLegendreRefNodes 3 k) / 16 := by rw [hv1, hdv, hdx]; ring
    have hfloor : shiftInt (M.vCenter 0 ⟨1, by decide⟩ + gaussLegendreRefNodes 3 k * (M.dv 0 / 2))
        (1 / 24) M.dx = 0 := by
      rw [shiftInt_def, hratio]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    exact ⟨hfloor, by rw [shiftFrac_def, hfloor, hratio]; norm_num⟩
  have hμ1_bounds : ∀ k : Fin 4,
      (1 / 125 : ℝ) ≤ (1 + gaussLegendreRefNodes 3 k) / 16 ∧
        (1 + gaussLegendreRefNodes 3 k) / 16 ≤ 1 / 8 := fun k ↦
    ⟨by linarith [hη_ge k], by linarith [(gaussLegendreRefNodes_mem_Ioo 3 k).2]⟩
  have havg : ∀ i : Fin M.Nx, ∀ j : Fin M.Nv, 1 ≤ Q i j zeroIdx := fun i j ↦ by
    have h0 : zeroIdx = basisIdx3Equiv 0 := rfl
    dsimp only [Q]
    split_ifs with hij
    · simp [counterexampleCellPolyX, h0]; norm_num
    · simp [h0]
  have hbuggy : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin 4) (ℓ : Fin (posQuadOrder 3 + 1)),
      let μ := shiftFrac (M.vCenter 0 j + gaussLegendreRefNodes 3 k * (M.dv 0 / 2)) (1 / 24) M.dx
      1 ≤ dgCellEval (Q i j) (-1 + μ * (posQuadNode 3 ℓ + 1)) (gaussLegendreRefNodes 3 k) ∧
        1 ≤ dgCellEval (Q i j) (μ + posQuadNode 3 ℓ * (1 - μ)) (gaussLegendreRefNodes 3 k) := by
    intro i j k ℓ μ
    by_cases hij : i.1 = 0 ∧ j.1 = 1
    · have hj1 : j = ⟨1, by decide⟩ := Fin.ext hij.2
      have hμeq : μ = (1 + gaussLegendreRefNodes 3 k) / 16 := by
        dsimp only [μ]; rw [hj1]; exact (hμ1_val k).2
      have hQij : Q i j = counterexampleCellPolyX := by dsimp only [Q]; simp [hij]
      rw [hQij, dgCellEval_counterexampleCellPolyX, dgCellEval_counterexampleCellPolyX, hμeq]
      obtain ⟨hα0, hα1⟩ := posQuadNode_three_bounds ℓ
      obtain ⟨hlo, hhi⟩ := hμ1_bounds k
      exact buggy_points_ge_one (by linarith) hhi hα0 hα1
    · have hQij : Q i j = fun p ↦ if p = basisIdx3Equiv 0 then 1 else 0 := by
        dsimp only [Q]; simp [hij]
      rw [hQij, dgCellEval_constOne, dgCellEval_constOne]; exact ⟨le_rfl, le_rfl⟩
  have hupd_neg : sldgUpdateX M 0 Q (1 / 24) ⟨1, by decide⟩ ⟨1, by decide⟩ zeroIdx < 0 := by
    rw [sldgUpdateX_zero_eq]
    refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_)
      (by simp : (∑ _k : Fin 4, (0 : ℝ)) = 0)
    rw [sldgLineProjX_zero_eq_gauss M.hNx]
    simp only [(hμ1_val k).1, (hμ1_val k).2, Nat.cast_one]
    have hiL : periodicWrap M.Nx M.hNx ((1 : ℤ) - 1 - 0) = ⟨0, M.hNx⟩ := by
      ext; change ((0 : ℤ) % (2 : ℤ)).toNat = 0; norm_num
    have hiR : periodicWrap M.Nx M.hNx ((1 : ℤ) - 0) = ⟨1, by decide⟩ := by
      ext; change ((1 : ℤ) % (2 : ℤ)).toNat = 1; norm_num
    have hQL : ∀ p, Q ⟨0, M.hNx⟩ ⟨1, p⟩ = counterexampleCellPolyX := fun _ ↦ by
      dsimp only [Q]; simp
    have hQR : ∀ p q, Q ⟨1, p⟩ ⟨1, q⟩ = fun r ↦ if r = basisIdx3Equiv 0 then 1 else 0 :=
      fun _ _ ↦ by dsimp only [Q]; simp
    rw [hiL, hiR, hQL _, hQR _ _]
    simp_rw [dgCellEval_counterexampleCellPolyX, dgCellEval_constOne]
    rw [two_point_sum_counterPoly_eq]
    exact mul_neg_of_pos_of_neg (half_pos (gaussLegendreRefWeights_pos 3 k))
      (counterPoly_update_neg (hμ1_bounds k).1 (hμ1_bounds k).2)
  exact ⟨havg, hbuggy, hupd_neg, hupd_neg.trans zero_lt_one⟩

/-- Cubic (`Mdeg = 3`) counterexample for Problem $\mathcal{B}$ on `twoSpeciesWitnessMesh` with
`E^⋆ ≡ 1`, `qm = 1`, `dt = 1 / 4`: when cell `(i, 0)` carries `counterexampleCellPolyV` and cell
`(i, 1)` equals `1`, every cell average is `≥ 1` and `dgCellEval ≥ 1` at all sign-reversed points
`(ξ_k, -1 + ν(α_ℓ + 1))` and `(ξ_k, ν + α_ℓ(1 - ν))` across every `i, j, k, ℓ`, yet the updated
cell average at `(0, 1)` is strictly negative (`< 0 < 1`). -/
theorem sldgUpdateVPeriodic_paper_sign_counterexample :
    let M := twoSpeciesWitnessMesh
    let Q : Fin M.Nx → Fin M.Nv → MultiIdx2D 3 → ℝ :=
      fun _ j ↦
        if j.1 = 0 then counterexampleCellPolyV
        else fun p ↦ if p = basisIdx3Equiv 0 then 1 else 0
    let Estar : Fin M.Nx → Fin 4 → ℝ := fun _ m ↦ if m.1 = 0 then 1 else 0
    let zeroIdx : MultiIdx2D 3 := ⟨(0, 0), Nat.zero_le 3⟩
    (∀ i : Fin M.Nx, ∀ j : Fin M.Nv, 1 ≤ Q i j zeroIdx) ∧
      (∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin 4) (ℓ : Fin (posQuadOrder 3 + 1)),
        let ν := shiftFrac (1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k))
          (1 / 4) (M.dv 0)
        1 ≤ dgCellEval (Q i j) (gaussLegendreRefNodes 3 k) (-1 + ν * (posQuadNode 3 ℓ + 1)) ∧
          1 ≤ dgCellEval (Q i j) (gaussLegendreRefNodes 3 k) (ν + posQuadNode 3 ℓ * (1 - ν))) ∧
      sldgUpdateVPeriodic M 0 Q Estar 1 (1 / 4) ⟨0, M.hNx⟩ ⟨1, by decide⟩ zeroIdx < 0 ∧
      sldgUpdateVPeriodic M 0 Q Estar 1 (1 / 4) ⟨0, M.hNx⟩ ⟨1, by decide⟩ zeroIdx < 1 := by
  intro M Q Estar zeroIdx
  have hdv : M.dv 0 = 6 := by
    rw [PhaseMesh1D1V.dv_def]
    change ((![(6 : ℝ), 4] 0) - (![(-6 : ℝ), -4] 0)) / (2 : ℕ) = 6; norm_num
  have hE : ∀ (i : Fin M.Nx) (k : Fin 4),
      dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k) = 1 := fun i k ↦ by
    rw [dgFieldEval_def, Finset.sum_eq_single (0 : Fin 4)]
    · simp [Estar, phi1D_zero]
    · intro m _ hm
      have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
      dsimp only [Estar]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)), zero_mul]
    · intro hn; exact absurd (Finset.mem_univ (0 : Fin 4)) hn
  have hν_val : ∀ (i : Fin M.Nx) (k : Fin 4),
      shiftInt (1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k)) (1 / 4) (M.dv 0) = 0 ∧
        shiftFrac (1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k))
          (1 / 4) (M.dv 0) = 1 / 24 := fun i k ↦ by
    have hratio : 1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k) * (1 / 4) / M.dv 0 =
        1 / 24 := by rw [hE i k, hdv]; norm_num
    have hfloor : shiftInt (1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k))
        (1 / 4) (M.dv 0) = 0 := by
      rw [shiftInt_def, hratio]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨hfloor, by rw [shiftFrac_def, hfloor, hratio]; norm_num⟩
  have havg : ∀ i : Fin M.Nx, ∀ j : Fin M.Nv, 1 ≤ Q i j zeroIdx := fun i j ↦ by
    have h0 : zeroIdx = basisIdx3Equiv 0 := rfl
    dsimp only [Q]
    split_ifs with hj0
    · simp [counterexampleCellPolyV, h0]; norm_num
    · simp [h0]
  have hbuggy : ∀ (i : Fin M.Nx) (j : Fin M.Nv) (k : Fin 4) (ℓ : Fin (posQuadOrder 3 + 1)),
      let ν := shiftFrac (1 * dgFieldEval (Estar i) (gaussLegendreRefNodes 3 k)) (1 / 4) (M.dv 0)
      1 ≤ dgCellEval (Q i j) (gaussLegendreRefNodes 3 k) (-1 + ν * (posQuadNode 3 ℓ + 1)) ∧
        1 ≤ dgCellEval (Q i j) (gaussLegendreRefNodes 3 k) (ν + posQuadNode 3 ℓ * (1 - ν)) := by
    intro i j k ℓ ν
    have hνeq : ν = 1 / 24 := (hν_val i k).2
    by_cases hj0 : j.1 = 0
    · have hQij : Q i j = counterexampleCellPolyV := by dsimp only [Q]; simp [hj0]
      rw [hQij, dgCellEval_counterexampleCellPolyV, dgCellEval_counterexampleCellPolyV, hνeq]
      obtain ⟨hα0, hα1⟩ := posQuadNode_three_bounds ℓ
      exact buggy_points_ge_one (by norm_num) (by norm_num) hα0 hα1
    · have hQij : Q i j = fun p ↦ if p = basisIdx3Equiv 0 then 1 else 0 := by
        dsimp only [Q]; simp [hj0]
      rw [hQij, dgCellEval_constOne, dgCellEval_constOne]; exact ⟨le_rfl, le_rfl⟩
  have hupd_neg :
      sldgUpdateVPeriodic M 0 Q Estar 1 (1 / 4) ⟨0, M.hNx⟩ ⟨1, by decide⟩ zeroIdx < 0 := by
    rw [sldgUpdateVPeriodic_zero_eq]
    refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_)
      (by simp : (∑ _k : Fin 4, (0 : ℝ)) = 0)
    rw [sldgLineProjVPeriodic_zero_eq_gauss M.hNv]
    simp only [(hν_val ⟨0, M.hNx⟩ k).1, (hν_val ⟨0, M.hNx⟩ k).2, Nat.cast_one]
    have hjL : periodicWrap M.Nv M.hNv ((1 : ℤ) - 1 - 0) = ⟨0, M.hNv⟩ := by
      ext; change ((0 : ℤ) % (2 : ℤ)).toNat = 0; norm_num
    have hjR : periodicWrap M.Nv M.hNv ((1 : ℤ) - 0) = ⟨1, by decide⟩ := by
      ext; change ((1 : ℤ) % (2 : ℤ)).toNat = 1; norm_num
    have hQL : Q ⟨0, M.hNx⟩ ⟨0, M.hNv⟩ = counterexampleCellPolyV := by dsimp only [Q]; simp
    have hQR : ∀ p, Q ⟨0, M.hNx⟩ ⟨1, p⟩ = fun r ↦ if r = basisIdx3Equiv 0 then 1 else 0 :=
      fun _ ↦ by dsimp only [Q]; simp
    rw [hjL, hjR, hQL, hQR _]
    simp_rw [dgCellEval_counterexampleCellPolyV, dgCellEval_constOne]
    rw [two_point_sum_counterPoly_eq]
    exact mul_neg_of_pos_of_neg (half_pos (gaussLegendreRefWeights_pos 3 k))
      (counterPoly_update_neg (by norm_num : (1 / 125 : ℝ) ≤ 1 / 24) (by norm_num))
  exact ⟨havg, hbuggy, hupd_neg, hupd_neg.trans zero_lt_one⟩

end Counterexamples

end Papers.arxiv_2609_32206

end
