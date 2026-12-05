module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Analysis.PDE.CharacteristicTransport
public import PaperLib.NumericalAnalysis.SemiLagrangian.Characteristic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Advection Problem Formulation, PINN Losses, Characteristics, and Five-Plateau Data

Formalizes Section 1 (Introduction, lines 49--99) and the shared
five-plateau initial condition for Section 4.2 of Omid Khosravi and Mehdi Tatari,
*Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus on
Discontinuous Solutions* (`arXiv:2601.20978v2`, `PINNs_en.tex`), using standard Lean axioms.

## Overview

1. **Three-component PINN IBVP loss (lines 53--87)**: general spatial domain `X` losses
   (`ibvpPDELossOn`, `ibvpICLossOn`, `ibvpBCLossOn`, `ibvpTotalLossOn`) on `NeuralNetwork` losses
   plus 1D specializations (`ibvpPDELoss`, `ibvpICLoss`, `ibvpBCLoss`, `ibvpTotalLoss`),
   nonnegativity, empty-grid vanishing, zero-loss iff, global optimality, and collocation witness.
2. **`d`-dimensional and 1D advection (`\label{eq:advection}`, lines 91--96)**: `timePartialDim`,
   `spaceGradDim` (`spaceGradDim_eq_fderiv`), `advectionOpDim`, `IsClassicalAdvectionSolutionDim`,
   `IsLinearAdvectionVelocity` (`rot2D`, `rot3D`, `nonlin3D`), 1D specializations, and bridges to
   `NumericalAnalysis.IsLinearTransportOn` and `TauCeti.PDE.linearTransportSol`.
3. **Characteristics, maximum principle, and discrete contrast (line 95)**:
   `hasDerivAt_along_characteristicDim`,
   `isClassicalAdvectionSolutionDim_const_along_characteristic`,
   `advectionDim_maximum_principle_of_characteristics`, upwind vs. Lax-Wendroff contrast.
4. **Shared five-plateau IC (Section 4.2, line 326)**: `fivePlateauIC`, disjointness, and bounds.

## Formalization notes

- **Line 95 (`PINNs_en.tex:95`, `arXiv:2601.20978v2`)**: right after `\label{eq:advection}`
  (`∂_t u + a(x, t, u) · ∇u = f(x, t)`), the introduction states that "The exact solution is
  constant along characteristic curves". Along `dx/dt = a(x, t, u)`, the chain rule gives
  `d/dt u(x(t), t) = f(x(t), t)` (`hasDerivAt_along_characteristicDim`), matching Section 2
  (`\label{eq:char_ode}`, lines 110--113 and 145); constancy holds specifically when `f = 0`
  (`isClassicalAdvectionSolutionDim_const_along_characteristic`). Counterexample
  `advection_nonzero_source_not_const_along_characteristic` exhibits `d = 1`, `a ≡ 0`, `f ≡ 1`,
  `u(x, t) = t`, `x(t) = 0`, where `u` solves `\label{eq:advection}` globally yet
  `u(x(1), 1) = 1 ≠ 0 = u(x(0), 0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_20978

open Set

/-! ### 1. Three-Component PINN IBVP Loss (lines 53--87) -/

section IBVPLoss

variable {X ι_pde ι_ic ι_bc : Type*} [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bc]

section GeneralDomain

variable (lam_pde lam_ic lam_bc : ℝ) (N_op B_op : (X × ℝ → ℝ) → X × ℝ → ℝ)
  (u₀ : X → ℝ) (g : X → ℝ → ℝ)
  (pts_pde : ι_pde → X × ℝ) (pts_ic : ι_ic → X) (pts_bc : ι_bc → X × ℝ) (u : X × ℝ → ℝ)

/-- PDE residual loss `(1 / n_PDE) ∑_i |N[u](x_i, t_i)|^2` on `X`, built on
`NeuralNetwork.physicsLoss`. On an empty grid, real division totalizes to `0`. -/
def ibvpPDELossOn : ℝ := NeuralNetwork.physicsLoss N_op 0 pts_pde u
lemma ibvpPDELossOn_def : ibvpPDELossOn N_op pts_pde u =
    NeuralNetwork.physicsLoss N_op 0 pts_pde u := by rw [ibvpPDELossOn]
lemma ibvpPDELossOn_eq_sum : ibvpPDELossOn N_op pts_pde u =
    (∑ i : ι_pde, |N_op u (pts_pde i)| ^ 2) / (Fintype.card ι_pde : ℝ) := by
  rw [ibvpPDELossOn_def, NeuralNetwork.physicsLoss_def]
  simp [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]

/-- Initial condition loss `(1 / n_IC) ∑_i |u(x_i, 0) - u₀(x_i)|^2` on `X`, built on
`NeuralNetwork.dirichletBoundaryLoss`. On an empty grid, real division totalizes to `0`. -/
def ibvpICLossOn : ℝ :=
  NeuralNetwork.dirichletBoundaryLoss (fun p : X × ℝ ↦ u₀ p.1) (fun i ↦ (pts_ic i, 0)) u
lemma ibvpICLossOn_def : ibvpICLossOn u₀ pts_ic u =
    NeuralNetwork.dirichletBoundaryLoss (fun p : X × ℝ ↦ u₀ p.1) (fun i ↦ (pts_ic i, 0)) u := by
  rw [ibvpICLossOn]
lemma ibvpICLossOn_eq_sum : ibvpICLossOn u₀ pts_ic u =
    (∑ i : ι_ic, |u (pts_ic i, 0) - u₀ (pts_ic i)| ^ 2) / (Fintype.card ι_ic : ℝ) := by
  rw [ibvpICLossOn_def, NeuralNetwork.dirichletBoundaryLoss_eq]; simp [Real.norm_eq_abs]

/-- Boundary condition loss `(1 / n_BC) ∑_i |B[u](x_i, t_i) - g(x_i, t_i)|^2` on `X`, built on
`NeuralNetwork.boundaryLoss`. On an empty grid, real division totalizes to `0`. -/
def ibvpBCLossOn : ℝ := NeuralNetwork.boundaryLoss B_op (fun p : X × ℝ ↦ g p.1 p.2) pts_bc u
lemma ibvpBCLossOn_def : ibvpBCLossOn B_op g pts_bc u =
    NeuralNetwork.boundaryLoss B_op (fun p : X × ℝ ↦ g p.1 p.2) pts_bc u := by rw [ibvpBCLossOn]
lemma ibvpBCLossOn_eq_sum : ibvpBCLossOn B_op g pts_bc u =
    (∑ i : ι_bc, |B_op u (pts_bc i) - g (pts_bc i).1 (pts_bc i).2| ^ 2) /
      (Fintype.card ι_bc : ℝ) := by
  rw [ibvpBCLossOn_def, NeuralNetwork.boundaryLoss_def]; simp [Real.norm_eq_abs]

/-- Composite weighted PINN IBVP loss `λ_PDE * L_PDE + λ_IC * L_IC + λ_BC * L_BC` on `X`. -/
def ibvpTotalLossOn : ℝ :=
  lam_pde * ibvpPDELossOn N_op pts_pde u + lam_ic * ibvpICLossOn u₀ pts_ic u +
    lam_bc * ibvpBCLossOn B_op g pts_bc u
lemma ibvpTotalLossOn_def :
    ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u =
      lam_pde * ibvpPDELossOn N_op pts_pde u + lam_ic * ibvpICLossOn u₀ pts_ic u +
        lam_bc * ibvpBCLossOn B_op g pts_bc u := by rw [ibvpTotalLossOn]

theorem ibvpPDELossOn_nonneg : 0 ≤ ibvpPDELossOn N_op pts_pde u := by
  rw [ibvpPDELossOn_def]; exact NeuralNetwork.physicsLoss_nonneg N_op 0 pts_pde u
theorem ibvpICLossOn_nonneg : 0 ≤ ibvpICLossOn u₀ pts_ic u := by
  rw [ibvpICLossOn_def]
  exact NeuralNetwork.dirichletBoundaryLoss_nonneg (fun p : X × ℝ ↦ u₀ p.1)
    (fun i ↦ (pts_ic i, 0)) u
theorem ibvpBCLossOn_nonneg : 0 ≤ ibvpBCLossOn B_op g pts_bc u := by
  rw [ibvpBCLossOn_def]
  exact NeuralNetwork.boundaryLoss_nonneg B_op (fun p : X × ℝ ↦ g p.1 p.2) pts_bc u

theorem ibvpPDELossOn_eq_zero_of_isEmpty [IsEmpty ι_pde] : ibvpPDELossOn N_op pts_pde u = 0 := by
  rw [ibvpPDELossOn_def]; exact NeuralNetwork.physicsLoss_eq_zero_of_isEmpty N_op 0 pts_pde u
theorem ibvpICLossOn_eq_zero_of_isEmpty [IsEmpty ι_ic] : ibvpICLossOn u₀ pts_ic u = 0 := by
  rw [ibvpICLossOn_def, NeuralNetwork.dirichletBoundaryLoss_def]
  exact NeuralNetwork.boundaryLoss_eq_zero_of_isEmpty id (fun p : X × ℝ ↦ u₀ p.1)
    (fun i ↦ (pts_ic i, 0)) u
theorem ibvpBCLossOn_eq_zero_of_isEmpty [IsEmpty ι_bc] : ibvpBCLossOn B_op g pts_bc u = 0 := by
  rw [ibvpBCLossOn_def]
  exact NeuralNetwork.boundaryLoss_eq_zero_of_isEmpty B_op (fun p : X × ℝ ↦ g p.1 p.2) pts_bc u

theorem ibvpPDELossOn_eq_zero_iff [Nonempty ι_pde] :
    ibvpPDELossOn N_op pts_pde u = 0 ↔ ∀ i, N_op u (pts_pde i) = 0 := by
  rw [ibvpPDELossOn_def, NeuralNetwork.physicsLoss_eq_zero_iff]; rfl
theorem ibvpICLossOn_eq_zero_iff [Nonempty ι_ic] :
    ibvpICLossOn u₀ pts_ic u = 0 ↔ ∀ i, u (pts_ic i, 0) = u₀ (pts_ic i) := by
  rw [ibvpICLossOn_def, NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff]
theorem ibvpBCLossOn_eq_zero_iff [Nonempty ι_bc] :
    ibvpBCLossOn B_op g pts_bc u = 0 ↔ ∀ i, B_op u (pts_bc i) = g (pts_bc i).1 (pts_bc i).2 := by
  rw [ibvpBCLossOn_def, NeuralNetwork.boundaryLoss_eq_zero_iff]

end GeneralDomain

theorem ibvpTotalLossOn_nonneg {lam_pde lam_ic lam_bc : ℝ}
    (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (X × ℝ → ℝ) → X × ℝ → ℝ) (u₀ : X → ℝ) (g : X → ℝ → ℝ)
    (pts_pde : ι_pde → X × ℝ) (pts_ic : ι_ic → X) (pts_bc : ι_bc → X × ℝ) (u : X × ℝ → ℝ) :
    0 ≤ ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u := by
  rw [ibvpTotalLossOn_def]
  exact add_nonneg (add_nonneg (mul_nonneg hpde (ibvpPDELossOn_nonneg N_op pts_pde u))
    (mul_nonneg hic (ibvpICLossOn_nonneg u₀ pts_ic u)))
    (mul_nonneg hbc (ibvpBCLossOn_nonneg B_op g pts_bc u))

/-- With strictly positive weights on nonempty grids, `ibvpTotalLossOn` vanishes iff all three
conditions hold at every collocation point. -/
theorem ibvpTotalLossOn_eq_zero_iff [Nonempty ι_pde] [Nonempty ι_ic] [Nonempty ι_bc]
    {lam_pde lam_ic lam_bc : ℝ} (hpde : 0 < lam_pde) (hic : 0 < lam_ic) (hbc : 0 < lam_bc)
    (N_op B_op : (X × ℝ → ℝ) → X × ℝ → ℝ) (u₀ : X → ℝ) (g : X → ℝ → ℝ)
    (pts_pde : ι_pde → X × ℝ) (pts_ic : ι_ic → X) (pts_bc : ι_bc → X × ℝ) (u : X × ℝ → ℝ) :
    ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u = 0 ↔
      (∀ i, N_op u (pts_pde i) = 0) ∧ (∀ j, u (pts_ic j, 0) = u₀ (pts_ic j)) ∧
      (∀ k, B_op u (pts_bc k) = g (pts_bc k).1 (pts_bc k).2) := by
  have h1 : 0 ≤ lam_pde * ibvpPDELossOn N_op pts_pde u + lam_ic * ibvpICLossOn u₀ pts_ic u :=
    add_nonneg (mul_nonneg hpde.le (ibvpPDELossOn_nonneg N_op pts_pde u))
      (mul_nonneg hic.le (ibvpICLossOn_nonneg u₀ pts_ic u))
  rw [ibvpTotalLossOn_def, add_eq_zero_iff_of_nonneg h1
      (mul_nonneg hbc.le (ibvpBCLossOn_nonneg B_op g pts_bc u)),
    add_eq_zero_iff_of_nonneg (mul_nonneg hpde.le (ibvpPDELossOn_nonneg N_op pts_pde u))
      (mul_nonneg hic.le (ibvpICLossOn_nonneg u₀ pts_ic u)),
    mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right hpde.ne', or_iff_right hic.ne',
    or_iff_right hbc.ne', ibvpPDELossOn_eq_zero_iff, ibvpICLossOn_eq_zero_iff,
    ibvpBCLossOn_eq_zero_iff, and_assoc]

/-- Global optimality of exact collocation solutions for `ibvpTotalLossOn`. -/
theorem isMinOn_ibvpTotalLossOn_of_exact {lam_pde lam_ic lam_bc : ℝ}
    (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (X × ℝ → ℝ) → X × ℝ → ℝ) (u₀ : X → ℝ) (g : X → ℝ → ℝ)
    (pts_pde : ι_pde → X × ℝ) (pts_ic : ι_ic → X) (pts_bc : ι_bc → X × ℝ) {u : X × ℝ → ℝ}
    (hp : ∀ i, N_op u (pts_pde i) = 0) (hi : ∀ j, u (pts_ic j, 0) = u₀ (pts_ic j))
    (hb : ∀ k, B_op u (pts_bc k) = g (pts_bc k).1 (pts_bc k).2) :
    IsMinOn (ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc)
      Set.univ u := by
  intro v _
  have hu : ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u = 0 := by
    rw [ibvpTotalLossOn_def, ibvpPDELossOn_def, ibvpICLossOn_def, ibvpBCLossOn_def,
      NeuralNetwork.dirichletBoundaryLoss_def,
      NeuralNetwork.physicsLoss_eq_zero_of_exact N_op 0 pts_pde hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact id (fun p : X × ℝ ↦ u₀ p.1)
        (fun j ↦ (pts_ic j, 0)) hi,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact B_op (fun p : X × ℝ ↦ g p.1 p.2) pts_bc hb]
    ring
  rw [hu]; exact ibvpTotalLossOn_nonneg hpde hic hbc N_op B_op u₀ g pts_pde pts_ic pts_bc v

section OneDimLoss

variable (lam_pde lam_ic lam_bc : ℝ) (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
  (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
  (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ) (u : ℝ × ℝ → ℝ)

/-- 1D specialization (`X = ℝ`) of `ibvpPDELossOn`. -/
abbrev ibvpPDELoss : ℝ := ibvpPDELossOn N_op pts_pde u
/-- 1D specialization (`X = ℝ`) of `ibvpICLossOn`. -/
abbrev ibvpICLoss : ℝ := ibvpICLossOn u₀ pts_ic u
/-- 1D specialization (`X = ℝ`) of `ibvpBCLossOn`. -/
abbrev ibvpBCLoss : ℝ := ibvpBCLossOn B_op g pts_bc u
/-- 1D specialization (`X = ℝ`) of `ibvpTotalLossOn`. -/
abbrev ibvpTotalLoss : ℝ :=
  ibvpTotalLossOn lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u

lemma ibvpPDELoss_eq_sum : ibvpPDELoss N_op pts_pde u =
    (∑ i : ι_pde, |N_op u (pts_pde i)| ^ 2) / (Fintype.card ι_pde : ℝ) :=
  ibvpPDELossOn_eq_sum N_op pts_pde u
lemma ibvpICLoss_eq_sum : ibvpICLoss u₀ pts_ic u =
    (∑ i : ι_ic, |u (pts_ic i, 0) - u₀ (pts_ic i)| ^ 2) / (Fintype.card ι_ic : ℝ) :=
  ibvpICLossOn_eq_sum u₀ pts_ic u
lemma ibvpBCLoss_eq_sum : ibvpBCLoss B_op g pts_bc u =
    (∑ i : ι_bc, |B_op u (pts_bc i) - g (pts_bc i).1 (pts_bc i).2| ^ 2) /
      (Fintype.card ι_bc : ℝ) := ibvpBCLossOn_eq_sum B_op g pts_bc u
lemma ibvpTotalLoss_def :
    ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u =
      lam_pde * ibvpPDELoss N_op pts_pde u + lam_ic * ibvpICLoss u₀ pts_ic u +
        lam_bc * ibvpBCLoss B_op g pts_bc u :=
  ibvpTotalLossOn_def lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u
theorem ibvpPDELoss_nonneg : 0 ≤ ibvpPDELoss N_op pts_pde u := ibvpPDELossOn_nonneg N_op pts_pde u
theorem ibvpICLoss_nonneg : 0 ≤ ibvpICLoss u₀ pts_ic u := ibvpICLossOn_nonneg u₀ pts_ic u
theorem ibvpBCLoss_nonneg : 0 ≤ ibvpBCLoss B_op g pts_bc u := ibvpBCLossOn_nonneg B_op g pts_bc u

end OneDimLoss

theorem ibvpTotalLoss_nonneg {lam_pde lam_ic lam_bc : ℝ}
    (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    0 ≤ ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u :=
  ibvpTotalLossOn_nonneg hpde hic hbc N_op B_op u₀ g pts_pde pts_ic pts_bc u

theorem ibvpTotalLoss_eq_zero_iff [Nonempty ι_pde] [Nonempty ι_ic] [Nonempty ι_bc]
    {lam_pde lam_ic lam_bc : ℝ} (hpde : 0 < lam_pde) (hic : 0 < lam_ic) (hbc : 0 < lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc u = 0 ↔
      (∀ i, N_op u (pts_pde i) = 0) ∧ (∀ j, u (pts_ic j, 0) = u₀ (pts_ic j)) ∧
      (∀ k, B_op u (pts_bc k) = g (pts_bc k).1 (pts_bc k).2) :=
  ibvpTotalLossOn_eq_zero_iff hpde hic hbc N_op B_op u₀ g pts_pde pts_ic pts_bc u

theorem isMinOn_ibvpTotalLoss_of_exact {lam_pde lam_ic lam_bc : ℝ}
    (hpde : 0 ≤ lam_pde) (hic : 0 ≤ lam_ic) (hbc : 0 ≤ lam_bc)
    (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bc : ι_bc → ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hp : ∀ i, N_op u (pts_pde i) = 0) (hi : ∀ j, u (pts_ic j, 0) = u₀ (pts_ic j))
    (hb : ∀ k, B_op u (pts_bc k) = g (pts_bc k).1 (pts_bc k).2) :
    IsMinOn (ibvpTotalLoss lam_pde lam_ic lam_bc N_op B_op u₀ g pts_pde pts_ic pts_bc) Set.univ u :=
  isMinOn_ibvpTotalLossOn_of_exact hpde hic hbc N_op B_op u₀ g pts_pde pts_ic pts_bc hp hi hb

/-- Non-vacuity positive and negative witness for `ibvpTotalLoss`. -/
theorem exists_exact_and_nonexact_ibvpTotalLoss :
    ∃ (N_op B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (u₀ : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
      (pts_pde pts_bc : Fin 1 → ℝ × ℝ) (pts_ic : Fin 1 → ℝ) (u_exact u_bad : ℝ × ℝ → ℝ),
      ibvpTotalLoss 1 1 1 N_op B_op u₀ g pts_pde pts_ic pts_bc u_exact = 0 ∧
      IsMinOn (ibvpTotalLoss 1 1 1 N_op B_op u₀ g pts_pde pts_ic pts_bc) Set.univ u_exact ∧
      0 < ibvpTotalLoss 1 1 1 N_op B_op u₀ g pts_pde pts_ic pts_bc u_bad := by
  let N_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
    fun u p ↦ deriv (fun s ↦ u (p.1, s)) p.2 + 2 * deriv (fun y ↦ u (y, p.2)) p.1
  let B_op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun u p ↦ u p
  let g : ℝ → ℝ → ℝ := fun _ t ↦ -2 * t
  let pts_pde : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 1); let pts_ic : Fin 1 → ℝ := fun _ ↦ 1
  let pts_bc : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 1)
  let u_exact : ℝ × ℝ → ℝ := fun p ↦ p.1 - 2 * p.2; let u_bad : ℝ × ℝ → ℝ := fun _ ↦ 1
  have hex_pde : ∀ i, N_op u_exact (pts_pde i) = 0 := fun i ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ (pts_pde i).1 - 2 * s) (0 - 2 * 1) (pts_pde i).2 :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id _).const_mul 2)
    have hx : HasDerivAt (fun y : ℝ ↦ y - 2 * (pts_pde i).2) (1 - 0) (pts_pde i).1 :=
      (hasDerivAt_id _).sub (hasDerivAt_const _ _)
    dsimp [N_op, u_exact]; rw [ht.deriv, hx.deriv]; ring
  have hex_ic : ∀ j, u_exact (pts_ic j, 0) = id (pts_ic j) := fun _ ↦ by dsimp [u_exact]; ring
  have hex_bc : ∀ k, B_op u_exact (pts_bc k) = g (pts_bc k).1 (pts_bc k).2 := fun _ ↦ by
    dsimp [B_op, u_exact, g, pts_bc]; ring
  refine ⟨N_op, B_op, id, g, pts_pde, pts_bc, pts_ic, u_exact, u_bad,
    (ibvpTotalLoss_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
      N_op B_op id g pts_pde pts_ic pts_bc u_exact).mpr ⟨hex_pde, hex_ic, hex_bc⟩,
    isMinOn_ibvpTotalLoss_of_exact (by norm_num) (by norm_num) (by norm_num)
      N_op B_op id g pts_pde pts_ic pts_bc hex_pde hex_ic hex_bc, ?_⟩
  rw [ibvpTotalLoss_def, ibvpPDELoss_eq_sum, ibvpICLoss_eq_sum, ibvpBCLoss_eq_sum]
  simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, N_op, B_op, g,
    pts_pde, pts_ic, pts_bc, u_bad, id_eq, deriv_const]
  norm_num

end IBVPLoss

/-! ### 2. `d`-Dimensional and 1D Advection Equations (`\label{eq:advection}`, lines 91--96) -/

section AdvectionEquation

section AdvectionDim

variable {d : ℕ} (a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ → ℝ)
  (S : Set ((Fin d → ℝ) × ℝ)) (u : (Fin d → ℝ) × ℝ → ℝ) (p : (Fin d → ℝ) × ℝ)
  (x : Fin d → ℝ) (t : ℝ) (j : Fin d)

/-- Time partial derivative `∂u/∂t(x, t)` in `(Fin d → ℝ) × ℝ` coordinates. -/
def timePartialDim : ℝ := deriv (fun s ↦ u (p.1, s)) p.2
lemma timePartialDim_def : timePartialDim u p = deriv (fun s ↦ u (p.1, s)) p.2 := by
  rw [timePartialDim]
@[simp, grind =] lemma timePartialDim_apply :
    timePartialDim u (x, t) = deriv (fun s ↦ u (x, s)) t := by rw [timePartialDim]

/-- Spatial gradient component `∂u/∂x_j(x, t)` in `(Fin d → ℝ) × ℝ` coordinates. -/
def spaceGradDim : ℝ := deriv (fun y ↦ u (Function.update p.1 j y, p.2)) (p.1 j)
lemma spaceGradDim_def : spaceGradDim u p j =
    deriv (fun y ↦ u (Function.update p.1 j y, p.2)) (p.1 j) := by rw [spaceGradDim]
@[simp, grind =] lemma spaceGradDim_apply : spaceGradDim u (x, t) j =
    deriv (fun y ↦ u (Function.update x j y, t)) (x j) := by rw [spaceGradDim]

/-- General `d`-dimensional advection residual operator (`\label{eq:advection}`, line 93):
`∂_t u(x, t) + a(x, t, u(x, t)) · ∇u(x, t) - f(x, t)`. -/
def advectionOpDim : ℝ :=
  timePartialDim u p + ∑ k : Fin d, a p.1 p.2 (u p) k * spaceGradDim u p k - f p.1 p.2
lemma advectionOpDim_def : advectionOpDim a f u p =
    timePartialDim u p + ∑ k : Fin d, a p.1 p.2 (u p) k * spaceGradDim u p k - f p.1 p.2 := by
  rw [advectionOpDim]
lemma advectionOpDim_apply : advectionOpDim a f u (x, t) =
    timePartialDim u (x, t) + ∑ k : Fin d, a x t (u (x, t)) k * spaceGradDim u (x, t) k -
      f x t := by rw [advectionOpDim]

/-- Classical solution predicate for `∂_t u + a(x, t, u) · ∇u = f(x, t)` on `S`, guarding `deriv`
totalization with `DifferentiableAt ℝ u p`. -/
def IsClassicalAdvectionSolutionDim : Prop :=
  ∀ q ∈ S, DifferentiableAt ℝ u q ∧ advectionOpDim a f u q = 0
lemma isClassicalAdvectionSolutionDim_def : IsClassicalAdvectionSolutionDim a f S u =
    (∀ q ∈ S, DifferentiableAt ℝ u q ∧ advectionOpDim a f u q = 0) := by
  rw [IsClassicalAdvectionSolutionDim]
@[simp, grind =] theorem isClassicalAdvectionSolutionDim_iff :
    IsClassicalAdvectionSolutionDim a f S u ↔
      ∀ y s, (y, s) ∈ S → DifferentiableAt ℝ u (y, s) ∧ advectionOpDim a f u (y, s) = 0 := by
  rw [isClassicalAdvectionSolutionDim_def]
  exact ⟨fun h y s hys ↦ h (y, s) hys, fun h q hq ↦ h q.1 q.2 hq⟩

/-- Linearity criterion (line 95): the advection problem is linear iff `a` is independent of `u`. -/
def IsLinearAdvectionVelocity : Prop := ∀ y s u₁ u₂, a y s u₁ = a y s u₂
@[simp, grind =] theorem isLinearAdvectionVelocity_iff :
    IsLinearAdvectionVelocity a ↔ ∀ y s u₁ u₂, a y s u₁ = a y s u₂ := by
  rw [IsLinearAdvectionVelocity]

end AdvectionDim

/-- For spatially Fréchet-differentiable `u`, `spaceGradDim u p j` equals
`fderiv ℝ (fun x ↦ u (x, p.2)) p.1 (Pi.single j 1)`. -/
theorem spaceGradDim_eq_fderiv {d : ℕ} {u : (Fin d → ℝ) × ℝ → ℝ} {p : (Fin d → ℝ) × ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u (x, p.2)) p.1) (j : Fin d) :
    spaceGradDim u p j = fderiv ℝ (fun x ↦ u (x, p.2)) p.1 (Pi.single j 1) := by
  have hline : HasDerivAt (fun y : ℝ ↦ Function.update p.1 j y) (Pi.single j (1 : ℝ)) (p.1 j) := by
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simpa using hasDerivAt_id' (p.1 k)
    · simpa [hkj] using hasDerivAt_const (p.1 j) (p.1 k)
  have hu' : HasFDerivAt (fun x ↦ u (x, p.2)) (fderiv ℝ (fun x ↦ u (x, p.2)) p.1)
      (Function.update p.1 j (p.1 j)) := by
    simpa only [Function.update_eq_self] using hu.hasFDerivAt
  rw [spaceGradDim_def]; exact (hu'.comp_hasDerivAt (p.1 j) hline).deriv

theorem IsClassicalAdvectionSolutionDim.mono {d : ℕ} {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {S₁ S₂ : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ}
    (hS : S₁ ⊆ S₂) (hu : IsClassicalAdvectionSolutionDim a f S₂ u) :
    IsClassicalAdvectionSolutionDim a f S₁ u := by
  rw [isClassicalAdvectionSolutionDim_def] at hu ⊢; exact fun p hp ↦ hu p (hS hp)

/-- Positive witness (Section 4.1): 2D rigid rotation `(-(y - 1), x - 1)` is linear. -/
theorem isLinearAdvectionVelocity_rot2D :
    IsLinearAdvectionVelocity (fun (x : Fin 2 → ℝ) _ _ ↦ ![-(x 1 - 1), x 0 - 1]) := by
  rw [isLinearAdvectionVelocity_iff]; exact fun _ _ _ _ ↦ rfl

/-- Positive witness (Section 4.3): 3D oblique rotation `(z - y, x - z, y - x)` is linear. -/
theorem isLinearAdvectionVelocity_rot3D :
    IsLinearAdvectionVelocity (fun (x : Fin 3 → ℝ) _ _ ↦ ![x 2 - x 1, x 0 - x 2, x 1 - x 0]) := by
  rw [isLinearAdvectionVelocity_iff]; exact fun _ _ _ _ ↦ rfl

/-- Negative witness (Section 4.4): 3D nonlinear velocity `(u, u, u)` fails linearity. -/
theorem not_isLinearAdvectionVelocity_nonlin3D :
    ¬ IsLinearAdvectionVelocity (fun (_ : Fin 3 → ℝ) _ u (_ : Fin 3) ↦ u) := by
  rw [isLinearAdvectionVelocity_iff]; intro h; have heq := congr_fun (h 0 0 0 1) 0; norm_num at heq

section Advection1D

variable (a : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ))
  (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (x t : ℝ)

/-- 1D time partial derivative `∂u/∂t(x, t)` in `(x, t)` space-time coordinates. -/
def timePartial : ℝ := deriv (fun s ↦ u (p.1, s)) p.2
lemma timePartial_def : timePartial u p = deriv (fun s ↦ u (p.1, s)) p.2 := by rw [timePartial]
@[simp, grind =] lemma timePartial_apply :
    timePartial u (x, t) = deriv (fun s ↦ u (x, s)) t := by rw [timePartial]

/-- 1D space partial derivative `∂u/∂x(x, t)` in `(x, t)` space-time coordinates. -/
def spacePartial : ℝ := deriv (fun y ↦ u (y, p.2)) p.1
lemma spacePartial_def : spacePartial u p = deriv (fun y ↦ u (y, p.2)) p.1 := by rw [spacePartial]
@[simp, grind =] lemma spacePartial_apply :
    spacePartial u (x, t) = deriv (fun y ↦ u (y, t)) x := by rw [spacePartial]

/-- 1D advection PDE residual operator `∂_t u(x, t) + a(x, t, u(x, t)) ∂_x u(x, t) - f(x, t)`. -/
def advectionOp : ℝ := timePartial u p + a p.1 p.2 (u p) * spacePartial u p - f p.1 p.2
lemma advectionOp_def : advectionOp a f u p =
    timePartial u p + a p.1 p.2 (u p) * spacePartial u p - f p.1 p.2 := by rw [advectionOp]
lemma advectionOp_apply : advectionOp a f u (x, t) =
    timePartial u (x, t) + a x t (u (x, t)) * spacePartial u (x, t) - f x t := by rw [advectionOp]

/-- Classical solution predicate for `∂_t u + a(x, t, u) ∂_x u = f(x, t)` on `S ⊆ ℝ × ℝ`. -/
def IsClassicalAdvectionSolution : Prop :=
  ∀ q ∈ S, DifferentiableAt ℝ (fun s ↦ u (q.1, s)) q.2 ∧
    DifferentiableAt ℝ (fun y ↦ u (y, q.2)) q.1 ∧ advectionOp a f u q = 0
lemma isClassicalAdvectionSolution_def : IsClassicalAdvectionSolution a f S u =
    (∀ q ∈ S, DifferentiableAt ℝ (fun s ↦ u (q.1, s)) q.2 ∧
      DifferentiableAt ℝ (fun y ↦ u (y, q.2)) q.1 ∧ advectionOp a f u q = 0) := by
  rw [IsClassicalAdvectionSolution]
@[simp, grind =] theorem isClassicalAdvectionSolution_iff :
    IsClassicalAdvectionSolution a f S u ↔
      ∀ y s, (y, s) ∈ S → DifferentiableAt ℝ (fun τ ↦ u (y, τ)) s ∧
        DifferentiableAt ℝ (fun z ↦ u (z, s)) y ∧ advectionOp a f u (y, s) = 0 := by
  rw [isClassicalAdvectionSolution_def]
  exact ⟨fun h y s hys ↦ h (y, s) hys, fun h q hq ↦ h q.1 q.2 hq⟩

/-- 1D linearity criterion (line 95): the velocity `a(x, t, u)` is independent of `u`. -/
def IsLinearAdvectionCoeffs : Prop := ∀ y s u₁ u₂, a y s u₁ = a y s u₂
@[simp, grind =] theorem isLinearAdvectionCoeffs_iff :
    IsLinearAdvectionCoeffs a ↔ ∀ y s u₁ u₂, a y s u₁ = a y s u₂ := by
  rw [IsLinearAdvectionCoeffs]

end Advection1D

theorem IsClassicalAdvectionSolution.mono {a : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {S₁ S₂ : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hS : S₁ ⊆ S₂)
    (hu : IsClassicalAdvectionSolution a f S₂ u) : IsClassicalAdvectionSolution a f S₁ u := by
  rw [isClassicalAdvectionSolution_def] at hu ⊢; exact fun p hp ↦ hu p (hS hp)

theorem isLinearAdvectionCoeffs_const (c : ℝ) : IsLinearAdvectionCoeffs (fun _ _ _ ↦ c) := by
  rw [isLinearAdvectionCoeffs_iff]; exact fun _ _ _ _ ↦ rfl

/-- Bridge to `NumericalAnalysis.IsLinearTransportOn`. -/
theorem isClassicalAdvectionSolution_of_isLinearTransportOn
    {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hu : NumericalAnalysis.IsLinearTransportOn f I u u₀) :
    IsClassicalAdvectionSolution (fun x t _ ↦ f (x, t)) (fun _ _ ↦ 0)
      (Set.univ ×ˢ I) (Function.uncurry u) := by
  rw [isClassicalAdvectionSolution_iff]; intro x t ⟨_, ht⟩
  obtain ⟨hx, ht', hpde⟩ := (NumericalAnalysis.isLinearTransportOn_iff f I u u₀).mp hu |>.2 x t ht
  refine ⟨ht', hx, ?_⟩
  rw [advectionOp_apply, timePartial_apply, spacePartial_apply]
  change deriv (u x) t + f (x, t) * deriv (fun y ↦ u y t) x - 0 = 0
  rw [hpde, sub_zero]

private lemma isClassicalAdvectionSolution_of_linearConservation
    {α : ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution (fun v ↦ α * v) I Ω u)
    (hux : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ α) (fun _ _ ↦ 0)
      (Ω ×ˢ I) (fun p ↦ u (p.2, p.1)) := by
  have hq := (TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution
    (differentiable_id.const_mul α) hux).mp hsol
  rw [TauCeti.PDE.isQuasilinearTransportSolution_iff] at hq
  rw [isClassicalAdvectionSolution_iff]; intro x t ⟨hx, ht⟩
  obtain ⟨hut, hux', _, hpde⟩ := hq t ht x hx
  have hda : HasDerivAt (fun v : ℝ ↦ α * v) (α * 1) (u (t, x)) :=
    (hasDerivAt_id (u (t, x))).const_mul α
  rw [hda.deriv, mul_one] at hpde
  refine ⟨hut, hux', ?_⟩
  rw [advectionOp_apply, timePartial_apply, spacePartial_apply]
  change deriv (fun s ↦ u (s, x)) t + α * deriv (fun y ↦ u (t, y)) x - 0 = 0
  rw [hpde, sub_zero]

private lemma diffAt_of_open_eq {F G : ℝ → ℝ} {S : Set ℝ} {x : ℝ} (hS : IsOpen S) (hx : x ∈ S)
    (heq : ∀ y ∈ S, F y = G y) (hG : DifferentiableAt ℝ G x) : DifferentiableAt ℝ F x :=
  (hG.hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.mono (hS.mem_nhds hx) heq)).differentiableAt

/-- Bridge to `TauCeti.PDE.linearTransportSol` on `a + α * t < x` (`α > 0`). -/
theorem isClassicalAdvectionSolution_linearTransportSol_init_pos
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ} (hα : 0 < α)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, a + α * t < x)
    (hu₀ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u₀ (x - α * t)) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ α) (fun _ _ ↦ 0)
      (Ω ×ˢ I) (fun p ↦ TauCeti.PDE.linearTransportSol a b α u₀ g (p.2, p.1)) :=
  isClassicalAdvectionSolution_of_linearConservation
    (TauCeti.PDE.isClassicalConservationSolution_linearTransportSol_init_pos (b := b) (g := g)
      hα hreg hu₀) fun t ht x hx ↦
    diffAt_of_open_eq isOpen_Ioi (hreg t ht x hx)
      (fun _ hy ↦ TauCeti.PDE.linearTransportSol_init_pos hα hy.le)
      ((hu₀ t ht x hx).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (α * t))).differentiableAt

/-- Bridge to `TauCeti.PDE.linearTransportSol` on `x < a + α * t` (`α > 0`). -/
theorem isClassicalAdvectionSolution_linearTransportSol_inflow_pos
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ} (hα : 0 < α)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, x < a + α * t)
    (hg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ g (t - (x - a) / α)) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ α) (fun _ _ ↦ 0)
      (Ω ×ˢ I) (fun p ↦ TauCeti.PDE.linearTransportSol a b α u₀ g (p.2, p.1)) :=
  isClassicalAdvectionSolution_of_linearConservation
    (TauCeti.PDE.isClassicalConservationSolution_linearTransportSol_inflow_pos (b := b) (u₀ := u₀)
      hα hreg hg) fun t ht x hx ↦
    diffAt_of_open_eq isOpen_Iio (hreg t ht x hx)
      (fun _ hy ↦ TauCeti.PDE.linearTransportSol_inflow_pos hα hy)
      ((hg t ht x hx).hasDerivAt.comp x
        ((hasDerivAt_const x t).sub (((hasDerivAt_id x).sub_const a).div_const α))).differentiableAt

/-- Bridge to `TauCeti.PDE.linearTransportSol` on `x < b + α * t` (`α < 0`). -/
theorem isClassicalAdvectionSolution_linearTransportSol_init_neg
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ} (hα : α < 0)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, x < b + α * t)
    (hu₀ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u₀ (x - α * t)) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ α) (fun _ _ ↦ 0)
      (Ω ×ˢ I) (fun p ↦ TauCeti.PDE.linearTransportSol a b α u₀ g (p.2, p.1)) :=
  isClassicalAdvectionSolution_of_linearConservation
    (TauCeti.PDE.isClassicalConservationSolution_linearTransportSol_init_neg (a := a) (g := g)
      hα hreg hu₀) fun t ht x hx ↦
    diffAt_of_open_eq isOpen_Iio (hreg t ht x hx)
      (fun _ hy ↦ TauCeti.PDE.linearTransportSol_init_neg hα hy.le)
      ((hu₀ t ht x hx).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (α * t))).differentiableAt

/-- Bridge to `TauCeti.PDE.linearTransportSol` on `b + α * t < x` (`α < 0`). -/
theorem isClassicalAdvectionSolution_linearTransportSol_inflow_neg
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ} (hα : α < 0)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, b + α * t < x)
    (hg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ g (t - (x - b) / α)) :
    IsClassicalAdvectionSolution (fun _ _ _ ↦ α) (fun _ _ ↦ 0)
      (Ω ×ˢ I) (fun p ↦ TauCeti.PDE.linearTransportSol a b α u₀ g (p.2, p.1)) :=
  isClassicalAdvectionSolution_of_linearConservation
    (TauCeti.PDE.isClassicalConservationSolution_linearTransportSol_inflow_neg (a := a) (u₀ := u₀)
      hα hreg hg) fun t ht x hx ↦
    diffAt_of_open_eq isOpen_Ioi (hreg t ht x hx)
      (fun _ hy ↦ TauCeti.PDE.linearTransportSol_inflow_neg hα hy)
      ((hg t ht x hx).hasDerivAt.comp x
        ((hasDerivAt_const x t).sub (((hasDerivAt_id x).sub_const b).div_const α))).differentiableAt

end AdvectionEquation

/-! ### 3. Characteristic ODE Identity, Constancy, Case-1 Note, and Maximum Principle -/

section CharacteristicsAndMaxPrinciple

/-- Chain rule along a `d`-dimensional characteristic curve: if `u` is Fréchet-differentiable at
`(x t, t)`, `x'(t) = a(x(t), t, u(x(t), t))`, and `advectionOpDim a f u (x t, t) = 0`, then
`d/dt u(x(t), t) = f(x(t), t)`. -/
theorem hasDerivAt_along_characteristicDim {d : ℕ}
    {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ → ℝ}
    {u : (Fin d → ℝ) × ℝ → ℝ} {x : ℝ → Fin d → ℝ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u (x t, t))
    (hx_deriv : HasDerivAt x (a (x t) t (u (x t, t))) t)
    (hpde : advectionOpDim a f u (x t, t) = 0) :
    HasDerivAt (fun s ↦ u (x s, s)) (f (x t) t) t := by
  set v := a (x t) t (u (x t, t))
  have hcomp : HasDerivAt (fun s ↦ u (x s, s)) (fderiv ℝ u (x t, t) (v, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t (hl := hu_diff.hasFDerivAt)
      (hf := (hx_deriv.prodMk (hasDerivAt_id t) : HasDerivAt (fun s : ℝ ↦ (x s, s)) (v, 1) t))
  have ht_eq : fderiv ℝ u (x t, t) (0, 1) = timePartialDim u (x t, t) := by
    have ht_deriv : HasDerivAt (fun s ↦ u (x t, s)) (fderiv ℝ u (x t, t) (0, 1)) t :=
      hu_diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
    rw [timePartialDim_apply, ht_deriv.deriv]
  have hx_slice : DifferentiableAt ℝ (fun y ↦ u (y, t)) (x t) :=
    hu_diff.comp (x t) (differentiableAt_id.prodMk (differentiableAt_const t))
  have hfderiv_space : fderiv ℝ u (x t, t) (v, 0) = fderiv ℝ (fun y ↦ u (y, t)) (x t) v := by
    have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ u (y, t))
        ((fderiv ℝ u (x t, t)).comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ℝ)) (x t) :=
      hu_diff.hasFDerivAt.comp (x t) ((hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t)))
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) h2.fderiv.symm
  have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hspace_eq : fderiv ℝ u (x t, t) (v, 0) = ∑ j : Fin d, v j * spaceGradDim u (x t, t) j := by
    rw [hfderiv_space]; conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, spaceGradDim_eq_fderiv hx_slice j]
  have heq : fderiv ℝ u (x t, t) (v, 1) = f (x t) t := by
    have hsplit : (v, (1 : ℝ)) = (v, (0 : ℝ)) + (0, (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, hspace_eq, ht_eq]; rw [advectionOpDim_apply] at hpde; linarith
  exact hcomp.congr_deriv heq

/-- **Homogeneous characteristic constancy (line 95, `f = 0`)**: `u(x(t), t) = u(x(t₀), t₀)` along
any characteristic curve on `Icc t₀ t₁`. -/
theorem isClassicalAdvectionSolutionDim_const_along_characteristic {d : ℕ}
    {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ} {S : Set ((Fin d → ℝ) × ℝ)}
    {u : (Fin d → ℝ) × ℝ → ℝ} {x : ℝ → Fin d → ℝ} {t₀ t₁ : ℝ}
    (hu_sol : IsClassicalAdvectionSolutionDim a (fun _ _ ↦ 0) S u)
    (hx_mem : ∀ s ∈ Icc t₀ t₁, (x s, s) ∈ S)
    (hx_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivAt x (a (x s) s (u (x s, s))) s)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) : u (x t, t) = u (x t₀, t₀) := by
  rw [isClassicalAdvectionSolutionDim_def] at hu_sol
  have hderiv : ∀ s ∈ Icc t₀ t₁, HasFDerivWithinAt (fun τ ↦ u (x τ, τ)) (0 : ℝ →L[ℝ] ℝ)
      (Icc t₀ t₁) s := fun s hs ↦ by
    obtain ⟨hdiff, hpde⟩ := hu_sol (x s, s) (hx_mem s hs)
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
      (hasDerivAt_along_characteristicDim hdiff (hx_deriv s hs) hpde).hasFDerivAt.hasFDerivWithinAt
        (s := Icc t₀ t₁)
  have hnorm : ‖u (x t, t) - u (x t₀, t₀)‖ ≤ 0 * ‖t - t₀‖ :=
    (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv
      (fun _ _ ↦ by simp) ⟨le_rfl, ht.1.trans ht.2⟩ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))

/-- **Case-1 counterexample (`PINNs_en.tex:95`, `arXiv:2601.20978v2`)**: when `f ≠ 0`, exact
solutions of `\label{eq:advection}` are not constant along characteristics (`d = 1`, `a ≡ 0`,
`f ≡ 1`, `u(x, t) = t`, `x(t) = 0`). -/
theorem advection_nonzero_source_not_const_along_characteristic :
    let a : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let f : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 1
    let u : (Fin 1 → ℝ) × ℝ → ℝ := fun p ↦ p.2
    let x : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    IsClassicalAdvectionSolutionDim a f Set.univ u ∧
    (∀ t, HasDerivAt x (a (x t) t (u (x t, t))) t) ∧ u (x 1, 1) ≠ u (x 0, 0) := by
  intro a f u x
  refine ⟨?_, fun t ↦ hasDerivAt_const t (0 : Fin 1 → ℝ), by simp [u]⟩
  rw [isClassicalAdvectionSolutionDim_def]; intro p _
  refine ⟨differentiableAt_snd, ?_⟩
  rw [advectionOpDim_def, timePartialDim_def]; simp [a, f, u]

/-- **Maximum principle via characteristics (`f = 0`, line 95)**: if every `(x, t) ∈ Ω × [0, T]`
traces back along a characteristic to `Ω × {0}` or `Γ × [0, T]` where `u ∈ [m, M]`, then
`u(x, t) ∈ [m, M]`. -/
theorem advectionDim_maximum_principle_of_characteristics {d : ℕ}
    {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ} {Ω Γ : Set (Fin d → ℝ)} {T m M : ℝ}
    {u : (Fin d → ℝ) × ℝ → ℝ}
    (hu_sol : IsClassicalAdvectionSolutionDim a (fun _ _ ↦ 0) (Ω ×ˢ Icc 0 T) u)
    (hic : ∀ x ∈ Ω, u (x, 0) ∈ Icc m M) (hbc : ∀ x ∈ Γ, ∀ t ∈ Icc 0 T, u (x, t) ∈ Icc m M)
    (htrace : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, ∃ (t₀ : ℝ) (γ : ℝ → Fin d → ℝ),
        t₀ ∈ Icc 0 t ∧ γ t = x ∧ (∀ s ∈ Icc t₀ t, (γ s, s) ∈ Ω ×ˢ Icc 0 T) ∧
        (∀ s ∈ Icc t₀ t, HasDerivAt γ (a (γ s) s (u (γ s, s))) s) ∧
        ((t₀ = 0 ∧ γ t₀ ∈ Ω) ∨ (γ t₀ ∈ Γ ∧ t₀ ∈ Icc 0 T))) :
    ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, u (x, t) ∈ Icc m M := by
  intro x hx t ht
  obtain ⟨t₀, γ, ht₀_mem, hγt, hmem, hderiv, hbase⟩ := htrace x hx t ht
  rw [← hγt, isClassicalAdvectionSolutionDim_const_along_characteristic hu_sol hmem hderiv
    (Set.right_mem_Icc.mpr ht₀_mem.2)]
  rcases hbase with ⟨rfl, hγ₀⟩ | ⟨hxb, ht₀T⟩
  · exact hic (γ 0) hγ₀
  · exact hbc (γ t₀) hxb t₀ ht₀T

/-- Concrete non-degenerate witness for `advectionDim_maximum_principle_of_characteristics`:
`u(x, t) = sin(x₀ - 2 t)` on `[0, 2] × [0, 1]`. -/
theorem exists_advection_maximum_principle_witness :
    let Ω : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 2}
    let Γ : Set (Fin 1 → ℝ) := {x | x 0 = 0 ∨ x 0 = 2}
    ∃ u : (Fin 1 → ℝ) × ℝ → ℝ, u (0, 0) ≠ u (fun _ ↦ 1, 0) ∧
      IsClassicalAdvectionSolutionDim (fun _ _ _ _ ↦ (2 : ℝ)) (fun _ _ ↦ 0)
        (Ω ×ˢ Icc (0 : ℝ) 1) u ∧
      (∀ x ∈ Ω, u (x, 0) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Γ, ∀ t ∈ Icc (0 : ℝ) 1, u (x, t) ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, u (x, t) ∈ Icc (-1 : ℝ) 1) := by
  intro Ω Γ
  let u : (Fin 1 → ℝ) × ℝ → ℝ := fun p ↦ Real.sin (p.1 0 - 2 * p.2)
  have hu_nonconst : u (0, 0) ≠ u (fun _ ↦ 1, 0) := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    simpa [u] using ne_of_lt hpos
  have hu_sol : IsClassicalAdvectionSolutionDim (fun _ _ _ _ ↦ (2 : ℝ)) (fun _ _ ↦ 0)
      (Ω ×ˢ Icc (0 : ℝ) 1) u := by
    rw [isClassicalAdvectionSolutionDim_def]; intro p _
    have hproj : DifferentiableAt ℝ (fun q : (Fin 1 → ℝ) × ℝ ↦ q.1 0) p :=
      (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id p.1) 0).comp p
        differentiableAt_fst
    refine ⟨(hproj.sub (differentiableAt_snd.const_mul (2 : ℝ))).sin, ?_⟩
    have ht : HasDerivAt (fun s : ℝ ↦ Real.sin (p.1 0 - 2 * s))
        (Real.cos (p.1 0 - 2 * p.2) * (0 - 2 * 1)) p.2 :=
      ((hasDerivAt_const p.2 (p.1 0)).sub ((hasDerivAt_id p.2).const_mul (2 : ℝ))).sin
    have hx : HasDerivAt (fun y : ℝ ↦ Real.sin (y - 2 * p.2))
        (Real.cos (p.1 0 - 2 * p.2) * (1 - 0)) (p.1 0) :=
      ((hasDerivAt_id (p.1 0)).sub (hasDerivAt_const (p.1 0) (2 * p.2))).sin
    rw [advectionOpDim_def, timePartialDim_def, Fin.sum_univ_one, spaceGradDim_def]
    simp only [u, Function.update_self, ht.deriv, hx.deriv]; ring
  have hsin : ∀ p, u p ∈ Icc (-1 : ℝ) 1 := fun _ ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  refine ⟨u, hu_nonconst, hu_sol, fun x _ ↦ hsin _, fun x _ t _ ↦ hsin _,
    advectionDim_maximum_principle_of_characteristics (Γ := Γ) hu_sol (fun x _ ↦ hsin _)
      (fun x _ t _ ↦ hsin _) fun x hx t ht ↦ ?_⟩
  let γ : ℝ → Fin 1 → ℝ := fun s _ ↦ x 0 + 2 * (s - t)
  have hγt : γ t = x := by funext j; fin_cases j; dsimp [γ]; ring
  have hγd : ∀ s, HasDerivAt γ (fun _ ↦ (2 : ℝ)) s := fun s ↦ hasDerivAt_pi.mpr fun _ ↦
    ((hasDerivAt_const s (x 0)).add (((hasDerivAt_id s).sub
      (hasDerivAt_const s t)).const_mul 2)).congr_deriv (by ring)
  by_cases h2t : 2 * t ≤ x 0
  · exact ⟨0, γ, ⟨le_rfl, ht.1⟩, hγt, fun s hs ↦ ⟨⟨by dsimp [γ]; linarith [hs.1, h2t],
      by dsimp [γ]; linarith [hs.2, hx.2]⟩, ⟨hs.1, le_trans hs.2 ht.2⟩⟩,
      fun s _ ↦ hγd s, Or.inl ⟨rfl, ⟨by dsimp [γ]; linarith [h2t],
      by dsimp [γ]; linarith [hx.2, ht.1]⟩⟩⟩
  · exact ⟨t - x 0 / 2, γ, ⟨by linarith, by linarith [hx.1]⟩, hγt,
      fun s hs ↦ ⟨⟨by dsimp [γ]; linarith [hs.1], by dsimp [γ]; linarith [hs.2, hx.2]⟩,
        ⟨by linarith [hs.1], le_trans hs.2 ht.2⟩⟩, fun s _ ↦ hγd s,
      Or.inr ⟨Or.inl (by dsimp [γ]; ring), ⟨by linarith, by linarith [hx.1, ht.2]⟩⟩⟩

end CharacteristicsAndMaxPrinciple

/-! ### 4. Discrete Maximum-Principle Contrast: Upwind vs. Lax-Wendroff (line 95) -/

section DiscreteSchemeMaxPrinciple

/-- One-step first-order upwind update (`ν = a Δt / Δx`). -/
def upwindStep (ν : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ := u i - ν * (u i - u (i - 1))
@[simp, grind =] lemma upwindStep_apply (ν : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    upwindStep ν u i = u i - ν * (u i - u (i - 1)) := by rw [upwindStep]

/-- One-step second-order Lax-Wendroff update (`ν = a Δt / Δx`). -/
def laxWendroffStep (ν : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i - (ν / 2) * (u (i + 1) - u (i - 1)) + (ν ^ 2 / 2) * (u (i + 1) - 2 * u i + u (i - 1))
@[simp, grind =] lemma laxWendroffStep_apply (ν : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    laxWendroffStep ν u i = u i - (ν / 2) * (u (i + 1) - u (i - 1)) +
      (ν ^ 2 / 2) * (u (i + 1) - 2 * u i + u (i - 1)) := by rw [laxWendroffStep]

/-- **Discrete maximum principle for upwind under CFL (line 95)**: if `ν ∈ [0, 1]` and
`u j ∈ [m, M]` for all `j : ℤ`, then `upwindStep ν u i ∈ [m, M]`. -/
theorem upwindStep_mem_Icc_of_cfl {ν m M : ℝ} {u : ℤ → ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hu : ∀ j, u j ∈ Set.Icc m M) :
    ∀ i, upwindStep ν u i ∈ Set.Icc m M := by
  intro i; have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
  have hrew : upwindStep ν u i = (1 - ν) * u i + ν * u (i - 1) := by rw [upwindStep_apply]; ring
  rw [hrew]
  refine ⟨?_, ?_⟩
  · have := add_le_add (mul_le_mul_of_nonneg_left (hu i).1 h1ν)
      (mul_le_mul_of_nonneg_left (hu (i - 1)).1 hν.1); linarith
  · have := add_le_add (mul_le_mul_of_nonneg_left (hu i).2 h1ν)
      (mul_le_mul_of_nonneg_left (hu (i - 1)).2 hν.1); linarith

/-- **Violation of discrete maximum principle by Lax-Wendroff (line 95)**: for `ν ∈ (0, 1)`, the
unit step profile overshoots to `1 + ν (1 - ν) / 2 > 1`. -/
theorem laxWendroffStep_not_mem_Icc_of_step {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    let u : ℤ → ℝ := fun j ↦ if j ≤ 0 then 1 else 0
    (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ laxWendroffStep ν u 0 = 1 + ν * (1 - ν) / 2 ∧
      1 < laxWendroffStep ν u 0 ∧ laxWendroffStep ν u 0 ∉ Set.Icc (0 : ℝ) 1 := by
  intro u
  have hu_mem : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by dsimp [u]; split_ifs <;> norm_num
  have hval : laxWendroffStep ν u 0 = 1 + ν * (1 - ν) / 2 := by
    rw [laxWendroffStep_apply]
    change (1 : ℝ) - (ν / 2) * (0 - 1) + (ν ^ 2 / 2) * (0 - 2 * 1 + 1) = _; ring
  have hgt : 1 < laxWendroffStep ν u 0 := by
    rw [hval]; have := div_pos (mul_pos hν.1 (sub_pos.mpr hν.2)) zero_lt_two; linarith
  exact ⟨hu_mem, hval, hgt, fun hmem ↦ not_le_of_gt hgt hmem.2⟩

end DiscreteSchemeMaxPrinciple

/-! ### 5. Shared Five-Plateau Initial Condition (Section 4.2, line 326) -/

section FivePlateauIC

/-- Shared discontinuous five-plateau initial condition on `[0, 2]` (Section 4.2, line 326): five
closed blocks of width `0.2` centered at `0.2, 0.55, 0.9, 1.25, 1.6` with heights
`0.6, 0.8, 1.0, 0.8, 0.6`, and `0` elsewhere. -/
def fivePlateauIC (x : ℝ) : ℝ :=
  if |x - 0.2| ≤ 0.1 then 0.6 else if |x - 0.55| ≤ 0.1 then 0.8
  else if |x - 0.9| ≤ 0.1 then 1.0 else if |x - 1.25| ≤ 0.1 then 0.8
  else if |x - 1.6| ≤ 0.1 then 0.6 else 0

lemma fivePlateauIC_def (x : ℝ) : fivePlateauIC x =
    if |x - 0.2| ≤ 0.1 then 0.6 else if |x - 0.55| ≤ 0.1 then 0.8
    else if |x - 0.9| ≤ 0.1 then 1.0 else if |x - 1.25| ≤ 0.1 then 0.8
    else if |x - 1.6| ≤ 0.1 then 0.6 else 0 := by rw [fivePlateauIC]

/-- The five plateau support intervals are pairwise disjoint. -/
theorem fivePlateauIC_intervals_pairwiseDisjoint :
    Pairwise (fun i j : Fin 5 ↦ Disjoint
      (match i with
        | 0 => Set.Icc (0.1 : ℝ) 0.3 | 1 => Set.Icc 0.45 0.65 | 2 => Set.Icc 0.8 1.0
        | 3 => Set.Icc 1.15 1.35 | 4 => Set.Icc 1.5 1.7)
      (match j with
        | 0 => Set.Icc (0.1 : ℝ) 0.3 | 1 => Set.Icc 0.45 0.65 | 2 => Set.Icc 0.8 1.0
        | 3 => Set.Icc 1.15 1.35 | 4 => Set.Icc 1.5 1.7)) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hi hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> linarith [hi.1, hi.2, hj.1, hj.2]

theorem fivePlateauIC_plateau1 {x : ℝ} (hx : |x - 0.2| ≤ 0.1) : fivePlateauIC x = 0.6 := by
  rw [fivePlateauIC_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
theorem fivePlateauIC_plateau2 {x : ℝ} (hx : |x - 0.55| ≤ 0.1) : fivePlateauIC x = 0.8 := by
  rw [fivePlateauIC_def]; split_ifs <;> first | rfl | (rw [abs_le] at *; linarith)
theorem fivePlateauIC_plateau3 {x : ℝ} (hx : |x - 0.9| ≤ 0.1) : fivePlateauIC x = 1.0 := by
  rw [fivePlateauIC_def]; split_ifs <;> first | rfl | (rw [abs_le] at *; linarith)
theorem fivePlateauIC_plateau4 {x : ℝ} (hx : |x - 1.25| ≤ 0.1) : fivePlateauIC x = 0.8 := by
  rw [fivePlateauIC_def]; split_ifs <;> first | rfl | (rw [abs_le] at *; linarith)
theorem fivePlateauIC_plateau5 {x : ℝ} (hx : |x - 1.6| ≤ 0.1) : fivePlateauIC x = 0.6 := by
  rw [fivePlateauIC_def]; split_ifs <;> first | rfl | (rw [abs_le] at *; linarith)

theorem fivePlateauIC_outside {x : ℝ}
    (h1 : 0.1 < |x - 0.2|) (h2 : 0.1 < |x - 0.55|) (h3 : 0.1 < |x - 0.9|)
    (h4 : 0.1 < |x - 1.25|) (h5 : 0.1 < |x - 1.6|) : fivePlateauIC x = 0 := by
  rw [fivePlateauIC_def]; split_ifs <;> linarith

theorem fivePlateauIC_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : fivePlateauIC x = 0 := by
  refine fivePlateauIC_outside ?_ ?_ ?_ ?_ ?_ <;> (rw [lt_abs]; right; linarith)
theorem fivePlateauIC_zero_of_gt_one_point_seven {x : ℝ} (hx : 1.7 < x) : fivePlateauIC x = 0 := by
  refine fivePlateauIC_outside ?_ ?_ ?_ ?_ ?_ <;> (rw [lt_abs]; left; linarith)
theorem fivePlateauIC_zero_of_ge_two {x : ℝ} (hx : 2 ≤ x) : fivePlateauIC x = 0 :=
  fivePlateauIC_zero_of_gt_one_point_seven (by linarith)
theorem fivePlateauIC_mem_Icc (x : ℝ) : fivePlateauIC x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fivePlateauIC_def]; split_ifs <;> norm_num

end FivePlateauIC

end Papers.arxiv_2601_20978
