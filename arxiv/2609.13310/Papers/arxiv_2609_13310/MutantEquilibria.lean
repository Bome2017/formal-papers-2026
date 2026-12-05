module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2609_13310.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extinction and Mutant-Only Equilibria of the Full Quasispecies Model

This module formalizes the extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$, the mutant-only
(error catastrophe) equilibria $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ on the master-free boundary
$x_0 = 0$, the complete classification of master-free steady states in $\mathcal{D}$, the
sufficient parameter conditions for biological admissibility $\mathbf{x}_{2,3}^* \in \mathcal{D}$,
and the linearized Jacobian, characteristic polynomial, and eigenvalue analysis at $\mathbf{x}_1^*$
and along the transverse master-sequence direction at $\mathbf{x}_{2,3}^*$ under standard Lean
axioms, from Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena, and Josep
Sardanyés, *Polymerase-mediated quasispecies dynamics: bifurcations, complementation, and
robustness of $\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.fullEq1`, `Papers.arxiv_2609_13310.fullEq1_mem_fullDomain`,
  `Papers.arxiv_2609_13310.fullEq1_mem_invariantSetA`,
  `Papers.arxiv_2609_13310.fullVectorField_fullEq1_eq_zero`: extinction equilibrium
  $\mathbf{x}_1^* = (0, 0, 0, 0) \in \mathcal{A} \subseteq \mathcal{D}$.
- `Papers.arxiv_2609_13310.fullEq23Disc`, `Papers.arxiv_2609_13310.fullEq2`,
  `Papers.arxiv_2609_13310.fullEq3`,
  `Papers.arxiv_2609_13310.fullVectorField_fullEq2_eq_zero`,
  `Papers.arxiv_2609_13310.fullVectorField_fullEq3_eq_zero`,
  `Papers.arxiv_2609_13310.eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero`: mutant-only
  equilibria $\mathbf{x}_{2,3}^*$ and classification of all equilibria in $\mathcal{D}$ with
  $x_0 = 0$.
- `Papers.arxiv_2609_13310.fullEq23EpsThreshold`,
  `Papers.arxiv_2609_13310.prop2_fullEq2_and_fullEq3_mem_fullDomain`,
  `Papers.arxiv_2609_13310.mutantCase1Point`, `Papers.arxiv_2609_13310.mutantCase2Point`,
  `Papers.arxiv_2609_13310.mutantCase3Point`: biological admissibility of $\mathbf{x}_{2,3}^*$
  in $\mathcal{D}$ and concrete rational parameter points in $\Omega$ realizing all three branches.
- `Papers.arxiv_2609_13310.fullJacobianEq1`,
  `Papers.arxiv_2609_13310.hasFDerivAt_fullVectorField_fullEq1`,
  `Papers.arxiv_2609_13310.charpoly_fullJacobianEq1`,
  `Papers.arxiv_2609_13310.hasEigenvalue_fderiv_fullVectorField_fullEq1_iff`,
  `Papers.arxiv_2609_13310.fullEq23_transverse_eigenvalue_eq`,
  `Papers.arxiv_2609_13310.zone3Point_mutant_stability`,
  `Papers.arxiv_2609_13310.zone4Point_mutant_instability`: Fréchet derivative, characteristic
  polynomial $(X + \varepsilon)^4$, and eigenvalue spectrum at $\mathbf{x}_1^*$, together with the
  transverse master-sequence eigenvalue and transcritical sign flip at $\mathbf{x}_{2,3}^*$.

## Source correspondence

- Section 3.1.1 (`\label{sec:3.1.1}`, `Turner_et_al_JMB.tex` lines 202–208) and Appendix A.1
  (lines 1007–1026): `Papers.arxiv_2609_13310.fullEq1`,
  `Papers.arxiv_2609_13310.fullEq23Disc`, `Papers.arxiv_2609_13310.fullEq2`,
  `Papers.arxiv_2609_13310.fullEq3`,
  `Papers.arxiv_2609_13310.eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero`.
- Proposition 2 (`\label{prop:x1yx2}`, `Turner_et_al_JMB.tex` lines 221–230) and Appendix A.1
  (lines 1005–1068): `Papers.arxiv_2609_13310.fullEq23EpsThreshold`,
  `Papers.arxiv_2609_13310.fullEq23_bounds_of_eps_le_threshold`,
  `Papers.arxiv_2609_13310.prop2_fullEq2_and_fullEq3_mem_fullDomain`,
  `Papers.arxiv_2609_13310.mutantCase1Point`, `Papers.arxiv_2609_13310.mutantCase2Point`,
  `Papers.arxiv_2609_13310.mutantCase3Point`.
- Section 3.1.2 (`\label{sec:3.1.2}`, `Turner_et_al_JMB.tex` lines 262–286) and Table 1
  (`\label{tab:eigenvalues}`, lines 293–392): `Papers.arxiv_2609_13310.fullJacobianEq1`,
  `Papers.arxiv_2609_13310.hasFDerivAt_fullVectorField_fullEq1`,
  `Papers.arxiv_2609_13310.charpoly_fullJacobianEq1`,
  `Papers.arxiv_2609_13310.hasEigenvalue_fderiv_fullVectorField_fullEq1_iff`,
  `Papers.arxiv_2609_13310.fullEq23_transverse_eigenvalue_eq`,
  `Papers.arxiv_2609_13310.zone3Point`, `Papers.arxiv_2609_13310.zone4Point`,
  `Papers.arxiv_2609_13310.zone3Point_mutant_stability`,
  `Papers.arxiv_2609_13310.zone4Point_mutant_instability`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$ -/

/-- The extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$ of the four-variable
polymerase-mediated quasispecies model, representing complete viral lethality. -/
def fullEq1 : Fin 4 → ℝ := mkState4 0 0 0 0

theorem fullEq1_def : fullEq1 = mkState4 0 0 0 0 := by rfl

@[simp, grind =] lemma fullEq1_zero : fullEq1 0 = 0 := by simp [fullEq1_def]
@[simp, grind =] lemma fullEq1_one : fullEq1 1 = 0 := by simp [fullEq1_def]
@[simp, grind =] lemma fullEq1_two : fullEq1 2 = 0 := by simp [fullEq1_def]
@[simp, grind =] lemma fullEq1_three : fullEq1 3 = 0 := by simp [fullEq1_def]

/-- Every coordinate of the extinction equilibrium $\mathbf{x}_1^*$ vanishes. -/
theorem fullEq1_apply (i : Fin 4) : fullEq1 i = 0 := by
  fin_cases i <;> simp

/-- The extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$ belongs to the biologically
feasible bounded region $\mathcal{D}$. -/
theorem fullEq1_mem_fullDomain : fullEq1 ∈ fullDomain := by
  rw [mem_fullDomain_iff]
  norm_num

/-- The extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$ lies on the invariant hyperplane
$\mathcal{A}$ for all parameter values $\gamma, \mu \in \mathbb{R}$. -/
theorem fullEq1_mem_invariantSetA (γ μ : ℝ) : fullEq1 ∈ invariantSetA γ μ := by
  rw [mem_invariantSetA_iff, fullEq1_def, invariantLinearForm_mkState4]
  exact ⟨fullEq1_mem_fullDomain, by ring⟩

/-- The extinction state $\mathbf{x}_1^* = (0, 0, 0, 0)$ is a steady state of the non-delayed
four-variable quasispecies vector field for all parameter values. -/
@[simp, grind =]
theorem fullVectorField_fullEq1_eq_zero (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ fullEq1 = 0 := by
  apply ext_state4 <;>
    simp [fullVectorField_zero, fullVectorField_one, fullVectorField_two, fullVectorField_three]

/-- The extinction state $\mathbf{x}_1^* = (0, 0, 0, 0)$ with zero delayed polymerase abundances
is a steady state of the delayed four-variable right-hand side for all parameter values. -/
@[simp, grind =]
theorem fullModelRHS_fullEq1_eq_zero (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ fullEq1 0 0 = 0 := by
  apply ext_state4 <;>
    simp [fullModelRHS_zero, fullModelRHS_one, fullModelRHS_two, fullModelRHS_three]

/-! ### Mutant-only (error catastrophe) equilibria $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ -/

/-- Common quadratic discriminant $(\kappa(\omega) + k_1 \varepsilon)^2 +
4 \kappa(\omega) \varepsilon^2$ appearing under the radical in the mutant-only equilibria
$\mathbf{x}_2^*$ and $\mathbf{x}_3^*$. -/
def fullEq23Disc (ω : Fin 6 → ℝ) : ℝ :=
  (paramKappa ω + ω 1 * ω 5) ^ 2 + 4 * paramKappa ω * (ω 5) ^ 2

theorem fullEq23Disc_def (ω : Fin 6 → ℝ) :
    fullEq23Disc ω = (paramKappa ω + ω 1 * ω 5) ^ 2 + 4 * paramKappa ω * (ω 5) ^ 2 := by
  rfl

/-- Algebraic identity rewriting `fullEq23Disc ω` as the expanded radicand
$k_1 \bigl(k_1 ((1 - \gamma) r_1 - \varepsilon)^2 - 4 (1 - \gamma) r_1 \varepsilon^2\bigr)$. -/
theorem fullEq23Disc_eq_radicand (ω : Fin 6 → ℝ) :
    fullEq23Disc ω =
      ω 1 * (ω 1 * ((1 - ω 2) * ω 4 - ω 5) ^ 2 - 4 * (1 - ω 2) * ω 4 * (ω 5) ^ 2) := by
  rw [fullEq23Disc_def, paramKappa_def]
  ring

/-- Difference-of-squares factorization of the mutant-only discriminant `fullEq23Disc ω` over the
admissible open parameter domain $\Omega$. -/
theorem fullEq23Disc_eq_mul_factors {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega) :
    fullEq23Disc ω =
      ω 1 *
        (Real.sqrt (ω 1) * (ω 4 * (1 - ω 2) - ω 5) -
          2 * Real.sqrt (ω 4 * (1 - ω 2)) * ω 5) *
        (Real.sqrt (ω 1) * (ω 4 * (1 - ω 2) - ω 5) +
          2 * Real.sqrt (ω 4 * (1 - ω 2)) * ω 5) := by
  rw [mem_paramDomainOmega_iff] at hω
  rcases hω with ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, _⟩
  have ha_nonneg : 0 ≤ ω 4 * (1 - ω 2) :=
    mul_nonneg (le_of_lt hr₁_pos) (le_of_lt (sub_pos.mpr hγ_lt))
  have hk₁_sq : Real.sqrt (ω 1) * Real.sqrt (ω 1) = ω 1 :=
    Real.mul_self_sqrt (le_of_lt hk₁_pos)
  have ha_sq : Real.sqrt (ω 4 * (1 - ω 2)) * Real.sqrt (ω 4 * (1 - ω 2)) =
      ω 4 * (1 - ω 2) := Real.mul_self_sqrt ha_nonneg
  calc
    fullEq23Disc ω =
        ω 1 * (ω 1 * (ω 4 * (1 - ω 2) - ω 5) ^ 2 - 4 * (ω 4 * (1 - ω 2)) * (ω 5) ^ 2) := by
      rw [fullEq23Disc_def, paramKappa_def]; ring
    _ = ω 1 * ((Real.sqrt (ω 1) * Real.sqrt (ω 1)) * (ω 4 * (1 - ω 2) - ω 5) ^ 2 -
          4 * (Real.sqrt (ω 4 * (1 - ω 2)) * Real.sqrt (ω 4 * (1 - ω 2))) * (ω 5) ^ 2) := by
      rw [hk₁_sq, ha_sq]
    _ = _ := by ring

/-- Upper-branch mutant-only (error catastrophe) equilibrium $\mathbf{x}_2^*(\omega)$, where the
master sequence and master RdRp vanish ($x_0 = p_0 = 0$) and the radical carries the minus sign
relative to $\kappa(\omega) < 0$. -/
noncomputable def fullEq2 (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  mkState4 0 ((paramKappa ω + ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω)) 0
    ((paramKappa ω - ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) /
      (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))

theorem fullEq2_def (ω : Fin 6 → ℝ) :
    fullEq2 ω =
      mkState4 0 ((paramKappa ω + ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω)) 0
        ((paramKappa ω - ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) /
          (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5))) := by
  rfl

@[simp, grind =] lemma fullEq2_zero (ω : Fin 6 → ℝ) : fullEq2 ω 0 = 0 := by simp [fullEq2_def]

@[simp, grind =]
lemma fullEq2_one (ω : Fin 6 → ℝ) :
    fullEq2 ω 1 =
      (paramKappa ω + ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω) := by
  simp [fullEq2_def]

@[simp, grind =] lemma fullEq2_two (ω : Fin 6 → ℝ) : fullEq2 ω 2 = 0 := by simp [fullEq2_def]

@[simp, grind =]
lemma fullEq2_three (ω : Fin 6 → ℝ) :
    fullEq2 ω 3 =
      (paramKappa ω - ω 1 * ω 5 - Real.sqrt (fullEq23Disc ω)) /
        (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)) := by
  simp [fullEq2_def]

/-- Lower-branch mutant-only (error catastrophe) equilibrium $\mathbf{x}_3^*(\omega)$, where the
master sequence and master RdRp vanish ($x_0 = p_0 = 0$) and the radical carries the plus sign
relative to $\kappa(\omega) < 0$. -/
noncomputable def fullEq3 (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  mkState4 0 ((paramKappa ω + ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω)) 0
    ((paramKappa ω - ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) /
      (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))

theorem fullEq3_def (ω : Fin 6 → ℝ) :
    fullEq3 ω =
      mkState4 0 ((paramKappa ω + ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω)) 0
        ((paramKappa ω - ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) /
          (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5))) := by
  rfl

@[simp, grind =] lemma fullEq3_zero (ω : Fin 6 → ℝ) : fullEq3 ω 0 = 0 := by simp [fullEq3_def]

@[simp, grind =]
lemma fullEq3_one (ω : Fin 6 → ℝ) :
    fullEq3 ω 1 =
      (paramKappa ω + ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) / (2 * paramKappa ω) := by
  simp [fullEq3_def]

@[simp, grind =] lemma fullEq3_two (ω : Fin 6 → ℝ) : fullEq3 ω 2 = 0 := by simp [fullEq3_def]

@[simp, grind =]
lemma fullEq3_three (ω : Fin 6 → ℝ) :
    fullEq3 ω 3 =
      (paramKappa ω - ω 1 * ω 5 + Real.sqrt (fullEq23Disc ω)) /
        (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)) := by
  simp [fullEq3_def]

/-- Positive-denominator representation of the mutant genome coordinate $x_{12}^*$ of
$\mathbf{x}_2^*$ after negating numerator and denominator. -/
theorem fullEq2_one_eq_pos_denom (ω : Fin 6 → ℝ) :
    fullEq2 ω 1 =
      (ω 1 * ((1 - ω 2) * ω 4 - ω 5) + Real.sqrt (fullEq23Disc ω)) /
        (2 * ω 4 * ω 1 * (1 - ω 2)) := by
  rw [fullEq2_one, paramKappa_def, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- Positive-denominator representation of the mutant RdRp coordinate $p_{12}^*$ of
$\mathbf{x}_2^*$ after negating numerator and denominator. -/
theorem fullEq2_three_eq_pos_denom (ω : Fin 6 → ℝ) :
    fullEq2 ω 3 =
      (ω 1 * ((1 - ω 2) * ω 4 + ω 5) + Real.sqrt (fullEq23Disc ω)) /
        (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2)) := by
  rw [fullEq2_three, paramKappa_def, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- Positive-denominator representation of the mutant genome coordinate $x_{13}^*$ of
$\mathbf{x}_3^*$ after negating numerator and denominator. -/
theorem fullEq3_one_eq_pos_denom (ω : Fin 6 → ℝ) :
    fullEq3 ω 1 =
      (ω 1 * ((1 - ω 2) * ω 4 - ω 5) - Real.sqrt (fullEq23Disc ω)) /
        (2 * ω 4 * ω 1 * (1 - ω 2)) := by
  rw [fullEq3_one, paramKappa_def, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- Positive-denominator representation of the mutant RdRp coordinate $p_{13}^*$ of
$\mathbf{x}_3^*$ after negating numerator and denominator. -/
theorem fullEq3_three_eq_pos_denom (ω : Fin 6 → ℝ) :
    fullEq3 ω 3 =
      (ω 1 * ((1 - ω 2) * ω 4 + ω 5) - Real.sqrt (fullEq23Disc ω)) /
        (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2)) := by
  rw [fullEq3_three, paramKappa_def, ← neg_div_neg_eq]
  congr 1 <;> ring

/-- Characterization of when the mutant-only state $\mathbf{x}_2^*(\omega)$ lies on the invariant
hyperplane $\mathcal{A}$: because $x_0 = 0$, the linear form reduces to
$(1 + \gamma(\mu - 2)) x_{12}^*$. -/
theorem fullEq2_mem_invariantSetA_iff (γ μ : ℝ) (ω : Fin 6 → ℝ) :
    fullEq2 ω ∈ invariantSetA γ μ ↔
      fullEq2 ω ∈ fullDomain ∧ (1 + γ * (μ - 2) = 0 ∨ fullEq2 ω 1 = 0) := by
  rw [mem_invariantSetA_iff, invariantLinearForm_def, fullEq2_zero, mul_zero, zero_add,
    mul_eq_zero]

/-- Characterization of when the mutant-only state $\mathbf{x}_3^*(\omega)$ lies on the invariant
hyperplane $\mathcal{A}$: because $x_0 = 0$, the linear form reduces to
$(1 + \gamma(\mu - 2)) x_{13}^*$. -/
theorem fullEq3_mem_invariantSetA_iff (γ μ : ℝ) (ω : Fin 6 → ℝ) :
    fullEq3 ω ∈ invariantSetA γ μ ↔
      fullEq3 ω ∈ fullDomain ∧ (1 + γ * (μ - 2) = 0 ∨ fullEq3 ω 1 = 0) := by
  rw [mem_invariantSetA_iff, invariantLinearForm_def, fullEq3_zero, mul_zero, zero_add,
    mul_eq_zero]

/-- Internal helper: any mutant-only state parameterized by a square root $s$ of `fullEq23Disc ω`
annihilates the normalized four-variable vector field when $\omega \in \Omega$. -/
private lemma fullVectorField_mutantBranch_eq_zero {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (s : ℝ) (hs : s ^ 2 = fullEq23Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5)
      (mkState4 0 ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) 0
        ((paramKappa ω - ω 1 * ω 5 + s) /
          (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))) = 0 := by
  rw [mem_paramDomainOmega_iff] at hω
  rcases hω with ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, hε_pos⟩
  have hγ_sub : ω 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hγ_lt)
  have hk₁_ne : ω 1 ≠ 0 := ne_of_gt hk₁_pos
  have hr₁_ne : ω 4 ≠ 0 := ne_of_gt hr₁_pos
  have hk_add_ne : ω 1 + ω 5 ≠ 0 := ne_of_gt (add_pos hk₁_pos hε_pos)
  have hkappa_ne : paramKappa ω ≠ 0 := by
    rw [paramKappa_def]
    exact mul_ne_zero (mul_ne_zero hk₁_ne hr₁_ne) hγ_sub
  have hden2_ne : paramKappa ω + (ω 2 - 1) * ω 4 * ω 5 ≠ 0 := by
    rw [paramKappa_def]
    have hfac : ω 1 * ω 4 * (ω 2 - 1) + (ω 2 - 1) * ω 4 * ω 5 =
        (ω 1 + ω 5) * ω 4 * (ω 2 - 1) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hk_add_ne hr₁_ne) hγ_sub
  rw [fullEq23Disc_def] at hs
  apply ext_state4
  · simp [fullVectorField_zero]
  · simp only [fullVectorField_one, mkState4_zero, mkState4_one, mkState4_two, mkState4_three,
      Pi.zero_apply]
    have hkey :
        (1 - ω 2) *
          (1 * 0 + ω 4 * ((paramKappa ω - ω 1 * ω 5 + s) /
            (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))) *
          (1 - 0 - (paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) = ω 5 := by
      have h1 :
          (1 - ω 2) *
            (1 * 0 + ω 4 * ((paramKappa ω - ω 1 * ω 5 + s) /
              (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))) *
            (1 - 0 - (paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) =
            (1 - ω 2) * ω 4 * ((paramKappa ω - ω 1 * ω 5) ^ 2 - s ^ 2) /
              (4 * paramKappa ω * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)) := by
        field_simp [hkappa_ne, hden2_ne]; ring
      rw [h1, hs, paramKappa_def]
      field_simp [hk₁_ne, hr₁_ne, hγ_sub, hk_add_ne]; ring
    calc
      (ω 3 * ω 2 * 0 + (1 - ω 2) * ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω))) *
          (1 * 0 + ω 4 * ((paramKappa ω - ω 1 * ω 5 + s) /
            (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))) *
          (1 - 0 - (paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) -
        ω 5 * ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω))
      _ = ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) *
          ((1 - ω 2) *
            (1 * 0 + ω 4 * ((paramKappa ω - ω 1 * ω 5 + s) /
              (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5)))) *
            (1 - 0 - (paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) - ω 5) := by ring
      _ = ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) * (ω 5 - ω 5) := by rw [hkey]
      _ = 0 := by ring
  · simp [fullVectorField_two]
  · simp only [fullVectorField_three, mkState4_one, mkState4_two, mkState4_three, Pi.zero_apply]
    have hden2_eq :
        paramKappa ω + (ω 2 - 1) * ω 4 * ω 5 = paramKappa ω * (ω 1 + ω 5) / ω 1 := by
      rw [paramKappa_def]; field_simp [hk₁_ne]
    have h3 :
        ω 1 * ((paramKappa ω + ω 1 * ω 5 + s) / (2 * paramKappa ω)) *
          (1 - 0 - (paramKappa ω - ω 1 * ω 5 + s) /
            (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5))) -
        ω 5 * ((paramKappa ω - ω 1 * ω 5 + s) /
          (2 * (paramKappa ω + (ω 2 - 1) * ω 4 * ω 5))) =
        (ω 1) ^ 2 * ((paramKappa ω + ω 1 * ω 5) ^ 2 + 4 * paramKappa ω * (ω 5) ^ 2 - s ^ 2) /
          (4 * (paramKappa ω) ^ 2 * (ω 1 + ω 5)) := by
      rw [hden2_eq]; field_simp [hkappa_ne, hk₁_ne, hk_add_ne]; ring
    rw [h3, hs]; ring

/-- Whenever $\omega \in \Omega$ and the mutant discriminant `fullEq23Disc ω` is nonnegative, the
mutant-only state $\mathbf{x}_2^*(\omega)$ is an exact equilibrium of the normalized four-variable
quasispecies system. -/
theorem fullVectorField_fullEq2_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hdisc : 0 ≤ fullEq23Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq2 ω) = 0 := by
  have hs : (-Real.sqrt (fullEq23Disc ω)) ^ 2 = fullEq23Disc ω := by
    rw [neg_sq, Real.sq_sqrt hdisc]
  simpa [fullEq2_def, sub_eq_add_neg] using
    fullVectorField_mutantBranch_eq_zero hω (-Real.sqrt (fullEq23Disc ω)) hs

/-- Whenever $\omega \in \Omega$ and the mutant discriminant `fullEq23Disc ω` is nonnegative, the
mutant-only state $\mathbf{x}_3^*(\omega)$ is an exact equilibrium of the normalized four-variable
quasispecies system. -/
theorem fullVectorField_fullEq3_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hdisc : 0 ≤ fullEq23Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq3 ω) = 0 := by
  have hs : (Real.sqrt (fullEq23Disc ω)) ^ 2 = fullEq23Disc ω := Real.sq_sqrt hdisc
  simpa [fullEq3_def] using
    fullVectorField_mutantBranch_eq_zero hω (Real.sqrt (fullEq23Disc ω)) hs

/-- Complete classification of equilibria on the master-free boundary $x_0 = 0$: for any
$\omega \in \Omega$ and any biologically feasible state $\mathbf{x} \in \mathcal{D}$ with
$x_0 = 0$ at which the normalized four-variable vector field vanishes, either
$\mathbf{x} = \mathbf{x}_1^*$ or `fullEq23Disc ω` is nonnegative and $\mathbf{x}$ equals one of
the mutant-only equilibria $\mathbf{x}_2^*(\omega)$ or $\mathbf{x}_3^*(\omega)$. -/
theorem eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero {ω : Fin 6 → ℝ} {x : Fin 4 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hx : x ∈ fullDomain) (hx0 : x 0 = 0)
    (hF : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0) :
    x = fullEq1 ∨ (0 ≤ fullEq23Disc ω ∧ (x = fullEq2 ω ∨ x = fullEq3 ω)) := by
  have hω' := hω
  rw [mem_paramDomainOmega_iff] at hω'
  rcases hω' with ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, hε_pos⟩
  have hx1_nonneg : 0 ≤ x 1 := ((mem_fullDomain_iff x).mp hx).2.1
  have hF1 := congrFun hF 1
  have hF2 := congrFun hF 2
  have hF3 := congrFun hF 3
  simp only [fullVectorField_one, fullVectorField_two, fullVectorField_three,
    Pi.zero_apply, hx0] at hF1 hF2 hF3
  have hε_ne : ω 5 ≠ 0 := ne_of_gt hε_pos
  have hx2 : x 2 = 0 := by
    have h0 : ω 5 * x 2 = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hε_ne
  rw [hx2] at hF1 hF3
  by_cases hx1 : x 1 = 0
  · left
    rw [hx1] at hF3
    have hx3 : x 3 = 0 := by
      have h0 : ω 5 * x 3 = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hε_ne
    rw [fullEq1_def]
    exact ext_state4 (by simpa using hx0) (by simpa using hx1) (by simpa using hx2)
      (by simpa using hx3)
  · right
    have hk_den_pos : 0 < ω 1 * x 1 + ω 5 := by positivity
    have hk_den_ne : ω 1 * x 1 + ω 5 ≠ 0 := ne_of_gt hk_den_pos
    have h1_red : (1 - ω 2) * (ω 4 * x 3) * (1 - x 1) - ω 5 = 0 := by
      have hprod : x 1 * ((1 - ω 2) * (ω 4 * x 3) * (1 - x 1) - ω 5) = 0 := by
        calc
          x 1 * ((1 - ω 2) * (ω 4 * x 3) * (1 - x 1) - ω 5) =
              (ω 3 * ω 2 * 0 + (1 - ω 2) * x 1) * (1 * 0 + ω 4 * x 3) * (1 - 0 - x 1) -
                ω 5 * x 1 := by ring
          _ = 0 := hF1
      exact (mul_eq_zero.mp hprod).resolve_left hx1
    have hx3_mul : (ω 1 * x 1 + ω 5) * x 3 = ω 1 * x 1 := by
      have h0 : ω 1 * x 1 - (ω 1 * x 1 + ω 5) * x 3 = 0 := by
        calc
          ω 1 * x 1 - (ω 1 * x 1 + ω 5) * x 3 =
              ω 1 * x 1 * (1 - 0 - x 3) - ω 5 * x 3 := by ring
          _ = 0 := hF3
      linarith
    have hquad :
        paramKappa ω * (x 1) ^ 2 - (paramKappa ω + ω 1 * ω 5) * x 1 - (ω 5) ^ 2 = 0 := by
      calc
        paramKappa ω * (x 1) ^ 2 - (paramKappa ω + ω 1 * ω 5) * x 1 - (ω 5) ^ 2 =
            (1 - ω 2) * ω 4 * (ω 1 * x 1) * (1 - x 1) - ω 5 * (ω 1 * x 1 + ω 5) := by
          rw [paramKappa_def]; ring
        _ = (1 - ω 2) * ω 4 * ((ω 1 * x 1 + ω 5) * x 3) * (1 - x 1) -
              ω 5 * (ω 1 * x 1 + ω 5) := by rw [hx3_mul]
        _ = (ω 1 * x 1 + ω 5) * ((1 - ω 2) * (ω 4 * x 3) * (1 - x 1) - ω 5) := by ring
        _ = 0 := by rw [h1_red, mul_zero]
    have hsq :
        (2 * paramKappa ω * x 1 - (paramKappa ω + ω 1 * ω 5)) ^ 2 = fullEq23Disc ω := by
      rw [fullEq23Disc_def]
      calc
        (2 * paramKappa ω * x 1 - (paramKappa ω + ω 1 * ω 5)) ^ 2 =
            4 * paramKappa ω *
                (paramKappa ω * (x 1) ^ 2 - (paramKappa ω + ω 1 * ω 5) * x 1 - (ω 5) ^ 2) +
              ((paramKappa ω + ω 1 * ω 5) ^ 2 + 4 * paramKappa ω * (ω 5) ^ 2) := by ring
        _ = (paramKappa ω + ω 1 * ω 5) ^ 2 + 4 * paramKappa ω * (ω 5) ^ 2 := by
          rw [hquad]; ring
    have hdisc : 0 ≤ fullEq23Disc ω := by
      rw [← hsq]
      exact sq_nonneg _
    refine ⟨hdisc, ?_⟩
    have hkappa_ne : paramKappa ω ≠ 0 := by
      rw [paramKappa_def]
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hk₁_pos) (ne_of_gt hr₁_pos))
        (sub_ne_zero.mpr (ne_of_lt hγ_lt))
    have hsq_sqrt :
        (2 * paramKappa ω * x 1 - (paramKappa ω + ω 1 * ω 5)) ^ 2 =
          (Real.sqrt (fullEq23Disc ω)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hdisc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt with hpos | hneg
    · right
      have hx1_eq : x 1 = fullEq3 ω 1 := by
        rw [fullEq3_one, eq_div_iff (mul_ne_zero two_ne_zero hkappa_ne)]
        linarith
      have hF_eq3 := congrFun (fullVectorField_fullEq3_eq_zero hω hdisc) 3
      simp only [fullVectorField_three, fullEq3_two, Pi.zero_apply, ← hx1_eq] at hF_eq3
      have hx3_eq : x 3 = fullEq3 ω 3 := by
        have hdiff : (ω 1 * x 1 + ω 5) * (x 3 - fullEq3 ω 3) = 0 := by
          calc
            (ω 1 * x 1 + ω 5) * (x 3 - fullEq3 ω 3) =
                (ω 1 * x 1 * (1 - 0 - fullEq3 ω 3) - ω 5 * fullEq3 ω 3) -
                  (ω 1 * x 1 * (1 - 0 - x 3) - ω 5 * x 3) := by ring
            _ = 0 - 0 := by rw [hF_eq3, hF3]
            _ = 0 := sub_self 0
        have hsub := (mul_eq_zero.mp hdiff).resolve_left hk_den_ne
        linarith
      exact ext_state4 (hx0.trans (fullEq3_zero ω).symm) hx1_eq
        (hx2.trans (fullEq3_two ω).symm) hx3_eq
    · left
      have hx1_eq : x 1 = fullEq2 ω 1 := by
        rw [fullEq2_one, eq_div_iff (mul_ne_zero two_ne_zero hkappa_ne)]
        linarith
      have hF_eq2 := congrFun (fullVectorField_fullEq2_eq_zero hω hdisc) 3
      simp only [fullVectorField_three, fullEq2_two, Pi.zero_apply, ← hx1_eq] at hF_eq2
      have hx3_eq : x 3 = fullEq2 ω 3 := by
        have hdiff : (ω 1 * x 1 + ω 5) * (x 3 - fullEq2 ω 3) = 0 := by
          calc
            (ω 1 * x 1 + ω 5) * (x 3 - fullEq2 ω 3) =
                (ω 1 * x 1 * (1 - 0 - fullEq2 ω 3) - ω 5 * fullEq2 ω 3) -
                  (ω 1 * x 1 * (1 - 0 - x 3) - ω 5 * x 3) := by ring
            _ = 0 - 0 := by rw [hF_eq2, hF3]
            _ = 0 := sub_self 0
        have hsub := (mul_eq_zero.mp hdiff).resolve_left hk_den_ne
        linarith
      exact ext_state4 (hx0.trans (fullEq2_zero ω).symm) hx1_eq
        (hx2.trans (fullEq2_two ω).symm) hx3_eq

/-! ### Biological admissibility of mutant-only equilibria $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ -/

/-- Critical degradation threshold
$\varepsilon_{\max}(\omega) =
\frac{\sqrt{k_1}\, r_1 (1 - \gamma)}{\sqrt{k_1} + 2\sqrt{r_1 (1 - \gamma)}}$
ensuring real and biologically admissible mutant-only equilibria $\mathbf{x}_{2,3}^*$. -/
noncomputable def fullEq23EpsThreshold (ω : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (ω 1) * ω 4 * (1 - ω 2) /
    (Real.sqrt (ω 1) + 2 * Real.sqrt (ω 4 * (1 - ω 2)))

theorem fullEq23EpsThreshold_def (ω : Fin 6 → ℝ) :
    fullEq23EpsThreshold ω =
      Real.sqrt (ω 1) * ω 4 * (1 - ω 2) /
        (Real.sqrt (ω 1) + 2 * Real.sqrt (ω 4 * (1 - ω 2))) := by
  rfl

/-- Along the balanced curve $4 r_1 (1 - \gamma) = k_1$ in $\Omega$, the degradation threshold
`fullEq23EpsThreshold ω` simplifies to $r_1 (1 - \gamma) / 2$. -/
theorem fullEq23EpsThreshold_eq_of_four_mul_eq {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hk₁ : 4 * ω 4 * (1 - ω 2) = ω 1) :
    fullEq23EpsThreshold ω = ω 4 * (1 - ω 2) / 2 := by
  rw [mem_paramDomainOmega_iff] at hω
  rcases hω with ⟨_, _, _, _, _, hγ_lt, _, _, hr₁_pos, _, _⟩
  have ha_pos : 0 < ω 4 * (1 - ω 2) := mul_pos hr₁_pos (sub_pos.mpr hγ_lt)
  have hsqrt_k₁ : Real.sqrt (ω 1) = 2 * Real.sqrt (ω 4 * (1 - ω 2)) := by
    have hk_eq : ω 1 = 2 ^ 2 * (ω 4 * (1 - ω 2)) := by linarith
    rw [hk_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [fullEq23EpsThreshold_def, hsqrt_k₁]
  have hne : Real.sqrt (ω 4 * (1 - ω 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
  field_simp [hne]; ring

/-- For $\omega \in \Omega$ satisfying $\varepsilon \le \varepsilon_{\max}(\omega)$, the
discriminant `fullEq23Disc ω` is nonnegative and both mutant-only equilibria $\mathbf{x}_2^*$ and
$\mathbf{x}_3^*$ have mutant genome and mutant RdRp coordinates strictly inside $(0, 1)$. -/
theorem fullEq23_bounds_of_eps_le_threshold {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hε : ω 5 ≤ fullEq23EpsThreshold ω) :
    0 ≤ fullEq23Disc ω ∧
      0 < fullEq2 ω 1 ∧ fullEq2 ω 1 < 1 ∧
      0 < fullEq2 ω 3 ∧ fullEq2 ω 3 < 1 ∧
      0 < fullEq3 ω 1 ∧ fullEq3 ω 1 < 1 ∧
      0 < fullEq3 ω 3 ∧ fullEq3 ω 3 < 1 := by
  have hω' := hω
  rw [mem_paramDomainOmega_iff] at hω'
  rcases hω' with ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, hε_pos⟩
  have h1γ_pos : 0 < 1 - ω 2 := sub_pos.mpr hγ_lt
  have ha_pos : 0 < ω 4 * (1 - ω 2) := mul_pos hr₁_pos h1γ_pos
  have hsk₁_pos : 0 < Real.sqrt (ω 1) := Real.sqrt_pos.mpr hk₁_pos
  have hsa_pos : 0 < Real.sqrt (ω 4 * (1 - ω 2)) := Real.sqrt_pos.mpr ha_pos
  have hden_thresh_pos : 0 < Real.sqrt (ω 1) + 2 * Real.sqrt (ω 4 * (1 - ω 2)) := by positivity
  rw [fullEq23EpsThreshold_def, le_div_iff₀ hden_thresh_pos] at hε
  have hfac1 :
      0 ≤ Real.sqrt (ω 1) * (ω 4 * (1 - ω 2) - ω 5) -
        2 * Real.sqrt (ω 4 * (1 - ω 2)) * ω 5 := by linarith
  have ha_sub_pos : 0 < ω 4 * (1 - ω 2) - ω 5 := by
    have hprod_pos : 0 < Real.sqrt (ω 1) * (ω 4 * (1 - ω 2) - ω 5) := by
      have hpos_term : 0 < 2 * Real.sqrt (ω 4 * (1 - ω 2)) * ω 5 := by positivity
      linarith
    exact pos_of_mul_pos_right hprod_pos (le_of_lt hsk₁_pos)
  have hfac2 :
      0 < Real.sqrt (ω 1) * (ω 4 * (1 - ω 2) - ω 5) +
        2 * Real.sqrt (ω 4 * (1 - ω 2)) * ω 5 := by positivity
  have hdisc_nonneg : 0 ≤ fullEq23Disc ω := by
    rw [fullEq23Disc_eq_mul_factors hω]; positivity
  have hdisc_lt_sq : fullEq23Disc ω < (ω 1 * ((1 - ω 2) * ω 4 - ω 5)) ^ 2 := by
    rw [fullEq23Disc_eq_radicand]
    have hpos_sub : 0 < 4 * ω 1 * (1 - ω 2) * ω 4 * (ω 5) ^ 2 := by positivity
    linarith
  have hmain_pos : 0 < ω 1 * ((1 - ω 2) * ω 4 - ω 5) := by
    have hcomm : (1 - ω 2) * ω 4 - ω 5 = ω 4 * (1 - ω 2) - ω 5 := by ring
    rw [hcomm]; positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (fullEq23Disc ω) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (fullEq23Disc ω) < ω 1 * ((1 - ω 2) * ω 4 - ω 5) := by
    calc
      Real.sqrt (fullEq23Disc ω) < Real.sqrt ((ω 1 * ((1 - ω 2) * ω 4 - ω 5)) ^ 2) :=
        Real.sqrt_lt_sqrt hdisc_nonneg hdisc_lt_sq
      _ = ω 1 * ((1 - ω 2) * ω 4 - ω 5) := Real.sqrt_sq (le_of_lt hmain_pos)
  have hden_x_pos : 0 < 2 * ω 4 * ω 1 * (1 - ω 2) := by positivity
  have hden_p_pos : 0 < 2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2) := by positivity
  rw [fullEq2_one_eq_pos_denom, fullEq2_three_eq_pos_denom,
    fullEq3_one_eq_pos_denom, fullEq3_three_eq_pos_denom]
  refine ⟨hdisc_nonneg,
    div_pos (by linarith) hden_x_pos,
    (div_lt_one hden_x_pos).mpr (by linarith [mul_pos hk₁_pos hε_pos]),
    div_pos (by linarith [mul_pos hk₁_pos hε_pos]) hden_p_pos,
    (div_lt_one hden_p_pos).mpr (by linarith [mul_pos hr₁_pos (mul_pos hε_pos h1γ_pos)]),
    div_pos (by linarith) hden_x_pos,
    (div_lt_one hden_x_pos).mpr (by linarith [mul_pos hk₁_pos hε_pos]),
    div_pos (by linarith [mul_pos hk₁_pos hε_pos]) hden_p_pos,
    (div_lt_one hden_p_pos).mpr (by linarith [mul_pos hr₁_pos (mul_pos hε_pos h1γ_pos)])⟩

/-- Sufficient three-case parameter conditions under which both mutant-only equilibria
$\mathbf{x}_2^*(\omega)$ and $\mathbf{x}_3^*(\omega)$ have nonnegative discriminant and lie inside
the bounded biologically feasible region $\mathcal{D}$ for $\omega \in \Omega$. -/
theorem prop2_fullEq2_and_fullEq3_mem_fullDomain {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega)
    (hcases :
      (4 * ω 4 * (1 - ω 2) < 1 ∧ 4 * ω 4 * (1 - ω 2) < ω 1 ∧
        ω 5 ≤ fullEq23EpsThreshold ω) ∨
      (1 < 4 * ω 4 * (1 - ω 2) ∧ ω 1 < 1 ∧
        ω 5 ≤ fullEq23EpsThreshold ω) ∨
      (4 * ω 4 * (1 - ω 2) = ω 1 ∧ ω 1 < 1 ∧
        ω 5 ≤ ω 4 * (1 - ω 2) / 2)) :
    0 ≤ fullEq23Disc ω ∧ fullEq2 ω ∈ fullDomain ∧ fullEq3 ω ∈ fullDomain := by
  have hε : ω 5 ≤ fullEq23EpsThreshold ω := by
    rcases hcases with ⟨_, _, hε⟩ | ⟨_, _, hε⟩ | ⟨hk₁, _, hε⟩
    · exact hε
    · exact hε
    · rw [fullEq23EpsThreshold_eq_of_four_mul_eq hω hk₁]
      exact hε
  rcases fullEq23_bounds_of_eps_le_threshold hω hε with
    ⟨hdisc, hx2_pos, hx2_lt, hp2_pos, hp2_lt, hx3_pos, hx3_lt, hp3_pos, hp3_lt⟩
  refine ⟨hdisc, ?_, ?_⟩
  · rw [mem_fullDomain_iff, fullEq2_zero, fullEq2_two]
    refine ⟨le_refl 0, le_of_lt hx2_pos, le_refl 0, le_of_lt hp2_pos, ?_, ?_⟩ <;> linarith
  · rw [mem_fullDomain_iff, fullEq3_zero, fullEq3_two]
    refine ⟨le_refl 0, le_of_lt hx3_pos, le_refl 0, le_of_lt hp3_pos, ?_, ?_⟩ <;> linarith

/-- Concrete rational parameter vector in $\Omega$ realizing the first admissibility regime
$4 r_1 (1 - \gamma) < 1$, $4 r_1 (1 - \gamma) < k_1$, and
$\varepsilon \le \varepsilon_{\max}(\omega)$. -/
noncomputable def mutantCase1Point : Fin 6 → ℝ :=
  mkParam6 (1 / 2) (9 / 16) (7 / 8) (1 / 10) (1 / 2) (1 / 100)

theorem mutantCase1Point_def :
    mutantCase1Point = mkParam6 (1 / 2) (9 / 16) (7 / 8) (1 / 10) (1 / 2) (1 / 100) := by
  rfl

/-- Joint non-vacuity of the first mutant-only admissibility regime on `mutantCase1Point`. -/
theorem mutantCase1Point_admissible :
    mutantCase1Point ∈ paramDomainOmega ∧
      4 * mutantCase1Point 4 * (1 - mutantCase1Point 2) < 1 ∧
      4 * mutantCase1Point 4 * (1 - mutantCase1Point 2) < mutantCase1Point 1 ∧
      mutantCase1Point 5 ≤ fullEq23EpsThreshold mutantCase1Point ∧
      fullEq2 mutantCase1Point ∈ fullDomain ∧
      fullEq3 mutantCase1Point ∈ fullDomain := by
  have hω : mutantCase1Point ∈ paramDomainOmega := by
    rw [mutantCase1Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  have hsk₁ : Real.sqrt (mutantCase1Point 1) = 3 / 4 := by
    have hk : mutantCase1Point 1 = (3 / 4 : ℝ) ^ 2 := by rw [mutantCase1Point_def]; norm_num
    rw [hk, Real.sqrt_sq (by norm_num)]
  have hsa : Real.sqrt (mutantCase1Point 4 * (1 - mutantCase1Point 2)) = 1 / 4 := by
    have ha : mutantCase1Point 4 * (1 - mutantCase1Point 2) = (1 / 4 : ℝ) ^ 2 := by
      rw [mutantCase1Point_def]; norm_num
    rw [ha, Real.sqrt_sq (by norm_num)]
  have hε : mutantCase1Point 5 ≤ fullEq23EpsThreshold mutantCase1Point := by
    rw [fullEq23EpsThreshold_def, hsk₁, hsa, mutantCase1Point_def]; norm_num
  have hc1 : 4 * mutantCase1Point 4 * (1 - mutantCase1Point 2) < 1 := by
    rw [mutantCase1Point_def]; norm_num
  have hc2 : 4 * mutantCase1Point 4 * (1 - mutantCase1Point 2) < mutantCase1Point 1 := by
    rw [mutantCase1Point_def]; norm_num
  have hmem := prop2_fullEq2_and_fullEq3_mem_fullDomain hω (Or.inl ⟨hc1, hc2, hε⟩)
  exact ⟨hω, hc1, hc2, hε, hmem.2.1, hmem.2.2⟩

/-- Concrete rational parameter vector in $\Omega$ realizing the second admissibility regime
$1 < 4 r_1 (1 - \gamma)$, $k_1 < 1$, and $\varepsilon \le \varepsilon_{\max}(\omega)$. -/
noncomputable def mutantCase2Point : Fin 6 → ℝ :=
  mkParam6 (1 / 2) (1 / 4) (1 / 4) (1 / 10) (3 / 4) (1 / 10)

theorem mutantCase2Point_def :
    mutantCase2Point = mkParam6 (1 / 2) (1 / 4) (1 / 4) (1 / 10) (3 / 4) (1 / 10) := by
  rfl

/-- Joint non-vacuity of the second mutant-only admissibility regime on `mutantCase2Point`. -/
theorem mutantCase2Point_admissible :
    mutantCase2Point ∈ paramDomainOmega ∧
      1 < 4 * mutantCase2Point 4 * (1 - mutantCase2Point 2) ∧
      mutantCase2Point 1 < 1 ∧
      mutantCase2Point 5 ≤ fullEq23EpsThreshold mutantCase2Point ∧
      fullEq2 mutantCase2Point ∈ fullDomain ∧
      fullEq3 mutantCase2Point ∈ fullDomain := by
  have hω : mutantCase2Point ∈ paramDomainOmega := by
    rw [mutantCase2Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  have hsk₁ : Real.sqrt (mutantCase2Point 1) = 1 / 2 := by
    have hk : mutantCase2Point 1 = (1 / 2 : ℝ) ^ 2 := by rw [mutantCase2Point_def]; norm_num
    rw [hk, Real.sqrt_sq (by norm_num)]
  have hsa : Real.sqrt (mutantCase2Point 4 * (1 - mutantCase2Point 2)) = 3 / 4 := by
    have ha : mutantCase2Point 4 * (1 - mutantCase2Point 2) = (3 / 4 : ℝ) ^ 2 := by
      rw [mutantCase2Point_def]; norm_num
    rw [ha, Real.sqrt_sq (by norm_num)]
  have hε : mutantCase2Point 5 ≤ fullEq23EpsThreshold mutantCase2Point := by
    rw [fullEq23EpsThreshold_def, hsk₁, hsa, mutantCase2Point_def]; norm_num
  have hc1 : 1 < 4 * mutantCase2Point 4 * (1 - mutantCase2Point 2) := by
    rw [mutantCase2Point_def]; norm_num
  have hc2 : mutantCase2Point 1 < 1 := by rw [mutantCase2Point_def]; norm_num
  have hmem := prop2_fullEq2_and_fullEq3_mem_fullDomain hω (Or.inr (Or.inl ⟨hc1, hc2, hε⟩))
  exact ⟨hω, hc1, hc2, hε, hmem.2.1, hmem.2.2⟩

/-- Concrete rational parameter vector in $\Omega$ realizing the third admissibility regime
$4 r_1 (1 - \gamma) = k_1 < 1$ and $\varepsilon \le r_1 (1 - \gamma) / 2$. -/
noncomputable def mutantCase3Point : Fin 6 → ℝ :=
  mkParam6 (1 / 2) (1 / 2) (3 / 4) (1 / 10) (1 / 2) (1 / 20)

theorem mutantCase3Point_def :
    mutantCase3Point = mkParam6 (1 / 2) (1 / 2) (3 / 4) (1 / 10) (1 / 2) (1 / 20) := by
  rfl

/-- Joint non-vacuity of the third mutant-only admissibility regime on `mutantCase3Point`. -/
theorem mutantCase3Point_admissible :
    mutantCase3Point ∈ paramDomainOmega ∧
      4 * mutantCase3Point 4 * (1 - mutantCase3Point 2) = mutantCase3Point 1 ∧
      mutantCase3Point 1 < 1 ∧
      mutantCase3Point 5 ≤ mutantCase3Point 4 * (1 - mutantCase3Point 2) / 2 ∧
      fullEq2 mutantCase3Point ∈ fullDomain ∧
      fullEq3 mutantCase3Point ∈ fullDomain := by
  have hω : mutantCase3Point ∈ paramDomainOmega := by
    rw [mutantCase3Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  have hc1 : 4 * mutantCase3Point 4 * (1 - mutantCase3Point 2) = mutantCase3Point 1 := by
    rw [mutantCase3Point_def]; norm_num
  have hc2 : mutantCase3Point 1 < 1 := by rw [mutantCase3Point_def]; norm_num
  have hε : mutantCase3Point 5 ≤ mutantCase3Point 4 * (1 - mutantCase3Point 2) / 2 := by
    rw [mutantCase3Point_def]; norm_num
  have hmem := prop2_fullEq2_and_fullEq3_mem_fullDomain hω (Or.inr (Or.inr ⟨hc1, hc2, hε⟩))
  exact ⟨hω, hc1, hc2, hε, hmem.2.1, hmem.2.2⟩

/-! ### Linearized Jacobian, characteristic polynomial, and stability spectrum -/

/-- The $4 \times 4$ lower-triangular Jacobian matrix $DF(\mathbf{x}_1^*)$ of the four-variable
quasispecies vector field at the extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$ with equal
genome and polymerase degradation rates $\varepsilon_p = \varepsilon$. -/
def fullJacobianEq1 (k₀ k₁ ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -ε | 1, 1 => -ε | 2, 0 => k₀ | 2, 2 => -ε | 3, 1 => k₁ | 3, 3 => -ε | _, _ => 0

theorem fullJacobianEq1_def (k₀ k₁ ε : ℝ) :
    fullJacobianEq1 k₀ k₁ ε =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -ε | 1, 1 => -ε | 2, 0 => k₀ | 2, 2 => -ε
        | 3, 1 => k₁ | 3, 3 => -ε | _, _ => 0 := by
  rfl

/-- Every diagonal entry of the Jacobian matrix $DF(\mathbf{x}_1^*)$ equals $-\varepsilon$. -/
@[simp, grind =]
theorem fullJacobianEq1_diag (k₀ k₁ ε : ℝ) (i : Fin 4) :
    fullJacobianEq1 k₀ k₁ ε i i = -ε := by
  fin_cases i <;> rfl

/-- Every entry strictly above the main diagonal of $DF(\mathbf{x}_1^*)$ vanishes, so the
transpose $(DF(\mathbf{x}_1^*))^{\mathsf{T}}$ is block-triangular with respect to `id`. -/
theorem fullJacobianEq1_upper_zero (k₀ k₁ ε : ℝ) :
    (Matrix.transpose (fullJacobianEq1 k₀ k₁ ε)).BlockTriangular id := by
  intro i j hij
  change fullJacobianEq1 k₀ k₁ ε j i = 0
  fin_cases i <;> fin_cases j <;> simp_all [fullJacobianEq1_def]

/-- The trace of $DF(\mathbf{x}_1^*)$ equals $-4\varepsilon$. -/
@[simp, grind =]
theorem trace_fullJacobianEq1 (k₀ k₁ ε : ℝ) :
    Matrix.trace (fullJacobianEq1 k₀ k₁ ε) = -4 * ε := by
  simp [Matrix.trace, Fin.sum_univ_four, fullJacobianEq1_def]
  ring

@[simp, grind =]
lemma fullJacobianEq1_mulVec_zero (k₀ k₁ ε : ℝ) (v : Fin 4 → ℝ) :
    (fullJacobianEq1 k₀ k₁ ε).mulVec v 0 = -ε * v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fullJacobianEq1_def]

@[simp, grind =]
lemma fullJacobianEq1_mulVec_one (k₀ k₁ ε : ℝ) (v : Fin 4 → ℝ) :
    (fullJacobianEq1 k₀ k₁ ε).mulVec v 1 = -ε * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fullJacobianEq1_def]

@[simp, grind =]
lemma fullJacobianEq1_mulVec_two (k₀ k₁ ε : ℝ) (v : Fin 4 → ℝ) :
    (fullJacobianEq1 k₀ k₁ ε).mulVec v 2 = k₀ * v 0 - ε * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fullJacobianEq1_def]
  ring

@[simp, grind =]
lemma fullJacobianEq1_mulVec_three (k₀ k₁ ε : ℝ) (v : Fin 4 → ℝ) :
    (fullJacobianEq1 k₀ k₁ ε).mulVec v 3 = k₁ * v 1 - ε * v 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fullJacobianEq1_def]
  ring

/-- Fréchet derivative of the non-delayed four-variable quasispecies vector field at the
extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0, 0)$. -/
theorem hasFDerivAt_fullVectorField_fullEq1 (r₀ r₁ μ γ k₀ k₁ ε : ℝ) :
    HasFDerivAt (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        match i with
        | 0 => -ε • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
        | 1 => -ε • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)
        | 2 => k₀ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) -
            ε • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)
        | 3 => k₁ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) -
            ε • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4))
      fullEq1 := by
  rw [hasFDerivAt_pi']
  intro i
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) fullEq1
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) fullEq1
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) fullEq1
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) fullEq1
  have hB := (hp2.const_mul r₀).add (hp3.const_mul r₁)
  have hC := ((hasFDerivAt_const (1 : ℝ) fullEq1).sub hp0).sub hp1
  have hP := ((hasFDerivAt_const (1 : ℝ) fullEq1).sub hp2).sub hp3
  fin_cases i
  · have hi : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    simp only [hi, fullVectorField_zero]
    convert (((hp0.const_mul ((1 - μ) * γ)).mul hB).mul hC).sub (hp0.const_mul ε) using 1
    ext v; simp
  · have hi : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    simp only [hi, fullVectorField_one]
    have hA := (hp0.const_mul (μ * γ)).add (hp1.const_mul (1 - γ))
    convert ((hA.mul hB).mul hC).sub (hp1.const_mul ε) using 1
    ext v; simp
  · have hi : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    simp only [hi, fullVectorField_two]
    convert ((hp0.const_mul k₀).mul hP).sub (hp2.const_mul ε) using 1
    ext v; simp
  · have hi : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    simp only [hi, fullVectorField_three]
    convert ((hp1.const_mul k₁).mul hP).sub (hp3.const_mul ε) using 1
    ext v; simp

/-- The continuous linear Fréchet derivative of `fullVectorField` at `fullEq1` acts by
matrix-vector multiplication with `fullJacobianEq1 k₀ k₁ ε`. -/
theorem fderiv_fullVectorField_fullEq1_apply (r₀ r₁ μ γ k₀ k₁ ε : ℝ) (v : Fin 4 → ℝ) :
    fderiv ℝ (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε) fullEq1 v =
      (fullJacobianEq1 k₀ k₁ ε).mulVec v := by
  rw [(hasFDerivAt_fullVectorField_fullEq1 r₀ r₁ μ γ k₀ k₁ ε).fderiv]
  apply ext_state4 <;> simp

/-- The characteristic polynomial of the Jacobian matrix $DF(\mathbf{x}_1^*)$ equals
$(X + \varepsilon)^4$, ruling out non-real complex eigenvalues and showing that $-\varepsilon$ has
algebraic multiplicity $4$. -/
theorem charpoly_fullJacobianEq1 (k₀ k₁ ε : ℝ) :
    (fullJacobianEq1 k₀ k₁ ε).charpoly = (Polynomial.X + Polynomial.C ε) ^ 4 := by
  rw [← Matrix.charpoly_transpose,
    Matrix.charpoly_of_isUpperTriangular _ (fullJacobianEq1_upper_zero k₀ k₁ ε)]
  simp [Matrix.transpose_apply, fullJacobianEq1_diag, sub_neg_eq_add, pow_succ, mul_assoc]

/-- Matrix-vector characterization of the eigenvalue spectrum of $DF(\mathbf{x}_1^*)$: a scalar
$\lambda \in \mathbb{R}$ admits a nonzero eigenvector if and only if $\lambda = -\varepsilon$. -/
theorem fullJacobianEq1_eigenvalue_iff (k₀ k₁ ε μ_eig : ℝ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (fullJacobianEq1 k₀ k₁ ε).mulVec v = μ_eig • v) ↔
      μ_eig = -ε := by
  constructor
  · rintro ⟨v, hv_ne, hv_eq⟩
    by_contra hne
    have h0 := congrFun hv_eq 0
    have h1 := congrFun hv_eq 1
    have h2 := congrFun hv_eq 2
    have h3 := congrFun hv_eq 3
    rw [fullJacobianEq1_mulVec_zero, Pi.smul_apply, smul_eq_mul] at h0
    rw [fullJacobianEq1_mulVec_one, Pi.smul_apply, smul_eq_mul] at h1
    rw [fullJacobianEq1_mulVec_two, Pi.smul_apply, smul_eq_mul] at h2
    rw [fullJacobianEq1_mulVec_three, Pi.smul_apply, smul_eq_mul] at h3
    have hsub : μ_eig + ε ≠ 0 := fun h ↦ hne (by linarith)
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp (show (μ_eig + ε) * v 0 = 0 by linarith)).resolve_left hsub
    have hv1 : v 1 = 0 :=
      (mul_eq_zero.mp (show (μ_eig + ε) * v 1 = 0 by linarith)).resolve_left hsub
    rw [hv0] at h2
    rw [hv1] at h3
    have hv2 : v 2 = 0 :=
      (mul_eq_zero.mp (show (μ_eig + ε) * v 2 = 0 by linarith)).resolve_left hsub
    have hv3 : v 3 = 0 :=
      (mul_eq_zero.mp (show (μ_eig + ε) * v 3 = 0 by linarith)).resolve_left hsub
    exact hv_ne (ext_state4 hv0 hv1 hv2 hv3)
  · rintro rfl
    refine ⟨mkState4 0 0 1 0, fun h ↦ by have h2 := congrFun h 2; simp at h2, ?_⟩
    apply ext_state4 <;> simp

/-- Endomorphism eigenvalue characterization for the Fréchet derivative at $\mathbf{x}_1^*$:
`μ_eig` is an eigenvalue of the linearized vector field at $\mathbf{x}_1^*$ if and only if
$\mu_{\mathrm{eig}} = -\varepsilon$. -/
theorem hasEigenvalue_fderiv_fullVectorField_fullEq1_iff
    (r₀ r₁ μ γ k₀ k₁ ε μ_eig : ℝ) :
    Module.End.HasEigenvalue
        (fderiv ℝ (fullVectorField r₀ r₁ μ γ k₀ k₁ ε ε) fullEq1).toLinearMap μ_eig ↔
      μ_eig = -ε := by
  rw [← fullJacobianEq1_eigenvalue_iff k₀ k₁ ε μ_eig]
  constructor
  · intro heig
    rcases heig.exists_hasEigenvector with ⟨v, hv⟩
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    refine ⟨v, hv.2, ?_⟩
    simpa [fderiv_fullVectorField_fullEq1_apply] using hv.1
  · rintro ⟨v, hv_ne, hv_eq⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) (Module.End.hasEigenvector_iff.mpr ⟨?_, hv_ne⟩)
    rw [Module.End.mem_eigenspace_iff]
    simpa [fderiv_fullVectorField_fullEq1_apply] using hv_eq

/-- For every $\omega \in \Omega$, every eigenvalue of the linearized vector field at the
extinction equilibrium $\mathbf{x}_1^*$ is strictly negative ($\mu_{\mathrm{eig}} = -\varepsilon <
0$), so $\mathbf{x}_1^*$ is a locally asymptotically stable sink across all of $\Omega$. -/
theorem hasEigenvalue_fderiv_fullVectorField_fullEq1_neg {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) {μ_eig : ℝ}
    (heig : Module.End.HasEigenvalue
      (fderiv ℝ (fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5))
        fullEq1).toLinearMap μ_eig) :
    μ_eig < 0 := by
  rw [hasEigenvalue_fderiv_fullVectorField_fullEq1_iff] at heig
  rw [mem_paramDomainOmega_iff] at hω
  linarith

/-- Closed-form identity for the transverse master-sequence directional derivative
$(1 - \mu)\gamma r_1 p_1^* (1 - x_1^*) - \varepsilon =
\frac{\varepsilon(1 + \gamma(\mu - 2))}{\gamma - 1}$ evaluated at both mutant-only equilibria
$\mathbf{x}_2^*(\omega)$ and $\mathbf{x}_3^*(\omega)$. -/
theorem fullEq23_transverse_eigenvalue_eq {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hdisc : 0 ≤ fullEq23Disc ω) :
    ((1 - ω 3) * ω 2 * (ω 4 * fullEq2 ω 3) * (1 - fullEq2 ω 1) - ω 5 =
      ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1)) ∧
    ((1 - ω 3) * ω 2 * (ω 4 * fullEq3 ω 3) * (1 - fullEq3 ω 1) - ω 5 =
      ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1)) := by
  rw [mem_paramDomainOmega_iff] at hω
  rcases hω with ⟨_, _, hk₁_pos, _, _, hγ_lt, _, _, hr₁_pos, _, hε_pos⟩
  have h1γ_ne : 1 - ω 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ_lt)
  have hγ1_ne : ω 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hγ_lt)
  have hk₁_ne : ω 1 ≠ 0 := ne_of_gt hk₁_pos
  have hr₁_ne : ω 4 ≠ 0 := ne_of_gt hr₁_pos
  have hk_add_ne : ω 1 + ω 5 ≠ 0 := ne_of_gt (add_pos hk₁_pos hε_pos)
  have hprod : ∀ s : ℝ, s ^ 2 = fullEq23Disc ω →
      (1 - ω 3) * ω 2 *
        (ω 4 * ((ω 1 * ((1 - ω 2) * ω 4 + ω 5) + s) /
          (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2)))) *
        (1 - (ω 1 * ((1 - ω 2) * ω 4 - ω 5) + s) / (2 * ω 4 * ω 1 * (1 - ω 2))) - ω 5 =
      ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1) := by
    intro s hs
    have h1 :
        ω 4 * ((ω 1 * ((1 - ω 2) * ω 4 + ω 5) + s) /
            (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2))) *
          (1 - (ω 1 * ((1 - ω 2) * ω 4 - ω 5) + s) / (2 * ω 4 * ω 1 * (1 - ω 2))) =
        ((ω 1 * ((1 - ω 2) * ω 4 + ω 5)) ^ 2 - s ^ 2) /
          (4 * ω 4 * ω 1 * (ω 1 + ω 5) * (1 - ω 2) ^ 2) := by
      field_simp [hr₁_ne, hk₁_ne, hk_add_ne, h1γ_ne]; ring
    have h2 :
        ω 4 * ((ω 1 * ((1 - ω 2) * ω 4 + ω 5) + s) /
            (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2))) *
          (1 - (ω 1 * ((1 - ω 2) * ω 4 - ω 5) + s) / (2 * ω 4 * ω 1 * (1 - ω 2))) =
        ω 5 / (1 - ω 2) := by
      rw [h1, hs, fullEq23Disc_eq_radicand]
      field_simp [hr₁_ne, hk₁_ne, hk_add_ne, h1γ_ne]; ring
    calc
      (1 - ω 3) * ω 2 *
          (ω 4 * ((ω 1 * ((1 - ω 2) * ω 4 + ω 5) + s) /
            (2 * ω 4 * (ω 1 + ω 5) * (1 - ω 2)))) *
          (1 - (ω 1 * ((1 - ω 2) * ω 4 - ω 5) + s) / (2 * ω 4 * ω 1 * (1 - ω 2))) - ω 5
      _ = (1 - ω 3) * ω 2 * (ω 5 / (1 - ω 2)) - ω 5 := by rw [← h2]; ring
      _ = ω 5 * (1 + ω 2 * (ω 3 - 2)) / (ω 2 - 1) := by field_simp [h1γ_ne, hγ1_ne]; ring
  rw [fullEq2_one_eq_pos_denom, fullEq2_three_eq_pos_denom,
    fullEq3_one_eq_pos_denom, fullEq3_three_eq_pos_denom]
  refine ⟨hprod (Real.sqrt (fullEq23Disc ω)) (Real.sq_sqrt hdisc), ?_⟩
  simpa [sub_eq_add_neg] using
    hprod (-Real.sqrt (fullEq23Disc ω)) (by rw [neg_sq, Real.sq_sqrt hdisc])

/-- Representative rational parameter point
$\omega = (3/5, 1/2, 3/5, 7/10, 7/10, 1/10) \in \Omega$ in the error-catastrophe stability
regime where $\gamma < (2 - \mu)^{-1}$. -/
noncomputable def zone3Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (3 / 5) (7 / 10) (7 / 10) (1 / 10)

theorem zone3Point_def :
    zone3Point = mkParam6 (3 / 5) (1 / 2) (3 / 5) (7 / 10) (7 / 10) (1 / 10) := by
  rfl

/-- Representative rational parameter point
$\omega = (3/5, 1/2, 3/5, 1/10, 7/10, 1/10) \in \Omega$ across the transcritical bifurcation
boundary where $\gamma > (2 - \mu)^{-1}$. -/
noncomputable def zone4Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (3 / 5) (1 / 10) (7 / 10) (1 / 10)

theorem zone4Point_def :
    zone4Point = mkParam6 (3 / 5) (1 / 2) (3 / 5) (1 / 10) (7 / 10) (1 / 10) := by
  rfl

/-- Shared coordinate evaluation for parameter vectors with $k_1 = 1/2$, $\gamma = 3/5$,
$r_1 = 7/10$, and $\varepsilon = 1/10$: $\mathbf{x}_2^* = (0, 1/2, 0, 5/7) \in \mathcal{D}$ and
$\mathbf{x}_3^* = (0, 1/7, 0, 5/12) \in \mathcal{D}$. -/
private lemma fullEq23_coords_of_benchmark {ω : Fin 6 → ℝ} (hk₁ : ω 1 = 1 / 2)
    (hγ : ω 2 = 3 / 5) (hr₁ : ω 4 = 7 / 10) (hε : ω 5 = 1 / 10) :
    fullEq2 ω = mkState4 0 (1 / 2) 0 (5 / 7) ∧
      fullEq3 ω = mkState4 0 (1 / 7) 0 (5 / 12) ∧
      fullEq2 ω ∈ fullDomain ∧ fullEq3 ω ∈ fullDomain := by
  have hsqrt : Real.sqrt (fullEq23Disc ω) = 1 / 20 := by
    have hd : fullEq23Disc ω = (1 / 20 : ℝ) ^ 2 := by
      rw [fullEq23Disc_def, paramKappa_def, hk₁, hγ, hr₁, hε]; norm_num
    rw [hd, Real.sqrt_sq (by norm_num)]
  have heq2 : fullEq2 ω = mkState4 0 (1 / 2) 0 (5 / 7) := by
    apply ext_state4
    · simp
    · rw [fullEq2_one, hsqrt, paramKappa_def, hk₁, hγ, hr₁, hε]; norm_num
    · simp
    · rw [fullEq2_three, hsqrt, paramKappa_def, hk₁, hγ, hr₁, hε]; norm_num
  have heq3 : fullEq3 ω = mkState4 0 (1 / 7) 0 (5 / 12) := by
    apply ext_state4
    · simp
    · rw [fullEq3_one, hsqrt, paramKappa_def, hk₁, hγ, hr₁, hε]; norm_num
    · simp
    · rw [fullEq3_three, hsqrt, paramKappa_def, hk₁, hγ, hr₁, hε]; norm_num
  refine ⟨heq2, heq3, ?_, ?_⟩ <;> [rw [heq2]; rw [heq3]] <;>
    rw [mkState4_mem_fullDomain_iff] <;> norm_num

/-- At `zone3Point`, both mutant-only equilibria lie in $\mathcal{D}$ with exact coordinates
$\mathbf{x}_2^* = (0, 1/2, 0, 5/7)$ and $\mathbf{x}_3^* = (0, 1/7, 0, 5/12)$, and the transverse
master-sequence eigenvalue is strictly negative at $-11/200 < 0$. -/
theorem zone3Point_mutant_stability :
    zone3Point ∈ paramDomainOmega ∧
      fullEq2 zone3Point = mkState4 0 (1 / 2) 0 (5 / 7) ∧
      fullEq3 zone3Point = mkState4 0 (1 / 7) 0 (5 / 12) ∧
      fullEq2 zone3Point ∈ fullDomain ∧
      fullEq3 zone3Point ∈ fullDomain ∧
      (1 - zone3Point 3) * zone3Point 2 * (zone3Point 4 * fullEq2 zone3Point 3) *
        (1 - fullEq2 zone3Point 1) - zone3Point 5 = -11 / 200 := by
  have hω : zone3Point ∈ paramDomainOmega := by
    rw [zone3Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  rcases fullEq23_coords_of_benchmark (ω := zone3Point)
      (by simp [zone3Point_def]) (by simp [zone3Point_def])
      (by simp [zone3Point_def]) (by simp [zone3Point_def]) with
    ⟨heq2, heq3, h2dom, h3dom⟩
  refine ⟨hω, heq2, heq3, h2dom, h3dom, ?_⟩
  rw [heq2, zone3Point_def]; norm_num

/-- At `zone4Point`, both mutant-only equilibria lie in $\mathcal{D}$ with exact coordinates
$\mathbf{x}_2^* = (0, 1/2, 0, 5/7)$ and $\mathbf{x}_3^* = (0, 1/7, 0, 5/12)$, while the transverse
master-sequence eigenvalue flips sign to $+7/200 > 0$. -/
theorem zone4Point_mutant_instability :
    zone4Point ∈ paramDomainOmega ∧
      fullEq2 zone4Point = mkState4 0 (1 / 2) 0 (5 / 7) ∧
      fullEq3 zone4Point = mkState4 0 (1 / 7) 0 (5 / 12) ∧
      fullEq2 zone4Point ∈ fullDomain ∧
      fullEq3 zone4Point ∈ fullDomain ∧
      (1 - zone4Point 3) * zone4Point 2 * (zone4Point 4 * fullEq2 zone4Point 3) *
        (1 - fullEq2 zone4Point 1) - zone4Point 5 = 7 / 200 := by
  have hω : zone4Point ∈ paramDomainOmega := by
    rw [zone4Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  rcases fullEq23_coords_of_benchmark (ω := zone4Point)
      (by simp [zone4Point_def]) (by simp [zone4Point_def])
      (by simp [zone4Point_def]) (by simp [zone4Point_def]) with
    ⟨heq2, heq3, h2dom, h3dom⟩
  refine ⟨hω, heq2, heq3, h2dom, h3dom, ?_⟩
  rw [heq2, zone4Point_def]; norm_num

end Papers.arxiv_2609_13310

end
