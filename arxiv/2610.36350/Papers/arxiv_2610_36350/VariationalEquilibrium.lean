module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Variational Equilibrium and Coupled Multiplier Iteration

This module formalizes `\label{rem:nonconvex}`, `\label{ssec:gnep}` (`\label{prop:ve-exists}`),
`\label{ssec:ve-conv}` (`\label{prop:r-mono}`, `\label{thm:ve-rate}`), and `\label{app:proofs}` of
`arXiv:2610.36350v2` (`research_v2.tex`):

1. **Non-quasiconvexity, efficiency gradient, and variational equilibrium
   (`\label{rem:nonconvex}`, `\label{eq:vi}`, `\label{prop:ve-exists}`)**:
   non-quasiconvexity witness (`exists_regular_not_quasiconvexOn_efficiency`), exact quotient
   gradient `AgentParams.efficiencyGrad` (`hasFDerivAt_efficiency_innerSL`), VE existence and
   uniqueness (`MultiAgentModel.exists_variationalEquilibrium`,
   `MultiAgentModel.unique_variationalEquilibrium_of_strictlyMonotone`), VE-to-GNEP bridge under
   pseudoconvexity (`MultiAgentModel.isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex`),
   and non-convex VE-vs-GNEP counterexample (`exists_ve_not_gnep_of_nonconvex_efficiency`).
2. **Aggregate risk monotonicity and scalar complementarity (`\label{eq:mu-system}`,
   `\label{prop:r-mono}`)**: antitonicity (`MultiAgentModel.aggregateRiskResidual_antitone`),
   strict decrease (`MultiAgentModel.aggregateRiskResidual_strict_lt_of_interior`),
   continuity and complementarity root existence under unique best responses + Slater feasibility
   (`MultiAgentModel.exists_complementaritySol_of_unique_bestResponse`), and jump-discontinuity
   counterexample (`exists_regular_no_complementaritySol_of_jump`).
3. **Coupled VE convergence (`\label{thm:ve-rate}(a)`)**: `R`-linear contraction and optimal step
   size of projected pseudo-gradient iteration (`MultiAgentModel.ve_projected_iteration_rate`,
   `ve_projected_iteration_contraction`). (See `MultiplierIteration.lean` for
   `\label{thm:ve-rate}(b)` bisection and scalar Newton convergence.)

## Main declarations

- `Papers.«arxiv-2610.36350».exists_regular_not_quasiconvexOn_efficiency`,
  `Papers.«arxiv-2610.36350».exists_ve_not_gnep_of_nonconvex_efficiency`.
- `Papers.«arxiv-2610.36350».AgentParams.efficiencyGrad`,
  `Papers.«arxiv-2610.36350».AgentParams.hasFDerivAt_efficiency_innerSL`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.pseudoGradient`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.IsVariationalEquilibrium`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.exists_variationalEquilibrium`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.unique_variationalEquilibrium_of_strictlyMonotone`,
  `MultiAgentModel.isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex`.
- `Papers.«arxiv-2610.36350».MultiAgentModel.aggregateRiskResidual_antitone`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.aggregateRiskResidual_strict_lt_of_interior`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.exists_complementaritySol_and_unique_binding`,
  `Papers.«arxiv-2610.36350».MultiAgentModel.exists_complementaritySol_of_unique_bestResponse`,
  `Papers.«arxiv-2610.36350».exists_regular_no_complementaritySol_of_jump`.
- `Papers.«arxiv-2610.36350».MultiAgentModel.ve_projected_iteration_rate`,
  `Papers.«arxiv-2610.36350».ve_projected_iteration_contraction`.

## Source correspondence

- `\label{rem:nonconvex}`: `exists_regular_not_quasiconvexOn_efficiency`.
- `\label{eq:vi}`, `\label{prop:ve-exists}`: `MultiAgentModel.IsVariationalEquilibrium`,
  `MultiAgentModel.exists_variationalEquilibrium`,
  `MultiAgentModel.unique_variationalEquilibrium_of_strictlyMonotone`,
  `MultiAgentModel.isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex`,
  `exists_ve_not_gnep_of_nonconvex_efficiency`.
- `\label{eq:mu-system}`, `\label{prop:r-mono}`: `MultiAgentModel.aggregateRiskResidual_antitone`,
  `MultiAgentModel.aggregateRiskResidual_strict_lt_of_interior`,
  `MultiAgentModel.exists_complementaritySol_and_unique_binding`,
  `MultiAgentModel.exists_complementaritySol_of_unique_bestResponse`,
  `exists_regular_no_complementaritySol_of_jump`.
- `\label{thm:ve-rate}(a)`: `MultiAgentModel.ve_projected_iteration_rate`,
  `ve_projected_iteration_contraction`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

/-! ### Gradients of Quadratic-Fractional Efficiency and Variational Equilibrium -/

section EfficiencyGradientAndVE

/-- Symmetrized linear action `(A + Aᵀ) x` giving the Euclidean gradient of `quadForm A`. -/
def symmMulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (A + Aᵀ).toEuclideanLin x

/-- Definitional unfolding of `symmMulVec`. -/
lemma symmMulVec_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    symmMulVec A = fun x ↦ (A + Aᵀ).toEuclideanLin x := by rfl

@[grind =]
lemma symmMulVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    symmMulVec A x = (A + Aᵀ).toEuclideanLin x := by rfl

/-- Fréchet derivative of `quadForm A` on `EuclideanSpace ℝ (Fin d)`:
`HasFDerivAt (quadForm A) (innerSL ℝ ((A + Aᵀ) x)) x`. -/
theorem hasFDerivAt_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadForm A) (innerSL ℝ (symmMulVec A x)) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hquad : quadForm A = fun z ↦ inner ℝ z (L z) := by ext z; simp [quadForm_apply, L]
  rw [hquad]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ z (L z))
      ((innerSL ℝ x).comp L + (innerSL ℝ (L x)).comp (ContinuousLinearMap.id ℝ _)) x := by
    have hb := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt
      (x, L x)
    refine (hb.comp x ((hasFDerivAt_id x).prodMk L.hasFDerivAt)).congr_fderiv ?_
    ext v; simp [real_inner_comm]
  refine hf.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, symmMulVec_apply, map_add, LinearMap.add_apply, L,
    LinearMap.coe_toContinuousLinearMap']
  linarith [Matrix.inner_toEuclideanLin_eq_inner_transpose A x v]

namespace AgentParams

variable {d : ℕ} (p : AgentParams d)

/-- Euclidean gradient `∇N(x) = (Σ + Σᵀ) x + a` of `p.riskNumerator`. -/
def numGrad (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  symmMulVec p.sigma x + p.numLin

/-- Definitional unfolding of `AgentParams.numGrad`. -/
lemma numGrad_def : p.numGrad = fun x ↦ symmMulVec p.sigma x + p.numLin := by rfl

@[grind =]
lemma numGrad_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.numGrad x = symmMulVec p.sigma x + p.numLin := by rfl

/-- Euclidean gradient `∇D(x) = (H + Hᵀ) x + c` of `p.costDenominator`. -/
def denGrad (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  symmMulVec p.costMat x + p.denLin

/-- Definitional unfolding of `AgentParams.denGrad`. -/
lemma denGrad_def : p.denGrad = fun x ↦ symmMulVec p.costMat x + p.denLin := by rfl

@[grind =]
lemma denGrad_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.denGrad x = symmMulVec p.costMat x + p.denLin := by rfl

/-- Euclidean gradient `∇φ(x) = (D(x) • ∇N(x) - N(x) • ∇D(x)) / D(x)²` of `p.efficiency`. -/
def efficiencyGrad (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (p.costDenominator x ^ 2)⁻¹ •
    (p.costDenominator x • p.numGrad x - p.riskNumerator x • p.denGrad x)

/-- Definitional unfolding of `AgentParams.efficiencyGrad`. -/
lemma efficiencyGrad_def :
    p.efficiencyGrad = fun x ↦
      (p.costDenominator x ^ 2)⁻¹ •
        (p.costDenominator x • p.numGrad x - p.riskNumerator x • p.denGrad x) := by rfl

@[grind =]
lemma efficiencyGrad_apply (x : EuclideanSpace ℝ (Fin d)) :
    p.efficiencyGrad x =
      (p.costDenominator x ^ 2)⁻¹ •
        (p.costDenominator x • p.numGrad x - p.riskNumerator x • p.denGrad x) := by rfl

/-- Fréchet derivative of `p.riskNumerator` at `x`. -/
theorem hasFDerivAt_riskNumerator (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt p.riskNumerator (innerSL ℝ (p.numGrad x)) x := by
  rw [riskNumerator_def]
  refine (((hasFDerivAt_quadForm p.sigma x).add
    (innerSL ℝ p.numLin).hasFDerivAt).add_const p.numConst).congr_fderiv ?_
  ext v; simp [numGrad]

/-- Fréchet derivative of `p.costDenominator` at `x`. -/
theorem hasFDerivAt_costDenominator (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt p.costDenominator (innerSL ℝ (p.denGrad x)) x := by
  rw [costDenominator_def]
  refine (((hasFDerivAt_quadForm p.costMat x).add
    (innerSL ℝ p.denLin).hasFDerivAt).add_const p.denConst).congr_fderiv ?_
  ext v; simp [denGrad]

/-- **Quotient Fréchet derivative of `p.efficiency`**: wherever `p.costDenominator x ≠ 0`,
`HasFDerivAt p.efficiency (innerSL ℝ (p.efficiencyGrad x)) x`. -/
theorem hasFDerivAt_efficiency_innerSL {x : EuclideanSpace ℝ (Fin d)}
    (hD : p.costDenominator x ≠ 0) :
    HasFDerivAt p.efficiency (innerSL ℝ (p.efficiencyGrad x)) x := by
  have heq : p.efficiency = fun z ↦ p.riskNumerator z * (p.costDenominator z)⁻¹ := by
    ext z; simp [efficiency_apply, div_eq_mul_inv]
  rw [heq]
  have hinv1 : HasFDerivAt (Inv.inv : ℝ → ℝ)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(p.costDenominator x ^ 2)⁻¹))
      (p.costDenominator x) := (hasDerivAt_inv hD).hasFDerivAt
  have hinv_comp := hinv1.comp x (p.hasFDerivAt_costDenominator x)
  refine ((p.hasFDerivAt_riskNumerator x).mul hinv_comp).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, innerSL_apply_apply,
    efficiencyGrad_apply, real_inner_smul_left, inner_sub_left, smul_eq_mul, Function.comp_apply]
  field_simp [hD]; ring

/-- Continuity of `efficiencyGrad` on any set where `costDenominator ≠ 0`. -/
theorem continuousOn_efficiencyGrad {S : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ∀ x ∈ S, p.costDenominator x ≠ 0) :
    ContinuousOn p.efficiencyGrad S := by
  have hnumG : Continuous p.numGrad := by
    rw [numGrad_def]; simp_rw [symmMulVec_apply]
    exact (p.sigma + p.sigmaᵀ).toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
  have hdenG : Continuous p.denGrad := by
    rw [denGrad_def]; simp_rw [symmMulVec_apply]
    exact (p.costMat + p.costMatᵀ).toEuclideanLin.continuous_of_finiteDimensional.add
      continuous_const
  have hvec : Continuous (fun x ↦ p.costDenominator x • p.numGrad x -
      p.riskNumerator x • p.denGrad x) :=
    (p.continuous_costDenominator.smul hnumG).sub (p.continuous_riskNumerator.smul hdenG)
  have hinv : ContinuousOn (fun x ↦ (p.costDenominator x ^ 2)⁻¹) S :=
    (p.continuous_costDenominator.pow 2).continuousOn.inv₀ fun x hx ↦ pow_ne_zero 2 (hD x hx)
  rw [efficiencyGrad_def]
  exact hinv.smul hvec.continuousOn

end AgentParams

namespace MultiAgentModel

variable {n d : ℕ} (M : MultiAgentModel n d)

/-- Block pseudo-gradient map `F(x) = (∇_{x_i} φ_i(x_i))_{i=1}^n` (`\label{eq:vi}`). -/
def pseudoGradient (x : JointSpace n d) : JointSpace n d :=
  WithLp.toLp 2 fun i ↦ (M.agents i).efficiencyGrad (x.ofLp i)

/-- Definitional unfolding of `MultiAgentModel.pseudoGradient`. -/
lemma pseudoGradient_def :
    M.pseudoGradient = fun x ↦ WithLp.toLp 2 fun i ↦ (M.agents i).efficiencyGrad (x.ofLp i) := by
  rfl

@[simp, grind =]
lemma pseudoGradient_ofLp (x : JointSpace n d) (i : Fin n) :
    (M.pseudoGradient x).ofLp i = (M.agents i).efficiencyGrad (x.ofLp i) := by rfl

/-- Variational equilibrium (`\label{eq:vi}`): `x⋆ ∈ C` satisfies
`inner ℝ (F(x⋆)) (x - x⋆) ≥ 0` for all `x ∈ C`, i.e.
`GameTheory.IsVariationalInequalitySol M.jointFeasibleSet M.pseudoGradient xStar`. -/
def IsVariationalEquilibrium (xStar : JointSpace n d) : Prop :=
  GameTheory.IsVariationalInequalitySol M.jointFeasibleSet M.pseudoGradient xStar

/-- Definitional unfolding of `MultiAgentModel.IsVariationalEquilibrium`. -/
lemma isVariationalEquilibrium_def (xStar : JointSpace n d) :
    M.IsVariationalEquilibrium xStar =
      GameTheory.IsVariationalInequalitySol M.jointFeasibleSet M.pseudoGradient xStar := by rfl

@[simp, grind =]
lemma isVariationalEquilibrium_iff {xStar : JointSpace n d} :
    M.IsVariationalEquilibrium xStar ↔
      xStar ∈ M.jointFeasibleSet ∧
        ∀ x ∈ M.jointFeasibleSet, 0 ≤ inner ℝ (M.pseudoGradient xStar) (x - xStar) := by
  exact GameTheory.isVariationalInequalitySol_iff

/-- Continuity of `pseudoGradient` on `jointFeasibleSet` whenever every agent's denominator is
nonzero on `jointFeasibleSet`. -/
theorem continuousOn_pseudoGradient
    (hD : ∀ i : Fin n, ∀ x ∈ M.jointFeasibleSet, (M.agents i).costDenominator (x.ofLp i) ≠ 0) :
    ContinuousOn M.pseudoGradient M.jointFeasibleSet := by
  rw [pseudoGradient_def, continuousOn_iff_continuous_domRestrict]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hi : ContinuousOn (fun x : JointSpace n d ↦ (M.agents i).efficiencyGrad (x.ofLp i))
      M.jointFeasibleSet := by
    refine ((M.agents i).continuousOn_efficiencyGrad (S := (fun x : JointSpace n d ↦ x.ofLp i) ''
      M.jointFeasibleSet) ?_).comp (PiLp.continuous_apply 2 _ i).continuousOn
      (Set.mapsTo_image _ _)
    rintro _ ⟨x, hx, rfl⟩; exact hD i x hx
  exact continuousOn_iff_continuous_domRestrict.mp hi

/-- **Existence of VE (`\label{prop:ve-exists}`)**: on any nonempty compact convex joint feasible
set `M.jointFeasibleSet` on which every retailer's cost denominator `(M.agents i).costDenominator`
is nonzero, `M.pseudoGradient` is continuous and admits at least one variational equilibrium
`xStar ∈ M.jointFeasibleSet`. -/
theorem exists_variationalEquilibrium
    (hne : M.jointFeasibleSet.Nonempty) (hcomp : IsCompact M.jointFeasibleSet)
    (hconv : Convex ℝ M.jointFeasibleSet)
    (hD : ∀ i : Fin n, ∀ x ∈ M.jointFeasibleSet, (M.agents i).costDenominator (x.ofLp i) ≠ 0) :
    ∃ xStar, M.IsVariationalEquilibrium xStar :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv
    (M.continuousOn_pseudoGradient hD)

/-- **Uniqueness of VE (`\label{prop:ve-exists}`)**: if `M.pseudoGradient` is strictly
monotone on `M.jointFeasibleSet`, any two variational equilibria are equal. -/
theorem unique_variationalEquilibrium_of_strictlyMonotone
    (hstrict : GameTheory.IsStrictlyMonotoneOperatorOn M.jointFeasibleSet M.pseudoGradient)
    {x₁ x₂ : JointSpace n d}
    (hx₁ : M.IsVariationalEquilibrium x₁) (hx₂ : M.IsVariationalEquilibrium x₂) :
    x₁ = x₂ :=
  GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hx₁ hx₂

/-- **VE-to-GNEP sufficiency under pseudoconvexity (`\label{prop:ve-exists}` repaired bridge)**:
if `x⋆` solves the variational inequality `\label{eq:vi}` (`M.IsVariationalEquilibrium xStar`) and
each retailer's efficiency satisfies the first-order pseudoconvexity implication
`0 ≤ inner ℝ (∇φ_i(x⋆_i)) (y_i - x⋆_i) → φ_i(x⋆_i) ≤ φ_i(y_i)` on feasible unilateral deviations,
then `x⋆` is a global GNEP equilibrium of `\label{eq:gnep}` (`M.IsGNEPSolution xStar`). -/
theorem isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex
    {xStar : JointSpace n d} (hve : M.IsVariationalEquilibrium xStar)
    (hpseudo : ∀ (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)),
      updateAgent xStar i xi ∈ M.jointFeasibleSet →
        0 ≤ inner ℝ ((M.agents i).efficiencyGrad (xStar.ofLp i)) (xi - xStar.ofLp i) →
        (M.agents i).efficiency (xStar.ofLp i) ≤ (M.agents i).efficiency xi) :
    M.IsGNEPSolution xStar := by
  rw [isVariationalEquilibrium_iff] at hve
  refine ⟨hve.1, fun i xi hmem ↦ hpseudo i xi hmem ?_⟩
  have hvi := hve.2 (updateAgent xStar i xi) hmem
  rw [PiLp.inner_apply] at hvi
  have hsum : (∑ j : Fin n, inner ℝ ((M.pseudoGradient xStar).ofLp j)
      ((updateAgent xStar i xi - xStar).ofLp j)) =
      inner ℝ ((M.agents i).efficiencyGrad (xStar.ofLp i)) (xi - xStar.ofLp i) := by
    rw [Finset.sum_eq_single i]
    · simp [MultiAgentModel.updateAgent_same]
    · intro j _ hji
      rw [PiLp.sub_apply, MultiAgentModel.updateAgent_ne _ hji, sub_self, inner_zero_right]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

end MultiAgentModel

private lemma oneFactor_unit1_eq :
    oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2] = Matrix.diagonal ![1] := by
  ext i j; fin_cases i; fin_cases j
  change Real.sqrt (1 / 2) * Real.sqrt (1 / 2) + 1 / 2 = 1
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

private lemma rank_unit1_loading :
    (Matrix.vecMulVec (![Real.sqrt (1 / 2)] : Fin 1 → ℝ) ![Real.sqrt (1 / 2)]).rank = 1 := by
  refine rank_vecMulVec_self_eq_one fun h0 ↦ ?_
  have hval : (![Real.sqrt (1 / 2)] : Fin 1 → ℝ) 0 = 0 := congrFun h0 0
  have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  simp only [Matrix.cons_val_zero] at hval; linarith

private lemma mem_polyhedralBox1_iff {u : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ polyhedralBox ![u] ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ u := by
  rw [mem_polyhedralBox_iff]
  exact ⟨fun ⟨h0, hu⟩ ↦ ⟨h0 0, hu 0⟩,
    fun ⟨h0, hu⟩ ↦ ⟨fun j ↦ by fin_cases j; exact h0, fun j ↦ by fin_cases j; exact hu⟩⟩

private def unitRegularAgent1 (a α c γ u : ℝ) : AgentParams 1 :=
  { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
    costMat := Matrix.diagonal ![1]
    numLin := WithLp.toLp 2 ![a]
    numConst := α
    denLin := WithLp.toLp 2 ![c]
    denConst := γ
    feasible := polyhedralBox ![u] }

private lemma unitRegularAgent1_props (a α c γ u : ℝ) :
    (unitRegularAgent1 a α c γ u).IsRegular ∧
      (unitRegularAgent1 a α c γ u).sigma.PosDef ∧
      (unitRegularAgent1 a α c γ u).costMat.PosDef ∧
      (∃ (b dDiag : Fin 1 → ℝ), (Matrix.vecMulVec b b).rank = 1 ∧ (∀ j, 0 < dDiag j) ∧
        (unitRegularAgent1 a α c γ u).sigma = oneFactorRiskMatrix b dDiag) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        quadForm (unitRegularAgent1 a α c γ u).sigma y = (y.ofLp 0) ^ 2) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        (unitRegularAgent1 a α c γ u).riskNumerator y = (y.ofLp 0) ^ 2 + a * y.ofLp 0 + α) ∧
      (∀ y : EuclideanSpace ℝ (Fin 1),
        (unitRegularAgent1 a α c γ u).costDenominator y = (y.ofLp 0) ^ 2 + c * y.ofLp 0 + γ) := by
  set p := unitRegularAgent1 a α c γ u
  have hSig_pd : p.sigma.PosDef := oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j; norm_num
  have hH_pd : p.costMat.PosDef := by
    change (Matrix.diagonal ![1]).PosDef
    rw [Matrix.posDef_diagonal_iff]; intro j; fin_cases j; norm_num
  have hreg : p.IsRegular :=
    ⟨hH_pd, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, rfl⟩
  have hq : ∀ y : EuclideanSpace ℝ (Fin 1), quadForm p.sigma y = (y.ofLp 0) ^ 2 := fun y ↦ by
    rw [show p.sigma = Matrix.diagonal ![1] from oneFactor_unit1_eq, quadForm_eq_sum]; simp; ring
  have hN : ∀ y : EuclideanSpace ℝ (Fin 1),
      p.riskNumerator y = (y.ofLp 0) ^ 2 + a * y.ofLp 0 + α := fun y ↦ by
    rw [AgentParams.riskNumerator_apply, hq]
    simp only [p, unitRegularAgent1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, Matrix.cons_val_zero]; ring
  have hD : ∀ y : EuclideanSpace ℝ (Fin 1),
      p.costDenominator y = (y.ofLp 0) ^ 2 + c * y.ofLp 0 + γ := fun y ↦ by
    rw [AgentParams.costDenominator_apply, quadForm_eq_sum]
    simp only [p, unitRegularAgent1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_one, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; ring
  exact ⟨hreg, hSig_pd, hH_pd,
    ⟨![Real.sqrt (1 / 2)], ![1 / 2], rank_unit1_loading, fun j ↦ by fin_cases j; norm_num, rfl⟩,
    hq, hN, hD⟩

/-- **Non-quasiconvexity witness (`\label{rem:nonconvex}`)**:
even for a regular agent with rank-one factor loading `b = ![√(1/2)] ≠ 0`
(`rank(b bᵀ) = 1`), strictly positive idiosyncratic variance `dDiag = ![1/2] > 0`
(`Σ = b bᵀ + diag(dDiag) = I₁ ∈ 𝕊₊₊¹`, `H = I₁ ∈ 𝕊₊₊¹`, `IsRegular`) on the nonempty compact
convex polyhedral box `X = polyhedralBox ![2] = [0, 2] ⊆ ℝ₊¹` with strictly positive denominator
`D(x) ≥ 1`, the fractional efficiency `φ` need not be quasiconvex
(`¬ QuasiconvexOn ℝ p.feasible p.efficiency`). -/
theorem exists_regular_not_quasiconvexOn_efficiency :
    ∃ p : AgentParams 1,
      p.IsRegular ∧ p.sigma.PosDef ∧ p.costMat.PosDef ∧
      (∃ (b dDiag : Fin 1 → ℝ), (Matrix.vecMulVec b b).rank = 1 ∧ (∀ j, 0 < dDiag j) ∧
        p.sigma = oneFactorRiskMatrix b dDiag) ∧
      p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      ¬ QuasiconvexOn ℝ p.feasible p.efficiency := by
  obtain ⟨hreg, hSig_pd, hH_pd, hfac, _, hN, hD⟩ := unitRegularAgent1_props (-2) 4 (-2) 2 2
  set p := unitRegularAgent1 (-2) 4 (-2) 2 2
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x _ ↦ by
    have hsq : 0 ≤ (x.ofLp 0 - 1) ^ 2 := sq_nonneg _
    rw [hD]; linarith
  refine ⟨p, hreg, hSig_pd, hH_pd, hfac,
    nonempty_polyhedralBox (fun j ↦ by fin_cases j; norm_num),
    isCompact_polyhedralBox ![2], convex_polyhedralBox ![2],
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos, fun hqc ↦ ?_⟩
  rw [quasiconvexOn_iff_le_max] at hqc
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let x2 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hx0 : x0 ∈ p.feasible := mem_polyhedralBox1_iff.mpr ⟨le_rfl, by norm_num [x0]⟩
  have hx2 : x2 ∈ p.feasible := mem_polyhedralBox1_iff.mpr ⟨by norm_num [x2], by norm_num [x2]⟩
  have hle := hqc.2 hx0 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x2).ofLp 0 = 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x0, x2, Matrix.cons_val_zero]
    norm_num
  have hφ0 : p.efficiency x0 = 2 := by
    rw [AgentParams.efficiency_apply, hN, hD, show x0.ofLp 0 = 0 from rfl]; norm_num
  have hφ2 : p.efficiency x2 = 2 := by
    rw [AgentParams.efficiency_apply, hN, hD, show x2.ofLp 0 = 2 from rfl]; norm_num
  have hφm : p.efficiency ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x2) = 3 := by
    rw [AgentParams.efficiency_apply, hN, hD, hmid]; norm_num
  rw [hφ0, hφ2, hφm] at hle; norm_num at hle

/-- **VE-to-GNEP counterexample (`\label{prop:ve-exists}` — Non-convex VE need not be a global
GNEP equilibrium)**: on `n = 1, d = 1` with genuine rank-one factor risk
`Σ = b bᵀ + diag(1/2) = I₁ ∈ 𝕊₊₊¹` (`b = ![√(1/2)]`, `rank(b bᵀ) = 1`), `H = I₁ ∈ 𝕊₊₊¹`
(`IsRegular`), `a = 0, α = 3, c = 0, γ = 1` (`φ(x) = (x² + 3)/(x² + 1)`),
`X = polyhedralBox ![2] = [0, 2]`, and `R = 10`: at `x⋆ = 0`, `φ'(0) = 0`, so `x⋆ = 0` solves the
first-order VI `\label{eq:vi}`, yet `φ(0) = 3 > 2 = φ(1)`, so `x⋆ = 0` is not a GNEP equilibrium
of `\label{eq:gnep}`. -/
theorem exists_ve_not_gnep_of_nonconvex_efficiency :
    ∃ (M : MultiAgentModel 1 1) (xStar : MultiAgentModel.JointSpace 1 1),
      0 < M.riskBudget ∧
      (∀ i, (M.agents i).IsRegular) ∧
      (∀ i, ∃ (b dDiag : Fin 1 → ℝ), (Matrix.vecMulVec b b).rank = 1 ∧ (∀ j, 0 < dDiag j) ∧
        (M.agents i).sigma = oneFactorRiskMatrix b dDiag) ∧
      M.jointFeasibleSet.Nonempty ∧ IsCompact M.jointFeasibleSet ∧ Convex ℝ M.jointFeasibleSet ∧
      (∀ i, IsCompact (M.agents i).feasible ∧ Convex ℝ (M.agents i).feasible ∧
        ∀ x ∈ (M.agents i).feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ i, ∀ x ∈ M.jointFeasibleSet, 0 < (M.agents i).costDenominator (x.ofLp i)) ∧
      M.IsVariationalEquilibrium xStar ∧ ¬ M.IsGNEPSolution xStar := by
  obtain ⟨hreg, _, _, hfac, hq, hN, hD⟩ := unitRegularAgent1_props 0 3 0 1 2
  set p := unitRegularAgent1 0 3 0 1 2
  let M : MultiAgentModel 1 1 := { agents := fun _ ↦ p, riskBudget := 10 }
  let xStar : MultiAgentModel.JointSpace 1 1 := 0
  have hxStar_mem : xStar ∈ M.jointFeasibleSet := by
    refine ⟨fun _ ↦ mem_polyhedralBox1_iff.mpr ⟨le_rfl, by norm_num [xStar]⟩, ?_⟩
    simp [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply,
      M, xStar]
  have hDpos : ∀ i, ∀ x ∈ M.jointFeasibleSet, 0 < (M.agents i).costDenominator (x.ofLp i) :=
    fun i x _ ↦ by
      change 0 < p.costDenominator (x.ofLp i)
      rw [hD]; linarith [sq_nonneg ((x.ofLp i).ofLp 0)]
  have hgrad0 : M.pseudoGradient xStar = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [MultiAgentModel.pseudoGradient_ofLp, M, p, unitRegularAgent1, xStar,
      AgentParams.efficiencyGrad, AgentParams.numGrad, AgentParams.denGrad, symmMulVec]
  have hve : M.IsVariationalEquilibrium xStar := by
    rw [MultiAgentModel.isVariationalEquilibrium_iff]
    exact ⟨hxStar_mem, fun _ _ ↦ by rw [hgrad0, inner_zero_left]⟩
  have hnot_gnep : ¬ M.IsGNEPSolution xStar := fun hgnep ↦ by
    let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hx1_joint : MultiAgentModel.updateAgent xStar 0 x1 ∈ M.jointFeasibleSet := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · obtain rfl := Subsingleton.elim i 0
        rw [MultiAgentModel.updateAgent_same]
        exact mem_polyhedralBox1_iff.mpr ⟨by norm_num [x1], by norm_num [x1]⟩
      · rw [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply,
          Fin.sum_univ_one, MultiAgentModel.updateAgent_same]
        change quadForm p.sigma x1 - 10 ≤ 0
        rw [hq, show x1.ofLp 0 = 1 from rfl]; norm_num
    have hle := hgnep.2 0 x1 hx1_joint
    have hval0 : (M.agents 0).efficiency (xStar.ofLp 0) = 3 := by
      change p.efficiency (xStar.ofLp 0) = 3
      rw [AgentParams.efficiency_apply, hN, hD, show (xStar.ofLp 0).ofLp 0 = 0 from rfl]; norm_num
    have hval1 : (M.agents 0).efficiency x1 = 2 := by
      change p.efficiency x1 = 2
      rw [AgentParams.efficiency_apply, hN, hD, show x1.ofLp 0 = 1 from rfl]; norm_num
    linarith
  exact ⟨M, xStar, by norm_num [M], fun _ ↦ hreg, fun _ ↦ hfac, ⟨xStar, hxStar_mem⟩,
    M.isCompact_jointFeasibleSet (fun _ ↦ isCompact_polyhedralBox ![2]),
    M.convex_jointFeasibleSet (fun _ ↦ convex_polyhedralBox ![2]) (fun _ ↦ hreg.sigma_posSemidef),
    fun _ ↦ ⟨isCompact_polyhedralBox ![2], convex_polyhedralBox ![2],
      fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j⟩,
    hDpos, hve, hnot_gnep⟩

end EfficiencyGradientAndVE

/-! ### Aggregate Risk Monotonicity and VE Convergence (`\label{ssec:ve-conv}`) -/

section CoupledVEIteration

/-- Penalized efficiency objective `φ_i(x_i) + μ * (x_iᵀ Σ_i x_i)` (`\label{eq:mu-system}`). -/
def AgentParams.penalizedEfficiency {d : ℕ} (p : AgentParams d) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.efficiency x + μ * quadForm p.sigma x

/-- Definitional unfolding of `AgentParams.penalizedEfficiency`. -/
lemma AgentParams.penalizedEfficiency_def {d : ℕ} (p : AgentParams d) (μ : ℝ) :
    p.penalizedEfficiency μ = fun x ↦ p.efficiency x + μ * quadForm p.sigma x := by rfl

@[simp, grind =]
lemma AgentParams.penalizedEfficiency_apply {d : ℕ} (p : AgentParams d) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    p.penalizedEfficiency μ x = p.efficiency x + μ * quadForm p.sigma x := by rfl

namespace MultiAgentModel

variable {n d : ℕ} (M : MultiAgentModel n d)

/-- Predicate asserting that `xResp μ` is a profile of penalized best responses
`x_i(μ) ∈ argmin_{x_i ∈ X_i} (φ_i(x_i) + μ * x_iᵀ Σ_i x_i)` (`\label{eq:mu-system}`). -/
def IsPenalizedBestResponse (xResp : ℝ → JointSpace n d) : Prop :=
  ∀ (μ : ℝ) (i : Fin n),
    (xResp μ).ofLp i ∈ (M.agents i).feasible ∧
      IsMinOn ((M.agents i).penalizedEfficiency μ) (M.agents i).feasible ((xResp μ).ofLp i)

/-- Definitional unfolding of `MultiAgentModel.IsPenalizedBestResponse`. -/
lemma isPenalizedBestResponse_def (xResp : ℝ → JointSpace n d) :
    M.IsPenalizedBestResponse xResp =
      (∀ (μ : ℝ) (i : Fin n),
        (xResp μ).ofLp i ∈ (M.agents i).feasible ∧
          IsMinOn ((M.agents i).penalizedEfficiency μ)
            (M.agents i).feasible ((xResp μ).ofLp i)) := by rfl

@[simp, grind =]
lemma isPenalizedBestResponse_iff {xResp : ℝ → JointSpace n d} :
    M.IsPenalizedBestResponse xResp ↔
      ∀ (μ : ℝ) (i : Fin n),
        (xResp μ).ofLp i ∈ (M.agents i).feasible ∧
          IsMinOn ((M.agents i).penalizedEfficiency μ)
            (M.agents i).feasible ((xResp μ).ofLp i) := by rfl

/-- Scalar aggregate risk residual `r(μ) = ∑_i x_i(μ)ᵀ Σ_i x_i - R` (`\label{eq:mu-system}`). -/
def aggregateRiskResidual (xResp : ℝ → JointSpace n d) (μ : ℝ) : ℝ :=
  M.aggregateRisk (xResp μ) - M.riskBudget

/-- Definitional unfolding of `MultiAgentModel.aggregateRiskResidual`. -/
lemma aggregateRiskResidual_def (xResp : ℝ → JointSpace n d) :
    M.aggregateRiskResidual xResp = fun μ ↦ M.aggregateRisk (xResp μ) - M.riskBudget := by rfl

@[simp, grind =]
lemma aggregateRiskResidual_apply (xResp : ℝ → JointSpace n d) (μ : ℝ) :
    M.aggregateRiskResidual xResp μ = M.aggregateRisk (xResp μ) - M.riskBudget := by rfl

/-- Scalar complementarity equilibrium `0 ≤ μ ⊥ -r(μ) ≥ 0` (`\label{eq:mu-system}`):
`0 ≤ μ ∧ r(μ) ≤ 0 ∧ μ * r(μ) = 0`. -/
def IsComplementaritySol (xResp : ℝ → JointSpace n d) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ M.aggregateRiskResidual xResp μ ≤ 0 ∧ μ * M.aggregateRiskResidual xResp μ = 0

/-- Definitional unfolding of `MultiAgentModel.IsComplementaritySol`. -/
lemma isComplementaritySol_def (xResp : ℝ → JointSpace n d) (μ : ℝ) :
    M.IsComplementaritySol xResp μ =
      (0 ≤ μ ∧ M.aggregateRiskResidual xResp μ ≤ 0 ∧
        μ * M.aggregateRiskResidual xResp μ = 0) := by rfl

@[simp, grind =]
lemma isComplementaritySol_iff {xResp : ℝ → JointSpace n d} {μ : ℝ} :
    M.IsComplementaritySol xResp μ ↔
      0 ≤ μ ∧ M.aggregateRiskResidual xResp μ ≤ 0 ∧
        μ * M.aggregateRiskResidual xResp μ = 0 := by rfl

/-- **Antitonicity of aggregate risk (`\label{prop:r-mono}`)**:
for any penalized best-response selection `xResp`, both each retailer's individual quadratic risk
`μ ↦ x_i(μ)ᵀ Σ_i x_i` and the aggregate risk residual `μ ↦ r(μ)` are non-increasing
(`Antitone`). -/
theorem aggregateRiskResidual_antitone {xResp : ℝ → JointSpace n d}
    (hbr : M.IsPenalizedBestResponse xResp) :
    (∀ i : Fin n, Antitone (fun μ ↦ quadForm (M.agents i).sigma ((xResp μ).ofLp i))) ∧
      Antitone (M.aggregateRiskResidual xResp) := by
  have hindiv : ∀ i : Fin n,
      Antitone (fun μ ↦ quadForm (M.agents i).sigma ((xResp μ).ofLp i)) := by
    intro i μ₁ μ₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · obtain ⟨hm₁, hmin₁⟩ := hbr μ₁ i
      obtain ⟨hm₂, hmin₂⟩ := hbr μ₂ i
      have h1 : (M.agents i).penalizedEfficiency μ₁ ((xResp μ₁).ofLp i) ≤
          (M.agents i).penalizedEfficiency μ₁ ((xResp μ₂).ofLp i) := hmin₁ hm₂
      have h2 : (M.agents i).penalizedEfficiency μ₂ ((xResp μ₂).ofLp i) ≤
          (M.agents i).penalizedEfficiency μ₂ ((xResp μ₁).ofLp i) := hmin₂ hm₁
      simp only [AgentParams.penalizedEfficiency_apply] at h1 h2
      have hprod : (μ₂ - μ₁) * (quadForm (M.agents i).sigma ((xResp μ₂).ofLp i) -
          quadForm (M.agents i).sigma ((xResp μ₁).ofLp i)) ≤ 0 := by linarith
      linarith [nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hlt)]
  refine ⟨hindiv, fun μ₁ μ₂ hle ↦ ?_⟩
  simp only [aggregateRiskResidual_apply, aggregateRisk_apply]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hindiv i hle) _

/-- **Strict decrease of aggregate risk at interior best responses (`\label{prop:r-mono}`)**:
if `d ≥ 1` (`[NeZero d]`), `μ₁ < μ₂`, and for some retailer `i₀` with positive definite risk matrix
`Σ_{i₀} ∈ 𝕊₊₊ᵈ` and nonnegative feasible set `X_{i₀} ⊆ ℝ₊ᵈ`, the penalized best response
`x_{i₀}(μ₂)` lies in `interior X_{i₀}` with `D_{i₀}(x_{i₀}(μ₂)) ≠ 0`, then `r(μ₂) < r(μ₁)`. -/
theorem aggregateRiskResidual_strict_lt_of_interior [NeZero d] {xResp : ℝ → JointSpace n d}
    (hbr : M.IsPenalizedBestResponse xResp) {μ₁ μ₂ : ℝ} (hlt : μ₁ < μ₂) {i₀ : Fin n}
    (hSig : (M.agents i₀).sigma.PosDef)
    (hnonneg : ∀ y ∈ (M.agents i₀).feasible, ∀ j, 0 ≤ y.ofLp j)
    (hint : (xResp μ₂).ofLp i₀ ∈ interior (M.agents i₀).feasible)
    (hD : (M.agents i₀).costDenominator ((xResp μ₂).ofLp i₀) ≠ 0) :
    M.aggregateRiskResidual xResp μ₂ < M.aggregateRiskResidual xResp μ₁ := by
  obtain ⟨hindiv, _⟩ := M.aggregateRiskResidual_antitone hbr
  set x₁ := (xResp μ₁).ofLp i₀
  set x₂ := (xResp μ₂).ofLp i₀
  have hlt_i₀ : quadForm (M.agents i₀).sigma x₂ < quadForm (M.agents i₀).sigma x₁ := by
    refine lt_of_le_of_ne (hindiv i₀ hlt.le) fun heq_q ↦ ?_
    obtain ⟨hm₁, hmin₁⟩ := hbr μ₁ i₀
    obtain ⟨_, hmin₂⟩ := hbr μ₂ i₀
    have hx₂_min₁ : IsMinOn ((M.agents i₀).penalizedEfficiency μ₁) (M.agents i₀).feasible x₂ := by
      intro z hz
      have h1 : (M.agents i₀).penalizedEfficiency μ₁ x₁ ≤
          (M.agents i₀).penalizedEfficiency μ₁ z := hmin₁ hz
      have h2 : (M.agents i₀).penalizedEfficiency μ₂ x₂ ≤
          (M.agents i₀).penalizedEfficiency μ₂ x₁ := hmin₂ hm₁
      change (M.agents i₀).penalizedEfficiency μ₁ x₂ ≤ (M.agents i₀).penalizedEfficiency μ₁ z
      simp only [AgentParams.penalizedEfficiency_apply] at h1 h2 ⊢
      rw [heq_q] at h2 ⊢; linarith
    have hf : ∀ μ : ℝ, HasFDerivAt ((M.agents i₀).penalizedEfficiency μ)
        (innerSL ℝ ((M.agents i₀).efficiencyGrad x₂ +
          μ • symmMulVec (M.agents i₀).sigma x₂)) x₂ := fun μ ↦ by
      rw [AgentParams.penalizedEfficiency_def]
      refine (((M.agents i₀).hasFDerivAt_efficiency_innerSL hD).add
        ((hasFDerivAt_quadForm (M.agents i₀).sigma x₂).const_mul μ)).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, inner_add_left,
        real_inner_smul_left, smul_eq_mul]
    have hnhds : (M.agents i₀).feasible ∈ 𝓝 x₂ := mem_interior_iff_mem_nhds.mp hint
    have hz₁ := IsLocalMin.hasFDerivAt_eq_zero (hx₂_min₁.isLocalMin hnhds) (hf μ₁)
    have hz₂ := IsLocalMin.hasFDerivAt_eq_zero (hmin₂.isLocalMin hnhds) (hf μ₂)
    set gq := symmMulVec (M.agents i₀).sigma x₂
    have hdiff_clm : innerSL ℝ ((M.agents i₀).efficiencyGrad x₂ + μ₂ • gq) -
        innerSL ℝ ((M.agents i₀).efficiencyGrad x₂ + μ₁ • gq) = 0 := by rw [hz₂, hz₁, sub_self]
    have hip := ContinuousLinearMap.ext_iff.mp hdiff_clm gq
    simp only [sub_apply, zero_apply, innerSL_apply_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hip
    have hnorm0 : (μ₂ - μ₁) * ‖gq‖ ^ 2 = 0 := by linarith
    have hgq0 : gq = 0 := norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnorm0).resolve_left (sub_pos.mpr hlt).ne'))
    have hSymm : (M.agents i₀).sigmaᵀ = (M.agents i₀).sigma := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSig.isHermitian.eq
    have hquad0 : quadForm (M.agents i₀).sigma x₂ = 0 := by
      have hin : inner ℝ x₂ gq = 2 * quadForm (M.agents i₀).sigma x₂ := by
        simp only [gq, symmMulVec_apply, hSymm, map_add, LinearMap.add_apply, inner_add_right,
          quadForm_apply]; ring
      rw [hgq0, inner_zero_right] at hin; linarith
    have hx₂_zero : x₂ = 0 := by
      by_contra hx₂_ne; exact (quadForm_pos hSig hx₂_ne).ne' hquad0
    have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (M.agents i₀).feasible :=
      hx₂_zero ▸ hint
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    let j₀ : Fin d := ⟨0, NeZero.pos d⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if j = j₀ then -(r / 2) else 0
    have hv_norm : ‖v‖ = r / 2 := by
      have hsq : ‖v‖ ^ 2 = (r / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j₀]
        · simp [v, abs_of_pos hr_pos]
        · intro j _ hne; simp [v, hne]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      have hs := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
    have hv_mem : v ∈ (M.agents i₀).feasible :=
      hball (by rw [Metric.mem_ball, dist_zero_right, hv_norm]; linarith)
    have hv_nn : 0 ≤ v.ofLp j₀ := hnonneg v hv_mem j₀
    have hv_val : v.ofLp j₀ = -(r / 2) := by simp [v]
    linarith
  simp only [aggregateRiskResidual_apply, aggregateRisk_apply]
  linarith [Finset.sum_lt_sum (fun i _ ↦ hindiv i hlt.le) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩]

/-- **Existence and binding uniqueness of `μ⋆` (`\label{prop:r-mono}`)**:
if `r` is continuous on `[0, ∞)` and admits some `μ_hi ≥ 0` with `r(μ_hi) ≤ 0`, then
`\label{eq:mu-system}` has a complementarity solution `μ⋆ ≥ 0`; moreover, if `r` is strictly
decreasing on `[0, ∞)`, the binding root `r(μ⋆) = 0` is unique. -/
theorem exists_complementaritySol_and_unique_binding {xResp : ℝ → JointSpace n d}
    (hcont : ContinuousOn (M.aggregateRiskResidual xResp) (Set.Ici 0))
    (hcoerc : ∃ μHi ≥ (0 : ℝ), M.aggregateRiskResidual xResp μHi ≤ 0) :
    (∃ μStar, M.IsComplementaritySol xResp μStar) ∧
      (StrictAntiOn (M.aggregateRiskResidual xResp) (Set.Ici 0) →
        ∀ μ₁ ≥ 0, ∀ μ₂ ≥ 0,
          M.aggregateRiskResidual xResp μ₁ = 0 → M.aggregateRiskResidual xResp μ₂ = 0 →
            μ₁ = μ₂) := by
  refine ⟨?_, fun hstr μ₁ hμ₁ μ₂ hμ₂ hr₁ hr₂ ↦ hstr.injOn hμ₁ hμ₂ (hr₁.trans hr₂.symm)⟩
  by_cases hr0 : M.aggregateRiskResidual xResp 0 ≤ 0
  · exact ⟨0, le_rfl, hr0, zero_mul _⟩
  · push Not at hr0
    obtain ⟨μHi, hμHi0, hrHi⟩ := hcoerc
    have hsub : Set.Icc 0 μHi ⊆ Set.Ici 0 := fun x hx ↦ hx.1
    obtain ⟨μStar, hμStar_mem, hroot⟩ := intermediate_value_Icc' hμHi0 (hcont.mono hsub)
      ⟨hrHi, hr0.le⟩
    exact ⟨μStar, hμStar_mem.1, hroot.le, by rw [hroot, mul_zero]⟩

/-- **Continuity and complementarity existence under unique penalized best responses
(`\label{prop:r-mono}`)**: if every retailer's feasible set `X_i` is compact with strictly positive
denominator `D_i > 0`, Slater feasibility holds (`∃ x ∈ ∏_i X_i` with `aggregateRisk x < R`), and
each penalized subproblem on `[0, ∞)` has a unique global minimizer `(xResp μ).ofLp i`, then
`r = M.aggregateRiskResidual xResp` is continuous on `[0, ∞)` and `\label{eq:mu-system}` admits a
complementarity solution `μ⋆ ≥ 0` (without assuming continuity or coercivity of `r` a priori). -/
theorem exists_complementaritySol_of_unique_bestResponse
    (hcomp : ∀ i : Fin n, IsCompact (M.agents i).feasible)
    (hD : ∀ i : Fin n, ∀ x ∈ (M.agents i).feasible, 0 < (M.agents i).costDenominator x)
    (hslater : ∃ x : JointSpace n d,
      (∀ i, x.ofLp i ∈ (M.agents i).feasible) ∧ M.aggregateRisk x < M.riskBudget)
    {xResp : ℝ → JointSpace n d}
    (hbr : M.IsPenalizedBestResponse xResp)
    (huniq : ∀ μ ≥ (0 : ℝ), ∀ i : Fin n, ∀ y ∈ (M.agents i).feasible,
      IsMinOn ((M.agents i).penalizedEfficiency μ) (M.agents i).feasible y →
        y = (xResp μ).ofLp i) :
    ContinuousOn (M.aggregateRiskResidual xResp) (Set.Ici 0) ∧
      ∃ μStar, M.IsComplementaritySol xResp μStar := by
  have hcont_i : ∀ i : Fin n, ContinuousOn (fun μ ↦ (xResp μ).ofLp i) (Set.Ici 0) := by
    intro i μ hμ
    rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
    intro u hu
    obtain ⟨hu_lim, _⟩ := tendsto_nhdsWithin_iff.mp hu
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    let kSeq : ℕ → ℕ := fun m ↦ (hbad m).choose
    have hk_dist : ∀ m, ε ≤ dist ((xResp (u (kSeq m))).ofLp i) ((xResp μ).ofLp i) :=
      fun m ↦ (hbad m).choose_spec.2
    let v : ℕ → ℝ := fun m ↦ u (kSeq m)
    have hv_lim : Tendsto v atTop (𝓝 μ) :=
      hu_lim.comp (tendsto_atTop_mono (fun m ↦ (hbad m).choose_spec.1) tendsto_id)
    let ySeq : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ (xResp (v m)).ofLp i
    obtain ⟨yLim, hyLim_mem, φ, hφ_mono, hy_lim⟩ :=
      (hcomp i).tendsto_subseq (fun m ↦ (hbr (v m) i).1)
    have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 μ) := hv_lim.comp hφ_mono.tendsto_atTop
    have heff_cont : ContinuousOn (M.agents i).efficiency (M.agents i).feasible :=
      (M.agents i).continuousOn_efficiency fun x hx ↦ (hD i x hx).ne'
    have hy_nhdsW : Tendsto (ySeq ∘ φ) atTop (𝓝[(M.agents i).feasible] yLim) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_lim, Filter.Eventually.of_forall fun m ↦ (hbr (v (φ m)) i).1⟩
    have heff_lim := (heff_cont yLim hyLim_mem).tendsto.comp hy_nhdsW
    have hq_lim := (continuous_quadForm (M.agents i).sigma).continuousAt.tendsto.comp hy_lim
    have hyLim_min : IsMinOn ((M.agents i).penalizedEfficiency μ) (M.agents i).feasible yLim := by
      intro z hz
      have hle_m : ∀ m, (M.agents i).efficiency (ySeq (φ m)) +
          v (φ m) * quadForm (M.agents i).sigma (ySeq (φ m)) ≤
          (M.agents i).efficiency z + v (φ m) * quadForm (M.agents i).sigma z :=
        fun m ↦ (hbr (v (φ m)) i).2 hz
      exact le_of_tendsto_of_tendsto (heff_lim.add (hvφ_lim.mul hq_lim))
        (tendsto_const_nhds.add (hvφ_lim.mul tendsto_const_nhds))
        (Filter.Eventually.of_forall hle_m)
    have hy_eq : yLim = (xResp μ).ofLp i := huniq μ hμ i yLim hyLim_mem hyLim_min
    have hdist_zero : Tendsto (fun m ↦ dist (ySeq (φ m)) ((xResp μ).ofLp i)) atTop (𝓝 0) := by
      rw [← hy_eq, ← dist_self yLim]; exact hy_lim.dist tendsto_const_nhds
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdist_zero ε hε
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    exact absurd (hk_dist (φ N)) (not_le.mpr hlt)
  have hcont_x : ContinuousOn xResp (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hcont_i i))
  have hcont : ContinuousOn (M.aggregateRiskResidual xResp) (Set.Ici 0) := by
    have heq : M.aggregateRiskResidual xResp = M.sharedRiskConstraint ∘ xResp := by
      ext μ; simp [aggregateRiskResidual_apply, sharedRiskConstraint_apply]
    rw [heq]; exact M.continuous_sharedRiskConstraint.comp_continuousOn hcont_x
  obtain ⟨xS, hxS_feas, hxS_lt⟩ := hslater
  have hex_min : ∀ i : Fin n, ∃ xMin ∈ (M.agents i).feasible,
      IsMinOn (M.agents i).efficiency (M.agents i).feasible xMin := fun i ↦
    (hcomp i).exists_isMinOn ⟨xS.ofLp i, hxS_feas i⟩
      ((M.agents i).continuousOn_efficiency fun x hx ↦ (hD i x hx).ne')
  let xMin : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) := fun i ↦ (hex_min i).choose
  have hxMin_le : ∀ (i : Fin n) {y : EuclideanSpace ℝ (Fin d)},
      y ∈ (M.agents i).feasible → (M.agents i).efficiency (xMin i) ≤ (M.agents i).efficiency y :=
    fun i _ hy ↦ (hex_min i).choose_spec.2 hy
  let Δ : ℝ := ∑ i : Fin n,
    ((M.agents i).efficiency (xS.ofLp i) - (M.agents i).efficiency (xMin i))
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hxMin_le i (hxS_feas i))
  set gap : ℝ := M.riskBudget - M.aggregateRisk xS
  have hgap_pos : 0 < gap := sub_pos.mpr hxS_lt
  let μHi : ℝ := (Δ + 1) / gap
  have hμHi_pos : 0 < μHi := div_pos (by linarith) hgap_pos
  have hsum_opt : μHi * (M.aggregateRisk (xResp μHi) - M.aggregateRisk xS) ≤ Δ := by
    have hpt : ∀ i : Fin n,
        μHi * (quadForm (M.agents i).sigma ((xResp μHi).ofLp i) -
          quadForm (M.agents i).sigma (xS.ofLp i)) ≤
        (M.agents i).efficiency (xS.ofLp i) - (M.agents i).efficiency (xMin i) := fun i ↦ by
      have h1 : (M.agents i).penalizedEfficiency μHi ((xResp μHi).ofLp i) ≤
          (M.agents i).penalizedEfficiency μHi (xS.ofLp i) := (hbr μHi i).2 (hxS_feas i)
      have h2 := hxMin_le i (hbr μHi i).1
      simp only [AgentParams.penalizedEfficiency_apply] at h1; linarith
    simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, aggregateRisk_apply, Δ] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hrHi : M.aggregateRiskResidual xResp μHi ≤ 0 := by
    have hdiv : M.aggregateRisk (xResp μHi) - M.aggregateRisk xS ≤ Δ / μHi :=
      (le_div_iff₀ hμHi_pos).mpr (by linarith)
    have hΔ_lt : Δ / μHi ≤ gap := by
      rw [show Δ / μHi = Δ * gap / (Δ + 1) by dsimp [μHi]; rw [div_div_eq_mul_div],
        div_le_iff₀ (by linarith)]
      nlinarith
    rw [aggregateRiskResidual_apply]; linarith
  exact ⟨hcont, (M.exists_complementaritySol_and_unique_binding hcont ⟨μHi, hμHi_pos.le, hrHi⟩).1⟩

end MultiAgentModel

/-- **Jump-discontinuity counterexample for `\label{prop:r-mono}`**:
on `n = 1, d = 1` with genuine rank-one factor risk `Σ = b bᵀ + diag(1/2) = I₁ ∈ 𝕊₊₊¹`
(`b = ![√(1/2)]`, `rank(b bᵀ) = 1`), `H = I₁ ∈ 𝕊₊₊¹` (`IsRegular`), `a = ![1]`, `α = 3`,
`c = 0`, `γ = 1` (`φ(t) = (t² + t + 3)/(t² + 1)`), `X = polyhedralBox ![1] = [0, 1]`, and
`R = 1 / 2` (Slater feasible at `x = 0`): for `t ∈ [0, 1]`,
`φ(t) + (1/2) t² - 3 = t (t - 1)² (t + 2) / (2 (t² + 1)) ≥ 0`, so penalized best-response
selections exist, yet **no** selection `xResp` admits a complementarity solution `μ⋆` to
`\label{eq:mu-system}`. -/
theorem exists_regular_no_complementaritySol_of_jump :
    ∃ M : MultiAgentModel 1 1,
      0 < M.riskBudget ∧
      (∀ i, (M.agents i).IsRegular) ∧ M.jointFeasibleSet.Nonempty ∧
      IsCompact M.jointFeasibleSet ∧ Convex ℝ M.jointFeasibleSet ∧
      (∀ i, IsCompact (M.agents i).feasible ∧ Convex ℝ (M.agents i).feasible ∧
        ∀ x ∈ (M.agents i).feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∃ x : MultiAgentModel.JointSpace 1 1,
        (∀ i, x.ofLp i ∈ (M.agents i).feasible) ∧ M.aggregateRisk x < M.riskBudget) ∧
      (∀ i, ∀ x ∈ (M.agents i).feasible, 0 < (M.agents i).costDenominator x) ∧
      (∃ xResp, M.IsPenalizedBestResponse xResp) ∧
      (∀ xResp, M.IsPenalizedBestResponse xResp →
        ¬ ∃ μStar, M.IsComplementaritySol xResp μStar) := by
  obtain ⟨hreg, _, _, _, hq_eq, hN_eq, hD_eq⟩ := unitRegularAgent1_props 1 3 0 1 1
  set p := unitRegularAgent1 1 3 0 1 1
  let M : MultiAgentModel 1 1 := { agents := fun _ ↦ p, riskBudget := 1 / 2 }
  have hpen_eq : ∀ (μ : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      p.penalizedEfficiency μ y =
        ((y.ofLp 0) ^ 2 + y.ofLp 0 + 3) / ((y.ofLp 0) ^ 2 + 1) + μ * (y.ofLp 0) ^ 2 := fun μ y ↦ by
    rw [AgentParams.penalizedEfficiency_apply, AgentParams.efficiency_apply, hN_eq, hD_eq, hq_eq]
    ring_nf
  have halg : ∀ t : ℝ,
      (t ^ 2 + t + 3) / (t ^ 2 + 1) + (1 / 2 : ℝ) * t ^ 2 - 3 =
        t * (t - 1) ^ 2 * (t + 2) / (2 * (t ^ 2 + 1)) := fun t ↦ by
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hhalf_ge : ∀ t : ℝ, 0 ≤ t → (t ^ 2 + t + 3) / (t ^ 2 + 1) + (1 / 2 : ℝ) * t ^ 2 ≥ 3 :=
    fun t ht0 ↦ by
      have hnn : 0 ≤ t * (t - 1) ^ 2 * (t + 2) / (2 * (t ^ 2 + 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg ht0 (sq_nonneg _)) (by linarith)) (by positivity)
      linarith [halg t]
  let y0 : EuclideanSpace ℝ (Fin 1) := 0
  let y1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hy0_mem : y0 ∈ p.feasible := mem_polyhedralBox1_iff.mpr ⟨le_rfl, by norm_num [y0]⟩
  have hy1_mem : y1 ∈ p.feasible :=
    mem_polyhedralBox1_iff.mpr ⟨by norm_num [y1], by norm_num [y1]⟩
  let xResp₀ : ℝ → MultiAgentModel.JointSpace 1 1 :=
    fun μ ↦ WithLp.toLp 2 fun _ ↦ if μ ≤ 1 / 2 then y1 else y0
  have hbr₀ : M.IsPenalizedBestResponse xResp₀ := fun μ i ↦ by
    obtain rfl := Subsingleton.elim i 0
    change (if μ ≤ 1 / 2 then y1 else y0) ∈ p.feasible ∧
      IsMinOn (p.penalizedEfficiency μ) p.feasible (if μ ≤ 1 / 2 then y1 else y0)
    split_ifs with hμ
    · refine ⟨hy1_mem, fun y hy ↦ ?_⟩
      obtain ⟨ht0, ht1⟩ := mem_polyhedralBox1_iff.mp hy
      change p.penalizedEfficiency μ y1 ≤ p.penalizedEfficiency μ y
      rw [hpen_eq, hpen_eq, show y1.ofLp 0 = 1 from rfl]
      have ht2 : (y.ofLp 0) ^ 2 ≤ 1 := by nlinarith
      nlinarith [hhalf_ge (y.ofLp 0) ht0]
    · push Not at hμ
      refine ⟨hy0_mem, fun y hy ↦ ?_⟩
      obtain ⟨ht0, _⟩ := mem_polyhedralBox1_iff.mp hy
      change p.penalizedEfficiency μ y0 ≤ p.penalizedEfficiency μ y
      rw [hpen_eq, hpen_eq, show y0.ofLp 0 = 0 from rfl]
      nlinarith [hhalf_ge (y.ofLp 0) ht0, sq_nonneg (y.ofLp 0)]
  have h0_feas : ∀ i : Fin 1, (0 : MultiAgentModel.JointSpace 1 1).ofLp i ∈ (M.agents i).feasible :=
    fun _ ↦ hy0_mem
  have h0_risk : M.aggregateRisk 0 < M.riskBudget := by
    simp [MultiAgentModel.aggregateRisk_apply, M]
  have h0_joint : (0 : MultiAgentModel.JointSpace 1 1) ∈ M.jointFeasibleSet :=
    ⟨h0_feas, by rw [MultiAgentModel.sharedRiskConstraint_apply]; linarith⟩
  refine ⟨M, by norm_num [M], fun _ ↦ hreg, ⟨0, h0_joint⟩,
    M.isCompact_jointFeasibleSet (fun _ ↦ isCompact_polyhedralBox ![1]),
    M.convex_jointFeasibleSet (fun _ ↦ convex_polyhedralBox ![1]) (fun _ ↦ hreg.sigma_posSemidef),
    fun _ ↦ ⟨isCompact_polyhedralBox ![1], convex_polyhedralBox ![1],
      fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j⟩,
    ⟨0, h0_feas, h0_risk⟩,
    fun _ x _ ↦ by change 0 < p.costDenominator x; rw [hD_eq]; linarith [sq_nonneg (x.ofLp 0)],
    ⟨xResp₀, hbr₀⟩, fun xResp hbr ⟨μStar, _, hr_le, hcompl⟩ ↦ ?_⟩
  have h01 : ∀ μ : ℝ, (((xResp μ).ofLp 0).ofLp 0 = 0 ∨ ((xResp μ).ofLp 0).ofLp 0 = 1) ∧
      (μ < 1 / 2 → ((xResp μ).ofLp 0).ofLp 0 = 1) := fun μ ↦ by
    obtain ⟨hmem, hmin⟩ := hbr μ 0
    obtain ⟨ht0, ht1⟩ := mem_polyhedralBox1_iff.mp hmem
    set t := ((xResp μ).ofLp 0).ofLp 0
    have hle0 : p.penalizedEfficiency μ ((xResp μ).ofLp 0) ≤ p.penalizedEfficiency μ y0 :=
      hmin hy0_mem
    have hle1 : p.penalizedEfficiency μ ((xResp μ).ofLp 0) ≤ p.penalizedEfficiency μ y1 :=
      hmin hy1_mem
    rw [hpen_eq, hpen_eq, show y0.ofLp 0 = 0 from rfl] at hle0
    rw [hpen_eq, hpen_eq, show y1.ofLp 0 = 1 from rfl] at hle1
    have hge3 := hhalf_ge t ht0
    have hlt_imp : μ < 1 / 2 → t = 1 := fun hμ_lt ↦ by
      by_contra hne1
      have hlt1 : t < 1 := lt_of_le_of_ne ht1 hne1
      have ht2_lt : t ^ 2 < 1 := by nlinarith
      nlinarith
    refine ⟨?_, hlt_imp⟩
    rcases lt_trichotomy μ (1 / 2) with hlt | rfl | hgt
    · exact Or.inr (hlt_imp hlt)
    · have hnum_le : t * (t - 1) ^ 2 * (t + 2) ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hq : 0 < t * (t - 1) ^ 2 * (t + 2) / (2 * (t ^ 2 + 1)) :=
          div_pos hpos (by positivity)
        linarith [halg t]
      have hfac0 : t * (t - 1) ^ 2 = 0 := by
        nlinarith [mul_nonneg ht0 (sq_nonneg (t - 1))]
      exact (mul_eq_zero.mp hfac0).imp id fun hsq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · left
      by_contra hne0
      nlinarith [sq_pos_of_pos (lt_of_le_of_ne ht0 (Ne.symm hne0))]
  have hr_ne : M.aggregateRiskResidual xResp μStar ≠ 0 := by
    rw [MultiAgentModel.aggregateRiskResidual_apply, MultiAgentModel.aggregateRisk_apply,
      Fin.sum_univ_one]
    change quadForm p.sigma ((xResp μStar).ofLp 0) - 1 / 2 ≠ 0
    rw [hq_eq]
    rcases (h01 μStar).1 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hμ_eq0 : μStar = 0 := (mul_eq_zero.mp hcompl).resolve_right hr_ne
  subst hμ_eq0
  rw [MultiAgentModel.aggregateRiskResidual_apply, MultiAgentModel.aggregateRisk_apply,
    Fin.sum_univ_one] at hr_le
  change quadForm p.sigma ((xResp 0).ofLp 0) - 1 / 2 ≤ 0 at hr_le
  rw [hq_eq, (h01 0).2 (by norm_num)] at hr_le; norm_num at hr_le

/-! ### Coupled VE Convergence (`\label{thm:ve-rate}(a)`): Projected Pseudo-Gradient -/

/-- **`R`-linear convergence of projected pseudo-gradient iteration (`\label{thm:ve-rate}(a)`)**:
general step size `τ ∈ (0, 2 m_F / L_F²)`:
let `C` be a nonempty complete convex subset of a real inner product space `E`, and let `F : E → E`
be `mF`-strongly monotone (`0 < mF`) and `LF`-Lipschitz on `C`. Then for any `τ ∈ (0, 2 mF / LF²)`:
1. the contraction factor `η = Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)` satisfies `0 ≤ η < 1`;
2. `F` has a unique variational inequality solution `x⋆` on `C`;
3. the projected iteration `x (k + 1) = P_C(x k - τ • F (x k))` started at any `x 0 ∈ C` satisfies
   `‖x k - x⋆‖ ≤ η ^ k * ‖x 0 - x⋆‖` for all `k`. -/
theorem ve_projected_iteration_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) {F : E → E} {mF LF τ : ℝ}
    (hmF : 0 < mF) (hτ_pos : 0 < τ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn C mF F)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ LF * ‖x - y‖)
    (hτ_hi : τ < 2 * mF / LF ^ 2) :
    let η := Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)
    0 ≤ η ∧ η < 1 ∧
      ∃! xStar, GameTheory.IsVariationalInequalitySol C F xStar ∧
        ∀ (x : ℕ → E), x 0 ∈ C →
          (∀ k, x (k + 1) = GameTheory.hilbertProjection C hne hcomp hconv (x k - τ • F (x k))) →
          ∀ k, ‖x k - xStar‖ ≤ η ^ k * ‖x 0 - xStar‖ := by
  have hLF_sq_pos : 0 < LF ^ 2 := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (sq_nonneg LF), div_zero] at hτ_hi; linarith
  set Labs := |LF|
  have hlip_abs : ∀ x ∈ C, ∀ y ∈ C, ‖F x - F y‖ ≤ Labs * ‖x - y‖ := fun x hx y hy ↦
    (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self LF) (norm_nonneg _))
  let Tτ : E → E := fun z ↦ GameTheory.hilbertProjection C hne hcomp hconv (z - τ • F z)
  set η := Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)
  have hrad_lt_one : 1 - 2 * τ * mF + τ ^ 2 * LF ^ 2 < 1 := by
    nlinarith [(lt_div_iff₀ hLF_sq_pos).mp hτ_hi]
  have hstep_sq : ∀ x ∈ C, ∀ y ∈ C,
      ‖Tτ x - Tτ y‖ ^ 2 ≤ (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2) * ‖x - y‖ ^ 2 := by
    intro x hx y hy
    have hproj := (GameTheory.lipschitzWith_one_hilbertProjection C hne hcomp hconv).dist_le_mul
      (x - τ • F x) (y - τ • F y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
    rw [show (x - τ • F x) - (y - τ • F y) = (x - y) - τ • (F x - F y) by rw [smul_sub]; abel]
      at hproj
    have hsq1 : ‖Tτ x - Tτ y‖ ^ 2 ≤ ‖(x - y) - τ • (F x - F y)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj 2
    have hexp : ‖(x - y) - τ • (F x - F y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * τ * inner ℝ (F x - F y) (x - y) + τ ^ 2 * ‖F x - F y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y), norm_smul,
        Real.norm_of_nonneg hτ_pos.le, mul_pow]; ring
    have hF_sq : ‖F x - F y‖ ^ 2 ≤ LF ^ 2 * ‖x - y‖ ^ 2 := by
      simpa [Labs, mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hlip_abs x hx y hy) 2
    nlinarith [hstrong x hx y hy]
  have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
  have hη_lt_one : η < 1 := by
    rcases lt_or_ge (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2) 0 with hneg | hnn
    · rw [show η = 0 from Real.sqrt_eq_zero_of_nonpos hneg.le]; exact zero_lt_one
    · exact (Real.sqrt_lt_sqrt hnn hrad_lt_one).trans_eq Real.sqrt_one
  have hstep : ∀ x ∈ C, ∀ y ∈ C, ‖Tτ x - Tτ y‖ ≤ η * ‖x - y‖ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne_xy
    · simp
    · have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne_xy)
      have hsq := hstep_sq x hx y hy
      have hnn : 0 ≤ 1 - 2 * τ * mF + τ ^ 2 * LF ^ 2 :=
        nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq) hxy_pos
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  obtain ⟨xStar, hxStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv hmF
      (le_max_left mF Labs) hstrong fun x hx y hy ↦
        (hlip_abs x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_right mF Labs) (norm_nonneg _))
  have hfix : Tτ xStar = xStar :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hτ_pos).mp
      hxStar
  refine ⟨hη_nonneg, hη_lt_one, xStar, ⟨hxStar, fun x hx0 hxrec k ↦ ?_⟩,
    fun y hy ↦ huniq y hy.1⟩
  have hmem : ∀ m, x m ∈ C := fun m ↦ by
    induction m with
    | zero => exact hx0
    | succ m _ => rw [hxrec m]; exact GameTheory.hilbertProjection_mem C hne hcomp hconv _
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show x (m + 1) - xStar = Tτ (x m) - Tτ xStar by rw [hxrec m, hfix]]
    calc ‖Tτ (x m) - Tτ xStar‖ ≤ η * ‖x m - xStar‖ := hstep (x m) (hmem m) xStar hxStar.mem
      _ ≤ η * (η ^ m * ‖x 0 - xStar‖) := mul_le_mul_of_nonneg_left ih hη_nonneg
      _ = η ^ (m + 1) * ‖x 0 - xStar‖ := by rw [pow_succ']; ring

private theorem ve_optimal_step_minimizes_factor {mF LF : ℝ} (hmF : 0 < mF) (hle : mF ≤ LF) :
    let τStar := mF / LF ^ 2
    0 < τStar ∧ τStar < 2 * mF / LF ^ 2 ∧
      Real.sqrt (1 - 2 * τStar * mF + τStar ^ 2 * LF ^ 2) = Real.sqrt (1 - mF ^ 2 / LF ^ 2) ∧
      ∀ τ : ℝ, Real.sqrt (1 - mF ^ 2 / LF ^ 2) ≤
        Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2) := by
  have hLF_pos : 0 < LF := lt_of_lt_of_le hmF hle
  have hLF2_pos : 0 < LF ^ 2 := sq_pos_of_pos hLF_pos
  dsimp only
  have heq : 1 - 2 * (mF / LF ^ 2) * mF + (mF / LF ^ 2) ^ 2 * LF ^ 2 = 1 - mF ^ 2 / LF ^ 2 := by
    field_simp [hLF2_pos.ne']; ring
  refine ⟨div_pos hmF hLF2_pos, div_lt_div_of_pos_right (by linarith) hLF2_pos,
    congrArg Real.sqrt heq, fun τ ↦ Real.sqrt_le_sqrt ?_⟩
  have hexp : (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2) - (1 - mF ^ 2 / LF ^ 2) =
      (τ * LF - mF / LF) ^ 2 := by field_simp [hLF_pos.ne']; ring
  linarith [sq_nonneg (τ * LF - mF / LF)]

/-- **`R`-linear convergence of the multi-agent projected pseudo-gradient iteration
(`\label{thm:ve-rate}(a)`)**: if `M.pseudoGradient` is `mF`-strongly monotone (`0 < mF`) and
`LF`-Lipschitz on nonempty complete convex `M.jointFeasibleSet`, then:
1. for every `τ ∈ (0, 2 mF / LF²)`, the projected pseudo-gradient iteration contracts with factor
   `η(τ) = √(1 - 2 τ mF + τ² LF²) < 1` to the unique VE `x⋆`;
2. when `mF ≤ LF`, the optimal step `τ⋆ = mF / LF² ∈ (0, 2 mF / LF²)` minimizes `η(τ)` over `ℝ`
   and achieves contraction factor `η⋆ = √(1 - mF² / LF²) < 1`. -/
theorem MultiAgentModel.ve_projected_iteration_rate {n d : ℕ} (M : MultiAgentModel n d)
    (hne : M.jointFeasibleSet.Nonempty) (hcomp : IsComplete M.jointFeasibleSet)
    (hconv : Convex ℝ M.jointFeasibleSet) {mF LF : ℝ} (hmF : 0 < mF)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn M.jointFeasibleSet mF M.pseudoGradient)
    (hlip : ∀ x ∈ M.jointFeasibleSet, ∀ y ∈ M.jointFeasibleSet,
      ‖M.pseudoGradient x - M.pseudoGradient y‖ ≤ LF * ‖x - y‖) :
    (∀ τ : ℝ, 0 < τ → τ < 2 * mF / LF ^ 2 →
      let η := Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)
      0 ≤ η ∧ η < 1 ∧
        ∃! xStar, M.IsVariationalEquilibrium xStar ∧
          ∀ (x : ℕ → MultiAgentModel.JointSpace n d), x 0 ∈ M.jointFeasibleSet →
            (∀ k, x (k + 1) = GameTheory.hilbertProjection M.jointFeasibleSet hne hcomp hconv
              (x k - τ • M.pseudoGradient (x k))) →
            ∀ k, ‖x k - xStar‖ ≤ η ^ k * ‖x 0 - xStar‖) ∧
    (mF ≤ LF →
      let τStar := mF / LF ^ 2
      let ηStar := Real.sqrt (1 - mF ^ 2 / LF ^ 2)
      0 < τStar ∧ τStar < 2 * mF / LF ^ 2 ∧ 0 ≤ ηStar ∧ ηStar < 1 ∧
        (∀ τ : ℝ, ηStar ≤ Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)) ∧
        ∃! xStar, M.IsVariationalEquilibrium xStar ∧
          ∀ (x : ℕ → MultiAgentModel.JointSpace n d), x 0 ∈ M.jointFeasibleSet →
            (∀ k, x (k + 1) = GameTheory.hilbertProjection M.jointFeasibleSet hne hcomp hconv
              (x k - τStar • M.pseudoGradient (x k))) →
            ∀ k, ‖x k - xStar‖ ≤ ηStar ^ k * ‖x 0 - xStar‖) := by
  have hgen : ∀ τ : ℝ, 0 < τ → τ < 2 * mF / LF ^ 2 →
      let η := Real.sqrt (1 - 2 * τ * mF + τ ^ 2 * LF ^ 2)
      0 ≤ η ∧ η < 1 ∧
        ∃! xStar, M.IsVariationalEquilibrium xStar ∧
          ∀ (x : ℕ → MultiAgentModel.JointSpace n d), x 0 ∈ M.jointFeasibleSet →
            (∀ k, x (k + 1) = GameTheory.hilbertProjection M.jointFeasibleSet hne hcomp hconv
              (x k - τ • M.pseudoGradient (x k))) →
            ∀ k, ‖x k - xStar‖ ≤ η ^ k * ‖x 0 - xStar‖ := fun τ hτ0 hτhi ↦ by
    simpa only [MultiAgentModel.isVariationalEquilibrium_def] using
      ve_projected_iteration_contraction hne hcomp hconv hmF hτ0 hstrong hlip hτhi
  refine ⟨hgen, fun hle ↦ ?_⟩
  obtain ⟨hτ0, hτhi, heq_η, hmin⟩ := ve_optimal_step_minimizes_factor hmF hle
  obtain ⟨hη0, hη1, hex⟩ := hgen (mF / LF ^ 2) hτ0 hτhi
  rw [heq_η] at hη0 hη1 hex
  exact ⟨hτ0, hτhi, hη0, hη1, hmin, hex⟩

end CoupledVEIteration

end

end Papers.arxiv_2610_36350
