module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranali Roy Chowdhury, Soumyendu Raha, "A
   graph based advection framework for climate-driven species distribution", arXiv:2604.05423,
   https://arxiv.org/abs/2604.05423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05423.GraphAdvection
public import Papers.arxiv_2604_05423.SpectralStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thermal Niche Response, Reaction-Diffusion-Advection Dynamics, and Persistence Criteria

Formalization of Section 3 (`Results and ecological relevance`) of Pranali Roy Chowdhury and
Soumyendu Raha, *A graph based advection framework for climate-driven species distribution*
(`arXiv:2604.05423`):

1. **Gaussian thermal birth rate and logistic reaction dynamics**:
   defines `thermalBirthRate`, `intrinsicGrowthRate`, `localReaction`, and `reactionField`,
   proving unimodality around `θOpt`, equilibrium characterization (`0` and `1 - δ / γ`), and
   domination by the linearization `(γ - δ) * u` on `0 ≤ u`.
2. **Graph reaction-diffusion-advection (RDA) system and linearized operator**:
   defines `rdaField`, `algoRdaField`, and `linearizedOperator`, compares `advectionMatrix`
   with `upwindAdvectionMatrix`, proves `IsMetzler (linearizedOperator ...)` for `0 ≤ d, α`, and
   proves componentwise domination `rdaField ... u i ≤ (linearizedOperator ... *ᵥ u) i`.
3. **Global persistence and extinction stability**:
   proves global asymptotic stability of the extinction state `u = 0` on nonnegative trajectories
   whenever `principalEigenvalue (linearizedOperator ...) < 0` via Metzler comparison
   `0 ≤ u t i ≤ (NormedSpace.exp (t • M) *ᵥ u 0) i`, establishes linear instability when
   `0 < principalEigenvalue (linearizedOperator ...)`, and provides a 3-node counterexample
   showing that `0 < principalEigenvalue M` alone does not guarantee persistence in every node
   when `d = 0` and an unsuitable source node receives zero inflow.
4. **Node-specific persistence under pure advection**:
   defines `nodeInflow` and `nodeEquilibriumDensity`, proving existence and uniqueness of a
   strictly positive equilibrium root `uᵢ* > 0` whenever `α * nodeInflow ... > 0` even if
   `rᵢ < 0`, together with necessity of positive inflow when `rᵢ ≤ α`.
5. **Gaussian random field rescaling and corridor-loss isolation**:
   formalizes `gaussianFieldCovMatrix` symmetry, `rescaleField` range and monotonicity on `[a, b]`,
   `corridorLossFraction`, and reduction of `rdaField` to `localReaction` at isolated nodes.

## Main declarations

- `thermalBirthRate`, `intrinsicGrowthRate`, `localReaction`, `reactionField`
- `rdaField`, `algoRdaField`, `linearizedOperator`, `linearizedOperator_isMetzler`,
  `rdaField_le_linearizedOperator_mulVec`
- `globalExtinction_exp_decay_of_principalEigenvalue_neg`,
  `globalExtinction_tendsto_zero_of_principalEigenvalue_neg`,
  `globalExtinction_unstable_of_principalEigenvalue_pos`,
  `pathThree_pos_principalEigenvalue_not_all_nodes_persist`
- `nodeInflow`, `nodeEquilibriumDensity`, `nodeEquilibriumDensity_pos`,
  `nodeEquilibriumDensity_solves_balance`, `nodeEquilibriumDensity_unique_pos`,
  `not_exists_pos_balance_of_inflow_eq_zero`, `pureAdvection_node_equilibrium_of_pos_inflow`
- `gaussianFieldCovMatrix`, `gaussianFieldCovMatrix_isSymm`, `rescaleField`,
  `rescaleField_mem_Icc`, `corridorLossFraction`, `rdaField_eq_localReaction_of_isolated`

## Source correspondence

- `Main_Manuscript.tex`:
  - Section 3, Eq. (10) (lines 369–374): `thermalBirthRate`, `thermalBirthRate_at_opt`,
    `thermalBirthRate_le_opt`, `thermalBirthRate_anti_of_deviation`.
  - Section 3.1, Eqs. (11)–(13) (lines 386–409): `localReaction`, `rdaField`,
    `linearizedOperator`, `linearizedOperator_isMetzler`,
    `globalExtinction_exp_decay_of_principalEigenvalue_neg`,
    `globalExtinction_tendsto_zero_of_principalEigenvalue_neg`,
    `globalExtinction_unstable_of_principalEigenvalue_pos`.
  - Section 3.1, Node-specific persistence (lines 411–502): `nodeInflow`,
    `nodeEquilibriumDensity`, `nodeEquilibriumDensity_pos`,
    `nodeEquilibriumDensity_solves_balance`, `nodeEquilibriumDensity_unique_pos`,
    `pureAdvection_node_equilibrium_of_pos_inflow`.
  - Section 3.2 (lines 534–545): `gaussianFieldCovMatrix`, `gaussianFieldCovMatrix_isSymm`,
    `rescaleField`, `rescaleField_mem_Icc`.
  - Section 3.4 (lines 596–602): `corridorLossFraction`, `equalDiffusivityAdvection_op`,
    `rdaField_eq_localReaction_of_isolated`.

## Formalization Notes

- In Section 3.1 (`Global Persistence`, line 408), the manuscript states that whenever
  `λ₁(Θ, d, α) > 0`, the population persists *in all nodes* at `u_* = 1 - δ / γ(Θ)`. Without
  irreducibility/connectivity assumptions, `λ₁ > 0` does not guarantee persistence in every node:
  `pathThree_pos_principalEigenvalue_not_all_nodes_persist` constructs a 3-node path (`d = 0`,
  `α = 1`) with `λ₁(M) ≥ 2 > 0` where node `0` is locally unsuitable (`r₀ < 0`) and has zero
  inflow, so `u₀(t) → 0` exponentially. In addition, `1 - δ / γ(Θᵢ)` is a spatial equilibrium only
  when `d = α = 0` or `Θ` is constant across patches.
- Between Algorithm 1 (lines 280–284) and the node-level balance equations (lines 433, 456), the
  manuscript writes `A_u^{adv} = A_u^{dir} - (A_u^{dir})ᵀ + diag(d^{out} - d^{in})` in Algorithm 1
  but uses the upwind out-Laplacian `upwindAdvectionMatrix = D^{out} - (A_u^{dir})ᵀ` in the node
  ODE `duᵢ/dt = uᵢ(rᵢ - α) - γᵢ uᵢ² + α ∑_{j → i} uⱼ`. Both operators are compared in
  `advectionMatrix_sub_upwindAdvectionMatrix_mulVec_apply`.
-/

@[expose] public section

open Finset Matrix NormedSpace SimpleGraph

namespace Papers.arxiv_2604_05423

section ThermalResponseAndLocalDynamics

/-- Gaussian per-capita birth rate response `γ(θ) = γOpt * exp(-(θ - θOpt)² / (2 * s²))`
to environmental temperature `θ`. -/
noncomputable def thermalBirthRate (γOpt s θOpt θ : ℝ) : ℝ :=
  γOpt * Real.exp (-((θ - θOpt) ^ 2) / (2 * s ^ 2))

/-- Definitional unfolding of `thermalBirthRate`. -/
lemma thermalBirthRate_def (γOpt s θOpt θ : ℝ) :
    thermalBirthRate γOpt s θOpt θ = γOpt * Real.exp (-((θ - θOpt) ^ 2) / (2 * s ^ 2)) := rfl

/-- `thermalBirthRate` is nonnegative whenever `0 ≤ γOpt`. -/
theorem thermalBirthRate_nonneg {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt θ : ℝ) :
    0 ≤ thermalBirthRate γOpt s θOpt θ :=
  mul_nonneg hγ (Real.exp_nonneg _)

/-- `thermalBirthRate` is strictly positive whenever `0 < γOpt`. -/
theorem thermalBirthRate_pos {γOpt : ℝ} (hγ : 0 < γOpt) (s θOpt θ : ℝ) :
    0 < thermalBirthRate γOpt s θOpt θ :=
  mul_pos hγ (Real.exp_pos _)

/-- At the optimal temperature `θ = θOpt`, `thermalBirthRate` attains `γOpt`. -/
@[simp]
theorem thermalBirthRate_at_opt (γOpt s θOpt : ℝ) :
    thermalBirthRate γOpt s θOpt θOpt = γOpt := by
  simp [thermalBirthRate_def]

/-- For `0 ≤ γOpt`, `thermalBirthRate` is bounded above by `γOpt`. -/
theorem thermalBirthRate_le_opt {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt θ : ℝ) :
    thermalBirthRate γOpt s θOpt θ ≤ γOpt := by
  rw [thermalBirthRate_def]
  have harg : -((θ - θOpt) ^ 2) / (2 * s ^ 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [sq_nonneg (θ - θOpt)]
    · positivity
  calc γOpt * Real.exp (-((θ - θOpt) ^ 2) / (2 * s ^ 2))
    _ ≤ γOpt * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hγ
    _ = γOpt := by simp

/-- Thermal birth rate decreases monotonically as deviation `|θ - θOpt|` increases (`s ≠ 0`). -/
theorem thermalBirthRate_anti_of_deviation {γOpt s : ℝ} (hγ : 0 ≤ γOpt) (hs : s ≠ 0)
    (θOpt θ₁ θ₂ : ℝ) (hdev : |θ₁ - θOpt| ≤ |θ₂ - θOpt|) :
    thermalBirthRate γOpt s θOpt θ₂ ≤ thermalBirthRate γOpt s θOpt θ₁ := by
  rw [thermalBirthRate_def, thermalBirthRate_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ
  have hsq : (θ₁ - θOpt) ^ 2 ≤ (θ₂ - θOpt) ^ 2 := by
    nlinarith [abs_nonneg (θ₁ - θOpt), sq_abs (θ₁ - θOpt), sq_abs (θ₂ - θOpt)]
  have hden : 0 < 2 * s ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Net intrinsic growth rate `r(θ) = γ(θ) - δ` at environmental condition `θ`. -/
noncomputable def intrinsicGrowthRate (γOpt s θOpt δ θ : ℝ) : ℝ :=
  thermalBirthRate γOpt s θOpt θ - δ

/-- Definitional unfolding of `intrinsicGrowthRate`. -/
lemma intrinsicGrowthRate_def (γOpt s θOpt δ θ : ℝ) :
    intrinsicGrowthRate γOpt s θOpt δ θ = thermalBirthRate γOpt s θOpt θ - δ := rfl

/-- Local logistic-mortality reaction term `F(u) = γ * u * (1 - u) - δ * u`. -/
def localReaction (γ δ u : ℝ) : ℝ :=
  γ * u * (1 - u) - δ * u

/-- Definitional unfolding of `localReaction`. -/
lemma localReaction_def (γ δ u : ℝ) :
    localReaction γ δ u = γ * u * (1 - u) - δ * u := rfl

/-- `u = 0` is always a local equilibrium of `localReaction`. -/
@[simp]
theorem localReaction_zero (γ δ : ℝ) : localReaction γ δ 0 = 0 := by
  simp [localReaction_def]

/-- Characterization of local equilibria of `localReaction`: for `γ ≠ 0`, `F(u) = 0` iff
`u = 0` or `u = 1 - δ / γ`. -/
theorem localReaction_eq_zero_iff {γ : ℝ} (hγ : γ ≠ 0) (δ u : ℝ) :
    localReaction γ δ u = 0 ↔ u = 0 ∨ u = 1 - δ / γ := by
  rw [localReaction_def]
  have hfac : γ * u * (1 - u) - δ * u = u * (γ * (1 - u - δ / γ)) := by
    field_simp
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (rfl | hγ0 | hlin)
    · exact Or.inl rfl
    · exact absurd hγ0 hγ
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by ring))

/-- On nonnegative densities `0 ≤ u` with `0 ≤ γ`, `localReaction γ δ u` is bounded above by its
linearization `(γ - δ) * u`. -/
theorem localReaction_le_linear {γ : ℝ} (hγ : 0 ≤ γ) (δ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    localReaction γ δ u ≤ (γ - δ) * u := by
  rw [localReaction_def]
  have hsq : 0 ≤ γ * (u * u) := mul_nonneg hγ (mul_nonneg hu hu)
  linarith [show γ * u * (1 - u) - δ * u = (γ - δ) * u - γ * (u * u) by ring]

/-- Patchwise reaction vector field `Fᵢ(uᵢ, Θᵢ)` across all nodes `i : V`. -/
noncomputable def reactionField {V : Type*} (Θ : V → ℝ) (γOpt s θOpt δ : ℝ) (u : V → ℝ)
    (i : V) : ℝ :=
  localReaction (thermalBirthRate γOpt s θOpt (Θ i)) δ (u i)

end ThermalResponseAndLocalDynamics

section ReactionDiffusionAdvectionSystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full graph reaction-diffusion-advection (RDA) vector field using the upwind advection
operator `upwindAdvectionMatrix`:
`du/dt = F(u, Θ) - d • L *ᵥ u - α • A^{up} *ᵥ u`. -/
noncomputable def rdaField (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    (γOpt s θOpt δ d α : ℝ) (u : V → ℝ) : V → ℝ :=
  reactionField Θ γOpt s θOpt δ u +
    (-d • G.lapMatrix ℝ - α • upwindAdvectionMatrix G Θ θOpt) *ᵥ u

/-- Alternative graph RDA vector field using Algorithm 1's skew-symmetric-plus-divergence
operator `advectionMatrix`. -/
noncomputable def algoRdaField (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    (γOpt s θOpt δ d α : ℝ) (u : V → ℝ) : V → ℝ :=
  reactionField Θ γOpt s θOpt δ u +
    (-d • G.lapMatrix ℝ - α • advectionMatrix G Θ θOpt) *ᵥ u

/-- Exact entrywise difference between `advectionMatrix` and `upwindAdvectionMatrix` applied to a
density vector `u`: `(A^{adv} u)ᵢ - (A^{up} u)ᵢ = ∑ j, v_{ij} u_j - (∑ j, v_{ji}) u_i`. -/
theorem advectionMatrix_sub_upwindAdvectionMatrix_mulVec_apply (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) (u : V → ℝ) (i : V) :
    (advectionMatrix G Θ θOpt *ᵥ u) i - (upwindAdvectionMatrix G Θ θOpt *ᵥ u) i =
      (∑ j : V, directedAdjacencyMatrix G Θ θOpt i j * u j) -
        (∑ j : V, directedAdjacencyMatrix G Θ θOpt j i) * u i := by
  have hadv : (advectionMatrix G Θ θOpt *ᵥ u) i =
      (∑ j : V, (directedAdjacencyMatrix G Θ θOpt i j -
        directedAdjacencyMatrix G Θ θOpt j i) * u j) +
      (∑ k : V, (directedAdjacencyMatrix G Θ θOpt i k -
        directedAdjacencyMatrix G Θ θOpt k i)) * u i := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      advectionMatrix_apply_diag, add_comm]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [advectionMatrix_apply_of_ne G Θ θOpt (Finset.ne_of_mem_erase hj).symm]
  have hup : (upwindAdvectionMatrix G Θ θOpt *ᵥ u) i =
      (∑ k : V, directedAdjacencyMatrix G Θ θOpt i k) * u i -
        ∑ j : V, directedAdjacencyMatrix G Θ θOpt j i * u j := by
    simp only [Matrix.mulVec, dotProduct, upwindAdvectionMatrix_apply, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [hij.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hadv, hup]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- When `directedAdjacencyMatrix G Θ θOpt` is symmetric, Algorithm 1's skew-symmetric-plus-
divergence operator `advectionMatrix` vanishes identically (`advectionMatrix = 0`). -/
theorem advectionMatrix_eq_zero_of_isSymm (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ)
    (hsymm : (directedAdjacencyMatrix G Θ θOpt).IsSymm) :
    advectionMatrix G Θ θOpt = 0 := by
  have hk : ∀ a b : V, directedAdjacencyMatrix G Θ θOpt a b =
      directedAdjacencyMatrix G Θ θOpt b a :=
    fun a b ↦ congr_fun (congr_fun hsymm b) a
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [advectionMatrix_apply_diag, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hk, sub_self]
  · rw [advectionMatrix_apply_of_ne G Θ θOpt hij, Matrix.zero_apply, hk, sub_self]

/-- Linearized Jacobian matrix `M(Θ, d, α) = R - d L - α A^{up}` at the extinction equilibrium
`u = 0`, where `R = diag(γ(Θᵢ) - δ)`. -/
noncomputable def linearizedOperator (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    (γOpt s θOpt δ d α : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ intrinsicGrowthRate γOpt s θOpt δ (Θ i)) -
    d • G.lapMatrix ℝ - α • upwindAdvectionMatrix G Θ θOpt

/-- For all nonnegative diffusion and advection rates `0 ≤ d` and `0 ≤ α`, the linearized
operator `M(Θ, d, α)` is a Metzler matrix (all off-diagonal entries are nonnegative). -/
theorem linearizedOperator_isMetzler (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    (γOpt s θOpt δ : ℝ) {d α : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α) :
    IsMetzler (linearizedOperator G Θ γOpt s θOpt δ d α) := by
  rw [isMetzler_def]
  intro i j hij
  simp only [linearizedOperator, Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte,
    Matrix.smul_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, upwindAdvectionMatrix_apply,
    smul_eq_mul, zero_sub]
  have hadj : 0 ≤ (G.adjMatrix ℝ) i j := by
    by_cases h : G.Adj i j <;> simp [h, SimpleGraph.adjMatrix_apply]
  have hdir : 0 ≤ directedAdjacencyMatrix G Θ θOpt j i :=
    directedAdjacencyMatrix_nonneg G Θ θOpt j i
  have h1 : 0 ≤ d * (G.adjMatrix ℝ) i j := mul_nonneg hd hadj
  have h2 : 0 ≤ α * directedAdjacencyMatrix G Θ θOpt j i := mul_nonneg hα hdir
  linarith

/-- On nonnegative population vectors `0 ≤ u`, the nonlinear RDA vector field is bounded above
componentwise by the linearized vector field `M(Θ, d, α) *ᵥ u`. -/
theorem rdaField_le_linearizedOperator_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt δ d α : ℝ)
    {u : V → ℝ} (hu : ∀ i : V, 0 ≤ u i) (i : V) :
    rdaField G Θ γOpt s θOpt δ d α u i ≤
      (linearizedOperator G Θ γOpt s θOpt δ d α *ᵥ u) i := by
  have hreact : reactionField Θ γOpt s θOpt δ u i ≤
      intrinsicGrowthRate γOpt s θOpt δ (Θ i) * u i := by
    rw [reactionField, intrinsicGrowthRate_def]
    exact localReaction_le_linear (thermalBirthRate_nonneg hγ s θOpt (Θ i)) δ (hu i)
  have hlin : (linearizedOperator G Θ γOpt s θOpt δ d α *ᵥ u) i =
      intrinsicGrowthRate γOpt s θOpt δ (Θ i) * u i +
        ((-d • G.lapMatrix ℝ - α • upwindAdvectionMatrix G Θ θOpt) *ᵥ u) i := by
    simp only [linearizedOperator, Matrix.sub_mulVec, Matrix.neg_mulVec, neg_smul,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [rdaField, Pi.add_apply, hlin]
  linarith

/-- When advection vanishes (`α = 0`), `linearizedOperator` is symmetric, so `principalEigenvalue`
is realized as an actual real eigenvalue with a nonzero real eigenvector. -/
theorem exists_real_eigenvector_of_advection_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (γOpt s θOpt δ d : ℝ) :
    ∃ φ : V → ℝ, φ ≠ 0 ∧
      linearizedOperator G Θ γOpt s θOpt δ d 0 *ᵥ φ =
        principalEigenvalue (linearizedOperator G Θ γOpt s θOpt δ d 0) • φ := by
  refine exists_real_eigenvector_principalEigenvalue_of_isSymm ?_
  rw [Matrix.IsSymm, linearizedOperator, zero_smul, sub_zero, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.diagonal_transpose, (G.isSymm_lapMatrix ℝ).eq]

end ReactionDiffusionAdvectionSystem

section GlobalPersistence

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

private lemma hasDerivAt_exp_sub_smul (M : Matrix V V ℝ) (t s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • M))
      (-(M * NormedSpace.exp ((t - s) • M))) s := by
  have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s := (hasDerivAt_id s).const_sub t
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • M))
      ((-1 : ℝ) • (NormedSpace.exp ((t - s) • M) * M)) s :=
    (hasDerivAt_exp_smul_const M (t - s)).scomp s hsub
  have hcomm : Commute (NormedSpace.exp ((t - s) • M)) M :=
    ((Commute.refl M).smul_left (t - s)).exp_left
  convert hexp using 1
  rw [hcomm.eq, neg_one_smul]

private lemma hasDerivAt_exp_sub_mulVec_apply (M : Matrix V V ℝ) {u : ℝ → V → ℝ}
    {u' : V → ℝ} {t s : ℝ}
    (hode : ∀ i : V, HasDerivAt (fun τ ↦ u τ i) (u' i) s) (i : V) :
    HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp ((t - τ) • M) *ᵥ u τ) i)
      ((NormedSpace.exp ((t - s) • M) *ᵥ (u' - M *ᵥ u s)) i) s := by
  have hexp := hasDerivAt_exp_sub_smul M t s
  let entryCLM : V → (Matrix V V ℝ →L[ℝ] ℝ) := fun j ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun X : Matrix V V ℝ ↦ X i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hterm : ∀ j : V,
      HasDerivAt (fun τ : ℝ ↦ entryCLM j (NormedSpace.exp ((t - τ) • M)) * u τ j)
        (entryCLM j (-(M * NormedSpace.exp ((t - s) • M))) * u s j +
          entryCLM j (NormedSpace.exp ((t - s) • M)) * u' j) s := fun j ↦
    (((entryCLM j).hasFDerivAt.comp_hasDerivAt s hexp).mul (hode j))
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset V))
    (A := fun (j : V) (τ : ℝ) ↦ entryCLM j (NormedSpace.exp ((t - τ) • M)) * u τ j)
    (A' := fun (j : V) ↦
      entryCLM j (-(M * NormedSpace.exp ((t - s) • M))) * u s j +
        entryCLM j (NormedSpace.exp ((t - s) • M)) * u' j)
    fun (j : V) _ ↦ hterm j
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change entryCLM j (NormedSpace.exp ((t - τ) • M)) * u τ j =
      NormedSpace.exp ((t - τ) • M) i j * u τ j
    rfl
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have h1 : (∑ j : V, entryCLM j (NormedSpace.exp ((t - s) • M)) * u' j) =
        ∑ j : V, NormedSpace.exp ((t - s) • M) i j * u' j := rfl
    have hcomm : Commute M (NormedSpace.exp ((t - s) • M)) :=
      ((Commute.refl M).smul_right (t - s)).exp_right
    have h2 : (∑ j : V, entryCLM j (-(M * NormedSpace.exp ((t - s) • M))) * u s j) =
        -(∑ x : V, NormedSpace.exp ((t - s) • M) i x * ∑ y : V, M x y * u s y) := by
      change (∑ j : V, (-(M * NormedSpace.exp ((t - s) • M))) i j * u s j) =
        -(∑ x : V, NormedSpace.exp ((t - s) • M) i x * ∑ y : V, M x y * u s y)
      rw [hcomm.eq]
      simp only [Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, h2]
    ring

/-- **Theorem 3.1 (Metzler comparison bound for the nonlinear RDA system)**:
for `0 ≤ γOpt`, `0 ≤ d`, `0 ≤ α`, every nonnegative solution `u : ℝ → V → ℝ` of the full
nonlinear RDA system `du/dt = rdaField G Θ γOpt s θOpt δ d α u` satisfies the entrywise linear
upper bound `u t i ≤ (NormedSpace.exp (t • M) *ᵥ u 0) i` for all `0 ≤ t` and `i : V`. -/
theorem nonlinearRDA_le_exp_linearized (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt δ : ℝ) {d α : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α)
    {u : ℝ → V → ℝ} (hu_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ i : V, 0 ≤ u t i)
    (hode : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivAt (fun τ ↦ u τ i) (rdaField G Θ γOpt s θOpt δ d α (u t) i) t)
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    u t i ≤ (NormedSpace.exp (t • linearizedOperator G Θ γOpt s θOpt δ d α) *ᵥ u 0) i := by
  let M := linearizedOperator G Θ γOpt s θOpt δ d α
  have hMetz : IsMetzler M := linearizedOperator_isMetzler G Θ γOpt s θOpt δ hd hα
  let w : ℝ → ℝ := fun τ ↦ (NormedSpace.exp ((t - τ) • M) *ᵥ u τ) i
  have hw_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt w ((NormedSpace.exp ((t - τ) • M) *ᵥ
        (rdaField G Θ γOpt s θOpt δ d α (u τ) - M *ᵥ u τ)) i) τ := by
    intro τ hτ
    exact hasDerivAt_exp_sub_mulVec_apply M (hode τ hτ.1) i
  have hw_anti : AntitoneOn w (Set.Icc (0 : ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · intro τ hτ
      exact (hw_deriv τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      have hmem : τ ∈ Set.Icc (0 : ℝ) t := interior_subset hτ
      exact (hw_deriv τ hmem).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hmem : τ ∈ Set.Icc (0 : ℝ) t := interior_subset hτ
      rw [(hw_deriv τ hmem).deriv]
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hexp_nn : 0 ≤ (NormedSpace.exp ((t - τ) • M)) i j :=
        exp_smul_nonneg_of_isMetzler hMetz (sub_nonneg.mpr hmem.2) i j
      have hdiff_np : rdaField G Θ γOpt s θOpt δ d α (u τ) j - (M *ᵥ u τ) j ≤ 0 :=
        sub_nonpos.mpr
          (rdaField_le_linearizedOperator_mulVec G Θ hγ s θOpt δ d α (hu_nonneg τ hmem.1) j)
      exact mul_nonpos_of_nonneg_of_nonpos hexp_nn hdiff_np
  have hle := hw_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, sub_zero] at hle
  exact hle

/-- **Theorem 3.1 (Global exponential extinction when `λ₁(M(Θ, d, α)) < 0`)**:
when `principalEigenvalue (linearizedOperator G Θ γOpt s θOpt δ d α) < 0` (with `0 ≤ γOpt`,
`0 ≤ d`, `0 ≤ α`), there exist `C > 0` and `η > 0` such that every nonnegative trajectory `u` of
the full nonlinear RDA system decays exponentially:
`‖u t‖ ≤ C * Real.exp (-η * t) * ‖u 0‖` for all `0 ≤ t`. -/
theorem globalExtinction_exp_decay_of_principalEigenvalue_neg (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt δ : ℝ)
    {d α : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hneg : principalEigenvalue (linearizedOperator G Θ γOpt s θOpt δ d α) < 0) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ {u : ℝ → V → ℝ},
        (∀ t : ℝ, 0 ≤ t → ∀ i : V, 0 ≤ u t i) →
        (∀ t : ℝ, 0 ≤ t → ∀ i : V,
          HasDerivAt (fun τ ↦ u τ i) (rdaField G Θ γOpt s θOpt δ d α (u t) i) t) →
        ∀ {t : ℝ}, 0 ≤ t → ‖u t‖ ≤ C * Real.exp (-η * t) * ‖u 0‖ := by
  obtain ⟨C, η, hC, hη, hlin⟩ := exists_exp_smul_norm_le_of_principalEigenvalue_neg hneg
  refine ⟨C, η, hC, hη, fun {u} hu_nn hode {t} ht ↦ ?_⟩
  have hnorm_le : ‖u t‖ ≤
      ‖NormedSpace.exp (t • linearizedOperator G Θ γOpt s θOpt δ d α) *ᵥ u 0‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hcomp := nonlinearRDA_le_exp_linearized G Θ hγ s θOpt δ hd hα hu_nn hode ht i
    have hnn := hu_nn t ht i
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact le_trans hcomp (le_trans (le_abs_self _)
      (norm_le_pi_norm (NormedSpace.exp (t • linearizedOperator G Θ γOpt s θOpt δ d α) *ᵥ u 0) i))
  exact le_trans hnorm_le (hlin ht (u 0))

/-- **Theorem 3.1 (Global asymptotic attraction to `u = 0` when `λ₁(M(Θ, d, α)) < 0`)**:
every nonnegative trajectory `u` of the full nonlinear RDA system converges to `0` as `t → ∞`, and
`0` is Lyapunov stable on nonnegative initial conditions. -/
theorem globalExtinction_tendsto_zero_of_principalEigenvalue_neg (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) {γOpt : ℝ} (hγ : 0 ≤ γOpt) (s θOpt δ : ℝ)
    {d α : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hneg : principalEigenvalue (linearizedOperator G Θ γOpt s θOpt δ d α) < 0) :
    (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {u : ℝ → V → ℝ},
        (∀ t : ℝ, 0 ≤ t → ∀ i : V, 0 ≤ u t i) →
        (∀ t : ℝ, 0 ≤ t → ∀ i : V,
          HasDerivAt (fun τ ↦ u τ i) (rdaField G Θ γOpt s θOpt δ d α (u t) i) t) →
        ‖u 0‖ < δ₀ → ∀ {t : ℝ}, 0 ≤ t → ‖u t‖ < ε) ∧
    (∀ {u : ℝ → V → ℝ},
      (∀ t : ℝ, 0 ≤ t → ∀ i : V, 0 ≤ u t i) →
      (∀ t : ℝ, 0 ≤ t → ∀ i : V,
        HasDerivAt (fun τ ↦ u τ i) (rdaField G Θ γOpt s θOpt δ d α (u t) i) t) →
      Filter.Tendsto u Filter.atTop (nhds 0)) := by
  obtain ⟨C, η, hC, hη, hdecay⟩ :=
    globalExtinction_exp_decay_of_principalEigenvalue_neg G Θ hγ s θOpt δ hd hα hneg
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun {u} hu_nn hode hu0 {t} ht ↦ ?_⟩
    have hexp_le : Real.exp (-η * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have h1 := hdecay hu_nn hode ht
    have h2 : C * Real.exp (-η * t) * ‖u 0‖ ≤ C * ‖u 0‖ := by
      have hfac : 0 ≤ C * ‖u 0‖ := mul_nonneg hC.le (norm_nonneg _)
      calc C * Real.exp (-η * t) * ‖u 0‖
        _ = (C * ‖u 0‖) * Real.exp (-η * t) := by ring
        _ ≤ (C * ‖u 0‖) * 1 := mul_le_mul_of_nonneg_left hexp_le hfac
        _ = C * ‖u 0‖ := by ring
    have h3 : C * ‖u 0‖ < ε := by
      have := mul_lt_mul_of_pos_left hu0 hC
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    linarith
  · intro u hu_nn hode
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_tendsto : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-η * t) * ‖u 0‖)
        Filter.atTop (nhds 0) := by
      have hlin_tendsto : Filter.Tendsto (fun t : ℝ ↦ -η * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) Filter.tendsto_id
      have hexp_tendsto : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-η * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin_tendsto
      simpa using (hexp_tendsto.const_mul C).mul_const ‖u 0‖
    refine squeeze_zero_norm' ?_ hbound_tendsto
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hdecay hu_nn hode ht

/-- **Theorem 3.1 (Linear instability of extinction when `0 < λ₁(M(Θ, d, α))`)**:
on a nonempty finite vertex set, whenever `0 < principalEigenvalue (linearizedOperator ...)`, the
linearized system `du/dt = M(Θ, d, α) *ᵥ u` admits an exponentially unbounded trajectory. -/
theorem globalExtinction_unstable_of_principalEigenvalue_pos [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (γOpt s θOpt δ d α : ℝ)
    (hpos : 0 < principalEigenvalue (linearizedOperator G Θ γOpt s θOpt δ d α)) :
    ∃ v₀ : V → ℝ, v₀ ≠ 0 ∧
      ∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧
        B ≤ ‖NormedSpace.exp (t • linearizedOperator G Θ γOpt s θOpt δ d α) *ᵥ v₀‖ :=
  exists_linear_orbit_unbounded_of_principalEigenvalue_pos hpos

/-- Temperature profile `Θ = [0, 25, 25]` on `pathThreeGraph` used to witness that
`principalEigenvalue M > 0` does not guarantee persistence in every node when `d = 0`. -/
def pathThreeSuboptimalSourceTheta : Fin 3 → ℝ
  | 0 => 0
  | 1 => 25
  | 2 => 25

/-- **Counterexample to all-node persistence under `λ₁(M) > 0` without irreducibility**:
on `pathThreeGraph` (`0 — 1 — 2`) with `Θ = [0, 25, 25]`, `θOpt = 25`, `γOpt = 3`, `s = 2`,
`δ = 1`, `d = 0`, `α = 1`, the linearized operator `M` has `2 ≤ principalEigenvalue M` (hence
`0 < principalEigenvalue M`), yet for every nonnegative trajectory `u` of the pure-advection
system (`d = 0`), the population at node `0` decays exponentially (`u t 0 ≤ Real.exp (-t) * u 0 0`)
and converges to `0`. -/
theorem pathThree_pos_principalEigenvalue_not_all_nodes_persist :
    let M := linearizedOperator pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1
    (2 : ℝ) ≤ principalEigenvalue M ∧ 0 < principalEigenvalue M ∧
      ∀ {u : ℝ → Fin 3 → ℝ},
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, 0 ≤ u t i) →
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3,
          HasDerivAt (fun τ ↦ u τ i)
            (rdaField pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1 (u t) i) t) →
        (∀ {t : ℝ}, 0 ≤ t → u t 0 ≤ Real.exp (-t) * u 0 0) ∧
        Filter.Tendsto (fun t : ℝ ↦ u t 0) Filter.atTop (nhds 0) := by
  have ht0 : optimalTarget pathThreeGraph pathThreeSuboptimalSourceTheta 25 0 = some 1 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeSuboptimalSourceTheta 25 ?_
      ⟨by simp, ?_⟩
    · intro a ha b hb _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
    · intro k hk
      fin_cases k <;> simp at hk
      norm_num [thermalDeviation_def, pathThreeSuboptimalSourceTheta]
  have ht1 : optimalTarget pathThreeGraph pathThreeSuboptimalSourceTheta 25 1 = some 2 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeSuboptimalSourceTheta 25 ?_
      ⟨by simp, ?_⟩
    · intro a ha b hb heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> first
        | (exfalso; revert ha hb; decide)
        | rfl
        | (norm_num [thermalDeviation_def, pathThreeSuboptimalSourceTheta] at heq)
    · intro k hk
      fin_cases k <;> simp at hk <;>
        norm_num [thermalDeviation_def, pathThreeSuboptimalSourceTheta]
  have ht2 : optimalTarget pathThreeGraph pathThreeSuboptimalSourceTheta 25 2 = some 1 := by
    refine optimalTarget_eq_some_of_injOn pathThreeGraph pathThreeSuboptimalSourceTheta 25 ?_
      ⟨by simp, ?_⟩
    · intro a ha b hb _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      fin_cases a <;> fin_cases b <;> revert ha hb <;> decide
    · intro k hk
      fin_cases k <;> simp at hk
      norm_num [thermalDeviation_def, pathThreeSuboptimalSourceTheta]
  let M := linearizedOperator pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1
  let φ : Fin 3 → ℂ := fun i ↦ if i = 0 then 0 else 1
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    simp [φ] at h1
  have hr1 : intrinsicGrowthRate 3 2 25 1 (pathThreeSuboptimalSourceTheta 1) = 2 := by
    simp [intrinsicGrowthRate_def, pathThreeSuboptimalSourceTheta]
    norm_num
  have hr2 : intrinsicGrowthRate 3 2 25 1 (pathThreeSuboptimalSourceTheta 2) = 2 := by
    simp [intrinsicGrowthRate_def, pathThreeSuboptimalSourceTheta]
    norm_num
  have heig : (M.map Complex.ofReal) *ᵥ φ = (2 : ℂ) • φ := by
    ext i
    fin_cases i
    · simp [M, φ, linearizedOperator, upwindAdvectionMatrix_apply, directedAdjacencyMatrix_apply,
        ht0, ht1, ht2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [M, φ, linearizedOperator, upwindAdvectionMatrix_apply, directedAdjacencyMatrix_apply,
        ht1, ht2, hr1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [M, φ, linearizedOperator, upwindAdvectionMatrix_apply, directedAdjacencyMatrix_apply,
        ht1, ht2, hr2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hmem_spec : (2 : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.toLin'_apply] using heig), hφ_ne⟩
  have h2_le : (2 : ℝ) ≤ principalEigenvalue M := by
    have h := re_le_principalEigenvalue_of_mem_spectrum hmem_spec
    simpa using h
  refine ⟨h2_le, by linarith, fun {u} hu_nn hode ↦ ?_⟩
  have h0_bound : ∀ t : ℝ, 0 ≤ t →
      rdaField pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1 (u t) 0 ≤ -u t 0 := by
    intro t ht
    have hγ0_pos : 0 ≤ thermalBirthRate 3 2 25 (pathThreeSuboptimalSourceTheta 0) :=
      thermalBirthRate_nonneg (by norm_num) 2 25 _
    have hu0_nn : 0 ≤ u t 0 := hu_nn t ht 0
    have hstep :
        rdaField pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1 (u t) 0 =
          localReaction (thermalBirthRate 3 2 25 (pathThreeSuboptimalSourceTheta 0)) 1 (u t 0) -
            u t 0 := by
      simp [rdaField, reactionField, upwindAdvectionMatrix_apply, directedAdjacencyMatrix_apply,
        ht0, ht1, ht2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    have hloc := localReaction_le_linear hγ0_pos 1 hu0_nn
    have hγ0_le : thermalBirthRate 3 2 25 (pathThreeSuboptimalSourceTheta 0) ≤ 3 :=
      thermalBirthRate_le_opt (by norm_num) 2 25 _
    have hγ0_small : thermalBirthRate 3 2 25 (pathThreeSuboptimalSourceTheta 0) ≤ 1 := by
      rw [thermalBirthRate_def, pathThreeSuboptimalSourceTheta]
      have hexp_le : Real.exp (-((0 - 25 : ℝ) ^ 2) / (2 * 2 ^ 2)) ≤ Real.exp (-2) := by
        refine Real.exp_le_exp.mpr ?_
        norm_num
      have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg]
        have h2_lt_e : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [this]
          nlinarith [Real.exp_pos 1]
        have hinv : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4_le
        norm_num at hinv
        exact hinv
      linarith
    nlinarith
  have hdecay0 : ∀ {t : ℝ}, 0 ≤ t → u t 0 ≤ Real.exp (-t) * u 0 0 := by
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ Real.exp s * u s 0
    have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt ψ (Real.exp s * (u s 0 +
          rdaField pathThreeGraph pathThreeSuboptimalSourceTheta 3 2 25 1 0 1 (u s) 0)) s := by
      intro s hs
      have hd := (Real.hasDerivAt_exp s).mul (hode s hs.1 0)
      convert hd using 1
      ring
    have hψ_anti : AntitoneOn ψ (Set.Icc (0 : ℝ) t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · intro s hs
        exact (hψ_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        have hmem : s ∈ Set.Icc (0 : ℝ) t := interior_subset hs
        exact (hψ_deriv s hmem).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem : s ∈ Set.Icc (0 : ℝ) t := interior_subset hs
        rw [(hψ_deriv s hmem).deriv]
        have hb := h0_bound s hmem.1
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg s) (by linarith)
    have hle := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    simp only [ψ, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-t))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  refine ⟨hdecay0, ?_⟩
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * u 0 0) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).mul_const (u 0 0)
  refine squeeze_zero' ?_ ?_ hlim0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact hu_nn t ht 0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay0 ht

end GlobalPersistence

section NodeSpecificPersistence

/-- Total directed advective inflow `∑ j, A^{dir}_{ji} u_j` entering patch `i`. -/
noncomputable def nodeInflow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Θ : V → ℝ) (θOpt : ℝ) (u : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, directedAdjacencyMatrix G Θ θOpt j i * u j

/-- Node-level pure-advection balance identity at any non-isolated patch `i`
(`(G.neighborFinset i).Nonempty`):
`rdaField G Θ γOpt s θOpt δ 0 α u i =`
`u i * (rᵢ - α) - γᵢ * (u i)² + α * nodeInflow G Θ θOpt u i`. -/
theorem pureAdvection_rdaField_apply_of_nonempty_neighbors
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Θ : V → ℝ) (γOpt s θOpt δ α : ℝ) (u : V → ℝ) {i : V}
    (hne : (G.neighborFinset i).Nonempty) :
    rdaField G Θ γOpt s θOpt δ 0 α u i =
      u i * (intrinsicGrowthRate γOpt s θOpt δ (Θ i) - α) -
        thermalBirthRate γOpt s θOpt (Θ i) * (u i) ^ 2 +
        α * nodeInflow G Θ θOpt u i := by
  rw [rdaField, Pi.add_apply, reactionField, localReaction_def, intrinsicGrowthRate_def,
    neg_zero, zero_smul, zero_sub, Matrix.neg_mulVec, Pi.neg_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, upwindAdvectionMatrix_mulVec_apply,
    rowSumDegree_directedAdjacencyMatrix, ite_eq_left_iff.mpr fun hnot ↦ absurd hne hnot,
    one_mul, nodeInflow]
  ring

/-- Explicit positive equilibrium density at patch `i` under pure advection (`d = 0`):
`uᵢ* = ((r - α) + √((r - α)² + 4 γ α I)) / (2 γ)`. -/
noncomputable def nodeEquilibriumDensity (γ r α inflowVal : ℝ) : ℝ :=
  ((r - α) + Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal)) / (2 * γ)

/-- **Theorem 3.2 (Positivity of `nodeEquilibriumDensity`)**:
for `0 < γ` and `0 < α * inflowVal`, `0 < nodeEquilibriumDensity γ r α inflowVal` regardless of the
sign of `r` (even when `r < 0`). -/
theorem nodeEquilibriumDensity_pos {γ : ℝ} (hγ : 0 < γ) (r : ℝ) {α inflowVal : ℝ}
    (hinflow : 0 < α * inflowVal) :
    0 < nodeEquilibriumDensity γ r α inflowVal := by
  rw [nodeEquilibriumDensity]
  refine div_pos ?_ (by positivity)
  have hdisc : (r - α) ^ 2 < (r - α) ^ 2 + 4 * γ * α * inflowVal := by
    have : 0 < 4 * γ * (α * inflowVal) := by positivity
    linarith
  have hsqrt_gt : |r - α| < Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have habs : -(r - α) ≤ |r - α| := neg_le_abs _
  linarith

/-- **Theorem 3.2 (Equilibrium equation satisfaction)**:
for `0 < γ` and `0 ≤ α * inflowVal`, `u* = nodeEquilibriumDensity γ r α inflowVal` solves the
node equilibrium quadratic `u* (r - α) - γ (u*)² + α * inflowVal = 0`. -/
theorem nodeEquilibriumDensity_solves_balance {γ : ℝ} (hγ : 0 < γ) (r : ℝ) {α inflowVal : ℝ}
    (hinflow : 0 ≤ α * inflowVal) :
    nodeEquilibriumDensity γ r α inflowVal * (r - α) -
      γ * (nodeEquilibriumDensity γ r α inflowVal) ^ 2 + α * inflowVal = 0 := by
  rw [nodeEquilibriumDensity]
  have hdisc_nn : 0 ≤ (r - α) ^ 2 + 4 * γ * α * inflowVal := by
    have : 0 ≤ 4 * γ * (α * inflowVal) := by positivity
    linarith [sq_nonneg (r - α)]
  have hsq : Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal) ^ 2 =
      (r - α) ^ 2 + 4 * γ * α * inflowVal := Real.sq_sqrt hdisc_nn
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hrad : (r - α) ^ 2 + α * 4 * γ * inflowVal = (r - α) ^ 2 + 4 * γ * α * inflowVal := by
    ring
  field_simp
  rw [hrad]
  have hident :
      ((r - α) + Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal)) *
        ((r - α) * 2 - ((r - α) + Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal))) +
      α * γ * inflowVal * 2 ^ 2 =
      ((r - α) ^ 2 + 4 * γ * α * inflowVal) -
        Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal) ^ 2 := by ring
  linarith

/-- **Theorem 3.2 (Uniqueness of positive equilibrium root)**:
when `0 < γ` and `0 < α * inflowVal`, `nodeEquilibriumDensity γ r α inflowVal` is the unique
strictly positive solution of `u * (r - α) - γ * u² + α * inflowVal = 0`. -/
theorem nodeEquilibriumDensity_unique_pos {γ : ℝ} (hγ : 0 < γ) (r : ℝ) {α inflowVal : ℝ}
    (hinflow : 0 < α * inflowVal) {u : ℝ} (hu : 0 < u) :
    u * (r - α) - γ * u ^ 2 + α * inflowVal = 0 ↔
      u = nodeEquilibriumDensity γ r α inflowVal := by
  constructor
  · intro heq
    have hcomp : (2 * γ * u - (r - α)) ^ 2 = (r - α) ^ 2 + 4 * γ * α * inflowVal := by
      nlinarith
    have hpos_lhs : 0 < 2 * γ * u - (r - α) := by
      have : 0 < γ * u ^ 2 := by positivity
      nlinarith
    have hsqrt : Real.sqrt ((r - α) ^ 2 + 4 * γ * α * inflowVal) = 2 * γ * u - (r - α) := by
      rw [← hcomp, Real.sqrt_sq hpos_lhs.le]
    rw [nodeEquilibriumDensity, hsqrt]
    have hγ_ne : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  · rintro rfl
    exact nodeEquilibriumDensity_solves_balance hγ r hinflow.le

/-- **Theorem 3.2 (Sharpness / necessity of positive inflow when `r ≤ α`)**:
if `0 < γ`, `r ≤ α`, and `α * inflowVal = 0`, no strictly positive density `u > 0` solves the
node balance equation `u * (r - α) - γ * u² + α * inflowVal = 0`. -/
theorem not_exists_pos_balance_of_inflow_eq_zero {γ : ℝ} (hγ : 0 < γ) {r α inflowVal : ℝ}
    (hr : r ≤ α) (hinflow : α * inflowVal = 0) {u : ℝ} (hu : 0 < u) :
    u * (r - α) - γ * u ^ 2 + α * inflowVal ≠ 0 := by
  have h1 : u * (r - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)
  have h2 : 0 < γ * u ^ 2 := by positivity
  linarith

/-- **Theorem 3.2 (Network-level node persistence under pure advection)**:
at any non-isolated patch `i` with `0 < γOpt` and positive advective inflow
`0 < α * nodeInflow G Θ θOpt u i`, updating patch `i` to
`u₀ = nodeEquilibriumDensity (γ i) (r i) α (nodeInflow G Θ θOpt u i)` produces a strictly positive
density `0 < u₀` that zeroes the `i`-th component of the pure-advection RDA vector field. -/
theorem pureAdvection_node_equilibrium_of_pos_inflow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ) {γOpt : ℝ} (hγ : 0 < γOpt)
    (s θOpt δ α : ℝ) (u : V → ℝ) {i : V} (hne : (G.neighborFinset i).Nonempty)
    (hinflow : 0 < α * nodeInflow G Θ θOpt u i) :
    let u₀ := nodeEquilibriumDensity
      (thermalBirthRate γOpt s θOpt (Θ i))
      (intrinsicGrowthRate γOpt s θOpt δ (Θ i))
      α (nodeInflow G Θ θOpt u i)
    0 < u₀ ∧ rdaField G Θ γOpt s θOpt δ 0 α (Function.update u i u₀) i = 0 := by
  intro u₀
  have hγi : 0 < thermalBirthRate γOpt s θOpt (Θ i) := thermalBirthRate_pos hγ s θOpt (Θ i)
  have hinflow_upd : nodeInflow G Θ θOpt (Function.update u i u₀) i = nodeInflow G Θ θOpt u i := by
    simp only [nodeInflow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      rw [directedAdjacencyMatrix_diag]
      simp
    · simp [Function.update_of_ne hji]
  refine ⟨nodeEquilibriumDensity_pos hγi _ hinflow, ?_⟩
  rw [pureAdvection_rdaField_apply_of_nonempty_neighbors G Θ γOpt s θOpt δ α _ hne,
    Function.update_self, hinflow_upd]
  exact nodeEquilibriumDensity_solves_balance hγi _ hinflow.le

end NodeSpecificPersistence

section GaussianFieldAndCorridorLoss

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- Graph-Laplacian heat-kernel covariance matrix `Σ(σ) = exp((-σ² / 2) • L)` from Section 3.2. -/
noncomputable def gaussianFieldCovMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) :
    Matrix V V ℝ :=
  NormedSpace.exp ((-σ ^ 2 / 2) • G.lapMatrix ℝ)

/-- The Gaussian random field covariance matrix `gaussianFieldCovMatrix G σ` is symmetric. -/
theorem gaussianFieldCovMatrix_isSymm (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) :
    (gaussianFieldCovMatrix G σ).IsSymm := by
  rw [gaussianFieldCovMatrix, Matrix.IsSymm, ← Matrix.exp_transpose, Matrix.transpose_smul,
    (G.isSymm_lapMatrix ℝ).eq]

omit [DecidableEq V] in
/-- Min-max affine rescaling of an environmental field `Θ : V → ℝ` onto `[a, b]` (Section 3.2). -/
noncomputable def rescaleField [Nonempty V] (a b : ℝ) (Θ : V → ℝ) (i : V) : ℝ :=
  let θMin := Finset.univ.inf' Finset.univ_nonempty Θ
  let θMax := Finset.univ.sup' Finset.univ_nonempty Θ
  a + (b - a) * ((Θ i - θMin) / (θMax - θMin))

omit [DecidableEq V] in
/-- Whenever `a ≤ b` and `Θ` is non-constant (`min Θ < max Θ`), `rescaleField a b Θ i ∈ [a, b]`
for every patch `i`. -/
theorem rescaleField_mem_Icc [Nonempty V] {a b : ℝ} (hab : a ≤ b) {Θ : V → ℝ}
    (hspan : Finset.univ.inf' Finset.univ_nonempty Θ <
      Finset.univ.sup' Finset.univ_nonempty Θ) (i : V) :
    rescaleField a b Θ i ∈ Set.Icc a b := by
  let θMin := Finset.univ.inf' Finset.univ_nonempty Θ
  let θMax := Finset.univ.sup' Finset.univ_nonempty Θ
  have hmin_le : θMin ≤ Θ i := Finset.inf'_le Θ (Finset.mem_univ i)
  have hle_max : Θ i ≤ θMax := Finset.le_sup' Θ (Finset.mem_univ i)
  have hden : 0 < θMax - θMin := sub_pos.mpr hspan
  have hfrac_nn : 0 ≤ (Θ i - θMin) / (θMax - θMin) := div_nonneg (sub_nonneg.mpr hmin_le) hden.le
  have hfrac_le : (Θ i - θMin) / (θMax - θMin) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right hle_max θMin)
  rw [rescaleField, Set.mem_Icc]
  constructor
  · have : 0 ≤ (b - a) * ((Θ i - θMin) / (θMax - θMin)) :=
      mul_nonneg (sub_nonneg.mpr hab) hfrac_nn
    linarith
  · have : (b - a) * ((Θ i - θMin) / (θMax - θMin)) ≤ (b - a) * 1 :=
      mul_le_mul_of_nonneg_left hfrac_le (sub_nonneg.mpr hab)
    linarith

/-- Corridor loss fraction `ρ = removedEdges / origEdges` (Section 3.4). -/
noncomputable def corridorLossFraction (origEdges removedEdges : ℕ) : ℝ :=
  (removedEdges : ℝ) / (origEdges : ℝ)

/-- For `0 < origEdges` and `removedEdges ≤ origEdges`, `corridorLossFraction` lies in `[0, 1]`. -/
theorem corridorLossFraction_mem_Icc {origEdges removedEdges : ℕ} (horig : 0 < origEdges)
    (hle : removedEdges ≤ origEdges) :
    corridorLossFraction origEdges removedEdges ∈ Set.Icc (0 : ℝ) 1 := by
  rw [corridorLossFraction, Set.mem_Icc]
  have horig_pos : (0 : ℝ) < (origEdges : ℝ) := Nat.cast_pos.mpr horig
  exact ⟨div_nonneg (Nat.cast_nonneg _) horig_pos.le,
    (div_le_one horig_pos).mpr (Nat.cast_le.mpr hle)⟩

/-- Equal diffusivity and advection strength (`d = α`, Section 3.4): the net spatial dispersal
operator simplifies to `-d • (L + A^{up})`. -/
theorem equalDiffusivityAdvection_op (G : SimpleGraph V) [DecidableRel G.Adj] (Θ : V → ℝ)
    (θOpt d : ℝ) :
    -d • G.lapMatrix ℝ - d • upwindAdvectionMatrix G Θ θOpt =
      -d • (G.lapMatrix ℝ + upwindAdvectionMatrix G Θ θOpt) := by
  rw [smul_add, neg_smul, neg_smul, sub_eq_add_neg]

/-- **Section 3.4 (Isolated-patch reduction under complete corridor loss)**:
if all corridors incident to patch `i` have been removed (`G'.neighborFinset i = ∅`), both
diffusive and advective fluxes at `i` vanish, so `rdaField` reduces purely to the local
reaction dynamics `localReaction (thermalBirthRate γOpt s θOpt (Θ i)) δ (u i)`. -/
theorem rdaField_eq_localReaction_of_isolated (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (Θ : V → ℝ) (γOpt s θOpt δ d α : ℝ) (u : V → ℝ) {i : V}
    (hiso : G'.neighborFinset i = ∅) :
    rdaField G' Θ γOpt s θOpt δ d α u i =
      localReaction (thermalBirthRate γOpt s θOpt (Θ i)) δ (u i) := by
  have hlap : ((-d • G'.lapMatrix ℝ) *ᵥ u) i = 0 := by
    rw [neg_smul_lapMatrix_mulVec_apply, hiso, Finset.sum_empty, mul_zero]
  have hout : rowSumDegree (directedAdjacencyMatrix G' Θ θOpt) i = 0 := by
    rw [rowSumDegree_directedAdjacencyMatrix,
      ite_eq_right_iff.mpr fun hne ↦ absurd hne (Finset.not_nonempty_iff_eq_empty.mpr hiso)]
  have hin : ∑ j : V, directedAdjacencyMatrix G' Θ θOpt j i * u j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hv : directedAdjacencyMatrix G' Θ θOpt j i = 0 := by
      rw [directedAdjacencyMatrix_apply, ite_eq_right_iff]
      intro hdir
      have hadj : G'.Adj i j := (directedFlow_imp_adj G' Θ θOpt hdir).symm
      have hmem : j ∈ G'.neighborFinset i := (G'.mem_neighborFinset i j).mpr hadj
      rw [hiso] at hmem
      exact absurd hmem (Finset.notMem_empty j)
    rw [hv, zero_mul]
  have hadv : (upwindAdvectionMatrix G' Θ θOpt *ᵥ u) i = 0 := by
    rw [upwindAdvectionMatrix_mulVec_apply, hout, hin]
    ring
  rw [rdaField, Pi.add_apply, reactionField, Matrix.sub_mulVec, Pi.sub_apply, hlap,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hadv]
  ring

end GaussianFieldAndCorridorLoss

end Papers.arxiv_2604_05423
