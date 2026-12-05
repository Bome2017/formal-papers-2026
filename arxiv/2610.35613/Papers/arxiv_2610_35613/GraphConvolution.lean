module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph-Learning-Based Controller Parameter Optimization

This module formalizes the graph-convolutional reinforcement learning (GCN-DRL) framework for
tuning the adjustable parameters of the unified flexible terminal sliding-mode controller on the
three-channel Chua circuit, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_35613.discountedReturn`: finite-horizon discounted expected return, with
  expectation linearity (`discountedReturn_eq_sum_integral`), nonpositivity
  (`discountedReturn_nonpos`), geometric horizon bound (`abs_discountedReturn_le_div`), and
  one-step Bellman recursion (`discountedReturn_succ_horizon`).
* `Papers.arxiv_2610_35613.chuaCouplingGraph`, `chuaAdjacencyMatrix`, `chuaNormAdjacency`:
  three-node path coupling graph of the Chua circuit, its self-loop adjacency matrix
  $\mathbf{A}_c = I + A(\mathcal{G}_c)$, degree normalization $\mathbf{D}_c^{-1/2} \mathbf{A}_c
  \mathbf{D}_c^{-1/2}$, exact orthogonal eigenpairs with eigenvalues $1, \tfrac{1}{2},
  -\tfrac{1}{6}$, and $\ell_2$ spectral contractivity (`sum_sq_chuaNormAdjacency_mulVec_le`).
* `Papers.arxiv_2610_35613.chuaNodeFeatureMatrix`, `gcnLayer`, `gcnPropagate`: node-feature
  packing of state, sliding variable, and control channels, single-layer and multi-layer graph
  convolutional propagation, and Frobenius-energy Lipschitz stability bounds
  (`sum_sq_gcnLayer_sub_le`, `sum_sq_gcnPropagate_sub_le`).
* `Papers.arxiv_2610_35613.controllerParamVec`, `admissibleParamSet`, `learningReward`,
  `logisticBoundMap`: nine-parameter sliding/reaching vector, admissible design region
  ($\gamma_j > 0$, $\mu_i > 1$), quadratic stabilization reward with strict negative-definiteness
  (`learningReward_eq_zero_iff`, `learningReward_neg_of_ne_zero`), and smooth box-preserving map.
* `Papers.arxiv_2610_35613.tdTarget`, `criticLoss`, `actorBatchObjective`, `softTargetUpdate`:
  target value, mini-batch temporal-difference loss, Fréchet chain rule for the deterministic
  policy gradient (`hasFDerivAt_actorBatchObjective`), and Polyak soft target update convexity,
  exact $n$-step geometric error formula (`iterate_softTargetUpdate_sub`), and norm convergence
  (`tendsto_iterate_softTargetUpdate`).

## Source correspondence

* Section 5.1, Equation `\eqref{eq:return}`: `discountedReturn`, `discountedReturn_eq_sum_integral`,
  `discountedReturn_nonpos`, `abs_discountedReturn_le_div`, `discountedReturn_succ_horizon`.
* Section 5.2, Equations `\eqref{eq:adjacency}`–`\eqref{eq:gcn}`: `chuaCouplingGraph`,
  `chuaCouplingGraph_connected`, `chuaAdjacencyMatrix`, `chuaAdjacencyMatrix_eq_one_add_adjMatrix`,
  `chuaNormAdjacency`, `chuaNormAdjacency_mulVec_eigenvecOne`,
  `chuaNormAdjacency_mulVec_eigenvecHalf`, `chuaNormAdjacency_mulVec_eigenvecNegSixth`,
  `sum_sq_chuaNormAdjacency_mulVec_le`, `chuaNodeFeatureMatrix`, `gcnLayer`, `gcnPropagate`.
* Section 5.3, Equations `\eqref{eq:parameters}`–`\eqref{eq:reward}`: `controllerParamVec`,
  `admissibleParamSet`, `learningReward`, `learningReward_nonpos`, `learningReward_eq_zero_iff`.
* Section 5.4, Equations `\eqref{eq:actor}`–`\eqref{eq:soft_update}`: `logisticBoundMap`,
  `tdTarget`, `criticLoss`, `criticLoss_eq_zero_iff`, `actorBatchObjective`,
  `hasFDerivAt_actorBatchObjective`, `softTargetUpdate`, `softTargetUpdate_mem_convex`,
  `iterate_softTargetUpdate_sub`, `tendsto_iterate_softTargetUpdate`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open MeasureTheory Filter

namespace Papers.arxiv_2610_35613

/-! ### Finite-Horizon Discounted Expected Return -/

/-- Finite-horizon discounted expected return
$\int_\Omega \sum_{m=0}^{T_L} \lambda_d^m \mathcal{R}_{k+m}(\omega) \, d\mu(\omega)$ starting at
learning step `step` with horizon `horizon` and discount factor `lamD`. -/
noncomputable def discountedReturn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, (∑ m ∈ Finset.range (horizon + 1), lamD ^ m * reward (step + m) ω) ∂μ

/-- Definitional unfolding of `discountedReturn`. -/
theorem discountedReturn_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ) :
    discountedReturn μ lamD horizon step reward =
      ∫ ω, (∑ m ∈ Finset.range (horizon + 1), lamD ^ m * reward (step + m) ω) ∂μ := by
  rfl

/-- At horizon zero, the discounted return equals the single-step expected reward. -/
@[simp, grind =]
theorem discountedReturn_zero_horizon {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (step : ℕ) (reward : ℕ → Ω → ℝ) :
    discountedReturn μ lamD 0 step reward = ∫ ω, reward step ω ∂μ := by
  simp [discountedReturn]

/-- Linearity of expectation exchanges the finite horizon sum with Bochner integration when each
step reward in the horizon window is integrable. -/
theorem discountedReturn_eq_sum_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ)
    (hInt : ∀ m ≤ horizon, Integrable (reward (step + m)) μ) :
    discountedReturn μ lamD horizon step reward =
      ∑ m ∈ Finset.range (horizon + 1), lamD ^ m * ∫ ω, reward (step + m) ω ∂μ := by
  rw [discountedReturn_def, integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact integral_const_mul (lamD ^ m) (reward (step + m))
  · intro m hm
    exact (hInt m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).const_mul (lamD ^ m)

/-- Nonpositivity of the discounted return under a nonnegative discount factor and almost-everywhere
nonpositive step rewards. -/
theorem discountedReturn_nonpos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ)
    (hLam : 0 ≤ lamD)
    (hRew : ∀ m ≤ horizon, ∀ᵐ ω ∂μ, reward (step + m) ω ≤ 0) :
    discountedReturn μ lamD horizon step reward ≤ 0 := by
  rw [discountedReturn_def]
  apply integral_nonpos_of_ae
  have hAll : ∀ m ∈ Finset.range (horizon + 1), ∀ᵐ ω ∂μ,
      lamD ^ m * reward (step + m) ω ≤ 0 := by
    intro m hm
    have hmLe : m ≤ horizon := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hPow : 0 ≤ lamD ^ m := pow_nonneg hLam m
    filter_upwards [hRew m hmLe] with ω hω
    exact mul_nonpos_of_nonneg_of_nonpos hPow hω
  rw [← Filter.eventually_all_finset] at hAll
  filter_upwards [hAll] with ω hω
  exact Finset.sum_nonpos hω

/-- Uniform geometric horizon bound: on a probability space with discount factor
$\lambda_d \in [0, 1)$ and rewards bounded almost everywhere in magnitude by $M$, the discounted
return has magnitude at most $M / (1 - \lambda_d)$ uniformly in the horizon $T_L$. -/
theorem abs_discountedReturn_le_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lamD M : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ)
    (hLam0 : 0 ≤ lamD) (hLam1 : lamD < 1)
    (hBound : ∀ m ≤ horizon, ∀ᵐ ω ∂μ, |reward (step + m) ω| ≤ M) :
    |discountedReturn μ lamD horizon step reward| ≤ M / (1 - lamD) := by
  have hSubPos : 0 < 1 - lamD := sub_pos.mpr hLam1
  have hM : 0 ≤ M := by
    have h0 : ∀ᵐ ω ∂μ, |reward (step + 0) ω| ≤ M := hBound 0 (Nat.zero_le horizon)
    obtain ⟨ω, hω⟩ := h0.exists
    exact (abs_nonneg _).trans hω
  rw [discountedReturn_def]
  set f : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range (horizon + 1), lamD ^ m * reward (step + m) ω
  by_cases hf : Integrable f μ
  · have hAe : ∀ᵐ ω ∂μ, |f ω| ≤ M / (1 - lamD) := by
      have hAll : ∀ m ∈ Finset.range (horizon + 1), ∀ᵐ ω ∂μ,
          |reward (step + m) ω| ≤ M :=
        fun m hm ↦ hBound m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      rw [← Filter.eventually_all_finset] at hAll
      filter_upwards [hAll] with ω hω
      calc
        |f ω| ≤ ∑ m ∈ Finset.range (horizon + 1), |lamD ^ m * reward (step + m) ω| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ Finset.range (horizon + 1), lamD ^ m * |reward (step + m) ω| := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hLam0 m)]
        _ ≤ ∑ m ∈ Finset.range (horizon + 1), lamD ^ m * M := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact mul_le_mul_of_nonneg_left (hω m hm) (pow_nonneg hLam0 m)
        _ = (∑ m ∈ Finset.range (horizon + 1), lamD ^ m) * M := (Finset.sum_mul _ _ M).symm
        _ = (1 - lamD ^ (horizon + 1)) / (1 - lamD) * M := by
          rw [geom_sum_eq hLam1.ne]
          have hSubNe : lamD - 1 ≠ 0 := sub_ne_zero.mpr hLam1.ne
          field_simp [hSubPos.ne', hSubNe]
          ring
        _ ≤ 1 / (1 - lamD) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hLam0 _)) hSubPos.le
        _ = M / (1 - lamD) := by ring
    calc
      |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, M / (1 - lamD) ∂μ :=
        integral_mono_ae hf.abs (integrable_const (M / (1 - lamD))) hAe
      _ = M / (1 - lamD) := by simp
  · rw [integral_undef hf, abs_zero]
    exact div_nonneg hM hSubPos.le

/-- One-step Bellman recursion decomposing the horizon-$(T_L + 1)$ discounted return into the
immediate expected reward plus $\lambda_d$ times the shifted horizon-$T_L$ return. -/
theorem discountedReturn_succ_horizon {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lamD : ℝ) (horizon step : ℕ) (reward : ℕ → Ω → ℝ)
    (hInt : ∀ m ≤ horizon + 1, Integrable (reward (step + m)) μ) :
    discountedReturn μ lamD (horizon + 1) step reward =
      (∫ ω, reward step ω ∂μ) + lamD * discountedReturn μ lamD horizon (step + 1) reward := by
  have hIntShift : ∀ m ≤ horizon, Integrable (reward (step + 1 + m)) μ := by
    intro m hm
    have hEq : step + 1 + m = step + (m + 1) := by omega
    rw [hEq]
    exact hInt (m + 1) (Nat.add_le_add_right hm 1)
  rw [discountedReturn_eq_sum_integral μ lamD (horizon + 1) step reward hInt,
    discountedReturn_eq_sum_integral μ lamD horizon (step + 1) reward hIntShift,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hEq : step + (m + 1) = step + 1 + m := by omega
  rw [hEq, pow_succ', mul_assoc]

/-! ### Chua Coupling Graph and Normalized Adjacency Spectrum -/

/-- Three-node undirected simple graph representing the dynamical interconnections among the
three Chua state channels: channel `0` couples with `1`, and channel `1` couples with `0` and
`2`. -/
def chuaCouplingGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩

/-- Definitional characterization of `chuaCouplingGraph`. -/
theorem chuaCouplingGraph_def (i j : Fin 3) :
    chuaCouplingGraph.Adj i j =
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
  rfl

/-- Explicit adjacency characterization on `chuaCouplingGraph`. -/
@[simp, grind =]
theorem chuaCouplingGraph_adj_iff (i j : Fin 3) :
    chuaCouplingGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rfl

/-- Decidability of adjacency in `chuaCouplingGraph`. -/
instance instDecidableRelChuaCouplingAdj : DecidableRel chuaCouplingGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- The Chua coupling graph on three channels is connected via the central node `1`. -/
theorem chuaCouplingGraph_connected : chuaCouplingGraph.Connected := by
  rw [chuaCouplingGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun v ↦ ?_⟩
  fin_cases v
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp)

/-- Degree of channel `0` in the loop-free Chua coupling graph. -/
@[simp, grind =]
theorem chuaCouplingGraph_degree_zero : chuaCouplingGraph.degree 0 = 1 := by
  decide

/-- Degree of central channel `1` in the loop-free Chua coupling graph. -/
@[simp, grind =]
theorem chuaCouplingGraph_degree_one : chuaCouplingGraph.degree 1 = 2 := by
  decide

/-- Degree of channel `2` in the loop-free Chua coupling graph. -/
@[simp, grind =]
theorem chuaCouplingGraph_degree_two : chuaCouplingGraph.degree 2 = 1 := by
  decide

/-- Self-loop augmented adjacency matrix $\mathbf{A}_c$ of the three-channel Chua coupling
structure. -/
def chuaAdjacencyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]]

/-- Definitional unfolding of `chuaAdjacencyMatrix`. -/
theorem chuaAdjacencyMatrix_def :
    chuaAdjacencyMatrix = Matrix.of ![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]] := by
  rfl

/-- Evaluation of `chuaAdjacencyMatrix` entries on the underlying row vectors. -/
theorem chuaAdjacencyMatrix_apply (i j : Fin 3) :
    chuaAdjacencyMatrix i j = (![![1, 1, 0], ![1, 1, 1], ![0, 1, 1]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- Decomposition $\mathbf{A}_c = I_3 + A(\mathcal{G}_c)$ into self-connections plus the simple
graph adjacency matrix. -/
theorem chuaAdjacencyMatrix_eq_one_add_adjMatrix :
    chuaAdjacencyMatrix = 1 + chuaCouplingGraph.adjMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chuaAdjacencyMatrix_apply, SimpleGraph.adjMatrix_apply]

/-- Symmetry of the Chua self-loop adjacency matrix $\mathbf{A}_c$. -/
theorem chuaAdjacencyMatrix_isSymm : chuaAdjacencyMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chuaAdjacencyMatrix_apply, Matrix.transpose_apply]

/-- Row sum of channel `0` in $\mathbf{A}_c$ equals $2$. -/
@[simp, grind =]
theorem sum_chuaAdjacencyMatrix_zero : (∑ j : Fin 3, chuaAdjacencyMatrix 0 j) = 2 := by
  simp [chuaAdjacencyMatrix_apply, Fin.sum_univ_three]
  norm_num

/-- Row sum of central channel `1` in $\mathbf{A}_c$ equals $3$. -/
@[simp, grind =]
theorem sum_chuaAdjacencyMatrix_one : (∑ j : Fin 3, chuaAdjacencyMatrix 1 j) = 3 := by
  simp [chuaAdjacencyMatrix_apply, Fin.sum_univ_three]
  norm_num

/-- Row sum of channel `2` in $\mathbf{A}_c$ equals $2$. -/
@[simp, grind =]
theorem sum_chuaAdjacencyMatrix_two : (∑ j : Fin 3, chuaAdjacencyMatrix 2 j) = 2 := by
  simp [chuaAdjacencyMatrix_apply, Fin.sum_univ_three]
  norm_num

/-- Each row sum of $\mathbf{A}_c$ equals one (for the self-loop) plus the combinatorial degree in
`chuaCouplingGraph`. -/
theorem sum_chuaAdjacencyMatrix_eq_one_add_degree (i : Fin 3) :
    (∑ j : Fin 3, chuaAdjacencyMatrix i j) = 1 + (chuaCouplingGraph.degree i : ℝ) := by
  fin_cases i <;> simp <;> norm_num

/-- Vector $(2, 3, 2)$ of self-loop node degrees associated with $\mathbf{A}_c$. -/
def chuaDegreeVec : Fin 3 → ℝ := ![2, 3, 2]

/-- Definitional unfolding of `chuaDegreeVec`. -/
theorem chuaDegreeVec_def : chuaDegreeVec = ![2, 3, 2] := by rfl

/-- First entry of `chuaDegreeVec`. -/
@[simp, grind =]
theorem chuaDegreeVec_zero : chuaDegreeVec 0 = 2 := by rfl

/-- Second entry of `chuaDegreeVec`. -/
@[simp, grind =]
theorem chuaDegreeVec_one : chuaDegreeVec 1 = 3 := by rfl

/-- Third entry of `chuaDegreeVec`. -/
@[simp, grind =]
theorem chuaDegreeVec_two : chuaDegreeVec 2 = 2 := by rfl

/-- Each entry of `chuaDegreeVec` agrees with the corresponding row sum of $\mathbf{A}_c$. -/
theorem chuaDegreeVec_eq_row_sum (i : Fin 3) :
    chuaDegreeVec i = ∑ j : Fin 3, chuaAdjacencyMatrix i j := by
  fin_cases i <;> simp

/-- Diagonal degree matrix $\mathbf{D}_c = \mathrm{diag}(2, 3, 2)$ associated with
$\mathbf{A}_c$. -/
def chuaDegreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal chuaDegreeVec

/-- Definitional unfolding of `chuaDegreeMatrix`. -/
theorem chuaDegreeMatrix_def : chuaDegreeMatrix = Matrix.diagonal chuaDegreeVec := by rfl

/-- Entry formula for `chuaDegreeMatrix`. -/
@[simp, grind =]
theorem chuaDegreeMatrix_apply (i j : Fin 3) :
    chuaDegreeMatrix i j = if i = j then chuaDegreeVec i else 0 := by
  simp [chuaDegreeMatrix, Matrix.diagonal_apply]

/-- Inverse square-root degree matrix $\mathbf{D}_c^{-1/2} = \mathrm{diag}(1/\sqrt{2}, 1/\sqrt{3},
1/\sqrt{2})$. -/
noncomputable def chuaInvSqrtDegreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (chuaDegreeVec i))⁻¹

/-- Definitional unfolding of `chuaInvSqrtDegreeMatrix`. -/
theorem chuaInvSqrtDegreeMatrix_def :
    chuaInvSqrtDegreeMatrix = Matrix.diagonal fun i ↦ (Real.sqrt (chuaDegreeVec i))⁻¹ := by
  rfl

/-- Entry formula for `chuaInvSqrtDegreeMatrix`. -/
@[simp, grind =]
theorem chuaInvSqrtDegreeMatrix_apply (i j : Fin 3) :
    chuaInvSqrtDegreeMatrix i j = if i = j then (Real.sqrt (chuaDegreeVec i))⁻¹ else 0 := by
  simp [chuaInvSqrtDegreeMatrix, Matrix.diagonal_apply]

/-- Algebraic verification that $(\mathbf{D}_c^{-1/2})^2 \mathbf{D}_c = I_3$. -/
theorem chuaInvSqrtDegreeMatrix_sq_mul_degreeMatrix :
    chuaInvSqrtDegreeMatrix * chuaInvSqrtDegreeMatrix * chuaDegreeMatrix = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [chuaInvSqrtDegreeMatrix_def, chuaDegreeMatrix_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hs2, hs3] <;> linarith

/-- Symmetrically normalized adjacency matrix
$\hat{\mathbf{A}}_c = \mathbf{D}_c^{-1/2} \mathbf{A}_c \mathbf{D}_c^{-1/2}$ governing graph
convolution on the Chua coupling topology. -/
noncomputable def chuaNormAdjacency : Matrix (Fin 3) (Fin 3) ℝ :=
  chuaInvSqrtDegreeMatrix * chuaAdjacencyMatrix * chuaInvSqrtDegreeMatrix

/-- Definitional unfolding of `chuaNormAdjacency`. -/
theorem chuaNormAdjacency_def :
    chuaNormAdjacency =
      chuaInvSqrtDegreeMatrix * chuaAdjacencyMatrix * chuaInvSqrtDegreeMatrix := by
  rfl

/-- Entrywise formula for `chuaNormAdjacency` in terms of `chuaAdjacencyMatrix` and inverse
square-root node degrees. -/
@[simp, grind =]
theorem chuaNormAdjacency_apply (i j : Fin 3) :
    chuaNormAdjacency i j =
      (Real.sqrt (chuaDegreeVec i))⁻¹ * chuaAdjacencyMatrix i j *
        (Real.sqrt (chuaDegreeVec j))⁻¹ := by
  simp [chuaNormAdjacency, chuaInvSqrtDegreeMatrix]

/-- Symmetry of the normalized Chua adjacency matrix $\hat{\mathbf{A}}_c$. -/
theorem chuaNormAdjacency_isSymm : chuaNormAdjacency.IsSymm := by
  ext i j
  have hSym : chuaAdjacencyMatrix j i = chuaAdjacencyMatrix i j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun chuaAdjacencyMatrix_isSymm i) j
  simp only [Matrix.transpose_apply, chuaNormAdjacency_apply, hSym]
  ring

/-- Principal eigenvector $(\sqrt{2}, \sqrt{3}, \sqrt{2})$ of `chuaNormAdjacency` with eigenvalue
$1$. -/
noncomputable def chuaEigenvecOne : Fin 3 → ℝ :=
  ![Real.sqrt 2, Real.sqrt 3, Real.sqrt 2]

/-- Definitional unfolding of `chuaEigenvecOne`. -/
theorem chuaEigenvecOne_def :
    chuaEigenvecOne = ![Real.sqrt 2, Real.sqrt 3, Real.sqrt 2] := by rfl

/-- Component evaluation of `chuaEigenvecOne` at index `0`. -/
@[simp, grind =]
theorem chuaEigenvecOne_zero : chuaEigenvecOne 0 = Real.sqrt 2 := by rfl

/-- Component evaluation of `chuaEigenvecOne` at index `1`. -/
@[simp, grind =]
theorem chuaEigenvecOne_one : chuaEigenvecOne 1 = Real.sqrt 3 := by rfl

/-- Component evaluation of `chuaEigenvecOne` at index `2`. -/
@[simp, grind =]
theorem chuaEigenvecOne_two : chuaEigenvecOne 2 = Real.sqrt 2 := by rfl

/-- Nondegeneracy of the principal eigenvector `chuaEigenvecOne`. -/
theorem chuaEigenvecOne_ne_zero : chuaEigenvecOne ≠ 0 := by
  intro h
  have h0 : chuaEigenvecOne 0 = 0 := congr_fun h 0
  simp only [chuaEigenvecOne_zero] at h0
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Antisymmetric eigenvector $(1, 0, -1)$ of `chuaNormAdjacency` with eigenvalue $1/2$. -/
def chuaEigenvecHalf : Fin 3 → ℝ := ![1, 0, -1]

/-- Definitional unfolding of `chuaEigenvecHalf`. -/
theorem chuaEigenvecHalf_def : chuaEigenvecHalf = ![1, 0, -1] := by rfl

/-- Component evaluation of `chuaEigenvecHalf` at index `0`. -/
@[simp, grind =]
theorem chuaEigenvecHalf_zero : chuaEigenvecHalf 0 = 1 := by rfl

/-- Component evaluation of `chuaEigenvecHalf` at index `1`. -/
@[simp, grind =]
theorem chuaEigenvecHalf_one : chuaEigenvecHalf 1 = 0 := by rfl

/-- Component evaluation of `chuaEigenvecHalf` at index `2`. -/
@[simp, grind =]
theorem chuaEigenvecHalf_two : chuaEigenvecHalf 2 = -1 := by rfl

/-- Nondegeneracy of the antisymmetric eigenvector `chuaEigenvecHalf`. -/
theorem chuaEigenvecHalf_ne_zero : chuaEigenvecHalf ≠ 0 := by
  intro h
  have h0 : chuaEigenvecHalf 0 = 0 := congr_fun h 0
  norm_num at h0

/-- Oscillatory eigenvector $(\sqrt{3}, -2\sqrt{2}, \sqrt{3})$ of `chuaNormAdjacency` with
eigenvalue $-1/6$. -/
noncomputable def chuaEigenvecNegSixth : Fin 3 → ℝ :=
  ![Real.sqrt 3, -2 * Real.sqrt 2, Real.sqrt 3]

/-- Definitional unfolding of `chuaEigenvecNegSixth`. -/
theorem chuaEigenvecNegSixth_def :
    chuaEigenvecNegSixth = ![Real.sqrt 3, -2 * Real.sqrt 2, Real.sqrt 3] := by
  rfl

/-- Component evaluation of `chuaEigenvecNegSixth` at index `0`. -/
@[simp, grind =]
theorem chuaEigenvecNegSixth_zero : chuaEigenvecNegSixth 0 = Real.sqrt 3 := by rfl

/-- Component evaluation of `chuaEigenvecNegSixth` at index `1`. -/
@[simp, grind =]
theorem chuaEigenvecNegSixth_one : chuaEigenvecNegSixth 1 = -2 * Real.sqrt 2 := by rfl

/-- Component evaluation of `chuaEigenvecNegSixth` at index `2`. -/
@[simp, grind =]
theorem chuaEigenvecNegSixth_two : chuaEigenvecNegSixth 2 = Real.sqrt 3 := by rfl

/-- Nondegeneracy of the oscillatory eigenvector `chuaEigenvecNegSixth`. -/
theorem chuaEigenvecNegSixth_ne_zero : chuaEigenvecNegSixth ≠ 0 := by
  intro h
  have h0 : chuaEigenvecNegSixth 0 = 0 := congr_fun h 0
  simp only [chuaEigenvecNegSixth_zero] at h0
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Exact eigenpair equation $\hat{\mathbf{A}}_c v_1 = 1 \cdot v_1$ at eigenvalue $1$. -/
theorem chuaNormAdjacency_mulVec_eigenvecOne :
    chuaNormAdjacency.mulVec chuaEigenvecOne = (1 : ℝ) • chuaEigenvecOne := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply] <;>
    field_simp [hs2, hs3] <;>
    simp only [hsq2, hsq3] <;>
    ring

/-- Exact eigenpair equation $\hat{\mathbf{A}}_c v_2 = \tfrac{1}{2} v_2$ at eigenvalue $1/2$. -/
theorem chuaNormAdjacency_mulVec_eigenvecHalf :
    chuaNormAdjacency.mulVec chuaEigenvecHalf = (1 / 2 : ℝ) • chuaEigenvecHalf := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
    field_simp [hs2]
    linarith
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
    field_simp [hs2]
    linarith

/-- Exact eigenpair equation $\hat{\mathbf{A}}_c v_3 = -\tfrac{1}{6} v_3$ at eigenvalue $-1/6$. -/
theorem chuaNormAdjacency_mulVec_eigenvecNegSixth :
    chuaNormAdjacency.mulVec chuaEigenvecNegSixth = (-1 / 6 : ℝ) • chuaEigenvecNegSixth := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply] <;>
    field_simp [hs2, hs3] <;>
    simp only [hsq2, hsq3] <;>
    ring

/-- Orthogonality between `chuaEigenvecOne` and `chuaEigenvecHalf`. -/
theorem dotProduct_chuaEigenvecOne_eigenvecHalf :
    dotProduct chuaEigenvecOne chuaEigenvecHalf = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Orthogonality between `chuaEigenvecOne` and `chuaEigenvecNegSixth`. -/
theorem dotProduct_chuaEigenvecOne_eigenvecNegSixth :
    dotProduct chuaEigenvecOne chuaEigenvecNegSixth = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Orthogonality between `chuaEigenvecHalf` and `chuaEigenvecNegSixth`. -/
theorem dotProduct_chuaEigenvecHalf_eigenvecNegSixth :
    dotProduct chuaEigenvecHalf chuaEigenvecNegSixth = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem sum_sq_sub_chuaNormAdjacency_mulVec_eq (v : Fin 3 → ℝ) :
    (∑ i : Fin 3, v i ^ 2) - (∑ i : Fin 3, (chuaNormAdjacency.mulVec v i) ^ 2) =
      (3 / 8 : ℝ) * (v 0 - v 2) ^ 2 +
        (5 / 72 : ℝ) * (Real.sqrt 3 * v 0 - 2 * Real.sqrt 2 * v 1 + Real.sqrt 3 * v 2) ^ 2 := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm0 : chuaNormAdjacency.mulVec v 0 =
      v 0 / 2 + v 1 / (Real.sqrt 2 * Real.sqrt 3) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
    field_simp [hs2, hs3]
    linear_combination -v 0 * Real.sqrt 3 * hsq2
  have hm1 : chuaNormAdjacency.mulVec v 1 =
      (v 0 + v 2) / (Real.sqrt 2 * Real.sqrt 3) + v 1 / 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
    field_simp [hs2, hs3]
    linear_combination -v 1 * Real.sqrt 2 * hsq3
  have hm2 : chuaNormAdjacency.mulVec v 2 =
      v 1 / (Real.sqrt 2 * Real.sqrt 3) + v 2 / 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chuaAdjacencyMatrix_apply]
    field_simp [hs2, hs3]
    linear_combination -v 2 * Real.sqrt 3 * hsq2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hm0, hm1, hm2]
  have hInv2Eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hs2]
    exact hsq2.symm
  have hInv3Eq : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    field_simp [hs3]
    exact hsq3.symm
  ring_nf
  rw [hInv2Eq, hInv3Eq]
  ring_nf
  rw [hsq2, hsq3]
  ring

/-- Spectral norm contractivity of the normalized Chua adjacency matrix: for every vector
$v \in \mathbb{R}^3$, $\|\hat{\mathbf{A}}_c v\|_2^2 \le \|v\|_2^2$. -/
theorem sum_sq_chuaNormAdjacency_mulVec_le (v : Fin 3 → ℝ) :
    (∑ i : Fin 3, (chuaNormAdjacency.mulVec v i) ^ 2) ≤ ∑ i : Fin 3, v i ^ 2 := by
  have hId := sum_sq_sub_chuaNormAdjacency_mulVec_eq v
  have hNonneg : 0 ≤ (3 / 8 : ℝ) * (v 0 - v 2) ^ 2 +
      (5 / 72 : ℝ) * (Real.sqrt 3 * v 0 - 2 * Real.sqrt 2 * v 1 + Real.sqrt 3 * v 2) ^ 2 := by
    positivity
  linarith

/-- Sharpness of the spectral norm bound: `chuaEigenvecOne` achieves equality
$\|\hat{\mathbf{A}}_c v_1\|_2^2 = \|v_1\|_2^2 = 7$. -/
theorem sum_sq_chuaNormAdjacency_mulVec_eigenvecOne :
    (∑ i : Fin 3, (chuaNormAdjacency.mulVec chuaEigenvecOne i) ^ 2) =
      ∑ i : Fin 3, chuaEigenvecOne i ^ 2 := by
  rw [chuaNormAdjacency_mulVec_eigenvecOne, one_smul]

/-! ### Node-Feature Matrix and Multi-Layer Graph Convolution -/

/-- Node-feature matrix $\mathbf{X}_G \in \mathbb{R}^{3 \times 3}$ whose three columns collect the
state vector $x$, sliding variable $s$, and control input $u$ across the three Chua channels. -/
def chuaNodeFeatureMatrix (x s u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![x i, s i, u i] j

/-- Definitional unfolding of `chuaNodeFeatureMatrix`. -/
theorem chuaNodeFeatureMatrix_def (x s u : Fin 3 → ℝ) :
    chuaNodeFeatureMatrix x s u = Matrix.of fun i j ↦ ![x i, s i, u i] j := by
  rfl

/-- Column `0` of `chuaNodeFeatureMatrix` stores the state channel $x_i$. -/
@[simp, grind =]
theorem chuaNodeFeatureMatrix_col_zero (x s u : Fin 3 → ℝ) (i : Fin 3) :
    chuaNodeFeatureMatrix x s u i 0 = x i := by
  rfl

/-- Column `1` of `chuaNodeFeatureMatrix` stores the sliding variable $s_i$. -/
@[simp, grind =]
theorem chuaNodeFeatureMatrix_col_one (x s u : Fin 3 → ℝ) (i : Fin 3) :
    chuaNodeFeatureMatrix x s u i 1 = s i := by
  rfl

/-- Column `2` of `chuaNodeFeatureMatrix` stores the control signal $u_i$. -/
@[simp, grind =]
theorem chuaNodeFeatureMatrix_col_two (x s u : Fin 3 → ℝ) (i : Fin 3) :
    chuaNodeFeatureMatrix x s u i 2 = u i := by
  rfl

/-- Single graph-convolutional layer
$\sigma_g(\hat{\mathbf{A}}_c \mathbf{H} \mathbf{W} + \mathbf{b})$ mapping $d_{\mathrm{in}}$-width
node features on three channels to $d_{\mathrm{out}}$-width node features. -/
def gcnLayer {dIn dOut : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (hMat : Matrix (Fin 3) (Fin dIn) ℝ) (weight : Matrix (Fin dIn) (Fin dOut) ℝ)
    (bias : Matrix (Fin 3) (Fin dOut) ℝ) : Matrix (Fin 3) (Fin dOut) ℝ :=
  Matrix.of fun i j ↦ act ((normAdj * hMat * weight) i j + bias i j)

/-- Definitional unfolding of `gcnLayer`. -/
theorem gcnLayer_def {dIn dOut : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (hMat : Matrix (Fin 3) (Fin dIn) ℝ) (weight : Matrix (Fin dIn) (Fin dOut) ℝ)
    (bias : Matrix (Fin 3) (Fin dOut) ℝ) :
    gcnLayer act normAdj hMat weight bias =
      Matrix.of fun i j ↦ act ((normAdj * hMat * weight) i j + bias i j) := by
  rfl

/-- Entrywise evaluation of `gcnLayer`. -/
@[simp, grind =]
theorem gcnLayer_apply {dIn dOut : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (hMat : Matrix (Fin 3) (Fin dIn) ℝ) (weight : Matrix (Fin dIn) (Fin dOut) ℝ)
    (bias : Matrix (Fin 3) (Fin dOut) ℝ) (i : Fin 3) (j : Fin dOut) :
    gcnLayer act normAdj hMat weight bias i j =
      act ((normAdj * hMat * weight) i j + bias i j) := by
  rfl

/-- Multi-layer homogeneous-width graph-convolutional propagation starting from initial feature
matrix $\mathbf{H}_G^{(0)} = \mathbf{X}_G$. -/
def gcnPropagate {d : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (weights : ℕ → Matrix (Fin d) (Fin d) ℝ) (biases : ℕ → Matrix (Fin 3) (Fin d) ℝ)
    (hInit : Matrix (Fin 3) (Fin d) ℝ) : ℕ → Matrix (Fin 3) (Fin d) ℝ
  | 0 => hInit
  | ell + 1 =>
      gcnLayer act normAdj (gcnPropagate act normAdj weights biases hInit ell)
        (weights ell) (biases ell)

/-- Definitional characterization of `gcnPropagate`. -/
theorem gcnPropagate_def {d : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (weights : ℕ → Matrix (Fin d) (Fin d) ℝ) (biases : ℕ → Matrix (Fin 3) (Fin d) ℝ)
    (hInit : Matrix (Fin 3) (Fin d) ℝ) (ell : ℕ) :
    gcnPropagate act normAdj weights biases hInit ell =
      match ell with
      | 0 => hInit
      | m + 1 =>
          gcnLayer act normAdj (gcnPropagate act normAdj weights biases hInit m)
            (weights m) (biases m) := by
  cases ell <;> rfl

/-- Initial layer $\ell = 0$ of `gcnPropagate` returns the input feature matrix. -/
@[simp, grind =]
theorem gcnPropagate_zero {d : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (weights : ℕ → Matrix (Fin d) (Fin d) ℝ) (biases : ℕ → Matrix (Fin 3) (Fin d) ℝ)
    (hInit : Matrix (Fin 3) (Fin d) ℝ) :
    gcnPropagate act normAdj weights biases hInit 0 = hInit := by
  rfl

/-- Recursive step $\ell + 1$ of `gcnPropagate` applies `gcnLayer` with layer-$\ell$ parameters. -/
@[simp, grind =]
theorem gcnPropagate_succ {d : ℕ} (act : ℝ → ℝ) (normAdj : Matrix (Fin 3) (Fin 3) ℝ)
    (weights : ℕ → Matrix (Fin d) (Fin d) ℝ) (biases : ℕ → Matrix (Fin 3) (Fin d) ℝ)
    (hInit : Matrix (Fin 3) (Fin d) ℝ) (ell : ℕ) :
    gcnPropagate act normAdj weights biases hInit (ell + 1) =
      gcnLayer act normAdj (gcnPropagate act normAdj weights biases hInit ell)
        (weights ell) (biases ell) := by
  rfl

/-- Single-layer Frobenius-energy Lipschitz stability bound for Chua graph convolution: if the
activation $\sigma_g$ is $L$-Lipschitz, then the squared Frobenius perturbation across
`gcnLayer` with `chuaNormAdjacency` is bounded by $L^2 \|\mathbf{W}\|_F^2 \|\Delta\mathbf{H}\|_F^2$
without any graph-amplification factor because $\|\hat{\mathbf{A}}_c\|_2 \le 1$. -/
theorem sum_sq_gcnLayer_sub_le {dIn dOut : ℕ} (act : ℝ → ℝ) (lip : ℝ)
    (hLip : ∀ y z : ℝ, |act y - act z| ≤ lip * |y - z|)
    (h₁ h₂ : Matrix (Fin 3) (Fin dIn) ℝ) (weight : Matrix (Fin dIn) (Fin dOut) ℝ)
    (bias : Matrix (Fin 3) (Fin dOut) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin dOut,
        (gcnLayer act chuaNormAdjacency h₁ weight bias i j -
          gcnLayer act chuaNormAdjacency h₂ weight bias i j) ^ 2) ≤
      lip ^ 2 * (∑ p : Fin dIn, ∑ j : Fin dOut, weight p j ^ 2) *
        (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) := by
  let diffW : Matrix (Fin 3) (Fin dOut) ℝ := (h₁ - h₂) * weight
  have hPoint (i : Fin 3) (j : Fin dOut) :
      (gcnLayer act chuaNormAdjacency h₁ weight bias i j -
        gcnLayer act chuaNormAdjacency h₂ weight bias i j) ^ 2 ≤
        lip ^ 2 * (chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i) ^ 2 := by
    have hSub : (chuaNormAdjacency * h₁ * weight) i j + bias i j -
        ((chuaNormAdjacency * h₂ * weight) i j + bias i j) =
        chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i := by
      have hMatEq : chuaNormAdjacency * h₁ * weight - chuaNormAdjacency * h₂ * weight =
          chuaNormAdjacency * diffW := by
        simp [diffW, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      calc
        (chuaNormAdjacency * h₁ * weight) i j + bias i j -
            ((chuaNormAdjacency * h₂ * weight) i j + bias i j)
          = (chuaNormAdjacency * h₁ * weight - chuaNormAdjacency * h₂ * weight) i j := by
              simp [Matrix.sub_apply]
        _ = (chuaNormAdjacency * diffW) i j := by rw [hMatEq]
        _ = chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i := by
              simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hAbs := hLip ((chuaNormAdjacency * h₁ * weight) i j + bias i j)
      ((chuaNormAdjacency * h₂ * weight) i j + bias i j)
    rw [gcnLayer_apply, gcnLayer_apply]
    rw [hSub] at hAbs
    have hSq : |act ((chuaNormAdjacency * h₁ * weight) i j + bias i j) -
        act ((chuaNormAdjacency * h₂ * weight) i j + bias i j)| ^ 2 ≤
        (lip * |chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    simpa [sq_abs, mul_pow] using hSq
  calc
    (∑ i : Fin 3, ∑ j : Fin dOut,
        (gcnLayer act chuaNormAdjacency h₁ weight bias i j -
          gcnLayer act chuaNormAdjacency h₂ weight bias i j) ^ 2)
      ≤ ∑ i : Fin 3, ∑ j : Fin dOut,
          lip ^ 2 * (chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPoint i j
    _ = lip ^ 2 * ∑ j : Fin dOut, ∑ i : Fin 3,
          (chuaNormAdjacency.mulVec (fun k ↦ diffW k j) i) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ lip ^ 2 * ∑ j : Fin dOut, ∑ i : Fin 3, diffW i j ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg lip)
        exact Finset.sum_le_sum fun j _ ↦
          sum_sq_chuaNormAdjacency_mulVec_le (fun k ↦ diffW k j)
    _ ≤ lip ^ 2 * ∑ j : Fin dOut, ∑ i : Fin 3,
          (∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) * (∑ p : Fin dIn, weight p j ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg lip)
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin dIn ↦ h₁ i p - h₂ i p) (fun p : Fin dIn ↦ weight p j)
        simpa [diffW, Matrix.mul_apply, Matrix.sub_apply] using hCS
    _ = lip ^ 2 * (∑ p : Fin dIn, ∑ j : Fin dOut, weight p j ^ 2) *
          (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) := by
        have hFactor :
            (∑ j : Fin dOut, ∑ i : Fin 3,
              (∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) * (∑ p : Fin dIn, weight p j ^ 2)) =
            (∑ p : Fin dIn, ∑ j : Fin dOut, weight p j ^ 2) *
              (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) := by
          calc
            (∑ j : Fin dOut, ∑ i : Fin 3,
                (∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) * (∑ p : Fin dIn, weight p j ^ 2))
              = ∑ j : Fin dOut, (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) *
                  (∑ p : Fin dIn, weight p j ^ 2) := by
                refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
            _ = (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) *
                  (∑ j : Fin dOut, ∑ p : Fin dIn, weight p j ^ 2) :=
                (Finset.mul_sum _ _ _).symm
            _ = (∑ p : Fin dIn, ∑ j : Fin dOut, weight p j ^ 2) *
                  (∑ i : Fin 3, ∑ p : Fin dIn, (h₁ i p - h₂ i p) ^ 2) := by
                rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dOut))), mul_comm]
        rw [hFactor, mul_assoc]

/-- Multi-layer Frobenius-energy Lipschitz stability bound across $\ell$ layers of `gcnPropagate`
with `chuaNormAdjacency`. -/
theorem sum_sq_gcnPropagate_sub_le {d : ℕ} (act : ℝ → ℝ) (lip : ℝ)
    (hLip : ∀ y z : ℝ, |act y - act z| ≤ lip * |y - z|)
    (weights : ℕ → Matrix (Fin d) (Fin d) ℝ) (biases : ℕ → Matrix (Fin 3) (Fin d) ℝ)
    (h₁ h₂ : Matrix (Fin 3) (Fin d) ℝ) (ell : ℕ) :
    (∑ i : Fin 3, ∑ j : Fin d,
        (gcnPropagate act chuaNormAdjacency weights biases h₁ ell i j -
          gcnPropagate act chuaNormAdjacency weights biases h₂ ell i j) ^ 2) ≤
      (∏ m ∈ Finset.range ell,
          lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights m p q ^ 2) *
        (∑ i : Fin 3, ∑ j : Fin d, (h₁ i j - h₂ i j) ^ 2) := by
  induction ell with
  | zero => simp
  | succ m ih =>
    simp only [gcnPropagate_succ, Finset.prod_range_succ]
    have hStep := sum_sq_gcnLayer_sub_le act lip hLip
      (gcnPropagate act chuaNormAdjacency weights biases h₁ m)
      (gcnPropagate act chuaNormAdjacency weights biases h₂ m)
      (weights m) (biases m)
    have hCoefNonneg : 0 ≤ lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights m p q ^ 2 :=
      mul_nonneg (sq_nonneg lip)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      (∑ i : Fin 3, ∑ j : Fin d,
          (gcnLayer act chuaNormAdjacency
              (gcnPropagate act chuaNormAdjacency weights biases h₁ m)
              (weights m) (biases m) i j -
            gcnLayer act chuaNormAdjacency
              (gcnPropagate act chuaNormAdjacency weights biases h₂ m)
              (weights m) (biases m) i j) ^ 2)
        ≤ (lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights m p q ^ 2) *
            (∑ i : Fin 3, ∑ j : Fin d,
              (gcnPropagate act chuaNormAdjacency weights biases h₁ m i j -
                gcnPropagate act chuaNormAdjacency weights biases h₂ m i j) ^ 2) := hStep
      _ ≤ (lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights m p q ^ 2) *
            ((∏ k ∈ Finset.range m,
                lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights k p q ^ 2) *
              (∑ i : Fin 3, ∑ j : Fin d, (h₁ i j - h₂ i j) ^ 2)) :=
          mul_le_mul_of_nonneg_left ih hCoefNonneg
      _ = ((∏ k ∈ Finset.range m,
              lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights k p q ^ 2) *
            (lip ^ 2 * ∑ p : Fin d, ∑ q : Fin d, weights m p q ^ 2)) *
          (∑ i : Fin 3, ∑ j : Fin d, (h₁ i j - h₂ i j) ^ 2) := by
          ring

/-! ### Controller Parameterization and Learning Reward -/

/-- Nine-component controller optimization vector
$\boldsymbol{\Theta}_c = [\gamma_1,\dots,\gamma_6,\mu_1,\mu_2,\mu_3]^\top \in \mathbb{R}^9$
concatenating the six positive gain parameters and three sliding-exponent ratios. -/
def controllerParamVec (gamma : Fin 6 → ℝ) (mu : Fin 3 → ℝ) : Fin 9 → ℝ :=
  Fin.append gamma mu

/-- Definitional unfolding of `controllerParamVec`. -/
theorem controllerParamVec_def (gamma : Fin 6 → ℝ) (mu : Fin 3 → ℝ) :
    controllerParamVec gamma mu = Fin.append gamma mu := by
  rfl

/-- Evaluation of `controllerParamVec` on the first six gain coordinates $\gamma_j$. -/
@[simp, grind =]
theorem controllerParamVec_castAdd (gamma : Fin 6 → ℝ) (mu : Fin 3 → ℝ) (j : Fin 6) :
    controllerParamVec gamma mu (Fin.castAdd 3 j) = gamma j := by
  simp [controllerParamVec]

/-- Evaluation of `controllerParamVec` on the last three sliding coordinates $\mu_i$. -/
@[simp, grind =]
theorem controllerParamVec_natAdd (gamma : Fin 6 → ℝ) (mu : Fin 3 → ℝ) (i : Fin 3) :
    controllerParamVec gamma mu (Fin.natAdd 6 i) = mu i := by
  simp [controllerParamVec]

/-- Open convex set of theoretically admissible controller parameter vectors satisfying
$\gamma_j > 0$ for $j = 1,\dots,6$ and $\mu_i > 1$ for $i = 1, 2, 3$. -/
def admissibleParamSet : Set (Fin 9 → ℝ) :=
  {theta | (∀ j : Fin 6, 0 < theta (Fin.castAdd 3 j)) ∧
    (∀ i : Fin 3, 1 < theta (Fin.natAdd 6 i))}

/-- Definitional unfolding of `admissibleParamSet`. -/
theorem admissibleParamSet_def :
    admissibleParamSet =
      {theta | (∀ j : Fin 6, 0 < theta (Fin.castAdd 3 j)) ∧
        (∀ i : Fin 3, 1 < theta (Fin.natAdd 6 i))} := by
  rfl

/-- Membership characterization for `admissibleParamSet`. -/
@[simp, grind =]
theorem mem_admissibleParamSet_iff (theta : Fin 9 → ℝ) :
    theta ∈ admissibleParamSet ↔
      (∀ j : Fin 6, 0 < theta (Fin.castAdd 3 j)) ∧
        (∀ i : Fin 3, 1 < theta (Fin.natAdd 6 i)) := by
  rfl

/-- Convexity of the theoretically admissible controller parameter region. -/
theorem convex_admissibleParamSet : Convex ℝ admissibleParamSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hxj := hx.1 j
    have hyj := hy.1 j
    rcases eq_or_lt_of_le ha with rfl | haPos
    · simp only [zero_add] at hab
      subst hab
      simpa using hyj
    · have h1 : 0 < a * x (Fin.castAdd 3 j) := mul_pos haPos hxj
      have h2 : 0 ≤ b * y (Fin.castAdd 3 j) := mul_nonneg hb hyj.le
      simpa [Pi.add_apply, Pi.smul_apply] using add_pos_of_pos_of_nonneg h1 h2
  · have hxi := hx.2 i
    have hyi := hy.2 i
    have hDiff : 0 < a * (x (Fin.natAdd 6 i) - 1) + b * (y (Fin.natAdd 6 i) - 1) := by
      rcases eq_or_lt_of_le ha with rfl | haPos
      · simp only [zero_add] at hab
        subst hab
        linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos haPos (sub_pos.mpr hxi))
          (mul_nonneg hb (sub_nonneg.mpr hyi.le))
    change 1 < a * x (Fin.natAdd 6 i) + b * y (Fin.natAdd 6 i)
    linarith

/-- Quadratic stabilization reward
$\mathcal{R}_k = -\bigl(c_x \|x\|_2^2 + c_s \|s\|_2^2 + c_u \|u\|_2^2\bigr)$ penalizing state
deviation, sliding-manifold distance, and control effort in $\mathbb{R}^3$. -/
noncomputable def learningReward (cX cS cU : ℝ)
    (x s u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(cX * ‖x‖ ^ 2 + cS * ‖s‖ ^ 2 + cU * ‖u‖ ^ 2)

/-- Definitional unfolding of `learningReward`. -/
theorem learningReward_def (cX cS cU : ℝ) (x s u : EuclideanSpace ℝ (Fin 3)) :
    learningReward cX cS cU x s u = -(cX * ‖x‖ ^ 2 + cS * ‖s‖ ^ 2 + cU * ‖u‖ ^ 2) := by
  rfl

/-- The learning reward vanishes when state, sliding variable, and control input are all zero. -/
@[simp, grind =]
theorem learningReward_zero (cX cS cU : ℝ) :
    learningReward cX cS cU 0 0 0 = 0 := by
  simp [learningReward]

/-- Nonpositivity of the learning reward for nonnegative penalty weights $c_x, c_s, c_u \ge 0$. -/
theorem learningReward_nonpos {cX cS cU : ℝ} (hcX : 0 ≤ cX) (hcS : 0 ≤ cS) (hcU : 0 ≤ cU)
    (x s u : EuclideanSpace ℝ (Fin 3)) :
    learningReward cX cS cU x s u ≤ 0 := by
  rw [learningReward_def]
  have hSum : 0 ≤ cX * ‖x‖ ^ 2 + cS * ‖s‖ ^ 2 + cU * ‖u‖ ^ 2 := by positivity
  linarith

/-- Strict negative-definiteness characterization: for positive weights $c_x, c_s, c_u > 0$, the
learning reward equals zero if and only if $x = 0$, $s = 0$, and $u = 0$. -/
theorem learningReward_eq_zero_iff {cX cS cU : ℝ}
    (hcX : 0 < cX) (hcS : 0 < cS) (hcU : 0 < cU)
    (x s u : EuclideanSpace ℝ (Fin 3)) :
    learningReward cX cS cU x s u = 0 ↔ x = 0 ∧ s = 0 ∧ u = 0 := by
  rw [learningReward_def, neg_eq_zero]
  constructor
  · intro h
    have hx0 : 0 ≤ cX * ‖x‖ ^ 2 := by positivity
    have hs0 : 0 ≤ cS * ‖s‖ ^ 2 := by positivity
    have hu0 : 0 ≤ cU * ‖u‖ ^ 2 := by positivity
    have hxEq : cX * ‖x‖ ^ 2 = 0 := by linarith
    have hsEq : cS * ‖s‖ ^ 2 = 0 := by linarith
    have huEq : cU * ‖u‖ ^ 2 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hxEq).resolve_left hcX.ne'))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsEq).resolve_left hcS.ne'))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp huEq).resolve_left hcU.ne'))
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Strict negativity of the learning reward whenever at least one of $x$, $s$, or $u$ is
nonzero under positive weights $c_x, c_s, c_u > 0$. -/
theorem learningReward_neg_of_ne_zero {cX cS cU : ℝ}
    (hcX : 0 < cX) (hcS : 0 < cS) (hcU : 0 < cU)
    {x s u : EuclideanSpace ℝ (Fin 3)} (hNe : x ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0) :
    learningReward cX cS cU x s u < 0 := by
  have hLe := learningReward_nonpos hcX.le hcS.le hcU.le x s u
  refine lt_of_le_of_ne hLe fun hEq ↦ ?_
  obtain ⟨hx, hs, hu⟩ := (learningReward_eq_zero_iff hcX hcS hcU x s u).mp hEq
  rcases hNe with h | h | h <;> exact h (by assumption)

/-! ### Bound-Preserving Parameter Projection, Actor-Critic Loss, and Soft Updates -/

/-- Smooth coordinatewise logistic mapping
$\mathcal{M}_\Theta(v)_j = \theta_j^- + (\theta_j^+ - \theta_j^-) / (1 + e^{-v_j})$ confining raw
actor outputs to the prescribed parameter box $[\theta^-, \theta^+]$. -/
noncomputable def logisticBoundMap {n : ℕ} (thetaMin thetaMax raw : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-raw j))⁻¹

/-- Definitional unfolding of `logisticBoundMap`. -/
theorem logisticBoundMap_def {n : ℕ} (thetaMin thetaMax raw : Fin n → ℝ) :
    logisticBoundMap thetaMin thetaMax raw =
      fun j ↦ thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-raw j))⁻¹ := by
  rfl

/-- Coordinatewise evaluation of `logisticBoundMap`. -/
@[simp, grind =]
theorem logisticBoundMap_apply {n : ℕ} (thetaMin thetaMax raw : Fin n → ℝ) (j : Fin n) :
    logisticBoundMap thetaMin thetaMax raw j =
      thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-raw j))⁻¹ := by
  rfl

/-- For $\theta^- \le \theta^+$, `logisticBoundMap` maps every raw actor vector into the box
$\mathrm{Icc}(\theta^-, \theta^+)$, and into `admissibleParamSet` whenever $\theta^- \in
\text{`admissibleParamSet`}$. -/
theorem logisticBoundMap_mem_Icc {n : ℕ} {thetaMin thetaMax : Fin n → ℝ}
    (hBox : thetaMin ≤ thetaMax) (raw : Fin n → ℝ) :
    logisticBoundMap thetaMin thetaMax raw ∈ Set.Icc thetaMin thetaMax := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [logisticBoundMap_apply]
    have hDiff : 0 ≤ thetaMax j - thetaMin j := sub_nonneg.mpr (hBox j)
    have hDen : 0 < 1 + Real.exp (-raw j) := by positivity
    linarith [mul_nonneg hDiff (inv_nonneg.mpr hDen.le)]
  · simp only [logisticBoundMap_apply]
    have hDiff : 0 ≤ thetaMax j - thetaMin j := sub_nonneg.mpr (hBox j)
    have hInvLe : (1 + Real.exp (-raw j))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-raw j)])
    have hProd : (thetaMax j - thetaMin j) * (1 + Real.exp (-raw j))⁻¹ ≤
        (thetaMax j - thetaMin j) * 1 :=
      mul_le_mul_of_nonneg_left hInvLe hDiff
    linarith

/-- Whenever the lower box bound $\theta^-$ lies in `admissibleParamSet` and $\theta^- \le
\theta^+$, every output of `logisticBoundMap` satisfies the controller admissibility conditions. -/
theorem logisticBoundMap_mem_admissibleParamSet {thetaMin thetaMax : Fin 9 → ℝ}
    (hMin : thetaMin ∈ admissibleParamSet) (hBox : thetaMin ≤ thetaMax) (raw : Fin 9 → ℝ) :
    logisticBoundMap thetaMin thetaMax raw ∈ admissibleParamSet := by
  have hIcc := logisticBoundMap_mem_Icc hBox raw
  exact ⟨fun j ↦ (hMin.1 j).trans_le (hIcc.1 (Fin.castAdd 3 j)),
    fun i ↦ (hMin.2 i).trans_le (hIcc.1 (Fin.natAdd 6 i))⟩

/-- Everywhere Fréchet differentiability of `logisticBoundMap` on $\mathbb{R}^n$, providing a
concrete smooth bound-preserving operator $\mathcal{M}_\Theta$ for the actor gradient chain
rule. -/
theorem hasFDerivAt_logisticBoundMap {n : ℕ} (thetaMin thetaMax raw : Fin n → ℝ) :
    HasFDerivAt (logisticBoundMap thetaMin thetaMax)
      (ContinuousLinearMap.pi fun j ↦
        (((thetaMax j - thetaMin j) * Real.exp (-raw j) /
            (1 + Real.exp (-raw j)) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j))
      raw := by
  rw [hasFDerivAt_pi]
  intro j
  let pj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hProj : HasFDerivAt (fun v : Fin n → ℝ ↦ v j) pj raw := pj.hasFDerivAt
  have hNe : 1 + Real.exp (-raw j) ≠ 0 := by positivity
  have hD1Raw := (Real.hasDerivAt_exp (-raw j)).comp (raw j) (hasDerivAt_neg (raw j))
  have hD1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-raw j)) (raw j) := by
    have hEq1 : (Real.exp ∘ Neg.neg) = fun t : ℝ ↦ Real.exp (-t) := rfl
    have hVal1 : Real.exp (-raw j) * -1 = -Real.exp (-raw j) := by ring
    rwa [hEq1, hVal1] at hD1Raw
  have hD2Raw := (hasDerivAt_const (raw j) (1 : ℝ)).add hD1
  have hD2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-raw j)) (raw j) := by
    have hEq2 : ((fun _ : ℝ ↦ (1 : ℝ)) + fun t : ℝ ↦ Real.exp (-t)) =
        fun t : ℝ ↦ 1 + Real.exp (-t) := rfl
    have hVal2 : 0 + -Real.exp (-raw j) = -Real.exp (-raw j) := zero_add _
    rwa [hEq2, hVal2] at hD2Raw
  have hD3Raw := hD2.inv hNe
  have hD3 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2) (raw j) := by
    have hVal3 : - -Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2 =
        Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2 := by ring
    rwa [hVal3] at hD3Raw
  have hD4Raw := (hasDerivAt_const (raw j) (thetaMin j)).add
    (hD3.const_mul (thetaMax j - thetaMin j))
  have hD4 : HasDerivAt
      (fun t : ℝ ↦ thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-t))⁻¹)
      ((thetaMax j - thetaMin j) * Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2)
      (raw j) := by
    have hEq4 : ((fun _ : ℝ ↦ thetaMin j) +
        fun t : ℝ ↦ (thetaMax j - thetaMin j) * (1 + Real.exp (-t))⁻¹) =
        fun t : ℝ ↦ thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-t))⁻¹ := rfl
    have hVal4 : 0 + (thetaMax j - thetaMin j) *
        (Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2) =
        (thetaMax j - thetaMin j) * Real.exp (-raw j) / (1 + Real.exp (-raw j)) ^ 2 := by ring
    rwa [hEq4, hVal4] at hD4Raw
  have hComp := HasDerivAt.comp_hasFDerivAt raw hD4 hProj
  have hEq5 : ((fun t : ℝ ↦ thetaMin j + (thetaMax j - thetaMin j) * (1 + Real.exp (-t))⁻¹) ∘
      fun v : Fin n → ℝ ↦ v j) =
      fun v : Fin n → ℝ ↦ logisticBoundMap thetaMin thetaMax v j := by
    ext v
    simp [logisticBoundMap_apply]
  rwa [hEq5] at hComp

/-- One-step temporal-difference target value
$\mathcal{Y}_j = \mathcal{R}_j + \lambda_d \mathcal{C}^-\bigl(\mathbf{z}_{j+1},
\mathcal{M}_\Theta[\mathcal{A}^-(\mathbf{z}_{j+1})]\bigr)$. -/
def tdTarget {Z Θ : Type*} (lamD reward : ℝ) (criticTarget : Z → Θ → ℝ)
    (projMap : Θ → Θ) (actorTarget : Z → Θ) (zNext : Z) : ℝ :=
  reward + lamD * criticTarget zNext (projMap (actorTarget zNext))

/-- Definitional unfolding of `tdTarget`. -/
theorem tdTarget_def {Z Θ : Type*} (lamD reward : ℝ) (criticTarget : Z → Θ → ℝ)
    (projMap : Θ → Θ) (actorTarget : Z → Θ) (zNext : Z) :
    tdTarget lamD reward criticTarget projMap actorTarget zNext =
      reward + lamD * criticTarget zNext (projMap (actorTarget zNext)) := by
  rfl

/-- At zero discount factor, the temporal-difference target reduces to the immediate reward. -/
@[simp, grind =]
theorem tdTarget_zero_discount {Z Θ : Type*} (reward : ℝ) (criticTarget : Z → Θ → ℝ)
    (projMap : Θ → Θ) (actorTarget : Z → Θ) (zNext : Z) :
    tdTarget 0 reward criticTarget projMap actorTarget zNext = reward := by
  simp [tdTarget]

/-- Mini-batch mean-squared temporal-difference critic loss
$\mathcal{J}_C = \frac{1}{N_B} \sum_{j=1}^{N_B} (\mathcal{Y}_j - \hat{\mathcal{C}}_j)^2$. -/
noncomputable def criticLoss {nBatch : ℕ} (targetVal criticPred : Fin nBatch → ℝ) : ℝ :=
  (1 / (nBatch : ℝ)) * ∑ j : Fin nBatch, (targetVal j - criticPred j) ^ 2

/-- Definitional unfolding of `criticLoss`. -/
theorem criticLoss_def {nBatch : ℕ} (targetVal criticPred : Fin nBatch → ℝ) :
    criticLoss targetVal criticPred =
      (1 / (nBatch : ℝ)) * ∑ j : Fin nBatch, (targetVal j - criticPred j) ^ 2 := by
  rfl

/-- The critic loss vanishes identically when predictions match target values. -/
@[simp, grind =]
theorem criticLoss_self {nBatch : ℕ} (targetVal : Fin nBatch → ℝ) :
    criticLoss targetVal targetVal = 0 := by
  simp [criticLoss]

/-- Nonnegativity of the mini-batch critic loss. -/
theorem criticLoss_nonneg {nBatch : ℕ} (targetVal criticPred : Fin nBatch → ℝ) :
    0 ≤ criticLoss targetVal criticPred := by
  rw [criticLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On any nonempty mini-batch (`[NeZero nBatch]`), the critic loss vanishes if and only if every
sample prediction equals its temporal-difference target. -/
@[simp, grind =]
theorem criticLoss_eq_zero_iff {nBatch : ℕ} [NeZero nBatch]
    (targetVal criticPred : Fin nBatch → ℝ) :
    criticLoss targetVal criticPred = 0 ↔ ∀ j : Fin nBatch, criticPred j = targetVal j := by
  have hBatchNe : (1 / (nBatch : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne nBatch))
  rw [criticLoss_def, mul_eq_zero, or_iff_right hBatchNe,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    linarith
  · rw [h j, sub_self, sq]
    ring

/-- Mini-batch deterministic actor objective
$\mathcal{J}_A(\boldsymbol{\vartheta}_A) = \frac{1}{N_B} \sum_{j=1}^{N_B}
\mathcal{C}\bigl(\mathbf{z}_j, \mathcal{M}_\Theta[\mathcal{A}(\mathbf{z}_j;
\boldsymbol{\vartheta}_A)]\bigr)$. -/
noncomputable def actorBatchObjective {Z E_A E_Θ : Type*} {nBatch : ℕ}
    (zBatch : Fin nBatch → Z) (critic : Z → E_Θ → ℝ) (projMap : E_Θ → E_Θ)
    (actor : Z → E_A → E_Θ) (thetaA : E_A) : ℝ :=
  (1 / (nBatch : ℝ)) * ∑ j : Fin nBatch, critic (zBatch j) (projMap (actor (zBatch j) thetaA))

/-- Definitional unfolding of `actorBatchObjective`. -/
theorem actorBatchObjective_def {Z E_A E_Θ : Type*} {nBatch : ℕ}
    (zBatch : Fin nBatch → Z) (critic : Z → E_Θ → ℝ) (projMap : E_Θ → E_Θ)
    (actor : Z → E_A → E_Θ) (thetaA : E_A) :
    actorBatchObjective zBatch critic projMap actor thetaA =
      (1 / (nBatch : ℝ)) *
        ∑ j : Fin nBatch, critic (zBatch j) (projMap (actor (zBatch j) thetaA)) := by
  rfl

/-- Evaluation of `actorBatchObjective` when the critic vanishes identically. -/
@[simp, grind =]
theorem actorBatchObjective_zero_critic {Z E_A E_Θ : Type*} {nBatch : ℕ}
    (zBatch : Fin nBatch → Z) (projMap : E_Θ → E_Θ)
    (actor : Z → E_A → E_Θ) (thetaA : E_A) :
    actorBatchObjective zBatch (fun _ _ ↦ 0) projMap actor thetaA = 0 := by
  simp [actorBatchObjective]

/-- Deterministic policy gradient Fréchet chain rule: if on each mini-batch latent state
$\mathbf{z}_j$ the actor $\mathcal{A}(\mathbf{z}_j; \cdot)$, bound-preserving map
$\mathcal{M}_\Theta$, and critic $\mathcal{C}(\mathbf{z}_j, \cdot)$ are Fréchet differentiable,
then the mini-batch actor objective is Fréchet differentiable at $\boldsymbol{\vartheta}_A$ with
derivative $\frac{1}{N_B} \sum_{j=1}^{N_B} D_{\boldsymbol{\Theta}_c}\mathcal{C} \circ
D\mathcal{M}_\Theta \circ D_{\boldsymbol{\vartheta}_A}\mathcal{A}$. -/
theorem hasFDerivAt_actorBatchObjective {Z E_A E_Θ : Type*}
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ]
    {nBatch : ℕ} (zBatch : Fin nBatch → Z) (critic : Z → E_Θ → ℝ) (projMap : E_Θ → E_Θ)
    (actor : Z → E_A → E_Θ) (thetaA : E_A)
    (dActor : Fin nBatch → (E_A →L[ℝ] E_Θ))
    (dProj : Fin nBatch → (E_Θ →L[ℝ] E_Θ))
    (dCritic : Fin nBatch → (E_Θ →L[ℝ] ℝ))
    (hActor : ∀ j : Fin nBatch, HasFDerivAt (actor (zBatch j)) (dActor j) thetaA)
    (hProj : ∀ j : Fin nBatch, HasFDerivAt projMap (dProj j) (actor (zBatch j) thetaA))
    (hCritic : ∀ j : Fin nBatch,
      HasFDerivAt (critic (zBatch j)) (dCritic j) (projMap (actor (zBatch j) thetaA))) :
    HasFDerivAt (actorBatchObjective zBatch critic projMap actor)
      ((1 / (nBatch : ℝ)) •
        ∑ j : Fin nBatch, (dCritic j).comp ((dProj j).comp (dActor j)))
      thetaA := by
  have hSample : ∀ j ∈ (Finset.univ : Finset (Fin nBatch)),
      HasFDerivAt (fun w ↦ critic (zBatch j) (projMap (actor (zBatch j) w)))
        ((dCritic j).comp ((dProj j).comp (dActor j))) thetaA := by
    intro j _
    exact (hCritic j).comp thetaA ((hProj j).comp thetaA (hActor j))
  have hSum := HasFDerivAt.sum hSample
  have hScaled := hSum.const_mul (1 / (nBatch : ℝ))
  have hFunEq :
      (fun y ↦ (1 / (nBatch : ℝ)) *
        (∑ j : Fin nBatch, fun w ↦ critic (zBatch j) (projMap (actor (zBatch j) w))) y) =
      actorBatchObjective zBatch critic projMap actor := by
    ext y
    simp [actorBatchObjective, Finset.sum_apply]
  rwa [hFunEq] at hScaled

/-- Polyak soft target-network update
$\boldsymbol{\vartheta}^- \leftarrow (1 - \varepsilon_t)\boldsymbol{\vartheta}^- +
\varepsilon_t \boldsymbol{\vartheta}$ in a real module. -/
def softTargetUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eps : ℝ) (thetaTarget thetaOnline : E) : E :=
  (1 - eps) • thetaTarget + eps • thetaOnline

/-- Definitional unfolding of `softTargetUpdate`. -/
theorem softTargetUpdate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eps : ℝ) (thetaTarget thetaOnline : E) :
    softTargetUpdate eps thetaTarget thetaOnline =
      (1 - eps) • thetaTarget + eps • thetaOnline := by
  rfl

/-- At step size $\varepsilon_t = 0$, the soft target update leaves the target weights unchanged. -/
@[simp, grind =]
theorem softTargetUpdate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (thetaTarget thetaOnline : E) :
    softTargetUpdate 0 thetaTarget thetaOnline = thetaTarget := by
  simp [softTargetUpdate]

/-- At step size $\varepsilon_t = 1$, the soft target update copies the online weights. -/
@[simp, grind =]
theorem softTargetUpdate_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (thetaTarget thetaOnline : E) :
    softTargetUpdate 1 thetaTarget thetaOnline = thetaOnline := by
  simp [softTargetUpdate]

/-- Fixed-point property when target and online parameter vectors already coincide. -/
@[simp, grind =]
theorem softTargetUpdate_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eps : ℝ) (theta : E) :
    softTargetUpdate eps theta theta = theta := by
  rw [softTargetUpdate_def, ← add_smul]
  norm_num

/-- Convex-set invariance of `softTargetUpdate` for step sizes $\varepsilon_t \in [0, 1]$. -/
theorem softTargetUpdate_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {eps : ℝ} (hEps0 : 0 ≤ eps) (hEps1 : eps ≤ 1)
    {thetaTarget thetaOnline : E} (hTarget : thetaTarget ∈ s) (hOnline : thetaOnline ∈ s) :
    softTargetUpdate eps thetaTarget thetaOnline ∈ s := by
  rw [softTargetUpdate_def]
  exact hs hTarget hOnline (sub_nonneg.mpr hEps1) hEps0 (by ring)

/-- Soft target updates preserve membership in `admissibleParamSet` for $\varepsilon_t \in
[0, 1]$. -/
theorem softTargetUpdate_mem_admissibleParamSet {eps : ℝ} (hEps0 : 0 ≤ eps) (hEps1 : eps ≤ 1)
    {thetaTarget thetaOnline : Fin 9 → ℝ}
    (hTarget : thetaTarget ∈ admissibleParamSet)
    (hOnline : thetaOnline ∈ admissibleParamSet) :
    softTargetUpdate eps thetaTarget thetaOnline ∈ admissibleParamSet :=
  softTargetUpdate_mem_convex convex_admissibleParamSet hEps0 hEps1 hTarget hOnline

/-- One-step tracking-error contraction identity for `softTargetUpdate`. -/
theorem softTargetUpdate_sub_online {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eps : ℝ) (thetaTarget thetaOnline : E) :
    softTargetUpdate eps thetaTarget thetaOnline - thetaOnline =
      (1 - eps) • (thetaTarget - thetaOnline) := by
  calc
    softTargetUpdate eps thetaTarget thetaOnline - thetaOnline
      = (1 - eps) • thetaTarget + (eps • thetaOnline - (1 : ℝ) • thetaOnline) := by
          rw [softTargetUpdate_def, one_smul, add_sub_assoc]
    _ = (1 - eps) • thetaTarget - (1 - eps) • thetaOnline := by
          rw [← sub_smul, ← neg_sub (1 : ℝ) eps, neg_smul, ← sub_eq_add_neg]
    _ = (1 - eps) • (thetaTarget - thetaOnline) := (smul_sub _ _ _).symm

/-- Exact $n$-step geometric error formula for iterated Polyak soft target updates against a
stationary online parameter vector:
$T_\varepsilon^n(\boldsymbol{\vartheta}_0) - \boldsymbol{\vartheta} =
(1 - \varepsilon)^n (\boldsymbol{\vartheta}_0 - \boldsymbol{\vartheta})$. -/
theorem iterate_softTargetUpdate_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eps : ℝ) (theta0 thetaOnline : E) (n : ℕ) :
    (fun w ↦ softTargetUpdate eps w thetaOnline)^[n] theta0 - thetaOnline =
      (1 - eps) ^ n • (theta0 - thetaOnline) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', softTargetUpdate_sub_online, ih, smul_smul, pow_succ']

/-- Norm convergence of iterated Polyak soft target updates to `thetaOnline` in any real normed
space whenever $0 < \varepsilon_t < 1$. -/
theorem tendsto_iterate_softTargetUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eps : ℝ} (hEps0 : 0 < eps) (hEps1 : eps < 1) (theta0 thetaOnline : E) :
    Tendsto (fun n : ℕ ↦ (fun w ↦ softTargetUpdate eps w thetaOnline)^[n] theta0)
      atTop (nhds thetaOnline) := by
  have hNonneg : 0 ≤ 1 - eps := sub_nonneg.mpr hEps1.le
  have hLtOne : 1 - eps < 1 := sub_lt_self 1 hEps0
  have hPow : Tendsto (fun n : ℕ ↦ (1 - eps) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hNonneg hLtOne
  have hDiff : Tendsto (fun n : ℕ ↦ (1 - eps) ^ n • (theta0 - thetaOnline))
      atTop (nhds ((0 : ℝ) • (theta0 - thetaOnline))) :=
    hPow.smul_const (theta0 - thetaOnline)
  rw [zero_smul] at hDiff
  have hAdd := tendsto_const_nhds (x := thetaOnline).add hDiff
  rw [add_zero] at hAdd
  refine hAdd.congr fun n ↦ ?_
  rw [← iterate_softTargetUpdate_sub]
  abel

end Papers.arxiv_2610_35613
