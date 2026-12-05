module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Zelazo, Louis Theran, "Combinatorial
   Admissibility in Control-Affine Networks", arXiv:2603.17129v2,
   https://arxiv.org/abs/2603.17129. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Problem Setup, Oriented Disagreement Operators, and Edge Jacobians

This module formalizes the plant kinematics, oriented graph incidence and disagreement operators,
output agreement geometry, static diffusive Laplacian specialization, and Fréchet/ODE chain-rule
identities for heterogeneous control-affine multi-agent networks under standard Lean axioms.

Every finite-dimensional state, input, node-output, and edge-disagreement space is modeled on
`EuclideanSpace ℝ ι` (`PiLp 2 (fun _ : ι ↦ ℝ)`) so that `‖·‖` is the genuine Euclidean `ℓ₂` norm.

## Main declarations

* `Papers.arxiv_2603_17129.StateCoord`, `Papers.arxiv_2603_17129.InputCoord`,
  `Papers.arxiv_2603_17129.NodeOutCoord`, `Papers.arxiv_2603_17129.EdgeOutCoord`: heterogeneous
  coordinate index types for stacked states, inputs, node outputs, and edge disagreements.
* `Papers.arxiv_2603_17129.euclidLin`, `Papers.arxiv_2603_17129.euclidCLM`: linear and
  continuous linear operators on `EuclideanSpace` induced by real matrices without decidable
  equality on index types, with adjoint inner-product, rank, and analyticity characterizations.
* `Papers.arxiv_2603_17129.agentState`, `Papers.arxiv_2603_17129.colState`,
  `Papers.arxiv_2603_17129.agentInput`, `Papers.arxiv_2603_17129.colInput`,
  `Papers.arxiv_2603_17129.agentOutput`, `Papers.arxiv_2603_17129.colOutput`,
  `Papers.arxiv_2603_17129.edgeSlice`, `Papers.arxiv_2603_17129.colEdge`: agentwise/edgewise
  extraction and vertical stacking `\mathrm{col}(\cdot)` with norm-squared sum and calculus APIs.
* `Papers.arxiv_2603_17129.ControlAffineNetwork`: heterogeneous control-affine multi-agent plant
  `\dot x_i = f_i(x_i) + G_i(x_i) u_i`, `y_i = h_i(x_i)`, regularity predicates `IsAnalytic` and
  `DifferentiableOutputAt`, stacked maps `stackedDrift`, `stackedInputMat`, `stackedOutput`, and
  trajectory predicate `IsTrajectoryOn`.
* `Papers.arxiv_2603_17129.GraphOrientation`, `Papers.arxiv_2603_17129.canonicalOrientation`:
  orientations of an undirected `SimpleGraph V`, incidence matrix `incidenceMatrix`, edge
  disagreement matrix `edgeDisagreementMat`, connected kernel and exact rank identities, weighted
  Laplacian `weightedGraphLaplacian`, and static diffusive coupling law `staticDiffusiveCoupling`.
* `Papers.arxiv_2603_17129.ControlAffineNetwork.edgeMap`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.agreementManifold`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.ReachesOutputAgreement`: nonlinear edge map
  `F(x) = (B^\top \otimes I_d) h(x)`, agreement manifold `\mathcal{A} = F^{-1}(0)`, and asymptotic
  output agreement including convergence to `networkOutputMean` on connected graphs.
* `Papers.arxiv_2603_17129.ControlAffineNetwork.agentOutputJacobian`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.stackedOutputJacobian`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.edgeJacobian`: Fréchet Jacobians `Dh_i`, `Dh(x)`,
  and `J(x) = DF(x) = (B^\top \otimes I_d) Dh(x)`, plus the trajectory chain rule.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`), Section II
(`\label{sec:problem_setup}`) and Section III (`\label{sec:edge_geometry_model}`):
* `\label{eq:control_affine_agent}`: `ControlAffineNetwork`, `ControlAffineNetwork.IsAnalytic`,
  `ControlAffineNetwork.stackedDrift`, `ControlAffineNetwork.stackedInputMat`,
  `ControlAffineNetwork.stackedOutput`, `ControlAffineNetwork.IsTrajectoryOn`,
  `ControlAffineNetwork.isTrajectoryOn_iff_agent`.
* `\label{eq:edge_disagreement_z}`: `GraphOrientation`, `canonicalOrientation`,
  `GraphOrientation.incidenceMatrix`, `GraphOrientation.edgeDisagreementMat`,
  `GraphOrientation.edgeSlice_euclidLin_edgeDisagreementMat`,
  `GraphOrientation.rank_incidenceMatrix`, `GraphOrientation.rank_edgeDisagreementMat`.
* Output synchronization (`main.tex:184`), `\label{eq:agreement_manifold}`, `\label{eq:edge_map_F}`:
  `ControlAffineNetwork.edgeMap`, `ControlAffineNetwork.agreementManifold`,
  `ControlAffineNetwork.mem_agreementManifold_iff_connected`,
  `ControlAffineNetwork.ReachesOutputAgreement`,
  `ControlAffineNetwork.reachesOutputAgreement_iff_edge`,
  `ControlAffineNetwork.exists_common_trajectory_of_reachesOutputAgreement`.
* `\label{eq:diffusive_general}`: `GraphOrientation.weightedGraphLaplacian`,
  `GraphOrientation.staticDiffusiveCoupling`,
  `GraphOrientation.staticDiffusiveCoupling_zero_id_eq_neg_laplacian`.
* `\label{eq:J_def}`, `\label{eq:zdot_lift_eq}`: `ControlAffineNetwork.agentOutputJacobian`,
  `ControlAffineNetwork.stackedOutputJacobian`, `ControlAffineNetwork.edgeJacobian`,
  `ControlAffineNetwork.edgeJacobian_eq_mul`, `ControlAffineNetwork.hasDerivAt_edgeMap_trajectory`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17129
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Coordinate Index Types, Matrix Action on `EuclideanSpace`, and Stacking -/
/-- Global state coordinate index `Σ i : V, Fin (n i)` for local state dimensions `n : V → ℕ`. -/
abbrev StateCoord {V : Type*} (n : V → ℕ) := Σ i : V, Fin (n i)
/-- Global input coordinate index `Σ i : V, Fin (p i)` for local input dimensions `p : V → ℕ`. -/
abbrev InputCoord {V : Type*} (p : V → ℕ) := Σ i : V, Fin (p i)
/-- Stacked node-output coordinate index `V × Fin d` for common output dimension `d`. -/
abbrev NodeOutCoord (V : Type*) (d : ℕ) := V × Fin d
/-- Stacked edge-output coordinate index `E × Fin d` for output dimension `d`. -/
abbrev EdgeOutCoord (E : Type*) (d : ℕ) := E × Fin d

section EuclidLin
/-- Linear map `EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α` induced by `v ↦ M *ᵥ v`. -/
noncomputable def euclidLin {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α where
  toFun v := WithLp.toLp 2 (M *ᵥ v.ofLp)
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext i; simp [Matrix.mulVec_smul]
theorem euclidLin_def {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    euclidLin M = { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
                    map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
                    map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] } := rfl
@[simp, grind =] theorem euclidLin_ofLp {α β : Type*} [Fintype β] (M : Matrix α β ℝ)
    (v : EuclideanSpace ℝ β) : (euclidLin M v).ofLp = M *ᵥ v.ofLp := rfl
@[simp, grind =] theorem euclidLin_apply {α β : Type*} [Fintype β] (M : Matrix α β ℝ)
    (v : EuclideanSpace ℝ β) (i : α) : euclidLin M v i = (M *ᵥ v.ofLp) i := rfl
@[simp, grind =] theorem euclidLin_zero {α β : Type*} [Fintype β] :
    euclidLin (0 : Matrix α β ℝ) = 0 := by ext v i; simp
@[simp, grind =] theorem euclidLin_one {α : Type*} [Fintype α] [DecidableEq α] :
    euclidLin (1 : Matrix α α ℝ) = LinearMap.id := by ext v i; simp
/-- Matrix multiplication corresponds to composition of `euclidLin` operators. -/
theorem euclidLin_mul {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    euclidLin (M * N) = (euclidLin M).comp (euclidLin N) := by ext v i; simp [Matrix.mulVec_mulVec]

/-- Applying `euclidLin (M * N)` equals applying `euclidLin M` after `euclidLin N`. -/
theorem euclidLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (v : EuclideanSpace ℝ γ) :
    euclidLin (M * N) v = euclidLin M (euclidLin N v) := by rw [euclidLin_mul, LinearMap.comp_apply]

/-- Matrix addition distributes into `euclidLin`. -/
theorem euclidLin_add {α β : Type*} [Fintype β] (M N : Matrix α β ℝ) :
    euclidLin (M + N) = euclidLin M + euclidLin N := by ext v i; simp [Matrix.add_mulVec]
/-- Scalar multiplication distributes into `euclidLin`. -/
theorem euclidLin_smul {α β : Type*} [Fintype β] (c : ℝ) (M : Matrix α β ℝ) :
    euclidLin (c • M) = c • euclidLin M := by ext v i; simp [Matrix.smul_mulVec]
/-- Adjoint relation `⟪euclidLin M u, v⟫_ℝ = ⟪u, euclidLin Mᵀ v⟫_ℝ`. -/
theorem inner_euclidLin_left {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : EuclideanSpace ℝ β) (v : EuclideanSpace ℝ α) :
    ⟪euclidLin M u, v⟫_ℝ = ⟪u, euclidLin Mᵀ v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, euclidLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right-slot adjoint relation `⟪u, euclidLin M v⟫_ℝ = ⟪euclidLin Mᵀ u, v⟫_ℝ`. -/
theorem inner_euclidLin_right {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : EuclideanSpace ℝ α) (v : EuclideanSpace ℝ β) :
    ⟪u, euclidLin M v⟫_ℝ = ⟪euclidLin Mᵀ u, v⟫_ℝ := by
  rw [real_inner_comm, inner_euclidLin_left, real_inner_comm]
/-- The matrix rank of `M` equals `Module.finrank ℝ (LinearMap.range (euclidLin M))`. -/
theorem rank_eq_finrank_range_euclidLin {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    M.rank = Module.finrank ℝ (LinearMap.range (euclidLin M)) := by
  have hrange : LinearMap.range (euclidLin M) =
      Submodule.map (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap
        (LinearMap.range M.mulVecLin) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.coe_mulVecLin,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨M *ᵥ u.ofLp, ⟨u.ofLp, rfl⟩, hu⟩,
      fun ⟨_, ⟨u, rfl⟩, hy⟩ ↦ ⟨WithLp.toLp 2 u, hy⟩⟩
  rw [hrange, LinearEquiv.finrank_map_eq, Matrix.rank]
/-- Continuous linear map `EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α` induced by `M`. -/
noncomputable def euclidCLM {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α := (euclidLin M).toContinuousLinearMap
theorem euclidCLM_def {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    euclidCLM M = (euclidLin M).toContinuousLinearMap := rfl
@[simp, grind =] theorem euclidCLM_apply {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ)
    (v : EuclideanSpace ℝ β) : euclidCLM M v = euclidLin M v := rfl
@[simp, grind =] theorem euclidCLM_toLinearMap {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : (euclidCLM M).toLinearMap = euclidLin M := rfl
/-- Composition of `euclidCLM` operators corresponds to matrix multiplication. -/
theorem euclidCLM_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    euclidCLM (M * N) = (euclidCLM M).comp (euclidCLM N) := by ext v i; simp [euclidLin_mul_apply]

/-- Analyticity of `z ↦ euclidCLM (M z)` is equivalent to entrywise analyticity. -/
theorem analyticOnNhd_euclidCLM_iff {H α β : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype α] [Fintype β] {M : H → Matrix α β ℝ} {s : Set H} :
    AnalyticOnNhd ℝ (fun z ↦ euclidCLM (M z)) s ↔
      ∀ (r : α) (c : β), AnalyticOnNhd ℝ (fun z ↦ M z r c) s := by
  classical
  constructor
  · intro hM r c
    let evalRC : (EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α) →L[ℝ] ℝ :=
      (EuclideanSpace.proj r).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ α) (EuclideanSpace.single c 1))
    have hEq : (fun z ↦ M z r c) = fun z ↦ evalRC (euclidCLM (M z)) := by
      funext z; symm; simp [evalRC, Matrix.mulVec]
    rw [hEq]; exact evalRC.comp_analyticOnNhd hM
  · intro hEntry
    let basisCLM : α → β → (EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α) := fun r c ↦
      ContinuousLinearMap.smulRight (EuclideanSpace.proj c) (EuclideanSpace.single r (1 : ℝ))
    have hsum : AnalyticOnNhd ℝ (fun z ↦ ∑ r : α, ∑ c : β, M z r c • basisCLM r c) s :=
      Finset.analyticOnNhd_fun_sum Finset.univ fun r _ ↦
        Finset.analyticOnNhd_fun_sum Finset.univ fun c _ ↦
          (hEntry r c).smul analyticOnNhd_const
    have hEq : (fun z ↦ euclidCLM (M z)) = fun z ↦ ∑ r : α, ∑ c : β, M z r c • basisCLM r c := by
      funext z; ext v r; symm
      have hlhs : ((∑ r' : α, ∑ c : β, M z r' c • basisCLM r' c) v).ofLp r =
          ∑ r' : α, ∑ c : β, M z r' c * (v.ofLp c * if r = r' then 1 else 0) := by
        simp [Finset.sum_apply, basisCLM, EuclideanSpace.proj, WithLp.ofLp_sum, Pi.single_apply]
      rw [hlhs, euclidCLM_apply, euclidLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single r]
      · exact Finset.sum_congr rfl fun c _ ↦ by simp
      · intro r' _ hr'; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hr']
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rwa [hEq]
end EuclidLin

section EuclidCalculusHelpers
private theorem hasDerivAt_euclid_iff {ι : Type*} [Finite ι]
    {φ : ℝ → EuclideanSpace ℝ ι} {φ' : EuclideanSpace ℝ ι} {t : ℝ} :
    (let _ := Fintype.ofFinite ι; HasDerivAt φ φ' t) ↔
      ∀ i : ι, HasDerivAt (fun s ↦ φ s i) (φ' i) t := by
  let _ := Fintype.ofFinite ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun h ↦ hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h),
    fun h ↦ e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)⟩
private theorem analyticOnNhd_euclid_iff {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype ι] {Φ : H → EuclideanSpace ℝ ι} {s : Set H} :
    AnalyticOnNhd ℝ Φ s ↔ ∀ i : ι, AnalyticOnNhd ℝ (fun z ↦ Φ z i) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun hΦ ↦ analyticOnNhd_pi_iff.mp (e.toContinuousLinearMap.comp_analyticOnNhd hΦ),
    fun hΦ ↦ e.symm.toContinuousLinearMap.comp_analyticOnNhd (analyticOnNhd_pi_iff.mpr hΦ)⟩
private theorem tendsto_euclid_iff {α ι : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} :
    Filter.Tendsto f l (nhds v) ↔ ∀ i : ι, Filter.Tendsto (fun a ↦ f a i) l (nhds (v i)) := by
  rw [(PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]; rfl
private theorem tendsto_finset_sum_zero {α β E : Type*} [NormedAddCommGroup E]
    {l : Filter α} (s : Finset β) {f : β → α → E}
    (hf : ∀ b ∈ s, Filter.Tendsto (f b) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b₀ s hb₀ ih =>
    simpa [Finset.sum_insert hb₀] using
      (hf b₀ (Finset.mem_insert_self b₀ s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
end EuclidCalculusHelpers

section Stacking
/-- Extract the local state vector `x_i ∈ ℝ^{n_i}` of agent `i` from the stacked state `x`. -/
def agentState {V : Type*} {n : V → ℕ} (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    EuclideanSpace ℝ (Fin (n i)) := WithLp.toLp 2 fun k ↦ x ⟨i, k⟩
/-- Vertically stack agent state vectors `\mathrm{col}(x_1, \dots, x_N)`. -/
def colState {V : Type*} {n : V → ℕ} (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) :
    EuclideanSpace ℝ (StateCoord n) := WithLp.toLp 2 fun ik ↦ xs ik.1 ik.2
theorem agentState_def {V : Type*} {n : V → ℕ} (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentState x i = WithLp.toLp 2 fun k ↦ x ⟨i, k⟩ := rfl
theorem colState_def {V : Type*} {n : V → ℕ} (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) :
    colState xs = WithLp.toLp 2 fun ik ↦ xs ik.1 ik.2 := rfl
@[simp, grind =] theorem agentState_apply {V : Type*} {n : V → ℕ}
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) (k : Fin (n i)) :
    agentState x i k = x ⟨i, k⟩ := rfl
@[simp, grind =] theorem colState_apply {V : Type*} {n : V → ℕ}
    (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) (ik : StateCoord n) :
    colState xs ik = xs ik.1 ik.2 := rfl
@[simp, grind =] theorem agentState_colState {V : Type*} {n : V → ℕ}
    (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) (i : V) :
    agentState (colState xs) i = xs i := by ext; rfl
@[simp, grind =] theorem colState_agentState {V : Type*} {n : V → ℕ}
    (x : EuclideanSpace ℝ (StateCoord n)) : colState (agentState x) = x := by ext ⟨_, _⟩; rfl
/-- Two stacked states are equal if and only if all agent state slices agree. -/
theorem ext_agentState {V : Type*} {n : V → ℕ} {x y : EuclideanSpace ℝ (StateCoord n)}
    (h : ∀ i : V, agentState x i = agentState y i) : x = y := by
  rw [← colState_agentState x, ← colState_agentState y]; exact congr_arg colState (funext h)
@[simp, grind =] theorem agentState_zero {V : Type*} {n : V → ℕ} (i : V) :
    agentState (0 : EuclideanSpace ℝ (StateCoord n)) i = 0 := rfl
@[simp, grind =] theorem agentState_add {V : Type*} {n : V → ℕ}
    (x y : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentState (x + y) i = agentState x i + agentState y i := rfl
@[simp, grind =] theorem agentState_sub {V : Type*} {n : V → ℕ}
    (x y : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentState (x - y) i = agentState x i - agentState y i := rfl
@[simp, grind =] theorem agentState_neg {V : Type*} {n : V → ℕ}
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) : agentState (-x) i = -agentState x i := rfl
@[simp, grind =] theorem agentState_smul {V : Type*} {n : V → ℕ} (c : ℝ)
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) : agentState (c • x) i = c • agentState x i := rfl
@[simp, grind =] theorem colState_zero {V : Type*} {n : V → ℕ} :
    colState (0 : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) = 0 := rfl
@[simp, grind =] theorem colState_add {V : Type*} {n : V → ℕ}
    (xs ys : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) :
    colState (xs + ys) = colState xs + colState ys := rfl
@[simp, grind =] theorem colState_sub {V : Type*} {n : V → ℕ}
    (xs ys : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) :
    colState (xs - ys) = colState xs - colState ys := rfl
@[simp, grind =] theorem colState_neg {V : Type*} {n : V → ℕ}
    (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) : colState (-xs) = -colState xs := rfl
@[simp, grind =] theorem colState_smul {V : Type*} {n : V → ℕ} (c : ℝ)
    (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) : colState (c • xs) = c • colState xs := rfl
/-- Agent state extraction bundled as a continuous linear map on finite networks. -/
noncomputable def agentStateCLM {V : Type*} [Fintype V] {n : V → ℕ} (i : V) :
    EuclideanSpace ℝ (StateCoord n) →L[ℝ] EuclideanSpace ℝ (Fin (n i)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ agentState x i
      map_add' := fun x y ↦ agentState_add x y i
      map_smul' := fun c x ↦ agentState_smul c x i }
theorem agentStateCLM_def {V : Type*} [Fintype V] {n : V → ℕ} (i : V) :
    agentStateCLM (n := n) i = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ agentState x i
        map_add' := fun x y ↦ agentState_add x y i
        map_smul' := fun c x ↦ agentState_smul c x i } := rfl
@[simp, grind =] theorem agentStateCLM_apply {V : Type*} [Fintype V] {n : V → ℕ} (i : V)
    (x : EuclideanSpace ℝ (StateCoord n)) : agentStateCLM i x = agentState x i := rfl
/-- Squared Euclidean norm of `colState xs` equals the sum of squared agent state norms. -/
theorem norm_colState_sq {V : Type*} [Fintype V] {n : V → ℕ}
    (xs : ∀ i : V, EuclideanSpace ℝ (Fin (n i))) :
    ‖colState xs‖ ^ 2 = ∑ i : V, ‖xs i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, colState_apply]
  exact Fintype.sum_sigma (f := fun ik : StateCoord n ↦ xs ik.1 ik.2 ^ 2)
/-- Sum of squared agent state norms equals `‖x‖ ^ 2`. -/
theorem sum_norm_agentState_sq {V : Type*} [Fintype V] {n : V → ℕ}
    (x : EuclideanSpace ℝ (StateCoord n)) : (∑ i : V, ‖agentState x i‖ ^ 2) = ‖x‖ ^ 2 := by
  simpa using (norm_colState_sq (agentState x)).symm
/-- Time differentiability of a stacked state curve is equivalent to agentwise differentiability. -/
theorem hasDerivAt_agentState_iff {V : Type*} [Finite V] {n : V → ℕ}
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {x' : EuclideanSpace ℝ (StateCoord n)} {t : ℝ} :
    (let _ := Fintype.ofFinite V; HasDerivAt x x' t) ↔
      ∀ i : V, HasDerivAt (fun s ↦ agentState (x s) i) (agentState x' i) t := by
  dsimp only
  rw [hasDerivAt_euclid_iff]
  simp_rw [hasDerivAt_euclid_iff, Sigma.forall, agentState_apply]
/-- Fréchet differentiability into stacked state space is equivalent to agentwise differentiability.
-/
theorem differentiableAt_agentState_iff {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Finite V] {n : V → ℕ} {Φ : H → EuclideanSpace ℝ (StateCoord n)} {z : H} :
    DifferentiableAt ℝ Φ z ↔ ∀ i : V, DifferentiableAt ℝ (fun y ↦ agentState (Φ y) i) z := by
  rw [differentiableAt_piLp]; simp_rw [differentiableAt_piLp, Sigma.forall, agentState_apply]
/-- `C^m` smoothness on a set into stacked state space is equivalent to agentwise smoothness. -/
theorem contDiffOn_agentState_iff {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype V] {n : V → ℕ} {m : WithTop ℕ∞} {Φ : H → EuclideanSpace ℝ (StateCoord n)}
    {s : Set H} :
    ContDiffOn ℝ m Φ s ↔ ∀ i : V, ContDiffOn ℝ m (fun y ↦ agentState (Φ y) i) s := by
  rw [contDiffOn_piLp]; simp_rw [contDiffOn_piLp, Sigma.forall, agentState_apply]
/-- Real analyticity into stacked state space is equivalent to agentwise real analyticity. -/
theorem analyticOnNhd_agentState_iff {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype V] {n : V → ℕ} {Φ : H → EuclideanSpace ℝ (StateCoord n)} {s : Set H} :
    AnalyticOnNhd ℝ Φ s ↔ ∀ i : V, AnalyticOnNhd ℝ (fun y ↦ agentState (Φ y) i) s := by
  rw [analyticOnNhd_euclid_iff]; simp_rw [analyticOnNhd_euclid_iff, Sigma.forall, agentState_apply]

/-- Extract the local input vector `u_i ∈ ℝ^{p_i}` of agent `i` from the stacked input `u`. -/
def agentInput {V : Type*} {p : V → ℕ} (u : EuclideanSpace ℝ (InputCoord p)) (i : V) :
    EuclideanSpace ℝ (Fin (p i)) := WithLp.toLp 2 fun k ↦ u ⟨i, k⟩
/-- Vertically stack agent input vectors `\mathrm{col}(u_1, \dots, u_N)`. -/
def colInput {V : Type*} {p : V → ℕ} (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) :
    EuclideanSpace ℝ (InputCoord p) := WithLp.toLp 2 fun ik ↦ us ik.1 ik.2
theorem agentInput_def {V : Type*} {p : V → ℕ} (u : EuclideanSpace ℝ (InputCoord p)) (i : V) :
    agentInput u i = WithLp.toLp 2 fun k ↦ u ⟨i, k⟩ := rfl
theorem colInput_def {V : Type*} {p : V → ℕ} (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) :
    colInput us = WithLp.toLp 2 fun ik ↦ us ik.1 ik.2 := rfl
@[simp, grind =] theorem agentInput_apply {V : Type*} {p : V → ℕ}
    (u : EuclideanSpace ℝ (InputCoord p)) (i : V) (k : Fin (p i)) :
    agentInput u i k = u ⟨i, k⟩ := rfl
@[simp, grind =] theorem colInput_apply {V : Type*} {p : V → ℕ}
    (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) (ik : InputCoord p) :
    colInput us ik = us ik.1 ik.2 := rfl
@[simp, grind =] theorem agentInput_colInput {V : Type*} {p : V → ℕ}
    (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) (i : V) :
    agentInput (colInput us) i = us i := by ext; rfl
@[simp, grind =] theorem colInput_agentInput {V : Type*} {p : V → ℕ}
    (u : EuclideanSpace ℝ (InputCoord p)) : colInput (agentInput u) = u := by ext ⟨_, _⟩; rfl
/-- Two stacked inputs are equal if and only if all agent input slices agree. -/
theorem ext_agentInput {V : Type*} {p : V → ℕ} {u v : EuclideanSpace ℝ (InputCoord p)}
    (h : ∀ i : V, agentInput u i = agentInput v i) : u = v := by
  rw [← colInput_agentInput u, ← colInput_agentInput v]; exact congr_arg colInput (funext h)
@[simp, grind =] theorem agentInput_zero {V : Type*} {p : V → ℕ} (i : V) :
    agentInput (0 : EuclideanSpace ℝ (InputCoord p)) i = 0 := rfl
@[simp, grind =] theorem agentInput_add {V : Type*} {p : V → ℕ}
    (u v : EuclideanSpace ℝ (InputCoord p)) (i : V) :
    agentInput (u + v) i = agentInput u i + agentInput v i := rfl
@[simp, grind =] theorem agentInput_sub {V : Type*} {p : V → ℕ}
    (u v : EuclideanSpace ℝ (InputCoord p)) (i : V) :
    agentInput (u - v) i = agentInput u i - agentInput v i := rfl
@[simp, grind =] theorem agentInput_neg {V : Type*} {p : V → ℕ}
    (u : EuclideanSpace ℝ (InputCoord p)) (i : V) : agentInput (-u) i = -agentInput u i := rfl
@[simp, grind =] theorem agentInput_smul {V : Type*} {p : V → ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (InputCoord p)) (i : V) : agentInput (c • u) i = c • agentInput u i := rfl
@[simp, grind =] theorem colInput_zero {V : Type*} {p : V → ℕ} :
    colInput (0 : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) = 0 := rfl
@[simp, grind =] theorem colInput_add {V : Type*} {p : V → ℕ}
    (us vs : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) :
    colInput (us + vs) = colInput us + colInput vs := rfl
@[simp, grind =] theorem colInput_sub {V : Type*} {p : V → ℕ}
    (us vs : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) :
    colInput (us - vs) = colInput us - colInput vs := rfl
@[simp, grind =] theorem colInput_neg {V : Type*} {p : V → ℕ}
    (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) : colInput (-us) = -colInput us := rfl
@[simp, grind =] theorem colInput_smul {V : Type*} {p : V → ℕ} (c : ℝ)
    (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) : colInput (c • us) = c • colInput us := rfl
/-- Squared Euclidean norm of `colInput us` equals the sum of squared agent input norms. -/
theorem norm_colInput_sq {V : Type*} [Fintype V] {p : V → ℕ}
    (us : ∀ i : V, EuclideanSpace ℝ (Fin (p i))) :
    ‖colInput us‖ ^ 2 = ∑ i : V, ‖us i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, colInput_apply]
  exact Fintype.sum_sigma (f := fun ik : InputCoord p ↦ us ik.1 ik.2 ^ 2)
/-- Sum of squared agent input norms equals `‖u‖ ^ 2`. -/
theorem sum_norm_agentInput_sq {V : Type*} [Fintype V] {p : V → ℕ}
    (u : EuclideanSpace ℝ (InputCoord p)) : (∑ i : V, ‖agentInput u i‖ ^ 2) = ‖u‖ ^ 2 := by
  simpa using (norm_colInput_sq (agentInput u)).symm
/-- Extract the output vector `y_i ∈ ℝ^d` of agent `i` from the stacked output `y`. -/
def agentOutput {V : Type*} {d : ℕ} (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ y (i, k)
/-- Vertically stack agent output vectors `\mathrm{col}(y_1, \dots, y_N) ∈ ℝ^{N d}`. -/
def colOutput {V : Type*} {d : ℕ} (ys : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (NodeOutCoord V d) := WithLp.toLp 2 fun ik ↦ ys ik.1 ik.2
theorem agentOutput_def {V : Type*} {d : ℕ} (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput y i = WithLp.toLp 2 fun k ↦ y (i, k) := rfl
theorem colOutput_def {V : Type*} {d : ℕ} (ys : V → EuclideanSpace ℝ (Fin d)) :
    colOutput ys = WithLp.toLp 2 fun ik ↦ ys ik.1 ik.2 := rfl
@[simp, grind =] theorem agentOutput_apply {V : Type*} {d : ℕ}
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) (k : Fin d) :
    agentOutput y i k = y (i, k) := rfl
@[simp, grind =] theorem colOutput_apply {V : Type*} {d : ℕ} (ys : V → EuclideanSpace ℝ (Fin d))
    (ik : NodeOutCoord V d) : colOutput ys ik = ys ik.1 ik.2 := rfl
@[simp, grind =] theorem agentOutput_colOutput {V : Type*} {d : ℕ}
    (ys : V → EuclideanSpace ℝ (Fin d)) (i : V) : agentOutput (colOutput ys) i = ys i := by
  ext; rfl
@[simp, grind =] theorem colOutput_agentOutput {V : Type*} {d : ℕ}
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) : colOutput (agentOutput y) = y := by ext ⟨_, _⟩; rfl

/-- Two stacked output vectors are equal if and only if all agent output slices agree. -/
theorem ext_agentOutput {V : Type*} {d : ℕ} {y₁ y₂ : EuclideanSpace ℝ (NodeOutCoord V d)}
    (h : ∀ i : V, agentOutput y₁ i = agentOutput y₂ i) : y₁ = y₂ := by
  rw [← colOutput_agentOutput y₁, ← colOutput_agentOutput y₂]; exact congr_arg colOutput (funext h)
@[simp, grind =] theorem agentOutput_zero {V : Type*} {d : ℕ} (i : V) :
    agentOutput (0 : EuclideanSpace ℝ (NodeOutCoord V d)) i = 0 := rfl
@[simp, grind =] theorem agentOutput_add {V : Type*} {d : ℕ}
    (y₁ y₂ : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (y₁ + y₂) i = agentOutput y₁ i + agentOutput y₂ i := rfl
@[simp, grind =] theorem agentOutput_sub {V : Type*} {d : ℕ}
    (y₁ y₂ : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (y₁ - y₂) i = agentOutput y₁ i - agentOutput y₂ i := rfl
@[simp, grind =] theorem agentOutput_neg {V : Type*} {d : ℕ}
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (-y) i = -agentOutput y i := rfl
@[simp, grind =] theorem agentOutput_smul {V : Type*} {d : ℕ} (c : ℝ)
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (c • y) i = c • agentOutput y i := rfl
@[simp, grind =] theorem colOutput_zero {V : Type*} {d : ℕ} :
    colOutput (0 : V → EuclideanSpace ℝ (Fin d)) = 0 := rfl
@[simp, grind =] theorem colOutput_add {V : Type*} {d : ℕ}
    (ys₁ ys₂ : V → EuclideanSpace ℝ (Fin d)) :
    colOutput (ys₁ + ys₂) = colOutput ys₁ + colOutput ys₂ := rfl
@[simp, grind =] theorem colOutput_sub {V : Type*} {d : ℕ}
    (ys₁ ys₂ : V → EuclideanSpace ℝ (Fin d)) :
    colOutput (ys₁ - ys₂) = colOutput ys₁ - colOutput ys₂ := rfl
@[simp, grind =] theorem colOutput_neg {V : Type*} {d : ℕ} (ys : V → EuclideanSpace ℝ (Fin d)) :
    colOutput (-ys) = -colOutput ys := rfl
@[simp, grind =] theorem colOutput_smul {V : Type*} {d : ℕ} (c : ℝ)
    (ys : V → EuclideanSpace ℝ (Fin d)) : colOutput (c • ys) = c • colOutput ys := rfl
/-- Squared Euclidean norm of `colOutput ys` equals the sum of squared agent output norms. -/
theorem norm_colOutput_sq {V : Type*} [Fintype V] {d : ℕ} (ys : V → EuclideanSpace ℝ (Fin d)) :
    ‖colOutput ys‖ ^ 2 = ∑ i : V, ‖ys i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, colOutput_apply]
  exact Fintype.sum_prod_type (f := fun ik : NodeOutCoord V d ↦ ys ik.1 ik.2 ^ 2)
/-- Sum of squared agent output norms equals `‖y‖ ^ 2`. -/
theorem sum_norm_agentOutput_sq {V : Type*} [Fintype V] {d : ℕ}
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) : (∑ i : V, ‖agentOutput y i‖ ^ 2) = ‖y‖ ^ 2 := by
  simpa using (norm_colOutput_sq (agentOutput y)).symm
/-- Time differentiability of a stacked output curve is equivalent to agentwise differentiability.
-/
theorem hasDerivAt_agentOutput_iff {V : Type*} [Finite V] {d : ℕ}
    {y : ℝ → EuclideanSpace ℝ (NodeOutCoord V d)} {y' : EuclideanSpace ℝ (NodeOutCoord V d)}
    {t : ℝ} :
    (let _ := Fintype.ofFinite V; HasDerivAt y y' t) ↔
      ∀ i : V, HasDerivAt (fun s ↦ agentOutput (y s) i) (agentOutput y' i) t := by
  dsimp only
  rw [hasDerivAt_euclid_iff]
  simp_rw [hasDerivAt_euclid_iff, Prod.forall, agentOutput_apply]
/-- Extract the edge vector `z_e ∈ ℝ^d` of edge `e` from the stacked edge vector `z ∈ ℝ^{m d}`. -/
def edgeSlice {E : Type*} {d : ℕ} (z : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ z (e, k)
/-- Vertically stack edge vectors `\mathrm{col}(z_1, \dots, z_m) ∈ ℝ^{m d}`. -/
def colEdge {E : Type*} {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (EdgeOutCoord E d) := WithLp.toLp 2 fun ek ↦ zs ek.1 ek.2
theorem edgeSlice_def {E : Type*} {d : ℕ} (z : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) :
    edgeSlice z e = WithLp.toLp 2 fun k ↦ z (e, k) := rfl
theorem colEdge_def {E : Type*} {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d)) :
    colEdge zs = WithLp.toLp 2 fun ek ↦ zs ek.1 ek.2 := rfl
@[simp, grind =] theorem edgeSlice_apply {E : Type*} {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) (k : Fin d) :
    edgeSlice z e k = z (e, k) := rfl
@[simp, grind =] theorem colEdge_apply {E : Type*} {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d))
    (ek : EdgeOutCoord E d) : colEdge zs ek = zs ek.1 ek.2 := rfl
@[simp, grind =] theorem edgeSlice_colEdge {E : Type*} {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d))
    (e : E) : edgeSlice (colEdge zs) e = zs e := by ext; rfl
@[simp, grind =] theorem colEdge_edgeSlice {E : Type*} {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : colEdge (edgeSlice z) = z := by ext ⟨_, _⟩; rfl

/-- Two stacked edge vectors are equal if and only if all edge slices agree. -/
theorem ext_edgeSlice {E : Type*} {d : ℕ} {z₁ z₂ : EuclideanSpace ℝ (EdgeOutCoord E d)}
    (h : ∀ e : E, edgeSlice z₁ e = edgeSlice z₂ e) : z₁ = z₂ := by
  rw [← colEdge_edgeSlice z₁, ← colEdge_edgeSlice z₂]; exact congr_arg colEdge (funext h)
@[simp, grind =] theorem edgeSlice_zero {E : Type*} {d : ℕ} (e : E) :
    edgeSlice (0 : EuclideanSpace ℝ (EdgeOutCoord E d)) e = 0 := rfl
@[simp, grind =] theorem edgeSlice_add {E : Type*} {d : ℕ}
    (z₁ z₂ : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) :
    edgeSlice (z₁ + z₂) e = edgeSlice z₁ e + edgeSlice z₂ e := rfl
@[simp, grind =] theorem edgeSlice_sub {E : Type*} {d : ℕ}
    (z₁ z₂ : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) :
    edgeSlice (z₁ - z₂) e = edgeSlice z₁ e - edgeSlice z₂ e := rfl
@[simp, grind =] theorem edgeSlice_neg {E : Type*} {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) : edgeSlice (-z) e = -edgeSlice z e := rfl
@[simp, grind =] theorem edgeSlice_smul {E : Type*} {d : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) (e : E) :
    edgeSlice (c • z) e = c • edgeSlice z e := rfl
@[simp, grind =] theorem colEdge_zero {E : Type*} {d : ℕ} :
    colEdge (0 : E → EuclideanSpace ℝ (Fin d)) = 0 := rfl
@[simp, grind =] theorem colEdge_add {E : Type*} {d : ℕ} (zs₁ zs₂ : E → EuclideanSpace ℝ (Fin d)) :
    colEdge (zs₁ + zs₂) = colEdge zs₁ + colEdge zs₂ := rfl
@[simp, grind =] theorem colEdge_sub {E : Type*} {d : ℕ} (zs₁ zs₂ : E → EuclideanSpace ℝ (Fin d)) :
    colEdge (zs₁ - zs₂) = colEdge zs₁ - colEdge zs₂ := rfl
@[simp, grind =] theorem colEdge_neg {E : Type*} {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d)) :
    colEdge (-zs) = -colEdge zs := rfl
@[simp, grind =] theorem colEdge_smul {E : Type*} {d : ℕ} (c : ℝ)
    (zs : E → EuclideanSpace ℝ (Fin d)) : colEdge (c • zs) = c • colEdge zs := rfl
/-- Squared Euclidean norm of `colEdge zs` equals the sum of squared edge-slice norms. -/
theorem norm_colEdge_sq {E : Type*} [Fintype E] {d : ℕ} (zs : E → EuclideanSpace ℝ (Fin d)) :
    ‖colEdge zs‖ ^ 2 = ∑ e : E, ‖zs e‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, colEdge_apply]
  exact Fintype.sum_prod_type (f := fun ek : EdgeOutCoord E d ↦ zs ek.1 ek.2 ^ 2)
/-- Sum of squared edge-slice norms equals `‖z‖ ^ 2`. -/
theorem sum_norm_edgeSlice_sq {E : Type*} [Fintype E] {d : ℕ}
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) : (∑ e : E, ‖edgeSlice z e‖ ^ 2) = ‖z‖ ^ 2 := by
  simpa using (norm_colEdge_sq (edgeSlice z)).symm
/-- Time differentiability of a stacked edge curve is equivalent to edgewise differentiability. -/
theorem hasDerivAt_edgeSlice_iff {E : Type*} [Finite E] {d : ℕ}
    {z : ℝ → EuclideanSpace ℝ (EdgeOutCoord E d)} {z' : EuclideanSpace ℝ (EdgeOutCoord E d)}
    {t : ℝ} :
    (let _ := Fintype.ofFinite E; HasDerivAt z z' t) ↔
      ∀ e : E, HasDerivAt (fun s ↦ edgeSlice (z s) e) (edgeSlice z' e) t := by
  dsimp only
  rw [hasDerivAt_euclid_iff]
  simp_rw [hasDerivAt_euclid_iff, Prod.forall, edgeSlice_apply]
end Stacking

/-! ### 2. Heterogeneous Control-Affine Network and Stacked Plant Dynamics -/
/-- Heterogeneous network of control-affine nonlinear agents indexed by `V`, where agent `i` has
state `x_i ∈ ℝ^{n_i}`, input `u_i ∈ ℝ^{p_i}`, drift `f_i`, input matrix `G_i`, and output map
`h_i : ℝ^{n_i} → ℝ^d`. -/
@[ext]
structure ControlAffineNetwork (V : Type*) (n p : V → ℕ) (d : ℕ) where
  /-- Local drift vector field `f_i : ℝ^{n_i} → ℝ^{n_i}` of agent `i`. -/
  drift : ∀ i : V, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i))
  /-- Local control-input matrix `G_i : ℝ^{n_i} → ℝ^{n_i × p_i}` of agent `i`. -/
  inputMat : ∀ i : V, EuclideanSpace ℝ (Fin (n i)) → Matrix (Fin (n i)) (Fin (p i)) ℝ
  /-- Local regulated/measured output map `h_i : ℝ^{n_i} → ℝ^d` of agent `i`. -/
  outputMap : ∀ i : V, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin d)

namespace ControlAffineNetwork
section PlantDefinitions
variable {V : Type*} {n p : V → ℕ} {d : ℕ}
/-- Real-analyticity of all agent drift fields `f_i`, input matrices `G_i`, and output maps `h_i`.
-/
def IsAnalytic (net : ControlAffineNetwork V n p d) : Prop :=
  (∀ i : V, AnalyticOnNhd ℝ (net.drift i) Set.univ) ∧
    (∀ i : V, AnalyticOnNhd ℝ (fun xi ↦ euclidCLM (net.inputMat i xi)) Set.univ) ∧
    (∀ i : V, AnalyticOnNhd ℝ (net.outputMap i) Set.univ)
theorem isAnalytic_def (net : ControlAffineNetwork V n p d) :
    net.IsAnalytic = ((∀ i : V, AnalyticOnNhd ℝ (net.drift i) Set.univ) ∧
      (∀ i : V, AnalyticOnNhd ℝ (fun xi ↦ euclidCLM (net.inputMat i xi)) Set.univ) ∧
      (∀ i : V, AnalyticOnNhd ℝ (net.outputMap i) Set.univ)) := rfl
@[simp, grind =] theorem isAnalytic_iff (net : ControlAffineNetwork V n p d) :
    net.IsAnalytic ↔ (∀ i : V, AnalyticOnNhd ℝ (net.drift i) Set.univ) ∧
      (∀ i : V, AnalyticOnNhd ℝ (fun xi ↦ euclidCLM (net.inputMat i xi)) Set.univ) ∧
      (∀ i : V, AnalyticOnNhd ℝ (net.outputMap i) Set.univ) := Iff.rfl
/-- Characterization of `ControlAffineNetwork.IsAnalytic` via entrywise analyticity of `G_i`. -/
theorem isAnalytic_iff_entrywise (net : ControlAffineNetwork V n p d) :
    net.IsAnalytic ↔ (∀ i : V, AnalyticOnNhd ℝ (net.drift i) Set.univ) ∧
      (∀ (i : V) (r : Fin (n i)) (c : Fin (p i)),
        AnalyticOnNhd ℝ (fun xi ↦ net.inputMat i xi r c) Set.univ) ∧
      (∀ i : V, AnalyticOnNhd ℝ (net.outputMap i) Set.univ) := by
  simp_rw [isAnalytic_iff, analyticOnNhd_euclidCLM_iff]
/-- Pointwise Fréchet differentiability of every agent output map `h_i` at `agentState x i`. -/
def DifferentiableOutputAt (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) : Prop :=
  ∀ i : V, DifferentiableAt ℝ (net.outputMap i) (agentState x i)
theorem differentiableOutputAt_def (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.DifferentiableOutputAt x =
      ∀ i : V, DifferentiableAt ℝ (net.outputMap i) (agentState x i) := rfl
@[simp, grind =] theorem differentiableOutputAt_iff (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.DifferentiableOutputAt x ↔
      ∀ i : V, DifferentiableAt ℝ (net.outputMap i) (agentState x i) := Iff.rfl
/-- Every analytic control-affine network has differentiable agent output maps at every state. -/
theorem IsAnalytic.differentiableOutputAt {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.DifferentiableOutputAt x :=
  fun i ↦ (hnet.2.2 i (agentState x i) trivial).differentiableAt
/-- Stacked network drift `f(x) = \mathrm{col}(f_1(x_1), \dots, f_N(x_N))`. -/
def stackedDrift (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) : EuclideanSpace ℝ (StateCoord n) :=
  colState fun i ↦ net.drift i (agentState x i)
theorem stackedDrift_def (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.stackedDrift x = colState fun i ↦ net.drift i (agentState x i) := rfl
@[simp, grind =] theorem agentState_stackedDrift (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentState (net.stackedDrift x) i = net.drift i (agentState x i) := by simp [stackedDrift]
@[simp, grind =] theorem stackedDrift_apply (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (ik : StateCoord n) :
    net.stackedDrift x ik = net.drift ik.1 (agentState x ik.1) ik.2 := rfl
/-- Block-diagonal stacked input matrix `G(x) = \mathrm{blkdiag}(G_1(x_1), \dots, G_N(x_N))`. -/
noncomputable def stackedInputMat (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) : Matrix (StateCoord n) (InputCoord p) ℝ :=
  Matrix.of fun ik jl ↦ by
    classical
    exact if h : jl.1 = ik.1 then net.inputMat ik.1 (agentState x ik.1) ik.2 (h ▸ jl.2) else 0
theorem stackedInputMat_def (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.stackedInputMat x = Matrix.of fun ik jl ↦ by
      classical
      exact if h : jl.1 = ik.1 then
        net.inputMat ik.1 (agentState x ik.1) ik.2 (h ▸ jl.2) else 0 := rfl
@[simp, grind =] theorem stackedInputMat_apply_same (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) (r : Fin (n i)) (c : Fin (p i)) :
    net.stackedInputMat x ⟨i, r⟩ ⟨i, c⟩ = net.inputMat i (agentState x i) r c := by
  simp [stackedInputMat]
@[simp, grind =] theorem stackedInputMat_apply_of_ne (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) {i j : V} (hij : i ≠ j)
    (r : Fin (n i)) (c : Fin (p j)) :
    net.stackedInputMat x ⟨i, r⟩ ⟨j, c⟩ = 0 := by simp [stackedInputMat, hij.symm]
/-- Stacked network output `h(x) = \mathrm{col}(h_1(x_1), \dots, h_N(x_N)) ∈ ℝ^{N d}`. -/
def stackedOutput (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) : EuclideanSpace ℝ (NodeOutCoord V d) :=
  colOutput fun i ↦ net.outputMap i (agentState x i)
theorem stackedOutput_def (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.stackedOutput x = colOutput fun i ↦ net.outputMap i (agentState x i) := rfl
@[simp, grind =] theorem agentOutput_stackedOutput (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentOutput (net.stackedOutput x) i = net.outputMap i (agentState x i) := by
  simp [stackedOutput]
@[simp, grind =] theorem stackedOutput_apply (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (ik : NodeOutCoord V d) :
    net.stackedOutput x ik = net.outputMap ik.1 (agentState x ik.1) ik.2 := rfl
end PlantDefinitions

section FiniteNetworkPlant
variable {V : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ}
@[simp, grind =] theorem agentState_euclidLin_stackedInputMat (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (u : EuclideanSpace ℝ (InputCoord p)) (i : V) :
    agentState (euclidLin (net.stackedInputMat x) u) i =
      euclidLin (net.inputMat i (agentState x i)) (agentInput u i) := by
  classical
  ext r; simp only [agentState_apply, euclidLin_apply, Matrix.mulVec, dotProduct, agentInput_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun c _ ↦ by simp
  · intro j _ hji
    exact Finset.sum_eq_zero fun c _ ↦ by simp [stackedInputMat_apply_of_ne net x hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Action of `stackedInputMat` equals vertical stacking of the local actions `G_i(x_i) u_i`. -/
theorem euclidLin_stackedInputMat_eq_colState (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (u : EuclideanSpace ℝ (InputCoord p)) :
    euclidLin (net.stackedInputMat x) u =
      colState fun i ↦ euclidLin (net.inputMat i (agentState x i)) (agentInput u i) :=
  ext_agentState fun i ↦ by simp
/-- Analyticity of `stackedDrift` for an analytic network. -/
theorem IsAnalytic.analyticOnNhd_stackedDrift {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) : AnalyticOnNhd ℝ net.stackedDrift Set.univ := by
  rw [analyticOnNhd_agentState_iff]; intro i
  change AnalyticOnNhd ℝ ((net.drift i) ∘ (agentStateCLM i)) Set.univ
  exact (hnet.1 i).comp ((agentStateCLM i).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
/-- Entrywise analyticity of `stackedInputMat` for an analytic network. -/
theorem IsAnalytic.analyticOnNhd_stackedInputMat_entry {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (ik : StateCoord n) (jl : InputCoord p) :
    AnalyticOnNhd ℝ (fun x ↦ net.stackedInputMat x ik jl) Set.univ := by
  classical
  rcases ik with ⟨i, r⟩; rcases jl with ⟨j, c⟩
  by_cases hji : j = i
  · subst hji
    have hcomp : AnalyticOnNhd ℝ ((fun xi ↦ net.inputMat j xi r c) ∘ (agentStateCLM j)) Set.univ :=
      (((isAnalytic_iff_entrywise net).mp hnet).2.1 j r c).comp
        ((agentStateCLM j).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
    have hEq : (fun x ↦ net.stackedInputMat x ⟨j, r⟩ ⟨j, c⟩) =
        (fun xi ↦ net.inputMat j xi r c) ∘ (agentStateCLM j) := by funext x; simp [Function.comp]
    rwa [hEq]
  · have hEq : (fun x ↦ net.stackedInputMat x ⟨i, r⟩ ⟨j, c⟩) = fun _ ↦ 0 := by
      funext x; exact stackedInputMat_apply_of_ne net x (Ne.symm hji) r c
    rw [hEq]; exact analyticOnNhd_const
/-- Operator-valued analyticity of `stackedInputMat` for an analytic network. -/
theorem IsAnalytic.analyticOnNhd_stackedInputMat {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) :
    AnalyticOnNhd ℝ (fun x ↦ euclidCLM (net.stackedInputMat x)) Set.univ :=
  analyticOnNhd_euclidCLM_iff.mpr hnet.analyticOnNhd_stackedInputMat_entry
/-- Analyticity of `stackedOutput` for an analytic network. -/
theorem IsAnalytic.analyticOnNhd_stackedOutput {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) : AnalyticOnNhd ℝ net.stackedOutput Set.univ := by
  rw [analyticOnNhd_euclid_iff]; rintro ⟨i, k⟩
  exact (EuclideanSpace.proj k).comp_analyticOnNhd
    ((hnet.2.2 i).comp ((agentStateCLM i).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _))
/-- Trajectory predicate `\dot x(t) = f(x(t)) + G(x(t)) u(t)` on a time domain `S ⊆ ℝ`. -/
def IsTrajectoryOn (net : ControlAffineNetwork V n p d)
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (u : ℝ → EuclideanSpace ℝ (InputCoord p)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) t
theorem isTrajectoryOn_def (net : ControlAffineNetwork V n p d)
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (u : ℝ → EuclideanSpace ℝ (InputCoord p)) (S : Set ℝ) :
    net.IsTrajectoryOn x u S = ∀ t ∈ S,
      HasDerivAt x (net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) t := rfl
@[simp, grind =] theorem isTrajectoryOn_iff (net : ControlAffineNetwork V n p d)
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (u : ℝ → EuclideanSpace ℝ (InputCoord p)) (S : Set ℝ) :
    net.IsTrajectoryOn x u S ↔ ∀ t ∈ S,
      HasDerivAt x (net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) t :=
  Iff.rfl
/-- Stacked trajectory satisfaction is equivalent to the agent-by-agent control-affine ODEs
`\dot x_i(t) = f_i(x_i(t)) + G_i(x_i(t)) u_i(t)` for all `i : V`. -/
theorem isTrajectoryOn_iff_agent (net : ControlAffineNetwork V n p d)
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (u : ℝ → EuclideanSpace ℝ (InputCoord p)) (S : Set ℝ) :
    net.IsTrajectoryOn x u S ↔ ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ agentState (x s) i)
        (net.drift i (agentState (x t) i) +
          euclidLin (net.inputMat i (agentState (x t) i)) (agentInput (u t) i)) t := by
  simp_rw [isTrajectoryOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have h1 : HasDerivAt x (net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) t ↔
      ∀ ik : StateCoord n, HasDerivAt (fun s ↦ x s ik)
        ((net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) ik) t := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : StateCoord n ↦ ℝ)
    exact ⟨fun h ↦ hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h),
      fun h ↦ e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)⟩
  rw [h1]
  simp_rw [hasDerivAt_euclid_iff, Sigma.forall, PiLp.add_apply, stackedDrift_apply,
    ← agentState_apply, agentState_euclidLin_stackedInputMat]
end FiniteNetworkPlant
end ControlAffineNetwork

/-! ### 3. Oriented Graph Incidence, Edge Disagreement, Agreement Manifold, and Laplacian Law -/

/-- Arbitrary orientation of an undirected simple graph `G : SimpleGraph V` indexed by edge labels
`E`, assigning source and target vertices `src e`, `tgt e` bijectively onto `G.edgeSet`. -/
@[ext]
structure GraphOrientation {V : Type*} (G : SimpleGraph V) (E : Type*) where
  /-- Source (tail) vertex of oriented edge `e`, carrying entry `-1` in the incidence matrix. -/
  src : E → V
  /-- Target (head) vertex of oriented edge `e`, carrying entry `+1` in the incidence matrix. -/
  tgt : E → V
  /-- Every oriented edge label connects adjacent vertices of `G`. -/
  adj : ∀ e : E, G.Adj (src e) (tgt e)
  /-- The unordered edge assignment `e ↦ s(src e, tgt e)` is bijective onto `G.edgeSet`. -/
  bij : Function.Bijective (fun e : E ↦ (⟨s(src e, tgt e), G.mem_edgeSet.mpr (adj e)⟩ : G.edgeSet))

/-- Canonical orientation of any `G : SimpleGraph V` indexed by `G.edgeSet` via `Sym2.out`. -/
noncomputable def canonicalOrientation {V : Type*} (G : SimpleGraph V) :
    GraphOrientation G G.edgeSet where
  src e := e.1.out.1
  tgt e := e.1.out.2
  adj e := G.mem_edgeSet.mp (by rw [show s(e.1.out.1, e.1.out.2) = e.1 from e.1.out_eq]; exact e.2)
  bij := ⟨fun e₁ e₂ h ↦ Subtype.ext (e₁.1.out_eq.symm.trans
      ((congr_arg Subtype.val h).trans e₂.1.out_eq)),
    fun e ↦ ⟨e, Subtype.ext e.1.out_eq⟩⟩
theorem canonicalOrientation_def {V : Type*} (G : SimpleGraph V) :
    (canonicalOrientation G).src = (fun e : G.edgeSet ↦ e.1.out.1) ∧
      (canonicalOrientation G).tgt = (fun e : G.edgeSet ↦ e.1.out.2) := ⟨rfl, rfl⟩
@[simp, grind =] theorem canonicalOrientation_src {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) : (canonicalOrientation G).src e = e.1.out.1 := rfl
@[simp, grind =] theorem canonicalOrientation_tgt {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) : (canonicalOrientation G).tgt e = e.1.out.2 := rfl

namespace GraphOrientation
section BasicIncidence
variable {V E : Type*} {G : SimpleGraph V}
/-- Source and target of an oriented edge in a simple graph are distinct. -/
theorem src_ne_tgt (orient : GraphOrientation G E) (e : E) : orient.src e ≠ orient.tgt e :=
  (orient.adj e).ne
/-- Target and source of an oriented edge in a simple graph are distinct. -/
theorem tgt_ne_src (orient : GraphOrientation G E) (e : E) : orient.tgt e ≠ orient.src e :=
  (orient.adj e).ne'
/-- Equivalence `E ≃ G.edgeSet` induced by `orient.bij`. -/
noncomputable def edgeEquiv (orient : GraphOrientation G E) : E ≃ G.edgeSet :=
  Equiv.ofBijective _ orient.bij
theorem edgeEquiv_def (orient : GraphOrientation G E) :
    orient.edgeEquiv = Equiv.ofBijective _ orient.bij := rfl
@[simp, grind =] theorem edgeEquiv_apply_coe (orient : GraphOrientation G E) (e : E) :
    (orient.edgeEquiv e : Sym2 V) = s(orient.src e, orient.tgt e) := rfl
/-- Every adjacent vertex pair `G.Adj u v` is realized in one of the two directions by an edge. -/
theorem exists_edge_of_adj (orient : GraphOrientation G E) {u v : V} (huv : G.Adj u v) :
    ∃ e : E, (orient.src e = u ∧ orient.tgt e = v) ∨ (orient.src e = v ∧ orient.tgt e = u) := by
  obtain ⟨e, he⟩ := orient.bij.2 ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  exact ⟨e, Sym2.eq_iff.mp (congr_arg Subtype.val he)⟩
/-- A vertex quantity agreeing across every oriented edge of a preconnected graph is constant. -/
theorem eq_of_preconnected_of_forall_edge {α : Type*} (orient : GraphOrientation G E)
    (hG : G.Preconnected) {g : V → α} (he : ∀ e : E, g (orient.tgt e) = g (orient.src e))
    (i j : V) : g i = g j :=
  (hG i j).elim fun w ↦ by
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := orient.exists_edge_of_adj hadj
      · exact (he e).symm.trans ih
      · exact (he e).trans ih
/-- Oriented vertex-edge incidence matrix `B ∈ ℝ^{V × E}` (`-1` at `src`, `+1` at `tgt`). -/
noncomputable def incidenceMatrix (orient : GraphOrientation G E) : Matrix V E ℝ :=
  Matrix.of fun v e ↦ by
    classical
    exact if v = orient.src e then -1 else if v = orient.tgt e then 1 else 0
theorem incidenceMatrix_def (orient : GraphOrientation G E) :
    orient.incidenceMatrix = Matrix.of fun v e ↦ by
      classical
      exact if v = orient.src e then -1 else if v = orient.tgt e then 1 else 0 := rfl
@[simp, grind =] theorem incidenceMatrix_src (orient : GraphOrientation G E) (e : E) :
    orient.incidenceMatrix (orient.src e) e = -1 := by simp [incidenceMatrix]
@[simp, grind =] theorem incidenceMatrix_tgt (orient : GraphOrientation G E) (e : E) :
    orient.incidenceMatrix (orient.tgt e) e = 1 := by simp [incidenceMatrix, orient.tgt_ne_src e]
@[simp, grind =] theorem incidenceMatrix_of_ne (orient : GraphOrientation G E) {v : V} {e : E}
    (hsrc : v ≠ orient.src e) (htgt : v ≠ orient.tgt e) :
    orient.incidenceMatrix v e = 0 := by simp [incidenceMatrix, hsrc, htgt]
/-- Edge disagreement operator `B^\top \otimes I_d : Matrix (EdgeOutCoord E d) (NodeOutCoord V d)
ℝ`. -/
noncomputable def edgeDisagreementMat (orient : GraphOrientation G E) (d : ℕ) :
    Matrix (EdgeOutCoord E d) (NodeOutCoord V d) ℝ :=
  orient.incidenceMatrixᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
theorem edgeDisagreementMat_def (orient : GraphOrientation G E) (d : ℕ) :
    orient.edgeDisagreementMat d = orient.incidenceMatrixᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
@[simp, grind =] theorem edgeDisagreementMat_apply (orient : GraphOrientation G E) (d : ℕ)
    (ek : EdgeOutCoord E d) (vl : NodeOutCoord V d) :
    orient.edgeDisagreementMat d ek vl =
      orient.incidenceMatrix vl.1 ek.1 * (1 : Matrix (Fin d) (Fin d) ℝ) ek.2 vl.2 := rfl
end BasicIncidence

section FiniteVerticesIncidence
variable {V E : Type*} [Fintype V] {G : SimpleGraph V}
@[simp, grind =] theorem transpose_incidenceMatrix_mulVec_apply (orient : GraphOrientation G E)
    (f : V → ℝ) (e : E) :
    (orient.incidenceMatrixᵀ *ᵥ f) e = f (orient.tgt e) - f (orient.src e) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (orient.src e)),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨orient.tgt_ne_src e, Finset.mem_univ (orient.tgt e)⟩)]
  have hrest : ∑ v ∈ (Finset.univ.erase (orient.src e)).erase (orient.tgt e),
      orient.incidenceMatrix v e * f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      have hvt : v ≠ orient.tgt e := (Finset.mem_erase.mp hv).1
      have hvs : v ≠ orient.src e := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [orient.incidenceMatrix_of_ne hvs hvt]
  rw [hrest, orient.incidenceMatrix_src, orient.incidenceMatrix_tgt]; ring
@[simp, grind =] theorem edgeDisagreementMat_mulVec_apply (orient : GraphOrientation G E) (d : ℕ)
    (y : NodeOutCoord V d → ℝ) (ek : EdgeOutCoord E d) :
    (orient.edgeDisagreementMat d *ᵥ y) ek =
      y (orient.tgt ek.1, ek.2) - y (orient.src ek.1, ek.2) := by
  rcases ek with ⟨e, k⟩; simp only [Matrix.mulVec, dotProduct, edgeDisagreementMat_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ v : V,
      (∑ l : Fin d, (orient.incidenceMatrix v e * (1 : Matrix (Fin d) (Fin d) ℝ) k l) * y (v, l)) =
        orient.incidenceMatrix v e * y (v, k) := fun v ↦ by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner]; exact orient.transpose_incidenceMatrix_mulVec_apply (fun v ↦ y (v, k)) e
/-- Coordinatewise action of `euclidLin (orient.edgeDisagreementMat d)` on stacked node outputs. -/
theorem euclidLin_edgeDisagreementMat_apply (orient : GraphOrientation G E) (d : ℕ)
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (ek : EdgeOutCoord E d) :
    euclidLin (orient.edgeDisagreementMat d) y ek =
      y (orient.tgt ek.1, ek.2) - y (orient.src ek.1, ek.2) := by simp
@[simp, grind =] theorem edgeSlice_euclidLin_edgeDisagreementMat (orient : GraphOrientation G E)
    (d : ℕ) (y : EuclideanSpace ℝ (NodeOutCoord V d)) (e : E) :
    edgeSlice (euclidLin (orient.edgeDisagreementMat d) y) e =
      agentOutput y (orient.tgt e) - agentOutput y (orient.src e) := by ext k; simp
/-- On a connected graph, `ker(B^\top \otimes I_d)` consists of consensus node outputs. -/
theorem euclidLin_edgeDisagreementMat_eq_zero_iff (orient : GraphOrientation G E) {d : ℕ}
    (hG : G.Connected) {y : EuclideanSpace ℝ (NodeOutCoord V d)} :
    euclidLin (orient.edgeDisagreementMat d) y = 0 ↔
      ∀ i j : V, agentOutput y i = agentOutput y j :=
  ⟨fun hy ↦ orient.eq_of_preconnected_of_forall_edge hG.preconnected fun e ↦ by
      have he : edgeSlice (euclidLin (orient.edgeDisagreementMat d) y) e = 0 := by simp [hy]
      rwa [edgeSlice_euclidLin_edgeDisagreementMat, sub_eq_zero] at he,
    fun hcons ↦ ext_edgeSlice fun e ↦ by simp [hcons (orient.tgt e) (orient.src e)]⟩
/-- For a connected graph on `V`, `\mathrm{rk}(B^\top) = |V| - 1`. -/
theorem rank_transpose_incidenceMatrix (orient : GraphOrientation G E) (hG : G.Connected) :
    orient.incidenceMatrixᵀ.rank = Fintype.card V - 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hker_mem : ∀ f : V → ℝ,
      f ∈ LinearMap.ker orient.incidenceMatrixᵀ.mulVecLin ↔ ∀ v : V, f v = f v₀ := fun f ↦ by
    rw [LinearMap.mem_ker, Matrix.coe_mulVecLin]
    refine ⟨fun hf v ↦ orient.eq_of_preconnected_of_forall_edge hG.preconnected (fun e ↦ ?_) v v₀,
      fun hf ↦ funext fun e ↦ ?_⟩
    · have he := congr_fun hf e
      rwa [transpose_incidenceMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero] at he
    · rw [transpose_incidenceMatrix_mulVec_apply, Pi.zero_apply, hf (orient.tgt e),
        hf (orient.src e), sub_self]
  let kerEquiv : ℝ ≃ₗ[ℝ] LinearMap.ker orient.incidenceMatrixᵀ.mulVecLin :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, (hker_mem _).mpr fun _ ↦ rfl⟩
      invFun := fun f ↦ f.1 v₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ Subtype.ext (funext fun v ↦ ((hker_mem f.1).mp f.2 v).symm) }
  have hker_dim : Module.finrank ℝ (LinearMap.ker orient.incidenceMatrixᵀ.mulVecLin) = 1 := by
    rw [← kerEquiv.finrank_eq, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker orient.incidenceMatrixᵀ.mulVecLin
  rw [hker_dim, Module.finrank_fintype_fun_eq_card] at hrn; rw [Matrix.rank]; omega
/-- For a connected finite graph, `\mathrm{rk}(B) = |V| - 1`. -/
theorem rank_incidenceMatrix [Fintype E] (orient : GraphOrientation G E) (hG : G.Connected) :
    orient.incidenceMatrix.rank = Fintype.card V - 1 := by
  rw [← Matrix.rank_transpose, orient.rank_transpose_incidenceMatrix hG]
/-- For a connected graph on `V`, `\mathrm{rk}(B^\top \otimes I_d) = (|V| - 1) d`. -/
theorem rank_edgeDisagreementMat (orient : GraphOrientation G E) (d : ℕ) (hG : G.Connected) :
    (orient.edgeDisagreementMat d).rank = (Fintype.card V - 1) * d := by
  rw [edgeDisagreementMat_def, Matrix.rank_kronecker,
    orient.rank_transpose_incidenceMatrix hG, Matrix.rank_one, Fintype.card_fin]
end FiniteVerticesIncidence

section WeightedLaplacianAndDiffusiveCoupling
variable {V E : Type*} {G : SimpleGraph V}
/-- Weighted undirected graph Laplacian `L_w = B \mathrm{diag}(w) B^\top ∈ ℝ^{V × V}`. -/
noncomputable def weightedGraphLaplacian [Fintype E] (orient : GraphOrientation G E)
    (w : E → ℝ) : Matrix V V ℝ := by
  classical exact orient.incidenceMatrix * Matrix.diagonal w * orient.incidenceMatrixᵀ
theorem weightedGraphLaplacian_def [Fintype E] (orient : GraphOrientation G E) (w : E → ℝ) :
    orient.weightedGraphLaplacian w = by
      classical exact orient.incidenceMatrix * Matrix.diagonal w * orient.incidenceMatrixᵀ := rfl
@[simp, grind =] theorem weightedGraphLaplacian_apply [Fintype E] (orient : GraphOrientation G E)
    (w : E → ℝ) (i j : V) : orient.weightedGraphLaplacian w i j =
      ∑ e : E, orient.incidenceMatrix i e * w e * orient.incidenceMatrix j e := by
  classical
  let D : Matrix E E ℝ := Matrix.diagonal w
  change ((orient.incidenceMatrix * D) * orient.incidenceMatrixᵀ) i j = _
  rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun e _ ↦ by simp [D, Matrix.mul_diagonal]

/-- `weightedGraphLaplacian orient w` is symmetric for any edge weights `w`. -/
theorem isSymm_weightedGraphLaplacian [Fintype E] (orient : GraphOrientation G E) (w : E → ℝ) :
    (orient.weightedGraphLaplacian w).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, weightedGraphLaplacian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetric neighbor-pair weight `a_{ij}` induced by edge weights `w : E → ℝ`. -/
noncomputable def neighborWeight [Fintype E] (orient : GraphOrientation G E) (w : E → ℝ)
    (i j : V) : ℝ := by
  classical exact ∑ e : E, if s(orient.src e, orient.tgt e) = s(i, j) then w e else 0
theorem neighborWeight_def [Fintype E] (orient : GraphOrientation G E) (w : E → ℝ) (i j : V) :
    orient.neighborWeight w i j = by
      classical exact ∑ e : E, if s(orient.src e, orient.tgt e) = s(i, j) then w e else 0 := rfl
@[simp, grind =] theorem neighborWeight_src_tgt [Fintype E] (orient : GraphOrientation G E)
    (w : E → ℝ) (e : E) : orient.neighborWeight w (orient.src e) (orient.tgt e) = w e := by
  classical
  rw [neighborWeight_def, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    have hne : s(orient.src e', orient.tgt e') ≠ s(orient.src e, orient.tgt e) := fun h ↦
      he' (orient.bij.1 (Subtype.ext h))
    simp [hne]
  · intro he; exact absurd (Finset.mem_univ e) he
/-- `neighborWeight` vanishes on non-adjacent vertex pairs. -/
theorem neighborWeight_of_not_adj [Fintype E] (orient : GraphOrientation G E) (w : E → ℝ)
    {i j : V} (hij : ¬ G.Adj i j) : orient.neighborWeight w i j = 0 := by
  classical
  rw [neighborWeight_def]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : s(orient.src e, orient.tgt e) ≠ s(i, j) := fun h ↦
    hij (G.mem_edgeSet.mp (h ▸ G.mem_edgeSet.mpr (orient.adj e)))
  simp [hne]
/-- Static diffusive output-coupling law
`u_i = \phi_i - \sum_{j \in \mathcal{N}_i} a_{ij} \psi(y_i - y_j)` stacked across `V × Fin d`. -/
noncomputable def staticDiffusiveCoupling [Fintype V] [Fintype E] {d : ℕ}
    (orient : GraphOrientation G E) (φ : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) : EuclideanSpace ℝ (NodeOutCoord V d) := by
  classical
  exact colOutput fun i ↦ φ i - ∑ j : V,
    if G.Adj i j then orient.neighborWeight w i j • ψ (agentOutput y i - agentOutput y j) else 0
theorem staticDiffusiveCoupling_def [Fintype V] [Fintype E] {d : ℕ}
    (orient : GraphOrientation G E) (φ : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) :
    orient.staticDiffusiveCoupling φ w ψ y = by
      classical exact colOutput fun i ↦ φ i - ∑ j : V,
        if G.Adj i j then orient.neighborWeight w i j • ψ (agentOutput y i - agentOutput y j)
        else 0 := rfl
/-- Incident-edge expansion of `staticDiffusiveCoupling` at agent `i`. -/
theorem agentOutput_staticDiffusiveCoupling_eq_incident_sum [Fintype V] [Fintype E] {d : ℕ}
    (orient : GraphOrientation G E) (φ : V → EuclideanSpace ℝ (Fin d)) (w : E → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) (i : V) :
    agentOutput (orient.staticDiffusiveCoupling φ w ψ y) i =
      φ i - ∑ e : E, by
        classical
        exact if i = orient.src e then w e • ψ (agentOutput y i - agentOutput y (orient.tgt e))
          else if i = orient.tgt e then w e • ψ (agentOutput y i - agentOutput y (orient.src e))
          else 0 := by
  classical
  simp only [staticDiffusiveCoupling_def, agentOutput_colOutput]; congr 1
  have hterm : ∀ j : V,
      (if G.Adj i j then orient.neighborWeight w i j • ψ (agentOutput y i - agentOutput y j)
       else 0) = ∑ e : E, if s(orient.src e, orient.tgt e) = s(i, j) then
          w e • ψ (agentOutput y i - agentOutput y j) else 0 := fun j ↦ by
    by_cases hij : G.Adj i j
    · simp only [ite_true, hij, neighborWeight_def, Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · simp only [ite_false, hij]; symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : s(orient.src e, orient.tgt e) ≠ s(i, j) := fun h ↦
        hij (G.mem_edgeSet.mp (h ▸ G.mem_edgeSet.mpr (orient.adj e)))
      simp [hne]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases his : i = orient.src e
  · subst his; rw [Finset.sum_eq_single (orient.tgt e)]
    · simp
    · intro j _ hjt
      have hne : s(orient.src e, orient.tgt e) ≠ s(orient.src e, j) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hjt h2.symm)
          (fun ⟨_, h2⟩ ↦ orient.src_ne_tgt e h2.symm)
      simp [hne]
    · intro ht; exact absurd (Finset.mem_univ (orient.tgt e)) ht
  · by_cases hit : i = orient.tgt e
    · subst hit; rw [Finset.sum_eq_single (orient.src e)]
      · simp [orient.tgt_ne_src e, Sym2.eq_swap]
      · intro j _ hjs
        have hne : s(orient.src e, orient.tgt e) ≠ s(orient.tgt e, j) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ orient.src_ne_tgt e h1)
            (fun ⟨h1, _⟩ ↦ hjs h1.symm)
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ (orient.src e)) hs
    · simp only [his, hit, ite_false]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : s(orient.src e, orient.tgt e) ≠ s(i, j) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ his h1.symm) (fun ⟨_, h2⟩ ↦ hit h2.symm)
      simp [hne]
/-- For zero local drift compensation (`φ = 0`) and linear coupling (`ψ = id`), the static
diffusive law equals `-euclidLin (weightedGraphLaplacian orient w ⊗ₖ 1) y`. -/
theorem staticDiffusiveCoupling_zero_id_eq_neg_laplacian [Fintype V] [Fintype E] {d : ℕ}
    (orient : GraphOrientation G E) (w : E → ℝ)
    (y : EuclideanSpace ℝ (NodeOutCoord V d)) :
    orient.staticDiffusiveCoupling 0 w id y =
      -euclidLin (orient.weightedGraphLaplacian w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) y := by
  classical
  apply ext_agentOutput; intro i
  rw [orient.agentOutput_staticDiffusiveCoupling_eq_incident_sum]; ext k
  change (0 - ∑ e : E,
    if i = orient.src e then w e • (agentOutput y i - agentOutput y (orient.tgt e))
    else if i = orient.tgt e then w e • (agentOutput y i - agentOutput y (orient.src e))
    else 0).ofLp k =
      -(euclidLin (orient.weightedGraphLaplacian w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) y (i, k))
  rw [zero_sub, PiLp.neg_apply, neg_inj, WithLp.ofLp_sum, Finset.sum_apply, euclidLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ j : V,
      (∑ l : Fin d,
          (orient.weightedGraphLaplacian w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (i, k) (j, l) *
            y (j, l)) =
        ∑ e : E, orient.incidenceMatrix i e * w e * (orient.incidenceMatrix j e * y (j, k)) := by
    intro j; rw [Finset.sum_eq_single k]
    · simp [weightedGraphLaplacian_apply, Finset.sum_mul, mul_assoc]
    · intro l _ hlk; simp [hlk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsum :
      (∑ j : V, orient.incidenceMatrix i e * w e * (orient.incidenceMatrix j e * y (j, k))) =
        orient.incidenceMatrix i e * w e * (y (orient.tgt e, k) - y (orient.src e, k)) := by
    rw [← Finset.mul_sum]; congr 1
    exact orient.transpose_incidenceMatrix_mulVec_apply (fun j ↦ y (j, k)) e
  rw [hsum]
  by_cases his : i = orient.src e
  · subst his; simp [orient.incidenceMatrix_src]; ring
  · by_cases hit : i = orient.tgt e
    · subst hit; simp [his]
    · simp [his, hit]
end WeightedLaplacianAndDiffusiveCoupling
end GraphOrientation

/-! ### 4. Edge Map, Agreement Manifold, Output Agreement, and Edge Jacobians -/

namespace ControlAffineNetwork
section EdgeMapAndAgreement
variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}
/-- Nonlinear edge disagreement map `F(x) = (B^\top \otimes I_d) h(x) ∈ ℝ^{m d}`. -/
noncomputable def edgeMap (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (EdgeOutCoord E d) :=
  euclidLin (orient.edgeDisagreementMat d) (net.stackedOutput x)
theorem edgeMap_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeMap orient x = euclidLin (orient.edgeDisagreementMat d) (net.stackedOutput x) := rfl
@[simp, grind =] theorem edgeSlice_edgeMap (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) (e : E) :
    edgeSlice (net.edgeMap orient x) e =
      net.outputMap (orient.tgt e) (agentState x (orient.tgt e)) -
        net.outputMap (orient.src e) (agentState x (orient.src e)) := by simp [edgeMap]
@[simp, grind =] theorem edgeMap_apply (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (ek : EdgeOutCoord E d) :
    net.edgeMap orient x ek =
      net.outputMap (orient.tgt ek.1) (agentState x (orient.tgt ek.1)) ek.2 -
        net.outputMap (orient.src ek.1) (agentState x (orient.src ek.1)) ek.2 := by simp [edgeMap]

/-- Analyticity of `edgeMap` for an analytic network on a finite graph. -/
theorem IsAnalytic.analyticOnNhd_edgeMap [Fintype E] {net : ControlAffineNetwork V n p d}
    (hnet : net.IsAnalytic) (orient : GraphOrientation G E) :
    AnalyticOnNhd ℝ (net.edgeMap orient) Set.univ :=
  (euclidCLM (orient.edgeDisagreementMat d)).comp_analyticOnNhd hnet.analyticOnNhd_stackedOutput

/-- Output agreement set `\mathcal{A} = F^{-1}(0) = \{x \mid (B^\top \otimes I_d) h(x) = 0\}`. -/
noncomputable def agreementManifold (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : Set (EuclideanSpace ℝ (StateCoord n)) :=
  net.edgeMap orient ⁻¹' {0}
theorem agreementManifold_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) :
    net.agreementManifold orient = net.edgeMap orient ⁻¹' {0} := rfl
@[simp, grind =] theorem mem_agreementManifold_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    x ∈ net.agreementManifold orient ↔ net.edgeMap orient x = 0 :=
  Set.mem_preimage.trans Set.mem_singleton_iff
/-- On a connected graph, `x ∈ agreementManifold` iff `h_i(x_i) = h_j(x_j)` for all `i, j : V`. -/
theorem mem_agreementManifold_iff_connected (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (hG : G.Connected) (x : EuclideanSpace ℝ (StateCoord n)) :
    x ∈ net.agreementManifold orient ↔
      ∀ i j : V, net.outputMap i (agentState x i) = net.outputMap j (agentState x j) := by
  rw [mem_agreementManifold_iff, edgeMap_def,
    orient.euclidLin_edgeDisagreementMat_eq_zero_iff hG]; simp
/-- Asymptotic output agreement `\lim_{t \to \infty} ‖z(t)‖ = 0` along a state curve `x(t)`. -/
def ReachesOutputAgreement [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : ℝ → EuclideanSpace ℝ (StateCoord n)) : Prop :=
  Filter.Tendsto (fun t ↦ ‖net.edgeMap orient (x t)‖) Filter.atTop (nhds 0)
theorem reachesOutputAgreement_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : ℝ → EuclideanSpace ℝ (StateCoord n)) :
    net.ReachesOutputAgreement orient x =
      Filter.Tendsto (fun t ↦ ‖net.edgeMap orient (x t)‖) Filter.atTop (nhds 0) := rfl
@[simp, grind =] theorem reachesOutputAgreement_iff [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : ℝ → EuclideanSpace ℝ (StateCoord n)) :
    net.ReachesOutputAgreement orient x ↔
      Filter.Tendsto (fun t ↦ ‖net.edgeMap orient (x t)‖) Filter.atTop (nhds 0) := Iff.rfl
/-- Asymptotic output agreement is equivalent to edgewise relative-output convergence to `0`. -/
theorem reachesOutputAgreement_iff_edge [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : ℝ → EuclideanSpace ℝ (StateCoord n)) :
    net.ReachesOutputAgreement orient x ↔
      ∀ e : E, Filter.Tendsto
        (fun t ↦ net.outputMap (orient.tgt e) (agentState (x t) (orient.tgt e)) -
          net.outputMap (orient.src e) (agentState (x t) (orient.src e)))
        Filter.atTop (nhds 0) := by
  rw [reachesOutputAgreement_iff, ← tendsto_zero_iff_norm_tendsto_zero, tendsto_euclid_iff]
  simp_rw [tendsto_euclid_iff, Prod.forall, ← edgeSlice_apply, edgeSlice_edgeMap]; rfl
/-- Instantaneous network output mean `\bar y(x) = |V|⁻¹ \sum_{j \in V} h_j(x_j) ∈ ℝ^d`. -/
noncomputable def networkOutputMean (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) : EuclideanSpace ℝ (Fin d) :=
  (Fintype.card V : ℝ)⁻¹ • ∑ j : V, net.outputMap j (agentState x j)
theorem networkOutputMean_def (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.networkOutputMean x =
      (Fintype.card V : ℝ)⁻¹ • ∑ j : V, net.outputMap j (agentState x j) := rfl
@[simp, grind =] theorem networkOutputMean_apply (net : ControlAffineNetwork V n p d)
    (x : EuclideanSpace ℝ (StateCoord n)) (k : Fin d) :
    net.networkOutputMean x k =
      (Fintype.card V : ℝ)⁻¹ * ∑ j : V, net.outputMap j (agentState x j) k := by
  simp [networkOutputMean, WithLp.ofLp_sum]
/-- On a connected graph, `ReachesOutputAgreement` implies every agent output converges to
`networkOutputMean (x t)`. -/
theorem tendsto_sub_networkOutputMean_of_reachesOutputAgreement [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E) (hG : G.Connected)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} (hagree : net.ReachesOutputAgreement orient x)
    (i : V) :
    Filter.Tendsto
      (fun t ↦ net.outputMap i (agentState (x t) i) - net.networkOutputMean (x t))
      Filter.atTop (nhds 0) := by
  have hedge := (net.reachesOutputAgreement_iff_edge orient x).mp hagree
  have hpair : ∀ u v : V, Filter.Tendsto
      (fun t ↦ net.outputMap u (agentState (x t) u) - net.outputMap v (agentState (x t) v))
      Filter.atTop (nhds 0) := fun u v ↦
    (hG.preconnected u v).elim fun w ↦ by
      induction w with
      | nil => simp
      | @cons a b _ hadj _ ih =>
        have hab : Filter.Tendsto
            (fun t ↦ net.outputMap a (agentState (x t) a) - net.outputMap b (agentState (x t) b))
            Filter.atTop (nhds 0) := by
          obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := orient.exists_edge_of_adj hadj
          · simpa using (hedge e).neg
          · exact hedge e
        simpa [sub_add_sub_cancel] using hab.add ih
  have : Nonempty V := hG.nonempty
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : Filter.Tendsto
      (fun t ↦ (Fintype.card V : ℝ)⁻¹ •
        ∑ j : V, (net.outputMap i (agentState (x t) i) - net.outputMap j (agentState (x t) j)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_finset_sum_zero Finset.univ fun j _ ↦ hpair i j).const_smul
      (Fintype.card V : ℝ)⁻¹
  refine hsum.congr fun t ↦ ?_; ext k
  simp only [PiLp.smul_apply, PiLp.sub_apply, networkOutputMean_apply, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul]
  rw [mul_sub, inv_mul_cancel_left₀ hcard]
/-- On a connected graph, `ReachesOutputAgreement` implies existence of a common reference
trajectory `\bar y : ℝ → ℝ^d` such that `y_i(t) - \bar y(t) → 0` for every agent `i : V`. -/
theorem exists_common_trajectory_of_reachesOutputAgreement [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E) (hG : G.Connected)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} (hagree : net.ReachesOutputAgreement orient x) :
    ∃ yBar : ℝ → EuclideanSpace ℝ (Fin d), ∀ i : V,
      Filter.Tendsto (fun t ↦ net.outputMap i (agentState (x t) i) - yBar t)
        Filter.atTop (nhds 0) :=
  ⟨fun t ↦ net.networkOutputMean (x t),
    net.tendsto_sub_networkOutputMean_of_reachesOutputAgreement orient hG hagree⟩
end EdgeMapAndAgreement

section JacobiansAndChainRule
/-- Local output Jacobian matrix `Dh_i(x_i) ∈ ℝ^{d × n_i}` extracted from `fderiv`. -/
noncomputable def agentOutputJacobian {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) (xi : EuclideanSpace ℝ (Fin (n i))) :
    Matrix (Fin d) (Fin (n i)) ℝ :=
  Matrix.of fun k r ↦ (fderiv ℝ (net.outputMap i) xi (EuclideanSpace.single r 1)).ofLp k
theorem agentOutputJacobian_def {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) (xi : EuclideanSpace ℝ (Fin (n i))) :
    net.agentOutputJacobian i xi =
      Matrix.of fun k r ↦ (fderiv ℝ (net.outputMap i) xi (EuclideanSpace.single r 1)).ofLp k := rfl
@[simp, grind =] theorem agentOutputJacobian_apply {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) (xi : EuclideanSpace ℝ (Fin (n i)))
    (k : Fin d) (r : Fin (n i)) :
    net.agentOutputJacobian i xi k r =
      fderiv ℝ (net.outputMap i) xi (EuclideanSpace.single r 1) k := rfl
private theorem clm_eq_euclidCLM_of_single {m d : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    L = euclidCLM (Matrix.of fun k r ↦ (L (EuclideanSpace.single r 1)).ofLp k) := by
  ext v k
  have hv : v = ∑ r : Fin m, v r • EuclideanSpace.single r (1 : ℝ) := by
    ext s; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; simp [Ne.symm hrs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  conv_lhs => rw [hv]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, euclidCLM_apply, euclidLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
/-- When `net.outputMap i` is differentiable at `xi`, `euclidCLM (net.agentOutputJacobian i xi)`
is its Fréchet derivative at `xi`. -/
theorem hasFDerivAt_outputMap_agentOutputJacobian {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) {xi : EuclideanSpace ℝ (Fin (n i))}
    (hdiff : DifferentiableAt ℝ (net.outputMap i) xi) :
    HasFDerivAt (net.outputMap i) (euclidCLM (net.agentOutputJacobian i xi)) xi := by
  rw [agentOutputJacobian_def, ← clm_eq_euclidCLM_of_single (fderiv ℝ (net.outputMap i) xi)]
  exact hdiff.hasFDerivAt
/-- When `net.outputMap i` is differentiable at `xi`, `fderiv ℝ (net.outputMap i) xi` acts as
`euclidLin (net.agentOutputJacobian i xi)`. -/
theorem fderiv_outputMap_eq_euclidLin_agentOutputJacobian {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) {xi : EuclideanSpace ℝ (Fin (n i))}
    (hdiff : DifferentiableAt ℝ (net.outputMap i) xi) (v : EuclideanSpace ℝ (Fin (n i))) :
    fderiv ℝ (net.outputMap i) xi v = euclidLin (net.agentOutputJacobian i xi) v := by
  rw [(net.hasFDerivAt_outputMap_agentOutputJacobian i hdiff).fderiv, euclidCLM_apply]
/-- Entrywise real analyticity of `agentOutputJacobian` when `net.IsAnalytic`. -/
theorem IsAnalytic.analyticOnNhd_agentOutputJacobian_entry {V : Type*} {n p : V → ℕ} {d : ℕ}
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (i : V) (k : Fin d) (r : Fin (n i)) :
    AnalyticOnNhd ℝ (fun xi ↦ net.agentOutputJacobian i xi k r) Set.univ := by
  let evalKR : (EuclideanSpace ℝ (Fin (n i)) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single r 1))
  exact evalKR.comp_analyticOnNhd (hnet.2.2 i).fderiv
/-- Operator-valued real analyticity of `agentOutputJacobian` when `net.IsAnalytic`. -/
theorem IsAnalytic.analyticOnNhd_agentOutputJacobian {V : Type*} {n p : V → ℕ} {d : ℕ}
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic) (i : V) :
    AnalyticOnNhd ℝ (fun xi ↦ euclidCLM (net.agentOutputJacobian i xi)) Set.univ :=
  analyticOnNhd_euclidCLM_iff.mpr (hnet.analyticOnNhd_agentOutputJacobian_entry i)
/-- Block-diagonal stacked output Jacobian `Dh(x) = \mathrm{blkdiag}(Dh_1(x_1), \dots, Dh_N(x_N))`.
-/
noncomputable def stackedOutputJacobian {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (NodeOutCoord V d) (StateCoord n) ℝ :=
  Matrix.of fun ik jr ↦ by
    classical
    exact if h : jr.1 = ik.1 then
      net.agentOutputJacobian ik.1 (agentState x ik.1) ik.2 (h ▸ jr.2) else 0
theorem stackedOutputJacobian_def {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.stackedOutputJacobian x = Matrix.of fun ik jr ↦ by
      classical
      exact if h : jr.1 = ik.1 then
        net.agentOutputJacobian ik.1 (agentState x ik.1) ik.2 (h ▸ jr.2) else 0 := rfl
@[simp, grind =] theorem stackedOutputJacobian_apply_same {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n))
    (i : V) (k : Fin d) (r : Fin (n i)) :
    net.stackedOutputJacobian x (i, k) ⟨i, r⟩ =
      net.agentOutputJacobian i (agentState x i) k r := by simp [stackedOutputJacobian]
@[simp, grind =] theorem stackedOutputJacobian_apply_of_ne {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (x : EuclideanSpace ℝ (StateCoord n))
    {i j : V} (hij : i ≠ j) (k : Fin d) (r : Fin (n j)) :
    net.stackedOutputJacobian x (i, k) ⟨j, r⟩ = 0 := by simp [stackedOutputJacobian, hij.symm]

section FiniteJacobians
variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}
@[simp, grind =] theorem agentOutput_euclidLin_stackedOutputJacobian
    (net : ControlAffineNetwork V n p d) (x v : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentOutput (euclidLin (net.stackedOutputJacobian x) v) i =
      euclidLin (net.agentOutputJacobian i (agentState x i)) (agentState v i) := by
  classical
  ext k; simp only [agentOutput_apply, euclidLin_apply, Matrix.mulVec, dotProduct, agentState_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun r _ ↦ by simp
  · intro j _ hji
    exact Finset.sum_eq_zero fun r _ ↦ by simp [stackedOutputJacobian_apply_of_ne net x hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- When `net.DifferentiableOutputAt x`, `euclidCLM (net.stackedOutputJacobian x)` is the Fréchet
derivative of `net.stackedOutput` at `x`. -/
theorem hasFDerivAt_stackedOutput_stackedOutputJacobian (net : ControlAffineNetwork V n p d)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x) :
    HasFDerivAt net.stackedOutput (euclidCLM (net.stackedOutputJacobian x)) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  rintro ⟨i, k⟩; rw [hasFDerivWithinAt_univ]
  have hi : HasFDerivAt (fun z ↦ net.outputMap i (agentState z i))
      ((euclidCLM (net.agentOutputJacobian i (agentState x i))).comp (agentStateCLM i)) x :=
    (net.hasFDerivAt_outputMap_agentOutputJacobian i (hdiff i)).comp x
      (agentStateCLM i).hasFDerivAt
  let pk : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj k
  have hik : HasFDerivAt (fun z ↦ net.stackedOutput z (i, k))
      (pk.comp ((euclidCLM (net.agentOutputJacobian i (agentState x i))).comp (agentStateCLM i)))
      x := pk.hasFDerivAt.comp x hi
  have hclm : (PiLp.proj 2 (fun _ : NodeOutCoord V d ↦ ℝ) (i, k)).comp
        (euclidCLM (net.stackedOutputJacobian x)) =
      pk.comp ((euclidCLM (net.agentOutputJacobian i (agentState x i))).comp (agentStateCLM i)) :=
    by
      ext v
      have hslice := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w k)
        (net.agentOutput_euclidLin_stackedOutputJacobian x v i)
      simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, euclidCLM_apply,
        agentStateCLM_apply, pk, EuclideanSpace.proj] at hslice ⊢
      exact hslice
  rwa [hclm]
/-- When `net.DifferentiableOutputAt x`, `fderiv ℝ net.stackedOutput x` acts as
`euclidLin (net.stackedOutputJacobian x)`. -/
theorem fderiv_stackedOutput_eq_euclidLin_stackedOutputJacobian
    (net : ControlAffineNetwork V n p d) {x : EuclideanSpace ℝ (StateCoord n)}
    (hdiff : net.DifferentiableOutputAt x) (v : EuclideanSpace ℝ (StateCoord n)) :
    fderiv ℝ net.stackedOutput x v = euclidLin (net.stackedOutputJacobian x) v := by
  rw [(net.hasFDerivAt_stackedOutput_stackedOutputJacobian hdiff).fderiv, euclidCLM_apply]
/-- Edge Jacobian `J(x) = DF(x) ∈ ℝ^{m d × \sum_i n_i}` extracted from `fderiv`. -/
noncomputable def edgeJacobian (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (EdgeOutCoord E d) (StateCoord n) ℝ :=
  Matrix.of fun ec ik ↦
    (fderiv ℝ (net.edgeMap orient) x (WithLp.toLp 2 (by classical exact Pi.single ik 1))).ofLp ec
theorem edgeJacobian_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeJacobian orient x = Matrix.of fun ec ik ↦
      (fderiv ℝ (net.edgeMap orient) x
        (WithLp.toLp 2 (by classical exact Pi.single ik 1))).ofLp ec := rfl
@[simp, grind =] theorem edgeJacobian_apply (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (ec : EdgeOutCoord E d) (ik : StateCoord n) :
    net.edgeJacobian orient x ec ik = fderiv ℝ (net.edgeMap orient) x
      (WithLp.toLp 2 (by classical exact Pi.single ik 1)) ec := rfl
/-- Factorization `J(x) = (B^\top \otimes I_d) Dh(x)` of the Fréchet edge Jacobian when the local
output maps are differentiable at `x`. -/
theorem edgeJacobian_eq_mul (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : EuclideanSpace ℝ (StateCoord n)}
    (hdiff : net.DifferentiableOutputAt x) :
    net.edgeJacobian orient x = orient.edgeDisagreementMat d * net.stackedOutputJacobian x := by
  classical
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  have hF : HasFDerivAt (net.edgeMap orient)
      (euclidCLM (orient.edgeDisagreementMat d * net.stackedOutputJacobian x)) x := by
    rw [euclidCLM_mul]
    exact (euclidCLM (orient.edgeDisagreementMat d)).hasFDerivAt.comp x
      (net.hasFDerivAt_stackedOutput_stackedOutputJacobian hdiff)
  ext ec ik
  rw [edgeJacobian_apply, hF.fderiv, euclidCLM_apply, euclidLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_single_one]; rfl
/-- When `net.DifferentiableOutputAt x`, `euclidCLM (net.edgeJacobian orient x)` is the Fréchet
derivative of `net.edgeMap orient` at `x`. -/
theorem hasFDerivAt_edgeMap_edgeJacobian [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : EuclideanSpace ℝ (StateCoord n)}
    (hdiff : net.DifferentiableOutputAt x) :
    HasFDerivAt (net.edgeMap orient) (euclidCLM (net.edgeJacobian orient x)) x := by
  rw [net.edgeJacobian_eq_mul orient hdiff, euclidCLM_mul]
  exact (euclidCLM (orient.edgeDisagreementMat d)).hasFDerivAt.comp x
    (net.hasFDerivAt_stackedOutput_stackedOutputJacobian hdiff)
/-- When `net.DifferentiableOutputAt x`, `fderiv ℝ (net.edgeMap orient) x` acts as
`euclidLin (net.edgeJacobian orient x)`. -/
theorem fderiv_edgeMap_eq_euclidLin_edgeJacobian
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdiff : net.DifferentiableOutputAt x)
    (v : EuclideanSpace ℝ (StateCoord n)) :
    fderiv ℝ (net.edgeMap orient) x v = euclidLin (net.edgeJacobian orient x) v := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  rw [(net.hasFDerivAt_edgeMap_edgeJacobian orient hdiff).fderiv, euclidCLM_apply]
/-- Entrywise real analyticity of `edgeJacobian` when `net.IsAnalytic`. -/
theorem IsAnalytic.analyticOnNhd_edgeJacobian_entry
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) (ec : EdgeOutCoord E d) (ik : StateCoord n) :
    AnalyticOnNhd ℝ (fun x ↦ net.edgeJacobian orient x ec ik) Set.univ := by
  have : Finite E := Finite.of_equiv G.edgeSet orient.edgeEquiv.symm
  let _ := Fintype.ofFinite E
  let v : EuclideanSpace ℝ (StateCoord n) := WithLp.toLp 2 (by classical exact Pi.single ik 1)
  let evalEC :
      (EuclideanSpace ℝ (StateCoord n) →L[ℝ] EuclideanSpace ℝ (EdgeOutCoord E d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj ec).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) v)
  exact evalEC.comp_analyticOnNhd (hnet.analyticOnNhd_edgeMap orient).fderiv
/-- Operator-valued real analyticity of `edgeJacobian` when `net.IsAnalytic`. -/
theorem IsAnalytic.analyticOnNhd_edgeJacobian [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) :
    AnalyticOnNhd ℝ (fun x ↦ euclidCLM (net.edgeJacobian orient x)) Set.univ :=
  analyticOnNhd_euclidCLM_iff.mpr (hnet.analyticOnNhd_edgeJacobian_entry orient)
/-- **ODE chain rule for edge disagreements.** Along any plant trajectory `net.IsTrajectoryOn x u S`
at `t ∈ S` with `net.DifferentiableOutputAt (x t)`, the edge signal `z(s) = F(x(s))` satisfies
`\dot z(t) = J(x(t)) f(x(t)) + J(x(t)) G(x(t)) u(t)`. -/
theorem hasDerivAt_edgeMap_trajectory [Finite E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : ℝ → EuclideanSpace ℝ (StateCoord n)}
    {u : ℝ → EuclideanSpace ℝ (InputCoord p)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x u S) {t : ℝ} (ht : t ∈ S)
    (hdiff : net.DifferentiableOutputAt (x t)) :
    (let _ := Fintype.ofFinite E
     HasDerivAt (fun s ↦ net.edgeMap orient (x s))
      (euclidLin (net.edgeJacobian orient (x t)) (net.stackedDrift (x t)) +
        euclidLin (net.edgeJacobian orient (x t) * net.stackedInputMat (x t)) (u t)) t) := by
  let _ := Fintype.ofFinite E
  have hcomp := (net.hasFDerivAt_edgeMap_edgeJacobian orient hdiff).comp_hasDerivAt t (htraj t ht)
  have hval : euclidCLM (net.edgeJacobian orient (x t))
        (net.stackedDrift (x t) + euclidLin (net.stackedInputMat (x t)) (u t)) =
      euclidLin (net.edgeJacobian orient (x t)) (net.stackedDrift (x t)) +
        euclidLin (net.edgeJacobian orient (x t) * net.stackedInputMat (x t)) (u t) := by
    rw [euclidCLM_apply, map_add, euclidLin_mul_apply]
  rwa [hval] at hcomp
end FiniteJacobians
end JacobiansAndChainRule
end ControlAffineNetwork
end Papers.arxiv_2603_17129
