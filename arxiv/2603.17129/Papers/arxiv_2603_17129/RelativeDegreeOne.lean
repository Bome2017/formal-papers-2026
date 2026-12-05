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

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2603_17129.ProblemSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.List.Chain
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.Compact

/-!
# Relative-Degree-One Distributed Consensus and Admissibility

This module formalizes Section IV-B (`\label{subsec:distributed_outer_loop}`) and Remark 5
(`\label{rem:rd1_implies_admissible}`) of `arXiv:2603.17129v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17129.RelativeDegreeOneData`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.rd1Data`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.hasDerivAt_outputMap_rd1`: relative-degree-one
  agent output dynamics `\dot y_i = a_i(x_i) + H_i(x_i) u_i` and their derivation from
  `ControlAffineNetwork` via `a_i(x_i) = Dh_i(x_i) f_i(x_i)` and `H_i(x_i) = Dh_i(x_i) G_i(x_i)`.
* `Papers.arxiv_2603_17129.IsRightInvertible`: right-invertibility predicate `M * M.pinv = 1`
  together with surjectivity and full-row-rank characterizations.
* `Papers.arxiv_2603_17129.localRightInverseControl`,
  `Papers.arxiv_2603_17129.norm_agentInput_localRightInverseControl_le`,
  `Papers.arxiv_2603_17129.hasDerivAt_feedbackLinearized`: minimum-norm local right-inversion
  controller `u_i = H_i(x_i)^\dagger (v_i - a_i(x_i))`, its Euclidean minimum-norm optimality,
  and exact output feedback linearization `\dot y_i = v_i`.
* `Papers.arxiv_2603_17129.WeightedDigraph`, `Papers.arxiv_2603_17129.directedLaplacian`,
  `Papers.arxiv_2603_17129.directedLaplacian_eq_outLaplacian`,
  `Papers.arxiv_2603_17129.HasDirectedSpanningTree`,
  `Papers.arxiv_2603_17129.hasDirectedSpanningTree_iff_exists_root_reflTransGen`,
  `Papers.arxiv_2603_17129.diffusiveOuterLoop`: weighted directed graphs connected to
  `Matrix.IsNonnegWeightMatrix` and `Digraph`, directed graph Laplacian
  `(Matrix.of w).outLaplacian`, directed spanning tree reachability characterization, and stacked
  closed-loop diffusive outer-loop dynamics `\dot y = -(L \otimes I_d) y`.
* `Papers.arxiv_2603_17129.distributed_outer_loop_consensus`,
  `Papers.arxiv_2603_17129.WeightedDigraph.distributed_outer_loop_consensus`,
  `Papers.arxiv_2603_17129.distributed_outer_loop_reachesOutputAgreement`: asymptotic output
  consensus under local right inversion and diffusive coupling over a digraph containing a
  directed spanning tree.
* `Papers.arxiv_2603_17129.localRightInverseControl_realizes_outer_loop`,
  `Papers.arxiv_2603_17129.rd1_rightInvertible_implies_transversality_and_admissibility`,
  `Papers.arxiv_2603_17129.distributed_outer_loop_witness`: realization of the diffusive outer
  loop in the edge-driven lift family, automatic agentwise transversality plus exact network
  admissibility, and an explicit non-degenerate witness on a directed path.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`), Section IV-B
(`\label{subsec:distributed_outer_loop}`) and Remark 5 (`\label{rem:rd1_implies_admissible}`):
* `\label{eq:ydot_again}`: `RelativeDegreeOneData`, `ControlAffineNetwork.rd1Data`,
  `ControlAffineNetwork.hasDerivAt_outputMap_rd1`, `IsRightInvertible`,
  `isRightInvertible_iff_surjective_euclidLin`, `isRightInvertible_iff_rank_eq`.
* `\label{eq:local_inversion_again}`: `localRightInverseControl`,
  `norm_agentInput_localRightInverseControl_le`,
  `norm_agentInput_localRightInverseControl_eq_iff`, `hasDerivAt_feedbackLinearized`.
* `\label{eq:outer_loop_diffusive_again}`, `\label{thm:distributed_outer_loop_consensus}`:
  `WeightedDigraph`, `directedLaplacian`, `directedLaplacian_eq_outLaplacian`,
  `HasDirectedSpanningTree`, `hasDirectedSpanningTree_iff_exists_root_reflTransGen`,
  `diffusiveOuterLoop`, `hasDerivAt_colOutput_diffusiveOuterLoop`,
  `distributed_outer_loop_consensus`, `WeightedDigraph.distributed_outer_loop_consensus`,
  `distributed_outer_loop_reachesOutputAgreement`.
* `\label{rem:relation_family_diffusive}`: `localRightInverseControl_realizes_outer_loop`.
* `\label{rem:rd1_implies_admissible}`:
  `rd1_rightInvertible_implies_transversality_and_admissibility`,
  `distributed_outer_loop_witness`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2603_17129
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Relative-Degree-One Agent Dynamics and Right Invertibility -/

/-- Relative-degree-one agent output dynamics data `\dot y_i = a_i(x_i) + H_i(x_i) u_i`,
comprising the local output drift `a_i : ℝ^{n_i} → ℝ^d` and decoupling matrix
`H_i : ℝ^{n_i} → ℝ^{d × p_i}`. -/
@[ext]
structure RelativeDegreeOneData (V : Type*) (n p : V → ℕ) (d : ℕ) where
  /-- Local output drift vector field `a_i : ℝ^{n_i} → ℝ^d` of agent `i`. -/
  a : ∀ i : V, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin d)
  /-- Local decoupling matrix `H_i : ℝ^{n_i} → ℝ^{d × p_i}` of agent `i`. -/
  H : ∀ i : V, EuclideanSpace ℝ (Fin (n i)) → Matrix (Fin d) (Fin (p i)) ℝ

/-- Canonical relative-degree-one output dynamics data induced by a control-affine network via
`a_i(x_i) = Dh_i(x_i) f_i(x_i)` and `H_i(x_i) = Dh_i(x_i) G_i(x_i)`. -/
@[expose] noncomputable def ControlAffineNetwork.rd1Data {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) : RelativeDegreeOneData V n p d where
  a i xi := euclidLin (net.agentOutputJacobian i xi) (net.drift i xi)
  H i xi := net.agentOutputJacobian i xi * net.inputMat i xi

theorem ControlAffineNetwork.rd1Data_def {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) :
    net.rd1Data =
      { a := fun i xi ↦ euclidLin (net.agentOutputJacobian i xi) (net.drift i xi)
        H := fun i xi ↦ net.agentOutputJacobian i xi * net.inputMat i xi } := rfl

@[simp, grind =] theorem ControlAffineNetwork.rd1Data_a {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) (xi : EuclideanSpace ℝ (Fin (n i))) :
    net.rd1Data.a i xi = euclidLin (net.agentOutputJacobian i xi) (net.drift i xi) := rfl

@[simp, grind =] theorem ControlAffineNetwork.rd1Data_H {V : Type*} {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) (i : V) (xi : EuclideanSpace ℝ (Fin (n i))) :
    net.rd1Data.H i xi = net.agentOutputJacobian i xi * net.inputMat i xi := rfl

/-- Along any plant trajectory `net.IsTrajectoryOn x u S` with differentiable outputs at `x t`,
the agent output `y_i(s) = h_i(x_i(s))` satisfies `\dot y_i(t) = a_i(x_i(t)) + H_i(x_i(t)) u_i(t)`
for `net.rd1Data`. -/
theorem ControlAffineNetwork.hasDerivAt_outputMap_rd1 {V : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ}
    (net : ControlAffineNetwork V n p d) {x : ℝ → EuclideanSpace ℝ (StateCoord n)}
    {u : ℝ → EuclideanSpace ℝ (InputCoord p)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x u S) {t : ℝ} (ht : t ∈ S)
    (hdiff : net.DifferentiableOutputAt (x t)) (i : V) :
    HasDerivAt (fun s ↦ net.outputMap i (agentState (x s) i))
      (net.rd1Data.a i (agentState (x t) i) +
        euclidLin (net.rd1Data.H i (agentState (x t) i)) (agentInput (u t) i)) t := by
  have hxi := (net.isTrajectoryOn_iff_agent x u S).mp htraj t ht i
  have hcomp := (net.hasFDerivAt_outputMap_agentOutputJacobian i (hdiff i)).comp_hasDerivAt t hxi
  have hval : euclidCLM (net.agentOutputJacobian i (agentState (x t) i))
        (net.drift i (agentState (x t) i) +
          euclidLin (net.inputMat i (agentState (x t) i)) (agentInput (u t) i)) =
      net.rd1Data.a i (agentState (x t) i) +
        euclidLin (net.rd1Data.H i (agentState (x t) i)) (agentInput (u t) i) := by
    rw [euclidCLM_apply, map_add, rd1Data_a, rd1Data_H, euclidLin_mul_apply]
  rwa [hval] at hcomp

/-- A real `d × m` matrix `M` is *right invertible* if `M * M.pinv = 1`. -/
@[expose] def IsRightInvertible {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  M * M.pinv = (1 : Matrix (Fin d) (Fin d) ℝ)

theorem isRightInvertible_def {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    IsRightInvertible M ↔ M * M.pinv = (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

@[simp, grind =] theorem isRightInvertible_iff {d m : ℕ} {M : Matrix (Fin d) (Fin m) ℝ} :
    IsRightInvertible M ↔ M * M.pinv = (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- Unpacks `IsRightInvertible M` as the matrix identity `M * M.pinv = 1`. -/
theorem IsRightInvertible.mul_pinv {d m : ℕ} {M : Matrix (Fin d) (Fin m) ℝ}
    (h : IsRightInvertible M) : M * M.pinv = (1 : Matrix (Fin d) (Fin d) ℝ) := h

/-- Right-inversion identity `euclidLin M (euclidLin M.pinv v) = v` for right-invertible `M`. -/
theorem IsRightInvertible.euclidLin_mul_pinv {d m : ℕ} {M : Matrix (Fin d) (Fin m) ℝ}
    (h : IsRightInvertible M) (v : EuclideanSpace ℝ (Fin d)) :
    euclidLin M (euclidLin M.pinv v) = v := by
  rw [← euclidLin_mul_apply, h.mul_pinv, euclidLin_one, LinearMap.id_apply]

/-- Right invertibility `M * M.pinv = 1` is equivalent to surjectivity of `euclidLin M`. -/
theorem isRightInvertible_iff_surjective_euclidLin {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    IsRightInvertible M ↔ Function.Surjective (euclidLin M) := by
  refine ⟨fun h v ↦ ⟨euclidLin M.pinv v, h.euclidLin_mul_pinv v⟩, fun hsurj ↦ ?_⟩
  ext i j
  let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j 1)
  obtain ⟨w, hw⟩ := hsurj ej
  have hvec : euclidLin (M * M.pinv) ej = ej := by
    calc euclidLin (M * M.pinv) ej
        = euclidLin (M * M.pinv) (euclidLin M w) := by rw [hw]
      _ = euclidLin (M * M.pinv * M) w := by rw [← euclidLin_mul_apply]
      _ = euclidLin M w := by rw [Matrix.mul_pinv_mul_self]
      _ = ej := hw
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hvec
  simpa [ej, Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply, eq_comm] using hi

/-- Right invertibility `M * M.pinv = 1` is equivalent to `LinearMap.range (euclidLin M) = ⊤`. -/
theorem isRightInvertible_iff_range_eq_top {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    IsRightInvertible M ↔ LinearMap.range (euclidLin M) = ⊤ :=
  (isRightInvertible_iff_surjective_euclidLin M).trans LinearMap.range_eq_top.symm

/-- Right invertibility `M * M.pinv = 1` is equivalent to full row rank `M.rank = d`. -/
theorem isRightInvertible_iff_rank_eq {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    IsRightInvertible M ↔ M.rank = d := by
  rw [isRightInvertible_iff_range_eq_top, rank_eq_finrank_range_euclidLin]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  · rw [h, finrank_top, finrank_euclideanSpace_fin]
  · rw [h, finrank_euclideanSpace_fin]

/-! ### 2. Local Right-Inversion Controller and Diffusive Outer Loop -/

/-- Minimum-norm local right-inversion controller `u_i = H_i(x_i)^\dagger (v_i - a_i(x_i))`
stacked across all agents `i : V`. -/
@[expose] noncomputable def localRightInverseControl {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) : EuclideanSpace ℝ (InputCoord p) :=
  colInput fun i ↦ euclidLin (rd.H i (agentState x i)).pinv (v i - rd.a i (agentState x i))

theorem localRightInverseControl_def {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) :
    localRightInverseControl rd v x =
      colInput fun i ↦
        euclidLin (rd.H i (agentState x i)).pinv (v i - rd.a i (agentState x i)) := rfl

@[simp, grind =] theorem agentInput_localRightInverseControl {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) :
    agentInput (localRightInverseControl rd v x) i =
      euclidLin (rd.H i (agentState x i)).pinv (v i - rd.a i (agentState x i)) := by
  simp [localRightInverseControl]

private lemma norm_sq_eq_pinv_add_sub {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ^ 2 =
      ‖euclidLin M.pinv (euclidLin M u)‖ ^ 2 + ‖u - euclidLin M.pinv (euclidLin M u)‖ ^ 2 := by
  let P : Matrix (Fin m) (Fin m) ℝ := M.pinv * M
  have hP_proj : euclidLin M.pinv (euclidLin M u) = euclidLin P u := by rw [← euclidLin_mul_apply]
  have hP_symm : Pᵀ = P := by
    simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul M).eq
  have hP_idem : P * P = P := by
    calc P * P = (M.pinv * M * M.pinv) * M := by simp [P, Matrix.mul_assoc]
      _ = M.pinv * M := by rw [Matrix.pinv_mul_self_mul_pinv]
  have horth : ⟪euclidLin P u, u - euclidLin P u⟫_ℝ = 0 := by
    rw [inner_euclidLin_left P u (u - euclidLin P u), hP_symm, map_sub, ← euclidLin_mul_apply,
      hP_idem, sub_self, inner_zero_right]
  rw [hP_proj]
  conv_lhs => rw [(add_sub_cancel (euclidLin P u) u).symm]
  rw [norm_add_sq_real, horth]; ring

/-- Minimum-norm optimality of `localRightInverseControl`: for any `u_i` realizing
`a_i(x_i) + H_i(x_i) u_i = v_i`, `‖(localRightInverseControl rd v x)_i‖ ≤ ‖u_i‖`. -/
theorem norm_agentInput_localRightInverseControl_le {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) (ui : EuclideanSpace ℝ (Fin (p i)))
    (hui : rd.a i (agentState x i) + euclidLin (rd.H i (agentState x i)) ui = v i) :
    ‖agentInput (localRightInverseControl rd v x) i‖ ≤ ‖ui‖ := by
  have hproj : agentInput (localRightInverseControl rd v x) i =
      euclidLin (rd.H i (agentState x i)).pinv (euclidLin (rd.H i (agentState x i)) ui) := by
    rw [agentInput_localRightInverseControl, eq_sub_of_add_eq' hui]
  rw [hproj]
  have hpyth := norm_sq_eq_pinv_add_sub (rd.H i (agentState x i)) ui
  have hsq : ‖euclidLin (rd.H i (agentState x i)).pinv
      (euclidLin (rd.H i (agentState x i)) ui)‖ ^ 2 ≤ ‖ui‖ ^ 2 := by
    nlinarith [sq_nonneg ‖ui - euclidLin (rd.H i (agentState x i)).pinv
      (euclidLin (rd.H i (agentState x i)) ui)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniqueness of the minimum-norm right-inverse control: among `u_i` satisfying
`a_i(x_i) + H_i(x_i) u_i = v_i`, `‖(localRightInverseControl rd v x)_i‖ = ‖u_i‖` iff
`(localRightInverseControl rd v x)_i = u_i`. -/
theorem norm_agentInput_localRightInverseControl_eq_iff {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) (i : V) (ui : EuclideanSpace ℝ (Fin (p i)))
    (hui : rd.a i (agentState x i) + euclidLin (rd.H i (agentState x i)) ui = v i) :
    ‖agentInput (localRightInverseControl rd v x) i‖ = ‖ui‖ ↔
      agentInput (localRightInverseControl rd v x) i = ui := by
  refine ⟨fun hnorm ↦ ?_, fun heq ↦ congr_arg norm heq⟩
  have hproj : agentInput (localRightInverseControl rd v x) i =
      euclidLin (rd.H i (agentState x i)).pinv (euclidLin (rd.H i (agentState x i)) ui) := by
    rw [agentInput_localRightInverseControl, eq_sub_of_add_eq' hui]
  have hpyth := norm_sq_eq_pinv_add_sub (rd.H i (agentState x i)) ui
  rw [← hproj, hnorm] at hpyth
  have hzero : ‖ui - agentInput (localRightInverseControl rd v x) i‖ = 0 := by
    nlinarith [sq_nonneg ‖ui - agentInput (localRightInverseControl rd v x) i‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Exact output feedback linearization: when `H_i(x_i)` is right invertible and
`\dot y_i = a_i(x_i) + H_i(x_i) u_i` with `u = localRightInverseControl rd v x`, we obtain
`\dot y_i = v_i`. -/
theorem hasDerivAt_feedbackLinearized {V : Type*} {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d) (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n)) {yi : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {i : V}
    (hH : IsRightInvertible (rd.H i (agentState x i)))
    (hy : HasDerivAt yi (rd.a i (agentState x i) +
      euclidLin (rd.H i (agentState x i))
        (agentInput (localRightInverseControl rd v x) i)) t) :
    HasDerivAt yi (v i) t := by
  have hval : rd.a i (agentState x i) +
      euclidLin (rd.H i (agentState x i))
        (agentInput (localRightInverseControl rd v x) i) = v i := by
    rw [agentInput_localRightInverseControl, hH.euclidLin_mul_pinv, add_sub_cancel]
  rwa [hval] at hy

/-- Directed weighted graph on vertex set `V` with nonnegative edge weights `w i j ≥ 0`
(where `w i j > 0` indicates a directed edge `j → i`). -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Edge weight `w i j ≥ 0` on directed edge `j → i`. -/
  w : V → V → ℝ
  /-- Nonnegativity of all edge weights. -/
  nonneg : ∀ i j : V, 0 ≤ w i j

/-- Directed weighted Laplacian matrix `L ∈ ℝ^{V × V}` associated with weights `w : V → V → ℝ`,
defined as `(Matrix.of w).outLaplacian`. -/
@[expose] def directedLaplacian {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ := (Matrix.of w).outLaplacian

/-- `directedLaplacian w` coincides definitionally with `(Matrix.of w).outLaplacian`. -/
theorem directedLaplacian_eq_outLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) : directedLaplacian w = (Matrix.of w).outLaplacian := rfl

theorem directedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    directedLaplacian w =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, w i k else -w i j := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [directedLaplacian, Matrix.outWeight_def]
  · simp [directedLaplacian, hij]

@[simp, grind =] theorem directedLaplacian_apply_same {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (i : V) :
    directedLaplacian w i i = ∑ k ∈ Finset.univ.erase i, w i k := by
  simp [directedLaplacian, Matrix.outWeight_def]

@[simp, grind =] theorem directedLaplacian_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    directedLaplacian w i j = -w i j := by simp [directedLaplacian, hij]

@[simp, grind =] theorem directedLaplacian_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (z : V → ℝ) (i : V) :
    (directedLaplacian w *ᵥ z) i = ∑ j : V, w i j * (z i - z j) := by
  simpa [directedLaplacian] using (Matrix.of w).outLaplacian_mulVec_apply z i

/-- A directed weighted graph with weights `w : V → V → ℝ` contains a *directed spanning tree*
rooted at some vertex `r : V` if every vertex `i : V` is reachable from `r` along a directed
walk `r = v_0 → v_1 → \dots → v_k = i` with `w(v_{m+1}, v_m) > 0`. -/
@[expose] def HasDirectedSpanningTree {V : Type*} (w : V → V → ℝ) : Prop :=
  ∃ r : V, ∀ i : V, ∃ l : List V,
    l.head? = some r ∧ l.getLast? = some i ∧ l.IsChain (fun a b ↦ 0 < w b a)

theorem hasDirectedSpanningTree_def {V : Type*} (w : V → V → ℝ) :
    HasDirectedSpanningTree w ↔
      ∃ r : V, ∀ i : V, ∃ l : List V,
        l.head? = some r ∧ l.getLast? = some i ∧ l.IsChain (fun a b ↦ 0 < w b a) := Iff.rfl

private lemma reflTransGen_of_isChain {V : Type*} (w : V → V → ℝ) :
    ∀ (l : List V) {a b : V},
      l.head? = some a → l.getLast? = some b → l.IsChain (fun u v ↦ 0 < w v u) →
      Relation.ReflTransGen (Matrix.of w).supportDigraph.reverse.Adj a b
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], a, b, hhead, hlast, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead; subst hlast; exact Relation.ReflTransGen.refl
  | x :: y :: rest, a, b, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    cases hhead
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hchain
    have hadj : (Matrix.of w).supportDigraph.reverse.Adj x y := by
      simpa [Matrix.supportDigraph_adj] using hxy
    exact Relation.ReflTransGen.head hadj (reflTransGen_of_isChain w (y :: rest) rfl hlast hrest)

private lemma exists_isChain_of_reflTransGen {V : Type*} (w : V → V → ℝ) {a b : V}
    (h : Relation.ReflTransGen (Matrix.of w).supportDigraph.reverse.Adj a b) :
    ∃ l : List V, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain (fun u v ↦ 0 < w v u) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], rfl, rfl, List.IsChain.singleton b⟩
  | @head u v huv _ ih =>
    obtain ⟨l, hhead, hlast, hchain⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons v' vs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have huv' : 0 < w v' u := by simpa [Matrix.supportDigraph_adj] using huv
      exact ⟨u :: v' :: vs, rfl, hlast, List.IsChain.cons_cons huv' hchain⟩

/-- Characterization of `HasDirectedSpanningTree w` via reflexive-transitive reachability in
`(Matrix.of w).supportDigraph.reverse` (whose edges `a → b` are given by `0 < w b a`). -/
theorem hasDirectedSpanningTree_iff_exists_root_reflTransGen {V : Type*} (w : V → V → ℝ) :
    HasDirectedSpanningTree w ↔
      ∃ r : V, ∀ i : V, Relation.ReflTransGen (Matrix.of w).supportDigraph.reverse.Adj r i :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun i ↦
      let ⟨l, hh, hl, hc⟩ := hr i; reflTransGen_of_isChain w l hh hl hc⟩,
   fun ⟨r, hr⟩ ↦ ⟨r, fun i ↦ exists_isChain_of_reflTransGen w (hr i)⟩⟩

namespace WeightedDigraph

/-- Adjacency weight matrix `Matrix.of D.w` of `D : WeightedDigraph V`. -/
@[expose] def weightMatrix {V : Type*} (D : WeightedDigraph V) : Matrix V V ℝ := Matrix.of D.w
theorem weightMatrix_def {V : Type*} (D : WeightedDigraph V) :
    D.weightMatrix = Matrix.of D.w := rfl
@[simp, grind =] theorem weightMatrix_apply {V : Type*} (D : WeightedDigraph V) (i j : V) :
    D.weightMatrix i j = D.w i j := rfl
/-- The weight matrix of `D : WeightedDigraph V` satisfies `Matrix.IsNonnegWeightMatrix`. -/
theorem isNonnegWeightMatrix {V : Type*} (D : WeightedDigraph V) :
    D.weightMatrix.IsNonnegWeightMatrix := D.nonneg
/-- Communication support digraph of `D`, with directed edge `j → i` iff `0 < D.w i j`. -/
@[expose] def supportDigraph {V : Type*} (D : WeightedDigraph V) : Digraph V :=
  D.weightMatrix.supportDigraph.reverse
theorem supportDigraph_def {V : Type*} (D : WeightedDigraph V) :
    D.supportDigraph = D.weightMatrix.supportDigraph.reverse := rfl
@[simp, grind =] theorem supportDigraph_adj {V : Type*} (D : WeightedDigraph V) (j i : V) :
    D.supportDigraph.Adj j i ↔ 0 < D.w i j := by
  simp [supportDigraph, weightMatrix, Matrix.supportDigraph_adj]
/-- Directed Laplacian matrix `D.weightMatrix.outLaplacian` of `D : WeightedDigraph V`. -/
@[expose] def laplacian {V : Type*} [Fintype V] [DecidableEq V] (D : WeightedDigraph V) :
    Matrix V V ℝ := directedLaplacian D.w
theorem laplacian_eq_outLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (D : WeightedDigraph V) : D.laplacian = D.weightMatrix.outLaplacian := rfl
/-- Directed spanning tree condition for `D : WeightedDigraph V`. -/
@[expose] def HasDirectedSpanningTree {V : Type*} (D : WeightedDigraph V) : Prop :=
  Papers.arxiv_2603_17129.HasDirectedSpanningTree D.w
theorem hasDirectedSpanningTree_def {V : Type*} (D : WeightedDigraph V) :
    D.HasDirectedSpanningTree ↔
      Papers.arxiv_2603_17129.HasDirectedSpanningTree D.w := Iff.rfl
theorem hasDirectedSpanningTree_iff_exists_root_reflTransGen {V : Type*}
    (D : WeightedDigraph V) :
    D.HasDirectedSpanningTree ↔
      ∃ r : V, ∀ i : V, Relation.ReflTransGen D.supportDigraph.Adj r i :=
  Papers.arxiv_2603_17129.hasDirectedSpanningTree_iff_exists_root_reflTransGen D.w

end WeightedDigraph

/-- Diffusive outer loop `v_i = -\sum_j w_{ij} (y_i - y_j)` for node outputs
`y : V → EuclideanSpace ℝ (Fin d)`. -/
@[expose] def diffusiveOuterLoop {V : Type*} [Fintype V] {d : ℕ} (w : V → V → ℝ)
    (y : V → EuclideanSpace ℝ (Fin d)) (i : V) : EuclideanSpace ℝ (Fin d) :=
  -∑ j : V, w i j • (y i - y j)

theorem diffusiveOuterLoop_def {V : Type*} [Fintype V] {d : ℕ} (w : V → V → ℝ)
    (y : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    diffusiveOuterLoop w y i = -∑ j : V, w i j • (y i - y j) := rfl

@[simp, grind =] theorem diffusiveOuterLoop_apply {V : Type*} [Fintype V] {d : ℕ} (w : V → V → ℝ)
    (y : V → EuclideanSpace ℝ (Fin d)) (i : V) (k : Fin d) :
    diffusiveOuterLoop w y i k = -∑ j : V, w i j * (y i k - y j k) := by
  simp [diffusiveOuterLoop, WithLp.ofLp_sum, Finset.sum_apply]

/-- Stacking `diffusiveOuterLoop w ys` across `V` yields
`-euclidLin (directedLaplacian w ⊗ₖ 1) (colOutput ys)`. -/
theorem colOutput_diffusiveOuterLoop {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (w : V → V → ℝ) (ys : V → EuclideanSpace ℝ (Fin d)) :
    colOutput (diffusiveOuterLoop w ys) =
      -euclidLin (directedLaplacian w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (colOutput ys) := by
  ext ⟨i, k⟩
  simp only [colOutput_apply, diffusiveOuterLoop_apply, PiLp.neg_apply, euclidLin_apply,
    Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  congr 1
  have hinner : ∀ j : V,
      (∑ l : Fin d, directedLaplacian w i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l * ys j l) =
        directedLaplacian w i j * ys j k := fun j ↦ by
    rw [Finset.sum_eq_single k]; · simp
    · intro l _ hlk; simp [hlk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner]
  exact (directedLaplacian_mulVec_apply w (fun j ↦ ys j k) i).symm

/-- Stacked closed-loop output dynamics `\dot y(t) = -euclidLin (directedLaplacian w ⊗ₖ 1) (y t)`
under the diffusive outer loop. -/
theorem hasDerivAt_colOutput_diffusiveOuterLoop {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (w : V → V → ℝ) {y : V → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy : ∀ i : V, HasDerivAt (y i) (diffusiveOuterLoop w (fun j ↦ y j t) i) t) :
    HasDerivAt (fun s ↦ colOutput (fun j ↦ y j s))
      (-euclidLin (directedLaplacian w ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
        (colOutput (fun j ↦ y j t))) t := by
  rw [← colOutput_diffusiveOuterLoop]
  exact hasDerivAt_agentOutput_iff.mpr fun i ↦ hy i

/-! ### 3. Elementary 1D Comparison Proof of Distributed Consensus -/

section ScalarConsensus

private lemma exists_nodup_chain_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α), l.IsChain R →
      ∃ l' : List α, l'.Nodup ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧ l'.IsChain R
  | [], _ => ⟨[], List.nodup_nil, rfl, rfl, List.IsChain.nil⟩
  | x :: xs, hchain => by
    classical
    obtain ⟨xs', hnd', hhead', hlast', hchain'⟩ :=
      exists_nodup_chain_of_isChain xs (List.IsChain.tail hchain)
    by_cases hx : x ∈ xs'
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      have hxs_ne : xs ≠ [] := by
        intro hnil; rw [hnil, List.head?_nil] at hhead'; cases l₁ <;> simp at hhead'
      refine ⟨x :: l₂, hnd'.sublist (List.suffix_append l₁ (x :: l₂)).sublist, rfl, ?_,
        hchain'.suffix (List.suffix_append l₁ (x :: l₂))⟩
      rw [List.getLast?_cons_of_ne_nil hxs_ne, ← hlast',
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    · refine ⟨x :: xs', List.nodup_cons.mpr ⟨hx, hnd'⟩, rfl, ?_, ?_⟩
      · cases xs with
        | nil => cases xs' with | nil => rfl | cons _ _ => simp at hhead'
        | cons y ys =>
          have hxs'_ne : xs' ≠ [] := by
            intro hnil; rw [hnil, List.head?_nil] at hhead'; simp at hhead'
          rw [List.getLast?_cons_of_ne_nil hxs'_ne,
            List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _), hlast']
      · cases xs with
        | nil => cases xs' with | nil => exact List.IsChain.singleton x | cons _ _ => simp at hhead'
        | cons y ys =>
          cases xs' with
          | nil => simp at hhead'
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq] at hhead'; subst hhead'
            exact List.IsChain.cons_cons (List.isChain_cons_cons.mp hchain).1 hchain'

private noncomputable def maxVal {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) :
    ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i t)
private noncomputable def minVal {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) :
    ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ z i t)
private lemma le_maxVal {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) (i : V) :
    z i t ≤ maxVal z t := Finset.le_sup' (fun j ↦ z j t) (Finset.mem_univ i)
private lemma minVal_le {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) (i : V) :
    minVal z t ≤ z i t := Finset.inf'_le (fun j ↦ z j t) (Finset.mem_univ i)
private lemma minVal_le_maxVal {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) :
    minVal z t ≤ maxVal z t := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; exact (minVal_le z t i₀).trans (le_maxVal z t i₀)
private lemma maxVal_neg {V : Type*} [Fintype V] [Nonempty V] (z : V → ℝ → ℝ) (t : ℝ) :
    maxVal (fun i s ↦ -z i s) t = -minVal z t := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (minVal_le z t i)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ z j t)
    have hmin : minVal z t = z i t := hi
    rw [hmin]; exact le_maxVal (fun j s ↦ -z j s) t i
private lemma neg_ode_of_ode {V : Type*} [Fintype V] {w : V → V → ℝ} {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivAt (fun s ↦ -z i s) (-∑ j : V, w i j * (-z i t - -z j t)) t := by
  refine (hode t ht i).neg.congr_deriv ?_
  congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private noncomputable def rateBound {V : Type*} [Fintype V] [Nonempty V] (w : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : V, w i j) + 1
private lemma rateBound_pos {V : Type*} [Fintype V] [Nonempty V] {w : V → V → ℝ}
    (hw : ∀ i j : V, 0 ≤ w i j) : 0 < rateBound w := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have h0 : 0 ≤ ∑ j : V, w i₀ j := Finset.sum_nonneg fun j _ ↦ hw i₀ j
  have hle := Finset.le_sup' (fun i ↦ ∑ j : V, w i j) (Finset.mem_univ i₀)
  unfold rateBound; linarith
private lemma sum_le_rateBound {V : Type*} [Fintype V] [Nonempty V] (w : V → V → ℝ) (i : V) :
    ∑ j : V, w i j ≤ rateBound w := by
  have hle := Finset.le_sup' (fun k ↦ ∑ j : V, w k j) (Finset.mem_univ i)
  unfold rateBound; linarith

private lemma continuousOn_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {D : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ f i t)) D := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun t ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i t)) =
        fun t ↦ max (f a t) (s.sup' hs (fun i ↦ f i t)) := by
      ext t
      refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (max_le ?_ ?_)
      · rcases Finset.mem_cons.mp hi with rfl | his
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun j ↦ f j t) his).trans (le_max_right _ _)
      · exact Finset.le_sup' (fun j ↦ f j t) (Finset.mem_cons_self a s)
      · exact Finset.sup'_le _ _ fun i his ↦
          Finset.le_sup' (fun j ↦ f j t) (Finset.mem_cons_of_mem his)
    rw [heq]; exact h1.sup h2

private lemma hasDerivAt_exp_sub_const {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    (t₀ M₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivAt (fun s ↦ Real.exp (rateBound w * (s - t₀)) * (z i s - M₀))
      (Real.exp (rateBound w * (t - t₀)) *
        ((rateBound w - ∑ j : V, w i j) * (z i t - M₀) +
          ∑ j : V, w i j * (z j t - M₀))) t := by
  have hlin : HasDerivAt (fun s ↦ rateBound w * (s - t₀)) (rateBound w) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (rateBound w)
  refine (hlin.exp.mul ((hode t ht i).sub_const M₀)).congr_deriv ?_
  have hsum : (∑ j : V, w i j * (z i t - z j t)) =
      (∑ j : V, w i j) * (z i t - M₀) - ∑ j : V, w i j * (z j t - M₀) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma maxVal_antitoneOn {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} (hw : ∀ i j : V, 0 ≤ w i j) {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t) :
    AntitoneOn (maxVal z) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  have hcont_M : ContinuousOn (fun t ↦ maxVal z t) (Set.Icc t₁ t₂) :=
    continuousOn_sup' Finset.univ Finset.univ_nonempty fun i _ t ht ↦
      (hode t (ht₁.trans ht.1) i).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨tMax, htMax_mem, htMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht12) hcont_M
  by_contra hlt; push Not at hlt
  have hgt : maxVal z t₁ < maxVal z tMax := hlt.trans_le (htMax ⟨ht12, le_rfl⟩)
  have ht1_lt : t₁ < tMax := lt_of_le_of_ne htMax_mem.1 (by rintro rfl; exact lt_irrefl _ hgt)
  obtain ⟨iMax, _, hiMax_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ z j tMax)
  let Mmax := maxVal z tMax
  let φ : ℝ → ℝ := fun s ↦ Real.exp (rateBound w * (s - t₁)) * (z iMax s - Mmax)
  have hφ_deriv : ∀ s ∈ Set.Icc t₁ tMax,
      HasDerivAt φ (Real.exp (rateBound w * (s - t₁)) *
        ((rateBound w - ∑ j : V, w iMax j) * (z iMax s - Mmax) +
          ∑ j : V, w iMax j * (z j s - Mmax))) s := fun s hs ↦
    hasDerivAt_exp_sub_const hode t₁ Mmax (ht₁.trans hs.1) iMax
  have hφ_anti : AntitoneOn φ (Set.Icc t₁ tMax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ tMax)
      (fun s hs ↦ (hφ_deriv s hs).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc t₁ tMax := interior_subset hs
    have hs_t2 : s ∈ Set.Icc t₁ t₂ := ⟨hs_mem.1, hs_mem.2.trans htMax_mem.2⟩
    rw [(hφ_deriv s hs_mem).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have h1 : (rateBound w - ∑ j : V, w iMax j) * (z iMax s - Mmax) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sum_le_rateBound w iMax))
        (sub_nonpos.mpr ((le_maxVal z s iMax).trans (htMax hs_t2)))
    have h2 : ∑ j : V, w iMax j * (z j s - Mmax) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw iMax j)
        (sub_nonpos.mpr ((le_maxVal z s j).trans (htMax hs_t2)))
    linarith
  have hφ_le := hφ_anti ⟨le_rfl, ht1_lt.le⟩ ⟨ht1_lt.le, le_rfl⟩ ht1_lt.le
  have hφ_tMax : φ tMax = 0 := by dsimp only [φ, Mmax, maxVal]; rw [hiMax_eq, sub_self, mul_zero]
  have hφ_t1 : φ t₁ < 0 := by
    simp only [φ, sub_self, mul_zero, Real.exp_zero, one_mul, sub_neg]
    exact (le_maxVal z t₁ iMax).trans_lt hgt
  linarith

private lemma exp_weighted_comparison {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} (hw : ∀ i j : V, 0 ≤ w i j) {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    {t₀ T M₀ k : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hk : 0 ≤ k) (b : V)
    (hM₀ : ∀ t ∈ Set.Icc t₀ (t₀ + T), z b t ≤ M₀)
    (hsum : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∑ j : V, w b j * (z j t - M₀) ≤ -k) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T),
      z b t ≤ M₀ + (z b t₀ - M₀ - k * (t - t₀)) * Real.exp (-rateBound w * (t - t₀)) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (rateBound w * (s - t₀)) * (z b s - M₀) + k * s
  have hψ_deriv : ∀ s ∈ Set.Icc t₀ (t₀ + T),
      HasDerivAt ψ (Real.exp (rateBound w * (s - t₀)) *
        ((rateBound w - ∑ j : V, w b j) * (z b s - M₀) +
          ∑ j : V, w b j * (z j s - M₀)) + k) s := fun s hs ↦
    (hasDerivAt_exp_sub_const hode t₀ M₀ (ht₀.trans hs.1) b).add
      (by simpa using (hasDerivAt_id s).const_mul k)
  have hψ_anti : AntitoneOn ψ (Set.Icc t₀ (t₀ + T)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ (t₀ + T))
      (fun s hs ↦ (hψ_deriv s hs).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc t₀ (t₀ + T) := interior_subset hs
    rw [(hψ_deriv s hs_mem).deriv]
    have h1 : (rateBound w - ∑ j : V, w b j) * (z b s - M₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sum_le_rateBound w b))
        (sub_nonpos.mpr (hM₀ s hs_mem))
    have hexp_ge : 1 ≤ Real.exp (rateBound w * (s - t₀)) :=
      Real.one_le_exp (mul_nonneg (rateBound_pos hw).le (sub_nonneg.mpr hs_mem.1))
    nlinarith [hsum s hs_mem]
  intro t ht
  have hψ_le := hψ_anti ⟨le_rfl, by linarith⟩ ht ht.1
  have hexp_bound : Real.exp (rateBound w * (t - t₀)) * (z b t - M₀) ≤
      z b t₀ - M₀ - k * (t - t₀) := by
    have hψ_t₀ : ψ t₀ = z b t₀ - M₀ + k * t₀ := by simp [ψ]
    dsimp only [ψ] at hψ_le; linarith
  have hmul_exp := mul_le_mul_of_nonneg_left hexp_bound
    (Real.exp_nonneg (-rateBound w * (t - t₀)))
  have hexp_cancel : Real.exp (-rateBound w * (t - t₀)) *
      (Real.exp (rateBound w * (t - t₀)) * (z b t - M₀)) = z b t - M₀ := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -rateBound w * (t - t₀) + rateBound w * (t - t₀) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul_exp
  linarith [mul_comm (Real.exp (-rateBound w * (t - t₀))) (z b t₀ - M₀ - k * (t - t₀))]

private noncomputable def treeStepFactor {V : Type*} [Fintype V] [Nonempty V]
    (w : V → V → ℝ) : ℝ :=
  let edges : Finset (V × V) := Finset.univ.filter (fun p ↦ 0 < w p.2 p.1)
  let wMin : ℝ := if h : edges.Nonempty then edges.inf' h (fun p ↦ w p.2 p.1) else 1
  min (1 / 2) (min 1 wMin * Real.exp (-rateBound w * (Fintype.card V : ℝ)))

private lemma treeStepFactor_pos {V : Type*} [Fintype V] [Nonempty V] (w : V → V → ℝ) :
    0 < treeStepFactor w := by
  dsimp only [treeStepFactor]
  refine lt_min (by norm_num) (mul_pos ?_ (Real.exp_pos _))
  split_ifs with h
  · refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]; exact fun p hp ↦ (Finset.mem_filter.mp hp).2
  · exact lt_min zero_lt_one zero_lt_one

private lemma treeStepFactor_le_half {V : Type*} [Fintype V] [Nonempty V] (w : V → V → ℝ) :
    treeStepFactor w ≤ 1 / 2 := min_le_left _ _

private lemma treeStepFactor_le_exp {V : Type*} [Fintype V] [Nonempty V] (w : V → V → ℝ) :
    treeStepFactor w ≤ Real.exp (-rateBound w * (Fintype.card V : ℝ)) :=
  (min_le_right _ _).trans (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left _ _))

private lemma treeStepFactor_le_edge {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} {a b : V} (hwba : 0 < w b a) :
    treeStepFactor w ≤ w b a * Real.exp (-rateBound w * (Fintype.card V : ℝ)) := by
  dsimp only [treeStepFactor]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  let edges : Finset (V × V) := Finset.univ.filter (fun p ↦ 0 < w p.2 p.1)
  have hab : (a, b) ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwba⟩
  have hne : edges.Nonempty := ⟨(a, b), hab⟩
  split_ifs with h
  · exact (min_le_right _ _).trans (Finset.inf'_le (fun p ↦ w p.2 p.1) hab)
  · exact absurd hne h

private lemma path_decay {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} (hw : ∀ i j : V, 0 ≤ w i j) {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (r : V) :
    ∀ (l : List V), l.length ≤ Fintype.card V → l.head? = some r →
      l.IsChain (fun a b ↦ 0 < w b a) → ∀ (i : V), l.getLast? = some i →
      ∀ t ∈ Set.Icc (t₀ + ((l.length - 1 : ℕ) : ℝ)) (t₀ + (Fintype.card V : ℝ)),
        z i t ≤ maxVal z t₀ - (maxVal z t₀ - z r t₀) * (treeStepFactor w) ^ l.length
  | [], _, hr, _, _, _, _, _ => by simp at hr
  | [v], _, hr, _, i, hi, t, ht => by
    injection hr with hv1; injection hi with hv2; subst v; subst i
    simp only [List.length_singleton, Nat.sub_self, CharP.cast_eq_zero, add_zero, pow_one] at ht ⊢
    have hM₀ : ∀ s ∈ Set.Icc t₀ (t₀ + (Fintype.card V : ℝ)), ∀ j : V, z j s ≤ maxVal z t₀ :=
      fun s hs j ↦ (le_maxVal z s j).trans (maxVal_antitoneOn hw hode ht₀ (ht₀.trans hs.1) hs.1)
    have hroot := exp_weighted_comparison hw hode ht₀ (Nat.cast_nonneg _) le_rfl r
      (fun s hs ↦ hM₀ s hs r)
      (fun s hs ↦ by
        simpa using Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hw r j) (sub_nonpos.mpr (hM₀ s hs j))) t ht
    have hexp : Real.exp (-rateBound w * (Fintype.card V : ℝ)) ≤
        Real.exp (-rateBound w * (t - t₀)) :=
      Real.exp_le_exp.mpr (by have hc := (rateBound_pos hw).le; nlinarith [ht.2])
    have hα : 0 ≤ maxVal z t₀ - z r t₀ := sub_nonneg.mpr (le_maxVal z t₀ r)
    have hq := treeStepFactor_le_exp w
    simp only [List.getLast_singleton]
    nlinarith
  | a :: b :: rest, hlen, hr, hchain, i, hi, t, ht => by
    obtain ⟨u, hu_last⟩ : ∃ u, (a :: b :: rest).dropLast.getLast? = some u := by
      cases rest with
      | nil => exact ⟨a, rfl⟩
      | cons c cs => exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have hp_len : (a :: b :: rest).dropLast.length ≤ Fintype.card V := by
      simp only [List.length_dropLast, List.length_cons] at hlen ⊢; omega
    have hp_head : (a :: b :: rest).dropLast.head? = some r := by cases rest <;> simpa using hr
    have hwu : 0 < w i u := by
      have hne_drop : (a :: b :: rest).dropLast ≠ [] := by cases rest <;> simp
      have hrel := hchain.rel_getLast_dropLast hne_drop
      have hget_drop : (a :: b :: rest).dropLast.getLast hne_drop = u :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne_drop).symm.trans hu_last)
      have hget_all : (a :: b :: rest).getLast (List.cons_ne_nil _ _) = i :=
        Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)).symm.trans hi)
      rwa [hget_drop, hget_all] at hrel
    have hlen_eq : (a :: b :: rest).length = (a :: b :: rest).dropLast.length + 1 := by
      simp [List.length_dropLast]
    have hlen_pos : 1 ≤ (a :: b :: rest).dropLast.length := by cases rest <;> simp
    let m := (a :: b :: rest).dropLast.length - 1
    have hm_succ : (a :: b :: rest).length - 1 = m + 1 := by dsimp only [m]; omega
    have hm_le : (m : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      have hnat : m + 1 ≤ Fintype.card V := by rw [← hm_succ]; omega
      exact_mod_cast hnat
    have ht₀' : 0 ≤ t₀ + (m : ℝ) := by positivity
    have hT' : 0 ≤ (Fintype.card V : ℝ) - (m : ℝ) := by linarith
    have hM₀ : ∀ s ∈ Set.Icc (t₀ + (m : ℝ)) (t₀ + (m : ℝ) + ((Fintype.card V : ℝ) - (m : ℝ))),
        ∀ j : V, z j s ≤ maxVal z t₀ := fun s hs j ↦ by
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hs1 : t₀ + (m : ℝ) ≤ s := hs.1
      exact (le_maxVal z s j).trans
        (maxVal_antitoneOn hw hode ht₀ (show (0 : ℝ) ≤ s by linarith) (show t₀ ≤ s by linarith))
    let β := (maxVal z t₀ - z r t₀) * (treeStepFactor w) ^ (a :: b :: rest).dropLast.length
    have hβ : 0 ≤ β := mul_nonneg (sub_nonneg.mpr (le_maxVal z t₀ r))
      (pow_nonneg (treeStepFactor_pos w).le _)
    have hu_bound : ∀ s ∈ Set.Icc (t₀ + (m : ℝ))
        (t₀ + (m : ℝ) + ((Fintype.card V : ℝ) - (m : ℝ))), z u s ≤ maxVal z t₀ - β := fun s hs ↦
      path_decay hw hode ht₀ r (a :: b :: rest).dropLast hp_len hp_head hchain.dropLast u hu_last s
        ⟨hs.1, by linarith [hs.2]⟩
    have ht_sub : t ∈ Set.Icc (t₀ + (m : ℝ)) (t₀ + (m : ℝ) + ((Fintype.card V : ℝ) - (m : ℝ))) := by
      rw [hm_succ, Nat.cast_add, Nat.cast_one] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsum_i : ∀ s ∈ Set.Icc (t₀ + (m : ℝ)) (t₀ + (m : ℝ) + ((Fintype.card V : ℝ) - (m : ℝ))),
        ∑ j : V, w i j * (z j s - maxVal z t₀) ≤ -(w i u * β) := by
      intro s hs
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ -(w i j * (z j s - maxVal z t₀)) := fun j _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i j) (sub_nonpos.mpr (hM₀ s hs j)))
      have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ u)
      rw [Finset.sum_neg_distrib] at hsingle
      have hus := hu_bound s hs; nlinarith
    have hedge := exp_weighted_comparison hw hode ht₀' hT' (mul_nonneg hwu.le hβ) i
      (fun s hs ↦ hM₀ s hs i) hsum_i t ht_sub
    have ht_ge1 : 1 ≤ t - (t₀ + (m : ℝ)) := by
      rw [hm_succ, Nat.cast_add, Nat.cast_one] at ht; linarith [ht.1]
    have ht_leN : t - (t₀ + (m : ℝ)) ≤ (Fintype.card V : ℝ) := by linarith [ht.2]
    have hexp_ge : Real.exp (-rateBound w * (Fintype.card V : ℝ)) ≤
        Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) :=
      Real.exp_le_exp.mpr (by have hc := (rateBound_pos hw).le; nlinarith)
    have h1 : treeStepFactor w ≤ w i u * Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) :=
      (treeStepFactor_le_edge hwu).trans (mul_le_mul_of_nonneg_left hexp_ge hwu.le)
    have h2 : w i u * Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) ≤
        w i u * (t - (t₀ + (m : ℝ))) * Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) := by
      have hstep : w i u * 1 ≤ w i u * (t - (t₀ + (m : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_ge1 hwu.le
      simpa using mul_le_mul_of_nonneg_right hstep
        (Real.exp_nonneg (-rateBound w * (t - (t₀ + (m : ℝ)))))
    have hi0 : (z i (t₀ + (m : ℝ)) - maxVal z t₀) *
        Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hM₀ _ ⟨le_rfl, by linarith⟩ i))
        (Real.exp_nonneg _)
    have hprod : treeStepFactor w * β ≤
        w i u * β * (t - (t₀ + (m : ℝ))) * Real.exp (-rateBound w * (t - (t₀ + (m : ℝ)))) := by
      nlinarith [h1.trans h2]
    rw [hlen_eq, pow_succ']; dsimp only [β] at hprod; linarith
termination_by l => l.length
decreasing_by
  simp only [List.length_dropLast, List.length_cons]
  omega

private lemma spread_contraction_step {V : Type*} [Fintype V] [Nonempty V]
    {w : V → V → ℝ} (hw : ∀ i j : V, 0 ≤ w i j) (htree : HasDirectedSpanningTree w)
    {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    maxVal z (t₀ + (Fintype.card V : ℝ)) - minVal z (t₀ + (Fintype.card V : ℝ)) ≤
      (1 - (treeStepFactor w) ^ Fintype.card V) * (maxVal z t₀ - minVal z t₀) := by
  classical
  obtain ⟨r, hr⟩ := htree
  let q := treeStepFactor w
  have h_upper : ∀ {y : V → ℝ → ℝ},
      (∀ t ≥ 0, ∀ i : V, HasDerivAt (y i) (-∑ j : V, w i j * (y i t - y j t)) t) →
      maxVal y (t₀ + (Fintype.card V : ℝ)) ≤
        maxVal y t₀ - (maxVal y t₀ - y r t₀) * q ^ Fintype.card V := by
    intro y hy_ode
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨l₀, hl₀_head, hl₀_last, hl₀_chain⟩ := hr i
    obtain ⟨l, hl_nd, hl_head, hl_last, hl_chain⟩ := exists_nodup_chain_of_isChain l₀ hl₀_chain
    rw [hl₀_head] at hl_head; rw [hl₀_last] at hl_last
    have hl_len : l.length ≤ Fintype.card V := hl_nd.length_le_card
    have ht_mem : t₀ + (Fintype.card V : ℝ) ∈
        Set.Icc (t₀ + ((l.length - 1 : ℕ) : ℝ)) (t₀ + (Fintype.card V : ℝ)) := by
      have hnat : l.length - 1 ≤ Fintype.card V := Nat.sub_le_of_le_add (hl_len.trans (by omega))
      have hcast : ((l.length - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
      exact ⟨by linarith, le_rfl⟩
    have hstep := path_decay hw hy_ode ht₀ r l hl_len hl_head hl_chain i hl_last
      (t₀ + (Fintype.card V : ℝ)) ht_mem
    have hpow : q ^ Fintype.card V ≤ q ^ l.length :=
      pow_le_pow_of_le_one (treeStepFactor_pos w).le
        ((treeStepFactor_le_half w).trans (by norm_num)) hl_len
    have hα : 0 ≤ maxVal y t₀ - y r t₀ := sub_nonneg.mpr (le_maxVal y t₀ r)
    nlinarith
  have h1 := h_upper hode
  have h2 := h_upper fun _ ht i ↦ neg_ode_of_ode hode ht i
  rw [maxVal_neg, maxVal_neg] at h2
  linarith

private lemma scalar_consensus {V : Type*} [Fintype V]
    {w : V → V → ℝ} (hw : ∀ i j : V, 0 ≤ w i j) (htree : HasDirectedSpanningTree w)
    {z : V → ℝ → ℝ}
    (hode : ∀ t ≥ 0, ∀ i : V, HasDerivAt (z i) (-∑ j : V, w i j * (z i t - z j t)) t)
    (i j : V) :
    Filter.Tendsto (fun t ↦ z i t - z j t) Filter.atTop (nhds 0) := by
  have : Nonempty V := by obtain ⟨r, _⟩ := htree; exact ⟨r⟩
  let N : ℕ := Fintype.card V
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ := (treeStepFactor w) ^ N
  have hδ_pos : 0 < δ := pow_pos (treeStepFactor_pos w) N
  have hδ_le1 : δ ≤ 1 := pow_le_one₀ (treeStepFactor_pos w).le
    ((treeStepFactor_le_half w).trans (by norm_num))
  let ρ := 1 - δ
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr hδ_le1
  have hρ_lt1 : ρ < 1 := sub_lt_self 1 hδ_pos
  have hiter : ∀ k : ℕ, maxVal z ((k : ℝ) * (N : ℝ)) - minVal z ((k : ℝ) * (N : ℝ)) ≤
      ρ ^ k * (maxVal z 0 - minVal z 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : 0 ≤ (k : ℝ) * (N : ℝ) := by positivity
      have hcast : (((k + 1 : ℕ) : ℝ)) * (N : ℝ) = (k : ℝ) * (N : ℝ) + (N : ℝ) := by
        push_cast; ring
      rw [hcast, pow_succ', mul_assoc]
      exact (spread_contraction_step hw htree hode hk0).trans
        (mul_le_mul_of_nonneg_left ih hρ_nonneg)
  have h_env : Filter.Tendsto (fun t : ℝ ↦ ρ ^ Nat.floor (t / (N : ℝ)) * (maxVal z 0 - minVal z 0))
      Filter.atTop (nhds 0) := by
    have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * (maxVal z 0 - minVal z 0))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1).mul_const
        (maxVal z 0 - minVal z 0)
    have hfloor : Filter.Tendsto (fun t : ℝ ↦ Nat.floor (t / (N : ℝ)))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]; intro b
      filter_upwards [Filter.eventually_ge_atTop ((b : ℝ) * (N : ℝ))] with t ht
      exact Nat.le_floor ((le_div_iff₀ hN_real_pos).mpr ht)
    exact hpow_lim.comp hfloor
  have h_spread : Filter.Tendsto (fun t ↦ maxVal z t - minVal z t) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_env ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
      exact sub_nonneg.mpr (minVal_le_maxVal z t)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      let k := Nat.floor (t / (N : ℝ))
      have hk_le : (k : ℝ) * (N : ℝ) ≤ t :=
        (le_div_iff₀ hN_real_pos).mp (Nat.floor_le (div_nonneg ht hN_real_pos.le))
      have hk0 : 0 ≤ (k : ℝ) * (N : ℝ) := by positivity
      have hM_le : maxVal z t ≤ maxVal z ((k : ℝ) * (N : ℝ)) :=
        maxVal_antitoneOn hw hode hk0 ht hk_le
      have hm_ge : minVal z ((k : ℝ) * (N : ℝ)) ≤ minVal z t := by
        have hanti := maxVal_antitoneOn hw (fun _ hs a ↦ neg_ode_of_ode hode hs a) hk0 ht hk_le
        rw [maxVal_neg, maxVal_neg] at hanti; linarith
      exact (sub_le_sub hM_le hm_ge).trans (hiter k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_spread.neg) h_spread ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
    have hi := minVal_le z t i; have hj := le_maxVal z t j; linarith
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
    have hi := le_maxVal z t i; have hj := minVal_le z t j; linarith

end ScalarConsensus

/-! ### 4. Distributed Output Consensus under Local Right Inversion -/

/-- Suppose the state trajectory `x` remains in forward-invariant sets `X i` where `H_i(x_i)` is
right invertible, `y_i(t)` satisfies the relative-degree-one output ODE
`\dot y_i(t) = a_i(x_i(t)) + H_i(x_i(t)) u_i(t)` for `t ≥ 0` under the local right-inversion
controller with diffusive outer loop weights `w_{ij} ≥ 0`, and the weighted digraph contains a
directed spanning tree. Then all agent outputs reach consensus:
`\lim_{t \to \infty} (y_i(t) - y_j(t)) = 0` for all `i, j : V`. -/
theorem distributed_outer_loop_consensus {V : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ}
    (rd : RelativeDegreeOneData V n p d)
    (X : ∀ i : V, Set (EuclideanSpace ℝ (Fin (n i))))
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (w : V → V → ℝ)
    (hw : ∀ i j : V, 0 ≤ w i j)
    (htree : HasDirectedSpanningTree w)
    (hinv : ∀ t ≥ 0, ∀ i : V, agentState (x t) i ∈ X i)
    (hright : ∀ i : V, ∀ xi ∈ X i, IsRightInvertible (rd.H i xi))
    (hy : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (y i)
        (rd.a i (agentState (x t) i) +
          euclidLin (rd.H i (agentState (x t) i))
            (agentInput
              (localRightInverseControl rd (diffusiveOuterLoop w (fun j ↦ y j t)) (x t)) i)) t) :
    ∀ i j : V, Filter.Tendsto (fun t ↦ y i t - y j t) Filter.atTop (nhds 0) := by
  have hlin : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (y i) (diffusiveOuterLoop w (fun j ↦ y j t) i) t := fun t ht i ↦
    hasDerivAt_feedbackLinearized rd (diffusiveOuterLoop w (fun j ↦ y j t)) (x t)
      (hright i (agentState (x t) i) (hinv t ht i)) (hy t ht i)
  intro i j
  rw [(PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro m
  have hcoord : ∀ t ≥ 0, ∀ a : V,
      HasDerivAt (fun s ↦ y a s m) (-∑ b : V, w a b * (y a t m - y b t m)) t := by
    intro t ht a
    have hm := (EuclideanSpace.proj m).hasFDerivAt.comp_hasDerivAt t (hlin t ht a)
    refine hm.congr_deriv ?_
    simp [EuclideanSpace.proj, diffusiveOuterLoop_apply]
  exact scalar_consensus hw htree hcoord i j

/-- Corollary of `distributed_outer_loop_consensus` formulated directly for `D : WeightedDigraph V`.
-/
theorem WeightedDigraph.distributed_outer_loop_consensus {V : Type*} [Fintype V]
    {n p : V → ℕ} {d : ℕ}
    (D : WeightedDigraph V)
    (rd : RelativeDegreeOneData V n p d)
    (X : ∀ i : V, Set (EuclideanSpace ℝ (Fin (n i))))
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (y : V → ℝ → EuclideanSpace ℝ (Fin d))
    (htree : D.HasDirectedSpanningTree)
    (hinv : ∀ t ≥ 0, ∀ i : V, agentState (x t) i ∈ X i)
    (hright : ∀ i : V, ∀ xi ∈ X i, IsRightInvertible (rd.H i xi))
    (hy : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (y i)
        (rd.a i (agentState (x t) i) +
          euclidLin (rd.H i (agentState (x t) i))
            (agentInput
              (localRightInverseControl rd (diffusiveOuterLoop D.w (fun j ↦ y j t)) (x t)) i))
        t) :
    ∀ i j : V, Filter.Tendsto (fun t ↦ y i t - y j t) Filter.atTop (nhds 0) :=
  Papers.arxiv_2603_17129.distributed_outer_loop_consensus rd X x y D.w D.nonneg htree hinv
    hright hy

/-- Specialization of `distributed_outer_loop_consensus` to `ControlAffineNetwork`, establishing
asymptotic output agreement `net.ReachesOutputAgreement orient x` on any undirected graph
orientation `orient`. -/
theorem distributed_outer_loop_reachesOutputAgreement {V E : Type*} [Fintype V] [Fintype E]
    {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}
    (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E)
    (X : ∀ i : V, Set (EuclideanSpace ℝ (Fin (n i))))
    (x : ℝ → EuclideanSpace ℝ (StateCoord n))
    (w : V → V → ℝ)
    (hw : ∀ i j : V, 0 ≤ w i j)
    (htree : HasDirectedSpanningTree w)
    (hinv : ∀ t ≥ 0, ∀ i : V, agentState (x t) i ∈ X i)
    (hdiff : ∀ t ≥ 0, net.DifferentiableOutputAt (x t))
    (hright : ∀ i : V, ∀ xi ∈ X i,
      IsRightInvertible (net.agentOutputJacobian i xi * net.inputMat i xi))
    (htraj : net.IsTrajectoryOn x
      (fun t ↦ localRightInverseControl net.rd1Data
        (diffusiveOuterLoop w (fun j ↦ net.outputMap j (agentState (x t) j))) (x t))
      (Set.Ici 0)) :
    net.ReachesOutputAgreement orient x := by
  have hcons := distributed_outer_loop_consensus net.rd1Data X x
    (fun i t ↦ net.outputMap i (agentState (x t) i)) w hw htree hinv
    (fun i xi hxi ↦ hright i xi hxi)
    (fun t ht i ↦ net.hasDerivAt_outputMap_rd1 htraj ht (hdiff t ht) i)
  rw [net.reachesOutputAgreement_iff_edge orient x]
  exact fun e ↦ hcons (orient.tgt e) (orient.src e)

/-! ### 5. Edge-Driven Realization and Admissibility -/

/-- For `rd = net.rd1Data`, whenever `h_i` is differentiable at `x_i` and
`H_i(x_i) = Dh_i(x_i) G_i(x_i)` is right invertible for every `i : V`, the local right-inversion
controller `localRightInverseControl net.rd1Data v x` solves the edge lift equation
`J(x) G(x) u = (B^\top \otimes I_d) \mathrm{col}(v) - J(x) f(x)`. -/
theorem localRightInverseControl_realizes_outer_loop {V E : Type*} [Fintype V]
    {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}
    (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E)
    (v : V → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (StateCoord n))
    (hdiff : net.DifferentiableOutputAt x)
    (hright : ∀ i : V, IsRightInvertible (net.rd1Data.H i (agentState x i))) :
    euclidLin (net.edgeJacobian orient x * net.stackedInputMat x)
        (localRightInverseControl net.rd1Data v x) =
      euclidLin (orient.edgeDisagreementMat d) (colOutput v) -
        euclidLin (net.edgeJacobian orient x) (net.stackedDrift x) := by
  let u := localRightInverseControl net.rd1Data v x
  have hnode : euclidLin (net.stackedOutputJacobian x) (euclidLin (net.stackedInputMat x) u) =
      colOutput v - euclidLin (net.stackedOutputJacobian x) (net.stackedDrift x) := by
    apply ext_agentOutput
    intro i
    rw [net.agentOutput_euclidLin_stackedOutputJacobian, net.agentState_euclidLin_stackedInputMat,
      ← euclidLin_mul_apply]
    change euclidLin (net.rd1Data.H i (agentState x i)) (agentInput u i) = _
    rw [agentInput_localRightInverseControl, (hright i).euclidLin_mul_pinv]
    simp
  calc euclidLin (net.edgeJacobian orient x * net.stackedInputMat x) u
      = euclidLin (net.edgeJacobian orient x) (euclidLin (net.stackedInputMat x) u) := by
          rw [euclidLin_mul_apply]
    _ = euclidLin (orient.edgeDisagreementMat d)
          (euclidLin (net.stackedOutputJacobian x) (euclidLin (net.stackedInputMat x) u)) := by
          rw [net.edgeJacobian_eq_mul orient hdiff, euclidLin_mul_apply]
    _ = euclidLin (orient.edgeDisagreementMat d)
          (colOutput v - euclidLin (net.stackedOutputJacobian x) (net.stackedDrift x)) := by
          rw [hnode]
    _ = euclidLin (orient.edgeDisagreementMat d) (colOutput v) -
          euclidLin (net.edgeJacobian orient x) (net.stackedDrift x) := by
          rw [map_sub, net.edgeJacobian_eq_mul orient hdiff, euclidLin_mul_apply]

/-- If `H_i(x_i) = Dh_i(x_i) G_i(x_i)` is right invertible for every agent `i : V`, then (a)
agent-by-agent transversality `\mathrm{Im}(G_i(x_i)) + \mathrm{Ker}(Dh_i(x_i)) = \mathbb{R}^{n_i}`
holds for every `i : V`, and (b) exact network admissibility
`\mathrm{Im}(J(x) G(x)) = \mathrm{Im}(J(x))` holds at `x`. -/
theorem rd1_rightInvertible_implies_transversality_and_admissibility {V E : Type*} [Fintype V]
    {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}
    (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n))
    (hdiff : net.DifferentiableOutputAt x)
    (hright : ∀ i : V, IsRightInvertible
      (net.agentOutputJacobian i (agentState x i) * net.inputMat i (agentState x i))) :
    (∀ i : V,
      LinearMap.range (euclidLin (net.inputMat i (agentState x i))) ⊔
        LinearMap.ker (euclidLin (net.agentOutputJacobian i (agentState x i))) = ⊤) ∧
    LinearMap.range (euclidLin (net.edgeJacobian orient x * net.stackedInputMat x)) =
      LinearMap.range (euclidLin (net.edgeJacobian orient x)) := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [eq_top_iff]
    intro ξ _
    let Gi := net.inputMat i (agentState x i)
    let Dhi := net.agentOutputJacobian i (agentState x i)
    let ui := euclidLin (Matrix.pinv (R := ℝ) (Dhi * Gi)) (euclidLin Dhi ξ)
    have hsplit : ξ = euclidLin Gi ui + (ξ - euclidLin Gi ui) := (add_sub_cancel _ _).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨ui, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, ← euclidLin_mul_apply, (hright i).euclidLin_mul_pinv, sub_self]
  · refine le_antisymm ?_ ?_
    · rw [euclidLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨ξ, rfl⟩
      let u : EuclideanSpace ℝ (InputCoord p) := colInput fun i ↦
        euclidLin
          (Matrix.pinv (R := ℝ)
            (net.agentOutputJacobian i (agentState x i) * net.inputMat i (agentState x i)))
          (euclidLin (net.agentOutputJacobian i (agentState x i)) (agentState ξ i))
      refine ⟨u, ?_⟩
      have hnode : euclidLin (net.stackedOutputJacobian x) (euclidLin (net.stackedInputMat x) u) =
          euclidLin (net.stackedOutputJacobian x) ξ := by
        apply ext_agentOutput
        intro i
        rw [net.agentOutput_euclidLin_stackedOutputJacobian,
          net.agentState_euclidLin_stackedInputMat, ← euclidLin_mul_apply,
          agentInput_colInput, (hright i).euclidLin_mul_pinv,
          net.agentOutput_euclidLin_stackedOutputJacobian]
      calc euclidLin (net.edgeJacobian orient x * net.stackedInputMat x) u
          = euclidLin (net.edgeJacobian orient x) (euclidLin (net.stackedInputMat x) u) := by
              rw [euclidLin_mul_apply]
        _ = euclidLin (orient.edgeDisagreementMat d)
              (euclidLin (net.stackedOutputJacobian x) (euclidLin (net.stackedInputMat x) u)) := by
              rw [net.edgeJacobian_eq_mul orient hdiff, euclidLin_mul_apply]
        _ = euclidLin (orient.edgeDisagreementMat d)
              (euclidLin (net.stackedOutputJacobian x) ξ) := by
              rw [hnode]
        _ = euclidLin (net.edgeJacobian orient x) ξ := by
              rw [net.edgeJacobian_eq_mul orient hdiff, euclidLin_mul_apply]

section NonVacuityWitness

private def twoAgentDirPathWeights : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
private def twoAgentOrientation : GraphOrientation (⊤ : SimpleGraph (Fin 2)) Unit where
  src _ := 0
  tgt _ := 1
  adj _ := by decide
  bij := ⟨fun _ _ _ ↦ rfl, fun e ↦ ⟨(), by rcases e with ⟨s, hs⟩; revert s hs; decide⟩⟩
private def twoAgentRD1Network : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  drift _ _ := 0
  inputMat _ _ := 1
  outputMap _ xi := xi
private noncomputable def twoAgentWitnessTraj :
    ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)) :=
  fun t ↦ colState fun i : Fin 2 ↦
    if i = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    else WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - Real.exp (-t))
private lemma twoAgentWitness_agentOutputJacobian (i : Fin 2)
    (xi : EuclideanSpace ℝ (Fin 1)) :
    twoAgentRD1Network.agentOutputJacobian i xi = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext k r; fin_cases k; fin_cases r
  change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z) xi (EuclideanSpace.single 0 1) 0 = 1
  simp [fderiv_fun_id]
private lemma twoAgentDirPathWeights_nonneg (i j : Fin 2) : 0 ≤ twoAgentDirPathWeights i j := by
  fin_cases i <;> fin_cases j <;> simp [twoAgentDirPathWeights]
private lemma twoAgentDirPathWeights_hasDirectedSpanningTree :
    HasDirectedSpanningTree twoAgentDirPathWeights := by
  refine ⟨0, fun i ↦ ?_⟩
  rcases i with ⟨_ | _ | _, hi⟩
  · exact ⟨[0], rfl, rfl, List.IsChain.singleton 0⟩
  · refine ⟨[0, 1], rfl, rfl, List.IsChain.cons_cons ?_ (List.IsChain.singleton 1)⟩
    norm_num [twoAgentDirPathWeights]
  · omega
private lemma twoAgentWitnessTraj_isTrajectoryOn :
    twoAgentRD1Network.IsTrajectoryOn twoAgentWitnessTraj
      (fun t ↦ localRightInverseControl twoAgentRD1Network.rd1Data
        (diffusiveOuterLoop twoAgentDirPathWeights
          (fun j ↦ twoAgentRD1Network.outputMap j (agentState (twoAgentWitnessTraj t) j)))
        (twoAgentWitnessTraj t))
      (Set.Ici 0) := by
  rw [twoAgentRD1Network.isTrajectoryOn_iff_agent]
  intro t _ i
  rcases i with ⟨_ | _ | _, hi⟩
  · have hconst : (fun s : ℝ ↦ agentState (twoAgentWitnessTraj s) ⟨0, hi⟩) =
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext s k; fin_cases k; simp [twoAgentWitnessTraj]
    rw [hconst]; refine (hasDerivAt_const t _).congr_deriv ?_
    have hloop0 :
        diffusiveOuterLoop twoAgentDirPathWeights
          (fun j ↦ twoAgentRD1Network.outputMap j (agentState (twoAgentWitnessTraj t) j))
          ⟨0, hi⟩ = 0 := by
      ext m; fin_cases m; simp [diffusiveOuterLoop_apply, twoAgentDirPathWeights]
    ext k; fin_cases k; simp only [agentInput_localRightInverseControl, hloop0]
    simp [twoAgentRD1Network, twoAgentWitnessTraj]
  · let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have hscalar : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_neg t).exp)).congr_deriv (by ring)
    have hcurve : HasDerivAt (fun s : ℝ ↦ agentState (twoAgentWitnessTraj s) ⟨1, hi⟩)
        (Real.exp (-t) • e₁) t := by
      have heq : (fun s : ℝ ↦ agentState (twoAgentWitnessTraj s) ⟨1, hi⟩) =
          fun s ↦ (1 - Real.exp (-s)) • e₁ := by
        ext s k; fin_cases k; simp [e₁, twoAgentWitnessTraj]
      rw [heq]; exact hscalar.smul_const e₁
    refine hcurve.congr_deriv ?_; ext k; fin_cases k
    simp only [agentInput_localRightInverseControl, ControlAffineNetwork.rd1Data_H,
      ControlAffineNetwork.rd1Data_a, twoAgentWitness_agentOutputJacobian]
    simp only [e₁, twoAgentRD1Network, twoAgentWitnessTraj, twoAgentDirPathWeights,
      agentState_colState, diffusiveOuterLoop_apply, euclidLin_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Nat.zero_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  · omega

/-- Non-degenerate joint witness for `distributed_outer_loop_consensus`,
`distributed_outer_loop_reachesOutputAgreement`, and
`rd1_rightInvertible_implies_transversality_and_admissibility` on an asymmetric two-agent
directed path `0 → 1` with distinct initial outputs `y_0(0) = (1) ≠ (0) = y_1(0)` and closed-loop
trajectory `x_0(t) = (1)`, `x_1(t) = (1 - e^{-t})`. -/
theorem distributed_outer_loop_witness :
    ∃ (net : ControlAffineNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) 1)
      (orient : GraphOrientation (⊤ : SimpleGraph (Fin 2)) Unit)
      (X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (x : ℝ → EuclideanSpace ℝ (StateCoord (fun _ : Fin 2 ↦ 1)))
      (w : Fin 2 → Fin 2 → ℝ),
      ¬ (Matrix.of w).IsSymm ∧
      net.outputMap 0 (agentState (x 0) 0) ≠ net.outputMap 1 (agentState (x 0) 1) ∧
      (∀ i j : Fin 2, 0 ≤ w i j) ∧
      HasDirectedSpanningTree w ∧
      (∀ t ≥ 0, ∀ i : Fin 2, agentState (x t) i ∈ X i) ∧
      (∀ t ≥ 0, net.DifferentiableOutputAt (x t)) ∧
      (∀ i : Fin 2, ∀ xi ∈ X i,
        IsRightInvertible (net.agentOutputJacobian i xi * net.inputMat i xi)) ∧
      net.IsTrajectoryOn x
        (fun t ↦ localRightInverseControl net.rd1Data
          (diffusiveOuterLoop w (fun j ↦ net.outputMap j (agentState (x t) j))) (x t))
        (Set.Ici 0) ∧
      (∀ i j : Fin 2,
        Filter.Tendsto
          (fun t ↦ net.outputMap i (agentState (x t) i) - net.outputMap j (agentState (x t) j))
          Filter.atTop (nhds 0)) ∧
      net.ReachesOutputAgreement orient x ∧
      (∀ t ≥ 0,
        (∀ i : Fin 2,
          LinearMap.range (euclidLin (net.inputMat i (agentState (x t) i))) ⊔
            LinearMap.ker (euclidLin (net.agentOutputJacobian i (agentState (x t) i))) = ⊤) ∧
        LinearMap.range (euclidLin (net.edgeJacobian orient (x t) * net.stackedInputMat (x t))) =
          LinearMap.range (euclidLin (net.edgeJacobian orient (x t)))) := by
  have hright : ∀ i : Fin 2, ∀ xi ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      IsRightInvertible
        (twoAgentRD1Network.agentOutputJacobian i xi * twoAgentRD1Network.inputMat i xi) := by
    intro i xi _; rw [twoAgentWitness_agentOutputJacobian]
    simp [twoAgentRD1Network, IsRightInvertible, Matrix.pinv_one]
  refine ⟨twoAgentRD1Network, twoAgentOrientation, fun _ ↦ Set.univ, twoAgentWitnessTraj,
    twoAgentDirPathWeights, ?_, ?_, twoAgentDirPathWeights_nonneg,
    twoAgentDirPathWeights_hasDirectedSpanningTree, fun _ _ _ ↦ trivial,
    fun _ _ _ ↦ differentiableAt_id, hright, twoAgentWitnessTraj_isTrajectoryOn, ?_, ?_, ?_⟩
  · intro hsym; have h10 := congr_fun (congr_fun hsym 1) 0; simp [twoAgentDirPathWeights] at h10
  · intro heq; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [twoAgentRD1Network, twoAgentWitnessTraj] at h0
  · exact distributed_outer_loop_consensus twoAgentRD1Network.rd1Data (fun _ ↦ Set.univ)
      twoAgentWitnessTraj
      (fun i t ↦ twoAgentRD1Network.outputMap i (agentState (twoAgentWitnessTraj t) i))
      twoAgentDirPathWeights twoAgentDirPathWeights_nonneg
      twoAgentDirPathWeights_hasDirectedSpanningTree (fun _ _ _ ↦ trivial)
      (fun i xi hxi ↦ hright i xi hxi)
      (fun t ht i ↦ twoAgentRD1Network.hasDerivAt_outputMap_rd1
        twoAgentWitnessTraj_isTrajectoryOn ht (fun _ ↦ differentiableAt_id) i)
  · exact distributed_outer_loop_reachesOutputAgreement twoAgentRD1Network twoAgentOrientation
      (fun _ ↦ Set.univ) twoAgentWitnessTraj twoAgentDirPathWeights
      twoAgentDirPathWeights_nonneg twoAgentDirPathWeights_hasDirectedSpanningTree
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ differentiableAt_id) hright
      twoAgentWitnessTraj_isTrajectoryOn
  · intro t _
    exact rd1_rightInvertible_implies_transversality_and_admissibility twoAgentRD1Network
      twoAgentOrientation (twoAgentWitnessTraj t) (fun _ ↦ differentiableAt_id)
      fun i ↦ hright i _ trivial

end NonVacuityWitness

end Papers.arxiv_2603_17129
