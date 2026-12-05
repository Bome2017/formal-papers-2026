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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2603_17129.ProblemSetup

import PaperLib.Analysis.Calculus.BanachRank
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Edge-Space Geometry and Minimum-Norm Lift Family

This module formalizes Section III (`\label{sec:edge_geometry_model}`) and Subsection IV-A
(`\label{subsec:lift_family}`) of `main.tex` (`arXiv:2603.17129v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17129.analyticOnNhd_matrix_det`: real-analyticity of matrix determinants
  from entrywise real-analyticity.
* `Papers.arxiv_2603_17129.ControlAffineNetwork.feasibleEdgeSet`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.feasibleEdgeSetOn`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.HasConstantRankNeighborhood`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.edgeTangentSubspace`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.exists_submanifold_chart_feasibleEdgeSetOn`:
  feasible edge sets `Q` and `Q_Ω`, constant-rank neighborhood assumption around `\mathcal{A}`,
  tangent subspace `T_{F(x)} Q_Ω = \mathrm{Im}(J(x))`, and local embedded submanifold slice chart
  for `Q_Ω`.
* `Papers.arxiv_2603_17129.ControlAffineNetwork.edgeOrthProjector`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.desiredEdgeVelocity`: orthogonal projector
  `\Pi(x) = J(x) J(x)^\dagger` onto `\mathrm{Im}(J(x))` and projected edge gradient flow
  `v^\star(F(x)) = -\Pi(x) F(x)`.
* `Papers.arxiv_2603_17129.ControlAffineNetwork.liftMatrix`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.liftRhs`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.IsFeasibleLift`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.modelController`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.liftNullProjector`,
  `Papers.arxiv_2603_17129.ControlAffineNetwork.edgeDrivenControllerFamily`: affine lift system
  `A(x) u = b(x)`, unique minimum-norm model controller `u^\star(x) = A(x)^\dagger b(x)`,
  null-space projector `\mathcal{M}(x) = I - A(x)^\dagger A(x)`, general solution family,
  gain-form specialization, and least-squares optimality when `b(x) \notin \mathrm{Im}(A(x))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.17129v2`):
* `\label{eq:feasible_edge_set}`, `\label{ass:constant_rank}`, `\label{eq:tangent_space_Q}`:
  `ControlAffineNetwork.feasibleEdgeSet`, `ControlAffineNetwork.feasibleEdgeSetOn`,
  `ControlAffineNetwork.HasConstantRankNeighborhood`, `ControlAffineNetwork.edgeTangentSubspace`,
  `ControlAffineNetwork.finrank_edgeTangentSubspace_eq_of_mem`,
  `ControlAffineNetwork.exists_submanifold_chart_feasibleEdgeSetOn`.
* `\label{eq:edge_integrator}`, `\label{eq:edge_gradient_flow}`, `\label{eq:Pi_def}`:
  `ControlAffineNetwork.edgeOrthProjector`, `ControlAffineNetwork.desiredEdgeVelocity`.
* `\label{eq:lift_constraint}`, `\label{eq:min_norm_lift}`, `\label{eq:model_controller_u_star}`,
  `\label{eq:Ax_bx_def}`, `\label{eq:Au_equals_b}`, `\label{eq:general_solution_family}`,
  `\label{rem:gain_form_family}`, `\label{rem:exact_vs_ls}`:
  `ControlAffineNetwork.liftMatrix`, `ControlAffineNetwork.liftRhs`,
  `ControlAffineNetwork.IsFeasibleLift`, `ControlAffineNetwork.modelController`,
  `ControlAffineNetwork.liftNullProjector`, `ControlAffineNetwork.edgeDrivenControllerFamily`,
  `ControlAffineNetwork.norm_modelController_le_of_isFeasibleLift`,
  `ControlAffineNetwork.isFeasibleLift_iff_exists_liftNullProjector`,
  `ControlAffineNetwork.euclidLin_liftMatrix_modelController_of_stackedDrift_eq_zero`,
  `ControlAffineNetwork.norm_euclidLin_liftMatrix_modelController_sub_le`,
  `ControlAffineNetwork.norm_modelController_le_of_eq_euclidLin_liftMatrix`,
  `ControlAffineNetwork.norm_modelController_eq_iff_of_eq_euclidLin_liftMatrix`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17129

open scoped InnerProductSpace Matrix

/-! ### 1. Matrix Orthogonal Projectors and Minor-Rank Helpers -/

section MatrixProjectors

private theorem euclidLin_sub {α β : Type*} [Fintype β] (M N : Matrix α β ℝ) :
    euclidLin (M - N) = euclidLin M - euclidLin N := by ext v i; simp [Matrix.sub_mulVec]

private theorem transpose_mul_pinv {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    (M * M.pinv)ᵀ = M * M.pinv := M.isHermitian_mul_pinv.eq

private theorem mul_pinv_idem {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    (M * M.pinv) * (M * M.pinv) = M * M.pinv := by rw [← Matrix.mul_assoc, M.mul_pinv_mul_self]

private theorem range_euclidLin_mul_pinv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    LinearMap.range (euclidLin (M * M.pinv)) = LinearMap.range (euclidLin M) := by
  ext w; simp only [LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨euclidLin M.pinv y, by rwa [← euclidLin_mul_apply]⟩,
    fun ⟨v, hv⟩ ↦ ⟨w, by rw [← hv, ← euclidLin_mul_apply, M.mul_pinv_mul_self]⟩⟩

private theorem euclidLin_mul_pinv_eq_self_iff {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (w : EuclideanSpace ℝ α) :
    euclidLin (M * M.pinv) w = w ↔ w ∈ LinearMap.range (euclidLin M) :=
  ⟨fun hw ↦ range_euclidLin_mul_pinv M ▸ ⟨w, hw⟩,
   fun ⟨v, hv⟩ ↦ by rw [← hv, ← euclidLin_mul_apply, M.mul_pinv_mul_self]⟩

private theorem inner_euclidLin_mul_pinv_self_sub {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (w : EuclideanSpace ℝ α) :
    ⟪euclidLin (M * M.pinv) w, w - euclidLin (M * M.pinv) w⟫_ℝ = 0 := by
  rw [inner_euclidLin_left, transpose_mul_pinv, map_sub, ← euclidLin_mul_apply, mul_pinv_idem,
    sub_self, inner_zero_right]

private theorem norm_euclidLin_mul_pinv_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (w : EuclideanSpace ℝ α) : ‖euclidLin (M * M.pinv) w‖ ≤ ‖w‖ := by
  have hpyth := norm_add_sq_real (euclidLin (M * M.pinv) w) (w - euclidLin (M * M.pinv) w)
  rw [add_sub_cancel, inner_euclidLin_mul_pinv_self_sub, mul_zero, add_zero] at hpyth
  nlinarith [sq_nonneg ‖w - euclidLin (M * M.pinv) w‖,
    norm_nonneg (euclidLin (M * M.pinv) w), norm_nonneg w]

private theorem inner_self_euclidLin_mul_pinv {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) {z : EuclideanSpace ℝ α} (hz : z ∈ LinearMap.range (euclidLin M)) :
    ⟪z, euclidLin (M * M.pinv) z⟫_ℝ = ‖z‖ ^ 2 := by
  rw [(euclidLin_mul_pinv_eq_self_iff M z).mpr hz, real_inner_self_eq_norm_sq]

private theorem norm_sub_mul_pinv_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (w : EuclideanSpace ℝ α) {y : EuclideanSpace ℝ α}
    (hy : y ∈ LinearMap.range (euclidLin M)) :
    ‖w - euclidLin (M * M.pinv) w‖ ≤ ‖w - y‖ ∧
      (‖w - y‖ = ‖w - euclidLin (M * M.pinv) w‖ ↔ y = euclidLin (M * M.pinv) w) := by
  set p := euclidLin (M * M.pinv) w
  have hp_mem : p ∈ LinearMap.range (euclidLin M) := range_euclidLin_mul_pinv M ▸ ⟨w, rfl⟩
  have horth : ⟪p - y, w - p⟫_ℝ = 0 := by
    calc ⟪p - y, w - p⟫_ℝ
        = ⟪euclidLin (M * M.pinv) (p - y), w - p⟫_ℝ := by
          rw [(euclidLin_mul_pinv_eq_self_iff M (p - y)).mpr (Submodule.sub_mem _ hp_mem hy)]
      _ = ⟪p - y, euclidLin (M * M.pinv) (w - p)⟫_ℝ := by
          rw [inner_euclidLin_left, transpose_mul_pinv]
      _ = 0 := by
          simp only [p, map_sub, ← euclidLin_mul_apply, mul_pinv_idem, sub_self, inner_zero_right]
  have hpyth := norm_add_sq_real (p - y) (w - p)
  rw [show (p - y) + (w - p) = w - y by abel, horth, mul_zero, add_zero] at hpyth
  refine ⟨?_, ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  · nlinarith [sq_nonneg ‖p - y‖, norm_nonneg (w - p), norm_nonneg (w - y)]
  · have h0 : ‖p - y‖ ^ 2 = 0 := by have := congrArg (· ^ 2) heq; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

private theorem transpose_one_sub_pinv_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : (1 - M.pinv * M)ᵀ = 1 - M.pinv * M := by
  rw [Matrix.transpose_sub, Matrix.transpose_one]; simpa using M.isHermitian_pinv_mul.eq

private theorem mul_one_sub_pinv_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : M * (1 - M.pinv * M) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, M.mul_pinv_mul_self, sub_self]

private theorem inner_euclidLin_pinv_null {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (b : EuclideanSpace ℝ α) (w : EuclideanSpace ℝ β) :
    ⟪euclidLin M.pinv b, euclidLin (1 - M.pinv * M) w⟫_ℝ = 0 := by
  rw [inner_euclidLin_left, ← euclidLin_mul_apply]
  have hzero : M.pinvᵀ * (1 - M.pinv * M) = 0 := by
    have htr : ((1 - M.pinv * M) * M.pinv)ᵀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, M.pinv_mul_self_mul_pinv, sub_self, Matrix.transpose_zero]
    rwa [Matrix.transpose_mul, transpose_one_sub_pinv_mul] at htr
  rw [hzero, euclidLin_zero, LinearMap.zero_apply, inner_zero_right]

private theorem exists_linearIndependent_submatrix_cols {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) {r : ℕ} (hr : r ≤ M.rank) :
    ∃ cols : Fin r → β, LinearIndependent ℝ (fun j : Fin r ↦ M.col (cols j)) := by
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ M.col
  have : Finite κ := Finite.of_injective a ha_inj
  let _ := Fintype.ofFinite κ
  have hcard : r ≤ Fintype.card κ := by
    rwa [Matrix.rank_eq_finrank_span_cols, ← ha_span, finrank_span_eq_card ha_li] at hr
  let e : Fin r ↪ κ := (Fin.castLEEmb hcard).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, ha_li.comp e e.injective⟩

private theorem le_rank_iff_exists_submatrix_det_ne_zero {α β : Type*} [Finite α] [Fintype β]
    (M : Matrix α β ℝ) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (rows : Fin r → α) (cols : Fin r → β), (M.submatrix rows cols).det ≠ 0 := by
  let _ := Fintype.ofFinite α
  refine ⟨fun hr ↦ ?_, fun ⟨rows, cols, hdet⟩ ↦ ?_⟩
  · obtain ⟨cols, hcol_li⟩ := exists_linearIndependent_submatrix_cols M hr
    let N : Matrix α (Fin r) ℝ := M.submatrix id cols
    have hN_rank : r ≤ N.rank := by
      rw [← Matrix.rank_transpose]; have hrl : LinearIndependent ℝ Nᵀ.row := hcol_li
      simp [hrl.rank_matrix]
    rw [← Matrix.rank_transpose] at hN_rank
    obtain ⟨rows, hrow_li⟩ := exists_linearIndependent_submatrix_cols Nᵀ hN_rank
    have hrow_li2 : LinearIndependent ℝ (M.submatrix rows cols).row := hrow_li
    refine ⟨rows, cols, fun hdet ↦ ?_⟩
    have hS_rank : (M.submatrix rows cols).rank = r := by simpa using hrow_li2.rank_matrix
    obtain ⟨V, U, e, _, _, hVU⟩ := (M.submatrix rows cols).exists_rank_normal_form
    let k := (M.submatrix rows cols).rank
    have hk0 : Fintype.card (Fin r) - k = 0 := by simp [k, hS_rank]
    have hblk : (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 0 :
        Matrix (Fin k ⊕ Fin (Fintype.card (Fin r) - k))
          (Fin k ⊕ Fin (Fintype.card (Fin r) - k)) ℝ) = 1 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        first | exact Fin.elim0 (hk0 ▸ ‹_›) | simp [Matrix.one_apply]
    rw [hblk, Matrix.submatrix_one_equiv] at hVU
    have hdet1 := congrArg Matrix.det hVU
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  · calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (M.submatrix rows cols).rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M rows cols

/-- Determinant of an entrywise real-analytic square matrix family is real-analytic. -/
theorem analyticOnNhd_matrix_det {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℕ} {M : H → Matrix (Fin r) (Fin r) ℝ} {s : Set H}
    (hM : ∀ i j : Fin r, AnalyticOnNhd ℝ (fun x ↦ M x i j) s) :
    AnalyticOnNhd ℝ (fun x ↦ (M x).det) s := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, M x (σ i) i := by
    funext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦
    analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ hM (σ i) i)

end MatrixProjectors

/-! ### 2. Edge-Space Geometry, Constant-Rank Neighborhood, and Orthogonal Projector -/

namespace ControlAffineNetwork

section EdgeSpaceGeometry

variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Feasible set of edge disagreements `Q := \mathrm{Im}(F) ⊆ ℝ^{m d}`
(`\label{eq:feasible_edge_set}`). -/
noncomputable def feasibleEdgeSet (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) : Set (EuclideanSpace ℝ (EdgeOutCoord E d)) :=
  Set.range (net.edgeMap orient)
theorem feasibleEdgeSet_def (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E) :
    net.feasibleEdgeSet orient = Set.range (net.edgeMap orient) := rfl
@[simp, grind =] theorem mem_feasibleEdgeSet_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (z : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    z ∈ net.feasibleEdgeSet orient ↔ ∃ x, net.edgeMap orient x = z := Iff.rfl

/-- Feasible set of edge disagreements `Q_Ω := F(Ω) ⊆ ℝ^{m d}` restricted to a state region `Ω`. -/
noncomputable def feasibleEdgeSetOn (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    Set (EuclideanSpace ℝ (EdgeOutCoord E d)) :=
  net.edgeMap orient '' Ω
theorem feasibleEdgeSetOn_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.feasibleEdgeSetOn orient Ω = net.edgeMap orient '' Ω := rfl
@[simp, grind =] theorem mem_feasibleEdgeSetOn_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n)))
    (z : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    z ∈ net.feasibleEdgeSetOn orient Ω ↔ ∃ x ∈ Ω, net.edgeMap orient x = z := Iff.rfl
@[simp, grind =] theorem feasibleEdgeSetOn_univ (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) :
    net.feasibleEdgeSetOn orient Set.univ = net.feasibleEdgeSet orient := Set.image_univ
theorem feasibleEdgeSetOn_subset_feasibleEdgeSet (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.feasibleEdgeSetOn orient Ω ⊆ net.feasibleEdgeSet orient :=
  Set.image_subset_range _ _

/-- Constant-rank neighborhood: `Ω` is an open neighborhood of the agreement set
`\mathcal{A} = F^{-1}(0)` on which `\mathrm{rk}(J(x))` is constant. -/
noncomputable def HasConstantRankNeighborhood (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) : Prop :=
  IsOpen Ω ∧ net.agreementManifold orient ⊆ Ω ∧
    ∃ r : ℕ, ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r
theorem hasConstantRankNeighborhood_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.HasConstantRankNeighborhood orient Ω = (IsOpen Ω ∧ net.agreementManifold orient ⊆ Ω ∧
      ∃ r : ℕ, ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r) := rfl
@[simp, grind =] theorem hasConstantRankNeighborhood_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (Ω : Set (EuclideanSpace ℝ (StateCoord n))) :
    net.HasConstantRankNeighborhood orient Ω ↔ IsOpen Ω ∧ net.agreementManifold orient ⊆ Ω ∧
      ∃ r : ℕ, ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r := Iff.rfl

/-- Tangent space `T_{F(x)} Q_Ω = \mathrm{Im}(J(x)) ⊆ ℝ^{m d}` (`\label{eq:tangent_space_Q}`). -/
noncomputable def edgeTangentSubspace (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    Submodule ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) :=
  LinearMap.range (euclidLin (net.edgeJacobian orient x))
theorem edgeTangentSubspace_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeTangentSubspace orient x =
      LinearMap.range (euclidLin (net.edgeJacobian orient x)) := rfl
@[simp, grind =] theorem mem_edgeTangentSubspace_iff (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (w : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    w ∈ net.edgeTangentSubspace orient x ↔
      ∃ v : EuclideanSpace ℝ (StateCoord n), euclidLin (net.edgeJacobian orient x) v = w := Iff.rfl

/-- Dimension of `edgeTangentSubspace net orient x` equals `(net.edgeJacobian orient x).rank`. -/
theorem finrank_edgeTangentSubspace (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    Module.finrank ℝ (net.edgeTangentSubspace orient x) = (net.edgeJacobian orient x).rank :=
  (rank_eq_finrank_range_euclidLin (net.edgeJacobian orient x)).symm

/-- On a constant-rank neighborhood `Ω` of rank `r`, `edgeTangentSubspace` has dimension `r` at
every `x ∈ Ω` (`\label{eq:tangent_space_Q}`). -/
theorem finrank_edgeTangentSubspace_eq_of_mem (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))} {r : ℕ}
    (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r)
    {x : EuclideanSpace ℝ (StateCoord n)} (hx : x ∈ Ω) :
    Module.finrank ℝ (net.edgeTangentSubspace orient x) = r := by
  rw [net.finrank_edgeTangentSubspace orient x, hr x hx]

/-- Under `HasConstantRankNeighborhood net orient Ω`, there exists `r : ℕ` such that
`Module.finrank ℝ (net.edgeTangentSubspace orient x) = r` for all `x ∈ Ω`. -/
theorem exists_finrank_edgeTangentSubspace_eq (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hcr : net.HasConstantRankNeighborhood orient Ω) :
    ∃ r : ℕ, ∀ x ∈ Ω, Module.finrank ℝ (net.edgeTangentSubspace orient x) = r := by
  obtain ⟨_, _, r, hr⟩ := hcr
  exact ⟨r, fun x hx ↦ net.finrank_edgeTangentSubspace_eq_of_mem orient hr hx⟩

/-- Local embedded submanifold slice chart for `Q_Ω = F(Ω)` around `F(x₀)` when `J(x)` has
constant rank `r` on open `Ω`: there exist an open neighborhood `W ⊆ Ω` of `x₀` and a smooth
ambient chart `φ` on `ℝ^{m d}` sending `F(W)` onto a slice `(B_{r}(w₀)) × {0}` tangent to
`T_{F(x₀)} Q_Ω = \mathrm{Im}(J(x₀))` (`\label{eq:tangent_space_Q}`). -/
theorem exists_submanifold_chart_feasibleEdgeSetOn [Fintype E]
    {net : ControlAffineNetwork V n p d} (hnet : net.IsAnalytic)
    (orient : GraphOrientation G E) {Ω : Set (EuclideanSpace ℝ (StateCoord n))}
    (hΩ : IsOpen Ω) {r : ℕ} (hr : ∀ x ∈ Ω, (net.edgeJacobian orient x).rank = r)
    {x₀ : EuclideanSpace ℝ (StateCoord n)} (hx₀ : x₀ ∈ Ω) :
    let F₁ : Submodule ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) :=
      net.edgeTangentSubspace orient x₀
    let F₂ : Submodule ℝ (EuclideanSpace ℝ (EdgeOutCoord E d)) := F₁ᗮ
    ∃ (W : Set (EuclideanSpace ℝ (StateCoord n)))
      (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (EdgeOutCoord E d)) (F₁ × F₂))
      (w₀ : F₁) (r₁ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ Ω ∧
        net.edgeMap orient x₀ ∈ φ.source ∧ Set.MapsTo (net.edgeMap orient) W φ.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ φ.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) φ.symm φ.target ∧
        0 < r₁ ∧
        φ '' (net.edgeMap orient '' W) =
          {q : F₁ × F₂ | q.1 ∈ Metric.ball w₀ r₁ ∧ q.2 = 0} := by
  intro F₁ F₂
  let H := net.edgeMap orient
  have hH_an : AnalyticOnNhd ℝ H Set.univ := hnet.analyticOnNhd_edgeMap orient
  have hH_C : ContDiffOn ℝ (⊤ : WithTop ℕ∞) H Ω :=
    (hH_an.contDiffOn uniqueDiffOn_univ).mono (Set.subset_univ Ω)
  have hfd_eq : ∀ x, fderiv ℝ H x = euclidCLM (net.edgeJacobian orient x) := fun x ↦
    (net.hasFDerivAt_edgeMap_edgeJacobian orient (hnet.differentiableOutputAt x)).fderiv
  let E₂ := LinearMap.ker (fderiv ℝ H x₀).toLinearMap
  let E₁ := E₂ᗮ
  have hE₁cl := Submodule.isClosed_of_finiteDimensional E₁
  have hE₂cl := Submodule.isClosed_of_finiteDimensional E₂
  have hF₁cl := Submodule.isClosed_of_finiteDimensional F₁
  have hF₂cl := Submodule.isClosed_of_finiteDimensional F₂
  have hEcompl : IsCompl E₁ E₂ := (Submodule.isCompl_orthogonal E₂).symm
  have hFcompl : IsCompl F₁ F₂ := Submodule.isCompl_orthogonal F₁
  have hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap := by
    simp [F₁, hfd_eq, edgeTangentSubspace_def]
  let π₁ := Calculus.complProjFst hFcompl hF₁cl hF₂cl
  let T : EuclideanSpace ℝ (StateCoord n) → (E₁ →L[ℝ] F₁) := fun x ↦
    π₁.comp ((fderiv ℝ H x).comp E₁.subtypeL)
  have hT₀_inj : LinearMap.ker (T x₀ : E₁ →ₗ[ℝ] F₁) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hv0 : fderiv ℝ H x₀ (v : _) = 0 := Submodule.disjoint_def.mp hFcompl.disjoint _
      (hF₁rng ▸ LinearMap.mem_range_self _ _)
      ((Calculus.complProjFst_eq_zero_iff_mem_snd hFcompl hF₁cl hF₂cl).mp hv)
    exact Subtype.ext (Submodule.disjoint_def.mp hEcompl.disjoint _ v.2 (LinearMap.mem_ker.mpr hv0))
  have hdim_eq : Module.finrank ℝ E₁ = Module.finrank ℝ F₁ := by
    dsimp only [E₁, E₂]
    rw [hF₁rng]
    have h1 := Submodule.finrank_add_finrank_orthogonal (fderiv ℝ H x₀).toLinearMap.ker
    have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x₀).toLinearMap
    omega
  let e₀ : E₁ ≃L[ℝ] F₁ := ContinuousLinearEquiv.ofBijective (T x₀) hT₀_inj
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim_eq).mp (LinearMap.ker_eq_bot.mp hT₀_inj)))
  have hT_cont : Continuous T :=
    continuous_const.clm_comp ((hH_an.fderiv).continuous.clm_comp continuous_const)
  have hT_bij : ∀ᶠ x in nhds x₀, Function.Bijective (T x) := by
    filter_upwards [hT_cont.continuousAt.preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, rfl⟩)] with x ⟨e, he⟩
    rw [← he]; exact e.bijective
  have hdisj : ∀ᶠ x in nhds x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥ := by
    filter_upwards [hΩ.mem_nhds hx₀, hT_bij] with x hxΩ hbij
    let R := LinearMap.range (fderiv ℝ H x).toLinearMap
    have hdimR : Module.finrank ℝ R = Module.finrank ℝ F₁ := by
      have hrx : Module.finrank ℝ R = r := by
        rw [show R = net.edgeTangentSubspace orient x by simp [R, hfd_eq, edgeTangentSubspace_def]]
        exact net.finrank_edgeTangentSubspace_eq_of_mem orient hr hxΩ
      have hrx₀ : Module.finrank ℝ F₁ = r :=
        net.finrank_edgeTangentSubspace_eq_of_mem orient hr hx₀
      omega
    let res : R →ₗ[ℝ] F₁ := (π₁ : _ →ₗ[ℝ] F₁).comp R.subtype
    have hres_surj : Function.Surjective res := fun w ↦ by
      obtain ⟨v, rfl⟩ := hbij.2 w
      exact ⟨⟨fderiv ℝ H x (v : _), LinearMap.mem_range_self _ _⟩, rfl⟩
    have hres_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimR).mpr hres_surj
    rw [Submodule.eq_bot_iff]; rintro y ⟨hyR, hyF₂⟩
    have h0 : res ⟨y, hyR⟩ = 0 :=
      (Calculus.complProjFst_eq_zero_iff_mem_snd hFcompl hF₁cl hF₂cl).mpr hyF₂
    exact congrArg Subtype.val (hres_inj (h0.trans (map_zero res).symm))
  obtain ⟨ψ, φ, _, hψ_target, hx₀_ψ, -, -, -, -, -, -, -, -, -, hHx₀_φ, hmaps,
    hφ_C, hφ_symm_C, hφHψ, ⟨r₁, hr₁, r₂, hr₂, hψ_source⟩, -⟩ :=
    Calculus.exists_rank_theorem_charts_of_range_disjoint (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
      hΩ hx₀ hH_C hEcompl hE₁cl hE₂cl rfl hFcompl hF₁cl hF₂cl hF₁rng hdisj
  refine ⟨ψ.target, φ, (ψ.symm x₀).1, r₁, ψ.open_target, hx₀_ψ, hψ_target, hHx₀_φ, hmaps,
    hφ_C.of_le le_top, hφ_symm_C.of_le le_top, hr₁, ?_⟩
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    have hp : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have hpx : ψ (ψ.symm x) = x := ψ.right_inv hx
    have hq : φ (H x) = ((ψ.symm x).1, 0) := by
      calc φ (H x) = φ (H (ψ (ψ.symm x))) := by rw [hpx]
        _ = ((ψ.symm x).1, 0) := hφHψ (ψ.symm x) hp
    rw [hq]
    exact ⟨(hψ_source ▸ hp).1, rfl⟩
  · rintro ⟨hq1, hq2⟩
    let p : F₁ × E₂ := (q.1, (ψ.symm x₀).2)
    have hp : p ∈ ψ.source := by
      rw [hψ_source]
      exact ⟨hq1, Metric.mem_ball_self hr₂⟩
    refine ⟨H (ψ p), ⟨ψ p, ψ.map_source hp, rfl⟩, ?_⟩
    rw [hφHψ p hp]
    exact Prod.ext rfl hq2.symm

/-- Orthogonal projector `\Pi(x) := J(x) J(x)^\dagger` onto `\mathrm{Im}(J(x))`
(`\label{eq:Pi_def}`). -/
noncomputable def edgeOrthProjector [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (EdgeOutCoord E d) (EdgeOutCoord E d) ℝ :=
  net.edgeJacobian orient x * (net.edgeJacobian orient x).pinv
theorem edgeOrthProjector_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeOrthProjector orient x =
      net.edgeJacobian orient x * (net.edgeJacobian orient x).pinv := rfl
theorem transpose_edgeOrthProjector [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    (net.edgeOrthProjector orient x)ᵀ = net.edgeOrthProjector orient x := transpose_mul_pinv _
theorem isSymm_edgeOrthProjector [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    (net.edgeOrthProjector orient x).IsSymm := net.transpose_edgeOrthProjector orient x
theorem edgeOrthProjector_mul_self [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeOrthProjector orient x * net.edgeOrthProjector orient x =
      net.edgeOrthProjector orient x := mul_pinv_idem _
theorem range_euclidLin_edgeOrthProjector [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    LinearMap.range (euclidLin (net.edgeOrthProjector orient x)) =
      net.edgeTangentSubspace orient x := range_euclidLin_mul_pinv _
theorem euclidLin_edgeOrthProjector_eq_self_iff [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (w : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    euclidLin (net.edgeOrthProjector orient x) w = w ↔ w ∈ net.edgeTangentSubspace orient x :=
  euclidLin_mul_pinv_eq_self_iff _ w
theorem norm_euclidLin_edgeOrthProjector_le [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (w : EuclideanSpace ℝ (EdgeOutCoord E d)) :
    ‖euclidLin (net.edgeOrthProjector orient x) w‖ ≤ ‖w‖ := norm_euclidLin_mul_pinv_le _ w
theorem inner_self_euclidLin_edgeOrthProjector [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    {z : EuclideanSpace ℝ (EdgeOutCoord E d)} (hz : z ∈ net.edgeTangentSubspace orient x) :
    ⟪z, euclidLin (net.edgeOrthProjector orient x) z⟫_ℝ = ‖z‖ ^ 2 :=
      inner_self_euclidLin_mul_pinv _ hz

/-- Projected Riemannian edge gradient flow `v^\star(F(x)) := -\Pi(x) F(x)`
(`\label{eq:edge_gradient_flow}`). -/
noncomputable def desiredEdgeVelocity [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (EdgeOutCoord E d) :=
  -euclidLin (net.edgeOrthProjector orient x) (net.edgeMap orient x)
theorem desiredEdgeVelocity_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.desiredEdgeVelocity orient x =
      -euclidLin (net.edgeOrthProjector orient x) (net.edgeMap orient x) := rfl
theorem desiredEdgeVelocity_mem_edgeTangentSubspace [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.desiredEdgeVelocity orient x ∈ net.edgeTangentSubspace orient x := by
  rw [desiredEdgeVelocity_def]; refine Submodule.neg_mem _ ?_
  rw [← net.range_euclidLin_edgeOrthProjector orient x]; exact ⟨net.edgeMap orient x, rfl⟩

end EdgeSpaceGeometry

/-! ### 3. Minimum-Norm Model Controller, Lift Family, and Least-Squares Projection -/

section LiftFamily

variable {V E : Type*} [Fintype V] {n p : V → ℕ} {d : ℕ} {G : SimpleGraph V}

/-- Controlled edge-channel matrix `A(x) := J(x) G(x) ∈ ℝ^{m d × \sum_i p_i}`
(`\label{eq:Ax_bx_def}`). -/
noncomputable def liftMatrix (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (EdgeOutCoord E d) (InputCoord p) ℝ :=
  net.edgeJacobian orient x * net.stackedInputMat x
theorem liftMatrix_def (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.liftMatrix orient x = net.edgeJacobian orient x * net.stackedInputMat x := rfl

/-- Desired drift-compensated edge velocity `b(x) := v^\star(F(x)) - J(x) f(x) ∈ ℝ^{m d}`
(`\label{eq:Ax_bx_def}`). -/
noncomputable def liftRhs [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (EdgeOutCoord E d) :=
  net.desiredEdgeVelocity orient x - euclidLin (net.edgeJacobian orient x) (net.stackedDrift x)
theorem liftRhs_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.liftRhs orient x = net.desiredEdgeVelocity orient x -
      euclidLin (net.edgeJacobian orient x) (net.stackedDrift x) := rfl

/-- Instantaneous lift feasibility predicate `A(x) u = b(x)`
(`\label{eq:lift_constraint}`, `\label{eq:Au_equals_b}`). -/
def IsFeasibleLift [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (u : EuclideanSpace ℝ (InputCoord p)) : Prop :=
  euclidLin (net.liftMatrix orient x) u = net.liftRhs orient x
theorem isFeasibleLift_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (u : EuclideanSpace ℝ (InputCoord p)) :
    net.IsFeasibleLift orient x u =
      (euclidLin (net.liftMatrix orient x) u = net.liftRhs orient x) := rfl
@[simp, grind =] theorem isFeasibleLift_iff [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (u : EuclideanSpace ℝ (InputCoord p)) :
    net.IsFeasibleLift orient x u ↔
      euclidLin (net.liftMatrix orient x) u = net.liftRhs orient x := Iff.rfl
theorem isFeasibleLift_iff_add_eq [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (u : EuclideanSpace ℝ (InputCoord p)) :
    net.IsFeasibleLift orient x u ↔
      euclidLin (net.edgeJacobian orient x) (net.stackedDrift x) +
        euclidLin (net.liftMatrix orient x) u = net.desiredEdgeVelocity orient x := by
  rw [isFeasibleLift_iff, liftRhs_def, eq_sub_iff_add_eq']

/-- Minimum-norm model controller `u^\star(x) := A(x)^\dagger b(x)`
(`\label{eq:min_norm_lift}`, `\label{eq:model_controller_u_star}`). -/
noncomputable def modelController [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (InputCoord p) :=
  euclidLin (net.liftMatrix orient x).pinv (net.liftRhs orient x)
theorem modelController_def [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.modelController orient x =
      euclidLin (net.liftMatrix orient x).pinv (net.liftRhs orient x) := rfl

/-- Orthogonal projector `\mathcal{M}(x) := I - A(x)^\dagger A(x)` onto `\mathrm{Ker}(A(x))`
(`\label{eq:general_solution_family}`). -/
noncomputable def liftNullProjector [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    Matrix (InputCoord p) (InputCoord p) ℝ :=
  1 - (net.liftMatrix orient x).pinv * net.liftMatrix orient x
theorem liftNullProjector_def [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.liftNullProjector orient x =
      1 - (net.liftMatrix orient x).pinv * net.liftMatrix orient x := rfl
theorem isSymm_liftNullProjector [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    (net.liftNullProjector orient x).IsSymm := transpose_one_sub_pinv_mul _
theorem liftMatrix_mul_liftNullProjector [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.liftMatrix orient x * net.liftNullProjector orient x = 0 := mul_one_sub_pinv_mul _

theorem range_euclidLin_liftNullProjector [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) :
    LinearMap.range (euclidLin (net.liftNullProjector orient x)) =
      LinearMap.ker (euclidLin (net.liftMatrix orient x)) := by
  ext u
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hu ↦ ⟨u, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    rw [← euclidLin_mul_apply, net.liftMatrix_mul_liftNullProjector, euclidLin_zero,
      LinearMap.zero_apply]
  · rw [liftNullProjector_def, euclidLin_sub, euclidLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, euclidLin_mul_apply, hu, map_zero, sub_zero]

/-- Edge-driven controller family `u(x) = u^\star(x) + \mathcal{M}(x) w(x)`
(`\label{eq:general_solution_family}`). -/
noncomputable def edgeDrivenControllerFamily [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (w : EuclideanSpace ℝ (StateCoord n) → EuclideanSpace ℝ (InputCoord p))
    (x : EuclideanSpace ℝ (StateCoord n)) :
    EuclideanSpace ℝ (InputCoord p) :=
  net.modelController orient x + euclidLin (net.liftNullProjector orient x) (w x)

theorem edgeDrivenControllerFamily_def [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (w : EuclideanSpace ℝ (StateCoord n) → EuclideanSpace ℝ (InputCoord p))
    (x : EuclideanSpace ℝ (StateCoord n)) :
    net.edgeDrivenControllerFamily orient w x =
      net.modelController orient x + euclidLin (net.liftNullProjector orient x) (w x) := rfl

theorem isFeasibleLift_iff_mem_range [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    (∃ u, net.IsFeasibleLift orient x u) ↔
      net.liftRhs orient x ∈ LinearMap.range (euclidLin (net.liftMatrix orient x)) := Iff.rfl

theorem isFeasibleLift_modelController_iff [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    net.IsFeasibleLift orient x (net.modelController orient x) ↔
      net.liftRhs orient x ∈ LinearMap.range (euclidLin (net.liftMatrix orient x)) := by
  refine ⟨fun h ↦ ⟨net.modelController orient x, h⟩, ?_⟩
  rintro ⟨u, hu⟩
  rw [isFeasibleLift_iff, modelController_def, ← hu, ← euclidLin_mul_apply,
    ← euclidLin_mul_apply, (net.liftMatrix orient x).mul_pinv_mul_self]

theorem isFeasibleLift_modelController_of_mem_range [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)}
    (hb : net.liftRhs orient x ∈ LinearMap.range (euclidLin (net.liftMatrix orient x))) :
    net.IsFeasibleLift orient x (net.modelController orient x) :=
  (net.isFeasibleLift_modelController_iff orient x).mpr hb

private theorem norm_sq_eq_of_isFeasibleLift [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : net.IsFeasibleLift orient x u) :
    u = net.modelController orient x + euclidLin (net.liftNullProjector orient x) u ∧
      ‖u‖ ^ 2 = ‖net.modelController orient x‖ ^ 2 +
        ‖euclidLin (net.liftNullProjector orient x) u‖ ^ 2 := by
  have hsplit : u = net.modelController orient x +
      euclidLin (net.liftNullProjector orient x) u := by
    rw [modelController_def, ← hu, liftNullProjector_def, euclidLin_sub, euclidLin_one,
      LinearMap.sub_apply, LinearMap.id_apply, euclidLin_mul_apply, add_sub_cancel]
  have hpyth := norm_add_sq_real (net.modelController orient x)
    (euclidLin (net.liftNullProjector orient x) u)
  rw [← hsplit, modelController_def, liftNullProjector_def, inner_euclidLin_pinv_null,
    mul_zero, add_zero] at hpyth
  exact ⟨hsplit, hpyth⟩

/-- When `b(x) ∈ \mathrm{Im}(A(x))`, `u^\star(x)` has minimum Euclidean norm among all feasible
lifts (`\label{eq:min_norm_lift}`). -/
theorem norm_modelController_le_of_isFeasibleLift [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : net.IsFeasibleLift orient x u) :
    ‖net.modelController orient x‖ ≤ ‖u‖ := by
  classical
  have hpyth := (net.norm_sq_eq_of_isFeasibleLift orient hu).2
  nlinarith [sq_nonneg ‖euclidLin (net.liftNullProjector orient x) u‖,
    norm_nonneg (net.modelController orient x), norm_nonneg u]

/-- Uniqueness of the minimum-norm lift: among feasible lifts, `‖u‖ = ‖u^\star(x)‖` if and only
if `u = u^\star(x)` (`\label{eq:min_norm_lift}`). -/
theorem norm_modelController_eq_iff_of_isFeasibleLift [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : net.IsFeasibleLift orient x u) :
    ‖u‖ = ‖net.modelController orient x‖ ↔ u = net.modelController orient x := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg norm h⟩
  obtain ⟨hsplit, hpyth⟩ := net.norm_sq_eq_of_isFeasibleLift orient hu
  have hsq : ‖u‖ ^ 2 = ‖net.modelController orient x‖ ^ 2 := congrArg (· ^ 2) heq
  have hnull0 : euclidLin (net.liftNullProjector orient x) u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [hsplit, hnull0, add_zero]

/-- Affine parametrization of all feasible lifts (`\label{eq:general_solution_family}`). -/
theorem isFeasibleLift_iff_exists_liftNullProjector [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)}
    (hb : net.liftRhs orient x ∈ LinearMap.range (euclidLin (net.liftMatrix orient x)))
    (u : EuclideanSpace ℝ (InputCoord p)) :
    net.IsFeasibleLift orient x u ↔
      ∃ w : EuclideanSpace ℝ (InputCoord p),
        u = net.modelController orient x + euclidLin (net.liftNullProjector orient x) w := by
  have hstar := net.isFeasibleLift_modelController_of_mem_range orient hb
  refine ⟨fun hu ↦ ⟨u, (net.norm_sq_eq_of_isFeasibleLift orient hu).1⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [isFeasibleLift_iff, map_add, hstar, ← euclidLin_mul_apply,
    net.liftMatrix_mul_liftNullProjector, euclidLin_zero, LinearMap.zero_apply, add_zero]

theorem isFeasibleLift_edgeDrivenControllerFamily [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (w : EuclideanSpace ℝ (StateCoord n) → EuclideanSpace ℝ (InputCoord p))
    {x : EuclideanSpace ℝ (StateCoord n)}
    (hb : net.liftRhs orient x ∈ LinearMap.range (euclidLin (net.liftMatrix orient x))) :
    net.IsFeasibleLift orient x (net.edgeDrivenControllerFamily orient w x) :=
  (net.isFeasibleLift_iff_exists_liftNullProjector orient hb _).mpr ⟨w x, rfl⟩

/-- When `f(x) = 0`, `b(x) = v^\star(F(x))`. -/
theorem liftRhs_of_stackedDrift_eq_zero [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : EuclideanSpace ℝ (StateCoord n)}
    (hdrift : net.stackedDrift x = 0) :
    net.liftRhs orient x = net.desiredEdgeVelocity orient x := by
  rw [liftRhs_def, hdrift, map_zero, sub_zero]

/-- Gain-form feedback `u = -\nu F(x)` produces edge input action `-A(x) \nu F(x)`. -/
theorem euclidLin_liftMatrix_neg_gain [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n))
    (ν : Matrix (InputCoord p) (EdgeOutCoord E d) ℝ) :
    euclidLin (net.liftMatrix orient x) (-euclidLin ν (net.edgeMap orient x)) =
      -euclidLin (net.liftMatrix orient x * ν) (net.edgeMap orient x) := by
  rw [map_neg, euclidLin_mul_apply]

/-- Along a drift-free trajectory under gain-form feedback `u(t) = -\nu(x(t)) F(x(t))`,
`\dot z(t) = -A(x(t)) \nu(x(t)) z(t)`. -/
theorem hasDerivAt_edgeMap_gain_trajectory [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E)
    (ν : EuclideanSpace ℝ (StateCoord n) → Matrix (InputCoord p) (EdgeOutCoord E d) ℝ)
    {x : ℝ → EuclideanSpace ℝ (StateCoord n)} {S : Set ℝ}
    (htraj : net.IsTrajectoryOn x (fun t ↦ -euclidLin (ν (x t)) (net.edgeMap orient (x t))) S)
    {t : ℝ} (ht : t ∈ S) (hdiff : net.DifferentiableOutputAt (x t))
    (hdrift : net.stackedDrift (x t) = 0) :
    HasDerivAt (fun s ↦ net.edgeMap orient (x s))
      (-euclidLin (net.liftMatrix orient (x t) * ν (x t)) (net.edgeMap orient (x t))) t := by
  have h := net.hasDerivAt_edgeMap_trajectory orient htraj ht hdiff
  rwa [hdrift, map_zero, zero_add, ← liftMatrix_def,
    net.euclidLin_liftMatrix_neg_gain orient (x t) (ν (x t))] at h

/-- When `f(x) = 0`, the gain matrix `\nu(x) = A(x)^\dagger \Pi(x)` recovers `u^\star(x)`. -/
theorem neg_euclidLin_gain_eq_modelController [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) {x : EuclideanSpace ℝ (StateCoord n)}
    (hdrift : net.stackedDrift x = 0) :
    -euclidLin ((net.liftMatrix orient x).pinv * net.edgeOrthProjector orient x)
        (net.edgeMap orient x) = net.modelController orient x := by
  rw [euclidLin_mul_apply, ← map_neg, ← desiredEdgeVelocity_def,
    ← net.liftRhs_of_stackedDrift_eq_zero orient hdrift, modelController_def]

/-- For any state `x`, `A(x) u^\star(x)` equals the orthogonal projection
`A(x) A(x)^\dagger b(x)` of `b(x)` onto `\mathrm{Im}(A(x))`. -/
theorem euclidLin_liftMatrix_modelController [Fintype E] (net : ControlAffineNetwork V n p d)
    (orient : GraphOrientation G E) (x : EuclideanSpace ℝ (StateCoord n)) :
    euclidLin (net.liftMatrix orient x) (net.modelController orient x) =
      euclidLin (net.liftMatrix orient x * (net.liftMatrix orient x).pinv)
        (net.liftRhs orient x) := by
  rw [modelController_def, ← euclidLin_mul_apply]

/-- When `f(x) = 0`, `A(x) u^\star(x)` equals `A(x) A(x)^\dagger v^\star(F(x))`. -/
theorem euclidLin_liftMatrix_modelController_of_stackedDrift_eq_zero [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} (hdrift : net.stackedDrift x = 0) :
    euclidLin (net.liftMatrix orient x) (net.modelController orient x) =
      euclidLin (net.liftMatrix orient x * (net.liftMatrix orient x).pinv)
        (net.desiredEdgeVelocity orient x) := by
  rw [net.euclidLin_liftMatrix_modelController orient x,
    net.liftRhs_of_stackedDrift_eq_zero orient hdrift]

/-- For ANY state `x` (even when `b(x) \notin \mathrm{Im}(A(x))`), `u^\star(x)` minimizes
`‖A(x) u - b(x)‖` over all `u`. -/
theorem norm_euclidLin_liftMatrix_modelController_sub_le [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) (u : EuclideanSpace ℝ (InputCoord p)) :
    ‖euclidLin (net.liftMatrix orient x) (net.modelController orient x) - net.liftRhs orient x‖ ≤
      ‖euclidLin (net.liftMatrix orient x) u - net.liftRhs orient x‖ := by
  rw [net.euclidLin_liftMatrix_modelController orient x, norm_sub_rev, norm_sub_rev (euclidLin _ u)]
  exact (norm_sub_mul_pinv_le (net.liftMatrix orient x) (net.liftRhs orient x) ⟨u, rfl⟩).1

/-- Control `u` achieves the least-squares residual minimum if and only if
`A(x) u = A(x) u^\star(x)`. -/
theorem norm_euclidLin_liftMatrix_sub_eq_iff [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    (x : EuclideanSpace ℝ (StateCoord n)) (u : EuclideanSpace ℝ (InputCoord p)) :
    ‖euclidLin (net.liftMatrix orient x) u - net.liftRhs orient x‖ =
        ‖euclidLin (net.liftMatrix orient x) (net.modelController orient x) -
          net.liftRhs orient x‖ ↔
      euclidLin (net.liftMatrix orient x) u =
        euclidLin (net.liftMatrix orient x) (net.modelController orient x) := by
  rw [net.euclidLin_liftMatrix_modelController orient x, norm_sub_rev (euclidLin _ u),
    norm_sub_rev (euclidLin _ (net.liftRhs orient x))]
  exact (norm_sub_mul_pinv_le (net.liftMatrix orient x) (net.liftRhs orient x) ⟨u, rfl⟩).2

private theorem norm_sq_eq_of_eq_euclidLin_liftMatrix [DecidableEq V] [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : euclidLin (net.liftMatrix orient x) u =
      euclidLin (net.liftMatrix orient x) (net.modelController orient x)) :
    u = net.modelController orient x + euclidLin (net.liftNullProjector orient x) u ∧
      ‖u‖ ^ 2 = ‖net.modelController orient x‖ ^ 2 +
        ‖euclidLin (net.liftNullProjector orient x) u‖ ^ 2 := by
  have hproj : euclidLin ((net.liftMatrix orient x).pinv * net.liftMatrix orient x) u =
      net.modelController orient x := by
    rw [euclidLin_mul_apply, hu, modelController_def,
      ← euclidLin_mul_apply (net.liftMatrix orient x).pinv,
      ← euclidLin_mul_apply ((net.liftMatrix orient x).pinv * net.liftMatrix orient x),
      (net.liftMatrix orient x).pinv_mul_self_mul_pinv]
  have hsplit : u = net.modelController orient x +
      euclidLin (net.liftNullProjector orient x) u := by
    rw [liftNullProjector_def, euclidLin_sub, euclidLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, hproj, add_sub_cancel]
  have hpyth := norm_add_sq_real (net.modelController orient x)
    (euclidLin (net.liftNullProjector orient x) u)
  rw [← hsplit, modelController_def, liftNullProjector_def, inner_euclidLin_pinv_null,
    mul_zero, add_zero] at hpyth
  exact ⟨hsplit, hpyth⟩

/-- For any state `x` and any least-squares minimizer `u` satisfying `A(x) u = A(x) u^\star(x)`,
`u^\star(x)` has minimum Euclidean norm (`\label{rem:exact_vs_ls}`). -/
theorem norm_modelController_le_of_eq_euclidLin_liftMatrix [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : euclidLin (net.liftMatrix orient x) u =
      euclidLin (net.liftMatrix orient x) (net.modelController orient x)) :
    ‖net.modelController orient x‖ ≤ ‖u‖ := by
  classical
  have hpyth := (net.norm_sq_eq_of_eq_euclidLin_liftMatrix orient hu).2
  nlinarith [sq_nonneg ‖euclidLin (net.liftNullProjector orient x) u‖,
    norm_nonneg (net.modelController orient x), norm_nonneg u]

/-- Uniqueness of the minimum-norm least-squares controller: among controls satisfying
`A(x) u = A(x) u^\star(x)`, `‖u‖ = ‖u^\star(x)‖` if and only if `u = u^\star(x)`
(`\label{rem:exact_vs_ls}`). -/
theorem norm_modelController_eq_iff_of_eq_euclidLin_liftMatrix [Fintype E]
    (net : ControlAffineNetwork V n p d) (orient : GraphOrientation G E)
    {x : EuclideanSpace ℝ (StateCoord n)} {u : EuclideanSpace ℝ (InputCoord p)}
    (hu : euclidLin (net.liftMatrix orient x) u =
      euclidLin (net.liftMatrix orient x) (net.modelController orient x)) :
    ‖u‖ = ‖net.modelController orient x‖ ↔ u = net.modelController orient x := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg norm h⟩
  obtain ⟨hsplit, hpyth⟩ := net.norm_sq_eq_of_eq_euclidLin_liftMatrix orient hu
  have hsq : ‖u‖ ^ 2 = ‖net.modelController orient x‖ ^ 2 := congrArg (· ^ 2) heq
  have hnull0 : euclidLin (net.liftNullProjector orient x) u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  rw [hsplit, hnull0, add_zero]

end LiftFamily

end ControlAffineNetwork
end Papers.arxiv_2603_17129
