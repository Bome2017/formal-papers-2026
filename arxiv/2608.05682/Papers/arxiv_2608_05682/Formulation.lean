module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Discretized CDFT Formulation, Subspace Splitting, and KKT Conditions

Formalization in Lean 4 under standard Lean axioms of the discretized constrained density functional
theory (CDFT) optimization problem, its quadratic penalty formulation, its subspace-splitting
reformulation, and its exact and $\varepsilon$-approximate Karush–Kuhn–Tucker (KKT) stationarity
conditions and residuals from `arXiv:2608.05682`.

## Main declarations

- **Symmetric projector & calculus**: `symmProjector`, `symmProjectorDerivCLM`,
  `continuous_symmProjector`, `hasStrictFDerivAt_symmProjector`, `hasGradientAt_comp_symmProjector`.
- **CDFT problem, penalty & subspace splitting**: `IsCDFTFeasible`, `cdftFeasibleSet`,
  `exists_isMinOn_cdftFeasibleSet`, `cdftQuadraticPenaltyObj`, `penaltyMultiplierVec`,
  `constraintAffineSet`, `constraintTangentSubspace`, `constraintNormalSubspace`,
  `IsSplittingFeasible`, `cdftSplittingSet`, `isMinOn_cdftFeasibleSet_iff_isMinOn_splitting`,
  `isLocalMinOn_cdftFeasibleSet_iff_isLocalMinOn_splitting`.
- **KKT conditions & residuals**: `effectiveHamiltonian`, `IsCDFTKKTPoint`, `IsApproxKKTPoint`,
  `substationarityResidual`, `feasibilityResidual`, `isApproxKKTPoint_of_residuals_le`,
  `hasGradientAt_cdftQuadraticPenaltyObj`,
  `norm_orthonormalComplProjMat_gradient_cdftQuadraticPenaltyObj`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`): `\label{eqn:CDFT discrete general}`,
`\label{eqn:CDFT quadratic penalty}`, `\label{eqn:CDFT stationarity conditions nepv}`,
`\label{eqn:CDFT discrete splitting}`, `\label{sec:convergence analysis}`,
`\label{sec:numerical experiments}`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2608_05682

private lemma isLittleO_matrix_quad_mul {n p a b c : ℕ}
    (F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin a) (Fin b) ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin b) (Fin c) ℝ)
    (hFs : ∀ x y, F (x - y) = F x - F y) (hGs : ∀ x y, G (x - y) = G x - G y)
    (hFn : ∀ x, ‖F x‖ = ‖x‖) (hGn : ∀ x, ‖G x‖ = ‖x‖) (X : Matrix (Fin n) (Fin p) ℝ) :
    (fun q : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ ↦ F q.1 * G q.1 - F q.2 * G q.2 -
      (F (q.1 - q.2) * G X + F X * G (q.1 - q.2))) =o[𝓝 (X, X)] fun q ↦ q.1 - q.2 := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hb : Metric.ball X (ε / 2) ∈ 𝓝 X := Metric.ball_mem_nhds X (half_pos hε)
  rw [nhds_prod_eq]; filter_upwards [Filter.prod_mem_prod hb hb] with q hq
  have h1 := mem_ball_iff_norm.mp hq.1; have h2 := mem_ball_iff_norm.mp hq.2
  rw [show F q.1 * G q.1 - F q.2 * G q.2 - (F (q.1 - q.2) * G X + F X * G (q.1 - q.2)) =
      F (q.1 - q.2) * G (q.1 - X) + F (q.2 - X) * G (q.1 - q.2) by
    rw [hFs, hFs, hGs, hGs]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
  calc ‖F (q.1 - q.2) * G (q.1 - X) + F (q.2 - X) * G (q.1 - q.2)‖
      ≤ ‖F (q.1 - q.2)‖ * ‖G (q.1 - X)‖ + ‖F (q.2 - X)‖ * ‖G (q.1 - q.2)‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
          (Matrix.frobenius_norm_mul _ _))
    _ = (‖q.1 - X‖ + ‖q.2 - X‖) * ‖q.1 - q.2‖ := by rw [hFn, hFn, hGn, hGn]; ring
    _ ≤ ε * ‖q.1 - q.2‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-! ### 1. Symmetric Projector and Matrix Calculus Helpers -/

section SymmProjector

variable {n p : ℕ}

/-- Symmetric projector $X X^\top \in \mathbb{S}^n$ associated with `X`. -/
def symmProjector (X : Matrix (Fin n) (Fin p) ℝ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.orthonormalProjMat X) (Matrix.isSymm_orthonormalProjMat X)

/-- Definitional expansion of `symmProjector`. -/
theorem symmProjector_def (X : Matrix (Fin n) (Fin p) ℝ) : symmProjector X =
    Matrix.SymmFrobenius.ofIsSymm (Matrix.orthonormalProjMat X)
      (Matrix.isSymm_orthonormalProjMat X) := rfl

/-- Underlying matrix of `symmProjector X` is `X * Xᵀ`. -/
@[simp, grind =] theorem toMatrix_symmProjector (X : Matrix (Fin n) (Fin p) ℝ) :
    (symmProjector X).toMatrix = X * Xᵀ := rfl

/-- Orthogonal right invariance `symmProjector (X * Q) = symmProjector X`. -/
theorem symmProjector_mul_orthogonal (X : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    symmProjector (X * Q) = symmProjector X := by
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_symmProjector, toMatrix_symmProjector, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ Xᵀ, hQQt, Matrix.one_mul]

/-- Squared Frobenius norm of `symmProjector X` equals `p` on `stiefelMatrixSet (Fin n) (Fin p)`. -/
theorem norm_sq_symmProjector_of_mem_stiefel {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) : ‖symmProjector X‖ ^ 2 = (p : ℝ) := by
  have hsq : X * Xᵀ * (X * Xᵀ) = X * Xᵀ := Matrix.orthonormalProjMat_mul_self hX
  rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, toMatrix_symmProjector, hsq, Matrix.trace_mul_comm,
    Matrix.isOrthonormalCols_iff.mp hX, Matrix.trace_one, Fintype.card_fin]

/-- Trace pairing `inner ℝ W (symmProjector X) = (Xᵀ * W.toMatrix * X).trace`. -/
theorem inner_symmProjector (W : Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) :
    inner ℝ W (symmProjector X) = (Xᵀ * W.toMatrix * X).trace := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_symmProjector, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (W.toMatrix * X) Xᵀ, ← Matrix.mul_assoc]

/-- Continuity of `symmProjector`. -/
theorem continuous_symmProjector : Continuous (symmProjector (n := n) (p := p)) := by
  rw [continuous_iff_continuousAt]; intro X; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let hn : Matrix (Fin n) (Fin p) ℝ → ℝ :=
    fun U ↦ √(∑ i, ∑ j, ((U * Uᵀ) i j - (X * Xᵀ) i j) ^ 2)
  have hc : Continuous hn := Continuous.sqrt (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum
    _ fun j _ ↦ (((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_id.matrix_mul continuous_id.matrix_transpose))).sub continuous_const).pow 2)
  filter_upwards [hc.continuousAt.tendsto.eventually
    (by simpa [hn, sub_self, sq, Finset.sum_const_zero] using gt_mem_nhds hε)] with U hU
  rw [dist_eq_norm, Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq]
  simpa [hn, map_sub, toMatrix_symmProjector, Matrix.sub_apply] using hU

/-- Fréchet derivative of `symmProjector` at `X`, sending `D ↦ D * Xᵀ + X * Dᵀ`. -/
def symmProjectorDerivCLM (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix.SymmFrobenius (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ Matrix.SymmFrobenius.ofIsSymm (D * Xᵀ + X * Dᵀ)
        (show (D * Xᵀ + X * Dᵀ).IsSymm from by simp [Matrix.IsSymm, Matrix.transpose_add, add_comm])
      map_add' := fun _ _ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun _ _ ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, RingHom.id_apply] }
    (2 * ‖X‖) fun D ↦ by
      change ‖D * Xᵀ + X * Dᵀ‖ ≤ (2 * ‖X‖) * ‖D‖
      calc ‖D * Xᵀ + X * Dᵀ‖ ≤ ‖D‖ * ‖Xᵀ‖ + ‖X‖ * ‖Dᵀ‖ :=
          le_trans (norm_add_le _ _)
            (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
        _ = (2 * ‖X‖) * ‖D‖ := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]; ring

/-- Underlying matrix of `symmProjectorDerivCLM X D` is `D * Xᵀ + X * Dᵀ`. -/
@[simp, grind =] theorem toMatrix_symmProjectorDerivCLM (X D : Matrix (Fin n) (Fin p) ℝ) :
    (symmProjectorDerivCLM X D).toMatrix = D * Xᵀ + X * Dᵀ := rfl

/-- Inner identity `inner ℝ W (symmProjectorDerivCLM X D) = 2 * inner ℝ (W.toMatrix * X) D`. -/
theorem inner_symmProjectorDerivCLM (W : Matrix.SymmFrobenius (Fin n))
    (X D : Matrix (Fin n) (Fin p) ℝ) :
    inner ℝ W (symmProjectorDerivCLM X D) = 2 * inner ℝ (W.toMatrix * X) D := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_symmProjectorDerivCLM, Matrix.mul_add,
    Matrix.trace_add, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, W.transpose_toMatrix,
    show (W.toMatrix * (D * Xᵀ)).trace = (Xᵀ * W.toMatrix * D).trace by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (W.toMatrix * D) Xᵀ, ← Matrix.mul_assoc],
    show (W.toMatrix * (X * Dᵀ)).trace = (Xᵀ * W.toMatrix * D).trace by
      rw [← Matrix.trace_transpose (W.toMatrix * (X * Dᵀ)), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, W.transpose_toMatrix,
        Matrix.mul_assoc D Xᵀ W.toMatrix, Matrix.trace_mul_comm D], two_mul]

/-- Strict Fréchet differentiability of `symmProjector` at `X`. -/
theorem hasStrictFDerivAt_symmProjector (X : Matrix (Fin n) (Fin p) ℝ) :
    HasStrictFDerivAt (symmProjector (n := n) (p := p)) (symmProjectorDerivCLM X) X := by
  refine hasStrictFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Asymptotics.isLittleO_iff.mp (isLittleO_matrix_quad_mul id Matrix.transpose
    (fun _ _ ↦ rfl) Matrix.transpose_sub (fun _ ↦ rfl) Matrix.frobenius_norm_transpose X) hc]
    with q hq
  change ‖(symmProjector q.1 - symmProjector q.2 - symmProjectorDerivCLM X (q.1 - q.2)).toMatrix‖ ≤
    c * ‖q.1 - q.2‖
  rw [map_sub, map_sub, toMatrix_symmProjector, toMatrix_symmProjector,
    toMatrix_symmProjectorDerivCLM]
  simpa only [id_eq] using hq

/-- Fréchet differentiability of `symmProjector` at `X`. -/
theorem hasFDerivAt_symmProjector (X : Matrix (Fin n) (Fin p) ℝ) : HasFDerivAt
    (symmProjector (n := n) (p := p)) (symmProjectorDerivCLM X) X :=
  (hasStrictFDerivAt_symmProjector X).hasFDerivAt

/-- Chain rule for `U ↦ f (symmProjector U)` at `X`. -/
theorem hasFDerivAt_comp_symmProjector {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hf : DifferentiableAt ℝ f (symmProjector X)) :
    HasFDerivAt (fun U ↦ f (symmProjector U)) ((InnerProductSpace.toDual ℝ
      (Matrix.SymmFrobenius (Fin n)) (gradient f (symmProjector X))).comp
      (symmProjectorDerivCLM X)) X :=
  hf.hasGradientAt.hasFDerivAt.comp X (hasFDerivAt_symmProjector X)

/-- Gradient formula for `U ↦ f (symmProjector U)` at `X`. -/
theorem hasGradientAt_comp_symmProjector {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hf : DifferentiableAt ℝ f (symmProjector X)) : HasGradientAt
    (fun U ↦ f (symmProjector U)) ((2 : ℝ) • ((gradient f (symmProjector X)).toMatrix * X)) X := by
  have heq : (fun x ↦ f (symmProjector x) - f (symmProjector X) - inner ℝ ((2 : ℝ) •
      ((gradient f (symmProjector X)).toMatrix * X)) (x - X)) = (fun x ↦ f (symmProjector x) -
      f (symmProjector X) - ((InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
      (gradient f (symmProjector X))).comp (symmProjectorDerivCLM X)) (x - X)) := funext fun x ↦
    congrArg (fun t ↦ f (symmProjector x) - f (symmProjector X) - t) (by
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        inner_symmProjectorDerivCLM, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real])
  rw [hasGradientAt_iff_isLittleO, heq]
  exact (hasFDerivAt_comp_symmProjector hf).isLittleO

end SymmProjector

/-! ### 2. Discrete CDFT Problem, Quadratic Penalty, and Subspace-Splitting Equivalence -/

section ProblemFormulation

variable {n p m : ℕ}

/-- Feasibility predicate for the discretized CDFT problem. -/
def IsCDFTFeasible (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧ ∀ j, (Xᵀ * (W j).toMatrix * X).trace = b j

/-- Definitional expansion of `IsCDFTFeasible`. -/
theorem isCDFTFeasible_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    IsCDFTFeasible (p := p) W b = fun X ↦ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
      ∀ j, (Xᵀ * (W j).toMatrix * X).trace = b j := rfl

/-- Characterization of `IsCDFTFeasible`. -/
@[simp, grind =] theorem isCDFTFeasible_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) : IsCDFTFeasible W b X ↔
    X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧ ∀ j, (Xᵀ * (W j).toMatrix * X).trace = b j :=
  Iff.rfl

/-- Inner-product characterization of `IsCDFTFeasible`. -/
theorem isCDFTFeasible_iff_inner (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : IsCDFTFeasible W b X ↔
    X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧ ∀ j, inner ℝ (W j) (symmProjector X) = b j := by
  simp only [isCDFTFeasible_iff, inner_symmProjector]

/-- Feasible set of the discretized CDFT problem. -/
def cdftFeasibleSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) := {X | IsCDFTFeasible W b X}

/-- Definitional expansion of `cdftFeasibleSet`. -/
theorem cdftFeasibleSet_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    cdftFeasibleSet (p := p) W b = {X | IsCDFTFeasible W b X} := rfl

/-- Membership criterion for `cdftFeasibleSet`. -/
@[simp, grind =] theorem mem_cdftFeasibleSet_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ cdftFeasibleSet W b ↔ IsCDFTFeasible W b X := Iff.rfl

/-- Closedness of `cdftFeasibleSet W b`. -/
theorem isClosed_cdftFeasibleSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    IsClosed (cdftFeasibleSet (p := p) W b) := by
  rw [show cdftFeasibleSet (p := p) W b = Matrix.stiefelMatrixSet (Fin n) (Fin p) ∩ ⋂ j : Fin m,
      (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (Xᵀ * (W j).toMatrix * X).trace) ⁻¹' {b j} from by
    ext X; simp [mem_cdftFeasibleSet_iff, isCDFTFeasible_iff]]
  exact (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin p)).inter (isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (((continuous_id.matrix_transpose.matrix_mul
      continuous_const).matrix_mul continuous_id).matrix_trace))

/-- Compactness of `cdftFeasibleSet W b`. -/
theorem isCompact_cdftFeasibleSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    IsCompact (cdftFeasibleSet (p := p) W b) :=
  (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin p)).of_isClosed_subset
    (isClosed_cdftFeasibleSet W b) fun _ hX ↦ hX.1

/-- Global minimizer attainment on nonempty `cdftFeasibleSet (p := p) W b`. -/
theorem exists_isMinOn_cdftFeasibleSet (p : ℕ) {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (hne : (cdftFeasibleSet (p := p) W b).Nonempty) (hf : Continuous f) : ∃ X ∈ cdftFeasibleSet
    (p := p) W b, IsMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet (p := p) W b) X :=
  (isCompact_cdftFeasibleSet W b).exists_isMinOn hne (hf.comp continuous_symmProjector).continuousOn

/-- Orthogonal right-rotation invariance of CDFT feasibility. -/
theorem isCDFTFeasible_mul_orthogonal (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    IsCDFTFeasible W b (X * Q) ↔ IsCDFTFeasible W b X := by
  have hQtQ := Matrix.isOrthonormalCols_iff.mp hQ
  have hQQt := mul_eq_one_comm.mp hQtQ
  rw [isCDFTFeasible_iff_inner, isCDFTFeasible_iff_inner, symmProjector_mul_orthogonal X hQ]
  refine and_congr_left fun _ ↦ ?_
  simp only [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨fun hXQ ↦ ?_, fun hX ↦ by rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ X Q, hX, Matrix.one_mul, hQtQ]⟩
  calc Xᵀ * X = (Q * Qᵀ) * (Xᵀ * X) * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = Q * ((X * Q)ᵀ * (X * Q)) * Qᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hXQ, Matrix.mul_one, hQQt]

/-- Quadratic penalty objective for the discretized CDFT problem. -/
def cdftQuadraticPenaltyObj (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  f (symmProjector X) + σ * ∑ j, ((Xᵀ * (W j).toMatrix * X).trace - b j) ^ 2

/-- Definitional expansion of `cdftQuadraticPenaltyObj`. -/
theorem cdftQuadraticPenaltyObj_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ) :
    cdftQuadraticPenaltyObj (p := p) f W b σ = fun X ↦ f (symmProjector X) +
      σ * ∑ j, ((Xᵀ * (W j).toMatrix * X).trace - b j) ^ 2 := rfl

/-- Evaluation formula for `cdftQuadraticPenaltyObj`. -/
@[simp, grind =] theorem cdftQuadraticPenaltyObj_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : cdftQuadraticPenaltyObj f W b σ X = f (symmProjector X) +
      σ * ∑ j, ((Xᵀ * (W j).toMatrix * X).trace - b j) ^ 2 := rfl

/-- Effective multiplier vector $\tilde{\mu}_j = 2 \sigma (\mathrm{Tr}(X^\top W_j X) - b_j)$
induced by the quadratic penalty formulation. -/
def penaltyMultiplierVec (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Fin m → ℝ :=
  fun j ↦ 2 * σ * ((Xᵀ * (W j).toMatrix * X).trace - b j)

/-- Definitional expansion of `penaltyMultiplierVec`. -/
theorem penaltyMultiplierVec_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    penaltyMultiplierVec W b σ X = fun j ↦ 2 * σ * ((Xᵀ * (W j).toMatrix * X).trace - b j) := rfl

/-- Evaluation formula for `penaltyMultiplierVec`. -/
@[simp, grind =] theorem penaltyMultiplierVec_apply (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (σ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin m) :
    penaltyMultiplierVec W b σ X j = 2 * σ * ((Xᵀ * (W j).toMatrix * X).trace - b j) := rfl

/-- Orthogonal right-rotation invariance of `cdftQuadraticPenaltyObj`. -/
theorem cdftQuadraticPenaltyObj_mul_orthogonal (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    cdftQuadraticPenaltyObj f W b σ (X * Q) = cdftQuadraticPenaltyObj f W b σ X := by
  simp_rw [cdftQuadraticPenaltyObj_apply, ← inner_symmProjector, symmProjector_mul_orthogonal X hQ]

/-- On `cdftFeasibleSet W b`, `cdftQuadraticPenaltyObj` coincides with `f (symmProjector X)`. -/
theorem cdftQuadraticPenaltyObj_eq_of_mem_cdftFeasibleSet (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : X ∈ cdftFeasibleSet W b) :
    cdftQuadraticPenaltyObj f W b σ X = f (symmProjector X) := by
  rw [cdftQuadraticPenaltyObj_apply, Finset.sum_eq_zero (fun j _ ↦ by
    rw [hX.2 j, sub_self, sq, mul_zero]), mul_zero, add_zero]

/-- Affine constraint set $\mathcal{Y} = \{Y \in \mathbb{S}^n \mid \mathrm{Tr}(W_j Y) = b_j\}$. -/
def constraintAffineSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    Set (Matrix.SymmFrobenius (Fin n)) := {Y | ∀ j, ((W j).toMatrix * Y.toMatrix).trace = b j}

/-- Definitional expansion of `constraintAffineSet`. -/
theorem constraintAffineSet_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    constraintAffineSet W b = {Y | ∀ j, ((W j).toMatrix * Y.toMatrix).trace = b j} := rfl

/-- Membership criterion for `constraintAffineSet`. -/
@[simp, grind =] theorem mem_constraintAffineSet_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {Y : Matrix.SymmFrobenius (Fin n)} :
    Y ∈ constraintAffineSet W b ↔ ∀ j, ((W j).toMatrix * Y.toMatrix).trace = b j := Iff.rfl

/-- Inner-product membership criterion for `constraintAffineSet`. -/
theorem mem_constraintAffineSet_iff_inner (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {Y : Matrix.SymmFrobenius (Fin n)} : Y ∈ constraintAffineSet W b ↔
    ∀ j, inner ℝ (W j) Y = b j := by
  simp only [mem_constraintAffineSet_iff, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Closedness of `constraintAffineSet W b`. -/
theorem isClosed_constraintAffineSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    IsClosed (constraintAffineSet W b) := by
  rw [show constraintAffineSet W b = ⋂ j, (fun Y : Matrix.SymmFrobenius (Fin n) ↦
      inner ℝ (W j) Y) ⁻¹' {b j} from by
    ext Y; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact mem_constraintAffineSet_iff_inner W b]
  exact isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_const.inner continuous_id)

/-- Tangent subspace $\mathcal{T}_{\mathcal{Y}} =
\{Z \in \mathbb{S}^n \mid \mathrm{Tr}(W_j Z) = 0\}$. -/
def constraintTangentSubspace (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Submodule ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {Z | ∀ j : Fin m, ((W j).toMatrix * Z.toMatrix).trace = 0}
  add_mem' h₁ h₂ j := by rw [map_add, Matrix.mul_add, Matrix.trace_add, h₁ j, h₂ j, add_zero]
  zero_mem' j := by rw [map_zero, Matrix.mul_zero, Matrix.trace_zero]
  smul_mem' _ _ h j := by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, h j, smul_zero]

/-- Definitional expansion of `constraintTangentSubspace`. -/
theorem constraintTangentSubspace_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (constraintTangentSubspace W : Set (Matrix.SymmFrobenius (Fin n))) =
      {Z | ∀ j, ((W j).toMatrix * Z.toMatrix).trace = 0} := rfl

/-- Membership criterion for `constraintTangentSubspace`. -/
@[simp, grind =] theorem mem_constraintTangentSubspace_iff
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) {Z : Matrix.SymmFrobenius (Fin n)} :
    Z ∈ constraintTangentSubspace W ↔ ∀ j, ((W j).toMatrix * Z.toMatrix).trace = 0 := Iff.rfl

/-- Inner-product membership criterion for `constraintTangentSubspace`. -/
theorem mem_constraintTangentSubspace_iff_inner (W : Fin m → Matrix.SymmFrobenius (Fin n))
    {Z : Matrix.SymmFrobenius (Fin n)} : Z ∈ constraintTangentSubspace W ↔
    ∀ j, inner ℝ (W j) Z = 0 := by
  simp only [mem_constraintTangentSubspace_iff, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Orthogonal projection instance for `constraintTangentSubspace W`. -/
instance instHasOrthogonalProjectionConstraintTangentSubspace
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (constraintTangentSubspace W).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix.SymmFrobenius (Fin n)) _ _ _
    (constraintTangentSubspace W) (isClosed_constraintAffineSet W 0).completeSpace_coe

/-- Affine translation invariance on `constraintAffineSet W b`. -/
theorem add_mem_constraintAffineSet_iff (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    {Y : Matrix.SymmFrobenius (Fin n)} (hY : Y ∈ constraintAffineSet W b)
    (Z : Matrix.SymmFrobenius (Fin n)) :
    Y + Z ∈ constraintAffineSet W b ↔ Z ∈ constraintTangentSubspace W := by
  simp only [mem_constraintAffineSet_iff_inner, mem_constraintTangentSubspace_iff_inner,
    inner_add_right]
  exact forall_congr' fun j ↦ by rw [(mem_constraintAffineSet_iff_inner W b).mp hY j]; simp

/-- Difference of points in `constraintAffineSet W b` lies in `constraintTangentSubspace W`. -/
theorem sub_mem_constraintTangentSubspace_of_mem (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {Y₁ Y₂ : Matrix.SymmFrobenius (Fin n)}
    (h₁ : Y₁ ∈ constraintAffineSet W b) (h₂ : Y₂ ∈ constraintAffineSet W b) :
    Y₁ - Y₂ ∈ constraintTangentSubspace W := by
  rw [← add_mem_constraintAffineSet_iff W b h₂ (Y₁ - Y₂), add_sub_cancel]; exact h₁

/-- Normal subspace $\mathrm{span}\{W_1, \ldots, W_m\} \subseteq \mathbb{S}^n$. -/
def constraintNormalSubspace (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    Submodule ℝ (Matrix.SymmFrobenius (Fin n)) := Submodule.span ℝ (Set.range W)

/-- Definitional expansion of `constraintNormalSubspace`. -/
theorem constraintNormalSubspace_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    constraintNormalSubspace W = Submodule.span ℝ (Set.range W) := rfl

/-- Linear-combination characterization of `constraintNormalSubspace W`. -/
theorem mem_constraintNormalSubspace_iff_exists_coeffs (W : Fin m → Matrix.SymmFrobenius (Fin n))
    {Z : Matrix.SymmFrobenius (Fin n)} : Z ∈ constraintNormalSubspace W ↔
    ∃ μ : Fin m → ℝ, ∑ j, μ j • W j = Z := Submodule.mem_span_range_iff_exists_fun ℝ

/-- Orthogonal complement of `constraintNormalSubspace W` equals `constraintTangentSubspace W`. -/
theorem orthogonal_constraintNormalSubspace_eq (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (constraintNormalSubspace W)ᗮ = constraintTangentSubspace W := by
  ext Z; rw [Submodule.mem_orthogonal', mem_constraintTangentSubspace_iff_inner]
  refine ⟨fun h j ↦ by rw [real_inner_comm]; exact h (W j) (Submodule.subset_span ⟨j, rfl⟩),
    fun h N hN ↦ ?_⟩
  rcases (mem_constraintNormalSubspace_iff_exists_coeffs W).mp hN with ⟨μ, rfl⟩
  rw [inner_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_right, real_inner_comm, h j, mul_zero]

/-- Orthogonal complement of `constraintTangentSubspace W` equals `constraintNormalSubspace W`. -/
theorem orthogonal_constraintTangentSubspace_eq (W : Fin m → Matrix.SymmFrobenius (Fin n)) :
    (constraintTangentSubspace W)ᗮ = constraintNormalSubspace W := by
  have : (constraintNormalSubspace W).HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix.SymmFrobenius (Fin n))
      _ _ _ (constraintNormalSubspace W)
      (Submodule.isClosed_of_finiteDimensional (constraintNormalSubspace W)).completeSpace_coe
  rw [← orthogonal_constraintNormalSubspace_eq W, Submodule.orthogonal_orthogonal]

/-- Feasibility predicate for the subspace-splitting reformulation. -/
def IsSplittingFeasible (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix.SymmFrobenius (Fin n)) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧ Y ∈ constraintAffineSet W b ∧ Y = symmProjector X

/-- Definitional expansion of `IsSplittingFeasible`. -/
theorem isSplittingFeasible_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : IsSplittingFeasible W b X = fun Y ↦ X ∈ Matrix.stiefelMatrixSet
    (Fin n) (Fin p) ∧ Y ∈ constraintAffineSet W b ∧ Y = symmProjector X := rfl

/-- Characterization of `IsSplittingFeasible`. -/
@[simp, grind =] theorem isSplittingFeasible_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix.SymmFrobenius (Fin n)) :
    IsSplittingFeasible W b X Y ↔ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p) ∧
      Y ∈ constraintAffineSet W b ∧ Y = symmProjector X := Iff.rfl

/-- Feasible set of the subspace-splitting reformulation. -/
def cdftSplittingSet (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n)) :=
  {XY | IsSplittingFeasible W b XY.1 XY.2}

/-- Definitional expansion of `cdftSplittingSet`. -/
theorem cdftSplittingSet_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) :
    cdftSplittingSet (p := p) W b = {XY | IsSplittingFeasible W b XY.1 XY.2} := rfl

/-- Membership criterion for `cdftSplittingSet`. -/
@[simp, grind =] theorem mem_cdftSplittingSet_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) {XY : Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n)} :
    XY ∈ cdftSplittingSet W b ↔ IsSplittingFeasible W b XY.1 XY.2 := Iff.rfl

/-- Splitting feasibility at `Y = symmProjector X` is equivalent to `IsCDFTFeasible W b X`. -/
theorem isSplittingFeasible_symmProjector_iff (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsSplittingFeasible W b X (symmProjector X) ↔ IsCDFTFeasible W b X := by
  simp only [isSplittingFeasible_iff, mem_constraintAffineSet_iff_inner, isCDFTFeasible_iff_inner,
    and_true]

/-- Global minimizer equivalence between the original CDFT problem and splitting form. -/
theorem isMinOn_cdftFeasibleSet_iff_isMinOn_splitting (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X ↔
      IsMinOn (fun XY : Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n) ↦ f XY.2)
        (cdftSplittingSet W b) (X, symmProjector X) := by
  refine ⟨fun hmin XY ⟨hSt, hY, hEq⟩ ↦ ?_, fun hmin U hU ↦ hmin (show (U, symmProjector U) ∈
    cdftSplittingSet W b from (isSplittingFeasible_symmProjector_iff W b U).mpr hU)⟩
  simpa [hEq] using hmin ((isSplittingFeasible_symmProjector_iff W b XY.1).mp ⟨hSt, hEq ▸ hY, rfl⟩)

/-- Local minimizer equivalence between the original CDFT problem and splitting form. -/
theorem isLocalMinOn_cdftFeasibleSet_iff_isLocalMinOn_splitting
    (f : Matrix.SymmFrobenius (Fin n) → ℝ) (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsLocalMinOn (fun U ↦ f (symmProjector U)) (cdftFeasibleSet W b) X ↔
      IsLocalMinOn (fun XY : Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n) ↦ f XY.2)
        (cdftSplittingSet W b) (X, symmProjector X) := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · have ht : Tendsto (fun XY : Matrix (Fin n) (Fin p) ℝ × Matrix.SymmFrobenius (Fin n) ↦ XY.1)
        (𝓝[cdftSplittingSet W b] (X, symmProjector X)) (𝓝[cdftFeasibleSet W b] X) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with XY hXY; exact
          (isSplittingFeasible_symmProjector_iff W b XY.1).mp ⟨hXY.1, hXY.2.2 ▸ hXY.2.1, rfl⟩⟩
    filter_upwards [ht.eventually hmin, self_mem_nhdsWithin] with XY hle hXY
    simpa [hXY.2.2] using hle
  · have ht : Tendsto (fun U : Matrix (Fin n) (Fin p) ℝ ↦ (U, symmProjector U))
        (𝓝[cdftFeasibleSet W b] X) (𝓝[cdftSplittingSet W b] (X, symmProjector X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_symmProjector).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with U hU
          exact (isSplittingFeasible_symmProjector_iff W b U).mpr hU⟩
    exact ht.eventually hmin

end ProblemFormulation

/-! ### 3. Effective Hamiltonian, KKT Conditions, Approximate KKT Points, and Residuals -/

section KKTConditions

variable {n p m : ℕ}

/-- Discretized effective Hamiltonian $F(X, \mu) = \nabla f(X X^\top) + \sum_{j=1}^m \mu_j W_j$. -/
def effectiveHamiltonian (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) :
    Matrix.SymmFrobenius (Fin n) := gradient f (symmProjector X) + ∑ j, μ j • W j

/-- Definitional expansion of `effectiveHamiltonian`. -/
theorem effectiveHamiltonian_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) :
    effectiveHamiltonian f W X = fun μ ↦ gradient f (symmProjector X) + ∑ j, μ j • W j := rfl

/-- Evaluation formula for `effectiveHamiltonian`. -/
@[simp, grind =] theorem effectiveHamiltonian_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) :
    effectiveHamiltonian f W X μ = gradient f (symmProjector X) + ∑ j, μ j • W j := rfl

/-- Orthogonal right-rotation invariance of `effectiveHamiltonian`. -/
theorem effectiveHamiltonian_mul_orthogonal (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    effectiveHamiltonian f W (X * Q) μ = effectiveHamiltonian f W X μ := by
  rw [effectiveHamiltonian_apply, effectiveHamiltonian_apply, symmProjector_mul_orthogonal X hQ]

/-- Exact KKT stationarity predicate for the discretized CDFT problem. -/
def IsCDFTKKTPoint (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Prop := IsCDFTFeasible W b X ∧ ∃ (S_mat : Matrix.SymmFrobenius (Fin p)) (μ : Fin m → ℝ),
  (effectiveHamiltonian f W X μ).toMatrix * X = X * S_mat.toMatrix

/-- Definitional expansion of `IsCDFTKKTPoint`. -/
theorem isCDFTKKTPoint_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) : IsCDFTKKTPoint (p := p) f W b =
    fun X ↦ IsCDFTFeasible W b X ∧ ∃ (S : Matrix.SymmFrobenius (Fin p)) (μ : Fin m → ℝ),
      (effectiveHamiltonian f W X μ).toMatrix * X = X * S.toMatrix := rfl

/-- Characterization of `IsCDFTKKTPoint`. -/
@[simp, grind =] theorem isCDFTKKTPoint_iff (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsCDFTKKTPoint f W b X ↔ IsCDFTFeasible W b X ∧ ∃ (S : Matrix.SymmFrobenius (Fin p))
      (μ : Fin m → ℝ), (effectiveHamiltonian f W X μ).toMatrix * X = X * S.toMatrix := Iff.rfl

/-- `H X = X S_mat` for some `S_mat ∈ 𝕊^p` iff `(I_n - X Xᵀ) H X = 0`. -/
theorem exists_symmFrobenius_mul_eq_iff_orthonormalComplProjMat_mul_eq_zero
    (H : Matrix.SymmFrobenius (Fin n)) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin p)) :
    (∃ S_mat : Matrix.SymmFrobenius (Fin p), H.toMatrix * X = X * S_mat.toMatrix) ↔
      Matrix.orthonormalComplProjMat X * H.toMatrix * X = 0 := by
  refine ⟨fun ⟨S, h⟩ ↦ by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.orthonormalComplProjMat_mul_stiefel hX, Matrix.zero_mul], fun hz ↦ ?_⟩
  refine ⟨Matrix.SymmFrobenius.ofIsSymm (Xᵀ * H.toMatrix * X)
    (show (Xᵀ * H.toMatrix * X).IsSymm from by rw [Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, H.transpose_toMatrix, Matrix.mul_assoc]),
    ?_⟩
  change H.toMatrix * X = X * (Xᵀ * H.toMatrix * X)
  rw [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_assoc X Xᵀ H.toMatrix, Matrix.mul_assoc X (Xᵀ * H.toMatrix) X] at hz
  exact sub_eq_zero.mp hz

/-- Projected-residual characterization of `IsCDFTKKTPoint`. -/
theorem isCDFTKKTPoint_iff_orthonormalComplProjMat (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsCDFTKKTPoint f W b X ↔ IsCDFTFeasible W b X ∧ ∃ μ : Fin m → ℝ,
      Matrix.orthonormalComplProjMat X * (effectiveHamiltonian f W X μ).toMatrix * X = 0 := by
  rw [isCDFTKKTPoint_iff]; refine and_congr_right fun h ↦ ⟨fun ⟨S, μ, hS⟩ ↦ ⟨μ,
    (exists_symmFrobenius_mul_eq_iff_orthonormalComplProjMat_mul_eq_zero _ h.1).mp ⟨S, hS⟩⟩,
    fun ⟨μ, hz⟩ ↦ let ⟨S, hS⟩ :=
      (exists_symmFrobenius_mul_eq_iff_orthonormalComplProjMat_mul_eq_zero _ h.1).mpr hz
      ⟨S, μ, hS⟩⟩

/-- Orthogonal right-rotation invariance of `IsCDFTKKTPoint`. -/
theorem isCDFTKKTPoint_mul_orthogonal (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin p) (Fin p)) :
    IsCDFTKKTPoint f W b (X * Q) ↔ IsCDFTKKTPoint f W b X := by
  have hQQt := mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  have hP : Matrix.orthonormalComplProjMat (X * Q) = Matrix.orthonormalComplProjMat X := by
    rw [Matrix.orthonormalComplProjMat_def, Matrix.orthonormalComplProjMat_def,
      Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Xᵀ, hQQt, Matrix.one_mul]
  rw [isCDFTKKTPoint_iff_orthonormalComplProjMat, isCDFTKKTPoint_iff_orthonormalComplProjMat,
    isCDFTFeasible_mul_orthogonal W b X hQ]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ ?_
  rw [hP, effectiveHamiltonian_mul_orthogonal f W X μ hQ]
  exact ⟨fun h ↦ by simpa [Matrix.mul_assoc, hQQt] using congrArg (· * Qᵀ) h,
    fun h ↦ by rw [← Matrix.mul_assoc _ X Q, h, Matrix.zero_mul]⟩

/-- Approximate `ε`-KKT stationarity predicate for the discretized CDFT problem. -/
def IsApproxKKTPoint (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (ε : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop := ∃ (S : Matrix.SymmFrobenius (Fin p)) (μ : Fin m → ℝ),
  ‖(effectiveHamiltonian f W X μ).toMatrix * X - X * S.toMatrix‖ ≤ ε ∧ ‖Xᵀ * X - 1‖ ≤ ε ∧
    ∀ j, |(Xᵀ * (W j).toMatrix * X).trace - b j| ≤ ε

/-- Definitional expansion of `IsApproxKKTPoint`. -/
theorem isApproxKKTPoint_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (ε : ℝ) :
    IsApproxKKTPoint (p := p) f W b ε = fun X ↦ ∃ (S : Matrix.SymmFrobenius (Fin p))
      (μ : Fin m → ℝ), ‖(effectiveHamiltonian f W X μ).toMatrix * X - X * S.toMatrix‖ ≤ ε ∧
        ‖Xᵀ * X - 1‖ ≤ ε ∧ ∀ j, |(Xᵀ * (W j).toMatrix * X).trace - b j| ≤ ε := rfl

/-- Characterization of `IsApproxKKTPoint`. -/
@[simp, grind =] theorem isApproxKKTPoint_iff (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (ε : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : IsApproxKKTPoint f W b ε X ↔
    ∃ (S : Matrix.SymmFrobenius (Fin p)) (μ : Fin m → ℝ), ‖(effectiveHamiltonian f W X μ).toMatrix *
      X - X * S.toMatrix‖ ≤ ε ∧ ‖Xᵀ * X - 1‖ ≤ ε ∧
      ∀ j, |(Xᵀ * (W j).toMatrix * X).trace - b j| ≤ ε := Iff.rfl

/-- Exact KKT points coincide with `0`-approximate KKT points. -/
theorem isCDFTKKTPoint_iff_isApproxKKTPoint_zero (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    IsCDFTKKTPoint f W b X ↔ IsApproxKKTPoint f W b 0 X := by
  rw [isCDFTKKTPoint_iff, isCDFTFeasible_iff, Matrix.mem_stiefelMatrixSet_iff,
    Matrix.isOrthonormalCols_iff, isApproxKKTPoint_iff]
  simp only [norm_le_zero_iff, sub_eq_zero, abs_nonpos_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, S, μ, h3⟩ ↦ ⟨S, μ, h3, h1, h2⟩,
    fun ⟨S, μ, h3, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, S, μ, h3⟩⟩

/-- Substationarity residual $r_1(X, \mu) = \|(I_n - X X^\top) F(X, \mu) X\|_{\mathrm{F}}$. -/
def substationarityResidual (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) :
    ℝ := ‖Matrix.orthonormalComplProjMat X * (effectiveHamiltonian f W X μ).toMatrix * X‖

/-- Definitional expansion of `substationarityResidual`. -/
theorem substationarityResidual_def (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) :
    substationarityResidual f W X = fun μ ↦
      ‖Matrix.orthonormalComplProjMat X * (effectiveHamiltonian f W X μ).toMatrix * X‖ := rfl

/-- Evaluation formula for `substationarityResidual`. -/
@[simp, grind =] theorem substationarityResidual_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (μ : Fin m → ℝ) :
    substationarityResidual f W X μ =
      ‖Matrix.orthonormalComplProjMat X * (effectiveHamiltonian f W X μ).toMatrix * X‖ := rfl

/-- Feasibility violation residual $r_2(X) = \max_j |\mathrm{Tr}(X^\top W_j X) - b_j|$
(returning `0` when `m = 0`). -/
def feasibilityResidual (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ := if hm : 0 < m then
  (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun j ↦ |(Xᵀ * (W j).toMatrix * X).trace - b j| else 0

/-- Definitional expansion of `feasibilityResidual`. -/
theorem feasibilityResidual_def (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : feasibilityResidual W b X = (if hm : 0 < m then
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun j ↦ |(Xᵀ * (W j).toMatrix * X).trace - b j| else 0) := rfl

/-- Nonnegativity of `feasibilityResidual`. -/
theorem feasibilityResidual_nonneg (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ feasibilityResidual W b X := by
  rw [feasibilityResidual_def]; split_ifs with hm
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |(Xᵀ * (W j).toMatrix * X).trace - b j|)
      (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl

/-- Bound characterization for `feasibilityResidual` when `0 ≤ ε`. -/
theorem feasibilityResidual_le_iff (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    feasibilityResidual W b X ≤ ε ↔ ∀ j, |(Xᵀ * (W j).toMatrix * X).trace - b j| ≤ ε := by
  rw [feasibilityResidual_def]; split_ifs with hm
  · exact ⟨fun h j ↦ le_trans (Finset.le_sup' (fun j ↦ |(Xᵀ * (W j).toMatrix * X).trace - b j|)
      (Finset.mem_univ j)) h, fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩
  · exact ⟨fun _ j ↦ absurd (Nat.zero_le _ |>.trans_lt j.isLt) hm, fun _ ↦ hε⟩

/-- `feasibilityResidual W b X = 0` iff all quadratic equality constraints hold. -/
theorem feasibilityResidual_eq_zero_iff (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    feasibilityResidual W b X = 0 ↔ ∀ j, (Xᵀ * (W j).toMatrix * X).trace = b j := by
  rw [le_antisymm_iff, and_iff_left (feasibilityResidual_nonneg W b X),
    feasibilityResidual_le_iff W b X le_rfl]; simp only [abs_nonpos_iff, sub_eq_zero]

/-- Residual sufficiency for `IsApproxKKTPoint`. -/
theorem isApproxKKTPoint_of_residuals_le (f : Matrix.SymmFrobenius (Fin n) → ℝ)
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {X : Matrix (Fin n) (Fin p) ℝ} {μ : Fin m → ℝ} (hr1 : substationarityResidual f W X μ ≤ ε)
    (hSt : ‖Xᵀ * X - 1‖ ≤ ε) (hr2 : feasibilityResidual W b X ≤ ε) :
    IsApproxKKTPoint f W b ε X := by
  let H := effectiveHamiltonian f W X μ
  refine ⟨Matrix.SymmFrobenius.ofIsSymm (Xᵀ * H.toMatrix * X)
    (show (Xᵀ * H.toMatrix * X).IsSymm from by rw [Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, H.transpose_toMatrix, Matrix.mul_assoc]),
    μ, ?_, hSt, (feasibilityResidual_le_iff W b X hε).mp hr2⟩
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, show H.toMatrix * X - X * (Xᵀ * H.toMatrix * X) =
    Matrix.orthonormalComplProjMat X * H.toMatrix * X from by
      rw [Matrix.orthonormalComplProjMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
        Matrix.mul_assoc X Xᵀ H.toMatrix, Matrix.mul_assoc X (Xᵀ * H.toMatrix) X]]
  exact hr1

/-- Euclidean Fréchet gradient of `cdftQuadraticPenaltyObj f W b σ` at `X`, expressed via
`effectiveHamiltonian` at `penaltyMultiplierVec W b σ X`. -/
theorem hasGradientAt_cdftQuadraticPenaltyObj {f : Matrix.SymmFrobenius (Fin n) → ℝ}
    (W : Fin m → Matrix.SymmFrobenius (Fin n)) (b : Fin m → ℝ) (σ : ℝ)
    {X : Matrix (Fin n) (Fin p) ℝ} (hf : DifferentiableAt ℝ f (symmProjector X)) :
    HasGradientAt (cdftQuadraticPenaltyObj f W b σ)
      ((2 : ℝ) • ((effectiveHamiltonian f W X (penaltyMultiplierVec W b σ X)).toMatrix * X)) X := by
  let toD := InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin n))
  let g : Matrix.SymmFrobenius (Fin n) → ℝ :=
    fun Y ↦ f Y + σ * ∑ j, (inner ℝ (W j) Y - b j) ^ 2
  have hg_eq : cdftQuadraticPenaltyObj (p := p) f W b σ = fun U ↦ g (symmProjector U) :=
    funext fun U ↦ by simp only [cdftQuadraticPenaltyObj_apply, g, inner_symmProjector]
  have hpen : HasFDerivAt (fun Y : Matrix.SymmFrobenius (Fin n) ↦
      σ * ∑ j, (inner ℝ (W j) Y - b j) ^ 2)
      (toD (∑ j, penaltyMultiplierVec W b σ X j • W j)) (symmProjector X) := by
    have hsum : HasFDerivAt (fun Y : Matrix.SymmFrobenius (Fin n) ↦
        ∑ j, (inner ℝ (W j) Y - b j) ^ 2)
        (∑ j : Fin m, (2 * (inner ℝ (W j) (symmProjector X) - b j)) • toD (W j))
        (symmProjector X) := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hj : HasFDerivAt (fun Y ↦ inner ℝ (W j) Y - b j) (toD (W j)) (symmProjector X) :=
        (toD (W j)).hasFDerivAt.sub_const (b j)
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hj.pow 2
    convert hsum.const_smul σ using 1
    ext D
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, map_sum,
      map_smul, toD, InnerProductSpace.toDual_apply_apply, penaltyMultiplierVec_apply,
      inner_symmProjector, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_grad : HasGradientAt g
      (effectiveHamiltonian f W X (penaltyMultiplierVec W b σ X)) (symmProjector X) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf.hasGradientAt.hasFDerivAt.add hpen using 1
    ext D; simp [toD, effectiveHamiltonian_apply]
  rw [hg_eq, ← hg_grad.gradient]
  exact hasGradientAt_comp_symmProjector hg_grad.differentiableAt

/-- Orthogonal-complement projection of `gradient (cdftQuadraticPenaltyObj f W b σ) X` has norm
`2 * substationarityResidual f W X (penaltyMultiplierVec W b σ X)`. -/
theorem norm_orthonormalComplProjMat_gradient_cdftQuadraticPenaltyObj
    {f : Matrix.SymmFrobenius (Fin n) → ℝ} (W : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : Fin m → ℝ) (σ : ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hf : DifferentiableAt ℝ f (symmProjector X)) :
    ‖Matrix.orthonormalComplProjMat X * gradient (cdftQuadraticPenaltyObj f W b σ) X‖ =
      2 * substationarityResidual f W X (penaltyMultiplierVec W b σ X) := by
  rw [(hasGradientAt_cdftQuadraticPenaltyObj W b σ hf).gradient, Matrix.mul_smul, norm_smul,
    Real.norm_of_nonneg zero_le_two, substationarityResidual_apply, Matrix.mul_assoc]

end KKTConditions

end Papers.arxiv_2608_05682
