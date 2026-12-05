module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Lei-Hong Zhang,
   Zhaojun Bai, "NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm
   Regularization", arXiv:2609.26675, https://arxiv.org/abs/2609.26675. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.StiefelTangent
import PaperLib.Analysis.Matrix.VonNeumannTrace
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Stiefel Neighborhoods, Euclidean Matrix Gradients, and Ky Fan Eigenvalue Rigidity

Foundational matrix-analytic infrastructure for nonlinear eigenvalue problems with eigenvector
dependency (NEPv) on the real Stiefel manifold (`arXiv:2609.26675v1`):

1. Frobenius neighborhoods `stiefelNeighborhood` of the Stiefel manifold and the positive
   semidefinite selector subset `stiefelPosSelectorSet`, together with orthogonal polar alignment
   and trace maximization characterizations.
2. Entrywise Euclidean matrix gradients `euclideanGrad` via `fderiv ℝ` under the Frobenius norm,
   multivariable chain rule, closed-form gradients of matrix trace polynomials, and first-order
   Riemannian KKT necessity on `Matrix.stiefelMatrixSet`.
3. The Ky Fan top-$r$ eigenvalue sum `kyFanTopSum`, its Frobenius Lipschitz bound, orthonormal
   Rayleigh-trace upper bound, Stiefel eigenbasis attainment, and equality rigidity.

## Main declarations

* `stiefelNeighborhood`, `differentiableAt_of_differentiableOn_stiefelNeighborhood`,
  `stiefelPosSelectorSet`,
  `exists_orthogonal_mul_mem_stiefelPosSelectorSet`,
  `trace_transpose_mul_le_of_mem_stiefelPosSelectorSet`,
  `abs_trace_transpose_mul_le_of_mem_stiefelPosSelectorSet`,
  `trace_transpose_mul_eq_iff_mem_stiefelPosSelectorSet`,
  `neg_trace_transpose_mul_eq_iff_neg_mem_stiefelPosSelectorSet`.
* `traceInnerCLM`, `euclideanGrad`, `trace_transpose_euclideanGrad_mul`,
  `euclideanGrad_eq_of_hasFDerivAt`, `euclideanGrad_comp_pi`,
  `hasFDerivAt_trace_transpose_mul`, `euclideanGrad_trace_transpose_mul`,
  `hasFDerivAt_trace_quad`, `euclideanGrad_trace_quad`,
  `hasFDerivAt_trace_transpose_mul_pow`, `euclideanGrad_trace_transpose_mul_pow`,
  `hasFDerivAt_trace_quad_pow`, `euclideanGrad_trace_quad_pow`,
  `isLocalMaxOn_stiefelMatrixSet_imp_exists_isSymm_mul`.
* `kyFanTopSum`, `abs_kyFanTopSum_sub_le`, `continuous_kyFanTopSum`,
  `trace_transpose_mul_mul_le_kyFanTopSum`, `exists_stiefel_eigenbasis_kyFanTopSum`,
  `eq_mul_compression_and_eigenvalues₀_eq_of_trace_eq_kyFanTopSum`.

## Source correspondence

`arXiv:2609.26675v1` (`NEPvL21rep.tex`):
* `\label{eq:O-delta}`, `\label{tbl:AF-NEPv}`: `stiefelNeighborhood`, `stiefelPosSelectorSet`,
  and polar alignment on the positive selector subset.
* `\label{eq:KKT}`, `\label{tbl:AF-NEPv}`, `\label{eq:g-cvx-comp}`, `\label{eq:H(P)-comp-form}`:
  `euclideanGrad`, multivariable chain rule, atomic trace-power gradients, and first-order
  Stiefel KKT necessity.
* `\label{alg:NEPvSCF4+L21}`, `\label{thm:main-NEPv-cvx}`, `\label{thm:main-NEPv-cvx+L21:eps}`:
  `kyFanTopSum`, partial eigendecomposition attainment, and Ky Fan trace-equality rigidity.
-/

@[expose] public section

namespace Papers.arxiv_2609_26675

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Stiefel neighborhoods and positive semidefinite selector subsets -/

section StiefelSets

/-- The open Frobenius $\delta$-neighborhood $\{P \in \mathbb{R}^{n \times k} \mid
\|P^\top P - I_k\|_{\mathrm{F}} < \delta\}$ of the real Stiefel manifold. -/
def stiefelNeighborhood (n k : Type*) [Fintype n] [Fintype k] [DecidableEq k] (δ : ℝ) :
    Set (Matrix n k ℝ) :=
  {P : Matrix n k ℝ | ‖Pᵀ * P - 1‖ < δ}

/-- Definitional expansion of `stiefelNeighborhood`. -/
theorem stiefelNeighborhood_def (n k : Type*) [Fintype n] [Fintype k] [DecidableEq k] (δ : ℝ) :
    stiefelNeighborhood n k δ = {P : Matrix n k ℝ | ‖Pᵀ * P - 1‖ < δ} := rfl

/-- Membership in `stiefelNeighborhood n k δ` is equivalent to `‖Pᵀ * P - 1‖ < δ`. -/
@[simp, grind =]
theorem mem_stiefelNeighborhood_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {δ : ℝ} {P : Matrix n k ℝ} :
    P ∈ stiefelNeighborhood n k δ ↔ ‖Pᵀ * P - 1‖ < δ := Iff.rfl

/-- Every Frobenius $\delta$-neighborhood of the Stiefel manifold is open. -/
theorem isOpen_stiefelNeighborhood (n k : Type*) [Fintype n] [Fintype k] [DecidableEq k] (δ : ℝ) :
    IsOpen (stiefelNeighborhood n k δ) :=
  isOpen_lt ((continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const).norm
    continuous_const

/-- For any $\delta > 0$, `Matrix.stiefelMatrixSet n k` is contained in
`stiefelNeighborhood n k δ`. -/
theorem stiefelMatrixSet_subset_stiefelNeighborhood (n k : Type*) [Fintype n] [Fintype k]
    [DecidableEq k] {δ : ℝ} (hδ : 0 < δ) :
    Matrix.stiefelMatrixSet n k ⊆ stiefelNeighborhood n k δ := fun P hP ↦ by
  rw [mem_stiefelNeighborhood_iff,
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP), sub_self, norm_zero]
  exact hδ

/-- Any function differentiable on `stiefelNeighborhood n k δ` with $\delta > 0$ is differentiable
at every point of `Matrix.stiefelMatrixSet n k`. -/
theorem differentiableAt_of_differentiableOn_stiefelNeighborhood {n k E : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Matrix n k ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hg : DifferentiableOn ℝ g (stiefelNeighborhood n k δ))
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    DifferentiableAt ℝ g P :=
  (hg P (stiefelMatrixSet_subset_stiefelNeighborhood n k hδ hP)).differentiableAt
    ((isOpen_stiefelNeighborhood n k δ).mem_nhds
      (stiefelMatrixSet_subset_stiefelNeighborhood n k hδ hP))

/-- The positive semidefinite selector subset
$\mathbb{O}_{D+}^{n \times k} = \{P \in \mathbb{O}^{n \times k} \mid P^\top D \succeq 0\}$
associated with a selector matrix $D \in \mathbb{R}^{n \times k}$. -/
def stiefelPosSelectorSet {n k : Type*} [Fintype n] [DecidableEq k] (D : Matrix n k ℝ) :
    Set (Matrix n k ℝ) :=
  {P : Matrix n k ℝ | P ∈ Matrix.stiefelMatrixSet n k ∧ (Pᵀ * D).PosSemidef}

/-- Definitional expansion of `stiefelPosSelectorSet`. -/
theorem stiefelPosSelectorSet_def {n k : Type*} [Fintype n] [DecidableEq k] (D : Matrix n k ℝ) :
    stiefelPosSelectorSet D =
      {P : Matrix n k ℝ | P ∈ Matrix.stiefelMatrixSet n k ∧ (Pᵀ * D).PosSemidef} := rfl

/-- Membership in `stiefelPosSelectorSet D` holds iff $P \in \mathbb{O}^{n \times k}$ and
$P^\top D$ is positive semidefinite. -/
@[simp, grind =]
theorem mem_stiefelPosSelectorSet_iff {n k : Type*} [Fintype n] [DecidableEq k]
    {D P : Matrix n k ℝ} :
    P ∈ stiefelPosSelectorSet D ↔ P ∈ Matrix.stiefelMatrixSet n k ∧ (Pᵀ * D).PosSemidef :=
  Iff.rfl

/-- Every matrix in `stiefelPosSelectorSet D` belongs to `Matrix.stiefelMatrixSet n k`. -/
theorem stiefelPosSelectorSet_subset_stiefelMatrixSet {n k : Type*} [Fintype n] [DecidableEq k]
    (D : Matrix n k ℝ) : stiefelPosSelectorSet D ⊆ Matrix.stiefelMatrixSet n k :=
  fun _ h ↦ h.1

/-- For the zero selector matrix, `stiefelPosSelectorSet 0` coincides with the full Stiefel
manifold `Matrix.stiefelMatrixSet n k`. -/
@[simp]
theorem stiefelPosSelectorSet_zero (n k : Type*) [Fintype n] [DecidableEq k] :
    stiefelPosSelectorSet (0 : Matrix n k ℝ) = Matrix.stiefelMatrixSet n k := by
  ext P
  simp [Matrix.PosSemidef.zero]

/-- The positive semidefinite selector subset `stiefelPosSelectorSet D` is closed. -/
theorem isClosed_stiefelPosSelectorSet {n k : Type*} [Fintype n] [Finite k] [DecidableEq k]
    (D : Matrix n k ℝ) : IsClosed (stiefelPosSelectorSet D) := by
  have : Fintype k := Fintype.ofFinite k
  have hpsd_eq : {M : Matrix k k ℝ | M.PosSemidef} =
      {M : Matrix k k ℝ | Mᵀ = M} ∩ ⋂ x : k → ℝ, {M : Matrix k k ℝ | 0 ≤ x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  have hpsd_closed : IsClosed {M : Matrix k k ℝ | M.PosSemidef} := by
    rw [hpsd_eq]
    refine IsClosed.inter (isClosed_eq continuous_id.matrix_transpose continuous_id)
      (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  rw [stiefelPosSelectorSet_def, Set.ofPred_and]
  exact (Matrix.isClosed_stiefelMatrixSet n k).inter
    (hpsd_closed.preimage (continuous_id.matrix_transpose.matrix_mul continuous_const))

/-- The positive semidefinite selector subset `stiefelPosSelectorSet D` is compact. -/
theorem isCompact_stiefelPosSelectorSet {n k : Type*} [Fintype n] [Finite k] [DecidableEq k]
    (D : Matrix n k ℝ) : IsCompact (stiefelPosSelectorSet D) :=
  (Matrix.isCompact_stiefelMatrixSet n k).of_isClosed_subset
    (isClosed_stiefelPosSelectorSet D) (stiefelPosSelectorSet_subset_stiefelMatrixSet D)

private lemma mul_mem_stiefelMatrixSet {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1) : P * Q ∈ Matrix.stiefelMatrixSet n k := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ,
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP),
    Matrix.one_mul, hQ]

private lemma mem_stiefelMatrixSet_of_mul_orthogonal {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {P : Matrix n k ℝ} {Q : Matrix k k ℝ} (hQ : Qᵀ * Q = 1)
    (hPQ : P * Q ∈ Matrix.stiefelMatrixSet n k) : P ∈ Matrix.stiefelMatrixSet n k := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose, hQr]
  simpa only [Matrix.mul_assoc, hQr, Matrix.mul_one] using mul_mem_stiefelMatrixSet hPQ hQt

/-- Every Stiefel matrix $P \in \mathbb{O}^{n \times k}$ admits an orthogonal alignment factor
$Q \in \mathbb{O}^{k \times k}$ such that $P Q \in \mathbb{O}_{D+}^{n \times k}$. -/
theorem exists_orthogonal_mul_mem_stiefelPosSelectorSet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (D : Matrix n k ℝ) {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) :
    ∃ Q : Matrix k k ℝ, Qᵀ * Q = 1 ∧ P * Q ∈ stiefelPosSelectorSet D := by
  obtain ⟨Q, hQ, hPSD⟩ := Matrix.exists_orthogonal_posSemidef_mul (Dᵀ * P)
  refine ⟨Q, hQ, mul_mem_stiefelMatrixSet hP hQ, ?_⟩
  have heq : (P * Q)ᵀ * D = (Dᵀ * P * Q)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [heq]
  exact hPSD.transpose

/-- Polar trace maximization on `stiefelPosSelectorSet D`: if $Q^\top Q = I_k$ and
$P Q \in \mathbb{O}_{D+}^{n \times k}$, then $\mathrm{tr}(P^\top D) \le \mathrm{tr}((P Q)^\top D)$.
-/
theorem trace_transpose_mul_le_of_mem_stiefelPosSelectorSet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {D P : Matrix n k ℝ} {Q : Matrix k k ℝ}
    (hQ : Qᵀ * Q = 1) (hPQ : P * Q ∈ stiefelPosSelectorSet D) :
    (Pᵀ * D).trace ≤ ((P * Q)ᵀ * D).trace := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have htr : (Pᵀ * D).trace = (((P * Q)ᵀ * D) * Q).trace := by
    calc (Pᵀ * D).trace = ((Q * Qᵀ) * (Pᵀ * D)).trace := by rw [hQr, Matrix.one_mul]
      _ = (Q * ((P * Q)ᵀ * D)).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (((P * Q)ᵀ * D) * Q).trace := Matrix.trace_mul_comm Q _
  rw [htr]
  exact hPQ.2.trace_mul_le_of_transpose_mul_eq_one hQ

/-- Absolute-value polar trace bound on `stiefelPosSelectorSet D`: if $Q^\top Q = I_k$ and
$P Q \in \mathbb{O}_{D+}^{n \times k}$, then
$|\mathrm{tr}(P^\top D)| \le \mathrm{tr}((P Q)^\top D)$. -/
theorem abs_trace_transpose_mul_le_of_mem_stiefelPosSelectorSet {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {D P : Matrix n k ℝ} {Q : Matrix k k ℝ}
    (hQ : Qᵀ * Q = 1) (hPQ : P * Q ∈ stiefelPosSelectorSet D) :
    |(Pᵀ * D).trace| ≤ ((P * Q)ᵀ * D).trace := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have htr : (Pᵀ * D).trace = (((P * Q)ᵀ * D) * Q).trace := by
    calc (Pᵀ * D).trace = ((Q * Qᵀ) * (Pᵀ * D)).trace := by rw [hQr, Matrix.one_mul]
      _ = (Q * ((P * Q)ᵀ * D)).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (((P * Q)ᵀ * D) * Q).trace := Matrix.trace_mul_comm Q _
  rw [htr]
  exact hPQ.2.abs_trace_mul_le_of_transpose_mul_eq_one hQ

/-- Equality characterization for polar trace maximization on `stiefelPosSelectorSet D`: under
$Q^\top Q = I_k$ and $P Q \in \mathbb{O}_{D+}^{n \times k}$, the equality
$\mathrm{tr}(P^\top D) = \mathrm{tr}((P Q)^\top D)$ holds if and only if
$P \in \mathbb{O}_{D+}^{n \times k}$. -/
theorem trace_transpose_mul_eq_iff_mem_stiefelPosSelectorSet {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {D P : Matrix n k ℝ} {Q : Matrix k k ℝ}
    (hQ : Qᵀ * Q = 1) (hPQ : P * Q ∈ stiefelPosSelectorSet D) :
    (Pᵀ * D).trace = ((P * Q)ᵀ * D).trace ↔ P ∈ stiefelPosSelectorSet D := by
  have hQr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  refine ⟨fun htr ↦ ⟨mem_stiefelMatrixSet_of_mul_orthogonal hQ hPQ.1, ?_⟩, fun hP_pos ↦ ?_⟩
  · set M : Matrix k k ℝ := (P * Q)ᵀ * D
    have hM_symm : Mᵀ = M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hPQ.2.isHermitian.eq
    have hQM : Q * M = Pᵀ * D := by
      simp only [M, Matrix.transpose_mul, ← Matrix.mul_assoc, hQr, Matrix.one_mul]
    have htr' : (M * Q).trace = M.trace := by
      rw [Matrix.trace_mul_comm, hQM, htr]
    have hMQ : M * Q = M := (hPQ.2.trace_mul_eq_iff_mul_eq_self hQ).mp htr'
    have hQtM : Qᵀ * M = M := by
      have := congrArg Matrix.transpose hMQ
      simpa only [Matrix.transpose_mul, hM_symm] using this
    have hPD_eq : Pᵀ * D = M := by
      calc Pᵀ * D = Q * M := hQM.symm
        _ = Q * (Qᵀ * M) := by rw [hQtM]
        _ = (Q * Qᵀ) * M := (Matrix.mul_assoc Q Qᵀ M).symm
        _ = M := by rw [hQr, Matrix.one_mul]
    exact hPD_eq ▸ hPQ.2
  · have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose, hQr]
    have hPQt_eq : (P * Q) * Qᵀ = P := by rw [Matrix.mul_assoc, hQr, Matrix.mul_one]
    have hPQt : (P * Q) * Qᵀ ∈ stiefelPosSelectorSet D := by
      rw [hPQt_eq]
      exact hP_pos
    have hle1 := trace_transpose_mul_le_of_mem_stiefelPosSelectorSet hQ hPQ
    have hle2 := trace_transpose_mul_le_of_mem_stiefelPosSelectorSet hQt hPQt
    rw [hPQt_eq] at hle2
    exact le_antisymm hle1 hle2

/-- Negated equality characterization on `stiefelPosSelectorSet D`: under $Q^\top Q = I_k$ and
$P Q \in \mathbb{O}_{D+}^{n \times k}$, $-\mathrm{tr}(P^\top D) = \mathrm{tr}((P Q)^\top D)$
holds if and only if $-P \in \mathbb{O}_{D+}^{n \times k}$. -/
theorem neg_trace_transpose_mul_eq_iff_neg_mem_stiefelPosSelectorSet {n k : Type*} [Fintype n]
    [Fintype k] [DecidableEq k] {D P : Matrix n k ℝ} {Q : Matrix k k ℝ}
    (hQ : Qᵀ * Q = 1) (hPQ : P * Q ∈ stiefelPosSelectorSet D) :
    -(Pᵀ * D).trace = ((P * Q)ᵀ * D).trace ↔ -P ∈ stiefelPosSelectorSet D := by
  have hnegQ : (-Q)ᵀ * (-Q) = 1 := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hQ]
  have hnegPQ_eq : (-P) * (-Q) = P * Q := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hnegPQ : (-P) * (-Q) ∈ stiefelPosSelectorSet D := hnegPQ_eq ▸ hPQ
  have hiff := trace_transpose_mul_eq_iff_mem_stiefelPosSelectorSet hnegQ hnegPQ
  rw [hnegPQ_eq, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg] at hiff
  exact hiff

end StiefelSets

/-! ### 2. Euclidean matrix gradients and first-order Stiefel KKT necessity -/

section EuclideanGrad

private lemma real_frobenius_inner_eq_trace {n k : Type*} [Fintype n] [Fintype k]
    (A B : Matrix n k ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- The continuous linear functional $E \mapsto \mathrm{tr}(G^\top E)$ representing the Frobenius
inner product against $G \in \mathbb{R}^{n \times k}$. -/
noncomputable def traceInnerCLM {n k : Type*} [Fintype n] [Fintype k] (G : Matrix n k ℝ) :
    Matrix n k ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ (Gᵀ * E).trace
      map_add' := fun E₁ E₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c E ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ‖G‖ fun E ↦ by
      change ‖(Gᵀ * E).trace‖ ≤ ‖G‖ * ‖E‖
      rw [← real_frobenius_inner_eq_trace, Real.norm_eq_abs]
      exact abs_real_inner_le_norm G E

/-- Definitional expansion of `traceInnerCLM` on an argument `E`. -/
theorem traceInnerCLM_def {n k : Type*} [Fintype n] [Fintype k] (G E : Matrix n k ℝ) :
    traceInnerCLM G E = (Gᵀ * E).trace := rfl

/-- Evaluating `traceInnerCLM G` at `E` computes `(Gᵀ * E).trace`. -/
@[simp, grind =]
theorem traceInnerCLM_apply {n k : Type*} [Fintype n] [Fintype k] (G E : Matrix n k ℝ) :
    traceInnerCLM G E = (Gᵀ * E).trace := rfl

/-- The entrywise Euclidean matrix gradient $\frac{\partial g(P)}{\partial P} \in
\mathbb{R}^{n \times k}$ of $g : \mathbb{R}^{n \times k} \to \mathbb{R}$ at $P$, defined via
`(euclideanGrad g P) i j = fderiv ℝ g P (Matrix.single i j 1)`. -/
noncomputable def euclideanGrad {n k : Type*} [DecidableEq n] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ g P (Matrix.single i j 1)

/-- Definitional expansion of `euclideanGrad`. -/
theorem euclideanGrad_def {n k : Type*} [DecidableEq n] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) :
    euclideanGrad g P = Matrix.of fun i j ↦ fderiv ℝ g P (Matrix.single i j 1) := rfl

/-- Entrywise evaluation of `euclideanGrad`. -/
@[simp, grind =]
theorem euclideanGrad_apply {n k : Type*} [DecidableEq n] [DecidableEq k]
    (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) (i : n) (j : k) :
    euclideanGrad g P i j = fderiv ℝ g P (Matrix.single i j 1) := rfl

private lemma trace_transpose_mul_single {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (G : Matrix n k ℝ) (i : n) (j : k) :
    (Gᵀ * Matrix.single i j (1 : ℝ)).trace = G i j := by
  rw [← real_frobenius_inner_eq_trace, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj'.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [hi'.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Trace duality between `euclideanGrad g P` and `fderiv ℝ g P`: for every perturbation matrix
$E \in \mathbb{R}^{n \times k}$, $\mathrm{tr}((\nabla g(P))^\top E) = Dg(P)[E]$. -/
theorem trace_transpose_euclideanGrad_mul {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (g : Matrix n k ℝ → ℝ) (P E : Matrix n k ℝ) :
    ((euclideanGrad g P)ᵀ * E).trace = fderiv ℝ g P E := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single E]
  rw [map_sum]
  simp_rw [map_sum]
  have hterm : ∀ (i : n) (j : k),
      fderiv ℝ g P (Matrix.single i j (E i j)) = euclideanGrad g P i j * E i j := fun i j ↦ by
    have hsingle : Matrix.single i j (E i j) = E i j • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hmap : fderiv ℝ g P (E i j • Matrix.single i j (1 : ℝ)) =
        E i j • fderiv ℝ g P (Matrix.single i j (1 : ℝ)) :=
      (fderiv ℝ g P).map_smul (E i j) (Matrix.single i j (1 : ℝ))
    rw [hsingle, hmap, smul_eq_mul, mul_comm, euclideanGrad_apply]
  simp_rw [hterm, ← Matrix.frobenius_real_inner_eq_sum_mul, real_frobenius_inner_eq_trace]

/-- Identification of `euclideanGrad g P` from any Fréchet derivative represented in trace inner
product form $L(E) = \mathrm{tr}(G^\top E)$. -/
theorem euclideanGrad_eq_of_hasFDerivAt {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] {g : Matrix n k ℝ → ℝ} {L : Matrix n k ℝ →L[ℝ] ℝ} {P G : Matrix n k ℝ}
    (hL : HasFDerivAt g L P) (hG : ∀ E, L E = (Gᵀ * E).trace) :
    DifferentiableAt ℝ g P ∧ euclideanGrad g P = G := by
  have hf : fderiv ℝ g P = L := hL.fderiv
  refine ⟨hL.differentiableAt, ?_⟩
  ext i j
  rw [euclideanGrad_apply, hf, hG, trace_transpose_mul_single]

/-- The Euclidean matrix gradient of a constant function is zero. -/
@[simp]
theorem euclideanGrad_const {n k : Type*} [DecidableEq n] [DecidableEq k]
    (c : ℝ) (P : Matrix n k ℝ) : euclideanGrad (fun _ ↦ c) P = 0 := by
  ext i j
  have hf : fderiv ℝ (fun _ : Matrix n k ℝ ↦ c) P = 0 := (hasFDerivAt_const c P).fderiv
  rw [euclideanGrad_apply, hf, zero_apply, Matrix.zero_apply]

/-- Additivity of `euclideanGrad` for differentiable matrix functions. -/
theorem euclideanGrad_add {n k : Type*} [Finite n] [Finite k] [DecidableEq n] [DecidableEq k]
    {g₁ g₂ : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ P) (hg₂ : DifferentiableAt ℝ g₂ P) :
    euclideanGrad (fun Q ↦ g₁ Q + g₂ Q) P = euclideanGrad g₁ P + euclideanGrad g₂ P := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype k := Fintype.ofFinite k
  have hf : fderiv ℝ (fun Q ↦ g₁ Q + g₂ Q) P = fderiv ℝ g₁ P + fderiv ℝ g₂ P :=
    (hg₁.hasFDerivAt.fun_add hg₂.hasFDerivAt).fderiv
  ext i j
  rw [euclideanGrad_apply, hf, add_apply, Matrix.add_apply,
    euclideanGrad_apply, euclideanGrad_apply]

/-- Subtraction rule for `euclideanGrad` on differentiable matrix functions. -/
theorem euclideanGrad_sub {n k : Type*} [Finite n] [Finite k] [DecidableEq n] [DecidableEq k]
    {g₁ g₂ : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ P) (hg₂ : DifferentiableAt ℝ g₂ P) :
    euclideanGrad (fun Q ↦ g₁ Q - g₂ Q) P = euclideanGrad g₁ P - euclideanGrad g₂ P := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype k := Fintype.ofFinite k
  have hf : fderiv ℝ (fun Q ↦ g₁ Q - g₂ Q) P = fderiv ℝ g₁ P - fderiv ℝ g₂ P :=
    (hg₁.hasFDerivAt.fun_sub hg₂.hasFDerivAt).fderiv
  ext i j
  rw [euclideanGrad_apply, hf, sub_apply, Matrix.sub_apply,
    euclideanGrad_apply, euclideanGrad_apply]

/-- Scalar homogeneity of `euclideanGrad`. -/
@[simp]
theorem euclideanGrad_smul {n k : Type*} [Finite n] [Finite k] [DecidableEq n] [DecidableEq k]
    (c : ℝ) (g : Matrix n k ℝ → ℝ) (P : Matrix n k ℝ) :
    euclideanGrad (fun Q ↦ c * g Q) P = c • euclideanGrad g P := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype k := Fintype.ofFinite k
  have hf : fderiv ℝ (fun Q ↦ c * g Q) P = c • fderiv ℝ g P := by
    have h := congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (E := Matrix n k ℝ) (F := ℝ) (f := g) c) P
    change fderiv ℝ (fun Q ↦ c * g Q) P = c • fderiv ℝ g P at h
    exact h
  ext i j
  rw [euclideanGrad_apply, hf, smul_apply, Matrix.smul_apply, euclideanGrad_apply]

/-- Finite-sum linearity of `euclideanGrad`. -/
theorem euclideanGrad_finset_sum {ι n k : Type*} [Finite n] [Finite k] [DecidableEq n]
    [DecidableEq k] (s : Finset ι) {g : ι → Matrix n k ℝ → ℝ} {P : Matrix n k ℝ}
    (hg : ∀ r ∈ s, DifferentiableAt ℝ (g r) P) :
    euclideanGrad (fun Q ↦ ∑ r ∈ s, g r Q) P = ∑ r ∈ s, euclideanGrad (g r) P := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype k := Fintype.ofFinite k
  have hf : fderiv ℝ (fun Q ↦ ∑ r ∈ s, g r Q) P = ∑ r ∈ s, fderiv ℝ (g r) P :=
    (HasFDerivAt.fun_sum fun r hr ↦ (hg r hr).hasFDerivAt).fderiv
  ext i j
  rw [euclideanGrad_apply, hf, sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ rfl

/-- Multivariable chain rule for `euclideanGrad` along a finite tuple of differentiable scalar
functions $T_0 : \mathbb{R}^{n \times k} \to \mathbb{R}^\iota$ composed with a differentiable
outer function $\psi : \mathbb{R}^\iota \to \mathbb{R}$. -/
theorem euclideanGrad_comp_pi {ι n k : Type*} [Fintype ι] [DecidableEq ι] [Finite n] [Finite k]
    [DecidableEq n] [DecidableEq k] {T₀ : Matrix n k ℝ → ι → ℝ} {ψ : (ι → ℝ) → ℝ}
    {P : Matrix n k ℝ} (hT₀ : ∀ r, DifferentiableAt ℝ (fun Q ↦ T₀ Q r) P)
    (hψ : DifferentiableAt ℝ ψ (T₀ P)) :
    DifferentiableAt ℝ (ψ ∘ T₀) P ∧
      euclideanGrad (ψ ∘ T₀) P =
        ∑ r : ι, fderiv ℝ ψ (T₀ P) (Pi.single r 1) • euclideanGrad (fun Q ↦ T₀ Q r) P := by
  have : Fintype n := Fintype.ofFinite n
  have : Fintype k := Fintype.ofFinite k
  have hT₀_fderiv : HasFDerivAt T₀ (ContinuousLinearMap.pi fun r ↦ fderiv ℝ (fun Q ↦ T₀ Q r) P)
      P := hasFDerivAt_pi.mpr fun r ↦ (hT₀ r).hasFDerivAt
  have hcomp_fderiv := hψ.hasFDerivAt.comp P hT₀_fderiv
  have hf : fderiv ℝ (ψ ∘ T₀) P =
      (fderiv ℝ ψ (T₀ P)).comp (ContinuousLinearMap.pi fun r ↦ fderiv ℝ (fun Q ↦ T₀ Q r) P) :=
    hcomp_fderiv.fderiv
  refine ⟨hcomp_fderiv.differentiableAt, ?_⟩
  ext i j
  rw [euclideanGrad_apply, hf, ContinuousLinearMap.comp_apply, Matrix.sum_apply]
  set v : ι → ℝ := fun r ↦ fderiv ℝ (fun Q ↦ T₀ Q r) P (Matrix.single i j 1)
  have hpi : (ContinuousLinearMap.pi fun r ↦ fderiv ℝ (fun Q ↦ T₀ Q r) P) (Matrix.single i j 1) =
      v := rfl
  have hv_eq : v = ∑ r : ι, v r • Pi.single r (1 : ℝ) := by
    ext s
    simp [Pi.single_apply]
  rw [hpi, hv_eq, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, mul_comm,
    euclideanGrad_apply]

/-! #### Concrete Fréchet derivatives and Euclidean gradients of matrix trace polynomials -/

private noncomputable def mulLeftRightMatrixCLM {k : Type*} [Fintype k]
    (L R : Matrix k k ℝ) : Matrix k k ℝ →L[ℝ] Matrix k k ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ L * X * R
      map_add' := fun X₁ X₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun X ↦ by
      change ‖L * X * R‖ ≤ ‖L‖ * ‖R‖ * ‖X‖
      calc ‖L * X * R‖ ≤ ‖L * X‖ * ‖R‖ := Matrix.frobenius_norm_mul (L * X) R
        _ ≤ (‖L‖ * ‖X‖) * ‖R‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul L X) (norm_nonneg R)
        _ = ‖L‖ * ‖R‖ * ‖X‖ := by ring

@[simp]
private lemma mulLeftRightMatrixCLM_apply {k : Type*} [Fintype k] (L R X : Matrix k k ℝ) :
    mulLeftRightMatrixCLM L R X = L * X * R := rfl

private lemma hasFDerivAt_self_pow {k : Type*} [Fintype k] [DecidableEq k] (X₀ : Matrix k k ℝ) :
    ∀ m : ℕ, HasFDerivAt (fun X : Matrix k k ℝ ↦ X ^ m)
      (∑ j ∈ Finset.range m, mulLeftRightMatrixCLM (X₀ ^ j) (X₀ ^ (m - 1 - j))) X₀
  | 0 => by
      have hc : HasFDerivAt (fun _ : Matrix k k ℝ ↦ (1 : Matrix k k ℝ))
          (0 : Matrix k k ℝ →L[ℝ] Matrix k k ℝ) X₀ :=
        hasFDerivAt_const (1 : Matrix k k ℝ) X₀
      have hsum0 :
          (∑ j ∈ Finset.range 0, mulLeftRightMatrixCLM (X₀ ^ j) (X₀ ^ (0 - 1 - j))) = 0 :=
        Finset.sum_empty
      rw [hsum0]
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ (pow_zero X).symm)
  | m + 1 => by
      set D_m : Matrix k k ℝ →L[ℝ] Matrix k k ℝ :=
        ∑ j ∈ Finset.range m, mulLeftRightMatrixCLM (X₀ ^ j) (X₀ ^ (m - 1 - j))
      set D_succ : Matrix k k ℝ →L[ℝ] Matrix k k ℝ :=
        ∑ j ∈ Finset.range (m + 1), mulLeftRightMatrixCLM (X₀ ^ j) (X₀ ^ (m + 1 - 1 - j))
      have ih : HasFDerivAt (fun X : Matrix k k ℝ ↦ X ^ m) D_m X₀ := hasFDerivAt_self_pow X₀ m
      have ho_m := hasFDerivAt_iff_isLittleO_nhds_zero.mp ih
      change HasFDerivAt (fun X : Matrix k k ℝ ↦ X ^ (m + 1)) D_succ X₀
      refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
      have hD_succ_eq : ∀ H : Matrix k k ℝ, D_succ H = D_m H * X₀ + X₀ ^ m * H := fun H ↦ by
        simp only [D_succ, D_m, Finset.sum_range_succ, add_apply, sum_apply,
          mulLeftRightMatrixCLM_apply, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
          Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsub : m - 1 - j + 1 = m - j := by
          have := Finset.mem_range.mp hj
          omega
        rw [← hsub, pow_succ, ← Matrix.mul_assoc]
      refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
      set C₁ : ℝ := ‖X₀‖ + 1
      have hC₁_pos : 0 < C₁ := by positivity
      have hev₁ := ho_m.bound (show 0 < ε / (2 * C₁) from div_pos hε (by positivity))
      set C₂ : ℝ := ∑ j ∈ Finset.range m, ‖X₀ ^ j‖ * ‖X₀ ^ (m - 1 - j)‖ + 1
      have hC₂_pos : 0 < C₂ := by positivity
      have hD_m_bound : ∀ H : Matrix k k ℝ, ‖D_m H‖ ≤ (C₂ - 1) * ‖H‖ := fun H ↦ by
        simp only [D_m, C₂, add_sub_cancel_right, sum_apply, mulLeftRightMatrixCLM_apply,
          Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        calc ‖X₀ ^ j * H * X₀ ^ (m - 1 - j)‖
            ≤ ‖X₀ ^ j * H‖ * ‖X₀ ^ (m - 1 - j)‖ := Matrix.frobenius_norm_mul _ _
          _ ≤ (‖X₀ ^ j‖ * ‖H‖) * ‖X₀ ^ (m - 1 - j)‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
          _ = ‖X₀ ^ j‖ * ‖X₀ ^ (m - 1 - j)‖ * ‖H‖ := by ring
      have hev₂ : ∀ᶠ H : Matrix k k ℝ in nhds 0,
          ‖H‖ < min 1 ((ε / 2) / C₂) :=
        Metric.eventually_nhds_iff.mpr ⟨min 1 ((ε / 2) / C₂),
          lt_min one_pos (div_pos (half_pos hε) hC₂_pos),
          fun H hH ↦ by simpa only [dist_zero_right] using hH⟩
      filter_upwards [hev₁, hev₂] with H hH₁ hH₂
      obtain ⟨hH_lt1, hH_lt2⟩ := lt_min_iff.mp hH₂
      set R : Matrix k k ℝ := (X₀ + H) ^ m - X₀ ^ m - D_m H
      have hid : (X₀ + H) ^ (m + 1) - X₀ ^ (m + 1) - D_succ H = R * (X₀ + H) + D_m H * H := by
        have hpow_m : (X₀ + H) ^ m = X₀ ^ m + D_m H + R := by
          simp only [R]; abel
        rw [pow_succ (X₀ + H) m, pow_succ X₀ m, hD_succ_eq, hpow_m]
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      change ‖(X₀ + H) ^ (m + 1) - X₀ ^ (m + 1) - D_succ H‖ ≤ ε * ‖H‖
      rw [hid]
      have hR_bound : ‖R * (X₀ + H)‖ ≤ (ε / 2) * ‖H‖ := by
        have hXH : ‖X₀ + H‖ ≤ C₁ := by
          calc ‖X₀ + H‖ ≤ ‖X₀‖ + ‖H‖ := norm_add_le X₀ H
            _ ≤ ‖X₀‖ + 1 := by linarith
            _ = C₁ := rfl
        calc ‖R * (X₀ + H)‖ ≤ ‖R‖ * ‖X₀ + H‖ := Matrix.frobenius_norm_mul R (X₀ + H)
          _ ≤ (ε / (2 * C₁) * ‖H‖) * C₁ :=
              mul_le_mul hH₁ hXH (norm_nonneg _) (by positivity)
          _ = (ε / 2) * ‖H‖ := by field_simp [hC₁_pos.ne']
      have hDH_bound : ‖D_m H * H‖ ≤ (ε / 2) * ‖H‖ := by
        have hle_C₂ : (C₂ - 1) * ‖H‖ ≤ ε / 2 := by
          have h1 : C₂ * ‖H‖ ≤ ε / 2 := ((lt_div_iff₀' hC₂_pos).mp hH_lt2).le
          nlinarith [norm_nonneg H]
        calc ‖D_m H * H‖ ≤ ‖D_m H‖ * ‖H‖ := Matrix.frobenius_norm_mul (D_m H) H
          _ ≤ ((C₂ - 1) * ‖H‖) * ‖H‖ :=
              mul_le_mul_of_nonneg_right (hD_m_bound H) (norm_nonneg H)
          _ ≤ (ε / 2) * ‖H‖ := mul_le_mul_of_nonneg_right hle_C₂ (norm_nonneg H)
      calc ‖R * (X₀ + H) + D_m H * H‖
          ≤ ‖R * (X₀ + H)‖ + ‖D_m H * H‖ := norm_add_le _ _
        _ ≤ (ε / 2) * ‖H‖ + (ε / 2) * ‖H‖ := add_le_add hR_bound hDH_bound
        _ = ε * ‖H‖ := by ring

private lemma hasFDerivAt_trace_matrix_pow {n k : Type*} [Finite n] [Fintype k] [DecidableEq k]
    {M : Matrix n k ℝ → Matrix k k ℝ}
    {M' : Matrix n k ℝ →L[ℝ] Matrix k k ℝ} {P : Matrix n k ℝ}
    (hM : HasFDerivAt M M' P) {m : ℕ} (hm : 1 ≤ m) :
    HasFDerivAt (fun Q ↦ ((M Q) ^ m).trace)
      (traceInnerCLM ((m : ℝ) • ((M P) ^ (m - 1))ᵀ) ∘SL M') P := by
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  have htr : HasFDerivAt (fun X : Matrix k k ℝ ↦ X.trace) (traceInnerCLM (1 : Matrix k k ℝ))
      (M P ^ (d + 1)) := by
    refine (traceInnerCLM (1 : Matrix k k ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [traceInnerCLM_apply, Matrix.transpose_one, Matrix.one_mul]
  have hcomp := (htr.comp (M P) (hasFDerivAt_self_pow (M P) (d + 1))).comp P hM
  refine hcomp.congr_fderiv ?_
  ext E
  change ((1 : Matrix k k ℝ)ᵀ *
      (∑ j ∈ Finset.range (d + 1),
        mulLeftRightMatrixCLM ((M P) ^ j) ((M P) ^ (d + 1 - 1 - j))) (M' E)).trace =
    ((((d + 1 : ℕ) : ℝ) • ((M P) ^ (d + 1 - 1))ᵀ)ᵀ * M' E).trace
  rw [Nat.add_sub_cancel, Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.trace_smul, sum_apply, Matrix.trace_sum,
    smul_eq_mul]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (mulLeftRightMatrixCLM ((M P) ^ j) ((M P) ^ (d - j)) (M' E)).trace =
        ((M P) ^ d * M' E).trace := by
    intro j hj
    have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mulLeftRightMatrixCLM_apply, Matrix.trace_mul_comm _ ((M P) ^ (d - j)),
      ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hj_le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Fréchet derivative of $P \mapsto \mathrm{tr}(P^\top D)$ on $\mathbb{R}^{n \times k}$. -/
theorem hasFDerivAt_trace_transpose_mul {n k : Type*} [Fintype n] [Fintype k]
    (D P : Matrix n k ℝ) :
    HasFDerivAt (fun Q ↦ (Qᵀ * D).trace) (traceInnerCLM D) P := by
  refine (traceInnerCLM D).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Q ↦ ?_)
  dsimp only
  rw [traceInnerCLM_apply, ← Matrix.trace_transpose (Qᵀ * D), Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The Euclidean matrix gradient of $P \mapsto \mathrm{tr}(P^\top D)$ is $D$. -/
@[simp]
theorem euclideanGrad_trace_transpose_mul {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (D P : Matrix n k ℝ) :
    euclideanGrad (fun Q ↦ (Qᵀ * D).trace) P = D :=
  (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_trace_transpose_mul D P)
    (traceInnerCLM_apply D)).2

private noncomputable def transposeMulCLM {n k : Type*} [Fintype n] [Fintype k]
    (D : Matrix n k ℝ) : Matrix n k ℝ →L[ℝ] Matrix k k ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ Eᵀ * D
      map_add' := fun E₁ E₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mul]
      map_smul' := fun c E ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul, RingHom.id_apply] }
    ‖D‖ fun E ↦ by
      change ‖Eᵀ * D‖ ≤ ‖D‖ * ‖E‖
      calc ‖Eᵀ * D‖ ≤ ‖Eᵀ‖ * ‖D‖ := Matrix.frobenius_norm_mul Eᵀ D
        _ = ‖D‖ * ‖E‖ := by rw [Matrix.frobenius_norm_transpose, mul_comm]

@[simp]
private lemma transposeMulCLM_apply {n k : Type*} [Fintype n] [Fintype k]
    (D E : Matrix n k ℝ) : transposeMulCLM D E = Eᵀ * D := rfl

/-- Fréchet derivative of $P \mapsto \mathrm{tr}((P^\top D)^m)$ for $m \ge 1$. -/
theorem hasFDerivAt_trace_transpose_mul_pow {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (D P : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    HasFDerivAt (fun Q ↦ ((Qᵀ * D) ^ m).trace)
      (traceInnerCLM ((m : ℝ) • (D * (Pᵀ * D) ^ (m - 1)))) P := by
  have hPD : HasFDerivAt (fun Q ↦ Qᵀ * D) (transposeMulCLM D) P :=
    (transposeMulCLM D).hasFDerivAt
  refine (hasFDerivAt_trace_matrix_pow hPD hm).congr_fderiv ?_
  ext E
  rw [ContinuousLinearMap.comp_apply, traceInnerCLM_apply, traceInnerCLM_apply,
    transposeMulCLM_apply, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  congr 1
  calc ((Pᵀ * D) ^ (m - 1) * (Eᵀ * D)).trace
      = (((Pᵀ * D) ^ (m - 1) * Eᵀ) * D).trace := by rw [Matrix.mul_assoc]
    _ = (D * ((Pᵀ * D) ^ (m - 1) * Eᵀ)).trace :=
        Matrix.trace_mul_comm ((Pᵀ * D) ^ (m - 1) * Eᵀ) D
    _ = ((D * (Pᵀ * D) ^ (m - 1)) * Eᵀ).trace := by rw [Matrix.mul_assoc]
    _ = (((D * (Pᵀ * D) ^ (m - 1)) * Eᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (E * (D * (Pᵀ * D) ^ (m - 1))ᵀ).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = ((D * (Pᵀ * D) ^ (m - 1))ᵀ * E).trace := Matrix.trace_mul_comm E _

/-- The Euclidean matrix gradient of $P \mapsto \mathrm{tr}((P^\top D)^m)$ ($m \ge 1$) is
$m D (P^\top D)^{m - 1}$. -/
theorem euclideanGrad_trace_transpose_mul_pow {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (D P : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    euclideanGrad (fun Q ↦ ((Qᵀ * D) ^ m).trace) P =
      (m : ℝ) • (D * (Pᵀ * D) ^ (m - 1)) :=
  (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_trace_transpose_mul_pow D P hm)
    (traceInnerCLM_apply _)).2

private noncomputable def quadDerivCLM {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) : Matrix n k ℝ →L[ℝ] Matrix k k ℝ :=
  LinearMap.mkContinuous
    { toFun := fun E ↦ Pᵀ * A * E + Eᵀ * A * P
      map_add' := fun E₁ E₂ ↦ by
        rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul]
        abel
      map_smul' := fun c E ↦ by
        rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
          ← smul_add, RingHom.id_apply] }
    (2 * ‖A‖ * ‖P‖) fun E ↦ by
      change ‖Pᵀ * A * E + Eᵀ * A * P‖ ≤ 2 * ‖A‖ * ‖P‖ * ‖E‖
      have h1 : ‖Pᵀ * A * E‖ ≤ ‖A‖ * ‖P‖ * ‖E‖ := by
        calc ‖Pᵀ * A * E‖ ≤ ‖Pᵀ * A‖ * ‖E‖ := Matrix.frobenius_norm_mul _ E
          _ ≤ (‖Pᵀ‖ * ‖A‖) * ‖E‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Pᵀ A) (norm_nonneg E)
          _ = ‖A‖ * ‖P‖ * ‖E‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      have h2 : ‖Eᵀ * A * P‖ ≤ ‖A‖ * ‖P‖ * ‖E‖ := by
        calc ‖Eᵀ * A * P‖ ≤ ‖Eᵀ * A‖ * ‖P‖ := Matrix.frobenius_norm_mul _ P
          _ ≤ (‖Eᵀ‖ * ‖A‖) * ‖P‖ :=
              mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Eᵀ A) (norm_nonneg P)
          _ = ‖A‖ * ‖P‖ * ‖E‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      calc ‖Pᵀ * A * E + Eᵀ * A * P‖
          ≤ ‖Pᵀ * A * E‖ + ‖Eᵀ * A * P‖ := norm_add_le _ _
        _ ≤ 2 * ‖A‖ * ‖P‖ * ‖E‖ := by linarith

@[simp]
private lemma quadDerivCLM_apply {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (P E : Matrix n k ℝ) :
    quadDerivCLM A P E = Pᵀ * A * E + Eᵀ * A * P := rfl

private lemma hasFDerivAt_quad_matrix {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (P : Matrix n k ℝ) :
    HasFDerivAt (fun Q : Matrix n k ℝ ↦ Qᵀ * A * Q) (quadDerivCLM A P) P := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  by_cases hA0 : ‖A‖ = 0
  · refine Filter.Eventually.of_forall fun E ↦ ?_
    change ‖(P + E)ᵀ * A * (P + E) - Pᵀ * A * P - (Pᵀ * A * E + Eᵀ * A * P)‖ ≤ ε * ‖E‖
    have hA_eq : A = 0 := norm_eq_zero.mp hA0
    rw [hA_eq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, norm_zero]
    positivity
  · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
    refine Metric.eventually_nhds_iff.mpr ⟨ε / ‖A‖, div_pos hε hA_pos, fun E hE ↦ ?_⟩
    change ‖(P + E)ᵀ * A * (P + E) - Pᵀ * A * P - (Pᵀ * A * E + Eᵀ * A * P)‖ ≤ ε * ‖E‖
    have hexp : (P + E)ᵀ * A * (P + E) - Pᵀ * A * P - (Pᵀ * A * E + Eᵀ * A * P) =
        Eᵀ * A * E := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hexp]
    have hlt : ‖E‖ < ε / ‖A‖ := by simpa [dist_zero_right] using hE
    calc ‖Eᵀ * A * E‖ ≤ ‖Eᵀ * A‖ * ‖E‖ := Matrix.frobenius_norm_mul (Eᵀ * A) E
      _ ≤ (‖Eᵀ‖ * ‖A‖) * ‖E‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Eᵀ A) (norm_nonneg E)
      _ = (‖A‖ * ‖E‖) * ‖E‖ := by rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ ε * ‖E‖ :=
          mul_le_mul_of_nonneg_right ((lt_div_iff₀' hA_pos).mp hlt).le (norm_nonneg E)

/-- Fréchet derivative of $P \mapsto \mathrm{tr}((P^\top A P)^m)$ for symmetric $A$ and $m \ge 1$.
-/
theorem hasFDerivAt_trace_quad_pow {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    HasFDerivAt (fun Q ↦ ((Qᵀ * A * Q) ^ m).trace)
      (traceInnerCLM (((2 * m : ℕ) : ℝ) • (A * P * (Pᵀ * A * P) ^ (m - 1)))) P := by
  refine (hasFDerivAt_trace_matrix_pow (hasFDerivAt_quad_matrix A P) hm).congr_fderiv ?_
  ext E
  set S : Matrix k k ℝ := (Pᵀ * A * P) ^ (m - 1)
  have hPAP_symm : (Pᵀ * A * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  have hS_symm : Sᵀ = S := by
    have hpow : ∀ d : ℕ, (((Pᵀ * A * P) ^ d)ᵀ) = (Pᵀ * A * P) ^ d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        conv_lhs => rw [pow_succ]
        rw [Matrix.transpose_mul, hPAP_symm.eq, ih, ← pow_succ']
    exact hpow (m - 1)
  rw [ContinuousLinearMap.comp_apply, traceInnerCLM_apply, traceInnerCLM_apply,
    quadDerivCLM_apply, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have ht1 : (S * (Pᵀ * A * E)).trace = ((A * P * S)ᵀ * E).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_symm, hA.eq]
    simp only [Matrix.mul_assoc]
  have ht2 : (S * (Eᵀ * A * P)).trace = ((A * P * S)ᵀ * E).trace := by
    calc (S * (Eᵀ * A * P)).trace
        = ((S * (Eᵀ * A * P))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Pᵀ * A * E * S).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hA.eq, hS_symm]
          simp only [Matrix.mul_assoc]
      _ = (S * (Pᵀ * A * E)).trace := Matrix.trace_mul_comm _ S
      _ = ((A * P * S)ᵀ * E).trace := ht1
  rw [Matrix.mul_add, Matrix.trace_add, ht1, ht2]
  ring

/-- The Euclidean matrix gradient of $P \mapsto \mathrm{tr}((P^\top A P)^m)$ for symmetric $A$ and
$m \ge 1$ is $2 m A P (P^\top A P)^{m - 1}$. -/
theorem euclideanGrad_trace_quad_pow {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Matrix n k ℝ) {m : ℕ} (hm : 1 ≤ m) :
    euclideanGrad (fun Q ↦ ((Qᵀ * A * Q) ^ m).trace) P =
      ((2 * m : ℕ) : ℝ) • (A * P * (Pᵀ * A * P) ^ (m - 1)) :=
  (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_trace_quad_pow hA P hm)
    (traceInnerCLM_apply _)).2

/-- Fréchet derivative of $P \mapsto \mathrm{tr}(P^\top A P)$ for symmetric $A$. -/
theorem hasFDerivAt_trace_quad {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Matrix n k ℝ) :
    HasFDerivAt (fun Q ↦ (Qᵀ * A * Q).trace) (traceInnerCLM ((2 : ℝ) • (A * P))) P := by
  classical
  have h1 := hasFDerivAt_trace_quad_pow hA P le_rfl
  refine (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Q ↦ by dsimp only; rw [pow_one])).congr_fderiv ?_
  ext E
  rw [traceInnerCLM_apply, traceInnerCLM_apply]
  simp

/-- The Euclidean matrix gradient of $P \mapsto \mathrm{tr}(P^\top A P)$ for symmetric $A$ is
$2 A P$. -/
theorem euclideanGrad_trace_quad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (P : Matrix n k ℝ) :
    euclideanGrad (fun Q ↦ (Qᵀ * A * Q).trace) P = (2 : ℝ) • (A * P) :=
  (euclideanGrad_eq_of_hasFDerivAt (hasFDerivAt_trace_quad hA P)
    (traceInnerCLM_apply _)).2

/-! #### First-order Riemannian KKT necessity on the Stiefel manifold -/

private noncomputable def lineSMulCLM {n k : Type*} [Fintype n] [Fintype k]
    (D : Matrix n k ℝ) : ℝ →L[ℝ] Matrix n k ℝ :=
  LinearMap.mkContinuous
    { toFun := fun t ↦ t • D
      map_add' := fun t₁ t₂ ↦ add_smul t₁ t₂ D
      map_smul' := fun c t ↦ by rw [smul_eq_mul, mul_smul, RingHom.id_apply] }
    ‖D‖ fun t ↦ by
      change ‖t • D‖ ≤ ‖D‖ * ‖t‖
      rw [norm_smul, mul_comm]

private lemma hasFDerivAt_stiefelPolarFactor_curve {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {P D : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (hD : D ∈ Matrix.stiefelTangentSubspace P) :
    HasFDerivAt (fun t : ℝ ↦ Matrix.stiefelPolarFactor (P + t • D)) (lineSMulCLM D) 0 := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_)
  simp_rw [zero_add]
  by_cases hD0 : ‖D‖ = 0
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    change ‖Matrix.stiefelPolarFactor (P + t • D) -
      Matrix.stiefelPolarFactor (P + (0 : ℝ) • D) - t • D‖ ≤ ε * ‖t‖
    have hD_eq : D = 0 := norm_eq_zero.mp hD0
    rw [hD_eq, smul_zero, smul_zero, add_zero, sub_self, sub_zero, norm_zero]
    positivity
  · have hpos : 0 < (1 / 2 : ℝ) * ‖D‖ ^ 2 := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨ε / ((1 / 2 : ℝ) * ‖D‖ ^ 2), div_pos hε hpos,
      fun t ht ↦ ?_⟩
    have htD : t • D ∈ Matrix.stiefelTangentSubspace P := by
      rw [Matrix.mem_stiefelTangentSubspace_iff] at hD ⊢
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hD, smul_zero]
    have hbound := Matrix.norm_stiefelPolarFactor_add_sub_add_le hP htD
    change ‖Matrix.stiefelPolarFactor (P + t • D) -
      Matrix.stiefelPolarFactor (P + (0 : ℝ) • D) - t • D‖ ≤ ε * ‖t‖
    rw [zero_smul, add_zero, Matrix.stiefelPolarFactor_self hP, sub_sub]
    calc ‖Matrix.stiefelPolarFactor (P + t • D) - (P + t • D)‖
        ≤ (1 / 2 : ℝ) * ‖t • D‖ ^ 2 := hbound
      _ = ((1 / 2 : ℝ) * ‖D‖ ^ 2 * ‖t‖) * ‖t‖ := by rw [norm_smul]; ring
      _ ≤ ε * ‖t‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg t)
          have hlt : ‖t‖ < ε / ((1 / 2 : ℝ) * ‖D‖ ^ 2) := by simpa [dist_zero_right] using ht
          exact ((lt_div_iff₀' hpos).mp hlt).le

/-- First-order Riemannian KKT necessity on the Stiefel manifold: if $g$ is differentiable at
$P \in \mathbb{O}^{n \times k}$ and attains a local maximum on $\mathbb{O}^{n \times k}$ at $P$,
then there exists a symmetric multiplier $\Lambda \in \mathbb{R}^{k \times k}$ such that
$\nabla g(P) = P \Lambda$. -/
theorem isLocalMaxOn_stiefelMatrixSet_imp_exists_isSymm_mul {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {g : Matrix n k ℝ → ℝ} {P : Matrix n k ℝ}
    (hP : P ∈ Matrix.stiefelMatrixSet n k) (hg : DifferentiableAt ℝ g P)
    (hmax : IsLocalMaxOn g (Matrix.stiefelMatrixSet n k) P) :
    ∃ Λ : Matrix k k ℝ, Λ.IsSymm ∧ euclideanGrad g P = P * Λ := by
  have horth : euclideanGrad g P ∈ (Matrix.stiefelTangentSubspace P)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro D hD
    rw [real_frobenius_inner_eq_trace, trace_transpose_euclideanGrad_mul]
    set γ : ℝ → Matrix n k ℝ := fun t ↦ Matrix.stiefelPolarFactor (P + t • D)
    have hγ0 : γ 0 = P := by
      simp [γ, Matrix.stiefelPolarFactor_self hP]
    have hγ_fderiv : HasFDerivAt γ (lineSMulCLM D) 0 := hasFDerivAt_stiefelPolarFactor_curve hP hD
    have hP_fderiv : HasFDerivAt g (fderiv ℝ g P) (γ 0) := by
      rw [hγ0]
      exact hg.hasFDerivAt
    have hcomp_deriv : HasDerivAt (g ∘ γ) (fderiv ℝ g P D) 0 := by
      have hcomp := (hP_fderiv.comp 0 hγ_fderiv).hasDerivAt
      exact hcomp.congr_deriv (congrArg (fderiv ℝ g P) (one_smul ℝ D))
    have hγ_mem : ∀ t : ℝ, γ t ∈ Matrix.stiefelMatrixSet n k := fun t ↦ by
      refine Matrix.stiefelPolarFactor_add_mem_stiefelMatrixSet hP ?_
      rw [Matrix.mem_stiefelTangentSubspace_iff] at hD ⊢
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hD, smul_zero]
    have hloc : IsLocalMax (g ∘ γ) 0 := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax
      have hcont : Filter.Tendsto γ (nhds 0) (nhds P) := hγ0 ▸ hγ_fderiv.continuousAt.tendsto
      filter_upwards [hcont hmax] with t ht
      simpa only [Function.comp_apply, hγ0] using ht (hγ_mem t)
    exact hloc.hasDerivAt_eq_zero hcomp_deriv
  rw [Matrix.orthogonal_stiefelTangentSubspace_eq_stiefelNormalSubspace hP,
    Matrix.mem_stiefelNormalSubspace_iff] at horth
  exact horth

end EuclideanGrad

/-! ### 3. Ky Fan top-eigenvalue sum, attainment, and equality rigidity -/

section KyFan

/-- Sum of the $r$ largest eigenvalues $S_r(H) = \sum_{j=0}^{r-1} \lambda_j(H)$ of a real
symmetric matrix $H \in \mathbb{R}^{n \times n}$, counted with multiplicity in nonincreasing
order `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def kyFanTopSum {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (r : ℕ) (hr : r ≤ Fintype.card n) : ℝ :=
  ∑ j : Fin r, hH.eigenvalues₀ (Fin.castLE hr j)

/-- Definitional expansion of `kyFanTopSum`. -/
theorem kyFanTopSum_def {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFanTopSum hH r hr = ∑ j : Fin r, hH.eigenvalues₀ (Fin.castLE hr j) := rfl

/-- Sum of zero top eigenvalues is zero. -/
@[simp]
theorem kyFanTopSum_zero {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) : kyFanTopSum hH 0 (Nat.zero_le _) = 0 := by
  simp [kyFanTopSum_def]

private lemma trace_eq_sum_eigenvalues₀_real {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    M.trace = ∑ j : Fin (Fintype.card m), hM.eigenvalues₀ j := by
  rw [hM.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact hM.eigenvalues_apply_equivOfCardEq j

/-- Frobenius perturbation bound for `kyFanTopSum`:
$|S_r(H_1) - S_r(H_2)| \le r \, |n| \, \|H_1 - H_2\|_{\mathrm{F}}$. -/
theorem abs_kyFanTopSum_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    |kyFanTopSum hH₁ r hr - kyFanTopSum hH₂ r hr| ≤
      (r : ℝ) * (Fintype.card n : ℝ) * ‖H₁ - H₂‖ := by
  rw [kyFanTopSum_def, kyFanTopSum_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin r, |hH₁.eigenvalues₀ (Fin.castLE hr j) - hH₂.eigenvalues₀ (Fin.castLE hr j)|
      ≤ ∑ _ : Fin r, (Fintype.card n : ℝ) * ‖H₁ - H₂‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact hH₁.abs_eigenvalues₀_sub_le_of_entry_le hH₂
          (fun a b ↦ Matrix.norm_apply_le_frobenius_norm (H₁ - H₂) a b) (Fin.castLE hr j)
    _ = (r : ℝ) * (Fintype.card n : ℝ) * ‖H₁ - H₂‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Continuity of `kyFanTopSum` along any continuous family of symmetric matrices. -/
theorem continuous_kyFanTopSum {α n : Type*} [TopologicalSpace α] [Fintype n] [DecidableEq n]
    {H : α → Matrix n n ℝ} (hcont : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    Continuous (fun x ↦ kyFanTopSum (hH x) r hr) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set C : ℝ := (r : ℝ) * (Fintype.card n : ℝ) + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.continuousAt_iff'.mp hcont.continuousAt (ε / C) (div_pos hε hC)]
    with x hx
  rw [Real.dist_eq]
  calc |kyFanTopSum (hH x) r hr - kyFanTopSum (hH x₀) r hr|
      ≤ (r : ℝ) * (Fintype.card n : ℝ) * ‖H x - H x₀‖ :=
        abs_kyFanTopSum_sub_le (hH x) (hH x₀) r hr
    _ ≤ C * dist (H x) (H x₀) := by
        rw [dist_eq_norm]
        have hle : (r : ℝ) * (Fintype.card n : ℝ) ≤ C := by linarith
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma eigenvalues₀_compression_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (hk : Fintype.card k ≤ Fintype.card n)
    (hΩ : (Pᵀ * H * P).IsHermitian) (j : Fin (Fintype.card k)) :
    hΩ.eigenvalues₀ j ≤ hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hPtP : Pᴴ * P = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP)
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hH hPtP
  have hbound := hinter.eigenvaluesInc_le j.rev
  have heq_mat : Pᵀ * H * P = Pᴴ * H * P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr heq_mat hΩ
    (Matrix.isHermitian_conjTranspose_mul_mul P hH)
  rw [← congrFun hcongr j.rev, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hbound
  have hidx : (⟨j.rev.1 + (Fintype.card n - Fintype.card k),
      by have := j.rev.2; omega⟩ : Fin (Fintype.card n)) = (Fin.castLE hk j).rev := by
    ext
    simp only [Fin.val_rev, Fin.val_castLE]
    have := j.2
    omega
  rw [hidx, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hbound
  exact hbound

private lemma isHermitian_compression {n k : Type*} [Fintype n] {H : Matrix n n ℝ}
    (hH : H.IsHermitian) (P : Matrix n k ℝ) : (Pᵀ * H * P).IsHermitian := by
  have heq : Pᵀ * H * P = Pᴴ * H * P := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [heq]
  exact Matrix.isHermitian_conjTranspose_mul_mul P hH

/-- Ky Fan trace upper bound: for every symmetric matrix $H \in \mathbb{R}^{n \times n}$ and
$P \in \mathbb{O}^{n \times k}$ with $|k| \le |n|$,
$\mathrm{tr}(P^\top H P) \le S_{|k|}(H)$. -/
theorem trace_transpose_mul_mul_le_kyFanTopSum {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (hk : Fintype.card k ≤ Fintype.card n) :
    (Pᵀ * H * P).trace ≤ kyFanTopSum hH (Fintype.card k) hk := by
  have hΩ := isHermitian_compression hH P
  rw [trace_eq_sum_eigenvalues₀_real hΩ, kyFanTopSum_def]
  exact Finset.sum_le_sum fun j _ ↦ eigenvalues₀_compression_le hH hP hk hΩ j

/-- Attainment of `kyFanTopSum` by a Stiefel partial eigenbasis: for every symmetric matrix
$H \in \mathbb{R}^{n \times n}$ and $|k| \le |n|$, there exist $\widehat{P} \in
\mathbb{O}^{n \times k}$ and symmetric $\Omega \in \mathbb{R}^{k \times k}$ such that
$H \widehat{P} = \widehat{P} \Omega$ and $\mathrm{tr}(\widehat{P}^\top H \widehat{P}) = S_{|k|}(H)$.
-/
theorem exists_stiefel_eigenbasis_kyFanTopSum {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (hk : Fintype.card k ≤ Fintype.card n) :
    ∃ (P_hat : Matrix n k ℝ) (Ω : Matrix k k ℝ),
      P_hat ∈ Matrix.stiefelMatrixSet n k ∧ Ω.IsSymm ∧ H * P_hat = P_hat * Ω ∧
        (P_hatᵀ * H * P_hat).trace = kyFanTopSum hH (Fintype.card k) hk := by
  set U : Matrix n n ℝ := hH.eigenvectorUnitary.1
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hHU : H * U = U * Matrix.diagonal hH.eigenvalues := by
    have hspec := hH.spectral_theorem
    have hspec' : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp] using hspec
    calc H * U = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
          conv_lhs => rw [hspec']
          rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hH.eigenvalues := by rw [hUtU, Matrix.mul_one]
  let e_n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let e_k := Fintype.equivFin k
  let ι : k → n := fun j ↦ e_n (Fin.castLE hk (e_k j))
  have hι_inj : Function.Injective ι :=
    e_n.injective.comp ((Fin.castLE_injective hk).comp e_k.injective)
  let P_hat : Matrix n k ℝ := U.submatrix id ι
  let Ω : Matrix k k ℝ := Matrix.diagonal fun j ↦ hH.eigenvalues₀ (Fin.castLE hk (e_k j))
  have hP_hat : P_hat ∈ Matrix.stiefelMatrixSet n k := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext j₁ j₂
    have hentry : (P_hatᵀ * P_hat) j₁ j₂ = (Uᵀ * U) (ι j₁) (ι j₂) := by
      simp [P_hat, Matrix.mul_apply]
    rw [hentry, hUtU, Matrix.one_apply, Matrix.one_apply]
    by_cases h12 : j₁ = j₂
    · subst h12; simp
    · simp [h12, hι_inj.ne h12]
  have hHP : H * P_hat = P_hat * Ω := by
    ext i j
    have hlhs : (H * P_hat) i j = (H * U) i (ι j) := by simp [P_hat, Matrix.mul_apply]
    rw [hlhs, hHU, Matrix.mul_diagonal, Matrix.mul_diagonal]
    dsimp only [P_hat, Ω, ι]
    rw [Matrix.submatrix_apply, id_eq, hH.eigenvalues_apply_equivOfCardEq]
  refine ⟨P_hat, Ω, hP_hat, Matrix.isSymm_diagonal _, hHP, ?_⟩
  have hcomp : P_hatᵀ * H * P_hat = Ω := by
    rw [Matrix.mul_assoc, hHP, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hP_hat), Matrix.one_mul]
  rw [hcomp, Matrix.trace_diagonal, kyFanTopSum_def, ← e_k.sum_comp]

private lemma orthonormal_rayleigh_eq_eigenvalues_imp_apply_eq {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℝ} (hH : H.IsHermitian) {r : ℕ} (hr : r ≤ Fintype.card n)
    {v : Fin r → EuclideanSpace ℝ n} (hv : Orthonormal ℝ v)
    (hray : ∀ j : Fin r, ⟪H.toEuclideanLin (v j), v j⟫ = hH.eigenvalues₀ (Fin.castLE hr j)) :
    ∀ j : Fin r, H.toEuclideanLin (v j) = hH.eigenvalues₀ (Fin.castLE hr j) • v j := by
  set T := H.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  set u := hT.eigenvectorBasis hn
  have hu_eig : ∀ m : Fin (Fintype.card n), T (u m) = hH.eigenvalues₀ m • u m := fun m ↦ by
    rw [Matrix.IsHermitian.eigenvalues₀.eq_def]
    exact hT.apply_eigenvectorBasis hn m
  have hu_ray : ∀ x : EuclideanSpace ℝ n,
      ⟪T x, x⟫ = ∑ m : Fin (Fintype.card n), hH.eigenvalues₀ m * (u.repr x m) ^ 2 := fun x ↦ by
    have h := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn x
    rw [RCLike.re_to_real] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvalues₀.eq_def, Real.norm_eq_abs, sq_abs]
  have hu_norm : ∀ x : EuclideanSpace ℝ n,
      ∑ m : Fin (Fintype.card n), (u.repr x m) ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    simpa only [u.repr_apply_apply, Real.norm_eq_abs, sq_abs] using u.sum_sq_norm_inner_right x
  suffices hmain : ∀ (k : ℕ) (hk : k < r),
      T (v ⟨k, hk⟩) = hH.eigenvalues₀ (Fin.castLE hr ⟨k, hk⟩) • v ⟨k, hk⟩ from
    fun j ↦ hmain j.1 j.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    set j : Fin r := ⟨k, hk⟩
    set μ : ℝ := hH.eigenvalues₀ (Fin.castLE hr j)
    let I : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun m ↦ μ < hH.eigenvalues₀ m
    have hm_lt : ∀ m ∈ I, m.1 < k := by
      intro m hm
      have hgt : μ < hH.eigenvalues₀ m := (Finset.mem_filter.mp hm).2
      by_contra! hge
      have hle : hH.eigenvalues₀ m ≤ μ := hH.eigenvalues₀_antitone (by exact hge)
      linarith
    let idxI : I → Fin r := fun x ↦ ⟨x.1.1, (hm_lt x.1 x.2).trans hk⟩
    have hidxI_inj : Function.Injective idxI := fun x y hxy ↦ by
      have hv_eq : (idxI x).1 = (idxI y).1 := congrArg Fin.val hxy
      exact Subtype.ext (Fin.ext hv_eq)
    let φ : I → EuclideanSpace ℝ n := fun x ↦ v (idxI x)
    let ψ : I → EuclideanSpace ℝ n := fun x ↦ u x.1
    have hφ_orth : Orthonormal ℝ φ := hv.comp idxI hidxI_inj
    have hψ_orth : Orthonormal ℝ ψ := u.orthonormal.comp Subtype.val Subtype.val_injective
    set V := Submodule.span ℝ (Set.range φ)
    set W := Submodule.span ℝ (Set.range ψ)
    have hVW : V ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx_eig : T (φ x) = hH.eigenvalues₀ x.1 • φ x := by
        have hstep := ih x.1.1 (hm_lt x.1 x.2) ((hm_lt x.1 x.2).trans hk)
        have hcast : Fin.castLE hr (idxI x) = x.1 := Fin.ext rfl
        rw [hcast] at hstep
        exact hstep
      have hzero_off : ∀ m ∉ I, u.repr (φ x) m = 0 := by
        intro m hm
        have hm_le : hH.eigenvalues₀ m ≤ μ :=
          le_of_not_gt fun hgt ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩)
        have hx_gt : μ < hH.eigenvalues₀ x.1 := (Finset.mem_filter.mp x.2).2
        have hrel : hH.eigenvalues₀ m * ⟪u m, φ x⟫ = hH.eigenvalues₀ x.1 * ⟪u m, φ x⟫ := by
          calc hH.eigenvalues₀ m * ⟪u m, φ x⟫
              = ⟪hH.eigenvalues₀ m • u m, φ x⟫ := (real_inner_smul_left _ _ _).symm
            _ = ⟪T (u m), φ x⟫ := by rw [hu_eig m]
            _ = ⟪u m, T (φ x)⟫ := hT (u m) (φ x)
            _ = ⟪u m, hH.eigenvalues₀ x.1 • φ x⟫ := by rw [hx_eig]
            _ = hH.eigenvalues₀ x.1 * ⟪u m, φ x⟫ := real_inner_smul_right _ _ _
        rw [u.repr_apply_apply]
        nlinarith
      rw [← u.sum_repr (φ x)]
      have hsum_sub : ∑ m : Fin (Fintype.card n), u.repr (φ x) m • u m =
          ∑ m ∈ I, u.repr (φ x) m • u m := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I) fun m _ hm ↦ ?_
        rw [hzero_off m hm, zero_smul]
      rw [hsum_sub, ← Finset.sum_coe_sort I]
      exact Submodule.sum_mem W fun y _ ↦
        Submodule.smul_mem W _ (Submodule.subset_span ⟨y, rfl⟩)
    have hV_eq_W : V = W := Submodule.eq_of_le_of_finrank_eq hVW (by
      rw [finrank_span_eq_card hφ_orth.linearIndependent,
        finrank_span_eq_card hψ_orth.linearIndependent])
    have hvj_orth_V : ∀ z ∈ V, ⟪z, v j⟫ = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, rfl⟩
        have hne : idxI y ≠ j := fun heq ↦
          (hm_lt y.1 y.2).ne (congrArg Fin.val heq)
        exact hv.2 hne
      · exact inner_zero_left (v j)
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [real_inner_smul_left, ha, mul_zero]
    have hvj_zero_I : ∀ m ∈ I, u.repr (v j) m = 0 := fun m hm ↦ by
      rw [u.repr_apply_apply]
      have hum_mem : u m ∈ V := by
        rw [hV_eq_W]
        exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
      exact hvj_orth_V (u m) hum_mem
    have hgap_sum : ∑ m : Fin (Fintype.card n), (μ - hH.eigenvalues₀ m) * (u.repr (v j) m) ^ 2 =
        0 := by
      have h1 := hu_norm (v j)
      rw [hv.1 j, one_pow] at h1
      have h2 := hu_ray (v j)
      rw [hray j] at h2
      calc ∑ m : Fin (Fintype.card n), (μ - hH.eigenvalues₀ m) * (u.repr (v j) m) ^ 2
          = μ * (∑ m : Fin (Fintype.card n), (u.repr (v j) m) ^ 2) -
              ∑ m : Fin (Fintype.card n), hH.eigenvalues₀ m * (u.repr (v j) m) ^ 2 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = μ * 1 - μ := by rw [h1, ← h2]
        _ = 0 := by ring
    have hgap_nonneg : ∀ m ∈ (Finset.univ : Finset (Fin (Fintype.card n))),
        0 ≤ (μ - hH.eigenvalues₀ m) * (u.repr (v j) m) ^ 2 := by
      intro m _
      by_cases hm : m ∈ I
      · rw [hvj_zero_I m hm]; simp
      · have hm_le : hH.eigenvalues₀ m ≤ μ :=
          le_of_not_gt fun hgt ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩)
        exact mul_nonneg (sub_nonneg.mpr hm_le) (sq_nonneg _)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum
    apply u.repr.injective
    ext m
    rw [u.repr_apply_apply, u.repr_apply_apply]
    have hm0 := hterm_zero m (Finset.mem_univ m)
    have hmul_eq : hH.eigenvalues₀ m * ⟪u m, v j⟫ = μ * ⟪u m, v j⟫ := by
      rw [← u.repr_apply_apply]
      rcases mul_eq_zero.mp hm0 with hsub | hsq
      · rw [sub_eq_zero.mp hsub]
      · rw [sq_eq_zero_iff.mp hsq, mul_zero, mul_zero]
    calc ⟪u m, T (v j)⟫ = ⟪T (u m), v j⟫ := (hT (u m) (v j)).symm
      _ = ⟪hH.eigenvalues₀ m • u m, v j⟫ := by rw [hu_eig m]
      _ = hH.eigenvalues₀ m * ⟪u m, v j⟫ := real_inner_smul_left _ _ _
      _ = μ * ⟪u m, v j⟫ := hmul_eq
      _ = ⟪u m, μ • v j⟫ := (real_inner_smul_right _ _ _).symm

/-- **Ky Fan trace-equality rigidity**: if $H \in \mathbb{R}^{n \times n}$ is symmetric and
$P \in \mathbb{O}^{n \times k}$ ($|k| \le |n|$) attains $\mathrm{tr}(P^\top H P) = S_{|k|}(H)$,
then $H P = P (P^\top H P)$ and the sorted eigenvalues of $P^\top H P$ equal the $|k|$ largest
eigenvalues of $H$. -/
theorem eq_mul_compression_and_eigenvalues₀_eq_of_trace_eq_kyFanTopSum
    {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {P : Matrix n k ℝ} (hP : P ∈ Matrix.stiefelMatrixSet n k)
    (hk : Fintype.card k ≤ Fintype.card n)
    (htr : (Pᵀ * H * P).trace = kyFanTopSum hH (Fintype.card k) hk) :
    H * P = P * (Pᵀ * H * P) ∧
      ∀ (hΩ : (Pᵀ * H * P).IsHermitian) (j : Fin (Fintype.card k)),
        hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
  have hΩ₀ := isHermitian_compression hH P
  have heig_eq : ∀ (hΩ : (Pᵀ * H * P).IsHermitian) (j : Fin (Fintype.card k)),
      hΩ.eigenvalues₀ j = hH.eigenvalues₀ (Fin.castLE hk j) := by
    intro hΩ
    have hsum_eq : ∑ j : Fin (Fintype.card k), hΩ.eigenvalues₀ j =
        ∑ j : Fin (Fintype.card k), hH.eigenvalues₀ (Fin.castLE hk j) := by
      rw [← trace_eq_sum_eigenvalues₀_real hΩ, htr, kyFanTopSum_def]
    have hall := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
      eigenvalues₀_compression_le hH hP hk hΩ j).mp hsum_eq
    exact fun j ↦ hall j (Finset.mem_univ j)
  refine ⟨?_, heig_eq⟩
  set Ω : Matrix k k ℝ := Pᵀ * H * P
  set Q : Matrix k k ℝ := hΩ₀.eigenvectorUnitary.1
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hΩ₀.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hΩ_spec : Ω = Q * Matrix.diagonal hΩ₀.eigenvalues * Qᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hΩ₀.spectral_theorem
  have hQtΩQ : Qᵀ * Ω * Q = Matrix.diagonal hΩ₀.eigenvalues := by
    calc Qᵀ * Ω * Q = (Qᵀ * Q) * Matrix.diagonal hΩ₀.eigenvalues * (Qᵀ * Q) := by
          conv_lhs => rw [hΩ_spec]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hΩ₀.eigenvalues := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  set P' : Matrix n k ℝ := P * Q
  have hP' : P'ᵀ * P' = 1 := by
    exact Matrix.isOrthonormalCols_iff.mp
      (Matrix.mem_stiefelMatrixSet_iff.mp (mul_mem_stiefelMatrixSet hP hQtQ))
  let e_k := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card k))
  let v : Fin (Fintype.card k) → EuclideanSpace ℝ n :=
    fun j ↦ WithLp.toLp 2 fun i : n ↦ P' i (e_k j)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [PiLp.inner_apply]
    have hdot : ∑ i : n, P' i (e_k j₂) * P' i (e_k j₁) = (P'ᵀ * P') (e_k j₂) (e_k j₁) := by
      simp [Matrix.mul_apply]
    simp only [v, RCLike.inner_apply, conj_trivial]
    rw [hdot, hP', Matrix.one_apply]
    by_cases h12 : j₁ = j₂
    · subst h12; simp
    · simp [h12, e_k.injective.ne (Ne.symm h12)]
  have hv_ray : ∀ j : Fin (Fintype.card k),
      ⟪H.toEuclideanLin (v j), v j⟫ = hH.eigenvalues₀ (Fin.castLE hk j) := by
    intro j
    rw [PiLp.inner_apply]
    have hH_entry : ∀ i l : n, H i l = H l i := fun i l ↦ by
      have h := congr_fun (congr_fun hH.eq l) i
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h
    have hquad : ∑ i : n, (v j).ofLp i * (H.toEuclideanLin (v j)).ofLp i =
        (P'ᵀ * H * P') (e_k j) (e_k j) := by
      simp only [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hH_entry i l]
      ring
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hquad]
    have hP'HP' : P'ᵀ * H * P' = Matrix.diagonal hΩ₀.eigenvalues := by
      calc P'ᵀ * H * P' = Qᵀ * (Pᵀ * H * P) * Q := by
            simp only [P', Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal hΩ₀.eigenvalues := hQtΩQ
    rw [hP'HP', Matrix.diagonal_apply_eq, hΩ₀.eigenvalues_apply_equivOfCardEq, heig_eq hΩ₀ j]
  have hv_eig := orthonormal_rayleigh_eq_eigenvalues_imp_apply_eq hH hk hv_orth hv_ray
  have hHP' : H * P' = P' * Matrix.diagonal hΩ₀.eigenvalues := by
    ext i a
    let j := e_k.symm a
    have hj := congrArg (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) (hv_eig j)
    simp only [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp,
      PiLp.smul_apply, smul_eq_mul] at hj
    have ha : e_k j = a := e_k.apply_symm_apply a
    rw [← heig_eq hΩ₀ j, ← hΩ₀.eigenvalues_apply_equivOfCardEq j, ha] at hj
    rw [Matrix.mul_apply, hj, Matrix.mul_diagonal, mul_comm]
  calc H * P = H * P * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
    _ = (H * P') * Qᵀ := by simp only [P', Matrix.mul_assoc]
    _ = (P' * Matrix.diagonal hΩ₀.eigenvalues) * Qᵀ := by rw [hHP']
    _ = P * (Q * Matrix.diagonal hΩ₀.eigenvalues * Qᵀ) := by simp only [P', Matrix.mul_assoc]
    _ = P * Ω := by rw [← hΩ_spec]

end KyFan

end Papers.arxiv_2609_26675
