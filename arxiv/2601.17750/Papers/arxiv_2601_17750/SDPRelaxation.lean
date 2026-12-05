module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröeder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Multi-Criteria Inverse Robustness in Radiotherapy Planning Using
   Semidefinite Programming", arXiv:2601.17750 (v1), https://arxiv.org/abs/2601.17750. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Semidefinite Programming Relaxation for Quadratically Constrained Quadratic Programs

This module formalizes under standard Lean axioms the general quadratically constrained
quadratic programming (QCQP) framework, its homogenization via block matrices on `Unit ⊕ N`,
its convex semidefinite programming (SDP) relaxation over the positive-semidefinite matrix cone,
and rank-one optimality recovery.

Given an objective quadratic function $x^\top Q_0 x + 2 q_0^\top x + \gamma_0$ and quadratic
inequality constraints $x^\top Q_i x + 2 q_i^\top x + \gamma_i \le 0$, embedding
$x \in \mathbb{R}^N$ into $(z_0, x) \in \mathbb{R}^{1 + N}$ with normalization $z_0^2 = 1$
rewrites every inhomogeneous quadratic function as a homogeneous quadratic form
$z^\top M_i z = \langle M_i, z z^\top \rangle$ with respect to the trace inner product
$\langle A, B \rangle = \mathrm{tr}(A^\top B)$. Replacing the rank-one outer product $z z^\top$ by
a general positive-semidefinite matrix $Z$ yields a convex optimization problem whose optimal value
bounds the QCQP optimal value from below, and any rank-one optimal solution ($\mathrm{rank}(Z) = 1$,
equivalently $Z = z z^\top$) of the SDP relaxation recovers an exact global optimizer of both the
homogenized and original QCQPs.

We also establish positive-semidefinite border and null-vector identities on `Unit ⊕ N` used for
solution reconstruction, together with two concrete two-dimensional non-convex QCQP benchmarks: one
where the SDP relaxation attains a rank-one optimum and recovers the exact QCQP minimizer, and one
exhibiting a strict relaxation gap with no rank-one SDP optimizer.

## Main declarations

* `Papers.arxiv_2601_17750.matInner`: transparent abbreviation for `Optimization.sdpObj A B`,
  the matrix trace inner product `(Aᵀ * B).trace`, bridged to the Frobenius inner product via
  `matInner_eq_frobenius_inner` and `matInner_vecMulVec`.
* `Papers.arxiv_2601_17750.quadEval`, `Papers.arxiv_2601_17750.qcqpFeasibleSet`,
  `Papers.arxiv_2601_17750.IsQCQPOptimal`: inhomogeneous quadratic evaluation, feasible region,
  and global optimality for general QCQPs, together with `quadEval_symmetrize`.
* `Papers.arxiv_2601_17750.homogMatrix`, `Papers.arxiv_2601_17750.homogConstMatrix`,
  `Papers.arxiv_2601_17750.homogVec`, `Papers.arxiv_2601_17750.homogQCQPFeasibleSet`,
  `Papers.arxiv_2601_17750.IsHomogQCQPOptimal`: homogenization on `Unit ⊕ N` and equivalence
  with the inhomogeneous QCQP (`isHomogQCQPOptimal_homogVec_one_iff`).
* `Papers.arxiv_2601_17750.sdpRelaxFeasibleSet`, `Papers.arxiv_2601_17750.IsSDPRelaxOptimal`,
  `Papers.arxiv_2601_17750.convex_sdpRelaxFeasibleSet`: convex SDP relaxation feasible set and
  optimality predicate.
* `Papers.arxiv_2601_17750.exists_vecMulVec_of_posSemidef_rank_eq_one`,
  `Papers.arxiv_2601_17750.isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec`,
  `Papers.arxiv_2601_17750.isHomogQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one`,
  `Papers.arxiv_2601_17750.isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec`,
  `Papers.arxiv_2601_17750.isQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one`: rank-one SDP optima
  yield exact homogeneous and inhomogeneous QCQP optima.
* `Papers.arxiv_2601_17750.sq_le_diag_of_posSemidef_border_one`,
  `Papers.arxiv_2601_17750.col_eq_border_of_posSemidef_border_one_diag_le_one`: positive
  semidefinite border bounds and column-equality rigidity on `Unit ⊕ N`.

## Source correspondence

* Section 2.5 (`\subsection{SDP-Relaxation}`, `\label{sdprel}`), `arXiv:2601.17750v1`:
  * General QCQP `\eqref{eq:qcqp}` (eq. 24) and symmetrization remark: `quadEval`,
    `isSymm_symmetrize`, `quadEval_symmetrize`, `qcqpFeasibleSet`, `IsQCQPOptimal`.
  * Block homogenization matrices (eqs. 25–26) and homogeneous QCQP `\eqref{eq:nqcqp}` (eq. 27):
    `homogMatrix`, `homogConstMatrix`, `homogVec`, `homogQCQPFeasibleSet`, `IsHomogQCQPOptimal`,
    `homogVec_mem_homogQCQPFeasibleSet_iff`, `neg_dotProduct_mulVec_neg`,
    `neg_mem_homogQCQPFeasibleSet_iff`, `isHomogQCQPOptimal_homogVec_one_iff`.
  * Outer-product reformulation (eq. 28) and convex SDP relaxation `\eqref{eq:sdprel}` (eq. 29):
    `matInner`, `matInner_vecMulVec`, `posSemidef_vecMulVec`, `sdpRelaxFeasibleSet`,
    `IsSDPRelaxOptimal`, `convex_sdpRelaxFeasibleSet`.
  * Theorem 2.7 (`\label{thmrank1opt}`) and inhomogeneous consequence:
    `exists_vecMulVec_of_posSemidef_rank_eq_one`,
    `isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec`,
    `isHomogQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one`,
    `isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec`,
    `isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec_homogVec_one`,
    `isQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17750

open Matrix

/-! ### Matrix trace / Frobenius inner product -/

/-- The trace inner product $\langle A, B \rangle = \mathrm{tr}(A^\top B)$ on real square
matrices, reusing `Optimization.sdpObj`. -/
abbrev matInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : ℝ :=
  Optimization.sdpObj A B

/-- Definitional unfolding of `matInner` as the trace of `Aᵀ * B`. -/
theorem matInner_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matInner A B = (Aᵀ * B).trace := rfl

/-- Evaluation of `matInner` as `(Aᵀ * B).trace`. -/
@[simp, grind =]
theorem matInner_apply {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matInner A B = (Aᵀ * B).trace := rfl

open scoped InnerProductSpace Matrix.Norms.Frobenius in
/-- The trace inner product `matInner` coincides with the real Frobenius inner product. -/
theorem matInner_eq_frobenius_inner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matInner A B = ⟪A, B⟫_ℝ := by
  have hconj : Aᴴ = Aᵀ := by
    ext i j
    simp
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hconj]
  rfl

/-- Entrywise expansion of `matInner A B` as the double sum $\sum_i \sum_j A_{ij} B_{ij}$. -/
theorem matInner_eq_sum {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matInner A B = ∑ i, ∑ j, A i j * B i j := by
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  rw [matInner_eq_frobenius_inner, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Left additivity of `matInner`. -/
theorem matInner_add_left {n : Type*} [Fintype n] (A₁ A₂ B : Matrix n n ℝ) :
    matInner (A₁ + A₂) B = matInner A₁ B + matInner A₂ B := by
  rw [matInner_def, matInner_def, matInner_def, transpose_add, add_mul, trace_add]

/-- Right additivity of `matInner`. -/
theorem matInner_add_right {n : Type*} [Fintype n] (A B₁ B₂ : Matrix n n ℝ) :
    matInner A (B₁ + B₂) = matInner A B₁ + matInner A B₂ := by
  rw [matInner_def, matInner_def, matInner_def, mul_add, trace_add]

/-- Left scalar linearity of `matInner`. -/
theorem matInner_smul_left {n : Type*} [Fintype n] (c : ℝ) (A B : Matrix n n ℝ) :
    matInner (c • A) B = c * matInner A B := by
  rw [matInner_def, matInner_def, transpose_smul, smul_mul_assoc, trace_smul, smul_eq_mul]

/-- Right scalar linearity of `matInner`. -/
theorem matInner_smul_right {n : Type*} [Fintype n] (c : ℝ) (A B : Matrix n n ℝ) :
    matInner A (c • B) = c * matInner A B := by
  rw [matInner_def, matInner_def, mul_smul_comm, trace_smul, smul_eq_mul]

/-- Left zero property of `matInner`. -/
theorem matInner_zero_left {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    matInner 0 B = 0 := by simp

/-- Right zero property of `matInner`. -/
theorem matInner_zero_right {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matInner A 0 = 0 := by simp

/-- Symmetry of the real matrix trace inner product `matInner`. -/
theorem matInner_comm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matInner A B = matInner B A := by
  simp only [matInner_eq_sum, mul_comm]

/-- Pairing any matrix `M` against the rank-one outer product `vecMulVec z z` reproduces the
quadratic form `z ⬝ᵥ (M *ᵥ z)`. -/
theorem matInner_vecMulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (z : n → ℝ) :
    matInner M (Matrix.vecMulVec z z) = z ⬝ᵥ (M *ᵥ z) := by
  rw [matInner_eq_sum]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### General inhomogeneous QCQP -/

/-- Evaluation of an inhomogeneous quadratic function $x^\top Q x + 2 q^\top x + \gamma$ on
$\mathbb{R}^N$. -/
def quadEval {N : Type*} [Fintype N] (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (x : N → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + 2 * (q ⬝ᵥ x) + γ

/-- Definitional unfolding of `quadEval`. -/
theorem quadEval_def {N : Type*} [Fintype N] (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ)
    (x : N → ℝ) : quadEval Q q γ x = x ⬝ᵥ (Q *ᵥ x) + 2 * (q ⬝ᵥ x) + γ := rfl

/-- Simp unfolding of `quadEval Q q γ x`. -/
@[simp, grind =]
theorem quadEval_apply {N : Type*} [Fintype N] (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ)
    (x : N → ℝ) : quadEval Q q γ x = x ⬝ᵥ (Q *ᵥ x) + 2 * (q ⬝ᵥ x) + γ := rfl

/-- The symmetrized matrix $\frac{1}{2}(Q + Q^\top)$ is symmetric. -/
theorem isSymm_symmetrize {N : Type*} (Q : Matrix N N ℝ) :
    ((2⁻¹ : ℝ) • (Q + Qᵀ)).IsSymm := by
  rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Replacing `Q` by its symmetric part $\frac{1}{2}(Q + Q^\top)$ leaves `quadEval` unchanged at
every vector `x`. -/
theorem quadEval_symmetrize {N : Type*} [Fintype N] (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ)
    (x : N → ℝ) :
    quadEval ((2⁻¹ : ℝ) • (Q + Qᵀ)) q γ x = quadEval Q q γ x := by
  have htrans : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [quadEval_apply, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htrans,
    smul_eq_mul]
  ring

/-- The feasible set $\{x \in \mathbb{R}^N \mid \forall i,\, x^\top Q_i x + 2 q_i^\top x +
\gamma_i \le 0\}$ of a general QCQP indexed by `ι`. -/
def qcqpFeasibleSet {ι N : Type*} [Fintype N] (Q : ι → Matrix N N ℝ) (q : ι → N → ℝ)
    (γ : ι → ℝ) : Set (N → ℝ) :=
  {x | ∀ i, quadEval (Q i) (q i) (γ i) x ≤ 0}

/-- Definitional unfolding of `qcqpFeasibleSet`. -/
theorem qcqpFeasibleSet_def {ι N : Type*} [Fintype N] (Q : ι → Matrix N N ℝ)
    (q : ι → N → ℝ) (γ : ι → ℝ) :
    qcqpFeasibleSet Q q γ = {x | ∀ i, quadEval (Q i) (q i) (γ i) x ≤ 0} := rfl

/-- Membership characterization for `qcqpFeasibleSet`. -/
@[simp, grind =]
theorem mem_qcqpFeasibleSet_iff {ι N : Type*} [Fintype N] {Q : ι → Matrix N N ℝ}
    {q : ι → N → ℝ} {γ : ι → ℝ} {x : N → ℝ} :
    x ∈ qcqpFeasibleSet Q q γ ↔ ∀ i, quadEval (Q i) (q i) (γ i) x ≤ 0 := Iff.rfl

/-- Global optimality of `xStar` for minimizing `quadEval Q₀ q₀ γ₀` over `qcqpFeasibleSet Q q γ`. -/
def IsQCQPOptimal {ι N : Type*} [Fintype N] (Q₀ : Matrix N N ℝ) (q₀ : N → ℝ) (γ₀ : ℝ)
    (Q : ι → Matrix N N ℝ) (q : ι → N → ℝ) (γ : ι → ℝ) (xStar : N → ℝ) : Prop :=
  xStar ∈ qcqpFeasibleSet Q q γ ∧
    IsMinOn (quadEval Q₀ q₀ γ₀) (qcqpFeasibleSet Q q γ) xStar

/-- Definitional unfolding of `IsQCQPOptimal` in terms of `IsMinOn`. -/
theorem isQCQPOptimal_def {ι N : Type*} [Fintype N] (Q₀ : Matrix N N ℝ) (q₀ : N → ℝ)
    (γ₀ : ℝ) (Q : ι → Matrix N N ℝ) (q : ι → N → ℝ) (γ : ι → ℝ) (xStar : N → ℝ) :
    IsQCQPOptimal Q₀ q₀ γ₀ Q q γ xStar ↔
      xStar ∈ qcqpFeasibleSet Q q γ ∧
        IsMinOn (quadEval Q₀ q₀ γ₀) (qcqpFeasibleSet Q q γ) xStar := Iff.rfl

/-- Characterization of `IsQCQPOptimal` by feasibility and global lower bound over all feasible
points. -/
@[simp, grind =]
theorem isQCQPOptimal_iff {ι N : Type*} [Fintype N] {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ}
    {γ₀ : ℝ} {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ} {xStar : N → ℝ} :
    IsQCQPOptimal Q₀ q₀ γ₀ Q q γ xStar ↔
      xStar ∈ qcqpFeasibleSet Q q γ ∧
        ∀ x ∈ qcqpFeasibleSet Q q γ, quadEval Q₀ q₀ γ₀ xStar ≤ quadEval Q₀ q₀ γ₀ x := by
  rw [isQCQPOptimal_def, isMinOn_iff]

/-! ### Homogenized matrices and homogeneous QCQP -/

/-- The homogenized block matrix $\begin{pmatrix} \gamma & q^\top \\ q & Q \end{pmatrix}$ indexed
by `Unit ⊕ N` associated with quadratic data `(Q, q, γ)`. -/
def homogMatrix {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) :
    Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ γ) (Matrix.replicateRow Unit q)
    (Matrix.replicateCol Unit q) Q

/-- Definitional unfolding of `homogMatrix`. -/
theorem homogMatrix_def {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) :
    homogMatrix Q q γ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ γ) (Matrix.replicateRow Unit q)
        (Matrix.replicateCol Unit q) Q := rfl

/-- Top-left scalar entry of `homogMatrix`. -/
@[simp, grind =]
theorem homogMatrix_inl_inl {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (u v : Unit) :
    homogMatrix Q q γ (Sum.inl u) (Sum.inl v) = γ := rfl

/-- Top-right border entry of `homogMatrix`. -/
@[simp, grind =]
theorem homogMatrix_inl_inr {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (u : Unit)
    (j : N) :
    homogMatrix Q q γ (Sum.inl u) (Sum.inr j) = q j := rfl

/-- Bottom-left border entry of `homogMatrix`. -/
@[simp, grind =]
theorem homogMatrix_inr_inl {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (i : N)
    (u : Unit) :
    homogMatrix Q q γ (Sum.inr i) (Sum.inl u) = q i := rfl

/-- Bottom-right block entry of `homogMatrix`. -/
@[simp, grind =]
theorem homogMatrix_inr_inr {N : Type*} (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (i j : N) :
    homogMatrix Q q γ (Sum.inr i) (Sum.inr j) = Q i j := rfl

/-- The homogenization normalization matrix $\begin{pmatrix} 1 & 0^\top \\ 0 & 0 \end{pmatrix}$ on
`Unit ⊕ N` selecting the squared homogenizing coordinate. -/
def homogConstMatrix (N : Type*) : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 0 0

/-- Definitional unfolding of `homogConstMatrix`. -/
theorem homogConstMatrix_def (N : Type*) :
    homogConstMatrix N = Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 0 0 := rfl

/-- Top-left entry of `homogConstMatrix` equals `1`. -/
@[simp, grind =]
theorem homogConstMatrix_inl_inl (N : Type*) (u v : Unit) :
    homogConstMatrix N (Sum.inl u) (Sum.inl v) = 1 := rfl

/-- Top-right entry of `homogConstMatrix` vanishes. -/
@[simp, grind =]
theorem homogConstMatrix_inl_inr (N : Type*) (u : Unit) (j : N) :
    homogConstMatrix N (Sum.inl u) (Sum.inr j) = 0 := rfl

/-- Bottom-left entry of `homogConstMatrix` vanishes. -/
@[simp, grind =]
theorem homogConstMatrix_inr_inl (N : Type*) (i : N) (u : Unit) :
    homogConstMatrix N (Sum.inr i) (Sum.inl u) = 0 := rfl

/-- Bottom-right entry of `homogConstMatrix` vanishes. -/
@[simp, grind =]
theorem homogConstMatrix_inr_inr (N : Type*) (i j : N) :
    homogConstMatrix N (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Homogenized coordinate vector $(z_0, x)$ on `Unit ⊕ N`. -/
def homogVec {N : Type*} (z₀ : ℝ) (x : N → ℝ) : Unit ⊕ N → ℝ :=
  Sum.elim (fun _ ↦ z₀) x

/-- Definitional unfolding of `homogVec`. -/
theorem homogVec_def {N : Type*} (z₀ : ℝ) (x : N → ℝ) :
    homogVec z₀ x = Sum.elim (fun _ ↦ z₀) x := rfl

/-- Evaluation of `homogVec` on the homogenizing coordinate `Sum.inl u`. -/
@[simp, grind =]
theorem homogVec_inl {N : Type*} (z₀ : ℝ) (x : N → ℝ) (u : Unit) :
    homogVec z₀ x (Sum.inl u) = z₀ := rfl

/-- Evaluation of `homogVec` on a decision-variable coordinate `Sum.inr j`. -/
@[simp, grind =]
theorem homogVec_inr {N : Type*} (z₀ : ℝ) (x : N → ℝ) (j : N) :
    homogVec z₀ x (Sum.inr j) = x j := rfl

/-- Every vector on `Unit ⊕ N` decomposes as `homogVec` of its leading entry and tail vector. -/
theorem eq_homogVec {N : Type*} (z : Unit ⊕ N → ℝ) :
    z = homogVec (z (Sum.inl ())) (fun j ↦ z (Sum.inr j)) := by
  ext u; rcases u with ⟨⟩ | j <;> rfl

/-- Negating `homogVec z₀ x` negates both components. -/
theorem neg_homogVec {N : Type*} (z₀ : ℝ) (x : N → ℝ) :
    -homogVec z₀ x = homogVec (-z₀) (-x) := by
  ext u; rcases u with ⟨⟩ | j <;> rfl

/-- Feasible set $\{z \in \mathbb{R}^{1+N} \mid (\forall i,\, z^\top M_i z \le 0) \wedge
z^\top M_{\mathrm{const}} z = 1\}$ of a homogenized QCQP. -/
def homogQCQPFeasibleSet {ι N : Type*} [Fintype N]
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) : Set (Unit ⊕ N → ℝ) :=
  {z | (∀ i, z ⬝ᵥ (M i *ᵥ z) ≤ 0) ∧ z ⬝ᵥ (homogConstMatrix N *ᵥ z) = 1}

/-- Definitional unfolding of `homogQCQPFeasibleSet`. -/
theorem homogQCQPFeasibleSet_def {ι N : Type*} [Fintype N]
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    homogQCQPFeasibleSet M =
      {z | (∀ i, z ⬝ᵥ (M i *ᵥ z) ≤ 0) ∧ z ⬝ᵥ (homogConstMatrix N *ᵥ z) = 1} := rfl

/-- Membership characterization for `homogQCQPFeasibleSet`. -/
@[simp, grind =]
theorem mem_homogQCQPFeasibleSet_iff {ι N : Type*} [Fintype N]
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ} :
    z ∈ homogQCQPFeasibleSet M ↔
      (∀ i, z ⬝ᵥ (M i *ᵥ z) ≤ 0) ∧ z ⬝ᵥ (homogConstMatrix N *ᵥ z) = 1 := Iff.rfl

/-- Global optimality of `zStar` for a homogenized QCQP with objective matrix `M₀` and constraint
matrices `M`. -/
def IsHomogQCQPOptimal {ι N : Type*} [Fintype N]
    (M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) (zStar : Unit ⊕ N → ℝ) : Prop :=
  zStar ∈ homogQCQPFeasibleSet M ∧
    IsMinOn (fun z ↦ z ⬝ᵥ (M₀ *ᵥ z)) (homogQCQPFeasibleSet M) zStar

/-- Definitional unfolding of `IsHomogQCQPOptimal` in terms of `IsMinOn`. -/
theorem isHomogQCQPOptimal_def {ι N : Type*} [Fintype N]
    (M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) (zStar : Unit ⊕ N → ℝ) :
    IsHomogQCQPOptimal M₀ M zStar ↔
      zStar ∈ homogQCQPFeasibleSet M ∧
        IsMinOn (fun z ↦ z ⬝ᵥ (M₀ *ᵥ z)) (homogQCQPFeasibleSet M) zStar := Iff.rfl

/-- Characterization of `IsHomogQCQPOptimal` by feasibility and global lower bound over all
feasible vectors. -/
@[simp, grind =]
theorem isHomogQCQPOptimal_iff {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {zStar : Unit ⊕ N → ℝ} :
    IsHomogQCQPOptimal M₀ M zStar ↔
      zStar ∈ homogQCQPFeasibleSet M ∧
        ∀ z ∈ homogQCQPFeasibleSet M, zStar ⬝ᵥ (M₀ *ᵥ zStar) ≤ z ⬝ᵥ (M₀ *ᵥ z) := by
  rw [isHomogQCQPOptimal_def, isMinOn_iff]

/-- If `Q` is symmetric, then the homogenized block matrix `homogMatrix Q q γ` is symmetric. -/
theorem isSymm_homogMatrix {N : Type*} {Q : Matrix N N ℝ} {q : N → ℝ} {γ : ℝ}
    (hQ : Q.IsSymm) :
    (homogMatrix Q q γ).IsSymm := by
  ext a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> try rfl
  simp only [transpose_apply, homogMatrix_inr_inr]
  exact hQ.apply i j

/-- The normalization matrix `homogConstMatrix N` is symmetric. -/
theorem isSymm_homogConstMatrix (N : Type*) : (homogConstMatrix N).IsSymm := by
  ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> rfl

/-- Pairing `homogConstMatrix N` against any matrix `Z` extracts its top-left entry
`Z (Sum.inl ()) (Sum.inl ())`. -/
theorem matInner_homogConstMatrix {N : Type*} [Fintype N]
    (Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    matInner (homogConstMatrix N) Z = Z (Sum.inl ()) (Sum.inl ()) := by
  rw [matInner_eq_sum, Fintype.sum_sum_type, Fintype.sum_unique]
  simp [Fintype.sum_sum_type]

/-- Evaluating the quadratic form of `homogConstMatrix N` on `z` gives `(z (Sum.inl ())) ^ 2`. -/
theorem dotProduct_homogConstMatrix {N : Type*} [Fintype N] (z : Unit ⊕ N → ℝ) :
    z ⬝ᵥ (homogConstMatrix N *ᵥ z) = (z (Sum.inl ())) ^ 2 := by
  rw [← matInner_vecMulVec, matInner_homogConstMatrix, vecMulVec_apply, sq]

/-- The normalization constraint `z ⬝ᵥ (homogConstMatrix N *ᵥ z) = 1` holds if and only if
`z (Sum.inl ())` equals `1` or `-1`. -/
theorem dotProduct_homogConstMatrix_eq_one_iff {N : Type*} [Fintype N]
    {z : Unit ⊕ N → ℝ} :
    z ⬝ᵥ (homogConstMatrix N *ᵥ z) = 1 ↔ z (Sum.inl ()) = 1 ∨ z (Sum.inl ()) = -1 := by
  rw [dotProduct_homogConstMatrix, sq_eq_one_iff]

/-- Expansion of the homogeneous quadratic form of `homogMatrix Q q γ` on `homogVec z₀ x` for an
arbitrary scalar `z₀`. -/
theorem homogVec_dotProduct_homogMatrix {N : Type*} [Fintype N]
    (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (z₀ : ℝ) (x : N → ℝ) :
    homogVec z₀ x ⬝ᵥ (homogMatrix Q q γ *ᵥ homogVec z₀ x) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * z₀ * (q ⬝ᵥ x) + z₀ ^ 2 * γ := by
  rw [homogVec_def, homogMatrix_def, fromBlocks_mulVec, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : (fun _ : Unit ↦ z₀) ⬝ᵥ
      ((Matrix.of fun _ _ : Unit ↦ γ) *ᵥ (fun _ : Unit ↦ z₀) +
        Matrix.replicateRow Unit q *ᵥ x) = z₀ ^ 2 * γ + z₀ * (q ⬝ᵥ x) := by
    simp only [dotProduct, Fintype.sum_unique, Pi.add_apply, mulVec, of_apply,
      replicateRow_apply]
    ring
  have h2 : x ⬝ᵥ (Matrix.replicateCol Unit q *ᵥ (fun _ : Unit ↦ z₀) + Q *ᵥ x) =
      z₀ * (q ⬝ᵥ x) + x ⬝ᵥ (Q *ᵥ x) := by
    have hcol : Matrix.replicateCol Unit q *ᵥ (fun _ : Unit ↦ z₀) = z₀ • q := by
      ext i; simp [mulVec, dotProduct, replicateCol_apply, mul_comm]
    rw [hcol, dotProduct_add, dotProduct_smul, dotProduct_comm x q, smul_eq_mul]
  rw [h1, h2]; ring

/-- Whenever `z₀ ^ 2 = 1`, evaluating `homogMatrix Q q γ` on `homogVec z₀ x` equals
`quadEval Q q γ (z₀ • x)`. -/
theorem homogVec_dotProduct_homogMatrix_of_sq_eq_one {N : Type*} [Fintype N]
    {Q : Matrix N N ℝ} {q : N → ℝ} {γ z₀ : ℝ} {x : N → ℝ} (hz₀ : z₀ ^ 2 = 1) :
    homogVec z₀ x ⬝ᵥ (homogMatrix Q q γ *ᵥ homogVec z₀ x) = quadEval Q q γ (z₀ • x) := by
  rw [homogVec_dotProduct_homogMatrix, quadEval_apply, mulVec_smul, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc
    x ⬝ᵥ (Q *ᵥ x) + 2 * z₀ * (q ⬝ᵥ x) + z₀ ^ 2 * γ
      = z₀ ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + 2 * (z₀ * (q ⬝ᵥ x)) + γ := by rw [hz₀]; ring
    _ = z₀ * (z₀ * (x ⬝ᵥ (Q *ᵥ x))) + 2 * (z₀ * (q ⬝ᵥ x)) + γ := by ring

/-- Specializing `homogVec z₀ x` to `z₀ = 1` identifies the homogeneous quadratic form of
`homogMatrix Q q γ` with `quadEval Q q γ x`. -/
theorem homogVec_one_dotProduct_homogMatrix {N : Type*} [Fintype N]
    (Q : Matrix N N ℝ) (q : N → ℝ) (γ : ℝ) (x : N → ℝ) :
    homogVec 1 x ⬝ᵥ (homogMatrix Q q γ *ᵥ homogVec 1 x) = quadEval Q q γ x := by
  simpa using homogVec_dotProduct_homogMatrix_of_sq_eq_one (Q := Q) (q := q) (γ := γ) (x := x)
    (one_pow 2)

/-- Feasibility of `homogVec z₀ x` for the homogenized QCQP is equivalent to `z₀ ∈ {1, -1}`
together with feasibility of `z₀ • x` for the inhomogeneous QCQP. -/
theorem homogVec_mem_homogQCQPFeasibleSet_iff {ι N : Type*} [Fintype N]
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ} {z₀ : ℝ} {x : N → ℝ} :
    homogVec z₀ x ∈ homogQCQPFeasibleSet (fun i ↦ homogMatrix (Q i) (q i) (γ i)) ↔
      (z₀ = 1 ∨ z₀ = -1) ∧ z₀ • x ∈ qcqpFeasibleSet Q q γ := by
  rw [mem_homogQCQPFeasibleSet_iff, dotProduct_homogConstMatrix_eq_one_iff, homogVec_inl,
    mem_qcqpFeasibleSet_iff]
  refine ⟨fun ⟨hcon, hz₀⟩ ↦ ⟨hz₀, fun i ↦ ?_⟩, fun ⟨hz₀, hcon⟩ ↦ ⟨fun i ↦ ?_, hz₀⟩⟩
  · rw [← homogVec_dotProduct_homogMatrix_of_sq_eq_one (sq_eq_one_iff.mpr hz₀)]; exact hcon i
  · rw [homogVec_dotProduct_homogMatrix_of_sq_eq_one (sq_eq_one_iff.mpr hz₀)]; exact hcon i

/-- Feasibility of `homogVec 1 x` for the homogenized QCQP is equivalent to feasibility of `x`
for the inhomogeneous QCQP. -/
theorem homogVec_one_mem_homogQCQPFeasibleSet_iff {ι N : Type*} [Fintype N]
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ} {x : N → ℝ} :
    homogVec 1 x ∈ homogQCQPFeasibleSet (fun i ↦ homogMatrix (Q i) (q i) (γ i)) ↔
      x ∈ qcqpFeasibleSet Q q γ := by
  rw [homogVec_mem_homogQCQPFeasibleSet_iff]; simp

/-- Every homogeneous quadratic form is invariant under sign negation `z ↦ -z`. -/
theorem neg_dotProduct_mulVec_neg {n : Type*} [Fintype n] (A : Matrix n n ℝ) (z : n → ℝ) :
    (-z) ⬝ᵥ (A *ᵥ (-z)) = z ⬝ᵥ (A *ᵥ z) := by
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Sign symmetry of the homogenized QCQP feasible set: `-z` is feasible if and only if `z` is
feasible. -/
theorem neg_mem_homogQCQPFeasibleSet_iff {ι N : Type*} [Fintype N]
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ} :
    -z ∈ homogQCQPFeasibleSet M ↔ z ∈ homogQCQPFeasibleSet M := by
  simp only [mem_homogQCQPFeasibleSet_iff, neg_dotProduct_mulVec_neg]

/-- Sign symmetry of homogenized QCQP optimality: `-z` is optimal if and only if `z` is
optimal. -/
theorem isHomogQCQPOptimal_neg_iff {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ} :
    IsHomogQCQPOptimal M₀ M (-z) ↔ IsHomogQCQPOptimal M₀ M z := by
  simp only [isHomogQCQPOptimal_iff, neg_mem_homogQCQPFeasibleSet_iff, neg_dotProduct_mulVec_neg]

/-- Equivalence of homogenized QCQP optimality at `homogVec 1 x` and inhomogeneous QCQP optimality
at `x`. -/
theorem isHomogQCQPOptimal_homogVec_one_iff {ι N : Type*} [Fintype N]
    {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ} {γ₀ : ℝ}
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ} {x : N → ℝ} :
    IsHomogQCQPOptimal (homogMatrix Q₀ q₀ γ₀) (fun i ↦ homogMatrix (Q i) (q i) (γ i))
      (homogVec 1 x) ↔ IsQCQPOptimal Q₀ q₀ γ₀ Q q γ x := by
  rw [isHomogQCQPOptimal_iff, isQCQPOptimal_iff, homogVec_one_mem_homogQCQPFeasibleSet_iff,
    homogVec_one_dotProduct_homogMatrix]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa only [homogVec_one_dotProduct_homogMatrix] using
      h (homogVec 1 y) (homogVec_one_mem_homogQCQPFeasibleSet_iff.mpr hy)
  · rw [eq_homogVec z] at hz ⊢
    obtain ⟨hz₀, hfeas⟩ := homogVec_mem_homogQCQPFeasibleSet_iff.mp hz
    rw [homogVec_dotProduct_homogMatrix_of_sq_eq_one (sq_eq_one_iff.mpr hz₀)]
    exact h _ hfeas

/-- Every outer product `vecMulVec z z` of a real vector with itself is symmetric. -/
theorem isSymm_vecMulVec {n : Type*} (z : n → ℝ) : (Matrix.vecMulVec z z).IsSymm := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- Every outer product `vecMulVec z z` of a real vector with itself is positive semidefinite. -/
theorem posSemidef_vecMulVec {n : Type*} (z : n → ℝ) : (Matrix.vecMulVec z z).PosSemidef := by
  have heq : Matrix.vecMulVec z z = fun a b ↦ star (z a) * z b := by ext a b; simp [vecMulVec_apply]
  exact heq ▸ TauCeti.posSemidef_rankOne z

/-! ### Convex SDP relaxation and rank-one optimality recovery -/

/-- Feasible set $\{Z \in S_+^{1+N} \mid (\forall i,\, \langle M_i, Z \rangle \le 0) \wedge
\langle M_{\mathrm{const}}, Z \rangle = 1\}$ of the semidefinite programming relaxation. -/
def sdpRelaxFeasibleSet {ι N : Type*} [Fintype N]
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    Set (Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :=
  {Z | Z.PosSemidef ∧ (∀ i, matInner (M i) Z ≤ 0) ∧ matInner (homogConstMatrix N) Z = 1}

/-- Definitional unfolding of `sdpRelaxFeasibleSet`. -/
theorem sdpRelaxFeasibleSet_def {ι N : Type*} [Fintype N]
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    sdpRelaxFeasibleSet M =
      {Z | Z.PosSemidef ∧ (∀ i, matInner (M i) Z ≤ 0) ∧ matInner (homogConstMatrix N) Z = 1} := rfl

/-- Membership characterization for `sdpRelaxFeasibleSet`. -/
@[simp, grind =]
theorem mem_sdpRelaxFeasibleSet_iff {ι N : Type*} [Fintype N]
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} :
    Z ∈ sdpRelaxFeasibleSet M ↔
      Z.PosSemidef ∧ (∀ i, matInner (M i) Z ≤ 0) ∧ matInner (homogConstMatrix N) Z = 1 := Iff.rfl

/-- Global optimality of `ZStar` for the SDP relaxation minimizing `matInner M₀` over
`sdpRelaxFeasibleSet M`. -/
def IsSDPRelaxOptimal {ι N : Type*} [Fintype N]
    (M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (ZStar : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) : Prop :=
  ZStar ∈ sdpRelaxFeasibleSet M ∧ IsMinOn (matInner M₀) (sdpRelaxFeasibleSet M) ZStar

/-- Definitional unfolding of `IsSDPRelaxOptimal` in terms of `IsMinOn`. -/
theorem isSDPRelaxOptimal_def {ι N : Type*} [Fintype N]
    (M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ)
    (ZStar : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    IsSDPRelaxOptimal M₀ M ZStar ↔
      ZStar ∈ sdpRelaxFeasibleSet M ∧ IsMinOn (matInner M₀) (sdpRelaxFeasibleSet M) ZStar := Iff.rfl

/-- Characterization of `IsSDPRelaxOptimal` by SDP feasibility and global lower bound over all
SDP-feasible matrices. -/
@[simp, grind =]
theorem isSDPRelaxOptimal_iff {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {ZStar : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} :
    IsSDPRelaxOptimal M₀ M ZStar ↔
      ZStar ∈ sdpRelaxFeasibleSet M ∧
        ∀ Z ∈ sdpRelaxFeasibleSet M, matInner M₀ ZStar ≤ matInner M₀ Z := by
  rw [isSDPRelaxOptimal_def, isMinOn_iff]

/-- The SDP relaxation feasible set `sdpRelaxFeasibleSet M` is convex. -/
theorem convex_sdpRelaxFeasibleSet {ι N : Type*} [Fintype N]
    (M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ) :
    Convex ℝ (sdpRelaxFeasibleSet M) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  obtain ⟨hPSD₁, hCon₁, hNorm₁⟩ := mem_sdpRelaxFeasibleSet_iff.mp hZ₁
  obtain ⟨hPSD₂, hCon₂, hNorm₂⟩ := mem_sdpRelaxFeasibleSet_iff.mp hZ₂
  rw [mem_sdpRelaxFeasibleSet_iff]
  refine ⟨(hPSD₁.smul ha).add (hPSD₂.smul hb), fun i ↦ ?_, ?_⟩
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hCon₁ i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hCon₂ i))
  · rw [matInner_add_right, matInner_smul_right, matInner_smul_right, hNorm₁, hNorm₂]
    linarith

/-- A rank-one outer product `vecMulVec z z` lies in `sdpRelaxFeasibleSet M` if and only if `z`
lies in `homogQCQPFeasibleSet M`. -/
theorem vecMulVec_mem_sdpRelaxFeasibleSet_iff {ι N : Type*} [Fintype N]
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ} :
    Matrix.vecMulVec z z ∈ sdpRelaxFeasibleSet M ↔ z ∈ homogQCQPFeasibleSet M := by
  rw [mem_sdpRelaxFeasibleSet_iff, mem_homogQCQPFeasibleSet_iff]
  simp only [matInner_vecMulVec]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨posSemidef_vecMulVec z, h⟩⟩

/-- Every feasible vector `z` of the homogenized QCQP lifts via `vecMulVec z z` to a feasible
matrix of the SDP relaxation. -/
theorem vecMulVec_mem_sdpRelaxFeasibleSet {ι N : Type*} [Fintype N]
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ}
    (hz : z ∈ homogQCQPFeasibleSet M) :
    Matrix.vecMulVec z z ∈ sdpRelaxFeasibleSet M :=
  vecMulVec_mem_sdpRelaxFeasibleSet_iff.mpr hz

/-- Relaxation lower bound: the objective value at any optimal SDP solution `ZStar` bounds from
below the homogeneous quadratic objective at every feasible vector `z` of the homogenized QCQP. -/
theorem matInner_le_dotProduct_of_isSDPRelaxOptimal {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {ZStar : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    (hOpt : IsSDPRelaxOptimal M₀ M ZStar) :
    ∀ z ∈ homogQCQPFeasibleSet M, matInner M₀ ZStar ≤ z ⬝ᵥ (M₀ *ᵥ z) := by
  intro z hz
  rw [← matInner_vecMulVec]
  exact (isSDPRelaxOptimal_iff.mp hOpt).2 _ (vecMulVec_mem_sdpRelaxFeasibleSet hz)

/-- Relaxation lower bound for general QCQPs: the SDP optimal objective value bounds from below
`quadEval Q₀ q₀ γ₀ x` at every feasible vector `x` of the inhomogeneous QCQP. -/
theorem matInner_le_quadEval_of_isSDPRelaxOptimal {ι N : Type*} [Fintype N]
    {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ} {γ₀ : ℝ}
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ}
    {ZStar : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    (hOpt : IsSDPRelaxOptimal (homogMatrix Q₀ q₀ γ₀)
      (fun i ↦ homogMatrix (Q i) (q i) (γ i)) ZStar) :
    ∀ x ∈ qcqpFeasibleSet Q q γ, matInner (homogMatrix Q₀ q₀ γ₀) ZStar ≤ quadEval Q₀ q₀ γ₀ x := by
  intro x hx
  rw [← homogVec_one_dotProduct_homogMatrix]
  exact matInner_le_dotProduct_of_isSDPRelaxOptimal hOpt (homogVec 1 x)
    (homogVec_one_mem_homogQCQPFeasibleSet_iff.mpr hx)

/-- If an optimal matrix `Z` of the SDP relaxation has rank-one outer-product form
`Z = vecMulVec z z`, then `z` is globally optimal for the homogenized QCQP. -/
theorem isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ}
    (hOpt : IsSDPRelaxOptimal M₀ M Z) (hRank1 : Z = Matrix.vecMulVec z z) :
    IsHomogQCQPOptimal M₀ M z := by
  subst hRank1
  rw [isHomogQCQPOptimal_iff]
  refine ⟨vecMulVec_mem_sdpRelaxFeasibleSet_iff.mp hOpt.1, fun w hw ↦ ?_⟩
  simpa only [matInner_vecMulVec] using matInner_le_dotProduct_of_isSDPRelaxOptimal hOpt w hw

/-- If an optimal matrix `Z` of the homogenized SDP relaxation has rank-one outer-product form
`Z = vecMulVec z z`, then scaling the tail coordinates by `z (Sum.inl ())` yields a globally
optimal solution of the inhomogeneous QCQP. -/
theorem isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec {ι N : Type*} [Fintype N]
    {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ} {γ₀ : ℝ}
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {z : Unit ⊕ N → ℝ}
    (hOpt : IsSDPRelaxOptimal (homogMatrix Q₀ q₀ γ₀)
      (fun i ↦ homogMatrix (Q i) (q i) (γ i)) Z)
    (hRank1 : Z = Matrix.vecMulVec z z) :
    IsQCQPOptimal Q₀ q₀ γ₀ Q q γ (z (Sum.inl ()) • fun j ↦ z (Sum.inr j)) := by
  have hHomog := isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hRank1
  have hz₀ : z (Sum.inl ()) = 1 ∨ z (Sum.inl ()) = -1 :=
    dotProduct_homogConstMatrix_eq_one_iff.mp hHomog.1.2
  rw [← isHomogQCQPOptimal_homogVec_one_iff]
  rcases hz₀ with h1 | hm1
  · have hz_eq : homogVec 1 (z (Sum.inl ()) • fun j ↦ z (Sum.inr j)) = z := by
      ext u
      rcases u with ⟨⟩ | j <;> simp [h1]
    rwa [hz_eq]
  · have hz_eq : homogVec 1 (z (Sum.inl ()) • fun j ↦ z (Sum.inr j)) = -z := by
      ext u
      rcases u with ⟨⟩ | j <;> simp [hm1]
    rw [hz_eq, isHomogQCQPOptimal_neg_iff]
    exact hHomog

/-- If an optimal matrix `Z` of the homogenized SDP relaxation has rank-one form
`Z = vecMulVec (homogVec 1 x) (homogVec 1 x)`, then `x` is globally optimal for the inhomogeneous
QCQP. -/
theorem isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec_homogVec_one {ι N : Type*} [Fintype N]
    {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ} {γ₀ : ℝ}
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {x : N → ℝ}
    (hOpt : IsSDPRelaxOptimal (homogMatrix Q₀ q₀ γ₀)
      (fun i ↦ homogMatrix (Q i) (q i) (γ i)) Z)
    (hRank1 : Z = Matrix.vecMulVec (homogVec 1 x) (homogVec 1 x)) :
    IsQCQPOptimal Q₀ q₀ γ₀ Q q γ x := by
  simpa using isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hRank1

/-- Every real positive-semidefinite matrix `Z` of rank `1` factors as a symmetric outer product
`Z = vecMulVec z z`. -/
theorem exists_vecMulVec_of_posSemidef_rank_eq_one {n : Type*} [Fintype n]
    {Z : Matrix n n ℝ} (hPSD : Z.PosSemidef) (hrank : Z.rank = 1) :
    ∃ z : n → ℝ, Z = Matrix.vecMulVec z z := by
  classical
  have hZ_ne : Z ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank
    exact zero_ne_one hrank
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : n, Z i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hZ_ne (Matrix.ext h)
  have hSymm : ∀ a b : n, Z a b = Z b a := fun a b ↦ by
    simpa using (hPSD.isHermitian.apply b a)
  have h00_pos : 0 < Z i₀ i₀ := by
    refine lt_of_le_of_ne hPSD.diag_nonneg fun h00 ↦ ?_
    let e : Fin 2 → n := ![i₀, j₀]
    let t : ℝ := -(Z j₀ j₀ + 1) / (2 * Z i₀ j₀)
    let v : Fin 2 → ℝ := ![t, 1]
    have hv : 0 ≤ star v ⬝ᵥ ((Z.submatrix e e) *ᵥ v) :=
      (hPSD.submatrix e).dotProduct_mulVec_nonneg v
    have hexp : star v ⬝ᵥ ((Z.submatrix e e) *ᵥ v) =
        t ^ 2 * Z i₀ i₀ + 2 * t * Z i₀ j₀ + Z j₀ j₀ := by
      simp only [v, e, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply,
        cons_val_zero, cons_val_one, cons_val_fin_one, hSymm j₀ i₀]
      ring
    have ht : 2 * t * Z i₀ j₀ + Z j₀ j₀ = -1 := by
      dsimp [t]
      field_simp [hij₀]
      ring
    rw [hexp, ← h00] at hv
    linarith
  have hcol_mem (i : n) : Z i ∈ LinearMap.range Z.mulVecLin := by
    refine ⟨Pi.single i 1, ?_⟩
    ext k
    simp [mulVec_single, hSymm k i]
  let v₀ : LinearMap.range Z.mulVecLin := ⟨Z i₀, hcol_mem i₀⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hi₀ : Z i₀ = 0 := congr_arg Subtype.val h0
    exact hij₀ (congr_fun hi₀ j₀)
  have hspan_top : Submodule.span ℝ ({v₀} : Set (LinearMap.range Z.mulVecLin)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hv₀]
    exact hrank.symm
  have hcol_smul (i : n) : Z i = (Z i₀ i / Z i₀ i₀) • Z i₀ := by
    have hmem : (⟨Z i, hcol_mem i⟩ : LinearMap.range Z.mulVecLin) ∈
        Submodule.span ℝ ({v₀} : Set (LinearMap.range Z.mulVecLin)) := by
      rw [hspan_top]
      trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hci : c • Z i₀ = Z i := congr_arg Subtype.val hc
    have hci₀ : c * Z i₀ i₀ = Z i i₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hci i₀
    have hc_eq : c = Z i₀ i / Z i₀ i₀ := by
      rw [eq_div_iff h00_pos.ne', hci₀, hSymm i i₀]
    rw [← hci, hc_eq]
  refine ⟨fun j ↦ Z i₀ j / Real.sqrt (Z i₀ i₀), ?_⟩
  ext i j
  have hsqrt_ne : Real.sqrt (Z i₀ i₀) ≠ 0 := (Real.sqrt_pos.mpr h00_pos).ne'
  have hij : Z i j = (Z i₀ i / Z i₀ i₀) * Z i₀ j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (hcol_smul i) j
  rw [hij, vecMulVec_apply]
  field_simp [h00_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt h00_pos.le]
  ring

/-- Theorem 2.7 (`\label{thmrank1opt}`): if an optimal matrix `Z` of the SDP relaxation satisfies
`Z.rank = 1`, then `Z = vecMulVec z z` for some `z` that is globally optimal for the homogenized
QCQP. -/
theorem isHomogQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one {ι N : Type*} [Fintype N]
    {M₀ : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {M : ι → Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    (hOpt : IsSDPRelaxOptimal M₀ M Z) (hRank : Z.rank = 1) :
    ∃ z : Unit ⊕ N → ℝ, Z = Matrix.vecMulVec z z ∧ IsHomogQCQPOptimal M₀ M z := by
  obtain ⟨z, hz⟩ := exists_vecMulVec_of_posSemidef_rank_eq_one hOpt.1.1 hRank
  exact ⟨z, hz, isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hz⟩

/-- Inhomogeneous consequence of Theorem 2.7 (`\label{thmrank1opt}`): if an optimal matrix `Z` of
the homogenized SDP relaxation satisfies `Z.rank = 1`, then there exists a globally optimal
solution `x` of the original inhomogeneous QCQP with `Z = vecMulVec (homogVec 1 x) (homogVec 1 x)`.
-/
theorem isQCQPOptimal_of_isSDPRelaxOptimal_rank_eq_one {ι N : Type*} [Fintype N]
    {Q₀ : Matrix N N ℝ} {q₀ : N → ℝ} {γ₀ : ℝ}
    {Q : ι → Matrix N N ℝ} {q : ι → N → ℝ} {γ : ι → ℝ}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ}
    (hOpt : IsSDPRelaxOptimal (homogMatrix Q₀ q₀ γ₀)
      (fun i ↦ homogMatrix (Q i) (q i) (γ i)) Z)
    (hRank : Z.rank = 1) :
    ∃ x : N → ℝ,
      Z = Matrix.vecMulVec (homogVec 1 x) (homogVec 1 x) ∧ IsQCQPOptimal Q₀ q₀ γ₀ Q q γ x := by
  obtain ⟨z, hz⟩ := exists_vecMulVec_of_posSemidef_rank_eq_one hOpt.1.1 hRank
  have hHomog := isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hz
  have hz₀ : z (Sum.inl ()) = 1 ∨ z (Sum.inl ()) = -1 :=
    dotProduct_homogConstMatrix_eq_one_iff.mp hHomog.1.2
  let x : N → ℝ := z (Sum.inl ()) • fun j ↦ z (Sum.inr j)
  have hZ_x : Z = Matrix.vecMulVec (homogVec 1 x) (homogVec 1 x) := by
    rcases hz₀ with h1 | hm1
    · have hz_eq : homogVec 1 x = z := by
        ext u; rcases u with ⟨⟩ | j <;> simp [x, h1]
      rw [hz_eq, hz]
    · have hz_eq : homogVec 1 x = -z := by
        ext u; rcases u with ⟨⟩ | j <;> simp [x, hm1]
      rw [hz_eq, hz]
      ext a b; simp [vecMulVec_apply]
  exact ⟨x, hZ_x, isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec_homogVec_one hOpt hZ_x⟩

/-! ### Positive-semidefinite border and null-vector lemmas on `Unit ⊕ N` -/

/-- For any positive-semidefinite matrix `Z` on `Unit ⊕ N` with unit top-left entry
`Z (Sum.inl ()) (Sum.inl ()) = 1`, each squared border entry `(Z (Sum.inl ()) (Sum.inr j)) ^ 2` is
bounded above by the corresponding diagonal entry `Z (Sum.inr j) (Sum.inr j)`. -/
theorem sq_le_diag_of_posSemidef_border_one {N : Type*}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} (hPSD : Z.PosSemidef)
    (h00 : Z (Sum.inl ()) (Sum.inl ()) = 1) (j : N) :
    (Z (Sum.inl ()) (Sum.inr j)) ^ 2 ≤ Z (Sum.inr j) (Sum.inr j) := by
  let c : ℝ := Z (Sum.inl ()) (Sum.inr j)
  let e : Fin 2 → Unit ⊕ N := ![Sum.inl (), Sum.inr j]
  let v : Fin 2 → ℝ := ![-c, 1]
  have hSymm : Z (Sum.inr j) (Sum.inl ()) = c := by
    simpa [c] using (hPSD.isHermitian.apply (Sum.inl ()) (Sum.inr j))
  have hv : 0 ≤ star v ⬝ᵥ ((Z.submatrix e e) *ᵥ v) :=
    (hPSD.submatrix e).dotProduct_mulVec_nonneg v
  have hexpand : star v ⬝ᵥ ((Z.submatrix e e) *ᵥ v) = -c ^ 2 + Z (Sum.inr j) (Sum.inr j) := by
    simp only [v, e, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, h00, hSymm, c]
    ring
  linarith

/-- If a positive-semidefinite matrix `Z` on `Unit ⊕ N` satisfies `Z (Sum.inl ()) (Sum.inl ()) = 1`,
`Z (Sum.inl ()) (Sum.inr rIdx) = 1`, and `Z (Sum.inr rIdx) (Sum.inr rIdx) ≤ 1`, then
`Z (Sum.inr rIdx) (Sum.inr rIdx) = 1` and the entire column indexed by `Sum.inr rIdx` agrees with
the border column indexed by `Sum.inl ()`. -/
theorem col_eq_border_of_posSemidef_border_one_diag_le_one {N : Type*}
    {Z : Matrix (Unit ⊕ N) (Unit ⊕ N) ℝ} {rIdx : N} (hPSD : Z.PosSemidef)
    (h00 : Z (Sum.inl ()) (Sum.inl ()) = 1) (h0r : Z (Sum.inl ()) (Sum.inr rIdx) = 1)
    (hrr : Z (Sum.inr rIdx) (Sum.inr rIdx) ≤ 1) :
    Z (Sum.inr rIdx) (Sum.inr rIdx) = 1 ∧
      ∀ i : Unit ⊕ N, Z i (Sum.inr rIdx) = Z i (Sum.inl ()) := by
  have hrr_ge : 1 ≤ Z (Sum.inr rIdx) (Sum.inr rIdx) := by
    simpa [h0r] using sq_le_diag_of_posSemidef_border_one hPSD h00 rIdx
  have hrr_eq : Z (Sum.inr rIdx) (Sum.inr rIdx) = 1 := le_antisymm hrr hrr_ge
  have hr0 : Z (Sum.inr rIdx) (Sum.inl ()) = 1 := by
    simpa [h0r] using (hPSD.isHermitian.apply (Sum.inl ()) (Sum.inr rIdx))
  refine ⟨hrr_eq, fun i ↦ ?_⟩
  let e : Fin 3 → Unit ⊕ N := ![Sum.inl (), Sum.inr rIdx, i]
  let w : Fin 3 → ℝ := ![1, -1, 0]
  have hw_quad : star w ⬝ᵥ ((Z.submatrix e e) *ᵥ w) = 0 := by
    simp only [w, e, star_trivial, dotProduct, mulVec, Fin.sum_univ_three, submatrix_apply,
      cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, h00, h0r, hr0, hrr_eq]
    ring
  have hw_null : (Z.submatrix e e) *ᵥ w = 0 :=
    (hPSD.submatrix e).dotProduct_mulVec_zero_iff.mp hw_quad
  have hi : ((Z.submatrix e e) *ᵥ w) 2 = 0 := congr_fun hw_null 2
  simp only [w, e, mulVec, dotProduct, Fin.sum_univ_three, submatrix_apply, cons_val_zero,
    cons_val_one, cons_val_two, tail_cons, head_cons] at hi
  linarith

/-! ### Concrete two-dimensional non-convex QCQP benchmarks -/

section Fin2Benchmarks

private theorem unit_default : (default : Unit) = () := rfl

/-! #### Benchmark 1: Non-convex QCQP on `Fin 2 → ℝ` with tight rank-one SDP optimum -/

/-- Indefinite objective matrix $\mathrm{diag}(-1, 1)$ on `Fin 2 → ℝ` for the tight SDP
benchmark. -/
def tightQCQPObjMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]

/-- Linear objective vector `![-1, 0]` on `Fin 2 → ℝ` for the tight SDP benchmark. -/
def tightQCQPObjVec : Fin 2 → ℝ := ![-1, 0]

/-- Unit-disk constraint matrix $I_2$ on `Fin 2 → ℝ` for the tight SDP benchmark. -/
def tightQCQPConMatrix (_ : Unit) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Zero linear constraint vector on `Fin 2 → ℝ` for the tight SDP benchmark. -/
def tightQCQPConVec (_ : Unit) : Fin 2 → ℝ := 0

/-- Constraint constant `-1` defining $x_0^2 + x_1^2 - 1 \le 0$ for the tight SDP benchmark. -/
def tightQCQPConConst (_ : Unit) : ℝ := -1

/-- Candidate primal optimizer `![1, 0]` on `Fin 2 → ℝ` for the tight SDP benchmark. -/
def tightQCQPOptVec : Fin 2 → ℝ := ![1, 0]

/-- Rank-one candidate SDP optimizer `vecMulVec (homogVec 1 ![1, 0]) (homogVec 1 ![1, 0])`. -/
def tightSDPOptMatrix : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  Matrix.vecMulVec (homogVec 1 tightQCQPOptVec) (homogVec 1 tightQCQPOptVec)

/-- The objective matrix `tightQCQPObjMatrix` is genuinely indefinite (not positive
semidefinite). -/
theorem not_posSemidef_tightQCQPObjMatrix : ¬ tightQCQPObjMatrix.PosSemidef := by
  intro hPSD
  have h00 : 0 ≤ tightQCQPObjMatrix 0 0 := hPSD.diag_nonneg
  norm_num [tightQCQPObjMatrix] at h00

private theorem quadEval_tight_obj (x : Fin 2 → ℝ) :
    quadEval tightQCQPObjMatrix tightQCQPObjVec 0 x = -(x 0) ^ 2 + (x 1) ^ 2 - 2 * x 0 := by
  simp only [quadEval_apply, tightQCQPObjMatrix, tightQCQPObjVec, dotProduct, mulVec,
    Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

private theorem quadEval_tight_con (x : Fin 2 → ℝ) :
    quadEval (tightQCQPConMatrix ()) (tightQCQPConVec ()) (tightQCQPConConst ()) x =
      (x 0) ^ 2 + (x 1) ^ 2 - 1 := by
  simp only [quadEval_apply, tightQCQPConMatrix, tightQCQPConVec, tightQCQPConConst, dotProduct,
    mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
    Pi.zero_apply]
  ring

/-- The rank-one matrix `tightSDPOptMatrix` is globally optimal for the SDP relaxation of the
non-convex tight QCQP benchmark, attaining objective value `-3`. -/
theorem isSDPRelaxOptimal_tightSDPOptMatrix :
    IsSDPRelaxOptimal (homogMatrix tightQCQPObjMatrix tightQCQPObjVec 0)
      (fun i ↦ homogMatrix (tightQCQPConMatrix i) (tightQCQPConVec i) (tightQCQPConConst i))
      tightSDPOptMatrix ∧
    matInner (homogMatrix tightQCQPObjMatrix tightQCQPObjVec 0) tightSDPOptMatrix = -3 := by
  have hPrimalFeas : tightQCQPOptVec ∈
      qcqpFeasibleSet tightQCQPConMatrix tightQCQPConVec tightQCQPConConst := by
    rw [mem_qcqpFeasibleSet_iff]
    rintro ⟨⟩
    rw [quadEval_tight_con]
    norm_num [tightQCQPOptVec]
  have hFeas := vecMulVec_mem_sdpRelaxFeasibleSet
    (homogVec_one_mem_homogQCQPFeasibleSet_iff.mpr hPrimalFeas)
  have hVal :
      matInner (homogMatrix tightQCQPObjMatrix tightQCQPObjVec 0) tightSDPOptMatrix = -3 := by
    rw [tightSDPOptMatrix, matInner_vecMulVec, homogVec_one_dotProduct_homogMatrix,
      quadEval_tight_obj]
    norm_num [tightQCQPOptVec]
  refine ⟨isSDPRelaxOptimal_iff.mpr ⟨hFeas, fun Z hZ ↦ ?_⟩, hVal⟩
  obtain ⟨hPSD, hCon, hNorm⟩ := mem_sdpRelaxFeasibleSet_iff.mp hZ
  rw [matInner_homogConstMatrix] at hNorm
  have hSymm01 : Z (Sum.inr 0) (Sum.inl ()) = Z (Sum.inl ()) (Sum.inr 0) := by
    simpa using (hPSD.isHermitian.apply (Sum.inl ()) (Sum.inr 0))
  have hc := hCon ()
  rw [matInner_eq_sum] at hc
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, unit_default,
    homogMatrix_inl_inl, homogMatrix_inl_inr, homogMatrix_inr_inl, homogMatrix_inr_inr,
    tightQCQPConMatrix, tightQCQPConVec, tightQCQPConConst, Pi.zero_apply, of_apply,
    cons_val_zero, cons_val_one, cons_val_fin_one] at hc
  have hDiag2 : 0 ≤ Z (Sum.inr 1) (Sum.inr 1) := hPSD.diag_nonneg
  let v : Unit ⊕ Fin 2 → ℝ := homogVec 1 ![-1, 0]
  have hv : 0 ≤ star v ⬝ᵥ (Z *ᵥ v) := hPSD.dotProduct_mulVec_nonneg v
  have hv_exp : star v ⬝ᵥ (Z *ᵥ v) =
      Z (Sum.inl ()) (Sum.inl ()) - 2 * Z (Sum.inl ()) (Sum.inr 0) +
        Z (Sum.inr 0) (Sum.inr 0) := by
    simp only [v, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Fin.sum_univ_two, unit_default, homogVec_inl, homogVec_inr, cons_val_zero,
      cons_val_one, cons_val_fin_one, hSymm01]
    ring
  have hObj_exp : matInner (homogMatrix tightQCQPObjMatrix tightQCQPObjVec 0) Z =
      -2 * Z (Sum.inl ()) (Sum.inr 0) - Z (Sum.inr 0) (Sum.inr 0) +
        Z (Sum.inr 1) (Sum.inr 1) := by
    rw [matInner_eq_sum]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, unit_default,
      homogMatrix_inl_inl, homogMatrix_inl_inr, homogMatrix_inr_inl, homogMatrix_inr_inr,
      tightQCQPObjMatrix, tightQCQPObjVec, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one, hSymm01]
    ring
  linarith

/-- Recovering the exact non-convex QCQP optimizer `tightQCQPOptVec` directly from the rank-one
SDP optimum via `isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec_homogVec_one`. -/
theorem isQCQPOptimal_tightQCQPOptVec :
    IsQCQPOptimal tightQCQPObjMatrix tightQCQPObjVec 0
      tightQCQPConMatrix tightQCQPConVec tightQCQPConConst tightQCQPOptVec :=
  isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec_homogVec_one
    isSDPRelaxOptimal_tightSDPOptMatrix.1 rfl

/-! #### Benchmark 2: Concrete QCQP on `Fin 2 → ℝ` with a strict non-rank-one SDP gap -/

/-- Coupled triangle objective matrix `!![0, 1; 1, 0]` on `Fin 2 → ℝ` for the SDP-gap benchmark. -/
def gapQCQPObjMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Linear objective vector `![1, 1]` on `Fin 2 → ℝ` for the SDP-gap benchmark. -/
def gapQCQPObjVec : Fin 2 → ℝ := ![1, 1]

/-- Four quadratic constraint matrices enforcing $x_0^2 = 1$ and $x_1^2 = 1$ via pairs of opposite
inequalities on `Fin 2 → ℝ`. -/
def gapQCQPConMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![-1, 0; 0, 0]
  | 2 => !![0, 0; 0, 1]
  | 3 => !![0, 0; 0, -1]

/-- Zero linear constraint vectors for the SDP-gap benchmark. -/
def gapQCQPConVec (_ : Fin 4) : Fin 2 → ℝ := 0

/-- Constraint constants `![-1, 1, -1, 1]` enforcing $x_0^2 = 1$ and $x_1^2 = 1$. -/
def gapQCQPConConst : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => -1
  | 3 => 1

/-- Equiangular rank-two positive-semidefinite matrix on `Unit ⊕ Fin 2` with unit diagonal and all
off-diagonal entries equal to `-1 / 2`. -/
noncomputable def gapSDPOptMatrix : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.replicateRow Unit ![-2⁻¹, -2⁻¹])
    (Matrix.replicateCol Unit ![-2⁻¹, -2⁻¹]) !![1, -2⁻¹; -2⁻¹, 1]

/-- Feasibility for the SDP-gap QCQP characterizes the binary hypercube $\{-1, 1\}^2$. -/
theorem mem_qcqpFeasibleSet_gap_iff (x : Fin 2 → ℝ) :
    x ∈ qcqpFeasibleSet gapQCQPConMatrix gapQCQPConVec gapQCQPConConst ↔
      (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1) := by
  rw [mem_qcqpFeasibleSet_iff, ← sq_eq_one_iff, ← sq_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [quadEval_apply, gapQCQPConMatrix, gapQCQPConVec, gapQCQPConConst, dotProduct,
      mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
      Pi.zero_apply] at h0 h1 h2 h3
    exact ⟨by nlinarith, by nlinarith⟩
  · fin_cases i <;>
      · simp only [quadEval_apply, gapQCQPConMatrix, gapQCQPConVec, gapQCQPConConst, dotProduct,
          mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
          Pi.zero_apply]
        nlinarith

/-- Exact QCQP optimum for the SDP-gap benchmark: `![1, -1]` is globally optimal with objective
value `-2`. -/
theorem isQCQPOptimal_gap :
    IsQCQPOptimal gapQCQPObjMatrix gapQCQPObjVec 0
      gapQCQPConMatrix gapQCQPConVec gapQCQPConConst ![1, -1] ∧
    quadEval gapQCQPObjMatrix gapQCQPObjVec 0 ![1, -1] = -2 := by
  have hObj (x : Fin 2 → ℝ) :
      quadEval gapQCQPObjMatrix gapQCQPObjVec 0 x = 2 * x 0 * x 1 + 2 * x 0 + 2 * x 1 := by
    simp only [quadEval_apply, gapQCQPObjMatrix, gapQCQPObjVec, dotProduct, mulVec,
      Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hFeas : (![1, -1] : Fin 2 → ℝ) ∈
      qcqpFeasibleSet gapQCQPConMatrix gapQCQPConVec gapQCQPConConst := by
    rw [mem_qcqpFeasibleSet_gap_iff]; simp
  refine ⟨isQCQPOptimal_iff.mpr ⟨hFeas, fun x hx ↦ ?_⟩, by rw [hObj]; norm_num⟩
  obtain ⟨hx0 | hx0, hx1 | hx1⟩ := (mem_qcqpFeasibleSet_gap_iff x).mp hx <;>
    · simp only [hObj, hx0, hx1, cons_val_zero, cons_val_one, cons_val_fin_one]; norm_num

/-- The equiangular matrix `gapSDPOptMatrix` is positive semidefinite. -/
theorem posSemidef_gapSDPOptMatrix : gapSDPOptMatrix.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · rfl
    · fin_cases j <;> simp [gapSDPOptMatrix]
    · fin_cases i <;> simp [gapSDPOptMatrix]
    · fin_cases i <;> fin_cases j <;> simp [gapSDPOptMatrix]
  · have hquad : star v ⬝ᵥ (gapSDPOptMatrix *ᵥ v) =
        2⁻¹ * ((v (Sum.inl ()) - v (Sum.inr 0)) ^ 2 + (v (Sum.inl ()) - v (Sum.inr 1)) ^ 2 +
          (v (Sum.inr 0) - v (Sum.inr 1)) ^ 2) := by
      simp only [gapSDPOptMatrix, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
        Fintype.sum_unique, Fin.sum_univ_two, unit_default, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, replicateRow_apply,
        replicateCol_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    rw [hquad]; positivity

/-- The matrix `gapSDPOptMatrix` is globally optimal for the SDP relaxation with optimal value
`-3`, strictly below the exact QCQP minimum `-2`, and admits no rank-one factorization. -/
theorem isSDPRelaxOptimal_gapSDPOptMatrix_and_strict_gap :
    IsSDPRelaxOptimal (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0)
      (fun i ↦ homogMatrix (gapQCQPConMatrix i) (gapQCQPConVec i) (gapQCQPConConst i))
      gapSDPOptMatrix ∧
    matInner (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0) gapSDPOptMatrix = -3 ∧
    matInner (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0) gapSDPOptMatrix <
      quadEval gapQCQPObjMatrix gapQCQPObjVec 0 ![1, -1] ∧
    ∀ z : Unit ⊕ Fin 2 → ℝ, gapSDPOptMatrix ≠ Matrix.vecMulVec z z := by
  have hFeas : gapSDPOptMatrix ∈ sdpRelaxFeasibleSet
      (fun i ↦ homogMatrix (gapQCQPConMatrix i) (gapQCQPConVec i) (gapQCQPConConst i)) := by
    rw [mem_sdpRelaxFeasibleSet_iff, matInner_homogConstMatrix]
    refine ⟨posSemidef_gapSDPOptMatrix, fun i ↦ ?_, rfl⟩
    fin_cases i <;>
      · rw [matInner_eq_sum]
        simp [Fintype.sum_sum_type, Fin.sum_univ_two, gapSDPOptMatrix, gapQCQPConMatrix,
          gapQCQPConVec, gapQCQPConConst]
  have hVal :
      matInner (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0) gapSDPOptMatrix = -3 := by
    rw [matInner_eq_sum]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, unit_default,
      homogMatrix_inl_inl, homogMatrix_inl_inr, homogMatrix_inr_inl, homogMatrix_inr_inr,
      gapSDPOptMatrix, gapQCQPObjMatrix, gapQCQPObjVec, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, replicateRow_apply, replicateCol_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    norm_num
  have hOpt : IsSDPRelaxOptimal (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0)
      (fun i ↦ homogMatrix (gapQCQPConMatrix i) (gapQCQPConVec i) (gapQCQPConConst i))
      gapSDPOptMatrix := by
    rw [isSDPRelaxOptimal_iff]
    refine ⟨hFeas, fun Z hZ ↦ ?_⟩
    obtain ⟨hPSD, hCon, hNorm⟩ := mem_sdpRelaxFeasibleSet_iff.mp hZ
    rw [matInner_homogConstMatrix] at hNorm
    have hc0 := hCon 0; have hc2 := hCon 2
    rw [matInner_eq_sum] at hc0 hc2
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, unit_default,
      homogMatrix_inl_inl, homogMatrix_inl_inr, homogMatrix_inr_inl, homogMatrix_inr_inr,
      gapQCQPConMatrix, gapQCQPConVec, gapQCQPConConst, Pi.zero_apply, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one] at hc0 hc2
    let ones : Unit ⊕ Fin 2 → ℝ := fun _ ↦ 1
    have hones : 0 ≤ star ones ⬝ᵥ (Z *ᵥ ones) := hPSD.dotProduct_mulVec_nonneg ones
    have hones_exp : star ones ⬝ᵥ (Z *ᵥ ones) =
        Z (Sum.inl ()) (Sum.inl ()) + Z (Sum.inr 0) (Sum.inr 0) + Z (Sum.inr 1) (Sum.inr 1) +
          matInner (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0) Z := by
      rw [matInner_eq_sum]
      simp only [ones, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
        Fintype.sum_unique, Fin.sum_univ_two, unit_default, homogMatrix_inl_inl,
        homogMatrix_inl_inr, homogMatrix_inr_inl, homogMatrix_inr_inr, gapQCQPObjMatrix,
        gapQCQPObjVec, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    linarith
  have hGap : matInner (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0) gapSDPOptMatrix <
      quadEval gapQCQPObjMatrix gapQCQPObjVec 0 ![1, -1] := by
    rw [hVal, isQCQPOptimal_gap.2]; norm_num
  refine ⟨hOpt, hVal, hGap, fun z hz ↦ ?_⟩
  have hQCQPOpt := isQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hz
  have hHomogOpt := isHomogQCQPOptimal_of_isSDPRelaxOptimal_vecMulVec hOpt hz
  have hzVal : z ⬝ᵥ (homogMatrix gapQCQPObjMatrix gapQCQPObjVec 0 *ᵥ z) = -3 := by
    rw [← matInner_vecMulVec, ← hz, hVal]
  have hsq : (z (Sum.inl ())) ^ 2 = 1 :=
    sq_eq_one_iff.mpr (dotProduct_homogConstMatrix_eq_one_iff.mp hHomogOpt.1.2)
  rw [eq_homogVec z, homogVec_dotProduct_homogMatrix_of_sq_eq_one hsq] at hzVal
  have hge := (isQCQPOptimal_iff.mp isQCQPOptimal_gap.1).2 _ hQCQPOpt.1
  linarith [isQCQPOptimal_gap.2]

end Fin2Benchmarks

end Papers.arxiv_2601_17750
