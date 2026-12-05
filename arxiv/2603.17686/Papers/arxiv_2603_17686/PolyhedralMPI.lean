module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Gheorghe, Daniel Ioan, Cristian
   Flutur, Ionela Prodan, Florin Stoican, "On maximal positive invariant set computation for
   rank-deficient linear systems", arXiv:2603.17686 (v1), https://arxiv.org/abs/2603.17686.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17686.Preliminaries
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur Reduction and Polyhedral Maximal Positively Invariant Set Computation

This module formalizes Section 3 and Section 4.1
(`\label{sec:main_idea}`, Proposition 1 `\label{prop:p}`) of `arXiv:2603.17686v1`:
- Orthogonal Schur power factorization $A_\circ^k = (U S U^\top)^k = U S^k U^\top$
  (`chapters/3_problem_statement.tex:80`), rank deficiency ($\det A_\circ = 0$ and
  $0 \in \mathrm{eig}(A_\circ)$) when the $(2,2)$ Schur block $S_{22}$ is nilpotent, and deadbeat
  finite-step termination.
- Block upper-triangular Schur decomposition `\eqref{eq:schur}`
  $A_\circ = U \begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix} U^\top$ with nilpotent
  $(2,2)$ block $S_{22}$ (`\eqref{eq:nilpotent}`) and transition coupling matrix
  $T = \sum_{i=0}^p S_{11}^{-i} S_{12} S_{22}^i$ (`\eqref{eq:T}`).
- Transformed coordinates $y_k = U^\top x_k$ (`\eqref{eq:y_dynamics}`, `\eqref{eq:y_set}`),
  exact block power state evolution (`\eqref{eq:dynamics}`), nilpotent truncation
  (`\eqref{eq:dynamics_nilpotent}`), reduced dynamics $z_{k+1} = S_{11} z_k$ (`\eqref{eq:z}`), and
  reduced polyhedral constraint set $\mathcal{Z} = \{z : F U_1 z \le \theta\}$ (`\eqref{eq:z_set}`).
- Proposition 1 (`\label{prop:p}`, eqs. `\eqref{eq:mpi-schur}`--`\eqref{eq:mpi_z}`) decomposing
  the MPI set $\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$ into the first $p$ steps $\Phi_x^{[1]}$ and
  the lifted reduced MPI set $\Phi_x^{[2]}$, together with infinite-horizon fixed-point transfer
  and concrete counterexamples for the two typographical discrepancies in `\eqref{eq:mpi-schur_2}`
  and `\eqref{eq:nilpotent}`.

## Main declarations

- `Papers.arxiv_2603_17686.orthogonal_conj_pow`: $(U S U^\top)^k = U S^k U^\top$.
- `Papers.arxiv_2603_17686.schurBlockMatrix`: block upper-triangular Schur matrix
  $\begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix}$ (`\eqref{eq:schur}`).
- `Papers.arxiv_2603_17686.schurBlockMatrix_pow`: closed-form block formula for $S^k$
  (`\eqref{eq:dynamics}`).
- `Papers.arxiv_2603_17686.schurTransitionMatrix`: coupling matrix
  $T = \sum_{i=0}^p S_{11}^{-i} S_{12} S_{22}^i$ (`\eqref{eq:T}`).
- `Papers.arxiv_2603_17686.schurStateEvolution_nilpotent`: nilpotent state evolution
  (`\eqref{eq:dynamics_nilpotent_a}`, `\eqref{eq:dynamics_nilpotent_b}`).
- `Papers.arxiv_2603_17686.reducedInitialState_eq`: reduced state trajectory $z_k = y_{1, k+p}$
  satisfying $z_{k+1} = S_{11} z_k$ and $z_0 = S_{11}^p y_{1,0} + S_{11}^{p-1} T y_{2,0}$
  (`\eqref{eq:z}`).
- `Papers.arxiv_2603_17686.prop_polyhedral_mpi`: Proposition 1 (`\label{prop:p}`,
  eqs. `\eqref{eq:mpi-schur}`--`\eqref{eq:mpi_z}`).
- `Papers.arxiv_2603_17686.prop_polyhedral_mpi_of_pow_succ_eq_zero`: Proposition 1 under
  $(S_{22})^{p+1} = 0$ with split at index $p + 1$.
- `Papers.arxiv_2603_17686.counterexample_prop_p_untransposed_U`: counterexample to the
  untransposed $U x$ typo in `\eqref{eq:mpi-schur_2}`.
- `Papers.arxiv_2603_17686.counterexample_prop_p_nilpotent_p_plus_one`: counterexample to the
  step-$p$ split when $(S_{22})^{p+1} = 0$ but $(S_{22})^p \ne 0$.

## Source correspondence

- `chapters/3_problem_statement.tex:15-82`: zero eigenvalues, deadbeat control, and
  $A_\circ^k = (U S U^\top)^k = U S^k U^\top$.
- `chapters/4_main_idea.tex:9-108`: Proposition 1, eqs. `\eqref{eq:schur}`,
  `\eqref{eq:nilpotent}`, `\eqref{eq:T}`, `\eqref{eq:mpi-schur}`, `\eqref{eq:mpi-schur_1}`,
  `\eqref{eq:mpi-schur_2}`, `\eqref{eq:mpi_z}`, `\eqref{eq:y_dynamics}`, `\eqref{eq:y_set}`,
  `\eqref{eq:dynamics}`, `\eqref{eq:dynamics_nilpotent}`, `\eqref{eq:z}`, `\eqref{eq:z_set}`.

## Formalization Notes

- In Proposition 1 (`\eqref{eq:mpi-schur_2}`, `chapters/4_main_idea.tex:45`), the factor $U x$
  must be $U^\top x$ to match the change of coordinates $y = U^\top x$ used in the proof (line 59)
  and in Proposition 2 (`\eqref{eq:omega_x_2_cz}`, line 135); see
  `counterexample_prop_p_untransposed_U`.
- In Proposition 1 (`\eqref{eq:nilpotent}`, `chapters/4_main_idea.tex:22`), the nilpotency
  condition for the step-$p$ split `\eqref{eq:mpi-schur_1}`--`\eqref{eq:mpi-schur_2}` (where
  $y_{2, k} = 0$ for all $k \ge p$ and $z_0 = y_{1, p} = S_{11}^p y_{1,0} + S_{11}^{p-1} T y_{2,0}$)
  is $(S_{22})^p = 0$ (matching Section 5, `chapters/5_illustrative_example.tex:18`, and Remark 3,
  `chapters/4_main_idea.tex:230`), or equivalently under $(S_{22})^{p+1} = 0$ the split index is
  $p + 1$; see `counterexample_prop_p_nilpotent_p_plus_one`.
-/

public section

namespace Papers.arxiv_2603_17686

open Matrix Set
open scoped BigOperators

/-! ### Section 3: Orthogonal Schur powers, zero eigenvalues, and rank deficiency -/

section SchurPowers

variable {n m d₁ d₂ : Type*}

/-- Under an orthogonal factorization $A_\circ = U S U^\top$ with $U^\top U = I$ and
$U U^\top = I$, matrix powers satisfy $A_\circ^k = (U S U^\top)^k = U S^k U^\top$
(`chapters/3_problem_statement.tex:80`, `chapters/4_main_idea.tex:70`). -/
theorem orthogonal_conj_pow [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : Matrix n m ℝ) (S : Matrix m m ℝ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (k : ℕ) :
    (U * S * Uᵀ) ^ k = U * (S ^ k) * Uᵀ := by
  induction k with
  | zero =>
    simp [hUUt]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (U * S ^ k * Uᵀ) * (U * S * Uᵀ)
        = U * S ^ k * (Uᵀ * U) * S * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (S ^ k * S) * Uᵀ := by simp [hUtU, Matrix.mul_assoc]

/-- Transformed state trajectory under $A_\circ = U S U^\top$ with $U^\top U = I$:
$U^\top (A_\circ^k x_0) = S^k (U^\top x_0)$ (`\eqref{eq:y_dynamics}`). -/
theorem orthogonal_conj_pow_mulVec [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : Matrix n m ℝ) (S : Matrix m m ℝ) (hUtU : Uᵀ * U = 1) (x₀ : n → ℝ) (k : ℕ) :
    Uᵀ *ᵥ (((U * S * Uᵀ) ^ k) *ᵥ x₀) = (S ^ k) *ᵥ (Uᵀ *ᵥ x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc
      Uᵀ *ᵥ ((U * S * Uᵀ) *ᵥ (((U * S * Uᵀ) ^ k) *ᵥ x₀))
        = ((Uᵀ * U) * S) *ᵥ (Uᵀ *ᵥ (((U * S * Uᵀ) ^ k) *ᵥ x₀)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = S *ᵥ ((S ^ k) *ᵥ (Uᵀ *ᵥ x₀)) := by rw [hUtU, Matrix.one_mul, ih]
      _ = (S ^ (k + 1)) *ᵥ (Uᵀ *ᵥ x₀) := by rw [pow_succ', mulVec_mulVec]

/-- Block upper-triangular Schur matrix
$S = \begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix}$ (`\eqref{eq:schur}`). -/
def schurBlockMatrix (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) :
    Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
  Matrix.fromBlocks S₁₁ S₁₂ 0 S₂₂

@[simp]
lemma schurBlockMatrix_mulVec [Fintype d₁] [Fintype d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ)
    (y₁ : d₁ → ℝ) (y₂ : d₂ → ℝ) :
    schurBlockMatrix S₁₁ S₁₂ S₂₂ *ᵥ Sum.elim y₁ y₂ =
      Sum.elim (S₁₁ *ᵥ y₁ + S₁₂ *ᵥ y₂) (S₂₂ *ᵥ y₂) := by
  simp [schurBlockMatrix, fromBlocks_mulVec]

/-- Submatrix $U_1 \in \mathbb{R}^{n \times d_1}$ gathering the first $d_1$ columns of $U$
(`chapters/4_main_idea.tex:53`). -/
def firstCols (U : Matrix n (d₁ ⊕ d₂) ℝ) : Matrix n d₁ ℝ :=
  Matrix.of fun i j ↦ U i (Sum.inl j)

/-- Submatrix $U_2 \in \mathbb{R}^{n \times d_2}$ gathering the remaining $d_2$ columns of $U$
(`chapters/4_main_idea.tex:53`). -/
def secondCols (U : Matrix n (d₁ ⊕ d₂) ℝ) : Matrix n d₂ ℝ :=
  Matrix.of fun i j ↦ U i (Sum.inr j)

@[simp]
lemma stackCols_firstCols_secondCols (U : Matrix n (d₁ ⊕ d₂) ℝ) :
    stackCols (firstCols U) (secondCols U) = U := by
  ext i (j | j) <;> simp [firstCols, secondCols]

lemma mulVec_sumElim_eq_firstCols_add_secondCols [Fintype d₁] [Fintype d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (y₁ : d₁ → ℝ) (y₂ : d₂ → ℝ) :
    U *ᵥ Sum.elim y₁ y₂ = firstCols U *ᵥ y₁ + secondCols U *ᵥ y₂ := by
  conv_lhs => rw [← stackCols_firstCols_secondCols U]
  exact stackCols_mulVec (firstCols U) (secondCols U) y₁ y₂

@[simp]
lemma transpose_mulVec_comp_inl [Fintype n] (U : Matrix n (d₁ ⊕ d₂) ℝ) (x : n → ℝ) :
    (Uᵀ *ᵥ x) ∘ Sum.inl = (firstCols U)ᵀ *ᵥ x := by
  ext j
  rfl

@[simp]
lemma transpose_mulVec_comp_inr [Fintype n] (U : Matrix n (d₁ ⊕ d₂) ℝ) (x : n → ℝ) :
    (Uᵀ *ᵥ x) ∘ Sum.inr = (secondCols U)ᵀ *ᵥ x := by
  ext j
  rfl

lemma firstCols_transpose_mul_firstCols [Fintype n] [DecidableEq d₁] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (hUtU : Uᵀ * U = 1) :
    (firstCols U)ᵀ * firstCols U = 1 := by
  ext i j
  have h := congr_fun (congr_fun hUtU (Sum.inl i)) (Sum.inl j)
  simpa [firstCols, Matrix.mul_apply, Matrix.one_apply] using h

lemma secondCols_transpose_mul_firstCols [Fintype n] [DecidableEq d₁] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (hUtU : Uᵀ * U = 1) :
    (secondCols U)ᵀ * firstCols U = 0 := by
  ext i j
  have h := congr_fun (congr_fun hUtU (Sum.inr i)) (Sum.inl j)
  simpa [firstCols, secondCols, Matrix.mul_apply, Matrix.one_apply] using h

/-- Predicate $0 \in \mathrm{eig}(A)$ stating that $A$ has a nonzero null vector $A v = 0$
(`chapters/3_problem_statement.tex:15`). -/
def HasZeroEigenvalue [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0

lemma hasZeroEigenvalue_def [Fintype n] (A : Matrix n n ℝ) :
    HasZeroEigenvalue A = (∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0) := by rfl

@[simp]
lemma hasZeroEigenvalue_iff [Fintype n] (A : Matrix n n ℝ) :
    HasZeroEigenvalue A ↔ ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by rfl

/-- Every eigenvalue $\mu$ of a nilpotent matrix $S_{22}$ ($S_{22}^m = 0$) is zero:
$\mathrm{eig}(S_{22}) = \{0\}$ (`\eqref{eq:nilpotent}`). -/
theorem eigenvalue_eq_zero_of_pow_eq_zero [Fintype d₂] [DecidableEq d₂]
    (S₂₂ : Matrix d₂ d₂ ℝ) {m : ℕ} (hnil : S₂₂ ^ m = 0) {μ : ℝ} {v : d₂ → ℝ} (hv : v ≠ 0)
    (heig : S₂₂ *ᵥ v = μ • v) :
    μ = 0 := by
  have hpow : ∀ k : ℕ, (S₂₂ ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, pow_succ]
  have hm := hpow m
  rw [hnil, zero_mulVec] at hm
  rcases smul_eq_zero.mp hm.symm with hμm | hvv
  · exact eq_zero_of_pow_eq_zero hμm
  · exact (hv hvv).elim

/-- If $S_{22}$ is nilpotent ($S_{22}^m = 0$) on a positive-dimensional space $d_2$, then
$\det(\mathrm{schurBlockMatrix}\ S_{11}\ S_{12}\ S_{22}) = 0$
(`chapters/3_problem_statement.tex:15-82`). -/
theorem det_schur_eq_zero_of_pow_eq_zero [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Nonempty d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) {m : ℕ}
    (hnil : S₂₂ ^ m = 0) :
    (schurBlockMatrix S₁₁ S₁₂ S₂₂).det = 0 := by
  have hdet₂₂ : S₂₂.det = 0 := by
    cases m with
    | zero =>
      simp at hnil
    | succ k =>
      have hpow : S₂₂.det ^ (k + 1) = 0 := by
        rw [← det_pow, hnil, det_zero]
      exact eq_zero_of_pow_eq_zero hpow
  rw [schurBlockMatrix, det_fromBlocks_zero₂₁, hdet₂₂, mul_zero]

/-- Deadbeat control termination (`chapters/3_problem_statement.tex:20`): if all closed-loop
eigenvalues are at $\lambda = 0$ so that $A_\circ^p = 0$, and the origin satisfies the constraints
$0 \in \overline{\mathcal{X}}$, then the standard MPI recurrence terminates by step $p$:
$\Omega_p = \Omega_{p+1} = \Omega_\infty$. -/
theorem mpiSeq_deadbeat_fixed [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (p : ℕ) (hnil : A₀ ^ p = 0) (h0 : (0 : n → ℝ) ∈ Xbar) :
    mpiSeq A₀ Xbar p = mpiSeq A₀ Xbar (p + 1) ∧
      mpiSeq A₀ Xbar p = maximalPositivelyInvariantSet A₀ Xbar := by
  have hfix : mpiSeq A₀ Xbar p = mpiSeq A₀ Xbar (p + 1) := by
    rw [mpiSeq_eq_mpiFiniteSet, mpiSeq_eq_mpiFiniteSet]
    ext x
    simp only [mem_mpiFiniteSet_iff]
    constructor
    · intro hx k hk
      rcases Nat.of_le_succ hk with hle | rfl
      · exact hx k hle
      · rw [pow_succ', hnil, Matrix.mul_zero, zero_mulVec]
        exact h0
    · intro hx k hk
      exact hx k (Nat.le_succ_of_le hk)
  exact ⟨hfix, mpiSeq_eq_maximalPositivelyInvariantSet_of_fixed A₀ Xbar p hfix⟩

end SchurPowers

/-! ### Section 4.1: Block Schur dynamics, nilpotent truncation, and Proposition 1 -/

section PolyhedralSchurMPI

variable {n q d₁ d₂ : Type*}

/-- Upper-right $(1,2)$ coupling block $\sum_{i=0}^{k-1} S_{11}^{k-1-i} S_{12} S_{22}^i$ of the
$k$-th power of $\begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix}$
(`\eqref{eq:dynamics}`). -/
def schurCouplingSum [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (k : ℕ) :
    Matrix d₁ d₂ ℝ :=
  ∑ i ∈ Finset.range k, (S₁₁ ^ (k - 1 - i)) * S₁₂ * (S₂₂ ^ i)

@[simp]
lemma schurCouplingSum_zero [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) :
    schurCouplingSum S₁₁ S₁₂ S₂₂ 0 = 0 := by
  simp [schurCouplingSum]

private lemma matrix_sum_mul {ι α β γ : Type*} [Fintype β] (s : Finset ι)
    (f : ι → Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (∑ x ∈ s, f x) * B = ∑ x ∈ s, f x * B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mul, ih]

private lemma matrix_mul_sum {ι α β γ : Type*} [Fintype β] (A : Matrix α β ℝ)
    (s : Finset ι) (f : ι → Matrix β γ ℝ) :
    A * (∑ x ∈ s, f x) = ∑ x ∈ s, A * f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mul_add, ih]

lemma schurCouplingSum_succ [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (k : ℕ) :
    schurCouplingSum S₁₁ S₁₂ S₂₂ (k + 1) =
      (S₁₁ ^ k) * S₁₂ + schurCouplingSum S₁₁ S₁₂ S₂₂ k * S₂₂ := by
  rw [schurCouplingSum, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Matrix.mul_one]
  rw [add_comm]
  congr 1
  rw [schurCouplingSum, matrix_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : k - (i + 1) = k - 1 - i := by omega
  rw [hsub, pow_succ, ← Matrix.mul_assoc]

/-- Exact block formula for powers of the upper-triangular Schur matrix:
$\begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix}^k =
\begin{bmatrix} S_{11}^k & \sum_{i=0}^{k-1} S_{11}^{k-1-i} S_{12} S_{22}^i \\ 0 & S_{22}^k
\end{bmatrix}$ (`\eqref{eq:dynamics}`). -/
theorem schurBlockMatrix_pow [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (k : ℕ) :
    schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ k =
      schurBlockMatrix (S₁₁ ^ k) (schurCouplingSum S₁₁ S₁₂ S₂₂ k) (S₂₂ ^ k) := by
  induction k with
  | zero =>
    simp [schurBlockMatrix, fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih]
    simp [schurBlockMatrix, fromBlocks_multiply, pow_succ, schurCouplingSum_succ]

/-- Componentwise state evolution in Schur coordinates (`\eqref{eq:dynamics}`,
`chapters/4_main_idea.tex:76-80`): for $y_k = S^k \begin{bmatrix} y_{1,0} \\ y_{2,0} \end{bmatrix}$,
$y_{1, k+1} = S_{11}^{k+1} y_{1,0} + \sum_{i=0}^k S_{11}^{k-i} S_{12} S_{22}^i y_{2,0}$ and
$y_{2, k+1} = S_{22}^{k+1} y_{2,0}$. -/
theorem schurStateEvolution_succ [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ)
    (y₁₀ : d₁ → ℝ) (y₂₀ : d₂ → ℝ) (k : ℕ) :
    ((schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (k + 1)) *ᵥ Sum.elim y₁₀ y₂₀) =
      Sum.elim
        ((S₁₁ ^ (k + 1)) *ᵥ y₁₀ +
          (∑ i ∈ Finset.range (k + 1), (S₁₁ ^ (k - i)) * S₁₂ * (S₂₂ ^ i)) *ᵥ y₂₀)
        ((S₂₂ ^ (k + 1)) *ᵥ y₂₀) := by
  rw [schurBlockMatrix_pow, schurBlockMatrix_mulVec]
  rfl

/-- Transition coupling matrix $T = \sum_{i=0}^p (S_{11})^{-i} S_{12} (S_{22})^i$
(`\eqref{eq:T}`). -/
def schurTransitionMatrix [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ) :
    Matrix d₁ d₂ ℝ :=
  ∑ i ∈ Finset.range (p + 1), (S₁₁_inv ^ i) * S₁₂ * (S₂₂ ^ i)

lemma schurTransitionMatrix_def [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ) :
    schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p =
      ∑ i ∈ Finset.range (p + 1), (S₁₁_inv ^ i) * S₁₂ * (S₂₂ ^ i) := by
  rfl

private lemma pow_sub_eq_pow_mul_inv_pow [Fintype d₁] [DecidableEq d₁]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (hR : S₁₁ * S₁₁_inv = 1) {k i : ℕ} (hik : i ≤ k) :
    S₁₁ ^ (k - i) = (S₁₁ ^ k) * (S₁₁_inv ^ i) := by
  have hmul : (S₁₁ ^ (k - i)) * (S₁₁ ^ i) * (S₁₁_inv ^ i) = S₁₁ ^ (k - i) := by
    have cancel_pow : ∀ m : ℕ, (S₁₁ ^ m) * (S₁₁_inv ^ m) = 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          (S₁₁ ^ (m + 1)) * (S₁₁_inv ^ (m + 1))
            = (S₁₁ ^ m) * (S₁₁ * S₁₁_inv) * (S₁₁_inv ^ m) := by
              rw [pow_succ, pow_succ']
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hR, Matrix.mul_one, ih]
    rw [Matrix.mul_assoc, cancel_pow i, Matrix.mul_one]
  rw [← pow_add, Nat.sub_add_cancel hik] at hmul
  exact hmul.symm

/-- Nilpotent truncation of the Schur state evolution (`\eqref{eq:dynamics_nilpotent_a}`,
`\eqref{eq:dynamics_nilpotent_b}`): when $S_{11} S_{11}^{-1} = I$ and $(S_{22})^{p+1} = 0$,
$y_{1, k+1} = S_{11}^{k+1} y_{1,0} + S_{11}^k \sum_{i=0}^{\min(k, p)} S_{11}^{-i} S_{12} S_{22}^i
y_{2,0}$ and $y_{2, k+1} = 0$ for $k \ge p$. -/
theorem schurStateEvolution_nilpotent [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ)
    (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ (p + 1) = 0)
    (y₁₀ : d₁ → ℝ) (y₂₀ : d₂ → ℝ) (k : ℕ) :
    ((schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (k + 1)) *ᵥ Sum.elim y₁₀ y₂₀) =
      Sum.elim
        ((S₁₁ ^ (k + 1)) *ᵥ y₁₀ +
          ((S₁₁ ^ k) *
            (∑ i ∈ Finset.range (min k p + 1), (S₁₁_inv ^ i) * S₁₂ * (S₂₂ ^ i))) *ᵥ y₂₀)
        (if k < p then (S₂₂ ^ (k + 1)) *ᵥ y₂₀ else 0) := by
  rw [schurStateEvolution_succ]
  congr 1
  · congr 1
    congr 1
    rw [matrix_mul_sum]
    have hle : min k p + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.min_le_left k p)
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by
        rw [Finset.mem_range] at hi
        omega
      rw [pow_sub_eq_pow_mul_inv_pow S₁₁ S₁₁_inv hR hik]
      simp only [Matrix.mul_assoc]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      have hip : p + 1 ≤ i := by omega
      have hpow0 : S₂₂ ^ i = 0 := by
        rw [← Nat.add_sub_of_le hip, pow_add, hnil, Matrix.zero_mul]
      simp [hpow0]
  · split_ifs with hkp
    · rfl
    · have hip : p + 1 ≤ k + 1 := by omega
      have hpow0 : S₂₂ ^ (k + 1) = 0 := by
        rw [← Nat.add_sub_of_le hip, pow_add, hnil, Matrix.zero_mul]
      simp [hpow0]

/-- When $(S_{22})^p = 0$ with $p \ge 1$, the $i = p$ term in $T$ vanishes and for every $k \ge p$,
$\sum_{i=0}^{k-1} S_{11}^{k-1-i} S_{12} S_{22}^i = S_{11}^{k-1} T$. -/
theorem schurCouplingSum_eq_pow_mul_transitionMatrix [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k)
    (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0) :
    schurCouplingSum S₁₁ S₁₂ S₂₂ k =
      (S₁₁ ^ (k - 1)) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p := by
  have hpow0 : ∀ i ≥ p, S₂₂ ^ i = 0 := fun i hi ↦ by
    rw [← Nat.add_sub_of_le hi, pow_add, hnil, Matrix.zero_mul]
  have hT_trunc : schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p =
      ∑ i ∈ Finset.range p, (S₁₁_inv ^ i) * S₁₂ * (S₂₂ ^ i) := by
    rw [schurTransitionMatrix, Finset.sum_range_succ, hnil, Matrix.mul_zero, add_zero]
  rw [hT_trunc, schurCouplingSum, matrix_mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono hpk)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hik : i ≤ k - 1 := by omega
    rw [pow_sub_eq_pow_mul_inv_pow S₁₁ S₁₁_inv hR hik]
    simp only [Matrix.mul_assoc]
  · intro i _ hnot
    rw [Finset.mem_range] at hnot
    have hip : p ≤ i := Nat.le_of_not_lt hnot
    simp [hpow0 i hip]

/-- Lifting block $\begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} \in
\mathbb{R}^{d_1 \times (d_1 + d_2)}$ (`\eqref{eq:mpi-schur_2}`, `\eqref{eq:z}`). -/
def schurLiftingBlock [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ) :
    Matrix d₁ (d₁ ⊕ d₂) ℝ :=
  stackCols (S₁₁ ^ p) ((S₁₁ ^ (p - 1)) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p)

lemma schurLiftingBlock_def [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ) :
    schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p =
      stackCols (S₁₁ ^ p) ((S₁₁ ^ (p - 1)) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) := by
  rfl

/-- Lifting map $\begin{bmatrix} (S_{11})^p & (S_{11})^{p-1} T \end{bmatrix} U^\top \in
\mathbb{R}^{d_1 \times n}$ mapping an initial state $x_0 \in \mathbb{R}^n$ to the reduced initial
state $z_0 = y_{1, p} \in \mathbb{R}^{d_1}$ (`\eqref{eq:z}`, `\eqref{eq:omega_x_2_cz}`). -/
def schurLiftingMap [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (p : ℕ) : Matrix d₁ n ℝ :=
  schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p * Uᵀ

lemma schurLiftingMap_def [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (p : ℕ) :
    schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p =
      schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p * Uᵀ := by
  rfl

@[simp]
lemma schurLiftingBlock_mulVec [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) (p : ℕ)
    (y₁₀ : d₁ → ℝ) (y₂₀ : d₂ → ℝ) :
    schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p *ᵥ Sum.elim y₁₀ y₂₀ =
      (S₁₁ ^ p) *ᵥ y₁₀ + ((S₁₁ ^ (p - 1)) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) *ᵥ y₂₀ := by
  simp [schurLiftingBlock]

/-- Reduced state trajectory evolution `\eqref{eq:z}`: when $(S_{22})^p = 0$ with $p \ge 1$ and
$S_{11} S_{11}^{-1} = I$, for every $m \in \mathbb{N}$ (representing step $k = m + p \ge p$),
$S^{m+p} \begin{bmatrix} y_{1,0} \\ y_{2,0} \end{bmatrix} =
\begin{bmatrix} S_{11}^m z_0 \\ 0 \end{bmatrix}$ where
$z_0 = S_{11}^p y_{1,0} + S_{11}^{p-1} T y_{2,0}$. -/
theorem reducedInitialState_eq [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ) (S₂₂ : Matrix d₂ d₂ ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0)
    (y₁₀ : d₁ → ℝ) (y₂₀ : d₂ → ℝ) (m : ℕ) :
    (schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (m + p)) *ᵥ Sum.elim y₁₀ y₂₀ =
      Sum.elim
        ((S₁₁ ^ m) *ᵥ (schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p *ᵥ Sum.elim y₁₀ y₂₀))
        0 := by
  have hpk : p ≤ m + p := Nat.le_add_left p m
  rw [schurBlockMatrix_pow, schurBlockMatrix_mulVec,
    schurCouplingSum_eq_pow_mul_transitionMatrix S₁₁ S₁₁_inv S₁₂ S₂₂ hp hpk hR hnil]
  have hpow₂₂ : S₂₂ ^ (m + p) = 0 := by
    rw [pow_add, hnil, Matrix.mul_zero]
  have hsub : m + p - 1 = m + (p - 1) := by omega
  rw [hpow₂₂, zero_mulVec, schurLiftingBlock_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    ← pow_add S₁₁ m p, hsub, pow_add S₁₁ m (p - 1), ← Matrix.mul_assoc]

/-- Trajectory identity in the original state coordinates $x \in \mathbb{R}^n$ for
$k = m + p \ge p$: when $A_\circ = U S U^\top$ with $U U^\top = I$, $U^\top U = I$,
$S_{11} S_{11}^{-1} = I$, and $(S_{22})^p = 0$ ($p \ge 1$),
$A_\circ^{m+p} x = U_1 S_{11}^m \bigl(\begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix}
U^\top x\bigr)$. -/
theorem pow_add_mulVec_eq_firstCols_reduced [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0)
    (x : n → ℝ) (m : ℕ) :
    ((U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) ^ (m + p)) *ᵥ x =
      firstCols U *ᵥ ((S₁₁ ^ m) *ᵥ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x)) := by
  rw [orthogonal_conj_pow U (schurBlockMatrix S₁₁ S₁₂ S₂₂) hUtU hUUt (m + p)]
  let y₁₀ : d₁ → ℝ := (Uᵀ *ᵥ x) ∘ Sum.inl
  let y₂₀ : d₂ → ℝ := (Uᵀ *ᵥ x) ∘ Sum.inr
  have hy : Uᵀ *ᵥ x = Sum.elim y₁₀ y₂₀ := by
    ext (i | i) <;> rfl
  calc
    (U * (schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (m + p)) * Uᵀ) *ᵥ x
      = U *ᵥ ((schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (m + p)) *ᵥ (Uᵀ *ᵥ x)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = U *ᵥ ((schurBlockMatrix S₁₁ S₁₂ S₂₂ ^ (m + p)) *ᵥ Sum.elim y₁₀ y₂₀) := by rw [hy]
    _ = U *ᵥ Sum.elim
          ((S₁₁ ^ m) *ᵥ (schurLiftingBlock S₁₁ S₁₁_inv S₁₂ S₂₂ p *ᵥ Sum.elim y₁₀ y₂₀)) 0 := by
        rw [reducedInitialState_eq S₁₁ S₁₁_inv S₁₂ S₂₂ hp hR hnil y₁₀ y₂₀ m]
    _ = firstCols U *ᵥ ((S₁₁ ^ m) *ᵥ (schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x)) := by
        rw [mulVec_sumElim_eq_firstCols_add_secondCols, mulVec_zero, add_zero, ← hy,
          schurLiftingMap, ← mulVec_mulVec]

/-- First $p$ steps of the MPI intersection:
$\Phi_x^{[1]} = \bigcap_{k=0}^{p-1} \{x : A_\circ^k x \in \overline{\mathcal{X}}\}$
(`\eqref{eq:mpi-schur_1}`, `\eqref{eq:omega_x_1_cz}`). -/
def phiX1 [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ)) (p : ℕ) :
    Set (n → ℝ) :=
  ⋂ k < p, {x | (A₀ ^ k) *ᵥ x ∈ Xbar}

@[simp]
lemma mem_phiX1_iff [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (p : ℕ) (x : n → ℝ) :
    x ∈ phiX1 A₀ Xbar p ↔ ∀ k < p, (A₀ ^ k) *ᵥ x ∈ Xbar := by
  simp [phiX1]

/-- Steps $k = p, \dots, \bar k + p$ of the MPI intersection:
$\Phi_x^{[2]} = \bigcap_{k=p}^{\bar k + p} \{x : A_\circ^k x \in \overline{\mathcal{X}}\}$
(`\eqref{eq:mpi-schur_2}`, `\eqref{eq:omega_x_2_cz}`). -/
def phiX2 [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (p kbar : ℕ) : Set (n → ℝ) :=
  ⋂ k ∈ Set.Icc p (kbar + p), {x | (A₀ ^ k) *ᵥ x ∈ Xbar}

@[simp]
lemma mem_phiX2_iff [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ) (Xbar : Set (n → ℝ))
    (p kbar : ℕ) (x : n → ℝ) :
    x ∈ phiX2 A₀ Xbar p kbar ↔ ∀ k, p ≤ k → k ≤ kbar + p → (A₀ ^ k) *ᵥ x ∈ Xbar := by
  simp [phiX2]

/-- Horizon decomposition `\eqref{eq:mpi-schur}`:
$\Phi_x = \bigcap_{k=0}^{\bar k + p} \{x : A_\circ^k x \in \overline{\mathcal{X}}\} =
\Phi_x^{[1]} \cap \Phi_x^{[2]}$. -/
theorem mpiFiniteSet_eq_phiX1_inter_phiX2 [Fintype n] [DecidableEq n] (A₀ : Matrix n n ℝ)
    (Xbar : Set (n → ℝ)) (p kbar : ℕ) :
    mpiFiniteSet A₀ Xbar (kbar + p) = phiX1 A₀ Xbar p ∩ phiX2 A₀ Xbar p kbar := by
  ext x
  simp only [mem_mpiFiniteSet_iff, mem_inter_iff, mem_phiX1_iff, mem_phiX2_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ h k ( by omega ), fun k _ hk₂ ↦ h k hk₂⟩
  · rintro ⟨h₁, h₂⟩ k hk
    by_cases hkp : k < p
    · exact h₁ k hkp
    · exact h₂ k (Nat.le_of_not_lt hkp) hk

/-- Set-theoretic Schur reduction of $\Phi_x^{[2]}$ (`\eqref{eq:mpi-schur_2}`,
`\eqref{eq:omega_x_2_cz}`): for any constraint set $\overline{\mathcal{X}} \subseteq \mathbb{R}^n$,
with reduced constraint set $\mathcal{Z} = \{z \in \mathbb{R}^{d_1} : U_1 z \in
\overline{\mathcal{X}}\}$ and reduced MPI set
$\Phi_z = \bigcap_{k=0}^{\bar k} \{z : S_{11}^k z \in \mathcal{Z}\}$,
$\Phi_x^{[2]} = \{x : \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top x \in
\Phi_z\}$. -/
theorem phiX2_eq_preimage_reduced_mpi [Fintype n] [DecidableEq n] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (Xbar : Set (n → ℝ)) {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0) :
    phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) Xbar p kbar =
      {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈
        mpiFiniteSet S₁₁ {z | firstCols U *ᵥ z ∈ Xbar} kbar} := by
  ext x
  simp only [mem_phiX2_iff, mem_ofPred_eq, mem_mpiFiniteSet_iff]
  constructor
  · intro h m hm
    have hk := h (m + p) (Nat.le_add_left p m) (Nat.add_le_add_right hm p)
    rwa [pow_add_mulVec_eq_firstCols_reduced U S₁₁ S₁₁_inv S₁₂ S₂₂ hp hUtU hUUt hR hnil x m]
      at hk
  · intro h k hpk hkbar
    obtain ⟨m, rfl⟩ : ∃ m, k = m + p := ⟨k - p, (Nat.sub_add_cancel hpk).symm⟩
    have hm : m ≤ kbar := Nat.le_of_add_le_add_right hkbar
    rw [pow_add_mulVec_eq_firstCols_reduced U S₁₁ S₁₁_inv S₁₂ S₂₂ hp hUtU hUUt hR hnil x m]
    exact h m hm

/-- Reduced polyhedral constraint set $\mathcal{Z} = \{z \in \mathbb{R}^{d_1} : F U_1 z \le
\theta\}$ (`\eqref{eq:z_set}`, `chapters/4_main_idea.tex:53,105`). -/
def reducedPolyhedralConstraintSet [Fintype n] [Fintype d₁] (F : Matrix q n ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (θ : q → ℝ) : Set (d₁ → ℝ) :=
  (F * firstCols U).halfspacePolyhedron θ

lemma reducedPolyhedralConstraintSet_def [Fintype n] [Fintype d₁] (F : Matrix q n ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (θ : q → ℝ) :
    reducedPolyhedralConstraintSet F U θ = (F * firstCols U).halfspacePolyhedron θ := by rfl

@[simp]
lemma reducedPolyhedralConstraintSet_eq_preimage [Fintype n] [Fintype d₁] (F : Matrix q n ℝ)
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (θ : q → ℝ) :
    reducedPolyhedralConstraintSet F U θ = {z | firstCols U *ᵥ z ∈ F.halfspacePolyhedron θ} := by
  ext z
  simp [reducedPolyhedralConstraintSet, Matrix.mem_halfspacePolyhedron_iff, mulVec_mulVec]

/-- **Proposition 1** (`\label{prop:p}`, eqs. `\eqref{eq:mpi-schur}`--`\eqref{eq:mpi_z}`,
`chapters/4_main_idea.tex:9-54`):
Let $A_\circ = U \begin{bmatrix} S_{11} & S_{12} \\ 0 & S_{22} \end{bmatrix} U^\top$ with
$U^\top U = U U^\top = I$, $S_{11}$ invertible ($S_{11} S_{11}^{-1} = I$), and $S_{22}$ nilpotent
of degree $p \ge 1$ ($(S_{22})^p = 0$). If
$\Phi_z = \bigcap_{k=0}^{\bar k} \{z : S_{11}^k z \in \mathcal{Z}\} = \{z : F_z z \le \theta_z\}$
is the reduced MPI set for dynamics $z^+ = S_{11} z$ and
$\mathcal{Z} = \{z : F U_1 z \le \theta\}$, then the $(\bar k + p)$-step MPI set $\Phi_x$ for
$A_\circ$ and $\overline{\mathcal{X}} = \{x : F x \le \theta\}$ satisfies:
$$\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$$
where $\Phi_x^{[1]} = \bigcap_{k=0}^{p-1} \{x : F A_\circ^k x \le \theta\}$ and
$\Phi_x^{[2]} = \left\{x : F_z \begin{bmatrix} S_{11}^p & S_{11}^{p-1} T \end{bmatrix} U^\top x
\le \theta_z\right\}$. -/
theorem prop_polyhedral_mpi [Fintype n] [DecidableEq n] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] {qZ : Type*}
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (F : Matrix q n ℝ) (θ : q → ℝ)
    (F_z : Matrix qZ d₁ ℝ) (θ_z : qZ → ℝ) {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0)
    (hPhiZ : mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F U θ) kbar =
      F_z.halfspacePolyhedron θ_z) :
    phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) p kbar =
        (F_z * schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p).halfspacePolyhedron θ_z ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) (kbar + p) =
        (⋂ k < p, {x | (F * ((U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) ^ k)) *ᵥ x ≤ θ}) ∩
          (F_z * schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p).halfspacePolyhedron θ_z := by
  have hPhi2 : phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) p kbar =
      (F_z * schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p).halfspacePolyhedron θ_z := by
    rw [phiX2_eq_preimage_reduced_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ (F.halfspacePolyhedron θ) hp kbar hUtU
      hUUt hR hnil, ← reducedPolyhedralConstraintSet_eq_preimage, hPhiZ]
    ext x
    simp [Matrix.mem_halfspacePolyhedron_iff, mulVec_mulVec]
  refine ⟨hPhi2, ?_⟩
  rw [mpiFiniteSet_eq_phiX1_inter_phiX2, hPhi2]
  congr 1
  ext x
  simp [phiX1, Matrix.mem_halfspacePolyhedron_iff, mulVec_mulVec]

/-- Variant of **Proposition 1** under the literal nilpotency hypothesis $(S_{22})^{p+1} = 0$ of
`\eqref{eq:nilpotent}` (valid for all $p \in \mathbb{N}$, including $p = 0$), where the split occurs
at step $p + 1$: the first $p + 1$ steps $0 \le k \le p$ form $\Phi_x^{[1]}$, and the reduced
trajectory starts at step $p + 1$ with lifting matrix
$\begin{bmatrix} S_{11}^{p+1} & S_{11}^p T \end{bmatrix} U^\top$
(matching `\eqref{eq:dynamics_nilpotent}`, `chapters/4_main_idea.tex:88-90`). -/
theorem prop_polyhedral_mpi_of_pow_succ_eq_zero [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] {qZ : Type*}
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (F : Matrix q n ℝ) (θ : q → ℝ)
    (F_z : Matrix qZ d₁ ℝ) (θ_z : qZ → ℝ) (p kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1)
    (hnil : S₂₂ ^ (p + 1) = 0)
    (hPhiZ : mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F U θ) kbar =
      F_z.halfspacePolyhedron θ_z) :
    mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ)
        (F.halfspacePolyhedron θ) (kbar + (p + 1)) =
      phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) (p + 1) ∩
        (F_z * (stackCols (S₁₁ ^ (p + 1))
          ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) * Uᵀ)).halfspacePolyhedron θ_z := by
  have hT_eq : schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ (p + 1) =
      schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p := by
    rw [schurTransitionMatrix, Finset.sum_range_succ, hnil, Matrix.mul_zero, add_zero]
    rfl
  have hLift_eq : schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U (p + 1) =
      stackCols (S₁₁ ^ (p + 1)) ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) * Uᵀ := by
    simp [schurLiftingMap, schurLiftingBlock, hT_eq]
  have hMain := (prop_polyhedral_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ F θ F_z θ_z
    (Nat.le_add_left 1 p) kbar hUtU hUUt hR hnil hPhiZ).1
  rw [mpiFiniteSet_eq_phiX1_inter_phiX2, hMain, hLift_eq]

/-- Constructive variant of **Proposition 1** requiring no external
representation hypothesis `hPhiZ`: there exist explicit polyhedral parameters
$(F_z, \theta_z)$ (with row index type `Fin (kbar + 1) × q`) realizing the reduced MPI set
$\Phi_z = \{z : F_z z \le \theta_z\}$ and lifting to $\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$. -/
theorem prop_polyhedral_mpi_exists.{u} {q : Type u} [Fintype n] [DecidableEq n] [Fintype d₁]
    [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (F : Matrix q n ℝ) (θ : q → ℝ)
    {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0) :
    ∃ (qZ : Type u) (F_z : Matrix qZ d₁ ℝ) (θ_z : qZ → ℝ),
      mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F U θ) kbar =
        F_z.halfspacePolyhedron θ_z ∧
      phiX2 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) p kbar =
        (F_z * schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p).halfspacePolyhedron θ_z ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ)
          (kbar + p) =
        (⋂ k < p, {x | (F * ((U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) ^ k)) *ᵥ x ≤ θ}) ∩
          (F_z * schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p).halfspacePolyhedron θ_z := by
  have hPhiZ := mpiFiniteSet_halfspacePolyhedron_eq S₁₁ (F * firstCols U) θ kbar
  rw [← reducedPolyhedralConstraintSet_def] at hPhiZ
  have hMain := prop_polyhedral_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ F θ _ _ hp kbar hUtU hUUt hR hnil
    hPhiZ
  exact ⟨Fin (kbar + 1) × q, _, _, hPhiZ, hMain.1, hMain.2⟩

/-- Constructive variant of **Proposition 1** under the literal nilpotency hypothesis
$(S_{22})^{p+1} = 0$ of `\eqref{eq:nilpotent}` without any external representation premise. -/
theorem prop_polyhedral_mpi_of_pow_succ_eq_zero_exists.{u} {q : Type u} [Fintype n] [DecidableEq n]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (F : Matrix q n ℝ) (θ : q → ℝ) (p kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1)
    (hnil : S₂₂ ^ (p + 1) = 0) :
    ∃ (qZ : Type u) (F_z : Matrix qZ d₁ ℝ) (θ_z : qZ → ℝ),
      mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F U θ) kbar =
        F_z.halfspacePolyhedron θ_z ∧
      mpiFiniteSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ)
          (F.halfspacePolyhedron θ) (kbar + (p + 1)) =
        phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) (F.halfspacePolyhedron θ) (p + 1) ∩
          (F_z * (stackCols (S₁₁ ^ (p + 1))
            ((S₁₁ ^ p) * schurTransitionMatrix S₁₁_inv S₁₂ S₂₂ p) * Uᵀ)).halfspacePolyhedron
            θ_z := by
  have hPhiZ := mpiFiniteSet_halfspacePolyhedron_eq S₁₁ (F * firstCols U) θ kbar
  rw [← reducedPolyhedralConstraintSet_def] at hPhiZ
  exact ⟨Fin (kbar + 1) × q, _, _, hPhiZ,
    prop_polyhedral_mpi_of_pow_succ_eq_zero U S₁₁ S₁₁_inv S₁₂ S₂₂ F θ _ _ p kbar hUtU hUUt hR
      hnil hPhiZ⟩

/-- Fixed-point transfer from the reduced MPI set $\Phi_z$ to the full MPI set $\Phi_x$:
if the reduced recurrence on $(S_{11}, \mathcal{Z})$ reaches a fixed point at $\bar k$
($\Omega_{\bar k}^z = \Omega_{\bar k + 1}^z$), then the full recurrence on $(A_\circ,
\overline{\mathcal{X}})$ reaches a fixed point at $\bar k + p$ and
$\Phi_x^{[1]} \cap \Phi_x^{[2]} = \Omega_\infty$. -/
theorem maximalPositivelyInvariantSet_eq_phiX1_inter_phiX2_of_reduced_fixed
    [Fintype n] [DecidableEq n] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U : Matrix n (d₁ ⊕ d₂) ℝ) (S₁₁ S₁₁_inv : Matrix d₁ d₁ ℝ) (S₁₂ : Matrix d₁ d₂ ℝ)
    (S₂₂ : Matrix d₂ d₂ ℝ) (Xbar : Set (n → ℝ)) {p : ℕ} (hp : 1 ≤ p) (kbar : ℕ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hR : S₁₁ * S₁₁_inv = 1) (hnil : S₂₂ ^ p = 0)
    (hfixZ : mpiSeq S₁₁ {z | firstCols U *ᵥ z ∈ Xbar} kbar =
      mpiSeq S₁₁ {z | firstCols U *ᵥ z ∈ Xbar} (kbar + 1)) :
    phiX1 (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) Xbar p ∩
      {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈
        mpiSeq S₁₁ {z | firstCols U *ᵥ z ∈ Xbar} kbar} =
      maximalPositivelyInvariantSet (U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ) Xbar := by
  let A₀ := U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ
  let Z := {z : d₁ → ℝ | firstCols U *ᵥ z ∈ Xbar}
  have h1 : mpiSeq A₀ Xbar (kbar + p) =
      phiX1 A₀ Xbar p ∩
        {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈ mpiSeq S₁₁ Z kbar} := by
    rw [mpiSeq_eq_mpiFiniteSet, mpiFiniteSet_eq_phiX1_inter_phiX2,
      phiX2_eq_preimage_reduced_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ Xbar hp kbar hUtU hUUt hR hnil,
      ← mpiSeq_eq_mpiFiniteSet]
  have h2 : mpiSeq A₀ Xbar (kbar + p + 1) =
      phiX1 A₀ Xbar p ∩
        {x | schurLiftingMap S₁₁ S₁₁_inv S₁₂ S₂₂ U p *ᵥ x ∈ mpiSeq S₁₁ Z (kbar + 1)} := by
    have hadd : kbar + p + 1 = (kbar + 1) + p := by omega
    rw [hadd, mpiSeq_eq_mpiFiniteSet, mpiFiniteSet_eq_phiX1_inter_phiX2,
      phiX2_eq_preimage_reduced_mpi U S₁₁ S₁₁_inv S₁₂ S₂₂ Xbar hp (kbar + 1) hUtU hUUt hR hnil,
      ← mpiSeq_eq_mpiFiniteSet]
  have hfixX : mpiSeq A₀ Xbar (kbar + p) = mpiSeq A₀ Xbar (kbar + p + 1) := by
    rw [h1, h2, hfixZ]
  exact h1.symm.trans (mpiSeq_eq_maximalPositivelyInvariantSet_of_fixed A₀ Xbar (kbar + p) hfixX)

end PolyhedralSchurMPI

/-! ### Section 4.1 Errata Counterexamples (`README.md#formalization-notes`) -/

section Counterexamples

/-- Concrete orthogonal rotation matrix $U = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ on
$\mathbb{R}^1 \oplus \mathbb{R}^1$ with $U^\top \ne U$. -/
def errataRotU : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

lemma errataRotU_def :
    errataRotU = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (-1) 1 0 := by
  rfl

lemma errataRotU_transpose_mul_self :
    errataRotUᵀ * errataRotU = 1 := by
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]

lemma errataRotU_mul_transpose_self :
    errataRotU * errataRotUᵀ = 1 := by
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [errataRotU, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Counterexample to the untransposed $U x$ formula in Proposition 1, eq. `\eqref{eq:mpi-schur_2}`
(`chapters/4_main_idea.tex:45`):
Take $d_1 = 2, d_2 = 1, n = 3, p = 1$ (so $p + 1 = 2 < 3 = n$), $S_{11} = I_2$, $S_{12} = 0$,
$S_{22} = 0$ (so $(S_{22})^1 = (S_{22})^2 = 0$), orthogonal
$U = \begin{bmatrix} R & 0 \\ 0 & 1 \end{bmatrix}$ with
$R = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ satisfying $U^\top U = U U^\top = I_3$, and
$\overline{\mathcal{X}} = \{x \in \mathbb{R}^3 : I_3 x \le (0, 0, 0)\}$.
Then the state $x = ((0, -1), 0)$ lies in the true MPI set $\Phi_x = \Phi_x^{[1]} \cap \Phi_x^{[2]}$
(since $x \in \overline{\mathcal{X}}$ and $A_\circ x = x \in \overline{\mathcal{X}}$), and satisfies
the repaired $U^\top x$ inequality of `prop_polyhedral_mpi` ($U^\top x = ((-1, 0), 0) \le 0$), but
violates the literal untransposed $U x$ inequality of `\eqref{eq:mpi-schur_2}` (which maps $x$ to
$((1, 0), 0) \not\le (0, 0, 0)$). -/
theorem counterexample_prop_p_untransposed_U :
    let S₁₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let S₁₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    let S₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks errataRotU 0 0 1
    let A₀ := U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ
    let F : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℝ := 1
    let θ : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := 0
    let F_z : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := F * firstCols U
    let T := schurTransitionMatrix S₁₁ S₁₂ S₂₂ 1
    let x : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)) (fun _ ↦ 0)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ S₂₂ ^ 1 = 0 ∧ S₂₂ ^ 2 = 0 ∧
      x ∈ mpiFiniteSet A₀ (F.halfspacePolyhedron θ) (0 + 1) ∧
      x ∈ (F_z * (stackCols (S₁₁ ^ 1) ((S₁₁ ^ 0) * T) * Uᵀ)).halfspacePolyhedron θ ∧
      x ∉ (F_z * (stackCols (S₁₁ ^ 1) ((S₁₁ ^ 0) * T) * U)).halfspacePolyhedron θ := by
  dsimp only
  have hUtU :
      (Matrix.fromBlocks errataRotU (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
        Matrix.fromBlocks errataRotU 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      errataRotU_transpose_mul_self, Matrix.fromBlocks_one]
  have hUUt :
      Matrix.fromBlocks errataRotU (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.fromBlocks errataRotU 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = 1 := by
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      errataRotU_mul_transpose_self, Matrix.fromBlocks_one]
  refine ⟨hUtU, hUUt, by simp, by simp, ?_, ?_, ?_⟩
  · rw [mem_mpiFiniteSet_iff]
    intro k hk
    rw [Matrix.mem_halfspacePolyhedron_iff, one_mulVec]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rintro ((i | i) | i) <;> fin_cases i <;> simp
    · rintro ((i | i) | i) <;> fin_cases i <;>
        simp [errataRotU, schurBlockMatrix, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, mulVec, dotProduct,
          Fintype.sum_sum_type]
  · rw [Matrix.mem_halfspacePolyhedron_iff, ← mulVec_mulVec]
    rintro ((i | i) | i) <;> fin_cases i <;>
      simp [firstCols, errataRotU, schurTransitionMatrix, Matrix.fromBlocks_transpose,
        Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  · rw [Matrix.mem_halfspacePolyhedron_iff, ← mulVec_mulVec]
    intro h
    have h1 := h (Sum.inl (Sum.inr 0))
    revert h1
    simp [firstCols, errataRotU, schurTransitionMatrix, Matrix.mul_apply, mulVec,
      dotProduct, Fintype.sum_sum_type]

/-- Nilpotent $2 \times 2$ Jordan block $J_2 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ of
degree $2$ ($J_2^2 = 0$, $J_2^1 \ne 0$). -/
def errataJordan2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0

lemma errataJordan2_def :
    errataJordan2 = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0 := by rfl

@[simp]
lemma errataJordan2_apply (i j : Fin 2) :
    errataJordan2 i j = if i.val = 0 ∧ j.val = 1 then 1 else 0 := by rfl

lemma errataJordan2_sq : errataJordan2 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply]

/-- Counterexample showing the off-by-one nilpotency index between `\eqref{eq:nilpotent}`
($(S_{22})^{p+1} = 0$) and the step-$p$ split `\eqref{eq:mpi-schur}`--`\eqref{eq:mpi-schur_2}`
(`chapters/4_main_idea.tex:22,43-45`):
Take $d_1 = 1, d_2 = 2, n = 3, p = 1$ (so $p + 1 = 2 < 3 = n$), $S_{11} = I_1$, $S_{12} = 0$,
$S_{22} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ (so $(S_{22})^{p+1} = (S_{22})^2 = 0$ and
$\mathrm{eig}(S_{22}) = \{0\}$, satisfying `\eqref{eq:nilpotent}`), $U = I_3$, $\bar k = 0$, and
$\overline{\mathcal{X}} = \{x \in \mathbb{R}^3 : x_{2, 1} \le 0\}$.
Then $x = (0, (0, 1)) \in \overline{\mathcal{X}}$ has $A_\circ x = (0, (1, 0)) \notin
\overline{\mathcal{X}}$, so $x \notin \mathrm{mpiFiniteSet}\ A_\circ\ \overline{\mathcal{X}}\ 1$,
whereas $x \in \Phi_x^{[1]} \cap \{x : F_z \begin{bmatrix} S_{11}^1 & S_{11}^0 T \end{bmatrix}
U^\top x \le \theta_z\}$ because $\Phi_z$ only constrains the $d_1$ component and $y_{2, 1} =
S_{22}^1 y_{2, 0} \ne 0$ has not yet vanished at $k = p = 1$. -/
theorem counterexample_prop_p_nilpotent_p_plus_one :
    let S₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S₁₂ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let S₂₂ : Matrix (Fin 2) (Fin 2) ℝ := errataJordan2
    let U : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := 1
    let A₀ := U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ
    let F : Matrix (Fin 1) (Fin 1 ⊕ Fin 2) ℝ :=
      Matrix.of fun _ j ↦ match j with | Sum.inl _ => 0 | Sum.inr k => if k.val = 0 then 1 else 0
    let θ : Fin 1 → ℝ := 0
    let F_z : Matrix (Fin 1) (Fin 1) ℝ := F * firstCols U
    let x : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 (fun k ↦ if k.val = 1 then 1 else 0)
    S₂₂ ^ (1 + 1) = 0 ∧
      mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F U θ) 0 = F_z.halfspacePolyhedron θ ∧
      x ∈ phiX1 A₀ (F.halfspacePolyhedron θ) 1 ∩
        (F_z * schurLiftingMap S₁₁ S₁₁ S₁₂ S₂₂ U 1).halfspacePolyhedron θ ∧
      x ∉ mpiFiniteSet A₀ (F.halfspacePolyhedron θ) (0 + 1) := by
  dsimp only
  refine ⟨errataJordan2_sq, ?_, ?_, ?_⟩
  · ext z
    simp [mem_mpiFiniteSet_iff, reducedPolyhedralConstraintSet]
  · refine ⟨?_, ?_⟩
    · rw [mem_phiX1_iff]
      intro k hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      fin_cases i
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    · rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      fin_cases i
      simp [firstCols, schurLiftingMap, schurLiftingBlock, schurTransitionMatrix,
        Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  · rw [mem_mpiFiniteSet_iff]
    intro h
    have h1 := h 1 (le_refl 1) 0
    revert h1
    simp [schurBlockMatrix, errataJordan2, mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_two]

end Counterexamples

end Papers.arxiv_2603_17686
