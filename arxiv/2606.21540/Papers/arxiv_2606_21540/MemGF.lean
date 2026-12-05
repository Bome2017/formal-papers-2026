module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Duk Park, Won-Yong Shin, "Memory Is No
   Longer a Bottleneck: Memory-Efficient Graph Filtering for Scalable Collaborative Filtering",
   arXiv:2606.21540 (v1), https://arxiv.org/abs/2606.21540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import Papers.arxiv_2606_21540.Preliminaries

/-!
# Methodology: Conventional Graph Filtering and the Mem-GF Architecture

Formalization of Section IV.A–IV.B.2, Table I, Algorithm 1, and the prefix-reuse Remark of
Jin-Duk Park and Won-Yong Shin, *"Memory Is No Longer a Bottleneck: Memory-Efficient Graph
Filtering for Scalable Collaborative Filtering"* (`arXiv:2606.21540v1`), proved under standard
Lean axioms on canonical `Mathlib` and `PaperLib` matrix and Euclidean Krylov carriers:

1. **Conventional GF-based collaborative filtering**: per-user interaction signals `userSignal`
   and `userSignalEuclidean`, degree vectors and diagonal matrices (`userDegreeVec`,
   `itemDegreeVec`, `userDegreeMatrix`, `itemDegreeMatrix`, `diagRpow`), normalized interaction
   `normalizedInteraction`, conventional item similarity `conventionalSimilarity`, linear plus
   ideal low-pass score `gfcfScore`, homogeneous polynomial filter `conventionalPolyFilter` and
   score `conventionalPolyScore`, and shifted-Laplacian frequency response
   $\sum_{n=1}^N a_n (1 - \lambda)^n$ relative to $I - \tilde{P}$.
2. **Proposed `Mem-GF` architecture and matrix-free Lanczos recurrence**: Hadamard-power
   interaction `adjustedInteraction`, implicit similarity `memGFSimilarity` with matrix-free
   Gram product `gramMulVec`, per-user Lanczos basis `userKrylovBasis` and tridiagonal matrix
   `userProjectedTridiag`, stepwise matrix-free Lanczos identities, orthonormal Galerkin
   projection $T_u = Q_u^\top \tilde{P} Q_u$ and $Q_u^\top r_u = \|r_u\|_2 e_1$ under
   non-breakdown, and general polynomial filter `polyGraphFilter` with `memGFScore` and
   `memGFAllScores`.
3. **Cached inference and prefix reuse**: interaction-free evaluator `cachedMemGFScore`,
   leading-submatrix identities for `(Q_u, T_u)`, prefix invariance `memGFScore_prefix_eq` for
   $N < K' \le K$, and a concrete non-breakdown user–item interaction witness.

## Source correspondence

- `arXiv:2606.21540v1`, Table I (`\label{tab:notation}`) & Section IV.A (`\label{sec 3.1}`):
  - Eq. (6) (`\label{conventional_graph}`): `userSignal`, `userDegreeVec`, `itemDegreeVec`,
    `userDegreeMatrix`, `itemDegreeMatrix`, `diagRpow`, `normalizedInteraction`,
    `conventionalSimilarity`.
  - Eq. (7) (`\label{gfcf}`): `gfcfScore` (using item-space scaling
    $D_{\mathcal{I}}^{-1/2} \bar{U} \bar{U}^\top D_{\mathcal{I}}^{-1/2}$; background Eq. (7)
    writes $D_U^{-1/2}$ on the left of $\bar{U} \in \mathbb{R}^{|\mathcal{I}| \times k}$, which
    has dimension $|\mathcal{U}| \times |\mathcal{U}|$ rather than
    $|\mathcal{I}| \times |\mathcal{I}|$ whenever $|\mathcal{U}| \ne |\mathcal{I}|$).
  - Eq. (8) (`\label{poly-gf}`): `conventionalPolyFilter`, `conventionalPolyScore`,
    `conventionalPolyScore_eq_mulVec`, `conventionalPolyFilter_eq_graphFilter_one_sub`,
    `linearFilter_eq_graphFilter_one_sub`.
- `arXiv:2606.21540v1`, Section IV.B.1–IV.B.2 (`\label{sec:proposed_method}`), Algorithm 1
  (`\label{alg:memgf}`), Footnote 2, and Remark:
  - Eq. (9) (`\label{eq:barR_def}`), Algorithm 1 lines 1–2 & 8: `adjustedInteraction`,
    `memGFSimilarity`, `gramMulVec`, `memGFSimilarity_mulVec_eq_gramMulVec`,
    `memGFSimilarity_mul_eq`.
  - Eqs. (10)–(11) (`\label{eq:qtq}`), Algorithm 1 lines 6–16: `userKrylovBasis`,
    `userProjectedTridiag`, `lanczosVec_zero_eq`, `lanczosDiag_gram_eq`,
    `lanczosRes_gram_ofLp_eq`, `lanczosVec_succ_eq_ite_ne_zero`,
    `transpose_userKrylovBasis_mul_self`, `span_col_userKrylovBasis_eq_matrixKrylovSubspace`,
    `transpose_userKrylovBasis_mul_mul`, `transpose_userKrylovBasis_mulVec_eq_single`.
  - Eqs. (12)–(14) (`\label{eq_signal_1}`, `\label{eq:final_score}`, `\label{eq:poly_filter}`),
    Algorithm 1 lines 17–20: `filterPoly`, `polyGraphFilter`, `polyGraphFilter_eq_aeval`,
    `memGFScore`, `memGFAllScores`.
  - Remark (cached `(Q_u, T_u)` and order-$K'$ prefix reuse for $N < K' \le K$):
    `cachedMemGFScore`, `userKrylovBasis_submatrix_castLE`,
    `userProjectedTridiag_submatrix_castLE`, `memGFScore_prefix_eq`, `memGFAllScores_prefix_eq`.
-/

public section

namespace Papers.arxiv_2606_21540

open Matrix Polynomial

/-! ### User Signals, Degree Matrices, and Conventional GF-Based Collaborative Filtering -/

section SignalsAndDegrees

/-- Interaction signal $r_u \in \mathbb{R}^{\mathcal{I}}$ given by row `u` of `R`. -/
def userSignal {U I : Type*} (R : Matrix U I ℝ) (u : U) : I → ℝ := R u

theorem userSignal_def {U I : Type*} (R : Matrix U I ℝ) (u : U) : userSignal R u = R u := by rfl

@[simp, grind =] theorem userSignal_apply {U I : Type*} (R : Matrix U I ℝ) (u : U) (i : I) :
    userSignal R u i = R u i := by rfl

/-- Interaction signal of user `u` in `EuclideanSpace ℝ I`. -/
def userSignalEuclidean {U I : Type*} (R : Matrix U I ℝ) (u : U) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (R u)

theorem userSignalEuclidean_def {U I : Type*} (R : Matrix U I ℝ) (u : U) :
    userSignalEuclidean R u = WithLp.toLp 2 (R u) := by rfl

@[simp, grind =] theorem userSignalEuclidean_ofLp {U I : Type*} (R : Matrix U I ℝ) (u : U) :
    (userSignalEuclidean R u).ofLp = userSignal R u := by rfl

@[simp, grind =] theorem userSignalEuclidean_apply {U I : Type*} (R : Matrix U I ℝ) (u : U)
    (i : I) : (userSignalEuclidean R u) i = R u i := by rfl

/-- User degree vector $R \mathbf{1} \in \mathbb{R}^{\mathcal{U}}$. -/
def userDegreeVec {U I : Type*} [Fintype I] (R : Matrix U I ℝ) : U → ℝ := R *ᵥ fun _ ↦ 1

theorem userDegreeVec_def {U I : Type*} [Fintype I] (R : Matrix U I ℝ) :
    userDegreeVec R = R *ᵥ fun _ ↦ 1 := by rfl

@[simp, grind =] theorem userDegreeVec_apply {U I : Type*} [Fintype I] (R : Matrix U I ℝ)
    (u : U) : userDegreeVec R u = ∑ i : I, R u i := by simp [userDegreeVec, mulVec, dotProduct]

/-- Nonnegativity of `userDegreeVec R` for nonnegative interaction matrices. -/
theorem userDegreeVec_nonneg {U I : Type*} [Fintype I] {R : Matrix U I ℝ}
    (hR : ∀ u i, 0 ≤ R u i) (u : U) : 0 ≤ userDegreeVec R u :=
  (userDegreeVec_apply R u).symm ▸ Finset.sum_nonneg fun i _ ↦ hR u i

/-- Item degree vector $\mathbf{1}^\top R \in \mathbb{R}^{\mathcal{I}}$. -/
def itemDegreeVec {U I : Type*} [Fintype U] (R : Matrix U I ℝ) : I → ℝ := (fun _ ↦ 1) ᵥ* R

theorem itemDegreeVec_def {U I : Type*} [Fintype U] (R : Matrix U I ℝ) :
    itemDegreeVec R = (fun _ ↦ 1) ᵥ* R := by rfl

@[simp, grind =] theorem itemDegreeVec_apply {U I : Type*} [Fintype U] (R : Matrix U I ℝ)
    (i : I) : itemDegreeVec R i = ∑ u : U, R u i := by simp [itemDegreeVec, vecMul, dotProduct]

/-- Duality between `itemDegreeVec R` and `userDegreeVec Rᵀ`. -/
theorem itemDegreeVec_eq_userDegreeVec_transpose {U I : Type*} [Fintype U] (R : Matrix U I ℝ) :
    itemDegreeVec R = userDegreeVec Rᵀ := by ext i; simp

/-- Nonnegativity of `itemDegreeVec R` for nonnegative interaction matrices. -/
theorem itemDegreeVec_nonneg {U I : Type*} [Fintype U] {R : Matrix U I ℝ}
    (hR : ∀ u i, 0 ≤ R u i) (i : I) : 0 ≤ itemDegreeVec R i :=
  (itemDegreeVec_apply R i).symm ▸ Finset.sum_nonneg fun u _ ↦ hR u i

/-- Diagonal user degree matrix $D_{\mathcal{U}} = \mathrm{diag}(R \mathbf{1})$. -/
def userDegreeMatrix {U I : Type*} [Fintype I] [DecidableEq U] (R : Matrix U I ℝ) :
    Matrix U U ℝ := Matrix.diagonal (userDegreeVec R)

theorem userDegreeMatrix_def {U I : Type*} [Fintype I] [DecidableEq U] (R : Matrix U I ℝ) :
    userDegreeMatrix R = Matrix.diagonal (userDegreeVec R) := by rfl

@[simp, grind =] theorem userDegreeMatrix_apply {U I : Type*} [Fintype I] [DecidableEq U]
    (R : Matrix U I ℝ) (u v : U) :
    userDegreeMatrix R u v = if u = v then ∑ i : I, R u i else 0 := by
  simp [userDegreeMatrix, Matrix.diagonal_apply]

/-- Diagonal item degree matrix $D_{\mathcal{I}} = \mathrm{diag}(\mathbf{1}^\top R)$. -/
def itemDegreeMatrix {U I : Type*} [Fintype U] [DecidableEq I] (R : Matrix U I ℝ) :
    Matrix I I ℝ := Matrix.diagonal (itemDegreeVec R)

theorem itemDegreeMatrix_def {U I : Type*} [Fintype U] [DecidableEq I] (R : Matrix U I ℝ) :
    itemDegreeMatrix R = Matrix.diagonal (itemDegreeVec R) := by rfl

@[simp, grind =] theorem itemDegreeMatrix_apply {U I : Type*} [Fintype U] [DecidableEq I]
    (R : Matrix U I ℝ) (i j : I) :
    itemDegreeMatrix R i j = if i = j then ∑ u : U, R u i else 0 := by
  simp [itemDegreeMatrix, Matrix.diagonal_apply]

/-- Entrywise real power $\mathrm{diag}(d_x^p)$ of a diagonal vector `d : α → ℝ`. -/
noncomputable def diagRpow {α : Type*} [DecidableEq α] (d : α → ℝ) (p : ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun x ↦ (d x) ^ p

theorem diagRpow_def {α : Type*} [DecidableEq α] (d : α → ℝ) (p : ℝ) :
    diagRpow d p = Matrix.diagonal fun x ↦ (d x) ^ p := by rfl

@[simp, grind =] theorem diagRpow_apply {α : Type*} [DecidableEq α] (d : α → ℝ) (p : ℝ)
    (x y : α) : diagRpow d p x y = if x = y then (d x) ^ p else 0 := by
  simp [diagRpow, Matrix.diagonal_apply]

@[simp, grind =] theorem transpose_diagRpow {α : Type*} [DecidableEq α] (d : α → ℝ) (p : ℝ) :
    (diagRpow d p)ᵀ = diagRpow d p := by rw [diagRpow_def, Matrix.diagonal_transpose]

/-- Symmetry of `diagRpow d p`. -/
theorem isSymm_diagRpow {α : Type*} [DecidableEq α] (d : α → ℝ) (p : ℝ) :
    (diagRpow d p).IsSymm := transpose_diagRpow d p

@[simp, grind =] theorem diagRpow_zero {α : Type*} [DecidableEq α] (d : α → ℝ) :
    diagRpow d 0 = 1 := by ext x y; simp [Matrix.one_apply]

@[simp, grind =] theorem diagRpow_one {α : Type*} [DecidableEq α] (d : α → ℝ) :
    diagRpow d 1 = Matrix.diagonal d := by ext x y; simp [Matrix.diagonal_apply]

/-- Exponent addition for `diagRpow` on strictly positive diagonal entries. -/
theorem diagRpow_mul_diagRpow {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ}
    (hd : ∀ x, 0 < d x) (p q : ℝ) : diagRpow d p * diagRpow d q = diagRpow d (p + q) := by
  rw [diagRpow_def, diagRpow_def, diagRpow_def, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun x ↦ (Real.rpow_add (hd x) p q).symm)

/-- Exponent addition for `diagRpow` on nonnegative entries when $p + q \ne 0$. -/
theorem diagRpow_mul_diagRpow_of_nonneg {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ}
    (hd : ∀ x, 0 ≤ d x) {p q : ℝ} (hpq : p + q ≠ 0) :
    diagRpow d p * diagRpow d q = diagRpow d (p + q) := by
  rw [diagRpow_def, diagRpow_def, diagRpow_def, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun x ↦ (Real.rpow_add' (hd x) hpq).symm)

end SignalsAndDegrees

private lemma posSemidef_transpose_mul_self_aux {U I : Type*} [Fintype U] [Finite I]
    (M : Matrix U I ℝ) : (Mᵀ * M).PosSemidef := by
  let _ := Fintype.ofFinite I
  have hsymm : (Mᵀ * M).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun u _ ↦ mul_self_nonneg ((M *ᵥ x) u)

section ConventionalNormalization
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Degree-normalized interaction matrix
$\tilde{R} = D_{\mathcal{U}}^\gamma R D_{\mathcal{I}}^{1-\gamma}$. -/
noncomputable def normalizedInteraction (R : Matrix U I ℝ) (γ : ℝ) : Matrix U I ℝ :=
  diagRpow (userDegreeVec R) γ * R * diagRpow (itemDegreeVec R) (1 - γ)

theorem normalizedInteraction_def (R : Matrix U I ℝ) (γ : ℝ) :
    normalizedInteraction R γ =
      diagRpow (userDegreeVec R) γ * R * diagRpow (itemDegreeVec R) (1 - γ) := by rfl

@[simp, grind =] theorem normalizedInteraction_apply (R : Matrix U I ℝ) (γ : ℝ) (u : U)
    (i : I) :
    normalizedInteraction R γ u i =
      (userDegreeVec R u) ^ γ * R u i * (itemDegreeVec R i) ^ (1 - γ) := by
  rw [normalizedInteraction_def, diagRpow_def, diagRpow_def, mul_diagonal, diagonal_mul]

/-- Entrywise nonnegativity of `normalizedInteraction R γ` for nonnegative `R`. -/
theorem normalizedInteraction_nonneg {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (γ : ℝ)
    (u : U) (i : I) : 0 ≤ normalizedInteraction R γ u i := by
  rw [normalizedInteraction_apply]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (userDegreeVec_nonneg hR u) γ) (hR u i))
    (Real.rpow_nonneg (itemDegreeVec_nonneg hR i) (1 - γ))

/-- Conventional item–item similarity matrix $\tilde{P} = \tilde{R}^\top \tilde{R}$. -/
noncomputable def conventionalSimilarity (R : Matrix U I ℝ) (γ : ℝ) : Matrix I I ℝ :=
  (normalizedInteraction R γ)ᵀ * normalizedInteraction R γ

theorem conventionalSimilarity_def (R : Matrix U I ℝ) (γ : ℝ) :
    conventionalSimilarity R γ =
      (normalizedInteraction R γ)ᵀ * normalizedInteraction R γ := by rfl

theorem conventionalSimilarity_apply (R : Matrix U I ℝ) (γ : ℝ) (i j : I) :
    conventionalSimilarity R γ i j =
      ∑ u : U, normalizedInteraction R γ u i * normalizedInteraction R γ u j := by
  simp [conventionalSimilarity_def, Matrix.mul_apply]

/-- Positive semidefiniteness of `conventionalSimilarity R γ`. -/
theorem posSemidef_conventionalSimilarity (R : Matrix U I ℝ) (γ : ℝ) :
    (conventionalSimilarity R γ).PosSemidef :=
  posSemidef_transpose_mul_self_aux (normalizedInteraction R γ)

/-- Hermiticity of `conventionalSimilarity R γ`. -/
theorem isHermitian_conventionalSimilarity (R : Matrix U I ℝ) (γ : ℝ) :
    (conventionalSimilarity R γ).IsHermitian :=
  (posSemidef_conventionalSimilarity R γ).isHermitian

/-- Symmetry of `conventionalSimilarity R γ`. -/
theorem isSymm_conventionalSimilarity (R : Matrix U I ℝ) (γ : ℝ) :
    (conventionalSimilarity R γ).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_conventionalSimilarity R γ)

/-- Nonnegative interactions induce entrywise nonnegative conventional item similarities. -/
theorem conventionalSimilarity_nonneg {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (γ : ℝ)
    (i j : I) : 0 ≤ conventionalSimilarity R γ i j := by
  rw [conventionalSimilarity_apply]
  exact Finset.sum_nonneg fun u _ ↦
    mul_nonneg (normalizedInteraction_nonneg hR γ u i) (normalizedInteraction_nonneg hR γ u j)

/-- Combined linear plus rank-`k` ideal low-pass preference score
$(\tilde{P} + \mu D_{\mathcal{I}}^{-1/2} \bar{U} \bar{U}^\top D_{\mathcal{I}}^{-1/2}) r_u$. -/
noncomputable def gfcfScore (R : Matrix U I ℝ) (γ μ : ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ)
    (u : U) : I → ℝ :=
  (conventionalSimilarity R γ +
    μ • (diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ)) * Ubar * Ubarᵀ *
      diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ)))) *ᵥ userSignal R u

theorem gfcfScore_def (R : Matrix U I ℝ) (γ μ : ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ)
    (u : U) :
    gfcfScore R γ μ Ubar u =
      (conventionalSimilarity R γ +
        μ • (diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ)) * Ubar * Ubarᵀ *
          diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ)))) *ᵥ userSignal R u := by rfl

/-- Decomposition of `gfcfScore` into linear and rank-`k` ideal low-pass components. -/
theorem gfcfScore_eq_add (R : Matrix U I ℝ) (γ μ : ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ)
    (u : U) :
    gfcfScore R γ μ Ubar u =
      conventionalSimilarity R γ *ᵥ userSignal R u +
        μ • ((diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ)) * Ubar * Ubarᵀ *
          diagRpow (itemDegreeVec R) (-(1 / 2 : ℝ))) *ᵥ userSignal R u) := by
  rw [gfcfScore_def, add_mulVec, smul_mulVec]

@[simp, grind =] theorem gfcfScore_zero_mu (R : Matrix U I ℝ) (γ : ℝ) {k : ℕ}
    (Ubar : Matrix I (Fin k) ℝ) (u : U) :
    gfcfScore R γ 0 Ubar u = conventionalSimilarity R γ *ᵥ userSignal R u := by
  simp [gfcfScore_def]

end ConventionalNormalization

section ConventionalPolyFilter
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conventional homogeneous polynomial graph filter $\sum_{n=1}^N a_n P^n$ of order `N`. -/
def conventionalPolyFilter (P : Matrix I I ℝ) (a : ℕ → ℝ) (N : ℕ) : Matrix I I ℝ :=
  ∑ n ∈ Finset.Icc 1 N, a n • P ^ n

theorem conventionalPolyFilter_def (P : Matrix I I ℝ) (a : ℕ → ℝ) (N : ℕ) :
    conventionalPolyFilter P a N = ∑ n ∈ Finset.Icc 1 N, a n • P ^ n := by rfl

@[simp, grind =] theorem conventionalPolyFilter_zero (P : Matrix I I ℝ) (a : ℕ → ℝ) :
    conventionalPolyFilter P a 0 = 0 := by simp [conventionalPolyFilter_def]

@[simp, grind =] theorem conventionalPolyFilter_one (P : Matrix I I ℝ) (a : ℕ → ℝ) :
    conventionalPolyFilter P a 1 = a 1 • P := by simp [conventionalPolyFilter_def]

/-- Conventional polynomial graph-filter score $\sum_{n=1}^N a_n (P^n r_u)$ for signal `r_u`. -/
def conventionalPolyScore (P : Matrix I I ℝ) (a : ℕ → ℝ) (N : ℕ) (r_u : I → ℝ) : I → ℝ :=
  ∑ n ∈ Finset.Icc 1 N, a n • ((P ^ n) *ᵥ r_u)

theorem conventionalPolyScore_def (P : Matrix I I ℝ) (a : ℕ → ℝ) (N : ℕ) (r_u : I → ℝ) :
    conventionalPolyScore P a N r_u = ∑ n ∈ Finset.Icc 1 N, a n • ((P ^ n) *ᵥ r_u) := by rfl

/-- Action of `conventionalPolyFilter P a N` on `r_u` equals `conventionalPolyScore P a N r_u`. -/
theorem conventionalPolyScore_eq_mulVec (P : Matrix I I ℝ) (a : ℕ → ℝ) (N : ℕ) (r_u : I → ℝ) :
    conventionalPolyScore P a N r_u = conventionalPolyFilter P a N *ᵥ r_u := by
  rw [conventionalPolyScore_def, conventionalPolyFilter_def, sum_mulVec]
  exact Finset.sum_congr rfl fun n _ ↦ (smul_mulVec (a n) (P ^ n) r_u).symm

/-- Relative to $L = I - P$, `conventionalPolyFilter P a N` is the spectral `graphFilter` with
frequency response $h(\lambda) = \sum_{n=1}^N a_n (1 - \lambda)^n$. -/
theorem conventionalPolyFilter_eq_graphFilter_one_sub {P : Matrix I I ℝ} (hP : P.IsHermitian)
    (a : ℕ → ℝ) (N : ℕ) :
    conventionalPolyFilter P a N =
      graphFilter (Matrix.isHermitian_one.sub hP)
        (fun lam ↦ ∑ n ∈ Finset.Icc 1 N, a n * (1 - lam) ^ n) :=
  sum_Icc_smul_pow_eq_graphFilter_one_sub hP a N

/-- Spectral graph-convolution form of `conventionalPolyScore` relative to $L = I - P$. -/
theorem conventionalPolyScore_eq_graphConvolution_one_sub {P : Matrix I I ℝ}
    (hP : P.IsHermitian) (a : ℕ → ℝ) (N : ℕ) (r_u : I → ℝ) :
    conventionalPolyScore P a N r_u =
      graphConvolution (Matrix.isHermitian_one.sub hP)
        (fun lam ↦ ∑ n ∈ Finset.Icc 1 N, a n * (1 - lam) ^ n) r_u := by
  rw [conventionalPolyScore_eq_mulVec, conventionalPolyFilter_eq_graphFilter_one_sub hP,
    graphConvolution_eq_mulVec]

/-- Relative to $L = I - P$, the linear similarity operator `P` has frequency response
$h(\lambda) = 1 - \lambda$. -/
theorem linearFilter_eq_graphFilter_one_sub {P : Matrix I I ℝ} (hP : P.IsHermitian) :
    P = graphFilter (Matrix.isHermitian_one.sub hP) (fun lam ↦ 1 - lam) := by
  simpa [conventionalPolyFilter_one] using
    conventionalPolyFilter_eq_graphFilter_one_sub hP (fun _ ↦ (1 : ℝ)) 1

end ConventionalPolyFilter

/-! ### Hadamard-Adjusted Interaction Matrix and Matrix-Free Gram Action -/

section GramAction
variable {U I : Type*} [Fintype U] [Fintype I]

/-- Matrix-free two-pass Gram operator $q \mapsto \bar{R}^\top (\bar{R} q)$ evaluating
$(\bar{R}^\top \bar{R}) q$ without materializing $\bar{R}^\top \bar{R}$. -/
def gramMulVec (Rbar : Matrix U I ℝ) (q : I → ℝ) : I → ℝ := Rbarᵀ *ᵥ (Rbar *ᵥ q)

theorem gramMulVec_def (Rbar : Matrix U I ℝ) :
    gramMulVec Rbar = fun q ↦ Rbarᵀ *ᵥ (Rbar *ᵥ q) := by rfl

theorem gramMulVec_apply (Rbar : Matrix U I ℝ) (q : I → ℝ) :
    gramMulVec Rbar q = Rbarᵀ *ᵥ (Rbar *ᵥ q) := by rfl

/-- Associativity identity $(\bar{R}^\top \bar{R}) q = \bar{R}^\top (\bar{R} q)$. -/
theorem transpose_mul_self_mulVec_eq_gramMulVec (Rbar : Matrix U I ℝ) (q : I → ℝ) :
    (Rbarᵀ * Rbar) *ᵥ q = gramMulVec Rbar q := by rw [gramMulVec_apply, mulVec_mulVec]

/-- Coordinate action of `(Rbarᵀ * Rbar).toEuclideanLin` via `gramMulVec`. -/
theorem toEuclideanLin_transpose_mul_self_ofLp [DecidableEq I] (Rbar : Matrix U I ℝ)
    (q : EuclideanSpace ℝ I) :
    ((Rbarᵀ * Rbar).toEuclideanLin q).ofLp = gramMulVec Rbar q.ofLp :=
  transpose_mul_self_mulVec_eq_gramMulVec Rbar q.ofLp

end GramAction

section MemGFSimilarity
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Hadamard-power adjusted interaction matrix $\bar{R} = \tilde{R}^{\circ s}$. -/
noncomputable def adjustedInteraction (R : Matrix U I ℝ) (γ s : ℝ) : Matrix U I ℝ :=
  Matrix.of fun u i ↦ (normalizedInteraction R γ u i) ^ s

theorem adjustedInteraction_def (R : Matrix U I ℝ) (γ s : ℝ) :
    adjustedInteraction R γ s =
      Matrix.of fun u i ↦ (normalizedInteraction R γ u i) ^ s := by rfl

@[simp, grind =] theorem adjustedInteraction_apply (R : Matrix U I ℝ) (γ s : ℝ) (u : U)
    (i : I) : adjustedInteraction R γ s u i = (normalizedInteraction R γ u i) ^ s := by rfl

@[simp, grind =] theorem adjustedInteraction_one (R : Matrix U I ℝ) (γ : ℝ) :
    adjustedInteraction R γ 1 = normalizedInteraction R γ := by ext u i; simp

/-- Entrywise nonnegativity of `adjustedInteraction R γ s` for nonnegative `R`. -/
theorem adjustedInteraction_nonneg {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (γ s : ℝ)
    (u : U) (i : I) : 0 ≤ adjustedInteraction R γ s u i :=
  Real.rpow_nonneg (normalizedInteraction_nonneg hR γ u i) s

/-- Implicit item–item similarity matrix $\tilde{P} = \bar{R}^\top \bar{R}$ of `Mem-GF`. -/
noncomputable def memGFSimilarity (R : Matrix U I ℝ) (γ s : ℝ) : Matrix I I ℝ :=
  (adjustedInteraction R γ s)ᵀ * adjustedInteraction R γ s

theorem memGFSimilarity_def (R : Matrix U I ℝ) (γ s : ℝ) :
    memGFSimilarity R γ s = (adjustedInteraction R γ s)ᵀ * adjustedInteraction R γ s := by rfl

theorem memGFSimilarity_apply (R : Matrix U I ℝ) (γ s : ℝ) (i j : I) :
    memGFSimilarity R γ s i j =
      ∑ u : U, adjustedInteraction R γ s u i * adjustedInteraction R γ s u j := by
  simp [memGFSimilarity_def, Matrix.mul_apply]

@[simp, grind =] theorem memGFSimilarity_one (R : Matrix U I ℝ) (γ : ℝ) :
    memGFSimilarity R γ 1 = conventionalSimilarity R γ := by
  simp [memGFSimilarity_def, conventionalSimilarity_def]

/-- Positive semidefiniteness of `memGFSimilarity R γ s`. -/
theorem posSemidef_memGFSimilarity (R : Matrix U I ℝ) (γ s : ℝ) :
    (memGFSimilarity R γ s).PosSemidef :=
  posSemidef_transpose_mul_self_aux (adjustedInteraction R γ s)

/-- Hermiticity of `memGFSimilarity R γ s`. -/
theorem isHermitian_memGFSimilarity (R : Matrix U I ℝ) (γ s : ℝ) :
    (memGFSimilarity R γ s).IsHermitian :=
  (posSemidef_memGFSimilarity R γ s).isHermitian

/-- Symmetry of `memGFSimilarity R γ s`. -/
theorem isSymm_memGFSimilarity (R : Matrix U I ℝ) (γ s : ℝ) :
    (memGFSimilarity R γ s).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_memGFSimilarity R γ s)

/-- Nonnegative interactions induce entrywise nonnegative `memGFSimilarity` entries. -/
theorem memGFSimilarity_nonneg {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (γ s : ℝ)
    (i j : I) : 0 ≤ memGFSimilarity R γ s i j := by
  rw [memGFSimilarity_apply]
  exact Finset.sum_nonneg fun u _ ↦
    mul_nonneg (adjustedInteraction_nonneg hR γ s u i) (adjustedInteraction_nonneg hR γ s u j)

@[simp, grind =] theorem memGFSimilarity_mulVec_eq_gramMulVec (R : Matrix U I ℝ) (γ s : ℝ)
    (q : I → ℝ) : memGFSimilarity R γ s *ᵥ q = gramMulVec (adjustedInteraction R γ s) q := by
  rw [memGFSimilarity_def, transpose_mul_self_mulVec_eq_gramMulVec]

/-- Block matrix-free Gram identity $\tilde{P} Q = \bar{R}^\top (\bar{R} Q)$. -/
theorem memGFSimilarity_mul_eq {k : Type*} (R : Matrix U I ℝ) (γ s : ℝ) (Q : Matrix I k ℝ) :
    memGFSimilarity R γ s * Q =
      (adjustedInteraction R γ s)ᵀ * (adjustedInteraction R γ s * Q) := by
  rw [memGFSimilarity_def, Matrix.mul_assoc]

end MemGFSimilarity

/-! ### Per-User Lanczos Krylov Basis, Tridiagonal Projection, and Stepwise Recurrence -/

section UserLanczos
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- User-specific $K$-column Lanczos basis matrix $Q_u \in \mathbb{R}^{|\mathcal{I}| \times K}$
generated by `(P, r_u)`. -/
noncomputable def userKrylovBasis (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    Matrix I (Fin K) ℝ := Matrix.lanczosQ P r_u K

theorem userKrylovBasis_def (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    userKrylovBasis P r_u K = Matrix.lanczosQ P r_u K := by rfl

@[simp, grind =] theorem userKrylovBasis_apply (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    (K : ℕ) (i : I) (j : Fin K) :
    userKrylovBasis P r_u K i j = (Matrix.lanczosVec P r_u j).ofLp i := by
  rw [userKrylovBasis_def, Matrix.lanczosQ_apply]

/-- User-specific $K \times K$ symmetric tridiagonal Lanczos matrix $T_u$ of `(P, r_u)`. -/
noncomputable def userProjectedTridiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.lanczosT P r_u K

theorem userProjectedTridiag_def (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    userProjectedTridiag P r_u K = Matrix.lanczosT P r_u K := by rfl

/-- Entrywise tridiagonal formula for `userProjectedTridiag` via $\alpha_j$ and $\beta_j$. -/
theorem userProjectedTridiag_apply (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ)
    (i j : Fin K) :
    userProjectedTridiag P r_u K i j =
      if (i : ℕ) = (j : ℕ) then Matrix.lanczosDiag P r_u i
      else if (i : ℕ) = (j : ℕ) + 1 then Matrix.lanczosSubdiag P r_u j
      else if (i : ℕ) + 1 = (j : ℕ) then Matrix.lanczosSubdiag P r_u i
      else 0 := by
  simp [userProjectedTridiag_def, Matrix.lanczosT_apply]

@[simp, grind =] theorem userProjectedTridiag_apply_diag (P : Matrix I I ℝ)
    (r_u : EuclideanSpace ℝ I) (K : ℕ) (j : Fin K) :
    userProjectedTridiag P r_u K j j = Matrix.lanczosDiag P r_u j := by
  rw [userProjectedTridiag_def, Matrix.lanczosT_apply_diag]

theorem userProjectedTridiag_apply_subdiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} {i j : Fin K} (h : (i : ℕ) = (j : ℕ) + 1) :
    userProjectedTridiag P r_u K i j = Matrix.lanczosSubdiag P r_u j := by
  simpa [userProjectedTridiag_def] using Matrix.lanczosT_apply_subdiag P r_u h

theorem userProjectedTridiag_apply_superdiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} {i j : Fin K} (h : (i : ℕ) + 1 = (j : ℕ)) :
    userProjectedTridiag P r_u K i j = Matrix.lanczosSubdiag P r_u i := by
  simpa [userProjectedTridiag_def] using Matrix.lanczosT_apply_superdiag P r_u h

theorem userProjectedTridiag_apply_of_off_tridiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K : ℕ} {i j : Fin K} (h : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) :
    userProjectedTridiag P r_u K i j = 0 := by
  rw [userProjectedTridiag_def, Matrix.lanczosT_apply_of_off_tridiag P r_u h]

/-- Unconditional tridiagonality of `userProjectedTridiag P r_u K`. -/
theorem isTridiagonal_userProjectedTridiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    (K : ℕ) : (userProjectedTridiag P r_u K).IsTridiagonal :=
  Matrix.isTridiagonal_lanczosT P r_u K

/-- Unconditional symmetry of `userProjectedTridiag P r_u K` over $\mathbb{R}$. -/
theorem isSymm_userProjectedTridiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    (userProjectedTridiag P r_u K).IsSymm :=
  Matrix.isSymm_lanczosT P r_u K

/-- Unconditional real Hermiticity of `userProjectedTridiag P r_u K`. -/
theorem isHermitian_userProjectedTridiag (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) :
    (userProjectedTridiag P r_u K).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_userProjectedTridiag P r_u K)

/-- Initial Lanczos basis vector $q_{u,0} = \|r_u\|_2^{-1} r_u$. -/
theorem lanczosVec_zero_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) :
    Matrix.lanczosVec P r_u 0 = ‖r_u‖⁻¹ • r_u := by simp

/-- Conditional normalization form of the Lanczos update: $q_{u,j+1} = \beta_j^{-1} w_u$ when
$\beta_j \ne 0$, and $0$ upon invariant-subspace termination $\beta_j = 0$. -/
theorem lanczosVec_succ_eq_ite_ne_zero (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (j : ℕ) :
    Matrix.lanczosVec P r_u (j + 1) =
      if Matrix.lanczosSubdiag P r_u j ≠ 0 then
        (Matrix.lanczosSubdiag P r_u j)⁻¹ • Matrix.lanczosRes P r_u j
      else 0 := by
  rw [Matrix.lanczosVec_eq_ite]
  by_cases h : Matrix.lanczosSubdiag P r_u j = 0 <;> simp [h]

/-- Matrix-free inner-product formula for $\alpha_j$ on $P = \bar{R}^\top \bar{R}$. -/
theorem lanczosDiag_gram_eq {U : Type*} [Fintype U] (Rbar : Matrix U I ℝ)
    (r_u : EuclideanSpace ℝ I) (j : ℕ) :
    Matrix.lanczosDiag (Rbarᵀ * Rbar) r_u j =
      (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp ⬝ᵥ
        (Rbarᵀ *ᵥ (Rbar *ᵥ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp) -
          if j = 0 then 0
          else Matrix.lanczosSubdiag (Rbarᵀ * Rbar) r_u (j - 1) •
            (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (j - 1)).ofLp) := by
  have hinner : ∀ x y : EuclideanSpace ℝ I, inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := fun x y ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rcases j with _ | m
  · rw [Matrix.lanczosDiag_zero, hinner, toEuclideanLin_transpose_mul_self_ofLp,
      gramMulVec_apply]; simp
  · rw [Matrix.lanczosDiag_succ, hinner]
    change (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (m + 1)).ofLp ⬝ᵥ
        (((Rbarᵀ * Rbar).toEuclideanLin (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (m + 1))).ofLp -
          Matrix.lanczosSubdiag (Rbarᵀ * Rbar) r_u m •
            (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u m).ofLp) = _
    rw [toEuclideanLin_transpose_mul_self_ofLp, gramMulVec_apply]; simp

/-- Nonnegativity of $\alpha_j = \|\bar{R} q_{u,j}\|_2^2$ on $\bar{R}^\top \bar{R}$. -/
theorem lanczosDiag_gram_nonneg {U : Type*} [Fintype U] (Rbar : Matrix U I ℝ)
    (r_u : EuclideanSpace ℝ I) (j : ℕ) :
    0 ≤ Matrix.lanczosDiag (Rbarᵀ * Rbar) r_u j := by
  rw [Matrix.lanczosDiag_eq_inner]
  have h1 :
      inner ℝ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j)
        ((Rbarᵀ * Rbar).toEuclideanLin (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j)) =
      (Rbar *ᵥ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp) ⬝ᵥ
        (Rbar *ᵥ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp) := by
    have h0 :
        inner ℝ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j)
          ((Rbarᵀ * Rbar).toEuclideanLin (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j)) =
        (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp ⬝ᵥ
          ((Rbarᵀ * Rbar) *ᵥ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp) := by
      simp [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, dotProduct, mul_comm]
    rw [h0, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1]
  exact Finset.sum_nonneg fun u _ ↦ mul_self_nonneg _

/-- Matrix-free three-term Lanczos residual identity on $P = \bar{R}^\top \bar{R}$ via
$\bar{R}^\top (\bar{R} q_{u,j})$ without materializing $\bar{R}^\top \bar{R}$. -/
theorem lanczosRes_gram_ofLp_eq {U : Type*} [Fintype U] (Rbar : Matrix U I ℝ)
    (r_u : EuclideanSpace ℝ I) (j : ℕ) :
    (Matrix.lanczosRes (Rbarᵀ * Rbar) r_u j).ofLp =
      Rbarᵀ *ᵥ (Rbar *ᵥ (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp) -
        (if j = 0 then 0
        else Matrix.lanczosSubdiag (Rbarᵀ * Rbar) r_u (j - 1) •
          (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (j - 1)).ofLp) -
        Matrix.lanczosDiag (Rbarᵀ * Rbar) r_u j •
          (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u j).ofLp := by
  rcases j with _ | m
  · rw [Matrix.lanczosRes_zero]
    change ((Rbarᵀ * Rbar).toEuclideanLin (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u 0)).ofLp -
        Matrix.lanczosDiag (Rbarᵀ * Rbar) r_u 0 •
          (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u 0).ofLp = _
    rw [toEuclideanLin_transpose_mul_self_ofLp, gramMulVec_apply]; simp
  · rw [Matrix.lanczosRes_succ]
    change ((Rbarᵀ * Rbar).toEuclideanLin (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (m + 1))).ofLp -
        Matrix.lanczosSubdiag (Rbarᵀ * Rbar) r_u m •
          (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u m).ofLp -
        Matrix.lanczosDiag (Rbarᵀ * Rbar) r_u (m + 1) •
          (Matrix.lanczosVec (Rbarᵀ * Rbar) r_u (m + 1)).ofLp = _
    rw [toEuclideanLin_transpose_mul_self_ofLp, gramMulVec_apply]; simp

/-- Specialization of `lanczosRes_gram_ofLp_eq` to `memGFSimilarity R γ s`. -/
theorem lanczosRes_memGFSimilarity_ofLp_eq {U : Type*} [Fintype U] [DecidableEq U]
    (R : Matrix U I ℝ) (γ s : ℝ) (r_u : EuclideanSpace ℝ I) (j : ℕ) :
    (Matrix.lanczosRes (memGFSimilarity R γ s) r_u j).ofLp =
      (adjustedInteraction R γ s)ᵀ *ᵥ
          (adjustedInteraction R γ s *ᵥ
            (Matrix.lanczosVec (memGFSimilarity R γ s) r_u j).ofLp) -
        (if j = 0 then 0
        else Matrix.lanczosSubdiag (memGFSimilarity R γ s) r_u (j - 1) •
          (Matrix.lanczosVec (memGFSimilarity R γ s) r_u (j - 1)).ofLp) -
        Matrix.lanczosDiag (memGFSimilarity R γ s) r_u j •
          (Matrix.lanczosVec (memGFSimilarity R γ s) r_u j).ofLp :=
  lanczosRes_gram_ofLp_eq (adjustedInteraction R γ s) r_u j

/-- Dimension equality between `euclideanKrylovSubspace P r_u K` and
`matrixKrylovSubspace P r_u.ofLp K`. -/
theorem finrank_euclideanKrylovSubspace_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    (K : ℕ) :
    Module.finrank ℝ (euclideanKrylovSubspace P r_u K) =
      Module.finrank ℝ (matrixKrylovSubspace P r_u.ofLp K) := by
  let e : EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) := WithLp.linearEquiv 2 ℝ (I → ℝ)
  have hmap : (euclideanKrylovSubspace P r_u K).map (e : EuclideanSpace ℝ I →ₗ[ℝ] (I → ℝ)) =
      matrixKrylovSubspace P r_u.ofLp K := by
    ext x; rw [Submodule.mem_map, mem_matrixKrylovSubspace_iff_exists_degreeLT]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem_euclideanKrylovSubspace_iff_exists_degreeLT.mp hy
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(aeval P p).toEuclideanLin r_u,
        mem_euclideanKrylovSubspace_iff_exists_degreeLT.mpr ⟨p, hp, rfl⟩, rfl⟩
  rw [← hmap]
  exact (e.submoduleMap (euclideanKrylovSubspace P r_u K)).finrank_eq

/-- Non-breakdown criterion for `euclideanKrylovSubspace` when `P` is Hermitian and $1 \le K$. -/
theorem finrank_euclideanKrylovSubspace_eq_iff_subdiag_ne_zero {P : Matrix I I ℝ}
    (hP : P.IsHermitian) {r_u : EuclideanSpace ℝ I} {K : ℕ} (hK : 1 ≤ K) :
    Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K ↔
      r_u ≠ 0 ∧ ∀ j : ℕ, j + 1 < K → Matrix.lanczosSubdiag P r_u j ≠ 0 := by
  rw [euclideanKrylovSubspace_def]
  exact Matrix.finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero hP hK

/-- Orthonormality $Q_u^\top Q_u = I_K$ under Hermitian `P` and Krylov non-breakdown. -/
theorem transpose_userKrylovBasis_mul_self {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {r_u : EuclideanSpace ℝ I} {K : ℕ}
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    (userKrylovBasis P r_u K)ᵀ * userKrylovBasis P r_u K = 1 := by
  rw [userKrylovBasis_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.conjTranspose_lanczosQ_mul_self hP (by rwa [← euclideanKrylovSubspace_def])

/-- Under Hermitian `P` and Krylov non-breakdown, columns of `userKrylovBasis P r_u K` span
`matrixKrylovSubspace P r_u.ofLp K`. -/
theorem span_col_userKrylovBasis_eq_matrixKrylovSubspace {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {r_u : EuclideanSpace ℝ I} {K : ℕ}
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    Submodule.span ℝ (Set.range fun j : Fin K ↦ fun i : I ↦ userKrylovBasis P r_u K i j) =
      matrixKrylovSubspace P r_u.ofLp K := by
  rw [userKrylovBasis_def, matrixKrylovSubspace_def]
  exact Matrix.span_col_lanczosQ_eq_krylovSubspace hP (by rwa [← euclideanKrylovSubspace_def])

/-- Galerkin tridiagonal compression identity $Q_u^\top P Q_u = T_u$ under Hermitian `P` and
Krylov non-breakdown $\dim \mathcal{K}_K(P, r_u) = K$. -/
theorem transpose_userKrylovBasis_mul_mul {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {r_u : EuclideanSpace ℝ I} {K : ℕ}
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    (userKrylovBasis P r_u K)ᵀ * P * userKrylovBasis P r_u K =
      userProjectedTridiag P r_u K := by
  rw [userKrylovBasis_def, userProjectedTridiag_def,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.conjTranspose_lanczosQ_mul_mul hP (by rwa [← euclideanKrylovSubspace_def])

/-- Initial-signal projection $Q_u^\top r_u = \|r_u\|_2 e_0$ for `[NeZero K]` under
non-breakdown. -/
theorem transpose_userKrylovBasis_mulVec_self {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {r_u : EuclideanSpace ℝ I} {K : ℕ} [NeZero K]
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    (userKrylovBasis P r_u K)ᵀ *ᵥ r_u.ofLp = ‖r_u‖ • Pi.single 0 1 := by
  have hr : ‖r_u‖ • (userKrylovBasis P r_u K *ᵥ Pi.single 0 1) = r_u.ofLp :=
    Matrix.norm_smul_lanczosQ_mulVec_single_zero P r_u
  rw [← hr, mulVec_smul, mulVec_mulVec, transpose_userKrylovBasis_mul_self hP hdim, one_mulVec]

/-- Explicit `1 ≤ K` form of $Q_u^\top r_u = \|r_u\|_2 e_{\langle 0, hK \rangle}$. -/
theorem transpose_userKrylovBasis_mulVec_eq_single {P : Matrix I I ℝ} (hP : P.IsHermitian)
    {r_u : EuclideanSpace ℝ I} {K : ℕ} (hK : 1 ≤ K)
    (hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u K) = K) :
    (userKrylovBasis P r_u K)ᵀ *ᵥ r_u.ofLp = ‖r_u‖ • Pi.single ⟨0, hK⟩ 1 := by
  have : NeZero K := ⟨by omega⟩
  exact transpose_userKrylovBasis_mulVec_self hP hdim

end UserLanczos

/-! ### Polynomial Graph Filters, Predicted Scores, and Cached Prefix Reuse -/

section PolyFilter

/-- Scalar polynomial $\sum_{m=0}^N a_m X^m \in \mathbb{R}[X]$ with coefficients `a`. -/
noncomputable def filterPoly (a : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (N + 1), Polynomial.C (a m) * Polynomial.X ^ m

theorem filterPoly_def (a : ℕ → ℝ) (N : ℕ) :
    filterPoly a N = ∑ m ∈ Finset.range (N + 1), Polynomial.C (a m) * Polynomial.X ^ m := by rfl

@[simp, grind =] theorem eval_filterPoly (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    (filterPoly a N).eval x = ∑ m ∈ Finset.range (N + 1), a m * x ^ m := by
  rw [filterPoly_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Polynomial.eval_add, ih, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_range_succ]

/-- Whenever $N < K$, `filterPoly a N` belongs to `Polynomial.degreeLT ℝ K`. -/
theorem filterPoly_mem_degreeLT (a : ℕ → ℝ) {N K : ℕ} (hNK : N < K) :
    filterPoly a N ∈ Polynomial.degreeLT ℝ K := by
  rw [filterPoly_def]
  refine Submodule.sum_mem (Polynomial.degreeLT ℝ K) fun m hm ↦ ?_
  have hmK : m < K := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hNK
  exact Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_C_mul_X_pow_le m (a m)).trans_lt (Nat.cast_lt.mpr hmK))

section MatrixPoly
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- General matrix polynomial graph filter $f(M) = \sum_{m=0}^N a_m M^m$ including $a_0 I$. -/
def polyGraphFilter (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) : Matrix n n ℝ :=
  ∑ m ∈ Finset.range (N + 1), a m • M ^ m

theorem polyGraphFilter_def (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter M a N = ∑ m ∈ Finset.range (N + 1), a m • M ^ m := by rfl

@[simp, grind =] theorem polyGraphFilter_zero (M : Matrix n n ℝ) (a : ℕ → ℝ) :
    polyGraphFilter M a 0 = a 0 • 1 := by simp [polyGraphFilter_def]

theorem polyGraphFilter_succ (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter M a (N + 1) = polyGraphFilter M a N + a (N + 1) • M ^ (N + 1) := by
  rw [polyGraphFilter_def, polyGraphFilter_def, Finset.sum_range_succ]

/-- Polynomial algebra evaluation representation of `polyGraphFilter` via `filterPoly`. -/
theorem polyGraphFilter_eq_aeval_filterPoly (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter M a N = Polynomial.aeval M (filterPoly a N) := by
  rw [polyGraphFilter_def, filterPoly_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, aeval_X, smul_mul_assoc,
    one_mul]

/-- Explicit `aeval` expansion of `polyGraphFilter M a N`. -/
theorem polyGraphFilter_eq_aeval (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter M a N =
      Polynomial.aeval M
        (∑ m ∈ Finset.range (N + 1), Polynomial.C (a m) * Polynomial.X ^ m) := by
  rw [← filterPoly_def, polyGraphFilter_eq_aeval_filterPoly]

/-- Splitting `polyGraphFilter` into $a_0 I$ plus `conventionalPolyFilter`. -/
theorem polyGraphFilter_eq_add_conventionalPolyFilter (M : Matrix n n ℝ) (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter M a N = a 0 • 1 + conventionalPolyFilter M a N := by
  rw [polyGraphFilter_def, conventionalPolyFilter_def, Finset.sum_range_succ']
  have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hk1, hkN⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hm_eq⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map, pow_zero, add_comm]
  rfl

/-- When $a_0 = 0$, `polyGraphFilter M a N` coincides with `conventionalPolyFilter M a N`. -/
theorem polyGraphFilter_eq_conventionalPolyFilter_of_zero (M : Matrix n n ℝ) {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (N : ℕ) : polyGraphFilter M a N = conventionalPolyFilter M a N := by
  rw [polyGraphFilter_eq_add_conventionalPolyFilter, ha0, zero_smul, zero_add]

/-- Spectral `graphFilter` representation of `polyGraphFilter` relative to $L = I - P$. -/
theorem polyGraphFilter_eq_graphFilter_one_sub {P : Matrix n n ℝ} (hP : P.IsHermitian)
    (a : ℕ → ℝ) (N : ℕ) :
    polyGraphFilter P a N =
      graphFilter (Matrix.isHermitian_one.sub hP)
        (fun lam ↦ ∑ m ∈ Finset.range (N + 1), a m * (1 - lam) ^ m) :=
  sum_range_smul_pow_eq_graphFilter_one_sub hP a N

end MatrixPoly

/-- Cached inference evaluator computing $\|r_u\|_2 Q_u f(T_u) e_0$ from `(norm_r, Q_u, T_u)`
without referencing `P` or `R`. -/
def cachedMemGFScore {I : Type*} {K : ℕ} [NeZero K] (norm_r : ℝ) (Q_u : Matrix I (Fin K) ℝ)
    (T_u : Matrix (Fin K) (Fin K) ℝ) (a : ℕ → ℝ) (N : ℕ) : I → ℝ :=
  norm_r • (Q_u *ᵥ (polyGraphFilter T_u a N *ᵥ Pi.single 0 1))

theorem cachedMemGFScore_def {I : Type*} {K : ℕ} [NeZero K] (norm_r : ℝ)
    (Q_u : Matrix I (Fin K) ℝ) (T_u : Matrix (Fin K) (Fin K) ℝ) (a : ℕ → ℝ) (N : ℕ) :
    cachedMemGFScore norm_r Q_u T_u a N =
      norm_r • (Q_u *ᵥ (polyGraphFilter T_u a N *ᵥ Pi.single 0 1)) := by rfl

section ScoresAndPrefix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Predicted preference vector $s_u = \|r_u\|_2 Q_u f(T_u) e_0$ of `Mem-GF` in the $K$-step
Lanczos Krylov subspace of `(P, r_u)`. -/
noncomputable def memGFScore (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) : I → ℝ :=
  ‖r_u‖ • (userKrylovBasis P r_u K *ᵥ
    (polyGraphFilter (userProjectedTridiag P r_u K) a N *ᵥ Pi.single 0 1))

theorem memGFScore_def (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) :
    memGFScore P r_u K a N =
      ‖r_u‖ • (userKrylovBasis P r_u K *ᵥ
        (polyGraphFilter (userProjectedTridiag P r_u K) a N *ᵥ Pi.single 0 1)) := by rfl

@[simp, grind =] theorem memGFScore_zero_signal (P : Matrix I I ℝ) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) : memGFScore P 0 K a N = 0 := by simp [memGFScore_def]

/-- `memGFScore` factors through the interaction-free cached evaluator `cachedMemGFScore`. -/
theorem memGFScore_eq_cachedMemGFScore (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I) (K : ℕ)
    [NeZero K] (a : ℕ → ℝ) (N : ℕ) :
    memGFScore P r_u K a N =
      cachedMemGFScore ‖r_u‖ (userKrylovBasis P r_u K)
        (userProjectedTridiag P r_u K) a N := by rfl

/-- Restricting `userKrylovBasis P r_u K` to its leading `K'` columns ($K' \le K$) recovers
`userKrylovBasis P r_u K'`. -/
@[simp, grind =] theorem userKrylovBasis_submatrix_castLE (P : Matrix I I ℝ)
    (r_u : EuclideanSpace ℝ I) {K' K : ℕ} (hK : K' ≤ K) :
    (userKrylovBasis P r_u K).submatrix id (Fin.castLE hK) = userKrylovBasis P r_u K' := by
  rw [userKrylovBasis_def, userKrylovBasis_def, Matrix.lanczosQ_submatrix_castLE]

/-- Restricting `userProjectedTridiag P r_u K` to its leading $K' \times K'$ block ($K' \le K$)
recovers `userProjectedTridiag P r_u K'`. -/
@[simp, grind =] theorem userProjectedTridiag_submatrix_castLE (P : Matrix I I ℝ)
    (r_u : EuclideanSpace ℝ I) {K' K : ℕ} (hK : K' ≤ K) :
    (userProjectedTridiag P r_u K).submatrix (Fin.castLE hK) (Fin.castLE hK) =
      userProjectedTridiag P r_u K' := by
  rw [userProjectedTridiag_def, userProjectedTridiag_def, Matrix.lanczosT_submatrix_castLE]

/-- Prefix-reuse invariance of `memGFScore`: for any polynomial filter of order $N < K' \le K$,
evaluating on the `K'`-prefix agrees identically with `memGFScore P r_u K a N`. -/
theorem memGFScore_prefix_eq (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K' K : ℕ} [NeZero K'] [NeZero K] (hK : K' ≤ K) (a : ℕ → ℝ) {N : ℕ} (hN : N < K') :
    memGFScore P r_u K' a N = memGFScore P r_u K a N := by
  rw [memGFScore_def, memGFScore_def, userKrylovBasis_def, userKrylovBasis_def,
    userProjectedTridiag_def, userProjectedTridiag_def, polyGraphFilter_eq_aeval_filterPoly,
    polyGraphFilter_eq_aeval_filterPoly]
  exact (Matrix.lanczos_norm_smul_aeval_prefix_eq P r_u hK (filterPoly_mem_degreeLT a hN)).1

/-- Evaluating `cachedMemGFScore` on the leading `K'` columns and $K' \times K'$ block of a
cached `(Q_u, T_u)` pair reproduces `memGFScore P r_u K a N` for $N < K' \le K$. -/
theorem cachedMemGFScore_prefix_eq_memGFScore (P : Matrix I I ℝ) (r_u : EuclideanSpace ℝ I)
    {K' K : ℕ} [NeZero K'] [NeZero K] (hK : K' ≤ K) (a : ℕ → ℝ) {N : ℕ} (hN : N < K') :
    cachedMemGFScore ‖r_u‖ ((userKrylovBasis P r_u K).submatrix id (Fin.castLE hK))
        ((userProjectedTridiag P r_u K).submatrix (Fin.castLE hK) (Fin.castLE hK)) a N =
      memGFScore P r_u K a N := by
  rw [userKrylovBasis_submatrix_castLE, userProjectedTridiag_submatrix_castLE,
    ← memGFScore_eq_cachedMemGFScore]
  exact memGFScore_prefix_eq P r_u hK a hN

end ScoresAndPrefix

section AllScores
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Full-dataset `Mem-GF` preference mapping assigning to each user $u \in \mathcal{U}$ the
Krylov-filtered score vector from `memGFSimilarity R γ s` and `userSignalEuclidean R u`. -/
noncomputable def memGFAllScores (R : Matrix U I ℝ) (γ s : ℝ) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) (u : U) : I → ℝ :=
  memGFScore (memGFSimilarity R γ s) (userSignalEuclidean R u) K a N

theorem memGFAllScores_def (R : Matrix U I ℝ) (γ s : ℝ) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) (u : U) :
    memGFAllScores R γ s K a N u =
      memGFScore (memGFSimilarity R γ s) (userSignalEuclidean R u) K a N := by rfl

@[simp, grind =] theorem memGFAllScores_apply (R : Matrix U I ℝ) (γ s : ℝ) (K : ℕ) [NeZero K]
    (a : ℕ → ℝ) (N : ℕ) (u : U) (i : I) :
    memGFAllScores R γ s K a N u i =
      memGFScore (memGFSimilarity R γ s) (userSignalEuclidean R u) K a N i := by rfl

/-- Dataset-level prefix invariance of `memGFAllScores` for lower-order filters $N < K' \le K$. -/
theorem memGFAllScores_prefix_eq (R : Matrix U I ℝ) (γ s : ℝ)
    {K' K : ℕ} [NeZero K'] [NeZero K] (hK : K' ≤ K) (a : ℕ → ℝ) {N : ℕ} (hN : N < K') (u : U) :
    memGFAllScores R γ s K' a N u = memGFAllScores R γ s K a N u :=
  memGFScore_prefix_eq (memGFSimilarity R γ s) (userSignalEuclidean R u) hK a hN

end AllScores
end PolyFilter

/-! ### Non-Breakdown Joint Satisfiability Witness on a User–Item Interaction Matrix -/

section Witness

private def witnessInteraction : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1]

/-- Concrete binary $2 \times 3$ user–item interaction matrix certifying joint satisfiability of
the `Mem-GF` Hermitian similarity and $K = 2$ Lanczos non-breakdown hypotheses, together with
orthonormality, Galerkin tridiagonal compression, and exact degree-$1$ score reproduction. -/
theorem exists_memGF_nonbreakdown_witness :
    ∃ (R : Matrix (Fin 2) (Fin 3) ℝ) (u : Fin 2),
      (∀ v i, 0 ≤ R v i) ∧
      let P := memGFSimilarity R 0 1
      let r_u := userSignalEuclidean R u
      P.PosSemidef ∧
      Module.finrank ℝ (euclideanKrylovSubspace P r_u 2) = 2 ∧
      (userKrylovBasis P r_u 2)ᵀ * userKrylovBasis P r_u 2 = 1 ∧
      (userKrylovBasis P r_u 2)ᵀ * P * userKrylovBasis P r_u 2 = userProjectedTridiag P r_u 2 ∧
      ∀ a : ℕ → ℝ, memGFScore P r_u 2 a 1 = polyGraphFilter P a 1 *ᵥ userSignal R u := by
  refine ⟨witnessInteraction, 0, fun v i ↦ by
    fin_cases v <;> fin_cases i <;> simp [witnessInteraction], ?_⟩
  dsimp only
  let P := memGFSimilarity witnessInteraction 0 1
  let r_u := userSignalEuclidean witnessInteraction 0
  have hP_psd : P.PosSemidef := posSemidef_memGFSimilarity witnessInteraction 0 1
  have hP_herm : P.IsHermitian := isHermitian_memGFSimilarity witnessInteraction 0 1
  have hru_ne : r_u ≠ 0 := fun h0 ↦ by
    have h00 : r_u 0 = 0 := by simp [h0]
    simp [r_u, witnessInteraction] at h00
  have hres_ne : Matrix.lanczosRes P r_u 0 ≠ 0 := fun hres0 ↦ by
    have hvec := congrArg WithLp.ofLp (Matrix.toEuclideanLin_lanczosVec_eq P r_u 0)
    rw [Matrix.lanczosSubdiag_def, hres0, norm_zero] at hvec
    simp only [↓reduceIte, zero_add, RCLike.ofReal_real_eq_id, id_eq, zero_smul, add_zero,
      Matrix.lanczosVec_zero, map_smul] at hvec
    have hvec2 := congr_fun hvec 2
    change ‖r_u‖⁻¹ * (P *ᵥ r_u.ofLp) 2 =
      Matrix.lanczosDiag P r_u 0 * (‖r_u‖⁻¹ * r_u.ofLp 2) at hvec2
    have hPr2 : (P *ᵥ r_u.ofLp) 2 = 2 := by
      simp [P, mulVec, dotProduct, Fin.sum_univ_three, conventionalSimilarity_apply,
        Fin.sum_univ_two, witnessInteraction, r_u]
      norm_num
    have hr2 : r_u.ofLp 2 = 0 := by simp [r_u, witnessInteraction]
    have hnr : ‖r_u‖ ≠ 0 := norm_ne_zero_iff.mpr hru_ne
    rw [hPr2, hr2, mul_zero, mul_zero] at hvec2
    exact absurd hvec2 (mul_ne_zero (inv_ne_zero hnr) two_ne_zero)
  have hdim : Module.finrank ℝ (euclideanKrylovSubspace P r_u 2) = 2 :=
    (finrank_euclideanKrylovSubspace_eq_iff_subdiag_ne_zero hP_herm (by omega)).mpr
      ⟨hru_ne, fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        exact Matrix.lanczosSubdiag_eq_zero_iff.not.mpr hres_ne⟩
  refine ⟨hP_psd, hdim, transpose_userKrylovBasis_mul_self hP_herm hdim,
    transpose_userKrylovBasis_mul_mul hP_herm hdim, fun a ↦ ?_⟩
  rw [memGFScore_def, userKrylovBasis_def, userProjectedTridiag_def,
    polyGraphFilter_eq_aeval_filterPoly, polyGraphFilter_eq_aeval_filterPoly]
  exact (Matrix.lanczos_aeval_mulVec_eq P r_u (filterPoly_mem_degreeLT a (by omega))).symm

end Witness

end Papers.arxiv_2606_21540
