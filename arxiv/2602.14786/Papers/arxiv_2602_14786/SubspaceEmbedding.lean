module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14786/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Papers.arxiv_2602_14786.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.MeanInequalities

/-!
# Subspace Embeddings, Matrix Inner-Product Distortion, and Singular Value Bounds

Formalization of Section 3.1 of `arXiv:2602.14786v3` (`main.tex`):
1. Column-wise decomposition of Frobenius norms and inner products on $\mathbb{R}^{n \times s}$.
2. Two-sided singular value distortion bounds for vector $\varepsilon$-subspace embeddings
   (Definition 3.1).
3. Frobenius inner-product preservation on matrices whose columns lie in an embedded subspace.
4. Equivalence between vector subspace embeddings of $\mathrm{range}(V)$ and matrix subspace
   embeddings of $\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$ (Definition 3.2,
   Proposition 3.1 `\label{prop:mat_from_vec}`), and singular value bounds for matrix subspace
   embeddings (Proposition 3.2 `\label{eq3.5}`).

## Main results

- `Papers.arxiv_2602_14786.colVec`, `Papers.arxiv_2602_14786.frobenius_norm_sq_eq_sum_colVec`,
  `Papers.arxiv_2602_14786.frobeniusInner_eq_sum_colVec`.
- `Papers.arxiv_2602_14786.singularValues_le_of_isSubspaceEmbedding`,
  `Papers.arxiv_2602_14786.le_singularValues_of_isSubspaceEmbedding`,
  `Papers.arxiv_2602_14786.singularValues_min_max_bounds_of_isSubspaceEmbedding`.
- `Papers.arxiv_2602_14786.abs_frobeniusInner_sub_le_of_isSubspaceEmbedding`.
- `Papers.arxiv_2602_14786.isMatrixSubspaceEmbedding_of_vector`,
  `Papers.arxiv_2602_14786.isSubspaceEmbedding_range_of_matrix`.
- `Papers.arxiv_2602_14786.matrix_subspaceEmbedding_singularValues`,
  `Papers.arxiv_2602_14786.matrix_subspaceEmbedding_singularValues_min_max`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 3.1:
  - Definition 3.1:
    `singularValues_le_of_isSubspaceEmbedding`, `le_singularValues_of_isSubspaceEmbedding`,
    `singularValues_min_max_bounds_of_isSubspaceEmbedding`,
    `abs_frobeniusInner_sub_le_of_isSubspaceEmbedding`.
  - Proposition 3.1: `isMatrixSubspaceEmbedding_of_vector`.
  - Proposition 3.2: `isSubspaceEmbedding_range_of_matrix`,
    `matrix_subspaceEmbedding_singularValues`, `matrix_subspaceEmbedding_singularValues_min_max`.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Column-wise decomposition of matrix norms and products -/

section Columns

/-- The $j$-th column of $X \in \mathbb{R}^{n \times s}$ viewed as a vector in
`EuclideanSpace ℝ n`. -/
noncomputable def colVec {n s : Type*} (X : Matrix n s ℝ) (j : s) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i ↦ X i j

@[simp, grind =]
theorem colVec_ofLp {n s : Type*} (X : Matrix n s ℝ) (j : s) (i : n) :
    (colVec X j).ofLp i = X i j := by rfl

/-- Left matrix multiplication acts column-wise via `Matrix.toEuclideanLin`. -/
theorem colVec_mul {ℓ n s : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix ℓ n ℝ) (X : Matrix n s ℝ) (j : s) :
    colVec (Θ * X) j = Θ.toEuclideanLin (colVec X j) := by
  ext i
  simp [colVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]

/-- Squared Euclidean norm of the $j$-th column of $X$. -/
theorem norm_colVec_sq {n s : Type*} [Fintype n] (X : Matrix n s ℝ) (j : s) :
    ‖colVec X j‖ ^ 2 = ∑ i : n, X i j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Frobenius norm of $X$ equals the sum of squared Euclidean norms of its columns. -/
theorem frobenius_norm_sq_eq_sum_colVec {n s : Type*} [Fintype n] [Fintype s]
    (X : Matrix n s ℝ) :
    ‖X‖ ^ 2 = ∑ j : s, ‖colVec X j‖ ^ 2 := by
  rw [← frobeniusNorm_eq_norm, frobeniusNorm_sq, frobeniusInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_colVec_sq]
  simp [sq]

/-- Frobenius inner product of $X$ and $Y$ equals the sum of Euclidean inner products of their
corresponding columns. -/
theorem frobeniusInner_eq_sum_colVec {n s : Type*} [Fintype n] [Fintype s]
    (X Y : Matrix n s ℝ) :
    frobeniusInner X Y = ∑ j : s, ⟪colVec X j, colVec Y j⟫_ℝ := by
  rw [frobeniusInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Rank-one matrix in $\mathbb{R}^{d \times s}$ with column $j_0$ equal to $u$ and all other
columns zero. -/
noncomputable def singleColMat {d s : Type*} [DecidableEq s] (j₀ : s) (u : EuclideanSpace ℝ d) :
    Matrix d s ℝ :=
  Matrix.of fun i j ↦ if j = j₀ then u.ofLp i else 0

@[simp]
theorem singleColMat_apply {d s : Type*} [DecidableEq s] (j₀ : s) (u : EuclideanSpace ℝ d)
    (i : d) (j : s) :
    singleColMat j₀ u i j = if j = j₀ then u.ofLp i else 0 := by rfl

/-- Left-multiplying `singleColMat j₀ u` by $V$ yields `singleColMat j₀ (V.toEuclideanLin u)`. -/
theorem mul_singleColMat {n d s : Type*} [Fintype d] [DecidableEq d] [DecidableEq s]
    (V : Matrix n d ℝ) (j₀ : s) (u : EuclideanSpace ℝ d) :
    V * singleColMat j₀ u = singleColMat j₀ (V.toEuclideanLin u) := by
  ext i j
  by_cases hj : j = j₀
  · subst hj
    simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
  · simp [hj, Matrix.mul_apply]

/-- Squared Frobenius norm of `singleColMat j₀ u` equals `‖u‖ ^ 2`. -/
theorem frobenius_norm_sq_singleColMat {d s : Type*} [Fintype d] [Fintype s] [DecidableEq s]
    (j₀ : s) (u : EuclideanSpace ℝ d) :
    ‖singleColMat j₀ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, Finset.sum_eq_single j₀]
  · congr 2
    apply WithLp.ofLp_injective 2
    ext i
    simp
  · intro j _ hne
    have hzero : colVec (singleColMat j₀ u) j = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [hne]
    simp [hzero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j₀))

end Columns

/-! ### Singular value bounds for vector subspace embeddings (Definition 3.1 helpers) -/

section VectorSingularValues

variable {ℓ n d : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

omit [Fintype ℓ] in
private lemma toEuclideanLin_mul_apply (Θ : Matrix ℓ n ℝ) (V : Matrix n d ℝ)
    (u : EuclideanSpace ℝ d) :
    (Θ * V).toEuclideanLin u = Θ.toEuclideanLin (V.toEuclideanLin u) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Upper singular value bound $\sigma_i(V) \le (1 - \varepsilon)^{-1/2} \sigma_i(\Theta V)$ for
every index $i \in \mathbb{N}$ when $\Theta$ is a vector $\varepsilon$-subspace embedding for
$\mathrm{range}(V)$ (Definition 3.1). -/
theorem singularValues_le_of_isSubspaceEmbedding {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε) (i : ℕ) :
    V.toEuclideanLin.singularValues i ≤
      Real.sqrt (1 - ε)⁻¹ * (Θ * V).toEuclideanLin.singularValues i := by
  refine LinearMap.singularValues_le_mul_of_norm_apply_le (fun u ↦ ?_) i
  have hy : V.toEuclideanLin u ∈ LinearMap.range V.toEuclideanLin := ⟨u, rfl⟩
  have h1m : 0 < 1 - ε := hΘ.one_sub_pos
  have hsq : ‖V.toEuclideanLin u‖ ^ 2 ≤ (1 - ε)⁻¹ * ‖(Θ * V).toEuclideanLin u‖ ^ 2 := by
    rw [toEuclideanLin_mul_apply, le_inv_mul_iff₀ h1m]
    linarith [hΘ.le_norm_sq hy]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr h1m.le)]
  exact hsq

/-- Lower singular value bound $(1 + \varepsilon)^{-1/2} \sigma_i(\Theta V) \le \sigma_i(V)$ for
every index $i \in \mathbb{N}$ when $\Theta$ is a vector $\varepsilon$-subspace embedding for
$\mathrm{range}(V)$ (Definition 3.1). -/
theorem le_singularValues_of_isSubspaceEmbedding {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε) (i : ℕ) :
    Real.sqrt (1 + ε)⁻¹ * (Θ * V).toEuclideanLin.singularValues i ≤
      V.toEuclideanLin.singularValues i := by
  have h1p : 0 < 1 + ε := by linarith [hΘ.nonneg]
  have hle : (Θ * V).toEuclideanLin.singularValues i ≤
      Real.sqrt (1 + ε) * V.toEuclideanLin.singularValues i := by
    refine LinearMap.singularValues_le_mul_of_norm_apply_le (fun u ↦ ?_) i
    have hy : V.toEuclideanLin u ∈ LinearMap.range V.toEuclideanLin := ⟨u, rfl⟩
    rw [toEuclideanLin_mul_apply]
    exact hΘ.norm_le_sqrt_mul hy
  calc
    Real.sqrt (1 + ε)⁻¹ * (Θ * V).toEuclideanLin.singularValues i
        ≤ Real.sqrt (1 + ε)⁻¹ * (Real.sqrt (1 + ε) * V.toEuclideanLin.singularValues i) :=
          mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = (Real.sqrt (1 + ε)⁻¹ * Real.sqrt (1 + ε)) * V.toEuclideanLin.singularValues i := by ring
    _ = V.toEuclideanLin.singularValues i := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr h1p.le), inv_mul_cancel₀ h1p.ne', Real.sqrt_one,
            one_mul]

/-- Full singular value chain
$(1+\varepsilon)^{-1/2}\sigma_{\min}(\Theta V) \le \sigma_{\min}(V) \le \sigma_{\max}(V)
\le (1-\varepsilon)^{-1/2}\sigma_{\max}(\Theta V)$ for vector $\varepsilon$-subspace embeddings
(Definition 3.1). -/
theorem singularValues_min_max_bounds_of_isSubspaceEmbedding
    {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {ε : ℝ}
    (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε) :
    let m := Fintype.card d - 1
    Real.sqrt (1 + ε)⁻¹ * (Θ * V).toEuclideanLin.singularValues m ≤
        V.toEuclideanLin.singularValues m ∧
      V.toEuclideanLin.singularValues m ≤ V.toEuclideanLin.singularValues 0 ∧
      V.toEuclideanLin.singularValues 0 ≤
        Real.sqrt (1 - ε)⁻¹ * (Θ * V).toEuclideanLin.singularValues 0 :=
  ⟨le_singularValues_of_isSubspaceEmbedding hΘ _,
   V.toEuclideanLin.singularValues_antitone (Nat.zero_le _),
   singularValues_le_of_isSubspaceEmbedding hΘ 0⟩

end VectorSingularValues

/-! ### Frobenius inner-product bounds and matrix embeddings (Propositions 3.1–3.2) -/

section MatrixSubspaceEmbedding

variable {ℓ n d s : Type*} [Fintype ℓ] [Fintype n] [DecidableEq n] [Fintype d] [Fintype s]

/-- Frobenius inner-product distortion helper derived from Definition 3.1: if $\Theta$ is a vector
$\varepsilon$-subspace embedding for $\mathcal{V} \le \mathbb{R}^n$, then for all matrices
$X, Y \in \mathbb{R}^{n \times s}$ whose columns lie in $\mathcal{V}$,
$|\langle X, Y \rangle_F - \langle \Theta X, \Theta Y \rangle_F| \le \varepsilon \|X\|_F \|Y\|_F$.
-/
theorem abs_frobeniusInner_sub_le_of_isSubspaceEmbedding {Θ : Matrix ℓ n ℝ}
    {𝒱 : Submodule ℝ (EuclideanSpace ℝ n)} {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding 𝒱 ε)
    {X Y : Matrix n s ℝ} (hX : ∀ j : s, colVec X j ∈ 𝒱) (hY : ∀ j : s, colVec Y j ∈ 𝒱) :
    |frobeniusInner X Y - frobeniusInner (Θ * X) (Θ * Y)| ≤ ε * ‖X‖ * ‖Y‖ := by
  rw [frobeniusInner_eq_sum_colVec X Y, frobeniusInner_eq_sum_colVec (Θ * X) (Θ * Y),
    ← Finset.sum_sub_distrib]
  have hcol : ∀ j : s,
      |⟪colVec X j, colVec Y j⟫_ℝ - ⟪colVec (Θ * X) j, colVec (Θ * Y) j⟫_ℝ| ≤
        ε * ‖colVec X j‖ * ‖colVec Y j‖ := fun j ↦ by
    rw [colVec_mul, colVec_mul]
    exact hΘ.abs_inner_sub_le (hX j) (hY j)
  have hcs : ∑ j : s, ‖colVec X j‖ * ‖colVec Y j‖ ≤
      Real.sqrt (∑ j : s, ‖colVec X j‖ ^ 2) * Real.sqrt (∑ j : s, ‖colVec Y j‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖colVec X j‖) (fun j ↦ ‖colVec Y j‖)
  calc
    |∑ j : s, (⟪colVec X j, colVec Y j⟫_ℝ - ⟪colVec (Θ * X) j, colVec (Θ * Y) j⟫_ℝ)|
        ≤ ∑ j : s, |⟪colVec X j, colVec Y j⟫_ℝ - ⟪colVec (Θ * X) j, colVec (Θ * Y) j⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : s, ε * ‖colVec X j‖ * ‖colVec Y j‖ :=
          Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ε * ∑ j : s, ‖colVec X j‖ * ‖colVec Y j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ε * (Real.sqrt (∑ j : s, ‖colVec X j‖ ^ 2) * Real.sqrt (∑ j : s, ‖colVec Y j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hΘ.nonneg
    _ = ε * ‖X‖ * ‖Y‖ := by
          rw [← frobenius_norm_sq_eq_sum_colVec X, ← frobenius_norm_sq_eq_sum_colVec Y,
            Real.sqrt_sq (norm_nonneg X), Real.sqrt_sq (norm_nonneg Y), mul_assoc]

/-- **Proposition 3.1 (Matrix embedding from vector embedding)**: if
$\Theta$ is an $\varepsilon$-subspace embedding for $\mathrm{range}(V) \le \mathbb{R}^n$, then
$\Theta$ is a matrix $\varepsilon$-subspace embedding for
$\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$. -/
theorem isMatrixSubspaceEmbedding_of_vector [DecidableEq d] {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ}
    {ε : ℝ} (hΘ : Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε) :
    IsMatrixSubspaceEmbedding (s := s) Θ V ε := by
  refine ⟨hΘ.nonneg, hΘ.lt_one, fun X ↦ ?_⟩
  have hcol : ∀ j : s, colVec (V * X) j ∈ LinearMap.range V.toEuclideanLin := fun j ↦
    ⟨colVec X j, (colVec_mul V X j).symm⟩
  rw [frobenius_norm_sq_eq_sum_colVec (V * X), frobenius_norm_sq_eq_sum_colVec (Θ * (V * X)),
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · rw [colVec_mul]
    exact hΘ.le_norm_sq (hcol j)
  · rw [colVec_mul]
    exact hΘ.norm_sq_le (hcol j)

/-- On a nonempty right-hand-side index type $s$, a matrix $\varepsilon$-subspace embedding for
$\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$ induces a vector $\varepsilon$-subspace
embedding for $\mathrm{range}(V)$. -/
theorem isSubspaceEmbedding_range_of_matrix [Nonempty s] [DecidableEq d] {Θ : Matrix ℓ n ℝ}
    {V : Matrix n d ℝ} {ε : ℝ} (hΘ : IsMatrixSubspaceEmbedding (s := s) Θ V ε) :
    Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty s›
  refine ⟨hΘ.1, hΘ.2.1, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨hlo, hhi⟩ := hΘ.2.2 (singleColMat j₀ u)
  rw [mul_singleColMat, frobenius_norm_sq_singleColMat,
    mul_singleColMat, frobenius_norm_sq_singleColMat] at hlo hhi
  exact ⟨hlo, hhi⟩

omit [DecidableEq n] in
/-- **Proposition 3.2 (Singular-value bounds for matrix subspace embeddings)**:
if $\Theta$ is a matrix $\varepsilon$-subspace embedding for
$\mathcal{U} = \{V X : X \in \mathbb{R}^{d \times s}\}$, then for every
$X \in \mathbb{R}^{d \times s}$ and every $i \in \mathbb{N}$,
$(1+\varepsilon)^{-1/2} \sigma_i(\Theta V X) \le \sigma_i(V X)
\le (1-\varepsilon)^{-1/2} \sigma_i(\Theta V X)$. -/
theorem matrix_subspaceEmbedding_singularValues [Nonempty s] [DecidableEq s]
    {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {ε : ℝ}
    (hΘ : IsMatrixSubspaceEmbedding (s := s) Θ V ε) (X : Matrix d s ℝ) (i : ℕ) :
    Real.sqrt (1 + ε)⁻¹ * (Θ * (V * X)).toEuclideanLin.singularValues i ≤
        (V * X).toEuclideanLin.singularValues i ∧
      (V * X).toEuclideanLin.singularValues i ≤
        Real.sqrt (1 - ε)⁻¹ * (Θ * (V * X)).toEuclideanLin.singularValues i := by
  classical
  have hvec : Θ.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε :=
    isSubspaceEmbedding_range_of_matrix hΘ
  have hsub : LinearMap.range (V * X).toEuclideanLin ≤ LinearMap.range V.toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨X.toEuclideanLin u, ?_⟩
    ext r
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hVX : Θ.IsSubspaceEmbedding (LinearMap.range (V * X).toEuclideanLin) ε :=
    hvec.mono hsub
  exact ⟨le_singularValues_of_isSubspaceEmbedding hVX i,
    singularValues_le_of_isSubspaceEmbedding hVX i⟩

omit [DecidableEq n] in
/-- Extremal singular-value sandwich
$(1+\varepsilon)^{-1/2}\sigma_{\min}(\Theta V X) \le \sigma_{\min}(V X) \le \sigma_{\max}(V X)
\le (1-\varepsilon)^{-1/2}\sigma_{\max}(\Theta V X)$ for matrix subspace embeddings
(Proposition 3.2). -/
theorem matrix_subspaceEmbedding_singularValues_min_max [Nonempty s] [DecidableEq s]
    {Θ : Matrix ℓ n ℝ} {V : Matrix n d ℝ} {ε : ℝ}
    (hΘ : IsMatrixSubspaceEmbedding (s := s) Θ V ε) (X : Matrix d s ℝ) :
    let m := Fintype.card s - 1
    Real.sqrt (1 + ε)⁻¹ * (Θ * (V * X)).toEuclideanLin.singularValues m ≤
        (V * X).toEuclideanLin.singularValues m ∧
      (V * X).toEuclideanLin.singularValues m ≤ (V * X).toEuclideanLin.singularValues 0 ∧
      (V * X).toEuclideanLin.singularValues 0 ≤
        Real.sqrt (1 - ε)⁻¹ * (Θ * (V * X)).toEuclideanLin.singularValues 0 :=
  ⟨(matrix_subspaceEmbedding_singularValues hΘ X _).1,
   (V * X).toEuclideanLin.singularValues_antitone (Nat.zero_le _),
   (matrix_subspaceEmbedding_singularValues hΘ X 0).2⟩

end MatrixSubspaceEmbedding

end Papers.arxiv_2602_14786
