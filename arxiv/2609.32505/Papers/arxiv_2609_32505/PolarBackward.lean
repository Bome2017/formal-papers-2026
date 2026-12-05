module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32505.EvdPseudoGrad
public import Papers.arxiv_2609_32505.PreliminariesForward

/-!
# Exact Reverse-Mode Differentiation of the Polar Decomposition

Formalization of the exact reverse-mode differentiation theory for the right polar decomposition
$M = W H$ from Section 5.1 and Appendix D of Parkina, Tsyganov, Kudriashov, Samsonov, and Rakhuba,
*Fast Differentiable SVD on GPU via Polar Decomposition* (`arXiv:2609.32505`), reusing
`PaperLib.Analysis.Matrix.RightPolarDecomposition` and
`PaperLib.Analysis.Matrix.ContinuousLyapunov`:

1. **Symmetric Lyapunov inner-product duality and eigendecomposition solver**: Frobenius inner
   product adjointness for coupled symmetric Lyapunov equations, the closed-form spectral solver
   `lyapunovSymmSol`, existence and uniqueness of Lyapunov solutions for orthogonal positive
   eigendecompositions and symmetric positive-definite matrices
   (`Matrix.PosDef.existsUnique_lyapunov`, `Matrix.PosDef.existsUnique_isSymm_lyapunov`), and
   eigenbasis invariance of `lyapunovSymmSol` and `polarBackwardGrad`.
2. **Fréchet smoothness of canonical polar factors and exact reverse-mode VJP**: $C^\infty$
   smoothness (`ContDiffAt ℝ ⊤`) and explicit Fréchet derivatives of `Matrix.polarSymmFactor` and
   `Matrix.stiefelPolarFactor` recalled from `PaperLib.Analysis.Matrix.RightPolarDecomposition`
   (`Matrix.contDiffAt_polarSymmFactor`, `Matrix.differentiableAt_polarSymmFactor`,
   `Matrix.isSymm_fderiv_polarSymmFactor`, `Matrix.lyapunov_fderiv_polarSymmFactor`,
   `Matrix.contDiffAt_stiefelPolarFactor`, `Matrix.differentiableAt_stiefelPolarFactor`,
   `Matrix.fderiv_stiefelPolarFactor_mul_add_mul_fderiv_polarSymmFactor`,
   `Matrix.fderiv_stiefelPolarFactor_apply`), yielding both the Lyapunov reverse-mode gradient
   formula and the spectral Hadamard-mask VJP formula `polarBackwardGrad`.

## Main declarations

* Symmetric Lyapunov duality and spectral solver: `frobenius_norm_sq_eq_sum_sq`,
  `frobenius_inner_eq_of_lyapunov_isSymm`, `frobenius_inner_eq_of_lyapunov`, `lyapunovSymmSol`,
  `isSymm_lyapunovSymmSol`, `mul_lyapunovSymmSol_add_of_orthogonal_pos`,
  `lyapunov_eq_iff_eq_lyapunovSymmSol`, `existsUnique_lyapunov_eq_of_orthogonal_pos`,
  `existsUnique_isSymm_lyapunov_eq_of_orthogonal_pos`, `exists_orthogonal_pos_evd_of_posDef`,
  `existsUnique_lyapunov_eq_of_posDef`, `existsUnique_isSymm_lyapunov_eq_of_posDef`,
  `lyapunov_eq_iff_eq_lyapunovSymmSol_of_posDef`, `lyapunovSymmSol_congr_of_orthogonal_pos`,
  `polarBackwardGrad_eq_with_lyapunovSymmSol`, `polarBackwardGrad_congr_evd`.
* Quadratic-form stability, Fréchet calculus recalls, and exact VJP:
  `abs_dotProduct_mulVec_le_frobenius_norm`, `dotProduct_mulVec_ge_of_orthogonal_evd`,
  `posDef_of_frobenius_norm_sub_lt`, `polarSymmDerivCLM`,
  `hasFDerivAt_polarSymmFactor_of_orthogonal_evd`, `hasFDerivAt_loss_of_lyapunov_polar`,
  `existsUnique_lyapunov_and_hasFDerivAt_polar_loss`, `hasFDerivAt_polarBackwardGrad`,
  `hasFDerivAt_local_polar_loss`, `frobenius_inner_polarBackwardGrad_eq`.

## Source correspondence

* Section 5.1 (`text/backward_svd.tex`, `\label{thm:polar_backward}`):
  `hasFDerivAt_polarBackwardGrad`, `frobenius_inner_polarBackwardGrad_eq`.
* Appendix D (`appendix.tex`, `\label{appendix:polar_formuls}`:
  `\label{lem:lyapunov_identity}`, `\label{prop:polar_backward}`,
  `\label{prop:lyapunov_eigendecomp}`, `\label{rem:lyapunov_lazy}`, proof of
  `\label{thm:polar_backward}`):
  `frobenius_inner_eq_of_lyapunov`, `lyapunovSymmSol`,
  `existsUnique_lyapunov_eq_of_orthogonal_pos`,
  `existsUnique_lyapunov_eq_of_posDef`, `lyapunov_eq_iff_eq_lyapunovSymmSol_of_posDef`,
  `lyapunovSymmSol_congr_of_orthogonal_pos`, `polarBackwardGrad_congr_evd`,
  `hasFDerivAt_loss_of_lyapunov_polar`, `existsUnique_lyapunov_and_hasFDerivAt_polar_loss`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Symmetric Lyapunov Inner-Product Identity and Eigendecomposition Solver -/

section SymmetricLyapunov

private theorem real_frobenius_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Frobenius norm squared of a real matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Self-adjointness of the symmetric continuous Lyapunov operator in the real Frobenius inner
product: if `H` is symmetric, `H * Y + Y * H = A`, and `H * X + X * H = B`, then
`⟪A, X⟫_ℝ = ⟪Y, B⟫_ℝ`. -/
theorem frobenius_inner_eq_of_lyapunov_isSymm {n : Type*} [Fintype n]
    {H Y A X B : Matrix n n ℝ} (hH : H.IsSymm)
    (hY : H * Y + Y * H = A) (hX : H * X + X * H = B) :
    ⟪A, X⟫_ℝ = ⟪Y, B⟫_ℝ := by
  rw [← hY, ← hX, real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace,
    transpose_add, transpose_mul, transpose_mul, hH.eq, Matrix.add_mul, trace_add,
    Matrix.mul_add, trace_add, Matrix.mul_assoc Yᵀ H X, Matrix.mul_assoc H Yᵀ X,
    trace_mul_comm H (Yᵀ * X), Matrix.mul_assoc]

/-- Frobenius inner-product identity for coupled Lyapunov equations with a symmetric positive
semidefinite coefficient matrix `H`: if `H.PosSemidef`, `H * Y + Y * H = A`, and
`H * X + X * H = B`, then `⟪A, X⟫_ℝ = ⟪Y, B⟫_ℝ`. -/
theorem frobenius_inner_eq_of_lyapunov {n : Type*} [Fintype n]
    {H Y A X B : Matrix n n ℝ} (hH : H.PosSemidef)
    (hY : H * Y + Y * H = A) (hX : H * X + X * H = B) :
    ⟪A, X⟫_ℝ = ⟪Y, B⟫_ℝ :=
  frobenius_inner_eq_of_lyapunov_isSymm (isHermitian_iff_isSymm.mp hH.isHermitian) hY hX

/-- Spectral Hadamard-mask solver `Q * (polarSumMask σ ⊙ (Qᵀ * C * Q)) * Qᵀ` for the continuous
Lyapunov equation `H * X + X * H = C` associated with `H = Q * diagonal σ * Qᵀ`. -/
noncomputable def lyapunovSymmSol {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Q * (polarSumMask σ ⊙ (Qᵀ * C * Q)) * Qᵀ

/-- Definitional expansion of `lyapunovSymmSol`. -/
theorem lyapunovSymmSol_def {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) (C : Matrix n n ℝ) :
    lyapunovSymmSol Q σ C = Q * (polarSumMask σ ⊙ (Qᵀ * C * Q)) * Qᵀ := rfl

@[simp, grind =]
theorem lyapunovSymmSol_zero {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (σ : n → ℝ) :
    lyapunovSymmSol Q σ 0 = 0 := by simp [lyapunovSymmSol_def]

/-- `lyapunovSymmSol` commutes with matrix transposition in the right-hand side `C`. -/
theorem transpose_lyapunovSymmSol {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) (C : Matrix n n ℝ) :
    (lyapunovSymmSol Q σ C)ᵀ = lyapunovSymmSol Q σ Cᵀ := by
  rw [lyapunovSymmSol_def, lyapunovSymmSol_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_hadamard, (isSymm_polarSumMask σ).eq, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc (Qᵀ) Cᵀ Q]

/-- `lyapunovSymmSol Q σ C` is symmetric whenever `C` is symmetric. -/
theorem isSymm_lyapunovSymmSol {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) {C : Matrix n n ℝ} (hC : C.IsSymm) :
    (lyapunovSymmSol Q σ C).IsSymm := by
  rw [IsSymm, transpose_lyapunovSymmSol, hC.eq]

/-- `lyapunovSymmSol Q σ` is additive in `C`. -/
theorem lyapunovSymmSol_add {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) (C₁ C₂ : Matrix n n ℝ) :
    lyapunovSymmSol Q σ (C₁ + C₂) = lyapunovSymmSol Q σ C₁ + lyapunovSymmSol Q σ C₂ := by
  rw [lyapunovSymmSol_def, lyapunovSymmSol_def, lyapunovSymmSol_def, Matrix.mul_add,
    Matrix.add_mul, hadamard_add, Matrix.mul_add, Matrix.add_mul]

/-- `lyapunovSymmSol Q σ` is `ℝ`-linear in `C`. -/
theorem lyapunovSymmSol_smul {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) (σ : n → ℝ) (c : ℝ) (C : Matrix n n ℝ) :
    lyapunovSymmSol Q σ (c • C) = c • lyapunovSymmSol Q σ C := by
  ext i j; simp only [lyapunovSymmSol_def, Matrix.mul_smul, Matrix.smul_mul, hadamard_smul]

/-- Conjugation identity for the continuous Lyapunov operator when `H = Q * diagonal σ * Qᵀ`
with `Q ∈ orthogonalGroup n ℝ`. -/
theorem conj_lyapunov_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℝ} {σ : n → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hH : H = Q * diagonal σ * Qᵀ) (P : Matrix n n ℝ) :
    H * (Q * P * Qᵀ) + (Q * P * Qᵀ) * H = Q * (diagonal σ * P + P * diagonal σ) * Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hQ
  have hl : H * (Q * P * Qᵀ) = Q * (diagonal σ * P) * Qᵀ := by
    calc H * (Q * P * Qᵀ) = Q * (diagonal σ * (Qᵀ * Q) * P) * Qᵀ := by
            rw [hH]; simp only [Matrix.mul_assoc]
      _ = Q * (diagonal σ * P) * Qᵀ := by rw [hQtQ, Matrix.mul_one]
  have hr : (Q * P * Qᵀ) * H = Q * (P * diagonal σ) * Qᵀ := by
    calc (Q * P * Qᵀ) * H = Q * (P * (Qᵀ * Q) * diagonal σ) * Qᵀ := by
            rw [hH]; simp only [Matrix.mul_assoc]
      _ = Q * (P * diagonal σ) * Qᵀ := by rw [hQtQ, Matrix.mul_one]
  rw [hl, hr, ← Matrix.add_mul, ← Matrix.mul_add]

/-- If `Q ∈ orthogonalGroup n ℝ`, `∀ i, 0 < σ i`, and `H = Q * diagonal σ * Qᵀ`, then
`lyapunovSymmSol Q σ C` solves `H * X + X * H = C` for every `C : Matrix n n ℝ`. -/
theorem mul_lyapunovSymmSol_add_of_orthogonal_pos {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℝ} {σ : n → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 < σ i) (hH : H = Q * diagonal σ * Qᵀ) (C : Matrix n n ℝ) :
    H * lyapunovSymmSol Q σ C + lyapunovSymmSol Q σ C * H = C := by
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hQ
  rw [lyapunovSymmSol_def, conj_lyapunov_orthogonal hQ hH]
  have hmid : diagonal σ * (polarSumMask σ ⊙ (Qᵀ * C * Q)) +
      (polarSumMask σ ⊙ (Qᵀ * C * Q)) * diagonal σ = Qᵀ * C * Q := by
    ext i j
    have hpos : 0 < σ i + σ j := add_pos (hσ i) (hσ j)
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, hadamard_apply,
      polarSumMask_apply, hpos, ↓reduceIte]
    field_simp [hpos.ne']
  rw [hmid]
  calc Q * (Qᵀ * C * Q) * Qᵀ = (Q * Qᵀ) * C * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = C := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]

/-- Under `Q ∈ orthogonalGroup n ℝ`, `∀ i, 0 < σ i`, and `H = Q * diagonal σ * Qᵀ`, a matrix `X`
solves `H * X + X * H = C` if and only if `X = lyapunovSymmSol Q σ C`. -/
theorem lyapunov_eq_iff_eq_lyapunovSymmSol {n : Type*} [Fintype n] [DecidableEq n]
    {H Q X C : Matrix n n ℝ} {σ : n → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 < σ i) (hH : H = Q * diagonal σ * Qᵀ) :
    H * X + X * H = C ↔ X = lyapunovSymmSol Q σ C := by
  refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ mul_lyapunovSymmSol_add_of_orthogonal_pos hQ hσ hH C⟩
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hQ
  set Y : Matrix n n ℝ := Qᵀ * X * Q
  have hX_rec : X = Q * Y * Qᵀ := by
    calc X = (Q * Qᵀ) * X * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * Y * Qᵀ := by simp only [Y, Matrix.mul_assoc]
  have hY_eq : diagonal σ * Y + Y * diagonal σ = Qᵀ * C * Q := by
    have hconj : Qᵀ * (H * X + X * H) * Q = Qᵀ * C * Q := by rw [hX]
    rw [hX_rec, conj_lyapunov_orthogonal hQ hH Y] at hconj
    calc diagonal σ * Y + Y * diagonal σ
        = (Qᵀ * Q) * (diagonal σ * Y + Y * diagonal σ) * (Qᵀ * Q) := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Q * (diagonal σ * Y + Y * diagonal σ) * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * C * Q := hconj
  rw [hX_rec, lyapunovSymmSol_def]; congr 2; ext i j
  have hij := congr_fun (congr_fun hY_eq i) j
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal] at hij
  have hpos : 0 < σ i + σ j := add_pos (hσ i) (hσ j)
  simp only [hadamard_apply, polarSumMask_apply, hpos, ↓reduceIte]
  calc Y i j = (σ i + σ j)⁻¹ * ((σ i + σ j) * Y i j) := by field_simp [hpos.ne']
    _ = (σ i + σ j)⁻¹ * (Qᵀ * C * Q) i j := by congr 1; linarith

/-- Existence and uniqueness of the solution `X = lyapunovSymmSol Q σ C` to `H * X + X * H = C`
given an orthogonal positive-definite eigendecomposition `H = Q * diagonal σ * Qᵀ`. -/
theorem existsUnique_lyapunov_eq_of_orthogonal_pos {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℝ} {σ : n → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 < σ i) (hH : H = Q * diagonal σ * Qᵀ) (C : Matrix n n ℝ) :
    ∃! X : Matrix n n ℝ, H * X + X * H = C :=
  ⟨lyapunovSymmSol Q σ C, mul_lyapunovSymmSol_add_of_orthogonal_pos hQ hσ hH C,
    fun _ hX ↦ (lyapunov_eq_iff_eq_lyapunovSymmSol hQ hσ hH).mp hX⟩

/-- Existence and uniqueness of a symmetric solution to `H * X + X * H = C` when `C` is symmetric
and `H = Q * diagonal σ * Qᵀ` has `Q ∈ orthogonalGroup n ℝ` and `∀ i, 0 < σ i`. -/
theorem existsUnique_isSymm_lyapunov_eq_of_orthogonal_pos {n : Type*} [Fintype n] [DecidableEq n]
    {H Q C : Matrix n n ℝ} {σ : n → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 < σ i) (hH : H = Q * diagonal σ * Qᵀ) (hC : C.IsSymm) :
    ∃! X : Matrix n n ℝ, X.IsSymm ∧ H * X + X * H = C :=
  ⟨lyapunovSymmSol Q σ C,
    ⟨isSymm_lyapunovSymmSol Q σ hC, mul_lyapunovSymmSol_add_of_orthogonal_pos hQ hσ hH C⟩,
    fun _ hX ↦ (lyapunov_eq_iff_eq_lyapunovSymmSol hQ hσ hH).mp hX.2⟩

/-- Extraction of an orthogonal positive-eigenvalue eigendecomposition `H = Q * diagonal σ * Qᵀ`
for any real symmetric positive-definite matrix `H` (`H.PosDef`). -/
theorem exists_orthogonal_pos_evd_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.PosDef) :
    ∃ (Q : Matrix n n ℝ) (σ : n → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧ (∀ i, 0 < σ i) ∧ H = Q * diagonal σ * Qᵀ := by
  have hHh : H.IsHermitian := hH.isHermitian
  let Q : Matrix n n ℝ := (hHh.eigenvectorUnitary : Matrix n n ℝ)
  refine ⟨Q, hHh.eigenvalues, ?_, hH.eigenvalues_pos, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    simpa only [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hHh.eigenvectorUnitary.property
  · simpa only [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using hHh.spectral_theorem

/-- For any positive-definite real matrix `H` (`H.PosDef`) and any right-hand side `C`, there
exists a unique matrix `X` solving `H * X + X * H = C`. -/
theorem existsUnique_lyapunov_eq_of_posDef {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosDef) (C : Matrix n n ℝ) :
    ∃! X : Matrix n n ℝ, H * X + X * H = C :=
  hH.existsUnique_lyapunov C

/-- For any positive-definite real matrix `H` (`H.PosDef`) and symmetric `C`, there exists a
unique matrix `X` solving `H * X + X * H = C`, and that unique solution is symmetric. -/
theorem existsUnique_isSymm_lyapunov_eq_of_posDef {n : Type*} [Fintype n]
    {H C : Matrix n n ℝ} (hH : H.PosDef) (hC : C.IsSymm) :
    ∃! X : Matrix n n ℝ, X.IsSymm ∧ H * X + X * H = C :=
  hH.existsUnique_isSymm_lyapunov hC

/-- Solving the symmetric Lyapunov equation via orthogonal eigendecomposition
(`\label{prop:lyapunov_eigendecomp}`): if `H.PosDef` and `H = Q * diagonal σ * Qᵀ` with
`Q ∈ orthogonalGroup n ℝ`, then `∀ i, 0 < σ i` and
`H * X + X * H = C ↔ X = lyapunovSymmSol Q σ C`. -/
theorem lyapunov_eq_iff_eq_lyapunovSymmSol_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H Q X C : Matrix n n ℝ} {σ : n → ℝ} (hH_pd : H.PosDef)
    (hQ : Q ∈ orthogonalGroup n ℝ) (hH : H = Q * diagonal σ * Qᵀ) :
    (∀ i, 0 < σ i) ∧ (H * X + X * H = C ↔ X = lyapunovSymmSol Q σ C) := by
  have hσ : ∀ i, 0 < σ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hQ).mp (hH ▸ hH_pd))
  exact ⟨hσ, lyapunov_eq_iff_eq_lyapunovSymmSol hQ hσ hH⟩

/-- Eigenbasis invariance of `lyapunovSymmSol`: if `(Q₁, σ₁)` and `(Q₂, σ₂)` are two
orthogonal eigendecompositions with strictly positive eigenvalues representing the same matrix,
then `lyapunovSymmSol Q₁ σ₁ C = lyapunovSymmSol Q₂ σ₂ C` for every `C`. -/
theorem lyapunovSymmSol_congr_of_orthogonal_pos {n : Type*} [Fintype n] [DecidableEq n]
    {Q₁ Q₂ : Matrix n n ℝ} {σ₁ σ₂ : n → ℝ}
    (hQ₁ : Q₁ ∈ orthogonalGroup n ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup n ℝ)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ i, 0 < σ₂ i)
    (hEq : Q₁ * diagonal σ₁ * Q₁ᵀ = Q₂ * diagonal σ₂ * Q₂ᵀ) (C : Matrix n n ℝ) :
    lyapunovSymmSol Q₁ σ₁ C = lyapunovSymmSol Q₂ σ₂ C := by
  have hsol₁ := mul_lyapunovSymmSol_add_of_orthogonal_pos hQ₁ hσ₁ rfl C
  rw [hEq] at hsol₁
  exact (lyapunov_eq_iff_eq_lyapunovSymmSol hQ₂ hσ₂ rfl).mp hsol₁

/-- `polarBackwardGrad` expressed directly in terms of `lyapunovSymmSol`. -/
theorem polarBackwardGrad_eq_with_lyapunovSymmSol {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M W : Matrix m n ℝ) (H V : Matrix n n ℝ) (σ : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    polarBackwardGrad M W H V σ Wbar Hbar =
      Wbar * H⁻¹ +
        (2 : ℝ) • (M * lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹))) := by
  rw [polarBackwardGrad_def, lyapunovSymmSol_def]

/-- Eigenbasis invariance of `polarBackwardGrad`: whenever `H.PosDef`, the polar backward
gradient is independent of the choice of orthogonal eigendecomposition `H = V * diagonal σ * Vᵀ`.
-/
theorem polarBackwardGrad_congr_evd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M W : Matrix m n ℝ) {H V₁ V₂ : Matrix n n ℝ} {σ₁ σ₂ : n → ℝ}
    (hH : H.PosDef) (hV₁ : V₁ ∈ orthogonalGroup n ℝ) (hV₂ : V₂ ∈ orthogonalGroup n ℝ)
    (hEVD₁ : H = V₁ * diagonal σ₁ * V₁ᵀ) (hEVD₂ : H = V₂ * diagonal σ₂ * V₂ᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    polarBackwardGrad M W H V₁ σ₁ Wbar Hbar = polarBackwardGrad M W H V₂ σ₂ Wbar Hbar := by
  have hσ₁ : ∀ i, 0 < σ₁ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV₁).mp (hEVD₁ ▸ hH))
  have hσ₂ : ∀ i, 0 < σ₂ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV₂).mp (hEVD₂ ▸ hH))
  rw [polarBackwardGrad_eq_with_lyapunovSymmSol, polarBackwardGrad_eq_with_lyapunovSymmSol,
    lyapunovSymmSol_congr_of_orthogonal_pos hV₁ hV₂ hσ₁ hσ₂ (hEVD₁.symm.trans hEVD₂)]

end SymmetricLyapunov

/-! ### 2. Fréchet Differentiability of Canonical Polar Factors and Exact Reverse-Mode VJP -/

section PolarFrechetCalculus

/-- Quadratic form bound `|x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * (x ⬝ᵥ x)` in the Frobenius norm. -/
theorem abs_dotProduct_mulVec_le_frobenius_norm {n : Type*} [Fintype n]
    (E : Matrix n n ℝ) (x : n → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * (x ⬝ᵥ x) := by
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hxx_sq : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
  have hEx_le : (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ ‖E‖ ^ 2 * (x ⬝ᵥ x) := by
    rw [frobenius_norm_sq_eq_sum_sq, hxx_sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [dotProduct, mulVec, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) x
  have hcs : (x ⬝ᵥ (E *ᵥ x)) ^ 2 ≤ (‖E‖ * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (E *ᵥ x)) ^ 2
        ≤ (∑ i, (x i) ^ 2) * (∑ i, ((E *ᵥ x) i) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (E *ᵥ x)
      _ = (x ⬝ᵥ x) * ((E *ᵥ x) ⬝ᵥ (E *ᵥ x)) := by
          rw [← hxx_sq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq ((E *ᵥ x) i)
      _ ≤ (x ⬝ᵥ x) * (‖E‖ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hEx_le hxx_nonneg
      _ = (‖E‖ * (x ⬝ᵥ x)) ^ 2 := by ring
  exact (sq_le_sq.mp hcs).trans_eq (abs_of_nonneg (mul_nonneg (norm_nonneg E) hxx_nonneg))

/-- Lower quadratic form bound `δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x)` for an orthogonal eigendecomposition
`H = Q * diagonal σ * Qᵀ` whose eigenvalues satisfy `∀ i, δ ≤ σ i`. -/
theorem dotProduct_mulVec_ge_of_orthogonal_evd {n : Type*} [Fintype n] [DecidableEq n]
    {H Q : Matrix n n ℝ} {σ : n → ℝ} {δ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hH : H = Q * diagonal σ * Qᵀ)
    (hδ : ∀ i, δ ≤ σ i) (x : n → ℝ) : δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hQ
  let y : n → ℝ := Qᵀ *ᵥ x
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (x ᵥ* Q) ⬝ᵥ y := by rw [← mulVec_transpose]
      _ = x ⬝ᵥ (Q *ᵥ y) := (dotProduct_mulVec x Q y).symm
      _ = x ⬝ᵥ ((Q * Qᵀ) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hQQt, one_mulVec]
  have hHx : x ⬝ᵥ (H *ᵥ x) = ∑ i, σ i * (y i) ^ 2 := by
    have hH_mul : H *ᵥ x = Q *ᵥ (diagonal σ *ᵥ y) := by
      rw [hH, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hH_mul, dotProduct_mulVec, ← mulVec_transpose]
    change y ⬝ᵥ (diagonal σ *ᵥ y) = _
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hHx, ← hyy]
  calc δ * (y ⬝ᵥ y) = ∑ i, δ * (y i) ^ 2 := by
          change δ * ∑ i, y i * y i = _; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, σ i * (y i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg (y i))

/-- Frobenius-ball positive-definiteness stability: a symmetric matrix `S` within Frobenius distance
`< δ` of `H = Q * diagonal σ * Qᵀ` (with `∀ i, δ ≤ σ i`) is positive definite (`S.PosDef`). -/
theorem posDef_of_frobenius_norm_sub_lt {n : Type*} [Fintype n] [DecidableEq n]
    {H Q S : Matrix n n ℝ} {σ : n → ℝ} {δ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hH : H = Q * diagonal σ * Qᵀ)
    (hδ : ∀ i, δ ≤ σ i) (hS_symm : S.IsSymm) (hdist : ‖S - H‖ < δ) : S.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hS_symm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hxx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hH_lb := dotProduct_mulVec_ge_of_orthogonal_evd hQ hH hδ x
  have hdiff_ub := (neg_abs_le (x ⬝ᵥ ((S - H) *ᵥ x))).trans'
    (neg_le_neg (abs_dotProduct_mulVec_le_frobenius_norm (S - H) x))
  have hsplit : x ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + x ⬝ᵥ ((S - H) *ᵥ x) := by
    rw [← dotProduct_add, ← add_mulVec, add_sub_cancel]
  have hgap : 0 < (δ - ‖S - H‖) * (x ⬝ᵥ x) := mul_pos (sub_pos.mpr hdist) hxx_pos
  nlinarith

/-- Forward Fréchet derivative operator `dM ↦ lyapunovSymmSol Q σ (dMᵀ * M₀ + M₀ᵀ * dM)` of
`polarSymmFactor` at `M₀` with respect to an eigendecomposition `(Q, σ)`. -/
noncomputable def polarSymmDerivCLM {m n : Type*} [Fintype m] [Fintype n]
    (M₀ : Matrix m n ℝ) (Q : Matrix n n ℝ) (σ : n → ℝ) :
    Matrix m n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    ({ toFun := fun dM ↦ lyapunovSymmSol Q σ (dMᵀ * M₀ + M₀ᵀ * dM)
       map_add' := fun dM₁ dM₂ ↦ by
         have h : (dM₁ + dM₂)ᵀ * M₀ + M₀ᵀ * (dM₁ + dM₂) =
             (dM₁ᵀ * M₀ + M₀ᵀ * dM₁) + (dM₂ᵀ * M₀ + M₀ᵀ * dM₂) := by
           rw [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
         rw [h, lyapunovSymmSol_add]
       map_smul' := fun c dM ↦ by
         have h : (c • dM)ᵀ * M₀ + M₀ᵀ * (c • dM) = c • (dMᵀ * M₀ + M₀ᵀ * dM) := by
           rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
         rw [RingHom.id_apply, h, lyapunovSymmSol_smul] } : Matrix m n ℝ →ₗ[ℝ] Matrix n n ℝ)

/-- Definitional expansion of `polarSymmDerivCLM`. -/
theorem polarSymmDerivCLM_def {m n : Type*} [Fintype m] [Fintype n]
    (M₀ : Matrix m n ℝ) (Q : Matrix n n ℝ) (σ : n → ℝ) :
    (polarSymmDerivCLM M₀ Q σ : Matrix m n ℝ → Matrix n n ℝ) =
      fun dM ↦ lyapunovSymmSol Q σ (dMᵀ * M₀ + M₀ᵀ * dM) := rfl

@[simp, grind =]
theorem polarSymmDerivCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (M₀ : Matrix m n ℝ) (Q : Matrix n n ℝ) (σ : n → ℝ) (dM : Matrix m n ℝ) :
    polarSymmDerivCLM M₀ Q σ dM = lyapunovSymmSol Q σ (dMᵀ * M₀ + M₀ᵀ * dM) := rfl

/-- Given an orthogonal eigendecomposition `polarSymmFactor M₀ = Q * diagonal σ * Qᵀ` at a
full-column-rank matrix `M₀`, the Fréchet derivative of `polarSymmFactor` at `M₀` is
`polarSymmDerivCLM M₀ Q σ`. -/
theorem hasFDerivAt_polarSymmFactor_of_orthogonal_evd {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M₀ : Matrix m n ℝ} {Q : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M₀.rank = Fintype.card n) (hQ : Q ∈ orthogonalGroup n ℝ)
    (hEVD : polarSymmFactor M₀ = Q * diagonal σ * Qᵀ) :
    HasFDerivAt polarSymmFactor (polarSymmDerivCLM M₀ Q σ) M₀ := by
  have hH₀_pd : (polarSymmFactor M₀).PosDef :=
    (posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank
  have hσ : ∀ i, 0 < σ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hQ).mp (hEVD ▸ hH₀_pd))
  refine (differentiableAt_polarSymmFactor hrank).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun dM ↦ ?_)
  rw [polarSymmDerivCLM_apply]
  exact (lyapunov_eq_iff_eq_lyapunovSymmSol hQ hσ hEVD).mp
    (lyapunov_fderiv_polarSymmFactor hrank dM)

private theorem eventually_rank_eq_card_of_rank_eq_card {m n : Type*} [Finite m] [Fintype n]
    {M₀ : Matrix m n ℝ} (hrank : M₀.rank = Fintype.card n) :
    ∀ᶠ M in 𝓝 M₀, M.rank = Fintype.card n := by
  have := Fintype.ofFinite m
  classical
  by_cases hne : Nonempty n
  · obtain ⟨Q, σ, hQ, hσ, hEVD⟩ :=
      exists_orthogonal_pos_evd_of_posDef ((posDef_polarSymmFactor_iff_rank_eq_card M₀).mpr hrank)
    have hδ : 0 < Finset.univ.inf' Finset.univ_nonempty σ :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ i
    filter_upwards [(contDiffAt_polarSymmFactor hrank).continuousAt.eventually
      (Metric.ball_mem_nhds _ hδ)] with M hM
    exact (posDef_polarSymmFactor_iff_rank_eq_card M).mp (posDef_of_frobenius_norm_sub_lt hQ hEVD
      (fun i ↦ Finset.inf'_le σ (Finset.mem_univ i)) (isSymm_polarSymmFactor M)
      (dist_eq_norm (polarSymmFactor M) (polarSymmFactor M₀) ▸ Metric.mem_ball.mp hM))
  · rw [not_nonempty_iff] at hne
    exact Eventually.of_forall fun M ↦ (posDef_polarSymmFactor_iff_rank_eq_card M).mp
      (posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr (isSymm_polarSymmFactor M),
        fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩)

private theorem frobenius_inner_polar_vjp_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M W Wbar dM : Matrix m n ℝ} {H Hbar dH X : Matrix n n ℝ}
    (hpol : IsRightPolarDecomp M W H) (hdH_symm : dH.IsSymm)
    (hdH_lyap : H * dH + dH * H = dMᵀ * M + Mᵀ * dM) (hX_symm : X.IsSymm)
    (hX_lyap : H * X + X * H = symmPart (Hbar - Wᵀ * Wbar * H⁻¹)) :
    ⟪Wbar, (dM - W * dH) * H⁻¹⟫_ℝ + ⟪Hbar, dH⟫_ℝ =
      ⟪Wbar * H⁻¹ + (2 : ℝ) • (M * X), dM⟫_ℝ := by
  have hHinv_tr : (H⁻¹)ᵀ = H⁻¹ := by rw [transpose_nonsing_inv, hpol.isSymm.eq]
  have h1 : ⟪Wbar, (dM - W * dH) * H⁻¹⟫_ℝ = ⟪Wbar * H⁻¹, dM - W * dH⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, hHinv_tr,
      ← Matrix.mul_assoc (Wbarᵀ) (dM - W * dH) H⁻¹, trace_mul_comm (Wbarᵀ * (dM - W * dH)) H⁻¹,
      Matrix.mul_assoc]
  have h2 : ⟪Wbar * H⁻¹, W * dH⟫_ℝ = ⟪Wᵀ * Wbar * H⁻¹, dH⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul Wbar H⁻¹,
      transpose_mul (Wᵀ * Wbar) H⁻¹, hHinv_tr, transpose_mul Wᵀ Wbar, transpose_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hopen : ⟪Wbar, (dM - W * dH) * H⁻¹⟫_ℝ + ⟪Hbar, dH⟫_ℝ =
      ⟪Wbar * H⁻¹, dM⟫_ℝ + ⟪Hbar - Wᵀ * Wbar * H⁻¹, dH⟫_ℝ := by
    rw [h1, inner_sub_right, h2, inner_sub_left]; ring
  have hduality : ⟪Hbar - Wᵀ * Wbar * H⁻¹, dH⟫_ℝ = ⟪X, dMᵀ * M + Mᵀ * dM⟫_ℝ := by
    rw [frobenius_inner_symmPart_right _ hdH_symm]
    exact frobenius_inner_eq_of_lyapunov hpol.posSemidef hX_lyap hdH_lyap
  have hMX_right : ⟪X, Mᵀ * dM⟫_ℝ = ⟪M * X, dM⟫_ℝ := by
    rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, transpose_mul, hX_symm.eq,
      Matrix.mul_assoc]
  have hMX_left : ⟪X, dMᵀ * M⟫_ℝ = ⟪M * X, dM⟫_ℝ := by
    have htr : ⟪X, dMᵀ * M⟫_ℝ = ⟪Xᵀ, (dMᵀ * M)ᵀ⟫_ℝ := by
      rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [htr, hX_symm.eq, transpose_mul, transpose_transpose, hMX_right]
  rw [hopen, hduality, inner_add_right, hMX_left, hMX_right, inner_add_left,
    frobenius_inner_smul_left, RCLike.conj_to_real]
  ring

/-- Reverse-mode Fréchet derivative of a composite scalar loss
`M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M')` at a full-column-rank matrix `M = W * H` in
terms of the Lyapunov solution `X` satisfying `H * X + X * H = symmPart (Hbar - Wᵀ * Wbar * H⁻¹)`.
-/
theorem hasFDerivAt_loss_of_lyapunov_polar {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Wbar : Matrix m n ℝ} {H Hbar X : Matrix n n ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    {ℓ : Matrix m n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Wbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Hbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (W, H))
    (hX : H * X + X * H = symmPart (Hbar - Wᵀ * Wbar * H⁻¹)) :
    HasFDerivAt (fun M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M'))
      (frobeniusGradCLM (Wbar * H⁻¹ + (2 : ℝ) • (M * X))) M := by
  have hH_eq : H = polarSymmFactor M := hpol.eq_polarSymmFactor
  have hW_eq : W = stiefelPolarFactor M :=
    (hpol.eq_mul_polarSymmFactor_inv hrank).trans
      (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank).symm
  have hH_pd : H.PosDef := hH_eq ▸ (posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank
  have hX_symm : X.IsSymm := by
    have hX_T : H * Xᵀ + Xᵀ * H = symmPart (Hbar - Wᵀ * Wbar * H⁻¹) := by
      simpa only [transpose_add, transpose_mul, hpol.isSymm.eq,
        (isSymm_symmPart (Hbar - Wᵀ * Wbar * H⁻¹)).eq, add_comm] using congrArg transpose hX
    obtain ⟨_, _, huniq⟩ := existsUnique_lyapunov_eq_of_posDef hH_pd
      (symmPart (Hbar - Wᵀ * Wbar * H⁻¹))
    exact (huniq Xᵀ hX_T).trans (huniq X hX).symm
  have hpt : (stiefelPolarFactor M, polarSymmFactor M) = (W, H) := Prod.ext hW_eq.symm hH_eq.symm
  have hcomp := (hpt ▸ hℓ).comp M
    ((differentiableAt_stiefelPolarFactor hrank).hasFDerivAt.prodMk
      (differentiableAt_polarSymmFactor hrank).hasFDerivAt)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dM ↦ ?_)
  change frobeniusGradCLM Wbar (fderiv ℝ stiefelPolarFactor M dM) +
    frobeniusGradCLM Hbar (fderiv ℝ polarSymmFactor M dM) =
    frobeniusGradCLM (Wbar * H⁻¹ + (2 : ℝ) • (M * X)) dM
  rw [frobeniusGradCLM_apply, frobeniusGradCLM_apply, frobeniusGradCLM_apply,
    fderiv_stiefelPolarFactor_apply hrank dM, ← hW_eq, ← hH_eq]
  exact frobenius_inner_polar_vjp_identity hpol (isSymm_fderiv_polarSymmFactor hrank dM)
    (hH_eq ▸ lyapunov_fderiv_polarSymmFactor hrank dM) hX_symm hX

/-- Existence, uniqueness, symmetry, and reverse-mode Fréchet derivative for differentiating a
scalar loss `ℓ (W, H)` through the canonical right polar decomposition at a full-column-rank
matrix `M`. -/
theorem existsUnique_lyapunov_and_hasFDerivAt_polar_loss
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Wbar : Matrix m n ℝ} {H Hbar : Matrix n n ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    {ℓ : Matrix m n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Wbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Hbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (W, H)) :
    ∃! X : Matrix n n ℝ,
      X.IsSymm ∧
      H * X + X * H = symmPart (Hbar - Wᵀ * Wbar * H⁻¹) ∧
      HasFDerivAt (fun M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M'))
        (frobeniusGradCLM (Wbar * H⁻¹ + (2 : ℝ) • (M * X))) M := by
  have hH_pd : H.PosDef :=
    hpol.eq_polarSymmFactor ▸ (posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank
  obtain ⟨X, ⟨hXs, hXl⟩, huniq⟩ := existsUnique_isSymm_lyapunov_eq_of_posDef hH_pd
    (isSymm_symmPart (Hbar - Wᵀ * Wbar * H⁻¹))
  exact ⟨X, ⟨hXs, hXl, hasFDerivAt_loss_of_lyapunov_polar hrank hpol hℓ hXl⟩,
    fun Y hY ↦ huniq Y ⟨hY.1, hY.2.1⟩⟩

/-- Closed-form reverse-mode Fréchet derivative of `M' ↦ ℓ (stiefelPolarFactor M',
polarSymmFactor M')` at any full-column-rank matrix `M` with right polar decomposition `M = W * H`
and orthogonal eigendecomposition `H = V * diagonal σ * Vᵀ`: the Frobenius gradient equals
`polarBackwardGrad M W H V σ Wbar Hbar`. -/
theorem hasFDerivAt_polarBackwardGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Wbar : Matrix m n ℝ} {H V Hbar : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    {ℓ : Matrix m n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Wbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Hbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (W, H)) :
    HasFDerivAt (fun M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M'))
      (frobeniusGradCLM (polarBackwardGrad M W H V σ Wbar Hbar)) M := by
  have hH_pd : H.PosDef :=
    hpol.eq_polarSymmFactor ▸ (posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank
  have hσ : ∀ i, 0 < σ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV).mp (hH ▸ hH_pd))
  rw [polarBackwardGrad_eq_with_lyapunovSymmSol]
  exact hasFDerivAt_loss_of_lyapunov_polar hrank hpol hℓ
    (mul_lyapunovSymmSol_add_of_orthogonal_pos hV hσ hH _)

/-- Any local right polar decomposition maps `(W_loc, H_loc)` satisfying
`∀ᶠ M' in 𝓝 M, IsRightPolarDecomp M' (W_loc M') (H_loc M')` near a full-column-rank matrix `M`
automatically coincide locally with `(stiefelPolarFactor, polarSymmFactor)`, are $C^\infty$-smooth
at `M`, and give the composite loss `M' ↦ ℓ (W_loc M', H_loc M')` the Fréchet derivative
`frobeniusGradCLM (polarBackwardGrad M (W_loc M) (H_loc M) V σ Wbar Hbar)`. -/
theorem hasFDerivAt_local_polar_loss {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M Wbar : Matrix m n ℝ} {V Hbar : Matrix n n ℝ} {σ : n → ℝ}
    {W_loc : Matrix m n ℝ → Matrix m n ℝ} {H_loc : Matrix m n ℝ → Matrix n n ℝ}
    (hrank : M.rank = Fintype.card n)
    (hpol_loc : ∀ᶠ M' in 𝓝 M, IsRightPolarDecomp M' (W_loc M') (H_loc M'))
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H_loc M = V * diagonal σ * Vᵀ)
    {ℓ : Matrix m n ℝ × Matrix n n ℝ → ℝ}
    (hℓ : HasFDerivAt ℓ
      ((frobeniusGradCLM Wbar).comp (ContinuousLinearMap.fst ℝ _ _) +
        (frobeniusGradCLM Hbar).comp (ContinuousLinearMap.snd ℝ _ _))
      (W_loc M, H_loc M)) :
    ContDiffAt ℝ ⊤ W_loc M ∧ ContDiffAt ℝ ⊤ H_loc M ∧
      HasFDerivAt (fun M' ↦ ℓ (W_loc M', H_loc M'))
        (frobeniusGradCLM (polarBackwardGrad M (W_loc M) (H_loc M) V σ Wbar Hbar)) M := by
  have hev_WH : ∀ᶠ M' in 𝓝 M,
      W_loc M' = stiefelPolarFactor M' ∧ H_loc M' = polarSymmFactor M' := by
    filter_upwards [eventually_rank_eq_card_of_rank_eq_card hrank, hpol_loc] with M' hrank' hpol'
    exact ⟨(hpol'.eq_mul_polarSymmFactor_inv hrank').trans
      (stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank').symm, hpol'.eq_polarSymmFactor⟩
  have hev_W : W_loc =ᶠ[𝓝 M] stiefelPolarFactor := hev_WH.mono fun _ h ↦ h.1
  have hev_H : H_loc =ᶠ[𝓝 M] polarSymmFactor := hev_WH.mono fun _ h ↦ h.2
  have hev_loss : (fun M' ↦ ℓ (W_loc M', H_loc M')) =ᶠ[𝓝 M]
      (fun M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M')) :=
    hev_WH.mono fun M' ⟨hW', hH'⟩ ↦ by dsimp only; rw [hW', hH']
  exact ⟨(contDiffAt_stiefelPolarFactor hrank).congr_of_eventuallyEq hev_W,
    (contDiffAt_polarSymmFactor hrank).congr_of_eventuallyEq hev_H,
    (hasFDerivAt_polarBackwardGrad hrank hpol_loc.self_of_nhds hV hH hℓ).congr_of_eventuallyEq
      hev_loss⟩

/-- Algebraic reverse-mode VJP pairing identity: for any full-column-rank `M` with
`IsRightPolarDecomp M W H`, orthogonal eigendecomposition `H = V * diagonal σ * Vᵀ`, and
first-order polar variations `(dM, dW, dH)` satisfying `dM = dW * H + W * dH`, `dH.IsSymm`, and
`H * dH + dH * H = dMᵀ * M + Mᵀ * dM`, one has
`⟪Wbar, dW⟫_ℝ + ⟪Hbar, dH⟫_ℝ = ⟪polarBackwardGrad M W H V σ Wbar Hbar, dM⟫_ℝ`. -/
theorem frobenius_inner_polarBackwardGrad_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Wbar dM dW : Matrix m n ℝ} {H V Hbar dH : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (hdM : dM = dW * H + W * dH) (hdH_symm : dH.IsSymm)
    (hdH_lyap : H * dH + dH * H = dMᵀ * M + Mᵀ * dM) :
    ⟪Wbar, dW⟫_ℝ + ⟪Hbar, dH⟫_ℝ = ⟪polarBackwardGrad M W H V σ Wbar Hbar, dM⟫_ℝ := by
  have hH_pd : H.PosDef :=
    hpol.eq_polarSymmFactor ▸ (posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH_pd.isUnit
  have hdW_eq : dW = (dM - W * dH) * H⁻¹ := by
    calc dW = dW * (H * H⁻¹) := by rw [H.mul_nonsing_inv hdet, Matrix.mul_one]
      _ = (dW * H) * H⁻¹ := by rw [Matrix.mul_assoc]
      _ = (dM - W * dH) * H⁻¹ := by rw [eq_sub_of_add_eq hdM.symm]
  have hσ : ∀ i, 0 < σ i :=
    posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV).mp (hH ▸ hH_pd))
  rw [hdW_eq, polarBackwardGrad_eq_with_lyapunovSymmSol]
  exact frobenius_inner_polar_vjp_identity hpol hdH_symm hdH_lyap
    (isSymm_lyapunovSymmSol V σ (isSymm_symmPart _))
    (mul_lyapunovSymmSol_add_of_orthogonal_pos hV hσ hH _)

end PolarFrechetCalculus

end Papers.arxiv_2609_32505
