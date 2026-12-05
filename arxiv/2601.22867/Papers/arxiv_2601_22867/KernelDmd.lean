module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Oehme, "Randomized Methods for
   Kernelized DMD", arXiv:2601.22867, https://arxiv.org/abs/2601.22867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22867.DmdFoundations

/-!
# Kernelized Dynamic Mode Decomposition (KDMD), Eigenpair Equivalence, and Residuals

This module formalizes Section 2.3 of Peter Oehme, *Randomized Methods for Kernelized DMD*
(`arXiv:2601.22867`, `paper.tex`, lines 90–140), covering truncated Hermitian PSD eigendecomposition
`G = U * Σ^2 * Uᴴ`, purely kernel-level Algorithm 1 identities, the KDMD reduced operator `\hat{K}`,
Williams–Rowley–Kevrekidis Proposition 1 relating right and left eigenpairs of `\hat{K}` and the
EDMD operator `K`, the KDMD data-driven residual, Algorithm 1, and an unconditional joint
non-vacuity witness.

## Main declarations

- `Papers.arxiv_2601_22867.exists_psd_spectral_truncation`: constructive rank-`R ≤ M` Hermitian
  PSD spectral factorization `G = U * Σ^2 * Uᴴ` with orthonormal columns `U` and positive
  diagonal `Σ`.
- `Papers.arxiv_2601_22867.mul_conjTranspose_mul_gram_eq`,
  `Papers.arxiv_2601_22867.gram_mul_left_mul_pinv`,
  `Papers.arxiv_2601_22867.kdmdEigenfunctionVec_eq_gram_mulVec`,
  `Papers.arxiv_2601_22867.kdmdEigenfunction_col_eq_kdmdEigenfunctionVec`: purely kernel-level
  Algorithm 1 spectral identities expressing `Φ(X)` directly via `G * U * Σ⁺ * V`.
- `Papers.arxiv_2601_22867.kdmdOperator`, `Papers.arxiv_2601_22867.kdmdMode`,
  `Papers.arxiv_2601_22867.kdmdEigenfunction`, `Papers.arxiv_2601_22867.kdmdEigenfunctionVec`:
  reduced KDMD operator `\hat{K} = Σ⁺ * Uᴴ * A * U * Σ⁺`, DMD modes, and Koopman eigenfunctions.
- `Papers.arxiv_2601_22867.williams2015_prop1_right`,
  `Papers.arxiv_2601_22867.williams2015_prop1_right_surj`,
  `Papers.arxiv_2601_22867.williams2015_prop1_left_of_edmd`,
  `Papers.arxiv_2601_22867.williams2015_prop1_left_iff`: Williams–Rowley–Kevrekidis (2015)
  Proposition 1 connecting right and left eigenpairs of `\hat{K}` and `K`.
- `Papers.arxiv_2601_22867.kdmdResidual`,
  `Papers.arxiv_2601_22867.kdmdResidual_eq_norm_PsiX_mul`,
  `Papers.arxiv_2601_22867.kdmdResidual_eq_zero_of_edmd_leftEig_of_isThinSVD`,
  `Papers.arxiv_2601_22867.kdmdResidual_eq_zero_of_edmd_leftEig`: KDMD data-driven residual
  `r(i) = ‖Aᴴ * U * Σ⁺ *ᵥ w_i - star λ_i • (Gᴴ * U * Σ⁺ *ᵥ w_i)‖₂` and its derivation from
  `Ψ_X *ᵥ (Kᴴ *ᵥ \hat{w}_i - star λ_i • \hat{w}_i)`.
- `Papers.arxiv_2601_22867.buildKdmdOutput`,
  `Papers.arxiv_2601_22867.buildKdmdOutput_modes_col`,
  `Papers.arxiv_2601_22867.buildKdmdOutput_eigenfunctions_col`,
  `Papers.arxiv_2601_22867.buildKdmdOutput_eigenfunctions_eq_gram_mul`: Algorithm 1 (`KDMD`)
  constructor and consistency theorems.
- `Papers.arxiv_2601_22867.nonvacuity_kdmd_edmd_witness`: unconditional joint non-vacuity
  witness on `N = 2, M = 2, L = 3, R = 2`.

## Source correspondence

- `paper.tex`, Section 2.3 (`KDMD`, lines 90–140):
  - Kernel and Gramians `G = k(X, X) = Ψ_X Ψ_X^*`, `A = k(X, Y) = Ψ_Y Ψ_X^*`:
    `featureKernel`, `gramMatrix`, `crossGramMatrix`, `gramMatrix_featureKernel_eq`,
    `crossGramMatrix_featureKernel_eq`, `gramMatrix_featureKernel_posSemidef` (imported from
    `Defs.lean` via `DmdFoundations.lean`).
  - Truncated eigendecomposition `G = U Σ^2 U^*` (`paper.tex:96, 129–130`):
    `exists_psd_spectral_truncation`.
  - Eq. `\label{eq:kdmd-K}`: `kdmdOperator`, `kdmdOperator_eq_of_svd`.
  - Modes and eigenfunctions (`paper.tex:101–105`): `kdmdMode`, `kdmdEigenfunction`,
    `kdmdEigenfunctionVec`, `kdmdEigenfunctionVec_eq_gram_mulVec`,
    `kdmdEigenfunction_col_eq_kdmdEigenfunctionVec`, `kdmdEigenfunction_eq_edmd`,
    `kdmdEigenfunctionVec_eq_edmd`.
  - Lemma (`\cite[Prop.~1]{Williams2015}`, `paper.tex:107–109`): `williams2015_prop1_right`,
    `williams2015_prop1_right_surj`, `williams2015_prop1_left_of_edmd`,
    `williams2015_prop1_left_iff`.
  - Eq. `\label{eq:kdmd-residual}` (`paper.tex:111–120`): `kdmdResidual`,
    `kdmdResidual_eq_norm_PsiX_mul`, `kdmdResidual_eq_zero_of_edmd_leftEig_of_isThinSVD`,
    `kdmdResidual_eq_zero_of_edmd_leftEig`.
  - Algorithm 1 (`\label{alg:kdmd}`, `paper.tex:124–137`): `KdmdOutput` (imported from `Defs.lean`),
    `buildKdmdOutput`, `buildKdmdOutput_modes_col`, `buildKdmdOutput_eigenfunctions_col`,
    `buildKdmdOutput_eigenfunctions_eq_gram_mul`.

## Formalization Notes

- In `paper.tex:108`, the second sentence of the Lemma states unconditionally that `(\lambda, \eta)`
  with `\lambda \neq 0` is a left eigenpair of `\hat{K}` iff `(\lambda, V \eta)` is a left
  eigenpair of `K`. While `(V \eta)^* K = \lambda (V \eta)^*` always implies
  `\eta^* \hat{K} = \lambda \eta^*` (`williams2015_prop1_left_of_edmd`), the converse holds iff
  `Ψ_Yᴴ *ᵥ (U * Σ⁺ *ᵥ \eta)` lies in `range(V)` (`williams2015_prop1_left_iff`), which holds
  when `range(Ψ_Yᴴ) ⊆ range(Ψ_Xᴴ)` or `R = L` (and fails when `Ψ_Y` has components orthogonal to
  `range(V)`, which is precisely why `kdmdResidual` is generally nonzero on left eigenvectors of
  `\hat{K}`).
- In `paper.tex:113`, the intermediate display line writes `K^* \hat{w}_i = \lambda_i \hat{w}_i`
  without complex conjugation on `\lambda_i`, whereas `paper.tex:118`
  restores `\overline{\lambda}_i`; `kdmdResidual_eq_norm_PsiX_mul` formalizes the exact
  conjugated identity `Ψ_X (Kᴴ \hat{w}_i - \overline{\lambda}_i \hat{w}_i)`.
- In `paper.tex:127, 135` (Algorithm 1), the mode matrix `\Xi = X U \Sigma^\dagger W` is typed as
  `\mathbb{C}^{R \times N}` whereas each mode `\xi_i = X U \Sigma^\dagger w_i` lies in
  `\mathbb{C}^N` (`paper.tex:102`); `KdmdOutput.modes` has the exact column-mode shape
  `Matrix (Fin N) (Fin R) ℂ`.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2601_22867

open Matrix

/-! ### 1. Kernel Spectral Truncation, KDMD Operator, and Kernel-Level Identities -/

section KernelGramians

/-- The reduced `R × R` KDMD operator `K̂ = Σ⁺ * Uᴴ * A * U * Σ⁺`. -/
@[expose]
noncomputable def kdmdOperator {M R : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin R) (Fin R) ℂ :=
  Sigma.pinv * (U)ᴴ * A * U * Sigma.pinv

/-- Definitional expansion of `kdmdOperator`. -/
theorem kdmdOperator_def {M R : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) :
    kdmdOperator A U Sigma = Sigma.pinv * (U)ᴴ * A * U * Sigma.pinv := rfl

/-- The KDMD mode `ξ_i = (X * U * Σ⁺) *ᵥ w_i : Fin N → ℂ` associated with a left eigenvector
`w_i : Fin R → ℂ` of `K̂`. -/
@[expose]
noncomputable def kdmdMode {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) : Fin N → ℂ :=
  (X * U * Sigma.pinv) *ᵥ w

/-- Definitional expansion of `kdmdMode`. -/
theorem kdmdMode_def {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) :
    kdmdMode X U Sigma w = (X * U * Sigma.pinv) *ᵥ w := rfl

/-- The KDMD Koopman eigenfunction `φ_i(z) = k(X, z) · ((U * Σ⁺) *ᵥ η_i)` evaluated at `z`. -/
@[expose]
noncomputable def kdmdEigenfunction {N M R : ℕ}
    (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (eta : Fin R → ℂ) (z : Fin N → ℂ) : ℂ :=
  dotProduct (fun j ↦ k (X.col j) z) ((U * Sigma.pinv) *ᵥ eta)

/-- Definitional expansion of `kdmdEigenfunction`. -/
theorem kdmdEigenfunction_def {N M R : ℕ}
    (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (eta : Fin R → ℂ) (z : Fin N → ℂ) :
    kdmdEigenfunction k X U Sigma eta z =
      dotProduct (fun j ↦ k (X.col j) z) ((U * Sigma.pinv) *ᵥ eta) := rfl

/-- The vector `φ_i(X) = (U * Σ) *ᵥ η_i : Fin M → ℂ` of KDMD eigenfunction values on `X`. -/
@[expose]
def kdmdEigenfunctionVec {M R : ℕ}
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (eta : Fin R → ℂ) : Fin M → ℂ :=
  (U * Sigma) *ᵥ eta

/-- Definitional expansion of `kdmdEigenfunctionVec`. -/
theorem kdmdEigenfunctionVec_def {M R : ℕ}
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (eta : Fin R → ℂ) :
    kdmdEigenfunctionVec U Sigma eta = (U * Sigma) *ᵥ eta := rfl

/-- **Constructive Hermitian PSD eigendecomposition truncation (`paper.tex:96, 129–130`)**:
For any Hermitian positive semidefinite Gram matrix `G : Matrix (Fin M) (Fin M) ℂ`, there exist
`R ≤ M`, an isometry `U : Matrix (Fin M) (Fin R) ℂ` (`(U)ᴴ * U = 1`), and a diagonal positive
Hermitian matrix `Sigma : Matrix (Fin R) (Fin R) ℂ` (`IsUnit Sigma`) such that
`G = U * (Sigma * Sigma) * (U)ᴴ`. -/
theorem exists_psd_spectral_truncation {M : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} (hG : G.PosSemidef) :
    ∃ (R : ℕ), R ≤ M ∧
      ∃ (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ),
        (U)ᴴ * U = 1 ∧ Sigma.IsHermitian ∧ IsUnit Sigma ∧
        (∃ d : Fin R → ℝ, (∀ k, 0 < d k) ∧ Sigma = Matrix.diagonal fun k ↦ (d k : ℂ)) ∧
        G = U * (Sigma * Sigma) * (U)ᴴ := by
  classical
  obtain ⟨Q, d₀, hd₀_nonneg, hG_eq⟩ := hG.exists_unitary_mul_diagonal_mul_conjTranspose
  let R := Fintype.card {i : Fin M // 0 < d₀ i}
  have hRM : R ≤ M := by
    simpa [R] using Fintype.card_subtype_le (fun i : Fin M ↦ 0 < d₀ i)
  let e : Fin R ≃ {i : Fin M // 0 < d₀ i} := (Fintype.equivFin {i : Fin M // 0 < d₀ i}).symm
  let Qmat : Matrix (Fin M) (Fin M) ℂ := Q
  let U : Matrix (Fin M) (Fin R) ℂ := Matrix.of fun i k ↦ Qmat i (e k).1
  let d : Fin R → ℝ := fun k ↦ Real.sqrt (d₀ (e k).1)
  let Sigma : Matrix (Fin R) (Fin R) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
  have hd_pos : ∀ k : Fin R, 0 < d k := fun k ↦ Real.sqrt_pos.mpr (e k).2
  have hU : (U)ᴴ * U = 1 := by
    have hQunit : (Qmat)ᴴ * Qmat = 1 := by
      simpa [Qmat, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp Q.property
    ext a b
    have hdot := congrFun (congrFun hQunit (e a).1) (e b).1
    have heq : ((e a).1 = (e b).1) ↔ a = b :=
      (Subtype.val_injective.comp e.injective).eq_iff
    simpa [U, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, heq] using hdot
  have hSigmaH : Sigma.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro k
    simp [IsSelfAdjoint]
  have hSigmaUnit : IsUnit Sigma := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    exact Complex.ofReal_ne_zero.mpr (hd_pos k).ne'
  have hSigmaSq : Sigma * Sigma = Matrix.diagonal fun k ↦ (d₀ (e k).1 : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    have hsq : d k * d k = d₀ (e k).1 := Real.mul_self_sqrt (e k).2.le
    exact_mod_cast hsq
  have hG_trunc : G = U * (Sigma * Sigma) * (U)ᴴ := by
    rw [hSigmaSq]
    ext i j
    have hij := congrFun (congrFun hG_eq i) j
    simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    rw [hij]
    simp only [U, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, of_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    symm
    calc
      ∑ k : Fin R, Qmat i (e k).1 * (d₀ (e k).1 : ℂ) * star (Qmat j (e k).1)
          = ∑ x : {m : Fin M // 0 < d₀ m},
              Qmat i x.1 * (d₀ x.1 : ℂ) * star (Qmat j x.1) :=
            Equiv.sum_comp e (fun x : {m : Fin M // 0 < d₀ m} ↦
              Qmat i x.1 * (d₀ x.1 : ℂ) * star (Qmat j x.1))
      _ = ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ 0 < d₀ m),
            Qmat i m * (d₀ m : ℂ) * star (Qmat j m) := by
            rw [Finset.sum_subtype (Finset.univ.filter (fun m : Fin M ↦ 0 < d₀ m))
              (p := fun m ↦ 0 < d₀ m) (fun m ↦ by simp)]
      _ = ∑ m : Fin M, Qmat i m * (d₀ m : ℂ) * star (Qmat j m) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
            have hnot : ¬ (0 < d₀ m) := by simpa using hm
            have hm0 : d₀ m = 0 := le_antisymm (not_lt.mp hnot) (hd₀_nonneg m)
            simp [hm0]
  exact ⟨R, hRM, U, Sigma, hU, hSigmaH, hSigmaUnit, ⟨d, hd_pos, rfl⟩, hG_trunc⟩

/-- Orthogonal projection invariance `U * (U)ᴴ * G = G` when `G = U * (Sigma * Sigma) * (U)ᴴ`
with `(U)ᴴ * U = 1`. -/
theorem mul_conjTranspose_mul_gram_eq {M R : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} {U : Matrix (Fin M) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hG : G = U * (Sigma * Sigma) * (U)ᴴ) (hU : (U)ᴴ * U = 1) :
    U * (U)ᴴ * G = G := by
  rw [hG]
  calc
    U * (U)ᴴ * (U * (Sigma * Sigma) * (U)ᴴ)
        = U * ((U)ᴴ * U) * (Sigma * Sigma) * (U)ᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Sigma * Sigma) * (U)ᴴ := by rw [hU, Matrix.mul_one]

/-- **Kernel-level basis identity `G * U * Σ⁺ = U * Σ` (`paper.tex:103–105, 134`)**:
When `G = U * (Sigma * Sigma) * (U)ᴴ` with `(U)ᴴ * U = 1` and `IsUnit Sigma`, right-multiplying
`G` by `U * Sigma.pinv` yields `U * Sigma`. -/
theorem gram_mul_left_mul_pinv {M R : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} {U : Matrix (Fin M) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hG : G = U * (Sigma * Sigma) * (U)ᴴ) (hU : (U)ᴴ * U = 1)
    (hSigma : IsUnit Sigma) :
    G * U * Sigma.pinv = U * Sigma := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  rw [hG, hSigma.pinv_eq_inv]
  calc
    U * (Sigma * Sigma) * (U)ᴴ * U * Sigma⁻¹
        = U * Sigma * (Sigma * (((U)ᴴ * U) * Sigma⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = U * Sigma := by rw [hU, Matrix.one_mul, Sigma.mul_nonsing_inv hdet, Matrix.mul_one]

/-- **Purely kernel-level eigenfunction evaluation (`paper.tex:103–105`)**:
When `G = U * (Sigma * Sigma) * (U)ᴴ` (`(U)ᴴ * U = 1`, `IsUnit Sigma`), the evaluated KDMD
eigenfunction vector `φ_i(X) = (U * Σ) *ᵥ η_i` coincides with `G *ᵥ ((U * Σ⁺) *ᵥ η_i)` directly
from the kernel Gram matrix `G` without referencing `Ψ_X`. -/
theorem kdmdEigenfunctionVec_eq_gram_mulVec {M R : ℕ}
    {G : Matrix (Fin M) (Fin M) ℂ} {U : Matrix (Fin M) (Fin R) ℂ}
    {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hG : G = U * (Sigma * Sigma) * (U)ᴴ) (hU : (U)ᴴ * U = 1)
    (hSigma : IsUnit Sigma) (eta : Fin R → ℂ) :
    kdmdEigenfunctionVec U Sigma eta = G *ᵥ ((U * Sigma.pinv) *ᵥ eta) := by
  rw [kdmdEigenfunctionVec_def, mulVec_mulVec, ← Matrix.mul_assoc G U Sigma.pinv,
    gram_mul_left_mul_pinv hG hU hSigma]

/-- **Kernel evaluation consistency on snapshot columns (`paper.tex:103–105`)**:
If `gramMatrix k X = U * (Sigma * Sigma) * (U)ᴴ` (`(U)ᴴ * U = 1`, `IsUnit Sigma`), evaluating
`kdmdEigenfunction k X U Sigma eta` at snapshot column `X.col m` agrees entrywise with
`kdmdEigenfunctionVec U Sigma eta m`. -/
theorem kdmdEigenfunction_col_eq_kdmdEigenfunctionVec {N M R : ℕ}
    (k : (Fin N → ℂ) → (Fin N → ℂ) → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hG : gramMatrix k X = U * (Sigma * Sigma) * (U)ᴴ) (hU : (U)ᴴ * U = 1)
    (hSigma : IsUnit Sigma) (eta : Fin R → ℂ) (m : Fin M) :
    kdmdEigenfunction k X U Sigma eta (X.col m) =
      kdmdEigenfunctionVec U Sigma eta m := by
  rw [kdmdEigenfunction_def, kdmdEigenfunctionVec_eq_gram_mulVec hG hU hSigma eta]
  simp [mulVec, dotProduct, gramMatrix_apply]

end KernelGramians

/-! ### 2. SVD Bridge and Williams–Rowley–Kevrekidis Proposition 1 -/

section WilliamsProp1

private lemma thinSvd_conjTranspose {M L R : ℕ}
    {A : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : A = U * Sigma * (V)ᴴ) (hSigmaH : Sigma.IsHermitian) :
    (A)ᴴ = V * Sigma * (U)ᴴ := by
  calc
    (A)ᴴ = (U * Sigma * (V)ᴴ)ᴴ := congrArg conjTranspose hsvd
    _ = V * (Sigma)ᴴ * (U)ᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = V * Sigma * (U)ᴴ := by rw [hSigmaH.eq]

private lemma thinSvd_conjTranspose_mul_left_mul_pinv {M L R : ℕ}
    {A : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : A = U * Sigma * (V)ᴴ) (hU : (U)ᴴ * U = 1)
    (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma) :
    (A)ᴴ * U * Sigma.pinv = V := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  rw [thinSvd_conjTranspose hsvd hSigmaH, hSigma.pinv_eq_inv]
  calc
    V * Sigma * (U)ᴴ * U * Sigma⁻¹ = V * (Sigma * (((U)ᴴ * U) * Sigma⁻¹)) := by
      simp only [Matrix.mul_assoc]
    _ = V := by rw [hU, Matrix.one_mul, Sigma.mul_nonsing_inv hdet, Matrix.mul_one]

/-- Under a thin SVD `IsThinSVD PsiX U Sigma V`, the KDMD operator
`K̂ = Σ⁺ * Uᴴ * (Ψ_Y * Ψ_Xᴴ) * U * Σ⁺` simplifies to `Σ⁺ * Uᴴ * Ψ_Y * V`. -/
theorem kdmdOperator_eq_of_svd {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V) :
    kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma = Sigma.pinv * (U)ᴴ * PsiY * V := by
  rw [kdmdOperator_def]
  calc
    Sigma.pinv * (U)ᴴ * (PsiY * (PsiX)ᴴ) * U * Sigma.pinv
        = Sigma.pinv * (U)ᴴ * PsiY * ((PsiX)ᴴ * U * Sigma.pinv) := by
          simp only [Matrix.mul_assoc]
    _ = Sigma.pinv * (U)ᴴ * PsiY * V := by
          rw [thinSvd_conjTranspose_mul_left_mul_pinv hsvd.1 hsvd.2.1 hsvd.2.2.2.1 hsvd.2.2.2.2]

/-- Fundamental intertwining identity `K * V = V * K̂` between the EDMD operator `K = Ψ_X⁺ * Ψ_Y`
and the KDMD operator `K̂` under `IsThinSVD PsiX U Sigma V`. -/
theorem edmdOperator_mul_rightFactor_eq {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V) :
    edmdOperator PsiX PsiY * V = V * kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma := by
  rw [edmdOperator_def, thinSvd_pinv_of_isThinSVD hsvd, kdmdOperator_eq_of_svd hsvd]
  simp only [Matrix.mul_assoc]

/-- **KDMD/EDMD eigenfunction agreement (`paper.tex:103`)**: under `IsThinSVD (Ψ_X) U Σ V`, the KDMD
eigenfunction `φ_i(z) = k(X, z) * ((U * Σ⁺) *ᵥ η)` equals the EDMD eigenfunction
`Ψ(z) · (V *ᵥ η)`. -/
theorem kdmdEigenfunction_eq_edmd {N M L R : ℕ}
    (Psi : (Fin N → ℂ) → Fin L → ℂ) (X : Matrix (Fin N) (Fin M) ℂ)
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD (observableSnapshotMatrix Psi X) U Sigma V)
    (eta : Fin R → ℂ) (z : Fin N → ℂ) :
    kdmdEigenfunction (featureKernel Psi) X U Sigma eta z =
      edmdEigenfunction Psi (V *ᵥ eta) z := by
  have hVeta : V *ᵥ eta = ((observableSnapshotMatrix Psi X)ᴴ * U * Sigma.pinv) *ᵥ eta := by
    rw [thinSvd_conjTranspose_mul_left_mul_pinv hsvd.1 hsvd.2.1 hsvd.2.2.2.1 hsvd.2.2.2.2]
  rw [kdmdEigenfunction_def, edmdEigenfunction_def, hVeta,
    Matrix.mul_assoc (observableSnapshotMatrix Psi X)ᴴ U Sigma.pinv,
    ← mulVec_mulVec eta (observableSnapshotMatrix Psi X)ᴴ (U * Sigma.pinv)]
  simp only [dotProduct, featureKernel_def, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [mulVec, dotProduct, Finset.mul_sum, observableSnapshotMatrix_apply, conjTranspose_apply]

/-- **Evaluated KDMD eigenfunction vector identity (`paper.tex:105`)**: under
`IsThinSVD PsiX U Sigma V`, `φ_i(X) = Ψ_X *ᵥ (V *ᵥ η) = (U * Σ) *ᵥ η`. -/
theorem kdmdEigenfunctionVec_eq_edmd {M L R : ℕ}
    {PsiX : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V) (eta : Fin R → ℂ) :
    kdmdEigenfunctionVec U Sigma eta = edmdEigenfunctionVec PsiX (V *ᵥ eta) := by
  rw [kdmdEigenfunctionVec_def, edmdEigenfunctionVec_def, hsvd.1, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc U Sigma, Matrix.mul_assoc U (Sigma * (V)ᴴ) V, Matrix.mul_assoc Sigma (V)ᴴ V,
    hsvd.2.2.1, Matrix.mul_one]

/-- **Williams–Rowley–Kevrekidis (2015), Proposition 1 — Right Eigenpairs (`paper.tex:107–109`)**:
Let `IsThinSVD PsiX U Sigma V` be a thin SVD of `Ψ_X`. Then for `λ ≠ 0`, `(λ, η)` is a right
eigenpair of `K̂` (`K̂ *ᵥ η = λ • η ∧ η ≠ 0`) if and only if `(λ, V *ᵥ η)` is a right eigenpair of
`K = Ψ_X⁺ * Ψ_Y` (`K *ᵥ (V *ᵥ η) = λ • (V *ᵥ η) ∧ V *ᵥ η ≠ 0`). -/
theorem williams2015_prop1_right {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V)
    {lam : ℂ} (_hlam : lam ≠ 0) (eta : Fin R → ℂ) :
    (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma *ᵥ eta = lam • eta ∧ eta ≠ 0) ↔
      (edmdOperator PsiX PsiY *ᵥ (V *ᵥ eta) = lam • (V *ᵥ eta) ∧ V *ᵥ eta ≠ 0) := by
  have hinter := edmdOperator_mul_rightFactor_eq (PsiY := PsiY) hsvd
  have hV_inj : Function.Injective V.mulVec := by
    intro x y hxy
    have h1 : ((V)ᴴ * V) *ᵥ x = ((V)ᴴ * V) *ᵥ y := by
      rw [← mulVec_mulVec, hxy, mulVec_mulVec]
    simpa [hsvd.2.2.1] using h1
  constructor
  · rintro ⟨heig, hne⟩
    refine ⟨?_, ?_⟩
    · rw [mulVec_mulVec, hinter, ← mulVec_mulVec, heig, mulVec_smul]
    · intro hzero
      apply hne
      apply hV_inj
      rw [hzero, mulVec_zero]
  · rintro ⟨heig, hne⟩
    refine ⟨?_, ?_⟩
    · apply hV_inj
      rw [mulVec_smul, ← heig, mulVec_mulVec eta V, ← hinter, ← mulVec_mulVec]
    · intro hzero
      apply hne
      rw [hzero, mulVec_zero]

/-- **Surjectivity onto nonzero right eigenvectors of `K`**: under `IsThinSVD PsiX U Sigma V`, if
`λ ≠ 0` and `K *ᵥ η̂ = λ • η̂`, then `η̂ = V *ᵥ (Vᴴ *ᵥ η̂)` and `K̂ *ᵥ (Vᴴ *ᵥ η̂) =
  λ • (Vᴴ *ᵥ η̂)`. -/
theorem williams2015_prop1_right_surj {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V)
    {lam : ℂ} (hlam : lam ≠ 0) {etaHat : Fin L → ℂ}
    (heig : edmdOperator PsiX PsiY *ᵥ etaHat = lam • etaHat) :
    etaHat = V *ᵥ ((V)ᴴ *ᵥ etaHat) ∧
      kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma *ᵥ ((V)ᴴ *ᵥ etaHat) = lam • ((V)ᴴ *ᵥ etaHat) := by
  have hK : edmdOperator PsiX PsiY = V * (Sigma.pinv * (U)ᴴ * PsiY) := by
    rw [edmdOperator_def, thinSvd_pinv_of_isThinSVD hsvd]
    simp only [Matrix.mul_assoc]
  have hmem : etaHat = V *ᵥ ((V)ᴴ *ᵥ etaHat) := by
    have hscale : etaHat = lam⁻¹ • (edmdOperator PsiX PsiY *ᵥ etaHat) := by
      rw [heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rw [hscale, hK, ← mulVec_mulVec etaHat V]
    set c : Fin R → ℂ := (Sigma.pinv * (U)ᴴ * PsiY) *ᵥ etaHat
    have hVc : (V)ᴴ *ᵥ (V *ᵥ c) = c := by
      rw [mulVec_mulVec, hsvd.2.2.1, one_mulVec]
    rw [mulVec_smul, mulVec_smul, hVc]
  refine ⟨hmem, ?_⟩
  have hback := (williams2015_prop1_right (PsiY := PsiY) hsvd hlam ((V)ᴴ *ᵥ etaHat)).mpr
  rw [← hmem] at hback
  by_cases hzero : etaHat = 0
  · subst hzero
    simp
  · exact (hback ⟨heig, hzero⟩).1

/-- **Williams–Rowley–Kevrekidis (2015), Proposition 1 — Left Eigenpairs (EDMD → KDMD)**:
Under `IsThinSVD PsiX U Sigma V`, if `(λ, V *ᵥ w)` is a left eigenpair of `K`
(`Kᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w)`), then `(λ, w)` is a left eigenpair of `K̂`
(`K̂ᴴ *ᵥ w = star lam • w`). -/
theorem williams2015_prop1_left_of_edmd {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V)
    {lam : ℂ} {w : Fin R → ℂ}
    (heig : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w)) :
    (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ *ᵥ w = star lam • w := by
  have hinter : (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ =
      (V)ᴴ * (edmdOperator PsiX PsiY)ᴴ * V := by
    have h := congrArg conjTranspose (edmdOperator_mul_rightFactor_eq (PsiY := PsiY) hsvd)
    simp only [conjTranspose_mul] at h
    calc
      (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ
          = (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ * ((V)ᴴ * V) := by
            rw [hsvd.2.2.1, Matrix.mul_one]
      _ = ((kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ * (V)ᴴ) * V := by
            simp only [Matrix.mul_assoc]
      _ = (V)ᴴ * (edmdOperator PsiX PsiY)ᴴ * V := by rw [← h]
  rw [hinter, ← mulVec_mulVec w ((V)ᴴ * (edmdOperator PsiX PsiY)ᴴ) V,
    ← mulVec_mulVec (V *ᵥ w) (V)ᴴ (edmdOperator PsiX PsiY)ᴴ, heig, mulVec_smul,
    mulVec_mulVec w (V)ᴴ V, hsvd.2.2.1, one_mulVec]

/-- **Williams–Rowley–Kevrekidis (2015), Proposition 1 — Left Eigenpair Equivalence**:
Under `IsThinSVD PsiX U Sigma V` and the range condition `Ψ_Yᴴ *ᵥ ((U * Σ⁺) *ᵥ w) ∈ range(V)`
(which holds automatically when `range(Ψ_Yᴴ) ⊆ range(Ψ_Xᴴ)` or `R = L`), `(λ, w)` with `λ ≠ 0` is
a left eigenpair of `K̂` if and only if `(λ, V *ᵥ w)` is a left eigenpair of `K`. -/
theorem williams2015_prop1_left_iff {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V)
    {lam : ℂ} (_hlam : lam ≠ 0) (w : Fin R → ℂ)
    (hrange : ∃ c : Fin R → ℂ, (PsiY)ᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w) = V *ᵥ c) :
    ((kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ *ᵥ w = star lam • w ∧ w ≠ 0) ↔
      ((edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w) ∧ V *ᵥ w ≠ 0) := by
  have hKH : (edmdOperator PsiX PsiY)ᴴ = (PsiY)ᴴ * U * Sigma.pinv * (V)ᴴ := by
    rw [edmdOperator_def, thinSvd_pinv_of_isThinSVD hsvd]
    calc
      (V * Sigma.pinv * (U)ᴴ * PsiY)ᴴ
          = (PsiY)ᴴ * (U * Sigma.pinvᴴ * (V)ᴴ) := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = (PsiY)ᴴ * U * Sigma.pinv * (V)ᴴ := by
          rw [← pinv_conjTranspose, hsvd.2.2.2.1.eq]
          simp only [Matrix.mul_assoc]
  have hV_inj : Function.Injective V.mulVec := by
    intro x y hxy
    have h1 : ((V)ᴴ * V) *ᵥ x = ((V)ᴴ * V) *ᵥ y := by
      rw [← mulVec_mulVec, hxy, mulVec_mulVec]
    simpa [hsvd.2.2.1] using h1
  constructor
  · rintro ⟨heig, hne⟩
    refine ⟨?_, fun hz ↦ hne (hV_inj (by rw [hz, mulVec_zero]))⟩
    obtain ⟨c, hc⟩ := hrange
    have hKhatH : (kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma)ᴴ *ᵥ w =
        (V)ᴴ *ᵥ ((PsiY)ᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w)) := by
      rw [kdmdOperator_eq_of_svd hsvd]
      calc
        (Sigma.pinv * (U)ᴴ * PsiY * V)ᴴ *ᵥ w
            = ((V)ᴴ * (PsiY)ᴴ * U * Sigma.pinvᴴ) *ᵥ w := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
        _ = ((V)ᴴ * (PsiY)ᴴ * U * Sigma.pinv) *ᵥ w := by
            rw [← pinv_conjTranspose, hsvd.2.2.2.1.eq]
        _ = (V)ᴴ *ᵥ ((PsiY)ᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w)) := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
    have hc_eq : c = star lam • w := by
      have h1 : (V)ᴴ *ᵥ (V *ᵥ c) = star lam • w := by
        rw [← hc, ← hKhatH, heig]
      simpa [mulVec_mulVec, hsvd.2.2.1] using h1
    rw [hKH]
    calc
      ((PsiY)ᴴ * U * Sigma.pinv * (V)ᴴ) *ᵥ (V *ᵥ w)
          = ((PsiY)ᴴ * U * Sigma.pinv) *ᵥ (((V)ᴴ * V) *ᵥ w) := by
            simp only [← mulVec_mulVec, Matrix.mul_assoc]
      _ = (PsiY)ᴴ *ᵥ ((U * Sigma.pinv) *ᵥ w) := by
            rw [hsvd.2.2.1, one_mulVec, mulVec_mulVec w (PsiY)ᴴ (U * Sigma.pinv), Matrix.mul_assoc]
      _ = V *ᵥ c := hc
      _ = star lam • (V *ᵥ w) := by rw [hc_eq, mulVec_smul]
  · rintro ⟨heig, hne⟩
    refine ⟨williams2015_prop1_left_of_edmd hsvd heig, ?_⟩
    intro hz
    apply hne
    rw [hz, mulVec_zero]

end WilliamsProp1

/-! ### 3. KDMD Data-Driven Residual and Algorithm 1 -/

section KdmdResidualAndAlgorithm

/-- The KDMD data-driven residual:
`r(i) = ‖(Aᴴ * U * Σ⁺) *ᵥ w_i - star λ_i • ((Gᴴ * U * Σ⁺) *ᵥ w_i)‖₂`. -/
@[expose]
noncomputable def kdmdResidual {M R : ℕ}
    (G A : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) (lam : ℂ) : ℝ :=
  ‖WithLp.toLp 2 (((A)ᴴ * U * Sigma.pinv) *ᵥ w - star lam • (((G)ᴴ * U * Sigma.pinv) *ᵥ w))‖

/-- Definitional expansion of `kdmdResidual`. -/
theorem kdmdResidual_def {M R : ℕ}
    (G A : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin M) (Fin R) ℂ)
    (Sigma : Matrix (Fin R) (Fin R) ℂ) (w : Fin R → ℂ) (lam : ℂ) :
    kdmdResidual G A U Sigma w lam =
      ‖WithLp.toLp 2
        (((A)ᴴ * U * Sigma.pinv) *ᵥ w - star lam • (((G)ᴴ * U * Sigma.pinv) *ᵥ w))‖ :=
  rfl

/-- **Exact derivation of the KDMD data-driven residual (`paper.tex:111–120`)**:
For `G = Ψ_X * Ψ_Xᴴ`, `A = Ψ_Y * Ψ_Xᴴ`, `IsThinSVD PsiX U Sigma V`, and lifted vector
`ŵ = V *ᵥ w`, we have `kdmdResidual G A U Sigma w lam = ‖Ψ_X *ᵥ (Kᴴ *ᵥ ŵ - star lam • ŵ)‖₂`. -/
theorem kdmdResidual_eq_norm_PsiX_mul {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V) (w : Fin R → ℂ) (lam : ℂ) :
    kdmdResidual (PsiX * (PsiX)ᴴ) (PsiY * (PsiX)ᴴ) U Sigma w lam =
      ‖WithLp.toLp 2
        (PsiX *ᵥ ((edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) - star lam • (V *ᵥ w)))‖ := by
  have hwHat : V *ᵥ w = ((PsiX)ᴴ * U * Sigma.pinv) *ᵥ w := by
    rw [thinSvd_conjTranspose_mul_left_mul_pinv hsvd.1 hsvd.2.1 hsvd.2.2.2.1 hsvd.2.2.2.2]
  have hKHwHat : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) =
      ((PsiY)ᴴ * U * Sigma.pinv) *ᵥ w := by
    rw [edmdOperator_def, thinSvd_pinv_of_isThinSVD hsvd]
    calc
      (V * Sigma.pinv * (U)ᴴ * PsiY)ᴴ *ᵥ (V *ᵥ w)
          = ((PsiY)ᴴ * (U * Sigma.pinvᴴ * (V)ᴴ)) *ᵥ (V *ᵥ w) := by
            simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = ((PsiY)ᴴ * U * Sigma.pinv * (V)ᴴ) *ᵥ (V *ᵥ w) := by
          rw [← pinv_conjTranspose, hsvd.2.2.2.1.eq]
          simp only [Matrix.mul_assoc]
      _ = ((PsiY)ᴴ * U * Sigma.pinv) *ᵥ (((V)ᴴ * V) *ᵥ w) := by
          simp only [← mulVec_mulVec, Matrix.mul_assoc]
      _ = ((PsiY)ᴴ * U * Sigma.pinv) *ᵥ w := by rw [hsvd.2.2.1, one_mulVec]
  rw [kdmdResidual_def]
  congr 2
  rw [mulVec_sub, mulVec_smul, hKHwHat, hwHat, mulVec_mulVec, mulVec_mulVec]
  congr 1
  · congr 1
    simp [conjTranspose_mul, Matrix.mul_assoc]
  · congr 2
    simp [conjTranspose_mul, Matrix.mul_assoc]

/-- Bundled version: if `V *ᵥ w` is an exact left eigenvector of the EDMD operator `K` with
eigenvalue `λ`, then the KDMD data-driven residual `kdmdResidual` vanishes. -/
theorem kdmdResidual_eq_zero_of_edmd_leftEig_of_isThinSVD {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : IsThinSVD PsiX U Sigma V)
    {w : Fin R → ℂ} {lam : ℂ}
    (heig : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w)) :
    kdmdResidual (PsiX * (PsiX)ᴴ) (PsiY * (PsiX)ᴴ) U Sigma w lam = 0 := by
  rw [kdmdResidual_eq_norm_PsiX_mul hsvd, heig, sub_self, mulVec_zero]
  simp

/-- If `V *ᵥ w` is an exact left eigenvector of the EDMD operator `K` with eigenvalue `λ`,
then the KDMD data-driven residual `kdmdResidual` vanishes. -/
theorem kdmdResidual_eq_zero_of_edmd_leftEig {M L R : ℕ}
    {PsiX PsiY : Matrix (Fin M) (Fin L) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    {V : Matrix (Fin L) (Fin R) ℂ}
    (hsvd : PsiX = U * Sigma * (V)ᴴ) (hU : (U)ᴴ * U = 1) (hV : (V)ᴴ * V = 1)
    (hSigmaH : Sigma.IsHermitian) (hSigma : IsUnit Sigma)
    {w : Fin R → ℂ} {lam : ℂ}
    (heig : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ w) = star lam • (V *ᵥ w)) :
    kdmdResidual (PsiX * (PsiX)ᴴ) (PsiY * (PsiX)ᴴ) U Sigma w lam = 0 :=
  kdmdResidual_eq_zero_of_edmd_leftEig_of_isThinSVD ⟨hsvd, hU, hV, hSigmaH, hSigma⟩ heig

/-- Construct the Algorithm 1 output from truncated spectral factors
`(U, Σ)` of `G = k(X, X)` and biorthogonal left/right eigenvectors `(W, V, Λ)` of
`K̂ = Σ⁺ * Uᴴ * A * U * Σ⁺`. -/
@[expose]
noncomputable def buildKdmdOutput {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (G A : Matrix (Fin M) (Fin M) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (W V : Matrix (Fin R) (Fin R) ℂ) (Lambda : Fin R → ℂ) : KdmdOutput N M R where
  eigenvalues := Lambda
  eigenfunctions := U * Sigma * V
  modes := X * U * Sigma.pinv * W
  residuals := fun i ↦ kdmdResidual G A U Sigma (W.col i) (Lambda i)

/-- Column-by-column consistency of `buildKdmdOutput.modes` with `kdmdMode`. -/
@[simp, grind =]
theorem buildKdmdOutput_modes_col {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (G A : Matrix (Fin M) (Fin M) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (W V : Matrix (Fin R) (Fin R) ℂ) (Lambda : Fin R → ℂ) (i : Fin R) :
    (buildKdmdOutput X G A U Sigma W V Lambda).modes.col i =
      kdmdMode X U Sigma (W.col i) := by
  ext n
  simp [buildKdmdOutput, kdmdMode_def, Matrix.mul_apply, mulVec, dotProduct]

/-- Column-by-column consistency of `buildKdmdOutput.eigenfunctions` with `kdmdEigenfunctionVec`. -/
@[simp, grind =]
theorem buildKdmdOutput_eigenfunctions_col {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) (G A : Matrix (Fin M) (Fin M) ℂ)
    (U : Matrix (Fin M) (Fin R) ℂ) (Sigma : Matrix (Fin R) (Fin R) ℂ)
    (W V : Matrix (Fin R) (Fin R) ℂ) (Lambda : Fin R → ℂ) (i : Fin R) :
    (buildKdmdOutput X G A U Sigma W V Lambda).eigenfunctions.col i =
      kdmdEigenfunctionVec U Sigma (V.col i) := by
  ext m
  simp [buildKdmdOutput, kdmdEigenfunctionVec_def, Matrix.mul_apply, mulVec, dotProduct]

/-- **Kernel-level Algorithm 1 eigenfunction matrix identity (`paper.tex:103, 134`)**:
When `G = U * (Sigma * Sigma) * (U)ᴴ` with `(U)ᴴ * U = 1` and `IsUnit Sigma`, the evaluated
eigenfunctions `Φ(X) = U * Σ * V` of `buildKdmdOutput` equal `G * U * Σ⁺ * V`. -/
theorem buildKdmdOutput_eigenfunctions_eq_gram_mul {N M R : ℕ}
    (X : Matrix (Fin N) (Fin M) ℂ) {G A : Matrix (Fin M) (Fin M) ℂ}
    {U : Matrix (Fin M) (Fin R) ℂ} {Sigma : Matrix (Fin R) (Fin R) ℂ}
    (hG : G = U * (Sigma * Sigma) * (U)ᴴ) (hU : (U)ᴴ * U = 1)
    (hSigma : IsUnit Sigma) (W V : Matrix (Fin R) (Fin R) ℂ)
    (Lambda : Fin R → ℂ) :
    (buildKdmdOutput X G A U Sigma W V Lambda).eigenfunctions =
      G * U * Sigma.pinv * V := by
  dsimp [buildKdmdOutput]
  rw [gram_mul_left_mul_pinv hG hU hSigma]

end KdmdResidualAndAlgorithm

/-! ### 4. Joint Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint non-vacuity witness on `N = 2, M = 2, L = 3, R = 2`**:
Exhibits nontrivial snapshots `X ≠ 0`, `Y ≠ 0`, observable dictionary `Ψ`, rectangular observable
snapshot matrices `Ψ_X, Ψ_Y ∈ ℂ^{2 × 3}`, rank-`2` thin SVD `(U, Σ, V)`
(`IsThinSVD PsiX U Sigma V`), Gram factorization `G = U * Σ^2 * Uᴴ`, biorthogonal eigenbases
`(W, VEig)` with distinct nonzero eigenvalues `Λ = ![2, 3]`, simultaneous right/left eigenpair
correspondence between `K̂` and `K`, vanishing KDMD residuals, and kernel-level Algorithm 1
eigenfunction consistency. -/
theorem nonvacuity_kdmd_edmd_witness :
    ∃ (X Y : Matrix (Fin 2) (Fin 2) ℂ)
      (Psi : (Fin 2 → ℂ) → Fin 3 → ℂ)
      (U : Matrix (Fin 2) (Fin 2) ℂ)
      (Sigma : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 3) (Fin 2) ℂ)
      (W VEig : Matrix (Fin 2) (Fin 2) ℂ)
      (Lambda : Fin 2 → ℂ),
      let PsiX := observableSnapshotMatrix Psi X
      let PsiY := observableSnapshotMatrix Psi Y
      let G := gramMatrix (featureKernel Psi) X
      let A := crossGramMatrix (featureKernel Psi) X Y
      X ≠ 0 ∧ Y ≠ 0 ∧ (∀ i, Lambda i ≠ 0) ∧
        IsThinSVD PsiX U Sigma V ∧
        G = U * (Sigma * Sigma) * (U)ᴴ ∧
        (W)ᴴ * VEig = 1 ∧
        (∀ i,
          kdmdOperator A U Sigma *ᵥ VEig.col i = Lambda i • VEig.col i ∧
          edmdOperator PsiX PsiY *ᵥ (V *ᵥ VEig.col i) =
            Lambda i • (V *ᵥ VEig.col i) ∧
          (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ W.col i) =
            star (Lambda i) • (V *ᵥ W.col i) ∧
          kdmdResidual G A U Sigma (W.col i) (Lambda i) = 0) ∧
        (buildKdmdOutput X G A U Sigma W VEig Lambda).eigenfunctions =
          G * U * Sigma.pinv * VEig := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let Psi : (Fin 2 → ℂ) → Fin 3 → ℂ := fun x l ↦
    if l = 0 then 2 * x 0 else if l = 1 then 3 * x 1 else 0
  let U : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Sigma : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  let V : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun l r ↦ if l.1 = r.1 then 1 else 0
  let W : Matrix (Fin 2) (Fin 2) ℂ := 1
  let VEig : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Lambda : Fin 2 → ℂ := ![2, 3]
  let PsiX := observableSnapshotMatrix Psi X
  let PsiY := observableSnapshotMatrix Psi Y
  let G := gramMatrix (featureKernel Psi) X
  let A := crossGramMatrix (featureKernel Psi) X Y
  have hX0 : X ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X] at h00
  have hY0 : Y ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Y] at h00
  have hLam : ∀ i, Lambda i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [Lambda]
  have hU : (U)ᴴ * U = 1 := by simp [U]
  have hV : (V)ᴴ * V = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [V, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have hSigmaH : Sigma.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  have hSigmaInv : Sigma⁻¹ = Matrix.diagonal ![(2 : ℂ)⁻¹, (3 : ℂ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two]
  have hSigmaUnit : IsUnit Sigma :=
    ⟨⟨Sigma, Matrix.diagonal ![(2 : ℂ)⁻¹, (3 : ℂ)⁻¹], by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two], by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have hPsiX : PsiX = U * Sigma * (V)ᴴ := by
    ext m l
    fin_cases m <;> fin_cases l <;>
      simp [PsiX, observableSnapshotMatrix_apply, Psi, X, U, Sigma, V,
        Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  have hsvd : IsThinSVD PsiX U Sigma V := ⟨hPsiX, hU, hV, hSigmaH, hSigmaUnit⟩
  have hG_eq : G = PsiX * (PsiX)ᴴ := gramMatrix_featureKernel_eq Psi X
  have hA_eq : A = PsiY * (PsiX)ᴴ := crossGramMatrix_featureKernel_eq Psi X Y
  have hG_trunc : G = U * (Sigma * Sigma) * (U)ᴴ := by
    rw [hG_eq, hPsiX]
    calc
      (U * Sigma * (V)ᴴ) * (U * Sigma * (V)ᴴ)ᴴ
          = U * Sigma * ((V)ᴴ * V) * (Sigma)ᴴ * (U)ᴴ := by
            simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (Sigma * Sigma) * (U)ᴴ := by
            rw [hV, Matrix.mul_one, hSigmaH.eq]
            simp only [Matrix.mul_assoc]
  have hBiorth : (W)ᴴ * VEig = 1 := by simp [W, VEig]
  have hKhat : kdmdOperator A U Sigma = Matrix.diagonal ![2, 3] := by
    rw [hA_eq, kdmdOperator_eq_of_svd hsvd, hSigmaUnit.pinv_eq_inv, hSigmaInv]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [PsiY, observableSnapshotMatrix_apply, Psi, Y, U, V, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]
  have heig : ∀ i,
      kdmdOperator A U Sigma *ᵥ VEig.col i = Lambda i • VEig.col i ∧
      edmdOperator PsiX PsiY *ᵥ (V *ᵥ VEig.col i) =
        Lambda i • (V *ᵥ VEig.col i) ∧
      (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ W.col i) =
        star (Lambda i) • (V *ᵥ W.col i) ∧
      kdmdResidual G A U Sigma (W.col i) (Lambda i) = 0 := by
    intro i
    have h1 : kdmdOperator A U Sigma *ᵥ VEig.col i = Lambda i • VEig.col i := by
      rw [hKhat]
      fin_cases i <;> ext j <;> fin_cases j <;>
        simp [VEig, Lambda, mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : edmdOperator PsiX PsiY *ᵥ (V *ᵥ VEig.col i) =
        Lambda i • (V *ᵥ VEig.col i) := by
      have h1' : kdmdOperator (PsiY * (PsiX)ᴴ) U Sigma *ᵥ VEig.col i =
          Lambda i • VEig.col i := by
        simpa [hA_eq] using h1
      exact ((williams2015_prop1_right (PsiY := PsiY) hsvd (hLam i) (VEig.col i)).mp
        ⟨h1', fun hz ↦ by
          have hii := congr_fun hz i
          simp [VEig] at hii⟩).1
    have h3 : (edmdOperator PsiX PsiY)ᴴ *ᵥ (V *ᵥ W.col i) =
        star (Lambda i) • (V *ᵥ W.col i) := by
      have hpinv : PsiX.pinv = V * Sigma.pinv * (U)ᴴ := thinSvd_pinv_of_isThinSVD hsvd
      rw [edmdOperator_def, hpinv, hSigmaUnit.pinv_eq_inv, hSigmaInv]
      fin_cases i <;> ext j <;> fin_cases j <;>
        simp [PsiY, observableSnapshotMatrix_apply, Psi, Y, U, V, W, Lambda,
          Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]
    have h4 : kdmdResidual G A U Sigma (W.col i) (Lambda i) = 0 := by
      rw [hG_eq, hA_eq]
      exact kdmdResidual_eq_zero_of_edmd_leftEig_of_isThinSVD hsvd h3
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨X, Y, Psi, U, Sigma, V, W, VEig, Lambda,
    hX0, hY0, hLam, hsvd, hG_trunc, hBiorth, heig,
    buildKdmdOutput_eigenfunctions_eq_gram_mul X hG_trunc hU hSigmaUnit W VEig Lambda⟩

end NonVacuityWitness

end Papers.arxiv_2601_22867
