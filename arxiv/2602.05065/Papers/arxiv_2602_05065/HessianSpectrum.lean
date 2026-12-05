module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2602_05065.Defs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Hessian Spectrum and Largest Eigenvalue for Deep Linear Networks

This module formalizes the Jacobian block-row representation, the Kronecker Gram identity, and the
exact largest Hessian eigenvalue analysis for deep linear networks in Xu, Beneventano, Chuang, and
Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model* (`arXiv:2602.05065v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `maxEigOn`, `maxEigOn_eq_of_rayleigh`, `maxEigOn_transpose_mul_self_eq_mul_transpose`:
  Rayleigh-quotient characterization of the largest eigenvalue of a real symmetric matrix on an
  arbitrary nonempty finite index type, and the `λ_max(Aᵀ A) = λ_max(A Aᵀ)` identity.
- `WeightIdx`, `OutInIdx`, `vec`, `linearNetJacobian`, `linearNetHessian`, `gramMatrix`:
  parameter-space Jacobian, Gauss–Newton Hessian `H = Jᵀ J`, and output–input Gram matrix `J Jᵀ`.
- `linearNetHessian_posSemidef`, `linearNetHessian_quadForm`, `linearNetHessian_trace`:
  positive semidefiniteness, quadratic form identity (eq. 901), and trace sharpness identity.
- `jacobian_mul_transpose_eq_sum_kronecker`, `maxEig_linearNetHessian_eq_kronecker`:
  Kronecker sum identity `J Jᵀ = ∑_k ((B_k √Sx)ᵀ (B_k √Sx)) ⊗ₖ (A_k A_kᵀ)` and spectral radius
  equivalence (Remark, eq. 957).
- `maxEigOn_sum_kronecker_diag`: exact largest eigenvalue for simultaneously diagonalizable
  Kronecker sums.
- `theorem_max_eig_min_sharpness_exact`, `theorem_max_eig_sgd_exact`,
  `theorem_max_eig_sgd_aligned_max`: exact repairs of Theorem 3 (eq. 879 and eq. 886) and the
  aligned-maximizer closed form.
- `theorem_max_eig_literal_false_stray_inv`, `theorem_max_eig_split_max_strict_lt`: explicit
  counterexamples to the stray `Λ_x⁻¹` factor and the unaligned split-max bound in Theorem 3.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1), Section B.4:
  Theorem 3 (`theo:max_eig`, `main.tex:875-891`, proof `892-949`), eq. (879), eq. (886),
  eq. (901), and Remark (`eq:lambda_max`, `main.tex:950-961`).

## Formalization Notes

- Erratum 5 (`theo:max_eig`, eq. 879 & eq. 886): the third term in `main.tex:879` and `886`
  contains a stray factor `Λ_x⁻¹` inside `λ_max(S Λ_x⁻¹)` (respectively `λ_max(Λ_ε⁻¹ S Λ_x⁻¹)`),
  and maximizing the sum over `j` splits into separate maxima only when `σ` and `λ_x` share a
  maximizer. Both counterexamples and the exact formulas are proved below.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped Kronecker MatrixOrder

/-! ### Rayleigh-quotient spectral maximum on arbitrary finite index types -/

/-- Largest eigenvalue `λ_max(M)` of a real symmetric matrix `M` on a nonempty finite index
type `α`. -/
noncomputable def maxEigOn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues

lemma eigenvalue_le_maxEigOn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (i : α) :
    hM.eigenvalues i ≤ maxEigOn hM :=
  Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

lemma exists_eigenvalue_eq_maxEigOn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    ∃ i : α, hM.eigenvalues i = maxEigOn hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
  exact ⟨i, hi.symm⟩

lemma maxEigOn_eq_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    maxEigOn hM = maxEig hM := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ eigenvalue_le_maxEig hM i
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_maxEig hM
    exact hi ▸ eigenvalue_le_maxEigOn hM i

private lemma dotProduct_self_nonneg {α : Type*} [Fintype α] (v : α → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_sq_le_mul {α : Type*} [Fintype α] (u v : α → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private lemma dotProduct_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (v : β → ℝ) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Rayleigh-quotient upper bound `vᵀ M v ≤ λ_max(M) ‖v‖²` for real symmetric `M`. -/
theorem dotProduct_mulVec_le_maxEigOn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (v : α → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEigOn hM * (v ⬝ᵥ v) := by
  set U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hU_mul_t : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hM.eigenvectorUnitary.2.2
  have hSpec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hM.spectral_theorem
  set w : α → ℝ := Uᵀ *ᵥ v
  have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : α, hM.eigenvalues i * (w i * w i) := by
    conv_lhs => rw [hSpec]
    calc
      v ⬝ᵥ ((U * Matrix.diagonal hM.eigenvalues * Uᵀ) *ᵥ v)
        = (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dotProduct_transpose_mulVec]
      _ = ∑ i : α, w i * (hM.eigenvalues i * w i) := by
          simp [w, dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i : α, hM.eigenvalues i * (w i * w i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : w ⬝ᵥ w = v ⬝ᵥ v := by
    calc
      w ⬝ᵥ w = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
      _ = v ⬝ᵥ v := by rw [hU_mul_t, Matrix.one_mulVec]
  rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalue_le_maxEigOn hM i) (mul_self_nonneg (w i))

/-- Existence of a unit eigenvector attaining `vᵀ M v = λ_max(M)`. -/
theorem exists_unit_dotProduct_mulVec_eq_maxEigOn {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    ∃ v : α → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = maxEigOn hM := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEigOn hM
  refine ⟨⇑(hM.eigenvectorBasis i₀), ?_, ?_⟩
  · have hsq : ‖hM.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 i₀]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  · have heig := hM.eigenvalues_eq i₀
    rw [hi₀] at heig
    simpa using heig.symm

/-- Variational Rayleigh characterization of `maxEigOn`. -/
theorem maxEigOn_eq_of_rayleigh {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (c : ℝ)
    (hle : ∀ v : α → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v))
    (hatt : ∃ v : α → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = c) :
    maxEigOn hM = c := by
  apply le_antisymm
  · obtain ⟨v, hv1, hvM⟩ := exists_unit_dotProduct_mulVec_eq_maxEigOn hM
    have h := hle v; rw [hv1, hvM, mul_one] at h; exact h
  · obtain ⟨v, hv1, hvM⟩ := hatt
    have h := dotProduct_mulVec_le_maxEigOn hM v; rw [hv1, hvM, mul_one] at h; exact h

/-- Reindexing a symmetric matrix preserves its largest eigenvalue. -/
theorem maxEig_reindex_eq_maxEigOn {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} [NeZero n] (e : α ≃ Fin n) {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    maxEig (hM.submatrix e.symm) = maxEigOn hM := by
  rw [← maxEigOn_eq_maxEig]
  have hquad : ∀ v : Fin n → ℝ,
      v ⬝ᵥ ((M.submatrix e.symm e.symm) *ᵥ v) = (v ∘ e) ⬝ᵥ (M *ᵥ (v ∘ e)) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hnorm : ∀ v : Fin n → ℝ, v ⬝ᵥ v = (v ∘ e) ⬝ᵥ (v ∘ e) := fun v ↦ by
    simpa [dotProduct] using (Equiv.sum_comp e (fun k ↦ v k * v k)).symm
  apply maxEigOn_eq_of_rayleigh
  · intro v; rw [hquad v, hnorm v]; exact dotProduct_mulVec_le_maxEigOn hM (v ∘ e)
  · obtain ⟨v, hv1, hvM⟩ := exists_unit_dotProduct_mulVec_eq_maxEigOn hM
    have hcomp : (v ∘ e.symm) ∘ e = v := by funext i; simp
    refine ⟨v ∘ e.symm, ?_, ?_⟩
    · rw [hnorm, hcomp, hv1]
    · rw [hquad, hcomp, hvM]

/-- The largest eigenvalue of a real diagonal matrix is the maximum diagonal entry. -/
theorem maxEigOn_diagonal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (d : α → ℝ) :
    maxEigOn (Matrix.isHermitian_diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  apply maxEigOn_eq_of_rayleigh
  · intro v
    have hquad : v ⬝ᵥ (Matrix.diagonal d *ᵥ v) = ∑ i : α, d i * (v i * v i) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (mul_self_nonneg (v i))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    refine ⟨Pi.single i₀ 1, by simp [dotProduct, Pi.single_apply], ?_⟩
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hi₀]

/-- Orthogonal congruence `Q D Qᵀ` (allowing distinct equivalent finite index types) preserves
the largest eigenvalue. -/
theorem maxEigOn_conj_orthogonal {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    (Q : Matrix α β ℝ) {D : Matrix β β ℝ} (hD : D.IsHermitian)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    maxEigOn (show (Q * D * Qᵀ).IsHermitian by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        show Dᵀ = D from by simpa [Matrix.IsHermitian] using hD, Matrix.mul_assoc]) =
      maxEigOn hD := by
  apply maxEigOn_eq_of_rayleigh
  · intro v
    have hquad : v ⬝ᵥ ((Q * D * Qᵀ) *ᵥ v) = (Qᵀ *ᵥ v) ⬝ᵥ (D *ᵥ (Qᵀ *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec]
    have hnorm : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    rw [hquad, ← hnorm]
    exact dotProduct_mulVec_le_maxEigOn hD (Qᵀ *ᵥ v)
  · obtain ⟨u, hu1, huD⟩ := exists_unit_dotProduct_mulVec_eq_maxEigOn hD
    refine ⟨Q *ᵥ u, ?_, ?_⟩
    · rw [← dotProduct_mulVec_transpose_mul, hQtQ, Matrix.one_mulVec, hu1]
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec, huD]

private lemma posSemidef_transpose_mul_self_real {α β : Type*} [Fintype α]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma posSemidef_mul_transpose_self_real {α β : Type*} [Fintype β]
    (A : Matrix α β ℝ) : (A * Aᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

private lemma maxEigOn_transpose_mul_self_le_mul_transpose {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (A : Matrix α β ℝ) :
    maxEigOn (posSemidef_transpose_mul_self_real A).isHermitian ≤
      maxEigOn (posSemidef_mul_transpose_self_real A).isHermitian := by
  set h₁ := (posSemidef_transpose_mul_self_real A).isHermitian
  set h₂ := (posSemidef_mul_transpose_self_real A).isHermitian
  have h₂_nonneg : 0 ≤ maxEigOn h₂ := by
    obtain ⟨i⟩ := ‹Nonempty α›
    exact le_trans ((posSemidef_mul_transpose_self_real A).eigenvalues_nonneg i)
      (eigenvalue_le_maxEigOn h₂ i)
  obtain ⟨v, hv1, hvM⟩ := exists_unit_dotProduct_mulVec_eq_maxEigOn h₁
  set u : α → ℝ := A *ᵥ v
  have hu_norm : u ⬝ᵥ u = maxEigOn h₁ := by
    rw [← dotProduct_mulVec_transpose_mul, hvM]
  rcases eq_or_lt_of_le (hu_norm ▸ dotProduct_self_nonneg u) with hzero | hpos
  · exact hzero ▸ h₂_nonneg
  · have hcs := dotProduct_sq_le_mul (Aᵀ *ᵥ u) v
    have hinner : (Aᵀ *ᵥ u) ⬝ᵥ v = maxEigOn h₁ := by
      rw [dotProduct_transpose_mulVec]; exact hu_norm
    have hquad : (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) = u ⬝ᵥ ((A * Aᵀ) *ᵥ u) := by
      rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
    have hupper := dotProduct_mulVec_le_maxEigOn h₂ u
    rw [hu_norm] at hupper
    rw [hinner, hv1, mul_one, hquad] at hcs
    have hsq : maxEigOn h₁ ^ 2 ≤ maxEigOn h₂ * maxEigOn h₁ := le_trans hcs hupper
    nlinarith

/-- For any real matrix `A`, `λ_max(Aᵀ A) = λ_max(A Aᵀ)`. -/
theorem maxEigOn_transpose_mul_self_eq_mul_transpose {α β : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    (A : Matrix α β ℝ) (h₁ : (Aᵀ * A).IsHermitian) (h₂ : (A * Aᵀ).IsHermitian) :
    maxEigOn h₁ = maxEigOn h₂ := by
  apply le_antisymm
  · exact maxEigOn_transpose_mul_self_le_mul_transpose A
  · simpa [Matrix.transpose_transpose] using maxEigOn_transpose_mul_self_le_mul_transpose Aᵀ

/-! ### Hessian matrix, Jacobian block-row representation, and Kronecker Gram identity -/

/-- Canonical flattened index type for all weight entries `(k, (a, b))` of a `D`-layer network. -/
abbrev WeightIdx (D : ℕ) (dims : ℕ → ℕ) :=
  (k : Fin D) × (Fin (dims (k.val + 1)) × Fin (dims k.val))

/-- Canonical index type `(j, i)` for whitened input–output coordinates `ℝ^(dims 0 × dims D)`. -/
abbrev OutInIdx (D : ℕ) (dims : ℕ → ℕ) :=
  Fin (dims 0) × Fin (dims D)

/-- Vectorization `vec(Δ)` of a weight perturbation tuple `Δ : WeightTuple D dims`. -/
def vec {D : ℕ} {dims : ℕ → ℕ} (Δ : WeightTuple D dims) : WeightIdx D dims → ℝ :=
  fun ⟨k, (a, b)⟩ ↦ Δ k a b

@[simp]
lemma vec_apply {D : ℕ} {dims : ℕ → ℕ} (Δ : WeightTuple D dims) (k : Fin D)
    (a : Fin (dims (k.val + 1))) (b : Fin (dims k.val)) :
    vec Δ ⟨k, (a, b)⟩ = Δ k a b := by rfl

/-- Jacobian block-row matrix `J(W, Sx)` whose block `k` is `(B_k √Sx)ᵀ ⊗ₖ A_k`
(eq. 901 and eq. 953 of `main.tex`). -/
noncomputable def linearNetJacobian {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    Matrix (OutInIdx D dims) (WeightIdx D dims) ℝ :=
  Matrix.of fun (j, i) ⟨k, (a, b)⟩ ↦
    (prefixProd W k * CFC.sqrt Sx) b j * suffixProd W k i a

@[simp]
lemma linearNetJacobian_apply {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (j : Fin (dims 0)) (i : Fin (dims D))
    (k : Fin D) (a : Fin (dims (k.val + 1))) (b : Fin (dims k.val)) :
    linearNetJacobian W Sx (j, i) ⟨k, (a, b)⟩ =
      (prefixProd W k * CFC.sqrt Sx) b j * suffixProd W k i a := by rfl

/-- Parameter-space Gauss–Newton Hessian `H(W, Sx) = J(W, Sx)ᵀ J(W, Sx)` at a global minimum. -/
noncomputable def linearNetHessian {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    Matrix (WeightIdx D dims) (WeightIdx D dims) ℝ :=
  (linearNetJacobian W Sx)ᵀ * linearNetJacobian W Sx

lemma linearNetHessian_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    linearNetHessian W Sx = (linearNetJacobian W Sx)ᵀ * linearNetJacobian W Sx := by rfl

/-- Output–input Gram matrix `G(W, Sx) = J(W, Sx) J(W, Sx)ᵀ` of dimension `d_x d_y × d_x d_y`. -/
noncomputable def gramMatrix {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    Matrix (OutInIdx D dims) (OutInIdx D dims) ℝ :=
  linearNetJacobian W Sx * (linearNetJacobian W Sx)ᵀ

lemma gramMatrix_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    gramMatrix W Sx = linearNetJacobian W Sx * (linearNetJacobian W Sx)ᵀ := by rfl

/-- The parameter-space Hessian `H(W, Sx) = Jᵀ J` is positive semidefinite. -/
theorem linearNetHessian_posSemidef {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    (linearNetHessian W Sx).PosSemidef :=
  posSemidef_transpose_mul_self_real (linearNetJacobian W Sx)

/-- The output–input Gram matrix `G(W, Sx) = J Jᵀ` is positive semidefinite. -/
theorem gramMatrix_posSemidef {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    (gramMatrix W Sx).PosSemidef :=
  posSemidef_mul_transpose_self_real (linearNetJacobian W Sx)

private lemma linearNetJacobian_mulVec_vec {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (Δ : WeightTuple D dims)
    (j : Fin (dims 0)) (i : Fin (dims D)) :
    (linearNetJacobian W Sx *ᵥ vec Δ) (j, i) =
      (∑ k : Fin D, suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx) i j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type,
    linearNetJacobian_apply, vec_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hassoc : suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx =
      suffixProd W k * (Δ k * (prefixProd W k * CFC.sqrt Sx)) := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Quadratic form identity `vec(Δ)ᵀ H(W, Sx) vec(Δ) = ‖∑_k A_k Δ_k B_k √Sx‖_F²`
(eq. 901 and eq. 953 of `main.tex`). -/
theorem linearNetHessian_quadForm {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (Δ : WeightTuple D dims) :
    vec Δ ⬝ᵥ (linearNetHessian W Sx *ᵥ vec Δ) = hessianQuadForm W Sx Δ := by
  rw [linearNetHessian_def, hessianQuadForm_def, dotProduct_mulVec_transpose_mul]
  set J : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ :=
    ∑ k : Fin D, suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx
  calc
    (linearNetJacobian W Sx *ᵥ vec Δ) ⬝ᵥ (linearNetJacobian W Sx *ᵥ vec Δ)
      = ∑ j : Fin (dims 0), ∑ i : Fin (dims D), J i j * J i j := by
        simp only [dotProduct, Fintype.sum_prod_type, linearNetJacobian_mulVec_vec, J]
    _ = (Jᵀ * J).trace := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Trace identity `Tr(H(W, Sx)) = ∑_k Tr(A_kᵀ A_k) Tr(B_k Sx B_kᵀ)` for PSD `Sx`
(eq. 634 of `main.tex`). -/
theorem linearNetHessian_trace {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ} (hSx : Sx.PosSemidef) :
    (linearNetHessian W Sx).trace = linearNetSharpness W Sx := by
  rw [linearNetHessian_def, linearNetSharpness_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set BS := prefixProd W k * CFC.sqrt Sx
  set A := suffixProd W k
  have hL :
      ∑ a : Fin (dims (k.val + 1)), ∑ b : Fin (dims k.val),
        ((linearNetJacobian W Sx)ᵀ * linearNetJacobian W Sx) ⟨k, (a, b)⟩ ⟨k, (a, b)⟩ =
      ∑ a : Fin (dims (k.val + 1)), ∑ b : Fin (dims k.val),
        ∑ j : Fin (dims 0), ∑ i : Fin (dims D), (BS b j * A i a) * (BS b j * A i a) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.transpose_apply, BS, A]
  have hfac :
      ∑ a : Fin (dims (k.val + 1)), ∑ b : Fin (dims k.val),
        ∑ j : Fin (dims 0), ∑ i : Fin (dims D), (BS b j * A i a) * (BS b j * A i a) =
      (∑ a : Fin (dims (k.val + 1)), ∑ i : Fin (dims D), A i a * A i a) *
        (∑ b : Fin (dims k.val), ∑ j : Fin (dims 0), BS b j * BS b j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hB : prefixProd W k * Sx * (prefixProd W k)ᵀ = BS * BSᵀ := by
    calc
      prefixProd W k * Sx * (prefixProd W k)ᵀ
        = prefixProd W k * (CFC.sqrt Sx * (CFC.sqrt Sx)ᵀ) * (prefixProd W k)ᵀ := by
          rw [hSx.sqrt_mul_transpose_sqrt]
      _ = BS * BSᵀ := by simp only [BS, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hL, hfac, hB]
  simp [A, Matrix.mul_apply]

/-- Kronecker sum representation `J Jᵀ = ∑_k ((B_k √Sx)ᵀ (B_k √Sx)) ⊗ₖ (A_k A_kᵀ)`
(Remark, eq. 957 of `main.tex`). -/
theorem jacobian_mul_transpose_eq_sum_kronecker {D : ℕ} {dims : ℕ → ℕ}
    (W : WeightTuple D dims) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    gramMatrix W Sx =
      ∑ k : Fin D,
        ((prefixProd W k * CFC.sqrt Sx)ᵀ * (prefixProd W k * CFC.sqrt Sx)) ⊗ₖ
          (suffixProd W k * (suffixProd W k)ᵀ) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [gramMatrix_def, Matrix.mul_apply]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Matrix.transpose_apply,
    linearNetJacobian_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Spectral radius equivalence `λ_max(H(W, Sx)) = λ_max(G(W, Sx))` (Remark, eq. 957). -/
theorem maxEig_linearNetHessian_eq_kronecker {D : ℕ} {dims : ℕ → ℕ}
    [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (W : WeightTuple D dims) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
      maxEigOn (gramMatrix_posSemidef W Sx).isHermitian :=
  maxEigOn_transpose_mul_self_eq_mul_transpose (linearNetJacobian W Sx)
    (linearNetHessian_posSemidef W Sx).isHermitian (gramMatrix_posSemidef W Sx).isHermitian

/-- Equivalent `Fin`-indexed form of `maxEig_linearNetHessian_eq_kronecker` using `maxEig` and
`Fintype.equivFin`. -/
theorem maxEig_reindex_linearNetHessian_eq_kronecker {D : ℕ} {dims : ℕ → ℕ}
    [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (W : WeightTuple D dims) (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    maxEig ((linearNetHessian_posSemidef W Sx).isHermitian.submatrix
        (Fintype.equivFin (WeightIdx D dims)).symm) =
      maxEig ((gramMatrix_posSemidef W Sx).isHermitian.submatrix
        (Fintype.equivFin (OutInIdx D dims)).symm) := by
  rw [maxEig_reindex_eq_maxEigOn, maxEig_reindex_eq_maxEigOn]
  exact maxEig_linearNetHessian_eq_kronecker W Sx

/-! ### Simultaneous-diagonalization Kronecker eigenvalue lemma -/

/-- If a sum of Kronecker products is simultaneously diagonalized by orthogonal matrices `Rᵀ` and
`L`, its largest eigenvalue equals `max_{(j, i)} ∑_k b k j * a k i`. -/
theorem maxEigOn_sum_kronecker_diag {ι : Type*} [Fintype ι] {d₁ d₂ n₁ n₂ : ℕ}
    [NeZero d₁] [NeZero d₂] [Nonempty (Fin n₁ × Fin n₂)]
    (R : Matrix (Fin d₁) (Fin n₁) ℝ) (L : Matrix (Fin n₂) (Fin d₂) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hLtL : Lᵀ * L = 1) (hLLt : L * Lᵀ = 1)
    (b : ι → Fin d₁ → ℝ) (a : ι → Fin d₂ → ℝ)
    (hG : (∑ k : ι,
      (Rᵀ * Matrix.diagonal (b k) * R) ⊗ₖ (L * Matrix.diagonal (a k) * Lᵀ)).IsHermitian) :
    maxEigOn hG =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin d₁ × Fin d₂ ↦ ∑ k : ι, b k p.1 * a k p.2) := by
  set Q : Matrix (Fin n₁ × Fin n₂) (Fin d₁ × Fin d₂) ℝ := Rᵀ ⊗ₖ L
  set D : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℝ :=
    Matrix.diagonal (fun p : Fin d₁ × Fin d₂ ↦ ∑ k : ι, b k p.1 * a k p.2)
  have hQt : Qᵀ = R ⊗ₖ Lᵀ := by ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [Q]
  have hQtQ : Qᵀ * Q = 1 := by
    rw [hQt, ← Matrix.mul_kronecker_mul, hRRt, hLtL, Matrix.one_kronecker_one]
  have hQQt : Q * Qᵀ = 1 := by
    rw [hQt, ← Matrix.mul_kronecker_mul, hRtR, hLLt, Matrix.one_kronecker_one]
  have hconj :
      (∑ k : ι, (Rᵀ * Matrix.diagonal (b k) * R) ⊗ₖ (L * Matrix.diagonal (a k) * Lᵀ)) =
        Q * D * Qᵀ := by
    have hterm : ∀ k : ι,
        (Rᵀ * Matrix.diagonal (b k) * R) ⊗ₖ (L * Matrix.diagonal (a k) * Lᵀ) =
          Q * Matrix.diagonal (fun p : Fin d₁ × Fin d₂ ↦ b k p.1 * a k p.2) * Qᵀ := fun k ↦ by
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
        hQt]
    calc
      _ = ∑ k : ι, Q * Matrix.diagonal (fun p : Fin d₁ × Fin d₂ ↦ b k p.1 * a k p.2) * Qᵀ :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (∑ k : ι, Q * Matrix.diagonal (fun p : Fin d₁ × Fin d₂ ↦ b k p.1 * a k p.2)) * Qᵀ := by
          rw [Matrix.sum_mul]
      _ = Q * (∑ k : ι, Matrix.diagonal (fun p : Fin d₁ × Fin d₂ ↦ b k p.1 * a k p.2)) * Qᵀ := by
          rw [Matrix.mul_sum]
      _ = Q * D * Qᵀ := by
          congr 2; ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [D, Matrix.sum_apply, Matrix.diagonal_apply]
  have hconj_eq : maxEigOn hG = maxEigOn (show (Q * D * Qᵀ).IsHermitian by rwa [← hconj]) := by
    congr 1
  rw [hconj_eq, maxEigOn_conj_orthogonal Q (Matrix.isHermitian_diagonal _) hQtQ hQQt,
    maxEigOn_diagonal]

/-! ### Spectral square root and balanced-network product helpers -/

private lemma conj_diag_mul_conj_diag {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (u v : Fin d → ℝ) :
    (Q * Matrix.diagonal u * Qᵀ) * (Q * Matrix.diagonal v * Qᵀ) =
      Q * Matrix.diagonal (fun i ↦ u i * v i) * Qᵀ := by
  calc
    _ = Q * Matrix.diagonal u * (Qᵀ * Q) * Matrix.diagonal v * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal u * Matrix.diagonal v) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

private lemma smul_conj_diag {n d : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin d) ℝ) (v : Fin d → ℝ) :
    c • (Q * Matrix.diagonal v * Qᵀ) = Q * Matrix.diagonal (fun i ↦ c * v i) * Qᵀ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, mul_assoc, mul_left_comm]

private lemma posSemidef_conj_diagonal {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Q * Matrix.diagonal v * Qᵀ).PosSemidef := by
  have hfac : Q * Matrix.diagonal v * Qᵀ =
      (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i))) *
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hsq : Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (v i)) = Matrix.diagonal v := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hv i)
    calc
      Q * Matrix.diagonal v * Qᵀ
        = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (v i))) * Qᵀ := by rw [hsq]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hfac]
  exact posSemidef_mul_transpose_self_real _

private lemma sqrt_conj_diagonal {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) :
    CFC.sqrt (Q * Matrix.diagonal v * Qᵀ) =
      Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ := by
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_conj_diagonal Q v hv).nonneg
    (posSemidef_conj_diagonal Q _ fun i ↦ Real.sqrt_nonneg _).nonneg,
    conj_diag_mul_conj_diag Q hQtQ]
  have hsq : (fun i ↦ Real.sqrt (v i) * Real.sqrt (v i)) = v :=
    funext fun i ↦ Real.mul_self_sqrt (hv i)
  rw [hsq]

private lemma inv_conj_diagonal {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (v : Fin d → ℝ) (hv : ∀ i, v i ≠ 0) :
    (Q * Matrix.diagonal v * Qᵀ)⁻¹ = Q * Matrix.diagonal (fun i ↦ (v i)⁻¹) * Qᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [conj_diag_mul_conj_diag Q hQtQ]
  have h1 : (fun i ↦ v i * (v i)⁻¹) = fun _ ↦ (1 : ℝ) := funext fun i ↦ mul_inv_cancel₀ (hv i)
  rw [h1, Matrix.diagonal_one, Matrix.mul_one, hQQt]

private lemma trace_conj_diagonal {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (v : Fin d → ℝ) :
    (Q * Matrix.diagonal v * Qᵀ).trace = ∑ i : Fin d, v i := by
  rw [Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_conj_diagonal_pos {n d : ℕ} [NeZero d]
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hM : M = Q * Matrix.diagonal v * Qᵀ) : 0 < M.trace := by
  rw [hM, trace_conj_diagonal Q hQtQ]
  exact Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty

private lemma conj_diag_sqrt_and_inv {n d : ℕ}
    (Q : Matrix (Fin n) (Fin d) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hM : M = Q * Matrix.diagonal v * Qᵀ) :
    CFC.sqrt M = Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ ∧
      (CFC.sqrt M)⁻¹ = Q * Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) * Qᵀ ∧
      (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 ∧
      CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
  have hsqrt : CFC.sqrt M = Q * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Qᵀ := by
    rw [hM]; exact sqrt_conj_diagonal Q hQtQ v (fun i ↦ (hv i).le)
  have hinv : (CFC.sqrt M)⁻¹ = Q * Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) * Qᵀ := by
    rw [hsqrt]
    exact inv_conj_diagonal Q hQtQ hQQt _ fun i ↦ (Real.sqrt_pos.mpr (hv i)).ne'
  have hmul₁ : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := by
    rw [hinv, hsqrt, conj_diag_mul_conj_diag Q hQtQ]
    simp [funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hv i)).ne', hQQt]
  have hmul₂ : CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
    rw [hinv, hsqrt, conj_diag_mul_conj_diag Q hQtQ]
    simp [funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hv i)).ne', hQQt]
  exact ⟨hsqrt, hinv, hmul₁, hmul₂⟩

private def stdFrame (n d : ℕ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private lemma stdFrame_mul_diagonal_mul_transpose {n d : ℕ} (σ : Fin d → ℝ) :
    stdFrame n d * Matrix.diagonal σ * (stdFrame n d)ᵀ =
      Matrix.diagonal (fun i : Fin n ↦ if h : i.val < d then σ ⟨i.val, h⟩ else 0) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, stdFrame,
    Matrix.of_apply, mul_ite, mul_zero, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hi : i₁.val < d
  · rw [Finset.sum_eq_single ⟨i₁.val, hi⟩]
    · by_cases hij : i₁ = i₂
      · subst hij; simp [hi]
      · simp [hij, show i₂.val ≠ i₁.val from fun h ↦ hij (Fin.ext h.symm)]
    · intro j _ hj; simp [show i₁.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_cases hij : i₁ = i₂
      · subst hij; simp [hi]
      · simp [hij]
    · intro j _; simp [show i₁.val ≠ j.val from fun h ↦ hi (h ▸ j.isLt)]

private lemma exists_orthogonal_extension {n d : ℕ} (L : Matrix (Fin n) (Fin d) ℝ)
    (hLtL : Lᵀ * L = 1) :
    d ≤ n ∧ ∃ O : Matrix (Fin n) (Fin n) ℝ,
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ O * stdFrame n d = L := by
  let col : Fin d → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ L i j
  have hcol : Orthonormal ℝ col := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hdot : (col j₂).ofLp ⬝ᵥ star (col j₁).ofLp = (Lᵀ * L) j₁ j₂ := by
      simp only [col, star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hLtL, Matrix.one_apply]
  have hd_le : d ≤ n := by
    simpa [finrank_euclideanSpace_fin] using hcol.linearIndependent.fintype_card_le_finrank
  refine ⟨hd_le, ?_⟩
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if h : j.val < d then col ⟨j.val, h⟩ else 0
  let s : Set (Fin n) := {j | j.val < d}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have h1 : v j₁ = col ⟨j₁.val, hj₁⟩ := dite_eq_left hj₁
    have h2 : v j₂ = col ⟨j₂.val, hj₂⟩ := dite_eq_left hj₂
    simp only [Set.domRestrict_apply, h1, h2, Subtype.mk.injEq]
    simpa [Fin.ext_iff] using (orthonormal_iff_ite.mp hcol) ⟨j₁.val, hj₁⟩ ⟨j₂.val, hj₂⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  refine ⟨Matrix.of fun i j ↦ (b j).ofLp i, ?_, ?_, ?_⟩
  · ext j₁ j₂
    have horth := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [dotProduct, mul_comm] using horth
  · ext i₁ i₂
    let e₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₁ 1)
    let e₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₂ 1)
    have hin₁ : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ e₁ x = x.ofLp i₁ := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₁, dotProduct, Pi.single_apply]
    have hin₂ : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x e₂ = x.ofLp i₂ := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₂, dotProduct, Pi.single_apply]
    have hsum := b.sum_inner_mul_inner e₁ e₂
    have he12 : inner ℝ e₁ e₂ = if i₁ = i₂ then (1 : ℝ) else 0 := by
      rw [hin₁]; dsimp only [e₂]; simp [Pi.single_apply]
    rw [he12] at hsum
    simp_rw [hin₁, hin₂] at hsum
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hsum
  · ext i j
    simp only [Matrix.mul_apply, stdFrame, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    let k₀ : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : k₀ ∈ s := j.isLt
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hb k₀ hk₀]
      simp [v, k₀, col, j.isLt]
    · intro k _ hk; exact ite_eq_right_iff.mpr fun hval ↦ (hk (Fin.ext hval)).elim
    · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma suffixProdAux_eq_one_of_eq {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {m : ℕ} (hm : m = D) (hle : m ≤ D) :
    suffixProdAux W m hle =
      castCols (congrArg dims hm.symm) (1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) := by
  subst hm; simp [suffixProdAux_self]

private lemma castCols_one_mul {m n k : ℕ} (h : m = n) (X : Matrix (Fin m) (Fin k) ℝ) :
    castCols h.symm (1 : Matrix (Fin n) (Fin n) ℝ) * X = castRows h X := by
  subst h; simp

private lemma prefixProdAux_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    ∀ (k : ℕ), 1 ≤ k → (hkD : k < D) →
      prefixProdAux (transformBoundaryWeights hD P Q W) k (Nat.le_of_lt hkD) =
        prefixProdAux W k (Nat.le_of_lt hkD) * Q := by
  intro k hk1 hkD
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one]
      exact transformBoundaryWeights_zero hD P Q W
    · simp only [prefixProdAux_succ]
      rw [transformBoundaryWeights_mid hD P Q W m hm_pos hkD, ih hm_pos (by omega),
        Matrix.mul_assoc]

private lemma suffixProdAux_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    ∀ (k : ℕ), 1 ≤ k → (hkD : k < D) →
      suffixProdAux (transformBoundaryWeights hD P Q W) k (Nat.le_of_lt hkD) =
        P * suffixProdAux W k (Nat.le_of_lt hkD) := by
  intro k hk1 hkD
  induction hd : D - k generalizing k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · have hk_eq : k = D - 1 := by omega
      subst hk_eq
      rw [suffixProdAux_lt _ hkD, suffixProdAux_lt _ hkD,
        suffixProdAux_eq_one_of_eq _ (Nat.sub_add_cancel (by omega : 1 ≤ D)) hkD,
        suffixProdAux_eq_one_of_eq _ (Nat.sub_add_cancel (by omega : 1 ≤ D)) hkD,
        castCols_one_mul (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D))),
        castCols_one_mul (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))]
      exact transformBoundaryWeights_last hD P Q W
    · have hlt2 : k + 1 < D := by omega
      rw [suffixProdAux_lt _ hkD, suffixProdAux_lt _ hkD,
        transformBoundaryWeights_mid hD P Q W k hk1 hlt2,
        ih (k + 1) (by omega) hlt2 (by omega), Matrix.mul_assoc]

private lemma networkMap_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    networkMap (transformBoundaryWeights hD P Q W) = P * networkMap W * Q := by
  have h1 : 1 ≤ D - 1 := by omega
  have hlt : D - 1 < D := by omega
  rw [← suffixProdAux_mul_prefixProdAux (transformBoundaryWeights hD P Q W) (D - 1)
      (Nat.le_of_lt hlt),
    ← suffixProdAux_mul_prefixProdAux W (D - 1) (Nat.le_of_lt hlt),
    suffixProdAux_transformBoundaryWeights hD P Q W (D - 1) h1 hlt,
    prefixProdAux_transformBoundaryWeights hD P Q W (D - 1) h1 hlt]
  simp only [Matrix.mul_assoc]

private lemma prefixProdAux_balancedWeights {D d : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin d) ℝ) (σ : Fin d → ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ) (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) :
    let s := ∑ i : Fin d, σ i
    let cMid := s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
    let cFirst :=
      s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))
    ∀ (k : ℕ), 1 ≤ k → (hkD : k < D) →
      prefixProdAux (balancedWeights hD cL cR L σ R U) k (Nat.le_of_lt hkD) =
        (cFirst * cMid ^ (k - 1)) • (U k * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
  intro s cMid cFirst k hk1 hkD
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one, Nat.sub_self, pow_zero,
        mul_one]
      exact balancedWeights_zero hD cL cR L σ R U
    · simp only [prefixProdAux_succ]
      rw [balancedWeights_mid hD cL cR L σ R U m hm_pos hkD, ih hm_pos (by omega)]
      have hUm : (U m)ᵀ * U m = 1 := hU m hm_pos (by omega)
      have hexp : m = (m - 1) + 1 := by omega
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U m)ᵀ, hUm, Matrix.one_mul, Nat.add_sub_cancel]
      congr 1
      change cFirst * cMid ^ (m - 1) * cMid = cFirst * cMid ^ m
      conv_rhs => rw [hexp, pow_succ]
      ring

private lemma suffixProdAux_balancedWeights {D d : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin d) ℝ) (σ : Fin d → ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ) (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) :
    let s := ∑ i : Fin d, σ i
    let cLast :=
      s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))
    let cMid := s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
    ∀ (k : ℕ), 1 ≤ k → (hkD : k < D) →
      suffixProdAux (balancedWeights hD cL cR L σ R U) k (Nat.le_of_lt hkD) =
        (cLast * cMid ^ (D - 1 - k)) •
          (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U k)ᵀ) := by
  intro s cLast cMid k hk1 hkD
  induction hd : D - k generalizing k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · have hk_eq : k = D - 1 := by omega
      subst hk_eq
      rw [suffixProdAux_lt _ hkD,
        suffixProdAux_eq_one_of_eq _ (Nat.sub_add_cancel (by omega : 1 ≤ D)) hkD,
        castCols_one_mul (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D))),
        balancedWeights_last hD cL cR L σ R U, Nat.sub_self, pow_zero, mul_one]
    · have hlt2 : k + 1 < D := by omega
      rw [suffixProdAux_lt _ hkD, balancedWeights_mid hD cL cR L σ R U k hk1 hlt2,
        ih (k + 1) (by omega) hlt2 (by omega)]
      have hUk1 : (U (k + 1))ᵀ * U (k + 1) = 1 := hU (k + 1) (by omega) hlt2
      have hexp : D - 1 - k = (D - 1 - (k + 1)) + 1 := by omega
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U (k + 1))ᵀ, hUk1, Matrix.one_mul]
      congr 1
      change cMid * (cLast * cMid ^ (D - 1 - (k + 1))) = cLast * cMid ^ (D - 1 - k)
      rw [hexp, pow_succ]; ring

private lemma rpow_triple_pow {s cL cR a b c : ℝ} (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR)
    (n : ℕ) :
    (s ^ a * cL ^ b * cR ^ c) ^ n =
      s ^ (a * (n : ℝ)) * cL ^ (b * (n : ℝ)) * cR ^ (c * (n : ℝ)) := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hcL.le, ← Real.rpow_mul hcR.le]

private lemma rpow_triple_mul {s cL cR a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (s ^ a₁ * cL ^ b₁ * cR ^ c₁) * (s ^ a₂ * cL ^ b₂ * cR ^ c₂) =
      s ^ (a₁ + a₂) * cL ^ (b₁ + b₂) * cR ^ (c₁ + c₂) := by
  rw [Real.rpow_add hs, Real.rpow_add hcL, Real.rpow_add hcR]; ring

private lemma rpow_cMid_pow {D n : ℕ} {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ n =
      s ^ ((1 : ℝ) / (D : ℝ) * (n : ℝ)) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ)) * (n : ℝ)) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)) * (n : ℝ)) := by
  rw [Real.mul_rpow hcL.le hcR.le, ← mul_assoc, rpow_triple_pow hs hcL hcR]

private lemma rpow_prod_balanced_total {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))) *
      (s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))) *
      (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ (D - 2) = 1 := by
  have hDne : (D : ℝ) ≠ 0 := by positivity
  rw [rpow_cMid_pow hs hcL hcR, rpow_triple_mul hs hcL hcR, rpow_triple_mul hs hcL hcR,
    Nat.cast_sub hD, Nat.cast_ofNat]
  rw [show -((D : ℝ) - 2) / (2 * (D : ℝ)) + -((D : ℝ) - 2) / (2 * (D : ℝ)) +
      (1 : ℝ) / (D : ℝ) * ((D : ℝ) - 2) = 0 by field_simp; ring,
    show ((D : ℝ) - 1) / (2 * (D : ℝ)) + -(1 : ℝ) / (2 * (D : ℝ)) +
      -(1 : ℝ) / (2 * (D : ℝ)) * ((D : ℝ) - 2) = 0 by field_simp; ring,
    show -(1 : ℝ) / (2 * (D : ℝ)) + ((D : ℝ) - 1) / (2 * (D : ℝ)) +
      -(1 : ℝ) / (2 * (D : ℝ)) * ((D : ℝ) - 2) = 0 by field_simp; ring]
  simp

private lemma rpow_sq_last_prefix {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    ((s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))) *
      (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ (D - 2)) ^ 2 =
      s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ (-((D : ℝ) - 1) / (D : ℝ)) *
        cR ^ ((1 : ℝ) / (D : ℝ)) := by
  have hDne : (D : ℝ) ≠ 0 := by positivity
  rw [rpow_cMid_pow hs hcL hcR, rpow_triple_mul hs hcL hcR, rpow_triple_pow hs hcL hcR,
    Nat.cast_sub hD, Nat.cast_ofNat]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> (congr 1; field_simp; ring)

private lemma rpow_sq_first_suffix {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    ((s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))) *
      (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ (D - 2)) ^ 2 =
      s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) *
        cR ^ (-((D : ℝ) - 1) / (D : ℝ)) := by
  have h := rpow_sq_last_prefix hD hs hcR hcL
  rw [mul_comm cR cL] at h
  convert h using 1 <;> ring

private lemma rpow_sq_mid_prod {D k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    ((s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))) *
      (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ (k - 1)) ^ 2 *
    ((s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))) *
      (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) ^ (D - 2 - k)) ^ 2 =
      s ^ (-(2 : ℝ) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
  have hD3 : 3 ≤ D := by omega
  have hDne : (D : ℝ) ≠ 0 := by positivity
  have hsum : (k - 1) + (D - 2 - k) = D - 3 := by omega
  set cMid := s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
  rw [show ∀ a b x y : ℝ, (a * x) ^ 2 * (b * y) ^ 2 = (a * b * (x * y)) ^ 2 from
      fun _ _ _ _ ↦ by ring,
    ← pow_add, hsum, rpow_cMid_pow hs hcL hcR, rpow_triple_mul hs hcL hcR,
    rpow_triple_mul hs hcL hcR, rpow_triple_pow hs hcL hcR, Nat.cast_sub hD3, Nat.cast_ofNat,
    Real.mul_rpow hcL.le hcR.le, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> (congr 1; field_simp; ring)

private lemma networkMap_balancedWeights {D d : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : Matrix (Fin (dims D)) (Fin d) ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) [NeZero d]
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) :
    networkMap (balancedWeights hD cL cR L σ R U) = L * Matrix.diagonal σ * R := by
  have hs_pos : 0 < ∑ i : Fin d, σ i := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have hlt : D - 1 < D := by omega
  have h1 : 1 ≤ D - 1 := by omega
  rw [← suffixProdAux_mul_prefixProdAux _ (D - 1) (Nat.le_of_lt hlt),
    suffixProdAux_balancedWeights hD cL cR L σ R U hU (D - 1) h1 hlt,
    prefixProdAux_balancedWeights hD cL cR L σ R U hU (D - 1) h1 hlt,
    Nat.sub_self, pow_zero, mul_one, show D - 1 - 1 = D - 2 by omega]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U (D - 1))ᵀ, hU (D - 1) h1 hlt, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
    show (fun i ↦ Real.sqrt (σ i) * Real.sqrt (σ i)) = σ from
      funext fun i ↦ Real.mul_self_sqrt (hσ i).le]
  trans (1 : ℝ) • (L * (Matrix.diagonal σ * R))
  · congr 1
    conv_rhs => rw [← rpow_prod_balanced_total hD hs_pos hcL hcR]
    ring
  · exact one_smul ℝ _

private lemma sum_fin_split_ends {D : ℕ} (hD : 2 ≤ D) (f : Fin D → ℝ) (c : ℝ)
    (hmid : ∀ k : Fin D, 0 < k.val → k.val + 1 < D → f k = c) :
    ∑ k : Fin D, f k = f ⟨0, by omega⟩ + ((D : ℝ) - 2) * c + f ⟨D - 1, by omega⟩ := by
  have hne : (⟨0, by omega⟩ : Fin D) ≠ ⟨D - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  set sEnds : Finset (Fin D) := {⟨0, by omega⟩, ⟨D - 1, by omega⟩}
  rw [← Finset.sum_sdiff (Finset.subset_univ sEnds)]
  have hsEnds : ∑ k ∈ sEnds, f k = f ⟨0, by omega⟩ + f ⟨D - 1, by omega⟩ := by
    simp [sEnds, Finset.sum_pair hne]
  have hmid_sum : ∑ k ∈ Finset.univ \ sEnds, f k = ((D : ℝ) - 2) * c := by
    rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hne, nsmul_eq_mul,
      Nat.cast_sub hD, Nat.cast_ofNat]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, sEnds, not_or] at hk
    exact hmid k (by by_contra h; exact hk.1 (by ext; simp; omega))
      (by by_contra h; exact hk.2 (by ext; simp; omega))
  rw [hsEnds, hmid_sum]; ring

private lemma prefixProd_balanced_gram {D d : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin d) ℝ) (σ : Fin d → ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ) (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (lamX : Fin d → ℝ) (hRRt : R * Rᵀ = 1) (hlamX : ∀ j, 0 < lamX j) (hσ : ∀ i, 0 < σ i)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1)
    (hsqrtSx : CFC.sqrt Sx = Rᵀ * Matrix.diagonal (fun j ↦ Real.sqrt (lamX j)) * R)
    (hinvMul : (CFC.sqrt Sx)⁻¹ * CFC.sqrt Sx = 1) :
    let W := transformBoundaryWeights hD P (CFC.sqrt Sx)⁻¹ (balancedWeights hD cL cR L σ R U)
    let s := ∑ i : Fin d, σ i
    let cMid := s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
    let cFirst :=
      s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))
    ∀ k : Fin D,
      (prefixProd W k * CFC.sqrt Sx)ᵀ * (prefixProd W k * CFC.sqrt Sx) =
        Rᵀ * Matrix.diagonal
          (fun j ↦ if k.val = 0 then lamX j else (cFirst * cMid ^ (k.val - 1)) ^ 2 * σ j) *
          R := by
  intro W s cMid cFirst k
  by_cases hk0 : k.val = 0
  · rcases k with ⟨kv, hklt⟩; dsimp at hk0; subst hk0
    simp only [↓reduceIte, prefixProd_def, prefixProdAux_zero, Matrix.one_mul, hsqrtSx,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have h := conj_diag_mul_conj_diag Rᵀ (by simpa using hRRt)
      (fun j ↦ Real.sqrt (lamX j)) (fun j ↦ Real.sqrt (lamX j))
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc] at h ⊢
    rw [h, show (fun j ↦ Real.sqrt (lamX j) * Real.sqrt (lamX j)) = lamX from
      funext fun j ↦ Real.mul_self_sqrt (hlamX j).le]
  · have hk1 : 1 ≤ k.val := by omega
    have hpref : prefixProd W k * CFC.sqrt Sx = (cFirst * cMid ^ (k.val - 1)) •
        (U k.val * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
      rw [prefixProd_def, prefixProdAux_transformBoundaryWeights hD _ _
          (balancedWeights hD cL cR L σ R U) k.val hk1 k.isLt,
        Matrix.mul_assoc, hinvMul, Matrix.mul_one]
      exact prefixProdAux_balancedWeights hD cL cR L σ R U hU k.val hk1 k.isLt
    rw [hpref]
    simp only [hk0, ↓reduceIte, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U k.val)ᵀ, hU k.val hk1 k.isLt, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
      show (fun i ↦ Real.sqrt (σ i) * Real.sqrt (σ i)) = σ from
        funext fun i ↦ Real.mul_self_sqrt (hσ i).le,
      ← sq, ← Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc Rᵀ]
    simpa [Matrix.transpose_transpose] using
      smul_conj_diag ((cFirst * cMid ^ (k.val - 1)) ^ 2) Rᵀ σ

private lemma sup_prod_affine {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (C B : α → ℝ) (g : β → ℝ) (hC : ∀ j, 0 ≤ C j) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : α × β ↦ C p.1 * g p.2 + B p.1) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : α ↦ C j * Finset.univ.sup' Finset.univ_nonempty g + B j) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p _
    calc
      C p.1 * g p.2 + B p.1
        ≤ C p.1 * Finset.univ.sup' Finset.univ_nonempty g + B p.1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ p.2))
            (hC p.1)) le_rfl
      _ ≤ _ := Finset.le_sup' (fun j : α ↦ C j * Finset.univ.sup' Finset.univ_nonempty g + B j)
          (Finset.mem_univ p.1)
  · rw [Finset.sup'_le_iff]
    intro j _
    calc
      C j * Finset.univ.sup' Finset.univ_nonempty g + B j = C j * g i₀ + B j := by rw [hi₀]
      _ ≤ _ := Finset.le_sup' (fun p : α × β ↦ C p.1 * g p.2 + B p.1)
          (Finset.mem_univ (j, i₀))

private lemma maxEigOn_balanced_gram {D d n₂ : ℕ} (hD : 2 ≤ D) [NeZero d] [NeZero n₂]
    {dims : ℕ → ℕ} [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (L : Matrix (Fin (dims D)) (Fin d) ℝ) (σ : Fin d → ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ) (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (Q : Matrix (Fin (dims D)) (Fin n₂) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (lamX : Fin d → ℝ) (hlamX : ∀ j, 0 < lamX j) (hσ : ∀ i, 0 < σ i)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1)
    (hsqrtSx : CFC.sqrt Sx = Rᵀ * Matrix.diagonal (fun j ↦ Real.sqrt (lamX j)) * R)
    (hinvMul : (CFC.sqrt Sx)⁻¹ * CFC.sqrt Sx = 1)
    (g : Fin n₂ → ℝ)
    (hPL : (P * L) * Matrix.diagonal σ * (P * L)ᵀ = Q * Matrix.diagonal g * Qᵀ) :
    let W := transformBoundaryWeights hD P (CFC.sqrt Sx)⁻¹ (balancedWeights hD cL cR L σ R U)
    let s := ∑ i : Fin d, σ i
    let gMax := Finset.univ.sup' Finset.univ_nonempty g
    maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦
        (((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) * gMax +
          s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ (-((D : ℝ) - 1) / (D : ℝ)) *
            cR ^ ((1 : ℝ) / (D : ℝ))) * σ j +
        s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) *
          cR ^ (-((D : ℝ) - 1) / (D : ℝ)) * gMax * lamX j := by
  intro W s gMax
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  set cLast : ℝ :=
    s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
      cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))
  set cMid : ℝ := s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
  set cFirst : ℝ :=
    s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
      cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))
  set b : Fin D → Fin d → ℝ := fun k j ↦
    if k.val = 0 then lamX j else (cFirst * cMid ^ (k.val - 1)) ^ 2 * σ j
  set a : Fin D → Fin n₂ → ℝ := fun k i ↦
    if k.val + 1 = D then 1 else (cLast * cMid ^ (D - 2 - k.val)) ^ 2 * g i
  have hB_diag := prefixProd_balanced_gram hD P Sx cL cR L σ R U lamX
    hRRt hlamX hσ hU hsqrtSx hinvMul
  have hA_diag : ∀ k : Fin D, suffixProd W k * (suffixProd W k)ᵀ =
    Q * Matrix.diagonal (a k) * Qᵀ := by
    intro k
    by_cases hklast : k.val + 1 = D
    · have hmul : suffixProd W k * (suffixProd W k)ᵀ = 1 := by
        rw [suffixProd_def, suffixProdAux_eq_one_of_eq W hklast k.isLt]
        generalize hm : k.val + 1 = m at hklast ⊢
        subst hklast; simp
      simp [a, hmul, hklast, hQQt]
    · have hlt : k.val + 1 < D := by omega
      have h1 : 1 ≤ k.val + 1 := by omega
      have hsuff : suffixProd W k =
          (cLast * cMid ^ (D - 2 - k.val)) •
            ((P * L) * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U (k.val + 1))ᵀ) := by
        dsimp only [cLast, cMid, s]
        rw [suffixProd_def,
          suffixProdAux_transformBoundaryWeights hD _ _ (balancedWeights hD cL cR L σ R U)
            (k.val + 1) h1 hlt,
          suffixProdAux_balancedWeights hD cL cR L σ R U hU (k.val + 1) h1 hlt,
          show D - 1 - (k.val + 1) = D - 2 - k.val by omega]
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
      rw [hsuff]
      simp only [a, hklast, ↓reduceIte, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U (k.val + 1))ᵀ, hU (k.val + 1) h1 hlt, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        show (fun i ↦ Real.sqrt (σ i) * Real.sqrt (σ i)) = σ from
          funext fun i ↦ Real.mul_self_sqrt (hσ i).le,
        ← sq, show P * (L * (Matrix.diagonal σ * (Lᵀ * Pᵀ))) =
          (P * L) * Matrix.diagonal σ * (P * L)ᵀ by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc], hPL]
      simpa [Matrix.mul_assoc] using smul_conj_diag ((cLast * cMid ^ (D - 2 - k.val)) ^ 2) Q g
  have hG_eq : gramMatrix W Sx =
      ∑ k : Fin D, (Rᵀ * Matrix.diagonal (b k) * R) ⊗ₖ (Q * Matrix.diagonal (a k) * Qᵀ) := by
    rw [jacobian_mul_transpose_eq_sum_kronecker]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_diag k, hA_diag k]
  rw [maxEig_linearNetHessian_eq_kronecker]
  have hG_herm : (∑ k : Fin D,
      (Rᵀ * Matrix.diagonal (b k) * R) ⊗ₖ (Q * Matrix.diagonal (a k) * Qᵀ)).IsHermitian := by
    rw [← hG_eq]; exact (gramMatrix_posSemidef W Sx).isHermitian
  have hmax_eq : maxEigOn (gramMatrix_posSemidef W Sx).isHermitian = maxEigOn hG_herm := by
    congr 1
  rw [hmax_eq, maxEigOn_sum_kronecker_diag R Q hRtR hRRt hQtQ hQQt b a hG_herm]
  set C : Fin d → ℝ := fun j ↦
    ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) * σ j +
      s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) *
        cR ^ (-((D : ℝ) - 1) / (D : ℝ)) * lamX j
  set B : Fin d → ℝ := fun j ↦
    s ^ (((D : ℝ) - 2) / (D : ℝ)) * cL ^ (-((D : ℝ) - 1) / (D : ℝ)) *
      cR ^ ((1 : ℝ) / (D : ℝ)) * σ j
  have hsum_eval : ∀ p : Fin d × Fin n₂,
      ∑ k : Fin D, b k p.1 * a k p.2 = C p.1 * g p.2 + B p.1 := by
    intro p
    rw [sum_fin_split_ends hD (fun k ↦ b k p.1 * a k p.2)
      (s ^ (-(2 : ℝ) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) * σ p.1 * g p.2)]
    · have h0ne : (0 : ℕ) + 1 ≠ D := by omega
      have hDne0 : D - 1 ≠ 0 := by omega
      have hDsub1 : D - 1 + 1 = D := by omega
      have hDsub2 : D - 1 - 1 = D - 2 := by omega
      simp only [b, a, C, B, ↓reduceIte, h0ne, hDne0, hDsub1, hDsub2, Nat.sub_zero, mul_one]
      rw [rpow_sq_first_suffix hD hs_pos hcL hcR, rpow_sq_last_prefix hD hs_pos hcL hcR]; ring
    · intro k hk0 hk1
      simp only [b, a, show k.val ≠ 0 by omega, show k.val + 1 ≠ D by omega, ↓reduceIte]
      have hmid := rpow_sq_mid_prod (by omega : 1 ≤ k.val) hk1 hs_pos hcL hcR
      calc
        _ = ((cFirst * cMid ^ (k.val - 1)) ^ 2 * (cLast * cMid ^ (D - 2 - k.val)) ^ 2) *
              σ p.1 * g p.2 := by ring
        _ = _ := by rw [hmid]
  have hD2 : (0 : ℝ) ≤ (D : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hD)
  rw [show (fun p : Fin d × Fin n₂ ↦ ∑ k : Fin D, b k p.1 * a k p.2) =
      fun p : Fin d × Fin n₂ ↦ C p.1 * g p.2 + B p.1 from funext hsum_eval,
    sup_prod_affine C B g]
  · exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by dsimp only [C, B, gMax]; ring
  · exact fun j ↦ by
      have := (hσ j).le; have := (hlamX j).le; dsimp only [C]; positivity

/-! ### Theorem 3 (`theo:max_eig`): exact repairs and aligned-maximizer closed form -/

/-- Exact repair of Theorem 3, eq. (886) (`theo:max_eig`, `main.tex:883-889`): under the
simultaneous-commutation assumptions `Sx = Rᵀ Λ_x R`, `Seps = L Λ_ε Lᵀ`, and
`√Seps V √Sx = L S R`, the minimal-fluctuation SGD weights
`W := sgdSolutionWeights hD Sx Seps L σ R U` realize `networkMap W = V` and have exact largest
Hessian eigenvalue given by the maximum over `j` below (removing the stray `Λ_x⁻¹` factor and
preserving the coupled maximization over `j`). -/
theorem theorem_max_eig_sgd_exact {D d : ℕ} (hD : 2 ≤ D) [NeZero d] {dims : ℕ → ℕ}
    [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ)
    (lamX lamEps σ : Fin d → ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hLtL : Lᵀ * L = 1) (hLLt : L * Lᵀ = 1)
    (hlamX : ∀ j, 0 < lamX j) (hlamEps : ∀ i, 0 < lamEps i) (hσ : ∀ i, 0 < σ i)
    (hSx : Sx = Rᵀ * Matrix.diagonal lamX * R)
    (hSeps : Seps = L * Matrix.diagonal lamEps * Lᵀ)
    (hV : CFC.sqrt Seps * V * CFC.sqrt Sx = L * Matrix.diagonal σ * R)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) :
    let W := sgdSolutionWeights hD Sx Seps L σ R U
    let s := ∑ i : Fin d, σ i
    let maxRatio := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ σ i / lamEps i)
    let trEps := Seps.trace
    let trX := Sx.trace
    networkMap W = V ∧
      maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦
          (((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
              maxRatio +
            s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
              trX ^ ((1 : ℝ) / (D : ℝ))) * σ j +
          s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
            trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamX j := by
  intro W s maxRatio trEps trX
  have htrX_pos : 0 < trX := trace_conj_diagonal_pos Rᵀ (by simpa using hRRt) lamX hlamX hSx
  have htrEps_pos : 0 < trEps := trace_conj_diagonal_pos L hLtL lamEps hlamEps hSeps
  obtain ⟨hsqrtSx, _, hinvSqrtSx_mul, hmul_invSqrtSx⟩ :=
    conj_diag_sqrt_and_inv Rᵀ (by simpa using hRRt) (by simpa using hRtR) lamX hlamX hSx
  obtain ⟨_, hinvSqrtSeps, hinvSqrtSeps_mul, _⟩ :=
    conj_diag_sqrt_and_inv L hLtL hLLt lamEps hlamEps hSeps
  set W0 := balancedWeights hD trEps trX L σ R U
  have hW_eq : W = transformBoundaryWeights hD (CFC.sqrt Seps)⁻¹ (CFC.sqrt Sx)⁻¹ W0 :=
    sgdSolutionWeights_def hD Sx Seps L σ R U
  constructor
  · rw [hW_eq, networkMap_transformBoundaryWeights,
      networkMap_balancedWeights hD htrEps_pos htrX_pos L σ hσ R U hU, ← hV]
    calc
      (CFC.sqrt Seps)⁻¹ * (CFC.sqrt Seps * V * CFC.sqrt Sx) * (CFC.sqrt Sx)⁻¹
        = ((CFC.sqrt Seps)⁻¹ * CFC.sqrt Seps) * V * (CFC.sqrt Sx * (CFC.sqrt Sx)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = V := by rw [hinvSqrtSeps_mul, hmul_invSqrtSx, Matrix.one_mul, Matrix.mul_one]
  · have hPL : ((CFC.sqrt Seps)⁻¹ * L) * Matrix.diagonal σ * ((CFC.sqrt Seps)⁻¹ * L)ᵀ =
        L * Matrix.diagonal (fun i ↦ σ i / lamEps i) * Lᵀ := by
      have hL : (CFC.sqrt Seps)⁻¹ * L = L * Matrix.diagonal (fun i ↦ (Real.sqrt (lamEps i))⁻¹) := by
        rw [hinvSqrtSeps, Matrix.mul_assoc, hLtL, Matrix.mul_one]
      rw [hL, Matrix.transpose_mul, Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; simp only [Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; rw [mul_assoc, mul_comm (σ i), ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (hlamEps i).le, div_eq_mul_inv]; ring
      · rfl
    have hmax := maxEigOn_balanced_gram hD (CFC.sqrt Seps)⁻¹ Sx htrEps_pos htrX_pos
      L σ R U L hRtR hRRt hLtL hLLt lamX hlamX hσ hU hsqrtSx hinvSqrtSx_mul
      (fun i ↦ σ i / lamEps i) hPL
    rw [show W = transformBoundaryWeights hD (CFC.sqrt Seps)⁻¹ (CFC.sqrt Sx)⁻¹ W0 from hW_eq]
    exact hmax

/-- Exact repair of Theorem 3, eq. (879) (`theo:max_eig`, `main.tex:875-882`): for the
minimal-sharpness solution `W := minSharpnessWeights hD Sx L σhat R U` under `Sx = Rᵀ Λ_x R`
and `V √Sx = L Ŝ R`, `W` realizes `V` and its exact largest Hessian eigenvalue is the maximum
over `j` below with output dimension `dims D ≥ d` under `Lᵀ * L = 1` (without requiring
`L * Lᵀ = 1`). -/
theorem theorem_max_eig_min_sharpness_exact {D d : ℕ} (hD : 2 ≤ D) [NeZero d] {dims : ℕ → ℕ}
    [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ)
    (lamX σhat : Fin d → ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hLtL : Lᵀ * L = 1)
    (hlamX : ∀ j, 0 < lamX j) (hσhat : ∀ i, 0 < σhat i)
    (hSx : Sx = Rᵀ * Matrix.diagonal lamX * R)
    (hV : V * CFC.sqrt Sx = L * Matrix.diagonal σhat * R)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1) :
    let W := minSharpnessWeights hD Sx L σhat R U
    let sHat := ∑ i : Fin d, σhat i
    let σhatMax := Finset.univ.sup' Finset.univ_nonempty σhat
    let trX := Sx.trace
    networkMap W = V ∧
      maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦
          (((D : ℝ) - 2) * sHat ^ (-(2 : ℝ) / (D : ℝ)) *
              ((dims D : ℝ) * trX) ^ ((1 : ℝ) / (D : ℝ)) * σhatMax +
            sHat ^ (((D : ℝ) - 2) / (D : ℝ)) * (dims D : ℝ) ^ (-((D : ℝ) - 1) / (D : ℝ)) *
              trX ^ ((1 : ℝ) / (D : ℝ))) * σhat j +
          sHat ^ (((D : ℝ) - 2) / (D : ℝ)) * (dims D : ℝ) ^ ((1 : ℝ) / (D : ℝ)) *
            trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * σhatMax * lamX j := by
  intro W sHat σhatMax trX
  obtain ⟨hd_le, O, hOtO, hOOt, hOL⟩ := exists_orthogonal_extension L hLtL
  have hdimsD_ne : NeZero (dims D) := ⟨(lt_of_lt_of_le (NeZero.pos d) hd_le).ne'⟩
  have hdimsD_pos : (0 : ℝ) < (dims D : ℝ) := Nat.cast_pos.mpr (NeZero.pos (dims D))
  have htrX_pos : 0 < trX := trace_conj_diagonal_pos Rᵀ (by simpa using hRRt) lamX hlamX hSx
  obtain ⟨hsqrtSx, _, hinvSqrtSx_mul, hmul_invSqrtSx⟩ :=
    conj_diag_sqrt_and_inv Rᵀ (by simpa using hRRt) (by simpa using hRtR) lamX hlamX hSx
  set W0 := balancedWeights hD (dims D : ℝ) trX L σhat R U
  have hW_eq : W = transformBoundaryWeights hD 1 (CFC.sqrt Sx)⁻¹ W0 :=
    minSharpnessWeights_def hD Sx L σhat R U
  constructor
  · rw [hW_eq, networkMap_transformBoundaryWeights,
      networkMap_balancedWeights hD hdimsD_pos htrX_pos L σhat hσhat R U hU,
      Matrix.one_mul, ← hV, Matrix.mul_assoc, hmul_invSqrtSx, Matrix.mul_one]
  · let extσ : Fin (dims D) → ℝ := fun i ↦ if h : i.val < d then σhat ⟨i.val, h⟩ else 0
    have hL_ext : ((1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) * L) * Matrix.diagonal σhat *
        ((1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) * L)ᵀ = O * Matrix.diagonal extσ * Oᵀ := by
      rw [Matrix.one_mul, ← hOL, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal σhat), ← Matrix.mul_assoc (stdFrame (dims D) d),
        ← Matrix.mul_assoc (stdFrame (dims D) d), stdFrame_mul_diagonal_mul_transpose]
    have hsup_ext : Finset.univ.sup' Finset.univ_nonempty extσ = σhatMax := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        dsimp only [extσ]; split_ifs with hi
        · exact Finset.le_sup' σhat (Finset.mem_univ ⟨i.val, hi⟩)
        · obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin d)
          exact le_trans (hσhat i₀).le (Finset.le_sup' σhat (Finset.mem_univ i₀))
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty σhat
        have hlt : i₀.val < dims D := lt_of_lt_of_le i₀.isLt hd_le
        rw [show σhatMax = extσ ⟨i₀.val, hlt⟩ from by
          simpa [extσ, i₀.isLt] using hi₀]
        exact Finset.le_sup' extσ (Finset.mem_univ ⟨i₀.val, hlt⟩)
    have hmax := maxEigOn_balanced_gram hD 1 Sx hdimsD_pos htrX_pos
      L σhat R U O hRtR hRRt hOtO hOOt lamX hlamX hσhat hU hsqrtSx hinvSqrtSx_mul extσ hL_ext
    rw [show W = transformBoundaryWeights hD 1 (CFC.sqrt Sx)⁻¹ W0 from hW_eq, ← hsup_ext]
    exact hmax

/-- Aligned-maximizer simplification of Theorem 3 (eq. 886 repaired): when `σ` and `lamX` share a
common maximizer `j₀` (for example when `Sx = I`), the coupled `sup'` over `j` collapses to the
three-term closed form without the stray `Λ_x⁻¹` factor. -/
theorem theorem_max_eig_sgd_aligned_max {D d : ℕ} (hD : 2 ≤ D) [NeZero d] {dims : ℕ → ℕ}
    [Nonempty (WeightIdx D dims)] [Nonempty (OutInIdx D dims)]
    (V : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin (dims 0)) ℝ)
    (lamX lamEps σ : Fin d → ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin d) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hLtL : Lᵀ * L = 1) (hLLt : L * Lᵀ = 1)
    (hlamX : ∀ j, 0 < lamX j) (hlamEps : ∀ i, 0 < lamEps i) (hσ : ∀ i, 0 < σ i)
    (hSx : Sx = Rᵀ * Matrix.diagonal lamX * R)
    (hSeps : Seps = L * Matrix.diagonal lamEps * Lᵀ)
    (hV : CFC.sqrt Seps * V * CFC.sqrt Sx = L * Matrix.diagonal σ * R)
    (hU : ∀ k, 1 ≤ k → k < D → (U k)ᵀ * U k = 1)
    (haligned : ∃ j₀ : Fin d,
      σ j₀ = Finset.univ.sup' Finset.univ_nonempty σ ∧
      lamX j₀ = Finset.univ.sup' Finset.univ_nonempty lamX) :
    let W := sgdSolutionWeights hD Sx Seps L σ R U
    let s := ∑ i : Fin d, σ i
    let maxRatio := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ σ i / lamEps i)
    let σMax := Finset.univ.sup' Finset.univ_nonempty σ
    let lamXMax := Finset.univ.sup' Finset.univ_nonempty lamX
    let trEps := Seps.trace
    let trX := Sx.trace
    maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
      ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
          maxRatio * σMax +
        s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
          trX ^ ((1 : ℝ) / (D : ℝ)) * σMax +
        s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
          trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio * lamXMax := by
  intro W s maxRatio σMax lamXMax trEps trX
  rw [(theorem_max_eig_sgd_exact hD V Sx Seps L R lamX lamEps σ U
    hRtR hRRt hLtL hLLt hlamX hlamEps hσ hSx hSeps hV hU).2]
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have htrX_pos : 0 < trX := trace_conj_diagonal_pos Rᵀ (by simpa using hRRt) lamX hlamX hSx
  have htrEps_pos : 0 < trEps := trace_conj_diagonal_pos L hLtL lamEps hlamEps hSeps
  have hmaxRatio_pos : 0 < maxRatio := by
    obtain ⟨i⟩ := Finset.univ_nonempty (α := Fin d)
    exact lt_of_lt_of_le (div_pos (hσ i) (hlamEps i))
      (Finset.le_sup' (fun i : Fin d ↦ σ i / lamEps i) (Finset.mem_univ i))
  set α : ℝ :=
    ((D : ℝ) - 2) * s ^ (-(2 : ℝ) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) * maxRatio +
      s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ (-((D : ℝ) - 1) / (D : ℝ)) *
        trX ^ ((1 : ℝ) / (D : ℝ))
  set β : ℝ :=
    s ^ (((D : ℝ) - 2) / (D : ℝ)) * trEps ^ ((1 : ℝ) / (D : ℝ)) *
      trX ^ (-((D : ℝ) - 1) / (D : ℝ)) * maxRatio
  have hD2 : (0 : ℝ) ≤ (D : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hD)
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; positivity
  have hβ_nonneg : 0 ≤ β := by dsimp only [β]; positivity
  obtain ⟨j₀, hj₀_σ, hj₀_lamX⟩ := haligned
  have hgoal : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ α * σ j + β * lamX j) =
      α * σMax + β * lamXMax := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ ↦ add_le_add
        (mul_le_mul_of_nonneg_left (Finset.le_sup' σ (Finset.mem_univ j)) hα_nonneg)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' lamX (Finset.mem_univ j)) hβ_nonneg)
    · simp only [σMax, lamXMax]
      rw [← hj₀_σ, ← hj₀_lamX]
      exact Finset.le_sup' (fun j : Fin d ↦ α * σ j + β * lamX j) (Finset.mem_univ j₀)
  rw [hgoal]; ring

/-! ### Erratum 5 counterexamples -/

private lemma sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have h1 : Finset.univ = ({0, 1} : Finset (Fin 2)) := by decide
  simp [h1]

private lemma rpow_neg_half_mul_half {a b : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) * b ^ ((1 / 2 : ℝ)) = Real.sqrt b / Real.sqrt a := by
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]

private lemma rpow_half_mul_neg_half {a b : ℝ} (hb : 0 < b) :
    a ^ ((1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) = Real.sqrt a / Real.sqrt b := by
  rw [mul_comm]; exact rpow_neg_half_mul_half hb

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Erratum 5 (counterexample 1): for `D = 2`, `d = 2`, `V = I`, `Seps = I`,
`Sx = diag(1, 4)`, the exact largest Hessian eigenvalue is `8 √(2/5) + 2 √(5/2)`, whereas the
paper's literal formula in eq. (879)/(886) with `λ_max(S Λ_x⁻¹)` yields `4 √(2/5) + 2 √(5/2)`,
which is strictly smaller. -/
theorem theorem_max_eig_literal_false_stray_inv :
    let dims : ℕ → ℕ := fun _ ↦ 2
    let hD : 2 ≤ 2 := le_rfl
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let lamX : Fin 2 → ℝ := ![1, 4]
    let σ : Fin 2 → ℝ := ![1, 2]
    let W := minSharpnessWeights (dims := dims) hD Sx 1 σ 1 (fun _ ↦ 1)
    let paperLiteralRHS : ℝ :=
      ((2 : ℝ) - 2) * (∑ i : Fin 2, σ i) ^ (-(2 : ℝ) / 2) * ((2 : ℝ) * Sx.trace) ^ ((1 : ℝ) / 2) *
          (Finset.univ.sup' Finset.univ_nonempty σ) ^ 2 +
        (∑ i : Fin 2, σ i) ^ (((2 : ℝ) - 2) / 2) * (2 : ℝ) ^ (-((2 : ℝ) - 1) / 2) *
          Sx.trace ^ ((1 : ℝ) / 2) * Finset.univ.sup' Finset.univ_nonempty σ +
        (∑ i : Fin 2, σ i) ^ (((2 : ℝ) - 2) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) *
          Sx.trace ^ (-((2 : ℝ) - 1) / 2) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ σ i * (lamX i)⁻¹) *
          Finset.univ.sup' Finset.univ_nonempty lamX
    networkMap W = V ∧
      maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
        8 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) ∧
      paperLiteralRHS = 4 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) ∧
      paperLiteralRHS < maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian := by
  intro dims hD V Sx lamX σ W paperLiteralRHS
  have hlamX_pos : ∀ j : Fin 2, 0 < lamX j := fun j ↦ by fin_cases j <;> norm_num [lamX]
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hsqrtSx : CFC.sqrt Sx = Matrix.diagonal σ := by
    have h := sqrt_conj_diagonal (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) lamX
      (fun j ↦ (hlamX_pos j).le)
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    rw [show Sx = Matrix.diagonal lamX from rfl, h]
    congr 1; funext i; fin_cases i <;> simp [lamX, σ, sqrt_four]
  have htrX : Sx.trace = 5 := by simp [Sx, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hσMax : Finset.univ.sup' Finset.univ_nonempty σ = 2 := by rw [sup'_fin2]; norm_num [σ]
  have hlamXMax : Finset.univ.sup' Finset.univ_nonempty lamX = 4 := by
    rw [sup'_fin2]; norm_num [lamX]
  have hratioMax :
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ σ i * (lamX i)⁻¹) = 1 := by
    rw [sup'_fin2]; norm_num [σ, lamX]
  have hmain := theorem_max_eig_min_sharpness_exact (dims := dims) hD V Sx 1 1 lamX σ (fun _ ↦ 1)
    (by simp) (by simp) (by simp) hlamX_pos hσ_pos (by simp [Sx, lamX])
    (by simp [V, hsqrtSx]) (fun _ _ _ ↦ by simp)
  have h52 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt 5 / Real.sqrt 2 :=
    rpow_neg_half_mul_half (by norm_num)
  have h25 : (2 : ℝ) ^ ((1 / 2 : ℝ)) * (5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / Real.sqrt 5 :=
    rpow_half_mul_neg_half (by norm_num)
  have hmax : maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
      8 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) := by
    rw [hmain.2, sup'_fin2]
    simp only [htrX, hσMax]
    norm_num [σ, lamX, dims]
    rw [h52, h25]
    have hpos1 : 0 < Real.sqrt 5 / Real.sqrt 2 := by positivity
    have hpos2 : 0 < Real.sqrt 2 / Real.sqrt 5 := by positivity
    rw [max_eq_right (by linarith)]
    ring
  have hlit : paperLiteralRHS = 4 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) := by
    simp only [paperLiteralRHS, htrX, hσMax, hlamXMax, hratioMax]
    norm_num; rw [h52, h25]; ring
  refine ⟨hmain.1, hmax, hlit, ?_⟩
  rw [hmax, hlit]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 5)]

/-- Erratum 5 (counterexample 2): for `D = 2`, `d = 2`, `V = diag(1/2, 2)`, `Seps = I`,
`Sx = diag(4, 1)`, the exact largest Hessian eigenvalue is `8 √(2/5) + √(5/2)`, strictly smaller
than the split-max upper bound `8 √(2/5) + 2 √(5/2)`. -/
theorem theorem_max_eig_split_max_strict_lt :
    let dims : ℕ → ℕ := fun _ ↦ 2
    let hD : 2 ≤ 2 := le_rfl
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let lamX : Fin 2 → ℝ := ![4, 1]
    let σ : Fin 2 → ℝ := ![1, 2]
    let W := minSharpnessWeights (dims := dims) hD Sx 1 σ 1 (fun _ ↦ 1)
    let splitMaxBound : ℝ :=
      ((2 : ℝ) - 2) * (∑ i : Fin 2, σ i) ^ (-(2 : ℝ) / 2) * ((2 : ℝ) * Sx.trace) ^ ((1 : ℝ) / 2) *
          (Finset.univ.sup' Finset.univ_nonempty σ) ^ 2 +
        (∑ i : Fin 2, σ i) ^ (((2 : ℝ) - 2) / 2) * (2 : ℝ) ^ (-((2 : ℝ) - 1) / 2) *
          Sx.trace ^ ((1 : ℝ) / 2) * Finset.univ.sup' Finset.univ_nonempty σ +
        (∑ i : Fin 2, σ i) ^ (((2 : ℝ) - 2) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) *
          Sx.trace ^ (-((2 : ℝ) - 1) / 2) *
          Finset.univ.sup' Finset.univ_nonempty σ *
          Finset.univ.sup' Finset.univ_nonempty lamX
    networkMap W = V ∧
      maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
        8 * Real.sqrt (2 / 5) + Real.sqrt (5 / 2) ∧
      splitMaxBound = 8 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) ∧
      maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian < splitMaxBound := by
  intro dims hD V Sx lamX σ W splitMaxBound
  have hlamX_pos : ∀ j : Fin 2, 0 < lamX j := fun j ↦ by fin_cases j <;> norm_num [lamX]
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hsqrtSx : CFC.sqrt Sx = Matrix.diagonal ![2, 1] := by
    have h := sqrt_conj_diagonal (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) lamX
      (fun j ↦ (hlamX_pos j).le)
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
    rw [show Sx = Matrix.diagonal lamX from rfl, h]
    congr 1; funext i; fin_cases i <;> simp [lamX, sqrt_four]
  have hV : V * CFC.sqrt Sx = 1 * Matrix.diagonal σ * 1 := by
    rw [hsqrtSx, Matrix.one_mul, Matrix.mul_one]
    simp only [V, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> norm_num [σ]
  have htrX : Sx.trace = 5 := by simp [Sx, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hσMax : Finset.univ.sup' Finset.univ_nonempty σ = 2 := by rw [sup'_fin2]; norm_num [σ]
  have hlamXMax : Finset.univ.sup' Finset.univ_nonempty lamX = 4 := by
    rw [sup'_fin2]; norm_num [lamX]
  have hmain := theorem_max_eig_min_sharpness_exact (dims := dims) hD V Sx 1 1 lamX σ (fun _ ↦ 1)
    (by simp) (by simp) (by simp) hlamX_pos hσ_pos (by simp [Sx, lamX]) hV
    (fun _ _ _ ↦ by simp)
  have h52 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (5 : ℝ) ^ ((1 / 2 : ℝ)) = Real.sqrt 5 / Real.sqrt 2 :=
    rpow_neg_half_mul_half (by norm_num)
  have h25 : (2 : ℝ) ^ ((1 / 2 : ℝ)) * (5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / Real.sqrt 5 :=
    rpow_half_mul_neg_half (by norm_num)
  have hmax : maxEigOn (linearNetHessian_posSemidef W Sx).isHermitian =
      8 * Real.sqrt (2 / 5) + Real.sqrt (5 / 2) := by
    rw [hmain.2, sup'_fin2]
    simp only [htrX, hσMax]
    norm_num [σ, lamX, dims]
    rw [h52, h25]
    have hcmp : Real.sqrt 5 / Real.sqrt 2 ≤ 6 * (Real.sqrt 2 / Real.sqrt 5) := by
      have hsq : (Real.sqrt 5 / Real.sqrt 2) ^ 2 ≤ (6 * (Real.sqrt 2 / Real.sqrt 5)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      have hnn1 : 0 ≤ Real.sqrt 5 / Real.sqrt 2 := by positivity
      have hnn2 : 0 ≤ Real.sqrt 2 / Real.sqrt 5 := by positivity
      nlinarith
    rw [max_eq_left (by linarith)]; ring
  have hsplit : splitMaxBound = 8 * Real.sqrt (2 / 5) + 2 * Real.sqrt (5 / 2) := by
    simp only [splitMaxBound, htrX, hσMax, hlamXMax]
    norm_num; rw [h52, h25]; ring
  refine ⟨hmain.1, hmax, hsplit, ?_⟩
  rw [hmax, hsplit]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5 / 2)]

end Papers.arxiv_2602_05065

end
