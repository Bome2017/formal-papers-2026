module

/- Source paper attribution (adapted work):
Title: Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization
Authors: Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
Source: arXiv:2606.31061 (2026-06-30), https://arxiv.org/abs/2606.31061
Copyright: Copyright (c) 2026 Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Online TT-ALS Preliminaries: Notation, Contractions, Streaming Slices, and Orthogonality

Formalization of Section 2 (`\label{sec:preliminaries}`) and the slice-wise objective rewrite
(`\label{eq:proposed-objective-full}` ↔ `\label{eq:proposed-objective-slice}`) of Hiroki Takeda,
Yuto Miyatake, and Daisuke Furihata, *Online TT-ALS for Streaming Tensor Decomposition with
Incremental Orthogonalization* (`arXiv:2606.31061v1`).

## Main declarations

* **Mode permutation**: `Papers.«arxiv-2606.31061».swapFirstThird3`,
  `Papers.«arxiv-2606.31061».permuteModes_swapFirstThird3_eval`,
  `Papers.«arxiv-2606.31061».frobeniusInner_permuteModes_eq`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_permuteModes_eq`.
* **Column-major matricization & 3-way unfolding**: `Papers.«arxiv-2606.31061».colMajorProdEquiv`,
  `Papers.«arxiv-2606.31061».matLeft3`, `Papers.«arxiv-2606.31061».foldLeft3`,
  `Papers.«arxiv-2606.31061».matLeft3Equiv`, `Papers.«arxiv-2606.31061».matRight3`,
  `Papers.«arxiv-2606.31061».foldRight3`, `Papers.«arxiv-2606.31061».matRight3Equiv`,
  `Papers.«arxiv-2606.31061».PrefixIdx`, `Papers.«arxiv-2606.31061».SuffixIdx`,
  `Papers.«arxiv-2606.31061».joinAtMode`, `Papers.«arxiv-2606.31061».splitAtModeEquiv`,
  `Papers.«arxiv-2606.31061».prefixIdxLastEquiv`, `Papers.«arxiv-2606.31061».reshape3At`,
  `Papers.«arxiv-2606.31061».fold3At`, `Papers.«arxiv-2606.31061».unfoldLeftAt`,
  `Papers.«arxiv-2606.31061».unfoldRightAt`, `Papers.«arxiv-2606.31061».frobNorm_unfoldLeftAt`,
  `Papers.«arxiv-2606.31061».frobNorm_unfoldRightAt`.
* **Mode contractions & 3-way Frobenius geometry**: `Papers.«arxiv-2606.31061».contractLastFirst`,
  `Papers.«arxiv-2606.31061».leftContractCore`, `Papers.«arxiv-2606.31061».coreContractRight`,
  `Papers.«arxiv-2606.31061».leftCoreContractRight`, `Papers.«arxiv-2606.31061».core3Inner`,
  `Papers.«arxiv-2606.31061».core3Norm`.
* **Last-mode concatenation (`⊞`) & streaming slices**: `Papers.«arxiv-2606.31061».snocIdxEquiv`,
  `Papers.«arxiv-2606.31061».sliceAtLast`, `Papers.«arxiv-2606.31061».concatLastMode`,
  `Papers.«arxiv-2606.31061».concatLastMode_lt`,
  `Papers.«arxiv-2606.31061».concatLastMode_last`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sq_eq_sum_sliceAtLast`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sq_concatLastMode`,
  `Papers.«arxiv-2606.31061».spatialWithLast`, `Papers.«arxiv-2606.31061».streamingTT`,
  `Papers.«arxiv-2606.31061».spatialTT`, `Papers.«arxiv-2606.31061».lastCoreCol`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sq_sub_eval_eq_sum_slices`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sq_sub_streamingTT_eval`,
  `Papers.«arxiv-2606.31061».isGlobalMin_streamingTT_iff_sum_slices`.
* **Orthogonality & thin QR/LQ**: `Papers.«arxiv-2606.31061».IsLeftOrthCore`,
  `Papers.«arxiv-2606.31061».IsRightOrthCore`, `Papers.«arxiv-2606.31061».exists_thin_qr_real`,
  `Papers.«arxiv-2606.31061».exists_thin_lq_real`, `Papers.«arxiv-2606.31061».thinQR`,
  `Papers.«arxiv-2606.31061».thinLQ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31061v1`): Section 2
(`L218–323`), Section 3.1 (`L342–357`), mode unfolding (`L386`), and QR/LQ (`L436–442`, `L522–526`).
-/

@[expose] public section

namespace Papers.arxiv_2606_31061

open scoped Kronecker Matrix

/-! ### 1. Mode permutation and Frobenius invariance -/

section ModePermutation
/-- Canonical permutation swapping modes `0` and `2` of a 3rd-order tensor (`(3, 2, 1)` order). -/
def swapFirstThird3 : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
@[simp, grind =] theorem swapFirstThird3_zero : swapFirstThird3 0 = 2 := rfl
@[simp, grind =] theorem swapFirstThird3_one : swapFirstThird3 1 = 1 := rfl
@[simp, grind =] theorem swapFirstThird3_two : swapFirstThird3 2 = 0 := rfl

theorem permuteModes_swapFirstThird3_eval {I : Fin 3 → ℕ}
    (X : ((k : Fin 3) → Fin (I k)) → ℝ) (i₁ : Fin (I 0)) (i₂ : Fin (I 1)) (i₃ : Fin (I 2)) :
    Matrix.permuteModes ℝ swapFirstThird3 X
        (fun k ↦ match k with | ⟨0, _⟩ => i₃ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₁) =
      X (fun k ↦ match k with | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃) := by
  rw [Matrix.permuteModes_apply]; congr 1; funext k; fin_cases k <;> rfl
theorem frobeniusInner_permuteModes_eq {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (σ : ι' ≃ ι) (A B : ((k : ι) → Θ k) → ℝ) :
    Matrix.frobeniusInner (Matrix.permuteModes ℝ σ A) (Matrix.permuteModes ℝ σ B) =
      Matrix.frobeniusInner A B := Matrix.frobeniusInner_permuteModes σ A B
theorem frobeniusNorm_permuteModes_eq {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {Θ : ι → Type*} [∀ k, Fintype (Θ k)]
    (σ : ι' ≃ ι) (A : ((k : ι) → Θ k) → ℝ) :
    Matrix.frobeniusNorm (Matrix.permuteModes ℝ σ A) = Matrix.frobeniusNorm A :=
  Matrix.frobeniusNorm_permuteModes σ A
end ModePermutation

/-! ### 2. Column-major matricization, folding, and general 3-way mode unfoldings -/

section ColMajor3Way
/-- Column-major bijection `Fin P × Fin Q ≃ Fin (P * Q)` given by `(i₁, i₂) ↦ i₁ + i₂ * P`. -/
def colMajorProdEquiv (P Q : ℕ) : Fin P × Fin Q ≃ Fin (P * Q) where
  toFun p := ⟨p.1.1 + p.2.1 * P, by have h1 := p.1.2; have h2 := p.2.2; nlinarith⟩
  invFun j :=
    have hP : 0 < P := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at j; exact Fin.elim0 j
    (⟨j.1 % P, Nat.mod_lt j.1 hP⟩, ⟨j.1 / P, Nat.div_lt_of_lt_mul j.2⟩)
  left_inv p := by
    obtain ⟨i₁, i₂⟩ := p; have hP : 0 < P := i₁.pos; ext <;> dsimp
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₁.2]
    · rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt i₁.2, zero_add]
  right_inv j := by ext; dsimp; rw [add_comm, mul_comm, Nat.div_add_mod]
@[simp, grind =] theorem colMajorProdEquiv_val (P Q : ℕ) (i₁ : Fin P) (i₂ : Fin Q) :
    (colMajorProdEquiv P Q (i₁, i₂) : ℕ) = i₁.1 + i₂.1 * P := rfl

section ColMajorOps
variable {P Q R : ℕ} {α : Type*}
/-- Left column-major matricization `Fin (P * Q) × Fin R` via `j = i₁ + i₂ * P`. -/
def matLeft3 (X : Fin P → Fin Q → Fin R → α) : Matrix (Fin (P * Q)) (Fin R) α :=
  Matrix.of fun j k ↦ let p := (colMajorProdEquiv P Q).symm j; X p.1 p.2 k
@[simp, grind =] theorem matLeft3_apply (X : Fin P → Fin Q → Fin R → α)
    (j : Fin (P * Q)) (k : Fin R) :
    matLeft3 X j k = X ((colMajorProdEquiv P Q).symm j).1 ((colMajorProdEquiv P Q).symm j).2 k :=
  rfl
@[grind =] theorem matLeft3_colMajorProdEquiv (X : Fin P → Fin Q → Fin R → α)
    (i₁ : Fin P) (i₂ : Fin Q) (k : Fin R) :
    matLeft3 X (colMajorProdEquiv P Q (i₁, i₂)) k = X i₁ i₂ k := by simp [matLeft3_apply]
/-- Folding a `(P * Q) × R` matrix back into a 3-way tensor `Fin P → Fin Q → Fin R → α`. -/
def foldLeft3 (M : Matrix (Fin (P * Q)) (Fin R) α) : Fin P → Fin Q → Fin R → α :=
  fun i₁ i₂ k ↦ M (colMajorProdEquiv P Q (i₁, i₂)) k
@[simp, grind =] theorem foldLeft3_apply (M : Matrix (Fin (P * Q)) (Fin R) α)
    (i₁ : Fin P) (i₂ : Fin Q) (k : Fin R) :
    foldLeft3 M i₁ i₂ k = M (colMajorProdEquiv P Q (i₁, i₂)) k := rfl
@[simp, grind =] theorem foldLeft3_matLeft3 (X : Fin P → Fin Q → Fin R → α) :
    foldLeft3 (matLeft3 X) = X := by funext _ _ _; simp
@[simp, grind =] theorem matLeft3_foldLeft3 (M : Matrix (Fin (P * Q)) (Fin R) α) :
    matLeft3 (foldLeft3 M) = M := by ext _ _; simp
/-- Bundled `S`-linear equivalence between 3-way tensors and `(P * Q) × R` matrices. -/
def matLeft3Equiv (P Q R : ℕ) (S : Type*) [Semiring S] :
    (Fin P → Fin Q → Fin R → S) ≃ₗ[S] Matrix (Fin (P * Q)) (Fin R) S where
  toFun := matLeft3; invFun := foldLeft3; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv := foldLeft3_matLeft3; right_inv := matLeft3_foldLeft3
@[simp, grind =] theorem matLeft3Equiv_apply (P Q R : ℕ) (S : Type*) [Semiring S]
    (X : Fin P → Fin Q → Fin R → S) : matLeft3Equiv P Q R S X = matLeft3 X := rfl
@[simp, grind =] theorem matLeft3Equiv_symm_apply (P Q R : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin (P * Q)) (Fin R) S) : (matLeft3Equiv P Q R S).symm M = foldLeft3 M := rfl
theorem matLeft3_eq_coreLeftMat_submatrix (X : Fin P → Fin Q → Fin R → α) :
    matLeft3 X = (TensorTrain.coreLeftMat X).submatrix (colMajorProdEquiv P Q).symm id := by
  ext j k; rw [matLeft3_apply, Matrix.submatrix_apply, id_eq]
  exact (TensorTrain.coreLeftMat_apply X _ _ k).symm

/-- Right column-major matricization `Fin P × Fin (Q * R)` via `k = i₂ + i₃ * Q`. -/
def matRight3 (X : Fin P → Fin Q → Fin R → α) : Matrix (Fin P) (Fin (Q * R)) α :=
  Matrix.of fun i₁ jk ↦ let p := (colMajorProdEquiv Q R).symm jk; X i₁ p.1 p.2
@[simp, grind =] theorem matRight3_apply (X : Fin P → Fin Q → Fin R → α)
    (i₁ : Fin P) (jk : Fin (Q * R)) :
    matRight3 X i₁ jk =
      X i₁ ((colMajorProdEquiv Q R).symm jk).1 ((colMajorProdEquiv Q R).symm jk).2 := rfl
@[grind =] theorem matRight3_colMajorProdEquiv (X : Fin P → Fin Q → Fin R → α)
    (i₁ : Fin P) (i₂ : Fin Q) (i₃ : Fin R) :
    matRight3 X i₁ (colMajorProdEquiv Q R (i₂, i₃)) = X i₁ i₂ i₃ := by simp [matRight3_apply]
/-- Folding a `P × (Q * R)` matrix back into a 3-way tensor `Fin P → Fin Q → Fin R → α`. -/
def foldRight3 (M : Matrix (Fin P) (Fin (Q * R)) α) : Fin P → Fin Q → Fin R → α :=
  fun i₁ i₂ i₃ ↦ M i₁ (colMajorProdEquiv Q R (i₂, i₃))
@[simp, grind =] theorem foldRight3_apply (M : Matrix (Fin P) (Fin (Q * R)) α)
    (i₁ : Fin P) (i₂ : Fin Q) (i₃ : Fin R) :
    foldRight3 M i₁ i₂ i₃ = M i₁ (colMajorProdEquiv Q R (i₂, i₃)) := rfl
@[simp, grind =] theorem foldRight3_matRight3 (X : Fin P → Fin Q → Fin R → α) :
    foldRight3 (matRight3 X) = X := by funext _ _ _; simp
@[simp, grind =] theorem matRight3_foldRight3 (M : Matrix (Fin P) (Fin (Q * R)) α) :
    matRight3 (foldRight3 M) = M := by ext _ _; simp
/-- Bundled `S`-linear equivalence between 3-way tensors and `P × (Q * R)` matrices. -/
def matRight3Equiv (P Q R : ℕ) (S : Type*) [Semiring S] :
    (Fin P → Fin Q → Fin R → S) ≃ₗ[S] Matrix (Fin P) (Fin (Q * R)) S where
  toFun := matRight3; invFun := foldRight3; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv := foldRight3_matRight3; right_inv := matRight3_foldRight3
@[simp, grind =] theorem matRight3Equiv_apply (P Q R : ℕ) (S : Type*) [Semiring S]
    (X : Fin P → Fin Q → Fin R → S) : matRight3Equiv P Q R S X = matRight3 X := rfl
@[simp, grind =] theorem matRight3Equiv_symm_apply (P Q R : ℕ) (S : Type*) [Semiring S]
    (M : Matrix (Fin P) (Fin (Q * R)) S) : (matRight3Equiv P Q R S).symm M = foldRight3 M := rfl
theorem matRight3_eq_coreRightMat_submatrix (X : Fin P → Fin Q → Fin R → α) :
    matRight3 X = (TensorTrain.coreRightMat X).submatrix id (colMajorProdEquiv Q R).symm := by
  ext i₁ jk; rw [matRight3_apply, Matrix.submatrix_apply, id_eq]
  exact (TensorTrain.coreRightMat_apply X i₁ _ _).symm
end ColMajorOps

section MatrixFrobNorm
open scoped Matrix.Norms.Frobenius

private lemma frobNorm_submatrix_equiv {m m' n n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [Fintype n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp_rw [Matrix.submatrix_apply]
  rw [e₁.sum_comp fun x ↦ ∑ j, ‖M x (e₂ j)‖ ^ (2 : ℝ)]
  exact Finset.sum_congr rfl fun _ _ ↦ e₂.sum_comp fun j ↦ ‖M _ j‖ ^ (2 : ℝ)
theorem frobNorm_matLeft3_eq_coreLeftMat {P Q R : ℕ} (X : Fin P → Fin Q → Fin R → ℝ) :
    ‖matLeft3 X‖ = ‖TensorTrain.coreLeftMat X‖ := by
  rw [matLeft3_eq_coreLeftMat_submatrix]
  exact frobNorm_submatrix_equiv (colMajorProdEquiv P Q).symm (Equiv.refl (Fin R)) _
theorem frobNorm_matRight3_eq_coreRightMat {P Q R : ℕ} (X : Fin P → Fin Q → Fin R → ℝ) :
    ‖matRight3 X‖ = ‖TensorTrain.coreRightMat X‖ := by
  rw [matRight3_eq_coreRightMat_submatrix]
  exact frobNorm_submatrix_equiv (Equiv.refl (Fin P)) (colMajorProdEquiv Q R).symm _
theorem frobNorm_coreLeftMat_eq_coreRightMat {P Q R : ℕ} (X : Fin P → Fin Q → Fin R → ℝ) :
    ‖TensorTrain.coreLeftMat X‖ = ‖TensorTrain.coreRightMat X‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  simp_rw [Fintype.sum_prod_type, TensorTrain.coreLeftMat_apply, TensorTrain.coreRightMat_apply]
theorem frobNorm_matRight3_eq_matLeft3 {P Q R : ℕ} (X : Fin P → Fin Q → Fin R → ℝ) :
    ‖matRight3 X‖ = ‖matLeft3 X‖ := by
  rw [frobNorm_matRight3_eq_coreRightMat, frobNorm_matLeft3_eq_coreLeftMat,
    frobNorm_coreLeftMat_eq_coreRightMat]
end MatrixFrobNorm
end ColMajor3Way

section GeneralModeUnfolding
/-- Prefix multi-index over modes strictly preceding `k : Fin d`. -/
abbrev PrefixIdx {d : ℕ} (I : Fin d → ℕ) (k : Fin d) : Type :=
  (p : {p : Fin d // p.1 < k.1}) → Fin (I p.1)
/-- Suffix multi-index over modes strictly succeeding `k : Fin d`. -/
abbrev SuffixIdx {d : ℕ} (I : Fin d → ℕ) (k : Fin d) : Type :=
  (p : {p : Fin d // k.1 < p.1}) → Fin (I p.1)

section ModeIdxOps
variable {d : ℕ} {I : Fin d → ℕ} {α : Type*}
/-- Splices a prefix index, mode-`k` index, and suffix index into a full `Fin d` multi-index. -/
def joinAtMode (k : Fin d) (u : PrefixIdx I k) (m : Fin (I k)) (v : SuffixIdx I k)
    (p : Fin d) : Fin (I p) :=
  if hlt : p.1 < k.1 then u ⟨p, hlt⟩ else if hgt : k.1 < p.1 then v ⟨p, hgt⟩
  else Fin.cast (congr_arg I (Fin.ext (by omega))) m
@[simp, grind =] theorem joinAtMode_lt (k : Fin d) (u : PrefixIdx I k) (m : Fin (I k))
    (v : SuffixIdx I k) {p : Fin d} (hp : p.1 < k.1) : joinAtMode k u m v p = u ⟨p, hp⟩ := by
  simp [joinAtMode, hp]
@[simp, grind =] theorem joinAtMode_gt (k : Fin d) (u : PrefixIdx I k) (m : Fin (I k))
    (v : SuffixIdx I k) {p : Fin d} (hp : k.1 < p.1) : joinAtMode k u m v p = v ⟨p, hp⟩ := by
  have hnot : ¬ (p.1 < k.1) := by omega
  simp [joinAtMode, hnot, hp]
@[simp, grind =] theorem joinAtMode_self (k : Fin d) (u : PrefixIdx I k) (m : Fin (I k))
    (v : SuffixIdx I k) : joinAtMode k u m v k = m := by simp [joinAtMode]

/-- Canonical equivalence splitting `Fin d` at mode `k` into
`PrefixIdx I k × Fin (I k) × SuffixIdx I k`. -/
def splitAtModeEquiv (I : Fin d → ℕ) (k : Fin d) :
    ((p : Fin d) → Fin (I p)) ≃ PrefixIdx I k × Fin (I k) × SuffixIdx I k where
  toFun i := (fun p ↦ i p.1, i k, fun p ↦ i p.1)
  invFun t := joinAtMode k t.1 t.2.1 t.2.2
  left_inv i := funext fun p ↦ by
    by_cases hlt : p.1 < k.1
    · simp [hlt]
    · by_cases hgt : k.1 < p.1
      · simp [hgt]
      · have hp : p = k := Fin.ext (by omega); subst hp; simp
  right_inv t := by
    rcases t with ⟨u, m, v⟩
    exact Prod.ext (funext fun ⟨p, hp⟩ ↦ joinAtMode_lt k u m v hp)
      (Prod.ext (joinAtMode_self k u m v) (funext fun ⟨p, hp⟩ ↦ joinAtMode_gt k u m v hp))
@[simp, grind =] theorem splitAtModeEquiv_symm_apply (I : Fin d → ℕ) (k : Fin d)
    (t : PrefixIdx I k × Fin (I k) × SuffixIdx I k) :
    (splitAtModeEquiv I k).symm t = joinAtMode k t.1 t.2.1 t.2.2 := rfl

/-- Reshapes `X` at mode `k` into `PrefixIdx I k → Fin (I k) → SuffixIdx I k → α`. -/
def reshape3At (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α) :
    PrefixIdx I k → Fin (I k) → SuffixIdx I k → α := fun u m v ↦ X (joinAtMode k u m v)
@[simp, grind =] theorem reshape3At_apply (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α)
    (u : PrefixIdx I k) (m : Fin (I k)) (v : SuffixIdx I k) :
    reshape3At k X u m v = X (joinAtMode k u m v) := rfl
/-- Folds a 3-way tensor `PrefixIdx I k → Fin (I k) → SuffixIdx I k → α` back at mode `k`. -/
def fold3At (k : Fin d) (Y : PrefixIdx I k → Fin (I k) → SuffixIdx I k → α) :
    ((p : Fin d) → Fin (I p)) → α := fun i ↦ Y (fun p ↦ i p.1) (i k) (fun p ↦ i p.1)
@[simp, grind =] theorem fold3At_apply (k : Fin d)
    (Y : PrefixIdx I k → Fin (I k) → SuffixIdx I k → α) (i : (p : Fin d) → Fin (I p)) :
    fold3At k Y i = Y (fun p ↦ i p.1) (i k) (fun p ↦ i p.1) := rfl
@[simp, grind =] theorem fold3At_reshape3At (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α) :
    fold3At k (reshape3At k X) = X := by
  funext i; rw [fold3At_apply, reshape3At_apply]
  exact congrArg X ((splitAtModeEquiv I k).left_inv i)
@[simp, grind =] theorem reshape3At_fold3At (k : Fin d)
    (Y : PrefixIdx I k → Fin (I k) → SuffixIdx I k → α) : reshape3At k (fold3At k Y) = Y := by
  funext u m v; rw [reshape3At_apply, fold3At_apply]; congr 1
  · funext ⟨p, hp⟩; exact joinAtMode_lt k u m v hp
  · exact joinAtMode_self k u m v
  · funext ⟨p, hp⟩; exact joinAtMode_gt k u m v hp
theorem reshape3At_sub [Sub α] (k : Fin d) (X₁ X₂ : ((p : Fin d) → Fin (I p)) → α) :
    reshape3At k (X₁ - X₂) = reshape3At k X₁ - reshape3At k X₂ := rfl

/-- Left matricization `Matrix (PrefixIdx I k × Fin (I k)) (SuffixIdx I k) α`. -/
def unfoldLeftAt (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α) :
    Matrix (PrefixIdx I k × Fin (I k)) (SuffixIdx I k) α :=
  Matrix.of fun um v ↦ X (joinAtMode k um.1 um.2 v)
@[simp, grind =] theorem unfoldLeftAt_apply (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α)
    (um : PrefixIdx I k × Fin (I k)) (v : SuffixIdx I k) :
    unfoldLeftAt k X um v = X (joinAtMode k um.1 um.2 v) := rfl
/-- Right matricization `Matrix (PrefixIdx I k) (Fin (I k) × SuffixIdx I k) α`. -/
def unfoldRightAt (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α) :
    Matrix (PrefixIdx I k) (Fin (I k) × SuffixIdx I k) α :=
  Matrix.of fun u mv ↦ X (joinAtMode k u mv.1 mv.2)
@[simp, grind =] theorem unfoldRightAt_apply (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → α)
    (u : PrefixIdx I k) (mv : Fin (I k) × SuffixIdx I k) :
    unfoldRightAt k X u mv = X (joinAtMode k u mv.1 mv.2) := rfl
section UnfoldFrobNorm
open scoped Matrix.Norms.Frobenius

theorem frobNorm_unfoldLeftAt (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → ℝ) :
    ‖unfoldLeftAt k X‖ = Matrix.frobeniusNorm X := by
  rw [Matrix.frobenius_norm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    Real.sqrt_eq_rpow]
  congr 1
  rw [← Fintype.sum_prod_type']
  simp_rw [unfoldLeftAt_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  exact ((Equiv.prodAssoc _ _ _).trans (splitAtModeEquiv I k).symm).sum_comp fun i ↦ X i * X i
theorem frobNorm_unfoldRightAt (k : Fin d) (X : ((p : Fin d) → Fin (I p)) → ℝ) :
    ‖unfoldRightAt k X‖ = Matrix.frobeniusNorm X := by
  rw [Matrix.frobenius_norm_def, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def,
    Real.sqrt_eq_rpow]
  congr 1
  rw [← Fintype.sum_prod_type']
  simp_rw [unfoldRightAt_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  exact (splitAtModeEquiv I k).symm.sum_comp fun i ↦ X i * X i
end UnfoldFrobNorm
end ModeIdxOps

/-- Canonical equivalence identifying `PrefixIdx I (Fin.last d)` with `Fin d` spatial indices. -/
def prefixIdxLastEquiv {d : ℕ} (I : Fin (d + 1) → ℕ) :
    PrefixIdx I (Fin.last d) ≃ ((p : Fin d) → Fin (I p.castSucc)) where
  toFun u p := u ⟨p.castSucc, p.2⟩; invFun f p := f ⟨p.1.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
end GeneralModeUnfolding

/-! ### 3. Mode contractions (`×_k^1`), associativity, adjoints, and 3-way Frobenius geometry -/

section ModeContractions
/-- General last-first mode product `A ×_{d₁+1}^1 B` along `hIJ : I (Fin.last d₁) = J 0`. -/
def contractLastFirst {d₁ d₂ : ℕ} {I : Fin (d₁ + 1) → ℕ} {J : Fin (d₂ + 1) → ℕ} {S : Type*}
    [Semiring S] (hIJ : I (Fin.last d₁) = J 0)
    (A : ((p : Fin (d₁ + 1)) → Fin (I p)) → S) (B : ((q : Fin (d₂ + 1)) → Fin (J q)) → S) :
    ((p : Fin (d₁ + d₂)) →
      Fin (Fin.append (fun p : Fin d₁ ↦ I p.castSucc) (fun q : Fin d₂ ↦ J q.succ) p)) → S :=
  fun idx ↦ ∑ s : Fin (I (Fin.last d₁)),
    A (Fin.snoc (fun p : Fin d₁ ↦ Fin.cast (Fin.append_left _ _ p) (idx (Fin.castAdd d₂ p))) s) *
    B (Fin.cons (Fin.cast hIJ s)
      (fun q : Fin d₂ ↦ Fin.cast (Fin.append_right _ _ q) (idx (Fin.natAdd d₁ q))))

/-- Left matrix-core contraction `A ×_1^1 G` summing over the left bond index `L`. -/
def leftContractCore {P L M R S : Type*} [Fintype L] [Semiring S]
    (A : Matrix P L S) (G : L → M → R → S) : P → M → R → S := fun p m r ↦ ∑ α : L, A p α * G α m r
@[simp, grind =] theorem leftContractCore_apply {P L M R S : Type*} [Fintype L] [Semiring S]
    (A : Matrix P L S) (G : L → M → R → S) (p : P) (m : M) (r : R) :
    leftContractCore A G p m r = ∑ α : L, A p α * G α m r := rfl
/-- Right core-matrix contraction `G ×_3^1 B` summing over the right bond index `R`. -/
def coreContractRight {L M R Q S : Type*} [Fintype R] [Semiring S]
    (G : L → M → R → S) (B : Matrix R Q S) : L → M → Q → S :=
  fun l m q ↦ ∑ β : R, G l m β * B β q
@[simp, grind =] theorem coreContractRight_apply {L M R Q S : Type*} [Fintype R] [Semiring S]
    (G : L → M → R → S) (B : Matrix R Q S) (l : L) (m : M) (q : Q) :
    coreContractRight G B l m q = ∑ β : R, G l m β * B β q := rfl
/-- Two-sided core contraction `A × G × B := (A × G) × B`. -/
def leftCoreContractRight {P L M R Q S : Type*} [Fintype L] [Fintype R] [Semiring S]
    (A : Matrix P L S) (G : L → M → R → S) (B : Matrix R Q S) : P → M → Q → S :=
  coreContractRight (leftContractCore A G) B
@[simp, grind =] theorem leftCoreContractRight_apply {P L M R Q S : Type*}
    [Fintype L] [Fintype R] [Semiring S]
    (A : Matrix P L S) (G : L → M → R → S) (B : Matrix R Q S) (p : P) (m : M) (q : Q) :
    leftCoreContractRight A G B p m q = ∑ β : R, (∑ α : L, A p α * G α m β) * B β q := rfl

theorem leftContractCore_assoc {P K L M R S : Type*} [Fintype K] [Fintype L] [Semiring S]
    (A : Matrix P K S) (C : Matrix K L S) (G : L → M → R → S) :
    leftContractCore (A * C) G = leftContractCore A (leftContractCore C G) := by
  funext p m r; simp only [leftContractCore_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    mul_assoc _ _ _
theorem coreContractRight_assoc {L M R Q T S : Type*} [Fintype R] [Fintype Q] [Semiring S]
    (G : L → M → R → S) (B : Matrix R Q S) (D : Matrix Q T S) :
    coreContractRight (coreContractRight G B) D = coreContractRight G (B * D) := by
  funext l m t
  simp only [coreContractRight_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
theorem leftContractCore_coreContractRight_comm {P L M R Q S : Type*}
    [Fintype L] [Fintype R] [Semiring S]
    (A : Matrix P L S) (G : L → M → R → S) (B : Matrix R Q S) :
    leftContractCore A (coreContractRight G B) = coreContractRight (leftContractCore A G) B := by
  funext p m q; simp only [leftContractCore_apply, coreContractRight_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (mul_assoc _ _ _).symm
theorem leftCoreContractRight_assoc {P K L M R Q T S : Type*}
    [Fintype K] [Fintype L] [Fintype R] [Fintype Q] [Semiring S]
    (A₁ : Matrix P K S) (A₂ : Matrix K L S) (G : L → M → R → S)
    (B₂ : Matrix R Q S) (B₁ : Matrix Q T S) :
    leftCoreContractRight A₁ (leftCoreContractRight A₂ G B₂) B₁ =
      leftCoreContractRight (A₁ * A₂) G (B₂ * B₁) := by
  rw [leftCoreContractRight, leftCoreContractRight, leftCoreContractRight,
    ← leftContractCore_coreContractRight_comm A₂ G B₂, ← leftContractCore_assoc,
    leftContractCore_coreContractRight_comm, coreContractRight_assoc]
@[simp, grind =] theorem leftContractCore_one {L M R S : Type*} [Fintype L] [DecidableEq L]
    [Semiring S] (G : L → M → R → S) : leftContractCore (1 : Matrix L L S) G = G := by
  funext _ _ _; simp [leftContractCore_apply, Matrix.one_apply]
@[simp, grind =] theorem coreContractRight_one {L M R S : Type*} [Fintype R] [DecidableEq R]
    [Semiring S] (G : L → M → R → S) : coreContractRight G (1 : Matrix R R S) = G := by
  funext _ _ _; simp [coreContractRight_apply, Matrix.one_apply]
@[simp, grind =] theorem leftCoreContractRight_one_one {L M R S : Type*}
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Semiring S] (G : L → M → R → S) :
    leftCoreContractRight (1 : Matrix L L S) G (1 : Matrix R R S) = G := by
  simp [leftCoreContractRight]
theorem leftContractCore_sub {P L M R S : Type*} [Fintype L] [Ring S]
    (A : Matrix P L S) (G₁ G₂ : L → M → R → S) :
    leftContractCore A (G₁ - G₂) = leftContractCore A G₁ - leftContractCore A G₂ := by
  funext _ _ _; simp [leftContractCore_apply, mul_sub, Finset.sum_sub_distrib]
theorem coreContractRight_sub {L M R Q S : Type*} [Fintype R] [Ring S]
    (G₁ G₂ : L → M → R → S) (B : Matrix R Q S) :
    coreContractRight (G₁ - G₂) B = coreContractRight G₁ B - coreContractRight G₂ B := by
  funext _ _ _; simp [coreContractRight_apply, sub_mul, Finset.sum_sub_distrib]
theorem leftCoreContractRight_sub {P L M R Q S : Type*} [Fintype L] [Fintype R] [Ring S]
    (A : Matrix P L S) (G₁ G₂ : L → M → R → S) (B : Matrix R Q S) :
    leftCoreContractRight A (G₁ - G₂) B =
      leftCoreContractRight A G₁ B - leftCoreContractRight A G₂ B := by
  simp [leftCoreContractRight, leftContractCore_sub, coreContractRight_sub]

theorem coreLeftMat_coreContractRight {rL m rR q : ℕ} {S : Type*} [Semiring S]
    (G : Fin rL → Fin m → Fin rR → S) (B : Matrix (Fin rR) (Fin q) S) :
    TensorTrain.coreLeftMat (coreContractRight G B) = TensorTrain.coreLeftMat G * B := by
  ext ⟨α, i⟩ k; simp [Matrix.mul_apply]
theorem coreRightMat_leftContractCore {p rL m rR : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin p) (Fin rL) S) (G : Fin rL → Fin m → Fin rR → S) :
    TensorTrain.coreRightMat (leftContractCore A G) = A * TensorTrain.coreRightMat G := by
  ext α ⟨i, β⟩; simp [Matrix.mul_apply]
theorem matLeft3_coreContractRight {rL m rR q : ℕ} {S : Type*} [Semiring S]
    (G : Fin rL → Fin m → Fin rR → S) (B : Matrix (Fin rR) (Fin q) S) :
    matLeft3 (coreContractRight G B) = matLeft3 G * B := by ext j k; simp [Matrix.mul_apply]
theorem matRight3_leftContractCore {p rL m rR : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin p) (Fin rL) S) (G : Fin rL → Fin m → Fin rR → S) :
    matRight3 (leftContractCore A G) = A * matRight3 G := by ext i k; simp [Matrix.mul_apply]
theorem coreLeftMat_leftContractCore {p rL m rR : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin p) (Fin rL) S) (G : Fin rL → Fin m → Fin rR → S) :
    TensorTrain.coreLeftMat (leftContractCore A G) =
      (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) S)) * TensorTrain.coreLeftMat G := by
  rw [TensorTrain.kronecker_one_mul_coreLeftMat]; rfl

/-- Frobenius inner product `∑ l, ∑ m, ∑ r, G l m r * H l m r` on 3-way real tensors. -/
def core3Inner {L M R : Type*} [Fintype L] [Fintype M] [Fintype R]
    (G H : L → M → R → ℝ) : ℝ := ∑ l : L, ∑ m : M, ∑ r : R, G l m r * H l m r
/-- Frobenius norm `√(core3Inner G G)` on 3-way real tensors. -/
noncomputable def core3Norm {L M R : Type*} [Fintype L] [Fintype M] [Fintype R]
    (G : L → M → R → ℝ) : ℝ := Real.sqrt (core3Inner G G)

section Core3Hilbert
variable {L M R : Type*} [Fintype L] [Fintype M] [Fintype R]
theorem core3Inner_def (G H : L → M → R → ℝ) :
    core3Inner G H = ∑ l : L, ∑ m : M, ∑ r : R, G l m r * H l m r := rfl
theorem core3Norm_def (G : L → M → R → ℝ) : core3Norm G = Real.sqrt (core3Inner G G) := rfl
theorem core3Inner_comm (G H : L → M → R → ℝ) : core3Inner G H = core3Inner H G := by
  simp only [core3Inner_def, mul_comm]
theorem core3Inner_self_nonneg (G : L → M → R → ℝ) : 0 ≤ core3Inner G G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _
theorem core3Norm_nonneg (G : L → M → R → ℝ) : 0 ≤ core3Norm G := Real.sqrt_nonneg _
@[simp, grind =] theorem sq_core3Norm (G : L → M → R → ℝ) :
    core3Norm G ^ 2 = core3Inner G G := Real.sq_sqrt (core3Inner_self_nonneg G)
theorem core3Inner_sub_left (G₁ G₂ H : L → M → R → ℝ) :
    core3Inner (G₁ - G₂) H = core3Inner G₁ H - core3Inner G₂ H := by
  simp only [core3Inner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem core3Inner_sub_right (G H₁ H₂ : L → M → R → ℝ) :
    core3Inner G (H₁ - H₂) = core3Inner G H₁ - core3Inner G H₂ := by
  simp only [core3Inner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem core3Norm_sub_sq (G H : L → M → R → ℝ) :
    core3Norm (G - H) ^ 2 = core3Norm G ^ 2 - 2 * core3Inner G H + core3Norm H ^ 2 := by
  rw [sq_core3Norm, sq_core3Norm, sq_core3Norm, core3Inner_sub_left, core3Inner_sub_right,
    core3Inner_sub_right, core3Inner_comm H G]; ring
section Core3FrobNorm
open scoped Matrix.Norms.Frobenius

private lemma core3Norm_eq_frobNorm_matrixOf (G : L → M → R → ℝ) :
    core3Norm G = ‖Matrix.of fun (lm : L × M) (r : R) ↦ G lm.1 lm.2 r‖ := by
  rw [core3Norm_def, core3Inner_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.of_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
theorem core3Norm_eq_zero_iff (G : L → M → R → ℝ) : core3Norm G = 0 ↔ G = 0 := by
  rw [core3Norm_eq_frobNorm_matrixOf, norm_eq_zero]
  exact ⟨fun h ↦ funext fun l ↦ funext fun m ↦ funext fun r ↦ congr_fun (congr_fun h (l, m)) r,
    fun h ↦ by subst h; ext ⟨l, m⟩ r; rfl⟩
theorem core3Norm_add_le (G H : L → M → R → ℝ) : core3Norm (G + H) ≤ core3Norm G + core3Norm H := by
  rw [core3Norm_eq_frobNorm_matrixOf, core3Norm_eq_frobNorm_matrixOf,
    core3Norm_eq_frobNorm_matrixOf]
  exact norm_add_le _ _
end Core3FrobNorm
end Core3Hilbert

section Core3MatNorm
open scoped Matrix.Norms.Frobenius

theorem core3Norm_eq_frobNorm_coreLeftMat {rL m rR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ) :
    core3Norm G = ‖TensorTrain.coreLeftMat G‖ := by
  rw [core3Norm_eq_frobNorm_matrixOf]; congr 1; ext ⟨α, i⟩ β
  exact (TensorTrain.coreLeftMat_apply G α i β).symm
theorem core3Norm_eq_frobNorm_coreRightMat {rL m rR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ) :
    core3Norm G = ‖TensorTrain.coreRightMat G‖ := by
  rw [core3Norm_eq_frobNorm_coreLeftMat, frobNorm_coreLeftMat_eq_coreRightMat]
end Core3MatNorm
theorem core3Norm_reshape3At {d : ℕ} {I : Fin d → ℕ} (k : Fin d)
    (X : ((p : Fin d) → Fin (I p)) → ℝ) : core3Norm (reshape3At k X) = Matrix.frobeniusNorm X := by
  rw [core3Norm_def, core3Inner_def, Matrix.frobeniusNorm_def, Matrix.frobeniusInner_def]; congr 1
  simp_rw [reshape3At_apply, ← Fintype.sum_prod_type']
  exact (splitAtModeEquiv I k).symm.sum_comp fun i ↦ X i * X i
theorem frobeniusNorm_fold3At {d : ℕ} {I : Fin d → ℕ} (k : Fin d)
    (G : PrefixIdx I k → Fin (I k) → SuffixIdx I k → ℝ) :
    Matrix.frobeniusNorm (fold3At k G) = core3Norm G := by
  rw [← core3Norm_reshape3At k (fold3At k G), reshape3At_fold3At]

/-- Transpose adjointness for left contraction: `⟨X, A × G⟩ = ⟨Aᵀ × X, G⟩`. -/
theorem core3Inner_leftContractCore_right {P L M R : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R]
    (A : Matrix P L ℝ) (X : P → M → R → ℝ) (G : L → M → R → ℝ) :
    core3Inner X (leftContractCore A G) = core3Inner (leftContractCore Aᵀ X) G := by
  simp only [core3Inner_def, leftContractCore_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  calc ∑ p : P, ∑ m : M, ∑ r : R, ∑ α : L, X p m r * (A p α * G α m r)
      = ∑ p : P, ∑ α : L, ∑ m : M, ∑ r : R, A p α * X p m r * G α m r :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ α : L, ∑ m : M, ∑ r : R, ∑ p : P, A p α * X p m r * G α m r := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Transpose adjointness for right contraction: `⟨X, G × B⟩ = ⟨X × Bᵀ, G⟩`. -/
theorem core3Inner_coreContractRight_right {L M R Q : Type*}
    [Fintype L] [Fintype M] [Fintype R] [Fintype Q]
    (X : L → M → Q → ℝ) (G : L → M → R → ℝ) (B : Matrix R Q ℝ) :
    core3Inner X (coreContractRight G B) = core3Inner (coreContractRight X Bᵀ) G := by
  simp only [core3Inner_def, coreContractRight_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two-sided transpose adjointness: `⟨X, A × G × B⟩ = ⟨Aᵀ × X × Bᵀ, G⟩`. -/
theorem core3Inner_leftCoreContractRight_right {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q]
    (A : Matrix P L ℝ) (X : P → M → Q → ℝ) (G : L → M → R → ℝ) (B : Matrix R Q ℝ) :
    core3Inner X (leftCoreContractRight A G B) =
      core3Inner (leftCoreContractRight Aᵀ X Bᵀ) G := by
  rw [leftCoreContractRight, core3Inner_coreContractRight_right,
    core3Inner_leftContractCore_right, leftCoreContractRight,
    leftContractCore_coreContractRight_comm]

theorem core3Inner_leftContractCore_of_isOrthonormalCols {P L M R : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [DecidableEq L]
    {A : Matrix P L ℝ} (hA : A.IsOrthonormalCols) (G H : L → M → R → ℝ) :
    core3Inner (leftContractCore A G) (leftContractCore A H) = core3Inner G H := by
  rw [core3Inner_leftContractCore_right, ← leftContractCore_assoc,
    Matrix.isOrthonormalCols_iff.mp hA, leftContractCore_one]
theorem core3Norm_leftContractCore_of_isOrthonormalCols {P L M R : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [DecidableEq L]
    {A : Matrix P L ℝ} (hA : A.IsOrthonormalCols) (G : L → M → R → ℝ) :
    core3Norm (leftContractCore A G) = core3Norm G := by
  rw [core3Norm_def, core3Norm_def, core3Inner_leftContractCore_of_isOrthonormalCols hA]
theorem core3Inner_coreContractRight_of_isOrthonormalCols {L M R Q : Type*}
    [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq R]
    {B : Matrix R Q ℝ} (hB : Bᵀ.IsOrthonormalCols) (G H : L → M → R → ℝ) :
    core3Inner (coreContractRight G B) (coreContractRight H B) = core3Inner G H := by
  have hBB : B * Bᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hB; rwa [Matrix.transpose_transpose] at h
  rw [core3Inner_coreContractRight_right, coreContractRight_assoc, hBB, coreContractRight_one]
theorem core3Norm_coreContractRight_of_isOrthonormalCols {L M R Q : Type*}
    [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq R]
    {B : Matrix R Q ℝ} (hB : Bᵀ.IsOrthonormalCols) (G : L → M → R → ℝ) :
    core3Norm (coreContractRight G B) = core3Norm G := by
  rw [core3Norm_def, core3Norm_def, core3Inner_coreContractRight_of_isOrthonormalCols hB]
theorem core3Inner_leftCoreContractRight_of_isOrthonormalCols {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (G H : L → M → R → ℝ) :
    core3Inner (leftCoreContractRight A G B) (leftCoreContractRight A H B) = core3Inner G H := by
  rw [leftCoreContractRight, leftCoreContractRight,
    core3Inner_coreContractRight_of_isOrthonormalCols hB,
    core3Inner_leftContractCore_of_isOrthonormalCols hA]
theorem core3Norm_leftCoreContractRight_of_isOrthonormalCols {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (G : L → M → R → ℝ) : core3Norm (leftCoreContractRight A G B) = core3Norm G := by
  rw [core3Norm_def, core3Norm_def, core3Inner_leftCoreContractRight_of_isOrthonormalCols hA hB]
end ModeContractions

/-! ### 4. Concatenation (`⊞`) along the last mode and streaming slices -/

section ConcatLastMode
variable {d T : ℕ} {I : Fin d → ℕ} {α : Type*}
/-- Canonical equivalence decomposing `(d + 1)`-mode indices on `Fin.snoc I T` into spatial
multi-indices `((p : Fin d) → Fin (I p))` and temporal slice index `Fin T`. -/
def snocIdxEquiv (I : Fin d → ℕ) (T : ℕ) :
    ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) ≃
      ((p : Fin d) → Fin (I p)) × Fin T where
  toFun i := (fun p : Fin d ↦ Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T I p) (i p.castSucc),
    Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) T I) (i (Fin.last d)))
  invFun jt := Fin.snoc (α := fun p : Fin (d + 1) ↦ Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p))
    (fun p : Fin d ↦ Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T I p).symm (jt.1 p))
    (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) T I).symm jt.2)
  left_inv i := funext fun p ↦ by
    induction p using Fin.lastCases with
    | last => simp [Fin.snoc_last] | cast q => simp [Fin.snoc_castSucc]
  right_inv jt := by rcases jt with ⟨j, t⟩; refine Prod.ext (funext fun p ↦ ?_) ?_ <;> (ext; simp)
@[simp, grind =] theorem snocIdxEquiv_symm_castSucc (I : Fin d → ℕ)
    (j : (p : Fin d) → Fin (I p)) (t : Fin T) (p : Fin d) :
    (snocIdxEquiv I T).symm (j, t) p.castSucc =
      Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T I p).symm (j p) := by simp [snocIdxEquiv]
@[simp, grind =] theorem snocIdxEquiv_symm_last (I : Fin d → ℕ)
    (j : (p : Fin d) → Fin (I p)) (t : Fin T) :
    (snocIdxEquiv I T).symm (j, t) (Fin.last d) =
      Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) T I).symm t := by simp [snocIdxEquiv]

/-- Extracts the `t`-th spatial `d`-mode slice from a `(d + 1)`-mode tensor on `Fin.snoc I T`. -/
def sliceAtLast (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (t : Fin T) : ((p : Fin d) → Fin (I p)) → α := fun j ↦ X ((snocIdxEquiv I T).symm (j, t))
@[simp, grind =] theorem sliceAtLast_apply
    (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α) (t : Fin T)
    (j : (p : Fin d) → Fin (I p)) : sliceAtLast X t j = X ((snocIdxEquiv I T).symm (j, t)) := rfl
theorem sliceAtLast_sub [Sub α]
    (X Y : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α) (t : Fin T) :
    sliceAtLast (X - Y) t = sliceAtLast X t - sliceAtLast Y t := rfl
theorem frobeniusNorm_sq_eq_sum_sliceAtLast
    (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → ℝ) :
    Matrix.frobeniusNorm X ^ 2 = ∑ t : Fin T, Matrix.frobeniusNorm (sliceAtLast X t) ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def,
    ← (snocIdxEquiv I T).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  rfl

/-- Concatenation `A ⊞ B` appending a single `d`-mode slice `B` along the last mode of `A`. -/
def concatLastMode (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (B : ((p : Fin d) → Fin (I p)) → α) :
    ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I (T + 1) p)) → α :=
  fun i ↦ Fin.lastCases (B (snocIdxEquiv I (T + 1) i).1)
    (fun t' ↦ A ((snocIdxEquiv I T).symm ((snocIdxEquiv I (T + 1) i).1, t')))
    (snocIdxEquiv I (T + 1) i).2
@[simp, grind =] theorem sliceAtLast_concatLastMode_castSucc
    (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (B : ((p : Fin d) → Fin (I p)) → α) (t : Fin T) :
    sliceAtLast (concatLastMode A B) t.castSucc = sliceAtLast A t := by
  funext j; simp [sliceAtLast_apply, concatLastMode]
@[simp, grind =] theorem sliceAtLast_concatLastMode_last
    (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (B : ((p : Fin d) → Fin (I p)) → α) :
    sliceAtLast (concatLastMode A B) (Fin.last T) = B := by
  funext j; simp [sliceAtLast_apply, concatLastMode]
theorem concatLastMode_lt (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (B : ((p : Fin d) → Fin (I p)) → α)
    (i : (p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I (T + 1) p))
    (ht : (i (Fin.last d)).1 < T) : concatLastMode A B i =
      A ((snocIdxEquiv I T).symm ((snocIdxEquiv I (T + 1) i).1, ⟨(i (Fin.last d)).1, ht⟩)) := by
  have heq : (snocIdxEquiv I (T + 1) i).2 = (⟨(i (Fin.last d)).1, ht⟩ : Fin T).castSucc := by
    ext; simp [snocIdxEquiv]
  rw [concatLastMode, heq, Fin.lastCases_castSucc]
theorem concatLastMode_last
    (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → α)
    (B : ((p : Fin d) → Fin (I p)) → α)
    (i : (p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I (T + 1) p))
    (ht : (i (Fin.last d)).1 = T) : concatLastMode A B i = B (snocIdxEquiv I (T + 1) i).1 := by
  have heq : (snocIdxEquiv I (T + 1) i).2 = Fin.last T := by ext; simp [snocIdxEquiv, ht]
  rw [concatLastMode, heq, Fin.lastCases_last]
theorem frobeniusNorm_sq_concatLastMode
    (A : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T p)) → ℝ)
    (B : ((p : Fin d) → Fin (I p)) → ℝ) :
    Matrix.frobeniusNorm (concatLastMode A B) ^ 2 =
      Matrix.frobeniusNorm A ^ 2 + Matrix.frobeniusNorm B ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sliceAtLast, Fin.sum_univ_castSucc, sliceAtLast_concatLastMode_last]
  simp_rw [sliceAtLast_concatLastMode_castSucc]; rw [frobeniusNorm_sq_eq_sum_sliceAtLast]
end ConcatLastMode

/-! ### 5. TT decomposition and streaming slice objective equivalence -/

section StreamingTT
instance instNeZeroFinSnocZero {d : ℕ} (r : Fin (d + 1) → ℕ) (x : ℕ) [NeZero (r 0)] :
    NeZero (Fin.snoc (α := fun _ ↦ ℕ) r x 0) :=
  ⟨by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact NeZero.ne (r 0)⟩
instance instNeZeroFinSnocLast {d : ℕ} (r : Fin (d + 1) → ℕ) (x : ℕ) [NeZero x] :
    NeZero (Fin.snoc (α := fun _ ↦ ℕ) r x (Fin.last (d + 1))) :=
  ⟨by rw [Fin.snoc_last]; exact NeZero.ne x⟩

section StreamingTTOps
variable {d T_len : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
/-- Reconstructed `d`-mode spatial slice `G₁ ×₂¹ ⋯ ×_d¹ G_d ×_{d+1}¹ g_n`. -/
def spatialWithLast [Semiring R] [NeZero (r 0)] (T : TensorTrain.TTDecomposition d I r R)
    (gLast : Fin (r (Fin.last d)) → R) : ((p : Fin d) → Fin (I p)) → R :=
  fun i ↦ ∑ β : Fin (r (Fin.last d)), T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ β * gLast β
@[simp, grind =] theorem spatialWithLast_apply [Semiring R] [NeZero (r 0)]
    (T : TensorTrain.TTDecomposition d I r R) (gLast : Fin (r (Fin.last d)) → R)
    (i : (p : Fin d) → Fin (I p)) : spatialWithLast T gLast i =
      ∑ β : Fin (r (Fin.last d)), T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ β * gLast β := rfl

/-- Builds a `(d + 1)`-mode TT decomposition on `Fin.snoc I T_len` with rank profile
`Fin.snoc r 1` from spatial TT decomposition `T` and last-core columns `g`. -/
def streamingTT (T : TensorTrain.TTDecomposition d I r R)
    (g : Fin T_len → Fin (r (Fin.last d)) → R) : TensorTrain.TTDecomposition (d + 1)
      (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) R where
  cores p := Fin.lastCases
    (fun α s _ ↦ g (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) T_len I) s)
      (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r (Fin.last d)) α))
    (fun q α s β ↦ T.cores q (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r q.castSucc) α)
      (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T_len I q) s)
      (Fin.cast ((congrArg (Fin.snoc (α := fun _ ↦ ℕ) r 1) (Fin.succ_castSucc q)).trans
        (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r q.succ)) β)) p
/-- Extracts the `d`-mode spatial TT decomposition from a `(d + 1)`-mode TT decomposition. -/
def spatialTT (TT : TensorTrain.TTDecomposition (d + 1)
    (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) R) :
    TensorTrain.TTDecomposition d I r R where
  cores q α s β := TT.cores q.castSucc
    (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r q.castSucc).symm α)
    (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T_len I q).symm s)
    (Fin.cast ((congrArg (Fin.snoc (α := fun _ ↦ ℕ) r 1) (Fin.succ_castSucc q)).trans
      (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r q.succ)).symm β)
/-- Extracts the `t`-th column vector `g_n[t]` of the last core of `TT`. -/
def lastCoreCol (TT : TensorTrain.TTDecomposition (d + 1)
      (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) R)
    (t : Fin T_len) (α : Fin (r (Fin.last d))) : R :=
  TT.cores (Fin.last d) (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r (Fin.last d)).symm α)
    (Fin.cast (Fin.snoc_last (α := fun _ ↦ ℕ) T_len I).symm t)
    (Fin.cast ((congrArg (Fin.snoc (α := fun _ ↦ ℕ) r 1) (Fin.succ_last d)).trans
      (Fin.snoc_last (α := fun _ ↦ ℕ) 1 r)).symm 0)
@[simp, grind =] theorem spatialTT_streamingTT (T : TensorTrain.TTDecomposition d I r R)
    (g : Fin T_len → Fin (r (Fin.last d)) → R) :
    spatialTT (streamingTT T g) = T := by ext q α s β; simp [spatialTT, streamingTT]
@[simp, grind =] theorem lastCoreCol_streamingTT (T : TensorTrain.TTDecomposition d I r R)
    (g : Fin T_len → Fin (r (Fin.last d)) → R) :
    lastCoreCol (streamingTT T g) = g := by funext t α; simp [lastCoreCol, streamingTT]
@[simp, grind =] theorem streamingTT_spatialTT_lastCoreCol
    (TT : TensorTrain.TTDecomposition (d + 1)
      (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) R) :
    streamingTT (spatialTT TT) (lastCoreCol TT) = TT := by
  ext p α s β; induction p using Fin.lastCases with
  | last =>
    have hβ : β = Fin.cast ((congrArg (Fin.snoc (α := fun _ ↦ ℕ) r 1)
        (Fin.succ_last d)).trans (Fin.snoc_last (α := fun _ ↦ ℕ) 1 r)).symm 0 := by
      apply Fin.ext; have h1 : β.1 < 1 := by simpa [Fin.succ_last, Fin.snoc_last] using β.2
      simp only [Fin.val_cast, Fin.val_zero]; omega
    rw [hβ]; simp [streamingTT, lastCoreCol]
  | cast q => simp [streamingTT, spatialTT]

private lemma prefixMat_streamingTT [Semiring R] (T : TensorTrain.TTDecomposition d I r R)
    (g : Fin T_len → Fin (r (Fin.last d)) → R) (j : (p : Fin d) → Fin (I p)) (t : Fin T_len) :
    ∀ (k : ℕ) (hk : k ≤ d)
      (α : Fin (Fin.snoc (α := fun _ ↦ ℕ) r 1 ⟨0, Nat.zero_lt_succ (d + 1)⟩))
      (β : Fin (Fin.snoc (α := fun _ ↦ ℕ) r 1
        ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk (Nat.le_succ d))⟩)),
      (streamingTT T g).prefixMat k (Nat.le_trans hk (Nat.le_succ d))
          ((snocIdxEquiv I T_len).symm (j, t)) α β =
        T.prefixMat k hk j (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r 0) α)
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r ⟨k, Nat.lt_succ_of_le hk⟩) β) := by
  intro k hk; induction k with
  | zero =>
    intro α β; rw [TensorTrain.TTDecomposition.prefixMat_zero,
      TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply]
    exact if_congr (by simp only [Fin.ext_iff]; rfl) rfl rfl
  | succ k ih =>
    intro α β; rw [TensorTrain.TTDecomposition.prefixMat_succ,
      TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hcast_rk : Fin.snoc (α := fun _ ↦ ℕ) r 1
        ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hk) (Nat.le_succ d))⟩ =
        r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
      Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
    refine Fintype.sum_equiv (finCongr hcast_rk) _ _ fun γ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) α γ, TensorTrain.TTDecomposition.slice_apply,
      TensorTrain.TTDecomposition.slice_apply]
    refine congrArg₂ (· * ·) (by congr 1) ?_
    have hc : (streamingTT T g).cores (⟨k, hk⟩ : Fin d).castSucc γ
        ((snocIdxEquiv I T_len).symm (j, t) (⟨k, hk⟩ : Fin d).castSucc) β =
        T.cores ⟨k, hk⟩ (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r _) γ)
          (Fin.cast (Fin.snoc_castSucc (α := fun _ ↦ ℕ) T_len I ⟨k, hk⟩)
            ((snocIdxEquiv I T_len).symm (j, t) (⟨k, hk⟩ : Fin d).castSucc))
          (Fin.cast ((congrArg (Fin.snoc (α := fun _ ↦ ℕ) r 1)
            (Fin.succ_castSucc ⟨k, hk⟩)).trans (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r _)) β) := by
      simp only [streamingTT, Fin.lastCases_castSucc]
    refine hc.trans ?_; congr 1; apply Fin.ext; rw [Fin.val_cast, snocIdxEquiv_symm_castSucc]; simp

@[grind =] theorem sliceAtLast_eval_streamingTT [Semiring R] [NeZero (r 0)]
    (T : TensorTrain.TTDecomposition d I r R) (g : Fin T_len → Fin (r (Fin.last d)) → R)
    (t : Fin T_len) : sliceAtLast (streamingTT T g).eval t = spatialWithLast T (g t) := by
  funext j; rw [sliceAtLast_apply, TensorTrain.TTDecomposition.eval_eq_last_core,
    spatialWithLast_apply]
  refine Fintype.sum_equiv (finCongr (Fin.snoc_castSucc (α := fun _ ↦ ℕ) 1 r (Fin.last d)))
    _ _ fun α ↦ ?_
  rw [prefixMat_streamingTT T g j t d le_rfl]
  refine congrArg₂ (· * ·) (by congr 1) ?_; rw [snocIdxEquiv_symm_last I j t]; simp [streamingTT]
@[simp, grind =] theorem sliceAtLast_eval_eq_spatialWithLast [Semiring R] [NeZero (r 0)]
    (TT : TensorTrain.TTDecomposition (d + 1)
      (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) R) (t : Fin T_len) :
    sliceAtLast TT.eval t = spatialWithLast (spatialTT TT) (lastCoreCol TT t) := by
  conv_lhs => rw [← streamingTT_spatialTT_lastCoreCol TT]
  exact sliceAtLast_eval_streamingTT (spatialTT TT) (lastCoreCol TT) t

theorem frobeniusNorm_sq_sub_streamingTT_eval [NeZero (r 0)]
    (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T_len p)) → ℝ)
    (Xbar : Fin T_len → ((p : Fin d) → Fin (I p)) → ℝ) (hX : ∀ t, sliceAtLast X t = Xbar t)
    (T : TensorTrain.TTDecomposition d I r ℝ) (g : Fin T_len → Fin (r (Fin.last d)) → ℝ) :
    Matrix.frobeniusNorm (X - (streamingTT T g).eval) ^ 2 =
      ∑ t : Fin T_len, Matrix.frobeniusNorm (Xbar t - spatialWithLast T (g t)) ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sliceAtLast]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [sliceAtLast_sub, hX t, sliceAtLast_eval_streamingTT]
theorem frobeniusNorm_sq_sub_eval_eq_sum_slices [NeZero (r 0)]
    (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T_len p)) → ℝ)
    (Xbar : Fin T_len → ((p : Fin d) → Fin (I p)) → ℝ) (hX : ∀ t, sliceAtLast X t = Xbar t)
    (T : TensorTrain.TTDecomposition d I r ℝ) (g : Fin T_len → Fin (r (Fin.last d)) → ℝ)
    (TT : TensorTrain.TTDecomposition (d + 1)
      (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) ℝ)
    (hspatial : spatialTT TT = T) (hlast : lastCoreCol TT = g) :
    Matrix.frobeniusNorm (X - TT.eval) ^ 2 =
      ∑ t : Fin T_len, Matrix.frobeniusNorm (Xbar t - spatialWithLast T (g t)) ^ 2 := by
  rw [← streamingTT_spatialTT_lastCoreCol TT, hspatial, hlast]
  exact frobeniusNorm_sq_sub_streamingTT_eval X Xbar hX T g
theorem isGlobalMin_streamingTT_iff_sum_slices [NeZero (r 0)]
    (X : ((p : Fin (d + 1)) → Fin (Fin.snoc (α := fun _ ↦ ℕ) I T_len p)) → ℝ)
    (Xbar : Fin T_len → ((p : Fin d) → Fin (I p)) → ℝ) (hX : ∀ t, sliceAtLast X t = Xbar t)
    (Tstar : TensorTrain.TTDecomposition d I r ℝ) (gstar : Fin T_len → Fin (r (Fin.last d)) → ℝ) :
    (∀ TT : TensorTrain.TTDecomposition (d + 1)
        (Fin.snoc (α := fun _ ↦ ℕ) I T_len) (Fin.snoc (α := fun _ ↦ ℕ) r 1) ℝ,
        Matrix.frobeniusNorm (X - (streamingTT Tstar gstar).eval) ^ 2 ≤
          Matrix.frobeniusNorm (X - TT.eval) ^ 2) ↔
      (∀ (T : TensorTrain.TTDecomposition d I r ℝ) (g : Fin T_len → Fin (r (Fin.last d)) → ℝ),
        ∑ t : Fin T_len, Matrix.frobeniusNorm (Xbar t - spatialWithLast Tstar (gstar t)) ^ 2 ≤
          ∑ t : Fin T_len, Matrix.frobeniusNorm (Xbar t - spatialWithLast T (g t)) ^ 2) := by
  rw [← frobeniusNorm_sq_sub_streamingTT_eval X Xbar hX Tstar gstar]
  constructor
  · intro h T g
    rw [← frobeniusNorm_sq_sub_streamingTT_eval X Xbar hX T g]; exact h (streamingTT T g)
  · intro h TT
    rw [frobeniusNorm_sq_sub_eval_eq_sum_slices X Xbar hX (spatialTT TT)
      (lastCoreCol TT) TT rfl rfl]
    exact h (spatialTT TT) (lastCoreCol TT)
end StreamingTTOps
end StreamingTT

/-! ### 6. Tensor orthogonality and thin QR / LQ decompositions -/

section TensorOrthogonalityAndQR
section CoreOrthDefs
variable {rL m rR : ℕ}
/-- A third-order core `G` is left-orthogonal if `coreLeftMat G` has orthonormal columns. -/
def IsLeftOrthCore (G : Fin rL → Fin m → Fin rR → ℝ) : Prop :=
  (TensorTrain.coreLeftMat G).IsOrthonormalCols
theorem isLeftOrthCore_def (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsLeftOrthCore G ↔ (TensorTrain.coreLeftMat G).IsOrthonormalCols := Iff.rfl
@[simp, grind =] theorem isLeftOrthCore_iff {G : Fin rL → Fin m → Fin rR → ℝ} :
    IsLeftOrthCore G ↔ (TensorTrain.coreLeftMat G).IsOrthonormalCols := Iff.rfl
theorem isLeftOrthCore_iff_transpose_mul (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsLeftOrthCore G ↔ (TensorTrain.coreLeftMat G)ᵀ * TensorTrain.coreLeftMat G = 1 := by
  rw [isLeftOrthCore_iff, Matrix.isOrthonormalCols_iff]

/-- A third-order core `G` is right-orthogonal if `(coreRightMat G)ᵀ` has orthonormal columns. -/
def IsRightOrthCore (G : Fin rL → Fin m → Fin rR → ℝ) : Prop :=
  (TensorTrain.coreRightMat G)ᵀ.IsOrthonormalCols
theorem isRightOrthCore_def (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsRightOrthCore G ↔ (TensorTrain.coreRightMat G)ᵀ.IsOrthonormalCols := Iff.rfl
@[simp, grind =] theorem isRightOrthCore_iff {G : Fin rL → Fin m → Fin rR → ℝ} :
    IsRightOrthCore G ↔ (TensorTrain.coreRightMat G)ᵀ.IsOrthonormalCols := Iff.rfl
theorem isRightOrthCore_iff_mul_transpose (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsRightOrthCore G ↔ TensorTrain.coreRightMat G * (TensorTrain.coreRightMat G)ᵀ = 1 := by
  rw [isRightOrthCore_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
end CoreOrthDefs

private lemma isOrthonormalCols_submatrix_iff {m m' n : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] (e : m' ≃ m) (M : Matrix m n ℝ) :
    (M.submatrix e id).IsOrthonormalCols ↔ M.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isOrthonormalCols_iff]
  constructor <;> intro h <;> ext i j <;> have hij := congr_fun (congr_fun h i) j <;>
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hij ⊢
  · rwa [e.sum_comp (fun x ↦ M x i * M x j)] at hij
  · rwa [← e.sum_comp (fun x ↦ M x i * M x j)] at hij
theorem isLeftOrthCore_iff_matLeft3 {rL m rR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsLeftOrthCore G ↔ (matLeft3 G).IsOrthonormalCols := by
  rw [isLeftOrthCore_iff, matLeft3_eq_coreLeftMat_submatrix]
  exact (isOrthonormalCols_submatrix_iff (colMajorProdEquiv rL m).symm _).symm
theorem isRightOrthCore_iff_matRight3 {rL m rR : ℕ} (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsRightOrthCore G ↔ (matRight3 G)ᵀ.IsOrthonormalCols := by
  rw [isRightOrthCore_iff, matRight3_eq_coreRightMat_submatrix, Matrix.transpose_submatrix]
  exact (isOrthonormalCols_submatrix_iff (colMajorProdEquiv m rR).symm _).symm

theorem isLeftOrthCore_leftContractCore {p rL m rR : ℕ} {A : Matrix (Fin p) (Fin rL) ℝ}
    {G : Fin rL → Fin m → Fin rR → ℝ} (hA : A.IsOrthonormalCols) (hG : IsLeftOrthCore G) :
    IsLeftOrthCore (leftContractCore A G) := by
  rw [isLeftOrthCore_iff, coreLeftMat_leftContractCore]
  have hAK : (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, Matrix.isOrthonormalCols_iff.mp hA, Matrix.mul_one,
      Matrix.one_kronecker_one]
  exact hAK.mul (isLeftOrthCore_iff.mp hG)
theorem isRightOrthCore_coreContractRight {rL m rR q : ℕ}
    {G : Fin rL → Fin m → Fin rR → ℝ} {B : Matrix (Fin rR) (Fin q) ℝ}
    (hG : IsRightOrthCore G) (hB : Bᵀ.IsOrthonormalCols) :
    IsRightOrthCore (coreContractRight G B) := by
  rw [isRightOrthCore_iff_mul_transpose] at hG ⊢
  have hBB : B * Bᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hB; rwa [Matrix.transpose_transpose] at h
  have hmat : TensorTrain.coreRightMat (coreContractRight G B) =
      TensorTrain.coreRightMat G * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B) := by
    ext α ⟨i, k⟩; simp only [TensorTrain.coreRightMat_apply, coreContractRight_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [Matrix.one_apply_ne hji]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  calc TensorTrain.coreRightMat (coreContractRight G B) *
        (TensorTrain.coreRightMat (coreContractRight G B))ᵀ
      = TensorTrain.coreRightMat G * (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B) *
          ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)ᵀ) * (TensorTrain.coreRightMat G)ᵀ := by
        rw [hmat, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = TensorTrain.coreRightMat G * (1 : Matrix _ _ ℝ) * (TensorTrain.coreRightMat G)ᵀ := by
        rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, hBB, Matrix.one_kronecker_one]
    _ = 1 := by rw [Matrix.mul_one, hG]

section ThinQRLQ
variable {m n : ℕ}
/-- **Real thin QR factorization**: when `n ≤ m`, `A = Q * R` with `Q.IsOrthonormalCols`,
`R.IsUpperTriangular`, and `0 ≤ R j j`. -/
theorem exists_thin_qr_real (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin n, 0 ≤ R j j) ∧ A = Q * R := by
  obtain ⟨Q, R, hQ_unit, hR_tri, hR_diag, hA_eq, -⟩ := Matrix.exists_thin_qr_factorization hmn A
  refine ⟨Q, R, ?_, hR_tri, hR_diag, hA_eq⟩
  rw [Matrix.isOrthonormalCols_iff]
  have h := Matrix.isUnitaryCols_iff.mp hQ_unit
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
/-- **Real thin LQ factorization**: when `m ≤ n`, `A = L * Q` with `Qᵀ.IsOrthonormalCols`
(`Q * Qᵀ = 1`), `Lᵀ.IsUpperTriangular`, and `0 ≤ L j j`. -/
theorem exists_thin_lq_real (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (L : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin n) ℝ),
      Qᵀ.IsOrthonormalCols ∧ Lᵀ.IsUpperTriangular ∧ (∀ j : Fin m, 0 ≤ L j j) ∧ A = L * Q := by
  obtain ⟨Q₀, R₀, hQ₀, hR₀_tri, hR₀_diag, hAT⟩ := exists_thin_qr_real hmn Aᵀ
  refine ⟨R₀ᵀ, Q₀ᵀ, by rwa [Matrix.transpose_transpose], by rwa [Matrix.transpose_transpose],
    fun j ↦ hR₀_diag j, ?_⟩
  rw [← Matrix.transpose_mul, ← hAT, Matrix.transpose_transpose]

/-- Canonical thin QR decomposition `(Q, R)` of `A : Matrix (Fin m) (Fin n) ℝ` when `n ≤ m`. -/
noncomputable def thinQR (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let h := exists_thin_qr_real hmn A; (h.choose, h.choose_spec.choose)
theorem thinQR_spec (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).1.IsOrthonormalCols ∧ (thinQR hmn A).2.IsUpperTriangular ∧
      (∀ j : Fin n, 0 ≤ (thinQR hmn A).2 j j) ∧ A = (thinQR hmn A).1 * (thinQR hmn A).2 :=
  (exists_thin_qr_real hmn A).choose_spec.choose_spec
theorem thinQR_orth (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).1.IsOrthonormalCols := (thinQR_spec hmn A).1
theorem thinQR_tri (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinQR hmn A).2.IsUpperTriangular := (thinQR_spec hmn A).2.1
theorem thinQR_diag_nonneg (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ (thinQR hmn A).2 j j := (thinQR_spec hmn A).2.2.1 j
theorem thinQR_eq (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    A = (thinQR hmn A).1 * (thinQR hmn A).2 := (thinQR_spec hmn A).2.2.2

/-- Canonical thin LQ decomposition `(L, Q)` of `A : Matrix (Fin m) (Fin n) ℝ` when `m ≤ n`. -/
noncomputable def thinLQ (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let h := exists_thin_lq_real hmn A; (h.choose, h.choose_spec.choose)
theorem thinLQ_spec (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinLQ hmn A).2ᵀ.IsOrthonormalCols ∧ (thinLQ hmn A).1ᵀ.IsUpperTriangular ∧
      (∀ j : Fin m, 0 ≤ (thinLQ hmn A).1 j j) ∧ A = (thinLQ hmn A).1 * (thinLQ hmn A).2 :=
  (exists_thin_lq_real hmn A).choose_spec.choose_spec
theorem thinLQ_orth (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinLQ hmn A).2ᵀ.IsOrthonormalCols := (thinLQ_spec hmn A).1
theorem thinLQ_mul_transpose (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinLQ hmn A).2 * (thinLQ hmn A).2ᵀ = 1 := by
  have h := Matrix.isOrthonormalCols_iff.mp (thinLQ_orth hmn A)
  rwa [Matrix.transpose_transpose] at h
theorem thinLQ_tri (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (thinLQ hmn A).1ᵀ.IsUpperTriangular := (thinLQ_spec hmn A).2.1
theorem thinLQ_diag_nonneg (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    0 ≤ (thinLQ hmn A).1 j j := (thinLQ_spec hmn A).2.2.1 j
theorem thinLQ_eq (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    A = (thinLQ hmn A).1 * (thinLQ hmn A).2 := (thinLQ_spec hmn A).2.2.2
end ThinQRLQ

theorem isLeftOrthCore_foldLeft3_thinQR {rL m rR : ℕ} (h : rR ≤ rL * m)
    (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsLeftOrthCore (foldLeft3 (thinQR h (matLeft3 G)).1) := by
  rw [isLeftOrthCore_iff_matLeft3, matLeft3_foldLeft3]; exact thinQR_orth h (matLeft3 G)
theorem coreContractRight_foldLeft3_thinQR {rL m rR : ℕ} (h : rR ≤ rL * m)
    (G : Fin rL → Fin m → Fin rR → ℝ) :
    coreContractRight (foldLeft3 (thinQR h (matLeft3 G)).1) (thinQR h (matLeft3 G)).2 = G := by
  have hmat : matLeft3 (coreContractRight (foldLeft3 (thinQR h (matLeft3 G)).1)
      (thinQR h (matLeft3 G)).2) = matLeft3 G := by
    rw [matLeft3_coreContractRight, matLeft3_foldLeft3, ← thinQR_eq h (matLeft3 G)]
  simpa only [foldLeft3_matLeft3] using congrArg foldLeft3 hmat
theorem isRightOrthCore_foldRight3_thinLQ {rL m rR : ℕ} (h : rL ≤ m * rR)
    (G : Fin rL → Fin m → Fin rR → ℝ) :
    IsRightOrthCore (foldRight3 (thinLQ h (matRight3 G)).2) := by
  rw [isRightOrthCore_iff_matRight3, matRight3_foldRight3]; exact thinLQ_orth h (matRight3 G)
theorem leftContractCore_foldRight3_thinLQ {rL m rR : ℕ} (h : rL ≤ m * rR)
    (G : Fin rL → Fin m → Fin rR → ℝ) :
    leftContractCore (thinLQ h (matRight3 G)).1 (foldRight3 (thinLQ h (matRight3 G)).2) = G := by
  have hmat : matRight3 (leftContractCore (thinLQ h (matRight3 G)).1
      (foldRight3 (thinLQ h (matRight3 G)).2)) = matRight3 G := by
    rw [matRight3_leftContractCore, matRight3_foldRight3, ← thinLQ_eq h (matRight3 G)]
  simpa only [foldRight3_matRight3] using congrArg foldRight3 hmat
end TensorOrthogonalityAndQR

/-! ### 7. Concrete `2 × 2` intended-domain witnesses -/

section Witnesses
/-- Concrete `1 × 2 × 2` Givens core built from `Matrix.givensFinTwo`. -/
noncomputable def givensCoreWitness : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ i j ↦ Matrix.givensFinTwo i j
theorem isLeftOrthCore_givensCoreWitness : IsLeftOrthCore givensCoreWitness := by
  rw [isLeftOrthCore_iff_transpose_mul]; ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hg := Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo
  have hij := congr_fun (congr_fun hg i) j; rw [Matrix.mul_apply] at hij
  simpa [givensCoreWitness, Matrix.transpose_apply, TensorTrain.coreLeftMat_apply] using hij
theorem not_isLeftOrthCore_zero_fin_two :
    ¬ IsLeftOrthCore (0 : Fin 1 → Fin 2 → Fin 2 → ℝ) := by
  rw [isLeftOrthCore_iff_transpose_mul]; intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h00; simp [TensorTrain.coreLeftMat_apply] at h00
end Witnesses

end Papers.arxiv_2606_31061
