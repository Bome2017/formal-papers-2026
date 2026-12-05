module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Papers.arxiv_2605_17793.EigenspaceTraceBound

/-!
# Complex Tucker Tensor Model, Mode Unfoldings, and Optimality Conditions

Complex `m`-mode Tucker tensor approximation on canonical `EuclideanSpace` (`WithLp.toLp 2`),
`Matrix.modeUnfold`, `Matrix.multilinearContract`, `Matrix.modeKronOp`, `Matrix.TuckerDecomp`,
and `Matrix.IsUnitaryCols` carriers: Frobenius norm and adjoint contraction identities, thin-QR
factor orthonormalization, reformulation of best rank-`(k₁, …, kₘ)` Tucker approximation as trace
maximization over a product of complex Stiefel manifolds, right-unitary invariance, coupled KKT
eigenspace and polar-factor characterizations, necessary optimality conditions, global maximizer
existence, and Gauss–Seidel iterate telescoping and accumulation-point limit matrices.

## Main declarations

* `Papers.arxiv_2605_17793.norm_toLp_sq`,
  `Papers.arxiv_2605_17793.frobenius_norm_modeUnfold`,
  `Papers.arxiv_2605_17793.inner_toLp_multilinearContract`,
  `Papers.arxiv_2605_17793.exists_unitaryCols_tuckerDecomp_eval_eq`: Frobenius norm, unfolding
  isometry, contraction adjointness, and thin-QR factor orthonormalization.
* `Papers.arxiv_2605_17793.optCore`, `Papers.arxiv_2605_17793.tuckerObj`,
  `Papers.arxiv_2605_17793.tuckerApprox_error_sq_eq`: optimal core tensor and exact Pythagorean
  decomposition of the squared Tucker approximation error.
* `Papers.arxiv_2605_17793.tuckerC`, `Papers.arxiv_2605_17793.tuckerH`,
  `Papers.arxiv_2605_17793.tuckerObj_eq_re_trace_tuckerH`,
  `Papers.arxiv_2605_17793.tuckerH_mul_unitary`: mode-`ℓ` contracted unfolding and Gram
  matrices, rank bounds, trace reformulations, and right-unitary invariance.
* `Papers.arxiv_2605_17793.IsTuckerKKT`, `Papers.arxiv_2605_17793.opt_TD_necessary`,
  `Papers.arxiv_2605_17793.exists_global_maximizer_tuckerObj`: coupled KKT / polar-factor
  stationarity, necessary optimality conditions, and global maximizer existence.
* `Papers.arxiv_2605_17793.gsTuple`, `Papers.arxiv_2605_17793.gsH`,
  `Papers.arxiv_2605_17793.tuckerObj_succ_sub`, `Papers.arxiv_2605_17793.limitH`,
  `Papers.arxiv_2605_17793.limitHatH`, `Papers.arxiv_2605_17793.tendsto_gsH_limitHatH`:
  Gauss–Seidel iterate tuples, telescoping identities, and accumulation-point limit Gram matrices.

## Source correspondence

- Section `sec:intro` (`TDm.tex`, `arXiv:2605.17793`): `\label{eq:ufd,ell}`, and thin-QR
  orthonormalization (`TDm.tex:353-354`).
- Section `sec:TD` (`TDm.tex`, `arXiv:2605.17793`): `\label{eq:opt-TD}`,
  `\label{eq:CijHij}`.
- Section `sec:HOOI` (`TDm.tex`, `arXiv:2605.17793`): `\label{eq:Hell-star-all}`,
  `\label{eq:cvg4HOOI:TD:pf-3}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17793

open Matrix
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Complex tensor Frobenius norm, unfoldings, contractions, and orthonormalization -/

section TensorPreliminaries
variable {m : ℕ} {n k : Fin m → ℕ}

/-- Squared Euclidean `ℓ²` norm of a complex `m`-mode tensor equals the sum of squared moduli of
its entries. -/
theorem norm_toLp_sq (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) :
    ‖WithLp.toLp 2 B‖ ^ 2 = ∑ I, ‖B I‖ ^ 2 := by
  simpa using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 B)

/-- Squared Frobenius norm of `Matrix.modeUnfold ℓ B` equals `‖WithLp.toLp 2 B‖ ^ 2`. -/
theorem frobenius_norm_modeUnfold_sq (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) (ℓ : Fin m) :
    ‖Matrix.modeUnfold ℓ B‖ ^ 2 = ‖WithLp.toLp 2 B‖ ^ 2 := by
  have hfrob : ‖Matrix.modeUnfold ℓ B‖ ^ 2 =
      ∑ p : Fin (n ℓ) × ((j : {j : Fin m // j ≠ ℓ}) → Fin (n j.1)),
        ‖Matrix.modeUnfold ℓ B p.1 p.2‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Fintype.sum_prod_type']
  rw [hfrob, norm_toLp_sq]
  let e := Equiv.piSplitAt ℓ (fun j ↦ Fin (n j))
  refine (Fintype.sum_equiv e (fun I ↦ ‖B I‖ ^ 2)
    (fun p ↦ ‖Matrix.modeUnfold ℓ B p.1 p.2‖ ^ 2) fun I ↦ ?_).symm
  have hI : (fun j ↦ if h : j = ℓ then h ▸ (e I).1 else (e I).2 ⟨j, h⟩) = I := by
    funext j; by_cases hj : j = ℓ <;> [subst hj; skip] <;> simp [e, *]
  rw [Matrix.modeUnfold_apply, hI]

/-- Frobenius norm of `Matrix.modeUnfold ℓ B` equals `‖WithLp.toLp 2 B‖`. -/
theorem frobenius_norm_modeUnfold (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) (ℓ : Fin m) :
    ‖Matrix.modeUnfold ℓ B‖ = ‖WithLp.toLp 2 B‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_modeUnfold_sq B ℓ)

/-- Adjointness of `Matrix.multilinearContract` with respect to the complex Euclidean inner
product: contracting by `X` is adjoint to contracting by `fun ℓ ↦ (X ℓ)ᴴ`. -/
theorem inner_toLp_multilinearContract (X : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ) (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ) :
    ⟪WithLp.toLp 2 (Matrix.multilinearContract X T), WithLp.toLp 2 B⟫_ℂ =
      ⟪WithLp.toLp 2 T, WithLp.toLp 2 (Matrix.multilinearContract (fun ℓ ↦ (X ℓ)ᴴ) B)⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def,
    Matrix.multilinearContract_apply, map_sum, map_mul, map_prod, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contraction by matrices with unitary columns preserves the tensor Frobenius norm. -/
theorem norm_toLp_multilinearContract_of_isUnitaryCols
    {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} (hP : ∀ ℓ, (P ℓ).IsUnitaryCols)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ) :
    ‖WithLp.toLp 2 (Matrix.multilinearContract P T)‖ = ‖WithLp.toLp 2 T‖ := by
  have hinner :
      ⟪WithLp.toLp 2 (Matrix.multilinearContract P T),
        WithLp.toLp 2 (Matrix.multilinearContract P T)⟫_ℂ =
      ⟪WithLp.toLp 2 T, WithLp.toLp 2 T⟫_ℂ := by
    rw [inner_toLp_multilinearContract, Matrix.multilinearContract_multilinearContract]
    have h1 : (fun ℓ ↦ (P ℓ)ᴴ * P ℓ) = fun ℓ ↦ (1 : Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ) :=
      funext fun ℓ ↦ Matrix.isUnitaryCols_iff.mp (hP ℓ)
    rw [h1, Matrix.multilinearContract_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hinner)

/-- Any complex Tucker decomposition with `k ℓ ≤ n ℓ` can be recompressed via modewise thin QR
factorizations into an equivalent Tucker decomposition whose factors have unitary columns. -/
theorem exists_unitaryCols_tuckerDecomp_eval_eq (hk : ∀ ℓ, k ℓ ≤ n ℓ)
    (D : Matrix.TuckerDecomp m n k ℂ) :
    ∃ D' : Matrix.TuckerDecomp m n k ℂ,
      (∀ ℓ, (D'.factors ℓ).IsUnitaryCols) ∧ D'.eval = D.eval := by
  choose Q R hQR using fun ℓ ↦ Matrix.exists_thin_qr_factorization (hk ℓ) (D.factors ℓ)
  refine ⟨D.recompress Q R, fun ℓ ↦ ?_, D.eval_recompress Q R fun ℓ ↦ (hQR ℓ).2.2.2.1⟩
  rw [D.recompress_factors]; exact (hQR ℓ).1
end TensorPreliminaries

/-! ### 2. Tucker objective and equivalence to best Tucker approximation -/

section ObjectiveDefs
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Optimal core tensor `B ×₁ P₁ᴴ ⋯ ×ₘ Pₘᴴ` associated with a factor-matrix tuple `P`. -/
noncomputable def optCore : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ :=
  Matrix.multilinearContract (fun ℓ ↦ (P ℓ)ᴴ) B
/-- Definitional expansion of `optCore`. -/
theorem optCore_def : optCore B P = Matrix.multilinearContract (fun ℓ ↦ (P ℓ)ᴴ) B := by rfl
/-- Entrywise evaluation of `optCore`. -/
@[simp, grind =] theorem optCore_apply (I : (ℓ : Fin m) → Fin (k ℓ)) :
    optCore B P I =
      ∑ J : (ℓ : Fin m) → Fin (n ℓ), (∏ ℓ : Fin m, star (P ℓ (J ℓ) (I ℓ))) * B J := by
  simp [optCore]
/-- Representation of `optCore B P` as the sequential single-mode product. -/
theorem optCore_eq_seqModeProd :
    optCore B P = Matrix.castDimTensor (Matrix.seqModeProdDim_self n k)
      (Matrix.seqModeProd (fun ℓ ↦ (P ℓ)ᴴ) B m le_rfl) :=
  (Matrix.seqModeProd_eq_multilinearContract (fun ℓ ↦ (P ℓ)ᴴ) B).symm

/-- Tucker maximization objective `f(P₁, …, Pₘ) = ‖B ×₁ P₁ᴴ ⋯ ×ₘ Pₘᴴ‖_F²`. -/
noncomputable def tuckerObj : ℝ := ‖WithLp.toLp 2 (optCore B P)‖ ^ 2
/-- Definitional expansion of `tuckerObj`. -/
theorem tuckerObj_def : tuckerObj B P = ‖WithLp.toLp 2 (optCore B P)‖ ^ 2 := by rfl
/-- Nonnegativity of `tuckerObj B P`. -/
theorem tuckerObj_nonneg : 0 ≤ tuckerObj B P := sq_nonneg _
end ObjectiveDefs

section ObjectiveError
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}

/-- Exact Pythagorean decomposition of the squared Tucker approximation error for factor matrices
with unitary columns:
`‖B - (TuckerDecomp.mk T P).eval‖_F² = ‖B‖_F² - tuckerObj B P + ‖T - optCore B P‖_F²`. -/
theorem tuckerApprox_error_sq_eq (hP : ∀ ℓ, (P ℓ).IsUnitaryCols)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ) :
    ‖WithLp.toLp 2 (B - (Matrix.TuckerDecomp.mk T P).eval)‖ ^ 2 =
      ‖WithLp.toLp 2 B‖ ^ 2 - tuckerObj B P + ‖WithLp.toLp 2 (T - optCore B P)‖ ^ 2 := by
  rw [Matrix.TuckerDecomp.eval_def]
  have hsub₁ := norm_sub_pow_two (𝕜 := ℂ) (WithLp.toLp 2 B)
    (WithLp.toLp 2 (Matrix.multilinearContract P T))
  have hsub₂ := norm_sub_pow_two (𝕜 := ℂ) (WithLp.toLp 2 T) (WithLp.toLp 2 (optCore B P))
  have hre : RCLike.re ⟪WithLp.toLp 2 B, WithLp.toLp 2 (Matrix.multilinearContract P T)⟫_ℂ =
      RCLike.re ⟪WithLp.toLp 2 T, WithLp.toLp 2 (optCore B P)⟫_ℂ := by
    rw [inner_re_symm, inner_toLp_multilinearContract, ← optCore_def]
  rw [WithLp.toLp_sub, WithLp.toLp_sub, hsub₁, hsub₂, hre,
    norm_toLp_multilinearContract_of_isUnitaryCols hP T, tuckerObj_def]
  ring

/-- Lower bound on the squared Tucker approximation error over all core tensors `T` at fixed
orthonormal factor matrices `P`. -/
theorem tuckerApprox_error_sq_ge (hP : ∀ ℓ, (P ℓ).IsUnitaryCols)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ) :
    ‖WithLp.toLp 2 B‖ ^ 2 - tuckerObj B P ≤
      ‖WithLp.toLp 2 (B - (Matrix.TuckerDecomp.mk T P).eval)‖ ^ 2 := by
  rw [tuckerApprox_error_sq_eq B hP T]; linarith [sq_nonneg ‖WithLp.toLp 2 (T - optCore B P)‖]

/-- For fixed factor matrices `P` with unitary columns, a core tensor `T` achieves the minimal
squared Tucker approximation error `‖B‖_F² - tuckerObj B P` if and only if `T = optCore B P`. -/
theorem tuckerApprox_error_sq_eq_iff (hP : ∀ ℓ, (P ℓ).IsUnitaryCols)
    (T : ((ℓ : Fin m) → Fin (k ℓ)) → ℂ) :
    ‖WithLp.toLp 2 (B - (Matrix.TuckerDecomp.mk T P).eval)‖ ^ 2 =
      ‖WithLp.toLp 2 B‖ ^ 2 - tuckerObj B P ↔ T = optCore B P := by
  rw [tuckerApprox_error_sq_eq B hP T, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    WithLp.toLp_eq_zero, sub_eq_zero]

/-- For factor matrices `P` with unitary columns, `tuckerObj B P ≤ ‖WithLp.toLp 2 B‖ ^ 2`. -/
theorem tuckerObj_le_norm_sq (hP : ∀ ℓ, (P ℓ).IsUnitaryCols) :
    tuckerObj B P ≤ ‖WithLp.toLp 2 B‖ ^ 2 := by
  have h := (tuckerApprox_error_sq_eq_iff B hP (optCore B P)).mpr rfl
  linarith [sq_nonneg ‖WithLp.toLp 2 (B - (Matrix.TuckerDecomp.mk (optCore B P) P).eval)‖]
end ObjectiveError

/-! ### 3. Mode-`ℓ` contracted unfolding `tuckerC`, Gram matrix `tuckerH`, and invariance -/

private lemma ofReal_frobenius_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) : ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  have hsq : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsq, Finset.sum_comm, Complex.ofReal_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma conjTranspose_transpose_modeKronOp {ι : Type*} [Fintype ι] {Ω Θ : ι → Type*}
    (A : (i : ι) → Matrix (Ω i) (Θ i) ℂ) :
    ((Matrix.modeKronOp A)ᵀ)ᴴ = (Matrix.modeKronOp (fun i ↦ (A i)ᴴ))ᵀ := by
  ext r c; simp [Matrix.conjTranspose_apply, Matrix.modeKronOp_apply]

section UnfoldingGram
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : (j : Fin m) → Matrix (Fin (n j)) (Fin (k j)) ℂ)

/-- Mode-`ℓ` contracted unfolding matrix `C_ℓ(P) = B_{ufd,ℓ} * (⨂_{j ≠ ℓ} P_jᴴ)ᵀ`. -/
noncomputable def tuckerC (ℓ : Fin m) :
    Matrix (Fin (n ℓ)) ((j : {j : Fin m // j ≠ ℓ}) → Fin (k j.1)) ℂ :=
  Matrix.modeUnfold ℓ B * (Matrix.modeKronOp (fun j : {j : Fin m // j ≠ ℓ} ↦ (P j.1)ᴴ))ᵀ
/-- Definitional expansion of `tuckerC`. -/
theorem tuckerC_def (ℓ : Fin m) :
    tuckerC B P ℓ = Matrix.modeUnfold ℓ B *
      (Matrix.modeKronOp (fun j : {j : Fin m // j ≠ ℓ} ↦ (P j.1)ᴴ))ᵀ := by rfl
/-- Entrywise expansion of `tuckerC B P ℓ`. -/
theorem tuckerC_apply (ℓ : Fin m) (r : Fin (n ℓ)) (c : (j : {j : Fin m // j ≠ ℓ}) → Fin (k j.1)) :
    tuckerC B P ℓ r c = ∑ J : (j : {j : Fin m // j ≠ ℓ}) → Fin (n j.1),
      Matrix.modeUnfold ℓ B r J * ∏ j : {j : Fin m // j ≠ ℓ}, (P j.1)ᴴ (c j) (J j) := by
  rw [tuckerC_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [Matrix.transpose_apply, Matrix.modeKronOp_apply]

/-- Equivalence between `tuckerC B P ℓ` and the mode-`ℓ` unfolding of `B` contracted along all
modes `j ≠ ℓ` by `(P j)ᴴ` and along mode `ℓ` by the identity matrix. -/
theorem tuckerC_eq_reindex_modeUnfold_except (ℓ : Fin m) :
    tuckerC B P ℓ =
      Matrix.reindex (finCongr (Function.update_self ℓ (n ℓ) k))
        (Equiv.piCongrRight fun j : {j : Fin m // j ≠ ℓ} ↦
          finCongr (Function.update_of_ne j.2 (n ℓ) k))
        (Matrix.modeUnfold ℓ (Matrix.multilinearContract
          (fun j : Fin m ↦
            if h : j = ℓ then
              (1 : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ).submatrix
                (Fin.cast ((congrArg (Function.update k ℓ (n ℓ)) h).trans
                  (Function.update_self ℓ (n ℓ) k)))
                (Fin.cast (congrArg n h))
            else
              ((P j)ᴴ).submatrix (Fin.cast (Function.update_of_ne h (n ℓ) k)) id) B)) := by
  rw [Matrix.modeUnfold_multilinearContract, tuckerC_def]; ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, ↓reduceDIte,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.modeKronOp_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp only [Fin.ext_iff, finCongr_apply, Fin.val_cast, ↓reduceIte, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.val_ne_of_ne j.2, Equiv.piCongrRight]
  · intro a _ ha; have hne : r.val ≠ a.val := Fin.val_ne_of_ne ha.symm; simp [Fin.ext_iff, hne]
  · intro hr; exact (hr (Finset.mem_univ _)).elim

/-- Identity `(P ℓ)ᴴ * tuckerC B P ℓ = Matrix.modeUnfold ℓ (optCore B P)`. -/
theorem conjTranspose_mul_tuckerC (ℓ : Fin m) :
    (P ℓ)ᴴ * tuckerC B P ℓ = Matrix.modeUnfold ℓ (optCore B P) := by
  rw [optCore_def, Matrix.modeUnfold_multilinearContract, tuckerC_def, Matrix.mul_assoc]

/-- Mode-`ℓ` Hermitian positive-semidefinite Gram matrix `H_ℓ(P) = C_ℓ(P) * C_ℓ(P)ᴴ`. -/
noncomputable def tuckerH (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ :=
  tuckerC B P ℓ * (tuckerC B P ℓ)ᴴ
/-- Definitional expansion of `tuckerH`. -/
theorem tuckerH_def (ℓ : Fin m) : tuckerH B P ℓ = tuckerC B P ℓ * (tuckerC B P ℓ)ᴴ := by rfl
/-- `tuckerC B P ℓ` does not depend on the `ℓ`-th factor matrix `P ℓ`. -/
@[simp, grind =] theorem tuckerC_update_self (ℓ : Fin m) (Q : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
    tuckerC B (Function.update P ℓ Q) ℓ = tuckerC B P ℓ := by
  rw [tuckerC_def, tuckerC_def]; congr 3; funext j; rw [Function.update_of_ne j.2]
/-- `tuckerH B P ℓ` does not depend on the `ℓ`-th factor matrix `P ℓ`. -/
@[simp, grind =] theorem tuckerH_update_self (ℓ : Fin m) (Q : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ) :
    tuckerH B (Function.update P ℓ Q) ℓ = tuckerH B P ℓ := by
  rw [tuckerH_def, tuckerC_update_self, ← tuckerH_def]
/-- `tuckerH B P ℓ` is positive semidefinite. -/
theorem tuckerH_posSemidef (ℓ : Fin m) : (tuckerH B P ℓ).PosSemidef :=
  tuckerH_def B P ℓ ▸ Matrix.posSemidef_self_mul_conjTranspose (tuckerC B P ℓ)
/-- `tuckerH B P ℓ` is Hermitian. -/
theorem tuckerH_isHermitian (ℓ : Fin m) : (tuckerH B P ℓ).IsHermitian :=
  (tuckerH_posSemidef B P ℓ).isHermitian

/-- Rank bound `(tuckerC B P ℓ).rank ≤ ∏_{j ≠ ℓ} k_j`. -/
theorem rank_tuckerC_le (ℓ : Fin m) :
    (tuckerC B P ℓ).rank ≤ ∏ j : {j : Fin m // j ≠ ℓ}, k j.1 := by
  refine (Matrix.rank_le_card_width (tuckerC B P ℓ)).trans_eq ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
/-- Rank bound `(tuckerH B P ℓ).rank ≤ ∏_{j ≠ ℓ} k_j`. -/
theorem rank_tuckerH_le (ℓ : Fin m) :
    (tuckerH B P ℓ).rank ≤ ∏ j : {j : Fin m // j ≠ ℓ}, k j.1 :=
  (tuckerH_def B P ℓ ▸ Matrix.rank_mul_le_left (tuckerC B P ℓ) (tuckerC B P ℓ)ᴴ).trans
    (rank_tuckerC_le B P ℓ)
/-- Mode-`ℓ` Frobenius-norm reformulation: `tuckerObj B P = ‖(P ℓ)ᴴ * tuckerC B P ℓ‖_F²`. -/
theorem tuckerObj_eq_frobNormSq_mul_tuckerC (ℓ : Fin m) :
    tuckerObj B P = ‖(P ℓ)ᴴ * tuckerC B P ℓ‖ ^ 2 := by
  rw [conjTranspose_mul_tuckerC, frobenius_norm_modeUnfold_sq, tuckerObj_def]
/-- Mode-`ℓ` complex trace reformulation `tuckerObj B P = tr((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ)`. -/
theorem tuckerObj_eq_trace_tuckerH (ℓ : Fin m) :
    ((tuckerObj B P : ℝ) : ℂ) = ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ).trace := by
  rw [tuckerObj_eq_frobNormSq_mul_tuckerC B P ℓ, ofReal_frobenius_norm_sq, Matrix.trace_mul_comm]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, tuckerH_def,
    Matrix.mul_assoc]
/-- Mode-`ℓ` real trace reformulation: `tuckerObj B P = re tr((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ)`. -/
theorem tuckerObj_eq_re_trace_tuckerH (ℓ : Fin m) :
    tuckerObj B P = RCLike.re ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ).trace := by
  simpa using congrArg RCLike.re (tuckerObj_eq_trace_tuckerH B P ℓ)

/-- When `k ℓ = n ℓ` and `P ℓ` has unitary columns, `tuckerObj B P = re tr(tuckerH B P ℓ)`. -/
theorem tuckerObj_eq_re_trace_tuckerH_of_eq (ℓ : Fin m) (hk : k ℓ = n ℓ)
    (hP : (P ℓ).IsUnitaryCols) : tuckerObj B P = RCLike.re (tuckerH B P ℓ).trace := by
  have hPP : P ℓ * (P ℓ)ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (finCongr hk)).mp (Matrix.isUnitaryCols_iff.mp hP)
  rw [tuckerObj_eq_re_trace_tuckerH B P ℓ, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hPP, Matrix.mul_one]

/-- Right-multiplying every factor matrix `P j` by a square unitary matrix `Q j` leaves every
mode-`ℓ` Gram matrix `tuckerH B P ℓ` invariant. -/
theorem tuckerH_mul_unitary {Q : (j : Fin m) → Matrix (Fin (k j)) (Fin (k j)) ℂ}
    (hQ : ∀ j, (Q j).IsUnitaryCols) (ℓ : Fin m) :
    tuckerH B (fun j ↦ P j * Q j) ℓ = tuckerH B P ℓ := by
  let U := (Matrix.modeKronOp (fun j : {j : Fin m // j ≠ ℓ} ↦ (Q j.1)ᴴ))ᵀ
  have hC : tuckerC B (fun j ↦ P j * Q j) ℓ = tuckerC B P ℓ * U := by
    have hmul : (fun j : {j : Fin m // j ≠ ℓ} ↦ (P j.1 * Q j.1)ᴴ) =
        fun j : {j : Fin m // j ≠ ℓ} ↦ (Q j.1)ᴴ * (P j.1)ᴴ :=
      funext fun j ↦ Matrix.conjTranspose_mul (P j.1) (Q j.1)
    rw [tuckerC_def, tuckerC_def, hmul, ← Matrix.modeKronOp_mul, Matrix.transpose_mul,
      ← Matrix.mul_assoc]
  have hU : U * Uᴴ = 1 := by
    dsimp only [U]
    have hcc : (fun i : {j : Fin m // j ≠ ℓ} ↦ ((Q i.1)ᴴ)ᴴ) =
        fun i : {j : Fin m // j ≠ ℓ} ↦ Q i.1 :=
      funext fun i ↦ Matrix.conjTranspose_conjTranspose (Q i.1)
    have h1 : (fun i : {j : Fin m // j ≠ ℓ} ↦ Q i.1 * (Q i.1)ᴴ) = fun _ ↦ 1 :=
      funext fun i ↦ mul_conjTranspose_eq_one_of_isUnitaryCols (hQ i.1)
    rw [conjTranspose_transpose_modeKronOp, hcc, ← Matrix.transpose_mul, Matrix.modeKronOp_mul,
      h1, Matrix.modeKronOp_one, Matrix.transpose_one]
  rw [tuckerH_def, hC, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU,
    Matrix.one_mul, ← tuckerH_def]

/-- Right-multiplying a single factor matrix `P j` by a square unitary matrix `Q` leaves every
mode-`ℓ` Gram matrix `tuckerH B P ℓ` invariant. -/
theorem tuckerH_update_mul_unitary (j : Fin m) {Q : Matrix (Fin (k j)) (Fin (k j)) ℂ}
    (hQ : Q.IsUnitaryCols) (ℓ : Fin m) :
    tuckerH B (Function.update P j (P j * Q)) ℓ = tuckerH B P ℓ := by
  let Q' : (i : Fin m) → Matrix (Fin (k i)) (Fin (k i)) ℂ := Function.update (fun _ ↦ 1) j Q
  have hQ' : ∀ i, (Q' i).IsUnitaryCols := fun i ↦ by
    by_cases hi : i = j <;> [subst hi; skip]
    · simpa [Q'] using hQ
    · simp [Q', Function.update_of_ne hi]
  have hupd : Function.update P j (P j * Q) = fun i ↦ P i * Q' i := by
    funext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [Q', *]
  rw [hupd, tuckerH_mul_unitary B P hQ' ℓ]

/-- Componentwise right-unitary invariance of the Tucker objective `tuckerObj B`. -/
theorem tuckerObj_mul_unitary {Q : (j : Fin m) → Matrix (Fin (k j)) (Fin (k j)) ℂ}
    (hQ : ∀ j, (Q j).IsUnitaryCols) : tuckerObj B (fun j ↦ P j * Q j) = tuckerObj B P := by
  rw [tuckerObj_def, tuckerObj_def, optCore_def, optCore_def]
  have h1 : (fun j ↦ (P j * Q j)ᴴ) = fun j ↦ (Q j)ᴴ * (P j)ᴴ :=
    funext fun j ↦ Matrix.conjTranspose_mul (P j) (Q j)
  have hQstar : ∀ j, ((Q j)ᴴ).IsUnitaryCols := fun j ↦ by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_conjTranspose]
    exact mul_conjTranspose_eq_one_of_isUnitaryCols (hQ j)
  rw [h1, ← Matrix.multilinearContract_multilinearContract,
    norm_toLp_multilinearContract_of_isUnitaryCols hQstar]

end UnfoldingGram

section UnfoldingTopology
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)

/-- Continuity of `P ↦ tuckerC B P ℓ`. -/
theorem continuous_tuckerC (ℓ : Fin m) :
    Continuous (fun P : (j : Fin m) → Matrix (Fin (n j)) (Fin (k j)) ℂ ↦ tuckerC B P ℓ) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  simp only [tuckerC_apply, Matrix.conjTranspose_apply]; fun_prop
/-- Continuity of `P ↦ tuckerH B P ℓ`. -/
theorem continuous_tuckerH (ℓ : Fin m) :
    Continuous (fun P : (j : Fin m) → Matrix (Fin (n j)) (Fin (k j)) ℂ ↦ tuckerH B P ℓ) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  simp only [tuckerH_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hc := continuous_tuckerC (k := k) B ℓ; fun_prop
/-- Continuity of `P ↦ tuckerObj B P`. -/
theorem continuous_tuckerObj : Continuous (tuckerObj (k := k) B) := by
  have heq : tuckerObj (k := k) B =
      fun P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ ↦
        ∑ I : (ℓ : Fin m) → Fin (k ℓ),
          ‖∑ J : (ℓ : Fin m) → Fin (n ℓ), (∏ ℓ : Fin m, star (P ℓ (J ℓ) (I ℓ))) * B J‖ ^ 2 := by
    funext P; rw [tuckerObj_def, norm_toLp_sq]; simp only [optCore_apply]
  rw [heq]; fun_prop
end UnfoldingTopology

/-- Compactness of the product of complex Stiefel manifolds `{P | ∀ ℓ, (P ℓ).IsUnitaryCols}`. -/
theorem isCompact_pi_isUnitaryCols {m : ℕ} (n k : Fin m → ℕ) :
    IsCompact
      {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ | ∀ ℓ, (P ℓ).IsUnitaryCols} := by
  have heq : {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ | ∀ ℓ, (P ℓ).IsUnitaryCols} =
      Set.univ.pi fun ℓ ↦ {M : Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ | M.IsUnitaryCols} := by
    ext P; simp
  exact heq ▸ isCompact_univ_pi fun ℓ ↦ isCompact_isUnitaryCols (k ℓ) (n ℓ)

/-! ### 4. KKT conditions, coupled NEPv / NPDo characterization, and global maximizers -/

section OptimalityDefs
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Coupled KKT stationarity condition over the product of complex Stiefel manifolds: every `P ℓ`
has unitary columns and satisfies `tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ)`. -/
def IsTuckerKKT : Prop :=
  (∀ ℓ, (P ℓ).IsUnitaryCols) ∧ ∀ ℓ, tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ)
/-- Definitional expansion of `IsTuckerKKT`. -/
theorem isTuckerKKT_def : IsTuckerKKT B P ↔
    (∀ ℓ, (P ℓ).IsUnitaryCols) ∧
      ∀ ℓ, tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ) := Iff.rfl
/-- Characterization of `IsTuckerKKT`. -/
@[simp, grind =] theorem isTuckerKKT_iff : IsTuckerKKT B P ↔
    (∀ ℓ, (P ℓ).IsUnitaryCols) ∧
      ∀ ℓ, tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ) := Iff.rfl
/-- Compressed matrix `(P ℓ)ᴴ * tuckerH B P ℓ * P ℓ` is positive semidefinite for any `P`. -/
theorem posSemidef_conjTranspose_mul_tuckerH_mul (ℓ : Fin m) :
    ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ).PosSemidef :=
  (tuckerH_posSemidef B P ℓ).conjTranspose_mul_mul_same (P ℓ)
/-- Equivalence between the coupled KKT system and the coupled nonlinear polar decomposition
(NPDo) characterization `∀ ℓ, IsPolarFactor (tuckerH B P ℓ * P ℓ) (P ℓ)`. -/
theorem isTuckerKKT_iff_forall_isPolarFactor :
    IsTuckerKKT B P ↔ ∀ ℓ, IsPolarFactor (tuckerH B P ℓ * P ℓ) (P ℓ) := by
  rw [isTuckerKKT_iff]
  refine ⟨fun ⟨hP, hinv⟩ ℓ ↦ (isPolarFactor_iff _ _).mpr ⟨hP ℓ, (P ℓ)ᴴ * tuckerH B P ℓ * P ℓ,
    posSemidef_conjTranspose_mul_tuckerH_mul B P ℓ, hinv ℓ⟩, fun hpol ↦
    ⟨fun ℓ ↦ (hpol ℓ).isUnitaryCols, fun ℓ ↦ ?_⟩⟩
  simpa only [Matrix.mul_assoc] using (hpol ℓ).posSemidef_conjTranspose_mul.2
end OptimalityDefs

section OptimalityTheorems
variable {m : ℕ} {n k : Fin m → ℕ}

/-- Every KKT tuple has unitary columns in each mode. -/
theorem IsTuckerKKT.isUnitaryCols {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
    {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} (h : IsTuckerKKT B P) (ℓ : Fin m) :
    (P ℓ).IsUnitaryCols := h.1 ℓ
/-- Every KKT tuple satisfies `tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ)`. -/
theorem IsTuckerKKT.invariant {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
    {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} (h : IsTuckerKKT B P) (ℓ : Fin m) :
    tuckerH B P ℓ * P ℓ = P ℓ * ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ) := h.2 ℓ
/-- At any KKT point `P`, each `(P ℓ)ᴴ * tuckerH B P ℓ * P ℓ` is positive semidefinite. -/
theorem isTuckerKKT_posSemidef {B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ}
    {P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} (h : IsTuckerKKT B P) (ℓ : Fin m) :
    ((P ℓ)ᴴ * tuckerH B P ℓ * P ℓ).PosSemidef := by
  simpa only [Matrix.mul_assoc] using
    (((isTuckerKKT_iff_forall_isPolarFactor B P).mp h) ℓ).posSemidef_conjTranspose_mul.1

/-- Necessary optimality conditions for a global maximizer `PStar` of `tuckerObj B` over the
product of complex Stiefel manifolds: `IsTuckerKKT B PStar` holds, and for every mode `ℓ`,
`PStar ℓ` is an orthonormal basis of the top `k ℓ` eigenspace of `tuckerH B PStar ℓ`. -/
theorem opt_TD_necessary (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    (hPStar : ∀ ℓ, (PStar ℓ).IsUnitaryCols)
    (hmax : ∀ P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ,
      (∀ ℓ, (P ℓ).IsUnitaryCols) → tuckerObj B P ≤ tuckerObj B PStar) :
    IsTuckerKKT B PStar ∧
      ∀ ℓ, IsTopEigenspaceBasis (tuckerH_isHermitian B PStar ℓ) (PStar ℓ) := by
  have htop : ∀ ℓ, IsTopEigenspaceBasis (tuckerH_isHermitian B PStar ℓ) (PStar ℓ) := fun ℓ ↦ by
    obtain ⟨Phat, hPhat⟩ := exists_isTopEigenspaceBasis (tuckerH_isHermitian B PStar ℓ)
      (le_dim_of_isUnitaryCols (hPStar ℓ))
    let P' := Function.update PStar ℓ Phat
    have hP' : ∀ j, (P' j).IsUnitaryCols := fun j ↦ by
      by_cases hj : j = ℓ <;> [subst hj; skip]
      · simpa [P'] using hPhat.isUnitaryCols
      · simpa [P', Function.update_of_ne hj] using hPStar j
    have hle := hmax P' hP'
    rw [tuckerObj_eq_re_trace_tuckerH B P' ℓ, tuckerObj_eq_re_trace_tuckerH B PStar ℓ] at hle
    simp only [P', Function.update_self, tuckerH_update_self] at hle
    rw [(isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK
      (tuckerH_isHermitian B PStar ℓ) hPhat.isUnitaryCols).mp hPhat] at hle
    exact (isTopEigenspaceBasis_iff_re_trace_eq_traceMaxK
      (tuckerH_isHermitian B PStar ℓ) (hPStar ℓ)).mpr
      (le_antisymm (re_trace_le_traceMaxK (tuckerH_isHermitian B PStar ℓ) (hPStar ℓ)) hle)
  exact ⟨⟨hPStar, fun ℓ ↦ (htop ℓ).invariant⟩, htop⟩

/-- Existence of a global maximizer of `tuckerObj B` over the product of complex Stiefel
manifolds whenever `k ℓ ≤ n ℓ` for every mode `ℓ`. -/
theorem exists_global_maximizer_tuckerObj (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    (hk : ∀ ℓ, k ℓ ≤ n ℓ) :
    ∃ PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ,
      (∀ ℓ, (PStar ℓ).IsUnitaryCols) ∧
        ∀ P : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ,
          (∀ ℓ, (P ℓ).IsUnitaryCols) → tuckerObj B P ≤ tuckerObj B PStar := by
  choose P₀ hP₀ using fun ℓ ↦ (exists_isUnitaryCols_iff (k ℓ) (n ℓ)).mpr (hk ℓ)
  obtain ⟨PStar, hPStar, hmax⟩ := (isCompact_pi_isUnitaryCols n k).exists_isMaxOn ⟨P₀, hP₀⟩
    (continuous_tuckerObj B).continuousOn
  exact ⟨PStar, hPStar, fun P hP ↦ hmax hP⟩

/-- Exact Tucker decomposition recovery: if `D : Matrix.TuckerDecomp m n k ℂ` has factors with
unitary columns, then `optCore D.eval D.factors = D.core`, `D.factors` globally maximizes
`tuckerObj D.eval`, and `IsTuckerKKT D.eval D.factors` holds. -/
theorem isTuckerKKT_eval_of_isUnitaryCols (D : Matrix.TuckerDecomp m n k ℂ)
    (hD : ∀ ℓ, (D.factors ℓ).IsUnitaryCols) :
    optCore D.eval D.factors = D.core ∧
      tuckerObj D.eval D.factors = ‖WithLp.toLp 2 D.eval‖ ^ 2 ∧
      IsTuckerKKT D.eval D.factors ∧
      ∀ ℓ, IsTopEigenspaceBasis (tuckerH_isHermitian D.eval D.factors ℓ) (D.factors ℓ) := by
  have hcore : optCore D.eval D.factors = D.core := by
    have h1 : (fun ℓ ↦ (D.factors ℓ)ᴴ * D.factors ℓ) = fun _ ↦ 1 :=
      funext fun ℓ ↦ Matrix.isUnitaryCols_iff.mp (hD ℓ)
    rw [optCore_def, Matrix.TuckerDecomp.eval_def, Matrix.multilinearContract_multilinearContract,
      h1, Matrix.multilinearContract_one]
  have hobj : tuckerObj D.eval D.factors = ‖WithLp.toLp 2 D.eval‖ ^ 2 := by
    rw [tuckerObj_def, hcore, Matrix.TuckerDecomp.eval_def,
      norm_toLp_multilinearContract_of_isUnitaryCols hD]
  exact ⟨hcore, hobj,
    opt_TD_necessary D.eval hD fun P hP ↦ hobj ▸ tuckerObj_le_norm_sq D.eval hP⟩
end OptimalityTheorems

/-! ### 5. Gauss–Seidel iterate tuples, telescoping identities, and limit Gram matrices -/

section GaussSeidelTuples
variable {m : ℕ} {n k : Fin m → ℕ} (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Intermediate Gauss–Seidel factor tuple after updating modes `< r` from `j` to `j + 1`. -/
def gsTupleAt (j r : ℕ) : (i : Fin m) → Matrix (Fin (n i)) (Fin (k i)) ℂ :=
  fun i ↦ if i.val < r then P (j + 1) i else P j i
/-- Definitional expansion of `gsTupleAt`. -/
theorem gsTupleAt_def (j r : ℕ) :
    gsTupleAt P j r = fun i ↦ if i.val < r then P (j + 1) i else P j i := by rfl
/-- Coordinate evaluation of `gsTupleAt`. -/
@[simp, grind =] theorem gsTupleAt_apply (j r : ℕ) (i : Fin m) :
    gsTupleAt P j r i = if i.val < r then P (j + 1) i else P j i := by rfl
/-- At `r = 0`, `gsTupleAt P j 0` equals `P j`. -/
@[simp, grind =] theorem gsTupleAt_zero (j : ℕ) : gsTupleAt P j 0 = P j := by funext i; simp
/-- At `r = m`, `gsTupleAt P j m` equals `P (j + 1)`. -/
@[simp, grind =] theorem gsTupleAt_self (j : ℕ) : gsTupleAt P j m = P (j + 1) := by
  funext i; simp [i.isLt]

/-- Advancing the inner Gauss–Seidel sweep from `r` to `r + 1` updates mode `⟨r, hr⟩`. -/
theorem gsTupleAt_succ (j : ℕ) {r : ℕ} (hr : r < m) :
    gsTupleAt P j (r + 1) = Function.update (gsTupleAt P j r) ⟨r, hr⟩ (P (j + 1) ⟨r, hr⟩) := by
  funext i; by_cases hi : i = ⟨r, hr⟩
  · subst hi; simp
  · have hne : i.val ≠ r := fun h ↦ hi (Fin.ext h)
    have hlt : i.val < r + 1 ↔ i.val < r := Nat.lt_succ_iff_lt_or_eq.trans (by simp [hne])
    simp [Function.update_of_ne hi, hlt]

/-- Gauss–Seidel factor tuple `(P₁^{(j+1)}, …, P_{ℓ-1}^{(j+1)}, P_ℓ^{(j)}, …, P_m^{(j)})`. -/
def gsTuple (j : ℕ) (ℓ : Fin m) : (i : Fin m) → Matrix (Fin (n i)) (Fin (k i)) ℂ :=
  gsTupleAt P j ℓ.val
/-- Definitional expansion of `gsTuple`. -/
theorem gsTuple_def (j : ℕ) (ℓ : Fin m) : gsTuple P j ℓ = gsTupleAt P j ℓ.val := by rfl
/-- Coordinate evaluation of `gsTuple`. -/
@[simp, grind =] theorem gsTuple_apply (j : ℕ) (ℓ i : Fin m) :
    gsTuple P j ℓ i = if i.val < ℓ.val then P (j + 1) i else P j i := by rfl
end GaussSeidelTuples

section GaussSeidelMatrices
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Mode-`ℓ` Gauss–Seidel contracted unfolding matrix `C_ℓ^{(j)}`. -/
noncomputable def gsC (j : ℕ) (ℓ : Fin m) :
    Matrix (Fin (n ℓ)) ((i : {i : Fin m // i ≠ ℓ}) → Fin (k i.1)) ℂ :=
  tuckerC B (gsTuple P j ℓ) ℓ
/-- Definitional expansion of `gsC`. -/
theorem gsC_def (j : ℕ) (ℓ : Fin m) : gsC B P j ℓ = tuckerC B (gsTuple P j ℓ) ℓ := by rfl
/-- Entrywise evaluation of `gsC`. -/
@[simp, grind =] theorem gsC_apply (j : ℕ) (ℓ : Fin m) (r : Fin (n ℓ))
    (c : (i : {i : Fin m // i ≠ ℓ}) → Fin (k i.1)) :
    gsC B P j ℓ r c = tuckerC B (gsTuple P j ℓ) ℓ r c := by rfl

/-- Mode-`ℓ` Gauss–Seidel Hermitian Gram matrix `H_ℓ^{(j)} = C_ℓ^{(j)} * (C_ℓ^{(j)})ᴴ`. -/
noncomputable def gsH (j : ℕ) (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ :=
  tuckerH B (gsTuple P j ℓ) ℓ
/-- Definitional expansion of `gsH`. -/
theorem gsH_def (j : ℕ) (ℓ : Fin m) : gsH B P j ℓ = tuckerH B (gsTuple P j ℓ) ℓ := by rfl
/-- Entrywise evaluation of `gsH`. -/
@[simp, grind =] theorem gsH_apply (j : ℕ) (ℓ : Fin m) (r c : Fin (n ℓ)) :
    gsH B P j ℓ r c = tuckerH B (gsTuple P j ℓ) ℓ r c := by rfl
/-- Factorization `gsH B P j ℓ = gsC B P j ℓ * (gsC B P j ℓ)ᴴ`. -/
theorem gsH_eq_gsC_mul_conjTranspose (j : ℕ) (ℓ : Fin m) :
    gsH B P j ℓ = gsC B P j ℓ * (gsC B P j ℓ)ᴴ := by rw [gsH_def, tuckerH_def, gsC_def]
/-- `gsH B P j ℓ` is positive semidefinite. -/
theorem gsH_posSemidef (j : ℕ) (ℓ : Fin m) : (gsH B P j ℓ).PosSemidef :=
  gsH_def B P j ℓ ▸ tuckerH_posSemidef B (gsTuple P j ℓ) ℓ
/-- `gsH B P j ℓ` is Hermitian. -/
theorem gsH_isHermitian (j : ℕ) (ℓ : Fin m) : (gsH B P j ℓ).IsHermitian :=
  (gsH_posSemidef B P j ℓ).isHermitian

/-- Mode-`ℓ` Gauss–Seidel compressed matrix `Λ_ℓ^{(j)} = (P_ℓ^{(j)})ᴴ * H_ℓ^{(j)} * P_ℓ^{(j)}`. -/
noncomputable def gsLambda (j : ℕ) (ℓ : Fin m) : Matrix (Fin (k ℓ)) (Fin (k ℓ)) ℂ :=
  (P j ℓ)ᴴ * gsH B P j ℓ * P j ℓ
/-- Definitional expansion of `gsLambda`. -/
theorem gsLambda_def (j : ℕ) (ℓ : Fin m) :
    gsLambda B P j ℓ = (P j ℓ)ᴴ * gsH B P j ℓ * P j ℓ := by rfl
/-- Entrywise evaluation of `gsLambda`. -/
@[simp, grind =] theorem gsLambda_apply (j : ℕ) (ℓ : Fin m) (r c : Fin (k ℓ)) :
    gsLambda B P j ℓ r c = ((P j ℓ)ᴴ * gsH B P j ℓ * P j ℓ) r c := by rfl
/-- `gsLambda B P j ℓ` is positive semidefinite. -/
theorem gsLambda_posSemidef (j : ℕ) (ℓ : Fin m) : (gsLambda B P j ℓ).PosSemidef :=
  gsLambda_def B P j ℓ ▸ (gsH_posSemidef B P j ℓ).conjTranspose_mul_mul_same (P j ℓ)
/-- `gsLambda B P j ℓ` is Hermitian. -/
theorem gsLambda_isHermitian (j : ℕ) (ℓ : Fin m) : (gsLambda B P j ℓ).IsHermitian :=
  (gsLambda_posSemidef B P j ℓ).isHermitian

/-- Single-mode Gauss–Seidel objective increment at outer step `j` and mode `ℓ`. -/
theorem tuckerObj_gsTuple_step (j : ℕ) (ℓ : Fin m) :
    tuckerObj B (gsTupleAt P j (ℓ.val + 1)) - tuckerObj B (gsTuple P j ℓ) =
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
        RCLike.re (gsLambda B P j ℓ).trace := by
  have hsucc : gsTupleAt P j (ℓ.val + 1) = Function.update (gsTuple P j ℓ) ℓ (P (j + 1) ℓ) := by
    simpa only [gsTuple_def, Fin.eta] using gsTupleAt_succ P j ℓ.isLt
  have h1 : tuckerObj B (gsTupleAt P j (ℓ.val + 1)) =
      RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace := by
    rw [hsucc, tuckerObj_eq_re_trace_tuckerH B _ ℓ, Function.update_self,
      tuckerH_update_self, ← gsH_def]
  have h2 : tuckerObj B (gsTuple P j ℓ) = RCLike.re (gsLambda B P j ℓ).trace := by
    rw [tuckerObj_eq_re_trace_tuckerH B (gsTuple P j ℓ) ℓ, gsLambda_def, gsH_def]; simp
  rw [h1, h2]

/-- One-sweep telescoping identity for `tuckerObj B (P (j + 1)) - tuckerObj B (P j)`. -/
theorem tuckerObj_succ_sub (j : ℕ) :
    tuckerObj B (P (j + 1)) - tuckerObj B (P j) =
      ∑ ℓ : Fin m, (RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
        RCLike.re (gsLambda B P j ℓ).trace) := by
  have hsum : (∑ ℓ : Fin m, (RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
        RCLike.re (gsLambda B P j ℓ).trace)) =
      ∑ ℓ : Fin m, (tuckerObj B (gsTupleAt P j (ℓ.val + 1)) -
        tuckerObj B (gsTupleAt P j ℓ.val)) := Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [← gsTuple_def, (tuckerObj_gsTuple_step B P j ℓ).symm]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun r ↦ tuckerObj B (gsTupleAt P j (r + 1)) -
    tuckerObj B (gsTupleAt P j r)), Finset.sum_range_sub (fun r ↦ tuckerObj B (gsTupleAt P j r)),
    gsTupleAt_self, gsTupleAt_zero]

/-- Multi-step telescoping identity for `tuckerObj B (P N) - tuckerObj B (P 0)`. -/
theorem tuckerObj_iter_sub_zero (N : ℕ) :
    tuckerObj B (P N) - tuckerObj B (P 0) =
      ∑ j ∈ Finset.range N, ∑ ℓ : Fin m,
        (RCLike.re ((P (j + 1) ℓ)ᴴ * gsH B P j ℓ * P (j + 1) ℓ).trace -
          RCLike.re (gsLambda B P j ℓ).trace) := by
  rw [← Finset.sum_range_sub (fun j ↦ tuckerObj B (P j)) N]
  exact Finset.sum_congr rfl fun j _ ↦ tuckerObj_succ_sub B P j
end GaussSeidelMatrices

section LimitTuple
variable {m : ℕ} {n k : Fin m → ℕ} (PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)
  (Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ)

/-- Limit Gauss–Seidel factor tuple `(P̂_{*1}, …, P̂_{*,ℓ-1}, P_{*ℓ}, …, P_{*m})` associated with
`PStar` and next-step accumulation tuple `Phat` on the first `m - 1` modes. -/
def limitHatTuple (ℓ : Fin m) : (i : Fin m) → Matrix (Fin (n i)) (Fin (k i)) ℂ := fun i ↦
  if hi : i.val < ℓ.val then
    Phat ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩
  else PStar i
/-- Definitional expansion of `limitHatTuple`. -/
theorem limitHatTuple_def (ℓ : Fin m) : limitHatTuple PStar Phat ℓ = fun i ↦
    if hi : i.val < ℓ.val then
      Phat ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩
    else PStar i := by rfl
/-- Coordinate evaluation of `limitHatTuple`. -/
@[simp, grind =] theorem limitHatTuple_apply (ℓ i : Fin m) : limitHatTuple PStar Phat ℓ i =
    if hi : i.val < ℓ.val then
      Phat ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩
    else PStar i := by rfl
end LimitTuple

section LimitGram
variable {m : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
  (PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ)

/-- Limit Gram matrix `H_{*ℓ} = tuckerH B PStar ℓ` at an accumulation point `PStar`. -/
noncomputable def limitH (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ := tuckerH B PStar ℓ
/-- Definitional expansion of `limitH`. -/
theorem limitH_def (ℓ : Fin m) : limitH B PStar ℓ = tuckerH B PStar ℓ := by rfl
/-- Entrywise evaluation of `limitH`. -/
@[simp, grind =] theorem limitH_apply (ℓ : Fin m) (r c : Fin (n ℓ)) :
    limitH B PStar ℓ r c = tuckerH B PStar ℓ r c := by rfl
/-- `limitH B PStar ℓ` is positive semidefinite. -/
theorem limitH_posSemidef (ℓ : Fin m) : (limitH B PStar ℓ).PosSemidef :=
  limitH_def B PStar ℓ ▸ tuckerH_posSemidef B PStar ℓ
/-- `limitH B PStar ℓ` is Hermitian. -/
theorem limitH_isHermitian (ℓ : Fin m) : (limitH B PStar ℓ).IsHermitian :=
  (limitH_posSemidef B PStar ℓ).isHermitian

variable (Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ)

/-- Mixed limit Gram matrix `Ĥ_{*ℓ} = tuckerH B (limitHatTuple PStar Phat ℓ) ℓ`. -/
noncomputable def limitHatH (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℂ :=
  tuckerH B (limitHatTuple PStar Phat ℓ) ℓ
/-- Definitional expansion of `limitHatH`. -/
theorem limitHatH_def (ℓ : Fin m) :
    limitHatH B PStar Phat ℓ = tuckerH B (limitHatTuple PStar Phat ℓ) ℓ := by rfl
/-- Entrywise evaluation of `limitHatH`. -/
@[simp, grind =] theorem limitHatH_apply (ℓ : Fin m) (r c : Fin (n ℓ)) :
    limitHatH B PStar Phat ℓ r c = tuckerH B (limitHatTuple PStar Phat ℓ) ℓ r c := by rfl
/-- `limitHatH B PStar Phat ℓ` is positive semidefinite. -/
theorem limitHatH_posSemidef (ℓ : Fin m) : (limitHatH B PStar Phat ℓ).PosSemidef :=
  limitHatH_def B PStar Phat ℓ ▸ tuckerH_posSemidef B (limitHatTuple PStar Phat ℓ) ℓ
/-- `limitHatH B PStar Phat ℓ` is Hermitian. -/
theorem limitHatH_isHermitian (ℓ : Fin m) : (limitHatH B PStar Phat ℓ).IsHermitian :=
  (limitHatH_posSemidef B PStar Phat ℓ).isHermitian

/-- If every mode `i < ℓ` satisfies `Phat i = PStar i * Q_i` for some unitary `Q_i`, then
`limitHatH B PStar Phat ℓ = limitH B PStar ℓ`. -/
theorem limitHatH_eq_limitH_of_eq_mul_unitary (ℓ : Fin m)
    (halign : ∀ i : {i : Fin m // i.val + 1 < m}, i.1.val < ℓ.val →
      ∃ Q : Matrix (Fin (k i.1)) (Fin (k i.1)) ℂ, Q.IsUnitaryCols ∧ Phat i = PStar i.1 * Q) :
    limitHatH B PStar Phat ℓ = limitH B PStar ℓ := by
  classical
  let Q : (i : Fin m) → Matrix (Fin (k i)) (Fin (k i)) ℂ := fun i ↦
    if hi : i.val < ℓ.val then
      (halign ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩ hi).choose
    else 1
  have hQ : ∀ i, (Q i).IsUnitaryCols := fun i ↦ by
    by_cases hi : i.val < ℓ.val
    · simp only [Q, hi, ↓reduceDIte]
      exact (halign ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩ hi).choose_spec.1
    · simp only [Q, hi, ↓reduceDIte]; exact Matrix.isUnitaryCols_one
  have htuple : limitHatTuple PStar Phat ℓ = fun i ↦ PStar i * Q i := by
    funext i; by_cases hi : i.val < ℓ.val
    · simp only [limitHatTuple_apply, Q, hi, ↓reduceDIte]
      exact (halign ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩ hi).choose_spec.2
    · simp only [limitHatTuple_apply, Q, hi, ↓reduceDIte, Matrix.mul_one]
  rw [limitHatH_def, limitH_def, htuple, tuckerH_mul_unitary B PStar hQ ℓ]

/-- If `Phat i = PStar i` for all `i < ℓ`, then `limitHatH B PStar Phat ℓ = limitH B PStar ℓ`. -/
theorem limitHatH_eq_limitH_of_forall_lt_eq (ℓ : Fin m)
    (heq : ∀ i : {i : Fin m // i.val + 1 < m}, i.1.val < ℓ.val → Phat i = PStar i.1) :
    limitHatH B PStar Phat ℓ = limitH B PStar ℓ :=
  limitHatH_eq_limitH_of_eq_mul_unitary B PStar Phat ℓ fun i hi ↦
    ⟨1, Matrix.isUnitaryCols_one, by rw [heq i hi, Matrix.mul_one]⟩

/-- For the first mode (`ℓ.val = 0`), `limitHatH B PStar Phat ℓ = limitH B PStar ℓ`. -/
theorem limitHatH_zero (ℓ : Fin m) (hℓ : ℓ.val = 0) :
    limitHatH B PStar Phat ℓ = limitH B PStar ℓ :=
  limitHatH_eq_limitH_of_forall_lt_eq B PStar Phat ℓ fun i hi ↦ by omega
end LimitGram

section LimitConvergence
variable {α : Type*} {l : Filter α} {m : ℕ} {n k : Fin m → ℕ}

/-- Convergence of `gsTuple P (φ t) ℓ` to `limitHatTuple PStar Phat ℓ` along any index map `φ`. -/
theorem tendsto_gsTuple_limitHatTuple {P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    {φ : α → ℕ} {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hP : Filter.Tendsto (fun t ↦ P (φ t)) l (nhds PStar))
    (hPhat : Filter.Tendsto
      (fun t ↦ fun ℓ : {ℓ : Fin m // ℓ.val + 1 < m} ↦ P (φ t + 1) ℓ.1) l (nhds Phat))
    (ℓ : Fin m) :
    Filter.Tendsto (fun t ↦ gsTuple P (φ t) ℓ) l (nhds (limitHatTuple PStar Phat ℓ)) := by
  rw [tendsto_pi_nhds]; intro i; by_cases hi : i.val < ℓ.val
  · let idx : {j : Fin m // j.val + 1 < m} :=
      ⟨i, Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi 1) ℓ.isLt⟩
    simpa [gsTuple_apply, limitHatTuple_apply, hi, idx] using (tendsto_pi_nhds.mp hPhat) idx
  · simpa [gsTuple_apply, limitHatTuple_apply, hi] using (tendsto_pi_nhds.mp hP) i

/-- Convergence of `gsH B P (φ t) ℓ` to `limitHatH B PStar Phat ℓ` along any index map `φ`. -/
theorem tendsto_gsH_limitHatH (B : ((ℓ : Fin m) → Fin (n ℓ)) → ℂ)
    {P : ℕ → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ} {φ : α → ℕ}
    {PStar : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) ℂ}
    {Phat : (ℓ : {ℓ : Fin m // ℓ.val + 1 < m}) → Matrix (Fin (n ℓ.1)) (Fin (k ℓ.1)) ℂ}
    (hP : Filter.Tendsto (fun t ↦ P (φ t)) l (nhds PStar))
    (hPhat : Filter.Tendsto
      (fun t ↦ fun ℓ : {ℓ : Fin m // ℓ.val + 1 < m} ↦ P (φ t + 1) ℓ.1) l (nhds Phat))
    (ℓ : Fin m) :
    Filter.Tendsto (fun t ↦ gsH B P (φ t) ℓ) l (nhds (limitHatH B PStar Phat ℓ)) :=
  ((continuous_tuckerH B ℓ).tendsto (limitHatTuple PStar Phat ℓ)).comp
    (tendsto_gsTuple_limitHatTuple hP hPhat ℓ)
end LimitConvergence

end Papers.arxiv_2605_17793
