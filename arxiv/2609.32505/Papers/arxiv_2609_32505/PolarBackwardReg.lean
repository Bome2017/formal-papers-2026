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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2609_32505.PolarBackward
public import Papers.arxiv_2609_32505.TikhonovModulus

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regularized Polar Backward Pass and $O(\varepsilon^{1/4})$ Perturbation Bound

Formalization of the Tikhonov-regularized polar backward pass and uniform $O(\varepsilon^{1/4})$
perturbation stability from Section 5.1 and Appendix E of Parkina, Tsyganov, Kudriashov, Samsonov,
and Rakhuba, *Fast Differentiable SVD on GPU via Polar Decomposition* (`arXiv:2609.32505v1`):

1. **Regularized polar backward operators and Kronecker-sum normal equations**:
   Tikhonov-regularized inverse `polarRegInv`, symmetrized Lyapunov right-hand side
   `polarRegRhs`, regularized pairwise singular-value sum mask `polarRegSumMask`,
   regularized Lyapunov solver `polarRegLyapunovSol`, regularized gradient
   `polarRegBackwardGrad`, and exact identifications with `tikhonovMatSolve`,
   `tikhonovVecSolve`, and `Matrix.tikhonovMatrix`.
2. **Intermediate bounds and uniform $O(\varepsilon^{1/4})$ perturbation theorem**:
   Jordan–Wielandt polar perturbation (`polarSymmFactor_perturbation_le`),
   $O(\varepsilon^{1/2})$ bounds on `polarRegInv` and `polarRegRhs`,
   $O(\varepsilon^{1/4})$ bounds on `polarRegLyapunovSol` and `polarRegBackwardGrad`
   (together with automatic full column rank preservation), and $\varepsilon \to 0^+$ limit
   theorems.
3. **Full-column-rank $3 \times 2$ benchmark witness**:
   concrete rectangular witness `polarBackward_witness_fin3_fin2` with non-diagonal $H$,
   Givens-rotated eigenbasis $V$, distinct singular values, and asymmetric incoming sensitivity
   jointly instantiating exact Fréchet differentiability, nonzero gradient, $\varepsilon \to 0^+$
   convergence, and the uniform $O(\varepsilon^{1/4})$ perturbation bound.

## Main declarations

* Regularized operators and normal equations: `polarRegInv`,
  `polarRegInv_eq_mul_inv_of_pos`, `sq_add_smul_one_mul_polarRegInv`,
  `polarRegInv_eq_sq_add_smul_one_inv_mul`, `polarRegInv_eq_tikhonovMatSolve`,
  `polarRegInv_eq_tikhonovMatrix`, `polarRegRhs`,
  `symmPart_sub_inv_mul_transpose_eq`, `polarRegSumMask`,
  `polarRegLyapunovSol`, `polarRegBackwardGrad`,
  `kronecker_lyapunov_mulVec_vec`,
  `kronecker_tikhonov_normal_eq_polarRegLyapunovSol`,
  `toLp_vec_polarRegLyapunovSol_eq_tikhonovVecSolve`,
  `toLp_vec_polarRegLyapunovSol_eq_tikhonovMatrix`.
* Perturbation bounds and $\varepsilon \to 0^+$ convergence:
  `polarSymmFactor_perturbation_le`,
  `exists_polarRegInv_sub_inv_le`, `exists_polarRegRhs_sub_le`,
  `exists_polarRegLyapunovSol_sub_le`,
  `exists_polarBackwardGrad_sub_polarRegBackwardGrad_le`,
  `exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq`,
  `tendsto_polarRegBackwardGrad_nhdsGT_zero`,
  `tendsto_polarRegBackwardGrad_perturbed_nhdsGT_zero`.
* Concrete $3 \times 2$ witness: `polarBackward_witness_fin3_fin2`.

## Source correspondence

* Section 5.1 (`text/backward_svd.tex`, `\label{prop:regularized_polar}`,
  `\label{alg:polar_backward}`):
  `polarRegInv`, `polarRegRhs`, `polarRegSumMask`,
  `polarRegLyapunovSol`, `polarRegBackwardGrad`,
  `exists_polarBackwardGrad_sub_polarRegBackwardGrad_le`,
  `exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq`,
  `tendsto_polarRegBackwardGrad_nhdsGT_zero`,
  `tendsto_polarRegBackwardGrad_perturbed_nhdsGT_zero`.
* Appendix E (`appendix.tex`, `\label{appendix:regularized_polar}`: `\eqref{eq:regpolar:H_pert}`,
  `\eqref{eq:regpolar:Hinv_bound}`, `\eqref{eq:regpolar:B_bound}`, `\eqref{eq:regpolar:X_bound}`,
  Kronecker-sum Tikhonov normal equations):
  `polarSymmFactor_perturbation_le`, `exists_polarRegInv_sub_inv_le`,
  `exists_polarRegRhs_sub_le`, `kronecker_tikhonov_normal_eq_polarRegLyapunovSol`,
  `toLp_vec_polarRegLyapunovSol_eq_tikhonovVecSolve`,
  `toLp_vec_polarRegLyapunovSol_eq_tikhonovMatrix`,
  `exists_polarRegLyapunovSol_sub_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius MatrixOrder
  RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Regularized Polar Backward Operators and Kronecker-Sum Normal Equations -/

section RegularizedOperators

private theorem isSymm_conj_right {n : Type*} [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (Q : Matrix n n ℝ) : (Q * P * Qᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]

/-- Tikhonov-regularized spectral inverse
$V \mathrm{diag}\bigl(\sigma_i / (\sigma_i^2 + \varepsilon^{1/2})\bigr) V^\top$ of the symmetric
polar factor $H = V \mathrm{diag}(\sigma) V^\top$. -/
noncomputable def polarRegInv {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (ε : ℝ) : Matrix n n ℝ :=
  V * diagonal (fun i ↦ σ i / (σ i ^ 2 + ε ^ (1 / 2 : ℝ))) * Vᵀ

/-- Definitional expansion of `polarRegInv`. -/
theorem polarRegInv_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (ε : ℝ) :
    polarRegInv V σ ε = V * diagonal (fun i ↦ σ i / (σ i ^ 2 + ε ^ (1 / 2 : ℝ))) * Vᵀ := rfl

/-- `polarRegInv` is always symmetric. -/
theorem isSymm_polarRegInv {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) (ε : ℝ) : (polarRegInv V σ ε).IsSymm :=
  isSymm_conj_right (isSymm_diagonal _) V

/-- For `0 < ε`, `polarRegInv V σ ε` equals the diagonal-matrix inverse expression
`V * (diagonal σ * (diagonal σ ^ 2 + (ε ^ (1 / 2 : ℝ)) • 1)⁻¹) * Vᵀ`. -/
theorem polarRegInv_eq_mul_inv_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (σ : n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    polarRegInv V σ ε =
      V * (diagonal σ * (diagonal σ ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ))⁻¹) * Vᵀ := by
  set α : ℝ := ε ^ (1 / 2 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos hε _
  let D : Matrix n n ℝ := diagonal σ ^ 2 + α • (1 : Matrix n n ℝ)
  let Di : Matrix n n ℝ := diagonal (fun i ↦ (σ i ^ 2 + α)⁻¹)
  have hDDi : D * Di = 1 := by
    have hD_eq : D = diagonal (fun i ↦ σ i ^ 2 + α) := by
      ext i j; by_cases hij : i = j <;> simp [D, sq, diagonal_mul_diagonal, hij]
    rw [hD_eq, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) hα).ne']
    · simp [hij]
  have hdet : IsUnit D.det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦
      zero_ne_one (by simpa only [det_mul, h0, zero_mul, det_one] using congrArg det hDDi)
  have hD_inv : D⁻¹ = Di := by
    calc D⁻¹ = D⁻¹ * (D * Di) := by rw [hDDi, Matrix.mul_one]
      _ = (D⁻¹ * D) * Di := (Matrix.mul_assoc D⁻¹ D Di).symm
      _ = Di := by rw [nonsing_inv_mul D hdet, Matrix.one_mul]
  rw [polarRegInv_def]
  change V * diagonal (fun i ↦ σ i / (σ i ^ 2 + α)) * Vᵀ = V * (diagonal σ * D⁻¹) * Vᵀ
  rw [hD_inv, diagonal_mul_diagonal]
  simp only [div_eq_mul_inv]

/-- Normal-equation identity `(H ^ 2 + ε ^ (1 / 2) • 1) * polarRegInv V σ ε = H` for `0 < ε` and
`H = V * diagonal σ * Vᵀ` with `V ∈ orthogonalGroup n ℝ`. -/
theorem sq_add_smul_one_mul_polarRegInv {n : Type*} [Fintype n] [DecidableEq n]
    {H V : Matrix n n ℝ} {σ : n → ℝ} {ε : ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ) (hε : 0 < ε) :
    (H ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ)) * polarRegInv V σ ε = H := by
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  set α : ℝ := ε ^ (1 / 2 : ℝ)
  have hα : 0 < α := Real.rpow_pos_of_pos hε _
  have hH2 : H ^ 2 + α • (1 : Matrix n n ℝ) = V * diagonal (fun i ↦ σ i ^ 2 + α) * Vᵀ := by
    have hsq : H ^ 2 = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
      calc H ^ 2 = (V * diagonal σ * Vᵀ) * (V * diagonal σ * Vᵀ) := by rw [sq, hH]
        _ = V * (diagonal σ * (Vᵀ * V) * diagonal σ) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
            rw [hVtV, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
    have hsm : α • (1 : Matrix n n ℝ) = V * diagonal (fun _ ↦ α) * Vᵀ := by
      calc α • (1 : Matrix n n ℝ) = α • (V * Vᵀ) := by rw [hVVt]
        _ = V * (α • 1) * Vᵀ := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = V * diagonal (fun _ ↦ α) * Vᵀ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsq, hsm, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  rw [hH2, polarRegInv_def]
  calc (V * diagonal (fun i ↦ σ i ^ 2 + α) * Vᵀ) *
          (V * diagonal (fun i ↦ σ i / (σ i ^ 2 + α)) * Vᵀ)
      = V * (diagonal (fun i ↦ σ i ^ 2 + α) * (Vᵀ * V) *
          diagonal (fun i ↦ σ i / (σ i ^ 2 + α))) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = H := by
        rw [hVtV, Matrix.mul_one, diagonal_mul_diagonal, hH]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij
          simp [mul_div_cancel₀ (σ i) (add_pos_of_nonneg_of_pos (sq_nonneg _) hα).ne']
        · simp [hij]

/-- Basis-independent matrix formula `polarRegInv V σ ε = (H ^ 2 + ε ^ (1 / 2) • 1)⁻¹ * H` when
`V ∈ orthogonalGroup n ℝ`, `H = V * diagonal σ * Vᵀ`, and `0 < ε`. -/
theorem polarRegInv_eq_sq_add_smul_one_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H V : Matrix n n ℝ} {σ : n → ℝ} {ε : ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ) (hε : 0 < ε) :
    polarRegInv V σ ε = (H ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ))⁻¹ * H := by
  have hHs : H.IsSymm := hH ▸ isSymm_conj_right (isSymm_diagonal σ) V
  have hα : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hsq_tr : H ^ 2 = Hᵀ * H := by rw [hHs.eq, sq]
  have hdet : IsUnit (H ^ 2 + (ε ^ (1 / 2 : ℝ)) • (1 : Matrix n n ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp (hsq_tr ▸ isUnit_transpose_mul_self_add_smul_one H hα)
  calc polarRegInv V σ ε
      = (H ^ 2 + (ε ^ (1 / 2 : ℝ)) • 1)⁻¹ *
          ((H ^ 2 + (ε ^ (1 / 2 : ℝ)) • 1) * polarRegInv V σ ε) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (H ^ 2 + (ε ^ (1 / 2 : ℝ)) • 1)⁻¹ * H := by rw [sq_add_smul_one_mul_polarRegInv hV hH hε]

/-- Identification of `polarRegInv` with `tikhonovMatSolve H (ε ^ (1 / 2 : ℝ)) 1`. -/
theorem polarRegInv_eq_tikhonovMatSolve {n : Type*} [Fintype n] [DecidableEq n]
    {H V : Matrix n n ℝ} {σ : n → ℝ} {ε : ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ) (hε : 0 < ε) :
    polarRegInv V σ ε = tikhonovMatSolve H (ε ^ (1 / 2 : ℝ)) 1 := by
  have hHs : H.IsSymm := hH ▸ isSymm_conj_right (isSymm_diagonal σ) V
  have hsq_tr : Hᵀ * H = H ^ 2 := by rw [hHs.eq, sq]
  rw [tikhonovMatSolve_def, Matrix.mul_one, hsq_tr, hHs.eq,
    polarRegInv_eq_sq_add_smul_one_inv_mul hV hH hε]

/-- Identification of `polarRegInv` with `H.tikhonovMatrix (ε ^ (1 / 2 : ℝ))`. -/
theorem polarRegInv_eq_tikhonovMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {H V : Matrix n n ℝ} {σ : n → ℝ} {ε : ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ) (hε : 0 < ε) :
    polarRegInv V σ ε = H.tikhonovMatrix (ε ^ (1 / 2 : ℝ)) := by
  rw [polarRegInv_eq_tikhonovMatSolve hV hH hε, tikhonovMatSolve_eq_tikhonovMatrix_mul,
    Matrix.mul_one]

/-- Symmetrized regularized Lyapunov right-hand side
$\widetilde B_\varepsilon = (\overline H - \widetilde H_\varepsilon^{-1} \widetilde M^\top
\overline W \widetilde H_\varepsilon^{-1})_{\mathrm{sym}}$. -/
noncomputable def polarRegRhs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Mtilde : Matrix m n ℝ) (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) (ε : ℝ) : Matrix n n ℝ :=
  symmPart (Hbar - polarRegInv Vtilde σtilde ε * Mtildeᵀ * Wbar * polarRegInv Vtilde σtilde ε)

/-- Definitional expansion of `polarRegRhs`. -/
theorem polarRegRhs_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Mtilde : Matrix m n ℝ) (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) (ε : ℝ) :
    polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε =
      symmPart
        (Hbar - polarRegInv Vtilde σtilde ε * Mtildeᵀ * Wbar * polarRegInv Vtilde σtilde ε) := rfl

/-- `polarRegRhs` is always symmetric. -/
theorem isSymm_polarRegRhs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Mtilde : Matrix m n ℝ) (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) (ε : ℝ) :
    (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε).IsSymm := isSymm_symmPart _

/-- At any full-column-rank right polar decomposition `IsRightPolarDecomp M W H`, `H⁻¹ * Mᵀ = Wᵀ`,
identifying `symmPart (Hbar - H⁻¹ * Mᵀ * Wbar * H⁻¹)` with `symmPart (Hbar - Wᵀ * Wbar * H⁻¹)`. -/
theorem symmPart_sub_inv_mul_transpose_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H : Matrix n n ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    H⁻¹ * Mᵀ = Wᵀ ∧
      symmPart (Hbar - H⁻¹ * Mᵀ * Wbar * H⁻¹) = symmPart (Hbar - Wᵀ * Wbar * H⁻¹) := by
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp
    (hpol.eq_polarSymmFactor ▸ isUnit_polarSymmFactor_of_rank_eq_card hrank)
  have hHMt : H⁻¹ * Mᵀ = Wᵀ := by
    calc H⁻¹ * Mᵀ = H⁻¹ * (H * Wᵀ) := by rw [hpol.eq_mul, transpose_mul, hpol.isSymm.eq]
      _ = (H⁻¹ * H) * Wᵀ := (Matrix.mul_assoc H⁻¹ H Wᵀ).symm
      _ = Wᵀ := by rw [nonsing_inv_mul H hdet, Matrix.one_mul]
  exact ⟨hHMt, by rw [hHMt]⟩

/-- Tikhonov-regularized pairwise singular-value sum mask with entries
$(\sigma_i + \sigma_j) / ((\sigma_i + \sigma_j)^2 + \varepsilon^{1/4})$. -/
noncomputable def polarRegSumMask {n : Type*} (σ : n → ℝ) (ε : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (σ i + σ j) / ((σ i + σ j) ^ 2 + ε ^ (1 / 4 : ℝ))

/-- Definitional expansion of `polarRegSumMask`. -/
theorem polarRegSumMask_def {n : Type*} (σ : n → ℝ) (ε : ℝ) :
    polarRegSumMask σ ε =
      Matrix.of fun i j ↦ (σ i + σ j) / ((σ i + σ j) ^ 2 + ε ^ (1 / 4 : ℝ)) := rfl

@[simp, grind =]
theorem polarRegSumMask_apply {n : Type*} (σ : n → ℝ) (ε : ℝ) (i j : n) :
    polarRegSumMask σ ε i j = (σ i + σ j) / ((σ i + σ j) ^ 2 + ε ^ (1 / 4 : ℝ)) := rfl

/-- `polarRegSumMask σ ε` is always symmetric. -/
theorem isSymm_polarRegSumMask {n : Type*} (σ : n → ℝ) (ε : ℝ) :
    (polarRegSumMask σ ε).IsSymm := by
  ext i j; simp only [transpose_apply, polarRegSumMask_apply, add_comm]

/-- Tikhonov-regularized spectral Lyapunov solver
$\widetilde X_\varepsilon = \widetilde V \bigl(\mathrm{polarRegSumMask}(\widetilde\sigma,
\varepsilon) \odot (\widetilde V^\top \widetilde B \widetilde V)\bigr) \widetilde V^\top$. -/
noncomputable def polarRegLyapunovSol {n : Type*} [Fintype n]
    (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ) (Btilde : Matrix n n ℝ) (ε : ℝ) : Matrix n n ℝ :=
  Vtilde * (polarRegSumMask σtilde ε ⊙ (Vtildeᵀ * Btilde * Vtilde)) * Vtildeᵀ

/-- Definitional expansion of `polarRegLyapunovSol`. -/
theorem polarRegLyapunovSol_def {n : Type*} [Fintype n]
    (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ) (Btilde : Matrix n n ℝ) (ε : ℝ) :
    polarRegLyapunovSol Vtilde σtilde Btilde ε =
      Vtilde * (polarRegSumMask σtilde ε ⊙ (Vtildeᵀ * Btilde * Vtilde)) * Vtildeᵀ := rfl

/-- `polarRegLyapunovSol` preserves symmetry when `Btilde` is symmetric. -/
theorem isSymm_polarRegLyapunovSol {n : Type*} [Fintype n]
    (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ) {Btilde : Matrix n n ℝ} (hB : Btilde.IsSymm) (ε : ℝ) :
    (polarRegLyapunovSol Vtilde σtilde Btilde ε).IsSymm := by
  rw [polarRegLyapunovSol_def]
  refine isSymm_conj_right ?_ Vtilde
  rw [IsSymm, transpose_hadamard, (isSymm_polarRegSumMask σtilde ε).eq, transpose_mul,
    transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]

/-- Regularized polar backward gradient
$\overline{\widetilde M}_\varepsilon = \overline W \widetilde H_\varepsilon^{-1} +
2 \widetilde M \widetilde X_\varepsilon$. -/
noncomputable def polarRegBackwardGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Mtilde : Matrix m n ℝ) (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) (ε : ℝ) : Matrix m n ℝ :=
  Wbar * polarRegInv Vtilde σtilde ε +
    (2 : ℝ) • (Mtilde *
      polarRegLyapunovSol Vtilde σtilde (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε)

/-- Definitional expansion of `polarRegBackwardGrad`. -/
theorem polarRegBackwardGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Mtilde : Matrix m n ℝ) (Vtilde : Matrix n n ℝ) (σtilde : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) (ε : ℝ) :
    polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε =
      Wbar * polarRegInv Vtilde σtilde ε +
        (2 : ℝ) • (Mtilde *
          polarRegLyapunovSol Vtilde σtilde (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε) := rfl

/-- Vectorization identity `(1 ⊗ₖ H + H ⊗ₖ 1) *ᵥ X.vec = (H * X + X * H).vec` for symmetric `H`. -/
theorem kronecker_lyapunov_mulVec_vec {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) (X : Matrix n n ℝ) :
    ((1 : Matrix n n ℝ) ⊗ₖ H + H ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ X.vec = (H * X + X * H).vec := by
  have hv := vec_add_mul_transpose_eq_kroneckerSum_mulVec H H X
  rw [hH.eq, kroneckerSum_def, add_comm (H ⊗ₖ 1)] at hv
  exact hv.symm

/-- Exact Kronecker-sum Tikhonov normal equation
`((1 ⊗ₖ Htilde + Htilde ⊗ₖ 1)ᵀ * (1 ⊗ₖ Htilde + Htilde ⊗ₖ 1) + ε ^ (1 / 4) • 1) *ᵥ
(polarRegLyapunovSol Vtilde σtilde Btilde ε).vec = (1 ⊗ₖ Htilde + Htilde ⊗ₖ 1)ᵀ *ᵥ Btilde.vec`
for `Vtilde ∈ orthogonalGroup n ℝ`, `Htilde = Vtilde * diagonal σtilde * Vtildeᵀ`, and `0 < ε`. -/
theorem kronecker_tikhonov_normal_eq_polarRegLyapunovSol {n : Type*} [Fintype n] [DecidableEq n]
    {Htilde Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} {ε : ℝ}
    (hV : Vtilde ∈ orthogonalGroup n ℝ) (hH : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ)
    (hε : 0 < ε) (Btilde : Matrix n n ℝ) :
    let Atilde : Matrix (n × n) (n × n) ℝ := (1 : Matrix n n ℝ) ⊗ₖ Htilde + Htilde ⊗ₖ 1
    (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1) *ᵥ
      (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec = Atildeᵀ *ᵥ Btilde.vec := by
  intro Atilde
  have hVVt : Vtilde * Vtildeᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  have hHs : Htilde.IsSymm := hH ▸ isSymm_conj_right (isSymm_diagonal σtilde) Vtilde
  have hAt : Atildeᵀ = Atilde := by
    simp only [Atilde, transpose_add, transpose_kronecker, transpose_one, hHs.eq]
  set β : ℝ := ε ^ (1 / 4 : ℝ)
  have hβ : 0 < β := Real.rpow_pos_of_pos hε _
  set Xε : Matrix n n ℝ := polarRegLyapunovSol Vtilde σtilde Btilde ε
  set C : Matrix n n ℝ := Vtildeᵀ * Btilde * Vtilde
  set M : Matrix n n ℝ := polarRegSumMask σtilde ε ⊙ C
  have hB_eq : Btilde = Vtilde * C * Vtildeᵀ := by
    calc Btilde = (Vtilde * Vtildeᵀ) * Btilde * (Vtilde * Vtildeᵀ) := by
          rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = Vtilde * C * Vtildeᵀ := by simp only [C, Matrix.mul_assoc]
  have hmat : Htilde * (Htilde * Xε + Xε * Htilde) + (Htilde * Xε + Xε * Htilde) * Htilde +
      β • Xε = Htilde * Btilde + Btilde * Htilde := by
    change Htilde * (Htilde * (Vtilde * M * Vtildeᵀ) + (Vtilde * M * Vtildeᵀ) * Htilde) +
      (Htilde * (Vtilde * M * Vtildeᵀ) + (Vtilde * M * Vtildeᵀ) * Htilde) * Htilde +
      β • (Vtilde * M * Vtildeᵀ) = Htilde * Btilde + Btilde * Htilde
    have hsm : β • (Vtilde * M * Vtildeᵀ) = Vtilde * (β • M) * Vtildeᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [conj_lyapunov_orthogonal hV hH M,
      conj_lyapunov_orthogonal hV hH (diagonal σtilde * M + M * diagonal σtilde),
      hsm, ← Matrix.add_mul, ← Matrix.mul_add]
    conv_rhs => rw [hB_eq, conj_lyapunov_orthogonal hV hH C]
    congr 2; ext i j
    have hden : (σtilde i + σtilde j) ^ 2 + β ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hβ).ne'
    simp only [M, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
      hadamard_apply, polarRegSumMask_apply, smul_eq_mul]
    field_simp [hden]; ring
  rw [hAt, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec,
    kronecker_lyapunov_mulVec_vec hHs Xε,
    kronecker_lyapunov_mulVec_vec hHs (Htilde * Xε + Xε * Htilde),
    kronecker_lyapunov_mulVec_vec hHs Btilde, ← vec_smul, ← vec_add, hmat]

/-- Identification of the vectorized regularized Lyapunov solution `polarRegLyapunovSol` with
`tikhonovVecSolve` on `EuclideanSpace ℝ (n × n)` for `Atilde = 1 ⊗ₖ Htilde + Htilde ⊗ₖ 1`.
-/
theorem toLp_vec_polarRegLyapunovSol_eq_tikhonovVecSolve {n : Type*} [Fintype n] [DecidableEq n]
    {Htilde Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} {ε : ℝ}
    (hV : Vtilde ∈ orthogonalGroup n ℝ) (hH : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ)
    (hε : 0 < ε) (Btilde : Matrix n n ℝ) :
    WithLp.toLp 2 (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec =
      tikhonovVecSolve ((1 : Matrix n n ℝ) ⊗ₖ Htilde + Htilde ⊗ₖ 1)
        (ε ^ (1 / 4 : ℝ)) (WithLp.toLp 2 Btilde.vec) := by
  let Atilde : Matrix (n × n) (n × n) ℝ := (1 : Matrix n n ℝ) ⊗ₖ Htilde + Htilde ⊗ₖ 1
  have hβ : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hdet : IsUnit (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_smul_one Atilde hβ)
  have heq : (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1) *ᵥ
      (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec =
      (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1) *ᵥ
      (tikhonovVecSolve Atilde (ε ^ (1 / 4 : ℝ)) (WithLp.toLp 2 Btilde.vec)).ofLp :=
    (kronecker_tikhonov_normal_eq_polarRegLyapunovSol hV hH hε Btilde).trans
      (transpose_mul_self_add_smul_one_mulVec_tikhonovVecSolve Atilde hβ
        (WithLp.toLp 2 Btilde.vec)).symm
  have hinj : (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec =
      (tikhonovVecSolve Atilde (ε ^ (1 / 4 : ℝ)) (WithLp.toLp 2 Btilde.vec)).ofLp := by
    calc (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec
        = ((Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1)⁻¹ *
            (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1)) *ᵥ
            (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec := by
            rw [nonsing_inv_mul _ hdet, one_mulVec]
      _ = (Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1)⁻¹ *ᵥ
            ((Atildeᵀ * Atilde + (ε ^ (1 / 4 : ℝ)) • 1) *ᵥ
              (tikhonovVecSolve Atilde (ε ^ (1 / 4 : ℝ)) (WithLp.toLp 2 Btilde.vec)).ofLp) := by
            rw [← mulVec_mulVec, heq]
      _ = (tikhonovVecSolve Atilde (ε ^ (1 / 4 : ℝ)) (WithLp.toLp 2 Btilde.vec)).ofLp := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  ext ij; exact congr_fun hinj ij

/-- Identification of the vectorized regularized Lyapunov solution `polarRegLyapunovSol` with
`(((1 : Matrix n n ℝ) ⊗ₖ Htilde + Htilde ⊗ₖ 1).tikhonovMatrix (ε ^ (1 / 4 : ℝ))).toEuclideanLin`.
-/
theorem toLp_vec_polarRegLyapunovSol_eq_tikhonovMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {Htilde Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} {ε : ℝ}
    (hV : Vtilde ∈ orthogonalGroup n ℝ) (hH : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ)
    (hε : 0 < ε) (Btilde : Matrix n n ℝ) :
    WithLp.toLp 2 (polarRegLyapunovSol Vtilde σtilde Btilde ε).vec =
      (((1 : Matrix n n ℝ) ⊗ₖ Htilde + Htilde ⊗ₖ 1).tikhonovMatrix
        (ε ^ (1 / 4 : ℝ))).toEuclideanLin (WithLp.toLp 2 Btilde.vec) := by
  rw [toLp_vec_polarRegLyapunovSol_eq_tikhonovVecSolve hV hH hε Btilde,
    tikhonovVecSolve_eq_tikhonovMatrix_toEuclideanLin]

end RegularizedOperators

/-! ### 2. Perturbation Bounds and $O(\varepsilon^{1/4})$ Convergence -/

section PerturbationBounds

/-- Jordan–Wielandt Frobenius perturbation bound for the symmetric polar factors of two right
polar decompositions: `‖H - Htilde‖ ≤ √2 * ‖M - Mtilde‖`, and hence `‖H - Htilde‖ ≤ √2 * ε`
whenever `‖M - Mtilde‖ ≤ ε`. -/
theorem polarSymmFactor_perturbation_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Mtilde Wtilde : Matrix m n ℝ} {H Htilde : Matrix n n ℝ} {ε : ℝ}
    (hpol : IsRightPolarDecomp M W H) (hpol_tilde : IsRightPolarDecomp Mtilde Wtilde Htilde)
    (hM_err : ‖M - Mtilde‖ ≤ ε) :
    ‖H - Htilde‖ ≤ Real.sqrt 2 * ‖M - Mtilde‖ ∧ ‖H - Htilde‖ ≤ Real.sqrt 2 * ε := by
  have h1 : ‖H - Htilde‖ ≤ Real.sqrt 2 * ‖M - Mtilde‖ := by
    rw [hpol.eq_polarSymmFactor, hpol_tilde.eq_polarSymmFactor, polarSymmFactor_def,
      polarSymmFactor_def]
    exact frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul M Mtilde
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hM_err (Real.sqrt_nonneg 2))⟩

private theorem frobenius_norm_diagonal_le_of_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    ‖diagonal d‖ ≤ Real.sqrt (Fintype.card n) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlhs : ∑ i : n, ∑ j : n, (diagonal d i j) ^ 2 = ∑ i : n, (d i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne' _ hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))), diagonal_apply_eq]
  rw [hlhs, show (Fintype.card n : ℝ) * C ^ 2 = ∑ _i : n, C ^ 2 by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← sq_abs (d i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2

private theorem frobenius_norm_hadamard_le_of_abs_le {n : Type*} [Fintype n]
    {F A : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ i j, |F i j| ≤ C) :
    ‖F ⊙ A‖ ≤ C * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg A))).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadamard_apply, mul_pow, ← sq_abs (F i j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2) (sq_nonneg _)

private theorem frobenius_norm_mul4_le {p q r s t : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] [Fintype t] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (C : Matrix r s ℝ)
    (D : Matrix s t ℝ) : ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _)
      (norm_nonneg _))) (norm_nonneg _))

private theorem symmPart_sub {n : Type*} (A B : Matrix n n ℝ) :
    symmPart (A - B) = symmPart A - symmPart B := by
  ext i j; simp only [symmPart_apply, Matrix.sub_apply]; ring

private theorem rpow_chain_of_pos_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε ≤ ε ^ (1 / 2 : ℝ) ∧ ε ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 4 : ℝ) ∧ ε ^ (1 / 4 : ℝ) ≤ 1 :=
  ⟨(Real.rpow_one ε).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)),
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num),
    Real.rpow_le_one hε.le hε1 (by norm_num)⟩

private theorem eigenvalue_ge_half_of_frobenius_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ Q₀ Htilde Vtilde : Matrix n n ℝ} {σ₀ σtilde : n → ℝ} {δ : ℝ}
    (hQ₀ : Q₀ ∈ orthogonalGroup n ℝ) (hEVD₀ : H₀ = Q₀ * diagonal σ₀ * Q₀ᵀ)
    (hδ : ∀ i, δ ≤ σ₀ i) (hVtilde : Vtilde ∈ orthogonalGroup n ℝ)
    (hHtilde : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ)
    (hdist : ‖H₀ - Htilde‖ ≤ δ / 2) (i : n) : δ / 2 ≤ σtilde i := by
  let v : n → ℝ := fun k ↦ Vtilde k i
  have hVtV : Vtildeᵀ * Vtilde = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hVtilde
  have hvv : v ⬝ᵥ v = 1 := by
    simpa only [v, dotProduct, Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hVtV i) i
  have hHv : Htilde *ᵥ v = σtilde i • v := by
    ext k
    have hmul := congr_fun (congr_fun (orthogonal_conj_diagonal_mul_self hVtilde σtilde) k) i
    rw [← hHtilde, Matrix.mul_apply, mul_diagonal] at hmul
    simpa only [v, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (σtilde i)] using hmul
  have hvHv : v ⬝ᵥ (Htilde *ᵥ v) = σtilde i := by
    rw [hHv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hH₀_lb := dotProduct_mulVec_ge_of_orthogonal_evd hQ₀ hEVD₀ hδ v
  have hdiff_ub := abs_dotProduct_mulVec_le_frobenius_norm (H₀ - Htilde) v
  have hsplit : v ⬝ᵥ (H₀ *ᵥ v) - v ⬝ᵥ ((H₀ - Htilde) *ᵥ v) = v ⬝ᵥ (Htilde *ᵥ v) := by
    rw [← dotProduct_sub, ← sub_mulVec, sub_sub_cancel]
  rw [hvv, mul_one] at hH₀_lb hdiff_ub
  linarith [le_abs_self (v ⬝ᵥ ((H₀ - Htilde) *ᵥ v))]

private theorem polarRegInv_sub_inv_le_aux {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ Htilde Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} {δ ε : ℝ}
    (hδ_pos : 0 < δ) (hdet₀ : IsUnit H₀.det) (hVtilde : Vtilde ∈ orthogonalGroup n ℝ)
    (hHtilde : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ)
    (hH_pert : ‖H₀ - Htilde‖ ≤ Real.sqrt 2 * ε) (hσtilde_lb : ∀ i, δ / 2 ≤ σtilde i)
    (hdet_tilde : IsUnit Htilde.det) (hε : 0 < ε) (hε_half : ε ≤ ε ^ (1 / 2 : ℝ)) :
    ‖polarRegInv Vtilde σtilde ε - H₀⁻¹‖ ≤
      (1 + Real.sqrt (Fintype.card n) * (8 / δ ^ 3) +
        Real.sqrt (Fintype.card n) * (2 / δ) * Real.sqrt 2 * ‖H₀⁻¹‖) * ε ^ (1 / 2 : ℝ) := by
  set N : ℝ := Real.sqrt (Fintype.card n)
  have hα_pos : 0 < ε ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hσtilde_pos : ∀ i, 0 < σtilde i := fun i ↦ lt_of_lt_of_le (half_pos hδ_pos) (hσtilde_lb i)
  have hVVt : Vtilde * Vtildeᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hVtilde
  have hVtV : Vtildeᵀ * Vtilde = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hVtilde
  let Dinv : Matrix n n ℝ := Vtilde * diagonal (fun i ↦ (σtilde i)⁻¹) * Vtildeᵀ
  have hHtilde_inv : Htilde⁻¹ = Dinv := by
    have hmul1 : Htilde * Dinv = 1 := by
      calc Htilde * Dinv
          = Vtilde * (diagonal σtilde * (Vtildeᵀ * Vtilde) *
              diagonal (fun i ↦ (σtilde i)⁻¹)) * Vtildeᵀ := by
              rw [hHtilde]; simp only [Dinv, Matrix.mul_assoc]
        _ = Vtilde * 1 * Vtildeᵀ := by
              rw [hVtV, Matrix.mul_one, diagonal_mul_diagonal]
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp [(hσtilde_pos i).ne']
              · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hVVt]
    calc Htilde⁻¹ = Htilde⁻¹ * (Htilde * Dinv) := by rw [hmul1, Matrix.mul_one]
      _ = (Htilde⁻¹ * Htilde) * Dinv := (Matrix.mul_assoc Htilde⁻¹ Htilde Dinv).symm
      _ = Dinv := by rw [nonsing_inv_mul Htilde hdet_tilde, Matrix.one_mul]
  have hHtilde_inv_norm : ‖Htilde⁻¹‖ ≤ N * (2 / δ) := by
    rw [hHtilde_inv]
    change ‖Vtilde * diagonal (fun i ↦ (σtilde i)⁻¹) * Vtildeᵀ‖ ≤ N * (2 / δ)
    rw [frobenius_norm_conj_orthogonal_right hVtilde]
    refine frobenius_norm_diagonal_le_of_abs_le (by positivity) fun i ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hσtilde_pos i)), ← one_div]
    exact (one_div_le_one_div_of_le (half_pos hδ_pos) (hσtilde_lb i)).trans_eq (by ring)
  have hpart1 : ‖polarRegInv Vtilde σtilde ε - Htilde⁻¹‖ ≤
      N * (8 / δ ^ 3) * ε ^ (1 / 2 : ℝ) := by
    have hsub_d : polarRegInv Vtilde σtilde ε - Htilde⁻¹ =
        Vtilde * diagonal (fun i ↦ σtilde i / (σtilde i ^ 2 + ε ^ (1 / 2 : ℝ)) -
          (σtilde i)⁻¹) * Vtildeᵀ := by
      rw [polarRegInv_def, hHtilde_inv, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub_d, frobenius_norm_conj_orthogonal_right hVtilde, mul_assoc]
    refine frobenius_norm_diagonal_le_of_abs_le (by positivity) fun i ↦ ?_
    set s := σtilde i
    have hs : δ / 2 ≤ s := hσtilde_lb i
    have hs_pos : 0 < s := hσtilde_pos i
    have hden_pos : 0 < s * (s ^ 2 + ε ^ (1 / 2 : ℝ)) := by positivity
    have hden_lb : δ ^ 3 / 8 ≤ s * (s ^ 2 + ε ^ (1 / 2 : ℝ)) := by
      have hs2a : (δ / 2) ^ 2 ≤ s ^ 2 + ε ^ (1 / 2 : ℝ) := by
        linarith [pow_le_pow_left₀ (by positivity) hs 2]
      linarith [mul_le_mul hs hs2a (by positivity) hs_pos.le]
    have halg : s / (s ^ 2 + ε ^ (1 / 2 : ℝ)) - s⁻¹ =
        -(ε ^ (1 / 2 : ℝ) / (s * (s ^ 2 + ε ^ (1 / 2 : ℝ)))) := by
      have h1 : s ^ 2 + ε ^ (1 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hs_pos.ne', h1]; ring
    rw [halg, abs_neg, abs_of_pos (div_pos hα_pos hden_pos)]
    exact (div_le_div_of_nonneg_left hα_pos.le (by positivity) hden_lb).trans_eq (by ring)
  have hpart2 : ‖Htilde⁻¹ - H₀⁻¹‖ ≤ N * (2 / δ) * Real.sqrt 2 * ‖H₀⁻¹‖ * ε ^ (1 / 2 : ℝ) := by
    have hres : Htilde⁻¹ - H₀⁻¹ = Htilde⁻¹ * (H₀ - Htilde) * H₀⁻¹ := by
      calc Htilde⁻¹ - H₀⁻¹
          = Htilde⁻¹ * (H₀ * H₀⁻¹) - (Htilde⁻¹ * Htilde) * H₀⁻¹ := by
              rw [mul_nonsing_inv H₀ hdet₀, nonsing_inv_mul Htilde hdet_tilde,
                Matrix.mul_one, Matrix.one_mul]
        _ = Htilde⁻¹ * (H₀ - Htilde) * H₀⁻¹ := by
              rw [← Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hres]
    calc ‖Htilde⁻¹ * (H₀ - Htilde) * H₀⁻¹‖
        ≤ ‖Htilde⁻¹‖ * ‖H₀ - Htilde‖ * ‖H₀⁻¹‖ :=
            (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ (N * (2 / δ)) * (Real.sqrt 2 * ε) * ‖H₀⁻¹‖ := by gcongr
      _ = N * (2 / δ) * Real.sqrt 2 * ‖H₀⁻¹‖ * ε := by ring
      _ ≤ N * (2 / δ) * Real.sqrt 2 * ‖H₀⁻¹‖ * ε ^ (1 / 2 : ℝ) := by gcongr
  have htri : ‖polarRegInv Vtilde σtilde ε - H₀⁻¹‖ ≤
      ‖polarRegInv Vtilde σtilde ε - Htilde⁻¹‖ + ‖Htilde⁻¹ - H₀⁻¹‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (polarRegInv Vtilde σtilde ε - Htilde⁻¹) (Htilde⁻¹ - H₀⁻¹)
  linarith [show (0 : ℝ) ≤ 1 * ε ^ (1 / 2 : ℝ) by positivity]

private theorem polarRegRhs_sub_le_aux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M Mtilde Wbar : Matrix m n ℝ} {H₀ Hbar Vtilde : Matrix n n ℝ} {σtilde : n → ℝ} {c₁ ε : ℝ}
    (hc₁ : 0 ≤ c₁) (hBound1 : ‖polarRegInv Vtilde σtilde ε - H₀⁻¹‖ ≤ c₁ * ε ^ (1 / 2 : ℝ))
    (hM_err : ‖M - Mtilde‖ ≤ ε) (hε : 0 < ε) (hε_half : ε ≤ ε ^ (1 / 2 : ℝ))
    (hhalf_one : ε ^ (1 / 2 : ℝ) ≤ 1) :
    ‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε - symmPart (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹)‖ ≤
      (1 + c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) +
        ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) + ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁) * ε ^ (1 / 2 : ℝ) := by
  have hα_nonneg : 0 ≤ ε ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hε _).le
  set R := polarRegInv Vtilde σtilde ε
  have hR_norm : ‖R‖ ≤ ‖H₀⁻¹‖ + c₁ := by
    have htri : ‖R‖ ≤ ‖H₀⁻¹‖ + ‖R - H₀⁻¹‖ := by
      simpa only [add_sub_cancel] using norm_add_le H₀⁻¹ (R - H₀⁻¹)
    linarith [hBound1.trans (mul_le_mul_of_nonneg_left hhalf_one hc₁)]
  have hMt_norm : ‖Mtildeᵀ‖ ≤ ‖M‖ + 1 := by
    rw [frobenius_norm_transpose]
    have htri : ‖Mtilde‖ ≤ ‖M‖ + ‖M - Mtilde‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le M (M - Mtilde)
    linarith [hM_err.trans (hε_half.trans hhalf_one)]
  have hMt_diff : ‖Mtildeᵀ - Mᵀ‖ ≤ ε ^ (1 / 2 : ℝ) := by
    rw [← transpose_sub, frobenius_norm_transpose, norm_sub_rev]; exact hM_err.trans hε_half
  rw [polarRegRhs_def]
  change ‖symmPart (Hbar - R * Mtildeᵀ * Wbar * R) -
    symmPart (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹)‖ ≤ _
  rw [← symmPart_sub]
  have htele : (Hbar - R * Mtildeᵀ * Wbar * R) - (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹) =
      -((R - H₀⁻¹) * Mtildeᵀ * Wbar * R + H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R +
        H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hsym_le := frobenius_norm_symmPart_le
    ((Hbar - R * Mtildeᵀ * Wbar * R) - (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹))
  rw [htele, norm_neg] at hsym_le
  have ht1 : ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R‖ ≤
      c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) := by
    calc ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R‖
        ≤ ‖R - H₀⁻¹‖ * ‖Mtildeᵀ‖ * ‖Wbar‖ * ‖R‖ := frobenius_norm_mul4_le _ _ _ _
      _ ≤ (c₁ * ε ^ (1 / 2 : ℝ)) * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) := by gcongr
      _ = c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) := by ring
  have ht2 : ‖H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R‖ ≤
      ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) := by
    calc ‖H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R‖
        ≤ ‖H₀⁻¹‖ * ‖Mtildeᵀ - Mᵀ‖ * ‖Wbar‖ * ‖R‖ := frobenius_norm_mul4_le _ _ _ _
      _ ≤ ‖H₀⁻¹‖ * ε ^ (1 / 2 : ℝ) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) := by gcongr
      _ = ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) := by ring
  have ht3 : ‖H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖ ≤
      ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁ * ε ^ (1 / 2 : ℝ) := by
    have hMtn : ‖Mᵀ‖ = ‖M‖ := frobenius_norm_transpose M
    calc ‖H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖
        ≤ ‖H₀⁻¹‖ * ‖Mᵀ‖ * ‖Wbar‖ * ‖R - H₀⁻¹‖ := frobenius_norm_mul4_le _ _ _ _
      _ ≤ ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * (c₁ * ε ^ (1 / 2 : ℝ)) := by rw [hMtn]; gcongr
      _ = ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁ * ε ^ (1 / 2 : ℝ) := by ring
  have htri3 : ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R + H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R +
      H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖ ≤
      ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R‖ + ‖H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R‖ +
        ‖H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  have hsum : ‖symmPart ((Hbar - R * Mtildeᵀ * Wbar * R) -
      (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹))‖ ≤
      (c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) +
        ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) + ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁) * ε ^ (1 / 2 : ℝ) := by
    rw [htele]
    calc ‖symmPart (-((R - H₀⁻¹) * Mtildeᵀ * Wbar * R + H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R +
            H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)))‖
        ≤ ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R + H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R +
            H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖ := hsym_le
      _ ≤ ‖(R - H₀⁻¹) * Mtildeᵀ * Wbar * R‖ + ‖H₀⁻¹ * (Mtildeᵀ - Mᵀ) * Wbar * R‖ +
            ‖H₀⁻¹ * Mᵀ * Wbar * (R - H₀⁻¹)‖ := htri3
      _ ≤ c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) +
            ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) * ε ^ (1 / 2 : ℝ) +
            ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁ * ε ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  exact hsum.trans (by
    nlinarith [show (0 : ℝ) ≤ 1 * ε ^ (1 / 2 : ℝ) by positivity])

private theorem polarRegLyapunovSol_sub_le_aux {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ Q₀ Htilde Vtilde B₀ Btilde : Matrix n n ℝ} {σ₀ σtilde : n → ℝ} {δ c₂ ε : ℝ}
    (hδ_pos : 0 < δ) (hQ₀ : Q₀ ∈ orthogonalGroup n ℝ) (hEVD₀ : H₀ = Q₀ * diagonal σ₀ * Q₀ᵀ)
    (hσ₀ : ∀ i, 0 < σ₀ i) (hVtilde : Vtilde ∈ orthogonalGroup n ℝ)
    (hHtilde : Htilde = Vtilde * diagonal σtilde * Vtildeᵀ) (hσtilde_lb : ∀ i, δ / 2 ≤ σtilde i)
    (hH_pert : ‖H₀ - Htilde‖ ≤ Real.sqrt 2 * ε) (hc₂ : 0 ≤ c₂)
    (hBound2 : ‖Btilde - B₀‖ ≤ c₂ * ε ^ (1 / 2 : ℝ)) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖polarRegLyapunovSol Vtilde σtilde Btilde ε - lyapunovSymmSol Q₀ σ₀ B₀‖ ≤
      (1 + (‖B₀‖ + c₂) / δ ^ 3 + δ⁻¹ * (c₂ + 2 * Real.sqrt 2 * ‖lyapunovSymmSol Q₀ σ₀ B₀‖)) *
        ε ^ (1 / 4 : ℝ) := by
  obtain ⟨hε_half, hhalf_quarter, hquarter_one⟩ := rpow_chain_of_pos_le_one hε hε1
  have hhalf_one : ε ^ (1 / 2 : ℝ) ≤ 1 := hhalf_quarter.trans hquarter_one
  have hβ_pos : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hσtilde_pos : ∀ i, 0 < σtilde i := fun i ↦ lt_of_lt_of_le (half_pos hδ_pos) (hσtilde_lb i)
  have hBtilde_norm : ‖Btilde‖ ≤ ‖B₀‖ + c₂ := by
    have htri : ‖Btilde‖ ≤ ‖B₀‖ + ‖Btilde - B₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le B₀ (Btilde - B₀)
    linarith [hBound2.trans (mul_le_mul_of_nonneg_left hhalf_one hc₂)]
  set X₀ := lyapunovSymmSol Q₀ σ₀ B₀
  set Xtilde := lyapunovSymmSol Vtilde σtilde Btilde
  set Xtilde_ε := polarRegLyapunovSol Vtilde σtilde Btilde ε
  have hpart1 : ‖Xtilde_ε - Xtilde‖ ≤ ((‖B₀‖ + c₂) / δ ^ 3) * ε ^ (1 / 4 : ℝ) := by
    have hdiff_eq : Xtilde_ε - Xtilde =
        Vtilde * ((polarRegSumMask σtilde ε - polarSumMask σtilde) ⊙
          (Vtildeᵀ * Btilde * Vtilde)) * Vtildeᵀ := by
      change polarRegLyapunovSol Vtilde σtilde Btilde ε - lyapunovSymmSol Vtilde σtilde Btilde = _
      rw [polarRegLyapunovSol_def, lyapunovSymmSol_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; simp [hadamard_apply, sub_mul]
    rw [hdiff_eq, frobenius_norm_conj_orthogonal_right hVtilde]
    have hmask : ‖(polarRegSumMask σtilde ε - polarSumMask σtilde) ⊙
        (Vtildeᵀ * Btilde * Vtilde)‖ ≤
        (ε ^ (1 / 4 : ℝ) / δ ^ 3) * ‖Vtildeᵀ * Btilde * Vtilde‖ := by
      refine frobenius_norm_hadamard_le_of_abs_le (by positivity) fun i j ↦ ?_
      set s := σtilde i + σtilde j
      have hs : δ ≤ s := by linarith [hσtilde_lb i, hσtilde_lb j]
      have hs_pos : 0 < s := lt_of_lt_of_le hδ_pos hs
      have hden_pos : 0 < s * (s ^ 2 + ε ^ (1 / 4 : ℝ)) := by positivity
      have hden_lb : δ ^ 3 ≤ s * (s ^ 2 + ε ^ (1 / 4 : ℝ)) := by
        have hs2b : δ ^ 2 ≤ s ^ 2 + ε ^ (1 / 4 : ℝ) := by
          linarith [pow_le_pow_left₀ hδ_pos.le hs 2]
        calc δ ^ 3 = δ * δ ^ 2 := by ring
          _ ≤ s * (s ^ 2 + ε ^ (1 / 4 : ℝ)) := mul_le_mul hs hs2b (by positivity) hs_pos.le
      rw [Matrix.sub_apply, polarRegSumMask_apply, polarSumMask_apply]
      change |s / (s ^ 2 + ε ^ (1 / 4 : ℝ)) - if 0 < s then s⁻¹ else 0| ≤ _
      simp only [hs_pos, ↓reduceIte]
      have halg : s / (s ^ 2 + ε ^ (1 / 4 : ℝ)) - s⁻¹ =
          -(ε ^ (1 / 4 : ℝ) / (s * (s ^ 2 + ε ^ (1 / 4 : ℝ)))) := by
        have h1 : s ^ 2 + ε ^ (1 / 4 : ℝ) ≠ 0 := by positivity
        field_simp [hs_pos.ne', h1]; ring
      rw [halg, abs_neg, abs_of_pos (div_pos hβ_pos hden_pos)]
      exact div_le_div_of_nonneg_left hβ_pos.le (by positivity) hden_lb
    rw [frobenius_norm_conj_orthogonal hVtilde] at hmask
    calc ‖(polarRegSumMask σtilde ε - polarSumMask σtilde) ⊙ (Vtildeᵀ * Btilde * Vtilde)‖
        ≤ (ε ^ (1 / 4 : ℝ) / δ ^ 3) * ‖Btilde‖ := hmask
      _ ≤ (ε ^ (1 / 4 : ℝ) / δ ^ 3) * (‖B₀‖ + c₂) := by gcongr
      _ = ((‖B₀‖ + c₂) / δ ^ 3) * ε ^ (1 / 4 : ℝ) := by ring
  have hpart2 : ‖Xtilde - X₀‖ ≤ δ⁻¹ * (c₂ + 2 * Real.sqrt 2 * ‖X₀‖) * ε ^ (1 / 4 : ℝ) := by
    have hlyap_diff : Htilde * (Xtilde - X₀) + (Xtilde - X₀) * Htilde =
        (Btilde - B₀) + (H₀ - Htilde) * X₀ + X₀ * (H₀ - Htilde) := by
      have ht := mul_lyapunovSymmSol_add_of_orthogonal_pos hVtilde hσtilde_pos hHtilde Btilde
      have h0 := mul_lyapunovSymmSol_add_of_orthogonal_pos hQ₀ hσ₀ hEVD₀ B₀
      calc Htilde * (Xtilde - X₀) + (Xtilde - X₀) * Htilde
          = (Htilde * Xtilde + Xtilde * Htilde) - (H₀ * X₀ + X₀ * H₀) +
              (H₀ - Htilde) * X₀ + X₀ * (H₀ - Htilde) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = (Btilde - B₀) + (H₀ - Htilde) * X₀ + X₀ * (H₀ - Htilde) := by rw [ht, h0]
    set D_rhs := (Btilde - B₀) + (H₀ - Htilde) * X₀ + X₀ * (H₀ - Htilde)
    have hsol_norm : ‖Xtilde - X₀‖ ≤ δ⁻¹ * ‖D_rhs‖ := by
      rw [(lyapunov_eq_iff_eq_lyapunovSymmSol hVtilde hσtilde_pos hHtilde).mp hlyap_diff,
        lyapunovSymmSol_def, frobenius_norm_conj_orthogonal_right hVtilde]
      have hhad := frobenius_norm_hadamard_le_of_abs_le (C := δ⁻¹)
        (F := polarSumMask σtilde) (A := Vtildeᵀ * D_rhs * Vtilde) (by positivity) fun i j ↦ ?_
      · rwa [frobenius_norm_conj_orthogonal hVtilde] at hhad
      · have hs : δ ≤ σtilde i + σtilde j := by linarith [hσtilde_lb i, hσtilde_lb j]
        have hs_pos : 0 < σtilde i + σtilde j := lt_of_lt_of_le hδ_pos hs
        change |if 0 < σtilde i + σtilde j then (σtilde i + σtilde j)⁻¹ else 0| ≤ δ⁻¹
        simp only [hs_pos, ↓reduceIte]
        rw [abs_of_pos (inv_pos.mpr hs_pos), ← one_div, ← one_div]
        exact one_div_le_one_div_of_le hδ_pos hs
    have hD_norm : ‖D_rhs‖ ≤ (c₂ + 2 * Real.sqrt 2 * ‖X₀‖) * ε ^ (1 / 4 : ℝ) := by
      have hb1 : ‖Btilde - B₀‖ ≤ c₂ * ε ^ (1 / 4 : ℝ) := hBound2.trans (by gcongr)
      have hε_q : ε ≤ ε ^ (1 / 4 : ℝ) := hε_half.trans hhalf_quarter
      have hb2 : ‖(H₀ - Htilde) * X₀‖ ≤ Real.sqrt 2 * ‖X₀‖ * ε ^ (1 / 4 : ℝ) := by
        calc ‖(H₀ - Htilde) * X₀‖ ≤ ‖H₀ - Htilde‖ * ‖X₀‖ := frobenius_norm_mul _ _
          _ ≤ (Real.sqrt 2 * ε) * ‖X₀‖ := by gcongr
          _ ≤ Real.sqrt 2 * ‖X₀‖ * ε ^ (1 / 4 : ℝ) := by
              rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hε_q (by positivity)
      have hb3 : ‖X₀ * (H₀ - Htilde)‖ ≤ Real.sqrt 2 * ‖X₀‖ * ε ^ (1 / 4 : ℝ) := by
        calc ‖X₀ * (H₀ - Htilde)‖ ≤ ‖X₀‖ * ‖H₀ - Htilde‖ := frobenius_norm_mul _ _
          _ ≤ ‖X₀‖ * (Real.sqrt 2 * ε) := by gcongr
          _ ≤ Real.sqrt 2 * ‖X₀‖ * ε ^ (1 / 4 : ℝ) := by
              rw [← mul_assoc, mul_comm ‖X₀‖ (Real.sqrt 2)]
              exact mul_le_mul_of_nonneg_left hε_q (by positivity)
      have htri : ‖D_rhs‖ ≤ ‖Btilde - B₀‖ + ‖(H₀ - Htilde) * X₀‖ + ‖X₀ * (H₀ - Htilde)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
      linarith
    calc ‖Xtilde - X₀‖ ≤ δ⁻¹ * ‖D_rhs‖ := hsol_norm
      _ ≤ δ⁻¹ * ((c₂ + 2 * Real.sqrt 2 * ‖X₀‖) * ε ^ (1 / 4 : ℝ)) := by gcongr
      _ = δ⁻¹ * (c₂ + 2 * Real.sqrt 2 * ‖X₀‖) * ε ^ (1 / 4 : ℝ) := by ring
  have htri : ‖Xtilde_ε - X₀‖ ≤ ‖Xtilde_ε - Xtilde‖ + ‖Xtilde - X₀‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (Xtilde_ε - Xtilde) (Xtilde - X₀)
  linarith [show (0 : ℝ) ≤ 1 * ε ^ (1 / 4 : ℝ) by positivity]

private theorem polarBackwardGrad_sub_le_aux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W Mtilde Wbar : Matrix m n ℝ} {H H₀ V Hbar Vtilde Q₀ : Matrix n n ℝ}
    {σ σtilde σ₀ : n → ℝ} {B₀ : Matrix n n ℝ} {c₁ c₃ ε : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hH_eq : H = H₀)
    (hX_eq : lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹)) = lyapunovSymmSol Q₀ σ₀ B₀)
    (hBound1 : ‖polarRegInv Vtilde σtilde ε - H₀⁻¹‖ ≤ c₁ * ε ^ (1 / 2 : ℝ))
    (hBound3 : ‖polarRegLyapunovSol Vtilde σtilde
        (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε - lyapunovSymmSol Q₀ σ₀ B₀‖ ≤
      c₃ * ε ^ (1 / 4 : ℝ))
    (hM_err : ‖M - Mtilde‖ ≤ ε) (hε : 0 < ε) (hε_q : ε ≤ ε ^ (1 / 4 : ℝ))
    (hhalf_quarter : ε ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 4 : ℝ)) (hquarter_one : ε ^ (1 / 4 : ℝ) ≤ 1) :
    ‖polarBackwardGrad M W H V σ Wbar Hbar -
        polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖ ≤
      (1 + ‖Wbar‖ * c₁ + 2 * ‖M‖ * c₃ + 2 * (‖lyapunovSymmSol Q₀ σ₀ B₀‖ + c₃)) *
        ε ^ (1 / 4 : ℝ) := by
  have hβ_pos : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  set X₀ := lyapunovSymmSol Q₀ σ₀ B₀
  set R := polarRegInv Vtilde σtilde ε
  set Xtilde_ε := polarRegLyapunovSol Vtilde σtilde (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε
  have hXε_norm : ‖Xtilde_ε‖ ≤ ‖X₀‖ + c₃ := by
    have htri : ‖Xtilde_ε‖ ≤ ‖X₀‖ + ‖Xtilde_ε - X₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le X₀ (Xtilde_ε - X₀)
    linarith [hBound3.trans (mul_le_mul_of_nonneg_left hquarter_one hc₃)]
  rw [polarBackwardGrad_eq_with_lyapunovSymmSol, hX_eq, hH_eq, polarRegBackwardGrad_def]
  change ‖(Wbar * H₀⁻¹ + (2 : ℝ) • (M * X₀)) - (Wbar * R + (2 : ℝ) • (Mtilde * Xtilde_ε))‖ ≤ _
  have hsplit : (Wbar * H₀⁻¹ + (2 : ℝ) • (M * X₀)) - (Wbar * R + (2 : ℝ) • (Mtilde * Xtilde_ε)) =
      Wbar * (H₀⁻¹ - R) + (2 : ℝ) • (M * (X₀ - Xtilde_ε)) +
        (2 : ℝ) • ((M - Mtilde) * Xtilde_ε) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel
  rw [hsplit]
  have hg1 : ‖Wbar * (H₀⁻¹ - R)‖ ≤ ‖Wbar‖ * c₁ * ε ^ (1 / 4 : ℝ) := by
    have hR_rev : ‖H₀⁻¹ - R‖ ≤ c₁ * ε ^ (1 / 4 : ℝ) := by
      rw [norm_sub_rev]; exact hBound1.trans (mul_le_mul_of_nonneg_left hhalf_quarter hc₁)
    calc ‖Wbar * (H₀⁻¹ - R)‖ ≤ ‖Wbar‖ * ‖H₀⁻¹ - R‖ := frobenius_norm_mul _ _
      _ ≤ ‖Wbar‖ * (c₁ * ε ^ (1 / 4 : ℝ)) := by gcongr
      _ = ‖Wbar‖ * c₁ * ε ^ (1 / 4 : ℝ) := by ring
  have hg2 : ‖(2 : ℝ) • (M * (X₀ - Xtilde_ε))‖ ≤ 2 * ‖M‖ * c₃ * ε ^ (1 / 4 : ℝ) := by
    have hX_sub : ‖X₀ - Xtilde_ε‖ ≤ c₃ * ε ^ (1 / 4 : ℝ) := by rw [norm_sub_rev]; exact hBound3
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * ‖M * (X₀ - Xtilde_ε)‖ ≤ 2 * (‖M‖ * ‖X₀ - Xtilde_ε‖) := by
          gcongr; exact frobenius_norm_mul _ _
      _ ≤ 2 * (‖M‖ * (c₃ * ε ^ (1 / 4 : ℝ))) := by gcongr
      _ = 2 * ‖M‖ * c₃ * ε ^ (1 / 4 : ℝ) := by ring
  have hg3 : ‖(2 : ℝ) • ((M - Mtilde) * Xtilde_ε)‖ ≤ 2 * (‖X₀‖ + c₃) * ε ^ (1 / 4 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * ‖(M - Mtilde) * Xtilde_ε‖ ≤ 2 * (‖M - Mtilde‖ * ‖Xtilde_ε‖) := by
          gcongr; exact frobenius_norm_mul _ _
      _ ≤ 2 * (ε * (‖X₀‖ + c₃)) := by gcongr
      _ = 2 * (‖X₀‖ + c₃) * ε := by ring
      _ ≤ 2 * (‖X₀‖ + c₃) * ε ^ (1 / 4 : ℝ) := by gcongr
  have htri : ‖Wbar * (H₀⁻¹ - R) + (2 : ℝ) • (M * (X₀ - Xtilde_ε)) +
      (2 : ℝ) • ((M - Mtilde) * Xtilde_ε)‖ ≤
      ‖Wbar * (H₀⁻¹ - R)‖ + ‖(2 : ℝ) • (M * (X₀ - Xtilde_ε))‖ +
        ‖(2 : ℝ) • ((M - Mtilde) * Xtilde_ε)‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  linarith [show (0 : ℝ) ≤ 1 * ε ^ (1 / 4 : ℝ) by positivity]

private theorem exists_polarReg_master_bounds {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    ∃ (ε₀ c₁ c₂ c₃ c₄ : ℝ),
      0 < ε₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (W : Matrix m n ℝ) (H V : Matrix n n ℝ) (σ : n → ℝ),
        IsRightPolarDecomp M W H → V ∈ orthogonalGroup n ℝ → H = V * diagonal σ * Vᵀ →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
          ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
          Vtilde ∈ orthogonalGroup n ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
          Mtilde.rank = Fintype.card n ∧
          ‖polarRegInv Vtilde σtilde ε - H⁻¹‖ ≤ c₁ * ε ^ (1 / 2 : ℝ) ∧
          ‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε -
              symmPart (Hbar - Wᵀ * Wbar * H⁻¹)‖ ≤ c₂ * ε ^ (1 / 2 : ℝ) ∧
          ‖polarRegLyapunovSol Vtilde σtilde
              (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε -
              lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹))‖ ≤
            c₃ * ε ^ (1 / 4 : ℝ) ∧
          ‖polarBackwardGrad M W H V σ Wbar Hbar -
              polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖ ≤
            c₄ * ε ^ (1 / 4 : ℝ) := by
  by_cases hne : Nonempty n
  · let H₀ : Matrix n n ℝ := polarSymmFactor M
    have hH₀_pd : H₀.PosDef := (posDef_polarSymmFactor_iff_rank_eq_card M).mpr hrank
    have hdet₀ : IsUnit H₀.det := (isUnit_iff_isUnit_det _).mp hH₀_pd.isUnit
    obtain ⟨Q₀, σ₀, hQ₀, hσ₀, hEVD₀⟩ := exists_orthogonal_pos_evd_of_posDef hH₀_pd
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty σ₀
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hσ₀ i
    have hδ_le : ∀ i, δ ≤ σ₀ i := fun i ↦ Finset.inf'_le σ₀ (Finset.mem_univ i)
    let ε₀ : ℝ := min 1 (δ / (2 * Real.sqrt 2))
    let N : ℝ := Real.sqrt (Fintype.card n)
    let B₀ : Matrix n n ℝ := symmPart (Hbar - H₀⁻¹ * Mᵀ * Wbar * H₀⁻¹)
    let X₀ : Matrix n n ℝ := lyapunovSymmSol Q₀ σ₀ B₀
    let c₁ : ℝ := 1 + N * (8 / δ ^ 3) + N * (2 / δ) * Real.sqrt 2 * ‖H₀⁻¹‖
    let c₂ : ℝ := 1 + c₁ * (‖M‖ + 1) * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) +
      ‖H₀⁻¹‖ * ‖Wbar‖ * (‖H₀⁻¹‖ + c₁) + ‖H₀⁻¹‖ * ‖M‖ * ‖Wbar‖ * c₁
    let c₃ : ℝ := 1 + (‖B₀‖ + c₂) / δ ^ 3 + δ⁻¹ * (c₂ + 2 * Real.sqrt 2 * ‖X₀‖)
    let c₄ : ℝ := 1 + ‖Wbar‖ * c₁ + 2 * ‖M‖ * c₃ + 2 * (‖X₀‖ + c₃)
    refine ⟨ε₀, c₁, c₂, c₃, c₄, lt_min one_pos (by positivity), by positivity, by positivity,
      by positivity, by positivity, ?_⟩
    intro W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM_err hpol_tilde
      hVtilde hHtilde
    have hH_eq : H = H₀ := hpol.eq_polarSymmFactor
    have hB_eq : symmPart (Hbar - Wᵀ * Wbar * H⁻¹) = B₀ := by
      rw [← (symmPart_sub_inv_mul_transpose_eq hrank hpol Wbar Hbar).2, hH_eq]
    have hσ_pos : ∀ i, 0 < σ i :=
      posDef_diagonal_iff.mp ((orthogonal_conj_right_posDef_iff hV).mp (hH ▸ hH_eq ▸ hH₀_pd))
    have hX_eq : lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹)) = X₀ := by
      rw [hB_eq]
      exact lyapunovSymmSol_congr_of_orthogonal_pos hV hQ₀ hσ_pos hσ₀
        (hH.symm.trans (hH_eq.trans hEVD₀)) B₀
    have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
    obtain ⟨hε_half, hhalf_quarter, hquarter_one⟩ := rpow_chain_of_pos_le_one hε hε1
    have hH_pert : ‖H₀ - Htilde‖ ≤ Real.sqrt 2 * ε := by
      have hp := (polarSymmFactor_perturbation_le hpol hpol_tilde hM_err).2
      rwa [hH_eq] at hp
    have hH_pert_half : ‖H₀ - Htilde‖ ≤ δ / 2 := by
      have hle2 : ε ≤ δ / (2 * Real.sqrt 2) := hε_le.trans (min_le_right _ _)
      have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      calc ‖H₀ - Htilde‖ ≤ Real.sqrt 2 * ε := hH_pert
        _ ≤ Real.sqrt 2 * (δ / (2 * Real.sqrt 2)) := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = δ / 2 := by field_simp [hne2]
    have hHtilde_pd : Htilde.PosDef := by
      refine posDef_of_frobenius_norm_sub_lt hQ₀ hEVD₀ hδ_le hpol_tilde.isSymm ?_
      rw [norm_sub_rev]; exact hH_pert_half.trans_lt (half_lt_self hδ_pos)
    have hrank_tilde : Mtilde.rank = Fintype.card n :=
      (posDef_polarSymmFactor_iff_rank_eq_card Mtilde).mp
        (hpol_tilde.eq_polarSymmFactor ▸ hHtilde_pd)
    have hσtilde_lb : ∀ i, δ / 2 ≤ σtilde i :=
      eigenvalue_ge_half_of_frobenius_sub_le hQ₀ hEVD₀ hδ_le hVtilde hHtilde hH_pert_half
    have hBound1_H₀ : ‖polarRegInv Vtilde σtilde ε - H₀⁻¹‖ ≤ c₁ * ε ^ (1 / 2 : ℝ) :=
      polarRegInv_sub_inv_le_aux hδ_pos hdet₀ hVtilde hHtilde hH_pert
        hσtilde_lb ((isUnit_iff_isUnit_det _).mp hHtilde_pd.isUnit) hε hε_half
    have hBound1 : ‖polarRegInv Vtilde σtilde ε - H⁻¹‖ ≤ c₁ * ε ^ (1 / 2 : ℝ) := by
      rwa [hH_eq]
    have hBound2_B₀ : ‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε - B₀‖ ≤
        c₂ * ε ^ (1 / 2 : ℝ) :=
      polarRegRhs_sub_le_aux (by positivity) hBound1_H₀ hM_err
        hε hε_half (hhalf_quarter.trans hquarter_one)
    have hBound2 : ‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε -
        symmPart (Hbar - Wᵀ * Wbar * H⁻¹)‖ ≤ c₂ * ε ^ (1 / 2 : ℝ) := by
      rwa [hB_eq]
    have hBound3_X₀ : ‖polarRegLyapunovSol Vtilde σtilde
        (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε - X₀‖ ≤ c₃ * ε ^ (1 / 4 : ℝ) :=
      polarRegLyapunovSol_sub_le_aux hδ_pos hQ₀ hEVD₀ hσ₀ hVtilde hHtilde
        hσtilde_lb hH_pert (by positivity) hBound2_B₀ hε hε1
    have hBound3 : ‖polarRegLyapunovSol Vtilde σtilde
        (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε -
        lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹))‖ ≤ c₃ * ε ^ (1 / 4 : ℝ) := by
      rwa [hX_eq]
    have hBound4 := polarBackwardGrad_sub_le_aux (by positivity) (by positivity) hH_eq hX_eq
      hBound1_H₀ hBound3_X₀ hM_err hε (hε_half.trans hhalf_quarter) hhalf_quarter hquarter_one
    exact ⟨hrank_tilde, hBound1, hBound2, hBound3, hBound4⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, ?_⟩
    intro W H V σ _ _ _ ε hε _ Mtilde Wtilde Htilde Vtilde σtilde _ _ _ _
    have hcard0 : Fintype.card n = 0 := Fintype.card_eq_zero
    have hrank_t : Mtilde.rank = Fintype.card n := by
      rw [hcard0]; exact le_antisymm (Mtilde.rank_le_card_width.trans_eq hcard0) (Nat.zero_le _)
    have hnn0 (A : Matrix n n ℝ) : ‖A‖ = 0 := by
      have hA : A = 0 := Matrix.ext fun i _ ↦ isEmptyElim i; rw [hA, norm_zero]
    have hmn0 (A : Matrix m n ℝ) : ‖A‖ = 0 := by
      have hA : A = 0 := Matrix.ext fun _ j ↦ isEmptyElim j; rw [hA, norm_zero]
    exact ⟨hrank_t, by rw [hnn0]; positivity, by rw [hnn0]; positivity,
      by rw [hnn0]; positivity, by rw [hmn0]; positivity⟩

/-- Perturbed Tikhonov inverse error bound `‖polarRegInv Vtilde σtilde ε - H⁻¹‖ ≤ c * ε ^ (1 / 2)`
for full-column-rank `M` with polar factor `H`. -/
theorem exists_polarRegInv_sub_inv_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
        ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
        Vtilde ∈ orthogonalGroup n ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
        ‖polarRegInv Vtilde σtilde ε - H⁻¹‖ ≤ c * ε ^ (1 / 2 : ℝ) := by
  obtain ⟨ε₀, c₁, _, _, _, hε₀, hc₁, _, _, _, hmaster⟩ :=
    exists_polarReg_master_bounds hrank (0 : Matrix m n ℝ) (0 : Matrix n n ℝ)
  exact ⟨ε₀, hε₀, c₁, hc₁, fun ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt ↦
    (hmaster W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt).2.1⟩

/-- Perturbation bound `‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε -
symmPart (Hbar - Wᵀ * Wbar * H⁻¹)‖ ≤ c * ε ^ (1 / 2)` for the symmetrized Lyapunov right-hand
side. -/
theorem exists_polarRegRhs_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
        ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
        Vtilde ∈ orthogonalGroup n ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
        ‖polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε -
            symmPart (Hbar - Wᵀ * Wbar * H⁻¹)‖ ≤ c * ε ^ (1 / 2 : ℝ) := by
  obtain ⟨ε₀, _, c₂, _, _, hε₀, _, hc₂, _, _, hmaster⟩ :=
    exists_polarReg_master_bounds hrank Wbar Hbar
  exact ⟨ε₀, hε₀, c₂, hc₂, fun ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt ↦
    (hmaster W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt
      hHt).2.2.1⟩

/-- Perturbation bound `‖polarRegLyapunovSol ... - lyapunovSymmSol ...‖ ≤ c * ε ^ (1 / 4)` for the
Tikhonov-regularized Lyapunov solution. -/
theorem exists_polarRegLyapunovSol_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
        ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
        Vtilde ∈ orthogonalGroup n ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
        ‖polarRegLyapunovSol Vtilde σtilde
            (polarRegRhs Mtilde Vtilde σtilde Wbar Hbar ε) ε -
            lyapunovSymmSol V σ (symmPart (Hbar - Wᵀ * Wbar * H⁻¹))‖ ≤ c * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨ε₀, _, _, c₃, _, hε₀, _, _, hc₃, _, hmaster⟩ :=
    exists_polarReg_master_bounds hrank Wbar Hbar
  exact ⟨ε₀, hε₀, c₃, hc₃, fun ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt ↦
    (hmaster W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt
      hHt).2.2.2.1⟩

/-- Strengthened regularized polar backward perturbation theorem: for any full-column-rank `M` and
incoming sensitivities `(Wbar, Hbar)`, there exist `ε₀ > 0` and `c > 0` depending only on
`(M, Wbar, Hbar)` such that whenever `0 < ε ≤ ε₀` and `‖M - Mtilde‖ ≤ ε`, `Mtilde` automatically
has full column rank (`Mtilde.rank = Fintype.card n`) and `polarRegBackwardGrad` approximates the
exact unperturbed gradient `polarBackwardGrad` within `c * ε ^ (1 / 4)`. -/
theorem exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (W : Matrix m n ℝ) (H V : Matrix n n ℝ) (σ : n → ℝ),
        IsRightPolarDecomp M W H → V ∈ orthogonalGroup n ℝ → H = V * diagonal σ * Vᵀ →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
          ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
          Vtilde ∈ orthogonalGroup n ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
          Mtilde.rank = Fintype.card n ∧
            ‖polarBackwardGrad M W H V σ Wbar Hbar -
                polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖ ≤ c * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨ε₀, _, _, _, c₄, hε₀, _, _, _, hc₄, hmaster⟩ :=
    exists_polarReg_master_bounds hrank Wbar Hbar
  refine ⟨ε₀, hε₀, c₄, hc₄,
    fun W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt ↦ ?_⟩
  have hm := hmaster W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt
  exact ⟨hm.1, hm.2.2.2.2⟩

/-- Regularized polar backward $O(\varepsilon^{1/4})$ perturbation theorem: for full-column-rank
`M = W * H` (`H = V * diagonal σ * Vᵀ`, `V ∈ orthogonalGroup n ℝ`) and incoming gradients
`(Wbar, Hbar)`, there exist `ε₀ > 0` and `c > 0` (independent of `ε` and the perturbed matrices)
such that for all `0 < ε ≤ ε₀` and all full-column-rank perturbations `Mtilde = Wtilde * Htilde`
with `‖M - Mtilde‖ ≤ ε`,
`‖polarBackwardGrad M W H V σ Wbar Hbar - polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖
≤ c * ε ^ (1 / 4 : ℝ)`. -/
theorem exists_polarBackwardGrad_sub_polarRegBackwardGrad_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (Mtilde Wtilde : Matrix m n ℝ) (Htilde Vtilde : Matrix n n ℝ) (σtilde : n → ℝ),
        Mtilde.rank = Fintype.card n → ‖M - Mtilde‖ ≤ ε →
        IsRightPolarDecomp Mtilde Wtilde Htilde → Vtilde ∈ orthogonalGroup n ℝ →
        Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
        ‖polarBackwardGrad M W H V σ Wbar Hbar -
            polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖ ≤ c * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨ε₀, hε₀, c, hc, hbound⟩ :=
    exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq hrank Wbar Hbar
  exact ⟨ε₀, hε₀, c, hc,
    fun ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde _ hM hp hVt hHt ↦
      (hbound W H V σ hpol hV hH ε hε hε_le Mtilde Wtilde Htilde Vtilde σtilde hM hp hVt hHt).2⟩

private theorem tendsto_rpow_quarter_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
    (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
      nhdsWithin_le_nhds
  rwa [Real.zero_rpow (by norm_num)] at ht

/-- Convergence of the perturbed regularized polar backward gradient to the exact unperturbed
gradient as `ε → 0⁺` for any perturbation family `Mtilde ε` satisfying `‖M - Mtilde ε‖ ≤ ε`
eventually on `(0, ∞)`. -/
theorem tendsto_polarRegBackwardGrad_perturbed_nhdsGT_zero
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ)
    {Mtilde Wtilde : ℝ → Matrix m n ℝ} {Htilde Vtilde : ℝ → Matrix n n ℝ} {σtilde : ℝ → n → ℝ}
    (hpert : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖M - Mtilde ε‖ ≤ ε ∧ IsRightPolarDecomp (Mtilde ε) (Wtilde ε) (Htilde ε) ∧
      Vtilde ε ∈ orthogonalGroup n ℝ ∧ Htilde ε = Vtilde ε * diagonal (σtilde ε) * (Vtilde ε)ᵀ) :
    Tendsto (fun ε ↦ polarRegBackwardGrad (Mtilde ε) (Vtilde ε) (σtilde ε) Wbar Hbar ε)
      (𝓝[>] 0) (𝓝 (polarBackwardGrad M W H V σ Wbar Hbar)) := by
  obtain ⟨ε₀, hε₀, c, hc, hbound⟩ :=
    exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq hrank Wbar Hbar
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 4 : ℝ) < δ / c :=
    tendsto_rpow_quarter_nhdsGT_zero.eventually (gt_mem_nhds (div_pos hδ hc))
  filter_upwards [Ioo_mem_nhdsGT hε₀, hpert, hsmall] with ε ⟨hε_pos, hε_lt⟩
    ⟨hM_err, hp_t, hV_t, hH_t⟩ hε_sm
  change ‖polarRegBackwardGrad (Mtilde ε) (Vtilde ε) (σtilde ε) Wbar Hbar ε -
      polarBackwardGrad M W H V σ Wbar Hbar‖ < δ
  rw [norm_sub_rev]
  calc ‖polarBackwardGrad M W H V σ Wbar Hbar -
          polarRegBackwardGrad (Mtilde ε) (Vtilde ε) (σtilde ε) Wbar Hbar ε‖
      ≤ c * ε ^ (1 / 4 : ℝ) := (hbound W H V σ hpol hV hH ε hε_pos hε_lt.le
          (Mtilde ε) (Wtilde ε) (Htilde ε) (Vtilde ε) (σtilde ε) hM_err hp_t hV_t hH_t).2
    _ < c * (δ / c) := mul_lt_mul_of_pos_left hε_sm hc
    _ = δ := mul_div_cancel₀ δ hc.ne'

/-- At the unperturbed point `(M, V, σ)`, `polarRegBackwardGrad M V σ Wbar Hbar ε` converges to
`polarBackwardGrad M W H V σ Wbar Hbar` as `ε → 0⁺`. -/
theorem tendsto_polarRegBackwardGrad_nhdsGT_zero
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (hrank : M.rank = Fintype.card n) (hpol : IsRightPolarDecomp M W H)
    (hV : V ∈ orthogonalGroup n ℝ) (hH : H = V * diagonal σ * Vᵀ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    Tendsto (fun ε ↦ polarRegBackwardGrad M V σ Wbar Hbar ε)
      (𝓝[>] 0) (𝓝 (polarBackwardGrad M W H V σ Wbar Hbar)) := by
  refine tendsto_polarRegBackwardGrad_perturbed_nhdsGT_zero hrank hpol hV hH Wbar Hbar
    (Mtilde := fun _ ↦ M) (Wtilde := fun _ ↦ W) (Htilde := fun _ ↦ H)
    (Vtilde := fun _ ↦ V) (σtilde := fun _ ↦ σ) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact ⟨by rw [sub_self, norm_zero]; exact hε.le, hpol, hV, hH⟩

end PerturbationBounds

/-! ### 3. Concrete $3 \times 2$ Full-Column-Rank Non-Vacuity Benchmark -/

section ConcreteWitness

/-- Concrete $3 \times 2$ full-column-rank rectangular benchmark witness (`M : Matrix (Fin 3)
(Fin 2) ℝ`) with all six entries nonzero, non-diagonal symmetric polar factor
`H = [[34, 12], [12, 41]]`, Givens-rotated eigenbasis `V`, distinct positive singular values
`![50, 25]`, and asymmetric incoming sensitivity `Hbar`, jointly instantiating the exact polar
Fréchet derivative theorem (`hasFDerivAt_polarBackwardGrad`), nonzero gradient
(`polarBackwardGrad ≠ 0`), $\varepsilon \to 0^+$ convergence, and the uniform $O(\varepsilon^{1/4})$
regularized perturbation bound. -/
theorem polarBackward_witness_fin3_fin2 :
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let σ : Fin 2 → ℝ := ![50, 25]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
    let M : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
    let Wbar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 0], ![0, 0], ![0, 0]]
    let Hbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let ℓ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun p ↦ ⟪Wbar, p.1⟫_ℝ + ⟪Hbar, p.2⟫_ℝ
    M.rank = Fintype.card (Fin 2) ∧
      IsRightPolarDecomp M W H ∧
      V ∈ orthogonalGroup (Fin 2) ℝ ∧
      ¬ V.IsDiag ∧
      Function.Injective σ ∧
      (∀ i, 0 < σ i) ∧
      H = V * diagonal σ * Vᵀ ∧
      ¬ H.IsDiag ∧
      ¬ Hbar.IsSymm ∧
      HasFDerivAt (fun M' ↦ ℓ (stiefelPolarFactor M', polarSymmFactor M'))
        (frobeniusGradCLM (polarBackwardGrad M W H V σ Wbar Hbar)) M ∧
      polarBackwardGrad M W H V σ Wbar Hbar ≠ 0 ∧
      Tendsto (fun ε ↦ polarRegBackwardGrad M V σ Wbar Hbar ε)
        (𝓝[>] 0) (𝓝 (polarBackwardGrad M W H V σ Wbar Hbar)) ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∀ (Mtilde Wtilde : Matrix (Fin 3) (Fin 2) ℝ)
          (Htilde Vtilde : Matrix (Fin 2) (Fin 2) ℝ) (σtilde : Fin 2 → ℝ),
          ‖M - Mtilde‖ ≤ ε → IsRightPolarDecomp Mtilde Wtilde Htilde →
          Vtilde ∈ orthogonalGroup (Fin 2) ℝ → Htilde = Vtilde * diagonal σtilde * Vtildeᵀ →
          Mtilde.rank = Fintype.card (Fin 2) ∧
            ‖polarBackwardGrad M W H V σ Wbar Hbar -
                polarRegBackwardGrad Mtilde Vtilde σtilde Wbar Hbar ε‖ ≤
              c * ε ^ (1 / 4 : ℝ)) := by
  dsimp only
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
  let σ : Fin 2 → ℝ := ![50, 25]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
  let M : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
  let Wbar : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 0], ![0, 0], ![0, 0]]
  let Hbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let ℓ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun p ↦ ⟪Wbar, p.1⟫_ℝ + ⟪Hbar, p.2⟫_ℝ
  have hW : W.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV_nd : ¬ V.IsDiag := fun hd ↦ by
    have h01 := hd (by decide : (0 : Fin 2) ≠ 1); simp [V] at h01
  have hσ_inj : Function.Injective σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ by fin_cases i <;> simp [σ]
  have hH_evd : H = V * diagonal σ * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [H, V, σ] <;> norm_num
  have hH_nd : ¬ H.IsDiag := fun hd ↦ by
    have h01 := hd (by decide : (0 : Fin 2) ≠ 1); simp [H] at h01
  have hHbar_ns : ¬ Hbar.IsSymm := fun hs ↦ by
    have h01 := congr_fun (congr_fun hs 0) 1; simp [Hbar] at h01
  have hH_psd : H.PosSemidef :=
    hH_evd ▸ (posSemidef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr
      fun i ↦ (hσ_pos i).le
  have hH_pd : H.PosDef :=
    hH_evd ▸ (posDef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr hσ_pos
  have hM_eq : M = W * H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, W, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hpol : IsRightPolarDecomp M W H := ⟨hW, hH_psd, hM_eq⟩
  have hrank : M.rank = Fintype.card (Fin 2) :=
    (posDef_polarSymmFactor_iff_rank_eq_card M).mp (hpol.eq_polarSymmFactor ▸ hH_pd)
  let Lℓ := (frobeniusGradCLM Wbar).comp
      (ContinuousLinearMap.fst ℝ (Matrix (Fin 3) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)) +
    (frobeniusGradCLM Hbar).comp
      (ContinuousLinearMap.snd ℝ (Matrix (Fin 3) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ))
  have hfderiv := hasFDerivAt_polarBackwardGrad hrank hpol hV hH_evd Lℓ.hasFDerivAt
  have hgrad_ne : polarBackwardGrad M W H V σ Wbar Hbar ≠ 0 := by
    let Hinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![41 / 1250, -(12 / 1250)], ![-(12 / 1250), 34 / 1250]]
    have hHHinv : H * Hinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, Hinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    have hdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp hH_pd.isUnit
    have hH_inv : H⁻¹ = Hinv := by
      calc H⁻¹ = H⁻¹ * (H * Hinv) := by rw [hHHinv, Matrix.mul_one]
        _ = (H⁻¹ * H) * Hinv := (Matrix.mul_assoc H⁻¹ H Hinv).symm
        _ = Hinv := by rw [nonsing_inv_mul H hdet, Matrix.one_mul]
    intro h0
    rw [polarBackwardGrad_eq_with_lyapunovSymmSol, hH_inv] at h0
    have h00 := congr_fun (congr_fun h0 0) 0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp only [Wbar, Hinv, M, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.zero_apply, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at h00 h10
    linarith
  obtain ⟨ε₀, hε₀, c, hc, hreg⟩ :=
    exists_polarBackwardGrad_sub_polarRegBackwardGrad_le_and_rank_eq hrank Wbar Hbar
  exact ⟨hrank, hpol, hV, hV_nd, hσ_inj, hσ_pos, hH_evd, hH_nd, hHbar_ns, hfderiv, hgrad_ne,
    tendsto_polarRegBackwardGrad_nhdsGT_zero hrank hpol hV hH_evd Wbar Hbar,
    ⟨ε₀, hε₀, c, hc, hreg W H V σ hpol hV hH_evd⟩⟩

end ConcreteWitness

end Papers.arxiv_2609_32505
