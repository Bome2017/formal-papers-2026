module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Papers.arxiv_2601_00729.LaplacianEigenmaps

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2601.00729`)

Explicit, machine-checked counterexamples on canonical carriers for six mathematical discrepancies
in Mohamed El Guide, Alaa El Ichi, Khalide Jbilou, Lothar Reichel, and Hessah Alqahtani, *A Unified
Trace-Optimization Framework for Multidimensionality Reduction* (`arXiv:2601.00729v1`), formalized
under standard Lean axioms:

1. **Fourier-domain conjugate transpose vs. transpose**
   (`fourier_transpose_ne_conjTranspose_counterexample`,
   `fourier_orthogonality_transpose_ne_conjTranspose_counterexample`): for real tensors
   `𝒜 : Fin p → Matrix (Fin m) (Fin n) ℝ`, the `ξ`-th Fourier frontal slice of `tTranspose 𝒜` is
   the conjugate transpose `(tFftReal 𝒜 ξ)ᴴ`, not the untransposed transpose `(tFftReal 𝒜 ξ)ᵀ` (for
   `ξ ≥ 1`, where the DFT weights are non-real), and a column t-orthonormal tensor `𝒱` satisfies
   `𝒱̂_ξᴴ 𝒱̂_ξ = I` rather than `𝒱̂_ξᵀ 𝒱̂_ξ = I`.
2. **Dimension bound `d ≤ m` in trace optimization** (`stiefel_empty_of_dim_gt`): the tensor
   Stiefel manifold `{𝒱 : 𝒱ᵀ * 𝒱 = ℐ}` is empty whenever `d > m`, as witnessed for
   `(m, d, p) = (1, 2, 1)`.
3. **Graph Laplacian degree matrix in Multidimensional Laplacian Eigenmaps**
   (`mle_laplacian_diag_vs_rowSum`): with positive off-diagonal affinities `W`, defining `D` as the
   diagonal part `diag(W)` rather than the row-sum degree matrix `diag(W 1)` breaks
   `L 1 = (D - W) 1 = 0`.
4. **Input-space centering vs. feature-space centering in MKPCA**
   (`mkpca_rbf_input_centering_ne_feature_centering`,
   `mkpca_feature_map_input_centering_ne_feature_centering`): for nonlinear kernels such as the
   Gaussian/RBF kernel or a polynomial Hilbert feature map, evaluating `K(x̄_l, x̄_q)` on
   input-centered data `centeredTensor X` does not equal the double-centered feature-space Gram
   matrix `centeredGramMatrix G = H G H`.
5. **Zero-eigenvalue breakdown of MKONPP feature-to-sample equivalence**
   (`mkonpp_zero_eigenvalue_equivalence_counterexample`): the sample-space map
   `u ↦ Ψ̄̂_ξᴴ *ᵥ u` fails to give an equivalence between `M̂_ξ^{(ker)} u = λ u` and
   `Ḡ_ξ Q̂_ξ v = λ v` at `λ = 0`, even on centered feature data with row-normalized weights.
6. **Missing zero-mean / orthogonality constraints in MLLE and MLE**
   (`mlle_unconstrained_vs_nontrivial_counterexample`,
   `mle_unconstrained_vs_nontrivial_counterexample`): without `Y * 𝟏 = 0` (respectively
   `Z * D * 𝟏 = 0`), the trivial constant mode `v_ξ^{(1)} = (1/√n) 𝟏` achieves strictly smaller
   objective `0` than the nontrivial eigenvectors `v_ξ^{(2)}, …, v_ξ^{(d+1)}`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

/-! ### 1. Fourier-Domain Conjugate Transpose vs. Plain Transpose -/

/-- A `3 × 2 × 2` (`p = 3`) real tensor with a single unit entry at `(k=1, i=0, j=1)`, witnessing
that Fourier slices of `tTranspose` use conjugate transposition `ᴴ` rather than `ᵀ`. -/
def errataTensorA : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ Matrix.of fun i j ↦ if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0

theorem errataTensorA_def :
    errataTensorA = fun k ↦ Matrix.of fun i j ↦ if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem errataTensorA_apply (k : Fin 3) (i j : Fin 2) :
    errataTensorA k i j = if k = 1 ∧ i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- A `3 × 2 × 1` (`p = 3`) real tensor satisfying `tMul (tTranspose errataTensorV) errataTensorV =
tIdentity (Fin 1) 3 ℝ`, whose `ξ = 1` Fourier slice has entries `0` and `-i`. -/
noncomputable def errataTensorV : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun k ↦ Matrix.of fun i _ ↦
    if i = 0 then (1 / 3 : ℝ)
    else if k = 0 then 0 else if k = 1 then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3)

theorem errataTensorV_def :
    errataTensorV = fun k ↦ Matrix.of fun i _ ↦
      if i = 0 then (1 / 3 : ℝ)
      else if k = 0 then 0 else if k = 1 then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3) := by
  rfl

@[simp, grind =]
theorem errataTensorV_apply (k : Fin 3) (i : Fin 2) (j : Fin 1) :
    errataTensorV k i j =
      if i = 0 then (1 / 3 : ℝ)
      else if k = 0 then 0 else if k = 1 then 1 / Real.sqrt 3 else -(1 / Real.sqrt 3) := by
  rfl

private lemma omega3_one_eq :
    ZMod.stdAddChar (-(ZMod.finEquiv 3 1 * ZMod.finEquiv 3 1)) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hz : -(ZMod.finEquiv 3 1 * ZMod.finEquiv 3 1) = ((-1 : ℤ) : ZMod 3) := by decide
  rw [hz, ZMod.stdAddChar_coe]
  have harg :
      2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / (3 : ℕ) =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [Real.cos_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (-(2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

private lemma omega3_two_eq :
    ZMod.stdAddChar (-(ZMod.finEquiv 3 2 * ZMod.finEquiv 3 1)) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hz : -(ZMod.finEquiv 3 2 * ZMod.finEquiv 3 1) = ((1 : ℤ) : ZMod 3) := by decide
  rw [hz, ZMod.stdAddChar_coe]
  have harg :
      2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (3 : ℕ) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

private lemma tFftReal_errataTensorA_101 :
    tFftReal errataTensorA 1 0 1 = -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [tFftReal_def, tFft_entry, Fin.sum_univ_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [tComplexOfReal_apply, errataTensorA_apply, Fin.isValue, h01, h21, false_and,
    true_and, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, zero_add,
    add_zero]
  exact omega3_one_eq

/-- For `errataTensorA`, the `ξ = 1` Fourier frontal slice of `tTranspose errataTensorA` equals
the conjugate transpose `ᴴ` of the `ξ = 1` slice of `errataTensorA`, and differs from its
unconjugated transpose `ᵀ`. -/
theorem fourier_transpose_ne_conjTranspose_counterexample :
    tFftReal (tTranspose errataTensorA) 1 = (tFftReal errataTensorA 1)ᴴ ∧
    tFftReal (tTranspose errataTensorA) 1 ≠ (tFftReal errataTensorA 1)ᵀ := by
  refine ⟨tFftReal_tTranspose errataTensorA 1, fun h ↦ ?_⟩
  rw [tFftReal_tTranspose] at h
  have hentry := congrFun (congrFun h 1) 0
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.star_def,
    tFftReal_errataTensorA_101] at hentry
  have him := congrArg Complex.im hentry
  simp only [Complex.conj_im, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im,
    Complex.one_im, Complex.ofReal_im, zero_div, neg_zero, Complex.mul_im,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im,
    mul_one] at him
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma tFftReal_errataTensorV_slice0 :
    tFftReal errataTensorV 0 = Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, errataTensorV_apply,
      Fin.sum_univ_three, Fin.isValue, map_zero, mul_zero, neg_zero,
      AddChar.map_zero_eq_one, one_mul, ↓reduceIte, Matrix.of_apply]
  · push_cast
    ring
  · simp only [h10, h20, h21, ↓reduceIte]
    push_cast
    ring

private lemma tFftReal_errataTensorV_slice1 :
    tFftReal errataTensorV 1 = Matrix.of fun i _ ↦ if i = 0 then (0 : ℂ) else -Complex.I := by
  have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, errataTensorV_apply,
      Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Matrix.of_apply]
    have hz0 : -(ZMod.finEquiv 3 0 * ZMod.finEquiv 3 1) = 0 := by decide
    rw [hz0, AddChar.map_zero_eq_one, omega3_one_eq, omega3_two_eq]
    push_cast
    ring
  · have h10 : ((1 : Fin 3) = (0 : Fin 3)) ↔ False := by decide
    have h20 : ((2 : Fin 3) = (0 : Fin 3)) ↔ False := by decide
    have h21 : ((2 : Fin 3) = (1 : Fin 3)) ↔ False := by decide
    simp only [tFftReal_def, tFft_entry, tComplexOfReal_apply, errataTensorV_apply,
      Fin.sum_univ_three, Fin.isValue, h10, h20, h21, ↓reduceIte, Matrix.of_apply]
    rw [omega3_one_eq, omega3_two_eq]
    push_cast
    field_simp [hsqrt_ne]
    ring

private lemma tFftReal_errataTensorV_slice2 :
    tFftReal errataTensorV 2 = Matrix.of fun i _ ↦ if i = 0 then (0 : ℂ) else Complex.I := by
  have hsymm := isConjSymmFreq_tFftReal errataTensorV 1
  have hneg : (-(1 : Fin 3)) = (2 : Fin 3) := rfl
  rw [hneg] at hsymm
  rw [hsymm, tFftReal_errataTensorV_slice1]
  ext i j
  fin_cases i <;> simp

/-- `errataTensorV` is column t-orthonormal (`tMul (tTranspose errataTensorV) errataTensorV =
tIdentity (Fin 1) 3 ℝ`) and satisfies `V̂_1ᴴ V̂_1 = I₁`, whereas `V̂_1ᵀ V̂_1 = [-1] ≠ I₁`. -/
theorem fourier_orthogonality_transpose_ne_conjTranspose_counterexample :
    tMul (tTranspose errataTensorV) errataTensorV = tIdentity (Fin 1) 3 ℝ ∧
    (tFftReal errataTensorV 1)ᴴ * tFftReal errataTensorV 1 = 1 ∧
    (tFftReal errataTensorV 1)ᵀ * tFftReal errataTensorV 1 ≠ 1 := by
  have hslice_unit : ∀ ξ : Fin 3, (tFftReal errataTensorV ξ)ᴴ * tFftReal errataTensorV ξ = 1 := by
    intro ξ
    fin_cases ξ
    · change (tFftReal errataTensorV 0)ᴴ * tFftReal errataTensorV 0 = 1
      rw [tFftReal_errataTensorV_slice0]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    · change (tFftReal errataTensorV 1)ᴴ * tFftReal errataTensorV 1 = 1
      rw [tFftReal_errataTensorV_slice1]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    · change (tFftReal errataTensorV 2)ᴴ * tFftReal errataTensorV 2 = 1
      rw [tFftReal_errataTensorV_slice2]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  refine ⟨?_, hslice_unit 1, ?_⟩
  · rw [eq_iff_forall_tFftReal]
    intro ξ
    rw [tFftReal_tMul, tFftReal_tTranspose, tFftReal_tIdentity]
    exact hslice_unit ξ
  · intro h
    rw [tFftReal_errataTensorV_slice1] at h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      ↓reduceIte, zero_mul, one_ne_zero, zero_add, neg_mul, mul_neg, neg_neg,
      Complex.I_mul_I, Matrix.one_apply] at h00
    norm_num at h00

/-! ### 2. Dimension Bound `d ≤ m` in Trace Optimization -/

/-- When `d > m` (specifically `m = 1, d = 2, p = 1`), no tensor
`V : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ` can satisfy
`tMul (tTranspose V) V = tIdentity (Fin 2) 1 ℝ`. -/
theorem stiefel_empty_of_dim_gt :
    ∀ V : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ, tMul (tTranspose V) V ≠ tIdentity (Fin 2) 1 ℝ := by
  intro V h
  have h00 := congrFun (congrFun (congrFun h 0) 0) 0
  have h11 := congrFun (congrFun (congrFun h 0) 1) 1
  have h01 := congrFun (congrFun (congrFun h 0) 0) 1
  simp only [tMul_entry, tTranspose_apply, sub_zero, neg_zero, transpose_apply, tIdentity_apply,
    ↓reduceIte, Fin.sum_univ_one, Matrix.one_apply, zero_ne_one] at h00 h11 h01
  have hsq : (V 0 0 0 * V 0 0 1) ^ 2 = (V 0 0 0 * V 0 0 0) * (V 0 0 1 * V 0 0 1) := by ring
  rw [h01, h00, h11] at hsq
  norm_num at hsq

/-! ### 3. Laplacian Degree Matrix Definition in Multidimensional Laplacian Eigenmaps -/

/-- A `2 × 2` symmetric affinity matrix with diagonal `1` and positive off-diagonal `1 / 2`,
distinguishing the diagonal part `diag(W)` from the row-sum degree matrix `diag(W 1)`. -/
noncomputable def errataAffinityW : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2

theorem errataAffinityW_def :
    errataAffinityW = Matrix.of fun i j ↦ if i = j then 1 else 1 / 2 := by
  rfl

@[simp, grind =]
theorem errataAffinityW_apply (i j : Fin 2) :
    errataAffinityW i j = if i = j then 1 else 1 / 2 := by
  rfl

/-- Defining `D` as `Matrix.diagonal (Matrix.diag W)` rather than the row-sum degree matrix
`Matrix.diagonal (fun i ↦ ∑ j, W i j)` fails to annihilate the constant vector `1` under
`L = D - W`, whereas the row-sum degree matrix satisfies `(D - W) 1 = 0`. -/
theorem mle_laplacian_diag_vs_rowSum :
    (Matrix.diagonal (Matrix.diag errataAffinityW) - errataAffinityW) *ᵥ (fun _ ↦ 1) ≠ 0 ∧
    (Matrix.diagonal (fun i ↦ ∑ j, errataAffinityW i j) - errataAffinityW) *ᵥ (fun _ ↦ 1) = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.diag_apply, errataAffinityW_apply, Fin.sum_univ_two, ↓reduceIte,
      zero_ne_one, Pi.zero_apply] at h0
    norm_num at h0
  · ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagonal_apply,
        errataAffinityW_apply, Fin.sum_univ_two] <;>
      norm_num

/-! ### 4. Input-Space Centering vs. Feature-Space Centering in MKPCA -/

/-- For the Gaussian/RBF kernel (`\eqref{ker:rbf}`, `\eqref{ker:gaussian}`), applying the kernel
to input-centered data `centeredTensor X` does not equal double-centering the uncentered kernel
Gram matrix (`H G H`): for `X` with distinct samples `0` and `1`, the `(0, 0)` entry of the
input-centered RBF Gram matrix is `1`, whereas `(H G H) 0 0 = (1 - Real.exp (-1)) / 2 ≠ 1`. -/
theorem mkpca_rbf_input_centering_ne_feature_centering :
    let X : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ l ↦ if l = 0 then 0 else 1
    let G_in_cent : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun l q ↦ rbfKernel 1 (tLateralSlice (centeredTensor X) l)
        (tLateralSlice (centeredTensor X) q)
    let G_uncent : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun l q ↦ rbfKernel 1 (tLateralSlice X l) (tLateralSlice X q)
    G_in_cent 0 0 = 1 ∧
      centeredGramMatrix G_uncent 0 0 = (1 - Real.exp (-1)) / 2 ∧
      G_in_cent ≠ centeredGramMatrix G_uncent := by
  intro X G_in_cent G_uncent
  have h_in00 : G_in_cent 0 0 = 1 := rbfKernel_self one_pos _
  have hd01 : tFrobNormSq (tLateralSlice X 0 - tLateralSlice X 1) = 1 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [tLateralSlice_apply, X]
  have hd10 : tFrobNormSq (tLateralSlice X 1 - tLateralSlice X 0) = 1 := by
    rw [tFrobNormSq_def, tFrobInner_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [tLateralSlice_apply, X]
  have hG00 : G_uncent 0 0 = 1 := rbfKernel_self one_pos _
  have hG11 : G_uncent 1 1 = 1 := rbfKernel_self one_pos _
  have hG01 : G_uncent 0 1 = Real.exp (-1) := by
    dsimp only [G_uncent]
    rw [Matrix.of_apply, rbfKernel_eq_exp one_pos, hd01, div_one]
  have hG10 : G_uncent 1 0 = Real.exp (-1) := by
    dsimp only [G_uncent]
    rw [Matrix.of_apply, rbfKernel_eq_exp one_pos, hd10, div_one]
  have hcent00 : centeredGramMatrix G_uncent 0 0 = (1 - Real.exp (-1)) / 2 := by
    simp only [centeredGramMatrix_apply, Matrix.mul_apply, centeringMatrix_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    rw [hG00, hG01, hG10, hG11]
    norm_num
    ring
  refine ⟨h_in00, hcent00, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [h_in00, hcent00] at h00
  have hexp : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  linarith

/-- For a nonlinear Hilbert feature map `Φ x = (x 0 0 0, (x 0 0 0)^2) ∈ EuclideanSpace ℝ (Fin 2)`,
input-space centering `gramMatrix Φ (centeredTensor X)` disagrees with feature-space double
centering `centeredGramMatrix (gramMatrix Φ X)`: their `(0, 0)` entries are `5 / 16` vs. `1 / 2`. -/
theorem mkpca_feature_map_input_centering_ne_feature_centering :
    let X : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ l ↦ if l = 0 then 0 else 1
    let Φ : (Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then x 0 0 0 else (x 0 0 0) ^ 2)
    gramMatrix Φ (centeredTensor X) 0 0 = 5 / 16 ∧
      centeredGramMatrix (gramMatrix Φ X) 0 0 = 1 / 2 ∧
      gramMatrix Φ (centeredTensor X) ≠ centeredGramMatrix (gramMatrix Φ X) := by
  intro X Φ
  have hc0 : tLateralSlice (centeredTensor X) 0 0 0 0 = -(1 / 2 : ℝ) := by
    simp only [tLateralSlice_apply, centeredTensor_apply, meanLateralSlice_apply, Fin.isValue,
      Fin.sum_univ_two]
    norm_num [X]
  have hPhi_c0 : Φ (tLateralSlice (centeredTensor X) 0) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i.1 = 0 then -(1 / 2 : ℝ) else 1 / 4) := by
    ext i
    fin_cases i
    · simp only [Φ, ↓reduceIte]
      exact hc0
    · simp only [Φ, one_ne_zero, ↓reduceIte]
      rw [hc0]
      norm_num
  have hgram_in : gramMatrix Φ (centeredTensor X) 0 0 = 5 / 16 := by
    simp only [gramMatrix_apply, featureKernel_apply, hPhi_c0]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
    norm_num
  have hG00 : gramMatrix Φ X 0 0 = 0 := by
    simp only [gramMatrix_apply, featureKernel_apply, Φ, tLateralSlice_apply, X]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hG01 : gramMatrix Φ X 0 1 = 0 := by
    simp only [gramMatrix_apply, featureKernel_apply, Φ, tLateralSlice_apply, X]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hG10 : gramMatrix Φ X 1 0 = 0 := by
    simp only [gramMatrix_apply, featureKernel_apply, Φ, tLateralSlice_apply, X]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hG11 : gramMatrix Φ X 1 1 = 2 := by
    simp only [gramMatrix_apply, featureKernel_apply, Φ, tLateralSlice_apply, X]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hcent00 : centeredGramMatrix (gramMatrix Φ X) 0 0 = 1 / 2 := by
    simp only [centeredGramMatrix_apply, Matrix.mul_apply, centeringMatrix_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    rw [hG00, hG01, hG10, hG11]
    norm_num
  refine ⟨hgram_in, hcent00, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  rw [hgram_in, hcent00] at h00
  norm_num at h00

/-! ### 5. Zero-Eigenvalue Breakdown of MKONPP Feature-to-Sample Equivalence -/

private lemma tFftReal_one {a b : ℕ} (A : Fin 1 → Matrix (Fin a) (Fin b) ℝ) (k : Fin 1) :
    tFftReal A k = (A 0).map Complex.ofReal := by
  rw [Subsingleton.elim k 0]
  ext i j
  simp [tFftReal_def, tFft_entry]

private lemma tMul_one_apply {a b d : ℕ} (A : Fin 1 → Matrix (Fin a) (Fin b) ℝ)
    (B : Fin 1 → Matrix (Fin b) (Fin d) ℝ) (k : Fin 1) (r : Fin a) (s : Fin d) :
    tMul A B k r s = ∑ j : Fin b, A 0 r j * B 0 j s := by
  rw [Subsingleton.elim k 0]
  simp [tMul_entry]

/-- For `λ = 0`, the MKONPP transfer `u ↦ Ψ̄̂_0ᴴ *ᵥ u` fails to give an equivalence between
`M̂^{(ker)}_0 *ᵥ u = λ • u` and `(Ḡ_0 * Q̂_0) *ᵥ v = λ • v`, even when `PsiBar` is centered
(`centeredTensor PsiBar = PsiBar`) and `W` is row-normalized (`∑ q, Ŵ_0 l q = 1`): `u₀ = ![0, 1]`
satisfies `M̂^{(ker)}_0 *ᵥ u₀ = 0 • u₀` with `Ψ̄̂_0ᴴ *ᵥ u₀ = 0`, while `v₀ = ![1, 1]` satisfies
`(Ḡ_0 * Q̂_0) *ᵥ v₀ = 0 • v₀` yet lies outside the image of `Ψ̄̂_0ᴴ`. -/
theorem mkonpp_zero_eigenvalue_equivalence_counterexample :
    let PsiBar : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun r l ↦ if r = 0 then (if l = 0 then -1 else 1) else 0
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun l q ↦ if l = q then 0 else 1
    let u₀ : Fin 2 → ℂ := ![0, 1]
    let v₀ : Fin 2 → ℂ := ![1, 1]
    centeredTensor PsiBar = PsiBar ∧
    (∀ l : Fin 2, ∑ q : Fin 2, tFftReal W 0 l q = 1) ∧
    u₀ ≠ 0 ∧
    tFftReal (mkonppScatterTensor PsiBar W) 0 *ᵥ u₀ = (0 : ℂ) • u₀ ∧
    (tFftReal PsiBar 0)ᴴ *ᵥ u₀ = 0 ∧
    v₀ ≠ 0 ∧
    (sliceGramMatrix PsiBar 0 * tFftReal (weightQuadTensor W) 0) *ᵥ v₀ = (0 : ℂ) • v₀ ∧
    ∀ u : Fin 2 → ℂ, (tFftReal PsiBar 0)ᴴ *ᵥ u ≠ v₀ := by
  intro PsiBar W u₀ v₀
  have hcent : centeredTensor PsiBar = PsiBar := by
    ext k r l
    fin_cases k; fin_cases r <;> fin_cases l <;>
      simp [centeredTensor_apply, meanLateralSlice_apply, Fin.sum_univ_two, PsiBar]
  have hWrow : ∀ l : Fin 2, ∑ q : Fin 2, tFftReal W 0 l q = 1 := by
    intro l
    rw [tFftReal_one]
    fin_cases l <;> simp [Matrix.map_apply, Fin.sum_univ_two, W]
  have hu0_ne : u₀ ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [u₀] at h1
  have hPu0 : (tFftReal PsiBar 0)ᴴ *ᵥ u₀ = 0 := by
    ext l
    fin_cases l <;>
      simp [tFftReal_one, mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply,
        Fin.sum_univ_two, PsiBar, u₀]
  have hMu0 : tFftReal (mkonppScatterTensor PsiBar W) 0 *ᵥ u₀ = (0 : ℂ) • u₀ := by
    rw [mkonppScatterTensor_def, tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose,
      ← mulVec_mulVec, ← mulVec_mulVec, hPu0, mulVec_zero, mulVec_zero, zero_smul]
  have hv0_ne : v₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v₀] at h0
  have hQv0 : tFftReal (weightQuadTensor W) 0 *ᵥ v₀ = 0 := by
    rw [weightQuadTensor_def, tFftReal_tMul]
    simp only [tFftReal_sub, Pi.sub_apply, tFftReal_tIdentity, ← mulVec_mulVec]
    have hv0_eq : v₀ = fun _ ↦ (1 : ℂ) := by
      ext l
      fin_cases l <;> rfl
    have hW1 : (1 - tFftReal W 0) *ᵥ v₀ = 0 := by
      rw [hv0_eq]
      exact one_sub_mulVec_one_eq_zero_of_row_sum_one _ hWrow
    rw [hW1, mulVec_zero]
  have hGQv0 :
      (sliceGramMatrix PsiBar 0 * tFftReal (weightQuadTensor W) 0) *ᵥ v₀ = (0 : ℂ) • v₀ := by
    rw [← mulVec_mulVec, hQv0, mulVec_zero, zero_smul]
  have hno_preimage : ∀ u : Fin 2 → ℂ, (tFftReal PsiBar 0)ᴴ *ᵥ u ≠ v₀ := by
    intro u hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [tFftReal_one, mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, PsiBar, v₀, ↓reduceIte, one_ne_zero,
      RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_zero, zero_mul, add_zero, neg_mul, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hsum := congrArg₂ (· + ·) h0 h1
    norm_num at hsum
  exact ⟨hcent, hWrow, hu0_ne, hMu0, hPu0, hv0_ne, hGQv0, hno_preimage⟩

/-! ### 6. Missing Zero-Mean Constraints in MLLE and MLE -/

/-- Counterexample showing that omitting the zero-mean constraint `Y * 𝟏 = 0` in MLLE
(`\eqref{lle1}`–`\eqref{lle3}`) makes the trivial constant mode `Y_triv = (1/√2) 𝟏` feasible for
`Y * Yᵀ = I₁` with strictly smaller objective `0 < 4` than any nontrivial embedding satisfying
`Y * 𝟏 = 0`. -/
theorem mlle_unconstrained_vs_nontrivial_counterexample :
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun l q ↦ if l = q then 0 else 1
    let c : ℝ := 1 / Real.sqrt 2
    let Y_triv : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ c
    let Y_nontriv : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun _ l ↦ if l = 0 then c else -c
    (∀ (ξ : Fin 1) (l : Fin 2), ∑ q : Fin 2, tFftReal W ξ l q = 1) ∧
    tMul Y_triv (tTranspose Y_triv) = tIdentity (Fin 1) 1 ℝ ∧
    tMul Y_triv (onesColTensor 2 1) ≠ 0 ∧
    mlleObjective Y_triv W = 0 ∧
    tMul Y_nontriv (tTranspose Y_nontriv) = tIdentity (Fin 1) 1 ℝ ∧
    tMul Y_nontriv (onesColTensor 2 1) = 0 ∧
    mlleObjective Y_nontriv W = 4 ∧
    (∀ Y : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ,
      tMul Y (tTranspose Y) = tIdentity (Fin 1) 1 ℝ →
      tMul Y (onesColTensor 2 1) = 0 →
      4 ≤ mlleObjective Y W) ∧
    mlleObjective Y_triv W < mlleObjective Y_nontriv W := by
  intro W c Y_triv Y_nontriv
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcsq : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [one_div, inv_pow, Real.sq_sqrt h2pos.le]
    norm_num
  have hWrow : ∀ (ξ : Fin 1) (l : Fin 2), ∑ q : Fin 2, tFftReal W ξ l q = 1 := by
    intro ξ l
    rw [tFftReal_one]
    fin_cases l <;> simp [Matrix.map_apply, Fin.sum_univ_two, W]
  have hmlle_formula (Y : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ) :
      mlleObjective Y W = 2 * (Y 0 0 0 - Y 0 0 1) ^ 2 := by
    rw [mlleObjective_eq_sq_tFrobNorm, sq_tFrobNorm, tFrobNormSq_def, tFrobInner_def]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, ← sq]
    have hz0 : tMul Y (tIdentity (Fin 2) 1 ℝ - tTranspose W) 0 0 0 = Y 0 0 0 - Y 0 0 1 := by
      rw [tMul_one_apply]
      simp [Fin.sum_univ_two, tIdentity_apply, tTranspose_apply, Function.swap, W]
      ring
    have hz1 : tMul Y (tIdentity (Fin 2) 1 ℝ - tTranspose W) 0 0 1 = -(Y 0 0 0 - Y 0 0 1) := by
      rw [tMul_one_apply]
      simp [Fin.sum_univ_two, tIdentity_apply, tTranspose_apply, Function.swap, W]
      ring
    rw [hz0, hz1]
    ring
  have htriv_orth : tMul Y_triv (tTranspose Y_triv) = tIdentity (Fin 1) 1 ℝ := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [tMul_one_apply]
    simp only [tTranspose_apply, transpose_apply, tIdentity_apply, ↓reduceIte,
      Matrix.one_apply, Fin.sum_univ_two, Y_triv, Matrix.of_apply]
    linarith [show c * c + c * c = 2 * c ^ 2 by ring, hcsq]
  have htriv_one : tMul Y_triv (onesColTensor 2 1) ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    rw [tMul_one_apply] at h0
    simp only [onesColTensor_apply, Fin.val_zero, ↓reduceIte, mul_one, Fin.sum_univ_two,
      Pi.zero_apply, Matrix.zero_apply, Y_triv, Matrix.of_apply] at h0
    have hcpos : 0 < c := by positivity
    linarith
  have htriv_obj : mlleObjective Y_triv W = 0 := by
    rw [hmlle_formula]
    simp [Y_triv]
  have hnontriv_orth : tMul Y_nontriv (tTranspose Y_nontriv) = tIdentity (Fin 1) 1 ℝ := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [tMul_one_apply]
    simp only [tTranspose_apply, transpose_apply, tIdentity_apply, ↓reduceIte,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, Y_nontriv, Matrix.of_apply]
    linarith [show c * c + (-c) * (-c) = 2 * c ^ 2 by ring, hcsq]
  have hnontriv_one : tMul Y_nontriv (onesColTensor 2 1) = 0 := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [tMul_one_apply]
    simp [onesColTensor_apply, Fin.sum_univ_two, Y_nontriv]
  have hnontriv_obj : mlleObjective Y_nontriv W = 4 := by
    rw [hmlle_formula]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add, Y_nontriv, Matrix.of_apply]
    linarith [show 2 * (c + c) ^ 2 = 8 * c ^ 2 by ring, hcsq]
  have hlower : ∀ Y : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ,
      tMul Y (tTranspose Y) = tIdentity (Fin 1) 1 ℝ →
      tMul Y (onesColTensor 2 1) = 0 →
      4 ≤ mlleObjective Y W := by
    intro Y hY hY1
    have hnorm := congrFun (congrFun (congrFun hY 0) 0) 0
    have hzero := congrFun (congrFun (congrFun hY1 0) 0) 0
    rw [tMul_one_apply] at hnorm hzero
    simp only [tTranspose_apply, neg_zero, transpose_apply, tIdentity_apply, ↓reduceIte,
      Matrix.one_apply, Fin.sum_univ_two] at hnorm
    simp only [onesColTensor_apply, Fin.val_zero, ↓reduceIte, mul_one, Fin.sum_univ_two,
      Pi.zero_apply, Matrix.zero_apply] at hzero
    have hy1 : Y 0 0 1 = -Y 0 0 0 := by linarith
    rw [hmlle_formula, hy1]
    rw [hy1] at hnorm
    linarith [show 2 * (Y 0 0 0 - -Y 0 0 0) ^ 2 =
      4 * (Y 0 0 0 * Y 0 0 0 + -Y 0 0 0 * -Y 0 0 0) by ring]
  have hlt : mlleObjective Y_triv W < mlleObjective Y_nontriv W := by
    rw [htriv_obj, hnontriv_obj]
    norm_num
  exact ⟨hWrow, htriv_orth, htriv_one, htriv_obj, hnontriv_orth, hnontriv_one, hnontriv_obj,
    hlower, hlt⟩

/-- Counterexample showing that omitting the `D`-orthogonality constraint `Z * D * 𝟏 = 0` in MLE
(`\eqref{lap3}`–`\eqref{lap6}`) makes the trivial constant mode `Z_triv = (1/√3) 𝟏` feasible for
`Z * D * Zᵀ = I₁` with strictly smaller objective `0 < 2 / 3` than any nontrivial embedding
satisfying `Z * D * 𝟏 = 0`. -/
theorem mle_unconstrained_vs_nontrivial_counterexample :
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ errataAffinityW
    let D : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun l q ↦ if l = q then ∑ r : Fin 2, errataAffinityW l r else 0
    let c : ℝ := 1 / Real.sqrt 3
    let Z_triv : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ c
    let Z_nontriv : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun _ l ↦ if l = 0 then c else -c
    IsTPD D ∧
    IsTPSD (laplacianTensor D W) ∧
    (∀ ξ : Fin 1, tFftReal (laplacianTensor D W) ξ *ᵥ (fun _ ↦ 1) = 0) ∧
    tMul (tMul Z_triv D) (tTranspose Z_triv) = tIdentity (Fin 1) 1 ℝ ∧
    tMul (tMul Z_triv D) (onesColTensor 2 1) ≠ 0 ∧
    mleObjective Z_triv D W = 0 ∧
    tMul (tMul Z_nontriv D) (tTranspose Z_nontriv) = tIdentity (Fin 1) 1 ℝ ∧
    tMul (tMul Z_nontriv D) (onesColTensor 2 1) = 0 ∧
    mleObjective Z_nontriv D W = 2 / 3 ∧
    (∀ Z : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ,
      tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin 1) 1 ℝ →
      tMul (tMul Z D) (onesColTensor 2 1) = 0 →
      2 / 3 ≤ mleObjective Z D W) ∧
    mleObjective Z_triv D W < mleObjective Z_nontriv D W := by
  intro W D c Z_triv Z_nontriv
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hcsq : c ^ 2 = 1 / 3 := by
    dsimp only [c]
    rw [one_div, inv_pow, Real.sq_sqrt h3pos.le]
    norm_num
  have hD_diag : ∀ l q, D 0 l q = if l = q then (3 / 2 : ℝ) else 0 := by
    intro l q
    fin_cases l <;> fin_cases q <;>
      simp [D, Fin.sum_univ_two, errataAffinityW_apply] <;> norm_num
  have hL_entry : ∀ l q, laplacianTensor D W 0 l q = if l = q then (1 / 2 : ℝ) else -(1 / 2) := by
    intro l q
    fin_cases l <;> fin_cases q <;>
      simp [laplacianTensor_apply, hD_diag, W, errataAffinityW_apply] <;> norm_num
  have hDpos : IsTPD D := by
    rw [isTPD_iff_tFftReal_posDef]
    intro ξ
    rw [tFftReal_one]
    have hHerm : ((D 0).map Complex.ofReal).IsHermitian := by
      ext l q
      fin_cases l <;> fin_cases q <;>
        simp [conjTranspose_apply, Matrix.map_apply, hD_diag]
    refine PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro x hx
    have hquad :
        star x ⬝ᵥ (((D 0).map Complex.ofReal) *ᵥ x) =
          RCLike.ofReal ((3 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) := by
      have hnorm (j : Fin 2) : star (x j) * x j = ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, RCLike.conj_mul, ← RCLike.ofReal_pow]
        rfl
      simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply,
        Fin.sum_univ_two, Fin.isValue, hD_diag, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.ofReal_zero, zero_mul, add_zero, zero_add]
      rw [show star (x 0) * (((3 / 2 : ℝ) : ℂ) * x 0) + star (x 1) * (((3 / 2 : ℝ) : ℂ) * x 1) =
          ((3 / 2 : ℝ) : ℂ) * (star (x 0) * x 0 + star (x 1) * x 1) by ring,
        hnorm 0, hnorm 1]
      push_cast
      rfl
    rw [hquad]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    have hpos : 0 < (3 / 2 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      fin_cases j₀
      · exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
          (sq_pos_of_pos (norm_pos_iff.mpr hj₀)) (sq_nonneg _))
      · exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (norm_pos_iff.mpr hj₀)))
    exact (RCLike.ofReal_pos (K := ℂ)).mpr hpos
  have hLpos : IsTPSD (laplacianTensor D W) := by
    rw [isTPSD_iff_tFftReal_posSemidef]
    intro ξ
    rw [tFftReal_one]
    let s : ℝ := 1 / Real.sqrt 2
    let B : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun _ l ↦ ((if l = 0 then s else -s : ℝ) : ℂ)
    have hs2 : s * s = 1 / 2 := by
      have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        s * s = (Real.sqrt 2 ^ 2)⁻¹ := by dsimp only [s]; ring
        _ = 1 / 2 := by rw [hsqrt]; norm_num
    have hss_c : (s : ℂ) * (s : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hs2]
    have hEq : ((laplacianTensor D W 0).map Complex.ofReal) = Bᴴ * B := by
      ext l q
      rw [Matrix.map_apply, hL_entry]
      fin_cases l <;> fin_cases q <;>
        simp [B, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_ofReal,
          hss_c]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hL1 : ∀ ξ : Fin 1, tFftReal (laplacianTensor D W) ξ *ᵥ (fun _ ↦ 1) = 0 := by
    intro ξ
    rw [tFftReal_one]
    ext l
    simp only [mulVec, dotProduct, mul_one, Matrix.map_apply, Fin.sum_univ_two, Pi.zero_apply]
    fin_cases l <;> rw [hL_entry, hL_entry] <;> simp
  have hmle_formula (Z : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ) :
      mleObjective Z D W = (1 / 2 : ℝ) * (Z 0 0 0 - Z 0 0 1) ^ 2 := by
    rw [mleObjective_def, tFTrace_eq_firstSlice_trace, Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_one]
    simp_rw [tMul_one_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, tTranspose_apply, neg_zero, transpose_apply,
      hL_entry, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  have htriv_orth : tMul (tMul Z_triv D) (tTranspose Z_triv) = tIdentity (Fin 1) 1 ℝ := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp_rw [tMul_one_apply]
    simp only [Fin.sum_univ_two, tTranspose_apply, transpose_apply,
      tIdentity_apply, ↓reduceIte, Matrix.one_apply, Fin.isValue, hD_diag, zero_ne_one,
      one_ne_zero, mul_zero, add_zero, zero_add, Z_triv, Matrix.of_apply]
    linarith [show c * (3 / 2) * c + c * (3 / 2) * c = 3 * c ^ 2 by ring, hcsq]
  have htriv_one : tMul (tMul Z_triv D) (onesColTensor 2 1) ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    simp_rw [tMul_one_apply] at h0
    simp only [Fin.sum_univ_two, Fin.isValue, hD_diag, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, add_zero, zero_add, onesColTensor_apply, Fin.val_zero, mul_one, Pi.zero_apply,
      Matrix.zero_apply, Z_triv, Matrix.of_apply] at h0
    have hcpos : 0 < c := by positivity
    linarith
  have htriv_obj : mleObjective Z_triv D W = 0 := by
    rw [hmle_formula]
    simp [Z_triv]
  have hnontriv_orth : tMul (tMul Z_nontriv D) (tTranspose Z_nontriv) = tIdentity (Fin 1) 1 ℝ := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp_rw [tMul_one_apply]
    simp only [Fin.sum_univ_two, tTranspose_apply, transpose_apply,
      tIdentity_apply, ↓reduceIte, Matrix.one_apply, Fin.isValue, hD_diag, zero_ne_one,
      one_ne_zero, mul_zero, add_zero, zero_add, Z_nontriv, Matrix.of_apply]
    linarith [show c * (3 / 2) * c + (-c) * (3 / 2) * (-c) = 3 * c ^ 2 by ring, hcsq]
  have hnontriv_one : tMul (tMul Z_nontriv D) (onesColTensor 2 1) = 0 := by
    ext k a b
    obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp_rw [tMul_one_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, hD_diag, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, add_zero, zero_add, onesColTensor_apply, Fin.val_zero, mul_one, Pi.zero_apply,
      Matrix.zero_apply, Z_nontriv, Matrix.of_apply]
    ring
  have hnontriv_obj : mleObjective Z_nontriv D W = 2 / 3 := by
    rw [hmle_formula]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add, Z_nontriv, Matrix.of_apply]
    linarith [show (1 / 2 : ℝ) * (c + c) ^ 2 = 2 * c ^ 2 by ring, hcsq]
  have hlower : ∀ Z : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ,
      tMul (tMul Z D) (tTranspose Z) = tIdentity (Fin 1) 1 ℝ →
      tMul (tMul Z D) (onesColTensor 2 1) = 0 →
      2 / 3 ≤ mleObjective Z D W := by
    intro Z hZ hZ1
    have hnorm := congrFun (congrFun (congrFun hZ 0) 0) 0
    have hzero := congrFun (congrFun (congrFun hZ1 0) 0) 0
    rw [tMul_one_apply, Fin.sum_univ_two, tMul_one_apply, tMul_one_apply] at hnorm hzero
    simp only [Fin.sum_univ_two, Fin.isValue, hD_diag, ↓reduceIte, zero_ne_one, one_ne_zero,
      mul_zero, add_zero, zero_add, tTranspose_apply, neg_zero, transpose_apply, tIdentity_apply,
      Matrix.one_apply, onesColTensor_apply, Fin.val_zero, mul_one, Pi.zero_apply,
      Matrix.zero_apply] at hnorm hzero
    have hz1 : Z 0 0 1 = -Z 0 0 0 := by linarith
    rw [hmle_formula, hz1]
    rw [hz1] at hnorm
    linarith [show (1 / 2 : ℝ) * (Z 0 0 0 - -Z 0 0 0) ^ 2 = 2 * (Z 0 0 0) ^ 2 by ring,
      show Z 0 0 0 * (3 / 2) * Z 0 0 0 + -Z 0 0 0 * (3 / 2) * -Z 0 0 0 = 3 * (Z 0 0 0) ^ 2 by ring]
  have hlt : mleObjective Z_triv D W < mleObjective Z_nontriv D W := by
    rw [htriv_obj, hnontriv_obj]
    norm_num
  exact ⟨hDpos, hLpos, hL1, htriv_orth, htriv_one, htriv_obj, hnontriv_orth, hnontriv_one,
    hnontriv_obj, hlower, hlt⟩

end Papers.arxiv_2601_00729
