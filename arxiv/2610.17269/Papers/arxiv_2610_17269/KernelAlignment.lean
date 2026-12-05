module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Schlesinger, Wolfgang Gatterbauer,
   Robin Walters, "Measuring Learned Equivariance: An Information Theoretic Approach",
   arXiv:2610.17269 (v1), https://arxiv.org/abs/2610.17269v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17269.Basic
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Hilbert–Schmidt Independence Criterion, Centered Kernel Alignment, and CKALE

This module formalizes the centering matrix, Gram matrices, Hilbert–Schmidt Independence
Criterion (HSIC), Centered Kernel Alignment (CKA), the extremal CKA characterization, and the
orthogonal equivariance test (`\ckale`) from Claire Schlesinger, Wolfgang Gatterbauer, and
Robin Walters, *Measuring Learned Equivariance: An Information Theoretic Approach*
(`arXiv:2610.17269v1`).

## Main declarations

* `Papers.arxiv_2610_17269.centeringMatrix` and `Papers.arxiv_2610_17269.centeredGram` — the
  $n \times n$ centering matrix $H = I_n - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top$ and centered
  Gram matrix $\tilde{K} = H K H$.
* `Papers.arxiv_2610_17269.kernelGramMatrix`, `Papers.arxiv_2610_17269.featureKernel`,
  `Papers.arxiv_2610_17269.linearKernel`, `Papers.arxiv_2610_17269.rbfKernel` — kernel
  evaluations and $n \times n$ sample Gram matrices.
* `Papers.arxiv_2610_17269.hsic` and `Papers.arxiv_2610_17269.cka` — HSIC and CKA on real
  $n \times n$ kernel matrices, together with bounds $\mathrm{CKA}(K_X, K_Y) \in [0, 1]$ for
  positive semidefinite kernels.
* `Papers.arxiv_2610_17269.cka_eq_one_iff` — extremal CKA characterization: for non-degenerate
  positive semidefinite kernel matrices, $\mathrm{CKA}(K_X, K_Y) = 1 \iff \exists c > 0,\,
  \tilde{X} = c\,\tilde{Y}$.
* `Papers.arxiv_2610_17269.IsOrthogonallyInvariantKernel` and
  `Papers.arxiv_2610_17269.ckale_not_isEquivariantAt_of_lt_one` — necessity of maximal CKA for
  equivariance under orthogonal feature transformations.

## Source correspondence

* Section 3.3 (`iclr2027_conference.tex:328-335`, Equation 3): `centeringMatrix`,
  `kernelGramMatrix`, `linearKernel`, `rbfKernel`, `hsic`.
* Section 3.4 (`iclr2027_conference.tex:342-348`, Equation 4): `cka`, `cka_nonneg`, `cka_le_one`.
* Section 4.2 (`iclr2027_conference.tex:409-423`, Proposition 2, and line 514):
  `IsOrthogonallyInvariantKernel`, `ckale_cka_eq_one_of_isEquivariantAt`,
  `ckale_not_isEquivariantAt_of_lt_one`, `cka_linearKernel_orthogonal_smul`.
* Appendix A (`iclr2027_conference.tex:863-897`, Lemma 2
  `lemma:extremal-cka-proportional-gram-matrices`): `cka_eq_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_17269

section Centering

/-- The $n \times n$ centering matrix $H = I_n - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top$. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))

/-- Entrywise formula for `centeringMatrix`. -/
lemma centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then 1 else 0) - 1 / (n : ℝ) := by
  simp [centeringMatrix, Matrix.one_apply]

/-- The centering matrix $H$ is symmetric. -/
theorem isSymm_centeringMatrix (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, centeringMatrix_apply, eq_comm]

/-- The conjugate transpose of the real centering matrix $H$ equals $H$. -/
theorem conjTranspose_centeringMatrix (n : ℕ) : (centeringMatrix n)ᴴ = centeringMatrix n := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_centeringMatrix n

/-- The centering matrix $H$ is idempotent: $H^2 = H$. -/
theorem centeringMatrix_mul_self (n : ℕ) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext i j
    simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, mul_sub, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
    split_ifs <;> ring

/-- Centered Gram matrix $\tilde{K} = H K H$ of an $n \times n$ matrix $K$. -/
noncomputable def centeredGram {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringMatrix n * K * centeringMatrix n

/-- Unfolding lemma for `centeredGram`. -/
lemma centeredGram_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    centeredGram K = centeringMatrix n * K * centeringMatrix n := rfl

/-- Centering preserves matrix symmetry. -/
theorem isSymm_centeredGram {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    (centeredGram K).IsSymm := by
  rw [centeredGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    isSymm_centeringMatrix n, hK.eq, Matrix.mul_assoc]

/-- Centering preserves positive semidefiniteness: if $K \succeq 0$, then $H K H \succeq 0$. -/
theorem posSemidef_centeredGram {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (centeredGram K).PosSemidef := by
  have h := hK.mul_mul_conjTranspose_same (centeringMatrix n)
  rwa [conjTranspose_centeringMatrix] at h

/-- Centering is linear in its matrix argument (`c • K`). -/
theorem centeredGram_smul {n : ℕ} (c : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    centeredGram (c • K) = c • centeredGram K := by
  simp only [centeredGram_def, Matrix.mul_smul, Matrix.smul_mul]

end Centering

section KernelsAndGram

variable {n : ℕ}

/-- The $n \times n$ Gram matrix $K_{\mathbf{Y}}(i, j) = K(y_i, y_j)$ of a kernel $K$ on a
finite sample $y : \mathrm{Fin}\; n \to \mathcal{Y}$. -/
def kernelGramMatrix {𝒴 : Type*} (K : 𝒴 → 𝒴 → ℝ) (y : Fin n → 𝒴) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ K (y i) (y j)

@[simp]
lemma kernelGramMatrix_apply {𝒴 : Type*} (K : 𝒴 → 𝒴 → ℝ) (y : Fin n → 𝒴) (i j : Fin n) :
    kernelGramMatrix K y i j = K (y i) (y j) := rfl

/-- Feature-map kernel $K(y, y') = \langle \theta(y), \theta(y') \rangle_{\mathbb{R}}$ induced by
$\theta : \mathcal{Y} \to \mathcal{H}$ into a real inner product space. -/
def featureKernel {𝒴 ℋ : Type*} [Inner ℝ ℋ] (θ : 𝒴 → ℋ) (y y' : 𝒴) : ℝ :=
  ⟪θ y, θ y'⟫_ℝ

@[simp]
lemma featureKernel_apply {𝒴 ℋ : Type*} [Inner ℝ ℋ] (θ : 𝒴 → ℋ) (y y' : 𝒴) :
    featureKernel θ y y' = ⟪θ y, θ y'⟫_ℝ := rfl

/-- The kernel Gram matrix of `featureKernel θ` on `y` coincides with Mathlib's `Matrix.gram`. -/
theorem kernelGramMatrix_featureKernel_eq_gram {𝒴 ℋ : Type*} [Inner ℝ ℋ]
    (θ : 𝒴 → ℋ) (y : Fin n → 𝒴) :
    kernelGramMatrix (featureKernel θ) y = Matrix.gram ℝ (θ ∘ y) := rfl

/-- Every feature-map kernel yields a positive semidefinite sample Gram matrix. -/
theorem posSemidef_kernelGramMatrix_featureKernel {𝒴 ℋ : Type*}
    [SeminormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] (θ : 𝒴 → ℋ) (y : Fin n → 𝒴) :
    (kernelGramMatrix (featureKernel θ) y).PosSemidef :=
  Matrix.posSemidef_gram ℝ (θ ∘ y)

/-- Linear kernel $K_{\mathrm{lin}}(y, y') = \langle y, y' \rangle_{\mathbb{R}}$. -/
def linearKernel {𝒴 : Type*} [Inner ℝ 𝒴] (y y' : 𝒴) : ℝ :=
  ⟪y, y'⟫_ℝ

@[simp]
lemma linearKernel_apply {𝒴 : Type*} [Inner ℝ 𝒴] (y y' : 𝒴) :
    linearKernel y y' = ⟪y, y'⟫_ℝ := rfl

/-- The linear kernel Gram matrix on any finite sample is positive semidefinite. -/
theorem posSemidef_kernelGramMatrix_linearKernel {𝒴 : Type*}
    [SeminormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] (y : Fin n → 𝒴) :
    (kernelGramMatrix linearKernel y).PosSemidef :=
  Matrix.posSemidef_gram ℝ y

/-- Radial basis function (RBF / Gaussian) kernel
$K_{\mathrm{RBF},\sigma}(y, y') = \exp(-\|y - y'\|^2 / (2\sigma^2))$. -/
noncomputable def rbfKernel {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] (σ : ℝ) (y y' : 𝒴) : ℝ :=
  Real.exp (-‖y - y'‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding lemma for `rbfKernel`. -/
lemma rbfKernel_def {𝒴 : Type*} [SeminormedAddCommGroup 𝒴] (σ : ℝ) (y y' : 𝒴) :
    rbfKernel σ y y' = Real.exp (-‖y - y'‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Expresses `kernelGramMatrix (rbfKernel σ) y` as a submatrix of `RadialBasis.gaussianKernel`. -/
theorem kernelGramMatrix_rbfKernel_eq_submatrix {𝒴 : Type*} [SeminormedAddCommGroup 𝒴]
    (σ : ℝ) (y : Fin n → 𝒴) :
    kernelGramMatrix (rbfKernel σ) y =
      (Matrix.of (RadialBasis.gaussianKernel (1 / (2 * σ ^ 2)))).submatrix y y := by
  ext i j
  simp only [kernelGramMatrix_apply, rbfKernel_def, Matrix.submatrix_apply, Matrix.of_apply,
    RadialBasis.gaussianKernel_def]
  ring_nf

/-- For any nonzero bandwidth $\sigma \neq 0$, the RBF kernel Gram matrix on a finite sample in a
finite-dimensional real inner product space is positive semidefinite. -/
theorem posSemidef_kernelGramMatrix_rbfKernel {𝒴 : Type*}
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴]
    {σ : ℝ} (hσ : σ ≠ 0) (y : Fin n → 𝒴) :
    (kernelGramMatrix (rbfKernel σ) y).PosSemidef := by
  rw [kernelGramMatrix_rbfKernel_eq_submatrix]
  have ht : 0 < 1 / (2 * σ ^ 2) := by positivity
  exact (RadialBasis.posSemidef_gaussianKernel (V := 𝒴) ht).submatrix y

end KernelsAndGram

section HSICAndCKA

variable {n : ℕ}

/-- Hilbert–Schmidt Independence Criterion
$\mathrm{HSIC}(K_X, K_Y) = \langle H K_X H, H K_Y H \rangle_F$
on $n \times n$ real kernel matrices. -/
noncomputable def hsic (KX KY : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⟪centeredGram KX, centeredGram KY⟫_ℝ

/-- Unfolding lemma for `hsic`. -/
lemma hsic_def (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    hsic KX KY = ⟪centeredGram KX, centeredGram KY⟫_ℝ := rfl

/-- For symmetric $K_X$, $\mathrm{HSIC}(K_X, K_Y) = \mathrm{tr}(\tilde{X}\tilde{Y})$. -/
theorem hsic_eq_trace {KX : Matrix (Fin n) (Fin n) ℝ} (hKX : KX.IsSymm)
    (KY : Matrix (Fin n) (Fin n) ℝ) :
    hsic KX KY = (centeredGram KX * centeredGram KY).trace := by
  rw [hsic_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_centeredGram hKX).eq]

/-- HSIC is symmetric in its two kernel matrices. -/
theorem hsic_symm (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    hsic KX KY = hsic KY KX :=
  real_inner_comm _ _

/-- Self-HSIC equals the squared Frobenius norm of the centered Gram matrix:
$\mathrm{HSIC}(K, K) = \|\tilde{K}\|_F^2$. -/
theorem hsic_self_eq_norm_sq (K : Matrix (Fin n) (Fin n) ℝ) :
    hsic K K = ‖centeredGram K‖ ^ 2 := by
  rw [hsic_def, real_inner_self_eq_norm_sq]

/-- HSIC is nonnegative for positive semidefinite kernel matrices $K_X, K_Y \succeq 0$. -/
theorem hsic_nonneg {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hKX : KX.PosSemidef) (hKY : KY.PosSemidef) :
    0 ≤ hsic KX KY := by
  rw [hsic_eq_trace hKX.isHermitian.isSymm]
  have h := (posSemidef_centeredGram hKX).trace_transpose_mul_mul_mul_nonneg
    (posSemidef_centeredGram hKY) (1 : Matrix (Fin n) (Fin n) ℝ)
  simpa only [Matrix.transpose_one, one_mul, mul_one] using h

/-- HSIC is homogeneous in its first argument under scalar multiplication. -/
theorem hsic_smul_left (c : ℝ) (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    hsic (c • KX) KY = c * hsic KX KY := by
  simp only [hsic_def, centeredGram_smul, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

/-- HSIC is homogeneous in its second argument under scalar multiplication. -/
theorem hsic_smul_right (c : ℝ) (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    hsic KX (c • KY) = c * hsic KX KY := by
  rw [hsic_symm, hsic_smul_left, hsic_symm]

/-- Centered Kernel Alignment
$\mathrm{CKA}(K_X, K_Y) =
\frac{\mathrm{HSIC}(K_X, K_Y)}{\sqrt{\mathrm{HSIC}(K_X, K_X)\,\mathrm{HSIC}(K_Y, K_Y)}}$. -/
noncomputable def cka (KX KY : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  hsic KX KY / Real.sqrt (hsic KX KX * hsic KY KY)

/-- Unfolding lemma for `cka`. -/
lemma cka_def (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka KX KY = hsic KX KY / Real.sqrt (hsic KX KX * hsic KY KY) := rfl

/-- Expresses $\mathrm{CKA}(K_X, K_Y)$ as the Frobenius cosine similarity
$\frac{\langle \tilde{X}, \tilde{Y} \rangle_F}{\|\tilde{X}\|_F\,\|\tilde{Y}\|_F}$. -/
theorem cka_eq_inner_div_norm_mul_norm (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka KX KY = ⟪centeredGram KX, centeredGram KY⟫_ℝ /
      (‖centeredGram KX‖ * ‖centeredGram KY‖) := by
  rw [cka_def, hsic_def, hsic_self_eq_norm_sq, hsic_self_eq_norm_sq,
    ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- CKA is symmetric in its two kernel matrices. -/
theorem cka_symm (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka KX KY = cka KY KX := by
  rw [cka_def, cka_def, hsic_symm KX KY, mul_comm (hsic KX KX)]

/-- CKA is nonnegative for positive semidefinite kernel matrices $K_X, K_Y \succeq 0$. -/
theorem cka_nonneg {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hKX : KX.PosSemidef) (hKY : KY.PosSemidef) :
    0 ≤ cka KX KY := by
  rw [cka_def]
  exact div_nonneg (hsic_nonneg hKX hKY) (Real.sqrt_nonneg _)

/-- CKA is bounded above by `1` for any two kernel matrices. -/
theorem cka_le_one (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka KX KY ≤ 1 := by
  rw [cka_eq_inner_div_norm_mul_norm]
  have hden : 0 ≤ ‖centeredGram KX‖ * ‖centeredGram KY‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases eq_or_lt_of_le hden with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    exact real_inner_le_norm _ _

/-- Self-CKA equals `1` whenever the centered Gram matrix is nonzero. -/
theorem cka_self {K : Matrix (Fin n) (Fin n) ℝ} (hK0 : centeredGram K ≠ 0) :
    cka K K = 1 := by
  rw [cka_eq_inner_div_norm_mul_norm, real_inner_self_eq_norm_sq, sq]
  have hnorm : ‖centeredGram K‖ ≠ 0 := norm_ne_zero_iff.mpr hK0
  exact div_self (mul_ne_zero hnorm hnorm)

/-- CKA is invariant under positive rescaling of its first kernel matrix. -/
theorem cka_smul_left {c : ℝ} (hc : 0 < c) (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka (c • KX) KY = cka KX KY := by
  simp only [cka_eq_inner_div_norm_mul_norm, centeredGram_smul,
    Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, norm_smul,
    Real.norm_of_nonneg hc.le]
  have hc_ne : c ≠ 0 := hc.ne'
  calc
    c * ⟪centeredGram KX, centeredGram KY⟫_ℝ / (c * ‖centeredGram KX‖ * ‖centeredGram KY‖)
      = (c * ⟪centeredGram KX, centeredGram KY⟫_ℝ) /
          (c * (‖centeredGram KX‖ * ‖centeredGram KY‖)) := by ring
    _ = ⟪centeredGram KX, centeredGram KY⟫_ℝ /
          (‖centeredGram KX‖ * ‖centeredGram KY‖) :=
        mul_div_mul_left _ _ hc_ne

/-- CKA is invariant under positive rescaling of its second kernel matrix. -/
theorem cka_smul_right {c : ℝ} (hc : 0 < c) (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    cka KX (c • KY) = cka KX KY := by
  rw [cka_symm, cka_smul_left hc, cka_symm]

private lemma frobenius_inner_eq_norm_mul_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = ‖A‖ * ‖B‖ ↔ ‖B‖ • A = ‖A‖ • B := by
  have hright (r : ℝ) (U V : Matrix (Fin n) (Fin n) ℝ) :
      ⟪U, r • V⟫_ℝ = r * ⟪U, V⟫_ℝ := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have hexpand :
      ‖‖B‖ • A - ‖A‖ • B‖ ^ 2 =
        2 * ‖A‖ * ‖B‖ * (‖A‖ * ‖B‖ - ⟪A, B⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Matrix.frobenius_inner_smul_left, hright, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm B A]
    ring
  constructor
  · intro h
    have hnorm0 : ‖‖B‖ • A - ‖A‖ • B‖ ^ 2 = 0 := by
      rw [hexpand, h]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  · intro h
    have hnorm0 : ‖‖B‖ • A - ‖A‖ • B‖ ^ 2 = 0 := by
      rw [h, sub_self, norm_zero, sq, mul_zero]
    rw [hexpand, mul_eq_zero] at hnorm0
    rcases hnorm0 with h0 | hdiff
    · have hAB0 : ‖A‖ = 0 ∨ ‖B‖ = 0 := by
        rcases mul_eq_zero.mp h0 with h2A | hB
        · rcases mul_eq_zero.mp h2A with h2 | hA
          · norm_num at h2
          · exact Or.inl hA
        · exact Or.inr hB
      rcases hAB0 with hA0 | hB0
      · have hA : A = 0 := norm_eq_zero.mp hA0
        simp [hA]
      · have hB : B = 0 := norm_eq_zero.mp hB0
        simp [hB]
    · exact sub_eq_zero.mp hdiff |>.symm

/-- **Extremal CKA characterization** (Lemma 2, `lemma:extremal-cka-proportional-gram-matrices`):
under the nondegeneracy assumption $\tilde{X} \neq 0$ and $\tilde{Y} \neq 0$ where
$\tilde{X} = H K_X H$ and $\tilde{Y} = H K_Y H$,
$\mathrm{CKA}(K_X, K_Y) = 1 \iff \exists c > 0,\, \tilde{X} = c\,\tilde{Y}$. -/
theorem cka_eq_one_iff {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hX0 : centeredGram KX ≠ 0) (hY0 : centeredGram KY ≠ 0) :
    cka KX KY = 1 ↔ ∃ c : ℝ, 0 < c ∧ centeredGram KX = c • centeredGram KY := by
  let Xtilde := centeredGram KX
  let Ytilde := centeredGram KY
  change cka KX KY = 1 ↔ ∃ c : ℝ, 0 < c ∧ Xtilde = c • Ytilde
  have hXnorm : 0 < ‖Xtilde‖ := norm_pos_iff.mpr hX0
  have hYnorm : 0 < ‖Ytilde‖ := norm_pos_iff.mpr hY0
  have hden : 0 < ‖Xtilde‖ * ‖Ytilde‖ := mul_pos hXnorm hYnorm
  rw [cka_eq_inner_div_norm_mul_norm]
  change ⟪Xtilde, Ytilde⟫_ℝ / (‖Xtilde‖ * ‖Ytilde‖) = 1 ↔ ∃ c : ℝ, 0 < c ∧ Xtilde = c • Ytilde
  rw [div_eq_one_iff_eq hden.ne', frobenius_inner_eq_norm_mul_iff]
  constructor
  · intro hcol
    refine ⟨‖Xtilde‖ / ‖Ytilde‖, div_pos hXnorm hYnorm, ?_⟩
    ext i j
    have hij : ‖Ytilde‖ * Xtilde i j = ‖Xtilde‖ * Ytilde i j := by
      simpa [Matrix.smul_apply] using congr_fun (congr_fun hcol i) j
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hYnorm.ne']
    linarith
  · rintro ⟨c, hc, hXeq⟩
    rw [hXeq, norm_smul, Real.norm_of_nonneg hc.le]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

end HSICAndCKA

section CKALE

variable {n : ℕ} {G 𝒳 𝒴 : Type*}

/-- A kernel $K : \mathcal{Y} \to \mathcal{Y} \to \mathbb{R}$ on a real inner product space
$\mathcal{Y}$ is orthogonally invariant if $K(U y, U y') = K(y, y')$ for every linear isometry
$U : \mathcal{Y} \simeqₗᵢ[\mathbb{R}] \mathcal{Y}$ and all $y, y' \in \mathcal{Y}$. -/
def IsOrthogonallyInvariantKernel [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    (K : 𝒴 → 𝒴 → ℝ) : Prop :=
  ∀ (U : 𝒴 ≃ₗᵢ[ℝ] 𝒴) (y y' : 𝒴), K (U y) (U y') = K y y'

/-- The linear kernel $K_{\mathrm{lin}}(y, y') = \langle y, y' \rangle_{\mathbb{R}}$ is
orthogonally invariant. -/
theorem isOrthogonallyInvariantKernel_linearKernel
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] :
    IsOrthogonallyInvariantKernel (linearKernel : 𝒴 → 𝒴 → ℝ) := by
  intro U y y'
  exact U.inner_map_map y y'

/-- The RBF kernel $K_{\mathrm{RBF},\sigma}(y, y') = \exp(-\|y - y'\|^2 / (2\sigma^2))$ is
orthogonally invariant for every $\sigma \in \mathbb{R}$. -/
theorem isOrthogonallyInvariantKernel_rbfKernel
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴] (σ : ℝ) :
    IsOrthogonallyInvariantKernel (rbfKernel σ : 𝒴 → 𝒴 → ℝ) := by
  intro U y y'
  simp only [rbfKernel, ← map_sub U y y', LinearIsometryEquiv.norm_map]

/-- If $f$ is $G$-equivariant at $g$ with an orthogonal output transformation
$\rho_{\mathcal{Y}}(g) : \mathcal{Y} \simeqₗᵢ[\mathbb{R}] \mathcal{Y}$, and $K$ is an
orthogonally invariant kernel with non-degenerate centered Gram matrix on $f(\mathbf{X})$,
then $\mathrm{CKA}(K_{f(\mathbf{X})}, K_{f(\rho_{\mathcal{X}}(g)\mathbf{X})}) = 1$. -/
theorem ckale_cka_eq_one_of_isEquivariantAt
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {ρX : G → 𝒳 → 𝒳} {ρY : G → (𝒴 ≃ₗᵢ[ℝ] 𝒴)} {f : 𝒳 → 𝒴} {g : G}
    {K : 𝒴 → 𝒴 → ℝ} (hKinv : IsOrthogonallyInvariantKernel K)
    {X : Fin n → 𝒳}
    (hX0 : centeredGram (kernelGramMatrix K (f ∘ X)) ≠ 0)
    (heq : IsEquivariantAt ρX (fun h y ↦ ρY h y) f g) :
    cka (kernelGramMatrix K (f ∘ X)) (kernelGramMatrix K (f ∘ ρX g ∘ X)) = 1 := by
  have hgram : kernelGramMatrix K (f ∘ ρX g ∘ X) = kernelGramMatrix K (f ∘ X) := by
    ext i j
    simp only [kernelGramMatrix_apply, Function.comp_apply, heq (X i), heq (X j)]
    exact hKinv (ρY g) (f (X i)) (f (X j))
  rw [hgram]
  exact cka_self hX0

/-- **Necessity of maximal CKA for equivariance under orthogonal transformations**
(Proposition 2, `\ckale`): let $g \in G$, assume $\rho_{\mathcal{Y}}(g)$ is orthogonal
($\mathcal{Y} \simeqₗᵢ[\mathbb{R}] \mathcal{Y}$), and assume $K$ is an orthogonally invariant
kernel with non-degenerate centered Gram matrix on $f(\mathbf{X})$. If
$\mathrm{CKA}(K_{f(\mathbf{X})}, K_{f(\rho_{\mathcal{X}}(g)\mathbf{X})}) < 1$, then $f$ is
not $G$-equivariant at $g$. -/
theorem ckale_not_isEquivariantAt_of_lt_one
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {ρX : G → 𝒳 → 𝒳} {ρY : G → (𝒴 ≃ₗᵢ[ℝ] 𝒴)} {f : 𝒳 → 𝒴} {g : G}
    {K : 𝒴 → 𝒴 → ℝ} (hKinv : IsOrthogonallyInvariantKernel K)
    {X : Fin n → 𝒳}
    (hX0 : centeredGram (kernelGramMatrix K (f ∘ X)) ≠ 0)
    (hlt : cka (kernelGramMatrix K (f ∘ X)) (kernelGramMatrix K (f ∘ ρX g ∘ X)) < 1) :
    ¬ IsEquivariantAt ρX (fun h y ↦ ρY h y) f g := by
  intro heq
  have h1 := ckale_cka_eq_one_of_isEquivariantAt hKinv hX0 heq
  linarith

/-- Specialization of Proposition 2 to the linear kernel
$K_{\mathrm{lin}}(y, y') = \langle y, y' \rangle_{\mathbb{R}}$. -/
theorem ckale_not_isEquivariantAt_of_linear_lt_one
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {ρX : G → 𝒳 → 𝒳} {ρY : G → (𝒴 ≃ₗᵢ[ℝ] 𝒴)} {f : 𝒳 → 𝒴} {g : G}
    {X : Fin n → 𝒳}
    (hX0 : centeredGram (kernelGramMatrix linearKernel (f ∘ X)) ≠ 0)
    (hlt : cka (kernelGramMatrix linearKernel (f ∘ X))
      (kernelGramMatrix linearKernel (f ∘ ρX g ∘ X)) < 1) :
    ¬ IsEquivariantAt ρX (fun h y ↦ ρY h y) f g :=
  ckale_not_isEquivariantAt_of_lt_one isOrthogonallyInvariantKernel_linearKernel hX0 hlt

/-- Specialization of Proposition 2 to the RBF kernel
$K_{\mathrm{RBF},\sigma}(y, y') = \exp(-\|y - y'\|^2 / (2\sigma^2))$. -/
theorem ckale_not_isEquivariantAt_of_rbf_lt_one
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    {ρX : G → 𝒳 → 𝒳} {ρY : G → (𝒴 ≃ₗᵢ[ℝ] 𝒴)} {f : 𝒳 → 𝒴} {g : G} (σ : ℝ)
    {X : Fin n → 𝒳}
    (hX0 : centeredGram (kernelGramMatrix (rbfKernel σ) (f ∘ X)) ≠ 0)
    (hlt : cka (kernelGramMatrix (rbfKernel σ) (f ∘ X))
      (kernelGramMatrix (rbfKernel σ) (f ∘ ρX g ∘ X)) < 1) :
    ¬ IsEquivariantAt ρX (fun h y ↦ ρY h y) f g :=
  ckale_not_isEquivariantAt_of_lt_one (isOrthogonallyInvariantKernel_rbfKernel σ) hX0 hlt

/-- **Orthogonal and positive isotropic scaling invariance of linear CKA** (Section 4.2,
line 514): if $y'_i = \alpha \cdot U(y_i)$ for an orthogonal transformation
$U : \mathcal{Y} \simeqₗᵢ[\mathbb{R}] \mathcal{Y}$ and a positive scalar $\alpha > 0$, and the
centered linear Gram matrix of $y$ is nonzero, then
$\mathrm{CKA}(K_{\mathrm{lin}}(y), K_{\mathrm{lin}}(y')) = 1$. -/
theorem cka_linearKernel_orthogonal_smul
    [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]
    (U : 𝒴 ≃ₗᵢ[ℝ] 𝒴) {α : ℝ} (hα : 0 < α) (y : Fin n → 𝒴)
    (hy0 : centeredGram (kernelGramMatrix linearKernel y) ≠ 0) :
    cka (kernelGramMatrix linearKernel y)
      (kernelGramMatrix linearKernel (fun i ↦ α • U (y i))) = 1 := by
  have hgram : kernelGramMatrix linearKernel (fun i ↦ α • U (y i)) =
      (α ^ 2) • kernelGramMatrix linearKernel y := by
    ext i j
    simp only [kernelGramMatrix_apply, linearKernel, Matrix.smul_apply, smul_eq_mul,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, U.inner_map_map]
    ring
  rw [hgram, cka_smul_right (sq_pos_of_pos hα), cka_self hy0]

end CKALE

end Papers.arxiv_2610_17269
