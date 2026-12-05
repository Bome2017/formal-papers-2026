module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.InertiaBounds
public import Papers.arxiv_2605_14157.TridiagCubics

/-!
# Block-Tridiagonal Eigenvalue Inclusion Bounds (Theorem 6)

R-matrix outer eigenvalue bounds, Theorem 6 (repaired), and a sharp $1 \times 1 \times 1$ witness
for the symmetric block-tridiagonal double saddle-point matrix $\mathcal{T}$ of Susanne Bradley
and Chen Greif (`arXiv:2605.14157v2`, Section 4.3.3; Bradley & Greif 2022, Theorem 2.2), verified
under standard Lean axioms:

1. **R-matrix outer bounds**: quadratic-form comparisons
   (`dotProduct_tridiagMatrix_le_tridiagReducedUpper`,
   `tridiagReducedLower_le_dotProduct_tridiagMatrix`) yielding outer spectral bounds
   $t^- \le \lambda \le s^+_{\max}$
   (`eigenvalues_tridiagMatrix_le_maxEigenvalue_tridiagReducedUpper`,
   `minEigenvalue_tridiagReducedLower_le_eigenvalues_tridiagMatrix`).
2. **Eigenvalue inclusion (Theorem 6, repaired)** and sharp $1 \times 1 \times 1$ witness
   (`tridiagEigenvalueBounds_sharp_fin_one`): every eigenvalue of $\mathcal{T}$ lies in
   $[t^-, (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4(\sigma_1^{\min})^2}) / 2] \cup
   [r^+_{\min}, s^+_{\max}]$.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3.3
  (Theorem 6, lines 1499–1505).
- Repairs Theorem 6's swapped outer endpoints $s^-$ / $t^+_{\max}$
  (`eigenvalues_tridiagMatrix_mem_Icc_union`), assuming nonempty blocks and full row rank of
  $B_1, B_2$; see `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix

/-! ### 1. R-Matrix Quadratic-Form and Outer Eigenvalue Bounds for $\mathcal{T}$ -/

section RMatrixBounds

private lemma dotProduct_tridiagMatrix_vec3 {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) =
      x₁ ⬝ᵥ (A₁ *ᵥ x₁) + 2 * (x₁ ⬝ᵥ (B₁ᵀ *ᵥ x₂)) - x₂ ⬝ᵥ (A₂ *ᵥ x₂) +
        2 * (x₂ ⬝ᵥ (B₂ᵀ *ᵥ x₃)) + x₃ ⬝ᵥ (A₃ *ᵥ x₃) := by
  rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.dotProduct_vec3]
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, dotProduct_add, dotProduct_neg]
  rw [dotProduct_transpose_mulVec_comm B₁ x₁ x₂, dotProduct_transpose_mulVec_comm B₂ x₂ x₃]
  ring

private lemma dotProduct_tridiagReducedUpper_fin_three (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ)
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max *ᵥ u) =
      μ₁max * (u 0) ^ 2 + 2 * σ₁max * u 0 * u 1 - μ₂min * (u 1) ^ 2 +
        2 * σ₂max * u 1 * u 2 + μ₃max * (u 2) ^ 2 := by
  rw [tridiagReducedUpper_def]
  simp [dotProduct, mulVec, Fin.sum_univ_three]
  ring

private lemma dotProduct_tridiagReducedLower_fin_three (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ)
    (u : Fin 3 → ℝ) :
    u ⬝ᵥ (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max *ᵥ u) =
      μ₁min * (u 0) ^ 2 - 2 * σ₁max * u 0 * u 1 - μ₂max * (u 1) ^ 2 -
        2 * σ₂max * u 1 * u 2 + μ₃min * (u 2) ^ 2 := by
  rw [tridiagReducedLower_def]
  simp [dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-- R-matrix upper quadratic-form bound for $\mathcal{T}$ via $R_{\mathcal{T}}^+$. -/
theorem dotProduct_tridiagMatrix_le_tridiagReducedUpper {n₁ n₂ n₃ : Type*} [Fintype n₁]
    [Fintype n₂] [Fintype n₃] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ} {μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x₁ : n₁ → ℝ, x₁ ⬝ᵥ (A₁ *ᵥ x₁) ≤ μ₁max * (x₁ ⬝ᵥ x₁))
    (hA₂ : ∀ x₂ : n₂ → ℝ, μ₂min * (x₂ ⬝ᵥ x₂) ≤ x₂ ⬝ᵥ (A₂ *ᵥ x₂))
    (hA₃ : ∀ x₃ : n₃ → ℝ, x₃ ⬝ᵥ (A₃ *ᵥ x₃) ≤ μ₃max * (x₃ ⬝ᵥ x₃))
    (hσ₁ : 0 ≤ σ₁max)
    (hB₁ : ∀ x₂ : n₂ → ℝ, (B₁ᵀ *ᵥ x₂) ⬝ᵥ (B₁ᵀ *ᵥ x₂) ≤ σ₁max ^ 2 * (x₂ ⬝ᵥ x₂))
    (hσ₂ : 0 ≤ σ₂max)
    (hB₂ : ∀ x₃ : n₃ → ℝ, (B₂ᵀ *ᵥ x₃) ⬝ᵥ (B₂ᵀ *ᵥ x₃) ≤ σ₂max ^ 2 * (x₃ ⬝ᵥ x₃))
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    let u : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
    Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) ≤
      u ⬝ᵥ (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max *ᵥ u) := by
  dsimp only
  set u : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  have hu₀ : u 0 ^ 2 = x₁ ⬝ᵥ x₁ := Real.sq_sqrt (dotProduct_self_nonneg_real x₁)
  have hu₁ : u 1 ^ 2 = x₂ ⬝ᵥ x₂ := Real.sq_sqrt (dotProduct_self_nonneg_real x₂)
  have hu₂ : u 2 ^ 2 = x₃ ⬝ᵥ x₃ := Real.sq_sqrt (dotProduct_self_nonneg_real x₃)
  have hb₁ : x₁ ⬝ᵥ (B₁ᵀ *ᵥ x₂) ≤ σ₁max * u 0 * u 1 :=
    (abs_le.mp (abs_dotProduct_transpose_le hσ₁ hB₁ x₁ x₂)).2
  have hb₂ : x₂ ⬝ᵥ (B₂ᵀ *ᵥ x₃) ≤ σ₂max * u 1 * u 2 :=
    (abs_le.mp (abs_dotProduct_transpose_le hσ₂ hB₂ x₂ x₃)).2
  rw [dotProduct_tridiagMatrix_vec3, dotProduct_tridiagReducedUpper_fin_three]
  have h1 := hA₁ x₁; have h2 := hA₂ x₂; have h3 := hA₃ x₃
  rw [← hu₀] at h1; rw [← hu₁] at h2; rw [← hu₂] at h3
  change _ ≤ μ₁max * u 0 ^ 2 + 2 * σ₁max * u 0 * u 1 - μ₂min * u 1 ^ 2 +
    2 * σ₂max * u 1 * u 2 + μ₃max * u 2 ^ 2
  linarith

/-- R-matrix lower quadratic-form bound for $\mathcal{T}$ via $R_{\mathcal{T}}^-$. -/
theorem tridiagReducedLower_le_dotProduct_tridiagMatrix {n₁ n₂ n₃ : Type*} [Fintype n₁]
    [Fintype n₂] [Fintype n₃] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ} {μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x₁ : n₁ → ℝ, μ₁min * (x₁ ⬝ᵥ x₁) ≤ x₁ ⬝ᵥ (A₁ *ᵥ x₁))
    (hA₂ : ∀ x₂ : n₂ → ℝ, x₂ ⬝ᵥ (A₂ *ᵥ x₂) ≤ μ₂max * (x₂ ⬝ᵥ x₂))
    (hA₃ : ∀ x₃ : n₃ → ℝ, μ₃min * (x₃ ⬝ᵥ x₃) ≤ x₃ ⬝ᵥ (A₃ *ᵥ x₃))
    (hσ₁ : 0 ≤ σ₁max)
    (hB₁ : ∀ x₂ : n₂ → ℝ, (B₁ᵀ *ᵥ x₂) ⬝ᵥ (B₁ᵀ *ᵥ x₂) ≤ σ₁max ^ 2 * (x₂ ⬝ᵥ x₂))
    (hσ₂ : 0 ≤ σ₂max)
    (hB₂ : ∀ x₃ : n₃ → ℝ, (B₂ᵀ *ᵥ x₃) ⬝ᵥ (B₂ᵀ *ᵥ x₃) ≤ σ₂max ^ 2 * (x₃ ⬝ᵥ x₃))
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    let u : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
    u ⬝ᵥ (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max *ᵥ u) ≤
      Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) := by
  dsimp only
  set u : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  have hu₀ : u 0 ^ 2 = x₁ ⬝ᵥ x₁ := Real.sq_sqrt (dotProduct_self_nonneg_real x₁)
  have hu₁ : u 1 ^ 2 = x₂ ⬝ᵥ x₂ := Real.sq_sqrt (dotProduct_self_nonneg_real x₂)
  have hu₂ : u 2 ^ 2 = x₃ ⬝ᵥ x₃ := Real.sq_sqrt (dotProduct_self_nonneg_real x₃)
  have hb₁ : -(σ₁max * u 0 * u 1) ≤ x₁ ⬝ᵥ (B₁ᵀ *ᵥ x₂) :=
    (abs_le.mp (abs_dotProduct_transpose_le hσ₁ hB₁ x₁ x₂)).1
  have hb₂ : -(σ₂max * u 1 * u 2) ≤ x₂ ⬝ᵥ (B₂ᵀ *ᵥ x₃) :=
    (abs_le.mp (abs_dotProduct_transpose_le hσ₂ hB₂ x₂ x₃)).1
  rw [dotProduct_tridiagMatrix_vec3, dotProduct_tridiagReducedLower_fin_three]
  have h1 := hA₁ x₁; have h2 := hA₂ x₂; have h3 := hA₃ x₃
  rw [← hu₀] at h1; rw [← hu₁] at h2; rw [← hu₂] at h3
  change μ₁min * u 0 ^ 2 - 2 * σ₁max * u 0 * u 1 - μ₂max * u 1 ^ 2 -
    2 * σ₂max * u 1 * u 2 + μ₃min * u 2 ^ 2 ≤ _
  linarith

private lemma tridiagMatrix_eigenvalue_quad {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian) (k : (n₁ ⊕ n₂) ⊕ n₃) :
    ∃ (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ),
      let u : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
      u ⬝ᵥ u = 1 ∧
        Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) =
          hT.eigenvalues k := by
  obtain ⟨x₁, x₂, x₃, hnorm, eq₁, eq₂, eq₃⟩ := exists_unit_eigenvector_tridiag hT k
  set lam := hT.eigenvalues k
  refine ⟨x₁, x₂, x₃, ?_, ?_⟩
  · rw [dotProduct, Fin.sum_univ_three]
    simp [Real.mul_self_sqrt (dotProduct_self_nonneg_real _), hnorm]
  · have hmul :
        tridiagMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃ = lam • Matrix.vec3 x₁ x₂ x₃ := by
      rw [tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_smul]
      simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, ← sub_eq_add_neg, eq₁, eq₂, eq₃]
    rw [hmul, dotProduct_smul, Matrix.dotProduct_vec3, hnorm, smul_eq_mul, mul_one]

/-- Every eigenvalue of $\mathcal{T}$ is bounded above by the largest eigenvalue of
$R_{\mathcal{T}}^+$. -/
theorem eigenvalues_tridiagMatrix_le_maxEigenvalue_tridiagReducedUpper
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁ hA₂ hA₃ B₁ B₂)
    (hRTPlus : (tridiagReducedUpper (maxEig hA₁) (minEig hA₂) (maxEig hA₃)
      (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedUpper _ _ _ _ _)
    (k : (n₁ ⊕ n₂) ⊕ n₃) :
    hT.eigenvalues k ≤ hRTPlus.maxEigenvalue := by
  obtain ⟨x₁, x₂, x₃, hu_norm, heig_quad⟩ := tridiagMatrix_eigenvalue_quad hT k
  have hrmat := dotProduct_tridiagMatrix_le_tridiagReducedUpper
    (dotProduct_le_maxEig_mul hA₁) (minEig_mul_dotProduct_le hA₂) (dotProduct_le_maxEig_mul hA₃)
    (maxRowSingularValue_nonneg B₁) (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₁)
    (maxRowSingularValue_nonneg B₂) (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₂)
    x₁ x₂ x₃
  have hray := hRTPlus.dotProduct_le_maxEigenvalue_mul
    ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  rw [hu_norm, mul_one] at hray
  exact le_trans (heig_quad ▸ hrmat) hray

/-- Every eigenvalue of $\mathcal{T}$ is bounded below by the smallest eigenvalue of
$R_{\mathcal{T}}^-$. -/
theorem minEigenvalue_tridiagReducedLower_le_eigenvalues_tridiagMatrix
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁ hA₂ hA₃ B₁ B₂)
    (hRTMinus : (tridiagReducedLower (minEig hA₁) (maxEig hA₂) (minEig hA₃)
      (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedLower _ _ _ _ _)
    (k : (n₁ ⊕ n₂) ⊕ n₃) :
    hRTMinus.minEigenvalue ≤ hT.eigenvalues k := by
  obtain ⟨x₁, x₂, x₃, hu_norm, heig_quad⟩ := tridiagMatrix_eigenvalue_quad hT k
  have hrmat := tridiagReducedLower_le_dotProduct_tridiagMatrix
    (minEig_mul_dotProduct_le hA₁) (dotProduct_le_maxEig_mul hA₂) (minEig_mul_dotProduct_le hA₃)
    (maxRowSingularValue_nonneg B₁) (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₁)
    (maxRowSingularValue_nonneg B₂) (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₂)
    x₁ x₂ x₃
  have hray := hRTMinus.minEigenvalue_mul_dotProduct_le
    ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  rw [hu_norm, mul_one] at hray
  exact le_trans hray (heig_quad ▸ hrmat)

end RMatrixBounds

/-! ### 2. Eigenvalue Inclusion Theorem for $\mathcal{T}$ and Sharpness Witness -/

section Theorem6Bounds

/-- Negative eigenvalue inclusion interval for $\mathcal{T}$
(repaired Bradley & Greif 2022, Theorem 2.2): every negative eigenvalue of $\mathcal{T}$ lies in
$[t^-, (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4(\sigma_1^{\min})^2}) / 2]$. -/
theorem eigenvalues_tridiagMatrix_mem_Icc_of_neg
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂)
    (hRTMinus : (tridiagReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
      (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedLower _ _ _ _ _)
    {k : (n₁ ⊕ n₂) ⊕ n₃} (hneg : hT.eigenvalues k < 0) :
    let μ₁max := maxEig hA₁.isHermitian
    let σ₁min := minRowSingularValue B₁
    hT.eigenvalues k ∈
      Set.Icc hRTMinus.minEigenvalue ((μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * σ₁min ^ 2)) / 2) := by
  dsimp only
  set lam := hT.eigenvalues k
  set μ₁max := maxEig hA₁.isHermitian
  set σ₁min := minRowSingularValue B₁
  have hμ₁max_pos : 0 < μ₁max :=
    lt_of_lt_of_le (minEig_pos_of_posDef hA₁) (minEig_le_maxEig hA₁.isHermitian)
  have hlo := minEigenvalue_tridiagReducedLower_le_eigenvalues_tridiagMatrix B₁ B₂
    hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian hT hRTMinus k
  obtain ⟨x₁, x₂, x₃, hnorm, eq₁, eq₂, eq₃⟩ := exists_unit_eigenvector_tridiag hT k
  have hx₂_pos : 0 < x₂ ⬝ᵥ x₂ := by
    by_contra hx₂0
    have hx₂_eq0 := dotProduct_self_eq_zero.mp
      (le_antisymm (not_lt.mp hx₂0) (dotProduct_self_nonneg_real x₂))
    have hd₁' : x₁ ⬝ᵥ (A₁ *ᵥ x₁) = lam * (x₁ ⬝ᵥ x₁) := by
      have h := congr_arg (x₁ ⬝ᵥ ·) (by simpa [hx₂_eq0] using eq₁ : A₁ *ᵥ x₁ = lam • x₁)
      rwa [dotProduct_smul, smul_eq_mul] at h
    have hd₃' : x₃ ⬝ᵥ (A₃ *ᵥ x₃) = lam * (x₃ ⬝ᵥ x₃) := by
      have h := congr_arg (x₃ ⬝ᵥ ·) (by simpa [hx₂_eq0] using eq₃ : A₃ *ᵥ x₃ = lam • x₃)
      rwa [dotProduct_smul, smul_eq_mul] at h
    have hA₁_x₁ := minEig_mul_dotProduct_le hA₁.isHermitian x₁
    have hA₃_x₃ : 0 ≤ x₃ ⬝ᵥ (A₃ *ᵥ x₃) := by
      simpa [star_trivial] using hA₃.dotProduct_mulVec_nonneg x₃
    have hx₁_0 : x₁ ⬝ᵥ x₁ = 0 := by
      nlinarith [minEig_pos_of_posDef hA₁, dotProduct_self_nonneg_real x₁]
    have hx₃_0 : x₃ ⬝ᵥ x₃ = 0 := by nlinarith [dotProduct_self_nonneg_real x₃]
    linarith [dotProduct_self_eq_zero.mpr hx₂_eq0]
  set H : Matrix n₁ n₁ ℝ := A₁ - lam • 1
  have hH_symm : H.IsSymm := (isHermitian_iff_isSymm.mp hA₁.isHermitian).sub (isSymm_one.smul lam)
  have hH_lo : ∀ u : n₁ → ℝ, 0 ≤ u ⬝ᵥ (H *ᵥ u) := fun u ↦ by
    rw [sub_smul_one_dotProduct]
    nlinarith [minEig_pos_of_posDef hA₁, dotProduct_self_nonneg_real u,
      minEig_mul_dotProduct_le hA₁.isHermitian u]
  have hH_hi : ∀ u : n₁ → ℝ, u ⬝ᵥ (H *ᵥ u) ≤ (μ₁max - lam) * (u ⬝ᵥ u) := fun u ↦ by
    rw [sub_smul_one_dotProduct]; linarith [dotProduct_le_maxEig_mul hA₁.isHermitian u]
  have hHx₁ : H *ᵥ x₁ = -(B₁ᵀ *ᵥ x₂) := by
    simp only [H, sub_mulVec, smul_mulVec, one_mulVec]
    ext i; have hi := congr_fun eq₁ i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have hHx₁_norm : (H *ᵥ x₁) ⬝ᵥ (H *ᵥ x₁) = (B₁ᵀ *ᵥ x₂) ⬝ᵥ (B₁ᵀ *ᵥ x₂) := by
    rw [hHx₁, neg_dotProduct, dotProduct_neg, neg_neg]
  have hx₁Hx₁ : x₁ ⬝ᵥ (H *ᵥ x₁) ≤ (-lam) * (x₂ ⬝ᵥ x₂) := by
    have hd₁ : x₁ ⬝ᵥ (A₁ *ᵥ x₁) + x₂ ⬝ᵥ (B₁ *ᵥ x₁) = lam * (x₁ ⬝ᵥ x₁) := by
      have h := congr_arg (x₁ ⬝ᵥ ·) eq₁
      rwa [dotProduct_add, dotProduct_transpose_mulVec_comm, dotProduct_smul, smul_eq_mul] at h
    have hd₂ : x₂ ⬝ᵥ (B₁ *ᵥ x₁) - x₂ ⬝ᵥ (A₂ *ᵥ x₂) + x₃ ⬝ᵥ (B₂ *ᵥ x₂) = lam * (x₂ ⬝ᵥ x₂) := by
      have h := congr_arg (x₂ ⬝ᵥ ·) eq₂
      rwa [dotProduct_add, dotProduct_sub, dotProduct_transpose_mulVec_comm,
        dotProduct_smul, smul_eq_mul] at h
    have hd₃ : x₃ ⬝ᵥ (B₂ *ᵥ x₂) + x₃ ⬝ᵥ (A₃ *ᵥ x₃) = lam * (x₃ ⬝ᵥ x₃) := by
      have h := congr_arg (x₃ ⬝ᵥ ·) eq₃; rwa [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
    have hA₂_nn : 0 ≤ x₂ ⬝ᵥ (A₂ *ᵥ x₂) := by
      simpa [star_trivial] using hA₂.dotProduct_mulVec_nonneg x₂
    have hA₃_nn : 0 ≤ x₃ ⬝ᵥ (A₃ *ᵥ x₃) := by
      simpa [star_trivial] using hA₃.dotProduct_mulVec_nonneg x₃
    have hlamx₃ : lam * (x₃ ⬝ᵥ x₃) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (dotProduct_self_nonneg_real x₃)
    rw [sub_smul_one_dotProduct]; linarith
  have hineq := hH_symm.dotProduct_mulVec_self_le_of_nonneg hH_lo (by linarith) hH_hi x₁
  have hB₁_lo := sq_minRowSingularValue_mul_dotProduct_le_transpose B₁ x₂
  have hcomb : σ₁min ^ 2 * (x₂ ⬝ᵥ x₂) ≤ (μ₁max - lam) * ((-lam) * (x₂ ⬝ᵥ x₂)) := by
    have hstep := mul_le_mul_of_nonneg_left hx₁Hx₁ (by linarith : 0 ≤ μ₁max - lam); linarith
  have hquad : 0 ≤ lam ^ 2 - μ₁max * lam - σ₁min ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (μ₁max ^ 2 + 4 * σ₁min ^ 2) ≤ μ₁max - 2 * lam :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨hlo, by linarith⟩

/-- Positive eigenvalue inclusion interval for $\mathcal{T}$
(repaired Bradley & Greif 2022, Theorem 2.2): every positive eigenvalue of $\mathcal{T}$ lies in
$[r^+_{\min}, s^+_{\max}]$. -/
theorem eigenvalues_tridiagMatrix_mem_Icc_of_pos
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₂ : B₂.HasFullRowRank)
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂)
    (hRTPlus : (tridiagReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedUpper _ _ _ _ _)
    {k : (n₁ ⊕ n₂) ⊕ n₃} (hpos : 0 < hT.eigenvalues k) :
    let μ₁min := minEig hA₁.isHermitian
    let μ₂max := maxEig hA₂.isHermitian
    let σ₁max := maxRowSingularValue B₁
    let σ₂min := minRowSingularValue B₂
    hT.eigenvalues k ∈ Set.Icc (rPlusMin μ₁min μ₂max σ₁max σ₂min) hRTPlus.maxEigenvalue := by
  dsimp only
  set lam := hT.eigenvalues k
  set μ₁min := minEig hA₁.isHermitian
  set μ₂max := maxEig hA₂.isHermitian
  set σ₁max := maxRowSingularValue B₁
  set σ₂min := minRowSingularValue B₂
  have hμ₁min_pos : 0 < μ₁min := minEig_pos_of_posDef hA₁
  have hσ₂min_pos : 0 < σ₂min := minRowSingularValue_pos_of_hasFullRowRank hB₂
  have hhi := eigenvalues_tridiagMatrix_le_maxEigenvalue_tridiagReducedUpper B₁ B₂
    hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian hT hRTPlus k
  have hlo : rPlusMin μ₁min μ₂max σ₁max σ₂min ≤ lam := by
    by_cases hge : μ₁min ≤ lam
    · exact (rPlusMin_le hμ₁min_pos hσ₂min_pos).trans hge
    · push Not at hge
      obtain ⟨x₁, x₂, x₃, hnorm, eq₁, eq₂, eq₃⟩ := exists_unit_eigenvector_tridiag hT k
      set H : Matrix n₁ n₁ ℝ := A₁ - lam • 1
      have hH_lo : ∀ u : n₁ → ℝ, (μ₁min - lam) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u) := fun u ↦ by
        rw [sub_smul_one_dotProduct]; linarith [minEig_mul_dotProduct_le hA₁.isHermitian u]
      have hH_pd : H.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨(isHermitian_iff_isSymm.mp hA₁.isHermitian).sub (isSymm_one.smul lam),
          fun u hu ↦ ?_⟩
        rw [star_trivial]
        have hu_pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dotProduct_self_nonneg_real u)
          (fun h0 ↦ hu (dotProduct_self_eq_zero.mp h0.symm))
        exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hge) hu_pos) (hH_lo u)
      have hx₁_eq : x₁ = -(H⁻¹ *ᵥ (B₁ᵀ *ᵥ x₂)) := by
        have hHx₁ : H *ᵥ x₁ = -(B₁ᵀ *ᵥ x₂) := by
          simp only [H, sub_mulVec, smul_mulVec, one_mulVec]
          ext i; have hi := congr_fun eq₁ i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
            smul_eq_mul] at hi ⊢
          linarith
        have hmul := congr_arg (H⁻¹ *ᵥ ·) hHx₁
        rwa [mulVec_mulVec, nonsing_inv_mul H ((H.isUnit_iff_isUnit_det).mp hH_pd.isUnit),
          one_mulVec, mulVec_neg] at hmul
      set M : Matrix n₂ n₂ ℝ := A₂ + lam • 1 + B₁ * H⁻¹ * B₁ᵀ
      have hM_symm : M.IsSymm := by
        have hHinv : (H⁻¹)ᵀ = H⁻¹ := by
          rw [transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hH_pd.isHermitian).eq]
        refine ((isHermitian_iff_isSymm.mp hA₂.isHermitian).add (isSymm_one.smul lam)).add ?_
        change (B₁ * H⁻¹ * B₁ᵀ)ᵀ = B₁ * H⁻¹ * B₁ᵀ
        rw [transpose_mul, transpose_mul, transpose_transpose, hHinv, Matrix.mul_assoc]
      have hM_eq : M *ᵥ x₂ = B₂ᵀ *ᵥ x₃ := by
        have hsub : B₁ *ᵥ x₁ = -((B₁ * H⁻¹ * B₁ᵀ) *ᵥ x₂) := by
          rw [hx₁_eq, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
        simp only [M, add_mulVec, smul_mulVec, one_mulVec]
        ext j; have hj := congr_fun eq₂ j; have hs := congr_fun hsub j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
          smul_eq_mul] at hj hs ⊢
        linarith
      have hM_quad : ∀ y : n₂ → ℝ, y ⬝ᵥ (M *ᵥ y) =
          y ⬝ᵥ (A₂ *ᵥ y) + lam * (y ⬝ᵥ y) + (B₁ᵀ *ᵥ y) ⬝ᵥ (H⁻¹ *ᵥ (B₁ᵀ *ᵥ y)) := fun y ↦ by
        simp only [M, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        rw [← dotProduct_transpose_mulVec_comm B₁ (H⁻¹ *ᵥ (B₁ᵀ *ᵥ y)) y,
          dotProduct_comm (H⁻¹ *ᵥ (B₁ᵀ *ᵥ y))]
      have hM_lo : ∀ y : n₂ → ℝ, lam * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := fun y ↦ by
        rw [hM_quad]
        have h1 : 0 ≤ y ⬝ᵥ (A₂ *ᵥ y) := by
          simpa [star_trivial] using hA₂.dotProduct_mulVec_nonneg y
        have h2 : 0 ≤ (B₁ᵀ *ᵥ y) ⬝ᵥ (H⁻¹ *ᵥ (B₁ᵀ *ᵥ y)) := by
          simpa [star_trivial] using hH_pd.inv.posSemidef.dotProduct_mulVec_nonneg (B₁ᵀ *ᵥ y)
        linarith
      have hM_nn : ∀ y : n₂ → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y) := fun y ↦
        (mul_nonneg hpos.le (dotProduct_self_nonneg_real y)).trans (hM_lo y)
      set cM : ℝ := μ₂max + lam + σ₁max ^ 2 / (μ₁min - lam)
      have hcM_nn : 0 ≤ cM := by
        have hμ₂ := (minEig_nonneg_of_posSemidef hA₂).trans (minEig_le_maxEig hA₂.isHermitian)
        have hdiv := div_nonneg (sq_nonneg σ₁max) (sub_pos.mpr hge).le
        linarith
      have hM_hi : ∀ y : n₂ → ℝ, y ⬝ᵥ (M *ᵥ y) ≤ cM * (y ⬝ᵥ y) := fun y ↦ by
        rw [hM_quad]
        have h1 := dotProduct_le_maxEig_mul hA₂.isHermitian y
        have h2 := posDef_inv_dotProduct_le hH_pd (sub_pos.mpr hge) hH_lo (B₁ᵀ *ᵥ y)
        have h3 := dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₁ y
        have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr (sub_pos.mpr hge)).le
        have hdiv : (μ₁min - lam)⁻¹ * (σ₁max ^ 2 * (y ⬝ᵥ y)) =
            (σ₁max ^ 2 / (μ₁min - lam)) * (y ⬝ᵥ y) := by ring
        linarith
      have hx₃_pos : 0 < x₃ ⬝ᵥ x₃ := by
        by_contra hx₃0
        have hx₃_eq0 := dotProduct_self_eq_zero.mp
          (le_antisymm (not_lt.mp hx₃0) (dotProduct_self_nonneg_real x₃))
        have hMx₂ : M *ᵥ x₂ = 0 := by rw [hM_eq, hx₃_eq0, mulVec_zero]
        have hx₂_0 : x₂ ⬝ᵥ x₂ = 0 := by
          have hlo2 := hM_lo x₂; rw [hMx₂, dotProduct_zero] at hlo2
          exact le_antisymm (nonpos_of_mul_nonpos_right hlo2 hpos)
            (dotProduct_self_nonneg_real x₂)
        have hx₁_eq0 : x₁ = 0 := by
          rw [hx₁_eq, dotProduct_self_eq_zero.mp hx₂_0, mulVec_zero, mulVec_zero, neg_zero]
        linarith [dotProduct_self_eq_zero.mpr hx₁_eq0, dotProduct_self_eq_zero.mpr hx₃_eq0]
      have hx₂Mx₂ : x₂ ⬝ᵥ (M *ᵥ x₂) ≤ lam * (x₃ ⬝ᵥ x₃) := by
        rw [hM_eq, dotProduct_transpose_mulVec_comm]
        have h3 := congr_arg (x₃ ⬝ᵥ ·) eq₃
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h3
        have hA₃_nn : 0 ≤ x₃ ⬝ᵥ (A₃ *ᵥ x₃) := by
          simpa [star_trivial] using hA₃.dotProduct_mulVec_nonneg x₃
        linarith
      have hineq := hM_symm.dotProduct_mulVec_self_le_of_nonneg hM_nn hcM_nn hM_hi x₂
      have hB₂_lo := sq_minRowSingularValue_mul_dotProduct_le_transpose B₂ x₃
      have hcomb : σ₂min ^ 2 * (x₃ ⬝ᵥ x₃) ≤ cM * (lam * (x₃ ⬝ᵥ x₃)) := by
        have h1 : (M *ᵥ x₂) ⬝ᵥ (M *ᵥ x₂) = (B₂ᵀ *ᵥ x₃) ⬝ᵥ (B₂ᵀ *ᵥ x₃) := by rw [hM_eq]
        have h2 := mul_le_mul_of_nonneg_left hx₂Mx₂ hcM_nn
        linarith
      have hdiv_le : σ₂min ^ 2 ≤ cM * lam := by nlinarith
      have hr_nonpos : (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval lam ≤ 0 := by
        rw [eval_tridiagInteriorCubic_eq]
        have hml : 0 < μ₁min - lam := sub_pos.mpr hge
        have hmul := mul_le_mul_of_nonneg_right hdiv_le hml.le
        have hcancel : cM * lam * (μ₁min - lam) =
            (μ₂max + lam) * (μ₁min - lam) * lam + σ₁max ^ 2 * lam := by
          dsimp [cM]; field_simp [hml.ne']
        nlinarith
      exact rPlusMin_le_of_eval_nonpos hμ₁min_pos hσ₂min_pos hpos hr_nonpos
  exact ⟨hlo, hhi⟩

/-- **Theorem 6 (Bradley & Greif 2022, Theorem 2.2, repaired)**: under nonempty blocks,
$A_1 \succ 0$, $A_2, A_3 \succeq 0$, and full row rank of $B_1$ and $B_2$, every eigenvalue of
$\mathcal{T}$ is nonzero and lies in
$[t^-, (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4(\sigma_1^{\min})^2}) / 2] \cup
[r^+_{\min}, s^+_{\max}]$. -/
theorem eigenvalues_tridiagMatrix_mem_Icc_union
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂)
    (hRTPlus : (tridiagReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedUpper _ _ _ _ _)
    (hRTMinus : (tridiagReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
      (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isHermitian_tridiagReducedLower _ _ _ _ _)
    (k : (n₁ ⊕ n₂) ⊕ n₃) :
    let μ₁min := minEig hA₁.isHermitian
    let μ₁max := maxEig hA₁.isHermitian
    let μ₂max := maxEig hA₂.isHermitian
    let σ₁min := minRowSingularValue B₁
    let σ₁max := maxRowSingularValue B₁
    let σ₂min := minRowSingularValue B₂
    let tMinus := hRTMinus.minEigenvalue
    let sPlusMax := hRTPlus.maxEigenvalue
    hT.eigenvalues k ∈
      Set.Icc tMinus ((μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * σ₁min ^ 2)) / 2) ∪
        Set.Icc (rPlusMin μ₁min μ₂max σ₁max σ₂min) sPlusMax := by
  dsimp only
  have hne : hT.eigenvalues k ≠ 0 :=
    eigenvalues_ne_zero_of_isUnit
      (isUnit_tridiagMatrix_of_hasFullRowRank hA₁ hA₂ hA₃ hB₁ hB₂) hT k
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inl (eigenvalues_tridiagMatrix_mem_Icc_of_neg hA₁ hA₂ hA₃ hT hRTMinus hneg)
  · exact Or.inr (eigenvalues_tridiagMatrix_mem_Icc_of_pos hA₁ hA₂ hA₃ hB₂ hT hRTPlus hpos)

/-- Non-vacuity and sharpness witness on `Fin 1 × Fin 1 × Fin 1`: for $A_1 = [1]$, $A_2 = [0]$,
$A_3 = [0]$, $B_1 = [1]$, $B_2 = [1]$, all hypotheses of `eigenvalues_tridiagMatrix_mem_Icc_union`
hold, all three cubics coincide with $\lambda^3 - \lambda^2 - 2\lambda + 1$, and $\mathcal{T}$
attains the endpoints $t^-$, $r^+_{\min}$, and $s^+_{\max}$. -/
theorem tridiagEigenvalueBounds_sharp_fin_one :
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∃ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
      (hT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian)
      (hRTPlus : (tridiagReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
        (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian)
      (hRTMinus : (tridiagReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian),
      B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      (∃ k₁, hT.eigenvalues k₁ = hRTMinus.minEigenvalue) ∧
      (∃ k₂, hT.eigenvalues k₂ = rPlusMin (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (maxRowSingularValue B₁) (minRowSingularValue B₂)) ∧
      (∃ k₃, hT.eigenvalues k₃ = hRTPlus.maxEigenvalue) := by
  dsimp only
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 0; let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA₁ : A₁.PosDef := Matrix.PosDef.one
  have hA₂ : A₂.PosSemidef := Matrix.PosSemidef.zero
  have hA₃ : A₃.PosSemidef := Matrix.PosSemidef.zero
  have hB₁ : B₁.HasFullRowRank := by
    rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy; simpa [B₁] using hy
  have hB₂ : B₂.HasFullRowRank := by
    rw [hasFullRowRank_iff_transpose_mulVec_zero]; intro y hy; simpa [B₂] using hy
  have hμ₁min : minEig hA₁.isHermitian = 1 :=
    (minEig_eq_minEigenvalue _).trans IsHermitian.minEigenvalue_one
  have hμ₁max : maxEig hA₁.isHermitian = 1 :=
    (maxEig_eq_maxEigenvalue _).trans IsHermitian.maxEigenvalue_one
  have hμ₂min : minEig hA₂.isHermitian = 0 :=
    (minEig_eq_minEigenvalue _).trans IsHermitian.minEigenvalue_zero
  have hμ₂max : maxEig hA₂.isHermitian = 0 :=
    (maxEig_eq_maxEigenvalue _).trans IsHermitian.maxEigenvalue_zero
  have hμ₃min : minEig hA₃.isHermitian = 0 :=
    (minEig_eq_minEigenvalue _).trans IsHermitian.minEigenvalue_zero
  have hμ₃max : maxEig hA₃.isHermitian = 0 :=
    (maxEig_eq_maxEigenvalue _).trans IsHermitian.maxEigenvalue_zero
  have hσ₁max : maxRowSingularValue B₁ = 1 := by
    rw [maxRowSingularValue_def, maxEig_eq_maxEigenvalue]
    have h1 : (B₁ᵀ)ᵀ * B₁ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [B₁]
    simp only [h1, IsHermitian.maxEigenvalue_one, Real.sqrt_one]
  have hσ₂min : minRowSingularValue B₂ = 1 := by
    rw [minRowSingularValue_def, minEig_eq_minEigenvalue]
    have h1 : (B₂ᵀ)ᵀ * B₂ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [B₂]
    simp only [h1, IsHermitian.minEigenvalue_one, Real.sqrt_one]
  have hσ₂max : maxRowSingularValue B₂ = 1 := by
    rw [maxRowSingularValue_def, maxEig_eq_maxEigenvalue]
    have h1 : (B₂ᵀ)ᵀ * B₂ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [B₂]
    simp only [h1, IsHermitian.maxEigenvalue_one, Real.sqrt_one]
  have hT := isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂
  have hRTPlus := isHermitian_tridiagReducedUpper (maxEig hA₁.isHermitian)
    (minEig hA₂.isHermitian) (maxEig hA₃.isHermitian)
    (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  have hRTMinus := isHermitian_tridiagReducedLower (minEig hA₁.isHermitian)
    (maxEig hA₂.isHermitian) (minEig hA₃.isHermitian)
    (maxRowSingularValue B₁) (maxRowSingularValue B₂)
  let e : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 :=
    { toFun := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 2)
      invFun := ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inr 0]
      left_inv := fun r ↦ by
        rcases r with (i | j) | k
        · fin_cases i; rfl
        · fin_cases j; rfl
        · fin_cases k; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hreidx : Matrix.reindex e e (tridiagMatrix A₁ A₂ A₃ B₁ B₂) =
      tridiagReducedUpper 1 0 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e, tridiagMatrix_def, tridiagReducedUpper_def, A₁, A₂, A₃, B₁, B₂]
  have hcharT : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).charpoly = tridiagUpperCubic 1 0 0 1 1 := by
    rw [← Matrix.charpoly_reindex e, hreidx, charpoly_tridiagReducedUpper]
  have hrootsT : Multiset.map hT.eigenvalues Finset.univ.val =
      (tridiagUpperCubic 1 0 0 1 1).roots := by
    rw [← hcharT]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using
      hT.roots_charpoly_eq_eigenvalues.symm
  have hcubic_eq : tridiagUpperCubic 1 0 0 1 1 = tridiagInteriorCubic 1 0 1 1 := by
    apply Polynomial.funext; intro x
    rw [eval_tridiagUpperCubic_eq, eval_tridiagInteriorCubic_eq]; ring
  have hmem_T : ∀ lam : ℝ, lam ∈ (tridiagUpperCubic 1 0 0 1 1).roots →
      ∃ k, hT.eigenvalues k = lam := fun lam hmem ↦ by
    rw [← hrootsT, Multiset.mem_map] at hmem; obtain ⟨k, _, hk⟩ := hmem; exact ⟨k, hk⟩
  refine ⟨hA₁, hA₂, hA₃, hT, hRTPlus, hRTMinus, hB₁, hB₂, ?_, ?_, ?_⟩
  · have ⟨ht_eval, _⟩ := eval_tridiagLowerCubic_minEigenvalue (by norm_num : (0 : ℝ) < 1)
      (le_refl 0) (le_refl 0) (by norm_num) (by norm_num)
      (isHermitian_tridiagReducedLower 1 0 0 1 1)
    have hmin_eq : hRTMinus.minEigenvalue =
        (isHermitian_tridiagReducedLower 1 0 0 1 1).minEigenvalue := by
      congr 1; simp [hμ₁min, hμ₂max, hμ₃min, hσ₁max, hσ₂max]
    exact hmem_T _ (by
      rw [← tridiagLowerCubic_eq_tridiagUpperCubic,
        Polynomial.mem_roots (tridiagLowerCubic_eq_tridiagUpperCubic 1 0 0 1 1 ▸
          (tridiagUpperCubic_monic 1 0 0 1 1).ne_zero), hmin_eq]
      exact ht_eval)
  · have hmem : rPlusMin (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
        (maxRowSingularValue B₁) (minRowSingularValue B₂) ∈
        (tridiagUpperCubic 1 0 0 1 1).roots := by
      rw [hμ₁min, hμ₂max, hσ₁max, hσ₂min, hcubic_eq,
        Polynomial.mem_roots (tridiagInteriorCubic_monic 1 0 1 1).ne_zero]
      exact eval_tridiagInteriorCubic_rPlusMin (by norm_num) (by norm_num)
    exact hmem_T _ hmem
  · have ⟨hs_eval, _⟩ := eval_tridiagUpperCubic_maxEigenvalue (by norm_num : (0 : ℝ) < 1)
      (le_refl 0) (le_refl 0) (by norm_num) (by norm_num)
      (isHermitian_tridiagReducedUpper 1 0 0 1 1)
    have hmax_eq : hRTPlus.maxEigenvalue =
        (isHermitian_tridiagReducedUpper 1 0 0 1 1).maxEigenvalue := by
      congr 1; simp [hμ₁max, hμ₂min, hμ₃max, hσ₁max, hσ₂max]
    exact hmem_T _ (by
      rw [Polynomial.mem_roots (tridiagUpperCubic_monic 1 0 0 1 1).ne_zero, hmax_eq]
      exact hs_eval)

end Theorem6Bounds

end Papers.arxiv_2605_14157
