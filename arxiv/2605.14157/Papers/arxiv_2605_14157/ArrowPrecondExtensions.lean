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

public import Papers.arxiv_2605_14157.ArrowDiagPreconditioning
public import Papers.arxiv_2605_14157.ArrowPrincipalAngle

import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Extensions of Block-Arrow Block-Diagonal Preconditioning (Theorems 8 and 9)

Formalization of Section 5.1.1 (Theorem 8, part 3, and Theorem 9) of Susanne Bradley and Chen
Greif (`arXiv:2605.14157v2`), verified under standard Lean axioms:

1. **Exact Schur block-diagonal preconditioner $\mathcal{P}_{D,2}^a$ (Theorem 8, part 3)**:
   split-preconditioned congruence/similarity to an unregularized block-arrow matrix with leading
   block $I_{n_1}$ (`arrowDiagPrecond₂_splitPrecond_eq_unregArrowMatrix`), lower bound $1 \le \mu$
   for positive real eigenvalues (`one_le_eigenvalue_arrowDiagPrecond₂_of_isUnit_pos`,
   `one_le_eigenvalue_arrowDiagPrecond₂_of_pos`) and complex spectrum
   (`spectrum_complex_arrowDiagPrecond₂_pos_ge_one`), and the complete Theorem 8 summary
   (`theorem8_arrowDiagPrecond₂_complete`).
2. **Regularized block-diagonal preconditioner $\mathcal{P}_{D,3}^a$ (Theorem 9,
   `\label{thm:prec_eig_new}`)**: positive definiteness (`posDef_arrowBarSchur₂`,
   `posDef_arrowDiagPrecond₃`), normalized coupling blocks and principal-angle parameter
   $\beta = (1 - \cos(\phi_{\min})) \min(\beta_1^{\min}, \beta_2^{\min})$ (`arrowPrecond₃B₁`,
   `arrowPrecond₃B₂`, `arrowPrecond₃Beta₁`, `arrowPrecond₃Beta₂`, `arrowPrecond₃PhiMin`,
   `arrowPrecond₃Beta`, with $0 < \beta$ under disjoint row spaces in `arrowPrecond₃Beta_pos`),
   spectral enclosure in $[-1, (1 - \sqrt{1 + 4\beta^2})/2] \cup [1, 2)$ over $\mathbb{R}$ and
   $\mathbb{C}$ under Definition 2 nonsingularity of $\mathcal{A}$
   (`eigenvalue_arrowDiagPrecond₃_inv_mul_arrowMatrix_mem`,
   `spectrum_complex_arrowDiagPrecond₃_inv_mul_arrowMatrix`), exact multiplicity
   $n_1 - (n_2 + n_3)$ of $\lambda = 1$ under disjoint row spaces
   (`finrank_eigenspace_arrowDiagPrecond₃_one`, `hasEigenvalue_arrowDiagPrecond₃_one`), and a
   joint non-degenerate witness on `(Fin 3 ⊕ Fin 1) ⊕ Fin 1` (`thm9_nondegenerate_witness`).

## Main definitions

- `arrowPrecond₃B₁` (`arrowPrecond₃B₁_def`), `arrowPrecond₃B₂` (`arrowPrecond₃B₂_def`),
  `arrowPrecond₃Beta₁` (`arrowPrecond₃Beta₁_def`), `arrowPrecond₃Beta₂` (`arrowPrecond₃Beta₂_def`),
  `arrowPrecond₃PhiMin` (`arrowPrecond₃PhiMin_def`), `arrowPrecond₃Beta` (`arrowPrecond₃Beta_def`).

## Main results

- `arrowDiagPrecond₂_splitPrecond_eq_unregArrowMatrix`,
  `one_le_eigenvalue_arrowDiagPrecond₂_of_isUnit_pos`,
  `one_le_eigenvalue_arrowDiagPrecond₂_of_pos`,
  `spectrum_complex_arrowDiagPrecond₂_pos_ge_one`, `theorem8_arrowDiagPrecond₂_complete`.
- `posDef_arrowBarSchur₂`, `posDef_arrowDiagPrecond₃`, `arrowPrecond₃Beta_eq`,
  `arrowPrecond₃Beta_pos`, `eigenvalue_arrowDiagPrecond₃_inv_mul_arrowMatrix_mem`,
  `spectrum_complex_arrowDiagPrecond₃_inv_mul_arrowMatrix`,
  `finrank_eigenspace_arrowDiagPrecond₃_one`, `hasEigenvalue_arrowDiagPrecond₃_one`,
  `thm9_nondegenerate_witness`.

## References

- Susanne Bradley and Chen Greif, *Classification of Double Saddle-Point Systems*,
  `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.1.1:
  Theorem 8 (`\label{thm:pd2a0}`, lines 1572–1626) and Theorem 9 (`\label{thm:prec_eig_new}`,
  lines 1640–1745).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. Section 5.1.1 Theorem 8 (Part 3): Positive Eigenvalues of
$(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ -/

section Theorem8Part3

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

private lemma posDef_arrowDiagPrecond₂_of_isUnit (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank)
    (hM : IsUnit (unregArrowMatrix A₁ B₁ B₂)) : (arrowDiagPrecond₂ A₁ B₁ B₂).PosDef := by
  have hS₂ := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero PosSemidef.zero
    hB₁).mpr (unregArrowMatrix_def A₁ B₁ B₂ ▸ hM)
  rw [arrowDiagPrecond₂_def]
  exact posDef_blockDiag₃ hA₁ (posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁) hS₂

/-- **Split-preconditioned similarity for $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ (Theorem 8,
part 3)**: conjugating $\mathcal{A}_0$ by $\mathrm{diag}(A_1^{-1/2}, S_{a,1}^{-1/2},
S_{a,2}^{-1/2})$ yields an unregularized Hermitian block-arrow matrix with leading block $I_{n_1}$
that is similar to $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$. -/
theorem arrowDiagPrecond₂_splitPrecond_eq_unregArrowMatrix
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (unregArrowMatrix A₁ B₁ B₂)) :
    let hS₁ := posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁
    let hS₂ := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero PosSemidef.zero
      hB₁).mpr (unregArrowMatrix_def A₁ B₁ B₂ ▸ hM)
    let R := blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt
    let S := blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt (arrowSchur₁ A₁ 0 B₁))
      (CFC.sqrt (arrowSchur₂ A₁ 0 0 B₁ B₂))
    let N := unregArrowMatrix (1 : Matrix n₁ n₁ ℝ) (hS₁.invSqrt * B₁ * hA₁.invSqrt)
      (hS₂.invSqrt * B₂ * hA₁.invSqrt)
    R * unregArrowMatrix A₁ B₁ B₂ * R = N ∧
      S * ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) = N * S ∧
      IsUnit S ∧ N.IsHermitian := by
  dsimp only
  set S₁ := arrowSchur₁ A₁ 0 B₁
  set S₂ := arrowSchur₂ A₁ 0 0 B₁ B₂
  have hS₁ : S₁.PosDef := posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁
  have hS₂ : S₂.PosDef := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero
    PosSemidef.zero hB₁).mpr (unregArrowMatrix_def A₁ B₁ B₂ ▸ hM)
  let R := blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt
  let S := blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt S₁) (CFC.sqrt S₂)
  let N := unregArrowMatrix (1 : Matrix n₁ n₁ ℝ) (hS₁.invSqrt * B₁ * hA₁.invSqrt)
    (hS₂.invSqrt * B₂ * hA₁.invSqrt)
  have hSR : S * R = 1 := by
    rw [show S = blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt S₁) (CFC.sqrt S₂) from rfl,
      show R = blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt from rfl, blockDiag₃_mul,
      hA₁.sqrt_mul_invSqrt, hS₁.sqrt_mul_invSqrt, hS₂.sqrt_mul_invSqrt, blockDiag₃_one]
  have hRS : R * S = 1 := mul_eq_one_comm.mpr hSR
  have hRR : R * R = (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ := by
    let _ : Invertible A₁ := hA₁.isUnit.invertible
    let _ : Invertible S₁ := hS₁.isUnit.invertible
    let _ : Invertible S₂ := hS₂.isUnit.invertible
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc arrowDiagPrecond₂ A₁ B₁ B₂ * (R * R)
        = blockDiag₃ (A₁ * (hA₁.invSqrt * hA₁.invSqrt))
            (S₁ * (hS₁.invSqrt * hS₁.invSqrt)) (S₂ * (hS₂.invSqrt * hS₂.invSqrt)) := by
          rw [arrowDiagPrecond₂_def,
            show R = blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt from rfl,
            blockDiag₃_mul, blockDiag₃_mul]
      _ = 1 := by
          rw [hA₁.invSqrt_mul_invSqrt, hS₁.invSqrt_mul_invSqrt, hS₂.invSqrt_mul_invSqrt,
            mul_inv_of_invertible, mul_inv_of_invertible, mul_inv_of_invertible, blockDiag₃_one]
  have hB1t : (hS₁.invSqrt * B₁ * hA₁.invSqrt)ᵀ = hA₁.invSqrt * B₁ᵀ * hS₁.invSqrt := by
    rw [transpose_mul, transpose_mul, hA₁.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq,
      ← Matrix.mul_assoc]
  have hB2t : (hS₂.invSqrt * B₂ * hA₁.invSqrt)ᵀ = hA₁.invSqrt * B₂ᵀ * hS₂.invSqrt := by
    rw [transpose_mul, transpose_mul, hA₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq,
      ← Matrix.mul_assoc]
  have hRAR : R * unregArrowMatrix A₁ B₁ B₂ * R = N := by
    dsimp only [R, N]
    rw [unregArrowMatrix_def, unregArrowMatrix_def, arrowMatrix_def, arrowMatrix_def,
      blockDiag₃_def]
    simp only [Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      neg_zero]
    rw [Matrix.fromBlocks3_ext_iff]
    exact ⟨hA₁.invSqrt_mul_self_mul_invSqrt, hB1t.symm, hB2t.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hconj : S * ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) = N * S := by
    calc S * ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂)
        = S * ((R * R) * unregArrowMatrix A₁ B₁ B₂) := by rw [← hRR]
      _ = (S * R) * (R * unregArrowMatrix A₁ B₁ B₂ * 1) := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = N * S := by rw [← hRS, hSR, Matrix.one_mul, ← Matrix.mul_assoc, hRAR]
  have hNherm : N.IsHermitian := by
    rw [show N = unregArrowMatrix (1 : Matrix n₁ n₁ ℝ) (hS₁.invSqrt * B₁ * hA₁.invSqrt)
      (hS₂.invSqrt * B₂ * hA₁.invSqrt) from rfl, unregArrowMatrix_def]
    exact isHermitian_arrowMatrix isHermitian_one isHermitian_zero isHermitian_zero _ _
  exact ⟨hRAR, hconj, isUnit_iff_exists_inv.mpr ⟨R, hSR⟩, hNherm⟩

/-- **Theorem 8 (part 3, nonsingular form)**: every positive real eigenvalue $\mu > 0$ of
$(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ satisfies $1 \le \mu$. -/
theorem one_le_eigenvalue_arrowDiagPrecond₂_of_isUnit_pos
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (unregArrowMatrix A₁ B₁ B₂))
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0) (hμ : 0 < μ)
    (heig : ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v) :
    1 ≤ μ := by
  let P := arrowDiagPrecond₂ A₁ B₁ B₂
  have hS₁ : (arrowSchur₁ A₁ 0 B₁).PosDef := posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁
  have hS₂ : (arrowSchur₂ A₁ 0 0 B₁ B₂).PosDef :=
    (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero PosSemidef.zero hB₁).mpr
      (unregArrowMatrix_def A₁ B₁ B₂ ▸ hM)
  let _ : Invertible P := (posDef_arrowDiagPrecond₂_of_isUnit hA₁ hB₁ hM).isUnit.invertible
  have hAv : unregArrowMatrix A₁ B₁ B₂ *ᵥ v = μ • (P *ᵥ v) := by
    calc unregArrowMatrix A₁ B₁ B₂ *ᵥ v = (P * (P⁻¹ * unregArrowMatrix A₁ B₁ B₂)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P *ᵥ ((P⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = μ • (P *ᵥ v) := by rw [heig, mulVec_smul]
  rw [eq_vec3 v] at hAv
  simp only [P, unregArrowMatrix_def, arrowMatrix_def, arrowDiagPrecond₂_def, blockDiag₃_def,
    Matrix.fromBlocks3_mulVec_vec3, neg_zero, zero_mulVec, add_zero, zero_add, Matrix.vec3_smul,
    Matrix.vec3_ext_iff] at hAv
  rcases hAv with ⟨h1, h2, h3⟩
  set x : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set y : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set z : n₃ → ℝ := v ∘ Sum.inr
  have hx : x ≠ 0 := fun hx0 ↦ hv <| by
    have hy_mul : arrowSchur₁ A₁ 0 B₁ *ᵥ y = 0 := by
      have h2' : μ • (arrowSchur₁ A₁ 0 B₁ *ᵥ y) = 0 := by rw [← h2, hx0, mulVec_zero]
      exact (smul_eq_zero.mp h2').resolve_left hμ.ne'
    have hz_mul : arrowSchur₂ A₁ 0 0 B₁ B₂ *ᵥ z = 0 := by
      have h3' : μ • (arrowSchur₂ A₁ 0 0 B₁ B₂ *ᵥ z) = 0 := by rw [← h3, hx0, mulVec_zero]
      exact (smul_eq_zero.mp h3').resolve_left hμ.ne'
    have hy0 : y = 0 := mulVec_injective_of_isUnit hS₁.isUnit (hy_mul.trans (mulVec_zero _).symm)
    have hz0 : z = 0 := mulVec_injective_of_isUnit hS₂.isUnit (hz_mul.trans (mulVec_zero _).symm)
    rw [eq_vec3 v]; change Matrix.vec3 x y z = 0; rw [hx0, hy0, hz0, Matrix.vec3_zero]
  have hxA : 0 < x ⬝ᵥ (A₁ *ᵥ x) := by
    have h := hA₁.dotProduct_mulVec_pos hx; simpa only [star_trivial] using h
  have hyS₁ : 0 ≤ y ⬝ᵥ (arrowSchur₁ A₁ 0 B₁ *ᵥ y) := by
    have h := hS₁.posSemidef.dotProduct_mulVec_nonneg y; simpa only [star_trivial] using h
  have hzS₂ : 0 ≤ z ⬝ᵥ (arrowSchur₂ A₁ 0 0 B₁ B₂ *ᵥ z) := by
    have h := hS₂.posSemidef.dotProduct_mulVec_nonneg z; simpa only [star_trivial] using h
  have hxy : x ⬝ᵥ (B₁ᵀ *ᵥ y) = μ * (y ⬝ᵥ (arrowSchur₁ A₁ 0 B₁ *ᵥ y)) := by
    rw [dotProduct_transpose_mulVec_comm B₁ x y, h2, dotProduct_smul, smul_eq_mul]
  have hxz : x ⬝ᵥ (B₂ᵀ *ᵥ z) = μ * (z ⬝ᵥ (arrowSchur₂ A₁ 0 0 B₁ B₂ *ᵥ z)) := by
    rw [dotProduct_transpose_mulVec_comm B₂ x z, h3, dotProduct_smul, smul_eq_mul]
  have hdot := congr_arg (x ⬝ᵥ ·) h1
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hxy, hxz] at hdot
  have hle : x ⬝ᵥ (A₁ *ᵥ x) ≤ μ * (x ⬝ᵥ (A₁ *ᵥ x)) := by
    nlinarith [mul_nonneg hμ.le hyS₁, mul_nonneg hμ.le hzS₂]
  nlinarith

/-- **Theorem 8 (part 3)**: under $A_1 \succ 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, every positive real eigenvalue $\mu > 0$
of $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$ satisfies $1 \le \mu$. -/
theorem one_le_eigenvalue_arrowDiagPrecond₂_of_pos
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0) (hμ : 0 < μ)
    (heig : ((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂) *ᵥ v = μ • v) :
    1 ≤ μ :=
  one_le_eigenvalue_arrowDiagPrecond₂_of_isUnit_pos hA₁ hB₁
    (by rw [unregArrowMatrix_def]
        exact isUnit_arrowMatrix_of_posDef₃_or_disjoint_range hA₁ PosSemidef.zero PosSemidef.zero
          hB₁ hB₂ (Or.inr hdisj))
    hv hμ heig

/-- **Complex spectrum lower bound for positive eigenvalues of $(\mathcal{P}_{D,2}^a)^{-1}
\mathcal{A}_0$ (Theorem 8, part 3)**: every complex eigenvalue with positive real part is real and
at least `1`. -/
theorem spectrum_complex_arrowDiagPrecond₂_pos_ge_one
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂).map Complex.ofReal))
    (hzre : 0 < z.re) : ∃ μ : ℝ, z = (μ : ℂ) ∧ 1 ≤ μ := by
  have hP := posDef_arrowDiagPrecond₂ hA₁ hB₁ hB₂ hdisj
  have hA₀s : (unregArrowMatrix A₁ B₁ B₂).IsSymm := by
    rw [unregArrowMatrix_def]
    exact isSymm_arrowMatrix hA₁.1.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hA₀s
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  rw [Complex.ofReal_re] at hzre
  exact ⟨μ, rfl, one_le_eigenvalue_arrowDiagPrecond₂_of_pos hA₁ hB₁ hB₂ hdisj hv hzre heig⟩

/-- **Complete Theorem 8 (`\label{thm:pd2a0}`)**: combines the exact multiplicity of $\lambda = 1$,
the golden-ratio multiplicity lower bounds $n_2 - n_3$, and the lower bound $1 \le \mu$ on all
positive real and complex eigenvalues of $(\mathcal{P}_{D,2}^a)^{-1} \mathcal{A}_0$. -/
theorem theorem8_arrowDiagPrecond₂_complete
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hcard : Fintype.card n₃ ≤ Fintype.card n₂) :
    let K := (arrowDiagPrecond₂ A₁ B₁ B₂)⁻¹ * unregArrowMatrix A₁ B₁ B₂
    (Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) ∧
      K.charpoly.rootMultiplicity 1 =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃)) ∧
    ((Fintype.card n₂ - Fintype.card n₃ ≤
        Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 - Real.sqrt 5) / 2)) ∧
      Fintype.card n₂ - Fintype.card n₃ ≤
        K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2)) ∧
    (Fintype.card n₂ - Fintype.card n₃ ≤
        Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 + Real.sqrt 5) / 2)) ∧
      Fintype.card n₂ - Fintype.card n₃ ≤
        K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2))) ∧
    (∀ {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ}, v ≠ 0 → 0 < μ → K *ᵥ v = μ • v → 1 ≤ μ) ∧
    (∀ {z : ℂ}, z ∈ spectrum ℂ (K.map Complex.ofReal) → 0 < z.re →
      ∃ μ : ℝ, z = (μ : ℂ) ∧ 1 ≤ μ) :=
  ⟨finrank_eigenspace_arrowDiagPrecond₂_one hA₁ hB₁ hB₂ hdisj,
    card_le_finrank_eigenspace_arrowDiagPrecond₂_golden hA₁ hB₁ hB₂ hdisj hcard,
    fun hv hμ heig ↦ one_le_eigenvalue_arrowDiagPrecond₂_of_pos hA₁ hB₁ hB₂ hdisj hv hμ heig,
    fun hz hzre ↦ spectrum_complex_arrowDiagPrecond₂_pos_ge_one hA₁ hB₁ hB₂ hdisj hz hzre⟩

end Theorem8Part3

/-! ### 2. Section 5.1.1 Theorem 9: Spectral Bounds for
$(\mathcal{P}_{D,3}^a)^{-1} \mathcal{A}$ -/

section Theorem9Defs

/-- Positive definiteness of $\bar{S}_{a,2} = A_3 + B_2 A_1^{-1} B_2^T$ when $A_1 \succ 0$,
$A_3 \succeq 0$, and $B_2$ has full row rank. -/
theorem posDef_arrowBarSchur₂ {n₁ n₃ : Type*} [Fintype n₁] [Finite n₃] [DecidableEq n₁]
    {A₁ : Matrix n₁ n₁ ℝ} {A₃ : Matrix n₃ n₃ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₂ : B₂.HasFullRowRank) :
    (arrowBarSchur₂ A₁ A₃ B₂).PosDef := by
  rw [arrowBarSchur₂_def]
  exact PosDef.posSemidef_add hA₃ (hB₂.posDef_mul_inv_mul_transpose hA₁)

/-- Positive definiteness of the regularized block-diagonal preconditioner
$\mathcal{P}_{D,3}^a = \mathrm{diag}(A_1, S_{a,1}, \bar{S}_{a,2})$. -/
theorem posDef_arrowDiagPrecond₃ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Finite n₂] [Finite n₃]
    [DecidableEq n₁] {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂).PosDef := by
  rw [arrowDiagPrecond₃_def]
  exact posDef_blockDiag₃ hA₁ (posDef_arrowSchur₁ hA₁ hA₂ hB₁)
    (posDef_arrowBarSchur₂ hA₁ hA₃ hB₂)

/-- Normalized first coupling block $S_{a,1}^{-1/2} B_1 A_1^{-1/2}$ appearing in Theorem 9. -/
noncomputable def arrowPrecond₃B₁ {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) : Matrix n₂ n₁ ℝ :=
  (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁))⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹

theorem arrowPrecond₃B₁_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) :
    arrowPrecond₃B₁ A₁ A₂ B₁ = (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁))⁻¹ * B₁ * (CFC.sqrt A₁)⁻¹ := by
  rfl

/-- Normalized second coupling block $\bar{S}_{a,2}^{-1/2} B_2 A_1^{-1/2}$ appearing in
Theorem 9. -/
noncomputable def arrowPrecond₃B₂ {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃] (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₂ : Matrix n₃ n₁ ℝ) : Matrix n₃ n₁ ℝ :=
  (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂))⁻¹ * B₂ * (CFC.sqrt A₁)⁻¹

theorem arrowPrecond₃B₂_def {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃] (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₂ : Matrix n₃ n₁ ℝ) :
    arrowPrecond₃B₂ A₁ A₃ B₂ =
      (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂))⁻¹ * B₂ * (CFC.sqrt A₁)⁻¹ := by
  rfl

/-- Minimal singular value $\beta_1^{\min}$ of $S_{a,1}^{-1/2} B_1 A_1^{-1/2}$. -/
noncomputable def arrowPrecond₃Beta₁ {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Nonempty n₂] (A₁ : Matrix n₁ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) : ℝ :=
  minRowSingularValue (arrowPrecond₃B₁ A₁ A₂ B₁)

theorem arrowPrecond₃Beta₁_def {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Nonempty n₂] (A₁ : Matrix n₁ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    arrowPrecond₃Beta₁ A₁ A₂ B₁ = minRowSingularValue (arrowPrecond₃B₁ A₁ A₂ B₁) := by
  rfl

/-- Minimal singular value $\beta_2^{\min}$ of $\bar{S}_{a,2}^{-1/2} B_2 A_1^{-1/2}$. -/
noncomputable def arrowPrecond₃Beta₂ {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃] [Nonempty n₃] (A₁ : Matrix n₁ n₁ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : ℝ :=
  minRowSingularValue (arrowPrecond₃B₂ A₁ A₃ B₂)

theorem arrowPrecond₃Beta₂_def {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₃] [Nonempty n₃] (A₁ : Matrix n₁ n₁ ℝ)
    (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowPrecond₃Beta₂ A₁ A₃ B₂ = minRowSingularValue (arrowPrecond₃B₂ A₁ A₃ B₂) := by
  rfl

/-- Smallest principal angle $\phi_{\min}$ between the row spaces of
$S_{a,1}^{-1/2} B_1 A_1^{-1/2}$ and $\bar{S}_{a,2}^{-1/2} B_2 A_1^{-1/2}$. -/
noncomputable def arrowPrecond₃PhiMin {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] (A₁ : Matrix n₁ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    ℝ :=
  minPrincipalAngle (LinearMap.range (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ.mulVecLin)
    (LinearMap.range (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ.mulVecLin)

theorem arrowPrecond₃PhiMin_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] (A₁ : Matrix n₁ n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowPrecond₃PhiMin A₁ A₂ A₃ B₁ B₂ =
      minPrincipalAngle (LinearMap.range (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ.mulVecLin)
        (LinearMap.range (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ.mulVecLin) := by
  rfl

/-- Theorem 9 principal-angle parameter
$\beta = (1 - \cos(\phi_{\min})) \min(\beta_1^{\min}, \beta_2^{\min})$. -/
noncomputable def arrowPrecond₃Beta {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : ℝ :=
  arrowTau (arrowPrecond₃B₁ A₁ A₂ B₁) (arrowPrecond₃B₂ A₁ A₃ B₂)

theorem arrowPrecond₃Beta_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂ =
      arrowTau (arrowPrecond₃B₁ A₁ A₂ B₁) (arrowPrecond₃B₂ A₁ A₃ B₂) := by
  rfl

theorem arrowPrecond₃Beta_eq {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂ =
      (1 - Real.cos (arrowPrecond₃PhiMin A₁ A₂ A₃ B₁ B₂)) *
        min (arrowPrecond₃Beta₁ A₁ A₂ B₁) (arrowPrecond₃Beta₂ A₁ A₃ B₂) := by
  rw [arrowPrecond₃Beta_def, arrowTau_def, arrowPrecond₃PhiMin_def, arrowPrecond₃Beta₁_def,
    arrowPrecond₃Beta₂_def]

end Theorem9Defs

section Theorem9Proofs

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

private lemma exists_eigenvalue_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0)
    (heig : M *ᵥ v = μ • v) : ∃ k : n, hM.eigenvalues k = μ := by
  have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩))
  rw [show M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val by
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hM.roots_charpoly_eq_eigenvalues,
    Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem; exact ⟨k, hk⟩

private lemma posSemidef_invSqrt_conj {n : Type*} [Fintype n] [DecidableEq n]
    {S A : Matrix n n ℝ} (hS : S.PosDef) (hA : A.PosSemidef) :
    (hS.invSqrt * A * hS.invSqrt).PosSemidef := by
  have hsym : hS.invSqrtᴴ = hS.invSqrt := by
    change hS.invSqrtᵀ = hS.invSqrt
    exact hS.isSymm_invSqrt.eq
  have hEq : hS.invSqrt * A * hS.invSqrt = hS.invSqrtᴴ * A * hS.invSqrt := by rw [hsym]
  exact hEq ▸ hA.conjTranspose_mul_mul_same hS.invSqrt

private lemma hasFullRowRank_arrowPrecond₃B₁ (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) : (arrowPrecond₃B₁ A₁ A₂ B₁).HasFullRowRank := by
  have hS₁ := posDef_arrowSchur₁ hA₁ hA₂ hB₁
  rw [arrowPrecond₃B₁_def, ← hS₁.invSqrt_def, ← hA₁.invSqrt_def]
  exact (hB₁.mul_left_of_isUnit hS₁.isUnit_invSqrt).mul_right_of_isUnit hA₁.isUnit_invSqrt

private lemma hasFullRowRank_arrowPrecond₃B₂ (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef)
    (hB₂ : B₂.HasFullRowRank) : (arrowPrecond₃B₂ A₁ A₃ B₂).HasFullRowRank := by
  have hS₂ := posDef_arrowBarSchur₂ hA₁ hA₃ hB₂
  rw [arrowPrecond₃B₂_def, ← hS₂.invSqrt_def, ← hA₁.invSqrt_def]
  exact (hB₂.mul_left_of_isUnit hS₂.isUnit_invSqrt).mul_right_of_isUnit hA₁.isUnit_invSqrt

private lemma disjoint_range_arrowPrecond₃_iff (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    LinearMap.range (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ.mulVecLin ⊓
        LinearMap.range (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ.mulVecLin = ⊥ ↔
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
  have hS₁ := posDef_arrowSchur₁ hA₁ hA₂ hB₁
  have hS₂ := posDef_arrowBarSchur₂ hA₁ hA₃ hB₂
  have hB₁T : (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ = hA₁.invSqrt * B₁ᵀ * hS₁.invSqrt := by
    rw [arrowPrecond₃B₁_def, ← hS₁.invSqrt_def, ← hA₁.invSqrt_def, transpose_mul, transpose_mul,
      hA₁.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq, ← Matrix.mul_assoc]
  have hB₂T : (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ = hA₁.invSqrt * B₂ᵀ * hS₂.invSqrt := by
    rw [arrowPrecond₃B₂_def, ← hS₂.invSqrt_def, ← hA₁.invSqrt_def, transpose_mul, transpose_mul,
      hA₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq, ← Matrix.mul_assoc]
  constructor
  · intro hdisjP
    rw [Submodule.eq_bot_iff] at hdisjP ⊢
    rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    change B₁ᵀ *ᵥ y₁ = w at hy₁
    change B₂ᵀ *ᵥ y₂ = w at hy₂
    have hw₁ : (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ *ᵥ (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁) *ᵥ y₁) =
        hA₁.invSqrt *ᵥ w := by
      calc (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ *ᵥ (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁) *ᵥ y₁)
          = (hA₁.invSqrt * B₁ᵀ * (hS₁.invSqrt * CFC.sqrt (arrowSchur₁ A₁ A₂ B₁))) *ᵥ y₁ := by
              rw [hB₁T, mulVec_mulVec, Matrix.mul_assoc]
        _ = hA₁.invSqrt *ᵥ w := by
              rw [hS₁.invSqrt_mul_sqrt, Matrix.mul_one, ← mulVec_mulVec, hy₁]
    have hw₂ : (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ *ᵥ (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂) *ᵥ y₂) =
        hA₁.invSqrt *ᵥ w := by
      calc (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ *ᵥ (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂) *ᵥ y₂)
          = (hA₁.invSqrt * B₂ᵀ * (hS₂.invSqrt * CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂))) *ᵥ y₂ := by
              rw [hB₂T, mulVec_mulVec, Matrix.mul_assoc]
        _ = hA₁.invSqrt *ᵥ w := by
              rw [hS₂.invSqrt_mul_sqrt, Matrix.mul_one, ← mulVec_mulVec, hy₂]
    have h0 := hdisjP (hA₁.invSqrt *ᵥ w) ⟨⟨_, hw₁⟩, ⟨_, hw₂⟩⟩
    exact mulVec_injective_of_isUnit hA₁.isUnit_invSqrt (h0.trans (mulVec_zero _).symm)
  · intro hdisj
    rw [Submodule.eq_bot_iff] at hdisj ⊢
    rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    change (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ *ᵥ y₁ = w at hy₁
    change (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ *ᵥ y₂ = w at hy₂
    have hEq : B₁ᵀ *ᵥ (hS₁.invSqrt *ᵥ y₁) = B₂ᵀ *ᵥ (hS₂.invSqrt *ᵥ y₂) := by
      apply mulVec_injective_of_isUnit hA₁.isUnit_invSqrt
      calc hA₁.invSqrt *ᵥ (B₁ᵀ *ᵥ (hS₁.invSqrt *ᵥ y₁))
          = (hA₁.invSqrt * B₁ᵀ * hS₁.invSqrt) *ᵥ y₁ := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ *ᵥ y₁ := by rw [← hB₁T]
        _ = (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ *ᵥ y₂ := hy₁.trans hy₂.symm
        _ = (hA₁.invSqrt * B₂ᵀ * hS₂.invSqrt) *ᵥ y₂ := by rw [hB₂T]
        _ = hA₁.invSqrt *ᵥ (B₂ᵀ *ᵥ (hS₂.invSqrt *ᵥ y₂)) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hmem := hdisj (B₁ᵀ *ᵥ (hS₁.invSqrt *ᵥ y₁))
      ⟨LinearMap.mem_range_self _ _, hS₂.invSqrt *ᵥ y₂, hEq.symm⟩
    calc w = (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ *ᵥ y₁ := hy₁.symm
      _ = hA₁.invSqrt *ᵥ (B₁ᵀ *ᵥ (hS₁.invSqrt *ᵥ y₁)) := by
          rw [hB₁T]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hmem, mulVec_zero]

/-- Strict positivity $0 < \beta$ of the Theorem 9 principal-angle parameter under $A_1 \succ 0$,
$A_2, A_3 \succeq 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$. -/
theorem arrowPrecond₃Beta_pos [Nonempty n₂] [Nonempty n₃]
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    0 < arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂ := by
  rw [arrowPrecond₃Beta_def]
  exact arrowTau_pos (hasFullRowRank_arrowPrecond₃B₁ hA₁ hA₂ hB₁)
    (hasFullRowRank_arrowPrecond₃B₂ hA₁ hA₃ hB₂)
    ((disjoint_range_arrowPrecond₃_iff hA₁ hA₂ hA₃ hB₁ hB₂).mpr hdisj)

private lemma arrowDiagPrecond₃_splitPrecond_eq
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    let hS₁ := posDef_arrowSchur₁ hA₁ hA₂ hB₁
    let hS₂ := posDef_arrowBarSchur₂ hA₁ hA₃ hB₂
    let S := blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁))
      (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂))
    let A₂hat := hS₁.invSqrt * A₂ * hS₁.invSqrt
    let A₃hat := hS₂.invSqrt * A₃ * hS₂.invSqrt
    let Ahat := arrowMatrix (1 : Matrix n₁ n₁ ℝ) A₂hat A₃hat
      (arrowPrecond₃B₁ A₁ A₂ B₁) (arrowPrecond₃B₂ A₁ A₃ B₂)
    S * ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) = Ahat * S ∧
      IsUnit S ∧ Ahat.IsHermitian ∧ A₂hat.PosSemidef ∧ A₃hat.PosSemidef := by
  dsimp only
  set S₁ := arrowSchur₁ A₁ A₂ B₁
  set S₂ := arrowBarSchur₂ A₁ A₃ B₂
  have hS₁ : S₁.PosDef := posDef_arrowSchur₁ hA₁ hA₂ hB₁
  have hS₂ : S₂.PosDef := posDef_arrowBarSchur₂ hA₁ hA₃ hB₂
  let R := blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt
  let S := blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt S₁) (CFC.sqrt S₂)
  let A₂hat := hS₁.invSqrt * A₂ * hS₁.invSqrt
  let A₃hat := hS₂.invSqrt * A₃ * hS₂.invSqrt
  let B₁hat := arrowPrecond₃B₁ A₁ A₂ B₁
  let B₂hat := arrowPrecond₃B₂ A₁ A₃ B₂
  let Ahat := arrowMatrix (1 : Matrix n₁ n₁ ℝ) A₂hat A₃hat B₁hat B₂hat
  have hSR : S * R = 1 := by
    rw [show S = blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt S₁) (CFC.sqrt S₂) from rfl,
      show R = blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt from rfl, blockDiag₃_mul,
      hA₁.sqrt_mul_invSqrt, hS₁.sqrt_mul_invSqrt, hS₂.sqrt_mul_invSqrt, blockDiag₃_one]
  have hRS : R * S = 1 := mul_eq_one_comm.mpr hSR
  have hRR : R * R = (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ := by
    let _ : Invertible A₁ := hA₁.isUnit.invertible
    let _ : Invertible S₁ := hS₁.isUnit.invertible
    let _ : Invertible S₂ := hS₂.isUnit.invertible
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂ * (R * R)
        = blockDiag₃ (A₁ * (hA₁.invSqrt * hA₁.invSqrt))
            (S₁ * (hS₁.invSqrt * hS₁.invSqrt)) (S₂ * (hS₂.invSqrt * hS₂.invSqrt)) := by
          rw [arrowDiagPrecond₃_def,
            show R = blockDiag₃ hA₁.invSqrt hS₁.invSqrt hS₂.invSqrt from rfl,
            blockDiag₃_mul, blockDiag₃_mul]
      _ = 1 := by
          rw [hA₁.invSqrt_mul_invSqrt, hS₁.invSqrt_mul_invSqrt, hS₂.invSqrt_mul_invSqrt,
            mul_inv_of_invertible, mul_inv_of_invertible, mul_inv_of_invertible, blockDiag₃_one]
  have hB₁_eq : B₁hat = hS₁.invSqrt * B₁ * hA₁.invSqrt := by
    rw [show B₁hat = arrowPrecond₃B₁ A₁ A₂ B₁ from rfl, arrowPrecond₃B₁_def,
      ← hS₁.invSqrt_def, ← hA₁.invSqrt_def]
  have hB₂_eq : B₂hat = hS₂.invSqrt * B₂ * hA₁.invSqrt := by
    rw [show B₂hat = arrowPrecond₃B₂ A₁ A₃ B₂ from rfl, arrowPrecond₃B₂_def,
      ← hS₂.invSqrt_def, ← hA₁.invSqrt_def]
  have hB₁t : B₁hatᵀ = hA₁.invSqrt * B₁ᵀ * hS₁.invSqrt := by
    rw [hB₁_eq, transpose_mul, transpose_mul, hA₁.isSymm_invSqrt.eq, hS₁.isSymm_invSqrt.eq,
      ← Matrix.mul_assoc]
  have hB₂t : B₂hatᵀ = hA₁.invSqrt * B₂ᵀ * hS₂.invSqrt := by
    rw [hB₂_eq, transpose_mul, transpose_mul, hA₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq,
      ← Matrix.mul_assoc]
  have hRAR : R * arrowMatrix A₁ A₂ A₃ B₁ B₂ * R = Ahat := by
    dsimp only [R, Ahat, A₂hat, A₃hat]
    rw [arrowMatrix_def, arrowMatrix_def, blockDiag₃_def]
    simp only [Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero]
    rw [Matrix.fromBlocks3_ext_iff]
    exact ⟨hA₁.invSqrt_mul_self_mul_invSqrt, hB₁t.symm, hB₂t.symm, hB₁_eq.symm, rfl, rfl,
      hB₂_eq.symm, rfl, rfl⟩
  have hconj : S * ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      Ahat * S := by
    calc S * ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)
        = S * ((R * R) * arrowMatrix A₁ A₂ A₃ B₁ B₂) := by rw [← hRR]
      _ = (S * R) * (R * arrowMatrix A₁ A₂ A₃ B₁ B₂ * 1) := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = Ahat * S := by rw [← hRS, hSR, Matrix.one_mul, ← Matrix.mul_assoc, hRAR]
  have hA₂hat : A₂hat.PosSemidef := posSemidef_invSqrt_conj hS₁ hA₂
  have hA₃hat : A₃hat.PosSemidef := posSemidef_invSqrt_conj hS₂ hA₃
  have hAherm : Ahat.IsHermitian :=
    isHermitian_arrowMatrix isHermitian_one hA₂hat.isHermitian hA₃hat.isHermitian B₁hat B₂hat
  exact ⟨hconj, isUnit_iff_exists_inv.mpr ⟨R, hSR⟩, hAherm, hA₂hat, hA₃hat⟩

private lemma loewner_inv_pos_bound {m : Type*} [Fintype m] [DecidableEq m]
    {A G : Matrix m m ℝ} (hA : A.PosSemidef) (hG : G.PosDef) {μ : ℝ} (hμ : 0 < μ) :
    let M := (μ + 1) • A + μ • G
    IsUnit M ∧ ∀ w : m → ℝ, w ⬝ᵥ (M⁻¹ *ᵥ w) ≤ μ⁻¹ * (w ⬝ᵥ (G⁻¹ *ᵥ w)) := by
  intro M
  have hμG : (μ • G).PosDef := posDef_smul_of_pos hG hμ
  have hA_psd : ((μ + 1) • A).PosSemidef := posSemidef_smul_of_nonneg hA (by linarith)
  have hM : M.PosDef := PosDef.posSemidef_add hA_psd hμG
  have hle : μ • G ≤ M := by
    rw [Matrix.le_iff, show M - μ • G = (μ + 1) • A by dsimp [M]; abel]
    exact hA_psd
  have hsmul_inv : (μ • G)⁻¹ = μ⁻¹ • G⁻¹ := by
    let _ : Invertible G := hG.isUnit.invertible
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul,
      inv_mul_of_invertible]
  have hinv : M⁻¹ ≤ μ⁻¹ • G⁻¹ := hsmul_inv ▸ hμG.inv_le_inv hle
  refine ⟨hM.isUnit, fun w ↦ ?_⟩
  have hpsd := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hpsd
  linarith

private lemma loewner_inv_neg_bound {m : Type*} [Fintype m] [DecidableEq m]
    {A G : Matrix m m ℝ} (hA : A.PosSemidef) (hG : G.PosDef) {μ : ℝ} (hμ : μ < -1) :
    let M := (μ + 1) • A + μ • G
    IsUnit M ∧ ∀ w : m → ℝ, μ⁻¹ * (w ⬝ᵥ (G⁻¹ *ᵥ w)) ≤ w ⬝ᵥ (M⁻¹ *ᵥ w) := by
  intro M
  have hμ0 : μ ≠ 0 := by linarith
  have hneg_μG : ((-μ) • G).PosDef := posDef_smul_of_pos hG (by linarith)
  have hnegA_psd : ((-(μ + 1)) • A).PosSemidef := posSemidef_smul_of_nonneg hA (by linarith)
  have hnegM_eq : -M = (-(μ + 1)) • A + (-μ) • G := by
    calc -M = -((μ + 1) • A + μ • G) := rfl
      _ = -((μ + 1) • A) + -(μ • G) := neg_add _ _
      _ = (-(μ + 1)) • A + (-μ) • G := by rw [neg_smul, neg_smul]
  have hnegM : (-M).PosDef := hnegM_eq ▸ PosDef.posSemidef_add hnegA_psd hneg_μG
  have hM_unit : IsUnit M := neg_neg M ▸ hnegM.isUnit.neg
  have hle : (-μ) • G ≤ -M := by
    rw [Matrix.le_iff, hnegM_eq, add_sub_cancel_right]
    exact hnegA_psd
  have hinv_negM : (-M)⁻¹ = -M⁻¹ := by
    let _ : Invertible M := hM_unit.invertible
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, inv_mul_of_invertible]
  have hinv_negG : ((-μ) • G)⁻¹ = -(μ⁻¹ • G⁻¹) := by
    let _ : Invertible G := hG.isUnit.invertible
    refine Matrix.inv_eq_left_inv ?_
    rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, inv_mul_cancel₀ hμ0, one_smul, inv_mul_of_invertible]
  have hinv : -M⁻¹ ≤ -(μ⁻¹ • G⁻¹) := by
    rw [← hinv_negM, ← hinv_negG]
    exact hneg_μG.inv_le_inv hle
  refine ⟨hM_unit, fun w ↦ ?_⟩
  have hpsd := (Matrix.le_iff.mp hinv).dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, neg_mulVec, smul_mulVec, dotProduct_sub, dotProduct_neg,
    dotProduct_smul, smul_eq_mul] at hpsd
  linarith

private lemma dotProduct_inv_mul_transpose_eq_arrowP
    {m : Type*} [Fintype m] [DecidableEq m]
    (hA₁ : A₁.PosDef) (B : Matrix m n₁ ℝ) (x : n₁ → ℝ) :
    (B *ᵥ x) ⬝ᵥ ((B * A₁⁻¹ * Bᵀ)⁻¹ *ᵥ (B *ᵥ x)) =
      (CFC.sqrt A₁ *ᵥ x) ⬝ᵥ (arrowP A₁ B *ᵥ (CFC.sqrt A₁ *ᵥ x)) := by
  set u := CFC.sqrt A₁ *ᵥ x
  have hx_eq : x = hA₁.invSqrt *ᵥ u := by
    calc x = (hA₁.invSqrt * CFC.sqrt A₁) *ᵥ x := by rw [hA₁.invSqrt_mul_sqrt, one_mulVec]
      _ = hA₁.invSqrt *ᵥ u := (mulVec_mulVec x hA₁.invSqrt (CFC.sqrt A₁)).symm
  have hBt : (B * hA₁.invSqrt)ᵀ = hA₁.invSqrt * Bᵀ := by
    rw [transpose_mul, hA₁.isSymm_invSqrt.eq]
  rw [hx_eq, mulVec_mulVec, dotProduct_comm,
    ← dotProduct_transpose_mulVec_comm (B * hA₁.invSqrt), hBt, arrowP_def, ← hA₁.invSqrt_def]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private lemma arrowDiagPrecond₃_rayleigh_identity
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {M₁ : Matrix n₂ n₂ ℝ} {M₂ : Matrix n₃ n₃ ℝ} (hM₁ : IsUnit M₁) (hM₂ : IsUnit M₂)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (h1 : A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) + B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) +
        B₂ᵀ *ᵥ (v ∘ Sum.inr) = μ • (A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)))
    (h2 : M₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = B₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl))
    (h3 : M₂ *ᵥ (v ∘ Sum.inr) = B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)) :
    let x := v ∘ Sum.inl ∘ Sum.inl
    let u := CFC.sqrt A₁ *ᵥ x
    0 < u ⬝ᵥ u ∧
      u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u) + u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u) ≤ 2 * (u ⬝ᵥ u) ∧
      (1 - μ) * (u ⬝ᵥ u) + (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) +
        (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) = 0 ∧
      (B₁ *ᵥ x) ⬝ᵥ ((B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ *ᵥ (B₁ *ᵥ x)) = u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u) ∧
      (B₂ *ᵥ x) ⬝ᵥ ((B₂ * A₁⁻¹ * B₂ᵀ)⁻¹ *ᵥ (B₂ *ᵥ x)) = u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u) := by
  dsimp only
  set x : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set y : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set z : n₃ → ℝ := v ∘ Sum.inr
  let _ : Invertible M₁ := hM₁.invertible
  let _ : Invertible M₂ := hM₂.invertible
  have hy_eq : y = M₁⁻¹ *ᵥ (B₁ *ᵥ x) := by
    calc y = (M₁⁻¹ * M₁) *ᵥ y := by rw [inv_mul_of_invertible, one_mulVec]
      _ = M₁⁻¹ *ᵥ (B₁ *ᵥ x) := by rw [← mulVec_mulVec, h2]
  have hz_eq : z = M₂⁻¹ *ᵥ (B₂ *ᵥ x) := by
    calc z = (M₂⁻¹ * M₂) *ᵥ z := by rw [inv_mul_of_invertible, one_mulVec]
      _ = M₂⁻¹ *ᵥ (B₂ *ᵥ x) := by rw [← mulVec_mulVec, h3]
  have hx : x ≠ 0 := fun hx0 ↦ hv <| by
    have hy0 : y = 0 := by rw [hy_eq, hx0, mulVec_zero, mulVec_zero]
    have hz0 : z = 0 := by rw [hz_eq, hx0, mulVec_zero, mulVec_zero]
    rw [eq_vec3 v]; change Matrix.vec3 x y z = 0; rw [hx0, hy0, hz0, Matrix.vec3_zero]
  set u := CFC.sqrt A₁ *ᵥ x
  have hu_ne : u ≠ 0 := fun h0 ↦ hx <| by
    calc x = (hA₁.invSqrt * CFC.sqrt A₁) *ᵥ x := by rw [hA₁.invSqrt_mul_sqrt, one_mulVec]
      _ = hA₁.invSqrt *ᵥ u := (mulVec_mulVec x hA₁.invSqrt (CFC.sqrt A₁)).symm
      _ = 0 := by rw [h0, mulVec_zero]
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos hu_ne
  have hsqrt_symm : (CFC.sqrt A₁).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₁)).1
  have hAx_eq : x ⬝ᵥ (A₁ *ᵥ x) = u ⬝ᵥ u := by
    calc x ⬝ᵥ (A₁ *ᵥ x) = x ⬝ᵥ ((CFC.sqrt A₁ * CFC.sqrt A₁) *ᵥ x) := by
          rw [CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg]
      _ = u ⬝ᵥ u := by rw [← mulVec_mulVec, ← dotProduct_mulVec_symm hsqrt_symm]
  have hdot : (1 - μ) * (u ⬝ᵥ u) + (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) +
      (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) = 0 := by
    have h0 := congr_arg (x ⬝ᵥ ·) h1
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hAx_eq,
      dotProduct_transpose_mulVec_comm B₁ x y, dotProduct_transpose_mulVec_comm B₂ x z,
      dotProduct_comm y (B₁ *ᵥ x), dotProduct_comm z (B₂ *ᵥ x), hy_eq, hz_eq] at h0
    linarith
  have hle1 := arrowP_dotProduct_le hA₁ hB₁ u
  have hle2 := arrowP_dotProduct_le hA₁ hB₂ u
  exact ⟨hu_pos, by linarith [hle1, hle2], hdot,
    dotProduct_inv_mul_transpose_eq_arrowP hA₁ B₁ x,
    dotProduct_inv_mul_transpose_eq_arrowP hA₁ B₂ x⟩

private lemma arrowDiagPrecond₃_eig_eqns
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ}
    (heig : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    let x := v ∘ Sum.inl ∘ Sum.inl
    let y := v ∘ Sum.inl ∘ Sum.inr
    let z := v ∘ Sum.inr
    let M₁ := (μ + 1) • A₂ + μ • (B₁ * A₁⁻¹ * B₁ᵀ)
    let M₂ := (μ + 1) • A₃ + μ • (B₂ * A₁⁻¹ * B₂ᵀ)
    A₁ *ᵥ x + B₁ᵀ *ᵥ y + B₂ᵀ *ᵥ z = μ • (A₁ *ᵥ x) ∧
      M₁ *ᵥ y = B₁ *ᵥ x ∧ M₂ *ᵥ z = B₂ *ᵥ x := by
  let P := arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂
  let _ : Invertible (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂) :=
    (posDef_arrowDiagPrecond₃ hA₁ hA₂ hA₃ hB₁ hB₂).isUnit.invertible
  have hAv : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v = μ • (P *ᵥ v) := by
    calc arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v = (P * (P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P *ᵥ ((P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = μ • (P *ᵥ v) := by rw [heig, mulVec_smul]
  rw [eq_vec3 v] at hAv
  simp only [P, arrowMatrix_def, arrowDiagPrecond₃_def, blockDiag₃_def,
    Matrix.fromBlocks3_mulVec_vec3, zero_mulVec, add_zero, zero_add, Matrix.vec3_smul,
    Matrix.vec3_ext_iff] at hAv
  rcases hAv with ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, ?_⟩
  · ext j
    have hj := congr_fun h2 j
    simp only [arrowSchur₁_def, neg_mulVec, add_mulVec, smul_mulVec, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  · ext k
    have hk := congr_fun h3 k
    simp only [arrowBarSchur₂_def, neg_mulVec, add_mulVec, smul_mulVec, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith

private lemma arrowDiagPrecond₃_eig_le_two
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0) (hμ : 0 < μ)
    (heig : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    μ ≤ 2 := by
  let M₁ := (μ + 1) • A₂ + μ • (B₁ * A₁⁻¹ * B₁ᵀ)
  let M₂ := (μ + 1) • A₃ + μ • (B₂ * A₁⁻¹ * B₂ᵀ)
  obtain ⟨h1, h2, h3⟩ := arrowDiagPrecond₃_eig_eqns hA₁ hA₂ hA₃ hB₁ hB₂ heig
  obtain ⟨hM₁, hM₁_le⟩ := loewner_inv_pos_bound hA₂ (hB₁.posDef_mul_inv_mul_transpose hA₁) hμ
  obtain ⟨hM₂, hM₂_le⟩ := loewner_inv_pos_bound hA₃ (hB₂.posDef_mul_inv_mul_transpose hA₁) hμ
  change IsUnit M₁ at hM₁
  change IsUnit M₂ at hM₂
  change M₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = B₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h2
  change M₂ *ᵥ (v ∘ Sum.inr) = B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h3
  obtain ⟨hu_pos, hsum_le, hdot, hP1, hP2⟩ :=
    arrowDiagPrecond₃_rayleigh_identity hA₁ hB₁ hB₂ hM₁ hM₂ hv h1 h2 h3
  set x := v ∘ Sum.inl ∘ Sum.inl
  set u := CFC.sqrt A₁ *ᵥ x
  have h1le : (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) ≤ μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) :=
    hP1 ▸ hM₁_le (B₁ *ᵥ x)
  have h2le : (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) ≤ μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) :=
    hP2 ▸ hM₂_le (B₂ *ᵥ x)
  have hle_inv : μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) + μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) ≤
      μ⁻¹ * (2 * (u ⬝ᵥ u)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hμ).le
  have hnn : 0 ≤ (1 - μ) * (u ⬝ᵥ u) + μ⁻¹ * (2 * (u ⬝ᵥ u)) := by linarith
  have hprod : 0 ≤ (2 - μ) * (μ + 1) * (u ⬝ᵥ u) := by
    have hmul := mul_nonneg hμ.le hnn
    have hEq : μ * ((1 - μ) * (u ⬝ᵥ u) + μ⁻¹ * (2 * (u ⬝ᵥ u))) =
        (2 - μ) * (μ + 1) * (u ⬝ᵥ u) := by
      field_simp [hμ.ne']; ring
    linarith
  by_contra! hgt
  have hbad : (2 - μ) * (μ + 1) * (u ⬝ᵥ u) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hu_pos
  linarith

private lemma arrowDiagPrecond₃_eig_two_block
    {m : Type*} [Fintype m] [DecidableEq m]
    (hA₁ : A₁.PosDef) {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {B : Matrix m n₁ ℝ} (hB : B.HasFullRowRank) {x : n₁ → ℝ} {w : m → ℝ}
    (hw : ((2 + 1 : ℝ) • A + (2 : ℝ) • (B * A₁⁻¹ * Bᵀ)) *ᵥ w = B *ᵥ x)
    (hfix : arrowP A₁ B *ᵥ (CFC.sqrt A₁ *ᵥ x) = CFC.sqrt A₁ *ᵥ x)
    (heq : (B *ᵥ x) ⬝ᵥ (((2 + 1 : ℝ) • A + (2 : ℝ) • (B * A₁⁻¹ * Bᵀ))⁻¹ *ᵥ (B *ᵥ x)) =
      (2 : ℝ)⁻¹ * (CFC.sqrt A₁ *ᵥ x ⬝ᵥ (arrowP A₁ B *ᵥ (CFC.sqrt A₁ *ᵥ x)))) :
    A *ᵥ w = 0 ∧ (2 : ℝ) • (Bᵀ *ᵥ w) = A₁ *ᵥ x := by
  set S := B * A₁⁻¹ * Bᵀ
  set M := (2 + 1 : ℝ) • A + (2 : ℝ) • S
  have hS : S.PosDef := hB.posDef_mul_inv_mul_transpose hA₁
  have hM : M.PosDef := PosDef.posSemidef_add (posSemidef_smul_of_nonneg hA (by norm_num))
    (posDef_smul_of_pos hS (by norm_num))
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible M := hM.isUnit.invertible
  have hw_inv : w = M⁻¹ *ᵥ (B *ᵥ x) := by
    calc w = (M⁻¹ * M) *ᵥ w := by rw [inv_mul_of_invertible, one_mulVec]
      _ = M⁻¹ *ᵥ (B *ᵥ x) := by rw [← mulVec_mulVec, hw]
  have hBx_eq : B *ᵥ x = (3 : ℝ) • (A *ᵥ w) + (2 : ℝ) • (S *ᵥ w) := by
    rw [← hw]; simp only [M, add_mulVec, smul_mulVec]; norm_num
  have hSinv_eq : (B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) = 2 * ((B *ᵥ x) ⬝ᵥ w) := by
    rw [← hw_inv] at heq
    rw [dotProduct_inv_mul_transpose_eq_arrowP hA₁ B x]
    linarith
  set r := B *ᵥ x - (2 : ℝ) • (S *ᵥ w)
  have hr_eq : r = (3 : ℝ) • (A *ᵥ w) := by dsimp [r]; rw [hBx_eq]; abel
  have hr_inv : S⁻¹ *ᵥ r = S⁻¹ *ᵥ (B *ᵥ x) - (2 : ℝ) • w := by
    dsimp [r]
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec w S⁻¹ S, inv_mul_of_invertible, one_mulVec]
  have hS_cross : (S *ᵥ w) ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) = (B *ᵥ x) ⬝ᵥ w := by
    rw [← dotProduct_mulVec_symm hS.1.isSymm, mulVec_mulVec, mul_inv_of_invertible, one_mulVec,
      dotProduct_comm]
  have hr_quad : r ⬝ᵥ (S⁻¹ *ᵥ r) = -6 * (w ⬝ᵥ (A *ᵥ w)) := by
    rw [hr_inv]
    calc (B *ᵥ x - (2 : ℝ) • (S *ᵥ w)) ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ x) - (2 : ℝ) • w)
        = (B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) - 2 * ((B *ᵥ x) ⬝ᵥ w) -
            2 * ((S *ᵥ w) ⬝ᵥ (S⁻¹ *ᵥ (B *ᵥ x))) + 4 * ((S *ᵥ w) ⬝ᵥ w) := by
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul]
          ring
      _ = -2 * ((B *ᵥ x) ⬝ᵥ w) + 4 * (w ⬝ᵥ (S *ᵥ w)) := by
          rw [hSinv_eq, hS_cross, dotProduct_comm (S *ᵥ w) w]; ring
      _ = -6 * (w ⬝ᵥ (A *ᵥ w)) := by
          rw [hBx_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            dotProduct_comm (A *ᵥ w) w, dotProduct_comm (S *ᵥ w) w]
          ring
  have hwA_nn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg w
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hpos := hS.inv.dotProduct_mulVec_pos hr_ne
    simp only [star_trivial] at hpos
    linarith
  have hAw0 : A *ᵥ w = 0 := by
    have h3 : (3 : ℝ) • (A *ᵥ w) = 0 := hr_eq.symm.trans hr0
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hBx_2Sw : B *ᵥ x = (2 : ℝ) • (S *ᵥ w) := sub_eq_zero.mp hr0
  have hSinv_Bx : S⁻¹ *ᵥ (B *ᵥ x) = (2 : ℝ) • w := by
    rw [hBx_2Sw, mulVec_smul, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  have hfix_mul : Bᵀ *ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) = A₁ *ᵥ x := by
    have h := congr_arg (CFC.sqrt A₁ *ᵥ ·) hfix
    have hmid : CFC.sqrt A₁ * arrowP A₁ B * CFC.sqrt A₁ = Bᵀ * S⁻¹ * B := by
      rw [arrowP_def, ← hA₁.invSqrt_def]
      calc CFC.sqrt A₁ * (hA₁.invSqrt * Bᵀ * S⁻¹ * B * hA₁.invSqrt) * CFC.sqrt A₁
          = (CFC.sqrt A₁ * hA₁.invSqrt) * (Bᵀ * S⁻¹ * B) *
              (hA₁.invSqrt * CFC.sqrt A₁) := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * S⁻¹ * B := by
            rw [hA₁.sqrt_mul_invSqrt, hA₁.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_one]
    have hlhs : CFC.sqrt A₁ *ᵥ (arrowP A₁ B *ᵥ (CFC.sqrt A₁ *ᵥ x)) =
        Bᵀ *ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) := by
      calc CFC.sqrt A₁ *ᵥ (arrowP A₁ B *ᵥ (CFC.sqrt A₁ *ᵥ x))
          = (CFC.sqrt A₁ * arrowP A₁ B * CFC.sqrt A₁) *ᵥ x := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (Bᵀ * S⁻¹ * B) *ᵥ x := by rw [hmid]
        _ = Bᵀ *ᵥ (S⁻¹ *ᵥ (B *ᵥ x)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hrhs : CFC.sqrt A₁ *ᵥ (CFC.sqrt A₁ *ᵥ x) = A₁ *ᵥ x := by
      rw [mulVec_mulVec, CFC.sqrt_mul_sqrt_self A₁ hA₁.posSemidef.nonneg]
    exact hlhs.symm.trans (h.trans hrhs)
  refine ⟨hAw0, ?_⟩
  rw [hSinv_Bx, mulVec_smul] at hfix_mul
  exact hfix_mul

private lemma arrowDiagPrecond₃_eig_lt_two
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hM : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0) (hμ : 0 < μ)
    (heig : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    μ < 2 := by
  refine lt_of_le_of_ne (arrowDiagPrecond₃_eig_le_two hA₁ hA₂ hA₃ hB₁ hB₂ hv hμ heig) fun hμ2 ↦ ?_
  subst hμ2
  let M₁ := ((2 : ℝ) + 1) • A₂ + (2 : ℝ) • (B₁ * A₁⁻¹ * B₁ᵀ)
  let M₂ := ((2 : ℝ) + 1) • A₃ + (2 : ℝ) • (B₂ * A₁⁻¹ * B₂ᵀ)
  obtain ⟨h1, h2, h3⟩ := arrowDiagPrecond₃_eig_eqns hA₁ hA₂ hA₃ hB₁ hB₂ heig
  obtain ⟨hM₁, hM₁_le⟩ :=
    loewner_inv_pos_bound hA₂ (hB₁.posDef_mul_inv_mul_transpose hA₁) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨hM₂, hM₂_le⟩ :=
    loewner_inv_pos_bound hA₃ (hB₂.posDef_mul_inv_mul_transpose hA₁) (by norm_num : (0 : ℝ) < 2)
  change IsUnit M₁ at hM₁
  change IsUnit M₂ at hM₂
  change M₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = B₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h2
  change M₂ *ᵥ (v ∘ Sum.inr) = B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h3
  obtain ⟨hu_pos, -, hdot, hP1, hP2⟩ :=
    arrowDiagPrecond₃_rayleigh_identity hA₁ hB₁ hB₂ hM₁ hM₂ hv h1 h2 h3
  set x := v ∘ Sum.inl ∘ Sum.inl
  set y := v ∘ Sum.inl ∘ Sum.inr
  set z := v ∘ Sum.inr
  set u := CFC.sqrt A₁ *ᵥ x
  have h1le : (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) ≤ (2 : ℝ)⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) :=
    hP1 ▸ hM₁_le (B₁ *ᵥ x)
  have h2le : (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) ≤ (2 : ℝ)⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) :=
    hP2 ▸ hM₂_le (B₂ *ᵥ x)
  have hle1 := arrowP_dotProduct_le hA₁ hB₁ u
  have hle2 := arrowP_dotProduct_le hA₁ hB₂ u
  have hfix1 : arrowP A₁ B₁ *ᵥ u = u := arrowP_fix_of_dotProduct_ge hA₁ hB₁ (by linarith)
  have hfix2 : arrowP A₁ B₂ *ᵥ u = u := arrowP_fix_of_dotProduct_ge hA₁ hB₂ (by linarith)
  have heq1 : (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) = (2 : ℝ)⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) := by
    linarith
  have heq2 : (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) = (2 : ℝ)⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) := by
    linarith
  obtain ⟨hA₂y, hB₁y⟩ := arrowDiagPrecond₃_eig_two_block hA₁ hA₂ hB₁ h2 hfix1 heq1
  obtain ⟨hA₃z, hB₂z⟩ := arrowDiagPrecond₃_eig_two_block hA₁ hA₃ hB₂ h3 hfix2 heq2
  have hB12 : B₁ᵀ *ᵥ y = B₂ᵀ *ᵥ z := by
    ext i
    have hi := congr_fun (hB₁y.trans hB₂z.symm) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hker : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 0 y (-z) = 0 := by
    rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
    simp only [mulVec_zero, zero_mulVec, zero_add, add_zero, neg_mulVec, mulVec_neg, hA₂y, hA₃z,
      neg_zero, hB12, add_neg_cancel, Matrix.vec3_zero]
  have hv0 := Matrix.vec3_eq_zero_iff.mp
    (mulVec_injective_of_isUnit hM (hker.trans (mulVec_zero _).symm))
  have hy0 : y = 0 := hv0.2.1
  have hz0 : z = 0 := neg_eq_zero.mp hv0.2.2
  have hAx0 : A₁ *ᵥ x = 0 := by rw [← hB₁y, hy0, mulVec_zero, smul_zero]
  have hx0 : x = 0 := mulVec_injective_of_isUnit hA₁.isUnit (hAx0.trans (mulVec_zero _).symm)
  exact hv <| by rw [eq_vec3 v]; change Matrix.vec3 x y z = 0; rw [hx0, hy0, hz0, Matrix.vec3_zero]

private lemma arrowDiagPrecond₃_neg_one_le_eig
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    -1 ≤ μ := by
  by_contra! hlt
  let M₁ := (μ + 1) • A₂ + μ • (B₁ * A₁⁻¹ * B₁ᵀ)
  let M₂ := (μ + 1) • A₃ + μ • (B₂ * A₁⁻¹ * B₂ᵀ)
  obtain ⟨h1, h2, h3⟩ := arrowDiagPrecond₃_eig_eqns hA₁ hA₂ hA₃ hB₁ hB₂ heig
  obtain ⟨hM₁, hM₁_ge⟩ := loewner_inv_neg_bound hA₂ (hB₁.posDef_mul_inv_mul_transpose hA₁) hlt
  obtain ⟨hM₂, hM₂_ge⟩ := loewner_inv_neg_bound hA₃ (hB₂.posDef_mul_inv_mul_transpose hA₁) hlt
  change IsUnit M₁ at hM₁
  change IsUnit M₂ at hM₂
  change M₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = B₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h2
  change M₂ *ᵥ (v ∘ Sum.inr) = B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h3
  obtain ⟨hu_pos, hsum_le, hdot, hP1, hP2⟩ :=
    arrowDiagPrecond₃_rayleigh_identity hA₁ hB₁ hB₂ hM₁ hM₂ hv h1 h2 h3
  set x := v ∘ Sum.inl ∘ Sum.inl
  set u := CFC.sqrt A₁ *ᵥ x
  have h1ge : μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) ≤ (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) :=
    hP1 ▸ hM₁_ge (B₁ *ᵥ x)
  have h2ge : μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) ≤ (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) :=
    hP2 ▸ hM₂_ge (B₂ *ᵥ x)
  have hinv_neg : μ⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have hmul_sum : μ⁻¹ * (2 * (u ⬝ᵥ u)) ≤
      μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₁ *ᵥ u)) + μ⁻¹ * (u ⬝ᵥ (arrowP A₁ B₂ *ᵥ u)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonpos_left hsum_le hinv_neg.le
  have hle0 : (1 - μ) * (u ⬝ᵥ u) + μ⁻¹ * (2 * (u ⬝ᵥ u)) ≤ 0 := by linarith
  have hprod : 0 ≤ (2 - μ) * (μ + 1) * (u ⬝ᵥ u) := by
    have hmul := mul_nonneg_of_nonpos_of_nonpos (by linarith : μ ≤ 0) hle0
    have hEq : μ * ((1 - μ) * (u ⬝ᵥ u) + μ⁻¹ * (2 * (u ⬝ᵥ u))) =
        (2 - μ) * (μ + 1) * (u ⬝ᵥ u) := by
      field_simp [(by linarith : μ ≠ 0)]; ring
    linarith
  have hbad : (2 - μ) * (μ + 1) * (u ⬝ᵥ u) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hu_pos
  linarith

/-- **Theorem 9 (`\label{thm:prec_eig_new}`, `bg_arxiv_R.tex:1640-1745`)**: under nonempty blocks,
$A_1 \succ 0$, $A_2, A_3 \succeq 0$, full row rank of $B_1, B_2$, and nonsingularity of
$\mathcal{A}$ (Definition 2), every real eigenvalue $\mu$ of
$(\mathcal{P}_{D,3}^a)^{-1} \mathcal{A}$ lies in
$[-1, (1 - \sqrt{1 + 4\beta^2})/2] \cup [1, 2)$ (with $\beta = 0$ when
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) \ne \{0\}$). -/
theorem eigenvalue_arrowDiagPrecond₃_inv_mul_arrowMatrix_mem
    [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hM : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = μ • v) :
    μ ∈ Set.Icc (-1) ((1 - Real.sqrt (1 + 4 * (arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂) ^ 2)) / 2) ∪
      Set.Ico 1 2 := by
  by_cases hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥
  · have hS₁ := posDef_arrowSchur₁ hA₁ hA₂ hB₁
    have hS₂ := posDef_arrowBarSchur₂ hA₁ hA₃ hB₂
    set S := blockDiag₃ (CFC.sqrt A₁) (CFC.sqrt (arrowSchur₁ A₁ A₂ B₁))
      (CFC.sqrt (arrowBarSchur₂ A₁ A₃ B₂))
    set A₂hat := hS₁.invSqrt * A₂ * hS₁.invSqrt
    set A₃hat := hS₂.invSqrt * A₃ * hS₂.invSqrt
    set Ahat := arrowMatrix (1 : Matrix n₁ n₁ ℝ) A₂hat A₃hat
      (arrowPrecond₃B₁ A₁ A₂ B₁) (arrowPrecond₃B₂ A₁ A₃ B₂)
    obtain ⟨hconj, hSunit, hAherm, hA₂hat, hA₃hat⟩ :=
      arrowDiagPrecond₃_splitPrecond_eq hA₁ hA₂ hA₃ hB₁ hB₂
    have hSv : S *ᵥ v ≠ 0 := fun h0 ↦
      hv (mulVec_injective_of_isUnit hSunit (h0.trans (mulVec_zero S).symm))
    have hAeig : Ahat *ᵥ (S *ᵥ v) = μ • (S *ᵥ v) := by
      calc Ahat *ᵥ (S *ᵥ v) = (Ahat * S) *ᵥ v := mulVec_mulVec _ _ _
        _ = (S * ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ v := by
            rw [← hconj]
        _ = S *ᵥ (((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v) :=
            (mulVec_mulVec _ _ _).symm
        _ = μ • (S *ᵥ v) := by rw [heig, mulVec_smul]
    obtain ⟨k, hk⟩ := exists_eigenvalue_of_mulVec hAherm hSv hAeig
    obtain ⟨_, hmem⟩ := eigenvalues_arrowMatrix_mem_Icc_union_principalAngle PosDef.one hA₂hat
      hA₃hat (hasFullRowRank_arrowPrecond₃B₁ hA₁ hA₂ hB₁)
      (hasFullRowRank_arrowPrecond₃B₂ hA₁ hA₃ hB₂)
      ((disjoint_range_arrowPrecond₃_iff hA₁ hA₂ hA₃ hB₁ hB₂).mpr hdisj) hAherm
    have hmin1 : minEig (PosDef.one : (1 : Matrix n₁ n₁ ℝ).PosDef).isHermitian = 1 := by
      rw [minEig_eq_minEigenvalue]; exact Matrix.IsHermitian.minEigenvalue_one
    have hmax1 : maxEig (PosDef.one : (1 : Matrix n₁ n₁ ℝ).PosDef).isHermitian = 1 := by
      rw [maxEig_eq_maxEigenvalue]; exact Matrix.IsHermitian.maxEigenvalue_one
    have hk_mem := hmem k
    rw [hk, hmin1, hmax1, one_pow, ← arrowPrecond₃Beta_def] at hk_mem
    rcases hk_mem with ⟨_, hhi⟩ | ⟨hlo, _⟩
    · exact Or.inl ⟨arrowDiagPrecond₃_neg_one_le_eig hA₁ hA₂ hA₃ hB₁ hB₂ hv heig, hhi⟩
    · exact Or.inr ⟨hlo, arrowDiagPrecond₃_eig_lt_two hA₁ hA₂ hA₃ hB₁ hB₂ hM hv
        (by linarith) heig⟩
  · have hnot_disj : LinearMap.range (arrowPrecond₃B₁ A₁ A₂ B₁)ᵀ.mulVecLin ⊓
        LinearMap.range (arrowPrecond₃B₂ A₁ A₃ B₂)ᵀ.mulVecLin ≠ ⊥ :=
      mt (disjoint_range_arrowPrecond₃_iff hA₁ hA₂ hA₃ hB₁ hB₂).mp hdisj
    have hcos1 : Real.cos (arrowPrecond₃PhiMin A₁ A₂ A₃ B₁ B₂) = 1 := by
      rw [arrowPrecond₃PhiMin_def, cos_minPrincipalAngle,
        minPrincipalAngleCos_eq_one_of_ne_bot hnot_disj]
    have hbeta0 : arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂ = 0 := by
      rw [arrowPrecond₃Beta_eq, hcos1, sub_self, zero_mul]
    have hupper0 :
        (1 - Real.sqrt (1 + 4 * (arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂) ^ 2)) / 2 = 0 := by
      rw [hbeta0]; norm_num
    have hP := posDef_arrowDiagPrecond₃ hA₁ hA₂ hA₃ hB₁ hB₂
    let _ : Invertible (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂) := hP.isUnit.invertible
    have hμ0 : μ ≠ 0 := fun h0 ↦ hv <| mulVec_injective_of_isUnit hM <| by
      set P := arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂
      calc arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v
          = (P * (P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ v := by
              rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
        _ = P *ᵥ ((P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [heig, h0, zero_smul, mulVec_zero]
        _ = arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ 0 := (mulVec_zero _).symm
    rcases lt_or_gt_of_ne hμ0 with hμ_neg | hμ_pos
    · exact Or.inl ⟨arrowDiagPrecond₃_neg_one_le_eig hA₁ hA₂ hA₃ hB₁ hB₂ hv heig,
        by rw [hupper0]; exact hμ_neg.le⟩
    · have h1_le : 1 ≤ μ := by
        by_contra! hlt1
        let M₁ := (μ + 1) • A₂ + μ • (B₁ * A₁⁻¹ * B₁ᵀ)
        let M₂ := (μ + 1) • A₃ + μ • (B₂ * A₁⁻¹ * B₂ᵀ)
        have hM₁_pd : M₁.PosDef := PosDef.posSemidef_add
          (posSemidef_smul_of_nonneg hA₂ (by linarith))
          (posDef_smul_of_pos (hB₁.posDef_mul_inv_mul_transpose hA₁) hμ_pos)
        have hM₂_pd : M₂.PosDef := PosDef.posSemidef_add
          (posSemidef_smul_of_nonneg hA₃ (by linarith))
          (posDef_smul_of_pos (hB₂.posDef_mul_inv_mul_transpose hA₁) hμ_pos)
        obtain ⟨h1, h2, h3⟩ := arrowDiagPrecond₃_eig_eqns hA₁ hA₂ hA₃ hB₁ hB₂ heig
        change M₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = B₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h2
        change M₂ *ᵥ (v ∘ Sum.inr) = B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) at h3
        obtain ⟨hu_pos, -, hdot, -, -⟩ := arrowDiagPrecond₃_rayleigh_identity hA₁ hB₁ hB₂
          hM₁_pd.isUnit hM₂_pd.isUnit hv h1 h2 h3
        set x := v ∘ Sum.inl ∘ Sum.inl
        have hnn1 : 0 ≤ (B₁ *ᵥ x) ⬝ᵥ (M₁⁻¹ *ᵥ (B₁ *ᵥ x)) := by
          simpa only [star_trivial] using hM₁_pd.inv.posSemidef.dotProduct_mulVec_nonneg (B₁ *ᵥ x)
        have hnn2 : 0 ≤ (B₂ *ᵥ x) ⬝ᵥ (M₂⁻¹ *ᵥ (B₂ *ᵥ x)) := by
          simpa only [star_trivial] using hM₂_pd.inv.posSemidef.dotProduct_mulVec_nonneg (B₂ *ᵥ x)
        have hpos1 : 0 < (1 - μ) * (CFC.sqrt A₁ *ᵥ x ⬝ᵥ (CFC.sqrt A₁ *ᵥ x)) :=
          mul_pos (by linarith) hu_pos
        linarith
      exact Or.inr ⟨h1_le, arrowDiagPrecond₃_eig_lt_two hA₁ hA₂ hA₃ hB₁ hB₂ hM hv hμ_pos heig⟩

/-- **Complex spectrum enclosure for $(\mathcal{P}_{D,3}^a)^{-1} \mathcal{A}$ (Theorem 9)**:
under the same Definition 2 nonsingularity and full-row-rank hypotheses, every complex eigenvalue is
real and lies in $[-1, (1 - \sqrt{1 + 4\beta^2})/2] \cup [1, 2)$. -/
theorem spectrum_complex_arrowDiagPrecond₃_inv_mul_arrowMatrix
    [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hM : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂).map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      μ ∈ Set.Icc (-1) ((1 - Real.sqrt (1 + 4 * (arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂) ^ 2)) / 2) ∪
        Set.Ico 1 2 := by
  have hP := posDef_arrowDiagPrecond₃ hA₁ hA₂ hA₃ hB₁ hB₂
  have hAs := isSymm_arrowMatrix hA₁.1.isSymm hA₂.1.isSymm hA₃.1.isSymm B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hAs
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl,
    eigenvalue_arrowDiagPrecond₃_inv_mul_arrowMatrix_mem hA₁ hA₂ hA₃ hB₁ hB₂ hM hv heig⟩

private lemma arrowDiagPrecond₃_eig_one_components
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ}
    (hv : ((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v = v) :
    v ∘ Sum.inl ∘ Sum.inr = 0 ∧ v ∘ Sum.inr = 0 ∧
      Matrix.fromRows B₁ B₂ *ᵥ (v ∘ Sum.inl ∘ Sum.inl) = 0 := by
  let P := arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂
  let _ : Invertible P := (posDef_arrowDiagPrecond₃ hA₁ hA₂ hA₃ hB₁ hB₂).isUnit.invertible
  have hAv : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v = P *ᵥ v := by
    calc arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v = (P * (P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂)) *ᵥ v := by
          rw [← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
      _ = P *ᵥ (((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂) *ᵥ v) := by
          rw [mulVec_mulVec]
      _ = P *ᵥ v := by rw [hv]
  rw [eq_vec3 v] at hAv
  simp only [P, arrowMatrix_def, arrowDiagPrecond₃_def, blockDiag₃_def,
    Matrix.fromBlocks3_mulVec_vec3, zero_mulVec, add_zero, zero_add, Matrix.vec3_ext_iff] at hAv
  rcases hAv with ⟨h1, h2, h3⟩
  have hB12 : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) = -(B₂ᵀ *ᵥ (v ∘ Sum.inr)) := by
    have hadd : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) + B₂ᵀ *ᵥ (v ∘ Sum.inr) = 0 := by
      have := congr_arg (fun w ↦ w - A₁ *ᵥ (v ∘ Sum.inl ∘ Sum.inl)) h1
      simpa only [add_sub_cancel_left, sub_self, add_assoc] using this
    exact eq_neg_of_add_eq_zero_left hadd
  have hmem : B₁ᵀ *ᵥ (v ∘ Sum.inl ∘ Sum.inr) ∈
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin :=
    ⟨LinearMap.mem_range_self _ _, -(v ∘ Sum.inr), by
      change B₂ᵀ *ᵥ (-(v ∘ Sum.inr)) = _; rw [mulVec_neg, ← hB12]⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  have hy0 := hB₁.transpose_mulVec_eq_zero_iff.mp hmem
  have hz0 := hB₂.transpose_mulVec_eq_zero_iff.mp (by simpa [hmem] using hB12.symm)
  rw [hy0, mulVec_zero, add_zero] at h2
  rw [hz0, mulVec_zero, add_zero] at h3
  refine ⟨hy0, hz0, ?_⟩
  ext (i | j)
  · simpa using congr_fun h2 i
  · simpa using congr_fun h3 j

/-- **Exact multiplicity of $\lambda = 1$ for $(\mathcal{P}_{D,3}^a)^{-1} \mathcal{A}$
(Theorem 9)**: under $A_1 \succ 0$, $A_2, A_3 \succeq 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, both the geometric multiplicity and the
algebraic multiplicity of `1` equal $n_1 - (n_2 + n_3)$. -/
theorem finrank_eigenspace_arrowDiagPrecond₃_one
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥) :
    let K := (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂
    Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) ∧
      K.charpoly.rootMultiplicity 1 =
        Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by
  dsimp only
  set P := arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂
  set K := P⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂
  have hP := posDef_arrowDiagPrecond₃ hA₁ hA₂ hA₃ hB₁ hB₂
  have hAs := isSymm_arrowMatrix hA₁.1.isSymm hA₂.1.isSymm hA₃.1.isSymm B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hAs
  have hmult := rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian hS hMsym hconj 1
  let B : Matrix (n₂ ⊕ n₃) n₁ ℝ := Matrix.fromRows B₁ B₂
  let _ : Invertible P := hP.isUnit.invertible
  let e : LinearMap.ker B.mulVecLin ≃ₗ[ℝ] Module.End.eigenspace K.mulVecLin 1 :=
    { toFun := fun x ↦ ⟨Matrix.vec3 x.1 0 0, by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        have hBx : B *ᵥ x.1 = 0 := x.2
        have hB₁x : B₁ *ᵥ x.1 = 0 := by ext i; simpa [B] using congr_fun hBx (Sum.inl i)
        have hB₂x : B₂ *ᵥ x.1 = 0 := by ext j; simpa [B] using congr_fun hBx (Sum.inr j)
        have hAv : arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x.1 0 0 =
            P *ᵥ Matrix.vec3 x.1 0 0 := by
          simp only [P, arrowMatrix_def, arrowDiagPrecond₃_def, blockDiag₃_def,
            Matrix.fromBlocks3_mulVec_vec3, hB₁x, hB₂x, zero_mulVec, mulVec_zero, add_zero]
        change K *ᵥ Matrix.vec3 x.1 0 0 = Matrix.vec3 x.1 0 0
        rw [← mulVec_mulVec, hAv, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]⟩
      map_add' := fun _ _ ↦ by ext idx; simp [Matrix.vec3_add_vec3]
      map_smul' := fun _ _ ↦ by ext idx; simp [Matrix.vec3_smul]
      invFun := fun v ↦ ⟨v.1 ∘ Sum.inl ∘ Sum.inl, by
        have hv2 : K *ᵥ v.1 = v.1 := by
          have h := Module.End.mem_eigenspace_iff.mp v.2
          rw [one_smul] at h
          exact h
        exact (arrowDiagPrecond₃_eig_one_components hA₁ hA₂ hA₃ hB₁ hB₂ hdisj hv2).2.2⟩
      left_inv := fun x ↦ by ext i; exact Matrix.vec3_inl_inl x.1 0 0 i
      right_inv := fun v ↦ by
        have hv2 : K *ᵥ v.1 = v.1 := by
          have h := Module.End.mem_eigenspace_iff.mp v.2
          rw [one_smul] at h
          exact h
        obtain ⟨hy0, hz0, _⟩ :=
          arrowDiagPrecond₃_eig_one_components hA₁ hA₂ hA₃ hB₁ hB₂ hdisj hv2
        ext ((i | j) | k)
        exacts [Matrix.vec3_inl_inl (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 i,
          (Matrix.vec3_inl_inr (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 j).trans (congr_fun hy0 j).symm,
          (Matrix.vec3_inr (v.1 ∘ Sum.inl ∘ Sum.inl) 0 0 k).trans (congr_fun hz0 k).symm] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker B.mulVecLin) =
      Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrange_B : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := by
      rw [Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun ℝ (n₂ ⊕ n₃)) (Pi.basisFun ℝ n₁),
        Matrix.toLin_eq_toLin']
      rfl
    have hrange_Bt : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = Bᵀ.rank := by
      rw [Matrix.rank_eq_finrank_range_toLin Bᵀ (Pi.basisFun ℝ n₁) (Pi.basisFun ℝ (n₂ ⊕ n₃)),
        Matrix.toLin_eq_toLin']
      rfl
    have hBt_inj : Function.Injective Bᵀ.mulVecLin :=
      (hasFullRowRank_of_disjoint_range hB₁ hB₂ hdisj).transpose_mulVec_injective
    have hrank_eq : B.rank = Fintype.card n₂ + Fintype.card n₃ := by
      rw [← Matrix.rank_transpose B, ← hrange_Bt, LinearMap.finrank_range_of_inj hBt_inj,
        Module.finrank_pi, Fintype.card_sum]
    rw [hrange_B, hrank_eq, Module.finrank_pi] at hrn
    omega
  have hfin : Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
      Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) := by rw [← e.finrank_eq, hker_dim]
  exact ⟨hfin, hmult.trans hfin⟩

/-- When $n_2 + n_3 < n_1$, `1` is an eigenvalue of $(\mathcal{P}_{D,3}^a)^{-1} \mathcal{A}$
(Theorem 9). -/
theorem hasEigenvalue_arrowDiagPrecond₃_one
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hcard : Fintype.card n₂ + Fintype.card n₃ < Fintype.card n₁) :
    Module.End.HasEigenvalue
      (((arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂).mulVecLin) 1 := by
  have hpos : 0 < Fintype.card n₁ - (Fintype.card n₂ + Fintype.card n₃) :=
    Nat.sub_pos_of_lt hcard
  have hfin := (finrank_eigenspace_arrowDiagPrecond₃_one hA₁ hA₂ hA₃ hB₁ hB₂ hdisj).1
  exact Module.End.hasEigenvalue_iff.mpr fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin; exact hpos.ne hfin

end Theorem9Proofs

/-! ### 3. Joint Non-Degenerate Witness for Theorem 9 -/

section Witness

/-- **Unconditional joint non-degenerate witness for Theorem 9** on `(Fin 3 ⊕ Fin 1) ⊕ Fin 1`:
$A_1 = \mathrm{diag}(2, 3, 5) \succ 0$, $A_2 = \mathrm{diag}(2) \succ 0$,
$A_3 = \mathrm{diag}(3) \succ 0$, non-orthogonal $B_1 = [1, 1, 0]$ and $B_2 = [0, 1, 1]$ with
full row rank, disjoint transposed ranges, $B_1 B_2^T \ne 0$, $0 < \beta$, eigenvalue `1`, and
complex spectrum enclosed in $[-1, (1 - \sqrt{1 + 4\beta^2})/2] \cup [1, 2)$. -/
theorem thm9_nondegenerate_witness :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3]
    let B₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
    let B₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 1]]
    let K := (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂)⁻¹ * arrowMatrix A₁ A₂ A₃ B₁ B₂
    IsS3Arrow A₁ A₂ A₃ B₁ B₂ ∧ A₁.PosDef ∧ A₂.PosDef ∧ A₃.PosDef ∧
      B₁.HasFullRowRank ∧ B₂.HasFullRowRank ∧
      LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ ∧
      B₁ * B₂ᵀ ≠ 0 ∧ (arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂).PosDef ∧
      0 < arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂ ∧
      Module.End.HasEigenvalue K.mulVecLin 1 ∧
      ∀ z ∈ spectrum ℂ (K.map Complex.ofReal), ∃ μ : ℝ, z = (μ : ℂ) ∧
        μ ∈ Set.Icc (-1) ((1 - Real.sqrt (1 + 4 * (arrowPrecond₃Beta A₁ A₂ A₃ B₁ B₂) ^ 2)) / 2) ∪
          Set.Ico 1 2 := by
  intro A₁ A₂ A₃ B₁ B₂ K
  have hA₁ : A₁.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA₂ : A₂.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hA₃ : A₃.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hB₁ : B₁.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    have h0 : B₁ 0 0 * y 0 = 0 := by simpa [mulVec, dotProduct] using congr_fun hy 0
    ext i; fin_cases i; exact (mul_eq_zero.mp h0).resolve_left (by norm_num [B₁])
  have hB₂ : B₂.HasFullRowRank := hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by
    have h0 : B₂ 0 2 * y 0 = 0 := by simpa [mulVec, dotProduct] using congr_fun hy 2
    ext i; fin_cases i; exact (mul_eq_zero.mp h0).resolve_left (by norm_num [B₂])
  have hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro w ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    change B₁ᵀ *ᵥ y₁ = w at hy₁; change B₂ᵀ *ᵥ y₂ = w at hy₂
    have h0 := congr_fun (hy₁.trans hy₂.symm) 0
    have hy₁0 : y₁ = 0 := by
      ext i; fin_cases i
      have h0' : B₁ 0 0 * y₁ 0 = B₂ 0 0 * y₂ 0 := by simpa [mulVec, dotProduct] using h0
      have hB10 : B₁ 0 0 = 1 := by simp [B₁]
      have hB20 : B₂ 0 0 = 0 := by simp [B₂]
      rw [hB10, hB20, one_mul, zero_mul] at h0'
      exact h0'
    rw [← hy₁, hy₁0, mulVec_zero]
  have hnonorth : B₁ * B₂ᵀ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [B₁, B₂, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hS3 : IsS3Arrow A₁ A₂ A₃ B₁ B₂ :=
    isS3Arrow_of_posDef₃_or_disjoint_range hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂
      (Or.inl hA₃)
  exact ⟨hS3,
    hA₁, hA₂, hA₃, hB₁, hB₂, hdisj, hnonorth,
    posDef_arrowDiagPrecond₃ hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂,
    arrowPrecond₃Beta_pos hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂ hdisj,
    hasEigenvalue_arrowDiagPrecond₃_one hA₁ hA₂.posSemidef hA₃.posSemidef hB₁ hB₂ hdisj
      (by simp),
    fun z hz ↦ spectrum_complex_arrowDiagPrecond₃_inv_mul_arrowMatrix hA₁ hA₂.posSemidef
      hA₃.posSemidef hB₁ hB₂ hS3.isUnit_matrix hz⟩

end Witness

end Papers.arxiv_2605_14157
