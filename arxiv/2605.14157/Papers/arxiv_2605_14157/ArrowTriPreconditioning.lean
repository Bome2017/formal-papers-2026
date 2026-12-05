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

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.FieldTheory.Minpoly.Field
public import Papers.arxiv_2605_14157.FactorizationAndInvertibility

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral and Minimal-Polynomial Theory of Block-Arrow Triangular Preconditioners

Formalization of Section 5.1.3 of Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), verified
under standard Lean axioms:

1. **Exact upper block-triangular preconditioner $\mathcal{P}_{T,1}^a$** (Proposition 2, repaired):
   right-preconditioned identity $\mathcal{A}(\mathcal{P}_{T,1}^a)^{-1} = \mathcal{L}_a$,
   $(\mathcal{A}(\mathcal{P}_{T,1}^a)^{-1} - I)^3 = 0$, and exact characterization of when the
   minimal polynomial equals $(\lambda - 1)^3$: this holds if and only if
   `(B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) ≠ 0`, and fails to have degree
   $3$ when this cross-coupling vanishes (e.g., when $B_2 A_1^{-1} B_1^T = 0$, where
   $(\mathcal{A}(\mathcal{P}_{T,1}^a)^{-1} - I)^2 = 0$).
2. **Beik–Benzi upper block-triangular preconditioner $\mathcal{P}_{T,2}^a$** (Beik & Benzi 2018
   Theorem 4.7): invertibility and enclosure of all real and complex eigenvalues in $(0, 1] \subset
   (0, 2)$.

## Main declarations

- `Papers.«arxiv-2605.14157».isUnit_arrowTriPrecond₁`,
  `Papers.«arxiv-2605.14157».arrowMatrix_mul_arrowTriPrecond₁_inv`,
  `Papers.«arxiv-2605.14157».arrowMatrix_mul_arrowTriPrecond₁_inv_sub_one_cube`,
  `Papers.«arxiv-2605.14157».minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_dvd`,
  `Papers.«arxiv-2605.14157».minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_eq_iff`,
  `Papers.«arxiv-2605.14157».arrowMatrix_mul_arrowTriPrecond₁_inv_minpoly_eq_cube`.
- `Papers.«arxiv-2605.14157».isUnit_arrowTriPrecond₂`,
  `Papers.«arxiv-2605.14157».isUnit_arrowTriPrecond₂_of_isUnit_arrowMatrix`,
  `Papers.«arxiv-2605.14157».spectrum_complex_arrowTriPrecond₂_inv`,
  `Papers.«arxiv-2605.14157».eigenvalues_arrowTriPrecond₂_mem_Ioc_zero_one`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 5.1.3
  (lines 1839–1889: $\mathcal{P}_{T,1}^a$ lines 1842–1846, Proposition 2 lines 1850–1852, and
  Beik–Benzi $\mathcal{P}_{T,2}^a$ lines 1872–1888).
- Repaired erratum: Proposition 2 (lines 1850–1852) asserts without qualification that the minimal
  polynomial is $(\lambda - 1)^3$; it equals $(\lambda - 1)^3$ iff
  `(B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) ≠ 0` and fails to have degree
  $3$ when this cross-coupling vanishes. See `Papers/arxiv-2605.14157/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. Section 5.1.3 Proposition 2: Minimal Polynomial of
$\mathcal{A} (\mathcal{P}_{T,1}^a)^{-1}$ -/

section ArrowTriPrecond1

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

/-- Invertibility of the exact upper block-triangular preconditioner $\mathcal{P}_{T,1}^a :=
\mathcal{D}_a \mathcal{L}_a^T$ (Section 5.1.3, lines 1842–1846). -/
theorem isUnit_arrowTriPrecond₁ (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    IsUnit (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂) := by
  rw [arrowTriPrecond₁_def, IsUnit.mul_iff]
  refine ⟨?_, ?_⟩
  · rw [arrowD_def, isUnit_blockDiag₃_iff, IsUnit.neg_iff, IsUnit.neg_iff]
    exact ⟨hA₁, hS₁, hS₂⟩
  · rw [isUnit_iff_isUnit_det, det_transpose, det_arrowL]; exact isUnit_one

/-- Exact right-preconditioned identity $\mathcal{A} (\mathcal{P}_{T,1}^a)^{-1} = \mathcal{L}_a$
(Proposition 2 proof). -/
theorem arrowMatrix_mul_arrowTriPrecond₁_inv (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹ = arrowL A₁ A₂ B₁ B₂ := by
  let _ : Invertible (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂) :=
    (isUnit_arrowTriPrecond₁ hA₁ hS₁ hS₂).invertible
  calc arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹
      = arrowL A₁ A₂ B₁ B₂ * ((arrowD A₁ A₂ A₃ B₁ B₂ * (arrowL A₁ A₂ B₁ B₂)ᵀ) *
          (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹) := by
        rw [arrowMatrix_eq_arrowL_mul_arrowD_mul_transpose hA₁s hA₂s hA₁ hS₁,
          Matrix.mul_assoc (arrowL _ _ _ _), Matrix.mul_assoc (arrowL _ _ _ _)]
    _ = arrowL A₁ A₂ B₁ B₂ := by
        rw [← arrowTriPrecond₁_def, mul_inv_of_invertible, Matrix.mul_one]

/-- Cubic nilpotency $(\mathcal{A} (\mathcal{P}_{T,1}^a)^{-1} - I)^3 = 0$ (Proposition 2). -/
theorem arrowMatrix_mul_arrowTriPrecond₁_inv_sub_one_cube (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    (arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹ - 1) ^ 3 = 0 := by
  rw [arrowMatrix_mul_arrowTriPrecond₁_inv hA₁s hA₂s hA₁ hS₁ hS₂, arrowL_def,
    ← Matrix.fromBlocks3_one]
  simp only [Matrix.fromBlocks3_sub, sub_self, sub_zero, pow_succ, pow_zero, Matrix.one_mul,
    Matrix.fromBlocks3_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks3_zero]

/-- Divisibility of the minimal polynomial by $(\lambda - 1)^3$ (Proposition 2). -/
theorem minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_dvd (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    minpoly ℝ (arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹) ∣
      (Polynomial.X - 1) ^ 3 := by
  refine minpoly.dvd ℝ _ ?_
  simpa only [map_pow, map_sub, aeval_X, map_one] using
    arrowMatrix_mul_arrowTriPrecond₁_inv_sub_one_cube hA₁s hA₂s hA₁ hS₁ hS₂

/-- Exact characterization of when the minimal polynomial of
$\mathcal{A} (\mathcal{P}_{T,1}^a)^{-1}$ equals $(\lambda - 1)^3$ (Proposition 2): this holds
if and only if $(B_2 A_1^{-1} B_1^T) S_{a,1}^{-1} (B_1 A_1^{-1}) \neq 0$. -/
theorem minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_eq_iff (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) :
    minpoly ℝ (arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹) =
        (Polynomial.X - 1) ^ 3 ↔
      (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) ≠ 0 := by
  set T := arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹
  have hT_sq : (T - 1) ^ 2 =
      Matrix.fromBlocks3 0 0 0 0 0 0
        ((B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹)) 0 0 := by
    rw [show T = arrowL A₁ A₂ B₁ B₂ from
        arrowMatrix_mul_arrowTriPrecond₁_inv hA₁s hA₂s hA₁ hS₁ hS₂,
      arrowL_def, ← Matrix.fromBlocks3_one]
    simp only [Matrix.fromBlocks3_sub, sub_self, sub_zero, sq, Matrix.fromBlocks3_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hsq_eq : (T - 1) ^ 2 = 0 ↔
      (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹) = 0 := by
    rw [hT_sq, ← Matrix.fromBlocks3_zero, Matrix.fromBlocks3_ext_iff]; simp
  constructor
  · intro hmin hprod0
    have hdvd2 : minpoly ℝ T ∣ (Polynomial.X - 1) ^ 2 := by
      refine minpoly.dvd ℝ T ?_
      simpa only [map_pow, map_sub, aeval_X, map_one] using hsq_eq.mpr hprod0
    rw [hmin] at hdvd2
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd2 (by
      intro h0
      have h1 : ((Polynomial.X - 1 : ℝ[X]) ^ 2).eval 2 = 0 := by rw [h0, Polynomial.eval_zero]
      norm_num at h1)
    have hXsub1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 := by simp
    have hlc : (Polynomial.X - Polynomial.C (1 : ℝ)).leadingCoeff = 1 :=
      (Polynomial.monic_X_sub_C (1 : ℝ)).leadingCoeff
    have hdeg3 : ((Polynomial.X - 1 : ℝ[X]) ^ 3).natDegree = 3 := by
      rw [hXsub1, Polynomial.natDegree_pow' (by rw [hlc]; norm_num),
        Polynomial.natDegree_X_sub_C, mul_one]
    have hdeg2 : ((Polynomial.X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [hXsub1, Polynomial.natDegree_pow' (by rw [hlc]; norm_num),
        Polynomial.natDegree_X_sub_C, mul_one]
    omega
  · intro hprod_ne
    have hT_sq_ne : (T - 1) ^ 2 ≠ 0 := mt hsq_eq.mp hprod_ne
    have hNontriv : Nontrivial (Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ) :=
      ⟨⟨(T - 1) ^ 2, 0, hT_sq_ne⟩⟩
    have hdvd3 := minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_dvd hA₁s hA₂s hA₁ hS₁ hS₂
    have hmon : (minpoly ℝ T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
    have hprime : Prime (Polynomial.X - 1 : ℝ[X]) := (Polynomial.irreducible_X_sub_C 1).prime
    obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow hprime 3).mp hdvd3
    have heq_p : minpoly ℝ T = (Polynomial.X - 1) ^ k :=
      Polynomial.eq_of_monic_of_associated hmon ((Polynomial.monic_X_sub_C 1).pow k) hassoc
    have hk_eq : k = 3 := by
      by_contra hk_ne
      have hk_le2 : k ≤ 2 := by omega
      have hdvd2 : minpoly ℝ T ∣ (Polynomial.X - 1) ^ 2 := by
        rw [heq_p]; exact pow_dvd_pow (Polynomial.X - 1) hk_le2
      rcases hdvd2 with ⟨q, hq⟩
      have hae : Polynomial.aeval T ((Polynomial.X - 1 : ℝ[X]) ^ 2) = 0 := by
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      exact hT_sq_ne (by simpa only [map_pow, map_sub, aeval_X, map_one] using hae)
    rw [heq_p, hk_eq]

/-- Sufficient condition for Proposition 2: whenever $B_1$ has full row rank and the cross-coupling
$B_2 A_1^{-1} B_1^T$ is nonzero, the minimal polynomial of $\mathcal{A} (\mathcal{P}_{T,1}^a)^{-1}$
is $(\lambda - 1)^3$. -/
theorem arrowMatrix_mul_arrowTriPrecond₁_inv_minpoly_eq_cube (hA₁s : A₁.IsSymm) (hA₂s : A₂.IsSymm)
    (hA₁ : IsUnit A₁) (hB₁ : B₁.HasFullRowRank) (hS₁ : IsUnit (arrowSchur₁ A₁ A₂ B₁))
    (hS₂ : IsUnit (arrowSchur₂ A₁ A₂ A₃ B₁ B₂)) (hcross : B₂ * A₁⁻¹ * B₁ᵀ ≠ 0) :
    minpoly ℝ (arrowMatrix A₁ A₂ A₃ B₁ B₂ * (arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂)⁻¹) =
      (Polynomial.X - 1) ^ 3 := by
  rw [minpoly_arrowMatrix_mul_arrowTriPrecond₁_inv_eq_iff hA₁s hA₂s hA₁ hS₁ hS₂]
  intro h0
  let _ : Invertible A₁ := hA₁.invertible
  let _ : Invertible (arrowSchur₁ A₁ A₂ B₁) := hS₁.invertible
  have h1 : (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁ = 0 := by
    calc (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * B₁
        = ((B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹)) * A₁ := by
          simp only [Matrix.mul_assoc, inv_mul_of_invertible, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  let X : Matrix n₃ n₂ ℝ := (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹
  have h2 : X = 0 := by
    have htr : B₁ᵀ * Xᵀ = 0 := by
      rw [← transpose_mul, show X * B₁ = 0 from h1, transpose_zero]
    have htr0 : Xᵀ = 0 := by
      ext j i
      have hcol : B₁ᵀ *ᵥ (fun k ↦ Xᵀ k i) = 0 := by
        ext r; simpa [mulVec, dotProduct, Matrix.mul_apply] using congr_fun (congr_fun htr r) i
      exact congr_fun (hB₁.transpose_mulVec_eq_zero_iff.mp hcol) j
    calc X = Xᵀᵀ := (transpose_transpose X).symm
      _ = 0 := by rw [htr0, transpose_zero]
  apply hcross
  calc B₂ * A₁⁻¹ * B₁ᵀ = X * arrowSchur₁ A₁ A₂ B₁ := by
        simp only [X, Matrix.mul_assoc (B₂ * A₁⁻¹ * B₁ᵀ), inv_mul_of_invertible, Matrix.mul_one]
    _ = 0 := by rw [h2, Matrix.zero_mul]

end ArrowTriPrecond1

/-! ### 2. Section 5.1.3: Beik–Benzi Upper Block-Triangular Preconditioner $\mathcal{P}_{T,2}^a$ -/

section ArrowTriPrecond2

private lemma posSemidef_cross_arrowSchur₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Finite n₃] [DecidableEq n₁] [DecidableEq n₂] {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₂ n₁ ℝ}
    (B₂ : Matrix n₃ n₁ ℝ) (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) :
    ((B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ 0 B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ)).PosSemidef := by
  cases nonempty_fintype n₃
  have hconj : (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ 0 B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ) =
      (B₁ * A₁⁻¹ * B₂ᵀ)ᴴ * (arrowSchur₁ A₁ 0 B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ) := by
    have hA1s : (A₁⁻¹)ᵀ = A₁⁻¹ := by rw [transpose_nonsing_inv, hA₁.1.isSymm.eq]
    change _ = (B₁ * A₁⁻¹ * B₂ᵀ)ᵀ * (arrowSchur₁ A₁ 0 B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ)
    rw [transpose_mul, transpose_mul, transpose_transpose, hA1s]
    simp only [Matrix.mul_assoc]
  rw [hconj]
  exact (posDef_arrowSchur₁ hA₁ PosSemidef.zero hB₁).inv.posSemidef.conjTranspose_mul_mul_same _

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₃ : Matrix n₃ n₃ ℝ} {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}

private lemma isUnit_arrowTriPrecond₂_of_posDef (hA₁ : A₁.PosDef)
    (hS₁ : (B₁ * A₁⁻¹ * B₁ᵀ).PosDef) (hT₃ : (A₃ + B₂ * A₁⁻¹ * B₂ᵀ).PosDef) :
    IsUnit (arrowTriPrecond₂ A₁ A₃ B₁ B₂) := by
  rw [arrowTriPrecond₂_def, isUnit_iff_isUnit_det, Matrix.det_fromBlocks3_upperTriangular,
    IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨⟨(isUnit_iff_isUnit_det A₁).mp hA₁.isUnit, (isUnit_iff_isUnit_det _).mp hS₁.isUnit.neg⟩,
    (isUnit_iff_isUnit_det _).mp hT₃.isUnit.neg⟩

/-- Invertibility of the Beik–Benzi upper block-triangular preconditioner $\mathcal{P}_{T,2}^a$
when $A_1 \succ 0$, $A_3 \succeq 0$, and $B_1, B_2$ have full row rank. -/
theorem isUnit_arrowTriPrecond₂ (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    IsUnit (arrowTriPrecond₂ A₁ A₃ B₁ B₂) :=
  isUnit_arrowTriPrecond₂_of_posDef hA₁ (hB₁.posDef_mul_inv_mul_transpose hA₁)
    (PosDef.posSemidef_add hA₃ (hB₂.posDef_mul_inv_mul_transpose hA₁))

private lemma posDef_add_mul_transpose_of_isUnit_arrowMatrix (hA₁ : A₁.PosDef)
    (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (arrowMatrix A₁ 0 A₃ B₁ B₂)) :
    (A₃ + B₂ * A₁⁻¹ * B₂ᵀ).PosDef := by
  have hS₂ := (posDef_arrowSchur₂_iff_isUnit_arrowMatrix hA₁ PosSemidef.zero hA₃ hB₁).mpr hM
  have heq : A₃ + B₂ * A₁⁻¹ * B₂ᵀ = arrowSchur₂ A₁ 0 A₃ B₁ B₂ +
      (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ 0 B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ) := by
    rw [arrowSchur₂_def]; abel
  rw [heq]
  exact hS₂.add_posSemidef (posSemidef_cross_arrowSchur₂ B₂ hA₁ hB₁)

/-- Invertibility of $\mathcal{P}_{T,2}^a$ assuming $A_1 \succ 0$, $A_3 \succeq 0$, full row
rank of $B_1$, and invertibility of $\mathcal{A}$. -/
theorem isUnit_arrowTriPrecond₂_of_isUnit_arrowMatrix (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (arrowMatrix A₁ 0 A₃ B₁ B₂)) :
    IsUnit (arrowTriPrecond₂ A₁ A₃ B₁ B₂) :=
  isUnit_arrowTriPrecond₂_of_posDef hA₁ (hB₁.posDef_mul_inv_mul_transpose hA₁)
    (posDef_add_mul_transpose_of_isUnit_arrowMatrix hA₁ hA₃ hB₁ hM)

/-- **Complex spectrum enclosure for $\mathcal{A} (\mathcal{P}_{T,2}^a)^{-1}$ (Beik–Benzi 2018,
Theorem 4.7)**: every complex eigenvalue of $\mathcal{A} (\mathcal{P}_{T,2}^a)^{-1}$ is real
and lies in $(0, 1] \subset (0, 2)$. -/
theorem spectrum_complex_arrowTriPrecond₂_inv (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (arrowMatrix A₁ 0 A₃ B₁ B₂))
    {z : ℂ} (hz : z ∈ spectrum ℂ
      ((arrowMatrix A₁ 0 A₃ B₁ B₂ * (arrowTriPrecond₂ A₁ A₃ B₁ B₂)⁻¹).map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧ μ ∈ Set.Ioc (0 : ℝ) 1 := by
  let M := arrowMatrix A₁ 0 A₃ B₁ B₂
  let P := arrowTriPrecond₂ A₁ A₃ B₁ B₂
  have hP := isUnit_arrowTriPrecond₂_of_isUnit_arrowMatrix hA₁ hA₃ hB₁ hM
  have hS₁ : (B₁ * A₁⁻¹ * B₁ᵀ).PosDef := hB₁.posDef_mul_inv_mul_transpose hA₁
  have hT₃ := posDef_add_mul_transpose_of_isUnit_arrowMatrix hA₁ hA₃ hB₁ hM
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
  rcases hz with ⟨w, hw, heig⟩
  change (M * P⁻¹).map Complex.ofRealHom *ᵥ w = z • w at heig
  rw [Matrix.map_mul (f := Complex.ofRealHom)] at heig
  change (M.map Complex.ofReal * (P⁻¹).map Complex.ofReal) *ᵥ w = z • w at heig
  rw [← Matrix.inv_map_ofReal hP] at heig
  let _ : Invertible (P.map Complex.ofReal) := (Matrix.isUnit_map_ofReal_iff.mpr hP).invertible
  let v := (P.map Complex.ofReal)⁻¹ *ᵥ w
  have hv : v ≠ 0 := fun hv0 ↦ hw <| by
    calc w = P.map Complex.ofReal *ᵥ v := by
          rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
      _ = 0 := by rw [hv0, mulVec_zero]
  have hMv : (M.map Complex.ofReal) *ᵥ v = z • ((P.map Complex.ofReal) *ᵥ v) := by
    calc (M.map Complex.ofReal) *ᵥ v = (M.map Complex.ofReal * (P.map Complex.ofReal)⁻¹) *ᵥ w :=
          mulVec_mulVec _ _ _
      _ = z • ((P.map Complex.ofReal * (P.map Complex.ofReal)⁻¹) *ᵥ w) := by
          rw [heig, mul_inv_of_invertible, one_mulVec]
      _ = z • ((P.map Complex.ofReal) *ᵥ v) := by rw [mulVec_mulVec]
  by_cases hz1 : z = 1
  · exact ⟨1, hz1, zero_lt_one, le_rfl⟩
  have hz0 : z ≠ 0 := fun h0 ↦
    hv <| mulVec_injective_of_isUnit (Matrix.isUnit_map_ofReal_iff.mpr hM) <| by
      rw [hMv, h0, zero_smul, mulVec_zero]
  have h1mz : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  set x : n₁ → ℂ := v ∘ Sum.inl ∘ Sum.inl
  set y : n₂ → ℂ := v ∘ Sum.inl ∘ Sum.inr
  set u : n₃ → ℂ := v ∘ Sum.inr
  rw [eq_vec3 v] at hv hMv
  have hMmap : M.map Complex.ofReal = Matrix.fromBlocks3 (A₁.map Complex.ofReal)
      (B₁ᵀ.map Complex.ofReal) (B₂ᵀ.map Complex.ofReal) (B₁.map Complex.ofReal) 0 0
      (B₂.map Complex.ofReal) 0 (-(A₃.map Complex.ofReal)) := by
    ext ((i | j) | k) ((i' | j') | k') <;> simp [M, arrowMatrix_def]
  have hPmap : P.map Complex.ofReal = Matrix.fromBlocks3 (A₁.map Complex.ofReal)
      (B₁ᵀ.map Complex.ofReal) (B₂ᵀ.map Complex.ofReal) 0
      (-((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal)) (-((B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal)) 0 0
      (-((A₃ + B₂ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal)) := by
    ext ((i | j) | k) ((i' | j') | k') <;> simp [P, arrowTriPrecond₂_def]
  rw [hMmap, hPmap, Matrix.fromBlocks3_mulVec_vec3, Matrix.fromBlocks3_mulVec_vec3,
    Matrix.vec3_smul, Matrix.vec3_ext_iff] at hMv
  simp only [zero_mulVec, add_zero, zero_add, neg_mulVec] at hMv
  rcases hMv with ⟨hr1, hr2, hr3⟩
  let _ : Invertible (A₁.map Complex.ofReal) :=
    (Matrix.isUnit_map_ofReal_iff.mpr hA₁.isUnit).invertible
  let _ : Invertible ((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal) :=
    (Matrix.isUnit_map_ofReal_iff.mpr hS₁.isUnit).invertible
  have hr1_zero : A₁.map Complex.ofReal *ᵥ x + B₁ᵀ.map Complex.ofReal *ᵥ y +
      B₂ᵀ.map Complex.ofReal *ᵥ u = 0 :=
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, sub_eq_zero]; exact hr1)).resolve_left h1mz
  have hx_eq : x = -(A₁⁻¹.map Complex.ofReal *ᵥ (B₁ᵀ.map Complex.ofReal *ᵥ y)) -
      A₁⁻¹.map Complex.ofReal *ᵥ (B₂ᵀ.map Complex.ofReal *ᵥ u) := by
    have hAx : A₁.map Complex.ofReal *ᵥ x =
        -(B₁ᵀ.map Complex.ofReal *ᵥ y) - B₂ᵀ.map Complex.ofReal *ᵥ u := by
      linear_combination eq_neg_of_add_eq_zero_left hr1_zero
    calc x = A₁⁻¹.map Complex.ofReal *ᵥ (A₁.map Complex.ofReal *ᵥ x) := by
          rw [mulVec_mulVec, ← Matrix.inv_map_ofReal hA₁.isUnit, inv_mul_of_invertible, one_mulVec]
      _ = _ := by rw [hAx, mulVec_sub, mulVec_neg]
  have hB1x : B₁.map Complex.ofReal *ᵥ x =
      -((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal *ᵥ y) -
        (B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u := by
    rw [hx_eq, mulVec_sub, mulVec_neg, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    change -((B₁.map Complex.ofRealHom * A₁⁻¹.map Complex.ofRealHom *
        B₁ᵀ.map Complex.ofRealHom) *ᵥ y) -
        ((B₁.map Complex.ofRealHom * A₁⁻¹.map Complex.ofRealHom *
          B₂ᵀ.map Complex.ofRealHom) *ᵥ u) =
      -((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofRealHom *ᵥ y) -
        (B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofRealHom *ᵥ u
    simp only [← Matrix.map_mul (f := Complex.ofRealHom)]
  have hr2_zero : -((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal *ᵥ y) -
      (B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u = 0 := by
    rw [hB1x] at hr2
    exact (smul_eq_zero.mp (by
      rw [sub_smul, one_smul, sub_eq_zero]; simpa only [sub_eq_add_neg] using hr2)).resolve_left
      h1mz
  have hy_eq : y = -((B₁ * A₁⁻¹ * B₁ᵀ)⁻¹.map Complex.ofReal *ᵥ
      ((B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u)) := by
    have hSy : (B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal *ᵥ y =
        -((B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u) := by linear_combination -hr2_zero
    calc y = (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹.map Complex.ofReal *ᵥ
          ((B₁ * A₁⁻¹ * B₁ᵀ).map Complex.ofReal *ᵥ y) := by
          rw [mulVec_mulVec, ← Matrix.inv_map_ofReal hS₁.isUnit, inv_mul_of_invertible, one_mulVec]
      _ = _ := by rw [hSy, mulVec_neg]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv <| by
    have hy0 : y = 0 := by rw [hy_eq, hu0, mulVec_zero, mulVec_zero, neg_zero]
    have hx0 : x = 0 := by
      rw [hx_eq, hy0, hu0, mulVec_zero, mulVec_zero, mulVec_zero, mulVec_zero, neg_zero, sub_zero]
    change Matrix.vec3 x y u = 0
    rw [hx0, hy0, hu0, Matrix.vec3_zero]
  have hB2x : B₂.map Complex.ofReal *ᵥ x =
      -((arrowSchur₂ A₁ 0 A₃ B₁ B₂ - A₃).map Complex.ofReal *ᵥ u) := by
    have hmat : B₂ * A₁⁻¹ * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * A₁⁻¹ * B₂ᵀ -
        B₂ * A₁⁻¹ * B₂ᵀ = -(arrowSchur₂ A₁ 0 A₃ B₁ B₂ - A₃) := by
      rw [arrowSchur₂_def, arrowSchur₁_def, zero_add]
      simp only [← Matrix.mul_assoc]
      abel
    rw [hx_eq, hy_eq]
    simp only [mulVec_sub, mulVec_neg, neg_neg, mulVec_mulVec]
    change (B₂.map Complex.ofRealHom * (A₁⁻¹.map Complex.ofRealHom *
        (B₁ᵀ.map Complex.ofRealHom * ((B₁ * A₁⁻¹ * B₁ᵀ)⁻¹.map Complex.ofRealHom *
        (B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofRealHom)))) *ᵥ u -
        (B₂.map Complex.ofRealHom * (A₁⁻¹.map Complex.ofRealHom *
          B₂ᵀ.map Complex.ofRealHom)) *ᵥ u =
      -((arrowSchur₂ A₁ 0 A₃ B₁ B₂ - A₃).map Complex.ofReal *ᵥ u)
    simp only [← Matrix.map_mul (f := Complex.ofRealHom), ← Matrix.mul_assoc]
    change (B₂ * A₁⁻¹ * B₁ᵀ * (B₁ * A₁⁻¹ * B₁ᵀ)⁻¹ * B₁ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u -
        (B₂ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u = _
    rw [← sub_mulVec, ← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, hmat,
      Matrix.map_neg Complex.ofReal Complex.ofReal_neg, neg_mulVec]
  have hge_eq : (arrowSchur₂ A₁ 0 A₃ B₁ B₂).map Complex.ofReal *ᵥ u =
      z • ((A₃ + B₂ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u) := by
    have hB2x_sub : B₂.map Complex.ofReal *ᵥ x + -(A₃.map Complex.ofReal *ᵥ u) =
        -((arrowSchur₂ A₁ 0 A₃ B₁ B₂).map Complex.ofReal *ᵥ u) := by
      rw [hB2x, ← neg_mulVec, ← neg_mulVec, ← add_mulVec,
        ← Matrix.map_neg Complex.ofReal Complex.ofReal_neg,
        ← Matrix.map_neg Complex.ofReal Complex.ofReal_neg,
        ← Matrix.map_add Complex.ofReal Complex.ofReal_add]
      have hneg : -(arrowSchur₂ A₁ 0 A₃ B₁ B₂ - A₃) + -A₃ = -(arrowSchur₂ A₁ 0 A₃ B₁ B₂) := by
        abel
      rw [hneg, Matrix.map_neg Complex.ofReal Complex.ofReal_neg, neg_mulVec]
    change B₂.map Complex.ofReal *ᵥ x + -(A₃.map Complex.ofReal *ᵥ u) =
      z • -((A₃ + B₂ * A₁⁻¹ * B₂ᵀ).map Complex.ofReal *ᵥ u) at hr3
    rw [hB2x_sub] at hr3
    exact neg_inj.mp (by simpa only [smul_neg] using hr3)
  let Q₁ := arrowSchur₂ A₁ 0 A₃ B₁ B₂
  let Q₂ := A₃ + B₂ * A₁⁻¹ * B₂ᵀ
  have hQ1_psd : Q₁.PosSemidef := posSemidef_arrowSchur₂ B₂ hA₁ PosSemidef.zero hA₃ hB₁
  have hQ1_le_Q2 : Q₁ ≤ Q₂ := by
    rw [Matrix.le_iff]
    have hdiff : Q₂ - Q₁ = (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ 0 B₁)⁻¹ *
        (B₁ * A₁⁻¹ * B₂ᵀ) := by
      simp only [Q₁, Q₂, arrowSchur₂_def, arrowSchur₁_def, zero_add]; abel
    exact hdiff ▸ posSemidef_cross_arrowSchur₂ B₂ hA₁ hB₁
  have hr₁_nn : 0 ≤ Matrix.complexQuadForm Q₁ u := hQ1_psd.complexQuadForm_nonneg u
  have hr₂_pos : 0 < Matrix.complexQuadForm Q₂ u := hT₃.complexQuadForm_pos hu_ne
  have hr₁_le_r₂ : Matrix.complexQuadForm Q₁ u ≤ Matrix.complexQuadForm Q₂ u := by
    rw [hQ1_psd.isHermitian.isSymm.complexQuadForm_eq_re_im_sum u,
      hT₃.1.isSymm.complexQuadForm_eq_re_im_sum u]
    have hla := (Matrix.le_iff.mp hQ1_le_Q2).dotProduct_mulVec_nonneg (fun i ↦ (u i).re)
    have hlb := (Matrix.le_iff.mp hQ1_le_Q2).dotProduct_mulVec_nonneg (fun i ↦ (u i).im)
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at hla hlb
    linarith
  have hdotC : star u ⬝ᵥ (Q₁.map Complex.ofReal *ᵥ u) =
      z * (star u ⬝ᵥ (Q₂.map Complex.ofReal *ᵥ u)) := by
    rw [hge_eq, dotProduct_smul, smul_eq_mul]
  rw [hQ1_psd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal u,
    hT₃.1.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal u] at hdotC
  have hz_eq : z = ((Matrix.complexQuadForm Q₁ u / Matrix.complexQuadForm Q₂ u : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hr₂_pos.ne')).mpr hdotC.symm
  have hr₁_ne : Matrix.complexQuadForm Q₁ u ≠ 0 := fun hr10 ↦
    hz0 <| by rw [hz_eq, hr10, zero_div, Complex.ofReal_zero]
  exact ⟨Matrix.complexQuadForm Q₁ u / Matrix.complexQuadForm Q₂ u, hz_eq,
    div_pos (lt_of_le_of_ne hr₁_nn hr₁_ne.symm) hr₂_pos, (div_le_one hr₂_pos).mpr hr₁_le_r₂⟩

/-- **Real eigenvalue enclosure for $\mathcal{A} (\mathcal{P}_{T,2}^a)^{-1}$ (Beik–Benzi 2018,
Theorem 4.7)**: every real eigenvalue lies in $(0, 1] \subset (0, 2)$. -/
theorem eigenvalues_arrowTriPrecond₂_mem_Ioc_zero_one (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hM : IsUnit (arrowMatrix A₁ 0 A₃ B₁ B₂))
    {μ : ℝ} {v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ} (hv : v ≠ 0)
    (heig : (arrowMatrix A₁ 0 A₃ B₁ B₂ * (arrowTriPrecond₂ A₁ A₃ B₁ B₂)⁻¹) *ᵥ v = μ • v) :
    μ ∈ Set.Ioc (0 : ℝ) 1 ∧ μ ∈ Set.Ioo (0 : ℝ) 2 := by
  let K := arrowMatrix A₁ 0 A₃ B₁ B₂ * (arrowTriPrecond₂ A₁ A₃ B₁ B₂)⁻¹
  have hmemC : (μ : ℂ) ∈ spectrum ℂ (K.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ v, fun h0 ↦ hv (by
      ext i; exact Complex.ofReal_injective (congr_fun h0 i)), ?_⟩
    ext i
    have hi := congr_arg Complex.ofReal (congr_fun heig i)
    simpa only [K, mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨μ', hμ'_eq, hmem⟩ := spectrum_complex_arrowTriPrecond₂_inv hA₁ hA₃ hB₁ hM hmemC
  rw [Complex.ofReal_injective hμ'_eq]
  exact ⟨hmem, hmem.1, hmem.2.trans_lt (by norm_num)⟩

end ArrowTriPrecond2

end Papers.arxiv_2605_14157
