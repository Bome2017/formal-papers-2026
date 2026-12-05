module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.Defs
import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fractional-Difference Operators, Penalized Least-Squares Minimizers, and Rank Perturbations

This module establishes the algebraic, spectral, optimization, and rank-perturbation properties of
the finite-sequence fractional summation and differencing operators, the penalized least-squares
and weighted least-squares trend estimators, and the Mallows and local-linear parameter-selection
criteria, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.fracKernel_eq_cesaroKernel`, `fracMatrix_mulVec`, `Smat_mulVec`:
  identification of the fractional binomial kernel with `DiscreteFractional.cesaroKernel` and
  matrix representation of `fracOp`.
- `Papers.arxiv_2609_06727.fracMatrix_zero`, `fracOp_zero`, `fracMatrix_mul`, `fracOp_comp`,
  `Smat_mul_fracMatrix`, `fracMatrix_mul_Smat`, `fracOp_neg_leftInverse`,
  `fracOp_neg_rightInverse`: identity, Chu-Vandermonde semigroup, and two-sided inverse laws.
- `Papers.arxiv_2609_06727.penalizedObj_eq_quadForm`, `posDef_one_add_smul_Sbar_gram`,
  `posDef_one_add_smul_Smat_gram`, `posDef_hatMatrix`, `isSymm_hatMatrix`,
  `hatMatrix_mul_one_add`, `one_add_mul_hatMatrix`, `penalizedObj_hatMatrix_le`,
  `penalizedObj_eq_min_iff`: positive definiteness of the smoother and unique minimization of the
  penalized least-squares objective.
- `Papers.arxiv_2609_06727.Sbar_mulVec_mu1Term`, `Sbar_mul_fracMatrix_apply`,
  `Sbar_mul_fracMatrix_mul_transpose`, `hatMatrix_mulVec_trend_sub`,
  `rank_Smat_gram_sub_Sbar_gram_le`, `rank_hatMatrix_sq_sub_Smat_resolvent_sq_le`,
  `rank_bias_resolvent_diff_le`: annihilation of the initial-condition trend component, truncated
  right-inverse identity, conditional bias formula, and low-rank resolvent bounds.
- `Papers.arxiv_2609_06727.wlsObj_wlsEstimator_le`, `wlsObj_eq_min_iff`,
  `weightedMSE_bounds_of_posDef`, `exists_mallowsCriterion_minimizer`,
  `exists_mallowsZeroFreqCriterion_minimizer`, `exists_localLinearObj_minimizer`: weighted
  least-squares optimality, eigenvalue equivalence of weighted mean squared error, and existence
  of Mallows grid and local-linear minimizers.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 2: `\label{eq_definitionoperator}`, `\label{eq_mu1part}`.
- Section 3: `\label{rem_generalizationweighted}`, `\label{rmk_tecnihcalwls}`.
- Section 4: `\label{eq_selectioncriterion}`, local-linear step (1).
- Appendix B.2: `manu.tex` L2119--2126 and L2219--2263.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Finset Matrix
open scoped Real

/-! ### 1. Kernel and Matrix Representation -/

/-- The fractional binomial kernel `(-1)^k * C(-d, k)` coincides with the Cesaro kernel
`DiscreteFractional.cesaroKernel d k` for every real order `d` and lag `k`. -/
theorem fracKernel_eq_cesaroKernel (d : ℝ) (k : ℕ) :
    fracKernel d k = DiscreteFractional.cesaroKernel d k := by
  have h := Ring.choose_neg' d k
  have hz : (Int.negOnePow k • Ring.multichoose d k : ℝ) =
      (-1 : ℝ) ^ k * DiscreteFractional.cesaroKernel d k := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
      DiscreteFractional.cesaroKernel_apply]
  rw [fracKernel_apply, h, hz, ← mul_assoc, ← mul_pow]
  simp

/-- Matrix-vector multiplication by `fracMatrix n d` computes the fractional operator `fracOp d`. -/
theorem fracMatrix_mulVec {n : ℕ} (d : ℝ) (z : Fin n → ℝ) :
    fracMatrix n d *ᵥ z = fracOp d z := by
  ext t; simp [Matrix.mulVec, dotProduct]

/-- Matrix-vector multiplication by `Smat n d` computes the fractional difference `fracOp (-d)`. -/
theorem Smat_mulVec {n : ℕ} (d : ℝ) (z : Fin n → ℝ) :
    Smat n d *ᵥ z = fracOp (-d) z := by
  rw [Smat_def, fracMatrix_mulVec]

/-- Additivity of the finite-sequence fractional operator `fracOp d`. -/
theorem fracOp_add {n : ℕ} (d : ℝ) (y z : Fin n → ℝ) :
    fracOp d (y + z) = fracOp d y + fracOp d z := by
  rw [← fracMatrix_mulVec, ← fracMatrix_mulVec, ← fracMatrix_mulVec, Matrix.mulVec_add]

/-- Scalar homogeneity of the finite-sequence fractional operator `fracOp d`. -/
theorem fracOp_smul {n : ℕ} (d c : ℝ) (z : Fin n → ℝ) :
    fracOp d (c • z) = c • fracOp d z := by
  rw [← fracMatrix_mulVec, ← fracMatrix_mulVec, Matrix.mulVec_smul]

/-! ### 2. Semigroup and Two-Sided Inverse Laws -/

/-- At order `0`, `fracMatrix n 0` equals the `n × n` identity matrix. -/
@[simp]
theorem fracMatrix_zero (n : ℕ) : fracMatrix n 0 = 1 := by
  ext t j
  rw [fracMatrix_apply, Matrix.one_apply, fracKernel_eq_cesaroKernel,
    DiscreteFractional.cesaroKernel_zero_left]
  by_cases hjt : j ≤ t
  · simp only [hjt, ↓reduceIte]
    by_cases hsub : t.1 - j.1 = 0
    · have htj : t = j := Fin.ext (by omega)
      subst htj; simp
    · have htj : t ≠ j := fun h ↦ hsub (by subst h; simp)
      simp [hsub, htj]
  · have htj : t ≠ j := fun h ↦ hjt (by subst h; exact le_rfl)
    simp [hjt, htj]

/-- At order `0`, `fracOp 0` is the identity map on `Fin n → ℝ`. -/
@[simp]
theorem fracOp_zero {n : ℕ} (z : Fin n → ℝ) : fracOp 0 z = z := by
  rw [← fracMatrix_mulVec, fracMatrix_zero, Matrix.one_mulVec]

/-- Semigroup law for fractional operator matrices:
`fracMatrix n α * fracMatrix n β = fracMatrix n (α + β)` for all real orders `α, β`. -/
theorem fracMatrix_mul (n : ℕ) (α β : ℝ) :
    fracMatrix n α * fracMatrix n β = fracMatrix n (α + β) := by
  ext t j
  rw [Matrix.mul_apply, fracMatrix_apply]
  by_cases hjt : j ≤ t
  · simp only [hjt, ↓reduceIte]
    have hfilter :
        (∑ k : Fin n, fracMatrix n α t k * fracMatrix n β k j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j ≤ k ∧ k ≤ t),
            fracKernel α (t.1 - k.1) * fracKernel β (k.1 - j.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [fracMatrix_apply]
      by_cases hkt : k ≤ t <;> by_cases hjk : j ≤ k <;> simp [hkt, hjk]
    rw [hfilter]
    have hbij :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j ≤ k ∧ k ≤ t),
            fracKernel α (t.1 - k.1) * fracKernel β (k.1 - j.1)) =
          ∑ s ∈ Finset.range (t.1 - j.1 + 1),
            DiscreteFractional.cesaroKernel α (t.1 - j.1 - s) *
              DiscreteFractional.cesaroKernel β s := by
      refine Finset.sum_bij (fun k _ ↦ k.1 - j.1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk₁ hk₂
        exact Fin.ext (by omega)
      · intro s hs
        rw [Finset.mem_range] at hs
        have hlt : j.1 + s < n := by have := t.2; have : j.1 ≤ t.1 := hjt; omega
        refine ⟨⟨j.1 + s, hlt⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        have : j.1 ≤ t.1 := hjt; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
        have hsub : t.1 - j.1 - (k.1 - j.1) = t.1 - k.1 := by omega
        rw [hsub, fracKernel_eq_cesaroKernel, fracKernel_eq_cesaroKernel]
    rw [hbij, DiscreteFractional.sum_range_cesaroKernel_mul, fracKernel_eq_cesaroKernel]
  · simp only [hjt, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [fracMatrix_apply]
    by_cases hkt : k ≤ t
    · have hjk : ¬ j ≤ k := fun h ↦ hjt (le_trans h hkt)
      simp [hkt, hjk]
    · simp [hkt]

/-- Semigroup composition law `fracOp α (fracOp β z) = fracOp (α + β) z` for all `α, β : ℝ`. -/
theorem fracOp_comp {n : ℕ} (α β : ℝ) (z : Fin n → ℝ) :
    fracOp α (fracOp β z) = fracOp (α + β) z := by
  rw [← fracMatrix_mulVec, ← fracMatrix_mulVec, Matrix.mulVec_mulVec, fracMatrix_mul,
    fracMatrix_mulVec]

/-- Left inverse relation `Smat n d * fracMatrix n d = 1`. -/
@[simp]
theorem Smat_mul_fracMatrix (n : ℕ) (d : ℝ) : Smat n d * fracMatrix n d = 1 := by
  rw [Smat_def, fracMatrix_mul, neg_add_cancel, fracMatrix_zero]

/-- Right inverse relation `fracMatrix n d * Smat n d = 1`. -/
@[simp]
theorem fracMatrix_mul_Smat (n : ℕ) (d : ℝ) : fracMatrix n d * Smat n d = 1 := by
  rw [Smat_def, fracMatrix_mul, add_neg_cancel, fracMatrix_zero]

/-- Left inverse law `fracOp (-d) (fracOp d z) = z` for fractional differencing and summation. -/
@[simp]
theorem fracOp_neg_leftInverse {n : ℕ} (d : ℝ) (z : Fin n → ℝ) :
    fracOp (-d) (fracOp d z) = z := by
  rw [fracOp_comp, neg_add_cancel, fracOp_zero]

/-- Right inverse law `fracOp d (fracOp (-d) z) = z` for fractional summation and differencing. -/
@[simp]
theorem fracOp_neg_rightInverse {n : ℕ} (d : ℝ) (z : Fin n → ℝ) :
    fracOp d (fracOp (-d) z) = z := by
  rw [fracOp_comp, add_neg_cancel, fracOp_zero]

/-! ### 3. Penalized Least-Squares Minimizer and Smoother Properties -/

private lemma sum_sq_eq_dotProduct {m : Type*} [Fintype m] (v : m → ℝ) :
    (∑ i : m, v i ^ 2) = dotProduct v v := by
  simp [dotProduct, sq]

private lemma dotProduct_mulVec_self_eq_gram {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (v : k → ℝ) :
    dotProduct (A *ᵥ v) (A *ᵥ v) = dotProduct v ((Aᵀ * A) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm]

/-- Quadratic-form representation of the penalized least-squares objective `penalizedObj`. -/
theorem penalizedObj_eq_quadForm {n : ℕ} (ν d : ℝ) (y μ : Fin n → ℝ) :
    penalizedObj ν d y μ =
      dotProduct (y - μ) (y - μ) + ν * dotProduct μ (((Sbar n d)ᵀ * Sbar n d) *ᵥ μ) := by
  rw [penalizedObj_def]
  have h1 : (∑ t : Fin n, (y t - μ t) ^ 2) = dotProduct (y - μ) (y - μ) := by
    simpa only [Pi.sub_apply] using sum_sq_eq_dotProduct (y - μ)
  rw [h1, sum_sq_eq_dotProduct, dotProduct_mulVec_self_eq_gram]

private lemma isSymm_of_isHermitian {m : Type*} {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    M.IsSymm := by
  have h := hM.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma posSemidef_smul_gram {m : Type*} [Fintype m] {n : ℕ}
    (A : Matrix m (Fin n) ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    (ν • (Aᵀ * A)).PosSemidef := by
  have hgram : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact hgram.smul hν

private lemma posDef_add_smul_gram {m : Type*} [Fintype m] {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (A : Matrix m (Fin n) ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) :
    (R + ν • (Aᵀ * A)).PosDef :=
  hR.add_posSemidef (posSemidef_smul_gram A hν)

/-- Positive definiteness of `I + ν (S^{(r-1)})ᵀ S^{(r-1)}` for every `ν ≥ 0`. -/
theorem posDef_one_add_smul_Sbar_gram (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (1 + ν • ((Sbar n d)ᵀ * Sbar n d)).PosDef :=
  posDef_add_smul_gram Matrix.PosDef.one (Sbar n d) hν

/-- Positive definiteness of `I + ν Sᵀ S` for every `ν ≥ 0`. -/
theorem posDef_one_add_smul_Smat_gram (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (1 + ν • ((Smat n d)ᵀ * Smat n d)).PosDef :=
  posDef_add_smul_gram Matrix.PosDef.one (Smat n d) hν

/-- Positive definiteness of the smoother matrix `hatMatrix n ν d` for `ν ≥ 0`. -/
theorem posDef_hatMatrix (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (hatMatrix n ν d).PosDef := by
  rw [hatMatrix_def]; exact (posDef_one_add_smul_Sbar_gram n hν d).inv

/-- Symmetry of the smoother matrix `hatMatrix n ν d` for `ν ≥ 0`. -/
theorem isSymm_hatMatrix (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (hatMatrix n ν d).IsSymm :=
  isSymm_of_isHermitian (posDef_hatMatrix n hν d).isHermitian

/-- Right-inverse identity `hatMatrix n ν d * (1 + ν • ((Sbar n d)ᵀ * Sbar n d)) = 1`. -/
theorem hatMatrix_mul_one_add (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    hatMatrix n ν d * (1 + ν • ((Sbar n d)ᵀ * Sbar n d)) = 1 := by
  rw [hatMatrix_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_Sbar_gram n hν d).isUnit)

/-- Left-inverse identity `(1 + ν • ((Sbar n d)ᵀ * Sbar n d)) * hatMatrix n ν d = 1`. -/
theorem one_add_mul_hatMatrix (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (1 + ν • ((Sbar n d)ᵀ * Sbar n d)) * hatMatrix n ν d = 1 := by
  rw [hatMatrix_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_Sbar_gram n hν d).isUnit)

private lemma symm_dotProduct_mulVec {k : Type*} [Fintype k] {M : Matrix k k ℝ}
    (hM : M.IsHermitian) (u v : k → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
  have hT : Mᵀ = M := isSymm_of_isHermitian hM
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
  exact dotProduct_comm (M *ᵥ u) v

private lemma quad_diff_expand {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (z δ : Fin n → ℝ) :
    dotProduct (z - δ) (A *ᵥ (z - δ)) =
      dotProduct z (A *ᵥ z) - 2 * dotProduct δ (A *ᵥ z) + dotProduct δ (A *ᵥ δ) := by
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    symm_dotProduct_mulVec hA z δ]
  ring

private lemma quad_penalized_decomp {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : IsUnit (A + B)) (y μ : Fin n → ℝ) :
    let μHat := (A + B)⁻¹ *ᵥ (A *ᵥ y)
    dotProduct (y - μ) (A *ᵥ (y - μ)) + dotProduct μ (B *ᵥ μ) =
      (dotProduct (y - μHat) (A *ᵥ (y - μHat)) + dotProduct μHat (B *ᵥ μHat)) +
        dotProduct (μ - μHat) ((A + B) *ᵥ (μ - μHat)) := by
  intro μHat
  set δ := μ - μHat
  have hμ : μ = μHat + δ := (add_sub_cancel μHat μ).symm
  have hyμ : y - μ = (y - μHat) - δ := by ext i; simp only [Pi.sub_apply, δ]; ring
  have hsol : (A + B) *ᵥ μHat = A *ᵥ y := by
    dsimp [μHat]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB), Matrix.one_mulVec]
  have hlin : B *ᵥ μHat - A *ᵥ (y - μHat) = 0 := by
    rw [Matrix.mulVec_sub, sub_sub_eq_add_sub]
    have hadd : B *ᵥ μHat + A *ᵥ μHat = (A + B) *ᵥ μHat := by rw [Matrix.add_mulVec, add_comm]
    rw [hadd, hsol, sub_self]
  have h1 := quad_diff_expand hA (y - μHat) δ
  have h2 : dotProduct (μHat + δ) (B *ᵥ (μHat + δ)) =
      dotProduct μHat (B *ᵥ μHat) + 2 * dotProduct δ (B *ᵥ μHat) + dotProduct δ (B *ᵥ δ) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      symm_dotProduct_mulVec hB μHat δ]
    ring
  have hcross : dotProduct δ (B *ᵥ μHat) - dotProduct δ (A *ᵥ (y - μHat)) = 0 := by
    rw [← dotProduct_sub, hlin, dotProduct_zero]
  have hBμ : dotProduct μ (B *ᵥ μ) = dotProduct (μHat + δ) (B *ᵥ (μHat + δ)) := by rw [← hμ]
  rw [hyμ, hBμ, h1, h2, Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Global optimality of `hatMatrix n ν d *ᵥ y` for `penalizedObj ν d y` when `ν ≥ 0`. -/
theorem penalizedObj_hatMatrix_le {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) (y μ : Fin n → ℝ) :
    penalizedObj ν d y (hatMatrix n ν d *ᵥ y) ≤ penalizedObj ν d y μ := by
  have hPD := posDef_one_add_smul_Sbar_gram n hν d
  have hB := (posSemidef_smul_gram (Sbar n d) hν).isHermitian
  have hdecomp := quad_penalized_decomp (A := (1 : Matrix (Fin n) (Fin n) ℝ))
    Matrix.isHermitian_one hB hPD.isUnit y μ
  simp only [Matrix.one_mulVec, ← hatMatrix_def, Matrix.smul_mulVec] at hdecomp
  rw [penalizedObj_eq_quadForm, penalizedObj_eq_quadForm]
  have hnonneg : 0 ≤ dotProduct (μ - hatMatrix n ν d *ᵥ y)
      ((1 + ν • ((Sbar n d)ᵀ * Sbar n d)) *ᵥ (μ - hatMatrix n ν d *ᵥ y)) := by
    simpa using hPD.posSemidef.re_dotProduct_nonneg (μ - hatMatrix n ν d *ᵥ y)
  have hsmul : ∀ v : Fin n → ℝ,
      ν * dotProduct v (((Sbar n d)ᵀ * Sbar n d) *ᵥ v) =
        dotProduct v (ν • (((Sbar n d)ᵀ * Sbar n d) *ᵥ v)) := fun v ↦ by simp [dotProduct_smul]
  rw [hsmul, hsmul]; linarith

/-- Uniqueness of the global minimizer `hatMatrix n ν d *ᵥ y` of `penalizedObj ν d y` (`ν ≥ 0`). -/
theorem penalizedObj_eq_min_iff {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) (y μ : Fin n → ℝ) :
    penalizedObj ν d y μ = penalizedObj ν d y (hatMatrix n ν d *ᵥ y) ↔
      μ = hatMatrix n ν d *ᵥ y := by
  constructor
  · intro heq
    have hPD := posDef_one_add_smul_Sbar_gram n hν d
    have hB := (posSemidef_smul_gram (Sbar n d) hν).isHermitian
    have hdecomp := quad_penalized_decomp (A := (1 : Matrix (Fin n) (Fin n) ℝ))
      Matrix.isHermitian_one hB hPD.isUnit y μ
    simp only [Matrix.one_mulVec, ← hatMatrix_def, Matrix.smul_mulVec] at hdecomp
    have hsmul : ∀ v : Fin n → ℝ,
        ν * dotProduct v (((Sbar n d)ᵀ * Sbar n d) *ᵥ v) =
          dotProduct v (ν • (((Sbar n d)ᵀ * Sbar n d) *ᵥ v)) := fun v ↦ by simp [dotProduct_smul]
    rw [penalizedObj_eq_quadForm, penalizedObj_eq_quadForm, hsmul, hsmul] at heq
    have hzero : dotProduct (μ - hatMatrix n ν d *ᵥ y)
        ((1 + ν • ((Sbar n d)ᵀ * Sbar n d)) *ᵥ (μ - hatMatrix n ν d *ᵥ y)) = 0 := by linarith
    by_contra! hne
    have hpos := hPD.re_dotProduct_pos (sub_ne_zero.mpr hne)
    simp at hpos
    rw [sub_dotProduct] at hzero
    linarith
  · rintro rfl; rfl

/-! ### 4. Initial-Condition Annihilation, Right-Inverse, and Rank Perturbation -/

private lemma fracOp_neg_succ_ones_eq_zero {n : ℕ} (m : ℕ) (t : Fin n) (hmt : m + 1 ≤ t.1) :
    fracOp (-((m + 1 : ℕ) : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) t = 0 := by
  rw [fracOp_apply]
  have hbij :
      (∑ k : Fin n,
          if k ≤ t then fracKernel (-((m + 1 : ℕ) : ℝ)) (t.1 - k.1) * 1 else 0) =
        ∑ s ∈ Finset.range (t.1 + 1), fracKernel (-((m + 1 : ℕ) : ℝ)) s := by
    have hfilter :
        (∑ k : Fin n,
            if k ≤ t then fracKernel (-((m + 1 : ℕ) : ℝ)) (t.1 - k.1) * 1 else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ t),
            fracKernel (-((m + 1 : ℕ) : ℝ)) (t.1 - k.1) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hfilter]
    refine Finset.sum_bij (fun k _ ↦ t.1 - k.1) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk₁ hk₂
      exact Fin.ext (by omega)
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨⟨t.1 - s, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · intro _ _; rfl
  rw [hbij]
  have hkern : ∀ s : ℕ,
      fracKernel (-((m + 1 : ℕ) : ℝ)) s = (-1 : ℝ) ^ s * ((Nat.choose (m + 1) s : ℕ) : ℝ) := by
    intro s; rw [fracKernel_apply, neg_neg, Ring.choose_natCast]
  simp_rw [hkern]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 + 1 ≤ t.1 + 1))]
  · have hpow := add_pow (-1 : ℝ) (1 : ℝ) (m + 1)
    rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at hpow
    simpa only [one_pow, mul_one] using hpow.symm
  · intro s _ hs
    rw [Finset.mem_range] at hs
    simp [Nat.choose_eq_zero_of_lt (by omega : m + 1 < s)]

/-- The truncated difference matrix `Sbar n d` annihilates the initial-condition trend `mu1Term`. -/
theorem Sbar_mulVec_mu1Term (n : ℕ) (d : ℝ) (β : Fin (Nat.ceil d) → ℝ) :
    Sbar n d *ᵥ mu1Term n d β = 0 := by
  ext i
  let t : Fin n := ⟨i.1 + Nat.ceil d, by omega⟩
  have hrow : (Sbar n d *ᵥ mu1Term n d β) i = (Smat n d *ᵥ mu1Term n d β) t := by
    simp [Matrix.mulVec, dotProduct, t]
  rw [hrow, Pi.zero_apply]
  have hmu : mu1Term n d β =
      ∑ j : Fin (Nat.ceil d), β (Fin.rev j) • fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) := by
    ext k; simp [mu1Term_apply, Finset.sum_apply]
  rw [hmu, Smat_mulVec]
  have hlin : ∀ (S : Finset (Fin (Nat.ceil d))),
      fracOp (-d) (∑ j ∈ S, β (Fin.rev j) • fracOp (d - 1 - (j : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))) =
        ∑ j ∈ S, β (Fin.rev j) •
          fracOp (-d) (fracOp (d - 1 - (j : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => ext k; simp
    | cons a S ha ih => rw [Finset.sum_cons, Finset.sum_cons, fracOp_add, fracOp_smul, ih]
  rw [hlin, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, fracOp_comp]
  have hord : -d + (d - 1 - (j : ℝ)) = -((j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hord, fracOp_neg_succ_ones_eq_zero j.1 t (by dsimp [t]; omega), mul_zero]

/-- Explicit entrywise formula `[0  I]` for `Sbar n d * fracMatrix n d`. -/
theorem Sbar_mul_fracMatrix_apply (n : ℕ) (d : ℝ) (i : Fin (n - Nat.ceil d)) (k : Fin n) :
    (Sbar n d * fracMatrix n d) i k = if i.1 + Nat.ceil d = k.1 then 1 else 0 := by
  let t : Fin n := ⟨i.1 + Nat.ceil d, by omega⟩
  have hmul : (Sbar n d * fracMatrix n d) i k = (Smat n d * fracMatrix n d) t k := by
    simp [Matrix.mul_apply, t]
  rw [hmul, Smat_mul_fracMatrix, Matrix.one_apply]
  simp [Fin.ext_iff, t]

/-- Row-orthogonality / right-inverse identity `(Sbar n d * fracMatrix n d) * (...)ᵀ = 1`. -/
theorem Sbar_mul_fracMatrix_mul_transpose (n : ℕ) (d : ℝ) :
    (Sbar n d * fracMatrix n d) * (Sbar n d * fracMatrix n d)ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k₀ : Fin n := ⟨i.1 + Nat.ceil d, by omega⟩
  have hterm : ∀ k : Fin n,
      (Sbar n d * fracMatrix n d) i k * ((Sbar n d * fracMatrix n d)ᵀ) k i' =
        if k = k₀ then (if i'.1 + Nat.ceil d = k.1 then 1 else 0) else 0 := by
    intro k
    rw [Matrix.transpose_apply, Sbar_mul_fracMatrix_apply, Sbar_mul_fracMatrix_apply]
    by_cases hk : k = k₀
    · subst hk; simp [k₀]
    · have hne : i.1 + Nat.ceil d ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hk, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ k₀]
  simp only [Finset.mem_univ, ↓reduceIte, k₀, add_left_inj]
  by_cases hii : i = i'
  · subst hii; simp
  · have hval : i'.1 ≠ i.1 := fun h ↦ hii (Fin.ext h.symm)
    simp [hii, hval]

/-- Exact representation of the conditional estimation error `H_{ν,d} μ - μ` in terms of `γ`,
with the initial-condition trend `mu1Term n d β` annihilated identically. -/
theorem hatMatrix_mulVec_trend_sub {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ)
    (β : Fin (Nat.ceil d) → ℝ) (γ : Fin n → ℝ) :
    hatMatrix n ν d *ᵥ (mu1Term n d β + fracOp d γ) - (mu1Term n d β + fracOp d γ) =
      -(ν • ((hatMatrix n ν d * (Sbar n d)ᵀ) *ᵥ ((Sbar n d * fracMatrix n d) *ᵥ γ))) := by
  have hmul := hatMatrix_mul_one_add n hν d
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at hmul
  have hsub : hatMatrix n ν d - 1 = -(ν • (hatMatrix n ν d * ((Sbar n d)ᵀ * Sbar n d))) := by
    ext i j
    have := congr_fun (congr_fun hmul i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply] at this ⊢
    linarith
  have lhs_eq :
      hatMatrix n ν d *ᵥ (mu1Term n d β + fracOp d γ) - (mu1Term n d β + fracOp d γ) =
        (hatMatrix n ν d - 1) *ᵥ (mu1Term n d β + fracOp d γ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [lhs_eq, hsub, Matrix.neg_mulVec, Matrix.smul_mulVec]
  congr 2
  rw [← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec (mu1Term n d β + fracOp d γ) (hatMatrix n ν d * (Sbar n d)ᵀ),
    Matrix.mulVec_add, Sbar_mulVec_mu1Term, zero_add, ← fracMatrix_mulVec,
    Matrix.mulVec_mulVec γ (Sbar n d) (fracMatrix n d)]

/-- The Gram difference `Sᵀ S - (S^{(r-1)})ᵀ S^{(r-1)}` has rank at most `⌈d⌉₊`. -/
theorem rank_Smat_gram_sub_Sbar_gram_le (n : ℕ) (d : ℝ) :
    ((Smat n d)ᵀ * Smat n d - (Sbar n d)ᵀ * Sbar n d).rank ≤ Nat.ceil d := by
  let B : Matrix {t : Fin n // t.1 < Nat.ceil d} (Fin n) ℝ :=
    Matrix.of fun t j ↦ Smat n d t.1 j
  have hdiff : (Smat n d)ᵀ * Smat n d - (Sbar n d)ᵀ * Sbar n d = Bᵀ * B := by
    ext j k
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Sbar_apply, B, Matrix.of_apply]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun t : Fin n ↦ t.1 < Nat.ceil d)
      (f := fun t : Fin n ↦ Smat n d t j * Smat n d t k)).symm
    have htop :
        (∑ t : {t : Fin n // t.1 < Nat.ceil d}, Smat n d t.1 j * Smat n d t.1 k) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < Nat.ceil d),
            Smat n d t j * Smat n d t k := by
      simpa using (Finset.sum_subtype (Finset.univ.filter fun t : Fin n ↦ t.1 < Nat.ceil d)
        (fun _ ↦ by simp) (fun t ↦ Smat n d t j * Smat n d t k)).symm
    have hbot :
        (∑ i : Fin (n - Nat.ceil d),
            Smat n d ⟨i.1 + Nat.ceil d, by omega⟩ j *
              Smat n d ⟨i.1 + Nat.ceil d, by omega⟩ k) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < Nat.ceil d),
            Smat n d t j * Smat n d t k := by
      refine Finset.sum_bij (fun (i : Fin (n - Nat.ceil d)) _ ↦ ⟨i.1 + Nat.ceil d, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro i₁ _ i₂ _ heq; simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
        exact ⟨⟨t.1 - Nat.ceil d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    linarith
  rw [hdiff]
  have hr1 : (Bᵀ * B).rank ≤ B.rank := Matrix.rank_mul_le_right Bᵀ B
  have hr2 : B.rank ≤ Fintype.card {t : Fin n // t.1 < Nat.ceil d} := Matrix.rank_le_card_height B
  have hr3 : Fintype.card {t : Fin n // t.1 < Nat.ceil d} ≤ Nat.ceil d := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun t : {t : Fin n // t.1 < Nat.ceil d} ↦
        (⟨t.1.1, t.2⟩ : Fin (Nat.ceil d))) (by
          intro a b hab; simp only [Fin.mk.injEq] at hab; exact Subtype.ext (Fin.ext hab))
  exact le_trans hr1 (le_trans hr2 hr3)

private lemma rank_hatMatrix_sub_Smat_resolvent_le (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (hatMatrix n ν d - (1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹).rank ≤ Nat.ceil d := by
  rw [hatMatrix_def]
  have hP := (posDef_one_add_smul_Sbar_gram n hν d).isUnit
  have hQ := (posDef_one_add_smul_Smat_gram n hν d).isUnit
  rw [Matrix.rank_inv_sub_inv hP hQ]
  have hsub :
      (1 : Matrix (Fin n) (Fin n) ℝ) + ν • ((Sbar n d)ᵀ * Sbar n d) -
          (1 + ν • ((Smat n d)ᵀ * Smat n d)) =
        -((ν • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          ((Smat n d)ᵀ * Smat n d - (Sbar n d)ᵀ * Sbar n d)) := by
    rw [smul_one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply]
    ring
  rw [hsub, Matrix.rank_neg]
  exact le_trans (Matrix.rank_mul_le_right _ _) (rank_Smat_gram_sub_Sbar_gram_le n d)

/-- Rank bound `rank(H_{ν,d}² - (I + ν Sᵀ S)⁻²) ≤ 2 ⌈d⌉₊` for `ν ≥ 0`. -/
theorem rank_hatMatrix_sq_sub_Smat_resolvent_sq_le (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    ((hatMatrix n ν d) ^ 2 - ((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2).rank ≤
      2 * Nat.ceil d := by
  let X := hatMatrix n ν d
  let Y := (1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹
  have hX : Xᴴ = X := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact isSymm_hatMatrix n hν d
  have hY : Yᴴ = Y := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_of_isHermitian (posDef_one_add_smul_Smat_gram n hν d).inv.isHermitian
  have hsq : X ^ 2 - Y ^ 2 = X * Xᴴ - Y * Yᴴ := by rw [sq, sq, hX, hY]
  rw [hsq]
  exact le_trans (Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le X Y)
    (Nat.mul_le_mul_left 2 (rank_hatMatrix_sub_Smat_resolvent_le n hν d))

private lemma inv_sq_mul_eq_inv_sub_inv_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h1A : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + A)) :
    ((1 + A)⁻¹) ^ 2 * A = (1 + A)⁻¹ - ((1 + A)⁻¹) ^ 2 := by
  have hmul : (1 + A)⁻¹ * (1 + A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1A)
  have hA : (1 + A)⁻¹ * A = 1 - (1 + A)⁻¹ := by
    rw [Matrix.mul_add, Matrix.mul_one] at hmul
    ext i j
    have := congr_fun (congr_fun hmul i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at this ⊢; linarith
  rw [sq, Matrix.mul_assoc, hA, Matrix.mul_sub, Matrix.mul_one]

/-- Rank bound `rank(H_{ν,d}² (ν Ū_d) - (I + ν U_d)⁻² (ν U_d)) ≤ 3 ⌈d⌉₊` for `ν ≥ 0`. -/
theorem rank_bias_resolvent_diff_le (n : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    ((hatMatrix n ν d) ^ 2 * (ν • ((Sbar n d)ᵀ * Sbar n d)) -
        (((1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹) ^ 2) *
          (ν • ((Smat n d)ᵀ * Smat n d))).rank ≤
      3 * Nat.ceil d := by
  have h1 := inv_sq_mul_eq_inv_sub_inv_sq (posDef_one_add_smul_Sbar_gram n hν d).isUnit
  have h2 := inv_sq_mul_eq_inv_sub_inv_sq (posDef_one_add_smul_Smat_gram n hν d).isUnit
  rw [← hatMatrix_def] at h1
  let X := hatMatrix n ν d
  let Y := (1 + ν • ((Smat n d)ᵀ * Smat n d))⁻¹
  have hrew :
      X ^ 2 * (ν • ((Sbar n d)ᵀ * Sbar n d)) - Y ^ 2 * (ν • ((Smat n d)ᵀ * Smat n d)) =
        (X - Y) + -(X ^ 2 - Y ^ 2) := by
    dsimp [X, Y]; rw [h1, h2]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
  rw [hrew]
  have hadd := Matrix.rank_add_le (X - Y) (-(X ^ 2 - Y ^ 2))
  rw [Matrix.rank_neg] at hadd
  dsimp only [X, Y] at hadd ⊢
  have hr1 := rank_hatMatrix_sub_Smat_resolvent_le n hν d
  have hr2 := rank_hatMatrix_sq_sub_Smat_resolvent_sq_le n hν d
  omega

/-! ### 5. Weighted Least Squares, Mallows Grid Selection, and Local-Linear Minimizers -/

/-- Positive definiteness of the WLS normal-equation matrix `R_ε⁻¹ + ν (S^{(r-1)})ᵀ S^{(r-1)}`. -/
theorem posDef_wls_gram {n : ℕ} {Rε : Matrix (Fin n) (Fin n) ℝ} (hR : Rε.PosDef)
    {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) :
    (Rε⁻¹ + ν • ((Sbar n d)ᵀ * Sbar n d)).PosDef :=
  posDef_add_smul_gram hR.inv (Sbar n d) hν

/-- Global optimality of `wlsEstimator Rε ν d y` for `wlsObj Rε ν d y` when `Rε.PosDef`, `ν ≥ 0`. -/
theorem wlsObj_wlsEstimator_le {n : ℕ} {Rε : Matrix (Fin n) (Fin n) ℝ} (hR : Rε.PosDef)
    {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) (y μ : Fin n → ℝ) :
    wlsObj Rε ν d y (wlsEstimator Rε ν d y) ≤ wlsObj Rε ν d y μ := by
  have hPD := posDef_wls_gram hR hν d
  have hB := (posSemidef_smul_gram (Sbar n d) hν).isHermitian
  have hdecomp := quad_penalized_decomp hR.inv.isHermitian hB hPD.isUnit y μ
  simp only [← wlsEstimator_def, Matrix.smul_mulVec] at hdecomp
  have hsmul : ∀ v : Fin n → ℝ,
      ν * dotProduct v (((Sbar n d)ᵀ * Sbar n d) *ᵥ v) =
        dotProduct v (ν • (((Sbar n d)ᵀ * Sbar n d) *ᵥ v)) := fun v ↦ by simp [dotProduct_smul]
  rw [wlsObj_def, wlsObj_def, hsmul, hsmul]
  have hnonneg : 0 ≤ dotProduct (μ - wlsEstimator Rε ν d y)
      ((Rε⁻¹ + ν • ((Sbar n d)ᵀ * Sbar n d)) *ᵥ (μ - wlsEstimator Rε ν d y)) := by
    simpa using hPD.posSemidef.re_dotProduct_nonneg (μ - wlsEstimator Rε ν d y)
  linarith

/-- Uniqueness of the WLS minimizer `wlsEstimator Rε ν d y` when `Rε.PosDef` and `ν ≥ 0`. -/
theorem wlsObj_eq_min_iff {n : ℕ} {Rε : Matrix (Fin n) (Fin n) ℝ} (hR : Rε.PosDef)
    {ν : ℝ} (hν : 0 ≤ ν) (d : ℝ) (y μ : Fin n → ℝ) :
    wlsObj Rε ν d y μ = wlsObj Rε ν d y (wlsEstimator Rε ν d y) ↔
      μ = wlsEstimator Rε ν d y := by
  constructor
  · intro heq
    have hPD := posDef_wls_gram hR hν d
    have hB := (posSemidef_smul_gram (Sbar n d) hν).isHermitian
    have hdecomp := quad_penalized_decomp hR.inv.isHermitian hB hPD.isUnit y μ
    simp only [← wlsEstimator_def, Matrix.smul_mulVec] at hdecomp
    have hsmul : ∀ v : Fin n → ℝ,
        ν * dotProduct v (((Sbar n d)ᵀ * Sbar n d) *ᵥ v) =
          dotProduct v (ν • (((Sbar n d)ᵀ * Sbar n d) *ᵥ v)) := fun v ↦ by simp [dotProduct_smul]
    rw [wlsObj_def, wlsObj_def, hsmul, hsmul] at heq
    have hzero : dotProduct (μ - wlsEstimator Rε ν d y)
        ((Rε⁻¹ + ν • ((Sbar n d)ᵀ * Sbar n d)) *ᵥ (μ - wlsEstimator Rε ν d y)) = 0 := by linarith
    by_contra! hne
    have hpos := hPD.re_dotProduct_pos (sub_ne_zero.mpr hne)
    simp at hpos
    rw [sub_dotProduct] at hzero
    linarith
  · rintro rfl; rfl

/-- Two-sided equivalence between weighted Euclidean risk `xᵀ R_ε⁻¹ x` and `‖x‖₂²` whenever the
eigenvalues of a positive-definite covariance matrix `R_ε` lie in `[c₁, c₂]` with `0 < c₁`. -/
theorem weightedMSE_bounds_of_posDef {n : ℕ} {Rε : Matrix (Fin n) (Fin n) ℝ} (hR : Rε.PosDef)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlo : ∀ i : Fin n, c₁ ≤ hR.isHermitian.eigenvalues i)
    (hhi : ∀ i : Fin n, hR.isHermitian.eigenvalues i ≤ c₂) (x : EuclideanSpace ℝ (Fin n)) :
    c₂⁻¹ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (Rε⁻¹ *ᵥ x.ofLp) ∧
      dotProduct x.ofLp (Rε⁻¹ *ᵥ x.ofLp) ≤ c₁⁻¹ * ‖x‖ ^ 2 := by
  cases n with
  | zero =>
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx; simp
  | succ m =>
    have hnorm : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hnn : 0 ≤ dotProduct x.ofLp x.ofLp := by rw [← hnorm]; positivity
    have hmin_ge : c₁ ≤ hR.isHermitian.minEigenvalue := by
      obtain ⟨⟨i, hi⟩, _⟩ := hR.isHermitian.isLeast_range_eigenvalues_minEigenvalue
      rw [← hi]; exact hlo i
    have hmax_le : hR.isHermitian.maxEigenvalue ≤ c₂ := by
      obtain ⟨⟨i, hi⟩, _⟩ := hR.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue
      rw [← hi]; exact hhi i
    have hmax_pos : 0 < hR.isHermitian.maxEigenvalue :=
      lt_of_lt_of_le (lt_of_lt_of_le hc₁ hmin_ge) hR.isHermitian.minEigenvalue_le_maxEigenvalue
    have hlower_eig : c₂⁻¹ ≤ hR.inv.isHermitian.minEigenvalue := by
      rw [hR.minEigenvalue_inv]; exact inv_anti₀ hmax_pos hmax_le
    have hupper_eig : hR.inv.isHermitian.maxEigenvalue ≤ c₁⁻¹ := by
      rw [hR.maxEigenvalue_inv]; exact inv_anti₀ hc₁ hmin_ge
    rw [hnorm]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hlower_eig hnn)
        (hR.inv.isHermitian.minEigenvalue_mul_dotProduct_le x.ofLp),
      le_trans (hR.inv.isHermitian.dotProduct_le_maxEigenvalue_mul x.ofLp)
        (mul_le_mul_of_nonneg_right hupper_eig hnn)⟩

/-- Existence of a parameter pair `(ν̂, d̂)` minimizing `mallowsCriterion` over any finite nonempty
candidate grid `G`. -/
theorem exists_mallowsCriterion_minimizer {n : ℕ} (fHat : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n))
    {G : Finset (ℝ × ℝ)} (hG : G.Nonempty) :
    ∃ p ∈ G, ∀ q ∈ G, mallowsCriterion fHat y p.1 p.2 ≤ mallowsCriterion fHat y q.1 q.2 :=
  Finset.exists_min_image G (fun p ↦ mallowsCriterion fHat y p.1 p.2) hG

/-- Existence of a parameter pair `(ν̂, d̂)` minimizing `mallowsZeroFreqCriterion` over any finite
nonempty candidate grid `G`. -/
theorem exists_mallowsZeroFreqCriterion_minimizer {n : ℕ} (fHat0 : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {G : Finset (ℝ × ℝ)} (hG : G.Nonempty) :
    ∃ p ∈ G, ∀ q ∈ G,
      mallowsZeroFreqCriterion fHat0 y p.1 p.2 ≤ mallowsZeroFreqCriterion fHat0 y q.1 q.2 :=
  Finset.exists_min_image G (fun p ↦ mallowsZeroFreqCriterion fHat0 y p.1 p.2) hG

/-- Existence of intercept and slope `(a, b)` globally minimizing the local-linear regression
objective `localLinearObj y t` over `ℝ²`. -/
theorem exists_localLinearObj_minimizer {n : ℕ} (y : Fin n → ℝ) (t : Fin n) :
    ∃ a b : ℝ, ∀ a' b' : ℝ, localLinearObj y t a b ≤ localLinearObj y t a' b' := by
  let S := localLinearWindow n t
  have htS : t ∈ S := by simp [S, mem_localLinearWindow_iff]
  have hScard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, htS⟩)
  let N : ℝ := S.card
  let x : Fin n → ℝ := fun j ↦ (j.1 : ℝ) - (t.1 : ℝ)
  let xBar : ℝ := (∑ j ∈ S, x j) / N
  let yBar : ℝ := (∑ j ∈ S, y j) / N
  let d : Fin n → ℝ := fun j ↦ x j - xBar
  have hsum_d : ∑ j ∈ S, d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, xBar, N]
    rw [mul_div_cancel₀ _ hScard.ne', sub_self]
  have hsum_y : ∑ j ∈ S, (y j - yBar) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, yBar, N]
    rw [mul_div_cancel₀ _ hScard.ne', sub_self]
  have horth : ∀ a' b' : ℝ,
      localLinearObj y t a' b' =
        (∑ j ∈ S, (y j - yBar - b' * d j) ^ 2) + N * (a' + b' * xBar - yBar) ^ 2 := by
    intro a' b'
    rw [localLinearObj_def]
    set c := a' + b' * xBar - yBar
    have hterm : ∀ j : Fin n,
        (y j - a' - b' * ((j.1 : ℝ) - (t.1 : ℝ))) ^ 2 =
          (y j - yBar - b' * d j) ^ 2 - 2 * c * (y j - yBar - b' * d j) + c ^ 2 :=
      fun j ↦ by dsimp [c, d, x]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y, hsum_d, mul_zero,
      sub_zero, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
  let D : ℝ := ∑ j ∈ S, d j ^ 2
  let C : ℝ := ∑ j ∈ S, (y j - yBar) * d j
  by_cases hD : D = 0
  · refine ⟨yBar, 0, fun a' b' ↦ ?_⟩
    have hd0 : ∀ j ∈ S, d j = 0 := fun j hj ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (d k)).mp hD j hj)
    rw [horth, horth]
    have h1 : ∑ j ∈ S, (y j - yBar - 0 * d j) ^ 2 = ∑ j ∈ S, (y j - yBar) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j ∈ S, (y j - yBar - b' * d j) ^ 2 = ∑ j ∈ S, (y j - yBar) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hd0 j hj, mul_zero, sub_zero]
    have h3 : yBar + 0 * xBar - yBar = 0 := by ring
    rw [h1, h2, h3]
    have hnn : 0 ≤ N * (a' + b' * xBar - yBar) ^ 2 := mul_nonneg hScard.le (sq_nonneg _)
    linarith
  · let b := C / D
    let a := yBar - b * xBar
    refine ⟨a, b, fun a' b' ↦ ?_⟩
    rw [horth, horth]
    have ha0 : a + b * xBar - yBar = 0 := by dsimp [a]; ring
    have hcross : ∑ j ∈ S, (y j - yBar - b * d j) * d j = 0 := by
      have hsub : ∀ j : Fin n, (y j - yBar - b * d j) * d j = (y j - yBar) * d j - b * d j ^ 2 :=
        fun j ↦ by ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change C - (C / D) * D = 0
      rw [div_mul_cancel₀ C hD, sub_self]
    have hquad : ∑ j ∈ S, (y j - yBar - b' * d j) ^ 2 =
        (∑ j ∈ S, (y j - yBar - b * d j) ^ 2) + (b - b') ^ 2 * D := by
      have hexp : ∀ j : Fin n,
          (y j - yBar - b' * d j) ^ 2 =
            (y j - yBar - b * d j) ^ 2 + 2 * (b - b') * ((y j - yBar - b * d j) * d j) +
              (b - b') ^ 2 * d j ^ 2 := fun j ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hcross, mul_zero, add_zero]
    rw [ha0, hquad]
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ sq_nonneg (d j)
    have hnn1 : 0 ≤ (b - b') ^ 2 * D := mul_nonneg (sq_nonneg _) hD_nonneg
    have hnn2 : 0 ≤ N * (a' + b' * xBar - yBar) ^ 2 := mul_nonneg hScard.le (sq_nonneg _)
    linarith

end Papers.arxiv_2609_06727

end

end
