module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2601_22344.LowMemoryCUR

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cauchy-Like Displacement Structure, AAA Linearization, and Rejection Sampling

This module formalizes Sections 5.1–5.4 and Appendix C of Gilles and Wilber, *Low-Rank
Approximation by Randomly Pivoted LU* (`arXiv:2601.22344v1`): Cauchy-like Sylvester displacement
closure under Gaussian elimination, Loewner generators and AAA barycentric rational interpolation
(`Complex.barycentricEval`, `Complex.loewnerMatrix`), Vandermonde-to-Cauchy-like DFT
transformation (`Matrix.posDFTMatrix`, `Matrix.cauchySubMatrix`), quadtree / Barnes–Hut row-norm
upper bounds, and exact rejection-sampling pivot selection, proved unconditionally under standard
Lean axioms.

## Main declarations

- **Section 5.1 (Cauchy-like displacement closure)**:
  `cauchyLikeMatrix`, `cauchyGenGUpdate`, `cauchyGenBUpdate`, `sylvester_iff_eq_cauchyLikeMatrix`,
  `cauchyLike_schur_closure`, `cauchyLikeMatrix_schur_update`.
- **Sections 5.2–5.3 (Loewner matrices & AAA barycentric interpolation)**:
  `genLoewnerMatrix`, `genLoewnerMatrix_fin_eq`, `loewnerGenG`, `loewnerGenB`,
  `cauchyLikeMatrix_loewnerGenerators`, `genLoewnerMatrix_sylvester`, `barycentricRationalEval`,
  `barycentricRationalEval_fin_succ_eq`, `barycentricRationalEval_support`,
  `tendsto_barycentricRationalQuotient_support`, `tendsto_barycentricRationalEval_support`,
  `continuousAt_barycentricRationalEval_support`, `aaa_barycentric_linearization_tfae`,
  `aaa_barycentric_linearization_matrix_iff`.
- **Section 5.4 (Vandermonde Sylvester equation & unitary DFT factorization)**:
  `vandermondeMatrix`, `cyclicLeftShift`, `dftRoot`, `posDFTMatrix_apply_eq_dftRoot`,
  `rectCauchyMatrix`, `rectCauchyMatrix_fin_eq_cauchySubMatrix`,
  `rectCauchyMatrix_fin_eq_cauchyMatrix`, `posDFTMatrix_diagonalize_cyclicLeftShift`,
  `vandermonde_sylvester`, `vandermonde_mul_posDFTMatrix_conjTranspose_eq_cauchyLike`,
  `vandermonde_eq_diagonal_cauchy_diagonal_posDFTMatrix`,
  `vandermonde_printed_typos_counterexample`.
- **Section 5.1 & Appendix C (Barnes–Hut row-norm bounds & rejection sampling)**:
  `minPairDistSq`, `maxPairDistSq`, `minPairDistSq_le_normSq`, `normSq_le_maxPairDistSq`,
  `quadtreeCell_criterion_mono`, `blockGram`, `blockGram_quadForm_eq`,
  `cauchyBlock_twoSided_bound`, `cauchyBlock_twoSided_bound_singleton`,
  `cauchyRowNormOnlineBound`, `cauchyRowNormUpperBound_certified`,
  `rejectionSampling_conditional_eq`, `rejectionSampling_acceptProb_ge`,
  `cauchyRejectionSampling_certified`.

## Source correspondence

- Section 5.1–5.4 (`paper.tex`, lines 781–1044,
  `arXiv:2601.22344v1`): `\label{eq:cauchy-like}`, `\label{eq:vandcauchy}`.
- Appendix C (lines 1400–1522): `\label{eq:gbub-cauchy-like}`, `\label{alg:gbub-online}`.

## Formalization Notes

- Section 5.4 (lines 1037–1041, `arXiv:2601.22344v1`): `g_{j,1}` is `x_j ^ n - 1` (not
  `x_j ^ (n - 1) - 1`); `Fᴴ` acts on the right (not left); and for `ω = exp(2πi/n)`,
  `F_{j,k} = ω^{j(2k-1)}/√n` and `Λ = diag(ω^2,...,ω^{2n})` fail for even `n` (replaced by
  `Matrix.posDFTMatrix n` with entries `ω^{jk}/√n` and `diag(1,...,ω^{n-1})`; see
  `vandermonde_printed_typos_counterexample`).
-/

public section

noncomputable section

open Filter Matrix
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2601_22344

/-! ### Section 5.1: Cauchy-Like Matrices & Schur-Complement Displacement Closure -/

section CauchyLike
variable {m n p : Type*}

/-- Cauchy-like matrix with generators `G`, `B` and nodes `x`, `y`. -/
def cauchyLikeMatrix [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ) (B : Matrix p n ℂ) :
    Matrix m n ℂ := Matrix.of fun i j ↦ (∑ l : p, G i l * B l j) / (x i - y j)

/-- Definitional formula for `cauchyLikeMatrix`. -/
theorem cauchyLikeMatrix_def [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ)
    (B : Matrix p n ℂ) :
    cauchyLikeMatrix x y G B = Matrix.of fun i j ↦ (∑ l : p, G i l * B l j) / (x i - y j) := by rfl

@[simp] theorem cauchyLikeMatrix_apply [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ)
    (B : Matrix p n ℂ) (i : m) (j : n) :
    cauchyLikeMatrix x y G B i j = (∑ l : p, G i l * B l j) / (x i - y j) := by rfl

/-- Left generator update (`\label{eq:generator_update_g}`, line 807). -/
def cauchyGenGUpdate (A : Matrix m n ℂ) (G : Matrix m p ℂ) (i₀ : m) (j₀ : n) : Matrix m p ℂ :=
  G - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun i ↦ A i j₀) (fun l ↦ G i₀ l)

/-- Definitional formula for `cauchyGenGUpdate`. -/
theorem cauchyGenGUpdate_def (A : Matrix m n ℂ) (G : Matrix m p ℂ) (i₀ : m) (j₀ : n) :
    cauchyGenGUpdate A G i₀ j₀ =
      G - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun i ↦ A i j₀) (fun l ↦ G i₀ l) := by rfl

@[simp] theorem cauchyGenGUpdate_apply (A : Matrix m n ℂ) (G : Matrix m p ℂ) (i₀ : m) (j₀ : n)
    (i : m) (l : p) : cauchyGenGUpdate A G i₀ j₀ i l = G i l - (A i₀ j₀)⁻¹ * (A i j₀ * G i₀ l) :=
  by rfl

/-- Right generator update (`\label{eq:generator_update_b}`, line 809). -/
def cauchyGenBUpdate (A : Matrix m n ℂ) (B : Matrix p n ℂ) (i₀ : m) (j₀ : n) : Matrix p n ℂ :=
  B - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun l ↦ B l j₀) (fun j ↦ A i₀ j)

/-- Definitional formula for `cauchyGenBUpdate`. -/
theorem cauchyGenBUpdate_def (A : Matrix m n ℂ) (B : Matrix p n ℂ) (i₀ : m) (j₀ : n) :
    cauchyGenBUpdate A B i₀ j₀ =
      B - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun l ↦ B l j₀) (fun j ↦ A i₀ j) := by rfl

@[simp] theorem cauchyGenBUpdate_apply (A : Matrix m n ℂ) (B : Matrix p n ℂ) (i₀ : m) (j₀ : n)
    (l : p) (j : n) : cauchyGenBUpdate A B i₀ j₀ l j = B l j - (A i₀ j₀)⁻¹ * (B l j₀ * A i₀ j) :=
  by rfl

/-- Characterization of Cauchy-like matrices via `\label{eq:cauchy-like-Sylvester}`. -/
theorem sylvester_iff_eq_cauchyLikeMatrix [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {x : m → ℂ} {y : n → ℂ} (hxy : ∀ i j, x i ≠ y j)
    (A : Matrix m n ℂ) (G : Matrix m p ℂ) (B : Matrix p n ℂ) :
    Matrix.diagonal x * A - A * Matrix.diagonal y = G * B ↔ A = cauchyLikeMatrix x y G B := by
  constructor
  · intro hsylv; ext i j
    have hij := congrFun (congrFun hsylv i) j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply] at hij
    exact eq_div_of_mul_eq (sub_ne_zero.mpr (hxy i j)) (by rw [← hij]; ring)
  · rintro rfl; ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, cauchyLikeMatrix_apply,
      Matrix.mul_apply]
    calc x i * ((∑ l : p, G i l * B l j) / (x i - y j)) -
          ((∑ l : p, G i l * B l j) / (x i - y j)) * y j
        = (x i - y j) * ((∑ l : p, G i l * B l j) / (x i - y j)) := by ring
      _ = ∑ l : p, G i l * B l j := mul_div_cancel₀ _ (sub_ne_zero.mpr (hxy i j))

private lemma cauchyGenUpdate_mul_sum [Fintype p] (x : m → ℂ) (y : n → ℂ) (A : Matrix m n ℂ)
    (G : Matrix m p ℂ) (B : Matrix p n ℂ) {i₀ : m} {j₀ : n} (hpiv : A i₀ j₀ ≠ 0)
    (hentry : ∀ i j, ∑ l : p, G i l * B l j = (x i - y j) * A i j) (i : m) (j : n) :
    ∑ l : p, cauchyGenGUpdate A G i₀ j₀ i l * cauchyGenBUpdate A B i₀ j₀ l j =
      (x i - y j) * (A i j - (A i₀ j₀)⁻¹ * (A i j₀ * A i₀ j)) := by
  have hsplit : ∀ l : p, cauchyGenGUpdate A G i₀ j₀ i l * cauchyGenBUpdate A B i₀ j₀ l j =
      G i l * B l j - (A i₀ j₀)⁻¹ * A i₀ j * (G i l * B l j₀) -
        (A i₀ j₀)⁻¹ * A i j₀ * (G i₀ l * B l j) +
        (A i₀ j₀)⁻¹ * (A i₀ j₀)⁻¹ * A i j₀ * A i₀ j * (G i₀ l * B l j₀) := fun l ↦ by
    simp only [cauchyGenGUpdate_apply, cauchyGenBUpdate_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hentry]
  have hinv : (A i₀ j₀)⁻¹ * (A i₀ j₀)⁻¹ * A i₀ j₀ = (A i₀ j₀)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hpiv, mul_one]
  calc _ = (x i - y j) * A i j - (A i₀ j₀)⁻¹ * A i₀ j * ((x i - y j₀) * A i j₀) -
        (A i₀ j₀)⁻¹ * A i j₀ * ((x i₀ - y j) * A i₀ j) +
        ((A i₀ j₀)⁻¹ * (A i₀ j₀)⁻¹ * A i₀ j₀) * A i j₀ * A i₀ j * (x i₀ - y j₀) := by ring
    _ = _ := by rw [hinv]; ring

/-- **Cauchy-like Schur-complement displacement closure** (Section 5.1, lines 800–818). -/
theorem cauchyLike_schur_closure [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {x : m → ℂ} {y : n → ℂ} {A : Matrix m n ℂ}
    {G : Matrix m p ℂ} {B : Matrix p n ℂ}
    (hsylv : Matrix.diagonal x * A - A * Matrix.diagonal y = G * B)
    {i₀ : m} {j₀ : n} (hpiv : A i₀ j₀ ≠ 0) :
    let A' := A - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun i ↦ A i j₀) (fun j ↦ A i₀ j)
    Matrix.diagonal x * A' - A' * Matrix.diagonal y =
      cauchyGenGUpdate A G i₀ j₀ * cauchyGenBUpdate A B i₀ j₀ := by
  intro A'
  have hentry : ∀ i j, ∑ l : p, G i l * B l j = (x i - y j) * A i j := fun i j ↦ by
    have hij := congrFun (congrFun hsylv i) j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply] at hij
    rw [← hij]; ring
  ext i j; rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply,
    cauchyGenUpdate_mul_sum x y A G B hpiv hentry]
  simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]; ring

/-- Explicit `cauchyLikeMatrix` closure under a rank-1 Schur update. -/
theorem cauchyLikeMatrix_schur_update [Fintype p] {x : m → ℂ} {y : n → ℂ}
    (hxy : ∀ i j, x i ≠ y j) (G : Matrix m p ℂ) (B : Matrix p n ℂ) {i₀ : m} {j₀ : n}
    (hpiv : cauchyLikeMatrix x y G B i₀ j₀ ≠ 0) :
    let A := cauchyLikeMatrix x y G B
    A - (A i₀ j₀)⁻¹ • Matrix.vecMulVec (fun i ↦ A i j₀) (fun j ↦ A i₀ j) =
      cauchyLikeMatrix x y (cauchyGenGUpdate A G i₀ j₀) (cauchyGenBUpdate A B i₀ j₀) := by
  intro A
  have hentry : ∀ i j, ∑ l : p, G i l * B l j = (x i - y j) * A i j := fun i j ↦ by
    simp only [A, cauchyLikeMatrix_apply]
    exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (hxy i j))).symm
  ext i j; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    cauchyLikeMatrix_apply, cauchyGenUpdate_mul_sum x y A G B hpiv hentry,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hxy i j))]

end CauchyLike

/-! ### Sections 5.2–5.3: Loewner Matrices and AAA Barycentric Linearization -/

section LoewnerAndAAA
variable {m n k : Type*}

/-- General `m × n` Loewner matrix `L_{i, j} = (fx_i - fy_j) / (x_i - y_j)`. -/
def genLoewnerMatrix (x : m → ℂ) (y : n → ℂ) (fx : m → ℂ) (fy : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ (fx i - fy j) / (x i - y j)

/-- Definitional formula for `genLoewnerMatrix`. -/
theorem genLoewnerMatrix_def (x : m → ℂ) (y : n → ℂ) (fx : m → ℂ) (fy : n → ℂ) :
    genLoewnerMatrix x y fx fy = Matrix.of fun i j ↦ (fx i - fy j) / (x i - y j) := by rfl

@[simp] theorem genLoewnerMatrix_apply (x : m → ℂ) (y : n → ℂ) (fx : m → ℂ) (fy : n → ℂ)
    (i : m) (j : n) : genLoewnerMatrix x y fx fy i j = (fx i - fy j) / (x i - y j) := by rfl

/-- On `Fin m × Fin k` sample and support grids, `genLoewnerMatrix` coincides with canonical
`Complex.loewnerMatrix`. -/
@[simp] theorem genLoewnerMatrix_fin_eq {m k : ℕ} (z : Fin m → ℂ) (t : Fin k → ℂ)
    (fz : Fin m → ℂ) (ft : Fin k → ℂ) :
    genLoewnerMatrix z t fz ft = Complex.loewnerMatrix z fz t ft := by
  ext i j; simp [Complex.loewnerMatrix_apply]

/-- Left rank-2 Cauchy-like generator for a Loewner matrix. -/
def loewnerGenG (fx : m → ℂ) (α : ℂ) : Matrix m (Fin 2) ℂ :=
  Matrix.of fun i l ↦ if l = 0 then fx i / α else α

/-- Definitional formula for `loewnerGenG`. -/
theorem loewnerGenG_def (fx : m → ℂ) (α : ℂ) :
    loewnerGenG fx α = Matrix.of fun i l ↦ if l = 0 then fx i / α else α := by rfl

@[simp] theorem loewnerGenG_apply (fx : m → ℂ) (α : ℂ) (i : m) (l : Fin 2) :
    loewnerGenG fx α i l = if l = 0 then fx i / α else α := by rfl

/-- Right rank-2 Cauchy-like generator for a Loewner matrix. -/
def loewnerGenB (fy : n → ℂ) (α : ℂ) : Matrix (Fin 2) n ℂ :=
  Matrix.of fun l j ↦ if l = 0 then α else -fy j / α

/-- Definitional formula for `loewnerGenB`. -/
theorem loewnerGenB_def (fy : n → ℂ) (α : ℂ) :
    loewnerGenB fy α = Matrix.of fun l j ↦ if l = 0 then α else -fy j / α := by rfl

@[simp] theorem loewnerGenB_apply (fy : n → ℂ) (α : ℂ) (l : Fin 2) (j : n) :
    loewnerGenB fy α l j = if l = 0 then α else -fy j / α := by rfl

/-- Loewner matrix generator factorization (Section 5.2). -/
theorem cauchyLikeMatrix_loewnerGenerators (x : m → ℂ) (y : n → ℂ) (fx : m → ℂ) (fy : n → ℂ)
    {α : ℂ} (hα : α ≠ 0) :
    cauchyLikeMatrix x y (loewnerGenG fx α) (loewnerGenB fy α) = genLoewnerMatrix x y fx fy := by
  ext i j; simp only [cauchyLikeMatrix_apply, genLoewnerMatrix_apply, Fin.sum_univ_two,
    loewnerGenG_apply, loewnerGenB_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [div_mul_cancel₀ _ hα, mul_div_cancel₀ _ hα, ← sub_eq_add_neg]

/-- Sylvester displacement equation for `genLoewnerMatrix` when `∀ i j, x i ≠ y j` and `α ≠ 0`. -/
theorem genLoewnerMatrix_sylvester [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {x : m → ℂ} {y : n → ℂ} (hxy : ∀ i j, x i ≠ y j) (fx : m → ℂ) (fy : n → ℂ)
    {α : ℂ} (hα : α ≠ 0) :
    Matrix.diagonal x * genLoewnerMatrix x y fx fy -
        genLoewnerMatrix x y fx fy * Matrix.diagonal y = loewnerGenG fx α * loewnerGenB fy α :=
  (sylvester_iff_eq_cauchyLikeMatrix hxy (genLoewnerMatrix x y fx fy)
    (loewnerGenG fx α) (loewnerGenB fy α)).mpr
    (cauchyLikeMatrix_loewnerGenerators x y fx fy hα).symm

/-- Barycentric rational interpolant over a finite index type `k`. -/
def barycentricRationalEval [Fintype k] (t ft w : k → ℂ) (z : ℂ) : ℂ :=
  @dite ℂ (∃ j, z = t j ∧ w j ≠ 0) (Classical.propDecidable _)
    (fun h ↦ ft (Classical.choose h))
    (fun _ ↦ (∑ j : k, w j * ft j / (z - t j)) / (∑ j : k, w j / (z - t j)))

/-- Definitional formula for `barycentricRationalEval`. -/
theorem barycentricRationalEval_def [Fintype k] (t ft w : k → ℂ) (z : ℂ) :
    barycentricRationalEval t ft w z =
      @dite ℂ (∃ j, z = t j ∧ w j ≠ 0) (Classical.propDecidable _)
        (fun h ↦ ft (Classical.choose h))
        (fun _ ↦ (∑ j : k, w j * ft j / (z - t j)) / (∑ j : k, w j / (z - t j))) := by rfl

@[simp] theorem barycentricRationalEval_of_forall_ne [Fintype k] (t ft w : k → ℂ) {z : ℂ}
    (hz : ∀ j, z ≠ t j) :
    barycentricRationalEval t ft w z =
      (∑ j : k, w j * ft j / (z - t j)) / (∑ j : k, w j / (z - t j)) := by
  rw [barycentricRationalEval_def]; split_ifs with h
  · obtain ⟨j, hj, _⟩ := h; exact absurd hj (hz j)
  · rfl

/-- On `Fin (k + 1)`, `barycentricRationalEval` coincides with canonical `Complex.barycentricEval`.
-/
@[simp] theorem barycentricRationalEval_fin_succ_eq {k : ℕ} (t ft w : Fin (k + 1) → ℂ) (z : ℂ) :
    barycentricRationalEval t ft w z = Complex.barycentricEval t ft w z := by
  rw [barycentricRationalEval_def, Complex.barycentricEval_def, Complex.barycentricNum_def,
    Complex.barycentricDen_def]

/-- Support interpolation property (`paper.tex:923`): at any support point `t j` with `w j ≠ 0`,
`barycentricRationalEval t ft w (t j) = ft j` when `t` is injective. -/
@[simp] theorem barycentricRationalEval_support [Fintype k] {t ft w : k → ℂ}
    (ht : Function.Injective t) {j : k} (hw : w j ≠ 0) :
    barycentricRationalEval t ft w (t j) = ft j := by
  rw [barycentricRationalEval_def]; split_ifs with h
  · exact congrArg ft (ht (Classical.choose_spec h).1).symm
  · exact absurd ⟨j, rfl, hw⟩ h

private lemma barycentricRationalEval_eq_comp_equiv [Fintype k] {n : ℕ} (e : Fin (n + 1) ≃ k)
    {t ft w : k → ℂ} (ht : Function.Injective t) (z : ℂ) :
    barycentricRationalEval t ft w z =
      Complex.barycentricEval (t ∘ e) (ft ∘ e) (w ∘ e) z := by
  by_cases h : ∃ i : k, z = t i ∧ w i ≠ 0
  · obtain ⟨i, rfl, hwi⟩ := h
    have hi : t i = (t ∘ e) (e.symm i) := by simp
    rw [barycentricRationalEval_support ht hwi, hi,
      Complex.barycentricEval_support (ht.comp e.injective) (k := e.symm i) (by simpa using hwi)]
    simp
  · have h' : ¬ ∃ r : Fin (n + 1), z = (t ∘ e) r ∧ (w ∘ e) r ≠ 0 :=
      fun ⟨r, hr, hwr⟩ ↦ h ⟨e r, hr, hwr⟩
    rw [barycentricRationalEval_def, Complex.barycentricEval_def]
    split_ifs
    rw [Complex.barycentricNum_def, Complex.barycentricDen_def, ← e.sum_comp, ← e.sum_comp]
    rfl

/-- Removable-singularity support limit (`paper.tex:923`, `\lim_{z \to t_j} r_k(z) = f(t_j)`):
for injective support nodes `t` and `w j ≠ 0`, the barycentric quotient converges to `ft j` on the
punctured neighborhood `𝓝[≠] (t j)`. -/
theorem tendsto_barycentricRationalQuotient_support [Fintype k] {t ft w : k → ℂ}
    (ht : Function.Injective t) {j : k} (hw : w j ≠ 0) :
    Tendsto (fun z ↦ (∑ i : k, w i * ft i / (z - t i)) / (∑ i : k, w i / (z - t i)))
      (𝓝[≠] (t j)) (𝓝 (ft j)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  let e : Fin (n + 1) ≃ k := (Fintype.equivFinOfCardEq hn).symm
  have hlim := Complex.tendsto_barycentricEval_support (f := ft ∘ e) (β := w ∘ e)
    (ht.comp e.injective) (k := e.symm j) (by simpa [e] using hw)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hlim
  refine hlim.congr fun z ↦ ?_
  rw [Complex.barycentricNum_def, Complex.barycentricDen_def, ← e.sum_comp, ← e.sum_comp]
  rfl

/-- Support interpolation limit (`paper.tex:923`): `barycentricRationalEval t ft w z → ft j` as
`z → t j` (`z ≠ t j`) when `t` is injective and `w j ≠ 0`. -/
theorem tendsto_barycentricRationalEval_support [Fintype k] {t ft w : k → ℂ}
    (ht : Function.Injective t) {j : k} (hw : w j ≠ 0) :
    Tendsto (barycentricRationalEval t ft w) (𝓝[≠] (t j)) (𝓝 (ft j)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  let e : Fin (n + 1) ≃ k := (Fintype.equivFinOfCardEq hn).symm
  have hcont := Complex.continuousAt_barycentricEval_support (f := ft ∘ e) (β := w ∘ e)
    (ht.comp e.injective) (k := e.symm j) (by simpa [e] using hw)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hcont
  have heq : barycentricRationalEval t ft w = Complex.barycentricEval (t ∘ e) (ft ∘ e) (w ∘ e) :=
    funext (barycentricRationalEval_eq_comp_equiv e ht)
  rw [heq]
  have hval : Complex.barycentricEval (t ∘ e) (ft ∘ e) (w ∘ e) (t j) = ft j := by
    rw [← heq, barycentricRationalEval_support ht hw]
  simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of `barycentricRationalEval t ft w` at any support point `t j` with `w j ≠ 0` when
`t` is injective. -/
theorem continuousAt_barycentricRationalEval_support [Fintype k] {t ft w : k → ℂ}
    (ht : Function.Injective t) {j : k} (hw : w j ≠ 0) :
    ContinuousAt (barycentricRationalEval t ft w) (t j) := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, barycentricRationalEval_support ht hw]
  exact tendsto_barycentricRationalEval_support ht hw

/-- **AAA barycentric linearization equivalence** (Section 5.3). -/
theorem aaa_barycentric_linearization_tfae [Fintype k] (z fz : ℂ) (t ft w : k → ℂ)
    (hz : ∀ j, z ≠ t j) (hden : ∑ j : k, w j / (z - t j) ≠ 0) :
    List.TFAE
      [barycentricRationalEval t ft w z = fz,
        (∑ j : k, w j * (ft j / (z - t j))) = ∑ j : k, w j * (fz / (z - t j)),
        (∑ j : k, ((fz - ft j) / (z - t j)) * w j) = 0] := by
  rw [barycentricRationalEval_of_forall_ne t ft w hz]
  tfae_have 1 ↔ 2 := by
    have hnum : ∑ j : k, w j * ft j / (z - t j) = ∑ j : k, w j * (ft j / (z - t j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul : fz * ∑ j : k, w j / (z - t j) = ∑ j : k, w j * (fz / (z - t j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnum, div_eq_iff hden, hmul]
  tfae_have 2 ↔ 3 := by
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hc : (∑ j : k, (w j * (fz / (z - t j)) - w j * (ft j / (z - t j)))) =
        ∑ j : k, ((fz - ft j) / (z - t j)) * w j := Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc]
  tfae_finish

/-- Matrix-wide AAA linearization equivalence. -/
theorem aaa_barycentric_linearization_matrix_iff [Fintype k] (z fz : m → ℂ) (t ft w : k → ℂ)
    (hz : ∀ i j, z i ≠ t j) (hden : ∀ i, ∑ j : k, w j / (z i - t j) ≠ 0) :
    (∀ i, barycentricRationalEval t ft w (z i) = fz i) ↔ genLoewnerMatrix z t fz ft *ᵥ w = 0 := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  simpa [Matrix.mulVec, dotProduct, genLoewnerMatrix_apply] using
    (aaa_barycentric_linearization_tfae (z i) (fz i) t ft w (hz i) (hden i)).out 1 3

end LoewnerAndAAA

/-! ### Section 5.4: Vandermonde Sylvester Equation and DFT Cauchy-Like Factorization -/

section VandermondeDFT
variable {m : Type*}

/-- Rectangular Vandermonde matrix `V_{j, k} = x_j ^ k.val` backed by `Matrix.rectVandermonde`. -/
def vandermondeMatrix (x : m → ℂ) (n : ℕ) : Matrix m (Fin n) ℂ := Matrix.rectVandermonde x 1 n

/-- Definitional formula for `vandermondeMatrix`. -/
theorem vandermondeMatrix_def (x : m → ℂ) (n : ℕ) :
    vandermondeMatrix x n = Matrix.rectVandermonde x 1 n := by rfl

@[simp] theorem vandermondeMatrix_apply (x : m → ℂ) (n : ℕ) (j : m) (k : Fin n) :
    vandermondeMatrix x n j k = x j ^ (k : ℕ) := by
  simp [vandermondeMatrix_def, Matrix.rectVandermonde_apply]

/-- Cyclic left-shift permutation matrix `Q` on `Fin n`. -/
def cyclicLeftShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r k ↦ if (r : ℕ) = ((k : ℕ) + 1) % n then 1 else 0

/-- Definitional formula for `cyclicLeftShift`. -/
theorem cyclicLeftShift_def (n : ℕ) : cyclicLeftShift n =
    Matrix.of fun r k : Fin n ↦ if (r : ℕ) = ((k : ℕ) + 1) % n then 1 else 0 := by rfl

@[simp] theorem cyclicLeftShift_apply (n : ℕ) (r k : Fin n) :
    cyclicLeftShift n r k = if (r : ℕ) = ((k : ℕ) + 1) % n then 1 else 0 := by rfl

/-- For `[NeZero n]`, `cyclicLeftShift n` is `Matrix.circulant (Pi.single 1 1)`. -/
theorem cyclicLeftShift_eq_circulant (n : ℕ) [NeZero n] :
    cyclicLeftShift n = Matrix.circulant (Pi.single (1 : Fin n) (1 : ℂ)) := by
  ext r k; simp only [cyclicLeftShift_apply, Matrix.circulant_apply, Pi.single_apply,
    sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_add_mod, add_comm 1]

/-- Primitive `n`-th root of unity `ω = exp (2 * π * I / n)`. -/
def dftRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- Definitional formula for `dftRoot`. -/
theorem dftRoot_def (n : ℕ) : dftRoot n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

/-- Entrywise bridge expressing canonical `Matrix.posDFTMatrix n` via powers of `dftRoot n`. -/
theorem posDFTMatrix_apply_eq_dftRoot (n : ℕ) (j k : Fin n) :
    Matrix.posDFTMatrix n j k = dftRoot n ^ (j.val * k.val) / (Real.sqrt n : ℂ) := by
  rw [Matrix.posDFTMatrix_apply, dftRoot_def, ← Complex.exp_nat_mul, div_eq_mul_inv,
    mul_comm ((Real.sqrt n : ℂ)⁻¹)]
  congr 2; push_cast; ring

/-- Rectangular difference-Cauchy matrix `C_{i, j} = 1 / (x_i - y_j)`. -/
def rectCauchyMatrix {n : Type*} (x : m → ℂ) (y : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ (x i - y j)⁻¹

/-- Definitional formula for `rectCauchyMatrix`. -/
theorem rectCauchyMatrix_def {n : Type*} (x : m → ℂ) (y : n → ℂ) :
    rectCauchyMatrix x y = Matrix.of fun i j ↦ (x i - y j)⁻¹ := by rfl

@[simp] theorem rectCauchyMatrix_apply {n : Type*} (x : m → ℂ) (y : n → ℂ) (i : m) (j : n) :
    rectCauchyMatrix x y i j = (x i - y j)⁻¹ := by rfl

/-- On square `Fin n × Fin n` grids, `rectCauchyMatrix` coincides with canonical
`Matrix.cauchySubMatrix`. -/
@[simp] theorem rectCauchyMatrix_fin_eq_cauchySubMatrix {n : ℕ} (x y : Fin n → ℂ) :
    rectCauchyMatrix x y = Matrix.cauchySubMatrix x y := by
  ext i j; simp [Matrix.cauchySubMatrix_apply]

/-- On square `Fin n × Fin n` grids, `rectCauchyMatrix x y` equals `Matrix.cauchyMatrix x (-y)`. -/
theorem rectCauchyMatrix_fin_eq_cauchyMatrix {n : ℕ} (x y : Fin n → ℂ) :
    rectCauchyMatrix x y = Matrix.cauchyMatrix x (-y) := by
  rw [rectCauchyMatrix_fin_eq_cauchySubMatrix, Matrix.cauchySubMatrix_eq_cauchyMatrix]

private lemma dftRoot_pow_eq_one_iff (n : ℕ) [NeZero n] (k : ℕ) : dftRoot n ^ k = 1 ↔ n ∣ k := by
  have hp : dftRoot n ^ k = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
    rw [dftRoot_def, ← Complex.exp_nat_mul]; congr 1; ring
  rw [hp]; exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne n)

private lemma star_dftRoot (n : ℕ) [NeZero n] : star (dftRoot n) = dftRoot n ^ (n - 1) := by
  have h1 : star (dftRoot n) * dftRoot n = 1 := by
    rw [dftRoot_def, Complex.star_def, ← Complex.exp_conj,
      show (starRingEnd ℂ) (2 * Real.pi * Complex.I / (n : ℂ)) =
        -(2 * Real.pi * Complex.I / (n : ℂ)) by
        simp [div_eq_mul_inv, Complex.conj_ofReal, map_ofNat],
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : dftRoot n ^ (n - 1) * dftRoot n = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), dftRoot_pow_eq_one_iff]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma dft_root_sum_eq (n : ℕ) [NeZero n] (r : Fin n) (k : ℕ) :
    (∑ j : Fin n, star (dftRoot n ^ (j.val * r.val)) * dftRoot n ^ (j.val * k)) =
      if r.val = k % n then (n : ℂ) else 0 := by
  let ζ : ℂ := dftRoot n ^ ((n - 1) * r.val + k)
  have hterm : ∀ j : Fin n,
      star (dftRoot n ^ (j.val * r.val)) * dftRoot n ^ (j.val * k) = ζ ^ j.val := fun j ↦ by
    rw [star_pow, star_dftRoot, ← pow_mul, ← pow_add, ← pow_mul]
    exact congrArg (dftRoot n ^ ·) (by ring)
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hζ_eq : ζ = 1 ↔ r.val = k % n := by
    rw [dftRoot_pow_eq_one_iff, ← ZMod.natCast_eq_zero_iff]
    have hn1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, zero_sub, Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_mul, hn1, neg_one_mul, neg_add_eq_zero]
    exact ⟨fun h ↦ by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] using congrArg ZMod.val h,
      fun h ↦ ZMod.val_injective n (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] using h)⟩
  split_ifs with hrk
  · simp [hζ_eq.mpr hrk]
  · have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← pow_mul, mul_comm, pow_mul, (dftRoot_pow_eq_one_iff n n).mpr dvd_rfl, one_pow]
    rw [geom_sum_eq (fun h ↦ hrk (hζ_eq.mp h)), hζn, sub_self, zero_div]

private lemma star_sqrt_mul_sqrt (n : ℕ) :
    star (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **Unitary DFT diagonalization of the cyclic left-shift matrix** (Section 5.4, corrected)
stated on canonical `Matrix.posDFTMatrix n`. -/
theorem posDFTMatrix_diagonalize_cyclicLeftShift (n : ℕ) [NeZero n] :
    cyclicLeftShift n = (Matrix.posDFTMatrix n)ᴴ *
      Matrix.diagonal (fun k : Fin n ↦ dftRoot n ^ k.val) * Matrix.posDFTMatrix n := by
  ext r k; rw [cyclicLeftShift_apply, Matrix.mul_apply]
  have hentry : ∀ a : Fin n,
      ((Matrix.posDFTMatrix n)ᴴ * Matrix.diagonal fun k : Fin n ↦ dftRoot n ^ k.val) r a *
        Matrix.posDFTMatrix n a k =
        (n : ℂ)⁻¹ * (star (dftRoot n ^ (a.val * r.val)) * dftRoot n ^ (a.val * (k.val + 1))) := by
    intro a; rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, posDFTMatrix_apply_eq_dftRoot,
      posDFTMatrix_apply_eq_dftRoot, star_div₀, div_mul_eq_mul_div, div_mul_div_comm,
      star_sqrt_mul_sqrt, div_eq_inv_mul, pow_mul, mul_add, mul_one, pow_add, pow_mul]; ring
  simp_rw [hentry, ← Finset.mul_sum, dft_root_sum_eq]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  split_ifs with hrk
  · exact (inv_mul_cancel₀ hn0).symm
  · exact (mul_zero _).symm

private lemma vandermonde_sylv_entry (x : m → ℂ) (n : ℕ) [NeZero n] (j : m) (r : Fin n) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    x j * vandermondeMatrix x n j r - (vandermondeMatrix x n * cyclicLeftShift n) j r =
      (x j ^ n - 1) * eLast r := by
  intro eLast; let a₀ : Fin n := ⟨((r : ℕ) + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have ha₀ : a₀.val = ((r : ℕ) + 1) % n := by rfl
  have hshift : (vandermondeMatrix x n * cyclicLeftShift n) j r = x j ^ (((r : ℕ) + 1) % n) := by
    rw [Matrix.mul_apply]
    have hc : ∀ a : Fin n, vandermondeMatrix x n j a * cyclicLeftShift n a r =
        if a = a₀ then x j ^ (a₀ : ℕ) else 0 := fun a ↦ by
      simp only [vandermondeMatrix_apply, cyclicLeftShift_apply]
      by_cases ha : a = a₀
      · subst ha; simp [ha₀]
      · simp [ha, show (a : ℕ) ≠ ((r : ℕ) + 1) % n from fun h ↦ ha (Fin.ext h)]
    simp_rw [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha₀]
  rw [hshift, vandermondeMatrix_apply, ← pow_succ']; simp only [eLast, Pi.single_apply]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt r.isLt) with hlt | heq
  · have hrne : r ≠ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [Nat.mod_eq_of_lt hlt, hrne]
  · simp [show r = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ from Fin.ext (by dsimp; omega),
      Nat.sub_add_cancel (NeZero.pos n)]

/-- **Vandermonde Sylvester displacement equation** (Section 5.4, corrected
exponent `x_j ^ n - 1`). -/
theorem vandermonde_sylvester [Fintype m] [DecidableEq m] (x : m → ℂ) (n : ℕ) [NeZero n] :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    Matrix.diagonal x * vandermondeMatrix x n - vandermondeMatrix x n * cyclicLeftShift n =
      Matrix.vecMulVec (fun j ↦ x j ^ n - 1) eLast := by
  ext j k; rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.vecMulVec_apply]
  exact vandermonde_sylv_entry x n j k

/-- Multiplying `\label{eq:vand}` on the right by `(Matrix.posDFTMatrix n)ᴴ` gives a rank-1
Cauchy-like matrix. -/
theorem vandermonde_mul_posDFTMatrix_conjTranspose_eq_cauchyLike {x : m → ℂ} {n : ℕ} [NeZero n]
    (hx : ∀ j (k : Fin n), x j ≠ dftRoot n ^ k.val) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    vandermondeMatrix x n * (Matrix.posDFTMatrix n)ᴴ =
      cauchyLikeMatrix x (fun k : Fin n ↦ dftRoot n ^ k.val)
        (Matrix.replicateCol Unit fun j ↦ x j ^ n - 1)
        (Matrix.replicateRow Unit (eLast ᵥ* (Matrix.posDFTMatrix n)ᴴ)) := by
  intro eLast
  let F := Matrix.posDFTMatrix n
  let Λ := Matrix.diagonal (fun k : Fin n ↦ dftRoot n ^ k.val)
  have hQF : cyclicLeftShift n * Fᴴ = Fᴴ * Λ := by
    calc cyclicLeftShift n * Fᴴ = Fᴴ * Λ * (F * Fᴴ) := by
          dsimp only [F, Λ]
          rw [posDFTMatrix_diagonalize_cyclicLeftShift]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * Λ := by dsimp only [F]; rw [Matrix.posDFTMatrix_mul_conjTranspose_self,
          Matrix.mul_one]
  ext j k
  have hmul : (x j - dftRoot n ^ k.val) * (vandermondeMatrix x n * Fᴴ) j k =
      (x j ^ n - 1) * (eLast ᵥ* Fᴴ) k := by
    have h1 : (vandermondeMatrix x n * Fᴴ * Λ) j k =
        ((vandermondeMatrix x n * cyclicLeftShift n) * Fᴴ) j k := by
      rw [Matrix.mul_assoc, ← hQF, Matrix.mul_assoc]
    rw [Matrix.mul_diagonal] at h1
    calc (x j - dftRoot n ^ k.val) * (vandermondeMatrix x n * Fᴴ) j k
        = x j * (vandermondeMatrix x n * Fᴴ) j k -
            ((vandermondeMatrix x n * cyclicLeftShift n) * Fᴴ) j k := by rw [← h1]; ring
      _ = ∑ r : Fin n, (x j * vandermondeMatrix x n j r -
            (vandermondeMatrix x n * cyclicLeftShift n) j r) * Fᴴ r k := by
          simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin n, ((x j ^ n - 1) * eLast r) * Fᴴ r k :=
          Finset.sum_congr rfl fun r _ ↦ by rw [vandermonde_sylv_entry]
      _ = (x j ^ n - 1) * (eLast ᵥ* Fᴴ) k := by
          simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  rw [cauchyLikeMatrix_apply, Fintype.sum_unique]
  simp only [PUnit.default_eq_unit, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (hx j k)) (by rw [mul_comm, hmul])

/-- **Vandermonde-to-Cauchy-like factorization** (Section 5.4) stated on
canonical `Matrix.posDFTMatrix n` and `rectCauchyMatrix`. -/
theorem vandermonde_eq_diagonal_cauchy_diagonal_posDFTMatrix [Fintype m] [DecidableEq m]
    {x : m → ℂ} {n : ℕ} [NeZero n] (hx : ∀ j (k : Fin n), x j ≠ dftRoot n ^ k.val) :
    let eLast : Fin n → ℂ := Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ 1
    let g : m → ℂ := fun j ↦ x j ^ n - 1; let ωVec : Fin n → ℂ := fun k ↦ dftRoot n ^ k.val
    vandermondeMatrix x n = Matrix.diagonal g * rectCauchyMatrix x ωVec *
      Matrix.diagonal (eLast ᵥ* (Matrix.posDFTMatrix n)ᴴ) * Matrix.posDFTMatrix n := by
  intro eLast g ωVec
  have hCauchy : cauchyLikeMatrix x ωVec (Matrix.replicateCol Unit g)
        (Matrix.replicateRow Unit (eLast ᵥ* (Matrix.posDFTMatrix n)ᴴ)) =
      Matrix.diagonal g * rectCauchyMatrix x ωVec *
        Matrix.diagonal (eLast ᵥ* (Matrix.posDFTMatrix n)ᴴ) := by
    ext j k; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, cauchyLikeMatrix_apply,
      rectCauchyMatrix_apply, Fintype.sum_unique]; simp only [PUnit.default_eq_unit,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, div_eq_mul_inv]; ring
  calc vandermondeMatrix x n
      = vandermondeMatrix x n * ((Matrix.posDFTMatrix n)ᴴ * Matrix.posDFTMatrix n) := by
        rw [Matrix.posDFTMatrix_conjTranspose_mul_self n, Matrix.mul_one]
    _ = (vandermondeMatrix x n * (Matrix.posDFTMatrix n)ᴴ) * Matrix.posDFTMatrix n :=
        (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [vandermonde_mul_posDFTMatrix_conjTranspose_eq_cauchyLike hx, hCauchy]

/-- Concrete `n = 2` verification of the printed Section 5.4 typos (lines 1037–1040). -/
theorem vandermonde_printed_typos_counterexample :
    let x : Fin 1 → ℂ := fun _ ↦ 2
    let Fprinted : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun j k ↦ dftRoot 2 ^ ((j.val + 1) * (2 * (k.val + 1) - 1)) / (Real.sqrt 2 : ℂ)
    let Λprinted : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun k : Fin 2 ↦ dftRoot 2 ^ (2 * (k.val + 1))
    x 0 ^ (2 - 1) - 1 ≠ x 0 ^ 2 - 1 ∧ Fprintedᴴ * Λprinted * Fprinted ≠ cyclicLeftShift 2 := by
  intro x Fprinted Λprinted
  have hω : dftRoot 2 = -1 := by
    rw [dftRoot_def, show 2 * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  refine ⟨by norm_num [x], fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hlhs : (Fprintedᴴ * Λprinted * Fprinted) 0 0 = 1 := by
    rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fprinted,
      Λprinted, Matrix.of_apply, hω, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    norm_num [Complex.star_def]; field_simp; rw [hs]; norm_num
  have hrhs : cyclicLeftShift 2 0 0 = 0 := by simp [cyclicLeftShift_apply]
  rw [hlhs, hrhs] at h00; exact one_ne_zero h00

end VandermondeDFT

/-! ### Section 5.1 & Appendix C: Certified Row-Norm Upper Bounds and Exact Rejection Sampling -/

section CertifiedBoundsAndRejection
variable {m n p : Type*}

/-- Minimum squared pairwise distance `d_min^2(S, T) = min_{i ∈ T, j ∈ S} |x_i - y_j|²`
(Appendix C, `paper.tex:1421–1423`). -/
def minPairDistSq (x : m → ℂ) (y : n → ℂ) (S : Finset n) (T : Finset m)
    (hS : S.Nonempty) (hT : T.Nonempty) : ℝ :=
  (T ×ˢ S).inf' (hT.product hS) fun p ↦ Complex.normSq (x p.1 - y p.2)

/-- Definitional formula for `minPairDistSq`. -/
theorem minPairDistSq_def (x : m → ℂ) (y : n → ℂ) (S : Finset n) (T : Finset m)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    minPairDistSq x y S T hS hT =
      (T ×ˢ S).inf' (hT.product hS) fun p ↦ Complex.normSq (x p.1 - y p.2) := by rfl

/-- Maximum squared pairwise distance `d_max^2(S, T) = max_{i ∈ T, j ∈ S} |x_i - y_j|²`
(Appendix C, `paper.tex:1421–1423`). -/
def maxPairDistSq (x : m → ℂ) (y : n → ℂ) (S : Finset n) (T : Finset m)
    (hS : S.Nonempty) (hT : T.Nonempty) : ℝ :=
  (T ×ˢ S).sup' (hT.product hS) fun p ↦ Complex.normSq (x p.1 - y p.2)

/-- Definitional formula for `maxPairDistSq`. -/
theorem maxPairDistSq_def (x : m → ℂ) (y : n → ℂ) (S : Finset n) (T : Finset m)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    maxPairDistSq x y S T hS hT =
      (T ×ˢ S).sup' (hT.product hS) fun p ↦ Complex.normSq (x p.1 - y p.2) := by rfl

/-- Lower-bound property `minPairDistSq x y S T hS hT ≤ |x i - y j|²` for `i ∈ T` and `j ∈ S`. -/
theorem minPairDistSq_le_normSq (x : m → ℂ) (y : n → ℂ) {S : Finset n} {T : Finset m}
    (hS : S.Nonempty) (hT : T.Nonempty) {i : m} (hi : i ∈ T) {j : n} (hj : j ∈ S) :
    minPairDistSq x y S T hS hT ≤ Complex.normSq (x i - y j) := by
  rw [minPairDistSq_def]
  exact Finset.inf'_le (fun p : m × n ↦ Complex.normSq (x p.1 - y p.2))
    (show (i, j) ∈ T ×ˢ S from Finset.mem_product.mpr ⟨hi, hj⟩)

/-- Upper-bound property `|x i - y j|² ≤ maxPairDistSq x y S T hS hT` for `i ∈ T` and `j ∈ S`. -/
theorem normSq_le_maxPairDistSq (x : m → ℂ) (y : n → ℂ) {S : Finset n} {T : Finset m}
    (hS : S.Nonempty) (hT : T.Nonempty) {i : m} (hi : i ∈ T) {j : n} (hj : j ∈ S) :
    Complex.normSq (x i - y j) ≤ maxPairDistSq x y S T hS hT := by
  rw [maxPairDistSq_def]
  exact Finset.le_sup' (fun p : m × n ↦ Complex.normSq (x p.1 - y p.2))
    (show (i, j) ∈ T ×ˢ S from Finset.mem_product.mpr ⟨hi, hj⟩)

/-- Strict positivity of `minPairDistSq` when target and source nodes in `T × S` are disjoint. -/
theorem minPairDistSq_pos_of_forall_ne (x : m → ℂ) (y : n → ℂ) {S : Finset n} {T : Finset m}
    (hS : S.Nonempty) (hT : T.Nonempty) (hxy : ∀ i ∈ T, ∀ j ∈ S, x i ≠ y j) :
    0 < minPairDistSq x y S T hS hT := by
  rw [minPairDistSq_def, Finset.lt_inf'_iff]
  rintro ⟨i, j⟩ hij; rw [Finset.mem_product] at hij
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (hxy i hij.1 j hij.2))

private lemma minPairDistSq_anti_right (x : m → ℂ) (y : n → ℂ) {S : Finset n}
    {T T_leaf : Finset m} (hS : S.Nonempty) (hL : T_leaf.Nonempty) (hsub : T_leaf ⊆ T) :
    minPairDistSq x y S T hS (hL.mono hsub) ≤ minPairDistSq x y S T_leaf hS hL := by
  rw [minPairDistSq_def, minPairDistSq_def]
  exact Finset.inf'_mono (f := fun p : m × n ↦ Complex.normSq (x p.1 - y p.2))
    (Finset.product_subset_product_left hsub) (hL.product hS)

private lemma maxPairDistSq_mono_right (x : m → ℂ) (y : n → ℂ) {S : Finset n}
    {T T_leaf : Finset m} (hS : S.Nonempty) (hL : T_leaf.Nonempty) (hsub : T_leaf ⊆ T) :
    maxPairDistSq x y S T_leaf hS hL ≤ maxPairDistSq x y S T hS (hL.mono hsub) := by
  rw [maxPairDistSq_def, maxPairDistSq_def]
  exact Finset.sup'_mono (f := fun p : m × n ↦ Complex.normSq (x p.1 - y p.2))
    (Finset.product_subset_product_left hsub) (hL.product hS)

/-- Precomputation acceptance monotonicity (`\label{alg:gbub-precompute}`, lines 1465–1468):
if a source cell `S` and target cell `T` satisfy `d_max^2(S, T) ≤ ν * d_min^2(S, T)` for `0 ≤ ν`,
then every nonempty target leaf `T_leaf ⊆ T` satisfies
`d_max^2(S, T_leaf) ≤ ν * d_min^2(S, T_leaf)` and brackets `|x i - y j|²` on `T_leaf × S`. -/
theorem quadtreeCell_criterion_mono (x : m → ℂ) (y : n → ℂ) {S : Finset n} {T T_leaf : Finset m}
    {ν : ℝ} (hν : 0 ≤ ν) (hS : S.Nonempty) (hL : T_leaf.Nonempty) (hsub : T_leaf ⊆ T)
    (hcrit : maxPairDistSq x y S T hS (hL.mono hsub) ≤
      ν * minPairDistSq x y S T hS (hL.mono hsub)) :
    maxPairDistSq x y S T_leaf hS hL ≤ ν * minPairDistSq x y S T_leaf hS hL ∧
      ∀ i ∈ T_leaf, ∀ j ∈ S,
        minPairDistSq x y S T_leaf hS hL ≤ Complex.normSq (x i - y j) ∧
          Complex.normSq (x i - y j) ≤ maxPairDistSq x y S T_leaf hS hL :=
  ⟨(maxPairDistSq_mono_right x y hS hL hsub).trans
    (hcrit.trans (mul_le_mul_of_nonneg_left (minPairDistSq_anti_right x y hS hL hsub) hν)),
    fun _ hi _ hj ↦ ⟨minPairDistSq_le_normSq x y hS hL hi hj,
      normSq_le_maxPairDistSq x y hS hL hi hj⟩⟩

/-- Block Gram matrix `H_S = ∑ j ∈ S, B[:, j] B[:, j]ᴴ` (Appendix C, line 1427). -/
def blockGram (B : Matrix p n ℂ) (S : Finset n) : Matrix p p ℂ :=
  ∑ j ∈ S, Matrix.vecMulVec (fun l ↦ B l j) (fun l ↦ star (B l j))

/-- Definitional formula for `blockGram`. -/
theorem blockGram_def (B : Matrix p n ℂ) (S : Finset n) :
    blockGram B S = ∑ j ∈ S, Matrix.vecMulVec (fun l ↦ B l j) (fun l ↦ star (B l j)) := by rfl

@[simp] theorem blockGram_apply (B : Matrix p n ℂ) (S : Finset n) (a b : p) :
    blockGram B S a b = ∑ j ∈ S, B a j * star (B b j) := by
  simp [blockGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `blockGram B S` is Hermitian for every source block `S`. -/
theorem blockGram_isHermitian (B : Matrix p n ℂ) (S : Finset n) : (blockGram B S).IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Quadratic-form identity for `blockGram B S`. -/
theorem blockGram_quadForm_eq [Fintype p] (B : Matrix p n ℂ) (S : Finset n) (g : p → ℂ) :
    g ⬝ᵥ (blockGram B S *ᵥ star g) = ∑ j ∈ S, (Complex.normSq (∑ l : p, g l * B l j) : ℂ) := by
  have h1 : g ⬝ᵥ (blockGram B S *ᵥ star g) =
      ∑ a : p, ∑ b : p, ∑ j ∈ S, (g a * B a j) * star (g b * B b j) := by
    simp only [dotProduct, Matrix.mulVec, blockGram_apply, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun j _ ↦ by simp only [star_mul]; ring
  have h2 : ∑ j ∈ S, (Complex.normSq (∑ l : p, g l * B l j) : ℂ) =
      ∑ j ∈ S, ∑ a : p, ∑ b : p, (g a * B a j) * star (g b * B b j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [star_sum, Finset.mul_sum]
  rw [h1, h2]; simp_rw [Finset.sum_comm (t := S)]

/-- Real part of `blockGram` quadratic form equals `∑ j ∈ S, Complex.normSq (∑ l, g l * B l j)`.
-/
theorem blockGram_quadForm_re_eq [Fintype p] (B : Matrix p n ℂ) (S : Finset n) (g : p → ℂ) :
    (g ⬝ᵥ (blockGram B S *ᵥ star g)).re = ∑ j ∈ S, Complex.normSq (∑ l : p, g l * B l j) := by
  rw [blockGram_quadForm_eq, Complex.re_sum]; simp

/-- **Single-block two-sided Barnes–Hut bound** (Appendix C, lines 1430–1444). -/
theorem cauchyBlock_twoSided_bound [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ)
    (B : Matrix p n ℂ) (S : Finset n) (i : m) {dMin dMax ν : ℝ} (hdMin : 0 < dMin)
    (hdMax : dMax ≤ ν * dMin)
    (hdist : ∀ j ∈ S, dMin ≤ Complex.normSq (x i - y j) ∧ Complex.normSq (x i - y j) ≤ dMax) :
    let blockNormSq := ∑ j ∈ S, Complex.normSq (cauchyLikeMatrix x y G B i j)
    let est := dMin⁻¹ * ((fun l ↦ G i l) ⬝ᵥ (blockGram B S *ᵥ star fun l ↦ G i l)).re
    blockNormSq ≤ est ∧ est ≤ ν * blockNormSq := by
  intro blockNormSq est
  have hest : est = dMin⁻¹ * ∑ j ∈ S, Complex.normSq (∑ l : p, G i l * B l j) := by
    simp only [est, blockGram_quadForm_re_eq]
  have hblock : blockNormSq =
      ∑ j ∈ S, Complex.normSq (∑ l : p, G i l * B l j) / Complex.normSq (x i - y j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [cauchyLikeMatrix_apply, Complex.normSq_div]
  rw [hest, hblock]; constructor
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [div_eq_mul_inv, mul_comm dMin⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hdMin (hdist j hj).1) (Complex.normSq_nonneg _)
  · rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · simp
    · have hdMax_pos : 0 < dMax := lt_of_lt_of_le hdMin ((hdist j₀ hj₀).1.trans (hdist j₀ hj₀).2)
      have hν_pos : 0 < ν := pos_of_mul_pos_left (lt_of_lt_of_le hdMax_pos hdMax) hdMin.le
      have hinv : dMin⁻¹ ≤ ν * dMax⁻¹ := by
        rw [← one_div dMin, ← one_div dMax, mul_one_div, div_le_div_iff₀ hdMin hdMax_pos, one_mul]
        exact hdMax
      have h1 : dMin⁻¹ * ∑ j ∈ S, Complex.normSq (∑ l : p, G i l * B l j) ≤
          ν * (dMax⁻¹ * ∑ j ∈ S, Complex.normSq (∑ l : p, G i l * B l j)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hν_pos.le)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hdj : 0 < Complex.normSq (x i - y j) := lt_of_lt_of_le hdMin (hdist j hj).1
      rw [div_eq_mul_inv, mul_comm dMax⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hdj (hdist j hj).2) (Complex.normSq_nonneg _)

/-- Single-block Barnes–Hut bound directly in terms of `minPairDistSq` and `maxPairDistSq` on
`(S, {i})` (`paper.tex:1430–1444`). -/
theorem cauchyBlock_twoSided_bound_singleton [Fintype p] (x : m → ℂ) (y : n → ℂ)
    (G : Matrix m p ℂ) (B : Matrix p n ℂ) {S : Finset n} (hS : S.Nonempty) (i : m) {ν : ℝ}
    (hxy : ∀ j ∈ S, x i ≠ y j)
    (hdMax : maxPairDistSq x y S {i} hS (Finset.singleton_nonempty i) ≤
      ν * minPairDistSq x y S {i} hS (Finset.singleton_nonempty i)) :
    let dMin := minPairDistSq x y S {i} hS (Finset.singleton_nonempty i)
    let blockNormSq := ∑ j ∈ S, Complex.normSq (cauchyLikeMatrix x y G B i j)
    let est := dMin⁻¹ * ((fun l ↦ G i l) ⬝ᵥ (blockGram B S *ᵥ star fun l ↦ G i l)).re
    blockNormSq ≤ est ∧ est ≤ ν * blockNormSq :=
  cauchyBlock_twoSided_bound x y G B S i
    (minPairDistSq_pos_of_forall_ne x y hS (Finset.singleton_nonempty i) fun _ hr j hj ↦
      Finset.mem_singleton.mp hr ▸ hxy j hj)
    hdMax fun _ hj ↦
      ⟨minPairDistSq_le_normSq x y hS (Finset.singleton_nonempty i) (Finset.mem_singleton_self i)
        hj,
       normSq_le_maxPairDistSq x y hS (Finset.singleton_nonempty i) (Finset.mem_singleton_self i)
        hj⟩

/-- Online Barnes–Hut / quadtree row-norm upper bound `u_i` from Algorithm 8
(`\label{alg:gbub-online}`, lines 1490–1520). -/
def cauchyRowNormOnlineBound [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ)
    (B : Matrix p n ℂ) (aggs : List (Finset n × ℝ × ℝ)) (exactLeaves : List (Finset n))
    (i : m) : ℝ :=
  (aggs.map fun e ↦
      e.2.1⁻¹ * ((fun l ↦ G i l) ⬝ᵥ (blockGram B e.1 *ᵥ star fun l ↦ G i l)).re).sum +
    (exactLeaves.map fun s ↦
      ∑ j ∈ s, Complex.normSq (∑ l : p, G i l * B l j) / Complex.normSq (x i - y j)).sum

/-- Definitional formula for `cauchyRowNormOnlineBound`. -/
theorem cauchyRowNormOnlineBound_def [Fintype p] (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ)
    (B : Matrix p n ℂ) (aggs : List (Finset n × ℝ × ℝ)) (exactLeaves : List (Finset n))
    (i : m) : cauchyRowNormOnlineBound x y G B aggs exactLeaves i =
      (aggs.map fun e ↦
          e.2.1⁻¹ * ((fun l ↦ G i l) ⬝ᵥ (blockGram B e.1 *ᵥ star fun l ↦ G i l)).re).sum +
        (exactLeaves.map fun s ↦
          ∑ j ∈ s, Complex.normSq (∑ l : p, G i l * B l j) / Complex.normSq (x i - y j)).sum :=
  by rfl

private lemma list_partition_sum_eq_univ [Fintype n] (L : List (Finset n))
    (hdisj : L.Pairwise Disjoint) (hcover : ∀ j : n, ∃ s ∈ L, j ∈ s) (f : n → ℝ) :
    (L.map fun s ↦ ∑ j ∈ s, f j).sum = ∑ j : n, f j := by
  classical
  have hswap : (L.map fun s ↦ ∑ j ∈ s, f j).sum =
      ∑ j : n, (L.map fun s ↦ if j ∈ s then f j else 0).sum := by
    clear hdisj hcover; induction L with
    | nil => simp
    | cons a t ih =>
      have ha : ∑ j ∈ a, f j = ∑ j : n, if j ∈ a then f j else 0 := by simp [Finset.sum_ite_mem]
      simp only [List.map_cons, List.sum_cons, ih, ha, ← Finset.sum_add_distrib]
  rw [hswap]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpoint : ∀ (M : List (Finset n)), M.Pairwise Disjoint → (∃ s ∈ M, j ∈ s) →
      (M.map fun s ↦ if j ∈ s then f j else 0).sum = f j := by
    intro M hMd ⟨s, hs, hjs⟩; induction M generalizing s with
    | nil => simp at hs
    | cons a t ih =>
      have hdt := (List.pairwise_cons.mp hMd).2; have hdat := (List.pairwise_cons.mp hMd).1
      simp only [List.map_cons, List.sum_cons]; by_cases hja : j ∈ a
      · have htail : (t.map fun b ↦ if j ∈ b then f j else 0).sum = 0 :=
          List.sum_eq_zero fun x hx ↦ by
            obtain ⟨b, hbt, rfl⟩ := List.mem_map.mp hx
            simp [Finset.disjoint_left.mp (hdat b hbt) hja]
        simp [hja, htail]
      · rcases List.mem_cons.mp hs with rfl | hst
        · exact absurd hjs hja
        · simp [hja, ih hdt s hst hjs]
  exact hpoint L hdisj (hcover j)

/-- **Certified Barnes–Hut / interaction-list row-norm upper bound** (Appendix C,
`\label{eq:gbub-goal}` and Algorithm 8 `\label{alg:gbub-online}`). -/
theorem cauchyRowNormUpperBound_certified [Fintype n] [Fintype p]
    (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ) (B : Matrix p n ℂ)
    (aggs : List (Finset n × ℝ × ℝ)) (exactLeaves : List (Finset n)) (i : m) {ν : ℝ}
    (hν : 1 ≤ ν) (hdisj : (aggs.map Prod.fst ++ exactLeaves).Pairwise Disjoint)
    (hcover : ∀ j : n, ∃ s ∈ aggs.map Prod.fst ++ exactLeaves, j ∈ s)
    (haggs : ∀ e ∈ aggs, 0 < e.2.1 ∧ e.2.2 ≤ ν * e.2.1 ∧
      ∀ j ∈ e.1, e.2.1 ≤ Complex.normSq (x i - y j) ∧ Complex.normSq (x i - y j) ≤ e.2.2) :
    let A := cauchyLikeMatrix x y G B; let u := cauchyRowNormOnlineBound x y G B aggs exactLeaves i
    rowNormSq A i ≤ u ∧ u ≤ ν * rowNormSq A i := by
  intro A u; let f : n → ℝ := fun j ↦ Complex.normSq (A i j)
  have hf_eq : ∀ j : n, f j =
      Complex.normSq (∑ l : p, G i l * B l j) / Complex.normSq (x i - y j) := fun j ↦ by
    simp only [f, A, cauchyLikeMatrix_apply, Complex.normSq_div]
  have hpart : rowNormSq A i =
      (aggs.map fun e ↦ ∑ j ∈ e.1, f j).sum + (exactLeaves.map fun s ↦ ∑ j ∈ s, f j).sum := by
    have hsum := list_partition_sum_eq_univ (aggs.map Prod.fst ++ exactLeaves) hdisj hcover f
    simpa [rowNormSq_def, f, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      using hsum.symm
  have haggs_bd : (aggs.map fun e ↦ ∑ j ∈ e.1, f j).sum ≤ (aggs.map fun e ↦
        e.2.1⁻¹ * ((fun l ↦ G i l) ⬝ᵥ (blockGram B e.1 *ᵥ star fun l ↦ G i l)).re).sum ∧
      (aggs.map fun e ↦ e.2.1⁻¹ *
        ((fun l ↦ G i l) ⬝ᵥ (blockGram B e.1 *ᵥ star fun l ↦ G i l)).re).sum ≤
        ν * (aggs.map fun e ↦ ∑ j ∈ e.1, f j).sum := by
    clear hdisj hcover hpart; induction aggs with
    | nil => simp
    | cons a t ih =>
      have ha := cauchyBlock_twoSided_bound x y G B a.1 i (haggs a List.mem_cons_self).1
        (haggs a List.mem_cons_self).2.1 (haggs a List.mem_cons_self).2.2
      obtain ⟨ht1, ht2⟩ := ih fun e he ↦ haggs e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact ⟨add_le_add ha.1 ht1, add_le_add ha.2 ht2⟩
  have hexact_eq : (exactLeaves.map fun s ↦ ∑ j ∈ s, f j).sum = (exactLeaves.map fun s ↦
      ∑ j ∈ s, Complex.normSq (∑ l : p, G i l * B l j) / Complex.normSq (x i - y j)).sum :=
    congrArg List.sum (List.map_congr_left fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ hf_eq j)
  have hexact_nn : 0 ≤ (exactLeaves.map fun s ↦ ∑ j ∈ s, f j).sum := by
    clear hdisj hcover hpart haggs_bd hexact_eq; induction exactLeaves with
    | nil => simp
    | cons s t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _) ih
  have hexact_le : (exactLeaves.map fun s ↦ ∑ j ∈ s, f j).sum ≤
      ν * (exactLeaves.map fun s ↦ ∑ j ∈ s, f j).sum := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hν hexact_nn
  dsimp only [u]; rw [hpart, cauchyRowNormOnlineBound_def, ← hexact_eq, mul_add]
  exact ⟨add_le_add haggs_bd.1 (le_refl _), add_le_add haggs_bd.2 hexact_le⟩

/-- **Exact rejection-sampling correctness** (Section 5.1 & Algorithm 4, lines 829–856). -/
theorem rejectionSampling_conditional_eq [Fintype m] {w u : m → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hwu : ∀ i, w i ≤ u i) (hw_pos : 0 < ∑ j : m, w j) :
    let p : m → ℝ := fun i ↦ u i / ∑ j : m, u j; let a : m → ℝ := fun i ↦ w i / u i
    let pAcc : ℝ := ∑ j : m, p j * a j
    0 < pAcc ∧ ∀ i : m, (p i * a i) / pAcc = w i / ∑ j : m, w j := by
  intro p a pAcc
  have hu_pos : 0 < ∑ j : m, u j := lt_of_lt_of_le hw_pos (Finset.sum_le_sum fun j _ ↦ hwu j)
  have hjoint : ∀ i : m, p i * a i = w i / ∑ j : m, u j := fun i ↦ by
    by_cases hui : u i = 0
    · simp [p, a, hui, le_antisymm (hui ▸ hwu i) (hw_nonneg i)]
    · dsimp only [p, a]; field_simp [hui]
  have hpAcc : pAcc = (∑ j : m, w j) / ∑ j : m, u j := by simp only [pAcc, hjoint, ← Finset.sum_div]
  refine ⟨hpAcc ▸ div_pos hw_pos hu_pos, fun i ↦ ?_⟩
  rw [hjoint i, hpAcc, div_div_div_cancel_right₀ hu_pos.ne']

/-- **Rejection-sampling acceptance-rate lower bound**: `1 / ν ≤ pAcc` when `u i ≤ ν * w i`. -/
theorem rejectionSampling_acceptProb_ge [Fintype m] {w u : m → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hwu : ∀ i, w i ≤ u i) (hu_le : ∀ i, u i ≤ ν * w i)
    (hw_pos : 0 < ∑ j : m, w j) :
    1 / ν ≤ ∑ j : m, (u j / ∑ k : m, u k) * (w j / u j) := by
  have hu_pos : 0 < ∑ j : m, u j := lt_of_lt_of_le hw_pos (Finset.sum_le_sum fun j _ ↦ hwu j)
  have hsum_u : ∑ j : m, u j ≤ ν * ∑ j : m, w j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hu_le j
  have hjoint : ∀ j : m, (u j / ∑ k : m, u k) * (w j / u j) = w j / ∑ k : m, u k := fun j ↦ by
    by_cases huj : u j = 0
    · simp [huj, le_antisymm (huj ▸ hwu j) (hw_nonneg j)]
    · field_simp [huj]
  simp_rw [hjoint, ← Finset.sum_div]
  rw [div_le_div_iff₀ hν hu_pos, one_mul, mul_comm]; exact hsum_u

/-- **End-to-end certified Cauchy-like RPLU sampling theorem** (Algorithms 4 and 8). -/
theorem cauchyRejectionSampling_certified [Fintype m] [Fintype n] [Fintype p]
    (x : m → ℂ) (y : n → ℂ) (G : Matrix m p ℂ) (B : Matrix p n ℂ)
    (aggs : m → List (Finset n × ℝ × ℝ)) (exactLeaves : m → List (Finset n)) {ν : ℝ}
    (hν : 1 ≤ ν) (hA : cauchyLikeMatrix x y G B ≠ 0)
    (hdisj : ∀ i, ((aggs i).map Prod.fst ++ exactLeaves i).Pairwise Disjoint)
    (hcover : ∀ i (j : n), ∃ s ∈ (aggs i).map Prod.fst ++ exactLeaves i, j ∈ s)
    (haggs : ∀ i, ∀ e ∈ aggs i, 0 < e.2.1 ∧ e.2.2 ≤ ν * e.2.1 ∧
      ∀ j ∈ e.1, e.2.1 ≤ Complex.normSq (x i - y j) ∧ Complex.normSq (x i - y j) ≤ e.2.2) :
    let A := cauchyLikeMatrix x y G B; let w : m → ℝ := fun i ↦ rowNormSq A i
    let u : m → ℝ := fun i ↦ cauchyRowNormOnlineBound x y G B (aggs i) (exactLeaves i) i
    let pProp : m → ℝ := fun i ↦ u i / ∑ r : m, u r; let aAcc : m → ℝ := fun i ↦ w i / u i
    let pAcc : ℝ := ∑ r : m, pProp r * aAcc r
    1 / ν ≤ pAcc ∧ ∀ i j, ((pProp i * aAcc i) / pAcc) * (Complex.normSq (A i j) / w i) =
      Complex.normSq (A i j) / frobNormSq A := by
  intro A w u pProp aAcc pAcc
  have hbd : ∀ i, w i ≤ u i ∧ u i ≤ ν * w i := fun i ↦
    cauchyRowNormUpperBound_certified x y G B (aggs i) (exactLeaves i) i hν
      (hdisj i) (hcover i) (haggs i)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ rowNormSq_nonneg A i
  have hw_pos : 0 < ∑ r : m, w r :=
    frobNormSq_eq_sum_rowNormSq A ▸ frobNormSq_pos_of_ne_zero hA
  have hcond := rejectionSampling_conditional_eq hw_nn (fun i ↦ (hbd i).1) hw_pos
  have hrate := rejectionSampling_acceptProb_ge (lt_of_lt_of_le zero_lt_one hν) hw_nn
    (fun i ↦ (hbd i).1) (fun i ↦ (hbd i).2) hw_pos
  refine ⟨hrate, fun i j ↦ ?_⟩
  rw [hcond.2 i, ← frobNormSq_eq_sum_rowNormSq A]
  exact twoStagePivotProb_eq A i j

end CertifiedBoundsAndRejection

end Papers.arxiv_2601_22344

end
