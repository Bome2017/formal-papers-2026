module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Zhang, Zhen Yang, Haozhao Wang, Ru
   Zhang, Yongfeng Huang, "EnCAgg: Enhanced Clustering Aggregation for Robust Federated Learning
   against Dynamic Model Poisoning", arXiv:2605.22506, https://arxiv.org/abs/2605.22506.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# PCA Projection and High-Dimensional Distance Bound for EnCAgg

This module formalizes Section 4.2.1 ("Gradient Projecting", `main.tex:179-191`), Section 5.2
Case 2 Lemma 1 (`main.tex:504-540`), and Section 6.2.5 ("Adaptive Attack", `main.tex:824-840`) of
Zhang, Yang, Wang, Zhang, and Huang, *EnCAgg: Enhanced Clustering Aggregation for Robust Federated
Learning against Dynamic Model Poisoning* (`arXiv:2605.22506`).

All results are proved unconditionally under standard Lean axioms on `EuclideanSpace ℝ (Fin d)`
using Mathlib's Hermitian matrix spectral theorem (`Matrix.IsHermitian.eigenvectorBasis`,
`LinearMap.IsSymmetric.eigenvalues`) and bridged to TauCeti's `Matrix.sampleCovariance`.

## Main definitions

* `Papers.arxiv_2605_22506.sampleMean`: sample mean of `n` gradient vectors in `ℝ^d`.
* `Papers.arxiv_2605_22506.centeredGradMatrix`: `d × n` matrix of centered gradients.
* `Papers.arxiv_2605_22506.unbiasedSampleCov`: unbiased sample covariance matrix
  `Σ = (1 / (n - 1)) ∑_i (g_i - ḡ)(g_i - ḡ)ᵀ`.
* `Papers.arxiv_2605_22506.pcaEigenvalues`, `Papers.arxiv_2605_22506.pcaEigenvectorBasis`:
  descending eigenvalues `λ₁ ≥ λ₂ ≥ … ≥ λ_d ≥ 0` and orthonormal eigenbasis of `unbiasedSampleCov`.
* `Papers.arxiv_2605_22506.pcaProject2D`, `Papers.arxiv_2605_22506.canonicalPCAProject2D`:
  projection onto the top two principal directions (`main.tex:183`).

## Main results

* `Papers.arxiv_2605_22506.unbiasedSampleCov_eq_smul_sampleCovariance`: exact scaling bridge to
  `TauCeti`'s `Matrix.sampleCovariance`.
* `Papers.arxiv_2605_22506.sq_inner_sub_le_two_mul_eigenvalue`: directional variance spread bound
  `⟪g_m - g_a, u_ℓ⟫^2 ≤ 2 (n - 1) λ_ℓ` (`main.tex:528`), plus exact attainment
  `Papers.arxiv_2605_22506.sq_sub_eq_two_mul_sum_sq_sub_extreme`.
* `Papers.arxiv_2605_22506.pca_high_dim_dist_sq_le`: sharp repaired Section 5.2 Lemma 1
  (`‖g_m - g_a‖^2 ≤ γ^2 ε^2 + 2 (n - 1) (d - 2) λ₂`, `main.tex:504-540`).
* `Papers.arxiv_2605_22506.pca_high_dim_dist_sq_le_floor`: exact floor-bound specialization
  matching `main.tex:510` when `‖P₂(g_m - g_a)‖ ≤ ⌊γ⌋ ε` (or `γ ∈ ℕ`).
* `Papers.arxiv_2605_22506.lemma1_floor_counterexample`: non-degenerate counterexample with
  `n = 6, d = 3, γ = 3/2, ε = 1, λ₁ > λ₂ > λ₃ > 0` showing that the literal `⌊γ⌋^2` RHS of
  `main.tex:510` fails for non-integer `γ` under hypothesis `main.tex:506`.
* `Papers.arxiv_2605_22506.adaptive_attack_pca_invisible`,
  `Papers.arxiv_2605_22506.adaptive_attack_norm_sq`: Section 6.2.5 adaptive attack projection
  invisibility and orthogonal norm decomposition (`main.tex:826-839`).
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_22506

section SampleCovariance

/-- Sample mean `(1 / n) ∑_{i=1}^n g_i` of `n` gradient vectors in `ℝ^d`. -/
noncomputable def sampleMean {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, g i

/-- If the sample sum vanishes, then `sampleMean g = 0`. -/
theorem sampleMean_eq_zero_of_sum_eq_zero {n d : ℕ} {g : Fin n → EuclideanSpace ℝ (Fin d)}
    (hsum : ∑ i : Fin n, g i = 0) : sampleMean g = 0 := by
  rw [sampleMean, hsum, smul_zero]

/-- The `d × n` matrix whose `i`-th column is the centered gradient `g i - sampleMean g`. -/
noncomputable def centeredGradMatrix {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (g i - sampleMean g) j

/-- Unbiased sample covariance matrix
`Σ = (1 / (n - 1)) ∑_{i=1}^n (g_i - ḡ)(g_i - ḡ)ᵀ` of `n` gradient vectors in `ℝ^d`
(Section 4.2.1, `main.tex:181`; Section 5.2 Lemma 1, `main.tex:528`). -/
noncomputable def unbiasedSampleCov {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / ((n : ℝ) - 1)) • (centeredGradMatrix g * (centeredGradMatrix g)ᵀ)

/-- Entrywise formula for `unbiasedSampleCov`. -/
theorem unbiasedSampleCov_apply {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    unbiasedSampleCov g a b =
      (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, (g i - sampleMean g) a * (g i - sampleMean g) b := by
  simp only [unbiasedSampleCov, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, centeredGradMatrix, Matrix.of_apply]

/-- Exact scaling bridge between `unbiasedSampleCov` and `TauCeti`'s `Matrix.sampleCovariance`. -/
theorem unbiasedSampleCov_eq_smul_sampleCovariance {n d : ℕ} (hn : 2 ≤ n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    unbiasedSampleCov g =
      ((n : ℝ) / ((n : ℝ) - 1)) • Matrix.sampleCovariance (centeredGradMatrix g) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [unbiasedSampleCov, Matrix.sampleCovariance_def]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Fintype.card_fin]
  have hscalar : (1 / ((n : ℝ) - 1)) = ((n : ℝ) / ((n : ℝ) - 1)) * (1 / (n : ℝ)) := by
    field_simp
  rw [← mul_assoc, hscalar]

/-- `unbiasedSampleCov g` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_unbiasedSampleCov {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unbiasedSampleCov g).IsHermitian := by
  rw [Matrix.IsHermitian, unbiasedSampleCov]
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- Quadratic form identity: for any direction `u ∈ ℝ^d`,
`⟪u, Σ u⟫ = (1 / (n - 1)) ∑_{i=1}^n ⟪g_i - ḡ, u⟫^2`. -/
theorem inner_toEuclideanLin_unbiasedSampleCov {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin (unbiasedSampleCov g) u⟫ =
      (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ⟪g i - sampleMean g, u⟫ ^ 2 := by
  have hinner_eval : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, u⟫ = ∑ a : Fin d, v a * u a := fun v ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
  calc
    ∑ a : Fin d, (∑ b : Fin d, unbiasedSampleCov g a b * u b) * u a
        = ∑ a : Fin d, ∑ b : Fin d, unbiasedSampleCov g a b * u b * u a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ a : Fin d, ∑ b : Fin d,
          (1 / ((n : ℝ) - 1)) *
            ∑ i : Fin n, ((g i - sampleMean g) a * u a) * ((g i - sampleMean g) b * u b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [unbiasedSampleCov_apply, mul_assoc, mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (1 / ((n : ℝ) - 1)) * ∑ i : Fin n,
          (∑ a : Fin d, (g i - sampleMean g) a * u a) *
            (∑ b : Fin d, (g i - sampleMean g) b * u b) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          trans ∑ b : Fin d, ∑ i : Fin n,
              ∑ a : Fin d, ((g i - sampleMean g) a * u a) * ((g i - sampleMean g) b * u b)
          · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
    _ = (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ⟪g i - sampleMean g, u⟫ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hinner_eval, sq]

/-- For `n ≥ 2`, `unbiasedSampleCov g` is positive semidefinite. -/
theorem posSemidef_unbiasedSampleCov {n d : ℕ} (hn : 2 ≤ n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unbiasedSampleCov g).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_unbiasedSampleCov g, fun x ↦ ?_⟩
  have hquad := inner_toEuclideanLin_unbiasedSampleCov g (WithLp.toLp 2 x)
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hnn : 0 ≤ (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ⟪g i - sampleMean g, WithLp.toLp 2 x⟫ ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one hnm1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdot : star x ⬝ᵥ unbiasedSampleCov g *ᵥ x =
      ⟪WithLp.toLp 2 x, Matrix.toEuclideanLin (unbiasedSampleCov g) (WithLp.toLp 2 x)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, mul_comm]
  rw [hdot, hquad]
  exact hnn

end SampleCovariance

section OneDimVarianceSpread

/-- **Sharp 1D pairwise spread inequality** (`main.tex:526-528`):
for any real vector `x : Fin n → ℝ`, indices `m, a : Fin n`, and center `μ : ℝ`,
`(x m - x a)^2 ≤ 2 * ∑ i, (x i - μ)^2`. -/
theorem sq_sub_le_two_mul_sum_sq_sub {n : ℕ} (x : Fin n → ℝ) (m a : Fin n) (μ : ℝ) :
    (x m - x a) ^ 2 ≤ 2 * ∑ i : Fin n, (x i - μ) ^ 2 := by
  by_cases hma : m = a
  · subst hma
    have hnonneg : 0 ≤ ∑ i : Fin n, (x i - μ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  · have hpair : (x m - x a) ^ 2 ≤ 2 * ((x m - μ) ^ 2 + (x a - μ) ^ 2) := by
      have hsq : 0 ≤ ((x m - μ) + (x a - μ)) ^ 2 := sq_nonneg _
      nlinarith
    have hsub : ({m, a} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le : (x m - μ) ^ 2 + (x a - μ) ^ 2 ≤ ∑ i : Fin n, (x i - μ) ^ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ ↦ sq_nonneg (x i - μ))
      simpa [Finset.sum_pair hma] using hle
    linarith

/-- Sharpness of `sq_sub_le_two_mul_sum_sq_sub` (`main.tex:526-528`): equality holds when `x m = t`,
`x a = -t` (`m ≠ a`), and all remaining `n - 2` samples equal the mean `0`. -/
theorem sq_sub_eq_two_mul_sum_sq_sub_extreme {n : ℕ} {m a : Fin n} (hma : m ≠ a) (t : ℝ) :
    let x : Fin n → ℝ := fun i ↦ if i = m then t else if i = a then -t else 0
    (1 / (n : ℝ)) * (∑ i : Fin n, x i) = 0 ∧
      (x m - x a) ^ 2 = 2 * ∑ i : Fin n, (x i - 0) ^ 2 := by
  intro x
  have hsum_zero : ∑ i : Fin n, x i = 0 := by
    have h1 : ∑ i : Fin n, x i = ∑ i ∈ ({m, a} : Finset (Fin n)), x i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, hi.1, hi.2]
    rw [h1, Finset.sum_pair hma]
    simp [x, hma.symm]
  have hsum_sq : ∑ i : Fin n, (x i - 0) ^ 2 = 2 * t ^ 2 := by
    have h1 : ∑ i : Fin n, (x i - 0) ^ 2 =
        ∑ i ∈ ({m, a} : Finset (Fin n)), (x i - 0) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, hi.1, hi.2]
    rw [h1, Finset.sum_pair hma]
    simp [x, hma.symm]
    ring
  refine ⟨by rw [hsum_zero, mul_zero], ?_⟩
  rw [hsum_sq]
  simp only [x, ite_true, hma.symm, ite_false]
  ring

/-- **Directional variance bound along any unit eigenvector** (`main.tex:528`):
if `n ≥ 2` and `u` is a unit eigenvector of `unbiasedSampleCov g` with eigenvalue `lam`, then
`⟪g m - g a, u⟫^2 ≤ 2 * (n - 1) * lam` for all `m, a : Fin n`. -/
theorem sq_inner_sub_le_two_mul_eigenvalue {n d : ℕ} (hn : 2 ≤ n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (hu_norm : ‖u‖ = 1) {lam : ℝ}
    (heig : Matrix.toEuclideanLin (unbiasedSampleCov g) u = lam • u) (m a : Fin n) :
    ⟪g m - g a, u⟫ ^ 2 ≤ 2 * ((n : ℝ) - 1) * lam := by
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hquad := inner_toEuclideanLin_unbiasedSampleCov g u
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hquad
  have hsum_eq : ∑ i : Fin n, ⟪g i - sampleMean g, u⟫ ^ 2 = ((n : ℝ) - 1) * lam := by
    have hmul := congrArg (fun z : ℝ ↦ ((n : ℝ) - 1) * z) hquad
    rw [← mul_assoc, mul_one_div_cancel hnm1_pos.ne', one_mul] at hmul
    exact hmul.symm
  have hspread := sq_sub_le_two_mul_sum_sq_sub (fun i ↦ ⟪g i, u⟫) m a ⟪sampleMean g, u⟫
  have hrew : ∀ i : Fin n, ⟪g i, u⟫ - ⟪sampleMean g, u⟫ = ⟪g i - sampleMean g, u⟫ := fun i ↦ by
    rw [inner_sub_left]
  simp_rw [hrew, hsum_eq] at hspread
  rw [inner_sub_left]
  linarith

end OneDimVarianceSpread

section PCASpectrumAndLemma1

/-- Descending eigenvalues `λ₁ ≥ λ₂ ≥ … ≥ λ_d` of `unbiasedSampleCov g` (0-indexed: index `0` is
`λ₁` and index `1` is `λ₂`). -/
noncomputable def pcaEigenvalues {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_unbiasedSampleCov g)).eigenvalues
    finrank_euclideanSpace_fin

/-- Orthonormal eigenbasis `{u₁, …, u_d}` of `unbiasedSampleCov g` corresponding to
`pcaEigenvalues g`. -/
noncomputable def pcaEigenvectorBasis {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_unbiasedSampleCov g)).eigenvectorBasis
    finrank_euclideanSpace_fin

/-- `pcaEigenvalues g` is sorted in descending order (`Antitone`). -/
theorem pcaEigenvalues_antitone {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    Antitone (pcaEigenvalues g) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Each `pcaEigenvectorBasis g ℓ` is an eigenvector of `unbiasedSampleCov g` with eigenvalue
`pcaEigenvalues g ℓ`. -/
theorem toEuclideanLin_pcaEigenvectorBasis {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) :
    Matrix.toEuclideanLin (unbiasedSampleCov g) (pcaEigenvectorBasis g ℓ) =
      pcaEigenvalues g ℓ • pcaEigenvectorBasis g ℓ :=
  LinearMap.IsSymmetric.apply_eigenvectorBasis _ _ ℓ

/-- For `n ≥ 2`, all eigenvalues of `unbiasedSampleCov g` are nonnegative. -/
theorem pcaEigenvalues_nonneg {n d : ℕ} (hn : 2 ≤ n) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) : 0 ≤ pcaEigenvalues g ℓ := by
  have hquad := inner_toEuclideanLin_unbiasedSampleCov g (pcaEigenvectorBasis g ℓ)
  rw [toEuclideanLin_pcaEigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq,
    (pcaEigenvectorBasis g).orthonormal.1 ℓ, one_pow, mul_one] at hquad
  rw [hquad]
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  exact mul_nonneg (div_nonneg zero_le_one hnm1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Projection onto the top two orthonormal directions `u 0, u 1` (`main.tex:183`). -/
noncomputable def pcaProject2D {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪v, u ⟨0, by omega⟩⟫, ⟪v, u ⟨1, by omega⟩⟫]

/-- Canonical 2D PCA projection using `pcaEigenvectorBasis g` (`main.tex:183`). -/
noncomputable def canonicalPCAProject2D {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d))
    (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 2) :=
  pcaProject2D (pcaEigenvectorBasis g) hd v

/-- Linearity of `pcaProject2D` on vector differences. -/
theorem pcaProject2D_sub {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    pcaProject2D u hd (v - w) = pcaProject2D u hd v - pcaProject2D u hd w := by
  ext i
  fin_cases i
  · simp [pcaProject2D, inner_sub_left]
  · simp [pcaProject2D, inner_sub_left]

/-- Linearity of `pcaProject2D` on sums. -/
theorem pcaProject2D_add {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    pcaProject2D u hd (v + w) = pcaProject2D u hd v + pcaProject2D u hd w := by
  ext i
  fin_cases i
  · simp [pcaProject2D, inner_add_left]
  · simp [pcaProject2D, inner_add_left]

/-- Squared Euclidean norm of `pcaProject2D u hd v`. -/
theorem norm_sq_pcaProject2D {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖pcaProject2D u hd v‖ ^ 2 =
      ⟪v, u ⟨0, by omega⟩⟫ ^ 2 + ⟪v, u ⟨1, by omega⟩⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [pcaProject2D, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- **Parseval decomposition into top-2 PCA subspace and tail coordinates** (`main.tex:516-518`):
`‖v‖^2 = ‖P₂(v)‖^2 + ∑_{ℓ ≥ 2} ⟪v, u_ℓ⟫^2`. -/
theorem norm_sq_eq_pcaProject2D_add_tail {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 =
      ‖pcaProject2D u hd v‖ ^ 2 +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1), ⟪v, u ℓ⟫ ^ 2 := by
  rw [← u.sum_sq_inner_left v, norm_sq_pcaProject2D]
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun ℓ : Fin d ↦ 2 ≤ ℓ.1) (f := fun ℓ : Fin d ↦ ⟪v, u ℓ⟫ ^ 2)).symm
  rw [hpart, add_comm]
  congr 1
  have htop : Finset.univ.filter (fun ℓ : Fin d ↦ ¬ 2 ≤ ℓ.1) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  rw [htop, Finset.sum_pair hne]

/-- The canonical 2D PCA projection is non-expansive:
`‖canonicalPCAProject2D g hd v - canonicalPCAProject2D g hd w‖ ≤ ‖v - w‖`. -/
theorem norm_canonicalPCAProject2D_sub_le {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d))
    (hd : 2 ≤ d) (v w : EuclideanSpace ℝ (Fin d)) :
    ‖canonicalPCAProject2D g hd v - canonicalPCAProject2D g hd w‖ ≤ ‖v - w‖ := by
  have hparseval := norm_sq_eq_pcaProject2D_add_tail (pcaEigenvectorBasis g) hd (v - w)
  rw [pcaProject2D_sub] at hparseval
  have htail_nn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1),
      ⟪v - w, pcaEigenvectorBasis g ℓ⟫ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖canonicalPCAProject2D g hd v - canonicalPCAProject2D g hd w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    rw [canonicalPCAProject2D, canonicalPCAProject2D]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Tail sum bound in arbitrary PCA eigenbasis** (`main.tex:533`):
for any orthonormal eigenbasis `u` of `unbiasedSampleCov g` with eigenvalues `lam` satisfying
`lam ℓ ≤ lam2` for all `ℓ ≥ 2`,
`∑_{ℓ ≥ 2} ⟪g_m - g_a, u_ℓ⟫^2 ≤ 2 * (n - 1) * (d - 2) * lam2`. -/
theorem pca_tail_sum_le_of_basis {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lam : Fin d → ℝ) (lam2 : ℝ)
    (heig : ∀ ℓ : Fin d, Matrix.toEuclideanLin (unbiasedSampleCov g) (u ℓ) = lam ℓ • u ℓ)
    (hlam : ∀ ℓ : Fin d, 2 ≤ ℓ.1 → lam ℓ ≤ lam2) (m a : Fin n) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1), ⟪g m - g a, u ℓ⟫ ^ 2 ≤
      2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2 := by
  have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hterm : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1),
      ⟪g m - g a, u ℓ⟫ ^ 2 ≤ 2 * ((n : ℝ) - 1) * lam2 := by
    intro ℓ hℓ
    have hge : 2 ≤ ℓ.1 := (Finset.mem_filter.mp hℓ).2
    have h1 := sq_inner_sub_le_two_mul_eigenvalue hn g (u ℓ) (u.orthonormal.1 ℓ) (heig ℓ) m a
    have h2 : 2 * ((n : ℝ) - 1) * lam ℓ ≤ 2 * ((n : ℝ) - 1) * lam2 :=
      mul_le_mul_of_nonneg_left (hlam ℓ hge) (by linarith)
    exact h1.trans h2
  have hcard : (Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1)).card = d - 2 := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun ℓ : Fin d ↦ 2 ≤ ℓ.1)
    have htop : Finset.univ.filter (fun ℓ : Fin d ↦ ¬ 2 ≤ ℓ.1) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
    rw [htop, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  calc
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1), ⟪g m - g a, u ℓ⟫ ^ 2
        ≤ ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ 2 ≤ ℓ.1),
            (2 * ((n : ℝ) - 1) * lam2) := Finset.sum_le_sum hterm
    _ = ((d - 2 : ℕ) : ℝ) * (2 * ((n : ℝ) - 1) * lam2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2 := by
          rw [Nat.cast_sub hd, Nat.cast_ofNat]
          ring

/-- **Section 5.2 Case 2 Lemma 1 — Sharp Repaired Bound (arbitrary PCA eigenbasis)**
(`main.tex:504-540`):
if `‖P₂(g_m) - P₂(g_a)‖ ≤ γ * ε`, then
`‖g_m - g_a‖^2 ≤ γ^2 * ε^2 + 2 * (n - 1) * (d - 2) * lam2`. -/
theorem pca_high_dim_dist_sq_le_of_basis {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d))
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (lam : Fin d → ℝ) (lam2 : ℝ)
    (heig : ∀ ℓ : Fin d, Matrix.toEuclideanLin (unbiasedSampleCov g) (u ℓ) = lam ℓ • u ℓ)
    (hlam : ∀ ℓ : Fin d, 2 ≤ ℓ.1 → lam ℓ ≤ lam2)
    (m a : Fin n) {γ ε : ℝ}
    (hproj : ‖pcaProject2D u hd (g m) - pcaProject2D u hd (g a)‖ ≤ γ * ε) :
    ‖g m - g a‖ ^ 2 ≤ γ ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * lam2 := by
  rw [norm_sq_eq_pcaProject2D_add_tail u hd (g m - g a), pcaProject2D_sub]
  have hproj_sq : ‖pcaProject2D u hd (g m) - pcaProject2D u hd (g a)‖ ^ 2 ≤ γ ^ 2 * ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hproj 2
    simpa [mul_pow] using h1
  have htail := pca_tail_sum_le_of_basis hn hd g u lam lam2 heig hlam m a
  linarith

/-- **Section 5.2 Case 2 Lemma 1 — Sharp Repaired Bound (canonical PCA eigenbasis)**
(`main.tex:504-540`):
under `‖P₂(g_m) - P₂(g_a)‖ ≤ γ * ε`,
`‖g_m - g_a‖^2 ≤ γ^2 * ε^2 + 2 * (n - 1) * (d - 2) * λ₂`. -/
theorem pca_high_dim_dist_sq_le {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (m a : Fin n) {γ ε : ℝ}
    (hproj : ‖canonicalPCAProject2D g hd (g m) - canonicalPCAProject2D g hd (g a)‖ ≤ γ * ε) :
    ‖g m - g a‖ ^ 2 ≤
      γ ^ 2 * ε ^ 2 + 2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩ :=
  pca_high_dim_dist_sq_le_of_basis hn hd g (pcaEigenvectorBasis g) (pcaEigenvalues g)
    (pcaEigenvalues g ⟨1, by omega⟩) (toEuclideanLin_pcaEigenvectorBasis g)
    (fun ℓ hℓ ↦ pcaEigenvalues_antitone g (show (⟨1, by omega⟩ : Fin d) ≤ ℓ by
      exact Fin.mk_le_mk.mpr (by omega)))
    m a hproj

/-- **Section 5.2 Case 2 Lemma 1 — Floor-Bound Specialization** (`main.tex:501, 510`):
when the 2D projected distance satisfies Assumption 4's floor bound
`‖P₂(g_m) - P₂(g_a)‖ ≤ ⌊γ⌋₊ * ε` (or when `γ ∈ ℕ`), the exact `⌊γ⌋₊^2` bound of `main.tex:510`
holds. -/
theorem pca_high_dim_dist_sq_le_floor {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (m a : Fin n) {γ ε : ℝ}
    (hproj : ‖canonicalPCAProject2D g hd (g m) - canonicalPCAProject2D g hd (g a)‖ ≤
      (Nat.floor γ : ℝ) * ε) :
    ‖g m - g a‖ ^ 2 ≤
      (Nat.floor γ : ℝ) ^ 2 * ε ^ 2 +
        2 * ((n : ℝ) - 1) * ((d : ℝ) - 2) * pcaEigenvalues g ⟨1, by omega⟩ :=
  pca_high_dim_dist_sq_le hn hd g m a hproj

end PCASpectrumAndLemma1

section DiagonalSpectrumHelper

/-- For a diagonal real matrix `Matrix.diagonal dvec` with `Antitone dvec`, the descending
Hermitian eigenvalues `eigenvalues` coincide with `dvec`. -/
theorem eigenvalues_diagonal_of_antitone {d : ℕ} {dvec : Fin d → ℝ} (hanti : Antitone dvec) :
    ∀ hA : (Matrix.diagonal dvec).IsHermitian,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        finrank_euclideanSpace_fin = dvec := by
  intro hA
  set A : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal dvec
  have heig_cast : ∀ i : Fin d,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin i =
        hA.eigenvalues₀ (i.cast (Fintype.card_fin d).symm) := by
    have hgen : ∀ {m₁ m₂ : ℕ} (h₁ : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = m₁)
        (h₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = m₂) (hm : m₁ = m₂) (i : Fin m₁),
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues h₁ i =
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues h₂ (i.cast hm) := by
      rintro _ _ h₁ h₂ rfl i
      rfl
    intro i
    exact hgen finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin d).symm i
  have hroots : A.charpoly.roots = Multiset.map dvec Finset.univ.val := by
    rw [Matrix.charpoly_diagonal]
    have hprod_ne : (∏ i : Fin d, (Polynomial.X - Polynomial.C (dvec i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (dvec i)
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_eig : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa [Function.comp_def] using hA.roots_charpoly_eq_eigenvalues₀
  have hms_eq : Multiset.map dvec Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    rw [← hroots, hroots_eig]
  have hcoe_ofFn : ∀ {m : ℕ} (f : Fin m → ℝ),
      (List.ofFn f : Multiset ℝ) = Multiset.map f Finset.univ.val := fun {m} f ↦ by
    have hfin : ((List.finRange m : List (Fin m)) : Multiset (Fin m)) = Finset.univ.val := by
      refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_finRange m))
        Finset.univ.nodup).mpr fun x ↦ ?_
      simp
    rw [List.ofFn_eq_map, ← hfin]
    rfl
  have hperm : (List.ofFn dvec).Perm (List.ofFn hA.eigenvalues₀) := by
    rw [← Multiset.coe_eq_coe, hcoe_ofFn, hcoe_ofFn, hms_eq]
  have hsorted_dvec : (List.ofFn dvec).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hanti hij.le
  have hsorted_eig : (List.ofFn hA.eigenvalues₀).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hA.eigenvalues₀_antitone hij.le
  have hlist_eq : List.ofFn dvec = List.ofFn hA.eigenvalues₀ :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hsorted_dvec hsorted_eig hperm
  ext i
  rw [heig_cast]
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist_eq
  simpa [List.getElem?_ofFn] using hget.symm

/-- If `unbiasedSampleCov g = Matrix.diagonal dvec` with `Antitone dvec`, then
`pcaEigenvalues g = dvec`. -/
theorem pcaEigenvalues_eq_of_cov_eq_diagonal {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d)) {dvec : Fin d → ℝ}
    (hcov : unbiasedSampleCov g = Matrix.diagonal dvec) (hanti : Antitone dvec) :
    pcaEigenvalues g = dvec := by
  have hgen : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian),
      M = Matrix.diagonal dvec →
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace_fin =
        dvec := by
    rintro _ hM rfl
    exact eigenvalues_diagonal_of_antitone hanti hM
  exact hgen (unbiasedSampleCov g) (isHermitian_unbiasedSampleCov g) hcov

end DiagonalSpectrumHelper

section Lemma1Counterexample

/-- Concrete 6-sample, 3-dimensional gradient family with strictly positive distinct covariance
eigenvalues `λ₁ = 9/40 > λ₂ = 1/250 > λ₃ = 1/1000 > 0`, used to witness the discrepancy between
hypothesis `main.tex:506` (`‖g_m - g_a‖ ≤ γ ε`) and conclusion `main.tex:510` (`⌊γ⌋^2 ε^2 + …`)
for non-integer `γ = 3/2`. -/
noncomputable def lemma1CounterexampleGrads : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![(3 : ℝ) / 4, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-(3 : ℝ) / 4, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, (1 : ℝ) / 10, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -(1 : ℝ) / 10, 0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![0, 0, (1 : ℝ) / 20]
  | ⟨5, _⟩ => WithLp.toLp 2 ![0, 0, -(1 : ℝ) / 20]

private lemma sampleMean_lemma1CounterexampleGrads :
    sampleMean lemma1CounterexampleGrads = 0 := by
  ext j
  simp only [sampleMean, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_six, PiLp.add_apply,
    PiLp.zero_apply, lemma1CounterexampleGrads]
  fin_cases j <;> norm_num

private lemma unbiasedSampleCov_lemma1CounterexampleGrads :
    unbiasedSampleCov lemma1CounterexampleGrads =
      Matrix.diagonal ![(9 : ℝ) / 40, (1 : ℝ) / 250, (1 : ℝ) / 1000] := by
  ext a b
  rw [unbiasedSampleCov_apply, sampleMean_lemma1CounterexampleGrads]
  simp only [sub_zero, Fin.sum_univ_six, lemma1CounterexampleGrads, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma pcaEigenvalues_lemma1CounterexampleGrads :
    pcaEigenvalues lemma1CounterexampleGrads =
      ![(9 : ℝ) / 40, (1 : ℝ) / 250, (1 : ℝ) / 1000] := by
  have hanti : Antitone ![(9 : ℝ) / 40, (1 : ℝ) / 250, (1 : ℝ) / 1000] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  exact pcaEigenvalues_eq_of_cov_eq_diagonal lemma1CounterexampleGrads
    unbiasedSampleCov_lemma1CounterexampleGrads hanti

/-- **Formalization Note Counterexample to Literal Section 5.2 Lemma 1 (`main.tex:504-511`)**:
for `n = 6`, `d = 3`, `γ = 3/2`, `ε = 1`, and `g = lemma1CounterexampleGrads` (whose covariance
eigenvalues satisfy `λ₁ = 9/40 > λ₂ = 1/250 > λ₃ = 1/1000 > 0`), the projected distance satisfies
`‖P₂(g 0) - P₂(g 1)‖ = 3/2 ≤ γ * ε`, yet the literal `⌊γ⌋₊^2` bound `main.tex:510` fails:
`⌊3/2⌋₊^2 * 1^2 + 2 * (6 - 1) * (3 - 2) * λ₂ = 26/25 < 9/4 = ‖g 0 - g 1‖^2`. -/
theorem lemma1_floor_counterexample :
    0 < pcaEigenvalues lemma1CounterexampleGrads ⟨1, by decide⟩ ∧
      pcaEigenvalues lemma1CounterexampleGrads ⟨1, by decide⟩ <
        pcaEigenvalues lemma1CounterexampleGrads ⟨0, by decide⟩ ∧
      ‖canonicalPCAProject2D lemma1CounterexampleGrads (by decide) (lemma1CounterexampleGrads 0) -
          canonicalPCAProject2D lemma1CounterexampleGrads (by decide)
            (lemma1CounterexampleGrads 1)‖ ≤ (3 / 2 : ℝ) * 1 ∧
      (Nat.floor (3 / 2 : ℝ) : ℝ) ^ 2 * (1 : ℝ) ^ 2 +
          2 * ((6 : ℝ) - 1) * ((3 : ℝ) - 2) *
            pcaEigenvalues lemma1CounterexampleGrads ⟨1, by decide⟩ <
        ‖lemma1CounterexampleGrads 0 - lemma1CounterexampleGrads 1‖ ^ 2 := by
  set g := lemma1CounterexampleGrads
  have heig_all := pcaEigenvalues_lemma1CounterexampleGrads
  have hlam0 : pcaEigenvalues g ⟨0, by decide⟩ = 9 / 40 := by
    simpa [g] using congrFun heig_all ⟨0, by decide⟩
  have hlam1 : pcaEigenvalues g ⟨1, by decide⟩ = 1 / 250 := by
    simpa [g] using congrFun heig_all ⟨1, by decide⟩
  have hlam2 : pcaEigenvalues g ⟨2, by decide⟩ = 1 / 1000 := by
    simpa [g] using congrFun heig_all ⟨2, by decide⟩
  have hdiff_norm : ‖g 0 - g 1‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, g,
      lemma1CounterexampleGrads, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hdiff_eig : Matrix.toEuclideanLin (unbiasedSampleCov g) (g 0 - g 1) =
      ((9 : ℝ) / 40) • (g 0 - g 1) := by
    ext j
    simp only [g, unbiasedSampleCov_lemma1CounterexampleGrads, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      lemma1CounterexampleGrads, Matrix.mulVec_diagonal]
    fin_cases j <;> norm_num
  have horth : ⟪g 0 - g 1, pcaEigenvectorBasis g ⟨2, by decide⟩⟫ = 0 := by
    set u2 := pcaEigenvectorBasis g ⟨2, by decide⟩
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_unbiasedSampleCov g)
    have hlhs : ⟪Matrix.toEuclideanLin (unbiasedSampleCov g) (g 0 - g 1), u2⟫ =
        ((9 : ℝ) / 40) * ⟪g 0 - g 1, u2⟫ := by
      rw [hdiff_eig, inner_smul_left, RCLike.conj_to_real]
    have hrhs : ⟪g 0 - g 1, Matrix.toEuclideanLin (unbiasedSampleCov g) u2⟫ =
        ((1 : ℝ) / 1000) * ⟪g 0 - g 1, u2⟫ := by
      rw [toEuclideanLin_pcaEigenvectorBasis, hlam2, inner_smul_right]
    have heq : ((9 : ℝ) / 40) * ⟪g 0 - g 1, u2⟫ = ((1 : ℝ) / 1000) * ⟪g 0 - g 1, u2⟫ := by
      rw [← hlhs, ← hrhs]
      exact hsym (g 0 - g 1) u2
    linarith
  have hproj_sq :
      ‖canonicalPCAProject2D g (by decide) (g 0) - canonicalPCAProject2D g (by decide) (g 1)‖ ^ 2 =
        9 / 4 := by
    have hparseval := norm_sq_eq_pcaProject2D_add_tail (pcaEigenvectorBasis g) (by decide)
      (g 0 - g 1)
    rw [pcaProject2D_sub] at hparseval
    have hfilt : Finset.univ.filter (fun ℓ : Fin 3 ↦ 2 ≤ ℓ.1) = {⟨2, by decide⟩} := by
      ext ℓ
      fin_cases ℓ <;> simp
    rw [hfilt, Finset.sum_singleton, horth, zero_pow (by decide), add_zero] at hparseval
    change ‖pcaProject2D (pcaEigenvectorBasis g) (by decide) (g 0) -
      pcaProject2D (pcaEigenvectorBasis g) (by decide) (g 1)‖ ^ 2 = 9 / 4
    linarith [hparseval, hdiff_norm]
  have hproj_le :
      ‖canonicalPCAProject2D g (by decide) (g 0) - canonicalPCAProject2D g (by decide) (g 1)‖ ≤
        (3 / 2 : ℝ) * 1 := by
    have hnn := norm_nonneg (canonicalPCAProject2D g (by decide) (g 0) -
      canonicalPCAProject2D g (by decide) (g 1))
    nlinarith
  have hfloor : Nat.floor (3 / 2 : ℝ) = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨by rw [hlam1]; norm_num, by rw [hlam0, hlam1]; norm_num, hproj_le, ?_⟩
  rw [hfloor, hlam1, hdiff_norm]
  norm_num

end Lemma1Counterexample

section AdaptiveAttack

/-- **Section 6.2.5 Adaptive Attack — Projection Invisibility** (`main.tex:826-839`):
if `g_adv = g_ref + δ_par + δ_perp` and `δ_perp` lies in the orthogonal complement of the top-2
PCA subspace (`pcaProject2D u hd δ_perp = 0`), then `δ_perp` leaves the 2D projection unchanged. -/
theorem adaptive_attack_pca_invisible {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (g_ref δ_par δ_perp : EuclideanSpace ℝ (Fin d))
    (hperp : pcaProject2D u hd δ_perp = 0) :
    pcaProject2D u hd (g_ref + δ_par + δ_perp) = pcaProject2D u hd (g_ref + δ_par) := by
  rw [pcaProject2D_add, hperp, add_zero]

/-- **Section 6.2.5 Adaptive Attack — High-Dimensional Orthogonal Norm Decomposition**
(`main.tex:826-839`):
if `δ_par` lies in the top-2 PCA subspace (`∀ ℓ ≥ 2, ⟪δ_par, u ℓ⟫ = 0`) and `δ_perp` lies in its
orthogonal complement (`pcaProject2D u hd δ_perp = 0`), then
`‖(g_ref + δ_par + δ_perp) - g_ref‖^2 = ‖δ_par‖^2 + ‖δ_perp‖^2`. -/
theorem adaptive_attack_norm_sq {d : ℕ}
    (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (hd : 2 ≤ d)
    (g_ref δ_par δ_perp : EuclideanSpace ℝ (Fin d))
    (hpar : ∀ ℓ : Fin d, 2 ≤ ℓ.1 → ⟪δ_par, u ℓ⟫ = 0)
    (hperp : pcaProject2D u hd δ_perp = 0) :
    ‖(g_ref + δ_par + δ_perp) - g_ref‖ ^ 2 = ‖δ_par‖ ^ 2 + ‖δ_perp‖ ^ 2 := by
  have hsub : (g_ref + δ_par + δ_perp) - g_ref = δ_par + δ_perp := by abel
  rw [hsub]
  have hperp0 : ⟪δ_perp, u ⟨0, by omega⟩⟫ = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hperp
    simpa [pcaProject2D] using h0
  have hperp1 : ⟪δ_perp, u ⟨1, by omega⟩⟫ = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hperp
    simpa [pcaProject2D] using h1
  have horth : ⟪δ_par, δ_perp⟫ = 0 := by
    rw [← u.sum_inner_mul_inner δ_par δ_perp]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases h2 : 2 ≤ ℓ.1
    · rw [hpar ℓ h2, zero_mul]
    · have h01 : ℓ = ⟨0, by omega⟩ ∨ ℓ = ⟨1, by omega⟩ := by
        rcases ℓ with ⟨k, hk⟩
        dsimp only at h2
        simp only [Fin.mk.injEq]
        omega
      rcases h01 with h0 | h1
      · rw [h0, real_inner_comm δ_perp (u _), hperp0, mul_zero]
      · rw [h1, real_inner_comm δ_perp (u _), hperp1, mul_zero]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

end AdaptiveAttack

attribute [nolint defsWithUnderscore] sampleMean centeredGradMatrix unbiasedSampleCov
  pcaEigenvalues pcaEigenvectorBasis pcaProject2D canonicalPCAProject2D
  lemma1CounterexampleGrads

end Papers.arxiv_2605_22506
