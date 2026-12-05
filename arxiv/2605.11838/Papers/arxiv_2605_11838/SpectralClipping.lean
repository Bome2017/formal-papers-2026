module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Clipping of Gradient Matrices

This module formalizes the spectral clipping operator $\mathcal{C}_\tau$ for real gradient matrices
(Section 2.2), its variational projection characterization onto the `Matrix.spectralNorm` closed
ball, SVD-choice independence, global $1$-Lipschitz nonexpansiveness, Frobenius and spectral-norm
bounds, continuity/measurability, and the inner-product lower bound used in Theorem 2.

## Main declarations

* `Papers.arxiv_2605_11838.clampThreshold`,
  `Papers.arxiv_2605_11838.frobenius_norm_eq_sqrt_sum_sq_entries`: scalar singular-value
  clamping $\min(\sigma, \tau)$ and Frobenius norm formulas (reusing canonical `Matrix.spectralNorm`
  from `PaperLib.Analysis.Matrix.SingularSubspacePerturbation`).
* `Papers.arxiv_2605_11838.spectralClip`: spectral clipping operator $\mathcal{C}_\tau(A)$,
  variational projection inequality (`inner_sub_spectralClip_nonpos`), SVD-choice independence
  (`spectralClip_eq_of_isCompactSVD`, `spectralClip_eq_of_isFullSVD`), singular-value formula
  (`singularValues_spectralClip`), norm bounds (`spectralNorm_spectralClip_le`,
  `frobenius_norm_spectralClip_le_sqrt_min_mul`, `frobenius_norm_spectralClip_le`,
  `frobenius_norm_sub_spectralClip_le`), $1$-Lipschitz nonexpansiveness
  (`frobenius_norm_spectralClip_sub_le`, `frobenius_norm_spectralClip_sub_le_min`),
  continuity/measurability, and inner-product lower bound (`half_mul_le_inner_spectralClip_self`).

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{sec:spectral_clip}`, `\label{eq:def_clamp}`: `clampThreshold`,
  `spectralClip`, `spectralClip_eq_of_isCompactSVD`, `singularValues_spectralClip`,
  `spectralNorm_spectralClip_le`, `frobenius_norm_spectralClip_le_sqrt_min_mul`.
* `\label{sec:convergence_analysis}` (helpers used in Lemma 7 and Theorem 2 proofs):
  `frobenius_norm_spectralClip_sub_le`, `frobenius_norm_spectralClip_sub_le_min`,
  `frobenius_norm_sub_spectralClip_le`, `inner_spectralClip_self_eq_sum`,
  `half_mul_le_inner_spectralClip_self`.

## Formalization Notes

None in this module; all operator properties hold as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Matrix (toEuclideanLin)
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Scalar Clamping and Matrix Norms -/

section ScalarAndNorms

/-- Clamping of a singular value `x` at threshold `τ`: returns `x` if `x ≤ τ` and `τ` otherwise. -/
def clampThreshold (τ x : ℝ) : ℝ :=
  if x ≤ τ then x else τ

/-- Definitional expansion of `clampThreshold`. -/
theorem clampThreshold_def (τ x : ℝ) :
    clampThreshold τ x = if x ≤ τ then x else τ := by rfl

/-- Characterization of `clampThreshold` as `min x τ`. -/
@[simp, grind =]
theorem clampThreshold_eq_min (τ x : ℝ) : clampThreshold τ x = min x τ := by
  rw [clampThreshold_def, min_def]

/-- Clamping nonnegative scalars by a nonnegative threshold stays nonnegative. -/
theorem clampThreshold_nonneg {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    0 ≤ clampThreshold τ x := by
  rw [clampThreshold_eq_min]
  exact le_min hx hτ

/-- The clamped scalar does not exceed the threshold `τ`. -/
theorem clampThreshold_le_left (τ x : ℝ) : clampThreshold τ x ≤ τ := by
  rw [clampThreshold_eq_min]
  exact min_le_right x τ

/-- The clamped scalar does not exceed its input `x`. -/
theorem clampThreshold_le_right (τ x : ℝ) : clampThreshold τ x ≤ x := by
  rw [clampThreshold_eq_min]
  exact min_le_left x τ

/-- Squared Frobenius norm as the sum of squared matrix entries. -/
theorem frobenius_norm_sq_eq_sum_sq_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (sq (A i j)).symm

/-- Frobenius norm as the square root of the sum of squared entries. -/
theorem frobenius_norm_eq_sqrt_sum_sq_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  rw [← frobenius_norm_sq_eq_sum_sq_entries A, Real.sqrt_sq (norm_nonneg A)]

end ScalarAndNorms

/-! ### 2. Spectral Clipping Operator and Variational Characterization -/

section SpectralClipDef

private lemma frobenius_inner_smul_right {m n : ℕ} (r : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private def compactSVDClamp {m n r : ℕ} (τ : ℝ)
    (D : Matrix.CompactSVD m n r) : Matrix.CompactSVD m n r :=
  ⟨D.U, fun i ↦ clampThreshold τ (D.s i), D.V⟩

/-- Spectral clipping $\mathcal{C}_\tau(A)$ of a real `m × n` matrix at threshold `τ`, obtained
by clamping every singular value of `A` above `τ` down to `τ` while preserving singular vectors. -/
def spectralClip {m n : ℕ} (τ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (compactSVDClamp τ A.canonicalThinSVD).eval

/-- Definitional formula for `spectralClip`. -/
theorem spectralClip_def {m n : ℕ} (τ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralClip τ A =
      (⟨A.canonicalThinSVD.U, fun i ↦ clampThreshold τ (A.canonicalThinSVD.s i),
        A.canonicalThinSVD.V⟩ : Matrix.CompactSVD m n (min m n)).eval := by rfl

private lemma compactSVDClamp_isCompactSVD {m n r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    (compactSVDClamp τ D).IsCompactSVD (compactSVDClamp τ D).eval := by
  rcases hD with ⟨hU, hV, hs, _⟩
  exact ⟨hU, hV, fun i ↦ clampThreshold_nonneg hτ (hs i), rfl⟩

private lemma orthonormal_cols_U {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    Orthonormal ℝ fun k : Fin r ↦ (WithLp.toLp 2 fun i ↦ D.U i k : EuclideanSpace ℝ (Fin m)) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  have hdot := hD.dotProduct_col_U k₁ k₂
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot

private lemma orthonormal_cols_V {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    Orthonormal ℝ fun k : Fin r ↦ (WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)) := by
  rw [orthonormal_iff_ite]
  intro k₁ k₂
  have hdot := hD.dotProduct_col_V k₁ k₂
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot

private lemma norm_sum_smul_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ} {e : Fin r → E} (he : Orthonormal ℝ e) (c : Fin r → ℝ) :
    ‖∑ k : Fin r, c k • e k‖ ^ 2 = ∑ k : Fin r, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he, mul_ite,
    mul_one, mul_zero]
  simp [sq]

private lemma sum_sq_inner_le_norm_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ} {e : Fin r → E} (he : Orthonormal ℝ e) (x : E) :
    ∑ k : Fin r, ⟪e k, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p := ∑ k : Fin r, ⟪e k, x⟫_ℝ • e k
  have hp_norm : ‖p‖ ^ 2 = ∑ k : Fin r, ⟪e k, x⟫_ℝ ^ 2 :=
    norm_sum_smul_sq_of_orthonormal he _
  have hxp : ⟪x, p⟫_ℝ = ∑ k : Fin r, ⟪e k, x⟫_ℝ ^ 2 := by
    simp only [p, inner_sum, real_inner_smul_right, real_inner_comm x (e _), ← sq]
  have hsub := norm_sub_sq_real x p
  have hnonneg : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  linarith

/-- Action of a rank-one outer product matrix `vecMulVec a b` as a Euclidean linear map. -/
theorem toEuclideanLin_vecMulVec_apply {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec a b).toEuclideanLin x =
      ⟪(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)), x⟫_ℝ •
        (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_inner_vecMulVec_left {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪Matrix.vecMulVec a b, B⟫_ℝ =
      ⟪(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin m)),
        B.toEuclideanLin (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of a clamped compact SVD matrix on a Euclidean vector. -/
private lemma toEuclideanLin_compactSVDClamp_apply {m n r : ℕ} (τ : ℝ)
    (D : Matrix.CompactSVD m n r) (x : EuclideanSpace ℝ (Fin n)) :
    (compactSVDClamp τ D).eval.toEuclideanLin x =
      ∑ k : Fin r,
        (clampThreshold τ (D.s k) *
          ⟪(WithLp.toLp 2 fun j ↦ D.V j k : EuclideanSpace ℝ (Fin n)), x⟫_ℝ) •
        (WithLp.toLp 2 fun i ↦ D.U i k : EuclideanSpace ℝ (Fin m)) := by
  rw [(compactSVDClamp τ D).eval_eq_sum_vecMulVec, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_apply, smul_smul]
  rfl

private lemma spectralNorm_compactSVDClamp_le {m n r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    Matrix.spectralNorm (compactSVDClamp τ D).eval ≤ τ := by
  rw [Matrix.spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hτ fun x ↦ ?_
  let u : Fin r → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 fun i ↦ D.U i k
  let v : Fin r → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 fun j ↦ D.V j k
  have hu : Orthonormal ℝ u := orthonormal_cols_U hD
  have hv : Orthonormal ℝ v := orthonormal_cols_V hD
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))).mp ?_
  change ‖(compactSVDClamp τ D).eval.toEuclideanLin x‖ ^ 2 ≤ (τ * ‖x‖) ^ 2
  rw [toEuclideanLin_compactSVDClamp_apply, norm_sum_smul_sq_of_orthonormal hu]
  calc ∑ k : Fin r, (clampThreshold τ (D.s k) * ⟪v k, x⟫_ℝ) ^ 2
      ≤ ∑ k : Fin r, (τ ^ 2) * ⟪v k, x⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (clampThreshold_nonneg hτ (hD.2.2.1 k))
          (clampThreshold_le_left τ (D.s k)) 2
    _ = τ ^ 2 * ∑ k : Fin r, ⟪v k, x⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ τ ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
        (sum_sq_inner_le_norm_sq_of_orthonormal hv x) (sq_nonneg τ)
    _ = (τ * ‖x‖) ^ 2 := by ring

private lemma inner_sub_compactSVDClamp_nonpos {m n r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : Matrix.spectralNorm M ≤ τ) :
    ⟪A - (compactSVDClamp τ D).eval, M - (compactSVDClamp τ D).eval⟫_ℝ ≤ 0 := by
  let C := (compactSVDClamp τ D).eval
  let u : Fin r → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 fun i ↦ D.U i k
  let v : Fin r → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 fun j ↦ D.V j k
  have hu : Orthonormal ℝ u := orthonormal_cols_U hD
  have hv : Orthonormal ℝ v := orthonormal_cols_V hD
  have hC_svd : (compactSVDClamp τ D).IsCompactSVD C := compactSVDClamp_isCompactSVD hτ hD
  have hdiff : A - C = ∑ k : Fin r, (D.s k - clampThreshold τ (D.s k)) •
      Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) := by
    rw [hD.eq_sum_smul_vecMulVec,
      show C = ∑ k : Fin r, clampThreshold τ (D.s k) •
        Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
        from (compactSVDClamp τ D).eval_eq_sum_vecMulVec,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_smul]
  rw [hdiff, sum_inner]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rw [Matrix.frobenius_inner_smul_left, conj_trivial, frobenius_inner_vecMulVec_left]
  by_cases hle : D.s k ≤ τ
  · simp [hle]
  · have hcoeff : 0 ≤ D.s k - clampThreshold τ (D.s k) := by
      rw [clampThreshold_eq_min]
      linarith [min_le_left (D.s k) τ]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff ?_
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    have hC_act : C.toEuclideanLin (v k) = clampThreshold τ (D.s k) • u k := by
      ext i
      have hmul := congrFun (hC_svd.mulVec_col_V k) i
      simpa [u, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, compactSVDClamp] using hmul
    have hu_norm : ‖u k‖ = 1 := hu.1 k
    have hv_norm : ‖v k‖ = 1 := hv.1 k
    have hCu : ⟪u k, C.toEuclideanLin (v k)⟫_ℝ = τ := by
      rw [hC_act, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
        clampThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hMu : ⟪u k, M.toEuclideanLin (v k)⟫_ℝ ≤ τ := by
      calc ⟪u k, M.toEuclideanLin (v k)⟫_ℝ
          ≤ ‖u k‖ * ‖M.toEuclideanLin (v k)‖ := real_inner_le_norm _ _
        _ ≤ 1 * (Matrix.spectralNorm M * ‖v k‖) := by
            rw [hu_norm]
            exact mul_le_mul_of_nonneg_left
              (Matrix.norm_toEuclideanLin_le_spectralNorm M (v k)) zero_le_one
        _ = Matrix.spectralNorm M := by rw [hv_norm, mul_one, one_mul]
        _ ≤ τ := hM
    linarith

private lemma eq_of_variational_spectral {m n : ℕ} {τ : ℝ} {A C₁ C₂ : Matrix (Fin m) (Fin n) ℝ}
    (hC₁_norm : Matrix.spectralNorm C₁ ≤ τ) (hC₂_norm : Matrix.spectralNorm C₂ ≤ τ)
    (hC₁_vi : ∀ M, Matrix.spectralNorm M ≤ τ → ⟪A - C₁, M - C₁⟫_ℝ ≤ 0)
    (hC₂_vi : ∀ M, Matrix.spectralNorm M ≤ τ → ⟪A - C₂, M - C₂⟫_ℝ ≤ 0) :
    C₁ = C₂ := by
  have h1 := hC₁_vi C₂ hC₂_norm
  have h2 := hC₂_vi C₁ hC₁_norm
  have hid : ⟪C₁ - C₂, C₁ - C₂⟫_ℝ = ⟪A - C₁, C₂ - C₁⟫_ℝ + ⟪A - C₂, C₁ - C₂⟫_ℝ := by
    calc ⟪C₁ - C₂, C₁ - C₂⟫_ℝ
        = ⟪(A - C₂) - (A - C₁), C₁ - C₂⟫_ℝ := by rw [sub_sub_sub_cancel_left]
      _ = ⟪A - C₂, C₁ - C₂⟫_ℝ - ⟪A - C₁, C₁ - C₂⟫_ℝ := inner_sub_left _ _ _
      _ = ⟪A - C₂, C₁ - C₂⟫_ℝ + ⟪A - C₁, -(C₁ - C₂)⟫_ℝ := by
          rw [sub_eq_add_neg, ← inner_neg_right]
      _ = ⟪A - C₁, C₂ - C₁⟫_ℝ + ⟪A - C₂, C₁ - C₂⟫_ℝ := by rw [neg_sub, add_comm]
  have hsum : ‖C₁ - C₂‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, hid]
    exact add_nonpos h1 h2
  have hzero : ‖C₁ - C₂‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (C₁ - C₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **SVD-choice independence**: for any `r : ℕ` and any compact SVD `D : CompactSVD m n r` of `A`
and threshold `0 ≤ τ`, clamping `D`'s singular values evaluates to `spectralClip τ A`. -/
theorem spectralClip_eq_of_isCompactSVD {m n r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Matrix.CompactSVD m n r} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD A) :
    (⟨D.U, fun i ↦ clampThreshold τ (D.s i), D.V⟩ : Matrix.CompactSVD m n r).eval =
      spectralClip τ A := by
  have hcan := (Matrix.isOrderedThinSVD_canonicalThinSVD A).1
  exact eq_of_variational_spectral
    (spectralNorm_compactSVDClamp_le hτ hD)
    (spectralNorm_compactSVDClamp_le hτ hcan)
    (fun _ hM ↦ inner_sub_compactSVDClamp_nonpos hτ hD hM)
    (fun _ hM ↦ inner_sub_compactSVDClamp_nonpos hτ hcan hM)

/-- **Full-SVD independence**: clamping the singular values of any full SVD `D : FullSVD m n` of `A`
evaluates to `spectralClip τ A`. -/
theorem spectralClip_eq_of_isFullSVD {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    (D.U * (⟨D.U, fun i ↦ clampThreshold τ (D.s i), D.V⟩ : Matrix.FullSVD m n).sigmaMatrix *
      D.Vᵀ) = spectralClip τ A := by
  have hthin : (⟨D.U, fun i ↦ clampThreshold τ (D.s i), D.V⟩ : Matrix.FullSVD m n).toThin.eval =
      spectralClip τ A :=
    spectralClip_eq_of_isCompactSVD hτ hD.toOrderedThinSVD.1
  simpa [Matrix.FullSVD.toThin_eval, Matrix.FullSVD.eval_def] using hthin

/-- For `0 ≤ τ`, clamping the canonical ordered thin SVD of `A` produces an ordered thin SVD of
`spectralClip τ A`. -/
theorem isOrderedThinSVD_spectralClip {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (⟨A.canonicalThinSVD.U, fun i ↦ clampThreshold τ (A.canonicalThinSVD.s i),
      A.canonicalThinSVD.V⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD
      (spectralClip τ A) := by
  have hcan := Matrix.isOrderedThinSVD_canonicalThinSVD A
  refine ⟨compactSVDClamp_isCompactSVD hτ hcan.1, fun i j hij ↦ ?_⟩
  simp only [clampThreshold_eq_min]
  exact min_le_min (hcan.2 hij) le_rfl

/-- Exact singular values of `spectralClip τ A` for `0 ≤ τ`: every singular value index
`i : Fin (min m n)` satisfies `σᵢ(C_τ(A)) = min (σᵢ(A)) τ`. -/
theorem singularValues_spectralClip {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    (toEuclideanLin (spectralClip τ A)).singularValues i =
      clampThreshold τ ((toEuclideanLin A).singularValues i) := by
  have hclip := isOrderedThinSVD_spectralClip hτ A
  have hA := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [← hclip.singularValues_eq i, ← hA.singularValues_eq i]

/-- Operator-norm bound: `Matrix.spectralNorm (spectralClip τ A) ≤ τ` for `0 ≤ τ`. -/
theorem spectralNorm_spectralClip_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm (spectralClip τ A) ≤ τ :=
  spectralNorm_compactSVDClamp_le hτ (Matrix.isOrderedThinSVD_canonicalThinSVD A).1

/-- Variational characterization of spectral clipping as the Frobenius projection onto the closed
spectral-norm ball `{M | Matrix.spectralNorm M ≤ τ}`: for `0 ≤ τ` and any `M` with
`Matrix.spectralNorm M ≤ τ`, `⟪A - spectralClip τ A, M - spectralClip τ A⟫_ℝ ≤ 0`. -/
theorem inner_sub_spectralClip_nonpos {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A M : Matrix (Fin m) (Fin n) ℝ) (hM : Matrix.spectralNorm M ≤ τ) :
    ⟪A - spectralClip τ A, M - spectralClip τ A⟫_ℝ ≤ 0 :=
  inner_sub_compactSVDClamp_nonpos hτ (Matrix.isOrderedThinSVD_canonicalThinSVD A).1 hM

/-- Uniqueness of the spectral-ball variational projection: if `C` has `Matrix.spectralNorm C ≤ τ`
and satisfies `⟪A - C, M - C⟫_ℝ ≤ 0` for all `M` with `Matrix.spectralNorm M ≤ τ`, then
`C = spectralClip τ A`. -/
theorem eq_spectralClip_of_variational {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A C : Matrix (Fin m) (Fin n) ℝ} (hC : Matrix.spectralNorm C ≤ τ)
    (hvi : ∀ M, Matrix.spectralNorm M ≤ τ → ⟪A - C, M - C⟫_ℝ ≤ 0) :
    C = spectralClip τ A :=
  eq_of_variational_spectral hC (spectralNorm_spectralClip_le hτ A) hvi
    (fun _ hM ↦ inner_sub_spectralClip_nonpos hτ A _ hM)

/-- If `Matrix.spectralNorm A ≤ τ` (and `0 ≤ τ`), spectral clipping fixes `A`. -/
theorem spectralClip_eq_self_of_spectralNorm_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Matrix.spectralNorm A ≤ τ) :
    spectralClip τ A = A := by
  symm
  exact eq_spectralClip_of_variational hτ hA fun M _ ↦ by simp

/-- If `‖A‖ ≤ τ` (and `0 ≤ τ`), spectral clipping fixes `A`. -/
theorem spectralClip_eq_self_of_frobenius_norm_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ‖A‖ ≤ τ) :
    spectralClip τ A = A :=
  spectralClip_eq_self_of_spectralNorm_le hτ ((Matrix.spectralNorm_le_frobenius_norm A).trans hA)

/-- Spectral clipping fixes the zero matrix when `0 ≤ τ`. -/
theorem spectralClip_zero_matrix {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    spectralClip τ (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  spectralClip_eq_self_of_frobenius_norm_le hτ (by simp [hτ])

/-- Spectral clipping at threshold `τ = 0` vanishes identically. -/
@[simp, grind =]
theorem spectralClip_zero_threshold {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralClip 0 A = 0 := by
  have hnorm : Matrix.spectralNorm (spectralClip 0 A) ≤ 0 := spectralNorm_spectralClip_le le_rfl A
  exact (Matrix.spectralNorm_eq_zero_iff _).mp
    (le_antisymm hnorm (Matrix.spectralNorm_nonneg _))

/-- Spectral clipping is idempotent for `0 ≤ τ`. -/
theorem spectralClip_idempotent {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralClip τ (spectralClip τ A) = spectralClip τ A :=
  spectralClip_eq_self_of_spectralNorm_le hτ (spectralNorm_spectralClip_le hτ A)

end SpectralClipDef

/-! ### 3. Norm Bounds, 1-Lipschitz Nonexpansiveness, and Inner-Product Lower Bound -/

section SpectralClipBounds

/-- Parseval squared Frobenius norm formula for `spectralClip τ A` when `0 ≤ τ`. -/
theorem frobenius_norm_spectralClip_sq {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A‖ ^ 2 =
      ∑ i : Fin (min m n), clampThreshold τ ((toEuclideanLin A).singularValues i) ^ 2 := by
  have hclip := isOrderedThinSVD_spectralClip hτ A
  rw [frobenius_norm_sq_eq_sum_sq_entries, ← hclip.1.sum_sq_eq_sum_sq_entries]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Matrix.isOrderedThinSVD_canonicalThinSVD A).singularValues_eq i]

/-- Squared Frobenius norm bound `‖C_τ(A)‖_F^2 ≤ min m n * τ^2` for `0 ≤ τ`. -/
theorem frobenius_norm_spectralClip_sq_le_min_mul {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A‖ ^ 2 ≤ (min m n : ℝ) * τ ^ 2 := by
  rw [frobenius_norm_spectralClip_sq hτ A]
  calc ∑ i : Fin (min m n), clampThreshold τ ((toEuclideanLin A).singularValues i) ^ 2
      ≤ ∑ _i : Fin (min m n), τ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
          (clampThreshold_nonneg hτ (LinearMap.singularValues_nonneg _ _))
          (clampThreshold_le_left τ _) 2
    _ = (min m n : ℝ) * τ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Frobenius norm bound `‖C_τ(A)‖_F ≤ √(min m n) * τ` for `0 ≤ τ` (Section 2.2). -/
theorem frobenius_norm_spectralClip_le_sqrt_min_mul {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A‖ ≤ Real.sqrt (min m n : ℝ) * τ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hτ)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact frobenius_norm_spectralClip_sq_le_min_mul hτ A

/-- Spectral clipping contracts the Frobenius norm: `‖C_τ(A)‖_F ≤ ‖A‖_F` for `0 ≤ τ`. -/
theorem frobenius_norm_spectralClip_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_spectralClip_sq hτ A, frobenius_norm_sq_eq_sum_sq_entries]
  have hA := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [← hA.1.sum_sq_eq_sum_sq_entries]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← hA.singularValues_eq i]
  exact pow_le_pow_left₀ (clampThreshold_nonneg hτ (hA.1.2.2.1 i))
    (clampThreshold_le_right τ _) 2

/-- Clipped residual norm bound `‖A - C_τ(A)‖_F ≤ ‖A‖_F` for `0 ≤ τ` (used in Theorem 2). -/
theorem frobenius_norm_sub_spectralClip_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A - spectralClip τ A‖ ≤ ‖A‖ := by
  have hvi := inner_sub_spectralClip_nonpos hτ A 0 (by simp [hτ])
  rw [zero_sub] at hvi
  have hexp : ‖A‖ ^ 2 = ‖A - spectralClip τ A‖ ^ 2 +
      2 * ⟪A - spectralClip τ A, spectralClip τ A⟫_ℝ + ‖spectralClip τ A‖ ^ 2 := by
    simpa only [sub_add_cancel] using norm_add_sq_real (A - spectralClip τ A) (spectralClip τ A)
  have hinner_nonneg : 0 ≤ ⟪A - spectralClip τ A, spectralClip τ A⟫_ℝ := by
    rwa [inner_neg_right, neg_nonpos] at hvi
  have hsq : ‖A - spectralClip τ A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    linarith [sq_nonneg ‖spectralClip τ A‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global $1$-Lipschitz nonexpansiveness of spectral clipping in the Frobenius norm for `0 ≤ τ`:
`‖C_τ(A) - C_τ(B)‖_F ≤ ‖A - B‖_F`. -/
theorem frobenius_norm_spectralClip_sub_le {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A - spectralClip τ B‖ ≤ ‖A - B‖ := by
  have h1 := inner_sub_spectralClip_nonpos hτ A (spectralClip τ B)
    (spectralNorm_spectralClip_le hτ B)
  have h2 := inner_sub_spectralClip_nonpos hτ B (spectralClip τ A)
    (spectralNorm_spectralClip_le hτ A)
  have hdiff : ⟪(A - B) - (spectralClip τ A - spectralClip τ B),
      spectralClip τ B - spectralClip τ A⟫_ℝ ≤ 0 := by
    have hexp : ⟪(A - B) - (spectralClip τ A - spectralClip τ B),
        spectralClip τ B - spectralClip τ A⟫_ℝ =
        ⟪A - spectralClip τ A, spectralClip τ B - spectralClip τ A⟫_ℝ +
          ⟪B - spectralClip τ B, spectralClip τ A - spectralClip τ B⟫_ℝ := by
      rw [show (A - B) - (spectralClip τ A - spectralClip τ B) =
          (A - spectralClip τ A) - (B - spectralClip τ B) by abel,
        inner_sub_left, sub_eq_add_neg, ← inner_neg_right, neg_sub]
    rw [hexp]
    exact add_nonpos h1 h2
  have hsum : ‖spectralClip τ A - spectralClip τ B‖ ^ 2 ≤
      ⟪A - B, spectralClip τ A - spectralClip τ B⟫_ℝ := by
    rw [inner_sub_left,
      show spectralClip τ B - spectralClip τ A = -(spectralClip τ A - spectralClip τ B) by abel,
      inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at hdiff
    linarith
  have hcs := hsum.trans (real_inner_le_norm (A - B) (spectralClip τ A - spectralClip τ B))
  by_cases h0 : ‖spectralClip τ A - spectralClip τ B‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hcs)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Combined difference bound for spectral clipping used in Lemma 7:
`‖C_τ(A) - C_τ(B)‖_F ≤ min ‖A - B‖_F (2 * √(min m n) * τ)`. -/
theorem frobenius_norm_spectralClip_sub_le_min {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖spectralClip τ A - spectralClip τ B‖ ≤ min ‖A - B‖ (2 * Real.sqrt (min m n : ℝ) * τ) := by
  refine le_min (frobenius_norm_spectralClip_sub_le hτ A B) ?_
  calc ‖spectralClip τ A - spectralClip τ B‖
      ≤ ‖spectralClip τ A‖ + ‖spectralClip τ B‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (min m n : ℝ) * τ + Real.sqrt (min m n : ℝ) * τ :=
        add_le_add (frobenius_norm_spectralClip_le_sqrt_min_mul hτ A)
          (frobenius_norm_spectralClip_le_sqrt_min_mul hτ B)
    _ = 2 * Real.sqrt (min m n : ℝ) * τ := by ring

/-- Spectral clipping is `1`-Lipschitz (`LipschitzWith 1`) in the Frobenius metric for `0 ≤ τ`. -/
theorem lipschitzWith_spectralClip {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    LipschitzWith 1 (spectralClip (m := m) (n := n) τ) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa [dist_eq_norm] using frobenius_norm_spectralClip_sub_le hτ A B

/-- Continuity of `spectralClip τ` for `0 ≤ τ`. -/
theorem continuous_spectralClip {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (spectralClip (m := m) (n := n) τ) :=
  (lipschitzWith_spectralClip hτ).continuous

/-- Borel measurability of `spectralClip τ` for `0 ≤ τ`. -/
theorem measurable_spectralClip {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    Measurable (spectralClip (m := m) (n := n) τ) :=
  (continuous_spectralClip hτ).measurable

/-- Exact singular-value inner product identity: for `0 ≤ τ`,
`⟪A, C_τ(A)⟫_F = ∑ i, σᵢ(A) * min (σᵢ(A)) τ`. -/
theorem inner_spectralClip_self_eq_sum {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, spectralClip τ A⟫_ℝ =
      ∑ i : Fin (min m n),
        (toEuclideanLin A).singularValues i *
          clampThreshold τ ((toEuclideanLin A).singularValues i) := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hC := isOrderedThinSVD_spectralClip hτ A
  have hu : Orthonormal ℝ fun k : Fin (min m n) ↦
      (WithLp.toLp 2 fun i ↦ A.canonicalThinSVD.U i k : EuclideanSpace ℝ (Fin m)) :=
    orthonormal_cols_U hD.1
  have hv : Orthonormal ℝ fun k : Fin (min m n) ↦
      (WithLp.toLp 2 fun j ↦ A.canonicalThinSVD.V j k : EuclideanSpace ℝ (Fin n)) :=
    orthonormal_cols_V hD.1
  have hinner_basis (k l : Fin (min m n)) :
      ⟪Matrix.vecMulVec (fun i ↦ A.canonicalThinSVD.U i k) (fun j ↦ A.canonicalThinSVD.V j k),
        Matrix.vecMulVec (fun i ↦ A.canonicalThinSVD.U i l) (fun j ↦ A.canonicalThinSVD.V j l)⟫_ℝ =
        if k = l then 1 else 0 := by
    rw [frobenius_inner_vecMulVec_left, toEuclideanLin_vecMulVec_apply, real_inner_smul_right,
      orthonormal_iff_ite.mp hu k l, orthonormal_iff_ite.mp hv l k]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  nth_rw 1 [hD.1.eq_sum_smul_vecMulVec]
  rw [hC.1.eq_sum_smul_vecMulVec, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  simp_rw [Matrix.frobenius_inner_smul_left, conj_trivial, frobenius_inner_smul_right,
    hinner_basis k, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← hD.singularValues_eq k]

/-- Inner-product lower bound used in Case 2 of Theorem 2: if `0 ≤ τ` and `τ / 2 < ‖A‖_F`, then
`(τ / 2) * ‖A‖_F ≤ ⟪A, C_τ(A)⟫_F`. -/
theorem half_mul_le_inner_spectralClip_self {m n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : τ / 2 < ‖A‖) :
    (τ / 2) * ‖A‖ ≤ ⟪A, spectralClip τ A⟫_ℝ := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hsum_sq : ∑ i : Fin (min m n), (toEuclideanLin A).singularValues i ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq_entries, ← hD.1.sum_sq_eq_sum_sq_entries]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hD.singularValues_eq i]
  rw [inner_spectralClip_self_eq_sum hτ A]
  by_cases hnorm : ‖A‖ ≤ τ
  · have h_all_le : ∀ i : Fin (min m n), (toEuclideanLin A).singularValues i ≤ τ := by
      intro i
      have hsq : (toEuclideanLin A).singularValues i ^ 2 ≤ ‖A‖ ^ 2 := by
        rw [← hsum_sq]
        exact Finset.single_le_sum
          (f := fun j : Fin (min m n) ↦ (toEuclideanLin A).singularValues j ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hle : (toEuclideanLin A).singularValues i ≤ ‖A‖ :=
        (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg A)).mp hsq
      exact hle.trans hnorm
    calc (τ / 2) * ‖A‖
        ≤ ‖A‖ * ‖A‖ := mul_le_mul_of_nonneg_right hA.le (norm_nonneg A)
      _ = ‖A‖ ^ 2 := (sq _).symm
      _ = ∑ i : Fin (min m n), (toEuclideanLin A).singularValues i ^ 2 := hsum_sq.symm
      _ = ∑ i : Fin (min m n), (toEuclideanLin A).singularValues i *
            clampThreshold τ ((toEuclideanLin A).singularValues i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [clampThreshold_eq_min, min_eq_left (h_all_le i), sq]
  · have hgt : τ < ‖A‖ := lt_of_not_ge hnorm
    have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (div_nonneg hτ zero_le_two) hA
    have hterm : ∀ i : Fin (min m n),
        (toEuclideanLin A).singularValues i * (τ / ‖A‖) ≤
          clampThreshold τ ((toEuclideanLin A).singularValues i) := by
      intro i
      rw [clampThreshold_eq_min, le_min_iff]
      refine ⟨?_, ?_⟩
      · exact mul_le_of_le_one_right (LinearMap.singularValues_nonneg _ _)
          ((div_le_one hA_pos).mpr hgt.le)
      · have hsq : (toEuclideanLin A).singularValues i ^ 2 ≤ ‖A‖ ^ 2 := by
          rw [← hsum_sq]
          exact Finset.single_le_sum
            (f := fun j : Fin (min m n) ↦ (toEuclideanLin A).singularValues j ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hle : (toEuclideanLin A).singularValues i ≤ ‖A‖ :=
          (sq_le_sq₀ (LinearMap.singularValues_nonneg _ _) (norm_nonneg A)).mp hsq
        calc (toEuclideanLin A).singularValues i * (τ / ‖A‖)
            ≤ ‖A‖ * (τ / ‖A‖) := mul_le_mul_of_nonneg_right hle (div_nonneg hτ hA_pos.le)
          _ = τ := mul_div_cancel₀ τ hA_pos.ne'
    calc (τ / 2) * ‖A‖
        ≤ τ * ‖A‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
      _ = (τ / ‖A‖) * ‖A‖ ^ 2 := by field_simp [hA_pos.ne']
      _ = (τ / ‖A‖) * ∑ i : Fin (min m n), (toEuclideanLin A).singularValues i ^ 2 := by
          rw [hsum_sq]
      _ = ∑ i : Fin (min m n),
            (toEuclideanLin A).singularValues i *
              ((toEuclideanLin A).singularValues i * (τ / ‖A‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ ∑ i : Fin (min m n),
            (toEuclideanLin A).singularValues i *
              clampThreshold τ ((toEuclideanLin A).singularValues i) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i)
            (LinearMap.singularValues_nonneg _ _)

end SpectralClipBounds

end Papers.arxiv_2605_11838

end
