module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, "A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media", arXiv:2605.16564 (v1),
https://arxiv.org/abs/2605.16564v1. Original paper copyright (c) 2026 Kapil Chawla, Sanghyun Lee,
and Yeonjong Shin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Sparse.TikhonovLasso

/-!
# Local Elastic Net Regression, Strong Convexity, Sparsity Deadzone, and Grouping

This module formalizes the finite-dimensional convex optimization theory of the local Elastic Net
regression problem from Sections 2 and 3.3 of Kapil Chawla, Sanghyun Lee, and Yeonjong Shin,
*A Parallel and Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in Heterogeneous
Porous Media* (`arXiv:2605.16564v1`).

## Main declarations

* **Objective, Tikhonov–Lasso bridge, and unique minimizer**:
  `elasticNetObj`, `IsElasticNetMinimizer`, `elasticNetObj_eq_tikhonovWeightedLassoObj`,
  `isElasticNetMinimizer_iff_isTikhonovWeightedLassoMin`, `elasticNetObj_midpoint_le`,
  `exists_isElasticNetMinimizer_of_pos_lam1`, `existsUnique_isElasticNetMinimizer`,
  `elasticNetMinimizer`, `isElasticNetMinimizer_elasticNetMinimizer`,
  `eq_elasticNetMinimizer_of_isElasticNetMinimizer`,
  `isElasticNetMinimizer_iff_eq_elasticNetMinimizer`.
* **Variational characterization, strong-convexity gap, sparsity deadzone, and grouping**:
  `isElasticNetMinimizer_iff_variational`, `elasticNetObj_add_gap_le`,
  `elasticNetObj_elasticNetMinimizer_add_gap_le`,
  `penalty_le_half_vecL2NormSq_of_isElasticNetMinimizer`,
  `vecL1Norm_le_of_isElasticNetMinimizer`, `vecL2NormSq_le_of_isElasticNetMinimizer`,
  `isElasticNetMinimizer_zero_iff`, `elasticNetMinimizer_eq_zero_iff`,
  `sq_sub_le_of_isElasticNetMinimizer`, `eq_of_isElasticNetMinimizer_of_collinear`,
  `elasticNetMinimizer_eq_of_collinear`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16564v1`):

* Section 2, Step 2, lines 261–272:
  `elasticNetObj`, `IsElasticNetMinimizer`, `existsUnique_isElasticNetMinimizer`,
  `elasticNetMinimizer`.
* Section 3.3, lines 774–780:
  convexity, quadratic strong convexity, $\ell_1$ sparsity vs. $\ell_2$ stability trade-off, and
  Zou–Hastie grouping formalized in `isElasticNetMinimizer_iff_variational`,
  `elasticNetObj_add_gap_le`, `penalty_le_half_vecL2NormSq_of_isElasticNetMinimizer`,
  `elasticNetMinimizer_eq_zero_iff`, and `elasticNetMinimizer_eq_of_collinear`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16564

open PaperLib Matrix

/-! ### Private Euclidean norm helpers -/

section PrivateHelpers

private lemma vecL2NormSq_add_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Matrix.vecL2NormSq (u + v) =
      Matrix.vecL2NormSq u + 2 * dotProduct u v + Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.add_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2NormSq_sub_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Matrix.vecL2NormSq (u - v) =
      Matrix.vecL2NormSq u - 2 * dotProduct u v + Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_transpose_mulVec_eq {N M : Type*} [Fintype N] [Fintype M]
    (Φ : Matrix N M ℝ) (r : N → ℝ) (v : M → ℝ) :
    dotProduct (Φᵀ *ᵥ r) v = dotProduct r (Φ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end PrivateHelpers

/-! ### 1. Elastic Net objective, Tikhonov–Lasso bridge, and unique minimizer -/

section ObjectiveAndMinimizer

variable {N M : Type*} [Fintype N] [Fintype M]

/-- Local Elastic Net objective
$\mathcal{J}(\beta) = \frac{1}{2}\|y - \Phi \beta\|_2^2 + \lambda_1 \|\beta\|_1 +
\frac{\lambda_2}{2}\|\beta\|_2^2$ for feature matrix $\Phi \in \mathbb{R}^{N \times M}$, target
vector $y \in \mathbb{R}^N$, and regularization parameters $\lambda_1, \lambda_2 \in \mathbb{R}$. -/
noncomputable def elasticNetObj (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) (β : M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (y - Φ *ᵥ β) + lam1 * Matrix.vecL1Norm β +
    (lam2 / 2) * Matrix.vecL2NormSq β

theorem elasticNetObj_def (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) (β : M → ℝ) :
    elasticNetObj Φ y lam1 lam2 β = (1 / 2 : ℝ) * Matrix.vecL2NormSq (y - Φ *ᵥ β) +
      lam1 * Matrix.vecL1Norm β + (lam2 / 2) * Matrix.vecL2NormSq β := by rfl

@[simp, grind =]
theorem elasticNetObj_zero_right (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) :
    elasticNetObj Φ y lam1 lam2 0 = (1 / 2 : ℝ) * Matrix.vecL2NormSq y := by
  simp [elasticNetObj_def]

/-- When $\lambda_2 = 0$, `elasticNetObj` coincides with `Optimization.weightedLassoObj` under
constant $\ell_1$ weight $\lambda_1$. -/
@[simp, grind =]
theorem elasticNetObj_zero_lam2 (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 : ℝ) (β : M → ℝ) :
    elasticNetObj Φ y lam1 0 β = Optimization.weightedLassoObj Φ y (fun _ ↦ lam1) β := by
  rw [elasticNetObj_def, Optimization.weightedLassoObj_def, Matrix.vecL1Norm_def, Finset.mul_sum]
  ring

/-- Nonnegativity of `elasticNetObj` for nonnegative regularization parameters
$0 \le \lambda_1$ and $0 \le \lambda_2$. -/
theorem elasticNetObj_nonneg {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (β : M → ℝ) :
    0 ≤ elasticNetObj Φ y lam1 lam2 β := by
  rw [elasticNetObj_def]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _))
    (mul_nonneg hlam1 (Matrix.vecL1Norm_nonneg β)))
    (mul_nonneg (by linarith) (Matrix.vecL2NormSq_nonneg β))

/-- Global optimality predicate asserting that `βHat` minimizes `elasticNetObj Φ y lam1 lam2`
over all coefficient vectors $\beta \in \mathbb{R}^M$. -/
def IsElasticNetMinimizer (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) (βHat : M → ℝ) : Prop :=
  ∀ β : M → ℝ, elasticNetObj Φ y lam1 lam2 βHat ≤ elasticNetObj Φ y lam1 lam2 β

theorem isElasticNetMinimizer_def (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) (βHat : M → ℝ) :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat =
      (∀ β : M → ℝ, elasticNetObj Φ y lam1 lam2 βHat ≤ elasticNetObj Φ y lam1 lam2 β) := by rfl

@[simp, grind =]
theorem isElasticNetMinimizer_iff {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ} {βHat : M → ℝ} :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat ↔
      ∀ β : M → ℝ, elasticNetObj Φ y lam1 lam2 βHat ≤ elasticNetObj Φ y lam1 lam2 β := by rfl

/-- Exact bridge expressing `elasticNetObj` as `Optimization.tikhonovWeightedLassoObj` with
identity Tikhonov operator $W = I_M$, zero shift $d = 0$, Tikhonov parameter $\lambda_2$, and
uniform $\ell_1$ weight $\lambda_1$. -/
theorem elasticNetObj_eq_tikhonovWeightedLassoObj [DecidableEq M] (Φ : Matrix N M ℝ)
    (y : N → ℝ) (lam1 lam2 : ℝ) (β : M → ℝ) :
    elasticNetObj Φ y lam1 lam2 β =
      Optimization.tikhonovWeightedLassoObj Φ y (1 : Matrix M M ℝ) 0 lam2 (fun _ ↦ lam1) β := by
  rw [elasticNetObj_def, Optimization.tikhonovWeightedLassoObj_def, Matrix.one_mulVec, sub_zero,
    Matrix.vecL1Norm_def, Finset.mul_sum]
  ring

/-- Equivalence between `IsElasticNetMinimizer` and `Optimization.IsTikhonovWeightedLassoMin`
with identity Tikhonov matrix $W = I_M$. -/
theorem isElasticNetMinimizer_iff_isTikhonovWeightedLassoMin [DecidableEq M]
    {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ} {βHat : M → ℝ} :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat ↔
      Optimization.IsTikhonovWeightedLassoMin Φ y (1 : Matrix M M ℝ) 0 lam2
        (fun _ ↦ lam1) βHat := by
  simp only [isElasticNetMinimizer_iff, Optimization.isTikhonovWeightedLassoMin_iff,
    elasticNetObj_eq_tikhonovWeightedLassoObj]

/-- Continuity of `elasticNetObj Φ y lam1 lam2` on `M → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_elasticNetObj (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) :
    Continuous (elasticNetObj Φ y lam1 lam2) := by
  classical
  have h := Optimization.continuous_tikhonovWeightedLassoObj Φ y (1 : Matrix M M ℝ) 0 lam2
    (fun _ ↦ lam1)
  rwa [← funext (elasticNetObj_eq_tikhonovWeightedLassoObj Φ y lam1 lam2)] at h

/-- Midpoint strong-convexity inequality for `elasticNetObj` whenever $0 \le \lambda_1$. -/
theorem elasticNetObj_midpoint_le {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (u v : M → ℝ) :
    (1 / 8 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (u - v)) +
        (lam2 / 8) * Matrix.vecL2NormSq (u - v) ≤
      (1 / 2 : ℝ) * (elasticNetObj Φ y lam1 lam2 u + elasticNetObj Φ y lam1 lam2 v) -
        elasticNetObj Φ y lam1 lam2 ((1 / 2 : ℝ) • (u + v)) := by
  classical
  simpa only [← elasticNetObj_eq_tikhonovWeightedLassoObj, Matrix.one_mulVec] using
    Optimization.tikhonovWeightedLassoObj_midpoint_le (A := Φ) (y := y)
      (W := (1 : Matrix M M ℝ)) (d := 0) (κ := lam2) (fun _ : M ↦ hlam1) u v

/-- Existence of a global Elastic Net minimizer under strictly positive $\ell_1$ penalty
$0 < \lambda_1$ and nonnegative $\ell_2$ penalty $0 \le \lambda_2$. -/
theorem exists_isElasticNetMinimizer_of_pos_lam1 {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) :
    ∃ βHat : M → ℝ, IsElasticNetMinimizer Φ y lam1 lam2 βHat := by
  classical
  obtain ⟨βHat, hβHat⟩ := Optimization.exists_isTikhonovWeightedLassoMin
    (A := Φ) (y := y) (W := (1 : Matrix M M ℝ)) (d := 0) (κ := lam2) hlam2 (fun _ ↦ hlam1)
  exact ⟨βHat, isElasticNetMinimizer_iff_isTikhonovWeightedLassoMin.mpr hβHat⟩

/-- Unconditional existence and uniqueness of the global Elastic Net minimizer whenever
$0 \le \lambda_1$ and $0 < \lambda_2$, with no rank or `[DecidableEq M]` assumption on $\Phi$. -/
theorem existsUnique_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    ∃! βHat : M → ℝ, IsElasticNetMinimizer Φ y lam1 lam2 βHat := by
  classical
  have hinj : Function.Injective (1 : Matrix M M ℝ).mulVec := fun u v huv ↦ by
    change (1 : Matrix M M ℝ) *ᵥ u = (1 : Matrix M M ℝ) *ᵥ v at huv
    rwa [Matrix.one_mulVec, Matrix.one_mulVec] at huv
  obtain ⟨βHat, hβHat⟩ := Optimization.exists_isTikhonovWeightedLassoMin_of_injective
    (A := Φ) (y := y) (W := (1 : Matrix M M ℝ)) (d := 0) (κ := lam2) (w := fun _ ↦ lam1)
    hlam2 (fun _ ↦ hlam1) hinj
  refine ⟨βHat, isElasticNetMinimizer_iff_isTikhonovWeightedLassoMin.mpr hβHat, fun β' hβ' ↦ ?_⟩
  exact Optimization.isTikhonovWeightedLassoMin_unique_of_injective hlam2 (fun _ ↦ hlam1) hinj
    (isElasticNetMinimizer_iff_isTikhonovWeightedLassoMin.mp hβ') hβHat

/-- Canonical Elastic Net minimizer in $\mathbb{R}^M$: returns the unique global minimizer of
`elasticNetObj Φ y lam1 lam2` when $0 \le \lambda_1$ and $0 < \lambda_2$, and `0` outside that
parameter regime. -/
noncomputable def elasticNetMinimizer (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) : M → ℝ :=
  if h : 0 ≤ lam1 ∧ 0 < lam2 then
    (existsUnique_isElasticNetMinimizer (Φ := Φ) (y := y) h.1 h.2).choose
  else 0

theorem elasticNetMinimizer_def (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ) :
    elasticNetMinimizer Φ y lam1 lam2 =
      if h : 0 ≤ lam1 ∧ 0 < lam2 then
        (existsUnique_isElasticNetMinimizer (Φ := Φ) (y := y) h.1 h.2).choose
      else 0 := by rfl

/-- For $0 \le \lambda_1$ and $0 < \lambda_2$, `elasticNetMinimizer Φ y lam1 lam2` globally
minimizes `elasticNetObj Φ y lam1 lam2`. -/
theorem isElasticNetMinimizer_elasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    IsElasticNetMinimizer Φ y lam1 lam2 (elasticNetMinimizer Φ y lam1 lam2) := by
  simp only [elasticNetMinimizer_def, hlam1, hlam2, and_self, ↓reduceDIte]
  exact (existsUnique_isElasticNetMinimizer (Φ := Φ) (y := y) hlam1 hlam2).choose_spec.1

/-- Uniqueness witness characterization: for $0 \le \lambda_1$ and $0 < \lambda_2$, any global
minimizer of `elasticNetObj Φ y lam1 lam2` equals `elasticNetMinimizer Φ y lam1 lam2`. -/
theorem eq_elasticNetMinimizer_of_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) :
    βHat = elasticNetMinimizer Φ y lam1 lam2 := by
  simp only [elasticNetMinimizer_def, hlam1, hlam2, and_self, ↓reduceDIte]
  exact (existsUnique_isElasticNetMinimizer (Φ := Φ) (y := y) hlam1 hlam2).choose_spec.2 βHat hmin

/-- Exact characterization of `IsElasticNetMinimizer` via `elasticNetMinimizer` for
$0 \le \lambda_1$ and $0 < \lambda_2$. -/
theorem isElasticNetMinimizer_iff_eq_elasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat ↔ βHat = elasticNetMinimizer Φ y lam1 lam2 :=
  ⟨eq_elasticNetMinimizer_of_isElasticNetMinimizer hlam1 hlam2,
    fun h ↦ h ▸ isElasticNetMinimizer_elasticNetMinimizer hlam1 hlam2⟩

end ObjectiveAndMinimizer

/-! ### 2. Variational inequality, strong-convexity gap, sparsity deadzone, and grouping -/

section VariationalAndSparsity

variable {N M : Type*} [Fintype N] [Fintype M]

private lemma elasticNetObj_sub_eq (Φ : Matrix N M ℝ) (y : N → ℝ) (lam1 lam2 : ℝ)
    (β₀ β : M → ℝ) :
    elasticNetObj Φ y lam1 lam2 β - elasticNetObj Φ y lam1 lam2 β₀ =
      dotProduct (Φᵀ *ᵥ (Φ *ᵥ β₀ - y) + lam2 • β₀) (β - β₀) +
        lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm β₀) +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - β₀)) +
        (lam2 / 2) * Matrix.vecL2NormSq (β - β₀) := by
  have hdata : (1 / 2 : ℝ) * Matrix.vecL2NormSq (y - Φ *ᵥ β) -
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (y - Φ *ᵥ β₀) =
      dotProduct (Φᵀ *ᵥ (Φ *ᵥ β₀ - y)) (β - β₀) +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - β₀)) := by
    have hsub : Matrix.vecL2NormSq (y - Φ *ᵥ β) =
        Matrix.vecL2NormSq (y - Φ *ᵥ β₀) + 2 * dotProduct (Φᵀ *ᵥ (Φ *ᵥ β₀ - y)) (β - β₀) +
          Matrix.vecL2NormSq (Φ *ᵥ (β - β₀)) := by
      rw [show y - Φ *ᵥ β = (y - Φ *ᵥ β₀) - Φ *ᵥ (β - β₀) by
          rw [Matrix.mulVec_sub]; ext j; simp only [Pi.sub_apply]; ring,
        vecL2NormSq_sub_eq, dotProduct_transpose_mulVec_eq,
        show Φ *ᵥ β₀ - y = -(y - Φ *ᵥ β₀) by ext j; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
        neg_dotProduct]
      ring
    rw [hsub]; ring
  have hridge : (lam2 / 2) * Matrix.vecL2NormSq β - (lam2 / 2) * Matrix.vecL2NormSq β₀ =
      lam2 * dotProduct β₀ (β - β₀) + (lam2 / 2) * Matrix.vecL2NormSq (β - β₀) := by
    have hadd := vecL2NormSq_add_eq β₀ (β - β₀)
    rw [add_sub_cancel] at hadd
    rw [hadd]; ring
  have hdot : dotProduct (Φᵀ *ᵥ (Φ *ᵥ β₀ - y) + lam2 • β₀) (β - β₀) =
      dotProduct (Φᵀ *ᵥ (Φ *ᵥ β₀ - y)) (β - β₀) + lam2 * dotProduct β₀ (β - β₀) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [elasticNetObj_def, elasticNetObj_def, hdot]
  linarith

/-- First-order directional variational characterization of Elastic Net global minimizers: for
$0 \le \lambda_1$ and $0 \le \lambda_2$, $\hat{\beta}$ minimizes `elasticNetObj Φ y lam1 lam2` iff
$0 \le \langle \Phi^\top(\Phi \hat{\beta} - y) + \lambda_2 \hat{\beta}, \beta - \hat{\beta}\rangle +
\lambda_1 (\|\beta\|_1 - \|\hat{\beta}\|_1)$ for every $\beta \in \mathbb{R}^M$. -/
theorem isElasticNetMinimizer_iff_variational {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    IsElasticNetMinimizer Φ y lam1 lam2 βHat ↔
      ∀ β : M → ℝ,
        0 ≤ dotProduct (Φᵀ *ᵥ (Φ *ᵥ βHat - y) + lam2 • βHat) (β - βHat) +
          lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm βHat) := by
  let g : M → ℝ := Φᵀ *ᵥ (Φ *ᵥ βHat - y) + lam2 • βHat
  constructor
  · intro hmin β
    set D : ℝ := dotProduct g (β - βHat) + lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm βHat)
    set Q : ℝ := (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - βHat)) +
      (lam2 / 2) * Matrix.vecL2NormSq (β - βHat)
    have hQ_nn : 0 ≤ Q := add_nonneg
      (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _))
      (mul_nonneg (by linarith) (Matrix.vecL2NormSq_nonneg _))
    have hray : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ D + s * Q := fun s hs_pos hs_le ↦ by
      let βs : M → ℝ := βHat + s • (β - βHat)
      have hexp := elasticNetObj_sub_eq Φ y lam1 lam2 βHat βs
      rw [show βs - βHat = s • (β - βHat) by ext m; simp [βs], dotProduct_smul, smul_eq_mul,
        Matrix.mulVec_smul, Matrix.vecL2NormSq_smul, Matrix.vecL2NormSq_smul] at hexp
      have hl1_conv : Matrix.vecL1Norm βs ≤
          (1 - s) * Matrix.vecL1Norm βHat + s * Matrix.vecL1Norm β := by
        calc Matrix.vecL1Norm βs
          _ = Matrix.vecL1Norm ((1 - s) • βHat + s • β) := by
              congr 1; ext m
              simp only [βs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          _ ≤ Matrix.vecL1Norm ((1 - s) • βHat) + Matrix.vecL1Norm (s • β) :=
              Matrix.vecL1Norm_add_le _ _
          _ = (1 - s) * Matrix.vecL1Norm βHat + s * Matrix.vecL1Norm β := by
              rw [Matrix.vecL1Norm_smul, Matrix.vecL1Norm_smul,
                abs_of_nonneg (by linarith), abs_of_nonneg hs_pos.le]
      have hl1_scaled : lam1 * (Matrix.vecL1Norm βs - Matrix.vecL1Norm βHat) ≤
          s * (lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm βHat)) := by nlinarith
      have hmul_eq : s * (D + s * Q) = s * dotProduct g (β - βHat) +
          s * (lam1 * (Matrix.vecL1Norm β - Matrix.vecL1Norm βHat)) +
          (1 / 2 : ℝ) * (s ^ 2 * Matrix.vecL2NormSq (Φ *ᵥ (β - βHat))) +
          (lam2 / 2) * (s ^ 2 * Matrix.vecL2NormSq (β - βHat)) := by dsimp only [D, Q]; ring
      exact nonneg_of_mul_nonneg_right (by linarith [sub_nonneg.mpr (hmin βs)]) hs_pos
    by_contra hD_neg; push Not at hD_neg
    let s₀ : ℝ := min 1 ((-D) / (2 * (Q + 1)))
    have hmulQ : s₀ * Q ≤ (-D) / 2 := calc
      s₀ * Q ≤ ((-D) / (2 * (Q + 1))) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_nn
      _ ≤ ((-D) / (2 * (Q + 1))) * (Q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
      _ = (-D) / 2 := by field_simp [show Q + 1 ≠ 0 by linarith]
    linarith [hray s₀ (lt_min zero_lt_one (div_pos (by linarith) (by linarith))) (min_le_left _ _)]
  · intro hvar β
    have hQ : 0 ≤ (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - βHat)) +
        (lam2 / 2) * Matrix.vecL2NormSq (β - βHat) :=
      add_nonneg (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _))
        (mul_nonneg (by linarith) (Matrix.vecL2NormSq_nonneg _))
    linarith [elasticNetObj_sub_eq Φ y lam1 lam2 βHat β, hvar β]

/-- Strong-convexity quadratic gap for Elastic Net minimizers: if $0 \le \lambda_1$,
$0 \le \lambda_2$, and $\hat{\beta}$ minimizes `elasticNetObj Φ y lam1 lam2`, then
$\mathcal{J}(\hat{\beta}) + \frac{1}{2}\|\Phi(\beta - \hat{\beta})\|_2^2 +
\frac{\lambda_2}{2}\|\beta - \hat{\beta}\|_2^2 \le \mathcal{J}(\beta)$ for all $\beta$. -/
theorem elasticNetObj_add_gap_le {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) (β : M → ℝ) :
    elasticNetObj Φ y lam1 lam2 βHat +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - βHat)) +
        (lam2 / 2) * Matrix.vecL2NormSq (β - βHat) ≤
      elasticNetObj Φ y lam1 lam2 β := by
  have hvar := (isElasticNetMinimizer_iff_variational hlam1 hlam2).mp hmin β
  linarith [elasticNetObj_sub_eq Φ y lam1 lam2 βHat β]

/-- Strong-convexity quadratic gap specialized to `elasticNetMinimizer` for $0 \le \lambda_1$ and
$0 < \lambda_2$. -/
theorem elasticNetObj_elasticNetMinimizer_add_gap_le {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (β : M → ℝ) :
    elasticNetObj Φ y lam1 lam2 (elasticNetMinimizer Φ y lam1 lam2) +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (Φ *ᵥ (β - elasticNetMinimizer Φ y lam1 lam2)) +
        (lam2 / 2) * Matrix.vecL2NormSq (β - elasticNetMinimizer Φ y lam1 lam2) ≤
      elasticNetObj Φ y lam1 lam2 β :=
  elasticNetObj_add_gap_le hlam1 hlam2.le (isElasticNetMinimizer_elasticNetMinimizer hlam1 hlam2) β

/-- Combined $\ell_1$-sparsity and $\ell_2$-stability energy bound: every minimizer $\hat{\beta}$
of `elasticNetObj Φ y lam1 lam2` satisfies
$\lambda_1 \|\hat{\beta}\|_1 + \frac{\lambda_2}{2}\|\hat{\beta}\|_2^2 \le \frac{1}{2}\|y\|_2^2$. -/
theorem penalty_le_half_vecL2NormSq_of_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ}
    {lam1 lam2 : ℝ} {βHat : M → ℝ} (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) :
    lam1 * Matrix.vecL1Norm βHat + (lam2 / 2) * Matrix.vecL2NormSq βHat ≤
      (1 / 2 : ℝ) * Matrix.vecL2NormSq y := by
  have h0 := hmin 0
  rw [elasticNetObj_zero_right, elasticNetObj_def] at h0
  have hres : 0 ≤ (1 / 2 : ℝ) * Matrix.vecL2NormSq (y - Φ *ᵥ βHat) :=
    mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)
  linarith

/-- Explicit $\ell_1$-norm bound $\|\hat{\beta}\|_1 \le \frac{\|y\|_2^2}{2 \lambda_1}$ for any
Elastic Net minimizer when $0 < \lambda_1$ and $0 \le \lambda_2$. -/
theorem vecL1Norm_le_of_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) :
    Matrix.vecL1Norm βHat ≤ Matrix.vecL2NormSq y / (2 * lam1) := by
  rw [le_div_iff₀ (by positivity)]
  have hpen := penalty_le_half_vecL2NormSq_of_isElasticNetMinimizer hmin
  have hridge : 0 ≤ (lam2 / 2) * Matrix.vecL2NormSq βHat :=
    mul_nonneg (by linarith) (Matrix.vecL2NormSq_nonneg _)
  linarith

/-- Squared $\ell_2$-norm stability bound $\|\hat{\beta}\|_2^2 \le \frac{\|y\|_2^2}{\lambda_2}$
for any Elastic Net minimizer when $0 \le \lambda_1$ and $0 < \lambda_2$. -/
theorem vecL2NormSq_le_of_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) :
    Matrix.vecL2NormSq βHat ≤ Matrix.vecL2NormSq y / lam2 := by
  rw [le_div_iff₀ hlam2]
  have hpen := penalty_le_half_vecL2NormSq_of_isElasticNetMinimizer hmin
  have hl1 : 0 ≤ lam1 * Matrix.vecL1Norm βHat := mul_nonneg hlam1 (Matrix.vecL1Norm_nonneg _)
  linarith

/-- Exact zero-vector sparsity deadzone: for $0 \le \lambda_1$ and $0 \le \lambda_2$, the zero
coefficient vector minimizes `elasticNetObj Φ y lam1 lam2` iff $|(\Phi^\top y)_m| \le \lambda_1$
for every basis index $m \in M$. -/
theorem isElasticNetMinimizer_zero_iff {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    IsElasticNetMinimizer Φ y lam1 lam2 0 ↔ ∀ m : M, |(Φᵀ *ᵥ y) m| ≤ lam1 := by
  rw [isElasticNetMinimizer_iff_variational hlam1 hlam2]
  have hgrad0 : Φᵀ *ᵥ (Φ *ᵥ (0 : M → ℝ) - y) + lam2 • (0 : M → ℝ) = -(Φᵀ *ᵥ y) := by
    rw [Matrix.mulVec_zero, zero_sub, Matrix.mulVec_neg, smul_zero, add_zero]
  constructor
  · intro hvar m
    classical
    have hnorm_pos : Matrix.vecL1Norm (Pi.single m (1 : ℝ)) = 1 := by
      rw [Matrix.vecL1Norm_def, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Pi.single_eq_of_ne hkm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have h1 := hvar (Pi.single m (1 : ℝ))
    rw [hgrad0, sub_zero, Matrix.vecL1Norm_zero, sub_zero, neg_dotProduct,
      dotProduct_single, mul_one, hnorm_pos, mul_one] at h1
    have h2 := hvar (-Pi.single m (1 : ℝ))
    rw [hgrad0, sub_zero, Matrix.vecL1Norm_zero, sub_zero, Matrix.vecL1Norm_neg, hnorm_pos,
      mul_one, neg_dotProduct, dotProduct_neg, dotProduct_single, mul_one, neg_neg] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hcorr β
    rw [hgrad0, sub_zero, Matrix.vecL1Norm_zero, sub_zero, neg_dotProduct]
    have hdot_le : dotProduct (Φᵀ *ᵥ y) β ≤ lam1 * Matrix.vecL1Norm β := by
      rw [dotProduct, Matrix.vecL1Norm_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      calc (Φᵀ *ᵥ y) m * β m
        _ ≤ |(Φᵀ *ᵥ y) m * β m| := le_abs_self _
        _ = |(Φᵀ *ᵥ y) m| * |β m| := abs_mul _ _
        _ ≤ lam1 * |β m| := mul_le_mul_of_nonneg_right (hcorr m) (abs_nonneg _)
    linarith

/-- Deadzone characterization for `elasticNetMinimizer`: for $0 \le \lambda_1$ and $0 < \lambda_2$,
`elasticNetMinimizer Φ y lam1 lam2 = 0` iff $|(\Phi^\top y)_m| \le \lambda_1$ for all $m \in M$. -/
theorem elasticNetMinimizer_eq_zero_iff {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) :
    elasticNetMinimizer Φ y lam1 lam2 = 0 ↔ ∀ m : M, |(Φᵀ *ᵥ y) m| ≤ lam1 := by
  rw [eq_comm, ← isElasticNetMinimizer_iff_eq_elasticNetMinimizer hlam1 hlam2,
    isElasticNetMinimizer_zero_iff hlam1 hlam2.le]

/-- Quantitative Elastic Net grouping stability bound (Zou and Hastie): for $0 \le \lambda_1$,
$0 \le \lambda_2$, and any minimizer $\hat{\beta}$ of `elasticNetObj Φ y lam1 lam2`,
$\lambda_2^2 (\hat{\beta}_{m_1} - \hat{\beta}_{m_2})^2 \le
\bigl(\sum_{j \in N} (\Phi_{j,m_1} - \Phi_{j,m_2})^2\bigr) \|y\|_2^2$. -/
theorem sq_sub_le_of_isElasticNetMinimizer {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) (m₁ m₂ : M) :
    lam2 ^ 2 * (βHat m₁ - βHat m₂) ^ 2 ≤
      (∑ j : N, (Φ j m₁ - Φ j m₂) ^ 2) * Matrix.vecL2NormSq y := by
  classical
  by_cases hdiff : βHat m₁ - βHat m₂ = 0
  · rw [hdiff]
    exact le_of_eq_of_le (by ring)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Matrix.vecL2NormSq_nonneg y))
  · have hm_ne : m₁ ≠ m₂ := fun heq ↦ hdiff (by rw [heq, sub_self])
    let σ : M ≃ M := Equiv.swap m₁ m₂
    let βSwap : M → ℝ := βHat ∘ σ
    have hl1_eq : Matrix.vecL1Norm βSwap = Matrix.vecL1Norm βHat := by
      rw [Matrix.vecL1Norm_def, Matrix.vecL1Norm_def]
      exact Equiv.sum_comp σ fun m ↦ |βHat m|
    have hvar := (isElasticNetMinimizer_iff_variational hlam1 hlam2).mp hmin βSwap
    rw [hl1_eq, sub_self, mul_zero, add_zero] at hvar
    let g : M → ℝ := Φᵀ *ᵥ (Φ *ᵥ βHat - y) + lam2 • βHat
    have hdot_swap : dotProduct g (βSwap - βHat) = (g m₁ - g m₂) * (βHat m₂ - βHat m₁) := by
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁),
        ← Finset.add_sum_erase (Finset.univ.erase m₁) _
          (Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ m₂⟩)]
      have hrest : ∑ m ∈ (Finset.univ.erase m₁).erase m₂, g m * (βSwap - βHat) m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
          have hm1 : m ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [βSwap, σ, Equiv.swap_apply_of_ne_of_ne hm1 hm2]
      rw [hrest, add_zero]
      simp only [βSwap, σ, Pi.sub_apply, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    rw [hdot_swap] at hvar
    have hg_app : ∀ m : M,
        g m = (∑ j : N, Φ j m * ((Φ *ᵥ βHat) j - y j)) + lam2 * βHat m := fun m ↦ rfl
    have hg_diff : g m₁ - g m₂ =
        -(∑ j : N, (Φ j m₁ - Φ j m₂) * (y j - (Φ *ᵥ βHat) j)) + lam2 * (βHat m₁ - βHat m₂) := by
      rw [hg_app m₁, hg_app m₂]
      have hsum : (∑ j : N, Φ j m₁ * ((Φ *ᵥ βHat) j - y j)) -
          (∑ j : N, Φ j m₂ * ((Φ *ᵥ βHat) j - y j)) =
          -(∑ j : N, (Φ j m₁ - Φ j m₂) * (y j - (Φ *ᵥ βHat) j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    set C : ℝ := ∑ j : N, (Φ j m₁ - Φ j m₂) * (y j - (Φ *ᵥ βHat) j)
    set δ : ℝ := βHat m₁ - βHat m₂
    have hineq : lam2 * δ ^ 2 ≤ C * δ := by
      have hsub : βHat m₂ - βHat m₁ = -δ := by dsimp only [δ]; ring
      rw [hg_diff, hsub] at hvar
      nlinarith
    have hsq_ineq : (lam2 * δ ^ 2) ^ 2 ≤ (C * δ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam2 (sq_nonneg δ)) hineq 2
    have hmul_sq : (lam2 ^ 2 * δ ^ 2) * δ ^ 2 ≤ C ^ 2 * δ ^ 2 := by
      calc (lam2 ^ 2 * δ ^ 2) * δ ^ 2
        _ = (lam2 * δ ^ 2) ^ 2 := by ring
        _ ≤ (C * δ) ^ 2 := hsq_ineq
        _ = C ^ 2 * δ ^ 2 := by ring
    have hlam_sq_le_C : lam2 ^ 2 * δ ^ 2 ≤ C ^ 2 :=
      le_of_mul_le_mul_right hmul_sq (sq_pos_of_ne_zero hdiff)
    have hCS : C ^ 2 ≤ (∑ j : N, (Φ j m₁ - Φ j m₂) ^ 2) * Matrix.vecL2NormSq (y - Φ *ᵥ βHat) := by
      rw [Matrix.vecL2NormSq_def]
      simpa only [C, Pi.sub_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Φ j m₁ - Φ j m₂) (y - Φ *ᵥ βHat)
    have hres_le : Matrix.vecL2NormSq (y - Φ *ᵥ βHat) ≤ Matrix.vecL2NormSq y := by
      have h0 := hmin 0
      rw [elasticNetObj_zero_right, elasticNetObj_def] at h0
      have hp1 : 0 ≤ lam1 * Matrix.vecL1Norm βHat := mul_nonneg hlam1 (Matrix.vecL1Norm_nonneg _)
      have hp2 : 0 ≤ (lam2 / 2) * Matrix.vecL2NormSq βHat :=
        mul_nonneg (by linarith) (Matrix.vecL2NormSq_nonneg _)
      linarith
    exact hlam_sq_le_C.trans (hCS.trans
      (mul_le_mul_of_nonneg_left hres_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Collinear grouping for any Elastic Net minimizer: if $0 \le \lambda_1$, $0 < \lambda_2$, and
columns $m_1$ and $m_2$ of $\Phi$ coincide, then $\hat{\beta}_{m_1} = \hat{\beta}_{m_2}$. -/
theorem eq_of_isElasticNetMinimizer_of_collinear {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {βHat : M → ℝ} {m₁ m₂ : M} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hmin : IsElasticNetMinimizer Φ y lam1 lam2 βHat) (hcol : ∀ j : N, Φ j m₁ = Φ j m₂) :
    βHat m₁ = βHat m₂ := by
  have hsq := sq_sub_le_of_isElasticNetMinimizer hlam1 hlam2.le hmin m₁ m₂
  simp only [hcol, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_mul] at hsq
  have hzero : (βHat m₁ - βHat m₂) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq (sq_pos_of_pos hlam2)) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Collinear grouping theorem for `elasticNetMinimizer` (Zou and Hastie): when $0 \le \lambda_1$
and $0 < \lambda_2$, identical basis columns $\Phi_{\cdot, m_1} = \Phi_{\cdot, m_2}$ receive
identical coefficients in `elasticNetMinimizer Φ y lam1 lam2`. -/
theorem elasticNetMinimizer_eq_of_collinear {Φ : Matrix N M ℝ} {y : N → ℝ} {lam1 lam2 : ℝ}
    {m₁ m₂ : M} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hcol : ∀ j : N, Φ j m₁ = Φ j m₂) :
    elasticNetMinimizer Φ y lam1 lam2 m₁ = elasticNetMinimizer Φ y lam1 lam2 m₂ :=
  eq_of_isElasticNetMinimizer_of_collinear hlam1 hlam2
    (isElasticNetMinimizer_elasticNetMinimizer hlam1 hlam2) hcol

end VariationalAndSparsity

end Papers.arxiv_2605_16564
