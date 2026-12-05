module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.GeneralRandomCopula
public import Papers.arxiv_2603_13953.PermCheckerboardExtension

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bilinear Extension of General Random Discrete Copulas

This module formalizes the piecewise bilinear checkerboard extension `\widehat{Y}_k` of the
general random discrete copula `Y_k` over `[0, 1]²`, proves its simplex-convex-combination
copula property, bilinear interpolation formula, corner covariance scaling laws with `X_k`, exact
expectation `u v` and variance `(1 / ((k! + 1)(k - 1))) (u(1 - u) - t(1 - t)/k)(v(1 - v) -
s(1 - s)/k)` for all `(u, v) ∈ [0, 1]²` (including the mesh specialization on `\Delta_k`),
variance upper bounds and asymptotic limits as `k → ∞`, and a non-grid non-vacuity witness at
`k = 2`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».randomCheckerboardCopula`,
  `Papers.«arxiv-2603.13953».isCopula_convexComb_checkerboardPerm`,
  `Papers.«arxiv-2603.13953».randomCheckerboardCopula_eq_bilinear`: bilinear extension
  `\widehat{Y}_k(u, v)` of `Y_k`, copula preservation on `\sigma^{k! - 1}`, and four-corner
  bilinear interpolation formula.
* `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_right`,
  `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_up`,
  `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_diag`,
  `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_antiDiag`: adjacent cell-corner
  covariance scaling identities for `Y_k` vs `X_k`.
* `Papers.«arxiv-2603.13953».expected_randomCheckerboardCopula`,
  `Papers.«arxiv-2603.13953».covariance_randomCheckerboardCopula_eq`,
  `Papers.«arxiv-2603.13953».variance_randomCheckerboardCopula`,
  `Papers.«arxiv-2603.13953».expected_and_variance_randomCheckerboardCopula`: expectation,
  covariance/variance scaling, and closed-form variance of `\widehat{Y}_k(u, v)` across
  `[0, 1]²` and specialized to `\Delta_k`.
* `Papers.«arxiv-2603.13953».variance_randomPermCheckerboard_le`,
  `Papers.«arxiv-2603.13953».variance_randomCheckerboardCopula_le`,
  `Papers.«arxiv-2603.13953».tendsto_mul_variance_randomPermCheckerboard`,
  `Papers.«arxiv-2603.13953».tendsto_mul_variance_randomCheckerboardCopula`,
  `Papers.«arxiv-2603.13953».variance_randomCheckerboardCopula_two_nonGrid`: variance bounds,
  asymptotic equivalence as `k → ∞`, and non-grid non-vacuity witness at `k = 2`.

## Source correspondence

* Section 5, Theorem 5.2 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  definition of `\widehat{Y}_k`, bilinear representation, adjacent corner covariance scaling,
  Theorem 5.2 over `[0, 1]²` (together with its `\Delta_k` mesh specialization), and asymptotic
  order comparison as `k → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Random Checkerboard Copula `\widehat{Y}_k` and Bilinear Interpolation -/

section RandomCheckerboardCopula

/-- The **general random checkerboard copula** `\widehat{Y}_k(u, v)`, defined on `[0, 1]²` as
the simplex linear combination `∑_{π ∈ S_k} α_π \widehat{C}_π(u, v)` of permutation checkerboard
copulas. -/
def randomCheckerboardCopula (k : ℕ) [NeZero k] (u v : unitInterval)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) : ℝ :=
  ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u v

/-- Definitional unfolding of `randomCheckerboardCopula`. -/
theorem randomCheckerboardCopula_def (k : ℕ) [NeZero k] (u v : unitInterval) :
    randomCheckerboardCopula k u v =
      fun α ↦ ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u v := (rfl)

/-- Pointwise evaluation of `randomCheckerboardCopula`. -/
@[simp] theorem randomCheckerboardCopula_apply (k : ℕ) [NeZero k] (u v : unitInterval)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    randomCheckerboardCopula k u v α =
      ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u v := (rfl)

/-- Representation of `randomCheckerboardCopula` using `Copula.checkerboardPerm`. -/
theorem randomCheckerboardCopula_eq_sum_checkerboardPerm (k : ℕ) [NeZero k]
    (u v : unitInterval) (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    randomCheckerboardCopula k u v α =
      ∑ π : Equiv.Perm (Fin k), α π * Copula.checkerboardPerm π u v := by
  simp [randomCheckerboardCopula_apply]

/-- On the equidistant mesh `\Delta_k`, `\widehat{Y}_k(u, v)` coincides with `Y_k(u, v)`. -/
theorem randomCheckerboardCopula_eq_randomDiscreteCopula_of_mem {k : ℕ} [NeZero k]
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    randomCheckerboardCopula k u v α = randomDiscreteCopula k u v α := by
  rw [randomCheckerboardCopula_apply, randomDiscreteCopula_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [(discreteCopulaPerm k π).checkerboard_eq_evalMesh_of_mem hu hv]

/-- Every simplex convex combination of permutation checkerboard copulas `\widehat{C}_π`
satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_convexComb_checkerboardPerm (k : ℕ) [NeZero k]
    {α : EuclideanSpace ℝ (Equiv.Perm (Fin k))}
    (hα : α ∈ standardSimplex (Equiv.Perm (Fin k))) :
    IsCopula
      (fun u v ↦ ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u v) := by
  rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
  refine isCopula_iff.mpr ⟨fun u ↦ by simp, fun v ↦ by simp, fun u ↦ ?_, fun v ↦ ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp only [Copula.one_right, ← Finset.sum_mul, hsum, one_mul]
  · simp only [Copula.one_left, ← Finset.sum_mul, hsum, one_mul]
  · have hrew :
        (∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u₂ v₂) -
            (∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u₂ v₁) -
            (∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u₁ v₂) +
            (∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u₁ v₁) =
          ∑ π : Equiv.Perm (Fin k),
            α π * (discreteCopulaPerm k π).checkerboard.rectVol u₁ u₂ v₁ v₂ := by
      simp only [Copula.rectVol_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by ring
    rw [hrew]
    exact Finset.sum_nonneg fun π _ ↦
      mul_nonneg (hnonneg π) ((discreteCopulaPerm k π).checkerboard.rectVol_nonneg hu hv)

/-- Whenever `α ∈ standardSimplex (Equiv.Perm (Fin k))`, `\widehat{Y}_k(u, v)(α)` lies in
`Set.Icc 0 1`. -/
theorem randomCheckerboardCopula_mem_Icc_of_mem_standardSimplex (k : ℕ) [NeZero k]
    (u v : unitInterval) {α : EuclideanSpace ℝ (Equiv.Perm (Fin k))}
    (hα : α ∈ standardSimplex (Equiv.Perm (Fin k))) :
    randomCheckerboardCopula k u v α ∈ Set.Icc 0 1 := by
  rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
  rw [randomCheckerboardCopula_apply, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun π _ ↦
    mul_nonneg (hnonneg π) ((discreteCopulaPerm k π).checkerboard.nonneg u v), ?_⟩
  calc ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).checkerboard u v
      ≤ ∑ π : Equiv.Perm (Fin k), α π * 1 :=
        Finset.sum_le_sum fun π _ ↦
          mul_le_mul_of_nonneg_left ((discreteCopulaPerm k π).checkerboard.le_one u v) (hnonneg π)
    _ = 1 := by simp [hsum]

/-- Almost surely under `simplexUniformMeasure k`, `\widehat{Y}_k(u, v)` takes values in
`Set.Icc 0 1`. -/
theorem ae_randomCheckerboardCopula_mem_Icc (k : ℕ) [NeZero k] (u v : unitInterval) :
    ∀ᵐ α ∂simplexUniformMeasure k, randomCheckerboardCopula k u v α ∈ Set.Icc 0 1 := by
  filter_upwards [ae_mem_standardSimplex_simplexUniformMeasure k] with α hα
  exact randomCheckerboardCopula_mem_Icc_of_mem_standardSimplex k u v hα

/-- For all `p : ℝ≥0∞`, `randomCheckerboardCopula k u v` belongs to
`ℒ^p(simplexUniformMeasure k)`. -/
theorem memLp_randomCheckerboardCopula (k : ℕ) [NeZero k] (u v : unitInterval) (p : ℝ≥0∞) :
    MemLp (randomCheckerboardCopula k u v) p (simplexUniformMeasure k) := by
  rw [randomCheckerboardCopula_def]
  exact memLp_sum_simplexUniformMeasure k _ p

/-- `randomCheckerboardCopula k u v` is integrable with respect to `simplexUniformMeasure k`. -/
theorem integrable_randomCheckerboardCopula (k : ℕ) [NeZero k] (u v : unitInterval) :
    Integrable (randomCheckerboardCopula k u v) (simplexUniformMeasure k) :=
  memLp_one_iff_integrable.mp (memLp_randomCheckerboardCopula k u v 1)

/-- **Bilinear expansion of `\widehat{Y}_k(u, v)`** across the four cell corners of
`(finCellIndex k u, finCellIndex k v)`. -/
theorem randomCheckerboardCopula_eq_bilinear {k : ℕ} [NeZero k] (u v : unitInterval)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    let i := finCellIndex k u
    let j := finCellIndex k v
    let t := finCellFrac k u
    let s := finCellFrac k v
    randomCheckerboardCopula k u v α =
      (1 - t) * (1 - s) *
          randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) α +
        t * (1 - s) *
          randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) α +
        (1 - t) * s *
          randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) α +
        t * s *
          randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) α := by
  intro i j t s
  rw [randomCheckerboardCopula_apply]
  simp_rw [(discreteCopulaPerm k _).checkerboard_eq_bilinear u v]
  simp only [randomDiscreteCopula_copulaGridPoint, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change _ =
    ((1 - t) * (1 - s)) * (α π * discreteCopulaPerm k π i.castSucc j.castSucc) +
      (t * (1 - s)) * (α π * discreteCopulaPerm k π i.succ j.castSucc) +
      ((1 - t) * s) * (α π * discreteCopulaPerm k π i.castSucc j.succ) +
      (t * s) * (α π * discreteCopulaPerm k π i.succ j.succ)
  ring

/-- **Bilinear expansion of `\widehat{Y}_k(u, v)`** on `[0, 1)²` in explicit floor coordinates
`i = ⌊k u⌋₊`, `j = ⌊k v⌋₊` and fractional coordinates `t = k u - i`, `s = k v - j`. -/
theorem randomCheckerboardCopula_eq_bilinear_of_lt_one {k : ℕ} [NeZero k]
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    let i : Fin k := ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩
    let j : Fin k := ⟨⌊(k : ℝ) * v⌋₊, floor_mul_lt_of_lt_one k hv⟩
    let t : ℝ := (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊
    let s : ℝ := (k : ℝ) * v - ⌊(k : ℝ) * v⌋₊
    randomCheckerboardCopula k u v α =
      (1 - t) * (1 - s) *
          randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) α +
        t * (1 - s) *
          randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) α +
        (1 - t) * s *
          randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) α +
        t * s *
          randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) α := by
  simpa only [finCellIndex_of_lt_one k hu, finCellIndex_of_lt_one k hv,
    finCellFrac_of_lt_one k hu, finCellFrac_of_lt_one k hv] using
      randomCheckerboardCopula_eq_bilinear u v α

end RandomCheckerboardCopula

/-! ### 2. Expectation, Corner Covariance Scaling, and Variance of `\widehat{Y}_k` -/

section CheckerboardMoments

private lemma memLp_two_permCopulaMeasure {k : ℕ} [NeZero k] (f : DiscreteCopula k → ℝ) :
    MemLp f 2 (permCopulaMeasure k) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_permCopulaMeasure fun C ↦ f C ^ 2)

/-- The expected value of `\widehat{Y}_k(u, v)` under `simplexUniformMeasure k` equals the
expected value of `\widehat{X}_k(u, v)` under `permCopulaMeasure k`. -/
theorem expected_randomCheckerboardCopula_eq_expected_randomPermCheckerboard {k : ℕ} [NeZero k]
    (u v : unitInterval) :
    ∫ α, randomCheckerboardCopula k u v α ∂simplexUniformMeasure k =
      ∫ C, randomPermCheckerboard k u v C ∂permCopulaMeasure k := by
  rw [randomCheckerboardCopula_def, expected_sum_simplexUniformMeasure,
    integral_permCopulaMeasure, one_div]
  simp only [randomPermCheckerboard_apply]

/-- **Expected value of `\widehat{Y}_k(u, v)`**: for every `u, v : unitInterval`,
`\mathbb{E}[\widehat{Y}_k(u, v)] = u v`. -/
theorem expected_randomCheckerboardCopula {k : ℕ} [NeZero k] (u v : unitInterval) :
    ∫ α, randomCheckerboardCopula k u v α ∂simplexUniformMeasure k = (u : ℝ) * v := by
  rw [expected_randomCheckerboardCopula_eq_expected_randomPermCheckerboard,
    expected_randomPermCheckerboard]

private lemma cov_scale_helper {k : ℕ} {x num denom : ℝ}
    (hx : x = num / denom) (hd : denom = (k : ℝ) ^ 4 * ((k : ℝ) - 1) := by ring) :
    (1 / ((k.factorial : ℝ) + 1)) * x =
      num / (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [hx, hd, div_mul_div_comm, one_mul, ← mul_assoc]

/-- **Horizontal corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k(i/k, j/k), Y_k((i+1)/k, j/k)]` equals
`i j (k - i - 1) (k - j) / ((k! + 1) k⁴ (k - 1))`. -/
theorem covariance_randomDiscreteCopula_right {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (simplexUniformMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_right hk i j)

/-- **Vertical corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k(i/k, j/k), Y_k(i/k, (j+1)/k)]` equals
`i j (k - i) (k - j - 1) / ((k! + 1) k⁴ (k - 1))`. -/
theorem covariance_randomDiscreteCopula_up {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (simplexUniformMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i) * ((k : ℝ) - j - 1) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_up hk i j)

/-- **Top-edge horizontal corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k(i/k, (j+1)/k), Y_k((i+1)/k, (j+1)/k)]`. -/
theorem covariance_randomDiscreteCopula_up_right {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (simplexUniformMeasure k) =
      (i : ℝ) * ((j : ℝ) + 1) * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_up_right hk i j)

/-- **Right-edge vertical corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k((i+1)/k, j/k), Y_k((i+1)/k, (j+1)/k)]`. -/
theorem covariance_randomDiscreteCopula_right_up {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (simplexUniformMeasure k) =
      ((i : ℝ) + 1) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_right_up hk i j)

/-- **Main-diagonal corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k(i/k, j/k), Y_k((i+1)/k, (j+1)/k)]` equals
`i j (k - i - 1) (k - j - 1) / ((k! + 1) k⁴ (k - 1))`. -/
theorem covariance_randomDiscreteCopula_diag {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (simplexUniformMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_diag hk i j)

/-- **Anti-diagonal corner covariance of `Y_k`**:
`\mathrm{Cov}[Y_k((i+1)/k, j/k), Y_k(i/k, (j+1)/k)]` equals
`i j (k - i - 1) (k - j - 1) / ((k! + 1) k⁴ (k - 1))`. -/
theorem covariance_randomDiscreteCopula_antiDiag {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomDiscreteCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (randomDiscreteCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (simplexUniformMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        (((k.factorial : ℝ) + 1) * (k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomDiscreteCopula_eq]
  exact cov_scale_helper (covariance_randomPermCopula_antiDiag hk i j)

/-- **Covariance scaling between `\widehat{Y}_k` and `\widehat{X}_k`**: for any
`u, v, u', v' ∈ [0, 1]`,
`\mathrm{Cov}[\widehat{Y}_k(u, v), \widehat{Y}_k(u', v')] = (1 / (k! + 1))`
`\mathrm{Cov}[\widehat{X}_k(u, v), \widehat{X}_k(u', v')]`. -/
theorem covariance_randomCheckerboardCopula_eq {k : ℕ} [NeZero k] (u v u' v' : unitInterval) :
    covariance (randomCheckerboardCopula k u v) (randomCheckerboardCopula k u' v')
        (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        covariance (randomPermCheckerboard k u v) (randomPermCheckerboard k u' v')
          (permCopulaMeasure k) := by
  rw [randomCheckerboardCopula_def k u v, randomCheckerboardCopula_def k u' v',
    covariance_sum_simplexUniformMeasure,
    covariance_eq_sub (memLp_two_permCopulaMeasure _) (memLp_two_permCopulaMeasure _)]
  simp only [Pi.mul_apply, integral_permCopulaMeasure, randomPermCheckerboard_apply, one_div]

/-- **Variance scaling between `\widehat{Y}_k` and `\widehat{X}_k`**: for every
`u, v : unitInterval`,
`\mathbb{V}[\widehat{Y}_k(u, v)] = (1 / (k! + 1)) \mathbb{V}[\widehat{X}_k(u, v)]`. -/
theorem variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard {k : ℕ} [NeZero k]
    (u v : unitInterval) :
    variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        variance (randomPermCheckerboard k u v) (permCopulaMeasure k) := by
  have hmeasY : AEMeasurable (randomCheckerboardCopula k u v) (simplexUniformMeasure k) :=
    (integrable_randomCheckerboardCopula k u v).aemeasurable
  have hmeasX : AEMeasurable (randomPermCheckerboard k u v) (permCopulaMeasure k) :=
    Measurable.of_discrete.aemeasurable
  rw [← covariance_self hmeasY, ← covariance_self hmeasX, covariance_randomCheckerboardCopula_eq]

/-- **Variance of `\widehat{Y}_k(u, v)`**: for all `2 ≤ k` and `(u, v) ∈ [0, 1]²`,
`\mathbb{V}[\widehat{Y}_k(u, v)] = (1 / ((k! + 1)(k - 1))) *`
`(u (1 - u) - t (1 - t) / k) * (v (1 - v) - s (1 - s) / k)`,
where `t = k u - ⌊k u⌋₊` and `s = k v - ⌊k v⌋₊`. -/
theorem variance_randomCheckerboardCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) =
      (1 / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1))) *
        ((u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k) *
        ((v : ℝ) * (1 - v) - floorCellFrac k v * (1 - floorCellFrac k v) / k) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hfac : (k.factorial : ℝ) + 1 ≠ 0 := by positivity
  rw [variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard,
    variance_randomPermCheckerboard hk u v]
  field_simp [hk1, hk0, hfac]

/-- **Variance of `\widehat{Y}_k(u, v)` on `[0, 1)²`** in explicit floor coordinates
`i = ⌊k u⌋₊`, `j = ⌊k v⌋₊`, `t = k u - i`, `s = k v - j`. -/
theorem variance_randomCheckerboardCopula_lt_one {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) :
    let i : Fin k := ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩
    let j : Fin k := ⟨⌊(k : ℝ) * v⌋₊, floor_mul_lt_of_lt_one k hv⟩
    let t : ℝ := (k : ℝ) * u - (i : ℕ)
    let s : ℝ := (k : ℝ) * v - (j : ℕ)
    variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) =
      (1 / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1))) *
        ((u : ℝ) * (1 - u) - t * (1 - t) / k) *
        ((v : ℝ) * (1 - v) - s * (1 - s) / k) := by
  simpa only [floorCellFrac_def] using variance_randomCheckerboardCopula hk u v

/-- **Combined mean and variance of `\widehat{Y}_k(u, v)`** across all `(u, v) ∈ [0, 1]²`,
extending the `\Delta_k` statement to the full unit square. -/
theorem expected_and_variance_randomCheckerboardCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    (∫ α, randomCheckerboardCopula k u v α ∂simplexUniformMeasure k =
        ∫ C, randomPermCheckerboard k u v C ∂permCopulaMeasure k) ∧
      (∫ α, randomCheckerboardCopula k u v α ∂simplexUniformMeasure k = (u : ℝ) * v) ∧
      (variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) =
        (1 / ((k.factorial : ℝ) + 1)) *
          variance (randomPermCheckerboard k u v) (permCopulaMeasure k)) ∧
      (variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) =
        (1 / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1))) *
          ((u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k) *
          ((v : ℝ) * (1 - v) - floorCellFrac k v * (1 - floorCellFrac k v) / k)) :=
  ⟨expected_randomCheckerboardCopula_eq_expected_randomPermCheckerboard u v,
    expected_randomCheckerboardCopula u v,
    variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard u v,
    variance_randomCheckerboardCopula hk u v⟩

/-- **Mesh specialization of mean and variance of `\widehat{Y}_k(u, v)`**: when
`(u, v) ∈ \Delta_k`, `t = s = 0` and the variance reduces to
`u v (1 - u) (1 - v) / ((k! + 1)(k - 1))`. -/
theorem expected_and_variance_randomCheckerboardCopula_of_mem_discreteMesh {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) {p : unitInterval × unitInterval} (hp : p ∈ discreteMesh k) :
    (∫ α, randomCheckerboardCopula k p.1 p.2 α ∂simplexUniformMeasure k =
        ∫ C, randomPermCheckerboard k p.1 p.2 C ∂permCopulaMeasure k) ∧
      (∫ α, randomCheckerboardCopula k p.1 p.2 α ∂simplexUniformMeasure k =
        (p.1 : ℝ) * p.2) ∧
      (variance (randomCheckerboardCopula k p.1 p.2) (simplexUniformMeasure k) =
        (1 / ((k.factorial : ℝ) + 1)) *
          variance (randomPermCheckerboard k p.1 p.2) (permCopulaMeasure k)) ∧
      (variance (randomCheckerboardCopula k p.1 p.2) (simplexUniformMeasure k) =
        (p.1 : ℝ) * p.2 * (1 - p.1) * (1 - p.2) / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1))) := by
  rw [mem_discreteMesh_iff] at hp
  obtain ⟨h1, h2, h3, h4⟩ := expected_and_variance_randomCheckerboardCopula hk p.1 p.2
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, floorCellFrac_of_mem_discreteGrid hp.1, floorCellFrac_of_mem_discreteGrid hp.2]
  ring

end CheckerboardMoments

/-! ### 3. Variance Bounds, Asymptotic Equivalence, and Non-Grid Non-Vacuity Witness -/

section BoundsAsymptoticsAndNonVacuity

private lemma checkerVarFactor_bounds (k : ℕ) [NeZero k] (u : unitInterval) :
    0 ≤ (u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k ∧
      (u : ℝ) * (1 - u) - 1 / (4 * (k : ℝ)) ≤
        (u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k ∧
      (u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k ≤
        (u : ℝ) * (1 - u) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have ht_mem := floorCellFrac_mem_Ico k u
  have ht_nn : 0 ≤ floorCellFrac k u * (1 - floorCellFrac k u) :=
    mul_nonneg ht_mem.1 (by linarith [ht_mem.2])
  have ht_le : floorCellFrac k u * (1 - floorCellFrac k u) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (2 * floorCellFrac k u - 1)]
  have hlow : floorCellFrac k u * (1 - floorCellFrac k u) / k ≤ 1 / (4 * (k : ℝ)) := by
    calc floorCellFrac k u * (1 - floorCellFrac k u) / k
        ≤ (1 / 4) / (k : ℝ) := div_le_div_of_nonneg_right ht_le hk_pos.le
      _ = 1 / (4 * (k : ℝ)) := by ring
  have hnonneg :
      0 ≤ (u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k := by
    rcases eq_or_lt_of_le (unitInterval.le_one u) with hu1 | hu1
    · have hu : u = 1 := Subtype.ext hu1
      subst hu
      simp [floorCellFrac_def]
    · set i : ℕ := ⌊(k : ℝ) * u⌋₊
      set t : ℝ := floorCellFrac k u
      have hk_nat : 0 < k := NeZero.pos k
      have hi_le : i ≤ k - 1 := Nat.le_sub_one_of_lt (floor_mul_lt_of_lt_one k hu1)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_nat
      have hu_eq : (u : ℝ) = ((i : ℝ) + t) / k := by
        calc (u : ℝ) = (⌊(k : ℝ) * u⌋₊ : ℝ) / k + floorCellFrac k u / k :=
              coe_eq_floor_add_floorCellFrac k u
          _ = ((i : ℝ) + t) / k := by dsimp only [i, t]; ring
      have hnum_eq :
          (k : ℝ) ^ 2 * ((u : ℝ) * (1 - u) - t * (1 - t) / k) =
            (i : ℝ) * ((k : ℝ) - i - 2 * t) + ((k : ℝ) - 1) * t ^ 2 := by
        rw [hu_eq]
        field_simp [hk_pos.ne']
        ring
      have hnum_nn : 0 ≤ (i : ℝ) * ((k : ℝ) - i - 2 * t) + ((k : ℝ) - 1) * t ^ 2 := by
        rcases eq_or_lt_of_le hi_le with hieq | hilt
        · have hki : (k : ℝ) - i = 1 := by
            have : i + 1 = k := by omega
            have : (i : ℝ) + 1 = k := by exact_mod_cast this
            linarith
          have heq :
              (i : ℝ) * ((k : ℝ) - i - 2 * t) + ((k : ℝ) - 1) * t ^ 2 =
                (i : ℝ) * (1 - t) ^ 2 := by
            rw [hki]
            have : (k : ℝ) - 1 = i := by linarith
            rw [this]
            ring
          rw [heq]
          positivity
        · have hki2 : (2 : ℝ) ≤ (k : ℝ) - i := by
            have : i + 2 ≤ k := by omega
            have : (i : ℝ) + 2 ≤ k := by exact_mod_cast this
            linarith
          exact add_nonneg
            (mul_nonneg (Nat.cast_nonneg i) (by linarith [ht_mem.2]))
            (mul_nonneg (by linarith) (sq_nonneg t))
      have hsq : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      exact nonneg_of_mul_nonneg_right (hnum_eq ▸ hnum_nn) hsq
  exact ⟨hnonneg, by linarith, sub_le_self _ (div_nonneg ht_nn hk_pos.le)⟩

/-- Upper bound comparing `\mathbb{V}[\widehat{X}_k(u, v)]` against the mesh variance formula
`u (1 - u) v (1 - v) / (k - 1)`. -/
theorem variance_randomPermCheckerboard_le {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    variance (randomPermCheckerboard k u v) (permCopulaMeasure k) ≤
      (u : ℝ) * (1 - u) * v * (1 - v) / ((k : ℝ) - 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hu := checkerVarFactor_bounds k u
  have hv := checkerVarFactor_bounds k v
  rw [variance_randomPermCheckerboard hk u v]
  calc (1 / ((k : ℝ) - 1)) *
        ((u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k) *
        ((v : ℝ) * (1 - v) - floorCellFrac k v * (1 - floorCellFrac k v) / k)
      ≤ (1 / ((k : ℝ) - 1)) * ((u : ℝ) * (1 - u)) * ((v : ℝ) * (1 - v)) := by
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hk1.le)
        exact mul_le_mul hu.2.2 hv.2.2 hv.1 (mul_nonneg (unitInterval.nonneg u)
          (sub_nonneg.mpr (unitInterval.le_one u)))
    _ = (u : ℝ) * (1 - u) * v * (1 - v) / ((k : ℝ) - 1) := by ring

/-- Upper bound comparing `\mathbb{V}[\widehat{Y}_k(u, v)]` against the mesh variance formula
`u (1 - u) v (1 - v) / ((k! + 1)(k - 1))`. -/
theorem variance_randomCheckerboardCopula_le {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    variance (randomCheckerboardCopula k u v) (simplexUniformMeasure k) ≤
      (u : ℝ) * (1 - u) * v * (1 - v) / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1)) := by
  rw [variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard]
  calc (1 / ((k.factorial : ℝ) + 1)) *
        variance (randomPermCheckerboard k u v) (permCopulaMeasure k)
      ≤ (1 / ((k.factorial : ℝ) + 1)) * ((u : ℝ) * (1 - u) * v * (1 - v) / ((k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (variance_randomPermCheckerboard_le hk u v) (by positivity)
    _ = (u : ℝ) * (1 - u) * v * (1 - v) / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1)) := by
        rw [div_mul_div_comm, one_mul]

private lemma tendsto_checkerVarFactor (u : unitInterval) :
    Tendsto
      (fun n : ℕ ↦ (u : ℝ) * (1 - u) -
        floorCellFrac (n + 2) u * (1 - floorCellFrac (n + 2) u) / ((n + 2 : ℕ) : ℝ))
      atTop (nhds ((u : ℝ) * (1 - u))) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n + 2 : ℕ) : ℝ))) atTop (nhds 0) := by
    have h4 : Tendsto (fun n : ℕ ↦ 4 * ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    exact tendsto_const_nhds.div_atTop h4
  have hlow :
      Tendsto (fun n : ℕ ↦ (u : ℝ) * (1 - u) - 1 / (4 * ((n + 2 : ℕ) : ℝ)))
        atTop (nhds ((u : ℝ) * (1 - u))) := by
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ (checkerVarFactor_bounds (n + 2) u).2.1)
    (fun n ↦ (checkerVarFactor_bounds (n + 2) u).2.2)

/-- **Asymptotic variance equivalence for `\widehat{X}_k`**: for every `(u, v) ∈ [0, 1]²`,
`(k - 1) \mathbb{V}[\widehat{X}_k(u, v)] → u (1 - u) v (1 - v)` as `k → ∞` (parametrized by
`k = n + 2`), matching the exact order of magnitude of `X_k(u, v)`. -/
theorem tendsto_mul_variance_randomPermCheckerboard (u v : unitInterval) :
    Tendsto
      (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) - 1) *
        variance (randomPermCheckerboard (n + 2) u v) (permCopulaMeasure (n + 2)))
      atTop (nhds ((u : ℝ) * (1 - u) * v * (1 - v))) := by
  have hrew :
      (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) - 1) *
        variance (randomPermCheckerboard (n + 2) u v) (permCopulaMeasure (n + 2))) =
      fun n : ℕ ↦
        ((u : ℝ) * (1 - u) -
            floorCellFrac (n + 2) u * (1 - floorCellFrac (n + 2) u) / ((n + 2 : ℕ) : ℝ)) *
          ((v : ℝ) * (1 - v) -
            floorCellFrac (n + 2) v * (1 - floorCellFrac (n + 2) v) / ((n + 2 : ℕ) : ℝ)) := by
    ext n
    have hk1 : ((n + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
      push_cast; linarith
    rw [variance_randomPermCheckerboard (by omega) u v]
    field_simp [hk1]
  rw [hrew, show (u : ℝ) * (1 - u) * v * (1 - v) =
    ((u : ℝ) * (1 - u)) * ((v : ℝ) * (1 - v)) by ring]
  exact (tendsto_checkerVarFactor u).mul (tendsto_checkerVarFactor v)

/-- **Asymptotic variance equivalence for `\widehat{Y}_k`**: for every `(u, v) ∈ [0, 1]²`,
`(k! + 1)(k - 1) \mathbb{V}[\widehat{Y}_k(u, v)] → u (1 - u) v (1 - v)` as `k → ∞`
(parametrized by `k = n + 2`), matching the exact order of magnitude of `Y_k(u, v)`. -/
theorem tendsto_mul_variance_randomCheckerboardCopula (u v : unitInterval) :
    Tendsto
      (fun n : ℕ ↦ ((((n + 2).factorial : ℝ) + 1) * (((n + 2 : ℕ) : ℝ) - 1)) *
        variance (randomCheckerboardCopula (n + 2) u v) (simplexUniformMeasure (n + 2)))
      atTop (nhds ((u : ℝ) * (1 - u) * v * (1 - v))) := by
  have hrew :
      (fun n : ℕ ↦ ((((n + 2).factorial : ℝ) + 1) * (((n + 2 : ℕ) : ℝ) - 1)) *
        variance (randomCheckerboardCopula (n + 2) u v) (simplexUniformMeasure (n + 2))) =
      fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) - 1) *
        variance (randomPermCheckerboard (n + 2) u v) (permCopulaMeasure (n + 2)) := by
    ext n
    have hfac : ((n + 2).factorial : ℝ) + 1 ≠ 0 := by positivity
    rw [variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard]
    field_simp [hfac]
  rw [hrew]
  exact tendsto_mul_variance_randomPermCheckerboard u v

/-- Non-vacuity witness at `k = 2` on the non-grid point `(1 / 4, 1 / 4)`: the point does not
lie in `\Delta_2`, `2 ≤ 2`, and `\mathbb{V}[\widehat{Y}_2(1/4, 1/4)] = 1 / 768 > 0`. -/
theorem variance_randomCheckerboardCopula_two_nonGrid :
    let u : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    u ∉ discreteGrid 2 ∧
      variance (randomCheckerboardCopula 2 u u) (simplexUniformMeasure 2) = 1 / 768 ∧
      0 < variance (randomCheckerboardCopula 2 u u) (simplexUniformMeasure 2) := by
  intro u
  obtain ⟨hnot, hvar, _⟩ := variance_randomPermCheckerboard_two_nonGrid
  have hY : variance (randomCheckerboardCopula 2 u u) (simplexUniformMeasure 2) = 1 / 768 := by
    rw [variance_randomCheckerboardCopula_eq_variance_randomPermCheckerboard, hvar]
    norm_num [Nat.factorial]
  exact ⟨hnot, hY, by rw [hY]; norm_num⟩

end BoundsAsymptoticsAndNonVacuity

end Papers.arxiv_2603_13953
