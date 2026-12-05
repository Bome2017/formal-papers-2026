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

public import Papers.arxiv_2603_13953.RandomPermutationCopula
public import Papers.arxiv_2603_13953.SimplexDirichlet

import Mathlib.MeasureTheory.Function.L2Space

/-!
# General Random Discrete Copulas: Moments, Aggregated Dirichlet Law, and CDF Integral

This module formalizes the moment, covariance, and cumulative distribution theory of general
random discrete copulas `Y_k(u, v) = ∑_{π ∈ S_k} α_π C_π(u, v)` with weights `α` distributed
uniformly on the `(k! - 1)`-simplex `\sigma^{k! - 1}`. Using the Dirichlet linear-combination
identities and the permutation moments of `X_k(u, v)`, we establish the exact expectation,
covariance, and variance scaling between `Y_k` and `X_k`, aggregate the simplex weights along
permutation level sets `L_{ij\ell}` to obtain a `(m + 1)`-component Dirichlet law with integer
parameters `n_{\hat{\ell}} = |L_{ij\ell}|`, decompose `Y_k(u, v)` around the Fréchet–Hoeffding
lower bound `W(u, v)`, and derive the exact `m`-dimensional corner-simplex integral formula for
the cumulative distribution function `\mathbb{P}[Y_k(u, v) ≤ w]`, proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».expected_randomDiscreteCopula_eq_expected_randomPermCopula`,
  `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_eq_sum`,
  `Papers.«arxiv-2603.13953».covariance_randomDiscreteCopula_eq`,
  `Papers.«arxiv-2603.13953».variance_randomDiscreteCopula_eq_variance_randomPermCopula`:
  expectation equality and `(k! + 1)⁻¹` covariance/variance scaling between `Y_k` and `X_k`.
* `Papers.«arxiv-2603.13953».expected_randomDiscreteCopula`,
  `Papers.«arxiv-2603.13953».variance_randomDiscreteCopula`,
  `Papers.«arxiv-2603.13953».expected_and_variance_randomDiscreteCopula`: exact mean `u v` and
  variance `u v (1 - u) (1 - v) / ((k! + 1) (k - 1))` of `Y_k(u, v)` on `\Delta_k`.
* `Papers.«arxiv-2603.13953».meshSupportMin`, `Papers.«arxiv-2603.13953».meshSupportSpan`,
  `Papers.«arxiv-2603.13953».meshLevelCount`, `Papers.«arxiv-2603.13953».permSupportIndex`,
  `Papers.«arxiv-2603.13953».aggregatedSimplexWeights`: Fréchet–Hoeffding index bounds, span `m`,
  level-set counts `n_{\hat{\ell}}`, surjective level-index classifier, and fiber-summed simplex
  weights `\boldsymbol{\gamma}`.
* `Papers.«arxiv-2603.13953».map_aggregatedSimplexWeights_simplexUniformMeasure`,
  `Papers.«arxiv-2603.13953».randomDiscreteCopula_eq_frechetLower_add_sum`,
  `Papers.«arxiv-2603.13953».cdf_randomDiscreteCopula_eq_setIntegral`: Dirichlet pushforward law
  `\mathrm{Dir}(n_0, \dots, n_m)`, decomposition `W(u, v) + ∑_{\hat{\ell}=1}^m (\hat{\ell}/k) γ`,
  and exact `m`-dimensional Lebesgue integral formula for `\mathbb{P}[Y_k(u, v) ≤ w]`.

## Source correspondence

* Section 4, Lemma 4.2, Theorem 4.3, and Proposition 4.4 (`Random_discrete_copulas_revision_2.tex`,
  `arXiv:2603.13953v3`): expectation, covariance, and variance formulas for `Y_k(u, v)`, Dirichlet
  aggregation over `L_{ij\ell}`, and exact cumulative distribution integral representation.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_13953

open Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal ProbabilityTheory

/-! ### 1. Expectation, Covariance, and Variance Scaling Between `Y_k` and `X_k` -/

section MomentsAndCovariance

private lemma memLp_two_permCopulaMeasure {k : ℕ} [NeZero k] (f : DiscreteCopula k → ℝ) :
    MemLp f 2 (permCopulaMeasure k) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_permCopulaMeasure fun C ↦ f C ^ 2)

/-- The expected value of `Y_k(u, v)` under `simplexUniformMeasure k` equals the expected value
of `X_k(u, v)` under `permCopulaMeasure k`. -/
theorem expected_randomDiscreteCopula_eq_expected_randomPermCopula {k : ℕ} [NeZero k]
    (u v : unitInterval) :
    ∫ α, randomDiscreteCopula k u v α ∂simplexUniformMeasure k =
      ∫ C, randomPermCopula k u v C ∂permCopulaMeasure k := by
  rw [randomDiscreteCopula_def, expected_sum_simplexUniformMeasure, integral_permCopulaMeasure,
    one_div]
  simp only [randomPermCopula_apply]

/-- Bilinear expansion of `\mathrm{Cov}[Y_k(u, v), Y_k(u', v')]` into diagonal coordinate
variances and off-diagonal coordinate covariances on the `(k! - 1)`-simplex. -/
theorem covariance_randomDiscreteCopula_eq_sum {k : ℕ} [NeZero k]
    (u v u' v' : unitInterval) :
    covariance (randomDiscreteCopula k u v) (randomDiscreteCopula k u' v')
        (simplexUniformMeasure k) =
      (∑ π : Equiv.Perm (Fin k),
          variance (fun α ↦ α π) (simplexUniformMeasure k) *
            (discreteCopulaPerm k π).evalMesh u v *
            (discreteCopulaPerm k π).evalMesh u' v') +
        ∑ π : Equiv.Perm (Fin k),
          ∑ τ ∈ Finset.univ.filter (· ≠ π),
            covariance (fun α ↦ α π) (fun α ↦ α τ) (simplexUniformMeasure k) *
              (discreteCopulaPerm k π).evalMesh u v *
              (discreteCopulaPerm k τ).evalMesh u' v' := by
  let f (π : Equiv.Perm (Fin k)) : ℝ := (discreteCopulaPerm k π).evalMesh u v
  let g (τ : Equiv.Perm (Fin k)) : ℝ := (discreteCopulaPerm k τ).evalMesh u' v'
  have hX (π : Equiv.Perm (Fin k)) :
      MemLp (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ f π * α π)
        2 (simplexUniformMeasure k) := by
    rw [simplexUniformMeasure_def]
    exact (memLp_eval_dirichletMeasure
      (a := fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) π 2).const_mul (f π)
  have hY (τ : Equiv.Perm (Fin k)) :
      MemLp (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ g τ * α τ)
        2 (simplexUniformMeasure k) := by
    rw [simplexUniformMeasure_def]
    exact (memLp_eval_dirichletMeasure
      (a := fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) τ 2).const_mul (g τ)
  have hfunX : randomDiscreteCopula k u v =
      ∑ π : Equiv.Perm (Fin k), fun α ↦ f π * α π := by
    ext α; simp [randomDiscreteCopula_apply, f, mul_comm]
  have hfunY : randomDiscreteCopula k u' v' =
      ∑ τ : Equiv.Perm (Fin k), fun α ↦ g τ * α τ := by
    ext α; simp [randomDiscreteCopula_apply, g, mul_comm]
  rw [hfunX, hfunY, covariance_sum_sum hX hY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hmeas : AEMeasurable (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ α π)
      (simplexUniformMeasure k) := by fun_prop
  have hsplit : (Finset.univ : Finset (Equiv.Perm (Fin k))) =
      insert π (Finset.univ.filter (· ≠ π)) := by
    ext τ; simp [em]
  conv_lhs => rw [hsplit, Finset.sum_insert (by simp)]
  congr 1
  · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self hmeas]
    dsimp [f, g]; ring
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    dsimp [f, g]; ring

/-- **Covariance scaling between `Y_k` and `X_k`**: for any `u, v, u', v' ∈ [0, 1]`,
`\mathrm{Cov}[Y_k(u, v), Y_k(u', v')] = (1 / (k! + 1)) \mathrm{Cov}[X_k(u, v), X_k(u', v')]`. -/
theorem covariance_randomDiscreteCopula_eq {k : ℕ} [NeZero k]
    (u v u' v' : unitInterval) :
    covariance (randomDiscreteCopula k u v) (randomDiscreteCopula k u' v')
        (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        covariance (randomPermCopula k u v) (randomPermCopula k u' v') (permCopulaMeasure k) := by
  rw [randomDiscreteCopula_def k u v, randomDiscreteCopula_def k u' v',
    covariance_sum_simplexUniformMeasure,
    covariance_eq_sub (memLp_two_permCopulaMeasure _) (memLp_two_permCopulaMeasure _)]
  simp only [Pi.mul_apply, integral_permCopulaMeasure, randomPermCopula_apply, one_div]

/-- **Variance scaling between `Y_k` and `X_k`**: for any `u, v ∈ [0, 1]`,
`\mathbb{V}[Y_k(u, v)] = (1 / (k! + 1)) \mathbb{V}[X_k(u, v)]`. -/
theorem variance_randomDiscreteCopula_eq_variance_randomPermCopula {k : ℕ} [NeZero k]
    (u v : unitInterval) :
    variance (randomDiscreteCopula k u v) (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        variance (randomPermCopula k u v) (permCopulaMeasure k) := by
  have hmeasY : AEMeasurable (randomDiscreteCopula k u v) (simplexUniformMeasure k) := by
    rw [randomDiscreteCopula_def]
    exact (integrable_sum_simplexUniformMeasure k _).aemeasurable
  have hmeasX : AEMeasurable (randomPermCopula k u v) (permCopulaMeasure k) :=
    Measurable.of_discrete.aemeasurable
  rw [← covariance_self hmeasY, ← covariance_self hmeasX, covariance_randomDiscreteCopula_eq]

/-- **Expected value of `Y_k(u, v)`**: on `\Delta_k`, `\mathbb{E}[Y_k(u, v)] = u v`. -/
theorem expected_randomDiscreteCopula {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    ∫ α, randomDiscreteCopula k u v α ∂simplexUniformMeasure k = (u : ℝ) * v := by
  rw [expected_randomDiscreteCopula_eq_expected_randomPermCopula,
    expected_randomPermCopula hu hv]

/-- **Variance of `Y_k(u, v)`**: for `2 ≤ k` and `(u, v) ∈ \Delta_k`,
`\mathbb{V}[Y_k(u, v)] = u v (1 - u) (1 - v) / ((k! + 1) (k - 1))`. -/
theorem variance_randomDiscreteCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k) {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    variance (randomDiscreteCopula k u v) (simplexUniformMeasure k) =
      (u : ℝ) * v * (1 - u) * (1 - v) / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1)) := by
  rw [variance_randomDiscreteCopula_eq_variance_randomPermCopula,
    variance_randomPermCopula hk hu hv, one_div, inv_mul_eq_div, div_div,
    mul_comm ((k : ℝ) - 1)]

/-- **Expected value and variance of `Y_k(u, v)`**: combined statement relating the mean and
variance of `Y_k(u, v)` both to `X_k(u, v)` and to their closed-form expressions on `\Delta_k`. -/
theorem expected_and_variance_randomDiscreteCopula {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    (∫ α, randomDiscreteCopula k u v α ∂simplexUniformMeasure k =
        ∫ C, randomPermCopula k u v C ∂permCopulaMeasure k) ∧
      (∫ α, randomDiscreteCopula k u v α ∂simplexUniformMeasure k = (u : ℝ) * v) ∧
      (variance (randomDiscreteCopula k u v) (simplexUniformMeasure k) =
        (1 / ((k.factorial : ℝ) + 1)) *
          variance (randomPermCopula k u v) (permCopulaMeasure k)) ∧
      (variance (randomDiscreteCopula k u v) (simplexUniformMeasure k) =
        (u : ℝ) * v * (1 - u) * (1 - v) / (((k.factorial : ℝ) + 1) * ((k : ℝ) - 1))) :=
  ⟨expected_randomDiscreteCopula_eq_expected_randomPermCopula u v,
    expected_randomDiscreteCopula hu hv,
    variance_randomDiscreteCopula_eq_variance_randomPermCopula u v,
    variance_randomDiscreteCopula hk hu hv⟩

end MomentsAndCovariance

/-! ### 2. Support Bounds, Level Counts, and Aggregated Dirichlet Weights -/

section AggregatedDirichlet

/-- Lower index bound `\max\{0, i + j - k\}` of the support of `permLevelSet k i j ℓ`, realized
directly by natural subtraction `i + j - k`. -/
def meshSupportMin (k i j : ℕ) : ℕ :=
  i + j - k

/-- Definitional unfolding of `meshSupportMin`. -/
theorem meshSupportMin_def (k i j : ℕ) : meshSupportMin k i j = i + j - k := (rfl)

/-- Over `ℤ`, `meshSupportMin k i j` equals `max 0 ((i : ℤ) + j - k)`. -/
theorem cast_meshSupportMin_int (k i j : ℕ) :
    ((meshSupportMin k i j : ℕ) : ℤ) = max 0 ((i : ℤ) + j - k) := by
  rw [meshSupportMin_def]; omega

/-- At mesh coordinates `u, v ∈ \delta_k`, `(meshSupportMin k i j : ℝ) / k` equals the
Fréchet–Hoeffding lower bound `W(u, v) = Copula.frechetLower u v`. -/
theorem meshSupportMin_div_eq_frechetLower {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    ((meshSupportMin k (gridVertexIndex k u) (gridVertexIndex k v) : ℕ) : ℝ) / k =
      Copula.frechetLower u v := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hku := mul_coe_eq_gridVertexIndex hu
  have hkv := mul_coe_eq_gridVertexIndex hv
  set i : ℕ := (gridVertexIndex k u : ℕ)
  set j : ℕ := (gridVertexIndex k v : ℕ)
  rw [Copula.frechetLower_apply, meshSupportMin_def]
  by_cases hij : k ≤ i + j
  · have hcast : ((i + j - k : ℕ) : ℝ) = (i : ℝ) + j - k := by
      rw [Nat.cast_sub hij, Nat.cast_add]
    have hdiv : ((i : ℝ) + j - k) / k = (u : ℝ) + v - 1 := by
      field_simp [hk_pos.ne']
      linarith
    have hnonneg : 0 ≤ (u : ℝ) + v - 1 := by
      rw [← hdiv, ← hcast]
      exact div_nonneg (Nat.cast_nonneg _) hk_pos.le
    rw [hcast, hdiv, max_eq_left hnonneg]
  · have hsub : i + j - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hij)
    have hle : (u : ℝ) + v - 1 ≤ 0 := by
      have hij_real : (i : ℝ) + j ≤ k := by exact_mod_cast le_of_not_ge hij
      nlinarith
    rw [hsub, Nat.cast_zero, zero_div, max_eq_right hle]

/-- Support span `m = \min\{i, j\} - \max\{0, i + j - k\}` of the shifted level index
`\hat{\ell} ∈ \{0, \dots, m\}`. -/
def meshSupportSpan (k i j : ℕ) : ℕ :=
  min i j - (i + j - k)

/-- Definitional unfolding of `meshSupportSpan`. -/
theorem meshSupportSpan_def (k i j : ℕ) :
    meshSupportSpan k i j = min i j - (i + j - k) := (rfl)

/-- For `i ≤ k` and `j ≤ k`, `meshSupportMin k i j ≤ min i j`. -/
theorem meshSupportMin_le_min {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    meshSupportMin k i j ≤ min i j := by
  rw [meshSupportMin_def]; omega

/-- For `i ≤ k` and `j ≤ k`, `meshSupportMin k i j + meshSupportSpan k i j = min i j`. -/
theorem meshSupportMin_add_meshSupportSpan {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    meshSupportMin k i j + meshSupportSpan k i j = min i j := by
  rw [meshSupportMin_def, meshSupportSpan_def]; omega

/-- Shifted level-set cardinality `n_{\hat{\ell}} = |L_{i, j, \max\{0, i + j - k\} + \hat{\ell}}|`
for `r : Fin (meshSupportSpan k i j + 1)`. -/
def meshLevelCount (k i j : ℕ) (r : Fin (meshSupportSpan k i j + 1)) : ℕ :=
  (permLevelSet k i j (meshSupportMin k i j + r)).card

/-- Unapplied definitional unfolding of `meshLevelCount`. -/
theorem meshLevelCount_def (k i j : ℕ) :
    meshLevelCount k i j =
      fun r : Fin (meshSupportSpan k i j + 1) ↦
        (permLevelSet k i j (meshSupportMin k i j + r)).card := (rfl)

/-- Pointwise evaluation of `meshLevelCount`. -/
@[simp] theorem meshLevelCount_apply (k i j : ℕ) (r : Fin (meshSupportSpan k i j + 1)) :
    meshLevelCount k i j r = (permLevelSet k i j (meshSupportMin k i j + r)).card := (rfl)

/-- Every level-set count `n_{\hat{\ell}}` in `{0, ..., m}` is at least `1`. -/
theorem meshLevelCount_pos {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (r : Fin (meshSupportSpan k i j + 1)) :
    1 ≤ meshLevelCount k i j r := by
  rw [meshLevelCount_apply]
  have hspan := meshSupportMin_add_meshSupportSpan hi hj
  exact card_permLevelSet_pos_of_bounds hi hj
    (by have := r.isLt; omega) (by have := r.isLt; omega) (by rw [meshSupportMin_def]; omega)

/-- For `i, j ≤ k` and `π : Equiv.Perm (Fin k)`, the quadrant count `#{a < i | π a < j}`
lies between `meshSupportMin k i j` and `meshSupportMin k i j + meshSupportSpan k i j`. -/
theorem quadrant_bounds_sub_meshSupportMin {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (π : Equiv.Perm (Fin k)) :
    meshSupportMin k i j ≤
        (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card ∧
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card -
        meshSupportMin k i j < meshSupportSpan k i j + 1 := by
  have q := quadrant_cards_of_mem_permLevelSet hi hj (π := π) (mem_permLevelSet_iff.mpr rfl)
  rw [meshSupportMin_def, meshSupportSpan_def]; omega

/-- Index-classification map sending each permutation `π : Equiv.Perm (Fin k)` to its shifted
level index `#{a < i | π a < j} - \max\{0, i + j - k\} ∈ Fin (meshSupportSpan k i j + 1)`. -/
def permSupportIndex (k : ℕ) (i j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    Fin (meshSupportSpan k i j + 1) :=
  ⟨(Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (i : ℕ) ∧ (π a : ℕ) < (j : ℕ)).card -
      meshSupportMin k i j,
    (quadrant_bounds_sub_meshSupportMin (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) π).2⟩

/-- Unapplied definitional unfolding of `permSupportIndex`. -/
theorem permSupportIndex_def (k : ℕ) (i j : Fin (k + 1)) :
    permSupportIndex k i j = fun π : Equiv.Perm (Fin k) ↦
      ⟨(Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (i : ℕ) ∧ (π a : ℕ) < (j : ℕ)).card -
          meshSupportMin k i j,
        (quadrant_bounds_sub_meshSupportMin (Nat.le_of_lt_succ i.isLt)
          (Nat.le_of_lt_succ j.isLt) π).2⟩ := (rfl)

/-- Underlying natural value of `permSupportIndex k i j π`. -/
@[simp] theorem coe_permSupportIndex (k : ℕ) (i j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    (permSupportIndex k i j π : ℕ) =
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (i : ℕ) ∧ (π a : ℕ) < (j : ℕ)).card -
        meshSupportMin k i j := (rfl)

/-- A permutation `π` has shifted index `permSupportIndex k i j π = r` if and only if `π`
belongs to `permLevelSet k i j (meshSupportMin k i j + r)`. -/
theorem permSupportIndex_eq_iff (k : ℕ) (i j : Fin (k + 1)) (π : Equiv.Perm (Fin k))
    (r : Fin (meshSupportSpan k i j + 1)) :
    permSupportIndex k i j π = r ↔ π ∈ permLevelSet k i j (meshSupportMin k i j + r) := by
  have hle := (quadrant_bounds_sub_meshSupportMin (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) π).1
  rw [Fin.ext_iff, coe_permSupportIndex, mem_permLevelSet_iff]; omega

/-- Fiber of `permSupportIndex k i j` over `r` is `permLevelSet k i j (meshSupportMin + r)`. -/
theorem filter_permSupportIndex_eq (k : ℕ) (i j : Fin (k + 1))
    (r : Fin (meshSupportSpan k i j + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ permSupportIndex k i j π = r) =
      permLevelSet k i j (meshSupportMin k i j + r) := by
  ext π; simp [permSupportIndex_eq_iff]

/-- The fiber of `permSupportIndex k i j` over `r` has cardinality `meshLevelCount k i j r`. -/
theorem card_fiber_permSupportIndex (k : ℕ) (i j : Fin (k + 1))
    (r : Fin (meshSupportSpan k i j + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ permSupportIndex k i j π = r).card =
      meshLevelCount k i j r := by
  rw [filter_permSupportIndex_eq, meshLevelCount_apply]

/-- `permSupportIndex k i j` is surjective onto `Fin (meshSupportSpan k i j + 1)`. -/
theorem permSupportIndex_surjective (k : ℕ) (i j : Fin (k + 1)) :
    Surjective (permSupportIndex k i j) := by
  intro r
  have hpos : 0 < (permLevelSet k i j (meshSupportMin k i j + r)).card :=
    meshLevelCount_pos (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) r
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  exact ⟨π, (permSupportIndex_eq_iff k i j π r).mpr hπ⟩

/-- The shifted level-set counts `n_{\hat{\ell}}` sum to `k!`. -/
theorem sum_meshLevelCount {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (∑ r : Fin (meshSupportSpan k i j + 1), meshLevelCount k i j r) = k.factorial := by
  let i' : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  let j' : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  change (∑ r : Fin (meshSupportSpan k i' j' + 1), meshLevelCount k i' j' r) = k.factorial
  simp_rw [← card_fiber_permSupportIndex k i' j']
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := permSupportIndex k i' j')
    (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
    (t := (Finset.univ : Finset (Fin (meshSupportSpan k i' j' + 1))))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Aggregated simplex weight map `\boldsymbol{\gamma} = (\gamma_{ij\hat{\ell}})_{\hat{\ell}=0}^m`
summing `α_π` along the fibers `L_{ij\ell}` of `permSupportIndex k i j`. -/
def aggregatedSimplexWeights (k : ℕ) (i j : Fin (k + 1)) :
    EuclideanSpace ℝ (Equiv.Perm (Fin k)) →
      EuclideanSpace ℝ (Fin (meshSupportSpan k i j + 1)) :=
  TauCeti.euclideanFiberSum (permSupportIndex k i j)

/-- Definitional unfolding of `aggregatedSimplexWeights`. -/
theorem aggregatedSimplexWeights_def (k : ℕ) (i j : Fin (k + 1)) :
    aggregatedSimplexWeights k i j = TauCeti.euclideanFiberSum (permSupportIndex k i j) := (rfl)

/-- Coordinatewise evaluation of `aggregatedSimplexWeights`: `\gamma_{ij\hat{\ell}}` equals the
sum of `α_π` over `π ∈ permLevelSet k i j (meshSupportMin k i j + r)`. -/
@[simp] theorem aggregatedSimplexWeights_apply (k : ℕ) (i j : Fin (k + 1))
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) (r : Fin (meshSupportSpan k i j + 1)) :
    aggregatedSimplexWeights k i j α r =
      ∑ π ∈ permLevelSet k i j (meshSupportMin k i j + r), α π := by
  rw [aggregatedSimplexWeights_def, TauCeti.euclideanFiberSum_apply, filter_permSupportIndex_eq]

/-- `aggregatedSimplexWeights k i j` is Borel measurable. -/
theorem measurable_aggregatedSimplexWeights (k : ℕ) (i j : Fin (k + 1)) :
    Measurable (aggregatedSimplexWeights k i j) :=
  TauCeti.measurable_euclideanFiberSum (permSupportIndex k i j)

/-- Summing all coordinates of `aggregatedSimplexWeights k i j α` recovers `∑_π α_π`. -/
theorem sum_aggregatedSimplexWeights (k : ℕ) (i j : Fin (k + 1))
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    (∑ r : Fin (meshSupportSpan k i j + 1), aggregatedSimplexWeights k i j α r) =
      ∑ π : Equiv.Perm (Fin k), α π := by
  simp_rw [aggregatedSimplexWeights_def, TauCeti.euclideanFiberSum_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- **Dirichlet aggregation law of `\boldsymbol{\gamma}`**: pushing forward
`simplexUniformMeasure k` along `aggregatedSimplexWeights k i j` yields the Dirichlet
distribution with integer concentration parameters `r ↦ (meshLevelCount k i j r : ℝ)`. -/
theorem map_aggregatedSimplexWeights_simplexUniformMeasure (k : ℕ) (i j : Fin (k + 1)) :
    (simplexUniformMeasure k).map (aggregatedSimplexWeights k i j) =
      TauCeti.Probability.dirichletMeasure (fun r ↦ (meshLevelCount k i j r : ℝ)) := by
  rw [simplexUniformMeasure_def, aggregatedSimplexWeights_def,
    map_partitionSum_dirichletMeasure (permSupportIndex_surjective k i j) (fun _ ↦ zero_lt_one)]
  congr 1; ext r
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fiber_permSupportIndex]

end AggregatedDirichlet

/-! ### 3. Decomposition of `Y_k(u, v)` and Exact CDF Integral Formula -/

section CumulativeDistribution

private lemma discreteCopulaPerm_eq_permSupportIndex {k : ℕ} [NeZero k]
    (i j : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    discreteCopulaPerm k π i j =
      (((meshSupportMin k i j + (permSupportIndex k i j π : ℕ) : ℕ) : ℝ) / k) := by
  have hle := (quadrant_bounds_sub_meshSupportMin (Nat.le_of_lt_succ i.isLt)
    (Nat.le_of_lt_succ j.isLt) π).1
  rw [discreteCopulaPerm_apply, coe_permSupportIndex, Nat.add_sub_of_le hle]

/-- Level-grouped representation of `randomDiscreteCopula k u v α` in terms of
`aggregatedSimplexWeights` before imposing `∑_π α_π = 1`. -/
theorem randomDiscreteCopula_eq_sum_aggregatedSimplexWeights {k : ℕ} [NeZero k]
    (u v : unitInterval) (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    let i := gridVertexIndex k u
    let j := gridVertexIndex k v
    randomDiscreteCopula k u v α =
      ∑ r : Fin (meshSupportSpan k i j + 1),
        ((((meshSupportMin k i j + (r : ℕ) : ℕ) : ℝ) / k) *
          aggregatedSimplexWeights k i j α r) := by
  intro i j
  have hterm (π : Equiv.Perm (Fin k)) :
      (discreteCopulaPerm k π).evalMesh u v =
        (((meshSupportMin k i j + (permSupportIndex k i j π : ℕ) : ℕ) : ℝ) / k) := by
    rw [DiscreteCopula.evalMesh_def, discreteCopulaPerm_eq_permSupportIndex]
  rw [randomDiscreteCopula_apply]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := permSupportIndex k i j)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr :
      (∑ π ∈ Finset.univ.filter (fun π ↦ permSupportIndex k i j π = r),
        α π * ((((meshSupportMin k i j + (permSupportIndex k i j π : ℕ) : ℕ) : ℝ) / k))) =
      ∑ π ∈ Finset.univ.filter (fun π ↦ permSupportIndex k i j π = r),
        ((((meshSupportMin k i j + (r : ℕ) : ℕ) : ℝ) / k) * α π) :=
    Finset.sum_congr rfl fun π hπ ↦ by
      rw [(Finset.mem_filter.mp hπ).2, mul_comm]
  rw [hcongr, ← Finset.mul_sum, filter_permSupportIndex_eq, aggregatedSimplexWeights_apply]

/-- **Decomposition of `Y_k(u, v)` around the Fréchet–Hoeffding lower bound**: whenever
`∑_π α_π = 1` and `u, v ∈ \delta_k`, `Y_k(u, v)` equals
`W(u, v) + ∑_{\hat{\ell}=1}^m (\hat{\ell} / k) \gamma_{ij\hat{\ell}}`. -/
theorem randomDiscreteCopula_eq_frechetLower_add_sum {k : ℕ} [NeZero k]
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k)
    {α : EuclideanSpace ℝ (Equiv.Perm (Fin k))}
    (hα : ∑ π : Equiv.Perm (Fin k), α π = 1) :
    let i := gridVertexIndex k u
    let j := gridVertexIndex k v
    randomDiscreteCopula k u v α =
      Copula.frechetLower u v +
        ∑ r : Fin (meshSupportSpan k i j),
          (((r : ℝ) + 1) / k) * aggregatedSimplexWeights k i j α r.succ := by
  intro i j
  rw [randomDiscreteCopula_eq_sum_aggregatedSimplexWeights u v α]
  have hsplit (r : Fin (meshSupportSpan k i j + 1)) :
      ((((meshSupportMin k i j + (r : ℕ) : ℕ) : ℝ) / k) *
          aggregatedSimplexWeights k i j α r) =
        (((meshSupportMin k i j : ℕ) : ℝ) / k) * aggregatedSimplexWeights k i j α r +
          ((r : ℝ) / k) * aggregatedSimplexWeights k i j α r := by
    push_cast; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hsplit r, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_aggregatedSimplexWeights, hα, mul_one,
    meshSupportMin_div_eq_frechetLower hu hv, Fin.sum_univ_succ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_div, zero_mul, zero_add, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  rfl

/-- Almost surely under `simplexUniformMeasure k`, `randomDiscreteCopula k u v` decomposes as
`Copula.frechetLower u v + ∑_{r : Fin m} ((r + 1) / k) * γ_{r + 1}` for `u, v ∈ \delta_k`. -/
theorem ae_randomDiscreteCopula_eq_frechetLower_add_sum {k : ℕ} [NeZero k]
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) :
    let i := gridVertexIndex k u
    let j := gridVertexIndex k v
    ∀ᵐ α ∂simplexUniformMeasure k,
      randomDiscreteCopula k u v α =
        Copula.frechetLower u v +
          ∑ r : Fin (meshSupportSpan k i j),
            (((r : ℝ) + 1) / k) * aggregatedSimplexWeights k i j α r.succ := by
  intro i j
  filter_upwards [ae_mem_standardSimplex_simplexUniformMeasure k] with α hα
  exact randomDiscreteCopula_eq_frechetLower_add_sum hu hv (mem_standardSimplex_iff.mp hα).2

/-- Reduction of the cumulative probability `\mathbb{P}[Y_k(u, v) ≤ w]` to the aggregated
weight event `∑_{\hat{\ell}=1}^m \hat{\ell} \gamma_{ij\hat{\ell}} ≤ k (w - W(u, v))`. -/
theorem cdf_randomDiscreteCopula_eq_prob_aggregatedSimplexWeights {k : ℕ} [NeZero k]
    {u v : unitInterval} (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (w : ℝ) :
    let i := gridVertexIndex k u
    let j := gridVertexIndex k v
    let m := meshSupportSpan k i j
    (simplexUniformMeasure k).real {α | randomDiscreteCopula k u v α ≤ w} =
      ((simplexUniformMeasure k).map (aggregatedSimplexWeights k i j)).real
        {γ : EuclideanSpace ℝ (Fin (m + 1)) |
          ∑ r : Fin m, ((r : ℝ) + 1) * γ r.succ ≤ (k : ℝ) * (w - Copula.frechetLower u v)} := by
  intro i j m
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set E_γ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {γ | ∑ r : Fin m, ((r : ℝ) + 1) * γ r.succ ≤ (k : ℝ) * (w - Copula.frechetLower u v)}
  have hE_meas : MeasurableSet E_γ :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hae : ({α | randomDiscreteCopula k u v α ≤ w} :
        Set (EuclideanSpace ℝ (Equiv.Perm (Fin k)))) =ᵐ[simplexUniformMeasure k]
      aggregatedSimplexWeights k i j ⁻¹' E_γ := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_randomDiscreteCopula_eq_frechetLower_add_sum hu hv] with α hα
    change randomDiscreteCopula k u v α ≤ w ↔
      ∑ r : Fin m, ((r : ℝ) + 1) * aggregatedSimplexWeights k i j α r.succ ≤
        (k : ℝ) * (w - Copula.frechetLower u v)
    have hsum_div :
        (∑ r : Fin m, (((r : ℝ) + 1) / k) * aggregatedSimplexWeights k i j α r.succ) =
          (∑ r : Fin m, ((r : ℝ) + 1) * aggregatedSimplexWeights k i j α r.succ) / k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hα, hsum_div, mul_comm (k : ℝ)]
    constructor <;> intro hle
    · exact (div_le_iff₀ hk_pos).mp (by linarith)
    · have hsub := (div_le_iff₀ hk_pos).mpr hle
      linarith
  rw [measureReal_def, measure_congr hae,
    ← Measure.map_apply (measurable_aggregatedSimplexWeights k i j) hE_meas, ← measureReal_def]

/-- **Exact cumulative distribution integral formula for `Y_k(u, v)`**: for `(u, v) ∈ \Delta_k`
and `w ∈ ℝ`, `\mathbb{P}[Y_k(u, v) ≤ w]` equals
`((k! - 1)! / ∏_{\hat{\ell}=0}^m (n_{\hat{\ell}} - 1)!)` times the `m`-dimensional Lebesgue
integral of `(1 - ∑_{r=1}^m t_r)^{n_0 - 1} ∏_{r=1}^m t_r^{n_r - 1}` over the truncated corner
simplex `{t : Fin m → ℝ | (∀ r, 0 ≤ t r) ∧ ∑ r, t r ≤ 1 ∧ ∑ r, (r + 1) t_r ≤ k (w - W(u, v))}`. -/
theorem cdf_randomDiscreteCopula_eq_setIntegral {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (w : ℝ) :
    let i := gridVertexIndex k u
    let j := gridVertexIndex k v
    let m := meshSupportSpan k i j
    let n := meshLevelCount k i j
    (simplexUniformMeasure k).real {α | randomDiscreteCopula k u v α ≤ w} =
      (((k.factorial - 1).factorial : ℝ) / ∏ r : Fin (m + 1), ((n r - 1).factorial : ℝ)) *
        ∫ t in {t : Fin m → ℝ |
            (∀ r, 0 ≤ t r) ∧ (∑ r, t r ≤ 1) ∧
              (∑ r : Fin m, ((r : ℝ) + 1) * t r ≤ (k : ℝ) * (w - Copula.frechetLower u v))},
          (1 - ∑ r, t r) ^ (n 0 - 1) * ∏ r : Fin m, (t r) ^ (n r.succ - 1) := by
  intro i j m n
  have hi : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
  have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
  rw [cdf_randomDiscreteCopula_eq_prob_aggregatedSimplexWeights hu hv w,
    map_aggregatedSimplexWeights_simplexUniformMeasure k i j,
    dirichlet_linear_cdf_eq_setIntegral m n (meshLevelCount_pos hi hj)
      (fun r : Fin m ↦ (r : ℝ) + 1) ((k : ℝ) * (w - Copula.frechetLower u v)),
    sum_meshLevelCount hi hj]

/-- Non-vacuity witness on the `2`-mesh at `(1 / 2, 1 / 2)`: `Y_2(1 / 2, 1 / 2)` has strictly
positive variance `1 / 48` and nontrivial support span `m = 1` with `(n_0, n_1) = (1, 1)`. -/
theorem variance_randomDiscreteCopula_two_half_pos :
    let u := copulaGridPoint 2 1
    variance (randomDiscreteCopula 2 u u) (simplexUniformMeasure 2) = 1 / 48 ∧
      0 < variance (randomDiscreteCopula 2 u u) (simplexUniformMeasure 2) ∧
      meshSupportSpan 2 1 1 = 1 ∧ meshLevelCount 2 1 1 0 = 1 ∧ meshLevelCount 2 1 1 1 = 1 := by
  intro u
  have hu : u ∈ discreteGrid 2 := copulaGridPoint_mem_discreteGrid 2 1
  have hvar := variance_randomDiscreteCopula (k := 2) (by decide) hu hu
  rw [show (u : ℝ) = 1 / 2 by simp [u, coe_copulaGridPoint]] at hvar
  have hval : variance (randomDiscreteCopula 2 u u) (simplexUniformMeasure 2) = 1 / 48 := by
    rw [hvar]; norm_num [Nat.factorial]
  refine ⟨hval, by linarith, rfl, ?_, ?_⟩
  · rw [meshLevelCount_apply, card_permLevelSet_of_bounds (by decide) (by decide)]; decide
  · rw [meshLevelCount_apply, card_permLevelSet_of_bounds (by decide) (by decide)]; decide

end CumulativeDistribution

end Papers.arxiv_2603_13953
