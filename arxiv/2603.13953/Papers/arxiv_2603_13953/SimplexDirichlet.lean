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

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2603_13953.CheckerboardBilinear
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Dirichlet.Moments

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Standard and Corner Simplices, Dirichlet Preliminaries, and Simplex Random Discrete Copulas

This module formalizes the standard simplex `\sigma^{m-1}`, the corner simplex `\sigma_*^m`,
preliminary properties of the Dirichlet distribution (`\mathrm{Dir}(\mathbf{a})` moments,
aggregation along index partitions, and constant chart density / uniform Lebesgue law when all
concentration parameters equal `1`), the uniform probability measure on the `(k! - 1)`-simplex
of permutation weights, the general random discrete copula `Y_k(u, v)`, linear-combination
expectation and covariance transfer identities on the simplex, and the integer-parameter
Dirichlet linear cumulative distribution integral formula, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».standardSimplex`, `Papers.«arxiv-2603.13953».cornerSimplex`,
  `Papers.«arxiv-2603.13953».ae_mem_standardSimplex_dirichletMeasure`: standard simplex
  `\sigma^{m-1}`, corner simplex `\sigma_*^m`, chart correspondence, and almost-sure support of
  `TauCeti.Probability.dirichletMeasure`.
* `Papers.«arxiv-2603.13953».expected_dirichlet_coord`,
  `Papers.«arxiv-2603.13953».variance_dirichlet_coord`,
  `Papers.«arxiv-2603.13953».covariance_dirichlet_coord_of_ne`,
  `Papers.«arxiv-2603.13953».map_partitionSum_dirichletMeasure`: Dirichlet coordinate mean,
  variance, covariance, and partition-aggregation law.
* `Papers.«arxiv-2603.13953».dirichletChartPDFReal_const_one_of_mem`,
  `Papers.«arxiv-2603.13953».volume_dirichletChartRegion`,
  `Papers.«arxiv-2603.13953».dirichletMeasure_const_one_eq_map_cond_volume`: constant chart
  density `(|ι| - 1)!`, chart-region Lebesgue volume `((|ι| - 1)!)⁻¹`, and identification of
  `\mathrm{Dir}(1, \dots, 1)` with the chart image of normalized Lebesgue measure.
* `Papers.«arxiv-2603.13953».simplexUniformMeasure`,
  `Papers.«arxiv-2603.13953».randomDiscreteCopula`,
  `Papers.«arxiv-2603.13953».isDiscreteCopula_convexComb_perm`: uniform distribution on
  `\sigma^{k! - 1}`, random discrete copula `Y_k(u, v)`, coordinate moments, and discrete-copula
  closure under simplex convex combinations.
* `Papers.«arxiv-2603.13953».expected_sum_simplexUniformMeasure`,
  `Papers.«arxiv-2603.13953».covariance_sum_simplexUniformMeasure`,
  `Papers.«arxiv-2603.13953».variance_sum_simplexUniformMeasure`: expectation, covariance, and
  variance transfer identities for general linear combinations of simplex coordinates.
* `Papers.«arxiv-2603.13953».dirichlet_linear_cdf_eq_setIntegral`: `m`-dimensional corner-simplex
  Bochner integral representation for the cumulative distribution of a weighted sum of
  integer-parameter Dirichlet coordinates.

## Source correspondence

* Section 2 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`): standard simplex
  `\sigma^{m-1}`, corner simplex `\sigma_*^m`, Dirichlet chart density on `\sigma_*^{m-1}`,
  uniformity of `\mathrm{Dir}(1, \dots, 1)`, coordinate moments, and aggregation property.
* Section 4, Lemma 4.2, and Theorem 4.3 (`Random_discrete_copulas_revision_2.tex`,
  `arXiv:2603.13953v3`): uniform simplex law on `\sigma^{k! - 1}`, random discrete copula
  `Y_k(u, v)`, simplex linear-combination moment and covariance algebra, and integer-parameter
  Dirichlet linear CDF integral formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal ProbabilityTheory

/-! ### 1. Standard Simplex `\sigma^{m-1}`, Corner Simplex `\sigma_*^m`, and Dirichlet Laws -/

section DirichletPreliminaries

/-- The **standard simplex** `\sigma^{m-1}` in `EuclideanSpace ℝ ι`, consisting of nonnegative
vectors whose coordinates sum to `1`. -/
def standardSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `standardSimplex`. -/
theorem standardSimplex_def (ι : Type*) [Fintype ι] :
    standardSimplex ι = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := (rfl)

/-- Membership characterization for `standardSimplex`. -/
@[simp, grind =] theorem mem_standardSimplex_iff {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} :
    x ∈ standardSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- The **corner simplex** `\sigma_*^m` in `ι → ℝ`, consisting of nonnegative coordinate tuples
whose sum is at most `1`. -/
def cornerSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Definitional unfolding of `cornerSimplex`. -/
theorem cornerSimplex_def (ι : Type*) [Fintype ι] :
    cornerSimplex ι = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := (rfl)

/-- Membership characterization for `cornerSimplex`. -/
@[simp, grind =] theorem mem_cornerSimplex_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ cornerSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl

/-- The simplex chart `dirichletChart i₀` maps `x : {i // i ≠ i₀} → ℝ` into `standardSimplex ι`
if and only if `x` belongs to `cornerSimplex {i // i ≠ i₀}`. -/
theorem dirichletChart_mem_standardSimplex_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {x : {i : ι // i ≠ i₀} → ℝ} :
    dirichletChart i₀ x ∈ standardSimplex ι ↔ x ∈ cornerSimplex {i : ι // i ≠ i₀} := by
  rw [mem_standardSimplex_iff, mem_cornerSimplex_iff]
  constructor
  · rintro ⟨hnonneg, _⟩
    refine ⟨fun j ↦ by simpa [dirichletChart_apply_coe] using hnonneg j.1, ?_⟩
    have h0 := hnonneg i₀
    rw [dirichletChart_apply_self] at h0; linarith
  · rintro ⟨hnonneg, hsum⟩
    refine ⟨fun i ↦ ?_, sum_dirichletChart i₀ x⟩
    by_cases hi : i = i₀
    · subst hi; rw [dirichletChart_apply_self]; linarith
    · rw [dirichletChart_apply_of_ne i₀ x hi]; exact hnonneg ⟨i, hi⟩

/-- The open Dirichlet chart region is contained in the closed corner simplex. -/
theorem dirichletChartRegion_subset_cornerSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    dirichletChartRegion i₀ ⊆ cornerSimplex {i : ι // i ≠ i₀} := by
  intro x hx
  rw [mem_dirichletChartRegion_iff] at hx
  exact ⟨fun j ↦ (hx.1 j).le, hx.2.le⟩

/-- Every sample from `dirichletMeasure a` almost surely belongs to `standardSimplex ι`. -/
theorem ae_mem_standardSimplex_dirichletMeasure {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∀ᵐ x ∂dirichletMeasure a, x ∈ standardSimplex ι := by
  filter_upwards [ae_pos_dirichletMeasure (a := a), ae_sum_eq_one_dirichletMeasure (a := a)]
    with x hpos hsum
  exact ⟨fun i ↦ (hpos i).le, hsum⟩

/-- Expected value of the `i`-th coordinate under a Dirichlet distribution with positive
parameters: `𝔼[X_i] = a_i / ∑_j a_j`. -/
theorem expected_dirichlet_coord {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (i : ι) :
    ∫ x, x i ∂dirichletMeasure a = a i / ∑ j, a j :=
  integral_eval_dirichletMeasure ha i

/-- Variance of the `i`-th coordinate under a Dirichlet distribution with positive parameters:
`𝕍[X_i] = a_i (a_0 - a_i) / (a_0^2 (a_0 + 1))` where `a_0 = ∑_j a_j`. -/
theorem variance_dirichlet_coord {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (i : ι) :
    variance (fun x ↦ x i) (dirichletMeasure a) =
      a i * ((∑ j, a j) - a i) / ((∑ j, a j) ^ 2 * ((∑ j, a j) + 1)) := by
  let : Nonempty ι := ⟨i⟩
  exact variance_eval_dirichletMeasure ha i

/-- Covariance of distinct coordinates `i ≠ j` under a Dirichlet distribution with positive
parameters: `Cov[X_i, X_j] = - (a_i a_j) / (a_0^2 (a_0 + 1))` where `a_0 = ∑_l a_l`. -/
theorem covariance_dirichlet_coord_of_ne {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {i j : ι} (hij : i ≠ j) :
    covariance (fun x ↦ x i) (fun x ↦ x j) (dirichletMeasure a) =
      -(a i * a j) / ((∑ l, a l) ^ 2 * ((∑ l, a l) + 1)) := by
  let : Nonempty ι := ⟨i⟩
  exact covariance_eval_dirichletMeasure_of_ne ha hij

/-- **Aggregation property of the Dirichlet distribution**: summing coordinates along the fibers
of a surjective index partition `f : ι → κ` maps `dirichletMeasure a` to the Dirichlet
distribution whose concentration parameters are the fiber sums `∑_{f i = j} a_i`. -/
theorem map_partitionSum_dirichletMeasure {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Surjective f) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (dirichletMeasure a).map (euclideanFiberSum f) =
      dirichletMeasure fun j ↦ ∑ i with f i = j, a i :=
  map_euclideanFiberSum_dirichletMeasure hf ha

/-- When all Dirichlet parameters equal `1`, the real chart density on `dirichletChartRegion i₀`
is the constant `(|ι| - 1)!`. -/
theorem dirichletChartPDFReal_const_one_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {x : {i : ι // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    dirichletChartPDFReal (fun _ : ι ↦ (1 : ℝ)) i₀ x = ((Fintype.card ι - 1).factorial : ℝ) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hsum : (∑ _ : ι, (1 : ℝ)) = ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.sub_add_cancel hcard).symm
  rw [dirichletChartPDFReal_of_mem _ hx, hsum, Real.Gamma_nat_eq_factorial (Fintype.card ι - 1)]
  simp [Real.Gamma_one]

private lemma dirichletChartPDF_const_one_eq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    dirichletChartPDF (fun _ : ι ↦ (1 : ℝ)) i₀ =
      (dirichletChartRegion i₀).indicator
        (fun _ ↦ ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ)) := by
  ext x
  by_cases hx : x ∈ dirichletChartRegion i₀
  · rw [Set.indicator_of_mem hx, dirichletChartPDF_eq_ofReal,
      dirichletChartPDFReal_const_one_of_mem i₀ hx]
  · rw [Set.indicator_of_notMem hx, dirichletChartPDF_of_notMem _ hx]

/-- Exact Lebesgue volume of the open simplex chart region `dirichletChartRegion i₀`:
`volume (dirichletChartRegion i₀) = ((|ι| - 1)!)⁻¹`. -/
theorem volume_dirichletChartRegion {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    volume (dirichletChartRegion i₀) =
      ENNReal.ofReal (((Fintype.card ι - 1).factorial : ℝ)⁻¹) := by
  have hlint := lintegral_dirichletChartPDF_eq_one (a := fun _ : ι ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) i₀
  rw [dirichletChartPDF_const_one_eq_indicator i₀,
    lintegral_indicator (measurableSet_dirichletChartRegion i₀), setLIntegral_const] at hlint
  have hpos : (0 : ℝ) < ((Fintype.card ι - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc0 : ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hpos
  have hctop : ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : volume (dirichletChartRegion i₀) =
      (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ))⁻¹ := by
    calc volume (dirichletChartRegion i₀)
        = (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ))⁻¹ *
            (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) *
              volume (dirichletChartRegion i₀)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
      _ = (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ))⁻¹ := by rw [hlint, mul_one]
  rw [hvol, ENNReal.ofReal_inv_of_pos hpos]

/-- `\mathrm{Dir}(1, \dots, 1)` is the pushforward under `dirichletChart i₀` of Lebesgue measure
on `dirichletChartRegion i₀` scaled by `(|ι| - 1)!`. -/
theorem dirichletMeasure_const_one_eq_map_smul_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) =
      (ENNReal.ofReal ((Fintype.card ι - 1).factorial : ℝ) •
        volume.restrict (dirichletChartRegion i₀)).map (dirichletChart i₀) := by
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF (fun _ : ι ↦ zero_lt_one) i₀,
    dirichletChartPDF_const_one_eq_indicator i₀,
    withDensity_indicator (measurableSet_dirichletChartRegion i₀), withDensity_const]

/-- **Uniform-on-simplex property of `\mathrm{Dir}(1, \dots, 1)`**: the unit-parameter Dirichlet
measure is the image under `dirichletChart i₀` of normalized Lebesgue measure
`volume[|dirichletChartRegion i₀]` on the simplex chart domain. -/
theorem dirichletMeasure_const_one_eq_map_cond_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) :
    dirichletMeasure (fun _ : ι ↦ (1 : ℝ)) =
      (volume[|dirichletChartRegion i₀]).map (dirichletChart i₀) := by
  have hpos : (0 : ℝ) < ((Fintype.card ι - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [dirichletMeasure_const_one_eq_map_smul_restrict i₀, ProbabilityTheory.cond,
    volume_dirichletChartRegion i₀, ENNReal.ofReal_inv_of_pos hpos, inv_inv]

end DirichletPreliminaries

/-! ### 2. Simplex Uniform Measure on Permutations and General Random Discrete Copula `Y_k` -/

section RandomDiscreteCopula

/-- The **uniform probability measure on the `(k! - 1)`-simplex** `\sigma^{k! - 1}` of permutation
weights `α : EuclideanSpace ℝ (Equiv.Perm (Fin k))`, realized canonically as the Dirichlet
distribution with all `k!` concentration parameters equal to `1`. -/
def simplexUniformMeasure (k : ℕ) : Measure (EuclideanSpace ℝ (Equiv.Perm (Fin k))) :=
  dirichletMeasure (fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ))

/-- Definitional unfolding of `simplexUniformMeasure`. -/
theorem simplexUniformMeasure_def (k : ℕ) :
    simplexUniformMeasure k = dirichletMeasure (fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) := (rfl)

/-- `simplexUniformMeasure k` is a probability measure for every `k : ℕ`. -/
instance instIsProbabilityMeasureSimplexUniformMeasure (k : ℕ) :
    IsProbabilityMeasure (simplexUniformMeasure k) :=
  isProbabilityMeasure_dirichletMeasure (fun _ ↦ zero_lt_one)

/-- Almost every weight vector under `simplexUniformMeasure k` belongs to
`standardSimplex (Equiv.Perm (Fin k))`. -/
theorem ae_mem_standardSimplex_simplexUniformMeasure (k : ℕ) :
    ∀ᵐ α ∂simplexUniformMeasure k, α ∈ standardSimplex (Equiv.Perm (Fin k)) :=
  ae_mem_standardSimplex_dirichletMeasure _

private lemma sum_const_one_perm (k : ℕ) :
    (∑ _ : Equiv.Perm (Fin k), (1 : ℝ)) = (k.factorial : ℝ) := by
  simp [Fintype.card_perm]

/-- Expected value of a single coordinate `α_π` under `simplexUniformMeasure k`:
`𝔼[α_π] = 1 / k!`. -/
theorem expected_simplexUniform_coord (k : ℕ) (π : Equiv.Perm (Fin k)) :
    ∫ α, α π ∂simplexUniformMeasure k = 1 / (k.factorial : ℝ) := by
  rw [simplexUniformMeasure_def, expected_dirichlet_coord (fun _ ↦ zero_lt_one) π,
    sum_const_one_perm]

/-- Variance of a single coordinate `α_π` under `simplexUniformMeasure k`:
`𝕍[α_π] = (k! - 1) / ((k!)^2 (k! + 1))`. -/
theorem variance_simplexUniform_coord (k : ℕ) (π : Equiv.Perm (Fin k)) :
    variance (fun α ↦ α π) (simplexUniformMeasure k) =
      ((k.factorial : ℝ) - 1) / ((k.factorial : ℝ) ^ 2 * ((k.factorial : ℝ) + 1)) := by
  rw [simplexUniformMeasure_def, variance_dirichlet_coord (fun _ ↦ zero_lt_one) π,
    sum_const_one_perm, one_mul]

/-- Covariance of distinct coordinates `π ≠ τ` under `simplexUniformMeasure k`:
`Cov[α_π, α_τ] = -1 / ((k!)^2 (k! + 1))`. -/
theorem covariance_simplexUniform_coord_of_ne (k : ℕ) {π τ : Equiv.Perm (Fin k)} (h : π ≠ τ) :
    covariance (fun α ↦ α π) (fun α ↦ α τ) (simplexUniformMeasure k) =
      -1 / ((k.factorial : ℝ) ^ 2 * ((k.factorial : ℝ) + 1)) := by
  rw [simplexUniformMeasure_def, covariance_dirichlet_coord_of_ne (fun _ ↦ zero_lt_one) h,
    sum_const_one_perm, one_mul]

/-- The **general random discrete copula** `Y_k(u, v)` evaluated at `(u, v) : unitInterval²` and
simplex weight vector `α : EuclideanSpace ℝ (Equiv.Perm (Fin k))`, defined as the convex-weight
linear combination `∑_{π ∈ S_k} α_π C_π(u, v)`. -/
def randomDiscreteCopula (k : ℕ) [NeZero k] (u v : unitInterval)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) : ℝ :=
  ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).evalMesh u v

/-- Definitional unfolding of `randomDiscreteCopula`. -/
theorem randomDiscreteCopula_def (k : ℕ) [NeZero k] (u v : unitInterval) :
    randomDiscreteCopula k u v =
      fun α ↦ ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).evalMesh u v := (rfl)

/-- Pointwise evaluation of `randomDiscreteCopula`. -/
@[simp] theorem randomDiscreteCopula_apply (k : ℕ) [NeZero k] (u v : unitInterval)
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    randomDiscreteCopula k u v α =
      ∑ π : Equiv.Perm (Fin k), α π * (discreteCopulaPerm k π).evalMesh u v := (rfl)

/-- At grid vertices `(i / k, j / k)`, `randomDiscreteCopula` evaluates to
`∑_π α_π discreteCopulaPerm k π i j`. -/
theorem randomDiscreteCopula_copulaGridPoint (k : ℕ) [NeZero k] (i j : Fin (k + 1))
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin k))) :
    randomDiscreteCopula k (copulaGridPoint k i) (copulaGridPoint k j) α =
      ∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i j := by
  simp only [randomDiscreteCopula_apply, DiscreteCopula.evalMesh_copulaGridPoint]

/-- For every weight vector `α ∈ standardSimplex (Equiv.Perm (Fin k))`, the convex combination
`fun i j ↦ ∑_π α_π C_π(i, j)` satisfies `IsDiscreteCopula k`. -/
theorem isDiscreteCopula_convexComb_perm (k : ℕ) [NeZero k]
    {α : EuclideanSpace ℝ (Equiv.Perm (Fin k))}
    (hα : α ∈ standardSimplex (Equiv.Perm (Fin k))) :
    IsDiscreteCopula k
      (fun i j ↦ ∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i j) := by
  rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
  refine isDiscreteCopula_iff.mpr ⟨fun i ↦ by simp, fun j ↦ by simp, fun i ↦ ?_, fun j ↦ ?_,
    fun i j ↦ ?_⟩
  · simp only [DiscreteCopula.one_right, ← Finset.sum_mul, hsum, one_mul]
  · simp only [DiscreteCopula.one_left, ← Finset.sum_mul, hsum, one_mul]
  · have hrew :
        (∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i.succ j.succ) +
            (∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i.castSucc j.castSucc) -
            (∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i.castSucc j.succ) -
            (∑ π : Equiv.Perm (Fin k), α π * discreteCopulaPerm k π i.succ j.castSucc) =
          ∑ π : Equiv.Perm (Fin k), α π *
            (discreteCopulaPerm k π i.succ j.succ +
              discreteCopulaPerm k π i.castSucc j.castSucc -
              discreteCopulaPerm k π i.castSucc j.succ -
              discreteCopulaPerm k π i.succ j.castSucc) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ by ring
    rw [hrew]
    exact Finset.sum_nonneg fun π _ ↦
      mul_nonneg (hnonneg π) ((discreteCopulaPerm k π).cellMass_nonneg i j)

/-- Whenever `α ∈ standardSimplex (Equiv.Perm (Fin k))`, `randomDiscreteCopula k u v α` lies in
`Set.Icc 0 1`. -/
theorem randomDiscreteCopula_mem_Icc_of_mem_standardSimplex (k : ℕ) [NeZero k]
    (u v : unitInterval) {α : EuclideanSpace ℝ (Equiv.Perm (Fin k))}
    (hα : α ∈ standardSimplex (Equiv.Perm (Fin k))) :
    randomDiscreteCopula k u v α ∈ Set.Icc 0 1 := by
  rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
  rw [randomDiscreteCopula_apply, Set.mem_Icc]
  simp_rw [DiscreteCopula.evalMesh_def]
  refine ⟨Finset.sum_nonneg fun π _ ↦
    mul_nonneg (hnonneg π) ((discreteCopulaPerm k π).nonneg _ _), ?_⟩
  calc ∑ π : Equiv.Perm (Fin k),
        α π * discreteCopulaPerm k π (gridVertexIndex k u) (gridVertexIndex k v)
      ≤ ∑ π : Equiv.Perm (Fin k), α π * 1 :=
        Finset.sum_le_sum fun π _ ↦
          mul_le_mul_of_nonneg_left ((discreteCopulaPerm k π).le_one _ _) (hnonneg π)
    _ = 1 := by simp [hsum]

/-- Almost surely under `simplexUniformMeasure k`, `randomDiscreteCopula k u v α` takes values in
`Set.Icc 0 1`. -/
theorem ae_randomDiscreteCopula_mem_Icc (k : ℕ) [NeZero k] (u v : unitInterval) :
    ∀ᵐ α ∂simplexUniformMeasure k, randomDiscreteCopula k u v α ∈ Set.Icc 0 1 := by
  filter_upwards [ae_mem_standardSimplex_simplexUniformMeasure k] with α hα
  exact randomDiscreteCopula_mem_Icc_of_mem_standardSimplex k u v hα

end RandomDiscreteCopula

/-! ### 3. Linear-Combination Moment and Covariance Transfer on the Simplex -/

section SimplexLinearMoments

private lemma integrable_and_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rcases ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)) with ⟨hrest, hsum⟩
    have heq : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
      funext fun _ ↦ Finset.sum_cons ha
    have ha_int := hg a (Finset.mem_cons_self a s)
    rw [heq, Finset.sum_cons]
    exact ⟨ha_int.add hrest, by rw [integral_add ha_int hrest, hsum]⟩

/-- Every linear combination `α ↦ ∑_π α_π f(π)` belongs to `ℒ^p(simplexUniformMeasure k)` for all
`p : ℝ≥0∞` (in particular `p = 2`). -/
theorem memLp_sum_simplexUniformMeasure (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) (p : ℝ≥0∞) :
    MemLp (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * f π)
      p (simplexUniformMeasure k) := by
  refine MemLp.of_bound (by fun_prop) (∑ π : Equiv.Perm (Fin k), |f π|) ?_
  filter_upwards [ae_mem_standardSimplex_simplexUniformMeasure k] with α hα
  rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
  have hle1 (π : Equiv.Perm (Fin k)) : α π ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun τ _ ↦ hnonneg τ) (Finset.mem_univ π)
  rw [Real.norm_eq_abs]
  calc |∑ π : Equiv.Perm (Fin k), α π * f π|
      ≤ ∑ π : Equiv.Perm (Fin k), |α π * f π| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ π : Equiv.Perm (Fin k), α π * |f π| :=
        Finset.sum_congr rfl fun π _ ↦ by rw [abs_mul, abs_of_nonneg (hnonneg π)]
    _ ≤ ∑ π : Equiv.Perm (Fin k), 1 * |f π| :=
        Finset.sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_right (hle1 π) (abs_nonneg _)
    _ = ∑ π : Equiv.Perm (Fin k), |f π| := by simp

/-- Every linear combination `α ↦ ∑_π α_π f(π)` is integrable under `simplexUniformMeasure k`. -/
theorem integrable_sum_simplexUniformMeasure (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) :
    Integrable (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * f π)
      (simplexUniformMeasure k) :=
  memLp_one_iff_integrable.mp (memLp_sum_simplexUniformMeasure k f 1)

/-- **Simplex expectation transfer**: `𝔼[∑_π α_π f(π)] = (1 / k!) ∑_π f(π)`. -/
theorem expected_sum_simplexUniformMeasure (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) :
    ∫ α, (∑ π : Equiv.Perm (Fin k), α π * f π) ∂simplexUniformMeasure k =
      (1 / (k.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin k), f π := by
  have hint (π : Equiv.Perm (Fin k)) :
      Integrable (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ α π * f π)
        (simplexUniformMeasure k) :=
    memLp_one_iff_integrable.mp
      ((memLp_eval_dirichletMeasure (a := fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) π 1).mul_const
        (f π))
  rw [(integrable_and_integral_sum Finset.univ (fun π _ ↦ hint π)).2]
  simp_rw [integral_mul_const, expected_simplexUniform_coord k, ← Finset.mul_sum]

private lemma covariance_simplexUniform_coord_ite (k : ℕ) (π τ : Equiv.Perm (Fin k)) :
    covariance (fun α ↦ α π) (fun α ↦ α τ) (simplexUniformMeasure k) =
      ((if π = τ then (k.factorial : ℝ) else 0) - 1) /
        ((k.factorial : ℝ) ^ 2 * ((k.factorial : ℝ) + 1)) := by
  by_cases h : π = τ
  · subst h
    have hmeas : AEMeasurable (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ α π)
        (simplexUniformMeasure k) := by fun_prop
    rw [covariance_self hmeas, variance_simplexUniform_coord]; simp
  · rw [covariance_simplexUniform_coord_of_ne k h]; simp [h]

/-- **Simplex covariance transfer**: for any `f, g : Equiv.Perm (Fin k) → ℝ`, the covariance of
`∑_π α_π f(π)` and `∑_π α_π g(π)` under `simplexUniformMeasure k` equals `(k! + 1)⁻¹` times the
discrete uniform covariance of `f` and `g` on `Equiv.Perm (Fin k)`. -/
theorem covariance_sum_simplexUniformMeasure (k : ℕ) (f g : Equiv.Perm (Fin k) → ℝ) :
    covariance
        (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * f π)
        (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * g π)
        (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        ((1 / (k.factorial : ℝ)) * (∑ π, f π * g π) -
          ((1 / (k.factorial : ℝ)) * ∑ π, f π) * ((1 / (k.factorial : ℝ)) * ∑ τ, g τ)) := by
  set N : ℝ := (k.factorial : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hN : N ≠ 0 := hNpos.ne'
  have hN1 : N + 1 ≠ 0 := by linarith
  have hX (π : Equiv.Perm (Fin k)) :
      MemLp (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ f π * α π)
        2 (simplexUniformMeasure k) :=
    (memLp_eval_dirichletMeasure (a := fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) π 2).const_mul (f π)
  have hY (τ : Equiv.Perm (Fin k)) :
      MemLp (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ g τ * α τ)
        2 (simplexUniformMeasure k) :=
    (memLp_eval_dirichletMeasure (a := fun _ : Equiv.Perm (Fin k) ↦ (1 : ℝ)) τ 2).const_mul (g τ)
  have hfunX : (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * f π) =
      ∑ π : Equiv.Perm (Fin k), fun α ↦ f π * α π := by ext α; simp [mul_comm]
  have hfunY : (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ τ, α τ * g τ) =
      ∑ τ : Equiv.Perm (Fin k), fun α ↦ g τ * α τ := by ext α; simp [mul_comm]
  rw [hfunX, hfunY, covariance_sum_sum hX hY]
  have hterm (π τ : Equiv.Perm (Fin k)) :
      covariance (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ f π * α π)
          (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ g τ * α τ)
          (simplexUniformMeasure k) =
        (if π = τ then N * (f π * g τ) else 0) / (N ^ 2 * (N + 1)) -
          (f π * g τ) / (N ^ 2 * (N + 1)) := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_simplexUniform_coord_ite]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hdiag : (∑ π : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      if π = τ then N * (f π * g τ) else 0) = N * ∑ π : Equiv.Perm (Fin k), f π * g π := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun π _ ↦ by simp
  have hprod : (∑ π : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), f π * g τ) =
      (∑ π : Equiv.Perm (Fin k), f π) * ∑ τ : Equiv.Perm (Fin k), g τ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun π _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hdiag, hprod]; field_simp [hN, hN1]

/-- **Simplex variance transfer**: for any `f : Equiv.Perm (Fin k) → ℝ`, the variance of
`∑_π α_π f(π)` under `simplexUniformMeasure k` equals `(k! + 1)⁻¹` times the discrete uniform
variance of `f` on `Equiv.Perm (Fin k)`. -/
theorem variance_sum_simplexUniformMeasure (k : ℕ) (f : Equiv.Perm (Fin k) → ℝ) :
    variance (fun α : EuclideanSpace ℝ (Equiv.Perm (Fin k)) ↦ ∑ π, α π * f π)
        (simplexUniformMeasure k) =
      (1 / ((k.factorial : ℝ) + 1)) *
        ((1 / (k.factorial : ℝ)) * (∑ π, (f π) ^ 2) -
          ((1 / (k.factorial : ℝ)) * ∑ π, f π) ^ 2) := by
  have hmeas := (integrable_sum_simplexUniformMeasure k f).aemeasurable
  rw [← covariance_self hmeas, covariance_sum_simplexUniformMeasure]
  simp only [sq]

end SimplexLinearMoments

/-! ### 4. Integer-Parameter Dirichlet Linear Cumulative Distribution Integral Formula -/

section DirichletLinearCDF

private def finSuccSubtypeEquiv (m : ℕ) : Fin m ≃ {i : Fin (m + 1) // i ≠ 0} where
  toFun r := ⟨r.succ, Fin.succ_ne_zero r⟩
  invFun j := j.1.pred j.2
  left_inv r := Fin.pred_succ r
  right_inv j := Subtype.ext (Fin.succ_pred j.1 j.2)

private lemma volume_cornerSimplex_diff_open_eq_zero (m : ℕ) :
    volume ({t : Fin m → ℝ | (∀ r, 0 ≤ t r) ∧ ∑ r, t r ≤ 1} \
      {t : Fin m → ℝ | (∀ r, 0 < t r) ∧ ∑ r, t r < 1}) = 0 := by
  cases m with
  | zero => simp
  | succ d =>
    have hsub :
        {t : Fin (d + 1) → ℝ | (∀ r, 0 ≤ t r) ∧ ∑ r, t r ≤ 1} \
            {t : Fin (d + 1) → ℝ | (∀ r, 0 < t r) ∧ ∑ r, t r < 1} ⊆
          (⋃ r : Fin (d + 1), {t : Fin (d + 1) → ℝ | t r = 0}) ∪
            {t : Fin (d + 1) → ℝ | ∑ r, t r = 1} := by
      intro t ⟨⟨hnonneg, hsum_le⟩, hnot⟩
      by_contra hmem
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hmem
      exact hnot ⟨fun r ↦ lt_of_le_of_ne (hnonneg r) (Ne.symm (hmem.1 r)),
        lt_of_le_of_ne hsum_le hmem.2⟩
    have hcoord (r : Fin (d + 1)) : volume {t : Fin (d + 1) → ℝ | t r = 0} = 0 := by
      let S : Submodule ℝ (Fin (d + 1) → ℝ) := LinearMap.ker (LinearMap.proj r)
      refine Measure.addHaar_submodule volume S fun htop ↦ one_ne_zero (α := ℝ) ?_
      exact (htop ▸ Submodule.mem_top : (fun _ : Fin (d + 1) ↦ (1 : ℝ)) ∈ S)
    have hfacet : volume {t : Fin (d + 1) → ℝ | ∑ r, t r = 1} = 0 := by
      let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ r : Fin (d + 1), LinearMap.proj r
      let v₀ : Fin (d + 1) → ℝ := Pi.single 0 1
      have hv₀ : L v₀ = 1 := by simp [L, v₀]
      have hne : LinearMap.ker L ≠ ⊤ := fun htop ↦ one_ne_zero (α := ℝ) <| by
        have hv : v₀ ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        rwa [LinearMap.mem_ker, hv₀] at hv
      have hpre : {t : Fin (d + 1) → ℝ | ∑ r, t r = 1} =
          (fun t ↦ t + (-v₀)) ⁻¹' (LinearMap.ker L : Set (Fin (d + 1) → ℝ)) := by
        ext t
        have hLt : L t = ∑ r : Fin (d + 1), t r := by simp [L]
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
          map_add, map_neg, hv₀, hLt]
        constructor <;> intro h <;> linarith
      rw [hpre, measure_preimage_add_right]
      exact Measure.addHaar_submodule volume (LinearMap.ker L) hne
    exact measure_mono_null hsub (measure_union_null (measure_iUnion_null hcoord) hfacet)

/-- **Integer-parameter Dirichlet linear cumulative distribution integral formula**: for positive
integer concentration parameters `n : Fin (m + 1) → ℕ` (`∀ r, 1 ≤ n r`), real weights
`w_coeff : Fin m → ℝ`, and threshold `B : ℝ`, the probability that
`∑_{r : Fin m} w_coeff r * γ_{r + 1} ≤ B` under `\mathrm{Dir}(n_0, n_1, \dots, n_m)` equals
`((∑_r n_r - 1)! / ∏_r (n_r - 1)!)` times the `m`-dimensional Lebesgue integral of
`(1 - ∑_r t_r)^{n_0 - 1} ∏_r t_r^{n_{r + 1} - 1}` over the truncated corner simplex
`{t : Fin m → ℝ | (∀ r, 0 ≤ t r) ∧ ∑ r, t r ≤ 1 ∧ ∑ r, w_coeff r * t r ≤ B}`. -/
theorem dirichlet_linear_cdf_eq_setIntegral (m : ℕ) (n : Fin (m + 1) → ℕ)
    (hn : ∀ r, 1 ≤ n r) (w_coeff : Fin m → ℝ) (B : ℝ) :
    (dirichletMeasure (fun r : Fin (m + 1) ↦ (n r : ℝ))).real
        {γ : EuclideanSpace ℝ (Fin (m + 1)) | ∑ r : Fin m, w_coeff r * γ r.succ ≤ B} =
      ((((∑ r : Fin (m + 1), n r) - 1).factorial : ℝ) /
          ∏ r : Fin (m + 1), ((n r - 1).factorial : ℝ)) *
        ∫ t in {t : Fin m → ℝ |
            (∀ r, 0 ≤ t r) ∧ (∑ r, t r ≤ 1) ∧ (∑ r, w_coeff r * t r ≤ B)},
          (1 - ∑ r, t r) ^ (n 0 - 1) * ∏ r : Fin m, (t r) ^ (n r.succ - 1) := by
  set a : Fin (m + 1) → ℝ := fun r ↦ (n r : ℝ)
  have ha : ∀ r : Fin (m + 1), 0 < a r := fun r ↦ Nat.cast_pos.mpr (hn r)
  set E : Set (EuclideanSpace ℝ (Fin (m + 1))) := {γ | ∑ r : Fin m, w_coeff r * γ r.succ ≤ B}
  have hE_meas : MeasurableSet E := (isClosed_le (by fun_prop) continuous_const).measurableSet
  set S : Set ({i : Fin (m + 1) // i ≠ 0} → ℝ) := dirichletChart (0 : Fin (m + 1)) ⁻¹' E
  have hS_meas : MeasurableSet S := measurable_dirichletChart hE_meas
  let e : (Fin m → ℝ) ≃ᵐ ({i : Fin (m + 1) // i ≠ 0} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (m + 1) // i ≠ 0} ↦ ℝ) (finSuccSubtypeEquiv m)
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ (finSuccSubtypeEquiv m)
  have he_apply (t : Fin m → ℝ) (r : Fin m) : e t (finSuccSubtypeEquiv m r) = t r :=
    MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : {i : Fin (m + 1) // i ≠ 0} ↦ ℝ) (finSuccSubtypeEquiv m) t r
  have he_sum (t : Fin m → ℝ) : (∑ j : {i : Fin (m + 1) // i ≠ 0}, e t j) = ∑ r : Fin m, t r := by
    rw [← (finSuccSubtypeEquiv m).sum_comp (fun j ↦ e t j)]
    exact Finset.sum_congr rfl fun r _ ↦ he_apply t r
  set C_const : ℝ := (((∑ r : Fin (m + 1), n r) - 1).factorial : ℝ) /
    ∏ r : Fin (m + 1), ((n r - 1).factorial : ℝ)
  have hC_nonneg : 0 ≤ C_const :=
    div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  set P_poly : (Fin m → ℝ) → ℝ :=
    fun t ↦ (1 - ∑ r : Fin m, t r) ^ (n 0 - 1) * ∏ r : Fin m, (t r) ^ (n r.succ - 1)
  set U_open : Set (Fin m → ℝ) := {t | (∀ r, 0 < t r) ∧ ∑ r, t r < 1}
  set K : Set (Fin m → ℝ) :=
    {t : Fin m → ℝ | (∀ r, 0 ≤ t r) ∧ (∑ r, t r ≤ 1) ∧ (∑ r, w_coeff r * t r ≤ B)}
  set K_open : Set (Fin m → ℝ) :=
    {t : Fin m → ℝ | (∀ r, 0 < t r) ∧ (∑ r, t r < 1) ∧ (∑ r, w_coeff r * t r ≤ B)}
  have he_mem_region (t : Fin m → ℝ) : e t ∈ dirichletChartRegion 0 ↔ t ∈ U_open := by
    rw [mem_dirichletChartRegion_iff, he_sum]
    refine and_congr_left' ⟨fun h r ↦ ?_, fun h j ↦ ?_⟩
    · simpa only [he_apply t r] using h (finSuccSubtypeEquiv m r)
    · obtain ⟨r, rfl⟩ := (finSuccSubtypeEquiv m).surjective j
      simpa only [he_apply t r] using h r
  have he_mem_S (t : Fin m → ℝ) : e t ∈ S ↔ ∑ r : Fin m, w_coeff r * t r ≤ B := by
    have hcoord (r : Fin m) : dirichletChart (0 : Fin (m + 1)) (e t) r.succ = t r := by
      rw [dirichletChart_apply_of_ne 0 (e t) (Fin.succ_ne_zero r)]; exact he_apply t r
    simp only [S, E, Set.mem_preimage, Set.mem_ofPred_eq, hcoord]
  have hGamma_num : Real.Gamma (∑ r : Fin (m + 1), a r) =
      (((∑ r : Fin (m + 1), n r) - 1).factorial : ℝ) := by
    have hsum_pos : 1 ≤ ∑ r : Fin (m + 1), n r :=
      (hn 0).trans (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (Finset.mem_univ 0))
    have hcast : (∑ r : Fin (m + 1), a r) = (((∑ r : Fin (m + 1), n r) - 1 : ℕ) : ℝ) + 1 := by
      simp only [a, ← Nat.cast_sum]; exact_mod_cast (Nat.sub_add_cancel hsum_pos).symm
    rw [hcast, Real.Gamma_nat_eq_factorial]
  have hGamma_den : (∏ r : Fin (m + 1), Real.Gamma (a r)) =
      ∏ r : Fin (m + 1), ((n r - 1).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hcast : a r = ((n r - 1 : ℕ) : ℝ) + 1 := by
      simp only [a]; exact_mod_cast (Nat.sub_add_cancel (hn r)).symm
    rw [hcast, Real.Gamma_nat_eq_factorial]
  have hpdf_comp (t : Fin m → ℝ) :
      S.indicator (dirichletChartPDF a 0) (e t) =
        K_open.indicator (fun x ↦ ENNReal.ofReal (C_const * P_poly x)) t := by
    by_cases htS : e t ∈ S
    · have hw : ∑ r : Fin m, w_coeff r * t r ≤ B := (he_mem_S t).mp htS
      rw [Set.indicator_of_mem htS]
      by_cases htU : t ∈ U_open
      · have hreg : e t ∈ dirichletChartRegion 0 := (he_mem_region t).mpr htU
        have htK : t ∈ K_open := ⟨htU.1, htU.2, hw⟩
        rw [Set.indicator_of_mem htK, dirichletChartPDF_eq_ofReal,
          dirichletChartPDFReal_of_mem a hreg, hGamma_num, hGamma_den, he_sum]
        have hsub0 : a 0 - 1 = ((n 0 - 1 : ℕ) : ℝ) := by
          simp only [a, Nat.cast_sub (hn 0), Nat.cast_one]
        have hprod_eq : (∏ j : {i : Fin (m + 1) // i ≠ 0}, e t j ^ (a j.1 - 1)) =
            ∏ r : Fin m, (t r) ^ (n r.succ - 1) := by
          rw [← (finSuccSubtypeEquiv m).prod_comp (fun j ↦ e t j ^ (a j.1 - 1))]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hsubr : a (finSuccSubtypeEquiv m r).1 - 1 = ((n r.succ - 1 : ℕ) : ℝ) := by
            simp only [finSuccSubtypeEquiv, Equiv.coe_fn_mk, a, Nat.cast_sub (hn r.succ),
              Nat.cast_one]
          rw [he_apply t r, hsubr, Real.rpow_natCast]
        rw [hsub0, Real.rpow_natCast, hprod_eq]
        exact congrArg ENNReal.ofReal (by ring)
      · have htK : t ∉ K_open := fun h ↦ htU ⟨h.1, h.2.1⟩
        rw [Set.indicator_of_notMem htK,
          dirichletChartPDF_of_notMem a (fun h ↦ htU ((he_mem_region t).mp h))]
    · have htK : t ∉ K_open := fun h ↦ htS ((he_mem_S t).mpr h.2.2)
      rw [Set.indicator_of_notMem htS, Set.indicator_of_notMem htK]
  have hKopen_meas : MeasurableSet K_open := by
    have h1 : MeasurableSet {t : Fin m → ℝ | ∀ r, 0 < t r} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦ measurableSet_lt measurable_const (measurable_pi_apply r)
    have h2 : MeasurableSet {t : Fin m → ℝ | ∑ r, t r < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h3 : MeasurableSet {t : Fin m → ℝ | ∑ r, w_coeff r * t r ≤ B} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h1.inter (h2.inter h3)
  have hmeas_E : dirichletMeasure a E =
      ∫⁻ t in K_open, ENNReal.ofReal (C_const * P_poly t) ∂volume := by
    rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha 0,
      Measure.map_apply measurable_dirichletChart hE_meas,
      withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas, ← hmp.map_eq,
      lintegral_map ((measurable_dirichletChartPDF a 0).indicator hS_meas) e.measurable]
    simp_rw [hpdf_comp]; rw [lintegral_indicator hKopen_meas]
  have hae_set : (K_open : Set (Fin m → ℝ)) =ᵐ[volume] K := by
    rw [ae_eq_set]
    have hsub : K \ K_open ⊆
        {t : Fin m → ℝ | (∀ r, 0 ≤ t r) ∧ ∑ r, t r ≤ 1} \
          {t : Fin m → ℝ | (∀ r, 0 < t r) ∧ ∑ r, t r < 1} :=
      fun t ⟨htK, htno⟩ ↦ ⟨⟨htK.1, htK.2.1⟩, fun h ↦ htno ⟨h.1, h.2, htK.2.2⟩⟩
    refine ⟨?_, measure_mono_null hsub (volume_cornerSimplex_diff_open_eq_zero m)⟩
    have hempty : K_open \ K = ∅ := by
      ext t
      simp only [Set.mem_sdiff, K_open, K, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      exact hnot ⟨fun r ↦ (h1 r).le, h2.le, h3⟩
    simp [hempty]
  rw [Measure.restrict_congr_set hae_set] at hmeas_E
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {t : Fin m → ℝ | ∀ r, 0 ≤ t r} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_apply r)
    have h2 : IsClosed {t : Fin m → ℝ | ∑ r, t r ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {t : Fin m → ℝ | ∑ r, w_coeff r * t r ≤ B} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Fin m ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_closed fun t ht r _ ↦ ?_
    exact ⟨ht.1 r, (Finset.single_le_sum (fun s _ ↦ ht.1 s) (Finset.mem_univ r)).trans ht.2.1⟩
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_compact.measure_lt_top⟩
  have hcont : Continuous (fun t ↦ C_const * P_poly t) := by fun_prop
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (fun t ↦ C_const * P_poly t) (volume.restrict K) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hK_closed.measurableSet] with t ht using hM t ht
  have hnn : 0 ≤ᵐ[volume.restrict K] (fun t ↦ C_const * P_poly t) := by
    filter_upwards [ae_restrict_mem hK_closed.measurableSet] with t ht
    exact mul_nonneg hC_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.1) _)
      (Finset.prod_nonneg fun r _ ↦ pow_nonneg (ht.1 r) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hmeas_E
  rw [measureReal_def, hmeas_E, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    integral_const_mul]

end DirichletLinearCDF

end Papers.arxiv_2603_13953
