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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Midpoint Distribution, Closed-Form Law, and Moments on the `4 × 4` Equidistant Mesh

Complete midpoint analysis (`k = 4`, `u = v = 1 / 2`) for the general simplex random discrete
copula `Y_4(1 / 2, 1 / 2)` on `\Delta_4`, establishing the permutation level-set counts
`(n_0, n_1, n_2) = (4, 16, 4)`, the two-dimensional Dirichlet integral representation of
`\mathbb{P}[Y_4(1 / 2, 1 / 2) \le w]`, the closed-form four-branch polynomial cumulative
distribution function, everywhere differentiability and the closed-form Lebesgue density law, and
exact first and second-order moments under standard Lean axioms.

* `halfUnitInterval`, `card_permLevelSet_four_two_two`: midpoint vertex `1 / 2 ∈ \delta_4` and
  cardinalities `(|L_{220}|, |L_{221}|, |L_{222}|) = (4, 16, 4)`.
* `exampleFourCDF`, `exampleFourDensity`, `cdf_randomDiscreteCopula_four_half_eq_integral`,
  `cdf_randomDiscreteCopula_four_half_eq`: 2D Dirichlet integral and closed-form piecewise CDF.
* `hasDerivAt_exampleFourCDF`, `exampleFourDensity_nonneg`,
  `map_randomDiscreteCopula_four_half_eq_withDensity`: differentiability and law density.
* `expected_randomDiscreteCopula_four_half`, `variance_randomPermCopula_four_half`,
  `variance_randomDiscreteCopula_four_half`,
  `variance_randomDiscreteCopula_four_half_ne_one_div_48`: midpoint mean `1 / 4`,
  permutation-copula variance `1 / 48`, and simplex-copula variance `1 / 1200`
  (Section 4, Theorem 4.3, and Example 4.5 of `Random_discrete_copulas_revision_2.tex`,
  `arXiv:2603.13953v3`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_13953
open Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Midpoint Grid Coordinate and Level-Set Counts `(4, 16, 4)` -/

/-- The midpoint `1 / 2` of `unitInterval`, realized as vertex `2` of the `4`-mesh `\delta_4`. -/
def halfUnitInterval : unitInterval := copulaGridPoint 4 2
/-- Definitional unfolding of `halfUnitInterval`. -/
theorem halfUnitInterval_def : halfUnitInterval = copulaGridPoint 4 2 := (rfl)
/-- Real coercion of `halfUnitInterval`: `(halfUnitInterval : ℝ) = 1 / 2`. -/
@[simp] theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by
  rw [halfUnitInterval_def, coe_copulaGridPoint]; norm_num
/-- `halfUnitInterval` belongs to the equidistant partition `discreteGrid 4`. -/
theorem halfUnitInterval_mem_discreteGrid : halfUnitInterval ∈ discreteGrid 4 :=
  copulaGridPoint_mem_discreteGrid 4 2
/-- Vertex index of `halfUnitInterval` in `discreteGrid 4`. -/
@[simp] theorem gridVertexIndex_four_halfUnitInterval :
    gridVertexIndex 4 halfUnitInterval = 2 := by
  rw [halfUnitInterval_def, gridVertexIndex_copulaGridPoint]
/-- Exact level-set cardinalities `(|L_{220}|, |L_{221}|, |L_{222}|) = (4, 16, 4)` at `k = 4`,
`i = j = 2`. -/
theorem card_permLevelSet_four_two_two :
    (permLevelSet 4 2 2 0).card = 4 ∧
      (permLevelSet 4 2 2 1).card = 16 ∧
      (permLevelSet 4 2 2 2).card = 4 := by
  have h2 : (2 : ℕ) ≤ 4 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> · rw [card_permLevelSet_of_bounds h2 h2]; norm_num

private def permMidpointIndex (π : Equiv.Perm (Fin 4)) : Fin 3 :=
  ⟨(Finset.univ.filter fun a : Fin 4 ↦ (a : ℕ) < 2 ∧ (π a : ℕ) < 2).card, by
    have q := quadrant_cards_of_mem_permLevelSet (k := 4) (i := 2) (j := 2)
      (by decide) (by decide) (π := π) (mem_permLevelSet_iff.mpr rfl)
    omega⟩
private lemma filter_permMidpointIndex_eq (r : Fin 3) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ permMidpointIndex π = r) =
      permLevelSet 4 2 2 (r : ℕ) := by
  ext π; simp [permMidpointIndex, Fin.ext_iff]
private lemma permMidpointIndex_surjective : Surjective permMidpointIndex := fun r ↦ by
  have hpos : 0 < (permLevelSet 4 2 2 (r : ℕ)).card := by
    fin_cases r <;> simp [card_permLevelSet_four_two_two]
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  rw [← filter_permMidpointIndex_eq, Finset.mem_filter] at hπ
  exact ⟨π, hπ.2⟩
private def fourMidpointParams : Fin 3 → ℕ := ![4, 16, 4]
private lemma map_permMidpointIndex_simplexUniformMeasure :
    (simplexUniformMeasure 4).map (euclideanFiberSum permMidpointIndex) =
      dirichletMeasure (fun r : Fin 3 ↦ (fourMidpointParams r : ℝ)) := by
  rw [simplexUniformMeasure_def,
    map_partitionSum_dirichletMeasure permMidpointIndex_surjective (fun _ ↦ zero_lt_one)]
  congr 1; ext r
  rw [filter_permMidpointIndex_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  fin_cases r <;> simp [fourMidpointParams, card_permLevelSet_four_two_two]
private lemma randomDiscreteCopula_four_half_eq_fiberSum
    (α : EuclideanSpace ℝ (Equiv.Perm (Fin 4))) :
    randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α =
      (euclideanFiberSum permMidpointIndex α 1 +
        2 * euclideanFiberSum permMidpointIndex α 2) / 4 := by
  rw [halfUnitInterval_def, randomDiscreteCopula_copulaGridPoint]
  have hval (π : Equiv.Perm (Fin 4)) :
      discreteCopulaPerm 4 π 2 2 = ((permMidpointIndex π : ℕ) : ℝ) / 4 := by
    simp [permMidpointIndex]
  simp_rw [hval]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      permMidpointIndex π ∈ (Finset.univ : Finset (Fin 3)) := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm (r : Fin 3) :
      (∑ π ∈ Finset.univ.filter (permMidpointIndex · = r),
          α π * (((permMidpointIndex π : ℕ) : ℝ) / 4)) =
        euclideanFiberSum permMidpointIndex α r * ((r : ℝ) / 4) := by
    rw [euclideanFiberSum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  simp_rw [hterm]; rw [Fin.sum_univ_three]; norm_num; ring

/-! ### 2. Closed-Form Piecewise CDF and Density Definitions -/

/-- Closed-form cumulative distribution function of `Y_4(1 / 2, 1 / 2)` across all `w : ℝ`. -/
def exampleFourCDF (w : ℝ) : ℝ :=
  if w < 0 then 0
  else if w < 1 / 4 then
    (1 / 16 : ℝ) * (4 * w) ^ 20 * (-72352 * w ^ 3 + 62744 * w ^ 2 - 18216 * w + 1771)
  else if w < 1 / 2 then
    1 - (1 / 16 : ℝ) * (2 - 4 * w) ^ 20 * (72352 * w ^ 3 - 45784 * w ^ 2 + 9736 * w - 695)
  else 1
/-- Definitional unfolding of `exampleFourCDF`. -/
theorem exampleFourCDF_def (w : ℝ) :
    exampleFourCDF w =
      if w < 0 then 0
      else if w < 1 / 4 then
        (1 / 16 : ℝ) * (4 * w) ^ 20 * (-72352 * w ^ 3 + 62744 * w ^ 2 - 18216 * w + 1771)
      else if w < 1 / 2 then
        1 - (1 / 16 : ℝ) * (2 - 4 * w) ^ 20 * (72352 * w ^ 3 - 45784 * w ^ 2 + 9736 * w - 695)
      else 1 := (rfl)
/-- Branch evaluation of `exampleFourCDF` for `w < 0`. -/
theorem exampleFourCDF_of_lt_zero {w : ℝ} (hw : w < 0) : exampleFourCDF w = 0 := by
  rw [exampleFourCDF_def, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
/-- Branch evaluation of `exampleFourCDF` on `0 ≤ w < 1 / 4`. -/
theorem exampleFourCDF_of_mem_Ico_zero_quarter {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1 / 4) :
    exampleFourCDF w =
      (1 / 16 : ℝ) * (4 * w) ^ 20 * (-72352 * w ^ 3 + 62744 * w ^ 2 - 18216 * w + 1771) := by
  rw [exampleFourCDF_def]; split_ifs <;> linarith
/-- Branch evaluation of `exampleFourCDF` on `0 ≤ w ≤ 1 / 4`. -/
theorem exampleFourCDF_of_mem_Icc_zero_quarter {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    exampleFourCDF w =
      (1 / 16 : ℝ) * (4 * w) ^ 20 * (-72352 * w ^ 3 + 62744 * w ^ 2 - 18216 * w + 1771) := by
  rcases lt_or_eq_of_le hw1 with hlt | rfl
  · exact exampleFourCDF_of_mem_Ico_zero_quarter hw0 hlt
  · rw [exampleFourCDF_def]; split_ifs <;> norm_num at *
/-- Branch evaluation of `exampleFourCDF` on `1 / 4 ≤ w < 1 / 2`. -/
theorem exampleFourCDF_of_mem_Ico_quarter_half {w : ℝ} (hw1 : 1 / 4 ≤ w) (hw2 : w < 1 / 2) :
    exampleFourCDF w =
      1 - (1 / 16 : ℝ) * (2 - 4 * w) ^ 20 * (72352 * w ^ 3 - 45784 * w ^ 2 + 9736 * w - 695) := by
  rw [exampleFourCDF_def]; split_ifs <;> linarith
/-- Branch evaluation of `exampleFourCDF` for `1 / 2 ≤ w`. -/
theorem exampleFourCDF_of_half_le {w : ℝ} (hw : 1 / 2 ≤ w) : exampleFourCDF w = 1 := by
  rw [exampleFourCDF_def]; split_ifs <;> linarith

/-- Closed-form probability density function of `Y_4(1 / 2, 1 / 2)` across all `w : ℝ`. -/
def exampleFourDensity (w : ℝ) : ℝ :=
  if 0 ≤ w ∧ w < 1 / 4 then
    23 * (4 * w) ^ 19 * (-18088 * w ^ 3 + 15004 * w ^ 2 - 4158 * w + 385)
  else if 1 / 4 ≤ w ∧ w < 1 / 2 then
    23 * (2 - 4 * w) ^ 19 * (18088 * w ^ 3 - 12128 * w ^ 2 + 2720 * w - 204)
  else 0
/-- Definitional unfolding of `exampleFourDensity`. -/
theorem exampleFourDensity_def (w : ℝ) :
    exampleFourDensity w =
      if 0 ≤ w ∧ w < 1 / 4 then
        23 * (4 * w) ^ 19 * (-18088 * w ^ 3 + 15004 * w ^ 2 - 4158 * w + 385)
      else if 1 / 4 ≤ w ∧ w < 1 / 2 then
        23 * (2 - 4 * w) ^ 19 * (18088 * w ^ 3 - 12128 * w ^ 2 + 2720 * w - 204)
      else 0 := (rfl)
/-- Branch evaluation of `exampleFourDensity` for `w < 0`. -/
theorem exampleFourDensity_of_lt_zero {w : ℝ} (hw : w < 0) : exampleFourDensity w = 0 := by
  rw [exampleFourDensity_def]; split_ifs with h1 h2 <;> [linarith [h1.1]; linarith [h2.1]; rfl]
/-- Branch evaluation of `exampleFourDensity` on `0 ≤ w < 1 / 4`. -/
theorem exampleFourDensity_of_mem_Ico_zero_quarter {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1 / 4) :
    exampleFourDensity w =
      23 * (4 * w) ^ 19 * (-18088 * w ^ 3 + 15004 * w ^ 2 - 4158 * w + 385) := by
  rw [exampleFourDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw0, hw1⟩ h]
/-- Branch evaluation of `exampleFourDensity` on `1 / 4 ≤ w < 1 / 2`. -/
theorem exampleFourDensity_of_mem_Ico_quarter_half {w : ℝ} (hw1 : 1 / 4 ≤ w) (hw2 : w < 1 / 2) :
    exampleFourDensity w =
      23 * (2 - 4 * w) ^ 19 * (18088 * w ^ 3 - 12128 * w ^ 2 + 2720 * w - 204) := by
  rw [exampleFourDensity_def]
  split_ifs with h1 h2 <;> [linarith [h1.2]; rfl; exact absurd ⟨hw1, hw2⟩ h2]
/-- Branch evaluation of `exampleFourDensity` for `1 / 2 ≤ w`. -/
theorem exampleFourDensity_of_half_le {w : ℝ} (hw : 1 / 2 ≤ w) : exampleFourDensity w = 0 := by
  rw [exampleFourDensity_def]; split_ifs with h1 h2 <;> [linarith [h1.2]; linarith [h2.2]; rfl]

/-! ### 3. Two-Dimensional Integral Formula and Closed-Form CDF Evaluation -/

/-- **Two-dimensional Dirichlet integral representation** of `\mathbb{P}[Y_4(1 / 2, 1 / 2) \le w]`
for every `w : ℝ`. -/
theorem cdf_randomDiscreteCopula_four_half_eq_integral (w : ℝ) :
    (simplexUniformMeasure 4).real
        {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} =
      ((Nat.factorial 23 : ℝ) / ((Nat.factorial 3 : ℝ) * Nat.factorial 15 * Nat.factorial 3)) *
        ∫ t in {t : Fin 2 → ℝ | 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 ≤ 1 ∧ t 0 + 2 * t 1 ≤ 4 * w},
          (1 - t 0 - t 1) ^ 3 * (t 0) ^ 15 * (t 1) ^ 3 := by
  set E : Set (EuclideanSpace ℝ (Fin 3)) := {γ | ∑ r : Fin 2, (![(1 : ℝ), 2] r) * γ r.succ ≤ 4 * w}
  have hE_meas : MeasurableSet E := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre : {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} =
      euclideanFiberSum permMidpointIndex ⁻¹' E := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Fin.sum_univ_two,
      randomDiscreteCopula_four_half_eq_fiberSum]
    norm_num; constructor <;> intro h <;> linarith
  rw [show (simplexUniformMeasure 4).real _ =
      (dirichletMeasure (fun r : Fin 3 ↦ (fourMidpointParams r : ℝ))).real E by
    rw [measureReal_def, measureReal_def, hpre,
      ← Measure.map_apply (measurable_euclideanFiberSum permMidpointIndex) hE_meas,
      map_permMidpointIndex_simplexUniformMeasure]]
  have hn : ∀ r : Fin 3, 1 ≤ fourMidpointParams r := fun r ↦ by fin_cases r <;> decide
  rw [dirichlet_linear_cdf_eq_setIntegral 2 fourMidpointParams hn ![(1 : ℝ), 2] (4 * w)]
  have hconst : ((((∑ r : Fin 3, fourMidpointParams r) - 1).factorial : ℝ) /
      ∏ r : Fin 3, ((fourMidpointParams r - 1).factorial : ℝ)) =
      (Nat.factorial 23 : ℝ) / ((Nat.factorial 3 : ℝ) * Nat.factorial 15 * Nat.factorial 3) := by
    rw [Fin.sum_univ_three, Fin.prod_univ_three]; simp [fourMidpointParams]
  have hset : {t : Fin 2 → ℝ |
      (∀ r, 0 ≤ t r) ∧ (∑ r, t r ≤ 1) ∧ (∑ r, ![(1 : ℝ), 2] r * t r ≤ 4 * w)} =
      {t : Fin 2 → ℝ | 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 ≤ 1 ∧ t 0 + 2 * t 1 ≤ 4 * w} := by
    ext t; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]; tauto
  rw [hconst, hset]; congr 1
  have hmeas_S : MeasurableSet
      {t : Fin 2 → ℝ | 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 ≤ 1 ∧ t 0 + 2 * t 1 ≤ 4 * w} := by
    have h3 : IsClosed {t : Fin 2 → ℝ | t 0 + t 1 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h4 : IsClosed {t : Fin 2 → ℝ | t 0 + 2 * t 1 ≤ 4 * w} :=
      isClosed_le (by fun_prop) continuous_const
    exact (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
      ((isClosed_le continuous_const (continuous_apply 1)).measurableSet.inter
        (h3.measurableSet.inter h4.measurableSet))
  refine setIntegral_congr_fun hmeas_S fun t _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, fourMidpointParams]; norm_num; ring

private lemma integral_pow_mul_sub_two_pow (w : ℝ) : ∀ n m : ℕ,
    ∫ y in (0 : ℝ)..(2 * w), y ^ n * (4 * w - 2 * y) ^ m =
      (n.factorial * m.factorial : ℝ) / ((n + m + 1).factorial : ℝ) *
        ((1 / 2 : ℝ) ^ (n + 1)) * (4 * w) ^ (n + m + 1)
  | 0, m => by
    let F : ℝ → ℝ := fun y ↦ -((4 * w - 2 * y) ^ (m + 1)) / (2 * ((m : ℝ) + 1))
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * w),
        HasDerivAt F (y ^ 0 * (4 * w - 2 * y) ^ m) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * w - 2 * t) (0 - 2 * 1) y :=
        (hasDerivAt_const y (4 * w)).sub ((hasDerivAt_id y).const_mul 2)
      refine (((hlin.pow (m + 1)).neg).div_const (2 * ((m : ℝ) + 1))).congr_deriv ?_
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hm1]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp [F]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [show 4 * w - 2 * (2 * w) = (0 : ℝ) by ring, zero_pow (Nat.succ_ne_zero m),
      show 4 * w - 2 * (0 : ℝ) = 4 * w by ring, zero_add, Nat.factorial_succ]
    push_cast; field_simp [hm1, hmf]; ring
  | n + 1, m => by
    let G : ℝ → ℝ := fun y ↦ -(y ^ (n + 1) * (4 * w - 2 * y) ^ (m + 1)) / (2 * ((m : ℝ) + 1))
    let g : ℝ → ℝ := fun y ↦ y ^ (n + 1) * (4 * w - 2 * y) ^ m -
      (((n : ℝ) + 1) / (2 * ((m : ℝ) + 1))) * (y ^ n * (4 * w - 2 * y) ^ (m + 1))
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * w), HasDerivAt G (g y) y := fun y _ ↦ by
      have hy : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y :=
        hasDerivAt_pow (n + 1) y
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * w - 2 * t) (0 - 2 * 1) y :=
        (hasDerivAt_const y (4 * w)).sub ((hasDerivAt_id y).const_mul 2)
      have hG := ((hy.mul (hlin.pow (m + 1))).neg).div_const (2 * ((m : ℝ) + 1))
      refine hG.congr_deriv ?_; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      dsimp [g]; push_cast; field_simp [hm1]; ring
    have hint0 : ∫ y in (0 : ℝ)..(2 * w), g y = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp [G]
      rw [show 4 * w - 2 * (2 * w) = (0 : ℝ) by ring, zero_pow (Nat.succ_ne_zero m),
        zero_pow (Nat.succ_ne_zero n)]; ring
    rw [show g = _ from rfl,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, sub_eq_zero] at hint0
    rw [hint0, integral_pow_mul_sub_two_pow w n (m + 1)]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hnm : ((n + 1 + m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n + (m + 1) + 1 = n + 1 + m + 1 by omega, Nat.factorial_succ n,
      Nat.factorial_succ m, pow_succ (1 / 2 : ℝ) (n + 1)]
    push_cast; field_simp [hm1, hnm]

private lemma cdf_four_half_of_mem_Icc_zero_quarter {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    (simplexUniformMeasure 4).real
        {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} =
      exampleFourCDF w := by
  rw [cdf_randomDiscreteCopula_four_half_eq_integral,
    exampleFourCDF_of_mem_Icc_zero_quarter hw0 hw1]
  set S₂ : Set (Fin 2 → ℝ) := {t | 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 ≤ 1 ∧ t 0 + 2 * t 1 ≤ 4 * w}
  set R : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 2 * w ∧ 0 ≤ p.1 ∧ p.1 ≤ 4 * w - 2 * p.2}
  have hR_closed : IsClosed R :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst (by fun_prop))))
  have hR_compact : IsCompact R :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hR_closed fun _ hp ↦ by
        rcases hp with ⟨hy0, hyw, hx0, hxw⟩; exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' R = S₂ := by
    ext t; simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, R, S₂, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy0, _, hx0, hxw⟩ ↦ ⟨hx0, hy0, by linarith, by linarith⟩,
      fun ⟨hx0, hy0, _, h2w⟩ ↦ ⟨hy0, by linarith, hx0, by linarith⟩⟩
  let P : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1 - p.2) ^ 3 * p.1 ^ 15 * p.2 ^ 3
  have hmap_int : (∫ t in S₂, (1 - t 0 - t 1) ^ 3 * (t 0) ^ 15 * (t 1) ^ 3) =
      ∫ p : ℝ × ℝ, R.indicator P p ∂(volume.prod volume) := by
    change _ = ∫ p : ℝ × ℝ, R.indicator P p ∂volume
    rw [← hpre, integral_indicator hR_closed.measurableSet]
    exact (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding P R
  have hint_prod : Integrable (R.indicator P) (volume.prod volume) := by
    change Integrable (R.indicator P) volume
    rw [integrable_indicator_iff hR_closed.measurableSet]
    have hcontP : Continuous P := by fun_prop
    obtain ⟨M, hM⟩ := hR_compact.exists_bound_of_continuousOn hcontP.continuousOn
    have : IsFiniteMeasure (volume.restrict R) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hR_compact.measure_lt_top⟩
    refine Integrable.of_bound hcontP.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hR_closed.measurableSet] with p hp using hM p hp
  rw [hmap_int, integral_prod_symm _ hint_prod]
  have hslice_y (y : ℝ) : (∫ x, R.indicator P (x, y)) = (Set.Icc (0 : ℝ) (2 * w)).indicator
      (fun y ↦ ∫ x in (0 : ℝ)..(4 * w - 2 * y), P (x, y)) y := by
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (2 * w)
    · rw [Set.indicator_of_mem hy]
      have hx_ind : (fun x : ℝ ↦ R.indicator P (x, y)) =
          (Set.Icc (0 : ℝ) (4 * w - 2 * y)).indicator (fun x ↦ P (x, y)) := by
        ext x; have hiff : (x, y) ∈ R ↔ x ∈ Set.Icc (0 : ℝ) (4 * w - 2 * y) := by
          simp [R, hy.1, hy.2]
        by_cases hx : x ∈ Set.Icc (0 : ℝ) (4 * w - 2 * y)
        · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
      rw [hx_ind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hy.2])]
    · rw [Set.indicator_of_notMem hy]
      have hx0 : (fun x : ℝ ↦ R.indicator P (x, y)) = 0 :=
        funext fun x ↦ Set.indicator_of_notMem (fun (h : (x, y) ∈ R) ↦ hy ⟨h.1, h.2.1⟩) _
      rw [hx0, Pi.zero_def, integral_zero]
  simp_rw [hslice_y]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hinner_eval (y : ℝ) : (∫ x in (0 : ℝ)..(4 * w - 2 * y), P (x, y)) =
      (1 / 16 : ℝ) * (y ^ 3 * (4 * w - 2 * y) ^ 16) -
        (3 / 17 : ℝ) * (y ^ 3 * (4 * w - 2 * y) ^ 17) +
        (1 / 6 : ℝ) * (y ^ 3 * (4 * w - 2 * y) ^ 18) -
        (1 / 19 : ℝ) * (y ^ 3 * (4 * w - 2 * y) ^ 19) -
        (3 / 16 : ℝ) * (y ^ 4 * (4 * w - 2 * y) ^ 16) +
        (6 / 17 : ℝ) * (y ^ 4 * (4 * w - 2 * y) ^ 17) -
        (1 / 6 : ℝ) * (y ^ 4 * (4 * w - 2 * y) ^ 18) +
        (3 / 16 : ℝ) * (y ^ 5 * (4 * w - 2 * y) ^ 16) -
        (3 / 17 : ℝ) * (y ^ 5 * (4 * w - 2 * y) ^ 17) -
        (1 / 16 : ℝ) * (y ^ 6 * (4 * w - 2 * y) ^ 16) := by
    let F : ℝ → ℝ := fun x ↦ (x ^ 16 / 16 * (1 - y) ^ 3 - 3 * x ^ 17 / 17 * (1 - y) ^ 2 +
      x ^ 18 / 6 * (1 - y) - x ^ 19 / 19) * y ^ 3
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (4 * w - 2 * y), HasDerivAt F (P (x, y)) x := fun x _ ↦ by
      have h16 := ((hasDerivAt_pow 16 x).div_const 16).mul_const ((1 - y) ^ 3)
      have h17 := (((hasDerivAt_pow 17 x).const_mul 3).div_const 17).mul_const ((1 - y) ^ 2)
      have h18 := ((hasDerivAt_pow 18 x).div_const 6).mul_const (1 - y)
      have h19 := (hasDerivAt_pow 19 x).div_const 19
      refine ((((h16.sub h17).add h18).sub h19).mul_const (y ^ 3)).congr_deriv ?_
      dsimp [P]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp [F]; ring
  simp_rw [hinner_eval]
  repeat first
    | rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    | rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow_mul_sub_two_pow]
  norm_num [Nat.factorial]; ring

private lemma dirichlet_fourMidpoint_hyperplane_null (c : ℝ) :
    dirichletMeasure (fun r : Fin 3 ↦ (fourMidpointParams r : ℝ))
      {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 = c} = 0 := by
  set a : Fin 3 → ℝ := fun r ↦ (fourMidpointParams r : ℝ)
  have ha : ∀ r : Fin 3, 0 < a r := fun r ↦ by fin_cases r <;> norm_num [a, fourMidpointParams]
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {γ | γ 1 + 2 * γ 2 = c}
  have hH_meas : MeasurableSet H := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha 0,
    Measure.map_apply measurable_dirichletChart hH_meas]
  let j₁ : {i : Fin 3 // i ≠ 0} := ⟨1, by decide⟩
  let j₂ : {i : Fin 3 // i ≠ 0} := ⟨2, by decide⟩
  let L : ({i : Fin 3 // i ≠ 0} → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j₁ + (2 : ℝ) • LinearMap.proj j₂
  let v₀ : {i : Fin 3 // i ≠ 0} → ℝ := Pi.single j₁ c
  have h12 : j₁ ≠ j₂ := by decide
  have hv₀ : L v₀ = c := by simp [L, v₀, Pi.single_eq_of_ne h12.symm]
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hv : (Pi.single j₁ (1 : ℝ)) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hv; simp [L, Pi.single_eq_of_ne h12.symm] at hv
  have hpre : dirichletChart (0 : Fin 3) ⁻¹' H =
      (fun x ↦ x + (-v₀)) ⁻¹' (LinearMap.ker L : Set ({i : Fin 3 // i ≠ 0} → ℝ)) := by
    ext x; simp only [H, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_neg, hv₀]
    rw [dirichletChart_apply_of_ne 0 x (by decide : (1 : Fin 3) ≠ 0),
      dirichletChart_apply_of_ne 0 x (by decide : (2 : Fin 3) ≠ 0)]
    change x j₁ + 2 * x j₂ = c ↔ (x j₁ + 2 * x j₂) + -c = 0
    constructor <;> intro h <;> linarith
  have hvol0 : volume (dirichletChart (0 : Fin 3) ⁻¹' H) = 0 := by
    rw [hpre, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top
  exact withDensity_absolutelyContinuous _ _ hvol0

/-- **Closed-form cumulative distribution function** of `Y_4(1 / 2, 1 / 2)` for every `w : ℝ`. -/
theorem cdf_randomDiscreteCopula_four_half_eq (w : ℝ) :
    (simplexUniformMeasure 4).real
        {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} =
      exampleFourCDF w := by
  by_cases hw0 : w < 0
  · have hnull : simplexUniformMeasure 4
        {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} = 0 :=
      measure_mono_null
        (t := {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ∉ Set.Icc 0 1})
        (fun _ hle hmem ↦ by linarith [hmem.1, Set.mem_ofPred_eq.mp hle])
        (ae_iff.mp (ae_randomDiscreteCopula_mem_Icc 4 halfUnitInterval halfUnitInterval))
    rw [exampleFourCDF_of_lt_zero hw0, measureReal_def, hnull, ENNReal.toReal_zero]
  push Not at hw0
  by_cases hw1 : w ≤ 1 / 4
  · exact cdf_four_half_of_mem_Icc_zero_quarter hw0 hw1
  push Not at hw1
  by_cases hw2 : w < 1 / 2
  · set μ₃ := dirichletMeasure (fun r : Fin 3 ↦ (fourMidpointParams r : ℝ))
    have ha : ∀ r : Fin 3, 0 < (fourMidpointParams r : ℝ) := fun r ↦ by
      fin_cases r <;> norm_num [fourMidpointParams]
    let : IsProbabilityMeasure μ₃ := isProbabilityMeasure_dirichletMeasure ha
    let revL := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fin.revPerm : Fin 3 ≃ Fin 3)
    have hrev_map : μ₃.map revL = μ₃ := by
      dsimp [μ₃, revL]; rw [map_reindex_dirichletMeasure (e := Fin.revPerm)]
      congr 1; ext r; fin_cases r <;> rfl
    have hprob_eq (u : ℝ) : (simplexUniformMeasure 4).real
        {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ u} =
        μ₃.real {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * u} := by
      have hmeas : MeasurableSet {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * u} :=
        (isClosed_le (by fun_prop) continuous_const).measurableSet
      have hpre : {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ u} =
          euclideanFiberSum permMidpointIndex ⁻¹'
            {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * u} := by
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
          randomDiscreteCopula_four_half_eq_fiberSum]
        constructor <;> intro h <;> linarith
      rw [measureReal_def, measureReal_def, hpre,
        ← Measure.map_apply (measurable_euclideanFiberSum permMidpointIndex) hmeas,
        map_permMidpointIndex_simplexUniformMeasure]
    have hsymm : μ₃ {γ : EuclideanSpace ℝ (Fin 3) | 4 * w < γ 1 + 2 * γ 2} =
        μ₃ {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * (1 / 2 - w)} := by
      have hopen_meas : MeasurableSet {γ : EuclideanSpace ℝ (Fin 3) | 4 * w < γ 1 + 2 * γ 2} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      nth_rw 1 [← hrev_map]; rw [Measure.map_apply revL.continuous.measurable hopen_meas]
      have hae_set : (revL ⁻¹' {γ : EuclideanSpace ℝ (Fin 3) | 4 * w < γ 1 + 2 * γ 2} : Set _)
          =ᵐ[μ₃] {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 < 4 * (1 / 2 - w)} := by
        filter_upwards [ae_sum_eq_one_dirichletMeasure (a := fun r : Fin 3 ↦
          (fourMidpointParams r : ℝ))] with γ hsum
        rw [Fin.sum_univ_three] at hsum
        have h1 : revL γ 1 = γ 1 := by simp [revL]
        have h2 : revL γ 2 = γ 0 := by simp [revL]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h1, h2]
        constructor <;> intro h <;> linarith
      rw [measure_congr hae_set]
      have hunion : {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * (1 / 2 - w)} =
          {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 < 4 * (1 / 2 - w)} ∪
            {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 = 4 * (1 / 2 - w)} := by
        ext γ; simp [le_iff_lt_or_eq]
      have hnull : μ₃ {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 = 4 * (1 / 2 - w)} = 0 :=
        dirichlet_fourMidpoint_hyperplane_null (4 * (1 / 2 - w))
      rw [hunion]; exact le_antisymm (measure_mono Set.subset_union_left)
        ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
    have hcompl : μ₃.real {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * w} =
        1 - μ₃.real {γ : EuclideanSpace ℝ (Fin 3) | 4 * w < γ 1 + 2 * γ 2} := by
      have hc : {γ : EuclideanSpace ℝ (Fin 3) | 4 * w < γ 1 + 2 * γ 2} =
          {γ : EuclideanSpace ℝ (Fin 3) | γ 1 + 2 * γ 2 ≤ 4 * w}ᶜ := by ext γ; simp
      rw [hc, probReal_compl_eq_one_sub (isClosed_le (by fun_prop) continuous_const).measurableSet]
      ring
    have hu0 : 0 ≤ 1 / 2 - w := by linarith
    have hu1 : 1 / 2 - w ≤ 1 / 4 := by linarith
    rw [hprob_eq w, hcompl, measureReal_def, hsymm, ← measureReal_def, ← hprob_eq (1 / 2 - w),
      cdf_four_half_of_mem_Icc_zero_quarter hu0 hu1,
      exampleFourCDF_of_mem_Icc_zero_quarter hu0 hu1,
      exampleFourCDF_of_mem_Ico_quarter_half hw1.le hw2]; ring
  push Not at hw2
  have hae_le : ∀ᵐ α ∂simplexUniformMeasure 4,
      randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w := by
    filter_upwards [ae_mem_standardSimplex_simplexUniformMeasure 4] with α hα
    rcases mem_standardSimplex_iff.mp hα with ⟨hnonneg, hsum⟩
    rw [halfUnitInterval_def, randomDiscreteCopula_copulaGridPoint]
    have hle_half (π : Equiv.Perm (Fin 4)) : discreteCopulaPerm 4 π 2 2 ≤ 1 / 2 := by
      have h := (discreteCopulaPerm 4 π).le_left 2 2
      rw [coe_copulaGridPoint] at h; exact h.trans (by norm_num)
    calc ∑ π : Equiv.Perm (Fin 4), α π * discreteCopulaPerm 4 π 2 2
        ≤ ∑ π : Equiv.Perm (Fin 4), α π * (1 / 2) :=
          Finset.sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_left (hle_half π) (hnonneg π)
      _ = (∑ π : Equiv.Perm (Fin 4), α π) * (1 / 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 2 := by rw [hsum, one_mul]
      _ ≤ w := hw2
  have hmeas1 : simplexUniformMeasure 4
      {α | randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α ≤ w} = 1 := by
    rw [← measure_univ (μ := simplexUniformMeasure 4)]
    exact measure_congr (ae_eq_univ.mpr hae_le)
  rw [exampleFourCDF_of_half_le hw2, measureReal_def, hmeas1, ENNReal.toReal_one]

/-- `exampleFourCDF` is monotone on all of `ℝ`. -/
theorem monotone_exampleFourCDF : Monotone exampleFourCDF := fun w₁ w₂ hw ↦ by
  rw [← cdf_randomDiscreteCopula_four_half_eq w₁, ← cdf_randomDiscreteCopula_four_half_eq w₂]
  exact measureReal_mono (fun _ hα ↦ le_trans hα hw) (measure_ne_top _ _)

/-! ### 4. Everywhere Differentiability, Nonnegativity, and Density Law -/

private def cdfBranchLower (w : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (4 * w) ^ 20 * (-72352 * w ^ 3 + 62744 * w ^ 2 - 18216 * w + 1771)
private def cdfBranchUpper (w : ℝ) : ℝ :=
  1 - (1 / 16 : ℝ) * (2 - 4 * w) ^ 20 * (72352 * w ^ 3 - 45784 * w ^ 2 + 9736 * w - 695)
private def densityBranchLower (w : ℝ) : ℝ :=
  23 * (4 * w) ^ 19 * (-18088 * w ^ 3 + 15004 * w ^ 2 - 4158 * w + 385)
private def densityBranchUpper (w : ℝ) : ℝ :=
  23 * (2 - 4 * w) ^ 19 * (18088 * w ^ 3 - 12128 * w ^ 2 + 2720 * w - 204)

private lemma cdf_eq_zero_of_le_zero {w : ℝ} (hw : w ≤ 0) : exampleFourCDF w = 0 := by
  rcases lt_or_eq_of_le hw with hlt | rfl
  · exact exampleFourCDF_of_lt_zero hlt
  · rw [exampleFourCDF_of_mem_Ico_zero_quarter le_rfl (by norm_num)]; norm_num
private lemma cdf_eq_upper_of_mem_Icc {w : ℝ} (hw1 : 1 / 4 ≤ w) (hw2 : w ≤ 1 / 2) :
    exampleFourCDF w = cdfBranchUpper w := by
  rcases lt_or_eq_of_le hw2 with hlt | rfl
  · exact exampleFourCDF_of_mem_Ico_quarter_half hw1 hlt
  · rw [exampleFourCDF_of_half_le le_rfl]; norm_num [cdfBranchUpper]
private lemma density_eq_zero_of_le_zero {w : ℝ} (hw : w ≤ 0) : exampleFourDensity w = 0 := by
  rcases lt_or_eq_of_le hw with hlt | rfl
  · exact exampleFourDensity_of_lt_zero hlt
  · rw [exampleFourDensity_of_mem_Ico_zero_quarter le_rfl (by norm_num)]; norm_num
private lemma density_eq_lower_of_mem_Icc {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    exampleFourDensity w = densityBranchLower w := by
  rcases lt_or_eq_of_le hw1 with hlt | rfl
  · exact exampleFourDensity_of_mem_Ico_zero_quarter hw0 hlt
  · rw [exampleFourDensity_of_mem_Ico_quarter_half le_rfl (by norm_num)]
    norm_num [densityBranchLower]
private lemma density_eq_upper_of_mem_Icc {w : ℝ} (hw1 : 1 / 4 ≤ w) (hw2 : w ≤ 1 / 2) :
    exampleFourDensity w = densityBranchUpper w := by
  rcases lt_or_eq_of_le hw2 with hlt | rfl
  · exact exampleFourDensity_of_mem_Ico_quarter_half hw1 hlt
  · rw [exampleFourDensity_of_half_le le_rfl]; norm_num [densityBranchUpper]

private lemma hasDerivAt_cdfBranchLower (w : ℝ) :
    HasDerivAt cdfBranchLower (densityBranchLower w) w := by
  have h1 := (((hasDerivAt_id w).const_mul 4).pow 20).const_mul (1 / 16 : ℝ)
  have h2 := ((((hasDerivAt_pow 3 w).const_mul (-72352)).add
    ((hasDerivAt_pow 2 w).const_mul 62744)).sub
    ((hasDerivAt_id w).const_mul 18216)).add (hasDerivAt_const w 1771)
  refine (h1.mul h2).congr_deriv ?_; dsimp [densityBranchLower]; ring
private lemma hasDerivAt_cdfBranchUpper (w : ℝ) :
    HasDerivAt cdfBranchUpper (densityBranchUpper w) w := by
  have hlin := (hasDerivAt_const w (2 : ℝ)).sub ((hasDerivAt_id w).const_mul 4)
  have h1 := (hlin.pow 20).const_mul (1 / 16 : ℝ)
  have h2 := ((((hasDerivAt_pow 3 w).const_mul 72352).sub
    ((hasDerivAt_pow 2 w).const_mul 45784)).add
    ((hasDerivAt_id w).const_mul 9736)).sub (hasDerivAt_const w 695)
  refine ((hasDerivAt_const w (1 : ℝ)).sub (h1.mul h2)).congr_deriv ?_
  dsimp [densityBranchUpper]; ring

private lemma hasDerivAt_knot {f g₁ g₂ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hg₁ : HasDerivAt g₁ d b) (hg₂ : HasDerivAt g₂ d b)
    (h1 : ∀ x ∈ Set.Icc a b, f x = g₁ x) (h2 : ∀ x ∈ Set.Icc b c, f x = g₂ x) :
    HasDerivAt f d b := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := b)]
  refine HasDerivWithinAt.union
    (hg₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (h1 b ⟨hab.le, le_rfl⟩))
    (hg₂.hasDerivWithinAt.congr_of_eventuallyEq ?_ (h2 b ⟨le_rfl, hbc.le⟩))
  · filter_upwards [Ioc_mem_nhdsLE hab] with _ hx using h1 _ ⟨hx.1.le, hx.2⟩
  · filter_upwards [Ico_mem_nhdsGE hbc] with _ hx using h2 _ ⟨hx.1, hx.2.le⟩

/-- `exampleFourCDF` is **everywhere differentiable on `ℝ`** with derivative
`exampleFourDensity w` (including at the knots `w = 0`, `w = 1 / 4`, and `w = 1 / 2`). -/
theorem hasDerivAt_exampleFourCDF (w : ℝ) :
    HasDerivAt exampleFourCDF (exampleFourDensity w) w := by
  rcases lt_trichotomy w 0 with hw0 | rfl | hw0
  · rw [exampleFourDensity_of_lt_zero hw0]
    refine (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hw0] with _ hx using exampleFourCDF_of_lt_zero hx
  · rw [density_eq_zero_of_le_zero le_rfl]
    exact hasDerivAt_knot (a := -1) (b := 0) (c := 1 / 4) (by norm_num) (by norm_num)
      (hasDerivAt_const 0 (0 : ℝ))
      ((hasDerivAt_cdfBranchLower 0).congr_deriv (by norm_num [densityBranchLower]))
      (fun _ hx ↦ cdf_eq_zero_of_le_zero hx.2)
      (fun _ hx ↦ exampleFourCDF_of_mem_Icc_zero_quarter hx.1 hx.2)
  · rcases lt_trichotomy w (1 / 4) with hw1 | rfl | hw1
    · rw [exampleFourDensity_of_mem_Ico_zero_quarter hw0.le hw1]
      refine (hasDerivAt_cdfBranchLower w).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw0 hw1] with _ hx
      exact exampleFourCDF_of_mem_Ico_zero_quarter hx.1.le hx.2
    · rw [density_eq_lower_of_mem_Icc (by norm_num) le_rfl]
      exact hasDerivAt_knot (a := 0) (b := 1 / 4) (c := 1 / 2) (by norm_num) (by norm_num)
        (hasDerivAt_cdfBranchLower (1 / 4))
        ((hasDerivAt_cdfBranchUpper (1 / 4)).congr_deriv
          (by norm_num [densityBranchUpper, densityBranchLower]))
        (fun _ hx ↦ exampleFourCDF_of_mem_Icc_zero_quarter hx.1 hx.2)
        (fun _ hx ↦ cdf_eq_upper_of_mem_Icc hx.1 hx.2)
    · rcases lt_trichotomy w (1 / 2) with hw2 | rfl | hw2
      · rw [exampleFourDensity_of_mem_Ico_quarter_half hw1.le hw2]
        refine (hasDerivAt_cdfBranchUpper w).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hw1 hw2] with _ hx
        exact exampleFourCDF_of_mem_Ico_quarter_half hx.1.le hx.2
      · rw [exampleFourDensity_of_half_le le_rfl]
        exact hasDerivAt_knot (a := 1 / 4) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)
          ((hasDerivAt_cdfBranchUpper (1 / 2)).congr_deriv (by norm_num [densityBranchUpper]))
          (hasDerivAt_const (1 / 2) (1 : ℝ))
          (fun _ hx ↦ cdf_eq_upper_of_mem_Icc hx.1 hx.2)
          (fun _ hx ↦ exampleFourCDF_of_half_le hx.1)
      · rw [exampleFourDensity_of_half_le hw2.le]
        refine (hasDerivAt_const w (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hw2] with _ hx using exampleFourCDF_of_half_le hx.le

/-- Pointwise derivative `deriv exampleFourCDF w = exampleFourDensity w` for all `w : ℝ`. -/
@[simp] theorem deriv_exampleFourCDF (w : ℝ) :
    deriv exampleFourCDF w = exampleFourDensity w := (hasDerivAt_exampleFourCDF w).deriv
/-- `exampleFourCDF` is continuous on `ℝ`. -/
theorem continuous_exampleFourCDF : Continuous exampleFourCDF :=
  Differentiable.continuous fun w ↦ (hasDerivAt_exampleFourCDF w).differentiableAt
/-- `exampleFourDensity` is nonnegative everywhere on `ℝ`. -/
theorem exampleFourDensity_nonneg (w : ℝ) : 0 ≤ exampleFourDensity w := by
  rw [← deriv_exampleFourCDF]; exact monotone_exampleFourCDF.deriv_nonneg

private lemma continuousAt_knot {f g₁ g₂ : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h1 : ∀ x ∈ Set.Icc a b, f x = g₁ x) (h2 : ∀ x ∈ Set.Icc b c, f x = g₂ x) :
    ContinuousAt f b := by
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := b)]
  refine ContinuousWithinAt.union
    (hg₁.continuousWithinAt.congr_of_eventuallyEq ?_ (h1 b ⟨hab.le, le_rfl⟩))
    (hg₂.continuousWithinAt.congr_of_eventuallyEq ?_ (h2 b ⟨le_rfl, hbc.le⟩))
  · filter_upwards [Ioc_mem_nhdsLE hab] with _ hx using h1 _ ⟨hx.1.le, hx.2⟩
  · filter_upwards [Ico_mem_nhdsGE hbc] with _ hx using h2 _ ⟨hx.1, hx.2.le⟩

/-- `exampleFourDensity` is continuous everywhere on `ℝ`. -/
theorem continuous_exampleFourDensity : Continuous exampleFourDensity := by
  have hcl : Continuous densityBranchLower := by unfold densityBranchLower; fun_prop
  have hcu : Continuous densityBranchUpper := by unfold densityBranchUpper; fun_prop
  have hc0 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  rw [continuous_iff_continuousAt]; intro w
  rcases lt_trichotomy w 0 with hw0 | rfl | hw0
  · refine hc0.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hw0] with _ hx using exampleFourDensity_of_lt_zero hx
  · exact continuousAt_knot (a := -1) (b := 0) (c := 1 / 4) (by norm_num) (by norm_num) hc0 hcl
      (fun _ hx ↦ density_eq_zero_of_le_zero hx.2)
      (fun _ hx ↦ density_eq_lower_of_mem_Icc hx.1 hx.2)
  · rcases lt_trichotomy w (1 / 4) with hw1 | rfl | hw1
    · refine hcl.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw0 hw1] with _ hx
      exact exampleFourDensity_of_mem_Ico_zero_quarter hx.1.le hx.2
    · exact continuousAt_knot (a := 0) (b := 1 / 4) (c := 1 / 2) (by norm_num) (by norm_num)
        hcl hcu (fun _ hx ↦ density_eq_lower_of_mem_Icc hx.1 hx.2)
        (fun _ hx ↦ density_eq_upper_of_mem_Icc hx.1 hx.2)
    · rcases lt_trichotomy w (1 / 2) with hw2 | rfl | hw2
      · refine hcu.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hw1 hw2] with _ hx using
          exampleFourDensity_of_mem_Ico_quarter_half hx.1.le hx.2
      · exact continuousAt_knot (a := 1 / 4) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)
          hcu hc0 (fun _ hx ↦ density_eq_upper_of_mem_Icc hx.1 hx.2)
          (fun _ hx ↦ exampleFourDensity_of_half_le hx.1)
      · refine hc0.continuousAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hw2] with _ hx using exampleFourDensity_of_half_le hx.le
/-- `exampleFourDensity` is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_exampleFourDensity : Integrable exampleFourDensity volume := by
  refine continuous_exampleFourDensity.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))
      fun x hx ↦ ?_)
  rw [Function.mem_support] at hx; by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt <;>
    [exact hx (exampleFourDensity_of_lt_zero hlt); exact hx (exampleFourDensity_of_half_le hgt.le)]
/-- Cumulative Lebesgue integral `∫ x in Set.Iic w, exampleFourDensity x = exampleFourCDF w`. -/
theorem setIntegral_Iic_exampleFourDensity (w : ℝ) :
    ∫ x in Set.Iic w, exampleFourDensity x = exampleFourCDF w := by
  rcases le_or_gt w 0 with hw0 | hw0
  · rw [setIntegral_congr_fun measurableSet_Iic
        (fun _ hx ↦ density_eq_zero_of_le_zero (hx.trans hw0)),
      integral_zero, cdf_eq_zero_of_le_zero hw0]
  · rw [← Set.Iic_union_Ioc_eq_Iic hw0.le,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_exampleFourDensity.integrableOn integrable_exampleFourDensity.integrableOn,
      setIntegral_congr_fun measurableSet_Iic (fun _ hx ↦ density_eq_zero_of_le_zero hx),
      integral_zero, zero_add, ← intervalIntegral.integral_of_le hw0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_exampleFourCDF x)
        (continuous_exampleFourDensity.intervalIntegrable 0 w),
      cdf_eq_zero_of_le_zero le_rfl, sub_zero]
/-- **Law density of `Y_4(1 / 2, 1 / 2)`**: the pushforward of `simplexUniformMeasure 4` under
`randomDiscreteCopula 4 halfUnitInterval halfUnitInterval` equals Lebesgue measure weighted by
`exampleFourDensity`. -/
theorem map_randomDiscreteCopula_four_half_eq_withDensity :
    (simplexUniformMeasure 4).map (randomDiscreteCopula 4 halfUnitInterval halfUnitInterval) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (exampleFourDensity w)) := by
  set Y := randomDiscreteCopula 4 halfUnitInterval halfUnitInterval
  have hY_meas : Measurable Y := by
    rw [show Y = _ from randomDiscreteCopula_def 4 halfUnitInterval halfUnitInterval]; fun_prop
  let : IsProbabilityMeasure ((simplexUniformMeasure 4).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  let : IsFiniteMeasure (volume.withDensity (fun w ↦ ENNReal.ofReal (exampleFourDensity w))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal integrable_exampleFourDensity
            (Filter.Eventually.of_forall exampleFourDensity_nonneg)]
        exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun w ↦ ?_
  rw [Measure.map_apply hY_meas measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal integrable_exampleFourDensity.integrableOn
      (Filter.Eventually.of_forall exampleFourDensity_nonneg),
    setIntegral_Iic_exampleFourDensity w, ← cdf_randomDiscreteCopula_four_half_eq w,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl

/-! ### 5. Exact Midpoint Moments and Variance Comparison -/

/-- **Expected value of `Y_4(1 / 2, 1 / 2)`**: `\mathbb{E}[Y_4(1 / 2, 1 / 2)] = 1 / 4`. -/
theorem expected_randomDiscreteCopula_four_half :
    ∫ α, randomDiscreteCopula 4 halfUnitInterval halfUnitInterval α
        ∂simplexUniformMeasure 4 = 1 / 4 := by
  have hperm := expected_randomPermCopula
    halfUnitInterval_mem_discreteGrid halfUnitInterval_mem_discreteGrid
  rw [integral_permCopulaMeasure] at hperm
  simp only [randomPermCopula_apply, coe_halfUnitInterval] at hperm
  rw [randomDiscreteCopula_def, expected_sum_simplexUniformMeasure, one_div, hperm]; norm_num
/-- **Variance of `X_4(1 / 2, 1 / 2)`** under the uniform permutation-copula law:
`\mathbb{V}[X_4(1 / 2, 1 / 2)] = 1 / 48`. -/
theorem variance_randomPermCopula_four_half :
    variance (randomPermCopula 4 halfUnitInterval halfUnitInterval)
        (permCopulaMeasure 4) = 1 / 48 := by
  rw [variance_randomPermCopula (by decide)
    halfUnitInterval_mem_discreteGrid halfUnitInterval_mem_discreteGrid, coe_halfUnitInterval]
  norm_num
/-- **Variance of `Y_4(1 / 2, 1 / 2)`** under the uniform simplex law:
`\mathbb{V}[Y_4(1 / 2, 1 / 2)] = (4! + 1)⁻¹ \mathbb{V}[X_4(1 / 2, 1 / 2)] = 1 / 1200`. -/
theorem variance_randomDiscreteCopula_four_half :
    variance (randomDiscreteCopula 4 halfUnitInterval halfUnitInterval)
        (simplexUniformMeasure 4) = 1 / 1200 := by
  have h1 := expected_randomPermCopula_copulaGridPoint (k := 4) 2 2
  have h2 := secondMoment_randomPermCopula (k := 4) (by decide) 2 2
  rw [integral_permCopulaMeasure] at h1 h2
  simp only [randomPermCopula_copulaGridPoint, coe_copulaGridPoint] at h1 h2
  rw [halfUnitInterval_def, randomDiscreteCopula_def, variance_sum_simplexUniformMeasure]
  simp only [DiscreteCopula.evalMesh_copulaGridPoint, one_div]
  rw [h1, h2]; norm_num [Nat.factorial]
/-- Distinguishes `\mathbb{V}[Y_4(1 / 2, 1 / 2)] = 1 / 1200` from
`\mathbb{V}[X_4(1 / 2, 1 / 2)] = 1 / 48`. -/
theorem variance_randomDiscreteCopula_four_half_ne_one_div_48 :
    variance (randomDiscreteCopula 4 halfUnitInterval halfUnitInterval)
        (simplexUniformMeasure 4) ≠ 1 / 48 := by
  rw [variance_randomDiscreteCopula_four_half]; norm_num

end Papers.arxiv_2603_13953
