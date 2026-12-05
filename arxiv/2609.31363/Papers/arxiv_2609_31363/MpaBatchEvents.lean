module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2609_31363.MpaAnalyticSets

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Basic

/-!
# Positive-Density Data Assumption and MPA Batch Events

Formalization of the first half of Appendix C.2 (`sec:mpa_global_optimality`) of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, `PaperLib`, `DroFoundations`,
and `MpaAnalyticSets` under standard Lean axioms.

## Main declarations and source correspondence

- `\label{ass:data_distribution}`: `HasPositiveDensity`, `hasPositiveDensity_def`,
  `hasPositiveDensity_iff`, `HasPositiveDensity.absolutelyContinuous`,
  `HasPositiveDensity.measure_ball_pos`, `HasPositiveDensity.measure_singleton_eq_zero`.
- `\label{lem:optimal_adversary_bounded_second_moment}`: `secondMomentBound`,
  `secondMomentBound_pos`, `norm_sq_le_of_mem_adversarialMaximizers`,
  `optimal_adversary_bounded_second_moment`.
- `\label{def:bulk_radius}`, `\label{eq:batch-partition}`: `bulkInnerRadius`, `bulkOuterRadius`,
  `outliersSet`, `uncoveredInliersSet`, `coveredInliersSet`, partition and measurability lemmas.
- `\label{lem:outlier_fraction}`: `bennettRate_ge_div_three`, `outlier_fraction_le`.
- `\label{lem:positive_covering_mass}`: `coveringMass`, `continuous_measureReal_closedBall`,
  `coveringMass_pos`.
- `\label{lem:uncovered_inlier_fraction}`: `prob_mem_uncoveredInliersSet_le`,
  `uncovered_inlier_fraction_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal

namespace Papers.arxiv_2609_31363

/-! ### 1. Positive-Density Data Assumption -/

section PositiveDensity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Positive-density finite-second-moment assumption:
`P₀` is a probability measure with finite second moment admitting an everywhere positive
measurable density with respect to a reference measure `ref`. -/
def HasPositiveDensity (P₀ ref : Measure E) : Prop :=
  IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
    ∃ ρ : E → ℝ≥0∞, Measurable ρ ∧ (∀ z, 0 < ρ z) ∧ P₀ = ref.withDensity ρ

/-- Definitional unfolding of `HasPositiveDensity`. -/
theorem hasPositiveDensity_def (P₀ ref : Measure E) :
    HasPositiveDensity P₀ ref =
      (IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
        ∃ ρ : E → ℝ≥0∞, Measurable ρ ∧ (∀ z, 0 < ρ z) ∧ P₀ = ref.withDensity ρ) := rfl

/-- Characterization of `HasPositiveDensity`. -/
@[simp, grind =]
theorem hasPositiveDensity_iff {P₀ ref : Measure E} :
    HasPositiveDensity P₀ ref ↔
      IsProbabilityMeasure P₀ ∧ MemLp id 2 P₀ ∧
        ∃ ρ : E → ℝ≥0∞, Measurable ρ ∧ (∀ z, 0 < ρ z) ∧ P₀ = ref.withDensity ρ :=
  Iff.rfl

theorem HasPositiveDensity.isProbabilityMeasure {P₀ ref : Measure E}
    (h : HasPositiveDensity P₀ ref) : IsProbabilityMeasure P₀ := h.1

theorem HasPositiveDensity.memLp_id {P₀ ref : Measure E}
    (h : HasPositiveDensity P₀ ref) : MemLp id 2 P₀ := h.2.1

theorem HasPositiveDensity.absolutelyContinuous {P₀ ref : Measure E}
    (h : HasPositiveDensity P₀ ref) : P₀ ≪ ref := by
  rcases h.2.2 with ⟨ρ, _, _, rfl⟩
  exact withDensity_absolutelyContinuous ref ρ

theorem HasPositiveDensity.measure_ball_pos {P₀ ref : Measure E} [ref.IsOpenPosMeasure]
    (h : HasPositiveDensity P₀ ref) (z : E) {r : ℝ} (hr : 0 < r) :
    0 < P₀ (Metric.ball z r) := by
  rcases h.2.2 with ⟨ρ, hρ_meas, hρ_pos, hP₀⟩
  rw [hP₀]
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [withDensity_apply_eq_zero' hρ_meas.aemeasurable] at h0
  have hne : ({x : E | ρ x ≠ 0} ∩ Metric.ball z r) = Metric.ball z r := by
    ext x
    simp [(hρ_pos x).ne']
  rw [hne] at h0
  exact (Metric.isOpen_ball.measure_pos ref ⟨z, Metric.mem_ball_self hr⟩).ne' h0

theorem HasPositiveDensity.measure_closedBall_pos {P₀ ref : Measure E} [ref.IsOpenPosMeasure]
    (h : HasPositiveDensity P₀ ref) (z : E) {r : ℝ} (hr : 0 < r) :
    0 < P₀ (Metric.closedBall z r) :=
  (h.measure_ball_pos z hr).trans_le (measure_mono Metric.ball_subset_closedBall)

theorem HasPositiveDensity.measure_singleton_eq_zero [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] {P₀ ref : Measure E}
    [ref.IsAddHaarMeasure] (h : HasPositiveDensity P₀ ref) (z : E) : P₀ {z} = 0 := by
  have href : ref {z} = 0 := by
    rw [← Metric.sphere_zero]
    exact Measure.addHaar_sphere ref z 0
  exact h.absolutelyContinuous href

end PositiveDensity

/-! ### 2. Optimal Adversary Second-Moment Bound -/

section SecondMomentBound

variable {E : Type*} [NormedAddCommGroup E]

/-- Second-moment upper bound `M^2 = 2 * E_{P₀}[‖Z‖^2] + L_z^2 / (2 * lam^2)`. -/
def secondMomentBound [MeasurableSpace E] (P₀ : Measure E) (L_z : ℝ≥0) (lam : ℝ) : ℝ :=
  2 * (∫ z, ‖z‖ ^ 2 ∂P₀) + (L_z : ℝ) ^ 2 / (2 * lam ^ 2)

/-- Definitional unfolding of `secondMomentBound`. -/
theorem secondMomentBound_def [MeasurableSpace E] (P₀ : Measure E) (L_z : ℝ≥0) (lam : ℝ) :
    secondMomentBound P₀ L_z lam =
      2 * (∫ z, ‖z‖ ^ 2 ∂P₀) + (L_z : ℝ) ^ 2 / (2 * lam ^ 2) := rfl

/-- Positivity of `secondMomentBound` when `0 < L_z` and `0 < lam`. -/
theorem secondMomentBound_pos [MeasurableSpace E] (P₀ : Measure E) {L_z : ℝ≥0}
    (hL_pos : 0 < (L_z : ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    0 < secondMomentBound P₀ L_z lam := by
  have h1 : 0 ≤ 2 * (∫ z, ‖z‖ ^ 2 ∂P₀) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : 0 < (L_z : ℝ) ^ 2 / (2 * lam ^ 2) := div_pos (sq_pos_of_pos hL_pos) (by positivity)
  dsimp [secondMomentBound]
  linarith

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise quadratic bound `‖zstar‖^2 ≤ 2 * ‖zhat‖^2 + L_z^2 / (2 * lam^2)` for any global
maximizer `zstar ∈ adversarialMaximizers f_loss lam zhat`. -/
theorem norm_sq_le_of_mem_adversarialMaximizers {f_loss : E → ℝ} {L_z : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_diff : Differentiable ℝ f_loss)
    {lam : ℝ} (hlam : 0 < lam) {zhat zstar : E}
    (hzstar : zstar ∈ adversarialMaximizers f_loss lam zhat) :
    ‖zstar‖ ^ 2 ≤ 2 * ‖zhat‖ ^ 2 + (L_z : ℝ) ^ 2 / (2 * lam ^ 2) := by
  have hmax : IsLocalMax (perSampleObj f_loss lam zhat) zstar :=
    Eventually.of_forall fun w ↦ mem_adversarialMaximizers_iff.1 hzstar w
  have hf0 : fderiv ℝ (perSampleObj f_loss lam zhat) zstar = 0 := hmax.fderiv_eq_zero
  have hstat : zstar ∈ stationarySet f_loss lam zhat := by
    rw [mem_stationarySet_iff, gradient, hf0, map_zero]
  have hball := stationarySet_subset_closedBall hf_lip hf_diff hlam zhat hstat
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  have hnorm : ‖zstar‖ ≤ ‖zhat‖ + (L_z : ℝ) / (2 * lam) := by
    calc ‖zstar‖ = ‖zhat + (zstar - zhat)‖ := by abel_nf
      _ ≤ ‖zhat‖ + ‖zstar - zhat‖ := norm_add_le _ _
      _ ≤ ‖zhat‖ + (L_z : ℝ) / (2 * lam) := add_le_add le_rfl hball
  have hsq : ‖zstar‖ ^ 2 ≤ (‖zhat‖ + (L_z : ℝ) / (2 * lam)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg zstar, norm_nonneg zhat,
      show 0 ≤ (L_z : ℝ) / (2 * lam) by positivity]) hnorm
  have hquad : (‖zhat‖ + (L_z : ℝ) / (2 * lam)) ^ 2 ≤
      2 * ‖zhat‖ ^ 2 + (L_z : ℝ) ^ 2 / (2 * lam ^ 2) := by
    have hnonneg : 0 ≤ (‖zhat‖ - (L_z : ℝ) / (2 * lam)) ^ 2 := sq_nonneg _
    have hid : 2 * ((L_z : ℝ) / (2 * lam)) ^ 2 = (L_z : ℝ) ^ 2 / (2 * lam ^ 2) := by
      field_simp [hlam.ne']
    linarith
  exact hsq.trans hquad

/-- Lemma: any measurable optimal
adversarial selector `Tstar` satisfies `E_{P₀}[‖Tstar Z‖^2] ≤ M^2`. -/
theorem optimal_adversary_bounded_second_moment [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {f_loss : E → ℝ} {L_z : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_diff : Differentiable ℝ f_loss) {lam : ℝ} (hlam : 0 < lam)
    {P₀ : Measure E} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {Tstar : E → E} (hT_meas : AEMeasurable Tstar P₀)
    (hT_opt : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) :
    ∫ z, ‖Tstar z‖ ^ 2 ∂P₀ ≤ secondMomentBound P₀ L_z lam := by
  have hT_lp : MemLp Tstar 2 P₀ :=
    memLp_of_forall_mem_adversarialMaximizers hf_lip hlam hP₀ hT_meas hT_opt
  have hint_T : Integrable (fun z ↦ ‖Tstar z‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hT_lp.aestronglyMeasurable).1 hT_lp
  have hint_id : Integrable (fun z : E ↦ ‖z‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hP₀
  have hbound : Integrable (fun z : E ↦ 2 * ‖z‖ ^ 2 + (L_z : ℝ) ^ 2 / (2 * lam ^ 2)) P₀ :=
    (hint_id.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hint_T hbound fun z ↦
    norm_sq_le_of_mem_adversarialMaximizers hf_lip hf_diff hlam (hT_opt z)
  have hadd := integral_add (hint_id.const_mul 2)
    (integrable_const ((L_z : ℝ) ^ 2 / (2 * lam ^ 2)))
  change ∫ z, ‖Tstar z‖ ^ 2 ∂P₀ ≤
      ∫ z, (2 * ‖z‖ ^ 2 + (L_z : ℝ) ^ 2 / (2 * lam ^ 2)) ∂P₀ at hmono
  change ∫ z, (2 * ‖z‖ ^ 2 + (L_z : ℝ) ^ 2 / (2 * lam ^ 2)) ∂P₀ =
      (∫ z, 2 * ‖z‖ ^ 2 ∂P₀) + ∫ _ : E, (L_z : ℝ) ^ 2 / (2 * lam ^ 2) ∂P₀ at hadd
  rw [hadd, integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hmono
  exact hmono

end SecondMomentBound

/-! ### 3. Bulk Radii and Batch Partition -/

section BatchPartition

variable {B : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Bulk inner radius `r_ε = sqrt(ε / (L_zz + 2 * lam))`. -/
def bulkInnerRadius (L_zz : ℝ≥0) (lam ε : ℝ) : ℝ :=
  Real.sqrt (ε / ((L_zz : ℝ) + 2 * lam))

/-- Definitional unfolding of `bulkInnerRadius`. -/
theorem bulkInnerRadius_def (L_zz : ℝ≥0) (lam ε : ℝ) :
    bulkInnerRadius L_zz lam ε = Real.sqrt (ε / ((L_zz : ℝ) + 2 * lam)) := rfl

/-- Positivity of `bulkInnerRadius`. -/
theorem bulkInnerRadius_pos (L_zz : ℝ≥0) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    0 < bulkInnerRadius L_zz lam ε :=
  Real.sqrt_pos.2 (div_pos hε (by positivity))

/-- Squared identity `(bulkInnerRadius L_zz lam ε)^2 = ε / (L_zz + 2 * lam)`. -/
theorem sq_bulkInnerRadius (L_zz : ℝ≥0) {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 ≤ ε) :
    bulkInnerRadius L_zz lam ε ^ 2 = ε / ((L_zz : ℝ) + 2 * lam) :=
  Real.sq_sqrt (div_nonneg hε (by positivity))

/-- Bulk outer radius `R_ε = 2 * L_z * M / sqrt(2 * lam * ε)`. -/
def bulkOuterRadius [MeasurableSpace E] (P₀ : Measure E) (L_z : ℝ≥0) (lam ε : ℝ) : ℝ :=
  (2 * (L_z : ℝ) * Real.sqrt (secondMomentBound P₀ L_z lam)) / Real.sqrt (2 * lam * ε)

/-- Definitional unfolding of `bulkOuterRadius`. -/
theorem bulkOuterRadius_def [MeasurableSpace E] (P₀ : Measure E) (L_z : ℝ≥0) (lam ε : ℝ) :
    bulkOuterRadius P₀ L_z lam ε =
      (2 * (L_z : ℝ) * Real.sqrt (secondMomentBound P₀ L_z lam)) / Real.sqrt (2 * lam * ε) :=
  rfl

/-- Positivity of `bulkOuterRadius` when `0 < L_z`, `0 < lam`, and `0 < ε`. -/
theorem bulkOuterRadius_pos [MeasurableSpace E] (P₀ : Measure E) {L_z : ℝ≥0}
    (hL_pos : 0 < (L_z : ℝ)) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    0 < bulkOuterRadius P₀ L_z lam ε := by
  have hM := Real.sqrt_pos.2 (secondMomentBound_pos P₀ hL_pos hlam)
  have hden := Real.sqrt_pos.2 (by positivity : 0 < 2 * lam * ε)
  exact div_pos (by positivity) hden

/-- Exact ratio `M^2 / R_ε^2 = lam * ε / (2 * L_z^2)`. -/
theorem secondMomentBound_div_sq_bulkOuterRadius [MeasurableSpace E] (P₀ : Measure E)
    {L_z : ℝ≥0} (hL_pos : 0 < (L_z : ℝ)) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    secondMomentBound P₀ L_z lam / (bulkOuterRadius P₀ L_z lam ε) ^ 2 =
      lam * ε / (2 * (L_z : ℝ) ^ 2) := by
  have hM_pos := secondMomentBound_pos P₀ hL_pos hlam
  have hden_pos : 0 < 2 * lam * ε := by positivity
  rw [bulkOuterRadius_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hM_pos.le,
    Real.sq_sqrt hden_pos.le]
  field_simp [hM_pos.ne', hL_pos.ne', hlam.ne', hε.ne']

/-- Outlier index set `O_ε = { i : Fin B | R_ε < ‖Tstar (Z i)‖ }`. -/
def outliersSet (Tstar : E → E) (R_ε : ℝ) (Z : Fin B → E) : Finset (Fin B) :=
  @Finset.filter (Fin B) (fun i ↦ R_ε < ‖Tstar (Z i)‖) (Classical.decPred _) Finset.univ

/-- Membership characterization of `outliersSet`. -/
@[simp, grind =]
theorem mem_outliersSet_iff {Tstar : E → E} {R_ε : ℝ} {Z : Fin B → E} {i : Fin B} :
    i ∈ outliersSet Tstar R_ε Z ↔ R_ε < ‖Tstar (Z i)‖ := by
  simp [outliersSet]

/-- Uncovered inlier index set `U_ε`. -/
def uncoveredInliersSet (Tstar : E → E) (r_ε R_ε : ℝ) (Z : Fin B → E) : Finset (Fin B) :=
  @Finset.filter (Fin B)
    (fun i ↦ ‖Tstar (Z i)‖ ≤ R_ε ∧ ∀ j : Fin B, j ≠ i → r_ε < ‖Z j - Tstar (Z i)‖)
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `uncoveredInliersSet`. -/
@[simp, grind =]
theorem mem_uncoveredInliersSet_iff {Tstar : E → E} {r_ε R_ε : ℝ} {Z : Fin B → E} {i : Fin B} :
    i ∈ uncoveredInliersSet Tstar r_ε R_ε Z ↔
      ‖Tstar (Z i)‖ ≤ R_ε ∧ ∀ j : Fin B, j ≠ i → r_ε < ‖Z j - Tstar (Z i)‖ := by
  simp [uncoveredInliersSet]

/-- Covered inlier index set `C_ε`. -/
def coveredInliersSet (Tstar : E → E) (r_ε R_ε : ℝ) (Z : Fin B → E) : Finset (Fin B) :=
  @Finset.filter (Fin B)
    (fun i ↦ ‖Tstar (Z i)‖ ≤ R_ε ∧ ∃ j : Fin B, j ≠ i ∧ ‖Z j - Tstar (Z i)‖ ≤ r_ε)
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `coveredInliersSet`. -/
@[simp, grind =]
theorem mem_coveredInliersSet_iff {Tstar : E → E} {r_ε R_ε : ℝ} {Z : Fin B → E} {i : Fin B} :
    i ∈ coveredInliersSet Tstar r_ε R_ε Z ↔
      ‖Tstar (Z i)‖ ≤ R_ε ∧ ∃ j : Fin B, j ≠ i ∧ ‖Z j - Tstar (Z i)‖ ≤ r_ε := by
  simp [coveredInliersSet]

theorem disjoint_outliersSet_uncoveredInliersSet (Tstar : E → E) (r_ε R_ε : ℝ) (Z : Fin B → E) :
    Disjoint (outliersSet Tstar R_ε Z) (uncoveredInliersSet Tstar r_ε R_ε Z) :=
  Finset.disjoint_left.2 fun _ hiO hiU ↦
    not_le_of_gt (mem_outliersSet_iff.1 hiO) (mem_uncoveredInliersSet_iff.1 hiU).1

theorem disjoint_outliersSet_coveredInliersSet (Tstar : E → E) (r_ε R_ε : ℝ) (Z : Fin B → E) :
    Disjoint (outliersSet Tstar R_ε Z) (coveredInliersSet Tstar r_ε R_ε Z) :=
  Finset.disjoint_left.2 fun _ hiO hiC ↦
    not_le_of_gt (mem_outliersSet_iff.1 hiO) (mem_coveredInliersSet_iff.1 hiC).1

theorem disjoint_uncoveredInliersSet_coveredInliersSet (Tstar : E → E) (r_ε R_ε : ℝ)
    (Z : Fin B → E) :
    Disjoint (uncoveredInliersSet Tstar r_ε R_ε Z) (coveredInliersSet Tstar r_ε R_ε Z) := by
  refine Finset.disjoint_left.2 fun i hiU hiC ↦ ?_
  obtain ⟨_, hj_gt⟩ := mem_uncoveredInliersSet_iff.1 hiU
  obtain ⟨_, j, hj_ne, hj_le⟩ := mem_coveredInliersSet_iff.1 hiC
  exact not_le_of_gt (hj_gt j hj_ne) hj_le

theorem outliersSet_union_uncovered_union_covered (Tstar : E → E) (r_ε R_ε : ℝ)
    (Z : Fin B → E) :
    outliersSet Tstar R_ε Z ∪ uncoveredInliersSet Tstar r_ε R_ε Z ∪
      coveredInliersSet Tstar r_ε R_ε Z = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_outliersSet_iff, mem_uncoveredInliersSet_iff,
    mem_coveredInliersSet_iff, Finset.mem_univ, iff_true]
  by_cases hO : R_ε < ‖Tstar (Z i)‖
  · exact Or.inl (Or.inl hO)
  · have hle : ‖Tstar (Z i)‖ ≤ R_ε := le_of_not_gt hO
    by_cases hU : ∀ j : Fin B, j ≠ i → r_ε < ‖Z j - Tstar (Z i)‖
    · exact Or.inl (Or.inr ⟨hle, hU⟩)
    · push Not at hU
      exact Or.inr ⟨hle, hU⟩

theorem sum_eq_sum_outliers_uncovered_covered {M : Type*} [AddCommMonoid M]
    (Tstar : E → E) (r_ε R_ε : ℝ) (Z : Fin B → E) (g : Fin B → M) :
    ∑ i : Fin B, g i =
      (∑ i ∈ outliersSet Tstar R_ε Z, g i) +
      (∑ i ∈ uncoveredInliersSet Tstar r_ε R_ε Z, g i) +
      (∑ i ∈ coveredInliersSet Tstar r_ε R_ε Z, g i) := by
  have hd1 := disjoint_outliersSet_uncoveredInliersSet Tstar r_ε R_ε Z
  have hd2 : Disjoint (outliersSet Tstar R_ε Z ∪ uncoveredInliersSet Tstar r_ε R_ε Z)
      (coveredInliersSet Tstar r_ε R_ε Z) :=
    Finset.disjoint_union_left.2
      ⟨disjoint_outliersSet_coveredInliersSet Tstar r_ε R_ε Z,
        disjoint_uncoveredInliersSet_coveredInliersSet Tstar r_ε R_ε Z⟩
  rw [← outliersSet_union_uncovered_union_covered Tstar r_ε R_ε Z, Finset.sum_union hd2,
    Finset.sum_union hd1]

theorem measurableSet_outliersSet_event [MeasurableSpace E] [BorelSpace E] {Tstar : E → E}
    (hT_meas : Measurable Tstar) (R_ε : ℝ) (i : Fin B) :
    MeasurableSet { Z : Fin B → E | i ∈ outliersSet Tstar R_ε Z } := by
  simp only [mem_outliersSet_iff]
  exact measurableSet_lt measurable_const ((hT_meas.comp (measurable_pi_apply i)).norm)

theorem measurableSet_uncoveredInliersSet_event [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Tstar : E → E} (hT_meas : Measurable Tstar)
    (r_ε R_ε : ℝ) (i : Fin B) :
    MeasurableSet { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z } := by
  simp only [mem_uncoveredInliersSet_iff, Set.ofPred_and]
  refine (measurableSet_le (hT_meas.comp (measurable_pi_apply i)).norm measurable_const).inter ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : j = i
  · subst hij; simp
  · simp only [hij, ne_eq, not_false_eq_true, forall_true_left]
    exact measurableSet_lt measurable_const
      (((measurable_pi_apply j).sub (hT_meas.comp (measurable_pi_apply i))).norm)

theorem measurable_card_outliersSet [MeasurableSpace E] [BorelSpace E] {Tstar : E → E}
    (hT_meas : Measurable Tstar) (R_ε : ℝ) :
    Measurable (fun Z : Fin B → E ↦ ((outliersSet Tstar R_ε Z).card : ℝ)) := by
  have heq : (fun Z : Fin B → E ↦ ((outliersSet Tstar R_ε Z).card : ℝ)) =
      fun Z ↦ ∑ i : Fin B,
        ({ Z' : Fin B → E | i ∈ outliersSet Tstar R_ε Z' }.indicator (fun _ ↦ (1 : ℝ)) Z) := by
    ext Z
    dsimp only [outliersSet]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : R_ε < ‖Tstar (Z i)‖
    · simp [Set.indicator, hi]
    · simp [Set.indicator, hi]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_outliersSet_event hT_meas R_ε i)

theorem measurable_card_uncoveredInliersSet [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Tstar : E → E} (hT_meas : Measurable Tstar)
    (r_ε R_ε : ℝ) :
    Measurable (fun Z : Fin B → E ↦ ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ)) := by
  have heq : (fun Z : Fin B → E ↦ ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ)) =
      fun Z ↦ ∑ i : Fin B,
        ({ Z' : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z' }.indicator
          (fun _ ↦ (1 : ℝ)) Z) := by
    ext Z
    dsimp only [uncoveredInliersSet]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ‖Tstar (Z i)‖ ≤ R_ε ∧ ∀ j : Fin B, j ≠ i → r_ε < ‖Z j - Tstar (Z i)‖
    · simp [Set.indicator, hi]
    · simp [Set.indicator, hi]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_uncoveredInliersSet_event hT_meas r_ε R_ε i)

end BatchPartition

/-! ### 4. Outlier Fraction Bound -/

section OutlierFraction

/-- Lower bound `δ / 3 ≤ bennettRate δ` for all `1 ≤ δ`. -/
theorem bennettRate_ge_div_three {δ : ℝ} (hδ : 1 ≤ δ) : δ / 3 ≤ bennettRate δ := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - (4 / 3) * x
  have hg1 : 0 ≤ g 1 := by
    dsimp [g]
    have hlog := Real.log_two_gt_d9
    norm_num at hlog ⊢
    linarith
  have hd : ∀ y : ℝ, 1 ≤ y → HasDerivAt g (Real.log (1 + y) - 1 / 3) y := fun y hy ↦ by
    have hy_pos : 0 < 1 + y := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 y := (hasDerivAt_id y).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + y)⁻¹ * 1) y :=
      (Real.hasDerivAt_log hy_pos.ne').comp y h1
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + y) + (1 + y) * ((1 + y)⁻¹ * 1)) y := h1.mul h2
    have h4 : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * t) (4 / 3) y := by
      simpa using (hasDerivAt_id y).const_mul (4 / 3 : ℝ)
    refine (h3.sub h4).congr_deriv ?_
    field_simp [hy_pos.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ fun x hx ↦ ?_
    · refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
      exact (hd y (Set.mem_Ici.1 hy)).continuousAt
    · exact fun y hy ↦ (hd y (Set.mem_Ioi.1 (interior_Ici (a := (1 : ℝ)) ▸ hy)).le
        ).differentiableAt.differentiableWithinAt
    · have hx_gt : 1 < x := Set.mem_Ioi.1 (interior_Ici (a := (1 : ℝ)) ▸ hx)
      rw [(hd x hx_gt.le).deriv]
      have hlog2 : Real.log 2 ≤ Real.log (1 + x) := Real.log_le_log zero_lt_two (by linarith)
      linarith [Real.log_two_gt_d9]
  have hle : g 1 ≤ g δ := hg_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hδ) hδ
  rw [bennettRate_def]
  dsimp [g] at hg1 hle
  linarith

/-- Lemma: under `HasPositiveDensity` and standing smoothness
assumptions, the outlier fraction exceeds `lam * ε / L_z^2` with probability at most
`exp (-B * lam * ε / (6 * L_z^2))`. -/
theorem outlier_fraction_le {B : ℕ} [NeZero B] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_diff : Differentiable ℝ f_loss) (hL_pos : 0 < (L_z : ℝ)) {lam ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) {P₀ : Measure E} [IsProbabilityMeasure P₀]
    (hP₀ : MemLp id 2 P₀) {Tstar : E → E} (hT_meas : Measurable Tstar)
    (hT_opt : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat) :
    let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    P₀B.real { Z : Fin B → E |
        ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 } ≤
      Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))) := by
  intro R_ε P₀B
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  have hR_pos : 0 < R_ε := bulkOuterRadius_pos P₀ hL_pos hlam hε
  let A : Set E := { z : E | R_ε < ‖Tstar z‖ }
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hT_meas.norm
  let p : ℝ := P₀.real A
  let pbar : ℝ := lam * ε / (2 * (L_z : ℝ) ^ 2)
  have hpbar_pos : 0 < pbar := by positivity
  have hp_le_pbar : p ≤ pbar := by
    have hint_sq : Integrable (fun z : E ↦ ‖Tstar z‖ ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq_norm
        (memLp_of_forall_mem_adversarialMaximizers hf_lip hlam hP₀
          hT_meas.aemeasurable hT_opt).aestronglyMeasurable).1
        (memLp_of_forall_mem_adversarialMaximizers hf_lip hlam hP₀ hT_meas.aemeasurable hT_opt)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq (R_ε ^ 2)
    have hsub : A ⊆ { z : E | R_ε ^ 2 ≤ ‖Tstar z‖ ^ 2 } := fun z hz ↦
      pow_le_pow_left₀ hR_pos.le (le_of_lt hz) 2
    have hmeas_le : p ≤ P₀.real { z : E | R_ε ^ 2 ≤ ‖Tstar z‖ ^ 2 } := measureReal_mono hsub
    have hRsq_pos : 0 < R_ε ^ 2 := sq_pos_of_pos hR_pos
    have h1 : R_ε ^ 2 * p ≤ secondMomentBound P₀ L_z lam :=
      (mul_le_mul_of_nonneg_left hmeas_le hRsq_pos.le).trans
        (hmarkov.trans (optimal_adversary_bounded_second_moment hf_lip hf_diff hlam hP₀
          hT_meas.aemeasurable hT_opt))
    have h2 : p ≤ secondMomentBound P₀ L_z lam / R_ε ^ 2 := (le_div_iff₀' hRsq_pos).2 h1
    rwa [secondMomentBound_div_sq_bulkOuterRadius P₀ hL_pos hlam hε] at h2
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P₀) (s := A)) with hp0 | hp_pos
  · have hA0 : P₀ A = 0 := by
      have hp0' : P₀.real A = 0 := hp0.symm
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P₀ A)] at hp0'
    have hsub : { Z : Fin B → E |
        ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 } ⊆
        ⋃ i : Fin B, { Z : Fin B → E | Z i ∈ A } := by
      intro Z hZ
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
      have hO : outliersSet Tstar R_ε Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact hnot i (mem_outliersSet_iff.1 hi)
      simp only [Set.mem_ofPred_eq, hO, Finset.card_empty, Nat.cast_zero, zero_div] at hZ
      linarith [show (0 : ℝ) < lam * ε / (L_z : ℝ) ^ 2 by positivity]
    have hnull : P₀B (⋃ i : Fin B, { Z : Fin B → E | Z i ∈ A }) = 0 := by
      refine measure_iUnion_null fun i ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin B ↦ P₀) i
      change P₀B ((fun Z : Fin B → E ↦ Z i) ⁻¹' A) = 0
      rw [hmp.measure_preimage hA_meas.nullMeasurableSet, hA0]
    have hmeas0 : P₀B.real { Z : Fin B → E |
        ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 } = 0 := by
      have h0 : P₀B { Z : Fin B → E |
          ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 } = 0 :=
        measure_mono_null hsub hnull
      simp [measureReal_def, h0]
    rw [hmeas0]
    exact (Real.exp_pos _).le
  · let Y : Fin B → (Fin B → E) → ℝ := fun i Z ↦ if Z i ∈ A then 1 else 0
    have hY_meas : ∀ i : Fin B, Measurable (Y i) := fun i ↦
      Measurable.ite ((measurable_pi_apply i) hA_meas) measurable_const measurable_const
    have hY_indep : iIndepFun Y P₀B := by
      let g : Fin B → E → ℝ := fun _ z ↦ if z ∈ A then 1 else 0
      have hg_meas : ∀ i, AEMeasurable (g i) P₀ := fun _ ↦
        (Measurable.ite hA_meas measurable_const measurable_const).aemeasurable
      exact iIndepFun_pi hg_meas
    have hY_01 : ∀ i ∈ (Finset.univ : Finset (Fin B)), ∀ᵐ Z ∂P₀B, Y i Z ∈ Set.Icc (0 : ℝ) 1 :=
      fun i _ ↦ Eventually.of_forall fun Z ↦ by
        dsimp [Y]; split_ifs <;> simp
    have hY_exp : ∀ i : Fin B, P₀B[Y i] = p := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin B ↦ P₀) i
      have hlaw : HasLaw (fun Z : Fin B → E ↦ Z i) P₀ P₀B := hmp.hasLaw
      have h1 : P₀B[Y i] = ∫ z : E, (if z ∈ A then (1 : ℝ) else 0) ∂P₀ := by
        have hg_sm : AEStronglyMeasurable (fun z : E ↦ if z ∈ A then (1 : ℝ) else 0)
            (Measure.map (fun Z : Fin B → E ↦ Z i) P₀B) := by
          rw [hlaw.map_eq]
          exact (Measurable.ite hA_meas measurable_const measurable_const).aestronglyMeasurable
        have him := integral_map (μ := P₀B) (measurable_pi_apply i).aemeasurable hg_sm
        rw [hlaw.map_eq] at him
        exact him.symm
      rw [h1]
      have hind : (fun z : E ↦ if z ∈ A then (1 : ℝ) else 0) = A.indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; simp [Set.indicator]
      rw [hind, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
    let δ : ℝ := 2 * pbar / p - 1
    have hδ_ge1 : 1 ≤ δ := by
      dsimp [δ]
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hp_pos]
      linarith
    have hchernoff := hY_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := Finset.univ) (δ := δ) (fun i _ ↦ (hY_meas i).aemeasurable) hY_01 (by linarith)
    have hsum_exp : ∑ i : Fin B, P₀B[Y i] = (B : ℝ) * p := by
      simp [hY_exp, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ∀ Z : Fin B → E,
        ((outliersSet Tstar R_ε Z).card : ℝ) = ∑ i : Fin B, Y i Z := by
      intro Z
      dsimp only [outliersSet]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Y, A]
    have hsub : { Z : Fin B → E |
        ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 } ⊆
        { Z : Fin B → E | (1 + δ) * (∑ i : Fin B, P₀B[Y i]) ≤ ∑ i : Fin B, Y i Z } := by
      intro Z hZ
      rw [Set.mem_ofPred_eq, hsum_exp, ← hcard_eq Z]
      have hmul : (1 + δ) * ((B : ℝ) * p) = (B : ℝ) * (lam * ε / (L_z : ℝ) ^ 2) := by
        calc (1 + δ) * ((B : ℝ) * p)
            = (B : ℝ) * (p * (2 * pbar / p)) := by dsimp [δ]; ring
          _ = (B : ℝ) * (2 * pbar) := by rw [mul_div_cancel₀ _ hp_pos.ne']
          _ = (B : ℝ) * (lam * ε / (L_z : ℝ) ^ 2) := by dsimp [pbar]; ring
      rw [hmul, mul_comm (B : ℝ)]
      exact le_of_lt ((lt_div_iff₀ hB_pos).1 hZ)
    refine (measureReal_mono hsub).trans (hchernoff.trans (Real.exp_le_exp.2 ?_))
    rw [hsum_exp]
    have hrate := bennettRate_ge_div_three hδ_ge1
    have hp_prod : pbar ≤ p * δ := by
      dsimp [δ]
      have hpeq : p * (2 * pbar / p - 1) = 2 * pbar - p := by
        rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one]
      linarith
    have h1 : ((B : ℝ) * pbar) / 3 ≤ (B : ℝ) * p * bennettRate δ := by
      calc ((B : ℝ) * pbar) / 3 = (B : ℝ) * (pbar / 3) := by ring
        _ ≤ (B : ℝ) * (p * δ / 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp_prod (by norm_num)) hB_pos.le
        _ = (B : ℝ) * p * (δ / 3) := by ring
        _ ≤ (B : ℝ) * p * bennettRate δ :=
            mul_le_mul_of_nonneg_left hrate (mul_nonneg hB_pos.le hp_pos.le)
    have h2 : ((B : ℝ) * pbar) / 3 = (B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2) := by
      dsimp [pbar]; ring
    linarith

end OutlierFraction

/-! ### 5. Continuity and Strict Positivity of `coveringMass` -/

section PositiveCoveringMass

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Minimum `P₀`-mass of a closed `r_ε`-ball centered in `closedBall 0 R_ε`
(`p_underline(ε)` in Appendix C.2). -/
def coveringMass (P₀ : Measure E) (r_ε R_ε : ℝ) : ℝ :=
  sInf { m : ℝ | ∃ z ∈ Metric.closedBall (0 : E) R_ε,
    m = P₀.real (Metric.closedBall z r_ε) }

/-- Definitional unfolding of `coveringMass`. -/
theorem coveringMass_def (P₀ : Measure E) (r_ε R_ε : ℝ) :
    coveringMass P₀ r_ε R_ε =
      sInf { m : ℝ | ∃ z ∈ Metric.closedBall (0 : E) R_ε,
        m = P₀.real (Metric.closedBall z r_ε) } := rfl

/-- `coveringMass` bounds `P₀.real (closedBall z r_ε)` from below for every
`z ∈ closedBall 0 R_ε`. -/
theorem coveringMass_le (P₀ : Measure E) (r_ε R_ε : ℝ) {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) R_ε) :
    coveringMass P₀ r_ε R_ε ≤ P₀.real (Metric.closedBall z r_ε) :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩ ⟨z, hz, rfl⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

/-- Continuity of `z ↦ P₀.real (closedBall z r_ε)` for `0 < r_ε` when `P₀` is absolutely
continuous with respect to an additive Haar measure `ref`. -/
theorem continuous_measureReal_closedBall {P₀ ref : Measure E} [IsProbabilityMeasure P₀]
    [ref.IsAddHaarMeasure] (hac : P₀ ≪ ref) {r_ε : ℝ} (hr : 0 < r_ε) :
    Continuous (fun z : E ↦ P₀.real (Metric.closedBall z r_ε)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have hint_eq : (fun z : E ↦ P₀.real (Metric.closedBall z r_ε)) =
      fun z : E ↦ ∫ x : E, (Metric.closedBall z r_ε).indicator (fun _ ↦ (1 : ℝ)) x ∂P₀ := by
    ext z
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_eq]
  change Tendsto (fun z : E ↦ ∫ x : E,
      (Metric.closedBall z r_ε).indicator (fun _ ↦ (1 : ℝ)) x ∂P₀) (𝓝 z₀)
    (𝓝 (∫ x : E, (Metric.closedBall z₀ r_ε).indicator (fun _ ↦ (1 : ℝ)) x ∂P₀))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · refine Eventually.of_forall fun z ↦ ?_
    exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      aestronglyMeasurable_const
  · refine Eventually.of_forall fun z ↦ Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall z r_ε <;> simp [hx]
  · have hsphere : P₀ (Metric.sphere z₀ r_ε) = 0 :=
      hac (Measure.addHaar_sphere_of_ne_zero ref z₀ hr.ne')
    have hae : ∀ᵐ x ∂P₀, x ∉ Metric.sphere z₀ r_ε := by
      rw [ae_iff]; simpa [Metric.sphere] using hsphere
    filter_upwards [hae] with x hx
    rw [Metric.mem_sphere] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : ∀ᶠ z in 𝓝 z₀,
          (Metric.closedBall z r_ε).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
        filter_upwards [Metric.ball_mem_nhds z₀ (sub_pos.2 hlt)] with z hz
        rw [Metric.mem_ball, dist_comm] at hz
        have hle : dist x z ≤ r_ε := (dist_triangle x z₀ z).trans (by linarith)
        simp [Metric.mem_closedBall.2 hle]
      have h0 : (Metric.closedBall z₀ r_ε).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
        simp [Metric.mem_closedBall.2 hlt.le]
      rw [h0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ z in 𝓝 z₀,
          (Metric.closedBall z r_ε).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
        filter_upwards [Metric.ball_mem_nhds z₀ (sub_pos.2 hgt)] with z hz
        rw [Metric.mem_ball] at hz
        have hlt_xz : r_ε < dist x z := by linarith [dist_triangle x z z₀]
        simp [Metric.mem_closedBall, not_le.2 hlt_xz]
      have h0 : (Metric.closedBall z₀ r_ε).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
        simp [Metric.mem_closedBall, not_le.2 hgt]
      rw [h0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Lemma: under `HasPositiveDensity P₀ ref`, for every
`0 < r_ε` and `0 ≤ R_ε`, `0 < coveringMass P₀ r_ε R_ε`. -/
theorem coveringMass_pos {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) {r_ε R_ε : ℝ} (hr : 0 < r_ε) (hR : 0 ≤ R_ε) :
    0 < coveringMass P₀ r_ε R_ε := by
  let _ : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  let κ : E → ℝ := fun z ↦ P₀.real (Metric.closedBall z r_ε)
  have hκ_cont : Continuous κ := continuous_measureReal_closedBall hP₀.absolutelyContinuous hr
  obtain ⟨zstar, _, hzstar_min⟩ :=
    (isCompact_closedBall (0 : E) R_ε).exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩
      hκ_cont.continuousOn
  have hpos_z : 0 < κ zstar := by
    dsimp [κ]
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hP₀.measure_closedBall_pos zstar hr, measure_lt_top P₀ _⟩
  have hinf_ge : κ zstar ≤ coveringMass P₀ r_ε R_ε := by
    refine le_csInf ⟨κ 0, 0, Metric.mem_closedBall_self hR, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hzstar_min hz
  exact hpos_z.trans_le hinf_ge

end PositiveCoveringMass

/-! ### 6. Uncovered Inlier Fraction Bound -/

section UncoveredInlierFraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Per-sample probability bound `P₀^B (i ∈ U_ε) ≤ exp(-(B - 1) * coveringMass)`. -/
theorem prob_mem_uncoveredInliersSet_le {B : ℕ} [NeZero B] {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {Tstar : E → E} (hT_meas : Measurable Tstar)
    {r_ε R_ε : ℝ} (i : Fin B) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    P₀B.real { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z } ≤
      Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
  intro P₀B
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne B)
  subst hn
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) i
  have hmp : MeasurePreserving e P₀B (P₀.prod (Measure.pi fun _ : Fin n ↦ P₀)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P₀) i
  let P₀n : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P₀
  let A : Set (Fin (n + 1) → E) := { Z | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z }
  have hA_meas : MeasurableSet A := measurableSet_uncoveredInliersSet_event hT_meas r_ε R_ε i
  let S : Set (E × (Fin n → E)) :=
    { p | ‖Tstar p.1‖ ≤ R_ε ∧ ∀ j : Fin n, r_ε < ‖p.2 j - Tstar p.1‖ }
  have hS_pre : e.symm ⁻¹' A = S := by
    ext ⟨z, W⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, S, mem_uncoveredInliersSet_iff]
    constructor
    · rintro ⟨hz_norm, hfor⟩
      have hzi : e.symm (z, W) i = z := by
        simp [e, Fin.insertNth_apply_same]
      rw [hzi] at hz_norm
      refine ⟨hz_norm, fun j ↦ ?_⟩
      have hj := hfor (i.succAbove j) (Fin.succAbove_ne i j)
      simpa [e, hzi, Fin.insertNth_apply_succAbove] using hj
    · rintro ⟨hz_norm, hfor⟩
      have hzi : e.symm (z, W) i = z := by
        simp [e, Fin.insertNth_apply_same]
      refine ⟨by simpa [hzi] using hz_norm, fun k hk ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simpa [e, hzi, Fin.insertNth_apply_succAbove] using hfor j
  have hS_meas : MeasurableSet S := by
    rw [← hS_pre]
    exact e.symm.measurable hA_meas
  have hmeas_eq : P₀B A = (P₀.prod P₀n) S := by
    rw [← hS_pre, (hmp.symm).measure_preimage hA_meas.nullMeasurableSet]
  rw [measureReal_def, hmeas_eq, Measure.prod_apply hS_meas]
  let p_under : ℝ := coveringMass P₀ r_ε R_ε
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast]
  have hbound_sec : ∀ z : E,
      P₀n (Prod.mk z ⁻¹' S) ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * p_under))) := by
    intro z
    by_cases hz : ‖Tstar z‖ ≤ R_ε
    · have hsec : Prod.mk z ⁻¹' S =
          Set.univ.pi (fun _ : Fin n ↦ (Metric.closedBall (Tstar z) r_ε)ᶜ) := by
        ext W
        simp [S, hz, Metric.mem_closedBall, dist_eq_norm]
      rw [hsec, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcomp_real : P₀.real (Metric.closedBall (Tstar z) r_ε)ᶜ ≤ Real.exp (-p_under) := by
        rw [measureReal_compl measurableSet_closedBall, show P₀.real Set.univ = 1 by
          simp [measureReal_def]]
        have hle := coveringMass_le P₀ r_ε R_ε (mem_closedBall_zero_iff.2 hz)
        have hexp : 1 - p_under ≤ Real.exp (-p_under) := by
          linarith [Real.add_one_le_exp (-p_under)]
        linarith
      have hcomp_enn : P₀ (Metric.closedBall (Tstar z) r_ε)ᶜ ≤
          ENNReal.ofReal (Real.exp (-p_under)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ (Metric.closedBall (Tstar z) r_ε)ᶜ)]
        exact ENNReal.ofReal_le_ofReal hcomp_real
      have hpow := pow_le_pow_left' hcomp_enn n
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul] at hpow
      exact hpow.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
        rw [mul_neg, mul_comm (n : ℝ) p_under])))
    · have hem : Prod.mk z ⁻¹' S = ∅ := by
        ext W; simp [S, hz]
      rw [hem, measure_empty]
      exact bot_le
  have hlin_le : (∫⁻ z : E, P₀n (Prod.mk z ⁻¹' S) ∂P₀) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * p_under))) := by
    calc (∫⁻ z : E, P₀n (Prod.mk z ⁻¹' S) ∂P₀)
        ≤ ∫⁻ _ : E, ENNReal.ofReal (Real.exp (-((n : ℝ) * p_under))) ∂P₀ :=
          lintegral_mono hbound_sec
      _ = ENNReal.ofReal (Real.exp (-((n : ℝ) * p_under))) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- Lemma: the uncovered inlier fraction exceeds
`lam * ε / L_z^2` with probability at most
`(L_z^2 / (lam * ε)) * exp (-(B - 1) * coveringMass P₀ r_ε R_ε)`. -/
theorem uncovered_inlier_fraction_le {B : ℕ} [NeZero B] {L_z L_zz : ℝ≥0}
    (hL_pos : 0 < (L_z : ℝ)) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {Tstar : E → E} (hT_meas : Measurable Tstar) :
    let r_ε : ℝ := bulkInnerRadius L_zz lam ε
    let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    P₀B.real { Z : Fin B → E |
        ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ) >
          lam * ε / (L_z : ℝ) ^ 2 } ≤
      ((L_z : ℝ) ^ 2 / (lam * ε)) * Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
  intro r_ε R_ε P₀B
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  let c : ℝ := lam * ε / (L_z : ℝ) ^ 2
  have hc_pos : 0 < c := by positivity
  let f : (Fin B → E) → ℝ := fun Z ↦ ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ)
  have hf_meas : Measurable f := (measurable_card_uncoveredInliersSet hT_meas r_ε R_ε).div_const _
  have hf_bdd : ∀ Z : Fin B → E, ‖f Z‖ ≤ 1 := fun Z ↦ by
    have hnn : 0 ≤ f Z := div_nonneg (Nat.cast_nonneg _) hB_pos.le
    have hle : f Z ≤ 1 := by
      rw [div_le_one hB_pos]
      exact_mod_cast (Finset.card_le_univ (uncoveredInliersSet Tstar r_ε R_ε Z)).trans_eq
        (Fintype.card_fin B)
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hf_int : Integrable f P₀B := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall hf_bdd)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun Z ↦ div_nonneg (Nat.cast_nonneg _) hB_pos.le) hf_int c
  have hsub : { Z : Fin B → E | f Z > c } ⊆ { Z : Fin B → E | c ≤ f Z } := fun _ h ↦ by
    rw [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  have hmeas_ge := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans hmarkov
  have hcard_sum : f = fun Z : Fin B → E ↦ (B : ℝ)⁻¹ * ∑ i : Fin B,
      ({ Z' : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z' }.indicator
        (fun _ ↦ (1 : ℝ)) Z) := by
    ext Z
    dsimp [f]
    rw [div_eq_inv_mul]
    congr 1
    dsimp only [uncoveredInliersSet]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ uncoveredInliersSet Tstar r_ε R_ε Z
    · have hi' := mem_uncoveredInliersSet_iff.1 hi
      simp [Set.indicator, hi']
    · have hi' : ¬ (‖Tstar (Z i)‖ ≤ R_ε ∧ ∀ j : Fin B, j ≠ i → r_ε < ‖Z j - Tstar (Z i)‖) := by
        simpa [mem_uncoveredInliersSet_iff] using hi
      simp [Set.indicator, hi']
  have hint_ind : ∀ i : Fin B, Integrable
      ({ Z' : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z' }.indicator (fun _ ↦ (1 : ℝ)))
      P₀B := fun i ↦ (integrable_const (1 : ℝ)).indicator
    (measurableSet_uncoveredInliersSet_event hT_meas r_ε R_ε i)
  have hint_eq : ∫ Z, f Z ∂P₀B = (B : ℝ)⁻¹ * ∑ i : Fin B,
      P₀B.real { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z } := by
    rw [hcard_sum, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_ind i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (measurableSet_uncoveredInliersSet_event hT_meas r_ε R_ε i),
      setIntegral_const, smul_eq_mul, mul_one]
  have hint_le : ∫ Z, f Z ∂P₀B ≤ Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
    rw [hint_eq]
    have hsum_le : ∑ i : Fin B,
          P₀B.real { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z } ≤
        (B : ℝ) * Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
      calc ∑ i : Fin B, P₀B.real { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z }
          ≤ ∑ _ : Fin B, Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) :=
            Finset.sum_le_sum fun i _ ↦ prob_mem_uncoveredInliersSet_le hT_meas i
        _ = (B : ℝ) * Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (B : ℝ)⁻¹ * ∑ i : Fin B,
            P₀B.real { Z : Fin B → E | i ∈ uncoveredInliersSet Tstar r_ε R_ε Z }
        ≤ (B : ℝ)⁻¹ * ((B : ℝ) * Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hB_pos.le)
      _ = Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
          field_simp [hB_pos.ne']
  have hdiv : P₀B.real { Z : Fin B → E | f Z > c } ≤
      Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) / c :=
    (le_div_iff₀' hc_pos).2 (hmeas_ge.trans hint_le)
  have halg : Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) / c =
      ((L_z : ℝ) ^ 2 / (lam * ε)) *
        Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) := by
    have hinv : c⁻¹ = (L_z : ℝ) ^ 2 / (lam * ε) := by dsimp [c]; exact inv_div _ _
    rw [div_eq_mul_inv, hinv, mul_comm]
  exact hdiv.trans_eq halg

end UncoveredInlierFraction

end Papers.arxiv_2609_31363

end
