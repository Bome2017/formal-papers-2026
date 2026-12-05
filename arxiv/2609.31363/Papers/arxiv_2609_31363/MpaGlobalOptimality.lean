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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_31363.MpaBatchEvents
public import Papers.arxiv_2609_31363.MpaTermination

import Papers.arxiv_2609_31363.ExactMpaGenericConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Global Optimality Guarantees, Sample Complexity, and Covering-Mass Scaling

Formalization of the second half of Appendix C.2 (`lem:suboptimality_level_sets`,
`thm:mpa_global_optimality`, `cor:mpa_sample_complexity`, `rem:covering_mass`) and Section 4
Theorem `thm:mpa_global_optimality_informal` of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, `PaperLib`, `DroFoundations`,
`MpaAnalyticSets`, `MpaTermination`, `MpaBatchEvents`, and `ExactMpaGenericConvergence` under
standard Lean axioms. (Remark `rem:mpa_vs_pa` is formalized in
`Papers/arxiv_2609_31363/MpaVsPaSeparation.lean`.)

## Main declarations and source correspondence

- `\label{lem:suboptimality_level_sets}`: `perSampleObj_sub_le_of_mem_stationarySet`,
  `suboptimality_level_sets`.
- Exact MPA (`K = ∞`) output & batch error: `exactMpaOutput`, `exactMpaOutput_def`,
  `isSampleAssignmentStationary_exactMpaOutput`, `perSampleObj_le_exactMpaOutput_any`,
  `ae_perSampleObj_le_exactMpaOutput`, `empiricalBatchError`, `mpaFailureProb`, `batchExtension`,
  `mpaBatchMap`, `exactMpaBatchMap`, `adversarialError_batchExtension_eq`.
- `\label{thm:mpa_global_optimality}`, `\label{thm:mpa_global_optimality_informal}`:
  `mpa_global_optimality`, `exactMpa_global_optimality`, `mpa_global_optimality_informal`,
  `exactMpa_global_optimality_informal`.
- `\label{cor:mpa_sample_complexity}`: `mpa_sample_complexity`, `exactMpa_sample_complexity`.
- `\label{rem:covering_mass}`: `coveringMass_le_pow_finrank`, `coveringMass_bulk_le_pow_finrank`,
  `coveringMass_bulk_lt_mul_rpow_half`, `bulkInnerRadius_le_half_bulkOuterRadius`,
  `coveringMass_gaussianReal_le_exp`, `rem_covering_mass_omega_counterexample`.
- Smooth test loss & non-vacuity witness: `paVsMpaPsi`, `hasDerivAt_paVsMpaPsi`,
  `paVsMpaPsi_analytic`, `paVsMpaPsi_lipschitz`, `deriv_paVsMpaPsi_lipschitz`,
  `mpaGlobalOptimality_nonvacuity_witness`.

## Formalization Notes

- `\label{rem:covering_mass}` (`arXiv:2609.31363v1`, `main.tex:1723-1727`): the packing bound
  `coveringMass ≤ (2 * r_ε / R_ε) ^ m` scales as `O(ε ^ m)` (since `r_ε = Θ(ε^(1/2))` and
  `R_ε = Θ(ε^(-1/2))`), not `Ω(ε ^ (m / 2))` for standard normal `P₀`. See
  `README.md#formalization-notes`, `coveringMass_bulk_le_pow_finrank`, and
  `rem_covering_mass_omega_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal

namespace Papers.arxiv_2609_31363

/-! ### 1. Superlevel Sets of the Penalized Objective -/

section SuboptimalityLevelSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quadratic lower bound around any stationary point `zstar ∈ stationarySet f_loss lam zhat`. -/
theorem perSampleObj_sub_le_of_mem_stationarySet {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam : ℝ} (hlam : 0 ≤ lam) {zhat zstar : E}
    (hzstar : zstar ∈ stationarySet f_loss lam zhat) (z : E) :
    perSampleObj f_loss lam zhat zstar - (((L_zz : ℝ) + 2 * lam) / 2) * ‖z - zstar‖ ^ 2 ≤
      perSampleObj f_loss lam zhat z := by
  have hsm := (hasLipschitzGrad_perSampleObj hf_smooth hf_diff hlam zhat).neg
  have hle := hsm.apply_le_add_inner_add_div_norm_sq zstar z
  have hgrad0 : gradient (perSampleObj f_loss lam zhat) zstar = 0 :=
    mem_stationarySet_iff.1 hzstar
  simp only [Pi.neg_apply, hgrad0, neg_zero, inner_zero_left, add_zero] at hle
  linarith

/-- Lemma: every point within
`bulkInnerRadius L_zz lam ε` of a global maximizer `zstar ∈ adversarialMaximizers f_loss lam zhat`
is `ε / 2`-optimal. -/
theorem suboptimality_level_sets {f_loss : E → ℝ} {L_zz : ℝ≥0}
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε) {zhat zstar z : E}
    (hzstar : zstar ∈ adversarialMaximizers f_loss lam zhat)
    (hdist : ‖z - zstar‖ ≤ bulkInnerRadius L_zz lam ε) :
    perSampleObj f_loss lam zhat zstar - ε / 2 ≤ perSampleObj f_loss lam zhat z := by
  have hmax : IsLocalMax (perSampleObj f_loss lam zhat) zstar :=
    Eventually.of_forall fun w ↦ mem_adversarialMaximizers_iff.1 hzstar w
  have hstat : zstar ∈ stationarySet f_loss lam zhat := by
    rw [mem_stationarySet_iff, gradient, hmax.fderiv_eq_zero, map_zero]
  have hquad := perSampleObj_sub_le_of_mem_stationarySet hf_smooth hf_diff hlam.le hstat z
  have hL_pos : 0 < (L_zz : ℝ) + 2 * lam := by positivity
  have hsq : ‖z - zstar‖ ^ 2 ≤ ε / ((L_zz : ℝ) + 2 * lam) := by
    calc ‖z - zstar‖ ^ 2 ≤ bulkInnerRadius L_zz lam ε ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
      _ = ε / ((L_zz : ℝ) + 2 * lam) := sq_bulkInnerRadius L_zz hlam.le hε
  have hmul : (((L_zz : ℝ) + 2 * lam) / 2) * ‖z - zstar‖ ^ 2 ≤ ε / 2 := by
    calc (((L_zz : ℝ) + 2 * lam) / 2) * ‖z - zstar‖ ^ 2
        ≤ (((L_zz : ℝ) + 2 * lam) / 2) * (ε / ((L_zz : ℝ) + 2 * lam)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ε / 2 := by field_simp [hL_pos.ne']
  linarith

end SuboptimalityLevelSets

/-! ### 2. Exact MPA Output, Batch Error, Failure Probability, and Measurable Maps -/

section BatchMpaDefs

variable {B : ℕ} {E : Type*}

/-- Final output `R(Z^(R))` of `R`-round exact MPA (`K = ∞`). -/
def exactMpaOutput [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (R : ℕ) : Fin B → E :=
  reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat R)

/-- Definitional unfolding of `exactMpaOutput`. -/
theorem exactMpaOutput_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (R : ℕ) :
    exactMpaOutput f_loss lam η zhat R =
      reassignmentOp f_loss lam zhat (exactMpaIter f_loss lam η zhat R) := rfl

/-- `exactMpaOutput` is always sample assignment-stationary. -/
theorem isSampleAssignmentStationary_exactMpaOutput [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f_loss : E → ℝ) (lam η : ℝ) (zhat : Fin B → E) (R : ℕ) :
    IsSampleAssignmentStationary f_loss lam zhat (exactMpaOutput f_loss lam η zhat R) :=
  isSampleAssignmentStationary_reassignmentOp f_loss lam zhat _

/-- Every coordinate of `exactMpaOutput` dominates `perSampleObj f_loss lam (zhat i) (zhat j)`
for every empirical sample `zhat j` and every `R : ℕ`. -/
theorem perSampleObj_le_exactMpaOutput_any [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_an : AnalyticOnNhd ℝ f_loss Set.univ) {lam η : ℝ} (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam))
    (zhat : Fin B → E) (R : ℕ) (i j : Fin B) :
    perSampleObj f_loss lam (zhat i) (zhat j) ≤
      perSampleObj f_loss lam (zhat i) (exactMpaOutput f_loss lam η zhat R i) := by
  cases R with
  | zero =>
    rw [exactMpaOutput_def, exactMpaIter_zero]
    exact perSampleObj_le_reassignmentOp_any f_loss lam zhat zhat i j
  | succ r =>
    rw [exactMpaOutput_def]
    exact (perSampleObj_le_exactMpaIter_any hf_lip hf_smooth hf_an hlam hη_pos hη_lt zhat
      (Nat.le_add_left 1 r) i j).trans (perSampleObj_le_reassignmentOp f_loss lam zhat _ i)

/-- Under `IsGradientLipschitz`, `Differentiable`, `LipschitzWith`, and `HasPositiveDensity`,
`exactMpaOutput` dominates every empirical sample `Z j` `P₀^B`-almost everywhere. -/
theorem ae_perSampleObj_le_exactMpaOutput [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f_loss : E → ℝ}
    {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam η : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin B ↦ P₀), ∀ i j : Fin B,
      perSampleObj f_loss lam (Z i) (Z j) ≤
        perSampleObj f_loss lam (Z i) (exactMpaOutput f_loss lam η Z R i) := by
  simpa only [exactMpaOutput_def] using
    ae_perSampleObj_le_reassignmentOp_exactMpaIter (B := B) hf_lip hf_smooth hf_diff hlam
      hη_pos hη_lt R hP₀

/-- Empirical batch adversarial error for batch outputs `z : Fin B → E`. -/
def empiricalBatchError [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) : ℝ :=
  (B : ℝ)⁻¹ * ∑ i : Fin B,
    ((⨆ w : E, droDualObjective f_loss lam (zhat i) w) -
      droDualObjective f_loss lam (zhat i) (z i))

/-- Definitional unfolding of `empiricalBatchError`. -/
theorem empiricalBatchError_def [NormedAddCommGroup E] (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : Fin B → E) :
    empiricalBatchError f_loss lam zhat z =
      (B : ℝ)⁻¹ * ∑ i : Fin B,
        ((⨆ w : E, droDualObjective f_loss lam (zhat i) w) -
          droDualObjective f_loss lam (zhat i) (z i)) := rfl

/-- Failure probability upper bound `β(B, ε)` from `\label{thm:mpa_global_optimality}`. -/
def mpaFailureProb [NormedAddCommGroup E] [MeasurableSpace E] (P₀ : Measure E)
    (L_z L_zz : ℝ≥0) (lam ε : ℝ) (B : ℕ) : ℝ :=
  Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))) +
    ((L_z : ℝ) ^ 2 / (lam * ε)) *
      Real.exp (-(((B : ℝ) - 1) *
        coveringMass P₀ (bulkInnerRadius L_zz lam ε) (bulkOuterRadius P₀ L_z lam ε)))

/-- Definitional unfolding of `mpaFailureProb`. -/
theorem mpaFailureProb_def [NormedAddCommGroup E] [MeasurableSpace E] (P₀ : Measure E)
    (L_z L_zz : ℝ≥0) (lam ε : ℝ) (B : ℕ) :
    mpaFailureProb P₀ L_z L_zz lam ε B =
      Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))) +
        ((L_z : ℝ) ^ 2 / (lam * ε)) *
          Real.exp (-(((B : ℝ) - 1) *
            coveringMass P₀ (bulkInnerRadius L_zz lam ε) (bulkOuterRadius P₀ L_z lam ε))) := rfl

/-- Extension of finite batch outputs `y : Fin B → E` along anchors `Z : Fin B → E` to a map
`E → E` acting as `z ↦ z` outside `Set.range Z`. -/
def batchExtension (Z y : Fin B → E) (z : E) : E :=
  @dite E (∃ i : Fin B, Z i = z) (Classical.propDecidable _)
    (fun h ↦ y (Classical.choose h)) (fun _ ↦ z)

/-- Implicit finite-step MPA transport map `T_mpa : E → E` extended outside `Set.range Z`. -/
def mpaBatchMap [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam η : ℝ) (K R : ℕ) (Z : Fin B → E) : E → E :=
  batchExtension Z (mpaOutput f_loss lam η Z K R)

/-- Implicit exact MPA transport map `T_mpa : E → E` (`K = ∞`) extended outside `Set.range Z`. -/
def exactMpaBatchMap [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f_loss : E → ℝ) (lam η : ℝ) (R : ℕ) (Z : Fin B → E) : E → E :=
  batchExtension Z (exactMpaOutput f_loss lam η Z R)

theorem batchExtension_apply_of_injective {Z y : Fin B → E} (hZ : Function.Injective Z)
    (i : Fin B) : batchExtension Z y (Z i) = y i := by
  dsimp only [batchExtension]
  split_ifs with h
  · exact congrArg y (hZ (Classical.choose_spec h))
  · exact absurd ⟨i, rfl⟩ h

theorem batchExtension_apply_of_subsingleton [Subsingleton E] (Z y : Fin B → E) (i : Fin B) :
    batchExtension Z y (Z i) = y i := by
  dsimp only [batchExtension]
  split_ifs with h
  · exact Subsingleton.elim _ _
  · exact absurd ⟨i, rfl⟩ h

theorem measurable_batchExtension [MeasurableSpace E] [MeasurableSingletonClass E]
    (Z y : Fin B → E) : Measurable (batchExtension Z y) := by
  classical
  intro t ht
  let s : Set E := (Finset.univ.image Z : Finset E)
  have hs_fin : s.Finite := Finset.finite_toSet _
  have hs_meas : MeasurableSet s := hs_fin.measurableSet
  have heq : batchExtension Z y ⁻¹' t = (t ∩ sᶜ) ∪ (batchExtension Z y ⁻¹' t ∩ s) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hz : z ∈ s
    · simp [hz]
    · have hnot : ¬ ∃ i : Fin B, Z i = z := fun ⟨i, hi⟩ ↦
        hz (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
      have hval : batchExtension Z y z = z := by
        dsimp only [batchExtension]
        split_ifs
        rfl
      simp [hz, hval]
  rw [heq]
  exact (ht.inter hs_meas.compl).union ((hs_fin.subset inter_subset_right).measurableSet)

theorem memLp_batchExtension [NeZero B] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (Z y : Fin B → E) :
    MemLp (batchExtension Z y) 2
      (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E) := by
  let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
  let M : ℝ := ∑ i : Fin B, ‖batchExtension Z y (Z i)‖
  refine MemLp.of_bound (measurable_batchExtension Z y).aestronglyMeasurable M ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
  intro i _
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_iff (measurableSet_le (measurable_batchExtension Z y).norm measurable_const)]
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (batchExtension Z y (Z j)))
    (Finset.mem_univ i)

theorem adversarialError_batchExtension_eq [NeZero B] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss) {lam : ℝ}
    (hlam : 0 < lam) {Z y : Fin B → E} (hZ : Function.Injective Z ∨ Subsingleton E) :
    adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E) lam
        (batchExtension Z y) =
      empiricalBatchError f_loss lam Z y := by
  let μ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
  have hz_ex : ∀ i : Fin B, ∃ z : E, z ∈ adversarialMaximizers f_loss lam (Z i) := fun i ↦
    (adversarialMaximizers_nonempty_isClosed hf_lip hlam (Z i)).1
  choose zstar hzstar using hz_ex
  have hF := (empirical_adversarialRisk_eq hf_lip hlam Z zstar hzstar).1
  have hm : StronglyMeasurable fun zhat : E ↦
      droDualObjective f_loss lam zhat (batchExtension Z y zhat) := by
    have hcont : Continuous (fun p : E × E ↦ droDualObjective f_loss lam p.1 p.2) := by
      have heq : (fun p : E × E ↦ droDualObjective f_loss lam p.1 p.2) =
          fun p ↦ f_loss p.2 - lam * ‖p.2 - p.1‖ ^ 2 := by
        ext p; exact droDualObjective_def f_loss lam p.1 p.2
      rw [heq]
      exact (hf_lip.continuous.comp continuous_snd).sub
        (continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2))
    exact (hcont.measurable.comp
      (measurable_id.prodMk (measurable_batchExtension Z y))).stronglyMeasurable
  have hint : ∫ zhat, droDualObjective f_loss lam zhat (batchExtension Z y zhat) ∂μ =
      (B : ℝ)⁻¹ * ∑ i : Fin B, droDualObjective f_loss lam (Z i) (y i) := by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hm, Fintype.card_fin, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hZ with hInj | hSub
    · rw [batchExtension_apply_of_injective hInj i]
    · rw [@batchExtension_apply_of_subsingleton _ _ hSub Z y i]
  change adversarialRisk f_loss μ lam -
      ∫ zhat, droDualObjective f_loss lam zhat (batchExtension Z y zhat) ∂μ =
    empiricalBatchError f_loss lam Z y
  rw [hF, hint, empiricalBatchError_def, ← mul_sub, ← Finset.sum_sub_distrib]

theorem ae_injective_or_subsingleton_pi {B : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P₀ ref : Measure E}
    [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    ∀ᵐ Z ∂(Measure.pi fun _ : Fin B ↦ P₀), Function.Injective Z ∨ Subsingleton E := by
  let _ : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
  by_cases hsub : Subsingleton E
  · exact Eventually.of_forall fun _ ↦ Or.inr hsub
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hnull : P₀B { Z : Fin B → E | ¬ Function.Injective Z } = 0 := by
      have hunion : { Z : Fin B → E | ¬ Function.Injective Z } ⊆
          ⋃ i : Fin B, ⋃ j : Fin B, ⋃ (_ : i ≠ j), { Z : Fin B → E | Z i = Z j } := by
        intro Z hZ
        simp only [Function.Injective, not_forall] at hZ
        obtain ⟨i, j, hij_eq, hij_ne⟩ := hZ
        exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij_ne, hij_eq⟩⟩⟩
      refine measure_mono_null hunion (measure_iUnion_null fun i ↦
        measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
      subst hn
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) i
      have hmp : MeasurePreserving e P₀B (P₀.prod (Measure.pi fun _ : Fin n ↦ P₀)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P₀) i
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let P₀n : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ P₀
      let A : Set (Fin (n + 1) → E) := { Z | Z i = Z (i.succAbove k) }
      let S : Set (E × (Fin n → E)) := { p | p.1 = p.2 k }
      have hA_meas : MeasurableSet A :=
        measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (i.succAbove k))
      have hS_meas : MeasurableSet S :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
      have hpre : e.symm ⁻¹' A = S := by
        ext ⟨z, W⟩
        simp [A, S, e, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hmeas_eq : P₀B A = (P₀.prod P₀n) S := by
        rw [← hpre, (hmp.symm).measure_preimage hA_meas.nullMeasurableSet]
      rw [show { Z : Fin (n + 1) → E | Z i = Z (i.succAbove k) } = A from rfl, hmeas_eq,
        Measure.prod_apply_symm hS_meas]
      have hsec0 : ∀ W : Fin n → E, P₀ ((fun z : E ↦ (z, W)) ⁻¹' S) = 0 := fun W ↦ by
        have hseq : (fun z : E ↦ (z, W)) ⁻¹' S = {W k} := by
          ext z; simp [S]
        rw [hseq]
        exact hP₀.measure_singleton_eq_zero (W k)
      change ∫⁻ W : Fin n → E, P₀ ((fun z : E ↦ (z, W)) ⁻¹' S) ∂P₀n = 0
      simp [hsec0]
    have hae : ∀ᵐ Z ∂P₀B, Function.Injective Z := by
      rw [ae_iff]; exact hnull
    exact hae.mono fun _ h ↦ Or.inl h

end BatchMpaDefs

/-! ### 3. Global Optimality of MPA (`\label{thm:mpa_global_optimality}` and
`\label{thm:mpa_global_optimality_informal}`) -/

section MpaGlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Deterministic optimality step in the proof of `\label{thm:mpa_global_optimality}`: if the
outlier and uncovered-inlier fractions are at most `lam * ε / L_z^2` and `z_out` dominates every
empirical sample `Z j`, then `empiricalBatchError f_loss lam Z z_out ≤ ε`. -/
theorem empiricalBatchError_le_of_good_events {B : ℕ} [NeZero B] [MeasurableSpace E]
    (P₀ : Measure E) {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {Tstar : E → E} (hT_opt : ∀ zhat : E, Tstar zhat ∈ adversarialMaximizers f_loss lam zhat)
    {Z z_out : Fin B → E}
    (hdom : ∀ i j : Fin B,
      perSampleObj f_loss lam (Z i) (Z j) ≤ perSampleObj f_loss lam (Z i) (z_out i))
    (hO : ((outliersSet Tstar (bulkOuterRadius P₀ L_z lam ε) Z).card : ℝ) / (B : ℝ) ≤
      lam * ε / (L_z : ℝ) ^ 2)
    (hU : ((uncoveredInliersSet Tstar (bulkInnerRadius L_zz lam ε)
      (bulkOuterRadius P₀ L_z lam ε) Z).card : ℝ) / (B : ℝ) ≤ lam * ε / (L_z : ℝ) ^ 2)
    (hL_pos : 0 < (L_z : ℝ)) :
    empiricalBatchError f_loss lam Z z_out ≤ ε := by
  let r_ε : ℝ := bulkInnerRadius L_zz lam ε
  let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  let fstar : Fin B → ℝ := fun i ↦ ⨆ w : E, droDualObjective f_loss lam (Z i) w
  let G : Fin B → ℝ := fun i ↦ fstar i - droDualObjective f_loss lam (Z i) (z_out i)
  have hfstar_eq : ∀ i : Fin B,
      fstar i = perSampleObj f_loss lam (Z i) (Tstar (Z i)) := fun i ↦
    le_antisymm (ciSup_le fun w ↦ mem_adversarialMaximizers_iff.1 (hT_opt (Z i)) w)
      (le_ciSup
        ⟨_, Set.forall_mem_range.2 (droDualObjective_le_quadratic_bound hf_lip hlam (Z i))⟩
        (Tstar (Z i)))
  have hG_coarse : ∀ i : Fin B, G i ≤ (L_z : ℝ) ^ 2 / (4 * lam) := fun i ↦ by
    have h1 := hdom i i
    rw [perSampleObj_eq_droDualObjective, perSampleObj_eq_droDualObjective] at h1
    have hZ_self : droDualObjective f_loss lam (Z i) (Z i) = f_loss (Z i) := by
      rw [droDualObjective_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hupp : fstar i ≤ f_loss (Z i) + (L_z : ℝ) ^ 2 / (4 * lam) :=
      ciSup_le fun w ↦ droDualObjective_le_quadratic_bound hf_lip hlam (Z i) w
    dsimp [G]
    linarith
  have hG_covered : ∀ i ∈ coveredInliersSet Tstar r_ε R_ε Z, G i ≤ ε / 2 := fun i hi ↦ by
    obtain ⟨_, j, _, hj_dist⟩ := mem_coveredInliersSet_iff.1 hi
    have hlev := suboptimality_level_sets hf_smooth hf_diff hlam hε.le (hT_opt (Z i)) hj_dist
    have h2 := hdom i j
    dsimp [G]
    rw [hfstar_eq i, ← perSampleObj_eq_droDualObjective (f_loss := f_loss)]
    linarith
  have hsum_O : (B : ℝ)⁻¹ * ∑ i ∈ outliersSet Tstar R_ε Z, G i ≤ ε / 4 := by
    have h1 : ∑ i ∈ outliersSet Tstar R_ε Z, G i ≤
        ((outliersSet Tstar R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam)) := by
      calc ∑ i ∈ outliersSet Tstar R_ε Z, G i
          ≤ ∑ _ ∈ outliersSet Tstar R_ε Z, (L_z : ℝ) ^ 2 / (4 * lam) :=
            Finset.sum_le_sum fun i _ ↦ hG_coarse i
        _ = ((outliersSet Tstar R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (B : ℝ)⁻¹ * ∑ i ∈ outliersSet Tstar R_ε Z, G i
        ≤ (B : ℝ)⁻¹ * (((outliersSet Tstar R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hB_pos.le)
      _ = (((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ)) * ((L_z : ℝ) ^ 2 / (4 * lam)) := by
          ring
      _ ≤ (lam * ε / (L_z : ℝ) ^ 2) * ((L_z : ℝ) ^ 2 / (4 * lam)) :=
          mul_le_mul_of_nonneg_right hO (by positivity)
      _ = ε / 4 := by field_simp [hL_pos.ne', hlam.ne']
  have hsum_U : (B : ℝ)⁻¹ * ∑ i ∈ uncoveredInliersSet Tstar r_ε R_ε Z, G i ≤ ε / 4 := by
    have h1 : ∑ i ∈ uncoveredInliersSet Tstar r_ε R_ε Z, G i ≤
        ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam)) := by
      calc ∑ i ∈ uncoveredInliersSet Tstar r_ε R_ε Z, G i
          ≤ ∑ _ ∈ uncoveredInliersSet Tstar r_ε R_ε Z, (L_z : ℝ) ^ 2 / (4 * lam) :=
            Finset.sum_le_sum fun i _ ↦ hG_coarse i
        _ = ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (B : ℝ)⁻¹ * ∑ i ∈ uncoveredInliersSet Tstar r_ε R_ε Z, G i
        ≤ (B : ℝ)⁻¹ *
            (((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * ((L_z : ℝ) ^ 2 / (4 * lam))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hB_pos.le)
      _ = (((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ)) *
            ((L_z : ℝ) ^ 2 / (4 * lam)) := by ring
      _ ≤ (lam * ε / (L_z : ℝ) ^ 2) * ((L_z : ℝ) ^ 2 / (4 * lam)) :=
          mul_le_mul_of_nonneg_right hU (by positivity)
      _ = ε / 4 := by field_simp [hL_pos.ne', hlam.ne']
  have hsum_C : (B : ℝ)⁻¹ * ∑ i ∈ coveredInliersSet Tstar r_ε R_ε Z, G i ≤ ε / 2 := by
    have hcard : ((coveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ) ≤ 1 := by
      rw [div_le_one hB_pos]
      exact_mod_cast (Finset.card_le_univ (coveredInliersSet Tstar r_ε R_ε Z)).trans_eq
        (Fintype.card_fin B)
    have h1 : ∑ i ∈ coveredInliersSet Tstar r_ε R_ε Z, G i ≤
        ((coveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * (ε / 2) := by
      calc ∑ i ∈ coveredInliersSet Tstar r_ε R_ε Z, G i
          ≤ ∑ _ ∈ coveredInliersSet Tstar r_ε R_ε Z, (ε / 2) :=
            Finset.sum_le_sum hG_covered
        _ = ((coveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * (ε / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (B : ℝ)⁻¹ * ∑ i ∈ coveredInliersSet Tstar r_ε R_ε Z, G i
        ≤ (B : ℝ)⁻¹ * (((coveredInliersSet Tstar r_ε R_ε Z).card : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hB_pos.le)
      _ = (((coveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ)) * (ε / 2) := by ring
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε / 2 := one_mul _
  rw [empiricalBatchError_def]
  change (B : ℝ)⁻¹ * ∑ i : Fin B, G i ≤ ε
  rw [sum_eq_sum_outliers_uncovered_covered Tstar r_ε R_ε Z G, mul_add, mul_add]
  linarith

private lemma measureReal_le_inter_of_compl_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A S : Set α) (hS : μ Sᶜ = 0) :
    μ.real A ≤ μ.real (A ∩ S) := by
  have hsplit : A ⊆ (A ∩ S) ∪ Sᶜ := fun x hx ↦ by
    by_cases hs : x ∈ S
    · exact Or.inl ⟨hx, hs⟩
    · exact Or.inr hs
  have hle : μ.real A ≤ μ.real (A ∩ S) + μ.real Sᶜ :=
    (measureReal_mono hsplit).trans (measureReal_union_le (A ∩ S) Sᶜ)
  have h0 : μ.real Sᶜ = 0 := by simp [measureReal_def, hS]
  linarith

private lemma global_optimality_core [MeasurableSpace E] [BorelSpace E] {B : ℕ} [NeZero B]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    (hL_pos : 0 < (L_z : ℝ)) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref)
    (z_out : (Fin B → E) → (Fin B → E))
    (hdom : ∀ᵐ Z ∂(Measure.pi fun _ : Fin B ↦ P₀), ∀ i j : Fin B,
      perSampleObj f_loss lam (Z i) (Z j) ≤ perSampleObj f_loss lam (Z i) (z_out Z i)) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E | empiricalBatchError f_loss lam Z (z_out Z) ≤ ε } ∧
      1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E |
          adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
            lam (batchExtension Z (z_out Z)) ≤ ε } := by
  intro P₀B
  let _ : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨Tstar, hT_meas, hT_opt⟩ := exists_measurable_adversarialSelector hf_lip hlam
  let r_ε : ℝ := bulkInnerRadius L_zz lam ε
  let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
  let BadO : Set (Fin B → E) := { Z |
    ((outliersSet Tstar R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 }
  let BadU : Set (Fin B → E) := { Z |
    ((uncoveredInliersSet Tstar r_ε R_ε Z).card : ℝ) / (B : ℝ) > lam * ε / (L_z : ℝ) ^ 2 }
  have hBadO_meas : MeasurableSet BadO :=
    measurableSet_lt measurable_const ((measurable_card_outliersSet hT_meas R_ε).div_const _)
  have hBadU_meas : MeasurableSet BadU :=
    measurableSet_lt measurable_const
      ((measurable_card_uncoveredInliersSet hT_meas r_ε R_ε).div_const _)
  have hO_prob := outlier_fraction_le (B := B) hf_lip hf_diff hL_pos hlam hε hP₀.memLp_id
    hT_meas hT_opt
  have hU_prob := uncovered_inlier_fraction_le (B := B) (L_zz := L_zz) (P₀ := P₀)
    hL_pos hlam hε hT_meas
  have hBad_union : P₀B.real (BadO ∪ BadU) ≤ mpaFailureProb P₀ L_z L_zz lam ε B :=
    (measureReal_union_le BadO BadU).trans (add_le_add hO_prob hU_prob)
  have hGood_compl : 1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤ P₀B.real (BadO ∪ BadU)ᶜ := by
    rw [measureReal_compl (hBadO_meas.union hBadU_meas), show P₀B.real Set.univ = 1 by
      simp [measureReal_def]]
    linarith
  let Dom : Set (Fin B → E) := { Z | ∀ i j : Fin B,
    perSampleObj f_loss lam (Z i) (Z j) ≤ perSampleObj f_loss lam (Z i) (z_out Z i) }
  have hDom_compl : P₀B Domᶜ = 0 := ae_iff.1 hdom
  have hsub_batch : (BadO ∪ BadU)ᶜ ∩ Dom ⊆
      { Z : Fin B → E | empiricalBatchError f_loss lam Z (z_out Z) ≤ ε } := by
    rintro Z ⟨hZ, hZ_dom⟩
    simp only [BadO, BadU, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_lt] at hZ
    exact empiricalBatchError_le_of_good_events P₀ hf_lip hf_smooth hf_diff hlam hε hT_opt
      hZ_dom hZ.1 hZ.2 hL_pos
  have hcompl_dom : P₀B.real (BadO ∪ BadU)ᶜ ≤ P₀B.real ((BadO ∪ BadU)ᶜ ∩ Dom) :=
    measureReal_le_inter_of_compl_null P₀B (BadO ∪ BadU)ᶜ Dom hDom_compl
  have hpart1 : 1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
      P₀B.real { Z : Fin B → E | empiricalBatchError f_loss lam Z (z_out Z) ≤ ε } :=
    hGood_compl.trans (hcompl_dom.trans (measureReal_mono hsub_batch))
  let Inj : Set (Fin B → E) := { Z | Function.Injective Z ∨ Subsingleton E }
  have hInj_compl : P₀B Injᶜ = 0 := by
    have h1 := ae_injective_or_subsingleton_pi (B := B) hP₀
    rwa [ae_iff] at h1
  have hsub_err : ((BadO ∪ BadU)ᶜ ∩ Dom) ∩ Inj ⊆
      { Z : Fin B → E |
        adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
          lam (batchExtension Z (z_out Z)) ≤ ε } := by
    rintro Z ⟨⟨hZ_good, hZ_dom⟩, hZ_inj⟩
    rw [Set.mem_ofPred_eq, adversarialError_batchExtension_eq hf_lip hlam hZ_inj]
    exact hsub_batch ⟨hZ_good, hZ_dom⟩
  have hcompl_eq : P₀B.real ((BadO ∪ BadU)ᶜ ∩ Dom) ≤
      P₀B.real (((BadO ∪ BadU)ᶜ ∩ Dom) ∩ Inj) :=
    measureReal_le_inter_of_compl_null P₀B ((BadO ∪ BadU)ᶜ ∩ Dom) Inj hInj_compl
  exact ⟨hpart1, hGood_compl.trans (hcompl_dom.trans (hcompl_eq.trans
    (measureReal_mono hsub_err)))⟩

/-- Theorem (`\label{thm:mpa_global_optimality}`, finite `K`): under
`ass:loss_function_smoothness` and `ass:data_distribution`, for arbitrary `K R : ℕ` and
`0 < η ≤ 2 / (L_zz + 2 * lam)`, finite-step MPA achieves adversarial error `≤ ε` with probability
at least `1 - mpaFailureProb P₀ L_z L_zz lam ε B`. -/
theorem mpa_global_optimality [MeasurableSpace E] [BorelSpace E] {B : ℕ} [NeZero B]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    (hL_pos : 0 < (L_z : ℝ)) {lam η ε : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (hε : 0 < ε) (K R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E |
          empiricalBatchError f_loss lam Z (mpaOutput f_loss lam η Z K R) ≤ ε } ∧
      1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E |
          adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
            lam (mpaBatchMap f_loss lam η K R Z) ≤ ε } :=
  global_optimality_core hf_lip hf_smooth hf_diff hL_pos hlam hε hP₀
    (fun Z ↦ mpaOutput f_loss lam η Z K R)
    (Eventually.of_forall fun Z i j ↦
      perSampleObj_le_mpaOutput_any hf_smooth hf_diff hlam.le hη_pos hη_le Z K R i j)

/-- Theorem (`\label{thm:mpa_global_optimality}`, `K = ∞` exact MPA): under
`ass:loss_function_smoothness` and `ass:data_distribution` (without requiring real analyticity),
for `0 < η < 2 / (L_zz + 2 * lam)` and any `R : ℕ`, exact MPA achieves adversarial error `≤ ε`
with probability at least `1 - mpaFailureProb P₀ L_z L_zz lam ε B`. -/
theorem exactMpa_global_optimality [MeasurableSpace E] [BorelSpace E] {B : ℕ} [NeZero B]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    (hL_pos : 0 < (L_z : ℝ)) {lam η ε : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (hε : 0 < ε) (R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E |
          empiricalBatchError f_loss lam Z (exactMpaOutput f_loss lam η Z R) ≤ ε } ∧
      1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
        P₀B.real { Z : Fin B → E |
          adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
            lam (exactMpaBatchMap f_loss lam η R Z) ≤ ε } :=
  global_optimality_core hf_lip hf_smooth hf_diff hL_pos hlam hε hP₀
    (fun Z ↦ exactMpaOutput f_loss lam η Z R)
    (ae_perSampleObj_le_exactMpaOutput hf_lip hf_smooth hf_diff hlam hη_pos hη_lt R hP₀)

/-- Theorem: the failure probability
`β(B, ε) = mpaFailureProb P₀ L_z L_zz lam ε B` is strictly positive for every `B`, converges to
`0` as `B → ∞`, and bounds the suboptimality event probability below by `1 - β(B, ε)`. -/
theorem mpa_global_optimality_informal [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    (hL_pos : 0 < (L_z : ℝ)) {lam η ε : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam)) (hε : 0 < ε) (K R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    (∀ B : ℕ, 0 < mpaFailureProb P₀ L_z L_zz lam ε B) ∧
      Tendsto (fun B : ℕ ↦ mpaFailureProb P₀ L_z L_zz lam ε B) atTop (𝓝 0) ∧
      ∀ (B : ℕ) [NeZero B],
        let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
        1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
          P₀B.real { Z : Fin B → E |
            adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
              lam (mpaBatchMap f_loss lam η K R Z) ≤ ε } := by
  let r_ε : ℝ := bulkInnerRadius L_zz lam ε
  let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
  have hp_pos : 0 < coveringMass P₀ r_ε R_ε := coveringMass_pos hP₀
    (bulkInnerRadius_pos L_zz hlam hε) (bulkOuterRadius_pos P₀ hL_pos hlam hε).le
  refine ⟨fun B ↦ ?_, ?_, fun B _ ↦ ?_⟩
  · rw [mpaFailureProb_def]
    positivity
  · have hc₁ : 0 < lam * ε / (6 * (L_z : ℝ) ^ 2) := by positivity
    have ht1 : Tendsto (fun B : ℕ ↦ Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have heq : (fun B : ℕ ↦ -((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))) =
          fun B : ℕ ↦ (-(lam * ε / (6 * (L_z : ℝ) ^ 2))) * (B : ℝ) := by
        ext B; ring
      rw [heq]
      exact (tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hc₁)).2 tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun B : ℕ ↦ ((L_z : ℝ) ^ 2 / (lam * ε)) *
        Real.exp (-(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε))) atTop (𝓝 0) := by
      rw [← mul_zero ((L_z : ℝ) ^ 2 / (lam * ε))]
      refine tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ?_)
      have heq : (fun B : ℕ ↦ -(((B : ℝ) - 1) * coveringMass P₀ r_ε R_ε)) =
          fun B : ℕ ↦ (-coveringMass P₀ r_ε R_ε) * ((B : ℝ) - 1) := by
        ext B; ring
      rw [heq]
      exact (tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hp_pos)).2
        (tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨Nat.ceil (b + 1), fun n hn ↦ by
          have hn' : b + 1 ≤ (n : ℝ) := (Nat.le_ceil (b + 1)).trans (Nat.cast_le.2 hn)
          linarith⟩)
    simpa only [mpaFailureProb_def, add_zero] using ht1.add ht2
  · exact (mpa_global_optimality hf_lip hf_smooth hf_diff hL_pos hlam hη_pos hη_le hε K R hP₀).2

/-- Theorem (`\label{thm:mpa_global_optimality_informal}`, `K = ∞` exact MPA): the failure
probability `β(B, ε)` is strictly positive, converges to `0` as `B → ∞`, and bounds the exact MPA
suboptimality event probability below by `1 - β(B, ε)` without requiring real analyticity. -/
theorem exactMpa_global_optimality_informal [MeasurableSpace E] [BorelSpace E]
    {f_loss : E → ℝ} {L_z L_zz : ℝ≥0} (hf_lip : LipschitzWith L_z f_loss)
    (hf_smooth : IsGradientLipschitz f_loss L_zz) (hf_diff : Differentiable ℝ f_loss)
    (hL_pos : 0 < (L_z : ℝ)) {lam η ε : ℝ} (hlam : 0 < lam) (hη_pos : 0 < η)
    (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam)) (hε : 0 < ε) (R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref) :
    (∀ B : ℕ, 0 < mpaFailureProb P₀ L_z L_zz lam ε B) ∧
      Tendsto (fun B : ℕ ↦ mpaFailureProb P₀ L_z L_zz lam ε B) atTop (𝓝 0) ∧
      ∀ (B : ℕ) [NeZero B],
        let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
        1 - mpaFailureProb P₀ L_z L_zz lam ε B ≤
          P₀B.real { Z : Fin B → E |
            adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
              lam (exactMpaBatchMap f_loss lam η R Z) ≤ ε } :=
  have h_inf := mpa_global_optimality_informal hf_lip hf_smooth hf_diff hL_pos hlam hη_pos
    hη_lt.le hε 0 R hP₀
  ⟨h_inf.1, h_inf.2.1, fun B _ ↦
    (exactMpa_global_optimality (B := B) hf_lip hf_smooth hf_diff hL_pos hlam hη_pos hη_lt
      hε R hP₀).2⟩

end MpaGlobalOptimality

/-! ### 4. Sample Complexity and Covering Mass Upper Bound -/

section SampleComplexityAndCoveringMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper bounding `mpaFailureProb` by `β` whenever `B` meets the sample complexity threshold. -/
theorem mpaFailureProb_le_of_sample_complexity {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) {L_z L_zz : ℝ≥0} (hL_pos : 0 < (L_z : ℝ))
    {lam ε β : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {B : ℕ}
    (hB : max ((6 * (L_z : ℝ) ^ 2 / (lam * ε)) * Real.log (2 / β))
        (1 + (coveringMass P₀ (bulkInnerRadius L_zz lam ε)
          (bulkOuterRadius P₀ L_z lam ε))⁻¹ *
          Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))) ≤ (B : ℝ)) :
    mpaFailureProb P₀ L_z L_zz lam ε B ≤ β := by
  let r_ε : ℝ := bulkInnerRadius L_zz lam ε
  let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
  let p_under : ℝ := coveringMass P₀ r_ε R_ε
  have hp_pos : 0 < p_under :=
    coveringMass_pos hP₀ (bulkInnerRadius_pos L_zz hlam hε)
      (bulkOuterRadius_pos P₀ hL_pos hlam hε).le
  have hB1 : (6 * (L_z : ℝ) ^ 2 / (lam * ε)) * Real.log (2 / β) ≤ (B : ℝ) :=
    (le_max_left _ _).trans hB
  have hB2 : 1 + p_under⁻¹ * Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β)) ≤ (B : ℝ) :=
    (le_max_right _ _).trans hB
  have hterm1 : Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2))) ≤ β / 2 := by
    have hmul : Real.log (2 / β) ≤ (B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2) := by
      have hc : 0 < lam * ε / (6 * (L_z : ℝ) ^ 2) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hB1 hc.le
      have halg : lam * ε / (6 * (L_z : ℝ) ^ 2) *
          ((6 * (L_z : ℝ) ^ 2 / (lam * ε)) * Real.log (2 / β)) = Real.log (2 / β) := by
        field_simp [hL_pos.ne', hlam.ne', hε.ne']
      have halg2 : lam * ε / (6 * (L_z : ℝ) ^ 2) * (B : ℝ) =
          (B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2) := by ring
      linarith
    calc Real.exp (-((B : ℝ) * lam * ε / (6 * (L_z : ℝ) ^ 2)))
        ≤ Real.exp (-Real.log (2 / β)) := Real.exp_le_exp.2 (neg_le_neg hmul)
      _ = (Real.exp (Real.log (2 / β)))⁻¹ := Real.exp_neg _
      _ = (2 / β)⁻¹ := by rw [Real.exp_log (div_pos two_pos hβ.1)]
      _ = β / 2 := inv_div _ _
  have hterm2 : ((L_z : ℝ) ^ 2 / (lam * ε)) *
      Real.exp (-(((B : ℝ) - 1) * p_under)) ≤ β / 2 := by
    have hmul : Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β)) ≤ ((B : ℝ) - 1) * p_under := by
      have hsub : p_under⁻¹ * Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β)) ≤ (B : ℝ) - 1 := by
        linarith
      have h1 := mul_le_mul_of_nonneg_right hsub hp_pos.le
      have halg : p_under⁻¹ * Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β)) * p_under =
          Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β)) := by
        field_simp [hp_pos.ne']
      linarith
    have hexp : Real.exp (-(((B : ℝ) - 1) * p_under)) ≤ lam * ε * β / (2 * (L_z : ℝ) ^ 2) := by
      calc Real.exp (-(((B : ℝ) - 1) * p_under))
          ≤ Real.exp (-Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))) :=
            Real.exp_le_exp.2 (neg_le_neg hmul)
        _ = (Real.exp (Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))))⁻¹ := Real.exp_neg _
        _ = (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))⁻¹ := by
              rw [Real.exp_log (div_pos (mul_pos two_pos (pow_pos hL_pos 2))
                (mul_pos (mul_pos hlam hε) hβ.1))]
        _ = lam * ε * β / (2 * (L_z : ℝ) ^ 2) := inv_div _ _
    have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (L_z : ℝ) ^ 2 / (lam * ε))
    have halg : ((L_z : ℝ) ^ 2 / (lam * ε)) * (lam * ε * β / (2 * (L_z : ℝ) ^ 2)) = β / 2 := by
      field_simp [hL_pos.ne', hlam.ne', hε.ne']
    linarith
  rw [mpaFailureProb_def]
  linarith

/-- Corollary (`\label{cor:mpa_sample_complexity}`, finite `K`): if `B` satisfies the explicit
logarithmic sample complexity bound, finite-step MPA achieves `ε`-optimality with probability at
least `1 - β`. -/
theorem mpa_sample_complexity {B : ℕ} [NeZero B] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) (hL_pos : 0 < (L_z : ℝ)) {lam η ε β : ℝ}
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_le : η ≤ 2 / ((L_zz : ℝ) + 2 * lam))
    (hε : 0 < ε) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (K R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref)
    (hB : max ((6 * (L_z : ℝ) ^ 2 / (lam * ε)) * Real.log (2 / β))
        (1 + (coveringMass P₀ (bulkInnerRadius L_zz lam ε)
          (bulkOuterRadius P₀ L_z lam ε))⁻¹ *
          Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))) ≤ (B : ℝ)) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    1 - β ≤ P₀B.real { Z : Fin B → E |
        empiricalBatchError f_loss lam Z (mpaOutput f_loss lam η Z K R) ≤ ε } ∧
      1 - β ≤ P₀B.real { Z : Fin B → E |
        adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
          lam (mpaBatchMap f_loss lam η K R Z) ≤ ε } := by
  have hfail := mpaFailureProb_le_of_sample_complexity hP₀ hL_pos hlam hε hβ hB
  obtain ⟨h1, h2⟩ := mpa_global_optimality (B := B) hf_lip hf_smooth hf_diff hL_pos hlam hη_pos
    hη_le hε K R hP₀
  exact ⟨(by linarith), (by linarith)⟩

/-- Corollary (`\label{cor:mpa_sample_complexity}`, `K = ∞` exact MPA): under the same sample
complexity bound plus `η < 2 / (L_zz + 2 * lam)` (without requiring real analyticity), exact MPA
achieves `ε`-optimality with probability at least `1 - β`. -/
theorem exactMpa_sample_complexity {B : ℕ} [NeZero B] {f_loss : E → ℝ} {L_z L_zz : ℝ≥0}
    (hf_lip : LipschitzWith L_z f_loss) (hf_smooth : IsGradientLipschitz f_loss L_zz)
    (hf_diff : Differentiable ℝ f_loss) (hL_pos : 0 < (L_z : ℝ)) {lam η ε β : ℝ}
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 2 / ((L_zz : ℝ) + 2 * lam))
    (hε : 0 < ε) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ)
    {P₀ ref : Measure E} [ref.IsAddHaarMeasure] (hP₀ : HasPositiveDensity P₀ ref)
    (hB : max ((6 * (L_z : ℝ) ^ 2 / (lam * ε)) * Real.log (2 / β))
        (1 + (coveringMass P₀ (bulkInnerRadius L_zz lam ε)
          (bulkOuterRadius P₀ L_z lam ε))⁻¹ *
          Real.log (2 * (L_z : ℝ) ^ 2 / (lam * ε * β))) ≤ (B : ℝ)) :
    let P₀B : Measure (Fin B → E) := Measure.pi fun _ : Fin B ↦ P₀
    1 - β ≤ P₀B.real { Z : Fin B → E |
        empiricalBatchError f_loss lam Z (exactMpaOutput f_loss lam η Z R) ≤ ε } ∧
      1 - β ≤ P₀B.real { Z : Fin B → E |
        adversarialError f_loss (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure E)
          lam (exactMpaBatchMap f_loss lam η R Z) ≤ ε } := by
  have hfail := mpaFailureProb_le_of_sample_complexity hP₀ hL_pos hlam hε hβ hB
  obtain ⟨h1, h2⟩ := exactMpa_global_optimality (B := B) hf_lip hf_smooth hf_diff hL_pos hlam
    hη_pos hη_lt hε R hP₀
  exact ⟨(by linarith), (by linarith)⟩

/-- Remark: curse-of-dimensionality upper bound
`coveringMass P₀ r_ε R_ε ≤ (2 * r_ε / R_ε) ^ finrank ℝ E` via maximal `2 * r_ε`-separated
ball packing in `closedBall 0 R_ε`. -/
theorem coveringMass_le_pow_finrank {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) {r_ε R_ε : ℝ} (hr : 0 < r_ε) (hR : 0 < R_ε) :
    coveringMass P₀ r_ε R_ε ≤ (2 * r_ε / R_ε) ^ Module.finrank ℝ E := by
  classical
  let _ : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : E) R_ε).totallyBounded r_ε hr
  let tFin : Finset E := ht_fin.toFinset
  let IsSep : Finset E → Prop := fun S ↦
    (∀ x ∈ S, x ∈ Metric.closedBall (0 : E) R_ε) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r_ε < dist x y
  have hcard_le : ∀ S : Finset E, IsSep S → S.card ≤ tFin.card := fun S hS ↦ by
    have hmap : ∀ x ∈ S, ∃ y ∈ tFin, dist x y < r_ε := fun x hx ↦ by
      have hx_cov := ht_cov (hS.1 x hx)
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨y, hyt, hyb⟩ := hx_cov
      exact ⟨y, ht_fin.mem_toFinset.2 hyt, Metric.mem_ball.1 hyb⟩
    choose f hf_mem hf_dist using hmap
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ S then f x hx else x) ?_ ?_
    · intro x hx
      dsimp only
      split_ifs with hx'
      · exact hf_mem x hx'
      · exact absurd (Finset.mem_coe.1 hx) hx'
    · intro x hx y hy hxy
      dsimp only at hxy
      split_ifs at hxy with hx' hy'
      · by_contra hne
        have hgt := hS.2 x hx y hy hne
        have hle : dist x y ≤ dist x (f x hx') + dist (f y hy') y := by
          calc dist x y ≤ dist x (f x hx') + dist (f x hx') y := dist_triangle _ _ _
            _ = dist x (f x hx') + dist (f y hy') y := by rw [hxy]
        have hd1 := hf_dist x hx'
        have hd2 := hf_dist y hy'
        rw [dist_comm] at hd2
        linarith
      · exact absurd hy hy'
      · exact absurd hx hx'
      · exact absurd hx hx'
  have hmax_step : ∀ k : ℕ, ∀ S : Finset E, IsSep S → tFin.card - S.card ≤ k →
      ∃ S' : Finset E,
        IsSep S' ∧ ∀ z ∈ Metric.closedBall (0 : E) R_ε, ∃ x ∈ S', dist z x ≤ 2 * r_ε := by
    intro k
    induction k with
    | zero =>
      intro S hS hk
      refine ⟨S, hS, fun z hz ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hz_not : z ∉ S := fun hmem ↦ by
        have hlt := hnot z hmem
        rw [dist_self] at hlt
        linarith
      have hS' : IsSep (insert z S) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxS
          · exact hz
          · exact hS.1 x hxS
        · intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with rfl | hxS <;>
            rcases Finset.mem_insert.1 hy with rfl | hyS
          · exact absurd rfl hxy
          · exact hnot y hyS
          · rw [dist_comm]; exact hnot x hxS
          · exact hS.2 x hxS y hyS hxy
      have hc1 := hcard_le S hS
      have hc2 := hcard_le (insert z S) hS'
      rw [Finset.card_insert_of_notMem hz_not] at hc2
      omega
    | succ k ih =>
      intro S hS hk
      by_cases hcov : ∀ z ∈ Metric.closedBall (0 : E) R_ε, ∃ x ∈ S, dist z x ≤ 2 * r_ε
      · exact ⟨S, hS, hcov⟩
      · push Not at hcov
        obtain ⟨z, hz, hz_gt⟩ := hcov
        have hz_not : z ∉ S := fun hmem ↦ by
          have hlt := hz_gt z hmem
          rw [dist_self] at hlt
          linarith
        have hS' : IsSep (insert z S) := by
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hxS
            · exact hz
            · exact hS.1 x hxS
          · intro x hx y hy hxy
            rcases Finset.mem_insert.1 hx with rfl | hxS <;>
              rcases Finset.mem_insert.1 hy with rfl | hyS
            · exact absurd rfl hxy
            · exact hz_gt y hyS
            · rw [dist_comm]; exact hz_gt x hxS
            · exact hS.2 x hxS y hyS hxy
        have hc1 := hcard_le S hS
        have hc2 := hcard_le (insert z S) hS'
        rw [Finset.card_insert_of_notMem hz_not] at hc2
        exact ih (insert z S) hS' (by rw [Finset.card_insert_of_notMem hz_not]; omega)
  obtain ⟨S, hS, hS_cov⟩ := hmax_step tFin.card ∅ ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    (by simp)
  let d : ℕ := Module.finrank ℝ E
  have hcov_ball : Metric.closedBall (0 : E) R_ε ⊆ ⋃ x ∈ S, Metric.closedBall x (2 * r_ε) := by
    intro z hz
    obtain ⟨x, hxS, hdx⟩ := hS_cov z hz
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxS, Metric.mem_closedBall.2 hdx⟩⟩
  have href_sub : ref.real (Metric.closedBall (0 : E) R_ε) ≤
      ∑ x ∈ S, ref.real (Metric.closedBall x (2 * r_ε)) := by
    have hfin_union : ref (⋃ x ∈ S, Metric.closedBall x (2 * r_ε)) ≠ ⊤ :=
      (measure_biUnion_finset_le S fun x ↦ Metric.closedBall x (2 * r_ε)).trans_lt
        (ENNReal.sum_lt_top.2 fun x _ ↦ measure_closedBall_lt_top) |>.ne
    have h3 : ref.real (Metric.closedBall (0 : E) R_ε) ≤
        ref.real (⋃ x ∈ S, Metric.closedBall x (2 * r_ε)) :=
      measureReal_mono hcov_ball hfin_union
    exact h3.trans (measureReal_biUnion_finset_le S fun x ↦ Metric.closedBall x (2 * r_ε))
  have href_01 : 0 < ref.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos ref ⟨0, Metric.mem_ball_self zero_lt_one⟩,
      measure_ball_lt_top⟩
  rw [Measure.addHaar_real_closedBall ref (0 : E) hR.le] at href_sub
  simp_rw [Measure.addHaar_real_closedBall ref _ (by positivity : 0 ≤ 2 * r_ε)] at href_sub
  rw [Finset.sum_const, nsmul_eq_mul] at href_sub
  have hpow_le : R_ε ^ d ≤ (S.card : ℝ) * (2 * r_ε) ^ d := by
    have hmul : R_ε ^ d * ref.real (Metric.ball (0 : E) 1) ≤
        ((S.card : ℝ) * (2 * r_ε) ^ d) * ref.real (Metric.ball (0 : E) 1) := by
      linarith
    exact le_of_mul_le_mul_right hmul href_01
  have hR_div_le : (R_ε / (2 * r_ε)) ^ d ≤ (S.card : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (by positivity) d)]
    exact hpow_le
  have hS_pos : 0 < (S.card : ℝ) :=
    lt_of_lt_of_le (pow_pos (div_pos hR (by positivity)) d) hR_div_le
  have hdisj : (S : Set E).PairwiseDisjoint (fun x ↦ Metric.closedBall x r_ε) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := Metric.mem_closedBall.1 hzx
    have h2 := Metric.mem_closedBall.1 hzy
    have h3 : dist x y ≤ 2 * r_ε := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
        _ ≤ r_ε + r_ε := by rw [dist_comm x z]; linarith
        _ = 2 * r_ε := by ring
    exact not_le_of_gt (hS.2 x hx y hy hxy) h3
  have hP₀_sum : ∑ x ∈ S, P₀.real (Metric.closedBall x r_ε) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_closedBall)]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
  have hcm_sum : (S.card : ℝ) * coveringMass P₀ r_ε R_ε ≤ 1 := by
    have h1 : (S.card : ℝ) * coveringMass P₀ r_ε R_ε =
        ∑ _ ∈ S, coveringMass P₀ r_ε R_ε := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    exact (Finset.sum_le_sum fun x hx ↦ coveringMass_le P₀ r_ε R_ε (hS.1 x hx)).trans hP₀_sum
  have hcm_nn : 0 ≤ coveringMass P₀ r_ε R_ε :=
    (coveringMass_pos hP₀ hr hR.le).le
  have hprod_le : (R_ε / (2 * r_ε)) ^ d * coveringMass P₀ r_ε R_ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hR_div_le hcm_nn).trans hcm_sum
  have hpos_pow : 0 < (R_ε / (2 * r_ε)) ^ d := pow_pos (div_pos hR (by positivity)) d
  calc coveringMass P₀ r_ε R_ε
      ≤ 1 / (R_ε / (2 * r_ε)) ^ d := (le_div_iff₀' hpos_pow).2 hprod_le
    _ = (2 * r_ε / R_ε) ^ d := by
        rw [one_div, ← inv_pow, inv_div]

/-- Repaired sharp scaling: substituting `\label{def:bulk_radius}`
into `coveringMass_le_pow_finrank` yields `O(ε ^ finrank ℝ E)` scaling as `ε → 0⁺`, rather
than `O(ε ^ (finrank ℝ E / 2))`. -/
theorem coveringMass_bulk_le_pow_finrank {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) {L_z L_zz : ℝ≥0} (hL_pos : 0 < (L_z : ℝ))
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    coveringMass P₀ (bulkInnerRadius L_zz lam ε) (bulkOuterRadius P₀ L_z lam ε) ≤
      ((2 * lam) /
        ((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam * ((L_zz : ℝ) + 2 * lam))) ^
        ((Module.finrank ℝ E : ℝ) / 2) * ε ^ Module.finrank ℝ E := by
  let r_ε : ℝ := bulkInnerRadius L_zz lam ε
  let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
  have hr_pos : 0 < r_ε := bulkInnerRadius_pos L_zz hlam hε
  have hR_pos : 0 < R_ε := bulkOuterRadius_pos P₀ hL_pos hlam hε
  have hpack := coveringMass_le_pow_finrank hP₀ hr_pos hR_pos
  let C : ℝ := (2 * lam) /
    ((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam * ((L_zz : ℝ) + 2 * lam))
  have hM_pos : 0 < secondMomentBound P₀ L_z lam := secondMomentBound_pos P₀ hL_pos hlam
  have hC_pos : 0 < C := by positivity
  have hsq : (2 * r_ε / R_ε) ^ 2 = (Real.sqrt C * ε) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC_pos.le]
    dsimp [r_ε, R_ε, C]
    rw [sq_bulkInnerRadius L_zz hlam.le hε.le, bulkOuterRadius_def, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hM_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * ε)]
    field_simp [hL_pos.ne', hlam.ne', hε.ne', hM_pos.ne']
  have hratio : 2 * r_ε / R_ε = Real.sqrt C * ε :=
    (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
  have hpow : (2 * r_ε / R_ε) ^ Module.finrank ℝ E =
      C ^ ((Module.finrank ℝ E : ℝ) / 2) * ε ^ Module.finrank ℝ E := by
    rw [hratio, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]
    congr 2
    ring
  exact hpack.trans_eq hpow

/-- Universal refutation of `Ω(ε ^ (m / 2))` in `\label{rem:covering_mass}`: whenever
`1 ≤ m := Module.finrank ℝ E`, `coveringMass` is `o(ε ^ (m / 2))` as `ε → 0⁺` for every
`HasPositiveDensity` distribution `P₀`. -/
theorem coveringMass_bulk_lt_mul_rpow_half {P₀ ref : Measure E} [ref.IsAddHaarMeasure]
    (hP₀ : HasPositiveDensity P₀ ref) (hm : 1 ≤ Module.finrank ℝ E)
    {L_z L_zz : ℝ≥0} (hL_pos : 0 < (L_z : ℝ)) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
      coveringMass P₀ (bulkInnerRadius L_zz lam ε) (bulkOuterRadius P₀ L_z lam ε) <
        c * ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let d : ℕ := Module.finrank ℝ E
  let C : ℝ := (2 * lam) /
    ((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam * ((L_zz : ℝ) + 2 * lam))
  have hM_pos : 0 < secondMomentBound P₀ L_z lam := secondMomentBound_pos P₀ hL_pos hlam
  have hC_pos : 0 < C := by positivity
  let K : ℝ := C ^ ((d : ℝ) / 2)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hC_pos _
  let ε₀ : ℝ := min 1 ((c / (2 * K)) ^ 2)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt ↦ ?_⟩
  have hε_lt_one : ε < 1 := hε_lt.trans_le (min_le_left _ _)
  have hε_lt_sq : ε < (c / (2 * K)) ^ 2 := hε_lt.trans_le (min_le_right _ _)
  have hsqrt_lt : Real.sqrt ε < c / (2 * K) := by
    calc Real.sqrt ε < Real.sqrt ((c / (2 * K)) ^ 2) := Real.sqrt_lt_sqrt hε.le hε_lt_sq
      _ = c / (2 * K) := Real.sqrt_sq (by positivity)
  have hd_ge : (1 / 2 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm
    linarith
  have hrpow_le : ε ^ ((d : ℝ) / 2) ≤ Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε_lt_one.le hd_ge
  have hK_mul_lt : K * ε ^ ((d : ℝ) / 2) < c := by
    have h1 : K * ε ^ ((d : ℝ) / 2) ≤ K * Real.sqrt ε :=
      mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
    have h2 : K * Real.sqrt ε < K * (c / (2 * K)) := mul_lt_mul_of_pos_left hsqrt_lt hK_pos
    have h3 : K * (c / (2 * K)) = c / 2 := by field_simp [hK_pos.ne']
    linarith
  have heq_pow : (ε : ℝ) ^ d = ε ^ ((d : ℝ) / 2) * ε ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε]
    congr 1
    ring
  have hcm_le := coveringMass_bulk_le_pow_finrank hP₀ hL_pos hlam hε (L_zz := L_zz)
  change coveringMass P₀ (bulkInnerRadius L_zz lam ε) (bulkOuterRadius P₀ L_z lam ε) ≤
    K * ε ^ d at hcm_le
  rw [heq_pow, ← mul_assoc] at hcm_le
  have hrpow_pos : 0 < ε ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  exact hcm_le.trans_lt (mul_lt_mul_of_pos_right hK_mul_lt hrpow_pos)

end SampleComplexityAndCoveringMass

/-! ### 5. Gaussian Covering-Mass Decay and `\label{rem:covering_mass}` Counterexample -/

section GaussianCoveringMass

/-- When `ε ^ 2 ≤ L_z ^ 2 * M^2 * (L_zz + 2 * lam) / (2 * lam)`, the bulk inner radius is at
most half the bulk outer radius: `r_ε ≤ R_ε / 2`. -/
theorem bulkInnerRadius_le_half_bulkOuterRadius {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P₀ : Measure E) {L_z L_zz : ℝ≥0} (hL_pos : 0 < (L_z : ℝ))
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hε_le : ε ^ 2 ≤
      (L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam * ((L_zz : ℝ) + 2 * lam) / (2 * lam)) :
    bulkInnerRadius L_zz lam ε ≤ bulkOuterRadius P₀ L_z lam ε / 2 := by
  have hM_pos : 0 < secondMomentBound P₀ L_z lam := secondMomentBound_pos P₀ hL_pos hlam
  have h2lam_pos : 0 < 2 * lam := by positivity
  have hLzz_pos : 0 < (L_zz : ℝ) + 2 * lam := by positivity
  have hmul : 2 * lam * ε ^ 2 ≤
      (L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam * ((L_zz : ℝ) + 2 * lam) := by
    rw [le_div_iff₀ h2lam_pos] at hε_le
    linarith
  have hR_sq : (bulkOuterRadius P₀ L_z lam ε / 2) ^ 2 =
      (L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam / (2 * lam * ε) := by
    rw [bulkOuterRadius_def, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hM_pos.le,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * ε)]
    ring
  have hsq : bulkInnerRadius L_zz lam ε ^ 2 ≤ (bulkOuterRadius P₀ L_z lam ε / 2) ^ 2 := by
    rw [sq_bulkInnerRadius L_zz hlam.le hε.le, hR_sq, div_le_div_iff₀ hLzz_pos (by positivity)]
    linarith [show ε * (2 * lam * ε) = 2 * lam * ε ^ 2 by ring]
  exact le_of_sq_le_sq hsq (div_nonneg (bulkOuterRadius_pos P₀ hL_pos hlam hε).le zero_le_two)

/-- Sharp exponential boundary upper bound on `coveringMass` for a 1D standard normal
distribution `P₀ = gaussianReal 0 1`: testing the boundary ball
`closedBall R_ε r_ε` gives
`coveringMass P₀ r_ε R_ε ≤ (2 * r_ε / √(2 * π)) * exp (-(L_z^2 * M^2) / (4 * lam * ε))`
whenever `r_ε ≤ R_ε / 2`. -/
theorem coveringMass_gaussianReal_le_exp {L_z L_zz : ℝ≥0} (hL_pos : 0 < (L_z : ℝ))
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hε_le : ε ^ 2 ≤
      (L_z : ℝ) ^ 2 * secondMomentBound (gaussianReal 0 1) L_z lam * ((L_zz : ℝ) + 2 * lam) /
        (2 * lam)) :
    let P₀ : Measure ℝ := gaussianReal 0 1
    let r_ε : ℝ := bulkInnerRadius L_zz lam ε
    let R_ε : ℝ := bulkOuterRadius P₀ L_z lam ε
    coveringMass P₀ r_ε R_ε ≤
      (2 * r_ε / Real.sqrt (2 * Real.pi)) *
        Real.exp (-((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam / (4 * lam * ε))) := by
  intro P₀ r_ε R_ε
  have hr_pos : 0 < r_ε := bulkInnerRadius_pos L_zz hlam hε
  have hR_pos : 0 < R_ε := bulkOuterRadius_pos P₀ hL_pos hlam hε
  have hr_le : r_ε ≤ R_ε / 2 :=
    bulkInnerRadius_le_half_bulkOuterRadius P₀ (L_z := L_z) (L_zz := L_zz) hL_pos hlam hε hε_le
  have hR_mem : R_ε ∈ Metric.closedBall (0 : ℝ) R_ε := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hR_pos.le]
  have hcm_le : coveringMass P₀ r_ε R_ε ≤ P₀.real (Metric.closedBall R_ε r_ε) :=
    coveringMass_le P₀ r_ε R_ε hR_mem
  have hmeas_eq : P₀.real (Metric.closedBall R_ε r_ε) =
      ∫ x in Metric.closedBall R_ε r_ε, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Metric.closedBall R_ε r_ε),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have hM_pos : 0 < secondMomentBound P₀ L_z lam := secondMomentBound_pos P₀ hL_pos hlam
  have hR_sq : (R_ε / 2) ^ 2 / 2 =
      (L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam / (4 * lam * ε) := by
    dsimp [R_ε]
    rw [bulkOuterRadius_def, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hM_pos.le,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * lam * ε)]
    ring
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam / (4 * lam * ε)))
  have hpdf_le : ∀ x ∈ Metric.closedBall R_ε r_ε, gaussianPDFReal 0 1 x ≤ C := by
    intro x hx
    rw [Real.closedBall_eq_Icc] at hx
    have hx_ge : R_ε / 2 ≤ x := by linarith [hx.1, hr_le]
    have hx_sq : (R_ε / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [← hR_sq]
    linarith
  have hint_le : ∫ x in Metric.closedBall R_ε r_ε, gaussianPDFReal 0 1 x ≤
      ∫ _ in Metric.closedBall R_ε r_ε, C :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) measurableSet_closedBall hpdf_le
  have hconst_int : (∫ _ in Metric.closedBall R_ε r_ε, C) =
      (2 * r_ε / Real.sqrt (2 * Real.pi)) *
        Real.exp (-((L_z : ℝ) ^ 2 * secondMomentBound P₀ L_z lam / (4 * lam * ε))) := by
    rw [setIntegral_const, smul_eq_mul, Real.closedBall_eq_Icc, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hlen : (R_ε + r_ε) - (R_ε - r_ε) = 2 * r_ε := by ring
    rw [hlen]
    dsimp [C]
    ring
  exact hcm_le.trans (hmeas_eq.trans_le (hint_le.trans_eq hconst_int))

/-- Compiling counterexample for `\label{rem:covering_mass}` (`arXiv:2609.31363v1`,
`main.tex:1723-1727`): on standard normal `P₀ = gaussianReal 0 1` in dimension `m = 1` with
`L_z = 1`, `L_zz = 6`, `lam = 1` (`HasPositiveDensity P₀ volume`,
`secondMomentBound P₀ 1 1 = 5 / 2`), `coveringMass` violates the claimed `Ω(ε ^ (1 / 2))` lower
bound and decays exponentially as `(2 * r_ε / √(2 * π)) * exp (-(5 / (8 * ε)))` for all
`0 < ε` with `ε ^ 2 ≤ 10`. -/
theorem rem_covering_mass_omega_counterexample :
    let P₀ : Measure ℝ := gaussianReal 0 1
    HasPositiveDensity P₀ volume ∧
      secondMomentBound P₀ 1 1 = 5 / 2 ∧
      (∀ (c : ℝ) (_ : 0 < c) (ε₀ : ℝ) (_ : 0 < ε₀), ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        coveringMass P₀ (bulkInnerRadius 6 1 ε) (bulkOuterRadius P₀ 1 1 ε) <
          c * ε ^ ((Module.finrank ℝ ℝ : ℝ) / 2)) ∧
      (∀ ⦃ε : ℝ⦄, 0 < ε → ε ^ 2 ≤ 10 →
        coveringMass P₀ (bulkInnerRadius 6 1 ε) (bulkOuterRadius P₀ 1 1 ε) ≤
          (2 * bulkInnerRadius 6 1 ε / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(5 / (8 * ε)))) := by
  intro P₀
  have hP₀ : HasPositiveDensity P₀ volume := by
    refine ⟨inferInstance, ?_, ProbabilityTheory.gaussianPDF 0 1,
      ProbabilityTheory.measurable_gaussianPDF 0 1,
      fun z ↦ ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero z, ?_⟩
    · simpa [P₀] using ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)
    · exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hint_sq : ∫ z : ℝ, ‖z‖ ^ 2 ∂P₀ = 1 := by
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal] at hvar
    simpa [P₀, Real.norm_eq_abs, sq_abs] using hvar
  have hM_eq : secondMomentBound P₀ 1 1 = 5 / 2 := by
    rw [secondMomentBound_def, hint_sq]
    norm_num
  refine ⟨hP₀, hM_eq, fun c hc ε₀ hε₀ ↦ ?_, fun ε hε hε_le ↦ ?_⟩
  · obtain ⟨ε₁, hε₁_pos, hlt⟩ :=
      coveringMass_bulk_lt_mul_rpow_half hP₀ (by simp)
        (L_z := 1) (L_zz := 6) one_pos (lam := 1) one_pos hc
    let ε : ℝ := min ε₁ ε₀ / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt₁ : ε < ε₁ := by
      calc min ε₁ ε₀ / 2 ≤ ε₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        _ < ε₁ := by linarith
    have hε_lt₀ : ε < ε₀ := by
      calc min ε₁ ε₀ / 2 ≤ ε₀ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ < ε₀ := by linarith
    exact ⟨ε, ⟨hε_pos, hε_lt₀⟩, hlt hε_pos hε_lt₁⟩
  · have hε_le' : ε ^ 2 ≤
        ((1 : ℝ≥0) : ℝ) ^ 2 * secondMomentBound P₀ 1 1 * (((6 : ℝ≥0) : ℝ) + 2 * 1) / (2 * 1) := by
      rw [hM_eq]
      norm_num
      exact hε_le
    have hexp :=
      coveringMass_gaussianReal_le_exp (L_z := 1) (L_zz := 6) one_pos one_pos hε hε_le'
    have hrew : ((1 : ℝ≥0) : ℝ) ^ 2 * secondMomentBound P₀ 1 1 / (4 * 1 * ε) = 5 / (8 * ε) := by
      rw [hM_eq, NNReal.coe_one]
      ring
    dsimp only at hexp
    rw [hrew] at hexp
    exact hexp

end GaussianCoveringMass

/-! ### 6. Smooth Test Loss and Concrete Non-Vacuity Witness -/

section TestLoss

/-- Smooth bounded nonconvex 1D test function `u ↦ (1 + u ^ 2)⁻¹` used in `\label{rem:mpa_vs_pa}`
and concrete non-vacuity checks. -/
def paVsMpaPsi (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

@[simp] theorem paVsMpaPsi_apply (u : ℝ) : paVsMpaPsi u = (1 + u ^ 2)⁻¹ := rfl

private lemma one_add_sq_pos' (u : ℝ) : 0 < 1 + u ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)

/-- Derivative formula for `paVsMpaPsi`. -/
theorem hasDerivAt_paVsMpaPsi (u : ℝ) :
    HasDerivAt paVsMpaPsi (-2 * u / (1 + u ^ 2) ^ 2) u :=
  (((hasDerivAt_pow 2 u).const_add 1).inv (one_add_sq_pos' u).ne').congr_deriv (by norm_num)

/-- Global real analyticity of `paVsMpaPsi`. -/
theorem paVsMpaPsi_analytic : AnalyticOnNhd ℝ paVsMpaPsi Set.univ :=
  (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).inv fun x _ ↦ (one_add_sq_pos' x).ne'

/-- Global `1`-Lipschitzness of `paVsMpaPsi`. -/
theorem paVsMpaPsi_lipschitz : LipschitzWith 1 paVsMpaPsi := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hasDerivAt_paVsMpaPsi u).differentiableAt)
    fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    (hasDerivAt_paVsMpaPsi u).deriv, abs_div, abs_of_pos (pow_pos (one_add_sq_pos' u) 2)]
  refine (div_le_one (pow_pos (one_add_sq_pos' u) 2)).2 ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]

private lemma hasDerivAt_deriv_paVsMpaPsi (u : ℝ) :
    HasDerivAt (deriv paVsMpaPsi) ((6 * u ^ 2 - 2) / (1 + u ^ 2) ^ 3) u := by
  have heq : deriv paVsMpaPsi = fun x : ℝ ↦ -2 * x / (1 + x ^ 2) ^ 2 :=
    funext fun x ↦ (hasDerivAt_paVsMpaPsi x).deriv
  rw [heq]
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) u :=
    ((hasDerivAt_id u).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) (4 * u * (1 + u ^ 2)) u :=
    (((hasDerivAt_pow 2 u).const_add 1).pow 2).congr_deriv (by norm_num; ring)
  exact (hnum.div hden (pow_pos (one_add_sq_pos' u) 2).ne').congr_deriv
    (by field_simp [(one_add_sq_pos' u).ne']; ring)

/-- Global `6`-Lipschitzness of `deriv paVsMpaPsi`. -/
theorem deriv_paVsMpaPsi_lipschitz : LipschitzWith 6 (deriv paVsMpaPsi) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_deriv_paVsMpaPsi u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
    (hasDerivAt_deriv_paVsMpaPsi u).deriv, abs_div, abs_of_pos (pow_pos (one_add_sq_pos' u) 3)]
  refine (div_le_iff₀ (pow_pos (one_add_sq_pos' u) 3)).2 ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

end TestLoss

section NonVacuity

/-- Concrete non-vacuity witness: on `ℝ` with standard normal distribution `gaussianReal 0 1`
(respecting Lebesgue `volume`), nonconvex smooth loss `paVsMpaPsi`, `L_z = 1`, `L_zz = 6`,
`lam = 1`, `η = 1 / 10`, `ε = 1`, and `K = R = 2`, all hypotheses of `HasPositiveDensity`,
`mpa_global_optimality`, `exactMpa_global_optimality`, `mpa_sample_complexity`,
`exactMpa_sample_complexity`, and `coveringMass_le_pow_finrank` hold jointly. -/
theorem mpaGlobalOptimality_nonvacuity_witness :
    let P₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let f_loss : ℝ → ℝ := paVsMpaPsi
    HasPositiveDensity P₀ volume ∧ LipschitzWith 1 f_loss ∧ IsGradientLipschitz f_loss 6 ∧
      Differentiable ℝ f_loss ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 10 ∧
      (1 / 10 : ℝ) < 2 / ((6 : ℝ) + 2 * 1) ∧
      0 < coveringMass P₀ (bulkInnerRadius 6 1 1) (bulkOuterRadius P₀ 1 1 1) ∧
      coveringMass P₀ (bulkInnerRadius 6 1 1) (bulkOuterRadius P₀ 1 1 1) ≤
        (2 * bulkInnerRadius 6 1 1 / bulkOuterRadius P₀ 1 1 1) ^ Module.finrank ℝ ℝ ∧
      (∀ (B : ℕ) [NeZero B],
        1 - mpaFailureProb P₀ 1 6 1 1 B ≤
          (Measure.pi fun _ : Fin B ↦ P₀).real { Z : Fin B → ℝ |
            adversarialError f_loss
              (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure ℝ) 1
              (mpaBatchMap f_loss 1 (1 / 10) 2 2 Z) ≤ 1 }) ∧
      (∀ (B : ℕ) [NeZero B],
        1 - mpaFailureProb P₀ 1 6 1 1 B ≤
          (Measure.pi fun _ : Fin B ↦ P₀).real { Z : Fin B → ℝ |
            adversarialError f_loss
              (TauCeti.Probability.empiricalMeasureOfFintype Z : Measure ℝ) 1
              (exactMpaBatchMap f_loss 1 (1 / 10) 2 Z) ≤ 1 }) := by
  intro P₀ f_loss
  have hP₀ : HasPositiveDensity P₀ volume := by
    refine ⟨inferInstance, ?_, ProbabilityTheory.gaussianPDF 0 1,
      ProbabilityTheory.measurable_gaussianPDF 0 1,
      fun z ↦ ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero z, ?_⟩
    · simpa [P₀] using ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)
    · exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hf_diff : Differentiable ℝ f_loss := fun u ↦ (hasDerivAt_paVsMpaPsi u).differentiableAt
  have hf_smooth : IsGradientLipschitz f_loss 6 := by
    rw [isGradientLipschitz_iff]
    have hgrad : gradient f_loss = deriv paVsMpaPsi := funext fun x ↦ by
      dsimp [f_loss]; exact gradient_eq_deriv'
    rw [hgrad]
    exact deriv_paVsMpaPsi_lipschitz
  have hr_pos := bulkInnerRadius_pos 6 one_pos one_pos
  have hR_pos := bulkOuterRadius_pos P₀ (L_z := 1) one_pos one_pos one_pos
  refine ⟨hP₀, paVsMpaPsi_lipschitz, hf_smooth, hf_diff, one_pos, by norm_num, by norm_num,
    coveringMass_pos hP₀ hr_pos hR_pos.le, coveringMass_le_pow_finrank hP₀ hr_pos hR_pos,
    fun B _ ↦ ?_, fun B _ ↦ ?_⟩
  · exact (mpa_global_optimality paVsMpaPsi_lipschitz hf_smooth hf_diff
      one_pos one_pos (by norm_num) (by norm_num) one_pos 2 2 hP₀).2
  · exact (exactMpa_global_optimality paVsMpaPsi_lipschitz hf_smooth hf_diff
      one_pos one_pos (by norm_num) (by norm_num) one_pos 2 hP₀).2

end NonVacuity

end Papers.arxiv_2609_31363

end
