module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25440.KuratowskiDragon
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Tagged Point Process Convergence to Scaled Dragon Curves

This module formalizes Section 3 and Theorem 3 of Marcus Michelen and Oren Yakir,
*"Dragon curves in Littlewood roots"* (`arXiv:2606.25440`), proving that the multiplicity-weighted
tagged root point processes
$$
  \sum_{\alpha \in \mathcal{Z}(F_n)} \mathrm{mult}_{F_n}(\alpha)\,
    \delta_{(\alpha, \overline{T_{n, \alpha}(R_n)})}
  \quad\text{and}\quad
  \sum_{\alpha \in \mathcal{Z}(F)} \mathrm{mult}_{F}(\alpha)\,
    \delta_{(\alpha, \mathcal{D}_\alpha)}
$$
on the locally compact Polish space $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$ define random
elements of `MeasureTheory.LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 ×
TopologicalSpace.NonemptyChabautyCloseds ℂ)` under `ProbabilityTheory.rademacherMeasure` that
converge almost surely in the vague topology (`ae_tendsto_taggedRootProcessLocallyFinite`,
`ae_tendstoVaguely_taggedRootProcess`) and hence converge in distribution as random locally finite
measures (`tendstoInDistribution_taggedRootProcess`).

## Main declarations

* `Papers.arxiv_2606_25440.taggedRootProcessPoly`,
  `Papers.arxiv_2606_25440.taggedRootProcessSeries`: multiplicity-weighted Radon point processes
  on $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$.
* `Papers.arxiv_2606_25440.taggedRootProcessPolyLocallyFinite`,
  `Papers.arxiv_2606_25440.taggedRootProcessSeriesLocallyFinite`,
  `Papers.arxiv_2606_25440.measurable_taggedRootProcessPolyLocallyFinite`: bundled
  `MeasureTheory.LocallyFiniteMeasure` carriers equipped with the vague topology and Borel–Giry
  measurable structure.
* `Papers.arxiv_2606_25440.ae_tendsto_integral_compactlySupported_taggedRootProcess`,
  `Papers.arxiv_2606_25440.ae_tendstoVaguely_taggedRootProcess`,
  `Papers.arxiv_2606_25440.ae_tendsto_taggedRootProcessLocallyFinite`: almost sure vague
  convergence of the coupled tagged root point processes.
* `Papers.arxiv_2606_25440.tendstoInDistribution_taggedRootProcess`,
  `Papers.arxiv_2606_25440.tendstoInDistribution_integral_taggedRootProcess`: Theorem 3,
  establishing process-level convergence in distribution in the vague topology on
  `LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 × NonemptyChabautyCloseds ℂ)` as well as 1D
  convergence in distribution of all $C_c$ linear functionals.

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Theorem `\label{thm:tagged_point_process_convergence}` and Notation (`main.tex:336–342, 354`):
    `taggedRootProcessPoly`, `taggedRootProcessSeries`,
    `taggedRootProcessPolyLocallyFinite`, `taggedRootProcessSeriesLocallyFinite`,
    `tendstoInDistribution_taggedRootProcess`.
  - Section 3, Eqs. `\eqref{eq:vague_convergence_of_pp_what_we_need_to_show}` and
    `\eqref{eq:almost_sure_convergence_for_pp_test_functions}` (`main.tex:609–685`):
    `ae_tendsto_integral_compactlySupported_taggedRootProcess`,
    `ae_tendstoVaguely_taggedRootProcess`, `ae_tendsto_taggedRootProcessLocallyFinite`,
    `tendstoInDistribution_integral_taggedRootProcess`.

## Formalization Notes

See `Papers/arxiv_2606_25440/KuratowskiDragon.lean` and `README.md#formalization-notes` for
the relative-closure discussion of $R_n = R(F_n)$ in $\mathbb{D}$ vs. $\mathbf{CL}(\mathbb{C})$.
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

local instance instLocallyCompactSpaceUnitBall :
    LocallyCompactSpace (Metric.ball (0 : ℂ) 1) :=
  Metric.isOpen_ball.locallyCompactSpace

/-! ### 1. Multiplicity-Weighted Tagged Root Point Processes and Local Finiteness -/

/-- The multiplicity-weighted tagged root point process of the degree-$n$ Littlewood polynomial
$F_n(z)$ on $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$ (`main.tex:336–342, 354`):
$\sum_{\alpha \in \mathbb{D},\, F_n(\alpha) = 0} \mathrm{mult}_{F_n}(\alpha)\,
\delta_{(\alpha, \overline{T_{n,\alpha}(R_n)})}$. -/
noncomputable def taggedRootProcessPoly (n : ℕ) (c : ℕ → Bool) :
    MeasureTheory.Measure
      (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ) :=
  MeasureTheory.Measure.sum
    fun α : {z : Metric.ball (0 : ℂ) 1 // littlewoodPolyEval n c (z : ℂ) = 0} ↦
      (analyticOrderNatAt (littlewoodPolyEval n c) (α.1 : ℂ) : ℝ≥0∞) •
        MeasureTheory.Measure.dirac (α.1, closedMagnifyExtensionRootSet n c (α.1 : ℂ))

/-- Definitional unfolding of `taggedRootProcessPoly`. -/
theorem taggedRootProcessPoly_def (n : ℕ) (c : ℕ → Bool) :
    taggedRootProcessPoly n c =
      MeasureTheory.Measure.sum
        fun α : {z : Metric.ball (0 : ℂ) 1 // littlewoodPolyEval n c (z : ℂ) = 0} ↦
          (analyticOrderNatAt (littlewoodPolyEval n c) (α.1 : ℂ) : ℝ≥0∞) •
            MeasureTheory.Measure.dirac (α.1, closedMagnifyExtensionRootSet n c (α.1 : ℂ)) := by
  rfl

/-- The multiplicity-weighted limiting tagged root point process of the Littlewood power series
$F(z)$ on $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$ (`main.tex:336–342, 354`):
$\sum_{\alpha \in \mathbb{D},\, F(\alpha) = 0} \mathrm{mult}_{F}(\alpha)\,
\delta_{(\alpha, \mathcal{D}_\alpha)}$. -/
noncomputable def taggedRootProcessSeries (c : ℕ → Bool) :
    MeasureTheory.Measure
      (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ) :=
  MeasureTheory.Measure.sum
    fun α : {z : Metric.ball (0 : ℂ) 1 // littlewoodSeriesEval c (z : ℂ) = 0} ↦
      (analyticOrderNatAt (littlewoodSeriesEval c) (α.1 : ℂ) : ℝ≥0∞) •
        MeasureTheory.Measure.dirac
          (α.1, TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
            (scaledDragonCurve (α := (α.1 : ℂ)) c (by
              have h := α.1.2
              rwa [Metric.mem_ball, dist_zero_right] at h)))

/-- Definitional unfolding of `taggedRootProcessSeries`. -/
theorem taggedRootProcessSeries_def (c : ℕ → Bool) :
    taggedRootProcessSeries c =
      MeasureTheory.Measure.sum
        fun α : {z : Metric.ball (0 : ℂ) 1 // littlewoodSeriesEval c (z : ℂ) = 0} ↦
          (analyticOrderNatAt (littlewoodSeriesEval c) (α.1 : ℂ) : ℝ≥0∞) •
            MeasureTheory.Measure.dirac
              (α.1, TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
                (scaledDragonCurve (α := (α.1 : ℂ)) c (by
                  have h := α.1.2
                  rwa [Metric.mem_ball, dist_zero_right] at h))) := by
  rfl

private lemma countable_roots_in_unitBall {f : ℂ → ℂ}
    (hf_fin : ∀ {K : Set ℂ}, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 → {z ∈ K | f z = 0}.Finite) :
    Countable {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} := by
  let S : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0}
  have hS_sub : S ⊆ ⋃ k : ℕ, {z ∈ Metric.closedBall (0 : ℂ) (1 - 1 / ((k : ℝ) + 2)) | f z = 0} := by
    intro z ⟨hzD, hfz⟩
    have hz1 : ‖z‖ < 1 := by
      rwa [Metric.mem_ball, dist_zero_right] at hzD
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖z‖))
    refine mem_iUnion.mpr ⟨k, ?_, hfz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpos1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hpos2 : 0 < (k : ℝ) + 2 := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 - ‖z‖ := by
      rw [div_lt_iff₀ hpos2]
      have hmul : 1 < (k : ℝ) * (1 - ‖z‖) := (div_lt_iff₀ hpos1).mp hk
      have hexpand : ((k : ℝ) + 2) * (1 - ‖z‖) = (k : ℝ) * (1 - ‖z‖) + 2 * (1 - ‖z‖) := by ring
      linarith
    linarith
  have hS_cnt : S.Countable := by
    refine Set.Countable.mono hS_sub (Set.countable_iUnion fun k ↦ ?_)
    have hr1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact (hf_fin (isCompact_closedBall _ _) (Metric.closedBall_subset_ball hr1)).countable
  have : Countable S := hS_cnt.to_subtype
  let inj : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} → S :=
    fun α ↦ ⟨(α.1 : ℂ), α.1.2, α.2⟩
  have hinj : Function.Injective inj := fun a b hab ↦
    Subtype.ext (Subtype.ext (congr_arg (Subtype.val : S → ℂ) hab))
  exact hinj.countable

private lemma isFiniteMeasureOnCompacts_sum_smul_dirac_roots {f : ℂ → ℂ}
    (hf_fin : ∀ {K : Set ℂ}, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 → {z ∈ K | f z = 0}.Finite)
    (mult : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} → ℕ)
    (tag : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} →
      TopologicalSpace.NonemptyChabautyCloseds ℂ) :
    IsFiniteMeasureOnCompacts
      (MeasureTheory.Measure.sum
        fun α : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} ↦
          (mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) := by
  classical
  refine ⟨fun C hC ↦ ?_⟩
  let K : Set ℂ := (Subtype.val ∘ Prod.fst) '' C
  have hK : IsCompact K := hC.image (continuous_subtype_val.comp continuous_fst)
  have hKD : K ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2
  have hZ_fin : {z ∈ K | f z = 0}.Finite := hf_fin hK hKD
  let I := {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0}
  have hI_sub_fin : {α : I | (α.1 : ℂ) ∈ K}.Finite :=
    Set.Finite.subset
      (hZ_fin.preimage (f := fun α : I ↦ (α.1 : ℂ))
        fun _ _ _ _ hab ↦ Subtype.ext (Subtype.ext hab))
      fun α hα ↦ ⟨hα, α.2⟩
  let F : Finset I := hI_sub_fin.toFinset
  have hC_meas : MeasurableSet C := hC.isClosed.measurableSet
  rw [MeasureTheory.Measure.sum_apply _ hC_meas]
  have htsum :
      (∑' α : I, ((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) C) =
        ∑ α ∈ F, ((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) C := by
    refine tsum_eq_sum fun α hαF ↦ ?_
    rw [smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ hC_meas]
    have h0 : C.indicator 1 (α.1, tag α) = (0 : ℝ≥0∞) := by
      refine Set.indicator_of_notMem (fun hmemC ↦ hαF ?_) _
      exact hI_sub_fin.mem_toFinset.mpr ⟨(α.1, tag α), hmemC, rfl⟩
    rw [h0, mul_zero]
  rw [htsum]
  calc
    (∑ α ∈ F, ((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) C)
      ≤ ∑ α ∈ F, (mult α : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [smul_apply, smul_eq_mul,
            MeasureTheory.Measure.dirac_apply' _ hC_meas]
          by_cases h : (α.1, tag α) ∈ C <;> simp [h]
    _ = ((∑ α ∈ F, mult α : ℕ) : ℝ≥0∞) := (Nat.cast_sum F mult).symm
    _ < ⊤ := ENNReal.natCast_lt_top _

/-- Every polynomial tagged root process `taggedRootProcessPoly n c` is finite on compact subsets
of $\mathbb{D} \times \mathbf{CL}(\mathbb{C})$ (i.e., a Radon measure). -/
instance instIsFiniteMeasureOnCompactsTaggedRootProcessPoly (n : ℕ) (c : ℕ → Bool) :
    IsFiniteMeasureOnCompacts (taggedRootProcessPoly n c) := by
  rw [taggedRootProcessPoly_def]
  exact isFiniteMeasureOnCompacts_sum_smul_dirac_roots
    (fun hK _ ↦ finite_zeros_littlewoodPolyEval n c hK)
    (fun α ↦ analyticOrderNatAt (littlewoodPolyEval n c) (α.1 : ℂ))
    (fun α ↦ closedMagnifyExtensionRootSet n c (α.1 : ℂ))

/-- Every series tagged root process `taggedRootProcessSeries c` is finite on compact subsets of
$\mathbb{D} \times \mathbf{CL}(\mathbb{C})$ (i.e., a Radon measure). -/
instance instIsFiniteMeasureOnCompactsTaggedRootProcessSeries (c : ℕ → Bool) :
    IsFiniteMeasureOnCompacts (taggedRootProcessSeries c) := by
  rw [taggedRootProcessSeries_def]
  exact isFiniteMeasureOnCompacts_sum_smul_dirac_roots
    (fun hK hKD ↦ finite_zeros_littlewoodSeriesEval c hK hKD)
    (fun α ↦ analyticOrderNatAt (littlewoodSeriesEval c) (α.1 : ℂ))
    (fun α ↦ TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
      (scaledDragonCurve (α := (α.1 : ℂ)) c (by
        have h := α.1.2
        rwa [Metric.mem_ball, dist_zero_right] at h)))

/-- Every polynomial tagged root process `taggedRootProcessPoly n c` is a locally finite measure on
$\mathbb{D} \times \mathbf{CL}(\mathbb{C})$. -/
instance instIsLocallyFiniteMeasureTaggedRootProcessPoly (n : ℕ) (c : ℕ → Bool) :
    IsLocallyFiniteMeasure (taggedRootProcessPoly n c) :=
  inferInstance

/-- Every series tagged root process `taggedRootProcessSeries c` is a locally finite measure on
$\mathbb{D} \times \mathbf{CL}(\mathbb{C})$. -/
instance instIsLocallyFiniteMeasureTaggedRootProcessSeries (c : ℕ → Bool) :
    IsLocallyFiniteMeasure (taggedRootProcessSeries c) :=
  inferInstance

/-- The degree-$n$ polynomial tagged root point process bundled in
`MeasureTheory.LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 × NonemptyChabautyCloseds ℂ)` equipped
with the vague topology. -/
noncomputable def taggedRootProcessPolyLocallyFinite (n : ℕ) (c : ℕ → Bool) :
    MeasureTheory.LocallyFiniteMeasure
      (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ) :=
  ⟨taggedRootProcessPoly n c, inferInstance⟩

/-- Definitional unfolding of `taggedRootProcessPolyLocallyFinite`. -/
theorem taggedRootProcessPolyLocallyFinite_def (n : ℕ) (c : ℕ → Bool) :
    taggedRootProcessPolyLocallyFinite n c = ⟨taggedRootProcessPoly n c, inferInstance⟩ := by
  rfl

@[simp, grind =]
theorem coe_taggedRootProcessPolyLocallyFinite (n : ℕ) (c : ℕ → Bool) :
    (taggedRootProcessPolyLocallyFinite n c :
      MeasureTheory.Measure
        (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ)) =
      taggedRootProcessPoly n c := by
  rfl

/-- The limiting series tagged root point process bundled in
`MeasureTheory.LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 × NonemptyChabautyCloseds ℂ)` equipped
with the vague topology. -/
noncomputable def taggedRootProcessSeriesLocallyFinite (c : ℕ → Bool) :
    MeasureTheory.LocallyFiniteMeasure
      (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ) :=
  ⟨taggedRootProcessSeries c, inferInstance⟩

/-- Definitional unfolding of `taggedRootProcessSeriesLocallyFinite`. -/
theorem taggedRootProcessSeriesLocallyFinite_def (c : ℕ → Bool) :
    taggedRootProcessSeriesLocallyFinite c = ⟨taggedRootProcessSeries c, inferInstance⟩ := by
  rfl

@[simp, grind =]
theorem coe_taggedRootProcessSeriesLocallyFinite (c : ℕ → Bool) :
    (taggedRootProcessSeriesLocallyFinite c :
      MeasureTheory.Measure
        (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ)) =
      taggedRootProcessSeries c := by
  rfl

/-! ### 2. Measurability and Multiplicity-Weighted Integral Reductions -/

private lemma taggedRootProcessPoly_congr_prefix {n : ℕ} {c₁ c₂ : ℕ → Bool}
    (h : ∀ k ≤ n, c₁ k = c₂ k) :
    taggedRootProcessPoly n c₁ = taggedRootProcessPoly n c₂ := by
  have hpoly : littlewoodPolyEval n c₁ = littlewoodPolyEval n c₂ := by
    funext z
    rw [littlewoodPolyEval_apply, littlewoodPolyEval_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hext : extensionRootSet n c₁ = extensionRootSet n c₂ := by
    ext z
    change (z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ f, littlewoodExtensionEval n c₁ f z = 0) ↔
      (z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ f, littlewoodExtensionEval n c₂ f z = 0)
    simp only [littlewoodExtensionEval_apply, hpoly]
  have hmag : closedMagnifyExtensionRootSet n c₁ = closedMagnifyExtensionRootSet n c₂ := by
    funext ξ
    apply SetLike.coe_injective
    simp [hext]
  rw [taggedRootProcessPoly_def, taggedRootProcessPoly_def, hpoly, hmag]

/-- For every degree $n \in \mathbb{N}$, `taggedRootProcessPolyLocallyFinite n` is Borel measurable
with respect to the vague topology on `LocallyFiniteMeasure`. -/
theorem measurable_taggedRootProcessPolyLocallyFinite (n : ℕ) :
    Measurable (taggedRootProcessPolyLocallyFinite n) := by
  let proj : (ℕ → Bool) → (Fin (n + 1) → Bool) := fun c k ↦ c k.1
  let extSign : (Fin (n + 1) → Bool) → (ℕ → Bool) := fun p k ↦
    if hk : k < n + 1 then p ⟨k, hk⟩ else false
  let φ : (Fin (n + 1) → Bool) →
      MeasureTheory.LocallyFiniteMeasure
        (Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ) :=
    fun p ↦ taggedRootProcessPolyLocallyFinite n (extSign p)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  have hφ : Measurable φ := Measurable.of_discrete
  have heq : taggedRootProcessPolyLocallyFinite n = φ ∘ proj := by
    funext c
    dsimp only [Function.comp_apply, φ, proj, extSign]
    refine MeasureTheory.LocallyFiniteMeasure.toMeasure_injective ?_
    simp only [coe_taggedRootProcessPolyLocallyFinite]
    refine taggedRootProcessPoly_congr_prefix fun k hk ↦ ?_
    have hlt : k < n + 1 := Nat.lt_succ_of_le hk
    simp [hlt]
  rw [heq]
  exact hφ.comp hproj

private lemma measurable_integral_taggedRootProcessPoly (n : ℕ)
    (g : C_c(Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ, ℝ)) :
    Measurable fun c : ℕ → Bool ↦ ∫ x, g x ∂taggedRootProcessPoly n c :=
  (MeasureTheory.LocallyFiniteMeasure.continuous_integral g).measurable.comp
    (measurable_taggedRootProcessPolyLocallyFinite n)

private lemma integral_sum_smul_dirac_of_root_enum {f : ℂ → ℂ}
    (hf_fin : ∀ {K : Set ℂ}, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 → {z ∈ K | f z = 0}.Finite)
    (mult : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} → ℕ)
    (tag : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} →
      TopologicalSpace.NonemptyChabautyCloseds ℂ)
    (g : C_c(Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ, ℝ))
    {U : Set ℂ} (hUD : U ⊆ Metric.ball (0 : ℂ) 1)
    (hsuppU : ((Subtype.val ∘ Prod.fst) '' tsupport g) ⊆ U)
    {m : ℕ} {β : Fin m → ℂ} (hβ_inj : Function.Injective β)
    (hβ_range : Set.range β = U ∩ {z | f z = 0}) :
    (∫ x, g x ∂MeasureTheory.Measure.sum
      (fun α : {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0} ↦
        (mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α))) =
      ∑ i : Fin m,
        (mult ⟨⟨β i, hUD ((hβ_range ▸ mem_range_self i).1)⟩,
          (hβ_range ▸ mem_range_self i).2⟩ : ℝ) *
        g (⟨β i, hUD ((hβ_range ▸ mem_range_self i).1)⟩,
          tag ⟨⟨β i, hUD ((hβ_range ▸ mem_range_self i).1)⟩,
            (hβ_range ▸ mem_range_self i).2⟩) := by
  classical
  let I := {z : Metric.ball (0 : ℂ) 1 // f (z : ℂ) = 0}
  have : Countable I := countable_roots_in_unitBall hf_fin
  let emb : Fin m → I := fun i ↦
    ⟨⟨β i, hUD ((hβ_range ▸ mem_range_self i).1)⟩, (hβ_range ▸ mem_range_self i).2⟩
  have hemb_inj : Function.Injective emb := fun i j hij ↦
    hβ_inj (congr_arg (fun α : I ↦ (α.1 : ℂ)) hij)
  let F : Finset I := Finset.univ.image emb
  have hvanish : ∀ α : I, α ∉ F → g (α.1, tag α) = 0 := by
    intro α hαF
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hzU : (α.1 : ℂ) ∈ U := hsuppU ⟨(α.1, tag α), hmem, rfl⟩
    have hz_in : (α.1 : ℂ) ∈ Set.range β := hβ_range.symm ▸ ⟨hzU, α.2⟩
    obtain ⟨i, hi⟩ := hz_in
    have hα_eq : α = emb i := Subtype.ext (Subtype.ext hi.symm)
    exact hαF (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hα_eq.symm⟩)
  have hg_sm : StronglyMeasurable g := g.continuous.measurable.stronglyMeasurable
  have hgnorm_sm : StronglyMeasurable fun x ↦ ‖g x‖ := hg_sm.norm
  have hdirac_int : ∀ α : I,
      Integrable g ((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) := fun α ↦ by
    have : IsFiniteMeasure ((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) :=
      MeasureTheory.Measure.smul_finite _ (ENNReal.natCast_ne_top (mult α))
    exact g.toBoundedContinuousFunction.integrable _
  have hnorm_sum : Summable fun α : I ↦
      ∫ x, ‖g x‖ ∂((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) := by
    refine summable_of_ne_finset_zero (s := F) fun α hαF ↦ ?_
    rw [integral_smul_measure, integral_dirac' (fun x ↦ ‖g x‖) (α.1, tag α) hgnorm_sm,
      hvanish α hαF, norm_zero, smul_zero]
  have hint : Integrable g
      (MeasureTheory.Measure.sum fun α : I ↦
        (mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α)) :=
    integrable_sum_measure hdirac_int hnorm_sum
  rw [integral_sum_measure hint]
  have hcongr :
      (fun α : I ↦ ∫ x, g x ∂((mult α : ℝ≥0∞) • MeasureTheory.Measure.dirac (α.1, tag α))) =
        fun α : I ↦ (mult α : ℝ) * g (α.1, tag α) :=
    funext fun α ↦ by
      rw [integral_smul_measure, ENNReal.toReal_natCast, integral_dirac' g (α.1, tag α) hg_sm,
        smul_eq_mul]
  rw [hcongr, tsum_eq_sum fun α hαF ↦ by rw [hvanish α hαF, mul_zero]]
  exact Finset.sum_image fun i _ j _ hij ↦ hemb_inj hij

private lemma tendsto_integral_taggedRootProcess_of_regular {c : ℕ → Bool}
    (hnd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      littlewoodSeriesEval c z = 0 → deriv (littlewoodSeriesEval c) z ≠ 0)
    (hgood : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 → ∃ κ > 0, IsKappaGood K κ c)
    (g : C_c(Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ, ℝ)) :
    Tendsto (fun n ↦ ∫ x, g x ∂taggedRootProcessPoly n c) atTop
      (𝓝 (∫ x, g x ∂taggedRootProcessSeries c)) := by
  let K : Set ℂ := (Subtype.val ∘ Prod.fst) '' tsupport g
  have hK : IsCompact K := g.hasCompactSupport.image (continuous_subtype_val.comp continuous_fst)
  have hKD : K ⊆ Metric.ball (0 : ℂ) 1 := by rintro _ ⟨x, -, rfl⟩; exact x.1.2
  obtain ⟨U, _, hKU, _, hclU_sub_D, hU_zeros, m, α, α_n, hα_inj, hα_range, hα_mult, h_enum_U, _,
    hα_tend⟩ := exists_root_labeling_on_compact_of_no_double_roots hnd hK hKD
  have hUD : U ⊆ Metric.ball (0 : ℂ) 1 := subset_closure.trans hclU_sub_D
  have hα_range_U : Set.range α = U ∩ {z | littlewoodSeriesEval c z = 0} :=
    hα_range.trans hU_zeros
  rw [taggedRootProcessSeries_def,
    integral_sum_smul_dirac_of_root_enum (fun hL hLD ↦ finite_zeros_littlewoodSeriesEval c hL hLD)
      (fun w ↦ analyticOrderNatAt (littlewoodSeriesEval c) (w.1 : ℂ))
      (fun w ↦ TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
        (scaledDragonCurve (α := (w.1 : ℂ)) c (by
          have h := w.1.2
          rwa [Metric.mem_ball, dist_zero_right] at h)))
      g hUD hKU hα_inj hα_range_U]
  have hser_ones :
      (∑ i : Fin m,
        (analyticOrderNatAt (littlewoodSeriesEval c) (α i) : ℝ) *
          g (⟨α i, hUD ((hα_range_U ▸ mem_range_self i).1)⟩,
            TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
              (scaledDragonCurve (α := α i) c (by
                have h := hUD ((hα_range_U ▸ mem_range_self i).1)
                rwa [Metric.mem_ball, dist_zero_right] at h)))) =
      ∑ i : Fin m,
        g (⟨α i, hUD ((hα_range_U ▸ mem_range_self i).1)⟩,
          TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
            (scaledDragonCurve (α := α i) c (by
              have h := hUD ((hα_range_U ▸ mem_range_self i).1)
              rwa [Metric.mem_ball, dist_zero_right] at h))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hα_mult i, Nat.cast_one, one_mul]
  dsimp only
  rw [hser_ones]
  have hα_mem : ∀ i : Fin m, α i ∈ K ∩ {z | littlewoodSeriesEval c z = 0} := fun i ↦
    hα_range ▸ mem_range_self i
  have hα_ball : ∀ i : Fin m, α i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hKD (hα_mem i).1
  have hα_norm : ∀ i : Fin m, ‖α i‖ < 1 := fun i ↦ by
    have h := hα_ball i; rwa [Metric.mem_ball, dist_zero_right] at h
  classical
  let z_n : ℕ → Fin m → Metric.ball (0 : ℂ) 1 := fun n i ↦
    if h : α_n n i ∈ Metric.ball (0 : ℂ) 1 then ⟨α_n n i, h⟩ else ⟨α i, hα_ball i⟩
  have hpoly_eq : ∀ᶠ n in atTop,
      (∫ x, g x ∂taggedRootProcessPoly n c) =
        ∑ i : Fin m, g (z_n n i, closedMagnifyExtensionRootSet n c (α_n n i)) := by
    filter_upwards [h_enum_U] with n ⟨hinj_n, hrange_n, hmult_n⟩
    rw [taggedRootProcessPoly_def,
      integral_sum_smul_dirac_of_root_enum (fun hL _ ↦ finite_zeros_littlewoodPolyEval n c hL)
        (fun w ↦ analyticOrderNatAt (littlewoodPolyEval n c) (w.1 : ℂ))
        (fun w ↦ closedMagnifyExtensionRootSet n c (w.1 : ℂ)) g hUD hKU hinj_n hrange_n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    have hzD : α_n n i ∈ Metric.ball (0 : ℂ) 1 := hUD (hrange_n ▸ mem_range_self i).1
    have hzeq : z_n n i = ⟨α_n n i, hzD⟩ := by dsimp only [z_n]; split_ifs; rfl
    rw [hmult_n i, Nat.cast_one, one_mul, hzeq]
  obtain ⟨κ, hκ, hcK⟩ := hgood K hK hKD
  have hterm : ∀ i : Fin m, Tendsto
      (fun n ↦ g (z_n n i, closedMagnifyExtensionRootSet n c (α_n n i))) atTop
      (𝓝 (g (⟨α i, hUD ((hα_range_U ▸ mem_range_self i).1)⟩,
        TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
          (scaledDragonCurve (α := α i) c (hα_norm i))))) := fun i ↦ by
    have h1 : Tendsto (fun n ↦ z_n n i) atTop
        (𝓝 ⟨α i, hUD ((hα_range_U ▸ mem_range_self i).1)⟩) := by
      rw [tendsto_subtype_rng]
      refine (hα_tend i).congr' ?_
      filter_upwards [(hα_tend i).eventually (Metric.isOpen_ball.mem_nhds (hα_ball i))] with n hn
      have hn' : ‖α_n n i‖ < 1 := by simpa using hn
      simp [z_n, hn']
    have hαni_zero : ∀ᶠ n in atTop, littlewoodPolyEval n c (α_n n i) = 0 :=
      h_enum_U.mono fun n ⟨_, hr, _⟩ ↦ (hr ▸ mem_range_self i).2
    have h2 := tendsto_magnifyMap_extensionRootSet_chabauty hK hKD hκ hcK (hα_mem i).1
      (hα_mem i).2 hαni_zero (hα_tend i)
    exact (g.continuous.tendsto _).comp (h1.prodMk_nhds h2)
  have hsum_tend : ∀ s : Finset (Fin m), Tendsto
      (fun n ↦ ∑ i ∈ s, g (z_n n i, closedMagnifyExtensionRootSet n c (α_n n i))) atTop
      (𝓝 (∑ i ∈ s, g (⟨α i, hUD ((hα_range_U ▸ mem_range_self i).1)⟩,
        TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts
          (scaledDragonCurve (α := α i) c (hα_norm i))))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hterm i).add ih
  exact (hsum_tend Finset.univ).congr' (hpoly_eq.mono fun _ h ↦ h.symm)

/-! ### 3. Almost Sure Vague Convergence and Process-Level Convergence in Distribution -/

/-- Almost sure convergence against compactly supported test functions
(Eq. `\eqref{eq:almost_sure_convergence_for_pp_test_functions}`): almost surely under
`ProbabilityTheory.rademacherMeasure`, for every
$g \in C_c(\mathbb{D} \times \mathbf{CL}(\mathbb{C}), \mathbb{R})$,
$\int g\, d(\mathrm{taggedRootProcessPoly}\ n\ c) \to
\int g\, d(\mathrm{taggedRootProcessSeries}\ c)$ as $n \to \infty$. -/
theorem ae_tendsto_integral_compactlySupported_taggedRootProcess :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      ∀ g : C_c(Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ, ℝ),
        Tendsto (fun n ↦ ∫ x, g x ∂taggedRootProcessPoly n c) atTop
          (𝓝 (∫ x, g x ∂taggedRootProcessSeries c)) := by
  refine (ae_no_double_roots.and ae_forall_compact_exists_isKappaGood).mono
    fun c ⟨hc_nd, hc_good⟩ g ↦ ?_
  exact tendsto_integral_taggedRootProcess_of_regular
    (fun z hzD hz0 hd0 ↦ hc_nd z hzD ⟨hz0, hd0⟩) hc_good g

/-- Almost sure vague convergence (`MeasureTheory.TendstoVaguely`) of the degree-$n$ tagged root
point processes `taggedRootProcessPoly n c` to `taggedRootProcessSeries c` under
`ProbabilityTheory.rademacherMeasure`. -/
theorem ae_tendstoVaguely_taggedRootProcess :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      MeasureTheory.TendstoVaguely (fun n ↦ taggedRootProcessPoly n c) atTop
        (taggedRootProcessSeries c) := by
  refine ae_tendsto_integral_compactlySupported_taggedRootProcess.mono fun c hc ↦ ?_
  rw [MeasureTheory.tendstoVaguely_iff]
  exact ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, hc⟩

/-- Almost sure convergence in the vague topology on
`MeasureTheory.LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 × NonemptyChabautyCloseds ℂ)` of
`taggedRootProcessPolyLocallyFinite n c` to `taggedRootProcessSeriesLocallyFinite c` under
`ProbabilityTheory.rademacherMeasure`. -/
theorem ae_tendsto_taggedRootProcessLocallyFinite :
    ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      Tendsto (fun n ↦ taggedRootProcessPolyLocallyFinite n c) atTop
        (𝓝 (taggedRootProcessSeriesLocallyFinite c)) := by
  refine ae_tendsto_integral_compactlySupported_taggedRootProcess.mono fun c hc ↦ ?_
  rw [MeasureTheory.LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  exact hc

/-- **Theorem 3**: the degree-$n$ tagged root point
processes `taggedRootProcessPolyLocallyFinite n` converge in distribution
(`MeasureTheory.TendstoInDistribution`) under `ProbabilityTheory.rademacherMeasure` as
$n \to \infty$ to `taggedRootProcessSeriesLocallyFinite` in the vague topology on
`MeasureTheory.LocallyFiniteMeasure (Metric.ball (0 : ℂ) 1 × NonemptyChabautyCloseds ℂ)`. -/
theorem tendstoInDistribution_taggedRootProcess :
    MeasureTheory.TendstoInDistribution
      taggedRootProcessPolyLocallyFinite atTop
      taggedRootProcessSeriesLocallyFinite
      (fun _ ↦ ProbabilityTheory.rademacherMeasure)
      ProbabilityTheory.rademacherMeasure := by
  have hXn : ∀ n : ℕ, AEMeasurable (taggedRootProcessPolyLocallyFinite n)
      ProbabilityTheory.rademacherMeasure := fun n ↦
    (measurable_taggedRootProcessPolyLocallyFinite n).aemeasurable
  exact MeasureTheory.tendstoInDistribution_of_ae_tendsto hXn
    (aemeasurable_of_tendsto_metrizable_ae' hXn ae_tendsto_taggedRootProcessLocallyFinite)
    ae_tendsto_taggedRootProcessLocallyFinite

/-- Convergence in distribution of $C_c$ linear functionals of the tagged root point processes
(Eq. `\eqref{eq:vague_convergence_of_pp_what_we_need_to_show}`): for every compactly supported
continuous test function $g \in C_c(\mathbb{D} \times \mathbf{CL}(\mathbb{C}), \mathbb{R})$, the
real-valued random variables $c \mapsto \int g\, d(\mathrm{taggedRootProcessPoly}\ n\ c)$ converge
in distribution under `ProbabilityTheory.rademacherMeasure` to
$c \mapsto \int g\, d(\mathrm{taggedRootProcessSeries}\ c)$. -/
theorem tendstoInDistribution_integral_taggedRootProcess
    (g : C_c(Metric.ball (0 : ℂ) 1 × TopologicalSpace.NonemptyChabautyCloseds ℂ, ℝ)) :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (c : ℕ → Bool) ↦ ∫ x, g x ∂taggedRootProcessPoly n c) atTop
      (fun c : ℕ → Bool ↦ ∫ x, g x ∂taggedRootProcessSeries c)
      (fun _ ↦ ProbabilityTheory.rademacherMeasure)
      ProbabilityTheory.rademacherMeasure := by
  have hXn : ∀ n : ℕ, AEMeasurable
      (fun c : ℕ → Bool ↦ ∫ x, g x ∂taggedRootProcessPoly n c)
      ProbabilityTheory.rademacherMeasure := fun n ↦
    (measurable_integral_taggedRootProcessPoly n g).aemeasurable
  have hae : ∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      Tendsto (fun n ↦ ∫ x, g x ∂taggedRootProcessPoly n c) atTop
        (𝓝 (∫ x, g x ∂taggedRootProcessSeries c)) :=
    ae_tendsto_integral_compactlySupported_taggedRootProcess.mono fun _ hc ↦ hc g
  exact MeasureTheory.tendstoInDistribution_of_ae_tendsto hXn
    (aemeasurable_of_tendsto_metrizable_ae' hXn hae) hae

end Papers.arxiv_2606_25440
