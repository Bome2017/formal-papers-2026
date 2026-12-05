module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.FerniqueParametrization
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2610_35661.HalmosContent
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Skorokhod Parametrization on Submetric Spaces

This module formalizes the second half of Section 3 of Adam Jakubowski, *"The Riesz representation
in submetric spaces and its probabilistic aspects"* (`arXiv:2610.35661`), building on
Fernique's almost-sure parametrization theorem
(`PaperLib.Probability.WeakConvergence.FerniqueParametrization`, corresponding to Theorem
`\ref{th:Fern}`).

## Main declarations

* `IsStronglyTight` and `TendstoAEInCompacts`: strong tightness and almost sure convergence in
  compacts (Definition L495–499).
* `isStronglyTight_of_ae_tendsto_polish` and `tendstoAEInCompacts_of_ae_tendsto_polish`:
  Krupa–Zięba strong tightness and almost sure convergence in compacts for almost surely
  convergent sequences in Polish spaces (Remark L500–502).
* `AdmitsSkorokhodParametrization`: Skorokhod parametrization on `unitInterval` for a family of
  probability measures on a submetric space (Definition L503–508).
* `exists_continuous_sigmaCompact_embedding`: continuous embedding of a `σ`-compact union in a
  submetric space into `ℕ → ℝ`, yielding a homeomorphism on every compact subset and a Borel
  measurable isomorphism on the union (Lemma `\ref{lem:sigmacomp}`).
* `admitsSkorokhodParametrization_of_uniformly_tauTight` and
  `admitsSkorokhodParametrization_thin_of_uniformly_tauTight`: Skorokhod parametrization of any
  uniformly `τ`-tight family of probability measures on a submetric space, both for the Borel
  `σ`-algebra and the thin compact-generated `σ`-algebra `thinMeasurableSpace` (Theorem
  `\ref{th:SkPar}`).
* `exists_subseq_ae_skorokhod_of_uniformly_tauTight` and
  `exists_subseq_ae_skorokhod_thin_of_uniformly_tauTight`: strong direct Prohorov theorem /
  almost sure Skorokhod representation along subsequences (Corollary `\ref{cor:DPT}`).

## Source correspondence

* Theorem `\ref{th:Fern}`: imported from
  `PaperLib.Probability.WeakConvergence.FerniqueParametrization`
  (`MeasureTheory.ProbabilityMeasure.exists_ferniqueParametrization`).
* Definition L495–499: `TendstoAEInCompacts`, `IsStronglyTight`.
* Remark L500–502: `isStronglyTight_of_ae_tendsto_polish`,
  `tendstoAEInCompacts_of_ae_tendsto_polish`.
* Definition L503–508: `AdmitsSkorokhodParametrization`.
* Lemma `\ref{lem:sigmacomp}`: `exists_continuous_sigmaCompact_embedding`.
* Theorem `\ref{th:SkPar}`: `admitsSkorokhodParametrization_of_uniformly_tauTight`,
  `admitsSkorokhodParametrization_thin_of_uniformly_tauTight`.
* Corollary `\ref{cor:DPT}`: `exists_subseq_ae_skorokhod_of_uniformly_tauTight`,
  `exists_subseq_ae_skorokhod_thin_of_uniformly_tauTight`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology unitInterval

noncomputable section

/-! ### Almost sure convergence in compacts and strong tightness -/

/-- A sequence of maps `Y : ℕ → Ω → X` is **strongly tight** under `ℙ` if for every `ε > 0`
there is a `τ`-compact set `K` such that `ℙ {ω | ∀ n, Y n ω ∈ K} > 1 - ε`. -/
def IsStronglyTight {Ω X : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [TopologicalSpace X] (Y : ℕ → Ω → X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K}

/-- Unfolding characterization of `IsStronglyTight`. -/
@[simp]
theorem isStronglyTight_iff {Ω X : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [TopologicalSpace X] (Y : ℕ → Ω → X) :
    IsStronglyTight ℙ Y ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} :=
  Iff.rfl

/-- A sequence `Y : ℕ → Ω → X` **converges almost surely in compacts** to `Y_inf : Ω → X` under
`ℙ` if `Y n ω → Y_inf ω` for `ℙ`-almost every `ω` and `{Y n}` is strongly tight. -/
def TendstoAEInCompacts {Ω X : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [TopologicalSpace X] (Y : ℕ → Ω → X) (Y_inf : Ω → X) : Prop :=
  (∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K}

/-- Unfolding characterization of `TendstoAEInCompacts`. -/
@[simp]
theorem tendstoAEInCompacts_iff {Ω X : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [TopologicalSpace X] (Y : ℕ → Ω → X) (Y_inf : Ω → X) :
    TendstoAEInCompacts ℙ Y Y_inf ↔
      (∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} :=
  Iff.rfl

/-- Characterization of `TendstoAEInCompacts` via `ae`-convergence and `IsStronglyTight`. -/
theorem tendstoAEInCompacts_iff_ae_tendsto_and_isStronglyTight {Ω X : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [TopologicalSpace X] (Y : ℕ → Ω → X) (Y_inf : Ω → X) :
    TendstoAEInCompacts ℙ Y Y_inf ↔
      (∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) ∧ IsStronglyTight ℙ Y :=
  Iff.rfl

namespace TendstoAEInCompacts

variable {Ω X : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [TopologicalSpace X]
  {Y : ℕ → Ω → X} {Y_inf : Ω → X}

/-- Almost sure convergence extracted from `TendstoAEInCompacts`. -/
theorem ae_tendsto (h : TendstoAEInCompacts ℙ Y Y_inf) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω)) :=
  h.1

/-- Strong tightness extracted from `TendstoAEInCompacts`. -/
theorem strong_tightness (h : TendstoAEInCompacts ℙ Y Y_inf) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) < ℙ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} :=
  h.2 ε hε

/-- Strong tightness predicate extracted from `TendstoAEInCompacts`. -/
theorem isStronglyTight (h : TendstoAEInCompacts ℙ Y Y_inf) : IsStronglyTight ℙ Y :=
  h.2

end TendstoAEInCompacts

/-- Every strongly tight sequence of measurable maps into a Hausdorff `OpensMeasurableSpace` has a
uniformly `τ`-tight family of pushforward laws. -/
theorem isTightMeasureSet_range_map_of_isStronglyTight {Ω X : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Y : ℕ → Ω → X}
    (hY : ∀ n, Measurable (Y n)) (htight : IsStronglyTight ℙ Y) :
    IsTightMeasureSet (Set.range fun n ↦ ℙ.map (Y n)) := by
  rw [isTightMeasureSet_range_iff_ofReal]
  intro ε hε
  obtain ⟨K, hKc, hK⟩ := htight ε hε
  refine ⟨K, hKc, fun n ↦ ?_⟩
  rw [Measure.map_apply (hY n) hKc.isClosed.measurableSet.compl]
  have hsub : Y n ⁻¹' Kᶜ ⊆ {ω : Ω | ∀ m : ℕ, Y m ω ∈ K}ᶜ := fun ω hω h_all ↦ hω (h_all n)
  have h_all_meas : MeasurableSet {ω : Ω | ∀ m : ℕ, Y m ω ∈ K} := by
    rw [show {ω : Ω | ∀ m : ℕ, Y m ω ∈ K} = ⋂ m : ℕ, Y m ⁻¹' K by ext ω; simp]
    exact MeasurableSet.iInter fun m ↦ (hY m) hKc.isClosed.measurableSet
  have hcompl_eq :
      ℙ {ω : Ω | ∀ m : ℕ, Y m ω ∈ K}ᶜ = 1 - ℙ {ω : Ω | ∀ m : ℕ, Y m ω ∈ K} := by
    rw [measure_compl h_all_meas (measure_ne_top ℙ _), measure_univ]
  refine (measure_mono hsub).trans ?_
  rw [hcompl_eq]
  refine (tsub_le_tsub_left hK.le 1).trans ?_
  by_cases hε1 : 1 ≤ ε
  · have h0 : ENNReal.ofReal (1 - ε) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [h0, tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hε1
  · push Not at hε1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - ε)]
    ring_nf
    exact le_rfl

private lemma isStronglyTight_of_ae_tendsto_completeMetric {Ω Y : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {X : ℕ → Ω → Y} {X_inf : Ω → Y} (hX : ∀ n, Measurable (X n)) (hX_inf : Measurable X_inf)
    (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_inf ω))) :
    IsStronglyTight ℙ X := by
  intro ε hε
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero ℙ
  let y₀ : Y := X_inf ω₀
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by positivity
  let E : ℕ → ℕ → Set Ω := fun k N ↦ {ω : Ω | ∀ n : ℕ, N ≤ n → dist (X n ω) (X_inf ω) ≤ r k}
  have hE_mono : ∀ k : ℕ, Monotone (E k) := by
    intro k N₁ N₂ hN ω hω n hn
    exact hω n (hN.trans hn)
  have hE_meas : ∀ k N : ℕ, MeasurableSet (E k N) := by
    intro k N
    have heq : E k N = ⋂ (n : ℕ) (_ : N ≤ n), {ω : Ω | dist (X n ω) (X_inf ω) ≤ r k} := by
      ext ω
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hX n).dist hX_inf) measurable_const
  have hE_iUnion : ∀ k : ℕ, ℙ (⋃ N : ℕ, E k N) = 1 := by
    intro k
    have hsub : (⋃ N : ℕ, E k N)ᶜ ⊆ {ω : Ω | ¬ Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_inf ω))} := by
      intro ω hω htend
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (r k) (hr_pos k)
      exact hω (mem_iUnion.2 ⟨N, fun n hn ↦ (hN n hn).le⟩)
    have hnull : ℙ (⋃ N : ℕ, E k N)ᶜ = 0 := measure_mono_null hsub (ae_iff.1 hae)
    have hadd := measure_add_measure_compl (MeasurableSet.iUnion (hE_meas k)) (μ := ℙ)
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hex_N : ∀ k : ℕ, ∃ N : ℕ,
      ℙ (E k N)ᶜ ≤ ENNReal.ofReal (ε' / (2 : ℝ) ^ (k + 3)) := by
    intro k
    have hpow_pos : (0 : ℝ) < ε' / (2 : ℝ) ^ (k + 3) := by positivity
    have hpow_lt : ε' / (2 : ℝ) ^ (k + 3) < 1 := by
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (k + 3) := by
        have h1 : (1 : ℝ) < 2 := by norm_num
        exact one_lt_pow₀ h1 (by positivity)
      linarith [div_lt_self hε'_pos h2]
    have hlt : 1 - ENNReal.ofReal (ε' / (2 : ℝ) ^ (k + 3)) < ⨆ N : ℕ, ℙ (E k N) := by
      rw [← (hE_mono k).measure_iUnion, hE_iUnion k]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hpow_pos).ne'
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt
    refine ⟨N, ?_⟩
    rw [measure_compl (hE_meas k N) (measure_ne_top ℙ _), measure_univ]
    exact tsub_le_iff_tsub_le.1 hN.le
  choose N hN using hex_N
  have htight_Z : ∀ Z : Ω → Y, Measurable Z → ∀ δ : ℝ, 0 < δ →
      ∃ C : Set Y, IsCompact C ∧ ℙ (Z ⁻¹' Cᶜ) ≤ ENNReal.ofReal δ := by
    intro Z hZ δ hδ
    have : IsProbabilityMeasure (ℙ.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
    obtain ⟨C, hCc, hC⟩ :=
      (isTightMeasureSet_singleton_iff_ofReal (ℙ.map Z)).1
        (MeasureTheory.isTightMeasureSet_singleton (μ := ℙ.map Z)) δ hδ
    rw [Measure.map_apply hZ hCc.isClosed.measurableSet.compl] at hC
    exact ⟨C, hCc, hC⟩
  have hex_C : ∀ k : ℕ, ∃ C : Set Y, IsCompact C ∧ C.Nonempty ∧
      ℙ (X_inf ⁻¹' Cᶜ) + ∑ n : Fin (N k), ℙ ((X n) ⁻¹' Cᶜ) ≤
        ENNReal.ofReal (ε' / (2 : ℝ) ^ (k + 3)) := by
    intro k
    let δ : ℝ := (ε' / (2 : ℝ) ^ (k + 3)) / ((N k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨C_inf, hC_inf_c, hC_inf_m⟩ := htight_Z X_inf hX_inf δ hδ_pos
    have hfin : ∀ n : Fin (N k), ∃ Cn : Set Y, IsCompact Cn ∧
        ℙ ((X n) ⁻¹' Cnᶜ) ≤ ENNReal.ofReal δ :=
      fun n ↦ htight_Z (X n) (hX n) δ hδ_pos
    choose Cn hCn_c hCn_m using hfin
    let C : Set Y := insert y₀ (C_inf ∪ ⋃ n : Fin (N k), Cn n)
    have hC_comp : IsCompact C := (hC_inf_c.union (isCompact_iUnion hCn_c)).insert y₀
    have hC_ne : C.Nonempty := ⟨y₀, mem_insert y₀ _⟩
    have hinf_sub : X_inf ⁻¹' Cᶜ ⊆ X_inf ⁻¹' C_infᶜ :=
      preimage_mono (compl_subset_compl.2 (subset_union_left.trans (subset_insert y₀ _)))
    have hn_sub : ∀ n : Fin (N k), (X n) ⁻¹' Cᶜ ⊆ (X n) ⁻¹' (Cn n)ᶜ := fun n ↦
      preimage_mono (compl_subset_compl.2
        ((subset_iUnion Cn n).trans (subset_union_right.trans (subset_insert y₀ _))))
    have hsum_le :
        ℙ (X_inf ⁻¹' Cᶜ) + ∑ n : Fin (N k), ℙ ((X n) ⁻¹' Cᶜ) ≤
          ((N k : ℝ) + 1 |> ENNReal.ofReal) * ENNReal.ofReal δ := by
      have h1 : ℙ (X_inf ⁻¹' Cᶜ) ≤ ENNReal.ofReal δ := (measure_mono hinf_sub).trans hC_inf_m
      have h2 : ∑ n : Fin (N k), ℙ ((X n) ⁻¹' Cᶜ) ≤ ∑ _n : Fin (N k), ENNReal.ofReal δ :=
        Finset.sum_le_sum fun n _ ↦ (measure_mono (hn_sub n)).trans (hCn_m n)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hcast : (ENNReal.ofReal ((N k : ℝ) + 1)) * ENNReal.ofReal δ =
          ENNReal.ofReal δ + (N k : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one,
          ENNReal.ofReal_natCast, add_mul, one_mul, add_comm]
      rw [hcast]
      exact add_le_add h1 h2
    refine ⟨C, hC_comp, hC_ne, hsum_le.trans ?_⟩
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hmul : ((N k : ℝ) + 1) * δ = ε' / (2 : ℝ) ^ (k + 3) := by
      dsimp [δ]
      have hden : (N k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hmul]
  choose C hCk_comp hCk_ne hCk_meas using hex_C
  let Bk : ℕ → Set Ω := fun k ↦
    (E k (N k))ᶜ ∪ (X_inf ⁻¹' (C k)ᶜ) ∪ ⋃ n : Fin (N k), ((X n) ⁻¹' (C k)ᶜ)
  have hBk_meas : ∀ k : ℕ, ℙ (Bk k) ≤ ENNReal.ofReal (ε' / (2 : ℝ) ^ (k + 2)) := by
    intro k
    have hu1 : ℙ (Bk k) ≤
        ℙ (E k (N k))ᶜ + (ℙ (X_inf ⁻¹' (C k)ᶜ) + ℙ (⋃ n : Fin (N k), (X n) ⁻¹' (C k)ᶜ)) := by
      dsimp [Bk]
      rw [union_assoc]
      exact (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
    have hu2 : ℙ (⋃ n : Fin (N k), (X n) ⁻¹' (C k)ᶜ) ≤ ∑ n : Fin (N k), ℙ ((X n) ⁻¹' (C k)ᶜ) :=
      measure_iUnion_fintype_le _ _
    have hsum_k :
        ε' / (2 : ℝ) ^ (k + 3) + ε' / (2 : ℝ) ^ (k + 3) = ε' / (2 : ℝ) ^ (k + 2) := by
      ring
    refine hu1.trans ?_
    refine (add_le_add (hN k) ((add_le_add_right hu2 _).trans (hCk_meas k))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum_k]
  let B : Set Ω := ⋃ k : ℕ, Bk k
  have hB_meas : ℙ B ≤ ENNReal.ofReal (ε' / 2) := by
    have h0 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have heq : (fun k : ℕ ↦ ε' / (2 : ℝ) ^ (k + 2)) =
        fun k : ℕ ↦ (ε' / 4) * (1 / 2 : ℝ) ^ k := by
      ext k
      rw [one_div, inv_pow, div_eq_mul_inv]
      ring
    have hgeom : Summable (fun k : ℕ ↦ ε' / (2 : ℝ) ^ (k + 2)) := heq ▸ (h0.mul_left (ε' / 4))
    have htsum : ∑' k : ℕ, ε' / (2 : ℝ) ^ (k + 2) = ε' / 2 := by
      rw [heq, tsum_mul_left, tsum_geometric_two]
      ring
    refine (measure_iUnion_le Bk).trans ?_
    refine (tsum_le_tsum hBk_meas).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom, htsum]
  let K : Set Y := ⋂ k : ℕ, {y : Y | Metric.infDist y (C k) ≤ r k}
  have hK_closed : IsClosed K :=
    isClosed_iInter fun k ↦ isClosed_le (Metric.continuous_infDist_pt (C k)) continuous_const
  have hK_tot : TotallyBounded K := by
    rw [Metric.totallyBounded_iff]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
    have hrk : r k < δ / 2 := by simpa [r, Nat.cast_add, Nat.cast_one] using hk
    obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.1 (hCk_comp k).totallyBounded)
      (δ / 2) (half_pos hδ)
    refine ⟨t, ht_fin, fun y hy ↦ ?_⟩
    have hy_inf : Metric.infDist y (C k) < δ / 2 :=
      lt_of_le_of_lt (mem_iInter.1 hy k) hrk
    obtain ⟨w, hw_mem, hw_dist⟩ := (Metric.infDist_lt_iff (hCk_ne k)).1 hy_inf
    obtain ⟨z, hz_mem, hz_dist⟩ := mem_iUnion₂.1 (ht_cov hw_mem)
    refine mem_iUnion₂.2 ⟨z, hz_mem, Metric.mem_ball.2 ?_⟩
    exact (dist_triangle y w z).trans_lt (by linarith [Metric.mem_ball.1 hz_dist])
  have hK_comp : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨hK_tot, hK_closed.isComplete⟩
  have hBc_sub : Bᶜ ⊆ {ω : Ω | ∀ n : ℕ, X n ω ∈ K} := by
    intro ω hω n
    refine mem_iInter.2 fun k ↦ ?_
    have hωk : ω ∉ Bk k := fun hmem ↦ hω (mem_iUnion.2 ⟨k, hmem⟩)
    have hEk : ω ∈ E k (N k) := by
      by_contra hnot
      exact hωk (Or.inl (Or.inl hnot))
    have hXinf_k : X_inf ω ∈ C k := by
      by_contra hnot
      exact hωk (Or.inl (Or.inr hnot))
    by_cases hn : n < N k
    · have hXn_k : X n ω ∈ C k := by
        by_contra hnot
        exact hωk (Or.inr (mem_iUnion.2 ⟨⟨n, hn⟩, hnot⟩))
      change Metric.infDist (X n ω) (C k) ≤ r k
      rw [Metric.infDist_zero_of_mem hXn_k]
      exact (hr_pos k).le
    · have hge : N k ≤ n := Nat.le_of_not_lt hn
      exact (Metric.infDist_le_dist_of_mem hXinf_k).trans (hEk n hge)
  have hBc_gt : ENNReal.ofReal (1 - ε') < ℙ Bᶜ := by
    by_contra! hle
    have h1 : (1 : ℝ≥0∞) ≤ ℙ B + ℙ Bᶜ := by
      rw [← measure_univ (μ := ℙ)]
      exact (measure_mono (Set.union_compl_self B).symm.subset).trans (measure_union_le B Bᶜ)
    have h2 : ℙ B + ℙ Bᶜ ≤ ENNReal.ofReal (1 - ε' / 2) := by
      refine (add_le_add hB_meas hle).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by linarith [hε'_half])]
      ring_nf
      exact le_rfl
    have h3 : ENNReal.ofReal (1 - ε' / 2) < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
    exact (h1.trans h2).not_gt h3
  have h_le_compl : ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (1 - ε') :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨K, hK_comp, (h_le_compl.trans_lt hBc_gt).trans_le (measure_mono hBc_sub)⟩

/-- **Krupa–Zięba strong tightness (Remark L500–502)**: any almost surely convergent sequence
of measurable maps into a Polish Borel space over a probability space is strongly tight. -/
theorem isStronglyTight_of_ae_tendsto_polish {Ω Y : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {X : ℕ → Ω → Y} {X_inf : Ω → Y} (hX : ∀ n, Measurable (X n))
    (hX_inf : Measurable X_inf) (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_inf ω))) :
    IsStronglyTight ℙ X := by
  let _ : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace Y :=
    TopologicalSpace.upgradeIsCompletelyMetrizable Y
  exact isStronglyTight_of_ae_tendsto_completeMetric hX hX_inf hae

/-- **Remark L500–502**: any almost surely convergent sequence of measurable maps into a Polish
Borel space over a probability space converges almost surely in compacts. -/
theorem tendstoAEInCompacts_of_ae_tendsto_polish {Ω Y : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {X : ℕ → Ω → Y} {X_inf : Ω → Y} (hX : ∀ n, Measurable (X n))
    (hX_inf : Measurable X_inf) (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (X_inf ω))) :
    TendstoAEInCompacts ℙ X X_inf :=
  ⟨hae, isStronglyTight_of_ae_tendsto_polish hX hX_inf hae⟩

/-! ### Skorokhod parametrization definition -/

/-- A family `μ : ι → Measure X` **admits a Skorokhod parametrization** on `unitInterval` if
there exist measurable maps `Y i : unitInterval → X` with law `μ i` such that every sequence
`k ↦ Y (s k)` admits a further subsequence converging almost surely in compacts to a measurable
map `Y_inf : unitInterval → X`. -/
def AdmitsSkorokhodParametrization {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ι → Measure X) : Prop :=
  ∃ Y : ι → unitInterval → X,
    (∀ i, Measurable (Y i)) ∧
    (∀ i, (volume : Measure unitInterval).map (Y i) = μ i) ∧
    (∀ s : ℕ → ι, ∃ (φ : ℕ → ℕ) (Y_inf : unitInterval → X),
      StrictMono φ ∧ Measurable Y_inf ∧
        TendstoAEInCompacts (volume : Measure unitInterval) (fun k ↦ Y (s (φ k))) Y_inf)

/-- Unfolding characterization of `AdmitsSkorokhodParametrization`. -/
@[simp]
theorem admitsSkorokhodParametrization_iff {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ι → Measure X) :
    AdmitsSkorokhodParametrization μ ↔
      ∃ Y : ι → unitInterval → X,
        (∀ i, Measurable (Y i)) ∧
        (∀ i, (volume : Measure unitInterval).map (Y i) = μ i) ∧
        (∀ s : ℕ → ι, ∃ (φ : ℕ → ℕ) (Y_inf : unitInterval → X),
          StrictMono φ ∧ Measurable Y_inf ∧
            TendstoAEInCompacts (volume : Measure unitInterval) (fun k ↦ Y (s (φ k))) Y_inf) :=
  Iff.rfl

/-! ### Continuous σ-compact embedding into `ℝ^∞` (Lemma `\ref{lem:sigmacomp}`) -/

private lemma isCompact_of_le_metric {X : Type*} {τ : TopologicalSpace X}
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set X} (hK : @IsCompact X τ K) :
    @IsCompact X d.toUniformSpace.toTopologicalSpace K := by
  have hcont : @Continuous X X τ d.toUniformSpace.toTopologicalSpace id :=
    (@continuous_id_iff_le X τ d.toUniformSpace.toTopologicalSpace).mpr hd_le
  simpa using @IsCompact.image X X τ d.toUniformSpace.toTopologicalSpace K id hK hcont

private lemma continuous_metric_dist_pt {X : Type*} (d : MetricSpace X) (y : X) :
    @Continuous X ℝ d.toUniformSpace.toTopologicalSpace inferInstance
      (fun x : X ↦ @dist X d.toPseudoMetricSpace.toDist x y) := by
  let _ : MetricSpace X := d
  exact continuous_dist.comp (continuous_id.prodMk continuous_const)

private lemma continuous_dist_pt_of_le {X : Type*} {τ : TopologicalSpace X}
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace) (y : X) :
    @Continuous X ℝ τ inferInstance
      (fun x : X ↦ @dist X d.toPseudoMetricSpace.toDist x y) :=
  @Continuous.mk X ℝ τ inferInstance _ fun s hs ↦
    hd_le _ (@Continuous.isOpen_preimage X ℝ d.toUniformSpace.toTopologicalSpace inferInstance
      _ (continuous_metric_dist_pt d y) s hs)

private lemma exists_dense_seq_in_metric_compact {X : Type*} (d : MetricSpace X)
    {K : Set X} (hK : @IsCompact X d.toUniformSpace.toTopologicalSpace K) (hKne : K.Nonempty) :
    ∃ u : ℕ → X, (∀ j, u j ∈ K) ∧
      ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, @dist X d.toPseudoMetricSpace.toDist x (u j) < ε := by
  let _ : MetricSpace X := d
  have hsep : TopologicalSpace.IsSeparable K := hK.isSeparable
  have _ : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  have _ : Nonempty K := hKne.to_subtype
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq K
  refine ⟨fun j ↦ (v j).1, fun j ↦ (v j).2, fun x hx ε hε ↦ ?_⟩
  obtain ⟨j, hj⟩ := (Metric.denseRange_iff.1 hv) ⟨x, hx⟩ ε hε
  exact ⟨j, hj⟩

/-- **Lemma `\ref{lem:sigmacomp}`**: For any sequence `K : ℕ → Set X` of `τ`-compact subsets of a
submetric space `(X, τ)`, there exists a continuous map `f_tilde : X → (ℕ → ℝ)` which is injective
on `⋃ m, K m`, restricts to a topological embedding and homeomorphism `L ≃ₜ f_tilde '' L` on every
`τ`-compact `L ⊆ ⋃ m, K m`, maps `F ∩ ⋃ m, K m` to a `σ`-compact set for every closed `F`, and
induces a Borel measurable isomorphism between `⋃ m, K m` and `⋃ m, f_tilde '' K m`. -/
theorem exists_continuous_sigmaCompact_embedding {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (K : ℕ → Set X) (hK : ∀ m, IsCompact (K m)) :
    ∃ f_tilde : X → (ℕ → ℝ),
      Continuous f_tilde ∧
      Set.InjOn f_tilde (⋃ m, K m) ∧
      (∀ L : Set X, IsCompact L → L ⊆ (⋃ m, K m) → Topology.IsEmbedding (L.domRestrict f_tilde)) ∧
      (∀ L : Set X, IsCompact L → L ⊆ (⋃ m, K m) →
        ∃ e : L ≃ₜ f_tilde '' L, ∀ x : L, (e x : ℕ → ℝ) = f_tilde x) ∧
      (∀ F : Set X, IsClosed F → ∃ C : ℕ → Set (ℕ → ℝ),
        (∀ m, IsCompact (C m)) ∧ f_tilde '' (F ∩ ⋃ m, K m) = ⋃ m, C m) ∧
      (∀ B : Set X, MeasurableSet[borel X] B → MeasurableSet (f_tilde '' (B ∩ ⋃ m, K m))) ∧
      (∀ E : Set (ℕ → ℝ), MeasurableSet E →
        MeasurableSet[borel X] (f_tilde ⁻¹' E ∩ ⋃ m, K m)) := by
  have ht2 : T2Space X := hsub.t2Space
  by_cases hU : (⋃ m, K m) = ∅
  · refine ⟨fun _ _ ↦ 0, continuous_const, by rw [hU]; exact Set.injOn_empty _,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro L hL hL_sub
      have hempty : IsEmpty L := ⟨fun x ↦ by have hx := hL_sub x.2; rw [hU] at hx; exact hx⟩
      have _ : CompactSpace L := isCompact_iff_compactSpace.1 hL
      let g : L → (ℕ → ℝ) := L.domRestrict (fun _ _ ↦ 0)
      have hcont_g : Continuous g := continuous_const
      have hinj_g : Function.Injective g := fun a ↦ False.elim (hempty.false a)
      exact (hcont_g.isClosedEmbedding hinj_g).isEmbedding
    · intro L hL hL_sub
      have hempty : IsEmpty L := ⟨fun x ↦ by have hx := hL_sub x.2; rw [hU] at hx; exact hx⟩
      have _ : CompactSpace L := isCompact_iff_compactSpace.1 hL
      let g : L → (ℕ → ℝ) := L.domRestrict (fun _ _ ↦ 0)
      have hcont_g : Continuous g := continuous_const
      have hinj_g : Function.Injective g := fun a ↦ False.elim (hempty.false a)
      let e : L ≃ₜ (fun _ _ ↦ (0 : ℝ)) '' L :=
        (hcont_g.isClosedEmbedding hinj_g).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr (Set.range_domRestrict _ L))
      exact ⟨e, fun x ↦ rfl⟩
    · intro F _
      refine ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, ?_⟩
      simp [hU]
    · intro B _
      simp [hU]
    · intro E _
      simp [hU]
  · obtain ⟨x₀, _⟩ := Set.nonempty_iff_ne_empty.2 hU
    obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
    let z : ℕ → ℕ → X := fun m ↦ by
      classical
      exact if hm : (K m).Nonempty then
        (exists_dense_seq_in_metric_compact d (isCompact_of_le_metric d hd_le (hK m)) hm).choose
      else fun _ ↦ x₀
    have hz_dense : ∀ (m : ℕ), (K m).Nonempty → ∀ x ∈ K m, ∀ ε : ℝ, 0 < ε →
        ∃ j : ℕ, @dist X d.toPseudoMetricSpace.toDist x (z m j) < ε := by
      intro m hm
      dsimp [z]
      simp only [hm, ↓reduceDIte]
      exact (exists_dense_seq_in_metric_compact d
        (isCompact_of_le_metric d hd_le (hK m)) hm).choose_spec.2
    let f_tilde : X → (ℕ → ℝ) := fun x n ↦
      @dist X d.toPseudoMetricSpace.toDist x (z (Nat.unpair n).1 (Nat.unpair n).2)
    have hf_cont : Continuous f_tilde :=
      continuous_pi fun n ↦ continuous_dist_pt_of_le d hd_le _
    have hf_inj : Set.InjOn f_tilde (⋃ m, K m) := by
      intro x hx y hy hfxy
      obtain ⟨m, hxm⟩ := mem_iUnion.1 hx
      have hm_ne : (K m).Nonempty := ⟨x, hxm⟩
      let _ : MetricSpace X := d
      apply eq_of_dist_eq_zero
      refine le_antisymm ?_ dist_nonneg
      by_contra! hpos
      obtain ⟨j, hj⟩ := hz_dense m hm_ne x hxm (dist x y / 2) (half_pos hpos)
      have heq_j : @dist X d.toPseudoMetricSpace.toDist x (z m j) =
          @dist X d.toPseudoMetricSpace.toDist y (z m j) := by
        have h := congrFun hfxy (Nat.pair m j)
        simpa [f_tilde, Nat.unpair_pair] using h
      have htri : @dist X d.toPseudoMetricSpace.toDist x y ≤
          @dist X d.toPseudoMetricSpace.toDist x (z m j) +
            @dist X d.toPseudoMetricSpace.toDist (z m j) y :=
        dist_triangle _ _ _
      rw [@dist_comm X d.toPseudoMetricSpace (z m j) y, ← heq_j] at htri
      linarith
    have hf_emb : ∀ L : Set X, IsCompact L → L ⊆ (⋃ m, K m) →
        Topology.IsEmbedding (L.domRestrict f_tilde) := by
      intro L hL hL_sub
      have _ : CompactSpace L := isCompact_iff_compactSpace.1 hL
      have hcont_L : Continuous (L.domRestrict f_tilde) := hf_cont.comp continuous_subtype_val
      have hinj_L : Function.Injective (L.domRestrict f_tilde) :=
        fun a b hab ↦ Subtype.ext (hf_inj (hL_sub a.2) (hL_sub b.2) hab)
      exact (hcont_L.isClosedEmbedding hinj_L).isEmbedding
    have hf_homeo : ∀ L : Set X, IsCompact L → L ⊆ (⋃ m, K m) →
        ∃ e : L ≃ₜ f_tilde '' L, ∀ x : L, (e x : ℕ → ℝ) = f_tilde x := by
      intro L hL hL_sub
      let e : L ≃ₜ f_tilde '' L :=
        (hf_emb L hL hL_sub).toHomeomorph.trans
          (Homeomorph.setCongr (Set.range_domRestrict f_tilde L))
      exact ⟨e, fun x ↦ rfl⟩
    have hf_closed : ∀ F : Set X, IsClosed F → ∃ C : ℕ → Set (ℕ → ℝ),
        (∀ m, IsCompact (C m)) ∧ f_tilde '' (F ∩ ⋃ m, K m) = ⋃ m, C m := by
      intro F hF
      refine ⟨fun m ↦ f_tilde '' (F ∩ K m), fun m ↦ ((hK m).inter_left hF).image hf_cont, ?_⟩
      rw [Set.inter_iUnion, Set.image_iUnion]
    have hKinf_img_meas : MeasurableSet (f_tilde '' ⋃ m, K m) := by
      rw [Set.image_iUnion]
      exact MeasurableSet.iUnion fun m ↦ ((hK m).image hf_cont).isClosed.measurableSet
    have hf_borel_img : ∀ B : Set X, MeasurableSet[borel X] B →
        MeasurableSet (f_tilde '' (B ∩ ⋃ m, K m)) := by
      let m_img : MeasurableSpace X :=
        { MeasurableSet' := fun B ↦ MeasurableSet (f_tilde '' (B ∩ ⋃ m, K m))
          measurableSet_empty := by simp
          measurableSet_compl := fun B hB ↦ by
            have hcompl :
                f_tilde '' (Bᶜ ∩ ⋃ m, K m) =
                  (f_tilde '' ⋃ m, K m) \ (f_tilde '' (B ∩ ⋃ m, K m)) := by
              ext y
              simp only [mem_image, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
              constructor
              · rintro ⟨x, ⟨hxB, hxU⟩, rfl⟩
                refine ⟨⟨x, hxU, rfl⟩, ?_⟩
                rintro ⟨x', ⟨hx'B, hx'U⟩, hx'eq⟩
                exact hxB ((hf_inj hx'U hxU hx'eq) ▸ hx'B)
              · rintro ⟨⟨x, hxU, rfl⟩, hnot⟩
                refine ⟨x, ⟨fun hxB ↦ hnot ⟨x, ⟨hxB, hxU⟩, rfl⟩, hxU⟩, rfl⟩
            rw [hcompl]
            exact hKinf_img_meas.diff hB
          measurableSet_iUnion := fun f hf ↦ by
            rw [Set.iUnion_inter, Set.image_iUnion]
            exact MeasurableSet.iUnion hf }
      have hle : borel X ≤ m_img := by
        rw [borel_eq_generateFrom_isClosed]
        refine MeasurableSpace.generateFrom_le fun F (hF : IsClosed F) ↦ ?_
        obtain ⟨C, hCc, hCeq⟩ := hf_closed F hF
        change MeasurableSet (f_tilde '' (F ∩ ⋃ m, K m))
        rw [hCeq]
        exact MeasurableSet.iUnion fun m ↦ (hCc m).isClosed.measurableSet
      exact fun B hB ↦ hle B hB
    have hf_borel_pre : ∀ E : Set (ℕ → ℝ), MeasurableSet E →
        MeasurableSet[borel X] (f_tilde ⁻¹' E ∩ ⋃ m, K m) := by
      intro E hE
      have hf_borel : @Measurable X (ℕ → ℝ) (borel X) inferInstance f_tilde := by
        have h := hf_cont.borel_measurable
        rwa [← Pi.borelSpace.measurable_eq] at h
      have hU_borel : MeasurableSet[borel X] (⋃ m, K m) := by
        let _ : MeasurableSpace X := borel X
        have _ : BorelSpace X := ⟨rfl⟩
        exact MeasurableSet.iUnion fun m ↦ (hK m).isClosed.measurableSet
      exact (hf_borel hE).inter hU_borel
    exact ⟨f_tilde, hf_cont, hf_inj, hf_emb, hf_homeo, hf_closed, hf_borel_img, hf_borel_pre⟩

/-! ### Skorokhod parametrization (`\ref{th:SkPar}`) and Corollary `\ref{cor:DPT}` -/

/-- **Theorem `\ref{th:SkPar}`**: Any uniformly `τ`-tight family `{μ_i}_{i ∈ ι}` of Borel
probability measures on a submetric space `(X, τ)` admits a Skorokhod parametrization on
`unitInterval`. -/
theorem admitsSkorokhodParametrization_of_uniformly_tauTight {X ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (hsub : IsSubmetricSpace X)
    (μ : ι → Measure X) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (htight : IsTightMeasureSet (Set.range μ)) :
    AdmitsSkorokhodParametrization μ := by
  by_cases hι : IsEmpty ι
  · refine ⟨fun i ↦ (hι.false i).elim, fun i ↦ (hι.false i).elim,
      fun i ↦ (hι.false i).elim, fun s ↦ (hι.false (s 0)).elim⟩
  · have ht2 : T2Space X := hsub.t2Space
    obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
    have hprob₀ := hprob i₀
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero (μ i₀)
    have htight' := (isTightMeasureSet_range_iff_ofReal μ).1 htight
    have hex_C : ∀ m : ℕ, ∃ C : Set X, IsCompact C ∧
        ∀ i : ι, μ i Cᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
      fun m ↦ htight' (1 / ((m : ℝ) + 1)) (by positivity)
    choose C hCc hCμ using hex_C
    let K : ℕ → Set X := Set.accumulate C
    have hKc : ∀ m : ℕ, IsCompact (K m) := fun m ↦ by
      change IsCompact (Set.accumulate C m)
      rw [Set.accumulate_def]
      exact (Set.finite_le_nat m).isCompact_biUnion fun j _ ↦ hCc j
    have hKmono : Monotone K := Set.monotone_accumulate
    have hKμ : ∀ (m : ℕ) (i : ι), μ i (K m)ᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m i ↦
      (measure_mono (compl_subset_compl.2 (Set.subset_accumulate (x := m)))).trans (hCμ m i)
    let Kinf : Set X := ⋃ m : ℕ, K m
    have hKinf_compl_zero : ∀ i : ι, μ i Kinfᶜ = 0 := by
      intro i
      refine le_antisymm ?_ zero_le
      have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      refine ge_of_tendsto' hlim fun m ↦ ?_
      exact (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans (hKμ m i)
    obtain ⟨f_tilde, hf_cont, hf_inj, hf_emb, -, -, hf_borel_img, -⟩ :=
      exists_continuous_sigmaCompact_embedding hsub K hKc
    have hf_meas : Measurable f_tilde := hf_cont.measurable
    let g_inv : (ℕ → ℝ) → X := fun y ↦ by
      classical
      exact if hy : y ∈ f_tilde '' Kinf then hy.choose else x₀
    have hg_inv_left : ∀ {x : X}, x ∈ Kinf → g_inv (f_tilde x) = x := by
      intro x hx
      have hy : f_tilde x ∈ f_tilde '' Kinf := ⟨x, hx, rfl⟩
      dsimp [g_inv]
      simp only [hy, ↓reduceDIte]
      exact hf_inj hy.choose_spec.1 hx hy.choose_spec.2
    have hg_inv_right : ∀ {y : ℕ → ℝ}, y ∈ f_tilde '' Kinf → f_tilde (g_inv y) = y := by
      intro y hy
      dsimp [g_inv]
      simp only [hy, ↓reduceDIte]
      exact hy.choose_spec.2
    have hg_inv_mem :
        ∀ {L : Set X}, L ⊆ Kinf → ∀ {y : ℕ → ℝ}, y ∈ f_tilde '' L → g_inv y ∈ L := by
      rintro L hL y ⟨x, hxL, rfl⟩
      rwa [hg_inv_left (hL hxL)]
    have hg_inv_meas : Measurable g_inv := by
      classical
      intro B hB
      have hpre : g_inv ⁻¹' B =
          f_tilde '' (B ∩ Kinf) ∪ (if x₀ ∈ B then (f_tilde '' Kinf)ᶜ else ∅) := by
        ext y
        by_cases hy : y ∈ f_tilde '' Kinf
        · obtain ⟨x, hx, rfl⟩ := hy
          simp only [mem_preimage, hg_inv_left hx, mem_union, mem_image, mem_inter_iff]
          constructor
          · intro hxB
            exact Or.inl ⟨x, ⟨hxB, hx⟩, rfl⟩
          · rintro (⟨x', ⟨hx'B, hx'⟩, hx'eq⟩ | hnot)
            · exact (hf_inj hx' hx hx'eq) ▸ hx'B
            · by_cases hx₀ : x₀ ∈ B
              · simp only [hx₀, ↓reduceIte, mem_compl_iff] at hnot
                exact False.elim (hnot ⟨x, hx, rfl⟩)
              · simp only [hx₀, ↓reduceIte, mem_empty_iff_false] at hnot
        · simp only [mem_preimage, mem_union, mem_image, mem_inter_iff]
          have hgy : g_inv y = x₀ := by
            dsimp [g_inv]
            simp only [hy, ↓reduceDIte]
          rw [hgy]
          constructor
          · intro hx₀
            exact Or.inr (by simp only [hx₀, ↓reduceIte, mem_compl_iff]; exact hy)
          · rintro (⟨x, ⟨_, hx⟩, rfl⟩ | hnot)
            · exact False.elim (hy ⟨x, hx, rfl⟩)
            · by_cases hx₀ : x₀ ∈ B
              · exact hx₀
              · simp only [hx₀, ↓reduceIte, mem_empty_iff_false] at hnot
      rw [hpre]
      have hB_borel : MeasurableSet[borel X] B := by rwa [← BorelSpace.measurable_eq (α := X)]
      have himg_B : MeasurableSet (f_tilde '' (B ∩ Kinf)) := hf_borel_img B hB_borel
      have himg_Kinf : MeasurableSet (f_tilde '' Kinf) := by
        have h1 := hf_borel_img univ MeasurableSet.univ
        simpa using h1
      refine himg_B.union ?_
      by_cases hx₀ : x₀ ∈ B
      · simp only [hx₀, ↓reduceIte]
        exact himg_Kinf.compl
      · simp only [hx₀, ↓reduceIte]
        exact .empty
    let Ψ : (ℕ → ℝ) → ℕ := fun y ↦ by
      classical
      exact if hy : ∃ m : ℕ, y ∈ f_tilde '' K m then Nat.find hy + 1 else 0
    have hΨ_iff : ∀ (y : ℕ → ℝ) (m : ℕ),
        y ∈ f_tilde '' K m ↔ 1 ≤ Ψ y ∧ Ψ y ≤ m + 1 := by
      intro y m
      classical
      constructor
      · intro hy
        have hex : ∃ k : ℕ, y ∈ f_tilde '' K k := ⟨m, hy⟩
        dsimp [Ψ]
        simp only [hex, ↓reduceDIte]
        exact ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.find_min' hex hy)⟩
      · rintro ⟨h1, hm⟩
        dsimp [Ψ] at h1 hm
        split_ifs at h1 hm with hex
        · have hle : Nat.find hex ≤ m := Nat.succ_le_succ_iff.1 hm
          exact image_mono (hKmono hle) (Nat.find_spec hex)
        · omega
    have hΨ_meas : Measurable Ψ := by
      have h_sing : ∀ k : ℕ, MeasurableSet (Ψ ⁻¹' {k}) := by
        intro k
        have hIm_meas : ∀ m : ℕ, MeasurableSet (f_tilde '' K m) :=
          fun m ↦ ((hKc m).image hf_cont).isClosed.measurableSet
        cases k with
        | zero =>
          have hpre0 : Ψ ⁻¹' {0} = (⋃ m : ℕ, f_tilde '' K m)ᶜ := by
            classical
            ext y
            simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
            dsimp [Ψ]
            split_ifs with hex
            · exact iff_of_false not_false (not_not.2 hex)
            · exact iff_of_true rfl hex
          rw [hpre0]
          exact (MeasurableSet.iUnion hIm_meas).compl
        | succ m =>
          have hpre_s : Ψ ⁻¹' {m + 1} = (f_tilde '' K m) \ ⋃ j < m, f_tilde '' K j := by
            classical
            ext y
            simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, exists_prop,
              not_exists, not_and]
            dsimp [Ψ]
            split_ifs with hex
            · constructor
              · intro heq
                have hfind : Nat.find hex = m := Nat.succ.inj heq
                exact ⟨hfind ▸ Nat.find_spec hex, fun j hj ↦ Nat.find_min hex (hfind ▸ hj)⟩
              · rintro ⟨hm, hlt⟩
                have hfind : Nat.find hex = m := le_antisymm (Nat.find_min' hex hm)
                  (not_lt.1 fun h ↦ hlt _ h (Nat.find_spec hex))
                rw [hfind]
            · exact iff_of_false not_false fun h ↦ hex ⟨m, h.1⟩
          rw [hpre_s]
          exact (hIm_meas m).diff
            (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hIm_meas j)
      intro s _
      rw [show Ψ ⁻¹' s = ⋃ k ∈ s, Ψ ⁻¹' {k} by ext y; simp]
      exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ h_sing k
    let Z_map : X → (ℕ → ℝ) × ℕ := fun x ↦ (f_tilde x, Ψ (f_tilde x))
    have hZ_meas : Measurable Z_map := hf_meas.prodMk (hΨ_meas.comp hf_meas)
    let ν_tilde : ι → ProbabilityMeasure ((ℕ → ℝ) × ℕ) := fun i ↦
      ⟨(μ i).map Z_map,
        (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).2 inferInstance⟩
    have hν_tight :
        IsTightMeasureSet (Set.range fun i : ι ↦ (ν_tilde i : Measure ((ℕ → ℝ) × ℕ))) := by
      rw [isTightMeasureSet_range_iff_ofReal]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      let K_tilde : Set ((ℕ → ℝ) × ℕ) := (f_tilde '' K m) ×ˢ (Finset.Icc 1 (m + 1) : Set ℕ)
      refine ⟨K_tilde, ((hKc m).image hf_cont).prod (Finset.finite_toSet _).isCompact, fun i ↦ ?_⟩
      change ((μ i).map Z_map) K_tildeᶜ ≤ ENNReal.ofReal ε
      have hKt_meas : MeasurableSet K_tildeᶜ :=
        (((hKc m).image hf_cont).prod
          (Finset.finite_toSet _).isCompact).isClosed.measurableSet.compl
      rw [Measure.map_apply hZ_meas hKt_meas]
      have hsub : Z_map ⁻¹' K_tildeᶜ ⊆ (K m)ᶜ := by
        intro x hx hxKm
        apply hx
        refine ⟨mem_image_of_mem f_tilde hxKm, ?_⟩
        exact Finset.mem_coe.2 (Finset.mem_Icc.2 ((hΨ_iff (f_tilde x) m).1
          (mem_image_of_mem f_tilde hxKm)))
      exact (measure_mono hsub).trans ((hKμ m i).trans (ENNReal.ofReal_le_ofReal hm.le))
    obtain ⟨Φ_Fern, hΦ_Fern⟩ :=
      MeasureTheory.ProbabilityMeasure.exists_ferniqueParametrization (Y := (ℕ → ℝ) × ℕ)
    let Y_tilde : ι → unitInterval → (ℕ → ℝ) × ℕ := fun i ω ↦ Φ_Fern (ν_tilde i) ω
    let Y : ι → unitInterval → X := fun i ω ↦ g_inv (Y_tilde i ω).1
    have hY_meas : ∀ i : ι, Measurable (Y i) :=
      fun i ↦ hg_inv_meas.comp (measurable_fst.comp (hΦ_Fern.measurable (ν_tilde i)))
    have hY_map : ∀ i : ι, (volume : Measure unitInterval).map (Y i) = μ i := by
      intro i
      have hcomp_eq : Y i = (g_inv ∘ Prod.fst) ∘ Y_tilde i := rfl
      have hgf_meas : Measurable (g_inv ∘ (Prod.fst : (ℕ → ℝ) × ℕ → ℕ → ℝ)) :=
        hg_inv_meas.comp measurable_fst
      have hYt_meas : Measurable (Y_tilde i) := hΦ_Fern.measurable (ν_tilde i)
      rw [hcomp_eq, ← Measure.map_map hgf_meas hYt_meas, hΦ_Fern.map_eq (ν_tilde i)]
      change ((μ i).map Z_map).map (g_inv ∘ Prod.fst) = μ i
      rw [Measure.map_map hgf_meas hZ_meas]
      have hae_id : (g_inv ∘ Prod.fst) ∘ Z_map =ᵐ[μ i] id := by
        filter_upwards [compl_mem_ae_iff.2 (hKinf_compl_zero i)] with x hx
        exact hg_inv_left (not_not.1 hx)
      rw [Measure.map_congr hae_id, Measure.map_id]
    refine ⟨Y, hY_meas, hY_map, fun s ↦ ?_⟩
    let S : Set (ProbabilityMeasure ((ℕ → ℝ) × ℕ)) := Set.range fun k : ℕ ↦ ν_tilde (s k)
    have hS_tight : IsTightMeasureSet {((ν : ProbabilityMeasure ((ℕ → ℝ) × ℕ)) :
        Measure ((ℕ → ℝ) × ℕ)) | ν ∈ S} := by
      refine hν_tight.subset ?_
      rintro _ ⟨ν, ⟨k, rfl⟩, rfl⟩
      exact ⟨s k, rfl⟩
    have hS_comp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hS_tight
    obtain ⟨ν_inf, -, φ, hφ_mono, hφ_lim⟩ :=
      hS_comp.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
    let Y_inf : unitInterval → X := fun ω ↦ g_inv (Φ_Fern ν_inf ω).1
    have hYinf_meas : Measurable Y_inf :=
      hg_inv_meas.comp (measurable_fst.comp (hΦ_Fern.measurable ν_inf))
    have h_ae_lim : ∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun k ↦ Y_tilde (s (φ k)) ω) atTop (𝓝 (Φ_Fern ν_inf ω)) :=
      (hΦ_Fern.tendsto_iff_ae_tendsto (fun k ↦ ν_tilde (s (φ k))) ν_inf).1 hφ_lim
    have h_ae_mem : ∀ i : ι, ∀ᵐ ω ∂(volume : Measure unitInterval),
        (Y_tilde i ω).1 ∈ f_tilde '' Kinf := by
      intro i
      rw [ae_iff]
      have hImg_meas : MeasurableSet (f_tilde '' Kinf) := by
        have h1 := hf_borel_img univ MeasurableSet.univ
        simpa using h1
      have hset : {ω : unitInterval | ¬ (Y_tilde i ω).1 ∈ f_tilde '' Kinf} =
          Y_tilde i ⁻¹' (Prod.fst ⁻¹' (f_tilde '' Kinf)ᶜ) := rfl
      rw [hset, ← Measure.map_apply (hΦ_Fern.measurable (ν_tilde i))
        (measurable_fst hImg_meas.compl), hΦ_Fern.map_eq (ν_tilde i)]
      change ((μ i).map Z_map) (Prod.fst ⁻¹' (f_tilde '' Kinf)ᶜ) = 0
      rw [Measure.map_apply hZ_meas (measurable_fst hImg_meas.compl)]
      have hsub : Z_map ⁻¹' (Prod.fst ⁻¹' (f_tilde '' Kinf)ᶜ) ⊆ Kinfᶜ := fun x hx hxk ↦
        hx (mem_image_of_mem f_tilde hxk)
      exact measure_mono_null hsub (hKinf_compl_zero i)
    have h_ae_psi : ∀ i : ι, ∀ᵐ ω ∂(volume : Measure unitInterval),
        (Y_tilde i ω).2 = Ψ (Y_tilde i ω).1 := by
      intro i
      rw [ae_iff]
      let EqSet : Set ((ℕ → ℝ) × ℕ) := {p : (ℕ → ℝ) × ℕ | p.2 = Ψ p.1}
      have hEq_meas : MeasurableSet EqSet :=
        measurableSet_eq_fun measurable_snd (hΨ_meas.comp measurable_fst)
      have hset : {ω : unitInterval | ¬ (Y_tilde i ω).2 = Ψ (Y_tilde i ω).1} =
          Y_tilde i ⁻¹' EqSetᶜ := rfl
      rw [hset, ← Measure.map_apply (hΦ_Fern.measurable (ν_tilde i)) hEq_meas.compl,
        hΦ_Fern.map_eq (ν_tilde i)]
      change ((μ i).map Z_map) EqSetᶜ = 0
      rw [Measure.map_apply hZ_meas hEq_meas.compl]
      have hemp : Z_map ⁻¹' EqSetᶜ = ∅ := by
        ext x
        simp [EqSet, Z_map]
      rw [hemp, measure_empty]
    let Ω₀ : Set unitInterval :=
      {ω : unitInterval |
        Tendsto (fun k ↦ Y_tilde (s (φ k)) ω) atTop (𝓝 (Φ_Fern ν_inf ω)) ∧
        (∀ k : ℕ, (Y_tilde (s (φ k)) ω).1 ∈ f_tilde '' Kinf) ∧
        (∀ k : ℕ, (Y_tilde (s (φ k)) ω).2 = Ψ (Y_tilde (s (φ k)) ω).1)}
    have hΩ₀_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), ω ∈ Ω₀ := by
      filter_upwards [h_ae_lim, ae_all_iff.2 fun k ↦ h_ae_mem (s (φ k)),
        ae_all_iff.2 fun k ↦ h_ae_psi (s (φ k))] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have h_tendsto_ae : ∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun k ↦ Y (s (φ k)) ω) atTop (𝓝 (Y_inf ω)) := by
      filter_upwards [hΩ₀_ae] with ω ⟨hlim, hmem, hpsi⟩
      have hlim_fst : Tendsto (fun k ↦ (Y_tilde (s (φ k)) ω).1) atTop (𝓝 (Φ_Fern ν_inf ω).1) :=
        continuous_fst.continuousAt.tendsto.comp hlim
      have hlim_snd : Tendsto (fun k ↦ (Y_tilde (s (φ k)) ω).2) atTop (𝓝 (Φ_Fern ν_inf ω).2) :=
        continuous_snd.continuousAt.tendsto.comp hlim
      obtain ⟨K₀, hK₀⟩ :=
        eventually_atTop.1 (hlim_snd ((isOpen_discrete {(Φ_Fern ν_inf ω).2}).mem_nhds rfl))
      let M₀ : ℕ :=
        max (Finset.sup (Finset.range (K₀ + 1)) fun k ↦ (Y_tilde (s (φ k)) ω).2)
          (Φ_Fern ν_inf ω).2
      have hle_M₀ : ∀ k : ℕ, (Y_tilde (s (φ k)) ω).2 ≤ M₀ := by
        intro k
        by_cases hk : k < K₀ + 1
        · have hsup : (Y_tilde (s (φ k)) ω).2 ≤
              (Finset.range (K₀ + 1)).sup (fun k ↦ (Y_tilde (s (φ k)) ω).2) :=
            Finset.le_sup (f := fun k ↦ (Y_tilde (s (φ k)) ω).2) (Finset.mem_range.2 hk)
          exact hsup.trans (le_max_left _ _)
        · have heq_k : (Y_tilde (s (φ k)) ω).2 = (Φ_Fern ν_inf ω).2 := hK₀ k (by omega)
          rw [heq_k]
          exact le_max_right _ _
      have hge_one : ∀ k : ℕ, 1 ≤ (Y_tilde (s (φ k)) ω).2 := by
        intro k
        obtain ⟨x, hx, hxeq⟩ := hmem k
        obtain ⟨m, hxm⟩ := mem_iUnion.1 hx
        have hy_m : (Y_tilde (s (φ k)) ω).1 ∈ f_tilde '' K m := ⟨x, hxm, hxeq⟩
        rw [hpsi k]
        exact ((hΨ_iff _ m).1 hy_m).1
      have hmem_KM : ∀ k : ℕ, (Y_tilde (s (φ k)) ω).1 ∈ f_tilde '' K M₀ := by
        intro k
        rw [hΨ_iff, ← hpsi k]
        exact ⟨hge_one k, (hle_M₀ k).trans (Nat.le_succ M₀)⟩
      have himg_closed : IsClosed (f_tilde '' K M₀) := ((hKc M₀).image hf_cont).isClosed
      have hlim_in_KM : (Φ_Fern ν_inf ω).1 ∈ f_tilde '' K M₀ :=
        himg_closed.mem_of_tendsto hlim_fst (Eventually.of_forall hmem_KM)
      have hYk_mem : ∀ k : ℕ, Y (s (φ k)) ω ∈ K M₀ := fun k ↦
        hg_inv_mem (subset_iUnion K M₀) (hmem_KM k)
      have hYinf_mem : Y_inf ω ∈ K M₀ :=
        hg_inv_mem (subset_iUnion K M₀) hlim_in_KM
      have hemb_M := hf_emb (K M₀) (hKc M₀) (subset_iUnion K M₀)
      let yk : ℕ → K M₀ := fun k ↦ ⟨Y (s (φ k)) ω, hYk_mem k⟩
      let yinf : K M₀ := ⟨Y_inf ω, hYinf_mem⟩
      have hlim_sub : Tendsto (fun k ↦ (K M₀).domRestrict f_tilde (yk k)) atTop
          (𝓝 ((K M₀).domRestrict f_tilde yinf)) := by
        have heq_k : ∀ k : ℕ, (K M₀).domRestrict f_tilde (yk k) = (Y_tilde (s (φ k)) ω).1 :=
          fun k ↦ hg_inv_right (image_mono (subset_iUnion K M₀) (hmem_KM k))
        have heq_inf : (K M₀).domRestrict f_tilde yinf = (Φ_Fern ν_inf ω).1 :=
          hg_inv_right (image_mono (subset_iUnion K M₀) hlim_in_KM)
        simpa only [heq_k, heq_inf] using hlim_fst
      have hlim_K : Tendsto yk atTop (𝓝 yinf) := hemb_M.tendsto_nhds_iff.2 hlim_sub
      exact continuous_subtype_val.continuousAt.tendsto.comp hlim_K
    have h_strong_tight : ∀ ε : ℝ, 0 < ε → ∃ L : Set X, IsCompact L ∧
        ENNReal.ofReal (1 - ε) <
          (volume : Measure unitInterval) {ω | ∀ k : ℕ, Y (s (φ k)) ω ∈ L} := by
      intro ε hε
      let A : ℕ → Set unitInterval := fun r ↦
        Ω₀ ∩ {ω : unitInterval | ∀ k : ℕ, (Y_tilde (s (φ k)) ω).2 ≤ r + 1}
      have hA_mono : Monotone A := fun r₁ r₂ hr ω ⟨hω0, hωr⟩ ↦
        ⟨hω0, fun k ↦ (hωr k).trans (Nat.succ_le_succ hr)⟩
      have hA_iUnion : ⋃ r : ℕ, A r = Ω₀ := by
        refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun ω hω0 ↦ ?_
        have hlim := hω0.1
        have hlim_snd : Tendsto (fun k ↦ (Y_tilde (s (φ k)) ω).2) atTop (𝓝 (Φ_Fern ν_inf ω).2) :=
          continuous_snd.continuousAt.tendsto.comp hlim
        obtain ⟨K₀, hK₀⟩ :=
          eventually_atTop.1 (hlim_snd ((isOpen_discrete {(Φ_Fern ν_inf ω).2}).mem_nhds rfl))
        let M₀ : ℕ :=
          max (Finset.sup (Finset.range (K₀ + 1)) fun k ↦ (Y_tilde (s (φ k)) ω).2)
            (Φ_Fern ν_inf ω).2
        refine mem_iUnion.2 ⟨M₀, hω0, fun k ↦ ?_⟩
        have hle : (Y_tilde (s (φ k)) ω).2 ≤ M₀ := by
          by_cases hk : k < K₀ + 1
          · have hsup : (Y_tilde (s (φ k)) ω).2 ≤
                (Finset.range (K₀ + 1)).sup (fun k ↦ (Y_tilde (s (φ k)) ω).2) :=
              Finset.le_sup (f := fun k ↦ (Y_tilde (s (φ k)) ω).2) (Finset.mem_range.2 hk)
            exact hsup.trans (le_max_left _ _)
          · have heq_k : (Y_tilde (s (φ k)) ω).2 = (Φ_Fern ν_inf ω).2 := hK₀ k (by omega)
            rw [heq_k]
            exact le_max_right _ _
        exact hle.trans (Nat.le_succ M₀)
      have hΩ₀_one : (volume : Measure unitInterval) Ω₀ = 1 := by
        have hcompl : (volume : Measure unitInterval) Ω₀ᶜ = 0 := ae_iff.1 hΩ₀_ae
        have h1 : (1 : ℝ≥0∞) ≤
            (volume : Measure unitInterval) Ω₀ + (volume : Measure unitInterval) Ω₀ᶜ := by
          rw [← measure_univ (μ := (volume : Measure unitInterval))]
          exact (measure_mono (Set.union_compl_self Ω₀).symm.subset).trans
            (measure_union_le Ω₀ Ω₀ᶜ)
        rw [hcompl, add_zero] at h1
        exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) h1
      have hsup : ⨆ r : ℕ, (volume : Measure unitInterval) (A r) = 1 := by
        rw [← hA_mono.measure_iUnion, hA_iUnion, hΩ₀_one]
      have hlt : ENNReal.ofReal (1 - ε) < ⨆ r : ℕ, (volume : Measure unitInterval) (A r) := by
        rw [hsup, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
      obtain ⟨r, hr⟩ := lt_iSup_iff.1 hlt
      refine ⟨K r, hKc r, hr.trans_le (measure_mono fun ω ⟨hω0, hωr⟩ k ↦ ?_)⟩
      obtain ⟨_, hmem, hpsi⟩ := hω0
      obtain ⟨x, hx, hxeq⟩ := hmem k
      obtain ⟨m, hxm⟩ := mem_iUnion.1 hx
      have h1 : 1 ≤ Ψ (Y_tilde (s (φ k)) ω).1 := ((hΨ_iff _ m).1 ⟨x, hxm, hxeq⟩).1
      have h2 : Ψ (Y_tilde (s (φ k)) ω).1 ≤ r + 1 := hpsi k ▸ hωr k
      exact hg_inv_mem (subset_iUnion K r) ((hΨ_iff _ r).2 ⟨h1, h2⟩)
    exact ⟨φ, Y_inf, hφ_mono, hYinf_meas, h_tendsto_ae, h_strong_tight⟩

/-- **Corollary `\ref{cor:DPT}` (Strong Direct Prohorov Theorem)**: Given any uniformly `τ`-tight
family `{μ_i}_{i ∈ ι}` of Borel probability measures on a submetric space `(X, τ)` and any
sequence `k ↦ μ (s k)`, there exist a strictly monotone subsequence `φ`, Borel measurable random
elements `Y : ℕ → unitInterval → X` and `Y_inf : unitInterval → X` on `(unitInterval, volume)`
such that `Y k` has law `μ (s (φ k))` and `Y k → Y_inf` almost surely (and almost surely in
compacts). -/
theorem exists_subseq_ae_skorokhod_of_uniformly_tauTight {X ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (hsub : IsSubmetricSpace X)
    (μ : ι → Measure X) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (htight : IsTightMeasureSet (Set.range μ)) (s : ℕ → ι) :
    ∃ (φ : ℕ → ℕ) (Y : ℕ → unitInterval → X) (Y_inf : unitInterval → X),
      StrictMono φ ∧
      (∀ k, Measurable (Y k)) ∧
      Measurable Y_inf ∧
      (∀ k, (volume : Measure unitInterval).map (Y k) = μ (s (φ k))) ∧
      TendstoAEInCompacts (volume : Measure unitInterval) Y Y_inf := by
  obtain ⟨Y₀, hY₀_meas, hY₀_map, hY₀_sub⟩ :=
    admitsSkorokhodParametrization_of_uniformly_tauTight hsub μ hprob htight
  obtain ⟨φ, Y_inf, hφ, hYinf_meas, hlim⟩ := hY₀_sub s
  exact ⟨φ, fun k ↦ Y₀ (s (φ k)), Y_inf, hφ, fun k ↦ hY₀_meas _, hYinf_meas,
    fun k ↦ hY₀_map _, hlim⟩

private lemma thinMeasure_eq_of_eq_on_isCompact {X : Type*} [τ : TopologicalSpace X] [T2Space X]
    {μ ν : @MeasureTheory.Measure X (thinMeasurableSpace X)}
    (hμ : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) μ)
    (hν : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) ν)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ})
    (h_agree : ∀ K : Set X, IsCompact K → μ K = ν K) : μ = ν := by
  have htight_real :=
    (@isTightMeasureSet_singleton_iff_ofReal X τ (thinMeasurableSpace X) μ).1 htight
  have hex : ∀ n : ℕ, ∃ C : Set X, IsCompact C ∧ μ Cᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ htight_real (1 / ((n : ℝ) + 1)) (by positivity)
  choose C hCc hCμ using hex
  let K : ℕ → Set X := Set.accumulate C
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ by
    change IsCompact (Set.accumulate C n)
    rw [Set.accumulate_def]
    exact (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hCc i
  have hKmono : Monotone K := Set.monotone_accumulate
  have hKcompl : ∀ n, μ (K n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    (measure_mono (μ := μ) (compl_subset_compl.2 (Set.subset_accumulate (x := n)))).trans (hCμ n)
  let Kinf : Set X := ⋃ n, K n
  have hK_thin : ∀ n, MeasurableSet[thinMeasurableSpace X] (K n) :=
    fun n ↦ measurableSet_thin_of_isCompact (hKc n)
  have hKinf_compl_μ : μ Kinfᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' hlim fun n ↦
      (measure_mono (μ := μ) (compl_subset_compl.2 (subset_iUnion K n))).trans (hKcompl n)
  have hKinf_compl_ν : ν Kinfᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto' hlim fun n ↦ ?_
    refine (measure_mono (μ := ν) (compl_subset_compl.2 (subset_iUnion K n))).trans ?_
    have hνc : ν (K n)ᶜ = μ (K n)ᶜ := by
      let _ : MeasurableSpace X := thinMeasurableSpace X
      have hμ_fin : IsFiniteMeasure μ := by have _ := hμ; infer_instance
      have hν_fin : IsFiniteMeasure ν := by have _ := hν; infer_instance
      rw [measure_compl (hK_thin n) (measure_ne_top ν _),
        measure_compl (hK_thin n) (measure_ne_top μ _),
        @measure_univ X (thinMeasurableSpace X) ν hν,
        @measure_univ X (thinMeasurableSpace X) μ hμ,
        h_agree (K n) (hKc n)]
    exact hνc ▸ hKcompl n
  have hpi : IsPiSystem {K : Set X | IsCompact K} := fun _ h1 _ h2 _ ↦ h1.inter h2
  have h_inter_K : ∀ n : ℕ, ∀ A : Set X, MeasurableSet[thinMeasurableSpace X] A →
      μ (A ∩ K n) = ν (A ∩ K n) := by
    let _ : MeasurableSpace X := thinMeasurableSpace X
    have hμ_fin : IsFiniteMeasure μ := by have _ := hμ; infer_instance
    have hν_fin : IsFiniteMeasure ν := by have _ := hν; infer_instance
    intro n A hA
    induction A, hA using MeasurableSpace.induction_on_inter
      (s := {K : Set X | IsCompact K}) (thinMeasurableSpace_def X) hpi with
    | empty => simp
    | basic C hC => exact h_agree (C ∩ K n) (hC.inter (hKc n))
    | compl A hA ih =>
      have hdiff : Aᶜ ∩ K n = K n \ (A ∩ K n) := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [hdiff,
        measure_sdiff inter_subset_right (hA.inter (hK_thin n)).nullMeasurableSet
          (measure_ne_top μ _),
        measure_sdiff inter_subset_right (hA.inter (hK_thin n)).nullMeasurableSet
          (measure_ne_top ν _),
        h_agree (K n) (hKc n), ih]
    | iUnion f hdisj hf ih =>
      rw [Set.iUnion_inter,
        measure_iUnion (hdisj.mono fun i j hij ↦ hij.mono inter_subset_left inter_subset_left)
          (fun i ↦ (hf i).inter (hK_thin n)),
        measure_iUnion (hdisj.mono fun i j hij ↦ hij.mono inter_subset_left inter_subset_left)
          (fun i ↦ (hf i).inter (hK_thin n))]
      exact tsum_congr ih
  let _ : MeasurableSpace X := thinMeasurableSpace X
  refine Measure.ext fun A hA ↦ ?_
  have hKinf_thin : MeasurableSet[thinMeasurableSpace X] Kinf := MeasurableSet.iUnion hK_thin
  have hμ_A : μ A = μ (A ∩ Kinf) := by
    have hdiff : μ (A \ Kinf) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hKinf_compl_μ
    have hu := measure_union (μ := μ) disjoint_inf_sdiff (hA.diff hKinf_thin)
    rw [inter_union_sdiff, hdiff, add_zero] at hu
    exact hu
  have hν_A : ν A = ν (A ∩ Kinf) := by
    have hdiff : ν (A \ Kinf) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hKinf_compl_ν
    have hu := measure_union (μ := ν) disjoint_inf_sdiff (hA.diff hKinf_thin)
    rw [inter_union_sdiff, hdiff, add_zero] at hu
    exact hu
  have hmono_A : Monotone (fun n ↦ A ∩ K n) := fun _ _ h ↦ inter_subset_inter_right A (hKmono h)
  rw [hμ_A, hν_A, show A ∩ Kinf = ⋃ n, A ∩ K n from Set.inter_iUnion _ _,
    hmono_A.measure_iUnion, hmono_A.measure_iUnion]
  exact iSup_congr fun n ↦ h_inter_K n A hA

/-- **Theorem `\ref{th:SkPar}` on `(X, σ(K_τ))`**: any uniformly `τ`-tight family of probability
measures on `thinMeasurableSpace X` in a submetric space admits a Skorokhod parametrization on
`unitInterval`. -/
theorem admitsSkorokhodParametrization_thin_of_uniformly_tauTight {X ι : Type*}
    [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (μ : ι → @MeasureTheory.Measure X (thinMeasurableSpace X))
    (hprob : ∀ i, @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) (μ i))
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ (Set.range μ)) :
    @AdmitsSkorokhodParametrization X ι τ (thinMeasurableSpace X) μ := by
  have ht2 : T2Space X := hsub.t2Space
  have htight_i : ∀ i : ι, @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ i} := fun i ↦
    htight.subset (singleton_subset_iff.2 ⟨i, rfl⟩)
  have hex : ∀ i : ι, ∃ μ_tilde : @MeasureTheory.Measure X (borel X),
      @MeasureTheory.IsProbabilityMeasure X (borel X) μ_tilde ∧
      (∀ K : Set X, IsCompact K → μ_tilde K = μ i K) := by
    intro i
    obtain ⟨μ_tilde, hprob_t, hagree, -⟩ :=
      exists_unique_tauRegular_tauRadon_extension hsub (μ i) (hprob i) (htight_i i)
    exact ⟨μ_tilde, hprob_t, hagree⟩
  choose μ_tilde hprob_tilde hagree_tilde using hex
  have htight_tilde : @IsTightMeasureSet X (borel X) τ (Set.range μ_tilde) := by
    rw [@isTightMeasureSet_range_iff_ofReal X ι τ (borel X)]
    have htight_r :=
      (@isTightMeasureSet_range_iff_ofReal X ι τ (thinMeasurableSpace X) μ).1 htight
    intro ε hε
    obtain ⟨K, hKc, hKμ⟩ := htight_r ε hε
    refine ⟨K, hKc, fun i ↦ ?_⟩
    have hK_thin : MeasurableSet[thinMeasurableSpace X] K := measurableSet_thin_of_isCompact hKc
    have hK_borel : MeasurableSet[borel X] K := thinMeasurableSpace_le_borel K hK_thin
    have hcomp_eq : μ_tilde i Kᶜ = μ i Kᶜ := by
      have h1 : μ_tilde i Kᶜ = 1 - μ_tilde i K := by
        let _ : MeasurableSpace X := borel X
        have h_prob_i : IsProbabilityMeasure (μ_tilde i) := hprob_tilde i
        rw [measure_compl hK_borel (measure_ne_top _ _), measure_univ]
      have h2 : μ i Kᶜ = 1 - μ i K := by
        let _ : MeasurableSpace X := thinMeasurableSpace X
        have h_prob_i : IsProbabilityMeasure (μ i) := hprob i
        rw [measure_compl hK_thin (measure_ne_top _ _), measure_univ]
      rw [h1, h2, hagree_tilde i K hKc]
    rw [hcomp_eq]
    exact hKμ i
  have hborel_param : @AdmitsSkorokhodParametrization X ι τ (borel X) μ_tilde := by
    let _ : MeasurableSpace X := borel X
    have _ : BorelSpace X := ⟨rfl⟩
    exact admitsSkorokhodParametrization_of_uniformly_tauTight
      hsub μ_tilde hprob_tilde htight_tilde
  obtain ⟨Y, hY_meas, hY_map, hY_sub⟩ := hborel_param
  have hmono_meas : ∀ {Z : unitInterval → X},
      @Measurable unitInterval X _ (borel X) Z →
      @Measurable unitInterval X _ (thinMeasurableSpace X) Z :=
    fun hZ ↦ hZ.mono le_rfl thinMeasurableSpace_le_borel
  refine ⟨Y, fun i ↦ hmono_meas (hY_meas i), fun i ↦ ?_, fun s ↦ ?_⟩
  · let ν : @MeasureTheory.Measure X (thinMeasurableSpace X) :=
      @MeasureTheory.Measure.map unitInterval X _ (thinMeasurableSpace X) (Y i)
        (volume : Measure unitInterval)
    have hν_prob : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) ν := by
      let _ : MeasurableSpace X := thinMeasurableSpace X
      exact (Measure.isProbabilityMeasure_map_iff (hmono_meas (hY_meas i)).aemeasurable).2
        inferInstance
    refine (thinMeasure_eq_of_eq_on_isCompact (hprob i) hν_prob (htight_i i) fun K hKc ↦ ?_).symm
    have hK_thin : MeasurableSet[thinMeasurableSpace X] K := measurableSet_thin_of_isCompact hKc
    have hK_borel : MeasurableSet[borel X] K := thinMeasurableSpace_le_borel K hK_thin
    have hmap_val : ν K = (volume : Measure unitInterval) (Y i ⁻¹' K) :=
      @Measure.map_apply unitInterval X _ (thinMeasurableSpace X) (volume : Measure unitInterval)
        (Y i) (hmono_meas (hY_meas i)) K hK_thin
    have hmap_borel : μ_tilde i K = (volume : Measure unitInterval) (Y i ⁻¹' K) := by
      rw [← hY_map i]
      exact @Measure.map_apply unitInterval X _ (borel X) (volume : Measure unitInterval)
        (Y i) (hY_meas i) K hK_borel
    rw [hmap_val, ← hmap_borel, hagree_tilde i K hKc]
  · obtain ⟨φ, Y_inf, hφ, hYinf_meas, hlim⟩ := hY_sub s
    exact ⟨φ, Y_inf, hφ, hmono_meas hYinf_meas, hlim⟩

/-- **Corollary `\ref{cor:DPT}` on `(X, σ(K_τ))`**: given a uniformly `τ`-tight family of
probability measures on `thinMeasurableSpace X` in a submetric space and any sequence
`k ↦ μ (s k)`, there exist a strictly monotone subsequence `φ` and `SubmetricRandomElement`s
`Y k, Y_inf` on `unitInterval` with laws `μ (s (φ k))` converging almost surely in compacts. -/
theorem exists_subseq_ae_skorokhod_thin_of_uniformly_tauTight {X ι : Type*}
    [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (μ : ι → @MeasureTheory.Measure X (thinMeasurableSpace X))
    (hprob : ∀ i, @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) (μ i))
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ (Set.range μ)) (s : ℕ → ι) :
    ∃ (φ : ℕ → ℕ) (Y : ℕ → unitInterval → X) (Y_inf : unitInterval → X),
      StrictMono φ ∧
      (∀ k, SubmetricRandomElement (Y k)) ∧
      SubmetricRandomElement Y_inf ∧
      (∀ k, @MeasureTheory.Measure.map unitInterval X _ (thinMeasurableSpace X) (Y k)
        (volume : Measure unitInterval) = μ (s (φ k))) ∧
      TendstoAEInCompacts (volume : Measure unitInterval) Y Y_inf := by
  obtain ⟨Y₀, hY₀_meas, hY₀_map, hY₀_sub⟩ :=
    admitsSkorokhodParametrization_thin_of_uniformly_tauTight hsub μ hprob htight
  obtain ⟨φ, Y_inf, hφ, hYinf_meas, hlim⟩ := hY₀_sub s
  exact ⟨φ, fun k ↦ Y₀ (s (φ k)), Y_inf, hφ,
    fun k ↦ (submetricRandomElement_iff _).2 (hY₀_meas _),
    (submetricRandomElement_iff _).2 hYinf_meas, fun k ↦ hY₀_map _, hlim⟩

end

end

end Papers.arxiv_2610_35661
