module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.Stability
public import Papers.arxiv_2601_17930.WorkedExample
public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sensitivity Bounds for Angle Precision and Finite-Shot Sampling

Formalization of `subsec:sensitivity` (`rem:hoeffding_tv`, `cor:combined_bound`, and
`rem:separation`) of Falco, Falco-Pomares, and Matthies, *A Rigorous and Self-Contained Proof of
the Grover-Rudolph State Preparation Algorithm* (`arXiv:2601.17930v2`), using standard Lean axioms.

## Main declarations

- **Hoeffding bound for empirical total variation** (`rem:hoeffding_tv`):
  `hoeffding_tvDist_empirical`, `hoeffding_tv_bound`, `hoeffding_tv_shots`,
  `quantized_angle_tv_bound`, `abs_gridRound_pi_div_pow_sub_le`,
  `quantized_angle_tv_bound_gridRound`.
- **Combined quantization and shot-noise bounds** (`cor:combined_bound`):
  `combined_angle_shot_bound`, `combined_quantized_shot_bound`, `combined_gridRound_shot_bound`,
  `combined_physical_ry_shot_bound`, `physical_ry_gridRound_eq`,
  `combined_physical_ry_quantized_shot_bound`, `combined_design_rule`,
  `design_rule_bit_depth_iff`, `design_rule_of_logb_two_mul`,
  `erratum_design_rule_bit_depth_factor_two`, `combined_design_rule_log`,
  `combined_design_rule_paper_log`.
- **Joint non-vacuity witness**: `sensitivity_bounds_nonvacuous`.

## Source correspondence

- `arXiv:2601.17930v2`, `subsec:sensitivity`:
  - `rem:hoeffding_tv`: `hoeffding_tvDist_empirical`, `hoeffding_tv_bound`, `hoeffding_tv_shots`,
    `quantized_angle_tv_bound`, `quantized_angle_tv_bound_gridRound`.
  - `cor:combined_bound`:
    - `eq:combined_bound`: `combined_angle_shot_bound`, `combined_physical_ry_shot_bound`.
    - `eq:combined_bound_bits`: `combined_quantized_shot_bound`, `combined_gridRound_shot_bound`,
      `physical_ry_gridRound_eq`, `combined_physical_ry_quantized_shot_bound`.
    - `eq:design_rule` and bit-depth rule: `combined_design_rule`, `design_rule_bit_depth_iff`,
      `design_rule_of_logb_two_mul`, `erratum_design_rule_bit_depth_factor_two`,
      `combined_design_rule_log`, `combined_design_rule_paper_log`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2601_17930

/-! ### 1. Hoeffding Bound for Empirical Total Variation (`rem:hoeffding_tv`) -/

section HoeffdingTV

private theorem tvDist_eq_sup'_eventProb_sub {α : Type*} [Fintype α] (p q : PMF α) :
    p.tvDist q =
      Finset.univ.sup' Finset.univ_nonempty (fun B : Finset α ↦ q.eventProb B - p.eventProb B) := by
  classical
  refine le_antisymm ?_ ?_
  · let B : Finset α := Finset.univ.filter (fun i ↦ (p i).toReal ≤ (q i).toReal)
    have htv : p.tvDist q = q.eventProb B - p.eventProb B := by
      rw [PMF.tvDist_comm, PMF.tvDist_eq_sum_pos, PMF.eventProb_def, PMF.eventProb_def,
        Finset.sum_sub_distrib]
    exact htv ▸ Finset.le_sup' (fun C : Finset α ↦ q.eventProb C - p.eventProb C)
      (Finset.mem_univ B)
  · refine Finset.sup'_le _ _ fun B _ ↦ ?_
    have hle := (le_abs_self _).trans (PMF.abs_eventProb_sub_le_tvDist q p B)
    rwa [PMF.tvDist_comm] at hle

private theorem lt_tvDist_iff_exists_finset {α : Type*} [Fintype α] {p q : PMF α} {t : ℝ} :
    t < p.tvDist q ↔ ∃ B : Finset α, t < q.eventProb B - p.eventProb B := by
  rw [tvDist_eq_sup'_eventProb_sub]
  constructor
  · intro h
    obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun C : Finset α ↦ q.eventProb C - p.eventProb C)
    exact ⟨B, hB ▸ h⟩
  · rintro ⟨B, hB⟩
    exact hB.trans_le (Finset.le_sup' (fun C : Finset α ↦ q.eventProb C - p.eventProb C)
      (Finset.mem_univ B))

private theorem nonempty_of_pmf {α : Type*} (p : PMF α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have hsum : (∑' a : α, p a) = 0 := tsum_empty
  have h1 : (0 : ENNReal) = 1 := hsum.symm.trans p.tsum_coe
  exact zero_ne_one h1

private theorem measurable_empirical_eventProb {α Ω : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → α} (hX : ∀ i : Fin S, Measurable (X i))
    (B : Finset α) :
    Measurable (fun ω ↦ (PMF.empirical hS (fun i ↦ X i ω)).eventProb B) := by
  have heq :
      (fun ω ↦ (PMF.empirical hS (fun i ↦ X i ω)).eventProb B) =
        fun ω ↦ (∑ i : Fin S, if X i ω ∈ B then (1 : ℝ) else 0) / (S : ℝ) := by
    funext ω
    rw [PMF.eventProb_empirical, Finset.sum_boole]
  rw [heq]
  refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (S : ℝ)
  exact (Measurable.of_discrete (f := fun a : α ↦ if a ∈ B then (1 : ℝ) else 0)).comp (hX i)

private theorem measurable_tvDist_empirical {α Ω : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    (p : PMF α) {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → α} (hX : ∀ i : Fin S, Measurable (X i)) :
    Measurable (fun ω ↦ p.tvDist (PMF.empirical hS (fun i ↦ X i ω))) := by
  have heq :
      (fun ω ↦ p.tvDist (PMF.empirical hS (fun i ↦ X i ω))) =
        fun ω ↦ (1 / 2 : ℝ) *
          ∑ a : α, |(p a).toReal - (PMF.empirical hS (fun i ↦ X i ω)).eventProb {a}| := by
    funext ω
    rw [PMF.tvDist_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PMF.eventProb_singleton]
  rw [heq]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun a _ ↦ ?_) (1 / 2 : ℝ)
  exact continuous_abs.measurable.comp
    (measurable_const.sub (measurable_empirical_eventProb hS hX {a}))

private theorem integral_indicator_eq_eventProb {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]
    {p : PMF α} {μ : Measure Ω} {X : Ω → α}
    (hX_meas : Measurable X) (hX_map : Measure.map X μ = p.toMeasure)
    (B : Finset α) :
    ∫ ω, (if X ω ∈ B then (1 : ℝ) else 0) ∂μ = p.eventProb B := by
  have hind : (fun ω ↦ if X ω ∈ B then (1 : ℝ) else 0) =
      (X ⁻¹' (B : Set α)).indicator (1 : Ω → ℝ) := by
    funext ω
    by_cases h : X ω ∈ B <;> simp [h]
  rw [hind, integral_indicator_one (hX_meas MeasurableSet.of_discrete),
    PMF.eventProb_eq_measureReal, measureReal_def, measureReal_def, ← hX_map,
    Measure.map_apply hX_meas MeasurableSet.of_discrete]

private theorem measureReal_eventProb_empirical_sub_gt_le {α Ω : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (p : PMF α)
    [MeasurableSpace Ω] {μ : Measure Ω} {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → α}
    (hIID : ProbabilityTheory.IsIIDSample X p.toMeasure μ)
    (B : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < (PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B} ≤
      Real.exp (-2 * (S : ℝ) * t ^ 2) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  let Y : Fin S → Ω → ℝ := fun i ω ↦ if X i ω ∈ B then (1 : ℝ) else 0
  let Z : Fin S → Ω → ℝ := fun i ω ↦ Y i ω - p.eventProb B
  have hY_meas : ∀ i : Fin S, Measurable (Y i) := fun i ↦
    (Measurable.of_discrete (f := fun a : α ↦ if a ∈ B then (1 : ℝ) else 0)).comp
      (hIID.measurable i)
  have hY_int : ∀ i : Fin S, ∫ ω, Y i ω ∂μ = p.eventProb B := fun i ↦
    integral_indicator_eq_eventProb (hIID.measurable i) (hIID.map_eq i) B
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin S)),
      ProbabilityTheory.HasSubgaussianMGF (Z i) (1 / 4 : ℝ≥0) μ := by
    intro i _
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
      (X := Y i) (a := (0 : ℝ)) (b := 1)
      (hY_meas i).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [Y]; split_ifs <;> norm_num)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
      norm_num
    rw [hc, hY_int i] at hsg
    exact hsg
  have hindep : ProbabilityTheory.iIndepFun Z μ :=
    hIID.iIndepFun.comp
      (fun (_ : Fin S) (a : α) ↦ (if a ∈ B then (1 : ℝ) else 0) - p.eventProb B)
      (fun _ ↦ Measurable.of_discrete)
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep hsubG (mul_nonneg hSpos.le ht)
  have hsub :
      {ω | t < (PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B} ⊆
        {ω | (S : ℝ) * t ≤ ∑ i ∈ (Finset.univ : Finset (Fin S)), Z i ω} := by
    intro ω hω
    change (S : ℝ) * t ≤ ∑ i : Fin S, Z i ω
    have hdiff :
        ((PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B) * (S : ℝ) =
          ∑ i : Fin S, Z i ω := by
      rw [PMF.eventProb_empirical]
      have hcard :
          ((Finset.univ.filter (fun j : Fin S ↦ X j ω ∈ B)).card : ℝ) =
            ∑ i : Fin S, if X i ω ∈ B then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard]
      simp only [Z, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hSne]
    have hlt_mul : t * (S : ℝ) <
        ((PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B) * (S : ℝ) :=
      mul_lt_mul_of_pos_right hω hSpos
    linarith
  have hexp :
      (-((S : ℝ) * t) ^ 2 /
          (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin S)), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) =
        -2 * (S : ℝ) * t ^ 2 := by
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    field_simp [hSne]
    ring
  rw [hexp] at hhoeff
  exact (measureReal_mono hsub).trans hhoeff

/-- Finite-sample Hoeffding concentration bound (`rem:hoeffding_tv`) for the total variation
distance between a finite distribution `p : PMF α` and its `S`-sample empirical distribution
`PMF.empirical hS (fun i ↦ X i ω)`. -/
theorem hoeffding_tvDist_empirical
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → α}
    (hIID : ProbabilityTheory.IsIIDSample X p.toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      Real.sqrt ((Fintype.card α : ℝ) * Real.log (2 / δ) / (2 * S))} := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have : Nonempty α := nonempty_of_pmf p
  let t : ℝ := Real.sqrt ((Fintype.card α : ℝ) * Real.log (2 / δ) / (2 * S))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlog_pos : 0 < Real.log (2 / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    linarith
  have ht_sq : t ^ 2 = (Fintype.card α : ℝ) * Real.log (2 / δ) / (2 * S) :=
    Real.sq_sqrt (by positivity)
  let bad : Set Ω := {ω | t < p.tvDist (PMF.empirical hS (fun i ↦ X i ω))}
  have hmeas_tv : Measurable (fun ω ↦ p.tvDist (PMF.empirical hS (fun i ↦ X i ω))) :=
    measurable_tvDist_empirical p hS hIID.measurable
  have hbad_meas : MeasurableSet bad := measurableSet_lt measurable_const hmeas_tv
  have hcompl :
      {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ t} = badᶜ := by
    ext ω
    simp [bad, not_lt]
  have hbad_union :
      bad = ⋃ B ∈ (Finset.univ : Finset (Finset α)),
        {ω | t < (PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B} := by
    ext ω
    simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact lt_tvDist_iff_exists_finset
  have hbad_le : μ.real bad ≤ δ := by
    rw [hbad_union]
    calc
      μ.real (⋃ B ∈ (Finset.univ : Finset (Finset α)),
          {ω | t < (PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B})
          ≤ ∑ B ∈ (Finset.univ : Finset (Finset α)),
              μ.real {ω | t < (PMF.empirical hS (fun i ↦ X i ω)).eventProb B - p.eventProb B} :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _B ∈ (Finset.univ : Finset (Finset α)), Real.exp (-2 * (S : ℝ) * t ^ 2) := by
        refine Finset.sum_le_sum fun B _ ↦ ?_
        exact measureReal_eventProb_empirical_sub_gt_le p hS hIID B ht_nonneg
      _ = (2 : ℝ) ^ (Fintype.card α) * Real.exp (-2 * (S : ℝ) * t ^ 2) := by
        simp [Finset.sum_const, Fintype.card_finset]
      _ = δ ^ (Fintype.card α) := by
        have harg : -2 * (S : ℝ) * t ^ 2 = (Fintype.card α : ℝ) * Real.log (δ / 2) := by
          have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
          have hmul : -2 * (S : ℝ) * t ^ 2 = -((Fintype.card α : ℝ) * Real.log (2 / δ)) := by
            rw [ht_sq]
            field_simp [hSne]
          rw [hmul, ← mul_neg, ← Real.log_inv (2 / δ), inv_div]
        rw [harg, Real.exp_nat_mul, Real.exp_log (by positivity), ← mul_pow]
        ring_nf
      _ ≤ δ := by
        calc
          δ ^ (Fintype.card α) ≤ δ ^ 1 :=
            pow_le_pow_of_le_one hδ0.le hδ1.le hcard_pos
          _ = δ := pow_one δ
  rw [hcompl, measureReal_compl hbad_meas, probReal_univ]
  linarith

/-- Specialization of `hoeffding_tvDist_empirical` (`rem:hoeffding_tv`) to `n`-qubit
computational-basis outcomes `Fin (2 ^ n)`. -/
theorem hoeffding_tv_bound
    (n : ℕ) (p : PMF (Fin (2 ^ n))) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X p.toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S))} := by
  have h := hoeffding_tvDist_empirical p hS hIID hδ0 hδ1
  simpa [Fintype.card_fin, Nat.cast_pow] using h

/-- Shot-complexity form (`rem:hoeffding_tv`): choosing
`S ≥ 2 ^ n * log (2 / δ) / (2 * ε ^ 2)` guarantees `TV(p, p̂) ≤ ε` with probability at least
`1 - δ`. -/
theorem hoeffding_tv_shots
    (n : ℕ) (p : PMF (Fin (2 ^ n))) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X p.toMeasure μ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hshots : (2 : ℝ) ^ n * Real.log (2 / δ) / (2 * ε ^ 2) ≤ S) :
    1 - δ ≤ μ.real {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hrad : (2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S) ≤ ε ^ 2 := by
    have hmul : (2 : ℝ) ^ n * Real.log (2 / δ) / 2 ≤ (S : ℝ) * ε ^ 2 := by
      have h1 : (2 : ℝ) ^ n * Real.log (2 / δ) / (2 * ε ^ 2) * (2 * ε ^ 2) ≤
          (S : ℝ) * (2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hshots (by positivity)
      have hne : (2 * ε ^ 2 : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hne] at h1
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)) ≤ ε := by
    calc
      Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)) ≤ Real.sqrt (ε ^ 2) :=
        Real.sqrt_le_sqrt hrad
      _ = ε := Real.sqrt_sq hε.le
  have hsub :
      {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
          Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S))} ⊆
        {ω | p.tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} :=
    fun _ hω ↦ hω.trans hsqrt
  exact (hoeffding_tv_bound n p hS hIID hδ0 hδ1).trans (measureReal_mono hsub)

/-- Uniform `b`-bit angle-quantization bound (`rem:hoeffding_tv`): if
`|θ' w - grAngle ϱ w| ≤ π / 2 ^ (b + 1)` at all levels `m < n`, then
`(grPMF ϱ n).tvDist (anglePMF θ' n) ≤ n * π / 2 ^ (b + 1)`. -/
theorem quantized_angle_tv_bound (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ)
    (n b : ℕ)
    (hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Real.pi / 2 ^ (b + 1)) :
    (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ (n : ℝ) * Real.pi / 2 ^ (b + 1) := by
  have h := finite_precision_angles_uniform ϱ θ' n (Real.pi / 2 ^ (b + 1)) hθ
  simpa [mul_div_assoc] using h.trans (min_le_right 1 ((n : ℝ) * (Real.pi / 2 ^ (b + 1))))

/-- Nearest-grid rounding error bound at `b`-bit mesh `Δ = π / 2 ^ b`:
`|gridRound (π / 2 ^ b) x - x| ≤ π / 2 ^ (b + 1)`. -/
theorem abs_gridRound_pi_div_pow_sub_le (b : ℕ) (x : ℝ) :
    |gridRound (Real.pi / 2 ^ b) x - x| ≤ Real.pi / 2 ^ (b + 1) := by
  have hΔ : (0 : ℝ) < Real.pi / 2 ^ b := by positivity
  have h := abs_gridRound_sub_le hΔ x
  simpa [pow_succ, div_div, mul_comm] using h

/-- Concrete `gridRound (π / 2 ^ b)` specialization of `quantized_angle_tv_bound`. -/
theorem quantized_angle_tv_bound_gridRound (ϱ : ℝ → ℝ) (n b : ℕ) :
    (grPMF ϱ n).tvDist (anglePMF (fun {_} w ↦ gridRound (Real.pi / 2 ^ b) (grAngle ϱ w)) n) ≤
      (n : ℝ) * Real.pi / 2 ^ (b + 1) :=
  quantized_angle_tv_bound ϱ (fun {_} w ↦ gridRound (Real.pi / 2 ^ b) (grAngle ϱ w)) n b
    fun _ w ↦ abs_gridRound_pi_div_pow_sub_le b (grAngle ϱ w)

end HoeffdingTV

/-! ### 2. Combined Angle-Quantization and Shot-Noise Bounds (`cor:combined_bound`) -/

section CombinedBounds

/-- Combined total variation bound (`cor:combined_bound`, `eq:combined_bound`) under uniform
angle perturbation `|θ' w - grAngle ϱ w| ≤ η` (`m < n`) and `S` independent measurements of the
perturbed circuit. -/
theorem combined_angle_shot_bound
    (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (η : ℝ)
    (hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ η)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF θ' n).toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      min 1 ((n : ℝ) * η + Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hdet : (grPMF ϱ n).tvDist (anglePMF θ' n) ≤ (n : ℝ) * η :=
    (gr_angle_stability_uniform ϱ θ' n η hη).trans (min_le_right 1 ((n : ℝ) * η))
  have hsto := hoeffding_tv_bound n (anglePMF θ' n) hS hIID hδ0 hδ1
  have hsub :
      {ω | (anglePMF θ' n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
          Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S))} ⊆
        {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
          min 1 ((n : ℝ) * η + Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} := by
    intro ω hω
    refine le_min (PMF.tvDist_le_one _ _) ?_
    exact (PMF.tvDist_triangle _ (anglePMF θ' n) _).trans (add_le_add hdet hω)
  exact hsto.trans (measureReal_mono hsub)

/-- Combined total variation bound (`cor:combined_bound`, `eq:combined_bound_bits`) for `b`-bit
angle quantization (`|θ' w - grAngle ϱ w| ≤ π / 2 ^ (b + 1)`) and `S` shots. -/
theorem combined_quantized_shot_bound
    (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n b : ℕ)
    (hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Real.pi / 2 ^ (b + 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF θ' n).toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      min 1 ((n : ℝ) * Real.pi / 2 ^ (b + 1) +
        Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} := by
  simpa [mul_div_assoc] using
    combined_angle_shot_bound ϱ θ' n (Real.pi / 2 ^ (b + 1)) hθ hS hIID hδ0 hδ1

/-- Concrete `gridRound (π / 2 ^ b)` specialization of `combined_quantized_shot_bound`. -/
theorem combined_gridRound_shot_bound
    (ϱ : ℝ → ℝ) (n b : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X
      (anglePMF (fun {_} w ↦ gridRound (Real.pi / 2 ^ b) (grAngle ϱ w)) n).toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      min 1 ((n : ℝ) * Real.pi / 2 ^ (b + 1) +
        Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} :=
  combined_quantized_shot_bound ϱ (fun {_} w ↦ gridRound (Real.pi / 2 ^ b) (grAngle ϱ w)) n b
    (fun _ w ↦ abs_gridRound_pi_div_pow_sub_le b (grAngle ϱ w)) hS hIID hδ0 hδ1

/-- Physical `RY(φ')` combined quantization and shot-noise bound: when implemented physical
rotation angles `φ'` satisfy `|φ' w - 2 * grAngle ϱ w| ≤ δφ` for `m < n`, setting
`θ' w = φ' w / 2` yields total variation error at most
`min 1 (n * δφ / 2 + sqrt (2 ^ n * log (2 / δ) / (2 * S)))` with probability at least `1 - δ`. -/
theorem combined_physical_ry_shot_bound
    (ϱ : ℝ → ℝ) (φ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n : ℕ) (δφ : ℝ)
    (hφ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |φ' w - 2 * grAngle ϱ w| ≤ δφ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF (fun {_} w ↦ φ' w / 2) n).toMeasure μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      min 1 ((n : ℝ) * δφ / 2 + Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} := by
  have hη : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |φ' w / 2 - grAngle ϱ w| ≤ δφ / 2 := by
    intro m hm w
    rw [show φ' w / 2 - grAngle ϱ w = (φ' w - 2 * grAngle ϱ w) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hφ hm w) (by norm_num)
  simpa [mul_div_assoc] using
    combined_angle_shot_bound ϱ (fun {_} w ↦ φ' w / 2) n (δφ / 2) hη hS hIID hδ0 hδ1

/-- Equivalence between `b`-bit rounding of the physical `RY` angle `2 * x` on `[0, π]` (mesh
`π / 2 ^ (b - 1)`) and `b`-bit rounding of `x` on `[0, π / 2]` (mesh `π / 2 ^ b`), for `b ≥ 1`. -/
theorem physical_ry_gridRound_eq {b : ℕ} (hb : 1 ≤ b) (x : ℝ) :
    gridRound (Real.pi / 2 ^ (b - 1)) (2 * x) / 2 = gridRound (Real.pi / 2 ^ b) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmesh : Real.pi / 2 ^ (k + 1 - 1) = 2 * (Real.pi / 2 ^ (k + 1)) := by
    simp [pow_succ]
    ring
  rw [gridRound_def, gridRound_def, hmesh]
  have hdiv : 2 * x / (2 * (Real.pi / 2 ^ (k + 1))) = x / (Real.pi / 2 ^ (k + 1)) := by
    field_simp [hpi]
  rw [hdiv]
  ring

/-- Physical `RY` `b`-bit grid-quantized combined shot-noise bound (`subsec:sensitivity`):
rounding physical angles `φ_w = 2 * θ_w` to mesh `π / 2 ^ (b - 1)` (`b ≥ 1`) gives the exact
`eq:combined_bound_bits` guarantee. -/
theorem combined_physical_ry_quantized_shot_bound
    (ϱ : ℝ → ℝ) (n : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X
      (anglePMF (fun {_} w ↦ gridRound (Real.pi / 2 ^ (b - 1)) (2 * grAngle ϱ w) / 2) n).toMeasure
      μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
      min 1 ((n : ℝ) * Real.pi / 2 ^ (b + 1) +
        Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} := by
  have hcongr :
      anglePMF (fun {_} w ↦ gridRound (Real.pi / 2 ^ (b - 1)) (2 * grAngle ϱ w) / 2) n =
        anglePMF (fun {_} w ↦ gridRound (Real.pi / 2 ^ b) (grAngle ϱ w)) n := by
    ext k
    simp only [anglePMF_apply, angleDist_def, angleWordDist_def, physical_ry_gridRound_eq hb]
  rw [hcongr] at hIID
  exact combined_gridRound_shot_bound ϱ n b hS hIID hδ0 hδ1

/-- Equal error-budget splitting design rule (`cor:combined_bound`, `eq:design_rule`):
if `n * π / 2 ^ (b + 1) ≤ ε / 2` and `S ≥ 2 ^ (n + 1) * log (2 / δ) / ε ^ 2`, then
`TV(p, p̂) ≤ ε` with probability at least `1 - δ`. -/
theorem combined_design_rule
    (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) (n b : ℕ)
    (hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Real.pi / 2 ^ (b + 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF θ' n).toMeasure μ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hb : (n : ℝ) * Real.pi / 2 ^ (b + 1) ≤ ε / 2)
    (hshots : (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hrad : (2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S) ≤ (ε / 2) ^ 2 := by
    have h1 : (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) ≤ (S : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (by positivity)).mp hshots
    have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) * (2 : ℝ) ^ n := by rw [pow_succ']
    rw [hpow] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)) ≤ ε / 2 := by
    calc
      Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)) ≤ Real.sqrt ((ε / 2) ^ 2) :=
        Real.sqrt_le_sqrt hrad
      _ = ε / 2 := Real.sqrt_sq (by positivity)
  have hcomb := combined_quantized_shot_bound ϱ θ' n b hθ hS hIID hδ0 hδ1
  have hsub :
      {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤
          min 1 ((n : ℝ) * Real.pi / 2 ^ (b + 1) +
            Real.sqrt ((2 : ℝ) ^ n * Real.log (2 / δ) / (2 * S)))} ⊆
        {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} := by
    intro ω hω
    change (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ _ at hω
    exact hω.trans ((min_le_right _ _).trans (add_le_add hb hsqrt |>.trans_eq (add_halves ε)))
  exact hcomb.trans (measureReal_mono hsub)

/-- Sharp bit-depth equivalence for `eq:design_rule` (`cor:combined_bound`): for `n ≥ 1` and
`ε > 0`, `n * π / 2 ^ (b + 1) ≤ ε / 2 ↔ log₂(n * π / ε) ≤ b`. -/
theorem design_rule_bit_depth_iff {n b : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * Real.pi / 2 ^ (b + 1) ≤ ε / 2 ↔
      Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤ (b : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have harg_pos : 0 < (n : ℝ) * Real.pi / ε := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) harg_pos, Real.rpow_natCast,
    div_le_iff₀ hε, div_le_iff₀ (by positivity)]
  have hpow : (2 : ℝ) ^ (b + 1) = 2 * (2 : ℝ) ^ b := by rw [pow_succ']
  rw [hpow]
  constructor <;> intro h <;> linarith

/-- Sufficiency of the stronger logarithmic condition `b ≥ log₂(2 * n * π / ε)` stated in the
prose of `cor:combined_bound`: it implies `n * π / 2 ^ (b + 1) ≤ ε / 4 ≤ ε / 2`. -/
theorem design_rule_of_logb_two_mul {n b : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hb : Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) ≤ (b : ℝ)) :
    (n : ℝ) * Real.pi / 2 ^ (b + 1) ≤ ε / 2 := by
  have hlog : Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤ Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have hnonneg : 0 ≤ (n : ℝ) * Real.pi / ε := by positivity
    linarith [show 2 * (n : ℝ) * Real.pi / ε = 2 * ((n : ℝ) * Real.pi / ε) by ring]
  exact (design_rule_bit_depth_iff hn hε).mpr (hlog.trans hb)

/-- Counterexample showing that the factor-of-two prose formula `b ≥ log₂(2 * n * π / ε)` in
`cor:combined_bound` is strictly stronger than (not equivalent to) `n * π / 2 ^ (b + 1) ≤ ε / 2`:
for `n = 1`, `ε = 1`, `b = 2`, we have `π / 8 ≤ 1 / 2` while `2 < log₂(2π)`. -/
theorem erratum_design_rule_bit_depth_factor_two :
    let n : ℕ := 1
    let b : ℕ := 2
    let ε : ℝ := 1
    1 ≤ n ∧ 0 < ε ∧ (n : ℝ) * Real.pi / 2 ^ (b + 1) ≤ ε / 2 ∧
      ¬ Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) ≤ (b : ℝ) := by
  refine ⟨le_rfl, zero_lt_one, ?_, ?_⟩
  · have hpi := Real.pi_lt_four
    norm_num
    linarith
  · intro hle
    norm_num at hle
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at hle
    have hpi := Real.pi_gt_three
    norm_num at hle
    linarith

/-- Logarithmic bit-depth version of `cor:combined_bound` (`eq:design_rule`) using the sharp
condition `log₂(n * π / ε) ≤ b`. -/
theorem combined_design_rule_log
    (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {n b : ℕ} (hn : 1 ≤ n)
    (hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Real.pi / 2 ^ (b + 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF θ' n).toMeasure μ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hb : Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤ (b : ℝ))
    (hshots : (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} :=
  combined_design_rule ϱ θ' n b hθ hS hIID hδ0 hδ1 hε
    ((design_rule_bit_depth_iff hn hε).mpr hb) hshots

/-- Logarithmic bit-depth version of `cor:combined_bound` under the stronger printed prose
condition `log₂(2 * n * π / ε) ≤ b`. -/
theorem combined_design_rule_paper_log
    (ϱ : ℝ → ℝ) (θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ) {n b : ℕ} (hn : 1 ≤ n)
    (hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2, |θ' w - grAngle ϱ w| ≤ Real.pi / 2 ^ (b + 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ} (hS : 0 < S) {X : Fin S → Ω → Fin (2 ^ n)}
    (hIID : ProbabilityTheory.IsIIDSample X (anglePMF θ' n).toMeasure μ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hb : Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) ≤ (b : ℝ))
    (hshots : (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) / ε ^ 2 ≤ S) :
    1 - δ ≤ μ.real {ω | (grPMF ϱ n).tvDist (PMF.empirical hS (fun i ↦ X i ω)) ≤ ε} :=
  combined_design_rule ϱ θ' n b hθ hS hIID hδ0 hδ1 hε
    (design_rule_of_logb_two_mul hn hε hb) hshots

end CombinedBounds

/-! ### 3. Joint Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness for `subsec:sensitivity` (`rem:hoeffding_tv` and
`cor:combined_bound`): instantiates `combined_design_rule_log` and `combined_design_rule_paper_log`
on `tentDensity` (`subsec:numerical_example`) with `n = 3` qubits, `b = 10` bits, `ε = 1 / 10`,
`δ = 1 / 10`, and `S = 32000` i.i.d. coordinate projections on `Measure.infinitePi`, verifying that
all hypotheses hold simultaneously on a nontrivial distribution with nonzero rounding perturbation
and strictly positive confidence `9 / 10`. -/
theorem sensitivity_bounds_nonvacuous :
    let n : ℕ := 3
    let b : ℕ := 10
    let S : ℕ := 32000
    let ε : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let θ' : ∀ {m : ℕ}, (Fin m → Fin 2) → ℝ :=
      fun w ↦ gridRound (Real.pi / 2 ^ b) (grAngle tentDensity w)
    let p' : PMF (Fin (2 ^ n)) := anglePMF θ' n
    let μ : Measure (Fin S → Fin (2 ^ n)) :=
      Measure.infinitePi (Function.const (Fin S) p'.toMeasure)
    let X : Fin S → (Fin S → Fin (2 ^ n)) → Fin (2 ^ n) := fun i ω ↦ ω i
    1 ≤ n ∧
      0 < S ∧
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tentDensity x) ∧
      (∫ x in (0 : ℝ)..1, tentDensity x = 1) ∧
      (∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2,
        |θ' w - grAngle tentDensity w| ≤ Real.pi / 2 ^ (b + 1)) ∧
      θ' ![0] ≠ grAngle tentDensity ![0] ∧
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsIIDSample X p'.toMeasure μ ∧
      X 0 ≠ X 1 ∧
      Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤ (b : ℝ) ∧
      Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) ≤ (b : ℝ) ∧
      (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) / ε ^ 2 ≤ S ∧
      1 - δ ≤ μ.real {ω | (grPMF tentDensity n).tvDist
        (PMF.empirical (by decide : 0 < S) (fun i ↦ X i ω)) ≤ ε} := by
  intro n b S ε δ θ' p' μ X
  have hS : 0 < S := by decide
  have hIID : ProbabilityTheory.IsIIDSample X p'.toMeasure μ :=
    ProbabilityTheory.isIIDSample_eval_infinitePi p'.toMeasure
  have hprob : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hXne : X 0 ≠ X 1 := by
    have : Nontrivial (Fin (2 ^ n)) := by
      dsimp [n]
      infer_instance
    exact ProbabilityTheory.eval_ne_eval_of_ne (by decide : (0 : Fin S) ≠ 1)
  have hθ : ∀ {m : ℕ}, m < n → ∀ w : Fin m → Fin 2,
      |θ' w - grAngle tentDensity w| ≤ Real.pi / 2 ^ (b + 1) :=
    fun _ w ↦ abs_gridRound_pi_div_pow_sub_le b (grAngle tentDensity w)
  have hne_zero : θ' ![0] ≠ grAngle tentDensity ![0] := by
    dsimp [θ']
    rw [gridRound_def, tentDensity_angle_zero]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : Real.pi / 3 / (Real.pi / 2 ^ b) = (1024 / 3 : ℝ) := by
      dsimp [b]
      field_simp [hpi_ne]
      norm_num
    have hround : round (Real.pi / 3 / (Real.pi / 2 ^ b)) = (341 : ℤ) := by
      rw [hdiv, round_eq_iff]
      norm_num
    rw [hround]
    intro heq
    have hval : (341 : ℝ) * (Real.pi / 2 ^ b) = Real.pi / 3 := by
      simpa [mul_comm] using heq
    have hpi_cancel : ((341 : ℝ) / 2 ^ 10 - 1 / 3) * Real.pi = 0 := by
      dsimp [b] at hval
      linarith
    rcases mul_eq_zero.mp hpi_cancel with hcoeff | hpi0
    · norm_num at hcoeff
    · exact hpi_ne hpi0
  have hlog2 : Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) ≤ (b : ℝ) := by
    have hpos : 0 < 2 * (n : ℝ) * Real.pi / ε := by positivity
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
    have hpi := Real.pi_lt_four
    dsimp [n, b, ε]
    linarith
  have hlog1 : Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤ (b : ℝ) := by
    have hle : Real.logb 2 ((n : ℝ) * Real.pi / ε) ≤
        Real.logb 2 (2 * (n : ℝ) * Real.pi / ε) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      dsimp [n, ε]
      linarith [Real.pi_pos]
    exact hle.trans hlog2
  have hshots : (2 : ℝ) ^ (n + 1) * Real.log (2 / δ) / ε ^ 2 ≤ S := by
    have hlog_le : Real.log (2 / δ) ≤ 19 := by
      have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / δ)
      dsimp [δ] at hsub ⊢
      linarith
    dsimp [n, S, δ, ε] at hlog_le ⊢
    norm_num at hlog_le ⊢
    linarith
  have hbound := combined_design_rule_log tentDensity θ' (by decide : 1 ≤ n) hθ hS hIID
    (by norm_num) (by norm_num) (by norm_num) hlog1 hshots
  exact ⟨by decide, hS, by norm_num, by norm_num, by norm_num, by norm_num,
    tentDensity_nonneg, tentDensity_integral_one, hθ, hne_zero, hprob, hIID, hXne,
    hlog1, hlog2, hshots, hbound⟩

end Witness

end Papers.arxiv_2601_17930
