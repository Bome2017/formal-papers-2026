module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Probability.Distributions.BinomialSampling

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sparse Sampling Parameters, Chernoff/Size-Bias Bounds, and Aggregate Trimming

This module formalizes Section 5 of `main.tex`:
the sparse-sampling parameter regime, the explicit multiplicative Chernoff and binomial size-bias
lemmas, the edge-sampled and vertex-trimmed hypergraph construction, and the aggregate trimming
probability and size-degree bounds.

## Main declarations

- **Parameters and large-degree threshold**:
  `Papers.arxiv_2609_26133.trimLog`, `Papers.arxiv_2609_26133.trimTargetDeg`,
  `Papers.arxiv_2609_26133.trimSampleProb`, `Papers.arxiv_2609_26133.trimSampleProbUnit`,
  `Papers.arxiv_2609_26133.trimDelta`, `Papers.arxiv_2609_26133.trimDegThreshold`,
  `Papers.arxiv_2609_26133.trimTailEps`, `Papers.arxiv_2609_26133.trimSampleProbUnit_coe_eq`,
  `Papers.arxiv_2609_26133.eventually_trimParams_valid`.
- **Chernoff and size-bias bounds**:
  `Papers.arxiv_2609_26133.chernoff_upper_gt`,
  `Papers.arxiv_2609_26133.chernoff_lower_lt`,
  `Papers.arxiv_2609_26133.binomial_sizeBias_gt`.
- **Sampled/trimmed hypergraphs and aggregate trimming**:
  `Papers.arxiv_2609_26133.sampleMeasure`, `Papers.arxiv_2609_26133.sampledEdges`,
  `Papers.arxiv_2609_26133.sampledDegree`, `Papers.arxiv_2609_26133.badVertices`,
  `Papers.arxiv_2609_26133.trimmedHypergraph`, `Papers.arxiv_2609_26133.deletedEdgeCount`,
  `Papers.arxiv_2609_26133.goodTrimEvent`,
  `Papers.arxiv_2609_26133.hasLaw_card_sampledEdges`,
  `Papers.arxiv_2609_26133.hasLaw_card_inter_incEdges_sampledEdges`,
  `Papers.arxiv_2609_26133.hasLaw_sampledDegree`,
  `Papers.arxiv_2609_26133.isLinear_trimmedHypergraph`,
  `Papers.arxiv_2609_26133.maxDegree_trimmedHypergraph_le`,
  `Papers.arxiv_2609_26133.deletedEdgeCount_le_sum_bad`,
  `Papers.arxiv_2609_26133.binomial_pred_add_one_gt_le_trimTailEps`,
  `Papers.arxiv_2609_26133.prob_compl_goodTrimEvent_le`,
  `Papers.arxiv_2609_26133.card_edges_trimmedHypergraph_ge_of_mem`.
- **Joint non-vacuity and concrete witnesses**:
  `Papers.arxiv_2609_26133.exists_nonempty_regular_linear_trimRegime_witness`,
  `Papers.arxiv_2609_26133.fanoHypergraph_trimmedHypergraph_witness`.

## Source correspondence

- `main.tex`, Section 5:
  - `\label{eq:params}`, `\label{eq:eps}`: `Papers.arxiv_2609_26133.trimLog`,
    `Papers.arxiv_2609_26133.trimTargetDeg`, `Papers.arxiv_2609_26133.trimSampleProb`,
    `Papers.arxiv_2609_26133.trimSampleProbUnit`, `Papers.arxiv_2609_26133.trimDelta`,
    `Papers.arxiv_2609_26133.trimDegThreshold`, `Papers.arxiv_2609_26133.trimTailEps`,
    `Papers.arxiv_2609_26133.trimSampleProbUnit_coe_eq`.
  - `\label{eq:dlarge}`: `Papers.arxiv_2609_26133.eventually_trimParams_valid`.
  - `\label{lem:chernoff}`: `Papers.arxiv_2609_26133.chernoff_upper_gt`,
    `Papers.arxiv_2609_26133.chernoff_lower_lt`.
  - `\label{lem:sizebias}`: `Papers.arxiv_2609_26133.binomial_sizeBias_gt`.
  - `\label{eq:tail}`: `Papers.arxiv_2609_26133.binomial_pred_add_one_gt_le_trimTailEps`.
  - `\label{lem:trim}`: `Papers.arxiv_2609_26133.sampleMeasure`,
    `Papers.arxiv_2609_26133.sampledEdges`, `Papers.arxiv_2609_26133.sampledDegree`,
    `Papers.arxiv_2609_26133.badVertices`, `Papers.arxiv_2609_26133.trimmedHypergraph`,
    `Papers.arxiv_2609_26133.deletedEdgeCount`, `Papers.arxiv_2609_26133.goodTrimEvent`,
    `Papers.arxiv_2609_26133.isLinear_trimmedHypergraph`,
    `Papers.arxiv_2609_26133.maxDegree_trimmedHypergraph_le`,
    `Papers.arxiv_2609_26133.deletedEdgeCount_le_sum_bad`,
    `Papers.arxiv_2609_26133.prob_compl_goodTrimEvent_le`,
    `Papers.arxiv_2609_26133.card_edges_trimmedHypergraph_ge_of_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped ENNReal unitInterval Topology

/-! ### 1. Sparse Sampling Parameters and Large-Degree Regime -/

section TrimParameters

/-- The natural logarithm `L = log D` of the maximum-degree parameter `D`. -/
noncomputable def trimLog (D : ℕ) : ℝ := Real.log (D : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimLog`. -/
lemma trimLog_def (D : ℕ) : trimLog D = Real.log (D : ℝ) := rfl

/-- When `2 ≤ D`, `trimLog D` is strictly positive. -/
theorem trimLog_pos {D : ℕ} (hD : 2 ≤ D) : 0 < trimLog D :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < D))

/-- When `3 ≤ D`, `1 < trimLog D`. -/
theorem one_lt_trimLog {D : ℕ} (hD : 3 ≤ D) : 1 < trimLog D := by
  rw [trimLog_def, ← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  exact (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
    (by exact_mod_cast hD)

/-- The target sampled expected degree `a = ⌊L^k (log L)^(5k)⌋` where `L = trimLog D`. -/
noncomputable def trimTargetDeg (k D : ℕ) : ℕ :=
  Nat.floor (trimLog D ^ k * Real.log (trimLog D) ^ (5 * k))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimTargetDeg`. -/
lemma trimTargetDeg_def (k D : ℕ) :
    trimTargetDeg k D = Nat.floor (trimLog D ^ k * Real.log (trimLog D) ^ (5 * k)) := rfl

/-- The edge sampling probability `p = a / D`. -/
noncomputable def trimSampleProb (k D : ℕ) : ℝ := (trimTargetDeg k D : ℝ) / (D : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimSampleProb`. -/
lemma trimSampleProb_def (k D : ℕ) :
    trimSampleProb k D = (trimTargetDeg k D : ℝ) / (D : ℝ) := rfl

/-- `trimSampleProb k D` is nonnegative for all `k, D : ℕ`. -/
theorem trimSampleProb_nonneg (k D : ℕ) : 0 ≤ trimSampleProb k D := by
  rw [trimSampleProb_def]; positivity

/-- The clamping of `trimSampleProb k D` into `unitInterval`. -/
noncomputable def trimSampleProbUnit (k D : ℕ) : unitInterval :=
  ⟨min 1 (max 0 (trimSampleProb k D)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimSampleProbUnit`. -/
lemma trimSampleProbUnit_def (k D : ℕ) :
    (trimSampleProbUnit k D : ℝ) = min 1 (max 0 (trimSampleProb k D)) := rfl

/-- When `0 ≤ trimSampleProb k D ≤ 1`, the underlying real value of `trimSampleProbUnit k D`
equals `trimSampleProb k D`. -/
@[simp] theorem trimSampleProbUnit_coe_eq {k D : ℕ} (h0 : 0 ≤ trimSampleProb k D)
    (h1 : trimSampleProb k D ≤ 1) : (trimSampleProbUnit k D : ℝ) = trimSampleProb k D := by
  rw [trimSampleProbUnit_def, max_eq_right h0, min_eq_right h1]

/-- The relative trimming margin `δ = L⁻¹ = (log D)⁻¹`. -/
noncomputable def trimDelta (D : ℕ) : ℝ := (trimLog D)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimDelta`. -/
lemma trimDelta_def (D : ℕ) : trimDelta D = (trimLog D)⁻¹ := rfl

/-- The trimming degree threshold `τ = (1 + δ) * a`. -/
noncomputable def trimDegThreshold (k D : ℕ) : ℝ :=
  (1 + trimDelta D) * (trimTargetDeg k D : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimDegThreshold`. -/
lemma trimDegThreshold_def (k D : ℕ) :
    trimDegThreshold k D = (1 + trimDelta D) * (trimTargetDeg k D : ℝ) := rfl

/-- The upper-tail error parameter `ε_D = exp (-δ² a / 24)`. -/
noncomputable def trimTailEps (k D : ℕ) : ℝ :=
  Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 24))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.trimTailEps`. -/
lemma trimTailEps_def (k D : ℕ) :
    trimTailEps k D = Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 24)) := rfl

/-- `trimTailEps k D` is strictly positive for all `k, D : ℕ`. -/
theorem trimTailEps_pos (k D : ℕ) : 0 < trimTailEps k D := by
  rw [trimTailEps_def]; exact Real.exp_pos _

/-- **Large-degree parameter threshold**: for every `k ≥ 2`, there exists `D₀ ≥ 3` such that for
all `D ≥ D₀`, the sparse-sampling parameters satisfy `a ≥ 2`, `p < 1`, `0 < δ < 1`, `δa ≥ 2`,
`δa ≥ 1`, and `a / 2 ≤ (D - 1) p`. -/
theorem eventually_trimParams_valid (k : ℕ) (hk : 2 ≤ k) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      2 ≤ trimTargetDeg k D ∧
      trimSampleProb k D < 1 ∧
      0 < trimDelta D ∧
      trimDelta D < 1 ∧
      2 ≤ trimDelta D * (trimTargetDeg k D : ℝ) ∧
      1 ≤ trimDelta D * (trimTargetDeg k D : ℝ) ∧
      (trimTargetDeg k D : ℝ) / 2 ≤ ((D - 1 : ℕ) : ℝ) * trimSampleProb k D := by
  have hL_tendsto : Tendsto (fun D : ℕ ↦ trimLog D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL_tendsto : Tendsto (fun D : ℕ ↦ Real.log (trimLog D)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_tendsto
  have hlog_pow_tendsto :
      Tendsto (fun D : ℕ ↦ Real.log (D : ℝ) ^ (6 * k : ℝ) / (D : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (6 * k : ℝ) one_pos).tendsto_div_nhds_zero
    simp only [Real.rpow_one] at h
    exact h.comp tendsto_natCast_atTop_atTop
  obtain ⟨D₀, hD₀⟩ :=
    ((eventually_ge_atTop 3).and
      ((hL_tendsto.eventually_ge_atTop 4).and
        ((hLL_tendsto.eventually_ge_atTop 1).and
          (hlog_pow_tendsto.eventually_lt_const zero_lt_one)))).exists_forall_of_atTop
  refine ⟨max 3 D₀, le_max_left 3 D₀, fun D hD ↦ ?_⟩
  have h3 : 3 ≤ D := (le_max_left 3 D₀).trans hD
  obtain ⟨_, hL4, hLL1, hratio⟩ := hD₀ D ((le_max_right 3 D₀).trans hD)
  have hL_pos : 0 < trimLog D := by linarith
  have hδ0 : 0 < trimDelta D := by rw [trimDelta_def]; exact inv_pos.mpr hL_pos
  have hδ1 : trimDelta D < 1 := by
    rw [trimDelta_def]; exact inv_lt_one_of_one_lt₀ (one_lt_trimLog h3)
  let x : ℝ := trimLog D ^ k * Real.log (trimLog D) ^ (5 * k)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_ge : trimLog D ^ 2 ≤ x := by
    calc trimLog D ^ 2 ≤ trimLog D ^ k := pow_le_pow_right₀ (by linarith) hk
      _ = trimLog D ^ k * 1 ^ (5 * k) := by ring
      _ ≤ trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hLL1 _) (by positivity)
  have hfloor_gt : x - 1 < (trimTargetDeg k D : ℝ) := by
    rw [trimTargetDeg_def]; linarith [Nat.lt_floor_add_one x]
  have hδa_ge2 : 2 ≤ trimDelta D * (trimTargetDeg k D : ℝ) := by
    rw [trimDelta_def]
    have hmul : (trimLog D)⁻¹ * (trimLog D ^ 2 - 1) < (trimLog D)⁻¹ * (trimTargetDeg k D : ℝ) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt (sub_le_sub_right hx_ge 1) hfloor_gt)
        (inv_pos.mpr hL_pos)
    have hid : (trimLog D)⁻¹ * (trimLog D ^ 2 - 1) = trimLog D - (trimLog D)⁻¹ := by
      field_simp [hL_pos.ne']
    have hinv_le : (trimLog D)⁻¹ ≤ 1 := by rw [← trimDelta_def]; exact hδ1.le
    rw [hid] at hmul; linarith
  have ha_ge2 : 2 ≤ trimTargetDeg k D := by
    by_contra! hlt
    have ha_le1 : (trimTargetDeg k D : ℝ) ≤ 1 :=
      by exact_mod_cast (by omega : trimTargetDeg k D ≤ 1)
    have hprod_le : trimDelta D * (trimTargetDeg k D : ℝ) ≤ 1 * 1 :=
      mul_le_mul hδ1.le ha_le1 (Nat.cast_nonneg _) zero_le_one
    linarith
  have hlog_le : Real.log (trimLog D) ≤ trimLog D :=
    (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  have hx_le : x ≤ Real.log (D : ℝ) ^ (6 * k : ℝ) := by
    have hx_pow : x ≤ trimLog D ^ (6 * k) := by
      calc x = trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) := rfl
        _ ≤ trimLog D ^ k * trimLog D ^ (5 * k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog_le _) (by positivity)
        _ = trimLog D ^ (6 * k) := by rw [← pow_add, show k + 5 * k = 6 * k by ring]
    rwa [trimLog_def, ← Real.rpow_natCast, show ((6 * k : ℕ) : ℝ) = (6 * k : ℝ) by push_cast; rfl]
      at hx_pow
  have hp1 : trimSampleProb k D < 1 := by
    rw [trimSampleProb_def]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have ha_le_x : (trimTargetDeg k D : ℝ) ≤ x := by
      rw [trimTargetDeg_def]; exact Nat.floor_le hx_nonneg
    exact (div_le_div_of_nonneg_right (ha_le_x.trans hx_le) hD_pos.le).trans_lt hratio
  have hμ' : (trimTargetDeg k D : ℝ) / 2 ≤ ((D - 1 : ℕ) : ℝ) * trimSampleProb k D := by
    rw [trimSampleProb_def, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2D : (D : ℝ) ≤ 2 * ((D : ℝ) - 1) := by
      have h2le : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
      linarith
    calc (trimTargetDeg k D : ℝ) / 2
        = (trimTargetDeg k D : ℝ) * (D : ℝ) / (2 * (D : ℝ)) := by field_simp [hD_pos.ne']
      _ ≤ (trimTargetDeg k D : ℝ) * (2 * ((D : ℝ) - 1)) / (2 * (D : ℝ)) := by gcongr
      _ = ((D : ℝ) - 1) * ((trimTargetDeg k D : ℝ) / (D : ℝ)) := by field_simp [hD_pos.ne']
  exact ⟨ha_ge2, hp1, hδ0, hδ1, hδa_ge2, by linarith, hμ'⟩

end TrimParameters

/-! ### 2. Multiplicative Chernoff Bounds and Binomial Size-Bias Identity -/

section ChernoffAndSizeBias

/-- **Multiplicative Chernoff upper-tail bound** for `X ~ Bin(N, p)` with `0 < t ≤ 1`:
`P.real {ω | (1 + t) * (N * p) < X ω} ≤ exp (-(t^2 * (N * p) / 3))`. -/
theorem chernoff_upper_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {N : ℕ} {p : unitInterval} {t : ℝ} (hX : HasLaw X Bin(N, p) P)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    P.real {ω | (1 + t) * ((N : ℝ) * (p : ℝ)) < (X ω : ℝ)} ≤
      Real.exp (-(t ^ 2 * ((N : ℝ) * (p : ℝ)) / 3)) := by
  rw [mul_comm (N : ℝ) (p : ℝ)]
  refine (measureReal_gt_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX ht0.le ht1).trans_eq ?_
  congr 1; ring

/-- **Multiplicative Chernoff lower-tail bound** for `X ~ Bin(N, p)` with `0 < t < 1`:
`P.real {ω | X ω < (1 - t) * (N * p)} ≤ exp (-(t^2 * (N * p) / 2))`. -/
theorem chernoff_lower_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {N : ℕ} {p : unitInterval} {t : ℝ} (hX : HasLaw X Bin(N, p) P)
    (ht0 : 0 < t) (_ht1 : t < 1) :
    P.real {ω | (X ω : ℝ) < (1 - t) * ((N : ℝ) * (p : ℝ))} ≤
      Real.exp (-(t ^ 2 * ((N : ℝ) * (p : ℝ)) / 2)) := by
  rw [mul_comm (N : ℝ) (p : ℝ)]
  refine (measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial hX ht0.le).trans_eq ?_
  congr 1; ring

/-- **Binomial size-bias identity**: for `X ~ Bin(N, p)` with `1 ≤ N` and `X' ~ Bin(N - 1, p)`,
`∫ ω, X ω * 1{τ < X ω} ∂P = N * p * P'.real {ω' | τ < 1 + X' ω'}`. -/
theorem binomial_sizeBias_gt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℕ} {X' : Ω' → ℕ} {N : ℕ} {p : unitInterval}
    (hN : 1 ≤ N) (hX : HasLaw X Bin(N, p) P) (hX' : HasLaw X' Bin(N - 1, p) P') (τ : ℝ) :
    ∫ ω, (X ω : ℝ) * (if τ < (X ω : ℝ) then 1 else 0) ∂P =
      (N : ℝ) * (p : ℝ) * P'.real {ω' | τ < 1 + (X' ω' : ℝ)} :=
  integral_mul_indicator_gt_of_hasLaw_binomial hN hX hX' τ

end ChernoffAndSizeBias

/-! ### 3. Sampled and Trimmed Hypergraphs and Aggregate Trimming -/

section SampleAndTrim

variable {k : ℕ} {V : Type*}

/-- The homogeneous Bernoulli product measure `bernoulliHomMeasure (↥H.edges) p` on edge-sampling
configurations `↥H.edges → Bool`. -/
noncomputable def sampleMeasure (H : UniformHypergraph k V) (p : unitInterval) :
    Measure (↥H.edges → Bool) :=
  ProbabilityTheory.bernoulliHomMeasure (↥H.edges) p

/-- Definitional unfolding of `Papers.arxiv_2609_26133.sampleMeasure`. -/
lemma sampleMeasure_def (H : UniformHypergraph k V) (p : unitInterval) :
    sampleMeasure H p = ProbabilityTheory.bernoulliHomMeasure (↥H.edges) p := rfl

/-- `sampleMeasure H p` is a probability measure. -/
instance instIsProbabilityMeasureSampleMeasure (H : UniformHypergraph k V) (p : unitInterval) :
    IsProbabilityMeasure (sampleMeasure H p) := by
  rw [sampleMeasure_def]
  infer_instance

/-- The finset of hyperedges of `H` retained by the edge-sampling configuration `ω`. -/
def sampledEdges (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) : Finset (Finset V) :=
  (ProbabilityTheory.sampleFinset H.edges.attach ω).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `Papers.arxiv_2609_26133.sampledEdges`. -/
lemma sampledEdges_def (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) :
    sampledEdges H ω =
      (ProbabilityTheory.sampleFinset H.edges.attach ω).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization of `sampledEdges H ω`. -/
@[simp, grind =]
theorem mem_sampledEdges_iff {H : UniformHypergraph k V} {ω : ↥H.edges → Bool} {e : Finset V} :
    e ∈ sampledEdges H ω ↔ ∃ he : e ∈ H.edges, ω ⟨e, he⟩ = true := by
  rw [sampledEdges_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, hf⟩, hfmem, rfl⟩
    exact ⟨hf, (ProbabilityTheory.mem_sampleFinset.mp hfmem).2⟩
  · rintro ⟨he, hω⟩
    exact ⟨⟨e, he⟩, ProbabilityTheory.mem_sampleFinset.mpr ⟨Finset.mem_attach _ ⟨e, he⟩, hω⟩, rfl⟩

/-- Every sampled edge belongs to `H.edges`. -/
theorem sampledEdges_subset_edges (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) :
    sampledEdges H ω ⊆ H.edges := fun _ he ↦
  (mem_sampledEdges_iff.mp he).1

/-- Under `sampleMeasure H p`, the sampled edge count `#(sampledEdges H ω)` has law
`Bin(#H.edges, p)`. -/
theorem hasLaw_card_sampledEdges (H : UniformHypergraph k V) (p : unitInterval) :
    HasLaw (fun ω ↦ #(sampledEdges H ω)) Bin(#H.edges, p) (sampleMeasure H p) := by
  have hfun : (fun ω : ↥H.edges → Bool ↦ #(sampledEdges H ω)) =
      fun ω ↦ #(ProbabilityTheory.sampleFinset H.edges.attach ω) := by
    ext ω
    rw [sampledEdges_def, Finset.card_map]
  rw [hfun, sampleMeasure_def]
  simpa only [Finset.card_attach] using
    ProbabilityTheory.hasLaw_card_sampleFinset_bernoulliHomMeasure H.edges.attach p

/-- The sampled degree `D_v(ω) = #(H.incEdges v ∩ sampledEdges H ω)` of a vertex `v`. -/
def sampledDegree [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (ω : ↥H.edges → Bool) : ℕ :=
  #(H.incEdges v ∩ sampledEdges H ω)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.sampledDegree`. -/
lemma sampledDegree_def [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (ω : ↥H.edges → Bool) :
    sampledDegree H v ω = #(H.incEdges v ∩ sampledEdges H ω) := rfl

/-- Deterministically, `sampledDegree H v ω ≤ H.degree v`. -/
theorem sampledDegree_le_degree [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (ω : ↥H.edges → Bool) : sampledDegree H v ω ≤ H.degree v := by
  rw [sampledDegree_def, degree_def]
  exact Finset.card_le_card Finset.inter_subset_left

private lemma inter_incEdges_sampledEdges_eq_map [DecidableEq V] (H : UniformHypergraph k V)
    (v : V) (ω : ↥H.edges → Bool) :
    H.incEdges v ∩ sampledEdges H ω =
      (ProbabilityTheory.sampleFinset (H.edges.attach.filter fun e ↦ v ∈ e.1) ω).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e
  simp only [Finset.mem_inter, mem_incEdges_iff, mem_sampledEdges_iff, Finset.mem_map,
    ProbabilityTheory.mem_sampleFinset, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨he, hve⟩, ⟨he', hω⟩⟩
    exact ⟨⟨e, he⟩, ⟨hve, hω⟩, rfl⟩
  · rintro ⟨⟨f, hf⟩, ⟨hvf, hω⟩, rfl⟩
    exact ⟨⟨hf, hvf⟩, ⟨hf, hω⟩⟩

private lemma card_attach_filter_mem_eq_degree [DecidableEq V] (H : UniformHypergraph k V)
    (v : V) : #(H.edges.attach.filter fun e ↦ v ∈ e.1) = H.degree v := by
  have hmap : (H.edges.attach.filter fun e ↦ v ∈ e.1).map ⟨Subtype.val, Subtype.val_injective⟩ =
      H.incEdges v := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, mem_incEdges_iff]
    exact ⟨fun ⟨⟨f, hf⟩, hvf, hfe⟩ ↦ hfe ▸ ⟨hf, hvf⟩, fun ⟨he, hve⟩ ↦ ⟨⟨e, he⟩, hve, rfl⟩⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, degree_def]

/-- For every vertex `v`, under `sampleMeasure H p`, `#(H.incEdges v ∩ sampledEdges H ω)` has
law `Bin(H.degree v, p)`. -/
theorem hasLaw_card_inter_incEdges_sampledEdges [DecidableEq V] (H : UniformHypergraph k V)
    (v : V) (p : unitInterval) :
    HasLaw (fun ω ↦ #(H.incEdges v ∩ sampledEdges H ω)) Bin(H.degree v, p)
      (sampleMeasure H p) := by
  have hfun : (fun ω : ↥H.edges → Bool ↦ #(H.incEdges v ∩ sampledEdges H ω)) =
      fun ω ↦ #(ProbabilityTheory.sampleFinset (H.edges.attach.filter fun e ↦ v ∈ e.1) ω) := by
    ext ω
    rw [inter_incEdges_sampledEdges_eq_map, Finset.card_map]
  rw [hfun, sampleMeasure_def, ← card_attach_filter_mem_eq_degree H v]
  exact ProbabilityTheory.hasLaw_card_sampleFinset_bernoulliHomMeasure _ p

/-- For every vertex `v`, under `sampleMeasure H p`, `sampledDegree H v ω` has law
`Bin(H.degree v, p)`. -/
theorem hasLaw_sampledDegree [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (p : unitInterval) :
    HasLaw (fun ω ↦ sampledDegree H v ω) Bin(H.degree v, p) (sampleMeasure H p) :=
  hasLaw_card_inter_incEdges_sampledEdges H v p

/-- The set `B` of bad vertices whose sampled degree strictly exceeds `trimDegThreshold k D`. -/
noncomputable def badVertices [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (D : ℕ)
    (ω : ↥H.edges → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ trimDegThreshold k D < (sampledDegree H v ω : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.badVertices`. -/
lemma badVertices_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (D : ℕ)
    (ω : ↥H.edges → Bool) :
    badVertices H D ω =
      Finset.univ.filter fun v ↦ trimDegThreshold k D < (sampledDegree H v ω : ℝ) := rfl

/-- Membership characterization of `badVertices H D ω`. -/
@[simp, grind =]
theorem mem_badVertices_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {D : ℕ}
    {ω : ↥H.edges → Bool} {v : V} :
    v ∈ badVertices H D ω ↔ trimDegThreshold k D < (sampledDegree H v ω : ℝ) := by
  simp [badVertices_def]

/-- The trimmed `k`-uniform hypergraph `G`, retaining sampled edges disjoint from
`badVertices H D ω`. -/
noncomputable def trimmedHypergraph [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) (ω : ↥H.edges → Bool) : UniformHypergraph k V where
  edges := (sampledEdges H ω).filter fun e ↦ Disjoint e (badVertices H D ω)
  edge_card e he := H.edge_card e (sampledEdges_subset_edges H ω (Finset.mem_filter.mp he).1)

/-- Definitional unfolding of `(trimmedHypergraph H D ω).edges`. -/
lemma edges_trimmedHypergraph [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (D : ℕ)
    (ω : ↥H.edges → Bool) :
    (trimmedHypergraph H D ω).edges =
      (sampledEdges H ω).filter fun e ↦ Disjoint e (badVertices H D ω) := rfl

/-- Membership characterization of `(trimmedHypergraph H D ω).edges`. -/
@[simp, grind =]
theorem mem_trimmedHypergraph_edges_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {D : ℕ} {ω : ↥H.edges → Bool} {e : Finset V} :
    e ∈ (trimmedHypergraph H D ω).edges ↔
      e ∈ sampledEdges H ω ∧ Disjoint e (badVertices H D ω) := by
  rw [edges_trimmedHypergraph, Finset.mem_filter]

/-- Every edge of `trimmedHypergraph H D ω` belongs to `sampledEdges H ω`. -/
theorem trimmedHypergraph_edges_subset_sampledEdges [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (D : ℕ) (ω : ↥H.edges → Bool) :
    (trimmedHypergraph H D ω).edges ⊆ sampledEdges H ω :=
  fun _ he ↦ (mem_trimmedHypergraph_edges_iff.mp he).1

/-- Every edge of `trimmedHypergraph H D ω` belongs to `H.edges`. -/
theorem trimmedHypergraph_edges_subset_edges [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (D : ℕ) (ω : ↥H.edges → Bool) :
    (trimmedHypergraph H D ω).edges ⊆ H.edges :=
  (trimmedHypergraph_edges_subset_sampledEdges H D ω).trans (sampledEdges_subset_edges H ω)

/-- The number `R = |S| - |E(G)|` of sampled edges deleted during trimming. -/
noncomputable def deletedEdgeCount [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) (ω : ↥H.edges → Bool) : ℕ :=
  #(sampledEdges H ω) - #(trimmedHypergraph H D ω).edges

/-- Definitional unfolding of `Papers.arxiv_2609_26133.deletedEdgeCount`. -/
lemma deletedEdgeCount_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (D : ℕ)
    (ω : ↥H.edges → Bool) :
    deletedEdgeCount H D ω = #(sampledEdges H ω) - #(trimmedHypergraph H D ω).edges := rfl

/-- `deletedEdgeCount H D ω` equals `#(sampledEdges H ω \ (trimmedHypergraph H D ω).edges)`. -/
theorem deletedEdgeCount_eq_card_sdiff [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) (ω : ↥H.edges → Bool) :
    deletedEdgeCount H D ω = #(sampledEdges H ω \ (trimmedHypergraph H D ω).edges) := by
  rw [deletedEdgeCount_def, Finset.card_sdiff_of_subset
    (trimmedHypergraph_edges_subset_sampledEdges H D ω)]

/-- The good trimming event `\mathcal{G}` where the sample retains at least
`(1 - δ) * p * |E|` edges and deletes at most `p * k * |E| * sqrt(ε_D)` edges. -/
noncomputable def goodTrimEvent [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) : Set (↥H.edges → Bool) :=
  {ω | (1 - trimDelta D) * (trimSampleProb k D * (#H.edges : ℝ)) ≤ (#(sampledEdges H ω) : ℝ) ∧
    (deletedEdgeCount H D ω : ℝ) ≤
      trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * Real.sqrt (trimTailEps k D)}

/-- Definitional unfolding of `Papers.arxiv_2609_26133.goodTrimEvent`. -/
lemma goodTrimEvent_def [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (D : ℕ) :
    goodTrimEvent H D =
      {ω | (1 - trimDelta D) * (trimSampleProb k D * (#H.edges : ℝ)) ≤
          (#(sampledEdges H ω) : ℝ) ∧
        (deletedEdgeCount H D ω : ℝ) ≤
          trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * Real.sqrt (trimTailEps k D)} := rfl

/-- Membership characterization of `goodTrimEvent H D`. -/
@[simp, grind =]
theorem mem_goodTrimEvent_iff [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {D : ℕ}
    {ω : ↥H.edges → Bool} :
    ω ∈ goodTrimEvent H D ↔
      (1 - trimDelta D) * (trimSampleProb k D * (#H.edges : ℝ)) ≤ (#(sampledEdges H ω) : ℝ) ∧
        (deletedEdgeCount H D ω : ℝ) ≤
          trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * Real.sqrt (trimTailEps k D) :=
  Iff.rfl

/-- `goodTrimEvent H D` is measurable on `↥H.edges → Bool`. -/
theorem measurableSet_goodTrimEvent [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) : MeasurableSet (goodTrimEvent H D) := by
  rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
  trivial

/-- If `H` is linear, then the trimmed hypergraph `trimmedHypergraph H D ω` is linear for every
configuration `ω`. -/
theorem isLinear_trimmedHypergraph [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    (hH : H.IsLinear) (D : ℕ) (ω : ↥H.edges → Bool) :
    (trimmedHypergraph H D ω).IsLinear :=
  hH.subset (trimmedHypergraph_edges_subset_edges H D ω)

/-- **Deterministic maximum-degree bound after trimming**: for every configuration `ω` and every
`D ≥ 2`, `(trimmedHypergraph H D ω).maxDegree ≤ trimDegThreshold k D`. -/
theorem maxDegree_trimmedHypergraph_le [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) {D : ℕ} (hD : 2 ≤ D) (ω : ↥H.edges → Bool) :
    ((trimmedHypergraph H D ω).maxDegree : ℝ) ≤ trimDegThreshold k D := by
  have hτ_nonneg : 0 ≤ trimDegThreshold k D := by
    rw [trimDegThreshold_def, trimDelta_def]
    have hL : 0 < trimLog D := trimLog_pos hD
    positivity
  suffices hforall : ∀ v : V, ((trimmedHypergraph H D ω).degree v : ℝ) ≤ trimDegThreshold k D by
    have hle :
        ∃ v : V, (trimmedHypergraph H D ω).maxDegree = (trimmedHypergraph H D ω).degree v := by
      rw [maxDegree_def]
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp
        ((Finset.univ.image (trimmedHypergraph H D ω).degree).max'_mem
          (Finset.univ_nonempty.image _))
      exact ⟨v, hv.symm⟩
    rcases hle with ⟨v, hv⟩
    rw [hv]
    exact hforall v
  intro v
  by_cases hv : v ∈ badVertices H D ω
  · have hinc : (trimmedHypergraph H D ω).incEdges v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
      exact Finset.disjoint_left.mp (mem_trimmedHypergraph_edges_iff.mp heG).2 hve hv
    rw [degree_def, hinc, Finset.card_empty, Nat.cast_zero]
    exact hτ_nonneg
  · have hsub : (trimmedHypergraph H D ω).incEdges v ⊆ H.incEdges v ∩ sampledEdges H ω := by
      intro e he
      rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
      have heS := (mem_trimmedHypergraph_edges_iff.mp heG).1
      exact Finset.mem_inter.mpr
        ⟨mem_incEdges_iff.mpr ⟨sampledEdges_subset_edges H ω heS, hve⟩, heS⟩
    have hdeg_le : (trimmedHypergraph H D ω).degree v ≤ sampledDegree H v ω := by
      rw [degree_def, sampledDegree_def]
      exact Finset.card_le_card hsub
    have hnot_gt : (sampledDegree H v ω : ℝ) ≤ trimDegThreshold k D := by
      simpa only [mem_badVertices_iff, not_lt] using hv
    exact (Nat.cast_le.mpr hdeg_le).trans hnot_gt

/-- **Deterministic deleted-edge bound**: every deleted sampled edge meets at least one bad
vertex, so `R ≤ ∑ v, D_v * 1{τ < D_v}`. -/
theorem deletedEdgeCount_le_sum_bad [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (D : ℕ) (ω : ↥H.edges → Bool) :
    (deletedEdgeCount H D ω : ℝ) ≤
      ∑ v : V, (sampledDegree H v ω : ℝ) *
        (if trimDegThreshold k D < (sampledDegree H v ω : ℝ) then 1 else 0) := by
  have hsub : sampledEdges H ω \ (trimmedHypergraph H D ω).edges ⊆
      (badVertices H D ω).biUnion fun v ↦ H.incEdges v ∩ sampledEdges H ω := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heS, heG⟩
    have hnd : ¬ Disjoint e (badVertices H D ω) := fun hdisj ↦
      heG (mem_trimmedHypergraph_edges_iff.mpr ⟨heS, hdisj⟩)
    obtain ⟨v, hve, hvB⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_inter.mpr
      ⟨mem_incEdges_iff.mpr ⟨sampledEdges_subset_edges H ω heS, hve⟩, heS⟩⟩
  have hnat : deletedEdgeCount H D ω ≤ ∑ v ∈ badVertices H D ω, sampledDegree H v ω := by
    rw [deletedEdgeCount_eq_card_sdiff]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans_eq (by simp [sampledDegree_def]))
  refine (Nat.cast_le.mpr hnat : (deletedEdgeCount H D ω : ℝ) ≤ _).trans_eq ?_
  rw [Nat.cast_sum, badVertices_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- **Shifted binomial tail bound**: for `D` in the large-degree parameter
regime (`trimSampleProb k D < 1`, `0 < trimDelta D < 1`, `2 ≤ trimDelta D * a`, and
`a / 2 ≤ (D - 1) * p`), if `Y ~ Bin(D - 1, p)`, then
`P'.real {ω | trimDegThreshold k D < 1 + Y ω} ≤ trimTailEps k D`. -/
theorem binomial_pred_add_one_gt_le_trimTailEps {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Y : Ω' → ℕ} {k D : ℕ}
    (hY : HasLaw Y Bin(D - 1, trimSampleProbUnit k D) P')
    (hp1 : trimSampleProb k D < 1) (hδ0 : 0 < trimDelta D) (hδ1 : trimDelta D < 1)
    (hδa : 2 ≤ trimDelta D * (trimTargetDeg k D : ℝ))
    (hμ' : (trimTargetDeg k D : ℝ) / 2 ≤ ((D - 1 : ℕ) : ℝ) * trimSampleProb k D) :
    P'.real {ω' | trimDegThreshold k D < 1 + (Y ω' : ℝ)} ≤ trimTailEps k D := by
  have hp_coe : (trimSampleProbUnit k D : ℝ) = trimSampleProb k D :=
    trimSampleProbUnit_coe_eq (trimSampleProb_nonneg k D) hp1.le
  have h1D : 1 ≤ D := by
    have hL_pos : 0 < trimLog D := by rw [trimDelta_def] at hδ0; exact inv_pos.mp hδ0
    have h1D : (1 : ℝ) < (D : ℝ) := by
      rw [trimLog_def] at hL_pos
      by_contra! hle
      rcases eq_or_ne (D : ℝ) 0 with h0 | _
      · simp [h0] at hL_pos
      · linarith [Real.log_nonpos (Nat.cast_nonneg D) hle]
    exact_mod_cast h1D.le
  set μ' : ℝ := ((D - 1 : ℕ) : ℝ) * (trimSampleProbUnit k D : ℝ)
  have hμ'_eq : μ' = ((D - 1 : ℕ) : ℝ) * trimSampleProb k D := by dsimp only [μ']; rw [hp_coe]
  have hμ'_le_a : μ' ≤ (trimTargetDeg k D : ℝ) := by
    rw [hμ'_eq, trimSampleProb_def]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast h1D
    have hD_sub : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.sub_le D 1)
    calc ((D - 1 : ℕ) : ℝ) * ((trimTargetDeg k D : ℝ) / (D : ℝ))
        ≤ (D : ℝ) * ((trimTargetDeg k D : ℝ) / (D : ℝ)) := by gcongr
      _ = (trimTargetDeg k D : ℝ) := mul_div_cancel₀ _ hD_pos.ne'
  have hthresh : (1 + trimDelta D / 2) * μ' ≤ trimDegThreshold k D - 1 := by
    refine (mul_le_mul_of_nonneg_left hμ'_le_a (by linarith)).trans ?_
    rw [trimDegThreshold_def]; linarith
  have hsub : {ω' | trimDegThreshold k D < 1 + (Y ω' : ℝ)} ⊆
      {ω' | (1 + trimDelta D / 2) * μ' < (Y ω' : ℝ)} := fun ω' hω' ↦ by
    simp only [Set.mem_ofPred_eq] at hω' ⊢; linarith
  have hchern := chernoff_upper_gt hY (by linarith : 0 < trimDelta D / 2)
    (by linarith : trimDelta D / 2 ≤ 1)
  have hfin : P' {ω' | (1 + trimDelta D / 2) * μ' < (Y ω' : ℝ)} ≠ ∞ := by
    have : IsProbabilityMeasure P' := hY.isProbabilityMeasure_iff.mpr inferInstance
    exact measure_ne_top P' _
  refine (measureReal_mono hsub hfin).trans (hchern.trans ?_)
  rw [trimTailEps_def]
  refine Real.exp_le_exp.mpr ?_
  have hμ'_ge : (trimTargetDeg k D : ℝ) / 2 ≤ μ' := hμ'_eq ▸ hμ'
  have hsq : 0 ≤ (trimDelta D) ^ 2 := sq_nonneg _
  nlinarith

/-- **Aggregate trimming lemma**: for `k ≥ 2`, `H` nonempty `k`-uniform on a
finite nonempty vertex type `V`, `D = H.maxDegree`, and `D` satisfying the large-degree regime
bounds,
`(sampleMeasure H (trimSampleProbUnit k D)).real (goodTrimEvent H D)ᶜ ≤
  exp (-δ² a / 2) + sqrt(ε_D)`. -/
theorem prob_compl_goodTrimEvent_le [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 2 ≤ k) (hne : H.edges.Nonempty) {D : ℕ}
    (hD : H.maxDegree = D) (ha : 2 ≤ trimTargetDeg k D) (hp1 : trimSampleProb k D < 1)
    (hδ0 : 0 < trimDelta D) (hδ1 : trimDelta D < 1)
    (hδa : 2 ≤ trimDelta D * (trimTargetDeg k D : ℝ))
    (hμ' : (trimTargetDeg k D : ℝ) / 2 ≤ ((D - 1 : ℕ) : ℝ) * trimSampleProb k D) :
    (sampleMeasure H (trimSampleProbUnit k D)).real (goodTrimEvent H D)ᶜ ≤
      Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) +
        Real.sqrt (trimTailEps k D) := by
  set pU : unitInterval := trimSampleProbUnit k D
  set P : Measure (↥H.edges → Bool) := sampleMeasure H pU
  have hp_coe : (pU : ℝ) = trimSampleProb k D :=
    trimSampleProbUnit_coe_eq (trimSampleProb_nonneg k D) hp1.le
  have h1D : 1 ≤ D := hD ▸ one_le_maxDegree hne (by omega : 1 ≤ k)
  have hD_le_E : D ≤ #H.edges := hD ▸ maxDegree_le_card_edges H
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast h1D
  let A : Set (↥H.edges → Bool) :=
    {ω | (#(sampledEdges H ω) : ℝ) < (1 - trimDelta D) * (trimSampleProb k D * (#H.edges : ℝ))}
  let B : Set (↥H.edges → Bool) :=
    {ω | trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * Real.sqrt (trimTailEps k D) <
      (deletedEdgeCount H D ω : ℝ)}
  have hcompl_eq : (goodTrimEvent H D)ᶜ = A ∪ B := by
    ext ω
    simp only [Set.mem_compl_iff, mem_goodTrimEvent_iff, not_and_or, not_le, Set.mem_union,
      Set.mem_ofPred_eq, A, B]
  have hA_le : P.real A ≤ Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) := by
    have hchern := chernoff_lower_lt (hasLaw_card_sampledEdges H pU) hδ0 hδ1
    rw [show ((#H.edges : ℝ) * (pU : ℝ)) = trimSampleProb k D * (#H.edges : ℝ)
      by rw [hp_coe, mul_comm]] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have hEp_ge_a : (trimTargetDeg k D : ℝ) ≤ trimSampleProb k D * (#H.edges : ℝ) := by
      rw [trimSampleProb_def]
      have hle : (D : ℝ) ≤ (#H.edges : ℝ) := by exact_mod_cast hD_le_E
      calc (trimTargetDeg k D : ℝ) = (trimTargetDeg k D : ℝ) / (D : ℝ) * (D : ℝ) := by
            field_simp [hD_pos.ne']
        _ ≤ (trimTargetDeg k D : ℝ) / (D : ℝ) * (#H.edges : ℝ) := by gcongr
    have hδsq : 0 ≤ (trimDelta D) ^ 2 := sq_nonneg _
    nlinarith
  have hB_le : P.real B ≤ Real.sqrt (trimTailEps k D) := by
    have htail : Bin(D - 1, pU).real {y : ℕ | trimDegThreshold k D < 1 + (y : ℝ)} ≤
        trimTailEps k D :=
      binomial_pred_add_one_gt_le_trimTailEps HasLaw.id hp1 hδ0 hδ1 hδa hμ'
    have hsum_exp :
        ∫ ω, (deletedEdgeCount H D ω : ℝ) ∂P ≤
          trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * trimTailEps k D := by
      calc ∫ ω, (deletedEdgeCount H D ω : ℝ) ∂P
          ≤ ∫ ω, ∑ v : V, (sampledDegree H v ω : ℝ) *
              (if trimDegThreshold k D < (sampledDegree H v ω : ℝ) then 1 else 0) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite
              (deletedEdgeCount_le_sum_bad H D)
        _ = ∑ v : V, ∫ ω, (sampledDegree H v ω : ℝ) *
              (if trimDegThreshold k D < (sampledDegree H v ω : ℝ) then 1 else 0) ∂P :=
            integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
        _ ≤ ∑ v : V, (H.degree v : ℝ) * (pU : ℝ) *
              Bin(D - 1, pU).real {y : ℕ | trimDegThreshold k D < 1 + (y : ℝ)} :=
            Finset.sum_le_sum fun v _ ↦
              ProbabilityTheory.integral_mul_indicator_gt_le_of_hasLaw_binomial
                (hD ▸ H.degree_le_maxDegree v) h1D (hasLaw_sampledDegree H v pU) _
        _ ≤ ∑ v : V, (H.degree v : ℝ) * trimSampleProb k D * trimTailEps k D :=
            Finset.sum_le_sum fun v _ ↦ by
              rw [hp_coe]
              exact mul_le_mul_of_nonneg_left htail
                (mul_nonneg (Nat.cast_nonneg _) (trimSampleProb_nonneg k D))
        _ = trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * trimTailEps k D := by
            have hhand : (∑ v : V, (H.degree v : ℝ)) = (k : ℝ) * (#H.edges : ℝ) := by
              exact_mod_cast H.sum_degree_eq_mul_card_edges
            rw [← Finset.sum_mul, ← Finset.sum_mul, hhand]; ring
    set c : ℝ := trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * Real.sqrt (trimTailEps k D)
    have hε_pos : 0 < trimTailEps k D := trimTailEps_pos k D
    have hc_pos : 0 < c := by
      have ha_pos : (0 : ℝ) < (trimTargetDeg k D : ℝ) := by
        exact_mod_cast (by omega : 0 < trimTargetDeg k D)
      have hp_pos : 0 < trimSampleProb k D := by
        rw [trimSampleProb_def]; exact div_pos ha_pos hD_pos
      have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hmul_le : c * P.real B ≤ c * Real.sqrt (trimTailEps k D) := by
      calc c * P.real B
          ≤ c * P.real {ω | c ≤ (deletedEdgeCount H D ω : ℝ)} :=
            mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le)
              (measure_ne_top P _)) hc_pos.le
        _ ≤ ∫ ω, (deletedEdgeCount H D ω : ℝ) ∂P :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ Nat.cast_nonneg _)
              Integrable.of_finite c
        _ ≤ trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ) * trimTailEps k D := hsum_exp
        _ = c * Real.sqrt (trimTailEps k D) := by
            dsimp only [c]
            rw [mul_assoc (trimSampleProb k D * (k : ℝ) * (#H.edges : ℝ)),
              Real.mul_self_sqrt hε_pos.le]
    exact le_of_mul_le_mul_left hmul_le hc_pos
  rw [hcompl_eq]
  exact (measureReal_union_le A B).trans (add_le_add hA_le hB_le)

/-- On `ω ∈ goodTrimEvent H D`, the trimmed hypergraph retains at least
`p * |E| * (1 - δ - k * sqrt(ε_D))` edges. -/
theorem card_edges_trimmedHypergraph_ge_of_mem [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {D : ℕ} {ω : ↥H.edges → Bool}
    (hω : ω ∈ goodTrimEvent H D) :
    trimSampleProb k D * (#H.edges : ℝ) *
      (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D)) ≤
        (#(trimmedHypergraph H D ω).edges : ℝ) := by
  rcases mem_goodTrimEvent_iff.mp hω with ⟨hS, hR⟩
  have hcast : (#(trimmedHypergraph H D ω).edges : ℝ) =
      (#(sampledEdges H ω) : ℝ) - (deletedEdgeCount H D ω : ℝ) := by
    rw [deletedEdgeCount_def,
      Nat.cast_sub (Finset.card_le_card (trimmedHypergraph_edges_subset_sampledEdges H D ω))]
    ring
  rw [hcast]; linarith

end SampleAndTrim

/-! ### 4. Joint Non-Vacuity and Concrete Trimming Witnesses -/

section Witnesses

/-- **Joint non-vacuity witness**: for every `k ≥ 2`, there exists `D₀ ≥ 3` such that for every
`D ≥ D₀`, there exists a finite nonempty `D`-regular linear `k`-uniform hypergraph `H` on
`Fin n` (`1 ≤ n`) satisfying every hypothesis of `eventually_trimParams_valid` and
`prob_compl_goodTrimEvent_le`. -/
theorem exists_nonempty_regular_linear_trimRegime_witness (k : ℕ) (hk : 2 ≤ k) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (n : ℕ) (H : UniformHypergraph k (Fin (n + 1))),
        H.edges.Nonempty ∧ H.IsLinear ∧ H.maxDegree = D ∧
          (sampleMeasure H (trimSampleProbUnit k D)).real (goodTrimEvent H D)ᶜ ≤
            Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) +
              Real.sqrt (trimTailEps k D) := by
  obtain ⟨D₀, hD₀_ge3, hD₀⟩ := eventually_trimParams_valid k hk
  refine ⟨D₀, hD₀_ge3, fun D hD ↦ ?_⟩
  obtain ⟨n, H, hn1, hne, hlin, hdeg, _⟩ :=
    exists_regular_linear_uniformHypergraph k D hk (by omega : 1 ≤ D)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmax : H.maxDegree = D := le_antisymm
    (H.maxDegree_le_of_forall_degree_le fun v ↦ (hdeg v).le)
    ((hdeg 0).symm.trans_le (H.degree_le_maxDegree 0))
  obtain ⟨ha, hp1, hδ0, hδ1, hδa, _, hμ'⟩ := hD₀ D hD
  exact ⟨m, H, hne, hlin, hmax,
    prob_compl_goodTrimEvent_le hk hne hmax ha hp1 hδ0 hδ1 hδa hμ'⟩

/-- **Concrete deterministic trimming check on `fanoHypergraph`**: under the all-`true` sampling
configuration at `D = 3`, `trimmedHypergraph fanoHypergraph 3 ω` is linear, has maximum degree
at most `trimDegThreshold 3 3`, and satisfies `deletedEdgeCount_le_sum_bad`. -/
theorem fanoHypergraph_trimmedHypergraph_witness :
    let ω : ↥fanoHypergraph.edges → Bool := fun _ ↦ true
    (trimmedHypergraph fanoHypergraph 3 ω).IsLinear ∧
      ((trimmedHypergraph fanoHypergraph 3 ω).maxDegree : ℝ) ≤ trimDegThreshold 3 3 ∧
      (deletedEdgeCount fanoHypergraph 3 ω : ℝ) ≤
        ∑ v : Fin 7, (sampledDegree fanoHypergraph v ω : ℝ) *
          (if trimDegThreshold 3 3 < (sampledDegree fanoHypergraph v ω : ℝ) then 1 else 0) := by
  intro ω
  exact ⟨isLinear_trimmedHypergraph isLinear_fanoHypergraph 3 ω,
    maxDegree_trimmedHypergraph_le fanoHypergraph (by decide) ω,
    deletedEdgeCount_le_sum_bad fanoHypergraph 3 ω⟩

end Witnesses

end Papers.arxiv_2609_26133
