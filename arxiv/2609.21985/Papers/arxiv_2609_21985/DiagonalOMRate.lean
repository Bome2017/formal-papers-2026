module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.StationaryScoreLimit

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Diagonal Convergence Rate for Normalized OM Distance of HMMs

This module proves the `O(\sqrt{\log n / n})` stationary alignment-score convergence rate via the
Houdré–Kerchev staircase partition and squaring tower induction (`stationary_scoreOM_rate_hmm`),
and combines it with `hmm_initial_law_bias_rate` to obtain the uniform-over-initial-laws
`O(\sqrt{\log n / n})` diagonal convergence rate for expected normalized OM distance of independent
HMMs (`hmm_diagonal_om_rate`).

## Main declarations

- `stationary_scoreOM_rate_hmm`: `O(\sqrt{\log n / n})` convergence rate for stationary expected
  alignment score (`prop:diagonal-rate`, `\eqref{eq:score-rate-stationary}`).
- `hmm_diagonal_om_rate`: uniform-over-initial-laws `O(\sqrt{\log n / n})` diagonal convergence
  rate for expected normalized OM distance of independent HMMs (`prop:diagonal-rate`,
  `\eqref{eq:diagonal-rate}`, and `prop:gen-concentration` (iii)).

## Source correspondence

- `main.tex` (Section 2.3, Section 4, Section 6.1, and Section 6.3):
  - `prop:diagonal-rate`, `\eqref{eq:score-rate-stationary}`, `\eqref{eq:diagonal-rate}`, and
    `prop:gen-concentration` (iii): `stationary_scoreOM_rate_hmm`, `hmm_diagonal_om_rate`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Squaring Tower Induction and Stationary Score Rate -/

section StationaryScoreRate

private lemma stationary_scoreOM_squaring_step
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {m : ℕ} (hm : 2 ≤ m) (hm_even : 2 ∣ m) :
    let K := m * m
    let tmixRR := (tmix (R ⊗ₖ R) (prodProbVec (stationaryDist R) (stationaryDist R)) : ℝ)
    let C₀ : ℝ := 60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) + 4 * maxScore cSub δ
    stationaryMeanScoreOM R ν_emit φ cSub δ K / (K : ℝ) ≤
      stationaryMeanScoreOM R ν_emit φ cSub δ m / (m : ℝ) +
        C₀ * Real.sqrt (Real.log m / m) := by
  intro K tmixRR C₀
  obtain ⟨h_half, rfl_hm⟩ := hm_even
  have hm_half_eq : 2 * h_half = m := rfl_hm.symm
  let P := hmmPathMeasure (stationaryDist R)
    (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
  let μ := P.prod P
  have hm_pos : 0 < m := by omega
  have hK_pos : 0 < K := by positivity
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have htm_ge1 : (1 : ℝ) ≤ tmixRR := by
    change (1 : ℝ) ≤
      (tmix (R ⊗ₖ R) (fun x : Z × Z ↦ stationaryDist R x.1 * stationaryDist R x.2) : ℝ)
    rw [← stationaryDist_kronecker hR hR]
    exact_mod_cast one_le_tmix (isIrredAperiodicStochastic_kronecker hR hR)
  have hA_nn : 0 ≤ maxScoreDiff cSub δ := maxScoreDiff_nonneg cSub δ
  have hF_nn : 0 ≤ maxScore cSub δ := maxScore_nonneg hcost
  have hlogm_pos : 0 < Real.log m := by
    have hlog2 := Real.log_two_gt_d9
    exact lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hm_real)
  let I := Fin (K + 1) × Fin (K + 1) × Fin (K + 1) × Fin (K + 1)
  let a : I → ℕ := fun p ↦ min p.1.1 K
  let a' : I → ℕ := fun p ↦ max (min p.1.1 K) (min p.2.1.1 (min K (min p.1.1 K + m)))
  let b : I → ℕ := fun p ↦ min p.2.2.1.1 K
  let b' : I → ℕ := fun p ↦
    max (min p.2.2.1.1 K) (min p.2.2.2.1 (min K (min p.2.2.1.1 K + (m - (a' p - a p)))))
  have ha_le : ∀ p : I, a p ≤ a' p ∧ a' p ≤ K := fun p ↦
    ⟨le_max_left _ _, max_le (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hb_le : ∀ p : I, b p ≤ b' p ∧ b' p ≤ K := fun p ↦
    ⟨le_max_left _ _, max_le (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hdiff_le : ∀ p : I, a' p - a p + (b' p - b p) ≤ m := fun p ↦ by
    have ha_diff : a' p - a p ≤ m := by dsimp [a, a']; omega
    have hb_diff : b' p - b p ≤ m - (a' p - a p) := by dsimp [b, b']; omega
    omega
  have hI_ne : Nonempty I := ⟨⟨0, 0, 0, 0⟩⟩
  have hsup_bound := expected_max_slice_sub_expect_le hR (ν_emit := ν_emit) hφ hcost hI_ne
    a a' b b' m K ha_le hb_le hdiff_le
  let M_sup : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ := fun ω ↦ sSup (Set.range fun p : I ↦
    sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
      ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2) (a p) (a' p) (b p) (b' p) ∂μ)
  have hrec_rect : ∀ p : I,
      ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2) (a p) (a' p) (b p) (b' p) ∂μ ≤
      (1 / 2 : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m := fun p ↦ by
    have hrect := expectation_sliceScoreOM_le_half_stationary_hmm hR.toIsIrredStochastic
      (ν_emit := ν_emit) hφ hcost (ha_le p).1 (hb_le p).1 (hm_half_eq ▸ hdiff_le p) (n := h_half)
    have heq_mean : stationaryMeanScoreOM R ν_emit φ cSub δ m =
        ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 (2 * h_half) 0 (2 * h_half)
          ∂μ := by
      rw [stationaryMeanScoreOM_def, dite_eq_left hR]; simp [P, μ, hm_half_eq, sliceScoreOM_zero]
    rw [heq_mean]; exact hrect
  have hpoint_upper : ∀ ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)),
      sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 K 0 K ≤
      (m : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + 2 * (m : ℝ) * maxScore cSub δ +
      2 * (m : ℝ) * M_sup ω := fun ω ↦ by
    obtain ⟨aa, bb, aa', bb', harith, hpart⟩ :=
      exists_staircase_partition_scoreOM hcost m (by omega) (hmmObs φ ω.1) (hmmObs φ ω.2)
    have hstrip_le : ∀ r : Fin (2 * m),
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (aa r) (aa' r) (bb r) (bb' r) ≤
        (1 / 2 : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + M_sup ω := by
      intro r
      have hr := harith r
      have hm_step : (r.1 + 1) * m = r.1 * m + m := by ring
      let p : I :=
        (⟨aa r, by omega⟩, ⟨aa' r, by omega⟩, ⟨bb r, by omega⟩, ⟨bb' r, by omega⟩)
      have ha_eq : a p = aa r := min_eq_left (by omega)
      have ha'_eq : a' p = aa' r := by dsimp only [a', p]; omega
      have hb_eq : b p = bb r := min_eq_left (by omega)
      have hb'_eq : b' p = bb' r := by dsimp only [b', p]; rw [ha_eq, ha'_eq]; omega
      have hbd_sup : sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2)
            (aa r) (aa' r) (bb r) (bb' r) -
          ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
            (a p) (a' p) (b p) (b' p) ∂μ ≤ M_sup ω := by
        rw [← ha_eq, ← ha'_eq, ← hb_eq, ← hb'_eq]
        exact le_csSup (Set.toFinite _).bddAbove ⟨p, rfl⟩
      linarith [hrec_rect p]
    have hsum1 : ∑ r : Fin (2 * m),
          (sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (aa r) (aa' r) (bb r) (bb' r) +
            maxScore cSub δ) ≤
        ∑ _r : Fin (2 * m),
          ((1 / 2 : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + maxScore cSub δ + M_sup ω) :=
      Finset.sum_le_sum fun r _ ↦ by linarith [hstrip_le r]
    refine hpart.trans (hsum1.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hM_meas_and_int : Integrable M_sup μ := by
    have hslice_meas : ∀ p : I, Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p)) := fun p ↦ by
      have hp1 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
          fun i : Fin (a' p - a p) ↦ hmmObs φ ω.1 (a p + i.1)) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_hmmObs hφ _).comp measurable_fst
      have hp2 : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
          fun j : Fin (b' p - b p) ↦ hmmObs φ ω.2 (b p + j.1)) :=
        measurable_pi_iff.mpr fun j ↦ (measurable_hmmObs hφ _).comp measurable_snd
      have hs : Measurable (Function.uncurry (scoreOM cSub δ (p := a' p - a p)
          (q := b' p - b p))) := fun _ _ ↦ (Set.toFinite _).measurableSet
      exact hs.comp (hp1.prodMk hp2)
    have hM_eq : ∀ ω, M_sup ω = Finset.univ.sup' Finset.univ_nonempty (fun p : I ↦
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
          ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
            (a p) (a' p) (b p) (b' p) ∂μ) := fun ω ↦ by
      classical
      have hbd_a : BddAbove (Set.range fun p : I ↦
          sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
            ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
              (a p) (a' p) (b p) (b' p) ∂μ) := (Set.toFinite _).bddAbove
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : I ↦
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
          ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
            (a p) (a' p) (b p) (b' p) ∂μ)
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
      · rintro _ ⟨p, rfl⟩
        exact Finset.le_sup' (fun p : I ↦
          sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
            ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
              (a p) (a' p) (b p) (b' p) ∂μ) (Finset.mem_univ p)
      · exact hp₀ ▸ le_csSup hbd_a ⟨p₀, rfl⟩
    have hm_meas : Measurable M_sup := by
      let Y : I → ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ := fun p ω ↦
        sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
          ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
            (a p) (a' p) (b p) (b' p) ∂μ
      have hfun : M_sup = Finset.univ.sup' Finset.univ_nonempty Y := by
        ext ω; rw [hM_eq ω, Finset.sup'_apply]
      rw [hfun]
      exact Finset.measurable_sup' Finset.univ_nonempty fun p _ ↦
        (hslice_meas p).sub measurable_const
    refine Integrable.of_bound hm_meas.aestronglyMeasurable (maxScore cSub δ * K)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [hM_eq ω, Real.norm_eq_abs, abs_le]
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : I ↦
      sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) (a p) (a' p) (b p) (b' p) -
        ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
          (a p) (a' p) (b p) (b' p) ∂μ)
    rw [hp₀]
    have hmn : ((min (a' p₀ - a p₀) (b' p₀ - b p₀) : ℕ) : ℝ) ≤ K := by
      exact_mod_cast (min_le_left _ _).trans (by have := ha_le p₀; omega)
    have hnn_ω : 0 ≤ sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2)
        (a p₀) (a' p₀) (b p₀) (b' p₀) := scoreOM_nonneg cSub δ _ _
    have hle_ω : sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2)
          (a p₀) (a' p₀) (b p₀) (b' p₀) ≤ maxScore cSub δ * K :=
      (scoreOM_le_maxScore_mul_min hcost _ _).trans (mul_le_mul_of_nonneg_left hmn hF_nn)
    have hbd_int : 0 ≤ ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
          (a p₀) (a' p₀) (b p₀) (b' p₀) ∂μ ∧
        ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
          (a p₀) (a' p₀) (b p₀) (b' p₀) ∂μ ≤ maxScore cSub δ * K := by
      refine ⟨integral_nonneg fun _ ↦ scoreOM_nonneg cSub δ _ _, ?_⟩
      calc ∫ ω', sliceScoreOM cSub δ (hmmObs φ ω'.1) (hmmObs φ ω'.2)
              (a p₀) (a' p₀) (b p₀) (b' p₀) ∂μ
          ≤ ∫ _ω', maxScore cSub δ * K ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ scoreOM_nonneg cSub δ _ _)
              (integrable_const _) (Eventually.of_forall fun ω' ↦
                (scoreOM_le_maxScore_mul_min hcost _ _).trans
                  (mul_le_mul_of_nonneg_left hmn hF_nn))
        _ = maxScore cSub δ * K := by simp [μ, P]
    constructor <;> linarith
  have hslice_int := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 K 0 K
  have hrhs_int : Integrable (fun ω ↦
      (m : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + 2 * (m : ℝ) * maxScore cSub δ +
      2 * (m : ℝ) * M_sup ω) μ :=
    (integrable_const _).add (hM_meas_and_int.const_mul _)
  have hint_upper := integral_mono hslice_int hrhs_int hpoint_upper
  have hmean_K : stationaryMeanScoreOM R ν_emit φ cSub δ K =
      ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 K 0 K ∂μ := by
    rw [stationaryMeanScoreOM_def, dite_eq_left hR]; simp [P, μ, sliceScoreOM_zero]
  have hrhs_eval :
      ∫ ω, ((m : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + 2 * (m : ℝ) * maxScore cSub δ +
        2 * (m : ℝ) * M_sup ω) ∂μ =
      (m : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + 2 * (m : ℝ) * maxScore cSub δ +
        2 * (m : ℝ) * ∫ ω, M_sup ω ∂μ := by
    rw [integral_add (integrable_const _) (hM_meas_and_int.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul]
    simp [μ, P]
  rw [← hmean_K, hrhs_eval] at hint_upper
  have hcardI_le : (Fintype.card I : ℝ) ≤ (m + 1) ^ 8 := by
    have hK1_le : (K + 1 : ℝ) ≤ (m + 1) ^ 2 := by
      have : (m * m + 1 : ℝ) ≤ (m + 1) ^ 2 := by nlinarith [hm_real]
      exact_mod_cast this
    calc (Fintype.card I : ℝ) = ((K + 1 : ℝ)) ^ 4 := by
          simp only [I, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      _ ≤ ((m + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hK1_le 4
      _ = (m + 1) ^ 8 := by ring
  have hlog_bound : Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) ≤ 25 * Real.log m := by
    have h2m : (m + 1 : ℝ) ≤ 2 * m := by linarith
    have harg_le : 2 * (Fintype.card I : ℝ) * (m + 1) + 4 ≤ (m : ℝ) ^ 25 := by
      have hm10 : (2 : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hm_real 10
      have hm19_pos : (0 : ℝ) < (m : ℝ) ^ 19 := by positivity
      have hm19_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ 19 := by
        have h219 : (2 : ℝ) ^ 19 ≤ (m : ℝ) ^ 19 := pow_le_pow_left₀ (by norm_num) hm_real 19
        linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 19 by norm_num]
      calc 2 * (Fintype.card I : ℝ) * (m + 1) + 4
          ≤ 2 * (m + 1) ^ 8 * (m + 1) + 4 := by gcongr
        _ = 2 * (m + 1) ^ 9 + 4 := by ring
        _ ≤ 2 * (2 * m) ^ 9 + 4 := by gcongr
        _ = 2 ^ 10 * (m : ℝ) ^ 9 + 4 := by ring
        _ ≤ (m : ℝ) ^ 10 * (m : ℝ) ^ 9 + (m : ℝ) ^ 19 := by nlinarith
        _ = 2 * (m : ℝ) ^ 19 := by ring
        _ ≤ (m : ℝ) * (m : ℝ) ^ 19 := mul_le_mul_of_nonneg_right hm_real hm19_pos.le
        _ ≤ (m : ℝ) ^ 25 := by
            have : (m : ℝ) * (m : ℝ) ^ 19 = (m : ℝ) ^ 20 := by ring
            rw [this]
            exact pow_le_pow_right₀ (by linarith) (by omega)
    have harg_pos : 0 < 2 * (Fintype.card I : ℝ) * (m + 1) + 4 := by positivity
    calc Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4)
        ≤ Real.log ((m : ℝ) ^ 25) := Real.log_le_log harg_pos harg_le
      _ = 25 * Real.log m := by rw [Real.log_pow]; ring
  have hv_m : 36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1 : ℝ) *
      Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2 ≤
      36 * (tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m : ℝ) * Real.log m) * 25 := by
    have hm1_le : (m + 1 : ℝ) ≤ 2 * m := by linarith
    have htm_nn : 0 ≤ tmixRR := by positivity
    have hA1_nn : 0 ≤ (maxScoreDiff cSub δ + 1) ^ 2 := by positivity
    have hlog_arg_nn : 0 ≤ Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) :=
      Real.log_nonneg (by linarith [show 0 ≤ 2 * (Fintype.card I : ℝ) * (m + 1) by positivity])
    calc 36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1 : ℝ) *
          Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2
        ≤ 36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (2 * m) * (25 * Real.log m) / 2 := by
          gcongr
      _ = 36 * (tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m : ℝ) * Real.log m) * 25 := by ring
  have hsqrt_M : Real.sqrt (36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1 : ℝ) *
        Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2) ≤
      6 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt 25 *
        Real.sqrt (m * Real.log m) := by
    have htm_nn : 0 ≤ tmixRR := by positivity
    calc Real.sqrt (36 * tmixRR * (maxScoreDiff cSub δ + 1) ^ 2 * (m + 1) *
          Real.log (2 * (Fintype.card I : ℝ) * (m + 1) + 4) / 2)
        ≤ Real.sqrt ((6 * (maxScoreDiff cSub δ + 1)) ^ 2 *
            ((tmixRR * 25) * (m * Real.log m))) :=
          Real.sqrt_le_sqrt (hv_m.trans_eq (by ring))
      _ = 6 * (maxScoreDiff cSub δ + 1) *
            (Real.sqrt (tmixRR * 25) * Real.sqrt (m * Real.log m)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity)]
      _ = 6 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt 25 *
            Real.sqrt (m * Real.log m) := by
          rw [Real.sqrt_mul htm_nn 25]; ring
  have hm_inv_le_sqrt : (1 : ℝ) / m ≤ Real.sqrt (Real.log m / m) := by
    have h1 : (1 : ℝ) / m ≤ Real.log m := by
      have ha : (1 : ℝ) / m ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hm_real
      have hlog2 := Real.log_two_gt_d9
      have hb : (1 / 2 : ℝ) ≤ Real.log m :=
        (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hm_real)
      linarith
    have hsq : ((1 : ℝ) / m) ^ 2 ≤ Real.log m / m := by
      rw [sq, div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right (by positivity)]
      exact h1
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hsqrt_25 : Real.sqrt 25 ≤ 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_mlogm : Real.sqrt ((m : ℝ) * Real.log m) / m = Real.sqrt (Real.log m / m) := by
    conv_lhs => rhs; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m)]
    rw [← Real.sqrt_div (by positivity), sq, mul_div_mul_left _ _ (by positivity)]
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hdiv_step : stationaryMeanScoreOM R ν_emit φ cSub δ K / (K : ℝ) ≤
      stationaryMeanScoreOM R ν_emit φ cSub δ m / (m : ℝ) +
        (2 * maxScore cSub δ + 2 * ∫ ω, M_sup ω ∂μ) / m := by
    rw [div_le_iff₀ hK_real_pos]
    have hK_eq : (K : ℝ) = (m : ℝ) * m := by push_cast [K]; ring
    rw [hK_eq]
    calc stationaryMeanScoreOM R ν_emit φ cSub δ K
        ≤ (m : ℝ) * stationaryMeanScoreOM R ν_emit φ cSub δ m + 2 * (m : ℝ) * maxScore cSub δ +
            2 * (m : ℝ) * ∫ ω, M_sup ω ∂μ := hint_upper
      _ = (stationaryMeanScoreOM R ν_emit φ cSub δ m / (m : ℝ) +
            (2 * maxScore cSub δ + 2 * ∫ ω, M_sup ω ∂μ) / m) * ((m : ℝ) * m) := by
          field_simp [hm_real_pos.ne']; ring
  have hrem_bound : (2 * maxScore cSub δ + 2 * ∫ ω, M_sup ω ∂μ) / m ≤
      C₀ * Real.sqrt (Real.log m / m) := by
    have hM_le : ∫ ω, M_sup ω ∂μ ≤
        6 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * 5 * Real.sqrt (m * Real.log m) +
          maxScore cSub δ := by
      change ∫ ω, M_sup ω ∂μ ≤ _ at hsup_bound
      have hprod_le : 6 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt 25 *
            Real.sqrt (m * Real.log m) ≤
          6 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * 5 * Real.sqrt (m * Real.log m) := by
        gcongr
      linarith [hsup_bound, hsqrt_M, hprod_le]
    have h2 : (2 * maxScore cSub δ + 2 * ∫ ω, M_sup ω ∂μ) / m ≤
        (4 * maxScore cSub δ +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt (m * Real.log m)) / m :=
      div_le_div_of_nonneg_right (by linarith) hm_real_pos.le
    have h3 : (4 * maxScore cSub δ +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt (m * Real.log m)) / m =
        4 * maxScore cSub δ * (1 / m) +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) *
            (Real.sqrt (m * Real.log m) / m) := by ring
    have h4 : 4 * maxScore cSub δ * (1 / m) +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) *
            (Real.sqrt (m * Real.log m) / m) ≤
        4 * maxScore cSub δ * Real.sqrt (Real.log m / m) +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt (Real.log m / m) := by
      rw [hsqrt_mlogm]; gcongr
    have h5 : 4 * maxScore cSub δ * Real.sqrt (Real.log m / m) +
          60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) * Real.sqrt (Real.log m / m) =
        C₀ * Real.sqrt (Real.log m / m) := by
      dsimp only [C₀]; ring
    linarith
  linarith

private lemma stationary_scoreOM_tower_rate
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let tmixRR := (tmix (R ⊗ₖ R) (prodProbVec (stationaryDist R) (stationaryDist R)) : ℝ)
    let C₀ : ℝ := 60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) + 4 * maxScore cSub δ
    ∀ (m₀ : ℕ), 2 ≤ m₀ → 2 ∣ m₀ → ∀ (k : ℕ),
      stationaryMeanScoreOM R ν_emit φ cSub δ (m₀ ^ (2 ^ k)) / ((m₀ ^ (2 ^ k) : ℕ) : ℝ) -
        stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) ≤
      (8 : ℝ) * C₀ * Real.sqrt (Real.log m₀ / m₀) := by
  intro tmixRR C₀ m₀ hm₀ hm₀_even k
  have hA_nn := maxScoreDiff_nonneg cSub δ
  have hF_nn := maxScore_nonneg hcost
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let seq : ℕ → ℕ := fun j ↦ m₀ ^ (2 ^ j)
  have hseq0 : seq 0 = m₀ := by simp [seq]
  have hseq_succ : ∀ j, seq (j + 1) = seq j * seq j := fun j ↦ by
    simp [seq, pow_succ, pow_mul]
  have hseq_ge2 : ∀ j, 2 ≤ seq j := fun j ↦ by
    induction j with
    | zero => simpa [seq] using hm₀
    | succ j ih => rw [hseq_succ]; nlinarith
  have hseq_even : ∀ j, 2 ∣ seq j := fun j ↦ by
    induction j with
    | zero => simpa [seq] using hm₀_even
    | succ j ih => rw [hseq_succ]; exact dvd_mul_of_dvd_left ih _
  have hm₀_real : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hlogm₀_pos : 0 ≤ Real.log m₀ :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ m₀)
  have hdecay : ∀ j : ℕ,
      Real.sqrt (Real.log (seq j : ℝ) / (seq j : ℝ)) ≤
        4 * (1 / 2 : ℝ) ^ j * Real.sqrt (Real.log m₀ / m₀) := by
    intro j
    have hm₀_pos : (0 : ℝ) < m₀ := by positivity
    have hlog_eq : Real.log (seq j : ℝ) / (seq j : ℝ) =
        ((2 : ℝ) ^ j / (m₀ : ℝ) ^ (2 ^ j - 1)) * (Real.log m₀ / m₀) := by
      have hpow : (m₀ : ℝ) ^ (2 ^ j) = (m₀ : ℝ) ^ (2 ^ j - 1) * (m₀ : ℝ) := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [← pow_succ, Nat.sub_add_cancel h1]
      change Real.log ((m₀ ^ (2 ^ j) : ℕ) : ℝ) / ((m₀ ^ (2 ^ j) : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Real.log_pow, hpow, Nat.cast_pow]
      push_cast; field_simp [hm₀_pos.ne']
    have hfrac_le : (2 : ℝ) ^ j / (m₀ : ℝ) ^ (2 ^ j - 1) ≤ (4 * (1 / 2 : ℝ) ^ j) ^ 2 := by
      have hdenom1 : 0 < (m₀ : ℝ) ^ (2 ^ j - 1) := by positivity
      rcases lt_or_ge j 3 with hj | hj
      · interval_cases j
        · simp
        · norm_num; rw [div_le_iff₀ hm₀_pos]; linarith
        · have hm2 : (4 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by nlinarith
          have hm3 : (8 : ℝ) ≤ (m₀ : ℝ) ^ 3 := by nlinarith
          rw [div_le_iff₀ hdenom1]; norm_num; linarith
      · have h_ineq : 3 * j ≤ 2 ^ j + 3 := by
          clear hlog_eq hdenom1
          induction j, hj using Nat.le_induction with
          | base => decide
          | succ r hr ih =>
            have h4 : 4 ≤ 2 ^ r :=
              Nat.le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hr)
            rw [pow_succ 2 r]
            omega
        have h1 : (2 : ℝ) ^ (3 * j) ≤ (2 : ℝ) ^ (2 ^ j + 3) :=
          pow_le_pow_right₀ (by norm_num) h_ineq
        have hm_le : (2 : ℝ) ^ (2 ^ j - 1) ≤ (m₀ : ℝ) ^ (2 ^ j - 1) :=
          pow_le_pow_left₀ (by norm_num) hm₀_real _
        have hdenom2 : 0 < (2 : ℝ) ^ (2 * j) := by positivity
        have hrw : (4 * (1 / 2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ 4 / (2 : ℝ) ^ (2 * j) := by
          calc (4 * (1 / 2 : ℝ) ^ j) ^ 2
              = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ j)⁻¹ ^ 2 := by
                rw [mul_pow, one_div, inv_pow]; norm_num
            _ = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (2 * j))⁻¹ := by
                rw [← inv_pow, ← pow_mul, mul_comm j 2, inv_pow]
            _ = (2 : ℝ) ^ 4 / (2 : ℝ) ^ (2 * j) := (div_eq_mul_inv _ _).symm
        rw [hrw, div_le_div_iff₀ hdenom1 hdenom2]
        calc (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * j)
            = (2 : ℝ) ^ (3 * j) := by rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ (2 ^ j + 3) := h1
          _ = (2 : ℝ) ^ 4 * (2 : ℝ) ^ (2 ^ j - 1) := by
              have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ 4 * (m₀ : ℝ) ^ (2 ^ j - 1) := by gcongr
    rw [hlog_eq]
    calc Real.sqrt (((2 : ℝ) ^ j / (m₀ : ℝ) ^ (2 ^ j - 1)) * (Real.log m₀ / m₀))
        ≤ Real.sqrt ((4 * (1 / 2 : ℝ) ^ j) ^ 2 * (Real.log m₀ / m₀)) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul_of_nonneg_right hfrac_le (div_nonneg hlogm₀_pos hm₀_pos.le)
      _ = 4 * (1 / 2 : ℝ) ^ j * Real.sqrt (Real.log m₀ / m₀) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hstep : ∀ j,
      stationaryMeanScoreOM R ν_emit φ cSub δ (seq (j + 1)) / ((seq (j + 1) : ℕ) : ℝ) -
        stationaryMeanScoreOM R ν_emit φ cSub δ (seq j) / ((seq j : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ j * (4 * C₀ * Real.sqrt (Real.log m₀ / m₀)) := by
    intro j
    have hs := stationary_scoreOM_squaring_step hR (ν_emit := ν_emit) hφ hcost
      (hseq_ge2 j) (hseq_even j)
    rw [← hseq_succ] at hs
    have hC_le : 48 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) + 4 * maxScore cSub δ ≤ C₀ := by
      dsimp only [C₀]; nlinarith [Real.sqrt_nonneg tmixRR, maxScoreDiff_nonneg cSub δ]
    have hs' : stationaryMeanScoreOM R ν_emit φ cSub δ (seq (j + 1)) / ((seq (j + 1) : ℕ) : ℝ) ≤
        stationaryMeanScoreOM R ν_emit φ cSub δ (seq j) / ((seq j : ℕ) : ℝ) +
          C₀ * Real.sqrt (Real.log (seq j : ℝ) / (seq j : ℝ)) := by
      have hsq_nn : 0 ≤ Real.sqrt (Real.log (seq j : ℝ) / (seq j : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    have hd := mul_le_mul_of_nonneg_left (hdecay j) hC₀_nn
    linarith
  have htele :
      stationaryMeanScoreOM R ν_emit φ cSub δ (seq k) / ((seq k : ℕ) : ℝ) -
        stationaryMeanScoreOM R ν_emit φ cSub δ (seq 0) / ((seq 0 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range k,
        (stationaryMeanScoreOM R ν_emit φ cSub δ (seq (j + 1)) / ((seq (j + 1) : ℕ) : ℝ) -
          stationaryMeanScoreOM R ν_emit φ cSub δ (seq j) / ((seq j : ℕ) : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hseq0' : m₀ ^ (2 ^ k) = seq k := rfl
  rw [hseq0', ← hseq0, htele, hseq0]
  have hsum_le : ∑ j ∈ Finset.range k,
        (stationaryMeanScoreOM R ν_emit φ cSub δ (seq (j + 1)) / ((seq (j + 1) : ℕ) : ℝ) -
          stationaryMeanScoreOM R ν_emit φ cSub δ (seq j) / ((seq j : ℕ) : ℝ)) ≤
      (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (4 * C₀ * Real.sqrt (Real.log m₀ / m₀)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hstep j
  have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    norm_num; linarith
  refine hsum_le.trans ?_
  calc (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) * (4 * C₀ * Real.sqrt (Real.log m₀ / m₀))
      ≤ 2 * (4 * C₀ * Real.sqrt (Real.log m₀ / m₀)) :=
        mul_le_mul_of_nonneg_right hgeom (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    _ = 8 * C₀ * Real.sqrt (Real.log m₀ / m₀) := by ring

/-- **Stationary alignment-score convergence rate**
(`prop:diagonal-rate`, `\eqref{eq:score-rate-stationary}`):
for an irreducible aperiodic HMM, there exists `C_s \ge 0` such that for all `n \ge 2`,
`0 \le \lambda_s - \frac{1}{n} \mathbb{E}_{\pi,\pi}[L_s(X_{1:n}, Y_{1:n})] \le`
`C_s \sqrt{\log n / n}`. -/
theorem stationary_scoreOM_rate_hmm
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    ∃ C_s ≥ 0, ∀ {n : ℕ}, 2 ≤ n →
      0 ≤ stationaryScoreLimit R ν_emit φ cSub δ -
          stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) ∧
        stationaryScoreLimit R ν_emit φ cSub δ -
          stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) ≤
          C_s * Real.sqrt (Real.log n / n) := by
  have := Fintype.ofFinite Alpha
  let tmixRR := (tmix (R ⊗ₖ R) (prodProbVec (stationaryDist R) (stationaryDist R)) : ℝ)
  let C₀ : ℝ := 60 * Real.sqrt tmixRR * (maxScoreDiff cSub δ + 1) + 4 * maxScore cSub δ
  have hA_nn := maxScoreDiff_nonneg cSub δ
  have hF_nn := maxScore_nonneg hcost
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let C_s : ℝ := 16 * C₀ + 4 * maxScore cSub δ
  refine ⟨C_s, by positivity, fun {n} hn ↦ ?_⟩
  have hlow : 0 ≤ stationaryScoreLimit R ν_emit φ cSub δ -
      stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) :=
    sub_nonneg.mpr (stationaryMeanScoreOM_div_le_limit hR hφ hcost (by omega))
  refine ⟨hlow, ?_⟩
  let m₀ : ℕ := 2 * (n / 2)
  have hm₀_ge2 : 2 ≤ m₀ := by omega
  have hm₀_even : 2 ∣ m₀ := dvd_mul_right 2 _
  have hm₀_le_n : m₀ ≤ n := by omega
  have hn_le_2m₀ : n ≤ 2 * m₀ := by omega
  have hm₀_pos : 0 < m₀ := by omega
  have hn_pos : 0 < n := by omega
  have hlogn_pos : 0 < Real.log n := by
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn_real)
  have htend_sub : Tendsto (fun k : ℕ ↦
      stationaryMeanScoreOM R ν_emit φ cSub δ (m₀ ^ (2 ^ k)) / ((m₀ ^ (2 ^ k) : ℕ) : ℝ))
      atTop (𝓝 (stationaryScoreLimit R ν_emit φ cSub δ)) := by
    have hpow_tend : Tendsto (fun k : ℕ ↦ m₀ ^ (2 ^ k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < m₀)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 2))
    exact (tendsto_stationaryMeanScoreOM_div hR hφ hcost).comp hpow_tend
  have hlim_m₀ : stationaryScoreLimit R ν_emit φ cSub δ -
      stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) ≤
      8 * C₀ * Real.sqrt (Real.log m₀ / m₀) := by
    have htend_diff : Tendsto (fun k : ℕ ↦
        stationaryMeanScoreOM R ν_emit φ cSub δ (m₀ ^ (2 ^ k)) / ((m₀ ^ (2 ^ k) : ℕ) : ℝ) -
          stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ))
        atTop (𝓝 (stationaryScoreLimit R ν_emit φ cSub δ -
          stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ))) :=
      htend_sub.sub tendsto_const_nhds
    exact le_of_tendsto htend_diff
      (Eventually.of_forall fun k ↦ stationary_scoreOM_tower_rate hR hφ hcost m₀ hm₀_ge2 hm₀_even k)
  have hm₀_mean_le_n : stationaryMeanScoreOM R ν_emit φ cSub δ m₀ ≤
      stationaryMeanScoreOM R ν_emit φ cSub δ n := by
    let P := hmmPathMeasure (stationaryDist R)
      (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
    have hm₀_int := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 m₀ 0 m₀
    have hn_int := integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 n 0 n
    have hmono := integral_mono hm₀_int hn_int fun ω ↦
      sliceScoreOM_mono cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) le_rfl hm₀_le_n le_rfl hm₀_le_n
    have heq_m₀ : stationaryMeanScoreOM R ν_emit φ cSub δ m₀ =
        ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 m₀ 0 m₀ ∂(P.prod P) := by
      rw [stationaryMeanScoreOM_def, dite_eq_left hR]; simp [P, sliceScoreOM_zero]
    have heq_n : stationaryMeanScoreOM R ν_emit φ cSub δ n =
        ∫ ω, sliceScoreOM cSub δ (hmmObs φ ω.1) (hmmObs φ ω.2) 0 n 0 n ∂(P.prod P) := by
      rw [stationaryMeanScoreOM_def, dite_eq_left hR]; simp [P, sliceScoreOM_zero]
    rw [heq_m₀, heq_n]; exact hmono
  have hdiv_step : stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) -
      stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) ≤ maxScore cSub δ / m₀ := by
    have hm₀_nn : 0 ≤ stationaryMeanScoreOM R ν_emit φ cSub δ m₀ := by
      rw [stationaryMeanScoreOM_def, dite_eq_left hR]
      exact integral_nonneg fun ω ↦ scoreOM_nonneg cSub δ _ _
    have hm₀_up : stationaryMeanScoreOM R ν_emit φ cSub δ m₀ ≤ maxScore cSub δ * m₀ := by
      rw [stationaryMeanScoreOM_def, dite_eq_left hR]
      let P := hmmPathMeasure (stationaryDist R)
        (isProbDist_stationaryDist hR.toIsIrredStochastic) R hR.isStochasticMatrix ν_emit
      calc ∫ ω, scoreOM cSub δ (fun i : Fin m₀ ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin m₀ ↦ hmmObs φ ω.2 j.1) ∂(P.prod P)
          ≤ ∫ _ω, maxScore cSub δ * m₀ ∂(P.prod P) :=
            integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ scoreOM_nonneg cSub δ _ _)
              (integrable_const _) (Eventually.of_forall fun ω ↦
                (scoreOM_le_maxScore_mul_min hcost _ _).trans (by simp [min_self]))
        _ = maxScore cSub δ * m₀ := by simp [P]
    have hdiff_n : ((n : ℝ) - m₀) ≤ 1 := by exact_mod_cast (by omega : n - m₀ ≤ 1)
    have hm₀_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hm₀_le_nr : (m₀ : ℝ) ≤ n := Nat.cast_le.mpr hm₀_le_n
    calc stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) -
          stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ)
        ≤ stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) -
            stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (n : ℝ) := by
          gcongr
      _ = stationaryMeanScoreOM R ν_emit φ cSub δ m₀ * ((n : ℝ) - m₀) / ((m₀ : ℝ) * n) := by
          field_simp [hm₀_r.ne', hn_r.ne']
      _ ≤ (maxScore cSub δ * m₀) * 1 / ((m₀ : ℝ) * n) := by
          gcongr
      _ = maxScore cSub δ / n := by
          rw [mul_one, mul_comm (maxScore cSub δ) (m₀ : ℝ), mul_div_mul_left _ _ hm₀_r.ne']
      _ ≤ maxScore cSub δ / m₀ := div_le_div_of_nonneg_left hF_nn hm₀_r hm₀_le_nr
  have hsqrt_m₀_le : Real.sqrt (Real.log m₀ / m₀) ≤ 2 * Real.sqrt (Real.log n / n) := by
    have hm₀_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hm₀_le_nr : (m₀ : ℝ) ≤ n := Nat.cast_le.mpr hm₀_le_n
    have hn_le_2m₀_r : (n : ℝ) ≤ 2 * m₀ := by exact_mod_cast hn_le_2m₀
    have hlogm₀_le : Real.log m₀ ≤ Real.log n := Real.log_le_log hm₀_r hm₀_le_nr
    have hdiv_le : Real.log m₀ / m₀ ≤ 2 * (Real.log n / n) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm₀_r hn_r]
      calc Real.log m₀ * n ≤ Real.log n * n := mul_le_mul_of_nonneg_right hlogm₀_le hn_r.le
        _ ≤ Real.log n * (2 * m₀) := mul_le_mul_of_nonneg_left hn_le_2m₀_r hlogn_pos.le
        _ = 2 * Real.log n * m₀ := by ring
    calc Real.sqrt (Real.log m₀ / m₀)
        ≤ Real.sqrt (2 * (Real.log n / n)) := Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt 2 * Real.sqrt (Real.log n / n) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (Real.log n / n) := by
          gcongr
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
  have hm₀_inv_le : (1 : ℝ) / m₀ ≤ 4 * Real.sqrt (Real.log n / n) := by
    have hm₀_r : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm₀_ge2
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hn_le_2m₀_r : (n : ℝ) ≤ 2 * m₀ := by exact_mod_cast hn_le_2m₀
    have hlog2 := Real.log_two_gt_d9
    have hlog_n_half : (1 / 2 : ℝ) ≤ Real.log n :=
      (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have h1 : (1 : ℝ) / m₀ ≤ 2 / n := by
      rw [div_le_div_iff₀ (by positivity) hn_r]; linarith
    have h2 : (1 : ℝ) / n ≤ Real.sqrt (Real.log n / n) := by
      have hsq : ((1 : ℝ) / n) ^ 2 ≤ Real.log n / n := by
        rw [sq, div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hn_r]
        have h_inv : (1 : ℝ) / n ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn)
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have h2' : (2 : ℝ) / n = 2 * ((1 : ℝ) / n) := by ring
    have hsq_nn : 0 ≤ Real.sqrt (Real.log n / n) := Real.sqrt_nonneg _
    linarith
  calc stationaryScoreLimit R ν_emit φ cSub δ -
        stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ)
      = (stationaryScoreLimit R ν_emit φ cSub δ -
          stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ)) +
        (stationaryMeanScoreOM R ν_emit φ cSub δ m₀ / (m₀ : ℝ) -
          stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ)) := by ring
    _ ≤ 8 * C₀ * Real.sqrt (Real.log m₀ / m₀) + maxScore cSub δ * (1 / m₀) := by
        rw [mul_one_div]; exact add_le_add hlim_m₀ hdiv_step
    _ ≤ 8 * C₀ * (2 * Real.sqrt (Real.log n / n)) +
          maxScore cSub δ * (4 * Real.sqrt (Real.log n / n)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsqrt_m₀_le (by positivity))
          (mul_le_mul_of_nonneg_left hm₀_inv_le hF_nn)
    _ = C_s * Real.sqrt (Real.log n / n) := by dsimp only [C_s]; ring

end StationaryScoreRate

/-! ### 2. Diagonal Convergence Rate for Normalized OM Distance -/

section DiagonalOMRate

/-- **Diagonal `O(\sqrt{\log n / n})` expected normalized OM distance rate for HMMs**
(`prop:diagonal-rate`, `\eqref{eq:diagonal-rate}`, and `prop:gen-concentration` (iii)):
there exists `C_{\mathrm{rate}} \ge 0` independent of `\mu` such that for any initial distribution
`\mu` and all `n \ge 2`,
`\bigl| \frac{1}{n} \mathbb{E}_{\mu,\mu}[d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})] -
\gamma \bigr| \le C_{\mathrm{rate}} \sqrt{\log n / n}`,
where `\gamma = 2 \mathbb{E}_\pi[\delta(X_1)] - \lambda_s`. -/
theorem hmm_diagonal_om_rate
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let π := stationaryDist R
    let hπ := isProbDist_stationaryDist hR.toIsIrredStochastic
    let P_π := hmmPathMeasure π hπ R hR.isStochasticMatrix ν_emit
    let gammaDiag : ℝ :=
      2 * (∫ ω, δ (hmmObs φ ω 0) ∂P_π) - stationaryScoreLimit R ν_emit φ cSub δ
    ∃ C_rate ≥ 0, ∀ (μ : Z → ℝ) (hμ : IsProbDist μ) {n : ℕ}, 2 ≤ n →
      |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
          ∂((hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit).prod
            (hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit))) / n - gammaDiag| ≤
        C_rate * Real.sqrt (Real.log n / n) := by
  classical
  have := Fintype.ofFinite Alpha
  intro π hπ P_π gammaDiag
  obtain ⟨C_s, hC_s_nn, hscore_rate⟩ := stationary_scoreOM_rate_hmm hR (ν_emit := ν_emit) hφ hcost
  let F : (n : ℕ) → (Fin n → Alpha) → (Fin n → Alpha) → ℝ :=
    fun _ x y ↦ omDistVec cSub δ δ x y
  have hM_nn : 0 ≤ maxSubst cSub := maxSubst_nonneg hcost.toIsOMCost
  have hF_bound : ∀ n (x y : Fin n → Alpha), 0 ≤ F n x y ∧ F n x y ≤ maxSubst cSub * n :=
    fun n x y ↦ ⟨omDissim_nonneg hcost.toIsOMCost _ _,
      omDissim_le_maxSubst_mul hcost.toIsOMCost (List.length_ofFn) (List.length_ofFn)⟩
  have hF_left : ∀ n (x x' y : Fin n → Alpha),
      |F n x y - F n x' y| ≤
        maxSubst cSub * ((Finset.univ.filter (fun i : Fin n ↦ x i ≠ x' i)).card : ℝ) := by
    intro n x x' y
    simpa [F] using abs_omDistVec_sub_le hcost x x' y y
  have hF_right : ∀ n (x y y' : Fin n → Alpha),
      |F n x y - F n x y'| ≤
        maxSubst cSub * ((Finset.univ.filter (fun i : Fin n ↦ y i ≠ y' i)).card : ℝ) := by
    intro n x y y'
    simpa [F] using abs_omDistVec_sub_le hcost x x y y'
  obtain ⟨B₂, hB₂_nn, hbias_rate⟩ := hmm_initial_law_bias_rate hR hR (ν₁ := ν_emit) (ν₂ := ν_emit)
    hφ hφ F hM_nn hF_bound hF_left hF_right
  refine ⟨C_s + B₂, by positivity, fun μ hμ {n} hn ↦ ?_⟩
  obtain ⟨P_stat, hP_stat⟩ : ∃ P_stat : Measure ((ℕ → Z) × (ℕ → U)), P_stat = P_π := ⟨P_π, rfl⟩
  have instP_stat : IsProbabilityMeasure P_stat := by rw [hP_stat]; infer_instance
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let T₁ : (ℕ → Z) × (ℕ → U) → (ℕ → Z) × (ℕ → U) :=
    Prod.map (TauCeti.Probability.shift Z) (TauCeti.Probability.shift U)
  have hinv := invariant_stationaryDist_measure hR.toIsIrredStochastic
  have hmp₁ : MeasurePreserving T₁ P_stat P_stat := by
    rw [hP_stat]
    exact (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv).prod
      (Measure.isWeaklyMixing_shift_infinitePi_const ν_emit).measurePreserving
  have hδ_int : ∀ k : ℕ, Integrable (fun ω : (ℕ → Z) × (ℕ → U) ↦ δ (hmmObs φ ω k)) P_stat := by
    intro k
    have hm : Measurable (fun ω : (ℕ → Z) × (ℕ → U) ↦ δ (hmmObs φ ω k)) :=
      Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet) (measurable_hmmObs hφ k)
    exact Integrable.of_bound hm.aestronglyMeasurable (maxGapCost δ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hcost.ins_pos _).le]; exact le_maxGapCost δ _)
  have hδ_shift : ∀ k : ℕ, ∫ ω, δ (hmmObs φ ω k) ∂P_stat = ∫ ω, δ (hmmObs φ ω 0) ∂P_stat := by
    intro k
    have hmp := hmp₁.iterate k
    have hprod_iter : ∀ r : ℕ, T₁^[r] =
        Prod.map ((TauCeti.Probability.shift Z)^[r]) ((TauCeti.Probability.shift U)^[r]) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ', ih, Function.iterate_succ', Function.iterate_succ',
          Prod.map_comp_map]
    let G : (ℕ → Z) × (ℕ → U) → ℝ := fun ω' ↦ δ (hmmObs φ ω' 0)
    have hG_meas : AEStronglyMeasurable G P_stat := (hδ_int 0).aestronglyMeasurable
    have hid : (fun ω : (ℕ → Z) × (ℕ → U) ↦ δ (hmmObs φ ω k)) = fun ω ↦ G (T₁^[k] ω) := by
      ext ω; dsimp only [G]
      rw [hprod_iter, Prod.map_apply, hmmObs_apply, hmmObs_apply]
      dsimp only; rw [shift_iterate_apply, shift_iterate_apply, zero_add]
    rw [hid]
    exact (integral_map (f := G) hmp.aemeasurable (by rw [hmp.map_eq]; exact hG_meas)).symm.trans
      (congrArg (integral · G) hmp.map_eq)
  have hδ_pair_int₁ : ∀ k : ℕ,
      Integrable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦ δ (hmmObs φ ω.1 k))
        (P_stat.prod P_stat) := fun k ↦ by
    have hm : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        δ (hmmObs φ ω.1 k)) :=
      (Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (measurable_hmmObs hφ k)).comp measurable_fst
    exact Integrable.of_bound hm.aestronglyMeasurable (maxGapCost δ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hcost.ins_pos _).le]; exact le_maxGapCost δ _)
  have hδ_pair_int₂ : ∀ k : ℕ,
      Integrable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦ δ (hmmObs φ ω.2 k))
        (P_stat.prod P_stat) := fun k ↦ by
    have hm : Measurable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
        δ (hmmObs φ ω.2 k)) :=
      (Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (measurable_hmmObs hφ k)).comp measurable_snd
    exact Integrable.of_bound hm.aestronglyMeasurable (maxGapCost δ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hcost.ins_pos _).le]; exact le_maxGapCost δ _)
  have hδ_pair₁ : ∀ i : Fin n,
      ∫ ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)), δ (hmmObs φ ω.1 i.1) ∂(P_stat.prod P_stat) =
      ∫ ω, δ (hmmObs φ ω 0) ∂P_stat := fun i ↦ by
    have hmap := integral_map (μ := P_stat.prod P_stat)
      (f := fun ω' : (ℕ → Z) × (ℕ → U) ↦ δ (hmmObs φ ω' i.1))
      measurable_fst.aemeasurable
      (by simp only [Measure.map_fst_prod, measure_univ, one_smul]
          exact (hδ_int i.1).aestronglyMeasurable)
    simp only [Measure.map_fst_prod, measure_univ, one_smul] at hmap
    exact hmap.symm.trans (hδ_shift i.1)
  have hδ_pair₂ : ∀ j : Fin n,
      ∫ ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)), δ (hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat) =
      ∫ ω, δ (hmmObs φ ω 0) ∂P_stat := fun j ↦ by
    have hmap := integral_map (μ := P_stat.prod P_stat)
      (f := fun ω' : (ℕ → Z) × (ℕ → U) ↦ δ (hmmObs φ ω' j.1))
      measurable_snd.aemeasurable
      (by simp only [Measure.map_snd_prod, measure_univ, one_smul]
          exact (hδ_int j.1).aestronglyMeasurable)
    simp only [Measure.map_snd_prod, measure_univ, one_smul] at hmap
    exact hmap.symm.trans (hδ_shift j.1)
  have hscore_int : Integrable (fun ω : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) ↦
      scoreOM cSub δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ ω.2 j.1)) (P_stat.prod P_stat) := by
    rw [hP_stat]
    simpa [sliceScoreOM_zero] using
      integrable_sliceScoreOM_stationary hR (ν_emit := ν_emit) hφ hcost 0 n 0 n
  have hsum_helper : ∀ (f : Fin n → ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ)
      (hf : ∀ i, Integrable (f i) (P_stat.prod P_stat)) (s : Finset (Fin n)),
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) (P_stat.prod P_stat) ∧
        (∫ ω, ∑ i ∈ s, f i ω ∂(P_stat.prod P_stat)) =
          ∑ i ∈ s, ∫ ω, f i ω ∂(P_stat.prod P_stat) := by
    intro f hf s; induction s using Finset.induction_on with
    | empty => refine ⟨by simp, by simp⟩
    | @insert x s hxs ih =>
      have h1 : (fun ω ↦ ∑ i ∈ insert x s, f i ω) = fun ω ↦ f x ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert hxs
      rw [h1]
      refine ⟨(hf x).add ih.1, ?_⟩
      rw [integral_add (hf x) ih.1, ih.2, Finset.sum_insert hxs]
  obtain ⟨hsum_int₁, hsum_eq₁⟩ := hsum_helper
    (fun i ω ↦ δ (hmmObs φ ω.1 i.1)) (fun i ↦ hδ_pair_int₁ i.1) Finset.univ
  obtain ⟨hsum_int₂, hsum_eq₂⟩ := hsum_helper
    (fun j ω ↦ δ (hmmObs φ ω.2 j.1)) (fun j ↦ hδ_pair_int₂ j.1) Finset.univ
  have hstat_om_id :
      (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) / n - gammaDiag =
      stationaryScoreLimit R ν_emit φ cSub δ -
        stationaryMeanScoreOM R ν_emit φ cSub δ n / (n : ℝ) := by
    let F₁ : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ :=
      fun ω ↦ (∑ i : Fin n, δ (hmmObs φ ω.1 i.1)) + (∑ j : Fin n, δ (hmmObs φ ω.2 j.1))
    let F₂ : ((ℕ → Z) × (ℕ → U)) × ((ℕ → Z) × (ℕ → U)) → ℝ :=
      fun ω ↦ scoreOM cSub δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
    have hpt :
        (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) =
        ∫ ω, (F₁ - F₂) ω ∂(P_stat.prod P_stat) :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        omDistVec_eq_sum_delta_sub_scoreOM hcost _ _)
    have hint_sub :
        (∫ ω, (F₁ - F₂) ω ∂(P_stat.prod P_stat)) =
          (∫ ω, F₁ ω ∂(P_stat.prod P_stat)) - (∫ ω, F₂ ω ∂(P_stat.prod P_stat)) :=
      integral_sub (hsum_int₁.add hsum_int₂) hscore_int
    rw [hpt, hint_sub]
    dsimp only [F₁, F₂]
    rw [integral_add hsum_int₁ hsum_int₂, hsum_eq₁, hsum_eq₂]
    simp_rw [hδ_pair₁, hδ_pair₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean_eq : ∫ ω, scoreOM cSub δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat) =
        stationaryMeanScoreOM R ν_emit φ cSub δ n := by
      rw [hP_stat, stationaryMeanScoreOM_def, dite_eq_left hR]
    rw [hmean_eq]
    dsimp only [gammaDiag]
    rw [← hP_stat]
    field_simp [hn_pos.ne']; ring
  have hbias :
      |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
          ∂((hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit).prod
            (hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit))) / n -
       (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) / n| ≤
        B₂ * Real.sqrt (Real.log n / n) := by
    rw [hP_stat]
    exact hbias_rate μ hμ μ hμ hn
  have hstat_bd := hscore_rate hn
  have hstat_abs :
      |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) / n - gammaDiag| ≤
        C_s * Real.sqrt (Real.log n / n) := by
    rw [hstat_om_id, abs_of_nonneg hstat_bd.1]; exact hstat_bd.2
  calc |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
          ∂((hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit).prod
            (hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit))) / n - gammaDiag|
      = |((∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
              (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
            ∂((hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit).prod
              (hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit))) / n -
           (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
              (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) / n) +
          ((∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
              (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_stat.prod P_stat)) / n - gammaDiag)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ B₂ * Real.sqrt (Real.log n / n) + C_s * Real.sqrt (Real.log n / n) :=
        add_le_add hbias hstat_abs
    _ = (C_s + B₂) * Real.sqrt (Real.log n / n) := by ring

end DiagonalOMRate

end Papers.arxiv_2609_21985
