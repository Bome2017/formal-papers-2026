/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Papers.arxiv_2609_19529.CounterProbabilityBound
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Minimax Lower Bound for Surprise Probability (Proposition `thm:minimax_risk`)

This module formalizes Step 4 (`eq:MC_KL`, `eq:Cn_MC`, `eq:MC_KL_intermediate`, and the Le Cam
two-point calculation) and `Proposition` `thm:minimax_risk` of Nakul, Muthukumar, and Pananjady
(`arXiv:2609.19529v1`, Section 4.1):

- `mc_klDiv_eq` (`eq:MC_KL`): exact KL divergence identity between length-`(m + 1)` prefix laws of
  the block Markov chains `L_q` and `L_p`.
- `expected_numBlocks_eq` and `expected_numBlocks_le` (`eq:Cn_MC`): exact expected block count
  `E[n_iid] = 1 + 2 * m / (ℓ + 1) ≤ 5 * (m + 1) / (2 * ℓ)` for `ℓ ≥ 2` and `2 * ℓ ≤ m + 1`.
- `klDiv_spikeUniformDist_le` and `klDiv_blockMarkovPrefix_le`: quadratic KL bound
  `KL(π_q ‖ π_p) ≤ 8 / 3 * δ^2` at `q = 1 / 2`, `p = 1 / 2 + δ` and total prefix-law KL bound
  `KL(L_q^n ‖ L_p^n) ≤ 5 / 6`.
- `StationaryFiniteErgodicMC` and `FiniteErgodicMCClass`: full class `P_MC(Tmix)` of all
  stationary finite-state ergodic Markov chains with `(1 / 4)`-TV mixing time at most `Tmix`,
  with state-space relabeling invariance `StationaryFiniteErgodicMC.relabel` / `toFiniteClass`.
- `minimaxRisk_blockMarkov_ge`, `minimaxRisk_ge`, `exists_finiteErgodicMCClass_risk_ge`,
  `exists_stationaryFiniteErgodicMC_risk_ge`, and `prop_minimax_risk` (`thm:minimax_risk`):
  full-class minimax MSE lower bound `≥ Tmix / (1024 * n)` for all `Tmix ≥ 2` and `n ≥ 2 * Tmix`.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2609_19529

/-! ### 1. Prefix-Law KL Factorization and Expected Block Count (`eq:MC_KL`, `eq:Cn_MC`) -/

section PrefixKLFactorization

private lemma measurableSet_validTrajType {k ℓ m : ℕ} (s : Set (ValidTrajType k ℓ m)) :
    MeasurableSet s := by
  let m0 : ∀ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
      MeasurableSpace (Fin (numBlocks L.1) → Fin (k + 1)) := fun _ ↦ MeasurableSpace.pi
  change @MeasurableSet _ (⨅ a, (m0 a).map (Sigma.mk a)) s
  rw [MeasurableSpace.measurableSet_iInf]
  intro a
  change MeasurableSet (Sigma.mk a ⁻¹' s)
  exact (Set.toFinite _).measurableSet

private lemma validTraj_decode_ae_id {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z₀ : ValidTrajType k ℓ m) :
    let μ := blockMarkovLaw k ℓ hk hℓ q hq0 hq1
    let P := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1)
    let g : (Fin (m + 1) → Fin (k + 1) × Fin ℓ) → ValidTrajType k ℓ m := fun w ↦
      if hw : IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w then
        (validTrajEquiv k ℓ m).symm ⟨w, hw⟩
      else z₀
    (P.map g).map decodeValidTraj = P := by
  intro μ P g
  let W := Fin (m + 1) → Fin (k + 1) × Fin ℓ
  have hf : Measurable (decodeValidTraj : ValidTrajType k ℓ m → W) :=
    fun _ _ ↦ measurableSet_validTrajType _
  have hg : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [Measure.map_map hf hg]
  have hS0 : P {w : W |
      ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)} = 0 := by
    let F := Finset.univ.filter fun w : W ↦
      ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)
    have hset : {w : W |
        ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)} =
        ⋃ w ∈ F, ({w} : Set W) := by
      ext w; simp [F]
    rw [hset, measure_biUnion_finset]
    · refine Finset.sum_eq_zero fun w hw ↦ ?_
      exact prefixLaw_blockMarkovLaw_eq_zero_of_not_valid hk hℓ hq0 hq1
        (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ hne; exact Set.disjoint_singleton.mpr hne
    · exact fun _ _ ↦ measurableSet_singleton _
  have hae : (fun w : W ↦ decodeValidTraj (g w)) =ᵐ[P] id := by
    refine ae_iff.mpr (measure_mono_null (fun w hw ↦ ?_) hS0)
    by_contra hnot
    have hvalid : IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w :=
      not_not.mp hnot
    have hgw : decodeValidTraj (g w) = w := by
      dsimp only [g]
      rw [dite_eq_left hvalid]
      exact decodeValidTraj_validTrajEquiv_symm k ℓ m ⟨w, hvalid⟩
    exact hw hgw
  exact (Measure.map_congr hae).trans Measure.map_id

private lemma prefixLaw_map_validTraj_singleton {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z₀ z : ValidTrajType k ℓ m) :
    let μ := blockMarkovLaw k ℓ hk hℓ q hq0 hq1
    let P := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1)
    let g : (Fin (m + 1) → Fin (k + 1) × Fin ℓ) → ValidTrajType k ℓ m := fun w ↦
      if hw : IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w then
        (validTrajEquiv k ℓ m).symm ⟨w, hw⟩
      else z₀
    (P.map g) {z} =
      ENNReal.ofReal (counterPathWeight ℓ m z.1.1 *
        ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k q (z.2 b)) := by
  intro μ P g
  let W := Fin (m + 1) → Fin (k + 1) × Fin ℓ
  have hg : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  let S : Set W := {w : W |
    ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)}
  have hS0 : P S = 0 := by
    let F := Finset.univ.filter fun w : W ↦
      ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w)
    have hset : S = ⋃ w ∈ F, ({w} : Set W) := by ext w; simp [S, F]
    rw [hset, measure_biUnion_finset]
    · exact Finset.sum_eq_zero fun w hw ↦
        prefixLaw_blockMarkovLaw_eq_zero_of_not_valid hk hℓ hq0 hq1 (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ hne; exact Set.disjoint_singleton.mpr hne
    · exact fun _ _ ↦ measurableSet_singleton _
  have hmem : decodeValidTraj z ∈ g ⁻¹' {z} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    dsimp only [g]
    have hv : IsValidCounterPath ℓ m (fun t ↦ (decodeValidTraj z t).2) ∧
        IsBlockConstLabels ℓ m k (decodeValidTraj z) := by
      rw [← validTrajEquiv_coe_apply k ℓ m z]
      exact (validTrajEquiv k ℓ m z).2
    rw [dite_eq_left hv]
    have heq : (⟨decodeValidTraj z, hv⟩ : ValidPrefixSet k ℓ m) = validTrajEquiv k ℓ m z :=
      Subtype.ext (validTrajEquiv_coe_apply k ℓ m z).symm
    rw [heq]
    exact (validTrajEquiv k ℓ m).symm_apply_apply z
  have hsub : g ⁻¹' {z} ⊆ insert (decodeValidTraj z) S := by
    intro w hw
    by_cases hvalid : IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w
    · left
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
      dsimp only [g] at hw
      rw [dite_eq_left hvalid] at hw
      have heq := congrArg (fun u ↦ (validTrajEquiv k ℓ m u).1) hw
      rw [(validTrajEquiv k ℓ m).apply_symm_apply ⟨w, hvalid⟩,
        validTrajEquiv_coe_apply k ℓ m z] at heq
      exact heq
    · exact Or.inr hvalid
  have hle : P (g ⁻¹' {z}) ≤ P {decodeValidTraj z} := by
    rw [Set.insert_eq] at hsub
    calc P (g ⁻¹' {z})
        ≤ P ({decodeValidTraj z} ∪ S) := measure_mono hsub
      _ ≤ P {decodeValidTraj z} + P S := measure_union_le _ _
      _ = P {decodeValidTraj z} := by rw [hS0, add_zero]
  have hge : P {decodeValidTraj z} ≤ P (g ⁻¹' {z}) :=
    measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [Measure.map_apply hg (measurableSet_validTrajType {z}), le_antisymm hle hge,
    prefixLaw_blockMarkovLaw_decodeValidTraj hk hℓ hq0 hq1 z]

/-- Equation `eq:MC_KL`: exact KL divergence between the length-`(m + 1)` prefix laws of the block
Markov chains parameterized by `q` and `p`, written as `E_L[n_iid(L)] * KL(π_q ‖ π_p)`. -/
theorem mc_klDiv_eq {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    klDiv (TauCeti.Probability.prefixLaw
        (blockMarkovLaw k ℓ hk hℓ q hq0.le hq1.le) (fun t ω ↦ ω t) (m + 1))
      (TauCeti.Probability.prefixLaw
        (blockMarkovLaw k ℓ hk hℓ p hp0.le hp1.le) (fun t ω ↦ ω t) (m + 1)) =
      ENNReal.ofReal
        ((∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
            counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ)) *
          (klDiv (isProbDist_spikeUniformDist hk hq0.le hq1.le).toPMF.toMeasure
            (isProbDist_spikeUniformDist hk hp0.le hp1.le).toPMF.toMeasure).toReal) := by
  classical
  let Lq := TauCeti.Probability.prefixLaw
    (blockMarkovLaw k ℓ hk hℓ q hq0.le hq1.le) (fun t ω ↦ ω t) (m + 1)
  let Lp := TauCeti.Probability.prefixLaw
    (blockMarkovLaw k ℓ hk hℓ p hp0.le hp1.le) (fun t ω ↦ ω t) (m + 1)
  let πq := (isProbDist_spikeUniformDist hk hq0.le hq1.le).toPMF.toMeasure
  let πp := (isProbDist_spikeUniformDist hk hp0.le hp1.le).toPMF.toMeasure
  have : MeasurableSingletonClass (ValidTrajType k ℓ m) :=
    ⟨fun _ ↦ measurableSet_validTrajType _⟩
  let W := Fin (m + 1) → Fin (k + 1) × Fin ℓ
  let L₀ : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L} :=
    ⟨fun _ ↦ ⟨0, hℓ⟩, (isValidCounterPath_iff _ _ _).mpr fun _ h ↦ absurd rfl h⟩
  let z₀ : ValidTrajType k ℓ m := ⟨L₀, fun _ ↦ ⟨0, Nat.succ_pos k⟩⟩
  let g : W → ValidTrajType k ℓ m := fun w ↦
    if hw : IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m k w then
      (validTrajEquiv k ℓ m).symm ⟨w, hw⟩
    else z₀
  have hf : Measurable (decodeValidTraj : ValidTrajType k ℓ m → W) :=
    fun _ _ ↦ measurableSet_validTrajType _
  have hg : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hprobLq : IsProbabilityMeasure Lq := by
    dsimp only [Lq]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  have hprobLp : IsProbabilityMeasure Lp := by
    dsimp only [Lp]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  have hprob_gq : IsProbabilityMeasure (Lq.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hprobLq
  have hprob_gp : IsProbabilityMeasure (Lp.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hprobLp
  have hkl_eq : klDiv Lq Lp = klDiv (Lq.map g) (Lp.map g) := by
    refine le_antisymm ?_ (klDiv_map_le Lq Lp hg)
    calc klDiv Lq Lp
        = klDiv ((Lq.map g).map decodeValidTraj) ((Lp.map g).map decodeValidTraj) := by
          rw [validTraj_decode_ae_id hk hℓ hq0.le hq1.le z₀,
            validTraj_decode_ae_id hk hℓ hp0.le hp1.le z₀]
      _ ≤ klDiv (Lq.map g) (Lp.map g) := klDiv_map_le (Lq.map g) (Lp.map g) hf
  have hsupp_gp : ∀ z : ValidTrajType k ℓ m, (Lp.map g) {z} ≠ 0 := fun z ↦ by
    rw [prefixLaw_map_validTraj_singleton hk hℓ hp0.le hp1.le z₀ z]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (counterPathWeight_pos hℓ z.1.2)
      (Finset.prod_pos fun b _ ↦ spikeUniformDist_pos hk hp0 hp1 (z.2 b)))).ne'
  have hsupp_πp : ∀ y : Fin (k + 1), πp {y} ≠ 0 := fun y ↦ by
    dsimp only [πp]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (spikeUniformDist_pos hk hp0 hp1 y)).ne'
  have hkl_π : klDiv πq πp = ENNReal.ofReal (∑ y : Fin (k + 1),
      spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y)) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hsupp_πp, probReal_univ, probReal_univ,
      add_sub_cancel_right]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hq_r : πq.real {y} = spikeUniformDist k q y := by
      dsimp only [πq]
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (spikeUniformDist_nonneg hq0.le hq1.le y)]
    have hp_r : πp.real {y} = spikeUniformDist k p y := by
      dsimp only [πp]
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (spikeUniformDist_nonneg hp0.le hp1.le y)]
    rw [hq_r, hp_r]
  have hkl_π_nonneg : 0 ≤ ∑ y : Fin (k + 1),
      spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y) := by
    have hlog_ge : ∀ x > 0, x * Real.log x ≥ x - 1 := fun x hx ↦ by
      have h : -Real.log x ≤ x⁻¹ - 1 := by
        simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      have h1' : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
      rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h1'
      linarith
    calc (0 : ℝ) = ∑ y : Fin (k + 1), (spikeUniformDist k q y - spikeUniformDist k p y) := by
          rw [Finset.sum_sub_distrib, spikeUniformDist_sum_eq_one hk q,
            spikeUniformDist_sum_eq_one hk p, sub_self]
      _ ≤ ∑ y : Fin (k + 1),
            spikeUniformDist k q y *
              Real.log (spikeUniformDist k q y / spikeUniformDist k p y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hp_pos := spikeUniformDist_pos hk hp0 hp1 y
          have hqp_pos : 0 < spikeUniformDist k q y / spikeUniformDist k p y :=
            div_pos (spikeUniformDist_pos hk hq0 hq1 y) hp_pos
          calc spikeUniformDist k q y - spikeUniformDist k p y
              = (spikeUniformDist k q y / spikeUniformDist k p y - 1) *
                  spikeUniformDist k p y := by field_simp [hp_pos.ne']
            _ ≤ (spikeUniformDist k q y / spikeUniformDist k p y *
                    Real.log (spikeUniformDist k q y / spikeUniformDist k p y)) *
                  spikeUniformDist k p y := mul_le_mul_of_nonneg_right (hlog_ge _ hqp_pos) hp_pos.le
            _ = spikeUniformDist k q y *
                  Real.log (spikeUniformDist k q y / spikeUniformDist k p y) := by
                field_simp [hp_pos.ne']
  have hkl_π_toReal : (klDiv πq πp).toReal = ∑ y : Fin (k + 1),
      spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y) := by
    rw [hkl_π, ENNReal.toReal_ofReal hkl_π_nonneg]
  change klDiv Lq Lp = ENNReal.ofReal
    ((∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
        counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ)) * (klDiv πq πp).toReal)
  rw [hkl_eq, TauCeti.klDiv_eq_ofReal_sum_log_singleton hsupp_gp, probReal_univ, probReal_univ,
    add_sub_cancel_right, hkl_π_toReal]
  congr 1
  have hgq_real : ∀ z : ValidTrajType k ℓ m,
      (Lq.map g).real {z} = counterPathWeight ℓ m z.1.1 *
        ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k q (z.2 b) := fun z ↦ by
    rw [measureReal_def, prefixLaw_map_validTraj_singleton hk hℓ hq0.le hq1.le z₀ z,
      ENNReal.toReal_ofReal (mul_nonneg (counterPathWeight_nonneg z.1.1)
        (Finset.prod_nonneg fun _ _ ↦ spikeUniformDist_nonneg hq0.le hq1.le _))]
  have hgp_real : ∀ z : ValidTrajType k ℓ m,
      (Lp.map g).real {z} = counterPathWeight ℓ m z.1.1 *
        ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k p (z.2 b) := fun z ↦ by
    rw [measureReal_def, prefixLaw_map_validTraj_singleton hk hℓ hp0.le hp1.le z₀ z,
      ENNReal.toReal_ofReal (mul_nonneg (counterPathWeight_nonneg z.1.1)
        (Finset.prod_nonneg fun _ _ ↦ spikeUniformDist_nonneg hp0.le hp1.le _))]
  have hterm_z : ∀ z : ValidTrajType k ℓ m,
      (Lq.map g).real {z} * Real.log ((Lq.map g).real {z} / (Lp.map g).real {z}) =
        counterPathWeight ℓ m z.1.1 *
          ((∏ b : Fin (numBlocks z.1.1), spikeUniformDist k q (z.2 b)) *
            ∑ b₀ : Fin (numBlocks z.1.1),
              Real.log
                (spikeUniformDist k q (z.2 b₀) / spikeUniformDist k p (z.2 b₀))) := fun z ↦ by
    rw [hgq_real z, hgp_real z]
    have hw_ne : counterPathWeight ℓ m z.1.1 ≠ 0 := (counterPathWeight_pos hℓ z.1.2).ne'
    have hdiv : (counterPathWeight ℓ m z.1.1 *
          ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k q (z.2 b)) /
        (counterPathWeight ℓ m z.1.1 *
          ∏ b : Fin (numBlocks z.1.1), spikeUniformDist k p (z.2 b)) =
        ∏ b : Fin (numBlocks z.1.1),
          (spikeUniformDist k q (z.2 b) / spikeUniformDist k p (z.2 b)) := by
      rw [mul_div_mul_left _ _ hw_ne, Finset.prod_div_distrib]
    rw [hdiv, Real.log_prod fun b _ ↦
      (div_pos (spikeUniformDist_pos hk hq0 hq1 (z.2 b))
        (spikeUniformDist_pos hk hp0 hp1 (z.2 b))).ne']
    ring
  simp_rw [hterm_z]
  rw [Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  dsimp only
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  let d := numBlocks L.1
  have hswap : (∑ Y : Fin d → Fin (k + 1),
        (∏ b : Fin d, spikeUniformDist k q (Y b)) *
          ∑ b₀ : Fin d, Real.log (spikeUniformDist k q (Y b₀) / spikeUniformDist k p (Y b₀))) =
      ∑ b₀ : Fin d, ∑ Y : Fin d → Fin (k + 1),
        (∏ b : Fin d, spikeUniformDist k q (Y b)) *
          Real.log (spikeUniformDist k q (Y b₀) / spikeUniformDist k p (Y b₀)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hconst_b : ∀ b₀ : Fin d,
      (∑ Y : Fin d → Fin (k + 1),
        (∏ b : Fin d, spikeUniformDist k q (Y b)) *
          Real.log (spikeUniformDist k q (Y b₀) / spikeUniformDist k p (Y b₀))) =
      ∑ y : Fin (k + 1),
        spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y) := by
    intro b₀
    let eFun : (Fin d → Fin (k + 1)) ≃ (Fin (k + 1) × ({b : Fin d // b ≠ b₀} → Fin (k + 1))) :=
      { toFun := fun Y ↦ (Y b₀, fun b ↦ Y b.1)
        invFun := fun pr b ↦ if h : b = b₀ then pr.1 else pr.2 ⟨b, h⟩
        left_inv := fun Y ↦ funext fun b ↦ by by_cases h : b = b₀ <;> simp [h]
        right_inv := fun pr ↦ Prod.ext (by simp) (funext fun b ↦ by simp [b.2]) }
    have hsplit_prod : ∀ Y : Fin d → Fin (k + 1),
        ∏ b : Fin d, spikeUniformDist k q (Y b) =
          spikeUniformDist k q (Y b₀) *
            ∏ b : {b : Fin d // b ≠ b₀}, spikeUniformDist k q (Y b.1) := fun Y ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ spikeUniformDist k q (Y b))
        (Finset.mem_univ b₀)]
      congr 1
      refine (Finset.prod_bij (fun (b : {b : Fin d // b ≠ b₀}) _ ↦ b.1)
        (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hrew : (∑ Y : Fin d → Fin (k + 1),
          (∏ b : Fin d, spikeUniformDist k q (Y b)) *
            Real.log (spikeUniformDist k q (Y b₀) / spikeUniformDist k p (Y b₀))) =
        ∑ pr : Fin (k + 1) × ({b : Fin d // b ≠ b₀} → Fin (k + 1)),
          (spikeUniformDist k q pr.1 *
              Real.log (spikeUniformDist k q pr.1 / spikeUniformDist k p pr.1)) *
            ∏ b : {b : Fin d // b ≠ b₀}, spikeUniformDist k q (pr.2 b) := by
      have hY_eq : ∀ Y : Fin d → Fin (k + 1), eFun Y = (Y b₀, fun b ↦ Y b.1) := fun _ ↦ rfl
      refine (Finset.sum_congr rfl fun Y _ ↦ ?_).trans (eFun.sum_comp fun pr ↦
        (spikeUniformDist k q pr.1 *
            Real.log (spikeUniformDist k q pr.1 / spikeUniformDist k p pr.1)) *
          ∏ b : {b : Fin d // b ≠ b₀}, spikeUniformDist k q (pr.2 b))
      rw [hsplit_prod Y, hY_eq Y]
      dsimp only
      ring
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, sum_prod_spikeUniformDist {b : Fin d // b ≠ b₀} hk q, mul_one]
  simp_rw [hconst_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private lemma kernel_pow_comp_invariant {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} {ν : Measure α} (hinv : κ.Invariant ν) :
    ∀ t : ℕ, (κ ^ t) ∘ₘ ν = ν := by
  intro t
  induction t with
  | zero => rw [pow_zero]; exact Measure.id_comp
  | succ t ih =>
    rw [pow_succ]
    change ((κ ^ t) ∘ₖ κ) ∘ₘ ν = ν
    rw [← Measure.comp_assoc, hinv.def, ih]

private lemma counterPathWeight_reset_prob {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin m) :
    ∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
        (if (L.1 s.castSucc).1 = 0 then counterPathWeight ℓ m L.1 else 0) =
      2 / ((ℓ + 1 : ℕ) : ℝ) := by
  let μ := blockMarkovLaw 1 ℓ le_rfl hℓ (1 / 2) (by norm_num) (by norm_num)
  let P := TauCeti.Probability.prefixLaw μ (fun t ω ↦ ω t) (m + 1)
  let A : Set (Fin (m + 1) → Fin 2 × Fin ℓ) := {w | (w s.castSucc).2.1 = 0}
  have hprobP : IsProbabilityMeasure P := by
    dsimp only [P]
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance
  have hzero : ∀ w : Fin (m + 1) → Fin 2 × Fin ℓ,
      w ∉ Set.range (Subtype.val ∘ validTrajEquiv 1 ℓ m) → P.real {w} = 0 := by
    intro w hw
    have hnv : ¬ (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m 1 w) := by
      intro h; exact hw ⟨(validTrajEquiv 1 ℓ m).symm ⟨w, h⟩, by simp⟩
    rw [measureReal_def, prefixLaw_blockMarkovLaw_eq_zero_of_not_valid le_rfl hℓ
      (by norm_num) (by norm_num) hnv, ENNReal.toReal_zero]
  have hLHS : P.real A =
      ∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
        if (L.1 s.castSucc).1 = 0 then counterPathWeight ℓ m L.1 else 0 := by
    rw [show A = {w | (w s.castSucc).2.1 = 0} from rfl, measureReal_finite_eq_sum_filter]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun w : Fin (m + 1) → Fin 2 × Fin ℓ ↦
        (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m 1 w) ∧
          (w s.castSucc).2.1 = 0))
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩)
      (fun w hw_all hw_not ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_all hw_not
        exact hzero w fun ⟨z, hz⟩ ↦ hw_not ⟨hz ▸ ((validTrajEquiv 1 ℓ m) z).2, hw_all⟩)]
    have hbij : ∑ w ∈ Finset.univ.filter (fun w : Fin (m + 1) → Fin 2 × Fin ℓ ↦
          (IsValidCounterPath ℓ m (fun t ↦ (w t).2) ∧ IsBlockConstLabels ℓ m 1 w) ∧
            (w s.castSucc).2.1 = 0), P.real {w} =
        ∑ z ∈ Finset.univ.filter (fun z : ValidTrajType 1 ℓ m ↦
            (z.1.1 s.castSucc).1 = 0),
          P.real {decodeValidTraj z} := by
      refine Finset.sum_bij (fun w hw ↦ (validTrajEquiv 1 ℓ m).symm
          ⟨w, (Finset.mem_filter.mp hw).2.1⟩) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hdec : decodeValidTraj ((validTrajEquiv 1 ℓ m).symm ⟨w, hw.1⟩) = w :=
          decodeValidTraj_validTrajEquiv_symm 1 ℓ m ⟨w, hw.1⟩
        have hcnt :
            (decodeValidTraj ((validTrajEquiv 1 ℓ m).symm ⟨w, hw.1⟩) s.castSucc).2.1 = 0 := by
          rw [hdec]; exact hw.2
        exact hcnt
      · intro w₁ hw₁ w₂ hw₂ heq
        have h := congrArg (fun z ↦ (validTrajEquiv 1 ℓ m z).1) heq
        simpa using h
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hz' : ((validTrajEquiv 1 ℓ m z).1 s.castSucc).2.1 = 0 := by
          rw [validTrajEquiv_coe_apply]; exact hz
        exact ⟨(validTrajEquiv 1 ℓ m z).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((validTrajEquiv 1 ℓ m) z).2, hz'⟩, (validTrajEquiv 1 ℓ m).symm_apply_apply z⟩
      · intro w hw
        have hdec : decodeValidTraj ((validTrajEquiv 1 ℓ m).symm
            ⟨w, (Finset.mem_filter.mp hw).2.1⟩) = w :=
          decodeValidTraj_validTrajEquiv_symm 1 ℓ m _
        rw [hdec]
    rw [hbij, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    by_cases h0 : (L.1 s.castSucc).1 = 0
    · rw [ite_eq_left h0]
      have hY : ∀ Y : Fin (numBlocks L.1) → Fin 2,
          P.real {decodeValidTraj ⟨L, Y⟩} =
            counterPathWeight ℓ m L.1 * ∏ b, spikeUniformDist 1 (1 / 2) (Y b) := fun Y ↦ by
        rw [measureReal_def, prefixLaw_blockMarkovLaw_decodeValidTraj le_rfl hℓ
          (by norm_num) (by norm_num) ⟨L, Y⟩, ENNReal.toReal_ofReal]
        exact mul_nonneg (counterPathWeight_nonneg L.1) (Finset.prod_nonneg fun _ _ ↦
          spikeUniformDist_nonneg (by norm_num) (by norm_num) _)
      simp_rw [ite_eq_left h0]
      rw [Finset.sum_congr rfl fun Y _ ↦ hY Y, ← Finset.mul_sum,
        sum_prod_spikeUniformDist (Fin (numBlocks L.1)) le_rfl (1 / 2), mul_one]
    · rw [ite_eq_right h0]
      simp [h0]
  have hRHS : P.real A = 2 / ((ℓ + 1 : ℕ) : ℝ) := by
    have hmap : P A = μ {ω | (ω s.1).2.1 = 0} := by
      dsimp only [P, A]
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
          (Set.toFinite _).measurableSet]
      rfl
    have hstat_s : μ.map (fun ω ↦ ω s.1) =
        (isProbDist_blockMarkovDist le_rfl hℓ (q := 1 / 2)
          (by norm_num) (by norm_num)).toPMF.toMeasure := by
      dsimp only [μ]
      rw [blockMarkovLaw_def, Measure.markovChainLaw_map_eval]
      exact kernel_pow_comp_invariant
        (blockMarkovKernel_invariant 1 ℓ le_rfl hℓ (1 / 2) (by norm_num) (by norm_num)) s.1
    have hpre : μ {ω | (ω s.1).2.1 = 0} = (μ.map (fun ω ↦ ω s.1)) {x | x.2.1 = 0} := by
      rw [Measure.map_apply (measurable_pi_apply s.1) (Set.toFinite _).measurableSet]
      rfl
    let ν := (isProbDist_blockMarkovDist le_rfl hℓ (q := 1 / 2)
      (by norm_num) (by norm_num)).toPMF.toMeasure
    rw [measureReal_def, hmap, hpre, hstat_s, ← measureReal_def, measureReal_finite_eq_sum_filter]
    have hν_real : ∀ x : Fin 2 × Fin ℓ, ν.real {x} = blockMarkovDist 1 ℓ (1 / 2) x := fun x ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (by
          rw [blockMarkovDist_def]
          exact mul_nonneg (spikeUniformDist_nonneg (by norm_num) (by norm_num) _)
            (blockCounterStationary_nonneg _ _))]
    rw [Finset.sum_congr rfl fun x _ ↦ hν_real x, Finset.sum_filter, Fintype.sum_prod_type]
    have hrow : ∀ y : Fin 2,
        ∑ r : Fin ℓ, (if r.1 = 0 then blockMarkovDist 1 ℓ (1 / 2) (y, r) else 0) =
          spikeUniformDist 1 (1 / 2) y * blockCounterStationary ℓ ⟨0, hℓ⟩ := fun y ↦ by
      rw [Finset.sum_eq_single ⟨0, hℓ⟩]
      · simp [blockMarkovDist_def]
      · intro r _ hr
        have hne : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hℓ⟩ : Fin ℓ)) h
    simp_rw [hrow, ← Finset.sum_mul, spikeUniformDist_sum_eq_one le_rfl (1 / 2), one_mul,
      blockCounterStationary_zero hℓ]
  exact hLHS.symm.trans hRHS

/-- Equation `eq:Cn_MC` (exact): expected block count intersecting a length-`(m + 1)` trajectory is
`1 + 2 * m / (ℓ + 1)`. -/
theorem expected_numBlocks_eq {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
        counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ) =
      1 + 2 * (m : ℝ) / ((ℓ + 1 : ℕ) : ℝ) := by
  have hnum : ∀ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
      counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ) =
        counterPathWeight ℓ m L.1 +
          ∑ s : Fin m, if (L.1 s.castSucc).1 = 0 then counterPathWeight ℓ m L.1 else 0 := fun L ↦ by
    rw [numBlocks_def, Finset.card_filter]
    push_cast
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun L _ ↦ hnum L, Finset.sum_add_distrib,
    sum_counterPathWeight_eq_one hℓ, Finset.sum_comm]
  simp_rw [counterPathWeight_reset_prob hℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Equation `eq:Cn_MC` (bound): for `ℓ ≥ 2` and `m + 1 ≥ 2 * ℓ`,
`E[n_iid] ≤ 5 * (m + 1) / (2 * ℓ)`. -/
theorem expected_numBlocks_le {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 * ℓ ≤ m + 1) :
    ∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
        counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ) ≤
      5 * ((m + 1 : ℕ) : ℝ) / (2 * (ℓ : ℝ)) := by
  rw [expected_numBlocks_eq (by omega)]
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  rw [add_comm, div_add' _ _ _ hℓ1_pos.ne', div_le_div_iff₀ hℓ1_pos (by positivity)]
  have hℓ_r : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm_r : 2 * (ℓ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm
  push_cast
  nlinarith

end PrefixKLFactorization

/-! ### 2. Spike-and-Uniform KL Bound and Step 4 Prefix-Law KL Bound (`≤ 5 / 6`) -/

section KLUpperBound

/-- Exact spike-and-uniform KL divergence bound at `q = 1 / 2`, `p = 1 / 2 + δ` (`0 < δ ≤ 1 / 4`):
`KL(π_q ‖ π_p) ≤ 8 / 3 * δ^2`. -/
lemma klDiv_spikeUniformDist_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    klDiv (isProbDist_spikeUniformDist hk (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).toPMF.toMeasure
        (isProbDist_spikeUniformDist hk (by linarith : (0 : ℝ) ≤ 1 / 2 + δ)
          (by linarith)).toPMF.toMeasure ≤
      ENNReal.ofReal (8 / 3 * δ ^ 2) := by
  let q : ℝ := 1 / 2
  let p : ℝ := 1 / 2 + δ
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  let πq := (isProbDist_spikeUniformDist hk hq0.le hq1.le).toPMF.toMeasure
  let πp := (isProbDist_spikeUniformDist hk hp0.le hp1.le).toPMF.toMeasure
  change klDiv πq πp ≤ ENNReal.ofReal (8 / 3 * δ ^ 2)
  have hsupp : ∀ y : Fin (k + 1), πp {y} ≠ 0 := fun y ↦ by
    dsimp only [πp]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (spikeUniformDist_pos hk hp0 hp1 y)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hsupp, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  have hreal_q : ∀ y, πq.real {y} = spikeUniformDist k q y := fun y ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (spikeUniformDist_nonneg hq0.le hq1.le y)]
  have hreal_p : ∀ y, πp.real {y} = spikeUniformDist k p y := fun y ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (spikeUniformDist_nonneg hp0.le hp1.le y)]
  simp_rw [hreal_q, hreal_p]
  let y0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
    (fun y ↦ spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y))
    (Finset.mem_univ y0)
  have hy0 :
      spikeUniformDist k q y0 * Real.log (spikeUniformDist k q y0 / spikeUniformDist k p y0) =
        (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2 + δ)) := by
    simp [y0, spikeUniformDist_def, q, p]
  have hrest : ∀ y ∈ (Finset.univ : Finset (Fin (k + 1))).erase y0,
      spikeUniformDist k q y * Real.log (spikeUniformDist k q y / spikeUniformDist k p y) =
        ((1 / 2 : ℝ) / (k : ℝ)) * Real.log ((1 / 2 : ℝ) / (1 / 2 - δ)) := fun y hy ↦ by
    have hy_ne : y.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hy (Fin.ext h)
    rw [spikeUniformDist_of_ne_zero hy_ne, spikeUniformDist_of_ne_zero hy_ne]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have heq_q : (1 - q) / (k : ℝ) = (1 / 2 : ℝ) / (k : ℝ) := by dsimp [q]; ring
    have heq_p : (1 - p) / (k : ℝ) = (1 / 2 - δ) / (k : ℝ) := by dsimp [p]; ring
    rw [heq_q, heq_p, div_div_div_cancel_right₀ hk_ne]
  have hcard : ((Finset.univ : Finset (Fin (k + 1))).erase y0).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, Fintype.card_fin]
    omega
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [← hsplit, hy0, Finset.sum_congr rfl hrest, Finset.sum_const, hcard, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ hk_ne]
  have hlog_sum :
      (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2 + δ)) +
          (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2 - δ)) =
        -(1 / 2 : ℝ) * Real.log (1 - 4 * δ ^ 2) := by
    have h1 : (1 / 2 : ℝ) / (1 / 2 + δ) = (1 + 2 * δ)⁻¹ := by
      have : (1 / 2 + δ) ≠ 0 := by linarith
      field_simp [this]
    have h2 : (1 / 2 : ℝ) / (1 / 2 - δ) = (1 - 2 * δ)⁻¹ := by
      have : (1 / 2 - δ) ≠ 0 := by linarith
      field_simp [this]
    have hp1_pos : (0 : ℝ) < 1 + 2 * δ := by linarith
    have hp2_pos : (0 : ℝ) < 1 - 2 * δ := by linarith
    rw [h1, h2, Real.log_inv, Real.log_inv]
    have hmul : (1 + 2 * δ) * (1 - 2 * δ) = 1 - 4 * δ ^ 2 := by ring
    rw [← hmul, Real.log_mul hp1_pos.ne' hp2_pos.ne']
    ring
  rw [hlog_sum]
  have hx_nonneg : 0 ≤ 4 * δ ^ 2 := by positivity
  have hx_le : 4 * δ ^ 2 ≤ 1 / 4 := by nlinarith
  have h1x_pos : 0 < 1 - 4 * δ ^ 2 := by linarith
  have hlog_bound := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  rw [Real.log_inv] at hlog_bound
  have hneg_log : -Real.log (1 - 4 * δ ^ 2) ≤ (4 * δ ^ 2) / (1 - 4 * δ ^ 2) := by
    have heq : (1 - 4 * δ ^ 2)⁻¹ - 1 = (4 * δ ^ 2) / (1 - 4 * δ ^ 2) := by
      field_simp [h1x_pos.ne']; ring
    linarith
  have hden_ge : (3 / 4 : ℝ) ≤ 1 - 4 * δ ^ 2 := by linarith
  have hfrac_le : (4 * δ ^ 2) / (1 - 4 * δ ^ 2) ≤ 16 / 3 * δ ^ 2 := by
    rw [div_le_iff₀ h1x_pos]
    nlinarith
  linarith

/-- Step 4 KL bound: for `ℓ ≥ 2`, `n ≥ 2 * ℓ`, `q = 1 / 2`, `δ = √(ℓ / (8 * n))`, `p = 1 / 2 + δ`,
the prefix laws `L_q^n` and `L_p^n` satisfy `klDiv L_q^n L_p^n ≤ ENNReal.ofReal (5 / 6)`. -/
theorem klDiv_blockMarkovPrefix_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 * ℓ ≤ n) :
    let k := 16 * n
    let δ := √((ℓ : ℝ) / (8 * (n : ℝ)))
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by
      have _hℓp : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity)
    have hδ4 : δ ≤ 1 / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have _hℓp : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn2 : (2 : ℝ) * ℓ ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hk : 1 ≤ k := by omega
    have hℓ1 : 1 ≤ ℓ := by omega
    klDiv (TauCeti.Probability.prefixLaw
        (blockMarkovLaw k ℓ hk hℓ1 (1 / 2) (by norm_num) (by norm_num)) (fun t ω ↦ ω t) n)
      (TauCeti.Probability.prefixLaw
        (blockMarkovLaw k ℓ hk hℓ1 (1 / 2 + δ) (by linarith [hδ0]) (by linarith [hδ4]))
        (fun t ω ↦ ω t) n) ≤
      ENNReal.ofReal (5 / 6) := by
  intro k δ hδ0 hδ4 hk hℓ1
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hp0 : 0 < 1 / 2 + δ := by linarith
  have hp1 : 1 / 2 + δ < 1 := by linarith
  rcases n with _ | m
  · exact absurd hn (by omega)
  have hkl_m := mc_klDiv_eq (k := k) (ℓ := ℓ) (m := m) hk hℓ1 hq0 hq1 hp0 hp1
  rw [hkl_m]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_le := expected_numBlocks_le hℓ hn
  have hkl_π := klDiv_spikeUniformDist_le hk hδ0 hδ4
  have hkl_toReal :
      (klDiv (isProbDist_spikeUniformDist hk hq0.le hq1.le).toPMF.toMeasure
        (isProbDist_spikeUniformDist hk hp0.le hp1.le).toPMF.toMeasure).toReal ≤
        8 / 3 * δ ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_π
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hδ_sq : δ ^ 2 = (ℓ : ℝ) / (8 * ((m + 1 : ℕ) : ℝ)) := by
    dsimp [δ]
    exact Real.sq_sqrt (by positivity)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < ℓ).ne'
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc (∑ L : {L : Fin (m + 1) → Fin ℓ // IsValidCounterPath ℓ m L},
          counterPathWeight ℓ m L.1 * (numBlocks L.1 : ℝ)) *
        (klDiv (isProbDist_spikeUniformDist hk hq0.le hq1.le).toPMF.toMeasure
          (isProbDist_spikeUniformDist hk hp0.le hp1.le).toPMF.toMeasure).toReal
      ≤ (5 * ((m + 1 : ℕ) : ℝ) / (2 * (ℓ : ℝ))) * (8 / 3 * δ ^ 2) := by
        refine mul_le_mul hexp_le hkl_toReal ENNReal.toReal_nonneg (by positivity)
    _ = (5 * ((m + 1 : ℕ) : ℝ) / (2 * (ℓ : ℝ))) *
          (8 / 3 * ((ℓ : ℝ) / (8 * ((m + 1 : ℕ) : ℝ)))) := by rw [hδ_sq]
    _ = 5 / 6 := by field_simp [hℓ_ne, hm_ne]; ring

end KLUpperBound

/-! ### 3. Class `P_MC(Tmix)` and Proposition `thm:minimax_risk` -/

section MinimaxLowerBound

/-- Stationary finite-state ergodic Markov chain `(P, π)` on state space `S` with `(1/4)`-TV
mixing time at most `Tmix`. This formalizes the class `\mathcal{P}_{\mathrm{MC}}(\Tmix)` in
`thm:minimax_risk`. -/
structure StationaryFiniteErgodicMC (S : Type*) [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Tmix : ℕ) where
  /-- Transition matrix `P : Matrix S S ℝ`. -/
  transMat : Matrix S S ℝ
  /-- Stationary probability distribution `π : S → ℝ`. -/
  statDist : S → ℝ
  /-- `transMat` is row-stochastic. -/
  isStochastic : IsStochasticMatrix transMat
  /-- `statDist` is a probability distribution. -/
  isProb : IsProbDist statDist
  /-- `statDist` is stationary for `transMat`. -/
  isStationary : IsStationaryMeasure transMat statDist
  /-- `transMat` is irreducible. -/
  isIrreducible : transMat.IsIrreducible
  /-- `transMat` is aperiodic. -/
  isAperiodic : transMat.IsAperiodic
  /-- Mixing time `mixingTime transMat statDist (1 / 4)` is at most `Tmix`. -/
  mixingTime_le : transMat.mixingTime statDist (1 / 4) ≤ Tmix

/-- Discrete measurable space on the parameter family `StationaryFiniteErgodicMC S Tmix` so
`mcPrefixKernel` is a Markov kernel. -/
instance instMeasurableSpace_stationaryFiniteErgodicMC (S : Type*) [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Tmix : ℕ) :
    MeasurableSpace (StationaryFiniteErgodicMC S Tmix) := ⊤

/-- Row-stochastic nonnegative matrix associated to `M : StationaryFiniteErgodicMC S Tmix`. -/
def StationaryFiniteErgodicMC.rowStoch {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : Matrix.rowStochastic ℝ≥0 S :=
  let P0 : Matrix S S ℝ≥0 := fun a b ↦ ⟨M.transMat a b, M.isStochastic.nonneg a b⟩
  ⟨P0, Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ zero_le, funext fun a ↦ by
    apply NNReal.coe_injective
    calc ((P0 *ᵥ 1) a : ℝ)
        = ∑ b : S, (P0 a b : ℝ) * 1 := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ b : S, M.transMat a b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_one]; rfl
      _ = 1 := M.isStochastic.row_sum a
      _ = ((1 : S → ℝ≥0) a : ℝ) := by simp⟩⟩

/-- Transition Markov kernel of `M : StationaryFiniteErgodicMC S Tmix`. -/
def StationaryFiniteErgodicMC.kernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : Kernel S S :=
  Matrix.rowStochastic.toKernel M.rowStoch

instance {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : IsMarkovKernel M.kernel := by
  dsimp only [StationaryFiniteErgodicMC.kernel]; infer_instance

/-- Stationary path law `Measure (ℕ → S)` of `M : StationaryFiniteErgodicMC S Tmix`. -/
def StationaryFiniteErgodicMC.law {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw M.isProb.toPMF.toMeasure M.kernel

instance {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : IsProbabilityMeasure M.law := by
  dsimp only [StationaryFiniteErgodicMC.law]; infer_instance

lemma StationaryFiniteErgodicMC.isStationaryProcess {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) :
    IsStationaryProcess (fun t (ω : ℕ → S) ↦ ω t) M.law := by
  refine (isStationaryProcess_markovChainLaw_iff _ _).mpr ?_
  rw [StationaryFiniteErgodicMC.kernel,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  funext s'
  apply NNReal.coe_injective
  have hq : ∀ s : S, ((M.isProb.toPMF s).toNNReal : ℝ) = M.statDist s := fun s ↦ by
    rw [IsProbDist.toPMF_apply, ENNReal.ofReal_eq_coe_nnreal (M.isProb.nonneg s),
      ENNReal.toNNReal_coe]
    rfl
  have hstat := congrFun ((isStationaryMeasure_iff _ _).mp M.isStationary) s'
  rw [Matrix.vecMul, dotProduct, NNReal.coe_sum]
  calc ∑ i : S, (((M.isProb.toPMF i).toNNReal * M.rowStoch.1 i s' : ℝ≥0) : ℝ)
      = ∑ i : S, M.statDist i * M.transMat i s' := Finset.sum_congr rfl fun i _ ↦ by
          rw [NNReal.coe_mul, hq i]; rfl
    _ = M.statDist s' := hstat
    _ = ((M.isProb.toPMF s').toNNReal : ℝ) := (hq s').symm

/-- Observed length-`n` prefix law of `M : StationaryFiniteErgodicMC S Tmix`. -/
def StationaryFiniteErgodicMC.prefixLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) : Measure (Fin n → S) :=
  TauCeti.Probability.prefixLaw M.law (fun t ω ↦ ω t) n

lemma StationaryFiniteErgodicMC.prefixLaw_def {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) :
    M.prefixLaw n = TauCeti.Probability.prefixLaw M.law (fun t ω ↦ ω t) n := by rfl

instance {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) :
    IsProbabilityMeasure (M.prefixLaw n) := by
  rw [StationaryFiniteErgodicMC.prefixLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).aemeasurable).mpr inferInstance

/-- True surprise probability `S_M = P(X_n ∉ {X_0, ..., X_{n-1}})` of `M`. -/
def StationaryFiniteErgodicMC.surpriseProb {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) : ℝ :=
  Papers.arxiv_2609_19529.surpriseProb M.law (fun t ω ↦ ω t) n

lemma StationaryFiniteErgodicMC.surpriseProb_def {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) :
    M.surpriseProb n =
      Papers.arxiv_2609_19529.surpriseProb M.law (fun t ω ↦ ω t) n := by rfl

lemma StationaryFiniteErgodicMC.surpriseProb_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) : 0 ≤ M.surpriseProb n := by
  rw [StationaryFiniteErgodicMC.surpriseProb_def, Papers.arxiv_2609_19529.surpriseProb_def]
  exact measureReal_nonneg

lemma StationaryFiniteErgodicMC.surpriseProb_le_one {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) : M.surpriseProb n ≤ 1 := by
  rw [StationaryFiniteErgodicMC.surpriseProb_def, Papers.arxiv_2609_19529.surpriseProb_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Data-generating Markov kernel mapping each chain `M ∈ P_MC(Tmix)` to its length-`n` prefix
law on `Fin n → S`. -/
def mcPrefixKernel (S : Type*) [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Tmix n : ℕ) :
    Kernel (StationaryFiniteErgodicMC S Tmix) (Fin n → S) where
  toFun M := M.prefixLaw n
  measurable' := fun _ _ ↦ trivial

@[simp]
lemma mcPrefixKernel_apply (S : Type*) [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Tmix n : ℕ)
    (M : StationaryFiniteErgodicMC S Tmix) :
    mcPrefixKernel S Tmix n M = M.prefixLaw n := by rfl

instance (S : Type*) [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Tmix n : ℕ) :
    IsMarkovKernel (mcPrefixKernel S Tmix n) :=
  ⟨fun M ↦ by rw [mcPrefixKernel_apply]; infer_instance⟩

/-- Package the block Markov chain at `(k = 16 * n, ℓ = Tmix, q)` as an element of
`StationaryFiniteErgodicMC (Fin (16 * n + 1) × Fin Tmix) Tmix`. -/
def blockMarkovChainMC {Tmix n : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ Tmix)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StationaryFiniteErgodicMC (Fin (16 * n + 1) × Fin Tmix) Tmix :=
  have hk : 1 ≤ 16 * n := by omega
  have hmc := lemma_block_mc hk hT hq0 hq1
  { transMat := blockMarkovMatrix (16 * n) Tmix q
    statDist := blockMarkovDist (16 * n) Tmix q
    isStochastic := hmc.1
    isProb := hmc.2.1
    isStationary := hmc.2.2.1
    isIrreducible := hmc.2.2.2.2.1
    isAperiodic := hmc.2.2.2.2.2.1
    mixingTime_le := hmc.2.2.2.2.2.2 }

private lemma markovChainLaw_congr {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂)
    {κ₁ κ₂ : Kernel α α} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (hκ : κ₁ = κ₂) :
    TauCeti.Probability.markovChainLaw μ₁ κ₁ =
      TauCeti.Probability.markovChainLaw μ₂ κ₂ := by
  subst hμ; subst hκ; rfl

lemma blockMarkovChainMC_law_eq {Tmix n : ℕ} (hn : 1 ≤ n) (hT : 2 ≤ Tmix)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (blockMarkovChainMC hn hT hq0 hq1).law =
      blockMarkovLaw (16 * n) Tmix (by omega) (by omega) q hq0.le hq1.le := by
  rw [StationaryFiniteErgodicMC.law, blockMarkovLaw_def]
  refine markovChainLaw_congr (by congr 1) ?_
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun x' ↦ ?_
  rw [StationaryFiniteErgodicMC.kernel, Matrix.rowStochastic.toKernel_apply_singleton,
    blockMarkovKernel_apply_singleton]
  have hnn :=
    (isStochasticMatrix_blockMarkovMatrix (by omega) (by omega) hq0.le hq1.le).nonneg x x'
  rw [ENNReal.ofReal_eq_coe_nnreal hnn]
  rfl

private lemma twoPoint_blockMarkov_sep_and_kl {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n) :
    let hn1 : 1 ≤ n := by omega
    let δ : ℝ := √((Tmix : ℝ) / (8 * (n : ℝ)))
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ4 : δ ≤ 1 / 4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have h2 : (2 : ℝ) * Tmix ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    let S := Fin (16 * n + 1) × Fin Tmix
    let Mq : StationaryFiniteErgodicMC S Tmix :=
      blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)
    let Mp : StationaryFiniteErgodicMC S Tmix :=
      blockMarkovChainMC hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)
    let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
    IsLossSeparated
        (fun (M : StationaryFiniteErgodicMC S Tmix) (y : ℝ) ↦
          ENNReal.ofReal ((y - M.surpriseProb n) ^ 2))
        (ENNReal.ofReal Lsep) Mq Mp ∧
      klDiv (mcPrefixKernel S Tmix n Mq) (mcPrefixKernel S Tmix n Mp) ≤ ENNReal.ofReal (5 / 6) := by
  intro hn1 δ hδ0 hδ4 S Mq Mp Lsep
  have hsep_real : (9 / 20 : ℝ) * δ ≤ Mq.surpriseProb n - Mp.surpriseProb n := by
    have hsep := mc_surprise_separation hT hn (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      (by linarith : (1 / 2 : ℝ) < 1 / 2 + δ) (by linarith : 1 / 2 + δ ≤ 3 / 4)
    dsimp only [Mq, Mp]
    rw [StationaryFiniteErgodicMC.surpriseProb_def, StationaryFiniteErgodicMC.surpriseProb_def,
      blockMarkovChainMC_law_eq hn1 hT (q := 1 / 2) (by norm_num) (by norm_num),
      blockMarkovChainMC_law_eq hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)]
    have hpq_mul : (9 / 20 : ℝ) * ((1 / 2 + δ) - 1 / 2) = (9 / 20 : ℝ) * δ := by ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [isLossSeparated_iff]
    intro y
    have htri : (9 / 20 : ℝ) * δ ≤ |y - Mq.surpriseProb n| + |y - Mp.surpriseProb n| := by
      have hsub : Mq.surpriseProb n - Mp.surpriseProb n =
          (y - Mp.surpriseProb n) - (y - Mq.surpriseProb n) := by ring
      calc (9 / 20 : ℝ) * δ
          ≤ Mq.surpriseProb n - Mp.surpriseProb n := hsep_real
        _ ≤ |Mq.surpriseProb n - Mp.surpriseProb n| := le_abs_self _
        _ = |(y - Mp.surpriseProb n) - (y - Mq.surpriseProb n)| := by rw [hsub]
        _ ≤ |y - Mp.surpriseProb n| + |y - Mq.surpriseProb n| := abs_sub _ _
        _ = |y - Mq.surpriseProb n| + |y - Mp.surpriseProb n| := add_comm _ _
    have hmax_abs : (9 / 20 : ℝ) * δ / 2 ≤ max |y - Mq.surpriseProb n| |y - Mp.surpriseProb n| :=
      by linarith [le_max_left |y - Mq.surpriseProb n| |y - Mp.surpriseProb n|,
        le_max_right |y - Mq.surpriseProb n| |y - Mp.surpriseProb n|]
    have hsq : Lsep ≤ max ((y - Mq.surpriseProb n) ^ 2) ((y - Mp.surpriseProb n) ^ 2) := by
      have hm := sq_le_sq' (by linarith) hmax_abs
      have hL_eq : Lsep = ((9 / 20 : ℝ) * δ / 2) ^ 2 := by dsimp [Lsep]; ring
      rw [← hL_eq] at hm
      rcases le_total |y - Mq.surpriseProb n| |y - Mp.surpriseProb n| with h | h
      · rw [max_eq_right h, sq_abs] at hm; exact hm.trans (le_max_right _ _)
      · rw [max_eq_left h, sq_abs] at hm; exact hm.trans (le_max_left _ _)
    rcases le_max_iff.mp hsq with h1 | h2
    · exact le_max_of_le_left (ENNReal.ofReal_le_ofReal h1)
    · exact le_max_of_le_right (ENNReal.ofReal_le_ofReal h2)
  · rw [mcPrefixKernel_apply, mcPrefixKernel_apply,
      StationaryFiniteErgodicMC.prefixLaw_def, StationaryFiniteErgodicMC.prefixLaw_def]
    dsimp only [Mq, Mp]
    rw [blockMarkovChainMC_law_eq hn1 hT (q := 1 / 2) (by norm_num) (by norm_num),
      blockMarkovChainMC_law_eq hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)]
    exact klDiv_blockMarkovPrefix_le hT hn

private lemma twoPoint_lsep_const_le {Tmix n : ℕ} (hn1 : 1 ≤ n) :
    (Tmix : ℝ) / (1024 * n) ≤
      (((9 / 20 : ℝ) * √((Tmix : ℝ) / (8 * (n : ℝ)))) ^ 2 / 4) / 2 *
        max (1 - √((5 / 6 : ℝ) / 2)) 0 := by
  let δ : ℝ := √((Tmix : ℝ) / (8 * (n : ℝ)))
  let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
  have hsqrt_le : √((5 / 6 : ℝ) / 2) ≤ 2 / 3 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hmax_ge : (1 / 3 : ℝ) ≤ max (1 - √((5 / 6 : ℝ) / 2)) 0 :=
    le_max_of_le_left (by linarith)
  have hδ_sq : δ ^ 2 = (Tmix : ℝ) / (8 * (n : ℝ)) := Real.sq_sqrt (by positivity)
  have hcalc : Lsep / 2 * (1 / 3 : ℝ) = (27 : ℝ) * (Tmix : ℝ) / (25600 * (n : ℝ)) := by
    dsimp [Lsep]
    rw [show (((9 / 20 : ℝ) * δ) ^ 2 / 4) / 2 * (1 / 3 : ℝ) = (27 / 3200 : ℝ) * δ ^ 2 by ring,
      hδ_sq]
    ring
  have hT_nonneg : (0 : ℝ) ≤ Tmix := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hfinal : (Tmix : ℝ) / (1024 * n) ≤ (27 : ℝ) * (Tmix : ℝ) / (25600 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (Tmix : ℝ) / (1024 * n)
      ≤ Lsep / 2 * (1 / 3 : ℝ) := by linarith
    _ ≤ Lsep / 2 * max (1 - √((5 / 6 : ℝ) / 2)) 0 :=
        mul_le_mul_of_nonneg_left hmax_ge (by positivity)

private lemma twoPoint_lsep_add_const_le {Tmix n : ℕ} (hn1 : 1 ≤ n) :
    2 * ((Tmix : ℝ) / (1024 * n)) ≤
      (((9 / 20 : ℝ) * √((Tmix : ℝ) / (8 * (n : ℝ)))) ^ 2 / 4) *
        max (1 - √((5 / 6 : ℝ) / 2)) 0 := by
  have h := twoPoint_lsep_const_le (Tmix := Tmix) hn1
  linarith

/-- Intermediate minimax risk lower bound on the fixed block-Markov product state space
`Fin (16 * n + 1) × Fin Tmix` over all randomized Markov-kernel estimators. -/
theorem minimaxRisk_blockMarkov_ge {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n) :
    ENNReal.ofReal ((Tmix : ℝ) / (1024 * n)) ≤
      ProbabilityTheory.minimaxRisk
        (fun (M : StationaryFiniteErgodicMC (Fin (16 * n + 1) × Fin Tmix) Tmix) (y : ℝ) ↦
          ENNReal.ofReal ((y - M.surpriseProb n) ^ 2))
        (mcPrefixKernel (Fin (16 * n + 1) × Fin Tmix) Tmix n) := by
  have hn1 : 1 ≤ n := by omega
  let δ : ℝ := √((Tmix : ℝ) / (8 * (n : ℝ)))
  let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
  obtain ⟨hsep, hkl⟩ := twoPoint_blockMarkov_sep_and_kl hT hn
  have hmeas : Measurable (fun y : ℝ ↦
      ENNReal.ofReal ((y - (blockMarkovChainMC hn1 hT
        (q := 1 / 2) (by norm_num) (by norm_num)).surpriseProb n) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2)
  have hcam := le_cam_minimaxRisk_lower_bound_of_klDiv_le
    (P := mcPrefixKernel (Fin (16 * n + 1) × Fin Tmix) Tmix n)
    (by positivity : 0 ≤ Lsep) hsep hmeas (by norm_num : (0 : ℝ) ≤ 5 / 6) hkl
  exact (ENNReal.ofReal_le_ofReal (twoPoint_lsep_const_le hn1)).trans hcam

private lemma prefixLaw_lintegral_sq_eq_ofReal_estimatorMSE {S : Type} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix n : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (est : (Fin n → S) → ℝ) (hest : Measurable est) :
    ∫⁻ x : Fin n → S, ENNReal.ofReal ((est x - M.surpriseProb n) ^ 2) ∂(M.prefixLaw n) =
      ENNReal.ofReal (estimatorMSE M.law
        (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (M.surpriseProb n)) := by
  have htr : trajPrefix (fun t (x : ℕ → S) ↦ x t) n = fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1 := by
    ext ω i; rw [trajPrefix_apply]
  have hpref : Measurable (fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [StationaryFiniteErgodicMC.prefixLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def,
    lintegral_map (f := fun x : Fin n → S ↦ ENNReal.ofReal ((est x - M.surpriseProb n) ^ 2))
      (ENNReal.measurable_ofReal.comp ((hest.sub measurable_const).pow_const 2)) hpref,
    htr, estimatorMSE_def]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hcomp :
      (fun ω : ℕ → S ↦ (est (fun i ↦ ω i.1) - M.surpriseProb n) ^ 2) =
        (fun x : Fin n → S ↦ (est x - M.surpriseProb n) ^ 2) ∘ fun ω i ↦ ω i.1 := rfl
  rw [hcomp]
  exact (integrable_map_measure
    ((hest.sub measurable_const).pow_const 2).aestronglyMeasurable
    hpref.aemeasurable).mp Integrable.of_finite

private lemma estimatorRisk_deterministic_eq_ofReal_estimatorMSE {S : Type} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix n : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (est : (Fin n → S) → ℝ) (hest : Measurable est) :
    estimatorRisk
        (fun (M' : StationaryFiniteErgodicMC S Tmix) (y : ℝ) ↦
          ENNReal.ofReal ((y - M'.surpriseProb n) ^ 2))
        (mcPrefixKernel S Tmix n) (Kernel.deterministic est hest) M =
      ENNReal.ofReal (estimatorMSE M.law
        (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (M.surpriseProb n)) := by
  rw [estimatorRisk_def, Kernel.comp_apply, mcPrefixKernel_apply,
    Measure.deterministic_comp_eq_map,
    lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal ((y - M.surpriseProb n) ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2)) hest]
  exact prefixLaw_lintegral_sq_eq_ofReal_estimatorMSE M est hest

/-- Fixed-alphabet block-Markov witness lemma: for every estimator `est` on
`Fin n → Fin (16 * n + 1) × Fin Tmix`, one of the two block-Markov chains has MSE at least
`Tmix / (1024 * n)`. -/
theorem exists_blockMarkov_risk_ge {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n)
    (est : (Fin n → Fin (16 * n + 1) × Fin Tmix) → ℝ) :
    ∃ M : StationaryFiniteErgodicMC (Fin (16 * n + 1) × Fin Tmix) Tmix,
      (Tmix : ℝ) / (1024 * n) ≤
        estimatorMSE M.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (M.surpriseProb n) := by
  let S := Fin (16 * n + 1) × Fin Tmix
  have hest : Measurable est := fun _ _ ↦ (Set.toFinite _).measurableSet
  let κ := Kernel.deterministic est hest
  have hn1 : 1 ≤ n := by omega
  let δ := √((Tmix : ℝ) / (8 * (n : ℝ)))
  let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) * Tmix ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let Mq := blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)
  let Mp := blockMarkovChainMC hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)
  obtain ⟨hsep2, hkl2⟩ := twoPoint_blockMarkov_sep_and_kl hT hn
  have hsum := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := mcPrefixKernel S Tmix n) (κ := κ)
    (by positivity : 0 ≤ Lsep) hsep2
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2))
    (by norm_num : (0 : ℝ) ≤ 5 / 6) hkl2
  have hconst := twoPoint_lsep_add_const_le (Tmix := Tmix) hn1
  have hsep_cond : ∀ M : StationaryFiniteErgodicMC S Tmix,
      ENNReal.ofReal (estimatorMSE M.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω))
          (M.surpriseProb n)) =
        estimatorRisk
          (fun (M' : StationaryFiniteErgodicMC S Tmix) (y : ℝ) ↦
            ENNReal.ofReal ((y - M'.surpriseProb n) ^ 2))
          (mcPrefixKernel S Tmix n) κ M := fun M ↦
    (estimatorRisk_deterministic_eq_ofReal_estimatorMSE M est hest).symm
  have hadd_real : 2 * ((Tmix : ℝ) / (1024 * n)) ≤
      estimatorMSE Mq.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (Mq.surpriseProb n) +
      estimatorMSE Mp.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (Mp.surpriseProb n) := by
    rw [← hsep_cond Mq, ← hsep_cond Mp, ← ENNReal.ofReal_add
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)] at hsum
    have hcomb := (ENNReal.ofReal_le_ofReal hconst).trans hsum
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _))).mp hcomb
  rcases le_or_gt
      (estimatorMSE Mq.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (Mq.surpriseProb n))
      (estimatorMSE Mp.law (fun ω ↦ est (trajPrefix (fun t x ↦ x t) n ω)) (Mp.surpriseProb n)) with
    hle | _
  · exact ⟨Mp, by linarith⟩
  · exact ⟨Mq, by linarith⟩

/-- Relabel a stationary finite-state ergodic Markov chain along a bijection `e : S ≃ S'`,
showing `StationaryFiniteErgodicMC` is invariant under arbitrary finite state-space relabeling. -/
def StationaryFiniteErgodicMC.relabel {S S' : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S'] [DecidableEq S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    {Tmix : ℕ} (M : StationaryFiniteErgodicMC S Tmix) (e : S ≃ S') :
    StationaryFiniteErgodicMC S' Tmix :=
  let P' : Matrix S' S' ℝ := fun a' b' ↦ M.transMat (e.symm a') (e.symm b')
  let π' : S' → ℝ := fun a' ↦ M.statDist (e.symm a')
  have hpow : ∀ (t : ℕ) (a' b' : S'),
      (P' ^ t) a' b' = (M.transMat ^ t) (e.symm a') (e.symm b') := by
    intro t
    induction t with
    | zero => intro a' b'; simp only [pow_zero, Matrix.one_apply, e.symm.apply_eq_iff_eq]
    | succ t ih =>
      intro a' b'
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]; simp_rw [ih]
      exact e.symm.sum_comp fun a ↦ (M.transMat ^ t) (e.symm a') a * M.transMat a (e.symm b')
  have hneS : Nonempty S := by
    by_contra h; rw [not_nonempty_iff] at h; have hs := M.isProb.sum_eq_one; simp at hs
  have hneS' : Nonempty S' := ⟨e hneS.some⟩
  have hmax : ∀ t : ℕ, P'.maxTvDist π' t = M.transMat.maxTvDist M.statDist t := fun t ↦ by
    rw [@Matrix.maxTvDist_eq_sup' S' _ _ hneS', @Matrix.maxTvDist_eq_sup' S _ _ hneS]
    have htv : ∀ x' : S',
        tvDistVec ((P' ^ t) x') π' = tvDistVec ((M.transMat ^ t) (e.symm x')) M.statDist :=
      fun x' ↦ by
        rw [tvDistVec_apply, tvDistVec_apply]; congr 1; simp_rw [hpow t x']
        exact e.symm.sum_comp fun b ↦ |(M.transMat ^ t) (e.symm x') b - M.statDist b|
    refine le_antisymm
      (Finset.sup'_le (@Finset.univ_nonempty S' _ hneS') _ fun x' _ ↦ ?_)
      (Finset.sup'_le (@Finset.univ_nonempty S _ hneS) _ fun x _ ↦ ?_)
    · rw [htv x']; exact Finset.le_sup' (fun x ↦ tvDistVec ((M.transMat ^ t) x) M.statDist)
        (Finset.mem_univ (e.symm x'))
    · rw [show tvDistVec ((M.transMat ^ t) x) M.statDist = tvDistVec ((P' ^ t) (e x)) π'
        from by rw [htv (e x), e.symm_apply_apply]]
      exact Finset.le_sup' (fun x' ↦ tvDistVec ((P' ^ t) x') π') (Finset.mem_univ (e x))
  { transMat := P'
    statDist := π'
    isStochastic := ⟨fun a' b' ↦ M.isStochastic.nonneg _ _, fun a' ↦
      (e.symm.sum_comp fun b ↦ M.transMat (e.symm a') b).trans (M.isStochastic.row_sum _)⟩
    isProb := ⟨fun a' ↦ M.isProb.nonneg _, (e.symm.sum_comp M.statDist).trans M.isProb.sum_eq_one⟩
    isStationary := (isStationaryMeasure_iff _ _).mpr <| funext fun b' ↦ by
      simp only [Matrix.vecMul, dotProduct]
      exact (e.symm.sum_comp fun a ↦ M.statDist a * M.transMat a (e.symm b')).trans
        (congrFun ((isStationaryMeasure_iff _ _).mp M.isStationary) (e.symm b'))
    isIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos (fun a' b' ↦ M.isStochastic.nonneg _ _)]
      intro a' b'
      obtain ⟨k, hk, hpos⟩ :=
        (Matrix.isIrreducible_iff_exists_pow_pos M.isStochastic.nonneg).mp M.isIrreducible
          (e.symm a') (e.symm b')
      exact ⟨k, hk, (hpow k a' b').symm ▸ hpos⟩
    isAperiodic := by
      rw [Matrix.isAperiodic_iff]; intro x'
      obtain ⟨N, hN⟩ := (Matrix.isAperiodic_iff _).mp M.isAperiodic (e.symm x')
      exact ⟨N, fun k hk ↦ (hpow k x' x').symm ▸ hN k hk⟩
    mixingTime_le := by rw [Matrix.mixingTime_def]; simp_rw [hmax]; exact M.mixingTime_le }

private lemma prefixLaw_succ_singleton_mc {U : Type*} [Fintype U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {Tmix : ℕ}
    (N : StationaryFiniteErgodicMC U Tmix) (m : ℕ) (u : Fin (m + 1) → U) :
    N.prefixLaw (m + 1) {u} = ENNReal.ofReal (N.statDist (u 0)) *
      ∏ i : Fin m, ENNReal.ofReal (N.transMat (u i.castSucc) (u i.succ)) := by
  rw [StationaryFiniteErgodicMC.prefixLaw_def, StationaryFiniteErgodicMC.law,
    Measure.markovChainLaw_prefixLaw_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), IsProbDist.toPMF_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [StationaryFiniteErgodicMC.kernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (N.isStochastic.nonneg _ _)]
  rfl

lemma StationaryFiniteErgodicMC.relabel_prefixLaw {S S' : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S'] [DecidableEq S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    {Tmix : ℕ} (M : StationaryFiniteErgodicMC S Tmix) (e : S ≃ S') (m : ℕ) :
    (M.relabel e).prefixLaw m = (M.prefixLaw m).map (fun x i ↦ e (x i)) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hφ : Measurable (fun (x : Fin m → S) (i : Fin m) ↦ e (x i)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hpre : (fun (x : Fin m → S) (i : Fin m) ↦ e (x i)) ⁻¹' {w} =
      {fun i ↦ e.symm (w i)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact forall_congr' fun i ↦ e.eq_symm_apply.symm
  rw [Measure.map_apply hφ (measurableSet_singleton w), hpre]
  cases m with
  | zero =>
    have hu1 : ({w} : Set (Fin 0 → S')) = Set.univ := by
      ext x; simp [Subsingleton.elim x w]
    have hu2 : ({fun i : Fin 0 ↦ e.symm (w i)} : Set (Fin 0 → S)) = Set.univ := by
      ext x; simp [Subsingleton.elim x (fun i ↦ e.symm (w i))]
    rw [hu1, hu2, measure_univ, measure_univ]
  | succ m =>
    rw [prefixLaw_succ_singleton_mc (M.relabel e) m w,
      prefixLaw_succ_singleton_mc M m (fun i ↦ e.symm (w i))]
    rfl

private lemma surpriseProb_eq_prefixLaw_real_mc {U : Type*} [Fintype U] [DecidableEq U]
    [MeasurableSpace U] [MeasurableSingletonClass U] {Tmix : ℕ}
    (N : StationaryFiniteErgodicMC U Tmix) (n : ℕ) :
    N.surpriseProb n = (N.prefixLaw (n + 1)).real
      {w : Fin (n + 1) → U | ∀ i : Fin n, w i.castSucc ≠ w (Fin.last n)} := by
  rw [StationaryFiniteErgodicMC.surpriseProb_def, Papers.arxiv_2609_19529.surpriseProb_def,
    StationaryFiniteErgodicMC.prefixLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      (Set.toFinite _).measurableSet]
  rfl

lemma StationaryFiniteErgodicMC.relabel_surpriseProb {S S' : Type*}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S'] [DecidableEq S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    {Tmix : ℕ} (M : StationaryFiniteErgodicMC S Tmix) (e : S ≃ S') (n : ℕ) :
    (M.relabel e).surpriseProb n = M.surpriseProb n := by
  rw [surpriseProb_eq_prefixLaw_real_mc (M.relabel e) n, surpriseProb_eq_prefixLaw_real_mc M n,
    StationaryFiniteErgodicMC.relabel_prefixLaw]
  have hφ : Measurable (fun (x : Fin (n + 1) → S) (i : Fin (n + 1)) ↦ e (x i)) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [measureReal_def, measureReal_def, Measure.map_apply hφ (Set.toFinite _).measurableSet]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ not_congr e.apply_eq_iff_eq

/-- Canonical cardinality-indexed parameterization of the full class `P_MC(Tmix)` of all
stationary finite-state ergodic Markov chains with `(1/4)`-TV mixing time at most `Tmix`. -/
abbrev FiniteErgodicMCClass (Tmix : ℕ) : Type :=
  Σ K : ℕ, StationaryFiniteErgodicMC (Fin (K + 1)) Tmix

/-- Canonical equivalence embedding any finite state space `S` of a chain in `P_MC(Tmix)` into
`Fin (Fintype.card S)`. -/
def StationaryFiniteErgodicMC.toFiniteEquiv {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : S ≃ Fin (Fintype.card S - 1 + 1) :=
  have hcard : 0 < Fintype.card S := by
    by_contra h
    have h0 : Fintype.card S = 0 := by omega
    have hemp : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
    have hs := M.isProb.sum_eq_one
    simp at hs
  (Fintype.equivFin S).trans (finCongr (by omega))

/-- Canonical embedding of any stationary finite-state ergodic Markov chain `M` (on an arbitrary
finite type `S : Type*`) into `FiniteErgodicMCClass Tmix`, preserving `surpriseProb`. -/
def StationaryFiniteErgodicMC.toFiniteClass {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) : FiniteErgodicMCClass Tmix :=
  ⟨Fintype.card S - 1, M.relabel M.toFiniteEquiv⟩

lemma StationaryFiniteErgodicMC.toFiniteClass_surpriseProb {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Tmix : ℕ}
    (M : StationaryFiniteErgodicMC S Tmix) (n : ℕ) :
    M.toFiniteClass.2.surpriseProb n = M.surpriseProb n :=
  M.relabel_surpriseProb M.toFiniteEquiv n

private lemma measurable_sigmaMk_fin (n K : ℕ) :
    Measurable (@Sigma.mk ℕ (fun K' ↦ Fin n → Fin (K' + 1)) K) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Data-generating Markov kernel for the full class `P_MC(Tmix)`, mapping `⟨K, M⟩` to its
length-`n` prefix law in the disjoint union `Σ K : ℕ, (Fin n → Fin (K + 1))`. -/
def mcClassPrefixKernel (Tmix n : ℕ) :
    Kernel (FiniteErgodicMCClass Tmix) (Σ K : ℕ, (Fin n → Fin (K + 1))) where
  toFun M := (M.2.prefixLaw n).map (@Sigma.mk ℕ (fun K' ↦ Fin n → Fin (K' + 1)) M.1)
  measurable' := fun _ _ ↦ by
    let m0 : ∀ K : ℕ, MeasurableSpace (StationaryFiniteErgodicMC (Fin (K + 1)) Tmix) :=
      fun _ ↦ ⊤
    change @MeasurableSet _ (⨅ K, (m0 K).map (Sigma.mk K)) _
    rw [MeasurableSpace.measurableSet_iInf]
    intro K
    change @MeasurableSet _ ⊤ _
    trivial

@[simp]
lemma mcClassPrefixKernel_apply (Tmix n : ℕ) (M : FiniteErgodicMCClass Tmix) :
    mcClassPrefixKernel Tmix n M =
      (M.2.prefixLaw n).map (@Sigma.mk ℕ (fun K' ↦ Fin n → Fin (K' + 1)) M.1) := by rfl

instance (Tmix n : ℕ) : IsMarkovKernel (mcClassPrefixKernel Tmix n) :=
  ⟨fun M ↦ (Measure.isProbabilityMeasure_map_iff (measurable_sigmaMk_fin n M.1).aemeasurable).mpr
    inferInstance⟩

private def blockMarkovProdEquiv (n Tmix : ℕ) (hT : 0 < Tmix) :
    Fin (16 * n + 1) × Fin Tmix ≃ Fin ((16 * n + 1) * Tmix - 1 + 1) :=
  finProdFinEquiv.trans
    (finCongr (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) hT)).symm)

private lemma twoPoint_finiteClass_sep_and_kl {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n) :
    let hn1 : 1 ≤ n := by omega
    let K₀ := (16 * n + 1) * Tmix - 1
    let e₀ := blockMarkovProdEquiv n Tmix (by omega)
    let δ : ℝ := √((Tmix : ℝ) / (8 * (n : ℝ)))
    let Mq₀ : FiniteErgodicMCClass Tmix :=
      ⟨K₀, (blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)).relabel e₀⟩
    let Mp₀ : FiniteErgodicMCClass Tmix :=
      ⟨K₀, (blockMarkovChainMC hn1 hT (q := 1 / 2 + δ)
        (by have : 0 < δ := Real.sqrt_pos.mpr (by positivity); linarith)
        (by
          have h2 : (2 : ℝ) * Tmix ≤ n := by exact_mod_cast hn
          have hδ4 : δ ≤ 1 / 4 := by
            rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
            rw [div_le_iff₀ (by positivity)]; nlinarith
          linarith)).relabel e₀⟩
    let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
    IsLossSeparated
        (fun (M : FiniteErgodicMCClass Tmix) (y : ℝ) ↦
          ENNReal.ofReal ((y - M.2.surpriseProb n) ^ 2))
        (ENNReal.ofReal Lsep) Mq₀ Mp₀ ∧
      klDiv (mcClassPrefixKernel Tmix n Mq₀) (mcClassPrefixKernel Tmix n Mp₀) ≤
        ENNReal.ofReal (5 / 6) := by
  intro hn1 K₀ e₀ δ Mq₀ Mp₀ Lsep
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) * Tmix ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨hsep, hkl⟩ := twoPoint_blockMarkov_sep_and_kl hT hn
  refine ⟨?_, ?_⟩
  · rw [isLossSeparated_iff] at hsep ⊢
    intro y
    have hq_eq : Mq₀.2.surpriseProb n =
        (blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)).surpriseProb n :=
      StationaryFiniteErgodicMC.relabel_surpriseProb _ e₀ n
    have hp_eq : Mp₀.2.surpriseProb n =
        (blockMarkovChainMC hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)).surpriseProb n :=
      StationaryFiniteErgodicMC.relabel_surpriseProb _ e₀ n
    simpa only [hq_eq, hp_eq] using hsep y
  · let φ : (Fin n → Fin (16 * n + 1) × Fin Tmix) → Σ K : ℕ, (Fin n → Fin (K + 1)) :=
      fun x ↦ ⟨K₀, fun i ↦ e₀ (x i)⟩
    have hφ : Measurable φ := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmk : Measurable (@Sigma.mk ℕ (fun K' ↦ Fin n → Fin (K' + 1)) K₀) :=
      measurable_sigmaMk_fin n K₀
    have hrel : Measurable (fun (x : Fin n → Fin (16 * n + 1) × Fin Tmix) (i : Fin n) ↦
        e₀ (x i)) := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hmap_q : mcClassPrefixKernel Tmix n Mq₀ =
        (mcPrefixKernel (Fin (16 * n + 1) × Fin Tmix) Tmix n
          (blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num))).map φ := by
      rw [mcClassPrefixKernel_apply, mcPrefixKernel_apply]
      dsimp only [Mq₀]
      rw [StationaryFiniteErgodicMC.relabel_prefixLaw, Measure.map_map hmk hrel]
      rfl
    have hmap_p : mcClassPrefixKernel Tmix n Mp₀ =
        (mcPrefixKernel (Fin (16 * n + 1) × Fin Tmix) Tmix n
          (blockMarkovChainMC hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith))).map φ := by
      rw [mcClassPrefixKernel_apply, mcPrefixKernel_apply]
      dsimp only [Mp₀]
      rw [StationaryFiniteErgodicMC.relabel_prefixLaw, Measure.map_map hmk hrel]
      rfl
    rw [hmap_q, hmap_p]
    exact (klDiv_map_le _ _ hφ).trans hkl

/-- Full-class minimax risk lower bound (`thm:minimax_risk`) in `ProbabilityTheory.minimaxRisk`
form over all randomized Markov-kernel estimators `κ : Kernel (Σ K, (Fin n → Fin (K + 1))) ℝ`
and the full class `P_MC(Tmix)` of stationary finite-state ergodic Markov chains with mixing
time at most `Tmix`. -/
theorem minimaxRisk_ge {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n) :
    ENNReal.ofReal ((Tmix : ℝ) / (1024 * n)) ≤
      ProbabilityTheory.minimaxRisk
        (fun (M : FiniteErgodicMCClass Tmix) (y : ℝ) ↦
          ENNReal.ofReal ((y - M.2.surpriseProb n) ^ 2))
        (mcClassPrefixKernel Tmix n) := by
  have hn1 : 1 ≤ n := by omega
  let δ : ℝ := √((Tmix : ℝ) / (8 * (n : ℝ)))
  let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
  obtain ⟨hsep, hkl⟩ := twoPoint_finiteClass_sep_and_kl hT hn
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((y -
      ((blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)).relabel
        (blockMarkovProdEquiv n Tmix (by omega))).surpriseProb n) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2)
  have hcam := le_cam_minimaxRisk_lower_bound_of_klDiv_le
    (P := mcClassPrefixKernel Tmix n) (by positivity : 0 ≤ Lsep) hsep hmeas
    (by norm_num : (0 : ℝ) ≤ 5 / 6) hkl
  exact (ENNReal.ofReal_le_ofReal (twoPoint_lsep_const_le hn1)).trans hcam

/-- Full-class witness form of Proposition `thm:minimax_risk`: for every finite-alphabet
estimator family `est : ∀ K : ℕ, (Fin n → Fin (K + 1)) → ℝ`, there exists a stationary
finite-state ergodic Markov chain `M ∈ P_MC(Tmix)` with MSE at least `Tmix / (1024 * n)`. -/
theorem exists_finiteErgodicMCClass_risk_ge {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n)
    (est : ∀ K : ℕ, (Fin n → Fin (K + 1)) → ℝ) :
    ∃ M : FiniteErgodicMCClass Tmix,
      (Tmix : ℝ) / (1024 * n) ≤
        estimatorMSE M.2.law (fun ω ↦ est M.1 (trajPrefix (fun t x ↦ x t) n ω))
          (M.2.surpriseProb n) := by
  let estFlat : (Σ K : ℕ, (Fin n → Fin (K + 1))) → ℝ := fun p ↦ est p.1 p.2
  have hest : Measurable estFlat := by
    intro s _
    let m0 : ∀ K : ℕ, MeasurableSpace (Fin n → Fin (K + 1)) := fun _ ↦ MeasurableSpace.pi
    change @MeasurableSet _ (⨅ K, (m0 K).map (Sigma.mk K)) (estFlat ⁻¹' s)
    rw [MeasurableSpace.measurableSet_iInf]
    intro K
    change MeasurableSet (Sigma.mk K ⁻¹' (estFlat ⁻¹' s))
    exact (Set.toFinite _).measurableSet
  let κ := Kernel.deterministic estFlat hest
  have hn1 : 1 ≤ n := by omega
  let δ := √((Tmix : ℝ) / (8 * (n : ℝ)))
  let Lsep : ℝ := ((9 / 20 : ℝ) * δ) ^ 2 / 4
  obtain ⟨hsep2, hkl2⟩ := twoPoint_finiteClass_sep_and_kl hT hn
  have hsum := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := mcClassPrefixKernel Tmix n) (κ := κ)
    (by positivity : 0 ≤ Lsep) hsep2
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2))
    (by norm_num : (0 : ℝ) ≤ 5 / 6) hkl2
  have hconst := twoPoint_lsep_add_const_le (Tmix := Tmix) hn1
  have hrisk_eq : ∀ M : FiniteErgodicMCClass Tmix,
      ENNReal.ofReal (estimatorMSE M.2.law
          (fun ω ↦ est M.1 (trajPrefix (fun t x ↦ x t) n ω)) (M.2.surpriseProb n)) =
        estimatorRisk
          (fun (M' : FiniteErgodicMCClass Tmix) (y : ℝ) ↦
            ENNReal.ofReal ((y - M'.2.surpriseProb n) ^ 2))
          (mcClassPrefixKernel Tmix n) κ M := fun M ↦ by
    have hmk := measurable_sigmaMk_fin n M.1
    have hestM : Measurable (est M.1) := fun _ _ ↦ (Set.toFinite _).measurableSet
    rw [estimatorRisk_def, Kernel.comp_apply, mcClassPrefixKernel_apply,
      Measure.deterministic_comp_eq_map, Measure.map_map hest hmk]
    change _ = ∫⁻ y, ENNReal.ofReal ((y - M.2.surpriseProb n) ^ 2)
        ∂((M.2.prefixLaw n).map (est M.1))
    rw [lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal ((y - M.2.surpriseProb n) ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const _).pow_const 2)) hestM]
    exact (prefixLaw_lintegral_sq_eq_ofReal_estimatorMSE M.2 (est M.1) hestM).symm
  let K₀ := (16 * n + 1) * Tmix - 1
  let e₀ := blockMarkovProdEquiv n Tmix (by omega)
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have h2 : (2 : ℝ) * Tmix ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]; nlinarith
  let Mq₀ : FiniteErgodicMCClass Tmix :=
    ⟨K₀, (blockMarkovChainMC hn1 hT (q := 1 / 2) (by norm_num) (by norm_num)).relabel e₀⟩
  let Mp₀ : FiniteErgodicMCClass Tmix :=
    ⟨K₀, (blockMarkovChainMC hn1 hT (q := 1 / 2 + δ) (by linarith) (by linarith)).relabel e₀⟩
  have hadd_real : 2 * ((Tmix : ℝ) / (1024 * n)) ≤
      estimatorMSE Mq₀.2.law (fun ω ↦ est Mq₀.1 (trajPrefix (fun t x ↦ x t) n ω))
        (Mq₀.2.surpriseProb n) +
      estimatorMSE Mp₀.2.law (fun ω ↦ est Mp₀.1 (trajPrefix (fun t x ↦ x t) n ω))
        (Mp₀.2.surpriseProb n) := by
    rw [← hrisk_eq Mq₀, ← hrisk_eq Mp₀, ← ENNReal.ofReal_add
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)] at hsum
    have hcomb := (ENNReal.ofReal_le_ofReal hconst).trans hsum
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      (by rw [estimatorMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _))).mp hcomb
  rcases le_or_gt
      (estimatorMSE Mq₀.2.law (fun ω ↦ est Mq₀.1 (trajPrefix (fun t x ↦ x t) n ω))
        (Mq₀.2.surpriseProb n))
      (estimatorMSE Mp₀.2.law (fun ω ↦ est Mp₀.1 (trajPrefix (fun t x ↦ x t) n ω))
        (Mp₀.2.surpriseProb n)) with
    hle | _
  · exact ⟨Mp₀, by linarith⟩
  · exact ⟨Mq₀, by linarith⟩

/-- Explicit finite-type-polymorphic witness form of Proposition `thm:minimax_risk`: for every
estimator `est` defined across all finite state spaces `S : Type`, there exists a finite state
space `S` and a stationary ergodic Markov chain `M ∈ P_MC(Tmix)` on `S` with MSE at least
`Tmix / (1024 * n)`. -/
theorem exists_stationaryFiniteErgodicMC_risk_ge {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n)
    (est : ∀ (S : Type) [Fintype S] [DecidableEq S]
      [MeasurableSpace S] [MeasurableSingletonClass S], (Fin n → S) → ℝ) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (M : StationaryFiniteErgodicMC S Tmix),
      (Tmix : ℝ) / (1024 * n) ≤
        estimatorMSE M.law (fun ω ↦ est S (trajPrefix (fun t x ↦ x t) n ω)) (M.surpriseProb n) :=
  let ⟨M₀, hM₀⟩ := exists_finiteErgodicMCClass_risk_ge hT hn fun K x ↦ est (Fin (K + 1)) x
  ⟨Fin (M₀.1 + 1), inferInstance, inferInstance, inferInstance, inferInstance, M₀.2, hM₀⟩

/-- Proposition `thm:minimax_risk` (`GeneralizedDraft.tex`, Section 4.1): over the full class
`\mathcal{P}_{\mathrm{MC}}(\Tmix; n+1)` of all stationary finite-state ergodic Markov chains
with mixing time at most `\Tmix` (represented canonically up to finite state relabeling by
`FiniteErgodicMCClass Tmix`), for every integer `\Tmix ≥ 2` and `n ≥ 2 * \Tmix`, the minimax
MSE for estimating the surprise probability satisfies
`inf_{est} sup_{M ∈ P_MC(Tmix)} MSE(est, S_M) ≥ Tmix / (1024 * n)`. -/
theorem prop_minimax_risk {Tmix n : ℕ} (hT : 2 ≤ Tmix) (hn : 2 * Tmix ≤ n) :
    ENNReal.ofReal ((Tmix : ℝ) / (1024 * n)) ≤
      ⨅ (est : ∀ K : ℕ, (Fin n → Fin (K + 1)) → ℝ),
        ⨆ (M : FiniteErgodicMCClass Tmix),
          ENNReal.ofReal (estimatorMSE M.2.law
            (fun ω ↦ est M.1 (trajPrefix (fun t x ↦ x t) n ω)) (M.2.surpriseProb n)) := by
  refine le_iInf fun est ↦ ?_
  obtain ⟨M₀, hM₀⟩ := exists_finiteErgodicMCClass_risk_ge hT hn est
  exact (ENNReal.ofReal_le_ofReal hM₀).trans
    (le_iSup (fun M : FiniteErgodicMCClass Tmix ↦
      ENNReal.ofReal (estimatorMSE M.2.law
        (fun ω ↦ est M.1 (trajPrefix (fun t x ↦ x t) n ω)) (M.2.surpriseProb n))) M₀)

end MinimaxLowerBound

end Papers.arxiv_2609_19529
