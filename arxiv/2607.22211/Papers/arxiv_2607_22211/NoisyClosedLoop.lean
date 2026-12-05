module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.EvaluationAndNoisy
public import Papers.arxiv_2607_22211.HeavyTailedEstimators
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Quantile

import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Noisy-Oracle Guarantees

Formalization of the closed-loop noisy-oracle theory in Section 7 (`\label{sec:noisy}`:
`\S 7.1`–`\S 7.2`, lines 2160–2410) of Konstantin Fackeldey and Christof Schütte, *Closed-Loop
Generative Selection: Convergence, Memory, and Noisy Oracles* (`arXiv:2607.22211`), proved under
standard Lean axioms.

## Main declarations

- **Sub-Gaussian price of noise and $\varepsilon$ double entry**: `replicatedEvalBound`,
  `priceOfNoiseFactor`, `price_of_noise_subgaussian`,
  `topLevelCertGap`, `topLevelCertGap_pos_iff`, `topLevelCertGap_discrete_and_optimal`,
  `topLevelCertGap_continuous_worstCase`.
- **Algorithm 3 (R-EM-SGS) cache, loop, and anytime guarantees**:
  `cacheEmpiricalMean`, `cacheLcbAt`, `cacheRecordQuery`, `cacheRecordQueries`,
  `cacheRecord_fin_eq_lcb`, `remsgsInitCache`, `remsgsInitCache_inv`, `remsgsIncumbent`,
  `remsgsCertifyLoop`, `remsgsCertifyLoop_stop_witness`, `remsgsRoundStep`,
  `remsgsAdaptiveStepPMF`, `remsgsRun`, `remsgs_anytime_false_stop_le`,
  `remsgs_anytime_false_stop_scaled_le`, `remsgs_multiRound_false_stop_le`,
  `remsgs_complete_at_cap`, `remsgsRun_false_stop_le`, `remsgsRun_complete_singleton_at_cap`.
- **Heavy-tailed price of noise, robust scale diagnostics, and quantile fitness**:
  `price_of_noise_finiteVariance_mom`, `price_of_noise_fractionalMoment`,
  `price_of_noise_signTest`, `iqr`, `mad`, `heavyTailRatio`,
  `iqr_map_affine_pos`, `mad_map_affine_pos`, `heavyTailRatio_map_affine_pos`,
  `iqr_gaussianReal`, `quantile_add_noise_eq`, `quantile_add_noise_le_iff`,
  `quantile_objective_conv_and_htb`.
-/

public section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

section NoisyClosedLoop

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

private lemma adaptivePathLaw_single_sojourn_le [DecidableEq X] (φ : X → ℝ) {ε α : ℝ}
    (hε : 0 ≤ ε) (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t P, HasUniformFloor α (Gseq t P))
    {k : Fin (numLevels φ)} (hk : k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε)) :
    ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)
        ∂(adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel) ≤
      1 / singleEscapeProb φ ε Gseq k := by
  rw [Finset.mem_Ico] at hk
  have hq_pos := singleEscapeProb_pos φ hε Gseq hpos hk.2
    (exists_population_at_level_of_le φ ε hk.1 hk.2.le)
  have hae_mono : ∀ᵐ ω ∂(adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel),
      Monotone (fun t ↦ levelNat φ ε (ω t)) :=
    (monotone_level_and_absorbing_adaptivePathLaw φ ε (Measure.dirac P₀) _ sel hsel).mono
      fun _ h ↦ h.1
  let μ := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel
  have hesc : ∀ t : ℕ, ∀ᵐ ω ∂μ, levelNat φ ε (ω t) = k.1 →
      singleEscapeProb φ ε Gseq k ≤
        (μ[({ω' : ℕ → Population X N | k.1 + 1 ≤ levelNat φ ε (ω' (t + 1))}).indicator
          (fun _ ↦ (1 : ℝ)) | Filtration.piLE t]) ω := fun t ↦
    adaptivePathLaw_condExp_succ_ge (Measure.dirac P₀) (fun t _ ↦ Gseq t) sel t
      {ω | levelNat φ ε (ω t) = k.1} {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}
      fun ω hω ↦ by
        have hq_le : batchEscapeProb (singleEscapeProb φ ε Gseq k) 1 ≤
            batchEscapeProb (pmfSetProb (Gseq t (ω t)) (escapeSet φ k)) 1 :=
          batchEscapeProb_mono (singleEscapeProb_le_pmfSetProb φ ε Gseq k t (Fin.ext hω))
            (pmfSetProb_le_one _ _) 1
        rw [batchEscapeProb_one] at hq_le
        exact (ENNReal.ofReal_le_ofReal hq_le).trans
          (stepPMF_toMeasure_level_ge_succ φ ε 1 sel (ω t) (hsel (ω t)) (Gseq t (ω t)) hk.2)
  exact (sojourn_domination μ Filtration.piLE φ ε (fun t ω ↦ ω t) Filtration.adapted_piLE k.1
    hae_mono hq_pos (singleEscapeProb_le_one φ ε Gseq k) hesc).2.2

/-- Levelwise replicated evaluation-cost functional
$N r_0 + \sum_{k \in s} r_k / q_k$. -/
noncomputable def replicatedEvalBound {ι : Type*} (N r₀ : ℕ) (s : Finset ι) (r : ι → ℕ)
    (q : ι → ℝ) : ℝ :=
  (N * r₀ : ℕ) + ∑ k ∈ s, (r k : ℝ) / q k

/-- Sub-Gaussian per-level replication factor $c_{\mathrm{rep}} \sigma^2 \Delta_k^{-2}
\ln(2 / \delta)$. -/
noncomputable def priceOfNoiseFactor (cRep σ Δ δ : ℝ) : ℝ :=
  cRep * σ ^ 2 / Δ ^ 2 * Real.log (2 / δ)

lemma priceOfNoiseFactor_def (cRep σ Δ δ : ℝ) :
    priceOfNoiseFactor cRep σ Δ δ = cRep * σ ^ 2 / Δ ^ 2 * Real.log (2 / δ) := (rfl)

omit [NeZero N] in
/-- Top-level certification margin $\Delta_{K-1}(x) = \varphi(x) - (\varphi^* - \varepsilon)$
for a candidate molecule $x \in X$ (`\label{rem:eps}`, line 2230). -/
noncomputable def topLevelCertGap (φ : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  φ x - (optimalFitness φ - ε)

omit [NeZero N] in
lemma topLevelCertGap_def (φ : X → ℝ) (ε : ℝ) (x : X) :
    topLevelCertGap φ ε x = φ x - (optimalFitness φ - ε) := (rfl)

/-- Price of noise: combines (1) sequential escape sojourn bounds on
`adaptivePathLaw` (`sojourn_domination`), (2) `replicatedEvalBound` inflated level-by-level by
`priceOfNoiseFactor`, (3) joint high-probability soundness across `B` LCB threshold checks and `C`
LCB-vs-UCB pairwise comparisons via `prop_rep_lcb_certify` and `prop_rep_lcb_gt_ucb_sound`, and
(4) completeness for certifying a true target candidate (`8 ≤ cRep`). -/
theorem price_of_noise_subgaussian [DecidableEq X] (φ : X → ℝ) {ε α cRep σ δ : ℝ}
    {σSq : ℝ≥0} (hε : 0 ≤ ε) (hc : 0 < cRep) (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) (r₀ B C : ℕ) (hBC : 0 < B + C)
    (Δ : Fin (numLevels φ) → ℝ)
    (hΔ : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 0 < Δ k) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    let δ' : ℝ := δ / ((B : ℝ) + (C : ℝ))
    let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
    let r : Fin (numLevels φ) → ℕ := fun k ↦ Nat.ceil (priceOfNoiseFactor cRep σ (Δ k) δ')
    let μ_sel := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel
    (∀ k ∈ s, 1 ≤ r k ∧ priceOfNoiseFactor cRep σ (Δ k) δ' ≤ (r k : ℝ)) ∧
    ((N * r₀ : ℕ) + ∑ k ∈ s, (r k : ℝ) *
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ_sel ≤
      replicatedEvalBound N r₀ s r q) ∧
    ((N * r₀ : ℕ) + ∑ k ∈ s, priceOfNoiseFactor cRep σ (Δ k) δ' / q k ≤
        replicatedEvalBound N r₀ s r q ∧
      replicatedEvalBound N r₀ s r q ≤
        (N * r₀ : ℕ) + (∑ k ∈ s, priceOfNoiseFactor cRep σ (Δ k) δ' / q k) + ∑ k ∈ s, 1 / q k) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        {rB : Fin B → ℕ}, (∀ j, 1 ≤ rB j) →
        ∀ (xT : Fin B → X) (YT : ∀ j : Fin B, Fin (rB j) → Ω → ℝ),
        (∀ j, iIndepFun (YT j) P) →
        (∀ j i, HasSubgaussianMGF (fun ω ↦ YT j i ω - φ (xT j)) σSq P) →
        ∀ {rC : Fin C → ℕ}, (∀ j, 1 ≤ rC j) →
        ∀ (uC vC : Fin C → X) (UC VC : ∀ j : Fin C, Fin (rC j) → Ω → ℝ),
        (∀ j, iIndepFun (UC j) P) → (∀ j, iIndepFun (VC j) P) →
        (∀ j i, HasSubgaussianMGF (fun ω ↦ UC j i ω - φ (uC j)) σSq P) →
        (∀ j i, HasSubgaussianMGF (fun ω ↦ VC j i ω - φ (vC j)) σSq P) →
      P.real
        ((⋃ j : Fin B, {ω | xT j ∉ targetSet φ ε ∧
            optimalFitness φ - ε ≤ lcb σ δ' (fun i ↦ YT j i ω)}) ∪
          (⋃ j : Fin C, {ω | φ (uC j) ≤ φ (vC j) ∧
            ucb σ δ' (fun i ↦ VC j i ω) < lcb σ δ' (fun i ↦ UC j i ω)})) ≤ δ) ∧
    (8 ≤ cRep → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        {k : Fin (numLevels φ)}, k ∈ s → ∀ (xGood : X),
        Δ k ≤ topLevelCertGap φ ε xGood →
        ∀ {Y : Fin (r k) → Ω → ℝ}, iIndepFun Y P →
        (∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - φ xGood) σSq P) →
      P.real {ω | lcb σ δ' (fun i ↦ Y i ω) < optimalFitness φ - ε} ≤ δ' / 2) := by
  dsimp only
  let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
  let δ' : ℝ := δ / ((B : ℝ) + (C : ℝ))
  let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
  let r : Fin (numLevels φ) → ℕ := fun k ↦ Nat.ceil (priceOfNoiseFactor cRep σ (Δ k) δ')
  have hBC_ge : (1 : ℝ) ≤ (B : ℝ) + (C : ℝ) := by exact_mod_cast hBC
  have hδ'0 : 0 < δ' := div_pos hδ₀ (by linarith)
  have hδ'1 : δ' ≤ 1 := (div_le_self hδ₀.le hBC_ge).trans hδ₁
  have hlog_pos : 0 < Real.log (2 / δ') := Real.log_pos (by rw [lt_div_iff₀ hδ'0]; linarith)
  have hr_bnds : ∀ k ∈ s, 1 ≤ r k ∧ priceOfNoiseFactor cRep σ (Δ k) δ' ≤ (r k : ℝ) := fun k hk ↦ by
    have hf_pos : 0 < priceOfNoiseFactor cRep σ (Δ k) δ' := by
      dsimp [priceOfNoiseFactor]; have := hΔ k hk; positivity
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hf_pos).ne', Nat.le_ceil _⟩
  have hq_pos : ∀ k ∈ s, 0 < q k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    exact singleEscapeProb_pos φ hε Gseq hpos hk.2
      (exists_population_at_level_of_le φ ε hk.1 hk.2.le)
  refine ⟨hr_bnds, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [replicatedEvalBound]
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    have hsoj := adaptivePathLaw_single_sojourn_le φ hε P₀ Gseq sel hsel hpos hk
    exact (mul_le_mul_of_nonneg_left hsoj (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _)
  · rw [replicatedEvalBound]
    exact add_le_add_right (Finset.sum_le_sum fun k hk ↦
      div_le_div_of_nonneg_right (hr_bnds k hk).2 (hq_pos k hk).le) _
  · rw [replicatedEvalBound, add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    have hf_nn : 0 ≤ priceOfNoiseFactor cRep σ (Δ k) δ' := by
      dsimp [priceOfNoiseFactor]; have := hΔ k hk; positivity
    calc (r k : ℝ) / q k ≤ (priceOfNoiseFactor cRep σ (Δ k) δ' + 1) / q k :=
          div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hf_nn).le (hq_pos k hk).le
      _ = priceOfNoiseFactor cRep σ (Δ k) δ' / q k + 1 / q k := add_div _ _ _
  · intro Ω _ P rB hrB xT YT hIndepT hSubT rC hrC uC vC UC VC hIndepU hIndepV hSubU hSubV
    have hPT : ∀ j : Fin B, P.real {ω | xT j ∉ targetSet φ ε ∧
        optimalFitness φ - ε ≤ lcb σ δ' (fun i ↦ YT j i ω)} ≤ δ' / 2 := fun j ↦ by
      by_cases hx : xT j ∈ targetSet φ ε
      · have hemp : {ω | xT j ∉ targetSet φ ε ∧
            optimalFitness φ - ε ≤ lcb σ δ' (fun i ↦ YT j i ω)} = ∅ := by ext ω; simp [hx]
        rw [hemp, measureReal_empty]; positivity
      · have hle : φ (xT j) ≤ optimalFitness φ - ε := by
          rw [mem_targetSet_iff, not_le] at hx; exact hx.le
        have hProb := (hIndepT j).isProbabilityMeasure
        have hsub : {ω | xT j ∉ targetSet φ ε ∧
            optimalFitness φ - ε ≤ lcb σ δ' (fun i ↦ YT j i ω)} ⊆
            {ω | optimalFitness φ - ε ≤ lcb σ δ' (fun i ↦ YT j i ω)} := fun _ hω ↦ hω.2
        exact (measureReal_mono hsub).trans
          ((prop_rep_lcb_certify (hrB j) hσ hσSq one_pos hδ'0 hδ'1 (hIndepT j) (hSubT j)).1 hle)
    have hPC : ∀ j : Fin C, P.real {ω | φ (uC j) ≤ φ (vC j) ∧
        ucb σ δ' (fun i ↦ VC j i ω) < lcb σ δ' (fun i ↦ UC j i ω)} ≤ δ' := fun j ↦ by
      by_cases huv : φ (uC j) ≤ φ (vC j)
      · have hProb := (hIndepU j).isProbabilityMeasure
        have hsub : {ω | φ (uC j) ≤ φ (vC j) ∧
            ucb σ δ' (fun i ↦ VC j i ω) < lcb σ δ' (fun i ↦ UC j i ω)} ⊆
            {ω | ucb σ δ' (fun i ↦ VC j i ω) < lcb σ δ' (fun i ↦ UC j i ω)} := fun _ hω ↦ hω.2
        exact (measureReal_mono hsub).trans
          (prop_rep_lcb_gt_ucb_sound (hrC j) hσ hσSq hδ'0 hδ'1 huv (hIndepU j) (hIndepV j)
            (hSubU j) (hSubV j))
      · have hemp : {ω | φ (uC j) ≤ φ (vC j) ∧
            ucb σ δ' (fun i ↦ VC j i ω) < lcb σ δ' (fun i ↦ UC j i ω)} = ∅ := by ext ω; simp [huv]
        rw [hemp, measureReal_empty]; positivity
    have hProb : IsProbabilityMeasure P := by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · have hC : 0 < C := by omega
        exact (hIndepU ⟨0, hC⟩).isProbabilityMeasure
      · exact (hIndepT ⟨0, hB⟩).isProbabilityMeasure
    calc P.real ((⋃ j : Fin B, _) ∪ (⋃ j : Fin C, _))
        ≤ P.real (⋃ j : Fin B, _) + P.real (⋃ j : Fin C, _) := measureReal_union_le _ _
      _ ≤ (∑ j : Fin B, P.real _) + ∑ j : Fin C, P.real _ :=
          add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
      _ ≤ (∑ _j : Fin B, δ' / 2) + ∑ _j : Fin C, δ' :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hPT j) (Finset.sum_le_sum fun j _ ↦ hPC j)
      _ ≤ (B : ℝ) * δ' + (C : ℝ) * δ' := by simp; nlinarith
      _ = δ := by dsimp [δ']; field_simp [(by linarith : (B : ℝ) + (C : ℝ) ≠ 0)]
  · intro hc8 Ω _ P k hk xGood hgap Y hIndep hSub
    have hProb := hIndep.isProbabilityMeasure
    have hr1 : 1 ≤ r k := (hr_bnds k hk).1
    have hΔk : 0 < Δ k := hΔ k hk
    have hgap_pos : 0 < topLevelCertGap φ ε xGood := hΔk.trans_le hgap
    have hopt : (optimalFitness φ - ε) + topLevelCertGap φ ε xGood ≤ φ xGood := by
      rw [topLevelCertGap]; linarith
    have hcap : 8 * σ ^ 2 / (topLevelCertGap φ ε xGood) ^ 2 * Real.log (2 / δ') ≤ r k := by
      have hdiv : 8 * σ ^ 2 / (topLevelCertGap φ ε xGood) ^ 2 * Real.log (2 / δ') ≤
          priceOfNoiseFactor cRep σ (Δ k) δ' := by
        rw [priceOfNoiseFactor_def]
        refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc8 (sq_nonneg σ))
          (sq_pos_of_pos hΔk) (pow_le_pow_left₀ hΔk.le hgap 2)
      exact hdiv.trans (hr_bnds k hk).2
    exact (prop_rep_lcb_certify hr1 hσ hσSq hgap_pos hδ'0 hδ'1 hIndep hSub).2 hopt hcap

omit [NeZero N] in
/-- A molecule has positive top-level certification gap iff $\varphi(x) > \varphi^* - \varepsilon$,
and non-negative gap iff $x \in \mathcal{N}_\varepsilon$. -/
theorem topLevelCertGap_pos_iff (φ : X → ℝ) (ε : ℝ) (x : X) :
    (0 ≤ topLevelCertGap φ ε x ↔ x ∈ targetSet φ ε) ∧
      (0 < topLevelCertGap φ ε x ↔ optimalFitness φ - ε < φ x) := by
  rw [topLevelCertGap_def, mem_targetSet_iff, sub_nonneg, sub_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [NeZero N] in
/-- Discrete and optimal top-level certification margin (`\label{rem:eps}`, ll. 2230–2236):
under `0 < ε`, `0 < cRep`, `0 < σ`, `0 < δ ≤ 1`, (1) an optimal molecule $x^*$ gives
`topLevelCertGap φ ε xStar = ε`, (2) its replication factor equals
`cRep * σ ^ 2 / ε ^ 2 * Real.log (2 / δ) > 0`, and (3) whenever a candidate $x$ clears any
positive discrete lattice floor `0 < gap ≤ topLevelCertGap φ ε x`, its replication cost is bounded
independently of `ε` by `priceOfNoiseFactor cRep σ gap δ`. -/
theorem topLevelCertGap_discrete_and_optimal (φ : X → ℝ) {ε cRep σ δ : ℝ} (hε : 0 < ε)
    (hc : 0 < cRep) (hσ : 0 < σ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {xStar : X}
    (hxStar : φ xStar = optimalFitness φ) :
    topLevelCertGap φ ε xStar = ε ∧
    0 < priceOfNoiseFactor cRep σ (topLevelCertGap φ ε xStar) δ ∧
    priceOfNoiseFactor cRep σ (topLevelCertGap φ ε xStar) δ =
      cRep * σ ^ 2 / ε ^ 2 * Real.log (2 / δ) ∧
    ∀ (x : X) {gap : ℝ}, 0 < gap → gap ≤ topLevelCertGap φ ε x →
      priceOfNoiseFactor cRep σ (topLevelCertGap φ ε x) δ ≤ priceOfNoiseFactor cRep σ gap δ := by
  have heq : topLevelCertGap φ ε xStar = ε := by rw [topLevelCertGap_def, hxStar]; ring
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  rw [heq]
  refine ⟨rfl, ?_, priceOfNoiseFactor_def cRep σ ε δ, fun x gap hgap hx ↦ ?_⟩
  · rw [priceOfNoiseFactor_def]; positivity
  · rw [priceOfNoiseFactor_def, priceOfNoiseFactor_def]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hgap)
        (pow_le_pow_left₀ hgap.le hx 2)) hlog.le

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Worst-case continuous/small-$\varepsilon$ top-level replication factor:
under `0 < cRep`, `0 < σ`, `0 < δ ≤ 1`, the factor is strictly positive for all `0 < ε` and grows
without bound (`Tendsto ... (𝓝[>] 0) atTop`) as `ε → 0⁺`. -/
theorem topLevelCertGap_continuous_worstCase {cRep σ δ : ℝ} (hc : 0 < cRep) (hσ : 0 < σ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∀ ε : ℝ, 0 < ε →
      0 < priceOfNoiseFactor cRep σ ε δ ∧
      priceOfNoiseFactor cRep σ ε δ = cRep * σ ^ 2 / ε ^ 2 * Real.log (2 / δ)) ∧
    Tendsto (fun ε : ℝ ↦ priceOfNoiseFactor cRep σ ε δ) (𝓝[>] 0) atTop := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  refine ⟨fun ε hε ↦ ⟨by rw [priceOfNoiseFactor_def]; positivity,
    priceOfNoiseFactor_def cRep σ ε δ⟩, ?_⟩
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num),
        eventually_mem_nhdsWithin.mono fun ε hε ↦ sq_pos_of_pos hε⟩
  have hinv : Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hconst : 0 < cRep * σ ^ 2 * Real.log (2 / δ) := by positivity
  have hmul := hinv.const_mul_atTop hconst
  refine hmul.congr fun ε ↦ ?_
  rw [priceOfNoiseFactor_def]; ring

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Empirical mean $\widehat{\varphi}(x) = \mathrm{sum}(x) / \mathrm{count}(x)$ from a running
$(\text{sum}, \text{count})$ cache (`\label{alg:remsgs}`, line 2249). -/
noncomputable def cacheEmpiricalMean (C : X → ℝ × ℕ) (x : X) : ℝ :=
  (C x).1 / ((C x).2 : ℝ)

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Lower confidence bound $\mathrm{LCB}(x) = \widehat{\varphi}(x) - c_{\mathrm{count}(x)}(\delta)$
from a running $(\text{sum}, \text{count})$ cache (`\label{alg:remsgs}`, lines 2252–2256). -/
noncomputable def cacheLcbAt (C : X → ℝ × ℕ) (σ δ : ℝ) (x : X) : ℝ :=
  cacheEmpiricalMean C x - hoeffdingRadius σ (C x).2 δ

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Accumulate one new noisy query result $y$ at molecule $x$ in a running $(\text{sum},
\text{count})$ cache (`\label{alg:remsgs}`, line 2253). -/
def cacheRecordQuery [DecidableEq X] (C : X → ℝ × ℕ) (x : X) (y : ℝ) : X → ℝ × ℕ :=
  fun z ↦ if z = x then ((C z).1 + y, (C z).2 + 1) else C z

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Iteratively accumulate $r$ observations `y : Fin r → ℝ` into cache `C` via `cacheRecordQuery`.
-/
def cacheRecordQueries [DecidableEq X] (C : X → ℝ × ℕ) (x : X) :
    (r : ℕ) → (Fin r → ℝ) → (X → ℝ × ℕ)
  | 0, _ => C
  | r + 1, y =>
      cacheRecordQuery (cacheRecordQueries C x r (fun i ↦ y i.castSucc)) x (y (Fin.last r))

omit [Fintype X] [Nonempty X] [NeZero N] in
lemma cacheRecordQueries_apply [DecidableEq X] (C : X → ℝ × ℕ) (x : X) :
    ∀ (r : ℕ) (y : Fin r → ℝ) (z : X),
      cacheRecordQueries C x r y z =
        if z = x then ((C x).1 + ∑ i : Fin r, y i, (C x).2 + r) else C z
  | 0, _, z => by
      dsimp [cacheRecordQueries]
      split_ifs with h
      · subst h; simp
      · rfl
  | r + 1, y, z => by
    have ih := cacheRecordQueries_apply C x r (fun i ↦ y i.castSucc) z
    rw [cacheRecordQueries, cacheRecordQuery]
    rw [ih]
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte, Fin.sum_univ_castSucc, Prod.mk.injEq]
      exact ⟨by ring, by omega⟩
    · simp [hzx]

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- After accumulating $r$ observations $y_0, \dots, y_{r-1}$ at molecule $x$ via
`cacheRecordQueries`, the running cache reports count $r$, empirical mean `sampleMean y`, and
lower confidence bound `lcb σ δ y`. -/
theorem cacheRecord_fin_eq_lcb [DecidableEq X] {r : ℕ} (x : X) (y : Fin r → ℝ) (σ δ : ℝ) :
    let C := cacheRecordQueries (fun _ : X ↦ (0, 0)) x r y
    (C x).2 = r ∧ cacheEmpiricalMean C x = sampleMean y ∧ cacheLcbAt C σ δ x = lcb σ δ y := by
  have heq : cacheRecordQueries (fun _ : X ↦ (0, 0)) x r y x = (∑ i : Fin r, y i, r) := by
    rw [cacheRecordQueries_apply]; simp
  refine ⟨by rw [heq], ?_, ?_⟩
  · simp [cacheEmpiricalMean, sampleMean_apply, heq]
  · simp [cacheLcbAt, cacheEmpiricalMean, lcb_apply, sampleMean_apply, heq]

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma foldl_cacheRecordQueries_inv [DecidableEq X] (obs : X → ℕ → ℝ) (r₀ : ℕ) :
    ∀ (L : List X) (C : X → ℝ × ℕ), L.Nodup → (∀ x ∈ L, C x = (0, 0)) →
      (∀ x : X, (C x).1 = ∑ i : Fin (C x).2, obs x i.1) →
      let C' := L.foldl (fun C' x ↦ cacheRecordQueries C' x r₀ (fun i : Fin r₀ ↦ obs x i.1)) C
      (∀ x ∈ L, C' x = (∑ i : Fin r₀, obs x i.1, r₀)) ∧ (∀ x ∉ L, C' x = C x) ∧
      (∀ x : X, (C' x).1 = ∑ i : Fin (C' x).2, obs x i.1)
  | [], C, _, _, hinv => ⟨fun _ hx ↦ by simp at hx, fun _ _ ↦ rfl, hinv⟩
  | a :: L, C, hnd, hzero, hinv => by
    have ha_not : a ∉ L := (List.nodup_cons.mp hnd).1
    have hL_nd : L.Nodup := (List.nodup_cons.mp hnd).2
    let C₁ := cacheRecordQueries C a r₀ (fun i : Fin r₀ ↦ obs a i.1)
    have hC₁_a : C₁ a = (∑ i : Fin r₀, obs a i.1, r₀) := by
      dsimp only [C₁]; rw [cacheRecordQueries_apply]; simp [hzero a (by simp)]
    have hC₁_ne : ∀ z ≠ a, C₁ z = C z := fun z hz ↦ by
      dsimp only [C₁]; rw [cacheRecordQueries_apply]; simp [hz]
    have hzero₁ : ∀ x ∈ L, C₁ x = (0, 0) := fun x hx ↦ by
      rw [hC₁_ne x (fun h ↦ ha_not (h ▸ hx))]; exact hzero x (by simp [hx])
    have hinv₁ : ∀ x : X, (C₁ x).1 = ∑ i : Fin (C₁ x).2, obs x i.1 := fun x ↦ by
      by_cases hxa : x = a
      · rw [hxa, hC₁_a]
      · rw [hC₁_ne x hxa]; exact hinv x
    obtain ⟨ihL, ihNot, ihInv⟩ := foldl_cacheRecordQueries_inv obs r₀ L C₁ hL_nd hzero₁ hinv₁
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ihInv⟩
    · rcases List.mem_cons.mp hx with hxa | hxL
      · rw [hxa, List.foldl_cons, ihNot a ha_not, hC₁_a]
      · rw [List.foldl_cons]; exact ihL x hxL
    · rw [List.foldl_cons, ihNot x (fun h ↦ hx (by simp [h])),
        hC₁_ne x (fun h ↦ hx (by simp [h]))]

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Initial cache construction in Algorithm 3 (`\label{alg:remsgs}`, line 2249): query every
$x \in P_0$ `r₀ ≥ 1` times using `cacheRecordQueries`. -/
noncomputable def remsgsInitCache [DecidableEq X] (P₀ : Population X N) (r₀ : ℕ+)
    (obs : X → ℕ → ℝ) : X → ℝ × ℕ :=
  P₀.1.toList.foldl (fun C x ↦ cacheRecordQueries C x r₀ (fun i : Fin r₀ ↦ obs x i.1))
    (fun _ ↦ (0, 0))

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Cache invariant after `remsgsInitCache`: every $x \in P_0$ receives count `(r₀ : ℕ) ≥ 1`,
unqueried molecules stay `(0, 0)`, and every entry stores `∑ i : Fin (C₀ x).2, obs x i.1`. -/
theorem remsgsInitCache_inv [DecidableEq X] (P₀ : Population X N) (r₀ : ℕ+) (obs : X → ℕ → ℝ) :
    let C₀ := remsgsInitCache P₀ r₀ obs
    (∀ x ∈ P₀.1, (C₀ x).2 = (r₀ : ℕ) ∧ 1 ≤ (C₀ x).2) ∧ (∀ x ∉ P₀.1, C₀ x = (0, 0)) ∧
    (∀ x : X, (C₀ x).1 = ∑ i : Fin (C₀ x).2, obs x i.1) ∧ (∀ x : X, (C₀ x).2 ≤ (r₀ : ℕ)) := by
  obtain ⟨hmem, hnot, hsum⟩ := foldl_cacheRecordQueries_inv obs r₀ P₀.1.toList
    (fun _ ↦ (0, 0)) P₀.1.nodup_toList (fun _ _ ↦ rfl) (fun x ↦ by simp)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ hnot x (fun h ↦ hx (Finset.mem_toList.mp h)), hsum, ?_⟩
  · rw [remsgsInitCache, hmem x (Finset.mem_toList.mpr hx)]; exact ⟨rfl, Nat.succ_le_of_lt r₀.pos⟩
  · intro x; by_cases hx : x ∈ P₀.1
    · rw [remsgsInitCache, hmem x (Finset.mem_toList.mpr hx)]
    · rw [remsgsInitCache, hnot x (fun h ↦ hx (Finset.mem_toList.mp h))]; exact Nat.zero_le _

omit [Fintype X] [Nonempty X] in
/-- Empirical-mean incumbent selector in Algorithm 3 (`\label{alg:remsgs}`, line 2251):
$b \leftarrow \arg\max_{x \in P} \widehat{\varphi}(x)$. -/
noncomputable def remsgsIncumbent (P : Population X N) (C : X → ℝ × ℕ) : X :=
  (P.1.toList.argmax (cacheEmpiricalMean C)).get
    (Option.ne_none_iff_isSome.mp fun h ↦
      List.ne_nil_of_length_pos
        (by rw [Finset.length_toList]; exact (Population.val_nonempty P).card_pos)
        (List.argmax_eq_none.mp h))

omit [Fintype X] [Nonempty X] in
lemma remsgsIncumbent_mem (P : Population X N) (C : X → ℝ × ℕ) :
    remsgsIncumbent P C ∈ P.1 := by
  rw [remsgsIncumbent]
  have h : ∃ b, P.1.toList.argmax (cacheEmpiricalMean C) = some b :=
    Option.ne_none_iff_exists'.mp fun hn ↦ List.ne_nil_of_length_pos
      (by rw [Finset.length_toList]; exact (Population.val_nonempty P).card_pos)
      (List.argmax_eq_none.mp hn)
  obtain ⟨b, hb⟩ := h; simp only [hb, Option.get_some]
  exact Finset.mem_toList.mp (List.argmax_mem hb)

omit [Fintype X] [Nonempty X] in
lemma le_remsgsIncumbent (P : Population X N) (C : X → ℝ × ℕ) {x : X} (hx : x ∈ P.1) :
    cacheEmpiricalMean C x ≤ cacheEmpiricalMean C (remsgsIncumbent P C) := by
  rw [remsgsIncumbent]
  have h : ∃ b, P.1.toList.argmax (cacheEmpiricalMean C) = some b :=
    Option.ne_none_iff_exists'.mp fun hn ↦ List.ne_nil_of_length_pos
      (by rw [Finset.length_toList]; exact (Population.val_nonempty P).card_pos)
      (List.argmax_eq_none.mp hn)
  obtain ⟨b, hb⟩ := h; simp only [hb, Option.get_some]
  exact List.le_of_mem_argmax (Finset.mem_toList.mpr hx) hb

private noncomputable def remsgsCertifyAux [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (b : X) (obs : ℕ → ℝ) : ℕ → (X → ℝ × ℕ) → (X → ℝ × ℕ)
  | 0, C => C
  | n + 1, C =>
      if (C b).2 < rMax ∧ optimalFitness φ - ε ≤ cacheEmpiricalMean C b ∧
          cacheLcbAt C σ δ b < optimalFitness φ - ε
      then remsgsCertifyAux φ ε σ δ rMax b obs n (cacheRecordQuery C b (obs (C b).2))
      else C

omit [NeZero N] in
/-- Inner sequential certification `while` loop of Algorithm 3 (`\label{alg:remsgs}`,
ll. 2252–2254): repeatedly calls `cacheRecordQuery` on incumbent $b$ while
$\mathrm{count}(b) < r_{\max}$, $\widehat{\varphi}(b) \ge \varphi^* - \varepsilon$, and
$\mathrm{LCB}(b) < \varphi^* - \varepsilon$. -/
noncomputable def remsgsCertifyLoop [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ) (b : X)
    (obs : ℕ → ℝ) (C : X → ℝ × ℕ) : X → ℝ × ℕ :=
  remsgsCertifyAux φ ε σ δ rMax b obs (rMax - (C b).2) C

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma cacheRecordQuery_count_sum [DecidableEq X] (C : X → ℝ × ℕ) (b : X) (obs : ℕ → ℝ)
    (hsum : (C b).1 = ∑ i : Fin (C b).2, obs i.1) :
    (cacheRecordQuery C b (obs (C b).2) b).2 = (C b).2 + 1 ∧
    (cacheRecordQuery C b (obs (C b).2) b).1 =
      ∑ i : Fin (cacheRecordQuery C b (obs (C b).2) b).2, obs i.1 := by
  have hcnt : (cacheRecordQuery C b (obs (C b).2) b).2 = (C b).2 + 1 := by
    simp [cacheRecordQuery]
  refine ⟨hcnt, ?_⟩
  have hq : (cacheRecordQuery C b (obs (C b).2) b).1 = (C b).1 + obs (C b).2 := by
    simp [cacheRecordQuery]
  have hf : ∀ m : ℕ, m = (C b).2 + 1 →
      (∑ i : Fin m, obs i.1) = (∑ i : Fin (C b).2, obs i.1) + obs (C b).2 := by
    rintro _ rfl; rw [Fin.sum_univ_castSucc]; rfl
  rw [hq, hsum, hf _ hcnt]

private lemma remsgsCertifyAux_inv [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ) (b : X)
    (obs : ℕ → ℝ) :
    ∀ (n : ℕ) (C : X → ℝ × ℕ),
      (C b).2 ≤ rMax → (C b).1 = (∑ i : Fin (C b).2, obs i.1) →
      (C b).2 ≤ (remsgsCertifyAux φ ε σ δ rMax b obs n C b).2 ∧
      (remsgsCertifyAux φ ε σ δ rMax b obs n C b).2 ≤ rMax ∧
      (remsgsCertifyAux φ ε σ δ rMax b obs n C b).1 =
        (∑ i : Fin (remsgsCertifyAux φ ε σ δ rMax b obs n C b).2, obs i.1) ∧
      (∀ z ≠ b, remsgsCertifyAux φ ε σ δ rMax b obs n C z = C z)
  | 0, C, hle, hsum => ⟨le_rfl, hle, hsum, fun _ _ ↦ rfl⟩
  | n + 1, C, hle, hsum => by
    by_cases hcond : (C b).2 < rMax ∧ optimalFitness φ - ε ≤ cacheEmpiricalMean C b ∧
        cacheLcbAt C σ δ b < optimalFitness φ - ε
    · obtain ⟨hcount, hsum_next⟩ := cacheRecordQuery_count_sum C b obs hsum
      have ih := remsgsCertifyAux_inv φ ε σ δ rMax b obs n
        (cacheRecordQuery C b (obs (C b).2)) (by omega) hsum_next
      have hstep : remsgsCertifyAux φ ε σ δ rMax b obs (n + 1) C =
          remsgsCertifyAux φ ε σ δ rMax b obs n (cacheRecordQuery C b (obs (C b).2)) := by
        dsimp only [remsgsCertifyAux]; exact ite_eq_left_of_eq_true _ _ (eq_true hcond)
      rw [hstep]
      refine ⟨by omega, ih.2.1, ih.2.2.1, fun z hz ↦ ?_⟩
      rw [ih.2.2.2 z hz, cacheRecordQuery]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
    · have hstep : remsgsCertifyAux φ ε σ δ rMax b obs (n + 1) C = C := by
        dsimp only [remsgsCertifyAux]; exact ite_eq_right_of_eq_false _ _ (eq_false hcond)
      exact hstep.symm ▸ ⟨le_rfl, hle, hsum, fun _ _ ↦ rfl⟩

private lemma remsgsCertifyLoop_inv [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ) (b : X)
    (obs : ℕ → ℝ) (C : X → ℝ × ℕ) (hle : (C b).2 ≤ rMax)
    (hsum : (C b).1 = ∑ i : Fin (C b).2, obs i.1) :
    (C b).2 ≤ (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 ∧
    (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 ≤ rMax ∧
    (remsgsCertifyLoop φ ε σ δ rMax b obs C b).1 =
      (∑ i : Fin (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2, obs i.1) := by
  have h := remsgsCertifyAux_inv φ ε σ δ rMax b obs (rMax - (C b).2) C hle hsum
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma remsgsCertifyLoop_inv_any [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (b : X) (obs : ℕ → ℝ) (C : X → ℝ × ℕ) (hsum : (C b).1 = ∑ i : Fin (C b).2, obs i.1) :
    (C b).2 ≤ (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 ∧
    (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 ≤ max rMax (C b).2 ∧
    (remsgsCertifyLoop φ ε σ δ rMax b obs C b).1 =
      (∑ i : Fin (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2, obs i.1) ∧
    (∀ z ≠ b, remsgsCertifyLoop φ ε σ δ rMax b obs C z = C z) := by
  by_cases hle : (C b).2 ≤ rMax
  · have h := remsgsCertifyAux_inv φ ε σ δ rMax b obs (rMax - (C b).2) C hle hsum
    exact ⟨h.1, h.2.1.trans (le_max_left _ _), h.2.2.1, h.2.2.2⟩
  · have hzero : rMax - (C b).2 = 0 := Nat.sub_eq_zero_of_le (not_le.mp hle).le
    rw [remsgsCertifyLoop, hzero, remsgsCertifyAux]
    exact ⟨le_rfl, le_max_right _ _, hsum, fun _ _ ↦ rfl⟩

omit [NeZero N] in
/-- Loop invariant for `remsgsCertifyLoop`: if `b` is cached up to `obs 0 .. obs ((C b).2 - 1)`
with count $\ge 1$ and $\le r_{\max}$, then termination with
$\mathrm{LCB}(b) \ge \varphi^* - \varepsilon$ witnesses
`∃ s : Fin rMax, optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs i.1)`. -/
theorem remsgsCertifyLoop_stop_witness [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) {rMax : ℕ}
    (b : X) (obs : ℕ → ℝ) (C : X → ℝ × ℕ) (h1 : 1 ≤ (C b).2) (hle : (C b).2 ≤ rMax)
    (hsum : (C b).1 = ∑ i : Fin (C b).2, obs i.1)
    (hstop : optimalFitness φ - ε ≤ cacheLcbAt (remsgsCertifyLoop φ ε σ δ rMax b obs C) σ δ b) :
    ∃ s : Fin rMax, optimalFitness φ - ε ≤
      lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs i.1) := by
  have hinv := remsgsCertifyLoop_inv φ ε σ δ rMax b obs C hle hsum
  have hm_pos : 1 ≤ (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 := h1.trans hinv.1
  let s : Fin rMax := ⟨(remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 - 1, by omega⟩
  refine ⟨s, hstop.trans_eq ?_⟩
  have hs_eq : (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 = s.1 + 1 := by dsimp [s]; omega
  rw [cacheLcbAt, cacheEmpiricalMean, lcb_apply, sampleMean_apply, Fintype.card_fin, hinv.2.2]
  generalize (remsgsCertifyLoop φ ε σ δ rMax b obs C b).2 = m at hs_eq ⊢
  subst hs_eq
  rfl

/-- One outer round of R-EM-SGS (`\label{alg:remsgs}`, ll. 2250–2260): picks empirical incumbent
`b`, runs `remsgsCertifyLoop`, returns `some b` if `LCB(b) ≥ φ* - ε`, otherwise queries proposal
`y` `r₀ ≥ 1` times from `obs y` and selects `defaultTopN` by `cacheEmpiricalMean`. -/
noncomputable def remsgsRoundStep [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ) (y : X) (P : Population X N) (C : X → ℝ × ℕ) :
    Option X × Population X N × (X → ℝ × ℕ) :=
  let b := remsgsIncumbent P C
  let C' := remsgsCertifyLoop φ ε σ δ rMax b (obs b) C
  if optimalFitness φ - ε ≤ cacheLcbAt C' σ δ b then
    (some b, P, C')
  else
    let C'' := cacheRecordQueries C' y r₀ (fun i : Fin r₀ ↦ obs y ((C' y).2 + i.1))
    (none, defaultTopN (M := 1) (cacheEmpiricalMean C'') P (fun _ : Fin 1 ↦ y), C'')

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma sum_obs_congr {a b : ℝ × ℕ} (hab : a = b) (f : ℕ → ℝ)
    (hb : b.1 = ∑ i : Fin b.2, f i.1) : a.1 = ∑ i : Fin a.2, f i.1 := by
  subst hab; exact hb

/-- Cache validity and telescoping sum invariant for `remsgsRoundStep`: whenever every $x \in P$
has `(C x).2 ≥ 1` and `(C x).1 = ∑ i : Fin (C x).2, obs x i.1`, every candidate in `P ∪ {y}`
evaluated by `defaultTopN` has count `≥ 1` (preventing `0 / 0`), every member of the next pool has
count `≥ 1`, counts grow by at most `r₀` beyond `rMax`, and any `some b` stop yields a `Fin` LCB
witness on `obs b`. -/
theorem remsgsRoundStep_inv [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ) (r₀ : ℕ+)
    (obs : X → ℕ → ℝ) (y : X) (P : Population X N) (C : X → ℝ × ℕ) {bound : ℕ}
    (hpos : ∀ x ∈ P.1, 1 ≤ (C x).2)
    (hsum : ∀ x : X, (C x).1 = ∑ i : Fin (C x).2, obs x i.1)
    (hcap : ∀ x : X, (C x).2 ≤ bound) :
    let res := remsgsRoundStep φ ε σ δ rMax r₀ obs y P C
    (∀ b, res.1 = some b →
      ∃ s : Fin (max rMax bound), optimalFitness φ - ε ≤
        lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs b i.1)) ∧
    (res.1 = none →
      (∀ x ∈ P.1 ∪ {y}, 1 ≤ (res.2.2 x).2) ∧ (∀ x ∈ res.2.1.1, 1 ≤ (res.2.2 x).2) ∧
      (∀ x : X, (res.2.2 x).1 = ∑ i : Fin (res.2.2 x).2, obs x i.1) ∧
      (∀ x : X, (res.2.2 x).2 ≤ max rMax bound + (r₀ : ℕ))) := by
  classical
  dsimp only [remsgsRoundStep]
  set b := remsgsIncumbent P C
  set C' := remsgsCertifyLoop φ ε σ δ rMax b (obs b) C
  have hb_mem : b ∈ P.1 := remsgsIncumbent_mem P C
  have hinv' := remsgsCertifyLoop_inv_any φ ε σ δ rMax b (obs b) C (hsum b)
  have hpos_C' : ∀ x ∈ P.1, 1 ≤ (C' x).2 := fun x hx ↦ by
    dsimp only [C']
    by_cases hxb : x = b
    · subst hxb; exact (hpos _ hx).trans hinv'.1
    · rw [hinv'.2.2.2 x hxb]; exact hpos x hx
  have hsum_C' : ∀ x : X, (C' x).1 = ∑ i : Fin (C' x).2, obs x i.1 := fun x ↦ by
    dsimp only [C']
    by_cases hxb : x = b
    · subst hxb; exact hinv'.2.2.1
    · exact sum_obs_congr (hinv'.2.2.2 x hxb) (obs x) (hsum x)
  have hcap_C' : ∀ x : X, (C' x).2 ≤ max rMax bound := fun x ↦ by
    dsimp only [C']
    by_cases hxb : x = b
    · subst hxb; exact hinv'.2.1.trans (max_le_max_left rMax (hcap _))
    · rw [hinv'.2.2.2 x hxb]; exact (hcap x).trans (le_max_right rMax bound)
  by_cases hstop : optimalFitness φ - ε ≤ cacheLcbAt C' σ δ b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
    refine ⟨fun b' hb' ↦ ?_, fun h ↦ absurd h (by simp)⟩
    have hbb : b' = b := Option.some.inj hb'.symm; subst hbb
    let s : Fin (max rMax bound) := ⟨(C' b).2 - 1, by
      have := hpos_C' b hb_mem; have := hcap_C' b; omega⟩
    refine ⟨s, hstop.trans_eq ?_⟩
    have hs_eq : (C' b).2 = s.1 + 1 := by have := hpos_C' b hb_mem; dsimp [s]; omega
    rw [cacheLcbAt, cacheEmpiricalMean, lcb_apply, sampleMean_apply, Fintype.card_fin,
      hsum_C' b]
    generalize (C' b).2 = m at hs_eq ⊢; subst hs_eq; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hstop)]
    refine ⟨fun b' hb' ↦ absurd hb' (by simp), fun _ ↦ ?_⟩
    set C'' := cacheRecordQueries C' y r₀ (fun i : Fin r₀ ↦ obs y ((C' y).2 + i.1))
    have hpos_C''_union : ∀ x ∈ P.1 ∪ {y}, 1 ≤ (C'' x).2 := fun x hx ↦ by
      have hr0 : 1 ≤ (r₀ : ℕ) := r₀.pos
      dsimp only [C'']
      rcases Finset.mem_union.mp hx with hxP | hxy
      · by_cases hxy' : x = y
        · rw [hxy', cacheRecordQueries_apply]; simp only [↓reduceIte]; omega
        · rw [cacheRecordQueries_apply]; simp only [hxy', ↓reduceIte]; exact hpos_C' x hxP
      · rw [Finset.mem_singleton.mp hxy, cacheRecordQueries_apply]; simp only [↓reduceIte]; omega
    have htop := isTopN_defaultTopN (M := 1) (cacheEmpiricalMean C'') P (fun _ : Fin 1 ↦ y)
    have hpos_C''_next : ∀ x ∈ (defaultTopN (M := 1) (cacheEmpiricalMean C'') P
        (fun _ : Fin 1 ↦ y)).1, 1 ≤ (C'' x).2 := fun x hx ↦
      hpos_C''_union x ((Finset.mem_union.mp (htop.1 hx)).elim (Finset.mem_union_left _)
        fun hi ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hsum_C'' : ∀ x : X, (C'' x).1 = ∑ i : Fin (C'' x).2, obs x i.1 := fun x ↦ by
      dsimp only [C'']
      by_cases hxy : x = y
      · subst hxy
        have hres : cacheRecordQueries C' x r₀ (fun i : Fin r₀ ↦ obs x ((C' x).2 + i.1)) x =
            ((C' x).1 + ∑ i : Fin r₀, obs x ((C' x).2 + i.1), (C' x).2 + r₀) := by
          rw [cacheRecordQueries_apply]; simp
        exact sum_obs_congr hres (obs x) (by
          dsimp only
          rw [hsum_C' x, Fin.sum_univ_add (f := fun i : Fin ((C' x).2 + ↑r₀) ↦ obs x i.1)]
          simp only [Fin.val_castAdd, Fin.val_natAdd])
      · refine sum_obs_congr ?_ (obs x) (hsum_C' x)
        rw [cacheRecordQueries_apply]; simp [hxy]
    have hcap_C'' : ∀ x : X, (C'' x).2 ≤ max rMax bound + (r₀ : ℕ) := fun x ↦ by
      dsimp only [C'']
      by_cases hxy : x = y
      · rw [hxy, cacheRecordQueries_apply]; simp only [↓reduceIte]
        exact Nat.add_le_add_right (hcap_C' y) (r₀ : ℕ)
      · rw [cacheRecordQueries_apply]; simp only [hxy, ↓reduceIte]
        exact (hcap_C' x).trans (Nat.le_add_right _ _)
    exact ⟨hpos_C''_union, hpos_C''_next, hsum_C'', hcap_C''⟩

/-- Stochastic one-round transition PMF of Algorithm 3 (`\label{alg:remsgs}`, l. 2258):
observes current level `k = level φ ε P_t`, draws $y \sim G_t(\cdot \mid P_t)$ from the
level-adaptive generative kernel `levelAdaptiveKernel φ ε Gfam depth`, and executes
`remsgsRoundStep`. -/
noncomputable def remsgsAdaptiveStepPMF [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (t : ℕ) (h : Fin (t + 1) → Population X N)
    (C : X → ℝ × ℕ) : PMF (Option X × Population X N × (X → ℝ × ℕ)) :=
  let P := h (Fin.last t)
  (levelAdaptiveKernel φ ε Gfam depth t h P).map
    fun y ↦ remsgsRoundStep φ ε σ δ rMax r₀ obs y P C

/-- Every transition outcome in the support of `remsgsAdaptiveStepPMF` preserves the cache
validity, telescoping sum, and count-bound invariants. -/
theorem remsgsAdaptiveStepPMF_support_inv [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (t : ℕ) (h : Fin (t + 1) → Population X N)
    (C : X → ℝ × ℕ) {bound : ℕ} (hpos : ∀ x ∈ (h (Fin.last t)).1, 1 ≤ (C x).2)
    (hsum : ∀ x : X, (C x).1 = ∑ i : Fin (C x).2, obs x i.1) (hcap : ∀ x : X, (C x).2 ≤ bound)
    {res : Option X × Population X N × (X → ℝ × ℕ)}
    (hres : res ∈ (remsgsAdaptiveStepPMF φ ε σ δ rMax r₀ obs Gfam depth t h C).support) :
    (∀ b, res.1 = some b →
      ∃ s : Fin (max rMax bound), optimalFitness φ - ε ≤
        lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs b i.1)) ∧
    (res.1 = none →
      (∀ x ∈ res.2.1.1, 1 ≤ (res.2.2 x).2) ∧
      (∀ x : X, (res.2.2 x).1 = ∑ i : Fin (res.2.2 x).2, obs x i.1) ∧
      (∀ x : X, (res.2.2 x).2 ≤ max rMax bound + (r₀ : ℕ))) := by
  rw [remsgsAdaptiveStepPMF, PMF.mem_support_map_iff] at hres; obtain ⟨y, -, rfl⟩ := hres
  have hinv := remsgsRoundStep_inv φ ε σ δ rMax r₀ obs y (h (Fin.last t)) C hpos hsum hcap
  exact ⟨hinv.1, fun hn ↦ ⟨(hinv.2 hn).2.1, (hinv.2 hn).2.2.1, (hinv.2 hn).2.2.2⟩⟩

/-- $T$-round execution of Algorithm 3, returning the first certified
molecule (if any) across rounds `0, ..., T - 1` along proposal sequence `prop`. -/
noncomputable def remsgsRun [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ) (prop : ℕ → X) :
    ℕ → Population X N → (X → ℝ × ℕ) → Option X
  | 0, _, _ => none
  | t + 1, P, C =>
    match remsgsRoundStep φ ε σ δ rMax r₀ obs (prop 0) P C with
    | (some b, _, _) => some b
    | (none, P', C') => remsgsRun φ ε σ δ rMax r₀ obs (fun s ↦ prop (s + 1)) t P' C'

private lemma remsgsRun_some_witness_aux [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ) :
    ∀ (T : ℕ) (prop : ℕ → X) (P : Population X N) (C : X → ℝ × ℕ) (bound : ℕ),
      (∀ x ∈ P.1, 1 ≤ (C x).2) → (∀ x : X, (C x).1 = ∑ i : Fin (C x).2, obs x i.1) →
      (∀ x : X, (C x).2 ≤ bound) →
      ∀ b : X, remsgsRun φ ε σ δ rMax r₀ obs prop T P C = some b →
      ∃ s : Fin (max rMax bound + T * (r₀ : ℕ)),
        optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs b i.1)
  | 0, _, _, _, _, _, _, _, _, hrun => by simp [remsgsRun] at hrun
  | t + 1, prop, P, C, bound, hpos, hsum, hcap, b, hrun => by
    have hinv := remsgsRoundStep_inv φ ε σ δ rMax r₀ obs (prop 0) P C hpos hsum hcap
    dsimp only [remsgsRun] at hrun
    cases hres : remsgsRoundStep φ ε σ δ rMax r₀ obs (prop 0) P C with
    | mk opt pair =>
      rcases pair with ⟨P', C'⟩; rw [hres] at hrun
      cases opt with
      | some b₀ =>
        simp only [Option.some.injEq] at hrun; subst hrun
        obtain ⟨s, hs⟩ := hinv.1 b₀ (by simp [hres])
        exact ⟨⟨s.1, Nat.lt_of_lt_of_le s.isLt (Nat.le_add_right _ _)⟩, hs⟩
      | none =>
        have hn := hinv.2 (by simp [hres])
        have hP' : P' = (remsgsRoundStep φ ε σ δ rMax r₀ obs (prop 0) P C).2.1 := by rw [hres]
        have hC' : C' = (remsgsRoundStep φ ε σ δ rMax r₀ obs (prop 0) P C).2.2 := by rw [hres]
        rw [← hP', ← hC'] at hn
        obtain ⟨s, hs⟩ := remsgsRun_some_witness_aux φ ε σ δ rMax r₀ obs t
          (fun s ↦ prop (s + 1)) P' C' (max rMax bound + (r₀ : ℕ))
          hn.2.1 hn.2.2.1 hn.2.2.2 b hrun
        have hle : max rMax (max rMax bound + (r₀ : ℕ)) + t * (r₀ : ℕ) ≤
            max rMax bound + (t + 1) * (r₀ : ℕ) := by
          rw [max_eq_right ((le_max_left rMax bound).trans (Nat.le_add_right _ _)), Nat.succ_mul]
          omega
        exact ⟨⟨s.1, Nat.lt_of_lt_of_le s.isLt hle⟩, hs⟩

/-- Anytime certification witness for `remsgsRun`: starting from `remsgsInitCache P₀ r₀ obs`, if
`remsgsRun` terminates in at most `T` rounds returning `some b`, then `obs b` realized an
empirical LCB witness `optimalFitness φ - ε ≤ lcb σ δ (obs b ↾ (s + 1))` for some step
`s < max rMax (r₀ : ℕ) + T * (r₀ : ℕ)`. -/
theorem remsgsRun_some_witness [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ) (rMax : ℕ)
    (r₀ : ℕ+) (obs : X → ℕ → ℝ) (prop : ℕ → X) (T : ℕ) (P₀ : Population X N) {b : X}
    (hrun : remsgsRun φ ε σ δ rMax r₀ obs prop T P₀ (remsgsInitCache P₀ r₀ obs) = some b) :
    ∃ s : Fin (max rMax (r₀ : ℕ) + T * (r₀ : ℕ)),
      optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ obs b i.1) := by
  have hinit := remsgsInitCache_inv P₀ r₀ obs
  obtain ⟨s, hs⟩ := remsgsRun_some_witness_aux φ ε σ δ rMax r₀ obs T prop P₀
    (remsgsInitCache P₀ r₀ obs) (r₀ : ℕ) (fun x hx ↦ (hinit.1 x hx).2) hinit.2.2.1
    hinit.2.2.2 b hrun
  exact ⟨s, hs⟩

omit [NeZero N] in
/-- Anytime sub-Gaussian false-stop bound (`\label{alg:remsgs}`, ll. 2252–2257): if `b ∉ targetSet`
is queried sequentially up to cap `rMax`, a false stop `LCB_s(b) ≥ φ* - ε` occurs with probability
at most `rMax * (δ / 2)`. -/
theorem remsgs_anytime_false_stop_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (φ : X → ℝ) (ε : ℝ) (b : X) (hnot_opt : b ∉ targetSet φ ε)
    {rMax : ℕ} {Y : Fin rMax → Ω → ℝ} {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hIndep : iIndepFun Y P)
    (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - φ b) σSq P) :
    P.real {ω | ∃ s : Fin rMax,
      optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} ≤
      (rMax : ℝ) * (δ / 2) := by
  have hProb := hIndep.isProbabilityMeasure
  have hsub_opt : φ b ≤ optimalFitness φ - ε := by
    rw [mem_targetSet_iff, not_le] at hnot_opt; exact hnot_opt.le
  have hunion : {ω | ∃ s : Fin rMax,
      optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} =
      ⋃ s : Fin rMax, {ω | optimalFitness φ - ε ≤
        lcb σ δ (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} := by
    ext ω; simp
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin rMax ↦ δ / 2) fun s _ ↦ ?_).trans_eq (by simp)
  let f : Fin (s.1 + 1) → Fin rMax := fun i ↦ ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  exact (prop_rep_lcb_certify (Nat.le_add_left 1 s.1) hσ hσSq one_pos hδ₀ hδ₁
    (hIndep.precomp hf_inj) fun i ↦ hSub (f i)).1 hsub_opt

omit [NeZero N] in
/-- Confidence-scaled anytime false-stop bound: using per-step confidence
`δ' = δ / (2 * rMax)` (`1 ≤ rMax`, `0 < δ ≤ 1`), the anytime false-stop probability on any
non-target molecule `b ∉ targetSet φ ε` across all `1 ≤ s ≤ rMax` steps is at most `δ / 4 < 1`. -/
theorem remsgs_anytime_false_stop_scaled_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (φ : X → ℝ) (ε : ℝ) (b : X) (hnot_opt : b ∉ targetSet φ ε)
    {rMax : ℕ} (hrMax : 1 ≤ rMax) {Y : Fin rMax → Ω → ℝ} {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hIndep : iIndepFun Y P)
    (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - φ b) σSq P) :
    let δ' : ℝ := δ / (2 * (rMax : ℝ))
    P.real {ω | ∃ s : Fin rMax,
      optimalFitness φ - ε ≤ lcb σ δ' (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} ≤ δ / 4 := by
  have hr_pos : (0 : ℝ) < (rMax : ℝ) := by exact_mod_cast hrMax
  have hδ'0 : 0 < δ / (2 * (rMax : ℝ)) := by positivity
  have hδ'1 : δ / (2 * (rMax : ℝ)) ≤ 1 := div_le_one_of_le₀
    (hδ₁.trans (by linarith [(show (1 : ℝ) ≤ (rMax : ℝ) by exact_mod_cast hrMax)])) (by positivity)
  exact (remsgs_anytime_false_stop_le φ ε b hnot_opt hσ hσSq hδ'0 hδ'1 hIndep hSub).trans_eq (by
    field_simp [hr_pos.ne']; ring)

omit [NeZero N] in
/-- Multi-round R-EM-SGS anytime false-stop guarantee: across up to `T ≥ 1`
outer rounds checking candidates `b_t` up to `rMax ≥ 1` sequential queries each, scaling per-step
confidence by `δ' = δ / (2 * T * rMax)` keeps total false-certification error probability at most
`δ / 4`. -/
theorem remsgs_multiRound_false_stop_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (φ : X → ℝ) (ε : ℝ) {T rMax : ℕ} (hT : 1 ≤ T) (hrMax : 1 ≤ rMax)
    (b : Fin T → X) (Y : Fin T → Fin rMax → Ω → ℝ) {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : ∀ t, iIndepFun (Y t) P)
    (hSub : ∀ t i, HasSubgaussianMGF (fun ω ↦ Y t i ω - φ (b t)) σSq P) :
    let δ' : ℝ := δ / (2 * (T : ℝ) * (rMax : ℝ))
    P.real (⋃ t : Fin T, {ω | b t ∉ targetSet φ ε ∧ ∃ s : Fin rMax,
      optimalFitness φ - ε ≤ lcb σ δ' (fun i : Fin (s.1 + 1) ↦ Y t ⟨i.1, by omega⟩ ω)}) ≤
      δ / 4 := by
  have hProb := (hIndep ⟨0, hT⟩).isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hr_pos : (0 : ℝ) < (rMax : ℝ) := by exact_mod_cast hrMax
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hr1 : (1 : ℝ) ≤ (rMax : ℝ) := by exact_mod_cast hrMax
  let δ' : ℝ := δ / (2 * (T : ℝ) * (rMax : ℝ))
  have hδ'0 : 0 < δ' := by dsimp [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by dsimp [δ']; rw [div_le_one (by positivity)]; nlinarith
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin T ↦ (rMax : ℝ) * (δ' / 2)) fun t _ ↦ ?_).trans_eq
    ?_
  · by_cases hb : b t ∈ targetSet φ ε
    · have hemp : {ω | b t ∉ targetSet φ ε ∧ ∃ s : Fin rMax, optimalFitness φ - ε ≤
          lcb σ δ' (fun i : Fin (s.1 + 1) ↦ Y t ⟨i.1, by omega⟩ ω)} = ∅ := by ext; simp [hb]
      rw [hemp, measureReal_empty]; positivity
    · refine (measureReal_mono ?_).trans
        (remsgs_anytime_false_stop_le φ ε (b t) hb hσ hσSq hδ'0 hδ'1 (hIndep t) (hSub t))
      intro ω hω; exact hω.2
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [δ']; field_simp [hT_pos.ne', hr_pos.ne']; ring

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma aemeasurable_sampleMean_prefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {rMax : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ i : Fin rMax, AEMeasurable (f i.1) P)
    {m : ℕ} (hm : m ≤ rMax) :
    AEMeasurable (fun ω ↦ sampleMean (fun i : Fin m ↦ f i.1 ω)) P := by
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin m, f i.1 ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hf ⟨i.1, i.2.trans_le hm⟩
  simpa only [sampleMean_apply, Fintype.card_fin] using hsum.div_const (m : ℝ)

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma measureReal_add_compl_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    P.real s + P.real sᶜ = 1 := by
  rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_add_measure_compl₀ hs, measure_univ, ENNReal.toReal_one]

omit [NeZero N] in
/-- R-EM-SGS sequential incumbent certification completeness (`\label{alg:remsgs}`,
lines 2252–2257): if a true $\varepsilon$-optimal incumbent $b$ has certification gap
$\gamma = \Delta_{K-1}(b) = \varphi(b) - (\varphi^* - \varepsilon) > 0$ and the cap satisfies
$r_{\max} \ge 8 \sigma^2 \gamma^{-2} \ln(2 / \delta)$, then sequential LCB certification succeeds
at cap $r_{\max}$ with probability at least $1 - \delta / 2$. -/
theorem remsgs_complete_at_cap {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (φ : X → ℝ) (ε : ℝ) (b : X) (hgap : 0 < topLevelCertGap φ ε b)
    {rMax : ℕ} (hrMax : 1 ≤ rMax) {Y : Fin rMax → Ω → ℝ} {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hIndep : iIndepFun Y P)
    (hSub : ∀ i, HasSubgaussianMGF (fun ω ↦ Y i ω - φ b) σSq P)
    (hcap : 8 * σ ^ 2 / (topLevelCertGap φ ε b) ^ 2 * Real.log (2 / δ) ≤ rMax) :
    1 - δ / 2 ≤ P.real {ω | ∃ s : Fin rMax,
      optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} := by
  have hProb := hIndep.isProbabilityMeasure
  let T := optimalFitness φ - ε
  have hopt : T + topLevelCertGap φ ε b ≤ φ b := by dsimp [T]; rw [topLevelCertGap_def]; linarith
  have hsub : {ω | T ≤ lcb σ δ (fun i : Fin rMax ↦ Y i ω)} ⊆ {ω | ∃ s : Fin rMax,
      T ≤ lcb σ δ (fun i : Fin (s.1 + 1) ↦ Y ⟨i.1, by omega⟩ ω)} := fun ω hω ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rMax ≠ 0)
    exact ⟨Fin.last m, by simpa [Fin.last] using hω⟩
  have hfail := (prop_rep_lcb_certify hrMax hσ hσSq hgap hδ₀ hδ₁ hIndep hSub).2 hopt hcap
  have hsum_Y : AEMeasurable (fun ω ↦ ∑ i : Fin rMax, Y i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ by
      simpa using (hSub i).aemeasurable.add_const (φ b)
  have hlcb_meas : AEMeasurable (fun ω ↦ lcb σ δ (fun i : Fin rMax ↦ Y i ω)) P := by
    simpa only [lcb_apply, sampleMean_apply, Fintype.card_fin] using
      (hsum_Y.div_const (rMax : ℝ)).sub_const (hoeffdingRadius σ rMax δ)
  have hsum_prob := measureReal_add_compl_eq_one
    (s := {ω | T ≤ lcb σ δ (fun i : Fin rMax ↦ Y i ω)})
    (hlcb_meas.nullMeasurable (measurableSet_Ici (a := T)))
  rw [show {ω | lcb σ δ (fun i : Fin rMax ↦ Y i ω) < T} =
      {ω | T ≤ lcb σ δ (fun i : Fin rMax ↦ Y i ω)}ᶜ by ext; simp] at hfail
  exact (by linarith :
    1 - δ / 2 ≤ P.real {ω | T ≤ lcb σ δ (fun i : Fin rMax ↦ Y i ω)}).trans
    (measureReal_mono hsub)

private lemma remsgsCertifyAux_certifies_of_mean_and_lcb [DecidableEq X] (φ : X → ℝ) (ε σ δ : ℝ)
    (rMax m₀ : ℕ) (b : X) (obs : ℕ → ℝ)
    (hmean : ∀ m : ℕ, m₀ ≤ m → m ≤ rMax →
      optimalFitness φ - ε ≤ sampleMean (fun i : Fin m ↦ obs i.1))
    (hlcb : 1 ≤ rMax → optimalFitness φ - ε ≤ lcb σ δ (fun i : Fin rMax ↦ obs i.1)) :
    ∀ (n : ℕ) (C : X → ℝ × ℕ),
      1 ≤ (C b).2 → m₀ ≤ (C b).2 → (C b).2 + n = rMax →
      (C b).1 = ∑ i : Fin (C b).2, obs i.1 →
      optimalFitness φ - ε ≤ cacheLcbAt (remsgsCertifyAux φ ε σ δ rMax b obs n C) σ δ b
  | 0, C, h1, _, hlen, hsum => by
    have heq : (C b).2 = rMax := by omega
    dsimp only [remsgsCertifyAux]
    refine (hlcb (heq ▸ h1)).trans_eq ?_
    rw [cacheLcbAt, cacheEmpiricalMean, lcb_apply, sampleMean_apply, Fintype.card_fin, hsum]
    generalize (C b).2 = m at heq ⊢; subst heq; rfl
  | n + 1, C, h1, hm0, hlen, hsum => by
    have hlt : (C b).2 < rMax := by omega
    by_cases hstop : optimalFitness φ - ε ≤ cacheLcbAt C σ δ b
    · have hcond : ¬ ((C b).2 < rMax ∧ optimalFitness φ - ε ≤ cacheEmpiricalMean C b ∧
          cacheLcbAt C σ δ b < optimalFitness φ - ε) := fun h ↦ not_lt_of_ge hstop h.2.2
      dsimp only [remsgsCertifyAux]; rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]; exact hstop
    · have hm : optimalFitness φ - ε ≤ cacheEmpiricalMean C b := by
        refine (hmean (C b).2 hm0 hlt.le).trans_eq ?_
        rw [cacheEmpiricalMean, sampleMean_apply, Fintype.card_fin, hsum]
      have hcond : (C b).2 < rMax ∧ optimalFitness φ - ε ≤ cacheEmpiricalMean C b ∧
          cacheLcbAt C σ δ b < optimalFitness φ - ε := ⟨hlt, hm, lt_of_not_ge hstop⟩
      dsimp only [remsgsCertifyAux]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      obtain ⟨hcount, hsum'⟩ := cacheRecordQuery_count_sum C b obs hsum
      exact remsgsCertifyAux_certifies_of_mean_and_lcb φ ε σ δ rMax m₀ b obs hmean hlcb n
        (cacheRecordQuery C b (obs (C b).2)) (by omega) (by omega) (by omega) hsum'

/-- End-to-end anytime false-stop guarantee for `remsgsRun` initialized with `remsgsInitCache`:
across `T` outer rounds with any random proposal stream `prop` (e.g.\
drawn from `remsgsAdaptiveStepPMF`), if each suboptimal molecule `x ∉ targetSet φ ε` has
`cap := max rMax (r₀ : ℕ) + T * (r₀ : ℕ)` independent `σ²`-sub-Gaussian oracle queries, scaling
per-step confidence to `δ' := δ / (2 * Fintype.card X * cap)` keeps the total false-stop
probability of `remsgsRun` returning `some b` with `b ∉ targetSet φ ε` at most `δ / 4`. -/
theorem remsgsRun_false_stop_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [DecidableEq X] (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (T rMax : ℕ) (r₀ : ℕ+) (obs : X → ℕ → Ω → ℝ) (prop : ℕ → Ω → X) {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : ∀ x ∉ targetSet φ ε,
      iIndepFun (fun i : Fin (max rMax (r₀ : ℕ) + T * (r₀ : ℕ)) ↦ fun ω ↦ obs x i.1 ω) P)
    (hSub : ∀ x ∉ targetSet φ ε,
      ∀ i : Fin (max rMax (r₀ : ℕ) + T * (r₀ : ℕ)),
        HasSubgaussianMGF (fun ω ↦ obs x i.1 ω - φ x) σSq P) :
    let cap : ℕ := max rMax (r₀ : ℕ) + T * (r₀ : ℕ)
    let δ' : ℝ := δ / (2 * (Fintype.card X : ℝ) * (cap : ℝ))
    P.real {ω | ∃ b : X,
      remsgsRun φ ε σ δ' rMax r₀ (fun x i ↦ obs x i ω) (fun t ↦ prop t ω) T P₀
        (remsgsInitCache P₀ r₀ (fun x i ↦ obs x i ω)) = some b ∧
        b ∉ targetSet φ ε} ≤ δ / 4 := by
  let cap : ℕ := max rMax (r₀ : ℕ) + T * (r₀ : ℕ)
  let δ' : ℝ := δ / (2 * (Fintype.card X : ℝ) * (cap : ℝ))
  have hcap_ge1 : 1 ≤ cap :=
    (Nat.succ_le_of_lt r₀.pos).trans (Nat.le_trans (le_max_right rMax _) (Nat.le_add_right _ _))
  have hcap_pos : (0 : ℝ) < (cap : ℝ) := by exact_mod_cast hcap_ge1
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hδ'0 : 0 < δ' := by dsimp [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by
    dsimp [δ']; rw [div_le_one (by positivity)]
    nlinarith [(show (1 : ℝ) ≤ Fintype.card X by exact_mod_cast Fintype.card_pos (α := X)),
      (show (1 : ℝ) ≤ cap by exact_mod_cast hcap_ge1)]
  have hsub : {ω | ∃ b : X,
      remsgsRun φ ε σ δ' rMax r₀ (fun x i ↦ obs x i ω) (fun t ↦ prop t ω) T P₀
        (remsgsInitCache P₀ r₀ (fun x i ↦ obs x i ω)) = some b ∧ b ∉ targetSet φ ε} ⊆
      ⋃ x : X, {ω | x ∉ targetSet φ ε ∧ ∃ s : Fin cap,
        optimalFitness φ - ε ≤ lcb σ δ' (fun i : Fin (s.1 + 1) ↦ obs x i.1 ω)} := by
    intro ω ⟨b, hrun, hb⟩
    obtain ⟨s, hs⟩ := remsgsRun_some_witness φ ε σ δ' rMax r₀
      (fun x i ↦ obs x i ω) (fun t ↦ prop t ω) T P₀ hrun
    exact Set.mem_iUnion.mpr ⟨b, hb, s, hs⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ : X ↦ (cap : ℝ) * (δ' / 2)) fun x _ ↦ ?_).trans_eq ?_
  · by_cases hx : x ∈ targetSet φ ε
    · have hemp : {ω | x ∉ targetSet φ ε ∧ ∃ s : Fin cap, optimalFitness φ - ε ≤
          lcb σ δ' (fun i : Fin (s.1 + 1) ↦ obs x i.1 ω)} = ∅ := by ext; simp [hx]
      rw [hemp, measureReal_empty]; positivity
    · refine (measureReal_mono ?_).trans
        (remsgs_anytime_false_stop_le φ ε x hx hσ hσSq hδ'0 hδ'1 (hIndep x hx) (hSub x hx))
      intro ω hω; exact hω.2
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [δ']; field_simp [hcard_pos.ne', hcap_pos.ne']; ring

/-- End-to-end certification completeness for `remsgsRun` initialized with `remsgsInitCache`: on
a singleton pool $P_0 = \{b\}$ (`N = 1`) whose candidate has gap $\gamma = \Delta_{K-1}(b) > 0$,
if `1 ≤ T`, `(r₀ : ℕ) ≤ rMax`, `2 * σ^2 / γ^2 * ln(2 * rMax / δ) ≤ r₀`, and
`8 * σ^2 / γ^2 * ln(2 / δ) ≤ rMax`, then `remsgsRun` returns `some b` with probability at least
`1 - δ`. -/
theorem remsgsRun_complete_singleton_at_cap {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [DecidableEq X] (φ : X → ℝ) (ε : ℝ) (b : X) (hgap : 0 < topLevelCertGap φ ε b)
    {T rMax : ℕ} (hT : 1 ≤ T) (r₀ : ℕ+) (hr₀_le : (r₀ : ℕ) ≤ rMax)
    (obs : X → ℕ → Ω → ℝ) (prop : ℕ → Ω → X) {σ δ : ℝ} {σSq : ℝ≥0}
    (hσ : 0 < σ) (hσSq : (σSq : ℝ) = σ ^ 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hIndep : iIndepFun (fun i : Fin rMax ↦ fun ω ↦ obs b i.1 ω) P)
    (hSub : ∀ i : Fin rMax, HasSubgaussianMGF (fun ω ↦ obs b i.1 ω - φ b) σSq P)
    (hr₀_bound : 2 * σ ^ 2 / (topLevelCertGap φ ε b) ^ 2 * Real.log (2 * (rMax : ℝ) / δ) ≤
      (r₀ : ℕ))
    (hcap : 8 * σ ^ 2 / (topLevelCertGap φ ε b) ^ 2 * Real.log (2 / δ) ≤ rMax) :
    let P₀ : Population X 1 := ⟨{b}, Finset.card_singleton b⟩
    1 - δ ≤ P.real {ω |
      remsgsRun φ ε σ δ rMax r₀ (fun x i ↦ obs x i ω) (fun t ↦ prop t ω) T P₀
        (remsgsInitCache P₀ r₀ (fun x i ↦ obs x i ω)) = some b} := by
  have hProb := hIndep.isProbabilityMeasure
  let P₀ : Population X 1 := ⟨{b}, Finset.card_singleton b⟩
  let τ : ℝ := optimalFitness φ - ε
  have hrMax1 : 1 ≤ rMax := (Nat.succ_le_of_lt r₀.pos).trans hr₀_le
  have hrMax_pos : (0 : ℝ) < (rMax : ℝ) := by exact_mod_cast hrMax1
  have hopt : τ + topLevelCertGap φ ε b ≤ φ b := by dsimp [τ]; rw [topLevelCertGap_def]; linarith
  let badMean : Fin rMax → Set Ω := fun s ↦
    if (r₀ : ℕ) ≤ s.1 + 1 then
      {ω | sampleMean (fun i : Fin (s.1 + 1) ↦ obs b i.1 ω) < τ}
    else ∅
  let badLcb : Set Ω := {ω | lcb σ δ (fun i : Fin rMax ↦ obs b i.1 ω) < τ}
  let bad : Set Ω := (⋃ s : Fin rMax, badMean s) ∪ badLcb
  have hmeas_obs : ∀ i : Fin rMax, AEMeasurable (fun ω ↦ obs b i.1 ω) P := fun i ↦ by
    simpa using (hSub i).aemeasurable.add_const (φ b)
  have hnull_mean : ∀ s : Fin rMax, NullMeasurableSet (badMean s) P := fun s ↦ by
    dsimp only [badMean]; split_ifs
    · exact (aemeasurable_sampleMean_prefix hmeas_obs s.2).nullMeasurable measurableSet_Iio
    · exact MeasurableSet.empty.nullMeasurableSet
  have hnull_lcb : NullMeasurableSet badLcb P := by
    have hlcb_meas : AEMeasurable (fun ω ↦ lcb σ δ (fun i : Fin rMax ↦ obs b i.1 ω)) P := by
      simpa only [lcb_apply] using
        (aemeasurable_sampleMean_prefix hmeas_obs le_rfl).sub_const (hoeffdingRadius σ rMax δ)
    exact hlcb_meas.nullMeasurable measurableSet_Iio
  have hmean_le : ∀ s : Fin rMax, P.real (badMean s) ≤ (δ / (rMax : ℝ)) / 2 := fun s ↦ by
    dsimp only [badMean]; split_ifs with hs
    · let f : Fin (s.1 + 1) → Fin rMax := fun i ↦ ⟨i.1, by omega⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hs_bound : 2 * σ ^ 2 / (topLevelCertGap φ ε b) ^ 2 *
          Real.log (2 / (δ / (rMax : ℝ))) ≤ (s.1 + 1 : ℕ) := by
        rw [show (2 : ℝ) / (δ / (rMax : ℝ)) = 2 * (rMax : ℝ) / δ by
          field_simp [hδ₀.ne', hrMax_pos.ne']]
        exact hr₀_bound.trans (by exact_mod_cast hs)
      exact (prop_rep_threshold_decision (Nat.le_add_left 1 s.1) hσ hσSq hgap
        (div_pos hδ₀ hrMax_pos) (hIndep.precomp hf_inj) (fun i ↦ hSub (f i)) hs_bound).1 hopt
    · rw [measureReal_empty]; positivity
  have hlcb_le : P.real badLcb ≤ δ / 2 :=
    (prop_rep_lcb_certify hrMax1 hσ hσSq hgap hδ₀ hδ₁ hIndep hSub).2 hopt hcap
  have hu : P.real (⋃ s : Fin rMax, badMean s) ≤ δ / 2 :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun s _ ↦ hmean_le s).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hrMax_pos.ne']))
  have hbad_le : P.real bad ≤ δ := (measureReal_union_le _ _).trans (by linarith)
  have hsum_prob := measureReal_add_compl_eq_one (s := bad)
    ((NullMeasurableSet.iUnion hnull_mean).union hnull_lcb)
  refine (by linarith : 1 - δ ≤ P.real badᶜ).trans (measureReal_mono fun ω hω ↦ ?_)
  have hmean_good : ∀ m : ℕ, (r₀ : ℕ) ≤ m → m ≤ rMax →
      τ ≤ sampleMean (fun i : Fin m ↦ obs b i.1 ω) := fun m hmr0 hmle ↦ by
    have hm1 : 1 ≤ m := (Nat.succ_le_of_lt r₀.pos).trans hmr0
    let s : Fin rMax := ⟨m - 1, by omega⟩
    have hs_r0 : (r₀ : ℕ) ≤ s.1 + 1 := by dsimp [s]; omega
    have hn : ¬ sampleMean (fun i : Fin (s.1 + 1) ↦ obs b i.1 ω) < τ := fun hlt ↦
      hω (Set.mem_union_left _ (Set.mem_iUnion.mpr
        ⟨s, by dsimp only [badMean]; simp only [hs_r0, ↓reduceIte]; exact hlt⟩))
    have hs_eq : s.1 + 1 = m := by dsimp [s]; omega
    have hge := le_of_not_gt hn
    generalize s.1 + 1 = m' at hs_eq hge; subst hs_eq; exact hge
  have hlcb_good : τ ≤ lcb σ δ (fun i : Fin rMax ↦ obs b i.1 ω) :=
    le_of_not_gt fun hl ↦ hω (Set.mem_union_right _ hl)
  let C₀ := remsgsInitCache P₀ r₀ (fun x i ↦ obs x i ω)
  have hinit := remsgsInitCache_inv P₀ r₀ (fun x i ↦ obs x i ω)
  have hb_eq : remsgsIncumbent P₀ C₀ = b :=
    Finset.mem_singleton.mp (by simpa [P₀] using remsgsIncumbent_mem P₀ C₀)
  have hcert : τ ≤ cacheLcbAt (remsgsCertifyLoop φ ε σ δ rMax b
      (fun i ↦ obs b i ω) C₀) σ δ b := by
    have hC₀_b := hinit.1 b (by simp [P₀])
    rw [remsgsCertifyLoop]
    exact remsgsCertifyAux_certifies_of_mean_and_lcb φ ε σ δ rMax (r₀ : ℕ) b
      (fun i ↦ obs b i ω) hmean_good (fun _ ↦ hlcb_good) (rMax - (C₀ b).2) C₀ hC₀_b.2
      hC₀_b.1.ge (by rw [hC₀_b.1]; omega) (hinit.2.2.1 b)
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  change remsgsRun φ ε σ δ rMax r₀ (fun x i ↦ obs x i ω) (fun t ↦ prop t ω) T'.succ P₀ C₀ =
    some b
  dsimp only [remsgsRun, remsgsRoundStep]
  rw [hb_eq, ite_eq_left_of_eq_true _ _ (eq_true hcert)]

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma noisy_delta_div_bounds {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {B : ℕ} (hB : 1 ≤ B) :
    0 < δ / (B : ℝ) ∧ δ / (B : ℝ) ≤ 1 ∧ 0 < Real.log (2 / (δ / (B : ℝ))) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hδ'0 : 0 < δ / (B : ℝ) := div_pos hδ₀ hB_pos
  have hδ'1 : δ / (B : ℝ) ≤ 1 := (div_le_self hδ₀.le hB1).trans hδ₁
  have hlog : 0 < Real.log (2 / (δ / (B : ℝ))) :=
    Real.log_pos (by rw [lt_div_iff₀ hδ'0]; linarith)
  exact ⟨hδ'0, hδ'1, hlog⟩

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma mom_k_bounds {δ' : ℝ} (hlog_pos : 0 < Real.log (2 / δ')) :
    let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
    (1 ≤ K ∧ 8 * Real.log (2 / δ') ≤ (K : ℝ)) ∧ (K : ℝ) ≤ 8 * Real.log (2 / δ') + 1 := by
  let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
  have h1 : 1 ≤ K := le_max_left 1 _
  have h2 : 8 * Real.log (2 / δ') ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have heq : K = Nat.ceil (8 * Real.log (2 / δ')) :=
    max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
  have h3 : (K : ℝ) ≤ 8 * Real.log (2 / δ') + 1 := by
    rw [heq]; exact (Nat.ceil_lt_add_one (by positivity)).le
  exact ⟨⟨h1, h2⟩, h3⟩

private lemma singleEscapeProb_pos_mem_Ico (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) {k : Fin (numLevels φ)}
    (hk : k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε)) :
    0 < singleEscapeProb φ ε Gseq k := by
  classical
  rw [Finset.mem_Ico] at hk
  exact singleEscapeProb_pos φ hε Gseq hpos hk.2 (exists_population_at_level_of_le φ ε hk.1 hk.2.le)

private lemma replicatedEvalBound_sojourn_le [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) (r₀ : ℕ) (r : Fin (numLevels φ) → ℕ) :
    (N * r₀ : ℕ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), (r k : ℝ) *
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ)
          ∂(adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel) ≤
      replicatedEvalBound N r₀ (Finset.Ico (level φ ε P₀) (targetLevel φ ε)) r
        (singleEscapeProb φ ε Gseq) := by
  rw [replicatedEvalBound]
  refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
  have hsoj := adaptivePathLaw_single_sojourn_le φ hε P₀ Gseq sel hsel hpos hk
  exact (mul_le_mul_of_nonneg_left hsoj (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _)

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma measureReal_iUnion_fin_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ} (hB : 1 ≤ B) {δ : ℝ} (E : Fin B → Set Ω)
    (hbound : ∀ j : Fin B, P.real (E j) ≤ (δ / (B : ℝ)) / 2) :
    P.real (⋃ j : Fin B, E j) ≤ δ / 2 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  calc P.real (⋃ j : Fin B, E j)
      ≤ ∑ j : Fin B, P.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin B, ((δ / (B : ℝ)) / 2) := Finset.sum_le_sum fun j _ ↦ hbound j
    _ = δ / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hB_pos.ne']

/-- Heavy-tailed price of noise under finite variance (`\label{rem:heavy}`, case (b)):
under `0 < σ`, `0 < δ ≤ 1`, and finite-variance noisy oracles
(`prop_heavy_finiteVariance_totalQueries`), median-of-means preserves the
$\sigma^2 \Delta_k^{-2} \ln(2 / \delta')$ scaling across transient levels with closed-loop expected
evaluation bound `replicatedEvalBound` and joint $B$-decision error $\le \delta / 2$. -/
theorem price_of_noise_finiteVariance_mom [DecidableEq X] (φ : X → ℝ) {ε α σ δ : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (P₀ : Population X N)
    (Gseq : ℕ → Population X N → PMF X) (sel : Population X N → (Fin 1 → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t P, HasUniformFloor α (Gseq t P))
    (r₀ B : ℕ) (hB : 1 ≤ B) (Δ : Fin (numLevels φ) → ℝ)
    (hΔ : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 0 < Δ k) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    let δ' : ℝ := δ / (B : ℝ)
    let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
    let b : Fin (numLevels φ) → ℕ := fun k ↦ max 1 (Nat.ceil (4 * σ ^ 2 / (Δ k) ^ 2))
    let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
    let μ_sel := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel
    (1 ≤ K ∧ 8 * Real.log (2 / δ') ≤ (K : ℝ)) ∧
    (∀ k ∈ s, 1 ≤ b k ∧ 4 * σ ^ 2 / (Δ k) ^ 2 ≤ (b k : ℝ)) ∧
    ((N * r₀ : ℕ) + ∑ k ∈ s, ((K * b k : ℕ) : ℝ) *
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ_sel ≤
      replicatedEvalBound N r₀ s (fun k ↦ K * b k) q) ∧
    (replicatedEvalBound N r₀ s (fun k ↦ K * b k) q ≤
      (N * r₀ : ℕ) + ∑ k ∈ s, (8 * Real.log (2 / δ') + 1) * (4 * σ ^ 2 / (Δ k) ^ 2 + 1) / q k) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (kIdx : Fin B → Fin (numLevels φ)), (∀ j, kIdx j ∈ s) →
        ∀ (xJ : Fin B → X) (Y : ∀ j : Fin B, Fin (K * b (kIdx j)) → Ω → ℝ),
        (∀ j, iIndepFun (Y j) P) → (∀ j q_i, MemLp (Y j q_i) 2 P) →
        (∀ j q_i, P[Y j q_i] = φ (xJ j)) → (∀ j q_i, Var[Y j q_i; P] ≤ σ ^ 2) →
      ∃ (K_j : Fin B → ℕ) (b_j : Fin B → ℕ) (_ : ∀ j, NeZero (K_j j))
        (_ : ∀ j, NeZero (b_j j)) (hKb : ∀ j, K_j j * b_j j ≤ K * b (kIdx j)),
      P.real (⋃ j : Fin B, {ω | Δ (kIdx j) <
          |medianOfMeans (blockSelect (hKb j) (fun q_i ↦ Y j q_i ω)) - φ (xJ j)|}) ≤ δ / 2 := by
  dsimp only
  let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
  let δ' : ℝ := δ / (B : ℝ)
  let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
  let b : Fin (numLevels φ) → ℕ := fun k ↦ max 1 (Nat.ceil (4 * σ ^ 2 / (Δ k) ^ 2))
  let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
  obtain ⟨hδ'0, hδ'1, hlog_pos⟩ := noisy_delta_div_bounds hδ₀ hδ₁ hB
  obtain ⟨hK_bnds, hK_le⟩ := mom_k_bounds hlog_pos
  have hq_pos : ∀ k ∈ s, 0 < q k := fun _ hk ↦ singleEscapeProb_pos_mem_Ico φ hε P₀ Gseq hpos hk
  refine ⟨hK_bnds,
    fun k _ ↦ ⟨le_max_left 1 _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩,
    replicatedEvalBound_sojourn_le φ hε P₀ Gseq sel hsel hpos r₀ (fun k ↦ K * b k), ?_,
    fun P kIdx hkIdx xJ Y hIndep hLp hMean hVar ↦ ?_⟩
  · rw [replicatedEvalBound]
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    have hb_eq : b k = Nat.ceil (4 * σ ^ 2 / (Δ k) ^ 2) := by
      have hp : 0 < 4 * σ ^ 2 / (Δ k) ^ 2 := by have := hΔ k hk; positivity
      exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp).ne')
    have hb_le : (b k : ℝ) ≤ 4 * σ ^ 2 / (Δ k) ^ 2 + 1 := by
      rw [hb_eq]; have := hΔ k hk; exact (Nat.ceil_lt_add_one (by positivity)).le
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul hK_le hb_le (Nat.cast_nonneg _) (by positivity))
      (hq_pos k hk).le
  · have hstep : ∀ j : Fin B, ∃ (Kj bj : ℕ) (hKj : NeZero Kj) (hbj : NeZero bj)
        (hKb : Kj * bj ≤ K * b (kIdx j)),
        P.real {ω | Δ (kIdx j) <
          |medianOfMeans (blockSelect hKb (fun q_i ↦ Y j q_i ω)) - φ (xJ j)|} ≤ δ' / 2 :=
      fun j ↦ by
      obtain ⟨Kj, bj, hKj, hbj, hKb, _, _, hbd⟩ := prop_heavy_finiteVariance_totalQueries hσ
        (hΔ (kIdx j) (hkIdx j)) hδ'0 hδ'1 (hIndep j) (hLp j) (hMean j) (hVar j)
        (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
      exact ⟨Kj, bj, hKj, hbj, hKb, hbd⟩
    choose K_j b_j hK_ne hb_ne hKb hbound using hstep
    exact ⟨K_j, b_j, hK_ne, hb_ne, hKb, measureReal_iUnion_fin_half_le hB _ hbound⟩

/-- Heavy-tailed price of noise under finite $(1 + \alpha)$-moment (`\label{rem:heavy}`, case (c)):
with `0 < α < 1`, `0 < ν`, and `0 < δ ≤ 1`, median-of-means degrades block-size scaling from
$\Delta_k^{-2}$ to $(\nu \Delta_k^{-(1 + \alpha)})^{1 / \alpha}$, coupling closed-loop
`levelSojourn` / `replicatedEvalBound` to `prop_heavy_fractionalMoment_totalQueries`. -/
theorem price_of_noise_fractionalMoment [DecidableEq X] (φ : X → ℝ) {ε αFloor α ν δ : ℝ}
    (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t P, HasUniformFloor αFloor (Gseq t P))
    (r₀ B : ℕ) (hB : 1 ≤ B) (Δ : Fin (numLevels φ) → ℝ)
    (hΔ : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 0 < Δ k) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    let δ' : ℝ := δ / (B : ℝ)
    let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
    let b : Fin (numLevels φ) → ℕ :=
      fun k ↦ max 1 (Nat.ceil ((8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α)))
    let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
    let μ_sel := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel
    (∀ k ∈ s, 1 ≤ b k ∧ (8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α) ≤ (b k : ℝ)) ∧
    ((N * r₀ : ℕ) + ∑ k ∈ s, ((K * b k : ℕ) : ℝ) *
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ_sel ≤
      replicatedEvalBound N r₀ s (fun k ↦ K * b k) q) ∧
    (replicatedEvalBound N r₀ s (fun k ↦ K * b k) q ≤
      (N * r₀ : ℕ) + ∑ k ∈ s, (8 * Real.log (2 / δ') + 1) *
        ((8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α) + 1) / q k) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (kIdx : Fin B → Fin (numLevels φ)), (∀ j, kIdx j ∈ s) →
        ∀ (xJ : Fin B → X) (Y : ∀ j : Fin B, Fin (K * b (kIdx j)) → Ω → ℝ),
        (∀ j, iIndepFun (Y j) P) → (∀ j q_i, AEMeasurable (Y j q_i) P) →
        (∀ j q_i, Integrable (fun ω ↦ |Y j q_i ω - φ (xJ j)| ^ (1 + α)) P) →
        (∀ j q_i, P[Y j q_i] = φ (xJ j)) →
        (∀ j q_i, ∫ ω, |Y j q_i ω - φ (xJ j)| ^ (1 + α) ∂P ≤ ν) →
      ∃ (K_j : Fin B → ℕ) (b_j : Fin B → ℕ) (_ : ∀ j, NeZero (K_j j))
        (_ : ∀ j, NeZero (b_j j)) (hKb : ∀ j, K_j j * b_j j ≤ K * b (kIdx j)),
      P.real (⋃ j : Fin B, {ω | Δ (kIdx j) <
          |medianOfMeans (blockSelect (hKb j) (fun q_i ↦ Y j q_i ω)) - φ (xJ j)|}) ≤ δ / 2 := by
  dsimp only
  let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
  let δ' : ℝ := δ / (B : ℝ)
  let K : ℕ := max 1 (Nat.ceil (8 * Real.log (2 / δ')))
  let b : Fin (numLevels φ) → ℕ :=
    fun k ↦ max 1 (Nat.ceil ((8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α)))
  let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
  obtain ⟨hδ'0, hδ'1, hlog_pos⟩ := noisy_delta_div_bounds hδ₀ hδ₁ hB
  obtain ⟨_, hK_le⟩ := mom_k_bounds hlog_pos
  have hq_pos : ∀ k ∈ s, 0 < q k := fun _ hk ↦ singleEscapeProb_pos_mem_Ico φ hε P₀ Gseq hpos hk
  refine ⟨fun k _ ↦ ⟨le_max_left 1 _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩,
    replicatedEvalBound_sojourn_le φ hε P₀ Gseq sel hsel hpos r₀ (fun k ↦ K * b k), ?_,
    fun P kIdx hkIdx xJ Y hIndep hMeas hInt hMean hMom ↦ ?_⟩
  · rw [replicatedEvalBound]
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    have hΔk := hΔ k hk
    have hp : 0 < (8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
    have hb_eq : b k = Nat.ceil ((8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α)) :=
      max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hp).ne')
    have hb_le : (b k : ℝ) ≤ (8 * ν / (Δ k) ^ (1 + α)) ^ (1 / α) + 1 := by
      rw [hb_eq]; exact (Nat.ceil_lt_add_one hp.le).le
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul hK_le hb_le (Nat.cast_nonneg _) (by positivity))
      (hq_pos k hk).le
  · have hstep : ∀ j : Fin B, ∃ (Kj bj : ℕ) (hKj : NeZero Kj) (hbj : NeZero bj)
        (hKb : Kj * bj ≤ K * b (kIdx j)),
        P.real {ω | Δ (kIdx j) <
          |medianOfMeans (blockSelect hKb (fun q_i ↦ Y j q_i ω)) - φ (xJ j)|} ≤ δ' / 2 :=
      fun j ↦ by
      have hΔj := hΔ (kIdx j) (hkIdx j)
      obtain ⟨Kj, bj, hKj, hbj, hKb, _, _, hbd⟩ := prop_heavy_fractionalMoment_totalQueries hα₀ hα₁
        hν hΔj hδ'0 hδ'1 (hIndep j) (hMeas j) (hInt j) (hMean j) (hMom j)
        (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
      exact ⟨Kj, bj, hKj, hbj, hKb, hbd⟩
    choose K_j b_j hK_ne hb_ne hKb hbound using hstep
    exact ⟨K_j, b_j, hK_ne, hb_ne, hKb, measureReal_iUnion_fin_half_le hB _ hbound⟩

/-- Distribution-free sign-test price of noise (`\label{rem:heavy}`, case (d)): with
`1 / 2 < pGap k ≤ 1` (`0 < δ ≤ 1`), replaces metric gap $\Delta_k$ by probability margin
$p_k - 1 / 2$, coupling `replicatedEvalBound` / `levelSojourn` directly to `prop_heavy_signTest`.
-/
theorem price_of_noise_signTest [DecidableEq X] (φ : X → ℝ) {ε α δ : ℝ} (hε : 0 ≤ ε)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) (r₀ B : ℕ) (hB : 1 ≤ B)
    (Δ pGap : Fin (numLevels φ) → ℝ)
    (hp : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), 1 / 2 < pGap k ∧ pGap k ≤ 1) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    let δ' : ℝ := δ / (B : ℝ)
    let r : Fin (numLevels φ) → ℕ :=
      fun k ↦ Nat.ceil (Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2))
    let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
    let μ_sel := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) 1 sel
    (∀ k ∈ s, 1 ≤ r k ∧ Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2) ≤ (r k : ℝ)) ∧
    ((N * r₀ : ℕ) + ∑ k ∈ s, (r k : ℝ) *
        ∫ ω, ((levelSojourn φ ε (fun t ω ↦ ω t) k.1 ω).toNat : ℝ) ∂μ_sel ≤
      replicatedEvalBound N r₀ s r q) ∧
    (replicatedEvalBound N r₀ s r q ≤
      (N * r₀ : ℕ) + ∑ k ∈ s, (Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2) + 1) / q k) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (kIdx : Fin B → Fin (numLevels φ)), (∀ j, kIdx j ∈ s) →
        ∀ (xJ : Fin B → X) (ξ : ∀ j : Fin B, Fin (r (kIdx j)) → Ω → ℝ),
        (∀ j, iIndepFun (ξ j) P) → (∀ j i, AEMeasurable (ξ j i) P) →
        (∀ j i, Measure.map (ξ j i) P = Measure.map (-ξ j i) P) →
        (∀ j i, pGap (kIdx j) ≤ P.real {ω | ξ j i ω < Δ (kIdx j)}) →
        (∀ j, φ (xJ j) ≤ (optimalFitness φ - ε) - Δ (kIdx j)) →
      P.real (⋃ j : Fin B, {ω | ((r (kIdx j) : ℝ) / 2) <
          (signExceedCount (optimalFitness φ - ε)
            (fun i ↦ φ (xJ j) + ξ j i ω) : ℝ)}) ≤ δ / 2 := by
  dsimp only
  let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
  let δ' : ℝ := δ / (B : ℝ)
  let r : Fin (numLevels φ) → ℕ :=
    fun k ↦ Nat.ceil (Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2))
  let q : Fin (numLevels φ) → ℝ := singleEscapeProb φ ε Gseq
  obtain ⟨hδ'0, _, hlog_pos⟩ := noisy_delta_div_bounds hδ₀ hδ₁ hB
  have hr_bnds : ∀ k ∈ s, 1 ≤ r k ∧
      Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2) ≤ (r k : ℝ) := fun k hk ↦ by
    have hsub : 0 < pGap k - 1 / 2 := sub_pos.mpr (hp k hk).1
    have hf_pos : 0 < Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2) := by positivity
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hf_pos).ne', Nat.le_ceil _⟩
  have hq_pos : ∀ k ∈ s, 0 < q k := fun _ hk ↦ singleEscapeProb_pos_mem_Ico φ hε P₀ Gseq hpos hk
  refine ⟨hr_bnds, replicatedEvalBound_sojourn_le φ hε P₀ Gseq sel hsel hpos r₀ r, ?_,
    fun P kIdx hkIdx xJ ξ hIndep hMeas hSymm hpG hbelow ↦ ?_⟩
  · rw [replicatedEvalBound]
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    have hsub : 0 < pGap k - 1 / 2 := sub_pos.mpr (hp k hk).1
    have hf_nn : 0 ≤ Real.log (2 / δ') / (2 * (pGap k - 1 / 2) ^ 2) := by positivity
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hf_nn).le (hq_pos k hk).le
  · exact measureReal_iUnion_fin_half_le hB _ fun j ↦
      (prop_heavy_signTest (hr_bnds (kIdx j) (hkIdx j)).1 (hp (kIdx j) (hkIdx j)).1 hδ'0
        (hIndep j) (hMeas j) (hSymm j) (hpG j) (hr_bnds (kIdx j) (hkIdx j)).2).2
        (hbelow j)

/-! #### Robust scale (`IQR`, `MAD`), tail diagnostic, and quantile fitness -/

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Interquartile range $\mathrm{IQR}(\mu) = Q_\mu(3/4) - Q_\mu(1/4)$ (`\label{rem:heavy}`,
l. 2400). -/
noncomputable def iqr (μ : Measure ℝ) : ℝ :=
  μ.quantile (3 / 4) - μ.quantile (1 / 4)

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Median absolute deviation $\mathrm{MAD}(\mu) = Q_{|\cdot - Q_\mu(1/2)|}(1/2)$
(`\label{rem:heavy}`, l. 2400). -/
noncomputable def mad (μ : Measure ℝ) : ℝ :=
  (μ.map fun x ↦ |x - μ.quantile (1 / 2)|).quantile (1 / 2)

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Heavy-tail diagnostic ratio $\mathrm{SD} / (1.48 \, \mathrm{MAD})$ (`\label{rem:heavy}`,
l. 2402). -/
noncomputable def heavyTailRatio (sdEst madEst : ℝ) : ℝ :=
  sdEst / ((1.48 : ℝ) * madEst)

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Positive affine scale equivariance of `iqr`: $\mathrm{IQR}(a + c X) = c\,\mathrm{IQR}(X)$ for
$c > 0$. -/
theorem iqr_map_affine_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {c : ℝ} (hc : 0 < c) :
    iqr (μ.map fun x ↦ a + c * x) = c * iqr μ := by
  rw [iqr, iqr, TauCeti.Probability.quantile_map_affine_pos hc (by norm_num) (by norm_num),
    TauCeti.Probability.quantile_map_affine_pos hc (by norm_num) (by norm_num)]
  ring

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Positive affine scale equivariance of `mad`: $\mathrm{MAD}(a + c X) = c\,\mathrm{MAD}(X)$ for
$c > 0$. -/
theorem mad_map_affine_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {c : ℝ} (hc : 0 < c) :
    mad (μ.map fun x ↦ a + c * x) = c * mad μ := by
  have hm1 : Measurable (fun x : ℝ ↦ a + c * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hma : Measurable (fun y : ℝ ↦ |y - (μ.map fun x ↦ a + c * x).quantile (1 / 2)|) :=
    continuous_abs.measurable.comp (measurable_id.sub_const _)
  have hmb : Measurable (fun x : ℝ ↦ |x - μ.quantile (1 / 2)|) :=
    continuous_abs.measurable.comp (measurable_id.sub_const _)
  have hm0 : Measurable (fun u : ℝ ↦ 0 + c * u) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hmed : (μ.map fun x ↦ a + c * x).quantile (1 / 2) = a + c * μ.quantile (1 / 2) :=
    TauCeti.Probability.quantile_map_affine_pos hc (by norm_num) (by norm_num)
  have hmap_abs : (μ.map fun x ↦ a + c * x).map
        (fun y ↦ |y - (μ.map fun x ↦ a + c * x).quantile (1 / 2)|) =
      (μ.map fun x ↦ |x - μ.quantile (1 / 2)|).map (fun u ↦ 0 + c * u) := by
    rw [Measure.map_map hma hm1, Measure.map_map hm0 hmb]
    congr 1; ext x; dsimp only [Function.comp_apply]; rw [hmed]
    have heq : |(a + c * x) - (a + c * μ.quantile (1 / 2))| =
        0 + c * |x - μ.quantile (1 / 2)| := by
      rw [zero_add, show (a + c * x) - (a + c * μ.quantile (1 / 2)) =
          c * (x - μ.quantile (1 / 2)) by ring, abs_mul, abs_of_pos hc]
    exact heq
  have hprob_abs : IsProbabilityMeasure (μ.map fun x ↦ |x - μ.quantile (1 / 2)|) := ⟨by
    rw [Measure.map_apply hmb MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [mad, hmap_abs, TauCeti.Probability.quantile_map_affine_pos hc (by norm_num) (by norm_num),
    zero_add, mad]

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Scale-and-location invariance of `heavyTailRatio` (`SD / (1.48 * MAD)`). -/
theorem heavyTailRatio_map_affine_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (sd : ℝ) (a : ℝ)
    {c : ℝ} (hc : 0 < c) :
    heavyTailRatio (c * sd) (mad (μ.map fun x ↦ a + c * x)) = heavyTailRatio sd (mad μ) := by
  rw [heavyTailRatio, mad_map_affine_pos μ a hc, heavyTailRatio]
  field_simp [hc.ne']

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Gaussian interquartile range scales linearly with standard deviation:
$\mathrm{IQR}(\mathcal{N}(m, v)) = \sqrt{v}\,\mathrm{IQR}(\mathcal{N}(0, 1))$. -/
theorem iqr_gaussianReal (m : ℝ) (v : ℝ≥0) :
    iqr (gaussianReal m v) = √(v : ℝ) * iqr (gaussianReal 0 1) := by
  rw [iqr, iqr,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul m v ⟨by norm_num, by norm_num⟩,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul m v ⟨by norm_num, by norm_num⟩]
  ring

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Additive-noise translation equivariance (`\label{rem:heavy}`, ll. 2404–2408): under i.i.d.
additive asymmetric noise `noiseLaw` (`scoreLaw x = noiseLaw.map (fun ξ ↦ φ x + ξ)`), the
$\tau$-quantile objective (`MeasureTheory.Measure.quantile` from `TauCeti.Probability.Quantile`)
shifts uniformly by `noiseLaw.quantile τ` and preserves true fitness ranking. -/
theorem quantile_add_noise_eq (φ : X → ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (x : X) :
    (noiseLaw.map (fun ξ ↦ φ x + ξ)).quantile τ = φ x + noiseLaw.quantile τ := by
  simpa only [one_mul] using
    TauCeti.Probability.quantile_map_affine_pos (μ := noiseLaw) (a := φ x) (b := 1)
      one_pos hτ₀ hτ₁

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Ranking preservation for the $\tau$-quantile objective under additive i.i.d. asymmetric noise
(`\label{rem:heavy}`, ll. 2404–2408). -/
theorem quantile_add_noise_le_iff (φ : X → ℝ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (x y : X) :
    (noiseLaw.map (fun ξ ↦ φ x + ξ)).quantile τ ≤ (noiseLaw.map (fun ξ ↦ φ y + ξ)).quantile τ ↔
      φ x ≤ φ y := by
  rw [quantile_add_noise_eq φ noiseLaw hτ₀ hτ₁ x, quantile_add_noise_eq φ noiseLaw hτ₀ hτ₁ y]
  exact add_le_add_iff_right (noiseLaw.quantile τ)

/-- Quantile-objective reduction (`\label{rem:heavy}`, ll. 2404–2408): taking the canonical
`TauCeti.Probability.Quantile` objective `fun x ↦ (scoreLaw x).quantile τ` (`0 < τ < 1`,
`IsProbabilityMeasure (scoreLaw x)`) directly instantiates the fitness-level partition, absorbing
hitting time, almost-sure convergence (`base_conv_static`), and layered hitting-time bound
(`base_htb_static`). -/
theorem quantile_objective_conv_and_htb [DecidableEq X] (scoreLaw : X → Measure ℝ)
    [∀ x, IsProbabilityMeasure (scoreLaw x)] {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    (G : Population X N → PMF X) (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN (fun x ↦ (scoreLaw x).quantile τ) P c (sel P c))
    (hpos : ∀ P, HasUniformFloor α (G P)) :
    let φτ : X → ℝ := fun x ↦ (scoreLaw x).quantile τ
    let μ := staticChainLaw (Measure.dirac P₀) G M sel
    (∀ x, (scoreLaw x).real (Set.Iio (φτ x)) ≤ τ ∧ τ ≤ cdf (scoreLaw x) (φτ x)) ∧
    (∀ᵐ ω ∂μ, hittingTime φτ ε (fun t ω ↦ ω t) ω < ⊤) ∧
    (∫ ω, (ENat.toNat (hittingTime φτ ε (fun t ω ↦ ω t) ω) : ℝ) ∂μ ≤
      ∑ k ∈ Finset.Ico (level φτ ε P₀) (targetLevel φτ ε),
        1 / batchEscapeProb (staticSingleEscapeProb φτ ε G k) M) := by
  dsimp only
  exact ⟨fun x ↦ ⟨Measure.measureReal_Iio_quantile_le (scoreLaw x) hτ₀,
      Measure.le_cdf_quantile (scoreLaw x) hτ₁⟩,
    (base_conv_static (fun x ↦ (scoreLaw x).quantile τ) hε hM (Measure.dirac P₀) G sel hsel
      hpos).2.2.2.1,
    base_htb_static (fun x ↦ (scoreLaw x).quantile τ) hε hM P₀ G sel hsel hpos⟩

end NoisyClosedLoop

end Papers.arxiv_2607_22211
