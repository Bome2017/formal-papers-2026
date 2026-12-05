module

/- Source paper attribution (adapted work):
   Adapted from Ramírez-González J. H., Prates Machado Fabio (https://arxiv.org/abs/2606.11068);
   copyright (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2606.11068/README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import Papers.arxiv_2606_11068.Activation

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Independence.InfinitePi

/-!
# Extinction and Survival Comparison Criterion for the Frog Model on $\mathbb{Z}$

This module proves the one-dimensional percolation comparison criterion for the frog model on
$\mathbb{Z}$ with random discrete Weibull lifetimes and nearest-neighbour random walks.

## Main declarations

- `Papers.«arxiv-2606.11068».probDispStar_le_tailG`,
  `Papers.«arxiv-2606.11068».probDispRight_le_tailG`,
  `Papers.«arxiv-2606.11068».probDispLeft_le_tailG`,
  `Papers.«arxiv-2606.11068».probDispStar_one_lt_one`,
  `Papers.«arxiv-2606.11068».tendsto_tailG_atTop_zero`,
  `Papers.«arxiv-2606.11068».tendsto_probDispRight_atTop_zero`: displacement-tail bounds
  by $G(n)$, strict sub-unit tail at $n = 1$, and decay to $0$.
- `Papers.«arxiv-2606.11068».siteLaw_exists_dispStar_ge`,
  `Papers.«arxiv-2606.11068».siteLaw_exists_dispStar_ge_le`,
  `Papers.«arxiv-2606.11068».siteLaw_exists_dispStar_ge_lt_one`,
  `Papers.«arxiv-2606.11068».siteLaw_exists_dispRight_ge`,
  `Papers.«arxiv-2606.11068».siteLaw_exists_dispRight_ge_le`,
  `Papers.«arxiv-2606.11068».siteLaw_exists_dispRight_ge_lt_one`: exact formulas and
  bounds for single-site exceedance probabilities.
- `Papers.«arxiv-2606.11068».frogDiesOut_ae_of_limsup_dispStar_lt`: almost-sure
  extinction when $\mathbb{E}[\eta] < \infty$ and
  $\limsup_{n \to \infty} n\,\mathbb{P}(D^* \ge n) < (2\mathbb{E}[\eta])^{-1}$.
- `Papers.«arxiv-2606.11068».frogSurvivesRight_pos_of_liminf_dispRight_gt`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_liminf_dispRight_gt`,
  `Papers.«arxiv-2606.11068».frogSurvivesLeft_pos_of_liminf_dispLeft_gt`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_liminf_dispLeft_gt`,
  `Papers.«arxiv-2606.11068».frogSurvives_pos_of_criterion`: directional and overall
  positive-probability survival under the $\liminf$ comparison criterion (including
  $\mathbb{E}[\eta] = \infty$).

## Source correspondence

Corresponds to Proposition `\ref{prop:frog-criterion}` in Section `\ref{sec:model}` of
`drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Single-Particle and Single-Site Exceedance Bounds -/

private lemma ae_step_particleLaw {f_π : ℝ → ℝ} {r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ᵐ q ∂(particleLaw f_π r), ∀ j : ℕ, q.2 j = 1 ∨ q.2 j = -1 := by
  have : IsProbabilityMeasure (lifeLaw f_π) := isProbabilityMeasure_lifeLaw hf_nn hf_int
  have : IsProbabilityMeasure (walkLaw r) := isProbabilityMeasure_walkLaw hr0 hr1
  have hmp : MeasurePreserving (Prod.snd : ParticleEnv → ℕ → ℤ)
      (particleLaw f_π r) (walkLaw r) := by
    rw [particleLaw_eq_prod]; exact measurePreserving_snd
  exact hmp.quasiMeasurePreserving.ae (ae_step_walkLaw hr0 hr1)

/-- For any $n \in \mathbb{N}$, the two-sided maximal displacement tail is bounded by the
marginal lifetime tail: $\mathbb{P}(D^* \ge n) \le G(n)$. -/
lemma probDispStar_le_tailG {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispStar f_π γ r n ≤ ENNReal.ofReal (tailG f_π γ n) := by
  rw [probDispStar_def, ← particleLaw_weibullLife_ge hγ hf_nn hf_int hr0 hr1 n]
  refine measure_mono_ae ?_
  filter_upwards [ae_step_particleLaw hf_nn hf_int hr0 hr1] with q hstep hq
  exact hq.trans (dispStar_le_life hstep (weibullLife γ q.1.1 q.1.2))

/-- Rightward maximal displacement tail is bounded by two-sided displacement tail. -/
lemma probDispRight_le_probDispStar (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) :
    probDispRight f_π γ r n ≤ probDispStar f_π γ r n := by
  rw [probDispRight_def, probDispStar_def]
  exact measure_mono fun q (hq : n ≤ dispRight _ _) ↦ hq.trans (dispStar_def _ _ ▸ le_max_left _ _)

/-- Leftward maximal displacement tail is bounded by two-sided displacement tail. -/
lemma probDispLeft_le_probDispStar (f_π : ℝ → ℝ) (γ r : ℝ) (n : ℕ) :
    probDispLeft f_π γ r n ≤ probDispStar f_π γ r n := by
  rw [probDispLeft_def, probDispStar_def]
  exact measure_mono fun q (hq : n ≤ dispLeft _ _) ↦ hq.trans (dispStar_def _ _ ▸ le_max_right _ _)

/-- Rightward maximal displacement tail is bounded by the marginal lifetime tail $G(n)$. -/
lemma probDispRight_le_tailG {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispRight f_π γ r n ≤ ENNReal.ofReal (tailG f_π γ n) :=
  (probDispRight_le_probDispStar f_π γ r n).trans
    (probDispStar_le_tailG hf_nn hf_int hγ hr0 hr1 n)

/-- Leftward maximal displacement tail is bounded by the marginal lifetime tail $G(n)$. -/
lemma probDispLeft_le_tailG {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    probDispLeft f_π γ r n ≤ ENNReal.ofReal (tailG f_π γ n) :=
  (probDispLeft_le_probDispStar f_π γ r n).trans
    (probDispStar_le_tailG hf_nn hf_int hγ hr0 hr1 n)

/-- `probDispStar f_π γ r` is antitone on $\mathbb{N}$. -/
lemma probDispStar_antitone (f_π : ℝ → ℝ) (γ r : ℝ) : Antitone (probDispStar f_π γ r) := by
  intro m n hmn; rw [probDispStar_def, probDispStar_def]; exact measure_mono fun _ hq ↦ hmn.trans hq

/-- `probDispRight f_π γ r` is antitone on $\mathbb{N}$. -/
lemma probDispRight_antitone (f_π : ℝ → ℝ) (γ r : ℝ) : Antitone (probDispRight f_π γ r) := by
  intro m n hmn; rw [probDispRight_def, probDispRight_def]
  exact measure_mono fun _ hq ↦ hmn.trans hq

/-- Strict inequality $\mathbb{P}(D^* \ge 1) < 1$ under probability density hypotheses. -/
lemma probDispStar_one_lt_one {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    probDispStar f_π γ r 1 < 1 :=
  (probDispStar_le_tailG hf_nn hf_int hγ hr0 hr1 1).trans_lt
    (ENNReal.ofReal_lt_one.mpr (tailG_one_lt_one γ hf_nn hf_int))

/-- The marginal lifetime tail satisfies $G(n) \to 0$ as $n \to \infty$. -/
lemma tendsto_tailG_atTop_zero {f_π : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) :
    Tendsto (tailG f_π γ) atTop (𝓝 0) := by
  have hfun : tailG f_π γ = fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, u ^ ((n : ℝ) ^ γ) * f_π u :=
    funext (tailG_def f_π γ)
  rw [hfun]
  have hf_on := integrableOn_of_integral_eq_one hf_int
  have hlim : Tendsto (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, u ^ ((n : ℝ) ^ γ) * f_π u)
      atTop (𝓝 (∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖f_π u‖)
      (fun n ↦ (integrableOn_rpow_mul hf_int (Real.rpow_nonneg (Nat.cast_nonneg n) γ)).1)
      hf_on.norm (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one hu.1.le hu.2.le (Real.rpow_nonneg (Nat.cast_nonneg n) γ))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hpow := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
      have hrpow : Tendsto (fun n : ℕ ↦ u ^ ((n : ℝ) ^ γ)) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_atBot.comp
          (hpow.const_mul_atTop_of_neg (Real.log_neg hu.1 hu.2))).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hu.1]
      simpa using hrpow.mul_const (f_π u)
  simpa using hlim

/-- The single-particle rightward displacement tail satisfies $\mathbb{P}(D^\to \ge n) \to 0$ as
$n \to \infty$. -/
lemma tendsto_probDispRight_atTop_zero {f_π : ℝ → ℝ} {γ r : ℝ}
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (probDispRight f_π γ r) atTop (𝓝 0) := by
  have hG0 : Tendsto (fun n ↦ ENNReal.ofReal (tailG f_π γ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_tailG_atTop_zero hγ hf_int)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG0
    (fun _ ↦ bot_le) (probDispRight_le_tailG hf_nn hf_int hγ hr0 hr1)

private lemma one_le_one_sub_pow_add_mul {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∀ k : ℕ, 1 ≤ (1 - p) ^ k + (k : ℝ≥0∞) * p
  | 0 => by simp
  | k + 1 => by
    have ih := one_le_one_sub_pow_add_mul hp k
    calc (1 : ℝ≥0∞) = 1 * (1 - p) + p := by rw [one_mul, tsub_add_cancel_of_le hp]
      _ ≤ ((1 - p) ^ k + (k : ℝ≥0∞) * p) * (1 - p) + p := by gcongr
      _ = (1 - p) ^ (k + 1) + ((k : ℝ≥0∞) * p) * (1 - p) + p := by rw [pow_succ, add_mul, add_assoc]
      _ ≤ (1 - p) ^ (k + 1) + (k : ℝ≥0∞) * p * 1 + p := by gcongr; exact tsub_le_self
      _ = (1 - p) ^ (k + 1) + ((k + 1 : ℕ) : ℝ≥0∞) * p := by
        rw [mul_one, Nat.cast_succ, add_mul, one_mul, add_assoc]

private lemma measurableSet_site_exists_particle_mem {A : Set ParticleEnv} (hA : MeasurableSet A) :
    MeasurableSet {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A} := by
  have heq : {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A} =
      ⋃ k : ℕ, ({s : SiteEnv | s.1 = k} ∩ ⋃ i ∈ Finset.range k, {s : SiteEnv | s.2 i ∈ A}) := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
    exact ⟨fun ⟨i, his, hiA⟩ ↦ ⟨s.1, rfl, i, his, hiA⟩,
      fun ⟨k, hsk, i, hik, hiA⟩ ↦ ⟨i, hsk ▸ hik, hiA⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (measurable_fst (MeasurableSet.singleton k)).inter
    (Finset.measurableSet_biUnion _ fun i _ ↦
      hA.preimage ((measurable_pi_apply i).comp measurable_snd))

private lemma siteLaw_exists_particle_mem {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {A : Set ParticleEnv} (hA : MeasurableSet A) :
    siteLaw μ_η f_π r {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A} =
      1 - ∑' k : ℕ, μ_η {k} * (1 - particleLaw f_π r A) ^ k := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  let E : Set SiteEnv := {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A}
  have hE : MeasurableSet E := measurableSet_site_exists_particle_mem hA
  have hprod : siteLaw μ_η f_π r Eᶜ = ∑' k : ℕ, μ_η {k} * (1 - particleLaw f_π r A) ^ k := by
    rw [siteLaw_def, Measure.prod_apply hE.compl]
    have hsect : ∀ k : ℕ, Measure.infinitePi (fun _ : ℕ ↦ particleLaw f_π r)
        (Prod.mk k ⁻¹' Eᶜ) = (1 - particleLaw f_π r A) ^ k := fun k ↦ by
      have hpre : Prod.mk k ⁻¹' Eᶜ = ((Finset.range k : Finset ℕ) : Set ℕ).pi (fun _ ↦ Aᶜ) := by
        ext ξ; simp [E]
      rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ hA.compl), Finset.prod_const, Finset.card_range,
        prob_compl_eq_one_sub hA]
    simp_rw [hsect]; rw [lintegral_countable']; exact tsum_congr fun k ↦ mul_comm _ _
  change siteLaw μ_η f_π r E = 1 - ∑' k : ℕ, μ_η {k} * (1 - particleLaw f_π r A) ^ k
  rw [← compl_compl E, prob_compl_eq_one_sub hE.compl, hprod]

private lemma tsum_singleton_eq_one (μ_η : Measure ℕ) [IsProbabilityMeasure μ_η] :
    ∑' k : ℕ, μ_η {k} = 1 := by
  rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    (fun _ ↦ MeasurableSet.singleton _)]
  convert measure_univ (μ := μ_η); ext k; simp

private lemma one_sub_tsum_one_sub_pow_eq {μ_η : Measure ℕ} [IsProbabilityMeasure μ_η]
    {p : ℝ≥0∞} :
    1 - ∑' k : ℕ, μ_η {k} * (1 - p) ^ k = ∑' k : ℕ, μ_η {k} * (1 - (1 - p) ^ k) := by
  have hsum_add : (∑' k : ℕ, μ_η {k} * (1 - p) ^ k) +
      (∑' k : ℕ, μ_η {k} * (1 - (1 - p) ^ k)) = 1 := by
    rw [← tsum_add]
    have hterm : ∀ k : ℕ,
        μ_η {k} * (1 - p) ^ k + μ_η {k} * (1 - (1 - p) ^ k) = μ_η {k} := fun k ↦ by
      rw [← mul_add, add_tsub_cancel_of_le (pow_le_one' tsub_le_self k), mul_one]
    simp_rw [hterm]
    exact tsum_singleton_eq_one μ_η
  have hne : (∑' k : ℕ, μ_η {k} * (1 - p) ^ k) ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at hsum_add; exact ENNReal.top_ne_one hsum_add
  exact ENNReal.sub_eq_of_eq_add hne ((add_comm _ _).trans hsum_add).symm

private lemma siteLaw_exists_particle_mem_le {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {A : Set ParticleEnv} (hA : MeasurableSet A) :
    siteLaw μ_η f_π r {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A} ≤
      expectedEta μ_η * particleLaw f_π r A := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  have hp1 : particleLaw f_π r A ≤ 1 := prob_le_one
  rw [siteLaw_exists_particle_mem hf_nn hf_int hr0 hr1 hA, one_sub_tsum_one_sub_pow_eq]
  calc ∑' k : ℕ, μ_η {k} * (1 - (1 - particleLaw f_π r A) ^ k)
      ≤ ∑' k : ℕ, μ_η {k} * ((k : ℝ≥0∞) * particleLaw f_π r A) :=
        tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left
          (tsub_le_iff_left.mpr (one_le_one_sub_pow_add_mul hp1 k)) bot_le
    _ = ∑' k : ℕ, ((k : ℝ≥0∞) * μ_η {k}) * particleLaw f_π r A := tsum_congr fun _ ↦ by ring
    _ = expectedEta μ_η * particleLaw f_π r A := by rw [ENNReal.tsum_mul_right, expectedEta_eq_tsum]

private lemma siteLaw_exists_particle_mem_lt_one {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {A : Set ParticleEnv} (hA : MeasurableSet A)
    (hp_lt : particleLaw f_π r A < 1) :
    siteLaw μ_η f_π r {s : SiteEnv | ∃ i < s.1, s.2 i ∈ A} < 1 := by
  rw [siteLaw_exists_particle_mem hf_nn hf_int hr0 hr1 hA]
  have hsum_pos : 0 < ∑' k : ℕ, μ_η {k} * (1 - particleLaw f_π r A) ^ k := by
    have hex : ∃ k : ℕ, 0 < μ_η {k} := by
      by_contra! hno
      have h1 := tsum_singleton_eq_one μ_η
      simp [fun k ↦ nonpos_iff_eq_zero.mp (hno k)] at h1
    obtain ⟨k, hk⟩ := hex
    have hpow := ENNReal.pow_pos (tsub_pos_of_lt hp_lt) k
    exact lt_of_lt_of_le (ENNReal.mul_pos hk.ne' hpow.ne')
      (le_tsum (fun k ↦ μ_η {k} * (1 - particleLaw f_π r A) ^ k) k)
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hsum_pos.ne'

section SiteExceedance

variable {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ} [IsProbabilityMeasure μ_η]
  (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
  (hr0 : 0 ≤ r) (hr1 : r ≤ 1)

include hf_nn hf_int hr0 hr1 in
/-- Single-site exceedance probability for the two-sided maximal displacement $D^*$. -/
lemma siteLaw_exists_dispStar_ge (j : ℕ) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispStar (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} =
      1 - ∑' k : ℕ, μ_η {k} * (1 - probDispStar f_π γ r j) ^ k := by
  rw [probDispStar_def]
  exact siteLaw_exists_particle_mem hf_nn hf_int hr0 hr1 (measurableSet_particleDispStar_ge γ j)

include hf_nn hf_int hr0 hr1 in
/-- Expectation upper bound for single-site two-sided maximal displacement exceedance. -/
lemma siteLaw_exists_dispStar_ge_le (j : ℕ) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispStar (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} ≤
      expectedEta μ_η * probDispStar f_π γ r j := by
  rw [probDispStar_def]
  exact siteLaw_exists_particle_mem_le hf_nn hf_int hr0 hr1 (measurableSet_particleDispStar_ge γ j)

include hf_nn hf_int hr0 hr1 in
/-- Strict sub-unit bound for single-site two-sided maximal displacement exceedance at threshold
$j \ge 1$. -/
lemma siteLaw_exists_dispStar_ge_lt_one (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispStar (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} < 1 := by
  have hlt : particleLaw f_π r
      {q : ParticleEnv | j ≤ dispStar q.2 (weibullLife γ q.1.1 q.1.2)} < 1 := by
    rw [← probDispStar_def]
    exact (probDispStar_antitone f_π γ r hj).trans_lt
      (probDispStar_one_lt_one hf_nn hf_int hγ hr0 hr1)
  exact siteLaw_exists_particle_mem_lt_one hf_nn hf_int hr0 hr1
    (measurableSet_particleDispStar_ge γ j) hlt

include hf_nn hf_int hr0 hr1 in
/-- Single-site exceedance probability for the rightward maximal displacement $D^\to$. -/
lemma siteLaw_exists_dispRight_ge (j : ℕ) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispRight (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} =
      1 - ∑' k : ℕ, μ_η {k} * (1 - probDispRight f_π γ r j) ^ k := by
  rw [probDispRight_def]
  exact siteLaw_exists_particle_mem hf_nn hf_int hr0 hr1 (measurableSet_particleDispRight_ge γ j)

include hf_nn hf_int hr0 hr1 in
/-- Expectation upper bound for single-site rightward maximal displacement exceedance. -/
lemma siteLaw_exists_dispRight_ge_le (j : ℕ) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispRight (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} ≤
      expectedEta μ_η * probDispRight f_π γ r j := by
  rw [probDispRight_def]
  exact siteLaw_exists_particle_mem_le hf_nn hf_int hr0 hr1 (measurableSet_particleDispRight_ge γ j)

include hf_nn hf_int hr0 hr1 in
/-- Strict sub-unit bound for single-site rightward maximal displacement exceedance at threshold
$j \ge 1$. -/
lemma siteLaw_exists_dispRight_ge_lt_one (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) :
    siteLaw μ_η f_π r {s : SiteEnv |
        ∃ i < s.1, j ≤ dispRight (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)} < 1 := by
  have hlt : particleLaw f_π r
      {q : ParticleEnv | j ≤ dispRight q.2 (weibullLife γ q.1.1 q.1.2)} < 1 := by
    rw [← probDispRight_def]
    exact (probDispRight_le_probDispStar f_π γ r j).trans_lt
      ((probDispStar_antitone f_π γ r hj).trans_lt
        (probDispStar_one_lt_one hf_nn hf_int hγ hr0 hr1))
  exact siteLaw_exists_particle_mem_lt_one hf_nn hf_int hr0 hr1
    (measurableSet_particleDispRight_ge γ j) hlt

end SiteExceedance

/-! ### 2. Part (i): Extinction Criterion via Confinement, Chung–Erdős, and Kolmogorov 0–1 -/

private def siteExceedStarSet (γ : ℝ) (j : ℕ) : Set SiteEnv :=
  {s : SiteEnv | ∃ i < s.1, j ≤ dispStar (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)}

private def siteSafeStar (γ : ℝ) (j : ℕ) : Set SiteEnv :=
  (siteExceedStarSet γ (j + 1))ᶜ

private lemma mem_siteSafeStar_iff (γ : ℝ) (j : ℕ) (s : SiteEnv) :
    s ∈ siteSafeStar γ j ↔
      ∀ i < s.1, dispStar (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2) ≤ j := by
  simp [siteSafeStar, siteExceedStarSet]

private lemma measurableSet_siteSafeStar (γ : ℝ) (j : ℕ) : MeasurableSet (siteSafeStar γ j) :=
  (measurableSet_site_exists_particle_mem (measurableSet_particleDispStar_ge γ (j + 1))).compl

private def confineEvent (γ : ℝ) (M : ℕ) : Set (ℤ → SiteEnv) :=
  {ω : ℤ → SiteEnv |
    ∀ x : ℤ, x.natAbs ≤ M → ∀ i < initCount ω x, particleDispStar γ ω x i ≤ M - x.natAbs}

private lemma confineEvent_eq_pi (γ : ℝ) (M : ℕ) :
    confineEvent γ M =
      (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ).pi fun x ↦ siteSafeStar γ (M - x.natAbs) := by
  ext ω
  simp only [confineEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_Icc,
    mem_siteSafeStar_iff, initCount_def, particleDispStar_def, particleLife_def]
  exact ⟨fun h x hx i hi ↦ h x (by omega) i hi, fun h x hx i hi ↦ h x (by omega) i hi⟩

private lemma measurableSet_confineEvent (γ : ℝ) (M : ℕ) : MeasurableSet (confineEvent γ M) := by
  rw [confineEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_siteSafeStar γ _

private lemma prod_filter_Icc_natAbs {M : Type*} [CommMonoid M] (a b : ℕ) (ha : 1 ≤ a)
    (g : ℕ → M) :
    ∏ x ∈ (Finset.Icc (-(b : ℤ)) (b : ℤ)).filter (fun x ↦ a ≤ x.natAbs), g (b - x.natAbs) =
      ∏ j ∈ Finset.range (b + 1 - a), g j ^ 2 := by
  classical
  let posImg : Finset ℤ := (Finset.Icc a b).image fun k : ℕ ↦ (k : ℤ)
  let negImg : Finset ℤ := (Finset.Icc a b).image fun k : ℕ ↦ -(k : ℤ)
  have hfilter : (Finset.Icc (-(b : ℤ)) (b : ℤ)).filter (fun x ↦ a ≤ x.natAbs) =
      posImg ∪ negImg := by
    ext x
    simp only [posImg, negImg, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hxa⟩; rcases le_or_gt 0 x with hx0 | hx0
      · left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> exact ⟨⟨by omega, by omega⟩, by simpa using hk.1⟩
  have hdisj : Disjoint posImg negImg := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [posImg, negImg, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, _⟩; omega
  rw [hfilter, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
    Finset.prod_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h))]
  have hpos : ∏ k ∈ Finset.Icc a b, g (b - ((k : ℤ)).natAbs) = ∏ k ∈ Finset.Icc a b, g (b - k) :=
    Finset.prod_congr rfl fun k _ ↦ by simp
  have hneg : ∏ k ∈ Finset.Icc a b, g (b - (-(k : ℤ)).natAbs) = ∏ k ∈ Finset.Icc a b, g (b - k) :=
    Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hpos, hneg, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun k _ ↦ b - k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨b - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k _ ↦ (pow_two (g (b - k))).symm)

private lemma prod_Icc_natAbs_eq {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∏ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g (m - x.natAbs) =
      g m * ∏ j ∈ Finset.range m, g j ^ 2 := by
  classical
  let sRest : Finset ℤ := (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter fun x ↦ 1 ≤ x.natAbs
  have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) = insert 0 sRest := by
    ext x; simp only [sRest, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hsplit, Finset.prod_insert (by simp [sRest])]; simp only [Int.natAbs_zero, Nat.sub_zero]
  congr 1; simpa using prod_filter_Icc_natAbs 1 m le_rfl g

private lemma frogMeasure_confineEvent_eq {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    (frogMeasure μ_η f_π r).real (confineEvent γ M) =
      (siteLaw μ_η f_π r).real (siteSafeStar γ M) *
        ∏ j ∈ Finset.range M, ((siteLaw μ_η f_π r).real (siteSafeStar γ j)) ^ 2 := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  rw [measureReal_def, confineEvent_eq_pi, frogMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_siteSafeStar γ _), ENNReal.toReal_prod]
  simp only [← measureReal_def]
  exact prod_Icc_natAbs_eq M fun j ↦ (siteLaw μ_η f_π r).real (siteSafeStar γ j)

private lemma measureReal_confineEvent_inter_le {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u) (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M₁ M₂ : ℕ} (hM : M₁ < M₂) :
    (frogMeasure μ_η f_π r).real (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (frogMeasure μ_η f_π r).real (confineEvent γ M₁) *
        (frogMeasure μ_η f_π r).real (confineEvent γ (M₂ - M₁ - 1)) := by
  classical
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  let S₁ : Finset ℤ := Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ)
  let S₂ : Finset ℤ := (Finset.Icc (-(M₂ : ℤ)) (M₂ : ℤ)).filter fun x ↦ M₁ + 1 ≤ x.natAbs
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [S₁, S₂, Finset.mem_Icc, Finset.mem_filter] at hx₁ hx₂; omega
  let T : ℤ → Set SiteEnv := fun x ↦
    if x ∈ S₁ then siteSafeStar γ (M₁ - x.natAbs) else siteSafeStar γ (M₂ - x.natAbs)
  have hsub : confineEvent γ M₁ ∩ confineEvent γ M₂ ⊆ ((S₁ ∪ S₂ : Finset ℤ) : Set ℤ).pi T := by
    intro ω ⟨hω₁, hω₂⟩ x hx; rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx₁ | hx₂
    · simp only [T, hx₁, ite_true, mem_siteSafeStar_iff]
      exact hω₁ x (by simp only [S₁, Finset.mem_Icc] at hx₁; omega)
    · simp only [T, Finset.disjoint_right.mp hdisj hx₂, ite_false, mem_siteSafeStar_iff]
      exact hω₂ x (by simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hx₂; omega)
  have hP_le : frogMeasure μ_η f_π r (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (∏ x ∈ S₁, siteLaw μ_η f_π r (siteSafeStar γ (M₁ - x.natAbs))) *
        ∏ x ∈ S₂, siteLaw μ_η f_π r (siteSafeStar γ (M₂ - x.natAbs)) := by
    refine (measure_mono hsub).trans_eq ?_
    rw [frogMeasure_def, Measure.infinitePi_pi _ (fun x _ ↦ by
        by_cases hx : x ∈ S₁ <;> simp [T, hx, measurableSet_siteSafeStar]), Finset.prod_union hdisj]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun x hx ↦ by simp [T, hx])
      (Finset.prod_congr rfl fun x hx ↦ by simp [T, Finset.disjoint_right.mp hdisj hx])
  have hfin : (∏ x ∈ S₁, siteLaw μ_η f_π r (siteSafeStar γ (M₁ - x.natAbs))) *
      ∏ x ∈ S₂, siteLaw μ_η f_π r (siteSafeStar γ (M₂ - x.natAbs)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)
  have hreal_le : (frogMeasure μ_η f_π r).real (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (frogMeasure μ_η f_π r).real (confineEvent γ M₁) *
        ∏ x ∈ S₂, (siteLaw μ_η f_π r).real (siteSafeStar γ (M₂ - x.natAbs)) := by
    have hr := ENNReal.toReal_mono hfin hP_le; rw [← measureReal_def] at hr
    refine hr.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
    simp only [← measureReal_def]; dsimp only [S₁]
    rw [frogMeasure_confineEvent_eq hf_nn hf_int hr0 hr1 M₁,
      prod_Icc_natAbs_eq M₁ fun j ↦ (siteLaw μ_η f_π r).real (siteSafeStar γ j)]
  refine hreal_le.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  let rStar : ℕ → ℝ := fun j ↦ (siteLaw μ_η f_π r).real (siteSafeStar γ j)
  have hr_eq : ∏ x ∈ S₂, rStar (M₂ - x.natAbs) =
      ∏ j ∈ Finset.range ((M₂ - M₁ - 1) + 1), rStar j ^ 2 := by
    simpa only [S₂, show M₂ + 1 - (M₁ + 1) = (M₂ - M₁ - 1) + 1 by omega] using
      prod_filter_Icc_natAbs (M₁ + 1) M₂ (Nat.le_add_left 1 M₁) rStar
  rw [hr_eq, Finset.prod_range_succ, mul_comm _ (rStar (M₂ - M₁ - 1) ^ 2),
    frogMeasure_confineEvent_eq hf_nn hf_int hr0 hr1 (M₂ - M₁ - 1)]
  have hsq : rStar (M₂ - M₁ - 1) ^ 2 ≤ rStar (M₂ - M₁ - 1) := by
    nlinarith [show 0 ≤ rStar (M₂ - M₁ - 1) from measureReal_nonneg,
      show rStar (M₂ - M₁ - 1) ≤ 1 from measureReal_le_one]
  exact mul_le_mul_of_nonneg_right hsq (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sum_one_div_Ico_le_log {N₁ M : ℕ} (hN₁ : 1 ≤ N₁) :
    ∑ j ∈ Finset.Ico N₁ (M + 1), (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) := by
  have hpt : ∀ j ∈ Finset.Ico 1 (M + 1),
      (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := by have := (Finset.mem_Ico.mp hj).1; positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1t : (0 : ℝ) < 1 - (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hj1_pos]; linarith
    have hlog := (Real.log_le_iff_le_exp h1t).mpr (Real.one_sub_le_exp_neg _)
    rw [show 1 - (1 : ℝ) / ((j : ℝ) + 1) = (j : ℝ) / ((j : ℝ) + 1) by field_simp; ring,
      Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
    linarith
  calc ∑ j ∈ Finset.Ico N₁ (M + 1), (1 : ℝ) / ((j : ℝ) + 1)
      ≤ ∑ j ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((j : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hN₁ le_rfl) fun _ _ _ ↦
          by positivity
    _ ≤ ∑ j ∈ Finset.Ico 1 (M + 1), (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = Real.log ((M : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) (by omega : 1 ≤ M + 1)

private lemma exp_neg_div_one_sub_le {x : ℝ} (hx1 : x < 1) :
    Real.exp (-x / (1 - x)) ≤ 1 - x := by
  have hadd : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    linarith [Real.add_one_le_exp (x / (1 - x))]
  rw [show 1 + x / (1 - x) = (1 - x)⁻¹ by field_simp; ring] at hadd
  calc Real.exp (-x / (1 - x)) = (Real.exp (x / (1 - x)))⁻¹ := by rw [neg_div, Real.exp_neg]
    _ ≤ ((1 - x)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (sub_pos.mpr hx1)) hadd
    _ = 1 - x := inv_inv _

private lemma siteSafeStar_pos {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    0 < (siteLaw μ_η f_π r).real (siteSafeStar γ j) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  have hlt1 : siteLaw μ_η f_π r (siteExceedStarSet γ (j + 1)) < 1 :=
    siteLaw_exists_dispStar_ge_lt_one (μ_η := μ_η) hf_nn hf_int hr0 hr1 hγ (Nat.le_add_left 1 j)
  have hcompl : (siteLaw μ_η f_π r).real (siteSafeStar γ j) =
      1 - (siteLaw μ_η f_π r).real (siteExceedStarSet γ (j + 1)) := by
    simpa [siteSafeStar, siteExceedStarSet] using probReal_compl_eq_one_sub
      (measurableSet_site_exists_particle_mem (measurableSet_particleDispStar_ge γ (j + 1)))
  rw [hcompl, sub_pos, measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt1

private lemma exists_exp_le_siteSafeStar {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : 0 < expectedEta μ_η) (hη_fin : expectedEta μ_η < ⊤)
    (hlim : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispStar f_π γ r n) Filter.atTop <
      (2 * expectedEta μ_η)⁻¹) :
    ∃ (θ : ℝ) (N₁ : ℕ), 0 < θ ∧ θ < 1 ∧ 1 ≤ N₁ ∧
      ∀ j ≥ N₁, Real.exp (-(θ / 2) / ((j : ℝ) + 1)) ≤
        (siteLaw μ_η f_π r).real (siteSafeStar γ j) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlim
  have hb_ne_top : b ≠ ⊤ := hb_lt.trans_le le_top |>.ne
  let c : ℝ := b.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos ((bot_le).trans_lt hb_gt).ne' hb_ne_top
  let Eη : ℝ := (expectedEta μ_η).toReal
  have hEη_pos : 0 < Eη := ENNReal.toReal_pos hη_pos.ne' hη_fin.ne
  have h2Ec : 2 * Eη * c < 1 := by
    have hinv : (2 * expectedEta μ_η)⁻¹ = ENNReal.ofReal (2 * Eη)⁻¹ := by
      rw [show 2 * expectedEta μ_η = ENNReal.ofReal (2 * Eη) by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hη_fin.ne],
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [hinv, ← ENNReal.ofReal_toReal hb_ne_top,
      ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (by positivity))] at hb_lt
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)] at hb_lt
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hb_gt)
  let α : ℝ := Eη * c
  let θ : ℝ := (2 * α + 1) / 2
  have hα_pos : 0 < α := mul_pos hEη_pos hc_pos
  have h2α_lt : 2 * α < 1 := by simpa [α, mul_assoc] using h2Ec
  have h2α_lt_θ : 2 * α < θ := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have hδ_pos : 0 < 1 - 2 * α / θ := sub_pos.mpr ((div_lt_one hθ_pos).mpr h2α_lt_θ)
  obtain ⟨N₁_raw, hN₁_raw⟩ := exists_nat_gt (α / (1 - 2 * α / θ))
  let N₁ : ℕ := max (max N₀ N₁_raw) 1
  refine ⟨θ, N₁, hθ_pos, hθ_lt1, le_max_right _ _, fun j hj ↦ ?_⟩
  have hnb : probDispStar f_π γ r (j + 1) * ((j + 1 : ℕ) : ℝ≥0∞) ≤ b := by
    rw [mul_comm]
    exact (hN₀ (j + 1) (((le_max_left _ _).trans (le_max_left _ _)).trans
      (hj.trans (Nat.le_succ j)))).le
  have hp_le : probDispStar f_π γ r (j + 1) ≤ ENNReal.ofReal (c / ((j : ℝ) + 1)) := by
    have hdiv := ENNReal.div_le_div_right hnb ((j + 1 : ℕ) : ℝ≥0∞)
    rw [ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
      (ENNReal.natCast_ne_top _)] at hdiv
    refine hdiv.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hb_ne_top, ← ENNReal.ofReal_natCast (j + 1),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    norm_cast
  have hq_le : siteLaw μ_η f_π r (siteExceedStarSet γ (j + 1)) ≤
      ENNReal.ofReal (α / ((j : ℝ) + 1)) := by
    refine (siteLaw_exists_dispStar_ge_le hf_nn hf_int hr0 hr1 (j + 1)).trans ?_
    refine (mul_le_mul_of_nonneg_left hp_le bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hη_fin.ne, ← ENNReal.ofReal_mul hEη_pos.le, mul_div_assoc']
  have hq_real : (siteLaw μ_η f_π r).real (siteExceedStarSet γ (j + 1)) ≤ α / ((j : ℝ) + 1) := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hq_le
  let x : ℝ := α / ((j : ℝ) + 1)
  have hx_le : x ≤ 1 - 2 * α / θ := by
    have hj1 : N₁_raw ≤ j + 1 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hj.trans (Nat.le_succ j))
    have hj_gt : α / (1 - 2 * α / θ) < (j : ℝ) + 1 :=
      hN₁_raw.trans_le (by exact_mod_cast hj1)
    exact (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact ((div_lt_iff₀ hδ_pos).mp hj_gt).le)
  have hx_ratio : x / (1 - x) ≤ (θ / 2) / ((j : ℝ) + 1) := by
    calc x / (1 - x) ≤ x / (2 * α / θ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (θ / 2) / ((j : ℝ) + 1) := by dsimp [x]; field_simp
  have hcompl : (siteLaw μ_η f_π r).real (siteSafeStar γ j) =
      1 - (siteLaw μ_η f_π r).real (siteExceedStarSet γ (j + 1)) := by
    simpa [siteSafeStar, siteExceedStarSet] using probReal_compl_eq_one_sub
      (measurableSet_site_exists_particle_mem (measurableSet_particleDispStar_ge γ (j + 1)))
  have h2αθ_pos : 0 < 2 * α / θ := div_pos (by positivity) hθ_pos
  calc Real.exp (-(θ / 2) / ((j : ℝ) + 1))
      ≤ Real.exp (-x / (1 - x)) :=
        Real.exp_le_exp.mpr (by simpa [neg_div] using neg_le_neg hx_ratio)
    _ ≤ 1 - x := exp_neg_div_one_sub_le (hx_le.trans_lt (by linarith))
    _ ≤ (siteLaw μ_η f_π r).real (siteSafeStar γ j) := by rw [hcompl]; linarith

private lemma not_summable_confineEvent {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : 0 < expectedEta μ_η) (hη_fin : expectedEta μ_η < ⊤)
    (hlim : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispStar f_π γ r n) Filter.atTop <
      (2 * expectedEta μ_η)⁻¹) :
    ¬ Summable (fun M : ℕ ↦ (frogMeasure μ_η f_π r).real (confineEvent γ M)) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  obtain ⟨θ, N₁, hθ_pos, hθ_lt1, hN₁_ge1, hr_ge⟩ :=
    exists_exp_le_siteSafeStar (γ := γ) hf_nn hf_int hr0 hr1 hη_pos hη_fin hlim
  let rStar : ℕ → ℝ := fun j ↦ (siteLaw μ_η f_π r).real (siteSafeStar γ j)
  let c₀ : ℝ := ∏ j ∈ Finset.range N₁, rStar j ^ 2
  have hc₀_pos : 0 < c₀ :=
    Finset.prod_pos fun j _ ↦ sq_pos_of_pos (siteSafeStar_pos hf_nn hf_int hγ hr0 hr1 j)
  have hlower : ∀ M ≥ N₁, c₀ * ((M : ℝ) + 1) ^ (-θ) ≤
      (frogMeasure μ_η f_π r).real (confineEvent γ M) := by
    intro M hM
    rw [frogMeasure_confineEvent_eq hf_nn hf_int hr0 hr1 M]
    have hprod_ge : ∏ j ∈ Finset.range (M + 1), rStar j ^ 2 ≤
        rStar M * ∏ j ∈ Finset.range M, rStar j ^ 2 := by
      rw [Finset.prod_range_succ, mul_comm]
      have hsq : rStar M ^ 2 ≤ rStar M := by
        nlinarith [show 0 ≤ rStar M from measureReal_nonneg,
          show rStar M ≤ 1 from measureReal_le_one]
      exact mul_le_mul_of_nonneg_right hsq (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    have hsplit : Finset.range (M + 1) = Finset.range N₁ ∪ Finset.Ico N₁ (M + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N₁) (Finset.Ico N₁ (M + 1)) := by
      rw [Finset.disjoint_left]; intro j hj₁ hj₂
      simp only [Finset.mem_range, Finset.mem_Ico] at hj₁ hj₂; omega
    have hexp_ge : ∏ j ∈ Finset.Ico N₁ (M + 1), Real.exp (-θ / ((j : ℝ) + 1)) ≤
        ∏ j ∈ Finset.Ico N₁ (M + 1), rStar j ^ 2 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j hj ↦ by
        calc Real.exp (-θ / ((j : ℝ) + 1)) = (Real.exp (-(θ / 2) / ((j : ℝ) + 1))) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ rStar j ^ 2 := by gcongr; exact hr_ge j (Finset.mem_Ico.mp hj).1
    have hlog_ge : ((M : ℝ) + 1) ^ (-θ) ≤
        ∏ j ∈ Finset.Ico N₁ (M + 1), Real.exp (-θ / ((j : ℝ) + 1)) := by
      rw [← Real.exp_sum, Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [show ∑ j ∈ Finset.Ico N₁ (M + 1), -θ / ((j : ℝ) + 1) =
          (-θ) * ∑ j ∈ Finset.Ico N₁ (M + 1), (1 : ℝ) / ((j : ℝ) + 1) by
        rw [Finset.mul_sum]; congr 1 with j; ring, mul_comm (Real.log ((M : ℝ) + 1)) (-θ)]
      exact mul_le_mul_of_nonpos_left (sum_one_div_Ico_le_log hN₁_ge1) (by linarith)
    refine le_trans ?_ hprod_ge
    rw [hsplit, Finset.prod_union hdisj]
    exact mul_le_mul_of_nonneg_left (hlog_ge.trans hexp_ge) hc₀_pos.le
  intro hsum
  have hcomp : Summable (fun M : ℕ ↦ ((M + N₁ : ℕ) + (1 : ℝ)) ^ (-θ)) :=
    (((summable_nat_add_iff N₁).mpr hsum).mul_left c₀⁻¹).of_nonneg_of_le (fun _ ↦ by positivity)
      fun M ↦ by
        have hle := hlower (M + N₁) (Nat.le_add_left N₁ M)
        rw [Nat.cast_add] at hle ⊢
        calc (((M : ℝ) + (N₁ : ℝ)) + 1) ^ (-θ)
            = c₀⁻¹ * (c₀ * (((M : ℝ) + (N₁ : ℝ)) + 1) ^ (-θ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
          _ ≤ c₀⁻¹ * (frogMeasure μ_η f_π r).real (confineEvent γ (M + N₁)) :=
              mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc₀_pos).le
  have hfull : Summable (fun M : ℕ ↦ ((M : ℝ) + 1) ^ (-θ)) := by
    rw [← summable_nat_add_iff N₁]; simpa [Nat.cast_add, add_assoc] using hcomp
  have hinv : Summable (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) :=
    hfull.of_nonneg_of_le (fun _ ↦ by positivity) fun M ↦ by
      rw [← Real.rpow_neg_one ((M : ℝ) + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
        (by linarith)
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hinv))

private lemma sum_pair_confineEvent_le {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M₀ N : ℕ} (hMN : M₀ ≤ N) :
    ∑ M₁ ∈ Finset.Ico M₀ N, ∑ M₂ ∈ Finset.Ico M₀ N,
        (frogMeasure μ_η f_π r).real (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (1 + 2 * ∑ d ∈ Finset.range M₀, (frogMeasure μ_η f_π r).real (confineEvent γ d)) *
          (∑ M ∈ Finset.Ico M₀ N, (frogMeasure μ_η f_π r).real (confineEvent γ M)) +
        2 * (∑ M ∈ Finset.Ico M₀ N, (frogMeasure μ_η f_π r).real (confineEvent γ M)) ^ 2 := by
  have : IsProbabilityMeasure (frogMeasure μ_η f_π r) :=
    isProbabilityMeasure_frogMeasure hf_nn hf_int hr0 hr1
  let P := frogMeasure μ_η f_π r
  let p : ℕ → ℝ := fun M ↦ P.real (confineEvent γ M)
  let s : Finset ℕ := Finset.Ico M₀ N
  let C₀ : ℝ := ∑ d ∈ Finset.range M₀, p d
  let a : ℝ := ∑ M ∈ s, p M
  have hpt : ∀ M₁ ∈ s, ∀ M₂ ∈ s, P.real (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (if M₁ = M₂ then p M₁ else 0) + (if M₁ < M₂ then p M₁ * p (M₂ - M₁ - 1) else 0) +
        (if M₂ < M₁ then p M₂ * p (M₁ - M₂ - 1) else 0) := by
    intro M₁ _ M₂ _
    rcases lt_trichotomy M₁ M₂ with hlt | rfl | hgt
    · exact (measureReal_confineEvent_inter_le (μ_η := μ_η) (γ := γ) hf_nn hf_int hr0 hr1
        hlt).trans_eq
        (by simp only [p, P, hlt.ne, hlt, lt_asymm hlt, ↓reduceIte, zero_add, add_zero])
    · simp only [p, ↓reduceIte, lt_self_iff_false, add_zero, Set.inter_self, le_refl]
    · have hle :=
        measureReal_confineEvent_inter_le (μ_η := μ_η) (γ := γ) hf_nn hf_int hr0 hr1 hgt
      rw [Set.inter_comm] at hle
      exact hle.trans_eq (by simp only [p, P, hgt.ne', hgt, lt_asymm hgt, ↓reduceIte, zero_add])
  have hsum_split : ∑ M₁ ∈ s, ∑ M₂ ∈ s, P.real (confineEvent γ M₁ ∩ confineEvent γ M₂) ≤
      (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₁ = M₂ then p M₁ else 0) +
        (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₁ < M₂ then p M₁ * p (M₂ - M₁ - 1) else 0) +
        (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₂ < M₁ then p M₂ * p (M₁ - M₂ - 1) else 0) := by
    refine (Finset.sum_le_sum fun M₁ h₁ ↦ Finset.sum_le_sum fun M₂ h₂ ↦ hpt M₁ h₁ M₂ h₂).trans_eq ?_
    simp only [Finset.sum_add_distrib]
  have hdiag : (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₁ = M₂ then p M₁ else 0) = a :=
    Finset.sum_congr rfl fun M₁ h₁ ↦ by simp [h₁]
  have htri : (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₁ < M₂ then p M₁ * p (M₂ - M₁ - 1) else 0) ≤
      a * (C₀ + a) := by
    have hrow : ∀ M₁ ∈ s, (∑ M₂ ∈ s, if M₁ < M₂ then p M₁ * p (M₂ - M₁ - 1) else 0) ≤
        p M₁ * (C₀ + a) := fun M₁ _ ↦ by
      calc (∑ M₂ ∈ s, if M₁ < M₂ then p M₁ * p (M₂ - M₁ - 1) else 0)
          = p M₁ * ∑ M₂ ∈ s.filter (fun M₂ ↦ M₁ < M₂), p (M₂ - M₁ - 1) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun M₂ _ ↦ by split_ifs <;> ring
        _ ≤ p M₁ * ∑ d ∈ Finset.range N, p d := by
            refine mul_le_mul_of_nonneg_left ?_ (measureReal_nonneg (μ := P))
            have hinj : Set.InjOn (fun M₂ ↦ M₂ - M₁ - 1) (s.filter (fun M₂ ↦ M₁ < M₂) : Set ℕ) :=
              fun x hx y hy hxy ↦ by
                simp only [Finset.coe_filter, Set.mem_ofPred_eq, s, Finset.mem_Ico] at hx hy
                dsimp only at hxy; omega
            rw [← Finset.sum_image (f := p) hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
              (fun _ _ _ ↦ measureReal_nonneg (μ := P))
            rcases Finset.mem_image.mp hd with ⟨M₂, hM₂, rfl⟩
            simp only [Finset.mem_filter, s, Finset.mem_Ico] at hM₂
            rw [Finset.mem_range]; omega
        _ = p M₁ * (C₀ + a) := by rw [Finset.sum_range_add_sum_Ico p hMN]
    exact (Finset.sum_le_sum hrow).trans_eq (Finset.sum_mul s p (C₀ + a)).symm
  have htri2 : (∑ M₁ ∈ s, ∑ M₂ ∈ s, if M₂ < M₁ then p M₂ * p (M₁ - M₂ - 1) else 0) ≤
      a * (C₀ + a) := by
    rw [Finset.sum_comm]; exact htri
  linarith

private lemma half_le_measureReal_limsup_confineEvent {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hdiv : ¬ Summable (fun M : ℕ ↦ (frogMeasure μ_η f_π r).real (confineEvent γ M))) :
    1 / 2 ≤ (frogMeasure μ_η f_π r).real (Filter.limsup (confineEvent γ) Filter.atTop) := by
  have : IsProbabilityMeasure (frogMeasure μ_η f_π r) :=
    isProbabilityMeasure_frogMeasure hf_nn hf_int hr0 hr1
  let P := frogMeasure μ_η f_π r
  let p : ℕ → ℝ := fun M ↦ P.real (confineEvent γ M)
  have htail : ∀ M₀ : ℕ, 1 / 2 ≤ P.real (⋃ M ≥ M₀, confineEvent γ M) := by
    intro M₀
    let u : ℝ := P.real (⋃ M ≥ M₀, confineEvent γ M)
    by_contra! hu_lt
    have h12u : 0 < 1 - 2 * u := by linarith
    let C₀ : ℝ := ∑ d ∈ Finset.range M₀, p d
    have h_tendsto : Tendsto (fun N : ℕ ↦ ∑ M ∈ Finset.range N, p M) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
    let target : ℝ := C₀ + max 1 ((u * (1 + 2 * C₀) + 1) / (1 - 2 * u))
    rcases ((h_tendsto.eventually_ge_atTop target).and (eventually_ge_atTop M₀)).exists
      with ⟨N, hN_sum, hMN⟩
    let s : Finset ℕ := Finset.Ico M₀ N
    let a : ℝ := ∑ M ∈ s, p M
    have ha_ge : max 1 ((u * (1 + 2 * C₀) + 1) / (1 - 2 * u)) ≤ a := by
      have hsplit := Finset.sum_range_add_sum_Ico p hMN
      change C₀ + a = ∑ M ∈ Finset.range N, p M at hsplit; linarith
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans ha_ge)
    have hCE := sq_sum_measureReal_le_measureReal_biUnion_mul P s (confineEvent γ)
      (fun M _ ↦ measurableSet_confineEvent γ M)
    have hU_le : P.real (⋃ M ∈ s, confineEvent γ M) ≤ u :=
      measureReal_mono (iUnion₂_subset fun M hM ↦
        subset_iUnion₂ (s := fun M (_ : M ≥ M₀) ↦ confineEvent γ M) M (Finset.mem_Ico.mp hM).1)
        (measure_ne_top P _)
    have hpair_nn : 0 ≤ ∑ M₁ ∈ s, ∑ M₂ ∈ s, P.real (confineEvent γ M₁ ∩ confineEvent γ M₂) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hpair_le := sum_pair_confineEvent_le (μ_η := μ_η) (γ := γ) hf_nn hf_int hr0 hr1 hMN
    have hineq : a ^ 2 ≤ u * ((1 + 2 * C₀) * a + 2 * a ^ 2) :=
      hCE.trans ((mul_le_mul_of_nonneg_right hU_le hpair_nn).trans
        (mul_le_mul_of_nonneg_left hpair_le (measureReal_nonneg (μ := P))))
    have hlin : u * (1 + 2 * C₀) + 1 ≤ a * (1 - 2 * u) :=
      (div_mul_cancel₀ (u * (1 + 2 * C₀) + 1) h12u.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ha_ge) h12u.le)
    nlinarith
  have hlimsup_eq : P (Filter.limsup (confineEvent γ) Filter.atTop) =
      ⨅ M₀ : ℕ, P (⋃ M ≥ M₀, confineEvent γ M) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact Antitone.measure_iInter
      (fun _ _ hm ↦ iUnion₂_mono' fun n hn ↦ ⟨n, hm.trans hn, Subset.rfl⟩)
      (fun _ ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_confineEvent γ n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _), hlimsup_eq]
  refine le_iInf fun M₀ ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (htail M₀)

@[instance_reducible]
private noncomputable def shellSigma (k : ℕ) : MeasurableSpace (ℤ → SiteEnv) :=
  MeasurableSpace.comap (fun ω : ℤ → SiteEnv ↦ ({x : ℤ | x.natAbs = k}).domRestrict ω)
    inferInstance

private lemma shellSigma_le (k : ℕ) :
    shellSigma k ≤ (inferInstance : MeasurableSpace (ℤ → SiteEnv)) :=
  (Set.measurable_restrict ({x : ℤ | x.natAbs = k})).comap_le

private lemma iIndep_shellSigma {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    iIndep shellSigma (frogMeasure μ_η f_π r) := by
  classical
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  rw [iIndep_iff]; intro S f hf
  induction S using Finset.induction_on with
  | empty => simp [frogMeasure_def]
  | @insert k T hk ih =>
    have hfT : ∀ t ∈ T, MeasurableSet[shellSigma t] (f t) :=
      fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih hfT]
    let A : Set ℤ := {x : ℤ | x.natAbs = k}
    let B : Set ℤ := ⋃ t ∈ T, {x : ℤ | x.natAbs = t}
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hxA hxB
      rcases hxB with ⟨t, ht, hxt⟩; exact hk (hxA ▸ hxt ▸ ht)
    have hind : IndepFun (fun ω : ℤ → SiteEnv ↦ A.domRestrict ω)
        (fun ω : ℤ → SiteEnv ↦ B.domRestrict ω) (frogMeasure μ_η f_π r) := by
      rw [frogMeasure_def]
      exact TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ siteLaw μ_η f_π r) hAB
    obtain ⟨U, hU, hU_eq⟩ :=
      MeasurableSpace.measurableSet_comap.mp (hf k (Finset.mem_insert_self k T))
    have hT_pre : ∀ t : ℕ, ∃ V : Set (B → SiteEnv), MeasurableSet V ∧
        (t ∈ T → (fun ω : ℤ → SiteEnv ↦ B.domRestrict ω) ⁻¹' V = f t) := by
      intro t
      by_cases ht : t ∈ T
      · obtain ⟨Vt, hVt, hVt_eq⟩ := MeasurableSpace.measurableSet_comap.mp (hfT t ht)
        let φt : (B → SiteEnv) → ({x : ℤ | x.natAbs = t} → SiteEnv) :=
          fun g y ↦ g ⟨y.1, Set.mem_biUnion ht y.2⟩
        exact ⟨φt ⁻¹' Vt, hVt.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _),
          fun _ ↦ by rw [← hVt_eq]; rfl⟩
      · exact ⟨∅, MeasurableSet.empty, fun h ↦ absurd h ht⟩
    choose Vt hVt hVt_eq using hT_pre
    let V : Set (B → SiteEnv) := ⋂ t ∈ T, Vt t
    have hV : MeasurableSet V := Finset.measurableSet_biInter T fun t _ ↦ hVt t
    have hV_eq : (fun ω : ℤ → SiteEnv ↦ B.domRestrict ω) ⁻¹' V = ⋂ t ∈ T, f t := by
      ext ω; simp only [V, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun h t ht ↦ hVt_eq t ht ▸ h t ht,
        fun h t ht ↦ by have hmem := h t ht; rwa [← hVt_eq t ht] at hmem⟩
    rw [← hU_eq, ← hV_eq]; exact hind.measure_inter_preimage_eq_mul U V hU hV

private lemma measurableSet_limsup_confineEvent_shell (γ : ℝ) :
    MeasurableSet[Filter.limsup shellSigma Filter.atTop]
      (Filter.limsup (confineEvent γ) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro K
  let Ftail : ℕ → Set (ℤ → SiteEnv) := fun M ↦
    {ω : ℤ → SiteEnv | ∀ x : ℤ, K ≤ x.natAbs → x.natAbs ≤ M →
      ∀ i < initCount ω x, particleDispStar γ ω x i ≤ M - x.natAbs}
  have hlimsup_eq :
      Filter.limsup (confineEvent γ) Filter.atTop = Filter.limsup Ftail Filter.atTop := by
    ext ω; simp only [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    refine ⟨fun h N ↦ let ⟨M, hMN, hM⟩ := h N; ⟨M, hMN, fun x _ hxM i hi ↦ hM x hxM i hi⟩,
      fun h N ↦ ?_⟩
    let Sinner : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    let bound : ℕ := Sinner.sup fun x ↦ x.natAbs +
      (Finset.range (initCount ω x)).sup fun i ↦ particleDispStar γ ω x i
    obtain ⟨M, hMN, hM⟩ := h (max N bound)
    refine ⟨M, (le_max_left N bound).trans hMN, fun x hxM i hi ↦ ?_⟩
    by_cases hxK : K ≤ x.natAbs
    · exact hM x hxK hxM i hi
    · have hxi : particleDispStar γ ω x i ≤
          (Finset.range (initCount ω x)).sup fun j ↦ particleDispStar γ ω x j :=
        Finset.le_sup (Finset.mem_range.mpr hi)
      have hxS : x ∈ Sinner := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hxb := (Nat.add_le_add_left hxi x.natAbs).trans
        (Finset.le_sup (f := fun y : ℤ ↦ y.natAbs +
          (Finset.range (initCount ω y)).sup fun i ↦ particleDispStar γ ω y i) hxS)
      have hleM := hxb.trans ((le_max_right N bound).trans hMN); omega
  have hFtail_meas : ∀ M : ℕ, MeasurableSet[⨆ k ≥ K, shellSigma k] (Ftail M) := fun M ↦ by
    let shellSites : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun x ↦ K ≤ x.natAbs
    have heq : Ftail M = ⋂ x ∈ shellSites, (fun ω ↦ ω x) ⁻¹' siteSafeStar γ (M - x.natAbs) := by
      ext ω
      simp only [Ftail, shellSites, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
        Finset.mem_Icc, Set.mem_preimage, mem_siteSafeStar_iff, initCount_def,
        particleDispStar_def, particleLife_def]
      exact ⟨fun h x hx i hi ↦ h x hx.2 (by omega) i hi,
        fun h x hxK hxM i hi ↦ h x ⟨⟨by omega, by omega⟩, hxK⟩ i hi⟩
    rw [heq]
    refine Finset.measurableSet_biInter shellSites fun x hx ↦ ?_
    have hmeas_eval : Measurable[shellSigma x.natAbs] (fun ω : ℤ → SiteEnv ↦ ω x) :=
      (measurable_pi_apply (⟨x, rfl⟩ : {y : ℤ | y.natAbs = x.natAbs})).comp
        (@Measurable.of_comap_le _ _ (shellSigma x.natAbs) _ _ le_rfl)
    exact (le_iSup₂ (f := fun k (_ : K ≤ k) ↦ shellSigma k) x.natAbs (Finset.mem_filter.mp hx).2) _
      ((measurableSet_siteSafeStar γ (M - x.natAbs)).preimage hmeas_eval)
  rw [hlimsup_eq, Filter.limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun M ↦
    MeasurableSet.iUnion fun _ ↦ hFtail_meas M

/-- Part (i) of the comparison criterion: if $\mathbb{E}[\eta] < \infty$ and
$\limsup_{n \to \infty} n\,\mathbb{P}(D^* \ge n) < (2\mathbb{E}[\eta])^{-1}$, then the frog
model dies out almost surely. -/
theorem frogDiesOut_ae_of_limsup_dispStar_lt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_fin : expectedEta μ_η < ⊤)
    (hlim : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispStar f_π γ r n) Filter.atTop <
      (2 * expectedEta μ_η)⁻¹) :
    frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogDiesOut γ ω} = 1 := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  have : IsProbabilityMeasure (frogMeasure μ_η f_π r) :=
    isProbabilityMeasure_frogMeasure hf_nn hf_int hr0 hr1
  rcases eq_or_ne (expectedEta μ_η) 0 with hη_zero | hη_nz
  · have hpos_zero := (expectedEta_eq_zero_iff μ_η).mp hη_zero
    have hμ_ae : ∀ᵐ k ∂μ_η, k = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun k hk ↦ ?_)
        (measure_iUnion_null fun m ↦ hpos_zero (m + 1) (Nat.succ_pos m))
      rw [Set.mem_ofPred_eq] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_singleton _⟩
    have hmp_site : MeasurePreserving (fun ω : ℤ → SiteEnv ↦ ω 0)
        (frogMeasure μ_η f_π r) (siteLaw μ_η f_π r) := by
      rw [frogMeasure_def]; exact measurePreserving_eval_infinitePi _ 0
    have hmp_eta : MeasurePreserving (Prod.fst : SiteEnv → ℕ) (siteLaw μ_η f_π r) μ_η := by
      rw [siteLaw_def]; exact measurePreserving_fst
    have hae_zero : ∀ᵐ ω ∂(frogMeasure μ_η f_π r), initCount ω 0 = 0 := by
      simp_rw [initCount_def]; exact (hmp_eta.comp hmp_site).quasiMeasurePreserving.ae hμ_ae
    have hae_dies : ∀ᵐ ω ∂(frogMeasure μ_η f_π r), frogDiesOut γ ω := by
      filter_upwards [hae_zero] with ω hω
      refine frogDiesOut_of_confined 0 fun x hx i hi ↦ ?_
      have hx0 : x = 0 := by omega
      subst hx0; rw [hω] at hi; omega
    exact le_antisymm prob_le_one (measure_univ.symm.trans_le
      (measure_mono_ae (hae_dies.mono fun _ h _ ↦ h)))
  · have hdiv := not_summable_confineEvent (γ := γ) hf_nn hf_int hγ hr0 hr1
      (pos_iff_ne_zero.mpr hη_nz) hη_fin hlim
    have hhalf := half_le_measureReal_limsup_confineEvent (γ := γ) hf_nn hf_int hr0 hr1 hdiv
    have hpos_lim : 0 < frogMeasure μ_η f_π r (Filter.limsup (confineEvent γ) Filter.atTop) :=
      (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le (by norm_num) hhalf)).1
    have h01 := ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
      shellSigma_le (iIndep_shellSigma (μ_η := μ_η) hf_nn hf_int hr0 hr1)
      (measurableSet_limsup_confineEvent_shell γ)
    have hlim_one := h01.resolve_left hpos_lim.ne'
    have hsub : Filter.limsup (confineEvent γ) Filter.atTop ⊆
        {ω : ℤ → SiteEnv | frogDiesOut γ ω} := fun ω hω ↦ by
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
      obtain ⟨M, _, hM⟩ := hω 0; exact frogDiesOut_of_confined M hM
    exact le_antisymm prob_le_one (hlim_one.symm.le.trans (measure_mono hsub))

/-! ### 3. Part (ii): Directional and Overall Survival Criteria -/

private def siteExceedRightSet (γ : ℝ) (j : ℕ) : Set SiteEnv :=
  {s : SiteEnv | ∃ i < s.1, j ≤ dispRight (s.2 i).2 (weibullLife γ (s.2 i).1.1 (s.2 i).1.2)}

private lemma measurableSet_siteExceedRightSet (γ : ℝ) (j : ℕ) :
    MeasurableSet (siteExceedRightSet γ j) :=
  measurableSet_site_exists_particle_mem (measurableSet_particleDispRight_ge γ j)

private def badRightEvent (γ : ℝ) (M : ℕ) : Set (ℤ → SiteEnv) :=
  {ω : ℤ → SiteEnv | ∀ x ∈ Finset.Ico 1 M, ∀ i < initCount ω x,
    (x : ℤ) + (particleDispRight γ ω x i : ℤ) < (M : ℤ)}

private lemma badRightEvent_eq_pi (γ : ℝ) (M : ℕ) :
    badRightEvent γ M =
      ((Finset.Ico 1 M).image (fun x : ℕ ↦ (x : ℤ)) : Set ℤ).pi
        fun z ↦ (siteExceedRightSet γ (M - z.toNat))ᶜ := by
  ext ω
  simp only [badRightEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
    Finset.mem_Ico, forall_exists_index, and_imp, initCount_def, particleDispRight_def,
    particleLife_def]
  constructor
  · rintro h z x hx1 hxM rfl
    simp only [Int.toNat_natCast, siteExceedRightSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_exists, not_and, not_le]
    intro i hi; have hxi := h x hx1 hxM i hi; omega
  · rintro h x hx1 hxM i hi
    have hz := h (x : ℤ) x hx1 hxM rfl
    simp only [Int.toNat_natCast, siteExceedRightSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_exists, not_and, not_le] at hz
    have := hz i hi; omega

private lemma measurableSet_badRightEvent (γ : ℝ) (M : ℕ) : MeasurableSet (badRightEvent γ M) := by
  rw [badRightEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    (measurableSet_siteExceedRightSet γ _).compl

private lemma frogMeasure_badRightEvent_eq {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    (frogMeasure μ_η f_π r).real (badRightEvent γ M) =
      ∏ j ∈ Finset.Ico 1 M, (1 - (siteLaw μ_η f_π r).real (siteExceedRightSet γ j)) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  rw [measureReal_def, badRightEvent_eq_pi, frogMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ (measurableSet_siteExceedRightSet γ _).compl),
    Finset.prod_image (fun _ _ _ _ h ↦ Nat.cast_injective h), ENNReal.toReal_prod]
  refine Finset.prod_bij (fun x _ ↦ M - x) (fun x hx ↦ by rw [Finset.mem_Ico] at hx ⊢; omega)
    (fun x₁ hx₁ x₂ hx₂ _ ↦ by rw [Finset.mem_Ico] at hx₁ hx₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact ⟨M - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun x _ ↦ by
      simp only [Int.toNat_natCast, ← measureReal_def]
      exact probReal_compl_eq_one_sub (measurableSet_siteExceedRightSet γ (M - x))

private lemma log_sub_log_le_sum_one_div_Ico {N₁ M : ℕ} (hN₁ : 1 ≤ N₁) (hM : N₁ ≤ M) :
    Real.log (M : ℝ) - Real.log (N₁ : ℝ) ≤ ∑ j ∈ Finset.Ico N₁ M, (1 : ℝ) / (j : ℝ) := by
  have hpt : ∀ j ∈ Finset.Ico N₁ M,
      Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := by have := hN₁.trans (Finset.mem_Ico.mp hj).1; positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog
    exact hlog.trans_eq (by field_simp; ring)
  calc Real.log (M : ℝ) - Real.log (N₁ : ℝ)
      = ∑ j ∈ Finset.Ico N₁ M, (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (Finset.sum_Ico_sub (fun j : ℕ ↦ Real.log (j : ℝ)) hM).symm
    _ ≤ ∑ j ∈ Finset.Ico N₁ M, (1 : ℝ) / (j : ℝ) := Finset.sum_le_sum hpt

private lemma probDispRight_pos_of_liminf_gt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop) (m : ℕ) :
    0 < probDispRight f_π γ r m := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf (lt_of_le_of_lt bot_le hlim))
  have hpos_max : 0 < probDispRight f_π γ r (max m N) := by
    by_contra! hle
    have hz := hN (max m N) (le_max_right m N)
    rw [nonpos_iff_eq_zero.mp hle, mul_zero] at hz; exact lt_irrefl 0 hz
  exact lt_of_lt_of_le hpos_max (probDispRight_antitone f_π γ r (le_max_left m N))

private lemma one_sub_pow_ge_linear {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {K : ℕ} {ε : ℝ} (hKp : (K : ℝ) * p ≤ ε) {k : ℕ} (hk : k < K) :
    (1 - ε) * (k : ℝ) * p ≤ 1 - (1 - p) ^ k := by
  have hgeom : 1 - (1 - p) ^ k = p * ∑ m ∈ Finset.range k, (1 - p) ^ m := by
    linear_combination geom_sum_mul (1 - p) k
  have hsum : (k : ℝ) * (1 - ε) ≤ ∑ m ∈ Finset.range k, (1 - p) ^ m := by
    refine le_trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm_le : (m : ℝ) ≤ K := by exact_mod_cast ((Finset.mem_range.mp hm).trans hk).le
    have hbern : 1 + (m : ℝ) * (-p) ≤ (1 + (-p)) ^ m := one_add_mul_le_pow (by linarith) m
    rw [← sub_eq_add_neg] at hbern
    linarith [(mul_le_mul_of_nonneg_right hm_le hp0).trans hKp]
  calc (1 - ε) * (k : ℝ) * p = p * ((k : ℝ) * (1 - ε)) := by ring
    _ ≤ 1 - (1 - p) ^ k := hgeom ▸ mul_le_mul_of_nonneg_left hsum hp0

private lemma exists_linear_lower_dispRight {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop) :
    ∃ (δ : ℝ) (N₁ : ℕ), 0 < δ ∧ 1 ≤ N₁ ∧
      ∀ j ≥ N₁, (1 + δ) / (j : ℝ) ≤ (siteLaw μ_η f_π r).real (siteExceedRightSet γ j) := by
  have : IsProbabilityMeasure (particleLaw f_π r) :=
    isProbabilityMeasure_particleLaw hf_nn hf_int hr0 hr1
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  obtain ⟨x₁, hx₁_gt, hx₁_lt⟩ := exists_between hlim
  obtain ⟨x₂, hx₂_gt, hx₂_lt⟩ := exists_between hx₁_lt
  have hx₁_pos : 0 < x₁ := lt_of_le_of_lt bot_le hx₁_gt
  have hx₂_ne_top : x₂ ≠ ⊤ := (hx₂_lt.trans_le le_top).ne
  have hx₁_ne_top : x₁ ≠ ⊤ := ((hx₂_gt.trans hx₂_lt).trans_le le_top).ne
  let a : ℝ := x₁.toReal
  let b : ℝ := x₂.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hx₁_pos.ne' hx₁_ne_top
  have hab : a < b := ENNReal.toReal_strict_mono hx₂_ne_top hx₂_gt
  have hb_pos : 0 < b := ha_pos.trans hab
  have hEη_gt : ENNReal.ofReal a⁻¹ < expectedEta μ_η := by
    rw [ENNReal.ofReal_inv_of_pos ha_pos, ENNReal.ofReal_toReal hx₁_ne_top]
    exact ENNReal.inv_lt_iff_inv_lt.mp hx₁_gt
  rw [expectedEta_eq_tsum, tsum_eq_iSup_sum] at hEη_gt
  obtain ⟨s₀, hs₀⟩ := lt_iSup_iff.mp hEη_gt
  let K : ℕ := s₀.sup id + 1
  let EK : ℝ := ∑ k ∈ Finset.range K, (k : ℝ) * (μ_η {k}).toReal
  have hEK_eq : ∑ k ∈ Finset.range K, (k : ℝ≥0∞) * μ_η {k} = ENNReal.ofReal EK := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top μ_η _)]
  have hEK_gt : a⁻¹ < EK := by
    have hlt := hs₀.trans_le (Finset.sum_le_sum_of_subset fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
    rw [hEK_eq] at hlt
    have hEK_pos_enn : 0 < ENNReal.ofReal EK := bot_le.trans_lt hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hEK_pos_enn)).mp hlt
  have hEK_pos : 0 < EK := (inv_pos.mpr ha_pos).trans hEK_gt
  have h1_lt_EKb : 1 < EK * b :=
    ((inv_lt_iff_one_lt_mul₀ ha_pos).mp hEK_gt).trans (mul_lt_mul_of_pos_left hab hEK_pos)
  let δ : ℝ := (EK * b - 1) / 2
  let ε : ℝ := 1 - (1 + δ) / (EK * b)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hε_pos : 0 < ε := by
    dsimp [ε]; rw [sub_pos, div_lt_one (by linarith)]; dsimp [δ]; linarith
  have h1ε_pos : 0 < 1 - ε := by
    dsimp [ε]; rw [sub_sub_cancel]; exact div_pos (by linarith) (by linarith)
  have hθ_eq : (1 - ε) * EK * b = 1 + δ := by dsimp [ε]; field_simp; ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hx₂_lt)
  have ht_zero : Tendsto (fun n : ℕ ↦ (K : ℝ) * (probDispRight f_π γ r n).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_probDispRight_atTop_zero hf_nn hf_int hγ hr0 hr1)).const_mul (K : ℝ)
  obtain ⟨N_z, hN_z⟩ := eventually_atTop.mp (ht_zero.eventually (Iic_mem_nhds hε_pos))
  let N₁ : ℕ := max (max N₀ N_z) 1
  refine ⟨δ, N₁, hδ_pos, le_max_right _ _, fun j hj ↦ ?_⟩
  let p : ℝ := (probDispRight f_π γ r j).toReal
  have hp_le1 : probDispRight f_π γ r j ≤ 1 := by rw [probDispRight_def]; exact prob_le_one
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le1)
  have hp_gt : b / (j : ℝ) < p := by
    have hj_pos : (0 : ℝ) < j := by
      have : 1 ≤ j := (le_max_right _ _).trans hj; positivity
    have hxb := hN₀ j (((le_max_left _ _).trans (le_max_left _ _)).trans hj)
    rw [← ENNReal.ofReal_toReal hx₂_ne_top, ← ENNReal.ofReal_natCast j,
      ← ENNReal.ofReal_toReal (probDispRight_ne_top hf_nn hf_int hr0 hr1 j),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg j)] at hxb
    have hjp_pos : 0 < (j : ℝ) * p :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hb_pos).trans hxb)
    exact (div_lt_iff₀' hj_pos).mpr ((ENNReal.ofReal_lt_ofReal_iff hjp_pos).mp hxb)
  have hq_eq : siteLaw μ_η f_π r (siteExceedRightSet γ j) =
      ∑' k : ℕ, μ_η {k} * (1 - (1 - probDispRight f_π γ r j) ^ k) := by
    rw [siteExceedRightSet, siteLaw_exists_dispRight_ge hf_nn hf_int hr0 hr1 j,
      one_sub_tsum_one_sub_pow_eq]
  have hsumK_real : ∑ k ∈ Finset.range K, (μ_η {k}).toReal * (1 - (1 - p) ^ k) ≤
      (siteLaw μ_η f_π r).real (siteExceedRightSet γ j) := by
    have hle_enn : ∑ k ∈ Finset.range K, μ_η {k} * (1 - (1 - probDispRight f_π γ r j) ^ k) ≤
        siteLaw μ_η f_π r (siteExceedRightSet γ j) := by
      rw [hq_eq]; exact sum_le_tsum (Finset.range K)
    have hr := ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    rw [← measureReal_def] at hr
    refine hr.trans_eq' ?_
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (by simp))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (pow_le_one' tsub_le_self k) (by simp),
        ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hp_le1 (by simp),
        ENNReal.toReal_one]
  have hlin_sum : (1 - ε) * EK * p ≤
      ∑ k ∈ Finset.range K, (μ_η {k}).toReal * (1 - (1 - p) ^ k) := by
    calc (1 - ε) * EK * p
        = ∑ k ∈ Finset.range K, (μ_η {k}).toReal * ((1 - ε) * (k : ℝ) * p) := by
          dsimp [EK]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range K, (μ_η {k}).toReal * (1 - (1 - p) ^ k) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (one_sub_pow_ge_linear ENNReal.toReal_nonneg hp1
              (hN_z j (((le_max_right _ _).trans (le_max_left _ _)).trans hj))
              (Finset.mem_range.mp hk)) ENNReal.toReal_nonneg
  calc (1 + δ) / (j : ℝ) = (1 - ε) * EK * (b / (j : ℝ)) := by rw [← hθ_eq]; ring
    _ ≤ (1 - ε) * EK * p := mul_le_mul_of_nonneg_left hp_gt.le (mul_nonneg h1ε_pos.le hEK_pos.le)
    _ ≤ (siteLaw μ_η f_π r).real (siteExceedRightSet γ j) := hlin_sum.trans hsumK_real

private lemma summable_badRightEvent {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop) :
    Summable (fun M : ℕ ↦ (frogMeasure μ_η f_π r).real (badRightEvent γ M)) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  obtain ⟨δ, N₁, hδ_pos, hN₁_ge1, hqR_ge⟩ :=
    exists_linear_lower_dispRight (γ := γ) hf_nn hf_int hγ hr0 hr1 hlim
  let qR : ℕ → ℝ := fun j ↦ (siteLaw μ_η f_π r).real (siteExceedRightSet γ j)
  have hM_bound : ∀ M ≥ N₁, (frogMeasure μ_η f_π r).real (badRightEvent γ M) ≤
      (N₁ : ℝ) ^ (1 + δ) * (M : ℝ) ^ (-(1 + δ)) := by
    intro M hM
    rw [frogMeasure_badRightEvent_eq hf_nn hf_int hr0 hr1 M]
    have hprod_le : ∏ j ∈ Finset.Ico 1 M, (1 - qR j) ≤ ∏ j ∈ Finset.Ico N₁ M, (1 - qR j) :=
      Finset.prod_mono_of_subset_of_le_one₀ (Finset.Ico_subset_Ico hN₁_ge1 le_rfl)
        (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one) (fun _ _ ↦ le_rfl)
        (fun _ _ _ ↦ sub_le_self 1 measureReal_nonneg)
    have hexp_le : ∏ j ∈ Finset.Ico N₁ M, (1 - qR j) ≤ ∏ j ∈ Finset.Ico N₁ M, Real.exp (-qR j) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one)
        fun j _ ↦ Real.one_sub_le_exp_neg (qR j)
    have hsum_ge : (1 + δ) * (Real.log (M : ℝ) - Real.log (N₁ : ℝ)) ≤
        ∑ j ∈ Finset.Ico N₁ M, qR j :=
      calc (1 + δ) * (Real.log (M : ℝ) - Real.log (N₁ : ℝ))
          ≤ (1 + δ) * ∑ j ∈ Finset.Ico N₁ M, (1 : ℝ) / (j : ℝ) :=
            mul_le_mul_of_nonneg_left (log_sub_log_le_sum_one_div_Ico hN₁_ge1 hM) (by positivity)
        _ = ∑ j ∈ Finset.Ico N₁ M, (1 + δ) / (j : ℝ) := by
            rw [Finset.mul_sum]; congr 1 with j; ring
        _ ≤ ∑ j ∈ Finset.Ico N₁ M, qR j :=
            Finset.sum_le_sum fun j hj ↦ hqR_ge j (Finset.mem_Ico.mp hj).1
    have hM_pos : (0 : ℝ) < M := by have : 1 ≤ M := hN₁_ge1.trans hM; positivity
    have hN₁_pos : (0 : ℝ) < N₁ := by positivity
    calc ∏ j ∈ Finset.Ico 1 M, (1 - qR j)
        ≤ ∏ j ∈ Finset.Ico N₁ M, Real.exp (-qR j) := hprod_le.trans hexp_le
      _ = Real.exp (-∑ j ∈ Finset.Ico N₁ M, qR j) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-((1 + δ) * (Real.log (M : ℝ) - Real.log (N₁ : ℝ)))) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_ge)
      _ = (N₁ : ℝ) ^ (1 + δ) * (M : ℝ) ^ (-(1 + δ)) := by
          rw [Real.rpow_def_of_pos hN₁_pos, Real.rpow_def_of_pos hM_pos, ← Real.exp_add]
          congr 1; ring
  have hrpow :=
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1)).mul_left ((N₁ : ℝ) ^ (1 + δ))
  rw [← summable_nat_add_iff N₁] at hrpow ⊢
  exact hrpow.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun M ↦
    hM_bound (M + N₁) (Nat.le_add_left N₁ M)

private lemma siteLaw_exists_dispRight_ge_pos {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hη_pos : μ_η {0} < 1)
    {M₀ : ℕ} (hp_pos : 0 < probDispRight f_π γ r M₀) :
    0 < siteLaw μ_η f_π r (siteExceedRightSet γ M₀) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 0 < μ_η {k} := by
    by_contra! hno
    have h1 := tsum_singleton_eq_one μ_η
    rw [tsum_eq_single 0 fun k hk ↦ nonpos_iff_eq_zero.mp (hno k (Nat.pos_of_ne_zero hk))] at h1
    exact hη_pos.ne h1
  obtain ⟨k, hk1, hk_pos⟩ := hex
  have hpow_lt1 : (1 - probDispRight f_π γ r M₀) ^ k < 1 :=
    (pow_le_of_le_one bot_le tsub_le_self (Nat.one_le_iff_ne_zero.mp hk1)).trans_lt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp_pos.ne')
  have heq : siteLaw μ_η f_π r (siteExceedRightSet γ M₀) =
      ∑' m : ℕ, μ_η {m} * (1 - (1 - probDispRight f_π γ r M₀) ^ m) := by
    rw [siteExceedRightSet, siteLaw_exists_dispRight_ge hf_nn hf_int hr0 hr1 M₀,
      one_sub_tsum_one_sub_pow_eq]
  rw [heq]
  exact lt_of_lt_of_le (ENNReal.mul_pos hk_pos.ne' (tsub_pos_of_lt hpow_lt1).ne')
    (le_tsum (fun m ↦ μ_η {m} * (1 - (1 - probDispRight f_π γ r M₀) ^ m)) k)

private lemma exists_goodTail_pos_and_indep {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsum : Summable (fun M : ℕ ↦ (frogMeasure μ_η f_π r).real (badRightEvent γ M))) :
    ∃ M₀ ≥ 2,
      0 < frogMeasure μ_η f_π r (⋂ M ≥ M₀, (badRightEvent γ M)ᶜ) ∧
      IndepSet {ω : ℤ → SiteEnv | ∃ i < initCount ω 0, M₀ ≤ particleDispRight γ ω 0 i}
        (⋂ M ≥ M₀, (badRightEvent γ M)ᶜ) (frogMeasure μ_η f_π r) := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  let P := frogMeasure μ_η f_π r
  have : IsProbabilityMeasure P := isProbabilityMeasure_frogMeasure hf_nn hf_int hr0 hr1
  have hgood_one : P (⋃ M₁ : ℕ, ⋂ M ≥ M₁, (badRightEvent γ M)ᶜ) = 1 := by
    have hunion : (⋃ M₁ : ℕ, ⋂ M ≥ M₁, (badRightEvent γ M)ᶜ) =
        (Filter.limsup (badRightEvent γ) Filter.atTop)ᶜ := by
      ext ω; simp [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    have hm : MeasurableSet (Filter.limsup (badRightEvent γ) Filter.atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]; simp only [iInf_eq_iInter, iSup_eq_iUnion]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun M ↦
        MeasurableSet.iUnion fun _ ↦ measurableSet_badRightEvent γ M
    rw [hunion, prob_compl_eq_one_sub hm, measure_limsup_eq_zero_of_summable_measureReal hsum,
      tsub_zero]
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, 0 < P (⋂ M ≥ M₁, (badRightEvent γ M)ᶜ) := by
    by_contra! hno; rw [measure_iUnion_null fun M₁ ↦ nonpos_iff_eq_zero.mp (hno M₁)] at hgood_one
    exact zero_ne_one hgood_one
  let M₀ : ℕ := max M₁ 2
  have hM₀_pos : 0 < P (⋂ M ≥ M₀, (badRightEvent γ M)ᶜ) := lt_of_lt_of_le hM₁
    (measure_mono (iInter₂_mono' fun M hM ↦ ⟨M, (le_max_left M₁ 2).trans hM, Subset.rfl⟩))
  let S : Set ℤ := {0}
  let T : Set ℤ := {x : ℤ | 1 ≤ x}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, T, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hxS hxT; omega
  have hind : IndepFun (fun ω : ℤ → SiteEnv ↦ S.domRestrict ω)
      (fun ω : ℤ → SiteEnv ↦ T.domRestrict ω) P := by
    rw [show P = Measure.infinitePi (fun _ : ℤ ↦ siteLaw μ_η f_π r) from frogMeasure_def _ _ _]
    exact TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ siteLaw μ_η f_π r) hST
  let U : Set (S → SiteEnv) :=
    {g : S → SiteEnv | g (⟨0, Set.mem_singleton 0⟩ : S) ∈ siteExceedRightSet γ M₀}
  let badT : ℕ → Set (T → SiteEnv) := fun M ↦ ⋂ (x : ℕ) (hx1 : 1 ≤ x) (_ : x < M),
    (fun g : T → SiteEnv ↦ g ⟨(x : ℤ), by simpa [T] using hx1⟩) ⁻¹'
      (siteExceedRightSet γ (M - x))ᶜ
  let V : Set (T → SiteEnv) := ⋂ M ≥ M₀, (badT M)ᶜ
  have hU_pre : (fun ω : ℤ → SiteEnv ↦ S.domRestrict ω) ⁻¹' U =
      {ω : ℤ → SiteEnv | ∃ i < initCount ω 0, M₀ ≤ particleDispRight γ ω 0 i} := by
    ext ω; simp [U, siteExceedRightSet, initCount_def, particleDispRight_def, particleLife_def]
  have hV_pre : (fun ω : ℤ → SiteEnv ↦ T.domRestrict ω) ⁻¹' V =
      ⋂ M ≥ M₀, (badRightEvent γ M)ᶜ := by
    ext ω; simp only [V, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
    refine forall₂_congr fun M _ ↦ not_congr ?_
    have heq : (fun ω : ℤ → SiteEnv ↦ T.domRestrict ω) ⁻¹' badT M = badRightEvent γ M := by
      ext ω'
      simp only [badT, badRightEvent, Set.mem_preimage, Set.mem_iInter, Finset.mem_Ico,
        siteExceedRightSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_le,
        initCount_def, particleDispRight_def, particleLife_def, Set.domRestrict_apply]
      exact ⟨fun h x hx i hi ↦ by have := h x hx.1 hx.2 i hi; omega,
        fun h x hx1 hxM i hi ↦ by have := h x ⟨hx1, hxM⟩ i hi; omega⟩
    exact Set.ext_iff.mp heq ω
  have hU_meas : MeasurableSet U :=
    (measurableSet_siteExceedRightSet γ M₀).preimage
      (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : S))
  have hV_meas : MeasurableSet V :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iInter fun _ ↦
      (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun hx1 ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_siteExceedRightSet γ (M - x)).compl.preimage
          (measurable_pi_apply (⟨(x : ℤ), by simpa [T] using hx1⟩ : T))).compl
  refine ⟨M₀, le_max_right M₁ 2, hM₀_pos, ?_⟩
  rw [← hU_pre, ← hV_pre]
  exact hind.indepSet_of_measurableSet
    (MeasurableSpace.measurableSet_comap.mpr ⟨U, hU_meas, rfl⟩)
    (MeasurableSpace.measurableSet_comap.mpr ⟨V, hV_meas, rfl⟩)

private lemma frogSurvives_pos_of_ae_imp {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {E : Set (ℤ → SiteEnv)} (hE_pos : 0 < frogMeasure μ_η f_π r E)
    (himp : ∀ ω : ℤ → SiteEnv,
      (∀ x i m, ((ω x).2 i).2 m = 1 ∨ ((ω x).2 i).2 m = -1) → ω ∈ E → frogSurvives γ ω) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  refine hE_pos.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with ω hs hω
  exact himp ω hs hω

/-- Part (ii), rightward case: if $\mathbb{P}(\eta = 0) < 1$ and
$(\mathbb{E}[\eta])^{-1} < \liminf_{n \to \infty} n\,\mathbb{P}(D^\to \ge n)$, then the frog
model survives rightward with positive probability. -/
theorem frogSurvivesRight_pos_of_liminf_dispRight_gt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : μ_η {0} < 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} := by
  have : IsProbabilityMeasure (siteLaw μ_η f_π r) :=
    isProbabilityMeasure_siteLaw hf_nn hf_int hr0 hr1
  let P := frogMeasure μ_η f_π r
  have : IsProbabilityMeasure P := isProbabilityMeasure_frogMeasure hf_nn hf_int hr0 hr1
  have hsum := summable_badRightEvent (γ := γ) hf_nn hf_int hγ hr0 hr1 hlim
  obtain ⟨M₀, _, hgood_pos, hind⟩ :=
    exists_goodTail_pos_and_indep (γ := γ) hf_nn hf_int hr0 hr1 hsum
  let Eseed : Set (ℤ → SiteEnv) :=
    {ω : ℤ → SiteEnv | ∃ i < initCount ω 0, M₀ ≤ particleDispRight γ ω 0 i}
  let Gtail : Set (ℤ → SiteEnv) := ⋂ M ≥ M₀, (badRightEvent γ M)ᶜ
  have hmp0 : MeasurePreserving (fun ω : ℤ → SiteEnv ↦ ω 0) P (siteLaw μ_η f_π r) := by
    rw [show P = Measure.infinitePi (fun _ : ℤ ↦ siteLaw μ_η f_π r) from frogMeasure_def _ _ _]
    exact measurePreserving_eval_infinitePi _ 0
  have hseed_eq : P Eseed = siteLaw μ_η f_π r (siteExceedRightSet γ M₀) := by
    have hpre : (fun ω : ℤ → SiteEnv ↦ ω 0) ⁻¹' siteExceedRightSet γ M₀ = Eseed := by
      ext ω
      simp [Eseed, siteExceedRightSet, initCount_def, particleDispRight_def, particleLife_def]
    rw [← hpre, ← hmp0.measure_preimage (measurableSet_siteExceedRightSet γ M₀).nullMeasurableSet]
  have hseed_pos : 0 < P Eseed := hseed_eq ▸ siteLaw_exists_dispRight_ge_pos hf_nn hf_int hr0 hr1
    hη_pos (probDispRight_pos_of_liminf_gt hlim M₀)
  have hinter_pos : 0 < P (Eseed ∩ Gtail) :=
    hind.measure_inter_eq_mul ▸ ENNReal.mul_pos hseed_pos.ne' hgood_pos.ne'
  refine hinter_pos.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_step_frogMeasure (μ_η := μ_η) hf_nn hf_int hr0 hr1] with
    ω hstep ⟨hseed, htail⟩ y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases hy : y ≤ M₀
    · obtain ⟨i, hi, hdisp⟩ := hseed
      exact actTime_lt_top_of_particleDispRight hstep
        (by rw [actTime_zero]; exact WithTop.coe_lt_top 0) hi (by omega) (by omega)
    · have hnot_bad := Set.mem_iInter.mp (Set.mem_iInter.mp htail y) (by omega : M₀ ≤ y)
      rw [Set.mem_compl_iff, badRightEvent, Set.mem_ofPred_eq] at hnot_bad
      push Not at hnot_bad
      obtain ⟨x, hx, i, hi, hreach⟩ := hnot_bad
      exact actTime_lt_top_of_particleDispRight hstep (ih x (Finset.mem_Ico.mp hx).2) hi
        (by exact_mod_cast (Finset.mem_Ico.mp hx).2.le) hreach

/-- Part (ii), overall survival from the rightward criterion: under the rightward $\liminf$
condition, the frog model survives with positive probability. -/
theorem frogSurvives_pos_of_liminf_dispRight_gt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : μ_η {0} < 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} :=
  frogSurvives_pos_of_ae_imp hf_nn hf_int hr0 hr1
    (frogSurvivesRight_pos_of_liminf_dispRight_gt hf_nn hf_int hγ hr0 hr1 hη_pos hlim)
    fun _ hs hR ↦ hR.frogSurvives hs

/-- Part (ii), leftward case: if $\mathbb{P}(\eta = 0) < 1$ and
$(\mathbb{E}[\eta])^{-1} < \liminf_{n \to \infty} n\,\mathbb{P}(D^\leftarrow \ge n)$, then the
frog model survives leftward with positive probability. -/
theorem frogSurvivesLeft_pos_of_liminf_dispLeft_gt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : μ_η {0} < 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispLeft f_π γ r n) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
  have hlim' : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ (1 - r) n) Filter.atTop := by
    simpa only [probDispLeft_eq_probDispRight hf_nn hf_int hr0 hr1] using hlim
  have hR_pos := frogSurvivesRight_pos_of_liminf_dispRight_gt hf_nn hf_int hγ
    (sub_nonneg.mpr hr1) (by linarith) hη_pos hlim'
  have hmp := measurePreserving_reflectConfig (μ_η := μ_η) hf_nn hf_int hr0 hr1
  have hpre : reflectConfig ⁻¹' {ω : ℤ → SiteEnv | frogSurvivesRight γ ω} =
      {ω : ℤ → SiteEnv | frogSurvivesLeft γ ω} := by
    ext ω; simp [frogSurvivesRight_reflectConfig_iff]
  rwa [← hpre, hmp.measure_preimage (measurableSet_frogSurvivesRight γ).nullMeasurableSet]

/-- Part (ii), overall survival from the leftward criterion: under the leftward $\liminf$
condition, the frog model survives with positive probability. -/
theorem frogSurvives_pos_of_liminf_dispLeft_gt {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : μ_η {0} < 1)
    (hlim : (expectedEta μ_η)⁻¹ <
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispLeft f_π γ r n) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} :=
  frogSurvives_pos_of_ae_imp hf_nn hf_int hr0 hr1
    (frogSurvivesLeft_pos_of_liminf_dispLeft_gt hf_nn hf_int hγ hr0 hr1 hη_pos hlim)
    fun _ hs hL ↦ hL.frogSurvives hs

/-- Part (ii) of the comparison criterion: if $\mathbb{P}(\eta = 0) < 1$ and either
$(\mathbb{E}[\eta])^{-1} < \liminf_{n \to \infty} n\,\mathbb{P}(D^\to \ge n)$ or
$(\mathbb{E}[\eta])^{-1} < \liminf_{n \to \infty} n\,\mathbb{P}(D^\leftarrow \ge n)$ (with
$\infty^{-1} = 0$ in $\mathbb{R}_{\ge 0}^\infty$), then the frog model survives with positive
probability. -/
theorem frogSurvives_pos_of_criterion {μ_η : Measure ℕ} {f_π : ℝ → ℝ} {γ r : ℝ}
    [IsProbabilityMeasure μ_η]
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hγ : 0 < γ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hη_pos : μ_η {0} < 1)
    (hlim :
      (expectedEta μ_η)⁻¹ <
        Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispRight f_π γ r n) Filter.atTop ∨
      (expectedEta μ_η)⁻¹ <
        Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * probDispLeft f_π γ r n) Filter.atTop) :
    0 < frogMeasure μ_η f_π r {ω : ℤ → SiteEnv | frogSurvives γ ω} := by
  rcases hlim with hR | hL
  · exact frogSurvives_pos_of_liminf_dispRight_gt hf_nn hf_int hγ hr0 hr1 hη_pos hR
  · exact frogSurvives_pos_of_liminf_dispLeft_gt hf_nn hf_int hγ hr0 hr1 hη_pos hL

end Papers.arxiv_2606_11068
