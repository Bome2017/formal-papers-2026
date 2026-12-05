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

public import Papers.arxiv_2609_21985.DiagonalOMRate
public import PaperLib.Probability.Ergodic.KingmanSubadditive

import PaperLib.Dynamics.Ergodic.ProductErgodicity
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Asymptotic Optimal Matching Distance, Concentration, and Diagonal Rate

This module defines the asymptotic normalized Optimal Matching (OM) distance `\gamma(P, Q)` for
irreducible Markov chains and `\gamma^{\mathrm{mc}}(k, k')` for irreducible Hidden Markov Models
(HMMs), and establishes:
1. Almost sure and `L^1` convergence under stationary initial distributions, and almost sure
   convergence independent of initial distributions (`prop:convergence` and `prop:gen-concentration`
   (i)).
2. Non-vanishing of `\gamma(P, P)` on non-degenerate chains (`rmk:gamma-not-metric`).
3. Centered exponential concentration and `O(\sqrt{\log n / n})` diagonal convergence rate in
   terms of `\gamma` (`prop:concentration`, `prop:diagonal-rate`,
   `prop:gen-concentration` (ii)–(iii)).

## Main declarations

- `stationaryMeanOMHMM`, `omGammaHMM`, `stationaryMeanOM`, `omGamma`: finite-horizon stationary
  expectations and asymptotic normalized OM distances.
- `hmm_om_subadditive_convergence`, `ae_tendsto_om_div_hmm`, `ae_tendsto_om_div`: almost sure
  and `L^1` convergence (`prop:convergence`, `prop:gen-concentration` (i)).
- `exists_irredAperiodic_omGamma_self_pos`: witness that `\gamma(P, P) > 0`
  (`rmk:gamma-not-metric`).
- `om_concentration_centered`, `hmm_diagonal_om_rate_gamma`, `om_diagonal_rate`: centered
  concentration and diagonal convergence rate around `\gamma` (`prop:concentration`,
  `prop:diagonal-rate`, `prop:gen-concentration` (ii)–(iii)).

## Source correspondence

- `main.tex` (Sections 2.2–2.3, Section 4, Section 6.1, and
  Section 6.3):
  - `prop:convergence` and `prop:gen-concentration` (i): `hmm_om_subadditive_convergence`,
    `ae_tendsto_om_div_hmm`, `ae_tendsto_om_div`.
  - `rmk:gamma-not-metric`: `exists_irredAperiodic_omGamma_self_pos`.
  - `prop:concentration`: `om_concentration_centered`.
  - `prop:diagonal-rate` and `prop:gen-concentration` (iii): `om_diagonal_rate`,
    `hmm_diagonal_om_rate_gamma`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Asymptotic Normalized OM Distance and Ergodic Convergence -/

section AsymptoticConvergence

/-- Finite-horizon stationary expected OM distance
`\mathbb{E}_{\pi_1,\pi_2}[d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})]` for two independent irreducible
HMMs (defaulting to `0` if either transition matrix is not irreducible stochastic). -/
noncomputable def stationaryMeanOMHMM
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    (ν₁ : Measure U₁) (ν₂ : Measure U₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ₁ : Z₁ × U₁ → Alpha) (φ₂ : Z₂ × U₂ → Alpha)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) : ℝ :=
  @dite _ (IsIrredStochastic R₁ ∧ IsIrredStochastic R₂) (Classical.propDecidable _)
    (fun hR ↦
      let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR.1)
        R₁ hR.1.isStochasticMatrix ν₁
      let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR.2)
        R₂ hR.2.isStochasticMatrix ν₂
      ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) ∂(P₁.prod P₂))
    (fun _ ↦ 0)

/-- Unfolding formula for `stationaryMeanOMHMM`. -/
lemma stationaryMeanOMHMM_def
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    (ν₁ : Measure U₁) (ν₂ : Measure U₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ₁ : Z₁ × U₁ → Alpha) (φ₂ : Z₂ × U₂ → Alpha)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) :
    stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ n =
      @dite _ (IsIrredStochastic R₁ ∧ IsIrredStochastic R₂) (Classical.propDecidable _)
        (fun hR ↦
          let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR.1)
            R₁ hR.1.isStochasticMatrix ν₁
          let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR.2)
            R₂ hR.2.isStochasticMatrix ν₂
          ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) ∂(P₁.prod P₂))
        (fun _ ↦ 0) := rfl

/-- Asymptotic normalized OM distance `\gamma^{\mathrm{mc}}` for two irreducible HMMs, defined
as `\inf_{n \ge 1} \frac{1}{n} \mathbb{E}_{\pi_1,\pi_2}[d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})]`. -/
noncomputable def omGammaHMM
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    (ν₁ : Measure U₁) (ν₂ : Measure U₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ₁ : Z₁ × U₁ → Alpha) (φ₂ : Z₂ × U₂ → Alpha)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) : ℝ :=
  ⨅ n : ℕ+, stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ (n : ℕ) / ((n : ℕ) : ℝ)

/-- Unfolding formula for `omGammaHMM`. -/
lemma omGammaHMM_def
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    (R₁ : Matrix Z₁ Z₁ ℝ) (R₂ : Matrix Z₂ Z₂ ℝ)
    (ν₁ : Measure U₁) (ν₂ : Measure U₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (φ₁ : Z₁ × U₁ → Alpha) (φ₂ : Z₂ × U₂ → Alpha)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) :
    omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ =
      ⨅ n : ℕ+, stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ (n : ℕ) / ((n : ℕ) : ℝ) := rfl

/-- Finite-horizon stationary expected OM distance for two independent irreducible Markov chains
with transition matrices `P, Q` on `Alpha`. -/
noncomputable def stationaryMeanOM
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P Q : Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) : ℝ :=
  stationaryMeanOMHMM P Q (Measure.dirac (PUnit.unit : PUnit.{1}))
    (Measure.dirac (PUnit.unit : PUnit.{1})) Prod.fst Prod.fst cSub δ n

/-- Unfolding formula for `stationaryMeanOM`. -/
lemma stationaryMeanOM_def
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P Q : Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) :
    stationaryMeanOM P Q cSub δ n =
      stationaryMeanOMHMM P Q (Measure.dirac (PUnit.unit : PUnit.{1}))
        (Measure.dirac (PUnit.unit : PUnit.{1})) Prod.fst Prod.fst cSub δ n := rfl

/-- Asymptotic normalized OM distance `\gamma(P, Q)` for two irreducible Markov chains on `Alpha`.
-/
noncomputable def omGamma
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P Q : Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) : ℝ :=
  omGammaHMM P Q (Measure.dirac (PUnit.unit : PUnit.{1}))
    (Measure.dirac (PUnit.unit : PUnit.{1})) Prod.fst Prod.fst cSub δ

/-- Unfolding formula for `omGamma`. -/
lemma omGamma_def
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    (P Q : Matrix Alpha Alpha ℝ) (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) :
    omGamma P Q cSub δ =
      omGammaHMM P Q (Measure.dirac (PUnit.unit : PUnit.{1}))
        (Measure.dirac (PUnit.unit : PUnit.{1})) Prod.fst Prod.fst cSub δ := rfl

private lemma map_prod_fst_hmm_unit {Alpha : Type*} [MeasurableSpace Alpha]
    (mP mQ : Measure (ℕ → Alpha)) [IsProbabilityMeasure mP] [IsProbabilityMeasure mQ] :
    (((mP.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (PUnit.unit : PUnit.{1}))).prod
      (mQ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (PUnit.unit : PUnit.{1})))).map
      (Prod.map Prod.fst Prod.fst)) = mP.prod mQ := by
  let uMeas : Measure (ℕ → PUnit.{1}) :=
    Measure.infinitePi fun _ : ℕ ↦ Measure.dirac PUnit.unit
  have hfst : ∀ (m : Measure (ℕ → Alpha)), IsProbabilityMeasure m →
      (m.prod uMeas).map Prod.fst = m := fun m _ ↦ by
    simp only [Measure.map_fst_prod, measure_univ, one_smul]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hpre : Prod.map (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)
      (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha) ⁻¹' (s ×ˢ t) =
      (Prod.fst ⁻¹' s) ×ˢ (Prod.fst ⁻¹' t) := by ext; simp
  rw [Measure.map_apply (measurable_fst.prodMap measurable_fst) (hs.prod ht),
    hpre, Measure.prod_prod,
    ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst ht,
    hfst mP inferInstance, hfst mQ inferInstance]

lemma stationaryMeanOM_eq_integral
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {P Q : Matrix Alpha Alpha ℝ} (hP : IsIrredStochastic P) (hQ : IsIrredStochastic Q)
    (cSub : Alpha → Alpha → ℝ) (δ : Alpha → ℝ) (n : ℕ) :
    stationaryMeanOM P Q cSub δ n =
      let mP := markovChainLaw (probDistToMeasure (stationaryDist P)
        (isProbDist_stationaryDist hP)) (stochasticToKernel P hP.isStochasticMatrix)
      let mQ := markovChainLaw (probDistToMeasure (stationaryDist Q)
        (isProbDist_stationaryDist hQ)) (stochasticToKernel Q hQ.isStochasticMatrix)
      ∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) ∂(mP.prod mQ) := by
  dsimp only
  rw [stationaryMeanOM_def, stationaryMeanOMHMM_def, dite_eq_left ⟨hP, hQ⟩]
  let mP := markovChainLaw (probDistToMeasure (stationaryDist P)
    (isProbDist_stationaryDist hP)) (stochasticToKernel P hP.isStochasticMatrix)
  let mQ := markovChainLaw (probDistToMeasure (stationaryDist Q)
    (isProbDist_stationaryDist hQ)) (stochasticToKernel Q hQ.isStochasticMatrix)
  have hm : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) := by
    change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
      fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1)))
    exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
      ((measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦
          (measurable_pi_apply j.1).comp
            (measurable_snd : Measurable (Prod.snd : (ℕ → Alpha) × (ℕ → Alpha) → ℕ → Alpha))))
  rw [← map_prod_fst_hmm_unit mP mQ,
    integral_map (measurable_fst.prodMap measurable_fst).aemeasurable hm.aestronglyMeasurable]
  rfl

private lemma prodMap_iterate_apply {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) (p : X × Y) :
    (Prod.map T S)^[n] p = (T^[n] p.1, S^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

private lemma limsup_eq_of_abs_sub_le_div {u v : ℕ → ℝ} {C : ℝ}
    (hub_u : ∀ n, 0 ≤ u n ∧ u n ≤ C) (hub_v : ∀ n, 0 ≤ v n ∧ v n ≤ C)
    (hdiff : ∀ n : ℕ, 1 ≤ n → |u n - v n| ≤ C / (n : ℝ)) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hle : ∀ a b : ℕ → ℝ,
      (∀ n, 0 ≤ a n ∧ a n ≤ C) → (∀ n, 0 ≤ b n ∧ b n ≤ C) →
      (∀ n : ℕ, 1 ≤ n → a n ≤ b n + C / (n : ℝ)) →
      Filter.limsup a atTop ≤ Filter.limsup b atTop := by
    intro a b ha hb hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let N : ℕ := Nat.ceil (C / ε) + 1
    have hev : ∀ᶠ n in atTop, a n ≤ b n + ε := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hCN : C / ε < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (C / ε) < n))
      have hdiv_le : C / (n : ℝ) ≤ ε := by
        rw [div_le_iff₀ hnpos]; rw [div_lt_iff₀ hε] at hCN; linarith
      linarith [hab n hn1]
    have hbd_a : IsBoundedUnder (· ≤ ·) atTop a :=
      Filter.isBoundedUnder_of ⟨C, fun n ↦ (ha n).2⟩
    have hcobd_a : IsCoboundedUnder (· ≤ ·) atTop a :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦ (ha n).1)
    have hbd_b : IsBoundedUnder (· ≤ ·) atTop b :=
      Filter.isBoundedUnder_of ⟨C, fun n ↦ (hb n).2⟩
    have hcobd_b : IsCoboundedUnder (· ≤ ·) atTop b :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n ↦ (hb n).1)
    refine (Filter.limsup_le_iff hcobd_a hbd_a).mpr fun y hy ↦ ?_
    have hev_b : ∀ᶠ n in atTop, b n < y - ε :=
      (Filter.limsup_le_iff hcobd_b hbd_b).mp le_rfl (y - ε) (by linarith)
    filter_upwards [hev, hev_b] with n h1 h2
    linarith
  exact le_antisymm
    (hle u v hub_u hub_v fun n hn ↦ by linarith [(abs_sub_le_iff.mp (hdiff n hn)).1])
    (hle v u hub_v hub_u fun n hn ↦ by linarith [(abs_sub_le_iff.mp (hdiff n hn)).2])

/-- Kingman subadditive ergodic convergence to the deterministic limit `\gamma^{\mathrm{mc}}` for
two independent stationary irreducible HMMs (`prop:convergence` Step 1 and
`prop:gen-concentration` (i)). -/
theorem hmm_om_subadditive_convergence
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredStochastic R₁) (hR₂ : IsIrredStochastic R₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let _ : Fintype Alpha := Fintype.ofFinite Alpha
    let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)
      R₁ hR₁.isStochasticMatrix ν₁
    let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)
      R₂ hR₂.isStochasticMatrix ν₂
    let γ := omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ
    0 ≤ γ ∧ γ ≤ maxSubst cSub ∧
      (∀ n : ℕ, 1 ≤ n → γ ≤ stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ n / (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ n / (n : ℝ))
        atTop (𝓝 γ) ∧
      (∀ᵐ ω ∂(P₁.prod P₂), Tendsto (fun n : ℕ ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ)) atTop (𝓝 γ)) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω,
        |omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
          (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ) - γ| ∂(P₁.prod P₂))
        atTop (𝓝 0) := by
  let instFinAlpha : Fintype Alpha := Fintype.ofFinite Alpha
  dsimp only
  let P₁ := hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)
    R₁ hR₁.isStochasticMatrix ν₁
  let P₂ := hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)
    R₂ hR₂.isStochasticMatrix ν₂
  let T₁ : (ℕ → Z₁) × (ℕ → U₁) → (ℕ → Z₁) × (ℕ → U₁) :=
    Prod.map (TauCeti.Probability.shift Z₁) (TauCeti.Probability.shift U₁)
  let T₂ : (ℕ → Z₂) × (ℕ → U₂) → (ℕ → Z₂) × (ℕ → U₂) :=
    Prod.map (TauCeti.Probability.shift Z₂) (TauCeti.Probability.shift U₂)
  let T := Prod.map T₁ T₂
  have hinv₁ := invariant_stationaryDist_measure hR₁
  have hinv₂ := invariant_stationaryDist_measure hR₂
  have hmp₁ : MeasurePreserving T₁ P₁ P₁ :=
    (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv₁).prod
      (Measure.isWeaklyMixing_shift_infinitePi_const ν₁).measurePreserving
  have hmp₂ : MeasurePreserving T₂ P₂ P₂ :=
    (Kernel.Invariant.measurePreserving_shift_markovChainLaw hinv₂).prod
      (Measure.isWeaklyMixing_shift_infinitePi_const ν₂).measurePreserving
  have hmp : MeasurePreserving T (P₁.prod P₂) (P₁.prod P₂) := hmp₁.prod hmp₂
  let F : ℕ → ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) → ℝ :=
    fun n ω ↦ omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
      (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ by
    change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
      fun ω : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) ↦
        ((fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1), (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1)))
    exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
      ((measurable_pi_iff.mpr fun i : Fin n ↦
          (measurable_hmmObs hφ₁ i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ (measurable_hmmObs hφ₂ j.1).comp measurable_snd))
  have hF_bounds : ∀ n ω, 0 ≤ F n ω ∧ F n ω ≤ maxSubst cSub * (n : ℝ) := fun n ω ↦
    ⟨omDissim_nonneg hcost.toIsOMCost _ _,
      omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn⟩
  have hF_int : ∀ n, Integrable (F n) (P₁.prod P₂) := fun n ↦
    Integrable.of_bound (hF_meas n).aestronglyMeasurable (maxSubst cSub * (n : ℝ))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hF_bounds n ω).1]; exact (hF_bounds n ω).2)
  have hF_sub : ∀ m n ω, F (m + n) ω ≤ F m ω + F n (T^[m] ω) := by
    intro m n ω
    have hsplit₁ : List.ofFn (fun i : Fin (m + n) ↦ hmmObs φ₁ ω.1 i.1) =
        List.ofFn (fun i : Fin m ↦ hmmObs φ₁ ω.1 i.1) ++
          List.ofFn (fun i : Fin n ↦ hmmObs φ₁ ((T^[m] ω).1) i.1) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      have hkm_all : k < m + n := by simpa only [List.length_ofFn] using hk1
      have hlen1 : (List.ofFn (fun i : Fin m ↦ hmmObs φ₁ ω.1 i.1)).length = m := List.length_ofFn
      simp only [List.getElem_ofFn, List.getElem_append, hlen1]
      split_ifs with hkm
      · rfl
      · dsimp only [T]
        rw [prodMap_iterate_apply]
        dsimp only [T₁]
        rw [prodMap_iterate_apply, hmmObs_apply, hmmObs_apply]
        dsimp only
        rw [shift_iterate_apply, shift_iterate_apply]
        have hk_eq : k - m + m = k := Nat.sub_add_cancel (Nat.le_of_not_lt hkm)
        rw [hk_eq]
    have hsplit₂ : List.ofFn (fun j : Fin (m + n) ↦ hmmObs φ₂ ω.2 j.1) =
        List.ofFn (fun j : Fin m ↦ hmmObs φ₂ ω.2 j.1) ++
          List.ofFn (fun j : Fin n ↦ hmmObs φ₂ ((T^[m] ω).2) j.1) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      have hkm_all : k < m + n := by simpa only [List.length_ofFn] using hk1
      have hlen2 : (List.ofFn (fun j : Fin m ↦ hmmObs φ₂ ω.2 j.1)).length = m := List.length_ofFn
      simp only [List.getElem_ofFn, List.getElem_append, hlen2]
      split_ifs with hkm
      · rfl
      · dsimp only [T]
        rw [prodMap_iterate_apply]
        dsimp only [T₂]
        rw [prodMap_iterate_apply, hmmObs_apply, hmmObs_apply]
        dsimp only
        rw [shift_iterate_apply, shift_iterate_apply]
        have hk_eq : k - m + m = k := Nat.sub_add_cancel (Nat.le_of_not_lt hkm)
        rw [hk_eq]
    dsimp only [F]
    rw [omDistVec_def, hsplit₁, hsplit₂]
    exact omDissim_append_le hcost.toIsOMCost _ _ _ _
  have hF_coc : IsSubadditiveCocycle T F (P₁.prod P₂) :=
    IsSubadditiveCocycle.of_forall_le (fun _ _ ↦ hF_int _) (fun _ _ _ _ ω ↦ hF_sub _ _ ω)
  have hbdd : BddBelow ((fun n : ℕ ↦ (∫ ω, F n ω ∂(P₁.prod P₂)) / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨n, _, rfl⟩
      exact div_nonneg (integral_nonneg (f := F n) fun ω ↦ (hF_bounds n ω).1) (Nat.cast_nonneg n)⟩
  obtain ⟨Fstar, -, hFstar_int, -, hFstar_ae, hFstar_L1, -, hFstar_int_eq, hFstar_mean⟩ :=
    hmp.exists_subadditive_limit hF_coc hbdd
  have hmean_eq : ∀ n : ℕ,
      stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ n = ∫ ω, F n ω ∂(P₁.prod P₂) := fun n ↦ by
    rw [stationaryMeanOMHMM_def, dite_eq_left ⟨hR₁, hR₂⟩]
  have hgamma_eq : omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ = subadditiveConstant F (P₁.prod P₂) := by
    rw [omGammaHMM_def, subadditiveConstant_def]
    have h1 : (⨅ n : ℕ+, stationaryMeanOMHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ (n : ℕ) / ((n : ℕ) : ℝ)) =
        ⨅ n : ℕ+, (∫ ω, F (n : ℕ) ω ∂(P₁.prod P₂)) / ((n : ℕ) : ℝ) := by
      congr 1; ext n; rw [hmean_eq]
    rw [h1]
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.nonempty_Ici.image _) ?_
      rintro _ ⟨n, hn : 1 ≤ n, rfl⟩
      exact ciInf_le ⟨0, by
        rintro _ ⟨m, rfl⟩
        exact div_nonneg (integral_nonneg (f := F (m : ℕ)) fun ω ↦ (hF_bounds (m : ℕ) ω).1)
          (Nat.cast_nonneg (m : ℕ))⟩ (⟨n, hn⟩ : ℕ+)
    · refine le_ciInf fun n ↦ csInf_le hbdd ⟨(n : ℕ), n.2, rfl⟩
  let gStar : ((ℕ → Z₁) × (ℕ → U₁)) × ((ℕ → Z₂) × (ℕ → U₂)) → ℝ :=
    fun ω ↦ Filter.limsup (fun n : ℕ ↦ F n ω / (n : ℝ)) atTop
  have hgStar_meas : Measurable gStar :=
    Measurable.limsup fun n ↦ (hF_meas n).div_const (n : ℝ)
  have hdiv_bounds : ∀ ω n, 0 ≤ F n ω / (n : ℝ) ∧ F n ω / (n : ℝ) ≤ maxSubst cSub := by
    intro ω n
    refine ⟨div_nonneg (hF_bounds n ω).1 (Nat.cast_nonneg n), ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [maxSubst_nonneg hcost.toIsOMCost]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hF_bounds n ω).2
  have hgStar_ae : Fstar =ᵐ[P₁.prod P₂] gStar := by
    filter_upwards [hFstar_ae] with ω hω
    exact hω.limsup_eq.symm
  have hgap_nn : 0 ≤ maxGapCost δ := maxGapCost_ins_nonneg hcost.toIsOMCost
  have hgStar_shift₁ : ∀ ω₁ ω₂, gStar (T₁ ω₁, ω₂) = gStar (ω₁, ω₂) := fun ω₁ ω₂ ↦
    limsup_eq_of_abs_sub_le_div (C := maxSubst cSub + 2 * maxGapCost δ)
      (fun n ↦ ⟨(hdiv_bounds _ n).1, (hdiv_bounds _ n).2.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hgap_nn))⟩)
      (fun n ↦ ⟨(hdiv_bounds _ n).1, (hdiv_bounds _ n).2.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hgap_nn))⟩)
      (fun n hn ↦ by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [← sub_div, abs_div, abs_of_pos hnpos]
        refine div_le_div_of_nonneg_right ?_ hnpos.le
        have hd := abs_omDistVec_shift_left_sub_le hcost.toIsOMCost n
          (hmmObs φ₁ ω₁) (hmmObs φ₂ ω₂)
        have hsym : |F n (T₁ ω₁, ω₂) - F n (ω₁, ω₂)| ≤ 2 * maxGapCost δ := by
          rw [abs_sub_comm]
          have hd' : |F n (ω₁, ω₂) - F n (T₁ ω₁, ω₂)| ≤ maxGapCost δ + maxGapCost δ := by
            simpa [F, T₁, hmmObs_apply, shift_apply, add_comm] using hd
          linarith
        exact hsym.trans (le_add_of_nonneg_left (maxSubst_nonneg hcost.toIsOMCost)))
  have hgStar_shift₂ : ∀ ω₁ ω₂, gStar (ω₁, T₂ ω₂) = gStar (ω₁, ω₂) := fun ω₁ ω₂ ↦
    limsup_eq_of_abs_sub_le_div (C := maxSubst cSub + 2 * maxGapCost δ)
      (fun n ↦ ⟨(hdiv_bounds _ n).1, (hdiv_bounds _ n).2.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hgap_nn))⟩)
      (fun n ↦ ⟨(hdiv_bounds _ n).1, (hdiv_bounds _ n).2.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hgap_nn))⟩)
      (fun n hn ↦ by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [← sub_div, abs_div, abs_of_pos hnpos]
        refine div_le_div_of_nonneg_right ?_ hnpos.le
        have hd := abs_omDistVec_shift_right_sub_le hcost.toIsOMCost n
          (hmmObs φ₁ ω₁) (hmmObs φ₂ ω₂)
        have hsym : |F n (ω₁, T₂ ω₂) - F n (ω₁, ω₂)| ≤ 2 * maxGapCost δ := by
          rw [abs_sub_comm]
          have hd' : |F n (ω₁, ω₂) - F n (ω₁, T₂ ω₂)| ≤ maxGapCost δ + maxGapCost δ := by
            simpa [F, T₂, hmmObs_apply, shift_apply, add_comm] using hd
          linarith
        exact hsym.trans (le_add_of_nonneg_left (maxSubst_nonneg hcost.toIsOMCost)))
  have instIrred₁ : (stochasticToKernel R₁ hR₁.isStochasticMatrix).IsIrreducible Measure.count :=
    isIrreducible_stochasticToKernel hR₁
  have instIrred₂ : (stochasticToKernel R₂ hR₂.isStochasticMatrix).IsIrreducible Measure.count :=
    isIrreducible_stochasticToKernel hR₂
  have herg₁ : Ergodic T₁ P₁ :=
    (Kernel.Invariant.ergodic_markovChainLaw_of_isIrreducible hinv₁).ergodic_prod_of_isWeaklyMixing
      (Measure.isWeaklyMixing_shift_infinitePi_const ν₁)
  have herg₂ : Ergodic T₂ P₂ :=
    (Kernel.Invariant.ergodic_markovChainLaw_of_isIrreducible hinv₂).ergodic_prod_of_isWeaklyMixing
      (Measure.isWeaklyMixing_shift_infinitePi_const ν₂)
  let h : (ℕ → Z₂) × (ℕ → U₂) → ℝ := fun ω₂ ↦ ∫ ω₁, gStar (ω₁, ω₂) ∂P₁
  have hh_meas : Measurable h := hgStar_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hh_inv : h ∘ T₂ =ᵐ[P₂] h :=
    Eventually.of_forall fun ω₂ ↦ by simp [h, hgStar_shift₂]
  obtain ⟨c₀, hc₀⟩ := herg₂.ae_eq_const_of_ae_eq_comp_ae hh_meas.aestronglyMeasurable hh_inv
  have hslice_ae : ∀ ω₂, (fun ω₁ ↦ gStar (ω₁, ω₂)) =ᵐ[P₁] Function.const _ (h ω₂) := by
    intro ω₂
    have hmeas₁ : Measurable (fun ω₁ ↦ gStar (ω₁, ω₂)) := hgStar_meas.comp measurable_prodMk_right
    obtain ⟨c, hc⟩ := herg₁.ae_eq_const_of_ae_eq_comp_ae hmeas₁.aestronglyMeasurable
      (Eventually.of_forall fun ω₁ ↦ by simp [hgStar_shift₁])
    have hint_c : h ω₂ = c := by dsimp only [h]; rw [integral_congr_ae hc]; simp
    rw [hint_c]; exact hc
  have hgStar_eq_meas : MeasurableSet {ω | gStar ω = c₀} :=
    measurableSet_eq_fun hgStar_meas measurable_const
  have hgStar_const : gStar =ᵐ[P₁.prod P₂] Function.const _ c₀ := by
    change ∀ᵐ ω ∂P₁.prod P₂, gStar ω = c₀
    rw [Measure.ae_prod_iff_ae_ae hgStar_eq_meas, Measure.ae_ae_comm hgStar_eq_meas]
    filter_upwards [hc₀] with ω₂ hω₂
    filter_upwards [hslice_ae ω₂] with ω₁ hω₁
    exact hω₁.trans hω₂
  have hFstar_const : Fstar =ᵐ[P₁.prod P₂] Function.const _ c₀ := hgStar_ae.trans hgStar_const
  have hc₀_eq : c₀ = omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ := by
    have hint1 : ∫ ω, Fstar ω ∂(P₁.prod P₂) = c₀ := by
      rw [integral_congr_ae hFstar_const]; simp
    rw [← hint1, hFstar_int_eq, ← hgamma_eq]
  have hFstar_gamma : Fstar =ᵐ[P₁.prod P₂] Function.const _ (omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ) :=
    hc₀_eq ▸ hFstar_const
  have hmean_gamma : Tendsto (fun n : ℕ ↦ (∫ ω, F n ω ∂(P₁.prod P₂)) / (n : ℝ)) atTop
      (𝓝 (omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ)) := hgamma_eq ▸ hFstar_mean
  have hgamma_nn : 0 ≤ omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ :=
    ge_of_tendsto hmean_gamma (Eventually.of_forall fun n ↦
      div_nonneg (integral_nonneg (f := F n) fun ω ↦ (hF_bounds n ω).1) (Nat.cast_nonneg n))
  have hgamma_le_M : omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ ≤ maxSubst cSub :=
    le_of_tendsto hmean_gamma (Eventually.of_forall fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [maxSubst_nonneg hcost.toIsOMCost]
      · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
          ((integral_mono (hF_int n) (integrable_const _) fun ω ↦ (hF_bounds n ω).2).trans_eq
            (by simp)))
  refine ⟨hgamma_nn, hgamma_le_M, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hgamma_eq, hmean_eq]
    exact subadditiveConstant_le_integral_div hbdd hn
  · simpa only [hgamma_eq, hmean_eq] using hFstar_mean
  · filter_upwards [hFstar_ae, hFstar_gamma] with ω hae hconst
    rwa [hconst] at hae
  · refine hFstar_L1.congr' ?_
    filter_upwards with n
    refine integral_congr_ae ?_
    filter_upwards [hFstar_gamma] with ω hconst
    simp [F, hconst]

/-- Almost sure convergence of `\frac{1}{n} d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})` to
`\gamma^{\mathrm{mc}}` for two independent irreducible HMMs with arbitrary initial distributions
(`prop:gen-concentration` (i)). -/
theorem ae_tendsto_om_div_hmm
    {Z₁ Z₂ U₁ U₂ Alpha : Type*}
    [Fintype Z₁] [Fintype Z₂] [DecidableEq Z₁] [DecidableEq Z₂] [Nonempty Z₁] [Nonempty Z₂]
    [Finite Alpha]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [MeasurableSingletonClass Z₁] [MeasurableSingletonClass Z₂]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R₁ : Matrix Z₁ Z₁ ℝ} {R₂ : Matrix Z₂ Z₂ ℝ}
    (hR₁ : IsIrredStochastic R₁) (hR₂ : IsIrredStochastic R₂)
    {μ₁ : Z₁ → ℝ} {μ₂ : Z₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    {ν₁ : Measure U₁} {ν₂ : Measure U₂} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {φ₁ : Z₁ × U₁ → Alpha} {φ₂ : Z₂ × U₂ → Alpha}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let Q₁ := hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁
    let Q₂ := hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂
    ∀ᵐ ω ∂(Q₁.prod Q₂), Tendsto (fun n : ℕ ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ₁ ω.1 i.1)
        (fun j : Fin n ↦ hmmObs φ₂ ω.2 j.1) / (n : ℝ))
      atTop (𝓝 (omGammaHMM R₁ R₂ ν₁ ν₂ φ₁ φ₂ cSub δ)) := by
  have hac :
      (hmmPathMeasure μ₁ hμ₁ R₁ hR₁.isStochasticMatrix ν₁).prod
        (hmmPathMeasure μ₂ hμ₂ R₂ hR₂.isStochasticMatrix ν₂) ≪
      (hmmPathMeasure (stationaryDist R₁) (isProbDist_stationaryDist hR₁)
        R₁ hR₁.isStochasticMatrix ν₁).prod
        (hmmPathMeasure (stationaryDist R₂) (isProbDist_stationaryDist hR₂)
          R₂ hR₂.isStochasticMatrix ν₂) :=
    (hmmPathMeasure_ac_stationary hR₁ hμ₁ ν₁).prod (hmmPathMeasure_ac_stationary hR₂ hμ₂ ν₂)
  exact hac ((hmm_om_subadditive_convergence hR₁ hR₂ hφ₁ hφ₂ hcost).2.2.2.2.1)

/-- Almost sure convergence of `\frac{1}{n} d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})` to
`\gamma(P, Q)` for two independent irreducible Markov chains with arbitrary initial distributions
(`prop:convergence`). -/
theorem ae_tendsto_om_div
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {P Q : Matrix Alpha Alpha ℝ} (hP : IsIrredStochastic P) (hQ : IsIrredStochastic Q)
    {μ μ' : Alpha → ℝ} (hμ : IsProbDist μ) (hμ' : IsProbDist μ')
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP.isStochasticMatrix)
    let mQ := markovChainLaw (probDistToMeasure μ' hμ') (stochasticToKernel Q hQ.isStochasticMatrix)
    ∀ᵐ ω : (ℕ → Alpha) × (ℕ → Alpha) ∂(mP.prod mQ),
      Tendsto (fun n : ℕ ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ))
        atTop (𝓝 (omGamma P Q cSub δ)) := by
  dsimp only
  have hae := ae_tendsto_om_div_hmm hP hQ hμ hμ'
    (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
    (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
    measurable_fst measurable_fst hcost
  let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP.isStochasticMatrix)
  let mQ := markovChainLaw (probDistToMeasure μ' hμ') (stochasticToKernel Q hQ.isStochasticMatrix)
  have hmeas_n : ∀ n : ℕ, Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ)) :=
    fun n ↦ by
      have hnum : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) := by
        change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
          omDistVec cSub δ δ p.1 p.2) ∘
          fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
            ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1)))
        exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
          ((measurable_pi_iff.mpr fun i : Fin n ↦
              (measurable_pi_apply i.1).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun j : Fin n ↦
              (measurable_pi_apply j.1).comp
                (measurable_snd : Measurable (Prod.snd : (ℕ → Alpha) × (ℕ → Alpha) → ℕ → Alpha))))
      exact hnum.div_const (n : ℝ)
  let S : Set ((ℕ → Alpha) × (ℕ → Alpha)) :=
    {ω | Tendsto (fun n : ℕ ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ))
      atTop (𝓝 (omGamma P Q cSub δ))}
  have hmeas_set : MeasurableSet S := measurableSet_tendsto _ hmeas_n
  rw [← map_prod_fst_hmm_unit mP mQ, ae_iff]
  change ((hmmPathMeasure μ hμ P hP.isStochasticMatrix (Measure.dirac PUnit.unit)).prod
    (hmmPathMeasure μ' hμ' Q hQ.isStochasticMatrix (Measure.dirac PUnit.unit))).map
    (Prod.map (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)
      (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)) Sᶜ = 0
  rw [Measure.map_apply (measurable_fst.prodMap measurable_fst) hmeas_set.compl]
  rw [ae_iff] at hae
  exact hae

end AsymptoticConvergence

/-! ### 2. Non-Degeneracy of `\gamma(P, P)`, Concentration, and Diagonal Rate -/

section NonMetricConcentrationAndRate

private lemma two_pow_le_two_mul_factorial (i : ℕ) : 2 ^ i ≤ 2 * i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · calc 2 * 2 ^ i ≤ 2 * (2 * i.factorial) := Nat.mul_le_mul_left 2 ih
        _ ≤ 2 * ((i + 1) * i.factorial) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))

private lemma choose_mul_two_pow_le (k i : ℕ) :
    2 ^ i * Nat.choose k i ≤ 2 * k ^ i := by
  have hdesc : i.factorial * Nat.choose k i ≤ k ^ i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k i
  calc 2 ^ i * Nat.choose k i
      ≤ (2 * i.factorial) * Nat.choose k i :=
        Nat.mul_le_mul_right _ (two_pow_le_two_mul_factorial i)
    _ = 2 * (i.factorial * Nat.choose k i) := by ring
    _ ≤ 2 * k ^ i := Nat.mul_le_mul_left 2 hdesc

private lemma sum_two_pow_range_le (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hrest : ∑ i ∈ Finset.range (k + 1), 2 ^ (k + 1 - (i + 1)) =
        ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; omega
    rw [hrest, pow_succ']
    linarith

private lemma succ_pow_le_four_mul_pow (k : ℕ) : (k + 1) ^ k ≤ 4 * k ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    refine Nat.le_of_mul_le_mul_left ?_ h2k_pos
    have hbin : (k + 1) ^ k = ∑ i ∈ Finset.range (k + 1), k ^ (k - i) * Nat.choose k i := by
      have h1 := add_pow 1 k k
      rw [add_comm 1 k] at h1
      simpa only [one_pow, one_mul, Nat.cast_id] using h1
    rw [hbin, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        2 ^ k * (k ^ (k - i) * Nat.choose k i) ≤ 2 * k ^ k * 2 ^ (k - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hik : i ≤ k := by omega
      have hsplit2 : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hik]
      have hsplitk : k ^ (k - i) * k ^ i = k ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hik]
      calc 2 ^ k * (k ^ (k - i) * Nat.choose k i)
          = 2 ^ (k - i) * k ^ (k - i) * (2 ^ i * Nat.choose k i) := by
            rw [hsplit2]; ring
        _ ≤ 2 ^ (k - i) * k ^ (k - i) * (2 * k ^ i) :=
            Nat.mul_le_mul_left _ (choose_mul_two_pow_le k i)
        _ = 2 * (k ^ (k - i) * k ^ i) * 2 ^ (k - i) := by ring
        _ = 2 * k ^ k * 2 ^ (k - i) := by rw [hsplitk]
    calc ∑ i ∈ Finset.range (k + 1), 2 ^ k * (k ^ (k - i) * Nat.choose k i)
        ≤ ∑ i ∈ Finset.range (k + 1), 2 * k ^ k * 2 ^ (k - i) :=
          Finset.sum_le_sum hterm
      _ = 2 * k ^ k * ∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * k ^ k * (2 * 2 ^ k) :=
          Nat.mul_le_mul_left _ (sum_two_pow_range_le k)
      _ = 2 ^ k * (4 * k ^ k) := by ring

private lemma pow_le_four_pow_factorial (k : ℕ) : k ^ k ≤ 4 ^ k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := by ring
      _ ≤ (k + 1) * (4 * k ^ k) :=
            Nat.mul_le_mul_left _ (succ_pow_le_four_mul_pow k)
      _ ≤ (k + 1) * (4 * (4 ^ k * k.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 ih)
      _ = 4 ^ (k + 1) * (k + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ]; ring

private lemma choose_le_two_pow_nine_mul {n k : ℕ} (hn : n ≤ 128 * k) :
    Nat.choose n k ≤ 2 ^ (9 * k) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    _ ≤ (128 * k) ^ k := Nat.pow_le_pow_left hn k
    _ = 128 ^ k * k ^ k := Nat.mul_pow 128 k k
    _ ≤ 128 ^ k * (4 ^ k * k.factorial) :=
          Nat.mul_le_mul_left _ (pow_le_four_pow_factorial k)
    _ = k.factorial * (128 ^ k * 4 ^ k) := by ring
    _ = k.factorial * (512 ^ k) := by rw [← Nat.mul_pow]
    _ = k.factorial * 2 ^ (9 * k) := by
          have h29 : (512 : ℕ) = 2 ^ 9 := by norm_num
          rw [h29, ← pow_mul]

/-- Non-degeneracy of `\gamma(P, P)` (`rmk:gamma-not-metric`): for i.i.d. uniform binary sequences
under the TraMineR/LCS cost scheme, `\gamma(P, P) > 0`, so `\gamma` is not a metric on laws. -/
theorem exists_irredAperiodic_omGamma_self_pos :
    ∃ (P : Matrix Bool Bool ℝ) (cSub : Bool → Bool → ℝ) (δ : Bool → ℝ),
      IsIrredAperiodicStochastic P ∧ IsMetricOMCost cSub δ δ ∧ 0 < omGamma P P cSub δ := by
  let P : Matrix Bool Bool ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let cSub : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 2
  let δ : Bool → ℝ := fun _ ↦ 1
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P :=
    ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [P]⟩
  have hP_prim : P.IsPrimitive :=
    ⟨hP_stoch.1, 1, zero_lt_one, fun _ _ ↦ by rw [pow_one]; dsimp [P]; norm_num⟩
  have hP : IsIrredAperiodicStochastic P :=
    ⟨hP_stoch, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hP_prim⟩
  have hcost : IsMetricOMCost cSub δ δ := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b; dsimp [cSub]; split_ifs <;> norm_num
    · intro a; simp [cSub]
    · intro a b; dsimp [cSub]; split_ifs with h1 h2 <;> simp_all
    · intro a; simp [δ]
    · intro a; simp [δ]
    · intro a; rfl
    · intro a b c; dsimp [cSub]; split_ifs <;> simp_all
    · intro a b; dsimp [cSub, δ]; split_ifs <;> norm_num
    · intro a b; dsimp [cSub, δ]; split_ifs <;> norm_num
    · intro a b hab; simp [cSub, hab]
  have hstat_half : stationaryDist P = fun _ : Bool ↦ (1 / 2 : ℝ) := by
    symm
    refine unique_stationaryDist hP.toIsIrredStochastic
      ⟨fun _ ↦ by norm_num, by simp⟩ ?_
    ext b; cases b <;> simp [Matrix.vecMul, dotProduct, P]
  let mP := markovChainLaw (probDistToMeasure (stationaryDist P)
    (isProbDist_stationaryDist hP.toIsIrredStochastic)) (stochasticToKernel P hP_stoch)
  have hcyl_single : ∀ (n : ℕ) (x : Fin n → Bool),
      mP {z : ℕ → Bool | ∀ i : Fin n, z i.1 = x i} = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n x
    cases n with
    | zero =>
      have huniv : {z : ℕ → Bool | ∀ i : Fin 0, z i.1 = x i} = Set.univ := by
        ext z; simp
      rw [huniv, measure_univ]; simp
    | succ m =>
      have hpre := Measure.markovChainLaw_prefixLaw_singleton
        (probDistToMeasure (stationaryDist P)
          (isProbDist_stationaryDist hP.toIsIrredStochastic))
        (stochasticToKernel P hP_stoch) m x
      rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun t ↦ (measurable_pi_apply t).aemeasurable)] at hpre
      change mP {z : ℕ → Bool | ∀ i : Fin (m + 1), z i.1 = x i} = _ at hpre
      rw [hpre]
      have h0 : probDistToMeasure (stationaryDist P)
          (isProbDist_stationaryDist hP.toIsIrredStochastic) {x 0} =
          ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
          probDistToMeasure_apply_singleton_toReal, hstat_half]
      have hstep : ∀ i : Fin m,
          stochasticToKernel P hP_stoch (x i.castSucc) {x i.succ} =
            ENNReal.ofReal (1 / 2 : ℝ) := fun i ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
          stochasticToKernel_apply_singleton_toReal]
      simp_rw [h0, hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_succ']
  have hcyl_pair : ∀ (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)),
      (mP.prod mP).real
        {ω : (ℕ → Bool) × (ℕ → Bool) |
          (fun i : Fin n ↦ ω.1 i.1) = p.1 ∧ (fun j : Fin n ↦ ω.2 j.1) = p.2} =
        (1 / 2 : ℝ) ^ (2 * n) := by
    intro n p
    have hset : {ω : (ℕ → Bool) × (ℕ → Bool) |
        (fun i : Fin n ↦ ω.1 i.1) = p.1 ∧ (fun j : Fin n ↦ ω.2 j.1) = p.2} =
        {z : ℕ → Bool | ∀ i : Fin n, z i.1 = p.1 i} ×ˢ
          {z : ℕ → Bool | ∀ j : Fin n, z j.1 = p.2 j} := by
      ext ⟨z₁, z₂⟩
      simp [funext_iff]
    rw [measureReal_def, hset, Measure.prod_prod, hcyl_single n p.1, hcyl_single n p.2,
      ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) n),
      ENNReal.toReal_ofReal (by positivity), ← pow_add, two_mul]
  have hmean_sum : ∀ n : ℕ,
      stationaryMeanOM P P cSub δ n =
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) := by
    intro n
    rw [stationaryMeanOM_eq_integral hP.toIsIrredStochastic hP.toIsIrredStochastic]
    let πn : (ℕ → Bool) × (ℕ → Bool) → (Fin n → Bool) × (Fin n → Bool) :=
      fun ω ↦ ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1))
    let C : (Fin n → Bool) × (Fin n → Bool) → Set ((ℕ → Bool) × (ℕ → Bool)) :=
      fun p ↦ {ω | πn ω = p}
    have hπn_meas : Measurable πn :=
      (measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦ (measurable_pi_apply j.1).comp measurable_snd)
    have hC_meas : ∀ p, MeasurableSet (C p) := fun p ↦
      (measurableSet_singleton p).preimage hπn_meas
    have hC_disj : (↑(Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))) :
        Set ((Fin n → Bool) × (Fin n → Bool))).PairwiseDisjoint C := by
      intro p _ q _ hpq
      exact Set.disjoint_left.mpr fun ω hp hq ↦ hpq (hp.symm.trans hq)
    have huniv : (⋃ p ∈ (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))), C p) =
        Set.univ := by
      ext ω; simp [C]
    have hint_eq :
        (∫ ω : (ℕ → Bool) × (ℕ → Bool),
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)
          ∂(mP.prod mP)) =
        ∫ ω in (⋃ p ∈ (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))), C p),
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)
          ∂(mP.prod mP) := by
      rw [huniv, Measure.restrict_univ]
    have hfn_meas : Measurable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) :=
      Measurable.comp (g := fun p : (Fin n → Bool) × (Fin n → Bool) ↦ omDistVec cSub δ δ p.1 p.2)
        (fun _ _ ↦ (Set.toFinite _).measurableSet) hπn_meas
    have hfn_int : Integrable (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) (mP.prod mP) := by
      refine Integrable.of_bound hfn_meas.aestronglyMeasurable
        (maxSubst cSub * n) (Eventually.of_forall fun ω ↦ ?_)
      rw [omDistVec_def, Real.norm_of_nonneg (omDissim_nonneg hcost.toIsOMCost _ _)]
      exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn
    rw [hint_eq,
      integral_biUnion_finset Finset.univ (fun p _ ↦ hC_meas p) hC_disj
        (fun p _ ↦ hfn_int.integrableOn)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcongr : Set.EqOn
        (fun ω : (ℕ → Bool) × (ℕ → Bool) ↦
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1))
        (fun _ ↦ omDistVec cSub δ δ p.1 p.2) (C p) := by
      intro ω hω
      simp only [C, πn, Set.mem_ofPred_eq, Prod.ext_iff] at hω
      dsimp only
      rw [hω.1, hω.2]
    rw [setIntegral_congr_fun (hC_meas p) hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    simpa only [C, πn, Prod.ext_iff] using hcyl_pair n p
  let c₀ : ℝ := min (2 * (1 / 2 : ℝ) ^ 126) (1 / 128 : ℝ)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  refine ⟨P, cSub, δ, hP, hcost, lt_of_lt_of_le hc₀_pos ?_⟩
  rw [omGamma_def, omGammaHMM_def]
  refine le_ciInf fun nPN ↦ ?_
  let n : ℕ := nPN
  have hn_pos : 0 < n := nPN.2
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  change c₀ ≤ stationaryMeanOM P P cSub δ n / (n : ℝ)
  rw [hmean_sum n]
  by_cases hn_lt : n < 64
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hn_r_pos]
    let p₀ : (Fin n → Bool) × (Fin n → Bool) := (fun _ ↦ false, fun _ ↦ true)
    have hscore_zero : scoreOM cSub δ p₀.1 p₀.2 = 0 := by
      have hm_zero : ∀ M : List (Fin n × Fin n), matchingScore cSub δ p₀.1 p₀.2 M = 0 := by
        intro M
        induction M with
        | nil => rfl
        | cons uv M' ih =>
          simp [matchingScore_cons, ih, scoreFn_def, cSub, δ, p₀]; norm_num
      rw [scoreOM_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, ⟨[], isIncreasingMatching_nil, rfl⟩⟩ ?_
        rintro _ ⟨M, _, rfl⟩
        rw [hm_zero M]
      · exact le_csSup ⟨0, by rintro _ ⟨M, _, rfl⟩; rw [hm_zero M]⟩
          ⟨[], isIncreasingMatching_nil, rfl⟩
    have hdist_p₀ : omDistVec cSub δ δ p₀.1 p₀.2 = 2 * (n : ℝ) := by
      rw [omDistVec_eq_sum_delta_sub_scoreOM hcost p₀.1 p₀.2, hscore_zero]
      simp [δ, two_mul]
    have hterm_le : omDistVec cSub δ δ p₀.1 p₀.2 * (1 / 2 : ℝ) ^ (2 * n) ≤
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) :=
      Finset.single_le_sum
        (f := fun p : (Fin n → Bool) × (Fin n → Bool) ↦
          omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n))
        (fun p _ ↦ mul_nonneg (omDissim_nonneg hcost.toIsOMCost _ _) (by positivity))
        (Finset.mem_univ p₀)
    have hpow_le : (1 / 2 : ℝ) ^ 126 ≤ (1 / 2 : ℝ) ^ (2 * n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc 2 * (1 / 2 : ℝ) ^ 126 * (n : ℝ)
        = (2 * (n : ℝ)) * (1 / 2 : ℝ) ^ 126 := by ring
      _ ≤ (2 * (n : ℝ)) * (1 / 2 : ℝ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = omDistVec cSub δ δ p₀.1 p₀.2 * (1 / 2 : ℝ) ^ (2 * n) := by rw [hdist_p₀]
      _ ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool),
            omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) := hterm_le
  · refine (min_le_right _ _).trans ?_
    rw [le_div_iff₀ hn_r_pos]
    let k : ℕ := n / 64
    have hk_pos : 1 ≤ k := by omega
    have h64k_le : 64 * k ≤ n := Nat.mul_div_le n 64
    have hn_le_128k : n ≤ 128 * k := by omega
    let r : ℕ := n - k + 1
    have hr_pos : 1 ≤ r := by omega
    have hr_le_n : r ≤ n := by omega
    let bad : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      Finset.univ.filter fun p ↦ omDistVec cSub δ δ p.1 p.2 < 2 * (k : ℝ)
    let good : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      Finset.univ.filter fun p ↦ ¬ (omDistVec cSub δ δ p.1 p.2 < 2 * (k : ℝ))
    have hstrict_eq : ∀ {f g : Fin r → Fin n},
        StrictMono f → StrictMono g →
        Finset.univ.image f = Finset.univ.image g → f = g := by
      intro f g hf hg himg
      ext h
      induction hk : h.1 using Nat.strong_induction_on generalizing h with
      | ind k' ih =>
        have h1 : f h ∈ Finset.univ.image g := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ h)
        obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp h1
        have h2 : g h ∈ Finset.univ.image f :=
          himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ h)
        obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp h2
        have hj_not_lt : ¬ j < h := fun hlt ↦ by
          have := ih j.1 (hk ▸ hlt) j rfl
          rw [← Fin.ext this] at hj_eq
          exact (hf hlt).ne hj_eq
        have hi_not_lt : ¬ i < h := fun hlt ↦ by
          have := ih i.1 (hk ▸ hlt) i rfl
          rw [Fin.ext this] at hi_eq
          exact (hg hlt).ne hi_eq
        have hle1 : f h ≤ g h := by
          rw [← hi_eq]; exact hf.monotone (not_lt.mp hi_not_lt)
        have hle2 : g h ≤ f h := by
          rw [← hj_eq]; exact hg.monotone (not_lt.mp hj_not_lt)
        exact le_antisymm hle1 hle2
    let idxSet := Finset.powersetCard r (Finset.univ : Finset (Fin n))
    let fiber : Finset (Fin n) × Finset (Fin n) → Finset ((Fin n → Bool) × (Fin n → Bool)) :=
      fun ST ↦ Finset.univ.filter fun p ↦
        if hST : ST.1.card = r ∧ ST.2.card = r then
          ∀ h : Fin r, p.1 (ST.1.orderEmbOfFin hST.1 h) = p.2 (ST.2.orderEmbOfFin hST.2 h)
        else False
    have hbad_sub : bad ⊆ (idxSet ×ˢ idxSet).biUnion fiber := by
      intro p hp
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hscore_L : ∀ L : List (Fin n × Fin n), matchingScore cSub δ p.1 p.2 L =
          2 * ((L.filter (fun uv : Fin n × Fin n ↦ p.1 uv.1 = p.2 uv.2)).length : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons uv L ih =>
          simp only [matchingScore_cons, List.filter_cons]
          by_cases heq : p.1 uv.1 = p.2 uv.2
          · simp [heq, scoreFn_def, cSub, δ, ih]; ring
          · simp [heq, scoreFn_def, cSub, δ, ih]; norm_num
      have hscore_gt : 2 * ((n - k : ℕ) : ℝ) < scoreOM cSub δ p.1 p.2 := by
        rw [omDistVec_eq_sum_delta_sub_scoreOM hcost p.1 p.2] at hp
        have hsum_d : (∑ i : Fin n, δ (p.1 i)) + ∑ j : Fin n, δ (p.2 j) = 2 * (n : ℝ) := by
          simp [δ, two_mul]
        rw [hsum_d] at hp
        have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        linarith
      obtain ⟨M, hM, hM_eq⟩ := exists_optimal_matching cSub δ p.1 p.2
      rw [← hM_eq, hscore_L M] at hscore_gt
      let M' := M.filter (fun uv : Fin n × Fin n ↦ p.1 uv.1 = p.2 uv.2)
      have hM'_len : r ≤ M'.length := by
        have hlt : ((n - k : ℕ) : ℝ) < (M'.length : ℝ) := by linarith
        have hlt_nat : n - k < M'.length := Nat.cast_lt.mp hlt
        omega
      have hM' : IsIncreasingMatching M' := hM.sublist (List.filter_sublist)
      let M'' := M'.take r
      have hM''_len : M''.length = r := List.length_take_of_le hM'_len
      have hM'' : IsIncreasingMatching M'' := hM'.sublist (List.take_sublist r M')
      let f : Fin r → Fin n := fun h ↦ (M''[h.1]'(by omega)).1
      let g : Fin r → Fin n := fun h ↦ (M''[h.1]'(by omega)).2
      have hf_mono : StrictMono f := by
        intro a b hab
        have hpw := List.pairwise_iff_getElem.mp hM'' a.1 b.1 (by omega) (by omega) hab
        exact hpw.1
      have hg_mono : StrictMono g := by
        intro a b hab
        have hpw := List.pairwise_iff_getElem.mp hM'' a.1 b.1 (by omega) (by omega) hab
        exact hpw.2
      have hfg_eq : ∀ h : Fin r, p.1 (f h) = p.2 (g h) := by
        intro h
        have hmem_take : M''[h.1]'(by omega) ∈ M'' := List.getElem_mem _
        have hmem_flt : M''[h.1]'(by omega) ∈ M' := List.mem_of_mem_take hmem_take
        exact of_decide_eq_true (List.mem_filter.mp hmem_flt).2
      let S : Finset (Fin n) := Finset.univ.image f
      let T : Finset (Fin n) := Finset.univ.image g
      have hS_card : S.card = r := by
        rw [Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hT_card : T.card = r := by
        rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
      refine Finset.mem_biUnion.mpr ⟨(S, T),
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩⟩, ?_⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        hS_card, hT_card, and_self, ↓reduceDIte]
      have hf_emb : ⇑(S.orderEmbOfFin hS_card) = f :=
        hstrict_eq (S.orderEmbOfFin hS_card).strictMono hf_mono (by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact (Set.mem_range (f := ⇑(S.orderEmbOfFin hS_card))).symm.trans
            (by rw [Finset.range_orderEmbOfFin]; simp [S]))
      have hg_emb : ⇑(T.orderEmbOfFin hT_card) = g :=
        hstrict_eq (T.orderEmbOfFin hT_card).strictMono hg_mono (by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact (Set.mem_range (f := ⇑(T.orderEmbOfFin hT_card))).symm.trans
            (by rw [Finset.range_orderEmbOfFin]; simp [T]))
      intro h
      rw [hf_emb, hg_emb]
      exact hfg_eq h
    have hfiber_card : ∀ ST ∈ idxSet ×ˢ idxSet, (fiber ST).card ≤ 2 ^ (2 * n - r) := by
      intro ST hST_mem
      obtain ⟨hS_mem, hT_mem⟩ := Finset.mem_product.mp hST_mem
      have hS_card : ST.1.card = r := (Finset.mem_powersetCard.mp hS_mem).2
      have hT_card : ST.2.card = r := (Finset.mem_powersetCard.mp hT_mem).2
      let φ_inj : (Fin n → Bool) × (Fin n → Bool) →
          (Fin n → Bool) × ({i : Fin n // i ∉ ST.1} → Bool) :=
        fun p ↦ (p.2, fun i ↦ p.1 i.1)
      have hinj : Set.InjOn φ_inj (fiber ST : Set ((Fin n → Bool) × (Fin n → Bool))) := by
        intro p hp q hq heq
        simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          hS_card, hT_card, and_self, ↓reduceDIte] at hp hq
        have hy_eq : p.2 = q.2 := (Prod.mk.inj heq).1
        have hx_rest : (fun i : {i : Fin n // i ∉ ST.1} ↦ p.1 i.1) =
            (fun i : {i : Fin n // i ∉ ST.1} ↦ q.1 i.1) := (Prod.mk.inj heq).2
        ext1
        · ext i
          by_cases hi : i ∈ ST.1
          · have hi_rng : i ∈ Set.range (ST.1.orderEmbOfFin hS_card) := by
              rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨h, hh⟩ := hi_rng
            rw [← hh, hp h, hq h, hy_eq]
          · exact congrFun hx_rest ⟨i, hi⟩
        · exact hy_eq
      calc (fiber ST).card
          ≤ (Finset.univ : Finset ((Fin n → Bool) × ({i : Fin n // i ∉ ST.1} → Bool))).card :=
            Finset.card_le_card_of_injOn φ_inj (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = 2 ^ n * 2 ^ (Fintype.card {i : Fin n // i ∉ ST.1}) := by
            simp [Fintype.card_prod]
        _ = 2 ^ n * 2 ^ (n - r) := by
            have hcompl_card : Fintype.card {i : Fin n // i ∉ ST.1} = n - r := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS_card]
            rw [hcompl_card]
        _ = 2 ^ (2 * n - r) := by
            rw [← pow_add]; congr 1; omega
    have hchoose_r : Nat.choose n r ≤ 2 ^ (10 * k) := by
      have hsym : Nat.choose n r = Nat.choose n (k - 1) := by
        have hsub : n - r = k - 1 := by omega
        rw [← hsub]
        exact (Nat.choose_symm hr_le_n).symm
      rw [hsym]
      have hstep_ch : Nat.choose n (k - 1) ≤ k * Nat.choose n k := by
        have hrec := Nat.choose_succ_right_eq n (k - 1)
        have hk_sub1 : k - 1 + 1 = k := by omega
        rw [hk_sub1] at hrec
        have hpos_nk : 1 ≤ n - (k - 1) := by omega
        nlinarith
      calc Nat.choose n (k - 1)
          ≤ k * Nat.choose n k := hstep_ch
        _ ≤ 2 ^ k * 2 ^ (9 * k) :=
            Nat.mul_le_mul (Nat.lt_two_pow_self.le) (choose_le_two_pow_nine_mul hn_le_128k)
        _ = 2 ^ (10 * k) := by rw [← pow_add]; congr 1; omega
    have hbad_le : bad.card ≤ 2 ^ (2 * n - 1) := by
      calc bad.card
          ≤ ((idxSet ×ˢ idxSet).biUnion fiber).card := Finset.card_le_card hbad_sub
        _ ≤ ∑ ST ∈ idxSet ×ˢ idxSet, (fiber ST).card := Finset.card_biUnion_le
        _ ≤ ∑ _ST ∈ idxSet ×ˢ idxSet, 2 ^ (2 * n - r) := Finset.sum_le_sum hfiber_card
        _ = (idxSet.card * idxSet.card) * 2 ^ (2 * n - r) := by
            simp [Finset.sum_const, Finset.card_product]
        _ = (Nat.choose n r * Nat.choose n r) * 2 ^ (2 * n - r) := by
            simp [idxSet, Finset.card_powersetCard]
        _ ≤ (2 ^ (10 * k) * 2 ^ (10 * k)) * 2 ^ (2 * n - r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hchoose_r hchoose_r)
        _ = 2 ^ (10 * k + 10 * k + (2 * n - r)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hgood_ge : 2 ^ (2 * n - 1) ≤ good.card := by
      have htot : bad.card + good.card = 2 ^ (2 * n) := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))))
          (fun p ↦ omDistVec cSub δ δ p.1 p.2 < 2 * (k : ℝ))
        simpa [bad, good, Fintype.card_prod, ← pow_add, two_mul] using h1
      have hpow2 : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
        have hsub : 2 * n = (2 * n - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      omega
    have hsum_good :
        (good.card : ℝ) * (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) ≤
        ∑ p : (Fin n → Bool) × (Fin n → Bool),
          omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) := by
      calc (good.card : ℝ) * (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n))
          = ∑ _p ∈ good, (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ good, omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            simp only [good, Finset.mem_filter, not_lt] at hp
            exact mul_le_mul_of_nonneg_right hp.2 (by positivity)
        _ ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool),
              omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
              mul_nonneg (omDissim_nonneg hcost.toIsOMCost _ _) (by positivity)
    have hgood_real : (2 : ℝ) ^ (2 * n - 1) ≤ (good.card : ℝ) := by exact_mod_cast hgood_ge
    have hpow_half : (2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ) ^ (2 * n) = 1 / 2 := by
      have hsub : 2 * n = (2 * n - 1) + 1 := by omega
      calc (2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ) ^ (2 * n)
          = (2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ) ^ ((2 * n - 1) + 1) :=
              congrArg ((2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ) ^ ·) hsub
        _ = (2 : ℝ) ^ (2 * n - 1) * ((1 / 2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ)) := by
            rw [pow_succ]
        _ = ((2 : ℝ) ^ (2 * n - 1) * ((2 : ℝ) ^ (2 * n - 1))⁻¹) * (1 / 2 : ℝ) := by
            rw [one_div, inv_pow]; ring
        _ = 1 / 2 := by rw [mul_inv_cancel₀ (by positivity), one_mul]
    have hn_le_128k_r : (n : ℝ) ≤ 128 * (k : ℝ) := by exact_mod_cast hn_le_128k
    calc 1 / 128 * (n : ℝ)
        ≤ 1 / 128 * (128 * (k : ℝ)) := mul_le_mul_of_nonneg_left hn_le_128k_r (by norm_num)
      _ = (k : ℝ) := by ring
      _ = (2 : ℝ) ^ (2 * n - 1) * (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) := by
          calc (k : ℝ) = (2 * (k : ℝ)) * (1 / 2 : ℝ) := by ring
            _ = (2 * (k : ℝ)) * ((2 : ℝ) ^ (2 * n - 1) * (1 / 2 : ℝ) ^ (2 * n)) := by
                rw [hpow_half]
            _ = (2 : ℝ) ^ (2 * n - 1) * (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) := by ring
      _ ≤ (good.card : ℝ) * (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right hgood_real (by positivity)
      _ ≤ ∑ p : (Fin n → Bool) × (Fin n → Bool),
            omDistVec cSub δ δ p.1 p.2 * (1 / 2 : ℝ) ^ (2 * n) := hsum_good

/-- **Centered exponential concentration around the finite-horizon mean** (`prop:concentration`,
`\eqref{eq:concentration-centered}`): there exists a universal constant `C_{\mathrm{Pau}} > 0`
such that for any two independent irreducible aperiodic Markov chains with transition matrices
`P, Q` and arbitrary initial distributions `\mu, \mu'`, setting
`C = C_{\mathrm{Pau}} M^2 t_{\mathrm{mix}}(P \otimes Q)`, for every `n \ge 1` and `s > 0`,
`\mathbb{P}(|\hat\gamma_n - \mathbb{E}[\hat\gamma_n]| \ge s) \le 2 \exp(-2 s^2 n / C)`. -/
theorem om_concentration_centered :
    ∃ C_Pau : ℝ, 0 < C_Pau ∧
      ∀ {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
        [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
        {P Q : Matrix Alpha Alpha ℝ}
        (hP : IsIrredAperiodicStochastic P) (hQ : IsIrredAperiodicStochastic Q)
        {μ μ' : Alpha → ℝ} (hμ : IsProbDist μ) (hμ' : IsProbDist μ')
        {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
        (_ : IsMetricOMCost cSub δ δ)
        {n : ℕ} (_ : 1 ≤ n) {s : ℝ} (_ : 0 < s),
        let mP := markovChainLaw (probDistToMeasure μ hμ)
          (stochasticToKernel P hP.isStochasticMatrix)
        let mQ := markovChainLaw (probDistToMeasure μ' hμ')
          (stochasticToKernel Q hQ.isStochasticMatrix)
        let M := maxSubst cSub
        let tmixPQ := tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q))
        let C := C_Pau * M ^ 2 * (tmixPQ : ℝ)
        (mP.prod mQ).real {ω : (ℕ → Alpha) × (ℕ → Alpha) |
          s ≤ |omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / n -
            ∫ ω' : (ℕ → Alpha) × (ℕ → Alpha),
              omDistVec cSub δ δ (fun i : Fin n ↦ ω'.1 i.1)
                (fun j : Fin n ↦ ω'.2 j.1) / n ∂(mP.prod mQ)|} ≤
          2 * Real.exp (-2 * s ^ 2 * (n : ℝ) / C) := by
  refine ⟨36, by norm_num, fun {Alpha} _ _ _ _ _ {P Q} hP hQ {μ μ'} hμ hμ' {cSub δ} hcost
    {n} hn {s} hs ↦ ?_⟩
  dsimp only
  let P₁ := hmmPathMeasure μ hμ P hP.isStochasticMatrix (Measure.dirac (PUnit.unit : PUnit.{1}))
  let P₂ := hmmPathMeasure μ' hμ' Q hQ.isStochasticMatrix (Measure.dirac (PUnit.unit : PUnit.{1}))
  let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP.isStochasticMatrix)
  let mQ := markovChainLaw (probDistToMeasure μ' hμ') (stochasticToKernel Q hQ.isStochasticMatrix)
  have hprod_map : (P₁.prod P₂).map (Prod.map Prod.fst Prod.fst) = mP.prod mQ := by
    dsimp only [P₁, P₂]
    rw [hmmPathMeasure_def, hmmPathMeasure_def]
    exact map_prod_fst_hmm_unit mP mQ
  let f : (Fin n → Alpha) → (Fin n → Alpha) → ℝ :=
    fun x y ↦ omDistVec cSub δ δ x y / (n : ℝ)
  let c : Fin n → ℝ := fun _ ↦ 2 * maxSubst cSub / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_nn : ∀ i : Fin n, 0 ≤ c i := fun _ ↦
    div_nonneg (mul_nonneg (by norm_num) (maxSubst_nonneg hcost.toIsOMCost)) hn_pos.le
  have hbd : ∀ x x' y y' : Fin n → Alpha, ∀ i : Fin n,
      (∀ j, j ≠ i → x j = x' j ∧ y j = y' j) → |f x y - f x' y'| ≤ c i := by
    intro x x' y y' i hdiff
    dsimp only [f, c]
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hx_card : (Finset.univ.filter (fun j : Fin n ↦ x j ≠ x' j)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({i} : Finset (Fin n))) (fun j hj ↦ ?_)).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact hj (hdiff j hne).1
    have hy_card : (Finset.univ.filter (fun j : Fin n ↦ y j ≠ y' j)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({i} : Finset (Fin n))) (fun j hj ↦ ?_)).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact hj (hdiff j hne).2
    have h1 := abs_omDistVec_sub_le hcost x x' y y
    have h2 := abs_omDistVec_sub_le hcost x' x' y y'
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, zero_add] at h1 h2
    have hM_nn := maxSubst_nonneg hcost.toIsOMCost
    have h1' : |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y| ≤ maxSubst cSub :=
      h1.trans (mul_le_of_le_one_right hM_nn (by exact_mod_cast hx_card))
    have h2' : |omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y'| ≤ maxSubst cSub :=
      h2.trans (mul_le_of_le_one_right hM_nn (by exact_mod_cast hy_card))
    calc |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y'|
        = |(omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y) +
            (omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y')| := by ring_nf
      _ ≤ |omDistVec cSub δ δ x y - omDistVec cSub δ δ x' y| +
            |omDistVec cSub δ δ x' y - omDistVec cSub δ δ x' y'| := abs_add_le _ _
      _ ≤ maxSubst cSub + maxSubst cSub := add_le_add h1' h2'
      _ = 2 * maxSubst cSub := by ring
  have hconc := paulin_hmm_concentration hP hQ hμ hμ'
    (ν₁ := Measure.dirac (PUnit.unit : PUnit.{1}))
    (ν₂ := Measure.dirac (PUnit.unit : PUnit.{1}))
    measurable_fst measurable_fst hc_nn hbd hs
  have hsum_c : ∑ _i : Fin n, c _i ^ 2 = 4 * maxSubst cSub ^ 2 / (n : ℝ) := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  have hdenom_eq :
      9 * (tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q)) : ℝ) *
        (∑ i : Fin n, c i ^ 2) =
      (36 * maxSubst cSub ^ 2 *
        (tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q)) : ℝ)) / (n : ℝ) := by
    rw [hsum_c]; ring
  have hexp_eq :
      -2 * s ^ 2 /
        (9 * (tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q)) : ℝ) *
          ∑ i : Fin n, c i ^ 2) =
      -2 * s ^ 2 * (n : ℝ) /
        (36 * maxSubst cSub ^ 2 *
          (tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q)) : ℝ)) := by
    rw [hdenom_eq]
    by_cases hC0 : (36 * maxSubst cSub ^ 2 *
        (tmix (P ⊗ₖ Q) (prodProbVec (stationaryDist P) (stationaryDist Q)) : ℝ)) = 0
    · simp [hC0]
    · field_simp [hn_pos.ne', hC0]
  have hm : Measurable (fun ω' : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω'.1 i.1) (fun j : Fin n ↦ ω'.2 j.1) / (n : ℝ)) := by
    have hnum : Measurable (fun ω' : (ℕ → Alpha) × (ℕ → Alpha) ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω'.1 i.1) (fun j : Fin n ↦ ω'.2 j.1)) := by
      change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
        omDistVec cSub δ δ p.1 p.2) ∘
        fun ω' : (ℕ → Alpha) × (ℕ → Alpha) ↦
          ((fun i : Fin n ↦ ω'.1 i.1), (fun j : Fin n ↦ ω'.2 j.1)))
      exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
        ((measurable_pi_iff.mpr fun i : Fin n ↦
            (measurable_pi_apply i.1).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j : Fin n ↦
            (measurable_pi_apply j.1).comp
              (measurable_snd : Measurable (Prod.snd : (ℕ → Alpha) × (ℕ → Alpha) → ℕ → Alpha))))
    exact hnum.div_const (n : ℝ)
  have hint_eq :
      (∫ ω' : ((ℕ → Alpha) × (ℕ → PUnit.{1})) × ((ℕ → Alpha) × (ℕ → PUnit.{1})),
        f (fun i ↦ hmmObs Prod.fst ω'.1 i.1) (fun i ↦ hmmObs Prod.fst ω'.2 i.1)
        ∂(P₁.prod P₂)) =
      ∫ ω' : (ℕ → Alpha) × (ℕ → Alpha),
        omDistVec cSub δ δ (fun i : Fin n ↦ ω'.1 i.1) (fun j : Fin n ↦ ω'.2 j.1) / (n : ℝ)
        ∂(mP.prod mQ) := by
    rw [← hprod_map, integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
      hm.aestronglyMeasurable]
    rfl
  let E : Set ((ℕ → Alpha) × (ℕ → Alpha)) :=
    {ω | s ≤ |omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) / (n : ℝ) -
      ∫ ω', omDistVec cSub δ δ (fun i : Fin n ↦ ω'.1 i.1)
        (fun j : Fin n ↦ ω'.2 j.1) / (n : ℝ) ∂(mP.prod mQ)|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (hm.sub measurable_const).norm
  have hmeas_eq : (mP.prod mQ).real E =
      (P₁.prod P₂).real ((Prod.map (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)
        (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)) ⁻¹' E) := by
    rw [← hprod_map, measureReal_def,
      Measure.map_apply (measurable_fst.prodMap measurable_fst) hE_meas, measureReal_def]
  rw [hmeas_eq]
  have hpre_eq : ((Prod.map (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)
        (Prod.fst : (ℕ → Alpha) × (ℕ → PUnit.{1}) → ℕ → Alpha)) ⁻¹' E) =
      {ω | s ≤ |f (fun i ↦ hmmObs Prod.fst ω.1 i.1) (fun i ↦ hmmObs Prod.fst ω.2 i.1) -
        ∫ ω', f (fun i ↦ hmmObs Prod.fst ω'.1 i.1) (fun i ↦ hmmObs Prod.fst ω'.2 i.1)
          ∂(P₁.prod P₂)|} := by
    ext ω
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
    rw [← hint_eq]
    rfl
  rw [hpre_eq, ← hexp_eq]
  exact hconc

private lemma tendsto_sqrt_log_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n / n)) atTop (𝓝 0) := by
  have hfourth : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0 ^ 4), fun n hn ↦ by
        have hb0 : max b 0 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
          have h1 : max b 0 ^ 4 ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast hn)
          have h2 : (max b 0 ^ 2) ^ 2 ≤ (n : ℝ) := by
            linarith [show (max b 0 ^ 2) ^ 2 = max b 0 ^ 4 by ring]
          have h3 : max b 0 ^ 2 ≤ Real.sqrt (n : ℝ) :=
            Real.le_sqrt_of_sq_le h2
          exact Real.le_sqrt_of_sq_le h3
        exact (le_max_left b 0).trans hb0⟩
  have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfourth
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hq_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsq_pos
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hq4 : Real.sqrt (Real.sqrt n) ^ 4 = (n : ℝ) := by
    calc Real.sqrt (Real.sqrt n) ^ 4 = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt hsq_pos.le]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlog_le : Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt n)) := by
      calc Real.log (n : ℝ) = Real.log (Real.sqrt (Real.sqrt n) ^ 4) := congrArg Real.log hq4.symm
        _ = 4 * Real.log (Real.sqrt (Real.sqrt n)) := by rw [Real.log_pow]; ring
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hq_ge1 : 1 ≤ Real.sqrt (Real.sqrt n) := by
    rw [Real.le_sqrt (by norm_num) hsq_pos.le, Real.le_sqrt (by norm_num) hn_pos.le]
    exact_mod_cast (by omega : 1 ≤ n)
  have hdiv_le : Real.log n / (n : ℝ) ≤ (2 / Real.sqrt (Real.sqrt n)) ^ 2 := by
    have h1 : Real.log n / (n : ℝ) ≤
        (4 * Real.sqrt (Real.sqrt n)) / (Real.sqrt (Real.sqrt n) ^ 4) := by
      calc Real.log n / (n : ℝ)
          = Real.log n / (Real.sqrt (Real.sqrt n) ^ 4) := congrArg (Real.log n / ·) hq4.symm
        _ ≤ (4 * Real.sqrt (Real.sqrt n)) / (Real.sqrt (Real.sqrt n) ^ 4) :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
    calc Real.log n / (n : ℝ)
        ≤ (4 * Real.sqrt (Real.sqrt n)) / (Real.sqrt (Real.sqrt n) ^ 4) := h1
      _ = 4 / Real.sqrt (Real.sqrt n) ^ 3 := by field_simp [hq_pos.ne']
      _ ≤ 4 / Real.sqrt (Real.sqrt n) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hq_pos) (by nlinarith)
      _ = (2 / Real.sqrt (Real.sqrt n)) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Diagonal `O(\sqrt{\log n / n})` expected normalized OM distance rate for HMMs around
`\gamma^{\mathrm{mc}}`** (`prop:gen-concentration` (iii)). -/
theorem hmm_diagonal_om_rate_gamma
    {Z U Alpha : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Finite Alpha]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace U]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {R : Matrix Z Z ℝ} (hR : IsIrredAperiodicStochastic R)
    {ν_emit : Measure U} [IsProbabilityMeasure ν_emit]
    {φ : Z × U → Alpha} (hφ : Measurable φ)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    ∃ C_rate ≥ 0, ∀ (μ : Z → ℝ) (hμ : IsProbDist μ) {n : ℕ}, 2 ≤ n →
      |(∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1)
          ∂((hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit).prod
            (hmmPathMeasure μ hμ R hR.isStochasticMatrix ν_emit))) / n -
        omGammaHMM R R ν_emit ν_emit φ φ cSub δ| ≤
        C_rate * Real.sqrt (Real.log n / n) := by
  have instFinAlpha : Fintype Alpha := Fintype.ofFinite Alpha
  obtain ⟨C_rate, hC_nn, hrate⟩ :=
    hmm_diagonal_om_rate (Z := Z) (U := U) (Alpha := Alpha) hR (ν_emit := ν_emit) hφ hcost
  let π := stationaryDist R
  let hπ := isProbDist_stationaryDist hR.toIsIrredStochastic
  let P_π := hmmPathMeasure π hπ R hR.isStochasticMatrix ν_emit
  let gammaDiag : ℝ :=
    2 * (∫ ω, δ (hmmObs φ ω 0) ∂P_π) - stationaryScoreLimit R ν_emit φ cSub δ
  have hlim₁ := (hmm_om_subadditive_convergence hR.toIsIrredStochastic
    hR.toIsIrredStochastic (ν₁ := ν_emit) (ν₂ := ν_emit) hφ hφ hcost).2.2.2.1
  have hlim₂ : Tendsto (fun n : ℕ ↦
      stationaryMeanOMHMM R R ν_emit ν_emit φ φ cSub δ n / (n : ℝ)) atTop (𝓝 gammaDiag) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_sqrt_log_div_atTop.const_mul C_rate) ε hε
    refine ⟨max N 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hmean_eq : stationaryMeanOMHMM R R ν_emit ν_emit φ φ cSub δ n / (n : ℝ) =
        (∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs φ ω.1 i.1)
            (fun j : Fin n ↦ hmmObs φ ω.2 j.1) ∂(P_π.prod P_π)) / n := by
      rw [stationaryMeanOMHMM_def, dite_eq_left ⟨hR.toIsIrredStochastic, hR.toIsIrredStochastic⟩]
    rw [Real.dist_eq, hmean_eq]
    have h1 := hrate π hπ hn2
    have h2 := hN n ((le_max_left N 2).trans hn)
    rw [Real.dist_eq, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hC_nn (Real.sqrt_nonneg _))] at h2
    exact h1.trans_lt h2
  have hgamma_eq : omGammaHMM R R ν_emit ν_emit φ φ cSub δ = gammaDiag :=
    tendsto_nhds_unique hlim₁ hlim₂
  exact ⟨C_rate, hC_nn, fun μ hμ {n} hn ↦ by rw [hgamma_eq]; exact hrate μ hμ hn⟩

/-- **Diagonal `O(\sqrt{\log n / n})` expected normalized OM distance rate for Markov chains**
(`prop:diagonal-rate`, `\eqref{eq:diagonal-rate}`): there exists `C_{\mathrm{rate}} \ge 0`
independent of `\mu` such that for every initial distribution `\mu` and all `n \ge 2`,
`\bigl| \frac{1}{n} \mathbb{E}_{\mu,\mu}[d_{\mathrm{OM}}(X_{1:n}, Y_{1:n})] -
\gamma(P, P) \bigr| \le C_{\mathrm{rate}} \sqrt{\log n / n}`. -/
theorem om_diagonal_rate
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {P : Matrix Alpha Alpha ℝ} (hP : IsIrredAperiodicStochastic P)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    ∃ C_rate ≥ 0, ∀ (μ : Alpha → ℝ) (hμ : IsProbDist μ) {n : ℕ}, 2 ≤ n →
      let mP := markovChainLaw (probDistToMeasure μ hμ)
        (stochasticToKernel P hP.isStochasticMatrix)
      |(∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)
          ∂(mP.prod mP)) / n - omGamma P P cSub δ| ≤
        C_rate * Real.sqrt (Real.log n / n) := by
  obtain ⟨C_rate, hC_nn, hrate⟩ := hmm_diagonal_om_rate_gamma hP
    (ν_emit := Measure.dirac (PUnit.unit : PUnit.{1})) measurable_fst hcost
  refine ⟨C_rate, hC_nn, fun μ hμ {n} hn ↦ ?_⟩
  dsimp only
  let P₁ := hmmPathMeasure μ hμ P hP.isStochasticMatrix (Measure.dirac (PUnit.unit : PUnit.{1}))
  let mP := markovChainLaw (probDistToMeasure μ hμ) (stochasticToKernel P hP.isStochasticMatrix)
  have hprod_map : (P₁.prod P₁).map (Prod.map Prod.fst Prod.fst) = mP.prod mP := by
    dsimp only [P₁]
    rw [hmmPathMeasure_def]
    exact map_prod_fst_hmm_unit mP mP
  have hm : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) := by
    change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2) ∘
      fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1)))
    exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
      ((measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j : Fin n ↦
          (measurable_pi_apply j.1).comp
            (measurable_snd : Measurable (Prod.snd : (ℕ → Alpha) × (ℕ → Alpha) → ℕ → Alpha))))
  have hint_eq :
      (∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)
        ∂(mP.prod mP)) =
      ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ hmmObs Prod.fst ω.1 i.1)
        (fun j : Fin n ↦ hmmObs Prod.fst ω.2 j.1) ∂(P₁.prod P₁) := by
    rw [← hprod_map, integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
      hm.aestronglyMeasurable]
    rfl
  rw [hint_eq, omGamma_def]
  exact hrate μ hμ hn

end NonMetricConcentrationAndRate

end Papers.arxiv_2609_21985
