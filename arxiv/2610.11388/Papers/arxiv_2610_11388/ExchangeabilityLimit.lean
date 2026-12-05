module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2610_11388.AsymptoticGRO

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Limiting GRO E-Variable for Exchangeability

This module formalizes Proposition `\ref{prop:gro_for_exch_limit}` from Appendix B.4 of
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`), using standard Lean axioms.

Given a compact metric parameter space `P` with prior probability measure `π`, conditional
densities `f_T, f_Ttilde : 𝓣 × P → ℝ` with respect to a reference measure `ν`, and conditional
Markov kernels `K_T` and `Ksharp`, we formalize all five steps of the proof:

1. `bExchGROEVal_eq_ratio_AB_DB` (`\eqref{eq:EB-rewritten}`): Bayes rewriting of `bExchGROEVal`
   into the posterior ratio `exchLimitAB / ((1 / (B + 1)) * exchLimitAB + exchLimitDB)`.
2. `tendsto_exchLimit_AB`: convergence of `exchLimitAB` under weak posterior convergence and
   vanishing of `(1 / (B + 1)) * exchLimitAB`.
3. `ae_uniform_tendsto_wBar` (`\eqref{eq:ULLN}`): almost-sure uniform strong law for the empirical
   likelihood-ratio average `wBar` over compact `P`, using
   `ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion_of_iid`.
4. `tendsto_exchLimit_DB`: convergence of `exchLimitDB` to `f_Ttilde (t, p₀)` along weak
   posterior limits supported on the `Ksharp`-fiber of `p₀`.
5. `ae_tendsto_bExchGROEVal_fiber`: `Q`-almost-sure convergence of
   `bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B)` to the fiber-marginalized likelihood ratio
   `(∫ p, f_T (T ω, p) ∂(Pi₀ (P_rv ω) : Measure P)) / f_Ttilde (T ω, P_rv ω)`.

## Main declarations

- `bExchMargDensity`, `bayesPartition`, `bayesPosterior`, `bayesPosteriorPM`, `exchLimitAB`,
  `exchLimitDB`, `bExchGROEVal_eq_ratio_AB_DB`: marginal density, Bayesian posterior, and Step 1.
- `tendsto_exchLimit_AB`, `tendsto_exchLimitAB_of_tendsto_post`: Step 2 convergence of `A_B`.
- `wBar`, `exchLikRatioMean`, `exchLikRatioMean_self`, `abs_exchLikRatioMean_sub_le`,
  `continuous_exchLikRatioMean`, `ae_uniform_tendsto_wBar`: Step 3 uniform SLLN.
- `exchLikRatioMean_eq_one_of_kernel_eq`, `tendsto_exchLimit_DB`,
  `tendsto_exchLimitDB_of_tendsto_post`: Step 4 convergence of `D_B`.
- `ae_tendsto_bExchGROEVal_fiber`: main limit theorem (`Proposition \ref{prop:gro_for_exch_limit}`).

## Source correspondence

- Appendix B.4 (`Proposition \ref{prop:gro_for_exch_limit}`, `\eqref{eq:EB-rewritten}`,
  `\eqref{eq:ULLN}`): `bExchGROEVal_eq_ratio_AB_DB`, `tendsto_exchLimit_AB`,
  `ae_uniform_tendsto_wBar`, `tendsto_exchLimit_DB`, `ae_tendsto_bExchGROEVal_fiber`.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (hf_nn : ∀ i ∈ s, 0 ≤ f i) (hf_le : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.card_cons, pow_succ']
      have hC : 0 ≤ C :=
        (hf_nn a (Finset.mem_cons_self a s)).trans (hf_le a (Finset.mem_cons_self a s))
      exact mul_le_mul (hf_le a (Finset.mem_cons_self a s))
        (ih (fun i hi ↦ hf_nn i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ hf_le i (Finset.mem_cons_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf_nn i (Finset.mem_cons_of_mem hi)) hC

private lemma continuous_likRatio_of_lip {𝓣 P : Type*} [PseudoMetricSpace P]
    {f_T f_Ttilde : 𝓣 × P → ℝ} {L : 𝓣 → ℝ}
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (s : 𝓣) : Continuous (fun p ↦ f_T (s, p) / f_Ttilde (s, p)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let L₀ : ℝ := max (L s) 1
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨ε / L₀, div_pos hε hL₀_pos, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  calc
    |f_T (s, q) / f_Ttilde (s, q) - f_T (s, p) / f_Ttilde (s, p)| ≤ L s * dist q p :=
      hL_lip s q p
    _ ≤ L₀ * dist q p := mul_le_mul_of_nonneg_right (le_max_left _ 1) dist_nonneg
    _ < L₀ * (ε / L₀) := mul_lt_mul_of_pos_left hq hL₀_pos
    _ = ε := mul_div_cancel₀ ε hL₀_pos.ne'

private lemma denseRange_exists_seq_tendsto {P : Type*} [PseudoMetricSpace P]
    {d : ℕ → P} (hd : DenseRange d) (p : P) :
    ∃ u : ℕ → ℕ, Tendsto (fun k ↦ d (u k)) atTop (𝓝 p) := by
  have hstep : ∀ k : ℕ, ∃ n : ℕ, dist p (d n) < ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ Metric.denseRange_iff.mp hd p ((k : ℝ) + 1)⁻¹ (by positivity)
  choose u hu using hstep
  refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_comm]
  refine (hu k).trans (lt_of_le_of_lt ?_ (by simpa [one_div] using hK))
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)

/-! ### 1. Marginal density, Bayesian posterior, and Step 1 (`\eqref{eq:EB-rewritten}`) -/

section Step1

/-- Marginal `(B + 1)`-tuple density obtained by integrating the conditional product density
`f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p)` against the prior `π : Measure P`. -/
noncomputable def bExchMargDensity {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) : ℝ :=
  ∫ p, f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p) ∂π

/-- Definitional expansion of `bExchMargDensity`. -/
lemma bExchMargDensity_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    bExchMargDensity f_T f_Ttilde π B v =
      ∫ p, f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p) ∂π := by rfl

/-- Pointwise evaluation of `bExchMargDensity`. -/
@[simp, grind =]
lemma bExchMargDensity_apply {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    bExchMargDensity f_T f_Ttilde π B v =
      ∫ p, f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p) ∂π := by rfl

/-- Nonnegativity of `bExchMargDensity` for nonnegative conditional densities. -/
lemma bExchMargDensity_nonneg {𝓣 P : Type*} [MeasurableSpace P] {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1 : ∀ r, 0 ≤ f_T r) (hf2 : ∀ r, 0 ≤ f_Ttilde r) (π : Measure P) (B : ℕ)
    (v : Fin (B + 1) → 𝓣) : 0 ≤ bExchMargDensity f_T f_Ttilde π B v := by
  rw [bExchMargDensity_def]
  exact integral_nonneg fun p ↦ mul_nonneg (hf1 _) (Finset.prod_nonneg fun _ _ ↦ hf2 _)

/-- Unnormalized Bayesian normalizing constant `Z_B(v) = ∫ p, ∏ i : Fin B, f_Ttilde (v i, p) ∂π`.
-/
noncomputable def bayesPartition {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) : ℝ :=
  ∫ p, ∏ i : Fin B, f_Ttilde (v i, p) ∂π

/-- Definitional expansion of `bayesPartition`. -/
lemma bayesPartition_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) :
    bayesPartition f_Ttilde π B v = ∫ p, ∏ i : Fin B, f_Ttilde (v i, p) ∂π := by rfl

/-- Pointwise evaluation of `bayesPartition`. -/
@[simp, grind =]
lemma bayesPartition_apply {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) :
    bayesPartition f_Ttilde π B v = ∫ p, ∏ i : Fin B, f_Ttilde (v i, p) ∂π := by rfl

/-- Nonnegativity of `bayesPartition` for nonnegative densities. -/
lemma bayesPartition_nonneg {𝓣 P : Type*} [MeasurableSpace P] {f_Ttilde : 𝓣 × P → ℝ}
    (hf2 : ∀ r, 0 ≤ f_Ttilde r) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) :
    0 ≤ bayesPartition f_Ttilde π B v := by
  rw [bayesPartition_def]
  exact integral_nonneg fun p ↦ Finset.prod_nonneg fun _ _ ↦ hf2 _

/-- Bayesian posterior measure on `P` given `v : Fin B → 𝓣`, normalizing
`p ↦ ∏ i : Fin B, f_Ttilde (v i, p)` by `bayesPartition f_Ttilde π B v` when positive and falling
back to `π` otherwise. -/
noncomputable def bayesPosterior {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) : Measure P := by
  classical
  exact if 0 < bayesPartition f_Ttilde π B v then
    (ENNReal.ofReal (bayesPartition f_Ttilde π B v))⁻¹ •
      π.withDensity (fun p ↦ ENNReal.ofReal (∏ i : Fin B, f_Ttilde (v i, p)))
  else π

/-- Definitional expansion of `bayesPosterior`. -/
lemma bayesPosterior_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin B → 𝓣) :
    bayesPosterior f_Ttilde π B v = by
      classical
      exact if 0 < bayesPartition f_Ttilde π B v then
        (ENNReal.ofReal (bayesPartition f_Ttilde π B v))⁻¹ •
          π.withDensity (fun p ↦ ENNReal.ofReal (∏ i : Fin B, f_Ttilde (v i, p)))
      else π := by rfl

/-- Simplification of `bayesPosterior` when `0 < bayesPartition f_Ttilde π B v`. -/
lemma bayesPosterior_of_pos {𝓣 P : Type*} [MeasurableSpace P]
    {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} {B : ℕ} {v : Fin B → 𝓣}
    (hZ : 0 < bayesPartition f_Ttilde π B v) :
    bayesPosterior f_Ttilde π B v =
      (ENNReal.ofReal (bayesPartition f_Ttilde π B v))⁻¹ •
        π.withDensity (fun p ↦ ENNReal.ofReal (∏ i : Fin B, f_Ttilde (v i, p))) := by
  classical
  rw [bayesPosterior_def, ite_eq_left_iff.mpr (fun h ↦ absurd hZ h)]

/-- Simplification of `bayesPosterior` when `bayesPartition f_Ttilde π B v ≤ 0`. -/
lemma bayesPosterior_of_nonpos {𝓣 P : Type*} [MeasurableSpace P]
    {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} {B : ℕ} {v : Fin B → 𝓣}
    (hZ : bayesPartition f_Ttilde π B v ≤ 0) :
    bayesPosterior f_Ttilde π B v = π := by
  classical
  rw [bayesPosterior_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hZ))]

/-- `bayesPosterior` is a probability measure whenever `π` is a probability measure and
`f_Ttilde` is nonnegative. -/
lemma isProbabilityMeasure_bayesPosterior {𝓣 P : Type*} [MeasurableSpace P]
    {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} [IsProbabilityMeasure π]
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (B : ℕ) (v : Fin B → 𝓣) :
    IsProbabilityMeasure (bayesPosterior f_Ttilde π B v) := by
  by_cases hZ : 0 < bayesPartition f_Ttilde π B v
  · rw [bayesPosterior_of_pos hZ]
    have hg_nn : ∀ p, 0 ≤ ∏ i : Fin B, f_Ttilde (v i, p) := fun p ↦
      Finset.prod_nonneg fun _ _ ↦ hf2_nn _
    have hg_int : Integrable (fun p ↦ ∏ i : Fin B, f_Ttilde (v i, p)) π := by
      rw [bayesPartition_def] at hZ
      by_contra hnot
      rw [integral_undef hnot] at hZ
      exact lt_irrefl 0 hZ
    have hlint : ∫⁻ p, ENNReal.ofReal (∏ i : Fin B, f_Ttilde (v i, p)) ∂π =
        ENNReal.ofReal (bayesPartition f_Ttilde π B v) := by
      rw [bayesPartition_def, ← ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall hg_nn)]
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hlint]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top
  · rw [bayesPosterior_of_nonpos (not_lt.mp hZ)]
    infer_instance

/-- `ProbabilityMeasure P` view of `bayesPosterior`, falling back to `π` if `bayesPosterior`
is not a probability measure. -/
noncomputable def bayesPosteriorPM {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) [IsProbabilityMeasure π]
    (B : ℕ) (v : Fin B → 𝓣) : ProbabilityMeasure P := by
  classical
  exact if h : IsProbabilityMeasure (bayesPosterior f_Ttilde π B v) then
    ⟨bayesPosterior f_Ttilde π B v, h⟩
  else ⟨π, inferInstance⟩

/-- Definitional expansion of `bayesPosteriorPM`. -/
lemma bayesPosteriorPM_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) [IsProbabilityMeasure π]
    (B : ℕ) (v : Fin B → 𝓣) :
    bayesPosteriorPM f_Ttilde π B v = by
      classical
      exact if h : IsProbabilityMeasure (bayesPosterior f_Ttilde π B v) then
        ⟨bayesPosterior f_Ttilde π B v, h⟩
      else ⟨π, inferInstance⟩ := by rfl

/-- Coercion of `bayesPosteriorPM` to `Measure P` agrees with `bayesPosterior` for nonnegative
densities. -/
@[simp]
lemma coe_bayesPosteriorPM {𝓣 P : Type*} [MeasurableSpace P]
    {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} [IsProbabilityMeasure π]
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (B : ℕ) (v : Fin B → 𝓣) :
    (bayesPosteriorPM f_Ttilde π B v : Measure P) = bayesPosterior f_Ttilde π B v := by
  classical
  have hprob := isProbabilityMeasure_bayesPosterior hf2_nn B v (π := π)
  erw [bayesPosteriorPM_def, dite_eq_left_of_eq_true (eq_true hprob)]
  rfl

/-- Change-of-measure formula for Bochner integrals under `bayesPosterior` when `0 < Z_B(v)`. -/
lemma integral_bayesPosterior_of_pos {𝓣 P : Type*} [MeasurableSpace P]
    {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} {B : ℕ} {v : Fin B → 𝓣} {g : P → ℝ}
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r) (hf2_meas : ∀ t, Measurable (fun p ↦ f_Ttilde (t, p)))
    (hZ : 0 < bayesPartition f_Ttilde π B v)
    (hg_int : Integrable (fun p ↦ g p * ∏ i : Fin B, f_Ttilde (v i, p)) π) :
    Integrable g (bayesPosterior f_Ttilde π B v) ∧
      ∫ p, g p ∂(bayesPosterior f_Ttilde π B v) =
        (bayesPartition f_Ttilde π B v)⁻¹ *
          ∫ p, g p * ∏ i : Fin B, f_Ttilde (v i, p) ∂π := by
  let w : P → ℝ := fun p ↦ ∏ i : Fin B, f_Ttilde (v i, p)
  have hw_meas : Measurable w :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hf2_meas (v i)
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦ Finset.prod_nonneg fun _ _ ↦ hf2_nn _
  have hw_aem : AEMeasurable (fun p ↦ ENNReal.ofReal (w p)) π :=
    hw_meas.ennreal_ofReal.aemeasurable
  have hw_lt : ∀ᵐ p ∂π, ENNReal.ofReal (w p) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul_eq : (fun p ↦ (ENNReal.ofReal (w p)).toReal • g p) =
      fun p ↦ g p * w p := by
    ext p; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn p), mul_comm]
  have hint_wd : Integrable g (π.withDensity (fun p ↦ ENNReal.ofReal (w p))) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hw_aem hw_lt, hsmul_eq]
    exact hg_int
  have hZ_ne0 : (ENNReal.ofReal (bayesPartition f_Ttilde π B v))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hZ_ne_top : (ENNReal.ofReal (bayesPartition f_Ttilde π B v))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne'
  rw [bayesPosterior_of_pos hZ]
  refine ⟨(integrable_smul_measure hZ_ne0 hZ_ne_top).mpr hint_wd, ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le,
    smul_eq_mul, integral_withDensity_eq_integral_toReal_smul₀ hw_aem hw_lt, hsmul_eq]

/-- Posterior expectation `A_B(v) = ∫ p, f_T (v 0, p) ∂(bayesPosterior ...)` from
`\eqref{eq:EB-rewritten}`. -/
noncomputable def exchLimitAB {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) : ℝ :=
  ∫ p, f_T (v 0, p) ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ))

/-- Definitional expansion of `exchLimitAB`. -/
lemma exchLimitAB_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    exchLimitAB f_T f_Ttilde π B v =
      ∫ p, f_T (v 0, p) ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ)) := by rfl

/-- Pointwise evaluation of `exchLimitAB`. -/
@[simp, grind =]
lemma exchLimitAB_apply {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    exchLimitAB f_T f_Ttilde π B v =
      ∫ p, f_T (v 0, p) ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ)) := by rfl

/-- Posterior expectation `D_B(v)` from `\eqref{eq:EB-rewritten}`:
`∫ p, f_Ttilde (v 0, p) * ((1 / (B + 1)) * ∑ j : Fin B, w (v j.succ, p)) ∂post_B`. -/
noncomputable def exchLimitDB {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) : ℝ :=
  ∫ p, f_Ttilde (v 0, p) *
      ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))
    ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ))

/-- Definitional expansion of `exchLimitDB`. -/
lemma exchLimitDB_def {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    exchLimitDB f_T f_Ttilde π B v =
      ∫ p, f_Ttilde (v 0, p) *
          ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))
        ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ)) := by rfl

/-- Pointwise evaluation of `exchLimitDB`. -/
@[simp, grind =]
lemma exchLimitDB_apply {𝓣 P : Type*} [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (π : Measure P) (B : ℕ) (v : Fin (B + 1) → 𝓣) :
    exchLimitDB f_T f_Ttilde π B v =
      ∫ p, f_Ttilde (v 0, p) *
          ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))
        ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ v i.succ)) := by rfl

/-- **Step 1 (`\eqref{eq:EB-rewritten}`)**: under pointwise absolute continuity
`f_Ttilde (t, p) = 0 → f_T (t, p) = 0`, integrability of the permuted product densities, and
positive normalizing constant `0 < Z_B`, `bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B) v`
rewrites as `exchLimitAB / ((1 / (B + 1)) * exchLimitAB + exchLimitDB)`. -/
theorem bExchGROEVal_eq_ratio_AB_DB {𝓣 P : Type*} [MeasurableSpace P]
    {f_T f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} {B : ℕ} {v : Fin (B + 1) → 𝓣}
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf2_meas : ∀ t, Measurable (fun p ↦ f_Ttilde (t, p)))
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (hint_perm : ∀ σ : Equiv.Perm (Fin (B + 1)),
      Integrable (fun p ↦ f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p)) π)
    (hZ_pos : 0 < bayesPartition f_Ttilde π B (fun i : Fin B ↦ v i.succ)) :
    bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B) v =
      exchLimitAB f_T f_Ttilde π B v /
        ((1 / (B + 1 : ℝ)) * exchLimitAB f_T f_Ttilde π B v +
          exchLimitDB f_T f_Ttilde π B v) := by
  let Z : ℝ := bayesPartition f_Ttilde π B (fun i ↦ v i.succ)
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hperm1 : Integrable (fun p ↦ f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p)) π :=
    hint_perm 1
  have hAB : exchLimitAB f_T f_Ttilde π B v = Z⁻¹ * bExchMargDensity f_T f_Ttilde π B v := by
    rw [exchLimitAB_def, bExchMargDensity_def]
    exact (integral_bayesPosterior_of_pos hf2_nn hf2_meas hZ_pos hperm1).2
  have hpt_collapse : ∀ p : P,
      (1 / (Nat.factorial (B + 1) : ℝ)) *
          ∑ σ : Equiv.Perm (Fin (B + 1)),
            f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p) =
        (1 / (B + 1 : ℝ)) * (f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p)) +
          f_Ttilde (v 0, p) *
            ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p)) *
            ∏ i : Fin B, f_Ttilde (v i.succ, p) := fun p ↦ by
    have hcol := sum_perm_prod_collapse_of_absCont
      (a := fun i ↦ f_T (v i, p)) (b := fun i ↦ f_Ttilde (v i, p))
      (fun i hi ↦ hac (v i) p hi)
    have hite : (∑ j : Fin B, if f_Ttilde (v j.succ, p) = 0 then 0 else
        f_T (v j.succ, p) / f_Ttilde (v j.succ, p)) =
        ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h0
      · rw [h0, div_zero]
      · rfl
    rw [hcol, hite]
    have hfact : (Nat.factorial (B + 1) : ℝ) = (B + 1 : ℝ) * (Nat.factorial B : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hBfac : (Nat.factorial B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
    have hB1 : (B + 1 : ℝ) ≠ 0 := by positivity
    rw [hfact]
    field_simp [hBfac, hB1]
  have hint_tot : Integrable (fun p ↦
      (1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)),
          f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p)) π :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun σ _ ↦ hint_perm σ).const_mul _
  have hint_db_prod : Integrable (fun p ↦
      (f_Ttilde (v 0, p) *
        ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))) *
        ∏ i : Fin B, f_Ttilde (v i.succ, p)) π := by
    have hsub : (fun p ↦
        (f_Ttilde (v 0, p) *
          ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))) *
          ∏ i : Fin B, f_Ttilde (v i.succ, p)) =
        fun p ↦
          ((1 / (Nat.factorial (B + 1) : ℝ)) *
            ∑ σ : Equiv.Perm (Fin (B + 1)),
              f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p)) -
            (1 / (B + 1 : ℝ)) * (f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p)) := by
      ext p; linarith [hpt_collapse p]
    rw [hsub]
    exact hint_tot.sub (hperm1.const_mul _)
  have hDB : exchLimitDB f_T f_Ttilde π B v =
      Z⁻¹ * ∫ p, (f_Ttilde (v 0, p) *
          ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p))) *
          ∏ i : Fin B, f_Ttilde (v i.succ, p) ∂π := by
    rw [exchLimitDB_def]
    exact (integral_bayesPosterior_of_pos hf2_nn hf2_meas hZ_pos hint_db_prod).2
  have hden : (1 / (Nat.factorial (B + 1) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (B + 1)), bExchMargDensity f_T f_Ttilde π B (v ∘ σ) =
      Z * ((1 / (B + 1 : ℝ)) * exchLimitAB f_T f_Ttilde π B v +
        exchLimitDB f_T f_Ttilde π B v) := by
    simp only [bExchMargDensity_apply, Function.comp_apply]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun σ _ ↦ hint_perm σ,
      ← integral_const_mul]
    have hcongr : ∫ p, (1 / (Nat.factorial (B + 1) : ℝ)) *
          ∑ σ : Equiv.Perm (Fin (B + 1)),
            f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p) ∂π =
        ∫ p, (1 / (B + 1 : ℝ)) * (f_T (v 0, p) * ∏ i : Fin B, f_Ttilde (v i.succ, p)) +
          f_Ttilde (v 0, p) *
            ((1 / (B + 1 : ℝ)) * ∑ j : Fin B, f_T (v j.succ, p) / f_Ttilde (v j.succ, p)) *
            ∏ i : Fin B, f_Ttilde (v i.succ, p) ∂π :=
      integral_congr_ae (Eventually.of_forall hpt_collapse)
    rw [hcongr, integral_add (hperm1.const_mul _) hint_db_prod, integral_const_mul,
      hAB, hDB, bExchMargDensity_def]
    field_simp [hZ_ne]
  have hnum : bExchMargDensity f_T f_Ttilde π B v = Z * exchLimitAB f_T f_Ttilde π B v := by
    rw [hAB]; field_simp [hZ_ne]
  rw [bExchGROEVal_apply, hnum, hden, mul_div_mul_left _ _ hZ_ne]

/-- Boundedness and measurability of `f_T, f_Ttilde` ensure integrability of every permuted
product density against a finite measure `π`. -/
lemma integrable_perm_bExchProd_of_bdd {𝓣 P : Type*} [MeasurableSpace P]
    {f_T f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} [IsFiniteMeasure π]
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ t, Measurable (fun p ↦ f_T (t, p)))
    (hf2_meas : ∀ t, Measurable (fun p ↦ f_Ttilde (t, p)))
    {C : ℝ} (hbdd : ∀ t p, f_T (t, p) ≤ C ∧ f_Ttilde (t, p) ≤ C)
    (B : ℕ) (v : Fin (B + 1) → 𝓣) (σ : Equiv.Perm (Fin (B + 1))) :
    Integrable (fun p ↦ f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p)) π := by
  have hm : Measurable (fun p ↦
      f_T (v (σ 0), p) * ∏ i : Fin B, f_Ttilde (v (σ i.succ), p)) :=
    (hf1_meas _).mul (Finset.measurable_prod Finset.univ fun i _ ↦ hf2_meas _)
  rcases isEmpty_or_nonempty P with _ | ⟨⟨p₀⟩⟩
  · rw [Measure.eq_zero_of_isEmpty π]; exact integrable_zero_measure
  · have hC : 0 ≤ C := (hf1_nn (v (σ 0), p₀)).trans (hbdd _ _).1
    refine Integrable.of_bound hm.aestronglyMeasurable (C * C ^ B)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hf1_nn _) (Finset.prod_nonneg fun _ _ ↦ hf2_nn _))]
    have hprod := finset_prod_le_pow (Finset.univ : Finset (Fin B))
      (f := fun i ↦ f_Ttilde (v (σ i.succ), p))
      (fun i _ ↦ hf2_nn (v (σ i.succ), p)) (fun i _ ↦ (hbdd (v (σ i.succ)) p).2)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    exact mul_le_mul (hbdd _ _).1 hprod (Finset.prod_nonneg fun _ _ ↦ hf2_nn _) hC

end Step1

/-! ### 2. Step 2: Convergence of `A_B` (`tendsto_exchLimit_AB`) -/

section Step2

/-- **Step 2 (`A_B` convergence)**: for a continuous function `p ↦ f_T (t, p)` on a compact
space `P`, weak convergence `post B → Pi₀` implies `∫ p, f_T (t, p) ∂post B → ∫ p, f_T (t, p) ∂Pi₀`
and `(1 / ((B : ℝ) + 1)) * ∫ p, f_T (t, p) ∂post B → 0`. -/
theorem tendsto_exchLimit_AB {𝓣 P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P]
    {f_T : 𝓣 × P → ℝ} (hf1_cont : ∀ t, Continuous (fun p ↦ f_T (t, p)))
    {post : ℕ → ProbabilityMeasure P} {Pi₀ : ProbabilityMeasure P}
    (hpost : Tendsto post atTop (𝓝 Pi₀)) (t : 𝓣) :
    Tendsto (fun B ↦ ∫ p, f_T (t, p) ∂(post B : Measure P)) atTop
        (𝓝 (∫ p, f_T (t, p) ∂(Pi₀ : Measure P))) ∧
      Tendsto (fun B : ℕ ↦ (1 / ((B : ℝ) + 1)) * ∫ p, f_T (t, p) ∂(post B : Measure P)) atTop
        (𝓝 0) := by
  let g : BoundedContinuousFunction P ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p ↦ f_T (t, p), hf1_cont t⟩
  have hg_lim : Tendsto (fun B ↦ ∫ p, f_T (t, p) ∂(post B : Measure P)) atTop
      (𝓝 (∫ p, f_T (t, p) ∂(Pi₀ : Measure P))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpost) g
  refine ⟨hg_lim, ?_⟩
  simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul hg_lim

/-- Specialization of `tendsto_exchLimit_AB` to `exchLimitAB` along `Fin.cons t (ttilde^B)`. -/
theorem tendsto_exchLimitAB_of_tendsto_post {𝓣 P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P]
    {f_T f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} [IsProbabilityMeasure π]
    (hf1_cont : ∀ t, Continuous (fun p ↦ f_T (t, p)))
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    {Pi₀ : ProbabilityMeasure P} {ttilde : ℕ → 𝓣}
    (hpost : Tendsto (fun B ↦ bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i))
      atTop (𝓝 Pi₀)) (t : 𝓣) :
    Tendsto (fun B ↦ exchLimitAB f_T f_Ttilde π B (Fin.cons t (fun i : Fin B ↦ ttilde i)))
        atTop (𝓝 (∫ p, f_T (t, p) ∂(Pi₀ : Measure P))) ∧
      Tendsto (fun B : ℕ ↦ (1 / ((B : ℝ) + 1)) *
          exchLimitAB f_T f_Ttilde π B (Fin.cons t (fun i : Fin B ↦ ttilde i)))
        atTop (𝓝 0) := by
  have heq : ∀ B : ℕ,
      exchLimitAB f_T f_Ttilde π B (Fin.cons t (fun i : Fin B ↦ ttilde i)) =
        ∫ p, f_T (t, p) ∂(bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i) :
          Measure P) := fun B ↦ by
    rw [exchLimitAB_def, coe_bayesPosteriorPM hf2_nn]; simp [Fin.cons_zero]
  simp_rw [heq]
  exact tendsto_exchLimit_AB hf1_cont hpost t

end Step2

/-! ### 3. Step 3: Uniform strong law for likelihood-ratio averages (`\eqref{eq:ULLN}`) -/

section Step3

/-- Empirical average `w̄_B(p) = B⁻¹ * ∑_{j < B} f_T (ttilde j, p) / f_Ttilde (ttilde j, p)`. -/
noncomputable def wBar {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 × P → ℝ)
    (B : ℕ) (ttilde : ℕ → 𝓣) (p : P) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j ∈ Finset.range B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p)

/-- Definitional expansion of `wBar`. -/
lemma wBar_def {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 × P → ℝ) (B : ℕ) (ttilde : ℕ → 𝓣) (p : P) :
    wBar f_T f_Ttilde B ttilde p =
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.range B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p) := by rfl

/-- Pointwise evaluation of `wBar`. -/
@[simp, grind =]
lemma wBar_apply {𝓣 P : Type*} (f_T f_Ttilde : 𝓣 × P → ℝ) (B : ℕ) (ttilde : ℕ → 𝓣) (p : P) :
    wBar f_T f_Ttilde B ttilde p =
      (B : ℝ)⁻¹ * ∑ j ∈ Finset.range B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p) := by rfl

/-- Population expectation `r(p₀, p) = ∫ t', f_T (t', p) / f_Ttilde (t', p) ∂(Ksharp p₀)`. -/
noncomputable def exchLikRatioMean {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (Ksharp : Kernel P 𝓣) (p₀ p : P) : ℝ :=
  ∫ t', f_T (t', p) / f_Ttilde (t', p) ∂(Ksharp p₀)

/-- Definitional expansion of `exchLikRatioMean`. -/
lemma exchLikRatioMean_def {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (Ksharp : Kernel P 𝓣) (p₀ p : P) :
    exchLikRatioMean f_T f_Ttilde Ksharp p₀ p =
      ∫ t', f_T (t', p) / f_Ttilde (t', p) ∂(Ksharp p₀) := by rfl

/-- Pointwise evaluation of `exchLikRatioMean`. -/
@[simp, grind =]
lemma exchLikRatioMean_apply {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    (f_T f_Ttilde : 𝓣 × P → ℝ) (Ksharp : Kernel P 𝓣) (p₀ p : P) :
    exchLikRatioMean f_T f_Ttilde Ksharp p₀ p =
      ∫ t', f_T (t', p) / f_Ttilde (t', p) ∂(Ksharp p₀) := by rfl

/-- At `p = p₀`, the likelihood ratio `t' ↦ f_T (t', p₀) / f_Ttilde (t', p₀)` is `Ksharp p₀`-
integrable with expectation `exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₀ = 1`. -/
lemma exchLikRatioMean_self {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P] {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × P → ℝ} (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    (p₀ : P) :
    Integrable (fun t' ↦ f_T (t', p₀) / f_Ttilde (t', p₀)) (Ksharp p₀) ∧
      exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₀ = 1 := by
  have hm1 : Measurable (fun t ↦ f_T (t, p₀)) := hf1_meas p₀
  have h2_aem : AEMeasurable (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p₀))) ν :=
    (hf2_meas p₀).ennreal_ofReal.aemeasurable
  have h2_lt : ∀ᵐ t ∂ν, ENNReal.ofReal (f_Ttilde (t, p₀)) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hprod_eq : (fun t ↦ (ENNReal.ofReal (f_Ttilde (t, p₀))).toReal •
      (f_T (t, p₀) / f_Ttilde (t, p₀))) = fun t ↦ f_T (t, p₀) := by
    ext t; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf2_nn _)]
    by_cases h0 : f_Ttilde (t, p₀) = 0
    · rw [h0, zero_mul, hac t p₀ h0]
    · exact mul_div_cancel₀ _ h0
  have hlint1 : ∫⁻ t, ENNReal.ofReal (f_T (t, p₀)) ∂ν = 1 := by
    have h : K_T p₀ Set.univ = 1 := measure_univ
    rwa [hK_T p₀, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  have hint1 : Integrable (fun t ↦ f_T (t, p₀)) ν :=
    ⟨hm1.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ hf1_nn _), hlint1]
      exact ENNReal.one_lt_top⟩
  rw [exchLikRatioMean_def, hKsharp p₀]
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' h2_aem h2_lt, hprod_eq]; exact hint1
  · rw [integral_withDensity_eq_integral_toReal_smul₀ h2_aem h2_lt, hprod_eq,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hf1_nn _)
        hm1.aestronglyMeasurable, hlint1, ENNReal.toReal_one]

/-- Integrability of `t' ↦ f_T (t', p) / f_Ttilde (t', p)` under `Ksharp p₀` for every `p` via the
Lipschitz likelihood-ratio envelope `L`. -/
lemma integrable_likRatio_of_lipschitz {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    [PseudoMetricSpace P] {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    {Ksharp : Kernel P 𝓣} {L : 𝓣 → ℝ} {p₀ : P}
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (hL_int : Integrable L (Ksharp p₀))
    (hint₀ : Integrable (fun t' ↦ f_T (t', p₀) / f_Ttilde (t', p₀)) (Ksharp p₀)) (p : P) :
    Integrable (fun t' ↦ f_T (t', p) / f_Ttilde (t', p)) (Ksharp p₀) := by
  have hm : Measurable (fun t' ↦ f_T (t', p) / f_Ttilde (t', p)) :=
    (hf1_meas p).div (hf2_meas p)
  have hmaj : Integrable (fun t' ↦
      f_T (t', p₀) / f_Ttilde (t', p₀) + L t' * dist p p₀) (Ksharp p₀) :=
    hint₀.add (hL_int.mul_const (dist p p₀))
  refine hmaj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun t' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf1_nn _) (hf2_nn _))]
  have h1 := (abs_le.mp (hL_lip t' p p₀)).2
  linarith

/-- Lipschitz bound on `exchLikRatioMean f_T f_Ttilde Ksharp p₀` with constant
`∫ t', L t' ∂Ksharp p₀`. -/
lemma abs_exchLikRatioMean_sub_le {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    [PseudoMetricSpace P] {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    {Ksharp : Kernel P 𝓣} {L : 𝓣 → ℝ} {p₀ : P}
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (hL_int : Integrable L (Ksharp p₀))
    (hint₀ : Integrable (fun t' ↦ f_T (t', p₀) / f_Ttilde (t', p₀)) (Ksharp p₀))
    (p₁ p₂ : P) :
    |exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₁ - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₂| ≤
      (∫ t', L t' ∂Ksharp p₀) * dist p₁ p₂ := by
  have hint₁ := integrable_likRatio_of_lipschitz hf1_nn hf2_nn hf1_meas hf2_meas hL_lip hL_int
    hint₀ p₁
  have hint₂ := integrable_likRatio_of_lipschitz hf1_nn hf2_nn hf1_meas hf2_meas hL_lip hL_int
    hint₀ p₂
  calc
    |exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₁ - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p₂|
      = |∫ t', (f_T (t', p₁) / f_Ttilde (t', p₁) - f_T (t', p₂) / f_Ttilde (t', p₂))
          ∂Ksharp p₀| := by
          rw [exchLikRatioMean_def, exchLikRatioMean_def, ← integral_sub hint₁ hint₂]
    _ ≤ ∫ t', |f_T (t', p₁) / f_Ttilde (t', p₁) - f_T (t', p₂) / f_Ttilde (t', p₂)|
          ∂Ksharp p₀ := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ t', L t' * dist p₁ p₂ ∂Ksharp p₀ :=
          integral_mono (hint₁.sub hint₂).abs (hL_int.mul_const (dist p₁ p₂))
            fun t' ↦ hL_lip t' p₁ p₂
    _ = (∫ t', L t' ∂Ksharp p₀) * dist p₁ p₂ := integral_mul_const _ _

/-- Continuity of `exchLikRatioMean f_T f_Ttilde Ksharp p₀` under the Lipschitz envelope `L`. -/
lemma continuous_exchLikRatioMean {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    [PseudoMetricSpace P] {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    {Ksharp : Kernel P 𝓣} {L : 𝓣 → ℝ} {p₀ : P}
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (hL_int : Integrable L (Ksharp p₀))
    (hint₀ : Integrable (fun t' ↦ f_T (t', p₀) / f_Ttilde (t', p₀)) (Ksharp p₀)) :
    Continuous (exchLikRatioMean f_T f_Ttilde Ksharp p₀) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let M : ℝ := max (∫ t', L t' ∂Ksharp p₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨ε / M, div_pos hε hM_pos, fun p' hp' ↦ ?_⟩
  rw [Real.dist_eq]
  calc
    |exchLikRatioMean f_T f_Ttilde Ksharp p₀ p' - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p|
      ≤ (∫ t', L t' ∂Ksharp p₀) * dist p' p :=
        abs_exchLikRatioMean_sub_le hf1_nn hf2_nn hf1_meas hf2_meas hL_lip hL_int hint₀ p' p
    _ ≤ M * dist p' p := mul_le_mul_of_nonneg_right (le_max_left _ 1) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hp' hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private noncomputable def measurableLipEnv {𝓣 P : Type*} [PseudoMetricSpace P]
    (w : 𝓣 → P → ℝ) (d : ℕ → P) (t : 𝓣) : ℝ :=
  (⨆ n : ℕ, ⨆ m : ℕ, ENNReal.ofReal (|w t (d n) - w t (d m)| / dist (d n) (d m))).toReal

private lemma measurable_measurableLipEnv {𝓣 P : Type*} [MeasurableSpace 𝓣] [PseudoMetricSpace P]
    {w : 𝓣 → P → ℝ} (hw_meas : ∀ p, Measurable (fun t ↦ w t p)) (d : ℕ → P) :
    Measurable (measurableLipEnv w d) := by
  refine Measurable.ennreal_toReal (Measurable.iSup fun n ↦ Measurable.iSup fun m ↦ ?_)
  exact ((continuous_abs.measurable.comp ((hw_meas (d n)).sub (hw_meas (d m)))).div_const
    _).ennreal_ofReal

private lemma measurableLipEnv_le {𝓣 P : Type*} [PseudoMetricSpace P]
    {w : 𝓣 → P → ℝ} {L : 𝓣 → ℝ} (hL_nn : ∀ t, 0 ≤ L t)
    (hL_lip : ∀ t p₁ p₂, |w t p₁ - w t p₂| ≤ L t * dist p₁ p₂) (d : ℕ → P) (t : 𝓣) :
    0 ≤ measurableLipEnv w d t ∧ measurableLipEnv w d t ≤ L t := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hsup : ⨆ n : ℕ, ⨆ m : ℕ,
      ENNReal.ofReal (|w t (d n) - w t (d m)| / dist (d n) (d m)) ≤ ENNReal.ofReal (L t) := by
    refine iSup_le fun n ↦ iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hd : dist (d n) (d m) = 0
    · rw [hd, div_zero]; exact hL_nn t
    · exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hd))).mpr (hL_lip t (d n) (d m))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq (ENNReal.toReal_ofReal (hL_nn t))

private lemma lip_of_measurableLipEnv {𝓣 P : Type*} [PseudoMetricSpace P]
    {w : 𝓣 → P → ℝ} {L : 𝓣 → ℝ} (hL_nn : ∀ t, 0 ≤ L t)
    (hL_lip : ∀ t p₁ p₂, |w t p₁ - w t p₂| ≤ L t * dist p₁ p₂)
    {d : ℕ → P} (hd : DenseRange d) (t : 𝓣) (p₁ p₂ : P) :
    |w t p₁ - w t p₂| ≤ measurableLipEnv w d t * dist p₁ p₂ := by
  have hsup_lt : ⨆ n : ℕ, ⨆ m : ℕ,
      ENNReal.ofReal (|w t (d n) - w t (d m)| / dist (d n) (d m)) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_lt_top (r := L t))
    by_cases hdz : dist (d n) (d m) = 0
    · rw [hdz, div_zero]; exact hL_nn t
    · exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hdz))).mpr (hL_lip t (d n) (d m))
  have hdense : ∀ n m : ℕ, |w t (d n) - w t (d m)| ≤ measurableLipEnv w d t * dist (d n) (d m) := by
    intro n m
    by_cases hdz : dist (d n) (d m) = 0
    · have h0 : w t (d n) = w t (d m) := by
        have hle := hL_lip t (d n) (d m); rw [hdz, mul_zero] at hle
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
      rw [h0, sub_self, abs_zero, hdz, mul_zero]
    · have h1 : ENNReal.ofReal (|w t (d n) - w t (d m)| / dist (d n) (d m)) ≤
          ⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal (|w t (d i) - w t (d j)| / dist (d i) (d j)) :=
        le_iSup_of_le n (le_iSup (fun j ↦
          ENNReal.ofReal (|w t (d n) - w t (d j)| / dist (d n) (d j))) m)
      have h2 := ENNReal.toReal_mono hsup_lt.ne h1
      rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) dist_nonneg)] at h2
      exact (div_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hdz))).mp h2
  have hw_cont : Continuous (w t) := by
    rw [Metric.continuous_iff]
    intro p ε hε
    let C₀ : ℝ := max (L t) 1
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    refine ⟨ε / C₀, div_pos hε hC₀_pos, fun q hq ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |w t q - w t p| ≤ L t * dist q p := hL_lip t q p
      _ ≤ C₀ * dist q p := mul_le_mul_of_nonneg_right (le_max_left _ 1) dist_nonneg
      _ < C₀ * (ε / C₀) := mul_lt_mul_of_pos_left hq hC₀_pos
      _ = ε := mul_div_cancel₀ ε hC₀_pos.ne'
  obtain ⟨u, hu⟩ := denseRange_exists_seq_tendsto hd p₁
  obtain ⟨v, hv⟩ := denseRange_exists_seq_tendsto hd p₂
  have hlhs : Tendsto (fun k ↦ |w t (d (u k)) - w t (d (v k))|) atTop (𝓝 |w t p₁ - w t p₂|) :=
    ((hw_cont.continuousAt.tendsto.comp hu).sub (hw_cont.continuousAt.tendsto.comp hv)).abs
  have hrhs : Tendsto (fun k ↦ measurableLipEnv w d t * dist (d (u k)) (d (v k))) atTop
      (𝓝 (measurableLipEnv w d t * dist p₁ p₂)) := tendsto_const_nhds.mul (hu.dist hv)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hdense (u k) (v k))

/-- **Step 3 (`\eqref{eq:ULLN}`)**: for each fixed parameter `p₀ : P`, under the Lipschitz
likelihood-ratio condition (Assumption 2), the empirical average `wBar B ttilde p` converges
`(Ksharp p₀)^{⊗ ℕ}`-almost surely and uniformly over compact `P` to
`exchLikRatioMean f_T f_Ttilde Ksharp p₀ p`. -/
theorem ae_uniform_tendsto_wBar {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace.SeparableSpace P]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {L : 𝓣 → ℝ} (hL_nn : ∀ t, 0 ≤ L t)
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (p₀ : P) (hL_int : Integrable L (Ksharp p₀)) :
    ∀ᵐ ttilde ∂(Measure.infinitePi fun _ : ℕ ↦ Ksharp p₀),
      ∀ ε > 0, ∀ᶠ B in atTop, ∀ p : P,
        |wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p| < ε := by
  let μ : Measure (ℕ → 𝓣) := Measure.infinitePi fun _ : ℕ ↦ Ksharp p₀
  have : Nonempty P := ⟨p₀⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq P
  let w : 𝓣 → P → ℝ := fun t p ↦ f_T (t, p) / f_Ttilde (t, p)
  let env : 𝓣 → ℝ := measurableLipEnv w d
  have hw_meas : ∀ p : P, Measurable (fun t ↦ w t p) := fun p ↦ (hf1_meas p).div (hf2_meas p)
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ksharp p₀) 0
  have hint₀ : Integrable (fun t ↦ w t p₀) (Ksharp p₀) :=
    (exchLikRatioMean_self hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp p₀).1
  have henv_meas : Measurable env := measurable_measurableLipEnv hw_meas d
  have henv_nn : ∀ t, 0 ≤ env t := fun t ↦ (measurableLipEnv_le hL_nn hL_lip d t).1
  have henv_int_K : Integrable env (Ksharp p₀) :=
    hL_int.mono' henv_meas.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (henv_nn t)]
      exact (measurableLipEnv_le hL_nn hL_lip d t).2)
  have hmean : ∀ p : P,
      ∫ ttilde, w (ttilde 0) p ∂μ = exchLikRatioMean f_T f_Ttilde Ksharp p₀ p := fun p ↦ by
    have hmap : Measure.map (fun x : ℕ → 𝓣 ↦ x 0) μ = Ksharp p₀ := hmp0.map_eq
    rw [exchLikRatioMean_def, ← hmap,
      integral_map (measurable_pi_apply 0).aemeasurable (hw_meas p).aestronglyMeasurable]
  have huslln := ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion_of_iid
    (Θ := (Set.univ : Set P)) isCompact_univ
    (Z := fun k (ttilde : ℕ → 𝓣) ↦ ttilde k) (f := w) (env := env)
    (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ksharp p₀)
      (X := fun _ t ↦ t) (fun _ ↦ measurable_id)).indepFun hij)
    (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      change Measure.map (Function.eval k) μ = Measure.map (Function.eval 0) μ
      rw [(measurePreserving_eval_infinitePi _ k).map_eq, hmp0.map_eq]⟩)
    henv_nn
    (fun t p₁ _ p₂ _ ↦ lip_of_measurableLipEnv hL_nn hL_lip hd t p₁ p₂)
    (fun p _ ↦ hw_meas p)
    henv_meas
    (fun p _ ↦ hmp0.integrable_comp_of_integrable
      (integrable_likRatio_of_lipschitz hf1_nn hf2_nn hf1_meas hf2_meas hL_lip hL_int hint₀ p))
    (hmp0.integrable_comp_of_integrable henv_int_K)
  filter_upwards [huslln] with ttilde htt ε hε
  filter_upwards [htt ε hε] with B hB p
  have hwB : sampleAvgCriterion (fun k (v : ℕ → 𝓣) p ↦ w (v k) p) B ttilde p =
      wBar f_T f_Ttilde B ttilde p := rfl
  rw [← hwB, ← hmean p]
  exact hB p (Set.mem_univ p)

end Step3

/-! ### 4. Step 4: Convergence of `D_B` (`tendsto_exchLimit_DB`) -/

section Step4

/-- On the `Ksharp`-fiber of `p₀`, `exchLikRatioMean f_T f_Ttilde Ksharp p₀ p = 1`. -/
lemma exchLikRatioMean_eq_one_of_kernel_eq {𝓣 P : Type*} [MeasurableSpace 𝓣] [MeasurableSpace P]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun t ↦ f_T (t, p)))
    (hf2_meas : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)))
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {p₀ p : P} (hker : Ksharp p = Ksharp p₀) :
    exchLikRatioMean f_T f_Ttilde Ksharp p₀ p = 1 := by
  rw [exchLikRatioMean_def, ← hker]
  exact (exchLikRatioMean_self hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp p).2

/-- **Step 4 (`D_B` convergence)**: for fixed `(p₀, t, ttilde)`, weak convergence `post → Pi₀`
to a measure supported on the `Ksharp`-fiber of `p₀` where
`f_Ttilde (t, ·) =ᵐ[Pi₀] f_Ttilde (t, p₀)` and uniform convergence
`wBar B ttilde → exchLikRatioMean f_T f_Ttilde Ksharp p₀` imply that
`D_B(t)` converges to `f_Ttilde (t, p₀)`. -/
theorem tendsto_exchLimit_DB {𝓣 P : Type*} [MeasurableSpace 𝓣] [PseudoMetricSpace P]
    [CompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun s ↦ f_T (s, p)))
    (hf2_meas : ∀ p, Measurable (fun s ↦ f_Ttilde (s, p)))
    (hf2_cont : ∀ s, Continuous (fun p ↦ f_Ttilde (s, p)))
    (hac : ∀ s p, f_Ttilde (s, p) = 0 → f_T (s, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun s ↦ ENNReal.ofReal (f_T (s, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun s ↦ ENNReal.ofReal (f_Ttilde (s, p))))
    {L : 𝓣 → ℝ}
    (hL_lip : ∀ s p₁ p₂,
      |f_T (s, p₁) / f_Ttilde (s, p₁) - f_T (s, p₂) / f_Ttilde (s, p₂)| ≤ L s * dist p₁ p₂)
    {p₀ : P} (hL_int : Integrable L (Ksharp p₀))
    {ttilde : ℕ → 𝓣}
    (hunif : ∀ ε > 0, ∀ᶠ B in atTop, ∀ p : P,
      |wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p| < ε)
    {post : ℕ → ProbabilityMeasure P} {Pi₀ : ProbabilityMeasure P}
    (hpost : Tendsto post atTop (𝓝 Pi₀))
    (hfiber_K : ∀ᵐ p ∂(Pi₀ : Measure P), Ksharp p = Ksharp p₀)
    {t : 𝓣} (hfiber_f : ∀ᵐ p ∂(Pi₀ : Measure P), f_Ttilde (t, p) = f_Ttilde (t, p₀)) :
    Tendsto (fun B ↦ ∫ p, f_Ttilde (t, p) *
        ((1 / ((B : ℝ) + 1)) * ∑ j : Fin B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p))
        ∂(post B : Measure P))
      atTop (𝓝 (f_Ttilde (t, p₀))) := by
  have hint₀ :=
    (exchLikRatioMean_self hf1_nn hf2_nn hf1_meas hf2_meas hac K_T Ksharp hK_T hKsharp p₀).1
  have hr_cont : Continuous (exchLikRatioMean f_T f_Ttilde Ksharp p₀) :=
    continuous_exchLikRatioMean hf1_nn hf2_nn hf1_meas hf2_meas hL_lip hL_int hint₀
  let φ_bcf : BoundedContinuousFunction P ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ f_Ttilde (t, p) * exchLikRatioMean f_T f_Ttilde Ksharp p₀ p,
      (hf2_cont t).mul hr_cont⟩
  have hmain_lim : Tendsto (fun B ↦ ∫ p, φ_bcf p ∂(post B : Measure P)) atTop
      (𝓝 (∫ p, φ_bcf p ∂(Pi₀ : Measure P))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpost) φ_bcf
  have hlim_val : ∫ p, φ_bcf p ∂(Pi₀ : Measure P) = f_Ttilde (t, p₀) := by
    have hcongr : (fun p ↦ φ_bcf p) =ᵐ[(Pi₀ : Measure P)] fun _ ↦ f_Ttilde (t, p₀) := by
      filter_upwards [hfiber_K, hfiber_f] with p hpK hpf
      change f_Ttilde (t, p) * exchLikRatioMean f_T f_Ttilde Ksharp p₀ p = f_Ttilde (t, p₀)
      rw [hpf, exchLikRatioMean_eq_one_of_kernel_eq hf1_nn hf2_nn hf1_meas hf2_meas hac
        K_T Ksharp hK_T hKsharp hpK, mul_one]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  rw [hlim_val] at hmain_lim
  let ft_bcf : BoundedContinuousFunction P ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p ↦ f_Ttilde (t, p), hf2_cont t⟩
  have hwBar_cont : ∀ B : ℕ, Continuous (wBar f_T f_Ttilde B ttilde) := fun B ↦ by
    change Continuous (fun p ↦ wBar f_T f_Ttilde B ttilde p)
    simp only [wBar_def]
    exact continuous_const.mul (continuous_finsetSum (Finset.range B) fun j _ ↦
      continuous_likRatio_of_lip hL_lip (ttilde j))
  let C_t : ℝ := ‖ft_bcf‖
  have hC_t_nn : 0 ≤ C_t := norm_nonneg _
  have hft_bdd : ∀ p : P, f_Ttilde (t, p) ≤ C_t := fun p ↦
    (le_abs_self _).trans (ft_bcf.norm_coe_le_norm p)
  have hrem_lim : Tendsto (fun B ↦
      ∫ p, f_Ttilde (t, p) *
        (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p)
        ∂(post B : Measure P)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M_t : ℝ := max C_t 1
    have hM_t_pos : 0 < M_t := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / (2 * M_t)) (by positivity))
    refine ⟨N, fun B hB ↦ ?_⟩
    have hpt_bd : ∀ p : P, ‖f_Ttilde (t, p) *
        (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p)‖ ≤
        C_t * (ε / (2 * M_t)) := fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf2_nn _)]
      exact mul_le_mul (hft_bdd p) (hN B hB p).le (abs_nonneg _) hC_t_nn
    rw [Real.dist_eq, sub_zero]
    have hnorm := norm_integral_le_of_norm_le_const (μ := (post B : Measure P))
      (Eventually.of_forall hpt_bd)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at hnorm
    calc
      |∫ p, f_Ttilde (t, p) *
          (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p)
          ∂(post B : Measure P)| ≤ C_t * (ε / (2 * M_t)) := hnorm
      _ ≤ M_t * (ε / (2 * M_t)) := mul_le_mul_of_nonneg_right (le_max_left _ 1) (by positivity)
      _ = ε / 2 := by field_simp [hM_t_pos.ne']
      _ < ε := half_lt_self hε
  have hsplit : ∀ B : ℕ,
      ∫ p, f_Ttilde (t, p) *
          ((1 / ((B : ℝ) + 1)) * ∑ j : Fin B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p))
          ∂(post B : Measure P) =
        ((B : ℝ) / ((B : ℝ) + 1)) *
          ((∫ p, φ_bcf p ∂(post B : Measure P)) +
            ∫ p, f_Ttilde (t, p) *
              (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p)
              ∂(post B : Measure P)) := fun B ↦ by
    have hdiff_cont : Continuous (fun p ↦ f_Ttilde (t, p) *
        (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p)) :=
      (hf2_cont t).mul ((hwBar_cont B).sub hr_cont)
    have hint2 : Integrable (fun p ↦ f_Ttilde (t, p) *
        (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p))
        (post B : Measure P) := (BoundedContinuousFunction.mkOfCompact ⟨_, hdiff_cont⟩).integrable _
    rw [← integral_add (φ_bcf.integrable _) hint2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    change f_Ttilde (t, p) *
        ((1 / ((B : ℝ) + 1)) * ∑ j : Fin B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p)) =
      ((B : ℝ) / ((B : ℝ) + 1)) *
        (f_Ttilde (t, p) * exchLikRatioMean f_T f_Ttilde Ksharp p₀ p +
          f_Ttilde (t, p) *
            (wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p))
    rw [wBar_def, Fin.sum_univ_eq_sum_range (fun j ↦ f_T (ttilde j, p) / f_Ttilde (ttilde j, p))]
    rcases eq_or_ne B 0 with rfl | hB
    · simp
    · have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB
      have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hB_ne, hB1]; ring
  have hratio : Tendsto (fun B : ℕ ↦ (B : ℝ) / ((B : ℝ) + 1)) atTop (𝓝 1) := by
    have hrew : (fun B : ℕ ↦ (B : ℝ) / ((B : ℝ) + 1)) = fun B : ℕ ↦ 1 - 1 / ((B : ℝ) + 1) := by
      ext B
      have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hB1]; ring
    rw [hrew]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simp_rw [hsplit]
  simpa only [one_mul, add_zero] using hratio.mul (hmain_lim.add hrem_lim)

/-- Specialization of `tendsto_exchLimit_DB` to `exchLimitDB` along `Fin.cons t (ttilde^B)`. -/
theorem tendsto_exchLimitDB_of_tendsto_post {𝓣 P : Type*} [MeasurableSpace 𝓣]
    [PseudoMetricSpace P] [CompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ} {π : Measure P} [IsProbabilityMeasure π]
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : ∀ p, Measurable (fun s ↦ f_T (s, p)))
    (hf2_meas : ∀ p, Measurable (fun s ↦ f_Ttilde (s, p)))
    (hf2_cont : ∀ s, Continuous (fun p ↦ f_Ttilde (s, p)))
    (hac : ∀ s p, f_Ttilde (s, p) = 0 → f_T (s, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun s ↦ ENNReal.ofReal (f_T (s, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun s ↦ ENNReal.ofReal (f_Ttilde (s, p))))
    {L : 𝓣 → ℝ}
    (hL_lip : ∀ s p₁ p₂,
      |f_T (s, p₁) / f_Ttilde (s, p₁) - f_T (s, p₂) / f_Ttilde (s, p₂)| ≤ L s * dist p₁ p₂)
    {p₀ : P} (hL_int : Integrable L (Ksharp p₀))
    {ttilde : ℕ → 𝓣}
    (hunif : ∀ ε > 0, ∀ᶠ B in atTop, ∀ p : P,
      |wBar f_T f_Ttilde B ttilde p - exchLikRatioMean f_T f_Ttilde Ksharp p₀ p| < ε)
    {Pi₀ : ProbabilityMeasure P}
    (hpost : Tendsto (fun B ↦ bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i))
      atTop (𝓝 Pi₀))
    (hfiber_K : ∀ᵐ p ∂(Pi₀ : Measure P), Ksharp p = Ksharp p₀)
    {t : 𝓣} (hfiber_f : ∀ᵐ p ∂(Pi₀ : Measure P), f_Ttilde (t, p) = f_Ttilde (t, p₀)) :
    Tendsto (fun B ↦ exchLimitDB f_T f_Ttilde π B (Fin.cons t (fun i : Fin B ↦ ttilde i)))
      atTop (𝓝 (f_Ttilde (t, p₀))) := by
  have heq : ∀ B : ℕ,
      exchLimitDB f_T f_Ttilde π B (Fin.cons t (fun i : Fin B ↦ ttilde i)) =
        ∫ p, f_Ttilde (t, p) *
            ((1 / ((B : ℝ) + 1)) * ∑ j : Fin B, f_T (ttilde j, p) / f_Ttilde (ttilde j, p))
          ∂(bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i) : Measure P) := fun B ↦ by
    rw [exchLimitDB_def, coe_bayesPosteriorPM hf2_nn]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp_rw [heq]
  exact tendsto_exchLimit_DB hf1_nn hf2_nn hf1_meas hf2_meas hf2_cont hac K_T Ksharp hK_T hKsharp
    hL_lip hL_int hunif hpost hfiber_K hfiber_f

end Step4

/-! ### 5. Step 5: Main Limit Theorem (`Proposition \ref{prop:gro_for_exch_limit}`) -/

section Step5

private lemma ae_eq_of_withDensity_eq {𝓣 : Type*} [MeasurableSpace 𝓣] {ν : Measure 𝓣}
    {f₁ f₂ : 𝓣 → ℝ} (hf₁_nn : ∀ t, 0 ≤ f₁ t) (hf₂_nn : ∀ t, 0 ≤ f₂ t)
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hprob₁ : IsProbabilityMeasure (ν.withDensity (fun t ↦ ENNReal.ofReal (f₁ t))))
    (heq : ν.withDensity (fun t ↦ ENNReal.ofReal (f₁ t)) =
      ν.withDensity (fun t ↦ ENNReal.ofReal (f₂ t))) :
    f₁ =ᵐ[ν] f₂ := by
  have hfi : ∫⁻ t, ENNReal.ofReal (f₁ t) ∂ν ≠ ⊤ := by
    have h1 : (ν.withDensity fun t ↦ ENNReal.ofReal (f₁ t)) Set.univ = 1 := measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [h1]; exact ENNReal.one_ne_top
  have hae := (withDensity_eq_iff hf₁_meas.ennreal_ofReal.aemeasurable
    hf₂_meas.ennreal_ofReal.aemeasurable hfi).mp heq
  filter_upwards [hae] with t ht
  rw [← ENNReal.toReal_ofReal (hf₁_nn t), ← ENNReal.toReal_ofReal (hf₂_nn t), ht]

private lemma ae_pos_canonical_param {Ω 𝓣 P : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace P] {Q : Measure Ω} {π : Measure P} {ν : Measure 𝓣}
    {f_T f_Ttilde : 𝓣 × P → ℝ} (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {P_rv : Ω → P} {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣}
    (hP_rv : Measurable P_rv) (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hjoint : Q.map (fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))) =
      π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) :
    ∀ᵐ ω ∂Q, 0 < f_T (T ω, P_rv ω) ∧ 0 < f_Ttilde (T ω, P_rv ω) ∧
      ∀ i : ℕ, 0 < f_Ttilde (Ttilde i ω, P_rv ω) := by
  have hm1 : MeasurableSet {x : P × 𝓣 × (ℕ → 𝓣) | 0 < f_T (x.2.1, x.1)} :=
    measurableSet_lt measurable_const (hf1_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hm2 : MeasurableSet {x : P × 𝓣 × (ℕ → 𝓣) | 0 < f_Ttilde (x.2.1, x.1)} :=
    measurableSet_lt measurable_const (hf2_meas.comp (measurable_snd.fst.prodMk measurable_fst))
  have hm3 : MeasurableSet {x : P × 𝓣 × (ℕ → 𝓣) | ∀ i : ℕ, 0 < f_Ttilde (x.2.2 i, x.1)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (hf2_meas.comp (((measurable_pi_apply i).comp measurable_snd.snd).prodMk measurable_fst))
  have hcan : ∀ᵐ x ∂(π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)),
      0 < f_T (x.2.1, x.1) ∧ 0 < f_Ttilde (x.2.1, x.1) ∧
        ∀ i : ℕ, 0 < f_Ttilde (x.2.2 i, x.1) := by
    refine Measure.ae_compProd_of_ae_ae (hm1.inter (hm2.inter hm3))
      (Eventually.of_forall fun p ↦ ?_)
    rw [Kernel.prod_apply]
    have hT_pos : ∀ᵐ t ∂(K_T p), 0 < f_T (t, p) := by
      have hm : AEMeasurable (fun t ↦ ENNReal.ofReal (f_T (t, p))) ν :=
        (hf1_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.aemeasurable
      rw [hK_T p, ae_withDensity_iff' hm]
      exact Eventually.of_forall fun _ hne ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
    have h1_pos : ∀ᵐ t ∂(K_T p), 0 < f_Ttilde (t, p) := by
      filter_upwards [hT_pos] with t ht
      exact lt_of_le_of_ne (hf2_nn _) fun h0 ↦ ht.ne' (hac t p h0.symm)
    have hK_pos : ∀ᵐ t ∂(Ksharp p), 0 < f_Ttilde (t, p) := by
      have hm : AEMeasurable (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))) ν :=
        (hf2_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.aemeasurable
      rw [hKsharp p, ae_withDensity_iff' hm]
      exact Eventually.of_forall fun _ hne ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
    have h2_pos : ∀ᵐ v ∂(infiniteResampleKernel Ksharp p), ∀ i : ℕ, 0 < f_Ttilde (v i, p) := by
      rw [ae_all_iff, infiniteResampleKernel_apply]
      exact fun i ↦
        (measurePreserving_eval_infinitePi (fun _ ↦ Ksharp p) i).quasiMeasurePreserving.ae hK_pos
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hT_pos.and h1_pos),
      Measure.quasiMeasurePreserving_snd.ae h2_pos] with y hy1 hy2
    exact ⟨hy1.1, hy1.2, hy2⟩
  let Φ : Ω → P × 𝓣 × (ℕ → 𝓣) := fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))
  have hΦ : Measurable Φ := hP_rv.prodMk (hT.prodMk (Measurable.of_eval hTtilde))
  rw [← hjoint] at hcan
  exact (ae_map_iff hΦ.aemeasurable (hm1.inter (hm2.inter hm3))).mp hcan

private lemma bayesPartition_pos_of_mem_support {𝓣 P : Type*} [MetricSpace P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P}
    [IsProbabilityMeasure π] (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf2_cont : ∀ t, Continuous (fun p ↦ f_Ttilde (t, p)))
    {p₀ : P} (hp₀ : p₀ ∈ π.support) {B : ℕ} {v : Fin B → 𝓣}
    (hv : ∀ i : Fin B, 0 < f_Ttilde (v i, p₀)) :
    0 < bayesPartition f_Ttilde π B v := by
  let g : P → ℝ := fun p ↦ ∏ i : Fin B, f_Ttilde (v i, p)
  have hg_cont : Continuous g := continuous_finsetProd Finset.univ fun i _ ↦ hf2_cont (v i)
  have hg_nn : 0 ≤ g := fun p ↦ Finset.prod_nonneg fun _ _ ↦ hf2_nn _
  have hg_int : Integrable g π := (BoundedContinuousFunction.mkOfCompact ⟨g, hg_cont⟩).integrable π
  have hU_open : IsOpen {p : P | 0 < g p} := isOpen_lt continuous_const hg_cont
  have hp₀_mem : p₀ ∈ {p : P | 0 < g p} := Finset.prod_pos fun i _ ↦ hv i
  have hπ_pos : 0 < π {p : P | 0 < g p} :=
    (Measure.support_eq_forall_isOpen.subset hp₀) _ hp₀_mem hU_open
  have hsupp : Function.support g = {p : P | 0 < g p} := by
    ext p
    simp only [Function.mem_support, Set.mem_ofPred_eq]
    exact ne_comm.trans (hg_nn p).lt_iff_ne.symm
  rw [bayesPartition_def]
  exact (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr (by rwa [hsupp])

private lemma nonempty_of_isProbabilityMeasure {P : Type*} [MeasurableSpace P]
    (π : Measure P) [IsProbabilityMeasure π] : Nonempty P := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : π = 0 := Measure.eq_zero_of_isEmpty π
  have h1 : π Set.univ = 1 := measure_univ
  simp [h0] at h1

private lemma ae_uniform_tendsto_wBar_on_joint {Ω 𝓣 P : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MetricSpace P] [CompactSpace P] [MeasurableSpace P]
    {Q : Measure Ω} {π : Measure P} [IsProbabilityMeasure π]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {L : 𝓣 → ℝ} (hL_nn : ∀ t, 0 ≤ L t)
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (hL_int : ∀ p : P, Integrable L (Ksharp p))
    {P_rv : Ω → P} {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣}
    (hP_rv : Measurable P_rv) (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hjoint : Q.map (fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))) =
      π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) :
    ∀ᵐ ω ∂Q, ∀ ε > 0, ∀ᶠ B in atTop, ∀ p : P,
      |wBar f_T f_Ttilde B (fun i ↦ Ttilde i ω) p -
        exchLikRatioMean f_T f_Ttilde Ksharp (P_rv ω) p| < ε := by
  have : Nonempty P := nonempty_of_isProbabilityMeasure π
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq P
  have hm_r : ∀ q : P, Measurable (fun p₀ : P ↦ exchLikRatioMean f_T f_Ttilde Ksharp p₀ q) :=
    fun q ↦ by
      have hg : StronglyMeasurable (fun x : P × 𝓣 ↦ f_T (x.2, q) / f_Ttilde (x.2, q)) :=
        ((hf1_meas.comp (measurable_snd.prodMk measurable_const)).div
          (hf2_meas.comp (measurable_snd.prodMk measurable_const))).stronglyMeasurable
      exact hg.integral_kernel_prod_right'.measurable
  have hm_wBar : ∀ (B : ℕ) (q : P),
      Measurable (fun x : P × 𝓣 × (ℕ → 𝓣) ↦ wBar f_T f_Ttilde B x.2.2 q) := fun B q ↦ by
    simp only [wBar_def]
    refine measurable_const.mul (Finset.measurable_sum (Finset.range B) fun j _ ↦ ?_)
    exact (hf1_meas.comp (((measurable_pi_apply j).comp measurable_snd.snd).prodMk
      measurable_const)).div (hf2_meas.comp
      (((measurable_pi_apply j).comp measurable_snd.snd).prodMk measurable_const))
  let S : Set (P × 𝓣 × (ℕ → 𝓣)) :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ B : ℕ, ⋂ (_ : N ≤ B), ⋂ n : ℕ,
      {x | |wBar f_T f_Ttilde B x.2.2 (d n) - exchLikRatioMean f_T f_Ttilde Ksharp x.1 (d n)| ≤
        ((k : ℝ) + 1)⁻¹}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun B ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n ↦ measurableSet_le
        (continuous_abs.measurable.comp ((hm_wBar B (d n)).sub ((hm_r (d n)).comp measurable_fst)))
        measurable_const
  have hcan : ∀ᵐ x ∂(π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)), x ∈ S := by
    refine Measure.ae_compProd_of_ae_ae hS_meas (Eventually.of_forall fun p₀ ↦ ?_)
    rw [Kernel.prod_apply, infiniteResampleKernel_apply]
    have hus := ae_uniform_tendsto_wBar hf1_nn hf2_nn
      (fun p ↦ hf1_meas.comp (measurable_id.prodMk measurable_const))
      (fun p ↦ hf2_meas.comp (measurable_id.prodMk measurable_const))
      hac K_T Ksharp hK_T hKsharp hL_nn hL_lip p₀ (hL_int p₀)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hus] with y hy
    simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    intro k
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hy ((k : ℝ) + 1)⁻¹ (by positivity))
    exact ⟨N, fun B hB n ↦ (hN B hB (d n)).le⟩
  let Φ : Ω → P × 𝓣 × (ℕ → 𝓣) := fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))
  have hΦ : Measurable Φ := hP_rv.prodMk (hT.prodMk (Measurable.of_eval hTtilde))
  rw [← hjoint] at hcan
  filter_upwards [(ae_map_iff hΦ.aemeasurable hS_meas).mp hcan] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [one_div] at hk
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, Set.mem_ofPred_eq] at hω
  obtain ⟨N, hN⟩ := hω k
  refine Filter.eventually_atTop.mpr ⟨N, fun B hB p ↦ ?_⟩
  have hint₀ := (exchLikRatioMean_self hf1_nn hf2_nn
    (fun p ↦ hf1_meas.comp (measurable_id.prodMk measurable_const))
    (fun p ↦ hf2_meas.comp (measurable_id.prodMk measurable_const))
    hac K_T Ksharp hK_T hKsharp (P_rv ω)).1
  have hr_cont := continuous_exchLikRatioMean hf1_nn hf2_nn
    (fun p ↦ hf1_meas.comp (measurable_id.prodMk measurable_const))
    (fun p ↦ hf2_meas.comp (measurable_id.prodMk measurable_const))
    hL_lip (hL_int (P_rv ω)) hint₀
  have hwB_cont : Continuous (wBar f_T f_Ttilde B (fun i ↦ Ttilde i ω)) := by
    change Continuous (fun q ↦ wBar f_T f_Ttilde B (fun i ↦ Ttilde i ω) q)
    simp only [wBar_def]
    exact continuous_const.mul (continuous_finsetSum (Finset.range B) fun j _ ↦
      continuous_likRatio_of_lip hL_lip (Ttilde j ω))
  have hdiff_cont : Continuous (fun q : P ↦
      |wBar f_T f_Ttilde B (fun i ↦ Ttilde i ω) q -
        exchLikRatioMean f_T f_Ttilde Ksharp (P_rv ω) q|) :=
    (hwB_cont.sub hr_cont).abs
  obtain ⟨u, hu⟩ := denseRange_exists_seq_tendsto hd p
  have hle_dense : |wBar f_T f_Ttilde B (fun i ↦ Ttilde i ω) p -
      exchLikRatioMean f_T f_Ttilde Ksharp (P_rv ω) p| ≤ ((k : ℝ) + 1)⁻¹ :=
    le_of_tendsto (hdiff_cont.continuousAt.tendsto.comp hu)
      (Eventually.of_forall fun m ↦ hN B hB (u m))
  exact hle_dense.trans_lt hk

private lemma liminf_bayesPosterior_abs_diff {𝓣 P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {f_Ttilde : 𝓣 × P → ℝ} {π : Measure P}
    [IsProbabilityMeasure π] (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf2_cont : ∀ t, Continuous (fun p ↦ f_Ttilde (t, p)))
    {ttilde : ℕ → 𝓣} {Pi₀ : ProbabilityMeasure P}
    (hpost : Tendsto (fun B ↦ bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i))
      atTop (𝓝 Pi₀)) (p₀ : P) (t : 𝓣) :
    Filter.atTop.liminf (fun B ↦ ENNReal.ofReal (∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)|
        ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ ttilde i)))) =
      ENNReal.ofReal (∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)| ∂(Pi₀ : Measure P)) := by
  let φ : BoundedContinuousFunction P ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ |f_Ttilde (t, p) - f_Ttilde (t, p₀)|, ((hf2_cont t).sub continuous_const).abs⟩
  have hlim_r : Tendsto (fun B ↦ ∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)|
      ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ ttilde i))) atTop
      (𝓝 (∫ p, φ p ∂(Pi₀ : Measure P))) := by
    have heq_B : ∀ B, ∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)|
        ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ ttilde i)) =
        ∫ p, φ p ∂(bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ ttilde i) : Measure P) :=
      fun B ↦ by
        simp only [φ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        rw [coe_bayesPosteriorPM hf2_nn]
    simp_rw [heq_B]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpost) φ
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim_r).liminf_eq

private lemma ae_fiber_density_eq {Ω 𝓣 P : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MetricSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    {Q : Measure Ω} {π : Measure P} [IsProbabilityMeasure π]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf2_meas : Measurable f_Ttilde) (hf2_cont : ∀ t, Continuous (fun p ↦ f_Ttilde (t, p)))
    {C : ℝ} (hbdd : ∀ t p, f_T (t, p) ≤ C ∧ f_Ttilde (t, p) ≤ C)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {P_rv : Ω → P} {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣}
    (hP_rv : Measurable P_rv) (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hjoint : Q.map (fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))) =
      π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))
    {Pi₀ : P → ProbabilityMeasure P}
    (hpost : ∀ᵐ ω ∂Q, Tendsto (fun B ↦ bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ Ttilde i ω))
      atTop (𝓝 (Pi₀ (P_rv ω))))
    (hfiber : ∀ p₀ : P, (Pi₀ p₀ : Measure P) {p : P | Ksharp p = Ksharp p₀}ᶜ = 0) :
    ∀ᵐ ω ∂Q, ∀ᵐ p ∂(Pi₀ (P_rv ω) : Measure P), f_Ttilde (T ω, p) = f_Ttilde (T ω, P_rv ω) := by
  have hf2_meas_p : ∀ s, Measurable (fun p ↦ f_Ttilde (s, p)) := fun s ↦
    hf2_meas.comp (measurable_const.prodMk measurable_id)
  have hf2_meas_t : ∀ p, Measurable (fun s ↦ f_Ttilde (s, p)) := fun p ↦
    hf2_meas.comp (measurable_id.prodMk measurable_const)
  let ZSpace := (P × (ℕ → 𝓣)) × 𝓣
  let gB : ℕ → ZSpace → ℝ := fun B z ↦
    ∫ p, |f_Ttilde (z.2, p) - f_Ttilde (z.2, z.1.1)|
      ∂(bayesPosterior f_Ttilde π B (fun i : Fin B ↦ z.1.2 i))
  have hgB_meas : ∀ B : ℕ, Measurable (gB B) := fun B ↦ by
    let F : P × ZSpace → ℝ := fun q ↦ |f_Ttilde (q.2.2, q.1) - f_Ttilde (q.2.2, q.2.1.1)|
    let Gp : P × ZSpace → ℝ := fun q ↦ F q * ∏ i : Fin B, f_Ttilde (q.2.1.2 i, q.1)
    let Zp : P × ZSpace → ℝ := fun q ↦ ∏ i : Fin B, f_Ttilde (q.2.1.2 i, q.1)
    let Zfn : ZSpace → ℝ := fun z ↦ bayesPartition f_Ttilde π B (fun i : Fin B ↦ z.1.2 i)
    have hF_m : Measurable F := continuous_abs.measurable.comp
      ((hf2_meas.comp (measurable_snd.snd.prodMk measurable_fst)).sub
        (hf2_meas.comp (measurable_snd.snd.prodMk measurable_snd.fst.fst)))
    have hZp_m : Measurable Zp := Finset.measurable_prod (Finset.univ : Finset (Fin B))
      fun i _ ↦ hf2_meas.comp
        (((measurable_pi_apply (i : ℕ)).comp measurable_snd.fst.snd).prodMk measurable_fst)
    have hGp_m : Measurable Gp := hF_m.mul hZp_m
    have hZ_m : Measurable Zfn := hZp_m.stronglyMeasurable.integral_prod_left.measurable
    have hrew : gB B = fun z ↦ if 0 < Zfn z then (Zfn z)⁻¹ * ∫ p, Gp (p, z) ∂π
        else ∫ p, F (p, z) ∂π := by
      ext z; dsimp only [gB, Zfn]
      by_cases hZ : 0 < bayesPartition f_Ttilde π B (fun i : Fin B ↦ z.1.2 i)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hZ h)]
        have ⟨p₀⟩ := nonempty_of_isProbabilityMeasure π
        have hC : 0 ≤ C := (hf2_nn (z.2, p₀)).trans (hbdd _ _).2
        have hGp_int : Integrable (fun p ↦ Gp (p, z)) π := by
          refine Integrable.of_bound
            (hGp_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            ((2 * C) * C ^ B) (Eventually.of_forall fun p ↦ ?_)
          have h1 : F (p, z) ≤ 2 * C := by
            dsimp only [F]; rw [abs_le]
            constructor <;> linarith [hf2_nn (z.2, p), hf2_nn (z.2, z.1.1),
              (hbdd z.2 p).2, (hbdd z.2 z.1.1).2]
          have h2 := finset_prod_le_pow (Finset.univ : Finset (Fin B))
            (f := fun i ↦ f_Ttilde (z.1.2 i, p))
            (fun i _ ↦ hf2_nn (z.1.2 i, p)) (fun i _ ↦ (hbdd (z.1.2 i) p).2)
          rw [Finset.card_univ, Fintype.card_fin] at h2
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ hf2_nn _))]
          exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ hf2_nn _) (by positivity)
        exact (integral_bayesPosterior_of_pos hf2_nn hf2_meas_p hZ hGp_int).2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hZ), bayesPosterior_of_nonpos (not_lt.mp hZ)]
    rw [hrew]
    exact Measurable.ite (measurableSet_lt measurable_const hZ_m)
      (hZ_m.inv.mul hGp_m.stronglyMeasurable.integral_prod_left.measurable)
      hF_m.stronglyMeasurable.integral_prod_left.measurable
  let g : ZSpace → ℝ≥0∞ := fun z ↦ Filter.atTop.liminf (fun B ↦ ENNReal.ofReal (gB B z))
  have hg_meas : Measurable g := Measurable.liminf fun B ↦ (hgB_meas B).ennreal_ofReal
  let G : P × (ℕ → 𝓣) → ℝ≥0∞ := fun x ↦ ∫⁻ t, g (x, t) ∂(Kernel.prodMkRight (ℕ → 𝓣) K_T x)
  have hG_meas : Measurable G := Measurable.lintegral_kernel_prod_right hg_meas
  have hG_ae_zero : ∀ᵐ ω ∂Q, G (P_rv ω, fun i ↦ Ttilde i ω) = 0 := by
    filter_upwards [hpost] with ω hω
    let p₀ := P_rv ω
    have hg_eq : ∀ t : 𝓣, g ((p₀, fun i ↦ Ttilde i ω), t) = ENNReal.ofReal
        (∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)| ∂(Pi₀ p₀ : Measure P)) := fun t ↦ by
      dsimp only [g, gB]
      exact liminf_bayesPosterior_abs_diff hf2_nn hf2_cont (ttilde := fun i ↦ Ttilde i ω) hω p₀ t
    have hF_prod_int : Integrable (fun q : 𝓣 × P ↦ |f_Ttilde (q.1, q.2) - f_Ttilde (q.1, p₀)|)
        ((K_T p₀).prod (Pi₀ p₀ : Measure P)) := by
      have hm : Measurable (fun q : 𝓣 × P ↦ |f_Ttilde (q.1, q.2) - f_Ttilde (q.1, p₀)|) :=
        continuous_abs.measurable.comp
          (hf2_meas.sub (hf2_meas.comp (measurable_fst.prodMk measurable_const)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (2 * max C 0) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have hC0 : C ≤ max C 0 := le_max_left C 0
      constructor <;> linarith [hf2_nn (q.1, q.2), hf2_nn (q.1, p₀),
        (hbdd q.1 q.2).2, (hbdd q.1 p₀).2]
    have hfib_zero : (fun p ↦ ∫ t, |f_Ttilde (t, p) - f_Ttilde (t, p₀)| ∂(K_T p₀)) =ᵐ[(Pi₀ p₀ :
        Measure P)] 0 := by
      have hfib_ae : ∀ᵐ p ∂(Pi₀ p₀ : Measure P), Ksharp p = Ksharp p₀ := by
        rw [ae_iff]; exact hfiber p₀
      filter_upwards [hfib_ae] with p hp
      have hν_ae : (fun t ↦ f_Ttilde (t, p)) =ᵐ[ν] (fun t ↦ f_Ttilde (t, p₀)) := by
        apply ae_eq_of_withDensity_eq (fun t ↦ hf2_nn _) (fun t ↦ hf2_nn _)
          (hf2_meas_t p) (hf2_meas_t p₀)
        · rw [← hKsharp p]; infer_instance
        · rw [← hKsharp p, ← hKsharp p₀, hp]
      have hKT_ac : K_T p₀ ≪ ν := by rw [hK_T p₀]; exact withDensity_absolutelyContinuous _ _
      exact integral_eq_zero_of_ae (by filter_upwards [hKT_ac hν_ae] with t ht; simp [ht])
    have hdouble_zero :
        ∫ t, (∫ p, |f_Ttilde (t, p) - f_Ttilde (t, p₀)| ∂(Pi₀ p₀ : Measure P)) ∂(K_T p₀) = 0 := by
      rw [integral_integral_swap hF_prod_int]; exact integral_eq_zero_of_ae hfib_zero
    dsimp only [G]; rw [Kernel.prodMkRight_apply]
    change ∫⁻ t, g ((p₀, fun i ↦ Ttilde i ω), t) ∂(K_T p₀) = 0
    simp_rw [hg_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_prod_int.integral_prod_left
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _),
      hdouble_zero, ENNReal.ofReal_zero]
  let Φ : Ω → P × 𝓣 × (ℕ → 𝓣) := fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))
  have hΦ : Measurable Φ := hP_rv.prodMk (hT.prodMk (Measurable.of_eval hTtilde))
  have htonelli : ∫⁻ ω, g ((P_rv ω, fun i ↦ Ttilde i ω), T ω) ∂Q =
      ∫⁻ ω, G (P_rv ω, fun i ↦ Ttilde i ω) ∂Q := by
    have hmg : Measurable (fun x : P × 𝓣 × (ℕ → 𝓣) ↦ g ((x.1, x.2.2), x.2.1)) :=
      hg_meas.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)
    have hmG : Measurable (fun x : P × 𝓣 × (ℕ → 𝓣) ↦ G (x.1, x.2.2)) :=
      hG_meas.comp (measurable_fst.prodMk measurable_snd.snd)
    have hlhs : ∫⁻ ω, g ((P_rv ω, fun i ↦ Ttilde i ω), T ω) ∂Q =
        ∫⁻ x, g ((x.1, x.2.2), x.2.1) ∂(π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) := by
      rw [← hjoint, lintegral_map hmg hΦ]
    have hrhs : ∫⁻ ω, G (P_rv ω, fun i ↦ Ttilde i ω) ∂Q =
        ∫⁻ x, G (x.1, x.2.2) ∂(π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)) := by
      rw [← hjoint, lintegral_map hmG hΦ]
    rw [hlhs, hrhs, Measure.lintegral_compProd hmg, Measure.lintegral_compProd hmG]
    refine lintegral_congr fun p₀ ↦ ?_
    have hmgp : Measurable (fun y : 𝓣 × (ℕ → 𝓣) ↦ g ((p₀, y.2), y.1)) :=
      hg_meas.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    have hmGp : Measurable (fun y : 𝓣 × (ℕ → 𝓣) ↦ G (p₀, y.2)) :=
      hG_meas.comp (measurable_const.prodMk measurable_snd)
    rw [Kernel.prod_apply, lintegral_prod_symm _ hmgp.aemeasurable,
      lintegral_prod_symm _ hmGp.aemeasurable]
    refine lintegral_congr fun ttilde ↦ ?_
    change (∫⁻ t, g ((p₀, ttilde), t) ∂(K_T p₀)) = ∫⁻ _t, G (p₀, ttilde) ∂(K_T p₀)
    rw [lintegral_const, measure_univ, mul_one]; rfl
  have hint_g_zero : ∫⁻ ω, g ((P_rv ω, fun i ↦ Ttilde i ω), T ω) ∂Q = 0 :=
    htonelli.trans (by rw [lintegral_congr_ae hG_ae_zero, lintegral_zero])
  have hg_ae_zero : ∀ᵐ ω ∂Q, g ((P_rv ω, fun i ↦ Ttilde i ω), T ω) = 0 :=
    (lintegral_eq_zero_iff (hg_meas.comp ((hP_rv.prodMk (Measurable.of_eval hTtilde)).prodMk
      hT))).mp hint_g_zero
  filter_upwards [hpost, hg_ae_zero] with ω hω hgz
  have hg_eq_ω : g ((P_rv ω, fun i ↦ Ttilde i ω), T ω) = ENNReal.ofReal
      (∫ p, |f_Ttilde (T ω, p) - f_Ttilde (T ω, P_rv ω)| ∂(Pi₀ (P_rv ω) : Measure P)) := by
    dsimp only [g, gB]
    exact liminf_bayesPosterior_abs_diff hf2_nn hf2_cont (ttilde := fun i ↦ Ttilde i ω)
      hω (P_rv ω) (T ω)
  rw [hg_eq_ω, ENNReal.ofReal_eq_zero] at hgz
  have hint_φ_zero : ∫ p, |f_Ttilde (T ω, p) - f_Ttilde (T ω, P_rv ω)|
      ∂(Pi₀ (P_rv ω) : Measure P) = 0 :=
    le_antisymm hgz (integral_nonneg fun _ ↦ abs_nonneg _)
  let φ : BoundedContinuousFunction P ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ |f_Ttilde (T ω, p) - f_Ttilde (T ω, P_rv ω)|,
      ((hf2_cont (T ω)).sub continuous_const).abs⟩
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (φ.integrable _)).mp hint_φ_zero
  filter_upwards [hae_zero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp hp)

/-- **Proposition `\ref{prop:gro_for_exch_limit}` (Limiting GRO e-variable for
exchangeability)**: on any probability space `(Ω, Q)` with compact metric parameter space `P` and
random variables `(P_rv, T, T̃^∞)` whose joint law is
`π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp)` (with `π = Q.map P_rv`), under Assumptions 1–3
(continuity and uniform bound on densities, Lipschitz likelihood ratio `w` with `Ksharp`-integrable
envelope `L`, and `Q`-a.s. weak convergence of `bayesPosteriorPM` to `Pi₀ (P_rv ω)` supported on
the `Ksharp`-fiber of `P_rv ω`), `bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B)` evaluated at
`Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)` converges `Q`-almost surely as `B → ∞` to
`(∫ p, f_T (T ω, p) ∂(Pi₀ (P_rv ω) : Measure P)) / f_Ttilde (T ω, P_rv ω)`. -/
theorem ae_tendsto_bExchGROEVal_fiber {Ω 𝓣 P : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MetricSpace P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    {Q : Measure Ω} {π : Measure P} [IsProbabilityMeasure π]
    {ν : Measure 𝓣} {f_T f_Ttilde : 𝓣 × P → ℝ}
    (hf1_nn : ∀ r, 0 ≤ f_T r) (hf2_nn : ∀ r, 0 ≤ f_Ttilde r)
    (hf1_meas : Measurable f_T) (hf2_meas : Measurable f_Ttilde)
    (hf1_cont : ∀ t, Continuous (fun p ↦ f_T (t, p)))
    (hf2_cont : ∀ t, Continuous (fun p ↦ f_Ttilde (t, p)))
    {C : ℝ} (hbdd : ∀ t p, f_T (t, p) ≤ C ∧ f_Ttilde (t, p) ≤ C)
    (hac : ∀ t p, f_Ttilde (t, p) = 0 → f_T (t, p) = 0)
    (K_T Ksharp : Kernel P 𝓣) [IsMarkovKernel K_T] [IsMarkovKernel Ksharp]
    (hK_T : ∀ p, K_T p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_T (t, p))))
    (hKsharp : ∀ p, Ksharp p = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ttilde (t, p))))
    {L : 𝓣 → ℝ} (hL_nn : ∀ t, 0 ≤ L t)
    (hL_lip : ∀ t p₁ p₂,
      |f_T (t, p₁) / f_Ttilde (t, p₁) - f_T (t, p₂) / f_Ttilde (t, p₂)| ≤ L t * dist p₁ p₂)
    (hL_int : ∀ p : P, Integrable L (Ksharp p))
    {P_rv : Ω → P} {T : Ω → 𝓣} {Ttilde : ℕ → Ω → 𝓣}
    (hP_rv : Measurable P_rv) (hT : Measurable T) (hTtilde : ∀ i, Measurable (Ttilde i))
    (hjoint : Q.map (fun ω ↦ (P_rv ω, (T ω, fun i ↦ Ttilde i ω))) =
      π ⊗ₘ (K_T ×ₖ infiniteResampleKernel Ksharp))
    {Pi₀ : P → ProbabilityMeasure P}
    (hpost : ∀ᵐ ω ∂Q, Tendsto (fun B ↦ bayesPosteriorPM f_Ttilde π B (fun i : Fin B ↦ Ttilde i ω))
      atTop (𝓝 (Pi₀ (P_rv ω))))
    (hfiber : ∀ p₀ : P, (Pi₀ p₀ : Measure P) {p : P | Ksharp p = Ksharp p₀}ᶜ = 0) :
    ∀ᵐ ω ∂Q, Tendsto (fun B ↦ bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω))) atTop
      (𝓝 ((∫ p, f_T (T ω, p) ∂(Pi₀ (P_rv ω) : Measure P)) / f_Ttilde (T ω, P_rv ω))) := by
  have hpos_Q := ae_pos_canonical_param (Q := Q) (π := π) (ν := ν) hf2_nn hf1_meas hf2_meas hac
    K_T Ksharp hK_T hKsharp hP_rv hT hTtilde hjoint
  have hπ_eq : Q.map P_rv = π := by
    rw [← Measure.fst_map_prodMk hP_rv (hT.prodMk (Measurable.of_eval hTtilde)),
      hjoint, Measure.fst_compProd]
  have hsupp_Q : ∀ᵐ ω ∂Q, P_rv ω ∈ π.support := by
    have hmem : ∀ᵐ p ∂(Q.map P_rv), p ∈ π.support := by
      rw [hπ_eq]; exact Measure.support_mem_ae
    exact (ae_map_iff hP_rv.aemeasurable Measure.isClosed_support.measurableSet).mp hmem
  have hunif_Q := ae_uniform_tendsto_wBar_on_joint hf1_nn hf2_nn hf1_meas hf2_meas hac
    K_T Ksharp hK_T hKsharp hL_nn hL_lip hL_int hP_rv hT hTtilde hjoint
  have hfib_f_Q := ae_fiber_density_eq hf2_nn hf2_meas hf2_cont hbdd K_T Ksharp
    hK_T hKsharp hP_rv hT hTtilde hjoint hpost hfiber
  have hf1_meas_p : ∀ t, Measurable (fun p ↦ f_T (t, p)) := fun t ↦
    hf1_meas.comp (measurable_const.prodMk measurable_id)
  have hf2_meas_p : ∀ t, Measurable (fun p ↦ f_Ttilde (t, p)) := fun t ↦
    hf2_meas.comp (measurable_const.prodMk measurable_id)
  have hf1_meas_t : ∀ p, Measurable (fun t ↦ f_T (t, p)) := fun p ↦
    hf1_meas.comp (measurable_id.prodMk measurable_const)
  have hf2_meas_t : ∀ p, Measurable (fun t ↦ f_Ttilde (t, p)) := fun p ↦
    hf2_meas.comp (measurable_id.prodMk measurable_const)
  filter_upwards [hpos_Q, hsupp_Q, hpost, hunif_Q, hfib_f_Q] with
    ω ⟨_, hTtilde_pos, hTtilde_seq⟩ hsupp hω_post hω_unif hω_fib_f
  have hZ_pos : ∀ B : ℕ, 0 < bayesPartition f_Ttilde π B (fun i : Fin B ↦ Ttilde i ω) :=
    fun B ↦ bayesPartition_pos_of_mem_support hf2_nn hf2_cont hsupp fun i ↦ hTtilde_seq i.val
  have heq : ∀ B : ℕ, bExchGROEVal B (bExchMargDensity f_T f_Ttilde π B)
      (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)) =
      exchLimitAB f_T f_Ttilde π B (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)) /
        ((1 / ((B : ℝ) + 1)) *
          exchLimitAB f_T f_Ttilde π B (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)) +
          exchLimitDB f_T f_Ttilde π B (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω))) :=
    fun B ↦ by
      have hsucc : (fun i : Fin B ↦ (@Fin.cons B (fun _ ↦ 𝓣) (T ω)
          (fun j : Fin B ↦ Ttilde j ω)) i.succ) = fun i : Fin B ↦ Ttilde i ω := by
        ext i; simp [Fin.cons_succ]
      refine bExchGROEVal_eq_ratio_AB_DB hf2_nn hf2_meas_p hac
        (fun σ ↦ integrable_perm_bExchProd_of_bdd hf1_nn hf2_nn hf1_meas_p hf2_meas_p hbdd B _ σ)
        ?_
      simpa only [hsucc] using hZ_pos B
  simp_rw [heq]
  obtain ⟨hAB_lim, hAB_div_lim⟩ := tendsto_exchLimitAB_of_tendsto_post hf1_cont hf2_nn
    (ttilde := fun i ↦ Ttilde i ω) hω_post (T ω)
  have hfib_K_ω : ∀ᵐ p ∂(Pi₀ (P_rv ω) : Measure P), Ksharp p = Ksharp (P_rv ω) := by
    rw [ae_iff]; exact hfiber (P_rv ω)
  have hDB_lim := tendsto_exchLimitDB_of_tendsto_post hf1_nn hf2_nn hf1_meas_t hf2_meas_t
    hf2_cont hac K_T Ksharp hK_T hKsharp hL_lip (hL_int (P_rv ω)) hω_unif hω_post
    hfib_K_ω hω_fib_f
  have hden_lim : Tendsto (fun B : ℕ ↦ (1 / ((B : ℝ) + 1)) *
      exchLimitAB f_T f_Ttilde π B (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)) +
      exchLimitDB f_T f_Ttilde π B (Fin.cons (T ω) (fun i : Fin B ↦ Ttilde i ω)))
      atTop (𝓝 (f_Ttilde (T ω, P_rv ω))) := by
    simpa only [zero_add] using hAB_div_lim.add hDB_lim
  exact hAB_lim.div hden_lim hTtilde_pos.ne'

end Step5

end Papers.arxiv_2610_11388
