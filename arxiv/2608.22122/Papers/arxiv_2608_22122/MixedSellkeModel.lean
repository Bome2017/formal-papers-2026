/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_22122.FinalSizeAndSurvival
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Population Mixed-Sellke Epidemic Model and Exact Identities

This module formalizes Section 2 (`sec:model`) of Izyumtseva, KhudaBukhsh, Gomes, and Rempala
(`arXiv:2608.22122`):

- The conditional resistance representation `sellkeThresholdOfPair` (`Exp(λ)` for `λ > 0`,
  `⊤` for `λ ≤ 0`), unconditional `mixedSellkeThresholdLaw μ`, conditional survival identity
  `ℙ(Q > a | Λ = λ) = exp(-λ a)`, marginal survival identity `ℙ(Q > a) = G(a)`, and extended
  first moment `𝔼[Q] = 𝔼[1 / Λ]` (`lintegral_id_mixedSellkeThresholdLaw`).
- The marginal survival representation `ℙ(T > t) = G(A(t)) = s(t) / s₀` connecting the
  individual infection time of Section 3.5 to the mixed-Sellke threshold law.
- The `MixedSellkeEpidemic` structure carrying `(S_N, I_N, R_N, A_N, Q_j, Y_R)` together with
  population conservation, initial convergence `(s_N(0), ι_N(0), r_N(0)) →^P (s₀, ι₀, r₀)`,
  Sellke survival, recovery time-change, and the exact identities used in Appendix A.

## Main declarations

- `Papers.«arxiv-2608.22122».sellkeThresholdOfPair` and
  `Papers.«arxiv-2608.22122».mixedSellkeThresholdLaw`: conditional and mixed Sellke threshold
  distributions on `[0, ∞]`.
- `Papers.«arxiv-2608.22122».sellkeThresholdOfPair_expMeasure_Ioi`,
  `Papers.«arxiv-2608.22122».mixedSellkeThresholdLaw_Ioi_ofReal`, and
  `Papers.«arxiv-2608.22122».lintegral_id_mixedSellkeThresholdLaw`: conditional survival,
  marginal Laplace survival, and extended expectation `𝔼[Q] = 𝔼[1 / Λ]`.
- `Papers.«arxiv-2608.22122».MixedSellkeEpidemic`: finite-population mixed-Sellke epidemic model.
- `Papers.«arxiv-2608.22122».MixedSellkeEpidemic.sProp_eq_mul_empiricalThresholdSurvival`,
  `Papers.«arxiv-2608.22122».MixedSellkeEpidemic.rProp_eq_add_recoveryMartingale`,
  `Papers.«arxiv-2608.22122».MixedSellkeEpidemic.iProp_eq_one_sub`, and
  `Papers.«arxiv-2608.22122».MixedSellkeEpidemic.pressurePerturbation`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2608_22122

section ThresholdLaw

/-- Map sending `(λ, e) ∈ ℝ × ℝ` to the Sellke resistance threshold in `[0, ∞]`, equal to `⊤`
when `λ ≤ 0` (complete resistance) and `ENNReal.ofReal (e / λ)` when `λ > 0`. -/
@[expose] noncomputable def sellkeThresholdOfPair (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 ≤ 0 then ⊤ else ENNReal.ofReal (p.2 / p.1)

/-- Definitional unfolding of `sellkeThresholdOfPair`. -/
theorem sellkeThresholdOfPair_def (p : ℝ × ℝ) :
    sellkeThresholdOfPair p = if p.1 ≤ 0 then ⊤ else ENNReal.ofReal (p.2 / p.1) :=
  rfl

/-- Measurability of `sellkeThresholdOfPair`. -/
theorem measurable_sellkeThresholdOfPair : Measurable sellkeThresholdOfPair := by
  unfold sellkeThresholdOfPair
  refine Measurable.ite (measurableSet_Iic.preimage measurable_fst) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_snd.div measurable_fst)

/-- Conditional survival law `ℙ(Q > a | Λ = λ) = exp(-λ a)` for `Q = E / λ` with
`E ~ Exp(1)`, `λ > 0`, and `a ≥ 0` (`main.tex:293`). -/
theorem sellkeThresholdOfPair_expMeasure_Ioi {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    (expMeasure 1) {e : ℝ | ENNReal.ofReal a < sellkeThresholdOfPair (lam, e)} =
      ENNReal.ofReal (Real.exp (-lam * a)) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure h1
  have hset : {e : ℝ | ENNReal.ofReal a < sellkeThresholdOfPair (lam, e)} =
      Ioi (a * lam) := by
    ext e
    simp only [mem_ofPred_eq, mem_Ioi, sellkeThresholdOfPair, not_le.mpr hlam, ite_false]
    by_cases he : 0 ≤ e
    · rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha, lt_div_iff₀ hlam]
    · push Not at he
      have hdiv_neg : e / lam < 0 := div_neg_of_neg_of_pos he hlam
      rw [ENNReal.ofReal_of_nonpos hdiv_neg.le]
      constructor
      · intro hlt
        exact absurd hlt (not_lt_of_ge zero_le)
      · intro hgt
        nlinarith
  rw [hset]
  have huniv := measure_add_measure_compl (μ := expMeasure 1) (measurableSet_Iic (a := a * lam))
  rw [measure_univ, compl_Iic] at huniv
  have hcdf : cdf (expMeasure 1) (a * lam) = 1 - Real.exp (-(a * lam)) := by
    simp [cdf_expMeasure_eq h1, mul_nonneg ha hlam.le]
  have hIic : (expMeasure 1) (Iic (a * lam)) = ENNReal.ofReal (1 - Real.exp (-(a * lam))) := by
    rw [← hcdf, cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hIic] at huniv
  have hsub := ENNReal.sub_eq_of_eq_add_rev ENNReal.ofReal_ne_top huniv.symm
  have hexp_le : Real.exp (-(a * lam)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsub1 : 0 ≤ 1 - Real.exp (-(a * lam)) := sub_nonneg.mpr hexp_le
  rw [← hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hsub1]
  ring_nf

/-- Unconditional Sellke resistance threshold distribution on `[0, ∞]` obtained by mixing
`Exp(Λ)` over `Λ ~ μ` (`Q_j | Λ_j ~ Exp(Λ_j)`). -/
@[expose] noncomputable def mixedSellkeThresholdLaw (μ : Measure ℝ) : Measure ℝ≥0∞ :=
  (μ.prod (expMeasure 1)).map sellkeThresholdOfPair

/-- Definitional unfolding of `mixedSellkeThresholdLaw`. -/
theorem mixedSellkeThresholdLaw_def (μ : Measure ℝ) :
    mixedSellkeThresholdLaw μ = (μ.prod (expMeasure 1)).map sellkeThresholdOfPair :=
  rfl

/-- `mixedSellkeThresholdLaw μ` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_mixedSellkeThresholdLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (mixedSellkeThresholdLaw μ) :=
  ⟨by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    rw [mixedSellkeThresholdLaw,
      Measure.map_apply measurable_sellkeThresholdOfPair MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- Survival function of `mixedSellkeThresholdLaw μ` on `[0, ∞)`:
`ℙ(Q > a) = G(a) = ∫ x, exp (-a * x) ∂μ` for all `a ≥ 0`. -/
theorem mixedSellkeThresholdLaw_Ioi_ofReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) :
    mixedSellkeThresholdLaw μ (Ioi (ENNReal.ofReal a)) =
      ENNReal.ofReal (susceptibilityLaplace μ a) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [mixedSellkeThresholdLaw, Measure.map_apply measurable_sellkeThresholdOfPair measurableSet_Ioi]
  have hprod : (μ.prod (expMeasure 1)) (sellkeThresholdOfPair ⁻¹' Ioi (ENNReal.ofReal a)) =
      ∫⁻ lam : ℝ, (expMeasure 1) {e : ℝ |
        ENNReal.ofReal a < sellkeThresholdOfPair (lam, e)} ∂μ := by
    rw [Measure.prod_apply (measurable_sellkeThresholdOfPair measurableSet_Ioi)]
    rfl
  rw [hprod]
  have hsec : ∀ᵐ lam ∂μ,
      (expMeasure 1) {e : ℝ | ENNReal.ofReal a < sellkeThresholdOfPair (lam, e)} =
        ENNReal.ofReal (Real.exp (-a * lam)) := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with lam hlam
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hset : {e : ℝ | ENNReal.ofReal a < sellkeThresholdOfPair (0, e)} = univ := by
        ext e
        simp [sellkeThresholdOfPair]
      rw [hset, measure_univ]
      simp
    · rw [sellkeThresholdOfPair_expMeasure_Ioi hlam_pos ha]
      ring_nf
  rw [lintegral_congr_ae hsec, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_mul hμ ha) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    susceptibilityLaplace_def]

/-- Section 3.4 Remark (`main.tex:737`): Extended-real expectation identity
`𝔼[Q] = 𝔼[1 / Λ] = ∫⁻ x, (ENNReal.ofReal x)⁻¹ ∂μ`. -/
theorem lintegral_id_mixedSellkeThresholdLaw {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) :
    ∫⁻ q : ℝ≥0∞, q ∂(mixedSellkeThresholdLaw μ) = ∫⁻ lam : ℝ, (ENNReal.ofReal lam)⁻¹ ∂μ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [mixedSellkeThresholdLaw,
    lintegral_map (f := fun q : ℝ≥0∞ ↦ q) measurable_id measurable_sellkeThresholdOfPair]
  rw [lintegral_prod _ measurable_sellkeThresholdOfPair.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with lam hlam
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [sellkeThresholdOfPair]
  · have hcongr : (fun e : ℝ ↦ sellkeThresholdOfPair (lam, e)) = fun e : ℝ ↦
        ENNReal.ofReal (e / lam) := by
      ext e
      simp [sellkeThresholdOfPair, not_le.mpr hlam_pos]
    rw [hcongr]
    have hint : Integrable (fun e : ℝ ↦ e / lam) (expMeasure 1) :=
      ((memLp_id_expMeasure zero_lt_one).integrable one_le_two).div_const lam
    have hnn : ∀ᵐ e ∂(expMeasure 1), 0 ≤ e / lam := by
      filter_upwards [ae_pos_expMeasure 1] with e he
      exact div_nonneg he.le hlam_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
      integral_id_expMeasure zero_lt_one, inv_one, one_div, ENNReal.ofReal_inv_of_pos hlam_pos]

/-- Section 3.5 (`main.tex:860-862`): Marginal individual survival probability under
`Q ~ mixedSellkeThresholdLaw μ`: `ℙ(T > t) = G(A(t)) = s(t) / s₀` for `t ≥ 0`. -/
theorem marginalSurvival_eq_susceptibilityLaplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Ω → ℝ≥0∞}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    (hQ : HasLaw Q (mixedSellkeThresholdLaw μ) P)
    {τ γ s₀ r₀ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hs₀ : 0 < s₀) (hι₀ : 0 < 1 - s₀ - r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω} =
      ENNReal.ofReal (susceptibilityLaplace μ (detPressure μ τ γ s₀ r₀ t)) := by
  have hinit : s₀ + r₀ ≤ 1 := by linarith
  have hset : {ω | ENNReal.ofReal t < conditionalInfectionTime μ τ γ s₀ r₀ Q ω} =
      {ω | ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t) < Q ω} := by
    ext ω
    exact ofReal_lt_conditionalInfectionTime_iff hμ hm1 hτ hγ hs₀ hι₀ Q ω ht
  rw [hset]
  have hmap : P {ω | ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t) < Q ω} =
      (mixedSellkeThresholdLaw μ) (Ioi (ENNReal.ofReal (detPressure μ τ γ s₀ r₀ t))) := by
    rw [← hQ.map_eq, Measure.map_apply_of_aemeasurable hQ.aemeasurable measurableSet_Ioi]
    rfl
  rw [hmap]
  exact mixedSellkeThresholdLaw_Ioi_ofReal hμ
    (detPressure_nonneg hμ hm1 hτ.le hγ hs₀.le hinit ht)

end ThresholdLaw

section EmpiricalAndEpidemic

/-- Empirical resistance survival function `G_N(a) = (1 / S₀) ∑_{j < S₀} 𝟙_{Q_j > a}`
from Appendix A (`app:general-proof`), equal to `0` when `S₀ = 0`. -/
@[expose] noncomputable def empiricalThresholdSurvival (S0 : ℕ) (Q : ℕ → ℝ≥0∞) (a : ℝ) : ℝ :=
  (1 / (S0 : ℝ)) *
    ((Finset.filter (fun j : ℕ ↦ ENNReal.ofReal a < Q j) (Finset.range S0)).card : ℝ)

/-- Definitional unfolding of `empiricalThresholdSurvival`. -/
theorem empiricalThresholdSurvival_def (S0 : ℕ) (Q : ℕ → ℝ≥0∞) (a : ℝ) :
    empiricalThresholdSurvival S0 Q a =
      (1 / (S0 : ℝ)) *
        ((Finset.filter (fun j : ℕ ↦ ENNReal.ofReal a < Q j) (Finset.range S0)).card : ℝ) :=
  rfl

/-- Nonnegativity of `empiricalThresholdSurvival`. -/
theorem empiricalThresholdSurvival_nonneg (S0 : ℕ) (Q : ℕ → ℝ≥0∞) (a : ℝ) :
    0 ≤ empiricalThresholdSurvival S0 Q a := by
  unfold empiricalThresholdSurvival
  positivity

/-- Upper bound `empiricalThresholdSurvival S0 Q a ≤ 1`. -/
theorem empiricalThresholdSurvival_le_one (S0 : ℕ) (Q : ℕ → ℝ≥0∞) (a : ℝ) :
    empiricalThresholdSurvival S0 Q a ≤ 1 := by
  unfold empiricalThresholdSurvival
  by_cases hS : S0 = 0
  · subst hS
    simp
  · have hpos : (0 : ℝ) < S0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hcard : ((Finset.filter (fun j : ℕ ↦ ENNReal.ofReal a < Q j)
        (Finset.range S0)).card : ℝ) ≤ S0 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range S0)
    rw [one_div, inv_mul_eq_div, div_le_one hpos]
    exact hcard

/-- Antitonicity of `empiricalThresholdSurvival` in cumulative pressure `a`. -/
theorem empiricalThresholdSurvival_antitone (S0 : ℕ) (Q : ℕ → ℝ≥0∞) :
    Antitone (empiricalThresholdSurvival S0 Q) := by
  intro a b hab
  unfold empiricalThresholdSurvival
  gcongr with j _ hj

/-- Compensated recovery Poisson process
`M_N(t) = (1 / N) [Y_R(N γ ∫₀ᵗ ι_N(u) du) - N γ ∫₀ᵗ ι_N(u) du]` from Appendix A. -/
@[expose] noncomputable def recoveryMartingale {Ω : Type*} (YR : ℝ → Ω → ℝ) (γ : ℝ) (N : ℕ)
    (ιN : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  let clock : ℝ := (N : ℝ) * γ * ∫ u in (0 : ℝ)..t, ιN u
  (1 / (N : ℝ)) * (YR clock ω - clock)

/-- Definitional unfolding of `recoveryMartingale`. -/
theorem recoveryMartingale_def {Ω : Type*} (YR : ℝ → Ω → ℝ) (γ : ℝ) (N : ℕ)
    (ιN : ℝ → ℝ) (t : ℝ) (ω : Ω) :
    recoveryMartingale YR γ N ιN t ω =
      (1 / (N : ℝ)) * (YR ((N : ℝ) * γ * ∫ u in (0 : ℝ)..t, ιN u) ω -
        (N : ℝ) * γ * ∫ u in (0 : ℝ)..t, ιN u) :=
  rfl

/-- Structure encoding the finite-population mixed-Sellke stochastic epidemic sequence of
Section 2 (`sec:model`) on a probability space `(Ω, P)` with susceptibility mark law `μ`,
transmission rate `τ > 0`, recovery rate `γ > 0`, and initial proportions `(s₀, ι₀, r₀)`. -/
structure MixedSellkeEpidemic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure ℝ) (τ γ s₀ ι₀ r₀ : ℝ) where
  /-- Susceptible count `S_N(t)`. -/
  S : ℕ → ℝ → Ω → ℕ
  /-- Infected count `I_N(t)`. -/
  I : ℕ → ℝ → Ω → ℕ
  /-- Removed count `R_N(t)`. -/
  R : ℕ → ℝ → Ω → ℕ
  /-- Cumulative infection pressure `A_N(t) = τ ∫₀ᵗ ι_N(u) du`. -/
  A : ℕ → ℝ → Ω → ℝ
  /-- Individual Sellke resistance thresholds `Q_j ∈ [0, ∞]`. -/
  Q : ℕ → Ω → ℝ≥0∞
  /-- Unit-rate Poisson recovery clock `Y_R`. -/
  YR : ℝ → Ω → ℝ
  /-- Population conservation `S_N(t) + I_N(t) + R_N(t) = N`. -/
  sum_eq : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω, S N t ω + I N t ω + R N t ω = N
  /-- Nonnegativity of cumulative pressure `A_N(t) ≥ 0`. -/
  A_nonneg : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω, 0 ≤ A N t ω
  /-- Interval integrability of the infected proportion `ι_N`. -/
  integrable_I : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω,
    IntervalIntegrable (fun u ↦ (I N u ω : ℝ) / N) volume 0 t
  /-- Cumulative infection pressure definition `A_N(t) = τ ∫₀ᵗ ι_N(u) du`. -/
  A_eq_integral : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω,
    A N t ω = τ * ∫ u in (0 : ℝ)..t, (I N u ω : ℝ) / N
  /-- Sellke threshold survival rule: `S_N(t) = #{j < S_N(0) | Q_j > A_N(t)}`. -/
  sellke_survival : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω,
    S N t ω = (Finset.filter (fun j : ℕ ↦ ENNReal.ofReal (A N t ω) < Q j ω)
      (Finset.range (S N 0 ω))).card
  /-- Random time-change recovery representation `R_N(t) = R_N(0) + Y_R(N γ ∫₀ᵗ ι_N(u) du)`. -/
  recovery_time_change : ∀ N ≥ 1, ∀ t ≥ 0, ∀ ω,
    (R N t ω : ℝ) = (R N 0 ω : ℝ) +
      YR ((N : ℝ) * γ * ∫ u in (0 : ℝ)..t, (I N u ω : ℝ) / N) ω
  /-- Independence of the resistance thresholds `(Q_j)_{j ≥ 0}` from `S_N(0)`. -/
  indep_Q_S0 : ∀ N ≥ 1, IndepFun (fun ω (j : ℕ) ↦ Q j ω) (fun ω ↦ S N 0 ω) P
  /-- Mutual independence of the resistance thresholds `(Q_j)_{j ≥ 0}`. -/
  iIndep_Q : iIndepFun Q P
  /-- Measurability of each threshold `Q_j`. -/
  measurable_Q : ∀ j : ℕ, Measurable (Q j)
  /-- Measurability of `S_N(0)`. -/
  measurable_S0 : ∀ N : ℕ, Measurable (S N 0)
  /-- Common unconditional threshold law `Q_j ~ mixedSellkeThresholdLaw μ`. -/
  law_Q : ∀ j : ℕ, HasLaw (Q j) (mixedSellkeThresholdLaw μ) P
  /-- One-dimensional Poisson marginals `Y_R(x) ~ Poisson(x)` for `x ≥ 0`. -/
  law_YR : ∀ x ≥ 0, HasLaw (YR x) ((poissonMeasure x.toNNReal).map (Nat.cast : ℕ → ℝ)) P
  /-- Pathwise monotonicity of the unit-rate Poisson clock `Y_R` on `[0, ∞)`. -/
  mono_YR : ∀ ω, MonotoneOn (YR · ω) (Ici 0)
  /-- Convergence in probability `s_N(0) →^P s₀`. -/
  tendsto_s0 : TendstoInMeasure P (fun N ω ↦ (S N 0 ω : ℝ) / N) atTop (fun _ ↦ s₀)
  /-- Convergence in probability `ι_N(0) →^P ι₀`. -/
  tendsto_i0 : TendstoInMeasure P (fun N ω ↦ (I N 0 ω : ℝ) / N) atTop (fun _ ↦ ι₀)
  /-- Convergence in probability `r_N(0) →^P r₀`. -/
  tendsto_r0 : TendstoInMeasure P (fun N ω ↦ (R N 0 ω : ℝ) / N) atTop (fun _ ↦ r₀)

namespace MixedSellkeEpidemic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {μ : Measure ℝ} {τ γ s₀ ι₀ r₀ : ℝ}

/-- Susceptible proportion `s_N(t) = S_N(t) / N`. -/
@[expose] noncomputable def sProp (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (E.S N t ω : ℝ) / N

/-- Definitional unfolding of `sProp`. -/
theorem sProp_def (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    E.sProp N t ω = (E.S N t ω : ℝ) / N :=
  rfl

/-- Infected proportion `ι_N(t) = I_N(t) / N`. -/
@[expose] noncomputable def iProp (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (E.I N t ω : ℝ) / N

/-- Definitional unfolding of `iProp`. -/
theorem iProp_def (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    E.iProp N t ω = (E.I N t ω : ℝ) / N :=
  rfl

/-- Removed proportion `r_N(t) = R_N(t) / N`. -/
@[expose] noncomputable def rProp (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (E.R N t ω : ℝ) / N

/-- Definitional unfolding of `rProp`. -/
theorem rProp_def (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    E.rProp N t ω = (E.R N t ω : ℝ) / N :=
  rfl

/-- Nonnegativity of `sProp`. -/
theorem sProp_nonneg (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ E.sProp N t ω := by
  unfold sProp
  positivity

/-- Nonnegativity of `iProp`. -/
theorem iProp_nonneg (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ E.iProp N t ω := by
  unfold iProp
  positivity

/-- Nonnegativity of `rProp`. -/
theorem rProp_nonneg (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) (N : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ E.rProp N t ω := by
  unfold rProp
  positivity

/-- Upper bound `s_N(t) ≤ 1`. -/
theorem sProp_le_one (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.sProp N t ω ≤ 1 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := E.sum_eq N hN t ht ω
  have hle_nat : E.S N t ω ≤ N := by omega
  have hle : (E.S N t ω : ℝ) ≤ N := Nat.cast_le.mpr hle_nat
  unfold sProp
  rwa [div_le_one hpos]

/-- Upper bound `ι_N(t) ≤ 1`. -/
theorem iProp_le_one (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.iProp N t ω ≤ 1 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := E.sum_eq N hN t ht ω
  have hle_nat : E.I N t ω ≤ N := by omega
  have hle : (E.I N t ω : ℝ) ≤ N := Nat.cast_le.mpr hle_nat
  unfold iProp
  rwa [div_le_one hpos]

/-- Exact conservation identity `ι_N(t) = 1 - s_N(t) - r_N(t)`. -/
theorem iProp_eq_one_sub (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.iProp N t ω = 1 - E.sProp N t ω - E.rProp N t ω := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (E.S N t ω : ℝ) + (E.I N t ω : ℝ) + (E.R N t ω : ℝ) = N := by
    exact_mod_cast E.sum_eq N hN t ht ω
  unfold sProp iProp rProp
  field_simp [hpos.ne']
  linarith

/-- Conservation of the limiting initial proportions `s₀ + ι₀ + r₀ = 1` implied by
`(s_N(0), ι_N(0), r_N(0)) →^P (s₀, ι₀, r₀)`. -/
theorem init_sum_eq_one (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    [IsProbabilityMeasure P] :
    s₀ + ι₀ + r₀ = 1 := by
  by_contra hne
  let ε : ℝ := |s₀ + ι₀ + r₀ - 1| / 3
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hs := (ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp E.tendsto_s0) ε hε)) (ENNReal.ofReal (1 / 4)) (by norm_num)
  have hi := (ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp E.tendsto_i0) ε hε)) (ENNReal.ofReal (1 / 4)) (by norm_num)
  have hr := (ENNReal.tendsto_atTop_zero.mp
    ((tendstoInMeasure_iff_norm.mp E.tendsto_r0) ε hε)) (ENNReal.ofReal (1 / 4)) (by norm_num)
  obtain ⟨Ns, hNs⟩ := hs
  obtain ⟨Ni, hNi⟩ := hi
  obtain ⟨Nr, hNr⟩ := hr
  let N : ℕ := max 1 (max Ns (max Ni Nr))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hs_le : P {ω | ε ≤ ‖(E.S N 0 ω : ℝ) / N - s₀‖} ≤ ENNReal.ofReal (1 / 4) :=
    hNs N (le_trans (le_max_left _ _) (le_max_right 1 _))
  have hi_le : P {ω | ε ≤ ‖(E.I N 0 ω : ℝ) / N - ι₀‖} ≤ ENNReal.ofReal (1 / 4) :=
    hNi N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 1 _))
  have hr_le : P {ω | ε ≤ ‖(E.R N 0 ω : ℝ) / N - r₀‖} ≤ ENNReal.ofReal (1 / 4) :=
    hNr N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right 1 _))
  let bad := {ω | ε ≤ ‖(E.S N 0 ω : ℝ) / N - s₀‖} ∪
    {ω | ε ≤ ‖(E.I N 0 ω : ℝ) / N - ι₀‖} ∪ {ω | ε ≤ ‖(E.R N 0 ω : ℝ) / N - r₀‖}
  have hbad_lt : P bad < 1 := by
    have hle : P bad ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hs_le hi_le) hr_le)
    have hsum3 : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) =
        ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hsum3] at hle
    exact lt_of_le_of_lt hle (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
  have hne_good : (badᶜ : Set Ω).Nonempty := by
    by_contra! hempty
    have hbad_univ : bad = univ := by
      rw [← compl_empty, ← hempty, compl_compl]
    rw [hbad_univ, measure_univ] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ω, hω⟩ := hne_good
  simp only [bad, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le,
    Real.norm_eq_abs] at hω
  have hsum : (E.S N 0 ω : ℝ) / N + (E.I N 0 ω : ℝ) / N + (E.R N 0 ω : ℝ) / N = 1 := by
    have hi_eq := E.iProp_eq_one_sub hN1 le_rfl ω
    simp only [sProp, iProp, rProp] at hi_eq
    linarith
  have hdiff : |(E.S N 0 ω : ℝ) / N + (E.I N 0 ω : ℝ) / N + (E.R N 0 ω : ℝ) / N -
      (s₀ + ι₀ + r₀)| < 3 * ε := by
    have hid : (E.S N 0 ω : ℝ) / N + (E.I N 0 ω : ℝ) / N + (E.R N 0 ω : ℝ) / N -
        (s₀ + ι₀ + r₀) =
        ((E.S N 0 ω : ℝ) / N - s₀) + ((E.I N 0 ω : ℝ) / N - ι₀) +
          ((E.R N 0 ω : ℝ) / N - r₀) := by ring
    rw [hid]
    have htri :=
      (abs_add_le (((E.S N 0 ω : ℝ) / N - s₀) + ((E.I N 0 ω : ℝ) / N - ι₀))
        ((E.R N 0 ω : ℝ) / N - r₀)).trans
        (add_le_add (abs_add_le ((E.S N 0 ω : ℝ) / N - s₀) ((E.I N 0 ω : ℝ) / N - ι₀)) le_rfl)
    linarith [hω.1.1, hω.1.2, hω.2]
  rw [hsum, abs_sub_comm] at hdiff
  have h3ε : 3 * ε = |s₀ + ι₀ + r₀ - 1| := by
    dsimp only [ε]
    ring
  linarith

/-- Exact Sellke identity `s_N(t) = s_N(0) G_N(A_N(t))` (Appendix A, line 1443). -/
theorem sProp_eq_mul_empiricalThresholdSurvival
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.sProp N t ω =
      E.sProp N 0 ω * empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N t ω) := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold sProp empiricalThresholdSurvival
  rw [E.sellke_survival N hN t ht ω]
  by_cases hS0 : E.S N 0 ω = 0
  · simp [hS0]
  · have hS0_pos : (0 : ℝ) < E.S N 0 ω := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    field_simp [hpos.ne', hS0_pos.ne']

/-- Exact recovery martingale identity `r_N(t) = r_N(0) + (γ / τ) A_N(t) + M_N(t)`
(Appendix A, line 1487). -/
theorem rProp_eq_add_recoveryMartingale
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    {N : ℕ} (hN : 1 ≤ N) (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    E.rProp N t ω =
      E.rProp N 0 ω + (γ / τ) * E.A N t ω +
        recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold rProp iProp recoveryMartingale
  dsimp only
  rw [E.recovery_time_change N hN t ht ω, E.A_eq_integral N hN t ht ω]
  field_simp [hpos.ne', hτ.ne']
  ring

/-- Perturbed integral equation residual `η_N(t)` from Appendix A (line 1508). -/
@[expose] noncomputable def pressurePerturbation (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  τ * ∫ u in (0 : ℝ)..t,
    ((r₀ - E.rProp N 0 ω) +
      (s₀ * susceptibilityLaplace μ (E.A N u ω) -
        E.sProp N 0 ω * empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
      recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω)

/-- Definitional unfolding of `pressurePerturbation`. -/
theorem pressurePerturbation_def (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (N : ℕ) (t : ℝ) (ω : Ω) :
    E.pressurePerturbation N t ω =
      τ * ∫ u in (0 : ℝ)..t,
        ((r₀ - E.rProp N 0 ω) +
          (s₀ * susceptibilityLaplace μ (E.A N u ω) -
            E.sProp N 0 ω *
              empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) (E.A N u ω)) -
          recoveryMartingale E.YR γ N (fun v ↦ E.iProp N v ω) u ω) :=
  rfl

/-- Divergence `S_N(0) →^P ∞` as `N → ∞` whenever `s₀ > 0` (Appendix A, line 1433). -/
theorem tendsto_measure_initial_susceptible_lt (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀)
    (hs₀ : 0 < s₀) (M : ℕ) :
    Tendsto (fun N ↦ P {ω | E.S N 0 ω < M}) atTop (𝓝 0) := by
  have hconv := (tendstoInMeasure_iff_norm.mp E.tendsto_s0) (s₀ / 2) (half_pos hs₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (⌊2 * (M : ℝ) / s₀⌋₊ + 1)] with N hN
  refine measure_mono fun ω hlt ↦ ?_
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hlt ⊢
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_gt : 2 * (M : ℝ) / s₀ < N := by
    have h1 := Nat.lt_floor_add_one (2 * (M : ℝ) / s₀)
    have h2 : (⌊2 * (M : ℝ) / s₀⌋₊ + 1 : ℝ) < N := by exact_mod_cast hN
    linarith
  have hS_lt : (E.S N 0 ω : ℝ) < M := Nat.cast_lt.mpr hlt
  have hdiv_lt : (E.S N 0 ω : ℝ) / N < s₀ / 2 := by
    rw [div_lt_div_iff₀ hN_pos zero_lt_two]
    have hprod : 2 * (M : ℝ) < (N : ℝ) * s₀ := (div_lt_iff₀ hs₀).mp hN_gt
    nlinarith
  have habs := neg_le_abs ((E.S N 0 ω : ℝ) / N - s₀)
  linarith

end MixedSellkeEpidemic

end EmpiricalAndEpidemic

end Papers.arxiv_2608_22122
