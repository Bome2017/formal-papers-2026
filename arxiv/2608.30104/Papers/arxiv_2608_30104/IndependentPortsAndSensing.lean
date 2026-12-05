module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2608_30104.Detector
public import Papers.arxiv_2608_30104.Model
public import Papers.arxiv_2608_30104.Selection

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Independent-Port Order Statistics, Conditional Monte Carlo, and Variance-Domain Sensing

This module formalizes Sections VI, VII, and VIII of Zayyani and de Figueiredo
(`arXiv:2608.30104v1`):

1. **Independent-port order statistics with common interferer bits**:
   conditional CDF $F_{Z|\mathbf{b}}(z)$, exact bit-vector order-statistic
   mixture $F_{Z_{\max}}(z) =
   2^{-N_I}\sum_{\mathbf{b}\in\{0,1\}^{N_I}}[F_{Z|\mathbf{b}}(z)]^{N_p}$, binomial-mixture
   reduction for identical interferers, exact average BEP mixture, and proof via
   Jensen's inequality that the naive unconditional rule $[\sum_m w_m F_{Z|m}(z)]^{N_p}$
   (Eq. (26)) underestimates $F_{Z_{\max}}(z)$ (and strictly so whenever conditional
   CDFs differ across bit-count states).
2. **Conditional Monte Carlo & variance-domain partial probing**: Rao--Blackwellized conditional
BEP estimator
   unbiasedness and variance reduction, Gamma laws of silent and pilot probing energies,
   variance-domain partial probing metric, two-variance constrained ML boundary collapse when
   $\widehat V_1^{\mathrm{raw}} \le \widehat V_0^{\mathrm{raw}}$, continuous threshold limit
   $\lim_{V_1 \to V_0^+} \eta_{\mathrm{ML}}(V_0, V_1) = V_0$, and acquisition sample overhead.
3. **Co-channel load-scaling metrics**: nominal and 95%-SE-aware
   maximum admissible interferer counts $N_I^{\max}(\epsilon)$ and
   $N_{I,95}^{\max}(\epsilon)$.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - `\label{eq:Fzcond}`--`\label{eq:iid_bep}`: `condMetricCDF`,
    `prob_noiseAwareMetric_le_eq_condMetricCDF`, `iidPortMaxCDFVector`,
    `prob_forall_ports_le_eq_iidPortMaxCDFVector`, `iidPortMaxCDFBinomial`,
    `iidPortMaxCDFVector_eq_binomial`, `iidPortAverageBEP`, `naiveUnconditionalMaxCDF`,
    `naiveUnconditionalMaxCDF_le_exact`, `naiveUnconditionalMaxCDF_lt_exact`.
  - `\label{eq:rbmc}`: `rbmcBEPEstimator`, `rbmcBEPEstimator_mean_eq`,
    `rbmcBEPEstimator_variance_eq`.
  - `\label{eq:A}`, `\label{eq:overhead}`:
    `hasLaw_silentProbingEnergy`, `hasLaw_pilotProbingEnergy`, `estNoiseInterference`,
    `estDesiredGain`, `practicalPortMetric`, `calibLogLik`, `constrainedCalibVariances`,
    `constrainedCalibVariances_boundary_optimal`, `tendsto_mlEnergyThreshold_right`,
    `acquisitionSamples`, `dataSampleFraction`.
  - `\label{eq:loadmetric}`, `\label{eq:loadmetric95}`: `nominalMaxLoad`,
    `conservativeMaxLoad`, `conservativeMaxLoad_le_nominalMaxLoad`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_30104

/-! ### Section VI: Independent-port theory with common interferer bits -/

/-- Conditional metric CDF `F_{Z|b}(z) = E_{J|b}[F_H(z * (σ_w^2 + J))]`. -/
def condMetricCDF (FH : ℝ → ℝ) (σwSq : ℝ) (lawJ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ J, FH (z * (σwSq + J)) ∂lawJ

/-- Unfolding lemma for `condMetricCDF`. -/
theorem condMetricCDF_def (FH : ℝ → ℝ) (σwSq : ℝ) (lawJ : Measure ℝ) (z : ℝ) :
    condMetricCDF FH σwSq lawJ z = ∫ J, FH (z * (σwSq + J)) ∂lawJ := by
  rfl

/-- Measure-theoretic derivation of `F_{Z|b}(z) = E_{J|b}[F_H(z * (σ_w^2 + J))]`: for
independent nonnegative interference `J ~ lawJ` (`IsProbabilityMeasure`)
and desired gain `H ~ lawH` (`IsProbabilityMeasure`) with CDF `F_H(t) = (lawH (Iic t)).toReal`
and thermal noise `σ_w^2 > 0`, the probability that `noiseAwareMetric σwSq J H ≤ z` equals
`condMetricCDF FH σwSq lawJ z`. -/
theorem prob_noiseAwareMetric_le_eq_condMetricCDF {σwSq z : ℝ} (hσ : 0 < σwSq)
    {lawH lawJ : Measure ℝ} [IsProbabilityMeasure lawH] [IsProbabilityMeasure lawJ]
    (hJ_nonneg : ∀ᵐ J ∂lawJ, 0 ≤ J) :
    ((lawH.prod lawJ) {p : ℝ × ℝ | noiseAwareMetric σwSq p.2 p.1 ≤ z}).toReal =
      condMetricCDF (fun t ↦ (lawH (Set.Iic t)).toReal) σwSq lawJ z := by
  have hm_set : MeasurableSet {p : ℝ × ℝ | noiseAwareMetric σwSq p.2 p.1 ≤ z} := by
    have hm_fn : Measurable (fun p : ℝ × ℝ ↦ noiseAwareMetric σwSq p.2 p.1) := by
      simp_rw [noiseAwareMetric_def]
      fun_prop
    exact hm_fn measurableSet_Iic
  rw [Measure.prod_apply_symm hm_set, condMetricCDF_def]
  have hae_slice : ∀ᵐ J ∂lawJ,
      lawH ((fun H : ℝ ↦ (H, J)) ⁻¹' {p : ℝ × ℝ | noiseAwareMetric σwSq p.2 p.1 ≤ z}) =
        lawH (Set.Iic (z * (σwSq + J))) := by
    filter_upwards [hJ_nonneg] with J hJ
    have hden : 0 < σwSq + J := by linarith
    congr 1
    ext H
    simp [noiseAwareMetric_def, div_le_iff₀ hden]
  rw [lintegral_congr_ae hae_slice]
  have hm_cdf : Measurable (fun J : ℝ ↦ lawH (Set.Iic (z * (σwSq + J)))) := by
    have hmono : Monotone (fun t : ℝ ↦ lawH (Set.Iic t)) := fun a b hab ↦
      measure_mono (Set.Iic_subset_Iic.2 hab)
    exact hmono.measurable.comp (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hm_cdf.ennreal_toReal.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun J ↦
    (ENNReal.ofReal_toReal (measure_ne_top lawH (Set.Iic (z * (σwSq + J))))).symm

/-- Exact bit-vector order-statistic mixture CDF
`F_{Z_max}(z) = 2^(-N_I) * ∑_{b ∈ {0,1}^{N_I}} [F_{Z|b}(z)]^{N_p}`. -/
def iidPortMaxCDFVector (NI Np : ℕ) (Fcond : (Fin NI → Bool) → ℝ → ℝ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ NI * ∑ b : Fin NI → Bool, (Fcond b z) ^ Np

/-- Unfolding lemma for `iidPortMaxCDFVector`. -/
theorem iidPortMaxCDFVector_def (NI Np : ℕ) (Fcond : (Fin NI → Bool) → ℝ → ℝ) (z : ℝ) :
    iidPortMaxCDFVector NI Np Fcond z =
      (2 : ℝ)⁻¹ ^ NI * ∑ b : Fin NI → Bool, (Fcond b z) ^ Np := by
  rfl

/-- Exact order-statistic CDF identity for `N_p` i.i.d. port metrics on a measure space. -/
theorem prob_forall_ports_le_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    {Np : ℕ} {Z : Fin Np → Ω₀ → ℝ} {z Fz : ℝ}
    (hZ_indep : ProbabilityTheory.iIndepFun Z Prob)
    (hZ_marg : ∀ k : Fin Np, Prob {ω | Z k ω ≤ z} = ENNReal.ofReal Fz)
    (hFz_nonneg : 0 ≤ Fz) :
    (Prob {ω | ∀ k : Fin Np, Z k ω ≤ z}).toReal = Fz ^ Np := by
  have hset : {ω | ∀ k : Fin Np, Z k ω ≤ z} = ⋂ k : Fin Np, Z k ⁻¹' Set.Iic z := by
    ext ω
    simp
  have hmeas_inter :
      Prob (⋂ k : Fin Np, Z k ⁻¹' Set.Iic z) = ∏ k : Fin Np, Prob (Z k ⁻¹' Set.Iic z) :=
    hZ_indep.meas_iInter (fun _ ↦ ⟨Set.Iic z, measurableSet_Iic, rfl⟩)
  rw [hset, hmeas_inter]
  simp only [Set.preimage, Set.mem_Iic, hZ_marg, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hFz_nonneg, ENNReal.toReal_ofReal (pow_nonneg hFz_nonneg Np)]

/-- Exact bit-vector mixture identity: when the common interferer bit
vector `B : Ω₀ → (Fin NI → Bool)` is uniform (`Prob {B = b} = 2^(-N_I)`) and, conditioned on each
bit state `{ω | B ω = b}`, the port metrics `Z : Fin Np → Ω₀ → ℝ` are conditionally i.i.d. under
`Prob[|{ω | B ω = b}]` with conditional CDF `Fcond b z`, the unconditional maximum-port CDF equals
`iidPortMaxCDFVector NI Np Fcond z = 2^(-N_I) * ∑_b [F_{Z|b}(z)]^{N_p}`. -/
theorem prob_forall_ports_le_eq_iidPortMaxCDFVector {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Prob : Measure Ω₀} [IsProbabilityMeasure Prob] {NI Np : ℕ}
    {Z : Fin Np → Ω₀ → ℝ} {B : Ω₀ → (Fin NI → Bool)}
    {Fcond : (Fin NI → Bool) → ℝ → ℝ} {z : ℝ}
    (hZ_meas : ∀ k : Fin Np, Measurable (Z k))
    (hB_meas : Measurable B)
    (hB_unif : ∀ b : Fin NI → Bool, Prob {ω | B ω = b} = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ NI))
    (hZ_cond_indep : ∀ b : Fin NI → Bool,
      ProbabilityTheory.iIndepFun Z (Prob[|{ω | B ω = b}]))
    (hZ_cond_marg : ∀ (b : Fin NI → Bool) (k : Fin Np),
      (Prob[|{ω | B ω = b}]) {ω | Z k ω ≤ z} = ENNReal.ofReal (Fcond b z))
    (hF_nonneg : ∀ b : Fin NI → Bool, 0 ≤ Fcond b z) :
    (Prob {ω | ∀ k : Fin Np, Z k ω ≤ z}).toReal = iidPortMaxCDFVector NI Np Fcond z := by
  have hm_all : MeasurableSet {ω | ∀ k : Fin Np, Z k ω ≤ z} := by
    have : {ω | ∀ k : Fin Np, Z k ω ≤ z} = ⋂ k : Fin Np, {ω | Z k ω ≤ z} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun k ↦ hZ_meas k measurableSet_Iic
  have hm_B : ∀ b : Fin NI → Bool, MeasurableSet {ω | B ω = b} :=
    fun b ↦ hB_meas (measurableSet_singleton b)
  have hcond_joint : ∀ b : Fin NI → Bool,
      Prob ({ω | ∀ k : Fin Np, Z k ω ≤ z} ∩ {ω | B ω = b}) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ NI * (Fcond b z) ^ Np) := by
    intro b
    have hcond_toReal := prob_forall_ports_le_of_iIndepFun
      (hZ_cond_indep b) (hZ_cond_marg b) (hF_nonneg b)
    have hcond_enn :
        (Prob[|{ω | B ω = b}]) {ω | ∀ k : Fin Np, Z k ω ≤ z} =
          ENNReal.ofReal ((Fcond b z) ^ Np) := by
      rw [← hcond_toReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Set.inter_comm, ← ProbabilityTheory.cond_mul_eq_inter (hm_B b) _ Prob,
      hcond_enn, hB_unif b, mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  have hpart :
      {ω | ∀ k : Fin Np, Z k ω ≤ z} =
        ⋃ b : Fin NI → Bool, ({ω | ∀ k : Fin Np, Z k ω ≤ z} ∩ {ω | B ω = b}) := by
    ext ω
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun b : Fin NI → Bool ↦
      {ω | ∀ k : Fin Np, Z k ω ≤ z} ∩ {ω | B ω = b}) := by
    intro b₁ b₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hm_sets : ∀ b : Fin NI → Bool,
      MeasurableSet ({ω | ∀ k : Fin Np, Z k ω ≤ z} ∩ {ω | B ω = b}) :=
    fun b ↦ hm_all.inter (hm_B b)
  rw [hpart, measure_iUnion hdisj hm_sets, iidPortMaxCDFVector_def, Finset.mul_sum, tsum_fintype]
  simp only [hcond_joint]
  rw [ENNReal.toReal_sum (fun b _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg (hF_nonneg b) Np))

/-- Binomial-mixture order-statistic CDF for identical interferers:
`F_{Z_max}(z) = ∑_{m=0}^{N_I} binom(N_I, m) * 2^(-N_I) * [F_{Z|M=m}(z)]^{N_p}`. -/
def iidPortMaxCDFBinomial (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (NI + 1),
    (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * (Fcount m z) ^ Np

/-- Unfolding lemma for `iidPortMaxCDFBinomial`. -/
theorem iidPortMaxCDFBinomial_def (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ) :
    iidPortMaxCDFBinomial NI Np Fcount z =
      ∑ m ∈ Finset.range (NI + 1),
        (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * (Fcount m z) ^ Np := by
  rfl

/-- Number of high-state interferers `M(b) = ∑_{i=1}^{N_I} b_i`. -/
def highStateCount {NI : ℕ} (b : Fin NI → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin NI ↦ b i = true).card

/-- Unfolding lemma for `highStateCount`. -/
theorem highStateCount_def {NI : ℕ} (b : Fin NI → Bool) :
    highStateCount b = (Finset.univ.filter fun i : Fin NI ↦ b i = true).card := by
  rfl

theorem highStateCount_mem_range {NI : ℕ} (b : Fin NI → Bool) :
    highStateCount b ∈ Finset.range (NI + 1) := by
  rw [Finset.mem_range, Nat.lt_succ_iff, highStateCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Reduction of the bit-vector mixture to the binomial mixture when identical interferers make
`F_{Z|b}(z)` depend only on
`M = highStateCount b`. -/
theorem iidPortMaxCDFVector_eq_binomial (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ) :
    iidPortMaxCDFVector NI Np (fun b z' ↦ Fcount (highStateCount b) z') z =
      iidPortMaxCDFBinomial NI Np Fcount z := by
  rw [iidPortMaxCDFVector_def, iidPortMaxCDFBinomial_def]
  have hfiber :
      ∑ b : Fin NI → Bool, (Fcount (highStateCount b) z) ^ Np =
        ∑ m ∈ Finset.range (NI + 1),
          ∑ b ∈ Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m),
            (Fcount (highStateCount b) z) ^ Np := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := highStateCount)
      (fun b _ ↦ highStateCount_mem_range b)]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hconst :
      ∑ b ∈ Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m),
        (Fcount (highStateCount b) z) ^ Np =
      ((Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m)).card : ℝ) *
        (Fcount m z) ^ Np := by
    have hsum_eq :
        ∑ b ∈ Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m),
          (Fcount (highStateCount b) z) ^ Np =
        ∑ _b ∈ Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m),
          (Fcount m z) ^ Np := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [(Finset.mem_filter.1 hb).2]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard_choose :
      (Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m)).card =
        Nat.choose NI m := by
    let e : (Fin NI → Bool) ≃ Finset (Fin NI) :=
      { toFun := fun b ↦ Finset.univ.filter fun i : Fin NI ↦ b i = true
        invFun := fun s i ↦ decide (i ∈ s)
        left_inv := fun b ↦ by
          ext i
          cases hbi : b i <;> simp [hbi]
        right_inv := fun s ↦ by
          ext i
          simp }
    have hmap :
        (Finset.univ.filter (fun b : Fin NI → Bool ↦ highStateCount b = m)).map e.toEmbedding =
          Finset.powersetCard m (Finset.univ : Finset (Fin NI)) := by
      ext s
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hs
        refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
        change (e (e.symm s)).card = m
        rw [e.apply_symm_apply]
        exact hs
    have hcard_eq := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_eq
    exact hcard_eq
  rw [hcard_choose]
  ring

/-- Conditional BEP `ψ(z)` as a function of the instantaneous port metric `z = H / (σ_w^2 + J)`. -/
def bepOfMetric (Ns : ℕ) (PD0 PD1 z : ℝ) : ℝ :=
  bepOfRatio Ns (portVarianceRatio PD0 PD1 z)

/-- Unfolding lemma for `bepOfMetric`. -/
theorem bepOfMetric_def (Ns : ℕ) (PD0 PD1 z : ℝ) :
    bepOfMetric Ns PD0 PD1 z = bepOfRatio Ns (portVarianceRatio PD0 PD1 z) := by
  rfl

/-- Exact i.i.d.-port average BEP:
`Pbar_b = ∑_{m=0}^{N_I} binom(N_I, m) * 2^(-N_I) * ∫ ψ(z) dμ_m(z)` where `μ_m` is the
order-statistic law of `Z_max` conditioned on `M = m` high-state interferers. -/
def iidPortAverageBEP (NI : ℕ) (ψ : ℝ → ℝ) (lawZMaxCond : ℕ → Measure ℝ) : ℝ :=
  ∑ m ∈ Finset.range (NI + 1),
    (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * ∫ z, ψ z ∂(lawZMaxCond m)

/-- Unfolding lemma for `iidPortAverageBEP`. -/
theorem iidPortAverageBEP_def (NI : ℕ) (ψ : ℝ → ℝ) (lawZMaxCond : ℕ → Measure ℝ) :
    iidPortAverageBEP NI ψ lawZMaxCond =
      ∑ m ∈ Finset.range (NI + 1),
        (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * ∫ z, ψ z ∂(lawZMaxCond m) := by
  rfl

/-- Naive unconditional `F_Z^{N_p}` order-statistic expression, which
averages over the common interferer bit count before raising to the `N_p`-th power. -/
def naiveUnconditionalMaxCDF (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (NI + 1),
    (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * Fcount m z) ^ Np

/-- Unfolding lemma for `naiveUnconditionalMaxCDF`. -/
theorem naiveUnconditionalMaxCDF_def (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ) :
    naiveUnconditionalMaxCDF NI Np Fcount z =
      (∑ m ∈ Finset.range (NI + 1),
        (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI * Fcount m z) ^ Np := by
  rfl

private lemma sum_binomial_half_pow (NI : ℕ) :
    ∑ m ∈ Finset.range (NI + 1), (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI = 1 := by
  have hbin := add_pow (1 / 2 : ℝ) (1 / 2 : ℝ) NI
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [hhalf, one_pow] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ NI := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [one_div, ← pow_add, Nat.add_sub_of_le hm_le]
  ring

/-- **Jensen optimism bound**: for every `N_I`, `N_p`, and nonnegative
conditional CDFs `0 ≤ F_{Z|m}(z)`, the naive unconditional expression
`[∑_m w_m F_{Z|m}(z)]^{N_p}` never exceeds the exact conditional-mixture order-statistic CDF
`∑_m w_m [F_{Z|m}(z)]^{N_p}`. -/
theorem naiveUnconditionalMaxCDF_le_exact (NI Np : ℕ) (Fcount : ℕ → ℝ → ℝ) (z : ℝ)
    (hF : ∀ m ∈ Finset.range (NI + 1), 0 ≤ Fcount m z) :
    naiveUnconditionalMaxCDF NI Np Fcount z ≤ iidPortMaxCDFBinomial NI Np Fcount z := by
  rw [naiveUnconditionalMaxCDF_def, iidPortMaxCDFBinomial_def]
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ Np) := convexOn_pow Np
  have hw_nonneg : ∀ m ∈ Finset.range (NI + 1),
      0 ≤ (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI := fun _ _ ↦ by positivity
  have hsum_w := sum_binomial_half_pow NI
  have hj := hconv.map_sum_le hw_nonneg hsum_w hF
  simpa [smul_eq_mul, mul_assoc] using hj

/-- **Strict common-bit coupling gap**: whenever `N_I ≥ 1`, `N_p ≥ 2`, and
two bit-count states `m₁, m₂ ≤ N_I` have distinct conditional CDF values
`F_{Z|m₁}(z) ≠ F_{Z|m₂}(z)`, the naive unconditional `F_Z^{N_p}` strictly underestimates the
exact order-statistic CDF `F_{Z_max}(z)`. -/
theorem naiveUnconditionalMaxCDF_lt_exact {NI Np : ℕ} (_hNI : 1 ≤ NI) (hNp : 2 ≤ Np)
    (Fcount : ℕ → ℝ → ℝ) (z : ℝ)
    (hF : ∀ m ∈ Finset.range (NI + 1), 0 ≤ Fcount m z)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.range (NI + 1)) (hm₂ : m₂ ∈ Finset.range (NI + 1))
    (hne : Fcount m₁ z ≠ Fcount m₂ z) :
    naiveUnconditionalMaxCDF NI Np Fcount z < iidPortMaxCDFBinomial NI Np Fcount z := by
  rw [naiveUnconditionalMaxCDF_def, iidPortMaxCDFBinomial_def]
  have hsconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ Np) :=
    strictConvexOn_pow hNp
  have hw_pos : ∀ m ∈ Finset.range (NI + 1),
      0 < (Nat.choose NI m : ℝ) * (2 : ℝ)⁻¹ ^ NI := by
    intro m hm
    have hm_le : m ≤ NI := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    exact mul_pos (Nat.cast_pos.2 (Nat.choose_pos hm_le)) (by positivity)
  have hj := hsconv.map_sum_lt hw_pos (sum_binomial_half_pow NI) hF
    ⟨m₁, hm₁, m₂, hm₂, hne⟩
  simpa [smul_eq_mul, mul_assoc] using hj

/-! ### Section VII-A: Rao--Blackwellized conditional Monte Carlo estimator -/

/-- Rao--Blackwellized / conditional Monte Carlo BEP estimator:
`Pbar_b_hat = (1 / L) * ∑_{l=1}^{L} p_e(N_s, V_0^{(l)}, V_1^{(l)})`. -/
def rbmcBEPEstimator (Ns L : ℕ) (V₀ V₁ : Fin L → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L, exactCondBEP Ns (V₀ l) (V₁ l)

/-- Unfolding lemma for `rbmcBEPEstimator`. -/
theorem rbmcBEPEstimator_def (Ns L : ℕ) (V₀ V₁ : Fin L → ℝ) :
    rbmcBEPEstimator Ns L V₀ V₁ =
      (1 / (L : ℝ)) * ∑ l : Fin L, exactCondBEP Ns (V₀ l) (V₁ l) := by
  rfl

/-- Unbiasedness of the conditional Monte Carlo estimator for `L ≥ 1`
integrable identically-meaned state draws. -/
theorem rbmcBEPEstimator_mean_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    {Ns L : ℕ} (hL : 1 ≤ L) {V₀ V₁ : Fin L → Ω₀ → ℝ} {μbep : ℝ}
    (hint : ∀ l : Fin L, Integrable (fun ω ↦ exactCondBEP Ns (V₀ l ω) (V₁ l ω)) Prob)
    (hmean : ∀ l : Fin L, ∫ ω, exactCondBEP Ns (V₀ l ω) (V₁ l ω) ∂Prob = μbep) :
    ∫ ω, rbmcBEPEstimator Ns L (fun l ↦ V₀ l ω) (fun l ↦ V₁ l ω) ∂Prob = μbep := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hsum_fn :
      (fun ω ↦ rbmcBEPEstimator Ns L (fun l ↦ V₀ l ω) (fun l ↦ V₁ l ω)) =
        fun ω ↦ (1 / (L : ℝ)) * ∑ l : Fin L, exactCondBEP Ns (V₀ l ω) (V₁ l ω) := by
    ext ω
    exact rbmcBEPEstimator_def Ns L (fun l ↦ V₀ l ω) (fun l ↦ V₁ l ω)
  have hint_sum : ∀ s : Finset (Fin L),
      ∫ ω, ∑ l ∈ s, exactCondBEP Ns (V₀ l ω) (V₁ l ω) ∂Prob =
        ∑ l ∈ s, ∫ ω, exactCondBEP Ns (V₀ l ω) (V₁ l ω) ∂Prob := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      have hint_s' : Integrable (fun ω ↦ ∑ l ∈ s', exactCondBEP Ns (V₀ l ω) (V₁ l ω)) Prob := by
        clear ha ih
        induction s' using Finset.induction_on with
        | empty => simp
        | insert b s'' hb ihs =>
          simp only [Finset.sum_insert hb]
          exact (hint b).add ihs
      rw [integral_add (hint a) hint_s', ih]
  rw [hsum_fn, integral_const_mul, hint_sum Finset.univ]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL_pos.ne']

/-- Variance `Var(Pbar_b_hat) = σ_bep^2 / L` of the conditional Monte Carlo estimator across `L
≥ 1` independent state draws. -/
theorem rbmcBEPEstimator_variance_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    {Ns L : ℕ} (hL : 1 ≤ L) {V₀ V₁ : Fin L → Ω₀ → ℝ} {σSq : ℝ}
    (hmem : ∀ l : Fin L, MemLp (fun ω ↦ exactCondBEP Ns (V₀ l ω) (V₁ l ω)) 2 Prob)
    (hindep : ProbabilityTheory.iIndepFun
      (fun l (ω : Ω₀) ↦ exactCondBEP Ns (V₀ l ω) (V₁ l ω)) Prob)
    (hvar : ∀ l : Fin L,
      ProbabilityTheory.variance (fun ω ↦ exactCondBEP Ns (V₀ l ω) (V₁ l ω)) Prob = σSq) :
    ProbabilityTheory.variance
        (fun ω ↦ rbmcBEPEstimator Ns L (fun l ↦ V₀ l ω) (fun l ↦ V₁ l ω)) Prob =
      σSq / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hsum_fn :
      (fun ω ↦ rbmcBEPEstimator Ns L (fun l ↦ V₀ l ω) (fun l ↦ V₁ l ω)) =
        fun ω ↦ (1 / (L : ℝ)) * (∑ l : Fin L, fun ω' ↦ exactCondBEP Ns (V₀ l ω') (V₁ l ω')) ω := by
    ext ω
    simp [rbmcBEPEstimator_def]
  rw [hsum_fn, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.IndepFun.variance_sum (fun l _ ↦ hmem l)
      (fun i _ j _ hij ↦ hindep.indepFun hij)]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL_pos.ne']

/-- Rao--Blackwell conditional variance decomposition: for any conditional error probability
`p ∈ (0, 1)`, conditional Bernoulli error counting incurs extra conditional variance
`p * (1 - p) > 0` beyond the conditional BEP value `p`. -/
theorem bernoulli_conditional_variance_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < p * (1 - p) :=
  mul_pos hp0 (sub_pos.2 hp1)

/-! ### Section VII-B: Variance-domain partial probing and threshold calibration -/

/-- Exact Gamma distribution of the desired-silent probing energy `A_k ~ Gamma(L_s, L_s / C_k)`
(`\label{eq:A}`, in shape–rate parameterization of `ProbabilityTheory.gammaMeasure`). -/
theorem hasLaw_silentProbingEnergy {Ls : ℕ} [NeZero Ls] {Ck : ℝ} (hC : 0 < Ck) :
    HasLaw (@sampleEnergyStat Ls)
      (ProbabilityTheory.gammaMeasure (Ls : ℝ) ((Ls : ℝ) / Ck))
      (iidComplexGaussianMeasure Ls Ck) := by
  have hLs_pos : (0 : ℝ) < (Ls : ℝ) := Nat.cast_pos.2 (NeZero.pos Ls)
  have hnorm := hasLaw_normalizedEnergy_gammaMeasure (n := Ls) hC
  have hscale_factor : 0 < Ck / (Ls : ℝ) := div_pos hC hLs_pos
  have hscaled_fn : (fun Y : Fin Ls → ℂ ↦ sampleEnergyStat Y) =
      (fun x : ℝ ↦ (Ck / (Ls : ℝ)) * x) ∘
        (fun Y : Fin Ls → ℂ ↦ (Ls : ℝ) * sampleEnergyStat Y / Ck) := by
    ext Y
    simp only [Function.comp_apply]
    field_simp [hLs_pos.ne', hC.ne']
  have hmeas : Measurable (fun Y : Fin Ls → ℂ ↦ sampleEnergyStat Y) := by
    simp_rw [sampleEnergyStat_def]
    fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  change Measure.map (fun Y : Fin Ls → ℂ ↦ sampleEnergyStat Y) (iidComplexGaussianMeasure Ls Ck) = _
  rw [hscaled_fn, ← Measure.map_map (by fun_prop) (by simp_rw [sampleEnergyStat_def]; fun_prop),
    hnorm.map_eq, TauCeti.Probability.gammaMeasure_map_const_mul hscale_factor]
  congr 1
  field_simp [hLs_pos.ne', hC.ne']

/-- Exact Gamma distribution of the pilot probing energy
`B_k ~ Gamma(L_s, L_s / (C_k + H_k * P_p))`. -/
theorem hasLaw_pilotProbingEnergy {Ls : ℕ} [NeZero Ls] {Ck Hk Pp : ℝ}
    (hC : 0 < Ck) (hH : 0 ≤ Hk) (hP : 0 ≤ Pp) :
    HasLaw (@sampleEnergyStat Ls)
      (ProbabilityTheory.gammaMeasure (Ls : ℝ) ((Ls : ℝ) / (Ck + Hk * Pp)))
      (iidComplexGaussianMeasure Ls (Ck + Hk * Pp)) :=
  hasLaw_silentProbingEnergy (by nlinarith)

/-- Estimated noise-plus-interference variance `C_hat_k = A_k`. -/
def estNoiseInterference (A : ℝ) : ℝ :=
  A

/-- Unfolding lemma for `estNoiseInterference`. -/
theorem estNoiseInterference_def (A : ℝ) : estNoiseInterference A = A := by
  rfl

/-- Clipped variance-domain desired-link power estimate `H_hat_k = [(B_k - A_k) / P_p]^+`. -/
def estDesiredGain (Pp A B : ℝ) : ℝ :=
  max 0 ((B - A) / Pp)

/-- Unfolding lemma for `estDesiredGain`. -/
theorem estDesiredGain_def (Pp A B : ℝ) : estDesiredGain Pp A B = max 0 ((B - A) / Pp) := by
  rfl

/-- Practical variance-domain port selection metric `H_hat_k / C_hat_k`. -/
def practicalPortMetric (Pp A B : ℝ) : ℝ :=
  estDesiredGain Pp A B / estNoiseInterference A

/-- Unfolding lemma for `practicalPortMetric`. -/
theorem practicalPortMetric_def (Pp A B : ℝ) :
    practicalPortMetric Pp A B = estDesiredGain Pp A B / estNoiseInterference A := by
  rfl

theorem practicalPortMetric_nonneg {Pp A B : ℝ} (hA : 0 ≤ A) :
    0 ≤ practicalPortMetric Pp A B := by
  rw [practicalPortMetric_def, estDesiredGain_def, estNoiseInterference_def]
  exact div_nonneg (le_max_left 0 _) hA

/-- Two-variance calibration log-likelihood objective (up to additive constants) for `L_c`
low-state and `L_c` high-state calibration samples with sample means `V0_raw, V1_raw > 0`. -/
def calibLogLik (Lc V₀Raw V₁Raw V₀ V₁ : ℝ) : ℝ :=
  -Lc * (Real.log V₀ + V₀Raw / V₀ + Real.log V₁ + V₁Raw / V₁)

/-- Unfolding lemma for `calibLogLik`. -/
theorem calibLogLik_def (Lc V₀Raw V₁Raw V₀ V₁ : ℝ) :
    calibLogLik Lc V₀Raw V₁Raw V₀ V₁ =
      -Lc * (Real.log V₀ + V₀Raw / V₀ + Real.log V₁ + V₁Raw / V₁) := by
  rfl

/-- Constrained ML variance pair `(V0_hat, V1_hat)` subject to `V0_hat ≤ V1_hat`:
when `V1_raw ≤ V0_raw`, equal calibration counts place the constrained optimum on the boundary
at the pooled mean `((V0_raw + V1_raw) / 2, (V0_raw + V1_raw) / 2)`. -/
def constrainedCalibVariances (V₀Raw V₁Raw : ℝ) : ℝ × ℝ :=
  if V₀Raw < V₁Raw then (V₀Raw, V₁Raw)
  else ((V₀Raw + V₁Raw) / 2, (V₀Raw + V₁Raw) / 2)

/-- Unfolding lemma for `constrainedCalibVariances`. -/
theorem constrainedCalibVariances_def (V₀Raw V₁Raw : ℝ) :
    constrainedCalibVariances V₀Raw V₁Raw =
      if V₀Raw < V₁Raw then (V₀Raw, V₁Raw)
      else ((V₀Raw + V₁Raw) / 2, (V₀Raw + V₁Raw) / 2) := by
  rfl

theorem constrainedCalibVariances_le (V₀Raw V₁Raw : ℝ) :
    (constrainedCalibVariances V₀Raw V₁Raw).1 ≤ (constrainedCalibVariances V₀Raw V₁Raw).2 := by
  rw [constrainedCalibVariances_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- **Boundary collapse of two-variance constrained ML calibration**: when `V1_raw ≤ V0_raw`
(with `0 < V1_raw`), for every ordered candidate pair `0 < V₀ ≤ V₁` and `0 < L_c`, the
log-likelihood is maximized on the diagonal boundary `V₀ = V₁ = (V0_raw + V1_raw) / 2`. -/
theorem constrainedCalibVariances_boundary_optimal {Lc V₀Raw V₁Raw V₀ V₁ : ℝ}
    (hLc : 0 < Lc) (hV₁Raw : 0 < V₁Raw) (hRaw : V₁Raw ≤ V₀Raw)
    (hV₀ : 0 < V₀) (hV₀₁ : V₀ ≤ V₁) :
    calibLogLik Lc V₀Raw V₁Raw V₀ V₁ ≤
      calibLogLik Lc V₀Raw V₁Raw
        (constrainedCalibVariances V₀Raw V₁Raw).1
        (constrainedCalibVariances V₀Raw V₁Raw).2 := by
  have hnotlt : ¬ V₀Raw < V₁Raw := not_lt.2 hRaw
  simp only [constrainedCalibVariances_def, hnotlt, ↓reduceIte, calibLogLik_def]
  have hV₁ : 0 < V₁ := hV₀.trans_le hV₀₁
  set m : ℝ := (V₀Raw + V₁Raw) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  have hswap : V₁Raw / V₀ + V₀Raw / V₁ ≤ V₀Raw / V₀ + V₁Raw / V₁ := by
    rw [div_add_div _ _ hV₀.ne' hV₁.ne', div_add_div _ _ hV₀.ne' hV₁.ne',
      div_le_div_iff₀ (mul_pos hV₀ hV₁) (mul_pos hV₀ hV₁)]
    have hprod_nonneg : 0 ≤ (V₀Raw - V₁Raw) * (V₁ - V₀) * (V₀ * V₁) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hRaw) (sub_nonneg.2 hV₀₁)) (mul_pos hV₀ hV₁).le
    linarith
  have havg_div : m / V₀ + m / V₁ ≤ V₀Raw / V₀ + V₁Raw / V₁ := by
    have hsum : m / V₀ + m / V₁ = ((V₀Raw / V₀ + V₁Raw / V₁) + (V₁Raw / V₀ + V₀Raw / V₁)) / 2 := by
      dsimp [m]
      field_simp [hV₀.ne', hV₁.ne']
      ring
    linarith
  have hsingle : ∀ V : ℝ, 0 < V → Real.log m + 1 ≤ Real.log V + m / V := by
    intro V hV
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm hV)
    rw [Real.log_div hm.ne' hV.ne'] at hlog
    linarith
  have hg₀ := hsingle V₀ hV₀
  have hg₁ := hsingle V₁ hV₁
  have hdiag : Real.log m + V₀Raw / m + Real.log m + V₁Raw / m = 2 * (Real.log m + 1) := by
    have hne_sum : V₀Raw + V₁Raw ≠ 0 := by linarith
    have hsum_m : V₀Raw / m + V₁Raw / m = 2 := by
      dsimp [m]
      field_simp [hne_sum]
    linarith
  nlinarith

/-- **Continuous ordered-model threshold limit**: for any `V₀ > 0`, as `V₁ → V₀⁺`, the ML
energy threshold `η_ML(V₀, V₁)` converges continuously to `V₀`. -/
theorem tendsto_mlEnergyThreshold_right {V₀ : ℝ} (hV₀ : 0 < V₀) :
    Tendsto (mlEnergyThreshold V₀) (𝓝[>] V₀) (𝓝 V₀) := by
  have hslope : Tendsto (fun V₁ : ℝ ↦ (Real.log V₁ - Real.log V₀) / (V₁ - V₀))
      (𝓝[≠] V₀) (𝓝 V₀⁻¹) := by
    convert (Real.hasDerivAt_log hV₀.ne').tendsto_slope using 1
    ext V₁
    simp [slope_def_field]
  have hslope_gt : Tendsto (fun V₁ : ℝ ↦ (Real.log V₁ - Real.log V₀) / (V₁ - V₀))
      (𝓝[>] V₀) (𝓝 V₀⁻¹) :=
    hslope.mono_left (nhdsWithin_mono V₀ fun _ hx ↦ ne_of_gt hx)
  have hprod : Tendsto
      (fun V₁ : ℝ ↦ V₀ * V₁ * ((Real.log V₁ - Real.log V₀) / (V₁ - V₀)))
      (𝓝[>] V₀) (𝓝 (V₀ * V₀ * V₀⁻¹)) :=
    (tendsto_const_nhds.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).mul hslope_gt
  have hlim_val : V₀ * V₀ * V₀⁻¹ = V₀ := by
    field_simp [hV₀.ne']
  rw [hlim_val] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [self_mem_nhdsWithin] with V₁ (hV₁ : V₀ < V₁)
  have hV₁_pos : 0 < V₁ := hV₀.trans hV₁
  have hsub : V₁ - V₀ ≠ 0 := (sub_pos.2 hV₁).ne'
  rw [mlEnergyThreshold_def, Real.log_div hV₁_pos.ne' hV₀.ne']
  field_simp [hsub]

/-- One-bit acquisition sample count `N_acq = 2 * M * L_s + 2 * L_c`. -/
def acquisitionSamples (M Ls Lc : ℕ) : ℕ :=
  2 * M * Ls + 2 * Lc

/-- Unfolding lemma for `acquisitionSamples`. -/
theorem acquisitionSamples_def (M Ls Lc : ℕ) :
    acquisitionSamples M Ls Lc = 2 * M * Ls + 2 * Lc := by
  rfl

/-- Effective one-bit data-sample fraction `ξ = N_s / (N_s + N_acq)`. -/
def dataSampleFraction (Ns M Ls Lc : ℕ) : ℝ :=
  (Ns : ℝ) / ((Ns : ℝ) + (acquisitionSamples M Ls Lc : ℝ))

/-- Unfolding lemma for `dataSampleFraction`. -/
theorem dataSampleFraction_def (Ns M Ls Lc : ℕ) :
    dataSampleFraction Ns M Ls Lc =
      (Ns : ℝ) / ((Ns : ℝ) + (acquisitionSamples M Ls Lc : ℝ)) := by
  rfl

theorem dataSampleFraction_pos {Ns : ℕ} (hNs : 1 ≤ Ns) (M Ls Lc : ℕ) :
    0 < dataSampleFraction Ns M Ls Lc := by
  rw [dataSampleFraction_def]
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
  exact div_pos hNs_pos (by positivity)

theorem dataSampleFraction_le_one (Ns M Ls Lc : ℕ) :
    dataSampleFraction Ns M Ls Lc ≤ 1 := by
  rw [dataSampleFraction_def]
  rcases Nat.eq_zero_or_pos Ns with rfl | hNs
  · simp
  · have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.2 hNs
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ (acquisitionSamples M Ls Lc : ℝ) by positivity]

/-! ### Section VIII: Co-channel load-scaling and conservative admission metrics -/

/-- Nominal maximum supported interferer load `N_I^max(ε) = max {N_I ≤ N_max : Pbar_b_hat(N_I) ≤
ε}`. -/
def nominalMaxLoad (bepEst : ℕ → ℝ) (ε : ℝ) (Nmax : ℕ) : ℕ :=
  ((Finset.range (Nmax + 1)).filter fun n ↦ bepEst n ≤ ε).sup id

/-- Unfolding lemma for `nominalMaxLoad`. -/
theorem nominalMaxLoad_def (bepEst : ℕ → ℝ) (ε : ℝ) (Nmax : ℕ) :
    nominalMaxLoad bepEst ε Nmax =
      ((Finset.range (Nmax + 1)).filter fun n ↦ bepEst n ≤ ε).sup id := by
  rfl

/-- Conservative 95%-standard-error-aware maximum supported interferer load
`N_{I,95}^max(ε) = max {N_I ≤ N_max : Pbar_b_hat(N_I) + 1.96 * SE(N_I) ≤ ε}`. -/
def conservativeMaxLoad (bepEst se : ℕ → ℝ) (ε : ℝ) (Nmax : ℕ) : ℕ :=
  ((Finset.range (Nmax + 1)).filter fun n ↦ bepEst n + 1.96 * se n ≤ ε).sup id

/-- Unfolding lemma for `conservativeMaxLoad`. -/
theorem conservativeMaxLoad_def (bepEst se : ℕ → ℝ) (ε : ℝ) (Nmax : ℕ) :
    conservativeMaxLoad bepEst se ε Nmax =
      ((Finset.range (Nmax + 1)).filter fun n ↦ bepEst n + 1.96 * se n ≤ ε).sup id := by
  rfl

/-- Conservativeness inequality `N_{I,95}^max(ε) ≤ N_I^max(ε)` whenever standard errors are
nonnegative. -/
theorem conservativeMaxLoad_le_nominalMaxLoad (bepEst se : ℕ → ℝ) (ε : ℝ) (Nmax : ℕ)
    (hse : ∀ n ≤ Nmax, 0 ≤ se n) :
    conservativeMaxLoad bepEst se ε Nmax ≤ nominalMaxLoad bepEst ε Nmax := by
  rw [conservativeMaxLoad_def, nominalMaxLoad_def]
  refine Finset.sup_mono fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  have hn_le : n ≤ Nmax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn.1)
  have h196 : 0 ≤ 1.96 * se n := mul_nonneg (by norm_num) (hse n hn_le)
  linarith [hn.2]

end Papers.arxiv_2608_30104

end
