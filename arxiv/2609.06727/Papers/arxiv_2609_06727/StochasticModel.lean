module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2609_06727.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Trend-Noise Model, Spectral Regularity, and Exact Risk Trace Identities

This module develops the probabilistic and spectral properties of the short-range-dependent
fractional state-space model, establishes conditional expectation and exact matrix-trace formulas
for the normalized bias-variance decomposition, proves positivity and three-regime asymptotics of
the Box-Cox scaled innovation variance, and constructs a joint intended-domain moving-average
non-vacuity witness, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.exists_global_autocovariance_decay_iff`,
  `summable_abs_autocovariance_of_assumptionMain`,
  `summable_abs_mul_autocovariance_of_assumptionMain`: equivalence of asymptotic and global
  algebraic autocovariance decay and absolute moment summability.
- `Papers.arxiv_2609_06727.spectralDensity_eq_add_two_tsum_cos`, `spectralDensity_even`,
  `contDiff_one_spectralDensity_of_assumptionMain`,
  `boundedVariationOn_spectralDensity_of_assumptionMain`, `spectralDensity_nonneg`,
  `fourierCoeff_spectralDensity_of_assumptionMain`, `realToeplitzSymbol_spectralDensity_eq`:
  cosine-series representation, `C¹` and bounded-variation regularity, nonnegativity, Fourier
  inversion, and Toeplitz covariance identity for the error spectral density.
- `Papers.arxiv_2609_06727.condMeanEst_ae_eq`, `mseAvg_eq_biasSqAvg_add_varAvg`,
  `var_unnormalized_eq_trace`, `bias_unnormalized_eq_trace`: almost-sure conditional expectation
  identity, orthogonal bias-variance risk decomposition, and exact matrix trace formulas.
- `Papers.arxiv_2609_06727.sigmaGammaSq_pos`, `sigmaGammaSq_half`,
  `tendsto_sigmaGammaSq_div_of_half_lt`, `tendsto_sigmaGammaSq_of_lt_half`,
  `integral_obsNoise_norm_sq`, `snr_eq_div_mul_autocovariance_zero`: Box-Cox innovation variance
  regimes and observation noise energy.
- `Papers.arxiv_2609_06727.exists_assumptionMain_maOne_witness`: joint non-vacuity witness on a
  nontrivial probability space with non-white-noise moving-average errors, Rademacher innovations,
  and nonzero initial trend coefficients.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 2: `\label{eq_defnsnr}`,
  `\label{eq_sigmaform}`.
- Section 3: `\label{eq_spectraldensity}`,
  `\label{eq_biasandvariancedefinition}`.
- Appendix B.2: `manu.tex` L2106--2118, L2150--2151, L2204--2205,
  and L2219--2257.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Filter Finset MeasureTheory Matrix ProbabilityTheory
open scoped Real NNReal Topology

/-! ### 1. Autocovariance Summability and Spectral Density Regularity -/

/-- For a weakly stationary process `ε`, global polynomial decay on `{h : ℕ | 1 ≤ h}` is
equivalent to two-sided asymptotic `O(|h|^{-2-δ})` decay for `|h| ≥ H`. -/
theorem exists_global_autocovariance_decay_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hstat : IsWeaklyStationary ε P) {δ : ℝ} :
    (∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ)) ↔
      (∃ H : ℕ, 1 ≤ H ∧ ∃ C : ℝ, 0 < C ∧
        ∀ h : ℤ, H ≤ h.natAbs →
          |autocovariance ε P h| ≤ C * (h.natAbs : ℝ) ^ (-2 - δ)) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨1, le_rfl, C, hC, fun h hh ↦ ?_⟩
    have habs : |autocovariance ε P h| = |autocovariance ε P (h.natAbs : ℤ)| := by
      rcases Int.natAbs_eq h with heq | heq
      · conv_lhs => rw [heq]
      · conv_lhs => rw [heq, hstat.autocovariance_neg]
    rw [habs]
    exact hbound h.natAbs hh
  · rintro ⟨H, _, C, hC, hbound⟩
    let g : ℕ → ℝ := fun m ↦ |autocovariance ε P (m : ℤ)| / (m : ℝ) ^ (-2 - δ)
    have hg_nn : ∀ m ∈ Finset.Ico 1 H, 0 ≤ g m := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact div_nonneg (abs_nonneg _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).le
    let S : ℝ := ∑ m ∈ Finset.Ico 1 H, g m
    have hS_nn : 0 ≤ S := Finset.sum_nonneg hg_nn
    refine ⟨C + S, by linarith, fun h hh ↦ ?_⟩
    have hpow_pos : 0 < (h : ℝ) ^ (-2 - δ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    by_cases hH : H ≤ h
    · have h1 := hbound (h : ℤ) (by simpa only [Int.natAbs_natCast] using hH)
      simp only [Int.natAbs_natCast] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le)
    · have hmem : h ∈ Finset.Ico 1 H := Finset.mem_Ico.mpr ⟨hh, Nat.lt_of_not_ge hH⟩
      have hle : |autocovariance ε P (h : ℤ)| ≤ S * (h : ℝ) ^ (-2 - δ) :=
        (div_le_iff₀ hpow_pos).mp (Finset.single_le_sum hg_nn hmem)
      exact le_trans hle (mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le)

/-- Under `AssumptionMain`, the first absolute moment series `∑_{h ∈ ℤ} |h ρ(h)|` converges. -/
theorem summable_abs_mul_autocovariance_of_assumptionMain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) :
    Summable fun h : ℤ ↦ |(h : ℝ) * autocovariance ε P h| := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  obtain ⟨δ, hδ, C, hC, hdecay⟩ := (assumptionMain_iff.mp hA).2.2.2.2.2.2.1
  have hp : Summable fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-1 - δ) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - δ < -1)).comp_injective
      Nat.succ_injective).mul_left C
  have hpos_sum : Summable fun n : ℕ ↦
      |(((n : ℤ) + 1 : ℤ) : ℝ) * autocovariance ε P ((n : ℤ) + 1)| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hp
    have hx : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcastZ : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hcast, hcastZ, abs_mul, abs_of_pos hx]
    have hmul :=
      mul_le_mul_of_nonneg_left (hdecay (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) hx.le
    have hrpow : ((n + 1 : ℕ) : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ (-2 - δ)) =
        C * ((n + 1 : ℕ) : ℝ) ^ (-1 - δ) := by
      have h1 : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-2 - δ) =
          ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + (-2 - δ)) := by
        rw [Real.rpow_add hx, Real.rpow_one]
      rw [← mul_left_comm, h1, show (1 : ℝ) + (-2 - δ) = -1 - δ by ring]
    exact le_trans hmul hrpow.le
  have hneg_sum : Summable fun n : ℕ ↦
      |(((-((n : ℤ) + 1) : ℤ) : ℝ) * autocovariance ε P (-((n : ℤ) + 1)))| :=
    hpos_sum.congr fun n ↦ by rw [Int.cast_neg, neg_mul, abs_neg, hstat.autocovariance_neg]
  exact Summable.of_add_one_of_neg_add_one hpos_sum hneg_sum

/-- Under `AssumptionMain`, the autocovariance series `∑_{h ∈ ℤ} |ρ(h)|` converges absolutely. -/
theorem summable_abs_autocovariance_of_assumptionMain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) :
    Summable fun h : ℤ ↦ |autocovariance ε P h| := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hmul := summable_abs_mul_autocovariance_of_assumptionMain hA
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℤ) + 1)) :=
    fun _ _ hab ↦ Int.ofNat.inj (add_right_cancel hab)
  have hpos : Summable fun n : ℕ ↦ |autocovariance ε P ((n : ℤ) + 1)| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hmul.comp_injective hinj)
    change |autocovariance ε P ((n : ℤ) + 1)| ≤
      |(((n : ℤ) + 1 : ℤ) : ℝ) * autocovariance ε P ((n : ℤ) + 1)|
    have h1 : (1 : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hnn : (0 : ℝ) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) := by linarith
    rw [abs_mul, abs_of_nonneg hnn]
    exact le_mul_of_one_le_left (abs_nonneg _) h1
  have hneg : Summable fun n : ℕ ↦ |autocovariance ε P (-((n : ℤ) + 1))| :=
    hpos.congr fun n ↦ by rw [hstat.autocovariance_neg]
  exact Summable.of_add_one_of_neg_add_one hpos hneg

private lemma spectralDensity_eq_tsum_cos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hsum : Summable fun h : ℤ ↦ |autocovariance ε P h|) (ω : ℝ) :
    spectralDensity ε P ω = ∑' h : ℤ, autocovariance ε P h * Real.cos ((h : ℝ) * ω) := by
  rw [spectralDensity_def]
  let g : ℤ → ℂ := fun h ↦
    (autocovariance ε P h : ℂ) * Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))
  have hg_eq : ∀ h : ℤ,
      g h = (autocovariance ε P h : ℂ) * Complex.exp ((((h : ℝ) * ω : ℝ) : ℂ) * Complex.I) :=
    fun h ↦ by dsimp only [g]; congr 2; push_cast; ring
  have hg_sum : Summable g := Summable.of_norm_bounded hsum fun h ↦ by
    rw [hg_eq h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [show (∑' h : ℤ, (autocovariance ε P h : ℂ) *
      Complex.exp (Complex.I * (h : ℂ) * (ω : ℂ))).re = (∑' h : ℤ, g h).re from rfl,
    Complex.re_tsum hg_sum]
  exact tsum_congr fun h ↦ by rw [hg_eq h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Folded cosine-series formula `f(ω) = ρ(0) + 2 ∑_{h ≥ 1} ρ(h) cos(h ω)` under
`AssumptionMain`. -/
theorem spectralDensity_eq_add_two_tsum_cos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) (ω : ℝ) :
    spectralDensity ε P ω =
      autocovariance ε P 0 +
        2 * ∑' h : ℕ, autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * ω) := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hsum := summable_abs_autocovariance_of_assumptionMain hA
  rw [spectralDensity_eq_tsum_cos hsum ω]
  let φ : ℤ → ℝ := fun h ↦ autocovariance ε P h * Real.cos ((h : ℝ) * ω)
  have hφ_sum : Summable φ := Summable.of_norm_bounded hsum fun h ↦ by
    dsimp only [φ]; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hf₁ : Summable fun h : ℕ ↦ φ ((h : ℤ) + 1) :=
    hφ_sum.comp_injective fun _ _ hab ↦ Int.ofNat.inj (add_right_cancel hab)
  have hf₂ : Summable fun h : ℕ ↦ φ (-((h : ℤ) + 1)) :=
    hφ_sum.comp_injective fun _ _ hab ↦ Int.ofNat.inj (add_right_cancel (neg_inj.mp hab))
  have hsplit := @tsum_of_add_one_of_neg_add_one ℝ _ _ _ _ φ hf₁ hf₂
  change ∑' h : ℤ, φ h = _
  rw [hsplit]
  have h0 : φ 0 = autocovariance ε P 0 := by dsimp only [φ]; simp
  have h1 : (∑' h : ℕ, φ ((h : ℤ) + 1)) =
      ∑' h : ℕ, autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * ω) :=
    tsum_congr fun h ↦ by dsimp only [φ]; congr 2; push_cast; rfl
  have h2 : (∑' h : ℕ, φ (-((h : ℤ) + 1))) =
      ∑' h : ℕ, autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * ω) :=
    tsum_congr fun h ↦ by
      dsimp only [φ]
      rw [hstat.autocovariance_neg, Int.cast_neg, neg_mul, Real.cos_neg]
      congr 2; push_cast; rfl
  rw [h0, h1, h2]
  ring

/-- Evenness `f(-ω) = f(ω)` of the spectral density of a weakly stationary process. -/
theorem spectralDensity_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hstat : IsWeaklyStationary ε P) (ω : ℝ) :
    spectralDensity ε P (-ω) = spectralDensity ε P ω := by
  rw [spectralDensity_def, spectralDensity_def, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  refine tsum_congr fun h ↦ ?_
  simp only [Equiv.neg_apply, hstat.autocovariance_neg, Int.cast_neg, Complex.ofReal_neg]
  congr 2; ring

/-- Continuous differentiability (`ContDiff ℝ 1`) of `spectralDensity ε P` under
`AssumptionMain`. -/
theorem contDiff_one_spectralDensity_of_assumptionMain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) :
    ContDiff ℝ 1 (spectralDensity ε P) := by
  rw [funext (spectralDensity_eq_add_two_tsum_cos hA)]
  refine contDiff_const.add (contDiff_const.mul ?_)
  let g : ℕ → ℝ → ℝ := fun h ω ↦
    autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * ω)
  let g' : ℕ → ℝ → ℝ := fun h ω ↦
    -(autocovariance ε P ((h : ℤ) + 1) * (((h : ℕ) + 1 : ℝ) * Real.sin (((h : ℕ) + 1 : ℝ) * ω)))
  let u : ℕ → ℝ := fun h ↦ |(((h : ℤ) + 1 : ℤ) : ℝ) * autocovariance ε P ((h : ℤ) + 1)|
  have hinj : Function.Injective (fun h : ℕ ↦ ((h : ℤ) + 1)) := fun _ _ hab ↦ by
    dsimp only at hab; omega
  have hu : Summable u :=
    (summable_abs_mul_autocovariance_of_assumptionMain hA).comp_injective hinj
  have hg_deriv : ∀ (h : ℕ) (ω : ℝ), HasDerivAt (g h) (g' h ω) ω := fun h ω ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (((h : ℕ) + 1 : ℝ) * z)) ((h : ℕ) + 1 : ℝ) ω := by
      simpa using (hasDerivAt_id ω).const_mul ((h : ℕ) + 1 : ℝ)
    convert h1.cos.const_mul (autocovariance ε P ((h : ℤ) + 1)) using 1
    dsimp [g']; ring
  have hg'_bound : ∀ (h : ℕ) (ω : ℝ), ‖g' h ω‖ ≤ u h := fun h ω ↦ by
    rw [Real.norm_eq_abs]
    change |-(autocovariance ε P ((h : ℤ) + 1) *
        (((h : ℕ) + 1 : ℝ) * Real.sin (((h : ℕ) + 1 : ℝ) * ω)))| ≤
      |(((h : ℤ) + 1 : ℤ) : ℝ) * autocovariance ε P ((h : ℤ) + 1)|
    rw [abs_neg, abs_mul, abs_mul, abs_mul, show (((h : ℤ) + 1 : ℤ) : ℝ) = ((h : ℕ) + 1 : ℝ) by
      push_cast; rfl]
    calc
      |autocovariance ε P ((h : ℤ) + 1)| * (|((h : ℕ) + 1 : ℝ)| *
          |Real.sin (((h : ℕ) + 1 : ℝ) * ω)|)
          ≤ |autocovariance ε P ((h : ℤ) + 1)| * (|((h : ℕ) + 1 : ℝ)| * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) (abs_nonneg _)
      _ = |((h : ℕ) + 1 : ℝ)| * |autocovariance ε P ((h : ℤ) + 1)| := by ring
  have hg0 : Summable fun h : ℕ ↦ g h 0 := Summable.of_norm_bounded
    ((summable_abs_autocovariance_of_assumptionMain hA).comp_injective hinj)
    fun h ↦ by simp [g]
  have hhas : ∀ ω : ℝ, HasDerivAt (fun z ↦ ∑' h : ℕ, g h z) (∑' h : ℕ, g' h ω) ω :=
    fun ω ↦ hasDerivAt_tsum hu hg_deriv hg'_bound hg0 ω
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ω ↦ (hhas ω).differentiableAt, ?_⟩
  rw [funext fun ω ↦ (hhas ω).deriv]
  exact continuous_tsum (fun h ↦ by dsimp [g']; fun_prop) hu hg'_bound

/-- Bounded variation of `spectralDensity ε P` on `[0, π]` under `AssumptionMain`. -/
theorem boundedVariationOn_spectralDensity_of_assumptionMain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) :
    BoundedVariationOn (spectralDensity ε P) (Set.Icc 0 Real.pi) := by
  have hc1 := contDiff_one_spectralDensity_of_assumptionMain hA
  have hdiff : Differentiable ℝ (spectralDensity ε P) := (contDiff_one_iff_deriv.mp hc1).1
  have hcont : Continuous (deriv (spectralDensity ε P)) := (contDiff_one_iff_deriv.mp hc1).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let K : ℝ≥0 := Real.toNNReal (max M 0)
  have hlip : LipschitzOnWith K (spectralDensity ε P) (Set.Icc 0 Real.pi) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff x) (fun x hx ↦ ?_)
      (convex_Icc 0 Real.pi)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact le_trans (hM x hx) (le_trans (le_max_left M 0) (Real.le_coe_toNNReal _))
  exact hlip.comp_boundedVariationOn (Set.mapsTo_id _) (BoundedVariationOn.id_Icc 0 Real.pi)

private lemma card_fin_sub_eq {n : ℕ} {h : ℤ} (hh : h.natAbs ≤ n) :
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = h)).card =
      n - h.natAbs := by
  rcases le_or_gt 0 h with hpos | hneg
  · have hh_eq : h = (h.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
    symm; rw [← Finset.card_range (n - h.natAbs)]
    refine Finset.card_bij (fun k hk ↦
      (⟨k + h.natAbs, by rw [Finset.mem_range] at hk; omega⟩,
       ⟨k, by rw [Finset.mem_range] at hk; omega⟩)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ heq; simpa using congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      refine ⟨p.2.1, by rw [Finset.mem_range]; have := p.1.2; omega, ?_⟩
      ext <;> dsimp; omega
  · have hh_eq : h = -(h.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos hneg.le
    symm; rw [← Finset.card_range (n - h.natAbs)]
    refine Finset.card_bij (fun k hk ↦
      (⟨k, by rw [Finset.mem_range] at hk; omega⟩,
       ⟨k + h.natAbs, by rw [Finset.mem_range] at hk; omega⟩)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ heq; simpa using congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      refine ⟨p.1.1, by rw [Finset.mem_range]; have := p.2.2; omega, ?_⟩
      ext <;> dsimp; omega

/-- Nonnegativity `0 ≤ spectralDensity ε P ω` on a probability space under `AssumptionMain`. -/
theorem spectralDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) (ω : ℝ) :
    0 ≤ spectralDensity ε P ω := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hsum := summable_abs_autocovariance_of_assumptionMain hA
  rw [spectralDensity_eq_tsum_cos hsum ω]
  let F : ℕ → ℤ → ℝ := fun n h ↦
    if h.natAbs < n then
      (1 - (h.natAbs : ℝ) / (n : ℝ)) * (autocovariance ε P h * Real.cos ((h : ℝ) * ω))
    else 0
  have hdom : Tendsto (fun n : ℕ ↦ ∑' h : ℤ, F n h) atTop
      (nhds (∑' h : ℤ, autocovariance ε P h * Real.cos ((h : ℝ) * ω))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun h ↦ ?_)
      (Filter.Eventually.of_forall fun n h ↦ ?_)
    · have hdiv : Tendsto (fun n : ℕ ↦ (h.natAbs : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)
      have hlin : Tendsto
          (fun n : ℕ ↦ (1 - (h.natAbs : ℝ) / (n : ℝ)) *
            (autocovariance ε P h * Real.cos ((h : ℝ) * ω)))
          atTop (nhds (autocovariance ε P h * Real.cos ((h : ℝ) * ω))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const
          (autocovariance ε P h * Real.cos ((h : ℝ) * ω))
      refine hlin.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop h.natAbs] with n hn
      exact (ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim).symm
    · dsimp only [F]
      split_ifs with hlt
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hlt)
        have h1 : 0 ≤ 1 - (h.natAbs : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; exact Nat.cast_le.mpr hlt.le
        have h2 : 1 - (h.natAbs : ℝ) / (n : ℝ) ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1]
        have hc : |autocovariance ε P h| * |Real.cos ((h : ℝ) * ω)| ≤ |autocovariance ε P h| :=
          mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        exact le_trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h2) hc
      · simp
  refine ge_of_tendsto hdom ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Finset (Fin n × Fin n) := Finset.univ ×ˢ Finset.univ
  have htsum_eq : ∑' h : ℤ, F n h =
      (∑ p ∈ U, autocovariance ε P ((p.1 : ℤ) - p.2) *
          Real.cos (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * ω)) / (n : ℝ) := by
    have hfin : ∑' h : ℤ, F n h = ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), F n h := by
      refine tsum_eq_sum fun h hh ↦ ?_
      have hge : ¬ h.natAbs < n := by simp only [Finset.mem_Icc] at hh; omega
      exact ite_eq_right_iff.mpr fun hc ↦ (hge hc).elim
    have hmaps : ∀ p ∈ U, (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := by
      intro p _; simp only [Finset.mem_Icc]; have := p.1.2; have := p.2.2; omega
    rw [hfin, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hlt : h.natAbs < n := by simp only [Finset.mem_Icc] at hh; omega
    dsimp only [F]
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
    have hcongr :
        (∑ p ∈ U.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = h),
            autocovariance ε P ((p.1 : ℤ) - p.2) *
              Real.cos (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * ω)) =
          ((n - h.natAbs : ℕ) : ℝ) * (autocovariance ε P h * Real.cos ((h : ℝ) * ω)) := by
      calc
        _ = ∑ _p ∈ U.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = h),
              (autocovariance ε P h * Real.cos ((h : ℝ) * ω)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have heq := (Finset.mem_filter.mp hp).2
            have heqR : ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = (h : ℝ) := by exact_mod_cast heq
            rw [heq, heqR]
        _ = ((n - h.natAbs : ℕ) : ℝ) * (autocovariance ε P h * Real.cos ((h : ℝ) * ω)) := by
            rw [Finset.sum_const, card_fin_sub_eq hlt.le, nsmul_eq_mul]
    rw [hcongr, Nat.cast_sub hlt.le, mul_div_right_comm, sub_div, div_self hn0.ne']
  rw [htsum_eq]
  apply div_nonneg _ hn0.le
  dsimp only [U]
  rw [Finset.sum_product]
  have h1 := hstat.sum_mul_autocovariance_sub_nonneg (fun i : Fin n ↦ (i : ℤ))
    (fun i : Fin n ↦ Real.cos ((i.1 : ℝ) * ω))
  have h2 := hstat.sum_mul_autocovariance_sub_nonneg (fun i : Fin n ↦ (i : ℤ))
    (fun i : Fin n ↦ Real.sin ((i.1 : ℝ) * ω))
  have hcomb :
      (∑ i : Fin n, ∑ j : Fin n,
          autocovariance ε P ((i : ℤ) - j) * Real.cos (((i : ℤ) - (j : ℤ) : ℝ) * ω)) =
        (∑ i : Fin n, ∑ j : Fin n,
            Real.cos ((i.1 : ℝ) * ω) * Real.cos ((j.1 : ℝ) * ω) *
              autocovariance ε P ((i : ℤ) - j)) +
          ∑ i : Fin n, ∑ j : Fin n,
            Real.sin ((i.1 : ℝ) * ω) * Real.sin ((j.1 : ℝ) * ω) *
              autocovariance ε P ((i : ℤ) - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul, Int.cast_natCast, Int.cast_natCast, Real.cos_sub]
    ring
  rw [hcomb]; linarith

private lemma integral_cos_int_mul (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * u) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hm hc).elim]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun u ↦ Real.sin ((m : ℝ) * u) / (m : ℝ)
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Real.cos ((m : ℝ) * u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x) (m : ℝ) u := by
        simpa using (hasDerivAt_id u).const_mul (m : ℝ)
      convert h1.sin.div_const (m : ℝ) using 1
      field_simp [hmR]
    have hint : IntervalIntegrable (fun u ↦ Real.cos ((m : ℝ) * u)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun u ↦ Real.cos ((m : ℝ) * u)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, zero_div, sub_self]

/-- Fourier-coefficient inversion `(2π)⁻¹ ∫_{-π}^{π} Re(e^{i k u} f(u)) du = ρ(k)` under
`AssumptionMain`. -/
theorem fourierCoeff_spectralDensity_of_assumptionMain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) (k : ℤ) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * (spectralDensity ε P u : ℂ)).re =
        autocovariance ε P k := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hsum := summable_abs_autocovariance_of_assumptionMain hA
  have hre : ∀ u : ℝ,
      (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) * (spectralDensity ε P u : ℂ)).re =
        ∑' h : ℤ, autocovariance ε P h * (Real.cos ((k : ℝ) * u) * Real.cos ((h : ℝ) * u)) := by
    intro u
    have hexp : Complex.I * (k : ℂ) * (u : ℂ) = (((k : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, mul_comm (Complex.exp _), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      spectralDensity_eq_tsum_cos hsum u, ← tsum_mul_right]
    exact tsum_congr fun h ↦ by ring
  simp_rw [hre]
  let G : ℤ → C(ℝ, ℝ) := fun h ↦
    ⟨fun u ↦ autocovariance ε P h * (Real.cos ((k : ℝ) * u) * Real.cos ((h : ℝ) * u)),
     by fun_prop⟩
  have hG_sum : Summable fun h : ℤ ↦
      ‖(G h).restrict (⟨Set.uIcc (-Real.pi) Real.pi, isCompact_uIcc⟩ :
        TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hsum
    refine ContinuousMap.norm_le _ (abs_nonneg _) |>.mpr fun x ↦ ?_
    change |autocovariance ε P h * (Real.cos ((k : ℝ) * x.1) * Real.cos ((h : ℝ) * x.1))| ≤
      |autocovariance ε P h|
    rw [abs_mul, abs_mul]
    have hc : |Real.cos ((k : ℝ) * x.1)| * |Real.cos ((h : ℝ) * x.1)| ≤ 1 := by
      simpa only [mul_one] using
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  have hswap := (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := -Real.pi) (b := Real.pi) hG_sum).symm
  change (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ∑' h : ℤ, G h u = _
  rw [hswap]
  have hterm : ∀ h : ℤ,
      (∫ u in (-Real.pi)..Real.pi, G h u) =
        (if h = k then Real.pi * autocovariance ε P h else 0) +
          (if h = -k then Real.pi * autocovariance ε P h else 0) := by
    intro h
    have hprod : ∀ u : ℝ,
        G h u = (autocovariance ε P h / 2) * Real.cos (((k - h : ℤ) : ℝ) * u) +
          (autocovariance ε P h / 2) * Real.cos (((k + h : ℤ) : ℝ) * u) := fun u ↦ by
      change autocovariance ε P h * (Real.cos ((k : ℝ) * u) * Real.cos ((h : ℝ) * u)) = _
      have h1 : (((k - h : ℤ) : ℝ) * u) = (k : ℝ) * u - (h : ℝ) * u := by push_cast; ring
      have h2 : (((k + h : ℤ) : ℝ) * u) = (k : ℝ) * u + (h : ℝ) * u := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    simp_rw [hprod]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul (k - h), integral_cos_int_mul (k + h)]
    have hk1 : (k - h = 0) ↔ (h = k) := by omega
    have hk2 : (k + h = 0) ↔ (h = -k) := by omega
    simp only [hk1, hk2]; split_ifs <;> ring
  simp_rw [hterm]
  have hs1 : Summable fun h : ℤ ↦ if h = k then Real.pi * autocovariance ε P h else 0 :=
    summable_of_ne_finset_zero (s := {k}) fun h hh ↦
      ite_eq_right_iff.mpr fun hc ↦ (Finset.mem_singleton.not.mp hh hc).elim
  have hs2 : Summable fun h : ℤ ↦ if h = -k then Real.pi * autocovariance ε P h else 0 :=
    summable_of_ne_finset_zero (s := {-k}) fun h hh ↦
      ite_eq_right_iff.mpr fun hc ↦ (Finset.mem_singleton.not.mp hh hc).elim
  rw [Summable.tsum_add hs1 hs2, tsum_ite_eq, tsum_ite_eq, hstat.autocovariance_neg]
  field_simp [Real.pi_ne_zero]; ring

/-- The Toeplitz matrix `T_n(f)` of `spectralDensity ε P` equals the `n × n` error autocovariance
matrix `(ρ(i - j))_{i, j}`. -/
theorem realToeplitzSymbol_spectralDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} (hA : AssumptionMain P ε d τ γ β) (n : ℕ) :
    Matrix.realToeplitzSymbol n (spectralDensity ε P) =
      Matrix.of fun i j : Fin n ↦ autocovariance ε P ((i : ℤ) - j) := by
  ext i j
  rw [Matrix.realToeplitzSymbol_apply, Matrix.of_apply]
  have hcos : (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      spectralDensity ε P θ * Real.cos (((i : ℝ) - (j : ℝ)) * θ) =
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (((i : ℤ) - j : ℤ) : ℂ) * (u : ℂ)) *
          (spectralDensity ε P u : ℂ)).re := by
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : Complex.I * (((i : ℤ) - j : ℤ) : ℂ) * (u : ℂ) =
        ((((i : ℝ) - (j : ℝ)) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos, fourierCoeff_spectralDensity_of_assumptionMain hA ((i : ℤ) - j)]

/-! ### 2. Conditional Expectation, Bias-Variance Decomposition, and Matrix Trace Identities -/

private lemma trendEst_add (n : ℕ) (ν d : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    trendEst n ν d (x + y) = trendEst n ν d x + trendEst n ν d y := by
  ext t; simp [trendEst_ofLp, Matrix.mulVec_add]

private lemma memLp_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (S : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ S, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ S, f i ω) 2 P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (S : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} (S : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ S, f i ω ∂P) = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (∫ ω, ∑ i ∈ insert a s, f i ω ∂P) =
        ∫ ω, (f a ω + ∑ i ∈ s, f i ω) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Finset.sum_insert ha)
    rw [hcongr, integral_add (hf a (Finset.mem_insert_self a s)) hs,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_toLp_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Ω → Fin n → ℝ} (hf : Measurable f) :
    Measurable fun ω ↦ (WithLp.toLp 2 (f ω) : EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp hf

private lemma measurable_trendMap (n : ℕ) (d : ℝ) :
    Measurable fun p : (Fin (Nat.ceil d) → ℝ) × (Fin n → ℝ) ↦
      mu1Term n d p.1 + fracOp d p.2 := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp_rw [Pi.add_apply, mu1Term_apply, fracOp_apply]
  refine Measurable.add
    (Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply _).comp measurable_fst).mul_const _)
    (Finset.measurable_sum _ fun s _ ↦ ?_)
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte]; exact ((measurable_pi_apply s).comp measurable_snd).const_mul _
  · simp only [hst, ↓reduceIte]; exact measurable_const

private lemma measurable_trendVec {Ω : Type*} [MeasurableSpace Ω] {d : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} {n : ℕ}
    (hγ : ∀ t : Fin n, Measurable (γ n t)) (hβ : ∀ j : Fin (Nat.ceil d), Measurable (β n j)) :
    Measurable (trendVec d γ β n) := by
  rw [funext (trendVec_def d γ β n)]
  exact (measurable_toLp_two (measurable_trendMap n d)).comp
    ((measurable_pi_iff.mpr hβ).prodMk (measurable_pi_iff.mpr hγ))

private lemma memLp_two_euclidean_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ t : Fin n, MemLp (fun ω ↦ (X ω).ofLp t) 2 P) :
    MemLp X 2 P := by
  let eL := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have heq : X = fun ω ↦ ∑ t : Fin n, ((X ω).ofLp t) • eL (Pi.single t (1 : ℝ)) := by
    ext ω s
    simp [eL, Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact memLp_sum_finset Finset.univ fun t _ ↦
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (eL (Pi.single t (1 : ℝ)))).comp_memLp' (hX t)

private lemma memLp_ofLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (t : Fin n) :
    MemLp (fun ω ↦ (X ω).ofLp t) 2 P := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj t).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  exact L.comp_memLp' hX

private lemma memLp_trendVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ} {n : ℕ}
    (hγ : ∀ t : Fin n, MemLp (γ n t) 2 P)
    (hβ : ∀ j : Fin (Nat.ceil d), MemLp (β n j) 2 P) :
    MemLp (trendVec d γ β n) 2 P := by
  refine memLp_two_euclidean_of_coord fun t ↦ ?_
  simp only [trendVec_ofLp, Pi.add_apply, mu1Term_apply, fracOp_apply]
  refine MemLp.add (memLp_sum_finset _ fun j _ ↦ (hβ _).mul_const _)
    (memLp_sum_finset _ fun s _ ↦ ?_)
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte]; exact (hγ s).const_mul _
  · simp only [hst, ↓reduceIte]; exact MemLp.zero

private lemma memLp_obsNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℤ → Ω → ℝ}
    (hstat : IsWeaklyStationary ε P) (n : ℕ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)) 2 P :=
  memLp_two_euclidean_of_coord fun t ↦ hstat.memLp ((t : ℤ) + 1)

private def trendEstCLM (n : ℕ) (ν d : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (hatMatrix n ν d).toEuclideanLin.toContinuousLinearMap

private lemma trendEst_eq_clm (n : ℕ) (ν d : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    trendEst n ν d x = trendEstCLM n ν d x := by
  ext t; rw [trendEst_ofLp]; rfl

private lemma memLp_trendEst_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (ν d : ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ trendEst n ν d (X ω)) 2 P := by
  have heq : (fun ω ↦ trendEst n ν d (X ω)) = fun ω ↦ trendEstCLM n ν d (X ω) :=
    funext fun ω ↦ trendEst_eq_clm n ν d (X ω)
  rw [heq]
  exact (trendEstCLM n ν d).comp_memLp' hX

/-- Almost-sure identity `E[μ̂ | μ] =ᵐ[P] H_{ν,d} μ` under `AssumptionMain` (`2 ≤ n`). -/
theorem condMeanEst_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {n : ℕ} (hn : 2 ≤ n) (ν : ℝ) :
    condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d =ᵐ[P]
      fun ω ↦ trendEst n ν d (trendVec d γ β n ω) := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hε_meas := (assumptionMain_iff.mp hA).2.2.2.1
  have hε_mean := (assumptionMain_iff.mp hA).2.2.2.2.1
  obtain ⟨hγ_meas, hγ_L2, _, _, _, _, hβ_meas, hβ_L2, hind⟩ :=
    (assumptionMain_iff.mp hA).2.2.2.2.2.2.2.1 n hn
  let μn := trendVec d γ β n
  let en : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)
  have hμ_meas : Measurable μn := measurable_trendVec hγ_meas hβ_meas
  have hmμ : MeasurableSpace.comap μn inferInstance ≤ mΩ := hμ_meas.comap_le
  have hfin_trim : IsFiniteMeasure (P.trim hmμ) := isFiniteMeasure_trim hmμ
  have hT_cont : Continuous (trendEst n ν d) := by
    rw [funext (trendEst_eq_clm n ν d)]; exact (trendEstCLM n ν d).continuous
  have hTμ_int : Integrable (fun ω ↦ trendEst n ν d (μn ω)) P :=
    (memLp_trendEst_comp ν d (memLp_trendVec hγ_L2 hβ_L2)).integrable one_le_two
  have hTe_int : Integrable (fun ω ↦ trendEst n ν d (en ω)) P :=
    (memLp_trendEst_comp ν d (memLp_obsNoise hstat n)).integrable one_le_two
  have hsum_fn : (fun ω ↦ trendEst n ν d (obsVec ε (trendVec d γ β) n ω)) =
      (fun ω ↦ trendEst n ν d (μn ω)) + fun ω ↦ trendEst n ν d (en ω) := by
    ext ω t; rw [obsVec_def, trendEst_add, Pi.add_apply]
  rw [condMeanEst_def, hsum_fn]
  have hadd := MeasureTheory.condExp_add hTμ_int hTe_int (MeasurableSpace.comap μn inferInstance)
  have hTμ_sm : StronglyMeasurable[MeasurableSpace.comap μn inferInstance]
      (fun ω ↦ trendEst n ν d (μn ω)) :=
    hT_cont.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hfirst : P[fun ω ↦ trendEst n ν d (μn ω) | MeasurableSpace.comap μn inferInstance] =
      fun ω ↦ trendEst n ν d (μn ω) :=
    MeasureTheory.condExp_of_stronglyMeasurable hmμ hTμ_sm hTμ_int
  let G₁ : (Fin (Nat.ceil d) → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 (mu1Term n d p.1 + fracOp d p.2)
  let G₂ : (ℤ → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ trendEst n ν d (WithLp.toLp 2 fun t : Fin n ↦ x ((t : ℤ) + 1))
  have hG₁_meas : Measurable G₁ := measurable_toLp_two (measurable_trendMap n d)
  have hG₂_meas : Measurable G₂ :=
    hT_cont.measurable.comp (measurable_toLp_two
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply ((t : ℤ) + 1)))
  have hZ_eq : (fun ω ↦ trendEst n ν d (en ω)) = G₂ ∘ fun ω (t : ℤ) ↦ ε t ω := rfl
  have hμ_eq : μn = G₁ ∘ fun ω ↦ (fun j ↦ β n j ω, fun t ↦ γ n t ω) := by
    ext ω t; simp [μn, G₁, trendVec_ofLp]
  have hind_Zμ : IndepFun (fun ω ↦ trendEst n ν d (en ω)) μn P := by
    rw [hZ_eq, hμ_eq]; exact hind.symm.comp hG₂_meas hG₁_meas
  have hZ_meas : Measurable (fun ω ↦ trendEst n ν d (en ω)) :=
    hG₂_meas.comp (measurable_pi_iff.mpr hε_meas)
  have hmZ : MeasurableSpace.comap (fun ω ↦ trendEst n ν d (en ω)) inferInstance ≤ mΩ :=
    hZ_meas.comap_le
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω ↦ trendEst n ν d (en ω)) inferInstance] (fun ω ↦ trendEst n ν d (en ω)) :=
    stronglyMeasurable_iff_measurable.mpr (measurable_iff_comap_le.mpr le_rfl)
  have hsecond_ae :
      P[fun ω ↦ trendEst n ν d (en ω) | MeasurableSpace.comap μn inferInstance] =ᵐ[P]
        fun _ ↦ ∫ ω, trendEst n ν d (en ω) ∂P :=
    MeasureTheory.condExp_indep_eq hmZ hmμ hZ_sm hind_Zμ
  have hint_zero : ∫ ω, trendEst n ν d (en ω) ∂P = 0 := by
    ext t
    have hproj := (EuclideanSpace.proj t).integral_comp_comm hTe_int
    change (EuclideanSpace.proj t) (∫ ω, trendEst n ν d (en ω) ∂P) = 0
    rw [← hproj]
    have hexp : (fun ω ↦ (EuclideanSpace.proj t) (trendEst n ν d (en ω))) =
        fun ω ↦ ∑ j : Fin n, hatMatrix n ν d t j * ε ((j : ℤ) + 1) ω := by
      ext ω; simp [EuclideanSpace.proj, trendEst_ofLp, en, Matrix.mulVec, dotProduct]
    rw [hexp, integral_sum_finset Finset.univ (fun j ω ↦ hatMatrix n ν d t j * ε ((j : ℤ) + 1) ω)
      fun j _ ↦ ((hstat.memLp ((j : ℤ) + 1)).const_mul _).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hε_mean ((j : ℤ) + 1), mul_zero]
  filter_upwards [hadd, hsecond_ae] with ω h1 h2
  rw [h1, hfirst, Pi.add_apply, h2, hint_zero, add_zero]

/-- Orthogonal bias-variance decomposition `mseAvg = biasSqAvg + varAvg` under
`AssumptionMain`. -/
theorem mseAvg_eq_biasSqAvg_add_varAvg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {n : ℕ} (hn : 2 ≤ n) (ν : ℝ) :
    mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d =
      biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d +
        varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hε_mean := (assumptionMain_iff.mp hA).2.2.2.2.1
  obtain ⟨_, hγ_L2, _, _, _, _, _, hβ_L2, hind⟩ :=
    (assumptionMain_iff.mp hA).2.2.2.2.2.2.2.1 n hn
  have hcond := condMeanEst_ae_eq hA hn ν
  let μn := trendVec d γ β n
  let en : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)
  let U : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ trendEst n ν d (μn ω) - μn ω
  let V : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ trendEst n ν d (en ω)
  have hU_L2 : MemLp U 2 P :=
    (memLp_trendEst_comp ν d (memLp_trendVec hγ_L2 hβ_L2)).sub (memLp_trendVec hγ_L2 hβ_L2)
  have hV_L2 : MemLp V 2 P := memLp_trendEst_comp ν d (memLp_obsNoise hstat n)
  have hbias_eq : ∫ ω, ‖condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω -
        μn ω‖ ^ 2 ∂P = ∫ ω, ‖U ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_; filter_upwards [hcond] with ω hω; rw [hω]
  have hvar_eq : ∫ ω, ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) -
        condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω‖ ^ 2 ∂P =
      ∫ ω, ‖V ω‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hcond] with ω hω; rw [hω, obsVec_def, trendEst_add, add_sub_cancel_left]
  have hmse_eq : ∫ ω, ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) - μn ω‖ ^ 2 ∂P =
      ∫ ω, (‖U ω‖ ^ 2 + 2 * inner ℝ (U ω) (V ω) + ‖V ω‖ ^ 2) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsplit : trendEst n ν d (obsVec ε (trendVec d γ β) n ω) - μn ω = U ω + V ω := by
      dsimp only [U, V, μn]; rw [obsVec_def, trendEst_add]; abel
    dsimp only
    rw [hsplit, norm_add_sq_real]
  have hexp_inner : (fun ω ↦ inner ℝ (U ω) (V ω)) =
      fun ω ↦ ∑ t : Fin n, (U ω).ofLp t * (V ω).ofLp t := by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hinner_zero : ∫ ω, inner ℝ (U ω) (V ω) ∂P = 0 := by
    rw [hexp_inner, integral_sum_finset Finset.univ (fun t ω ↦ (U ω).ofLp t * (V ω).ofLp t)
      fun t _ ↦ (memLp_ofLp_coord hU_L2 t).integrable_mul (memLp_ofLp_coord hV_L2 t)]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    let F₁ : (Fin (Nat.ceil d) → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      (hatMatrix n ν d *ᵥ (mu1Term n d p.1 + fracOp d p.2)) t -
        (mu1Term n d p.1 + fracOp d p.2) t
    let F₂ : (ℤ → ℝ) → ℝ := fun x ↦
      (hatMatrix n ν d *ᵥ fun s : Fin n ↦ x ((s : ℤ) + 1)) t
    have hm : ∀ k : Fin n, Measurable fun p : (Fin (Nat.ceil d) → ℝ) × (Fin n → ℝ) ↦
        (mu1Term n d p.1 + fracOp d p.2) k :=
      fun k ↦ (measurable_pi_apply k).comp (measurable_trendMap n d)
    have hF₁_meas : Measurable F₁ := by
      simp only [F₁, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum _ fun k _ ↦ (hm k).const_mul _).sub (hm t)
    have hF₂_meas : Measurable F₂ := by
      simp only [F₂, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun s _ ↦
        (measurable_pi_apply ((s : ℤ) + 1)).const_mul _
    have hU_eq : (fun ω ↦ (U ω).ofLp t) =
        F₁ ∘ fun ω ↦ (fun j ↦ β n j ω, fun s ↦ γ n s ω) := by
      ext ω; simp [U, μn, F₁, trendEst_ofLp, trendVec_ofLp]
    have hV_eq : (fun ω ↦ (V ω).ofLp t) = F₂ ∘ fun ω (s : ℤ) ↦ ε s ω := by
      ext ω; simp [V, en, F₂, trendEst_ofLp]
    have hind_t : IndepFun (fun ω ↦ (U ω).ofLp t) (fun ω ↦ (V ω).ofLp t) P := by
      rw [hU_eq, hV_eq]; exact hind.comp hF₁_meas hF₂_meas
    have hmul_eq := hind_t.integral_mul_eq_mul_integral
      (memLp_ofLp_coord hU_L2 t).aestronglyMeasurable
      (memLp_ofLp_coord hV_L2 t).aestronglyMeasurable
    change ∫ ω, ((fun ω' ↦ (U ω').ofLp t) * (fun ω' ↦ (V ω').ofLp t)) ω ∂P = 0
    rw [hmul_eq]
    have hV_zero : ∫ ω, (V ω).ofLp t ∂P = 0 := by
      have hv : (fun ω ↦ (V ω).ofLp t) =
          fun ω ↦ ∑ j : Fin n, hatMatrix n ν d t j * ε ((j : ℤ) + 1) ω := by
        ext ω; simp [V, en, trendEst_ofLp, Matrix.mulVec, dotProduct]
      rw [hv, integral_sum_finset Finset.univ
        (fun j ω ↦ hatMatrix n ν d t j * ε ((j : ℤ) + 1) ω) fun j _ ↦
          ((hstat.memLp ((j : ℤ) + 1)).const_mul _).integrable one_le_two]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, hε_mean ((j : ℤ) + 1), mul_zero]
    rw [hV_zero, mul_zero]
  have hintU : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := hU_L2.integrable_norm_pow (by norm_num)
  have hintV : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := hV_L2.integrable_norm_pow (by norm_num)
  have hintUV : Integrable (fun ω ↦ inner ℝ (U ω) (V ω)) P := by
    rw [hexp_inner]
    exact integrable_sum_finset Finset.univ fun t _ ↦
      (memLp_ofLp_coord hU_L2 t).integrable_mul (memLp_ofLp_coord hV_L2 t)
  have h1 := integral_add (hintU.add (hintUV.const_mul 2)) hintV
  have h2 := integral_add hintU (hintUV.const_mul 2)
  dsimp only [Pi.add_apply] at h1 h2
  rw [mseAvg_def, biasSqAvg_def, varAvg_def, hbias_eq, hvar_eq, hmse_eq,
    h1, h2, integral_const_mul, hinner_zero, mul_zero, add_zero, add_div]

private lemma integral_mul_eq_cov_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hmX : ∫ ω, X ω ∂P = 0) (hmY : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, X ω * Y ω ∂P = cov[X, Y; P] := by
  rw [covariance_eq_sub hX hY, hmX, hmY, mul_zero, sub_zero]; rfl

/-- Exact matrix-trace identity `E‖μ̂ - μ̄‖₂² = tr(H_{ν,d}² T_n(f))` under `AssumptionMain`. -/
theorem var_unnormalized_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {n : ℕ} (hn : 2 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ ω, ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) -
        condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω‖ ^ 2 ∂P =
      ((hatMatrix n ν d) ^ 2 * Matrix.realToeplitzSymbol n (spectralDensity ε P)).trace := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hε_mean := (assumptionMain_iff.mp hA).2.2.2.2.1
  have hcond := condMeanEst_ae_eq hA hn ν
  let H := hatMatrix n ν d
  have hH_symm : Hᵀ = H := isSymm_hatMatrix n hν d
  have hae :
      (fun ω ↦ ‖trendEst n ν d (obsVec ε (trendVec d γ β) n ω) -
          condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          H t i * H t j * (ε ((i : ℤ) + 1) ω * ε ((j : ℤ) + 1) ω) := by
    filter_upwards [hcond] with ω hω
    rw [hω, obsVec_def, trendEst_add, add_sub_cancel_left, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [trendEst_ofLp, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae, integral_sum_finset Finset.univ
    (fun t ω ↦ ∑ i : Fin n, ∑ j : Fin n,
      H t i * H t j * (ε ((i : ℤ) + 1) ω * ε ((j : ℤ) + 1) ω))
    fun t _ ↦ integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
      (((hstat.memLp _).integrable_mul (hstat.memLp _)).const_mul _)]
  have hstep : ∀ t : Fin n,
      (∫ ω, ∑ i : Fin n, ∑ j : Fin n,
          H t i * H t j * (ε ((i : ℤ) + 1) ω * ε ((j : ℤ) + 1) ω) ∂P) =
        ∑ i : Fin n, ∑ j : Fin n,
          H t i * H t j * autocovariance ε P ((j : ℤ) - i) := fun t ↦ by
    rw [integral_sum_finset Finset.univ
      (fun i ω ↦ ∑ j : Fin n, H t i * H t j * (ε ((i : ℤ) + 1) ω * ε ((j : ℤ) + 1) ω))
      fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        (((hstat.memLp _).integrable_mul (hstat.memLp _)).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset Finset.univ
      (fun j ω ↦ H t i * H t j * (ε ((i : ℤ) + 1) ω * ε ((j : ℤ) + 1) ω))
      fun j _ ↦ (((hstat.memLp _).integrable_mul (hstat.memLp _)).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_mul_eq_cov_of_mean_zero (hstat.memLp _) (hstat.memLp _) (hε_mean _) (hε_mean _),
      hstat.cov_eq_autocovariance, show ((i : ℤ) + 1) - ((j : ℤ) + 1) = (i : ℤ) - j by omega,
      hstat.autocovariance_sub_comm]
  simp_rw [hstep]
  rw [realToeplitzSymbol_spectralDensity_eq hA n, Matrix.trace]
  simp only [Matrix.diag_apply, sq, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hti : H t i = H i t := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hH_symm i) t
  rw [hti]

/-- Exact matrix-trace identity `E‖μ̄ - μ‖₂² = σ_γ²(d, n) ν tr(H_{ν,d}² (ν Ū_d))` under
`AssumptionMain`. -/
theorem bias_unnormalized_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {n : ℕ} (hn : 2 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ ω, ‖condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω -
        trendVec d γ β n ω‖ ^ 2 ∂P =
      sigmaGammaSq d τ n * ν *
        ((hatMatrix n ν d) ^ 2 * (ν • ((Sbar n d)ᵀ * Sbar n d))).trace := by
  obtain ⟨_, hγ_L2, hγ_mean, hγ_var, hγ_indep, _, _, _, _⟩ :=
    (assumptionMain_iff.mp hA).2.2.2.2.2.2.2.1 n hn
  have hcond := condMeanEst_ae_eq hA hn ν
  let H := hatMatrix n ν d
  let M : Matrix (Fin n) (Fin n) ℝ := (H * (Sbar n d)ᵀ) * (Sbar n d * fracMatrix n d)
  have hae :
      (fun ω ↦ ‖condMeanEst P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d ω -
          trendVec d γ β n ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ν ^ 2 * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          M k i * M k j * (γ n i ω * γ n j ω) := by
    filter_upwards [hcond] with ω hω
    rw [hω, EuclideanSpace.norm_sq_eq]
    have hvec :
        (trendEst n ν d (trendVec d γ β n ω) - trendVec d γ β n ω).ofLp =
          -(ν • (M *ᵥ fun t ↦ γ n t ω)) := by
      rw [WithLp.ofLp_sub, trendEst_ofLp, trendVec_ofLp,
        hatMatrix_mulVec_trend_sub hν d, Matrix.mulVec_mulVec]
    have hsum :
        (∑ k : Fin n, ‖(trendEst n ν d (trendVec d γ β n ω) - trendVec d γ β n ω).ofLp k‖ ^ 2) =
          ∑ k : Fin n, ν ^ 2 * (M *ᵥ fun t ↦ γ n t ω) k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congr_fun hvec k
      rw [Real.norm_eq_abs, sq_abs]
      change ((trendEst n ν d (trendVec d γ β n ω) - trendVec d γ β n ω).ofLp k) ^ 2 = _
      rw [hk, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sum_finset Finset.univ
      (fun k ω ↦ ∑ i : Fin n, ∑ j : Fin n, M k i * M k j * (γ n i ω * γ n j ω))
      fun k _ ↦ integrable_sum_finset _ fun i _ ↦
        integrable_sum_finset _ fun j _ ↦ (((hγ_L2 i).integrable_mul (hγ_L2 j)).const_mul _)]
  have hγ_prod : ∀ i j : Fin n,
      ∫ ω, γ n i ω * γ n j ω ∂P = if i = j then sigmaGammaSq d τ n else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, ← hγ_var i,
        variance_of_integral_eq_zero (hγ_L2 i).aemeasurable (hγ_mean i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hij hc).elim]
      have hmul := (hγ_indep.indepFun hij).integral_mul_eq_mul_integral
        (hγ_L2 i).aestronglyMeasurable (hγ_L2 j).aestronglyMeasurable
      change ∫ ω, (γ n i * γ n j) ω ∂P = 0
      rw [hmul, hγ_mean i, zero_mul]
  have hrow : ∀ k : Fin n,
      (∫ ω, ∑ i : Fin n, ∑ j : Fin n, M k i * M k j * (γ n i ω * γ n j ω) ∂P) =
        sigmaGammaSq d τ n * (M * Mᵀ) k k := fun k ↦ by
    rw [integral_sum_finset Finset.univ
      (fun i ω ↦ ∑ j : Fin n, M k i * M k j * (γ n i ω * γ n j ω))
      fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        (((hγ_L2 i).integrable_mul (hγ_L2 j)).const_mul _)]
    have hinner : ∀ i : Fin n,
        (∫ ω, ∑ j : Fin n, M k i * M k j * (γ n i ω * γ n j ω) ∂P) =
          sigmaGammaSq d τ n * (M k i * M k i) := fun i ↦ by
      rw [integral_sum_finset Finset.univ
        (fun j ω ↦ M k i * M k j * (γ n i ω * γ n j ω))
        fun j _ ↦ (((hγ_L2 i).integrable_mul (hγ_L2 j)).const_mul _)]
      have hj_eq : ∀ j : Fin n,
          ∫ ω, M k i * M k j * (γ n i ω * γ n j ω) ∂P =
            if j = i then M k i * M k i * sigmaGammaSq d τ n else 0 := fun j ↦ by
        rw [integral_const_mul, hγ_prod i j]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := fun h ↦ hji h.symm; simp [hji, hij]
      simp_rw [hj_eq]; rw [Finset.sum_ite_eq' Finset.univ i]; simp [mul_comm]
    simp_rw [hinner]; rw [← Finset.mul_sum, Matrix.mul_apply]; rfl
  simp_rw [hrow]; rw [← Finset.mul_sum]
  have hMMT : M * Mᵀ = H * ((Sbar n d)ᵀ * Sbar n d) * H := by
    have hH_symm : Hᵀ = H := isSymm_hatMatrix n hν d
    have hMT : Mᵀ = (Sbar n d * fracMatrix n d)ᵀ * (Sbar n d * H) := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul H ((Sbar n d)ᵀ),
        Matrix.transpose_transpose, hH_symm]
    dsimp only [M]
    rw [hMT]
    calc
      H * (Sbar n d)ᵀ * (Sbar n d * fracMatrix n d) *
          ((Sbar n d * fracMatrix n d)ᵀ * (Sbar n d * H))
          = H * (Sbar n d)ᵀ *
              ((Sbar n d * fracMatrix n d) * (Sbar n d * fracMatrix n d)ᵀ) *
              (Sbar n d * H) := by simp only [Matrix.mul_assoc]
      _ = H * ((Sbar n d)ᵀ * Sbar n d) * H := by
          rw [Sbar_mul_fracMatrix_mul_transpose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr1 : (∑ k : Fin n, (M * Mᵀ) k k) = (M * Mᵀ).trace := rfl
  have htr2 : (M * Mᵀ).trace = (H ^ 2 * ((Sbar n d)ᵀ * Sbar n d)).trace := by
    rw [hMMT, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← sq]
  rw [htr1, htr2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

/-! ### 3. Innovation Variance `sigmaGammaSq` Regimes and Observation Noise Energy -/

/-- Strict positivity `0 < sigmaGammaSq d τ n` for every `d : ℝ`, `τ > 0`, and `n ≥ 2`. -/
theorem sigmaGammaSq_pos (d : ℝ) {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 2 ≤ n) :
    0 < sigmaGammaSq d τ n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [sigmaGammaSq_def]
  split_ifs with hd_half
  · exact div_pos hτ2 (Real.log_pos hn1)
  · have hne : 2 * d - 1 ≠ 0 := fun h ↦ hd_half (by linarith)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hrpow : (n : ℝ) ^ (2 * d - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 hneg
      exact div_pos hτ2 (div_pos_of_neg_of_neg (by linarith) hneg)
    · have hrpow : 1 < (n : ℝ) ^ (2 * d - 1) := Real.one_lt_rpow hn1 hpos
      exact div_pos hτ2 (div_pos (by linarith) hpos)

/-- Exact evaluation `sigmaGammaSq (1/2) τ n = τ² / log n` at the boundary order `d = 1/2`. -/
theorem sigmaGammaSq_half (τ : ℝ) (n : ℕ) :
    sigmaGammaSq (1 / 2) τ n = τ ^ 2 / Real.log n := by
  rw [sigmaGammaSq_def, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]

/-- `simp`-normal-form evaluation `sigmaGammaSq 2⁻¹ τ n = τ² / log n`. -/
@[simp]
theorem sigmaGammaSq_inv_two (τ : ℝ) (n : ℕ) :
    sigmaGammaSq 2⁻¹ τ n = τ ^ 2 / Real.log n := by
  simpa only [one_div] using sigmaGammaSq_half τ n

/-- Supercritical asymptotic scaling `sigmaGammaSq d τ n / (τ² (2d - 1) n^{-(2d - 1)}) → 1`
as `n → ∞` when `d > 1/2` and `τ > 0`. -/
theorem tendsto_sigmaGammaSq_div_of_half_lt {d τ : ℝ} (hd : 1 / 2 < d) (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ sigmaGammaSq d τ n / (τ ^ 2 * (2 * d - 1) * (n : ℝ) ^ (-(2 * d - 1))))
      atTop (nhds 1) := by
  have h2d : 0 < 2 * d - 1 := by linarith
  have hd_ne : d ≠ 1 / 2 := by linarith
  have hrpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * d - 1))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop h2d).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (1 - (n : ℝ) ^ (-(2 * d - 1)))) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-(2 * d - 1))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hrpow0
    rw [sub_zero] at hsub
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hsub one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hrpow_gt : 1 < (n : ℝ) ^ (2 * d - 1) := Real.one_lt_rpow hn1 h2d
  have hmul_rpow : (n : ℝ) ^ (2 * d - 1) * (n : ℝ) ^ (-(2 * d - 1)) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  have hsub_ne : (n : ℝ) ^ (2 * d - 1) - 1 ≠ 0 := by linarith
  have h1_sub_ne : 1 - (n : ℝ) ^ (-(2 * d - 1)) ≠ 0 := fun h0 ↦ by
    have h1 : (n : ℝ) ^ (-(2 * d - 1)) = 1 := by linarith
    rw [h1, mul_one] at hmul_rpow; linarith
  rw [sigmaGammaSq_def, ite_eq_right_iff.mpr fun hc ↦ (hd_ne hc).elim]
  field_simp [h2d.ne', hsub_ne, h1_sub_ne, hτ.ne', (Real.rpow_pos_of_pos hn_pos _).ne']
  linarith [hmul_rpow]

/-- Subcritical limit `sigmaGammaSq d τ n → τ² (1 - 2d)` as `n → ∞` when `d < 1/2`. -/
theorem tendsto_sigmaGammaSq_of_lt_half {d : ℝ} (hd : d < 1 / 2) (τ : ℝ) :
    Tendsto (fun n : ℕ ↦ sigmaGammaSq d τ n) atTop (nhds (τ ^ 2 * (1 - 2 * d))) := by
  have h12d : 0 < 1 - 2 * d := by linarith
  have hd_ne : d ≠ 1 / 2 := by linarith
  have hrpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * d - 1)) atTop (nhds 0) := by
    rw [show 2 * d - 1 = -(1 - 2 * d) by ring]
    exact (tendsto_rpow_neg_atTop h12d).comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (2 * d - 1) - 1) / (2 * d - 1)) atTop
      (nhds ((0 - 1) / (2 * d - 1))) :=
    (hrpow0.sub tendsto_const_nhds).div_const (2 * d - 1)
  have hden_ne : (0 - 1) / (2 * d - 1) ≠ 0 := div_ne_zero (by norm_num) (by linarith)
  have hquot := (tendsto_const_nhds (x := τ ^ 2)).div hden hden_ne
  rw [show τ ^ 2 / ((0 - 1) / (2 * d - 1)) = τ ^ 2 * (1 - 2 * d) by
    field_simp [show 2 * d - 1 ≠ 0 by linarith]; ring] at hquot
  refine hquot.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  change τ ^ 2 / (((n : ℝ) ^ (2 * d - 1) - 1) / (2 * d - 1)) = sigmaGammaSq d τ n
  rw [sigmaGammaSq_def, ite_eq_right_iff.mpr fun hc ↦ (hd_ne hc).elim]

/-- Expected squared Euclidean norm `E‖ε_{1:n}‖₂² = n ρ(0)` of the observation error vector. -/
theorem integral_obsNoise_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hstat : IsWeaklyStationary ε P)
    (hmean : ∀ t : ℤ, ∫ ω, ε t ω ∂P = 0) (n : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)‖ ^ 2 ∂P =
      (n : ℝ) * autocovariance ε P 0 := by
  have heq : (fun ω ↦ ‖WithLp.toLp 2 (fun t : Fin n ↦ ε ((t : ℤ) + 1) ω)‖ ^ 2) =
      fun ω ↦ ∑ t : Fin n, (ε ((t : ℤ) + 1) ω) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [heq, integral_sum_finset Finset.univ (fun (t : Fin n) ω ↦ (ε ((t : ℤ) + 1) ω) ^ 2)
    fun t _ ↦ (hstat.memLp ((t : ℤ) + 1)).integrable_sq]
  have hterm : ∀ t : Fin n, ∫ ω, (ε ((t : ℤ) + 1) ω) ^ 2 ∂P = autocovariance ε P 0 := fun t ↦ by
    rw [← variance_of_integral_eq_zero (hstat.memLp ((t : ℤ) + 1)).aemeasurable
      (hmean ((t : ℤ) + 1)), ← hstat.autocovariance_zero_eq_variance ((t : ℤ) + 1)]
  simp_rw [hterm]; simp

/-- Signal-to-noise ratio formula `snr P μ ε n = (∫ ‖μ n‖²) / (n ρ(0))` for zero-mean stationary
errors `ε`. -/
theorem snr_eq_div_mul_autocovariance_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    {ε : ℤ → Ω → ℝ} (hstat : IsWeaklyStationary ε P) (hmean : ∀ t : ℤ, ∫ ω, ε t ω ∂P = 0)
    (n : ℕ) :
    snr P μ ε n = (∫ ω, ‖μ n ω‖ ^ 2 ∂P) / ((n : ℝ) * autocovariance ε P 0) := by
  rw [snr_def, integral_obsNoise_norm_sq hstat hmean n]

/-! ### 4. Joint Intended-Domain Moving-Average Non-Vacuity Witness -/

private lemma autocovariance_maOneCoordProcess_of_two_le {h : ℕ} (hh : 2 ≤ h) :
    autocovariance maOneCoordProcess
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) (h : ℤ) = 0 := by
  have hwn := isWhiteNoise_rademacherCoordProcess
  have hL := hwn.memLp
  rw [autocovariance_apply]
  have heq1 : maOneCoordProcess (h : ℤ) =
      rademacherCoordProcess (h : ℤ) + rademacherCoordProcess ((h : ℤ) - 1) := by
    ext ω; simp [maOneCoordProcess_apply]
  have heq0 : maOneCoordProcess 0 =
      rademacherCoordProcess 0 + rademacherCoordProcess (-1) := by
    ext ω; simp [maOneCoordProcess_apply]
  rw [heq1, heq0,
    covariance_add_left (hL _) (hL _) ((hL 0).add (hL (-1))),
    covariance_add_right (hL _) (hL 0) (hL (-1)),
    covariance_add_right (hL _) (hL 0) (hL (-1)),
    hwn.cov_eq_zero (by omega), hwn.cov_eq_zero (by omega),
    hwn.cov_eq_zero (by omega), hwn.cov_eq_zero (by omega)]
  ring

/-- Joint intended-domain non-vacuity witness: for every `d > 0` and `τ > 0`, there exists a
nontrivial probability space `(Ω, mΩ, P)` carrying a non-white-noise moving-average `MA(1)` error
process `ε` (`spectralDensity ε P 0 = 4 > 0`), i.i.d. Rademacher-scaled innovations `γ`, and
strictly nonzero initial-condition coefficients `β` jointly satisfying `AssumptionMain`. -/
theorem exists_assumptionMain_maOne_witness {d τ : ℝ} (hd : 0 < d) (hτ : 0 < τ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ)
      (β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ σSq : ℝ, ¬ IsWhiteNoise ε σSq P) ∧
      (∀ n : ℕ, 2 ≤ n → ∃ j : Fin (Nat.ceil d), ¬ (β n j =ᵐ[P] 0)) ∧
      AssumptionMain P ε d τ γ β ∧
      spectralDensity ε P 0 = 4 ∧
      0 < spectralDensity ε P 0 := by
  let Ω₁ := ℤ → Bool
  let μ₁ : Measure Ω₁ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let Ω := Ω₁ × Ω₁
  let P : Measure Ω := μ₁.prod μ₁
  let ε : ℤ → Ω → ℝ := fun t ω ↦ maOneCoordProcess t ω.1
  let γ : (n : ℕ) → Fin n → Ω → ℝ := fun n t ω ↦
    Real.sqrt (sigmaGammaSq d τ n) * rademacherCoordProcess (t : ℤ) ω.2
  let M : ℕ → ℝ := fun n ↦
    1 + ∑ j : Fin (Nat.ceil d), ∑ t : Fin n, |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t|
  let β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ := fun n _ _ ↦ (M n)⁻¹
  have hmp_fst : MeasurePreserving (Prod.fst : Ω → Ω₁) P μ₁ := measurePreserving_fst
  have hmp_snd : MeasurePreserving (Prod.snd : Ω → Ω₁) P μ₁ := MeasureTheory.measurePreserving_snd
  have hint_fst : ∀ {f : Ω₁ → ℝ}, Measurable f → (∫ ω, f ω.1 ∂P) = ∫ x, f x ∂μ₁ :=
    fun hf ↦ by
      rw [← hmp_fst.map_eq, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hint_snd : ∀ {f : Ω₁ → ℝ}, Measurable f → (∫ ω, f ω.2 ∂P) = ∫ x, f x ∂μ₁ :=
    fun hf ↦ by
      rw [← hmp_snd.map_eq, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have hφ : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  have hrad_meas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦ by
    rw [rademacherCoordProcess_def]; exact hφ.comp (measurable_pi_apply t)
  have hma_meas : ∀ t : ℤ, Measurable (maOneCoordProcess t) := fun t ↦ by
    rw [maOneCoordProcess_def]; exact (hrad_meas t).add (hrad_meas (t - 1))
  have hε_meas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ (hma_meas t).comp measurable_fst
  have hε_L2 : ∀ t : ℤ, MemLp (ε t) 2 P :=
    fun t ↦ (isWeaklyStationary_maOneCoordProcess.memLp t).comp_measurePreserving hmp_fst
  have hcov_fst :
      ∀ t s : ℤ, cov[ε t, ε s; P] = cov[maOneCoordProcess t, maOneCoordProcess s; μ₁] :=
    fun t s ↦ by
      have hL1 := isWeaklyStationary_maOneCoordProcess.memLp
      rw [covariance_eq_sub (hε_L2 t) (hε_L2 s), covariance_eq_sub (hL1 t) (hL1 s)]
      have hprod : (∫ ω, (ε t * ε s) ω ∂P) =
          ∫ x, (maOneCoordProcess t * maOneCoordProcess s) x ∂μ₁ :=
        hint_fst (f := fun x ↦ maOneCoordProcess t x * maOneCoordProcess s x)
          ((hma_meas t).mul (hma_meas s))
      rw [hprod, hint_fst (hma_meas t), hint_fst (hma_meas s)]
  have hauto_eq : ∀ h : ℤ, autocovariance ε P h = autocovariance maOneCoordProcess μ₁ h :=
    fun h ↦ by simp only [autocovariance_apply, hcov_fst]
  have hε_mean : ∀ t : ℤ, ∫ ω, ε t ω ∂P = 0 := fun t ↦ by
    rw [hint_fst (hma_meas t), integral_maOneCoordProcess]
  have hstat : IsWeaklyStationary ε P := by
    rw [isWeaklyStationary_iff]
    refine ⟨hε_L2, fun t ↦ by rw [hε_mean t, hε_mean 0], fun t s ↦ ?_⟩
    rw [hcov_fst, hcov_fst, isWeaklyStationary_maOneCoordProcess.cov_eq]
  have hauto0 : autocovariance ε P 0 = 2 := by
    rw [hauto_eq 0, isWeaklyStationary_maOneCoordProcess.autocovariance_zero_eq_variance 0,
      variance_maOneCoordProcess]
  have hauto1 : autocovariance ε P 1 = 1 := by
    rw [hauto_eq 1, autocovariance_apply, cov_maOneCoordProcess_one_zero]
  have hnot_wn : ∀ σSq : ℝ, ¬ IsWhiteNoise ε σSq P := fun σSq hwn ↦ by
    have h0 := hwn.autocovariance_of_ne_zero one_ne_zero
    rw [hauto1] at h0; exact one_ne_zero h0
  have hdecay : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ h : ℕ, 1 ≤ h → |autocovariance ε P (h : ℤ)| ≤ C * (h : ℝ) ^ (-2 - δ) := by
    refine ⟨1, one_pos, 1, one_pos, fun h hh ↦ ?_⟩
    rcases eq_or_lt_of_le hh with rfl | hgt
    · rw [Nat.cast_one, hauto1]; norm_num
    · rw [hauto_eq, autocovariance_maOneCoordProcess_of_two_le hgt, abs_zero]
      exact mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg h) _)
  have hfst_snd : IndepFun (Prod.fst : Ω → Ω₁) (Prod.snd : Ω → Ω₁) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hpair : (fun p : Ω ↦ (p.1, p.2)) = id := rfl
    rw [hpair, Measure.map_id, hmp_fst.map_eq, hmp_snd.map_eq]
  have hM_ge : ∀ n : ℕ, 1 ≤ M n := fun n ↦ by
    dsimp [M]
    have hnn : 0 ≤ ∑ j : Fin (Nat.ceil d), ∑ t : Fin n,
        |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hβ_nz : ∀ n : ℕ, 2 ≤ n → ∃ j : Fin (Nat.ceil d), ¬ (β n j =ᵐ[P] 0) := fun n _ ↦ by
    refine ⟨⟨0, Nat.ceil_pos.mpr hd⟩, fun hae ↦ ?_⟩
    have hc : (M n)⁻¹ ≠ 0 := inv_ne_zero (by linarith [hM_ge n])
    have hempty : P {ω : Ω | β n ⟨0, Nat.ceil_pos.mpr hd⟩ ω ≠ 0} = 0 := ae_iff.mp hae
    have huniv : {ω : Ω | β n ⟨0, Nat.ceil_pos.mpr hd⟩ ω ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hc
    rw [huniv, measure_univ] at hempty
    exact one_ne_zero hempty
  have hA : AssumptionMain P ε d τ γ β := by
    rw [assumptionMain_iff]
    refine ⟨hd, hτ, hstat, hε_meas, hε_mean, by linarith [hauto0], hdecay, ?_, ?_⟩
    · intro n hn
      let c := Real.sqrt (sigmaGammaSq d τ n)
      have hc_sq : c ^ 2 = sigmaGammaSq d τ n := Real.sq_sqrt (sigmaGammaSq_pos d hτ hn).le
      have hwn_rad := isWhiteNoise_rademacherCoordProcess
      have hγ_m : ∀ t : Fin n, Measurable (γ n t) := fun t ↦
        ((hrad_meas (t : ℤ)).comp measurable_snd).const_mul c
      have hγ_L2 : ∀ t : Fin n, MemLp (γ n t) 2 P := fun t ↦
        ((hwn_rad.memLp (t : ℤ)).comp_measurePreserving hmp_snd).const_mul c
      have hγ_mean : ∀ t : Fin n, ∫ ω, γ n t ω ∂P = 0 := fun t ↦ by
        change ∫ ω, c * rademacherCoordProcess (t : ℤ) ω.2 ∂P = 0
        rw [integral_const_mul, hint_snd (hrad_meas (t : ℤ)),
          hwn_rad.integral_eq_zero (t : ℤ), mul_zero]
      have hγ_var : ∀ t : Fin n, Var[γ n t; P] = sigmaGammaSq d τ n := fun t ↦ by
        rw [variance_of_integral_eq_zero (hγ_L2 t).aemeasurable (hγ_mean t)]
        have hsq : ∀ ω : Ω, (γ n t ω) ^ 2 = sigmaGammaSq d τ n := fun ω ↦ by
          change (c * rademacherCoordProcess (t : ℤ) ω.2) ^ 2 = _
          rw [mul_pow, hc_sq, rademacherCoordProcess_apply]
          cases ω.2 (t : ℤ) <;> norm_num
        simp_rw [hsq]; simp
      have hγ_indep : iIndepFun (γ n) P := by
        let ψ : Bool → ℝ := fun b ↦ c * (if b then 1 else -1)
        have hψ : Measurable ψ := hφ.const_mul c
        have hi_μ₁ : iIndepFun (fun (i : ℤ) (ω₂ : Ω₁) ↦ ψ (ω₂ i)) μ₁ :=
          iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
            (X := fun _ : ℤ ↦ ψ) (fun _ ↦ hψ)
        have hi_fin : iIndepFun (fun (t : Fin n) (ω₂ : Ω₁) ↦ ψ (ω₂ (t : ℤ))) μ₁ :=
          hi_μ₁.precomp (fun a b hab ↦ Fin.ext (Int.ofNat.inj hab))
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi_fin ⊢
        intro S sets hsets
        have hγ_eq : ∀ i : Fin n,
            γ n i = (fun ω₂ : Ω₁ ↦ ψ (ω₂ (i : ℤ))) ∘ Prod.snd := fun i ↦ by
          ext ω; dsimp only [γ, ψ, c, Function.comp_apply]; rw [rademacherCoordProcess_apply]
        have hpre : ∀ i ∈ S, γ n i ⁻¹' sets i =
            Prod.snd ⁻¹' ((fun ω₂ : Ω₁ ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) := fun i _ ↦ by
          rw [hγ_eq i, Set.preimage_comp]
        have hinter : (⋂ i ∈ S, γ n i ⁻¹' sets i) =
            Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω₂ : Ω₁ ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage]; exact forall₂_congr fun i _ ↦
            by simp only [hγ_eq i, Function.comp_apply]
        have hm_set : ∀ i ∈ S, MeasurableSet ((fun ω₂ : Ω₁ ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) :=
          fun i hi ↦ (hψ.comp (measurable_pi_apply (i : ℤ))) (hsets i hi)
        have hm_inter :
            MeasurableSet (⋂ i ∈ S, (fun ω₂ : Ω₁ ↦ ψ (ω₂ (i : ℤ))) ⁻¹' sets i) := by
          clear hsets hinter hpre
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s _ ih =>
            rw [Finset.set_biInter_insert]
            exact (hm_set a (Finset.mem_insert_self a s)).inter
              (ih fun i hi ↦ hm_set i (Finset.mem_insert_of_mem hi))
        rw [hinter, hmp_snd.measure_preimage hm_inter.nullMeasurableSet, hi_fin S hsets]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hpre i hi, hmp_snd.measure_preimage (hm_set i hi).nullMeasurableSet]
      have hγ_id : ∀ s t : Fin n, Measure.map (γ n s) P = Measure.map (γ n t) P := by
        intro s t
        let ψ : Bool → ℝ := fun b ↦ c * (if b then 1 else -1)
        have hψ : Measurable ψ := hφ.const_mul c
        have hmap : ∀ u : Fin n,
            Measure.map (γ n u) P = Measure.map ψ fairCoinMeasure := fun u ↦ by
          let ev : Ω₁ → Bool := Function.eval (u : ℤ)
          have hev : Measurable ev := measurable_pi_apply (u : ℤ)
          have heq : γ n u = (ψ ∘ ev) ∘ Prod.snd := by
            ext ω; dsimp only [γ, ψ, ev, c, Function.comp_apply]
            rw [rademacherCoordProcess_apply]
          rw [heq, ← Measure.map_map (hψ.comp hev) measurable_snd, hmp_snd.map_eq,
            ← Measure.map_map hψ hev]
          have : ∀ i : ℤ, IsProbabilityMeasure (Function.const ℤ fairCoinMeasure i) :=
            fun _ ↦ by dsimp only [Function.const_apply]; infer_instance
          have heval := Measure.infinitePi_map_eval (Function.const ℤ fairCoinMeasure) (u : ℤ)
          dsimp only [ev, μ₁]
          rw [heval, Function.const_apply]
        rw [hmap s, hmap t]
      have hind_n :
          IndepFun (fun ω ↦ (fun j ↦ β n j ω, fun t ↦ γ n t ω))
            (fun ω (t : ℤ) ↦ ε t ω) P := by
        let H₂ : Ω₁ → (Fin (Nat.ceil d) → ℝ) × (Fin n → ℝ) :=
          fun ω₂ ↦ (fun _ ↦ (M n)⁻¹, fun t ↦ c * rademacherCoordProcess (t : ℤ) ω₂)
        let H₁ : Ω₁ → (ℤ → ℝ) := fun ω₁ t ↦ maOneCoordProcess t ω₁
        have hH₂ : Measurable H₂ :=
          measurable_const.prodMk (measurable_pi_iff.mpr fun t ↦ (hrad_meas (t : ℤ)).const_mul c)
        exact hfst_snd.symm.comp hH₂ (measurable_pi_iff.mpr hma_meas)
      exact ⟨hγ_m, hγ_L2, hγ_mean, hγ_var, hγ_indep, hγ_id,
        fun _ ↦ measurable_const, fun _ ↦ memLp_const _, hind_n⟩
    · refine ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hterm_le : ∀ t : Fin n, (mu1Term n d (fun _ ↦ (M n)⁻¹) t) ^ 2 ≤ 1 := fun t ↦ by
        have habs : |mu1Term n d (fun _ ↦ (M n)⁻¹) t| ≤ 1 := by
          rw [mu1Term_apply]
          have hM_pos : 0 < M n := by linarith [hM_ge n]
          calc
            |∑ j : Fin (Nat.ceil d), (M n)⁻¹ * fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t|
                ≤ ∑ j : Fin (Nat.ceil d),
                    |(M n)⁻¹ * fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = (M n)⁻¹ * ∑ j : Fin (Nat.ceil d), |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t| := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
            _ ≤ (M n)⁻¹ * M n := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hM_pos).le
                have hle_sum :
                    (∑ j : Fin (Nat.ceil d), |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) t|) ≤
                      ∑ j : Fin (Nat.ceil d), ∑ s : Fin n,
                        |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) s| :=
                  Finset.sum_le_sum fun j _ ↦
                    Finset.single_le_sum
                      (f := fun s : Fin n ↦ |fracOp (d - 1 - (j : ℝ)) (fun _ ↦ 1) s|)
                      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
                dsimp [M]; linarith
            _ = 1 := inv_mul_cancel₀ hM_pos.ne'
        nlinarith [abs_le.mp habs]
      have hsum_le : ∑ t : Fin n, (mu1Term n d (fun _ ↦ (M n)⁻¹) t) ^ 2 ≤ (n : ℝ) := by
        calc
          ∑ t : Fin n, (mu1Term n d (fun _ ↦ (M n)⁻¹) t) ^ 2
              ≤ ∑ _t : Fin n, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ hterm_le t
          _ = (n : ℝ) := by simp
      simp only [β, integral_const, probReal_univ, one_smul]
      exact (div_le_one hn_pos).mpr hsum_le
  have hf0 : spectralDensity ε P 0 = 4 := by
    rw [spectralDensity_eq_add_two_tsum_cos hA 0, hauto0]
    have htsum : (∑' h : ℕ, autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * 0)) =
        1 := by
      have h0 : ∀ h : ℕ,
          autocovariance ε P ((h : ℤ) + 1) * Real.cos (((h : ℕ) + 1 : ℝ) * 0) =
            if h = 0 then 1 else 0 := fun h ↦ by
        rw [mul_zero, Real.cos_zero, mul_one]
        rcases h with _ | k
        · simpa using hauto1
        · rw [ite_eq_right_iff.mpr fun hc ↦ (Nat.succ_ne_zero k hc).elim]
          have hcast : (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) := by omega
          rw [hcast, hauto_eq, autocovariance_maOneCoordProcess_of_two_le (by omega)]
      simp_rw [h0]; rw [tsum_ite_eq]
    rw [htsum]; norm_num
  exact ⟨Ω, inferInstance, P, ε, γ, β, inferInstance, hnot_wn, hβ_nz, hA, hf0, by linarith⟩

end Papers.arxiv_2609_06727

end

end
