module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.PseudoMinorization
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Occupation

/-!
# Known-Kernel Look-Ahead Estimators: Framework, Consistency, and i.i.d. Variance

Formalizes the foundational framework and stationary i.i.d. / consistency results of Section 2
(`sec-theory-known-kernel.tex`) and MSE/bias/variance definitions of Section 1
(`sec-introduction.tex`) in `arXiv:2610.04069v1`:

* **Uniform ergodicity** (`IsUniformlyErgodic`): geometric total-variation convergence uniform over
  initial probability distributions, equivalence with uniform pointwise convergence
  (`isUniformlyErgodic_iff_forall_dirac`), and two-way equivalence with multi-step Doeblin
  minorization on countable spaces (`IsUniformlyErgodic.exists_isDoeblinMinorized`,
  `isUniformlyErgodic_of_isDoeblinMinorized`).
* **Observation schemes**: `IsIidScheme` (i.i.d. `1`-indexed observations) and `IsMarkovScheme`
  (Markovian `1`-indexed observations `X₁ ~ μ`, `Xᵢ ~ μ P^{i-1}`).
* **Look-ahead estimators and global representation (Remark 2.1)**: `lookAheadContrib`,
  `empiricalMeasure`, `lookAheadEst`, `lookAheadFunEst`, and
  `lookAheadEst_eq_bind_empiricalMeasure`.
* **Bias, variance, MSE, and asymptotic MSE**: `pointwiseBias`, `pointwiseMSE`,
  `pointwiseMSE_eq_sq_bias_add_variance`, `totalSqBias`, `totalVariance`, `totalMSE`,
  `totalMSE_eq_totalSqBias_add_totalVariance`, and `asymptoticMSE` (`ℝ≥0∞`-valued `limsup`).
* **Proposition 2.1** (`prop:consistency-unbiasedness`): unbiasedness and pointwise almost-sure
  consistency under both `IsIidScheme X π Q` and `IsMarkovScheme X π P Q`.
* **Propositions 2.8 and 2.2** (`prop:variance-iid-functional`, `prop:variance-iid-pointwise`):
  exact variance formula and monotone decrease in `k` under `IsIidScheme X π Q`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Uniform Ergodicity and Doeblin Minorization Bridge -/

section UniformErgodicity

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A Markov kernel `P` on `𝒳` is **uniformly ergodic** with respect to a measure `π` if there
exist `C > 0` and `ρ ∈ [0, 1)` such that `tvDist ((P ^ n : Kernel 𝒳 𝒳) ∘ₘ μ) π ≤ C * ρ ^ n` for
every `n : ℕ` and every probability measure `μ` on `𝒳`. -/
def IsUniformlyErgodic (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) : Prop :=
  ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ],
      tvDist ((P ^ n : Kernel 𝒳 𝒳) ∘ₘ μ) π ≤ C * ρ ^ n

/-- Definitional unfolding of `IsUniformlyErgodic`. -/
theorem isUniformlyErgodic_def (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) :
    IsUniformlyErgodic P π =
      (∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ],
          tvDist ((P ^ n : Kernel 𝒳 𝒳) ∘ₘ μ) π ≤ C * ρ ^ n) := by rfl

/-- Characterization of `IsUniformlyErgodic`. -/
@[simp, grind =]
theorem isUniformlyErgodic_iff {P : Kernel 𝒳 𝒳} {π : Measure 𝒳} :
    IsUniformlyErgodic P π ↔
      ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (μ : Measure 𝒳) [IsProbabilityMeasure μ],
          tvDist ((P ^ n : Kernel 𝒳 𝒳) ∘ₘ μ) π ≤ C * ρ ^ n := by rfl

private lemma tsum_apply_singleton_univ {μ : Measure 𝒳}
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] :
    ∑' x : 𝒳, μ {x} = μ Set.univ := by
  have h : μ Set.univ = ∑' x : 𝒳, μ {x} := by
    conv_lhs => rw [← Measure.sum_smul_dirac μ]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun x ↦ by simp
  exact h.symm

private lemma summable_singleton_real {μ : Measure 𝒳} [IsFiniteMeasure μ]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] :
    Summable fun x : 𝒳 ↦ μ.real {x} := by
  have h := ENNReal.summable_toReal (f := fun x : 𝒳 ↦ μ {x})
    (by rw [tsum_apply_singleton_univ]; exact measure_ne_top μ univ)
  simpa only [Measure.real] using h

private lemma tsum_singleton_real_of_prob {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] :
    ∑' x : 𝒳, μ.real {x} = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x : 𝒳 ↦ measure_ne_top μ {x})
  rw [tsum_apply_singleton_univ, measure_univ, ENNReal.toReal_one] at h
  simpa only [Measure.real] using h.symm

private lemma tvDist_bind_le_sup_dirac
    (κ : Kernel 𝒳 𝒳) [IsMarkovKernel κ] (μ π : Measure 𝒳) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] {B : ℝ} (hB : 0 ≤ B) (hdirac : ∀ x : 𝒳, tvDist (κ x) π ≤ B) :
    tvDist (κ ∘ₘ μ) π ≤ B := by
  have hmass : (κ ∘ₘ μ) univ = π univ := by simp
  have h2 : tvDist (κ ∘ₘ μ) π / 2 ≤ B / 2 := by
    rw [tvDist_div_two_le_iff hmass (by linarith)]
    intro A hA
    have hbind : (κ ∘ₘ μ).real A = ∫ x, (κ x).real A ∂μ := by
      simpa only [Measure.bind] using
        Measure.bind_apply_real (μ := μ) κ.aemeasurable hA
          (.of_forall fun x ↦ measure_ne_top (κ x) A)
    have hconst : π.real A = ∫ _ : 𝒳, π.real A ∂μ := by
      simp [integral_const, probReal_univ]
    have hint_κ : Integrable (fun x ↦ (κ x).real A) μ :=
      Integrable.of_bound ((κ.measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    rw [hbind, hconst, ← integral_sub hint_κ (integrable_const _)]
    calc |∫ x, ((κ x).real A - π.real A) ∂μ|
        ≤ ∫ x, |(κ x).real A - π.real A| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : 𝒳, B / 2 ∂μ := by
        refine integral_mono (hint_κ.sub (integrable_const _)).abs (integrable_const _) fun x ↦ ?_
        refine (abs_measureReal_sub_le_tvDist_div_two (by simp) hA).trans ?_
        linarith [hdirac x]
      _ = B / 2 := by simp [probReal_univ]
  linarith

/-- Uniform ergodicity is equivalent to uniform geometric total-variation decay from all Dirac
initial states `x : 𝒳`. -/
theorem isUniformlyErgodic_iff_forall_dirac
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π] :
    IsUniformlyErgodic P π ↔
      ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n := by
  constructor
  · rintro ⟨C, hC, ρ, hρ0, hρ1, hbound⟩
    refine ⟨C, hC, ρ, hρ0, hρ1, fun n x ↦ ?_⟩
    simpa only [Measure.dirac_bind (P ^ n).measurable] using hbound n (Measure.dirac x)
  · rintro ⟨C, hC, ρ, hρ0, hρ1, hdirac⟩
    refine ⟨C, hC, ρ, hρ0, hρ1, fun n μ _ ↦ ?_⟩
    exact tvDist_bind_le_sup_dirac (P ^ n) μ π (mul_nonneg hC.le (pow_nonneg hρ0 n)) (hdirac n)

/-- On a countable space with measurable singletons, uniform ergodicity with respect to a
probability measure `π` implies multi-step global Doeblin minorization `IsDoeblinMinorized (P ^ n₀)`
with `0 < n₀` and `0 < ε`. -/
theorem IsUniformlyErgodic.exists_isDoeblinMinorized [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (h : IsUniformlyErgodic P π) :
    ∃ (n₀ : ℕ) (ε : ℝ) (ν : Measure 𝒳),
      0 < n₀ ∧ 0 < ε ∧ IsProbabilityMeasure ν ∧ IsDoeblinMinorized (P ^ n₀) ε ν := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := isUniformlyErgodic_iff_forall_dirac.mp h
  have hne_zero : ∃ y₀ : 𝒳, π.real {y₀} ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := tsum_singleton_real_of_prob (μ := π)
    simp_rw [hall, tsum_zero] at h1
    norm_num at h1
  obtain ⟨y₀, hy₀_ne⟩ := hne_zero
  have hy₀_pos : 0 < π.real {y₀} :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hy₀_ne)
  have hlim : Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  have hev := (tendsto_order.mp hlim).2 (π.real {y₀}) hy₀_pos
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  set n₀ : ℕ := max N 1
  refine ⟨n₀, π.real {y₀} / 2, Measure.dirac y₀,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), half_pos hy₀_pos, inferInstance, ?_⟩
  refine isDoeblinMinorized_iff.mpr ⟨(half_pos hy₀_pos).le, inferInstance, fun x B hB ↦ ?_⟩
  by_cases hy₀B : y₀ ∈ B
  · have htv : |((P ^ n₀) x).real {y₀} - π.real {y₀}| ≤ C * ρ ^ n₀ / 2 := by
      refine (abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton y₀)).trans
        ?_
      linarith [hbound n₀ x]
    have hlt : C * ρ ^ n₀ < π.real {y₀} := hN n₀ (le_max_left N 1)
    have hreal : π.real {y₀} / 2 ≤ ((P ^ n₀) x).real {y₀} := by
      linarith [(abs_sub_le_iff.mp htv).2]
    have hsingle : ENNReal.ofReal (π.real {y₀} / 2) ≤ (P ^ n₀) x {y₀} := by
      calc ENNReal.ofReal (π.real {y₀} / 2)
          ≤ ENNReal.ofReal (((P ^ n₀) x).real {y₀}) := ENNReal.ofReal_le_ofReal hreal
        _ = (P ^ n₀) x {y₀} := ENNReal.ofReal_toReal (measure_ne_top _ _)
    calc ENNReal.ofReal (π.real {y₀} / 2) * (Measure.dirac y₀) B
        = ENNReal.ofReal (π.real {y₀} / 2) * 1 := by
          rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem hy₀B, Pi.one_apply]
      _ = ENNReal.ofReal (π.real {y₀} / 2) := mul_one _
      _ ≤ (P ^ n₀) x {y₀} := hsingle
      _ ≤ (P ^ n₀) x B := measure_mono (Set.singleton_subset_iff.mpr hy₀B)
  · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem hy₀B, mul_zero]
    exact bot_le

/-- Multi-step global Doeblin minorization with `0 < n₀`, `0 < ε`, and `P.Invariant π` implies
`IsUniformlyErgodic P π`. -/
theorem isUniformlyErgodic_of_isDoeblinMinorized {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] {n₀ : ℕ} {ε : ℝ} {ν : Measure 𝒳}
    (hD : IsDoeblinMinorized (P ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : P.Invariant π) :
    IsUniformlyErgodic P π := by
  obtain ⟨β₀, hβ₀, β₁, hβ₁, hbound⟩ :=
    hD.exists_exp_tvDist_pow_comp_invariant_le hn₀ hε hπ
  refine ⟨β₀, hβ₀, Real.exp (-β₁), (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₁), fun n μ _ ↦ ?_⟩
  refine (hbound n μ).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]

end UniformErgodicity

/-! ### 2. Observation Schemes and Look-Ahead Estimators -/

section ObservationSchemes

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- **Independent observation scheme** `ℐ(μ)` for `1`-indexed data `(X_i)_{i ≥ 1}`: each `X i`
(`i ≥ 1`) has distribution `μ` under `Q`, and `(X_{m+1})_{m ∈ ℕ}` are mutually independent. -/
def IsIidScheme (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (Q : Measure Ω) : Prop :=
  (∀ i : ℕ, 1 ≤ i → HasLaw (X i) μ Q) ∧ iIndepFun (fun m : ℕ ↦ X (m + 1)) Q

theorem isIidScheme_def (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (Q : Measure Ω) :
    IsIidScheme X μ Q =
      ((∀ i : ℕ, 1 ≤ i → HasLaw (X i) μ Q) ∧ iIndepFun (fun m : ℕ ↦ X (m + 1)) Q) := by rfl

@[simp, grind =]
theorem isIidScheme_iff {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {Q : Measure Ω} :
    IsIidScheme X μ Q ↔
      (∀ i : ℕ, 1 ≤ i → HasLaw (X i) μ Q) ∧ iIndepFun (fun m : ℕ ↦ X (m + 1)) Q := by rfl

/-- Under `IsIidScheme X μ Q` with `[IsProbabilityMeasure μ]`, `Q` is a probability measure. -/
theorem IsIidScheme.isProbabilityMeasure {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {Q : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsIidScheme X μ Q) : IsProbabilityMeasure Q :=
  (isIidScheme_iff.mp h).1 1 le_rfl |>.isProbabilityMeasure

/-- **Markovian observation scheme** `ℳ(μ, P)` for `1`-indexed data `(X_i)_{i ≥ 1}`: `X₁ ~ μ` and
the shifted trajectory `(X_{m+1})_{m ∈ ℕ}` has law `markovChainLaw μ P` under `Q`. -/
def IsMarkovScheme (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (Q : Measure Ω) : Prop :=
  HasLaw (fun ω m ↦ X (m + 1) ω) (markovChainLaw μ P) Q

theorem isMarkovScheme_def (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (Q : Measure Ω) :
    IsMarkovScheme X μ P Q =
      HasLaw (fun ω m ↦ X (m + 1) ω) (markovChainLaw μ P) Q := by rfl

@[simp, grind =]
theorem isMarkovScheme_iff {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {Q : Measure Ω} :
    IsMarkovScheme X μ P Q ↔ HasLaw (fun ω m ↦ X (m + 1) ω) (markovChainLaw μ P) Q := by rfl

/-- Under `IsMarkovScheme X μ P Q` with `[IsProbabilityMeasure μ]`, `Q` is a probability measure. -/
theorem IsMarkovScheme.isProbabilityMeasure {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {Q : Measure Ω} [IsProbabilityMeasure μ] (h : IsMarkovScheme X μ P Q) :
    IsProbabilityMeasure Q :=
  ProbabilityTheory.HasLaw.isProbabilityMeasure (isMarkovScheme_iff.mp h)

/-- Under `IsMarkovScheme X μ P Q`, each `X (m + 1)` has law `(P ^ m) ∘ₘ μ`. -/
theorem IsMarkovScheme.hasLaw_succ {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {Q : Measure Ω} (h : IsMarkovScheme X μ P Q) (m : ℕ) :
    HasLaw (X (m + 1)) ((P ^ m : Kernel 𝒳 𝒳) ∘ₘ μ) Q :=
  ProbabilityTheory.HasLaw.eval_markovChainLaw μ P (isMarkovScheme_iff.mp h) m

/-- Under `IsMarkovScheme X μ P Q`, for `1 ≤ i`, `X i` has law `(P ^ (i - 1)) ∘ₘ μ`. -/
theorem IsMarkovScheme.hasLaw_of_one_le {X : ℕ → Ω → 𝒳} {μ : Measure 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {Q : Measure Ω} (h : IsMarkovScheme X μ P Q) {i : ℕ} (hi : 1 ≤ i) :
    HasLaw (X i) ((P ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ) Q := by
  simpa only [Nat.sub_add_cancel hi] using h.hasLaw_succ (i - 1)

/-- Under stationary `IsMarkovScheme X π P Q` (`P.Invariant π`), each `X i` (`1 ≤ i`) has
marginal law `π`. -/
theorem IsMarkovScheme.hasLaw_stationary {X : ℕ → Ω → 𝒳} {π : Measure 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {Q : Measure Ω} (h : IsMarkovScheme X π P Q) (hπ : P.Invariant π)
    {i : ℕ} (hi : 1 ≤ i) : HasLaw (X i) π Q := by
  have hi' := h.hasLaw_of_one_le hi
  rwa [hπ.pow_comp (i - 1)] at hi'

end ObservationSchemes

section Estimators

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

/-- Pointwise look-ahead contribution `P^k(x | y)` evaluated at observation state `y : 𝒳`. -/
def lookAheadContrib (P : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) : ℝ :=
  ((P ^ k) y).real {x}

theorem lookAheadContrib_def (P : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) :
    lookAheadContrib P k x y = ((P ^ k) y).real {x} := by rfl

theorem lookAheadContrib_nonneg (P : Kernel 𝒳 𝒳) (k : ℕ) (x y : 𝒳) :
    0 ≤ lookAheadContrib P k x y := measureReal_nonneg

theorem lookAheadContrib_le_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (k : ℕ) (x y : 𝒳) :
    lookAheadContrib P k x y ≤ 1 := measureReal_le_one

theorem measurable_lookAheadContrib [MeasurableSingletonClass 𝒳] (P : Kernel 𝒳 𝒳) (k : ℕ)
    (x : 𝒳) : Measurable (lookAheadContrib P k x) :=
  ((P ^ k).measurable_coe (measurableSet_singleton x)).ennreal_toReal

/-- Empirical probability measure `\hat{π}_n^0 = n⁻¹ ∑_{i=1}^n δ_{X_i}`. -/
def empiricalMeasure (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : Measure 𝒳 :=
  (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Measure.dirac (X i ω)

theorem empiricalMeasure_def (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    empiricalMeasure X n ω =
      (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc 1 n, Measure.dirac (X i ω) := by rfl

/-- When `0 < n`, `empiricalMeasure X n ω` is a probability measure on `𝒳`. -/
theorem isProbabilityMeasure_empiricalMeasure (X : ℕ → Ω → 𝒳) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    IsProbabilityMeasure (empiricalMeasure X n ω) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_def, _root_.smul_apply, smul_eq_mul]
  have hcard : (∑ i ∈ Finset.Icc 1 n, Measure.dirac (X i ω)) univ = (n : ℝ≥0∞) := by
    have hsum_gen (s : Finset ℕ) : (∑ i ∈ s, Measure.dirac (X i ω)) univ = (s.card : ℝ≥0∞) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, measure_univ, ih,
          Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hsum_gen, Nat.card_Icc, show n + 1 - 1 = n by omega]
  rw [hcard, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top n)]

/-- Pointwise look-ahead estimator `\hat{π}_n^k(x) = n⁻¹ ∑_{i=1}^n P^k(x | X_i)`. -/
def lookAheadEst (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k n : ℕ) (x : 𝒳) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω)

theorem lookAheadEst_def (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k n : ℕ) (x : 𝒳) (ω : Ω) :
    lookAheadEst P X k n x ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, lookAheadContrib P k x (X i ω) := by rfl

/-- Functional look-ahead estimator `\hat{π}_n^k(f) = n⁻¹ ∑_{i=1}^n (P^k f)(X_i)`. -/
def lookAheadFunEst (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp f (X i ω)

theorem lookAheadFunEst_def (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) :
    lookAheadFunEst P X k n f ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp f (X i ω) := by rfl

theorem lookAheadFunEst_eq (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (k n : ℕ) (f : 𝒳 → ℝ) :
    lookAheadFunEst P X k n f = fun ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp f (X i ω) := by rfl

/-- **Remark 2.1 / equation (4) (`rem:local-versus-global`)**: for `0 < n`, the pointwise
look-ahead estimator coincides with the matrix-product global form `(\hat{π}_n^0 P^k)(x)`. -/
theorem lookAheadEst_eq_bind_empiricalMeasure [MeasurableSingletonClass 𝒳] (P : Kernel 𝒳 𝒳)
    [IsMarkovKernel P] (X : ℕ → Ω → 𝒳) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) (ω : Ω) :
    lookAheadEst P X k n x ω = ((P ^ k : Kernel 𝒳 𝒳) ∘ₘ empiricalMeasure X n ω).real {x} := by
  have : IsProbabilityMeasure (empiricalMeasure X n ω) :=
    isProbabilityMeasure_empiricalMeasure X hn ω
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton x) (P ^ k).aemeasurable,
    empiricalMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ ((P ^ k).measurable_coe (measurableSet_singleton x))]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rfl

/-- At `k = 0`, `lookAheadEst P X 0 n x ω` coincides with `(empiricalMeasure X n ω).real {x}`
(`0 < n`). -/
theorem lookAheadEst_zero_eq_empiricalMeasure [MeasurableSingletonClass 𝒳] (P : Kernel 𝒳 𝒳)
    [IsMarkovKernel P] (X : ℕ → Ω → 𝒳) {n : ℕ} (hn : 0 < n) (x : 𝒳) (ω : Ω) :
    lookAheadEst P X 0 n x ω = (empiricalMeasure X n ω).real {x} := by
  rw [lookAheadEst_eq_bind_empiricalMeasure P X 0 hn x ω, pow_zero, Kernel.one_def,
    Measure.id_comp]

end Estimators

/-! ### 3. Bias, Variance, MSE, and Asymptotic MSE -/

section ErrorMetrics

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Bias `E[T] - target` of a real-valued estimator `T` under measure `Q`. -/
def pointwiseBias (T : Ω → ℝ) (target : ℝ) (Q : Measure Ω) : ℝ :=
  (∫ ω, T ω ∂Q) - target

theorem pointwiseBias_def (T : Ω → ℝ) (target : ℝ) (Q : Measure Ω) :
    pointwiseBias T target Q = (∫ ω, T ω ∂Q) - target := by rfl

/-- Mean squared error `E[(T - target)^2]` of a real-valued estimator `T` under measure `Q`. -/
def pointwiseMSE (T : Ω → ℝ) (target : ℝ) (Q : Measure Ω) : ℝ :=
  ∫ ω, (T ω - target) ^ 2 ∂Q

theorem pointwiseMSE_def (T : Ω → ℝ) (target : ℝ) (Q : Measure Ω) :
    pointwiseMSE T target Q = ∫ ω, (T ω - target) ^ 2 ∂Q := by rfl

theorem pointwiseMSE_nonneg (T : Ω → ℝ) (target : ℝ) (Q : Measure Ω) :
    0 ≤ pointwiseMSE T target Q :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **Bias-variance decomposition**: for square-integrable `T` under a probability measure `Q`,
`pointwiseMSE T target Q = (pointwiseBias T target Q) ^ 2 + Var[T; Q]`. -/
theorem pointwiseMSE_eq_sq_bias_add_variance {T : Ω → ℝ} (target : ℝ) {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hT : MemLp T 2 Q) :
    pointwiseMSE T target Q = (pointwiseBias T target Q) ^ 2 + Var[T; Q] := by
  rw [pointwiseMSE_def, pointwiseBias_def, variance_eq_sub hT]
  simp_rw [Pi.pow_apply]
  have hT_int : Integrable T Q := hT.integrable one_le_two
  have hT_sq : Integrable (fun ω ↦ T ω ^ 2) Q :=
    (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).mp hT
  have hcross : Integrable (fun ω ↦ 2 * target * T ω) Q := hT_int.const_mul _
  have hsub1 : Integrable (fun ω ↦ T ω ^ 2 - 2 * target * T ω) Q := hT_sq.sub hcross
  have hsub : (fun ω ↦ (T ω - target) ^ 2) =
      fun ω ↦ (T ω ^ 2 - 2 * target * T ω) + target ^ 2 := by ext ω; ring
  rw [hsub, integral_add hsub1 (integrable_const _),
    integral_sub hT_sq hcross, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Sum of squared biases `∑_{x ∈ 𝒳} Bias²(T_x)` over `𝒳`. -/
def totalSqBias (T : 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) : ℝ :=
  ∑' x : 𝒳, (pointwiseBias (T x) (π.real {x}) Q) ^ 2

theorem totalSqBias_def (T : 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) :
    totalSqBias T π Q = ∑' x : 𝒳, (pointwiseBias (T x) (π.real {x}) Q) ^ 2 := by rfl

/-- Sum of variances `∑_{x ∈ 𝒳} Var(T_x)` over `𝒳`. -/
def totalVariance (T : 𝒳 → Ω → ℝ) (Q : Measure Ω) : ℝ :=
  ∑' x : 𝒳, Var[T x; Q]

omit [MeasurableSpace 𝒳] in
theorem totalVariance_def (T : 𝒳 → Ω → ℝ) (Q : Measure Ω) :
    totalVariance T Q = ∑' x : 𝒳, Var[T x; Q] := by rfl

/-- Total MSE `∑_{x ∈ 𝒳} E[(T_x - π(x))^2]` over `𝒳`. -/
def totalMSE (T : 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) : ℝ :=
  ∑' x : 𝒳, pointwiseMSE (T x) (π.real {x}) Q

theorem totalMSE_def (T : 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) :
    totalMSE T π Q = ∑' x : 𝒳, pointwiseMSE (T x) (π.real {x}) Q := by rfl

/-- Total MSE decomposes into `totalSqBias + totalVariance` whenever each term is summable and
each `T x` is square-integrable. -/
theorem totalMSE_eq_totalSqBias_add_totalVariance {T : 𝒳 → Ω → ℝ} {π : Measure 𝒳} {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hL2 : ∀ x : 𝒳, MemLp (T x) 2 Q)
    (hb : Summable fun x : 𝒳 ↦ (pointwiseBias (T x) (π.real {x}) Q) ^ 2)
    (hv : Summable fun x : 𝒳 ↦ Var[T x; Q]) :
    totalMSE T π Q = totalSqBias T π Q + totalVariance T Q := by
  have hcongr : (fun x ↦ pointwiseMSE (T x) (π.real {x}) Q) =
      fun x ↦ (pointwiseBias (T x) (π.real {x}) Q) ^ 2 + Var[T x; Q] :=
    funext fun x ↦ pointwiseMSE_eq_sq_bias_add_variance (π.real {x}) (hL2 x)
  rw [totalMSE, hcongr, totalSqBias, totalVariance, Summable.tsum_add hb hv]

/-- **Asymptotic MSE** `MSE_∞(T) = limsup_{n → ∞} (n * MSE(T_n))` in `[0, ∞]`. -/
def asymptoticMSE (T : ℕ → 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * totalMSE (T n) π Q)) atTop

theorem asymptoticMSE_def (T : ℕ → 𝒳 → Ω → ℝ) (π : Measure 𝒳) (Q : Measure Ω) :
    asymptoticMSE T π Q =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * totalMSE (T n) π Q)) atTop := by rfl

end ErrorMetrics

/-! ### 4. Proposition 2.1: Unbiasedness and Pointwise Consistency -/

section Proposition2_1

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

omit [Countable 𝒳] in
private lemma integrable_lookAheadContrib {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    (k : ℕ) (x : 𝒳) (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    Integrable (lookAheadContrib P k x) μ :=
  Integrable.of_bound (measurable_lookAheadContrib P k x).aestronglyMeasurable 1
    (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
      exact lookAheadContrib_le_one P k x y)

/-- Under stationary distribution `π`, `∫ y, P^k(x | y) ∂π = π(x)`. -/
theorem integral_lookAheadContrib_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    ∫ y, lookAheadContrib P k x y ∂π = π.real {x} := by
  rw [integral_countable (integrable_lookAheadContrib k x π)]
  have hinv := Kernel.invariant_iff_singleton.mp (hπ.pow k) x
  have hreal : ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y = π.real {x} := by
    rw [Measure.real, ← hinv, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun y ↦ ?_
      rw [ENNReal.toReal_mul]
      simp only [Measure.real, lookAheadContrib_def]
    · intro y
      exact ENNReal.mul_ne_top (measure_ne_top π {y}) (measure_ne_top _ _)
  simpa only [smul_eq_mul] using hreal

/-- Unbiasedness of `lookAheadEst` under `IsIidScheme X π Q` (`0 < n`). -/
theorem integral_lookAheadEst_eq_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsIidScheme X π Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    ∫ ω, lookAheadEst P X k n x ω ∂Q = π.real {x} := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hi (i : ℕ) (hi1 : 1 ≤ i) :
      ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = π.real {x} := by
    have hlaw := (isIidScheme_iff.mp hX).1 i hi1
    have hcomp := hlaw.integral_comp (f := lookAheadContrib P k x)
      (measurable_lookAheadContrib P k x).aestronglyMeasurable
    change ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = ∫ y, lookAheadContrib P k x y ∂π at hcomp
    rw [hcomp, integral_lookAheadContrib_eq hπ k x]
  have hint (i : ℕ) (hi1 : 1 ≤ i) : Integrable (fun ω ↦ lookAheadContrib P k x (X i ω)) Q :=
    ((isIidScheme_iff.mp hX).1 i hi1).integrable_comp (integrable_lookAheadContrib k x π)
  simp_rw [lookAheadEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun i hi_mem ↦ hint i (Finset.mem_Icc.mp hi_mem).1,
    Finset.sum_congr rfl fun i hi_mem ↦ hi i (Finset.mem_Icc.mp hi_mem).1,
    Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Unbiasedness of `lookAheadEst` under stationary `IsMarkovScheme X π P Q` (`0 < n`). -/
theorem integral_lookAheadEst_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) {n : ℕ} (hn : 0 < n) (x : 𝒳) :
    ∫ ω, lookAheadEst P X k n x ω ∂Q = π.real {x} := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hi (i : ℕ) (hi1 : 1 ≤ i) :
      ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = π.real {x} := by
    have hlaw := hX.hasLaw_stationary hπ hi1
    have hcomp := hlaw.integral_comp (f := lookAheadContrib P k x)
      (measurable_lookAheadContrib P k x).aestronglyMeasurable
    change ∫ ω, lookAheadContrib P k x (X i ω) ∂Q = ∫ y, lookAheadContrib P k x y ∂π at hcomp
    rw [hcomp, integral_lookAheadContrib_eq hπ k x]
  have hint (i : ℕ) (hi1 : 1 ≤ i) : Integrable (fun ω ↦ lookAheadContrib P k x (X i ω)) Q :=
    (hX.hasLaw_stationary hπ hi1).integrable_comp (integrable_lookAheadContrib k x π)
  simp_rw [lookAheadEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun i hi_mem ↦ hint i (Finset.mem_Icc.mp hi_mem).1,
    Finset.sum_congr rfl fun i hi_mem ↦ hi i (Finset.mem_Icc.mp hi_mem).1,
    Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Pointwise almost-sure consistency of `lookAheadEst` under `IsIidScheme X π Q`
(**Proposition 2.1**, i.i.d. case). -/
theorem ae_tendsto_lookAheadEst_of_isIidScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsIidScheme X π Q) (k : ℕ) :
    ∀ᵐ ω ∂Q, ∀ x : 𝒳, Tendsto (fun n : ℕ ↦ lookAheadEst P X k n x ω) atTop (𝓝 (π.real {x})) := by
  rw [ae_all_iff]
  intro x
  let Y : ℕ → Ω → ℝ := fun m ω ↦ lookAheadContrib P k x (X (m + 1) ω)
  have hint0 : Integrable (Y 0) Q :=
    ((isIidScheme_iff.mp hX).1 1 le_rfl).integrable_comp (integrable_lookAheadContrib k x π)
  have hindep : Pairwise ((· ⟂ᵢ[Q] ·) on Y) := by
    intro a b hab
    exact ((isIidScheme_iff.mp hX).2.indepFun hab).comp (measurable_lookAheadContrib P k x)
      (measurable_lookAheadContrib P k x)
  have hident : ∀ m : ℕ, IdentDistrib (Y m) (Y 0) Q Q := fun m ↦
    (((isIidScheme_iff.mp hX).1 (m + 1) (Nat.succ_pos m)).identDistrib
      ((isIidScheme_iff.mp hX).1 1 le_rfl)).comp (measurable_lookAheadContrib P k x)
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint0 hindep hident
  have hmean : Q[Y 0] = π.real {x} := by
    have hcomp := ((isIidScheme_iff.mp hX).1 1 le_rfl).integral_comp
      (f := lookAheadContrib P k x) (measurable_lookAheadContrib P k x).aestronglyMeasurable
    change ∫ ω, lookAheadContrib P k x (X 1 ω) ∂Q = ∫ y, lookAheadContrib P k x y ∂π at hcomp
    exact hcomp.trans (integral_lookAheadContrib_eq hπ k x)
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  rw [div_eq_inv_mul]
  simp_rw [lookAheadEst_def]
  congr 1
  rw [Finset.range_eq_Ico, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  simpa only [Y, zero_add] using
    Finset.sum_Ico_add' (fun i ↦ lookAheadContrib P k x (X i ω)) 0 n 1

omit [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma visitCount_succ_eq_sum_range_indicator (y : 𝒳) (xseq : ℕ → 𝒳) (n : ℕ) :
    (visitCount (fun m ↦ xseq (m + 1)) y n : ℝ) =
      ∑ m ∈ Finset.range n, @ite ℝ (xseq (m + 1) = y) (Classical.propDecidable _) 1 0 := by
  classical
  induction n with
  | zero => simp [visitCount_zero]
  | succ n ih =>
    rw [visitCount_succ, Finset.sum_range_succ]
    by_cases h : xseq (n + 1) = y
    · simp [h, ih]
    · simp [h, ih]

private lemma ae_tendsto_visit_freq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) :
    ∀ᵐ ω ∂Q, ∀ y : 𝒳,
      Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
            @ite ℝ (X i ω = y) (Classical.propDecidable _) 1 0)
        atTop (𝓝 (π.real {y})) := by
  classical
  rw [ae_all_iff]
  intro y
  have hposrec : P.IsPositiveRecurrent y := hπ.isPositiveRecurrent_of_isIrreducible y
  have hret_eq : (P.meanReturnTime y)⁻¹.toReal = π.real {y} := by
    rw [hπ.meanReturnTime_eq_inv_apply_singleton y, inv_inv, Measure.real]
  have hae_hit : ∀ᵐ xseq ∂markovChainLaw π P,
      hittingAfter (fun m xseq ↦ xseq m) {y} 0 xseq ≠ ⊤ :=
    hposrec.isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible π y
  have hae_occ : ∀ᵐ xseq ∂markovChainLaw π P,
      Tendsto (fun n : ℕ ↦ (visitCount (fun m ↦ xseq (m + 1)) y n : ℝ) / n)
        atTop (𝓝 (π.real {y})) := by
    filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw π P y, hae_hit]
      with xseq hx hhit
    have hhit' : hittingAfter (fun n (x : ℕ → 𝒳) ↦ x n) {y} 0 xseq ≠ ⊤ := hhit
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hhit' h, hret_eq] at hx
    exact hx
  have hlaw := isMarkovScheme_iff.mp hX
  have hae_X : ∀ᵐ ω ∂Q,
      Tendsto (fun n : ℕ ↦ (visitCount (fun m ↦ X (m + 2) ω) y n : ℝ) / n)
        atTop (𝓝 (π.real {y})) := by
    rw [← hlaw.map_eq] at hae_occ
    exact ae_of_ae_map hlaw.aemeasurable hae_occ
  filter_upwards [hae_X] with ω hω
  have hdiv : (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n, @ite ℝ (X i ω = y) (Classical.propDecidable _) 1 0) / (n : ℝ)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        @ite ℝ (X i ω = y) (Classical.propDecidable _) 1 0 :=
    funext fun n ↦ div_eq_inv_mul _ _
  rw [← hdiv]
  have hbound : ∀ n : ℕ, 0 < n →
      |(∑ i ∈ Finset.Icc 1 n, (if X i ω = y then (1 : ℝ) else 0)) / (n : ℝ) -
        (visitCount (fun m ↦ X (m + 2) ω) y n : ℝ) / n| ≤ 2 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [show (fun m ↦ X (m + 2) ω) = fun m ↦ (fun k ↦ X (k + 1) ω) (m + 1) from rfl,
      visitCount_succ_eq_sum_range_indicator y (fun k ↦ X (k + 1) ω) n]
    have hdiff : ∑ i ∈ Finset.Icc 1 n, (if X i ω = y then (1 : ℝ) else 0) -
        ∑ m ∈ Finset.range n, (if X (m + 2) ω = y then (1 : ℝ) else 0) =
        (if X 1 ω = y then (1 : ℝ) else 0) -
          (if X (n + 1) ω = y then (1 : ℝ) else 0) := by
      have hshift : ∑ m ∈ Finset.range n, (if X (m + 2) ω = y then (1 : ℝ) else 0) =
          ∑ i ∈ Finset.Icc 2 (n + 1), (if X i ω = y then (1 : ℝ) else 0) := by
        rw [Finset.range_eq_Ico,
          show Finset.Icc 2 (n + 1) = Finset.Ico 2 (n + 2) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
        simpa [zero_add] using
          Finset.sum_Ico_add' (fun i ↦ if X i ω = y then (1 : ℝ) else 0) 0 n 2
      rw [hshift, show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      rcases eq_or_ne n 1 with rfl | hne
      · rw [show Finset.Icc 2 1 = ∅ by rfl, show Finset.Icc 2 (1 + 1) = {2} by rfl]
        simp only [Finset.sum_empty, Finset.sum_singleton]
        ring
      · have hn2 : 2 ≤ n + 1 := by omega
        rw [show Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        ring
    rw [← sub_div, hdiff, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc |(if X 1 ω = y then (1 : ℝ) else 0) - (if X (n + 1) ω = y then (1 : ℝ) else 0)|
        ≤ |if X 1 ω = y then (1 : ℝ) else 0| + |if X (n + 1) ω = y then (1 : ℝ) else 0| :=
          abs_sub _ _
      _ ≤ 1 + 1 := by split_ifs <;> norm_num
      _ = 2 := by norm_num
  have hzero : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.Icc 1 n,
        @ite ℝ (X i ω = y) (Classical.propDecidable _) 1 0) / (n : ℝ) -
        (visitCount (fun m ↦ X (m + 2) ω) y n : ℝ) / n) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      simpa only [Real.norm_eq_abs] using hbound n hn⟩) (tendsto_const_div_atTop_nhds_zero_nat 2)
  simpa only [zero_add] using (hzero.add hω).congr fun n ↦ sub_add_cancel _ _

/-- Pointwise almost-sure consistency of `lookAheadEst` under stationary `IsMarkovScheme X π P Q`
(**Proposition 2.1**, Markovian case). -/
theorem ae_tendsto_lookAheadEst_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    ∀ᵐ ω ∂Q, ∀ x : 𝒳, Tendsto (fun n : ℕ ↦ lookAheadEst P X k n x ω) atTop (𝓝 (π.real {x})) := by
  classical
  filter_upwards [ae_tendsto_visit_freq_of_isMarkovScheme hπ hX] with ω hfreq x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum_pi : HasSum (fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y) (π.real {x}) := by
    have h1 := integral_lookAheadContrib_eq hπ k x
    have hint := integrable_lookAheadContrib (P := P) k x π
    rw [integral_countable hint] at h1
    have hhas : HasSum (fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y) (π.real {x}) := by
      have hsumm : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y := by
        rw [← Measure.sum_smul_dirac π] at hint
        simpa only [Measure.real, Real.norm_eq_abs,
          abs_of_nonneg (lookAheadContrib_nonneg P k x _)] using
          (hint.summable_of_dirac).congr fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
      rw [← h1]
      simpa only [smul_eq_mul] using hsumm.hasSum
    exact hhas
  have hpi_one : HasSum (fun y : 𝒳 ↦ π.real {y}) 1 := by
    have h := (summable_singleton_real (μ := π)).hasSum
    rwa [tsum_singleton_real_of_prob] at h
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_pi (ε / 4) (by linarith)
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hpi_one (ε / 4) (by linarith)
  set F : Finset 𝒳 := F₁ ∪ F₂
  have hF₁' : |∑ y ∈ F, π.real {y} * lookAheadContrib P k x y - π.real {x}| < ε / 4 := by
    simpa only [Real.dist_eq] using hF₁ F Finset.subset_union_left
  have hF₂' : |∑ y ∈ F, π.real {y} - 1| < ε / 4 := by
    simpa only [Real.dist_eq] using hF₂ F Finset.subset_union_right
  set emp : ℕ → 𝒳 → ℝ := fun n y ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if X i ω = y then (1 : ℝ) else 0
  have hfreq' (y : 𝒳) : Tendsto (fun n ↦ emp n y) atTop (𝓝 (π.real {y})) := by
    simpa only [emp] using hfreq y
  have hF_lim1 : Tendsto (fun n ↦ ∑ y ∈ F, emp n y * lookAheadContrib P k x y)
      atTop (𝓝 (∑ y ∈ F, π.real {y} * lookAheadContrib P k x y)) :=
    tendsto_finsetSum F fun y _ ↦ (hfreq' y).mul_const _
  have hF_lim2 : Tendsto (fun n ↦ ∑ y ∈ F, emp n y) atTop (𝓝 (∑ y ∈ F, π.real {y})) :=
    tendsto_finsetSum F fun y _ ↦ hfreq' y
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hF_lim1 (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hF_lim2 (ε / 4) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsplit : lookAheadEst P X k n x ω =
      ∑ y ∈ F, emp n y * lookAheadContrib P k x y +
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
          (if X i ω ∉ F then lookAheadContrib P k x (X i ω) else 0) := by
    have hF_rw : ∑ y ∈ F, emp n y * lookAheadContrib P k x y =
        (n : ℝ)⁻¹ * ∑ y ∈ F, ∑ i ∈ Finset.Icc 1 n,
          (if X i ω = y then lookAheadContrib P k x y else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [lookAheadEst_def, hF_rw, ← mul_add, Finset.sum_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiF : X i ω ∈ F
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hiF h, add_zero,
        Finset.sum_eq_single (X i ω) (fun y _ hy ↦ by simp [hy.symm]) (fun habs ↦ absurd hiF habs)]
      simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiF h,
        Finset.sum_eq_zero (fun y hy ↦ by simp [show X i ω ≠ y from fun h ↦ hiF (h ▸ hy)]),
        zero_add]
  have htail_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (if X i ω ∉ F then (1 : ℝ) else 0) = 1 - ∑ y ∈ F, emp n y := by
    have hsum1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) = 1 := by
      simp [Nat.card_Icc, show n + 1 - 1 = n by omega, hn_pos.ne']
    have hF_emp : ∑ y ∈ F, emp n y =
        (n : ℝ)⁻¹ * ∑ y ∈ F, ∑ i ∈ Finset.Icc 1 n,
          (if X i ω = y then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (if X i ω ∉ F then (1 : ℝ) else 0)
        = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
            ((1 : ℝ) - ∑ y ∈ F, if X i ω = y then (1 : ℝ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hiF : X i ω ∈ F
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd hiF h,
              Finset.sum_eq_single (X i ω) (fun y _ hy ↦ by simp [hy.symm])
                (fun habs ↦ absurd hiF habs)]
            simp
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiF h,
              Finset.sum_eq_zero (fun y hy ↦ by simp [show X i ω ≠ y from fun h ↦ hiF (h ▸ hy)]),
              sub_zero]
      _ = (n : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) -
            ∑ y ∈ F, ∑ i ∈ Finset.Icc 1 n, if X i ω = y then (1 : ℝ) else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
      _ = 1 - ∑ y ∈ F, emp n y := by rw [mul_sub, hsum1, hF_emp]
  have htail_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (if X i ω ∉ F then lookAheadContrib P k x (X i ω) else 0) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ by
      by_cases hmem : X i ω ∉ F
      · simp [hmem, lookAheadContrib_nonneg]
      · simp [hmem])
  have htail_le : (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      (if X i ω ∉ F then lookAheadContrib P k x (X i ω) else 0) ≤ 1 - ∑ y ∈ F, emp n y := by
    rw [← htail_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
    by_cases hmem : X i ω ∉ F
    · simp [hmem, lookAheadContrib_le_one]
    · simp [hmem]
  have h1 : |∑ y ∈ F, emp n y * lookAheadContrib P k x y -
      ∑ y ∈ F, π.real {y} * lookAheadContrib P k x y| < ε / 4 := by
    simpa only [Real.dist_eq] using hN₁ n hnN₁
  have h2 : |∑ y ∈ F, emp n y - ∑ y ∈ F, π.real {y}| < ε / 4 := by
    simpa only [Real.dist_eq] using hN₂ n hnN₂
  have h_emp_tail : 1 - ∑ y ∈ F, emp n y < ε / 2 := by
    have := (abs_lt.mp h2).1
    have := (abs_lt.mp hF₂').1
    linarith
  rw [Real.dist_eq, hsplit, abs_lt]
  constructor
  · linarith [(abs_lt.mp h1).1, (abs_lt.mp hF₁').1]
  · linarith [(abs_lt.mp h1).2, (abs_lt.mp hF₁').2, htail_le, h_emp_tail]

/-- **Proposition 2.1 (`prop:consistency-unbiasedness`)**: under stationary independent data
`IsIidScheme X π Q` or stationary Markovian data `IsMarkovScheme X π P Q`, `lookAheadEst` is
unbiased (`E[\hat{π}_n^k(x)] = π(x)` for `0 < n`) and converges pointwise almost surely to `π`. -/
theorem prop_2_1_consistency_unbiasedness {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ IsMarkovScheme X π P Q) (k : ℕ) :
    (∀ᵐ ω ∂Q, ∀ x : 𝒳, Tendsto (fun n : ℕ ↦ lookAheadEst P X k n x ω) atTop (𝓝 (π.real {x}))) ∧
      ∀ n : ℕ, 0 < n → ∀ x : 𝒳, ∫ ω, lookAheadEst P X k n x ω ∂Q = π.real {x} := by
  rcases hscheme with hiid | hmc
  · exact ⟨ae_tendsto_lookAheadEst_of_isIidScheme hπ hiid k,
      fun _ hn x ↦ integral_lookAheadEst_eq_of_isIidScheme hπ hiid k hn x⟩
  · exact ⟨ae_tendsto_lookAheadEst_of_isMarkovScheme hπ hmc k,
      fun _ hn x ↦ integral_lookAheadEst_eq_of_isMarkovScheme hπ hmc k hn x⟩

end Proposition2_1

/-! ### 5. Propositions 2.8 and 2.2: Variance Reduction under Stationary i.i.d. Data -/

section Proposition2_8_And_2_2

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

private lemma integrable_sq_integralOp_pow {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 π) (k : ℕ) :
    MemLp ((P ^ k).integralOp f) 2 π ∧
      (∀ y : 𝒳, 0 < π {y} → MemLp f 2 ((P ^ k) y)) ∧
      ∫ y, ((P ^ k).integralOp f y) ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π := by
  let κ : Kernel 𝒳 𝒳 := P ^ k
  have hf_meas : Measurable f := measurable_of_countable f
  have hkf_meas : Measurable (κ.integralOp f) := κ.measurable_integralOp hf_meas
  have hbind_eq : π.bind κ = κ ∘ₘ π := rfl
  have hbind_mem : MemLp f 2 (π.bind κ) := by
    rw [hbind_eq, hπ.pow_comp k]
    exact hf
  obtain ⟨hae_mem, hint_sq_bind⟩ :=
    (Measure.memLp_two_bind_iff κ.measurable hf_meas.aestronglyMeasurable).mp hbind_mem
  have hmem_y : ∀ y : 𝒳, 0 < π {y} → MemLp f 2 (κ y) := by
    intro y hy
    by_contra hnot
    exact hy.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae_mem))
  have hpoint_ae : ∀ᵐ y ∂π,
      (κ.integralOp f y) ^ 2 ≤ ∫ z, ‖f z‖ ^ 2 ∂(κ y) := by
    filter_upwards [hae_mem] with y hy
    have hvar := variance_nonneg f (κ y)
    rw [variance_eq_sub hy] at hvar
    simp_rw [Pi.pow_apply] at hvar
    rw [Kernel.integralOp_apply]
    simp_rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hnorm_sq : Integrable (fun y ↦ (κ.integralOp f y) ^ 2) π := by
    refine Integrable.mono' hint_sq_bind (hkf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpoint_ae] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (κ.integralOp f y))] using hy
  have hmem_op : MemLp (κ.integralOp f) 2 π :=
    (memLp_two_iff_integrable_sq hkf_meas.aestronglyMeasurable).mpr hnorm_sq
  have hfsq_bind : Integrable (fun z ↦ f z ^ 2) (π.bind κ) := by
    rw [hbind_eq, hπ.pow_comp k]
    exact (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mp hf
  have hint_bind_sq :
      ∫ y, (∫ z, ‖f z‖ ^ 2 ∂(κ y)) ∂π = ∫ z, f z ^ 2 ∂π := by
    rw [← Measure.integral_bind κ.aemeasurable (by
      simpa only [Real.norm_eq_abs, sq_abs] using hfsq_bind), hbind_eq, hπ.pow_comp k]
    refine integral_congr_ae (.of_forall fun z ↦ by simp only [Real.norm_eq_abs, sq_abs])
  have hle_int : ∫ y, (κ.integralOp f y) ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π :=
    (integral_mono_ae hnorm_sq hint_sq_bind hpoint_ae).trans_eq hint_bind_sq
  exact ⟨hmem_op, hmem_y, hle_int⟩

/-- For an irreducible chain with invariant probability measure `π` and `f ∈ L²(π)`, `f` is
`L²((P^k) y)` and `(P^k).integralOp f y = ∑' z, f z * ((P^k) y).real {z}` at **every** state
`y`. -/
theorem integralOp_pow_eq_tsum_of_memLp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [Kernel.IsIrreducible Measure.count P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) (y : 𝒳) :
    MemLp f 2 ((P ^ k) y) ∧
      (P ^ k).integralOp f y = ∑' z : 𝒳, f z * ((P ^ k) y).real {z} := by
  have hy_pos : 0 < π {y} := hπ.apply_singleton_pos_of_isIrreducible y
  have hmem : MemLp f 2 ((P ^ k) y) := (integrable_sq_integralOp_pow hπ hf k).2.1 y hy_pos
  refine ⟨hmem, ?_⟩
  rw [Kernel.integralOp_apply, integral_countable (hmem.integrable one_le_two)]
  refine tsum_congr fun z ↦ by rw [smul_eq_mul, mul_comm]

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma integral_integralOp_pow_eq_of_memLp {P : Kernel 𝒳 𝒳}
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 π) (k : ℕ) :
    ∫ y, (P ^ k).integralOp f y ∂π = ∫ z, f z ∂π := by
  let κ : Kernel 𝒳 𝒳 := P ^ k
  have hbind_eq : π.bind κ = κ ∘ₘ π := rfl
  have hint_bind : Integrable f (π.bind κ) := by
    rw [hbind_eq, hπ.pow_comp k]
    exact hf.integrable one_le_two
  simp_rw [Kernel.integralOp_apply]
  rw [← Measure.integral_bind κ.aemeasurable hint_bind, hbind_eq, hπ.pow_comp k]

private lemma integralOp_pow_succ_eq_of_memLp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 π) (k : ℕ) :
    ∀ y : 𝒳, 0 < π {y} →
      (P ^ (k + 1)).integralOp f y = P.integralOp ((P ^ k).integralOp f) y := by
  intro y hy
  have hmem_k1 : MemLp f 2 ((P ^ (k + 1)) y) :=
    (integrable_sq_integralOp_pow hπ hf (k + 1)).2.1 y hy
  have hint_comp : Integrable f (((P ^ k : Kernel 𝒳 𝒳) ∘ₖ P) y) := by
    have hck : (P ^ (k + 1) : Kernel 𝒳 𝒳) = (P ^ k) ∘ₖ P := by rw [Kernel.pow_add, pow_one]
    rw [← hck]
    exact hmem_k1.integrable one_le_two
  have hck : (P ^ (k + 1) : Kernel 𝒳 𝒳) = (P ^ k) ∘ₖ P := by rw [Kernel.pow_add, pow_one]
  rw [hck, Kernel.integralOp_apply, Kernel.integralOp_apply]
  simp_rw [Kernel.integralOp_apply]
  exact Kernel.integral_comp hint_comp

/-- **Proposition 2.8 (`prop:variance-iid-functional`)**: under stationary i.i.d. data
`IsIidScheme X π Q` with `f ∈ L²(π)` and `0 < n`:
1. `lookAheadFunEst P X k n f ∈ L²(Q)`,
2. `Var[\hat{π}_n^k(f); Q] = n⁻¹ * (∑_{y} π(y) (P^k f)(y)^2 - π(f)^2)`, and
3. `Var[\hat{π}_n^{k+1}(f); Q] ≤ Var[\hat{π}_n^k(f); Q] ≤ Var[\hat{π}_n^0(f); Q]`. -/
theorem prop_2_8_variance_iid_functional {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X π Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    MemLp (lookAheadFunEst P X k n f) 2 Q ∧
      Var[lookAheadFunEst P X k n f; Q] =
        (n : ℝ)⁻¹ * (∑' y : 𝒳, π.real {y} * ((P ^ k).integralOp f y) ^ 2 -
          (∫ y, f y ∂π) ^ 2) ∧
      Var[lookAheadFunEst P X (k + 1) n f; Q] ≤ Var[lookAheadFunEst P X k n f; Q] ∧
      Var[lookAheadFunEst P X k n f; Q] ≤ Var[lookAheadFunEst P X 0 n f; Q] := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hvar_eq : ∀ j : ℕ, MemLp (lookAheadFunEst P X j n f) 2 Q ∧
      Var[lookAheadFunEst P X j n f; Q] =
        (n : ℝ)⁻¹ * (∑' y : 𝒳, π.real {y} * ((P ^ j).integralOp f y) ^ 2 -
          (∫ y, f y ∂π) ^ 2) := by
    intro j
    have hmem_op := (integrable_sq_integralOp_pow hπ hf j).1
    have hmem_i (i : ℕ) (hi1 : 1 ≤ i) :
        MemLp (fun ω ↦ (P ^ j).integralOp f (X i ω)) 2 Q :=
      ((isIidScheme_iff.mp hX).1 i hi1).memLp_comp hmem_op
    have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ j).integralOp f (X i ω)) 2 Q := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ j).integralOp f (X i ω)) =
          ∑ i ∈ Finset.Icc 1 n, fun ω ↦ (P ^ j).integralOp f (X i ω) by ext ω; simp]
      exact memLp_finsetSum' _ fun i hi ↦ hmem_i i (Finset.mem_Icc.mp hi).1
    have hmem_est : MemLp (lookAheadFunEst P X j n f) 2 Q :=
      hsum_mem.const_mul (n : ℝ)⁻¹
    refine ⟨hmem_est, ?_⟩
    rw [lookAheadFunEst_eq, variance_const_mul,
      show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ j).integralOp f (X i ω)) =
          ∑ i ∈ Finset.Icc 1 n, fun ω ↦ (P ^ j).integralOp f (X i ω) from by ext ω; simp,
      variance_sum' (fun i hi ↦ hmem_i i (Finset.mem_Icc.mp hi).1)]
    have hcov_off : ∀ i ∈ Finset.Icc 1 n, ∀ l ∈ Finset.Icc 1 n, i ≠ l →
        cov[fun ω ↦ (P ^ j).integralOp f (X i ω),
          fun ω ↦ (P ^ j).integralOp f (X l ω); Q] = 0 := by
      intro i hi l hl hil
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hl1 := (Finset.mem_Icc.mp hl).1
      have hindep := (isIidScheme_iff.mp hX).2.indepFun (show i - 1 ≠ l - 1 by omega)
      have hcomp := hindep.comp
        ((P ^ j : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f))
        ((P ^ j : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f))
      rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hl1] at hcomp
      exact hcomp.covariance_eq_zero (hmem_i i hi1) (hmem_i l hl1)
    have hsum_diag : ∑ i ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        cov[fun ω ↦ (P ^ j).integralOp f (X i ω),
          fun ω ↦ (P ^ j).integralOp f (X l ω); Q] =
        ∑ i ∈ Finset.Icc 1 n, Var[fun ω ↦ (P ^ j).integralOp f (X i ω); Q] := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun l hl hli ↦ hcov_off i hi l hl hli.symm)
        (fun hni ↦ absurd hi hni),
        covariance_self
          (hmem_i i (Finset.mem_Icc.mp hi).1).aestronglyMeasurable.aemeasurable]
    have hvar_each (i : ℕ) (hi1 : 1 ≤ i) :
        Var[fun ω ↦ (P ^ j).integralOp f (X i ω); Q] =
          ∑' y : 𝒳, π.real {y} * ((P ^ j).integralOp f y) ^ 2 - (∫ y, f y ∂π) ^ 2 := by
      have hkj : Measurable ((P ^ j : Kernel 𝒳 𝒳).integralOp f) :=
        (P ^ j : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f)
      have hmem_sq : Integrable (fun y ↦ ((P ^ j).integralOp f y) ^ 2) π :=
        (memLp_two_iff_integrable_sq hkj.aestronglyMeasurable).mp hmem_op
      have hXi := (isIidScheme_iff.mp hX).1 i hi1
      change Var[((P ^ j).integralOp f) ∘ X i; Q] = _
      rw [← variance_map (hXi.map_eq ▸ hkj.aemeasurable) hXi.aemeasurable, hXi.map_eq,
        variance_eq_sub hmem_op, integral_integralOp_pow_eq_of_memLp hπ hf j]
      simp_rw [Pi.pow_apply]
      rw [integral_countable hmem_sq]
      simp [smul_eq_mul]
    rw [hsum_diag, Finset.sum_congr rfl fun i hi ↦ hvar_each i (Finset.mem_Icc.mp hi).1,
      Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, inv_pow,
      ← mul_assoc]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  have hstep : ∀ j : ℕ, Var[lookAheadFunEst P X (j + 1) n f; Q] ≤
      Var[lookAheadFunEst P X j n f; Q] := by
    intro j
    rw [(hvar_eq (j + 1)).2, (hvar_eq j).2]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hmem_j := (integrable_sq_integralOp_pow hπ hf j).1
    have hle_j := (integrable_sq_integralOp_pow hπ hmem_j 1).2.2
    have hcongr : ∫ y, ((P ^ (j + 1)).integralOp f y) ^ 2 ∂π =
        ∫ y, (P.integralOp ((P ^ j).integralOp f) y) ^ 2 ∂π := by
      refine integral_congr_ae ?_
      change ∀ᵐ y ∂π, ((P ^ (j + 1)).integralOp f y) ^ 2 =
        (P.integralOp ((P ^ j).integralOp f) y) ^ 2
      rw [ae_iff]
      set s : Set 𝒳 := {y : 𝒳 | ¬ ((P ^ (j + 1)).integralOp f y) ^ 2 =
        (P.integralOp ((P ^ j).integralOp f) y) ^ 2}
      have hs : MeasurableSet s := (Set.to_countable s).measurableSet
      rw [← Measure.sum_smul_dirac π, Measure.sum_apply _ hs, tsum_eq_zero_iff]
      intro y
      rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases hy : y ∈ s
      · have hy0 : π {y} = 0 := by
          by_contra hne
          exact hy (by rw [integralOp_pow_succ_eq_of_memLp hπ hf j y (pos_iff_ne_zero.mpr hne)])
        rw [hy0, zero_mul]
      · rw [Set.indicator_of_notMem hy, mul_zero]
    have hf_meas : Measurable f := measurable_of_countable f
    have hsq1 : Integrable (fun y ↦ ((P ^ (j + 1)).integralOp f y) ^ 2) π :=
      (memLp_two_iff_integrable_sq
        ((P ^ (j + 1) : Kernel 𝒳 𝒳).measurable_integralOp hf_meas).aestronglyMeasurable).mp
        (integrable_sq_integralOp_pow hπ hf (j + 1)).1
    have hsq2 : Integrable (fun y ↦ ((P ^ j).integralOp f y) ^ 2) π :=
      (memLp_two_iff_integrable_sq
        ((P ^ j : Kernel 𝒳 𝒳).measurable_integralOp hf_meas).aestronglyMeasurable).mp hmem_j
    have hfinal : ∫ y, ((P ^ (j + 1)).integralOp f y) ^ 2 ∂π ≤
        ∫ y, ((P ^ j).integralOp f y) ^ 2 ∂π := by
      rw [hcongr]
      simpa only [pow_one] using hle_j
    rw [integral_countable hsq1, integral_countable hsq2] at hfinal
    simpa only [smul_eq_mul] using hfinal
  have hmono : Var[lookAheadFunEst P X k n f; Q] ≤ Var[lookAheadFunEst P X 0 n f; Q] := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hstep k).trans ih
  exact ⟨(hvar_eq k).1, (hvar_eq k).2, hstep k, hmono⟩

/-- **Proposition 2.2 (`prop:variance-iid-pointwise`)**: under stationary i.i.d. data
`IsIidScheme X π Q` with `0 < n`, `Var[\hat{π}_n^k(x); Q] = n⁻¹ (∑_y π(y) P^k(x|y)^2 - π(x)^2)`
and decreases monotonically in `k`. -/
theorem prop_2_2_variance_iid_pointwise {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X π Q) {n : ℕ} (hn : 0 < n) (k : ℕ) (x : 𝒳) :
    Var[lookAheadEst P X k n x; Q] =
        (n : ℝ)⁻¹ * (∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y ^ 2 - π.real {x} ^ 2) ∧
      Var[lookAheadEst P X (k + 1) n x; Q] ≤ Var[lookAheadEst P X k n x; Q] ∧
      Var[lookAheadEst P X k n x; Q] ≤ Var[lookAheadEst P X 0 n x; Q] := by
  set fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_mem : MemLp fx 2 π :=
    MemLp.of_bound (measurable_of_countable fx).aestronglyMeasurable 1 (.of_forall fun y ↦ by
      by_cases hy : y = x <;> simp [fx, hy])
  have hfun_eq (j : ℕ) (y : 𝒳) : (P ^ j).integralOp fx y = lookAheadContrib P j x y := by
    rw [Kernel.integralOp_apply, integral_indicator_one (measurableSet_singleton x),
      lookAheadContrib_def]
  have hest_eq (j : ℕ) : lookAheadFunEst P X j n fx = lookAheadEst P X j n x := by
    ext ω
    rw [lookAheadFunEst_def, lookAheadEst_def]
    simp_rw [hfun_eq j]
  have hint_fx : ∫ y, fx y ∂π = π.real {x} := by
    rw [integral_indicator_one (measurableSet_singleton x)]
  have h28 := prop_2_8_variance_iid_functional hπ hX hfx_mem hn k
  simp_rw [hest_eq, hfun_eq, hint_fx] at h28
  exact h28.2

end Proposition2_8_And_2_2

end Papers.arxiv_2610_04069
