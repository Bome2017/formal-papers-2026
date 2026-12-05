module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.MarkovChain.RegenerativeKac
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Core Definitions and Standing Assumptions for Multi-Change-Point Detection in Markov Chains

Formalizes the statistical model, regenerative Markov chain definitions, empirical clustering
variance risk, Bayesian information criterion (BIC) estimator, and standing assumptions of
Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov Chains via
Adaptive Clustering"* (`arXiv:2607.12369v1`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

- `countablyGenerated_unitInterval`: verification that the Borel state space `[0, 1]` is countably
  generated (`MeasurableSpace.CountablyGenerated`).
- `IsAtomicMarkovKernel`, `isAtomicMarkovKernel_singleton`: atomic/regenerative `Ψ`-irreducible
  aperiodic Markov kernels and finite-state singleton atoms.
- `regenCycleReal`, `regenKappaLambda`, `IsRegenerativeExpMoment`, `regenOrliczMax`: Nummelin
  split-chain cycle length, exponential regeneration moment assumption, and Orlicz `ψ₁` scale.
- `halfIntervalInd`, `halfIntervalClass`, `halfIntervalDiscrepancy`,
  `ratHalfIntervalSumDiscrepancy`: half-interval indicator functions `1[· < t]` and empirical
  supremum discrepancies on `[0, 1]` and `[0, 1] ∩ ℚ`.
- `segmentEmpiricalCdf`, `singleSegmentVar`, `betweenClusterVar`, `extendEndpoints`,
  `clusterVarRisk`, `unorderedClusterVarRisk`, `popSingleChangeCdfLeft`,
  `popSingleChangeCdfRight`, `popSingleChangeClusterVar`: empirical segment distribution functions
  and nonparametric clustering-variance loss metrics, together with the single-change-point
  population counterpart.
- `strictChangePointFinset`, `minClusterVarRisk`, `bicObjective`, `IsOptimalChangePoints`,
  `optimalChangePoints`, `IsOptimalChangeCount`, `optimalChangeCount`, `changePointBall`,
  `missedChangePointSet`, `segmentCdfDeviation`, `IsOrderInProbAt`, `IsOrderInProb`: BIC-penalized
  estimators, localization neighborhoods, segment `L²` empirical deviations, and scaled
  order-in-probability predicates.
- `IsMultiChangeRegenerative`, `minSegmentGap`, `IsConsistentChangeGrid`, `adjacentCdfSqDist`,
  `minSignalStrength`, `IsIdentifiableChangeDist`: standing assumptions for multi-change-point
  consistency.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Section 1 (`lines 118–131`): `popSingleChangeCdfLeft`, `popSingleChangeCdfRight`,
    `popSingleChangeClusterVar`.
  - Section 3 (`\label{sec:model}`, `\eqref{eq:triangular}`, `\eqref{eq:risk}`,
    `\eqref{eq:risk_unordered}`, `\eqref{eq:bic}`): `countablyGenerated_unitInterval`,
    `segmentEmpiricalCdf`, `clusterVarRisk`, `unorderedClusterVarRisk`, `bicObjective`,
    `optimalChangePoints`, `optimalChangeCount`.
  - Section 4.1 (`\label{def:atomic}`, `\eqref{def_Ea}`,
    `\eqref{def_clambda}`, `\eqref{def_rho_o}`): `IsAtomicMarkovKernel`, `regenKappaLambda`,
    `IsRegenerativeExpMoment`, `regenOrliczMax`, `halfIntervalClass`, `halfIntervalDiscrepancy`.
  - Section 4.2: `IsMultiChangeRegenerative`, `minSegmentGap`,
    `IsConsistentChangeGrid`, `minSignalStrength`, `IsIdentifiableChangeDist`, `changePointBall`.
  - Appendix A.1 (`\eqref{eq:OcalN}`, `\eqref{eq:xi}`, `\eqref{eq:def_EAUC}`,
    `\eqref{eq:estimation_ball}`): `IsOrderInProbAt`, `IsOrderInProb`, `segmentCdfDeviation`,
    `betweenClusterVar`, `missedChangePointSet`.

## Formalization notes

- Orlicz `ψ₁` norm (`preprint.tex:176, 361–368`): for `ρ ≥ 1`, `exp(ρ / λ) > 1`, so
  `{λ > 0 : E[exp(ρ / λ)] ≤ 1}` is empty; we use the standard Luxemburg `ψ₁(u) = exp(|u|) - 1`
  norm `ProbabilityTheory.psiOrliczNorm 1`, and define `regenOrliczMax` via `max` rather than `min`
  so both the initial hitting time and post-regeneration cycle length are controlled (see
  `Papers/arxiv_2607_12369/README.md` and `Papers/arxiv_2607_12369/Counterexamples.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Countably Generated State Space and Atomic / Regenerative Markov Kernels -/

section StateSpaceAndRegeneration

/-- The unit interval `Set.Icc (0 : ℝ) 1` equipped with its Borel `σ`-algebra is countably
generated. -/
theorem countablyGenerated_unitInterval :
    MeasurableSpace.CountablyGenerated ↥(Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- A `Ψ`-irreducible aperiodic Markov kernel `κ` on `(E, ℰ)` is *atomic* (or *regenerative*) with
atom `A` if `A` is measurable with `0 < Ψ A` and `κ x = κ y` for all `x, y ∈ A`. -/
def IsAtomicMarkovKernel {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    (Ψ : Measure E) (A : Set E) : Prop :=
  IsMarkovKernel κ ∧ Kernel.IsIrreducible Ψ κ ∧ κ.IsAperiodicGeneral ∧ MeasurableSet A ∧
    0 < Ψ A ∧ ∀ x ∈ A, ∀ y ∈ A, κ x = κ y

lemma isAtomicMarkovKernel_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    (Ψ : Measure E) (A : Set E) :
    IsAtomicMarkovKernel κ Ψ A =
      (IsMarkovKernel κ ∧ Kernel.IsIrreducible Ψ κ ∧ κ.IsAperiodicGeneral ∧ MeasurableSet A ∧
        0 < Ψ A ∧ ∀ x ∈ A, ∀ y ∈ A, κ x = κ y) :=
  rfl

@[simp, grind =]
theorem isAtomicMarkovKernel_iff {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    {Ψ : Measure E} {A : Set E} :
    IsAtomicMarkovKernel κ Ψ A ↔
      IsMarkovKernel κ ∧ Kernel.IsIrreducible Ψ κ ∧ κ.IsAperiodicGeneral ∧ MeasurableSet A ∧
        0 < Ψ A ∧ ∀ x ∈ A, ∀ y ∈ A, κ x = κ y :=
  Iff.rfl

/-- On any measurable space with measurable singletons, any singleton `{a}` of positive `Ψ`-mass in
a `Ψ`-irreducible aperiodic Markov chain serves as an atom. -/
theorem isAtomicMarkovKernel_singleton {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {κ : Kernel E E} [hmk : IsMarkovKernel κ] {Ψ : Measure E} (hirr : Kernel.IsIrreducible Ψ κ)
    (hap : κ.IsAperiodicGeneral) {a : E} (ha : 0 < Ψ {a}) :
    IsAtomicMarkovKernel κ Ψ {a} :=
  ⟨hmk, hirr, hap, measurableSet_singleton a, ha, fun x hx y hy ↦ by
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]⟩

/-- Real-valued first regeneration time `(ENat.toENNReal (splitRegenTime ω)).toReal` on Nummelin
split-chain trajectories `ℕ → E × Bool`. -/
def regenCycleReal {E : Type*} (ω : ℕ → E × Bool) : ℝ :=
  (ENat.toENNReal (splitRegenTime ω)).toReal

lemma regenCycleReal_def {E : Type*} (ω : ℕ → E × Bool) :
    regenCycleReal ω = (ENat.toENNReal (splitRegenTime ω)).toReal :=
  rfl

@[simp, grind =]
theorem regenCycleReal_apply {E : Type*} (ω : ℕ → E × Bool) :
    regenCycleReal ω = (ENat.toENNReal (splitRegenTime ω)).toReal :=
  rfl

/-- Law of the `m = 1` Nummelin split chain started from the lifted minorizing measure
`nummelinLiftMeasure Ψ hC δ` (corresponding to transitions out of the split atom
`Set.univ ×ˢ {true}`). -/
def splitAtomLaw {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ] {C : Set E}
    (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) : Measure (ℕ → E × Bool) :=
  let _ : IsMarkovKernel (nummelinSplitKernel κ hC δ Ψ hmin) :=
    isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  markovChainLaw (nummelinLiftMeasure Ψ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin)

lemma splitAtomLaw_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) :
    let _ : IsMarkovKernel (nummelinSplitKernel κ hC δ Ψ hmin) :=
      isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
    splitAtomLaw κ hC δ hδ1 Ψ hmin =
      markovChainLaw (nummelinLiftMeasure Ψ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin) :=
  rfl

/-- Law of the `m = 1` Nummelin split chain started from `nummelinLiftMeasure μ₀ hC δ` for an
arbitrary initial distribution `μ₀` on `E`. -/
def splitInitLaw {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ] {C : Set E}
    (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) : Measure (ℕ → E × Bool) :=
  let _ : IsMarkovKernel (nummelinSplitKernel κ hC δ Ψ hmin) :=
    isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
  markovChainLaw (nummelinLiftMeasure μ₀ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin)

lemma splitInitLaw_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) :
    let _ : IsMarkovKernel (nummelinSplitKernel κ hC δ Ψ hmin) :=
      isMarkovKernel_nummelinSplitKernel κ hC hmin hδ1
    splitInitLaw κ hC δ hδ1 Ψ hmin μ₀ =
      markovChainLaw (nummelinLiftMeasure μ₀ hC δ) (nummelinSplitKernel κ hC δ Ψ hmin) :=
  rfl

/-- Exponential-moment ratio `κ_λ := 2 * E_A[exp(λ * τ)] / λ` for the regeneration cycle length
under `splitAtomLaw`. -/
def regenKappaLambda {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (lam : ℝ) : ℝ :=
  2 * (∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) / lam

lemma regenKappaLambda_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (lam : ℝ) :
    regenKappaLambda κ hC δ hδ1 Ψ hmin lam =
      2 * (∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw κ hC δ hδ1 Ψ hmin) / lam :=
  rfl

/-- Regeneration exponential-moment condition (Assumption 1 `\label{assume:regenerate}`) on a 1-step
accessible small-set minorized Markov kernel `κ`: `IsAccessibleSmallSetMinorized κ 1 C δ Ψ`,
`0 < lam`, almost-sure finiteness of `splitRegenTime` under `splitAtomLaw`, integrability of
`exp(lam * regenCycleReal)`, and `1 / 2 < regenKappaLambda`. -/
def IsRegenerativeExpMoment {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (lam : ℝ) : Prop :=
  IsAccessibleSmallSetMinorized κ 1 C δ Ψ ∧ 0 < lam ∧
    splitAtomLaw κ hC δ hδ1 Ψ hmin {ω | splitRegenTime ω ≠ ⊤} = 1 ∧
    Integrable (fun ω ↦ Real.exp (lam * regenCycleReal ω)) (splitAtomLaw κ hC δ hδ1 Ψ hmin) ∧
    1 / 2 < regenKappaLambda κ hC δ hδ1 Ψ hmin lam

lemma isRegenerativeExpMoment_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (lam : ℝ) :
    IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam =
      (IsAccessibleSmallSetMinorized κ 1 C δ Ψ ∧ 0 < lam ∧
        splitAtomLaw κ hC δ hδ1 Ψ hmin {ω | splitRegenTime ω ≠ ⊤} = 1 ∧
        Integrable (fun ω ↦ Real.exp (lam * regenCycleReal ω)) (splitAtomLaw κ hC δ hδ1 Ψ hmin) ∧
        1 / 2 < regenKappaLambda κ hC δ hδ1 Ψ hmin lam) :=
  rfl

@[simp, grind =]
theorem isRegenerativeExpMoment_iff {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {C : Set E} {hC : MeasurableSet C} {δ : ℝ} {hδ1 : δ ≤ 1} {Ψ : Measure E}
    {hmin : IsSmallSetDoeblinMinorized κ C δ Ψ} {lam : ℝ} :
    IsRegenerativeExpMoment κ hC δ hδ1 Ψ hmin lam ↔
      IsAccessibleSmallSetMinorized κ 1 C δ Ψ ∧ 0 < lam ∧
        splitAtomLaw κ hC δ hδ1 Ψ hmin {ω | splitRegenTime ω ≠ ⊤} = 1 ∧
        Integrable (fun ω ↦ Real.exp (lam * regenCycleReal ω)) (splitAtomLaw κ hC δ hδ1 Ψ hmin) ∧
        1 / 2 < regenKappaLambda κ hC δ hδ1 Ψ hmin lam :=
  Iff.rfl

/-- Combined Orlicz `ψ₁` scale `max(‖ρ₁‖_{ψ₁, μ₀}, ‖τ‖_{ψ₁, A})` controlling both the initial
regeneration hitting time under `splitInitLaw ... μ₀` and the cycle length under `splitAtomLaw`. -/
def regenOrliczMax {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ] {C : Set E}
    (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) : ℝ :=
  max (psiOrliczNorm 1 regenCycleReal (splitInitLaw κ hC δ hδ1 Ψ hmin μ₀))
    (psiOrliczNorm 1 regenCycleReal (splitAtomLaw κ hC δ hδ1 Ψ hmin))

lemma regenOrliczMax_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {C : Set E} (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure E)
    (hmin : IsSmallSetDoeblinMinorized κ C δ Ψ) (μ₀ : Measure E) :
    regenOrliczMax κ hC δ hδ1 Ψ hmin μ₀ =
      max (psiOrliczNorm 1 regenCycleReal (splitInitLaw κ hC δ hδ1 Ψ hmin μ₀))
        (psiOrliczNorm 1 regenCycleReal (splitAtomLaw κ hC δ hδ1 Ψ hmin)) :=
  rfl

end StateSpaceAndRegeneration

/-! ### 2. Half-Interval Function Classes and Empirical Discrepancies -/

section HalfIntervalEmpirical

/-- Open left half-interval indicator function `x ↦ 1[x < t]` on `ℝ`. -/
def halfIntervalInd (t : ℝ) : ℝ → ℝ :=
  (Set.Iio t).indicator (1 : ℝ → ℝ)

lemma halfIntervalInd_def (t : ℝ) :
    halfIntervalInd t = (Set.Iio t).indicator (1 : ℝ → ℝ) :=
  rfl

@[simp, grind =]
theorem halfIntervalInd_apply (t x : ℝ) :
    halfIntervalInd t x = if x < t then 1 else 0 := by
  by_cases h : x < t <;> simp [halfIntervalInd, h]

/-- Class of open left half-interval indicator functions `ℱ_S := {1[· < t] | t ∈ S}` indexed by a
threshold set `S ⊆ ℝ`. -/
def halfIntervalClass (S : Set ℝ) : Set (ℝ → ℝ) :=
  halfIntervalInd '' S

lemma halfIntervalClass_def (S : Set ℝ) :
    halfIntervalClass S = halfIntervalInd '' S :=
  rfl

@[simp, grind =]
theorem mem_halfIntervalClass_iff {S : Set ℝ} {f : ℝ → ℝ} :
    f ∈ halfIntervalClass S ↔ ∃ t ∈ S, halfIntervalInd t = f :=
  Iff.rfl

/-- Set family `{(-∞, t) | t ∈ S}` of open left half-rays on `ℝ`, whose `indicatorClass` equals
`halfIntervalClass S`. -/
def openLeftHalfRaysOn (S : Set ℝ) : Set (Set ℝ) :=
  Set.Iio '' S

lemma openLeftHalfRaysOn_def (S : Set ℝ) :
    openLeftHalfRaysOn S = Set.Iio '' S :=
  rfl

@[simp]
theorem indicatorClass_openLeftHalfRaysOn (S : Set ℝ) :
    indicatorClass (openLeftHalfRaysOn S) = halfIntervalClass S := by
  ext f
  simp only [mem_indicatorClass_iff, openLeftHalfRaysOn_def, mem_image, mem_halfIntervalClass_iff,
    halfIntervalInd_def]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hf⟩ ↦ ⟨t, ht, hf⟩, fun ⟨t, ht, hf⟩ ↦ ⟨Set.Iio t, ⟨t, ht, rfl⟩, hf⟩⟩

/-- Normalized empirical discrepancy
`Z_n := sup_{f ∈ ℱ_{[0, 1]}} |n⁻¹ ∑_{i < n} f(Y_i) - ∫ f dπ|` over `[0, 1]` thresholds. -/
def halfIntervalDiscrepancy (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1,
    |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i)) -
      ∫ y, halfIntervalInd (t : ℝ) y ∂π|

lemma halfIntervalDiscrepancy_def (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    halfIntervalDiscrepancy n Y π =
      ⨆ t : Set.Icc (0 : ℝ) 1,
        |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, halfIntervalInd (t : ℝ) (Y i)) -
          ∫ y, halfIntervalInd (t : ℝ) y ∂π| :=
  rfl

/-- Rational threshold subtype `{q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}` indexing
`ℱ_{[0, 1] ∩ ℚ}`. -/
abbrev UnitRat := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

instance instNonemptyUnitRat : Nonempty UnitRat :=
  ⟨⟨0, by simp, by norm_num⟩⟩

/-- Unnormalized empirical sum discrepancy
`Z'_n := sup_{q ∈ [0, 1] ∩ ℚ} |∑_{i < n} (1[Y_i < q] - ∫ 1[· < q] dπ)|` over rational thresholds
in `[0, 1]`. -/
def ratHalfIntervalSumDiscrepancy (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) : ℝ :=
  ⨆ q : UnitRat,
    |∑ i ∈ Finset.range n, (halfIntervalInd (q.1 : ℝ) (Y i) -
      ∫ y, halfIntervalInd (q.1 : ℝ) y ∂π)|

lemma ratHalfIntervalSumDiscrepancy_def (n : ℕ) (Y : ℕ → ℝ) (π : Measure ℝ) :
    ratHalfIntervalSumDiscrepancy n Y π =
      ⨆ q : UnitRat,
        |∑ i ∈ Finset.range n, (halfIntervalInd (q.1 : ℝ) (Y i) -
          ∫ y, halfIntervalInd (q.1 : ℝ) y ∂π)| :=
  rfl

end HalfIntervalEmpirical

/-! ### 3. Empirical Segment CDFs, Clustering Variance Risk, and BIC Estimators -/

section ClusteringRiskAndBIC

/-- Empirical distribution function `F̂_k^l(u) = (l - k)⁻¹ ∑_{k ≤ i < l} 1[x_i ≤ u]` of a sample
`x : Fin n → ℝ` on the half-open index block `[k, l)`. -/
def segmentEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) (u : ℝ) : ℝ :=
  ((l - k : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin n with k ≤ i.1 ∧ i.1 < l, if x i ≤ u then (1 : ℝ) else 0

lemma segmentEmpiricalCdf_def {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) (u : ℝ) :
    segmentEmpiricalCdf x k l u =
      ((l - k : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n with k ≤ i.1 ∧ i.1 < l, if x i ≤ u then (1 : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem segmentEmpiricalCdf_of_le {n : ℕ} (x : Fin n → ℝ) {k l : ℕ} (hlk : l ≤ k) (u : ℝ) :
    segmentEmpiricalCdf x k l u = 0 := by
  simp [segmentEmpiricalCdf_def, Nat.sub_eq_zero_of_le hlk]

theorem segmentEmpiricalCdf_nonneg {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) (u : ℝ) :
    0 ≤ segmentEmpiricalCdf x k l u := by
  rw [segmentEmpiricalCdf_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

theorem segmentEmpiricalCdf_le_one {n : ℕ} (x : Fin n → ℝ) {k l : ℕ} (hl : l ≤ n) (u : ℝ) :
    segmentEmpiricalCdf x k l u ≤ 1 := by
  rcases le_or_gt l k with hlk | hkl
  · simp [segmentEmpiricalCdf_of_le x hlk u]
  · rw [segmentEmpiricalCdf_def]
    have hpos : (0 : ℝ) < ((l - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
    rw [inv_mul_le_iff₀ hpos, mul_one]
    have hle_sum : (∑ i : Fin n with k ≤ i.1 ∧ i.1 < l, if x i ≤ u then (1 : ℝ) else 0) ≤
        ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < l).card : ℝ) := by
      calc (∑ i : Fin n with k ≤ i.1 ∧ i.1 < l, if x i ≤ u then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n with k ≤ _i.1 ∧ _i.1 < l, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = ((Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < l).card : ℝ) := by
            simp
    refine hle_sum.trans ?_
    have hbij : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < l).card = l - k := by
      rw [← Nat.card_Ico k l]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_)
      · rw [Finset.mem_filter] at hi
        exact Finset.mem_Ico.mpr hi.2
      · rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, lt_of_lt_of_le hm.2 hl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    exact_mod_cast hbij.le

/-- Exact additive telescoping of unnormalized segment indicator counts across `[k, l) ⊆ [0, n)`. -/
theorem mul_segmentEmpiricalCdf_eq_sum {n : ℕ} (x : Fin n → ℝ) {k l : ℕ} (hkl : k ≤ l)
    (u : ℝ) :
    ((l - k : ℕ) : ℝ) * segmentEmpiricalCdf x k l u =
      ∑ i : Fin n with k ≤ i.1 ∧ i.1 < l, if x i ≤ u then (1 : ℝ) else 0 := by
  rcases hkl.eq_or_lt with rfl | hlt
  · have hemp : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ h ↦ Nat.not_lt_of_ge h.1 h.2
    simp [hemp]
  · have hne : ((l - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hlt).ne'
    rw [segmentEmpiricalCdf_def, mul_inv_cancel_left₀ hne]

/-- On the full sample `[0, n)` (`[NeZero n]`), `segmentEmpiricalCdf x 0 n` coincides with the
canonical empirical CDF `ProbabilityTheory.empiricalCdfOfFintype x`. -/
@[simp]
theorem segmentEmpiricalCdf_zero_full {n : ℕ} [NeZero n] (x : Fin n → ℝ) (u : ℝ) :
    segmentEmpiricalCdf x 0 n u = empiricalCdfOfFintype x u := by
  rw [segmentEmpiricalCdf_def, empiricalCdfOfFintype_apply]
  simp only [Nat.sub_zero, Fintype.card_fin, zero_le, true_and]
  congr 1
  rw [Finset.filter_true_of_mem (fun i _ ↦ i.2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ≤ u <;> simp [hi]

/-- Subblock extraction `(j : Fin (l - k)) ↦ x ⟨k + j.1, ...⟩` from `x : Fin n → α` on
`[k, l) ⊆ [0, n)`. -/
def subblockSample {n : ℕ} {α : Type*} (x : Fin n → α) (k l : ℕ) (hl : l ≤ n)
    (j : Fin (l - k)) : α :=
  x ⟨k + j.1, by omega⟩

@[simp, grind =]
theorem subblockSample_apply {n : ℕ} {α : Type*} (x : Fin n → α) (k l : ℕ) (hl : l ≤ n)
    (j : Fin (l - k)) :
    subblockSample x k l hl j = x ⟨k + j.1, by omega⟩ :=
  rfl

/-- For any nonempty subblock `k < l ≤ n`, `segmentEmpiricalCdf x k l` agrees with the canonical
empirical CDF `empiricalCdfOfFintype` of `subblockSample x k l hl`. -/
theorem segmentEmpiricalCdf_eq_empiricalCdfOfFintype {n : ℕ} (x : Fin n → ℝ) {k l : ℕ}
    [NeZero (l - k)] (hl : l ≤ n) (u : ℝ) :
    segmentEmpiricalCdf x k l u = empiricalCdfOfFintype (subblockSample x k l hl) u := by
  have hkl : k < l := Nat.lt_of_sub_pos (NeZero.pos (l - k))
  rw [segmentEmpiricalCdf_def, empiricalCdfOfFintype_apply, Fintype.card_fin]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) hi ↦ (⟨i.1 - k, ?_⟩ : Fin (l - k)))
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j _ ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_filter] at hi
    omega
  · rw [Finset.mem_filter] at hi₁ hi₂
    have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)
  · refine ⟨⟨k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact ⟨Nat.le_add_right k j.1, by dsimp; omega⟩
    · exact Fin.ext (by dsimp; omega)
  · rw [Finset.mem_filter] at hi
    have hidx : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i :=
      Fin.ext (Nat.add_sub_of_le hi.2.1)
    simp [subblockSample_apply, hidx, Set.indicator]

/-- For `k < l ≤ n`, the uniform supremum `⨆ u : ℝ, |segmentEmpiricalCdf x k l u - cdf μ u|`
equals `kolmogorovSmirnovDist (empiricalMeasureOfFintype (subblockSample x k l hl)) μ`. -/
theorem iSup_abs_segmentEmpiricalCdf_sub_cdf_eq_kolmogorovSmirnovDist {n : ℕ} (x : Fin n → ℝ)
    {k l : ℕ} [NeZero (l - k)] (hl : l ≤ n) (μ : Measure ℝ) :
    (⨆ u : ℝ, |segmentEmpiricalCdf x k l u - cdf μ u|) =
      kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (subblockSample x k l hl) : Measure ℝ) μ := by
  simp_rw [segmentEmpiricalCdf_eq_empiricalCdfOfFintype x hl, empiricalCdfOfFintype_def]
  rfl

/-- Single-segment clustering variance contribution
`(l - k) * ∫ F̂_k^l(u) * (1 - F̂_k^l(u)) dF̂_n(u)` on a sample `x : Fin n → ℝ`. -/
def singleSegmentVar {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) : ℝ :=
  ((l - k : ℕ) : ℝ) *
    ((n : ℝ)⁻¹ * ∑ j : Fin n, segmentEmpiricalCdf x k l (x j) *
      (1 - segmentEmpiricalCdf x k l (x j)))

lemma singleSegmentVar_def {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) :
    singleSegmentVar x k l =
      ((l - k : ℕ) : ℝ) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, segmentEmpiricalCdf x k l (x j) *
          (1 - segmentEmpiricalCdf x k l (x j))) :=
  rfl

/-- Rewriting `singleSegmentVar` as an integral over `[X_{(1)}, X_{(n)}]` against the canonical
empirical probability measure `empiricalMeasureOfFintype x`. -/
theorem singleSegmentVar_eq_setIntegral_orderStatistic {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (k l : ℕ) :
    singleSegmentVar x k l =
      ((l - k : ℕ) : ℝ) *
        ∫ u in Set.Icc (orderStatistic ⟨0, NeZero.pos n⟩ x)
          (orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ x),
          segmentEmpiricalCdf x k l u * (1 - segmentEmpiricalCdf x k l u)
          ∂(empiricalMeasureOfFintype x : Measure ℝ) := by
  have hn : 0 < n := NeZero.pos n
  let a := orderStatistic ⟨0, hn⟩ x
  let b := orderStatistic ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x
  have hmem (j : Fin n) : x j ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · have h0 : ⟨0, hn⟩ = (0 : Fin n) := rfl
      rw [show a = orderStatistic 0 x from congrArg (orderStatistic · x) h0, orderStatistic_zero]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    · cases n with
      | zero => omega
      | succ m =>
        have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
        rw [show b = orderStatistic (Fin.last m) x from congrArg (orderStatistic · x) hlast,
          orderStatistic_last]
        exact Finset.le_sup' (fun i ↦ x i) (Finset.mem_univ j)
  have hcompl : (empiricalMeasureOfFintype x : Measure ℝ) (Set.Icc a b)ᶜ = 0 := by
    rw [empiricalMeasureOfFintype_apply measurableSet_Icc.compl]
    have hzero : ∑ j : Fin n, (Set.Icc a b)ᶜ.indicator (1 : ℝ → ℝ≥0∞) (x j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (not_not.mpr (hmem j)) _
    rw [hzero, mul_zero]
  have hrestr : (empiricalMeasureOfFintype x : Measure ℝ).restrict (Set.Icc a b) =
      (empiricalMeasureOfFintype x : Measure ℝ) :=
    Measure.restrict_eq_self_of_ae_mem ((ae_iff).mpr hcompl)
  rw [hrestr, singleSegmentVar_def]
  congr 1
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fintype.card_fin, smul_eq_mul]

/-- Rewriting `singleSegmentVar` in terms of the sorted order statistics `orderStatistic u x`. -/
theorem singleSegmentVar_eq_sum_orderStatistic {n : ℕ} (x : Fin n → ℝ) (k l : ℕ) :
    singleSegmentVar x k l =
      ((l - k : ℕ) : ℝ) *
        ((n : ℝ)⁻¹ * ∑ u : Fin n, segmentEmpiricalCdf x k l (orderStatistic u x) *
          (1 - segmentEmpiricalCdf x k l (orderStatistic u x))) := by
  rw [singleSegmentVar_def]
  congr 2
  simp_rw [orderStatistic_def]
  exact ((Tuple.sort x).sum_comp Finset.univ (fun j ↦
    segmentEmpiricalCdf x k l (x j) * (1 - segmentEmpiricalCdf x k l (x j))) (by simp)).symm

/-- Between-point clustering variance sum `S_n(t_0, t_1, ..., t_m)` across `m` consecutive
intervals `[t_j, t_{j+1})`. -/
def betweenClusterVar {n m : ℕ} (x : Fin n → ℝ) (t : Fin (m + 1) → ℕ) : ℝ :=
  ∑ j : Fin m, singleSegmentVar x (t j.castSucc) (t j.succ)

lemma betweenClusterVar_def {n m : ℕ} (x : Fin n → ℝ) (t : Fin (m + 1) → ℕ) :
    betweenClusterVar x t = ∑ j : Fin m, singleSegmentVar x (t j.castSucc) (t j.succ) :=
  rfl

/-- Extension of an interior change-point tuple `τ : Fin L → ℕ` by endpoints `0` and `n`,
yielding `(0, τ_0, ..., τ_{L-1}, n) : Fin (L + 2) → ℕ`. -/
def extendEndpoints (n : ℕ) {L : ℕ} (τ : Fin L → ℕ) (i : Fin (L + 2)) : ℕ :=
  Fin.cases 0 (fun j ↦ Fin.lastCases n τ j) i

lemma extendEndpoints_def (n : ℕ) {L : ℕ} (τ : Fin L → ℕ) (i : Fin (L + 2)) :
    extendEndpoints n τ i = Fin.cases 0 (fun j ↦ Fin.lastCases n τ j) i :=
  rfl

@[simp, grind =]
theorem extendEndpoints_zero (n : ℕ) {L : ℕ} (τ : Fin L → ℕ) :
    extendEndpoints n τ 0 = 0 :=
  rfl

@[simp, grind =]
theorem extendEndpoints_last (n : ℕ) {L : ℕ} (τ : Fin L → ℕ) :
    extendEndpoints n τ (Fin.last (L + 1)) = n := by
  have hlast : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := by
    ext
    simp
  rw [hlast, extendEndpoints_def, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extendEndpoints_castSucc_succ (n : ℕ) {L : ℕ} (τ : Fin L → ℕ) (j : Fin L) :
    extendEndpoints n τ j.castSucc.succ = τ j := by
  simp [extendEndpoints]

/-- Nonparametric clustering-variance risk `R_n(τ'_1, ..., τ'_L)` for an ordered candidate
change-point sequence `τ : Fin L → ℕ`. -/
def clusterVarRisk {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ) : ℝ :=
  betweenClusterVar x (extendEndpoints n τ)

lemma clusterVarRisk_def {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ) :
    clusterVarRisk x τ = betweenClusterVar x (extendEndpoints n τ) :=
  rfl

/-- Unordered clustering-variance risk `R_n(τ'_{(1)}, ..., τ'_{(L)})` defined via the order
statistics `orderStatistic j τ` of `τ`. -/
def unorderedClusterVarRisk {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ) : ℝ :=
  clusterVarRisk x (fun j ↦ orderStatistic j τ)

lemma unorderedClusterVarRisk_def {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ) :
    unorderedClusterVarRisk x τ = clusterVarRisk x (fun j ↦ orderStatistic j τ) :=
  rfl

/-- When `τ` is monotone nondecreasing, `unorderedClusterVarRisk x τ` agrees with
`clusterVarRisk x τ`. -/
theorem unorderedClusterVarRisk_of_monotone {n L : ℕ} (x : Fin n → ℝ) {τ : Fin L → ℕ}
    (hτ : Monotone τ) :
    unorderedClusterVarRisk x τ = clusterVarRisk x τ := by
  rw [unorderedClusterVarRisk_def]
  congr 1
  ext j
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [orderStatistic_le_iff]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone hτ

/-- Population mixture distribution on `[0, θ̂]` for a single true scaled change point `θ ∈ (0, 1)`
and candidate `θ̂ ∈ (0, 1)`. -/
def popSingleChangeCdfLeft (θ θhat f1 f2 : ℝ) : ℝ :=
  (min θhat θ * f1 + max (θhat - θ) 0 * f2) / θhat

/-- Population mixture distribution on `(θ̂, 1]` for a single true scaled change point `θ ∈ (0, 1)`
and candidate `θ̂ ∈ (0, 1)`. -/
def popSingleChangeCdfRight (θ θhat f1 f2 : ℝ) : ℝ :=
  (max (θ - θhat) 0 * f1 + min (1 - θhat) (1 - θ) * f2) / (1 - θhat)

/-- Population single-change-point clustering variance at fixed threshold `u`,
`θ̂ F_{1, θ̂}(1 - F_{1, θ̂}) + (1 - θ̂) F_{2, θ̂}(1 - F_{2, θ̂})`. -/
def popSingleChangeClusterVar (θ θhat f1 f2 : ℝ) : ℝ :=
  θhat * popSingleChangeCdfLeft θ θhat f1 f2 * (1 - popSingleChangeCdfLeft θ θhat f1 f2) +
    (1 - θhat) * popSingleChangeCdfRight θ θhat f1 f2 *
      (1 - popSingleChangeCdfRight θ θhat f1 f2)

/-- Finite set of strictly increasing interior change-point sequences
`0 < τ_0 < τ_1 < ... < τ_{L-1} < n`. -/
def strictChangePointFinset (n L : ℕ) : Finset (Fin L → ℕ) :=
  ((Finset.univ : Finset (Fin L → Fin n)).image fun f i ↦ (f i).1).filter
    fun τ ↦ StrictMono τ ∧ ∀ i : Fin L, 0 < τ i ∧ τ i < n

@[simp, grind =]
theorem mem_strictChangePointFinset_iff {n L : ℕ} {τ : Fin L → ℕ} :
    τ ∈ strictChangePointFinset n L ↔
      StrictMono τ ∧ ∀ i : Fin L, 0 < τ i ∧ τ i < n := by
  simp only [strictChangePointFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hmono, hbnd⟩ ↦ ⟨⟨fun i ↦ ⟨τ i, (hbnd i).2⟩, rfl⟩, hmono, hbnd⟩⟩

/-- `strictChangePointFinset n L` is nonempty if and only if `L < n` (or `L = 0` for any `n`). -/
theorem strictChangePointFinset_nonempty_of_lt {n L : ℕ} (hLn : L < n) :
    (strictChangePointFinset n L).Nonempty := by
  refine ⟨fun i : Fin L ↦ i.1 + 1, mem_strictChangePointFinset_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · intro i j hij
    exact Nat.succ_lt_succ hij
  · exact ⟨Nat.succ_pos i.1, by omega⟩

/-- Minimum clustering-variance risk `min_{0 < τ'_1 < ... < τ'_L < n} R_n(τ'_1, ..., τ'_L)` for
fixed candidate count `L` (`0` when `strictChangePointFinset n L` is empty). -/
def minClusterVarRisk {n : ℕ} (x : Fin n → ℝ) (L : ℕ) : ℝ :=
  if h : (strictChangePointFinset n L).Nonempty then
    (strictChangePointFinset n L).inf' h (clusterVarRisk x)
  else 0

lemma minClusterVarRisk_def {n : ℕ} (x : Fin n → ℝ) (L : ℕ) :
    minClusterVarRisk x L =
      if h : (strictChangePointFinset n L).Nonempty then
        (strictChangePointFinset n L).inf' h (clusterVarRisk x)
      else 0 :=
  rfl

theorem minClusterVarRisk_le {n L : ℕ} (x : Fin n → ℝ) {τ : Fin L → ℕ}
    (hτ : τ ∈ strictChangePointFinset n L) :
    minClusterVarRisk x L ≤ clusterVarRisk x τ := by
  have hne : (strictChangePointFinset n L).Nonempty := ⟨τ, hτ⟩
  simp only [minClusterVarRisk, dite_eq_left hne]
  exact Finset.inf'_le (clusterVarRisk x) hτ

/-- Bayesian Information Criterion objective `BIC_L := min_{τ'} R_n(τ'_1, ..., τ'_L) + L * ζ_n`. -/
def bicObjective {n : ℕ} (x : Fin n → ℝ) (ζ : ℝ) (L : ℕ) : ℝ :=
  minClusterVarRisk x L + (L : ℝ) * ζ

lemma bicObjective_def {n : ℕ} (x : Fin n → ℝ) (ζ : ℝ) (L : ℕ) :
    bicObjective x ζ L = minClusterVarRisk x L + (L : ℝ) * ζ :=
  rfl

/-- Optimality predicate characterizing minimizers `τ ∈ strictChangePointFinset n L` of
`clusterVarRisk x` (which simultaneously minimize `clusterVarRisk x τ + L * ζ`). -/
def IsOptimalChangePoints {n L : ℕ} (x : Fin n → ℝ) (τ : Fin L → ℕ) : Prop :=
  τ ∈ strictChangePointFinset n L ∧
    ∀ τ' ∈ strictChangePointFinset n L, clusterVarRisk x τ ≤ clusterVarRisk x τ'

@[simp, grind =]
theorem isOptimalChangePoints_iff {n L : ℕ} {x : Fin n → ℝ} {τ : Fin L → ℕ} :
    IsOptimalChangePoints x τ ↔
      τ ∈ strictChangePointFinset n L ∧
        ∀ τ' ∈ strictChangePointFinset n L, clusterVarRisk x τ ≤ clusterVarRisk x τ' :=
  Iff.rfl

/-- Selected change-point estimator `𝒢_n(L) = argmin_{0 < τ'_1 < ... < τ'_L < n} R_n(τ')`. -/
def optimalChangePoints {n : ℕ} (x : Fin n → ℝ) (L : ℕ) : Fin L → ℕ :=
  if h : (strictChangePointFinset n L).Nonempty then
    (Finset.exists_min_image (strictChangePointFinset n L) (clusterVarRisk x) h).choose
  else fun _ ↦ 0

theorem optimalChangePoints_spec {n L : ℕ} (x : Fin n → ℝ) (hLn : L < n) :
    IsOptimalChangePoints x (optimalChangePoints x L) := by
  have hne := strictChangePointFinset_nonempty_of_lt hLn
  dsimp only [optimalChangePoints]
  rw [dite_eq_left hne]
  exact (Finset.exists_min_image (strictChangePointFinset n L) (clusterVarRisk x) hne).choose_spec

theorem clusterVarRisk_optimalChangePoints {n L : ℕ} (x : Fin n → ℝ) (hLn : L < n) :
    clusterVarRisk x (optimalChangePoints x L) = minClusterVarRisk x L := by
  have hspec := optimalChangePoints_spec x hLn
  have hne := strictChangePointFinset_nonempty_of_lt hLn
  refine le_antisymm ?_ (minClusterVarRisk_le x hspec.1)
  simp only [minClusterVarRisk, dite_eq_left hne, Finset.le_inf'_iff]
  exact hspec.2

/-- Optimality predicate characterizing minimizers `L ∈ Finset.Icc Lmin Kbar` of
`bicObjective x ζ`. -/
def IsOptimalChangeCount {n : ℕ} (x : Fin n → ℝ) (ζ : ℝ) (Lmin Kbar L : ℕ) : Prop :=
  L ∈ Finset.Icc Lmin Kbar ∧ ∀ L' ∈ Finset.Icc Lmin Kbar, bicObjective x ζ L ≤ bicObjective x ζ L'

@[simp, grind =]
theorem isOptimalChangeCount_iff {n : ℕ} {x : Fin n → ℝ} {ζ : ℝ} {Lmin Kbar L : ℕ} :
    IsOptimalChangeCount x ζ Lmin Kbar L ↔
      L ∈ Finset.Icc Lmin Kbar ∧
        ∀ L' ∈ Finset.Icc Lmin Kbar, bicObjective x ζ L ≤ bicObjective x ζ L' :=
  Iff.rfl

/-- Selected change-point count estimator `K̂_n := argmin_{0 ≤ L ≤ K̄} BIC_L`. -/
def optimalChangeCount {n : ℕ} (x : Fin n → ℝ) (ζ : ℝ) (Kbar : ℕ) : ℕ :=
  (Finset.exists_min_image (Finset.Icc 0 Kbar) (bicObjective x ζ)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le Kbar⟩⟩).choose

theorem optimalChangeCount_spec {n : ℕ} (x : Fin n → ℝ) (ζ : ℝ) (Kbar : ℕ) :
    IsOptimalChangeCount x ζ 0 Kbar (optimalChangeCount x ζ Kbar) :=
  (Finset.exists_min_image (Finset.Icc 0 Kbar) (bicObjective x ζ)
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le Kbar⟩⟩).choose_spec

/-- Localization ball `𝒞_K(δ)` of candidate change-point tuples `τ' ∈ strictChangePointFinset n K`
within distance `δ` of every true change point `τ_s`. -/
def changePointBall (n : ℕ) {K : ℕ} (τ : Fin K → ℕ) (δ : ℝ) : Set (Fin K → ℕ) :=
  {τ' | τ' ∈ strictChangePointFinset n K ∧ ∀ s : Fin K, |(τ' s : ℝ) - (τ s : ℝ)| ≤ δ}

@[simp, grind =]
theorem mem_changePointBall_iff {n K : ℕ} {τ τ' : Fin K → ℕ} {δ : ℝ} :
    τ' ∈ changePointBall n τ δ ↔
      τ' ∈ strictChangePointFinset n K ∧ ∀ s : Fin K, |(τ' s : ℝ) - (τ s : ℝ)| ≤ δ :=
  Iff.rfl

/-- Set `ℬ_r(L, δ)` of candidate `L`-change-point tuples whose entries all lie strictly farther
than `δ` from a given true change point `τ_r`. -/
def missedChangePointSet (n L : ℕ) (τr : ℕ) (δ : ℝ) : Set (Fin L → ℕ) :=
  {τ' | τ' ∈ strictChangePointFinset n L ∧ ∀ s : Fin L, δ < |(τ' s : ℝ) - (τr : ℝ)|}

@[simp, grind =]
theorem mem_missedChangePointSet_iff {n L : ℕ} {τr : ℕ} {δ : ℝ} {τ' : Fin L → ℕ} :
    τ' ∈ missedChangePointSet n L τr δ ↔
      τ' ∈ strictChangePointFinset n L ∧ ∀ s : Fin L, δ < |(τ' s : ℝ) - (τr : ℝ)| :=
  Iff.rfl

/-- Segment empirical `L²(F̂_n)` deviation
`ξ_m(k, l) := (l - k) ∫_{X_{(1)}}^{X_{(n)}} (F̂_k^l(u) - F_m(u))^2 dF̂_n(u)`. -/
def segmentCdfDeviation {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) (k l : ℕ) : ℝ :=
  ((l - k : ℕ) : ℝ) *
    ((n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - Fm (x j)) ^ 2)

lemma segmentCdfDeviation_def {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) (k l : ℕ) :
    segmentCdfDeviation x Fm k l =
      ((l - k : ℕ) : ℝ) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, (segmentEmpiricalCdf x k l (x j) - Fm (x j)) ^ 2) :=
  rfl

theorem segmentCdfDeviation_nonneg {n : ℕ} (x : Fin n → ℝ) (Fm : ℝ → ℝ) (k l : ℕ) :
    0 ≤ segmentCdfDeviation x Fm k l :=
  mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Scaled order-in-probability relation `Z_n = 𝒪_p(a_n, b_n, κ†)` at tolerance `ε`:
eventually `b_n * P_n(|Z_n| > κ† * a_n) ≤ ε`. -/
def IsOrderInProbAt {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) (Z : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (κd ε : ℝ) : Prop :=
  0 < κd ∧ ∀ᶠ n in atTop, b n * (P n).real {ω | κd * a n < |Z n ω|} ≤ ε

@[simp, grind =]
theorem isOrderInProbAt_iff {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} {Z : ℕ → Ω → ℝ}
    {a b : ℕ → ℝ} {κd ε : ℝ} :
    IsOrderInProbAt P Z a b κd ε ↔
      0 < κd ∧ ∀ᶠ n in atTop, b n * (P n).real {ω | κd * a n < |Z n ω|} ≤ ε :=
  Iff.rfl

/-- Uniform scaled order-in-probability family: for every `ε > 0`, there exists `κ† > 0` such that
`IsOrderInProbAt P Z a b κ† ε`. -/
def IsOrderInProb {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) (Z : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ κd : ℝ, IsOrderInProbAt P Z a b κd ε

end ClusteringRiskAndBIC

/-! ### 4. Standing Assumptions for Multi-Change-Point Detection -/

section StandingAssumptions

/-- Minimum gap `β_n := min_{0 ≤ m ≤ K_n} (τ_{m+1} - τ_m)` between consecutive change points
(including endpoints `0` and `n`). -/
def minSegmentGap (n : ℕ) {K : ℕ} (τ : Fin K → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (K + 1))).inf' Finset.univ_nonempty fun m ↦
    extendEndpoints n τ m.succ - extendEndpoints n τ m.castSucc

lemma minSegmentGap_def (n : ℕ) {K : ℕ} (τ : Fin K → ℕ) :
    minSegmentGap n τ =
      (Finset.univ : Finset (Fin (K + 1))).inf' Finset.univ_nonempty fun m ↦
        extendEndpoints n τ m.succ - extendEndpoints n τ m.castSucc :=
  rfl

theorem minSegmentGap_le_sub (n : ℕ) {K : ℕ} (τ : Fin K → ℕ) (m : Fin (K + 1)) :
    minSegmentGap n τ ≤ extendEndpoints n τ m.succ - extendEndpoints n τ m.castSucc :=
  Finset.inf'_le _ (Finset.mem_univ m)

/-- Every endpoint of `extendEndpoints n τ` is bounded by `n` whenever
`τ ∈ strictChangePointFinset n K`. -/
theorem extendEndpoints_le_of_mem_strictChangePointFinset {n K : ℕ} {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) (i : Fin (K + 2)) :
    extendEndpoints n τ i ≤ n := by
  refine Fin.cases (Nat.zero_le n) (fun j ↦ ?_) i
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · have hlast : (Fin.last K).succ = Fin.last (K + 1) := by ext; simp
    rw [hlast, extendEndpoints_last]
  · rw [extendEndpoints_castSucc_succ]
    exact ((mem_strictChangePointFinset_iff.mp hτ).2 r).2.le

/-- Whenever `1 ≤ minSegmentGap n τ`, `extendEndpoints n τ` is strictly increasing, `K < n`, and
`τ ∈ strictChangePointFinset n K`. -/
theorem mem_strictChangePointFinset_of_one_le_minSegmentGap {n K : ℕ} {τ : Fin K → ℕ}
    (hgap : 1 ≤ minSegmentGap n τ) :
    K < n ∧ StrictMono (extendEndpoints n τ) ∧ τ ∈ strictChangePointFinset n K := by
  have hstep (m : Fin (K + 1)) :
      extendEndpoints n τ m.castSucc < extendEndpoints n τ m.succ := by
    have h := hgap.trans (minSegmentGap_le_sub n τ m)
    omega
  have hmono : StrictMono (extendEndpoints n τ) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun m ↦ hstep m
  have hge (i : Fin (K + 2)) : i.1 ≤ extendEndpoints n τ i := by
    induction i using Fin.induction with
    | zero => simp
    | succ m ih =>
      have hm := hstep m
      have hsucc : m.succ.1 = m.1 + 1 := rfl
      have hcast : m.castSucc.1 = m.1 := rfl
      omega
  have hKn : K < n := by
    have hlast := hge (Fin.last (K + 1))
    simp only [Fin.val_last, extendEndpoints_last] at hlast
    omega
  refine ⟨hKn, hmono, mem_strictChangePointFinset_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · have hlt : i.castSucc.succ < j.castSucc.succ := Fin.succ_lt_succ_iff.mpr
      (Fin.castSucc_lt_castSucc_iff.mpr hij)
    simpa [extendEndpoints_castSucc_succ] using hmono hlt
  · have h0 : (0 : Fin (K + 2)) < i.castSucc.succ := Fin.succ_pos _
    have h1 : i.castSucc.succ < Fin.last (K + 1) :=
      Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)
    exact ⟨by simpa using hmono h0, by simpa using hmono h1⟩

/-- Piecewise stationary regenerating Markov triangular-array condition (`\eqref{eq:triangular}`
and Assumption 2 `\label{assume:regenerate-change}`): at each sample size `n` with
`τ n ∈ strictChangePointFinset n (K n)`, each segment `m : Fin (K n + 1)` (`[τ_m, τ_{m+1})`)
follows a stationary Markov chain `markovChainLaw (π n m) (κ n m)` whose kernel `(κ n m)` satisfies
Assumption 1 (`IsRegenerativeExpMoment`) with uniform exponential-moment bounds `(lamMin, M)`. -/
def IsMultiChangeRegenerative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ → ℕ) (τ : ∀ n, Fin (K n) → ℕ)
    (X : ∀ n, Fin n → Ω → ℝ) (κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ)
    (π : ∀ n, Fin (K n + 1) → Measure ℝ) (lamMin M : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  0 < lamMin ∧
  (∀ n (i : Fin n), Measurable (X n i)) ∧
  (∀ n, K n < n → τ n ∈ strictChangePointFinset n (K n)) ∧
  ∀ (n : ℕ) (hτ : τ n ∈ strictChangePointFinset n (K n)) (m : Fin (K n + 1)),
    let a := extendEndpoints n (τ n) m.castSucc
    let b := extendEndpoints n (τ n) m.succ
    let hb : b ≤ n := extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
    ∃ (_ : IsMarkovKernel (κ n m)) (_ : IsProbabilityMeasure (π n m))
      (C : Set ℝ) (hC : MeasurableSet C) (δ : ℝ) (hδ1 : δ ≤ 1) (Ψ : Measure ℝ)
      (hmin : IsSmallSetDoeblinMinorized (κ n m) C δ Ψ) (lam : ℝ),
      P.map (fun ω ↦ subblockSample (fun i ↦ X n i ω) a b hb) =
        (markovChainLaw (π n m) (κ n m)).map (fun y (j : Fin (b - a)) ↦ y j.1) ∧
      (κ n m).Invariant (π n m) ∧
      IsRegenerativeExpMoment (κ n m) hC δ hδ1 Ψ hmin lam ∧
      lamMin ≤ lam ∧
      ∫ ω, Real.exp (lam * regenCycleReal ω) ∂splitAtomLaw (κ n m) hC δ hδ1 Ψ hmin ≤ M

/-- Consistency grid condition: minimum segment length `β_n → ∞` and uniform almost-sure
convergence of the full-sample empirical CDF `F̂_n` to `cdf F` for a probability measure `F` whose
CDF lies in the convex hull of `{cdf (π n m)}` at each `n`. -/
def IsConsistentChangeGrid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ → ℕ) (τ : ∀ n, Fin (K n) → ℕ) (X : ∀ n, Fin n → Ω → ℝ)
    (π : ∀ n, Fin (K n + 1) → Measure ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧
  Tendsto (fun n ↦ minSegmentGap n (τ n)) atTop atTop ∧
  (∀ᵐ ω ∂P, TendstoUniformly
    (fun n u ↦ segmentEmpiricalCdf (fun i ↦ X n i ω) 0 n u) (cdf F) atTop) ∧
  (∃ N₀ : ℕ, ∀ n ≥ N₀, (cdf F : ℝ → ℝ) ∈
    convexHull ℝ (Set.range fun m : Fin (K n + 1) ↦ (cdf (π n m) : ℝ → ℝ)))

/-- Squared CDF jump `∫_0^1 (F_r(u) - F_{r+1}(u))^2 dF(u)` between consecutive segment
distributions `m_r` and `m_{r+1}` integrated against `F`. -/
def adjacentCdfSqDist (μ₁ μ₂ F : Measure ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂F

lemma adjacentCdfSqDist_def (μ₁ μ₂ F : Measure ℝ) :
    adjacentCdfSqDist μ₁ μ₂ F = ∫ u in Set.Icc (0 : ℝ) 1, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂F :=
  rfl

/-- Minimum signal strength `η_min(n) := min_{r : Fin (K n)} ∫_0^1 (F_r - F_{r+1})^2 dF` (`1` when
`K n = 0`). -/
def minSignalStrength {K : ℕ} (π : Fin (K + 1) → Measure ℝ) (F : Measure ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then
    (Finset.univ : Finset (Fin K)).inf' h fun r ↦
      adjacentCdfSqDist (π r.castSucc) (π r.succ) F
  else 1

/-- Identifiability condition: all segment distributions have `[0, 1]`-supported continuous CDFs,
adjacent distributions are distinct, and the minimum signal strength is uniformly bounded below by
`ηMin > 0`. -/
def IsIdentifiableChangeDist (K : ℕ → ℕ) (π : ∀ n, Fin (K n + 1) → Measure ℝ) (F : Measure ℝ)
    (ηMin : ℝ) : Prop :=
  0 < ηMin ∧ F (Set.Icc (0 : ℝ) 1) = 1 ∧
  (∀ n (m : Fin (K n + 1)), Continuous (cdf (π n m)) ∧ π n m (Set.Icc (0 : ℝ) 1) = 1) ∧
  (∀ n (r : Fin (K n)), cdf (π n r.castSucc) ≠ cdf (π n r.succ)) ∧
  (∀ n (r : Fin (K n)), ηMin ≤ adjacentCdfSqDist (π n r.castSucc) (π n r.succ) F)

end StandingAssumptions

end Papers.arxiv_2607_12369
