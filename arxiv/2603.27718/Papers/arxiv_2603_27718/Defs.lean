module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Exchangeability.Family

/-!
# Core Definitions for Induced Replication and Model Assessment

This module defines the shared mathematical objects, statistics, parametric density families,
matched-pair inferential structures, and induced-replication predicates studied in H. S. Battey
and N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`), formalized
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».negLogScore`, `fisherStatistic`, `fisherCompStatistic`,
  `chiSqCdf`, `fisherTwoSidedTail`, `fisherConfidenceSet`, `fisherRejectionSet`: Fisher combination
  test statistics and two-sided `(1 - α)` confidence and level-`α` rejection sets (`eqConfSet`).
* `Papers.«arxiv-2603.27718».powerPerturbPDFReal`, `powerPerturbMeasure`: the one-parameter
  power-law perturbation family `(1 - ϑ) u ^ (-ϑ)` on `(0, 1)`.
* `Papers.«arxiv-2603.27718».pairLaw`, `IsJointDensity`, `IsSupportedJointDensity`: bivariate
  probability measures induced by joint Lebesgue densities on `ℝ × ℝ`.
* `Papers.«arxiv-2603.27718».IsCoSufficientStat`, `IsParamCoSufficientStat`,
  `IsNuisanceFreeTransform`, `IsParamNuisanceFreeTransform`: the four matched-pair replication
  structures (`structureSuff1`, `structureSuff2`, `structureTrasform1`, `structureTrasform2`),
  together with induced replicates `replicate1`–`replicate4` and equivalence classes
  `equivClass1`–`equivClass4` (`secEquiv`).
* `Papers.«arxiv-2603.27718».propExpPairDensity`, `propExpPairMeasure`,
  `additiveExpPairDensity`, `additiveExpPairMeasure`, `weibullPairMeasure`: canonical matched-pair
  laws for proportional exponential, additive exponential, and proportional Weibull models.
* `Papers.«arxiv-2603.27718».IsExchangeabilityInducing`, `IsReplicationInducing`,
  `IsNuisanceFreeReplInducing`, `IsInterestReplicationInducing`,
  `IsRandomizedReplicationInducing`: formalizations of Definitions 3.1–3.3 and 7.1
  (`defExchInducement`, `defReplInducement`, `defWeakReplInducement`, `defExtReplInducement`).

## Source correspondence

* `inducedRepl20261115.tex` Example 2.2 (`exIntro`, `gamma2lambda`, `eqBC2020`), lines 183–211.
* `inducedRepl20261115.tex` Section 3 (`secInduced`, `defExchInducement`, `defReplInducement`,
  `defWeakReplInducement`), lines 255–277.
* `inducedRepl20261115.tex` Section 4.1 (`secFormulation`, `eqConfSet`, `eqIntParts`),
  lines 288–310.
* `inducedRepl20261115.tex` Section 4.2 (`secTwo`, `eqPara`), lines 313–329.
* `inducedRepl20261115.tex` Section 4.3 (`secEstimateParam`, `eqHatVersion`), lines 361–387.
* `inducedRepl20261115.tex` Section 6.1 (`exIntroCont`, `exampleAdditiveRate`, `structureSuff1`,
  `structureSuff2`, `structureTrasform1`, `structureTrasform2`, `propPairs`), lines 506–581.
* `inducedRepl20261115.tex` Section 6.2 (`exampleTrueWeibull`) and Appendix F.3
  (`exampleTrueAdditive`), lines 601–620 and 1172–1198.
* `inducedRepl20261115.tex` Section 7 (`defExtReplInducement`), lines 656–658.
* `inducedRepl20261115.tex` Appendix E (`secEquiv`), lines 1074–1118.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal

/-! ### Fisher combination statistics and confidence sets -/

/-- Negative-logarithm score `R = -log u` applied to a uniform-scale replicate `u`. -/
noncomputable def negLogScore (u : ℝ) : ℝ := -Real.log u

theorem negLogScore_def : negLogScore = fun u ↦ -Real.log u := by rfl

@[simp]
theorem negLogScore_apply (u : ℝ) : negLogScore u = -Real.log u := by rfl

/-- Fisher's combination statistic `-2 ∑ j, log (U j)` for `m` replicates `U : Fin m → ℝ`. -/
noncomputable def fisherStatistic {m : ℕ} (U : Fin m → ℝ) : ℝ :=
  -2 * ∑ j, Real.log (U j)

theorem fisherStatistic_def {m : ℕ} :
    fisherStatistic (m := m) = fun U ↦ -2 * ∑ j, Real.log (U j) := by rfl

@[simp]
theorem fisherStatistic_apply {m : ℕ} (U : Fin m → ℝ) :
    fisherStatistic U = -2 * ∑ j, Real.log (U j) := by rfl

/-- Complementary Fisher combination statistic `-2 ∑ j, log (1 - U j)` sensitive to departures near
`1`. -/
noncomputable def fisherCompStatistic {m : ℕ} (U : Fin m → ℝ) : ℝ :=
  -2 * ∑ j, Real.log (1 - U j)

theorem fisherCompStatistic_def {m : ℕ} :
    fisherCompStatistic (m := m) = fun U ↦ -2 * ∑ j, Real.log (1 - U j) := by rfl

@[simp]
theorem fisherCompStatistic_apply {m : ℕ} (U : Fin m → ℝ) :
    fisherCompStatistic U = -2 * ∑ j, Real.log (1 - U j) := by rfl

/-- Cumulative distribution function `G_df` of the `χ²_df` distribution `chiSquaredMeasure df`. -/
noncomputable def chiSqCdf (df : ℕ) (x : ℝ) : ℝ :=
  cdf (chiSquaredMeasure (df : ℝ)) x

theorem chiSqCdf_def (df : ℕ) :
    chiSqCdf df = fun x ↦ cdf (chiSquaredMeasure (df : ℝ)) x := by rfl

@[simp]
theorem chiSqCdf_apply (df : ℕ) (x : ℝ) :
    chiSqCdf df x = cdf (chiSquaredMeasure (df : ℝ)) x := by rfl

/-- Minimum of the lower and upper `χ²_{2m}` tail probabilities `min(G_{2m}(r), 1 - G_{2m}(r))`. -/
noncomputable def fisherTwoSidedTail (m : ℕ) (r : ℝ) : ℝ :=
  min (chiSqCdf (2 * m) r) (1 - chiSqCdf (2 * m) r)

theorem fisherTwoSidedTail_def (m : ℕ) :
    fisherTwoSidedTail m = fun r ↦ min (chiSqCdf (2 * m) r) (1 - chiSqCdf (2 * m) r) := by rfl

@[simp]
theorem fisherTwoSidedTail_apply (m : ℕ) (r : ℝ) :
    fisherTwoSidedTail m r = min (chiSqCdf (2 * m) r) (1 - chiSqCdf (2 * m) r) := by rfl

/-- Two-sided Fisher confidence set of nominal coverage `1 - α`, retaining parameter values `ψ₀`
whose two-sided `χ²_{2m}` tail strictly exceeds `α / 2` (equivalently `2 min{p, 1 - p} > α`,
`\eqref{eqConfSet}`, `inducedRepl20261115.tex:294-296`). -/
def fisherConfidenceSet {Ψ : Type*} {m : ℕ} (U : Ψ → Fin m → ℝ) (α : ℝ) : Set Ψ :=
  {ψ₀ | α / 2 < fisherTwoSidedTail m (fisherStatistic (U ψ₀))}

theorem fisherConfidenceSet_def {Ψ : Type*} {m : ℕ} (U : Ψ → Fin m → ℝ) (α : ℝ) :
    fisherConfidenceSet U α = {ψ₀ | α / 2 < fisherTwoSidedTail m (fisherStatistic (U ψ₀))} := by
  rfl

@[simp]
theorem mem_fisherConfidenceSet_iff {Ψ : Type*} {m : ℕ} {U : Ψ → Fin m → ℝ} {α : ℝ} {ψ₀ : Ψ} :
    ψ₀ ∈ fisherConfidenceSet U α ↔ α / 2 < fisherTwoSidedTail m (fisherStatistic (U ψ₀)) := by
  rfl

/-- Two-sided level-`α` Fisher rejection region complement to `fisherConfidenceSet`. -/
def fisherRejectionSet {Ψ : Type*} {m : ℕ} (U : Ψ → Fin m → ℝ) (α : ℝ) : Set Ψ :=
  {ψ₀ | fisherTwoSidedTail m (fisherStatistic (U ψ₀)) ≤ α / 2}

theorem fisherRejectionSet_def {Ψ : Type*} {m : ℕ} (U : Ψ → Fin m → ℝ) (α : ℝ) :
    fisherRejectionSet U α = {ψ₀ | fisherTwoSidedTail m (fisherStatistic (U ψ₀)) ≤ α / 2} := by
  rfl

@[simp]
theorem mem_fisherRejectionSet_iff {Ψ : Type*} {m : ℕ} {U : Ψ → Fin m → ℝ} {α : ℝ} {ψ₀ : Ψ} :
    ψ₀ ∈ fisherRejectionSet U α ↔ fisherTwoSidedTail m (fisherStatistic (U ψ₀)) ≤ α / 2 := by
  rfl

/-! ### Power-law perturbation family on `(0, 1)` -/

/-- Density `(1 - ϑ) u ^ (-ϑ)` on `(0, 1)` modelling directional departures from uniformity toward
zero for `0 < ϑ < 1`. -/
noncomputable def powerPerturbPDFReal (ϑ u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then (1 - ϑ) * u ^ (-ϑ) else 0

theorem powerPerturbPDFReal_def (ϑ : ℝ) :
    powerPerturbPDFReal ϑ = fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then (1 - ϑ) * u ^ (-ϑ) else 0 := by rfl

@[simp]
theorem powerPerturbPDFReal_apply (ϑ u : ℝ) :
    powerPerturbPDFReal ϑ u = if u ∈ Ioo (0 : ℝ) 1 then (1 - ϑ) * u ^ (-ϑ) else 0 := by rfl

/-- Measure on `ℝ` with Lebesgue density `powerPerturbPDFReal ϑ`. -/
noncomputable def powerPerturbMeasure (ϑ : ℝ) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (powerPerturbPDFReal ϑ u))

theorem powerPerturbMeasure_def (ϑ : ℝ) :
    powerPerturbMeasure ϑ =
      volume.withDensity (fun u ↦ ENNReal.ofReal (powerPerturbPDFReal ϑ u)) := by rfl

/-! ### Bivariate joint densities and matched-pair inferential structures -/

/-- Bivariate measure on `ℝ × ℝ` induced by a Lebesgue density `g(y₁, y₀)` on `(Y₁, Y₀)`. -/
noncomputable def pairLaw (g : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (g y))

theorem pairLaw_def (g : ℝ × ℝ → ℝ) :
    pairLaw g = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by rfl

/-- Predicate asserting that `g : ℝ × ℝ → ℝ` is a measurable nonnegative probability density on
`ℝ × ℝ` with unit integral. -/
def IsJointDensity (g : ℝ × ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ y, 0 ≤ g y) ∧ ∫ y, g y = 1

theorem isJointDensity_def (g : ℝ × ℝ → ℝ) :
    IsJointDensity g ↔ Measurable g ∧ (∀ y, 0 ≤ g y) ∧ ∫ y, g y = 1 := by rfl

@[simp]
theorem isJointDensity_iff (g : ℝ × ℝ → ℝ) :
    IsJointDensity g ↔ Measurable g ∧ (∀ y, 0 ≤ g y) ∧ ∫ y, g y = 1 := by rfl

/-- Predicate asserting that `g : ℝ × ℝ → ℝ` is a joint probability density supported inside `dom`.
-/
def IsSupportedJointDensity (dom : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : Prop :=
  IsJointDensity g ∧ ∀ y, y ∉ dom → g y = 0

theorem isSupportedJointDensity_def (dom : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    IsSupportedJointDensity dom g ↔ IsJointDensity g ∧ ∀ y, y ∉ dom → g y = 0 := by rfl

@[simp]
theorem isSupportedJointDensity_iff (dom : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    IsSupportedJointDensity dom g ↔ IsJointDensity g ∧ ∀ y, y ∉ dom → g y = 0 := by rfl

/-- First co-sufficiency structure for matched pairs on domain `dom`: a parameter-free statistic
`s(y₁, y₀)` with coordinate reconstruction `(sv, y₁) ↦ (y₁, y₀Inv sv y₁)` and Jacobian `jac sv y₁`
is sufficient for the nuisance parameter `γ`, with `γ`-free conditional density `fCond ψ sv` and
conditional distribution function `FCond ψ sv` continuous and bijective onto `(0, 1)` on `suppY₁ sv`
and injective in `ψ`. -/
structure IsCoSufficientStat {Γ Ψ : Type*} (dom : Set (ℝ × ℝ)) (f : Γ → Ψ → ℝ × ℝ → ℝ)
    (s : ℝ × ℝ → ℝ) (y₀Inv : ℝ → ℝ → ℝ) (jac : ℝ → ℝ → ℝ)
    (suppS : Set ℝ) (suppY₁ : ℝ → Set ℝ)
    (fCond FCond : Ψ → ℝ → ℝ → ℝ) : Prop where
  /-- Every model member is a valid joint probability density supported on `dom`. -/
  isSupportedDensity : ∀ γ ψ, IsSupportedJointDensity dom (f γ ψ)
  /-- Measurability of the conditioning statistic `s`. -/
  measurable_stat : Measurable s
  /-- Measurability of the conditional cumulative distribution function `(y₁, sv) ↦ FCond ψ sv y₁`.
  -/
  measurable_condCDF : ∀ ψ, Measurable (fun p : ℝ × ℝ ↦ FCond ψ p.2 p.1)
  /-- Change-of-variables pushforward for `(Y₁, s(Y₁, Y₀))` under any density supported on `dom`. -/
  integral_stat_change : ∀ g : ℝ × ℝ → ℝ, IsSupportedJointDensity dom g →
    ∀ h : ℝ × ℝ → ℝ, Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) →
      ∫ y, h (y.1, s y) * g y =
        ∫ sv in suppS, ∫ y₁ in suppY₁ sv, h (y₁, sv) * (g (y₁, y₀Inv sv y₁) * |jac sv y₁|)
  /-- Measurability of the sufficient-statistic support `suppS`. -/
  measurableSet_suppS : MeasurableSet suppS
  /-- Conditional density nonnegativity. -/
  fCond_nonneg : ∀ ψ sv y₁, 0 ≤ fCond ψ sv y₁
  /-- Conditional density vanishes outside `suppY₁ sv`. -/
  fCond_eq_zero_of_notMem : ∀ ψ sv y₁, y₁ ∉ suppY₁ sv → fCond ψ sv y₁ = 0
  /-- Sufficiency factorization: for every `sv ∈ suppS`, the conditional density of `Y₁` given
  `S = sv` under `f γ ψ` equals `fCond ψ sv`, independent of `γ`. -/
  condDensity_eq : ∀ γ ψ, ∀ sv ∈ suppS,
    0 < (∫ w in suppY₁ sv, f γ ψ (w, y₀Inv sv w) * |jac sv w|) ∧
      ∀ y₁ ∈ suppY₁ sv,
        (f γ ψ (y₁, y₀Inv sv y₁) * |jac sv y₁|) /
          (∫ w in suppY₁ sv, f γ ψ (w, y₀Inv sv w) * |jac sv w|) = fCond ψ sv y₁
  /-- `FCond ψ sv` is the cumulative integral of `fCond ψ sv`. -/
  condCDF_eq_integral : ∀ ψ, ∀ sv ∈ suppS, ∀ y₁,
    FCond ψ sv y₁ = ∫ w in Iic y₁, fCond ψ sv w
  /-- Continuity of `y₁ ↦ FCond ψ sv y₁` for each `ψ` and `sv ∈ suppS`. -/
  continuous_condCDF : ∀ ψ, ∀ sv ∈ suppS, Continuous (FCond ψ sv)
  /-- Monotonicity of `y₁ ↦ FCond ψ sv y₁`. -/
  monotone_condCDF : ∀ ψ, ∀ sv ∈ suppS, Monotone (FCond ψ sv)
  /-- Preimage of `(0, 1)` under `FCond ψ sv` equals the open conditional support `suppY₁ sv`. -/
  preimage_Ioo_eq : ∀ ψ, ∀ sv ∈ suppS, FCond ψ sv ⁻¹' Ioo 0 1 = suppY₁ sv
  /-- Bijectivity of `FCond ψ sv` from `suppY₁ sv` onto `(0, 1)`. -/
  bijOn_supp : ∀ ψ, ∀ sv ∈ suppS, BijOn (FCond ψ sv) (suppY₁ sv) (Ioo 0 1)
  /-- Positive Lebesgue measure of `suppS`. -/
  suppS_pos : 0 < volume suppS
  /-- Openness and nonemptiness of each conditional support `suppY₁ sv` for `sv ∈ suppS`. -/
  isOpen_suppY₁ : ∀ sv ∈ suppS, IsOpen (suppY₁ sv) ∧ (suppY₁ sv).Nonempty
  /-- Injectivity of `ψ ↦ FCond ψ sv y₁` at interior points `y₁ ∈ suppY₁ sv`. -/
  injective_param : ∀ sv ∈ suppS, ∀ y₁ ∈ suppY₁ sv, Function.Injective (fun ψ ↦ FCond ψ sv y₁)

/-- Second co-sufficiency structure for matched pairs on domain `dom`: parallels
`IsCoSufficientStat`, except that the sufficient statistic `s ψ₀` (and its coordinate reconstruction
`y₀Inv ψ₀`, Jacobian `jac ψ₀`, and fiber support `suppY₁ ψ₀`) depends on the postulated interest
parameter `ψ₀`. -/
structure IsParamCoSufficientStat {Γ Ψ : Type*} (dom : Set (ℝ × ℝ)) (f : Γ → Ψ → ℝ × ℝ → ℝ)
    (s : Ψ → ℝ × ℝ → ℝ) (y₀Inv : Ψ → ℝ → ℝ → ℝ) (jac : Ψ → ℝ → ℝ → ℝ)
    (suppS : Ψ → Set ℝ) (suppY₁ : Ψ → ℝ → Set ℝ)
    (fCond FCond : Ψ → ℝ → ℝ → ℝ) : Prop where
  /-- Every model member is a valid joint probability density supported on `dom`. -/
  isSupportedDensity : ∀ γ ψ, IsSupportedJointDensity dom (f γ ψ)
  /-- Measurability of the parameter-indexed statistic `s ψ₀`. -/
  measurable_stat : ∀ ψ₀, Measurable (s ψ₀)
  /-- Measurability of the conditional cumulative distribution function. -/
  measurable_condCDF : ∀ ψ₀, Measurable (fun p : ℝ × ℝ ↦ FCond ψ₀ p.2 p.1)
  /-- Change-of-variables pushforward for `(Y₁, s ψ₀ (Y₁, Y₀))` under any density on `dom`. -/
  integral_stat_change : ∀ ψ₀ (g : ℝ × ℝ → ℝ), IsSupportedJointDensity dom g →
    ∀ h : ℝ × ℝ → ℝ, Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) →
      ∫ y, h (y.1, s ψ₀ y) * g y =
        ∫ sv in suppS ψ₀, ∫ y₁ in suppY₁ ψ₀ sv,
          h (y₁, sv) * (g (y₁, y₀Inv ψ₀ sv y₁) * |jac ψ₀ sv y₁|)
  /-- Measurability of the sufficient-statistic support `suppS ψ₀`. -/
  measurableSet_suppS : ∀ ψ₀, MeasurableSet (suppS ψ₀)
  /-- Conditional density nonnegativity. -/
  fCond_nonneg : ∀ ψ₀ sv y₁, 0 ≤ fCond ψ₀ sv y₁
  /-- Conditional density vanishes outside `suppY₁ ψ₀ sv`. -/
  fCond_eq_zero_of_notMem : ∀ ψ₀ sv y₁, y₁ ∉ suppY₁ ψ₀ sv → fCond ψ₀ sv y₁ = 0
  /-- Sufficiency factorization at the matching parameter `ψ₀`. -/
  condDensity_diag : ∀ γ ψ₀, ∀ sv ∈ suppS ψ₀,
    0 < (∫ w in suppY₁ ψ₀ sv, f γ ψ₀ (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) ∧
      ∀ y₁ ∈ suppY₁ ψ₀ sv,
        (f γ ψ₀ (y₁, y₀Inv ψ₀ sv y₁) * |jac ψ₀ sv y₁|) /
          (∫ w in suppY₁ ψ₀ sv, f γ ψ₀ (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) = fCond ψ₀ sv y₁
  /-- `FCond ψ₀ sv` is the cumulative integral of `fCond ψ₀ sv`. -/
  condCDF_eq_integral : ∀ ψ₀, ∀ sv ∈ suppS ψ₀, ∀ y₁,
    FCond ψ₀ sv y₁ = ∫ w in Iic y₁, fCond ψ₀ sv w
  /-- Continuity of `y₁ ↦ FCond ψ₀ sv y₁`. -/
  continuous_condCDF : ∀ ψ₀, ∀ sv ∈ suppS ψ₀, Continuous (FCond ψ₀ sv)
  /-- Monotonicity of `y₁ ↦ FCond ψ₀ sv y₁`. -/
  monotone_condCDF : ∀ ψ₀, ∀ sv ∈ suppS ψ₀, Monotone (FCond ψ₀ sv)
  /-- Preimage of `(0, 1)` under `FCond ψ₀ sv` equals `suppY₁ ψ₀ sv`. -/
  preimage_Ioo_eq : ∀ ψ₀, ∀ sv ∈ suppS ψ₀, FCond ψ₀ sv ⁻¹' Ioo 0 1 = suppY₁ ψ₀ sv
  /-- Bijectivity of `FCond ψ₀ sv` from `suppY₁ ψ₀ sv` onto `(0, 1)`. -/
  bijOn_supp : ∀ ψ₀, ∀ sv ∈ suppS ψ₀, BijOn (FCond ψ₀ sv) (suppY₁ ψ₀ sv) (Ioo 0 1)
  /-- Parameter identifiability under almost-everywhere equality of conditional densities. -/
  identifiable_param : ∀ γ ψ_star ψ₀,
    (∀ᵐ sv ∂(volume.restrict (suppS ψ₀)),
      0 < (∫ w in suppY₁ ψ₀ sv, f γ ψ_star (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) →
      ∀ᵐ y₁ ∂(volume.restrict (suppY₁ ψ₀ sv)),
        (f γ ψ_star (y₁, y₀Inv ψ₀ sv y₁) * |jac ψ₀ sv y₁|) /
          (∫ w in suppY₁ ψ₀ sv, f γ ψ_star (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) =
            fCond ψ₀ sv y₁) → ψ_star = ψ₀

/-- First transformation structure for matched pairs on domain `dom`: a parameter-free
transformation `t(y₁, y₀)` has a `γ`-free cumulative distribution function `F_Z ψ` under `f γ ψ`
that is continuous, bijective from `suppZ` onto `(0, 1)`, and injective in `ψ` at every `z ∈ suppZ`.
-/
structure IsNuisanceFreeTransform {Γ Ψ : Type*} (dom : Set (ℝ × ℝ)) (f : Γ → Ψ → ℝ × ℝ → ℝ)
    (t : ℝ × ℝ → ℝ) (suppZ : Set ℝ) (F_Z : Ψ → ℝ → ℝ) : Prop where
  /-- Every model member is a valid joint probability density supported on `dom`. -/
  isSupportedDensity : ∀ γ ψ, IsSupportedJointDensity dom (f γ ψ)
  /-- Measurability of the transformation `t`. -/
  measurable_transform : Measurable t
  /-- Nuisance-free induced distribution function of `Z = t(Y₁, Y₀)` under `f γ ψ`. -/
  cdf_map_eq : ∀ γ ψ, ⇑(cdf ((pairLaw (f γ ψ)).map t)) = F_Z ψ
  /-- Continuity of `z ↦ F_Z ψ z` for each `ψ`. -/
  continuous_cdf : ∀ ψ, Continuous (F_Z ψ)
  /-- Monotonicity of `z ↦ F_Z ψ z` for each `ψ`. -/
  monotone_cdf : ∀ ψ, Monotone (F_Z ψ)
  /-- Preimage of `(0, 1)` under `F_Z ψ` equals `suppZ`. -/
  preimage_Ioo_eq : ∀ ψ, F_Z ψ ⁻¹' Ioo 0 1 = suppZ
  /-- Bijectivity of `F_Z ψ` from `suppZ` onto `(0, 1)`. -/
  bijOn_supp : ∀ ψ, BijOn (F_Z ψ) suppZ (Ioo 0 1)
  /-- Nonemptiness of the open support `suppZ`. -/
  supp_nonempty : suppZ.Nonempty
  /-- Injectivity of `ψ ↦ F_Z ψ z` for every `z ∈ suppZ`. -/
  injective_param : ∀ z ∈ suppZ, Function.Injective (fun ψ ↦ F_Z ψ z)

/-- Second transformation structure for matched pairs on domain `dom`: parallels
`IsNuisanceFreeTransform`, except that the nuisance-eliminating transformation `t ψ₀` depends on the
postulated parameter `ψ₀`. -/
structure IsParamNuisanceFreeTransform {Γ Ψ : Type*} (dom : Set (ℝ × ℝ)) (f : Γ → Ψ → ℝ × ℝ → ℝ)
    (t : Ψ → ℝ × ℝ → ℝ) (suppZ : Ψ → Set ℝ) (F_Z : Ψ → ℝ → ℝ) : Prop where
  /-- Every model member is a valid joint probability density supported on `dom`. -/
  isSupportedDensity : ∀ γ ψ, IsSupportedJointDensity dom (f γ ψ)
  /-- Measurability of each parameter-indexed transformation `t ψ₀`. -/
  measurable_transform : ∀ ψ₀, Measurable (t ψ₀)
  /-- Nuisance-free induced distribution function of `Z(ψ₀) = t ψ₀ (Y₁, Y₀)` under `f γ ψ₀`. -/
  cdf_map_diag : ∀ γ ψ₀, ⇑(cdf ((pairLaw (f γ ψ₀)).map (t ψ₀))) = F_Z ψ₀
  /-- Continuity of `z ↦ F_Z ψ₀ z` for each `ψ₀`. -/
  continuous_cdf : ∀ ψ₀, Continuous (F_Z ψ₀)
  /-- Monotonicity of `z ↦ F_Z ψ₀ z` for each `ψ₀`. -/
  monotone_cdf : ∀ ψ₀, Monotone (F_Z ψ₀)
  /-- Preimage of `(0, 1)` under `F_Z ψ₀` equals `suppZ ψ₀`. -/
  preimage_Ioo_eq : ∀ ψ₀, F_Z ψ₀ ⁻¹' Ioo 0 1 = suppZ ψ₀
  /-- Bijectivity of `F_Z ψ₀` from `suppZ ψ₀` onto `(0, 1)`. -/
  bijOn_supp : ∀ ψ₀, BijOn (F_Z ψ₀) (suppZ ψ₀) (Ioo 0 1)
  /-- Parameter identifiability: if `t ψ₀` under `f γ ψ_star` has cumulative distribution function
  `F_Z ψ₀`, then `ψ_star = ψ₀`. -/
  identifiable_param : ∀ γ ψ_star ψ₀,
    ⇑(cdf ((pairLaw (f γ ψ_star)).map (t ψ₀))) = F_Z ψ₀ → ψ_star = ψ₀

/-- Induced replicate `U^{(1)}(ψ₀) = F_{Y₁ | S}(Y₁ | s(Y₁, Y₀); ψ₀)` for the first co-sufficiency
structure. -/
def replicate1 {Ψ : Type*} (s : ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ) (y : ℝ × ℝ) : ℝ :=
  FCond ψ₀ (s y) y.1

theorem replicate1_def {Ψ : Type*} (s : ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ) :
    replicate1 s FCond ψ₀ = fun y ↦ FCond ψ₀ (s y) y.1 := by rfl

@[simp]
theorem replicate1_apply {Ψ : Type*} (s : ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ)
    (y : ℝ × ℝ) : replicate1 s FCond ψ₀ y = FCond ψ₀ (s y) y.1 := by rfl

/-- Induced replicate `U^{(2)}(ψ₀) = F_{Y₁ | S(ψ₀)}(Y₁ | s(ψ₀)(Y₁, Y₀))` for the second
co-sufficiency structure. -/
def replicate2 {Ψ : Type*} (s : Ψ → ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ)
    (y : ℝ × ℝ) : ℝ :=
  FCond ψ₀ (s ψ₀ y) y.1

theorem replicate2_def {Ψ : Type*} (s : Ψ → ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ) :
    replicate2 s FCond ψ₀ = fun y ↦ FCond ψ₀ (s ψ₀ y) y.1 := by rfl

@[simp]
theorem replicate2_apply {Ψ : Type*} (s : Ψ → ℝ × ℝ → ℝ) (FCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ)
    (y : ℝ × ℝ) : replicate2 s FCond ψ₀ y = FCond ψ₀ (s ψ₀ y) y.1 := by rfl

/-- Induced replicate `U^{(3)}(ψ₀) = F_Z(t(Y₁, Y₀); ψ₀)` for the first transformation structure. -/
def replicate3 {Ψ : Type*} (t : ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) (y : ℝ × ℝ) : ℝ :=
  F_Z ψ₀ (t y)

theorem replicate3_def {Ψ : Type*} (t : ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) :
    replicate3 t F_Z ψ₀ = fun y ↦ F_Z ψ₀ (t y) := by rfl

@[simp]
theorem replicate3_apply {Ψ : Type*} (t : ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) (y : ℝ × ℝ) :
    replicate3 t F_Z ψ₀ y = F_Z ψ₀ (t y) := by rfl

/-- Induced replicate `U^{(4)}(ψ₀) = F_{Z(ψ₀)}(t(ψ₀)(Y₁, Y₀))` for the second transformation
structure. -/
def replicate4 {Ψ : Type*} (t : Ψ → ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) (y : ℝ × ℝ) : ℝ :=
  F_Z ψ₀ (t ψ₀ y)

theorem replicate4_def {Ψ : Type*} (t : Ψ → ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) :
    replicate4 t F_Z ψ₀ = fun y ↦ F_Z ψ₀ (t ψ₀ y) := by rfl

@[simp]
theorem replicate4_apply {Ψ : Type*} (t : Ψ → ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ)
    (y : ℝ × ℝ) : replicate4 t F_Z ψ₀ y = F_Z ψ₀ (t ψ₀ y) := by rfl

/-- Conditional-density equivalence class `ℰ^{(1)}(ψ₀)` for the first co-sufficiency structure:
joint densities `g` supported on `dom` whose conditional density of `Y₁` given `S = sv` equals
`fCond ψ₀ sv` almost everywhere on positive-marginal fibers. -/
def equivClass1 {Ψ : Type*} (dom : Set (ℝ × ℝ)) (y₀Inv : ℝ → ℝ → ℝ) (jac : ℝ → ℝ → ℝ)
    (suppS : Set ℝ) (suppY₁ : ℝ → Set ℝ) (fCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ) :
    Set (ℝ × ℝ → ℝ) :=
  {g | IsSupportedJointDensity dom g ∧
    ∀ᵐ sv ∂(volume.restrict suppS),
      0 < (∫ w in suppY₁ sv, g (w, y₀Inv sv w) * |jac sv w|) →
      ∀ᵐ y₁ ∂(volume.restrict (suppY₁ sv)),
        (g (y₁, y₀Inv sv y₁) * |jac sv y₁|) /
          (∫ w in suppY₁ sv, g (w, y₀Inv sv w) * |jac sv w|) = fCond ψ₀ sv y₁}

theorem mem_equivClass1_iff {Ψ : Type*} {dom : Set (ℝ × ℝ)} {y₀Inv : ℝ → ℝ → ℝ}
    {jac : ℝ → ℝ → ℝ} {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ} {fCond : Ψ → ℝ → ℝ → ℝ}
    {ψ₀ : Ψ} {g : ℝ × ℝ → ℝ} :
    g ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀ ↔
      IsSupportedJointDensity dom g ∧
        ∀ᵐ sv ∂(volume.restrict suppS),
          0 < (∫ w in suppY₁ sv, g (w, y₀Inv sv w) * |jac sv w|) →
          ∀ᵐ y₁ ∂(volume.restrict (suppY₁ sv)),
            (g (y₁, y₀Inv sv y₁) * |jac sv y₁|) /
              (∫ w in suppY₁ sv, g (w, y₀Inv sv w) * |jac sv w|) = fCond ψ₀ sv y₁ := by rfl

/-- Conditional-density equivalence class `ℰ^{(2)}(ψ₀)` for the second co-sufficiency structure:
joint densities `g` supported on `dom` whose conditional density of `Y₁` given `S(ψ₀) = sv` equals
`fCond ψ₀ sv` almost everywhere on positive-marginal fibers. -/
def equivClass2 {Ψ : Type*} (dom : Set (ℝ × ℝ)) (y₀Inv : Ψ → ℝ → ℝ → ℝ)
    (jac : Ψ → ℝ → ℝ → ℝ) (suppS : Ψ → Set ℝ) (suppY₁ : Ψ → ℝ → Set ℝ)
    (fCond : Ψ → ℝ → ℝ → ℝ) (ψ₀ : Ψ) : Set (ℝ × ℝ → ℝ) :=
  {g | IsSupportedJointDensity dom g ∧
    ∀ᵐ sv ∂(volume.restrict (suppS ψ₀)),
      0 < (∫ w in suppY₁ ψ₀ sv, g (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) →
      ∀ᵐ y₁ ∂(volume.restrict (suppY₁ ψ₀ sv)),
        (g (y₁, y₀Inv ψ₀ sv y₁) * |jac ψ₀ sv y₁|) /
          (∫ w in suppY₁ ψ₀ sv, g (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) = fCond ψ₀ sv y₁}

theorem mem_equivClass2_iff {Ψ : Type*} {dom : Set (ℝ × ℝ)} {y₀Inv : Ψ → ℝ → ℝ → ℝ}
    {jac : Ψ → ℝ → ℝ → ℝ} {suppS : Ψ → Set ℝ} {suppY₁ : Ψ → ℝ → Set ℝ}
    {fCond : Ψ → ℝ → ℝ → ℝ} {ψ₀ : Ψ} {g : ℝ × ℝ → ℝ} :
    g ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀ ↔
      IsSupportedJointDensity dom g ∧
        ∀ᵐ sv ∂(volume.restrict (suppS ψ₀)),
          0 < (∫ w in suppY₁ ψ₀ sv, g (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) →
          ∀ᵐ y₁ ∂(volume.restrict (suppY₁ ψ₀ sv)),
            (g (y₁, y₀Inv ψ₀ sv y₁) * |jac ψ₀ sv y₁|) /
              (∫ w in suppY₁ ψ₀ sv, g (w, y₀Inv ψ₀ sv w) * |jac ψ₀ sv w|) = fCond ψ₀ sv y₁ := by
  rfl

/-- Marginal-distribution equivalence class `ℰ^{(3)}(ψ₀)` for the first transformation structure:
joint densities `g` supported on `dom` under which `Z = t(Y₁, Y₀)` has cumulative distribution
function `F_Z ψ₀`. -/
def equivClass3 {Ψ : Type*} (dom : Set (ℝ × ℝ)) (t : ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) :
    Set (ℝ × ℝ → ℝ) :=
  {g | IsSupportedJointDensity dom g ∧ ⇑(cdf ((pairLaw g).map t)) = F_Z ψ₀}

@[simp]
theorem mem_equivClass3_iff {Ψ : Type*} {dom : Set (ℝ × ℝ)} {t : ℝ × ℝ → ℝ}
    {F_Z : Ψ → ℝ → ℝ} {ψ₀ : Ψ} {g : ℝ × ℝ → ℝ} :
    g ∈ equivClass3 dom t F_Z ψ₀ ↔
      IsSupportedJointDensity dom g ∧ ⇑(cdf ((pairLaw g).map t)) = F_Z ψ₀ := by rfl

/-- Marginal-distribution equivalence class `ℰ^{(4)}(ψ₀)` for the second transformation structure:
joint densities `g` supported on `dom` under which `Z(ψ₀) = t ψ₀ (Y₁, Y₀)` has cumulative
distribution function `F_Z ψ₀`. -/
def equivClass4 {Ψ : Type*} (dom : Set (ℝ × ℝ)) (t : Ψ → ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ)
    (ψ₀ : Ψ) : Set (ℝ × ℝ → ℝ) :=
  {g | IsSupportedJointDensity dom g ∧ ⇑(cdf ((pairLaw g).map (t ψ₀))) = F_Z ψ₀}

@[simp]
theorem mem_equivClass4_iff {Ψ : Type*} {dom : Set (ℝ × ℝ)} {t : Ψ → ℝ × ℝ → ℝ}
    {F_Z : Ψ → ℝ → ℝ} {ψ₀ : Ψ} {g : ℝ × ℝ → ℝ} :
    g ∈ equivClass4 dom t F_Z ψ₀ ↔
      IsSupportedJointDensity dom g ∧ ⇑(cdf ((pairLaw g).map (t ψ₀))) = F_Z ψ₀ := by rfl

/-! ### Canonical matched-pair parametric models and statistics -/

/-- Joint density of `(Y₁, Y₀)` under the proportional exponential matched-pair model with treated
rate `γ * ψ` and untreated rate `γ`. -/
noncomputable def propExpPairDensity (γ ψ : ℝ) (y : ℝ × ℝ) : ℝ :=
  if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ * ψ) y.1 * exponentialPDFReal γ y.2 else 0

theorem propExpPairDensity_def (γ ψ : ℝ) :
    propExpPairDensity γ ψ = fun y ↦
      if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ * ψ) y.1 * exponentialPDFReal γ y.2 else 0 :=
  by rfl

@[simp]
theorem propExpPairDensity_apply (γ ψ : ℝ) (y : ℝ × ℝ) :
    propExpPairDensity γ ψ y =
      if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ * ψ) y.1 * exponentialPDFReal γ y.2 else 0 :=
  by rfl

/-- Product probability law `(expMeasure (γ * ψ)).prod (expMeasure γ)` of `(Y₁, Y₀)` in the
proportional exponential matched-pair model. -/
noncomputable def propExpPairMeasure (γ ψ : ℝ) : Measure (ℝ × ℝ) :=
  (expMeasure (γ * ψ)).prod (expMeasure γ)

theorem propExpPairMeasure_def (γ ψ : ℝ) :
    propExpPairMeasure γ ψ = (expMeasure (γ * ψ)).prod (expMeasure γ) := by rfl

/-- Parameter-indexed sufficient statistic `S(ψ₀) = Y₀ + Y₁ * ψ₀` for `γ` in the proportional
exponential matched-pair model. -/
def propExpSuffStat (ψ₀ : ℝ) (y : ℝ × ℝ) : ℝ := y.2 + y.1 * ψ₀

theorem propExpSuffStat_def (ψ₀ : ℝ) :
    propExpSuffStat ψ₀ = fun y ↦ y.2 + y.1 * ψ₀ := by rfl

@[simp]
theorem propExpSuffStat_apply (ψ₀ : ℝ) (y : ℝ × ℝ) :
    propExpSuffStat ψ₀ y = y.2 + y.1 * ψ₀ := by rfl

/-- Induced co-sufficient replicate `U(ψ₀) = Y₁ * ψ₀ / (Y₀ + Y₁ * ψ₀)` in the proportional
exponential matched-pair model. -/
noncomputable def propExpReplicate (ψ₀ : ℝ) (y : ℝ × ℝ) : ℝ :=
  y.1 * ψ₀ / propExpSuffStat ψ₀ y

theorem propExpReplicate_def (ψ₀ : ℝ) :
    propExpReplicate ψ₀ = fun y ↦ y.1 * ψ₀ / propExpSuffStat ψ₀ y := by rfl

@[simp]
theorem propExpReplicate_apply (ψ₀ : ℝ) (y : ℝ × ℝ) :
    propExpReplicate ψ₀ y = y.1 * ψ₀ / (y.2 + y.1 * ψ₀) := by rfl

/-- Pairwise ratio transformation `Z = Y₁ / Y₀` eliminating scale nuisance parameters. -/
noncomputable def ratioStat (y : ℝ × ℝ) : ℝ := y.1 / y.2

theorem ratioStat_def : ratioStat = fun y ↦ y.1 / y.2 := by rfl

@[simp]
theorem ratioStat_apply (y : ℝ × ℝ) : ratioStat y = y.1 / y.2 := by rfl

/-- Nuisance-free density `ψ / (1 + ψ z)²` on `(0, ∞)` of `Z = Y₁ / Y₀` under the proportional
exponential model. -/
noncomputable def propExpRatioPDF (ψ z : ℝ) : ℝ :=
  if 0 < z then ψ / (1 + ψ * z) ^ 2 else 0

theorem propExpRatioPDF_def (ψ : ℝ) :
    propExpRatioPDF ψ = fun z ↦ if 0 < z then ψ / (1 + ψ * z) ^ 2 else 0 := by rfl

@[simp]
theorem propExpRatioPDF_apply (ψ z : ℝ) :
    propExpRatioPDF ψ z = if 0 < z then ψ / (1 + ψ * z) ^ 2 else 0 := by rfl

/-- Nuisance-free cumulative distribution function `ψ z / (1 + ψ z)` on `(0, ∞)` of `Z = Y₁ / Y₀`
under the proportional exponential model. -/
noncomputable def propExpRatioCDF (ψ z : ℝ) : ℝ :=
  if 0 < z then ψ * z / (1 + ψ * z) else 0

theorem propExpRatioCDF_def (ψ : ℝ) :
    propExpRatioCDF ψ = fun z ↦ if 0 < z then ψ * z / (1 + ψ * z) else 0 := by rfl

@[simp]
theorem propExpRatioCDF_apply (ψ z : ℝ) :
    propExpRatioCDF ψ z = if 0 < z then ψ * z / (1 + ψ * z) else 0 := by rfl

/-- Joint density of `(Y₁, Y₀)` under the additive exponential matched-pair model with treated rate
`γ + Δ` and untreated rate `γ`. -/
noncomputable def additiveExpPairDensity (γ Δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ + Δ) y.1 * exponentialPDFReal γ y.2 else 0

theorem additiveExpPairDensity_def (γ Δ : ℝ) :
    additiveExpPairDensity γ Δ = fun y ↦
      if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ + Δ) y.1 * exponentialPDFReal γ y.2 else 0 :=
  by rfl

@[simp]
theorem additiveExpPairDensity_apply (γ Δ : ℝ) (y : ℝ × ℝ) :
    additiveExpPairDensity γ Δ y =
      if 0 < y.1 ∧ 0 < y.2 then exponentialPDFReal (γ + Δ) y.1 * exponentialPDFReal γ y.2 else 0 :=
  by rfl

/-- Product probability law `(expMeasure (γ + Δ)).prod (expMeasure γ)` of `(Y₁, Y₀)` in the additive
exponential matched-pair model. -/
noncomputable def additiveExpPairMeasure (γ Δ : ℝ) : Measure (ℝ × ℝ) :=
  (expMeasure (γ + Δ)).prod (expMeasure γ)

theorem additiveExpPairMeasure_def (γ Δ : ℝ) :
    additiveExpPairMeasure γ Δ = (expMeasure (γ + Δ)).prod (expMeasure γ) := by rfl

/-- Pairwise sum statistic `S = Y₁ + Y₀` sufficient for `γ` in the additive exponential model. -/
def pairSumStat (y : ℝ × ℝ) : ℝ := y.1 + y.2

theorem pairSumStat_def : pairSumStat = fun y ↦ y.1 + y.2 := by rfl

@[simp]
theorem pairSumStat_apply (y : ℝ × ℝ) : pairSumStat y = y.1 + y.2 := by rfl

/-- Conditional distribution function `(1 - exp (-Δ y)) / (1 - exp (-Δ s))` (with continuous limit
`y / s` at `Δ = 0`) of `Y₁` given `Y₁ + Y₀ = s > 0` in the additive exponential model. -/
noncomputable def additiveExpCondCDF (Δ s y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if s ≤ y then 1
  else if Δ = 0 then y / s
  else (1 - Real.exp (-Δ * y)) / (1 - Real.exp (-Δ * s))

theorem additiveExpCondCDF_def (Δ s y : ℝ) :
    additiveExpCondCDF Δ s y =
      if y ≤ 0 then 0
      else if s ≤ y then 1
      else if Δ = 0 then y / s
      else (1 - Real.exp (-Δ * y)) / (1 - Real.exp (-Δ * s)) := by rfl

/-- Induced co-sufficient replicate `U(Δ) = F_{Y₁ | S}(Y₁ | Y₁ + Y₀; Δ)` in the additive exponential
matched-pair model. -/
noncomputable def additiveExpReplicate (Δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  additiveExpCondCDF Δ (pairSumStat y) y.1

theorem additiveExpReplicate_def (Δ : ℝ) :
    additiveExpReplicate Δ = fun y ↦ additiveExpCondCDF Δ (pairSumStat y) y.1 := by rfl

@[simp]
theorem additiveExpReplicate_apply (Δ : ℝ) (y : ℝ × ℝ) :
    additiveExpReplicate Δ y = additiveExpCondCDF Δ (y.1 + y.2) y.1 := by rfl

/-- Scale parameter `rate ^ (-ς⁻¹)` converting proportional-hazard Weibull rate `rate` and shape `ς`
to `TauCeti.Probability.weibullMeasure ς scale`, where `P(Y > y) = exp (-rate * y ^ ς)`. -/
noncomputable def weibullRateScale (ς rate : ℝ) : ℝ := rate ^ (-ς⁻¹)

theorem weibullRateScale_def (ς rate : ℝ) :
    weibullRateScale ς rate = rate ^ (-ς⁻¹) := by rfl

@[simp]
theorem weibullRateScale_apply (ς rate : ℝ) :
    weibullRateScale ς rate = rate ^ (-ς⁻¹) := by rfl

/-- Product probability law of `(Y₁, Y₀)` under the proportional-rates Weibull matched-pair model
with shape `ς`, untreated rate `γ`, and treated rate `γ * ψ`. -/
noncomputable def weibullPairMeasure (ς γ ψ : ℝ) : Measure (ℝ × ℝ) :=
  (weibullMeasure ς (weibullRateScale ς (γ * ψ))).prod
    (weibullMeasure ς (weibullRateScale ς γ))

theorem weibullPairMeasure_def (ς γ ψ : ℝ) :
    weibullPairMeasure ς γ ψ =
      (weibullMeasure ς (weibullRateScale ς (γ * ψ))).prod
        (weibullMeasure ς (weibullRateScale ς γ)) := by rfl

/-- Density `ψ ς z ^ (ς - 1) / (1 + ψ z ^ ς)²` on `(0, ∞)` of `Z = Y₁ / Y₀` under the proportional
Weibull matched-pair model. -/
noncomputable def weibullRatioPDF (ς ψ z : ℝ) : ℝ :=
  if 0 < z then ψ * ς * z ^ (ς - 1) / (1 + ψ * z ^ ς) ^ 2 else 0

theorem weibullRatioPDF_def (ς ψ : ℝ) :
    weibullRatioPDF ς ψ =
      fun z ↦ if 0 < z then ψ * ς * z ^ (ς - 1) / (1 + ψ * z ^ ς) ^ 2 else 0 := by rfl

@[simp]
theorem weibullRatioPDF_apply (ς ψ z : ℝ) :
    weibullRatioPDF ς ψ z =
      if 0 < z then ψ * ς * z ^ (ς - 1) / (1 + ψ * z ^ ς) ^ 2 else 0 := by rfl

/-- Cumulative distribution function `ψ z ^ ς / (1 + ψ z ^ ς)` on `(0, ∞)` of `Z = Y₁ / Y₀` under
the proportional Weibull matched-pair model. -/
noncomputable def weibullRatioCDF (ς ψ z : ℝ) : ℝ :=
  if 0 < z then ψ * z ^ ς / (1 + ψ * z ^ ς) else 0

theorem weibullRatioCDF_def (ς ψ : ℝ) :
    weibullRatioCDF ς ψ = fun z ↦ if 0 < z then ψ * z ^ ς / (1 + ψ * z ^ ς) else 0 := by rfl

@[simp]
theorem weibullRatioCDF_apply (ς ψ z : ℝ) :
    weibullRatioCDF ς ψ z = if 0 < z then ψ * z ^ ς / (1 + ψ * z ^ ς) else 0 := by rfl

/-! ### Induced exchangeability and replication (Definitions 3.1–3.3 and 7.1) -/

/-- Definition 3.1 (`defExchInducement`, `inducedRepl20261115.tex:262-264`): under a postulated
model family `M : Θ → Measure Ω`, independent outcomes `Y₁, ..., Yₙ` (with `1 < m ≤ n`) are
mapped by a parameter-free rule `h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')` to an exchangeable tuple
`(V₁, ..., Vₘ)` (`ExchangeableFamily (M θ) V`) for every parameter value `θ : Θ`. -/
structure IsExchangeabilityInducing {Ω Θ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] (M : Θ → Measure Ω) {n m : ℕ}
    (Y : Fin n → Ω → 𝔽) (h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')) : Prop where
  /-- At least two induced replicates (`1 < m`). -/
  hm_gt : 1 < m
  /-- Induced replicate count does not exceed input sample dimension (`m ≤ n`). -/
  hm_le : m ≤ n
  /-- Almost-everywhere measurability of the input outcomes `Yᵢ` under each `M θ`. -/
  aemeasurable_Y : ∀ θ i, AEMeasurable (Y i) (M θ)
  /-- Measurability of the parameter-free inducing transformation `h₀`. -/
  measurable_h₀ : Measurable h₀
  /-- Mutual independence of the input outcomes `Y₁, ..., Yₙ` under every `M θ`. -/
  indep_Y : ∀ θ, iIndepFun (fun i ω ↦ Y i ω) (M θ)
  /-- Exchangeability of `(V₁, ..., Vₘ)` under every `M θ`. -/
  exchangeable_V : ∀ θ, ExchangeableFamily (M θ) (fun j ω ↦ h₀ (fun i ↦ Y i ω) j)

/-- Definition 3.2 (`defReplInducement`, `inducedRepl20261115.tex:266-268`): `h₀` is
replication-inducing under `M` if, in `IsExchangeabilityInducing`, the induced variables
`V₁, ..., Vₘ` are independent and identically distributed under every postulated distribution
`M θ`. -/
structure IsReplicationInducing {Ω Θ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] (M : Θ → Measure Ω) {n m : ℕ}
    (Y : Fin n → Ω → 𝔽) (h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')) : Prop where
  /-- At least two induced replicates (`1 < m`). -/
  hm_gt : 1 < m
  /-- Induced replicate count does not exceed input sample dimension (`m ≤ n`). -/
  hm_le : m ≤ n
  /-- Almost-everywhere measurability of the input outcomes `Yᵢ` under each `M θ`. -/
  aemeasurable_Y : ∀ θ i, AEMeasurable (Y i) (M θ)
  /-- Measurability of the parameter-free inducing transformation `h₀`. -/
  measurable_h₀ : Measurable h₀
  /-- Mutual independence of the input outcomes `Y₁, ..., Yₙ` under every `M θ`. -/
  indep_Y : ∀ θ, iIndepFun (fun i ω ↦ Y i ω) (M θ)
  /-- Mutual independence of the induced replicates `(V₁, ..., Vₘ)` under every `M θ`. -/
  indep_V : ∀ θ, iIndepFun (fun j ω ↦ h₀ (fun i ↦ Y i ω) j) (M θ)
  /-- Identical distribution across all induced replicates `V₁, ..., Vₘ` under every `M θ`. -/
  identDistrib_V : ∀ θ j k,
    IdentDistrib (fun ω ↦ h₀ (fun i ↦ Y i ω) j) (fun ω ↦ h₀ (fun i ↦ Y i ω) k) (M θ) (M θ)

/-- Semiparametric nuisance-free induced replication (`inducedRepl20261115.tex:272`): under
`M : Γ → Ψ → Measure Ω`, the parameter-free rule `h₀` is replication-inducing and the common
marginal law `ν ψ` of the replicates depends at most on the interest parameter `ψ : Ψ`, not on
the nuisance parameter `γ : Γ`. -/
def IsNuisanceFreeReplInducing {Ω Γ Ψ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] (M : Γ → Ψ → Measure Ω) {n m : ℕ}
    (Y : Fin n → Ω → 𝔽) (h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')) : Prop :=
  IsReplicationInducing (fun θ : Γ × Ψ ↦ M θ.1 θ.2) Y h₀ ∧
    ∃ ν : Ψ → Measure 𝔽', ∀ γ ψ j, HasLaw (fun ω ↦ h₀ (fun i ↦ Y i ω) j) (ν ψ) (M γ ψ)

theorem isNuisanceFreeReplInducing_def {Ω Γ Ψ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] (M : Γ → Ψ → Measure Ω) {n m : ℕ}
    (Y : Fin n → Ω → 𝔽) (h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')) :
    IsNuisanceFreeReplInducing M Y h₀ ↔
      IsReplicationInducing (fun θ : Γ × Ψ ↦ M θ.1 θ.2) Y h₀ ∧
        ∃ ν : Ψ → Measure 𝔽', ∀ γ ψ j,
          HasLaw (fun ω ↦ h₀ (fun i ↦ Y i ω) j) (ν ψ) (M γ ψ) := by rfl

@[simp]
theorem isNuisanceFreeReplInducing_iff {Ω Γ Ψ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] {M : Γ → Ψ → Measure Ω} {n m : ℕ}
    {Y : Fin n → Ω → 𝔽} {h₀ : (Fin n → 𝔽) → (Fin m → 𝔽')} :
    IsNuisanceFreeReplInducing M Y h₀ ↔
      IsReplicationInducing (fun θ : Γ × Ψ ↦ M θ.1 θ.2) Y h₀ ∧
        ∃ ν : Ψ → Measure 𝔽', ∀ γ ψ j,
          HasLaw (fun ω ↦ h₀ (fun i ↦ Y i ω) j) (ν ψ) (M γ ψ) := by rfl

/-- Definition 3.3 (`defWeakReplInducement`, `inducedRepl20261115.tex:275-277`): `h₀` is
interest-dependent replication-inducing under a semiparametric model `M : Γ → Ψ → Measure Ω` if
`h₀ : Ψ → (Fin n → 𝔽) → (Fin m → 𝔽')` depends only on `ψ` (not on the nuisance parameter `γ`)
and, evaluated at `ψ_star`, produces i.i.d. replicates `V₁(ψ_star), ..., Vₘ(ψ_star)` under
`M γ ψ_star` whose marginal law `ν ψ_star` is free of `γ`. -/
structure IsInterestReplicationInducing {Ω Γ Ψ 𝔽 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝔽] [MeasurableSpace 𝔽'] (M : Γ → Ψ → Measure Ω) {n m : ℕ}
    (Y : Fin n → Ω → 𝔽) (h₀ : Ψ → (Fin n → 𝔽) → (Fin m → 𝔽')) : Prop where
  /-- At least two induced replicates (`1 < m`). -/
  hm_gt : 1 < m
  /-- Induced replicate count does not exceed input sample dimension (`m ≤ n`). -/
  hm_le : m ≤ n
  /-- Almost-everywhere measurability of the input outcomes `Yᵢ` under each `M γ ψ`. -/
  aemeasurable_Y : ∀ γ ψ i, AEMeasurable (Y i) (M γ ψ)
  /-- Measurability of the `ψ`-indexed inducing map `h₀ ψ`. -/
  measurable_h₀ : ∀ ψ, Measurable (h₀ ψ)
  /-- Mutual independence of the input outcomes `Y₁, ..., Yₙ` under every `M γ ψ`. -/
  indep_Y : ∀ γ ψ, iIndepFun (fun i ω ↦ Y i ω) (M γ ψ)
  /-- Mutual independence of the replicates `V_j(ψ_star)` under `M γ ψ_star`. -/
  indep_V : ∀ γ ψ_star, iIndepFun (fun j ω ↦ h₀ ψ_star (fun i ↦ Y i ω) j) (M γ ψ_star)
  /-- Nuisance-free identical distribution of `V_j(ψ_star)` under `M γ ψ_star`. -/
  nuisanceFree_V : ∃ ν : Ψ → Measure 𝔽', ∀ γ ψ_star j,
    HasLaw (fun ω ↦ h₀ ψ_star (fun i ↦ Y i ω) j) (ν ψ_star) (M γ ψ_star)

/-- Definition 7.1 (`defExtReplInducement`, `inducedRepl20261115.tex:656-658`): under a
postulated model `M : Θ → Measure Ω`, external random variables `𝔜₁, ..., 𝔜ₘ` (either
mutually independent and independent of `Y` as in Rasines & Young (2023), or generated
conditionally given `Y` as in Ramdas (2025)) combine with `Y` via `h₀ : 𝒴 → 𝔼 → 𝔽'` to yield
i.i.d. replicates `V_tilde j = h₀ Y (𝔜 j)` under every `M θ`. -/
structure IsRandomizedReplicationInducing {Ω Θ 𝒴 𝔼 𝔽' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝔼] [MeasurableSpace 𝔽'] (M : Θ → Measure Ω)
    {m : ℕ} (Y : Ω → 𝒴) (𝔜 : Fin m → Ω → 𝔼) (h₀ : 𝒴 → 𝔼 → 𝔽') : Prop where
  /-- At least two randomized replicates (`1 < m`). -/
  hm_gt : 1 < m
  /-- Almost-everywhere measurability of `Y` under `M θ`. -/
  aemeasurable_Y : ∀ θ, AEMeasurable Y (M θ)
  /-- Almost-everywhere measurability of external sources `𝔜ⱼ` under `M θ`. -/
  aemeasurable_ext : ∀ θ j, AEMeasurable (𝔜 j) (M θ)
  /-- Joint measurability of the inducing map `h₀`. -/
  measurable_h₀ : Measurable (Function.uncurry h₀)
  /-- Mutual independence of the induced replicates `V_tilde j = h₀ Y (𝔜 j)` under `M θ`. -/
  indep_V : ∀ θ, iIndepFun (fun j ω ↦ h₀ (Y ω) (𝔜 j ω)) (M θ)
  /-- Identical distribution across `V_tilde₁, ..., V_tildeₘ` under every `M θ`. -/
  identDistrib_V : ∀ θ j k,
    IdentDistrib (fun ω ↦ h₀ (Y ω) (𝔜 j ω)) (fun ω ↦ h₀ (Y ω) (𝔜 k ω)) (M θ) (M θ)

/-- Rasines--Young (2023) independent external-randomization side condition: the external sources
`𝔜₁, ..., 𝔜ₘ` are mutually independent and independent of `Y` under every `M θ`. -/
def IsIndependentExtRandomization {Ω Θ 𝒴 𝔼 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝔼] (M : Θ → Measure Ω) {m : ℕ}
    (Y : Ω → 𝒴) (𝔜 : Fin m → Ω → 𝔼) : Prop :=
  (∀ θ, iIndepFun 𝔜 (M θ)) ∧ ∀ θ, (fun ω j ↦ 𝔜 j ω) ⟂ᵢ[M θ] Y

theorem isIndependentExtRandomization_def {Ω Θ 𝒴 𝔼 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝔼] (M : Θ → Measure Ω) {m : ℕ}
    (Y : Ω → 𝒴) (𝔜 : Fin m → Ω → 𝔼) :
    IsIndependentExtRandomization M Y 𝔜 ↔
      (∀ θ, iIndepFun 𝔜 (M θ)) ∧ ∀ θ, (fun ω j ↦ 𝔜 j ω) ⟂ᵢ[M θ] Y := by rfl

@[simp]
theorem isIndependentExtRandomization_iff {Ω Θ 𝒴 𝔼 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝔼] {M : Θ → Measure Ω} {m : ℕ}
    {Y : Ω → 𝒴} {𝔜 : Fin m → Ω → 𝔼} :
    IsIndependentExtRandomization M Y 𝔜 ↔
      (∀ θ, iIndepFun 𝔜 (M θ)) ∧ ∀ θ, (fun ω j ↦ 𝔜 j ω) ⟂ᵢ[M θ] Y := by rfl

end Papers.arxiv_2603_27718
