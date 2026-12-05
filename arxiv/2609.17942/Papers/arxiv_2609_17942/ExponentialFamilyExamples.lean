module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2609_17942.OrientationDiscovery
public import Papers.arxiv_2609_17942.OrientationIdentifiability

/-!
# Concrete Exponential-Family Benchmarks and Three-Node Within-MEC Identifiability

This module constructs normalized `OneParamExpFamily` instances for all seven regular one-parameter
exponential families of Table 1 together with the two-point Bernoulli family, proves their
bivariate identifiability and non-identifiability benchmarks at $s \ge 3$ and $s = 2$, and
instantiates multivariate within-MEC orientation identifiability (Theorem 5) across all seven
Table 1 families as well as isolated-edge non-identifiability (Theorem 6) on concrete three-node
mixed causal DAGs from `arXiv:2609.17942v1` under standard Lean axioms:

1. **Normalized regular one-parameter exponential-family instances**:
   `poissonExpFamily` (counting measure on $\mathbb{N} \subseteq \mathbb{R}$),
   `exponentialExpFamily` (Lebesgue `volume` on $[0, \infty)$),
   `gaussianFixedVarExpFamily` (Lebesgue `volume` on $\mathbb{R}$ for arbitrary fixed variance
   $\sigma^2 > 0$, plus the unit-variance specialization `gaussianUnitVarExpFamily`),
   `gammaFixedShapeExpFamily` (Lebesgue `volume` on $(0, \infty)$ for fixed shape $\alpha > 0$),
   `binomialExpFamily` (counting measure on $\{0, \dots, n\} \subseteq \mathbb{R}$ for $n \ge 3$),
   `pascalExpFamily` (counting measure on $\mathbb{N} \subseteq \mathbb{R}$ for $r \ge 1$),
   `gammaFixedRateExpFamily` (Lebesgue `volume` on $(0, \infty)$ for arbitrary fixed rate
   $\beta > 0$ with non-affine sufficient statistic $T(x) = \log x$), and
   `bernoulliTwoPointExpFamily` (counting measure on $\{0, 1\}$), each equipped with `@[simp]`
   field projection lemmas.
2. **Bivariate identifiability ($s \ge 3$) and two-category ($s = 2$) dichotomy benchmarks**:
   distributional identifiability for $s \ge 3$ across all seven multi-point Table 1 families;
   non-identifiability at $s = 2$ for the six affine-$T$ Table 1 families; non-affineness of
   $\log$ on $(0, \infty)$ (`isNonAffineOn_Ioi_log`) and identifiability at $s = 2$ for
   `gammaFixedRateExpFamily`; and non-identifiability for all $s \ge 3$ on the two-point support of
   `bernoulliTwoPointExpFamily`.
3. **Three-node within-MEC multivariate identifiability and isolated-edge benchmarks**:
   `threeNodeBipartiteFamily`, inhabited `MultivariateLPM` witness `chainThreeNodeLPM`, within-MEC
   distinguishability `isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3` between the chain
   $\mathcal{G}_1$ and fork $\mathcal{G}_3$ despite sharing a moral graph (instantiated explicitly
   across all seven Table 1 families), and concrete isolated three-node non-identifiability
   witnesses for Theorem 6.

## Main declarations

- `Papers.arxiv_2609_17942.poissonExpFamily`,
  `Papers.arxiv_2609_17942.exponentialExpFamily`,
  `Papers.arxiv_2609_17942.gaussianFixedVarExpFamily`,
  `Papers.arxiv_2609_17942.gaussianUnitVarExpFamily`,
  `Papers.arxiv_2609_17942.gammaFixedShapeExpFamily`,
  `Papers.arxiv_2609_17942.binomialExpFamily`,
  `Papers.arxiv_2609_17942.pascalExpFamily`,
  `Papers.arxiv_2609_17942.gammaFixedRateExpFamily`,
  `Papers.arxiv_2609_17942.bernoulliTwoPointExpFamily`
- `Papers.arxiv_2609_17942.isNonAffineOn_Ioi_log`,
  `Papers.arxiv_2609_17942.isBivarIdentifiable_two_categories_gammaFixedRateExpFamily`,
  `Papers.arxiv_2609_17942.not_isBivarIdentifiable_bernoulliTwoPointExpFamily`
- `Papers.arxiv_2609_17942.threeNodeBipartiteFamily`,
  `Papers.arxiv_2609_17942.chainThreeNodeLPM`,
  `Papers.arxiv_2609_17942.isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3`,
  `Papers.arxiv_2609_17942.isolatedEdgeDAGFin3`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_bernoulli`,
  `Papers.arxiv_2609_17942.not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_two_cat`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 3.1–3.2 (Theorems 1–3) and Appendix B.1 Table 1:
    `poissonExpFamily`, `exponentialExpFamily`, `gaussianFixedVarExpFamily`,
    `gaussianUnitVarExpFamily`, `gammaFixedShapeExpFamily`, `binomialExpFamily`, `pascalExpFamily`,
    `gammaFixedRateExpFamily`, `bernoulliTwoPointExpFamily`, and their $s \ge 3$ / $s = 2$
    identifiability theorems.
  - Section 3.3 (Theorems 5–6) and Section 4 (`\label{sec:three_node}`, Figure 2
    `\label{fig:three_node_nshd}`, lines 807–830):
    `threeNodeBipartiteFamily`, `chainThreeNodeLPM`,
    `isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3` (and its instantiations across all
    seven Table 1 families), `isolatedEdgeDAGFin3`,
    `not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_bernoulli`,
    `not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_two_cat`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_17942

/-! ### 1. Normalization Helpers and Concrete Exponential-Family Instances -/

section ConcreteExponentialFamilies

private lemma setLIntegral_range_natCast_ofReal {g : ℝ → ℝ}
    (hg_nonneg : ∀ k : ℕ, 0 ≤ g (k : ℝ)) {s : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ g (k : ℝ)) s) :
    (∫⁻ y in Set.range (Nat.cast : ℕ → ℝ), ENNReal.ofReal (g y) ∂Measure.count) =
      ENNReal.ofReal s := by
  rw [lintegral_countable _ (Set.countable_range _)]
  simp only [Measure.count_singleton, mul_one]
  rw [← (Equiv.ofInjective (Nat.cast : ℕ → ℝ) Nat.cast_injective).tsum_eq]
  simp only [Equiv.ofInjective_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsum.summable, hsum.tsum_eq]

private lemma setLIntegral_Ici_gamma_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ y in Set.Ici (0 : ℝ),
      ENNReal.ofReal (r ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(r * y))) ∂volume) = 1 := by
  have hcompl : ∫⁻ y in (Set.Ici (0 : ℝ))ᶜ, ProbabilityTheory.gammaPDF a r y = 0 := by
    rw [Set.compl_Ici]
    exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
  have htot := ProbabilityTheory.lintegral_gammaPDF_eq_one ha hr
  rw [← lintegral_add_compl _ measurableSet_Ici, hcompl, add_zero] at htot
  rw [← htot]
  exact setLIntegral_congr_fun measurableSet_Ici fun y (hy : 0 ≤ y) ↦
    (ProbabilityTheory.gammaPDF_of_nonneg hy).symm

private lemma setLIntegral_Ioi_gamma_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(r * y))) ∂volume) = 1 := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact setLIntegral_Ici_gamma_eq_one ha hr

/-- The Poisson regular one-parameter exponential-family distribution on
$\{0, 1, 2, \dots\} \subseteq \mathbb{R}$ with counting dominating measure `Measure.count`, base
measure $H(x) = (\lfloor x \rfloor!)^{-1}$, sufficient statistic $T(x) = x$, canonical link
$\eta(z) = z$, and log-partition function $a(\eta) = e^\eta$. -/
noncomputable def poissonExpFamily : OneParamExpFamily where
  support := Set.range (Nat.cast : ℕ → ℝ)
  measurableSet_support := (Set.countable_range _).measurableSet
  domMeasure := Measure.count
  baseMeasure y := ((Nat.floor y).factorial : ℝ)⁻¹
  measurable_baseMeasure :=
    (measurable_from_nat (f := fun n : ℕ ↦ (n.factorial : ℝ)⁻¹)).comp Nat.measurable_floor
  baseMeasure_pos y _ := by
    have hpos : 0 < (Nat.floor y).factorial := Nat.factorial_pos _
    positivity
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, zero_ne_one⟩
  link := id
  isStrictlyMonotone_link := isStrictlyMonotoneLink_id
  logPartition θ := Real.exp θ
  lintegral_condDensity_eq_one z := by
    let r : ℝ := Real.exp z
    have hterm (k : ℕ) :
        ((Nat.floor (k : ℝ)).factorial : ℝ)⁻¹ *
          Real.exp (id z * id (k : ℝ) - Real.exp (id z)) =
        Real.exp (-r) * (r ^ k / (k.factorial : ℝ)) := by
      simp only [Nat.floor_natCast, id_eq]
      rw [sub_eq_add_neg, Real.exp_add, mul_comm z (k : ℝ), Real.exp_nat_mul]
      ring
    have hsum :
        HasSum (fun k : ℕ ↦
          ((Nat.floor (k : ℝ)).factorial : ℝ)⁻¹ *
            Real.exp (id z * id (k : ℝ) - Real.exp (id z))) 1 := by
      simp_rw [hterm]
      convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r)) using 1
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [setLIntegral_range_natCast_ofReal (fun k ↦ by rw [hterm]; positivity) hsum,
      ENNReal.ofReal_one]

/-- Support of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_support :
    poissonExpFamily.support = Set.range (Nat.cast : ℕ → ℝ) := rfl

/-- Dominating measure of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_domMeasure :
    poissonExpFamily.domMeasure = Measure.count := rfl

/-- Base measure of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_baseMeasure (y : ℝ) :
    poissonExpFamily.baseMeasure y = ((Nat.floor y).factorial : ℝ)⁻¹ := rfl

/-- Sufficient statistic of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_suffStat : poissonExpFamily.suffStat = id := rfl

/-- Link function of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_link : poissonExpFamily.link = id := rfl

/-- Log-partition function of `poissonExpFamily`. -/
@[simp] theorem poissonExpFamily_logPartition (θ : ℝ) :
    poissonExpFamily.logPartition θ = Real.exp θ := rfl

/-- The Exponential regular one-parameter exponential-family distribution on $[0, \infty)$ with
Lebesgue dominating measure `volume`, base measure $H(x) = 1$, sufficient statistic $T(x) = x$,
link $\eta(z) = -e^z$, and log-partition function $a(\eta) = -\log(-\eta)$. -/
noncomputable def exponentialExpFamily : OneParamExpFamily where
  support := Set.Ici 0
  measurableSet_support := measurableSet_Ici
  domMeasure := volume
  baseMeasure _ := 1
  measurable_baseMeasure := measurable_const
  baseMeasure_pos _ _ := zero_lt_one
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, le_rfl, 1, zero_le_one, zero_ne_one⟩
  link z := -Real.exp z
  isStrictlyMonotone_link := .inr fun _ _ h ↦ neg_lt_neg (Real.exp_lt_exp.mpr h)
  logPartition θ := -Real.log (-θ)
  lintegral_condDensity_eq_one z := by
    let r : ℝ := Real.exp z
    have hr : 0 < r := Real.exp_pos z
    rw [← setLIntegral_Ici_gamma_eq_one zero_lt_one hr]
    refine setLIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
    congr 1
    simp only [id_eq, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
      one_mul, neg_neg, Real.log_exp]
    rw [sub_neg_eq_add, Real.exp_add, mul_comm]
    dsimp only [r]
    congr 2
    ring

/-- Support of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_support :
    exponentialExpFamily.support = Set.Ici 0 := rfl

/-- Dominating measure of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_domMeasure :
    exponentialExpFamily.domMeasure = volume := rfl

/-- Base measure of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_baseMeasure (y : ℝ) :
    exponentialExpFamily.baseMeasure y = 1 := rfl

/-- Sufficient statistic of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_suffStat : exponentialExpFamily.suffStat = id := rfl

/-- Link function of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_link (z : ℝ) :
    exponentialExpFamily.link z = -Real.exp z := rfl

/-- Log-partition function of `exponentialExpFamily`. -/
@[simp] theorem exponentialExpFamily_logPartition (θ : ℝ) :
    exponentialExpFamily.logPartition θ = -Real.log (-θ) := rfl

/-- The fixed-variance Gaussian regular one-parameter exponential-family distribution on
$\mathbb{R}$ with scale parameter $\sigma \ne 0$ (variance $\sigma^2 > 0$), Lebesgue dominating
measure `volume`, base measure $H(x) = (2\pi\sigma^2)^{-1/2} \exp(-x^2 / (2\sigma^2))$, sufficient
statistic $T(x) = x$, canonical link $\eta(z) = z$ (with natural parameter $\eta = \mu / \sigma^2$),
and log-partition function $a(\eta) = \sigma^2 \eta^2 / 2$. -/
noncomputable def gaussianFixedVarExpFamily (σ : ℝ) (hσ : σ ≠ 0) : OneParamExpFamily where
  support := Set.univ
  measurableSet_support := MeasurableSet.univ
  domMeasure := volume
  baseMeasure y := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2))
  measurable_baseMeasure := by fun_prop
  baseMeasure_pos y _ := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, trivial, 1, trivial, zero_ne_one⟩
  link := id
  isStrictlyMonotone_link := isStrictlyMonotoneLink_id
  logPartition θ := σ ^ 2 * θ ^ 2 / 2
  lintegral_condDensity_eq_one z := by
    rw [Measure.restrict_univ]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have heq (y : ℝ) :
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) *
          Real.exp (id z * id y - σ ^ 2 * (id z) ^ 2 / 2) =
        ProbabilityTheory.gaussianPDFReal (σ ^ 2 * z) ⟨σ ^ 2, sq_nonneg σ⟩ y := by
      change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) *
          Real.exp (z * y - σ ^ 2 * z ^ 2 / 2) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(y - σ ^ 2 * z) ^ 2 / (2 * σ ^ 2))
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      field_simp [hσ2]
      ring
    simp_rw [heq]
    exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (σ ^ 2 * z) fun h0 ↦
      hσ2 (congrArg NNReal.toReal h0)

/-- Support of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_support (σ : ℝ) (hσ : σ ≠ 0) :
    (gaussianFixedVarExpFamily σ hσ).support = Set.univ := rfl

/-- Dominating measure of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_domMeasure (σ : ℝ) (hσ : σ ≠ 0) :
    (gaussianFixedVarExpFamily σ hσ).domMeasure = volume := rfl

/-- Base measure of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_baseMeasure (σ : ℝ) (hσ : σ ≠ 0) (y : ℝ) :
    (gaussianFixedVarExpFamily σ hσ).baseMeasure y =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := rfl

/-- Sufficient statistic of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_suffStat (σ : ℝ) (hσ : σ ≠ 0) :
    (gaussianFixedVarExpFamily σ hσ).suffStat = id := rfl

/-- Link function of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_link (σ : ℝ) (hσ : σ ≠ 0) :
    (gaussianFixedVarExpFamily σ hσ).link = id := rfl

/-- Log-partition function of `gaussianFixedVarExpFamily`. -/
@[simp] theorem gaussianFixedVarExpFamily_logPartition (σ : ℝ) (hσ : σ ≠ 0) (θ : ℝ) :
    (gaussianFixedVarExpFamily σ hσ).logPartition θ = σ ^ 2 * θ ^ 2 / 2 := rfl

/-- The unit-variance Gaussian regular one-parameter exponential-family distribution on
$\mathbb{R}$ with Lebesgue dominating measure `volume`, base measure
$H(x) = (2\pi)^{-1/2} e^{-x^2 / 2}$, sufficient statistic $T(x) = x$, canonical link
$\eta(z) = z$, and log-partition function $a(\eta) = \eta^2 / 2$. -/
noncomputable def gaussianUnitVarExpFamily : OneParamExpFamily :=
  OneParamExpFamily.unitGaussian

/-- Support of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_support :
    gaussianUnitVarExpFamily.support = Set.univ := rfl

/-- Dominating measure of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_domMeasure :
    gaussianUnitVarExpFamily.domMeasure = volume := rfl

/-- Base measure of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_baseMeasure (y : ℝ) :
    gaussianUnitVarExpFamily.baseMeasure y =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := rfl

/-- Sufficient statistic of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_suffStat :
    gaussianUnitVarExpFamily.suffStat = id := rfl

/-- Link function of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_link :
    gaussianUnitVarExpFamily.link = id := rfl

/-- Log-partition function of `gaussianUnitVarExpFamily`. -/
@[simp] theorem gaussianUnitVarExpFamily_logPartition (θ : ℝ) :
    gaussianUnitVarExpFamily.logPartition θ = θ ^ 2 / 2 := rfl

/-- The Gamma regular one-parameter exponential-family distribution on $(0, \infty)$ with Lebesgue
dominating measure `volume`, fixed shape parameter $\alpha > 0$, base measure
$H(x) = x^{\alpha - 1} / \Gamma(\alpha)$, sufficient statistic $T(x) = x$, link $\eta(z) = -e^z$,
and log-partition function $a(\eta) = -\alpha \log(-\eta)$. -/
noncomputable def gammaFixedShapeExpFamily (α : ℝ) (hα : 0 < α) : OneParamExpFamily where
  support := Set.Ioi 0
  measurableSet_support := measurableSet_Ioi
  domMeasure := volume
  baseMeasure y := y ^ (α - 1) / Real.Gamma α
  measurable_baseMeasure := (measurable_id.pow_const (α - 1)).div_const (Real.Gamma α)
  baseMeasure_pos y hy := div_pos (Real.rpow_pos_of_pos hy _) (Real.Gamma_pos_of_pos hα)
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨1, zero_lt_one, 2, zero_lt_two, by norm_num⟩
  link z := -Real.exp z
  isStrictlyMonotone_link := .inr fun _ _ h ↦ neg_lt_neg (Real.exp_lt_exp.mpr h)
  logPartition θ := -α * Real.log (-θ)
  lintegral_condDensity_eq_one z := by
    let r : ℝ := Real.exp z
    have hr : 0 < r := Real.exp_pos z
    rw [← setLIntegral_Ioi_gamma_eq_one hα hr]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    congr 1
    simp only [id_eq, neg_neg, Real.log_exp]
    have hr_pow : r ^ α = Real.exp (α * z) := by
      rw [Real.rpow_def_of_pos hr, Real.log_exp, mul_comm]
    rw [hr_pow, show -Real.exp z * y - -α * z = -(r * y) + α * z by dsimp only [r]; ring,
      Real.exp_add]
    ring

/-- Support of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_support (α : ℝ) (hα : 0 < α) :
    (gammaFixedShapeExpFamily α hα).support = Set.Ioi 0 := rfl

/-- Dominating measure of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_domMeasure (α : ℝ) (hα : 0 < α) :
    (gammaFixedShapeExpFamily α hα).domMeasure = volume := rfl

/-- Base measure of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_baseMeasure (α : ℝ) (hα : 0 < α) (y : ℝ) :
    (gammaFixedShapeExpFamily α hα).baseMeasure y = y ^ (α - 1) / Real.Gamma α := rfl

/-- Sufficient statistic of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_suffStat (α : ℝ) (hα : 0 < α) :
    (gammaFixedShapeExpFamily α hα).suffStat = id := rfl

/-- Link function of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_link (α : ℝ) (hα : 0 < α) (z : ℝ) :
    (gammaFixedShapeExpFamily α hα).link z = -Real.exp z := rfl

/-- Log-partition function of `gammaFixedShapeExpFamily`. -/
@[simp] theorem gammaFixedShapeExpFamily_logPartition (α : ℝ) (hα : 0 < α) (θ : ℝ) :
    (gammaFixedShapeExpFamily α hα).logPartition θ = -α * Real.log (-θ) := rfl

/-- The Binomial regular one-parameter exponential-family distribution on
$\{0, 1, \dots, n\} \subseteq \mathbb{R}$ for $n \ge 3$ fixed trials with counting dominating
measure `Measure.count`, base measure $H(x) = \binom{n}{\lfloor x \rfloor}$, sufficient statistic
$T(x) = x$, canonical link $\eta(z) = z$, and log-partition function
$a(\eta) = n \log(1 + e^\eta)$. -/
noncomputable def binomialExpFamily (n : ℕ) (hn : 3 ≤ n) : OneParamExpFamily where
  support := ↑((Finset.Icc 0 n).image (Nat.cast : ℕ → ℝ))
  measurableSet_support := ((Finset.Icc 0 n).image (Nat.cast : ℕ → ℝ)).measurableSet
  domMeasure := Measure.count
  baseMeasure y := (n.choose (Nat.floor y) : ℝ)
  measurable_baseMeasure :=
    (measurable_from_nat (f := fun k : ℕ ↦ (n.choose k : ℝ))).comp Nat.measurable_floor
  baseMeasure_pos y hy := by
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    rw [Nat.floor_natCast]
    exact Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hk).2)
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst :=
    ⟨0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Nat.cast_zero⟩),
     1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.cast_one⟩),
     zero_ne_one⟩
  link := id
  isStrictlyMonotone_link := isStrictlyMonotoneLink_id
  logPartition θ := (n : ℝ) * Real.log (1 + Real.exp θ)
  lintegral_condDensity_eq_one z := by
    rw [lintegral_finset, Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    have hpos_one_add : 0 < 1 + Real.exp z := by positivity
    have hterm :
        ∀ k ∈ Finset.Icc 0 n,
          ENNReal.ofReal ((n.choose (Nat.floor (k : ℝ)) : ℝ) *
            Real.exp (id z * id (k : ℝ) - (n : ℝ) * Real.log (1 + Real.exp (id z)))) *
            Measure.count {(k : ℝ)} =
          ENNReal.ofReal (((Real.exp z) ^ k * 1 ^ (n - k) * (n.choose k : ℝ)) /
            (1 + Real.exp z) ^ n) := by
      intro k _
      rw [Measure.count_singleton, mul_one, Nat.floor_natCast]
      congr 1
      simp only [id_eq, one_pow, mul_one]
      rw [sub_eq_add_neg, Real.exp_add, mul_comm z (k : ℝ), Real.exp_nat_mul, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hpos_one_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity,
      ← Finset.sum_div, ← Nat.range_succ_eq_Icc_zero, ← add_pow (Real.exp z) 1 n,
      add_comm (Real.exp z) 1, div_self (pow_ne_zero n hpos_one_add.ne'), ENNReal.ofReal_one]

/-- Support of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_support (n : ℕ) (hn : 3 ≤ n) :
    (binomialExpFamily n hn).support = ↑((Finset.Icc 0 n).image (Nat.cast : ℕ → ℝ)) := rfl

/-- Dominating measure of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_domMeasure (n : ℕ) (hn : 3 ≤ n) :
    (binomialExpFamily n hn).domMeasure = Measure.count := rfl

/-- Base measure of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_baseMeasure (n : ℕ) (hn : 3 ≤ n) (y : ℝ) :
    (binomialExpFamily n hn).baseMeasure y = (n.choose (Nat.floor y) : ℝ) := rfl

/-- Sufficient statistic of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_suffStat (n : ℕ) (hn : 3 ≤ n) :
    (binomialExpFamily n hn).suffStat = id := rfl

/-- Link function of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_link (n : ℕ) (hn : 3 ≤ n) :
    (binomialExpFamily n hn).link = id := rfl

/-- Log-partition function of `binomialExpFamily`. -/
@[simp] theorem binomialExpFamily_logPartition (n : ℕ) (hn : 3 ≤ n) (θ : ℝ) :
    (binomialExpFamily n hn).logPartition θ = (n : ℝ) * Real.log (1 + Real.exp θ) := rfl

/-- The Pascal (negative-binomial) regular one-parameter exponential-family distribution on
$\{0, 1, 2, \dots\} \subseteq \mathbb{R}$ with counting dominating measure `Measure.count`, fixed
number of successes $r \ge 1$, base measure $H(x) = \binom{\lfloor x \rfloor + r - 1}{\lfloor x
\rfloor}$, sufficient statistic $T(x) = x$, link $\eta(z) = -\log(1 + e^z)$, and log-partition
function $a(\eta) = -r \log(1 - e^\eta)$. -/
noncomputable def pascalExpFamily (r : ℕ) (hr : 1 ≤ r) : OneParamExpFamily where
  support := Set.range (Nat.cast : ℕ → ℝ)
  measurableSet_support := (Set.countable_range _).measurableSet
  domMeasure := Measure.count
  baseMeasure y := ((Nat.floor y + r - 1).choose (Nat.floor y) : ℝ)
  measurable_baseMeasure :=
    (measurable_from_nat (f := fun k : ℕ ↦ ((k + r - 1).choose k : ℝ))).comp Nat.measurable_floor
  baseMeasure_pos y _ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, zero_ne_one⟩
  link z := -Real.log (1 + Real.exp z)
  isStrictlyMonotone_link := .inr fun a b hab ↦
    neg_lt_neg (Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hab]))
  logPartition θ := -(r : ℝ) * Real.log (1 - Real.exp θ)
  lintegral_condDensity_eq_one z := by
    have h1exp : 0 < 1 + Real.exp z := by positivity
    let η : ℝ := -Real.log (1 + Real.exp z)
    let p : ℝ := Real.exp η
    have hp_eq : p = (1 + Real.exp z)⁻¹ := by
      dsimp only [p, η]; rw [Real.exp_neg, Real.exp_log h1exp]
    have hp_pos : 0 < p := Real.exp_pos η
    have hp_lt_one : p < 1 := by
      rw [hp_eq]
      exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos z])
    have hp_norm : ‖p‖ < 1 := by rw [Real.norm_of_nonneg hp_pos.le]; exact hp_lt_one
    have h1sub : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hterm (k : ℕ) :
        ((Nat.floor (k : ℝ) + r - 1).choose (Nat.floor (k : ℝ)) : ℝ) *
          Real.exp (η * id (k : ℝ) - (-(r : ℝ) * Real.log (1 - Real.exp η))) =
        (1 - p) ^ r * (((k + (r - 1)).choose (r - 1) : ℝ) * p ^ k) := by
      rw [Nat.floor_natCast, id_eq]
      have hchoose : (k + r - 1).choose k = (k + (r - 1)).choose (r - 1) := by
        rw [show k + r - 1 = k + (r - 1) by omega, Nat.choose_symm_add]
      rw [hchoose,
        show η * (k : ℝ) - -(r : ℝ) * Real.log (1 - Real.exp η) =
          (k : ℝ) * η + (r : ℝ) * Real.log (1 - p) by dsimp only [p]; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h1sub]
      dsimp only [p]
      ring
    have hsum :
        HasSum (fun k : ℕ ↦
          ((Nat.floor (k : ℝ) + r - 1).choose (Nat.floor (k : ℝ)) : ℝ) *
            Real.exp (η * id (k : ℝ) - (-(r : ℝ) * Real.log (1 - Real.exp η)))) 1 := by
      simp_rw [hterm]
      convert (hasSum_choose_mul_geometric_of_norm_lt_one (r - 1) hp_norm).mul_left
        ((1 - p) ^ r) using 1
      rw [show r - 1 + 1 = r by omega, mul_one_div, div_self (pow_ne_zero r h1sub.ne')]
    rw [setLIntegral_range_natCast_ofReal (fun k ↦ by rw [hterm]; positivity) hsum,
      ENNReal.ofReal_one]

/-- Support of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_support (r : ℕ) (hr : 1 ≤ r) :
    (pascalExpFamily r hr).support = Set.range (Nat.cast : ℕ → ℝ) := rfl

/-- Dominating measure of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_domMeasure (r : ℕ) (hr : 1 ≤ r) :
    (pascalExpFamily r hr).domMeasure = Measure.count := rfl

/-- Base measure of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_baseMeasure (r : ℕ) (hr : 1 ≤ r) (y : ℝ) :
    (pascalExpFamily r hr).baseMeasure y = ((Nat.floor y + r - 1).choose (Nat.floor y) : ℝ) := rfl

/-- Sufficient statistic of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_suffStat (r : ℕ) (hr : 1 ≤ r) :
    (pascalExpFamily r hr).suffStat = id := rfl

/-- Link function of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_link (r : ℕ) (hr : 1 ≤ r) (z : ℝ) :
    (pascalExpFamily r hr).link z = -Real.log (1 + Real.exp z) := rfl

/-- Log-partition function of `pascalExpFamily`. -/
@[simp] theorem pascalExpFamily_logPartition (r : ℕ) (hr : 1 ≤ r) (θ : ℝ) :
    (pascalExpFamily r hr).logPartition θ = -(r : ℝ) * Real.log (1 - Real.exp θ) := rfl

/-- The Gamma regular one-parameter exponential-family distribution on $(0, \infty)$ with Lebesgue
dominating measure `volume`, fixed rate parameter $\beta > 0$, and variable shape parameter
$\alpha = e^z > 0$: has base measure $H(x) = e^{-\beta x}$, non-affine sufficient statistic
$T(x) = \log x$, link $\eta(z) = e^z - 1$, and log-partition function
$a(\eta) = \log \Gamma(\eta + 1) - (\eta + 1) \log \beta$. -/
noncomputable def gammaFixedRateExpFamily (β : ℝ) (hβ : 0 < β) : OneParamExpFamily where
  support := Set.Ioi 0
  measurableSet_support := measurableSet_Ioi
  domMeasure := volume
  baseMeasure y := Real.exp (-(β * y))
  measurable_baseMeasure := by fun_prop
  baseMeasure_pos y _ := Real.exp_pos (-(β * y))
  suffStat := Real.log
  measurable_suffStat := Real.measurable_log
  suffStat_nonconst := by
    refine ⟨1, zero_lt_one, 2, zero_lt_two, ?_⟩
    rw [Real.log_one]
    exact (Real.log_pos one_lt_two).ne
  link z := Real.exp z - 1
  isStrictlyMonotone_link := .inl fun _ _ h ↦ sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1
  logPartition θ := Real.log (Real.Gamma (θ + 1)) - (θ + 1) * Real.log β
  lintegral_condDensity_eq_one z := by
    let a : ℝ := Real.exp z
    have ha : 0 < a := Real.exp_pos z
    rw [← setLIntegral_Ioi_gamma_eq_one ha hβ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    congr 1
    have hgamma_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hβ_pow : β ^ a = Real.exp (a * Real.log β) := by
      rw [Real.rpow_def_of_pos hβ, mul_comm]
    have hy_pow : y ^ (a - 1) = Real.exp ((a - 1) * Real.log y) := by
      rw [Real.rpow_def_of_pos hy, mul_comm]
    simp only [sub_add_cancel]
    change Real.exp (-(β * y)) *
        Real.exp ((a - 1) * Real.log y - (Real.log (Real.Gamma a) - a * Real.log β)) =
      β ^ a / Real.Gamma a * y ^ (a - 1) * Real.exp (-(β * y))
    rw [hβ_pow, hy_pow,
      show (a - 1) * Real.log y - (Real.log (Real.Gamma a) - a * Real.log β) =
        a * Real.log β + (-Real.log (Real.Gamma a) + (a - 1) * Real.log y) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg (Real.log (Real.Gamma a)), Real.exp_log hgamma_pos]
    ring

/-- Support of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_support (β : ℝ) (hβ : 0 < β) :
    (gammaFixedRateExpFamily β hβ).support = Set.Ioi 0 := rfl

/-- Dominating measure of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_domMeasure (β : ℝ) (hβ : 0 < β) :
    (gammaFixedRateExpFamily β hβ).domMeasure = volume := rfl

/-- Base measure of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_baseMeasure (β : ℝ) (hβ : 0 < β) (y : ℝ) :
    (gammaFixedRateExpFamily β hβ).baseMeasure y = Real.exp (-(β * y)) := rfl

/-- Sufficient statistic of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_suffStat (β : ℝ) (hβ : 0 < β) :
    (gammaFixedRateExpFamily β hβ).suffStat = Real.log := rfl

/-- Link function of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_link (β : ℝ) (hβ : 0 < β) (z : ℝ) :
    (gammaFixedRateExpFamily β hβ).link z = Real.exp z - 1 := rfl

/-- Log-partition function of `gammaFixedRateExpFamily`. -/
@[simp] theorem gammaFixedRateExpFamily_logPartition (β : ℝ) (hβ : 0 < β) (θ : ℝ) :
    (gammaFixedRateExpFamily β hβ).logPartition θ =
      Real.log (Real.Gamma (θ + 1)) - (θ + 1) * Real.log β := rfl

/-- The two-point Bernoulli regular one-parameter exponential-family distribution on
$\{0, 1\} \subseteq \mathbb{R}$ with counting dominating measure `Measure.count`, base measure
$H(x) = 1$, sufficient statistic $T(x) = x$, canonical link $\eta(z) = z$, and log-partition
function $a(\eta) = \log(1 + e^\eta)$. -/
noncomputable def bernoulliTwoPointExpFamily : OneParamExpFamily where
  support := ({0, 1} : Set ℝ)
  measurableSet_support := (measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)
  domMeasure := Measure.count
  baseMeasure _ := 1
  measurable_baseMeasure := measurable_const
  baseMeasure_pos _ _ := zero_lt_one
  suffStat := id
  measurable_suffStat := measurable_id
  suffStat_nonconst := ⟨0, by simp, 1, by simp, zero_ne_one⟩
  link := id
  isStrictlyMonotone_link := isStrictlyMonotoneLink_id
  logPartition θ := Real.log (1 + Real.exp θ)
  lintegral_condDensity_eq_one z := by
    have h01 : (0 : ℝ) ∉ ({1} : Set ℝ) := by simp
    have h1exp : 0 < 1 + Real.exp z := by positivity
    rw [lintegral_insert h01, lintegral_singleton, Measure.count_singleton,
      Measure.count_singleton, mul_one, mul_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [id_eq, mul_zero, mul_one, one_mul, zero_sub, Real.exp_neg, Real.exp_sub,
      Real.exp_log h1exp]
    have hsum : (1 + Real.exp z)⁻¹ + Real.exp z / (1 + Real.exp z) = 1 := by
      rw [inv_eq_one_div, ← add_div, div_self h1exp.ne']
    rw [hsum, ENNReal.ofReal_one]

/-- Support of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_support :
    bernoulliTwoPointExpFamily.support = ({0, 1} : Set ℝ) := rfl

/-- Dominating measure of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_domMeasure :
    bernoulliTwoPointExpFamily.domMeasure = Measure.count := rfl

/-- Base measure of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_baseMeasure (y : ℝ) :
    bernoulliTwoPointExpFamily.baseMeasure y = 1 := rfl

/-- Sufficient statistic of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_suffStat :
    bernoulliTwoPointExpFamily.suffStat = id := rfl

/-- Link function of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_link :
    bernoulliTwoPointExpFamily.link = id := rfl

/-- Log-partition function of `bernoulliTwoPointExpFamily`. -/
@[simp] theorem bernoulliTwoPointExpFamily_logPartition (θ : ℝ) :
    bernoulliTwoPointExpFamily.logPartition θ = Real.log (1 + Real.exp θ) := rfl

/-! ### 2. Bivariate Identifiability ($s \ge 3$) and Two-Category ($s = 2$) Dichotomy -/

/-- For every $s \ge 3$, an edge between an $s$-category ordered-logit node and a Poisson node
(`poissonExpFamily`) is distributionally identifiable. -/
theorem isBivarIdentifiable_poissonExpFamily {s : ℕ} (hs : 3 ≤ s) :
    IsBivarIdentifiable s poissonExpFamily.support (forwardModelSet s poissonExpFamily)
      (reverseModelSet s poissonExpFamily.support poissonExpFamily.domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, 2, ⟨2, Nat.cast_two⟩,
      by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$, an edge between an $s$-category ordered-logit node and an Exponential node
(`exponentialExpFamily`) is distributionally identifiable. -/
theorem isBivarIdentifiable_exponentialExpFamily {s : ℕ} (hs : 3 ≤ s) :
    IsBivarIdentifiable s exponentialExpFamily.support (forwardModelSet s exponentialExpFamily)
      (reverseModelSet s exponentialExpFamily.support exponentialExpFamily.domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, le_rfl, 1, zero_le_one, 2, zero_le_two, by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$ and nonzero scale $\sigma \ne 0$, an edge between an $s$-category
ordered-logit node and a fixed-variance Gaussian node (`gaussianFixedVarExpFamily σ hσ`) is
distributionally identifiable. -/
theorem isBivarIdentifiable_gaussianFixedVarExpFamily {s : ℕ} (hs : 3 ≤ s) {σ : ℝ} (hσ : σ ≠ 0) :
    IsBivarIdentifiable s (gaussianFixedVarExpFamily σ hσ).support
      (forwardModelSet s (gaussianFixedVarExpFamily σ hσ))
      (reverseModelSet s (gaussianFixedVarExpFamily σ hσ).support
        (gaussianFixedVarExpFamily σ hσ).domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, trivial, 1, trivial, 2, trivial, by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$, an edge between an $s$-category ordered-logit node and a unit-variance
Gaussian node (`gaussianUnitVarExpFamily`) is distributionally identifiable. -/
theorem isBivarIdentifiable_gaussianUnitVarExpFamily {s : ℕ} (hs : 3 ≤ s) :
    IsBivarIdentifiable s gaussianUnitVarExpFamily.support
      (forwardModelSet s gaussianUnitVarExpFamily)
      (reverseModelSet s gaussianUnitVarExpFamily.support gaussianUnitVarExpFamily.domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, trivial, 1, trivial, 2, trivial, by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$ and fixed shape $\alpha > 0$, an edge between an $s$-category ordered-logit
node and a fixed-shape Gamma node (`gammaFixedShapeExpFamily α hα`) is distributionally
identifiable. -/
theorem isBivarIdentifiable_gammaFixedShapeExpFamily {s : ℕ} (hs : 3 ≤ s) {α : ℝ} (hα : 0 < α) :
    IsBivarIdentifiable s (gammaFixedShapeExpFamily α hα).support
      (forwardModelSet s (gammaFixedShapeExpFamily α hα))
      (reverseModelSet s (gammaFixedShapeExpFamily α hα).support
        (gammaFixedShapeExpFamily α hα).domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨1, zero_lt_one, 2, zero_lt_two, 3, show (0 : ℝ) < 3 by norm_num,
      by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$ and $n \ge 3$ trials, an edge between an $s$-category ordered-logit node and
a Binomial node (`binomialExpFamily n hn`) is distributionally identifiable. -/
theorem isBivarIdentifiable_binomialExpFamily {s n : ℕ} (hs : 3 ≤ s) (hn : 3 ≤ n) :
    IsBivarIdentifiable s (binomialExpFamily n hn).support
      (forwardModelSet s (binomialExpFamily n hn))
      (reverseModelSet s (binomialExpFamily n hn).support (binomialExpFamily n hn).domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Nat.cast_zero⟩),
     1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.cast_one⟩),
     2, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.cast_two⟩),
     by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$ and $r \ge 1$ successes, an edge between an $s$-category ordered-logit node
and a Pascal node (`pascalExpFamily r hr`) is distributionally identifiable. -/
theorem isBivarIdentifiable_pascalExpFamily {s r : ℕ} (hs : 3 ≤ s) (hr : 1 ≤ r) :
    IsBivarIdentifiable s (pascalExpFamily r hr).support
      (forwardModelSet s (pascalExpFamily r hr))
      (reverseModelSet s (pascalExpFamily r hr).support (pascalExpFamily r hr).domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, 2, ⟨2, Nat.cast_two⟩,
      by norm_num, by norm_num, by norm_num⟩

/-- For every $s \ge 3$ and fixed rate $\beta > 0$, an edge between an $s$-category ordered-logit
node and a fixed-rate Gamma node (`gammaFixedRateExpFamily β hβ`) is distributionally
identifiable. -/
theorem isBivarIdentifiable_gammaFixedRateExpFamily {s : ℕ} (hs : 3 ≤ s) {β : ℝ} (hβ : 0 < β) :
    IsBivarIdentifiable s (gammaFixedRateExpFamily β hβ).support
      (forwardModelSet s (gammaFixedRateExpFamily β hβ))
      (reverseModelSet s (gammaFixedRateExpFamily β hβ).support
        (gammaFixedRateExpFamily β hβ).domMeasure) :=
  isBivarIdentifiable_orderedLogit_expFamily hs
    ⟨1, zero_lt_one, 2, zero_lt_two, 4, show (0 : ℝ) < 4 by norm_num,
      by norm_num, by norm_num, by norm_num⟩

/-- The identity sufficient statistic $T(y) = y$ is affine (`IsAffineOn`) on any subset
$Y \subseteq \mathbb{R}$. -/
theorem isAffineOn_id (Y : Set ℝ) : IsAffineOn Y id :=
  ⟨1, 0, one_ne_zero, fun y _ ↦ by simp⟩

/-- At $s = 2$ ordinal categories, `poissonExpFamily` has affine sufficient statistic $T(x) = x$ and
is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_poissonExpFamily :
    ¬ IsBivarIdentifiable 2 poissonExpFamily.support (forwardModelSet 2 poissonExpFamily)
      (reverseModelSet 2 poissonExpFamily.support poissonExpFamily.domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [poissonExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `exponentialExpFamily` has affine sufficient statistic $T(x) = x$
and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_exponentialExpFamily :
    ¬ IsBivarIdentifiable 2 exponentialExpFamily.support (forwardModelSet 2 exponentialExpFamily)
      (reverseModelSet 2 exponentialExpFamily.support exponentialExpFamily.domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [exponentialExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `gaussianFixedVarExpFamily σ hσ` has affine sufficient statistic
$T(x) = x$ and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_gaussianFixedVarExpFamily {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ IsBivarIdentifiable 2 (gaussianFixedVarExpFamily σ hσ).support
      (forwardModelSet 2 (gaussianFixedVarExpFamily σ hσ))
      (reverseModelSet 2 (gaussianFixedVarExpFamily σ hσ).support
        (gaussianFixedVarExpFamily σ hσ).domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [gaussianFixedVarExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `gaussianUnitVarExpFamily` has affine sufficient statistic
$T(x) = x$ and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_gaussianUnitVarExpFamily :
    ¬ IsBivarIdentifiable 2 gaussianUnitVarExpFamily.support
      (forwardModelSet 2 gaussianUnitVarExpFamily)
      (reverseModelSet 2 gaussianUnitVarExpFamily.support gaussianUnitVarExpFamily.domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [gaussianUnitVarExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `gammaFixedShapeExpFamily α hα` has affine sufficient statistic
$T(x) = x$ and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_gammaFixedShapeExpFamily
    {α : ℝ} (hα : 0 < α) :
    ¬ IsBivarIdentifiable 2 (gammaFixedShapeExpFamily α hα).support
      (forwardModelSet 2 (gammaFixedShapeExpFamily α hα))
      (reverseModelSet 2 (gammaFixedShapeExpFamily α hα).support
        (gammaFixedShapeExpFamily α hα).domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [gammaFixedShapeExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `binomialExpFamily n hn` has affine sufficient statistic
$T(x) = x$ and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_binomialExpFamily (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsBivarIdentifiable 2 (binomialExpFamily n hn).support
      (forwardModelSet 2 (binomialExpFamily n hn))
      (reverseModelSet 2 (binomialExpFamily n hn).support (binomialExpFamily n hn).domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [binomialExpFamily_suffStat]; exact isAffineOn_id _)

/-- At $s = 2$ ordinal categories, `pascalExpFamily r hr` has affine sufficient statistic $T(x) = x$
and is therefore not distributionally identifiable. -/
theorem not_isBivarIdentifiable_two_categories_pascalExpFamily (r : ℕ) (hr : 1 ≤ r) :
    ¬ IsBivarIdentifiable 2 (pascalExpFamily r hr).support
      (forwardModelSet 2 (pascalExpFamily r hr))
      (reverseModelSet 2 (pascalExpFamily r hr).support (pascalExpFamily r hr).domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [pascalExpFamily_suffStat]; exact isAffineOn_id _)

/-- The logarithmic sufficient statistic $T(x) = \log x$ is non-affine on $(0, \infty)$
(`IsNonAffineOn (Set.Ioi 0) Real.log`), witnessed at $(y_1, y_2, y_3) = (1, 2, 4)$ where the
secant slopes are $\log 2$ and $\frac{2}{3} \log 2$. -/
theorem isNonAffineOn_Ioi_log : IsNonAffineOn (Set.Ioi (0 : ℝ)) Real.log := by
  refine ⟨1, zero_lt_one, 2, zero_lt_two, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_two]
  rw [Real.log_one, hlog4]
  intro heq
  linarith

/-- For every fixed rate $\beta > 0$, `gammaFixedRateExpFamily β hβ` has non-affine sufficient
statistic $T(x) = \log x$ on its support $(0, \infty)$. -/
theorem isNonAffineOn_gammaFixedRateExpFamily {β : ℝ} (hβ : 0 < β) :
    IsNonAffineOn (gammaFixedRateExpFamily β hβ).support
      (gammaFixedRateExpFamily β hβ).suffStat := by
  simpa using isNonAffineOn_Ioi_log

/-- Even at $s = 2$ ordinal categories, an edge between a binary ordered-logit node and a fixed-rate
Gamma node (`gammaFixedRateExpFamily β hβ`, $\beta > 0$) is distributionally identifiable because
its sufficient statistic $T(x) = \log x$ is non-affine on $(0, \infty)$. -/
theorem isBivarIdentifiable_two_categories_gammaFixedRateExpFamily {β : ℝ} (hβ : 0 < β) :
    IsBivarIdentifiable 2 (gammaFixedRateExpFamily β hβ).support
      (forwardModelSet 2 (gammaFixedRateExpFamily β hβ))
      (reverseModelSet 2 (gammaFixedRateExpFamily β hβ).support
        (gammaFixedRateExpFamily β hβ).domMeasure) :=
  isBivarIdentifiable_two_categories_of_isNonAffineOn (isNonAffineOn_gammaFixedRateExpFamily hβ)

/-- On the two-point support $\{0, 1\}$ of `bernoulliTwoPointExpFamily`, the edge direction between
an $s$-category ordered-logit node and `bernoulliTwoPointExpFamily` is not distributionally
identifiable for any $s \ge 3$. -/
theorem not_isBivarIdentifiable_bernoulliTwoPointExpFamily {s : ℕ} (hs : 3 ≤ s) :
    ¬ IsBivarIdentifiable s bernoulliTwoPointExpFamily.support
      (forwardModelSet s bernoulliTwoPointExpFamily)
      (reverseModelSet s bernoulliTwoPointExpFamily.support
        bernoulliTwoPointExpFamily.domMeasure) :=
  not_isBivarIdentifiable_of_support_eq_pair hs rfl zero_lt_one rfl

/-- At $s = 2$ ordinal categories, `bernoulliTwoPointExpFamily` is also not distributionally
identifiable. -/
theorem not_isBivarIdentifiable_two_categories_bernoulliTwoPointExpFamily :
    ¬ IsBivarIdentifiable 2 bernoulliTwoPointExpFamily.support
      (forwardModelSet 2 bernoulliTwoPointExpFamily)
      (reverseModelSet 2 bernoulliTwoPointExpFamily.support
        bernoulliTwoPointExpFamily.domMeasure) :=
  not_isBivarIdentifiable_two_categories_of_isAffineOn
    (by rw [bernoulliTwoPointExpFamily_suffStat]; exact isAffineOn_id _)

end ConcreteExponentialFamilies

/-! ### 3. Three-Node Within-MEC Multivariate Identifiability and Isolated-Edge Benchmarks -/

section ThreeNodeMultivariateBenchmarks

/-- Three-node bipartite `MultivariateNodeFamily` on `Fin 3` in which outer nodes `0` and `2` are
$s$-category ordinal nodes ($s \ge 2$) and the central node `1` follows `E : OneParamExpFamily`. -/
def threeNodeBipartiteFamily (s : ℕ) (hs : 2 ≤ s) (E : OneParamExpFamily) :
    MultivariateNodeFamily (Fin 3) where
  isOrdinal := ![true, false, true]
  numCategories := ![s, 2, s]
  two_le_numCategories k hk := by
    fin_cases k
    · exact hs
    · simp at hk
    · exact hs
  expFamily _ := E

/-- Every edge of `pathThreeSkeleton` ($0 - 1 - 2$) connects an ordinal node to an
exponential-family node under `threeNodeBipartiteFamily`. -/
theorem isOrdinal_ne_of_adj_pathThreeSkeleton {s : ℕ} (hs : 2 ≤ s) (E : OneParamExpFamily) :
    ∀ ⦃u v : Fin 3⦄, pathThreeSkeleton.Adj u v →
      (threeNodeBipartiteFamily s hs E).isOrdinal u ≠
        (threeNodeBipartiteFamily s hs E).isOrdinal v := by
  intro u v huv
  dsimp only [threeNodeBipartiteFamily]
  revert u v huv; decide

/-- Explicit inhabited `MultivariateLPM` on the three-node chain DAG `chainDAGFin3` with edge
weights $w = 3 / 5$, uniform root ordinal distribution on $\{1, \dots, s\}$, and softplus-ordered
cutpoints, demonstrating joint satisfiability of `MultivariateLPM` on `threeNodeBipartiteFamily`. -/
noncomputable def chainThreeNodeLPM (s : ℕ) (hs : 2 ≤ s) (E : OneParamExpFamily) :
    MultivariateLPM (threeNodeBipartiteFamily s hs E) chainDAGFin3 where
  isAcyclic := isAcyclic_chainDAGFin3
  weight u v := if chainDAGFin3.Adj u v then (3 / 5 : ℝ) else 0
  isWeightedAdj u v := by
    dsimp only
    split_ifs with h
    · exact ⟨fun hn ↦ (hn h).elim, fun _ ↦ by norm_num⟩
    · exact ⟨fun _ ↦ rfl, fun hn ↦ (h hn).elim⟩
  ordRootDist _ _ := 1 / (s : ℝ)
  isCategorical_ordRootDist k hk _ := by
    have hs_cat : (threeNodeBipartiteFamily s hs E).numCategories k = s := by
      fin_cases k <;> [rfl; simp [threeNodeBipartiteFamily] at hk; rfl]
    rw [hs_cat]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    refine ⟨hs, fun _ _ ↦ div_pos zero_lt_one hs_pos, ?_⟩
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one_div_cancel hs_pos.ne']
  ordCutpoints _ := softplusCutpoints (fun _ ↦ 0)
  isOrdered_ordCutpoints k hk _ := by
    have hs_cat : (threeNodeBipartiteFamily s hs E).numCategories k = s := by
      fin_cases k <;> [rfl; simp [threeNodeBipartiteFamily] at hk; rfl]
    rw [hs_cat]
    exact isOrderedCutpoints_softplusCutpoints hs _
  expRootDist _ := E.condDensity 0
  isProbDensity_expRootDist _ _ _ := E.isProbDensityOn_condDensity 0

/-- Within-MEC multivariate identifiability on the three-node bipartite skeleton: for any $s \ge 3$
and any `E : OneParamExpFamily` with at least three distinct support points, the chain
`chainDAGFin3` and fork `forkDAGFin3` share the same moral graph
(`chainDAGFin3.moralGraph = forkDAGFin3.moralGraph`, neither having an immorality) yet are distinct
acyclic orientations in `acyclicOrientations pathThreeSkeleton` whose induced joint distribution
sets are disjoint. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3 {s : ℕ} (hs : 3 ≤ s)
    {E : OneParamExpFamily}
    (hY : ∃ y₁ ∈ E.support, ∃ y₂ ∈ E.support, ∃ y₃ ∈ E.support,
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    chainDAGFin3 ∈ acyclicOrientations pathThreeSkeleton ∧
    forkDAGFin3 ∈ acyclicOrientations pathThreeSkeleton ∧
    chainDAGFin3.moralGraph = forkDAGFin3.moralGraph ∧
    chainDAGFin3 ≠ forkDAGFin3 ∧
    IsMultivariateEdgeIdentifiable (threeNodeBipartiteFamily s (by omega) E)
      chainDAGFin3 forkDAGFin3 := by
  have hne : chainDAGFin3 ≠ forkDAGFin3 := by
    intro heq
    have hadj : chainDAGFin3.Adj 0 1 := .inl ⟨rfl, rfl⟩
    rw [heq] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  refine ⟨⟨isOrientationOf_chainDAGFin3, isAcyclic_chainDAGFin3⟩,
    ⟨isOrientationOf_forkDAGFin3, isAcyclic_forkDAGFin3⟩,
    moralGraph_chainDAGFin3_eq_moralGraph_forkDAGFin3, hne, ?_⟩
  refine isMultivariateEdgeIdentifiable_of_ne_orientation
    (isOrdinal_ne_of_adj_pathThreeSkeleton (by omega) E)
    isOrientationOf_chainDAGFin3 isOrientationOf_forkDAGFin3 hne
    (fun k hk ↦ ?_) (fun _ _ ↦ hY)
  fin_cases k <;> [exact hs; simp [threeNodeBipartiteFamily] at hk; exact hs]

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `poissonExpFamily` and the outer ordinal nodes have $s \ge 3$ categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_poisson {s : ℕ} (hs : 3 ≤ s) :
    IsMultivariateEdgeIdentifiable (threeNodeBipartiteFamily s (by omega) poissonExpFamily)
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3 (E := poissonExpFamily) hs
    ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, 2, ⟨2, Nat.cast_two⟩,
      by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `exponentialExpFamily` and the outer ordinal nodes have $s \ge 3$
categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_exponential {s : ℕ} (hs : 3 ≤ s) :
    IsMultivariateEdgeIdentifiable (threeNodeBipartiteFamily s (by omega) exponentialExpFamily)
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3 (E := exponentialExpFamily) hs
    ⟨0, le_rfl, 1, zero_le_one, 2, zero_le_two, by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `gaussianFixedVarExpFamily σ hσ` ($\sigma \ne 0$) and the outer ordinal nodes
have $s \ge 3$ categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_gaussianFixedVar
    {s : ℕ} (hs : 3 ≤ s) {σ : ℝ} (hσ : σ ≠ 0) :
    IsMultivariateEdgeIdentifiable
      (threeNodeBipartiteFamily s (by omega) (gaussianFixedVarExpFamily σ hσ))
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3
    (E := gaussianFixedVarExpFamily σ hσ) hs
    ⟨0, trivial, 1, trivial, 2, trivial, by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `gammaFixedShapeExpFamily α hα` ($\alpha > 0$) and the outer ordinal nodes
have $s \ge 3$ categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_gammaFixedShape
    {s : ℕ} (hs : 3 ≤ s) {α : ℝ} (hα : 0 < α) :
    IsMultivariateEdgeIdentifiable
      (threeNodeBipartiteFamily s (by omega) (gammaFixedShapeExpFamily α hα))
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3
    (E := gammaFixedShapeExpFamily α hα) hs
    ⟨1, zero_lt_one, 2, zero_lt_two, 3, show (0 : ℝ) < 3 by norm_num,
      by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `binomialExpFamily n hn` ($n \ge 3$) and the outer ordinal nodes have $s \ge 3$
categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_binomial
    {s n : ℕ} (hs : 3 ≤ s) (hn : 3 ≤ n) :
    IsMultivariateEdgeIdentifiable
      (threeNodeBipartiteFamily s (by omega) (binomialExpFamily n hn))
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3
    (E := binomialExpFamily n hn) hs
    ⟨0, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Nat.cast_zero⟩),
     1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.cast_one⟩),
     2, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.cast_two⟩),
     by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `pascalExpFamily r hr` ($r \ge 1$) and the outer ordinal nodes have $s \ge 3$
categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_pascal
    {s r : ℕ} (hs : 3 ≤ s) (hr : 1 ≤ r) :
    IsMultivariateEdgeIdentifiable
      (threeNodeBipartiteFamily s (by omega) (pascalExpFamily r hr))
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3
    (E := pascalExpFamily r hr) hs
    ⟨0, ⟨0, Nat.cast_zero⟩, 1, ⟨1, Nat.cast_one⟩, 2, ⟨2, Nat.cast_two⟩,
      by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node within-MEC distinguishability between `chainDAGFin3` and `forkDAGFin3` when the
central node follows `gammaFixedRateExpFamily β hβ` ($\beta > 0$) and the outer ordinal nodes have
$s \ge 3$ categories. -/
theorem isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3_gammaFixedRate
    {s : ℕ} (hs : 3 ≤ s) {β : ℝ} (hβ : 0 < β) :
    IsMultivariateEdgeIdentifiable
      (threeNodeBipartiteFamily s (by omega) (gammaFixedRateExpFamily β hβ))
      chainDAGFin3 forkDAGFin3 :=
  (isMultivariateEdgeIdentifiable_forkDAGFin3_chainDAGFin3
    (E := gammaFixedRateExpFamily β hβ) hs
    ⟨1, zero_lt_one, 2, zero_lt_two, 4, show (0 : ℝ) < 4 by norm_num,
      by norm_num, by norm_num, by norm_num⟩).2.2.2.2

/-- Three-node DAG on `Fin 3` with a single isolated mixed edge $0 \to 1$ and disconnected third
node `2`. -/
def isolatedEdgeDAGFin3 : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Decidability of adjacency in `isolatedEdgeDAGFin3`. -/
instance instDecidableRelIsolatedEdgeDAGFin3Adj : DecidableRel isolatedEdgeDAGFin3.Adj :=
  fun u v ↦ by change Decidable (u = 0 ∧ v = 1); infer_instance

/-- Acyclicity of `isolatedEdgeDAGFin3`. -/
theorem isAcyclic_isolatedEdgeDAGFin3 : isolatedEdgeDAGFin3.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 3), by decide⟩

/-- Isolated-edge two-point non-identifiability on `isolatedEdgeDAGFin3`: for every $s \ge 3$, the
isolated edge $0 \to 1$ between an $s$-category ordinal node and `bernoulliTwoPointExpFamily` is not
distributionally identifiable. -/
theorem not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_bernoulli {s : ℕ} (hs : 3 ≤ s) :
    ¬ IsMultivariateEdgeIdentifiable
        (threeNodeBipartiteFamily s (by omega) bernoulliTwoPointExpFamily)
        isolatedEdgeDAGFin3 (isolatedEdgeDAGFin3.reverseArc 0 1) := by
  refine not_isMultivariateEdgeIdentifiable_of_isolated
    (threeNodeBipartiteFamily s (by omega) bernoulliTwoPointExpFamily)
    isolatedEdgeDAGFin3 isAcyclic_isolatedEdgeDAGFin3 ⟨rfl, rfl⟩ rfl rfl
    (fun k hk ⟨_, hadj⟩ ↦ ?_) (fun k hk ⟨_, hadj⟩ ↦ ?_)
    (.inl ⟨rfl, isAffineOn_id _, 0, 1, zero_lt_one, rfl⟩)
  · rcases hadj with ⟨_, rfl⟩ | ⟨rfl, h⟩
    · exact hk rfl
    · exact absurd h (by decide)
  · rcases hadj with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact absurd h (by decide)
    · exact hk rfl

/-- Isolated-edge two-category non-identifiability on `isolatedEdgeDAGFin3`: at $s = 2$ ordinal
categories, the isolated edge $0 \to 1$ between a binary ordinal node and
`gaussianFixedVarExpFamily σ hσ` ($\sigma \ne 0$) is not distributionally identifiable. -/
theorem not_isMultivariateEdgeIdentifiable_isolatedEdgeDAGFin3_two_cat {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ IsMultivariateEdgeIdentifiable
        (threeNodeBipartiteFamily 2 le_rfl (gaussianFixedVarExpFamily σ hσ))
        isolatedEdgeDAGFin3 (isolatedEdgeDAGFin3.reverseArc 0 1) := by
  refine not_isMultivariateEdgeIdentifiable_of_isolated
    (threeNodeBipartiteFamily 2 le_rfl (gaussianFixedVarExpFamily σ hσ))
    isolatedEdgeDAGFin3 isAcyclic_isolatedEdgeDAGFin3 ⟨rfl, rfl⟩ rfl rfl
    (fun k hk ⟨_, hadj⟩ ↦ ?_) (fun k hk ⟨_, hadj⟩ ↦ ?_)
    (.inr ⟨rfl, isAffineOn_id _⟩)
  · rcases hadj with ⟨_, rfl⟩ | ⟨rfl, h⟩
    · exact hk rfl
    · exact absurd h (by decide)
  · rcases hadj with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact absurd h (by decide)
    · exact hk rfl

end ThreeNodeMultivariateBenchmarks

end Papers.arxiv_2609_17942
