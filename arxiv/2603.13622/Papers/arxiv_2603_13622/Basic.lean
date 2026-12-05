module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "The Continuous Rank
   Probability Score of a Generalized Beta-Prime Distribution and Some Special Cases",
   arXiv:2603.13622 (v1), https://arxiv.org/abs/2603.13622. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.GoodnessOfFit.ContinuousCrps
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

/-!
# Foundations for the CRPS of a Generalized Beta-Prime Distribution (`arXiv:2603.13622v1`)

Section 1 foundations and distributional characterizations for Matthew LeDuc, *"The Continuous Rank
Probability Score of a Generalized Beta-Prime Distribution and Some Special Cases"*
(`arXiv:2603.13622v1`):

1. **Continuous Ranked Probability Score (CRPS)**: integral formulation (`Statistics.crps`),
   deterministic point-forecast reduction to absolute error, atomless expectation identity, and
   nonpositive-observation shift for distributions supported on `[0, ∞)`.
2. **Unregularized incomplete Beta function**: $B(x; \alpha, \beta) =
   \int_0^x t^{\alpha - 1}(1 - t)^{\beta - 1}\,\mathrm{d}t$, bridge to
   `TauCeti.regularizedIncompleteBeta`, Gauss hypergeometric representation, and unit-shape
   evaluations.
3. **Generalized Beta-Prime distribution ($\mathrm{GB2}(\alpha, \beta, p, q)$)**: density,
   cumulative distribution function, finite-mean integrability (`1 < β * p`) and Gamma mean,
   pushforward from Beta variables, quotient of independent generalized Gamma variables, and
   identifications with log-logistic, Singh--Maddala, Dagum, and Fisher's $F$ distributions.

## Main declarations

- `Papers.arxiv_2603_13622.incompleteBeta`, `Papers.arxiv_2603_13622.incompleteBeta_def`,
  `Papers.arxiv_2603_13622.incompleteBeta_zero`,
  `Papers.arxiv_2603_13622.incompleteBeta_eq_beta_mul_regularized`,
  `Papers.arxiv_2603_13622.incompleteBeta_eq_mul_ordinaryHypergeometric`,
  `Papers.arxiv_2603_13622.incompleteBeta_one_left`,
  `Papers.arxiv_2603_13622.incompleteBeta_one_right`.
- `Papers.arxiv_2603_13622.crps_eq_integral`, `Papers.arxiv_2603_13622.crps_deterministic`,
  `Papers.arxiv_2603_13622.crps_eq_expectation_sub`,
  `Papers.arxiv_2603_13622.crps_eq_expectation_add_sub`,
  `Papers.arxiv_2603_13622.crps_gbp_of_nonpos`.
- `Papers.arxiv_2603_13622.gbpMeasure_eq_withDensity`,
  `Papers.arxiv_2603_13622.cdf_gbpMeasure`,
  `Papers.arxiv_2603_13622.integrable_id_gbpMeasure_iff`,
  `Papers.arxiv_2603_13622.integral_id_gbpMeasure_eq_Gamma`,
  `Papers.arxiv_2603_13622.gbpMeasure_eq_map_betaMeasure`,
  `Papers.arxiv_2603_13622.hasLaw_gbpMeasure_of_betaMeasure`,
  `Papers.arxiv_2603_13622.map_div_generalizedGammaMeasure_eq_gbp`,
  `Papers.arxiv_2603_13622.hasLaw_div_generalizedGammaMeasure_gbp`,
  `Papers.arxiv_2603_13622.gbpMeasure_one_one_eq_logLogistic`,
  `Papers.arxiv_2603_13622.gbpMeasure_one_eq_singhMaddala`,
  `Papers.arxiv_2603_13622.gbpMeasure_one_right_eq_dagum`,
  `Papers.arxiv_2603_13622.gbpMeasure_eq_fisherSnedecor`.

## Source correspondence

From `main.tex` (`arXiv:2603.13622v1`):

- `eq:crps_integraldef` (line 80): `crps_eq_integral`.
- Deterministic forecast reduction (line 82): `crps_deterministic`.
- `eq:genbp_pdf` (line 89): `gbpMeasure_eq_withDensity`.
- Ratio of generalized Gamma variables (line 91): `map_div_generalizedGammaMeasure_eq_gbp`,
  `hasLaw_div_generalizedGammaMeasure_gbp`.
- Transformation of Beta distribution (lines 91, 315): `gbpMeasure_eq_map_betaMeasure`,
  `hasLaw_gbpMeasure_of_betaMeasure`.
- Special cases in Section 1 (line 93): `gbpMeasure_one_one_eq_logLogistic`,
  `gbpMeasure_one_eq_singhMaddala`, `gbpMeasure_one_right_eq_dagum`,
  `gbpMeasure_eq_fisherSnedecor`.
- `eq:crps_alternate` (line 100): `crps_eq_expectation_sub`, `crps_eq_expectation_add_sub`.

## Formalization notes

None in the Section 1 definitions and characterizations formalized here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Statistics

namespace Papers.arxiv_2603_13622

/-! ### 1. Unregularized Incomplete Beta Function -/

/-- Unregularized incomplete Beta function
$B(x; \alpha, \beta) := \int_0^x t^{\alpha - 1}(1 - t)^{\beta - 1}\,\mathrm{d}t$. -/
def incompleteBeta (x α β : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (β - 1)

/-- Definitional unfolding of `incompleteBeta`. -/
lemma incompleteBeta_def (x α β : ℝ) :
    incompleteBeta x α β = ∫ t in (0 : ℝ)..x, t ^ (α - 1) * (1 - t) ^ (β - 1) := rfl

/-- At `x = 0`, `incompleteBeta 0 α β = 0`. -/
@[simp]
lemma incompleteBeta_zero (α β : ℝ) : incompleteBeta 0 α β = 0 := by
  simp [incompleteBeta_def]

/-- Relation to `TauCeti.regularizedIncompleteBeta`: for `0 < α`, `0 < β`, and `x ∈ [0, 1]`,
$B(x; \alpha, \beta) = B(\alpha, \beta)\, I_x(\alpha, \beta)$. -/
theorem incompleteBeta_eq_beta_mul_regularized {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incompleteBeta x α β = beta α β * TauCeti.regularizedIncompleteBeta α β x := by
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα hβ hx, incompleteBeta_def,
    mul_div_cancel₀ _ (beta_pos hα hβ).ne']

/-- Euler-transformed Gauss hypergeometric formula for `incompleteBeta` (DLMF 8.17.8):
for `0 < α`, `β : ℝ`, and `0 ≤ x < 1`,
$B(x; \alpha, \beta) =
\frac{x^\alpha (1 - x)^\beta}{\alpha}\,{}_2F_1(\alpha + \beta, 1; \alpha + 1; x)$. -/
theorem incompleteBeta_eq_mul_ordinaryHypergeometric {α : ℝ} (β : ℝ) {x : ℝ}
    (hα : 0 < α) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    incompleteBeta x α β =
      (x ^ α * (1 - x) ^ β / α) * ordinaryHypergeometric (α + β) 1 (α + 1) x :=
  Real.integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric β hα hx0 hx1

/-- Unit left shape evaluation: for `0 < β` and `x ∈ [0, 1]`,
$B(x; 1, \beta) = (1 - (1 - x)^\beta) / \beta$. -/
theorem incompleteBeta_one_left {β x : ℝ} (hβ : 0 < β) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incompleteBeta x 1 β = (1 - (1 - x) ^ β) / β := by
  rw [incompleteBeta_eq_beta_mul_regularized one_pos hβ hx,
    TauCeti.regularizedIncompleteBeta_one_left hβ hx.1 hx.2, beta_one_left hβ]
  ring

/-- Unit right shape evaluation: for `0 < α` and `x ∈ [0, 1]`,
$B(x; \alpha, 1) = x^\alpha / \alpha$. -/
theorem incompleteBeta_one_right {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incompleteBeta x α 1 = x ^ α / α := by
  rw [incompleteBeta_eq_beta_mul_regularized hα one_pos hx,
    TauCeti.regularizedIncompleteBeta_one_right hα hx.1 hx.2, beta_one_right hα]
  ring

/-! ### 2. Continuous Ranked Probability Score (CRPS) -/

/-- Integral definition of the Continuous Ranked Probability Score for a predictive measure `μ`
and realized observation `y`:
$\mathrm{CRPS}(\mu \mid y) =
\int_{\mathbb{R}} (F_\mu(x) - \mathbf{1}_{[y, \infty)}(x))^2 \,\mathrm{d}x$. -/
theorem crps_eq_integral (μ : Measure ℝ) (y : ℝ) :
    crps μ y = ∫ x : ℝ, (cdf μ x - if y ≤ x then (1 : ℝ) else 0) ^ 2 :=
  crps_def μ y

/-- Deterministic forecast reduction: for a point forecast `x₀`,
$\mathrm{CRPS}(\delta_{x_0} \mid y) = |x_0 - y|$. -/
theorem crps_deterministic (x₀ y : ℝ) : crps (Measure.dirac x₀) y = |x₀ - y| :=
  crps_dirac x₀ y

/-- Atomless expectation representation of the CRPS for an integrable atomless probability
measure:
$\mathrm{CRPS}(\mu \mid y) = \mathbb{E}_\mu[|X - y|] - \mathbb{E}_\mu[X (2 F_\mu(X) - 1)]$. -/
theorem crps_eq_expectation_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ x, |x - y| ∂μ) - ∫ x, x * (2 * cdf μ x - 1) ∂μ :=
  Statistics.crps_eq_expectation_sub hint y

/-- Split atomless expectation representation of the CRPS:
$\mathrm{CRPS}(\mu \mid y) =
\mathbb{E}_\mu[|X - y|] + \mathbb{E}_\mu[X] - 2 \mathbb{E}_\mu[X F_\mu(X)]$. -/
theorem crps_eq_expectation_add_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (y : ℝ) :
    crps μ y = (∫ x, |x - y| ∂μ) + (∫ x, x ∂μ) - 2 * ∫ x, x * cdf μ x ∂μ :=
  Statistics.crps_eq_expectation_add_sub hint y

/-! ### 3. Generalized Beta-Prime Distribution and Special Cases -/

/-- Density identification of the generalized Beta-Prime distribution:
$p_Z(z) = \frac{p}{q B(\alpha, \beta)} \frac{(z/q)^{\alpha p - 1}}{(1 + (z/q)^p)^{\alpha + \beta}}$
for $z > 0$ (and $0$ otherwise). -/
theorem gbpMeasure_eq_withDensity (α β p q : ℝ) :
    generalizedBetaPrimeMeasure α β p q =
      volume.withDensity (generalizedBetaPrimePDF α β p q) :=
  generalizedBetaPrimeMeasure_eq_withDensity α β p q

/-- Closed-form CDF of `generalizedBetaPrimeMeasure α β p q` in terms of `w = x^p / (q^p + x^p)`. -/
theorem cdf_gbpMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) :
    cdf (generalizedBetaPrimeMeasure α β p q) x =
      if x ≤ 0 then 0
      else TauCeti.regularizedIncompleteBeta α β (x ^ p / (q ^ p + x ^ p)) :=
  cdf_generalizedBetaPrimeMeasure_eq_div_add hα hβ hp hq x

/-- Finite-mean integrability criterion for `generalizedBetaPrimeMeasure`:
`Integrable id (generalizedBetaPrimeMeasure α β p q) ↔ 1 < β * p`. -/
theorem integrable_id_gbpMeasure_iff {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    Integrable id (generalizedBetaPrimeMeasure α β p q) ↔ 1 < β * p :=
  integrable_id_generalizedBetaPrimeMeasure_iff hα hβ hp hq

/-- Gamma-function formula for the finite mean of `generalizedBetaPrimeMeasure α β p q`
when `1 < β * p`:
$\mu = \frac{q\,\Gamma(\alpha + p^{-1})\,\Gamma(\beta - p^{-1})}{\Gamma(\alpha)\,\Gamma(\beta)}$. -/
theorem integral_id_gbpMeasure_eq_Gamma {α β p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) :
    ∫ x, x ∂generalizedBetaPrimeMeasure α β p q =
      q * Real.Gamma (α + p⁻¹) * Real.Gamma (β - p⁻¹) / (Real.Gamma α * Real.Gamma β) :=
  integral_id_generalizedBetaPrimeMeasure_eq_Gamma hα hp hq hβp

/-- For any nonpositive observation `y ≤ 0`, the CRPS of a finite-mean generalized Beta-Prime
distribution satisfies $\mathrm{CRPS}(\mathrm{GB2}(\alpha, \beta, p, q) \mid y) =
\mathrm{CRPS}(\mathrm{GB2}(\alpha, \beta, p, q) \mid 0) - y$. -/
theorem crps_gbp_of_nonpos {α β p q y : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) (hy : y ≤ 0) :
    crps (generalizedBetaPrimeMeasure α β p q) y =
      crps (generalizedBetaPrimeMeasure α β p q) 0 - y := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  have hint : Integrable id (generalizedBetaPrimeMeasure α β p q) :=
    (integrable_id_gbpMeasure_iff hα hβ hp hq).mpr hβp
  exact crps_of_measure_Iio_eq_zero_of_nonpos hint
    (generalizedBetaPrimeMeasure_Iio_zero α β p q) hy

/-- Pushforward characterization from a Beta distribution: if $X \sim \mathrm{Beta}(\alpha, \beta)$,
then $q (X / (1 - X))^{1/p} \sim \mathrm{GB2}(\alpha, \beta, p, q)$. -/
theorem gbpMeasure_eq_map_betaMeasure {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    generalizedBetaPrimeMeasure α β p q =
      (betaMeasure α β).map (fun x ↦ q * (x / (1 - x)) ^ p⁻¹) :=
  generalizedBetaPrimeMeasure_eq_map_betaMeasure hα hβ hp hq

/-- Random-variable Beta pushforward characterization: if $X \sim \mathrm{Beta}(\alpha, \beta)$,
then $q (X / (1 - X))^{1/p} \sim \mathrm{GB2}(\alpha, \beta, p, q)$. -/
theorem hasLaw_gbpMeasure_of_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β p q : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hX : HasLaw X (betaMeasure α β) P) :
    HasLaw (fun ω ↦ q * (X ω / (1 - X ω)) ^ p⁻¹) (generalizedBetaPrimeMeasure α β p q) P :=
  hasLaw_generalizedBetaPrime_of_betaMeasure hα hβ hp hq hX

/-- Quotient characterization from generalized Gamma laws: the ratio of independent
$\mathrm{GG}(\alpha, p, q_1)$ and $\mathrm{GG}(\beta, p, q_2)$ laws has law
$\mathrm{GB2}(\alpha, \beta, p, q_1 / q_2)$. -/
theorem map_div_generalizedGammaMeasure_eq_gbp {α β p q₁ q₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ((TauCeti.Probability.generalizedGammaMeasure α p q₁).prod
        (TauCeti.Probability.generalizedGammaMeasure β p q₂)).map (fun z ↦ z.1 / z.2) =
      generalizedBetaPrimeMeasure α β p (q₁ / q₂) :=
  map_div_generalizedGammaMeasure hα hβ hp hq₁ hq₂

/-- Random-variable quotient characterization: for independent generalized Gamma variables
$X \sim \mathrm{GG}(\alpha, p, q_1)$ and $Y \sim \mathrm{GG}(\beta, p, q_2)$, $X / Y \sim
\mathrm{GB2}(\alpha, \beta, p, q_1 / q_2)$. -/
theorem hasLaw_div_generalizedGammaMeasure_gbp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {α β p q₁ q₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hXY : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.generalizedGammaMeasure α p q₁) P)
    (hY : HasLaw Y (TauCeti.Probability.generalizedGammaMeasure β p q₂) P) :
    HasLaw (fun ω ↦ X ω / Y ω) (generalizedBetaPrimeMeasure α β p (q₁ / q₂)) P :=
  hasLaw_div_generalizedGammaMeasure hα hβ hp hq₁ hq₂ hXY hX hY

/-- Log-logistic special case ($\alpha = \beta = 1$). -/
theorem gbpMeasure_one_one_eq_logLogistic (p q : ℝ) :
    generalizedBetaPrimeMeasure 1 1 p q = TauCeti.Probability.logLogisticMeasure q p :=
  generalizedBetaPrimeMeasure_one_one_eq_logLogisticMeasure p q

/-- Singh--Maddala special case ($\alpha = 1$). -/
theorem gbpMeasure_one_eq_singhMaddala (β p q : ℝ) :
    generalizedBetaPrimeMeasure 1 β p q = singhMaddalaMeasure β p q :=
  (singhMaddalaMeasure_def β p q).symm

/-- Dagum special case ($\beta = 1$). -/
theorem gbpMeasure_one_right_eq_dagum (α p q : ℝ) :
    generalizedBetaPrimeMeasure α 1 p q = dagumMeasure α p q :=
  (dagumMeasure_def α p q).symm

/-- Fisher--Snedecor $F$ special case ($p = 1$, $q = \beta / \alpha$). -/
theorem gbpMeasure_eq_fisherSnedecor (α β : ℝ) :
    generalizedBetaPrimeMeasure α β 1 (β / α) =
      TauCeti.Probability.fisherSnedecorMeasure (2 * α) (2 * β) :=
  generalizedBetaPrimeMeasure_eq_fisherSnedecorMeasure α β

end Papers.arxiv_2603_13622
