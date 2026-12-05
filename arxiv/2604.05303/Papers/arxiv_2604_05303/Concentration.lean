module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Christian Moya, Di Qi, Xuda Ye,
   "Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
   Distillation", arXiv:2604.05303 (v1), https://arxiv.org/abs/2604.05303. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05303.VariationalOpt
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Moments.Variance
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Log-Likelihood Ratio Concentration, Importance Sampling, and Effective Sample Size

This module formalizes the second half of Section III.B, Section III.C, Section III.D, and the
Rényi–Jeffreys extension from Section III.A of *Jeffreys Flow: Robust Boltzmann Generators for
Rare Event Sampling via Parallel Tempering Distillation* (`arXiv:2604.05303v1`), using only standard
Lean axioms. It covers the $\delta$-instability set and log-likelihood ratio tail concentration
bounds under Jeffreys divergence control (both measure-theoretically and on explicit density-ratio
sets), Euclidean diffeomorphism pushforward Boltzmann stability and importance-weight
proportionality, unbiased importance sampling, Conditional Effective Sample Size (CESS),
measure-theoretic uniform empirical CESS-to-ESS reduction, variance-based hyperparameter selection,
Rényi–Jeffreys divergence, and a continuous Gaussian joint non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2604.05303».instabilitySet`,
  `Papers.«arxiv-2604.05303».upperInstabilitySet`,
  `Papers.«arxiv-2604.05303».lowerInstabilitySet`,
  `Papers.«arxiv-2604.05303».instabilitySet_eq_union`,
  `Papers.«arxiv-2604.05303».disjoint_upperInstabilitySet_lowerInstabilitySet`: the
  $\delta$-instability set $A_\delta = \{x : |\mathrm{llr}(P, Q)(x)| \ge \delta\}$ and its disjoint
  partition into $S_+ = \{x : \mathrm{llr}(P, Q)(x) \ge \delta\}$ and
  $S_- = \{x : \mathrm{llr}(P, Q)(x) \le -\delta\}$.
- `Papers.«arxiv-2604.05303».jeffreysSymIntegrand`,
  `Papers.«arxiv-2604.05303».integral_jeffreysSymIntegrand_le_two_mul`,
  `Papers.«arxiv-2604.05303».measureReal_upperInstabilitySet_le`,
  `Papers.«arxiv-2604.05303».measureReal_lowerInstabilitySet_le`,
  `Papers.«arxiv-2604.05303».max_measureReal_instabilitySet_le_of_jeffreysDiv`,
  `Papers.«arxiv-2604.05303».max_measureReal_instabilitySet_le`,
  `Papers.«arxiv-2604.05303».llr_withDensity_ofReal_ae`,
  `Papers.«arxiv-2604.05303».measureReal_instabilitySet_withDensity_eq`,
  `Papers.«arxiv-2604.05303».max_measureReal_instabilitySet_densityRatio_le`: symmetric Jeffreys
  integrand bound, one-sided tail bounds on $S_+$ and $S_-$, two-sided concentration bound
  $\max(P(A_\delta), Q(A_\delta)) \le \frac{2\epsilon}{\delta(1 - e^{-\delta})}$, and its explicit
  density-ratio formulation on $\{x : |\log(p(x)/q(x))| \ge \delta\}$.
- `Papers.«arxiv-2604.05303».pushforward_measureReal_instabilitySet_le`,
  `Papers.«arxiv-2604.05303».pushforward_max_measureReal_instabilitySet_le`,
  `Papers.«arxiv-2604.05303».pushforward_boltzmannMeasure_densityRatio_instabilitySet_le`:
  concentration of the log-likelihood ratio between a pushforward distribution $F_\# \pi_0$ and
  target $\pi_1$, including the Euclidean diffeomorphism Boltzmann specialization.
- `Papers.«arxiv-2604.05303».importanceWeight`,
  `Papers.«arxiv-2604.05303».boltzmannImportanceWeight`,
  `Papers.«arxiv-2604.05303».boltzmannImportanceWeight_eq_mul_abs`,
  `Papers.«arxiv-2604.05303».importanceWeight_boltzmannMeasure_ae`,
  `Papers.«arxiv-2604.05303».integral_importanceWeight_smul`: Radon–Nikodym and Boltzmann
  importance weights, exact proportionality $w(F(x)) = (Z_0/Z_1)\exp(-U_1(F(x)) + U_0(x) +
  \log|\det F'(x)|)$, and unbiased importance-sampling expectation recovery.
- `Papers.«arxiv-2604.05303».cess`,
  `Papers.«arxiv-2604.05303».cessPullback`,
  `Papers.«arxiv-2604.05303».cess_eq_cessPullback`,
  `Papers.«arxiv-2604.05303».cessPullback_le_one`,
  `Papers.«arxiv-2604.05303».discreteESS`,
  `Papers.«arxiv-2604.05303».discreteESS_le_one`,
  `Papers.«arxiv-2604.05303».empiricalCESS_eq_discreteESS`,
  `Papers.«arxiv-2604.05303».uniformEmpiricalMeasure`,
  `Papers.«arxiv-2604.05303».isProbabilityMeasure_uniformEmpiricalMeasure`,
  `Papers.«arxiv-2604.05303».cess_uniformEmpiricalMeasure_eq_discreteESS`,
  `Papers.«arxiv-2604.05303».cess_uniformEmpiricalMeasure_le_one`: Conditional Effective Sample
  Size (CESS), discrete Effective Sample Size (ESS), $[0, 1]$ Cauchy–Schwarz bounds, and
  measure-theoretic reduction of CESS on the uniform empirical measure to discrete ESS.
- `Papers.«arxiv-2604.05303».jeffreysLambda0`,
  `Papers.«arxiv-2604.05303».jeffreysLambda1`,
  `Papers.«arxiv-2604.05303».totalVariance`,
  `Papers.«arxiv-2604.05303».jeffreysLambda0OfMeasure`,
  `Papers.«arxiv-2604.05303».jeffreysLambda1OfMeasure`,
  `Papers.«arxiv-2604.05303».jeffreysLambda0Real`,
  `Papers.«arxiv-2604.05303».jeffreysLambda1Real`,
  `Papers.«arxiv-2604.05303».weightedRenyiJeffreysDiv`,
  `Papers.«arxiv-2604.05303».exists_singleStep_distillation_and_concentration_witness`:
  variance-scaled hyperparameters $\lambda_0 = \theta\,\mathrm{Var}(\mu_0)$ and
  $\lambda_1 = (1 - \theta)\,\mathrm{Var}(\mu_1)$, Rényi–Jeffreys divergence, and continuous
  Gaussian joint non-vacuity witness for Theorems 1 and 2.

## Source correspondence

- Section III.A (Rényi remark after Eq. (4)):
  `weightedRenyiJeffreysDiv`, `weightedRenyiJeffreysDiv_one`,
  `weightedRenyiJeffreysDiv_eq_zero_iff`.
- Section III.B:
  - Eq. (6): `instabilitySet`, `upperInstabilitySet`, `lowerInstabilitySet`,
    `llr_withDensity_ofReal_ae`, `measureReal_instabilitySet_withDensity_eq`.
  - Lemma 1 (`\label{lemma: concentration}`), Eq. (7) (`\label{eq: mPQb}`):
    `max_measureReal_instabilitySet_le`, `max_measureReal_instabilitySet_le_of_jeffreysDiv`,
    `max_measureReal_instabilitySet_densityRatio_le`.
  - Eq. (8) (`\label{eq: PQep}`): `integral_jeffreysSymIntegrand_eq_toReal_jeffreysDiv`,
    `integral_jeffreysSymIntegrand_le_two_mul`.
  - Eq. (9) (`\label{eq: QPd}`): `measureReal_upperInstabilitySet_le_left`,
    `measureReal_upperInstabilitySet_le`.
  - Eq. (10) (`\label{eq: PQd}`): `measureReal_lowerInstabilitySet_le_left`,
    `measureReal_lowerInstabilitySet_le`.
  - Theorem 2 (`\label{theorem: concentration}`), Eqs. (11)–(12):
    `pushforward_measureReal_instabilitySet_le`, `pushforward_max_measureReal_instabilitySet_le`,
    `pushforward_boltzmannMeasure_densityRatio_instabilitySet_le`.
- Section III.C:
  - Eq. (13): `importanceWeight`, `boltzmannImportanceWeight`,
    `boltzmannImportanceWeight_eq_mul_abs`,
    `boltzmannImportanceWeight_eq_exp_neg_reverseKLLossIntegrand`,
    `importanceWeight_boltzmannMeasure_ae`, `integral_importanceWeight_smul`.
  - Eq. (14): `cess`, `cessPullback`, `cess_eq_cessPullback`, `cessPullback_nonneg`,
    `cessPullback_le_one`, `cess_nonneg`, `cess_le_one`.
  - Eq. (15): `discreteESS`, `discreteESS_nonneg`, `discreteESS_le_one`, `discreteESS_const`,
    `discreteESS_const_mul`, `empiricalCESS_eq_discreteESS`, `uniformEmpiricalMeasure`,
    `cess_uniformEmpiricalMeasure_eq_discreteESS`, `cess_uniformEmpiricalMeasure_le_one`.
- Section III.D:
  - Eq. (16) (`\label{eq: lambda 01}`): `jeffreysLambda0`, `jeffreysLambda1`,
    `jeffreysLambda0_pos`, `jeffreysLambda1_pos`, `totalVariance`, `jeffreysLambda0OfMeasure`,
    `jeffreysLambda1OfMeasure`, `jeffreysLambda0Real`, `jeffreysLambda1Real`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_05303

variable {α β : Type*} {mα : MeasurableSpace α}

/-! ### Section III.B: The $\delta$-Instability Set and Partition into $S_+$ and $S_-$ -/

/-- The **$\delta$-instability set**
$A_\delta(P, Q) = \{x \in \alpha : |\mathrm{llr}(P, Q)(x)| \ge \delta\}$ where the magnitude of the
log-likelihood ratio between $P$ and $Q$ is at least $\delta$. -/
def instabilitySet (P Q : Measure α) (δ : ℝ) : Set α :=
  {x | δ ≤ |llr P Q x|}

/-- Definitional unfolding of `instabilitySet`. -/
theorem instabilitySet_def (P Q : Measure α) (δ : ℝ) :
    instabilitySet P Q δ = {x | δ ≤ |llr P Q x|} := by
  rfl

/-- Membership characterization for `instabilitySet`. -/
@[simp, grind =]
theorem mem_instabilitySet_iff {P Q : Measure α} {δ : ℝ} {x : α} :
    x ∈ instabilitySet P Q δ ↔ δ ≤ |llr P Q x| := by
  rfl

/-- The **upper $\delta$-instability set**
$S_+(P, Q, \delta) = \{x \in \alpha : \mathrm{llr}(P, Q)(x) \ge \delta\}$. -/
def upperInstabilitySet (P Q : Measure α) (δ : ℝ) : Set α :=
  {x | δ ≤ llr P Q x}

/-- Definitional unfolding of `upperInstabilitySet`. -/
theorem upperInstabilitySet_def (P Q : Measure α) (δ : ℝ) :
    upperInstabilitySet P Q δ = {x | δ ≤ llr P Q x} := by
  rfl

/-- Membership characterization for `upperInstabilitySet`. -/
@[simp, grind =]
theorem mem_upperInstabilitySet_iff {P Q : Measure α} {δ : ℝ} {x : α} :
    x ∈ upperInstabilitySet P Q δ ↔ δ ≤ llr P Q x := by
  rfl

/-- The **lower $\delta$-instability set**
$S_-(P, Q, \delta) = \{x \in \alpha : \mathrm{llr}(P, Q)(x) \le -\delta\}$. -/
def lowerInstabilitySet (P Q : Measure α) (δ : ℝ) : Set α :=
  {x | llr P Q x ≤ -δ}

/-- Definitional unfolding of `lowerInstabilitySet`. -/
theorem lowerInstabilitySet_def (P Q : Measure α) (δ : ℝ) :
    lowerInstabilitySet P Q δ = {x | llr P Q x ≤ -δ} := by
  rfl

/-- Membership characterization for `lowerInstabilitySet`. -/
@[simp, grind =]
theorem mem_lowerInstabilitySet_iff {P Q : Measure α} {δ : ℝ} {x : α} :
    x ∈ lowerInstabilitySet P Q δ ↔ llr P Q x ≤ -δ := by
  rfl

/-- The $\delta$-instability set is measurable. -/
@[measurability]
theorem measurableSet_instabilitySet (P Q : Measure α) (δ : ℝ) :
    MeasurableSet (instabilitySet P Q δ) :=
  measurableSet_le measurable_const (measurable_llr P Q).norm

/-- The upper $\delta$-instability set $S_+$ is measurable. -/
@[measurability]
theorem measurableSet_upperInstabilitySet (P Q : Measure α) (δ : ℝ) :
    MeasurableSet (upperInstabilitySet P Q δ) :=
  measurableSet_le measurable_const (measurable_llr P Q)

/-- The lower $\delta$-instability set $S_-$ is measurable. -/
@[measurability]
theorem measurableSet_lowerInstabilitySet (P Q : Measure α) (δ : ℝ) :
    MeasurableSet (lowerInstabilitySet P Q δ) :=
  measurableSet_le (measurable_llr P Q) measurable_const

/-- The $\delta$-instability set decomposes as the union $A_\delta = S_+ \cup S_-$. -/
theorem instabilitySet_eq_union (P Q : Measure α) (δ : ℝ) :
    instabilitySet P Q δ = upperInstabilitySet P Q δ ∪ lowerInstabilitySet P Q δ := by
  ext x
  simp only [mem_instabilitySet_iff, Set.mem_union, mem_upperInstabilitySet_iff,
    mem_lowerInstabilitySet_iff, le_abs]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\delta > 0$, the upper and lower instability sets $S_+$ and $S_-$ are disjoint. -/
theorem disjoint_upperInstabilitySet_lowerInstabilitySet (P Q : Measure α) {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (upperInstabilitySet P Q δ) (lowerInstabilitySet P Q δ) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx_up, hx_low⟩
  simp only [mem_upperInstabilitySet_iff, mem_lowerInstabilitySet_iff] at hx_up hx_low
  linarith

/-- For $\delta > 0$, the real measure of $A_\delta$ under any finite measure $\mu$ equals the sum
of the measures of $S_+$ and $S_-$. -/
theorem measureReal_instabilitySet_eq_add (μ P Q : Measure α) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real (instabilitySet P Q δ) =
      μ.real (upperInstabilitySet P Q δ) + μ.real (lowerInstabilitySet P Q δ) := by
  rw [instabilitySet_eq_union,
    measureReal_union (disjoint_upperInstabilitySet_lowerInstabilitySet P Q hδ)
      (measurableSet_lowerInstabilitySet P Q δ)]

/-! ### Section III.B: Symmetric Jeffreys Integrand and Tail Bounds on $S_+$ and $S_-$ -/

/-- The **symmetric Jeffreys divergence integrand**
$\bigl(\frac{\mathrm{d}P}{\mathrm{d}Q}(x) - 1\bigr) \log \frac{\mathrm{d}P}{\mathrm{d}Q}(x)$
with respect to the reference measure $Q$. -/
noncomputable def jeffreysSymIntegrand (P Q : Measure α) (x : α) : ℝ :=
  ((P.rnDeriv Q x).toReal - 1) * Real.log (P.rnDeriv Q x).toReal

/-- Definitional unfolding of `jeffreysSymIntegrand`. -/
@[simp, grind =]
theorem jeffreysSymIntegrand_apply (P Q : Measure α) (x : α) :
    jeffreysSymIntegrand P Q x =
      ((P.rnDeriv Q x).toReal - 1) * Real.log (P.rnDeriv Q x).toReal := by
  rfl

/-- Elementary scalar nonnegativity: $(r - 1) \log r \ge 0$ for every $r \ge 0$. -/
private lemma sub_one_mul_log_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (r - 1) * Real.log r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rcases le_total r 1 with hr1 | hr1
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr1) (Real.log_nonpos hr_pos.le hr1)
    · exact mul_nonneg (sub_nonneg.mpr hr1) (Real.log_nonneg hr1)

/-- The symmetric Jeffreys integrand is pointwise nonnegative everywhere. -/
theorem jeffreysSymIntegrand_nonneg (P Q : Measure α) (x : α) :
    0 ≤ jeffreysSymIntegrand P Q x :=
  sub_one_mul_log_nonneg ENNReal.toReal_nonneg

/-- On the upper tail $\log r \ge \delta > 0$ with $r \ge 0$, we have $r \ge e^\delta \ge 1$ and
$\delta (1 - e^{-\delta}) r \le (r - 1) \log r$. -/
private lemma upper_tail_mul_le_sub_one_mul_log {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hlog : δ ≤ Real.log r) :
    1 ≤ r ∧ δ * (1 - Real.exp (-δ)) * r ≤ (r - 1) * Real.log r := by
  have hr_pos : 0 < r := by
    refine hr.lt_of_ne' ?_
    rintro rfl
    rw [Real.log_zero] at hlog
    linarith
  have hexp_le : Real.exp δ ≤ r := by
    simpa only [Real.exp_log hr_pos] using Real.exp_le_exp.mpr hlog
  have h1_le_r : 1 ≤ r := (Real.one_le_exp hδ.le).trans hexp_le
  have h_prod : 1 ≤ r * Real.exp (-δ) := by
    calc (1 : ℝ)
        = Real.exp δ * Real.exp (-δ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ r * Real.exp (-δ) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
  have h_sub : r * (1 - Real.exp (-δ)) ≤ r - 1 := by linarith
  refine ⟨h1_le_r, ?_⟩
  calc δ * (1 - Real.exp (-δ)) * r
      = (r * (1 - Real.exp (-δ))) * δ := by ring
    _ ≤ (r - 1) * Real.log r :=
        mul_le_mul h_sub hlog hδ.le (sub_nonneg.mpr h1_le_r)

/-- On the lower tail $\log r \le -\delta$ with $r > 0$ and $\delta > 0$, we have
$r \le e^{-\delta} \le 1$ and $\delta (1 - e^{-\delta}) \le (r - 1) \log r$. -/
private lemma lower_tail_le_sub_one_mul_log {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hlog : Real.log r ≤ -δ) :
    r ≤ 1 ∧ δ * (1 - Real.exp (-δ)) ≤ (r - 1) * Real.log r := by
  have hr_le_exp : r ≤ Real.exp (-δ) := by
    simpa only [Real.exp_log hr] using Real.exp_le_exp.mpr hlog
  have hexp_lt_one : Real.exp (-δ) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hr_le_one : r ≤ 1 := hr_le_exp.trans hexp_lt_one.le
  have h_one_sub : 1 - Real.exp (-δ) ≤ 1 - r := by linarith
  have h_neg_log : δ ≤ -Real.log r := by linarith
  refine ⟨hr_le_one, ?_⟩
  calc δ * (1 - Real.exp (-δ))
      = (1 - Real.exp (-δ)) * δ := mul_comm _ _
    _ ≤ (1 - r) * (-Real.log r) :=
        mul_le_mul h_one_sub h_neg_log hδ.le (sub_nonneg.mpr hr_le_one)
    _ = (r - 1) * Real.log r := by ring

/-- When $P \ll Q$, $Q \ll P$, $\mathrm{llr}(P, Q) \in L^1(P)$, and
$\mathrm{llr}(Q, P) \in L^1(Q)$, the symmetric Jeffreys integrand `jeffreysSymIntegrand P Q` is
integrable with respect to $Q$. -/
theorem integrable_jeffreysSymIntegrand {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint₁ : Integrable (llr P Q) P) (hint₂ : Integrable (llr Q P) Q) :
    Integrable (jeffreysSymIntegrand P Q) Q := by
  have h_neg : llr Q P =ᵐ[Q] fun x ↦ -Real.log (P.rnDeriv Q x).toReal :=
    (neg_llr hQP).mono fun x hx ↦ by
      rw [Pi.neg_apply, neg_eq_iff_eq_neg] at hx
      rw [hx, llr_def]
  have h1 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * Real.log (P.rnDeriv Q x).toReal) Q :=
    (integrable_rnDeriv_mul_log_iff hPQ).2 hint₁
  have h2 : Integrable (fun x ↦ -Real.log (P.rnDeriv Q x).toReal) Q :=
    (integrable_congr h_neg).1 hint₂
  convert h1.add h2 using 1
  ext x
  simp only [jeffreysSymIntegrand_apply, Pi.add_apply]
  ring

/-- The integral of `jeffreysSymIntegrand P Q` with respect to $Q$ equals the real-valued
Jeffreys divergence `(jeffreysDiv P Q).toReal`. -/
theorem integral_jeffreysSymIntegrand_eq_toReal_jeffreysDiv {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint₁ : Integrable (llr P Q) P) (hint₂ : Integrable (llr Q P) Q) :
    ∫ x, jeffreysSymIntegrand P Q x ∂Q = (jeffreysDiv P Q).toReal :=
  (toReal_jeffreysDiv_of_ac hPQ hQP hint₁ hint₂).symm

/-- **Symmetric Jeffreys integral bound under two-sided KL control**:
if $D_{\mathrm{KL}}(P \Vert Q) \le \epsilon$ and $D_{\mathrm{KL}}(Q \Vert P) \le \epsilon$ with
$\epsilon \ge 0$, then
$\int \bigl(\frac{\mathrm{d}P}{\mathrm{d}Q} - 1\bigr) \log \frac{\mathrm{d}P}{\mathrm{d}Q}
\,\mathrm{d}Q \le 2\epsilon$. -/
theorem integral_jeffreysSymIntegrand_le_two_mul {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {ε : ℝ} (hε : 0 ≤ ε)
    (hPQ : klDiv P Q ≤ ENNReal.ofReal ε) (hQP : klDiv Q P ≤ ENNReal.ofReal ε) :
    ∫ x, jeffreysSymIntegrand P Q x ∂Q ≤ 2 * ε := by
  have hPQ_top : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPQ
  have hQP_top : klDiv Q P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQP
  obtain ⟨hPQ_ac, hint₁⟩ := klDiv_ne_top_iff.mp hPQ_top
  obtain ⟨hQP_ac, hint₂⟩ := klDiv_ne_top_iff.mp hQP_top
  rw [integral_jeffreysSymIntegrand_eq_toReal_jeffreysDiv hPQ_ac hQP_ac hint₁ hint₂,
    jeffreysDiv_def, ENNReal.toReal_add hPQ_top hQP_top]
  have h1 : (klDiv P Q).toReal ≤ ε :=
    (ENNReal.toReal_le_toReal hPQ_top ENNReal.ofReal_ne_top).mpr hPQ |>.trans_eq
      (ENNReal.toReal_ofReal hε)
  have h2 : (klDiv Q P).toReal ≤ ε :=
    (ENNReal.toReal_le_toReal hQP_top ENNReal.ofReal_ne_top).mpr hQP |>.trans_eq
      (ENNReal.toReal_ofReal hε)
  linarith

/-- **One-sided measure comparison on $S_+$**: when $P \ll Q$ and $\delta > 0$,
$Q(S_+) \le P(S_+)$. -/
theorem measureReal_upperInstabilitySet_le_left {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) {δ : ℝ} (hδ : 0 < δ) :
    Q.real (upperInstabilitySet P Q δ) ≤ P.real (upperInstabilitySet P Q δ) := by
  have hS : MeasurableSet (upperInstabilitySet P Q δ) := measurableSet_upperInstabilitySet P Q δ
  rw [← Measure.setIntegral_toReal_rnDeriv hPQ (upperInstabilitySet P Q δ),
    ← setIntegral_one_eq_measureReal]
  refine setIntegral_mono_on integrableOn_const Measure.integrable_toReal_rnDeriv.integrableOn hS
    fun x hx ↦ ?_
  exact (upper_tail_mul_le_sub_one_mul_log ENNReal.toReal_nonneg hδ hx).1

/-- **One-sided upper-tail bound on $S_+$**: when $P \ll Q$, $Q \ll P$,
$\mathrm{llr}(P, Q) \in L^1(P)$, $\mathrm{llr}(Q, P) \in L^1(Q)$, and $\delta > 0$,
$P(S_+) \le \frac{1}{\delta(1 - e^{-\delta})}
\int_{S_+} \bigl(\frac{\mathrm{d}P}{\mathrm{d}Q} - 1\bigr)
\log \frac{\mathrm{d}P}{\mathrm{d}Q}\,\mathrm{d}Q$. -/
theorem measureReal_upperInstabilitySet_le {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint₁ : Integrable (llr P Q) P) (hint₂ : Integrable (llr Q P) Q)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real (upperInstabilitySet P Q δ) ≤
      (∫ x in upperInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q) /
        (δ * (1 - Real.exp (-δ))) := by
  have hS : MeasurableSet (upperInstabilitySet P Q δ) := measurableSet_upperInstabilitySet P Q δ
  have h_denom_pos : 0 < δ * (1 - Real.exp (-δ)) :=
    mul_pos hδ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
  rw [le_div_iff₀ h_denom_pos, mul_comm (P.real _),
    ← Measure.setIntegral_toReal_rnDeriv hPQ (upperInstabilitySet P Q δ),
    ← integral_const_mul]
  refine setIntegral_mono_on (Measure.integrable_toReal_rnDeriv.integrableOn.const_mul _)
    (integrable_jeffreysSymIntegrand hPQ hQP hint₁ hint₂).integrableOn hS fun x hx ↦ ?_
  exact (upper_tail_mul_le_sub_one_mul_log ENNReal.toReal_nonneg hδ hx).2

/-- **One-sided measure comparison on $S_-$**: when $P \ll Q$, $Q \ll P$, and $\delta > 0$,
$P(S_-) \le Q(S_-)$. -/
theorem measureReal_lowerInstabilitySet_le_left {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real (lowerInstabilitySet P Q δ) ≤ Q.real (lowerInstabilitySet P Q δ) := by
  have hS : MeasurableSet (lowerInstabilitySet P Q δ) := measurableSet_lowerInstabilitySet P Q δ
  rw [← Measure.setIntegral_toReal_rnDeriv hPQ (lowerInstabilitySet P Q δ),
    ← setIntegral_one_eq_measureReal]
  have h_ae : ∀ᵐ x ∂Q.restrict (lowerInstabilitySet P Q δ), (P.rnDeriv Q x).toReal ≤ 1 := by
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_pos' hQP),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top P Q),
      ae_restrict_mem hS] with x hpos hlt hx
    exact (lower_tail_le_sub_one_mul_log (ENNReal.toReal_pos hpos.ne' hlt.ne) hδ hx).1
  exact setIntegral_mono_ae_restrict Measure.integrable_toReal_rnDeriv.integrableOn
    integrableOn_const h_ae

/-- **One-sided lower-tail bound on $S_-$**: when $P \ll Q$, $Q \ll P$,
$\mathrm{llr}(P, Q) \in L^1(P)$, $\mathrm{llr}(Q, P) \in L^1(Q)$, and $\delta > 0$,
$Q(S_-) \le \frac{1}{\delta(1 - e^{-\delta})}
\int_{S_-} \bigl(\frac{\mathrm{d}P}{\mathrm{d}Q} - 1\bigr)
\log \frac{\mathrm{d}P}{\mathrm{d}Q}\,\mathrm{d}Q$. -/
theorem measureReal_lowerInstabilitySet_le {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint₁ : Integrable (llr P Q) P) (hint₂ : Integrable (llr Q P) Q)
    {δ : ℝ} (hδ : 0 < δ) :
    Q.real (lowerInstabilitySet P Q δ) ≤
      (∫ x in lowerInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q) /
        (δ * (1 - Real.exp (-δ))) := by
  have hS : MeasurableSet (lowerInstabilitySet P Q δ) := measurableSet_lowerInstabilitySet P Q δ
  have h_denom_pos : 0 < δ * (1 - Real.exp (-δ)) :=
    mul_pos hδ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
  rw [le_div_iff₀ h_denom_pos, ← smul_eq_mul,
    ← setIntegral_const (δ * (1 - Real.exp (-δ)))]
  have h_ae : ∀ᵐ x ∂Q.restrict (lowerInstabilitySet P Q δ),
      δ * (1 - Real.exp (-δ)) ≤ jeffreysSymIntegrand P Q x := by
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_pos' hQP),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top P Q),
      ae_restrict_mem hS] with x hpos hlt hx
    exact (lower_tail_le_sub_one_mul_log (ENNReal.toReal_pos hpos.ne' hlt.ne) hδ hx).2
  exact setIntegral_mono_ae_restrict integrableOn_const
    (integrable_jeffreysSymIntegrand hPQ hQP hint₁ hint₂).integrableOn h_ae

/-- **Log-likelihood ratio concentration bound in terms of Jeffreys divergence**:
for finite measures $P$ and $Q$ with $D_{\mathrm{J}}(P, Q) < \infty$ and any threshold
$\delta > 0$,
$\max(P(A_\delta), Q(A_\delta)) \le
\frac{D_{\mathrm{J}}(P, Q)}{\delta(1 - e^{-\delta})}$. -/
theorem max_measureReal_instabilitySet_le_of_jeffreysDiv {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hJ : jeffreysDiv P Q ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    max (P.real (instabilitySet P Q δ)) (Q.real (instabilitySet P Q δ)) ≤
      (jeffreysDiv P Q).toReal / (δ * (1 - Real.exp (-δ))) := by
  obtain ⟨hPQ, hQP, hint₁, hint₂⟩ := jeffreysDiv_ne_top_iff.mp hJ
  have h_denom_pos : 0 < δ * (1 - Real.exp (-δ)) :=
    mul_pos hδ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
  have h_int : Integrable (jeffreysSymIntegrand P Q) Q :=
    integrable_jeffreysSymIntegrand hPQ hQP hint₁ hint₂
  have h_sum_le :
      P.real (upperInstabilitySet P Q δ) + Q.real (lowerInstabilitySet P Q δ) ≤
        (jeffreysDiv P Q).toReal / (δ * (1 - Real.exp (-δ))) := by
    have h_up := measureReal_upperInstabilitySet_le hPQ hQP hint₁ hint₂ hδ
    have h_low := measureReal_lowerInstabilitySet_le hPQ hQP hint₁ hint₂ hδ
    have h_union :
        (∫ x in upperInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q) +
          (∫ x in lowerInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q) ≤
        (jeffreysDiv P Q).toReal := by
      rw [← setIntegral_union (disjoint_upperInstabilitySet_lowerInstabilitySet P Q hδ)
          (measurableSet_lowerInstabilitySet P Q δ) h_int.integrableOn h_int.integrableOn,
        ← integral_jeffreysSymIntegrand_eq_toReal_jeffreysDiv hPQ hQP hint₁ hint₂]
      exact setIntegral_le_integral h_int (ae_of_all _ (jeffreysSymIntegrand_nonneg P Q))
    calc P.real (upperInstabilitySet P Q δ) + Q.real (lowerInstabilitySet P Q δ)
        ≤ ((∫ x in upperInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q) +
            (∫ x in lowerInstabilitySet P Q δ, jeffreysSymIntegrand P Q x ∂Q)) /
              (δ * (1 - Real.exp (-δ))) := by
          rw [add_div]
          exact add_le_add h_up h_low
      _ ≤ (jeffreysDiv P Q).toReal / (δ * (1 - Real.exp (-δ))) :=
          div_le_div_of_nonneg_right h_union h_denom_pos.le
  refine max_le ?_ ?_
  · rw [measureReal_instabilitySet_eq_add P P Q hδ]
    linarith [measureReal_lowerInstabilitySet_le_left hPQ hQP hδ]
  · rw [measureReal_instabilitySet_eq_add Q P Q hδ]
    linarith [measureReal_upperInstabilitySet_le_left hPQ hδ]

/-- **Log-likelihood ratio concentration bound under two-sided KL divergence control**:
if $D_{\mathrm{KL}}(P \Vert Q) \le \epsilon$ and $D_{\mathrm{KL}}(Q \Vert P) \le \epsilon$ with
$\epsilon \ge 0$ and $\delta > 0$, then
$\max(P(A_\delta), Q(A_\delta)) \le \frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem max_measureReal_instabilitySet_le {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : klDiv P Q ≤ ENNReal.ofReal ε) (hQP : klDiv Q P ≤ ENNReal.ofReal ε) :
    max (P.real (instabilitySet P Q δ)) (Q.real (instabilitySet P Q δ)) ≤
      2 * ε / (δ * (1 - Real.exp (-δ))) := by
  have hPQ_top : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPQ
  have hQP_top : klDiv Q P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQP
  have hJ_top : jeffreysDiv P Q ≠ ∞ := by
    rw [jeffreysDiv_def]
    exact ENNReal.add_ne_top.mpr ⟨hPQ_top, hQP_top⟩
  obtain ⟨hPQ_ac, hint₁⟩ := klDiv_ne_top_iff.mp hPQ_top
  obtain ⟨hQP_ac, hint₂⟩ := klDiv_ne_top_iff.mp hQP_top
  have h_denom_pos : 0 < δ * (1 - Real.exp (-δ)) :=
    mul_pos hδ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
  have hJ_le : (jeffreysDiv P Q).toReal ≤ 2 * ε := by
    rw [← integral_jeffreysSymIntegrand_eq_toReal_jeffreysDiv hPQ_ac hQP_ac hint₁ hint₂]
    exact integral_jeffreysSymIntegrand_le_two_mul hε hPQ hQP
  exact (max_measureReal_instabilitySet_le_of_jeffreysDiv hJ_top hδ).trans
    (div_le_div_of_nonneg_right hJ_le h_denom_pos.le)

/-- **Density specialization of the log-likelihood ratio concentration bound**:
for measures $P = \nu.\mathrm{withDensity}(p)$ and $Q = \nu.\mathrm{withDensity}(q)$ defined by
real densities $p, q : \alpha \to \mathbb{R}$ with respect to a reference measure $\nu$, if
$D_{\mathrm{KL}}(P \Vert Q) \le \epsilon$ and $D_{\mathrm{KL}}(Q \Vert P) \le \epsilon$ with
$\epsilon \ge 0$ and $\delta > 0$, then
$\max(P(A_\delta(P, Q)), Q(A_\delta(P, Q))) \le \frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem max_measureReal_instabilitySet_withDensity_le (ν : Measure α) (p q : α → ℝ)
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≤ ENNReal.ofReal ε)
    (hQP : klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) ≤ ENNReal.ofReal ε) :
    max ((ν.withDensity (fun x ↦ ENNReal.ofReal (p x))).real
          (instabilitySet (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
            (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) δ))
        ((ν.withDensity (fun x ↦ ENNReal.ofReal (q x))).real
          (instabilitySet (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
            (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) δ)) ≤
      2 * ε / (δ * (1 - Real.exp (-δ))) :=
  max_measureReal_instabilitySet_le hε hδ hPQ hQP

/-- **Almost-everywhere log-likelihood ratio for real densities**:
for a $\sigma$-finite reference measure $\nu$ and measurable real densities $p, q : \alpha \to
\mathbb{R}$ that are $\nu$-almost everywhere strictly positive,
$\mathrm{llr}(\nu.\mathrm{withDensity}\,p, \nu.\mathrm{withDensity}\,q)(x) =
\log(p(x) / q(x))$ holds $\nu$-almost everywhere. -/
theorem llr_withDensity_ofReal_ae {ν : Measure α} [SigmaFinite ν] {p q : α → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ᵐ x ∂ν, 0 < p x) (hq_pos : ∀ᵐ x ∂ν, 0 < q x) :
    llr (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) =ᵐ[ν]
      fun x ↦ Real.log (p x / q x) := by
  have : SigmaFinite (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  have hq_ne_zero : ∀ᵐ x ∂ν, ENNReal.ofReal (q x) ≠ 0 :=
    hq_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne'
  have hq_ne_top : ∀ᵐ x ∂ν, ENNReal.ofReal (q x) ≠ ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_withDensity_right
      (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) ν
      hq_meas.ennreal_ofReal.aemeasurable hq_ne_zero hq_ne_top,
    Measure.rnDeriv_withDensity ν hp_meas.ennreal_ofReal, hp_pos, hq_pos] with
    x hx_right hx_left hpx hqx
  rw [llr, hx_right, hx_left, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hqx.le, ENNReal.toReal_ofReal hpx.le, inv_mul_eq_div]

/-- **Instability-set measure equality for strictly positive densities**:
for finite measures $P = \nu.\mathrm{withDensity}\,p$ and $Q = \nu.\mathrm{withDensity}\,q$
with measurable $\nu$-a.e. positive densities $p, q : \alpha \to \mathbb{R}$, the measure-theoretic
$\delta$-instability set $A_\delta(P, Q)$ has the same $P$- and $Q$-measure as the explicit
density-ratio set $\{x : |\log(p(x)/q(x))| \ge \delta\}$. -/
theorem measureReal_instabilitySet_withDensity_eq {ν : Measure α} [SigmaFinite ν] {p q : α → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ᵐ x ∂ν, 0 < p x) (hq_pos : ∀ᵐ x ∂ν, 0 < q x) (δ : ℝ) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))).real
        (instabilitySet (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
          (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) δ) =
      (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))).real
        {x | δ ≤ |Real.log (p x / q x)|} ∧
    (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))).real
        (instabilitySet (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
          (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) δ) =
      (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))).real
        {x | δ ≤ |Real.log (p x / q x)|} := by
  have hllr := llr_withDensity_ofReal_ae hp_meas hq_meas hp_pos hq_pos
  have hset : (instabilitySet (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) δ : Set α) =ᵐ[ν]
      {x | δ ≤ |Real.log (p x / q x)|} := by
    refine hllr.mono fun x hx ↦ ?_
    rw [mem_instabilitySet_iff, hx]
    rfl
  exact ⟨measureReal_congr ((withDensity_absolutelyContinuous _ _).ae_le hset),
    measureReal_congr ((withDensity_absolutelyContinuous _ _).ae_le hset)⟩

/-- **Explicit density-ratio concentration bound**:
for finite measures $P = \nu.\mathrm{withDensity}\,p$ and $Q = \nu.\mathrm{withDensity}\,q$
with measurable $\nu$-a.e. positive densities $p, q : \alpha \to \mathbb{R}$ satisfying
$D_{\mathrm{KL}}(P \Vert Q) \le \epsilon$ and $D_{\mathrm{KL}}(Q \Vert P) \le \epsilon$ with
$\epsilon \ge 0$ and $\delta > 0$,
$\max\bigl(P(\{x : |\log(p(x)/q(x))| \ge \delta\}),
Q(\{x : |\log(p(x)/q(x))| \ge \delta\})\bigr) \le
\frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem max_measureReal_instabilitySet_densityRatio_le {ν : Measure α} [SigmaFinite ν]
    {p q : α → ℝ}
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsFiniteMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))]
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ᵐ x ∂ν, 0 < p x) (hq_pos : ∀ᵐ x ∂ν, 0 < q x)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hPQ : klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (p x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (q x))) ≤ ENNReal.ofReal ε)
    (hQP : klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (q x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) ≤ ENNReal.ofReal ε) :
    max ((ν.withDensity (fun x ↦ ENNReal.ofReal (p x))).real
          {x | δ ≤ |Real.log (p x / q x)|})
        ((ν.withDensity (fun x ↦ ENNReal.ofReal (q x))).real
          {x | δ ≤ |Real.log (p x / q x)|}) ≤
      2 * ε / (δ * (1 - Real.exp (-δ))) := by
  have ⟨hP, hQ⟩ := measureReal_instabilitySet_withDensity_eq hp_meas hq_meas hp_pos hq_pos δ
  rw [← hP, ← hQ]
  exact max_measureReal_instabilitySet_le hε hδ hPQ hQP

/-- **Boltzmann-distribution specialization of the log-likelihood ratio concentration bound**:
for two Boltzmann measures $\pi_0 = \mathrm{boltzmannMeasure}(\nu, U_0)$ and
$\pi_1 = \mathrm{boltzmannMeasure}(\nu, U_1)$ satisfying
$D_{\mathrm{KL}}(\pi_0 \Vert \pi_1) \le \epsilon$ and
$D_{\mathrm{KL}}(\pi_1 \Vert \pi_0) \le \epsilon$ with $\epsilon \ge 0$ and $\delta > 0$,
$\max(\pi_0(A_\delta(\pi_0, \pi_1)), \pi_1(A_\delta(\pi_0, \pi_1))) \le
\frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem max_measureReal_instabilitySet_boltzmannMeasure_le (ν : Measure α) (U₀ U₁ : α → ℝ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h₀₁ : klDiv (boltzmannMeasure ν U₀) (boltzmannMeasure ν U₁) ≤ ENNReal.ofReal ε)
    (h₁₀ : klDiv (boltzmannMeasure ν U₁) (boltzmannMeasure ν U₀) ≤ ENNReal.ofReal ε) :
    max ((boltzmannMeasure ν U₀).real
          (instabilitySet (boltzmannMeasure ν U₀) (boltzmannMeasure ν U₁) δ))
        ((boltzmannMeasure ν U₁).real
          (instabilitySet (boltzmannMeasure ν U₀) (boltzmannMeasure ν U₁) δ)) ≤
      2 * ε / (δ * (1 - Real.exp (-δ))) := by
  have : IsFiniteMeasure (boltzmannMeasure ν U₀) := by
    rw [boltzmannMeasure_def]; infer_instance
  have : IsFiniteMeasure (boltzmannMeasure ν U₁) := by
    rw [boltzmannMeasure_def]; infer_instance
  exact max_measureReal_instabilitySet_le hε hδ h₀₁ h₁₀

/-- **Pushforward log-likelihood ratio concentration bound**:
given finite measures $\pi_0$ on $\alpha$ and $\pi_1$ on $\beta$ and a transport map
$F : \alpha \to \beta$ satisfying $D_{\mathrm{KL}}(F_\# \pi_0 \Vert \pi_1) \le \epsilon$ and
$D_{\mathrm{KL}}(\pi_1 \Vert F_\# \pi_0) \le \epsilon$ with $\epsilon \ge 0$, for every
$\delta > 0$:
$(F_\# \pi_0)(A_\delta(F_\# \pi_0, \pi_1)) \le \frac{2\epsilon}{\delta(1 - e^{-\delta})}$ and
$\pi_1(A_\delta(F_\# \pi_0, \pi_1)) \le \frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem pushforward_measureReal_instabilitySet_le [MeasurableSpace β]
    {π₀ : Measure α} {π₁ : Measure β}
    [IsFiniteMeasure π₀] [IsFiniteMeasure π₁] (F : α → β)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h_rev : klDiv (π₀.map F) π₁ ≤ ENNReal.ofReal ε)
    (h_fwd : klDiv π₁ (π₀.map F) ≤ ENNReal.ofReal ε) :
    (π₀.map F).real (instabilitySet (π₀.map F) π₁ δ) ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) ∧
      π₁.real (instabilitySet (π₀.map F) π₁ δ) ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) :=
  max_le_iff.mp (max_measureReal_instabilitySet_le hε hδ h_rev h_fwd)

/-- Combined `max` form of the pushforward log-likelihood ratio concentration bound. -/
theorem pushforward_max_measureReal_instabilitySet_le [MeasurableSpace β]
    {π₀ : Measure α} {π₁ : Measure β}
    [IsFiniteMeasure π₀] [IsFiniteMeasure π₁] (F : α → β)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h_rev : klDiv (π₀.map F) π₁ ≤ ENNReal.ofReal ε)
    (h_fwd : klDiv π₁ (π₀.map F) ≤ ENNReal.ofReal ε) :
    max ((π₀.map F).real (instabilitySet (π₀.map F) π₁ δ))
        (π₁.real (instabilitySet (π₀.map F) π₁ δ)) ≤
      2 * ε / (δ * (1 - Real.exp (-δ))) :=
  max_measureReal_instabilitySet_le hε hδ h_rev h_fwd

/-- **Euclidean diffeomorphism Boltzmann pushforward concentration bound**:
for a Haar measure $\mu$ on a finite-dimensional real normed space $E$, a differentiable bijection
$F : E \simeq E$ with nonvanishing Jacobian determinant $\det F'(x) \ne 0$, and Boltzmann
distributions $\pi_0 = \mathrm{boltzmannMeasure}(\mu, U_0)$ and
$\pi_1 = \mathrm{boltzmannMeasure}(\mu, U_1)$ satisfying
$D_{\mathrm{KL}}(F_\# \pi_0 \Vert \pi_1) \le \epsilon$ and
$D_{\mathrm{KL}}(\pi_1 \Vert F_\# \pi_0) \le \epsilon$ with $\epsilon \ge 0$ and $\delta > 0$,
the explicit density-ratio instability set
$\{y \in E : |\log((F_\# \pi_0)(y) / \pi_1(y))| \ge \delta\}$ has both $(F_\# \pi_0)$-probability
and $\pi_1$-probability at most $\frac{2\epsilon}{\delta(1 - e^{-\delta})}$. -/
theorem pushforward_boltzmannMeasure_densityRatio_instabilitySet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h_rev : klDiv ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁) ≤ ENNReal.ofReal ε)
    (h_fwd : klDiv (boltzmannMeasure μ U₁) ((boltzmannMeasure μ U₀).map F) ≤ ENNReal.ofReal ε) :
    ((boltzmannMeasure μ U₀).map F).real
        {y : E | δ ≤ |Real.log
          (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
            F.symm (fun x ↦ (F' x).det) y /
            (Real.exp (-U₁ y) / boltzmannPartition μ U₁))|} ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) ∧
      (boltzmannMeasure μ U₁).real
        {y : E | δ ≤ |Real.log
          (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
            F.symm (fun x ↦ (F' x).det) y /
            (Real.exp (-U₁ y) / boltzmannPartition μ U₁))|} ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) := by
  have : IsProbabilityMeasure (boltzmannMeasure μ U₀) := isProbabilityMeasure_boltzmannMeasure hU₀
  have : IsProbabilityMeasure (boltzmannMeasure μ U₁) := isProbabilityMeasure_boltzmannMeasure hU₁
  have hZ₀ : 0 < boltzmannPartition μ U₀ := boltzmannPartition_pos hU₀
  have hZ₁ : 0 < boltzmannPartition μ U₁ := boltzmannPartition_pos hU₁
  have hllr_base := llr_boltzmannMeasure_map_boltzmannMeasure_ae_base hF' hdet hU₀ hU₁
  have hllr_ratio :
      llr ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁) =ᵐ[μ]
        fun y ↦ Real.log
          (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
            F.symm (fun x ↦ (F' x).det) y /
            (Real.exp (-U₁ y) / boltzmannPartition μ U₁)) := by
    filter_upwards [hllr_base] with y hy
    have hlog := log_normalized_pushforwardDensity_div_eq U₀ U₁ F F.symm (fun z ↦ (F' z).det)
      hZ₀ hZ₁ (F.symm y) (F.symm_apply_apply _) (hdet (F.symm y))
    rw [F.apply_symm_apply] at hlog
    exact hy.trans hlog.symm
  have hset_ae :
      (instabilitySet ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁) δ : Set E) =ᵐ[μ]
        {y : E | δ ≤ |Real.log
          (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
            F.symm (fun x ↦ (F' x).det) y /
            (Real.exp (-U₁ y) / boltzmannPartition μ U₁))|} := by
    refine hllr_ratio.mono fun y hy ↦ ?_
    rw [mem_instabilitySet_iff, hy]
    rfl
  have hmap_ac : (boltzmannMeasure μ U₀).map F ≪ μ := by
    rw [boltzmannMeasure_map_eq_withDensity_pushforwardDensity hF' hdet U₀]
    exact withDensity_absolutelyContinuous _ _
  have hboltz₁_ac : boltzmannMeasure μ U₁ ≪ μ := boltzmannMeasure_absolutelyContinuous μ U₁
  have hmain := pushforward_measureReal_instabilitySet_le F hε hδ h_rev h_fwd
  rw [measureReal_congr (hmap_ac.ae_le hset_ae), measureReal_congr (hboltz₁_ac.ae_le hset_ae)]
    at hmain
  exact hmain

/-! ### Section III.C: Unbiased Estimation via Importance Sampling, CESS, and ESS -/

/-- The **measure-theoretic importance weight**
$w(y) = \frac{\mathrm{d}\pi_1}{\mathrm{d}(F_\# \pi_0)}(y)$ between the target measure $\pi_1$ and
the pushforward measure $F_\# \pi_0$. -/
noncomputable def importanceWeight [MeasurableSpace β]
    (π₀ : Measure α) (π₁ : Measure β) (F : α → β) (y : β) : ℝ :=
  (π₁.rnDeriv (π₀.map F) y).toReal

/-- Definitional unfolding of `importanceWeight`. -/
@[simp, grind =]
theorem importanceWeight_apply [MeasurableSpace β]
    (π₀ : Measure α) (π₁ : Measure β) (F : α → β) (y : β) :
    importanceWeight π₀ π₁ F y = (π₁.rnDeriv (π₀.map F) y).toReal := by
  rfl

/-- The **unnormalized Boltzmann importance weight**
$w(x) = \exp\bigl(-U_1(F(x)) + U_0(x) + \log |\det \nabla F(x)|\bigr)$ evaluated at a base sample
$x$. -/
noncomputable def boltzmannImportanceWeight (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β)
    (jacDet : α → ℝ) (x : α) : ℝ :=
  Real.exp (-U₁ (F x) + U₀ x + Real.log |jacDet x|)

/-- Definitional unfolding of `boltzmannImportanceWeight`. -/
@[simp, grind =]
theorem boltzmannImportanceWeight_apply (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β)
    (jacDet : α → ℝ) (x : α) :
    boltzmannImportanceWeight U₀ U₁ F jacDet x =
      Real.exp (-U₁ (F x) + U₀ x + Real.log |jacDet x|) := by
  rfl

/-- The unnormalized Boltzmann importance weight is the exponential of the negative single-sample
reverse KL loss integrand:
$w(x) = \exp\bigl(-\ell_{\mathrm{rKL}}(x)\bigr)$. -/
theorem boltzmannImportanceWeight_eq_exp_neg_reverseKLLossIntegrand
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (jacDet : α → ℝ) (x : α) :
    boltzmannImportanceWeight U₀ U₁ F jacDet x =
      Real.exp (-reverseKLLossIntegrand U₀ U₁ F jacDet x) := by
  simp only [boltzmannImportanceWeight_apply, reverseKLLossIntegrand_apply]
  congr 1
  ring

/-- When $\det \nabla F(x) \ne 0$, the unnormalized Boltzmann importance weight factors as
$e^{-U_1(F(x)) + U_0(x)} |\det \nabla F(x)|$. -/
theorem boltzmannImportanceWeight_eq_mul_abs
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (jacDet : α → ℝ) (x : α)
    (hDet : jacDet x ≠ 0) :
    boltzmannImportanceWeight U₀ U₁ F jacDet x =
      Real.exp (-U₁ (F x) + U₀ x) * |jacDet x| := by
  rw [boltzmannImportanceWeight_apply, Real.exp_add, Real.exp_log (abs_pos.mpr hDet)]

/-- When $F^{-1}(F(x)) = x$ and $\det \nabla F(x) \ne 0$, the unnormalized Boltzmann importance
weight equals the ratio of the unnormalized target density $e^{-U_1(F(x))}$ to the pushforward
density $(F_\# e^{-U_0})(F(x))$. -/
theorem boltzmannImportanceWeight_eq_div_pushforwardDensity
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (FInv : β → α) (jacDet : α → ℝ) (x : α)
    (hInv : FInv (F x) = x) (hDet : jacDet x ≠ 0) :
    boltzmannImportanceWeight U₀ U₁ F jacDet x =
      Real.exp (-U₁ (F x)) /
        pushforwardDensity (fun z ↦ Real.exp (-U₀ z)) FInv jacDet (F x) := by
  rw [boltzmannImportanceWeight_eq_mul_abs U₀ U₁ F jacDet x hDet, pushforwardDensity_apply, hInv,
    Real.exp_add, Real.exp_neg (U₀ x)]
  have := (Real.exp_pos (U₀ x)).ne'
  have := abs_ne_zero.mpr hDet
  field_simp

private lemma quasiMeasurePreserving_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0) :
    QuasiMeasurePreserving F μ μ := by
  have hF_meas : Measurable F :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hF' x).continuousAt).measurable
  refine ⟨hF_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hF_meas hs]
  have hlin : ∫⁻ x in F ⁻¹' s, ENNReal.ofReal |(F' x).det| ∂μ = 0 := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image μ (hF_meas hs)
      (fun x _ ↦ (hF' x).hasFDerivWithinAt) F.injective.injOn,
      F.surjective.image_preimage, hμs]
  have hae_zero : (fun x ↦ ENNReal.ofReal |(F' x).det|) =ᵐ[μ.restrict (F ⁻¹' s)] 0 :=
    (lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin μ (hF_meas hs)
      (fun x _ ↦ (hF' x).hasFDerivWithinAt))).mp hlin
  have h_empty : ∀ᵐ x ∂μ.restrict (F ⁻¹' s), False := by
    filter_upwards [hae_zero] with x hx
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hdet x))).ne' hx
  rw [ae_iff] at h_empty
  simpa [Measure.restrict_apply_univ] using h_empty

/-- **Target-coordinate Boltzmann importance-weight proportionality**:
for Haar measure $\mu$ on a finite-dimensional real normed space $E$, a differentiable bijection
$F : E \simeq E$ with nonvanishing Jacobian determinant, and Boltzmann potentials $U_0, U_1$,
the measure-theoretic importance weight $w(y) = \frac{\mathrm{d}\pi_1}{\mathrm{d}(F_\# \pi_0)}(y)$
satisfies
$w(y) = \frac{Z(U_0)}{Z(U_1)} \exp\bigl(-U_1(y) + U_0(F^{-1}(y)) +
\log |\det F'(F^{-1}(y))|\bigr)$ $\mu$-almost everywhere. -/
theorem importanceWeight_boltzmannMeasure_ae_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ) :
    ∀ᵐ y ∂μ,
      importanceWeight (boltzmannMeasure μ U₀) (boltzmannMeasure μ U₁) F y =
        (boltzmannPartition μ U₀ / boltzmannPartition μ U₁) *
          boltzmannImportanceWeight U₀ U₁ F (fun z ↦ (F' z).det) (F.symm y) := by
  have hF_meas : Measurable F :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hF' x).continuousAt).measurable
  have hZ₀ : 0 < boltzmannPartition μ U₀ := boltzmannPartition_pos hU₀
  have hZ₁ : 0 < boltzmannPartition μ U₁ := boltzmannPartition_pos hU₁
  set P : Measure E := (boltzmannMeasure μ U₀).map F
  set Q : Measure E := boltzmannMeasure μ U₁
  have : IsProbabilityMeasure (boltzmannMeasure μ U₀) := isProbabilityMeasure_boltzmannMeasure hU₀
  have : IsProbabilityMeasure Q := isProbabilityMeasure_boltzmannMeasure hU₁
  have : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hF_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ_P : μ ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
    rw [Measure.map_apply hF_meas hs] at hzero
    have hpre : μ (F ⁻¹' s) = 0 := absolutelyContinuous_boltzmannMeasure hU₀ hzero
    rw [← F.surjective.image_preimage s]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x _ ↦ (hF' x).differentiableAt.differentiableWithinAt) hpre
  have hμ_Q : μ ≪ Q := absolutelyContinuous_boltzmannMeasure hU₁
  have hQP : Q ≪ P := (boltzmannMeasure_absolutelyContinuous μ U₁).trans hμ_P
  have hmul_ae : (Q.rnDeriv P * P.rnDeriv Q) =ᵐ[Q] 1 :=
    (Measure.rnDeriv_mul_rnDeriv (κ := Q) hQP).trans (Measure.rnDeriv_self Q)
  filter_upwards [hμ_Q.ae_le hmul_ae, hμ_Q.ae_le (Measure.rnDeriv_pos' hQP),
    hμ_Q.ae_le (Measure.rnDeriv_lt_top P Q),
    llr_boltzmannMeasure_map_boltzmannMeasure_ae_base hF' hdet hU₀ hU₁] with
    y hmul hpos hlt_PQ hllr
  simp only [Pi.mul_apply, Pi.one_apply] at hmul
  have hmul_r : (Q.rnDeriv P y).toReal * (P.rnDeriv Q y).toReal = 1 := by
    rw [← ENNReal.toReal_mul, hmul, ENNReal.toReal_one]
  have hr_pos : 0 < (P.rnDeriv Q y).toReal := ENNReal.toReal_pos hpos.ne' hlt_PQ.ne
  have hinv : (Q.rnDeriv P y).toReal = ((P.rnDeriv Q y).toReal)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul_r
  rw [importanceWeight_apply, hinv, ← Real.exp_log hr_pos, ← Real.exp_neg,
    show Real.log (P.rnDeriv Q y).toReal = llr P Q y from rfl, hllr,
    boltzmannImportanceWeight_eq_exp_neg_reverseKLLossIntegrand,
    show -(reverseKLLossIntegrand U₀ U₁ F (fun z ↦ (F' z).det) (F.symm y) +
        Real.log (boltzmannPartition μ U₁) - Real.log (boltzmannPartition μ U₀)) =
      (Real.log (boltzmannPartition μ U₀) - Real.log (boltzmannPartition μ U₁)) +
        -reverseKLLossIntegrand U₀ U₁ F (fun z ↦ (F' z).det) (F.symm y) by ring,
    Real.exp_add, Real.exp_sub, Real.exp_log hZ₀, Real.exp_log hZ₁]

/-- **Exact Boltzmann importance-weight proportionality in base coordinates**:
for Haar measure $\mu$ on a finite-dimensional real normed space $E$, a differentiable bijection
$F : E \simeq E$ with nonvanishing Jacobian determinant, and Boltzmann potentials $U_0, U_1$,
the measure-theoretic importance weight $w(y) = \frac{\mathrm{d}\pi_1}{\mathrm{d}(F_\# \pi_0)}(y)$
evaluated at $y = F(x)$ equals
$\frac{Z(U_0)}{Z(U_1)} \exp\bigl(-U_1(F(x)) + U_0(x) + \log |\det F'(x)|\bigr)$
$\mu$-almost everywhere. -/
theorem importanceWeight_boltzmannMeasure_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ) :
    ∀ᵐ x ∂μ,
      importanceWeight (boltzmannMeasure μ U₀) (boltzmannMeasure μ U₁) F (F x) =
        (boltzmannPartition μ U₀ / boltzmannPartition μ U₁) *
          boltzmannImportanceWeight U₀ U₁ F (fun z ↦ (F' z).det) x := by
  have hqmp := quasiMeasurePreserving_of_hasFDerivAt (μ := μ) hF' hdet
  filter_upwards [hqmp.ae (importanceWeight_boltzmannMeasure_ae_target hF' hdet hU₀ hU₁)] with x hx
  simpa [F.symm_apply_apply] using hx

/-- **Unbiased expectation estimation via importance sampling**:
when $\pi_1 \ll F_\# \pi_0$, reweighting samples from $F_\# \pi_0$ by `importanceWeight π₀ π₁ F`
recovers the exact expectation under $\pi_1$ for any observable $\varphi : \beta \to E$. -/
theorem integral_importanceWeight_smul [MeasurableSpace β]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π₀ : Measure α} {π₁ : Measure β} {F : α → β}
    [SigmaFinite π₁] [π₁.HaveLebesgueDecomposition (π₀.map F)]
    (h_ac : π₁ ≪ π₀.map F) (φ : β → E) :
    ∫ y, importanceWeight π₀ π₁ F y • φ y ∂(π₀.map F) = ∫ y, φ y ∂π₁ :=
  integral_rnDeriv_smul h_ac

/-- The **Conditional Effective Sample Size (CESS)**
$\mathrm{CESS}(F, w) = \frac{\bigl(\int w(y)\,\mathrm{d}(F_\# \mu_0)(y)\bigr)^2}
{\int w(y)^2\,\mathrm{d}(F_\# \mu_0)(y)}$ of a transport map $F$ and importance weight $w$ with
respect to a base distribution $\mu_0$. -/
noncomputable def cess [MeasurableSpace β] (μ₀ : Measure α) (F : α → β) (w : β → ℝ) : ℝ :=
  (∫ y, w y ∂(μ₀.map F)) ^ 2 / (∫ y, w y ^ 2 ∂(μ₀.map F))

/-- Definitional unfolding of `cess`. -/
theorem cess_def [MeasurableSpace β] (μ₀ : Measure α) (F : α → β) (w : β → ℝ) :
    cess μ₀ F w = (∫ y, w y ∂(μ₀.map F)) ^ 2 / (∫ y, w y ^ 2 ∂(μ₀.map F)) := by
  rfl

/-- The **pullback form of Conditional Effective Sample Size**
$\frac{\bigl(\int w(F(x))\,\mathrm{d}\mu_0(x)\bigr)^2}{\int w(F(x))^2\,\mathrm{d}\mu_0(x)}$
integrated directly over $\mu_0$. -/
noncomputable def cessPullback (μ₀ : Measure α) (F : α → β) (w : β → ℝ) : ℝ :=
  (∫ x, w (F x) ∂μ₀) ^ 2 / (∫ x, w (F x) ^ 2 ∂μ₀)

/-- Definitional unfolding of `cessPullback`. -/
theorem cessPullback_def (μ₀ : Measure α) (F : α → β) (w : β → ℝ) :
    cessPullback μ₀ F w = (∫ x, w (F x) ∂μ₀) ^ 2 / (∫ x, w (F x) ^ 2 ∂μ₀) := by
  rfl

/-- For measurable $F$ and $w$, `cess` coincides with `cessPullback`. -/
theorem cess_eq_cessPullback [MeasurableSpace β] (μ₀ : Measure α) {F : α → β} {w : β → ℝ}
    (hF : Measurable F) (hw : Measurable w) :
    cess μ₀ F w = cessPullback μ₀ F w := by
  rw [cess_def, cessPullback_def,
    integral_map hF.aemeasurable hw.aestronglyMeasurable,
    integral_map hF.aemeasurable (hw.pow_const 2).aestronglyMeasurable]

/-- `cess` is always nonnegative. -/
theorem cess_nonneg [MeasurableSpace β] (μ₀ : Measure α) (F : α → β) (w : β → ℝ) :
    0 ≤ cess μ₀ F w :=
  div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- `cessPullback` is always nonnegative. -/
theorem cessPullback_nonneg (μ₀ : Measure α) (F : α → β) (w : β → ℝ) :
    0 ≤ cessPullback μ₀ F w :=
  div_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Cauchy–Schwarz / variance second-moment inequality for probability measures**:
for any probability measure $\mu$ and any function $f : \alpha \to \mathbb{R}$ with
$f^2 \in L^1(\mu)$, $\bigl(\int f\,\mathrm{d}\mu\bigr)^2 \le \int f^2\,\mathrm{d}\mu$. -/
theorem sq_integral_le_integral_sq {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  by_cases hf : Integrable f μ
  · set m := ∫ x, f x ∂μ
    have h_var_nonneg : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_expand : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - (2 * m * f x - m ^ 2) := by
      ext x; ring
    have h_lin_int : Integrable (fun x ↦ 2 * m * f x - m ^ 2) μ :=
      (hf.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    rw [h_expand, integral_sub hf2 h_lin_int,
      integral_sub (hf.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h_var_nonneg
    dsimp [m] at h_var_nonneg
    linarith
  · rw [integral_undef hf, zero_pow two_ne_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Upper bound $\mathrm{CESS} \le 1$ in pullback form**:
for any probability measure $\mu_0$, transport map $F$, and weight function $w$,
$\mathrm{cessPullback}(\mu_0, F, w) \le 1$. -/
theorem cessPullback_le_one (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (F : α → β) (w : β → ℝ) :
    cessPullback μ₀ F w ≤ 1 := by
  rw [cessPullback_def]
  by_cases hw2 : Integrable (fun x ↦ w (F x) ^ 2) μ₀
  · exact div_le_one_of_le₀ (sq_integral_le_integral_sq hw2)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  · rw [integral_undef hw2, div_zero]
    exact zero_le_one

/-- **Upper bound $\mathrm{CESS} \le 1$**:
when $\mu_0$ is a probability measure and $F$ is $\mu_0$-a.e. measurable,
$\mathrm{cess}(\mu_0, F, w) \le 1$. -/
theorem cess_le_one [MeasurableSpace β] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {F : α → β} (hF : AEMeasurable F μ₀) (w : β → ℝ) :
    cess μ₀ F w ≤ 1 := by
  have : IsProbabilityMeasure (μ₀.map F) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hF MeasurableSet.univ]; simp⟩
  exact cessPullback_le_one (μ₀.map F) id w

/-- The **discrete Effective Sample Size (ESS)**
$\mathrm{ESS}(\alpha) = \frac{\bigl(\sum_{i=1}^N \alpha_i\bigr)^2}{N \sum_{i=1}^N \alpha_i^2}$
of an $N$-particle weight vector $\alpha : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def discreteESS {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i) ^ 2 / ((N : ℝ) * ∑ i : Fin N, w i ^ 2)

/-- Definitional unfolding of `discreteESS`. -/
theorem discreteESS_def {N : ℕ} (w : Fin N → ℝ) :
    discreteESS w = (∑ i : Fin N, w i) ^ 2 / ((N : ℝ) * ∑ i : Fin N, w i ^ 2) := by
  rfl

/-- `discreteESS` is always nonnegative. -/
theorem discreteESS_nonneg {N : ℕ} (w : Fin N → ℝ) :
    0 ≤ discreteESS w :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg N)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Finite Cauchy–Schwarz inequality for discrete ESS**:
for any $N \in \mathbb{N}$ and weight vector $w : \mathrm{Fin}\,N \to \mathbb{R}$,
$\bigl(\sum_{i=1}^N w_i\bigr)^2 \le N \sum_{i=1}^N w_i^2$. -/
theorem sq_sum_le_card_mul_sum_sq {N : ℕ} (w : Fin N → ℝ) :
    (∑ i : Fin N, w i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, w i ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    set S := ∑ i : Fin N, w i
    set m := S / (N : ℝ)
    have h_nonneg : 0 ≤ (N : ℝ) * ∑ i : Fin N, (w i - m) ^ 2 :=
      mul_nonneg hN_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h_ident :
        (N : ℝ) * ∑ i : Fin N, (w i - m) ^ 2 =
          (N : ℝ) * (∑ i : Fin N, w i ^ 2) - S ^ 2 := by
      have h_sum :
          ∑ i : Fin N, (w i - m) ^ 2 =
            (∑ i : Fin N, w i ^ 2) - 2 * m * S + (N : ℝ) * m ^ 2 := by
        have h1 : ∀ i : Fin N, (w i - m) ^ 2 = w i ^ 2 - 2 * m * w i + m ^ 2 :=
          fun _ ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      rw [h_sum]
      dsimp [m]
      have := hN_pos.ne'
      field_simp
      ring
    linarith

/-- **Upper bound $\mathrm{ESS} \le 1$**:
for any $N \in \mathbb{N}$ and weight vector $w : \mathrm{Fin}\,N \to \mathbb{R}$,
$\mathrm{discreteESS}(w) \le 1$. -/
theorem discreteESS_le_one {N : ℕ} (w : Fin N → ℝ) :
    discreteESS w ≤ 1 :=
  div_le_one_of_le₀ (sq_sum_le_card_mul_sum_sq w)
    (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- For a non-empty particle system ($N > 0$) with uniform nonzero weights $w_i = c \ne 0$,
$\mathrm{discreteESS}(w) = 1$. -/
theorem discreteESS_const {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : c ≠ 0) :
    discreteESS (fun _ : Fin N ↦ c) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discreteESS_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Scale invariance of discrete ESS**: multiplying all weights by a nonzero constant $c \ne 0$
leaves `discreteESS` invariant. -/
theorem discreteESS_const_mul {N : ℕ} {c : ℝ} (hc : c ≠ 0) (w : Fin N → ℝ) :
    discreteESS (fun i ↦ c * w i) = discreteESS w := by
  rw [discreteESS_def, discreteESS_def]
  have h1 : ∑ i : Fin N, c * w i = c * ∑ i : Fin N, w i :=
    (Finset.mul_sum Finset.univ w c).symm
  have h2 : ∑ i : Fin N, (c * w i) ^ 2 = c ^ 2 * ∑ i : Fin N, w i ^ 2 := by
    simp_rw [mul_pow]
    exact (Finset.mul_sum Finset.univ (fun i ↦ w i ^ 2) (c ^ 2)).symm
  rw [h1, h2, mul_pow, mul_left_comm (N : ℝ) (c ^ 2),
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Reduction of empirical CESS under uniform base weights to discrete ESS**:
when $\mu_0 = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ has uniform weights and $y_i = F(x_i)$,
the empirical CESS ratio $\frac{(\frac{1}{N} \sum_{i=1}^N w(F(x_i)))^2}
{\frac{1}{N} \sum_{i=1}^N w(F(x_i))^2}$ equals $\mathrm{discreteESS}(i \mapsto w(F(x_i)))$. -/
theorem empiricalCESS_eq_discreteESS {N : ℕ} (x : Fin N → α) (F : α → β) (w : β → ℝ) :
    ((∑ i : Fin N, w (F (x i))) / (N : ℝ)) ^ 2 /
        ((∑ i : Fin N, w (F (x i)) ^ 2) / (N : ℝ)) =
      discreteESS (fun i ↦ w (F (x i))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [discreteESS_def]
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [discreteESS_def, div_pow]
    field_simp

/-- The **uniform $N$-particle empirical measure**
$\hat{\mu}_N = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ supported at particles
$x : \mathrm{Fin}\,N \to X$. -/
noncomputable def uniformEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    {N : ℕ} (x : Fin N → X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i)

/-- Definitional unfolding of `uniformEmpiricalMeasure`. -/
theorem uniformEmpiricalMeasure_def {X : Type*} [MeasurableSpace X]
    {N : ℕ} (x : Fin N → X) :
    uniformEmpiricalMeasure x = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x i) := by
  rfl

/-- For $N > 0$, `uniformEmpiricalMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_uniformEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    {N : ℕ} (hN : 0 < N) (x : Fin N → X) :
    IsProbabilityMeasure (uniformEmpiricalMeasure x) := by
  refine ⟨?_⟩
  rw [uniformEmpiricalMeasure_def, smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin N, Measure.dirac (x i)) Set.univ = (N : ℝ≥0∞) := by
    have hgen : ∀ (s : Finset (Fin N)), (∑ i ∈ s, Measure.dirac (x i)) Set.univ = s.card := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
        ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
    simp [hgen Finset.univ]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

private lemma integral_finset_sum_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} (s : Finset (Fin N)) (x : Fin N → X) (f : X → ℝ) :
    ∫ z, f z ∂(∑ i ∈ s, Measure.dirac (x i)) = ∑ i ∈ s, f (x i) := by
  refine Finset.induction_on s (by simp [integral_zero_measure]) fun a s ha ih ↦ ?_
  have hint_s : Integrable f (∑ i ∈ s, Measure.dirac (x i)) := by
    refine Finset.induction_on s (by simp) fun b t hb iht ↦ ?_
    rw [Finset.sum_insert hb]
    exact (integrable_dirac (by simp)).add_measure iht
  rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac (by simp)) hint_s,
    integral_dirac, ih, Finset.sum_insert ha]

/-- Integrating any real-valued function against `uniformEmpiricalMeasure x` equals the sample
average $\frac{1}{N} \sum_{i=1}^N f(x_i)$. -/
theorem integral_uniformEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} (x : Fin N → X) (f : X → ℝ) :
    ∫ z, f z ∂(uniformEmpiricalMeasure x) = (∑ i : Fin N, f (x i)) / (N : ℝ) := by
  rw [uniformEmpiricalMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ x f]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- **Measure-theoretic reduction of CESS to discrete ESS**:
for the uniform empirical base measure $\mu_0 = \frac{1}{N} \sum_{i=1}^N \delta_{x_i}$ and
measurable $F, w$, $\mathrm{CESS}(\mu_0, F, w) = \mathrm{ESS}(i \mapsto w(F(x_i)))$. -/
theorem cess_uniformEmpiricalMeasure_eq_discreteESS {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace β] {N : ℕ} (x : Fin N → X) {F : X → β}
    {w : β → ℝ} (hF : Measurable F) (hw : Measurable w) :
    cess (uniformEmpiricalMeasure x) F w = discreteESS (fun i ↦ w (F (x i))) := by
  rw [cess_eq_cessPullback _ hF hw, cessPullback_def,
    integral_uniformEmpiricalMeasure x (fun z ↦ w (F z)),
    integral_uniformEmpiricalMeasure x (fun z ↦ w (F z) ^ 2)]
  exact empiricalCESS_eq_discreteESS x F w

/-- **Upper bound $\mathrm{CESS} \le 1$ on the uniform empirical measure**:
for measurable $F, w$, $\mathrm{CESS}(\hat{\mu}_N, F, w) \le 1$. -/
theorem cess_uniformEmpiricalMeasure_le_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace β] {N : ℕ} (x : Fin N → X) {F : X → β}
    {w : β → ℝ} (hF : Measurable F) (hw : Measurable w) :
    cess (uniformEmpiricalMeasure x) F w ≤ 1 := by
  rw [cess_uniformEmpiricalMeasure_eq_discreteESS x hF hw]
  exact discreteESS_le_one _

/-! ### Section III.D: Hyperparameter Choice $\lambda_0, \lambda_1$, Rényi–Jeffreys Divergence,
and Continuous Non-Vacuity Witness -/

/-- The **reverse-KL weighting hyperparameter**
$\lambda_0(\theta, \mathrm{Var}(\mu_0)) = \theta\,\mathrm{Var}(\mu_0)$. -/
def jeffreysLambda0 (θ var0 : ℝ) : ℝ :=
  θ * var0

/-- Definitional unfolding of `jeffreysLambda0`. -/
theorem jeffreysLambda0_apply (θ var0 : ℝ) :
    jeffreysLambda0 θ var0 = θ * var0 := by
  rfl

/-- The **forward-KL weighting hyperparameter**
$\lambda_1(\theta, \mathrm{Var}(\mu_1)) = (1 - \theta)\,\mathrm{Var}(\mu_1)$. -/
def jeffreysLambda1 (θ var1 : ℝ) : ℝ :=
  (1 - θ) * var1

/-- Definitional unfolding of `jeffreysLambda1`. -/
theorem jeffreysLambda1_apply (θ var1 : ℝ) :
    jeffreysLambda1 θ var1 = (1 - θ) * var1 := by
  rfl

/-- Strict positivity of `jeffreysLambda0` for $\theta \in (0, 1)$ and $\mathrm{Var}(\mu_0) > 0$. -/
theorem jeffreysLambda0_pos {θ var0 : ℝ} (hθ : 0 < θ) (hvar0 : 0 < var0) :
    0 < jeffreysLambda0 θ var0 :=
  mul_pos hθ hvar0

/-- Strict positivity of `jeffreysLambda1` for $\theta \in (0, 1)$ and $\mathrm{Var}(\mu_1) > 0$. -/
theorem jeffreysLambda1_pos {θ var1 : ℝ} (hθ : θ < 1) (hvar1 : 0 < var1) :
    0 < jeffreysLambda1 θ var1 :=
  mul_pos (sub_pos.mpr hθ) hvar1

/-- At the boundary $\theta = 0$, $\lambda_0 = 0$ (pure forward KL). -/
@[simp, grind =]
theorem jeffreysLambda0_zero (var0 : ℝ) :
    jeffreysLambda0 0 var0 = 0 := by
  simp [jeffreysLambda0_apply]

/-- At the boundary $\theta = 1$, $\lambda_1 = 0$ (pure reverse KL). -/
@[simp, grind =]
theorem jeffreysLambda1_one (var1 : ℝ) :
    jeffreysLambda1 1 var1 = 0 := by
  simp [jeffreysLambda1_apply]

/-- The **total variance** (trace of the covariance matrix)
$\mathrm{Var}(\mu) = \sum_{i=1}^d \mathrm{Var}_\mu(X_i)$ of a distribution $\mu$ on $\mathbb{R}^d$.
-/
noncomputable def totalVariance {d : ℕ} (μ : Measure (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin d, variance (fun x : Fin d → ℝ ↦ x i) μ

/-- Definitional unfolding of `totalVariance`. -/
theorem totalVariance_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    totalVariance μ = ∑ i : Fin d, variance (fun x : Fin d → ℝ ↦ x i) μ := by
  rfl

/-- `totalVariance` is always nonnegative. -/
theorem totalVariance_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    0 ≤ totalVariance μ :=
  Finset.sum_nonneg fun i _ ↦ variance_nonneg (fun x : Fin d → ℝ ↦ x i) μ

/-- Measure-level **reverse-KL hyperparameter** $\lambda_0 = \theta\,\mathrm{Var}(\mu_0)$. -/
noncomputable def jeffreysLambda0OfMeasure {d : ℕ} (θ : ℝ) (μ₀ : Measure (Fin d → ℝ)) : ℝ :=
  jeffreysLambda0 θ (totalVariance μ₀)

/-- Definitional unfolding of `jeffreysLambda0OfMeasure`. -/
theorem jeffreysLambda0OfMeasure_def {d : ℕ} (θ : ℝ) (μ₀ : Measure (Fin d → ℝ)) :
    jeffreysLambda0OfMeasure θ μ₀ = θ * totalVariance μ₀ := by rfl

/-- Nonnegativity of `jeffreysLambda0OfMeasure` for $\theta \ge 0$. -/
theorem jeffreysLambda0OfMeasure_nonneg {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (μ₀ : Measure (Fin d → ℝ)) :
    0 ≤ jeffreysLambda0OfMeasure θ μ₀ := mul_nonneg hθ (totalVariance_nonneg μ₀)

/-- Positivity of `jeffreysLambda0OfMeasure` for $\theta > 0$ and $\mathrm{Var}(\mu_0) > 0$. -/
theorem jeffreysLambda0OfMeasure_pos {d : ℕ} {θ : ℝ} {μ₀ : Measure (Fin d → ℝ)}
    (hθ : 0 < θ) (hvar : 0 < totalVariance μ₀) : 0 < jeffreysLambda0OfMeasure θ μ₀ :=
  jeffreysLambda0_pos hθ hvar

/-- Measure-level **forward-KL hyperparameter** $\lambda_1 = (1 - \theta)\,\mathrm{Var}(\mu_1)$. -/
noncomputable def jeffreysLambda1OfMeasure {d : ℕ} (θ : ℝ) (μ₁ : Measure (Fin d → ℝ)) : ℝ :=
  jeffreysLambda1 θ (totalVariance μ₁)

/-- Definitional unfolding of `jeffreysLambda1OfMeasure`. -/
theorem jeffreysLambda1OfMeasure_def {d : ℕ} (θ : ℝ) (μ₁ : Measure (Fin d → ℝ)) :
    jeffreysLambda1OfMeasure θ μ₁ = (1 - θ) * totalVariance μ₁ := by rfl

/-- Nonnegativity of `jeffreysLambda1OfMeasure` for $\theta \le 1$. -/
theorem jeffreysLambda1OfMeasure_nonneg {d : ℕ} {θ : ℝ} (hθ : θ ≤ 1) (μ₁ : Measure (Fin d → ℝ)) :
    0 ≤ jeffreysLambda1OfMeasure θ μ₁ :=
  mul_nonneg (sub_nonneg.mpr hθ) (totalVariance_nonneg μ₁)

/-- Positivity of `jeffreysLambda1OfMeasure` for $\theta < 1$ and $\mathrm{Var}(\mu_1) > 0$. -/
theorem jeffreysLambda1OfMeasure_pos {d : ℕ} {θ : ℝ} {μ₁ : Measure (Fin d → ℝ)}
    (hθ : θ < 1) (hvar : 0 < totalVariance μ₁) : 0 < jeffreysLambda1OfMeasure θ μ₁ :=
  jeffreysLambda1_pos hθ hvar

/-- 1D **reverse-KL hyperparameter** $\lambda_0 = \theta\,\mathrm{Var}_{\mu_0}(\mathrm{id})$. -/
noncomputable def jeffreysLambda0Real (θ : ℝ) (μ₀ : Measure ℝ) : ℝ :=
  θ * variance id μ₀

/-- Definitional unfolding of `jeffreysLambda0Real`. -/
theorem jeffreysLambda0Real_def (θ : ℝ) (μ₀ : Measure ℝ) :
    jeffreysLambda0Real θ μ₀ = θ * variance id μ₀ := by rfl

/-- Nonnegativity of `jeffreysLambda0Real` for $\theta \ge 0$. -/
theorem jeffreysLambda0Real_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (μ₀ : Measure ℝ) :
    0 ≤ jeffreysLambda0Real θ μ₀ := mul_nonneg hθ (variance_nonneg id μ₀)

/-- Strict positivity of `jeffreysLambda0Real` for $\theta > 0$ and $\mathrm{Var}(\mu_0) > 0$. -/
theorem jeffreysLambda0Real_pos {θ : ℝ} {μ₀ : Measure ℝ}
    (hθ : 0 < θ) (hvar : 0 < variance id μ₀) : 0 < jeffreysLambda0Real θ μ₀ :=
  mul_pos hθ hvar

/-- 1D **forward-KL weight** $\lambda_1 = (1 - \theta)\,\mathrm{Var}_{\mu_1}(\mathrm{id})$. -/
noncomputable def jeffreysLambda1Real (θ : ℝ) (μ₁ : Measure ℝ) : ℝ :=
  (1 - θ) * variance id μ₁

/-- Definitional unfolding of `jeffreysLambda1Real`. -/
theorem jeffreysLambda1Real_def (θ : ℝ) (μ₁ : Measure ℝ) :
    jeffreysLambda1Real θ μ₁ = (1 - θ) * variance id μ₁ := by rfl

/-- Nonnegativity of `jeffreysLambda1Real` for $\theta \le 1$. -/
theorem jeffreysLambda1Real_nonneg {θ : ℝ} (hθ : θ ≤ 1) (μ₁ : Measure ℝ) :
    0 ≤ jeffreysLambda1Real θ μ₁ := mul_nonneg (sub_nonneg.mpr hθ) (variance_nonneg id μ₁)

/-- Strict positivity of `jeffreysLambda1Real` for $\theta < 1$ and $\mathrm{Var}(\mu_1) > 0$. -/
theorem jeffreysLambda1Real_pos {θ : ℝ} {μ₁ : Measure ℝ}
    (hθ : θ < 1) (hvar : 0 < variance id μ₁) : 0 < jeffreysLambda1Real θ μ₁ :=
  mul_pos (sub_pos.mpr hθ) hvar

/-- The **weighted Rényi–Jeffreys divergence**
$\lambda_0 D_\alpha(P \Vert Q) +
  \lambda_1 D_\alpha(Q \Vert P)$ of order $\alpha \in [0, \infty]$. -/
noncomputable def weightedRenyiJeffreysDiv {X : Type*} [MeasurableSpace X]
    (α : ℝ≥0∞) (lam₀ lam₁ : ℝ≥0) (P Q : Measure X) : ℝ≥0∞ :=
  lam₀ * renyiDiv α P Q + lam₁ * renyiDiv α Q P

/-- Definitional unfolding of `weightedRenyiJeffreysDiv`. -/
theorem weightedRenyiJeffreysDiv_def {X : Type*} [MeasurableSpace X]
    (α : ℝ≥0∞) (lam₀ lam₁ : ℝ≥0) (P Q : Measure X) :
    weightedRenyiJeffreysDiv α lam₀ lam₁ P Q =
      lam₀ * renyiDiv α P Q + lam₁ * renyiDiv α Q P := by
  rfl

/-- At Rényi order $\alpha = 1$, `weightedRenyiJeffreysDiv` recovers `weightedJeffreysDiv`. -/
@[simp, grind =]
theorem weightedRenyiJeffreysDiv_one {X : Type*} [MeasurableSpace X]
    (lam₀ lam₁ : ℝ≥0) (P Q : Measure X) :
    weightedRenyiJeffreysDiv 1 lam₀ lam₁ P Q = weightedJeffreysDiv lam₀ lam₁ P Q := by
  simp [weightedRenyiJeffreysDiv_def, weightedJeffreysDiv_def, renyiDiv_one]

/-- For probability measures $P, Q$, order $\alpha \ne 0$, and weights $\lambda_0, \lambda_1$ not
both zero, `weightedRenyiJeffreysDiv α lam₀ lam₁ P Q = 0` if and only if $P = Q$. -/
theorem weightedRenyiJeffreysDiv_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {α : ℝ≥0∞} (hα : α ≠ 0) {lam₀ lam₁ : ℝ≥0} (hlam : 0 < lam₀ ∨ 0 < lam₁)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    weightedRenyiJeffreysDiv α lam₀ lam₁ P Q = 0 ↔ P = Q := by
  rw [weightedRenyiJeffreysDiv_def, add_eq_zero, mul_eq_zero, mul_eq_zero,
    ENNReal.coe_eq_zero, ENNReal.coe_eq_zero, renyiDiv_eq_zero_iff hα, renyiDiv_eq_zero_iff hα]
  rcases hlam with h₀ | h₁
  · exact ⟨fun h ↦ h.1.resolve_left h₀.ne', fun h ↦ ⟨Or.inr h, Or.inr h.symm⟩⟩
  · exact ⟨fun h ↦ (h.2.resolve_left h₁.ne').symm, fun h ↦ ⟨Or.inr h, Or.inr h.symm⟩⟩

/-- **Continuous Gaussian joint non-vacuity witness for single-step distillation and
concentration**: on $\mathbb{R}$, there exist continuous probability measures
$\pi_0, \pi_1, \mu_1, P_*$ (with $\mu_1 \ne \pi_1$ and $0 < D_{\mathrm{KL}}(\mu_1 \Vert \pi_1) <
\infty$), a transport map $F : \mathbb{R} \to \mathbb{R}$, variance-based weights
$\lambda_0 = \theta\,\mathrm{Var}(\pi_0) > 0$ and $\lambda_1 = (1 - \theta)\,\mathrm{Var}(\mu_1) >
0$, and parameters $\epsilon, \delta > 0$ jointly instantiating
`existsUnique_jeffreysDistillDiv_minimizer` and `pushforward_measureReal_instabilitySet_le`. -/
theorem exists_singleStep_distillation_and_concentration_witness :
    ∃ (π₀ π₁ μ₁ PStar : Measure ℝ) (F : ℝ → ℝ)
      (_ : IsProbabilityMeasure π₀) (_ : IsProbabilityMeasure π₁)
      (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure PStar)
      (θ ε δ : ℝ) (lam₀ lam₁ : ℝ≥0),
      0 < θ ∧ θ < 1 ∧ 0 < ε ∧ 0 < δ ∧
      0 < lam₀ ∧ 0 < lam₁ ∧
      (lam₀ : ℝ) = jeffreysLambda0Real θ π₀ ∧
      (lam₁ : ℝ) = jeffreysLambda1Real θ μ₁ ∧
      μ₁ ≠ π₁ ∧ 0 < klDiv μ₁ π₁ ∧ klDiv μ₁ π₁ < ∞ ∧
      (∀ (P : Measure ℝ) [IsProbabilityMeasure P],
        jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P) ∧
      klDiv PStar π₁ < klDiv μ₁ π₁ ∧
      (π₀.map F).real (instabilitySet (π₀.map F) π₁ δ) ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) ∧
      π₁.real (instabilitySet (π₀.map F) π₁ δ) ≤
        2 * ε / (δ * (1 - Real.exp (-δ))) := by
  let π₀ : Measure ℝ := gaussianReal 0 1
  let π₁ : Measure ℝ := gaussianReal 0 1
  let μ₁ : Measure ℝ := gaussianReal 1 1
  let F : ℝ → ℝ := fun x ↦ x + 1
  let θ : ℝ := 1 / 2
  let ε : ℝ := 1 / 2
  let δ : ℝ := 1
  let lam₀ : ℝ≥0 := 2⁻¹
  let lam₁ : ℝ≥0 := 2⁻¹
  have hπ₀_prob : IsProbabilityMeasure π₀ := inferInstance
  have hπ₁_prob : IsProbabilityMeasure π₁ := inferInstance
  have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstance
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; norm_num
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; norm_num
  have hlam₀_eq : (lam₀ : ℝ) = jeffreysLambda0Real θ π₀ := by
    rw [jeffreysLambda0Real_def]
    change ((2⁻¹ : ℝ≥0) : ℝ) = (1 / 2 : ℝ) * variance id (gaussianReal 0 1)
    rw [ProbabilityTheory.variance_id_gaussianReal]; norm_num
  have hlam₁_eq : (lam₁ : ℝ) = jeffreysLambda1Real θ μ₁ := by
    rw [jeffreysLambda1Real_def]
    change ((2⁻¹ : ℝ≥0) : ℝ) = (1 - (1 / 2 : ℝ)) * variance id (gaussianReal 1 1)
    rw [ProbabilityTheory.variance_id_gaussianReal]; norm_num
  have hmap_eq : π₀.map F = μ₁ := by
    simpa [π₀, μ₁, F] using
      ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1
  have hkl_μ₁_π₁ : klDiv μ₁ π₁ = ENNReal.ofReal ε := by
    change klDiv (gaussianReal 1 1) (gaussianReal 0 1) = ENNReal.ofReal (1 / 2)
    rw [InformationTheory.klDiv_gaussianReal_same_var 1 0 one_ne_zero]; norm_num
  have hkl_π₁_μ₁ : klDiv π₁ μ₁ = ENNReal.ofReal ε := by
    change klDiv (gaussianReal 0 1) (gaussianReal 1 1) = ENNReal.ofReal (1 / 2)
    rw [InformationTheory.klDiv_gaussianReal_same_var 0 1 one_ne_zero]; norm_num
  have hkl_pos : 0 < klDiv μ₁ π₁ := by
    rw [hkl_μ₁_π₁, ENNReal.ofReal_pos]; norm_num [ε]
  have hkl_lt_top : klDiv μ₁ π₁ < ∞ := by
    rw [hkl_μ₁_π₁]; exact ENNReal.ofReal_lt_top
  have hμ₁_ne : μ₁ ≠ π₁ := fun hEq ↦
    lt_irrefl (0 : ℝ≥0∞) (by rwa [hEq, klDiv_self] at hkl_pos)
  obtain ⟨PStar, _, hPStar_prob, _, _, _, hopt, _, _, hkl_lt⟩ :=
    existsUnique_jeffreysDistillDiv_minimizer (lam₁ := lam₁) hkl_lt_top.ne hlam₀_pos
  have hconc := pushforward_measureReal_instabilitySet_le (π₀ := π₀) (π₁ := π₁) F
    (ε := ε) (δ := δ) (by norm_num [ε]) (by norm_num [δ])
    (by rw [hmap_eq, hkl_μ₁_π₁]) (by rw [hmap_eq, hkl_π₁_μ₁])
  exact ⟨π₀, π₁, μ₁, PStar, F, hπ₀_prob, hπ₁_prob, hμ₁_prob, hPStar_prob,
    θ, ε, δ, lam₀, lam₁, by norm_num [θ], by norm_num [θ], by norm_num [ε], by norm_num [δ],
    hlam₀_pos, hlam₁_pos, hlam₀_eq, hlam₁_eq, hμ₁_ne, hkl_pos, hkl_lt_top,
    hopt, hkl_lt hlam₁_pos hμ₁_ne, hconc.1, hconc.2⟩

end Papers.arxiv_2604_05303
