module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Liardi, Fernando E. Rosas, Daniele
   Marinazzo, Thomas F. Varley, Michael Gastpar, Pedro A. M. Mediano, "Statistical Dark Matter:
   Synergy is everywhere but is hard to capture", arXiv:2610.03764 (v1),
   https://arxiv.org/abs/2610.03764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2610_03764.MultivariateInfo
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Dirichlet.Aggregation
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import PaperLib.Analysis.SpecialFunctions.Polygamma
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Expected O-Information of Discrete Binary Systems under a Symmetric Dirichlet Prior

This module formalizes the discrete ensemble analysis of Liardi et al. (`arXiv:2610.03764v1`,
Section "Results: Synergy is prevalent in large systems" and Methods `\label{app:dirichlet}`):

1. **Gamma and Beta logarithmic expectations**: $\mathbb{E}_{X \sim \mathrm{Gamma}(a, r)}[\log X]
   = \psi(a) - \log r$ and $\mathbb{E}_{U \sim \mathrm{Beta}(a, b)}[-U \log U] =
   \frac{a}{a + b}(\psi(a + b + 1) - \psi(a + 1))$.
2. **Expected Dirichlet entropy** (Nemenman–Shafee–Bialek, Methods Eq. 14):
   $\mathbb{E}_{p \sim \mathrm{Dir}(K, \alpha)}[H(p)] = \psi(K\alpha + 1) - \psi(\alpha + 1)$.
3. **Dirichlet marginal aggregation on binary states** (Methods Eqs. 11–12): pushing
   $\mathrm{Dir}(2^n, \alpha)$ forward to the $j$-th univariate marginal yields
   $\mathrm{Dir}(2, 2^{n-1}\alpha)$, and pushing forward to the leave-one-out marginal
   $\mathbf{X}_{-j}$ yields $\mathrm{Dir}(2^{n-1}, 2\alpha)$.
4. **Closed-form expected O-information** (Eq. 3 / Methods Eq. 16):
   $$\mathbb{E}_{p \sim \mathrm{Dir}(2^n, \alpha)}[\Omega(p)] =
   (n - 2)[\psi(2^n\alpha + 1) - \psi(\alpha + 1)] +
   n[\psi(2\alpha + 1) - \psi(2^{n-1}\alpha + 1)].$$
5. **Large-$n$ linear expansion, negative slope, and asymptotic divergence** (Eqs. 4–5 and
   Methods Eqs. 17–19): $\mathbb{E}[\Omega] = a(\alpha) n + b(\alpha) + \mathcal{O}(n 2^{-n})$
   with explicit remainder bound $\frac{6}{\alpha} n 2^{-n}$ (note that the source paper states
   $\mathcal{O}(2^{-n})$, whereas the true leading error from
   $(n - 2)\psi(2^n\alpha + 1) - n\psi(2^{n-1}\alpha + 1)$ is $\Theta(n 2^{-n})$), negative
   slope $a(\alpha) = \psi(2\alpha + 1) - \psi(\alpha + 1) - \log 2 < 0$ for every $\alpha > 0$,
   and $\lim_{n \to \infty} \mathbb{E}[\Omega] = -\infty$.

## Main declarations

- `Papers.arxiv_2610_03764.integral_log_gammaMeasure`,
  `Papers.arxiv_2610_03764.integral_log_betaMeasure`,
  `Papers.arxiv_2610_03764.integral_negMulLog_betaMeasure`: Gamma and Beta log-moments.
- `Papers.arxiv_2610_03764.symmDirichletMeasure`,
  `Papers.arxiv_2610_03764.integral_simplexEntropy_dirichletMeasure`,
  `Papers.arxiv_2610_03764.integral_simplexEntropy_symmDirichletMeasure`: expected entropy on
  the simplex (Methods Eq. 14).
- `Papers.arxiv_2610_03764.map_binaryCoordSum_symmDirichlet`,
  `Papers.arxiv_2610_03764.map_binaryDeleteAtSum_symmDirichlet`: binary marginal aggregation
  laws (Methods Eqs. 11–12).
- `Papers.arxiv_2610_03764.expectedOInfoDirichlet`,
  `Papers.arxiv_2610_03764.integral_simplexOInfo_symmDirichletMeasure`: exact expected
  O-information formula (Eq. 3 / Methods Eq. 16).
- `Papers.arxiv_2610_03764.log_sub_half_lt_digamma_lt_log`,
  `Papers.arxiv_2610_03764.dirichletSlope`, `Papers.arxiv_2610_03764.dirichletIntercept`,
  `Papers.arxiv_2610_03764.dirichletSlope_neg`,
  `Papers.arxiv_2610_03764.expectedOInfoDirichlet_asymptotic_error`,
  `Papers.arxiv_2610_03764.tendsto_expectedOInfoDirichlet_atBot`: negative linear slope and
  divergence to $-\infty$ (Eqs. 4–5 / Methods Eqs. 17–19).

## Source correspondence

- `main.tex` (`arXiv:2610.03764v1`):
  - Eq. 3 / `\label{eq:dirichlet_mean}` / `\label{eq:dirichlet_mean_methods}` (Methods Eq. 16):
    `expectedOInfoDirichlet`, `integral_simplexOInfo_symmDirichletMeasure`.
  - Eq. 4 / `\label{eq:omega_slope}` (Methods Eq. 17) / `\label{eq:a_coef}` (Methods Eq. 19a):
    `dirichletSlope`, `dirichletIntercept`, `expectedOInfoDirichlet_asymptotic_error`,
    `dirichletSlope_neg`.
  - Eq. 5 / `\label{eq:asymptote_dir}`: `tendsto_expectedOInfoDirichlet_atBot`.
  - `\label{eq:H_dirichlet}` (Methods Eq. 14): `integral_simplexEntropy_symmDirichletMeasure`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti TauCeti.Probability

namespace Papers.arxiv_2610_03764

section GammaAndBetaLogMoments

/-- Integrability of `Real.log` under `gammaMeasure a r` for positive shape `a` and rate `r`. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) := by
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) :=
    (integrable_pow_gammaMeasure ha hr 1).congr (Eventually.of_forall fun _ ↦ pow_one _)
  have h1 : Integrable (fun x : ℝ ↦ (2 / a) * x ^ (-(a / 2)) + x) (gammaMeasure a r) := by
    have hpow : Integrable (fun x : ℝ ↦ x ^ (-(a / 2))) (gammaMeasure a r) :=
      (integrable_rpow_gammaMeasure_iff ha hr (-(a / 2))).2 (by linarith)
    exact (hpow.const_mul (2 / a)).add hid
  refine h1.mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_pos_gammaMeasure a r] with x hx
  rw [Real.norm_eq_abs]
  by_cases hx1 : x ≤ 1
  · have hneg : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [abs_of_nonpos hneg]
    have hlog_pow : -(a / 2) * Real.log x = Real.log (x ^ (-(a / 2))) := by
      rw [Real.log_rpow hx]
    have hle : Real.log (x ^ (-(a / 2))) ≤ x ^ (-(a / 2)) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
    have hmul : -Real.log x ≤ (2 / a) * x ^ (-(a / 2)) := by
      have ha_ne : a ≠ 0 := ha.ne'
      have h1' : -(a / 2) * Real.log x ≤ x ^ (-(a / 2)) := hlog_pow ▸ hle
      calc -Real.log x = (2 / a) * (-(a / 2) * Real.log x) := by field_simp
        _ ≤ (2 / a) * x ^ (-(a / 2)) :=
            mul_le_mul_of_nonneg_left h1' (div_nonneg zero_le_two ha.le)
    linarith [hx.le]
  · push Not at hx1
    rw [abs_of_pos (Real.log_pos hx1)]
    have hle : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have hnonneg : 0 ≤ (2 / a) * x ^ (-(a / 2)) :=
      mul_nonneg (div_nonneg zero_le_two ha.le) (Real.rpow_nonneg hx.le _)
    linarith

/-- Standard Gamma logarithmic integral:
$\int_{0}^{\infty} t^{a - 1} \log t \, e^{-t} \, dt = \Gamma(a) \psi(a)$ for $a > 0$. -/
theorem setIntegral_rpow_mul_log_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t)) =
      Real.Gamma a * Real.digamma a := by
  have h1 : HasDerivAt (Real.log ∘ Real.Gamma)
      ((∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t))) / Real.Gamma a) a :=
    (Real.hasDerivAt_Gamma_of_pos ha).log (Real.Gamma_pos_of_pos ha).ne'
  have h2 : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma a) a :=
    Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have heq := h1.unique h2
  exact ((div_eq_iff (Real.Gamma_pos_of_pos ha).ne').1 heq).trans (mul_comm _ _)

/-- Expected logarithm of a Gamma random variable:
$\mathbb{E}_{X \sim \mathrm{Gamma}(a, r)}[\log X] = \psi(a) - \log r$ for $a, r > 0$. -/
theorem integral_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, Real.log x ∂gammaMeasure a r = Real.digamma a - Real.log r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hGamma_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hscale : (gammaMeasure a r).map (r * ·) = gammaMeasure a 1 := by
    simpa [div_self hr_ne] using gammaMeasure_map_const_mul (a := a) (r := r) hr
  have hint1 : ∫ x, Real.log (r * x) ∂gammaMeasure a r = Real.digamma a := by
    have hmap : ∫ y, Real.log y ∂((gammaMeasure a r).map (r * ·)) =
        ∫ x, Real.log (r * x) ∂gammaMeasure a r :=
      integral_map (measurable_const_mul r).aemeasurable Real.measurable_log.aestronglyMeasurable
    rw [← hmap, hscale, integral_gammaMeasure_eq_integral_Ioi ha one_pos]
    simp only [smul_eq_mul]
    have hfn : (fun x : ℝ ↦ (1 : ℝ) ^ a / Real.Gamma a * x ^ (a - 1) *
          Real.exp (-(1 * x)) * Real.log x) =
        fun x ↦ (Real.Gamma a)⁻¹ * (x ^ (a - 1) * (Real.log x * Real.exp (-x))) := by
      funext x
      rw [Real.one_rpow, one_div, one_mul]
      ring
    rw [hfn, integral_const_mul, setIntegral_rpow_mul_log_mul_exp_Ioi ha,
      inv_mul_cancel_left₀ hGamma_pos.ne']
  have hae : (fun x : ℝ ↦ Real.log (r * x)) =ᵐ[gammaMeasure a r]
      fun x ↦ Real.log r + Real.log x := by
    filter_upwards [ae_pos_gammaMeasure a r] with x hx
    exact Real.log_mul hr_ne hx.ne'
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [integral_congr_ae hae, integral_add (integrable_const _) (integrable_log_gammaMeasure ha hr),
    integral_const, probReal_univ, one_smul] at hint1
  linarith

/-- Integrability of `Real.log` under `betaMeasure a b` for positive shapes `a, b`. -/
theorem integrable_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable Real.log (betaMeasure a b) := by
  have _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have _ : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  rw [← map_div_add_gammaMeasure ha hb one_pos,
    integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
  have hae : (Real.log ∘ fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) =ᵐ[
      (gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun z : ℝ × ℝ ↦ Real.log z.1 - Real.log (z.1 + z.2) := by
    have h1 : ∀ᵐ z : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < z.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_pos_gammaMeasure a 1)
    have h2 : ∀ᵐ z : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < z.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_pos_gammaMeasure b 1)
    filter_upwards [h1, h2] with z hz1 hz2
    exact Real.log_div hz1.ne' (add_pos hz1 hz2).ne'
  rw [integrable_congr hae]
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ Real.log z.1)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) :=
    (integrable_log_gammaMeasure ha one_pos).comp_fst (ν := gammaMeasure b 1)
  have hconv : ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
      gammaMeasure (a + b) 1 := by
    rw [← Measure.conv, gammaMeasure_conv_gammaMeasure ha hb one_pos]
  have hint_sum : Integrable (fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2))
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
    change Integrable (Real.log ∘ fun z : ℝ × ℝ ↦ z.1 + z.2)
      ((gammaMeasure a 1).prod (gammaMeasure b 1))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop), hconv]
    exact integrable_log_gammaMeasure (add_pos ha hb) one_pos
  exact hint_fst.sub hint_sum

/-- Expected logarithm of a Beta random variable:
$\mathbb{E}_{U \sim \mathrm{Beta}(a, b)}[\log U] = \psi(a) - \psi(a + b)$ for $a, b > 0$. -/
theorem integral_log_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u, Real.log u ∂betaMeasure a b = Real.digamma a - Real.digamma (a + b) := by
  have _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have _ : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  rw [← map_div_add_gammaMeasure ha hb one_pos,
    integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
  have hae : (fun z : ℝ × ℝ ↦ Real.log (z.1 / (z.1 + z.2))) =ᵐ[
      (gammaMeasure a 1).prod (gammaMeasure b 1)]
      fun z : ℝ × ℝ ↦ Real.log z.1 - Real.log (z.1 + z.2) := by
    have h1 : ∀ᵐ z : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < z.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_pos_gammaMeasure a 1)
    have h2 : ∀ᵐ z : ℝ × ℝ ∂(gammaMeasure a 1).prod (gammaMeasure b 1), 0 < z.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_pos_gammaMeasure b 1)
    filter_upwards [h1, h2] with z hz1 hz2
    exact Real.log_div hz1.ne' (add_pos hz1 hz2).ne'
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ Real.log z.1)
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) :=
    (integrable_log_gammaMeasure ha one_pos).comp_fst (ν := gammaMeasure b 1)
  have hconv : ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun z : ℝ × ℝ ↦ z.1 + z.2) =
      gammaMeasure (a + b) 1 := by
    rw [← Measure.conv, gammaMeasure_conv_gammaMeasure ha hb one_pos]
  have hint_sum : Integrable (fun z : ℝ × ℝ ↦ Real.log (z.1 + z.2))
      ((gammaMeasure a 1).prod (gammaMeasure b 1)) := by
    change Integrable (Real.log ∘ fun z : ℝ × ℝ ↦ z.1 + z.2)
      ((gammaMeasure a 1).prod (gammaMeasure b 1))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop), hconv]
    exact integrable_log_gammaMeasure (add_pos ha hb) one_pos
  have hfst_eq : ∫ z : ℝ × ℝ, Real.log z.1 ∂(gammaMeasure a 1).prod (gammaMeasure b 1) =
      ∫ u, Real.log u ∂gammaMeasure a 1 := by
    rw [integral_prod _ hint_fst]
    simp [integral_const, probReal_univ]
  have hsum_eq : ∫ z : ℝ × ℝ, Real.log (z.1 + z.2) ∂(gammaMeasure a 1).prod (gammaMeasure b 1) =
      ∫ s, Real.log s ∂gammaMeasure (a + b) 1 := by
    rw [← hconv, integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
  rw [integral_congr_ae hae, integral_sub hint_fst hint_sum, hfst_eq, hsum_eq,
    integral_log_gammaMeasure ha one_pos, integral_log_gammaMeasure (add_pos ha hb) one_pos]
  simp [Real.log_one]

/-- Expected `-u * log u` under `betaMeasure a b` for `a, b > 0`:
$\mathbb{E}_{U \sim \mathrm{Beta}(a, b)}[-U \log U] =
\frac{a}{a + b}(\psi(a + b + 1) - \psi(a + 1))$. -/
theorem integral_negMulLog_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u, Real.negMulLog u ∂betaMeasure a b =
      (a / (a + b)) * (Real.digamma (a + b + 1) - Real.digamma (a + 1)) := by
  have hab : 0 < a + b := add_pos ha hb
  have ha1 : 0 < a + 1 := by linarith
  have h1 := integral_log_betaMeasure ha1 hb
  rw [integral_betaMeasure_eq ha1 hb] at h1
  rw [integral_betaMeasure_eq ha hb]
  have hfn : (fun u : ℝ ↦ betaPDFReal a b u * Real.negMulLog u) =
      fun u : ℝ ↦ -(a / (a + b)) * (betaPDFReal (a + 1) b u * Real.log u) := by
    funext u
    rw [betaPDFReal_add_one_left ha.ne' hab.ne' u, Real.negMulLog]
    field_simp [ha.ne', hab.ne']
  simp only [smul_eq_mul] at h1 ⊢
  rw [hfn, integral_const_mul, h1, show a + 1 + b = a + b + 1 by ring]
  ring

end GammaAndBetaLogMoments

section DirichletEntropyAndAggregation

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Symmetric Dirichlet distribution $\mathrm{Dir}(|\iota|, \alpha)$ on `EuclideanSpace ℝ ι`. -/
def symmDirichletMeasure (ι : Type*) [Fintype ι] (α : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  dirichletMeasure fun _ : ι ↦ α

/-- Definitional unfolding of `symmDirichletMeasure`. -/
lemma symmDirichletMeasure_def (ι : Type*) [Fintype ι] (α : ℝ) :
    symmDirichletMeasure ι α = dirichletMeasure fun _ : ι ↦ α := rfl

/-- Shannon entropy functional $p \mapsto \sum_{i : \iota} -p_i \log p_i$ on the simplex in
`EuclideanSpace ℝ ι`. -/
def simplexEntropy {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, Real.negMulLog (x i)

/-- Definitional unfolding of `simplexEntropy`. -/
lemma simplexEntropy_def {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    simplexEntropy x = ∑ i : ι, Real.negMulLog (x i) := rfl

/-- Expected Shannon entropy of a general Dirichlet vector `dirichletMeasure a`
(Nemenman–Shafee–Bialek generalization, Methods Eq. 14). -/
theorem integral_simplexEntropy_dirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ x, simplexEntropy x ∂dirichletMeasure a =
      Real.digamma ((∑ i, a i) + 1) -
        ∑ i : ι, (a i / ∑ k, a k) * Real.digamma (a i + 1) := by
  classical
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  have hterm : ∀ i : ι,
      ∫ x : EuclideanSpace ℝ ι, Real.negMulLog (x i) ∂dirichletMeasure a =
        (a i / ∑ k, a k) * (Real.digamma ((∑ k, a k) + 1) - Real.digamma (a i + 1)) := by
    intro i
    by_cases hcard : Fintype.card ι = 1
    · rw [dirichletMeasure_eq_dirac_of_card_eq_one ha hcard, integral_dirac]
      have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hcard.le
      have huniv : Finset.univ = ({i} : Finset ι) :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ i, fun j _ ↦ Subsingleton.elim j i⟩
      simp [huniv, div_self (ha i).ne']
    · have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1
        (lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard))
      have hmap : ∫ u, Real.negMulLog u ∂((dirichletMeasure a).map (fun x ↦ x i)) =
          ∫ x : EuclideanSpace ℝ ι, Real.negMulLog (x i) ∂dirichletMeasure a :=
        integral_map (by fun_prop) Real.continuous_negMulLog.measurable.aestronglyMeasurable
      have hb_pos : 0 < ∑ j with j ≠ i, a j := by
        obtain ⟨j, hj⟩ := exists_ne i
        exact Finset.sum_pos (fun k _ ↦ ha k) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      have hsum_split : a i + ∑ j with j ≠ i, a j = ∑ k, a k := by
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]
        congr 1
        simp [Finset.filter_ne']
      rw [← hmap, map_eval_dirichletMeasure ha i, integral_negMulLog_betaMeasure (ha i) hb_pos,
        hsum_split]
  have hint_each : ∀ i : ι,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.negMulLog (x i)) (dirichletMeasure a) := by
    intro i
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_negMulLog.measurable.comp_aemeasurable
        (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_dirichletMeasure (a := a), ae_sum_eq_one_dirichletMeasure (a := a)] with
      x hxpos hxsum
    have hxi_le : x i ≤ 1 := by
      calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ ↦ (hxpos j).le) (Finset.mem_univ i)
        _ = 1 := hxsum
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hxpos i).le hxi_le),
      Real.negMulLog]
    have hlog_inv : -Real.log (x i) ≤ (x i)⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.2 (hxpos i))).trans (by linarith)
    rw [neg_mul_comm]
    exact (mul_le_mul_of_nonneg_left hlog_inv (hxpos i).le).trans (mul_inv_cancel₀ (hxpos i).ne').le
  rw [show simplexEntropy = fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, Real.negMulLog (x i) from rfl,
    integral_finset_sum_real _ fun i _ ↦ hint_each i]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hsum_ne : ∑ k, a k ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty).ne'
  rw [div_self hsum_ne, one_mul]

/-- **Expected Shannon entropy of a symmetric Dirichlet distribution** (Methods Eq. 14):
$\mathbb{E}_{p \sim \mathrm{Dir}(K, \alpha)}[H(p)] = \psi(K\alpha + 1) - \psi(\alpha + 1)$
for $K = |\iota| \ge 1$ and $\alpha > 0$. -/
theorem integral_simplexEntropy_symmDirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα : 0 < α) :
    ∫ x, simplexEntropy x ∂symmDirichletMeasure ι α =
      Real.digamma ((Fintype.card ι : ℝ) * α + 1) - Real.digamma (α + 1) := by
  rw [symmDirichletMeasure_def, integral_simplexEntropy_dirichletMeasure fun _ ↦ hα]
  have hsum : (∑ _ : ι, α) = (Fintype.card ι : ℝ) * α := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_ne, hα.ne']

/-- Marginalization of a binary-state Dirichlet vector onto the `j`-th bit yields
$\mathrm{Dir}(2, 2^{n-1}\alpha)$ (Methods Eq. 11). -/
theorem map_binaryCoordSum_symmDirichlet (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    (symmDirichletMeasure (Fin n → Bool) α).map
        (euclideanFiberSum fun b : Fin n → Bool ↦ b j) =
      symmDirichletMeasure Bool ((2 : ℝ) ^ (n - 1) * α) := by
  classical
  have hsurj : Function.Surjective (fun b : Fin n → Bool ↦ b j) := by
    intro y
    refine ⟨fun _ ↦ y, rfl⟩
  rw [symmDirichletMeasure_def, symmDirichletMeasure_def,
    map_euclideanFiberSum_dirichletMeasure hsurj fun _ ↦ hα]
  congr 1
  funext y
  have hcard_fiber : (Finset.univ.filter fun b : Fin n → Bool ↦ b j = y).card = 2 ^ (n - 1) := by
    let e : {b : Fin n → Bool // b j = y} ≃ ({k : Fin n // k ≠ j} → Bool) :=
      { toFun := fun b k ↦ b.1 k.1
        invFun := fun g ↦ ⟨fun i ↦ if hi : i = j then y else g ⟨i, hi⟩, by simp⟩
        left_inv := fun b ↦ by
          ext i
          by_cases hi : i = j
          · subst hi; simp [b.2]
          · simp [hi]
        right_inv := fun g ↦ by
          funext k
          simp [k.2] }
    have hcard_sub : (Finset.univ.filter fun b : Fin n → Bool ↦ b j = y).card =
        Fintype.card {b : Fin n → Bool // b j = y} :=
      (Fintype.card_subtype fun b : Fin n → Bool ↦ b j = y).symm
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  rw [Finset.sum_const, hcard_fiber, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Marginalization of a binary-state Dirichlet vector onto the leave-one-out subtuple
$\mathbf{X}_{-j}$ yields $\mathrm{Dir}(2^{n-1}, 2\alpha)$ (Methods Eq. 12). -/
theorem map_binaryDeleteAtSum_symmDirichlet (n : ℕ) {α : ℝ} (hα : 0 < α) (j : Fin n) :
    (symmDirichletMeasure (Fin n → Bool) α).map
        (euclideanFiberSum fun b : Fin n → Bool ↦ deleteAt b j) =
      symmDirichletMeasure ({k : Fin n // k ≠ j} → Bool) (2 * α) := by
  classical
  have hsurj : Function.Surjective (fun b : Fin n → Bool ↦ deleteAt b j) := by
    intro g
    refine ⟨fun i ↦ if hi : i = j then false else g ⟨i, hi⟩, ?_⟩
    funext k
    simp [deleteAt_apply, k.2]
  rw [symmDirichletMeasure_def, symmDirichletMeasure_def,
    map_euclideanFiberSum_dirichletMeasure hsurj fun _ ↦ hα]
  congr 1
  funext g
  have hcard_fiber :
      (Finset.univ.filter fun b : Fin n → Bool ↦ deleteAt b j = g).card = 2 := by
    let e : {b : Fin n → Bool // deleteAt b j = g} ≃ Bool :=
      { toFun := fun b ↦ b.1 j
        invFun := fun bit ↦ ⟨fun i ↦ if hi : i = j then bit else g ⟨i, hi⟩, by
          funext k
          simp [deleteAt_apply, k.2]⟩
        left_inv := fun b ↦ by
          ext i
          by_cases hi : i = j
          · subst hi; simp
          · have hki := congrFun b.2 ⟨i, hi⟩
            simpa [deleteAt_apply, hi] using hki.symm
        right_inv := fun bit ↦ by simp }
    have hcard_sub : (Finset.univ.filter fun b : Fin n → Bool ↦ deleteAt b j = g).card =
        Fintype.card {b : Fin n → Bool // deleteAt b j = g} :=
      (Fintype.card_subtype fun b : Fin n → Bool ↦ deleteAt b j = g).symm
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_bool]
  rw [Finset.sum_const, hcard_fiber, nsmul_eq_mul, Nat.cast_ofNat]

end DirichletEntropyAndAggregation

section DirichletExpectedOInfo

/-- O-information functional $\Omega(p)$ evaluated directly on a probability vector
$p \in \mathbb{R}^{\{0,1\}^n}$ (Eq. 1). -/
def simplexOInfo (n : ℕ) (x : EuclideanSpace ℝ (Fin n → Bool)) : ℝ :=
  ((n : ℝ) - 2) * simplexEntropy x +
    ∑ j : Fin n,
      (simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ b j) x) -
        simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ deleteAt b j) x))

/-- Closed-form expected O-information of a binary system under $\mathrm{Dir}(2^n, \alpha)$
(Eq. 3 / Methods Eq. 16):
$\mathbb{E}[\Omega] = (n - 2)[\psi(2^n\alpha + 1) - \psi(\alpha + 1)] +
n[\psi(2\alpha + 1) - \psi(2^{n-1}\alpha + 1)]$. -/
def expectedOInfoDirichlet (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) - 2) * (Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.digamma (α + 1)) +
    (n : ℝ) * (Real.digamma (2 * α + 1) - Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1))

/-- **Exact expected O-information under a symmetric Dirichlet prior** (Eq. 3 / Methods Eq. 16):
for $n \ge 1$ and $\alpha > 0$, $\mathbb{E}_{p \sim \mathrm{Dir}(2^n, \alpha)}[\Omega(p)] =
\mathrm{expectedOInfoDirichlet}\,n\,\alpha$. -/
theorem integral_simplexOInfo_symmDirichletMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    ∫ x, simplexOInfo n x ∂symmDirichletMeasure (Fin n → Bool) α =
      expectedOInfoDirichlet n α := by
  classical
  have hcont_ent : ∀ {κ : Type} [Fintype κ] (f : (Fin n → Bool) → κ),
      Continuous fun x : EuclideanSpace ℝ (Fin n → Bool) ↦
        simplexEntropy (euclideanFiberSum f x) := by
    intro κ _ f
    unfold simplexEntropy
    fun_prop
  have hint_bound : ∀ {κ : Type} [Fintype κ] {f : (Fin n → Bool) → κ},
      Function.Surjective f →
      Integrable (fun x : EuclideanSpace ℝ (Fin n → Bool) ↦
        simplexEntropy (euclideanFiberSum f x)) (symmDirichletMeasure (Fin n → Bool) α) := by
    intro κ _ f hf
    have _ : IsProbabilityMeasure (symmDirichletMeasure (Fin n → Bool) α) :=
      isProbabilityMeasure_dirichletMeasure fun _ ↦ hα
    refine (integrable_const ((Fintype.card κ : ℝ) * 1)).mono'
      (hcont_ent f).aestronglyMeasurable ?_
    filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin n → Bool ↦ α),
        ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n → Bool ↦ α)] with x hxpos hxsum
    rw [Real.norm_eq_abs, abs_le]
    have hnonneg : 0 ≤ simplexEntropy (euclideanFiberSum f x) := by
      refine Finset.sum_nonneg fun y _ ↦ Real.negMulLog_nonneg ?_ ?_
      · rw [euclideanFiberSum_apply]
        exact Finset.sum_nonneg fun b _ ↦ (hxpos b).le
      · rw [euclideanFiberSum_apply, ← hxsum]
        exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ (hxpos b).le
    refine ⟨by linarith [show (0 : ℝ) ≤ (Fintype.card κ : ℝ) * 1 by positivity], ?_⟩
    rw [simplexEntropy_def]
    calc ∑ y : κ, Real.negMulLog (euclideanFiberSum f x y)
        ≤ ∑ _ : κ, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
          obtain ⟨b₀, hb₀⟩ := hf y
          have hy_pos : 0 < euclideanFiberSum f x y := by
            rw [euclideanFiberSum_apply]
            exact Finset.sum_pos (fun b _ ↦ hxpos b) ⟨b₀, by simp [hb₀]⟩
          rw [Real.negMulLog]
          have hlog_inv : -Real.log (euclideanFiberSum f x y) ≤ (euclideanFiberSum f x y)⁻¹ := by
            rw [← Real.log_inv]
            exact (Real.log_le_sub_one_of_pos (inv_pos.2 hy_pos)).trans (by linarith)
          rw [neg_mul_comm]
          exact (mul_le_mul_of_nonneg_left hlog_inv hy_pos.le).trans (mul_inv_cancel₀ hy_pos.ne').le
      _ = (Fintype.card κ : ℝ) * 1 := by simp
  have hint_joint : Integrable (fun x ↦ ((n : ℝ) - 2) * simplexEntropy x)
      (symmDirichletMeasure (Fin n → Bool) α) := by
    have h1 := hint_bound (f := (id : (Fin n → Bool) → (Fin n → Bool))) Function.surjective_id
    have hid : (fun x : EuclideanSpace ℝ (Fin n → Bool) ↦
        simplexEntropy (euclideanFiberSum id x)) = simplexEntropy := by
      funext x
      congr 1
      ext b
      simp [euclideanFiberSum_apply, Finset.filter_eq']
    rw [hid] at h1
    exact h1.const_mul _
  have hsurj_coord : ∀ j : Fin n, Function.Surjective (fun b : Fin n → Bool ↦ b j) :=
    fun j y ↦ ⟨fun _ ↦ y, rfl⟩
  have hsurj_del : ∀ j : Fin n, Function.Surjective (fun b : Fin n → Bool ↦ deleteAt b j) := by
    intro j g
    refine ⟨fun i ↦ if hi : i = j then false else g ⟨i, hi⟩, ?_⟩
    funext k
    simp [deleteAt_apply, k.2]
  have hint_sum : Integrable
      (fun x ↦ ∑ j : Fin n,
        (simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ b j) x) -
          simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ deleteAt b j) x)))
      (symmDirichletMeasure (Fin n → Bool) α) :=
    integrable_finset_sum_real _ fun j _ ↦
      (hint_bound (hsurj_coord j)).sub (hint_bound (hsurj_del j))
  rw [show simplexOInfo n = fun x ↦ ((n : ℝ) - 2) * simplexEntropy x +
      ∑ j : Fin n, (simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ b j) x) -
        simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ deleteAt b j) x)) from rfl,
    integral_add hint_joint hint_sum, integral_const_mul,
    integral_finset_sum_real Finset.univ
      (f := fun j x ↦ simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ b j) x) -
        simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ deleteAt b j) x))
      (fun j _ ↦ (hint_bound (hsurj_coord j)).sub (hint_bound (hsurj_del j))),
    integral_simplexEntropy_symmDirichletMeasure hα]
  have hcard_full : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp
  rw [hcard_full]
  have hterm_j : ∀ j : Fin n,
      ∫ x, (simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ b j) x) -
        simplexEntropy (euclideanFiberSum (fun b : Fin n → Bool ↦ deleteAt b j) x))
        ∂symmDirichletMeasure (Fin n → Bool) α =
      Real.digamma (2 * α + 1) - Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) := by
    intro j
    have hcont_sim : ∀ {κ : Type} [Fintype κ], Continuous (simplexEntropy (ι := κ)) := by
      intro κ _
      unfold simplexEntropy
      fun_prop
    rw [integral_sub (hint_bound (hsurj_coord j)) (hint_bound (hsurj_del j)),
      ← integral_map (continuous_euclideanFiberSum _).measurable.aemeasurable
        hcont_sim.aestronglyMeasurable,
      ← integral_map (continuous_euclideanFiberSum _).measurable.aemeasurable
        hcont_sim.aestronglyMeasurable,
      map_binaryCoordSum_symmDirichlet n hα j,
      map_binaryDeleteAtSum_symmDirichlet n hα j,
      integral_simplexEntropy_symmDirichletMeasure (mul_pos (by positivity) hα),
      integral_simplexEntropy_symmDirichletMeasure (mul_pos two_pos hα)]
    have hcard_bool : (Fintype.card Bool : ℝ) = 2 := by simp
    have hcard_del : (Fintype.card ({k : Fin n // k ≠ j} → Bool) : ℝ) = (2 : ℝ) ^ (n - 1) := by
      simp [Fintype.card_subtype_compl]
    have hpow_2 : (2 : ℝ) * ((2 : ℝ) ^ (n - 1) * α) = (2 : ℝ) ^ n * α := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      ring
    rw [hcard_bool, hcard_del, hpow_2,
      show (2 : ℝ) ^ (n - 1) * (2 * α) = (2 : ℝ) ^ n * α by linarith [hpow_2]]
    ring
  simp_rw [hterm_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end DirichletExpectedOInfo

section AsymptoticsAndNegativeSlope

/-- Sharp digamma bounds $\log(x - 1/2) < \psi(x) < \log x$ for $x > 1/2$
(Methods, unnumbered display after Eq. 19). -/
theorem log_sub_half_lt_digamma_lt_log {x : ℝ} (hx : (1 : ℝ) / 2 < x) :
    Real.log (x - 1 / 2) < Real.digamma x ∧ Real.digamma x < Real.log x := by
  have hx0 : 0 < x := by linarith
  -- Upper bound `digamma x < log x` via strict concavity of `digamma` on `(0, ∞)`.
  have hupper : Real.digamma x < Real.log x := by
    refine lt_of_le_of_ne (Real.digamma_le_log_le hx0).1 fun heq ↦ ?_
    have hmid : (1 : ℝ) / 2 * x + (1 : ℝ) / 2 * (x + 1) = x + 1 / 2 := by ring
    have hconc := Real.strictConcaveOn_digamma_Ioi.2 (Set.mem_Ioi.2 hx0)
      (Set.mem_Ioi.2 (by linarith : 0 < x + 1)) (by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [hmid, Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m],
      heq] at hconc
    have hle1 := (Real.digamma_le_log_le (show 0 < x + 1 / 2 by linarith)).1
    have hlog_mid : Real.log (x + 1 / 2) ≤ Real.log x + 1 / (2 * x) := by
      have hdiv : (x + 1 / 2) / x = 1 + 1 / (2 * x) := by field_simp [hx0.ne']
      calc Real.log (x + 1 / 2) = Real.log x + Real.log ((x + 1 / 2) / x) := by
            rw [← Real.log_mul hx0.ne' (div_pos (by linarith) hx0).ne',
              mul_div_cancel₀ _ hx0.ne']
        _ = Real.log x + Real.log (1 + 1 / (2 * x)) := by rw [hdiv]
        _ ≤ Real.log x + 1 / (2 * x) := by
            linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * x) by positivity)]
    have hhalf : (1 : ℝ) / 2 * (Real.log x + 1 / x) = 1 / 2 * Real.log x + 1 / (2 * x) := by ring
    linarith
  -- Lower bound `log (x - 1/2) < digamma x`: `y ↦ digamma y - log (y - 1/2)` has negative
  -- derivative `Real.polygamma 1 y - 1 / (y - 1/2) < 0` on `(1/2, ∞)` and tends to `0` at `+∞`.
  have htrig : ∀ y : ℝ, (1 : ℝ) / 2 < y → Real.polygamma 1 y < 1 / (y - 1 / 2) := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hy_half : 0 < y - 1 / 2 := by linarith
    let t : ℕ → ℝ := fun k ↦ 1 / (y + (k : ℝ) - 1 / 2) - 1 / (y + (k : ℝ) + 1 / 2)
    have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by
      dsimp only [t]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 0 < y + (k : ℝ) - 1 / 2 := by linarith
      have h2 : y + (k : ℝ) - 1 / 2 ≤ y + (k : ℝ) + 1 / 2 := by linarith
      linarith [one_div_le_one_div_of_le h1 h2]
    have ht_sum_fin : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, t k = 1 / (y - 1 / 2) - 1 / (y + (N : ℝ) - 1 / 2) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [t]
        push_cast
        ring
    have ht_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, t k)
        atTop (𝓝 (1 / (y - 1 / 2))) := by
      simp_rw [ht_sum_fin]
      have hden : Tendsto (fun N : ℕ ↦ y + (N : ℝ) - 1 / 2) atTop atTop :=
        (tendsto_atTop_add_const_left atTop y tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (y + (N : ℝ) - 1 / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hinv
    have ht_hasSum : HasSum t (1 / (y - 1 / 2)) :=
      (hasSum_iff_tendsto_nat_of_nonneg ht_nonneg (1 / (y - 1 / 2))).2 ht_tendsto
    have hlt_term : ∀ k : ℕ, 1 / (y + (k : ℝ)) ^ 2 < t k := fun k ↦ by
      dsimp only [t]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hu0 : 0 < y + (k : ℝ) := by linarith
      have hu_sub : 2 * (y + (k : ℝ)) - 1 ≠ 0 := by linarith
      have hu_add : 2 * (y + (k : ℝ)) + 1 ≠ 0 := by linarith
      rw [← sub_pos]
      have h1 : y + (k : ℝ) - 1 / 2 = (2 * (y + (k : ℝ)) - 1) / 2 := by ring
      have h2 : y + (k : ℝ) + 1 / 2 = (2 * (y + (k : ℝ)) + 1) / 2 := by ring
      have hdiff : 1 / (y + (k : ℝ) - 1 / 2) - 1 / (y + (k : ℝ) + 1 / 2) -
            1 / (y + (k : ℝ)) ^ 2 =
          1 / ((y + (k : ℝ)) ^ 2 * (2 * (y + (k : ℝ)) - 1) * (2 * (y + (k : ℝ)) + 1)) := by
        rw [h1, h2]
        field_simp [hu0.ne', hu_sub, hu_add]
        ring
      rw [hdiff]
      have hpos_sub : 0 < 2 * (y + (k : ℝ)) - 1 := by linarith
      have hpos_add : 0 < 2 * (y + (k : ℝ)) + 1 := by linarith
      positivity
    have hp1 : HasSum (fun k : ℕ ↦ 1 / (y + (k : ℝ)) ^ 2) (Real.polygamma 1 y) := by
      simpa using Real.hasSum_polygamma_of_pos le_rfl hy0
    rw [← hp1.tsum_eq, ← ht_hasSum.tsum_eq]
    exact hp1.summable.tsum_lt_tsum (fun k ↦ (hlt_term k).le) (hlt_term 0) ht_hasSum.summable
  let g : ℝ → ℝ := fun y ↦ Real.digamma y - Real.log (y - 1 / 2)
  have hg_hasDeriv : ∀ y ∈ Ioi ((1 : ℝ) / 2),
      HasDerivAt g (Real.polygamma 1 y - 1 / (y - 1 / 2)) y := by
    intro y hy
    have hy_mem : (1 : ℝ) / 2 < y := Set.mem_Ioi.1 hy
    have hy0 : 0 < y := by linarith
    have hy_half : 0 < y - 1 / 2 := by linarith
    have hlog_d : HasDerivAt (fun z : ℝ ↦ Real.log (z - 1 / 2)) (1 / (y - 1 / 2)) y := by
      simpa using ((hasDerivAt_id y).sub_const ((1 : ℝ) / 2)).log hy_half.ne'
    have hdig_d : HasDerivAt Real.digamma (Real.polygamma 1 y) y := by
      rw [Real.polygamma_one]
      simpa only [funext Real.polygamma_zero] using
        (Real.differentiableAt_polygamma 0 fun k ↦
          by linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    exact hdig_d.sub hlog_d
  have hg_anti : StrictAntiOn g (Ioi ((1 : ℝ) / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun y hy ↦ (hg_hasDeriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        rw [interior_Ioi] at hy
        rw [(hg_hasDeriv y hy).deriv]
        linarith [htrig y (Set.mem_Ioi.1 hy)])
  have hg_tendsto : Tendsto (fun n : ℕ ↦ g (x + (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.digamma (x + (n : ℝ)) - Real.log (x + (n : ℝ)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ Real.abs_digamma_sub_log_le (by linarith [Nat.cast_nonneg (α := ℝ) n])) ?_
      have hden : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (x + (n : ℝ)) - Real.log (x + (n : ℝ) - 1 / 2))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * (x + (n : ℝ) - 1 / 2)) atTop atTop :=
        ((tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds).const_mul_atTop two_pos
      have hratio : Tendsto (fun n : ℕ ↦ 1 + 1 / (2 * (x + (n : ℝ) - 1 / 2)))
          atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
      rw [add_zero] at hratio
      have hlog_r : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (2 * (x + (n : ℝ) - 1 / 2))))
          atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      rw [Real.log_one] at hlog_r
      refine hlog_r.congr fun n ↦ ?_
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have ha : 0 < x + (n : ℝ) := by linarith
      have hb : 0 < x + (n : ℝ) - 1 / 2 := by linarith
      have hsub : x + (n : ℝ) - 1 / 2 = (2 * (x + (n : ℝ)) - 1) / 2 := by ring
      have hpos_sub : 2 * (x + (n : ℝ)) - 1 ≠ 0 := by linarith
      rw [← Real.log_div ha.ne' hb.ne']
      congr 1
      rw [hsub]
      field_simp [hpos_sub]
      ring
    simpa [g, sub_add_sub_cancel] using h1.add h2
  have hge_next : 0 ≤ g (x + 1) := by
    have ht_shift : Tendsto (fun n : ℕ ↦ g (x + ((n + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
      hg_tendsto.comp (tendsto_add_atTop_nat 2)
    refine le_of_tendsto' ht_shift fun n ↦ ?_
    refine (hg_anti (Set.mem_Ioi.2 (by linarith))
      (Set.mem_Ioi.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])) ?_).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgt_next : g (x + 1) < g x :=
    hg_anti (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  exact ⟨by dsimp only [g] at hge_next hgt_next; linarith, hupper⟩

/-- Linear asymptotic slope $a(\alpha) = \psi(2\alpha + 1) - \psi(\alpha + 1) - \log 2$
(Eq. 4 / Methods Eq. 19a). -/
def dirichletSlope (α : ℝ) : ℝ :=
  Real.digamma (2 * α + 1) - Real.digamma (α + 1) - Real.log 2

/-- Linear asymptotic intercept $b(\alpha) = 2\psi(\alpha + 1) - 2\log \alpha$
(Eq. 4 / Methods Eq. 19b). -/
def dirichletIntercept (α : ℝ) : ℝ :=
  2 * Real.digamma (α + 1) - 2 * Real.log α

/-- **Negative asymptotic slope** (Methods, unnumbered display after Eq. 19): for every
$\alpha \in (0, \infty)$, $a(\alpha) = \psi(2\alpha + 1) - \psi(\alpha + 1) - \log 2 < 0$. -/
theorem dirichletSlope_neg {α : ℝ} (hα : 0 < α) :
    dirichletSlope α < 0 := by
  have hu := (log_sub_half_lt_digamma_lt_log (show (1 : ℝ) / 2 < 2 * α + 1 by linarith)).2
  have hl := (log_sub_half_lt_digamma_lt_log (show (1 : ℝ) / 2 < α + 1 by linarith)).1
  have hlog : Real.log (2 * α + 1) = Real.log 2 + Real.log (α + 1 - 1 / 2) := by
    rw [show 2 * α + 1 = 2 * (α + 1 - 1 / 2) by ring,
      Real.log_mul two_pos.ne' (by linarith : α + 1 - 1 / 2 ≠ 0)]
  rw [dirichletSlope]
  linarith

/-- Explicit $\mathcal{O}(n 2^{-n})$ asymptotic linear approximation for
$\mathbb{E}_{p \sim \mathrm{Dir}(2^n, \alpha)}[\Omega(p)]$ with remainder bound
$\frac{6}{\alpha} n 2^{-n}$ for $n \ge 1$, $\alpha > 0$ (Eq. 4 / Methods Eq. 17).
Note that Eqs. 4 and 17 of `main.tex` write the remainder as $\mathcal{O}(2^{-n})$, whereas
the true leading error from $(n - 2)\psi(2^n\alpha + 1) - n\psi(2^{n-1}\alpha + 1)$ is
$\Theta(n 2^{-n})$. -/
theorem expectedOInfoDirichlet_asymptotic_error {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    |expectedOInfoDirichlet n α - (dirichletSlope α * n + dirichletIntercept α)| ≤
      (6 / α) * (n : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
  have hpow_n : 0 < (2 : ℝ) ^ n * α := by positivity
  have hpow_pred : 0 < (2 : ℝ) ^ (n - 1) * α := by positivity
  have h1 := Real.abs_digamma_sub_log_le (show 0 < (2 : ℝ) ^ n * α + 1 by positivity)
  have h2 := Real.abs_digamma_sub_log_le (show 0 < (2 : ℝ) ^ (n - 1) * α + 1 by positivity)
  have hlog1 : |Real.log ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)| ≤
      1 / ((2 : ℝ) ^ n * α) := by
    have hge : Real.log ((2 : ℝ) ^ n * α) ≤ Real.log ((2 : ℝ) ^ n * α + 1) :=
      Real.log_le_log hpow_n (by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 hge),
      ← Real.log_div (by positivity) hpow_n.ne',
      show ((2 : ℝ) ^ n * α + 1) / ((2 : ℝ) ^ n * α) = 1 + 1 / ((2 : ℝ) ^ n * α) by
        field_simp [hpow_n.ne']]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog2 : |Real.log ((2 : ℝ) ^ (n - 1) * α + 1) - Real.log ((2 : ℝ) ^ (n - 1) * α)| ≤
      1 / ((2 : ℝ) ^ (n - 1) * α) := by
    have hge : Real.log ((2 : ℝ) ^ (n - 1) * α) ≤ Real.log ((2 : ℝ) ^ (n - 1) * α + 1) :=
      Real.log_le_log hpow_pred (by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 hge),
      ← Real.log_div (by positivity) hpow_pred.ne',
      show ((2 : ℝ) ^ (n - 1) * α + 1) / ((2 : ℝ) ^ (n - 1) * α) =
        1 + 1 / ((2 : ℝ) ^ (n - 1) * α) by field_simp [hpow_pred.ne']]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmain_log :
      ((n : ℝ) - 2) * Real.log ((2 : ℝ) ^ n * α) - (n : ℝ) * Real.log ((2 : ℝ) ^ (n - 1) * α) =
        -(n : ℝ) * Real.log 2 - 2 * Real.log α := by
    rw [Real.log_mul (by positivity) hα.ne', Real.log_mul (by positivity) hα.ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hdecomp :
      expectedOInfoDirichlet n α - (dirichletSlope α * n + dirichletIntercept α) =
        ((n : ℝ) - 2) * (Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)) -
          (n : ℝ) * (Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) -
            Real.log ((2 : ℝ) ^ (n - 1) * α)) := by
    rw [expectedOInfoDirichlet, dirichletSlope, dirichletIntercept]
    linarith [hmain_log]
  have hd1 : |Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)| ≤
      2 / ((2 : ℝ) ^ n * α) := by
    calc |Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)|
        ≤ |Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α + 1)| +
            |Real.log ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)| :=
          abs_sub_le _ _ _
      _ ≤ 1 / ((2 : ℝ) ^ n * α + 1) + 1 / ((2 : ℝ) ^ n * α) := add_le_add h1 hlog1
      _ ≤ 1 / ((2 : ℝ) ^ n * α) + 1 / ((2 : ℝ) ^ n * α) := by
          gcongr; linarith
      _ = 2 / ((2 : ℝ) ^ n * α) := by ring
  have hd2 : |Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) - Real.log ((2 : ℝ) ^ (n - 1) * α)| ≤
      2 / ((2 : ℝ) ^ (n - 1) * α) := by
    calc |Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) - Real.log ((2 : ℝ) ^ (n - 1) * α)|
        ≤ |Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) - Real.log ((2 : ℝ) ^ (n - 1) * α + 1)| +
            |Real.log ((2 : ℝ) ^ (n - 1) * α + 1) - Real.log ((2 : ℝ) ^ (n - 1) * α)| :=
          abs_sub_le _ _ _
      _ ≤ 1 / ((2 : ℝ) ^ (n - 1) * α + 1) + 1 / ((2 : ℝ) ^ (n - 1) * α) := add_le_add h2 hlog2
      _ ≤ 1 / ((2 : ℝ) ^ (n - 1) * α) + 1 / ((2 : ℝ) ^ (n - 1) * α) := by
          gcongr; linarith
      _ = 2 / ((2 : ℝ) ^ (n - 1) * α) := by ring
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have habs_n2 : |(n : ℝ) - 2| ≤ (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hpow_rel : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hdecomp]
  calc |((n : ℝ) - 2) * (Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)) -
        (n : ℝ) * (Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) -
          Real.log ((2 : ℝ) ^ (n - 1) * α))|
      ≤ |((n : ℝ) - 2) * (Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α))| +
          |(n : ℝ) * (Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) -
            Real.log ((2 : ℝ) ^ (n - 1) * α))| :=
        abs_sub _ _
    _ = |(n : ℝ) - 2| * |Real.digamma ((2 : ℝ) ^ n * α + 1) - Real.log ((2 : ℝ) ^ n * α)| +
          |(n : ℝ)| * |Real.digamma ((2 : ℝ) ^ (n - 1) * α + 1) -
            Real.log ((2 : ℝ) ^ (n - 1) * α)| := by
        rw [abs_mul, abs_mul]
    _ ≤ (n : ℝ) * (2 / ((2 : ℝ) ^ n * α)) + (n : ℝ) * (2 / ((2 : ℝ) ^ (n - 1) * α)) := by
        rw [abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
        exact add_le_add
          (mul_le_mul habs_n2 hd1 (abs_nonneg _) (by linarith))
          (mul_le_mul_of_nonneg_left hd2 (by linarith))
    _ ≤ (6 / α) * (n : ℝ) * ((2 : ℝ)⁻¹) ^ n := by
        rw [inv_pow, hpow_rel]
        have hpos2 : 0 < (2 : ℝ) ^ (n - 1) := by positivity
        field_simp [hpos2.ne', hα.ne']
        norm_num

/-- **Dominance of synergy in large discrete ensembles** (Eq. 5 / `\label{eq:asymptote_dir}`):
$\lim_{n \to \infty} \mathbb{E}_{p \sim \mathrm{Dir}(2^n, \alpha)}[\Omega(p)] = -\infty$
for every $\alpha > 0$. -/
theorem tendsto_expectedOInfoDirichlet_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ expectedOInfoDirichlet n α) atTop atBot := by
  have ha_neg : dirichletSlope α < 0 := dirichletSlope_neg hα
  have hlin : Tendsto (fun n : ℕ ↦ dirichletSlope α * (n : ℝ) + dirichletIntercept α +
      (6 / α) * (n : ℝ) * ((2 : ℝ)⁻¹) ^ n) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [pow_one, inv_pow, div_eq_mul_inv] using
        tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
    have h2 : Tendsto (fun n : ℕ ↦ (6 / α) * ((n : ℝ) * ((2 : ℝ)⁻¹) ^ n) + dirichletIntercept α)
        atTop (𝓝 ((6 / α) * 0 + dirichletIntercept α)) :=
      (h1.const_mul (6 / α)).add_const _
    have h3 : Tendsto (fun n : ℕ ↦ dirichletSlope α * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg ha_neg tendsto_natCast_atTop_atTop
    have h4 := Tendsto.atBot_add h3 h2
    refine h4.congr fun n ↦ by ring
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 1] with n hn
  have herr := (abs_le.1 (expectedOInfoDirichlet_asymptotic_error hα hn)).2
  linarith

end AsymptoticsAndNegativeSlope

end Papers.arxiv_2610_03764
