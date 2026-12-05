module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajita Chandak, Kathryn Dullerud, "Global
   convergence analysis of mixtures of Exponential densities", arXiv:2606.28053 (v1),
   https://arxiv.org/abs/2606.28053v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28053.Model
public import Papers.arxiv_2606_28053.PopulationConvergence
public import Papers.arxiv_2606_28053.SubExponentialNorms

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample EM Convergence Bounds and Statistical Rate

This module formalizes the four-step finite-sample analysis of the Expectation-Maximization (EM)
algorithm for balanced two-component mixtures of exponential densities
$P_{\beta^*} = \frac{1}{2}\mathrm{Exp}(\beta^*) + \frac{1}{2}\mathrm{Exp}(\beta^*/\alpha)$
with $\alpha > 1$ and $\beta^* > 0$, establishing non-asymptotic high-probability error bounds
between the empirical iterates $(\hat{\beta}_t)_{t \ge 0}$ and the population iterates
$(\beta_t)_{t \ge 0}$ (`Theorem thm:empirical_bound`) as well as total statistical convergence to
$\beta^*$ (`Corollary cor:empirical_rate`).

## Main declarations

* `emKernel_diff_decomp`: Step 1 triangle decomposition of $|\hat{\beta}_{t+1} - \beta_{t+1}|$
  into the parameter-perturbation term $(I)$ and empirical concentration term $(II)$.
* `emKernelDeriv2`, `hasDerivAt_emKernel_right`, `emKernelDeriv2_bounds`,
  `emKernel_lipschitz_of_ge`, `term_I_bound`: Step 2 partial derivative
  $\partial g(x, \beta) / \partial \beta$, uniform positive upper bound on
  $[b, \infty)$, local Lipschitz property, and sample-average bound on $(I)$.
* `cTermII`, `term_II_pointwise_concentration`: Step 3 sub-exponential Bernstein concentration of
  $(II) = |n^{-1}\sum_{i=1}^n g(X_i, \beta) - f(\beta, \beta^*)|$ with rate
  $\sqrt{\log(2/\delta)/n} + \log(2/\delta)/n$.
* `empiricalSampleThreshold`, `empiricalBoundPrefactor`, `thm_empirical_bound`,
  `cor_empirical_rate`: Step 4 finite-sample recursion and
  combined estimation-plus-optimization rate.
* `exists_intended_domain_em_witness`: constructive product-measure witness verifying joint
  satisfiability of all hypotheses in the admissible regime $\alpha \in (1, \alpha_{\max})$.

## Source correspondence

* `main.tex` (`arXiv:2606.28053v1`):
  * `\label{eq:g_bound}`: `emKernel_diff_decomp`.
  * `\label{eq:partial_g}`, `\label{eq:g_conc}`: `emKernelDeriv2`, `hasDerivAt_emKernel_right`,
    `emKernelDeriv2_bounds`, `emKernel_lipschitz_of_ge`, `term_I_bound`.
  * `\label{eq:prob_rate}`: `cTermII`, `term_II_pointwise_concentration`.
  * `\label{thm:empirical_bound}`: `empiricalSampleThreshold`, `empiricalBoundPrefactor`,
    `thm_empirical_bound`.
  * `\label{cor:empirical_rate}`: `cor_empirical_rate`.

## Formalization Notes

* Following `\label{lem:moment_concentration}` (see `SubExponentialNorms.lean`), the finite-sample
  threshold `empiricalSampleThreshold` incorporates both the moderate-deviation
  $\sqrt{\log(1/\gamma)/n}$ and large-deviation $\log^2(1/\gamma)/n$ regimes of the
  sub-Weibull($1/2$) second-moment bound, as well as the first-moment lower-tail guard ensuring
  $\min\{\hat{\beta}_t, \beta_t\} \ge \min\{\beta_0, \beta^*/4\} > 0$ uniformly across all
  $t \le T$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28053

/-! ### Step 1: Triangle Decomposition -/

/-- **Step 1**: Triangle decomposition of the one-step discrepancy
$|\hat{\beta}_{t+1} - \beta_{t+1}|$ between the finite-sample EM update and the population EM
operator into the parameter-perturbation term $(I)$ and the empirical-process concentration term
$(II)$. -/
theorem emKernel_diff_decomp {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (x : Fin n → ℝ) (βhat β βstar : ℝ) :
    |empiricalEMStep α x βhat - popEMOperator α β βstar| ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, |emKernel α βhat (x i) - emKernel α β (x i)|) +
        |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (x i)) - popEMOperator α β βstar| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalEMStep_def]
  have hsplit :
      (n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α βhat (x i) - popEMOperator α β βstar =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (emKernel α βhat (x i) - emKernel α β (x i))) +
          (((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (x i)) - popEMOperator α β βstar) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 :
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (emKernel α βhat (x i) - emKernel α β (x i))| ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, |emKernel α βhat (x i) - emKernel α β (x i)| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
  exact (abs_add_le _ _).trans (add_le_add h1 le_rfl)

/-! ### Step 2: Partial Derivative and Lipschitz Bound on `(I)` -/

/-- Partial derivative $\frac{\partial g(x, \beta)}{\partial \beta}$ of the EM update kernel with
respect to its scale argument:
$$\frac{\partial g(x, \beta)}{\partial \beta} =
  \frac{(\alpha - 1)^2 \alpha x^2 e^{(1 - \alpha)x / \beta}}
       {(1 + \alpha e^{(1 - \alpha)x / \beta})^2 \beta^2}.$$ -/
def emKernelDeriv2 (α β x : ℝ) : ℝ :=
  (α - 1) ^ 2 * α * x ^ 2 * Real.exp ((1 - α) * x / β) /
    ((1 + α * Real.exp ((1 - α) * x / β)) ^ 2 * β ^ 2)

/-- Definitional expansion of `emKernelDeriv2`. -/
lemma emKernelDeriv2_def (α β x : ℝ) :
    emKernelDeriv2 α β x =
      (α - 1) ^ 2 * α * x ^ 2 * Real.exp ((1 - α) * x / β) /
        ((1 + α * Real.exp ((1 - α) * x / β)) ^ 2 * β ^ 2) := rfl

/-- Exact differentiability of $\beta \mapsto g(x, \beta)$ on $(0, \infty)$ for $\alpha > 1$. -/
theorem hasDerivAt_emKernel_right {α β x : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    HasDerivAt (fun b ↦ emKernel α b x) (emKernelDeriv2 α β x) β := by
  have hα_pos : 0 < α := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hden_pos : 0 < 1 + α * Real.exp ((1 - α) * x / β) := by
    have := mul_pos hα_pos (Real.exp_pos ((1 - α) * x / β))
    linarith
  have h1 : HasDerivAt (fun b : ℝ ↦ (1 - α) * x / b) ((α - 1) * x / β ^ 2) β := by
    have hinv : HasDerivAt (fun b : ℝ ↦ ((1 - α) * x) * b⁻¹)
        (((1 - α) * x) * (-(β ^ 2)⁻¹)) β :=
      (hasDerivAt_inv hβ_ne).const_mul ((1 - α) * x)
    have hfun : (fun b : ℝ ↦ ((1 - α) * x) * b⁻¹) = fun b : ℝ ↦ (1 - α) * x / b := by
      ext b; rw [div_eq_mul_inv]
    rw [hfun] at hinv
    refine hinv.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun b : ℝ ↦ Real.exp ((1 - α) * x / b))
      (Real.exp ((1 - α) * x / β) * ((α - 1) * x / β ^ 2)) β :=
    (Real.hasDerivAt_exp _).comp β h1
  have h3 : HasDerivAt (fun b : ℝ ↦ 1 + α * Real.exp ((1 - α) * x / b))
      (α * (Real.exp ((1 - α) * x / β) * ((α - 1) * x / β ^ 2))) β :=
    (h2.const_mul α).const_add 1
  have h4 : HasDerivAt (fun b : ℝ ↦ (1 + α * Real.exp ((1 - α) * x / b))⁻¹)
      (-(α * (Real.exp ((1 - α) * x / β) * ((α - 1) * x / β ^ 2))) /
        (1 + α * Real.exp ((1 - α) * x / β)) ^ 2) β :=
    h3.inv hden_pos.ne'
  have h5 : HasDerivAt
      (fun b : ℝ ↦ α * x - ((α - 1) * x) * (1 + α * Real.exp ((1 - α) * x / b))⁻¹)
      (0 - ((α - 1) * x) * (-(α * (Real.exp ((1 - α) * x / β) * ((α - 1) * x / β ^ 2))) /
        (1 + α * Real.exp ((1 - α) * x / β)) ^ 2)) β :=
    (hasDerivAt_const β (α * x)).sub (h4.const_mul ((α - 1) * x))
  have hfun_em :
      (fun b : ℝ ↦ α * x - ((α - 1) * x) * (1 + α * Real.exp ((1 - α) * x / b))⁻¹) =
        fun b ↦ emKernel α b x := by
    ext b
    rw [emKernel_def, bayesResponsibility_def]
  rw [hfun_em] at h5
  refine h5.congr_deriv ?_
  rw [emKernelDeriv2_def]
  field_simp [hden_pos.ne', hβ_ne]
  ring

/-- Positivity and uniform upper bound on $\partial g(x, \beta) / \partial \beta$ for $\alpha > 1$,
$x > 0$, and $\beta \ge b > 0$. -/
theorem emKernelDeriv2_bounds {α b β x : ℝ} (hα : 1 < α) (hb : 0 < b) (hbβ : b ≤ β) (hx : 0 < x) :
    0 < emKernelDeriv2 α β x ∧ emKernelDeriv2 α β x ≤ (α - 1) ^ 2 * α * x ^ 2 / b ^ 2 := by
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le hb hbβ
  have hexp_pos : 0 < Real.exp ((1 - α) * x / β) := Real.exp_pos _
  have hden1 : 1 ≤ 1 + α * Real.exp ((1 - α) * x / β) := by
    linarith [mul_pos hα_pos hexp_pos]
  rw [emKernelDeriv2_def]
  refine ⟨by positivity, ?_⟩
  have hexp_le : Real.exp ((1 - α) * x / β) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
        hβ_pos.le)
  have hnum_le :
      (α - 1) ^ 2 * α * x ^ 2 * Real.exp ((1 - α) * x / β) ≤ (α - 1) ^ 2 * α * x ^ 2 := by
    have hcoeff : 0 ≤ (α - 1) ^ 2 * α * x ^ 2 := by positivity
    nlinarith
  have hden_ge : b ^ 2 ≤ (1 + α * Real.exp ((1 - α) * x / β)) ^ 2 * β ^ 2 := by
    have hsq1 : 1 ≤ (1 + α * Real.exp ((1 - α) * x / β)) ^ 2 := by nlinarith
    have hsq2 : b ^ 2 ≤ β ^ 2 := by nlinarith
    nlinarith
  exact div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hb) hden_ge

/-- Mean-value Lipschitz bound: for $\alpha > 1$, $x \ge 0$, and
$\beta_1, \beta_2 \ge b > 0$,
$$|g(x, \beta_1) - g(x, \beta_2)| \le
  \frac{(\alpha - 1)^2 \alpha x^2}{b^2} |\beta_1 - \beta_2|.$$ -/
theorem emKernel_lipschitz_of_ge {α b β₁ β₂ x : ℝ} (hα : 1 < α) (hb : 0 < b)
    (hβ₁ : b ≤ β₁) (hβ₂ : b ≤ β₂) (hx : 0 ≤ x) :
    |emKernel α β₁ x - emKernel α β₂ x| ≤ ((α - 1) ^ 2 * α * x ^ 2 / b ^ 2) * |β₁ - β₂| := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [emKernel_def]
  · have h_ordered : ∀ {u v : ℝ}, b ≤ u → u < v →
        |emKernel α u x - emKernel α v x| ≤ ((α - 1) ^ 2 * α * x ^ 2 / b ^ 2) * |u - v| := by
      intro u v hbu huv
      have hdiff : ∀ m ∈ Set.Icc u v,
          HasDerivAt (fun t ↦ emKernel α t x) (emKernelDeriv2 α m x) m :=
        fun m hm ↦ hasDerivAt_emKernel_right hα (lt_of_lt_of_le hb (hbu.trans hm.1))
      have hcont : ContinuousOn (fun t ↦ emKernel α t x) (Set.Icc u v) :=
        fun m hm ↦ (hdiff m hm).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ emKernel α t x)
        (fun t ↦ emKernelDeriv2 α t x) huv hcont (fun m hm ↦ hdiff m (Set.Ioo_subset_Icc_self hm))
      have hbc : b ≤ c := hbu.trans hc.1.le
      have hderiv_bnd := emKernelDeriv2_bounds hα hb hbc hx_pos
      have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
      have h_eq : emKernel α v x - emKernel α u x = emKernelDeriv2 α c x * (v - u) := by
        field_simp [hne] at hslope
        linarith
      rw [abs_sub_comm (emKernel α u x), abs_sub_comm u v, h_eq, abs_mul,
        abs_of_pos hderiv_bnd.1, abs_of_pos (sub_pos.mpr huv)]
      exact mul_le_mul_of_nonneg_right hderiv_bnd.2 (sub_nonneg.mpr huv.le)
    rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
    · exact h_ordered hβ₁ hlt
    · simp
    · rw [abs_sub_comm (emKernel α β₁ x), abs_sub_comm β₁]
      exact h_ordered hβ₂ hgt

/-- **Step 2 sample-average bound on $(I)$**: for $n \ge 1$, $\alpha > 1$, $x_i \ge 0$, and
$\hat{\beta}, \beta \ge b > 0$,
$$\frac{1}{n}\sum_{i=1}^n |g(x_i, \hat{\beta}) - g(x_i, \beta)| \le
  \frac{(\alpha - 1)^2 \alpha}{b^2} \left(\frac{1}{n}\sum_{i=1}^n x_i^2\right)
  |\hat{\beta} - \beta|.$$ -/
theorem term_I_bound {n : ℕ} (hn : 1 ≤ n) {α b βhat β : ℝ} (hα : 1 < α) (hb : 0 < b)
    (hβhat : b ≤ βhat) (hβ : b ≤ β) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |emKernel α βhat (x i) - emKernel α β (x i)| ≤
      ((α - 1) ^ 2 * α / b ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2) * |βhat - β| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum :
      ∑ i : Fin n, |emKernel α βhat (x i) - emKernel α β (x i)| ≤
        ∑ i : Fin n, (((α - 1) ^ 2 * α / b ^ 2) * (x i) ^ 2 * |βhat - β|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := emKernel_lipschitz_of_ge hα hb hβhat hβ (hx i)
    have hrew :
        (α - 1) ^ 2 * α * (x i) ^ 2 / b ^ 2 * |βhat - β| =
          ((α - 1) ^ 2 * α / b ^ 2) * (x i) ^ 2 * |βhat - β| := by ring
    linarith
  have hfactor :
      ∑ i : Fin n, (((α - 1) ^ 2 * α / b ^ 2) * (x i) ^ 2 * |βhat - β|) =
        ((α - 1) ^ 2 * α / b ^ 2) * (∑ i : Fin n, (x i) ^ 2) * |βhat - β| := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |emKernel α βhat (x i) - emKernel α β (x i)|
      ≤ (n : ℝ)⁻¹ * (((α - 1) ^ 2 * α / b ^ 2) * (∑ i : Fin n, (x i) ^ 2) * |βhat - β|) :=
        mul_le_mul_of_nonneg_left (hsum.trans_eq hfactor) (inv_nonneg.mpr hn_pos.le)
    _ = ((α - 1) ^ 2 * α / b ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2) * |βhat - β| := by ring

/-! ### Step 3: Sub-Exponential Concentration of `(II)` -/

/-- Universal constant $C_{\mathrm{II}} = 144$ in the pointwise sub-exponential concentration
bound `term_II_pointwise_concentration` for the empirical EM operator. -/
def cTermII : ℝ := 144

/-- Definitional expansion of `cTermII`. -/
lemma cTermII_def : cTermII = 144 := rfl

private lemma measurable_emKernel {α β : ℝ} : Measurable (emKernel α β) := by
  have hfn : emKernel α β =
      fun x ↦ α * x - (α - 1) * x * (1 + α * Real.exp ((1 - α) * x / β))⁻¹ := by
    ext x; rw [emKernel_def, bayesResponsibility_def]
  rw [hfn]
  exact (measurable_const.mul measurable_id).sub ((measurable_const.mul measurable_id).mul
    (Measurable.inv (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).div_const β))))))

private lemma integrable_emKernel_expMixMeasure {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hμ : 0 < μ) :
    Integrable (emKernel α β) (expMixMeasure α μ) := by
  have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α μ z :=
    fun z _ ↦ expMixRates_pos (by linarith) hμ z
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMixMeasure α μ) := by
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
  refine (hint_id.norm.const_mul α).mono' measurable_emKernel.aestronglyMeasurable ?_
  filter_upwards [ae_pos_expMixMeasure α μ] with x hx
  have hb := emKernel_bounds hα hβ hx.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hx hb.1), abs_of_pos hx]
  exact hb.2

private lemma abs_popEMOperator_le {α β μ : ℝ} (hα : 1 < α) (hβ : 0 < β) (hμ : 0 < μ) :
    |popEMOperator α β μ| ≤ α * μ := by
  have hmem := popEMOperator_mem_Ioo hα hβ hμ
  have hpos : 0 < popEMOperator α β μ := lt_trans (by positivity) hmem.1
  rw [abs_of_pos hpos]
  nlinarith [hmem.2]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp]
  have h4 : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  rw [Real.exp_log zero_lt_two]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma eOrliczPsiNorm_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P)
    {f : ℝ → ℝ} (hf : Measurable f) :
    eOrliczPsiNorm 1 (fun ω ↦ f (X ω)) P = eOrliczPsiNorm 1 f μ := by
  rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]
  congr 1; ext c; congr 1; ext hc
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|f x| / (c : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp ((hf.norm.div_const (c : ℝ)).pow_const 1)).sub_const 1)
  have hmap :
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|f (X ω)| / (c : ℝ))) ∂P =
        ∫⁻ x, ENNReal.ofReal (psiOrlicz 1 (|f x| / (c : ℝ))) ∂μ := by
    rw [← hX.map_eq, lintegral_map' hmeas.aemeasurable hX.aemeasurable]
  rw [hmap]

private lemma centered_memOrliczPsi_one_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {μ : Measure ℝ}
    (hX : HasLaw X μ P) {f : ℝ → ℝ} (hf : Measurable f)
    (hmem : MemOrliczPsi 1 f μ) {K m : ℝ} (hnorm : psiOrliczNorm 1 f μ ≤ K) (hm : |m| ≤ K) :
    MemOrliczPsi 1 (fun ω ↦ f (X ω) - m) P ∧
      psiOrliczNorm 1 (fun ω ↦ f (X ω) - m) P ≤ 3 * K := by
  have hK_nonneg : 0 ≤ K := le_trans (abs_nonneg m) hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he_comp : eOrliczPsiNorm 1 (fun ω ↦ f (X ω)) P = eOrliczPsiNorm 1 f μ :=
    eOrliczPsiNorm_comp_of_hasLaw hX hf
  have hmem_comp : MemOrliczPsi 1 (fun ω ↦ f (X ω)) P := by
    rw [memOrliczPsi_def, he_comp]
    exact hmem
  have hnorm_comp : psiOrliczNorm 1 (fun ω ↦ f (X ω)) P ≤ K := by
    rw [psiOrliczNorm_def, he_comp, ← psiOrliczNorm_def]
    exact hnorm
  have hmem_const : MemOrliczPsi 1 (fun _ : Ω ↦ -m) P := by
    rw [memOrliczPsi_def, eOrliczPsiNorm_const zero_lt_one]
    exact ENNReal.ofReal_ne_top
  have hnorm_const : psiOrliczNorm 1 (fun _ : Ω ↦ -m) P ≤ 2 * K := by
    rw [psiOrliczNorm_const zero_lt_one, abs_neg, div_self one_ne_zero, Real.rpow_one]
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [half_lt_log_two]
  have hmeas_comp : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    (hf.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hfn : (fun ω ↦ f (X ω) - m) = (fun ω ↦ f (X ω)) + fun _ : Ω ↦ -m := by
    ext ω; simp [sub_eq_add_neg]
  rw [hfn]
  refine ⟨?_, ?_⟩
  · rw [memOrliczPsi_iff_lt_top]
    refine lt_of_le_of_lt (eOrliczPsiNorm_add_le zero_lt_one le_rfl hmeas_comp
      aestronglyMeasurable_const) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨memOrliczPsi_iff_lt_top.mp hmem_comp,
        memOrliczPsi_iff_lt_top.mp hmem_const⟩)
  · calc psiOrliczNorm 1 ((fun ω ↦ f (X ω)) + fun _ : Ω ↦ -m) P
        ≤ 2 ^ (1 / (1 : ℝ) - 1) *
            (psiOrliczNorm 1 (fun ω ↦ f (X ω)) P + psiOrliczNorm 1 (fun _ : Ω ↦ -m) P) :=
          psiOrliczNorm_add_le zero_lt_one le_rfl hmeas_comp aestronglyMeasurable_const
            hmem_comp hmem_const
      _ = psiOrliczNorm 1 (fun ω ↦ f (X ω)) P + psiOrliczNorm 1 (fun _ : Ω ↦ -m) P := by norm_num
      _ ≤ K + 2 * K := add_le_add hnorm_comp hnorm_const
      _ = 3 * K := by ring

private lemma bernstein_memOrliczPsi1_tail {n : ℕ} (hn : 1 ≤ n) {K x : ℝ} (hK : 0 < K) (hx : 0 < x)
    {Ω : Type*} [MeasurableSpace Ω] {Y : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun Y P) (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (hmem : ∀ i, MemOrliczPsi 1 (Y i) P) (hnorm : ∀ i, psiOrliczNorm 1 (Y i) P ≤ K) :
    P.real {ω | 12 * K * (Real.sqrt (x / n) + x / n) < |(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω|} ≤
      2 * Real.exp (-x) := by
  refine ProbabilityTheory.bernstein_orliczPsi1_tail hn hK hx hindep hY hmean fun i ↦ ?_
  rw [ProbabilityTheory.expPowerYoung_one, ← eOrliczPsiNorm_one_eq_eLuxemburgNorm,
    ← ENNReal.ofReal_toReal (hmem i)]
  exact ENNReal.ofReal_le_ofReal (hnorm i)

/-- **Step 3**: Pointwise sub-exponential Bernstein concentration for the
empirical EM update around the population EM operator: for $n \ge 1$, $\beta > 0$, and
$\delta \in (0, 1]$,
$$P\!\left(\left|\frac{1}{n}\sum_{i=1}^n g(X_i, \beta) - f(\beta, \beta^*)\right| >
  C_{\mathrm{II}} \alpha \beta^*
  \left(\sqrt{\frac{\log(2/\delta)}{n}} + \frac{\log(2/\delta)}{n}\right)\right) \le \delta.$$ -/
theorem term_II_pointwise_concentration {n : ℕ} (hn : 1 ≤ n) {α βstar β δ : ℝ}
    (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α βstar n X P) :
    P.real {ω | cTermII * α * βstar *
        (Real.sqrt (Real.log (2 / δ) / n) + Real.log (2 / δ) / n) <
        |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (X i ω)) - popEMOperator α β βstar|} ≤ δ := by
  have hα : 1 < α := hsamp.alpha_gt_one
  have hβstar : 0 < βstar := hsamp.beta_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (expMixMeasure α βstar) :=
    isProbabilityMeasure_expMixMeasure (by linarith) hβstar
  have h2δ_gt : 2 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hx_pos : 0 < Real.log (2 / δ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2δ_gt)
  let Y : Fin n → Ω → ℝ := fun i ω ↦ emKernel α β (X i ω) - popEMOperator α β βstar
  have hY_indep : iIndepFun Y P :=
    hsamp.indep.comp (fun _ x ↦ emKernel α β x - popEMOperator α β βstar)
      (fun _ ↦ measurable_emKernel.sub measurable_const)
  have hY_meas : ∀ i : Fin n, AEStronglyMeasurable (Y i) P := fun i ↦
    ((measurable_emKernel.sub measurable_const).comp_aemeasurable
      (hsamp.hasLaw i).aemeasurable).aestronglyMeasurable
  have hY_mean : ∀ i : Fin n, ∫ ω, Y i ω ∂P = 0 := by
    intro i
    have hint : Integrable (fun x ↦ emKernel α β x - popEMOperator α β βstar)
        (expMixMeasure α βstar) :=
      (integrable_emKernel_expMixMeasure hα hβ hβstar).sub (integrable_const _)
    have hcomp :
        ∫ ω, Y i ω ∂P =
          ∫ x, (emKernel α β x - popEMOperator α β βstar) ∂expMixMeasure α βstar := by
      simpa [Y, Function.comp_def] using
        (hsamp.hasLaw i).integral_comp hint.aestronglyMeasurable
    rw [hcomp, integral_sub (integrable_emKernel_expMixMeasure hα hβ hβstar) (integrable_const _),
      integral_const, probReal_univ, one_smul, popEMOperator_def, sub_self]
  have hpsi := psiOrliczNorm_emKernel_expMixMeasure_le (β' := β) hα hβstar hβ
  have hm_abs : |popEMOperator α β βstar| ≤ 2 * α * βstar := by
    have h1 := abs_popEMOperator_le (β := β) hα hβ hβstar
    nlinarith
  have hY_psi : ∀ i : Fin n,
      MemOrliczPsi 1 (Y i) P ∧ psiOrliczNorm 1 (Y i) P ≤ 12 * α * βstar := by
    intro i
    have hc := centered_memOrliczPsi_one_of_hasLaw (hsamp.hasLaw i) measurable_emKernel
      hpsi.1 hpsi.2 hm_abs
    exact ⟨hc.1, hc.2.trans (by nlinarith)⟩
  have hbern := bernstein_memOrliczPsi1_tail hn (by positivity : 0 < 12 * α * βstar) hx_pos
    hY_indep hY_meas hY_mean (fun i ↦ (hY_psi i).1) (fun i ↦ (hY_psi i).2)
  have hset_eq :
      {ω | cTermII * α * βstar * (Real.sqrt (Real.log (2 / δ) / n) + Real.log (2 / δ) / n) <
          |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (X i ω)) - popEMOperator α β βstar|} =
        {ω | 12 * (12 * α * βstar) * (Real.sqrt (Real.log (2 / δ) / n) + Real.log (2 / δ) / n) <
          |(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω|} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq]
    have hsum_y :
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α β (X i ω)) - popEMOperator α β βstar := by
      dsimp [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hcoeff : cTermII * α * βstar = 12 * (12 * α * βstar) := by
      rw [cTermII_def]; ring
    rw [hsum_y, hcoeff]
  have hexp_eq : 2 * Real.exp (-Real.log (2 / δ)) = δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0)]
    field_simp [hδ0.ne']
  rw [hset_eq]
  exact hbern.trans_eq hexp_eq

/-! ### Step 4: Finite-Sample Recursion and Statistical Rate -/

/-- Explicit sample-size threshold $n \ge N_0(\alpha, \beta^*, \beta_0, \gamma, T)$ ensuring
uniform positivity of all empirical EM iterates and concentration of the empirical first and second
moments in `thm_empirical_bound`. -/
def empiricalSampleThreshold (α βstar β₀ γ : ℝ) (T : ℕ) : ℝ :=
  32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 *
    (Real.log (4 * ((T : ℝ) + 2) / γ) + (Real.log (4 * ((T : ℝ) + 2) / γ)) ^ 2) *
    ((α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) + 1) ^ T

/-- Definitional expansion of `empiricalSampleThreshold`. -/
lemma empiricalSampleThreshold_def (α βstar β₀ γ : ℝ) (T : ℕ) :
    empiricalSampleThreshold α βstar β₀ γ T =
      32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 *
        (Real.log (4 * ((T : ℝ) + 2) / γ) + (Real.log (4 * ((T : ℝ) + 2) / γ)) ^ 2) *
        ((α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) + 1) ^ T := rfl

/-- Explicit prefactor $C_{\mathrm{emp}}(\alpha, \beta^*, \beta_0, T)$ multiplying
$\beta^* (\sqrt{\log(4(T+2)/\gamma)/n} + \log(4(T+2)/\gamma)/n)$ in `thm_empirical_bound` and
`cor_empirical_rate`. -/
def empiricalBoundPrefactor (α βstar β₀ : ℝ) (T : ℕ) : ℝ :=
  cTermII * α * (T : ℝ) *
    (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) * (max 4 (βstar / β₀)) ^ 2 + 1) ^ T

/-- Definitional expansion of `empiricalBoundPrefactor`. -/
lemma empiricalBoundPrefactor_def (α βstar β₀ : ℝ) (T : ℕ) :
    empiricalBoundPrefactor α βstar β₀ T =
      cTermII * α * (T : ℝ) *
        (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) * (max 4 (βstar / β₀)) ^ 2 + 1) ^ T := rfl

private lemma empiricalSampleThreshold_ge_moment_scales (α βstar β₀ γ : ℝ)
    (hα : 1 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1) {T : ℕ} (hT : 1 ≤ T) :
    576 ^ 2 * Real.log (8 / γ) ≤ empiricalSampleThreshold α βstar β₀ γ T ∧
      32768 ^ 2 * (Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2) ≤
        empiricalSampleThreshold α βstar β₀ γ T := by
  have h1 : 1 ≤ (max 1 α) ^ 2 := one_le_pow₀ (le_max_left 1 α)
  have h2 : 1 ≤ (max 1 (βstar / β₀)) ^ 2 := one_le_pow₀ (le_max_left 1 _)
  have h3 : 1 ≤ (max 1 (β₀ / βstar)) ^ 2 := one_le_pow₀ (le_max_left 1 _)
  have hbase_ge : 1 ≤ (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) + 1 := by
    have : 0 ≤ (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) := by positivity
    linarith
  have h4 : 1 ≤ ((α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) + 1) ^ T := one_le_pow₀ hbase_ge
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hlog_pos : 0 < Real.log (8 / γ) := by
    refine lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos ?_)
    rw [le_div_iff₀ hγ0]
    nlinarith
  have hlog_le : Real.log (8 / γ) ≤ Real.log (4 * ((T : ℝ) + 2) / γ) := by
    refine Real.log_le_log (div_pos (by norm_num) hγ0) ?_
    rw [div_le_div_iff₀ hγ0 hγ0]
    nlinarith
  have hpoly_le :
      Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2 ≤
        Real.log (4 * ((T : ℝ) + 2) / γ) + (Real.log (4 * ((T : ℝ) + 2) / γ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (8 / γ))]
  have h123 :
      1 ≤ (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 := by
    have h12 : 1 ≤ (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 := by
      simpa only [one_mul] using mul_le_mul h1 h2 zero_le_one (sq_nonneg _)
    simpa only [one_mul] using mul_le_mul h12 h3 zero_le_one (by linarith)
  have hprod_nonneg :
      0 ≤ 32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 := by
    have h32 : (0 : ℝ) ≤ 32768 ^ 2 := sq_nonneg _
    have := mul_nonneg h32 (zero_le_one.trans h123)
    linarith [show 32768 ^ 2 * ((max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 *
      (max 1 (β₀ / βstar)) ^ 2) =
      32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 by ring]
  have hprod_ge :
      32768 ^ 2 ≤
        32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2 := by
    nlinarith [sq_nonneg (32768 : ℝ)]
  have hthresh_ge :
      32768 ^ 2 * (Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2) ≤
        empiricalSampleThreshold α βstar β₀ γ T := by
    rw [empiricalSampleThreshold_def]
    have hstep1 :
        32768 ^ 2 * (Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2) ≤
          (32768 ^ 2 * (max 1 α) ^ 2 * (max 1 (βstar / β₀)) ^ 2 * (max 1 (β₀ / βstar)) ^ 2) *
            (Real.log (4 * ((T : ℝ) + 2) / γ) + (Real.log (4 * ((T : ℝ) + 2) / γ)) ^ 2) :=
      mul_le_mul hprod_ge hpoly_le (by positivity) hprod_nonneg
    exact hstep1.trans (le_mul_of_one_le_right
      (mul_nonneg hprod_nonneg (add_nonneg (hlog_pos.le.trans hlog_le) (sq_nonneg _))) h4)
  refine ⟨?_, hthresh_ge⟩
  have h576 :
      576 ^ 2 * Real.log (8 / γ) ≤ 32768 ^ 2 * (Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2) := by
    nlinarith [sq_nonneg (Real.log (8 / γ))]
  exact h576.trans hthresh_ge

private lemma event_first_moment_lower_tail_le {n : ℕ} (hn : 1 ≤ n) {α βstar γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hn_ge : 576 ^ 2 * Real.log (8 / γ) ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α βstar n X P) :
    P.real {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω < (α + 1) * βstar / (4 * α)} ≤ γ / 4 := by
  have hα : 1 < α := hsamp.alpha_gt_one
  have hβstar : 0 < βstar := hsamp.beta_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (expMixMeasure α βstar) :=
    isProbabilityMeasure_expMixMeasure (by linarith) hβstar
  set δ₁ : ℝ := Real.log (8 / γ)
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos ?_)
    rw [le_div_iff₀ hγ0]
    nlinarith
  set μ₁ : ℝ := (α + 1) * βstar / (2 * α)
  let Z : Fin n → Ω → ℝ := fun i ω ↦ X i ω - μ₁
  have hZ_indep : iIndepFun Z P :=
    hsamp.indep.comp (fun _ x ↦ x - μ₁) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_meas : ∀ i : Fin n, AEStronglyMeasurable (Z i) P := fun i ↦
    ((measurable_id.sub measurable_const).comp_aemeasurable
      (hsamp.hasLaw i).aemeasurable).aestronglyMeasurable
  have hZ_mean : ∀ i : Fin n, ∫ ω, Z i ω ∂P = 0 := by
    intro i
    have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α βstar z :=
      fun z _ ↦ expMixRates_pos (by linarith) hβstar z
    have hint_id : Integrable (fun x : ℝ ↦ x) (expMixMeasure α βstar) := by
      rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
      intro z _
      simpa using TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 1
    have hcomp : ∫ ω, Z i ω ∂P = ∫ x, (x - μ₁) ∂expMixMeasure α βstar := by
      simpa [Z, Function.comp_def] using
        (hsamp.hasLaw i).integral_comp (hint_id.sub (integrable_const μ₁)).aestronglyMeasurable
    rw [hcomp, integral_sub hint_id (integrable_const μ₁), integral_const, probReal_univ,
      one_smul, integral_id_expMixMeasure (by linarith) hβstar, sub_self]
  have hid_psi := psiOrliczNorm_id_expMixMeasure_le hα hβstar
  have hμ₁_abs : |μ₁| ≤ 2 * βstar := by
    dsimp [μ₁]
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have hZ_psi : ∀ i : Fin n,
      MemOrliczPsi 1 (Z i) P ∧ psiOrliczNorm 1 (Z i) P ≤ 6 * βstar := by
    intro i
    have hc := centered_memOrliczPsi_one_of_hasLaw (hsamp.hasLaw i) measurable_id
      hid_psi.1 hid_psi.2 hμ₁_abs
    exact ⟨hc.1, hc.2.trans (by nlinarith)⟩
  have hbern := bernstein_memOrliczPsi1_tail hn (by positivity : 0 < 6 * βstar) hδ₁_pos
    hZ_indep hZ_meas hZ_mean (fun i ↦ (hZ_psi i).1) (fun i ↦ (hZ_psi i).2)
  have hratio_le : δ₁ / (n : ℝ) ≤ (1 / 576) ^ 2 := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hsqrt_le : Real.sqrt (δ₁ / (n : ℝ)) ≤ 1 / 576 := by
    calc Real.sqrt (δ₁ / (n : ℝ)) ≤ Real.sqrt ((1 / 576) ^ 2) := Real.sqrt_le_sqrt hratio_le
      _ = 1 / 576 := Real.sqrt_sq (by norm_num)
  have herr_le :
      12 * (6 * βstar) * (Real.sqrt (δ₁ / (n : ℝ)) + δ₁ / (n : ℝ)) ≤
        (α + 1) * βstar / (4 * α) := by
    have hsum_le : Real.sqrt (δ₁ / (n : ℝ)) + δ₁ / (n : ℝ) ≤ 2 / 576 := by
      nlinarith
    have hcoeff :
        12 * (6 * βstar) * (Real.sqrt (δ₁ / (n : ℝ)) + δ₁ / (n : ℝ)) ≤ (1 / 4) * βstar := by
      nlinarith
    have hlower : (1 / 4) * βstar ≤ (α + 1) * βstar / (4 * α) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsub :
      {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω < (α + 1) * βstar / (4 * α)} ⊆
        {ω | 12 * (6 * βstar) * (Real.sqrt (δ₁ / (n : ℝ)) + δ₁ / (n : ℝ)) <
          |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω|} := by
    intro ω hω
    have hω' : (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω < (α + 1) * βstar / (4 * α) := hω
    have hsum_z : (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω = ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) - μ₁ := by
      dsimp [Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hμ₁_eq : μ₁ - (α + 1) * βstar / (4 * α) = (α + 1) * βstar / (4 * α) := by
      dsimp [μ₁]; ring
    have hneg : (α + 1) * βstar / (4 * α) < μ₁ - (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := by linarith
    have habs_ge : μ₁ - (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| := by
      rw [hsum_z]
      linarith [neg_le_abs (((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) - μ₁)]
    exact lt_of_le_of_lt herr_le (lt_of_lt_of_le hneg habs_ge)
  have hexp_eq : 2 * Real.exp (-δ₁) = γ / 4 := by
    dsimp [δ₁]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hγ0)]
    field_simp [hγ0.ne']
    ring
  exact (measureReal_mono hsub).trans (hbern.trans_eq hexp_eq)

private lemma event_second_moment_upper_tail_le {n : ℕ} (hn : 1 ≤ n) {α βstar γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hn_ge : 32768 ^ 2 * (Real.log (8 / γ) + (Real.log (8 / γ)) ^ 2) ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α βstar n X P) :
    P.real {ω | 2 * βstar ^ 2 * (1 + α⁻¹ ^ 2) <
        (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2} ≤ γ / 4 := by
  have hα : 1 < α := hsamp.alpha_gt_one
  have hβstar : 0 < βstar := hsamp.beta_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set δ₂ : ℝ := Real.log (8 / γ)
  have hδ₂_pos : 0 < δ₂ := by
    refine lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos ?_)
    rw [le_div_iff₀ hγ0]
    nlinarith
  have hconc := lem_moment_concentration hn hβstar hα hδ₂_pos hsamp
  have hmax_eq : max 1 (α⁻¹ ^ 2) = 1 := by
    refine max_eq_left ?_
    have h1 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.le
    nlinarith
  have hratio1 : δ₂ / (n : ℝ) ≤ (1 / 32768) ^ 2 := by
    rw [div_le_iff₀ hn_pos]
    nlinarith [sq_nonneg δ₂]
  have hratio2 : δ₂ ^ 2 / (n : ℝ) ≤ 1 / 32768 := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hsqrt_le : Real.sqrt (δ₂ / (n : ℝ)) ≤ 1 / 32768 := by
    calc Real.sqrt (δ₂ / (n : ℝ)) ≤ Real.sqrt ((1 / 32768) ^ 2) := Real.sqrt_le_sqrt hratio1
      _ = 1 / 32768 := Real.sqrt_sq (by norm_num)
  have herr_le :
      cMom * βstar ^ 2 * max 1 (α⁻¹ ^ 2) * (Real.sqrt (δ₂ / (n : ℝ)) + δ₂ ^ 2 / (n : ℝ)) ≤
        βstar ^ 2 * (1 + α⁻¹ ^ 2) := by
    rw [cMom_def, hmax_eq, mul_one]
    have hsum_le : Real.sqrt (δ₂ / (n : ℝ)) + δ₂ ^ 2 / (n : ℝ) ≤ 1 / 16384 := by linarith
    have h1 : 16384 * βstar ^ 2 * (Real.sqrt (δ₂ / (n : ℝ)) + δ₂ ^ 2 / (n : ℝ)) ≤ βstar ^ 2 := by
      nlinarith [sq_nonneg βstar]
    nlinarith [sq_nonneg βstar, sq_nonneg α⁻¹]
  have hsub :
      {ω | 2 * βstar ^ 2 * (1 + α⁻¹ ^ 2) < (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2} ⊆
        {ω | cMom * βstar ^ 2 * max 1 (α⁻¹ ^ 2) * (Real.sqrt (δ₂ / (n : ℝ)) + δ₂ ^ 2 / (n : ℝ)) <
          |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - ∫ x, x ^ 2 ∂expMixMeasure α βstar|} := by
    intro ω hω
    have hω' : 2 * βstar ^ 2 * (1 + α⁻¹ ^ 2) < (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 := hω
    rw [integral_sq_expMixMeasure (by linarith) hβstar]
    have hdiff_gt :
        βstar ^ 2 * (1 + α⁻¹ ^ 2) <
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - βstar ^ 2 * (1 + α⁻¹ ^ 2) := by linarith
    exact lt_of_le_of_lt herr_le (lt_of_lt_of_le hdiff_gt (le_abs_self _))
  have hexp_eq : 2 * Real.exp (-δ₂) = γ / 4 := by
    dsimp [δ₂]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hγ0)]
    field_simp [hγ0.ne']
    ring
  exact (measureReal_mono hsub).trans (hconc.trans_eq hexp_eq)

private lemma empiricalEMIterate_ge_min_of_good {n : ℕ} (hn : 1 ≤ n) {α βstar β₀ : ℝ}
    (hα : 1 < α) (hβstar : 0 < βstar) (hβ₀ : 0 < β₀) {x : Fin n → ℝ}
    (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_mean : (α + 1) * βstar / (4 * α) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, x i) (t : ℕ) :
    min β₀ (βstar / 4) ≤ empiricalEMIterate α x β₀ t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : 0 < min β₀ (βstar / 4) := lt_min hβ₀ (by positivity)
  have hmean_ge : βstar / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
    have h1 : βstar / 4 ≤ (α + 1) * βstar / (4 * α) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  induction t with
  | zero =>
    rw [empiricalEMIterate_zero]
    exact min_le_left _ _
  | succ t ih =>
    rw [empiricalEMIterate_succ, empiricalEMStep_def]
    have hβt_pos : 0 < empiricalEMIterate α x β₀ t := lt_of_lt_of_le hb_pos ih
    have hsum_ge : ∑ i : Fin n, x i ≤ ∑ i : Fin n, emKernel α (empiricalEMIterate α x β₀ t) (x i) :=
      Finset.sum_le_sum fun i _ ↦ (emKernel_bounds hα hβt_pos (hx_pos i).le).1
    have hstep_ge :
        (n : ℝ)⁻¹ * ∑ i : Fin n, x i ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α (empiricalEMIterate α x β₀ t) (x i) :=
      mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
    exact (min_le_right _ _).trans (hmean_ge.trans hstep_ge)

private lemma popEMIterate_ge_min {α βstar β₀ : ℝ} (hα : 1 < α) (hβstar : 0 < βstar) (hβ₀ : 0 < β₀)
    (t : ℕ) :
    min β₀ (βstar / 4) ≤ popEMIterate α βstar β₀ t := by
  induction t with
  | zero =>
    rw [popEMIterate_zero]
    exact min_le_left _ _
  | succ t _ =>
    rw [popEMIterate_succ]
    have hmem := popEMOperator_mem_Ioo hα (popEMIterate_pos hα hβstar hβ₀ t) hβstar
    have h1 : βstar / 4 ≤ (α + 1) * βstar / (2 * α) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (min_le_right _ _).trans (h1.trans hmem.1.le)

private lemma inv_min_sq_mul_sq_le {βstar β₀ : ℝ} (hβstar : 0 < βstar) (hβ₀ : 0 < β₀) :
    βstar ^ 2 / (min β₀ (βstar / 4)) ^ 2 ≤ (max 4 (βstar / β₀)) ^ 2 := by
  set b : ℝ := min β₀ (βstar / 4)
  set M : ℝ := max 4 (βstar / β₀)
  have hb_pos : 0 < b := by
    dsimp [b]
    exact lt_min hβ₀ (by positivity)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
  have hβ_le : βstar ≤ b * M := by
    dsimp [b]
    rcases le_total β₀ (βstar / 4) with hle | hle
    · rw [min_eq_left hle]
      have h1 : βstar / β₀ ≤ M := le_max_right 4 (βstar / β₀)
      calc βstar = β₀ * (βstar / β₀) := by field_simp [hβ₀.ne']
        _ ≤ β₀ * M := mul_le_mul_of_nonneg_left h1 hβ₀.le
    · rw [min_eq_right hle]
      have h1 : (4 : ℝ) ≤ M := le_max_left 4 (βstar / β₀)
      nlinarith
  have hsq : βstar ^ 2 ≤ b ^ 2 * M ^ 2 := by
    calc βstar ^ 2 ≤ (b * M) ^ 2 := pow_le_pow_left₀ hβstar.le hβ_le 2
      _ = b ^ 2 * M ^ 2 := by ring
  rw [div_le_iff₀ (sq_pos_of_pos hb_pos)]
  linarith

/-- **Theorem**: For $n \ge 1$, $\alpha > 1$, $\beta^* > 0$,
$\beta_0 > 0$, $\gamma \in (0, 1)$, and $T \ge 1$, whenever the sample size satisfies
$n \ge N_0(\alpha, \beta^*, \beta_0, \gamma, T)$, with probability at least $1 - \gamma$ every
empirical EM iterate $t \le T$ satisfies
$$|\hat{\beta}_t - \beta_t| \le C_{\mathrm{emp}}(\alpha, \beta^*, \beta_0, T)\,\beta^*
  \left(\sqrt{\frac{\log(4(T + 2)/\gamma)}{n}} + \frac{\log(4(T + 2)/\gamma)}{n}\right).$$ -/
theorem thm_empirical_bound {n : ℕ} (hn : 1 ≤ n) {α βstar β₀ γ : ℝ}
    (hβ₀ : 0 < β₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (T : ℕ) (hT : 1 ≤ T)
    (hn_thresh : empiricalSampleThreshold α βstar β₀ γ T ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α βstar n X P) :
    P.real {ω | ∃ t ≤ T, empiricalBoundPrefactor α βstar β₀ T * βstar *
        (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
          Real.log (4 * ((T : ℝ) + 2) / γ) / n) <
        |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t|} ≤ γ := by
  have hα : 1 < α := hsamp.alpha_gt_one
  have hβstar : 0 < βstar := hsamp.beta_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hscales := empiricalSampleThreshold_ge_moment_scales α βstar β₀ γ hα hγ0 hγ1 hT
  set E₀ : Set Ω := ⋃ i : Fin n, {ω | ¬ (0 < X i ω)}
  set E₁ : Set Ω := {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω < (α + 1) * βstar / (4 * α)}
  set E₂ : Set Ω :=
    {ω | 2 * βstar ^ 2 * (1 + α⁻¹ ^ 2) < (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2}
  set δ₃ : ℝ := γ / (2 * (T : ℝ))
  have hδ₃_pos : 0 < δ₃ := by dsimp [δ₃]; positivity
  have hδ₃_le1 : δ₃ ≤ 1 := by
    dsimp [δ₃]
    rw [div_le_one (by positivity)]
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    nlinarith
  let E₃_step : ℕ → Set Ω := fun t ↦
    {ω | cTermII * α * βstar * (Real.sqrt (Real.log (2 / δ₃) / n) + Real.log (2 / δ₃) / n) <
      |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α (popEMIterate α βstar β₀ t) (X i ω)) -
        popEMOperator α (popEMIterate α βstar β₀ t) βstar|}
  set E₃ : Set Ω := ⋃ t ∈ Finset.range T, E₃_step t
  have hE₀ : P.real E₀ = 0 := by
    have hzero : ∀ i : Fin n, P.real {ω | ¬ (0 < X i ω)} = 0 := by
      intro i
      have hae : ∀ᵐ ω ∂P, 0 < X i ω :=
        ae_of_ae_map (hsamp.hasLaw i).aemeasurable
          (by rw [(hsamp.hasLaw i).map_eq]; exact ae_pos_expMixMeasure α βstar)
      have hnull : P {ω | ¬ (0 < X i ω)} = 0 := ae_iff.mp hae
      simp only [measureReal_def, hnull, ENNReal.toReal_zero]
    refine le_antisymm ?_ measureReal_nonneg
    calc P.real E₀ ≤ ∑ i : Fin n, P.real {ω | ¬ (0 < X i ω)} := measureReal_iUnion_fintype_le _
      _ = 0 := by simp only [hzero, Finset.sum_const_zero]
  have hE₁ : P.real E₁ ≤ γ / 4 :=
    event_first_moment_lower_tail_le hn hγ0 hγ1 (hscales.1.trans hn_thresh) hsamp
  have hE₂ : P.real E₂ ≤ γ / 4 :=
    event_second_moment_upper_tail_le hn hγ0 hγ1 (hscales.2.trans hn_thresh) hsamp
  have hE₃ : P.real E₃ ≤ γ / 2 := by
    have hstep_le : ∀ t ∈ Finset.range T, P.real (E₃_step t) ≤ δ₃ := fun t _ ↦
      term_II_pointwise_concentration hn (popEMIterate_pos hα hβstar hβ₀ t) hδ₃_pos hδ₃_le1 hsamp
    calc P.real E₃ ≤ ∑ t ∈ Finset.range T, P.real (E₃_step t) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range T, δ₃ := Finset.sum_le_sum hstep_le
      _ = (T : ℝ) * δ₃ := by simp
      _ = γ / 2 := by
          dsimp [δ₃]
          field_simp [hT_pos.ne']
  set L_lip : ℝ := 2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2) * (max 4 (βstar / β₀)) ^ 2
  have hL_nonneg : 0 ≤ L_lip := by dsimp [L_lip]; positivity
  set err_II : ℝ :=
    cTermII * α * βstar *
      (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
        Real.log (4 * ((T : ℝ) + 2) / γ) / n)
  have herr_nonneg : 0 ≤ err_II := by
    dsimp [err_II, cTermII]
    have hlog_nn : 0 ≤ Real.log (4 * ((T : ℝ) + 2) / γ) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hγ0]
      nlinarith [hT_pos]
    exact mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hlog_nn hn_pos.le))
  have herr_δ₃_le :
      cTermII * α * βstar * (Real.sqrt (Real.log (2 / δ₃) / n) + Real.log (2 / δ₃) / n) ≤
        err_II := by
    have hratio : 2 / δ₃ ≤ 4 * ((T : ℝ) + 2) / γ := by
      dsimp [δ₃]
      have hrew : 2 / (γ / (2 * (T : ℝ))) = 4 * (T : ℝ) / γ := by
        field_simp [hγ0.ne', hT_pos.ne']
        norm_num
      rw [hrew, div_le_div_iff₀ hγ0 hγ0]
      nlinarith
    have hlog_le : Real.log (2 / δ₃) ≤ Real.log (4 * ((T : ℝ) + 2) / γ) :=
      Real.log_le_log (div_pos zero_lt_two hδ₃_pos) hratio
    have hsqrt_le :
        Real.sqrt (Real.log (2 / δ₃) / n) ≤ Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_le hn_pos.le)
    have hdiv_le : Real.log (2 / δ₃) / n ≤ Real.log (4 * ((T : ℝ) + 2) / γ) / n :=
      div_le_div_of_nonneg_right hlog_le hn_pos.le
    dsimp [err_II, cTermII]
    exact mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hdiv_le) (by positivity)
  have hsub :
      {ω | ∃ t ≤ T, empiricalBoundPrefactor α βstar β₀ T * βstar *
          (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
            Real.log (4 * ((T : ℝ) + 2) / γ) / n) <
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t|} ⊆
        E₀ ∪ (E₁ ∪ (E₂ ∪ E₃)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot₀, hnot₁, hnot₂, hnot₃⟩
    have hx_pos : ∀ i : Fin n, 0 < X i ω := by
      intro i
      by_contra hle
      exact hnot₀ (Set.mem_iUnion.mpr ⟨i, hle⟩)
    have hx_mean : (α + 1) * βstar / (4 * α) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω :=
      not_lt.mp hnot₁
    have hx_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 ≤ 2 * βstar ^ 2 * (1 + α⁻¹ ^ 2) :=
      not_lt.mp hnot₂
    set b : ℝ := min β₀ (βstar / 4)
    have hb_pos : 0 < b := lt_min hβ₀ (by positivity)
    have hlip_const :
        ((α - 1) ^ 2 * α / b ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) ≤ L_lip := by
      have h1 :
          ((α - 1) ^ 2 * α / b ^ 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) ≤
            ((α - 1) ^ 2 * α / b ^ 2) * (2 * βstar ^ 2 * (1 + α⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left hx_sq (by positivity)
      have h2 :
          ((α - 1) ^ 2 * α / b ^ 2) * (2 * βstar ^ 2 * (1 + α⁻¹ ^ 2)) =
            (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2)) * (βstar ^ 2 / b ^ 2) := by ring
      have h3 :
          (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2)) * (βstar ^ 2 / b ^ 2) ≤
            (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2)) * (max 4 (βstar / β₀)) ^ 2 :=
        mul_le_mul_of_nonneg_left (inv_min_sq_mul_sq_le hβstar hβ₀) (by positivity)
      linarith [show (2 * (α - 1) ^ 2 * α * (1 + α⁻¹ ^ 2)) * (max 4 (βstar / β₀)) ^ 2 = L_lip from
        rfl]
    have hrec_ind : ∀ t ≤ T,
        |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t| ≤
          (∑ k ∈ Finset.range t, L_lip ^ k) * err_II := by
      intro t
      induction t with
      | zero =>
        intro _
        simp
      | succ t ih =>
        intro htT
        have ht_lt : t < T := Nat.lt_of_succ_le htT
        have hβhat_ge : b ≤ empiricalEMIterate α (fun i ↦ X i ω) β₀ t :=
          empiricalEMIterate_ge_min_of_good hn hα hβstar hβ₀ hx_pos hx_mean t
        have hβpop_ge : b ≤ popEMIterate α βstar β₀ t :=
          popEMIterate_ge_min hα hβstar hβ₀ t
        have h_termII_le :
            |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α (popEMIterate α βstar β₀ t) (X i ω)) -
              popEMOperator α (popEMIterate α βstar β₀ t) βstar| ≤ err_II := by
          have hnot_t : ω ∉ E₃_step t := fun hmem ↦
            hnot₃ (Set.mem_biUnion (Finset.mem_range.mpr ht_lt) hmem)
          exact (not_lt.mp hnot_t).trans herr_δ₃_le
        have h_termI_le :
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              |emKernel α (empiricalEMIterate α (fun i ↦ X i ω) β₀ t) (X i ω) -
                emKernel α (popEMIterate α βstar β₀ t) (X i ω)| ≤
              L_lip * |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t| := by
          have h1 := term_I_bound hn hα hb_pos hβhat_ge hβpop_ge (fun i ↦ X i ω)
            (fun i ↦ (hx_pos i).le)
          exact h1.trans (mul_le_mul_of_nonneg_right hlip_const (abs_nonneg _))
        rw [empiricalEMIterate_succ, popEMIterate_succ]
        have hstep1 := emKernel_diff_decomp hn α (fun i ↦ X i ω)
          (empiricalEMIterate α (fun i ↦ X i ω) β₀ t) (popEMIterate α βstar β₀ t) βstar
        have hih := ih ht_lt.le
        have hsum_succ :
            L_lip * ((∑ k ∈ Finset.range t, L_lip ^ k) * err_II) + err_II =
              (∑ k ∈ Finset.range (t + 1), L_lip ^ k) * err_II := by
          rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul, ← mul_assoc, Finset.mul_sum]
          have hpow :
              ∑ x ∈ Finset.range t, L_lip * L_lip ^ x = ∑ x ∈ Finset.range t, L_lip ^ (x + 1) :=
            Finset.sum_congr rfl fun k _ ↦ (pow_succ' L_lip k).symm
          rw [hpow]
        calc |empiricalEMStep α (fun i ↦ X i ω) (empiricalEMIterate α (fun i ↦ X i ω) β₀ t) -
                popEMOperator α (popEMIterate α βstar β₀ t) βstar|
            ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n,
                |emKernel α (empiricalEMIterate α (fun i ↦ X i ω) β₀ t) (X i ω) -
                  emKernel α (popEMIterate α βstar β₀ t) (X i ω)|) +
              |((n : ℝ)⁻¹ * ∑ i : Fin n, emKernel α (popEMIterate α βstar β₀ t) (X i ω)) -
                popEMOperator α (popEMIterate α βstar β₀ t) βstar| := hstep1
          _ ≤ L_lip * |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t| +
                err_II := add_le_add h_termI_le h_termII_le
          _ ≤ L_lip * ((∑ k ∈ Finset.range t, L_lip ^ k) * err_II) + err_II :=
                add_le_add (mul_le_mul_of_nonneg_left hih hL_nonneg) le_rfl
          _ = (∑ k ∈ Finset.range (t + 1), L_lip ^ k) * err_II := hsum_succ
    rcases hω with ⟨t, htT, hgt⟩
    have hgeom_le : ∑ k ∈ Finset.range t, L_lip ^ k ≤ (T : ℝ) * (L_lip + 1) ^ T := by
      have hterm : ∀ k ∈ Finset.range t, L_lip ^ k ≤ (L_lip + 1) ^ T := by
        intro k hk
        have hkT : k ≤ T := (Finset.mem_range.mp hk).le.trans htT
        calc L_lip ^ k ≤ (L_lip + 1) ^ k := pow_le_pow_left₀ hL_nonneg (by linarith) k
          _ ≤ (L_lip + 1) ^ T := pow_le_pow_right₀ (by linarith) hkT
      calc ∑ k ∈ Finset.range t, L_lip ^ k
          ≤ ∑ _k ∈ Finset.range t, (L_lip + 1) ^ T := Finset.sum_le_sum hterm
        _ = (t : ℝ) * (L_lip + 1) ^ T := by simp
        _ ≤ (T : ℝ) * (L_lip + 1) ^ T :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htT) (by positivity)
    have hpref_eq :
        empiricalBoundPrefactor α βstar β₀ T * βstar *
            (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
              Real.log (4 * ((T : ℝ) + 2) / γ) / n) =
          ((T : ℝ) * (L_lip + 1) ^ T) * err_II := by
      rw [empiricalBoundPrefactor_def]
      dsimp [L_lip, err_II]
      ring
    have hfinal :
        |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t| ≤
          empiricalBoundPrefactor α βstar β₀ T * βstar *
            (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
              Real.log (4 * ((T : ℝ) + 2) / γ) / n) := by
      rw [hpref_eq]
      exact (hrec_ind t htT).trans (mul_le_mul_of_nonneg_right hgeom_le herr_nonneg)
    exact not_lt.mpr hfinal hgt
  calc P.real {ω | ∃ t ≤ T, empiricalBoundPrefactor α βstar β₀ T * βstar *
          (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
            Real.log (4 * ((T : ℝ) + 2) / γ) / n) <
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t|}
      ≤ P.real (E₀ ∪ (E₁ ∪ (E₂ ∪ E₃))) := measureReal_mono hsub
    _ ≤ P.real E₀ + P.real (E₁ ∪ (E₂ ∪ E₃)) := measureReal_union_le _ _
    _ ≤ P.real E₀ + (P.real E₁ + P.real (E₂ ∪ E₃)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ P.real E₀ + (P.real E₁ + (P.real E₂ + P.real E₃)) :=
        add_le_add le_rfl (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 0 + (γ / 4 + (γ / 4 + γ / 2)) := by linarith
    _ = γ := by ring

/-- **Corollary**: Under the hypotheses of `thm_empirical_bound`
together with $\alpha < \alpha_{\max}$, for every $\varepsilon > 0$ and every iteration index
$t \le T$ satisfying
$$t \ge \frac{\log(|\beta_0 - \beta^*| / \varepsilon)}{\log((1 - \kappa_\alpha)^{-1})},$$
the statistical error $|\hat{\beta}_t - \beta^*|$ exceeds the sum of the finite-sample estimation
bound and $\varepsilon$ with probability at most $\gamma$. -/
theorem cor_empirical_rate {n : ℕ} (hn : 1 ≤ n) {α βstar β₀ γ ε : ℝ}
    (hα_max : α < alphaMax) (hβ₀ : 0 < β₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (T t : ℕ) (hT : 1 ≤ T) (htT : t ≤ T)
    (ht_iter : Real.log (|β₀ - βstar| / ε) / Real.log ((1 - kappaAlpha α)⁻¹) ≤ t)
    (hn_thresh : empiricalSampleThreshold α βstar β₀ γ T ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α βstar n X P) :
    P.real {ω | empiricalBoundPrefactor α βstar β₀ T * βstar *
        (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
          Real.log (4 * ((T : ℝ) + 2) / γ) / n) + ε <
        |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - βstar|} ≤ γ := by
  have hpop : |popEMIterate α βstar β₀ t - βstar| ≤ ε :=
    cor_pop_conv hsamp.alpha_gt_one hα_max hsamp.beta_pos hβ₀ hε t ht_iter
  have hsub :
      {ω | empiricalBoundPrefactor α βstar β₀ T * βstar *
          (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
            Real.log (4 * ((T : ℝ) + 2) / γ) / n) + ε <
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - βstar|} ⊆
        {ω | ∃ k ≤ T, empiricalBoundPrefactor α βstar β₀ T * βstar *
          (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
            Real.log (4 * ((T : ℝ) + 2) / γ) / n) <
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ k - popEMIterate α βstar β₀ k|} := by
    intro ω hω
    have hω' :
        empiricalBoundPrefactor α βstar β₀ T * βstar *
            (Real.sqrt (Real.log (4 * ((T : ℝ) + 2) / γ) / n) +
              Real.log (4 * ((T : ℝ) + 2) / γ) / n) + ε <
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - βstar| := hω
    have htri :
        |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - βstar| ≤
          |empiricalEMIterate α (fun i ↦ X i ω) β₀ t - popEMIterate α βstar β₀ t| +
            |popEMIterate α βstar β₀ t - βstar| :=
      abs_sub_le _ _ _
    exact ⟨t, htT, by linarith⟩
  exact (measureReal_mono hsub).trans
    (thm_empirical_bound hn hβ₀ hγ0 hγ1 T hT hn_thresh hsamp)

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain non-vacuity witness**: for $\alpha = 2 \in (1, \alpha_{\max})$, $\beta^* = 1$,
$\beta_0 = 1/2$, $\gamma = 1/10$, $\varepsilon = 1/10$, and $T = 5$, the product probability space
$(\mathbb{R}^n, P_{\beta^*}^{\otimes n})$ with $n = \lceil N_0 \rceil + 1$ jointly satisfies every
hypothesis of `thm_empirical_bound` and `cor_empirical_rate`. -/
theorem exists_intended_domain_em_witness :
    ∃ (n : ℕ) (P : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure P),
      IsExpMixSample 2 1 n (fun i ω ↦ ω i) P ∧
      (1 : ℝ) < 2 ∧ (2 : ℝ) < alphaMax ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < (1 / 2 : ℝ) ∧
      1 ≤ n ∧
      empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5 ≤ n ∧
      Real.log (|(1 / 2 : ℝ) - 1| / (1 / 10)) / Real.log ((1 - kappaAlpha 2)⁻¹) ≤ (5 : ℕ) := by
  let n : ℕ := Nat.ceil (empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5) + 1
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ expMixMeasure 2 1)
  let _ : IsProbabilityMeasure (expMixMeasure 2 1) :=
    isProbabilityMeasure_expMixMeasure (by norm_num) (by norm_num)
  have hprob_P : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  have hsamp : IsExpMixSample 2 1 n (fun i ω ↦ ω i) P :=
    { beta_pos := by norm_num
      alpha_gt_one := by norm_num
      indep := by
        dsimp only [P]
        exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
      hasLaw := fun i ↦
        { aemeasurable := (measurable_pi_apply i).aemeasurable
          map_eq := by
            dsimp only [P]
            simpa [Function.eval] using
              Measure.pi_map_eval (μ := fun _ : Fin n ↦ expMixMeasure 2 1) i } }
  have hα_max : (2 : ℝ) < alphaMax := lt_trans (by norm_num : (2 : ℝ) < 11) eleven_lt_alphaMax
  have hn1 : 1 ≤ n := by omega
  have hthresh : empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5 ≤ n := by
    have hceil : empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5 ≤
        (Nat.ceil (empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (empiricalSampleThreshold 2 1 (1 / 2) (1 / 10) 5) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ 1)
    exact hceil.trans hcast
  have hiter : Real.log (|(1 / 2 : ℝ) - 1| / (1 / 10)) / Real.log ((1 - kappaAlpha 2)⁻¹) ≤
      (5 : ℕ) := by
    have hkap_pos : 0 < kappaAlpha 2 := kappaAlpha_pos_of_mem_Ioo (by norm_num) hα_max
    have hkap_lt1 : kappaAlpha 2 < 1 := kappaAlpha_lt_one (by norm_num)
    have hρ_pos : 0 < 1 - kappaAlpha 2 := sub_pos.mpr hkap_lt1
    have hkap_gt_half : (1 / 2 : ℝ) < kappaAlpha 2 := by
      rw [kappaAlpha_def]
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hdiv : 3 / Real.exp 1 < 3 / 2.7182818283 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      linarith
    have hinv_gt2 : (2 : ℝ) < (1 - kappaAlpha 2)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hρ_pos]
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_inv_gt : Real.log 2 < Real.log ((1 - kappaAlpha 2)⁻¹) :=
      Real.log_lt_log two_pos hinv_gt2
    have hnum_eq : |(1 / 2 : ℝ) - 1| / (1 / 10) = 5 := by norm_num
    rw [hnum_eq, div_le_iff₀ (hlog2_pos.trans hlog_inv_gt)]
    have hlog5_le : Real.log 5 ≤ 5 * Real.log 2 := by
      have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      calc Real.log 5 ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) := Real.log_le_log (by norm_num) h5
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
    nlinarith
  exact ⟨n, P, hprob_P, hsamp, by norm_num, hα_max, by norm_num, by norm_num, hn1, hthresh, hiter⟩

end Papers.arxiv_2606_28053
