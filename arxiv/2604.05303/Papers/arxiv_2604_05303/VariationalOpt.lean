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

public import Papers.arxiv_2604_05303.SingleStep
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Variational Optimization and General-Measure-Space Theorem 1 for Jeffreys Distillation

This module formalizes the pointwise variational calculus, measure-level strict convexity,
Euler–Lagrange characterization, and general-measure-space global optimization theorem
(Theorem 1, `\label{theorem: correct}`) from Section III.B of *Jeffreys Flow: Robust Boltzmann
Generators for Rare Event Sampling via Parallel Tempering Distillation* (`arXiv:2604.05303v1`),
using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.05303».jeffreysRawDensityIntegrand`,
  `Papers.«arxiv-2604.05303».jeffreysDensityIntegrand`,
  `Papers.«arxiv-2604.05303».jeffreysEulerLagrangeLHS`,
  `Papers.«arxiv-2604.05303».hasDerivAt_jeffreysRawDensityIntegrand`,
  `Papers.«arxiv-2604.05303».hasDerivAt_deriv_jeffreysRawDensityIntegrand`,
  `Papers.«arxiv-2604.05303».secondDeriv_jeffreysRawDensityIntegrand_pos`,
  `Papers.«arxiv-2604.05303».strictConvexOn_jeffreysRawDensityIntegrand`: pointwise first and
  second functional derivatives, Bregman supporting-hyperplane inequalities, and strict convexity
  on $(0, \infty)$.
- `Papers.«arxiv-2604.05303».existsUnique_pos_jeffreysEulerLagrangeLHS_eq`,
  `Papers.«arxiv-2604.05303».jeffreysOptimalPointDensity`,
  `Papers.«arxiv-2604.05303».monotoneOn_jeffreysOptimalPointDensity_m₁`,
  `Papers.«arxiv-2604.05303».measurable_jeffreysOptimalPointDensity_comp`,
  `Papers.«arxiv-2604.05303».exp_div_le_jeffreysOptimalPointDensity`,
  `Papers.«arxiv-2604.05303».jeffreysOptimalPointDensity_le_exp_add`,
  `Papers.«arxiv-2604.05303».existsUnique_eulerLagrange_probDensity`,
  `Papers.«arxiv-2604.05303».existsUnique_eulerLagrange_normalizingConstant`: pointwise inverse
  solution of the Euler–Lagrange equation $\lambda_0 \log(p/p_1) - \lambda_1 m_1 / p = c$, its
  monotonicity, measurability, two-sided domination bounds, and unique normalizing constant $c_*$
  both on finite spaces and on arbitrary measurable spaces.
- `Papers.«arxiv-2604.05303».klDiv_smul_add_smul_left_lt`,
  `Papers.«arxiv-2604.05303».jeffreysDistillDiv_smul_add_smul_le`,
  `Papers.«arxiv-2604.05303».jeffreysDistillDiv_smul_add_smul_lt`,
  `Papers.«arxiv-2604.05303».klDiv_le_of_jeffreysDistillDiv_le_self`,
  `Papers.«arxiv-2604.05303».toReal_klDiv_le_of_jeffreysDistillLoss_le_self`,
  `Papers.«arxiv-2604.05303».toReal_klDiv_lt_of_jeffreysDistillLoss_le_self`: measure-level
  convexity, strict convexity for $\lambda_0 > 0$, and distillation target KL reduction bounds.
- `Papers.«arxiv-2604.05303».existsUnique_jeffreysDistillDiv_minimizer`: Theorem 1
  (`\label{theorem: correct}`) on an arbitrary measurable space, establishing existence and
  uniqueness of the global probability-measure minimizer $P_*$, its $\pi_1$-a.e. Euler–Lagrange
  density characterization, finiteness of $\mathcal{L}_J[P_*]$, target KL reduction
  $D_{\mathrm{KL}}(P_* \Vert \pi_1) \le D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$, and strict
  improvement $D_{\mathrm{KL}}(P_* \Vert \pi_1) < D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$ whenever
  $\lambda_1 > 0$ and $\mu_1 \ne \pi_1$.

## Source correspondence

- Section III.B (`\label{theorem: correct}`):
  - Pointwise functional derivatives and strict convexity:
    `hasDerivAt_jeffreysRawDensityIntegrand`, `hasDerivAt_deriv_jeffreysRawDensityIntegrand`,
    `secondDeriv_jeffreysRawDensityIntegrand_pos`, `strictConvexOn_jeffreysRawDensityIntegrand`.
  - Euler–Lagrange system and normalization:
    `existsUnique_pos_jeffreysEulerLagrangeLHS_eq`, `jeffreysOptimalPointDensity`,
    `existsUnique_eulerLagrange_probDensity`, `existsUnique_eulerLagrange_normalizingConstant`.
  - Measure-level strict convexity, unique global minimizer, and KL reduction (Theorem 1):
    `klDiv_smul_add_smul_left_lt`, `jeffreysDistillDiv_smul_add_smul_le`,
    `jeffreysDistillDiv_smul_add_smul_lt`, `klDiv_le_of_jeffreysDistillDiv_le_self`,
    `existsUnique_jeffreysDistillDiv_minimizer`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_05303

variable {α : Type*} {mα : MeasurableSpace α}

/-! ### Section III.B: Pointwise Variational Calculus and Euler–Lagrange Equation -/

/-- The **pointwise raw Jeffreys density integrand**
$f(p) = \lambda_0 p \log(p / p_1) - \lambda_1 m_1 \log p$ at target density value $p_1$ and
empirical reference density value $m_1$. -/
noncomputable def jeffreysRawDensityIntegrand (lam₀ lam₁ p₁ m₁ p : ℝ) : ℝ :=
  lam₀ * p * Real.log (p / p₁) - lam₁ * m₁ * Real.log p

/-- Definitional unfolding of `jeffreysRawDensityIntegrand`. -/
@[simp, grind =]
theorem jeffreysRawDensityIntegrand_apply (lam₀ lam₁ p₁ m₁ p : ℝ) :
    jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ p =
      lam₀ * p * Real.log (p / p₁) - lam₁ * m₁ * Real.log p := by
  rfl

/-- The **mass-corrected pointwise Jeffreys density integrand**
$\lambda_0 p_1 \phi_{\mathrm{KL}}(p / p_1) + \lambda_1 p \phi_{\mathrm{KL}}(m_1 / p)$. -/
noncomputable def jeffreysDensityIntegrand (lam₀ lam₁ p₁ m₁ p : ℝ) : ℝ :=
  lam₀ * (p * Real.log (p / p₁) - p + p₁) + lam₁ * (m₁ * Real.log (m₁ / p) - m₁ + p)

/-- Definitional unfolding of `jeffreysDensityIntegrand`. -/
@[simp, grind =]
theorem jeffreysDensityIntegrand_apply (lam₀ lam₁ p₁ m₁ p : ℝ) :
    jeffreysDensityIntegrand lam₀ lam₁ p₁ m₁ p =
      lam₀ * (p * Real.log (p / p₁) - p + p₁) +
        lam₁ * (m₁ * Real.log (m₁ / p) - m₁ + p) := by
  rfl

/-- The **pointwise Euler–Lagrange left-hand side**
$\lambda_0 \log(p / p_1) - \lambda_1 m_1 / p$. -/
noncomputable def jeffreysEulerLagrangeLHS (lam₀ lam₁ p₁ m₁ p : ℝ) : ℝ :=
  lam₀ * Real.log (p / p₁) - lam₁ * m₁ / p

/-- Definitional unfolding of `jeffreysEulerLagrangeLHS`. -/
@[simp, grind =]
theorem jeffreysEulerLagrangeLHS_apply (lam₀ lam₁ p₁ m₁ p : ℝ) :
    jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p = lam₀ * Real.log (p / p₁) - lam₁ * m₁ / p := by
  rfl

/-- **First-order derivative of the pointwise Jeffreys density integrand**:
for $p > 0$ and $p_1 \ne 0$,
$\frac{\partial}{\partial p}\bigl(\lambda_0 p \log(p/p_1) - \lambda_1 m_1 \log p\bigr) =
\lambda_0 \log(p/p_1) - \frac{\lambda_1 m_1}{p} + \lambda_0$. -/
theorem hasDerivAt_jeffreysRawDensityIntegrand (lam₀ lam₁ p₁ m₁ : ℝ) {p : ℝ}
    (hp₁ : p₁ ≠ 0) (hp : 0 < p) :
    HasDerivAt (jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁)
      (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p + lam₀) p := by
  have h1 : HasDerivAt (fun x ↦ lam₀ * x) lam₀ p := by
    simpa using (hasDerivAt_id p).const_mul lam₀
  have h2 : HasDerivAt (fun x ↦ Real.log (x / p₁)) p⁻¹ p := by
    have hdiv : HasDerivAt (fun x ↦ x / p₁) (1 / p₁) p := by
      simpa using (hasDerivAt_id p).div_const p₁
    convert hdiv.log (div_ne_zero hp.ne' hp₁) using 1
    field_simp [hp.ne', hp₁]
  have h3 : HasDerivAt (fun x ↦ lam₁ * m₁ * Real.log x) (lam₁ * m₁ * p⁻¹) p :=
    (Real.hasDerivAt_log hp.ne').const_mul (lam₁ * m₁)
  have h12 : HasDerivAt (fun x ↦ lam₀ * x * Real.log (x / p₁))
      (lam₀ * Real.log (p / p₁) + lam₀ * p * p⁻¹) p := h1.mul h2
  have h123 : HasDerivAt (jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁)
      (lam₀ * Real.log (p / p₁) + lam₀ * p * p⁻¹ - lam₁ * m₁ * p⁻¹) p := h12.sub h3
  convert h123 using 1
  simp only [jeffreysEulerLagrangeLHS_apply, mul_inv_cancel_right₀ hp.ne', div_eq_mul_inv]
  ring

/-- **Second-order derivative of the pointwise Jeffreys density integrand**:
for $p > 0$ and $p_1 \ne 0$,
$\frac{\partial}{\partial p}\bigl(\lambda_0 \log(p/p_1) - \frac{\lambda_1 m_1}{p} + \lambda_0\bigr)
= \frac{\lambda_0}{p} + \frac{\lambda_1 m_1}{p^2}$. -/
theorem hasDerivAt_deriv_jeffreysRawDensityIntegrand (lam₀ lam₁ p₁ m₁ : ℝ) {p : ℝ}
    (hp₁ : p₁ ≠ 0) (hp : 0 < p) :
    HasDerivAt (fun x ↦ jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ x + lam₀)
      (lam₀ / p + lam₁ * m₁ / p ^ 2) p := by
  have hlog : HasDerivAt (fun x ↦ Real.log (x / p₁)) p⁻¹ p := by
    have hdiv : HasDerivAt (fun x ↦ x / p₁) (1 / p₁) p := by
      simpa using (hasDerivAt_id p).div_const p₁
    convert hdiv.log (div_ne_zero hp.ne' hp₁) using 1
    field_simp [hp.ne', hp₁]
  have h1 : HasDerivAt (fun x ↦ lam₀ * Real.log (x / p₁)) (lam₀ * p⁻¹) p :=
    hlog.const_mul lam₀
  have h2 : HasDerivAt (fun x ↦ lam₁ * m₁ / x) (-(lam₁ * m₁ / p ^ 2)) p := by
    have hinv := (hasDerivAt_inv hp.ne').const_mul (lam₁ * m₁)
    convert hinv using 1
    · ext x; exact div_eq_mul_inv (lam₁ * m₁) x
    · ring
  have h12 : HasDerivAt (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁)
      (lam₀ * p⁻¹ - -(lam₁ * m₁ / p ^ 2)) p := h1.sub h2
  convert h12.add_const lam₀ using 1
  simp only [div_eq_mul_inv]
  ring

/-- **Strict positivity of the second functional derivative**: when $\lambda_0 > 0$,
$\lambda_1 \ge 0$, $m_1 \ge 0$, and $p > 0$,
$\frac{\lambda_0}{p} + \frac{\lambda_1 m_1}{p^2} > 0$. -/
theorem secondDeriv_jeffreysRawDensityIntegrand_pos {lam₀ lam₁ m₁ p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hm₁ : 0 ≤ m₁) (hp : 0 < p) :
    0 < lam₀ / p + lam₁ * m₁ / p ^ 2 :=
  add_pos_of_pos_of_nonneg (div_pos hlam₀ hp) (div_nonneg (mul_nonneg hlam₁ hm₁) (sq_nonneg p))

/-- The Euler–Lagrange left-hand side $p \mapsto \lambda_0 \log(p/p_1) - \lambda_1 m_1 / p$ is
strictly increasing on $(0, \infty)$ whenever $\lambda_0 > 0$, $\lambda_1 \ge 0$, $p_1 > 0$, and
$m_1 \ge 0$. -/
theorem strictMonoOn_jeffreysEulerLagrangeLHS {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) :
    StrictMonoOn (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁) (Set.Ioi 0) := by
  intro p hp q hq hpq
  simp only [Set.mem_Ioi] at hp hq
  have hlog : Real.log (p / p₁) < Real.log (q / p₁) :=
    Real.log_lt_log (div_pos hp hp₁) (div_lt_div_of_pos_right hpq hp₁)
  have hinv : lam₁ * m₁ / q ≤ lam₁ * m₁ / p :=
    div_le_div_of_nonneg_left (mul_nonneg hlam₁ hm₁) hp hpq.le
  simp only [jeffreysEulerLagrangeLHS_apply]
  linarith [mul_lt_mul_of_pos_left hlog hlam₀]

/-- The Euler–Lagrange left-hand side is continuous on $(0, \infty)$. -/
theorem continuousOn_jeffreysEulerLagrangeLHS (lam₀ lam₁ p₁ m₁ : ℝ) :
    ContinuousOn (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁) (Set.Ioi 0) := by
  refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const ?_)
    (ContinuousOn.div continuousOn_const continuousOn_id fun x hx ↦ ne_of_gt hx)
  by_cases hp₁ : p₁ = 0
  · simp [hp₁, continuousOn_const]
  · exact Real.continuousOn_log.comp (continuousOn_id.div_const p₁)
      fun x (hx : 0 < x) ↦ div_ne_zero hx.ne' hp₁

/-- **Existence and uniqueness of the positive pointwise Euler–Lagrange solution**:
for $\lambda_0 > 0$, $\lambda_1 \ge 0$, $p_1 > 0$, $m_1 \ge 0$, and any $c \in \mathbb{R}$,
there exists a unique $p > 0$ such that
$\lambda_0 \log(p / p_1) - \lambda_1 m_1 / p = c$. -/
theorem existsUnique_pos_jeffreysEulerLagrangeLHS_eq {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) (c : ℝ) :
    ∃! p : ℝ, 0 < p ∧ jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p = c := by
  set E_low : ℝ := min (c / lam₀) 0 - 1
  set E_high : ℝ := max (c / lam₀) 0 + lam₁ * m₁ / (lam₀ * p₁) + 1
  set a : ℝ := p₁ * Real.exp E_low
  set b : ℝ := p₁ * Real.exp E_high
  have ha_pos : 0 < a := mul_pos hp₁ (Real.exp_pos _)
  have hE_low_lt : E_low < 0 := by
    dsimp [E_low]
    linarith [min_le_right (c / lam₀) 0]
  have hE_high_pos : 0 < E_high := by
    dsimp [E_high]
    have : 0 ≤ max (c / lam₀) 0 := le_max_right _ _
    have : 0 ≤ lam₁ * m₁ / (lam₀ * p₁) := div_nonneg (mul_nonneg hlam₁ hm₁) (mul_pos hlam₀ hp₁).le
    linarith
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE_low_lt.trans hE_high_pos).le) hp₁.le
  have hfa : jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ a ≤ c := by
    have hlog_a : Real.log (a / p₁) = E_low := by
      dsimp [a]
      rw [mul_div_cancel_left₀ _ hp₁.ne', Real.log_exp]
    have hdiv_nonneg : 0 ≤ lam₁ * m₁ / a := div_nonneg (mul_nonneg hlam₁ hm₁) ha_pos.le
    have hle : lam₀ * E_low ≤ c := by
      have : E_low ≤ c / lam₀ := by dsimp [E_low]; linarith [min_le_left (c / lam₀) 0]
      exact (mul_le_mul_of_nonneg_left this hlam₀.le).trans_eq (mul_div_cancel₀ c hlam₀.ne')
    simp only [jeffreysEulerLagrangeLHS_apply, hlog_a]
    linarith
  have hfb : c ≤ jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ b := by
    have hlog_b : Real.log (b / p₁) = E_high := by
      dsimp [b]
      rw [mul_div_cancel_left₀ _ hp₁.ne', Real.log_exp]
    have hp₁_le_b : p₁ ≤ b := by
      dsimp [b]
      exact le_mul_of_one_le_right hp₁.le (Real.one_le_exp hE_high_pos.le)
    have hdiv_le : lam₁ * m₁ / b ≤ lam₁ * m₁ / p₁ :=
      div_le_div_of_nonneg_left (mul_nonneg hlam₁ hm₁) hp₁ hp₁_le_b
    have hge : c + lam₁ * m₁ / p₁ ≤ lam₀ * E_high := by
      have h1 : c / lam₀ ≤ max (c / lam₀) 0 := le_max_left _ _
      have h2 : c ≤ lam₀ * max (c / lam₀) 0 := by
        simpa [mul_div_cancel₀ c hlam₀.ne'] using mul_le_mul_of_nonneg_left h1 hlam₀.le
      have h3 : lam₀ * (lam₁ * m₁ / (lam₀ * p₁)) = lam₁ * m₁ / p₁ := by
        have := hlam₀.ne'; have := hp₁.ne'; field_simp
      dsimp [E_high]
      linarith
    simp only [jeffreysEulerLagrangeLHS_apply, hlog_b]
    linarith
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 :=
    fun x hx ↦ Set.mem_Ioi.mpr (ha_pos.trans_le hx.1)
  have hcont : ContinuousOn (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁) (Set.Icc a b) :=
    (continuousOn_jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁).mono hIcc_sub
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  refine ⟨p, ⟨hIcc_sub hp_mem, hp_eq⟩, ?_⟩
  rintro q ⟨hq_pos, hq_eq⟩
  exact (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁).injOn
    (Set.mem_Ioi.mpr hq_pos) (hIcc_sub hp_mem) (hq_eq.trans hp_eq.symm)

/-- Exact Bregman-divergence identity for `jeffreysRawDensityIntegrand` in terms of `klFun`. -/
private lemma jeffreysRawDensityIntegrand_sub_supporting_eq {lam₀ lam₁ p₁ m₁ pStar p : ℝ}
    (hp₁ : 0 < p₁) (hpStar : 0 < pStar) (hp : 0 < p) :
    jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ p -
        (jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar +
          (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ pStar + lam₀) * (p - pStar)) =
      lam₀ * pStar * klFun (p / pStar) + lam₁ * m₁ * (p / pStar) * klFun (pStar / p) := by
  simp only [jeffreysRawDensityIntegrand_apply, jeffreysEulerLagrangeLHS_apply, klFun_apply]
  have hlog₁ : Real.log (p / p₁) = Real.log (p / pStar) + Real.log (pStar / p₁) := by
    rw [← Real.log_mul (div_ne_zero hp.ne' hpStar.ne') (div_ne_zero hpStar.ne' hp₁.ne'),
      div_mul_div_cancel₀ hpStar.ne']
  have hlog₂ : Real.log (pStar / p) = Real.log pStar - Real.log p :=
    Real.log_div hpStar.ne' hp.ne'
  have := hpStar.ne'; have := hp.ne'
  rw [hlog₁, hlog₂]
  field_simp
  ring

/-- **Pointwise first-order convexity and supporting-hyperplane inequality** for
`jeffreysRawDensityIntegrand`: for $\lambda_0 > 0$, $\lambda_1 \ge 0$, $p_1 > 0$, $m_1 \ge 0$, and
$p_*, p > 0$,
$f(p_*) + \bigl(\lambda_0 \log(p_*/p_1) - \lambda_1 m_1 / p_* + \lambda_0\bigr)(p - p_*) \le f(p)$.
-/
theorem jeffreysRawDensityIntegrand_supporting_le {lam₀ lam₁ p₁ m₁ pStar p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁)
    (hpStar : 0 < pStar) (hp : 0 < p) :
    jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar +
        (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ pStar + lam₀) * (p - pStar) ≤
      jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ p := by
  have hdiff := jeffreysRawDensityIntegrand_sub_supporting_eq (lam₀ := lam₀) (lam₁ := lam₁)
    (m₁ := m₁) hp₁ hpStar hp
  have hnonneg :
      0 ≤ lam₀ * pStar * klFun (p / pStar) + lam₁ * m₁ * (p / pStar) * klFun (pStar / p) :=
    add_nonneg (mul_nonneg (mul_pos hlam₀ hpStar).le (klFun_nonneg (div_pos hp hpStar).le))
      (mul_nonneg (mul_nonneg (mul_nonneg hlam₁ hm₁) (div_pos hp hpStar).le)
        (klFun_nonneg (div_pos hpStar hp).le))
  linarith

/-- **Strict supporting-hyperplane inequality** for `jeffreysRawDensityIntegrand` when
$p \ne p_*$. -/
theorem jeffreysRawDensityIntegrand_supporting_lt_of_ne {lam₀ lam₁ p₁ m₁ pStar p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁)
    (hpStar : 0 < pStar) (hp : 0 < p) (hne : p ≠ pStar) :
    jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar +
        (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ pStar + lam₀) * (p - pStar) <
      jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ p := by
  have hdiff := jeffreysRawDensityIntegrand_sub_supporting_eq (lam₀ := lam₀) (lam₁ := lam₁)
    (m₁ := m₁) hp₁ hpStar hp
  have hkl_pos : 0 < klFun (p / pStar) := by
    refine (klFun_nonneg (div_pos hp hpStar).le).lt_of_ne' ?_
    rw [ne_eq, klFun_eq_zero_iff (div_pos hp hpStar).le, div_eq_one_iff_eq hpStar.ne']
    exact hne
  have hpos :
      0 < lam₀ * pStar * klFun (p / pStar) + lam₁ * m₁ * (p / pStar) * klFun (pStar / p) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos hlam₀ hpStar) hkl_pos)
      (mul_nonneg (mul_nonneg (mul_nonneg hlam₁ hm₁) (div_pos hp hpStar).le)
        (klFun_nonneg (div_pos hpStar hp).le))
  linarith

/-- **Equality in the supporting-hyperplane inequality** holds if and only if $p = p_*$. -/
theorem jeffreysRawDensityIntegrand_supporting_eq_iff {lam₀ lam₁ p₁ m₁ pStar p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁)
    (hpStar : 0 < pStar) (hp : 0 < p) :
    jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar +
        (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ pStar + lam₀) * (p - pStar) =
      jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ p ↔ p = pStar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  by_contra hne
  exact (jeffreysRawDensityIntegrand_supporting_lt_of_ne hlam₀ hlam₁ hp₁ hm₁ hpStar hp hne).ne heq

/-- **Strict convexity of `jeffreysRawDensityIntegrand` on $(0, \infty)$**: for $\lambda_0 > 0$,
$\lambda_1 \ge 0$, $p_1 > 0$, and $m_1 \ge 0$, the integrand
$p \mapsto \lambda_0 p \log(p/p_1) - \lambda_1 m_1 \log p$ is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_jeffreysRawDensityIntegrand {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) :
    StrictConvexOn ℝ (Set.Ioi 0) (jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  set pStar := a * x + b * y
  have hpStar : 0 < pStar := add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hx_ne : x ≠ pStar := by
    intro h
    apply hxy
    have : b * x = b * y := by linarith [show a * x + b * x = x by linear_combination x * hab]
    exact mul_left_cancel₀ hb.ne' this
  have hy_ne : y ≠ pStar := by
    intro h
    apply hxy
    have : a * x = a * y := by linarith [show a * y + b * y = y by linear_combination y * hab]
    exact mul_left_cancel₀ ha.ne' this
  have h1 := jeffreysRawDensityIntegrand_supporting_lt_of_ne hlam₀ hlam₁ hp₁ hm₁ hpStar hx hx_ne
  have h2 := jeffreysRawDensityIntegrand_supporting_lt_of_ne hlam₀ hlam₁ hp₁ hm₁ hpStar hy hy_ne
  have hcomb : a * (x - pStar) + b * (y - pStar) = 0 := by
    dsimp [pStar]; linear_combination -pStar * hab
  linarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 hb,
    show (a + b) * jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar +
        (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ pStar + lam₀) *
          (a * (x - pStar) + b * (y - pStar)) =
      jeffreysRawDensityIntegrand lam₀ lam₁ p₁ m₁ pStar by
      rw [hab, one_mul, hcomb, mul_zero, add_zero]]

/-- **Global variational optimality of an Euler–Lagrange solution density $P_*$**:
if $P_* : \alpha \to \mathbb{R}$ is a strictly positive density solving the Euler–Lagrange system
$\lambda_0 \log(P_*(x)/\pi_1(x)) - \lambda_1 \mu_1(x)/P_*(x) = c_*$ with
$\int P_*\,\mathrm{d}\nu = \int P\,\mathrm{d}\nu$, then for any strictly positive density
$P : \alpha \to \mathbb{R}$,
$\int f(x, P_*(x))\,\mathrm{d}\nu(x) \le \int f(x, P(x))\,\mathrm{d}\nu(x)$. -/
theorem integral_jeffreysRawDensityIntegrand_le_of_eulerLagrange
    {ν : Measure α} {lam₀ lam₁ cStar : ℝ} {π₁ μ₁ PStar P : α → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁)
    (hπ₁ : ∀ x, 0 < π₁ x) (hμ₁ : ∀ x, 0 ≤ μ₁ x)
    (hPStar_pos : ∀ x, 0 < PStar x) (hP_pos : ∀ x, 0 < P x)
    (hEL : ∀ x, jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) = cStar)
    (hint_PStar : Integrable PStar ν) (hint_P : Integrable P ν)
    (hmass : ∫ x, P x ∂ν = ∫ x, PStar x ∂ν)
    (hint_fStar : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x)) ν)
    (hint_f : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x)) ν) :
    ∫ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) ∂ν ≤
      ∫ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) ∂ν := by
  have hpt : ∀ x,
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x) ≤
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) := by
    intro x
    rw [← hEL x]
    exact jeffreysRawDensityIntegrand_supporting_le hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)
      (hPStar_pos x) (hP_pos x)
  have hint_sub : Integrable (fun x ↦ (cStar + lam₀) * (P x - PStar x)) ν :=
    (hint_P.sub hint_PStar).const_mul (cStar + lam₀)
  have hint_lhs : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x)) ν :=
    Integrable.add hint_fStar hint_sub
  have hmono := integral_mono hint_lhs hint_f hpt
  rw [integral_add hint_fStar hint_sub, integral_const_mul, integral_sub hint_P hint_PStar,
    hmass, sub_self, mul_zero, add_zero] at hmono
  exact hmono

/-- **Characterization of equality in the global variational bound**:
for an Euler–Lagrange solution density $P_*$ and any positive density $P$ of the same total mass,
$\int f(x, P_*(x))\,\mathrm{d}\nu(x) = \int f(x, P(x))\,\mathrm{d}\nu(x)$ holds if and only if
$P = P_*$ $\nu$-almost everywhere. -/
theorem integral_jeffreysRawDensityIntegrand_eq_iff_of_eulerLagrange
    {ν : Measure α} {lam₀ lam₁ cStar : ℝ} {π₁ μ₁ PStar P : α → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁)
    (hπ₁ : ∀ x, 0 < π₁ x) (hμ₁ : ∀ x, 0 ≤ μ₁ x)
    (hPStar_pos : ∀ x, 0 < PStar x) (hP_pos : ∀ x, 0 < P x)
    (hEL : ∀ x, jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) = cStar)
    (hint_PStar : Integrable PStar ν) (hint_P : Integrable P ν)
    (hmass : ∫ x, P x ∂ν = ∫ x, PStar x ∂ν)
    (hint_fStar : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x)) ν)
    (hint_f : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x)) ν) :
    ∫ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) ∂ν =
        ∫ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) ∂ν ↔
      P =ᵐ[ν] PStar := by
  have hpt : ∀ x,
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x) ≤
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) := by
    intro x
    rw [← hEL x]
    exact jeffreysRawDensityIntegrand_supporting_le hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)
      (hPStar_pos x) (hP_pos x)
  have hint_sub : Integrable (fun x ↦ (cStar + lam₀) * (P x - PStar x)) ν :=
    (hint_P.sub hint_PStar).const_mul (cStar + lam₀)
  have hint_lhs : Integrable (fun x ↦
      jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x)) ν :=
    Integrable.add hint_fStar hint_sub
  have hint_eq :
      ∫ x, (jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x)) ∂ν =
      ∫ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) ∂ν := by
    rw [integral_add hint_fStar hint_sub, integral_const_mul, integral_sub hint_P hint_PStar,
      hmass, sub_self, mul_zero, add_zero]
  rw [← hint_eq, integral_eq_iff_of_ae_le hint_lhs hint_f (ae_of_all _ hpt)]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ by dsimp only; rw [hx]; ring⟩
  dsimp only at hx
  rw [← hEL x] at hx
  exact (jeffreysRawDensityIntegrand_supporting_eq_iff hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)
    (hPStar_pos x) (hP_pos x)).mp hx

/-- **Strict global variational optimality on finite spaces**:
if $P_* : \alpha \to \mathbb{R}$ solves the Euler–Lagrange system with
$\sum_x P(x) = \sum_x P_*(x)$ and $P \ne P_*$, then
$\sum_x f(x, P_*(x)) < \sum_x f(x, P(x))$. -/
theorem sum_jeffreysRawDensityIntegrand_lt_of_eulerLagrange_of_ne [Fintype α]
    {lam₀ lam₁ cStar : ℝ} {π₁ μ₁ PStar P : α → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁)
    (hπ₁ : ∀ x, 0 < π₁ x) (hμ₁ : ∀ x, 0 ≤ μ₁ x)
    (hPStar_pos : ∀ x, 0 < PStar x) (hP_pos : ∀ x, 0 < P x)
    (hEL : ∀ x, jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) = cStar)
    (hmass : ∑ x, P x = ∑ x, PStar x) (hne : P ≠ PStar) :
    ∑ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) <
      ∑ x, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, P x ≠ PStar x := Function.ne_iff.mp hne
  have hsum_lt :
      ∑ x : α, (jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (PStar x) +
        (cStar + lam₀) * (P x - PStar x)) <
      ∑ x : α, jeffreysRawDensityIntegrand lam₀ lam₁ (π₁ x) (μ₁ x) (P x) := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · rw [← hEL x]
      exact jeffreysRawDensityIntegrand_supporting_le hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)
        (hPStar_pos x) (hP_pos x)
    · rw [← hEL x₀]
      exact jeffreysRawDensityIntegrand_supporting_lt_of_ne hlam₀ hlam₁ (hπ₁ x₀) (hμ₁ x₀)
        (hPStar_pos x₀) (hP_pos x₀) hx₀
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hmass, sub_self,
    mul_zero, add_zero] at hsum_lt
  exact hsum_lt

/-- **Uniqueness of the Euler–Lagrange solution $(P_*, c_*)$**: if $(P_1, c_1)$ and $(P_2, c_2)$
both solve the Euler–Lagrange system with the same finite total mass
$\int P_1\,\mathrm{d}\nu = \int P_2\,\mathrm{d}\nu$ on a nonzero measure $\nu$, then $c_1 = c_2$
and $P_1 = P_2$ everywhere. -/
theorem eulerLagrange_unique_of_integral_eq
    {ν : Measure α} [NeZero ν] {lam₀ lam₁ c₁ c₂ : ℝ} {π₁ μ₁ P₁ P₂ : α → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁)
    (hπ₁ : ∀ x, 0 < π₁ x) (hμ₁ : ∀ x, 0 ≤ μ₁ x)
    (hP₁_pos : ∀ x, 0 < P₁ x) (hP₂_pos : ∀ x, 0 < P₂ x)
    (hEL₁ : ∀ x, jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (P₁ x) = c₁)
    (hEL₂ : ∀ x, jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (P₂ x) = c₂)
    (hint₁ : Integrable P₁ ν) (hint₂ : Integrable P₂ ν)
    (hmass : ∫ x, P₁ x ∂ν = ∫ x, P₂ x ∂ν) :
    c₁ = c₂ ∧ P₁ = P₂ := by
  have hc : c₁ = c₂ := by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    · exfalso
      have hP_lt : ∀ x, P₁ x < P₂ x := by
        intro x
        by_contra! hge
        have hmono := (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)).monotoneOn
          (Set.mem_Ioi.mpr (hP₂_pos x)) (Set.mem_Ioi.mpr (hP₁_pos x)) hge
        rw [hEL₁ x, hEL₂ x] at hmono
        linarith
      have h_ae_eq : P₁ =ᵐ[ν] P₂ :=
        (integral_eq_iff_of_ae_le hint₁ hint₂ (ae_of_all _ fun x ↦ (hP_lt x).le)).mp hmass
      have h_false : ∀ᵐ _ ∂ν, False :=
        h_ae_eq.mono fun x hx ↦ (hP_lt x).ne hx
      have h_univ : ν Set.univ = 0 := by simpa [ae_iff] using h_false
      exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp h_univ)
    · rfl
    · exfalso
      have hP_gt : ∀ x, P₂ x < P₁ x := by
        intro x
        by_contra! hge
        have hmono := (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)).monotoneOn
          (Set.mem_Ioi.mpr (hP₁_pos x)) (Set.mem_Ioi.mpr (hP₂_pos x)) hge
        rw [hEL₁ x, hEL₂ x] at hmono
        linarith
      have h_ae_eq : P₂ =ᵐ[ν] P₁ :=
        (integral_eq_iff_of_ae_le hint₂ hint₁ (ae_of_all _ fun x ↦ (hP_gt x).le)).mp hmass.symm
      have h_false : ∀ᵐ _ ∂ν, False :=
        h_ae_eq.mono fun x hx ↦ (hP_gt x).ne hx
      have h_univ : ν Set.univ = 0 := by simpa [ae_iff] using h_false
      exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp h_univ)
  refine ⟨hc, funext fun x ↦ ?_⟩
  exact (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)).injOn
    (Set.mem_Ioi.mpr (hP₁_pos x)) (Set.mem_Ioi.mpr (hP₂_pos x))
    ((hEL₁ x).trans (hc.trans (hEL₂ x).symm))

/-- The **pointwise optimal Jeffreys density value** $p_*(c) > 0$ solving the Euler–Lagrange
equation $\lambda_0 \log(p / p_1) - \lambda_1 m_1 / p = c$ when $\lambda_0 > 0$, $\lambda_1 \ge 0$,
$p_1 > 0$, and $m_1 \ge 0$ (and $1$ outside that parameter regime). -/
noncomputable def jeffreysOptimalPointDensity (lam₀ lam₁ p₁ m₁ c : ℝ) : ℝ :=
  by
    classical
    exact if h : 0 < lam₀ ∧ 0 ≤ lam₁ ∧ 0 < p₁ ∧ 0 ≤ m₁ then
      (existsUnique_pos_jeffreysEulerLagrangeLHS_eq h.1 h.2.1 h.2.2.1 h.2.2.2 c).choose
    else 1

/-- `jeffreysOptimalPointDensity` is strictly positive and solves
`jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p = c`. -/
theorem jeffreysOptimalPointDensity_spec {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) (c : ℝ) :
    0 < jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c ∧
      jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁
        (jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c) = c := by
  classical
  have h : 0 < lam₀ ∧ 0 ≤ lam₁ ∧ 0 < p₁ ∧ 0 ≤ m₁ := ⟨hlam₀, hlam₁, hp₁, hm₁⟩
  simp only [jeffreysOptimalPointDensity, h]
  exact (existsUnique_pos_jeffreysEulerLagrangeLHS_eq hlam₀ hlam₁ hp₁ hm₁ c).choose_spec.1

/-- `jeffreysOptimalPointDensity` is the left inverse of `jeffreysEulerLagrangeLHS` on
$(0, \infty)$. -/
theorem jeffreysOptimalPointDensity_jeffreysEulerLagrangeLHS {lam₀ lam₁ p₁ m₁ p : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) (hp : 0 < p) :
    jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁
      (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p) = p := by
  have hspec := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₁
    (jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p)
  exact (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁).injOn
    (Set.mem_Ioi.mpr hspec.1) (Set.mem_Ioi.mpr hp) hspec.2

/-- `jeffreysOptimalPointDensity` is strictly increasing in the normalization constant $c$. -/
theorem strictMono_jeffreysOptimalPointDensity {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) :
    StrictMono (jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁) := by
  intro c₁ c₂ hc
  have h₁ := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₁ c₁
  have h₂ := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₁ c₂
  by_contra! hge
  have hmono := (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁).monotoneOn
    (Set.mem_Ioi.mpr h₂.1) (Set.mem_Ioi.mpr h₁.1) hge
  rw [h₁.2, h₂.2] at hmono
  linarith

/-- `jeffreysOptimalPointDensity` is continuous in the normalization constant $c \in \mathbb{R}$. -/
theorem continuous_jeffreysOptimalPointDensity {lam₀ lam₁ p₁ m₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (hm₁ : 0 ≤ m₁) :
    Continuous (jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  set p := jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c
  have hp_spec := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₁ c
  have hp_pos : 0 < p := hp_spec.1
  set p_low := max (p / 2) (p - ε / 2)
  set p_high := p + ε / 2
  have hp_low_pos : 0 < p_low := lt_max_of_lt_left (half_pos hp_pos)
  have hp_low_lt : p_low < p := max_lt (half_lt_self hp_pos) (by linarith)
  have hp_high_gt : p < p_high := by dsimp [p_high]; linarith
  have hp_high_pos : 0 < p_high := hp_pos.trans hp_high_gt
  set c_low := jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p_low
  set c_high := jeffreysEulerLagrangeLHS lam₀ lam₁ p₁ m₁ p_high
  have hc_low : c_low < c := by
    rw [← hp_spec.2]
    exact strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁
      (Set.mem_Ioi.mpr hp_low_pos) (Set.mem_Ioi.mpr hp_pos) hp_low_lt
  have hc_high : c < c_high := by
    rw [← hp_spec.2]
    exact strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁
      (Set.mem_Ioi.mpr hp_pos) (Set.mem_Ioi.mpr hp_high_pos) hp_high_gt
  refine ⟨min (c - c_low) (c_high - c), lt_min (sub_pos.mpr hc_low) (sub_pos.mpr hc_high), ?_⟩
  intro c' hc'
  rw [Real.dist_eq, abs_lt] at hc' ⊢
  have hc'_low : c_low < c' := by linarith [min_le_left (c - c_low) (c_high - c)]
  have hc'_high : c' < c_high := by linarith [min_le_right (c - c_low) (c_high - c)]
  have hg_low : p_low < jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c' := by
    have := strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁ hp₁ hm₁ hc'_low
    rwa [jeffreysOptimalPointDensity_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁ hp_low_pos]
      at this
  have hg_high : jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c' < p_high := by
    have := strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁ hp₁ hm₁ hc'_high
    rwa [jeffreysOptimalPointDensity_jeffreysEulerLagrangeLHS hlam₀ hlam₁ hp₁ hm₁ hp_high_pos]
      at this
  have hp_low_ge : p - ε / 2 ≤ p_low := le_max_right _ _
  dsimp [p_high] at hg_high
  constructor <;> linarith

/-- `jeffreysOptimalPointDensity` is monotone in the empirical density value $m_1 \ge 0$. -/
theorem monotoneOn_jeffreysOptimalPointDensity_m₁ {lam₀ lam₁ p₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hp₁ : 0 < p₁) (c : ℝ) :
    MonotoneOn (fun m₁ ↦ jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c) (Set.Ici 0) := by
  intro m₁ hm₁ m₂ hm₂ hmle
  simp only [Set.mem_Ici] at hm₁ hm₂
  have h₁ := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₁ c
  have h₂ := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ hp₁ hm₂ c
  set q₁ := jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₁ c
  set q₂ := jeffreysOptimalPointDensity lam₀ lam₁ p₁ m₂ c
  by_contra! hlt
  have hlog : Real.log (q₂ / p₁) < Real.log (q₁ / p₁) :=
    Real.log_lt_log (div_pos h₂.1 hp₁) (div_lt_div_of_pos_right hlt hp₁)
  have hdiv : lam₁ * m₁ / q₁ ≤ lam₁ * m₂ / q₂ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmle hlam₁) h₁.1.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hlam₁ hm₂) h₂.1 hlt.le)
  have h1eq : lam₀ * Real.log (q₁ / p₁) - lam₁ * m₁ / q₁ = c := by
    simpa only [jeffreysEulerLagrangeLHS_apply] using h₁.2
  have h2eq : lam₀ * Real.log (q₂ / p₁) - lam₁ * m₂ / q₂ = c := by
    simpa only [jeffreysEulerLagrangeLHS_apply] using h₂.2
  linarith [mul_lt_mul_of_pos_left hlog hlam₀]

/-- Composition of `jeffreysOptimalPointDensity` (at $p_1 = 1$) with any nonnegative measurable
density $m_1 : \alpha \to \mathbb{R}$ is measurable. -/
theorem measurable_jeffreysOptimalPointDensity_comp {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) {m₁ : α → ℝ}
    (hm₁_meas : Measurable m₁) (hm₁_nonneg : ∀ x, 0 ≤ m₁ x) (c : ℝ) :
    Measurable (fun x ↦ jeffreysOptimalPointDensity lam₀ lam₁ 1 (m₁ x) c) := by
  let g : ℝ → ℝ := fun m ↦ jeffreysOptimalPointDensity lam₀ lam₁ 1 (max m 0) c
  have hg_mono : Monotone g := fun a b hab ↦
    monotoneOn_jeffreysOptimalPointDensity_m₁ hlam₀ hlam₁ zero_lt_one c
      (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  convert hg_mono.measurable.comp hm₁_meas using 1
  ext x
  simp [g, max_eq_left (hm₁_nonneg x)]

/-- **Pointwise lower bound** on `jeffreysOptimalPointDensity` at $p_1 = 1$:
$e^{c / \lambda_0} \le p_*(1, m, c)$ for all $\lambda_0 > 0$, $\lambda_1 \ge 0$, $m \ge 0$. -/
theorem exp_div_le_jeffreysOptimalPointDensity {lam₀ lam₁ m : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hm : 0 ≤ m) (c : ℝ) :
    Real.exp (c / lam₀) ≤ jeffreysOptimalPointDensity lam₀ lam₁ 1 m c := by
  have hspec := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ zero_lt_one hm c
  set q := jeffreysOptimalPointDensity lam₀ lam₁ 1 m c
  have hEL : lam₀ * Real.log q - lam₁ * m / q = c := by
    simpa only [jeffreysEulerLagrangeLHS_apply, div_one] using hspec.2
  have hdiv_nonneg : 0 ≤ lam₁ * m / q := div_nonneg (mul_nonneg hlam₁ hm) hspec.1.le
  have hlog_ge : c / lam₀ ≤ Real.log q := by
    rw [div_le_iff₀ hlam₀]
    linarith
  calc Real.exp (c / lam₀) ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr hlog_ge
    _ = q := Real.exp_log hspec.1

/-- **Pointwise upper domination bound** on `jeffreysOptimalPointDensity` at $p_1 = 1$:
for any $\delta > 0$, $p_*(1, m, c) \le e^{(c + \lambda_1 / \delta) / \lambda_0} + \delta m$. -/
theorem jeffreysOptimalPointDensity_le_exp_add {lam₀ lam₁ m δ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hm : 0 ≤ m) (hδ : 0 < δ) (c : ℝ) :
    jeffreysOptimalPointDensity lam₀ lam₁ 1 m c ≤
      Real.exp ((c + lam₁ / δ) / lam₀) + δ * m := by
  have hspec := jeffreysOptimalPointDensity_spec hlam₀ hlam₁ zero_lt_one hm c
  set q := jeffreysOptimalPointDensity lam₀ lam₁ 1 m c
  rcases le_or_gt q (δ * m) with hle | hgt
  · linarith [Real.exp_pos ((c + lam₁ / δ) / lam₀)]
  · have hEL : lam₀ * Real.log q - lam₁ * m / q = c := by
      simpa only [jeffreysEulerLagrangeLHS_apply, div_one] using hspec.2
    have hdiv_le : lam₁ * m / q ≤ lam₁ / δ := by
      rw [div_le_div_iff₀ hspec.1 hδ]
      calc lam₁ * m * δ = lam₁ * (δ * m) := by ring
        _ ≤ lam₁ * q := mul_le_mul_of_nonneg_left hgt.le hlam₁
    have hlog_le : Real.log q ≤ (c + lam₁ / δ) / lam₀ := by
      rw [le_div_iff₀ hlam₀]
      linarith
    have hq_le : q ≤ Real.exp ((c + lam₁ / δ) / lam₀) := by
      calc q = Real.exp (Real.log q) := (Real.exp_log hspec.1).symm
        _ ≤ Real.exp ((c + lam₁ / δ) / lam₀) := Real.exp_le_exp.mpr hlog_le
    linarith [mul_nonneg hδ.le hm]

/-- **Existence and uniqueness of the normalized Euler–Lagrange probability density on a finite
nonempty space**: for $\lambda_0 > 0$, $\lambda_1 \ge 0$, target density $\pi_1(x) > 0$, and
empirical density $\mu_1(x) \ge 0$, there exists a unique normalizing constant $c_* \in \mathbb{R}$
such that $P_*(x) = \mathrm{jeffreysOptimalPointDensity}(\lambda_0, \lambda_1, \pi_1(x), \mu_1(x),
c_*)$ satisfies $\sum_x P_*(x) = 1$, and any positive probability density solving the Euler–Lagrange
system equals $P_*$. -/
theorem existsUnique_eulerLagrange_probDensity [Fintype α] [Nonempty α]
    {lam₀ lam₁ : ℝ} {π₁ μ₁ : α → ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁)
    (hπ₁ : ∀ x, 0 < π₁ x) (hμ₁ : ∀ x, 0 ≤ μ₁ x) :
    ∃! cStar : ℝ,
      ∑ x : α, jeffreysOptimalPointDensity lam₀ lam₁ (π₁ x) (μ₁ x) cStar = 1 := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h1N_pos : 0 < 1 / N := one_div_pos.mpr hN_pos
  have h1N_le_one : 1 / N ≤ 1 :=
    div_le_self zero_le_one (Nat.one_le_cast.mpr Fintype.card_pos)
  set c_low : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun x ↦ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (1 / N))
  set c_high : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x ↦ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) 1)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have h_low_le_high : c_low ≤ c_high := by
    calc c_low
        ≤ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x₀) (μ₁ x₀) (1 / N) :=
          Finset.inf'_le _ (Finset.mem_univ x₀)
      _ ≤ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x₀) (μ₁ x₀) 1 :=
          (strictMonoOn_jeffreysEulerLagrangeLHS hlam₀ hlam₁ (hπ₁ x₀) (hμ₁ x₀)).monotoneOn
            (Set.mem_Ioi.mpr h1N_pos) (Set.mem_Ioi.mpr zero_lt_one) h1N_le_one
      _ ≤ c_high := Finset.le_sup'
          (fun x ↦ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) 1) (Finset.mem_univ x₀)
  set S : ℝ → ℝ := fun c ↦ ∑ x : α, jeffreysOptimalPointDensity lam₀ lam₁ (π₁ x) (μ₁ x) c
  have hS_mono : StrictMono S := by
    intro c₁ c₂ hc
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦
      strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁ (hπ₁ x) (hμ₁ x) hc
  have hS_cont : Continuous S := by
    have hpt : ∀ x, Continuous (jeffreysOptimalPointDensity lam₀ lam₁ (π₁ x) (μ₁ x)) :=
      fun x ↦ continuous_jeffreysOptimalPointDensity hlam₀ hlam₁ (hπ₁ x) (hμ₁ x)
    fun_prop
  have hS_low : S c_low ≤ 1 := by
    calc S c_low
        ≤ ∑ _x : α, (1 / N) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hle : c_low ≤ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) (1 / N) :=
            Finset.inf'_le _ (Finset.mem_univ x)
          have hmono := (strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁
            (hπ₁ x) (hμ₁ x)).monotone hle
          rwa [jeffreysOptimalPointDensity_jeffreysEulerLagrangeLHS hlam₀ hlam₁
            (hπ₁ x) (hμ₁ x) h1N_pos] at hmono
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
          exact mul_inv_cancel₀ hN_pos.ne'
  have hS_high : 1 ≤ S c_high := by
    have hx₀_ge : 1 ≤ jeffreysOptimalPointDensity lam₀ lam₁ (π₁ x₀) (μ₁ x₀) c_high := by
      have hle : jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x₀) (μ₁ x₀) 1 ≤ c_high :=
        Finset.le_sup' (fun x ↦ jeffreysEulerLagrangeLHS lam₀ lam₁ (π₁ x) (μ₁ x) 1)
          (Finset.mem_univ x₀)
      have hmono := (strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁
        (hπ₁ x₀) (hμ₁ x₀)).monotone hle
      rwa [jeffreysOptimalPointDensity_jeffreysEulerLagrangeLHS hlam₀ hlam₁
        (hπ₁ x₀) (hμ₁ x₀) zero_lt_one] at hmono
    have hx₀_le_sum : jeffreysOptimalPointDensity lam₀ lam₁ (π₁ x₀) (μ₁ x₀) c_high ≤ S c_high :=
      Finset.single_le_sum (fun x _ ↦ (jeffreysOptimalPointDensity_spec hlam₀ hlam₁
        (hπ₁ x) (hμ₁ x) c_high).1.le) (Finset.mem_univ x₀)
    exact hx₀_ge.trans hx₀_le_sum
  obtain ⟨cStar, _, hcStar⟩ := intermediate_value_Icc h_low_le_high hS_cont.continuousOn
    ⟨hS_low, hS_high⟩
  exact ⟨cStar, hcStar, fun c' hc' ↦ hS_mono.injective (hc'.trans hcStar.symm)⟩

/-! ### Section III.B: Measure-Level Convexity, Strict Convexity, and Divergence Reduction -/

/-- **Strict convexity of KL divergence in its first argument** on finite measures:
for distinct finite measures $P_0 \ne P_1$ with finite KL divergence against a finite measure
$\pi_1$ and positive weights $a, b > 0$ with $a + b = 1$,
$D_{\mathrm{KL}}(a P_0 + b P_1 \Vert \pi_1) <
a D_{\mathrm{KL}}(P_0 \Vert \pi_1) + b D_{\mathrm{KL}}(P_1 \Vert \pi_1)$. -/
theorem klDiv_smul_add_smul_left_lt {P₀ P₁ π₁ : Measure α}
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] [IsFiniteMeasure π₁]
    (hne : P₀ ≠ P₁) (h₀ : klDiv P₀ π₁ ≠ ∞) (h₁ : klDiv P₁ π₁ ≠ ∞)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    klDiv (a • P₀ + b • P₁) π₁ < a * klDiv P₀ π₁ + b * klDiv P₁ π₁ :=
  TauCeti.klDiv_smul_add_smul_lt ha hb hab h₀ h₁ hne

/-- **Convexity of the Jeffreys distillation functional** `jeffreysDistillDiv` in the candidate
measure $P$: for finite measures $\pi_1, \mu_1, P_0, P_1$ and weights $a, b \in \mathbb{R}_{\ge 0}$
with $a + b = 1$,
$\mathcal{L}_J[a P_0 + b P_1] \le a \mathcal{L}_J[P_0] + b \mathcal{L}_J[P_1]$. -/
theorem jeffreysDistillDiv_smul_add_smul_le (lam₀ lam₁ : ℝ≥0)
    {π₁ μ₁ P₀ P₁ : Measure α} [IsFiniteMeasure π₁] [IsFiniteMeasure μ₁]
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {a b : ℝ≥0} (hab : a + b = 1) :
    jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ (a • P₀ + b • P₁) ≤
      a * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₀ + b * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₁ := by
  have h1 : klDiv (a • P₀ + b • P₁) π₁ ≤ a * klDiv P₀ π₁ + b * klDiv P₁ π₁ := by
    simpa only [← add_smul, hab, one_smul] using
      klDiv_smul_add_smul_le_add (μ₁ := P₀) (μ₂ := P₁) (ν₁ := π₁) (ν₂ := π₁) hab
  have h2 : klDiv μ₁ (a • P₀ + b • P₁) ≤ a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁ :=
    klDiv_smul_add_smul_right_le hab
  rw [jeffreysDistillDiv_def]
  calc (lam₀ : ℝ≥0∞) * klDiv (a • P₀ + b • P₁) π₁ + (lam₁ : ℝ≥0∞) * klDiv μ₁ (a • P₀ + b • P₁)
      ≤ lam₀ * (a * klDiv P₀ π₁ + b * klDiv P₁ π₁) +
          lam₁ * (a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁) :=
        add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
    _ = a * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₀ + b * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₁ := by
        simp only [jeffreysDistillDiv_def]; ring

/-- **Strict convexity of the Jeffreys distillation functional** `jeffreysDistillDiv` in the
candidate measure $P$ when $\lambda_0 > 0$: for distinct finite measures $P_0 \ne P_1$ with finite
distillation loss and positive weights $a, b > 0$ with $a + b = 1$,
$\mathcal{L}_J[a P_0 + b P_1] < a \mathcal{L}_J[P_0] + b \mathcal{L}_J[P_1]$. -/
theorem jeffreysDistillDiv_smul_add_smul_lt {lam₀ lam₁ : ℝ≥0} (hlam₀ : 0 < lam₀)
    {π₁ μ₁ P₀ P₁ : Measure α} [IsFiniteMeasure π₁] [IsFiniteMeasure μ₁]
    [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] (hne : P₀ ≠ P₁)
    (h₀ : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₀ ≠ ∞)
    (h₁ : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₁ ≠ ∞)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ (a • P₀ + b • P₁) <
      a * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₀ + b * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₁ := by
  rw [jeffreysDistillDiv_def] at h₀ h₁
  have h₀_parts := ENNReal.add_ne_top.mp h₀
  have h₁_parts := ENNReal.add_ne_top.mp h₁
  have hlam₀_ne : (lam₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlam₀.ne'
  have hP₀_fin : klDiv P₀ π₁ ≠ ∞ := fun htop ↦
    h₀_parts.1 (by rw [htop, ENNReal.mul_top hlam₀_ne])
  have hP₁_fin : klDiv P₁ π₁ ≠ ∞ := fun htop ↦
    h₁_parts.1 (by rw [htop, ENNReal.mul_top hlam₀_ne])
  have h1 : (lam₀ : ℝ≥0∞) * klDiv (a • P₀ + b • P₁) π₁ <
      (lam₀ : ℝ≥0∞) * (a * klDiv P₀ π₁ + b * klDiv P₁ π₁) :=
    (ENNReal.mul_lt_mul_iff_right hlam₀_ne ENNReal.coe_ne_top).mpr
      (klDiv_smul_add_smul_left_lt hne hP₀_fin hP₁_fin ha hb hab)
  have h2 : (lam₁ : ℝ≥0∞) * klDiv μ₁ (a • P₀ + b • P₁) ≤
      (lam₁ : ℝ≥0∞) * (a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁) :=
    mul_le_mul_right (klDiv_smul_add_smul_right_le hab) _
  have h2_fin : (lam₁ : ℝ≥0∞) * (a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁) ≠ ∞ := by
    have heq : (lam₁ : ℝ≥0∞) * (a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁) =
        a * (lam₁ * klDiv μ₁ P₀) + b * (lam₁ * klDiv μ₁ P₁) := by ring
    rw [heq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₀_parts.2,
      ENNReal.mul_ne_top ENNReal.coe_ne_top h₁_parts.2⟩
  rw [jeffreysDistillDiv_def]
  calc (lam₀ : ℝ≥0∞) * klDiv (a • P₀ + b • P₁) π₁ + (lam₁ : ℝ≥0∞) * klDiv μ₁ (a • P₀ + b • P₁)
      < (lam₀ : ℝ≥0∞) * (a * klDiv P₀ π₁ + b * klDiv P₁ π₁) +
          (lam₁ : ℝ≥0∞) * (a * klDiv μ₁ P₀ + b * klDiv μ₁ P₁) :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top h2_fin h2) h1 h2
    _ = a * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₀ + b * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P₁ := by
        simp only [jeffreysDistillDiv_def]; ring

/-- **Intermediate two-term distillation bound in $[0, \infty]$**:
any measure $P_*$ satisfying $\mathcal{L}_J[P_*] \le \mathcal{L}_J[\mu_1]$ obeys
$\lambda_0 D_{\mathrm{KL}}(P_* \Vert \pi_1) + \lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P_*) \le
\lambda_0 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem jeffreysDistillDiv_le_mul_klDiv_of_le_self {lam₀ lam₁ : ℝ≥0}
    {π₁ μ₁ PStar : Measure α} [SigmaFinite μ₁]
    (hopt : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ μ₁) :
    lam₀ * klDiv PStar π₁ + lam₁ * klDiv μ₁ PStar ≤ lam₀ * klDiv μ₁ π₁ := by
  rwa [jeffreysDistillDiv_def, jeffreysDistillDiv_self_right] at hopt

/-- **Distillation target divergence reduction bound in $[0, \infty]$**:
when $\lambda_0 > 0$, any measure $P_*$ satisfying $\mathcal{L}_J[P_*] \le \mathcal{L}_J[\mu_1]$
achieves a target KL divergence no larger than that of the empirical reference distribution:
$D_{\mathrm{KL}}(P_* \Vert \pi_1) \le D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem klDiv_le_of_jeffreysDistillDiv_le_self {lam₀ lam₁ : ℝ≥0} (hlam₀ : 0 < lam₀)
    {π₁ μ₁ PStar : Measure α} [SigmaFinite μ₁]
    (hopt : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ μ₁) :
    klDiv PStar π₁ ≤ klDiv μ₁ π₁ := by
  have h1 : (lam₀ : ℝ≥0∞) * klDiv PStar π₁ ≤ (lam₀ : ℝ≥0∞) * klDiv μ₁ π₁ :=
    le_self_add.trans (jeffreysDistillDiv_le_mul_klDiv_of_le_self hopt)
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hlam₀.ne')
    ENNReal.coe_ne_top).mp h1

/-- **Real-valued two-term distillation bound**:
if $\mathcal{L}_J[P_*] \le \mathcal{L}_J[\mu_1]$ in $\mathbb{R}$, then
$\lambda_0 D_{\mathrm{KL}}(P_* \Vert \pi_1) + \lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P_*) \le
\lambda_0 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem jeffreysDistillLoss_le_mul_toReal_klDiv_of_le_self {lam₀ lam₁ : ℝ}
    {π₁ μ₁ PStar : Measure α} [SigmaFinite μ₁]
    (hopt : jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ μ₁) :
    lam₀ * (klDiv PStar π₁).toReal + lam₁ * (klDiv μ₁ PStar).toReal ≤
      lam₀ * (klDiv μ₁ π₁).toReal := by
  rwa [jeffreysDistillLoss_def, jeffreysDistillLoss_self_right] at hopt

/-- **Real-valued distillation target divergence reduction bound**:
for $\lambda_0 > 0$ and $\lambda_1 \ge 0$, any measure $P_*$ satisfying
$\mathcal{L}_J[P_*] \le \mathcal{L}_J[\mu_1]$ obeys
$D_{\mathrm{KL}}(P_* \Vert \pi_1) \le D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem toReal_klDiv_le_of_jeffreysDistillLoss_le_self {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) {π₁ μ₁ PStar : Measure α} [SigmaFinite μ₁]
    (hopt : jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ μ₁) :
    (klDiv PStar π₁).toReal ≤ (klDiv μ₁ π₁).toReal := by
  have h1 := jeffreysDistillLoss_le_mul_toReal_klDiv_of_le_self hopt
  have h2 : 0 ≤ lam₁ * (klDiv μ₁ PStar).toReal := mul_nonneg hlam₁ ENNReal.toReal_nonneg
  exact le_of_mul_le_mul_left (by linarith) hlam₀

/-- **Strict distillation improvement when $P_* \ne \mu_1$**:
for $\lambda_0 > 0$, $\lambda_1 > 0$, and finite measures $\mu_1, P_*$ with $P_* \ne \mu_1$ and
$D_{\mathrm{KL}}(\mu_1 \Vert P_*) < \infty$, any $P_*$ satisfying
$\mathcal{L}_J[P_*] \le \mathcal{L}_J[\mu_1]$ achieves a strictly smaller target KL divergence:
$D_{\mathrm{KL}}(P_* \Vert \pi_1) < D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem toReal_klDiv_lt_of_jeffreysDistillLoss_le_self {lam₀ lam₁ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) {π₁ μ₁ PStar : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure PStar]
    (hfin : klDiv μ₁ PStar ≠ ∞) (hne : PStar ≠ μ₁)
    (hopt : jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ μ₁) :
    (klDiv PStar π₁).toReal < (klDiv μ₁ π₁).toReal := by
  have h1 := jeffreysDistillLoss_le_mul_toReal_klDiv_of_le_self hopt
  have hkl_pos : 0 < (klDiv μ₁ PStar).toReal :=
    ENNReal.toReal_pos ((klDiv_eq_zero_iff (μ := μ₁) (ν := PStar)).not.mpr hne.symm) hfin
  have h2 : 0 < lam₁ * (klDiv μ₁ PStar).toReal := mul_pos hlam₁ hkl_pos
  exact lt_of_mul_lt_mul_left (by linarith) hlam₀.le

/-! ### Section III.B: General-Measure-Space Theorem 1 (Existence, Uniqueness, Optimality) -/

/-- The Radon–Nikodym density of a probability measure `μ ≪ ν` integrates to `1` w.r.t. `ν`. -/
private lemma integral_toReal_rnDeriv_eq_one {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν) :
    ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
  have hmeas : Measurable (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hmeas.aestronglyMeasurable]
  have hcongr : (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) =ᵐ[ν] μ.rnDeriv ν :=
    (Measure.rnDeriv_lt_top μ ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne
  rw [lintegral_congr_ae hcongr, Measure.lintegral_rnDeriv hac, measure_univ, ENNReal.toReal_one]

/-- Integrability of a nonnegative measurable function from finiteness of its `ENNReal.ofReal`
Lebesgue integral. -/
private lemma integrable_of_lintegral_ofReal_ne_top {ν : Measure α} {f : α → ℝ}
    (hmeas : Measurable f) (hnonneg : ∀ x, 0 ≤ f x)
    (hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ∞) :
    Integrable f ν := by
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
    ext x
    rw [Real.eNorm_eq_ofReal (hnonneg x)]
  rw [heq]
  exact hfin.lt_top

/-- **General-measure-space existence and uniqueness of the Euler–Lagrange normalizing constant**:
for any probability measures $\pi_1, \mu_1$ on an arbitrary measurable space with
$\mu_1 \ll \pi_1$, $\lambda_0 > 0$, and $\lambda_1 \ge 0$, there exists a unique $c_* \in
\mathbb{R}$ such that
$\int p_*\bigl(1, \frac{\mathrm{d}\mu_1}{\mathrm{d}\pi_1}(x), c_*\bigr)\,\mathrm{d}\pi_1(x) = 1$.
-/
theorem existsUnique_eulerLagrange_normalizingConstant {π₁ μ₁ : Measure α}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure μ₁] (hac : μ₁ ≪ π₁)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) :
    ∃! cStar : ℝ,
      ∫ x, jeffreysOptimalPointDensity lam₀ lam₁ 1 (μ₁.rnDeriv π₁ x).toReal cStar ∂π₁ = 1 := by
  set m₁ : α → ℝ := fun x ↦ (μ₁.rnDeriv π₁ x).toReal
  have hm₁_meas : Measurable m₁ := (Measure.measurable_rnDeriv μ₁ π₁).ennreal_toReal
  have hm₁_nonneg : ∀ x, 0 ≤ m₁ x := fun _ ↦ ENNReal.toReal_nonneg
  have hm₁_int : Integrable m₁ π₁ := Measure.integrable_toReal_rnDeriv
  have hm₁_integral : ∫ x, m₁ x ∂π₁ = 1 := integral_toReal_rnDeriv_eq_one hac
  set q : ℝ → α → ℝ := fun c x ↦ jeffreysOptimalPointDensity lam₀ lam₁ 1 (m₁ x) c
  have hq_meas : ∀ c, Measurable (q c) := fun c ↦
    measurable_jeffreysOptimalPointDensity_comp hlam₀ hlam₁ hm₁_meas hm₁_nonneg c
  have hq_pos : ∀ c x, 0 < q c x := fun c x ↦
    (jeffreysOptimalPointDensity_spec hlam₀ hlam₁ zero_lt_one (hm₁_nonneg x) c).1
  have hq_int : ∀ c, Integrable (q c) π₁ := by
    intro c
    have hdom : Integrable (fun x ↦ Real.exp ((c + lam₁) / lam₀) + m₁ x) π₁ :=
      (integrable_const _).add hm₁_int
    refine hdom.mono' (hq_meas c).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hq_pos c x).le]
    simpa only [div_one, one_mul] using
      jeffreysOptimalPointDensity_le_exp_add hlam₀ hlam₁ (hm₁_nonneg x) zero_lt_one c
  set S : ℝ → ℝ := fun c ↦ ∫ x, q c x ∂π₁
  have hS_mono : StrictMono S := by
    intro c₁ c₂ hc
    have hpt : ∀ x, q c₁ x < q c₂ x := fun x ↦
      strictMono_jeffreysOptimalPointDensity hlam₀ hlam₁ zero_lt_one (hm₁_nonneg x) hc
    have hle : S c₁ ≤ S c₂ := integral_mono (hq_int c₁) (hq_int c₂) fun x ↦ (hpt x).le
    refine hle.lt_of_ne fun heq ↦ ?_
    have hae : q c₁ =ᵐ[π₁] q c₂ :=
      (integral_eq_iff_of_ae_le (hq_int c₁) (hq_int c₂)
        (Filter.Eventually.of_forall fun x ↦ (hpt x).le)).mp heq
    have hfalse : ∀ᵐ _ ∂π₁, False := hae.mono fun x hx ↦ (hpt x).ne hx
    simp [ae_iff] at hfalse
  set c_low : ℝ := -4 * lam₁ - lam₀ * Real.log 2
  have hc_low_le : c_low ≤ 0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [c_low]
    nlinarith
  have hS_cont : ContinuousOn S (Set.Icc c_low 0) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun x ↦ Real.exp (lam₁ / lam₀) + m₁ x)
      (fun c _ ↦ (hq_meas c).aestronglyMeasurable)
      (fun c hc ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((integrable_const _).add hm₁_int)
      (Filter.Eventually.of_forall fun x ↦
        (continuous_jeffreysOptimalPointDensity hlam₀ hlam₁ zero_lt_one
          (hm₁_nonneg x)).continuousOn)
    rw [Real.norm_of_nonneg (hq_pos c x).le]
    have h1 := jeffreysOptimalPointDensity_le_exp_add hlam₀ hlam₁ (hm₁_nonneg x) zero_lt_one c
    have hexp : Real.exp ((c + lam₁ / 1) / lam₀) ≤ Real.exp (lam₁ / lam₀) := by
      apply Real.exp_le_exp.mpr
      rw [div_one]
      exact div_le_div_of_nonneg_right (by linarith [hc.2]) hlam₀.le
    linarith
  have hS_low : S c_low ≤ 1 := by
    have hpt : ∀ x, q c_low x ≤ (1 / 2 : ℝ) + (1 / 4 : ℝ) * m₁ x := by
      intro x
      have h1 := jeffreysOptimalPointDensity_le_exp_add hlam₀ hlam₁ (hm₁_nonneg x)
        (show (0 : ℝ) < 1 / 4 by norm_num) c_low
      have hexp_arg : (c_low + lam₁ / (1 / 4 : ℝ)) / lam₀ = -Real.log 2 := by
        dsimp [c_low]
        field_simp [hlam₀.ne']
        ring
      rw [hexp_arg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    have hint_rhs : Integrable (fun x ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * m₁ x) π₁ :=
      (integrable_const _).add (hm₁_int.const_mul _)
    calc S c_low ≤ ∫ x, ((1 / 2 : ℝ) + (1 / 4 : ℝ) * m₁ x) ∂π₁ :=
          integral_mono (hq_int c_low) hint_rhs hpt
      _ = (1 / 2 : ℝ) + (1 / 4 : ℝ) * ∫ x, m₁ x ∂π₁ := by
          rw [integral_add (integrable_const _) (hm₁_int.const_mul _),
            integral_const, integral_const_mul]
          simp
      _ ≤ 1 := by rw [hm₁_integral]; norm_num
  have hS_high : 1 ≤ S 0 := by
    have hpt : ∀ x, (1 : ℝ) ≤ q 0 x := fun x ↦ by
      simpa only [zero_div, Real.exp_zero] using
        exp_div_le_jeffreysOptimalPointDensity hlam₀ hlam₁ (hm₁_nonneg x) 0
    calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂π₁ := by simp
      _ ≤ S 0 := integral_mono (integrable_const _) (hq_int 0) hpt
  obtain ⟨cStar, _, hcStar⟩ := intermediate_value_Icc hc_low_le hS_cont ⟨hS_low, hS_high⟩
  exact ⟨cStar, hcStar, fun c' hc' ↦ hS_mono.injective (hc'.trans hcStar.symm)⟩

/-- Pointwise domination bound for $q \cdot \phi_{\mathrm{KL}}(m / q)$ whenever
$q \ge e^{c / \lambda_0} > 0$ and $m \ge 0$. -/
private lemma mul_klFun_div_le_of_exp_le {m q b : ℝ} (hm : 0 ≤ m) (hq : 0 < q)
    (hb : Real.exp b ≤ q) :
    q * klFun (m / q) ≤ klFun m + |b| * m + q := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp only [zero_div, klFun_zero, mul_one, mul_zero, add_zero]
    linarith
  · have hlog_ge : b ≤ Real.log q := by
      have := Real.log_le_log (Real.exp_pos b) hb
      rwa [Real.log_exp] at this
    have hneg_log : -Real.log q ≤ |b| := by
      have h1 : -Real.log q ≤ -b := neg_le_neg hlog_ge
      exact h1.trans (neg_le_abs b)
    have hid : q * klFun (m / q) = klFun m - 1 - m * Real.log q + q := by
      simp only [klFun_apply]
      rw [Real.log_div hm_pos.ne' hq.ne']
      field_simp [hq.ne']
      ring
    have hmul : -m * Real.log q ≤ |b| * m := by
      nlinarith [mul_le_mul_of_nonneg_left hneg_log hm_pos.le]
    linarith

/-- Pointwise Bregman supporting-hyperplane inequality for the mass-normalized Jeffreys KL
integrand $g(m, r) = \lambda_0 \phi_{\mathrm{KL}}(r) + \lambda_1 r \phi_{\mathrm{KL}}(m / r)$,
valid for ALL $p \ge 0$, $q > 0$, $m \ge 0$ satisfying $m = 0 \lor 0 < p$. -/
private lemma jeffreysKlFun_supporting_le {lam₀ lam₁ m q p c : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 ≤ lam₁) (hm : 0 ≤ m) (hq : 0 < q) (hp : 0 ≤ p)
    (hmp : m = 0 ∨ 0 < p) (hEL : lam₀ * Real.log q - lam₁ * m / q = c) :
    lam₀ * klFun q + lam₁ * (q * klFun (m / q)) + (c + lam₁) * (p - q) ≤
      lam₀ * klFun p + lam₁ * (p * klFun (m / p)) := by
  have hkl_pq : 0 ≤ lam₀ * q * klFun (p / q) :=
    mul_nonneg (mul_pos hlam₀ hq).le (klFun_nonneg (div_nonneg hp hq.le))
  rcases hmp with rfl | hp_pos
  · simp only [zero_div, klFun_zero, mul_one, mul_zero, zero_div, sub_zero] at hEL ⊢
    have hdiff :
        (lam₀ * klFun p + lam₁ * p) - (lam₀ * klFun q + lam₁ * q + (c + lam₁) * (p - q)) =
          lam₀ * q * klFun (p / q) := by
      rcases hp.eq_or_lt with rfl | hp_pos
      · simp only [klFun_zero, zero_div, mul_one, ← hEL]
        simp only [klFun_apply]
        ring
      · simp only [klFun_apply, ← hEL]
        rw [Real.log_div hp_pos.ne' hq.ne']
        field_simp [hq.ne']
        ring
    linarith
  · rcases hm.eq_or_lt with rfl | hm_pos
    · simp only [zero_div, klFun_zero, mul_one, mul_zero, zero_div, sub_zero] at hEL ⊢
      have hdiff :
          (lam₀ * klFun p + lam₁ * p) - (lam₀ * klFun q + lam₁ * q + (c + lam₁) * (p - q)) =
            lam₀ * q * klFun (p / q) := by
        simp only [klFun_apply, ← hEL]
        rw [Real.log_div hp_pos.ne' hq.ne']
        field_simp [hq.ne']
        ring
      linarith
    · have hkl_qp : 0 ≤ lam₁ * m * (p / q) * klFun (q / p) :=
        mul_nonneg (mul_nonneg (mul_nonneg hlam₁ hm_pos.le) (div_pos hp_pos hq).le)
          (klFun_nonneg (div_pos hq hp_pos).le)
      have hdiff :
          (lam₀ * klFun p + lam₁ * (p * klFun (m / p))) -
              (lam₀ * klFun q + lam₁ * (q * klFun (m / q)) + (c + lam₁) * (p - q)) =
            lam₀ * q * klFun (p / q) + lam₁ * m * (p / q) * klFun (q / p) := by
        simp only [klFun_apply, ← hEL]
        rw [Real.log_div hm_pos.ne' hp_pos.ne', Real.log_div hm_pos.ne' hq.ne',
          Real.log_div hp_pos.ne' hq.ne', Real.log_div hq.ne' hp_pos.ne']
        field_simp [hq.ne', hp_pos.ne']
        ring
      linarith

/-- Expresses `klDiv μ₁ P` as a Lebesgue integral over a dominating reference measure `π₁` when
`μ₁ ≪ P` and `P ≪ π₁`, and records the a.e. support condition `m₁ x = 0 ∨ 0 < p x`. -/
private lemma klDiv_eq_lintegral_mul_klFun_div_of_ac {μ₁ P π₁ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure P] [IsFiniteMeasure π₁]
    (hμ₁P : μ₁ ≪ P) (hPπ : P ≪ π₁) :
    (∀ᵐ x ∂π₁, (μ₁.rnDeriv π₁ x).toReal = 0 ∨ 0 < (P.rnDeriv π₁ x).toReal) ∧
      klDiv μ₁ P = ∫⁻ x, ENNReal.ofReal ((P.rnDeriv π₁ x).toReal *
        klFun ((μ₁.rnDeriv π₁ x).toReal / (P.rnDeriv π₁ x).toReal)) ∂π₁ := by
  have hchain := Measure.rnDeriv_mul_rnDeriv (κ := π₁) hμ₁P
  have hP_lt := Measure.rnDeriv_lt_top P π₁
  have hsupp : ∀ᵐ x ∂π₁, (μ₁.rnDeriv π₁ x).toReal = 0 ∨ 0 < (P.rnDeriv π₁ x).toReal := by
    filter_upwards [hchain, hP_lt] with x hx hPx
    simp only [Pi.mul_apply] at hx
    rcases eq_or_ne (P.rnDeriv π₁ x) 0 with h0 | hne0
    · left
      rw [h0, mul_zero] at hx
      rw [← hx, ENNReal.toReal_zero]
    · right
      exact ENNReal.toReal_pos hne0 hPx.ne
  refine ⟨hsupp, ?_⟩
  rw [klDiv_eq_lintegral_klFun_of_ac hμ₁P]
  have hmeas_kl : Measurable (fun x ↦ ENNReal.ofReal (klFun (μ₁.rnDeriv P x).toReal)) :=
    (measurable_klFun.comp (Measure.measurable_rnDeriv μ₁ P).ennreal_toReal).ennreal_ofReal
  have hlint := lintegral_withDensity_eq_lintegral_mul π₁ (Measure.measurable_rnDeriv P π₁) hmeas_kl
  rw [Measure.withDensity_rnDeriv_eq P π₁ hPπ] at hlint
  rw [hlint]
  refine lintegral_congr_ae ?_
  filter_upwards [hchain, hP_lt] with x hx hPx
  simp only [Pi.mul_apply] at hx ⊢
  rcases eq_or_ne (P.rnDeriv π₁ x) 0 with h0 | hne0
  · simp [h0]
  · have hP_pos : 0 < (P.rnDeriv π₁ x).toReal := ENNReal.toReal_pos hne0 hPx.ne
    have hratio :
        (μ₁.rnDeriv P x).toReal = (μ₁.rnDeriv π₁ x).toReal / (P.rnDeriv π₁ x).toReal :=
      eq_div_of_mul_eq hP_pos.ne' (by rw [← ENNReal.toReal_mul, hx])
    rw [hratio, ENNReal.ofReal_mul hP_pos.le, ENNReal.ofReal_toReal hPx.ne]

/-- **Theorem 1 (`\label{theorem: correct}`) in full general-measure-space generality**:
for arbitrary probability measures $\pi_1, \mu_1$ on any measurable space $(\alpha, \mathcal{F})$
with $D_{\mathrm{KL}}(\mu_1 \Vert \pi_1) < \infty$ and weights $\lambda_0 > 0$,
$\lambda_1 \ge 0$, there exists a unique global probability-measure minimizer $P_*$ (with unique
normalizing constant $c_* \in \mathbb{R}$) of the Jeffreys distillation functional
$\mathcal{L}_J[P] = \lambda_0 D_{\mathrm{KL}}(P \Vert \pi_1) +
\lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P)$, characterized $\pi_1$-a.e. by the Euler–Lagrange
equation
$\lambda_0 \log \frac{\mathrm{d}P_*}{\mathrm{d}\pi_1} -
\lambda_1 \frac{\mathrm{d}\mu_1 / \mathrm{d}\pi_1}{\mathrm{d}P_* / \mathrm{d}\pi_1} = c_*$,
satisfying $\mathcal{L}_J[P_*] < \infty$, global optimality and uniqueness over all probability
measures $P$, the target KL reduction $D_{\mathrm{KL}}(P_* \Vert \pi_1) \le
D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$, and strict improvement
$D_{\mathrm{KL}}(P_* \Vert \pi_1) < D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$ whenever $\lambda_1 > 0$
and $\mu_1 \ne \pi_1$. -/
theorem existsUnique_jeffreysDistillDiv_minimizer {π₁ μ₁ : Measure α}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure μ₁]
    (hfin : klDiv μ₁ π₁ ≠ ∞) {lam₀ lam₁ : ℝ≥0} (hlam₀ : 0 < lam₀) :
    ∃ (PStar : Measure α) (cStar : ℝ),
      IsProbabilityMeasure PStar ∧
      PStar = π₁.withDensity (fun x ↦ ENNReal.ofReal
        (jeffreysOptimalPointDensity lam₀ lam₁ 1 (μ₁.rnDeriv π₁ x).toReal cStar)) ∧
      (∀ᵐ x ∂π₁, jeffreysEulerLagrangeLHS lam₀ lam₁ 1
        (μ₁.rnDeriv π₁ x).toReal (PStar.rnDeriv π₁ x).toReal = cStar) ∧
      jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≠ ∞ ∧
      (∀ (P : Measure α) [IsProbabilityMeasure P],
        jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P) ∧
      (∀ (P : Measure α) [IsProbabilityMeasure P],
        jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar →
          P = PStar) ∧
      klDiv PStar π₁ ≤ klDiv μ₁ π₁ ∧
      (0 < lam₁ → μ₁ ≠ π₁ → klDiv PStar π₁ < klDiv μ₁ π₁) := by
  have hlam₀_r : 0 < (lam₀ : ℝ) := NNReal.coe_pos.mpr hlam₀
  have hlam₁_r : 0 ≤ (lam₁ : ℝ) := lam₁.coe_nonneg
  have hμ₁_ac : μ₁ ≪ π₁ := (klDiv_ne_top_iff.mp hfin).1
  set m₁ : α → ℝ := fun x ↦ (μ₁.rnDeriv π₁ x).toReal
  have hm₁_meas : Measurable m₁ := (Measure.measurable_rnDeriv μ₁ π₁).ennreal_toReal
  have hm₁_nonneg : ∀ x, 0 ≤ m₁ x := fun _ ↦ ENNReal.toReal_nonneg
  have hm₁_int : Integrable m₁ π₁ := Measure.integrable_toReal_rnDeriv
  have hm₁_integral : ∫ x, m₁ x ∂π₁ = 1 := integral_toReal_rnDeriv_eq_one hμ₁_ac
  obtain ⟨cStar, hcStar_eq, -⟩ :=
    existsUnique_eulerLagrange_normalizingConstant hμ₁_ac hlam₀_r hlam₁_r
  set q : α → ℝ := fun x ↦ jeffreysOptimalPointDensity lam₀ lam₁ 1 (m₁ x) cStar
  have hq_meas : Measurable q :=
    measurable_jeffreysOptimalPointDensity_comp hlam₀_r hlam₁_r hm₁_meas hm₁_nonneg cStar
  have hq_spec : ∀ x, 0 < q x ∧ jeffreysEulerLagrangeLHS lam₀ lam₁ 1 (m₁ x) (q x) = cStar :=
    fun x ↦ jeffreysOptimalPointDensity_spec hlam₀_r hlam₁_r zero_lt_one (hm₁_nonneg x) cStar
  have hq_pos : ∀ x, 0 < q x := fun x ↦ (hq_spec x).1
  have hq_EL : ∀ x, (lam₀ : ℝ) * Real.log (q x) - (lam₁ : ℝ) * m₁ x / q x = cStar := fun x ↦ by
    simpa only [jeffreysEulerLagrangeLHS_apply, div_one] using (hq_spec x).2
  have hq_lower : ∀ x, Real.exp (cStar / lam₀) ≤ q x := fun x ↦
    exp_div_le_jeffreysOptimalPointDensity hlam₀_r hlam₁_r (hm₁_nonneg x) cStar
  have hq_int : Integrable q π₁ := by
    have hdom : Integrable (fun x ↦ Real.exp ((cStar + lam₁) / lam₀) + m₁ x) π₁ :=
      (integrable_const _).add hm₁_int
    refine hdom.mono' hq_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hq_pos x).le]
    simpa only [div_one, one_mul] using
      jeffreysOptimalPointDensity_le_exp_add hlam₀_r hlam₁_r (hm₁_nonneg x) zero_lt_one cStar
  set PStar : Measure α := π₁.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hPStar_prob : IsProbabilityMeasure PStar := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int
        (Filter.Eventually.of_forall fun x ↦ (hq_pos x).le),
      hcStar_eq, ENNReal.ofReal_one]
  have hPStar_rn : ∀ᵐ x ∂π₁, (PStar.rnDeriv π₁ x).toReal = q x := by
    filter_upwards [Measure.rnDeriv_withDensity π₁ hq_meas.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hq_pos x).le]
  have hPStar_EL_ae : ∀ᵐ x ∂π₁,
      jeffreysEulerLagrangeLHS lam₀ lam₁ 1 (m₁ x) (PStar.rnDeriv π₁ x).toReal = cStar :=
    hPStar_rn.mono fun x hx ↦ by rw [hx]; exact (hq_spec x).2
  -- Reverse KL term for PStar: exact linear combination of q, m₁, and 1
  have hPStar_ac : PStar ≪ π₁ := withDensity_absolutelyContinuous _ _
  have hkl_q_int : Integrable (fun x ↦ klFun (q x)) π₁ := by
    have heq : (fun x ↦ klFun (q x)) =
        fun x ↦ (cStar / lam₀ - 1) * q x + ((lam₁ : ℝ) / lam₀) * m₁ x + 1 := by
      ext x
      have hmul : (lam₀ : ℝ) * (q x * Real.log (q x)) = cStar * q x + lam₁ * m₁ x := by
        have h1 := hq_EL x; have hqne := (hq_pos x).ne'; field_simp [hqne] at h1; linarith
      have hqlog : q x * Real.log (q x) = (cStar / lam₀) * q x + (lam₁ / lam₀) * m₁ x := by
        have := hlam₀_r.ne'; field_simp at hmul ⊢; linarith
      simp only [klFun_apply, hqlog]; ring
    rw [heq]
    exact ((hq_int.const_mul _).add (hm₁_int.const_mul _)).add (integrable_const _)
  have hkl_PStar_π₁_eq : klDiv PStar π₁ = ENNReal.ofReal (∫ x, klFun (q x) ∂π₁) := by
    rw [klDiv_eq_lintegral_klFun_of_ac hPStar_ac,
      ofReal_integral_eq_lintegral_ofReal hkl_q_int
        (Filter.Eventually.of_forall fun x ↦ klFun_nonneg (hq_pos x).le)]
    exact lintegral_congr_ae (hPStar_rn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hkl_PStar_π₁_fin : klDiv PStar π₁ ≠ ∞ := by rw [hkl_PStar_π₁_eq]; exact ENNReal.ofReal_ne_top
  have hkl_PStar_π₁_toReal : (klDiv PStar π₁).toReal = ∫ x, klFun (q x) ∂π₁ := by
    rw [hkl_PStar_π₁_eq, ENNReal.toReal_ofReal
      (integral_nonneg fun x ↦ klFun_nonneg (hq_pos x).le)]
  -- Forward KL term for PStar: π₁ ≪ PStar, domination by klFun m₁ + |cStar/lam₀| * m₁ + q
  have hπ₁_PStar_ac : π₁ ≪ PStar := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
    have hlow_pos : 0 < ENNReal.ofReal (Real.exp (cStar / lam₀)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hle : ENNReal.ofReal (Real.exp (cStar / lam₀)) * π₁ s ≤ PStar s := by
      rw [withDensity_apply _ hs, ← setLIntegral_const]
      exact setLIntegral_mono_ae hq_meas.ennreal_ofReal.aemeasurable
        (Filter.Eventually.of_forall fun x _ ↦ ENNReal.ofReal_le_ofReal (hq_lower x))
    rw [hPs, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left hlow_pos.ne'
  have hμ₁_PStar_ac : μ₁ ≪ PStar := hμ₁_ac.trans hπ₁_PStar_ac
  have hkl_m₁_int : Integrable (fun x ↦ klFun (m₁ x)) π₁ := by
    refine integrable_of_lintegral_ofReal_ne_top (measurable_klFun.comp hm₁_meas)
      (fun x ↦ klFun_nonneg (hm₁_nonneg x)) ?_
    rwa [← klDiv_eq_lintegral_klFun_of_ac hμ₁_ac]
  have hkl_fwd_q_meas : Measurable (fun x ↦ q x * klFun (m₁ x / q x)) :=
    hq_meas.mul (measurable_klFun.comp (hm₁_meas.div hq_meas))
  have hkl_fwd_q_nonneg : ∀ x, 0 ≤ q x * klFun (m₁ x / q x) := fun x ↦
    mul_nonneg (hq_pos x).le (klFun_nonneg (div_nonneg (hm₁_nonneg x) (hq_pos x).le))
  have hkl_fwd_q_int : Integrable (fun x ↦ q x * klFun (m₁ x / q x)) π₁ := by
    have hdom : Integrable (fun x ↦ klFun (m₁ x) + |cStar / lam₀| * m₁ x + q x) π₁ :=
      (hkl_m₁_int.add (hm₁_int.const_mul _)).add hq_int
    refine hdom.mono' hkl_fwd_q_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hkl_fwd_q_nonneg x)]
    exact mul_klFun_div_le_of_exp_le (hm₁_nonneg x) (hq_pos x) (hq_lower x)
  have hkl_μ₁_PStar_eq : klDiv μ₁ PStar = ENNReal.ofReal (∫ x, q x * klFun (m₁ x / q x) ∂π₁) := by
    have hrep := (klDiv_eq_lintegral_mul_klFun_div_of_ac hμ₁_PStar_ac hPStar_ac).2
    rw [hrep, ofReal_integral_eq_lintegral_ofReal hkl_fwd_q_int
      (Filter.Eventually.of_forall hkl_fwd_q_nonneg)]
    exact lintegral_congr_ae (hPStar_rn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hkl_μ₁_PStar_fin : klDiv μ₁ PStar ≠ ∞ := by
    rw [hkl_μ₁_PStar_eq]; exact ENNReal.ofReal_ne_top
  have hkl_μ₁_PStar_toReal : (klDiv μ₁ PStar).toReal = ∫ x, q x * klFun (m₁ x / q x) ∂π₁ := by
    rw [hkl_μ₁_PStar_eq, ENNReal.toReal_ofReal (integral_nonneg hkl_fwd_q_nonneg)]
  have hPStar_fin : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≠ ∞ := by
    rw [jeffreysDistillDiv_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_PStar_π₁_fin,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_μ₁_PStar_fin⟩
  -- Global optimality over all probability measures P
  have hopt : ∀ (P : Measure α) [IsProbabilityMeasure P],
      jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P := by
    intro P _
    by_cases hP_top : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P = ∞
    · rw [hP_top]; exact le_top
    rcases eq_or_ne lam₁ 0 with rfl | hlam₁_ne
    · -- Pure reverse KL (lam₁ = 0): q is constant = 1, so PStar = π₁ and L_J[PStar] = 0
      have hq_const : ∀ x, q x = Real.exp (cStar / lam₀) := fun x ↦ by
        have h1 := hq_EL x
        simp only [NNReal.coe_zero, zero_mul, zero_div, sub_zero] at h1
        have hlog : Real.log (q x) = cStar / lam₀ := eq_div_of_mul_eq hlam₀_r.ne' (by linarith)
        rw [← Real.exp_log (hq_pos x), hlog]
      have hexp1 : Real.exp (cStar / lam₀) = 1 := by
        have h1 : ∫ x, q x ∂π₁ = Real.exp (cStar / lam₀) := by
          simp [hq_const]
        linarith
      have hq1 : ∀ x, q x = 1 := fun x ↦ (hq_const x).trans hexp1
      have hPStar_eq_π₁ : PStar = π₁ := by
        change π₁.withDensity (fun x ↦ ENNReal.ofReal (q x)) = π₁
        simp [hq1]
      rw [jeffreysDistillDiv_def, hPStar_eq_π₁, klDiv_self, ENNReal.coe_zero, mul_zero,
        zero_mul, add_zero]
      exact bot_le
    · -- General case (lam₀ > 0 and lam₁ > 0): integrate the pointwise Bregman inequality
      have hP_parts := ENNReal.add_ne_top.mp (by rwa [jeffreysDistillDiv_def] at hP_top)
      have hlam₀_ne : (lam₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlam₀.ne'
      have hlam₁_enn : (lam₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlam₁_ne
      have hPπ_fin : klDiv P π₁ ≠ ∞ := fun ht ↦
        hP_parts.1 (by rw [ht, ENNReal.mul_top hlam₀_ne])
      have hμ₁P_fin : klDiv μ₁ P ≠ ∞ := fun ht ↦
        hP_parts.2 (by rw [ht, ENNReal.mul_top hlam₁_enn])
      have hP_ac : P ≪ π₁ := (klDiv_ne_top_iff.mp hPπ_fin).1
      have hμ₁P_ac : μ₁ ≪ P := (klDiv_ne_top_iff.mp hμ₁P_fin).1
      set p : α → ℝ := fun x ↦ (P.rnDeriv π₁ x).toReal
      have hp_meas : Measurable p := (Measure.measurable_rnDeriv P π₁).ennreal_toReal
      have hp_nonneg : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
      have hp_int : Integrable p π₁ := Measure.integrable_toReal_rnDeriv
      have hp_integral : ∫ x, p x ∂π₁ = 1 := integral_toReal_rnDeriv_eq_one hP_ac
      have hkl_p_int : Integrable (fun x ↦ klFun (p x)) π₁ := by
        refine integrable_of_lintegral_ofReal_ne_top (measurable_klFun.comp hp_meas)
          (fun x ↦ klFun_nonneg (hp_nonneg x)) ?_
        rwa [← klDiv_eq_lintegral_klFun_of_ac hP_ac]
      have hkl_P_π₁_toReal : (klDiv P π₁).toReal = ∫ x, klFun (p x) ∂π₁ :=
        toReal_klDiv_eq_integral_klFun hP_ac
      have hrepP := klDiv_eq_lintegral_mul_klFun_div_of_ac hμ₁P_ac hP_ac
      have hkl_fwd_p_meas : Measurable (fun x ↦ p x * klFun (m₁ x / p x)) :=
        hp_meas.mul (measurable_klFun.comp (hm₁_meas.div hp_meas))
      have hkl_fwd_p_nonneg : ∀ x, 0 ≤ p x * klFun (m₁ x / p x) := fun x ↦
        mul_nonneg (hp_nonneg x) (klFun_nonneg (div_nonneg (hm₁_nonneg x) (hp_nonneg x)))
      have hkl_fwd_p_int : Integrable (fun x ↦ p x * klFun (m₁ x / p x)) π₁ := by
        refine integrable_of_lintegral_ofReal_ne_top hkl_fwd_p_meas hkl_fwd_p_nonneg ?_
        rwa [← hrepP.2]
      have hkl_μ₁_P_toReal : (klDiv μ₁ P).toReal = ∫ x, p x * klFun (m₁ x / p x) ∂π₁ := by
        rw [hrepP.2, ← ofReal_integral_eq_lintegral_ofReal hkl_fwd_p_int
          (Filter.Eventually.of_forall hkl_fwd_p_nonneg),
          ENNReal.toReal_ofReal (integral_nonneg hkl_fwd_p_nonneg)]
      have hint_gStar : Integrable
          (fun x ↦ (lam₀ : ℝ) * klFun (q x) + (lam₁ : ℝ) * (q x * klFun (m₁ x / q x))) π₁ :=
        (hkl_q_int.const_mul _).add (hkl_fwd_q_int.const_mul _)
      have hint_gP : Integrable
          (fun x ↦ (lam₀ : ℝ) * klFun (p x) + (lam₁ : ℝ) * (p x * klFun (m₁ x / p x))) π₁ :=
        (hkl_p_int.const_mul _).add (hkl_fwd_p_int.const_mul _)
      have hint_lin : Integrable (fun x ↦ (cStar + lam₁) * (p x - q x)) π₁ :=
        (hp_int.sub hq_int).const_mul _
      have hpt_ae : ∀ᵐ x ∂π₁,
          (lam₀ : ℝ) * klFun (q x) + (lam₁ : ℝ) * (q x * klFun (m₁ x / q x)) +
            (cStar + lam₁) * (p x - q x) ≤
          (lam₀ : ℝ) * klFun (p x) + (lam₁ : ℝ) * (p x * klFun (m₁ x / p x)) :=
        hrepP.1.mono fun x hx ↦
          jeffreysKlFun_supporting_le hlam₀_r hlam₁_r (hm₁_nonneg x) (hq_pos x) (hp_nonneg x)
            hx (hq_EL x)
      have hmono := integral_mono_ae (hint_gStar.add hint_lin) hint_gP hpt_ae
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint_gStar hint_lin, integral_const_mul, integral_sub hp_int hq_int,
        hp_integral, hcStar_eq, sub_self, mul_zero, add_zero,
        integral_add (hkl_q_int.const_mul _) (hkl_fwd_q_int.const_mul _),
        integral_add (hkl_p_int.const_mul _) (hkl_fwd_p_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      rw [← ENNReal.toReal_le_toReal hPStar_fin hP_top,
        toReal_jeffreysDistillDiv lam₀ lam₁ hkl_PStar_π₁_fin hkl_μ₁_PStar_fin,
        toReal_jeffreysDistillDiv lam₀ lam₁ hPπ_fin hμ₁P_fin,
        jeffreysDistillLoss_def, jeffreysDistillLoss_def,
        hkl_PStar_π₁_toReal, hkl_μ₁_PStar_toReal, hkl_P_π₁_toReal, hkl_μ₁_P_toReal]
      exact hmono
  -- Uniqueness from measure-level strict convexity
  have huniq : ∀ (P : Measure α) [IsProbabilityMeasure P],
      jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P ≤ jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar →
        P = PStar := by
    intro P _ hPle
    by_contra hne
    have hP_fin : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P ≠ ∞ := ne_top_of_le_ne_top hPStar_fin hPle
    have hhalf_pos : (0 : ℝ≥0) < 2⁻¹ := by norm_num
    have hhalf_sum : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
    have hhalf_enn : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, hhalf_sum, ENNReal.coe_one]
    set M : Measure α := (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • PStar
    have hM_prob : IsProbabilityMeasure M := by
      refine ⟨?_⟩
      dsimp [M]
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
        smul_eq_mul, mul_one, hhalf_enn]
    have hM_ge : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤
        jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ M := hopt M
    have hM_lt : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ M <
        (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P +
          (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar :=
      jeffreysDistillDiv_smul_add_smul_lt hlam₀ hne hP_fin hPStar_fin
        hhalf_pos hhalf_pos hhalf_sum
    have hM_le : (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P +
          (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar ≤
        jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar := by
      calc (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P +
            (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar
          ≤ (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar +
              (2⁻¹ : ℝ≥0) * jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar := by
            gcongr
        _ = (((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) *
              jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar := by
            rw [← add_mul]
        _ = jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ PStar := by rw [hhalf_enn, one_mul]
    exact lt_irrefl _ (hM_ge.trans_lt (hM_lt.trans_le hM_le))
  -- Target KL reduction and strict reduction when lam₁ > 0 and μ₁ ≠ π₁
  have hkl_le : klDiv PStar π₁ ≤ klDiv μ₁ π₁ :=
    klDiv_le_of_jeffreysDistillDiv_le_self hlam₀ (hopt μ₁)
  have hkl_lt : 0 < lam₁ → μ₁ ≠ π₁ → klDiv PStar π₁ < klDiv μ₁ π₁ := by
    intro hlam₁_pos hμ₁_ne
    have hPStar_ne_μ₁ : PStar ≠ μ₁ := by
      intro hEq
      have hqm_ae : ∀ᵐ x ∂π₁, q x = m₁ x := by
        filter_upwards [hPStar_rn] with x hx
        rw [← hx, hEq]
      have hm_const : ∀ᵐ x ∂π₁, m₁ x = Real.exp ((cStar + lam₁) / lam₀) := by
        filter_upwards [hqm_ae] with x hx
        have hm_pos : 0 < m₁ x := hx ▸ hq_pos x
        have h1 := hq_EL x
        rw [hx, mul_div_cancel_right₀ _ hm_pos.ne'] at h1
        have hlog : Real.log (m₁ x) = (cStar + lam₁) / lam₀ :=
          eq_div_of_mul_eq hlam₀_r.ne' (by linarith)
        rw [← Real.exp_log hm_pos, hlog]
      have hexp_eq_one : Real.exp ((cStar + lam₁) / lam₀) = 1 := by
        have hint_eq := integral_congr_ae hm_const
        rw [hm₁_integral, integral_const] at hint_eq
        simpa using hint_eq.symm
      have hm_one : ∀ᵐ x ∂π₁, m₁ x = 1 := hm_const.mono fun x hx ↦ hx.trans hexp_eq_one
      have hrn_one : μ₁.rnDeriv π₁ =ᵐ[π₁] 1 := by
        filter_upwards [hm_one, Measure.rnDeriv_lt_top μ₁ π₁] with x hx hlt
        have h := congrArg ENNReal.ofReal hx
        rw [ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_one] at h
        exact h
      have hμ₁_eq_π₁ : μ₁ = π₁ := by
        rw [← Measure.withDensity_rnDeriv_eq μ₁ π₁ hμ₁_ac, withDensity_congr_ae hrn_one,
          withDensity_one]
      exact hμ₁_ne hμ₁_eq_π₁
    have hfwd_pos : 0 < klDiv μ₁ PStar :=
      pos_iff_ne_zero.mpr ((klDiv_eq_zero_iff (μ := μ₁) (ν := PStar)).not.mpr hPStar_ne_μ₁.symm)
    have hterm_pos : 0 < (lam₁ : ℝ≥0∞) * klDiv μ₁ PStar :=
      ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hlam₁_pos.ne') hfwd_pos.ne'
    have hrev_fin : (lam₀ : ℝ≥0∞) * klDiv PStar π₁ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_PStar_π₁_fin
    have hlt_mul : (lam₀ : ℝ≥0∞) * klDiv PStar π₁ < (lam₀ : ℝ≥0∞) * klDiv μ₁ π₁ :=
      (ENNReal.lt_add_right hrev_fin hterm_pos.ne').trans_le
        (jeffreysDistillDiv_le_mul_klDiv_of_le_self (hopt μ₁))
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.mpr hlam₀.ne')
      ENNReal.coe_ne_top).mp hlt_mul
  exact ⟨PStar, cStar, hPStar_prob, rfl, hPStar_EL_ae, hPStar_fin, hopt, huniq, hkl_le, hkl_lt⟩

/-- Real-valued corollary of `existsUnique_jeffreysDistillDiv_minimizer` for `jeffreysDistillLoss`
over finite-divergence probability measures $P$. -/
theorem existsUnique_jeffreysDistillLoss_minimizer {π₁ μ₁ : Measure α} [IsProbabilityMeasure π₁]
    [IsProbabilityMeasure μ₁] (hfin : klDiv μ₁ π₁ ≠ ∞) {lam₀ lam₁ : ℝ≥0} (hlam₀ : 0 < lam₀) :
    ∃ (PStar : Measure α) (cStar : ℝ), IsProbabilityMeasure PStar ∧
      PStar = π₁.withDensity (fun x ↦ ENNReal.ofReal
        (jeffreysOptimalPointDensity lam₀ lam₁ 1 (μ₁.rnDeriv π₁ x).toReal cStar)) ∧
      (∀ᵐ x ∂π₁, jeffreysEulerLagrangeLHS lam₀ lam₁ 1
        (μ₁.rnDeriv π₁ x).toReal (PStar.rnDeriv π₁ x).toReal = cStar) ∧
      (∀ (P : Measure α) [IsProbabilityMeasure P], klDiv P π₁ ≠ ∞ → (0 < lam₁ → klDiv μ₁ P ≠ ∞) →
        jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ PStar ≤ jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P) ∧
      (∀ (P : Measure α) [IsProbabilityMeasure P], klDiv P π₁ ≠ ∞ → (0 < lam₁ → klDiv μ₁ P ≠ ∞) →
        jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P ≤ jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ PStar →
          P = PStar) ∧
      (klDiv PStar π₁).toReal ≤ (klDiv μ₁ π₁).toReal ∧
      (0 < lam₁ → μ₁ ≠ π₁ → (klDiv PStar π₁).toReal < (klDiv μ₁ π₁).toReal) := by
  obtain ⟨PStar, cStar, hprob, hdens, hEL, hPStar_fin, hopt, huniq, hle, hlt⟩ :=
    existsUnique_jeffreysDistillDiv_minimizer (lam₀ := lam₀) (lam₁ := lam₁) hfin hlam₀
  have htoReal {P : Measure α} (hP : jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P ≠ ∞) :
      (jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P).toReal = jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P := by
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp (by rwa [jeffreysDistillDiv_def] at hP)
    simp only [jeffreysDistillDiv_def, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
      ENNReal.coe_toReal, jeffreysDistillLoss_def]
  have hP_fin {P : Measure α} (h1 : klDiv P π₁ ≠ ∞) (h2 : 0 < lam₁ → klDiv μ₁ P ≠ ∞) :
      jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P ≠ ∞ :=
    (jeffreysDistillDiv_def ..).symm ▸ ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h1, (eq_or_ne lam₁ 0).elim (fun h0 ↦ by simp [h0])
        (fun hne ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (h2 (pos_iff_ne_zero.mpr hne)))⟩
  exact ⟨PStar, cStar, hprob, hdens, hEL,
    fun P _ h1 h2 ↦ htoReal hPStar_fin ▸ htoReal (hP_fin h1 h2) ▸
      ENNReal.toReal_mono (hP_fin h1 h2) (hopt P),
    fun P _ h1 h2 hle' ↦ huniq P ((ENNReal.toReal_le_toReal (hP_fin h1 h2) hPStar_fin).mp
      (by rwa [htoReal (hP_fin h1 h2), htoReal hPStar_fin])),
    ENNReal.toReal_mono hfin hle, fun hp hne ↦ ENNReal.toReal_strict_mono hfin (hlt hp hne)⟩

end Papers.arxiv_2604_05303
