module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2605_00545.Marginalization
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Poisson–Brownian Bridge, Score Stabilization, and Microscopic Poisson Bridge Limit

Formalizes the Poisson–Brownian bridge conditional Gaussian measure path (CGMP), its connection to
endpoint-pinned Brownian bridges, its Fokker–Planck and continuity equation generators (together
with the factor-of-2 drift discrepancy in the printed conditional probability-flow velocity),
multi-interval affine time rescaling, semi-coupling Radon–Nikodym mass normalization, score-loss
weighting stabilization, and the microscopic Poisson-to-Binomial bridge limit of
`arXiv:2605.00545v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.pbBridgeMean`, `Papers.arxiv_2605_00545.pbBridgeStd`,
  `Papers.arxiv_2605_00545.pbBridgeMass`, `Papers.arxiv_2605_00545.pbBridgeDensity`,
  `Papers.arxiv_2605_00545.pbBridgeMeasureDensity`: mean, noise scale, log-linear mass, and
  conditional Gaussian densities of the Poisson–Brownian bridge, with endpoint evaluations,
  equal-mass invariance, balanced unit-mass reduction, and zero-noise limit.
- `Papers.arxiv_2605_00545.scaledPinnedBrownianBridge`,
  `Papers.arxiv_2605_00545.integral_scaledPinnedBrownianBridge`,
  `Papers.arxiv_2605_00545.variance_scaledPinnedBrownianBridge_of_le`,
  `Papers.arxiv_2605_00545.hasLaw_pinnedBrownianBridge_one_of_le`: pathwise connection to
  `ProbabilityTheory.pinnedBrownianBridge` and `ProbabilityTheory.brownianBridge`.
- `Papers.arxiv_2605_00545.pbBridgeSdeDrift`, `Papers.arxiv_2605_00545.pbBridgeGrowth`,
  `Papers.arxiv_2605_00545.pbBridgeScore`, `Papers.arxiv_2605_00545.pbBridgeProbFlowDrift`,
  `Papers.arxiv_2605_00545.pbBridgeMeasureDensity_satisfiesContinuitySourceAt`,
  `Papers.arxiv_2605_00545.pbBridgeMeasureDensity_satisfiesFokkerPlanckSourceAt`: closed-form
  conditional generators and Fokker–Planck / continuity generation on $t \in (0, 1)$.
- `Papers.arxiv_2605_00545.pbBridgePaperProbFlowDrift`,
  `Papers.arxiv_2605_00545.not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift`,
  `Papers.arxiv_2605_00545.not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift_quarter`:
  refutation of the printed conditional probability-flow velocity omitting the denominator factor
  $2$.
- `Papers.arxiv_2605_00545.intervalLocalTime`, `Papers.arxiv_2605_00545.intervalGlobalTime`,
  `Papers.arxiv_2605_00545.pbBridgeIntervalMeasureDensity`,
  `Papers.arxiv_2605_00545.withDensity_pbBridgeMass_rnDeriv_one`: multi-interval affine time
  rescaling and Radon–Nikodym target-mass recovery under semi-couplings.
- `Papers.arxiv_2605_00545.usbScoreWeight`,
  `Papers.arxiv_2605_00545.usbScoreWeight_sq_mul_norm_sub_pbBridgeScore_sq`,
  `Papers.arxiv_2605_00545.map_withDensity_pbBridgeDensity_eq_stdGaussian`: score-loss weighting
  schedule $\lambda(t) = \nu\sqrt{t(1-t)}$ and Gaussian standardization to `stdGaussian`.
- `Papers.arxiv_2605_00545.poissonMeasure_prod_cond_eq_binomial_real`,
  `Papers.arxiv_2605_00545.poissonBridgeNat`, `Papers.arxiv_2605_00545.poissonBridgeMass`,
  `Papers.arxiv_2605_00545.tendsto_l2_poissonBridgeMass`,
  `Papers.arxiv_2605_00545.tendsto_poissonBridgeMass_dirac`,
  `Papers.arxiv_2605_00545.tendsto_exp_poissonBridgeMass_dirac`: exact Poisson-to-Binomial
  conditioning, discrete Poisson bridge moments, and weak convergence to the log-linear Dirac mass
  trajectory in the infinitesimal mass-unit limit.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Table 1 `\label{tab:coupling and conditionals}` & Section 4.5 `\label{sec:PB-bridge}`, Eqs.
  `\label{PB-bridge}`, `\label{PB-bridge conditional}` (lines 487–537), Appendix D.1 (line 1817),
  Appendix D.2 (line 1822), and Appendix D.6 (line 1839): `pbBridgeMean`, `pbBridgeStd`,
  `pbBridgeMass`, `pbBridgeDensity`, `pbBridgeMeasureDensity`, `scaledPinnedBrownianBridge`,
  `pbBridgeSdeDrift`, `pbBridgeGrowth`, `pbBridgeScore`, `pbBridgeProbFlowDrift`,
  `pbBridgeMeasureDensity_satisfiesContinuitySourceAt`,
  `pbBridgeMeasureDensity_satisfiesFokkerPlanckSourceAt`.
- Section 5 line 579 & Algorithm 1 `\label{alg:USB-training}` (lines 617–643):
  `intervalLocalTime`, `intervalGlobalTime`, `pbBridgeIntervalMeasureDensity`,
  `pbBridgeIntervalMeasureDensity_satisfiesContinuitySourceAt`,
  `pbBridgeIntervalMeasureDensity_satisfiesFokkerPlanckSourceAt`,
  `withDensity_pbBridgeMass_rnDeriv_zero`, `withDensity_pbBridgeMass_rnDeriv_one`.
- Appendix B.1 `\label{supp:score weight}` (lines 1025–1035): `usbScoreWeight`,
  `usbScoreWeight_sq_mul_norm_sub_pbBridgeScore_sq`, `map_stdGaussian_pbBridge`,
  `map_withDensity_pbBridgeDensity_eq_stdGaussian`.
- Appendix B.2 `\label{supp:PB-bridge}`, Eqs. `\label{eq:Poisson bridge}`,
  `\label{eq:Poisson bridge with mass}` (lines 1036–1073):
  `poissonMeasure_prod_cond_eq_binomial_real`, `poissonBridgeNat`, `poissonBridgeMass`,
  `integral_id_poissonBridgeMass`, `integral_sq_sub_mean_poissonBridgeMass`,
  `tendsto_l2_poissonBridgeMass`, `tendsto_poissonBridgeMass_dirac`,
  `tendsto_exp_poissonBridgeMass_dirac`.

## Formalization Notes

- Section 4.5 Eq. `\label{PB-bridge conditional}` (line 531, `arXiv:2605.00545v1`) and Algorithm 1
  line 631 write the conditional probability-flow ODE velocity of the Poisson–Brownian bridge as
  $\bm{u}^{\circ}_t(\bm{x}\mid \bm{z}) = \frac{1-2t}{t(1-t)}(\bm{x} - \bm{\eta}_t) +
  (\bm{x}_1 - \bm{x}_0)$, omitting the factor $2$ in the denominator $2t(1-t)$ that arises from
  differentiating $\sigma_t = \nu\sqrt{t(1-t)}$ (where $\sigma_t'/\sigma_t = (1-2t)/(2t(1-t))$, or
  equivalently $\bm{u}_t - \frac{\nu^2}{2}\bm{s}_t = \frac{\bm{x}_1-\bm{x}}{1-t} -
  \frac{\bm{\eta}_t-\bm{x}}{2t(1-t)}$). In this module, `pbBridgeProbFlowDrift` formalizes the
  repaired velocity with denominator $2t(1-t)$ and proves `pbBridgeProbFlowDrift_eq_probFlowDrift`
  and `pbBridgeMeasureDensity_satisfiesContinuitySourceAt`, while
  `not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift` (and its parameter-free
  specialization `not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift_quarter` at
  $d = 1, \nu = 1, m_0 = 1, m_1 = 1, \bm{x}_0 = \bm{0}, \bm{x}_1 = \bm{0}, t = 1/4$) proves that
  the printed formula `pbBridgePaperProbFlowDrift` fails `SatisfiesContinuitySourceAt` at
  $\bm{x} = \bm{\eta}_t$ for all $d \ge 1$, $\nu > 0$, $m_0, m_1 > 0$, and $t \in (0, 1)$ with
  $t \neq 1/2$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open BoundedContinuousFunction Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient MatrixOrder NNReal Nat RealInnerProductSpace Topology

/-! ### 1. Poisson–Brownian bridge parameters, densities, and Brownian bridge law -/

section BridgeParameters

variable {d : ℕ}

/-- Linearly interpolated spatial mean $\bm{\eta}_t = (1 - t)\bm{x}_0 + t\bm{x}_1$ of the
Poisson–Brownian bridge between endpoints `x₀` and `x₁`. -/
def pbBridgeMean (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (1 - t) • x₀ + t • x₁

/-- Definitional unfolding of `pbBridgeMean`. -/
theorem pbBridgeMean_def (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pbBridgeMean x₀ x₁ t = (1 - t) • x₀ + t • x₁ :=
  rfl

@[simp]
theorem pbBridgeMean_zero (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    pbBridgeMean x₀ x₁ 0 = x₀ := by
  simp [pbBridgeMean_def]

@[simp]
theorem pbBridgeMean_one (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    pbBridgeMean x₀ x₁ 1 = x₁ := by
  simp [pbBridgeMean_def]

@[simp]
theorem pbBridgeMean_self (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pbBridgeMean x x t = x := by
  rw [pbBridgeMean_def, ← add_smul, sub_add_cancel, one_smul]

/-- Displacement form $\bm{\eta}_t = \bm{x}_0 + t(\bm{x}_1 - \bm{x}_0)$ of `pbBridgeMean`. -/
theorem pbBridgeMean_eq_add_smul_sub (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pbBridgeMean x₀ x₁ t = x₀ + t • (x₁ - x₀) := by
  rw [pbBridgeMean_def, sub_smul, one_smul, smul_sub]
  abel

/-- Time derivative of `pbBridgeMean x₀ x₁` is the constant chord vector `x₁ - x₀`. -/
theorem hasDerivAt_pbBridgeMean (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (pbBridgeMean x₀ x₁) (x₁ - x₀) t := by
  have heq : pbBridgeMean x₀ x₁ = fun s ↦ x₀ + s • (x₁ - x₀) :=
    funext (pbBridgeMean_eq_add_smul_sub x₀ x₁)
  rw [heq]
  simpa using ((hasDerivAt_id' t).smul_const (x₁ - x₀)).const_add x₀

/-- Pointwise `deriv` formula for `pbBridgeMean`. -/
@[simp]
theorem deriv_pbBridgeMean (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (pbBridgeMean x₀ x₁) t = x₁ - x₀ :=
  (hasDerivAt_pbBridgeMean x₀ x₁ t).deriv

/-- Isotropic standard deviation $\sigma_t = \nu\sqrt{t(1 - t)}$ of the Poisson–Brownian bridge. -/
def pbBridgeStd (ν t : ℝ) : ℝ :=
  ν * Real.sqrt (t * (1 - t))

/-- Definitional unfolding of `pbBridgeStd`. -/
theorem pbBridgeStd_def (ν t : ℝ) :
    pbBridgeStd ν t = ν * Real.sqrt (t * (1 - t)) :=
  rfl

@[simp]
theorem pbBridgeStd_zero_right (ν : ℝ) : pbBridgeStd ν 0 = 0 := by
  simp [pbBridgeStd_def]

@[simp]
theorem pbBridgeStd_one_right (ν : ℝ) : pbBridgeStd ν 1 = 0 := by
  simp [pbBridgeStd_def]

@[simp]
theorem pbBridgeStd_zero_left (t : ℝ) : pbBridgeStd 0 t = 0 := by
  simp [pbBridgeStd_def]

/-- Nonnegativity of `pbBridgeStd ν t` when `0 ≤ ν`. -/
theorem pbBridgeStd_nonneg {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) : 0 ≤ pbBridgeStd ν t :=
  mul_nonneg hν (Real.sqrt_nonneg _)

/-- Strict positivity of `pbBridgeStd ν t` on the open time interval `t ∈ Ioo 0 1` for `0 < ν`. -/
theorem pbBridgeStd_pos {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < pbBridgeStd ν t :=
  mul_pos hν (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))

/-- Squared standard deviation `(pbBridgeStd ν t) ^ 2 = ν ^ 2 * t * (1 - t)` on `[0, 1]`. -/
theorem pbBridgeStd_sq {ν t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (pbBridgeStd ν t) ^ 2 = ν ^ 2 * t * (1 - t) := by
  rw [pbBridgeStd_def, mul_pow, Real.sq_sqrt (mul_nonneg ht0 (sub_nonneg.mpr ht1))]
  ring

/-- Time-reversal symmetry $\sigma_{1-t} = \sigma_t$ of `pbBridgeStd`. -/
theorem pbBridgeStd_symm (ν t : ℝ) : pbBridgeStd ν (1 - t) = pbBridgeStd ν t := by
  rw [pbBridgeStd_def, pbBridgeStd_def, sub_sub_cancel, mul_comm (1 - t) t]

/-- Zero-noise deterministic limit $\lim_{\nu \to 0} \sigma_t(\nu) = 0$ of `pbBridgeStd`. -/
theorem tendsto_pbBridgeStd_nhds_zero (t : ℝ) :
    Tendsto (fun ν ↦ pbBridgeStd ν t) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun ν : ℝ ↦ pbBridgeStd ν t) := continuous_id.mul continuous_const
  simpa [pbBridgeStd_zero_left] using hcont.tendsto 0

/-- Time derivative of `pbBridgeStd ν` on `t ∈ Ioo 0 1`. -/
theorem hasDerivAt_pbBridgeStd (ν : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pbBridgeStd ν) (ν * (1 - 2 * t) / (2 * Real.sqrt (t * (1 - t)))) t := by
  have hquad : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) ((1 : ℝ) * (1 - t) + t * (0 - 1)) t :=
      (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
    have hval : (1 : ℝ) * (1 - t) + t * (0 - 1) = 1 - 2 * t := by ring
    exact hval ▸ h1
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsqrt := (hquad.sqrt hpos.ne').const_mul ν
  have hval : ν * ((1 - 2 * t) / (2 * Real.sqrt (t * (1 - t)))) =
      ν * (1 - 2 * t) / (2 * Real.sqrt (t * (1 - t))) := (mul_div_assoc _ _ _).symm
  exact hval ▸ hsqrt

/-- Logarithmic derivative $\sigma_t' / \sigma_t = \frac{1 - 2t}{2t(1 - t)}$ of `pbBridgeStd` for
`0 < ν` and `t ∈ Ioo 0 1`. -/
theorem deriv_pbBridgeStd_div_pbBridgeStd {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (pbBridgeStd ν) t / pbBridgeStd ν t = (1 - 2 * t) / (2 * t * (1 - t)) := by
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq_ne : Real.sqrt (t * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [(hasDerivAt_pbBridgeStd ν ht).deriv, pbBridgeStd_def]
  field_simp [hν.ne', hsq_ne, ht.1.ne', (sub_pos.mpr ht.2).ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Geometric (log-linear) mass interpolation $m_t = m_0^{1 - t} m_1^t$ of the Poisson–Brownian
bridge between endpoint masses `m₀` and `m₁`. -/
def pbBridgeMass (m₀ m₁ t : ℝ) : ℝ :=
  m₀ ^ (1 - t) * m₁ ^ t

/-- Definitional unfolding of `pbBridgeMass`. -/
theorem pbBridgeMass_def (m₀ m₁ t : ℝ) :
    pbBridgeMass m₀ m₁ t = m₀ ^ (1 - t) * m₁ ^ t :=
  rfl

@[simp]
theorem pbBridgeMass_zero (m₀ m₁ : ℝ) : pbBridgeMass m₀ m₁ 0 = m₀ := by
  simp [pbBridgeMass_def]

@[simp]
theorem pbBridgeMass_one (m₀ m₁ : ℝ) : pbBridgeMass m₀ m₁ 1 = m₁ := by
  simp [pbBridgeMass_def]

/-- Strict positivity of `pbBridgeMass m₀ m₁ t` for positive endpoint masses `0 < m₀`, `0 < m₁`. -/
theorem pbBridgeMass_pos {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    0 < pbBridgeMass m₀ m₁ t :=
  mul_pos (Real.rpow_pos_of_pos hm₀ _) (Real.rpow_pos_of_pos hm₁ _)

/-- Exponential log-linear representation $m_0^{1-t} m_1^t = \exp((1-t)\ln m_0 + t\ln m_1)$ for
`0 < m₀` and `0 < m₁`. -/
theorem pbBridgeMass_eq_exp {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    pbBridgeMass m₀ m₁ t = Real.exp ((1 - t) * Real.log m₀ + t * Real.log m₁) := by
  rw [pbBridgeMass_def, Real.rpow_def_of_pos hm₀, Real.rpow_def_of_pos hm₁, ← Real.exp_add]
  ring_nf

/-- Equal-mass invariance $m^{1-t} m^t = m$ for any `0 ≤ m` and `t : ℝ`, showing that connecting two
equal-mass Dirac measures via a Poisson–Brownian bridge preserves constant mass throughout time. -/
theorem pbBridgeMass_self {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    pbBridgeMass m m t = m := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · rw [pbBridgeMass_def]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Real.zero_rpow ht, mul_zero]
  · rw [pbBridgeMass_def, ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]

/-- Balanced mass-conserving unit-mass reduction `pbBridgeMass 1 1 t = 1`. -/
@[simp]
theorem pbBridgeMass_one_one (t : ℝ) : pbBridgeMass 1 1 t = 1 :=
  pbBridgeMass_self zero_le_one t

/-- Logarithm of `pbBridgeMass`: $\ln m_t = (1 - t)\ln m_0 + t\ln m_1$ for `0 < m₀`, `0 < m₁`. -/
theorem log_pbBridgeMass {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    Real.log (pbBridgeMass m₀ m₁ t) = (1 - t) * Real.log m₀ + t * Real.log m₁ := by
  rw [pbBridgeMass_eq_exp hm₀ hm₁, Real.log_exp]

private lemma hasDerivAt_log_linear (m₀ m₁ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.log m₀ + s * Real.log m₁)
      (Real.log m₁ - Real.log m₀) t := by
  have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (Real.log m₀)).add
    ((hasDerivAt_id' t).mul_const (Real.log m₁))
  have hval : (0 - 1) * Real.log m₀ + 1 * Real.log m₁ = Real.log m₁ - Real.log m₀ := by ring
  exact hval ▸ h1

/-- Log-mass ODE $\frac{\mathrm{d}}{\mathrm{d}t}\ln m_t = \ln m_1 - \ln m_0$ for `0 < m₀` and
`0 < m₁`. -/
theorem hasDerivAt_log_pbBridgeMass {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (pbBridgeMass m₀ m₁ s)) (Real.log m₁ - Real.log m₀) t := by
  rw [funext (log_pbBridgeMass hm₀ hm₁)]
  exact hasDerivAt_log_linear m₀ m₁ t

/-- Time derivative of `pbBridgeMass m₀ m₁`: $\dot{m}_t = (\ln m_1 - \ln m_0) m_t$ for `0 < m₀` and
`0 < m₁`. -/
theorem hasDerivAt_pbBridgeMass {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    HasDerivAt (pbBridgeMass m₀ m₁) ((Real.log m₁ - Real.log m₀) * pbBridgeMass m₀ m₁ t) t := by
  have hexp := (hasDerivAt_log_linear m₀ m₁ t).exp
  rw [← pbBridgeMass_eq_exp hm₀ hm₁ t, mul_comm] at hexp
  rwa [← funext (pbBridgeMass_eq_exp hm₀ hm₁)] at hexp

/-- Normalized conditional Gaussian density
$\tilde{\rho}_t(\bm{x}) = \mathcal{N}(\bm{x}\mid (1-t)\bm{x}_0 + t\bm{x}_1, \nu^2 t(1-t)\mathrm{I})$
of the Poisson–Brownian bridge, defined via `cgmpDensity`. -/
def pbBridgeDensity (ν : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cgmpDensity (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s) (fun s _ ↦ pbBridgeStd ν s) t () x

/-- Definitional unfolding of `pbBridgeDensity`. -/
theorem pbBridgeDensity_def (ν : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeDensity ν x₀ x₁ t x =
      cgmpDensity (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s) (fun s _ ↦ pbBridgeStd ν s) t () x :=
  rfl

/-- Mass-weighted conditional Gaussian measure density
$\rho_t(\bm{x}) = m_0^{1-t} m_1^t\,\mathcal{N}(\bm{x}\mid (1-t)\bm{x}_0 + t\bm{x}_1,
\nu^2 t(1-t)\mathrm{I})$ of the Poisson–Brownian bridge, defined via `cgmpMeasureDensity`. -/
def pbBridgeMeasureDensity (ν m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cgmpMeasureDensity (fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s)
    (fun s _ ↦ pbBridgeMean x₀ x₁ s) (fun s _ ↦ pbBridgeStd ν s) t () x

/-- Definitional unfolding of `pbBridgeMeasureDensity`. -/
theorem pbBridgeMeasureDensity_def (ν m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t x =
      cgmpMeasureDensity (fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s)
        (fun s _ ↦ pbBridgeMean x₀ x₁ s) (fun s _ ↦ pbBridgeStd ν s) t () x :=
  rfl

/-- Factorization `pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t x = pbBridgeMass m₀ m₁ t *
pbBridgeDensity ν x₀ x₁ t x`. -/
theorem pbBridgeMeasureDensity_eq_mul (ν m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t x =
      pbBridgeMass m₀ m₁ t * pbBridgeDensity ν x₀ x₁ t x :=
  rfl

/-- Strict positivity of `pbBridgeDensity` on `t ∈ Ioo 0 1` when `0 < ν`. -/
theorem pbBridgeDensity_pos {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    0 < pbBridgeDensity ν x₀ x₁ t x :=
  cgmpDensity_pos (η := fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
    (σ := fun s _ ↦ pbBridgeStd ν s) (pbBridgeStd_pos hν ht) x

/-- Strict positivity of `pbBridgeMeasureDensity` on `t ∈ Ioo 0 1` when `0 < ν`, `0 < m₀`,
`0 < m₁`. -/
theorem pbBridgeMeasureDensity_pos {ν m₀ m₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (ht : t ∈ Ioo (0 : ℝ) 1) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    0 < pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t x :=
  mul_pos (pbBridgeMass_pos hm₀ hm₁ t) (pbBridgeDensity_pos hν ht x₀ x₁ x)

/-- Unit integral $\int \tilde{\rho}_t(\bm{x})\,\mathrm{d}\bm{x} = 1$ of `pbBridgeDensity` for
`0 < ν` and `t ∈ Ioo 0 1`. -/
theorem integral_pbBridgeDensity {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, pbBridgeDensity ν x₀ x₁ t x) = 1 :=
  integral_cgmpDensity (η := fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
    (σ := fun s _ ↦ pbBridgeStd ν s) (pbBridgeStd_pos hν ht)

/-- Total mass $\int \rho_t(\bm{x})\,\mathrm{d}\bm{x} = m_0^{1-t} m_1^t$ of
`pbBridgeMeasureDensity` for `0 < ν` and `t ∈ Ioo 0 1`. -/
theorem integral_pbBridgeMeasureDensity {ν m₀ m₁ t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t x) = pbBridgeMass m₀ m₁ t := by
  simp_rw [pbBridgeMeasureDensity_eq_mul]
  rw [integral_const_mul, integral_pbBridgeDensity hν ht, mul_one]

end BridgeParameters

/-! ### 1b. Pathwise connection to canonical `pinnedBrownianBridge` and `brownianBridge` -/

section CanonicalBrownianBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Diffusion-scaled endpoint-pinned Brownian bridge on unit horizon `[0, 1]`, connecting `a` at
`t = 0` to `b` at `t = 1` with noise amplitude `ν` multiplying `ProbabilityTheory.brownianBridge 1`.
-/
def scaledPinnedBrownianBridge (ν a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 - (t : ℝ)) * a + (t : ℝ) * b + ν * brownianBridge 1 W t ω

/-- Definitional unfolding of `scaledPinnedBrownianBridge`. -/
theorem scaledPinnedBrownianBridge_def (ν a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    scaledPinnedBrownianBridge ν a b W t ω =
      (1 - (t : ℝ)) * a + (t : ℝ) * b + ν * brownianBridge 1 W t ω :=
  rfl

/-- At unit diffusion `ν = 1`, `scaledPinnedBrownianBridge 1 a b W t` agrees pathwise on `t ≤ 1`
with `ProbabilityTheory.pinnedBrownianBridge 1 a b W t`. -/
theorem scaledPinnedBrownianBridge_one_eq_pinnedBrownianBridge {t : ℝ≥0} (ht : t ≤ 1)
    (a b : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    scaledPinnedBrownianBridge 1 a b W t ω = pinnedBrownianBridge 1 a b W t ω := by
  rw [scaledPinnedBrownianBridge_def, pinnedBrownianBridge_of_le zero_lt_one ht]
  simp

/-- Expectation of `scaledPinnedBrownianBridge`: under `IsPreBrownianReal W P`,
$\mathbb{E}[X_t] = (1 - t)a + tb$. -/
theorem integral_scaledPinnedBrownianBridge (hW : IsPreBrownianReal W P)
    (ν a b : ℝ) (t : ℝ≥0) :
    P[scaledPinnedBrownianBridge ν a b W t] = (1 - (t : ℝ)) * a + (t : ℝ) * b := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hint : Integrable (brownianBridge 1 W t) P :=
    ((isGaussianProcess_brownianBridge hW 1).hasGaussianLaw_eval t).integrable
  change ∫ ω, (((1 - (t : ℝ)) * a + (t : ℝ) * b) + ν * brownianBridge 1 W t ω) ∂P = _
  rw [integral_add (integrable_const _) (hint.const_mul ν), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_brownianBridge hW 1 t, mul_zero, add_zero]

/-- Variance of `scaledPinnedBrownianBridge` on `t ≤ 1`: under `IsPreBrownianReal W P`,
$\mathrm{Var}(X_t) = \sigma_t^2 = \nu^2 t(1 - t)$. -/
theorem variance_scaledPinnedBrownianBridge_of_le (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : t ≤ 1) (ν a b : ℝ) :
    Var[scaledPinnedBrownianBridge ν a b W t; P] = (pbBridgeStd ν (t : ℝ)) ^ 2 ∧
      Var[scaledPinnedBrownianBridge ν a b W t; P] = ν ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hB_meas : AEMeasurable (brownianBridge 1 W t) P :=
    (isGaussianProcess_brownianBridge hW 1).aemeasurable t
  have hB_mem : MemLp (brownianBridge 1 W t) 2 P := memLp_brownianBridge hW 1 t (by simp)
  have hvarB : Var[brownianBridge 1 W t; P] = (t : ℝ) * (1 - (t : ℝ)) := by
    rw [← covariance_self hB_meas, covariance_brownianBridge_of_le hW zero_lt_one ht ht, min_self]
    simp
    ring
  have heq : scaledPinnedBrownianBridge ν a b W t =
      fun ω ↦ ν * brownianBridge 1 W t ω + ((1 - (t : ℝ)) * a + (t : ℝ) * b) := by
    funext ω; rw [scaledPinnedBrownianBridge_def, add_comm]
  have hvar : Var[scaledPinnedBrownianBridge ν a b W t; P] =
      ν ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by
    rw [heq, variance_add_const (hB_mem.const_mul ν).aestronglyMeasurable, variance_const_mul,
      hvarB]
    ring
  exact ⟨by rw [hvar, pbBridgeStd_sq t.coe_nonneg (NNReal.coe_le_coe.mpr ht)], hvar⟩

/-- Marginal Gaussian law of `ProbabilityTheory.pinnedBrownianBridge 1 a b W t` for `t ≤ 1`: under
`IsPreBrownianReal W P`, its law is `gaussianReal ((1 - t) * a + t * b) ⟨t * (1 - t), _⟩`. -/
theorem hasLaw_pinnedBrownianBridge_one_of_le (hW : IsPreBrownianReal W P)
    {t : ℝ≥0} (ht : t ≤ 1) (a b : ℝ) :
    HasLaw (pinnedBrownianBridge 1 a b W t)
      (gaussianReal ((1 - (t : ℝ)) * a + (t : ℝ) * b)
        ⟨(t : ℝ) * (1 - (t : ℝ)),
          mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))⟩) P := by
  have hgauss := (isGaussianProcess_pinnedBrownianBridge hW zero_lt_one a b).hasGaussianLaw_eval t
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : P[pinnedBrownianBridge 1 a b W t] = (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    simpa using integral_pinnedBrownianBridge_of_le hW zero_lt_one ht a b
  have hvar : Var[pinnedBrownianBridge 1 a b W t; P] = (t : ℝ) * (1 - (t : ℝ)) := by
    rw [← covariance_self hgauss.aemeasurable,
      covariance_pinnedBrownianBridge_of_le hW zero_lt_one ht ht, min_self]
    simp
    ring
  rw [hmean]
  congr 1
  apply Subtype.ext
  rw [hvar]
  exact Real.coe_toNNReal _ (mul_nonneg t.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)))

end CanonicalBrownianBridge

/-! ### 2. Conditional generators, Fokker–Planck PDE, and printed-drift discrepancy -/

section ConditionalGenerators

variable {d : ℕ}

/-- Forward Brownian-bridge SDE drift $\bm{u}_t(\bm{x}) = \frac{\bm{x}_1 - \bm{x}}{1 - t}$. -/
def pbBridgeSdeDrift (x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (1 - t)) • (x₁ - x)

/-- Definitional unfolding of `pbBridgeSdeDrift`. -/
theorem pbBridgeSdeDrift_def (x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeSdeDrift x₁ t x = (1 / (1 - t)) • (x₁ - x) :=
  rfl

/-- Constant instantaneous log-mass growth rate $g = \ln m_1 - \ln m_0$ of the Poisson–Brownian
bridge. -/
def pbBridgeGrowth (m₀ m₁ : ℝ) : ℝ :=
  Real.log m₁ - Real.log m₀

/-- Definitional unfolding of `pbBridgeGrowth`. -/
theorem pbBridgeGrowth_def (m₀ m₁ : ℝ) :
    pbBridgeGrowth m₀ m₁ = Real.log m₁ - Real.log m₀ :=
  rfl

@[simp]
theorem pbBridgeGrowth_self (m : ℝ) : pbBridgeGrowth m m = 0 :=
  sub_self _

/-- Balanced unit-mass reduction `pbBridgeGrowth 1 1 = 0`. -/
theorem pbBridgeGrowth_one_one : pbBridgeGrowth 1 1 = 0 :=
  sub_self _

/-- `pbBridgeGrowth m₀ m₁` coincides with `cgmpGrowthRate` of `pbBridgeMass m₀ m₁` for `0 < m₀` and
`0 < m₁`. -/
theorem pbBridgeGrowth_eq_cgmpGrowthRate {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeGrowth m₀ m₁ =
      cgmpGrowthRate (fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s) t () x := by
  rw [cgmpGrowthRate_def, (hasDerivAt_log_pbBridgeMass hm₀ hm₁ t).deriv, pbBridgeGrowth_def]

/-- Conditional score $\bm{s}_t(\bm{x}) = \frac{\bm{\eta}_t - \bm{x}}{\nu^2 t(1 - t)}$ of the
Poisson–Brownian bridge. -/
def pbBridgeScore (ν : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (ν ^ 2 * t * (1 - t))) • (pbBridgeMean x₀ x₁ t - x)

/-- Definitional unfolding of `pbBridgeScore`. -/
theorem pbBridgeScore_def (ν : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeScore ν x₀ x₁ t x = (1 / (ν ^ 2 * t * (1 - t))) • (pbBridgeMean x₀ x₁ t - x) :=
  rfl

/-- On `t ∈ Ioo 0 1`, `pbBridgeScore` agrees with `cgmpScore` for `(pbBridgeMean, pbBridgeStd)`. -/
theorem pbBridgeScore_eq_cgmpScore {ν t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeScore ν x₀ x₁ t x =
      cgmpScore (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s) (fun s _ ↦ pbBridgeStd ν s) t () x := by
  rw [pbBridgeScore_def, cgmpScore_def, pbBridgeStd_sq ht.1.le ht.2.le, one_div,
    neg_smul, ← smul_neg, neg_sub]

/-- Spatial score $\nabla_{\bm{x}} \ln \tilde{\rho}_t(\bm{x})$ of `pbBridgeDensity` equals
`pbBridgeScore` for `0 < ν` and `t ∈ Ioo 0 1`. -/
theorem scoreFunc_pbBridgeDensity {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    scoreFunc (pbBridgeDensity ν x₀ x₁) t x = pbBridgeScore ν x₀ x₁ t x := by
  rw [pbBridgeScore_eq_cgmpScore ht]
  exact scoreFunc_cgmpDensity (η := fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
    (σ := fun s _ ↦ pbBridgeStd ν s) (pbBridgeStd_pos hν ht) x

/-- Spatial score $\nabla_{\bm{x}} \ln \rho_t(\bm{x})$ of `pbBridgeMeasureDensity` equals
`pbBridgeScore` for `0 < ν`, `0 < m₀`, `0 < m₁`, and `t ∈ Ioo 0 1`. -/
theorem scoreFunc_pbBridgeMeasureDensity {ν m₀ m₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀)
    (hm₁ : 0 < m₁) (ht : t ∈ Ioo (0 : ℝ) 1) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    scoreFunc (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁) t x = pbBridgeScore ν x₀ x₁ t x := by
  rw [pbBridgeScore_eq_cgmpScore ht]
  exact scoreFunc_cgmpMeasureDensity (m := fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s)
    (η := fun s _ ↦ pbBridgeMean x₀ x₁ s) (σ := fun s _ ↦ pbBridgeStd ν s)
    (pbBridgeMass_pos hm₀ hm₁ t) (pbBridgeStd_pos hν ht) x

/-- Repaired conditional probability-flow ODE velocity
$\bm{u}^{\circ}_t(\bm{x}) = \frac{1 - 2t}{2t(1 - t)}(\bm{x} - \bm{\eta}_t) + (\bm{x}_1 - \bm{x}_0)$
of the Poisson–Brownian bridge (retaining the factor $2$ in the denominator $2t(1 - t)$). -/
def pbBridgeProbFlowDrift (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 - 2 * t) / (2 * t * (1 - t))) • (x - pbBridgeMean x₀ x₁ t) + (x₁ - x₀)

/-- Definitional unfolding of `pbBridgeProbFlowDrift`. -/
theorem pbBridgeProbFlowDrift_def (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeProbFlowDrift x₀ x₁ t x =
      ((1 - 2 * t) / (2 * t * (1 - t))) • (x - pbBridgeMean x₀ x₁ t) + (x₁ - x₀) :=
  rfl

/-- For `0 < ν` and `t ∈ Ioo 0 1`, `pbBridgeProbFlowDrift` equals `cgmpProbFlowDrift` of
`(pbBridgeMean, pbBridgeStd)`. -/
theorem pbBridgeProbFlowDrift_eq_cgmpProbFlowDrift {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeProbFlowDrift x₀ x₁ t x =
      cgmpProbFlowDrift (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
        (fun s _ ↦ pbBridgeStd ν s) t () x := by
  rw [pbBridgeProbFlowDrift_def, cgmpProbFlowDrift_def,
    deriv_pbBridgeStd_div_pbBridgeStd hν ht, deriv_pbBridgeMean]

/-- Algebraic decomposition connecting the forward Brownian-bridge SDE drift `pbBridgeSdeDrift`,
probability-flow velocity `pbBridgeProbFlowDrift`, and score `pbBridgeScore`:
$\bm{u}_t(\bm{x}) = \bm{u}^{\circ}_t(\bm{x}) + \frac{\nu^2}{2}\bm{s}_t(\bm{x})$. -/
theorem pbBridgeSdeDrift_eq_add_score {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeSdeDrift x₁ t x =
      pbBridgeProbFlowDrift x₀ x₁ t x + (ν ^ 2 / 2) • pbBridgeScore ν x₀ x₁ t x := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hν_ne : ν ≠ 0 := hν.ne'
  ext i
  simp only [pbBridgeSdeDrift_def, pbBridgeProbFlowDrift_def, pbBridgeScore_def, pbBridgeMean_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hν_ne, ht0, ht1]
  ring

/-- For `0 < ν` and `t ∈ Ioo 0 1`, `pbBridgeSdeDrift` agrees with `cgmpDrift` of
`(pbBridgeMean, pbBridgeStd)`. -/
theorem pbBridgeSdeDrift_eq_cgmpDrift {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeSdeDrift x₁ t x =
      cgmpDrift ν (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
        (fun s _ ↦ pbBridgeStd ν s) t () x := by
  rw [cgmpDrift_def, ← pbBridgeProbFlowDrift_eq_cgmpProbFlowDrift hν ht,
    ← pbBridgeScore_eq_cgmpScore ht, pbBridgeSdeDrift_eq_add_score hν ht]

/-- **Probability-Flow Drift Identity for the Poisson–Brownian Bridge**: for `0 < ν`, `0 < m₀`,
`0 < m₁`, and `t ∈ Ioo 0 1`, `pbBridgeProbFlowDrift` equals `probFlowDrift` associated to the
density `pbBridgeMeasureDensity` and forward SDE drift `pbBridgeSdeDrift`. -/
theorem pbBridgeProbFlowDrift_eq_probFlowDrift {ν m₀ m₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀)
    (hm₁ : 0 < m₁) (ht : t ∈ Ioo (0 : ℝ) 1) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeProbFlowDrift x₀ x₁ t x =
      probFlowDrift ν (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁)
        (fun s y ↦ pbBridgeSdeDrift x₁ s y) t x := by
  rw [probFlowDrift_def, scoreFunc_pbBridgeMeasureDensity hν hm₀ hm₁ ht,
    pbBridgeSdeDrift_eq_add_score hν ht x₀ x₁ x, add_sub_cancel_right]

/-- **Continuity Equation with Source for the Poisson–Brownian Bridge**: on `t ∈ Ioo 0 1` with
`0 < ν`, `0 < m₀`, `0 < m₁`, `pbBridgeMeasureDensity` satisfies `SatisfiesContinuitySourceAt`
driven by `pbBridgeProbFlowDrift` and constant growth rate `pbBridgeGrowth m₀ m₁`. -/
theorem pbBridgeMeasureDensity_satisfiesContinuitySourceAt {ν m₀ m₁ t : ℝ} (hν : 0 < ν)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuitySourceAt (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁)
      (pbBridgeProbFlowDrift x₀ x₁) (fun _ _ ↦ pbBridgeGrowth m₀ m₁) t x := by
  have hce := cgmpMeasureDensity_satisfiesContinuitySourceAt
    (m := fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s)
    (η := fun s _ ↦ pbBridgeMean x₀ x₁ s)
    (σ := fun s _ ↦ pbBridgeStd ν s)
    (z := ())
    (pbBridgeMass_pos hm₀ hm₁ t)
    (pbBridgeStd_pos hν ht)
    (hasDerivAt_pbBridgeMass hm₀ hm₁ t).differentiableAt
    (hasDerivAt_pbBridgeStd ν ht).differentiableAt
    (hasDerivAt_pbBridgeMean x₀ x₁ t).differentiableAt x
  have hu : pbBridgeProbFlowDrift x₀ x₁ t =
      cgmpProbFlowDrift (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
        (fun s _ ↦ pbBridgeStd ν s) t () :=
    funext (pbBridgeProbFlowDrift_eq_cgmpProbFlowDrift hν ht x₀ x₁)
  have hg : pbBridgeGrowth m₀ m₁ =
      cgmpGrowthRate (fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s) t () x :=
    pbBridgeGrowth_eq_cgmpGrowthRate hm₀ hm₁ t x
  refine ⟨hce.diff_time, hce.diff_space, ?_, ?_⟩
  · rw [hu]; exact hce.diff_drift
  · simp_rw [hu]; rw [hg]; exact hce.pde_eq

/-- **Fokker–Planck Equation with Source for the Poisson–Brownian Bridge**: on `t ∈ Ioo 0 1` with
`0 < ν`, `0 < m₀`, `0 < m₁`, `pbBridgeMeasureDensity` satisfies `SatisfiesFokkerPlanckSourceAt ν`
driven by the forward Brownian-bridge SDE drift `pbBridgeSdeDrift` and growth rate
`pbBridgeGrowth m₀ m₁`. -/
theorem pbBridgeMeasureDensity_satisfiesFokkerPlanckSourceAt {ν m₀ m₁ t : ℝ} (hν : 0 < ν)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesFokkerPlanckSourceAt ν (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁)
      (fun s y ↦ pbBridgeSdeDrift x₁ s y) (fun _ _ ↦ pbBridgeGrowth m₀ m₁) t x := by
  have hfp := cgmpMeasureDensity_satisfiesFokkerPlanckSourceAt (ν := ν)
    (m := fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s)
    (η := fun s _ ↦ pbBridgeMean x₀ x₁ s)
    (σ := fun s _ ↦ pbBridgeStd ν s)
    (z := ())
    (pbBridgeMass_pos hm₀ hm₁ t)
    (pbBridgeStd_pos hν ht)
    (hasDerivAt_pbBridgeMass hm₀ hm₁ t).differentiableAt
    (hasDerivAt_pbBridgeStd ν ht).differentiableAt
    (hasDerivAt_pbBridgeMean x₀ x₁ t).differentiableAt x
  have hu : (fun y ↦ pbBridgeSdeDrift x₁ t y) =
      cgmpDrift ν (fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
        (fun s _ ↦ pbBridgeStd ν s) t () :=
    funext (pbBridgeSdeDrift_eq_cgmpDrift hν ht x₀ x₁)
  have hg : pbBridgeGrowth m₀ m₁ =
      cgmpGrowthRate (fun s (_ : Unit) ↦ pbBridgeMass m₀ m₁ s) t () x :=
    pbBridgeGrowth_eq_cgmpGrowthRate hm₀ hm₁ t x
  refine ⟨hfp.diff_time, hfp.contDiff_space, ?_, ?_⟩
  · rw [hu]; exact hfp.diff_drift
  · simp_rw [hu]; rw [hg]; exact hfp.pde_eq

/-- Along the mean trajectory `pbBridgeMean x₀ x₁` and mass trajectory `pbBridgeMass m₀ m₁`
(`0 < m₀`, `0 < m₁`), `(pbBridgeProbFlowDrift, pbBridgeGrowth)` satisfies the deterministic
weighted-particle ODE system `SatisfiesMeasureFlowODEAt` at every `t : ℝ`. -/
theorem pbBridge_satisfiesMeasureFlowODEAt {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    SatisfiesMeasureFlowODEAt (pbBridgeProbFlowDrift x₀ x₁)
      (fun _ _ ↦ pbBridgeGrowth m₀ m₁) (pbBridgeMean x₀ x₁) (pbBridgeMass m₀ m₁) t where
  mass_pos := pbBridgeMass_pos hm₀ hm₁ t
  hasDerivAt_pos := by
    rw [pbBridgeProbFlowDrift_def, sub_self, smul_zero, zero_add]
    exact hasDerivAt_pbBridgeMean x₀ x₁ t
  hasDerivAt_log_mass := hasDerivAt_log_pbBridgeMass hm₀ hm₁ t

/-- Printed conditional probability-flow velocity
$\frac{1 - 2t}{t(1 - t)}(\bm{x} - \bm{\eta}_t) + (\bm{x}_1 - \bm{x}_0)$, which omits the factor $2$
in the denominator $2t(1 - t)$. -/
def pbBridgePaperProbFlowDrift (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 - 2 * t) / (t * (1 - t))) • (x - pbBridgeMean x₀ x₁ t) + (x₁ - x₀)

/-- Definitional unfolding of `pbBridgePaperProbFlowDrift`. -/
theorem pbBridgePaperProbFlowDrift_def (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgePaperProbFlowDrift x₀ x₁ t x =
      ((1 - 2 * t) / (t * (1 - t))) • (x - pbBridgeMean x₀ x₁ t) + (x₁ - x₀) :=
  rfl

/-- **Refutation of the Printed Conditional Probability-Flow Drift**: in any positive spatial
dimension `1 ≤ d`, for all `0 < ν`, `0 < m₀`, `0 < m₁`, and `t ∈ Ioo 0 1` with `t ≠ 1 / 2`, the
printed velocity `pbBridgePaperProbFlowDrift` (missing the factor `2` in `2 * t * (1 - t)`) fails
`SatisfiesContinuitySourceAt` at `x = pbBridgeMean x₀ x₁ t`. -/
theorem not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift (hd : 1 ≤ d)
    {ν m₀ m₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht_half : t ≠ 1 / 2)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    ¬ SatisfiesContinuitySourceAt (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁)
      (pbBridgePaperProbFlowDrift x₀ x₁) (fun _ _ ↦ pbBridgeGrowth m₀ m₁)
      t (pbBridgeMean x₀ x₁ t) := by
  intro hpaper
  set η : EuclideanSpace ℝ (Fin d) := pbBridgeMean x₀ x₁ t
  have htrue := pbBridgeMeasureDensity_satisfiesContinuitySourceAt hν hm₀ hm₁ ht x₀ x₁ η
  have hdiv_eq :
      vecDivergence (fun y ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t y •
          pbBridgePaperProbFlowDrift x₀ x₁ t y) η =
        vecDivergence (fun y ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t y •
          pbBridgeProbFlowDrift x₀ x₁ t y) η := by
    linarith [hpaper.pde_eq, htrue.pde_eq]
  rw [vecDivergence_smul hpaper.diff_space hpaper.diff_drift,
    vecDivergence_smul htrue.diff_space htrue.diff_drift] at hdiv_eq
  have hu_at_η : pbBridgePaperProbFlowDrift x₀ x₁ t η = pbBridgeProbFlowDrift x₀ x₁ t η := by
    simp [pbBridgePaperProbFlowDrift_def, pbBridgeProbFlowDrift_def, η]
  have hdiv_paper : vecDivergence (pbBridgePaperProbFlowDrift x₀ x₁ t) η =
      ((1 - 2 * t) / (t * (1 - t))) * (d : ℝ) :=
    vecDivergence_smul_sub_add_const ((1 - 2 * t) / (t * (1 - t))) η (x₁ - x₀) η
  have hdiv_true : vecDivergence (pbBridgeProbFlowDrift x₀ x₁ t) η =
      ((1 - 2 * t) / (2 * t * (1 - t))) * (d : ℝ) :=
    vecDivergence_smul_sub_add_const ((1 - 2 * t) / (2 * t * (1 - t))) η (x₁ - x₀) η
  rw [hu_at_η, hdiv_paper, hdiv_true] at hdiv_eq
  have hρ_pos : 0 < pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ t η :=
    pbBridgeMeasureDensity_pos hν hm₀ hm₁ ht x₀ x₁ η
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul_eq : ((1 - 2 * t) / (t * (1 - t))) * (d : ℝ) =
      ((1 - 2 * t) / (2 * t * (1 - t))) * (d : ℝ) :=
    mul_left_cancel₀ hρ_pos.ne' (by linarith)
  have hcoeff_eq : (1 - 2 * t) / (t * (1 - t)) = (1 - 2 * t) / (2 * t * (1 - t)) :=
    mul_right_cancel₀ hd_pos.ne' hmul_eq
  have ht0 : t ≠ 0 := ht.1.ne'
  have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have h12 : 1 - 2 * t ≠ 0 := by
    intro h0
    apply ht_half
    linarith
  have hdiff : (1 - 2 * t) / (t * (1 - t)) - (1 - 2 * t) / (2 * t * (1 - t)) =
      (1 - 2 * t) / (2 * t * (1 - t)) := by
    field_simp [ht0, ht1]
    ring
  rw [sub_eq_zero.mpr hcoeff_eq] at hdiff
  exact (div_ne_zero h12 (mul_ne_zero (mul_ne_zero two_ne_zero ht0) ht1)) hdiff.symm

/-- Parameter-free counterexample at $d = 1, \nu = 1, m_0 = 1, m_1 = 1, \bm{x}_0 = \bm{0},
\bm{x}_1 = \bm{0}, t = 1 / 4, \bm{x} = \bm{0}$: `pbBridgePaperProbFlowDrift` does not satisfy
`SatisfiesContinuitySourceAt`. -/
theorem not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift_quarter :
    ¬ SatisfiesContinuitySourceAt
      (pbBridgeMeasureDensity 1 1 1 (0 : EuclideanSpace ℝ (Fin 1)) 0)
      (pbBridgePaperProbFlowDrift 0 0) (fun _ _ ↦ pbBridgeGrowth 1 1) (1 / 4) 0 := by
  simpa only [pbBridgeMean_self] using
    not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift (t := 1 / 4)
      le_rfl one_pos one_pos one_pos ⟨by norm_num, by norm_num⟩ (by norm_num)
      (0 : EuclideanSpace ℝ (Fin 1)) 0

end ConditionalGenerators

/-! ### 3. Multi-interval affine time rescaling and semi-coupling Radon–Nikodym normalization -/

section MultiIntervalAndSemiCoupling

variable {d : ℕ}

/-- Affine global time $t = t_0 + (t_1 - t_0) u$ mapping normalized local time `u ∈ (0, 1)` onto an
observation sub-interval `(t₀, t₁)`. -/
def intervalGlobalTime (t₀ t₁ u : ℝ) : ℝ :=
  t₀ + (t₁ - t₀) * u

/-- Definitional unfolding of `intervalGlobalTime`. -/
theorem intervalGlobalTime_def (t₀ t₁ u : ℝ) :
    intervalGlobalTime t₀ t₁ u = t₀ + (t₁ - t₀) * u :=
  rfl

/-- Normalized local time $u = \frac{t - t_0}{t_1 - t_0}$ inverse to `intervalGlobalTime`. -/
def intervalLocalTime (t₀ t₁ t : ℝ) : ℝ :=
  (t - t₀) / (t₁ - t₀)

/-- Definitional unfolding of `intervalLocalTime`. -/
theorem intervalLocalTime_def (t₀ t₁ t : ℝ) :
    intervalLocalTime t₀ t₁ t = (t - t₀) / (t₁ - t₀) :=
  rfl

@[simp]
theorem intervalGlobalTime_zero (t₀ t₁ : ℝ) : intervalGlobalTime t₀ t₁ 0 = t₀ := by
  simp [intervalGlobalTime_def]

@[simp]
theorem intervalGlobalTime_one (t₀ t₁ : ℝ) : intervalGlobalTime t₀ t₁ 1 = t₁ := by
  simp [intervalGlobalTime_def]

/-- Left inverse identity `intervalLocalTime t₀ t₁ (intervalGlobalTime t₀ t₁ u) = u` for `t₀ < t₁`.
-/
@[simp]
theorem intervalLocalTime_intervalGlobalTime {t₀ t₁ : ℝ} (ht : t₀ < t₁) (u : ℝ) :
    intervalLocalTime t₀ t₁ (intervalGlobalTime t₀ t₁ u) = u := by
  rw [intervalLocalTime_def, intervalGlobalTime_def, add_sub_cancel_left,
    mul_div_cancel_left₀ u (sub_pos.mpr ht).ne']

/-- Right inverse identity `intervalGlobalTime t₀ t₁ (intervalLocalTime t₀ t₁ t) = t` for `t₀ < t₁`.
-/
@[simp]
theorem intervalGlobalTime_intervalLocalTime {t₀ t₁ : ℝ} (ht : t₀ < t₁) (t : ℝ) :
    intervalGlobalTime t₀ t₁ (intervalLocalTime t₀ t₁ t) = t := by
  rw [intervalGlobalTime_def, intervalLocalTime_def, mul_div_cancel₀ _ (sub_pos.mpr ht).ne',
    add_sub_cancel]

/-- `intervalGlobalTime t₀ t₁` maps `Ioo 0 1` into `Ioo t₀ t₁` when `t₀ < t₁`. -/
theorem intervalGlobalTime_mem_Ioo {t₀ t₁ u : ℝ} (ht : t₀ < t₁) (hu : u ∈ Ioo (0 : ℝ) 1) :
    intervalGlobalTime t₀ t₁ u ∈ Ioo t₀ t₁ := by
  have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht
  rw [intervalGlobalTime_def]
  exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

/-- `intervalLocalTime t₀ t₁` maps `Ioo t₀ t₁` into `Ioo 0 1` when `t₀ < t₁`. -/
theorem intervalLocalTime_mem_Ioo {t₀ t₁ t : ℝ} (ht : t₀ < t₁) (ht_mem : t ∈ Ioo t₀ t₁) :
    intervalLocalTime t₀ t₁ t ∈ Ioo (0 : ℝ) 1 := by
  have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht
  rw [intervalLocalTime_def]
  exact ⟨div_pos (sub_pos.mpr ht_mem.1) hΔ, (div_lt_one hΔ).mpr (sub_lt_sub_right ht_mem.2 t₀)⟩

private lemma hasDerivAt_intervalLocalTime (t₀ t₁ t : ℝ) :
    HasDerivAt (intervalLocalTime t₀ t₁) (1 / (t₁ - t₀)) t := by
  have h := ((hasDerivAt_id' t).sub_const t₀).div_const (t₁ - t₀)
  exact h

/-- Multi-interval rescaled Poisson–Brownian bridge measure density on `(t₀, t₁)`, obtained by
evaluating `pbBridgeMeasureDensity` at normalized local time `intervalLocalTime t₀ t₁ t`. -/
def pbBridgeIntervalMeasureDensity (ν m₀ m₁ t₀ t₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ (intervalLocalTime t₀ t₁ t) x

/-- Definitional unfolding of `pbBridgeIntervalMeasureDensity`. -/
theorem pbBridgeIntervalMeasureDensity_def (ν m₀ m₁ t₀ t₁ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pbBridgeIntervalMeasureDensity ν m₀ m₁ t₀ t₁ x₀ x₁ t x =
      pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ (intervalLocalTime t₀ t₁ t) x :=
  rfl

/-- Physical-time log-mass derivative on `[t₀, t₁]`:
$\frac{\mathrm{d}}{\mathrm{d}t}\ln m_{(t-t_0)/(t_1-t_0)} = \frac{\ln m_1 - \ln m_0}{t_1 - t_0}$. -/
theorem hasDerivAt_log_pbBridgeMass_intervalLocalTime {m₀ m₁ t₀ t₁ : ℝ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (pbBridgeMass m₀ m₁ (intervalLocalTime t₀ t₁ s)))
      (pbBridgeGrowth m₀ m₁ / (t₁ - t₀)) t := by
  have hcomp := (hasDerivAt_log_pbBridgeMass hm₀ hm₁ (intervalLocalTime t₀ t₁ t)).comp t
    (hasDerivAt_intervalLocalTime t₀ t₁ t)
  have hval : (Real.log m₁ - Real.log m₀) * (1 / (t₁ - t₀)) =
      pbBridgeGrowth m₀ m₁ / (t₁ - t₀) := by
    rw [pbBridgeGrowth_def, mul_one_div]
  exact hval ▸ hcomp

/-- **Multi-Interval Continuity Equation with Source**: for `t₀ < t₁`, `t ∈ Ioo t₀ t₁`, `0 < ν`,
`0 < m₀`, and `0 < m₁`, `pbBridgeIntervalMeasureDensity` satisfies `SatisfiesContinuitySourceAt` in
physical time `t` with rescaled velocity `(t₁ - t₀)⁻¹ • pbBridgeProbFlowDrift` and rescaled growth
rate `pbBridgeGrowth m₀ m₁ / (t₁ - t₀)`. -/
theorem pbBridgeIntervalMeasureDensity_satisfiesContinuitySourceAt
    {ν m₀ m₁ t₀ t₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (ht₀₁ : t₀ < t₁) (ht : t ∈ Ioo t₀ t₁) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesContinuitySourceAt (pbBridgeIntervalMeasureDensity ν m₀ m₁ t₀ t₁ x₀ x₁)
      (fun s y ↦ (1 / (t₁ - t₀)) • pbBridgeProbFlowDrift x₀ x₁ (intervalLocalTime t₀ t₁ s) y)
      (fun _ _ ↦ pbBridgeGrowth m₀ m₁ / (t₁ - t₀)) t x := by
  have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  set u : ℝ := intervalLocalTime t₀ t₁ t
  have hu : u ∈ Ioo (0 : ℝ) 1 := intervalLocalTime_mem_Ioo ht₀₁ ht
  have hce := pbBridgeMeasureDensity_satisfiesContinuitySourceAt hν hm₀ hm₁ hu x₀ x₁ x
  have hdt : HasDerivAt (fun s ↦ pbBridgeIntervalMeasureDensity ν m₀ m₁ t₀ t₁ x₀ x₁ s x)
      (deriv (fun τ ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ τ x) u * (1 / (t₁ - t₀))) t :=
    hce.diff_time.hasDerivAt.comp (h := intervalLocalTime t₀ t₁)
      (h₂ := fun τ ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ τ x) t
      (hasDerivAt_intervalLocalTime t₀ t₁ t)
  refine ⟨hdt.differentiableAt, hce.diff_space, hce.diff_drift.const_smul (1 / (t₁ - t₀)), ?_⟩
  have hflux : (fun y ↦ pbBridgeIntervalMeasureDensity ν m₀ m₁ t₀ t₁ x₀ x₁ t y •
        ((1 / (t₁ - t₀)) • pbBridgeProbFlowDrift x₀ x₁ u y)) =
      fun y ↦ (1 / (t₁ - t₀)) •
        (pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ u y • pbBridgeProbFlowDrift x₀ x₁ u y) := by
    funext y
    rw [pbBridgeIntervalMeasureDensity_def, smul_comm]
  have hflux_diff : DifferentiableAt ℝ
      (fun y ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ u y • pbBridgeProbFlowDrift x₀ x₁ u y) x :=
    (hce.diff_space.hasFDerivAt.smul hce.diff_drift.hasFDerivAt).differentiableAt
  rw [hdt.deriv, hflux, vecDivergence_const_smul (1 / (t₁ - t₀)) hflux_diff]
  change deriv (fun τ ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ τ x) u * (1 / (t₁ - t₀)) +
      1 / (t₁ - t₀) * vecDivergence
        (fun y ↦ pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ u y • pbBridgeProbFlowDrift x₀ x₁ u y) x =
    pbBridgeGrowth m₀ m₁ / (t₁ - t₀) * pbBridgeMeasureDensity ν m₀ m₁ x₀ x₁ u x
  have hpde := congrArg (· / (t₁ - t₀)) hce.pde_eq
  field_simp [hΔ.ne'] at hpde ⊢
  linarith

/-- **Multi-Interval Fokker–Planck Equation with Source**: with physical Brownian bridge noise scale
`ν * √(t₁ - t₀)` on `t ∈ Ioo t₀ t₁` (`t₀ < t₁`), `pbBridgeIntervalMeasureDensity` satisfies
`SatisfiesFokkerPlanckSourceAt ν` with physical bridge SDE drift `(1 / (t₁ - t)) • (x₁ - x)` and
growth rate `pbBridgeGrowth m₀ m₁ / (t₁ - t₀)`. -/
theorem pbBridgeIntervalMeasureDensity_satisfiesFokkerPlanckSourceAt
    {ν m₀ m₁ t₀ t₁ t : ℝ} (hν : 0 < ν) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (ht₀₁ : t₀ < t₁) (ht : t ∈ Ioo t₀ t₁) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    SatisfiesFokkerPlanckSourceAt ν
      (pbBridgeIntervalMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ t₀ t₁ x₀ x₁)
      (fun s y ↦ (1 / (t₁ - s)) • (x₁ - y))
      (fun _ _ ↦ pbBridgeGrowth m₀ m₁ / (t₁ - t₀)) t x := by
  have hΔ : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hν' : 0 < ν * Real.sqrt (t₁ - t₀) := mul_pos hν (Real.sqrt_pos.mpr hΔ)
  set u : ℝ := intervalLocalTime t₀ t₁ t
  have hu : u ∈ Ioo (0 : ℝ) 1 := intervalLocalTime_mem_Ioo ht₀₁ ht
  have hfp := pbBridgeMeasureDensity_satisfiesFokkerPlanckSourceAt hν' hm₀ hm₁ hu x₀ x₁ x
  have hdt : HasDerivAt
      (fun s ↦ pbBridgeIntervalMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ t₀ t₁ x₀ x₁ s x)
      (deriv (fun τ ↦ pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ τ x) u *
        (1 / (t₁ - t₀))) t :=
    hfp.diff_time.hasDerivAt.comp (h := intervalLocalTime t₀ t₁)
      (h₂ := fun τ ↦ pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ τ x) t
      (hasDerivAt_intervalLocalTime t₀ t₁ t)
  have hsde_eq : ∀ y, (1 / (t₁ - t)) • (x₁ - y) =
      (1 / (t₁ - t₀)) • pbBridgeSdeDrift x₁ u y := by
    intro y
    rw [pbBridgeSdeDrift_def, smul_smul]
    congr 1
    have ht1 : t₁ - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    dsimp only [u]
    rw [intervalLocalTime_def]
    field_simp [hΔ.ne', ht1]
    ring
  have hu_fn : (fun y ↦ (1 / (t₁ - t)) • (x₁ - y)) =
      fun y ↦ (1 / (t₁ - t₀)) • pbBridgeSdeDrift x₁ u y := funext hsde_eq
  refine ⟨hdt.differentiableAt, hfp.contDiff_space, ?_, ?_⟩
  · rw [hu_fn]; exact hfp.diff_drift.const_smul (1 / (t₁ - t₀))
  · have hflux : (fun y ↦
          pbBridgeIntervalMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ t₀ t₁ x₀ x₁ t y •
            ((1 / (t₁ - t)) • (x₁ - y))) =
        fun y ↦ (1 / (t₁ - t₀)) •
          (pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ u y •
            pbBridgeSdeDrift x₁ u y) := by
      funext y
      rw [hsde_eq, pbBridgeIntervalMeasureDensity_def, smul_comm]
    have hρ_diff : DifferentiableAt ℝ
        (pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ u) x :=
      hfp.contDiff_space.differentiableAt two_ne_zero
    have hflux_diff : DifferentiableAt ℝ
        (fun y ↦ pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ u y •
          pbBridgeSdeDrift x₁ u y) x :=
      (hρ_diff.hasFDerivAt.smul hfp.diff_drift.hasFDerivAt).differentiableAt
    have hρ_fn : pbBridgeIntervalMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ t₀ t₁ x₀ x₁ t =
        pbBridgeMeasureDensity (ν * Real.sqrt (t₁ - t₀)) m₀ m₁ x₀ x₁ u := rfl
    rw [hdt.deriv, hflux, vecDivergence_const_smul (1 / (t₁ - t₀)) hflux_diff, hρ_fn]
    have hν_sq : (ν * Real.sqrt (t₁ - t₀)) ^ 2 = ν ^ 2 * (t₁ - t₀) := by
      rw [mul_pow, Real.sq_sqrt hΔ.le]
    have hpde := hfp.pde_eq
    rw [hν_sq] at hpde
    have hpde_div := congrArg (· / (t₁ - t₀)) hpde
    field_simp [hΔ.ne'] at hpde_div ⊢
    linarith

/-- Semi-coupling Radon–Nikodym weight normalization at `t = 0`: setting $m_0(\bm{z}) = 1$ and
$m_1(\bm{z}) = \frac{\mathrm{d}\gamma_1}{\mathrm{d}\gamma_0}(\bm{z})$ under $\bm{z} \sim \gamma_0$
recovers `γ₀` at `t = 0`. -/
theorem withDensity_pbBridgeMass_rnDeriv_zero {Z : Type*} [MeasurableSpace Z]
    (γ₀ γ₁ : Measure Z) :
    γ₀.withDensity (fun z ↦ ENNReal.ofReal (pbBridgeMass 1 (γ₁.rnDeriv γ₀ z).toReal 0)) = γ₀ := by
  simp

/-- Semi-coupling Radon–Nikodym weight normalization at `t = 1`: when `γ₁ ≪ γ₀` are finite
measures on `Z`, setting $m_0(\bm{z}) = 1$ and
$m_1(\bm{z}) = \frac{\mathrm{d}\gamma_1}{\mathrm{d}\gamma_0}(\bm{z})$ under $\bm{z} \sim \gamma_0$
recovers the target semi-coupling marginal `γ₁` at `t = 1`. -/
theorem withDensity_pbBridgeMass_rnDeriv_one {Z : Type*} [MeasurableSpace Z]
    (γ₀ γ₁ : Measure Z) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] (habs : γ₁ ≪ γ₀) :
    γ₀.withDensity (fun z ↦ ENNReal.ofReal (pbBridgeMass 1 (γ₁.rnDeriv γ₀ z).toReal 1)) = γ₁ := by
  have hae : (fun z ↦ ENNReal.ofReal (pbBridgeMass 1 (γ₁.rnDeriv γ₀ z).toReal 1)) =ᵐ[γ₀]
      γ₁.rnDeriv γ₀ := by
    filter_upwards [γ₁.rnDeriv_lt_top γ₀] with z hz
    rw [pbBridgeMass_one, ENNReal.ofReal_toReal hz.ne]
  rw [withDensity_congr_ae hae]
  exact Measure.withDensity_rnDeriv_eq γ₁ γ₀ habs

end MultiIntervalAndSemiCoupling

/-! ### 4. Score weighting schedule $\lambda(t) = \nu\sqrt{t(1-t)}$ and Gaussian standardization -/

section ScoreWeighting

variable {d : ℕ}

/-- Score-loss stabilization weighting schedule $\lambda(t) = \nu\sqrt{t(1 - t)}$. -/
def usbScoreWeight (ν t : ℝ) : ℝ :=
  ν * Real.sqrt (t * (1 - t))

/-- Definitional unfolding of `usbScoreWeight`. -/
theorem usbScoreWeight_def (ν t : ℝ) :
    usbScoreWeight ν t = ν * Real.sqrt (t * (1 - t)) :=
  rfl

/-- `usbScoreWeight` equals the conditional bridge standard deviation `pbBridgeStd`. -/
theorem usbScoreWeight_eq_pbBridgeStd (ν t : ℝ) :
    usbScoreWeight ν t = pbBridgeStd ν t :=
  rfl

/-- Strict positivity of `usbScoreWeight ν t` for `0 < ν` and `t ∈ Ioo 0 1`. -/
theorem usbScoreWeight_pos {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < usbScoreWeight ν t :=
  pbBridgeStd_pos hν ht

/-- Squared weighting schedule `(usbScoreWeight ν t) ^ 2 = ν ^ 2 * t * (1 - t)` on `[0, 1]`. -/
theorem usbScoreWeight_sq {ν t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (usbScoreWeight ν t) ^ 2 = ν ^ 2 * t * (1 - t) :=
  pbBridgeStd_sq ht0 ht1

/-- **Stabilized Score-Loss Norm Identity**: for `0 < ν` and `t ∈ Ioo 0 1`, scaling the score error
by $\lambda(t) = \nu\sqrt{t(1-t)}$ eliminates the singular denominator $\nu^2 t(1-t)$ and reduces
the regression residual to $\lambda(t)\bm{s}_{\bm{\theta}} + \lambda(t)^{-1}(\bm{x} - \bm{\eta}_t)$.
-/
theorem usbScoreWeight_sq_mul_norm_sub_pbBridgeScore_sq {ν t : ℝ} (hν : 0 < ν)
    (ht : t ∈ Ioo (0 : ℝ) 1) (sΘ x₀ x₁ x : EuclideanSpace ℝ (Fin d)) :
    (usbScoreWeight ν t) ^ 2 * ‖sΘ - pbBridgeScore ν x₀ x₁ t x‖ ^ 2 =
      ‖usbScoreWeight ν t • sΘ + (usbScoreWeight ν t)⁻¹ • (x - pbBridgeMean x₀ x₁ t)‖ ^ 2 := by
  set w : ℝ := usbScoreWeight ν t
  have hw : 0 < w := usbScoreWeight_pos hν ht
  have hw_sq : w ^ 2 = ν ^ 2 * t * (1 - t) := usbScoreWeight_sq ht.1.le ht.2.le
  have hvec : w • (sΘ - pbBridgeScore ν x₀ x₁ t x) =
      w • sΘ + w⁻¹ • (x - pbBridgeMean x₀ x₁ t) := by
    ext i
    simp only [pbBridgeScore_def, ← hw_sq, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul]
    field_simp [hw.ne']
    ring
  rw [← hvec, norm_smul, Real.norm_of_nonneg hw.le, mul_pow]

/-- Reparameterization identity: for `0 < ν` and `t ∈ Ioo 0 1`, pushing forward the standard
Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))` by
`ε ↦ pbBridgeMean x₀ x₁ t + usbScoreWeight ν t • ε` produces the conditional Gaussian measure with
Lebesgue density `pbBridgeDensity ν x₀ x₁ t`. -/
theorem map_stdGaussian_pbBridge {ν t : ℝ} (hν : 0 < ν) (ht : t ∈ Ioo (0 : ℝ) 1)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun ε ↦ pbBridgeMean x₀ x₁ t + usbScoreWeight ν t • ε) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (pbBridgeDensity ν x₀ x₁ t x)) := by
  set w : ℝ := usbScoreWeight ν t
  have hw : 0 < w := usbScoreWeight_pos hν ht
  set η : EuclideanSpace ℝ (Fin d) := pbBridgeMean x₀ x₁ t
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun ε ↦ w • ε
      map_add' := fun x y ↦ smul_add w x y
      map_smul' := fun c x ↦ by simp [smul_smul, mul_comm]
      invFun := fun z ↦ w⁻¹ • z
      left_inv := fun ε ↦ by simp [smul_smul, inv_mul_cancel₀ hw.ne']
      right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hw.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA_apply : ∀ ε, A ε = w • ε := fun _ ↦ rfl
  have hA_symm : ∀ z, A.symm z = w⁻¹ • z := fun _ ↦ rfl
  have hA_lin : (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      w • LinearMap.id := by
    ext z; rfl
  have hdet : |(LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹| =
      w ^ (-(d : ℝ)) := by
    rw [hA_lin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_inv, abs_of_pos (pow_pos hw d), ← Real.rpow_natCast w d, ← Real.rpow_neg hw.le]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  have hfun : (fun ε ↦ η + w • ε) = fun ε ↦ η + A ε := funext fun ε ↦ by rw [hA_apply]
  rw [hfun, Measure.map_affine_withDensity volume A η]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hdet, hA_symm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _), Fintype.card_fin,
    pbBridgeDensity_def, cgmpDensity_eq (η := fun s (_ : Unit) ↦ pbBridgeMean x₀ x₁ s)
      (σ := fun s _ ↦ pbBridgeStd ν s) hw x]
  congr 1
  have hnorm : -‖w⁻¹ • (x - η)‖ ^ 2 / 2 = -‖x - η‖ ^ 2 / (2 * w ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), mul_pow, inv_pow]
    ring
  rw [hnorm]
  dsimp only [w, η]
  rw [usbScoreWeight_eq_pbBridgeStd]
  ring

/-- **Standardized Noise Law for Score Matching**: for `0 < ν` and `t ∈ Ioo 0 1`, pushing forward
`volume.withDensity (fun x ↦ ENNReal.ofReal (pbBridgeDensity ν x₀ x₁ t x))` under the
standardization map `x ↦ (usbScoreWeight ν t)⁻¹ • (x - pbBridgeMean x₀ x₁ t)` yields the canonical
standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem map_withDensity_pbBridgeDensity_eq_stdGaussian {ν t : ℝ} (hν : 0 < ν)
    (ht : t ∈ Ioo (0 : ℝ) 1) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (pbBridgeDensity ν x₀ x₁ t x))).map
        (fun x ↦ (usbScoreWeight ν t)⁻¹ • (x - pbBridgeMean x₀ x₁ t)) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hw : (usbScoreWeight ν t) ≠ 0 := (usbScoreWeight_pos hν ht).ne'
  rw [← map_stdGaussian_pbBridge hν ht x₀ x₁, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x ↦ (usbScoreWeight ν t)⁻¹ • (x - pbBridgeMean x₀ x₁ t)) ∘
      fun ε ↦ pbBridgeMean x₀ x₁ t + usbScoreWeight ν t • ε) = id := by
    funext ε
    simp only [Function.comp_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hw, one_smul,
      id_eq]
  rw [hcomp, Measure.map_id]

end ScoreWeighting

/-! ### 5. Microscopic Poisson bridge and infinitesimal mass-unit limit -/

section MicroscopicPoissonBridge

/-- **Exact Poisson-to-Binomial Conditional Law**: if $X_1 \sim \mathrm{Poisson}(tr)$ and
$X_2 \sim \mathrm{Poisson}((1 - t)r)$ are independent with rate `0 < r : ℝ≥0` and
`t : unitInterval`, then for every total count `n : ℕ` and intermediate count `k : ℕ`, the
conditional probability $\mathbb{P}(X_1 = k \mid X_1 + X_2 = n)$ equals the binomial mass
`(binomial n t).real {k}`. -/
theorem poissonMeasure_prod_cond_eq_binomial_real {r : ℝ≥0} (hr : 0 < r)
    (t : unitInterval) (n k : ℕ) :
    let μ := (poissonMeasure (⟨(t : ℝ), t.2.1⟩ * r)).prod
      (poissonMeasure (⟨1 - (t : ℝ), unitInterval.one_sub_nonneg t⟩ * r))
    μ.real {z : ℕ × ℕ | z.1 = k ∧ z.1 + z.2 = n} / μ.real {z : ℕ × ℕ | z.1 + z.2 = n} =
      (binomial n t).real {k} := by
  intro μ
  set r₁ : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩ * r
  set r₂ : ℝ≥0 := ⟨1 - (t : ℝ), unitInterval.one_sub_nonneg t⟩ * r
  have hr12 : r₁ + r₂ = r := by
    apply Subtype.ext
    change (t : ℝ) * (r : ℝ) + (1 - (t : ℝ)) * (r : ℝ) = (r : ℝ)
    ring
  have hconv : μ.map (fun z : ℕ × ℕ ↦ z.1 + z.2) = poissonMeasure r :=
    hr12 ▸ poissonMeasure_conv_poissonMeasure r₁ r₂
  have hdenom : μ.real {z : ℕ × ℕ | z.1 + z.2 = n} = (poissonMeasure r).real {n} := by
    rw [← hconv, map_measureReal_apply (by fun_prop) (measurableSet_singleton n)]
    rfl
  by_cases hk : k ≤ n
  · have hset : {z : ℕ × ℕ | z.1 = k ∧ z.1 + z.2 = n} = ({k} : Set ℕ) ×ˢ ({n - k} : Set ℕ) := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
      lia
    have hnum : μ.real {z : ℕ × ℕ | z.1 = k ∧ z.1 + z.2 = n} =
        (poissonMeasure r₁).real {k} * (poissonMeasure r₂).real {n - k} := by
      rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    rw [hnum, hdenom, poissonMeasure_real_singleton, poissonMeasure_real_singleton,
      poissonMeasure_real_singleton, binomial_real_singleton]
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hexp_ne : Real.exp (-(r : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hk_ne : ((k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : (((n - k))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn_ne : ((n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hr1_coe : (r₁ : ℝ) = (t : ℝ) * (r : ℝ) := rfl
    have hr2_coe : (r₂ : ℝ) = (1 - (t : ℝ)) * (r : ℝ) := rfl
    rw [hr1_coe, hr2_coe, mul_pow, mul_pow]
    have hexp_sum : Real.exp (-((t : ℝ) * (r : ℝ))) * Real.exp (-((1 - (t : ℝ)) * (r : ℝ))) =
        Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hr_pow : (r : ℝ) ^ k * (r : ℝ) ^ (n - k) = (r : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hchoose : (n.choose k : ℝ) * ((k)! : ℝ) * (((n - k))! : ℝ) = ((n)! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hnum_simp : (Real.exp (-((t : ℝ) * (r : ℝ))) * ((t : ℝ) ^ k * (r : ℝ) ^ k) / (k)!) *
        (Real.exp (-((1 - (t : ℝ)) * (r : ℝ))) *
          ((1 - (t : ℝ)) ^ (n - k) * (r : ℝ) ^ (n - k)) / (n - k)!) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n) *
          ((t : ℝ) ^ k * (1 - (t : ℝ)) ^ (n - k)) / (((k)! : ℝ) * (((n - k))! : ℝ)) := by
      calc
        _ = (Real.exp (-((t : ℝ) * (r : ℝ))) * Real.exp (-((1 - (t : ℝ)) * (r : ℝ)))) *
            ((r : ℝ) ^ k * (r : ℝ) ^ (n - k)) *
            ((t : ℝ) ^ k * (1 - (t : ℝ)) ^ (n - k)) / (((k)! : ℝ) * (((n - k))! : ℝ)) := by ring
        _ = _ := by rw [hexp_sum, hr_pow]
    rw [hnum_simp]
    have hrn_ne : (r : ℝ) ^ n ≠ 0 := pow_ne_zero n hr_ne
    field_simp [hexp_ne, hrn_ne, hk_ne, hnk_ne, hn_ne]
    rw [← hchoose]
    ring
  · have hlt : n < k := not_le.mp hk
    have hempty : {z : ℕ × ℕ | z.1 = k ∧ z.1 + z.2 = n} = ∅ := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      lia
    rw [hempty, measureReal_empty, zero_div, binomial_real_singleton,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]

/-- Discrete integer-valued Poisson bridge `N₀ + Bin(N₁ - N₀, t)` connecting initial count `N₀` and
terminal count `N₁` at normalized time `t : unitInterval`. -/
def poissonBridgeNat (N₀ N₁ : ℕ) (t : unitInterval) : Measure ℕ :=
  (binomial (N₁ - N₀) t).map (fun k ↦ N₀ + k)

/-- Definitional unfolding of `poissonBridgeNat`. -/
theorem poissonBridgeNat_def (N₀ N₁ : ℕ) (t : unitInterval) :
    poissonBridgeNat N₀ N₁ t = (binomial (N₁ - N₀) t).map (fun k ↦ N₀ + k) :=
  rfl

/-- `poissonBridgeNat N₀ N₁ t` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_poissonBridgeNat (N₀ N₁ : ℕ) (t : unitInterval) :
    IsProbabilityMeasure (poissonBridgeNat N₀ N₁ t) := by
  rw [poissonBridgeNat_def]
  infer_instance

/-- Singleton probability mass `(poissonBridgeNat N₀ N₁ t).real {N₀ + k} =
(binomial (N₁ - N₀) t).real {k}`. -/
theorem poissonBridgeNat_real_singleton (N₀ N₁ k : ℕ) (t : unitInterval) :
    (poissonBridgeNat N₀ N₁ t).real {N₀ + k} = (binomial (N₁ - N₀) t).real {k} := by
  rw [poissonBridgeNat_def,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
  congr 1
  ext m
  simp

/-- Mass-rescaled discrete Poisson bridge `M₀ + Δm * Bin(n, t)` on `ℝ` with initial log-mass `M₀`,
mass quantum `Δm`, and `n` discrete jump trials at time `t : unitInterval`. -/
def poissonBridgeMass (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) : Measure ℝ :=
  (binomial n t).map (fun k : ℕ ↦ M₀ + Δm * (k : ℝ))

/-- Definitional unfolding of `poissonBridgeMass`. -/
theorem poissonBridgeMass_def (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    poissonBridgeMass M₀ Δm n t = (binomial n t).map (fun k : ℕ ↦ M₀ + Δm * (k : ℝ)) :=
  rfl

/-- `poissonBridgeMass M₀ Δm n t` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_poissonBridgeMass (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    IsProbabilityMeasure (poissonBridgeMass M₀ Δm n t) := by
  rw [poissonBridgeMass_def]
  infer_instance

/-- Scaling `poissonBridgeNat N₀ N₁ t` by mass unit `Δm` yields
`poissonBridgeMass (Δm * N₀) Δm (N₁ - N₀) t`. -/
theorem map_poissonBridgeNat_eq_poissonBridgeMass (N₀ N₁ : ℕ) (Δm : ℝ) (t : unitInterval) :
    (poissonBridgeNat N₀ N₁ t).map (fun m : ℕ ↦ Δm * (m : ℝ)) =
      poissonBridgeMass (Δm * (N₀ : ℝ)) Δm (N₁ - N₀) t := by
  rw [poissonBridgeNat_def, poissonBridgeMass_def,
    Measure.map_map (by fun_prop) Measurable.of_discrete]
  congr 1
  funext k
  simp [Function.comp_apply, Nat.cast_add, mul_add]

private lemma poissonBridgeMass_eq_map_cast (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    poissonBridgeMass M₀ Δm n t =
      ((binomial n t).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ M₀ + Δm * x) := by
  rw [poissonBridgeMass_def, Measure.map_map (by fun_prop) Measurable.of_discrete]
  rfl

private lemma integrable_of_continuous_poissonBridgeMass {M₀ Δm : ℝ} {n : ℕ} {t : unitInterval}
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (poissonBridgeMass M₀ Δm n t) := by
  rw [poissonBridgeMass_def,
    integrable_map_measure hg.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact integrable_binomial _

/-- **Expectation of `poissonBridgeMass`**: $\mathbb{E}[\mathcal{P}(t)] = M_0 + \Delta m\, n\, t$.
-/
theorem integral_id_poissonBridgeMass (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    (∫ y, y ∂poissonBridgeMass M₀ Δm n t) = M₀ + Δm * (n : ℝ) * (t : ℝ) := by
  let μ_bin : Measure ℝ := (binomial n t).map (Nat.cast : ℕ → ℝ)
  have hmean_bin : (∫ x : ℝ, x ∂μ_bin) = (t : ℝ) * (n : ℝ) :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := μ_bin))
  rw [poissonBridgeMass_eq_map_cast, integral_map (by fun_prop) (f := fun y : ℝ ↦ y) (by fun_prop),
    integral_add (integrable_const M₀)
      ((integrable_map_cast_binomial (fun x : ℝ ↦ x)).const_mul Δm),
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean_bin]
  ring

/-- When $M_1 = M_0 + n\Delta m$, the expectation of `poissonBridgeMass M₀ Δm n t` equals the linear
interpolant $(1 - t) M_0 + t M_1$. -/
theorem integral_id_poissonBridgeMass_of_endpoint {M₀ M₁ Δm : ℝ} {n : ℕ}
    (hM : M₁ = M₀ + (n : ℝ) * Δm) (t : unitInterval) :
    (∫ y, y ∂poissonBridgeMass M₀ Δm n t) = (1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁ := by
  rw [integral_id_poissonBridgeMass, hM]
  ring

/-- **Variance of `poissonBridgeMass`**: $\mathrm{Var}(\mathcal{P}(t)) = \Delta m^2 n t(1 - t)$. -/
theorem variance_id_poissonBridgeMass (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    Var[id; poissonBridgeMass M₀ Δm n t] = Δm ^ 2 * (n : ℝ) * (t : ℝ) * (1 - (t : ℝ)) := by
  let μ_bin : Measure ℝ := (binomial n t).map (Nat.cast : ℕ → ℝ)
  have hmap : poissonBridgeMass M₀ Δm n t = μ_bin.map (fun x : ℝ ↦ Δm * x + M₀) := by
    rw [poissonBridgeMass_eq_map_cast]
    congr 1
    funext x
    ring
  rw [hmap, variance_map aemeasurable_id (by fun_prop)]
  change Var[fun x : ℝ ↦ Δm * x + M₀; μ_bin] = _
  rw [variance_add_const (by fun_prop) M₀, variance_const_mul]
  change Δm ^ 2 * Var[id; μ_bin] = _
  rw [TauCeti.Probability.variance_id_map_cast_binomial n t]
  ring

/-- **Centered Second Moment of `poissonBridgeMass`**:
$\int (y - (M_0 + \Delta m\, n\, t))^2\,\mathrm{d}\mathcal{P}_t(y) = \Delta m^2 n t(1 - t)$. -/
theorem integral_sq_sub_mean_poissonBridgeMass (M₀ Δm : ℝ) (n : ℕ) (t : unitInterval) :
    (∫ y, (y - (M₀ + Δm * (n : ℝ) * (t : ℝ))) ^ 2 ∂poissonBridgeMass M₀ Δm n t) =
      Δm ^ 2 * (n : ℝ) * (t : ℝ) * (1 - (t : ℝ)) := by
  have hvar := variance_eq_integral (X := id) (μ := poissonBridgeMass M₀ Δm n t) aemeasurable_id
  simp only [id_eq] at hvar
  rw [integral_id_poissonBridgeMass, variance_id_poissonBridgeMass] at hvar
  exact hvar.symm

/-- Endpoint-increment form of the centered second moment: when $M_1 - M_0 = n\Delta m$, the
variance equals $\Delta m (M_1 - M_0) t(1 - t) = O(\Delta m)$. -/
theorem integral_sq_sub_mean_poissonBridgeMass_of_endpoint {M₀ M₁ Δm : ℝ} {n : ℕ}
    (hM : M₁ - M₀ = (n : ℝ) * Δm) (t : unitInterval) :
    (∫ y, (y - ((1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁)) ^ 2 ∂poissonBridgeMass M₀ Δm n t) =
      Δm * (M₁ - M₀) * (t : ℝ) * (1 - (t : ℝ)) := by
  have hmean : (1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁ = M₀ + Δm * (n : ℝ) * (t : ℝ) := by
    linarith [congrArg (· * (t : ℝ)) hM]
  rw [hmean, integral_sq_sub_mean_poissonBridgeMass, hM]
  ring

/-- **$L^2$ Mean-Square Convergence of the Rescaled Poisson Bridge**: setting $\Delta m =
(M_1 - M_0) / n$, the mean-square deviation of `poissonBridgeMass` around $(1 - t)M_0 + tM_1$
converges to `0` as `n → ∞`. -/
theorem tendsto_l2_poissonBridgeMass (M₀ M₁ : ℝ) (t : unitInterval) :
    Tendsto (fun n : ℕ ↦
        ∫ y, (y - ((1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁)) ^ 2
          ∂poissonBridgeMass M₀ ((M₁ - M₀) / (n : ℝ)) n t)
      atTop (𝓝 0) := by
  have hev : (fun n : ℕ ↦
        ∫ y, (y - ((1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁)) ^ 2
          ∂poissonBridgeMass M₀ ((M₁ - M₀) / (n : ℝ)) n t) =ᶠ[atTop]
      fun n : ℕ ↦ ((M₁ - M₀) ^ 2 * (t : ℝ) * (1 - (t : ℝ))) * ((n : ℝ)⁻¹) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hM : M₁ - M₀ = (n : ℝ) * ((M₁ - M₀) / (n : ℝ)) := (mul_div_cancel₀ _ hn_ne).symm
    rw [integral_sq_sub_mean_poissonBridgeMass_of_endpoint hM t]
    field_simp [hn_ne]
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using hinv.const_mul ((M₁ - M₀) ^ 2 * (t : ℝ) * (1 - (t : ℝ)))

/-- **Weak Convergence of the Rescaled Poisson Bridge to a Dirac Mass**: as the mass quantum
$\Delta m = (M_1 - M_0) / n \to 0$ (`n → ∞`), `poissonBridgeMass` converges weakly in
`ProbabilityMeasure ℝ` to `Measure.dirac ((1 - t) * M₀ + t * M₁)`. -/
theorem tendsto_poissonBridgeMass_dirac (M₀ M₁ : ℝ) (t : unitInterval) :
    Tendsto
      (fun n : ℕ ↦ (poissonBridgeMass M₀ ((M₁ - M₀) / (n : ℝ)) n t).toProbabilityMeasure)
      atTop
      (𝓝 (Measure.dirac ((1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁)).toProbabilityMeasure) := by
  set c : ℝ := (1 - (t : ℝ)) * M₀ + (t : ℝ) * M₁
  let μn : ℕ → Measure ℝ := fun n ↦ poissonBridgeMass M₀ ((M₁ - M₀) / (n : ℝ)) n t
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt f c := f.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (ε / 2) (half_pos hε)
  set K : ℝ := 2 * ‖f‖ / δ ^ 2
  have hl2 := (Metric.tendsto_nhds.mp (tendsto_l2_poissonBridgeMass M₀ M₁ t))
    (ε / (2 * (K + 1))) (div_pos hε (by positivity))
  filter_upwards [hl2] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
  have hf_int : Integrable (fun y ↦ f y) (μn n) :=
    integrable_of_continuous_poissonBridgeMass f.continuous
  have hdiff_eq : (∫ y, f y ∂μn n) - f c = ∫ y, (f y - f c) ∂μn n := by
    rw [integral_sub hf_int (integrable_const (f c)), integral_const, probReal_univ, one_smul]
  have hpwise : ∀ y : ℝ, |f y - f c| ≤ ε / 2 + K * (y - c) ^ 2 := by
    intro y
    by_cases hy : |y - c| < δ
    · have h1 : |f y - f c| < ε / 2 := by simpa [Real.dist_eq] using hclose hy
      have h2 : 0 ≤ K * (y - c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      linarith
    · have hge : δ ≤ |y - c| := not_lt.mp hy
      have hsq : δ ^ 2 ≤ (y - c) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hδ]
        exact hge
      have hbound : |f y - f c| ≤ 2 * ‖f‖ := by
        calc
          |f y - f c| ≤ |f y| + |f c| := abs_sub _ _
          _ = ‖f y‖ + ‖f c‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm y) (f.norm_coe_le_norm c)
          _ = 2 * ‖f‖ := by ring
      have hk_ge : 2 * ‖f‖ ≤ K * (y - c) ^ 2 := by
        dsimp only [K]
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  have habs_int : Integrable (fun y ↦ |f y - f c|) (μn n) :=
    integrable_of_continuous_poissonBridgeMass (f.continuous.sub continuous_const).abs
  have hsq_int : Integrable (fun y ↦ (y - c) ^ 2) (μn n) :=
    integrable_of_continuous_poissonBridgeMass ((continuous_id.sub continuous_const).pow 2)
  have hrhs_int : Integrable (fun y ↦ ε / 2 + K * (y - c) ^ 2) (μn n) :=
    (integrable_const (ε / 2)).add (hsq_int.const_mul K)
  rw [Real.dist_eq, hdiff_eq]
  calc
    |∫ y, (f y - f c) ∂μn n| ≤ ∫ y, |f y - f c| ∂μn n := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - f c)
    _ ≤ ∫ y, (ε / 2 + K * (y - c) ^ 2) ∂μn n := integral_mono habs_int hrhs_int hpwise
    _ = ε / 2 + K * ∫ y, (y - c) ^ 2 ∂μn n := by
      rw [integral_add (integrable_const _) (hsq_int.const_mul K), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    _ < ε := by
      have h2K_pos : (0 : ℝ) < 2 * (K + 1) := by positivity
      have hK_le : K * (∫ y, (y - c) ^ 2 ∂μn n) ≤ (K + 1) * (∫ y, (y - c) ^ 2 ∂μn n) :=
        mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hlt : (2 * (K + 1)) * (∫ y, (y - c) ^ 2 ∂μn n) < ε := (lt_div_iff₀' h2K_pos).mp hn
      linarith

/-- **Exponential Pushforward Limit Recovering `pbBridgeMass`**: taking $M_0 = \ln m_0$ and
$M_1 = \ln m_1$ for positive endpoint masses `0 < m₀`, `0 < m₁`, pushing the rescaled log-scale
Poisson bridge forward along `Real.exp` converges weakly in `ProbabilityMeasure ℝ` as `n → ∞` to
the Dirac mass at $m_0^{1 - t} m_1^t = \mathrm{pbBridgeMass}\ m_0\ m_1\ t$. -/
theorem tendsto_exp_poissonBridgeMass_dirac {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (t : unitInterval) :
    Tendsto
      (fun n : ℕ ↦
        ((poissonBridgeMass (Real.log m₀) ((Real.log m₁ - Real.log m₀) / (n : ℝ)) n
          t).toProbabilityMeasure).map Real.exp)
      atTop
      (𝓝 (Measure.dirac (pbBridgeMass m₀ m₁ (t : ℝ))).toProbabilityMeasure) := by
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_poissonBridgeMass_dirac (Real.log m₀) (Real.log m₁) t) Real.continuous_exp
  set c : ℝ := (1 - (t : ℝ)) * Real.log m₀ + (t : ℝ) * Real.log m₁
  have htarget :
      ((Measure.dirac c).toProbabilityMeasure).map Real.exp =
        (Measure.dirac (pbBridgeMass m₀ m₁ (t : ℝ))).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, Measure.map_dirac' Real.continuous_exp.measurable,
      ← pbBridgeMass_eq_exp hm₀ hm₁ (t : ℝ)]
  rwa [htarget] at hlim

end MicroscopicPoissonBridge

end Papers.arxiv_2605_00545
