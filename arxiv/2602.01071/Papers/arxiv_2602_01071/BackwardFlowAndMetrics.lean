module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Yoneda, "Vortex Stretching in the
   Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from
   a Partial Differential Equation Viewpoint", arXiv:2602.01071,
   https://arxiv.org/abs/2602.01071. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_01071.HeatKernelFlow

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Backward Discrete Lagrangian Flows, DDPM Marginals, Score Matching, and Reconstruction Metrics

This module formalizes the backward discrete Lagrangian flow recurrence, the closed-form DDPM
forward marginal distribution, the empirical and population score-matching objectives, and the
axisymmetric / planar hyperbolic characteristic flows and relative MAE metrics:

1. **Backward discrete Lagrangian Euler step**:
   `backwardEulerStep Δt v xNext k = xNext + Δt • v xNext k` and exact single-step inversion
   `backwardStep_eq_prev` when `v` evaluates `discreteBackwardVelocity`.
2. **DDPM forward Markov chain marginal law**:
   `ddpmAlpha`, `ddpmAlphaBar`, the recursive chain `ddpmChain`, unrolling `ddpmChain_unroll`,
   variance telescoping `ddpm_variance_telescope`, and the Gaussian marginal laws
   `hasLaw_ddpmChain` and `hasLaw_ddpmChain_eq_single_noise`.
3. **Empirical and population score-matching objectives**:
   `empiricalScoreLoss`, nonnegativity `empiricalScoreLoss_nonneg`, the empirical fiberwise
   conditional average `empiricalOptimalScore`, exact Pythagorean decomposition
   `empiricalScoreLoss_pythagorean`, global optimality `empiricalScoreLoss_minimizer`, zero-loss
   interpolation under injective transitions `empiricalScoreLoss_eq_zero_of_injective`,
   population $L^2$ conditional-expectation orthogonality `populationScoreLoss_orthogonal`, and
   conditional optimality `populationScoreLoss_minimizer` / `populationScoreLoss_minimizer_comap`.
4. **Hyperbolic strain characteristic flows and normalized relative MAE**:
   uniform time grids `timeGridStep` and `timeGridPoint`, Burgers-type axisymmetric characteristic
   flows `burgersCharR` and `burgersCharZ`, two-dimensional hyperbolic characteristic flows
   `hyperbolic2DCharR` and `hyperbolic2DCharZ`, the zero-limit counterexample
   `exists_counterexample_sec34_2DStep` and repaired discrete update `hyperbolic2DDiscreteStep`
   (`tendsto_hyperbolic2DDiscreteStep_deriv`), and the normalized relative mean absolute error
   `relativeMAE` with nonnegativity, zero-error, terminal-value bound, and scale-invariance
   theorems.

## Main declarations

* `Papers.arxiv_2602_01071.backwardEulerStep`, `backwardStep_eq_prev`
* `Papers.arxiv_2602_01071.ddpmAlpha`, `ddpmAlphaBar`, `ddpmChain`, `ddpmChain_unroll`,
  `ddpm_variance_telescope`, `hasLaw_ddpmChain`, `hasLaw_ddpmChain_eq_single_noise`
* `Papers.arxiv_2602_01071.empiricalScoreLoss`, `empiricalScoreLoss_nonneg`,
  `empiricalOptimalScore`, `empiricalScoreLoss_pythagorean`, `empiricalScoreLoss_minimizer`,
  `empiricalScoreLoss_eq_zero_of_injective`, `populationScoreLoss_orthogonal`,
  `populationScoreLoss_minimizer`, `populationScoreLoss_minimizer_comap`
* `Papers.arxiv_2602_01071.timeGridStep`, `timeGridPoint`, `timeGridPoint_zero`,
  `timeGridPoint_last`
* `Papers.arxiv_2602_01071.burgersInitial`, `burgersCharR`, `burgersCharZ`,
  `hasDerivAt_burgersCharR`, `hasDerivAt_burgersCharZ`, `burgersChar_zero`,
  `burgersCharZ_terminal_eq_initialR`
* `Papers.arxiv_2602_01071.hyperbolic2DCharR`, `hyperbolic2DCharZ`,
  `hasDerivAt_hyperbolic2DCharR`, `hasDerivAt_hyperbolic2DCharZ`, `hyperbolic2D_divFree`,
  `hyperbolic2D_terminal_swap`, `exists_counterexample_sec34_2DStep`,
  `hyperbolic2DDiscreteStep`, `tendsto_hyperbolic2DDiscreteStep_deriv`
* `Papers.arxiv_2602_01071.pathTotalVariation`, `relativeMAE`, `relativeMAE_nonneg`,
  `relativeMAE_eq_zero_of_eq`, `relativeMAE_terminal_le_one`, `relativeMAE_smul_invariant`
* `Papers.arxiv_2602_01071.witness_benchmarkSettings_and_backwardStep`,
  `witness_ddpm_and_empiricalScoreLoss`, `witness_ddpm_population_and_relativeMAE_unconditional`

## Source correspondence

- Source file: `main.tex`, Section 2.5 (`\subsection{Score functions
  arising in backward discrete Lagrangian flows and machine learning}`) and Section 3
  (`\section{Implementation of backward-time dynamics for axisymmetric Navier–Stokes flows}`).

## Formalization Notes

- In Section 3.4, the displayed two-dimensional discrete recurrence omits the additive state terms
  $R_k$ and $Z_k$ on the right-hand side; `exists_counterexample_sec34_2DStep` formalizes the
  resulting collapse of the displayed $R$-step to $0 \neq e^{2aT} s$ as $\Delta t \to 0^+$ under
  deterministic noise.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2602_01071

/-! ### 1. Backward Discrete Lagrangian Flow Recurrence -/

section BackwardEuler

/-- Single backward Euler step $x_k = x_{k+1} + \Delta t\, v(x_{k+1}, k)$ driven by a
time-conditioned velocity field `v`. -/
def backwardEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (v : E → ℕ → E) (xNext : E) (k : ℕ) : E :=
  xNext + Δt • v xNext k

/-- Function-level defining identity for `backwardEulerStep`. -/
theorem backwardEulerStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (v : E → ℕ → E) :
    backwardEulerStep Δt v = fun xNext k ↦ xNext + Δt • v xNext k := rfl

/-- Pointwise evaluation formula for `backwardEulerStep`. -/
@[simp, grind =]
theorem backwardEulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (v : E → ℕ → E) (xNext : E) (k : ℕ) :
    backwardEulerStep Δt v xNext k = xNext + Δt • v xNext k := rfl

/-- When `Δt ≠ 0`, substituting the exact discrete backward velocity
$\tilde{b}(x_{\mathrm{prev}}, y) = (x_{\mathrm{prev}} - y) / \Delta t$ into `backwardEulerStep`
recovers $x_{\mathrm{prev}}$ in a single step. -/
theorem backwardStep_eq_prev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (xPrev xNext : E) (k : ℕ) :
    backwardEulerStep Δt (fun y _ ↦ discreteBackwardVelocity Δt xPrev y) xNext k = xPrev := by
  rw [backwardEulerStep_apply, discreteBackwardVelocity_apply, smul_inv_smul₀ hΔt,
    add_sub_cancel]

end BackwardEuler

/-! ### 2. DDPM Forward Markov Chain and Closed-Form Gaussian Marginals -/

section DDPMChain

/-- Single-step retention factor $\alpha_s := 1 - \beta_s$ in a DDPM variance schedule. -/
def ddpmAlpha (β : ℕ → ℝ) (s : ℕ) : ℝ :=
  1 - β s

/-- Function-level defining identity for `ddpmAlpha`. -/
theorem ddpmAlpha_def (β : ℕ → ℝ) :
    ddpmAlpha β = fun s ↦ 1 - β s := rfl

/-- Pointwise evaluation formula for `ddpmAlpha`. -/
@[simp, grind =]
theorem ddpmAlpha_apply (β : ℕ → ℝ) (s : ℕ) :
    ddpmAlpha β s = 1 - β s := rfl

/-- Cumulative signal retention product $\bar{\alpha}_t := \prod_{s=1}^t \alpha_s$. -/
def ddpmAlphaBar (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc 1 t, ddpmAlpha β s

/-- Function-level defining identity for `ddpmAlphaBar`. -/
theorem ddpmAlphaBar_def (β : ℕ → ℝ) :
    ddpmAlphaBar β = fun t ↦ ∏ s ∈ Finset.Icc 1 t, ddpmAlpha β s := rfl

/-- Pointwise evaluation formula for `ddpmAlphaBar`. -/
@[simp, grind =]
theorem ddpmAlphaBar_apply (β : ℕ → ℝ) (t : ℕ) :
    ddpmAlphaBar β t = ∏ s ∈ Finset.Icc 1 t, ddpmAlpha β s := rfl

/-- At step `0`, the empty product gives $\bar{\alpha}_0 = 1$. -/
theorem ddpmAlphaBar_zero (β : ℕ → ℝ) :
    ddpmAlphaBar β 0 = 1 := by
  simp [ddpmAlphaBar_apply]

/-- Recursive step identity $\bar{\alpha}_{t+1} = \bar{\alpha}_t \alpha_{t+1}$. -/
theorem ddpmAlphaBar_succ (β : ℕ → ℝ) (t : ℕ) :
    ddpmAlphaBar β (t + 1) = ddpmAlphaBar β t * ddpmAlpha β (t + 1) := by
  rw [ddpmAlphaBar_apply, ddpmAlphaBar_apply, Finset.prod_Icc_succ_top (by omega)]

/-- Forward DDPM Markov chain
$x_{t+1} = \sqrt{1 - \beta_{t+1}}\,x_t + \sqrt{\beta_{t+1}}\,\varepsilon_{t+1}$ initialized at
$x_0$. -/
def ddpmChain {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (x₀ : E) (ε : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => x₀
  | t + 1, ω =>
    Real.sqrt (1 - β (t + 1)) • ddpmChain β x₀ ε t ω +
      Real.sqrt (β (t + 1)) • ε (t + 1) ω

/-- Initial value of `ddpmChain` at step `0`. -/
@[simp, grind =]
theorem ddpmChain_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (x₀ : E) (ε : ℕ → Ω → E) (ω : Ω) :
    ddpmChain β x₀ ε 0 ω = x₀ := rfl

/-- One-step transition identity for `ddpmChain`. -/
@[simp, grind =]
theorem ddpmChain_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (x₀ : E) (ε : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ddpmChain β x₀ ε (t + 1) ω =
      Real.sqrt (1 - β (t + 1)) • ddpmChain β x₀ ε t ω +
        Real.sqrt (β (t + 1)) • ε (t + 1) ω := rfl

private theorem ddpmAlpha_nonneg_of_le_one {β : ℕ → ℝ} {t : ℕ}
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, β s ≤ 1) {s : ℕ} (hs : s ∈ Finset.Icc 1 t) :
    0 ≤ ddpmAlpha β s :=
  sub_nonneg.mpr (hβ₁ s hs)

private theorem ddpmAlphaBar_nonneg_of_le_one {β : ℕ → ℝ} {t : ℕ}
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, β s ≤ 1) :
    0 ≤ ddpmAlphaBar β t := by
  rw [ddpmAlphaBar_apply]
  exact Finset.prod_nonneg fun s hs ↦ ddpmAlpha_nonneg_of_le_one hβ₁ hs

private theorem ddpmAlphaBar_le_one {β : ℕ → ℝ} (hβ : ∀ s, 0 < β s ∧ β s < 1) (t : ℕ) :
    ddpmAlphaBar β t ≤ 1 := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [ddpmAlphaBar_succ]
    calc ddpmAlphaBar β t * ddpmAlpha β (t + 1)
        ≤ 1 * ddpmAlpha β (t + 1) :=
          mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hβ (t + 1)).2.le)
      _ = ddpmAlpha β (t + 1) := one_mul _
      _ ≤ 1 := sub_le_self 1 (hβ (t + 1)).1.le

/-- Closed-form unrolling of the DDPM forward Markov chain in terms of the initial state `x₀` and
the innovation sequence `ε`:
$x_t = \sqrt{\bar{\alpha}_t}\,x_0 +
\sum_{s=1}^t \sqrt{\prod_{j=s+1}^t \alpha_j}\sqrt{1 - \alpha_s}\,\varepsilon_s$. -/
theorem ddpmChain_unroll {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℕ → ℝ} {t : ℕ} (hβ₀ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ β s)
    (hβ₁ : ∀ s ∈ Finset.Icc 1 t, β s ≤ 1) (x₀ : E) (ε : ℕ → Ω → E) (ω : Ω) :
    ddpmChain β x₀ ε t ω =
      Real.sqrt (ddpmAlphaBar β t) • x₀ +
        ∑ s ∈ Finset.Icc 1 t,
          (Real.sqrt (∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j) *
            Real.sqrt (1 - ddpmAlpha β s)) • ε s ω := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 (t + 1) := Finset.Icc_subset_Icc_right (by omega)
    have ht1 : t + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hα_t1 : 0 ≤ ddpmAlpha β (t + 1) := ddpmAlpha_nonneg_of_le_one hβ₁ ht1
    have h_ih := ih (fun s hs ↦ hβ₀ s (hsub hs)) (fun s hs ↦ hβ₁ s (hsub hs))
    rw [ddpmChain_succ, ← ddpmAlpha_apply β (t + 1), h_ih, smul_add, smul_smul,
      ← Real.sqrt_mul hα_t1, mul_comm (ddpmAlpha β (t + 1)), ← ddpmAlphaBar_succ]
    have hsum_smul :
        Real.sqrt (ddpmAlpha β (t + 1)) •
          ∑ s ∈ Finset.Icc 1 t,
            (Real.sqrt (∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j) *
              Real.sqrt (1 - ddpmAlpha β s)) • ε s ω =
        ∑ s ∈ Finset.Icc 1 t,
          (Real.sqrt (∏ j ∈ Finset.Icc (s + 1) (t + 1), ddpmAlpha β j) *
            Real.sqrt (1 - ddpmAlpha β s)) • ε s ω := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_mem := Finset.mem_Icc.mp hs
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j := by
        refine Finset.prod_nonneg fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        exact ddpmAlpha_nonneg_of_le_one hβ₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [smul_smul, ← mul_assoc, ← Real.sqrt_mul hα_t1, mul_comm (ddpmAlpha β (t + 1)),
        ← Finset.prod_Icc_succ_top (by omega)]
    have hlast :
        Real.sqrt (β (t + 1)) • ε (t + 1) ω =
          (Real.sqrt (∏ j ∈ Finset.Icc (t + 1 + 1) (t + 1), ddpmAlpha β j) *
            Real.sqrt (1 - ddpmAlpha β (t + 1))) • ε (t + 1) ω := by
      have hempty : Finset.Icc (t + 1 + 1) (t + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.prod_empty, Real.sqrt_one, one_mul, ddpmAlpha_apply, sub_sub_cancel]
    rw [hsum_smul, add_assoc]
    congr 1
    rw [Finset.sum_Icc_succ_top (by omega), hlast]

/-- Telescoping variance identity for the unrolled DDPM coefficients:
$\sum_{s=1}^t \left(\prod_{j=s+1}^t \alpha_j\right) (1 - \alpha_s) = 1 - \bar{\alpha}_t$. -/
theorem ddpm_variance_telescope (β : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t,
      (∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j) * (1 - ddpmAlpha β s) =
      1 - ddpmAlphaBar β t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hempty : Finset.Icc (t + 1 + 1) (t + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.prod_empty, one_mul]
    have hprefix :
        ∑ s ∈ Finset.Icc 1 t,
          (∏ j ∈ Finset.Icc (s + 1) (t + 1), ddpmAlpha β j) * (1 - ddpmAlpha β s) =
        ddpmAlpha β (t + 1) * (1 - ddpmAlphaBar β t) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_mem := Finset.mem_Icc.mp hs
      rw [Finset.prod_Icc_succ_top (by omega)]
      ring
    rw [hprefix, ddpmAlphaBar_succ]
    ring

/-- Single-noise Gaussian marginal law $\mathcal{N}(\sqrt{\bar{\alpha}_t}\,x_0,
(1 - \bar{\alpha}_t) I_d)$ for `√(ᾱ_t) • x₀ + √(1 - ᾱ_t) • ε₀`. -/
theorem hasLaw_ddpmChain_single_noise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (x₀ : EuclideanSpace ℝ (Fin d)) (ε₀ : Ω → EuclideanSpace ℝ (Fin d))
    (hε₀ : ProbabilityTheory.HasLaw ε₀
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hβ : ∀ s, 0 < β s ∧ β s < 1) (t : ℕ) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ Real.sqrt (ddpmAlphaBar β t) • x₀ +
        Real.sqrt (1 - ddpmAlphaBar β t) • ε₀ ω)
      (ProbabilityTheory.multivariateGaussian (Real.sqrt (ddpmAlphaBar β t) • x₀)
        ((1 - ddpmAlphaBar β t) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  set m : EuclideanSpace ℝ (Fin d) := Real.sqrt (ddpmAlphaBar β t) • x₀
  set c : ℝ := Real.sqrt (1 - ddpmAlphaBar β t)
  have hsq : c ^ 2 = 1 - ddpmAlphaBar β t :=
    Real.sq_sqrt (sub_nonneg.mpr (ddpmAlphaBar_le_one hβ t))
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one m c
  rw [smul_zero, add_zero, ← hstd, hsq] at hmap
  have haff : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ m + c • z) := by fun_prop
  have hcomp : ProbabilityTheory.HasLaw
      ((fun z : EuclideanSpace ℝ (Fin d) ↦ m + c • z) ∘ ε₀)
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ m + c • z)) P :=
    ProbabilityTheory.HasLaw.comp ⟨haff.aemeasurable, rfl⟩ hε₀
  rw [hmap] at hcomp
  exact hcomp

/-- Closed-form multivariate Gaussian marginal law of the DDPM forward chain at step `t`:
for independent standard Gaussian innovations $\varepsilon_s \sim \mathcal{N}(0, I_d)$ and
$\beta_s \in (0, 1)$, $x_t \sim \mathcal{N}(\sqrt{\bar{\alpha}_t}\,x_0,
(1 - \bar{\alpha}_t) I_d)$. -/
theorem hasLaw_ddpmChain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ s, ProbabilityTheory.HasLaw (ε s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hβ : ∀ s, 0 < β s ∧ β s < 1) (t : ℕ) :
    ProbabilityTheory.HasLaw (ddpmChain β x₀ ε t)
      (ProbabilityTheory.multivariateGaussian (Real.sqrt (ddpmAlphaBar β t) • x₀)
        ((1 - ddpmAlphaBar β t) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let c : ℕ → ℝ := fun s ↦
    Real.sqrt (∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j) * Real.sqrt (1 - ddpmAlpha β s)
  let w : ℕ → ℝ := fun s ↦
    (∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j) * (1 - ddpmAlpha β s)
  have hw_nonneg : ∀ s, 0 ≤ w s := fun s ↦ mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hβ j).2.le)
    (by rw [ddpmAlpha_apply, sub_sub_cancel]; exact (hβ s).1.le)
  have hc_sq : ∀ s, (c s) ^ 2 = w s := by
    intro s
    have h1 : 0 ≤ ∏ j ∈ Finset.Icc (s + 1) t, ddpmAlpha β j :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hβ j).2.le
    have h2 : 0 ≤ 1 - ddpmAlpha β s := by
      rw [ddpmAlpha_apply, sub_sub_cancel]
      exact (hβ s).1.le
    simp only [c, w, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  let X : Finset.Icc 1 t → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ c s.1 • ε s.1 ω
  let S : Finset.Icc 1 t → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ w s.1 • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hindep_X : ProbabilityTheory.iIndepFun X P :=
    (hindep.precomp Subtype.coe_injective).comp
      (fun (s : Finset.Icc 1 t) (z : EuclideanSpace ℝ (Fin d)) ↦ c s.1 • z)
      (fun s ↦ measurable_const_smul (c s.1))
  have hX : ∀ s, ProbabilityTheory.HasLaw (X s)
      (ProbabilityTheory.multivariateGaussian 0 (S s)) P := by
    intro s
    have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
      (0 : EuclideanSpace ℝ (Fin d)) (c s.1)
    rw [smul_zero, add_zero, ← hstd, hc_sq s.1] at hmap
    have hsmul_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ 0 + c s.1 • z) := by
      fun_prop
    have hcomp := ProbabilityTheory.HasLaw.comp ⟨hsmul_meas.aemeasurable, rfl⟩ (hε s.1)
    rw [hmap] at hcomp
    simp only [zero_add] at hcomp
    exact hcomp
  have hS : ∀ s, (S s).PosSemidef := fun s ↦ Matrix.PosSemidef.one.smul (hw_nonneg s.1)
  have hsum_law := hindep_X.hasLaw_sum_multivariateGaussian_zero hX hS
  have hS_sum : (∑ s : Finset.Icc 1 t, S s) =
      (1 - ddpmAlphaBar β t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [S, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_coe_sort (Finset.Icc 1 t) w]
    exact ddpm_variance_telescope β t
  rw [hS_sum] at hsum_law
  set m : EuclideanSpace ℝ (Fin d) := Real.sqrt (ddpmAlphaBar β t) • x₀
  set S_tot : Matrix (Fin d) (Fin d) ℝ :=
    (1 - ddpmAlphaBar β t) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_tot : S_tot.PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr (ddpmAlphaBar_le_one hβ t))
  have hshift := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) hS_tot m (1 : ℝ)
  rw [smul_zero, add_zero, one_pow, one_smul] at hshift
  have hshift_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ m + (1 : ℝ) • z) := by
    fun_prop
  have hfull := ProbabilityTheory.HasLaw.comp ⟨hshift_meas.aemeasurable, rfl⟩ hsum_law
  rw [hshift] at hfull
  have heq : ((fun z : EuclideanSpace ℝ (Fin d) ↦ m + (1 : ℝ) • z) ∘ ∑ s : Finset.Icc 1 t, X s) =
      ddpmChain β x₀ ε t := by
    funext ω
    simp only [Function.comp_apply, one_smul, Finset.sum_apply, X]
    rw [Finset.sum_coe_sort (Finset.Icc 1 t) (fun s ↦ c s • ε s ω)]
    exact (ddpmChain_unroll (fun s _ ↦ (hβ s).1.le) (fun s _ ↦ (hβ s).2.le) x₀ ε ω).symm
  rwa [heq] at hfull

/-- Equality in law between the DDPM forward chain $x_t$ and the single-noise representation
$\sqrt{\bar{\alpha}_t}\,x_0 + \sqrt{1 - \bar{\alpha}_t}\,\varepsilon_0$. -/
theorem hasLaw_ddpmChain_eq_single_noise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℕ → ℝ} (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ s, ProbabilityTheory.HasLaw (ε s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hβ : ∀ s, 0 < β s ∧ β s < 1) (t : ℕ) :
    Measure.map (ddpmChain β x₀ ε t) P =
      Measure.map (fun ω ↦ Real.sqrt (ddpmAlphaBar β t) • x₀ +
        Real.sqrt (1 - ddpmAlphaBar β t) • ε 0 ω) P :=
  (hasLaw_ddpmChain x₀ ε hindep hε hβ t).map_eq.trans
    (hasLaw_ddpmChain_single_noise x₀ (ε 0) (hε 0) hβ t).map_eq.symm

end DDPMChain

/-! ### 3. Empirical and Population Score-Matching Objectives -/

section ScoreMatching

/-- Empirical score-matching objective
$\mathcal{J}[v] = \frac{1}{N} \sum_{n=1}^N \sum_{k=0}^{L-1}
\|v(x_{k+1}^{(n)}, k) - \tilde{b}(x_k^{(n)}, x_{k+1}^{(n)})\|^2$. -/
def empiricalScoreLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (v : E → Fin L → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ k : Fin L,
    ‖v (traj n k.succ) k - discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ)‖ ^ 2

/-- Function-level defining identity for `empiricalScoreLoss`. -/
theorem empiricalScoreLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) :
    empiricalScoreLoss traj Δt = fun v ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ k : Fin L,
        ‖v (traj n k.succ) k -
          discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ)‖ ^ 2 := rfl

/-- Evaluation formula for `empiricalScoreLoss`. -/
@[simp, grind =]
theorem empiricalScoreLoss_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (v : E → Fin L → E) :
    empiricalScoreLoss traj Δt v =
      (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ k : Fin L,
        ‖v (traj n k.succ) k -
          discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ)‖ ^ 2 := rfl

/-- Nonnegativity of the empirical score-matching functional $\mathcal{J}[v] \ge 0$. -/
theorem empiricalScoreLoss_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (v : E → Fin L → E) :
    0 ≤ empiricalScoreLoss traj Δt v := by
  rw [empiricalScoreLoss_apply]
  positivity

/-- Empirical Bayes-optimal predictor $v^\ast(y, k)$ minimizing $\mathcal{J}[v]$, given at each
state $y$ and step $k$ by the empirical average of
$\tilde{b}(x_k^{(n)}, x_{k+1}^{(n)})$ over trajectories with $x_{k+1}^{(n)} = y$. -/
def empiricalOptimalScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (y : E) (k : Fin L) : E :=
  let S : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun n ↦ traj n k.succ = y)
      (fun n ↦ Classical.propDecidable (traj n k.succ = y)) Finset.univ
  (S.card : ℝ)⁻¹ •
    ∑ n ∈ S, discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ)

/-- Function-level defining identity for `empiricalOptimalScore`. -/
theorem empiricalOptimalScore_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) :
    empiricalOptimalScore traj Δt = fun y k ↦
      let S : Finset (Fin N) :=
        @Finset.filter (Fin N) (fun n ↦ traj n k.succ = y)
          (fun n ↦ Classical.propDecidable (traj n k.succ = y)) Finset.univ
      (S.card : ℝ)⁻¹ •
        ∑ n ∈ S, discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ) := rfl

/-- Evaluation formula for `empiricalOptimalScore` with any decidable equality instance on `E`. -/
@[simp, grind =]
theorem empiricalOptimalScore_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {N L : ℕ}
    (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (y : E) (k : Fin L) :
    empiricalOptimalScore traj Δt y k =
      ((Finset.univ.filter fun n : Fin N ↦ traj n k.succ = y).card : ℝ)⁻¹ •
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ traj n k.succ = y),
          discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ) := by
  dsimp only [empiricalOptimalScore]
  have hfilt :
      @Finset.filter (Fin N) (fun n ↦ traj n k.succ = y)
        (fun n ↦ Classical.propDecidable (traj n k.succ = y)) Finset.univ =
      Finset.univ.filter (fun n : Fin N ↦ traj n k.succ = y) := by
    ext n
    simp
  rw [hfilt]

/-- Exact Pythagorean decomposition of the empirical score-matching loss around the empirical
conditional mean `empiricalOptimalScore`. -/
theorem empiricalScoreLoss_pythagorean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ)
    (v : E → Fin L → E) :
    empiricalScoreLoss traj Δt v =
      empiricalScoreLoss traj Δt (empiricalOptimalScore traj Δt) +
        (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ k : Fin L,
          ‖v (traj n k.succ) k - empiricalOptimalScore traj Δt (traj n k.succ) k‖ ^ 2 := by
  classical
  rw [empiricalScoreLoss_apply, empiricalScoreLoss_apply, ← mul_add]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let y : Fin N → E := fun n ↦ traj n k.succ
  let b : Fin N → E := fun n ↦ discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ)
  let vStar : E → E := fun z ↦ empiricalOptimalScore traj Δt z k
  change ∑ n : Fin N, ‖v (y n) k - b n‖ ^ 2 =
    ∑ n : Fin N, (‖vStar (y n) - b n‖ ^ 2 + ‖v (y n) k - vStar (y n)‖ ^ 2)
  have hpoint : ∀ n : Fin N,
      ‖v (y n) k - b n‖ ^ 2 =
        (‖vStar (y n) - b n‖ ^ 2 + ‖v (y n) k - vStar (y n)‖ ^ 2) +
          2 * ⟪v (y n) k - vStar (y n), vStar (y n) - b n⟫_ℝ := by
    intro n
    have hsplit : v (y n) k - b n = (v (y n) k - vStar (y n)) + (vStar (y n) - b n) := by
      abel
    rw [hsplit, norm_add_sq_real]
    ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  suffices hcross : ∑ n : Fin N, ⟪v (y n) k - vStar (y n), vStar (y n) - b n⟫_ℝ = 0 by
    rw [← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hfib :
      ∑ z ∈ Finset.univ.image y,
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ y n = z),
          ⟪v (y n) k - vStar (y n), vStar (y n) - b n⟫_ℝ =
      ∑ n : Fin N, ⟪v (y n) k - vStar (y n), vStar (y n) - b n⟫_ℝ :=
    Finset.sum_fiberwise_of_maps_to
      (fun n _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ n)) _
  rw [← hfib]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  let F : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ y n = z)
  have hconst : ∑ n ∈ F, ⟪v (y n) k - vStar (y n), vStar (y n) - b n⟫_ℝ =
      ∑ n ∈ F, ⟪v z k - vStar z, vStar z - b n⟫_ℝ := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hyn : y n = z := (Finset.mem_filter.mp hn).2
    rw [hyn]
  rw [hconst, ← inner_sum]
  have hfiber_sum : ∑ n ∈ F, (vStar z - b n) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    have hvStar : vStar z = (F.card : ℝ)⁻¹ • ∑ n ∈ F, b n :=
      empiricalOptimalScore_apply traj Δt z k
    rw [hvStar, smul_smul]
    by_cases hcard : F.card = 0
    · simp [Finset.card_eq_zero.mp hcard]
    · have hcard_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      rw [mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
  rw [hfiber_sum, inner_zero_right]

/-- Global optimality of `empiricalOptimalScore`: $\mathcal{J}[v^\ast] \le \mathcal{J}[v]$ for
every velocity predictor $v$. -/
theorem empiricalScoreLoss_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ) (v : E → Fin L → E) :
    empiricalScoreLoss traj Δt (empiricalOptimalScore traj Δt) ≤
      empiricalScoreLoss traj Δt v := by
  rw [empiricalScoreLoss_pythagorean traj Δt v]
  have hrem : 0 ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ k : Fin L,
      ‖v (traj n k.succ) k - empiricalOptimalScore traj Δt (traj n k.succ) k‖ ^ 2 := by
    positivity
  linarith

/-- When sample trajectories do not collide at step `k + 1` (i.e., $n \mapsto x_{k+1}^{(n)}$ is
injective for each $k$), the empirical Bayes-optimal score achieves zero empirical loss and
reconstructs every backward step $x_k^{(n)}$ exactly when $\Delta t \neq 0$. -/
theorem empiricalScoreLoss_eq_zero_of_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N L : ℕ} (traj : Fin N → Fin (L + 1) → E) (Δt : ℝ)
    (hinj : ∀ k : Fin L, Function.Injective (fun n : Fin N ↦ traj n k.succ)) :
    empiricalScoreLoss traj Δt (empiricalOptimalScore traj Δt) = 0 ∧
      (Δt ≠ 0 → ∀ (n : Fin N) (k : Fin L),
        backwardEulerStep Δt
          (fun y (j : ℕ) ↦ if h : j < L then empiricalOptimalScore traj Δt y ⟨j, h⟩ else 0)
          (traj n k.succ) k = traj n k.castSucc) := by
  classical
  have hopt : ∀ (n : Fin N) (k : Fin L),
      empiricalOptimalScore traj Δt (traj n k.succ) k =
        discreteBackwardVelocity Δt (traj n k.castSucc) (traj n k.succ) := by
    intro n k
    rw [empiricalOptimalScore_apply]
    have hfilt : Finset.univ.filter (fun m : Fin N ↦ traj m k.succ = traj n k.succ) = {n} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (hinj k).eq_iff
    rw [hfilt, Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · rw [empiricalScoreLoss_apply]
    simp_rw [hopt]
    simp
  · intro hΔt n k
    rw [backwardEulerStep_apply]
    split_ifs with h
    · rw [Fin.eta, hopt n k]
      exact backwardStep_eq_prev hΔt (traj n k.castSucc) (traj n k.succ) k
    · exact absurd k.isLt h

/-- Population $L^2$ orthogonality of conditional expectation `P[Y | m]`: for $Y \in L^2(P)$ and
any $m$-measurable $Z \in L^2(P)$,
$\int \|Z - Y\|^2\,dP = \int \|P[Y \mid m] - Y\|^2\,dP + \int \|Z - P[Y \mid m]\|^2\,dP$. -/
theorem populationScoreLoss_orthogonal {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] {Y Z : Ω → E}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P + ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P := by
  have hfact : Fact (m ≤ mΩ) := ⟨hm⟩
  let y : Lp E 2 P := hY.toLp Y
  let z : Lp E 2 P := hZ.toLp Z
  let cSub : lpMeas E ℝ m 2 P := condExpL2 E ℝ hm y
  let c : Lp E 2 P := cSub
  have hz_mem : z ∈ lpMeas E ℝ m 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hZm.congr hZ.coeFn_toLp.symm)
  have hc_mem : c ∈ lpMeas E ℝ m 2 P := cSub.2
  have hsub_mem : z - c ∈ lpMeas E ℝ m 2 P := (lpMeas E ℝ m 2 P).sub_mem hz_mem hc_mem
  have hproj_eq : c = (lpMeas E ℝ m 2 P).starProjection y := rfl
  have horth : ⟪z - c, c - y⟫_ℝ = 0 := by
    have hinner := Submodule.starProjection_inner_eq_zero y (z - c) hsub_mem
    rw [← hproj_eq] at hinner
    rw [real_inner_comm, ← neg_sub y c, inner_neg_left, hinner, neg_zero]
  have hnorm_lp : ‖z - y‖ ^ 2 = ‖c - y‖ ^ 2 + ‖z - c‖ ^ 2 := by
    have hsplit : z - y = (z - c) + (c - y) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, add_comm]
  have hc_ae : (c : Ω → E) =ᵐ[P] P[Y | m] := by
    have hf : Integrable Y P := hY.integrable one_le_two
    have hc_int : Integrable (c : Ω → E) P := (Lp.memLp c).integrable one_le_two
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
      (fun s _ _ ↦ hc_int.integrableOn) ?_
      (mem_lpMeas_iff_aestronglyMeasurable.mp hc_mem)
    intro s hs hPs
    refine ext_inner_left ℝ fun x ↦ ?_
    have hind_mem : indicatorConstLp 2 (hm s hs) hPs.ne x ∈ lpMeas E ℝ m 2 P :=
      mem_lpMeas_indicatorConstLp hm hs hPs.ne
    have hind_inner : ⟪indicatorConstLp 2 (hm s hs) hPs.ne x, c⟫_ℝ =
        ⟪indicatorConstLp 2 (hm s hs) hPs.ne x, y⟫_ℝ := by
      have hinner := Submodule.starProjection_inner_eq_zero y
        (indicatorConstLp 2 (hm s hs) hPs.ne x) hind_mem
      rw [← hproj_eq, real_inner_comm, inner_sub_right, sub_eq_zero] at hinner
      exact hinner.symm
    have hL : ⟪x, ∫ ω in s, c ω ∂P⟫_ℝ =
        ⟪indicatorConstLp 2 (hm s hs) hPs.ne x, c⟫_ℝ := by
      have hcomm :=
        (InnerProductSpace.toDual ℝ E x).integral_comp_comm (hc_int.integrableOn (s := s))
      change ∫ ω in s, ⟪x, c ω⟫_ℝ ∂P = ⟪x, ∫ ω in s, c ω ∂P⟫_ℝ at hcomm
      rw [← hcomm]
      exact (L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ c (hm s hs) x hPs.ne).symm
    have hR : ⟪x, ∫ ω in s, Y ω ∂P⟫_ℝ =
        ⟪indicatorConstLp 2 (hm s hs) hPs.ne x, y⟫_ℝ := by
      have hcomm :=
        (InnerProductSpace.toDual ℝ E x).integral_comp_comm (hf.integrableOn (s := s))
      change ∫ ω in s, ⟪x, Y ω⟫_ℝ ∂P = ⟪x, ∫ ω in s, Y ω ∂P⟫_ℝ at hcomm
      rw [← hcomm, L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ y (hm s hs) x hPs.ne]
      refine setIntegral_congr_ae (hm s hs) ?_
      exact hY.coeFn_toLp.mono fun ω hω _ ↦ by rw [hω]
    rw [hL, hR, hind_inner]
  have hnorm_eq : ∀ (u : Lp E 2 P) (f : Ω → E), (u : Ω → E) =ᵐ[P] f →
      ‖u‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    intro u f huf
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (huf.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω, real_inner_self_eq_norm_sq]
  have hzy : ‖z - y‖ ^ 2 = ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P :=
    hnorm_eq (z - y) (fun ω ↦ Z ω - Y ω)
      ((Lp.coeFn_sub z y).trans (hZ.coeFn_toLp.sub hY.coeFn_toLp))
  have hcy : ‖c - y‖ ^ 2 = ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P :=
    hnorm_eq (c - y) (fun ω ↦ P[Y | m] ω - Y ω)
      ((Lp.coeFn_sub c y).trans (hc_ae.sub hY.coeFn_toLp))
  have hzc : ‖z - c‖ ^ 2 = ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P :=
    hnorm_eq (z - c) (fun ω ↦ Z ω - P[Y | m] ω)
      ((Lp.coeFn_sub z c).trans (hZ.coeFn_toLp.sub hc_ae))
  rw [← hzy, ← hcy, ← hzc, hnorm_lp]

/-- Population optimality of conditional expectation `P[Y | m]` under squared $L^2(P)$ loss:
$\int \|P[Y \mid m] - Y\|^2\,dP \le \int \|Z - Y\|^2\,dP$ for all $m$-measurable
$Z \in L^2(P)$. -/
theorem populationScoreLoss_minimizer {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] {Y Z : Ω → E}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P ≤ ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P := by
  rw [populationScoreLoss_orthogonal hm hY hZ hZm]
  have hnonneg : 0 ≤ ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Population optimality of conditional expectation given the next state `XNext` over all
measurable predictors `v : E → E` of the discrete backward velocity
$\tilde{b}(X_{\mathrm{prev}}, X_{\mathrm{next}})$. -/
theorem populationScoreLoss_minimizer_comap {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (Δt : ℝ) {XPrev XNext : Ω → E} (hXNext : Measurable XNext)
    (hY : MemLp (fun ω ↦ discreteBackwardVelocity Δt (XPrev ω) (XNext ω)) 2 P)
    {v : E → E} (hv : Measurable v)
    (hZ : MemLp (fun ω ↦ v (XNext ω)) 2 P) :
    ∫ ω,
        ‖P[fun ω' ↦ discreteBackwardVelocity Δt (XPrev ω') (XNext ω') |
          MeasurableSpace.comap XNext inferInstance] ω -
          discreteBackwardVelocity Δt (XPrev ω) (XNext ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖v (XNext ω) - discreteBackwardVelocity Δt (XPrev ω) (XNext ω)‖ ^ 2 ∂P := by
  have hm : MeasurableSpace.comap XNext inferInstance ≤ mΩ := hXNext.comap_le
  have hXNext_comap : @Measurable Ω E (MeasurableSpace.comap XNext inferInstance) inferInstance
      XNext := Measurable.of_comap_le le_rfl
  have hZm : AEStronglyMeasurable[MeasurableSpace.comap XNext inferInstance]
      (fun ω ↦ v (XNext ω)) P :=
    (hv.comp hXNext_comap).stronglyMeasurable.aestronglyMeasurable
  exact populationScoreLoss_minimizer hm hY hZ hZm

end ScoreMatching

/-! ### 4. Time Grid, Hyperbolic Characteristic Flows, and Relative MAE -/

section HyperbolicFlowsAndMetrics

/-- Uniform time step $\Delta t = T / (L - 1)$ subdividing $[0, T]$ into $L$ grid points. -/
def timeGridStep (T : ℝ) (L : ℕ) : ℝ :=
  T / ((L : ℝ) - 1)

/-- Function-level defining identity for `timeGridStep`. -/
theorem timeGridStep_def (T : ℝ) :
    timeGridStep T = fun L : ℕ ↦ T / ((L : ℝ) - 1) := rfl

/-- Evaluation formula for `timeGridStep`. -/
@[simp, grind =]
theorem timeGridStep_apply (T : ℝ) (L : ℕ) :
    timeGridStep T L = T / ((L : ℝ) - 1) := rfl

/-- Discrete time grid node $t_k = k\,\Delta t$ associated with horizon `T` and `L` grid points. -/
def timeGridPoint (T : ℝ) (L k : ℕ) : ℝ :=
  (k : ℝ) * timeGridStep T L

/-- Function-level defining identity for `timeGridPoint`. -/
theorem timeGridPoint_def (T : ℝ) (L : ℕ) :
    timeGridPoint T L = fun k : ℕ ↦ (k : ℝ) * timeGridStep T L := rfl

/-- Evaluation formula for `timeGridPoint`. -/
@[simp, grind =]
theorem timeGridPoint_apply (T : ℝ) (L k : ℕ) :
    timeGridPoint T L k = (k : ℝ) * timeGridStep T L := rfl

/-- Initial time grid node $t_0 = 0$. -/
theorem timeGridPoint_zero (T : ℝ) (L : ℕ) :
    timeGridPoint T L 0 = 0 := by
  simp [timeGridPoint_apply]

/-- Terminal time grid node $t_{L-1} = T$ whenever $L \ge 2$. -/
theorem timeGridPoint_last (T : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    timeGridPoint T L (L - 1) = T := by
  rw [timeGridPoint_apply, timeGridStep_apply, Nat.cast_sub (by omega), Nat.cast_one]
  have hden : (L : ℝ) - 1 ≠ 0 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
    linarith
  exact mul_div_cancel₀ T hden

/-- Initial particle position $(R_0, Z_0) = (e^{2aT} s, s)$ parameterized by scale $s$. -/
def burgersInitial (a T s : ℝ) : ℝ × ℝ :=
  (Real.exp (2 * a * T) * s, s)

/-- Evaluation formula for `burgersInitial`. -/
@[simp, grind =]
theorem burgersInitial_apply (a T s : ℝ) :
    burgersInitial a T s = (Real.exp (2 * a * T) * s, s) := rfl

/-- Radial characteristic trajectory $R(t) = e^{a(2T - t)} s$ for the Burgers strain field
$U_r = -a r$. -/
def burgersCharR (a T s t : ℝ) : ℝ :=
  Real.exp (a * (2 * T - t)) * s

/-- Function-level defining identity for `burgersCharR`. -/
theorem burgersCharR_def (a T s : ℝ) :
    burgersCharR a T s = fun t ↦ Real.exp (a * (2 * T - t)) * s := rfl

/-- Evaluation formula for `burgersCharR`. -/
@[simp, grind =]
theorem burgersCharR_apply (a T s t : ℝ) :
    burgersCharR a T s t = Real.exp (a * (2 * T - t)) * s := rfl

/-- Axial characteristic trajectory $Z(t) = e^{2at} s$ for the Burgers strain field
$U_z = 2a z$. -/
def burgersCharZ (a s t : ℝ) : ℝ :=
  Real.exp (2 * a * t) * s

/-- Function-level defining identity for `burgersCharZ`. -/
theorem burgersCharZ_def (a s : ℝ) :
    burgersCharZ a s = fun t ↦ Real.exp (2 * a * t) * s := rfl

/-- Evaluation formula for `burgersCharZ`. -/
@[simp, grind =]
theorem burgersCharZ_apply (a s t : ℝ) :
    burgersCharZ a s t = Real.exp (2 * a * t) * s := rfl

/-- Radial characteristic ODE $\frac{dR}{dt} = -a R(t)$ for `burgersCharR`. -/
theorem hasDerivAt_burgersCharR (a T s t : ℝ) :
    HasDerivAt (burgersCharR a T s) (-a * burgersCharR a T s t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * (2 * T - τ)) (-a) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ 2 * T - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (2 * T)
    simpa using hsub.const_mul a
  have hmul : HasDerivAt (fun τ : ℝ ↦ Real.exp (a * (2 * T - τ)) * s)
      ((Real.exp (a * (2 * T - t)) * (-a)) * s) t :=
    (hlin.exp).mul_const s
  exact hmul.congr_deriv (by rw [burgersCharR_apply]; ring)

/-- Axial characteristic ODE $\frac{dZ}{dt} = 2a Z(t)$ for `burgersCharZ`. -/
theorem hasDerivAt_burgersCharZ (a s t : ℝ) :
    HasDerivAt (burgersCharZ a s) (2 * a * burgersCharZ a s t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * a * τ) (2 * a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a)
  have hmul : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * a * τ) * s)
      ((Real.exp (2 * a * t) * (2 * a)) * s) t :=
    (hlin.exp).mul_const s
  exact hmul.congr_deriv (by rw [burgersCharZ_apply]; ring)

/-- Initial condition `(R(0), Z(0)) = burgersInitial a T s` for the Burgers characteristic
trajectories. -/
theorem burgersChar_zero (a T s : ℝ) :
    (burgersCharR a T s 0, burgersCharZ a s 0) = burgersInitial a T s := by
  rw [burgersCharR_apply, burgersCharZ_apply, burgersInitial_apply]
  have h1 : a * (2 * T - 0) = 2 * a * T := by ring
  have h2 : 2 * a * (0 : ℝ) = 0 := by ring
  rw [h1, h2, Real.exp_zero, one_mul]

/-- Scale-matching property: the terminal axial scale $Z(T) = e^{2aT} s$ equals the initial radial
scale $R(0)$. -/
theorem burgersCharZ_terminal_eq_initialR (a T s : ℝ) :
    burgersCharZ a s T = burgersCharR a T s 0 := by
  rw [burgersCharZ_apply, burgersCharR_apply]
  have h1 : a * (2 * T - 0) = 2 * a * T := by ring
  rw [h1]

/-- First characteristic component $R(t) = e^{2a(T - t)} s$ for the two-dimensional hyperbolic
strain field $(-2a r, 2a z)$. -/
def hyperbolic2DCharR (a T s t : ℝ) : ℝ :=
  Real.exp (2 * a * (T - t)) * s

/-- Function-level defining identity for `hyperbolic2DCharR`. -/
theorem hyperbolic2DCharR_def (a T s : ℝ) :
    hyperbolic2DCharR a T s = fun t ↦ Real.exp (2 * a * (T - t)) * s := rfl

/-- Evaluation formula for `hyperbolic2DCharR`. -/
@[simp, grind =]
theorem hyperbolic2DCharR_apply (a T s t : ℝ) :
    hyperbolic2DCharR a T s t = Real.exp (2 * a * (T - t)) * s := rfl

/-- Second characteristic component $Z(t) = e^{2at} s$ for the two-dimensional hyperbolic strain
field $(-2a r, 2a z)$. -/
def hyperbolic2DCharZ (a s t : ℝ) : ℝ :=
  Real.exp (2 * a * t) * s

/-- Function-level defining identity for `hyperbolic2DCharZ`. -/
theorem hyperbolic2DCharZ_def (a s : ℝ) :
    hyperbolic2DCharZ a s = fun t ↦ Real.exp (2 * a * t) * s := rfl

/-- Evaluation formula for `hyperbolic2DCharZ`. -/
@[simp, grind =]
theorem hyperbolic2DCharZ_apply (a s t : ℝ) :
    hyperbolic2DCharZ a s t = Real.exp (2 * a * t) * s := rfl

/-- Characteristic ODE $\frac{dR}{dt} = -2a R(t)$ for `hyperbolic2DCharR`. -/
theorem hasDerivAt_hyperbolic2DCharR (a T s t : ℝ) :
    HasDerivAt (hyperbolic2DCharR a T s) (-2 * a * hyperbolic2DCharR a T s t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * a * (T - τ)) (-2 * a) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    simpa using hsub.const_mul (2 * a)
  have hmul : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * a * (T - τ)) * s)
      ((Real.exp (2 * a * (T - t)) * (-2 * a)) * s) t :=
    (hlin.exp).mul_const s
  exact hmul.congr_deriv (by rw [hyperbolic2DCharR_apply]; ring)

/-- Characteristic ODE $\frac{dZ}{dt} = 2a Z(t)$ for `hyperbolic2DCharZ`. -/
theorem hasDerivAt_hyperbolic2DCharZ (a s t : ℝ) :
    HasDerivAt (hyperbolic2DCharZ a s) (2 * a * hyperbolic2DCharZ a s t) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * a * τ) (2 * a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a)
  have hmul : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * a * τ) * s)
      ((Real.exp (2 * a * t) * (2 * a)) * s) t :=
    (hlin.exp).mul_const s
  exact hmul.congr_deriv (by rw [hyperbolic2DCharZ_apply]; ring)

/-- Divergence-free condition $\partial_r(-2ar) + \partial_z(2az) = 0$ for the two-dimensional
hyperbolic strain field. -/
theorem hyperbolic2D_divFree (a r z : ℝ) :
    deriv (fun r' ↦ -2 * a * r') r + deriv (fun z' ↦ 2 * a * z') z = 0 := by
  have hr : HasDerivAt (fun r' : ℝ ↦ -2 * a * r') (-2 * a) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 * a)
  have hz : HasDerivAt (fun z' : ℝ ↦ 2 * a * z') (2 * a) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * a)
  rw [hr.deriv, hz.deriv]
  ring

/-- Terminal coordinate swap $(R(T), Z(T)) = (s, e^{2aT} s)$ for the two-dimensional hyperbolic
flow initialized at $(e^{2aT} s, s)$. -/
theorem hyperbolic2D_terminal_swap (a T s : ℝ) :
    (hyperbolic2DCharR a T s T, hyperbolic2DCharZ a s T) = (s, Real.exp (2 * a * T) * s) := by
  simp [hyperbolic2DCharR_apply, hyperbolic2DCharZ_apply]

/-- Counterexample to the unshifted two-dimensional discrete update
$R_{k+1} = -2a R_k\,\Delta t + \sigma\sqrt{\Delta t}\,\varepsilon^{(r)}$: without the additive
$R_k$ term, for deterministic noise $\varepsilon^{(r)} = 0$ and initial value $R_0 = e^{2aT} s$,
the update converges to $0 \neq e^{2aT} s$ as $\Delta t \to 0^+$. -/
theorem exists_counterexample_sec34_2DStep :
    ∃ a T s : ℝ, 0 < a ∧ 0 < T ∧ 0 < s ∧
      (∀ σ : ℝ,
        Filter.Tendsto
          (fun Δt ↦ -2 * a * (Real.exp (2 * a * T) * s) * Δt + σ * Real.sqrt Δt * 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (0 : ℝ) ≠ Real.exp (2 * a * T) * s := by
  refine ⟨1, 2, 1, zero_lt_one, zero_lt_two, zero_lt_one, ?_, ?_⟩
  · intro σ
    set c : ℝ := -2 * (1 : ℝ) * (Real.exp (2 * 1 * 2) * 1)
    have hlim0 : Filter.Tendsto (fun Δt : ℝ ↦ c * Δt) (nhds 0) (nhds 0) := by
      simpa using (continuous_const_mul c).tendsto 0
    have hlim : Filter.Tendsto (fun Δt : ℝ ↦ c * Δt)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      hlim0.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero, c] using hlim
  · positivity

/-- Repaired two-dimensional hyperbolic discrete update (Section 3.4), including the base
coordinates `(r, z)`:
$(R_{k+1}, Z_{k+1}) = (R_k - 2a R_k\,\Delta t + \sigma\sqrt{\Delta t}\,\varepsilon^{(r)},
Z_k + 2a Z_k\,\Delta t + \sigma\sqrt{\Delta t}\,\varepsilon^{(z)})$. -/
def hyperbolic2DDiscreteStep (a σ dt r z εr εz : ℝ) : ℝ × ℝ :=
  (r - 2 * a * r * dt + σ * Real.sqrt dt * εr, z + 2 * a * z * dt + σ * Real.sqrt dt * εz)

/-- Function-level defining identity for `hyperbolic2DDiscreteStep`. -/
theorem hyperbolic2DDiscreteStep_def (a σ dt r z εr εz : ℝ) :
    hyperbolic2DDiscreteStep a σ dt r z εr εz =
      (r - 2 * a * r * dt + σ * Real.sqrt dt * εr,
        z + 2 * a * z * dt + σ * Real.sqrt dt * εz) := rfl

/-- Evaluation formula for `hyperbolic2DDiscreteStep`. -/
@[simp, grind =]
theorem hyperbolic2DDiscreteStep_apply (a σ dt r z εr εz : ℝ) :
    hyperbolic2DDiscreteStep a σ dt r z εr εz =
      (r - 2 * a * r * dt + σ * Real.sqrt dt * εr,
        z + 2 * a * z * dt + σ * Real.sqrt dt * εz) := rfl

/-- Deterministic difference quotient of `hyperbolic2DDiscreteStep` for `dt ≠ 0` and its `dt → 0⁺`
limit `(-2 * a * r, 2 * a * z)`. -/
theorem tendsto_hyperbolic2DDiscreteStep_deriv (a σ r z : ℝ) :
    (∀ dt : ℝ, dt ≠ 0 →
      dt⁻¹ • (hyperbolic2DDiscreteStep a σ dt r z 0 0 - (r, z)) = (-2 * a * r, 2 * a * z)) ∧
    Filter.Tendsto
      (fun dt : ℝ ↦ dt⁻¹ • (hyperbolic2DDiscreteStep a σ dt r z 0 0 - (r, z)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-2 * a * r, 2 * a * z)) := by
  have hquot : ∀ dt : ℝ, dt ≠ 0 →
      dt⁻¹ • (hyperbolic2DDiscreteStep a σ dt r z 0 0 - (r, z)) = (-2 * a * r, 2 * a * z) := by
    intro dt hdt
    ext <;> simp only [hyperbolic2DDiscreteStep_apply, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    · field_simp [hdt]
      ring
    · field_simp [hdt]
      ring
  refine ⟨hquot, Filter.Tendsto.congr' ?_ tendsto_const_nhds⟩
  filter_upwards [self_mem_nhdsWithin] with dt hdt
  exact (hquot dt (ne_of_gt hdt)).symm

/-- Discrete path total variation $\sum_{k=0}^{L-1} |x_{k+1} - x_k|$ of a length-`L + 1` real
trajectory `x`. -/
def pathTotalVariation {L : ℕ} (x : Fin (L + 1) → ℝ) : ℝ :=
  ∑ k : Fin L, |x k.succ - x k.castSucc|

/-- Function-level defining identity for `pathTotalVariation`. -/
theorem pathTotalVariation_def {L : ℕ} :
    pathTotalVariation (L := L) = fun x ↦ ∑ k : Fin L, |x k.succ - x k.castSucc| := rfl

/-- Evaluation formula for `pathTotalVariation`. -/
@[simp, grind =]
theorem pathTotalVariation_apply {L : ℕ} (x : Fin (L + 1) → ℝ) :
    pathTotalVariation x = ∑ k : Fin L, |x k.succ - x k.castSucc| := rfl

/-- Nonnegativity of `pathTotalVariation`. -/
theorem pathTotalVariation_nonneg {L : ℕ} (x : Fin (L + 1) → ℝ) :
    0 ≤ pathTotalVariation x := by
  rw [pathTotalVariation_apply]
  positivity

private theorem abs_sub_terminal_le_pathTotalVariation {L : ℕ} (x : Fin (L + 1) → ℝ) :
    |x 0 - x ⟨L, Nat.lt_succ_self L⟩| ≤ pathTotalVariation x := by
  induction L with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    rw [h0, sub_self, abs_zero]
    exact pathTotalVariation_nonneg x
  | succ L ih =>
    let x' : Fin (L + 1) → ℝ := fun j ↦ x j.castSucc
    have hx0 : x' 0 = x 0 := rfl
    have hxL : x' ⟨L, Nat.lt_succ_self L⟩ = x ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ := rfl
    have htri : |x 0 - x ⟨L + 1, Nat.lt_succ_self (L + 1)⟩| ≤
        |x' 0 - x' ⟨L, Nat.lt_succ_self L⟩| +
          |x ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ -
            x ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩| := by
      rw [hx0, hxL, abs_sub_comm (x ⟨L + 1, Nat.lt_succ_self (L + 1)⟩)]
      exact abs_sub_le (x 0) (x ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩)
        (x ⟨L + 1, Nat.lt_succ_self (L + 1)⟩)
    have hsum : pathTotalVariation x =
        pathTotalVariation x' +
          |x ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ -
            x ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩| := by
      rw [pathTotalVariation_apply, Fin.sum_univ_castSucc, pathTotalVariation_apply]
      rfl
    rw [hsum]
    linarith [ih x']

/-- Normalized relative mean absolute error (MAE) of initial-position predictions `xHat0` across
`N` sample trajectories:
$\frac{1}{N} \sum_{i=1}^N \frac{|x_0^{(i)} - \hat{x}_0^{(i)}|}
{\sum_{k=0}^{L-1} |x_{k+1}^{(i)} - x_k^{(i)}|}$. -/
def relativeMAE {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) (xHat0 : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, |x i 0 - xHat0 i| / pathTotalVariation (x i)

/-- Function-level defining identity for `relativeMAE`. -/
theorem relativeMAE_def {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) :
    relativeMAE x = fun xHat0 ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, |x i 0 - xHat0 i| / pathTotalVariation (x i) := rfl

/-- Evaluation formula for `relativeMAE`. -/
@[simp, grind =]
theorem relativeMAE_apply {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) (xHat0 : Fin N → ℝ) :
    relativeMAE x xHat0 =
      (N : ℝ)⁻¹ * ∑ i : Fin N, |x i 0 - xHat0 i| / pathTotalVariation (x i) := rfl

/-- Nonnegativity of `relativeMAE`. -/
theorem relativeMAE_nonneg {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) (xHat0 : Fin N → ℝ) :
    0 ≤ relativeMAE x xHat0 := by
  rw [relativeMAE_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact div_nonneg (abs_nonneg _) (pathTotalVariation_nonneg (x i))

/-- Exact initial-value recovery (`xHat0 i = x i 0` for all `i`) yields `relativeMAE = 0`. -/
theorem relativeMAE_eq_zero_of_eq {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) (xHat0 : Fin N → ℝ)
    (heq : ∀ i, xHat0 i = x i 0) :
    relativeMAE x xHat0 = 0 := by
  rw [relativeMAE_apply]
  simp [heq]

/-- Predicting the terminal value $x_L^{(i)}$ in place of the initial value $x_0^{(i)}$ yields a
normalized relative MAE at most `1` whenever $N > 0$ and every trajectory has strictly positive
total variation. -/
theorem relativeMAE_terminal_le_one {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ)
    (hN : 0 < N) (hTV : ∀ i, 0 < pathTotalVariation (x i)) :
    relativeMAE x (fun i ↦ x i ⟨L, Nat.lt_succ_self L⟩) ≤ 1 := by
  rw [relativeMAE_apply]
  have hterm : ∀ i : Fin N,
      |x i 0 - x i ⟨L, Nat.lt_succ_self L⟩| / pathTotalVariation (x i) ≤ 1 :=
    fun i ↦ (div_le_one (hTV i)).mpr (abs_sub_terminal_le_pathTotalVariation (x i))
  have hsum : ∑ i : Fin N, |x i 0 - x i ⟨L, Nat.lt_succ_self L⟩| / pathTotalVariation (x i) ≤
      (N : ℝ) := by
    calc ∑ i : Fin N, |x i 0 - x i ⟨L, Nat.lt_succ_self L⟩| / pathTotalVariation (x i)
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) := by simp
  calc (N : ℝ)⁻¹ * ∑ i : Fin N,
          |x i 0 - x i ⟨L, Nat.lt_succ_self L⟩| / pathTotalVariation (x i)
      ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Scale invariance of `relativeMAE` under nonzero uniform scaling `c ≠ 0` of both the sample
trajectories and the initial-value predictions. -/
theorem relativeMAE_smul_invariant {N L : ℕ} (x : Fin N → Fin (L + 1) → ℝ) (xHat0 : Fin N → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    relativeMAE (fun i k ↦ c * x i k) (fun i ↦ c * xHat0 i) = relativeMAE x xHat0 := by
  rw [relativeMAE_apply, relativeMAE_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : |c * x i 0 - c * xHat0 i| = |c| * |x i 0 - xHat0 i| := by
    rw [← mul_sub, abs_mul]
  have hden : pathTotalVariation (fun k ↦ c * x i k) = |c| * pathTotalVariation (x i) := by
    rw [pathTotalVariation_apply, pathTotalVariation_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, abs_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

end HyperbolicFlowsAndMetrics

/-! ### 5. Non-Vacuity Benchmark Witnesses -/

section NonVacuityWitness

/-- Concrete benchmark witness for the axisymmetric and planar hyperbolic parameter setting
(`a = 1`, `T = 2`, `L = 200`, `s = 1`) and exact single-step backward Euler inversion on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_benchmarkSettings_and_backwardStep
    (xPrev xNext : EuclideanSpace ℝ (Fin 2)) :
    timeGridPoint 2 200 0 = 0 ∧
      timeGridPoint 2 200 199 = 2 ∧
      burgersCharZ 1 1 2 = burgersCharR 1 2 1 0 ∧
      (hyperbolic2DCharR 1 2 1 2, hyperbolic2DCharZ 1 1 2) = (1, Real.exp 4) ∧
      backwardEulerStep (2 / 199)
        (fun y _ ↦ discreteBackwardVelocity (2 / 199) xPrev y) xNext 0 = xPrev := by
  refine ⟨timeGridPoint_zero 2 200, timeGridPoint_last 2 (by omega),
    burgersCharZ_terminal_eq_initialR 1 2 1,
    by rw [hyperbolic2D_terminal_swap]; norm_num,
    backwardStep_eq_prev (by norm_num) xPrev xNext 0⟩

/-- Concrete non-vacuity witness for the DDPM Gaussian marginal law (`d = 2`, `t = 2`, constant
schedule `β_s = 1 / 2`) and the empirical score-matching minimizer (`N = 2`, `L = 1`, `Δt = 1`). -/
theorem witness_ddpm_and_empiricalScoreLoss
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ s, ProbabilityTheory.HasLaw (ε s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) P) :
    ProbabilityTheory.HasLaw (ddpmChain (fun _ ↦ (1 / 2 : ℝ)) x₀ ε 2)
      (ProbabilityTheory.multivariateGaussian ((1 / 2 : ℝ) • x₀)
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
    let traj : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun n k ↦ WithLp.toLp 2 ![(n : ℝ), (k : ℝ)]
    empiricalScoreLoss traj 1 (empiricalOptimalScore traj 1) = 0 ∧
      empiricalScoreLoss traj 1 (empiricalOptimalScore traj 1) ≤ empiricalScoreLoss traj 1 0 := by
  have hβ : ∀ s : ℕ, 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hαbar : ddpmAlphaBar (fun _ ↦ (1 / 2 : ℝ)) 2 = 1 / 4 := by
    rw [ddpmAlphaBar_succ, ddpmAlphaBar_succ, ddpmAlphaBar_zero, ddpmAlpha_apply, ddpmAlpha_apply]
    norm_num
  have hsqrt : Real.sqrt (ddpmAlphaBar (fun _ ↦ (1 / 2 : ℝ)) 2) = 1 / 2 := by
    rw [hαbar]
    have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hlaw := hasLaw_ddpmChain x₀ ε hindep hε hβ 2
  rw [hsqrt, hαbar] at hlaw
  have hvar : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [hvar] at hlaw
  refine ⟨hlaw, ?_, ?_⟩
  · dsimp only
    have hinj : ∀ k : Fin 1,
        Function.Injective (fun n : Fin 2 ↦ (WithLp.toLp 2 ![(n : ℝ), (k.succ : ℝ)] :
          EuclideanSpace ℝ (Fin 2))) := by
      intro k n₁ n₂ heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp only [Matrix.cons_val_zero] at h0
      exact Fin.ext (Nat.cast_injective h0)
    exact (empiricalScoreLoss_eq_zero_of_injective _ 1 hinj).1
  · exact empiricalScoreLoss_minimizer _ 1 0

/-- Unconditional closed witness instantiating:
(a) the infinite-product Gaussian noise space and `hasLaw_ddpmChain` /
    `hasLaw_ddpmChain_eq_single_noise` at `d = 2`, `t = 2`, `β_s = 1 / 2`, `x₀ = (1, 2)`;
(b) `populationScoreLoss_orthogonal` and `populationScoreLoss_minimizer` on `(ℝ × ℝ, N(0,1)⊗N(0,1))`
    with strict sub-σ-algebra `σ(Prod.fst)`, showing
    `∫ ‖P₂[Y | m] - Y‖² dP₂ = 1 < 2 = ∫ ‖Z - Y‖² dP₂`;
(c) `relativeMAE`, `relativeMAE_nonneg`, `relativeMAE_eq_zero_of_eq`, `relativeMAE_terminal_le_one`,
    and `relativeMAE_smul_invariant` on a non-degenerate `2 × 3` trajectory matrix. -/
theorem witness_ddpm_population_and_relativeMAE_unconditional :
    (let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω :=
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
    let ε : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun s ω ↦ ω s
    let β : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun ε P ∧
      (∀ s, ProbabilityTheory.HasLaw (ε s)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) P) ∧
      ProbabilityTheory.HasLaw (ddpmChain β x₀ ε 2)
        (ProbabilityTheory.multivariateGaussian ((1 / 2 : ℝ) • x₀)
          ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      Measure.map (ddpmChain β x₀ ε 2) P =
        Measure.map (fun ω ↦ (1 / 2 : ℝ) • x₀ + Real.sqrt (3 / 4 : ℝ) • ε 0 ω) P) ∧
    (let Ω₂ := ℝ × ℝ
    let P₂ : Measure Ω₂ := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let m : MeasurableSpace Ω₂ := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance
    let Y : Ω₂ → ℝ := fun ω ↦ ω.1 + ω.2
    let Z : Ω₂ → ℝ := fun ω ↦ 2 * ω.1
    (∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P₂ =
        ∫ ω, ‖P₂[Y | m] ω - Y ω‖ ^ 2 ∂P₂ + ∫ ω, ‖Z ω - P₂[Y | m] ω‖ ^ 2 ∂P₂) ∧
      (∫ ω, ‖P₂[Y | m] ω - Y ω‖ ^ 2 ∂P₂ ≤ ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P₂) ∧
      (∫ ω, ‖P₂[Y | m] ω - Y ω‖ ^ 2 ∂P₂ = 1) ∧
      (∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P₂ = 2)) ∧
    (let x : Fin 2 → Fin 3 → ℝ := fun i k ↦ ((i : ℝ) + 1) * (k : ℝ)
    (∀ i, 0 < pathTotalVariation (x i)) ∧
      0 ≤ relativeMAE x (fun i ↦ x i 2) ∧
      relativeMAE x (fun i ↦ x i 0) = 0 ∧
      relativeMAE x (fun i ↦ x i 2) ≤ 1 ∧
      relativeMAE (fun i k ↦ (3 : ℝ) * x i k) (fun i ↦ (3 : ℝ) * x i 2) =
        relativeMAE x (fun i ↦ x i 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let Ω := ℕ → EuclideanSpace ℝ (Fin 2)
    let P : Measure Ω :=
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2)))
    let ε : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun s ω ↦ ω s
    let β : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    have hP : IsProbabilityMeasure P := inferInstance
    have hindep : ProbabilityTheory.iIndepFun ε P :=
      ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
    have hε : ∀ s, ProbabilityTheory.HasLaw (ε s)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) P :=
      fun s ↦ ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
    have hβ : ∀ s : ℕ, 0 < β s ∧ β s < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
    have hαbar : ddpmAlphaBar β 2 = 1 / 4 := by
      rw [ddpmAlphaBar_succ, ddpmAlphaBar_succ, ddpmAlphaBar_zero, ddpmAlpha_apply, ddpmAlpha_apply]
      norm_num
    have hsqrt : Real.sqrt (ddpmAlphaBar β 2) = 1 / 2 := by
      rw [hαbar]
      have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hvar : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    have hlaw := hasLaw_ddpmChain x₀ ε hindep hε hβ 2
    rw [hsqrt, hαbar, hvar] at hlaw
    have hsingle := hasLaw_ddpmChain_eq_single_noise x₀ ε hindep hε hβ 2
    rw [hsqrt, hαbar, hvar] at hsingle
    exact ⟨hP, hindep, hε, hlaw, hsingle⟩
  · dsimp only
    let Ω₂ := ℝ × ℝ
    let P₂ : Measure Ω₂ := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let m : MeasurableSpace Ω₂ := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance
    let Y : Ω₂ → ℝ := fun ω ↦ ω.1 + ω.2
    let Z : Ω₂ → ℝ := fun ω ↦ 2 * ω.1
    have hm : m ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
    have hfst : MemLp (Prod.fst : Ω₂ → ℝ) 2 P₂ :=
      (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst
    have hsnd : MemLp (Prod.snd : Ω₂ → ℝ) 2 P₂ :=
      (memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd
    have hY : MemLp Y 2 P₂ := hfst.add hsnd
    have hZ : MemLp Z 2 P₂ := hfst.const_mul 2
    have hfst_m : Measurable[m] (Prod.fst : Ω₂ → ℝ) := fun _ hs ↦ ⟨_, hs, rfl⟩
    have hZm : AEStronglyMeasurable[m] Z P₂ :=
      (hfst_m.const_mul 2).stronglyMeasurable.aestronglyMeasurable
    have horth := populationScoreLoss_orthogonal hm hY hZ hZm
    have hmin := populationScoreLoss_minimizer hm hY hZ hZm
    have hce_fst : P₂[Prod.fst | m] = Prod.fst :=
      condExp_of_stronglyMeasurable hm hfst_m.stronglyMeasurable (hfst.integrable one_le_two)
    have hce_snd : P₂[Prod.snd | m] =ᵐ[P₂] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hsnd.integrable one_le_two)
        (fun _ _ _ ↦ integrableOn_zero) ?_ aestronglyMeasurable_zero).symm
      intro s hs _
      rcases hs with ⟨A, hA, rfl⟩
      rw [integral_zero]
      have hpre : (Prod.fst : Ω₂ → ℝ) ⁻¹' A = A ×ˢ Set.univ := by
        ext ⟨a, b⟩
        simp
      rw [hpre, MeasureTheory.setIntegral_prod _ (hsnd.integrable one_le_two).integrableOn]
      simp [integral_id_gaussianReal]
    have hce : P₂[Y | m] =ᵐ[P₂] Prod.fst := by
      have hadd := condExp_add (hfst.integrable one_le_two) (hsnd.integrable one_le_two) m
      filter_upwards [hadd, hce_snd] with ω hω₁ hω₂
      change P₂[Prod.fst + Prod.snd | m] ω = ω.1
      rw [hω₁, Pi.add_apply, hce_fst, hω₂, Pi.zero_apply, add_zero]
    have hvar1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simpa using hv
    have hsq_fst : ∫ ω : Ω₂, ω.1 ^ 2 ∂P₂ = 1 := by
      rw [MeasureTheory.integral_prod _ hfst.integrable_sq]
      simp [hvar1]
    have hsq_snd : ∫ ω : Ω₂, ω.2 ^ 2 ∂P₂ = 1 := by
      rw [MeasureTheory.integral_prod _ hsnd.integrable_sq]
      simp [hvar1]
    have hint1 : ∫ ω, ‖P₂[Y | m] ω - Y ω‖ ^ 2 ∂P₂ = 1 := by
      have hae : (fun ω : Ω₂ ↦ ‖P₂[Y | m] ω - Y ω‖ ^ 2) =ᵐ[P₂] fun ω ↦ ω.2 ^ 2 := by
        filter_upwards [hce] with ω hω
        dsimp only [Y]
        rw [hω, Real.norm_eq_abs, sq_abs]
        ring
      rw [integral_congr_ae hae, hsq_snd]
    have hint2 : ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P₂ = 2 := by
      have heq : (fun ω : Ω₂ ↦ ‖Z ω - Y ω‖ ^ 2) =
          fun ω : Ω₂ ↦ ω.1 ^ 2 + ((-2 : ℝ) * (ω.1 * ω.2) + ω.2 ^ 2) := by
        funext ω
        dsimp only [Y, Z]
        rw [Real.norm_eq_abs, sq_abs]
        ring
      have hint_fst2 : Integrable (fun ω : Ω₂ ↦ ω.1 ^ 2) P₂ :=
        hfst.integrable_sq
      have hint_snd2 : Integrable (fun ω : Ω₂ ↦ ω.2 ^ 2) P₂ :=
        hsnd.integrable_sq
      have hint_cross : Integrable (fun ω : Ω₂ ↦ ω.1 * ω.2) P₂ :=
        hfst.integrable_mul hsnd
      have hint_rhs : Integrable (fun ω : Ω₂ ↦ (-2 : ℝ) * (ω.1 * ω.2) + ω.2 ^ 2) P₂ :=
        (hint_cross.const_mul (-2)).add hint_snd2
      have hcross_zero : ∫ ω : Ω₂, ω.1 * ω.2 ∂P₂ = 0 := by
        rw [MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
        simp only [integral_id_gaussianReal, mul_zero]
      rw [heq, integral_add hint_fst2 hint_rhs,
        integral_add (hint_cross.const_mul (-2)) hint_snd2, integral_const_mul,
        hsq_fst, hsq_snd, hcross_zero]
      ring
    exact ⟨horth, hmin, hint1, hint2⟩
  · dsimp only
    let x : Fin 2 → Fin 3 → ℝ := fun i k ↦ ((i : ℝ) + 1) * (k : ℝ)
    have hTV : ∀ i : Fin 2, 0 < pathTotalVariation (x i) := by
      intro i
      rw [pathTotalVariation_apply, Fin.sum_univ_two]
      dsimp only [x]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_add, Nat.cast_one]
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have h1 : ((i : ℝ) + 1) * (0 + 1) - ((i : ℝ) + 1) * 0 = (i : ℝ) + 1 := by ring
      have h2 : ((i : ℝ) + 1) * (1 + 1) - ((i : ℝ) + 1) * 1 = (i : ℝ) + 1 := by ring
      rw [h1, h2, abs_of_pos hi]
      linarith
    exact ⟨hTV,
      relativeMAE_nonneg x (fun i ↦ x i 2),
      relativeMAE_eq_zero_of_eq x (fun i ↦ x i 0) (fun _ ↦ rfl),
      relativeMAE_terminal_le_one x (by omega) hTV,
      relativeMAE_smul_invariant x (fun i ↦ x i 2) (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_2602_01071

end
