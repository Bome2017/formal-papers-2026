module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Blechschmidt, Oliver G. Ernst, Moritz
   Poguntke, Björn Sprungk, "Flow Matching for Fast Posterior Sampling in Bayesian Inverse
   Problems", arXiv:2610.02377, https://arxiv.org/abs/2610.02377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bayesian Flow Matching: Optimality, Continuity Equation, and Instantaneous Change of Variables

This module formalizes the theoretical foundations of neural ODE transport maps and Bayesian flow
matching from Blechschmidt, Ernst, Poguntke, and Sprungk (`arXiv:2610.02377`), verified under
standard Lean axioms.

## Main declarations

* `linearInterpolant`, `linearInterpolant_zero`, `linearInterpolant_one`,
  `hasDerivAt_linearInterpolant`, `continuous_linearInterpolant`, `map_linearInterpolant_zero`,
  `map_linearInterpolant_one`: affine interpolant $X_t = (1-t) X_0 + t X_1$, its pathwise
  derivative $X_1 - X_0$, and its conditional endpoint marginals.
* `flowMatchingLoss`, `flowMatchingLoss_eq_add_sq_norm_sub_condExp`,
  `flowMatchingLoss_condExp_le`, `flowMatchingLoss_eq_condExp_iff`,
  `bayesianFlowMatchingLoss_ge_condExp`, `bayesianFlowMatchingLoss_eq_condExp_iff`: Pythagorean
  decomposition, $L^2$-optimality, and a.e.-uniqueness of the conditional-expectation velocity
  field over real Hilbert spaces.
* `exists_velocity_isContinuityEquation_linearInterpolant`,
  `flow_pushforward_eq_posterior_of_isContinuityEquation`: existence of the conditional-expectation
  velocity field solving `TauCeti.IsContinuityEquation` and time-$1$ ODE flow pushforward equality
  $\eta.\mathrm{map}(\Phi_{0,1}) = \pi_{\mathrm{post}}$.
* `velocityDiv`, `hasDerivAt_flowJacobian_of_ode`, `det_flowJacobian_eq_exp_integral_div`,
  `det_flowJacobian_pos`, `pushforward_density_flow_eq`,
  `pushforward_density_flow_eq_of_continuous`, `pushforward_density_flow_along_trajectory`,
  `hasDerivWithinAt_log_pushforward_density_flow`, `log_pushforward_density_flow_one`: variational
  ODE from Schwarz symmetry, Liouville determinant formula, diffeomorphic pushforward density
  formula, instantaneous change-of-variables ODE, and repaired backward log-likelihood identity.
* `counterexample_backward_likelihood_plus_sign`: explicit 1D Gaussian ODE flow witness and
  counterexample refuting the `+` sign printed in Equation (11).

## Source correspondence

* `paper.tex` (`arXiv:2610.02377`):
  * Equations (9)–(11) (lines 558–591):
    `velocityDiv`, `hasDerivAt_flowJacobian_of_ode`, `det_flowJacobian_eq_exp_integral_div`,
    `pushforward_density_flow_eq`, `pushforward_density_flow_eq_of_continuous`,
    `hasDerivWithinAt_log_pushforward_density_flow`, `log_pushforward_density_flow_one`,
    `counterexample_backward_likelihood_plus_sign`.
  * Equation (12) (lines 608–617): `linearInterpolant`, `hasDerivAt_linearInterpolant`,
    `map_linearInterpolant_zero`, `map_linearInterpolant_one`.
  * Equations (13) and (15) (lines 619–640):
    `flowMatchingLoss_eq_add_sq_norm_sub_condExp`, `flowMatchingLoss_condExp_le`,
    `flowMatchingLoss_eq_condExp_iff`, `bayesianFlowMatchingLoss_ge_condExp`,
    `bayesianFlowMatchingLoss_eq_condExp_iff`.
  * Equation (14) (lines 626–630, 643–644):
    `exists_velocity_isContinuityEquation_linearInterpolant`,
    `flow_pushforward_eq_posterior_of_isContinuityEquation`.

## Formalization notes

See `README.md#formalization-notes` for the sign discrepancy in Equation (11)
(`paper.tex:586–591`), witnessed by `counterexample_backward_likelihood_plus_sign` and repaired in
`log_pushforward_density_flow_one`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2610_02377

/-! ### Section 1: Linear Interpolant and Conditional Endpoint Marginals -/

section LinearInterpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine linear interpolant `X_t = (1 - t) • x₀ + t • x₁` between endpoints `x₀` and `x₁`. -/
def linearInterpolant (t : ℝ) (x₀ x₁ : E) : E :=
  (1 - t) • x₀ + t • x₁

/-- Definitional expansion of `linearInterpolant`. -/
theorem linearInterpolant_def :
    linearInterpolant = fun (t : ℝ) (x₀ x₁ : E) ↦ (1 - t) • x₀ + t • x₁ := by rfl

/-- Evaluation formula for `linearInterpolant`. -/
@[simp]
theorem linearInterpolant_apply (t : ℝ) (x₀ x₁ : E) :
    linearInterpolant t x₀ x₁ = (1 - t) • x₀ + t • x₁ := by rfl

/-- At `t = 0`, the linear interpolant evaluates to the initial point `x₀`. -/
theorem linearInterpolant_zero (x₀ x₁ : E) : linearInterpolant 0 x₀ x₁ = x₀ := by
  simp [linearInterpolant_apply]

/-- At `t = 1`, the linear interpolant evaluates to the terminal point `x₁`. -/
theorem linearInterpolant_one (x₀ x₁ : E) : linearInterpolant 1 x₀ x₁ = x₁ := by
  simp [linearInterpolant_apply]

/-- The affine interpolant can be written as `x₀ + t • (x₁ - x₀)`. -/
theorem linearInterpolant_eq_add_smul_sub (t : ℝ) (x₀ x₁ : E) :
    linearInterpolant t x₀ x₁ = x₀ + t • (x₁ - x₀) := by
  rw [linearInterpolant_apply, sub_smul, one_smul, smul_sub]
  abel

end LinearInterpolant

/-- The pathwise time derivative of `t ↦ linearInterpolant t x₀ x₁` is `x₁ - x₀`. -/
theorem hasDerivAt_linearInterpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x₁ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ linearInterpolant s x₀ x₁) (x₁ - x₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀) (-x₀) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s • x₁) x₁ t := by
    simpa using (hasDerivAt_id t).smul_const x₁
  have hadd : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) (-x₀ + x₁) t := h1.add h2
  have hfun : (fun s : ℝ ↦ linearInterpolant s x₀ x₁) = fun s ↦ (1 - s) • x₀ + s • x₁ := by
    ext s; exact linearInterpolant_apply s x₀ x₁
  rw [hfun, show x₁ - x₀ = -x₀ + x₁ by abel]
  exact hadd

/-- The linear interpolant is jointly continuous in `(t, x₀, x₁)`. -/
theorem continuous_linearInterpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun q : ℝ × E × E ↦ linearInterpolant q.1 q.2.1 q.2.2) := by
  have h : (fun q : ℝ × E × E ↦ linearInterpolant q.1 q.2.1 q.2.2) =
      fun q ↦ (1 - q.1) • q.2.1 + q.1 • q.2.2 := by
    ext q; exact linearInterpolant_apply q.1 q.2.1 q.2.2
  rw [h]
  fun_prop

/-- Under the independent coupling `η ⊗ πPost y` for a fixed observation `y`, the time-`0` marginal
of the linear interpolant equals the reference measure `η`. -/
theorem map_linearInterpolant_zero {E 𝒴 : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace 𝒴]
    (η : Measure E) (πPost : Kernel 𝒴 E) [IsMarkovKernel πPost] (y : 𝒴) :
    (η.prod (πPost y)).map (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = η := by
  have hfun : (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = Prod.fst := by
    ext p
    simp
  rw [hfun, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under the independent coupling `η ⊗ πPost y` for a fixed observation `y`, the time-`1` marginal
of the linear interpolant equals the posterior measure `πPost y`. -/
theorem map_linearInterpolant_one {E 𝒴 : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace 𝒴]
    (η : Measure E) [IsProbabilityMeasure η] (πPost : Kernel 𝒴 E) [IsMarkovKernel πPost] (y : 𝒴) :
    (η.prod (πPost y)).map (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = πPost y := by
  have hfun : (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = Prod.snd := by
    ext p
    simp
  rw [hfun, Measure.map_snd_prod, measure_univ, one_smul]

/-! ### Section 2: Bayesian Flow Matching `L²` Optimality -/

section FlowMatchingL2

variable {Ω E : Type*}

/-- The squared `L²` flow-matching regression loss `𝔼[‖V - Z‖²]` under a measure `P`. -/
noncomputable def flowMatchingLoss [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (V Z : Ω → E) : ℝ :=
  ∫ ω, ‖V ω - Z ω‖ ^ 2 ∂P

/-- Definitional expansion of `flowMatchingLoss`. -/
theorem flowMatchingLoss_def [MeasurableSpace Ω] [NormedAddCommGroup E] :
    flowMatchingLoss (Ω := Ω) (E := E) = fun P V Z ↦ ∫ ω, ‖V ω - Z ω‖ ^ 2 ∂P := by rfl

/-- Evaluation formula for `flowMatchingLoss`. -/
@[simp]
theorem flowMatchingLoss_apply [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (V Z : Ω → E) :
    flowMatchingLoss P V Z = ∫ ω, ‖V ω - Z ω‖ ^ 2 ∂P := by rfl

section HilbertOptimality

variable {m m₀ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- **Pythagorean / orthogonal decomposition of the flow-matching loss.** For any `m`-measurable
square-integrable vector field `V` and square-integrable target `Z`,
`𝔼[‖V - Z‖²] = 𝔼[‖P[Z | m] - Z‖²] + 𝔼[‖V - P[Z | m]‖²]`. -/
theorem flowMatchingLoss_eq_add_sq_norm_sub_condExp
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    {V Z : Ω → E} (hV_meas : AEStronglyMeasurable[m] V P)
    (hV : MemLp V 2 P) (hZ : MemLp Z 2 P) :
    flowMatchingLoss P V Z =
      flowMatchingLoss P (P[Z | m]) Z + ∫ ω, ‖V ω - P[Z | m] ω‖ ^ 2 ∂P := by
  let g : Lp E 2 P := hV.toLp V
  let f : Lp E 2 P := hZ.toLp Z
  let c : Lp E 2 P := (condExpL2 E ℝ hm f : Lp E 2 P)
  have hc_ae : (c : Ω → E) =ᵐ[P] P[Z | m] := hZ.condExpL2_ae_eq_condExp hm
  have hV_g : V =ᵐ[P] (g : Ω → E) := hV.coeFn_toLp.symm
  have hZ_f : Z =ᵐ[P] (f : Ω → E) := hZ.coeFn_toLp.symm
  have hgc_meas : AEStronglyMeasurable[m] (g - c : Lp E 2 P) P := by
    have hg_meas : AEStronglyMeasurable[m] (g : Ω → E) P :=
      hV_meas.congr hV_g
    have hc_meas : AEStronglyMeasurable[m] (c : Ω → E) P :=
      aestronglyMeasurable_condExpL2 hm f
    exact (hg_meas.sub hc_meas).congr (Lp.coeFn_sub g c).symm
  have horth : inner ℝ (c - f) (g - c) = 0 := by
    rw [inner_sub_left, inner_condExpL2_eq_inner_fun hm f (g - c) hgc_meas, sub_self]
  have hnorm_sq : ‖g - f‖ ^ 2 = ‖c - f‖ ^ 2 + ‖g - c‖ ^ 2 := by
    have hsplit : g - f = (c - f) + (g - c) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have h1 : flowMatchingLoss P V Z = ‖g - f‖ ^ 2 := by
    rw [flowMatchingLoss_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hV_g, hZ_f, Lp.coeFn_sub g f] with ω hωV hωZ hωsub
    rw [hωsub, Pi.sub_apply, ← hωV, ← hωZ, real_inner_self_eq_norm_sq]
  have h2 : flowMatchingLoss P (P[Z | m]) Z = ‖c - f‖ ^ 2 := by
    rw [flowMatchingLoss_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc_ae, hZ_f, Lp.coeFn_sub c f] with ω hωc hωZ hωsub
    rw [hωsub, Pi.sub_apply, hωc, ← hωZ, real_inner_self_eq_norm_sq]
  have h3 : ∫ ω, ‖V ω - P[Z | m] ω‖ ^ 2 ∂P = ‖g - c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hV_g, hc_ae, Lp.coeFn_sub g c] with ω hωV hωc hωsub
    rw [hωsub, Pi.sub_apply, ← hωV, hωc, real_inner_self_eq_norm_sq]
  rw [h1, h2, h3, hnorm_sq]

/-- **Optimality of conditional expectation for the flow-matching loss.** For any `m`-measurable
square-integrable vector field `V`, `flowMatchingLoss P (P[Z | m]) Z ≤ flowMatchingLoss P V Z`. -/
theorem flowMatchingLoss_condExp_le
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    {V Z : Ω → E} (hV_meas : AEStronglyMeasurable[m] V P)
    (hV : MemLp V 2 P) (hZ : MemLp Z 2 P) :
    flowMatchingLoss P (P[Z | m]) Z ≤ flowMatchingLoss P V Z := by
  rw [flowMatchingLoss_eq_add_sq_norm_sub_condExp hm hV_meas hV hZ]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)

/-- **A.e.-uniqueness of the `L²` flow-matching minimizer.** An `m`-measurable square-integrable
vector field `V` achieves the optimal loss of `P[Z | m]` if and only if `V =ᵐ[P] P[Z | m]`. -/
theorem flowMatchingLoss_eq_condExp_iff
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀)
    {V Z : Ω → E} (hV_meas : AEStronglyMeasurable[m] V P)
    (hV : MemLp V 2 P) (hZ : MemLp Z 2 P) :
    flowMatchingLoss P V Z = flowMatchingLoss P (P[Z | m]) Z ↔ V =ᵐ[P] P[Z | m] := by
  rw [flowMatchingLoss_eq_add_sq_norm_sub_condExp hm hV_meas hV hZ, add_eq_left]
  let g : Lp E 2 P := hV.toLp V
  let c : Lp E 2 P := (condExpL2 E ℝ hm (hZ.toLp Z) : Lp E 2 P)
  have hc_ae : (c : Ω → E) =ᵐ[P] P[Z | m] := hZ.condExpL2_ae_eq_condExp hm
  have hV_g : V =ᵐ[P] (g : Ω → E) := hV.coeFn_toLp.symm
  have h3 : ∫ ω, ‖V ω - P[Z | m] ω‖ ^ 2 ∂P = ‖g - c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hV_g, hc_ae, Lp.coeFn_sub g c] with ω hωV hωc hωsub
    rw [hωsub, Pi.sub_apply, ← hωV, hωc, real_inner_self_eq_norm_sq]
  rw [h3, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · intro hgc
    filter_upwards [hV_g, hc_ae] with ω hωV hωc
    rw [hωV, hgc, hωc]
  · intro hVc
    rw [Lp.ext_iff]
    filter_upwards [hV_g, hc_ae, hVc] with ω hωV hωc hωVc
    rw [← hωV, hωVc, ← hωc]

/-- **Bayesian flow matching optimality.** Conditioning the pathwise velocity `X₁ - X₀` on the
triple `(T, X_T, Y)` where `X_T = linearInterpolant T X₀ X₁` achieves a flow-matching loss no
larger than that of any measurable vector field `v : ℝ → E → 𝒴 → E` with square-integrable
composition `v(T, X_T, Y)`. -/
theorem bayesianFlowMatchingLoss_ge_condExp
    {𝒴 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {T : Ω → ℝ} {X₀ X₁ : Ω → E} {Y : Ω → 𝒴}
    (hT : Measurable[m₀] T) (hX₀ : Measurable[m₀] X₀) (hX₁ : Measurable[m₀] X₁)
    (hY : Measurable[m₀] Y)
    (hZ : MemLp (fun ω ↦ X₁ ω - X₀ ω) 2 P)
    {v : ℝ → E → 𝒴 → E} (hv : Measurable (fun q : ℝ × E × 𝒴 ↦ v q.1 q.2.1 q.2.2))
    (hV : MemLp (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω)) 2 P) :
    flowMatchingLoss P
      (P[fun ω ↦ X₁ ω - X₀ ω |
        MeasurableSpace.comap
          (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance])
      (fun ω ↦ X₁ ω - X₀ ω) ≤
      flowMatchingLoss P
        (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω))
        (fun ω ↦ X₁ ω - X₀ ω) := by
  have hXt : Measurable[m₀] (fun ω ↦ linearInterpolant (T ω) (X₀ ω) (X₁ ω)) :=
    continuous_linearInterpolant.measurable.comp (hT.prodMk (hX₀.prodMk hX₁))
  have hG : Measurable[m₀] (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) :=
    hT.prodMk (hXt.prodMk hY)
  have hm : MeasurableSpace.comap
      (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance ≤ m₀ :=
    hG.comap_le
  have hV_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance]
      (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω)) :=
    hv.comp (Measurable.of_comap_le le_rfl)
  exact flowMatchingLoss_condExp_le hm hV_meas.stronglyMeasurable.aestronglyMeasurable hV hZ

/-- **A.e.-uniqueness of the Bayesian flow matching minimizer.** A measurable vector field
`v : ℝ → E → 𝒴 → E` with square-integrable composition achieves the optimal Bayesian flow-matching
loss of `P[X₁ - X₀ | (T, X_T, Y)]` if and only if `v(T, X_T, Y) =ᵐ[P] P[X₁ - X₀ | (T, X_T, Y)]`. -/
theorem bayesianFlowMatchingLoss_eq_condExp_iff
    {𝒴 : Type*} [MeasurableSpace 𝒴] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P]
    {T : Ω → ℝ} {X₀ X₁ : Ω → E} {Y : Ω → 𝒴}
    (hT : Measurable[m₀] T) (hX₀ : Measurable[m₀] X₀) (hX₁ : Measurable[m₀] X₁)
    (hY : Measurable[m₀] Y)
    (hZ : MemLp (fun ω ↦ X₁ ω - X₀ ω) 2 P)
    {v : ℝ → E → 𝒴 → E} (hv : Measurable (fun q : ℝ × E × 𝒴 ↦ v q.1 q.2.1 q.2.2))
    (hV : MemLp (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω)) 2 P) :
    flowMatchingLoss P
        (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω))
        (fun ω ↦ X₁ ω - X₀ ω) =
      flowMatchingLoss P
        (P[fun ω ↦ X₁ ω - X₀ ω |
          MeasurableSpace.comap
            (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance])
        (fun ω ↦ X₁ ω - X₀ ω) ↔
      (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω)) =ᵐ[P]
        P[fun ω ↦ X₁ ω - X₀ ω |
          MeasurableSpace.comap
            (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance] := by
  have hXt : Measurable[m₀] (fun ω ↦ linearInterpolant (T ω) (X₀ ω) (X₁ ω)) :=
    continuous_linearInterpolant.measurable.comp (hT.prodMk (hX₀.prodMk hX₁))
  have hG : Measurable[m₀] (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) :=
    hT.prodMk (hXt.prodMk hY)
  have hm : MeasurableSpace.comap
      (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance ≤ m₀ :=
    hG.comap_le
  have hV_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ (T ω, linearInterpolant (T ω) (X₀ ω) (X₁ ω), Y ω)) inferInstance]
      (fun ω ↦ v (T ω) (linearInterpolant (T ω) (X₀ ω) (X₁ ω)) (Y ω)) :=
    hv.comp (Measurable.of_comap_le le_rfl)
  exact flowMatchingLoss_eq_condExp_iff hm hV_meas.stronglyMeasurable.aestronglyMeasurable hV hZ

end HilbertOptimality

end FlowMatchingL2

/-! ### Section 3: Continuity Equation and ODE Flow Pushforward -/

section ContinuityEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Existence of a conditional-expectation velocity field solving the continuity equation.**
Given probability measures `η` and `πPost` on a finite-dimensional normed space `E` with finite
first moments, let `P = η.prod πPost` and `μ_t = P.map (fun p ↦ linearInterpolant t p.1 p.2)`.
Then there exists a measurable velocity field `v* : ℝ → E → E` such that:
1. `TauCeti.IsContinuityEquation μ v* 0 1`,
2. `(t, (x₀, x₁)) ↦ v* t (linearInterpolant t x₀ x₁)` equals the conditional expectation of
   `x₁ - x₀` given `(t, linearInterpolant t x₀ x₁)` under `(volume.restrict (Ioo 0 1)).prod P`,
3. `μ 0 = η` and `μ 1 = πPost`. -/
theorem exists_velocity_isContinuityEquation_linearInterpolant
    (η πPost : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure πPost]
    (hη : ∫⁻ x, ‖x‖ₑ ∂η < ∞) (hπ : ∫⁻ x, ‖x‖ₑ ∂πPost < ∞) :
    let P := η.prod πPost
    let μ : ℝ → Measure E := fun t ↦ P.map (fun p : E × E ↦ linearInterpolant t p.1 p.2)
    ∃ v : ℝ → E → E,
      TauCeti.IsContinuityEquation μ v 0 1 ∧
      (fun q : ℝ × E × E ↦ v q.1 (linearInterpolant q.1 q.2.1 q.2.2)) =
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod P)[fun q : ℝ × E × E ↦ q.2.2 - q.2.1 |
          MeasurableSpace.comap
            (fun q : ℝ × E × E ↦ (q.1, linearInterpolant q.1 q.2.1 q.2.2)) inferInstance] ∧
      μ 0 = η ∧ μ 1 = πPost := by
  intro P μ
  let γ : (E × E) → ℝ → E := fun p t ↦ linearInterpolant t p.1 p.2
  let V : (E × E) → ℝ → E := fun p _ ↦ p.2 - p.1
  have hγ : Measurable (uncurry γ) := by
    have : uncurry γ = (fun q : ℝ × E × E ↦ linearInterpolant q.1 q.2.1 q.2.2) ∘ Prod.swap := rfl
    rw [this]
    exact continuous_linearInterpolant.measurable.comp measurable_swap
  have hV : Measurable (uncurry V) :=
    (measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)
  have hac : ∀ᵐ p ∂P, AbsolutelyContinuousOnInterval (γ p) 0 1 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hlip : LipschitzWith ‖p.2 - p.1‖₊ (γ p) := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      simp only [γ, linearInterpolant_eq_add_smul_sub, dist_eq_norm, add_sub_add_left_eq_sub,
        ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnNorm, mul_comm]
      exact le_rfl
    exact (hlip.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ p ∂P, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (γ p) (V p t) t := by
    refine Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun t _ ↦ ?_
    exact hasDerivAt_linearInterpolant p.1 p.2 t
  have hint : ∫⁻ p, (∫⁻ t in Ioo (0 : ℝ) 1, ‖V p t‖ₑ) ∂P < ∞ := by
    have hinner : ∀ p : E × E, ∫⁻ t in Ioo (0 : ℝ) 1, ‖V p t‖ₑ = ‖p.2 - p.1‖ₑ := fun p ↦ by
      simp [V, lintegral_const, Real.volume_Ioo]
    simp_rw [hinner]
    calc ∫⁻ p, ‖p.2 - p.1‖ₑ ∂P
        ≤ ∫⁻ p, (‖p.2‖ₑ + ‖p.1‖ₑ) ∂P := lintegral_mono fun p ↦ eNorm_sub_le
      _ = (∫⁻ p, ‖p.2‖ₑ ∂P) + (∫⁻ p, ‖p.1‖ₑ ∂P) :=
          lintegral_add_left (measurable_snd.eNorm) _
      _ = (∫⁻ x, ‖x‖ₑ ∂πPost) + (∫⁻ x, ‖x‖ₑ ∂η) := by
          rw [lintegral_prod _ (measurable_snd.eNorm.aemeasurable),
            lintegral_prod _ (measurable_fst.eNorm.aemeasurable)]
          simp [lintegral_const]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hπ, hη⟩
  obtain ⟨v, hce, hcond, _⟩ :=
    TauCeti.exists_isContinuityEquation_map P hγ hV hac hderiv hint
  refine ⟨v, hce, hcond, ?_, ?_⟩
  · have hfun : (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = Prod.fst := by
      ext p; simp
    change P.map (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = η
    rw [hfun, Measure.map_fst_prod, measure_univ, one_smul]
  · have hfun : (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = Prod.snd := by
      ext p; simp
    change P.map (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = πPost
    rw [hfun, Measure.map_snd_prod, measure_univ, one_smul]

/-- The linear-interpolant marginal curve `t ↦ (η.prod πPost).map (linearInterpolant t)` is
narrowly continuous as a curve in `FiniteMeasure E`. -/
private lemma continuous_linearInterpolant_finiteMeasure
    (η πPost : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure πPost] :
    let P := η.prod πPost
    let ν : ℝ → FiniteMeasure E := fun t ↦
      ⟨P.map (fun p : E × E ↦ linearInterpolant t p.1 p.2),
        Measure.isFiniteMeasure_map P (fun p : E × E ↦ linearInterpolant t p.1 p.2)⟩
    Continuous ν := by
  intro P ν
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap (t : ℝ) : ∫ x, f x ∂(ν t : Measure E) =
      ∫ p, f (linearInterpolant t p.1 p.2) ∂P := by
    have hm : Measurable (fun p : E × E ↦ linearInterpolant t p.1 p.2) :=
      continuous_linearInterpolant.measurable.comp (measurable_const.prodMk measurable_id)
    exact integral_map hm.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact (f.continuous.comp (continuous_linearInterpolant.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun p ↦ ?_
    exact f.norm_coe_le_norm (linearInterpolant t p.1 p.2)
  · exact integrable_const ‖f‖
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    exact (f.continuous.comp (continuous_linearInterpolant.comp
      (continuous_id.prodMk continuous_const))).continuousAt

/-- **ODE flow pushforward equals posterior.** If a jointly continuous, uniformly spatially
Lipschitz velocity field `v : ℝ → E → E` with ODE flow `Φ` solves the continuity equation
`TauCeti.IsContinuityEquation` for the linear-interpolant marginal curve between `η` and `πPost`,
then the time-`1` flow map `Φ 0 1` pushes the reference measure `η` forward to `πPost`. -/
theorem flow_pushforward_eq_posterior_of_isContinuityEquation
    (η πPost : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure πPost]
    {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (hc : TauCeti.IsContinuityEquation
      (fun t ↦ (η.prod πPost).map (fun p : E × E ↦ linearInterpolant t p.1 p.2)) v 0 1) :
    η.map (Φ 0 1) = πPost := by
  let P := η.prod πPost
  let ν : ℝ → FiniteMeasure E := fun t ↦
    ⟨P.map (fun p : E × E ↦ linearInterpolant t p.1 p.2),
      Measure.isFiniteMeasure_map P (fun p : E × E ↦ linearInterpolant t p.1 p.2)⟩
  have hν_eq : (fun t ↦ (ν t : Measure E)) =
      fun t ↦ P.map (fun p : E × E ↦ linearInterpolant t p.1 p.2) := by
    ext t s; rfl
  have hc' : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 := by
    rwa [hν_eq]
  have hν_cont : ContinuousOn ν (Icc (0 : ℝ) 1) :=
    (continuous_linearInterpolant_finiteMeasure η πPost).continuousOn
  have heq := MeasureTheory.eq_map_flow_of_isContinuityEquation
    hv_cont hv_lip hΦ_id hΦ_deriv hc' hν_cont (right_mem_Icc.2 zero_le_one)
  have h0 : (ν 0 : Measure E) = η := by
    have hfun : (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = Prod.fst := by
      ext p; simp
    change P.map (fun p : E × E ↦ linearInterpolant 0 p.1 p.2) = η
    rw [hfun, Measure.map_fst_prod, measure_univ, one_smul]
  have h1 : (ν 1 : Measure E) = πPost := by
    have hfun : (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = Prod.snd := by
      ext p; simp
    change P.map (fun p : E × E ↦ linearInterpolant 1 p.1 p.2) = πPost
    rw [hfun, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h0, h1] at heq
  exact heq.symm

end ContinuityEquation

/-! ### Section 4: Instantaneous Change of Variables and Repaired Backward Likelihood Formula -/

section InstantaneousChangeOfVariables

/-- Spatial divergence `∇ · v(t, x)` of a time-dependent velocity field `v` on `Fin d → ℝ`,
defined as the trace of its spatial Fréchet derivative. -/
noncomputable def velocityDiv {d : ℕ} (v : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  LinearMap.trace ℝ (Fin d → ℝ) (fderiv ℝ (v t) x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))

/-- Definitional expansion of `velocityDiv`. -/
theorem velocityDiv_def {d : ℕ} :
    velocityDiv (d := d) = fun v t x ↦
      LinearMap.trace ℝ (Fin d → ℝ) (fderiv ℝ (v t) x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by rfl

/-- Evaluation formula for `velocityDiv`. -/
@[simp]
theorem velocityDiv_apply {d : ℕ} (v : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t : ℝ) (x : Fin d → ℝ) :
    velocityDiv v t x =
      LinearMap.trace ℝ (Fin d → ℝ) (fderiv ℝ (v t) x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by rfl

/-- Matrix-trace form of `velocityDiv` via `LinearMap.toMatrix'`. -/
private lemma matrix_trace_toMatrix'_fderiv {d : ℕ} (v : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (t : ℝ) (x : Fin d → ℝ) :
    (LinearMap.toMatrix' (fderiv ℝ (v t) x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).trace =
      velocityDiv v t x := by
  rw [velocityDiv_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin d)),
    LinearMap.toMatrix_eq_toMatrix']

/-- **Variational ODE for a `C²` ODE flow.** If `Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` is jointly
`C²` in `(t, x)` and satisfies the ODE `∂_t Φ(t, x) = v(t, Φ(t, x))` for every `x` at time `t`,
and `v t` is differentiable at `Φ t x₀`, then by Schwarz symmetry of mixed second derivatives the
spatial Jacobian matrix `J(s) = toMatrix' (fderiv ℝ (Φ s) x₀)` satisfies
`J'(t) = A(t) * J(t)` where `A(t) = toMatrix' (fderiv ℝ (v t) (Φ t x₀))`. -/
theorem hasDerivAt_flowJacobian_of_ode {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {t : ℝ} {x₀ : Fin d → ℝ}
    (hΦ_c2 : ContDiff ℝ 2 (uncurry Φ))
    (hΦ_ode : ∀ x, HasDerivAt (fun r ↦ Φ r x) (v t (Φ t x)) t)
    (hv_diff : DifferentiableAt ℝ (v t) (Φ t x₀)) :
    HasDerivAt
      (fun s ↦ LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
        LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      t := by
  let F : ℝ × (Fin d → ℝ) → (Fin d → ℝ) := uncurry Φ
  have hF_diff : Differentiable ℝ F := hΦ_c2.differentiable (by decide)
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    hΦ_c2.fderiv_right (m := 1) (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, x₀) :=
    (hfderiv_c1.differentiable one_ne_zero) (t, x₀)
  have hsymm : IsSymmSndFDerivAt ℝ F (t, x₀) :=
    hΦ_c2.contDiffAt.isSymmSndFDerivAt (by simp)
  have hΦ_fderiv : ∀ s x u, fderiv ℝ (Φ s) x u = fderiv ℝ F (s, x) (0, u) := by
    intro s x u
    have hcomp : HasFDerivAt (Φ s)
        ((fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) x :=
      (hF_diff (s, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    rw [hcomp.fderiv]
    rfl
  have htime_eq : ∀ x, fderiv ℝ F (t, x) (1, 0) = v t (Φ t x) := by
    intro x
    have hpair : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
    have hcomp : HasDerivAt (fun r ↦ Φ r x) (fderiv ℝ F (t, x) (1, 0)) t := by
      simpa [F, Function.comp_def] using (hF_diff (t, x)).hasFDerivAt.comp_hasDerivAt t hpair
    exact hcomp.unique (hΦ_ode x)
  have hΦt_diff : DifferentiableAt ℝ (Φ t) x₀ :=
    (hF_diff (t, x₀)).comp x₀ ((differentiableAt_const t).prodMk differentiableAt_id)
  have hmixed_eq : ∀ u : Fin d → ℝ,
      fderiv ℝ (fderiv ℝ F) (t, x₀) (0, u) (1, 0) =
        fderiv ℝ (v t) (Φ t x₀) (fderiv ℝ (Φ t) x₀ u) := by
    intro u
    let ev₁ : ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.apply ℝ (Fin d → ℝ) (1, 0)
    have h1 : HasFDerivAt (fun x ↦ fderiv ℝ F (t, x) (1, 0))
        (ev₁.comp ((fderiv ℝ (fderiv ℝ F) (t, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))) x₀ :=
      ev₁.hasFDerivAt.comp x₀
        (hfderiv_diff.hasFDerivAt.comp x₀
          ((hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀)))
    have h2 : HasFDerivAt (fun x ↦ v t (Φ t x))
        ((fderiv ℝ (v t) (Φ t x₀)).comp (fderiv ℝ (Φ t) x₀)) x₀ :=
      hv_diff.hasFDerivAt.comp x₀ hΦt_diff.hasFDerivAt
    have h2' : HasFDerivAt (fun x ↦ fderiv ℝ F (t, x) (1, 0))
        ((fderiv ℝ (v t) (Φ t x₀)).comp (fderiv ℝ (Φ t) x₀)) x₀ := by
      simpa only [htime_eq] using h2
    have huniq := h1.unique h2'
    exact congrArg (fun L ↦ L u) huniq
  change HasDerivAt
    (fun s (i j : Fin d) ↦
      LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) i j)
    (fun i j ↦
      (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
        LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  let proj : ((ℝ × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (0, Pi.single j (1 : ℝ)))
  have hpair : HasDerivAt (fun r : ℝ ↦ (r, x₀)) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x₀)
  have hstep : HasDerivAt (fun s ↦ proj (fderiv ℝ F (s, x₀)))
      (proj (fderiv ℝ (fderiv ℝ F) (t, x₀) (1, 0))) t :=
    proj.hasFDerivAt.comp_hasDerivAt t (hfderiv_diff.hasFDerivAt.comp_hasDerivAt t hpair)
  have hfun : (fun s ↦ proj (fderiv ℝ F (s, x₀))) =
      fun s ↦ LinearMap.toMatrix'
        (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) i j := by
    ext s
    simp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, LinearMap.toMatrix'_apply]
    exact (congrArg (fun w ↦ w i) (hΦ_fderiv s x₀ (Pi.single j 1))).symm
  have hval : proj (fderiv ℝ (fderiv ℝ F) (t, x₀) (1, 0)) =
      (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
        LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) i j := by
    simp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply]
    rw [hsymm (1, 0) (0, Pi.single j 1), hmixed_eq (Pi.single j 1)]
    rw [← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_apply]
    rfl
  rwa [hfun, hval] at hstep

/-- **Liouville determinant formula for an ODE flow.** If `Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)`
satisfies `Φ 0 = id` and its Jacobian matrix `J t x₀ = toMatrix' (fderiv ℝ (Φ t) x₀)` solves the
variational ODE `J'(t) = A(t) * J(t)` on `[0, 1]` with `A t = toMatrix' (fderiv ℝ (v t) (Φ t x₀))`
continuous on `[0, 1]`, then
`det (DΦ_t(x₀)) = exp (∫₀ᵗ div v(s, Φ_s(x₀)) ds)`. -/
theorem det_flowJacobian_eq_exp_integral_div {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hΦ0 : Φ 0 = id)
    (hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (Icc (0 : ℝ) 1))
    (hJ_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s ↦ LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (fderiv ℝ (Φ t) x₀).det = Real.exp (∫ s in (0 : ℝ)..t, velocityDiv v s (Φ s x₀)) := by
  have hdet := Matrix.det_eq_exp_integral_trace_mul ordConnected_Icc hA_cont hJ_ode
    (left_mem_Icc.2 zero_le_one) ht
  have hJ0 : (LinearMap.toMatrix'
      (fderiv ℝ (Φ 0) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).det = 1 := by
    rw [hΦ0, fderiv_id]
    simp
  have hJt : (LinearMap.toMatrix'
      (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).det = (fderiv ℝ (Φ t) x₀).det :=
    LinearMap.det_toMatrix' _
  rw [hJt, hJ0, mul_one] at hdet
  simpa only [matrix_trace_toMatrix'_fderiv] using hdet

/-- The Jacobian determinant of a `C¹` ODE flow starting at the identity is strictly positive on
`[0, 1]`. -/
theorem det_flowJacobian_pos {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hΦ0 : Φ 0 = id)
    (hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (Icc (0 : ℝ) 1))
    (hJ_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s ↦ LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (fderiv ℝ (Φ t) x₀).det := by
  rw [det_flowJacobian_eq_exp_integral_div hΦ0 hA_cont hJ_ode ht]
  exact Real.exp_pos _

/-- **Pushforward density formula for a diffeomorphic flow.** If `Φ` is a bijective everywhere
differentiable map on `Fin d → ℝ` with nowhere-vanishing Jacobian determinant and `η` has
Lebesgue density `ν₀`, then the pushforward `η.map Φ` has Lebesgue density
`x ↦ ν₀ (Φ⁻¹ x) / |(fderiv ℝ Φ (Φ⁻¹ x)).det|`. -/
theorem pushforward_density_flow_eq {d : ℕ}
    {Φ Φinv : (Fin d → ℝ) → (Fin d → ℝ)}
    (hleft : LeftInverse Φinv Φ) (hright : RightInverse Φinv Φ)
    (hΦ_diff : ∀ x, DifferentiableAt ℝ Φ x)
    (hdet_ne : ∀ x, (fderiv ℝ Φ x).det ≠ 0)
    (ν₀ : (Fin d → ℝ) → ℝ) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map Φ =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (ν₀ (Φinv y) / |(fderiv ℝ Φ (Φinv y)).det|)) := by
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun x ↦ (hΦ_diff x).continuousAt
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hΦ_inj : InjOn Φ univ := hleft.injective.injOn
  have hΦ_range : Φ '' univ = univ := by
    ext y
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨Φinv y, hright y⟩
  have hf' : ∀ x ∈ (univ : Set (Fin d → ℝ)), HasFDerivWithinAt Φ (fderiv ℝ Φ x) univ x :=
    fun x _ ↦ (hΦ_diff x).hasFDerivAt.hasFDerivWithinAt
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, withDensity_apply _ (hΦ_meas hs), withDensity_apply _ hs]
  have hstep := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    MeasurableSet.univ hf' hΦ_inj
    (fun y ↦ s.indicator (fun z ↦ ENNReal.ofReal (ν₀ (Φinv z) / |(fderiv ℝ Φ (Φinv z)).det|)) y)
  rw [hΦ_range, Measure.restrict_univ, lintegral_indicator hs] at hstep
  rw [hstep, ← lintegral_indicator (hΦ_meas hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : Φ x ∈ s
  · have hx' : x ∈ Φ ⁻¹' s := hx
    simp only [indicator_of_mem hx, indicator_of_mem hx', hleft x]
    have hpos : 0 < |(fderiv ℝ Φ x).det| := abs_pos.mpr (hdet_ne x)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hpos.ne']
  · have hx' : x ∉ Φ ⁻¹' s := hx
    simp [indicator_of_notMem hx, indicator_of_notMem hx']

/-- **Pointwise change-of-variables identification for continuous pushforward densities.**
If `Φ` is a `C¹`-diffeomorphism on `Fin d → ℝ` with differentiable inverse `Φinv`, `ν₀` and `p`
are continuous nonnegative Lebesgue densities satisfying
`(volume.withDensity (ofReal ∘ ν₀)).map Φ = volume.withDensity (ofReal ∘ p)`, then for every
`x : Fin d → ℝ`, `p (Φ x) = ν₀ x / |(fderiv ℝ Φ x).det|`. -/
theorem pushforward_density_flow_eq_of_continuous {d : ℕ}
    {Φ Φinv : (Fin d → ℝ) → (Fin d → ℝ)}
    (hleft : LeftInverse Φinv Φ) (hright : RightInverse Φinv Φ)
    (hΦ_c1 : ContDiff ℝ 1 Φ) (hΦinv_diff : Differentiable ℝ Φinv)
    {ν₀ p : (Fin d → ℝ) → ℝ}
    (hν₀_cont : Continuous ν₀) (hν₀_nn : ∀ x, 0 ≤ ν₀ x)
    (hp_cont : Continuous p) (hp_nn : ∀ y, 0 ≤ p y)
    (hp_push : (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map Φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    (x : Fin d → ℝ) :
    p (Φ x) = ν₀ x / |(fderiv ℝ Φ x).det| := by
  have hΦ_diff : Differentiable ℝ Φ := hΦ_c1.differentiable one_ne_zero
  have hΦ_fderiv_cont : Continuous (fderiv ℝ Φ) := hΦ_c1.continuous_fderiv one_ne_zero
  have hΦinv_cont : Continuous Φinv := hΦinv_diff.continuous
  have hdet_ne : ∀ z, (fderiv ℝ Φ z).det ≠ 0 := by
    intro z
    have hcomp : HasFDerivAt (Φinv ∘ Φ)
        ((fderiv ℝ Φinv (Φ z)).comp (fderiv ℝ Φ z)) z :=
      (hΦinv_diff (Φ z)).hasFDerivAt.comp z (hΦ_diff z).hasFDerivAt
    have hid : Φinv ∘ Φ = id := funext hleft
    rw [hid] at hcomp
    have hEq : (fderiv ℝ Φinv (Φ z)).comp (fderiv ℝ Φ z) =
        ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
      hcomp.unique (hasFDerivAt_id z)
    have hdet_mul : (fderiv ℝ Φinv (Φ z)).det * (fderiv ℝ Φ z).det = 1 := by
      have hlin : ((fderiv ℝ Φinv (Φ z) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)).comp
          (fderiv ℝ Φ z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = LinearMap.id :=
        LinearMap.ext fun w ↦ congrArg (fun L ↦ L w) hEq
      have h1 := congrArg LinearMap.det hlin
      simpa [LinearMap.det_comp, LinearMap.det_id] using h1
    exact right_ne_zero_of_mul_eq_one hdet_mul
  let q : (Fin d → ℝ) → ℝ := fun y ↦ ν₀ (Φinv y) / |(fderiv ℝ Φ (Φinv y)).det|
  have hmat_cont : Continuous (fun y ↦ LinearMap.toMatrix'
      (fderiv ℝ Φ (Φinv y) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) := by
    refine continuous_matrix fun i j ↦ ?_
    have hentry : (fun y ↦ LinearMap.toMatrix'
        (fderiv ℝ Φ (Φinv y) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) i j) =
        fun y ↦ (fderiv ℝ Φ (Φinv y) (Pi.single j 1)) i := by
      ext y; simp [LinearMap.toMatrix'_apply]
    rw [hentry]
    exact (continuous_apply i).comp
      (((ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single j 1)).continuous).comp
        (hΦ_fderiv_cont.comp hΦinv_cont))
  have hdet_cont : Continuous (fun y ↦ |(fderiv ℝ Φ (Φinv y)).det|) := by
    have heq : (fun y ↦ |(fderiv ℝ Φ (Φinv y)).det|) =
        fun y ↦ |(LinearMap.toMatrix'
          (fderiv ℝ Φ (Φinv y) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).det| := by
      ext y; rw [LinearMap.det_toMatrix']
    rw [heq]
    exact hmat_cont.matrix_det.abs
  have hq_cont : Continuous q :=
    (hν₀_cont.comp hΦinv_cont).div hdet_cont fun y ↦ abs_ne_zero.mpr (hdet_ne (Φinv y))
  have hq_nn : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hν₀_nn _) (abs_nonneg _)
  have hwd : volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) :=
    hp_push.symm.trans (pushforward_density_flow_eq hleft hright (fun z ↦ hΦ_diff z) hdet_ne ν₀)
  have hrn1 := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    hp_cont.measurable.ennreal_ofReal
  have hrn2 := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    hq_cont.measurable.ennreal_ofReal
  rw [hwd] at hrn1
  have hae_enn : (fun y ↦ ENNReal.ofReal (p y)) =ᵐ[volume] (fun y ↦ ENNReal.ofReal (q y)) :=
    hrn1.symm.trans hrn2
  have hae : p =ᵐ[volume] q := hae_enn.mono fun y hy ↦
    (ENNReal.ofReal_eq_ofReal_iff (hp_nn y) (hq_nn y)).mp hy
  have hpq : p = q := (hp_cont.ae_eq_iff_eq volume hq_cont).mp hae
  have hval := congrFun hpq (Φ x)
  simpa [q, hleft x] using hval

/-- **Pushforward density along a flow trajectory.** Combining the diffeomorphic pushforward
density formula with the Liouville determinant identity shows that along the trajectory
`t ↦ Φ t x₀`, the pushforward density evaluates to
`ν₀ x₀ * Real.exp (-∫ s in 0..t, velocityDiv v s (Φ s x₀))`. -/
theorem pushforward_density_flow_along_trajectory {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hΦ0 : Φ 0 = id)
    (hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (Icc (0 : ℝ) 1))
    (hJ_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s ↦ LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.toMatrix' (fderiv ℝ (Φ t) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (Icc (0 : ℝ) 1) t)
    (ν₀ : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ν₀ x₀ / |(fderiv ℝ (Φ t) x₀).det| =
      ν₀ x₀ * Real.exp (-∫ s in (0 : ℝ)..t, velocityDiv v s (Φ s x₀)) := by
  have hdet := det_flowJacobian_eq_exp_integral_div hΦ0 hA_cont hJ_ode ht
  rw [hdet, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, Real.exp_neg]

/-- **Instantaneous change-of-variables formula.** For a jointly `C²` ODE flow
`Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` solving `∂_t Φ(t, x) = v(t, Φ(t, x))` with `Φ 0 = id` and
differentiable inverse `Φinv s` on `[0, 1]`, if `ν₀` is a continuous nonnegative reference density
with `0 < ν₀ x₀` and `p s` is a continuous nonnegative Lebesgue density of the pushforward measure
`(volume.withDensity (ofReal ∘ ν₀)).map (Φ s)` for every `s ∈ [0, 1]`, then for every
`t ∈ [0, 1]`, `d/dt log (p_t (Φ t x₀)) = -velocityDiv v t (Φ t x₀)`. -/
theorem hasDerivWithinAt_log_pushforward_density_flow {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ Φinv : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hΦ0 : Φ 0 = id)
    (hΦ_c2 : ContDiff ℝ 2 (uncurry Φ))
    (hΦ_ode : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun r ↦ Φ r x) (v s (Φ s x)) s)
    (hv_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (v s) (Φ s x₀))
    (hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (Icc (0 : ℝ) 1))
    (hleft : ∀ s ∈ Icc (0 : ℝ) 1, LeftInverse (Φinv s) (Φ s))
    (hright : ∀ s ∈ Icc (0 : ℝ) 1, RightInverse (Φinv s) (Φ s))
    (hΦinv_diff : ∀ s ∈ Icc (0 : ℝ) 1, Differentiable ℝ (Φinv s))
    {ν₀ : (Fin d → ℝ) → ℝ} (hν₀_cont : Continuous ν₀) (hν₀_nn : ∀ x, 0 ≤ ν₀ x)
    (hν₀_pos : 0 < ν₀ x₀)
    {p : ℝ → (Fin d → ℝ) → ℝ}
    (hp_cont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (p s))
    (hp_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ p s y)
    (hp_push : ∀ s ∈ Icc (0 : ℝ) 1,
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map (Φ s) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (p s y)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ Real.log (p s (Φ s x₀)))
      (-velocityDiv v t (Φ t x₀)) (Icc (0 : ℝ) 1) t := by
  have hJ_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun r ↦ LinearMap.toMatrix' (fderiv ℝ (Φ r) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (v s) (Φ s x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hd : HasDerivAt
        (fun r (i j : Fin d) ↦
          LinearMap.toMatrix' (fderiv ℝ (Φ r) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) i j)
        (fun i j ↦
          (LinearMap.toMatrix' (fderiv ℝ (v s) (Φ s x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
            LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) i j) s :=
      hasDerivAt_flowJacobian_of_ode hΦ_c2 (hΦ_ode s hs) (hv_diff s hs)
    exact hd.hasDerivWithinAt
  have hdiv_cont : ContinuousOn (fun s ↦ velocityDiv v s (Φ s x₀)) (Icc (0 : ℝ) 1) := by
    have htr : ContinuousOn
        (fun s ↦ (LinearMap.toMatrix'
          (fderiv ℝ (v s) (Φ s x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))).trace)
        (Icc (0 : ℝ) 1) :=
      continuous_id.matrix_trace.comp_continuousOn hA_cont
    exact htr.congr fun s _ ↦ (matrix_trace_toMatrix'_fderiv v s (Φ s x₀)).symm
  have hlog_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.log (p s (Φ s x₀)) =
        Real.log (ν₀ x₀) - ∫ u in (0 : ℝ)..s, velocityDiv v u (Φ u x₀) := by
    intro s hs
    have hΦs_c1 : ContDiff ℝ 1 (Φ s) :=
      (hΦ_c2.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)
    have hps := pushforward_density_flow_eq_of_continuous (hleft s hs) (hright s hs)
      hΦs_c1 (hΦinv_diff s hs) hν₀_cont hν₀_nn (hp_cont s hs) (hp_nn s hs) (hp_push s hs) x₀
    have hdet := det_flowJacobian_eq_exp_integral_div hΦ0 hA_cont hJ_ode hs
    rw [hps, hdet, abs_of_pos (Real.exp_pos _),
      Real.log_div hν₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hint : IntervalIntegrable (fun u ↦ velocityDiv v u (Φ u x₀)) volume 0 t :=
    (hdiv_cont.mono (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) ht)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u ↦ velocityDiv v u (Φ u x₀))
      (𝓝[Icc (0 : ℝ) 1] t) :=
    hdiv_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hftc : HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, velocityDiv v u (Φ u x₀))
      (velocityDiv v t (Φ t x₀)) (Icc (0 : ℝ) 1) t := by
    have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hdiv_cont t ht)
  have hderiv := (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (Real.log (ν₀ x₀))).sub hftc
  rw [zero_sub] at hderiv
  exact hderiv.congr hlog_eq (hlog_eq t ht)

/-- **Repaired backward log-likelihood formula.** For a jointly `C²` ODE flow solving
`∂_t Φ(t, x) = v(t, Φ(t, x))` with `Φ 0 = id` and differentiable time-`1` inverse `Φinv₁`, if `ν₀`
is a continuous nonnegative reference density with `0 < ν₀ x₀` and `p₁` is a continuous nonnegative
Lebesgue density of `(volume.withDensity (ofReal ∘ ν₀)).map (Φ 1)`, then
`Real.log (p₁ (Φ 1 x₀)) = Real.log (ν₀ x₀) - ∫ t in 0..1, velocityDiv v t (Φ t x₀)` (with a minus
sign before the forward divergence integral `∫₀¹`, repairing the `+` sign in the printed
formula). -/
theorem log_pushforward_density_flow_one {d : ℕ}
    {v : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {Φinv₁ : (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hΦ0 : Φ 0 = id)
    (hΦ_c2 : ContDiff ℝ 2 (uncurry Φ))
    (hΦ_ode : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun r ↦ Φ r x) (v s (Φ s x)) s)
    (hv_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (v s) (Φ s x₀))
    (hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
      (Icc (0 : ℝ) 1))
    (hleft₁ : LeftInverse Φinv₁ (Φ 1)) (hright₁ : RightInverse Φinv₁ (Φ 1))
    (hΦinv₁_diff : Differentiable ℝ Φinv₁)
    {ν₀ : (Fin d → ℝ) → ℝ} (hν₀_cont : Continuous ν₀) (hν₀_nn : ∀ x, 0 ≤ ν₀ x)
    (hν₀_pos : 0 < ν₀ x₀)
    {p₁ : (Fin d → ℝ) → ℝ} (hp₁_cont : Continuous p₁) (hp₁_nn : ∀ y, 0 ≤ p₁ y)
    (hp₁_push : (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map (Φ 1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p₁ y))) :
    Real.log (p₁ (Φ 1 x₀)) =
      Real.log (ν₀ x₀) - ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t x₀) := by
  have hJ_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun r ↦ LinearMap.toMatrix' (fderiv ℝ (Φ r) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (v s) (Φ s x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
          LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))
        (Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hd : HasDerivAt
        (fun r (i j : Fin d) ↦
          LinearMap.toMatrix' (fderiv ℝ (Φ r) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) i j)
        (fun i j ↦
          (LinearMap.toMatrix' (fderiv ℝ (v s) (Φ s x₀) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) *
            LinearMap.toMatrix' (fderiv ℝ (Φ s) x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) i j) s :=
      hasDerivAt_flowJacobian_of_ode hΦ_c2 (hΦ_ode s hs) (hv_diff s hs)
    exact hd.hasDerivWithinAt
  have hΦ1_c1 : ContDiff ℝ 1 (Φ 1) :=
    (hΦ_c2.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)
  have hp₁ := pushforward_density_flow_eq_of_continuous hleft₁ hright₁ hΦ1_c1 hΦinv₁_diff
    hν₀_cont hν₀_nn hp₁_cont hp₁_nn hp₁_push x₀
  have hdet := det_flowJacobian_eq_exp_integral_div hΦ0 hA_cont hJ_ode
    (right_mem_Icc.2 zero_le_one)
  rw [hp₁, hdet, abs_of_pos (Real.exp_pos _),
    Real.log_div hν₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **Counterexample to the `+` sign in the printed backward likelihood formula and intended-domain
non-vacuity witness.** On `Fin 1 → ℝ` with standard Gaussian reference density
`ν₀ x = gaussianPDFReal 0 1 (x 0)`, smooth globally Lipschitz velocity `v t x = x`, and flow
`Φ t x₀ = exp t • x₀`:
1. `Φ 0 = id`, `v` is jointly continuous and uniformly `1`-Lipschitz, and `Φ` solves the neural ODE
   `d/dt Φ(t, x₀) = v(t, Φ(t, x₀))`.
2. `velocityDiv v t x = 1` everywhere.
3. For every `s ∈ [0, 1]`, the pushforward of `volume.withDensity (ofReal ∘ ν₀)` under `Φ s` has
   density `p s y = gaussianPDFReal 0 (Real.toNNReal (exp (2 * s))) (y 0)`.
4. Along `t ↦ Φ t 0`, both `hasDerivWithinAt_log_pushforward_density_flow` and
   `log_pushforward_density_flow_one` hold, giving
   `log (p 1 (Φ 1 0)) = log (ν₀ 0) - ∫₀¹ velocityDiv v t (Φ t 0) dt`.
5. The printed `+` formula fails:
   `log (p 1 (Φ 1 0)) ≠ log (ν₀ 0) + ∫₀¹ velocityDiv v t (Φ t 0) dt`. -/
theorem counterexample_backward_likelihood_plus_sign :
    let v : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ x
    let Φ : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t x ↦ Real.exp t • x
    let ν₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ gaussianPDFReal 0 1 (x 0)
    let p : ℝ → (Fin 1 → ℝ) → ℝ := fun s x ↦
      gaussianPDFReal 0 (Real.toNNReal (Real.exp (2 * s))) (x 0)
    Φ 0 = id ∧
    Continuous (uncurry v) ∧
    (∀ t, LipschitzWith 1 (v t)) ∧
    (∀ t x₀, HasDerivAt (fun s ↦ Φ s x₀) (v t (Φ t x₀)) t) ∧
    (∀ t x, velocityDiv v t x = 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map (Φ s) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (p s y))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Real.log (p s (Φ s 0)))
        (-velocityDiv v t (Φ t 0)) (Icc (0 : ℝ) 1) t) ∧
    Real.log (p 1 (Φ 1 0)) = Real.log (ν₀ 0) - ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t 0) ∧
    Real.log (p 1 (Φ 1 0)) ≠ Real.log (ν₀ 0) + ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t 0) := by
  intro v Φ ν₀ p
  let Φinv : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t x ↦ Real.exp (-t) • x
  have hΦ0 : Φ 0 = id := by ext t i; simp [Φ]
  have hv_cont : Continuous (uncurry v) := continuous_snd
  have hv_lip : ∀ t, LipschitzWith 1 (v t) := fun _ ↦ LipschitzWith.id
  have hΦ_ode : ∀ t x₀, HasDerivAt (fun s ↦ Φ s x₀) (v t (Φ t x₀)) t := fun t x₀ ↦ by
    simpa [Φ, v] using (Real.hasDerivAt_exp t).smul_const x₀
  have hfderiv_v : ∀ t x, fderiv ℝ (v t) x = ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := fun _ x ↦
    fderiv_id (x := x)
  have hdiv : ∀ t x, velocityDiv v t x = 1 := fun t x ↦ by
    rw [velocityDiv_apply, hfderiv_v t x]
    change LinearMap.trace ℝ (Fin 1 → ℝ) LinearMap.id = 1
    simp
  have hΦ_c2 : ContDiff ℝ 2 (uncurry Φ) :=
    (Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd
  have hv_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (v s) (Φ s 0) :=
    fun _ _ ↦ differentiableAt_id
  have hA_cont : ContinuousOn
      (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t 0) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)))
      (Icc (0 : ℝ) 1) := by
    have hconst :
        (fun t ↦ LinearMap.toMatrix' (fderiv ℝ (v t) (Φ t 0) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) =
          fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      funext t
      ext i j
      rw [hfderiv_v t (Φ t 0)]
      simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    rw [hconst]
    exact continuousOn_const
  have hleft : ∀ s, LeftInverse (Φinv s) (Φ s) := fun s x ↦ by
    simp [Φinv, Φ, smul_smul, ← Real.exp_add]
  have hright : ∀ s, RightInverse (Φinv s) (Φ s) := fun s x ↦ by
    simp [Φinv, Φ, smul_smul, ← Real.exp_add]
  have hΦinv_diff : ∀ s, Differentiable ℝ (Φinv s) := fun s ↦
    (differentiable_const (Real.exp (-s))).smul differentiable_id
  have hΦ_fderiv : ∀ s x, fderiv ℝ (Φ s) x = Real.exp s • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
    fun s x ↦ by
      have h : HasFDerivAt (fun z : Fin 1 → ℝ ↦ Real.exp s • z)
          (Real.exp s • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) x :=
        (hasFDerivAt_id x).const_smul (Real.exp s)
      exact h.fderiv
  have hdet_Φ : ∀ s x, (fderiv ℝ (Φ s) x).det = Real.exp s := fun s x ↦ by
    rw [hΦ_fderiv s x]
    change LinearMap.det (Real.exp s • (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) =
      Real.exp s
    simp
  have hpush : ∀ s ∈ Icc (0 : ℝ) 1,
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ν₀ x))).map (Φ s) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (p s y)) := fun s _ ↦ by
    have hdiff : ∀ x, DifferentiableAt ℝ (Φ s) x :=
      fun x ↦ ((differentiableAt_const (Real.exp s)).smul differentiableAt_id)
    have hdet_ne : ∀ x, (fderiv ℝ (Φ s) x).det ≠ 0 := fun x ↦ by
      rw [hdet_Φ s x]; exact (Real.exp_pos s).ne'
    rw [pushforward_density_flow_eq (hleft s) (hright s) hdiff hdet_ne ν₀]
    congr 1
    ext y
    rw [hdet_Φ s (Φinv s y), abs_of_pos (Real.exp_pos s)]
    congr 1
    have hcoe : ((Real.toNNReal (Real.exp (2 * s)) : ℝ≥0) : ℝ) = Real.exp (2 * s) :=
      Real.coe_toNNReal _ (Real.exp_pos (2 * s)).le
    simp only [ν₀, p, Φinv, Pi.smul_apply, smul_eq_mul, gaussianPDFReal_def, sub_zero,
      NNReal.coe_one, hcoe, mul_one]
    have hsqrt :
        Real.sqrt (2 * Real.pi * Real.exp (2 * s)) = Real.sqrt (2 * Real.pi) * Real.exp s := by
      rw [Real.sqrt_mul (by positivity),
        show Real.exp (2 * s) = Real.exp s * Real.exp s by rw [← Real.exp_add]; ring_nf,
        Real.sqrt_mul_self (Real.exp_pos s).le]
    have hexp_sq :
        -((Real.exp (-s) * y 0) ^ 2) / 2 = -(y 0 ^ 2) / (2 * Real.exp (2 * s)) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-s) = -(2 * s) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos (2 * s)).ne']
    rw [hsqrt, hexp_sq, mul_inv]
    ring
  have hν₀_cont : Continuous ν₀ := by
    have hfun : ν₀ = fun x ↦
        (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x 0 - 0) ^ 2 / (2 * 1)) := by
      ext x; simp [ν₀, gaussianPDFReal_def]
    rw [hfun]
    fun_prop
  have hν₀_nn : ∀ x, 0 ≤ ν₀ x := fun x ↦ gaussianPDFReal_nonneg 0 1 (x 0)
  have hν₀_pos : 0 < ν₀ 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hp_cont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (p s) := fun s _ ↦ by
    have hfun : p s = fun x ↦
        (Real.sqrt (2 * Real.pi * (Real.toNNReal (Real.exp (2 * s)) : ℝ)))⁻¹ *
          Real.exp (-(x 0 - 0) ^ 2 / (2 * (Real.toNNReal (Real.exp (2 * s)) : ℝ))) := by
      ext x; simp [p, gaussianPDFReal_def]
    rw [hfun]
    fun_prop
  have hp_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ p s y := fun s _ y ↦
    gaussianPDFReal_nonneg 0 _ (y 0)
  have hicov : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Real.log (p s (Φ s 0)))
        (-velocityDiv v t (Φ t 0)) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ hasDerivWithinAt_log_pushforward_density_flow hΦ0 hΦ_c2
      (fun s _ x ↦ hΦ_ode s x) hv_diff hA_cont (fun s _ ↦ hleft s) (fun s _ ↦ hright s)
      (fun s _ ↦ hΦinv_diff s) hν₀_cont hν₀_nn hν₀_pos hp_cont hp_nn hpush ht
  have hlog : Real.log (p 1 (Φ 1 0)) =
      Real.log (ν₀ 0) - ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t 0) :=
    log_pushforward_density_flow_one hΦ0 hΦ_c2 (fun s _ x ↦ hΦ_ode s x) hv_diff hA_cont
      (hleft 1) (hright 1) (hΦinv_diff 1) hν₀_cont hν₀_nn hν₀_pos
      (hp_cont 1 (right_mem_Icc.2 zero_le_one)) (hp_nn 1 (right_mem_Icc.2 zero_le_one))
      (hpush 1 (right_mem_Icc.2 zero_le_one))
  have hint : ∫ t in (0 : ℝ)..1, velocityDiv v t (Φ t 0) = 1 := by
    simp_rw [hdiv]
    simp
  refine ⟨hΦ0, hv_cont, hv_lip, hΦ_ode, hdiv, hpush, hicov, hlog, ?_⟩
  rw [hlog, hint]
  linarith

end InstantaneousChangeOfVariables

end Papers.arxiv_2610_02377
