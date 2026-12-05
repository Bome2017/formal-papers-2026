module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_07665.GuidedFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module

/-!
# The Guided Fitted Step and Finite Crossover Residual Tax

Formalizes the gauge-rectified derivation, first-order consistency, universal coordinate sign
preservation, terminal-regime exactness, scalar coefficient uniqueness, and finite crossover
residual-amplification tax for the guided fitted step of Shiheng Zhang, *Guidance Breaks the
Fitted Operator: A Terminal-Fitted Repair for Classifier-Free Guidance* (`arXiv:2607.07665v1`).

## Main declarations

* `Papers.arxiv_2607_07665.hasDerivAt_gauge_rectified`, `gauge_scalar_transport_eq_rpow`,
  `gauge_pure_discriminative_eq_guidedFittedStep`, `gauge_transport_eq_guidedFittedStep`:
  rectification of the anomalous exponent $1 + w$ to exponent $1$ under the gauge
  $\tilde{\xi} = \sigma^{-w} \xi$ and discrete transport back to `guidedFittedStep`.
* `Papers.arxiv_2607_07665.fitted_coeff_sub_cfg_coeff_isBigO`,
  `tendsto_guidedFittedStep_slope`, `guidedFittedStep_sub_cfgFrozenStep_isBigO`,
  `guidedFittedStep_zero_weight`: third-order Taylor remainder between fitted and frozen
  guidance coefficients, first-order consistency with `guidedVelocity`, $O(h^2)$ step agreement
  with `cfgFrozenStep`, and exact collapse to `ddimStep` at $w = 0$.
* `Papers.arxiv_2607_07665.fittedCoordFactor_eq_pos_sum`, `fittedCoordFactor_pos`,
  `inner_guidedFittedStep_pos_iff`, `inner_guidedFittedStep_neg_iff`,
  `fittedCoordFactor_shared_normal`, `fittedCoordFactor_pure_discriminative`,
  `fittedCoordFactor_tangential`, `tendsto_guidedFittedStep_one_jump`: positive 3-term
  decomposition, coordinate sign preservation on `IsCommutingClassMarginalPair`, exactness on
  all three terminal regimes, and model-free one-jump limit $D_{\mathrm c}$ as $r \to 0^+$.
* `Papers.arxiv_2607_07665.scalarGuidedStep_shared_normal`, `scalarGuidedStep_tangential`,
  `scalarGuidedStep_pure_discriminative`, `unique_scalar_terminal_coeff`: uniqueness of the
  scalar guidance coefficient $\alpha(r, w) = r^{1+w} - r$ from pure discriminative terminal
  exactness.
* `Papers.arxiv_2607_07665.fitted_discriminative_one_step_residual_ratio`,
  `fitted_discriminative_prefix_residual_le`, `fitted_discriminative_residualAmplification_le`:
  exact one-step guided residual ratio and $(1 + w)$ prefix residual-amplification bound across
  any decreasing mesh on a discriminative Gaussian coordinate.

## Source correspondence

* `guided_sections_2_3.tex:375-378`: `hasDerivAt_gauge_rectified`,
  `gauge_scalar_transport_eq_rpow`, `gauge_pure_discriminative_eq_guidedFittedStep`,
  `gauge_transport_eq_guidedFittedStep`.
* `guided_sections_2_3.tex:406-419` (`prop:gconsist`) and `sections/99_appendix.tex:18-20`:
  `fitted_coeff_sub_cfg_coeff_isBigO`, `tendsto_guidedFittedStep_slope`,
  `guidedFittedStep_sub_cfgFrozenStep_isBigO`, `guidedFittedStep_zero_weight`.
* `guided_sections_2_3.tex:421-448` (`prop:gfit-sign`, `eq:gfit-decomp`) and
  `sections/99_appendix.tex:22-24`: `fittedCoordFactor_eq_pos_sum`, `fittedCoordFactor_pos`,
  `fittedCoordFactor_residualFactor_pos`, `inner_guidedFittedStep_pos_iff`,
  `inner_guidedFittedStep_neg_iff`, `fittedCoordFactor_shared_normal`,
  `fittedCoordFactor_pure_discriminative`, `fittedCoordFactor_tangential`,
  `tendsto_guidedFittedStep_one_jump`, `tendsto_guidedFittedStep_one_jump_of_nonneg`.
* `guided_sections_2_3.tex:450-473` (`lem:g2-unique`) and `sections/99_appendix.tex:26-28`:
  `scalarGuidedStep_same_denoiser`, `scalarGuidedStep_shared_normal`,
  `scalarGuidedStep_tangential`, `scalarGuidedStep_pure_discriminative`,
  `scalarGuidedStep_pure_discriminative_eq_iff`, `unique_scalar_terminal_coeff`.
* `guided_sections_2_3.tex:475-528` (`prop:g2-crossover-tax`, `eq:g2-crossover-ratio`,
  `eq:g2-finite-tax`) and `sections/99_appendix.tex:30-32`:
  `guidedFittedStep_discriminative_coord`,
  `guidedVelocity_discriminative_coord`, `fitted_discriminative_trajectory_ne_zero`,
  `fitted_discriminative_one_step_residual_ratio`, `fitted_discriminative_prefix_residual_le`,
  `fitted_discriminative_residualAmplification_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

open Filter Topology Asymptotics
open scoped InnerProductSpace Matrix

/-! ### Gauge rectification of the anomalous terminal exponent -/

/-- Under the power-law gauge transformation $\tilde{\xi}(\sigma) = \sigma^{-w} \xi(\sigma)$ for
$\sigma > 0$, any trajectory satisfying the pure-discriminative guided ODE
$\xi'(\sigma) = (1 + w)\xi(\sigma)/\sigma$ satisfies the exponent-$1$ ODE
$\tilde{\xi}'(\sigma) = \tilde{\xi}(\sigma)/\sigma$. -/
theorem hasDerivAt_gauge_rectified {ξ : ℝ → ℝ} {w σ : ℝ} (hσ : 0 < σ)
    (hξ : HasDerivAt ξ ((1 + w) * (ξ σ / σ)) σ) :
    HasDerivAt (fun s ↦ s ^ (-w) * ξ s) ((σ ^ (-w) * ξ σ) / σ) σ := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-w)) (-w * σ ^ (-w - 1)) σ := by
    simpa using Real.hasDerivAt_rpow_const (p := -w) (Or.inl hσ.ne')
  convert hrpow.mul hξ using 1
  have hsub : σ ^ (-w - 1) = σ ^ (-w) / σ := by
    rw [sub_eq_add_neg, Real.rpow_add hσ, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hsub]; ring

/-- Scalar gauge-transport identity: pushing $\xi_n$ to $\tilde{\xi}_n = \sigma_n^{-w} \xi_n$,
applying the exponent-$1$ contraction ratio $\sigma_{n+1}/\sigma_n$, and pulling back via
$\sigma_{n+1}^w$ yields the exact $(\sigma_{n+1}/\sigma_n)^{1+w}$ factor. -/
theorem gauge_scalar_transport_eq_rpow {σn σn1 : ℝ} (hσn : 0 < σn) (hσn1 : 0 < σn1)
    (w ξn : ℝ) :
    σn1 ^ w * ((σn1 / σn) * (σn ^ (-w) * ξn)) = (σn1 / σn) ^ (1 + w) * ξn := by
  have hr : 0 < σn1 / σn := div_pos hσn1 hσn
  have hσnw : σn ^ w ≠ 0 := (Real.rpow_pos_of_pos hσn w).ne'
  rw [Real.rpow_add hr, Real.rpow_one, Real.div_rpow hσn1.le hσn.le, Real.rpow_neg hσn.le]
  field_simp [hσnw]

/-- On a pure discriminative coordinate ($D_{\mathrm c} = 0$, $D_{\mathrm u} = \xi_n$),
transporting the $\sigma$-clock Euler update through the $\sigma^{-w}$ gauge coincides with
`guidedFittedStep`. -/
theorem gauge_pure_discriminative_eq_guidedFittedStep {σn σn1 : ℝ} (hσn : 0 < σn)
    (hσn1 : 0 < σn1) (w ξn : ℝ) :
    σn1 ^ w * ((σn1 / σn) * (σn ^ (-w) * ξn)) =
      guidedFittedStep w (σn1 / σn) ξn 0 ξn := by
  rw [gauge_scalar_transport_eq_rpow hσn hσn1, guidedFittedStep_eq]
  simp only [smul_eq_mul]; ring

/-- Whole-state gauge-transport identity: evolving $x_n - D_{\mathrm u}$ with the unguided ratio
$\sigma_{n+1}/\sigma_n$ and transporting the guidance displacement $D_{\mathrm u} - D_{\mathrm c}$
through the $\sigma^{-w}$ gauge yields `guidedFittedStep` on the full vector state. -/
theorem gauge_transport_eq_guidedFittedStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σn σn1 : ℝ} (hσn : 0 < σn) (hσn1 : 0 < σn1) (w : ℝ) (xn Dc Du : E) :
    Dc + (σn1 / σn) • (xn - Du) + (σn1 ^ w * ((σn1 / σn) * σn ^ (-w))) • (Du - Dc) =
      guidedFittedStep w (σn1 / σn) xn Dc Du := by
  have hcoeff : σn1 ^ w * ((σn1 / σn) * σn ^ (-w)) = (σn1 / σn) ^ (1 + w) := by
    simpa using gauge_scalar_transport_eq_rpow hσn hσn1 w 1
  rw [hcoeff, guidedFittedStep_eq]; module

/-! ### Asymptotic consistency and DDIM recovery -/

private theorem exp_linear_sub_quad_isBigO_cube (c : ℝ) :
    (fun h : ℝ ↦ Real.exp (c * h) - (1 + c * h + (c * h) ^ 2 / 2)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
  have hbase := Real.exp_sub_sum_range_isBigO_pow 3
  have htend : Tendsto (fun h : ℝ ↦ c * h) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hcomp := hbase.comp_tendsto htend
  have hsum : ∀ x : ℝ, (∑ i ∈ Finset.range 3, x ^ i / (Nat.factorial i : ℝ)) =
      1 + x + x ^ 2 / 2 := fun x ↦ by simp [Finset.sum_range_succ, Nat.factorial]
  have hcomp' : (fun h : ℝ ↦ Real.exp (c * h) - (1 + c * h + (c * h) ^ 2 / 2)) =O[𝓝 0]
      (fun h : ℝ ↦ (c * h) ^ 3) := by
    simpa [Function.comp_def, hsum] using hcomp
  have hpow : (fun h : ℝ ↦ (c * h) ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    have heq : (fun h : ℝ ↦ (c * h) ^ 3) = fun h : ℝ ↦ c ^ 3 * h ^ 3 := by ext h; ring
    rw [heq]
    exact (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left (c ^ 3)
  exact hcomp'.trans hpow

/-- Third-order Taylor asymptotic expansion comparing the fitted guidance coefficient
$\mathrm{e}^{-(1+w)h} - \mathrm{e}^{-h}$ against the frozen DDIM+CFG guidance coefficient
$w(\mathrm{e}^{-h} - 1)$ as $h \to 0$. -/
theorem fitted_coeff_sub_cfg_coeff_isBigO (w : ℝ) :
    (fun h : ℝ ↦ (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) -
        (w * (Real.exp (-h) - 1) + 1 / 2 * w * (w + 1) * h ^ 2)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
  have h1 := exp_linear_sub_quad_isBigO_cube (-(1 + w))
  have h2 := (exp_linear_sub_quad_isBigO_cube (-1)).const_mul_left (1 + w)
  refine (h1.sub h2).congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hexp : Real.exp (-h) ^ (1 + w) = Real.exp (-(1 + w) * h) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hexp1 : Real.exp (-1 * h) = Real.exp (-h) := by congr 1; ring
  rw [hexp, hexp1]; ring

private theorem fitted_coeff_sub_cfg_coeff_isBigO_sq (w : ℝ) :
    (fun h : ℝ ↦ (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) - w * (Real.exp (-h) - 1)) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
  have hcube : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    have hlt : |h| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using hh)
    simp only [Real.norm_eq_abs, abs_pow, one_mul]
    nlinarith [sq_nonneg |h|]
  have hrem := (fitted_coeff_sub_cfg_coeff_isBigO w).trans hcube
  have hquad : (fun h : ℝ ↦ 1 / 2 * w * (w + 1) * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (1 / 2 * w * (w + 1))
  refine (hrem.add hquad).congr' (Eventually.of_forall fun h ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; ring

/-- The guided fitted step and the frozen DDIM+CFG step agree to $O(h^2)$ as the log-step $h \to 0$
for any positive noise scale $\sigma_n > 0$. -/
theorem guidedFittedStep_sub_cfgFrozenStep_isBigO {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σn : ℝ} (hσ : 0 < σn) (w : ℝ) (xn Dc Du : E) :
    (fun h : ℝ ↦ guidedFittedStep w (Real.exp (-h)) xn Dc Du -
        cfgFrozenStep w σn (Real.exp (-h) * σn) xn Dc Du) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (fitted_coeff_sub_cfg_coeff_isBigO_sq w)
  rw [isBigO_iff]
  refine ⟨C * ‖Du - Dc‖, ?_⟩
  filter_upwards [hC] with h hh
  have hdiv : Real.exp (-h) * σn / σn = Real.exp (-h) := mul_div_cancel_right₀ _ hσ.ne'
  have heq : guidedFittedStep w (Real.exp (-h)) xn Dc Du -
      cfgFrozenStep w σn (Real.exp (-h) * σn) xn Dc Du =
      ((Real.exp (-h) ^ (1 + w) - Real.exp (-h)) - w * (Real.exp (-h) - 1)) • (Du - Dc) := by
    rw [guidedFittedStep_eq, cfgFrozenStep_eq_denoiser hσ.ne', hdiv]; module
  rw [heq, norm_smul]
  calc
    ‖(Real.exp (-h) ^ (1 + w) - Real.exp (-h)) - w * (Real.exp (-h) - 1)‖ * ‖Du - Dc‖ ≤
        (C * ‖h ^ 2‖) * ‖Du - Dc‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = C * ‖Du - Dc‖ * ‖h ^ 2‖ := by ring

/-- First-order consistency of `guidedFittedStep` with the continuous guided flow: as the log-step
$h \to 0$ ($h \ne 0$), the $\sigma$-clock finite-difference quotient converges to
`guidedVelocity w σn xn Dc Du`. -/
theorem tendsto_guidedFittedStep_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σn : ℝ} (hσ : 0 < σn) (w : ℝ) (xn Dc Du : E) :
    Tendsto
      (fun h : ℝ ↦ (Real.exp (-h) * σn - σn)⁻¹ •
        (guidedFittedStep w (Real.exp (-h)) xn Dc Du - xn))
      (𝓝[≠] 0) (𝓝 (guidedVelocity w σn xn Dc Du)) := by
  have hd1 : HasDerivAt (fun h : ℝ ↦ Real.exp (-(1 + w) * h)) (-(1 + w)) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ -(1 + w) * h) (-(1 + w)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 + w))
    simpa using hlin.exp
  have hd2 : HasDerivAt (fun h : ℝ ↦ Real.exp (-h)) (-1) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ -h) (-1) 0 := by
      have hm : HasDerivAt (fun h : ℝ ↦ -1 * h) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1)
      convert hm using 1
      ext t; ring
    simpa using hlin.exp
  have hsl1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-(1 + w) * h) - Real.exp (-h)))
      (𝓝[≠] 0) (𝓝 (-w)) := by
    have hs := (hd1.sub hd2).tendsto_slope_zero
    have hval : -(1 + w) - -1 = -w := by ring
    simpa [smul_eq_mul, hval] using hs
  have hsl2 : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-h) - 1)) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [smul_eq_mul] using hd2.tendsto_slope_zero
  have hquot : Tendsto
      (fun h : ℝ ↦ (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) / (Real.exp (-h) - 1))
      (𝓝[≠] 0) (𝓝 w) := by
    have hdiv := hsl1.div hsl2 (by norm_num)
    have hw : (-w) / (-1 : ℝ) = w := by ring
    rw [hw] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hexp : Real.exp (-h) ^ (1 + w) = Real.exp (-(1 + w) * h) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [Pi.div_apply, hexp, mul_div_mul_left _ _ (inv_ne_zero hh)]
  have hvec : Tendsto
      (fun h : ℝ ↦ normalizedResidual σn xn Dc +
        ((Real.exp (-h) ^ (1 + w) - Real.exp (-h)) / (Real.exp (-h) - 1)) •
          guidanceDirection σn Dc Du)
      (𝓝[≠] 0) (𝓝 (guidedVelocity w σn xn Dc Du)) := by
    rw [guidedVelocity_eq_add_guidanceDirection]
    exact tendsto_const_nhds.add (hquot.smul tendsto_const_nhds)
  refine hvec.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hexp_ne : Real.exp (-h) - 1 ≠ 0 := by
    intro heq
    have h0 := congrArg Real.log (sub_eq_zero.mp heq)
    rw [Real.log_exp, Real.log_one] at h0
    exact hh (by linarith)
  rw [guidedFittedStep_eq, normalizedResidual_eq, guidanceDirection_eq]
  have hsub : Dc + Real.exp (-h) • (xn - Dc) + (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) •
      (Du - Dc) - xn =
      (Real.exp (-h) - 1) • (xn - Dc) + (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) • (Du - Dc) := by
    module
  rw [hsub, smul_add, smul_smul, smul_smul, smul_smul]
  have hfac : Real.exp (-h) * σn - σn = (Real.exp (-h) - 1) * σn := by ring
  have hc1 : (Real.exp (-h) * σn - σn)⁻¹ * (Real.exp (-h) - 1) = σn⁻¹ := by
    rw [hfac]; field_simp [hexp_ne, hσ.ne']
  have hc2 : (Real.exp (-h) * σn - σn)⁻¹ * (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) =
      (Real.exp (-h) ^ (1 + w) - Real.exp (-h)) / (Real.exp (-h) - 1) * σn⁻¹ := by
    rw [hfac]; field_simp [hexp_ne, hσ.ne']
  rw [hc1, hc2]

/-- At zero guidance weight $w = 0$, both the fitted and frozen guidance coefficients vanish and
`guidedFittedStep` collapses identically to unguided `ddimStep`. -/
@[simp]
theorem guidedFittedStep_zero_weight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : ℝ) (xn Dc Du : E) :
    guidedFittedStep 0 r xn Dc Du = ddimStep r xn Dc := by
  rw [guidedFittedStep_eq, ddimStep_eq, add_zero, Real.rpow_one, sub_self, zero_smul, add_zero]

/-! ### Positive decomposition, universal sign preservation, terminal regimes, and one-jump limit -/

/-- Three-term nonnegative decomposition of the fitted coordinate factor:
$G_{\mathrm{fit}} = (1 - A) + r B + r^{1+w}(A - B)$. -/
theorem fittedCoordFactor_eq_pos_sum (A B w r : ℝ) :
    fittedCoordFactor A B w r = (1 - A) + r * B + r ^ (1 + w) * (A - B) := by
  rw [fittedCoordFactor_eq]; ring

/-- For any ordered residual factors $0 \le B \le A \le 1$, positive noise ratio $r > 0$, and real
guidance weight $w$, all three summands $(1 - A)$, $r B$, and $r^{1+w}(A - B)$ are nonnegative and
`fittedCoordFactor A B w r` is strictly positive. -/
theorem fittedCoordFactor_pos {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hA : A ≤ 1)
    {r : ℝ} (hr : 0 < r) (w : ℝ) :
    0 < fittedCoordFactor A B w r := by
  rw [fittedCoordFactor_eq_pos_sum]
  have h1 : 0 ≤ 1 - A := sub_nonneg.mpr hA
  have h2 : 0 ≤ r * B := mul_nonneg hr.le hB
  have hrw : 0 < r ^ (1 + w) := Real.rpow_pos_of_pos hr (1 + w)
  have h3 : 0 ≤ r ^ (1 + w) * (A - B) := mul_nonneg hrw.le (sub_nonneg.mpr hBA)
  by_cases hA1 : A < 1
  · linarith
  · have hAeq : A = 1 := le_antisymm hA (not_lt.mp hA1)
    by_cases hB0 : 0 < B
    · linarith [mul_pos hr hB0]
    · have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB
      subst hAeq hBeq; linarith

/-- On any eigen-coordinate with variances $0 \le a \le b$, positive step ratio $r > 0$, and
arbitrary guidance weight $w$, the fitted coordinate contraction factor is strictly positive. -/
theorem fittedCoordFactor_residualFactor_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (σn : ℝ) {r : ℝ} (hr : 0 < r) (w : ℝ) :
    0 < fittedCoordFactor (residualFactor a σn) (residualFactor b σn) w r :=
  fittedCoordFactor_pos (residualFactor_nonneg (le_trans ha hab) σn)
    (residualFactor_antitone_var ha hab σn) (residualFactor_le_one ha σn) hr w

/-- Coordinate positive-sign preservation for `guidedFittedStep` on any commuting class--marginal
Gaussian pair: positive eigen-coordinates remain strictly positive for every $r > 0$ and $w$. -/
theorem inner_guidedFittedStep_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cc Cu : Matrix ι ι ℝ} (h : IsCommutingClassMarginalPair Cc Cu)
    {σn r : ℝ} (hσ : 0 < σn) (hr : 0 < r) (w : ℝ)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    0 < ⟪e i, guidedFittedStep w r x (gaussianDenoiser Cc σn x) (gaussianDenoiser Cu σn x)⟫_ℝ ↔
      0 < ⟪e i, x⟫_ℝ := by
  have hab : ∀ j, 0 ≤ a j ∧ a j ≤ b j := fun j ↦
    h.eigenvalue_bounds_of_eigenvector (e.orthonormal.ne_zero j) (hec j) (heu j)
  rw [inner_guidedFittedStep_gaussianDenoiser h.posSemidef_class h.posSemidef_marginal hσ.ne'
    e a b hec heu (fun j ↦ (hab j).1) (fun j ↦ le_trans (hab j).1 (hab j).2) w r x i]
  exact mul_pos_iff_of_pos_left
    (fittedCoordFactor_residualFactor_pos (hab i).1 (hab i).2 σn hr w)

/-- Coordinate negative-sign preservation for `guidedFittedStep` on any commuting class--marginal
Gaussian pair: negative eigen-coordinates remain strictly negative for every $r > 0$ and $w$. -/
theorem inner_guidedFittedStep_neg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cc Cu : Matrix ι ι ℝ} (h : IsCommutingClassMarginalPair Cc Cu)
    {σn r : ℝ} (hσ : 0 < σn) (hr : 0 < r) (w : ℝ)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, guidedFittedStep w r x (gaussianDenoiser Cc σn x) (gaussianDenoiser Cu σn x)⟫_ℝ < 0 ↔
      ⟪e i, x⟫_ℝ < 0 := by
  have hab : ∀ j, 0 ≤ a j ∧ a j ≤ b j := fun j ↦
    h.eigenvalue_bounds_of_eigenvector (e.orthonormal.ne_zero j) (hec j) (heu j)
  rw [inner_guidedFittedStep_gaussianDenoiser h.posSemidef_class h.posSemidef_marginal hσ.ne'
    e a b hec heu (fun j ↦ (hab j).1) (fun j ↦ le_trans (hab j).1 (hab j).2) w r x i]
  have hc := fittedCoordFactor_residualFactor_pos (hab i).1 (hab i).2 σn hr w
  constructor <;> intro hx <;> nlinarith

/-- Terminal-regime exactness on shared normal directions ($A = B = 1$): $G_{\mathrm{fit}} = r$. -/
@[simp]
theorem fittedCoordFactor_shared_normal (w r : ℝ) :
    fittedCoordFactor 1 1 w r = r := by
  rw [fittedCoordFactor_eq_pos_sum]; ring

/-- Terminal-regime exactness on pure discriminative normal directions ($A = 1$, $B = 0$):
$G_{\mathrm{fit}} = r^{1+w}$. -/
@[simp]
theorem fittedCoordFactor_pure_discriminative (w r : ℝ) :
    fittedCoordFactor 1 0 w r = r ^ (1 + w) := by
  rw [fittedCoordFactor_eq_pos_sum]; ring

/-- Terminal-regime exactness on frozen tangential directions ($A = B = 0$):
$G_{\mathrm{fit}} = 1$. -/
@[simp]
theorem fittedCoordFactor_tangential (w r : ℝ) :
    fittedCoordFactor 0 0 w r = 1 := by
  rw [fittedCoordFactor_eq_pos_sum]; ring

/-- Model-free one-jump terminal limit: for any $w > -1$, as the noise ratio $r \to 0^+$,
`guidedFittedStep w r xn Dc Du` converges to the conditional denoiser $D_{\mathrm c}$. -/
theorem tendsto_guidedFittedStep_one_jump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ} (hw : -1 < w) (xn Dc Du : E) :
    Tendsto (fun r : ℝ ↦ guidedFittedStep w r xn Dc Du) (𝓝[>] 0) (𝓝 Dc) := by
  have h1w : 0 < 1 + w := by linarith
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ (1 + w)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (1 + w) (Or.inr h1w.le)).tendsto
    rw [Real.zero_rpow h1w.ne'] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
  have hlim : Tendsto
      (fun r : ℝ ↦ Dc + r • (xn - Dc) + (r ^ (1 + w) - r) • (Du - Dc))
      (𝓝[>] 0) (𝓝 (Dc + (0 : ℝ) • (xn - Dc) + ((0 : ℝ) - 0) • (Du - Dc))) :=
    (tendsto_const_nhds.add (hid.smul tendsto_const_nhds)).add
      ((hrpow.sub hid).smul tendsto_const_nhds)
  simp only [zero_smul, sub_self, add_zero] at hlim
  exact hlim.congr fun r ↦ (guidedFittedStep_eq w r xn Dc Du).symm

/-- Model-free one-jump terminal limit for nonnegative guidance weights $w \ge 0$: as $r \to 0^+$,
`guidedFittedStep w r xn Dc Du` converges to $D_{\mathrm c}$. -/
theorem tendsto_guidedFittedStep_one_jump_of_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ} (hw : 0 ≤ w) (xn Dc Du : E) :
    Tendsto (fun r : ℝ ↦ guidedFittedStep w r xn Dc Du) (𝓝[>] 0) (𝓝 Dc) :=
  tendsto_guidedFittedStep_one_jump (by linarith) xn Dc Du

/-! ### Uniqueness of the scalar guidance coefficient -/

/-- Whenever unconditional and conditional denoisers agree ($D_{\mathrm u} = D_{\mathrm c}$), every
scalar coefficient update `scalarGuidedStep` reduces to unguided `ddimStep` independently of
$\alpha$. -/
theorem scalarGuidedStep_same_denoiser {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α r : ℝ) (xn D : E) :
    scalarGuidedStep α r xn D D = ddimStep r xn D := by
  rw [scalarGuidedStep_eq, ddimStep_eq, sub_self, smul_zero, add_zero]

/-- On the shared-normal terminal regime ($D_{\mathrm c} = D_{\mathrm u} = 0$), every scalar
coefficient update contracts by $r$ independently of $\alpha$. -/
@[simp]
theorem scalarGuidedStep_shared_normal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α r : ℝ) (xn : E) :
    scalarGuidedStep α r xn 0 0 = r • xn := by
  rw [scalarGuidedStep_eq, sub_zero, zero_add, sub_self, smul_zero, add_zero]

/-- On the tangential terminal regime ($D_{\mathrm c} = D_{\mathrm u} = x_n$), every scalar
coefficient update fixes $x_n$ independently of $\alpha$ and $r$. -/
@[simp]
theorem scalarGuidedStep_tangential {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α r : ℝ) (xn : E) :
    scalarGuidedStep α r xn xn xn = xn := by
  rw [scalarGuidedStep_eq]; simp

/-- On a pure discriminative normal coordinate ($D_{\mathrm c} = 0$, $D_{\mathrm u} = \xi$), the
scalar coefficient update acts by multiplication by $r + \alpha$. -/
theorem scalarGuidedStep_pure_discriminative (α r ξ : ℝ) :
    scalarGuidedStep α r ξ 0 ξ = (r + α) * ξ := by
  rw [scalarGuidedStep_eq]; simp only [smul_eq_mul]; ring

/-- Pointwise uniqueness on a nonzero pure discriminative state $\xi \ne 0$: matching the exact
terminal contraction $r^{1+w} \xi$ uniquely pins $\alpha = r^{1+w} - r$. -/
theorem scalarGuidedStep_pure_discriminative_eq_iff {α r w ξ : ℝ} (hξ : ξ ≠ 0) :
    scalarGuidedStep α r ξ 0 ξ = r ^ (1 + w) * ξ ↔ α = r ^ (1 + w) - r := by
  rw [scalarGuidedStep_pure_discriminative, mul_eq_mul_right_iff]
  simp only [hξ, or_false]
  constructor <;> intro h <;> linarith

/-- Among all spectrum-blind scalar guidance updates, $\alpha = r^{1+w} - r$ is the unique
coefficient that matches the exact guided contraction on the pure discriminative terminal layer. -/
theorem unique_scalar_terminal_coeff (α r w : ℝ) :
    (∀ ξ : ℝ, scalarGuidedStep α r ξ 0 ξ = r ^ (1 + w) * ξ) ↔ α = r ^ (1 + w) - r := by
  constructor
  · exact fun h ↦ (scalarGuidedStep_pure_discriminative_eq_iff one_ne_zero).mp (h 1)
  · rintro rfl ξ; rw [scalarGuidedStep_pure_discriminative]; ring

/-! ### Finite crossover residual-amplification tax on discriminative coordinates -/

/-- On a discriminative coordinate ($D_{\mathrm c} = 0$, $D_{\mathrm u} = \text{scalarDenoiser}$),
`guidedFittedStep` multiplies the coordinate by `fittedCoordFactor 1 (residualFactor b σ) w r`. -/
theorem guidedFittedStep_discriminative_coord (b σ w r ξ : ℝ) :
    guidedFittedStep w r ξ 0 (scalarDenoiser b σ ξ) =
      fittedCoordFactor 1 (residualFactor b σ) w r * ξ := by
  rw [guidedFittedStep_eq, scalarDenoiser_eq, fittedCoordFactor_eq]
  simp only [smul_eq_mul]; ring

/-- Scalar guided velocity along a discriminative Gaussian coordinate ($a = 0$) at noise scale
$\sigma \ne 0$: $\eta_w(\xi, \sigma) = \mu_w(0, b, w, \sigma) (\xi / \sigma)$. -/
theorem guidedVelocity_discriminative_coord {σ : ℝ} (hσ : σ ≠ 0) (b w ξ : ℝ) :
    guidedVelocity w σ ξ 0 (scalarDenoiser b σ ξ) =
      guidedExponent 0 b w σ * (ξ / σ) := by
  rw [guidedVelocity_eq, normalizedResidual_eq, normalizedResidual_eq, scalarDenoiser_eq,
    guidedExponent_eq, residualFactor_zero_var hσ]
  simp only [smul_eq_mul]; ring

private theorem mesh_pos_and_strictAnti {K : ℕ} {σ : Fin (K + 1) → ℝ}
    (hdec : ∀ n : Fin K, σ n.succ < σ n.castSucc) (hlast : 0 < σ (Fin.last K)) :
    (∀ m : Fin (K + 1), 0 < σ m) ∧ StrictAnti σ := by
  have hanti : StrictAnti σ := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    have hind : ∀ t : ℕ, ∀ (ht : i.1 + t + 1 < K + 1), σ ⟨i.1 + t + 1, ht⟩ < σ i := by
      intro t ht
      induction t with
      | zero => convert hdec ⟨i.1, by omega⟩ using 2 <;> ext <;> simp
      | succ t ih => exact lt_trans (hdec ⟨i.1 + t + 1, by omega⟩) (ih (by omega))
    have hjeq : j = ⟨i.1 + d + 1, by omega⟩ := by ext; omega
    rw [hjeq]; exact hind d (by omega)
  refine ⟨fun m ↦ ?_, hanti⟩
  rcases eq_or_lt_of_le (Fin.le_last m) with rfl | hlt
  · exact hlast
  · exact lt_trans hlast (hanti hlt)

private theorem fittedCoordFactor_discriminative_eq {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (w : ℝ) :
    fittedCoordFactor 1 (residualFactor b σ) w r =
      r * ((1 - discriminativeShare b σ) + r ^ w * discriminativeShare b σ) := by
  have hden : b + σ ^ 2 ≠ 0 := (add_pos hb (sq_pos_of_pos hσ)).ne'
  rw [fittedCoordFactor_eq_pos_sum, discriminativeShare_eq_one_sub_residualFactor hden,
    Real.rpow_add hr, Real.rpow_one]; ring

private theorem discriminativeShare_bounds {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    0 ≤ discriminativeShare b σ ∧ discriminativeShare b σ ≤ 1 := by
  rw [discriminativeShare_eq]
  have hden : 0 < b + σ ^ 2 := add_pos hb (sq_pos_of_pos hσ)
  exact ⟨div_nonneg hb.le hden.le, (div_le_one hden).mpr (by linarith [sq_pos_of_pos hσ])⟩

private theorem guidedExponent_discriminative_bounds {b σ w : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hw : 0 ≤ w) :
    1 ≤ guidedExponent 0 b w σ ∧ guidedExponent 0 b w σ ≤ 1 + w := by
  rw [guidedExponent_discriminative_eq_share hb.le w hσ.ne']
  obtain ⟨hq0, hq1⟩ := discriminativeShare_bounds hb hσ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Along any strictly decreasing positive mesh on a discriminative coordinate ($a = 0 < b$), a
nonzero initial coordinate $\xi_0 \ne 0$ remains nonzero with nonzero guided velocity at every
mesh point under `guidedFittedStep`. -/
theorem fitted_discriminative_trajectory_ne_zero {K : ℕ} {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    {σ ξ : Fin (K + 1) → ℝ} (hdec : ∀ n : Fin K, σ n.succ < σ n.castSucc)
    (hlast : 0 < σ (Fin.last K)) (hξ0 : ξ 0 ≠ 0)
    (hstep : ∀ n : Fin K, ξ n.succ =
      fittedCoordFactor 1 (residualFactor b (σ n.castSucc)) w
        (σ n.succ / σ n.castSucc) * ξ n.castSucc)
    (m : Fin (K + 1)) :
    0 < σ m ∧ ξ m ≠ 0 ∧
      guidedVelocity w (σ m) (ξ m) 0 (scalarDenoiser b (σ m) (ξ m)) ≠ 0 := by
  obtain ⟨hpos, _⟩ := mesh_pos_and_strictAnti hdec hlast
  have hξ_ne : ∀ j : Fin (K + 1), ξ j ≠ 0 := by
    refine Fin.induction hξ0 fun n ih ↦ ?_
    rw [hstep n]
    have hr : 0 < σ n.succ / σ n.castSucc := div_pos (hpos n.succ) (hpos n.castSucc)
    exact mul_ne_zero (fittedCoordFactor_pos (residualFactor_nonneg hb.le _)
      (residualFactor_le_one hb.le _) le_rfl hr w).ne' ih
  refine ⟨hpos m, hξ_ne m, ?_⟩
  rw [guidedVelocity_discriminative_coord (hpos m).ne']
  have hμ := (guidedExponent_discriminative_bounds hb (hpos m) hw).1
  exact mul_ne_zero (by linarith) (div_ne_zero (hξ_ne m) (hpos m).ne')

/-- Exact one-step guided residual ratio for `guidedFittedStep` on a discriminative coordinate
($a = 0 < b$) across any strictly decreasing positive mesh:
$|\eta_w(\xi_{n+1}, \sigma_{n+1})| / |\eta_w(\xi_n, \sigma_n)| =
(\mu_{n+1} / \mu_n)[(1 - q_n) + r_n^w q_n]$. -/
theorem fitted_discriminative_one_step_residual_ratio {K : ℕ} {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    {σ ξ : Fin (K + 1) → ℝ} (hdec : ∀ n : Fin K, σ n.succ < σ n.castSucc)
    (hlast : 0 < σ (Fin.last K)) (hξ0 : ξ 0 ≠ 0)
    (hstep : ∀ n : Fin K, ξ n.succ =
      fittedCoordFactor 1 (residualFactor b (σ n.castSucc)) w
        (σ n.succ / σ n.castSucc) * ξ n.castSucc)
    (n : Fin K) :
    |guidedVelocity w (σ n.succ) (ξ n.succ) 0 (scalarDenoiser b (σ n.succ) (ξ n.succ))| /
        |guidedVelocity w (σ n.castSucc) (ξ n.castSucc) 0
          (scalarDenoiser b (σ n.castSucc) (ξ n.castSucc))| =
      (guidedExponent 0 b w (σ n.succ) / guidedExponent 0 b w (σ n.castSucc)) *
        ((1 - discriminativeShare b (σ n.castSucc)) +
          (σ n.succ / σ n.castSucc) ^ w * discriminativeShare b (σ n.castSucc)) := by
  obtain ⟨hσ_succ, _, _⟩ := fitted_discriminative_trajectory_ne_zero hb hw hdec hlast hξ0 hstep
    n.succ
  obtain ⟨hσ_curr, hξ_curr, _⟩ :=
    fitted_discriminative_trajectory_ne_zero hb hw hdec hlast hξ0 hstep n.castSucc
  set rn := σ n.succ / σ n.castSucc
  set qn := discriminativeShare b (σ n.castSucc)
  have hrn : 0 < rn := div_pos hσ_succ hσ_curr
  obtain ⟨hq0, hq1⟩ := discriminativeShare_bounds hb hσ_curr
  have hbrack_pos : 0 < (1 - qn) + rn ^ w * qn := by
    have hrw : 0 < rn ^ w := Real.rpow_pos_of_pos hrn w
    by_cases hq : qn < 1
    · linarith [mul_nonneg hrw.le hq0]
    · have hqeq : qn = 1 := le_antisymm hq1 (not_lt.mp hq)
      rw [hqeq]; linarith
  have hμ_succ : 0 < guidedExponent 0 b w (σ n.succ) := by
    linarith [(guidedExponent_discriminative_bounds hb hσ_succ hw).1]
  have hμ_curr : 0 < guidedExponent 0 b w (σ n.castSucc) := by
    linarith [(guidedExponent_discriminative_bounds hb hσ_curr hw).1]
  have hratio_coord : ξ n.succ / σ n.succ = ((1 - qn) + rn ^ w * qn) *
      (ξ n.castSucc / σ n.castSucc) := by
    rw [hstep n, fittedCoordFactor_discriminative_eq hb hσ_curr hrn w]
    have hσ_succ_eq : σ n.succ = rn * σ n.castSucc :=
      (div_mul_cancel₀ (σ n.succ) hσ_curr.ne').symm
    conv_lhs => rw [hσ_succ_eq]
    field_simp [hrn.ne', hσ_curr.ne']; ring
  rw [guidedVelocity_discriminative_coord hσ_succ.ne',
    guidedVelocity_discriminative_coord hσ_curr.ne', hratio_coord,
    abs_mul, abs_mul, abs_mul, abs_of_pos hμ_succ, abs_of_pos hμ_curr, abs_of_pos hbrack_pos]
  have habs_ne : |ξ n.castSucc / σ n.castSucc| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero hξ_curr hσ_curr.ne')
  field_simp [habs_ne, hμ_curr.ne']

/-- Prefix residual-amplification bound on a discriminative coordinate ($a = 0 < b$): across any
strictly decreasing positive mesh and guidance weight $w \ge 0$, every prefix satisfies
$|\eta_w(\xi_k, \sigma_k)| / |\eta_w(\xi_0, \sigma_0)| \le \mu_k / \mu_0 \le 1 + w$. -/
theorem fitted_discriminative_prefix_residual_le {K : ℕ} {b w : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    {σ ξ : Fin (K + 1) → ℝ} (hdec : ∀ n : Fin K, σ n.succ < σ n.castSucc)
    (hlast : 0 < σ (Fin.last K)) (hξ0 : ξ 0 ≠ 0)
    (hstep : ∀ n : Fin K, ξ n.succ =
      fittedCoordFactor 1 (residualFactor b (σ n.castSucc)) w
        (σ n.succ / σ n.castSucc) * ξ n.castSucc)
    (k : Fin (K + 1)) :
    |guidedVelocity w (σ k) (ξ k) 0 (scalarDenoiser b (σ k) (ξ k))| /
        |guidedVelocity w (σ 0) (ξ 0) 0 (scalarDenoiser b (σ 0) (ξ 0))| ≤
      guidedExponent 0 b w (σ k) / guidedExponent 0 b w (σ 0) ∧
      guidedExponent 0 b w (σ k) / guidedExponent 0 b w (σ 0) ≤ 1 + w := by
  obtain ⟨hpos, _⟩ := mesh_pos_and_strictAnti hdec hlast
  have hscaled_noninc : ∀ m : Fin (K + 1), |ξ m / σ m| ≤ |ξ 0 / σ 0| := by
    refine Fin.induction le_rfl fun n ih ↦ ?_
    have hrn : 0 < σ n.succ / σ n.castSucc := div_pos (hpos n.succ) (hpos n.castSucc)
    have hrn_lt : σ n.succ / σ n.castSucc < 1 := (div_lt_one (hpos n.castSucc)).mpr (hdec n)
    obtain ⟨hq0, hq1⟩ := discriminativeShare_bounds hb (hpos n.castSucc)
    set rn := σ n.succ / σ n.castSucc
    set qn := discriminativeShare b (σ n.castSucc)
    have hrw_pos : 0 < rn ^ w := Real.rpow_pos_of_pos hrn w
    have hrw_le : rn ^ w ≤ 1 := Real.rpow_le_one hrn.le hrn_lt.le hw
    have hbrack_nonneg : 0 ≤ (1 - qn) + rn ^ w * qn :=
      add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hrw_pos.le hq0)
    have hbrack_le : (1 - qn) + rn ^ w * qn ≤ 1 := by nlinarith
    have hratio_coord : ξ n.succ / σ n.succ = ((1 - qn) + rn ^ w * qn) *
        (ξ n.castSucc / σ n.castSucc) := by
      rw [hstep n, fittedCoordFactor_discriminative_eq hb (hpos n.castSucc) hrn w]
      have hσ_succ_eq : σ n.succ = rn * σ n.castSucc :=
        (div_mul_cancel₀ (σ n.succ) (hpos n.castSucc).ne').symm
      conv_lhs => rw [hσ_succ_eq]
      field_simp [hrn.ne', (hpos n.castSucc).ne']; ring
    rw [hratio_coord, abs_mul, abs_of_nonneg hbrack_nonneg]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hbrack_le) ih
  obtain ⟨hμk1, hμkw⟩ := guidedExponent_discriminative_bounds hb (hpos k) hw
  obtain ⟨hμ01, _⟩ := guidedExponent_discriminative_bounds hb (hpos 0) hw
  have hμk_pos : 0 < guidedExponent 0 b w (σ k) := by linarith
  have hμ0_pos : 0 < guidedExponent 0 b w (σ 0) := by linarith
  have habs0_pos : 0 < |ξ 0 / σ 0| := abs_pos.mpr (div_ne_zero hξ0 (hpos 0).ne')
  refine ⟨?_, ?_⟩
  · rw [guidedVelocity_discriminative_coord (hpos k).ne',
      guidedVelocity_discriminative_coord (hpos 0).ne',
      abs_mul, abs_mul, abs_of_pos hμk_pos, abs_of_pos hμ0_pos]
    have hrew : (guidedExponent 0 b w (σ k) * |ξ k / σ k|) /
        (guidedExponent 0 b w (σ 0) * |ξ 0 / σ 0|) =
        (guidedExponent 0 b w (σ k) / guidedExponent 0 b w (σ 0)) *
          (|ξ k / σ k| / |ξ 0 / σ 0|) := by
      field_simp [hμ0_pos.ne', habs0_pos.ne']
    rw [hrew]
    exact mul_le_of_le_one_right (div_nonneg hμk_pos.le hμ0_pos.le)
      ((div_le_one habs0_pos).mpr (hscaled_noninc k))
  · calc
      guidedExponent 0 b w (σ k) / guidedExponent 0 b w (σ 0) ≤
          guidedExponent 0 b w (σ k) / 1 :=
        div_le_div_of_nonneg_left hμk_pos.le zero_lt_one hμ01
      _ = guidedExponent 0 b w (σ k) := div_one _
      _ ≤ 1 + w := hμkw

/-- Uniform trajectory residual-amplification bound $\mathrm{amp} \le 1 + w$ for `guidedFittedStep`
across any strictly decreasing positive mesh on a discriminative Gaussian coordinate. -/
theorem fitted_discriminative_residualAmplification_le {K : ℕ} {b w : ℝ} (hb : 0 < b)
    (hw : 0 ≤ w) {σ ξ : Fin (K + 1) → ℝ} (hdec : ∀ n : Fin K, σ n.succ < σ n.castSucc)
    (hlast : 0 < σ (Fin.last K)) (hξ0 : ξ 0 ≠ 0)
    (hstep : ∀ n : Fin K, ξ n.succ =
      fittedCoordFactor 1 (residualFactor b (σ n.castSucc)) w
        (σ n.succ / σ n.castSucc) * ξ n.castSucc) :
    residualAmplification w σ ξ (fun _ ↦ 0) (fun m ↦ scalarDenoiser b (σ m) (ξ m)) ≤ 1 + w := by
  rw [residualAmplification_le_iff]
  intro k
  obtain ⟨h1, h2⟩ := fitted_discriminative_prefix_residual_le hb hw hdec hlast hξ0 hstep k
  simpa [Real.norm_eq_abs] using le_trans h1 h2

end Papers.arxiv_2607_07665
