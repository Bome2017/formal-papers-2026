module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14947.TargetIntertwining

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Target PDE Regularity, Companion Smoothness, and Physical Recovery

Develops the $C^1((0, 1])$ and $C^2((0, 2])$ regularity lemmas bridging `ChainV`,
`impulseWeightedVal`, and `backstepTransformPointwise` to the target displacement system:

1. **$C^1((0, 1])$ `ChainV` lift and tip decay**: generalizes `chainVToL2_smooth_ae_eq` and
   `exists_chainV_of_smooth` to `ContDiffOn ℝ 1` functions on `(0, 1]` and proves the tip bounds
   $\lim_{x \to 0^+} \sqrt{x}\,\varphi(x) = 0$ and $\lim_{\hat{x} \to 0^+}
   \sqrt{\hat{x}}\,\varphi(\hat{x}^2/4) = 0$.
2. **Impulse companion smoothness (`eq:wdef`, `eq:uwsystem`)**: proves that for any
   `v_lp : L2Chain` matching `v_phys ∈ C^1((0, 1])`, `impulseWeightedVal v_lp` is
   $C^2((0, 1])$, obeys $\sqrt{x}\,w_x + w/(2\sqrt{x}) = v_{\mathrm{phys}}$, and satisfies
   $\lim_{x \to 0^+} \sqrt{x}\,w(x) = 0$.
3. **Volterra kernel regularity (`eq:transf`)**: proves `ContDiffOn ℝ 1` preservation, zero-tip
   vanishing $\sqrt{y}\,\mathcal{T}_\lambda \Phi(y) \to 0$, and $C^2((0, b])$ upgrade from
   `ContDiffOn ℝ 1` derivative identities.
4. **Physical PDE recovery (`eq:psiomega`, `eq:goal`, `eq:phispring`, `eq:tgtbc`, `eq:tgtbcode`)**:
   recovers the damped wave equation \eqref{eq:goal}, the undamped conservative chain
   \eqref{eq:phispring} under $\varphi = e^{\lambda t}\psi$, and the time-differentiated boundary
   ODE \eqref{eq:tgtbcode}.

## Source correspondence

- `\label{eq:wdef}`, `\label{eq:uwsystem}`, `\label{eq:poincare}`:
  `impulseWeightedVal_contDiffOn_two`, `impulseWeightedVal_ode`,
  `tendsto_sqrt_mul_of_mem_chainV_c1`.
- `\label{eq:psiomega}`, `\label{eq:goal}`, `\label{eq:goalbc}`, `\label{eq:phispring}`,
  `\label{eq:tgtbc}`, `\label{eq:tgtbcode}`: `psiomega_to_goal`, `psi_damped_to_phispring`,
  `tgtbc_time_deriv_iff_tgtbcode`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Section 1: `C¹((0, 1])` `ChainV` Recovery and Tip Decay -/

private lemma poincareIntegralVal_eq (f : ℝ → ℝ) (x : ℝ) :
    poincareIntegralVal f x = ∫ s in Set.Ioc x 1, f s / √s := rfl

private lemma impulseWeightedVal_eq (g : ℝ → ℝ) (x : ℝ) :
    impulseWeightedVal g x = if 0 < x then (1 / √x) * ∫ s in Set.Ioo 0 x, g s else 0 := rfl

private lemma derivWithin_Ioc01_eq_deriv {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin φ (Set.Ioc (0 : ℝ) 1) x = deriv φ x :=
  derivWithin_of_mem_nhds
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩)

private lemma chainVEquiv_symm_grad_trace (c₀ : ℝ) (hc₀ : 0 < c₀) (f : L2Chain) (a : ℝ) :
    let u := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (f, √c₀ * a))
    chainVGrad c₀ hc₀ u = f ∧ chainVTrace c₀ hc₀ u = a := by
  intro u
  have happ := (shiftB0Equiv c₀ hc₀).apply_symm_apply
    (WithLp.toLp 2 (WithLp.toLp 2 (f, (0 : L2Chain)), √c₀ * a))
  exact ⟨by simpa [shiftB0Equiv_apply] using congrArg (fun w : ShiftSpace ↦ w.fst.fst) happ,
    mul_left_cancel₀ (Real.sqrt_pos.mpr hc₀).ne'
      (by simpa [shiftB0Equiv_apply] using congrArg (fun w : ShiftSpace ↦ w.snd) happ)⟩

/-- If `φ ∈ C¹((0, 1])` has `g = √x φ' ∈ L²(0, 1)` and `u ∈ V` has `chainVGrad u = g` and
`chainVTrace u = φ(1)`, then `chainVToL2 u = φ` almost everywhere on `(0, 1)`. -/
theorem chainVToL2_smooth_ae_eq_c1 {c₀ : ℝ} {hc₀ : 0 < c₀} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ioc (0 : ℝ) 1)) {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1) :
    (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] φ := by
  have hcont_d : ContinuousOn (derivWithin φ (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) le_rfl
  have hdiff_on : DifferentiableOn ℝ φ (Set.Ioc (0 : ℝ) 1) := hφ.differentiableOn one_ne_zero
  filter_upwards [chainVToL2_ae_eq c₀ hc₀ u, ae_restrict_mem measurableSet_Ioo] with x hx hx01
  have h_ae : (fun s ↦ chainVGrad c₀ hc₀ u s / √s) =ᵐ[volume.restrict (Set.Ioo x 1)]
      derivWithin φ (Set.Ioc (0 : ℝ) 1) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx01.1.le) le_rfl)
      hgrad, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx01.1 hsm.1, hsm.2⟩
    rw [hs, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs01.1).ne',
      derivWithin_Ioc01_eq_deriv hs01]
  have hpoin : poincareIntegralVal (chainVGrad c₀ hc₀ u) x = φ 1 - φ x := by
    have hIcc : Set.Icc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨lt_of_lt_of_le hx01.1 hy.1, hy.2⟩
    rw [poincareIntegralVal_eq, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h_ae),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx01.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx01.2.le (hφ.continuousOn.mono hIcc)
        (fun y hy ↦ (hdiff_on y (Set.Ioo_subset_Ioc_self
          ⟨lt_trans hx01.1 hy.1, hy.2⟩)).hasDerivWithinAt.hasDerivAt
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
            ⟨lt_trans hx01.1 hy.1, hy.2⟩⟩))
        ((hcont_d.mono hIcc).intervalIntegrable_of_Icc hx01.2.le)]
  rw [hx, htrace, hpoin]; ring

/-- Existence of the energy-space representative `u : ChainV` for a `C¹((0, 1])` function `φ`
whose weighted derivative `g = √x φ'` lies in `L²(0, 1)`. -/
theorem exists_chainV_of_smooth_c1 (c₀ : ℝ) (hc₀ : 0 < c₀) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ioc (0 : ℝ) 1))
    {g : L2Chain} (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x) :
    ∃ u : ChainV c₀ hc₀,
      chainVGrad c₀ hc₀ u = g ∧ chainVTrace c₀ hc₀ u = φ 1 ∧
        (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] φ := by
  let u : ChainV c₀ hc₀ := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (g, √c₀ * φ 1))
  have hgt := chainVEquiv_symm_grad_trace c₀ hc₀ g (φ 1)
  change chainVGrad c₀ hc₀ u = g ∧ chainVTrace c₀ hc₀ u = φ 1 at hgt
  exact ⟨u, hgt.1, hgt.2,
    chainVToL2_smooth_ae_eq_c1 hφ (by simpa [hgt.1] using hg) hgt.2⟩

private lemma abs_poincareIntegralVal_le_c1 (f : L2Chain) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    |poincareIntegralVal f ε| ≤ √(-Real.log ε) * ‖f‖ := by
  let kerFn : ℝ → ℝ := (Set.Ioo ε 1).indicator (fun s ↦ 1 / √s)
  have hmeas : AEStronglyMeasurable kerFn μ01 :=
    ((measurable_const.div Real.continuous_sqrt.measurable).indicator
      measurableSet_Ioo).aestronglyMeasurable
  have hbd : ∀ s : ℝ, ‖kerFn s‖ ≤ 1 / √ε := fun s ↦ by
    dsimp only [kerFn]
    by_cases hs : s ∈ Set.Ioo ε 1
    · rw [Set.indicator_of_mem hs, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_trans hε.1 hs.1)))]
      have hsqrt : √ε ≤ √s := Real.sqrt_le_sqrt hs.1.le
      gcongr; exact Real.sqrt_pos.mpr hε.1
    · rw [Set.indicator_of_notMem hs, norm_zero]; positivity
  have : IsFiniteMeasure μ01 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hmemLp : MemLp kerFn 2 μ01 := MemLp.of_bound hmeas (1 / √ε) (Eventually.of_forall hbd)
  let kerLp : L2Chain := hmemLp.toLp kerFn
  have hcoe : (kerLp : ℝ → ℝ) =ᵐ[μ01] kerFn := hmemLp.coeFn_toLp
  have hinter : Set.Ioo ε 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo ε 1 :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hε.1.le)
  have hinner : ⟪kerLp, f⟫_ℝ = poincareIntegralVal f ε := by
    rw [MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪kerLp s, f s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo ε 1).indicator (fun s ↦ f s / √s) := by
      filter_upwards [hcoe] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
      by_cases hm : s ∈ Set.Ioo ε 1 <;> simp [kerFn, hm, div_eq_mul_inv, mul_comm]
    rw [poincareIntegralVal_eq, integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter, integral_Ioc_eq_integral_Ioo]
  have hnorm_sq : ‖kerLp‖ ^ 2 = -Real.log ε := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪kerLp s, kerLp s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo ε 1).indicator (fun s ↦ s⁻¹) := by
      filter_upwards [hcoe] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
      by_cases hm : s ∈ Set.Ioo ε 1
      · simp only [kerFn, Set.indicator_of_mem hm, one_div, ← mul_inv,
          Real.mul_self_sqrt (lt_trans hε.1 hm.1).le]
      · simp [kerFn, hm]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hε.2.le, integral_inv_of_pos hε.1 zero_lt_one,
      one_div, Real.log_inv]
  have hnorm : ‖kerLp‖ = √(-Real.log ε) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hnorm_sq, Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2.le))]
  have hcs := abs_real_inner_le_norm kerLp f
  rwa [hinner, hnorm] at hcs

private lemma abs_le_abs_trace_add_log_of_mem_chainV_c1 {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ioc (0 : ℝ) 1)) {g : L2Chain}
    (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |φ x| ≤ |φ 1| + √(-Real.log x) * ‖g‖ := by
  have hcont_d : ContinuousOn (derivWithin φ (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) le_rfl
  have hdiff_on : DifferentiableOn ℝ φ (Set.Ioc (0 : ℝ) 1) := hφ.differentiableOn one_ne_zero
  have h_ae : (fun s ↦ (g : ℝ → ℝ) s / √s) =ᵐ[volume.restrict (Set.Ioo x 1)]
      derivWithin φ (Set.Ioc (0 : ℝ) 1) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx.1.le) le_rfl)
      hg, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx.1 hsm.1, hsm.2⟩
    rw [hs, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs01.1).ne',
      derivWithin_Ioc01_eq_deriv hs01]
  have hIcc : Set.Icc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨lt_of_lt_of_le hx.1 hy.1, hy.2⟩
  have hpoin : poincareIntegralVal g x = φ 1 - φ x := by
    rw [poincareIntegralVal_eq, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h_ae),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le (hφ.continuousOn.mono hIcc)
        (fun y hy ↦ (hdiff_on y (Set.Ioo_subset_Ioc_self
          ⟨lt_trans hx.1 hy.1, hy.2⟩)).hasDerivWithinAt.hasDerivAt
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
            ⟨lt_trans hx.1 hy.1, hy.2⟩⟩))
        ((hcont_d.mono hIcc).intervalIntegrable_of_Icc hx.2.le)]
  have hsub := abs_poincareIntegralVal_le_c1 g hx
  rw [hpoin] at hsub
  calc |φ x| = |φ 1 - (φ 1 - φ x)| := by ring_nf
    _ ≤ |φ 1| + |φ 1 - φ x| := abs_sub _ _
    _ ≤ |φ 1| + √(-Real.log x) * ‖g‖ := by gcongr

/-- Free-end weighted displacement decay: any `φ ∈ C¹((0, 1])` with `√x φ' ∈ L²(0, 1)` satisfies
`\lim_{x \to 0^+} \sqrt{x}\,\varphi(x) = 0`. -/
theorem tendsto_sqrt_mul_of_mem_chainV_c1 {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ioc (0 : ℝ) 1)) {g : L2Chain}
    (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x) :
    Tendsto (fun x ↦ √x * φ x) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun x ↦ √x * |φ 1| + √(-(x * Real.log x)) * ‖g‖) ?_ ?_ ?_)
  · filter_upwards with _; exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x),
      show -(x * Real.log x) = x * (-Real.log x) by ring, Real.sqrt_mul hx.1.le]
    calc √x * |φ x| ≤ √x * (|φ 1| + √(-Real.log x) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (abs_le_abs_trace_add_log_of_mem_chainV_c1 hφ hg hx)
            (Real.sqrt_nonneg x)
      _ = √x * |φ 1| + √x * √(-Real.log x) * ‖g‖ := by ring
  · have h1 : Tendsto (fun x : ℝ ↦ √x * |φ 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt.tendsto.mul
        tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ ↦ √(-(x * Real.log x)) * ‖g‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun x : ℝ ↦ √(-(x * Real.log x)) * ‖g‖ :=
        (Real.continuous_sqrt.comp Real.continuous_mul_log.neg).mul continuous_const
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    simpa using h1.add h2

/-- Transit-time coordinate tip decay: for any `φ ∈ C¹((0, 1])` with `√x φ' ∈ L²(0, 1)`,
`\lim_{\hat{x} \to 0^+} \sqrt{\hat{x}}\,\varphi(\hat{x}^2/4) = 0`. -/
theorem tendsto_sqrt_mul_xh_of_mem_chainV_c1 {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Ioc (0 : ℝ) 1)) {g : L2Chain}
    (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x) :
    Tendsto (fun xh ↦ √xh * φ (xFromXh xh)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun xh ↦ √xh * |φ 1| + 2 * √(-((xh / 2) * Real.log (xh / 2))) * ‖g‖) ?_ ?_ ?_)
  · filter_upwards with _; exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with xh hxh
    have hy : xh / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hxh.1], by linarith [hxh.2]⟩
    have hx_mem : xFromXh xh ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [xFromXh_def]
      exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩
    have hsq2 : √xh = √2 * √(xh / 2) := by
      rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    have hlog : Real.log (xFromXh xh) = 2 * Real.log (xh / 2) := by
      rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.log_pow]; norm_num
    have hmul : √xh * √(-Real.log (xFromXh xh)) = 2 * √(-((xh / 2) * Real.log (xh / 2))) := by
      rw [hsq2, hlog, show -(2 * Real.log (xh / 2)) = 2 * (-Real.log (xh / 2)) by ring,
        Real.sqrt_mul zero_le_two,
        show -((xh / 2) * Real.log (xh / 2)) = (xh / 2) * (-Real.log (xh / 2)) by ring,
        Real.sqrt_mul hy.1.le]
      calc √2 * √(xh / 2) * (√2 * √(-Real.log (xh / 2)))
          = (√2 * √2) * (√(xh / 2) * √(-Real.log (xh / 2))) := by ring
        _ = 2 * (√(xh / 2) * √(-Real.log (xh / 2))) := by rw [Real.mul_self_sqrt zero_le_two]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg xh)]
    calc √xh * |φ (xFromXh xh)|
        ≤ √xh * (|φ 1| + √(-Real.log (xFromXh xh)) * ‖g‖) :=
          mul_le_mul_of_nonneg_left
            (abs_le_abs_trace_add_log_of_mem_chainV_c1 hφ hg hx_mem) (Real.sqrt_nonneg xh)
      _ = √xh * |φ 1| + (√xh * √(-Real.log (xFromXh xh))) * ‖g‖ := by ring
      _ = √xh * |φ 1| + 2 * √(-((xh / 2) * Real.log (xh / 2))) * ‖g‖ := by rw [hmul]
  · have h1 : Tendsto (fun xh : ℝ ↦ √xh * |φ 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt.tendsto.mul
        tendsto_const_nhds)
    have h2 : Tendsto (fun xh : ℝ ↦ 2 * √(-((xh / 2) * Real.log (xh / 2))) * ‖g‖)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun xh : ℝ ↦ 2 * √(-((xh / 2) * Real.log (xh / 2))) * ‖g‖ :=
        (continuous_const.mul (Real.continuous_sqrt.comp
          ((Real.continuous_mul_log.comp (continuous_id.div_const 2)).neg))).mul continuous_const
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
    simpa using h1.add h2

/-! ### Section 2: Impulse Companion Regularity (`eq:wdef`, `eq:uwsystem`) -/

private lemma impulsePotential_eq_split {v_lp : L2Chain} {v_phys : ℝ → ℝ}
    (hv_ae : (v_lp : ℝ → ℝ) =ᵐ[μ01] v_phys)
    {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Icc a 1) :
    (∫ s in Set.Ioo 0 x, v_lp s) = (∫ s in Set.Ioo 0 a, v_lp s) + ∫ s in a..x, v_phys s := by
  have hv_int : IntegrableOn (v_lp : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp v_lp).integrable (by norm_num)
  have hx01 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hx.1, hx.2⟩
  have h1 : IntervalIntegrable (v_lp : ℝ → ℝ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.le).mpr
      ((hv_int.mono_set (Set.Ioo_subset_Ioo_right ha.2.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have h2 : IntervalIntegrable (v_lp : ℝ → ℝ) volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      ((hv_int.mono_set (Set.Ioo_subset_Ioo ha.1.le hx.2)).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hae : (v_lp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a x)] v_phys :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo ha.1.le hx.2) le_rfl) hv_ae
  have h2_eq : (∫ s in a..x, v_lp s) = ∫ s in a..x, v_phys s := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hae
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ha.1.le, intervalIntegral.integral_of_le hx01.1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadd
  rw [← hadd, h2_eq]

private lemma contDiffOn_impulsePotential_Icc {v_lp : L2Chain} {v_phys : ℝ → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    (hv_ae : (v_lp : ℝ → ℝ) =ᵐ[μ01] v_phys) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ s in Set.Ioo 0 t, v_lp s) (Set.Icc a 1) := by
  let P : ℝ → ℝ := fun t ↦ (∫ s in Set.Ioo 0 a, v_lp s) + ∫ s in a..t, v_phys s
  have hv_icc : ContDiffOn ℝ 1 v_phys (Set.Icc a 1) :=
    hv_c1.mono fun s hs ↦ ⟨lt_of_lt_of_le ha.1 hs.1, hs.2⟩
  have hder : ∀ t ∈ Set.Icc a 1, HasDerivWithinAt P (v_phys t) (Set.Icc a 1) t := fun t ht ↦ by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := fun y _ ↦ v_phys y) (Ft := fun _ _ ↦ (0 : ℝ)) (s := id)
      (A := a) (B := 1) (t₁ := a) (t₂ := 1) (a := a) (t₀ := t) (s' := 1)
      (hv_icc.continuousOn.comp continuousOn_fst (fun q hq ↦ hq.1))
      continuousOn_const
      (fun y _ τ _ ↦ hasDerivWithinAt_const τ _ _)
      ⟨le_rfl, ha.2.le⟩ ht
      (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hτ)
      (hasDerivWithinAt_id t (Set.Icc a 1))
    simp only [id_eq, mul_one, intervalIntegral.integral_zero, add_zero] at hleib
    exact hleib.const_add _
  have hP_c2 : ContDiffOn ℝ 2 P (Set.Icc a 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ha.2)]
    refine ⟨fun t ht ↦ (hder t ht).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact hv_icc.congr fun t ht ↦ (hder t ht).derivWithin (uniqueDiffOn_Icc ha.2 t ht)
  exact hP_c2.congr fun t ht ↦ impulsePotential_eq_split hv_ae ha ht

/-- For `v_lp ∈ L²(0, 1)` agreeing a.e. with `v_phys ∈ C¹((0, 1])`, the impulse companion
`w(x) = impulseWeightedVal v_lp x` is `C²` on `(0, 1]`. -/
theorem impulseWeightedVal_contDiffOn_two {v_lp : L2Chain} {v_phys : ℝ → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    (hv_ae : (v_lp : ℝ → ℝ) =ᵐ[μ01] v_phys) :
    ContDiffOn ℝ 2 (impulseWeightedVal v_lp) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  let a := x / 2
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hx.1, by dsimp [a]; linarith [hx.1, hx.2]⟩
  have hP := contDiffOn_impulsePotential_Icc hv_c1 hv_ae ha
  have hsqrt : ContDiffOn ℝ 2 (fun t : ℝ ↦ (√t)⁻¹) (Set.Icc a 1) :=
    (ContDiffOn.sqrt contDiffOn_id fun t (ht : t ∈ Set.Icc a 1) ↦
      (lt_of_lt_of_le ha.1 ht.1).ne').inv
      fun t (ht : t ∈ Set.Icc a 1) ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le ha.1 ht.1)).ne'
  have hw_icc : ContDiffOn ℝ 2 (impulseWeightedVal v_lp) (Set.Icc a 1) :=
    (hsqrt.mul hP).congr fun t (ht : t ∈ Set.Icc a 1) ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha.1 ht.1
      rw [impulseWeightedVal_eq, ite_eq_left ht_pos, one_div]
  have hx_icc : x ∈ Set.Icc a 1 := ⟨by dsimp [a]; linarith [hx.1], hx.2⟩
  have hnhds : Set.Icc a 1 ∈ 𝓝[Set.Ioc (0 : ℝ) 1] x :=
    mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, show a < x by dsimp [a]; linarith [hx.1],
      fun y hy ↦ ⟨hy.1.le, hy.2.2⟩⟩
  exact (hw_icc x hx_icc).mono_of_mem_nhdsWithin hnhds

/-- Pointwise impulse ODE \eqref{eq:uwsystem}: for `v_lp ∈ L²(0, 1)` matching `v_phys ∈ C¹((0, 1])`,
`\sqrt{x}\,w'(x) + w(x)/(2\sqrt{x}) = v_phys(x)` on `(0, 1)`. -/
theorem impulseWeightedVal_ode {v_lp : L2Chain} {v_phys : ℝ → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    (hv_ae : (v_lp : ℝ → ℝ) =ᵐ[μ01] v_phys) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    √x * deriv (impulseWeightedVal v_lp) x + impulseWeightedVal v_lp x / (2 * √x) =
      v_phys x := by
  let a := x / 2
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hx.1, by dsimp [a]; linarith [hx.1, hx.2]⟩
  let P : ℝ → ℝ := fun t ↦ (∫ s in Set.Ioo 0 a, v_lp s) + ∫ s in a..t, v_phys s
  have hv_icc : ContDiffOn ℝ 1 v_phys (Set.Icc a 1) :=
    hv_c1.mono fun s hs ↦ ⟨lt_of_lt_of_le ha.1 hs.1, hs.2⟩
  have hP_at : HasDerivAt P (v_phys x) x := by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (F := fun y _ ↦ v_phys y) (Ft := fun _ _ ↦ (0 : ℝ)) (s := id)
      (A := a) (B := 1) (t₁ := a) (t₂ := 1) (a := a) (t₀ := x) (s' := 1)
      (hv_icc.continuousOn.comp continuousOn_fst (fun q hq ↦ hq.1))
      continuousOn_const
      (fun y _ τ _ ↦ hasDerivWithinAt_const τ _ _)
      ⟨le_rfl, ha.2.le⟩ ⟨by dsimp [a]; linarith [hx.1], hx.2.le⟩
      (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hτ)
      (hasDerivWithinAt_id x (Set.Icc a 1))
    simp only [id_eq, mul_one, intervalIntegral.integral_zero, add_zero] at hleib
    exact (hleib.const_add _).hasDerivAt (Icc_mem_nhds (by dsimp [a]; linarith [hx.1]) hx.2)
  have hsqrt_at := Real.hasDerivAt_sqrt hx.1.ne'
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hev : (fun t ↦ √t * impulseWeightedVal v_lp t) =ᶠ[𝓝 x] P := by
    filter_upwards [Ioo_mem_nhds (show a < x by dsimp [a]; linarith [hx.1]) hx.2] with t ht
    have ht_pos : 0 < t := lt_trans ha.1 ht.1
    rw [impulseWeightedVal_eq, ite_eq_left ht_pos, one_div,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ht_pos).ne',
      impulsePotential_eq_split hv_ae ha ⟨ht.1.le, ht.2.le⟩]
  have hw_c2 := impulseWeightedVal_contDiffOn_two hv_c1 hv_ae
  have hw_at : DifferentiableAt ℝ (impulseWeightedVal v_lp) x :=
    ((hw_c2 x (Set.Ioo_subset_Ioc_self hx)).differentiableWithinAt (by norm_num)).differentiableAt
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩)
  have hder_eq : deriv (fun t ↦ √t * impulseWeightedVal v_lp t) x =
      1 / (2 * √x) * impulseWeightedVal v_lp x + √x * deriv (impulseWeightedVal v_lp) x :=
    (hsqrt_at.mul hw_at.hasDerivAt).deriv
  rw [hev.deriv_eq, hP_at.deriv] at hder_eq
  rw [hder_eq]
  ring

/-- Weighted tip vanishing of the impulse companion for every `v_lp : L2Chain`:
`\lim_{x \to 0^+} \sqrt{x}\,w(x) = 0`. -/
theorem tendsto_sqrt_mul_impulseWeightedVal (v_lp : L2Chain) :
    Tendsto (fun x ↦ √x * impulseWeightedVal v_lp x) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (g := fun x ↦ √x * ‖v_lp‖) ?_ ?_ ?_)
  · filter_upwards with _; exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
    exact mul_le_mul_of_nonneg_left
      (abs_impulseWeightedVal_le v_lp (Set.Ioo_subset_Ioc_self hx)) (Real.sqrt_nonneg x)
  · simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt.tendsto.mul
      tendsto_const_nhds

/-- Transit-time coordinate tip vanishing of the impulse companion:
`\lim_{\hat{x} \to 0^+} \sqrt{\hat{x}}\,w(\hat{x}^2/4) = 0`. -/
theorem tendsto_sqrt_mul_xh_impulseWeightedVal (v_lp : L2Chain) :
    Tendsto (fun xh ↦ √xh * impulseWeightedVal v_lp (xFromXh xh)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (g := fun xh ↦ √xh * ‖v_lp‖) ?_ ?_ ?_)
  · filter_upwards with _; exact norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with xh hxh
    have hx_mem : xFromXh xh ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [xFromXh_def]
      exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg xh)]
    exact mul_le_mul_of_nonneg_left (abs_impulseWeightedVal_le v_lp hx_mem)
      (Real.sqrt_nonneg xh)
  · simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt.tendsto.mul
      tendsto_const_nhds

/-! ### Section 3: Regularity of `backstepTransformPointwise` and `C²` Upgrade -/

private def skFactorReg (lam : ℝ) (sk : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  x ^ (-(3 / 2 : ℝ)) * sk (lam * x) (y / x)

private def skFactorDerivXReg (lam : ℝ) (sk : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ)) * sk (lam * x) (y / x) +
    x ^ (-(3 / 2 : ℝ)) *
      (lam * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (1, 0) -
        (y / x ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (0, 1))

private lemma kernel_sk_eq_phys_reg (lam : ℝ) :
    (∀ x y, 0 < x → 0 ≤ y → kernelXX lam x y = √(y / x) / x * scaledKXX (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelXY lam x y = √(y / x) / x * scaledKXY (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelYX lam x y = √(y / x) / x * scaledKYX (lam * x) (y / x)) ∧
    (∀ x y, 0 < x → 0 ≤ y → kernelYY lam x y = √(y / x) / x * scaledKYY (lam * x) (y / x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y hx hy <;>
  · change (if 0 < x ∧ 0 ≤ y then _ else 0) = _
    exact ite_eq_left ⟨hx, hy⟩

private lemma physKernel_eq_skFactorReg {lam : ℝ} {sk K : ℝ → ℝ → ℝ}
    (hK : ∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x))
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    K x y = skFactorReg lam sk x y * √y := by
  rw [hK x y hx hy, skFactorReg, Real.sqrt_div hy]
  have hrpow : x ^ (-(3 / 2 : ℝ)) = (√x * x)⁻¹ := by
    rw [Real.rpow_neg hx.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  rw [hrpow]; field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']

private lemma continuousOn_skFactorReg {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (Function.uncurry (skFactorReg lam sk)) (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(3 / 2 : ℝ))) (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (lt_of_lt_of_le ha₀ hp.1.1).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (lam * p.1, p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul continuousOn_fst).prodMk
      (continuousOn_snd.div continuousOn_fst fun p hp ↦ (lt_of_lt_of_le ha₀ hp.1.1).ne')
  exact h1.mul (hcd.continuous.continuousOn.comp h2 (Set.mapsTo_univ _ _))

private lemma continuousOn_skFactorDerivXReg {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (Function.uncurry (skFactorDerivXReg lam sk)) (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) := by
  have hne : ∀ p ∈ Set.Icc a₀ 2 ×ˢ Set.Icc (0 : ℝ) 2, p.1 ≠ 0 :=
    fun p hp ↦ (lt_of_lt_of_le ha₀ hp.1.1).ne'
  have hrp1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(3 / 2 : ℝ)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (hne p hp)
  have hrp2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-(5 / 2 : ℝ)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (hne p hp)
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ (lam * p.1, p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul continuousOn_fst).prodMk (continuousOn_snd.div continuousOn_fst hne)
  have hfd : Continuous (fderiv ℝ (Function.uncurry sk)) := hcd.continuous_fderiv one_ne_zero
  have hdz : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (1, 0))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (hfd.clm_apply continuous_const).continuousOn.comp harg (Set.mapsTo_univ _ _)
  have hdσ : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (0, 1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (hfd.clm_apply continuous_const).continuousOn.comp harg (Set.mapsTo_univ _ _)
  have hterm1 : ContinuousOn (fun p : ℝ × ℝ ↦
      -(3 / 2 : ℝ) * p.1 ^ (-(5 / 2 : ℝ)) * sk (lam * p.1) (p.2 / p.1))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    (continuousOn_const.mul hrp2).mul
      (hcd.continuous.continuousOn.comp harg (Set.mapsTo_univ _ _))
  have hterm2 : ContinuousOn (fun p : ℝ × ℝ ↦
      p.1 ^ (-(3 / 2 : ℝ)) *
        (lam * fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (1, 0) -
          (p.2 / p.1 ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * p.1, p.2 / p.1) (0, 1)))
      (Set.Icc a₀ 2 ×ˢ Set.Icc 0 2) :=
    hrp1.mul ((continuousOn_const.mul hdz).sub
      ((continuousOn_snd.div (continuousOn_fst.pow 2)
        fun p hp ↦ pow_ne_zero 2 (hne p hp)).mul hdσ))
  exact hterm1.add hterm2

private lemma hasDerivAt_skFactorReg {lam : ℝ} {sk : ℝ → ℝ → ℝ}
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ skFactorReg lam sk t y) (skFactorDerivXReg lam sk x y) x := by
  have hsk_fd := (hcd.differentiable one_ne_zero (lam * x, y / x)).hasFDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ (lam * t, y / t)) (lam, -(y / x ^ 2)) x :=
    ((hasDerivAt_id x).const_mul lam |>.congr_deriv (by ring)).prodMk
      (((hasDerivAt_inv hx.ne').const_mul y).congr_deriv (by ring))
  have hcomp := hsk_fd.comp_hasDerivAt x harg
  have hlin : fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (lam, -(y / x ^ 2)) =
      lam * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (1, 0) -
        (y / x ^ 2) * fderiv ℝ (Function.uncurry sk) (lam * x, y / x) (0, 1) := by
    have hvec : (lam, -(y / x ^ 2)) =
        lam • ((1 : ℝ), (0 : ℝ)) + (-(y / x ^ 2)) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * x ^ (-(5 / 2 : ℝ))) x := by
    have hd := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne')
    simpa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num] using hd
  exact (hrp.mul (hcomp.congr_deriv hlin)).congr_deriv (by dsimp [skFactorDerivXReg])

private lemma continuousOn_sqrt_mul_of_tendsto_reg {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Set.Ioc (0 : ℝ) 2))
    (hΦ0 : Tendsto (fun y ↦ √y * Φ y) (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (fun y ↦ √y * Φ y) (Set.Icc 0 2) := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · change Tendsto (fun z ↦ √z * Φ z) (𝓝[Set.Icc 0 2] 0) (𝓝 (√0 * Φ 0))
    rw [Real.sqrt_zero, zero_mul, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΦ0 ε hε
    refine ⟨δ, hδpos, fun z hz hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hzpos
    · simpa [Real.sqrt_zero] using hε
    · exact hδ hzpos hdist
  · have hca : ContinuousWithinAt (fun z ↦ √z * Φ z) (Set.Ioc (0 : ℝ) 2) y :=
      Real.continuous_sqrt.continuousAt.continuousWithinAt.mul (hΦc y ⟨hypos, hy.2⟩)
    exact hca.mono_left (nhdsWithin_le_of_mem
      (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hypos, fun z hz ↦ ⟨hz.1, hz.2.2⟩⟩))

private lemma contDiffOn_volterraKernel_pair {lam : ℝ}
    {sk₁ sk₂ K₁ K₂ : ℝ → ℝ → ℝ}
    (hcd₁ : ContDiff ℝ 1 (Function.uncurry sk₁))
    (hcd₂ : ContDiff ℝ 1 (Function.uncurry sk₂))
    (hK₁ : ∀ x y, 0 < x → 0 ≤ y → K₁ x y = √(y / x) / x * sk₁ (lam * x) (y / x))
    (hK₂ : ∀ x y, 0 < x → 0 ≤ y → K₂ x y = √(y / x) / x * sk₂ (lam * x) (y / x))
    {Φ₁ Φ₂ : ℝ → ℝ}
    (hΦ₁c : ContinuousOn Φ₁ (Set.Ioc (0 : ℝ) 2))
    (hΦ₂c : ContinuousOn Φ₂ (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * Φ₁ y) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * Φ₂ y) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ y in (0 : ℝ)..x, K₁ x y * Φ₁ y + K₂ x y * Φ₂ y)
      (Set.Ioc (0 : ℝ) 2) := by
  intro x₀ hx₀
  let a₀ : ℝ := x₀ / 2
  have ha₀ : 0 < a₀ := half_pos hx₀.1
  have hlt : a₀ < 2 := by dsimp [a₀]; linarith [hx₀.2]
  let F : ℝ → ℝ → ℝ := fun y x ↦
    skFactorReg lam sk₁ x y * (√y * Φ₁ y) + skFactorReg lam sk₂ x y * (√y * Φ₂ y)
  let Ft : ℝ → ℝ → ℝ := fun y x ↦
    skFactorDerivXReg lam sk₁ x y * (√y * Φ₁ y) + skFactorDerivXReg lam sk₂ x y * (√y * Φ₂ y)
  have hs₁ := continuousOn_sqrt_mul_of_tendsto_reg hΦ₁c hΦ₁0
  have hs₂ := continuousOn_sqrt_mul_of_tendsto_reg hΦ₂c hΦ₂0
  have hmaps : Set.MapsTo Prod.swap (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2)
      (Set.Icc a₀ 2 ×ˢ Set.Icc (0 : ℝ) 2) :=
    fun q hq ↦ ⟨hq.2, hq.1⟩
  have hfst : Set.MapsTo Prod.fst (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) (Set.Icc (0 : ℝ) 2) :=
    fun q hq ↦ hq.1
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (((continuousOn_skFactorReg hcd₁ ha₀).comp continuous_swap.continuousOn hmaps).mul
      (hs₁.comp continuousOn_fst hfst)).add
      (((continuousOn_skFactorReg hcd₂ ha₀).comp continuous_swap.continuousOn hmaps).mul
        (hs₂.comp continuousOn_fst hfst))
  have hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc a₀ 2) :=
    (((continuousOn_skFactorDerivXReg hcd₁ ha₀).comp continuous_swap.continuousOn hmaps).mul
      (hs₁.comp continuousOn_fst hfst)).add
      (((continuousOn_skFactorDerivXReg hcd₂ ha₀).comp continuous_swap.continuousOn hmaps).mul
        (hs₂.comp continuousOn_fst hfst))
  let D : ℝ → ℝ := fun x ↦
    (K₁ x x * Φ₁ x + K₂ x x * Φ₂ x) + ∫ y in (0 : ℝ)..x, Ft y x
  have hD_cont : ContinuousOn D (Set.Icc a₀ 2) := by
    have hdiag_fn : ∀ (K : ℝ → ℝ → ℝ) (sk : ℝ → ℝ → ℝ),
        ContDiff ℝ 1 (Function.uncurry sk) →
        (∀ x y, 0 < x → 0 ≤ y → K x y = √(y / x) / x * sk (lam * x) (y / x)) →
        ContinuousOn (fun x : ℝ ↦ K x x) (Set.Icc a₀ 2) := fun K sk hcd hK ↦
      ((continuousOn_const (c := (1 : ℝ))).div continuousOn_id
        fun x (hx : x ∈ Set.Icc a₀ 2) ↦ (lt_of_lt_of_le ha₀ hx.1).ne').mul
        (hcd.continuous.continuousOn.comp
          (((continuousOn_const (c := lam)).mul continuousOn_id).prodMk
            (continuousOn_const (c := (1 : ℝ)))) (Set.mapsTo_univ _ _))
        |>.congr fun x (hx : x ∈ Set.Icc a₀ 2) ↦ by
          have hx_pos : 0 < x := lt_of_lt_of_le ha₀ hx.1
          rw [hK x x hx_pos hx_pos.le, div_self hx_pos.ne', Real.sqrt_one]
          simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, id_eq,
            Function.uncurry_apply_pair]
    have hk₁ := hdiag_fn K₁ sk₁ hcd₁ hK₁
    have hk₂ := hdiag_fn K₂ sk₂ hcd₂ hK₂
    have hIcc_sub : Set.Icc a₀ 2 ⊆ Set.Ioc (0 : ℝ) 2 := fun x hx ↦ ⟨lt_of_lt_of_le ha₀ hx.1, hx.2⟩
    have hdiag : ContinuousOn (fun x ↦ K₁ x x * Φ₁ x + K₂ x x * Φ₂ x) (Set.Icc a₀ 2) :=
      (hk₁.mul (hΦ₁c.mono hIcc_sub)).add (hk₂.mul (hΦ₂c.mono hIcc_sub))
    have hint_c : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, Ft y x) (Set.Icc a₀ 2) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hFt ⟨le_rfl, by norm_num⟩
        continuousOn_id fun x hx ↦ ⟨le_trans ha₀.le hx.1, hx.2⟩
    exact hdiag.add hint_c
  have hcongr : ∀ x ∈ Set.Icc a₀ 2,
      (∫ y in (0 : ℝ)..x, F y x) = ∫ y in (0 : ℝ)..x, (K₁ x y * Φ₁ y + K₂ x y * Φ₂ y) := by
    intro x hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (le_trans ha₀.le hx.1)] at hy
    dsimp [F]
    rw [physKernel_eq_skFactorReg hK₁ (lt_of_lt_of_le ha₀ hx.1) hy.1,
      physKernel_eq_skFactorReg hK₂ (lt_of_lt_of_le ha₀ hx.1) hy.1]
    ring
  have hder : ∀ x ∈ Set.Icc a₀ 2,
      HasDerivWithinAt (fun t ↦ ∫ y in (0 : ℝ)..t, K₁ t y * Φ₁ y + K₂ t y * Φ₂ y)
        (D x) (Set.Icc a₀ 2) x := fun x hx ↦ by
    have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
      (A := 0) (B := 2) (t₁ := a₀) (t₂ := 2) (a := 0) (s := id)
      hF hFt
      (fun y _ t ht ↦ (((hasDerivAt_skFactorReg hcd₁ (lt_of_lt_of_le ha₀ ht.1)).mul_const _).add
        ((hasDerivAt_skFactorReg hcd₂ (lt_of_lt_of_le ha₀ ht.1)).mul_const _)).hasDerivWithinAt)
      ⟨le_rfl, by norm_num⟩ hx
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ⟨le_trans ha₀.le ht.1, ht.2⟩)
      (hasDerivWithinAt_id x (Set.Icc a₀ 2))
    have hval : F x x = K₁ x x * Φ₁ x + K₂ x x * Φ₂ x := by
      dsimp [F]
      rw [physKernel_eq_skFactorReg hK₁ (lt_of_lt_of_le ha₀ hx.1) (le_trans ha₀.le hx.1),
        physKernel_eq_skFactorReg hK₂ (lt_of_lt_of_le ha₀ hx.1) (le_trans ha₀.le hx.1)]
      ring
    dsimp only [id_eq] at hleib
    rw [mul_one, hval] at hleib
    exact hleib.congr (fun t ht ↦ (hcongr t ht).symm) (hcongr x hx).symm
  have hcd_icc : ContDiffOn ℝ 1
      (fun x ↦ ∫ y in (0 : ℝ)..x, K₁ x y * Φ₁ y + K₂ x y * Φ₂ y) (Set.Icc a₀ 2) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)]
    exact ⟨fun x hx ↦ (hder x hx).differentiableWithinAt,
      hD_cont.congr fun x hx ↦ (hder x hx).derivWithin (uniqueDiffOn_Icc hlt x hx)⟩
  have hx₀_icc : x₀ ∈ Set.Icc a₀ 2 := ⟨by dsimp [a₀]; linarith [hx₀.1], hx₀.2⟩
  have hnhds : Set.Icc a₀ 2 ∈ 𝓝[Set.Ioc (0 : ℝ) 2] x₀ :=
    mem_nhdsWithin.mpr ⟨Set.Ioi a₀, isOpen_Ioi, show a₀ < x₀ by dsimp [a₀]; linarith [hx₀.1],
      fun y hy ↦ ⟨hy.1.le, hy.2.2⟩⟩
  exact (hcd_icc x₀ hx₀_icc).mono_of_mem_nhdsWithin hnhds

/-- Preservation of `ContDiffOn ℝ 1` on `(0, 2]` under `backstepTransformPointwise`. -/
theorem contDiffOn_backstepTransformPointwise_one (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContDiffOn ℝ 1 (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ 1 (fun xh ↦ (backstepTransformPointwise lam Φ xh).1) (Set.Ioc (0 : ℝ) 2) ∧
      ContDiffOn ℝ 1 (fun xh ↦ (backstepTransformPointwise lam Φ xh).2) (Set.Ioc (0 : ℝ) 2) := by
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys_reg lam
  have hi1 := contDiffOn_volterraKernel_pair scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
    hsk1 hsk2 hΦ₁.continuousOn hΦ₂.continuousOn hΦ₁0 hΦ₂0
  have hi2 := contDiffOn_volterraKernel_pair scaledK_contDiff_one.2.2.1
    scaledK_contDiff_one.2.2.2 hsk3 hsk4 hΦ₁.continuousOn hΦ₂.continuousOn hΦ₁0 hΦ₂0
  have he1 : ContDiffOn ℝ 1 (fun xh : ℝ ↦ Real.exp (lam * xh)) (Set.Ioc (0 : ℝ) 2) :=
    ((contDiff_const.mul contDiff_id).exp).contDiffOn
  have he2 : ContDiffOn ℝ 1 (fun xh : ℝ ↦ Real.exp (-lam * xh)) (Set.Ioc (0 : ℝ) 2) :=
    ((contDiff_const.mul contDiff_id).exp).contDiffOn
  refine ⟨(he1.mul (hΦ₁.sub hi1)).congr fun xh _ ↦ by
      rw [backstepTransformPointwise_def],
    (he2.mul (hΦ₂.sub hi2)).congr fun xh _ ↦ by
      rw [backstepTransformPointwise_def]⟩

/-- Zero-tip decay preservation `\sqrt{\hat{x}}\,\mathcal{T}_\lambda \Phi(\hat{x}) \to 0` as
`\hat{x} \to 0^+`. -/
theorem tendsto_sqrt_mul_backstepTransformPointwise (lam : ℝ) {Φ : ℝ → ℝ × ℝ}
    (hΦ₁ : ContinuousOn (fun y ↦ (Φ y).1) (Set.Ioc (0 : ℝ) 2))
    (hΦ₂ : ContinuousOn (fun y ↦ (Φ y).2) (Set.Ioc (0 : ℝ) 2))
    (hΦ₁0 : Tendsto (fun y ↦ √y * (Φ y).1) (𝓝[>] 0) (𝓝 0))
    (hΦ₂0 : Tendsto (fun y ↦ √y * (Φ y).2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun xh ↦ √xh * (backstepTransformPointwise lam Φ xh).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun xh ↦ √xh * (backstepTransformPointwise lam Φ xh).2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hCpos, hC⟩ := kernel_abs_le_sqrt lam
  obtain ⟨hsk1, hsk2, hsk3, hsk4⟩ := kernel_sk_eq_phys_reg lam
  have hs₁ := continuousOn_sqrt_mul_of_tendsto_reg hΦ₁ hΦ₁0
  have hs₂ := continuousOn_sqrt_mul_of_tendsto_reg hΦ₂ hΦ₂0
  let E : ℝ := Real.exp (2 * |lam|)
  let G : ℝ → ℝ := fun y ↦ C * (|√y * (Φ y).1| + |√y * (Φ y).2|)
  have hG_cont : ContinuousOn G (Set.Icc 0 2) :=
    continuousOn_const.mul (hs₁.abs.add hs₂.abs)
  have hint_lim : Tendsto (fun xh : ℝ ↦ ∫ y in (0 : ℝ)..xh, G y) (𝓝[>] 0) (𝓝 0) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hG_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_two)
      (by rw [Set.uIcc_of_le zero_le_two]; exact ⟨le_rfl, zero_le_two⟩)
    rw [Set.uIcc_of_le zero_le_two] at hprim
    have h0 := (hprim 0 ⟨le_rfl, zero_le_two⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_two))
    simpa [intervalIntegral.integral_same] using h0
  have hexp_le : ∀ s : ℝ, |s| ≤ |lam| → ∀ xh ∈ Set.Ioo (0 : ℝ) 2, Real.exp (s * xh) ≤ E :=
    fun s hs xh hxh ↦ Real.exp_le_exp.mpr
      (calc s * xh ≤ |s| * xh := mul_le_mul_of_nonneg_right (le_abs_self s) hxh.1.le
        _ ≤ |lam| * 2 := mul_le_mul hs hxh.2.le hxh.1.le (abs_nonneg lam)
        _ = 2 * |lam| := by ring)
  have hker_int : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ sk₁ sk₂ K₁ K₂ : ℝ → ℝ → ℝ,
      ContDiff ℝ 1 (Function.uncurry sk₁) → ContDiff ℝ 1 (Function.uncurry sk₂) →
      (∀ x y, 0 < x → 0 ≤ y → K₁ x y = √(y / x) / x * sk₁ (lam * x) (y / x)) →
      (∀ x y, 0 < x → 0 ≤ y → K₂ x y = √(y / x) / x * sk₂ (lam * x) (y / x)) →
      (∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |K₁ x y| ≤ C * √(y / x)) →
      (∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |K₂ x y| ≤ C * √(y / x)) →
      √xh * |∫ y in (0 : ℝ)..xh, K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2| ≤
        ∫ y in (0 : ℝ)..xh, G y := by
    intro xh hxh sk₁ sk₂ K₁ K₂ hcd₁ hcd₂ hK₁ hK₂ hb₁ hb₂
    let F : ℝ → ℝ := fun y ↦
      skFactorReg lam sk₁ xh y * (√y * (Φ y).1) + skFactorReg lam sk₂ xh y * (√y * (Φ y).2)
    have hF_cont : ContinuousOn F (Set.Icc 0 xh) :=
      (((continuousOn_skFactorReg hcd₁ hxh.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun y (hy : y ∈ Set.Icc (0 : ℝ) xh) ↦
          ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩).mul
        (hs₁.mono (Set.Icc_subset_Icc_right hxh.2.le))).add
      (((continuousOn_skFactorReg hcd₂ hxh.1).comp (continuousOn_const.prodMk continuousOn_id)
        fun y (hy : y ∈ Set.Icc (0 : ℝ) xh) ↦
          ⟨⟨le_rfl, hxh.2.le⟩, ⟨hy.1, hy.2.trans hxh.2.le⟩⟩).mul
        (hs₂.mono (Set.Icc_subset_Icc_right hxh.2.le)))
    have hFeq : Set.EqOn (fun y ↦ K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2) F (Set.Icc 0 xh) := by
      intro y hy
      dsimp only [F]
      rw [physKernel_eq_skFactorReg hK₁ hxh.1 hy.1, physKernel_eq_skFactorReg hK₂ hxh.1 hy.1]
      ring
    have hI : IntervalIntegrable (fun y ↦ K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2)
        volume 0 xh :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxh.1.le).mpr
        (hF_cont.integrableOn_Icc.congr_fun (fun y hy ↦ (hFeq hy).symm) measurableSet_Icc)
    have hbd : ∀ y ∈ Set.Icc (0 : ℝ) xh,
        |K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2| ≤ (1 / √xh) * G y := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · have h01 : |K₁ xh 0| ≤ 0 := by simpa using hb₁ xh 0 hxh.1 hxh.2.le le_rfl hxh.1.le
        have h02 : |K₂ xh 0| ≤ 0 := by simpa using hb₂ xh 0 hxh.1 hxh.2.le le_rfl hxh.1.le
        have : K₁ xh 0 = 0 := abs_eq_zero.mp (le_antisymm h01 (abs_nonneg _))
        have : K₂ xh 0 = 0 := abs_eq_zero.mp (le_antisymm h02 (abs_nonneg _))
        simp [*, G]
      · have h1 := hb₁ xh y hxh.1 hxh.2.le hy.1 hy.2
        have h2 := hb₂ xh y hxh.1 hxh.2.le hy.1 hy.2
        rw [Real.sqrt_div hy.1] at h1 h2
        calc |K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2|
            ≤ |K₁ xh y| * |(Φ y).1| + |K₂ xh y| * |(Φ y).2| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ (C * (√y / √xh)) * |(Φ y).1| + (C * (√y / √xh)) * |(Φ y).2| := by gcongr
          _ = (1 / √xh) * (C * (|√y * (Φ y).1| + |√y * (Φ y).2|)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]; ring
    have hG_int_xh : IntervalIntegrable (fun y ↦ (1 / √xh) * G y) volume 0 xh :=
      ((hG_cont.mono (Set.Icc_subset_Icc_right hxh.2.le)).const_mul
        (1 / √xh)).intervalIntegrable_of_Icc hxh.1.le
    have hmono := intervalIntegral.integral_mono_on hxh.1.le hI.abs hG_int_xh hbd
    have habs := (intervalIntegral.abs_integral_le_integral_abs hxh.1.le).trans hmono
    rw [intervalIntegral.integral_const_mul] at habs
    have hsq_pos : 0 < √xh := Real.sqrt_pos.mpr hxh.1
    calc √xh * |∫ y in (0 : ℝ)..xh, K₁ xh y * (Φ y).1 + K₂ xh y * (Φ y).2|
        ≤ √xh * ((1 / √xh) * ∫ y in (0 : ℝ)..xh, G y) :=
          mul_le_mul_of_nonneg_left habs hsq_pos.le
      _ = ∫ y in (0 : ℝ)..xh, G y := by
          rw [← mul_assoc, mul_one_div_cancel hsq_pos.ne', one_mul]
  have hb_xx : ∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |kernelXX lam x y| ≤ C * √(y / x) :=
    fun x y hx1 hx2 hy1 hy2 ↦ by
      have h := hC x y hx1 hx2 hy1 hy2
      linarith [abs_nonneg (kernelXY lam x y), abs_nonneg (kernelYX lam x y),
        abs_nonneg (kernelYY lam x y)]
  have hb_xy : ∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |kernelXY lam x y| ≤ C * √(y / x) :=
    fun x y hx1 hx2 hy1 hy2 ↦ by
      have h := hC x y hx1 hx2 hy1 hy2
      linarith [abs_nonneg (kernelXX lam x y), abs_nonneg (kernelYX lam x y),
        abs_nonneg (kernelYY lam x y)]
  have hb_yx : ∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |kernelYX lam x y| ≤ C * √(y / x) :=
    fun x y hx1 hx2 hy1 hy2 ↦ by
      have h := hC x y hx1 hx2 hy1 hy2
      linarith [abs_nonneg (kernelXX lam x y), abs_nonneg (kernelXY lam x y),
        abs_nonneg (kernelYY lam x y)]
  have hb_yy : ∀ x y, 0 < x → x ≤ 2 → 0 ≤ y → y ≤ x → |kernelYY lam x y| ≤ C * √(y / x) :=
    fun x y hx1 hx2 hy1 hy2 ↦ by
      have h := hC x y hx1 hx2 hy1 hy2
      linarith [abs_nonneg (kernelXX lam x y), abs_nonneg (kernelXY lam x y),
        abs_nonneg (kernelYX lam x y)]
  constructor
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun xh ↦ E * (|√xh * (Φ xh).1| + ∫ y in (0 : ℝ)..xh, G y)) ?_ ?_ ?_)
    · filter_upwards with _; exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with xh hxh
      rw [Real.norm_eq_abs, backstepTransformPointwise_def]
      dsimp only
      have hexp : Real.exp (lam * xh) ≤ E := hexp_le lam le_rfl xh hxh
      have hsub : √xh * (Real.exp (lam * xh) * ((Φ xh).1 - ∫ y in (0 : ℝ)..xh,
            kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2)) =
          Real.exp (lam * xh) * (√xh * (Φ xh).1 - √xh * ∫ y in (0 : ℝ)..xh,
            kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2) := by ring
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hker := hker_int xh hxh scaledKXX scaledKXY (kernelXX lam) (kernelXY lam)
        scaledK_contDiff_one.1 scaledK_contDiff_one.2.1 hsk1 hsk2 hb_xx hb_xy
      calc Real.exp (lam * xh) * |√xh * (Φ xh).1 - √xh * ∫ y in (0 : ℝ)..xh,
              kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2|
          ≤ E * (|√xh * (Φ xh).1| + |√xh * ∫ y in (0 : ℝ)..xh,
              kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2|) :=
            mul_le_mul hexp (abs_sub _ _) (abs_nonneg _) (Real.exp_pos _).le
        _ = E * (|√xh * (Φ xh).1| + √xh * |∫ y in (0 : ℝ)..xh,
              kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2|) := by
            have hmul_abs : |√xh * ∫ y in (0 : ℝ)..xh,
                  kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2| =
                √xh * |∫ y in (0 : ℝ)..xh,
                  kernelXX lam xh y * (Φ y).1 + kernelXY lam xh y * (Φ y).2| := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg xh)]
            rw [hmul_abs]
        _ ≤ E * (|√xh * (Φ xh).1| + ∫ y in (0 : ℝ)..xh, G y) := by gcongr
    · simpa [abs_zero] using tendsto_const_nhds.mul ((hΦ₁0.abs).add hint_lim)
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun xh ↦ E * (|√xh * (Φ xh).2| + ∫ y in (0 : ℝ)..xh, G y)) ?_ ?_ ?_)
    · filter_upwards with _; exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with xh hxh
      rw [Real.norm_eq_abs, backstepTransformPointwise_def]
      dsimp only
      have hexp : Real.exp (-lam * xh) ≤ E := hexp_le (-lam) (by rw [abs_neg]) xh hxh
      have hsub : √xh * (Real.exp (-lam * xh) * ((Φ xh).2 - ∫ y in (0 : ℝ)..xh,
            kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2)) =
          Real.exp (-lam * xh) * (√xh * (Φ xh).2 - √xh * ∫ y in (0 : ℝ)..xh,
            kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2) := by ring
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hker := hker_int xh hxh scaledKYX scaledKYY (kernelYX lam) (kernelYY lam)
        scaledK_contDiff_one.2.2.1 scaledK_contDiff_one.2.2.2 hsk3 hsk4 hb_yx hb_yy
      calc Real.exp (-lam * xh) * |√xh * (Φ xh).2 - √xh * ∫ y in (0 : ℝ)..xh,
              kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2|
          ≤ E * (|√xh * (Φ xh).2| + |√xh * ∫ y in (0 : ℝ)..xh,
              kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2|) :=
            mul_le_mul hexp (abs_sub _ _) (abs_nonneg _) (Real.exp_pos _).le
        _ = E * (|√xh * (Φ xh).2| + √xh * |∫ y in (0 : ℝ)..xh,
              kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2|) := by
            have hmul_abs : |√xh * ∫ y in (0 : ℝ)..xh,
                  kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2| =
                √xh * |∫ y in (0 : ℝ)..xh,
                  kernelYX lam xh y * (Φ y).1 + kernelYY lam xh y * (Φ y).2| := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg xh)]
            rw [hmul_abs]
        _ ≤ E * (|√xh * (Φ xh).2| + ∫ y in (0 : ℝ)..xh, G y) := by gcongr
    · simpa [abs_zero] using tendsto_const_nhds.mul ((hΦ₂0.abs).add hint_lim)

/-- Extension of an interior derivative identity `deriv f = g` on `(0, b)` to `derivWithin f
(Ioc 0 b) = g` on all of `(0, b]` (including the right endpoint `b`) when `f ∈ C¹((0, b])` and `g`
is continuous on `(0, b]`. -/
theorem derivWithin_Ioc_eq_of_contDiffOn_one {b : ℝ} (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioc (0 : ℝ) b)) (hg : ContinuousOn g (Set.Ioc (0 : ℝ) b))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) b, deriv f x = g x) :
    ∀ x ∈ Set.Ioc (0 : ℝ) b, derivWithin f (Set.Ioc (0 : ℝ) b) x = g x := by
  have hdw_cont : ContinuousOn (derivWithin f (Set.Ioc (0 : ℝ) b)) (Set.Ioc (0 : ℝ) b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 b) le_rfl
  have hIoo : Set.EqOn (derivWithin f (Set.Ioc (0 : ℝ) b)) g (Set.Ioo (0 : ℝ) b) := fun x hx ↦ by
    rw [derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 b, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩), hd x hx]
  exact fun x hx ↦ hIoo.of_subset_closure hdw_cont hg Set.Ioo_subset_Ioc_self
    (Set.Ioc_subset_Icc_self.trans (closure_Ioo hb.ne).symm.subset) hx

/-- Regularity upgrade from `ContDiffOn ℝ 1` and an interior derivative identity `deriv f = g` on
`(0, b)` with `g ∈ C¹((0, b])` to `ContDiffOn ℝ 2 f (Ioc 0 b)` and right-endpoint derivative
`derivWithin f (Ioc 0 b) b = g b`. -/
theorem contDiffOn_two_of_contDiffOn_one_deriv_eq {b : ℝ} (hb : 0 < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ioc (0 : ℝ) b))
    (hg : ContDiffOn ℝ 1 g (Set.Ioc (0 : ℝ) b))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) b, deriv f x = g x) :
    ContDiffOn ℝ 2 f (Set.Ioc (0 : ℝ) b) ∧ derivWithin f (Set.Ioc (0 : ℝ) b) b = g b := by
  have hdw := derivWithin_Ioc_eq_of_contDiffOn_one hb hf hg.continuousOn hd
  refine ⟨?_, hdw b ⟨hb, le_rfl⟩⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 b)]
  exact ⟨hf.differentiableOn one_ne_zero, fun h ↦ by simp at h, hg.congr hdw⟩

/-! ### Section 4: Physical PDE Recovery (`eq:psiomega`, `eq:goal`, `eq:phispring`,
`eq:tgtbc`, `eq:tgtbcode`) -/

private lemma partialX_hasDerivAt_reg {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun ξ ↦ f ξ t) (fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) x := by
  have hmem : U ×ˢ V ∈ 𝓝 (x, t) := (hU.prod hV).mem_nhds ⟨hx, ht⟩
  have hf' := ((hf.contDiffAt hmem).differentiableAt one_ne_zero).hasFDerivAt
  have hγ : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hf'.comp_hasDerivAt_of_eq x hγ rfl

private lemma partialT_hasDerivAt_reg {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun σ ↦ f x σ) (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t := by
  have hmem : U ×ˢ V ∈ 𝓝 (x, t) := (hU.prod hV).mem_nhds ⟨hx, ht⟩
  have hf' := ((hf.contDiffAt hmem).differentiableAt one_ne_zero).hasFDerivAt
  have hγ : HasDerivAt (fun σ : ℝ ↦ (x, σ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hf'.comp_hasDerivAt_of_eq t hγ rfl

private lemma hasDerivAt_c2_partialX_reg {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (w : ℝ × ℝ) {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun ξ ↦ fderiv ℝ (Function.uncurry f) (ξ, t) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) w) x := by
  have hf12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hmem : U ×ˢ V ∈ 𝓝 (x, t) := (hU.prod hV).mem_nhds ⟨hx, ht⟩
  have hf2 := (((hf.fderiv_of_isOpen (hU.prod hV) hf12).contDiffAt hmem).differentiableAt
    one_ne_zero).hasFDerivAt
  have hγ : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hclm := (hf2.comp_hasDerivAt_of_eq x hγ rfl).clm_apply (hasDerivAt_const x w)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hclm

private lemma hasDerivAt_c2_partialT_reg {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (w : ℝ × ℝ) {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun σ ↦ fderiv ℝ (Function.uncurry f) (x, σ) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) w) t := by
  have hf12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hmem : U ×ˢ V ∈ 𝓝 (x, t) := (hU.prod hV).mem_nhds ⟨hx, ht⟩
  have hf2 := (((hf.fderiv_of_isOpen (hU.prod hV) hf12).contDiffAt hmem).differentiableAt
    one_ne_zero).hasFDerivAt
  have hγ : HasDerivAt (fun σ : ℝ ↦ (x, σ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hclm := (hf2.comp_hasDerivAt_of_eq t hγ rfl).clm_apply (hasDerivAt_const t w)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hclm

private lemma mixed_partials_eq_reg {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    deriv (fun σ ↦ deriv (fun ξ ↦ f ξ σ) x) t = deriv (fun ξ ↦ deriv (fun σ ↦ f ξ σ) t) x := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V) := hf.of_le (by norm_num)
  have hxt : HasDerivAt (fun σ ↦ deriv (fun ξ ↦ f ξ σ) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t :=
    (hasDerivAt_c2_partialT_reg hU hV hf (1, 0) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds ht) fun σ hσ ↦
        (partialX_hasDerivAt_reg hU hV hf1 hx hσ).deriv)
  have htx : HasDerivAt (fun ξ ↦ deriv (fun σ ↦ f ξ σ) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x :=
    (hasDerivAt_c2_partialX_reg hU hV hf (0, 1) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦
        (partialT_hasDerivAt_reg hU hV hf1 hξ ht).deriv)
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, t) :=
    (hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, ht⟩)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hxt.deriv, htx.deriv, hsymm.eq (0, 1) (1, 0)]

/-- Physical wave-equation recovery (`\eqref{eq:psiomega}` implies `\eqref{eq:goal}`): eliminating
`ω` from the first-order system `ω_t = \sqrt{x}\,\psi_x - \lambda \omega`,
`\psi_t = \sqrt{x}\,\omega_x + \omega/(2\sqrt{x}) - \lambda \psi` yields
`\psi_{tt} + 2\lambda \psi_t + \lambda^2 \psi = (x\,\psi_x)_x` on `(0, 1) × (0, T)`. -/
theorem psiomega_to_goal {lam T : ℝ} {ψ ω : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hω : ContDiffOn ℝ 2 (Function.uncurry ω) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hsys : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ ω x σ) t = √x * deriv (fun ξ ↦ ψ ξ t) x - lam * ω x t ∧
      deriv (fun σ ↦ ψ x σ) t =
        √x * deriv (fun ξ ↦ ω ξ t) x + ω x t / (2 * √x) - lam * ψ x t) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t +
          2 * lam * deriv (fun σ ↦ ψ x σ) t + lam ^ 2 * ψ x t =
        deriv (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ) x := by
  intro x hx t ht
  have hψ₁ := hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hω₁ := hω.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hωx_t : HasDerivAt (fun σ ↦ deriv (fun ξ ↦ ω ξ σ) x)
      (deriv (fun σ ↦ deriv (fun ξ ↦ ω ξ σ) x) t) t :=
    ((hasDerivAt_c2_partialT_reg isOpen_Ioo isOpen_Ioo hω (1, 0) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ ↦
        (partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hω₁ hx
          hσ).deriv)).differentiableAt.hasDerivAt
  have hω_t := partialT_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hω₁ hx ht
  have hψ_t := partialT_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx ht
  have hψt_ev : (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) =ᶠ[𝓝 t]
      fun σ ↦ √x * deriv (fun ξ ↦ ω ξ σ) x + ω x σ / (2 * √x) - lam * ψ x σ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with σ hσ
    exact (hsys x hx σ hσ).2
  have hψtt_eq : deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t =
      √x * deriv (fun σ ↦ deriv (fun ξ ↦ ω ξ σ) x) t +
        deriv (fun σ ↦ ω x σ) t / (2 * √x) - lam * deriv (fun σ ↦ ψ x σ) t := by
    rw [hψt_ev.deriv_eq]
    have hd : HasDerivAt
        (fun σ ↦ √x * deriv (fun ξ ↦ ω ξ σ) x + ω x σ / (2 * √x) - lam * ψ x σ)
        (√x * deriv (fun σ ↦ deriv (fun ξ ↦ ω ξ σ) x) t +
          deriv (fun σ ↦ ω x σ) t / (2 * √x) - lam * deriv (fun σ ↦ ψ x σ) t) t := by
      have hd0 := ((hωx_t.const_mul √x).add
        ((hω_t.congr_deriv rfl).div_const (2 * √x))).sub (hψ_t.const_mul lam)
      rw [← hω_t.deriv, ← hψ_t.deriv] at hd0
      exact hd0
    exact hd.deriv
  have hψx_x : HasDerivAt (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ)
      (deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x) x :=
    ((hasDerivAt_c2_partialX_reg isOpen_Ioo isOpen_Ioo hψ (1, 0) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun ξ hξ ↦
        (partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hξ
          ht).deriv)).differentiableAt.hasDerivAt
  have hω_x := partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hω₁ hx ht
  have hωt_ev : (fun ξ ↦ deriv (fun σ ↦ ω ξ σ) t) =ᶠ[𝓝 x]
      fun ξ ↦ √ξ * deriv (fun η ↦ ψ η t) ξ - lam * ω ξ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with ξ hξ
    exact (hsys ξ hξ t ht).1
  have hωtx_eq : deriv (fun ξ ↦ deriv (fun σ ↦ ω ξ σ) t) x =
      (1 / (2 * √x)) * deriv (fun η ↦ ψ η t) x +
        √x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x - lam * deriv (fun ξ ↦ ω ξ t) x := by
    rw [hωt_ev.deriv_eq]
    have hd : HasDerivAt (fun ξ ↦ √ξ * deriv (fun η ↦ ψ η t) ξ - lam * ω ξ t)
        ((1 / (2 * √x)) * deriv (fun η ↦ ψ η t) x +
          √x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x -
          lam * deriv (fun ξ ↦ ω ξ t) x) x := by
      have hd0 := ((Real.hasDerivAt_sqrt hx.1.ne').mul hψx_x).sub (hω_x.const_mul lam)
      rw [← hω_x.deriv] at hd0
      exact hd0
    exact hd.deriv
  have hflux_eq : deriv (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ) x =
      deriv (fun η ↦ ψ η t) x + x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x := by
    have hd : HasDerivAt (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ)
        (1 * deriv (fun η ↦ ψ η t) x + x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x) x :=
      (hasDerivAt_id x).mul hψx_x
    simpa using hd.deriv
  have hmix := mixed_partials_eq_reg isOpen_Ioo isOpen_Ioo hω hx ht
  obtain ⟨h1, h2⟩ := hsys x hx t ht
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hsq_sq : √x * √x = x := Real.mul_self_sqrt hx.1.le
  rw [hψtt_eq, hmix, hωtx_eq, h1, hflux_eq]
  calc √x * ((1 / (2 * √x)) * deriv (fun η ↦ ψ η t) x +
          √x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x - lam * deriv (fun ξ ↦ ω ξ t) x) +
        (√x * deriv (fun ξ ↦ ψ ξ t) x - lam * ω x t) / (2 * √x) -
        lam * deriv (fun σ ↦ ψ x σ) t +
        2 * lam * deriv (fun σ ↦ ψ x σ) t + lam ^ 2 * ψ x t
      = (√x * (1 / (2 * √x)) + √x / (2 * √x)) * deriv (fun η ↦ ψ η t) x +
          (√x * √x) * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x -
          lam * ((√x * deriv (fun ξ ↦ ω ξ t) x + ω x t / (2 * √x) - lam * ψ x t) -
            deriv (fun σ ↦ ψ x σ) t) := by
          field_simp [hsq_pos.ne']; ring
    _ = 1 * deriv (fun η ↦ ψ η t) x +
          x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x - lam * 0 := by
          have hhalf : √x * (1 / (2 * √x)) + √x / (2 * √x) = 1 := by
            field_simp [hsq_pos.ne']; ring
          rw [hhalf, hsq_sq, ← h2, sub_self]
    _ = deriv (fun η ↦ ψ η t) x + x * deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x := by ring

/-- Time-exponential shift equivalence between `\eqref{eq:goal}`--`\eqref{eq:goalbc}` and
`\eqref{eq:phispring}` for `\varphi(x, t) = e^{\lambda t} \psi(x, t)` (`thm:rapid`,
`chain05.tex:444-447`). -/
theorem psi_damped_to_phispring {c₀ lam T : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 (Function.uncurry ψ) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T)) :
    let φ : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (lam * t) * ψ x t
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ deriv (fun ρ ↦ φ x ρ) σ) t =
          deriv (fun ξ ↦ ξ * deriv (fun η ↦ φ η t) ξ) x ↔
        deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t +
            2 * lam * deriv (fun σ ↦ ψ x σ) t + lam ^ 2 * ψ x t =
          deriv (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ) x) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      Tendsto (fun x ↦ x * deriv (fun ξ ↦ φ ξ t) x) (𝓝[>] 0) (𝓝 0) ↔
        Tendsto (fun x ↦ x * deriv (fun ξ ↦ ψ ξ t) x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) T,
      derivWithin (fun ξ ↦ φ ξ t) (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1 t ↔
        derivWithin (fun ξ ↦ ψ ξ t) (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * ψ 1 t) := by
  intro φ
  have hψ_open : ContDiffOn ℝ 2 (Function.uncurry ψ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T) :=
    hψ.mono (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Subset.rfl)
  have hψ₁ : ContDiffOn ℝ 1 (Function.uncurry ψ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T) :=
    hψ_open.of_le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t ht
    have hE_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hψt_at := partialT_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx ht
    have hψtt_at : HasDerivAt (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ)
        (deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t) t :=
      ((hasDerivAt_c2_partialT_reg isOpen_Ioo isOpen_Ioo hψ_open (0, 1) hx ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ ↦
          (partialT_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx
            hσ).deriv)).differentiableAt.hasDerivAt
    have hφt_ev : (fun σ ↦ deriv (fun ρ ↦ φ x ρ) σ) =ᶠ[𝓝 t]
        fun σ ↦ Real.exp (lam * σ) * (deriv (fun ρ ↦ ψ x ρ) σ + lam * ψ x σ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with σ hσ
      have h1 : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * σ)) σ :=
        ((hasDerivAt_id σ).const_mul lam).exp.congr_deriv (by simp only [id_eq]; ring)
      have h2 :=
        (partialT_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx hσ).differentiableAt.hasDerivAt
      have h12 : HasDerivAt (fun ρ ↦ Real.exp (lam * ρ) * ψ x ρ)
          (lam * Real.exp (lam * σ) * ψ x σ +
            Real.exp (lam * σ) * deriv (fun ρ ↦ ψ x ρ) σ) σ :=
        h1.mul h2
      rw [show (fun ρ ↦ φ x ρ) = fun ρ ↦ Real.exp (lam * ρ) * ψ x ρ from rfl, h12.deriv]
      ring
    have hφtt : deriv (fun σ ↦ deriv (fun ρ ↦ φ x ρ) σ) t =
        Real.exp (lam * t) * (deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t +
          2 * lam * deriv (fun σ ↦ ψ x σ) t + lam ^ 2 * ψ x t) := by
      rw [hφt_ev.deriv_eq]
      have he : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * t)) t :=
        ((hasDerivAt_id t).const_mul lam).exp.congr_deriv (by simp only [id_eq]; ring)
      have hs := hψtt_at.add (hψt_at.differentiableAt.hasDerivAt.const_mul lam)
      have hes : HasDerivAt
          (fun σ ↦ Real.exp (lam * σ) * (deriv (fun ρ ↦ ψ x ρ) σ + lam * ψ x σ))
          (lam * Real.exp (lam * t) * (deriv (fun ρ ↦ ψ x ρ) t + lam * ψ x t) +
            Real.exp (lam * t) *
              (deriv (fun σ ↦ deriv (fun ρ ↦ ψ x ρ) σ) t + lam * deriv (fun σ ↦ ψ x σ) t)) t :=
        he.mul hs
      rw [hes.deriv]
      ring
    have hψx_at := partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx ht
    have hψxx_at : HasDerivAt (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ)
        (deriv (fun ξ ↦ deriv (fun η ↦ ψ η t) ξ) x) x :=
      ((hasDerivAt_c2_partialX_reg isOpen_Ioo isOpen_Ioo hψ_open (1, 0) hx ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun ξ hξ ↦
          (partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hξ
            ht).deriv)).differentiableAt.hasDerivAt
    have hφx_ev : (fun ξ ↦ ξ * deriv (fun η ↦ φ η t) ξ) =ᶠ[𝓝 x]
        fun ξ ↦ Real.exp (lam * t) * (ξ * deriv (fun η ↦ ψ η t) ξ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with ξ hξ
      have hd := (partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hξ ht).differentiableAt
      rw [show (fun η ↦ φ η t) = fun η ↦ Real.exp (lam * t) * ψ η t from rfl,
        deriv_const_mul _ hd]
      ring
    have hφxx : deriv (fun ξ ↦ ξ * deriv (fun η ↦ φ η t) ξ) x =
        Real.exp (lam * t) * deriv (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ) x := by
      have hdx : DifferentiableAt ℝ (fun ξ ↦ ξ * deriv (fun η ↦ ψ η t) ξ) x :=
        ((hasDerivAt_id x).mul hψxx_at).differentiableAt
      rw [hφx_ev.deriv_eq, deriv_const_mul _ hdx]
    rw [hφtt, hφxx, mul_right_inj' hE_pos.ne']
  · intro t ht
    have hE_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hev : (fun x ↦ x * deriv (fun ξ ↦ φ ξ t) x) =ᶠ[𝓝[>] 0]
        fun x ↦ Real.exp (lam * t) * (x * deriv (fun ξ ↦ ψ ξ t) x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hd := (partialX_hasDerivAt_reg isOpen_Ioo isOpen_Ioo hψ₁ hx ht).differentiableAt
      rw [show (fun ξ ↦ φ ξ t) = fun ξ ↦ Real.exp (lam * t) * ψ ξ t from rfl,
        deriv_const_mul _ hd]
      ring
    constructor
    · intro h
      have h' := (h.congr' hev).const_mul (Real.exp (-lam * t))
      have hid : ∀ s : ℝ, Real.exp (-lam * t) * (Real.exp (lam * t) * s) = s := fun s ↦ by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      simpa only [hid, mul_zero] using h'
    · intro h
      have h' := h.const_mul (Real.exp (lam * t))
      rw [mul_zero] at h'
      exact h'.congr' hev.symm
  · intro t ht
    have hE_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hslice : ContDiffOn ℝ 2 (fun ξ ↦ ψ ξ t) (Set.Ioc (0 : ℝ) 1) :=
      hψ.comp (contDiffOn_id.prodMk contDiffOn_const) fun ξ hξ ↦ ⟨hξ, ht⟩
    have hd_within : DifferentiableWithinAt ℝ (fun ξ ↦ ψ ξ t) (Set.Ioc (0 : ℝ) 1) 1 :=
      hslice.differentiableOn (by norm_num) 1 ⟨zero_lt_one, le_rfl⟩
    have hdw_eq : derivWithin (fun ξ ↦ φ ξ t) (Set.Ioc (0 : ℝ) 1) 1 =
        Real.exp (lam * t) * derivWithin (fun ξ ↦ ψ ξ t) (Set.Ioc (0 : ℝ) 1) 1 := by
      have h1 := (hd_within.hasDerivWithinAt.const_mul (Real.exp (lam * t))).derivWithin
        (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)
      exact h1
    change derivWithin (fun ξ ↦ φ ξ t) (Set.Ioc (0 : ℝ) 1) 1 =
        -c₀ * (Real.exp (lam * t) * ψ 1 t) ↔ _
    rw [hdw_eq,
      show -c₀ * (Real.exp (lam * t) * ψ 1 t) = Real.exp (lam * t) * (-c₀ * ψ 1 t) by ring,
      mul_right_inj' hE_pos.ne']

/-- Equivalence between the differentiated spring boundary condition `\eqref{eq:tgtbc}`
`\frac{d}{dt}[\omega_t(1, t) + \lambda \omega(1, t) + c_0 \psi(1, t)] = 0` and the boundary
ODE `\eqref{eq:tgtbcode}` `\dot\sigma + (\lambda + c_0)\sigma = 2 c_0 \beta(2, t)`,
`\alpha(2, t) = \sigma(t) - \beta(2, t)` (`chain05.tex:359-362`). -/
theorem tgtbc_time_deriv_iff_tgtbcode {c₀ lam : ℝ} {α2 β2 ω1 ω1t ψ1 ψ1t σ : ℝ → ℝ}
    {t ω1tt : ℝ}
    (hσ_sum : ∀ s, σ s = α2 s + β2 s)
    (hσ_ω : ∀ s, σ s = √2 * ω1t s)
    (hdiff_ψ : α2 t - β2 t = √2 * ψ1t t)
    (hω_dt : HasDerivAt ω1 (ω1t t) t)
    (hωt_dt : HasDerivAt ω1t ω1tt t)
    (hψ_dt : HasDerivAt ψ1 (ψ1t t) t) :
    HasDerivAt (fun s ↦ ω1t s + lam * ω1 s + c₀ * ψ1 s) 0 t ↔
      HasDerivAt σ (2 * c₀ * β2 t - (lam + c₀) * σ t) t ∧ α2 t = σ t - β2 t := by
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hα_eq : α2 t = σ t - β2 t := by linarith [hσ_sum t]
  have hlhs : HasDerivAt (fun s ↦ ω1t s + lam * ω1 s + c₀ * ψ1 s)
      (ω1tt + lam * ω1t t + c₀ * ψ1t t) t :=
    (hωt_dt.add (hω_dt.const_mul lam)).add (hψ_dt.const_mul c₀)
  have hσ_der : HasDerivAt σ (√2 * ω1tt) t := by
    have heq : σ = fun s ↦ √2 * ω1t s := funext hσ_ω
    rw [heq]; exact hωt_dt.const_mul √2
  constructor
  · intro h0
    have hval : ω1tt + lam * ω1t t + c₀ * ψ1t t = 0 := hlhs.unique h0
    have hσ_val : √2 * ω1tt = 2 * c₀ * β2 t - (lam + c₀) * σ t := by
      have hmul : √2 * (ω1tt + lam * ω1t t + c₀ * ψ1t t) = 0 := by rw [hval, mul_zero]
      rw [mul_add, mul_add, ← mul_assoc, mul_comm √2 lam, mul_assoc lam √2 (ω1t t), ← hσ_ω t,
        ← mul_assoc, mul_comm √2 c₀, mul_assoc c₀ √2 (ψ1t t), ← hdiff_ψ] at hmul
      linear_combination hmul + c₀ * hσ_sum t
    exact ⟨hσ_val ▸ hσ_der, hα_eq⟩
  · rintro ⟨hσ_ode, _⟩
    have hvalσ : √2 * ω1tt = 2 * c₀ * β2 t - (lam + c₀) * σ t := hσ_der.unique hσ_ode
    have hval : ω1tt + lam * ω1t t + c₀ * ψ1t t = 0 := by
      apply mul_left_cancel₀ hs2
      rw [mul_zero, mul_add, mul_add, hvalσ,
        show √2 * (lam * ω1t t) = lam * (√2 * ω1t t) by ring, ← hσ_ω t,
        show √2 * (c₀ * ψ1t t) = c₀ * (√2 * ψ1t t) by ring, ← hdiff_ψ]
      linear_combination -c₀ * hσ_sum t
    exact hval ▸ hlhs

end Papers.arxiv_2609_14947
