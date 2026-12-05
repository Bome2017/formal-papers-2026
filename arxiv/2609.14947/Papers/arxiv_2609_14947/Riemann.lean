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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_14947.ChainSpaces
public import Papers.arxiv_2609_14947.Defs
public import Papers.arxiv_2609_14947.RiemannFocusing

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riemann Coordinates, Energy Isometry, and Focusing Remark

Formalizes Section 2 of the paper:
- The $\mathcal{X}$ supremum norm \eqref{eq:supnorm} (via `RiemannFocusing`), the regular state
  class $\mathcal{X}_0$ (Definition `def:class`) with tip equivalence \eqref{eq:class}, and the
  energy domination $2E \le \|Z\|_{\mathcal{X}}^2$.
- Remark `rem:focusing`: cone singularity at the center of the disk when $u_{\hat{x}}(0) \ne 0$,
  and focusing amplification via the Abel lift and backward light-cone energy uniqueness on
  $0 < r < 1 - t$ (`no_supNorm_estimate`, re-exported from `RiemannFocusing`).
- Lemma `lem:riemann`: $C^2$ PDE equivalences across \eqref{eq:plant}, \eqref{eq:physical},
  \eqref{eq:zyscaled}, \eqref{eq:xietax}, \eqref{eq:sysxieta}, \eqref{eq:sys}, and the impulse
  displacement realization \eqref{eq:impulse}--\eqref{eq:uwsystem}; the isometric equivalence
  `riemannL2Equiv : WithLp 2 (L2Chain × L2Chain) ≃ₗᵢ[ℝ] L2RiemannPair` and \eqref{eq:isometry};
  and tip asymptotics \eqref{eq:tipbehavior}.
- Remark `rem:hardy` (radial 2D disk Laplacian) and Remark `rem:invariant` (diagonal rescaling
  ODE, invariant coupling product \eqref{eq:product}, and unboundedness on $(0, 2)$).

## Standard axioms

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Interval ContDiff

namespace Papers.arxiv_2609_14947

/-! ### Regular state class `def:class`, tip condition `eq:class`, and `2E ≤ ‖Z‖_𝒳^2` -/

/-- Regular state class $\mathcal{X}_0$ of Definition `def:class`: $u_{\hat{x}}, u_t$ continuous
on $[0, 2]$ and $u_{\hat{x}}(0) = 0$. -/
@[expose] def ClassX0State (ux ut : ℝ → ℝ) : Prop :=
  ContinuousOn ux (Set.Icc (0 : ℝ) 2) ∧ ContinuousOn ut (Set.Icc (0 : ℝ) 2) ∧ ux 0 = 0

/-- Characterization of `ClassX0State`. -/
@[simp]
theorem classX0State_iff (ux ut : ℝ → ℝ) :
    ClassX0State ux ut ↔
      ContinuousOn ux (Set.Icc (0 : ℝ) 2) ∧ ContinuousOn ut (Set.Icc (0 : ℝ) 2) ∧ ux 0 = 0 :=
  Iff.rfl

/-- Every `ClassX0State` has finite $\mathcal{X}$-norm. -/
theorem ClassX0State.isSupNormBounded {ux ut : ℝ → ℝ} (h : ClassX0State ux ut) :
    IsSupNormBounded ux ut :=
  IsSupNormBounded.of_continuousOn h.1 h.2.1

private theorem tendsto_xhCoord_nhdsGT_zero :
    Tendsto xhCoord (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 2] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h2 : Continuous (fun x : ℝ ↦ 2 * √x) := continuous_const.mul Real.continuous_sqrt
    rw [show xhCoord = fun x : ℝ ↦ 2 * √x from funext xhCoord_def]
    simpa [Real.sqrt_zero, mul_zero] using
      (h2.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hs : √x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2.le
    refine ⟨by rw [xhCoord_def]; exact mul_nonneg zero_le_two (Real.sqrt_nonneg x), ?_⟩
    calc xhCoord x = 2 * √x := xhCoord_def x
      _ ≤ 2 * 1 := by linarith
      _ = 2 := by norm_num

/-- Tip regularity equivalence \eqref{eq:class}: for continuous $u_{\hat{x}}$ on $[0, 2]$,
$u_{\hat{x}}(0) = 0$ if and only if $\lim_{x \to 0^+} \sqrt{x} \bigl(\frac{1}{\sqrt{x}}
u_{\hat{x}}(2\sqrt{x})\bigr) = 0$. -/
theorem tip_zero_iff_tendsto_mul_div {ux : ℝ → ℝ} (hux : ContinuousOn ux (Set.Icc (0 : ℝ) 2)) :
    ux 0 = 0 ↔
      Tendsto (fun x ↦ √x * ((1 / √x) * ux (xhCoord x))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim_ux : Tendsto (fun x ↦ ux (xhCoord x)) (𝓝[>] (0 : ℝ)) (𝓝 (ux 0)) :=
    (hux 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto.comp tendsto_xhCoord_nhdsGT_zero
  have hlim : Tendsto (fun x ↦ √x * ((1 / √x) * ux (xhCoord x))) (𝓝[>] (0 : ℝ)) (𝓝 (ux 0)) := by
    refine hlim_ux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hsq : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hsq]
  exact ⟨fun h0 ↦ by simpa [h0] using hlim, fun h0 ↦ tendsto_nhds_unique hlim h0⟩

/-- Tip regularity equivalence \eqref{eq:class} in terms of physical derivative $u_x(x)$: when
$u_{\hat{x}}(2\sqrt{x}) = \sqrt{x}\,u'(x)$ on $(0, 1)$, $u_{\hat{x}}(0) = 0$ iff
$\lim_{x \to 0^+} \sqrt{x}\,u'(x) = 0$. -/
theorem tip_zero_iff_tendsto_sqrt_mul_deriv {ux u : ℝ → ℝ}
    (hux : ContinuousOn ux (Set.Icc (0 : ℝ) 2))
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ux (xhCoord x) = √x * deriv u x) :
    ux 0 = 0 ↔ Tendsto (fun x ↦ √x * deriv u x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tip_zero_iff_tendsto_mul_div hux]
  refine Filter.tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hsq : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  rw [← hrel x hx]; field_simp [hsq]

/-- Energy domination $2E \le \|Z\|_{\mathcal{X}}^2$ on $(0, 1)$ in physical coordinates. -/
theorem two_mul_energy_le_riemannSupNorm_sq {ux ut ux_phys ut_phys : ℝ → ℝ}
    (hbdd : IsSupNormBounded ux ut)
    (hux : ∀ x ∈ Set.Ioo (0 : ℝ) 1, √x * ux_phys x = ux (xhCoord x))
    (hut : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ut_phys x = ut (xhCoord x))
    (hint : IntegrableOn (fun x ↦ x * ux_phys x ^ 2 + ut_phys x ^ 2) (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (x * ux_phys x ^ 2 + ut_phys x ^ 2) ≤
      (riemannSupNorm ux ut) ^ 2 := by
  have hle : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * ux_phys x ^ 2 + ut_phys x ^ 2 ≤ (riemannSupNorm ux ut) ^ 2 := fun x hx ↦ by
    have hsq : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
    have hxh_mem : xhCoord x ∈ Set.Ioo (0 : ℝ) 2 := ⟨by simp [xhCoord_def, hx.1], by
      calc xhCoord x = 2 * √x := xhCoord_def x
        _ < 2 * 1 := by linarith
        _ = 2 := by norm_num⟩
    have hsup := abs_add_le_riemannSupNorm hbdd hxh_mem
    have hsq_eq : x * ux_phys x ^ 2 + ut_phys x ^ 2 =
        (ux (xhCoord x)) ^ 2 + (ut (xhCoord x)) ^ 2 := by
      rw [← hux x hx, ← hut x hx, mul_pow, Real.sq_sqrt hx.1.le]
    rw [hsq_eq]
    calc (ux (xhCoord x)) ^ 2 + (ut (xhCoord x)) ^ 2
        = |ux (xhCoord x)| ^ 2 + |ut (xhCoord x)| ^ 2 := by simp [sq_abs]
      _ ≤ (|ux (xhCoord x)| + |ut (xhCoord x)|) ^ 2 := by
          nlinarith [abs_nonneg (ux (xhCoord x)), abs_nonneg (ut (xhCoord x))]
      _ ≤ (riemannSupNorm ux ut) ^ 2 := pow_le_pow_left₀ (by positivity) hsup 2
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (riemannSupNorm ux ut) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine (setIntegral_mono_on hint hconst_int measurableSet_Ioo hle).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- Energy domination $2E = \int_0^2 \frac{\hat{x}}{2}(u_{\hat{x}}^2 + u_t^2)\,d\hat{x} \le
\|Z\|_{\mathcal{X}}^2$ directly in $\hat{x} \in (0, 2)$. -/
theorem two_mul_energy_le_riemannSupNorm_sq_xh {ux ut : ℝ → ℝ}
    (hbdd : IsSupNormBounded ux ut)
    (hint : IntegrableOn (fun xh ↦ (xh / 2) * (ux xh ^ 2 + ut xh ^ 2))
      (Set.Ioo (0 : ℝ) 2) volume) :
    ∫ xh in Set.Ioo (0 : ℝ) 2, (xh / 2) * (ux xh ^ 2 + ut xh ^ 2) ≤
      (riemannSupNorm ux ut) ^ 2 := by
  let C : ℝ := (riemannSupNorm ux ut) ^ 2
  have hle : ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      (xh / 2) * (ux xh ^ 2 + ut xh ^ 2) ≤ (xh / 2) * C := fun xh hxh ↦ by
    have hsup := abs_add_le_riemannSupNorm hbdd hxh
    have hsum : ux xh ^ 2 + ut xh ^ 2 ≤ C := by
      calc ux xh ^ 2 + ut xh ^ 2 = |ux xh| ^ 2 + |ut xh| ^ 2 := by simp [sq_abs]
        _ ≤ (|ux xh| + |ut xh|) ^ 2 := by nlinarith [abs_nonneg (ux xh), abs_nonneg (ut xh)]
        _ ≤ C := pow_le_pow_left₀ (by positivity) hsup 2
    exact mul_le_mul_of_nonneg_left hsum (by linarith [hxh.1])
  have hint_rhs : IntegrableOn (fun xh ↦ (xh / 2) * C) (Set.Ioo (0 : ℝ) 2) volume :=
    ((continuous_id.div_const 2).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  refine (setIntegral_mono_on hint hint_rhs measurableSet_Ioo hle).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (fun t ↦ t ^ 2 / 4 * C) ((x / 2) * C) x :=
    fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 4).mul_const C).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv x (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hx))
    (((continuous_id.div_const 2).mul continuous_const).intervalIntegrable 0 2)]
  norm_num [C]

/-! ### Cone geometry at the disk center (`rem:focusing`) -/

/-- Cone exclusion from $\mathcal{X}_0$: if $u$ has nonzero right derivative $a \ne 0$ at $0$
and is differentiable on $(0, 2)$, then $(u', u_t) \notin \mathcal{X}_0$. -/
theorem not_classX0State_of_cone {u ut : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hderiv0 : HasDerivWithinAt u a (Set.Ici (0 : ℝ)) 0)
    (hdiff : ∀ r ∈ Set.Ioo (0 : ℝ) 2, DifferentiableAt ℝ u r) :
    ¬ ClassX0State (deriv u) ut := by
  intro hX0
  have ha2 : 0 < |a| / 2 := by positivity
  have hlim_deriv : Tendsto (deriv u) (𝓝[Set.Icc (0 : ℝ) 2] 0) (𝓝 0) := by
    simpa [hX0.2.2] using (hX0.1 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto
  have hslope : Tendsto (fun h : ℝ ↦ (h - 0)⁻¹ * (u h - u 0)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {0} := fun x hx ↦ ⟨hx.le, ne_of_gt hx⟩
    exact ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv0).mono_left
      (nhdsWithin_mono 0 hsub)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [slope_def_field, div_eq_mul_inv, mul_comm])
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_deriv hslope
  obtain ⟨δ₁, hδ₁, hB₁⟩ := hlim_deriv (|a| / 2) ha2
  obtain ⟨δ₂, hδ₂, hB₂⟩ := hslope (|a| / 2) ha2
  let h : ℝ := min (min δ₁ δ₂) 2 / 2
  have hh_pos : 0 < h := by positivity
  have hh_lt2 : h < 2 := by
    have hle : min (min δ₁ δ₂) 2 ≤ 2 := min_le_right _ _; dsimp [h]; linarith
  have hh_ltδ₁ : h < δ₁ := by
    have hle : min (min δ₁ δ₂) 2 ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [h]; linarith
  have hh_ltδ₂ : h < δ₂ := by
    have hle : min (min δ₁ δ₂) 2 ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [h]; linarith
  have hu_cont : ContinuousOn u (Set.Icc 0 h) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact hderiv0.continuousWithinAt.mono (fun y hy ↦ hy.1)
    · exact (hdiff r ⟨hr_pos, hr.2.trans_lt hh_lt2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope u (deriv u) hh_pos hu_cont
    fun r hr ↦ (hdiff r ⟨hr.1, hr.2.trans hh_lt2⟩).hasDerivAt
  have h1 : |deriv u c| < |a| / 2 := by
    have hcd : dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hh_ltδ₁
    simpa [Real.dist_eq] using hB₁ ⟨hc.1.le, (hc.2.trans hh_lt2).le⟩ hcd
  have h2 : |h⁻¹ * (u h - u 0) - a| < |a| / 2 := by
    have hhd : dist h 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_ltδ₂
    simpa [Real.dist_eq, sub_zero] using hB₂ hh_pos hhd
  have h3 : |a| / 2 < |h⁻¹ * (u h - u 0)| := by
    have htri := abs_sub_abs_le_abs_sub a (h⁻¹ * (u h - u 0))
    rw [abs_sub_comm] at htri; linarith
  have h4 : (u h - u 0) / (h - 0) = h⁻¹ * (u h - u 0) := by rw [sub_zero, div_eq_inv_mul]
  rw [hceq, h4] at h1; linarith

/-- Even when $u_{\hat{x}}(0) \ne 0$ (a cone outside $\mathcal{X}_0$), boundedness of
$u_{\hat{x}}$ on $[0, 2]$ still yields the tip boundary condition $\lim_{x \to 0^+} x u_x(x) = 0$
and finite strain energy $\int_0^1 x u_x(x)^2\,dx < \infty$. -/
theorem cone_tip_and_energy {u ux : ℝ → ℝ}
    (hux_cont : ContinuousOn ux (Set.Icc (0 : ℝ) 2))
    (hderiv : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt u (ux xh) xh) :
    let u_phys : ℝ → ℝ := fun x ↦ u (xhCoord x)
    Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      IntegrableOn (fun x ↦ x * (deriv u_phys x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  intro u_phys
  have hderiv_phys : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv u_phys x = ux (xhCoord x) / √x := fun x hx ↦ by
    have hsq : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
    have hxh_mem : xhCoord x ∈ Set.Ioo (0 : ℝ) 2 := ⟨by simp [xhCoord_def, hx.1], by
      calc xhCoord x = 2 * √x := xhCoord_def x
        _ < 2 * 1 := by linarith
        _ = 2 := by norm_num⟩
    have hxh_deriv : HasDerivAt xhCoord (1 / √x) x := by
      have hsq_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
      rw [show xhCoord = fun y : ℝ ↦ 2 * √y from funext xhCoord_def]
      exact ((Real.hasDerivAt_sqrt hx.1.ne').const_mul 2).congr_deriv
        (by field_simp [hsq_ne])
    have hcomp := (hderiv (xhCoord x) hxh_mem).comp x hxh_deriv
    rw [show u_phys = u ∘ xhCoord from rfl, hcomp.deriv]
    ring
  refine ⟨?_, ?_⟩
  · have hlim_mul : Tendsto (fun x : ℝ ↦ √x * ux (xhCoord x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hux0 : Tendsto (fun x ↦ ux (xhCoord x)) (𝓝[>] (0 : ℝ)) (𝓝 (ux 0)) :=
        (hux_cont 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto.comp tendsto_xhCoord_nhdsGT_zero
      have hsq0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
      simpa [zero_mul] using hsq0.mul hux0
    refine hlim_mul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hsq_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    have hx_eq : x = √x * √x := (Real.mul_self_sqrt hx.1.le).symm
    rw [hderiv_phys x hx]
    calc √x * ux (xhCoord x) = (√x * √x) * (ux (xhCoord x) / √x) := by field_simp [hsq_ne]
      _ = x * (ux (xhCoord x) / √x) := by rw [← hx_eq]
  · have hcont_integrand : ContinuousOn (fun x ↦ (ux (xhCoord x)) ^ 2) (Set.Icc (0 : ℝ) 1) := by
      have hmap : Set.MapsTo xhCoord (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 2) := fun x hx ↦ by
        have hsq : √x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2
        exact ⟨by rw [xhCoord_def]; exact mul_nonneg zero_le_two (Real.sqrt_nonneg x), by
          calc xhCoord x = 2 * √x := xhCoord_def x
            _ ≤ 2 * 1 := by linarith
            _ = 2 := by norm_num⟩
      have hxh_cont : Continuous xhCoord := by
        rw [show xhCoord = fun x : ℝ ↦ 2 * √x from funext xhCoord_def]
        exact continuous_const.mul Real.continuous_sqrt
      exact (hux_cont.comp hxh_cont.continuousOn hmap).pow 2
    refine (hcont_integrand.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioo
    rw [hderiv_phys x hx, div_pow, Real.sq_sqrt hx.1.le]; field_simp [hx.1.ne']

/-- Cone singularity of the 2D radial disk extension $(x_1, x_2) \mapsto u(\sqrt{x_1^2 + x_2^2})$
when $u_{\hat{x}}(0) = a \ne 0$: the lifted field is not Fréchet differentiable at $(0, 0)$. -/
theorem not_differentiableAt_radialDisk_of_cone {u : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hderiv0 : HasDerivWithinAt u a (Set.Ici (0 : ℝ)) 0) :
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u √(p.1 ^ 2 + p.2 ^ 2)) (0, 0) := by
  intro hdiff
  let U : ℝ × ℝ → ℝ := fun p ↦ u √(p.1 ^ 2 + p.2 ^ 2)
  have hγ : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hUγ : HasDerivAt (fun t : ℝ ↦ U (t, 0)) (fderiv ℝ U (0, 0) (1, 0)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ rfl
  have hpos : HasDerivWithinAt (fun t : ℝ ↦ U (t, 0)) a (Set.Ici (0 : ℝ)) 0 :=
    hderiv0.congr (fun t (ht : 0 ≤ t) ↦ by simp [U, Real.sqrt_sq ht]) (by simp [U])
  have hneg : HasDerivWithinAt (fun t : ℝ ↦ U (t, 0)) (-a) (Set.Iic (0 : ℝ)) 0 := by
    have hneg_id : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivAt_neg 0).hasDerivWithinAt
    have hmap : Set.MapsTo (fun t : ℝ ↦ -t) (Set.Iic (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
      fun t (ht : t ≤ 0) ↦ neg_nonneg.mpr ht
    have hderiv0' : HasDerivWithinAt u a (Set.Ici (0 : ℝ)) (-0) := by simpa using hderiv0
    have hc : HasDerivWithinAt (fun t : ℝ ↦ U (t, 0)) (a * -1) (Set.Iic 0) 0 :=
      (hderiv0'.comp 0 hneg_id hmap).congr
        (fun t (ht : t ≤ 0) ↦ by
          change u √(t ^ 2 + 0 ^ 2) = u (-t)
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos ht])
        (by simp [U])
    simpa using hc
  have h1 : fderiv ℝ U (0, 0) (1, 0) = a := by
    rw [← hUγ.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
      hpos.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have h2 : fderiv ℝ U (0, 0) (1, 0) = -a := by
    rw [← hUγ.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
      hneg.derivWithin (uniqueDiffWithinAt_Iic 0)]
  exact ha (by linarith)

/-! ### Lemma `lem:riemann` — PDE equivalences `eq:plant` through `eq:uwsystem` -/

/-- Physical tension force $\tau = x\,u_x$ of \eqref{eq:physical}. -/
@[expose] def chainStrain (x ux : ℝ) : ℝ := x * ux

/-- Physical velocity $v = u_t$ of \eqref{eq:physical}. -/
@[expose] def chainVel (ut : ℝ) : ℝ := ut

/-- Scaled strain $y = \tau / \sqrt{x} = \sqrt{x}\,u_x$ of \eqref{eq:zyscaled}. -/
@[expose] def chainY (x ux : ℝ) : ℝ := √x * ux

/-- Symmetric characteristic variable $\xi = (v + y) / 2$ of \eqref{eq:xietax}. -/
@[expose] def chainXi (x ux ut : ℝ) : ℝ := (ut + √x * ux) / 2

/-- Antisymmetric characteristic variable $\eta = (y - v) / 2$ of \eqref{eq:xietax}. -/
@[expose] def chainEta (x ux ut : ℝ) : ℝ := (√x * ux - ut) / 2

/-- Impulse potential $p(x, t) = \int_0^x u_t(s, t)\,ds$ of \eqref{eq:impulse}. -/
@[expose] def impulsePotential (ut : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, ut s t

/-- Impulse companion state $w(x, t) = p(x, t) / \sqrt{x}$ of \eqref{eq:wdef}. -/
@[expose] def impulseCompanion (ut : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  impulsePotential ut x t / √x

@[simp] theorem chainStrain_apply (x ux : ℝ) : chainStrain x ux = x * ux := rfl
@[simp] theorem chainVel_apply (ut : ℝ) : chainVel ut = ut := rfl
@[simp] theorem chainY_apply (x ux : ℝ) : chainY x ux = √x * ux := rfl
@[simp] theorem chainXi_apply (x ux ut : ℝ) : chainXi x ux ut = (ut + √x * ux) / 2 := rfl
@[simp] theorem chainEta_apply (x ux ut : ℝ) : chainEta x ux ut = (√x * ux - ut) / 2 := rfl
@[simp] theorem impulsePotential_zero (ut : ℝ → ℝ → ℝ) (t : ℝ) :
    impulsePotential ut 0 t = 0 := intervalIntegral.integral_same

private theorem riemannXiBarXhPointwise_eq_expr (xh ux ut : ℝ) :
    riemannXiBarXhPointwise xh ux ut = √xh / 2 * (ux + ut) := rfl

private theorem riemannEtaBarXhPointwise_eq_expr (xh ux ut : ℝ) :
    riemannEtaBarXhPointwise xh ux ut = √xh / 2 * (ux - ut) := rfl

/-- Relation $\bar{\xi} = \sqrt{\hat{x}}\,\xi$ between \eqref{eq:riemanndef} and
\eqref{eq:xietax} for $x > 0$. -/
theorem riemannXiBarPointwise_eq_xh_chainXi {x : ℝ} (hx : 0 < x) (ux ut : ℝ) :
    riemannXiBarPointwise x (√x * ux) ut = √(xhCoord x) * chainXi x ux ut := by
  rw [riemannXiBarPointwise_eq_xh hx.le, riemannXiBarXhPointwise_eq_expr, chainXi_apply]; ring

/-- Relation $\bar{\eta} = \sqrt{\hat{x}}\,\eta$ between \eqref{eq:riemanndef} and
\eqref{eq:xietax} for $x > 0$. -/
theorem riemannEtaBarPointwise_eq_xh_chainEta {x : ℝ} (hx : 0 < x) (ux ut : ℝ) :
    riemannEtaBarPointwise x (√x * ux) ut = √(xhCoord x) * chainEta x ux ut := by
  rw [riemannEtaBarPointwise_eq_xh hx.le, riemannEtaBarXhPointwise_eq_expr, chainEta_apply]; ring

private theorem partialX_hasDerivAt {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun ξ ↦ f ξ t) (fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) x :=
  ((hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, ht⟩)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)) rfl

private theorem partialT_hasDerivAt {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun σ ↦ f x σ) (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t :=
  ((hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, ht⟩)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)) rfl

private theorem hasDerivAt_c2_partialX {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (w : ℝ × ℝ) {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun ξ ↦ fderiv ℝ (Function.uncurry f) (ξ, t) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) w) x := by
  have hmem : (x, t) ∈ U ×ˢ V := ⟨hx, ht⟩
  have hf2 := ((hf.fderiv_of_isOpen (hU.prod hV) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
    ((hU.prod hV).mem_nhds hmem)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hγ : HasDerivAt (fun ξ : ℝ ↦ (ξ, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have hclm := (hf2.comp_hasDerivAt_of_eq x hγ rfl).clm_apply (hasDerivAt_const x w)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hclm

private theorem hasDerivAt_c2_partialT {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (w : ℝ × ℝ) {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    HasDerivAt (fun σ ↦ fderiv ℝ (Function.uncurry f) (x, σ) w)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) w) t := by
  have hmem : (x, t) ∈ U ×ˢ V := ⟨hx, ht⟩
  have hf2 := ((hf.fderiv_of_isOpen (hU.prod hV) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
    ((hU.prod hV).mem_nhds hmem)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hγ : HasDerivAt (fun σ : ℝ ↦ (x, σ)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hclm := (hf2.comp_hasDerivAt_of_eq t hγ rfl).clm_apply (hasDerivAt_const t w)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm
  exact hclm

private theorem mixed_partials_eq_of_contDiffOn {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    deriv (fun σ ↦ deriv (fun ξ ↦ f ξ σ) x) t = deriv (fun ξ ↦ deriv (fun σ ↦ f ξ σ) t) x := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ V) := hf.of_le (by norm_num)
  have hxt : HasDerivAt (fun σ ↦ deriv (fun ξ ↦ f ξ σ) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t :=
    (hasDerivAt_c2_partialT hU hV hf (1, 0) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds ht) fun σ hσ ↦
        (partialX_hasDerivAt hU hV hf1 hx hσ).deriv)
  have htx : HasDerivAt (fun ξ ↦ deriv (fun σ ↦ f ξ σ) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x :=
    (hasDerivAt_c2_partialX hU hV hf (0, 1) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦
        (partialT_hasDerivAt hU hV hf1 hξ ht).deriv)
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, t) :=
    (hf.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, ht⟩)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [hxt.deriv, htx.deriv, hsymm.eq (0, 1) (1, 0)]

/-- Heavy chain PDE \eqref{eq:plant} in first-order acoustic form \eqref{eq:physical} with
$\tau = x u_x$ and $v = u_t$. -/
theorem plant_to_physical {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hpde : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ deriv (fun ρ ↦ u x ρ) σ) t =
        deriv (fun ξ ↦ ξ * deriv (fun η ↦ u η t) ξ) x) :
    let τ : ℝ → ℝ → ℝ := fun x t ↦ chainStrain x (deriv (fun ξ ↦ u ξ t) x)
    let v : ℝ → ℝ → ℝ := fun x t ↦ chainVel (deriv (fun σ ↦ u x σ) t)
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ τ x σ) t = x * deriv (fun ξ ↦ v ξ t) x ∧
        deriv (fun σ ↦ v x σ) t = deriv (fun ξ ↦ τ ξ t) x := by
  intro τ v x hx t ht
  have hu1 := hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hux_diff : DifferentiableAt ℝ (fun σ ↦ deriv (fun ξ ↦ u ξ σ) x) t :=
    ((hasDerivAt_c2_partialT isOpen_Ioo isOpen_Ioo hu (1, 0) hx ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun σ hσ ↦
        (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hu1 hx hσ).deriv)).differentiableAt
  refine ⟨?_, hpde x hx t ht⟩
  have hτ_eq : (fun σ ↦ τ x σ) = fun σ ↦ x * deriv (fun ξ ↦ u ξ σ) x := rfl
  have hv_eq : (fun ξ ↦ v ξ t) = fun ξ ↦ deriv (fun σ ↦ u ξ σ) t := rfl
  rw [hτ_eq, hv_eq, deriv_const_mul x hux_diff,
    mixed_partials_eq_of_contDiffOn isOpen_Ioo isOpen_Ioo hu hx ht]

/-- Scaled force system \eqref{eq:zyscaled} from \eqref{eq:physical} under
$y = \tau / \sqrt{x}$. -/
theorem physical_to_zyscaled {τ v : ℝ → ℝ → ℝ} {T : ℝ}
    (hτ : ContDiffOn ℝ 1 (Function.uncurry τ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hphys : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ τ x σ) t = x * deriv (fun ξ ↦ v ξ t) x ∧
        deriv (fun σ ↦ v x σ) t = deriv (fun ξ ↦ τ ξ t) x) :
    let y : ℝ → ℝ → ℝ := fun x t ↦ τ x t / √x
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ y x σ) t = √x * deriv (fun ξ ↦ v ξ t) x ∧
        deriv (fun σ ↦ v x σ) t = √x * deriv (fun ξ ↦ y ξ t) x + y x t / (2 * √x) := by
  intro y x hx t ht
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hsq_ne : √x ≠ 0 := hsq_pos.ne'
  have hsq_diff := (Real.hasDerivAt_sqrt hx.1.ne').differentiableAt
  have hτ_x := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hτ hx ht).differentiableAt
  refine ⟨?_, ?_⟩
  · have hy_t : (fun σ ↦ y x σ) = fun σ ↦ τ x σ / √x := rfl
    rw [hy_t, deriv_div_const, (hphys x hx t ht).1]
    have hx_eq : x = √x * √x := (Real.mul_self_sqrt hx.1.le).symm
    calc x * deriv (fun ξ ↦ v ξ t) x / √x
        = (√x * √x) * deriv (fun ξ ↦ v ξ t) x / √x := by rw [← hx_eq]
      _ = √x * deriv (fun ξ ↦ v ξ t) x := by field_simp [hsq_ne]
  · have hprod : (fun ξ ↦ τ ξ t) =ᶠ[𝓝 x] fun ξ ↦ √ξ * y ξ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with ξ hξ
      have hne : √ξ ≠ 0 := (Real.sqrt_pos.mpr hξ.1).ne'
      dsimp [y]; field_simp [hne]
    have hy_diff : DifferentiableAt ℝ (fun ξ ↦ y ξ t) x := hτ_x.div hsq_diff hsq_ne
    have hd_prod : deriv (fun ξ ↦ τ ξ t) x =
        (1 / (2 * √x)) * y x t + √x * deriv (fun ξ ↦ y ξ t) x := by
      rw [hprod.deriv_eq, deriv_fun_mul hsq_diff hy_diff, (Real.hasDerivAt_sqrt hx.1.ne').deriv]
    rw [(hphys x hx t ht).2, hd_prod]; ring

/-- Diagonal characteristic system \eqref{eq:xietax} from \eqref{eq:zyscaled} under
$\xi = (v + y)/2$, $\eta = (y - v)/2$. -/
theorem zyscaled_to_xietax {y v : ℝ → ℝ → ℝ} {T : ℝ}
    (hy : ContDiffOn ℝ 1 (Function.uncurry y) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hzy : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ y x σ) t = √x * deriv (fun ξ ↦ v ξ t) x ∧
        deriv (fun σ ↦ v x σ) t = √x * deriv (fun ξ ↦ y ξ t) x + y x t / (2 * √x)) :
    let ξ : ℝ → ℝ → ℝ := fun x t ↦ (v x t + y x t) / 2
    let η : ℝ → ℝ → ℝ := fun x t ↦ (y x t - v x t) / 2
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ ξ x σ) t = √x * deriv (fun ρ ↦ ξ ρ t) x + (ξ x t + η x t) / (4 * √x) ∧
        deriv (fun σ ↦ η x σ) t = -√x * deriv (fun ρ ↦ η ρ t) x - (ξ x t + η x t) / (4 * √x) := by
  intro ξ η x hx t ht
  have hsq_ne : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hyt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hy hx ht).differentiableAt
  have hvt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hv hx ht).differentiableAt
  have hyx := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hy hx ht).differentiableAt
  have hvx := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hv hx ht).differentiableAt
  obtain ⟨h1, h2⟩ := hzy x hx t ht
  have hsum : ξ x t + η x t = y x t := by dsimp [ξ, η]; ring
  refine ⟨?_, ?_⟩
  · have hξt : deriv (fun σ ↦ ξ x σ) t =
        (deriv (fun σ ↦ v x σ) t + deriv (fun σ ↦ y x σ) t) / 2 := by
      change deriv (fun σ ↦ (v x σ + y x σ) / 2) t = _
      rw [deriv_div_const, deriv_fun_add hvt hyt]
    have hξx : deriv (fun ρ ↦ ξ ρ t) x =
        (deriv (fun ρ ↦ v ρ t) x + deriv (fun ρ ↦ y ρ t) x) / 2 := by
      change deriv (fun ρ ↦ (v ρ t + y ρ t) / 2) x = _
      rw [deriv_div_const, deriv_fun_add hvx hyx]
    rw [hξt, hξx, h1, h2, hsum]; field_simp [hsq_ne]; ring
  · have hηt : deriv (fun σ ↦ η x σ) t =
        (deriv (fun σ ↦ y x σ) t - deriv (fun σ ↦ v x σ) t) / 2 := by
      change deriv (fun σ ↦ (y x σ - v x σ) / 2) t = _
      rw [deriv_div_const, deriv_fun_sub hyt hvt]
    have hηx : deriv (fun ρ ↦ η ρ t) x =
        (deriv (fun ρ ↦ y ρ t) x - deriv (fun ρ ↦ v ρ t) x) / 2 := by
      change deriv (fun ρ ↦ (y ρ t - v ρ t) / 2) x = _
      rw [deriv_div_const, deriv_fun_sub hyx hvx]
    rw [hηt, hηx, h1, h2, hsum]; field_simp [hsq_ne]; ring

/-- Unit-speed transit-time system \eqref{eq:sysxieta} from \eqref{eq:xietax} under
$\hat{x} = 2\sqrt{x}$ ($x = \hat{x}^2 / 4$). -/
theorem xietax_to_sysxieta {ξ η : ℝ → ℝ → ℝ} {T : ℝ}
    (hξ : ContDiffOn ℝ 1 (Function.uncurry ξ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hη : ContDiffOn ℝ 1 (Function.uncurry η) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hpde : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ ξ x σ) t = √x * deriv (fun ρ ↦ ξ ρ t) x + (ξ x t + η x t) / (4 * √x) ∧
        deriv (fun σ ↦ η x σ) t = -√x * deriv (fun ρ ↦ η ρ t) x - (ξ x t + η x t) / (4 * √x)) :
    let ξh : ℝ → ℝ → ℝ := fun xh t ↦ ξ (xFromXh xh) t
    let ηh : ℝ → ℝ → ℝ := fun xh t ↦ η (xFromXh xh) t
    ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ ξh xh σ) t =
        deriv (fun ρ ↦ ξh ρ t) xh + (ξh xh t + ηh xh t) / (2 * xh) ∧
      deriv (fun σ ↦ ηh xh σ) t =
        -deriv (fun ρ ↦ ηh ρ t) xh - (ξh xh t + ηh xh t) / (2 * xh) := by
  intro ξh ηh xh hxh t ht
  have hx_mem : xFromXh xh ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [xFromXh_def]
    exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num),
      by nlinarith [hxh.1, hxh.2]⟩
  have hsq_eq : √(xFromXh xh) = xh / 2 := by
    rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hxh.1])]
  have hx_deriv : HasDerivAt xFromXh (√(xFromXh xh)) xh := by
    rw [hsq_eq, show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (((hasDerivAt_pow 2 xh).div_const 4).congr_deriv (by ring))
  have hξ_comp := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hξ hx_mem ht).comp xh hx_deriv
  have hη_comp := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hη hx_mem ht).comp xh hx_deriv
  have hξ_eq : deriv (fun ρ ↦ ξh ρ t) xh = √(xFromXh xh) * deriv (fun ρ ↦ ξ ρ t) (xFromXh xh) := by
    rw [show (fun ρ ↦ ξh ρ t) = (fun ρ ↦ ξ ρ t) ∘ xFromXh from rfl, hξ_comp.deriv,
      (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hξ hx_mem ht).deriv]; ring
  have hη_eq : deriv (fun ρ ↦ ηh ρ t) xh = √(xFromXh xh) * deriv (fun ρ ↦ η ρ t) (xFromXh xh) := by
    rw [show (fun ρ ↦ ηh ρ t) = (fun ρ ↦ η ρ t) ∘ xFromXh from rfl, hη_comp.deriv,
      (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hη hx_mem ht).deriv]; ring
  obtain ⟨h1, h2⟩ := hpde (xFromXh xh) hx_mem t ht
  refine ⟨?_, ?_⟩
  · dsimp [ξh, ηh]; rw [h1, hξ_eq, hsq_eq]; field_simp [hxh.1.ne']; ring
  · dsimp [ξh, ηh]; rw [h2, hη_eq, hsq_eq]; field_simp [hxh.1.ne']; ring

/-- Canonical Riemann system \eqref{eq:sys} from \eqref{eq:sysxieta} under
$\bar{\xi} = \sqrt{\hat{x}}\,\xi$, $\bar{\eta} = \sqrt{\hat{x}}\,\eta$. -/
theorem sysxieta_to_sys {ξh ηh : ℝ → ℝ → ℝ} {T : ℝ}
    (hξ : ContDiffOn ℝ 1 (Function.uncurry ξh) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hη : ContDiffOn ℝ 1 (Function.uncurry ηh) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hpde : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ ξh xh σ) t =
        deriv (fun ρ ↦ ξh ρ t) xh + (ξh xh t + ηh xh t) / (2 * xh) ∧
      deriv (fun σ ↦ ηh xh σ) t =
        -deriv (fun ρ ↦ ηh ρ t) xh - (ξh xh t + ηh xh t) / (2 * xh)) :
    let xib : ℝ → ℝ → ℝ := fun xh t ↦ √xh * ξh xh t
    let etab : ℝ → ℝ → ℝ := fun xh t ↦ √xh * ηh xh t
    ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ xib xh σ) t = deriv (fun ρ ↦ xib ρ t) xh + etab xh t / (2 * xh) ∧
        deriv (fun σ ↦ etab xh σ) t = -deriv (fun ρ ↦ etab ρ t) xh - xib xh t / (2 * xh) := by
  intro xib etab xh hxh t ht
  have hsq_pos : 0 < √xh := Real.sqrt_pos.mpr hxh.1
  have hsq_ne : √xh ≠ 0 := hsq_pos.ne'
  have hsq_diff := (Real.hasDerivAt_sqrt hxh.1.ne').differentiableAt
  have hxh_eq : xh = √xh * √xh := (Real.mul_self_sqrt hxh.1.le).symm
  have hξt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hξ hxh ht).differentiableAt
  have hηt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hη hxh ht).differentiableAt
  have hξx := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hξ hxh ht).differentiableAt
  have hηx := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hη hxh ht).differentiableAt
  obtain ⟨h1, h2⟩ := hpde xh hxh t ht
  have hxib_x : deriv (fun ρ ↦ xib ρ t) xh =
      (1 / (2 * √xh)) * ξh xh t + √xh * deriv (fun ρ ↦ ξh ρ t) xh := by
    change deriv (fun ρ ↦ √ρ * ξh ρ t) xh = _
    rw [deriv_fun_mul hsq_diff hξx, (Real.hasDerivAt_sqrt hxh.1.ne').deriv]
  have hetab_x : deriv (fun ρ ↦ etab ρ t) xh =
      (1 / (2 * √xh)) * ηh xh t + √xh * deriv (fun ρ ↦ ηh ρ t) xh := by
    change deriv (fun ρ ↦ √ρ * ηh ρ t) xh = _
    rw [deriv_fun_mul hsq_diff hηx, (Real.hasDerivAt_sqrt hxh.1.ne').deriv]
  refine ⟨?_, ?_⟩
  · change deriv (fun σ ↦ √xh * ξh xh σ) t = _
    rw [deriv_const_mul _ hξt, h1, hxib_x]; dsimp [etab]
    calc √xh * (deriv (fun ρ ↦ ξh ρ t) xh + (ξh xh t + ηh xh t) / (2 * xh))
        = √xh * deriv (fun ρ ↦ ξh ρ t) xh +
            (√xh * ξh xh t + √xh * ηh xh t) / (2 * (√xh * √xh)) := by rw [← hxh_eq]; ring
      _ = (1 / (2 * √xh)) * ξh xh t + √xh * deriv (fun ρ ↦ ξh ρ t) xh +
            √xh * ηh xh t / (2 * (√xh * √xh)) := by field_simp [hsq_ne]; ring
      _ = (1 / (2 * √xh)) * ξh xh t + √xh * deriv (fun ρ ↦ ξh ρ t) xh +
            √xh * ηh xh t / (2 * xh) := by rw [← hxh_eq]
  · change deriv (fun σ ↦ √xh * ηh xh σ) t = _
    rw [deriv_const_mul _ hηt, h2, hetab_x]; dsimp [xib]
    calc √xh * (-deriv (fun ρ ↦ ηh ρ t) xh - (ξh xh t + ηh xh t) / (2 * xh))
        = -√xh * deriv (fun ρ ↦ ηh ρ t) xh -
            (√xh * ξh xh t + √xh * ηh xh t) / (2 * (√xh * √xh)) := by rw [← hxh_eq]; ring
      _ = -((1 / (2 * √xh)) * ηh xh t + √xh * deriv (fun ρ ↦ ηh ρ t) xh) -
            √xh * ξh xh t / (2 * (√xh * √xh)) := by field_simp [hsq_ne]; ring
      _ = -((1 / (2 * √xh)) * ηh xh t + √xh * deriv (fun ρ ↦ ηh ρ t) xh) -
            √xh * ξh xh t / (2 * xh) := by rw [← hxh_eq]

/-- Spatial derivative $p_x = u_t$ of the impulse potential \eqref{eq:impulse}. -/
theorem impulsePotential_hasDerivAt_x {ut : ℝ → ℝ → ℝ} {t x : ℝ}
    (hut : ContinuousOn (fun s ↦ ut s t) (Set.Icc (0 : ℝ) 1)) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ξ ↦ impulsePotential ut ξ t) (ut x t) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hut.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hut.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (x := x) hx)
    (hut.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Time derivative $p_t = x u_x$ of the impulse potential \eqref{eq:impulse} when $u_{tt} =
\partial_x(x u_x)$ on $(0, 1)$ and $\lim_{x \to 0^+} x u_x(x, t) = 0$. -/
theorem impulsePotential_hasDerivAt_t {u utt flux : ℝ → ℝ → ℝ} {T : ℝ}
    (hut_cont : ContinuousOn (Function.uncurry (fun s τ ↦ deriv (fun σ ↦ u s σ) τ))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hutt_cont : ContinuousOn (Function.uncurry utt)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (hut_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun σ ↦ deriv (fun ρ ↦ u s ρ) σ) (utt s τ) τ)
    (hflux_cont : ∀ τ ∈ Set.Ioo (0 : ℝ) T, ContinuousOn (fun s ↦ flux s τ) (Set.Icc (0 : ℝ) 1))
    (hflux_tip : ∀ τ ∈ Set.Ioo (0 : ℝ) T, flux 0 τ = 0)
    (hflux_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun ξ ↦ flux ξ τ) (utt s τ) s)
    {x t : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun τ ↦ impulsePotential (fun s σ ↦ deriv (fun ρ ↦ u s ρ) σ) x τ)
      (flux x t) t := by
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, Set.Icc (t - η) (t + η) ⊆ Set.Ioo (0 : ℝ) T := by
    refine ⟨min t (T - t) / 2, div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) zero_lt_two, fun τ hτ ↦ ?_⟩
    have h1 : min t (T - t) ≤ t := min_le_left _ _
    have h2 : min t (T - t) ≤ T - t := min_le_right _ _
    exact ⟨by linarith [hτ.1, ht.1], by linarith [hτ.2, ht.2]⟩
  have hrect : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (t - η) (t + η) ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T := Set.prod_mono_right hη_sub
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 0) (B := 1) (a := 0) (s := fun _ ↦ x) hη_pos
    (hut_cont.mono hrect) (hutt_cont.mono hrect)
    (fun s hs τ hτ ↦ hut_deriv s hs τ (hη_sub hτ))
    (Set.left_mem_Icc.mpr zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ ⟨hx.1.le, hx.2.le⟩)
    (hasDerivAt_const t x)
  have hutt_slice : ContinuousOn (fun s ↦ utt s t) (Set.Icc (0 : ℝ) x) :=
    hutt_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s (hs : s ∈ Set.Icc (0 : ℝ) x) ↦ ⟨⟨hs.1, hs.2.trans hx.2.le⟩, ht⟩
  have hftc : ∫ s in (0 : ℝ)..x, utt s t = flux x t := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      ((hflux_cont t ht).mono (Set.Icc_subset_Icc_right hx.2.le))
      (fun s hs ↦ hflux_deriv s ⟨hs.1, hs.2.trans hx.2⟩ t ht)
      (hutt_slice.intervalIntegrable_of_Icc (μ := volume) hx.1.le)
    rw [hsub, hflux_tip t ht, sub_zero]
  exact hleib.congr_deriv (by rw [mul_zero, zero_add, hftc])

/-- Impulse companion system \eqref{eq:uwsystem} for $w(x, t) = p(x, t) / \sqrt{x}$:
$w_t = \sqrt{x}\,u_x$ and $u_t = \sqrt{x}\,w_x + w / (2\sqrt{x})$. -/
theorem impulse_to_uwsystem {p u : ℝ → ℝ → ℝ} {T : ℝ}
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) T))
    (himp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun ξ ↦ p ξ t) x = deriv (fun σ ↦ u x σ) t ∧
        deriv (fun σ ↦ p x σ) t = x * deriv (fun ξ ↦ u ξ t) x) :
    let w : ℝ → ℝ → ℝ := fun x t ↦ p x t / √x
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ w x σ) t = √x * deriv (fun ξ ↦ u ξ t) x ∧
        deriv (fun σ ↦ u x σ) t = √x * deriv (fun ξ ↦ w ξ t) x + w x t / (2 * √x) := by
  intro w x hx t ht
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hsq_ne : √x ≠ 0 := hsq_pos.ne'
  have hsq_diff := (Real.hasDerivAt_sqrt hx.1.ne').differentiableAt
  have hp_x := (partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hp hx ht).differentiableAt
  refine ⟨?_, ?_⟩
  · have hw_t : (fun σ ↦ w x σ) = fun σ ↦ p x σ / √x := rfl
    rw [hw_t, deriv_div_const, (himp x hx t ht).2]
    have hx_eq : x = √x * √x := (Real.mul_self_sqrt hx.1.le).symm
    calc x * deriv (fun ξ ↦ u ξ t) x / √x
        = (√x * √x) * deriv (fun ξ ↦ u ξ t) x / √x := by rw [← hx_eq]
      _ = √x * deriv (fun ξ ↦ u ξ t) x := by field_simp [hsq_ne]
  · have hprod : (fun ξ ↦ p ξ t) =ᶠ[𝓝 x] fun ξ ↦ √ξ * w ξ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with ξ hξ
      have hne : √ξ ≠ 0 := (Real.sqrt_pos.mpr hξ.1).ne'
      dsimp [w]; field_simp [hne]
    have hw_diff : DifferentiableAt ℝ (fun ξ ↦ w ξ t) x := hp_x.div hsq_diff hsq_ne
    have hd_prod : deriv (fun ξ ↦ p ξ t) x =
        (1 / (2 * √x)) * w x t + √x * deriv (fun ξ ↦ w ξ t) x := by
      rw [hprod.deriv_eq, deriv_fun_mul hsq_diff hw_diff, (Real.hasDerivAt_sqrt hx.1.ne').deriv]
    rw [← (himp x hx t ht).1, hd_prod]; ring

/-! ### Lemma `lem:riemann` — $L^2$ isometric equivalence `riemannL2Equiv` and `eq:isometry` -/

private theorem xFromXh_mapsTo_Ioo :
    Set.MapsTo xFromXh (Set.Ioo (0 : ℝ) 2) (Set.Ioo (0 : ℝ) 1) := by
  intro xh hxh; rw [xFromXh_def]
  exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩

private theorem xFromXh_injOn_Ioo : Set.InjOn xFromXh (Set.Ioo (0 : ℝ) 2) := by
  intro xh₁ h₁ xh₂ h₂ heq
  rw [xFromXh_def, xFromXh_def] at heq
  nlinarith [h₁.1, h₂.1]

private theorem xFromXh_image_Ioo : xFromXh '' Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (fun x ⟨xh, hxh, hxeq⟩ ↦ hxeq ▸ xFromXh_mapsTo_Ioo hxh) ?_
  intro x hx
  refine ⟨xhCoord x, ⟨by simp [xhCoord_def, hx.1], ?_⟩, xFromXh_xhCoord hx.1.le⟩
  have hsq : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  calc xhCoord x = 2 * √x := xhCoord_def x
    _ < 2 * 1 := by linarith
    _ = 2 := by norm_num

private theorem lintegral_Ioo01_eq_Ioo02 {g : ℝ → ℝ≥0∞} :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, g x =
      ∫⁻ xh in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (xh / 2) * g (xFromXh xh) := by
  have hderiv : ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivWithinAt xFromXh (xh / 2) (Set.Ioo (0 : ℝ) 2) xh := fun xh _ ↦ by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (((hasDerivAt_pow 2 xh).div_const 4).congr_deriv (by ring)).hasDerivWithinAt
  rw [← xFromXh_image_Ioo,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      xFromXh_injOn_Ioo g]
  refine setLIntegral_congr_fun measurableSet_Ioo fun xh hxh ↦ ?_
  rw [abs_of_pos (by linarith [hxh.1])]

private theorem μ01_eq : μ01 = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

private theorem μ02_eq : μ02 = volume.restrict (Set.Ioo (0 : ℝ) 2) := rfl

/-- Pullback of a $\mu_{01}$-a.e. property under $x = \hat{x}^2/4$ to $\mu_{02}$-a.e. -/
theorem ae_comp_xFromXh_of_ae_μ01 {P : ℝ → Prop} (hP : ∀ᵐ x ∂μ01, P x) :
    ∀ᵐ xh ∂μ02, P (xFromXh xh) := by
  have hnull : μ01 {x | ¬ P x} = 0 := by rwa [ae_iff] at hP
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  rw [μ01_eq] at hN_zero
  have hxF_meas : Measurable xFromXh := by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (measurable_id.pow_const 2).div_const 4
  have hmeas_rhs : Measurable (fun xh : ℝ ↦ ENNReal.ofReal (xh / 2) * N.indicator 1 (xFromXh xh)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)).mul
      ((measurable_const.indicator hN_meas).comp hxF_meas)
  have hlint0 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, (N.indicator (1 : ℝ → ℝ≥0∞)) x = 0 := by
    rw [lintegral_indicator_one hN_meas]
    exact hN_zero
  have hlint2 : ∫⁻ xh in Set.Ioo (0 : ℝ) 2,
      ENNReal.ofReal (xh / 2) * N.indicator 1 (xFromXh xh) = 0 := by
    rw [← lintegral_Ioo01_eq_Ioo02, hlint0]
  have hae0 := (setLIntegral_eq_zero_iff measurableSet_Ioo hmeas_rhs).mp hlint2
  rw [μ02_eq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae0] with xh hxh hmem
  have hpos : ENNReal.ofReal (xh / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [hmem.1])).ne'
  have hind0 : N.indicator (1 : ℝ → ℝ≥0∞) (xFromXh xh) = 0 :=
    (mul_eq_zero.mp (hxh hmem)).resolve_left hpos
  have hnotN : xFromXh xh ∉ N := fun hmemN ↦ by simp [Set.indicator_of_mem hmemN] at hind0
  by_contra hnotP
  exact hnotN (hsub hnotP)

/-- Pullback of a $\mu_{02}$-a.e. property under $\hat{x} = 2\sqrt{x}$ to $\mu_{01}$-a.e. -/
theorem ae_comp_xhCoord_of_ae_μ02 {P : ℝ → Prop} (hP : ∀ᵐ xh ∂μ02, P xh) :
    ∀ᵐ x ∂μ01, P (xhCoord x) := by
  have hnull : μ02 {xh | ¬ P xh} = 0 := by rwa [ae_iff] at hP
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  rw [μ02_eq] at hN_zero
  have hlint2 : ∫⁻ xh in Set.Ioo (0 : ℝ) 2,
      ENNReal.ofReal (xh / 2) * N.indicator 1 xh = 0 := by
    have hle : ∫⁻ xh in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (xh / 2) * N.indicator 1 xh ≤
        ∫⁻ xh in Set.Ioo (0 : ℝ) 2, N.indicator 1 xh := by
      refine setLIntegral_mono' measurableSet_Ioo fun xh hxh ↦ ?_
      have h1 : ENNReal.ofReal (xh / 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [hxh.2])
      simpa [mul_comm] using mul_le_mul_right h1 (N.indicator 1 xh)
    have hrhs0 : ∫⁻ xh in Set.Ioo (0 : ℝ) 2, (N.indicator (1 : ℝ → ℝ≥0∞)) xh = 0 := by
      rw [lintegral_indicator_one hN_meas]
      exact hN_zero
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hrhs0)
  have hxh_meas : Measurable xhCoord := by
    rw [show xhCoord = fun x : ℝ ↦ 2 * √x from funext xhCoord_def]
    exact measurable_const.mul Real.continuous_sqrt.measurable
  have hlint1 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, N.indicator 1 (xhCoord x) = 0 := by
    rw [lintegral_Ioo01_eq_Ioo02]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun xh hxh ↦ ?_).trans hlint2
    rw [xhCoord_xFromXh hxh.1.le]
  have hae0 := (setLIntegral_eq_zero_iff measurableSet_Ioo
    ((measurable_const.indicator hN_meas).comp hxh_meas)).mp hlint1
  rw [μ01_eq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae0] with x hx hmem
  have hind0 := hx hmem
  have hnotN : xhCoord x ∉ N := fun hmemN ↦ by simp [Set.indicator_of_mem hmemN] at hind0
  by_contra hnotP
  exact hnotN (hsub hnotP)

private theorem ae_mem_Ioo_μ01 : ∀ᵐ x ∂μ01, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [μ01_eq]; exact ae_restrict_mem measurableSet_Ioo

private theorem ae_mem_Ioo_μ02 : ∀ᵐ xh ∂μ02, xh ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [μ02_eq]; exact ae_restrict_mem measurableSet_Ioo

private def chainToRiemannRaw (f : ℝ → ℝ) (xh : ℝ) : ℝ :=
  √(xh / 2) * f (xFromXh xh)

private def riemannToChainRaw (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (xhCoord x) / x ^ ((1 : ℝ) / 4)

private theorem lintegral_enorm_sq_chainToRiemannRaw (f : ℝ → ℝ) :
    ∫⁻ xh, ‖chainToRiemannRaw f xh‖ₑ ^ (2 : ℝ) ∂μ02 = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ01 := by
  rw [μ01_eq, μ02_eq, lintegral_Ioo01_eq_Ioo02]
  refine setLIntegral_congr_fun measurableSet_Ioo fun xh hxh ↦ ?_
  have hpos : 0 ≤ xh / 2 := by linarith [hxh.1]
  have hrpow : ∀ y : ℝ, ‖y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg y) 2, sq_abs]
  rw [hrpow, hrpow, chainToRiemannRaw, mul_pow, Real.sq_sqrt hpos, ENNReal.ofReal_mul hpos]

private theorem aestronglyMeasurable_chainToRiemannRaw {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ01) :
    AEStronglyMeasurable (chainToRiemannRaw f) μ02 := by
  have hmeas_g := hf.stronglyMeasurable_mk
  have hae : ∀ᵐ xh ∂μ02, f (xFromXh xh) = hf.mk f (xFromXh xh) :=
    ae_comp_xFromXh_of_ae_μ01 hf.ae_eq_mk
  have hxF_cont : Continuous xFromXh := by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (continuous_id.pow 2).div_const 4
  have hsm : StronglyMeasurable (fun xh : ℝ ↦ √(xh / 2) * hf.mk f (xFromXh xh)) :=
    (Real.continuous_sqrt.comp (continuous_id.div_const 2)).stronglyMeasurable.mul
      (hmeas_g.comp_measurable hxF_cont.measurable)
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with xh hxh
  simp [chainToRiemannRaw, hxh]

private theorem aestronglyMeasurable_riemannToChainRaw {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ02) :
    AEStronglyMeasurable (riemannToChainRaw g) μ01 := by
  have hmeas_g := hg.stronglyMeasurable_mk
  have hae : ∀ᵐ x ∂μ01, g (xhCoord x) = hg.mk g (xhCoord x) :=
    ae_comp_xhCoord_of_ae_μ02 hg.ae_eq_mk
  have hxh_cont : Continuous xhCoord := by
    rw [show xhCoord = fun x : ℝ ↦ 2 * √x from funext xhCoord_def]
    exact continuous_const.mul Real.continuous_sqrt
  have hrpow_cont : Continuous (fun x : ℝ ↦ √(√x)) :=
    Real.continuous_sqrt.comp Real.continuous_sqrt
  have hsm : StronglyMeasurable (fun x : ℝ ↦ hg.mk g (xhCoord x) / √(√x)) :=
    (hmeas_g.comp_measurable hxh_cont.measurable).div hrpow_cont.stronglyMeasurable
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [hae, ae_mem_Ioo_μ01] with x hx hx_mem
  have hq : √(√x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_mem.1.le]; norm_num
  simp [riemannToChainRaw, hx, hq]

private theorem eLpNorm_chainToRiemannRaw {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μ01) :
    eLpNorm (chainToRiemannRaw f) 2 μ02 = eLpNorm f 2 μ01 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_chainToRiemannRaw hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, lintegral_enorm_sq_chainToRiemannRaw]

private theorem memLp_chainToRiemannRaw (f : L2Chain) :
    MemLp (chainToRiemannRaw f) 2 μ02 := by
  rw [memLp_iff, eLpNorm_chainToRiemannRaw (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f

private theorem memLp_riemannToChainRaw (g : L2Riemann) :
    MemLp (riemannToChainRaw g) 2 μ01 := by
  have hae_inv : chainToRiemannRaw (riemannToChainRaw g) =ᵐ[μ02] g := by
    filter_upwards [ae_mem_Ioo_μ02] with xh hxh
    have hxh_pos : 0 < xh := hxh.1
    have hx_pos : 0 < xFromXh xh := (xFromXh_mapsTo_Ioo hxh).1
    have hq : (xFromXh xh) ^ ((1 : ℝ) / 4) = √(xh / 2) := by
      have hsq : √(xFromXh xh) = xh / 2 := by
        rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rw [← hsq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hne : √(xh / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    simp only [chainToRiemannRaw, riemannToChainRaw, xhCoord_xFromXh hxh_pos.le, hq]
    field_simp [hne]
  have hsm := aestronglyMeasurable_riemannToChainRaw (Lp.aestronglyMeasurable g)
  rw [memLp_iff, ← eLpNorm_chainToRiemannRaw hsm, eLpNorm_congr_ae hae_inv]
  exact Lp.eLpNorm_lt_top g

/-- Isometric $L^2$ coordinate change $f \mapsto \sqrt{\hat{x}/2}\,f(\hat{x}^2/4)$ from
`L2Chain` ($L^2(0, 1)$) onto `L2Riemann` ($L^2(0, 2)$). -/
def chainToRiemannL2 : L2Chain ≃ₗᵢ[ℝ] L2Riemann where
  toFun f := (memLp_chainToRiemannRaw f).toLp (chainToRiemannRaw f)
  invFun g := (memLp_riemannToChainRaw g).toLp (riemannToChainRaw g)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr (memLp_chainToRiemannRaw (f₁ + f₂))
      ((memLp_chainToRiemannRaw f₁).add (memLp_chainToRiemannRaw f₂)) ?_
    filter_upwards [ae_comp_xFromXh_of_ae_μ01 (Lp.coeFn_add f₁ f₂)] with xh hxh
    simp only [chainToRiemannRaw, Pi.add_apply] at hxh ⊢
    rw [hxh, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr (memLp_chainToRiemannRaw (c • f))
      ((memLp_chainToRiemannRaw f).const_smul c) ?_
    filter_upwards [ae_comp_xFromXh_of_ae_μ01 (Lp.coeFn_smul c f)] with xh hxh
    simp only [chainToRiemannRaw, Pi.smul_apply, smul_eq_mul] at hxh ⊢
    rw [hxh]; ring
  left_inv f := by
    have h1 := MemLp.coeFn_toLp (memLp_chainToRiemannRaw f)
    have h2 := MemLp.coeFn_toLp (memLp_riemannToChainRaw
      ((memLp_chainToRiemannRaw f).toLp (chainToRiemannRaw f)))
    refine Lp.ext (h2.trans ?_)
    filter_upwards [ae_comp_xhCoord_of_ae_μ02 h1, ae_mem_Ioo_μ01] with x hx hmem
    have hx_pos : 0 < x := hmem.1
    have hq : √(xhCoord x / 2) = x ^ ((1 : ℝ) / 4) := by
      rw [xhCoord_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx_pos.le]
      norm_num
    have hne : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    simp only [riemannToChainRaw]
    rw [hx, chainToRiemannRaw, xFromXh_xhCoord hx_pos.le, hq]
    field_simp [hne]
  right_inv g := by
    have h1 := MemLp.coeFn_toLp (memLp_riemannToChainRaw g)
    have h2 := MemLp.coeFn_toLp (memLp_chainToRiemannRaw
      ((memLp_riemannToChainRaw g).toLp (riemannToChainRaw g)))
    refine Lp.ext (h2.trans ?_)
    filter_upwards [ae_comp_xFromXh_of_ae_μ01 h1, ae_mem_Ioo_μ02] with xh hxh hmem
    have hxh_pos : 0 < xh := hmem.1
    have hx_pos : 0 < xFromXh xh := (xFromXh_mapsTo_Ioo hmem).1
    have hq : (xFromXh xh) ^ ((1 : ℝ) / 4) = √(xh / 2) := by
      have hsq : √(xFromXh xh) = xh / 2 := by
        rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rw [← hsq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hne : √(xh / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    simp only [chainToRiemannRaw]
    rw [hxh, riemannToChainRaw, xhCoord_xFromXh hxh_pos.le, hq]
    field_simp [hne]
  norm_map' f := by
    change ‖(memLp_chainToRiemannRaw f).toLp (chainToRiemannRaw f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_chainToRiemannRaw (Lp.aestronglyMeasurable f)]

private theorem rot_inv_eq (a b : L2Riemann) :
    (1 / √2 : ℝ) • ((1 / √2) • (a + b) + (1 / √2) • (a - b)) = a ∧
      (1 / √2 : ℝ) • ((1 / √2) • (a + b) - (1 / √2) • (a - b)) = b := by
  have h2 : (1 / √2 : ℝ) * (1 / √2) * 2 = 1 := by field_simp; rw [Real.sq_sqrt zero_le_two]
  refine ⟨?_, ?_⟩
  · rw [show (1 / √2 : ℝ) • ((1 / √2) • (a + b) + (1 / √2) • (a - b)) =
        ((1 / √2 : ℝ) * (1 / √2) * 2) • a by module, h2, one_smul]
  · rw [show (1 / √2 : ℝ) • ((1 / √2) • (a + b) - (1 / √2) • (a - b)) =
        ((1 / √2 : ℝ) * (1 / √2) * 2) • b by module, h2, one_smul]

/-- Orthogonal $45^\circ$ rotation $(a, b) \mapsto \bigl((a + b)/\sqrt{2}, (a - b)/\sqrt{2}\bigr)$
on `L2RiemannPair`. -/
@[expose] def riemannRotEquiv : L2RiemannPair ≃ₗᵢ[ℝ] L2RiemannPair where
  toFun p := WithLp.toLp 2 ((1 / √2) • (p.ofLp.1 + p.ofLp.2), (1 / √2) • (p.ofLp.1 - p.ofLp.2))
  invFun q := WithLp.toLp 2 ((1 / √2) • (q.ofLp.1 + q.ofLp.2), (1 / √2) • (q.ofLp.1 - q.ofLp.2))
  map_add' p₁ p₂ := by
    rw [WithLp.ext_iff]
    ext1 <;> simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c p := by
    rw [WithLp.ext_iff]
    ext1 <;> simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst,
      Prod.smul_snd, smul_add, smul_sub, smul_comm c]
  left_inv p := by rw [WithLp.ext_iff]; exact Prod.ext (rot_inv_eq _ _).1 (rot_inv_eq _ _).2
  right_inv q := by rw [WithLp.ext_iff]; exact Prod.ext (rot_inv_eq _ _).1 (rot_inv_eq _ _).2
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have h12 : ‖(1 / √2 : ℝ)‖ ^ 2 = 1 / 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt zero_le_two]
    change ‖(1 / √2 : ℝ) • (p.ofLp.1 + p.ofLp.2)‖ ^ 2 +
        ‖(1 / √2 : ℝ) • (p.ofLp.1 - p.ofLp.2)‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2
    rw [norm_smul, norm_smul, mul_pow, mul_pow, h12, ← real_inner_self_eq_norm_sq (p.ofLp.1 +
      p.ofLp.2), ← real_inner_self_eq_norm_sq (p.ofLp.1 - p.ofLp.2), ← real_inner_self_eq_norm_sq
      p.ofLp.1, ← real_inner_self_eq_norm_sq p.ofLp.2, inner_add_left, inner_add_right,
      inner_add_right, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm p.ofLp.2 p.ofLp.1]; ring

/-- Canonical $L^2$ isometric equivalence \eqref{eq:riemanndef}--\eqref{eq:isometry} mapping
$(y, v) \in L^2(0, 1) \times L^2(0, 1)$ onto $(\bar{\xi}, \bar{\eta}) \in L^2(0, 2) \times
L^2(0, 2)$. -/
@[expose] def riemannL2Equiv : WithLp 2 (L2Chain × L2Chain) ≃ₗᵢ[ℝ] L2RiemannPair :=
  (LinearIsometryEquiv.withLpProdCongr 2 chainToRiemannL2 chainToRiemannL2).trans riemannRotEquiv

/-- Norm-square preservation $\|\mathrm{riemannL2Equiv}(z)\|^2 = \|z\|^2$ of Lemma `lem:riemann`. -/
theorem norm_sq_riemannL2Equiv (z : WithLp 2 (L2Chain × L2Chain)) :
    ‖riemannL2Equiv z‖ ^ 2 = ‖z‖ ^ 2 := by rw [riemannL2Equiv.norm_map]

/-- Almost-everywhere formula for `chainToRiemannL2 f` on `(0, 2)`. -/
theorem chainToRiemannL2_ae_eq (f : L2Chain) : (chainToRiemannL2 f : ℝ → ℝ) =ᵐ[μ02]
    fun xh ↦ √(xh / 2) * f (xFromXh xh) := MemLp.coeFn_toLp (memLp_chainToRiemannRaw f)

/-- Almost-everywhere inverse formula for `chainToRiemannL2.symm g` on `(0, 1)`. -/
theorem chainToRiemannL2_symm_ae_eq (g : L2Riemann) : (chainToRiemannL2.symm g : ℝ → ℝ) =ᵐ[μ01]
    fun x ↦ g (xhCoord x) / x ^ ((1 : ℝ) / 4) := MemLp.coeFn_toLp (memLp_riemannToChainRaw g)

/-- Component evaluation of `riemannRotEquiv`. -/
theorem riemannRotEquiv_apply (p : L2RiemannPair) : riemannRotEquiv p =
    WithLp.toLp 2 ((1 / √2) • (p.fst + p.snd), (1 / √2) • (p.fst - p.snd)) := rfl

/-- Component evaluation of `riemannRotEquiv.symm`. -/
theorem riemannRotEquiv_symm_apply (q : L2RiemannPair) : riemannRotEquiv.symm q =
    WithLp.toLp 2 ((1 / √2) • (q.fst + q.snd), (1 / √2) • (q.fst - q.snd)) := rfl

/-- Component evaluation of `riemannL2Equiv`. -/
theorem riemannL2Equiv_apply (z : WithLp 2 (L2Chain × L2Chain)) : riemannL2Equiv z =
    riemannRotEquiv (WithLp.toLp 2 (chainToRiemannL2 z.fst, chainToRiemannL2 z.snd)) := rfl

/-- Component evaluation of `riemannL2Equiv.symm`. -/
theorem riemannL2Equiv_symm_apply (p : L2RiemannPair) : riemannL2Equiv.symm p =
    WithLp.toLp 2 (chainToRiemannL2.symm (riemannRotEquiv.symm p).fst,
      chainToRiemannL2.symm (riemannRotEquiv.symm p).snd) := rfl

/-- Almost-everywhere first Riemann coordinate of `riemannL2Equiv (y, v)` on `(0, 2)`. -/
theorem riemannL2Equiv_fst_ae_eq (z : WithLp 2 (L2Chain × L2Chain)) : ((riemannL2Equiv z).fst :
    ℝ → ℝ) =ᵐ[μ02] fun xh ↦ riemannXiBarXhPointwise xh (z.fst (xFromXh xh))
      (z.snd (xFromXh xh)) := by
  filter_upwards [Lp.coeFn_smul (1 / √2 : ℝ) (chainToRiemannL2 z.fst + chainToRiemannL2 z.snd),
    Lp.coeFn_add (chainToRiemannL2 z.fst) (chainToRiemannL2 z.snd), chainToRiemannL2_ae_eq z.fst,
    chainToRiemannL2_ae_eq z.snd, ae_mem_Ioo_μ02] with xh hs ha h1 h2 hm
  change (((1 / √2 : ℝ) • (chainToRiemannL2 z.fst + chainToRiemannL2 z.snd) : L2Riemann) :
    ℝ → ℝ) xh = _
  rw [hs, Pi.smul_apply, ha, Pi.add_apply, h1, h2, riemannXiBarXhPointwise_eq_expr,
    Real.sqrt_div hm.1.le, smul_eq_mul]; field_simp; rw [Real.sq_sqrt zero_le_two]; ring

/-- Almost-everywhere second Riemann coordinate of `riemannL2Equiv (y, v)` on `(0, 2)`. -/
theorem riemannL2Equiv_snd_ae_eq (z : WithLp 2 (L2Chain × L2Chain)) : ((riemannL2Equiv z).snd :
    ℝ → ℝ) =ᵐ[μ02] fun xh ↦ riemannEtaBarXhPointwise xh (z.fst (xFromXh xh))
      (z.snd (xFromXh xh)) := by
  filter_upwards [Lp.coeFn_smul (1 / √2 : ℝ) (chainToRiemannL2 z.fst - chainToRiemannL2 z.snd),
    Lp.coeFn_sub (chainToRiemannL2 z.fst) (chainToRiemannL2 z.snd), chainToRiemannL2_ae_eq z.fst,
    chainToRiemannL2_ae_eq z.snd, ae_mem_Ioo_μ02] with xh hs ha h1 h2 hm
  change (((1 / √2 : ℝ) • (chainToRiemannL2 z.fst - chainToRiemannL2 z.snd) : L2Riemann) :
    ℝ → ℝ) xh = _
  rw [hs, Pi.smul_apply, ha, Pi.sub_apply, h1, h2, riemannEtaBarXhPointwise_eq_expr,
    Real.sqrt_div hm.1.le, smul_eq_mul]; field_simp; rw [Real.sq_sqrt zero_le_two]; ring

/-- Almost-everywhere first physical coordinate of `riemannL2Equiv.symm (α, β)` on `(0, 1)`. -/
theorem riemannL2Equiv_symm_fst_ae_eq (p : L2RiemannPair) : ((riemannL2Equiv.symm p).fst :
    ℝ → ℝ) =ᵐ[μ01] fun x ↦ targetCompanionFromRiemann (xhCoord x) (p.fst (xhCoord x))
      (p.snd (xhCoord x)) := by
  filter_upwards [chainToRiemannL2_symm_ae_eq (riemannRotEquiv.symm p).fst,
    ae_comp_xhCoord_of_ae_μ02 (Lp.coeFn_smul (1 / √2 : ℝ) (p.fst + p.snd)),
    ae_comp_xhCoord_of_ae_μ02 (Lp.coeFn_add p.fst p.snd), ae_mem_Ioo_μ01] with x hx1 hxs hxa hm
  change (chainToRiemannL2.symm (riemannRotEquiv.symm p).fst : ℝ → ℝ) x = _; rw [hx1]
  change (((1 / √2 : ℝ) • (p.fst + p.snd) : L2Riemann) : ℝ → ℝ) (xhCoord x) / _ = _
  rw [hxs, Pi.smul_apply, hxa, Pi.add_apply, targetCompanionFromRiemann_def, xhCoord_def,
    Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (√x), Real.sqrt_eq_rpow x, ← Real.rpow_mul
    hm.1.le, show ((1 / 2 : ℝ) * (1 / 2)) = 1 / 4 by norm_num, smul_eq_mul]; ring

/-- Almost-everywhere second physical coordinate of `riemannL2Equiv.symm (α, β)` on `(0, 1)`. -/
theorem riemannL2Equiv_symm_snd_ae_eq (p : L2RiemannPair) : ((riemannL2Equiv.symm p).snd :
    ℝ → ℝ) =ᵐ[μ01] fun x ↦ targetDispFromRiemann (xhCoord x) (p.fst (xhCoord x))
      (p.snd (xhCoord x)) := by
  filter_upwards [chainToRiemannL2_symm_ae_eq (riemannRotEquiv.symm p).snd,
    ae_comp_xhCoord_of_ae_μ02 (Lp.coeFn_smul (1 / √2 : ℝ) (p.fst - p.snd)),
    ae_comp_xhCoord_of_ae_μ02 (Lp.coeFn_sub p.fst p.snd), ae_mem_Ioo_μ01] with x hx1 hxs hxa hm
  change (chainToRiemannL2.symm (riemannRotEquiv.symm p).snd : ℝ → ℝ) x = _; rw [hx1]
  change (((1 / √2 : ℝ) • (p.fst - p.snd) : L2Riemann) : ℝ → ℝ) (xhCoord x) / _ = _
  rw [hxs, Pi.smul_apply, hxa, Pi.sub_apply, targetDispFromRiemann_def, xhCoord_def,
    Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (√x), Real.sqrt_eq_rpow x, ← Real.rpow_mul
    hm.1.le, show ((1 / 2 : ℝ) * (1 / 2)) = 1 / 4 by norm_num, smul_eq_mul]; ring

/-- Pointwise identity $\bar{\xi}^2 + \bar{\eta}^2 = \frac{\hat{x}}{2}(u_{\hat{x}}^2 + u_t^2)$
of Lemma `lem:riemann`. -/
theorem riemannXiBarXh_sq_add_riemannEtaBarXh_sq {xh : ℝ} (hxh : 0 ≤ xh) (ux ut : ℝ) :
    riemannXiBarXhPointwise xh ux ut ^ 2 + riemannEtaBarXhPointwise xh ux ut ^ 2 =
      (xh / 2) * (ux ^ 2 + ut ^ 2) := by
  rw [riemannXiBarXhPointwise_eq_expr, riemannEtaBarXhPointwise_eq_expr]
  calc (√xh / 2 * (ux + ut)) ^ 2 + (√xh / 2 * (ux - ut)) ^ 2
      = (√xh ^ 2 / 2) * (ux ^ 2 + ut ^ 2) := by ring
    _ = (xh / 2) * (ux ^ 2 + ut ^ 2) := by rw [Real.sq_sqrt hxh]

/-- Smooth integral energy isometry \eqref{eq:isometry} of Lemma `lem:riemann`:
$\int_0^2 (\bar{\xi}^2 + \bar{\eta}^2)\,d\hat{x} = \int_0^1 (x u_x^2 + u_t^2)\,dx$. -/
theorem riemann_energy_isometry {ux_phys ut_phys : ℝ → ℝ} :
    let xib : ℝ → ℝ := fun xh ↦
      riemannXiBarPointwise (xFromXh xh) (√(xFromXh xh) * ux_phys (xFromXh xh))
        (ut_phys (xFromXh xh))
    let etab : ℝ → ℝ := fun xh ↦
      riemannEtaBarPointwise (xFromXh xh) (√(xFromXh xh) * ux_phys (xFromXh xh))
        (ut_phys (xFromXh xh))
    ∫ xh in Set.Ioo (0 : ℝ) 2, (xib xh ^ 2 + etab xh ^ 2) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (x * ux_phys x ^ 2 + ut_phys x ^ 2) := by
  intro xib etab
  have hderiv : ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivWithinAt xFromXh (xh / 2) (Set.Ioo (0 : ℝ) 2) xh := fun xh _ ↦ by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (((hasDerivAt_pow 2 xh).div_const 4).congr_deriv (by ring)).hasDerivWithinAt
  rw [← xFromXh_image_Ioo,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      xFromXh_injOn_Ioo (fun x ↦ x * ux_phys x ^ 2 + ut_phys x ^ 2)]
  refine setIntegral_congr_fun measurableSet_Ioo fun xh hxh ↦ ?_
  have hx_pos : 0 ≤ xFromXh xh := (xFromXh_mapsTo_Ioo hxh).1.le
  dsimp only [xib, etab]
  rw [riemannXiBarPointwise_eq_xh hx_pos, riemannEtaBarPointwise_eq_xh hx_pos,
    xhCoord_xFromXh hxh.1.le, riemannXiBarXh_sq_add_riemannEtaBarXh_sq hxh.1.le,
    mul_pow, Real.sq_sqrt hx_pos, abs_of_pos (by linarith [hxh.1]), smul_eq_mul]

/-! ### Lemma `lem:riemann` — Tip asymptotics `eq:tipbehavior` -/

private theorem tendsto_id_nhdsGT_zero_Icc :
    Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 2] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_two) Set.Ioo_subset_Icc_self⟩

private theorem ClassX0State.tendsto_ux_zero {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto ux (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto ux (𝓝[>] (0 : ℝ)) (𝓝 (ux 0)) :=
    (hX0.1 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto.comp tendsto_id_nhdsGT_zero_Icc
  rwa [hX0.2.2] at h1

private theorem ClassX0State.tendsto_ut_zero {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto ut (𝓝[>] (0 : ℝ)) (𝓝 (ut 0)) :=
  (hX0.2.1 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto.comp tendsto_id_nhdsGT_zero_Icc

/-- Tip asymptotic \eqref{eq:tipbehavior} for $\bar{\xi}$ on $\mathcal{X}_0$:
$\bar{\xi}(\hat{x}) = \frac{\sqrt{\hat{x}}}{2}\,u_t(0) + o(\sqrt{\hat{x}})$ as $\hat{x} \to 0^+$. -/
theorem riemannXiBar_tip_littleO {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto (fun xh ↦ (riemannXiBarXhPointwise xh (ux xh) (ut xh) - (√xh / 2) * ut 0) / √xh)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun xh ↦ (ux xh + (ut xh - ut 0)) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hX0.tendsto_ux_zero.add
      (hX0.tendsto_ut_zero.sub (tendsto_const_nhds (x := ut 0)))).div_const 2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with xh hxh
  have hsq : √xh ≠ 0 := (Real.sqrt_pos.mpr hxh).ne'
  rw [riemannXiBarXhPointwise_eq_expr]
  field_simp [hsq]; ring

/-- Tip asymptotic \eqref{eq:tipbehavior} for $\bar{\eta}$ on $\mathcal{X}_0$:
$\bar{\eta}(\hat{x}) = -\frac{\sqrt{\hat{x}}}{2}\,u_t(0) + o(\sqrt{\hat{x}})$
as $\hat{x} \to 0^+$. -/
theorem riemannEtaBar_tip_littleO {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto (fun xh ↦ (riemannEtaBarXhPointwise xh (ux xh) (ut xh) + (√xh / 2) * ut 0) / √xh)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim : Tendsto (fun xh ↦ (ux xh - (ut xh - ut 0)) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hX0.tendsto_ux_zero.sub
      (hX0.tendsto_ut_zero.sub (tendsto_const_nhds (x := ut 0)))).div_const 2
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with xh hxh
  have hsq : √xh ≠ 0 := (Real.sqrt_pos.mpr hxh).ne'
  rw [riemannEtaBarXhPointwise_eq_expr]
  field_simp [hsq]; ring

/-- Both Riemann invariants vanish at the free end $\hat{x} = 0$: $\lim_{\hat{x} \to 0^+}
\bar{\xi}(\hat{x}) = 0$. -/
theorem riemannXiBar_tendsto_zero {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto (fun xh ↦ riemannXiBarXhPointwise xh (ux xh) (ut xh)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  simpa [riemannXiBarXhPointwise_eq_expr] using
    (hsq0.div_const 2).mul (hX0.tendsto_ux_zero.add hX0.tendsto_ut_zero)

/-- Both Riemann invariants vanish at the free end $\hat{x} = 0$: $\lim_{\hat{x} \to 0^+}
\bar{\eta}(\hat{x}) = 0$. -/
theorem riemannEtaBar_tendsto_zero {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto (fun xh ↦ riemannEtaBarXhPointwise xh (ux xh) (ut xh)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  simpa [riemannEtaBarXhPointwise_eq_expr] using
    (hsq0.div_const 2).mul (hX0.tendsto_ux_zero.sub hX0.tendsto_ut_zero)

/-- Energy flux $\bar{\xi}^2 - \bar{\eta}^2$ vanishes at the free end $\hat{x} = 0$. -/
theorem riemann_flux_tendsto_zero {ux ut : ℝ → ℝ} (hX0 : ClassX0State ux ut) :
    Tendsto (fun xh ↦ riemannXiBarXhPointwise xh (ux xh) (ut xh) ^ 2 -
        riemannEtaBarXhPointwise xh (ux xh) (ut xh) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using ((riemannXiBar_tendsto_zero hX0).pow 2).sub ((riemannEtaBar_tendsto_zero hX0).pow 2)

/-! ### Remarks `rem:hardy` and `rem:invariant` (`eq:product`) -/

/-- Radial spatial operator identity of Remark `rem:hardy`: under $x = \hat{x}^2 / 4$
($\hat{x} = 2\sqrt{x}$), $\partial_x(x u_x) = u_{\hat{x}\hat{x}} + \frac{1}{\hat{x}} u_{\hat{x}}$
on $\hat{x} \in (0, 2)$. -/
theorem hardy_radial_ode_eq {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Ioo (0 : ℝ) 2)) {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    let u_phys : ℝ → ℝ := fun x ↦ u (xhCoord x)
    deriv (fun ξ ↦ ξ * deriv u_phys ξ) (xFromXh xh) =
      deriv (deriv u) xh + (1 / xh) * deriv u xh := by
  intro u_phys
  have hx_mem : xFromXh xh ∈ Set.Ioo (0 : ℝ) 1 := xFromXh_mapsTo_Ioo hxh
  have hu2_at : DifferentiableAt ℝ (deriv u) xh :=
    ((hu.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hxh)).differentiableAt one_ne_zero
  have hrel : (fun ξ ↦ ξ * deriv u_phys ξ) =ᶠ[𝓝 (xFromXh xh)]
      fun ξ ↦ (xhCoord ξ / 2) * deriv u (xhCoord ξ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with ξ hξ
    have hsq_pos : 0 < √ξ := Real.sqrt_pos.mpr hξ.1
    have hsq_ne : √ξ ≠ 0 := hsq_pos.ne'
    have hxh_ξ : xhCoord ξ ∈ Set.Ioo (0 : ℝ) 2 := by
      have hsq1 : √ξ < 1 := by simpa using Real.sqrt_lt_sqrt hξ.1.le hξ.2
      exact ⟨by simp [xhCoord_def, hξ.1], by
        calc xhCoord ξ = 2 * √ξ := xhCoord_def ξ
          _ < 2 * 1 := by linarith
          _ = 2 := by norm_num⟩
    have hxh_d : HasDerivAt xhCoord (1 / √ξ) ξ := by
      rw [show xhCoord = fun y : ℝ ↦ 2 * √y from funext xhCoord_def]
      exact ((Real.hasDerivAt_sqrt hξ.1.ne').const_mul 2).congr_deriv (by field_simp [hsq_ne])
    have hu_d := ((hu.contDiffAt (isOpen_Ioo.mem_nhds hxh_ξ)).differentiableAt
      (by norm_num)).hasDerivAt.comp ξ hxh_d
    have hx_eq : ξ = √ξ * √ξ := (Real.mul_self_sqrt hξ.1.le).symm
    change ξ * deriv (u ∘ xhCoord) ξ = (xhCoord ξ / 2) * deriv u (xhCoord ξ)
    rw [hu_d.deriv, xhCoord_def]
    calc ξ * (deriv u (2 * √ξ) * (1 / √ξ))
        = (√ξ * √ξ) * (deriv u (2 * √ξ) * (1 / √ξ)) := by rw [← hx_eq]
      _ = (2 * √ξ / 2) * deriv u (2 * √ξ) := by field_simp [hsq_ne]
  have hxh_d0 : HasDerivAt xhCoord (1 / √(xFromXh xh)) (xFromXh xh) := by
    have hsq_ne : √(xFromXh xh) ≠ 0 := (Real.sqrt_pos.mpr hx_mem.1).ne'
    rw [show xhCoord = fun y : ℝ ↦ 2 * √y from funext xhCoord_def]
    exact ((Real.hasDerivAt_sqrt hx_mem.1.ne').const_mul 2).congr_deriv (by field_simp [hsq_ne])
  have hsq_xFrom : √(xFromXh xh) = xh / 2 := by
    rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hxh.1])]
  rw [hrel.deriv_eq]
  have hd_left : HasDerivAt (fun ξ ↦ xhCoord ξ / 2) (1 / (2 * √(xFromXh xh))) (xFromXh xh) :=
    (hxh_d0.div_const 2).congr_deriv (by ring)
  have hu2_hd : HasDerivAt (deriv u) (deriv (deriv u) xh) (xhCoord (xFromXh xh)) := by
    rw [xhCoord_xFromXh hxh.1.le]; exact hu2_at.hasDerivAt
  have hd_right : HasDerivAt (fun ξ ↦ deriv u (xhCoord ξ))
      (deriv (deriv u) xh * (1 / √(xFromXh xh))) (xFromXh xh) :=
    hu2_hd.comp (xFromXh xh) hxh_d0
  have hd_prod : HasDerivAt (fun ξ ↦ (xhCoord ξ / 2) * deriv u (xhCoord ξ))
      (1 / (2 * √(xFromXh xh)) * deriv u (xhCoord (xFromXh xh)) +
        xhCoord (xFromXh xh) / 2 * (deriv (deriv u) xh * (1 / √(xFromXh xh))))
      (xFromXh xh) := hd_left.mul hd_right
  rw [hd_prod.deriv, xhCoord_xFromXh hxh.1.le, hsq_xFrom]
  field_simp [hxh.1.ne']; ring

/-- 2D radial disk Laplacian identity of Remark `rem:hardy`: for $U(x_1, x_2) =
u(\sqrt{x_1^2 + x_2^2})$ with $u \in C^2(0, 2)$ and $r = \sqrt{x_1^2 + x_2^2} \in (0, 2)$,
$\partial_{x_1}^2 U + \partial_{x_2}^2 U = u''(r) + \frac{1}{r} u'(r)$. -/
theorem hardy_radial_disk_laplacian {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Ioo (0 : ℝ) 2)) {x₁ x₂ : ℝ}
    (hr : √(x₁ ^ 2 + x₂ ^ 2) ∈ Set.Ioo (0 : ℝ) 2) :
    let U : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ u √(y₁ ^ 2 + y₂ ^ 2)
    let r : ℝ := √(x₁ ^ 2 + x₂ ^ 2)
    deriv (fun ξ ↦ deriv (fun η ↦ U η x₂) ξ) x₁ +
        deriv (fun σ ↦ deriv (fun τ ↦ U x₁ τ) σ) x₂ =
      deriv (deriv u) r + (1 / r) * deriv u r := by
  intro U r
  have hr_pos : 0 < r := hr.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsum_pos : 0 < x₁ ^ 2 + x₂ ^ 2 := by
    by_contra hle; push Not at hle
    have : r = 0 := Real.sqrt_eq_zero_of_nonpos hle
    exact hr_ne this
  have hopen1 : IsOpen {ξ : ℝ | √(ξ ^ 2 + x₂ ^ 2) ∈ Set.Ioo (0 : ℝ) 2} :=
    isOpen_Ioo.preimage (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
  have hopen2 : IsOpen {σ : ℝ | √(x₁ ^ 2 + σ ^ 2) ∈ Set.Ioo (0 : ℝ) 2} :=
    isOpen_Ioo.preimage (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
  have hU1 : (fun ξ ↦ deriv (fun η ↦ U η x₂) ξ) =ᶠ[𝓝 x₁]
      fun ξ ↦ (ξ / √(ξ ^ 2 + x₂ ^ 2)) * deriv u √(ξ ^ 2 + x₂ ^ 2) := by
    filter_upwards [hopen1.mem_nhds hr] with ξ hξ
    have hξ_ne : √(ξ ^ 2 + x₂ ^ 2) ≠ 0 := hξ.1.ne'
    have hs_pos : 0 < ξ ^ 2 + x₂ ^ 2 := by
      by_contra hle; push Not at hle; exact hξ_ne (Real.sqrt_eq_zero_of_nonpos hle)
    have hr_d : HasDerivAt (fun η : ℝ ↦ √(η ^ 2 + x₂ ^ 2)) (ξ / √(ξ ^ 2 + x₂ ^ 2)) ξ := by
      have hd1 : HasDerivAt (fun η : ℝ ↦ η ^ 2 + x₂ ^ 2) (2 * ξ) ξ := by
        simpa using ((hasDerivAt_pow 2 ξ).add_const (x₂ ^ 2))
      exact (hd1.sqrt hs_pos.ne').congr_deriv (by field_simp [hξ_ne])
    have hu_d := ((hu.contDiffAt (isOpen_Ioo.mem_nhds hξ)).differentiableAt
      (by norm_num)).hasDerivAt.comp ξ hr_d
    change deriv (u ∘ fun η ↦ √(η ^ 2 + x₂ ^ 2)) ξ =
      (ξ / √(ξ ^ 2 + x₂ ^ 2)) * deriv u √(ξ ^ 2 + x₂ ^ 2)
    rw [hu_d.deriv]; ring
  have hU2 : (fun σ ↦ deriv (fun τ ↦ U x₁ τ) σ) =ᶠ[𝓝 x₂]
      fun σ ↦ (σ / √(x₁ ^ 2 + σ ^ 2)) * deriv u √(x₁ ^ 2 + σ ^ 2) := by
    filter_upwards [hopen2.mem_nhds hr] with σ hσ
    have hσ_ne : √(x₁ ^ 2 + σ ^ 2) ≠ 0 := hσ.1.ne'
    have hs_pos : 0 < x₁ ^ 2 + σ ^ 2 := by
      by_contra hle; push Not at hle; exact hσ_ne (Real.sqrt_eq_zero_of_nonpos hle)
    have hr_d : HasDerivAt (fun τ : ℝ ↦ √(x₁ ^ 2 + τ ^ 2)) (σ / √(x₁ ^ 2 + σ ^ 2)) σ := by
      have hd1 : HasDerivAt (fun τ : ℝ ↦ x₁ ^ 2 + τ ^ 2) (2 * σ) σ := by
        simpa using ((hasDerivAt_pow 2 σ).const_add (x₁ ^ 2))
      exact (hd1.sqrt hs_pos.ne').congr_deriv (by field_simp [hσ_ne])
    have hu_d := ((hu.contDiffAt (isOpen_Ioo.mem_nhds hσ)).differentiableAt
      (by norm_num)).hasDerivAt.comp σ hr_d
    change deriv (u ∘ fun τ ↦ √(x₁ ^ 2 + τ ^ 2)) σ =
      (σ / √(x₁ ^ 2 + σ ^ 2)) * deriv u √(x₁ ^ 2 + σ ^ 2)
    rw [hu_d.deriv]; ring
  have hu2_at : DifferentiableAt ℝ (deriv u) r :=
    ((hu.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt
      (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero
  have hr1_d : HasDerivAt (fun ξ : ℝ ↦ √(ξ ^ 2 + x₂ ^ 2)) (x₁ / r) x₁ := by
    have hd1 : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + x₂ ^ 2) (2 * x₁) x₁ := by
      simpa using ((hasDerivAt_pow 2 x₁).add_const (x₂ ^ 2))
    exact (hd1.sqrt hsum_pos.ne').congr_deriv (by dsimp [r]; field_simp [hr_ne])
  have hr2_d : HasDerivAt (fun σ : ℝ ↦ √(x₁ ^ 2 + σ ^ 2)) (x₂ / r) x₂ := by
    have hd1 : HasDerivAt (fun σ : ℝ ↦ x₁ ^ 2 + σ ^ 2) (2 * x₂) x₂ := by
      simpa using ((hasDerivAt_pow 2 x₂).const_add (x₁ ^ 2))
    exact (hd1.sqrt hsum_pos.ne').congr_deriv (by dsimp [r]; field_simp [hr_ne])
  have h1 : deriv (fun ξ ↦ deriv (fun η ↦ U η x₂) ξ) x₁ =
      (x₁ / r) ^ 2 * deriv (deriv u) r + ((r ^ 2 - x₁ ^ 2) / r ^ 3) * deriv u r := by
    rw [hU1.deriv_eq]
    have hq : HasDerivAt (fun ξ ↦ ξ / √(ξ ^ 2 + x₂ ^ 2))
        ((1 * r - x₁ * (x₁ / r)) / r ^ 2) x₁ := (hasDerivAt_id x₁).div hr1_d hr_ne
    have hdu := hu2_at.hasDerivAt.comp x₁ hr1_d
    have hprod : HasDerivAt (fun ξ ↦ (ξ / √(ξ ^ 2 + x₂ ^ 2)) * deriv u √(ξ ^ 2 + x₂ ^ 2))
        (((1 * r - x₁ * (x₁ / r)) / r ^ 2) * deriv u r +
          (x₁ / r) * (deriv (deriv u) r * (x₁ / r))) x₁ := hq.mul hdu
    rw [hprod.deriv]; field_simp [hr_ne]; ring
  have h2 : deriv (fun σ ↦ deriv (fun τ ↦ U x₁ τ) σ) x₂ =
      (x₂ / r) ^ 2 * deriv (deriv u) r + ((r ^ 2 - x₂ ^ 2) / r ^ 3) * deriv u r := by
    rw [hU2.deriv_eq]
    have hq : HasDerivAt (fun σ ↦ σ / √(x₁ ^ 2 + σ ^ 2))
        ((1 * r - x₂ * (x₂ / r)) / r ^ 2) x₂ := (hasDerivAt_id x₂).div hr2_d hr_ne
    have hdu := hu2_at.hasDerivAt.comp x₂ hr2_d
    have hprod : HasDerivAt (fun σ ↦ (σ / √(x₁ ^ 2 + σ ^ 2)) * deriv u √(x₁ ^ 2 + σ ^ 2))
        (((1 * r - x₂ * (x₂ / r)) / r ^ 2) * deriv u r +
          (x₂ / r) * (deriv (deriv u) r * (x₂ / r))) x₂ := hq.mul hdu
    rw [hprod.deriv]; field_simp [hr_ne]; ring
  have hr_sq : r ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt hsum_pos.le
  rw [h1, h2]
  calc (x₁ / r) ^ 2 * deriv (deriv u) r + ((r ^ 2 - x₁ ^ 2) / r ^ 3) * deriv u r +
        ((x₂ / r) ^ 2 * deriv (deriv u) r + ((r ^ 2 - x₂ ^ 2) / r ^ 3) * deriv u r)
      = ((x₁ ^ 2 + x₂ ^ 2) / r ^ 2) * deriv (deriv u) r +
          ((2 * r ^ 2 - (x₁ ^ 2 + x₂ ^ 2)) / r ^ 3) * deriv u r := by ring
    _ = (r ^ 2 / r ^ 2) * deriv (deriv u) r + ((2 * r ^ 2 - r ^ 2) / r ^ 3) * deriv u r := by
          rw [hr_sq]
    _ = deriv (deriv u) r + (1 / r) * deriv u r := by field_simp [hr_ne]; ring

/-- Diagonal rescaling $\tilde{\xi} = \varphi(\hat{x})\,\bar{\xi} / \sqrt{\hat{x}}$ of
Remark `rem:invariant`. -/
@[expose] def rescaledRiemannXi (φ xh xib : ℝ) : ℝ := φ * xib / √xh

/-- Diagonal rescaling $\tilde{\eta} = \psi(\hat{x})\,\bar{\eta} / \sqrt{\hat{x}}$ of
Remark `rem:invariant`. -/
@[expose] def rescaledRiemannEta (ψ xh etab : ℝ) : ℝ := ψ * etab / √xh

/-- First rescaled off-diagonal coupling
$c_1(\hat{x}) = \varphi(\hat{x}) / (2\psi(\hat{x})\hat{x})$ of Remark `rem:invariant`. -/
@[expose] def rescaledCoupling1 (φ ψ xh : ℝ) : ℝ := φ / (2 * ψ * xh)

/-- Second rescaled off-diagonal coupling
$c_2(\hat{x}) = -\psi(\hat{x}) / (2\varphi(\hat{x})\hat{x})$ of Remark `rem:invariant`. -/
@[expose] def rescaledCoupling2 (φ ψ xh : ℝ) : ℝ := -ψ / (2 * φ * xh)

@[simp] theorem rescaledRiemannXi_apply (φ xh xib : ℝ) :
    rescaledRiemannXi φ xh xib = φ * xib / √xh := rfl

@[simp] theorem rescaledRiemannEta_apply (ψ xh etab : ℝ) :
    rescaledRiemannEta ψ xh etab = ψ * etab / √xh := rfl

@[simp] theorem rescaledCoupling1_apply (φ ψ xh : ℝ) :
    rescaledCoupling1 φ ψ xh = φ / (2 * ψ * xh) := rfl

@[simp] theorem rescaledCoupling2_apply (φ ψ xh : ℝ) :
    rescaledCoupling2 φ ψ xh = -ψ / (2 * φ * xh) := rfl

/-- Diagonal rescaling PDE of Remark `rem:invariant`: under $\tilde{\xi} = \varphi\,\bar{\xi} /
\sqrt{\hat{x}}$ and $\tilde{\eta} = \psi\,\bar{\eta} / \sqrt{\hat{x}}$, the off-diagonal
couplings are $c_1(\hat{x}) = \varphi/(2\psi\hat{x})$ and
$c_2(\hat{x}) = -\psi/(2\varphi\hat{x})$. -/
theorem rescaledRiemann_ode {φ ψ : ℝ → ℝ} {xib etab : ℝ → ℝ → ℝ} {T : ℝ}
    (hφ_diff : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, DifferentiableAt ℝ φ xh)
    (hψ_diff : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, DifferentiableAt ℝ ψ xh)
    (hφ_ne : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, φ xh ≠ 0)
    (hψ_ne : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ψ xh ≠ 0)
    (hxib : ContDiffOn ℝ 1 (Function.uncurry xib) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hetab : ContDiffOn ℝ 1 (Function.uncurry etab) (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T))
    (hpde : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ xib xh σ) t = deriv (fun ρ ↦ xib ρ t) xh + etab xh t / (2 * xh) ∧
        deriv (fun σ ↦ etab xh σ) t = -deriv (fun ρ ↦ etab ρ t) xh - xib xh t / (2 * xh)) :
    let xit : ℝ → ℝ → ℝ := fun xh t ↦ rescaledRiemannXi (φ xh) xh (xib xh t)
    let etat : ℝ → ℝ → ℝ := fun xh t ↦ rescaledRiemannEta (ψ xh) xh (etab xh t)
    ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      deriv (fun σ ↦ xit xh σ) t =
        deriv (fun ρ ↦ xit ρ t) xh + (1 / (2 * xh) - deriv φ xh / φ xh) * xit xh t +
          rescaledCoupling1 (φ xh) (ψ xh) xh * etat xh t ∧
      deriv (fun σ ↦ etat xh σ) t =
        -deriv (fun ρ ↦ etat ρ t) xh - (1 / (2 * xh) - deriv ψ xh / ψ xh) * etat xh t +
          rescaledCoupling2 (φ xh) (ψ xh) xh * xit xh t := by
  intro xit etat xh hxh t ht
  have hsq_pos : 0 < √xh := Real.sqrt_pos.mpr hxh.1
  have hsq_ne : √xh ≠ 0 := hsq_pos.ne'
  have hxibt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hxib hxh ht).differentiableAt
  have hetabt := (partialT_hasDerivAt isOpen_Ioo isOpen_Ioo hetab hxh ht).differentiableAt
  have hxibx := partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hxib hxh ht
  have hetabx := partialX_hasDerivAt isOpen_Ioo isOpen_Ioo hetab hxh ht
  obtain ⟨h1, h2⟩ := hpde xh hxh t ht
  have hxit_x : deriv (fun ρ ↦ xit ρ t) xh =
      ((deriv φ xh * xib xh t + φ xh * deriv (fun ρ ↦ xib ρ t) xh) * √xh -
        (φ xh * xib xh t) * (1 / (2 * √xh))) / (√xh) ^ 2 := by
    have hd := (((hφ_diff xh hxh).hasDerivAt.mul hxibx).div
      (Real.hasDerivAt_sqrt hxh.1.ne') hsq_ne)
    rw [← hxibx.deriv] at hd
    exact hd.deriv
  have hetat_x : deriv (fun ρ ↦ etat ρ t) xh =
      ((deriv ψ xh * etab xh t + ψ xh * deriv (fun ρ ↦ etab ρ t) xh) * √xh -
        (ψ xh * etab xh t) * (1 / (2 * √xh))) / (√xh) ^ 2 := by
    have hd := (((hψ_diff xh hxh).hasDerivAt.mul hetabx).div
      (Real.hasDerivAt_sqrt hxh.1.ne') hsq_ne)
    rw [← hetabx.deriv] at hd
    exact hd.deriv
  have hφ0 := hφ_ne xh hxh; have hψ0 := hψ_ne xh hxh
  have hsq2 : √xh ^ 2 = xh := Real.sq_sqrt hxh.1.le
  refine ⟨?_, ?_⟩
  · change deriv (fun σ ↦ φ xh * xib xh σ / √xh) t = _
    rw [deriv_div_const, deriv_const_mul _ hxibt, h1, hxit_x, hsq2]
    dsimp [xit, etat, rescaledRiemannXi, rescaledRiemannEta, rescaledCoupling1]
    generalize h_s : √xh = s at hsq_ne hsq2 ⊢
    generalize h_φ : φ xh = φ₀ at hφ0 ⊢; generalize h_ψ : ψ xh = ψ₀ at hψ0 ⊢
    generalize h_dφ : deriv φ xh = dφ; generalize h_dξ : deriv (fun ρ ↦ xib ρ t) xh = dξ
    generalize h_ξ : xib xh t = ξ₀; generalize h_η : etab xh t = η₀
    subst hsq2; field_simp [hsq_ne, hφ0, hψ0]; ring
  · change deriv (fun σ ↦ ψ xh * etab xh σ / √xh) t = _
    rw [deriv_div_const, deriv_const_mul _ hetabt, h2, hetat_x, hsq2]
    dsimp [xit, etat, rescaledRiemannXi, rescaledRiemannEta, rescaledCoupling2]
    generalize h_s : √xh = s at hsq_ne hsq2 ⊢
    generalize h_φ : φ xh = φ₀ at hφ0 ⊢; generalize h_ψ : ψ xh = ψ₀ at hψ0 ⊢
    generalize h_dψ : deriv ψ xh = dψ; generalize h_dη : deriv (fun ρ ↦ etab ρ t) xh = dη
    generalize h_ξ : xib xh t = ξ₀; generalize h_η : etab xh t = η₀
    subst hsq2; field_simp [hsq_ne, hφ0, hψ0]; ring

/-- Invariant coupling product \eqref{eq:product} of Remark `rem:invariant`:
$c_1(\hat{x})\,c_2(\hat{x}) = -\frac{1}{4\hat{x}^2}$ for every nonvanishing rescaling
$(\varphi, \psi)$. -/
theorem rescaledCoupling_product {φ ψ xh : ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hxh : xh ≠ 0) :
    rescaledCoupling1 φ ψ xh * rescaledCoupling2 φ ψ xh = -(1 / (4 * xh ^ 2)) := by
  simp only [rescaledCoupling1, rescaledCoupling2]
  field_simp [hφ, hψ, hxh]; ring

/-- Lower bound $\max\{|c_1(\hat{x})|, |c_2(\hat{x})|\} \ge \frac{1}{2\hat{x}}$ on $(0, 2)$
for every nonvanishing rescaling $(\varphi, \psi)$. -/
theorem le_max_abs_rescaledCoupling {φ ψ xh : ℝ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hxh : 0 < xh) :
    1 / (2 * xh) ≤ max |rescaledCoupling1 φ ψ xh| |rescaledCoupling2 φ ψ xh| := by
  let M := max |rescaledCoupling1 φ ψ xh| |rescaledCoupling2 φ ψ xh|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hprod : |rescaledCoupling1 φ ψ xh| * |rescaledCoupling2 φ ψ xh| = (1 / (2 * xh)) ^ 2 := by
    rw [← abs_mul, rescaledCoupling_product hφ hψ hxh.ne', abs_neg,
      abs_of_pos (by positivity)]
    ring
  have hsq : (1 / (2 * xh)) ^ 2 ≤ M ^ 2 := by
    rw [← hprod, sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hM_nn
  nlinarith [show (0 : ℝ) < 1 / (2 * xh) by positivity]

/-- Unboundedness of couplings on $(0, 2)$ under any nonvanishing diagonal rescaling
$(\varphi, \psi)$ (Remark `rem:invariant`). -/
theorem not_bddAbove_rescaledCoupling {φ ψ : ℝ → ℝ}
    (hφ : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, φ xh ≠ 0) (hψ : ∀ xh ∈ Set.Ioo (0 : ℝ) 2, ψ xh ≠ 0) :
    ¬ BddAbove ((fun xh ↦ max |rescaledCoupling1 (φ xh) (ψ xh) xh|
      |rescaledCoupling2 (φ xh) (ψ xh) xh|) '' Set.Ioo (0 : ℝ) 2) := by
  rintro ⟨B, hB⟩
  let xh : ℝ := 1 / (2 * (max B 0 + 1))
  have h1 : 1 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
  have hxh_mem : xh ∈ Set.Ioo (0 : ℝ) 2 := by
    refine ⟨by dsimp [xh]; positivity, ?_⟩
    have hlt : xh < 1 := by dsimp [xh]; rw [div_lt_one (by positivity)]; linarith
    linarith
  have hle : 1 / (2 * xh) ≤ max B 0 :=
    (le_max_abs_rescaledCoupling (hφ xh hxh_mem) (hψ xh hxh_mem) hxh_mem.1).trans
      ((hB ⟨xh, hxh_mem, rfl⟩).trans (le_max_left B 0))
  have heq : 1 / (2 * xh) = max B 0 + 1 := by
    dsimp [xh]; field_simp [show max B 0 + 1 ≠ 0 by linarith]
  linarith

/-- Any $2 \times 2$ matrix commuting with $\mathrm{diag}(1, -1)$ is diagonal
(Remark `rem:invariant`). -/
theorem commute_diag_one_neg_one_diagonal (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hcomm : M * Matrix.diagonal ![1, -1] = Matrix.diagonal ![1, -1] * M) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h01 := congr_fun (congr_fun hcomm 0) 1
  have h10 := congr_fun (congr_fun hcomm 1) 0
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
    hne01, hne10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
  constructor <;> linarith

end Papers.arxiv_2609_14947
