module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_07198.PlanarODE
public import Papers.arxiv_2605_07198.PoincareChartU1
public import TauCeti.Analysis.ODE.CenterEquation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2605_07198.CenterManifoldBounds

/-!
# Local Center Manifold at the Origin and Center-Equation Asymptotics

Formalizes the Perron `C¹` center-manifold fixed point around `E₀ = (0, 0)`, the local center
manifold invariance and quartic approximations (`\label{eq:UBTW-dyn5}`–`\label{eq:UBTW-dyn8}`),
and the slow-wedge center-equation asymptotic decay via `TauCeti.IsCenterEquationSolution` for
Yu Ichida's preprint *"Minimal speed of unbounded traveling wave solutions for a 1D
reaction-diffusion equation and their relationship with the dynamics at infinity"*
(`arXiv:2605.07198v1`, Section 3.1) under standard Lean axioms.

## Main declarations

* `exists_localCenterManifold`: local `C¹` invariant center manifold `h` near `E₀` with
  `h(0) = h'(0) = 0`, `h(x) = c⁻² x³ + O(x⁴)`, exact invariance on
  `diagDesingField` and `desingField`, and `\label{eq:UBTW-dyn6}`–`\label{eq:UBTW-dyn8}`.
* `tendsto_mul_sq_of_positive_slowWedge`: asymptotic decay `ψ / φ → 0`, `ψ / φ³ → -c⁻¹`,
  `TauCeti.IsCenterEquationSolution (2 / c)` for `φ²`, and `t * φ(t)² → c / 2`.
* `neg_half_le_asympSlopePlus`, `tendsto_mul_sq_of_asympSlopePlus_wedge`: slow-wedge corollary
  on the asymptotic-slope region `0 < φ t ∧ M_+ * φ t < ψ t < 0`.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Subsection 3.1
(`\label{sub:UBTW-dyn1}`, `\label{eq:UBTW-dyn5}`–`\label{eq:UBTW-dyn8}`).

## Formalization Notes

None (uses the exact diagonalized vector field `diagDesingField` from `PlanarODE.lean`).
-/

public section

namespace Papers.arxiv_2605_07198

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### 1. Perron Integral Operator, Contraction, and Fixed Point -/

section PerronContraction

private noncomputable def perronRaw {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (s : ℝ) (p : perronC1Set δ) (x₀ : ℝ) : ℝ :=
  ∫ τ in Iic (0 : ℝ), Real.exp (c * τ) *
    gcδ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ))

private noncomputable def perronRawDeriv {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (s : ℝ) (p : perronC1Set δ) (x₀ : ℝ) : ℝ :=
  ∫ τ in Iic (0 : ℝ), Real.exp (c * τ) *
    (gc₁ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) +
      gc₂ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) *
        p.1.2 (pflow hc hδ p x₀ τ)) * pflowDeriv hc hδ p x₀ τ

private lemma norm_exp_gcδ_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (t : ℝ) (q : ℝ × ℝ) :
    ‖Real.exp (c * t) * gcδ c s δ q‖ ≤ (gcK c s * δ ^ 3) * Real.exp (c * t) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_gcδ_le_delta hc hδ q) (Real.exp_pos _).le

private lemma exp_mul_exp_le {a b r τ : ℝ} (hτ : τ ≤ 0) (hr : r ≤ a + b) :
    Real.exp (a * τ) * Real.exp (b * τ) ≤ Real.exp (r * τ) := by
  rw [← Real.exp_add, Real.exp_le_exp]; nlinarith

private lemma abs_pow_le_exp_mul {x x₀ a τ : ℝ} (n : ℕ)
    (hx : |x| ≤ |x₀| * Real.exp (a * τ)) : |x| ^ n ≤ |x₀| ^ n * Real.exp ((n : ℝ) * a * τ) :=
  (pow_le_pow_left₀ (abs_nonneg _) hx n).trans_eq (by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc])

private lemma abs_integral_Iic_le_of_exp_bound {r : ℝ} (M : ℝ) (hr : 0 < r) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Iic (0 : ℝ)) volume)
    (hbd : ∀ τ ∈ Iic (0 : ℝ), ‖g τ‖ ≤ M * Real.exp (r * τ)) :
    |∫ τ in Iic (0 : ℝ), g τ| ≤ M / r :=
  (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hg.norm ((integrableOn_exp_mul_Iic hr 0).const_mul M)
      measurableSet_Iic hbd).trans_eq (by
      rw [integral_const_mul, integral_exp_mul_Iic hr 0, mul_zero, Real.exp_zero,
        mul_div_assoc', mul_one]))

private lemma continuous_perronPair {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) :
    Continuous fun τ ↦ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) :=
  (ODE.continuous_globalSolution_apply _ _ x₀).prodMk
    (p.1.1.continuous.comp (ODE.continuous_globalSolution_apply _ _ x₀))

private lemma integrableOn_perronRaw {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) : IntegrableOn (fun τ ↦ Real.exp (c * τ) *
      gcδ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ))) (Iic (0 : ℝ)) volume :=
  ((integrableOn_exp_mul_Iic hc 0).const_mul (gcK c s * δ ^ 3)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((lipschitzWith_gcδ hc hδ).continuous.comp
        (continuous_perronPair hc hδ p x₀))).aestronglyMeasurable
    (ae_of_all _ fun τ ↦ norm_exp_gcδ_le hc hδ τ _)

private lemma abs_perronRaw_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : perronC1Set δ)
    (x₀ : ℝ) : |perronRaw hc hδ s p x₀| ≤ gcK c s * δ ^ 3 / c :=
  abs_integral_Iic_le_of_exp_bound (gcK c s * δ ^ 3) hc (integrableOn_perronRaw hc hδ p x₀)
    fun _ _ ↦ norm_exp_gcδ_le hc hδ _ _

private lemma perronRaw_zero {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (p : perronC1Set δ) :
    perronRaw hc hδ s p 0 = 0 := by
  rw [perronRaw, show (fun τ ↦ Real.exp (c * τ) *
      gcδ c s δ (pflow hc hδ p 0 τ, p.1.1 (pflow hc hδ p 0 τ))) = fun _ ↦ 0 from funext fun τ ↦ by
    rw [pflow_def, redFlow_zero_init hc hδ (perron_lip p) (perron_zero p) τ, perron_zero p,
      gcδ_apply, gc₀_apply, cutoff_zero]; ring, integral_zero]

private lemma perron_diff_integral_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ < c) (p₁ p₂ : perronC1Set δ) (x₁ x₂ M : ℝ)
    (hmax : ∀ τ ≤ 0, max |pflow hc hδ p₁ x₁ τ - pflow hc hδ p₂ x₂ τ|
      |p₁.1.1 (pflow hc hδ p₁ x₁ τ) - p₂.1.1 (pflow hc hδ p₂ x₂ τ)| ≤
        M * Real.exp (-fcL c δ * τ)) :
    |perronRaw hc hδ s p₁ x₁ - perronRaw hc hδ s p₂ x₂| ≤
      (3 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ)) * M := by
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  rw [perronRaw, perronRaw, ← integral_sub (integrableOn_perronRaw hc hδ p₁ x₁)
    (integrableOn_perronRaw hc hδ p₂ x₂)]
  refine (abs_integral_Iic_le_of_exp_bound (3 * cutM₁ * gcK c s * δ ^ 2 * M) (sub_pos.mpr hs1)
    ((integrableOn_perronRaw hc hδ p₁ x₁).sub (integrableOn_perronRaw hc hδ p₂ x₂))
    fun τ hτ ↦ ?_).trans_eq (by ring)
  rw [Pi.sub_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hG := (lipschitzWith_gcδ hc hδ (s := s)).dist_le_mul
    (pflow hc hδ p₁ x₁ τ, p₁.1.1 (pflow hc hδ p₁ x₁ τ))
    (pflow hc hδ p₂ x₂ τ, p₂.1.1 (pflow hc hδ p₂ x₂ τ))
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ 3 * cutM₁ * gcK c s * δ ^ 2),
    Prod.dist_eq, Real.dist_eq] at hG
  calc Real.exp (c * τ) * _
      ≤ Real.exp (c * τ) * (3 * cutM₁ * gcK c s * δ ^ 2 * (M * Real.exp (-fcL c δ * τ))) :=
        mul_le_mul_of_nonneg_left
          (hG.trans (mul_le_mul_of_nonneg_left (hmax τ hτ) (by positivity))) (Real.exp_pos _).le
    _ = 3 * cutM₁ * gcK c s * δ ^ 2 * M * Real.exp ((c - fcL c δ) * τ) := by
        rw [show (c - fcL c δ) * τ = c * τ + -fcL c δ * τ by ring, Real.exp_add]; ring

private lemma continuous_perronDerivIntegrand {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x₀ : ℝ) : Continuous fun τ ↦ Real.exp (c * τ) *
      (gc₁ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) +
        gc₂ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) *
          p.1.2 (pflow hc hδ p x₀ τ)) * pflowDeriv hc hδ p x₀ τ := by
  have hcut : Continuous (cutoff δ) := by
    rw [cutoff_def]
    exact continuous_const.mul (contDiff_cut₁.continuous.comp (continuous_id.div_const δ))
  have hdcut : Continuous (deriv (cutoff δ)) := by
    rw [show deriv (cutoff δ) = fun x ↦ deriv cut₁ (x / δ) from
      funext fun x ↦ (hasDerivAt_cutoff hδ x).deriv]
    exact (contDiff_cut₁.continuous_deriv (by norm_num)).comp (continuous_id.div_const δ)
  have hφ := ODE.continuous_globalSolution_apply (redField c δ p.1.1)
    (lipschitzWith_redField hc hδ (perron_lip p)) x₀
  have hG1 : Continuous fun q : ℝ × ℝ ↦ gc₁ c s δ q := by rw [gc₁_def]; fun_prop
  have hG2 : Continuous fun q : ℝ × ℝ ↦ gc₂ c s δ q := by rw [gc₂_def]; fun_prop
  have hv : Continuous (pflowDeriv hc hδ p x₀) := by
    rw [pflowDeriv_def]
    exact Real.continuous_exp.comp (intervalIntegral.continuous_primitive (fun a b ↦
      ((continuous_redFieldDeriv hδ p).comp hφ).intervalIntegrable a b) 0)
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((hG1.comp (continuous_perronPair hc hδ p x₀)).add
      ((hG2.comp (continuous_perronPair hc hδ p x₀)).mul (p.1.2.continuous.comp hφ)))).mul hv

private lemma abs_perrongc₀ombo_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x : ℝ) :
    |gc₁ c s δ (x, p.1.1 x) + gc₂ c s δ (x, p.1.1 x) * p.1.2 x| ≤
      9 / 2 * cutM₁ * gcK c s * δ ^ 2 := by
  have hg : |p.1.2 x| ≤ 2⁻¹ :=
    (BoundedContinuousFunction.norm_coe_le_norm p.1.2 x).trans (perron_norm_snd_le p)
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul]
  calc _ ≤ 3 * cutM₁ * gcK c s * δ ^ 2 + (3 * cutM₁ * gcK c s * δ ^ 2) * 2⁻¹ := by
        gcongr; exacts [abs_gc₁_le hc hδ _, abs_gc₂_le hc hδ _]
    _ = 9 / 2 * cutM₁ * gcK c s * δ ^ 2 := by ring

private lemma norm_perronDerivIntegrand_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p : perronC1Set δ) (x : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    ‖Real.exp (c * τ) *
      (gc₁ c s δ (pflow hc hδ p x τ, p.1.1 (pflow hc hδ p x τ)) +
        gc₂ c s δ (pflow hc hδ p x τ, p.1.1 (pflow hc hδ p x τ)) *
          p.1.2 (pflow hc hδ p x τ)) * pflowDeriv hc hδ p x τ‖ ≤
      (9 / 2 * cutM₁ * gcK c s * δ ^ 2) * Real.exp ((c - fcL c δ) * τ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (pflowDeriv_pos hc hδ p x τ)]
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  calc _ ≤ Real.exp (c * τ) * (9 / 2 * cutM₁ * gcK c s * δ ^ 2) * Real.exp (-fcL c δ * τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_perrongc₀ombo_le hc hδ p _)
          (Real.exp_pos _).le) (pflowDeriv_le hc hδ p x hτ)
          (pflowDeriv_pos hc hδ p x τ).le (by positivity)
    _ = (9 / 2 * cutM₁ * gcK c s * δ ^ 2) * (Real.exp (c * τ) * Real.exp (-fcL c δ * τ)) := by ring
    _ ≤ (9 / 2 * cutM₁ * gcK c s * δ ^ 2) * Real.exp ((c - fcL c δ) * τ) := by
        gcongr; exact exp_mul_exp_le hτ le_rfl

private lemma integrableOn_perronDeriv {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ < c) (p : perronC1Set δ) (x₀ : ℝ) : IntegrableOn (fun τ ↦ Real.exp (c * τ) *
      (gc₁ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) +
        gc₂ c s δ (pflow hc hδ p x₀ τ, p.1.1 (pflow hc hδ p x₀ τ)) *
          p.1.2 (pflow hc hδ p x₀ τ)) * pflowDeriv hc hδ p x₀ τ) (Iic (0 : ℝ)) volume :=
  ((integrableOn_exp_mul_Iic (sub_pos.mpr hs1) 0).const_mul
    (9 / 2 * cutM₁ * gcK c s * δ ^ 2)).mono'
    (continuous_perronDerivIntegrand hc hδ p x₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun _ hτ ↦
      norm_perronDerivIntegrand_le hc hδ p x₀ hτ)

private lemma hasDerivAt_perronRaw {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ < c) (p : perronC1Set δ) (x₀ : ℝ) :
    HasDerivAt (perronRaw hc hδ s p) (perronRawDeriv hc hδ s p x₀) x₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x τ ↦ Real.exp (c * τ) * gcδ c s δ (pflow hc hδ p x τ, p.1.1 (pflow hc hδ p x τ)))
    (F' := fun x τ ↦ Real.exp (c * τ) *
      (gc₁ c s δ (pflow hc hδ p x τ, p.1.1 (pflow hc hδ p x τ)) +
        gc₂ c s δ (pflow hc hδ p x τ, p.1.1 (pflow hc hδ p x τ)) *
          p.1.2 (pflow hc hδ p x τ)) * pflowDeriv hc hδ p x τ)
    Filter.univ_mem (Filter.Eventually.of_forall fun x ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((lipschitzWith_gcδ hc hδ).continuous.comp
          (continuous_perronPair hc hδ p x))).aestronglyMeasurable)
    (integrableOn_perronRaw hc hδ p x₀)
    (continuous_perronDerivIntegrand hc hδ p x₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun τ hτ x _ ↦
      norm_perronDerivIntegrand_le hc hδ p x hτ)
    ((integrableOn_exp_mul_Iic (sub_pos.mpr hs1) 0).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Iic fun τ hτ x _ ↦
      ((hasDerivAt_gcδ_comp (c := c) (s := s) hδ
        (perron_hasDerivAt p (pflow hc hδ p x τ))).comp x
        (hasDerivAt_pflow hc hδ p x hτ)).const_mul (Real.exp (c * τ)) |>.congr_deriv
        (by ring))).2

private lemma abs_perronRawDeriv_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ < c) (p : perronC1Set δ) (x₀ : ℝ) :
    |perronRawDeriv hc hδ s p x₀| ≤ (9 / 2 * cutM₁ * gcK c s * δ ^ 2) / (c - fcL c δ) :=
  abs_integral_Iic_le_of_exp_bound (9 / 2 * cutM₁ * gcK c s * δ ^ 2) (sub_pos.mpr hs1)
    (integrableOn_perronDeriv hc hδ hs1 p x₀)
    fun _ hτ ↦ norm_perronDerivIntegrand_le hc hδ p x₀ hτ

private noncomputable def dh₀ (c s δ : ℝ) : ℝ :=
  (9 * gcK c s * cutM₀ * δ + 9 * cutM₁ * gcK c s * δ ^ 2) +
    (18 * cutM₁ * gcK c s * δ ^ 2 / c) * (24 * c⁻¹ * cutM₀ * δ + fcL c δ)

private noncomputable def dg₀ (c s δ : ℝ) : ℝ :=
  9 / 2 * cutM₁ * gcK c s * δ ^ 2 + (18 * cutM₁ * gcK c s * δ ^ 2 / c) * fcL c δ

private lemma perronRawDeriv_diff_le {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ ≤ c / 8) (p₁ p₂ : perronC1Set δ) (x₁ x₂ : ℝ) :
    |perronRawDeriv hc hδ s p₁ x₁ - perronRawDeriv hc hδ s p₂ x₂| ≤
      (2 / c) * (dh₀ c s δ * (|x₁ - x₂| + dist p₁.1.1 p₂.1.1) +
        dg₀ c s δ * dist p₁.1.2 p₂.1.2) := by
  have hLF := fcL_pos hc hδ; have hs1' : fcL c δ < c := by linarith
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  have hM1 : 0 ≤ cutM₁ := by linarith [one_le_cutM₁]
  have hMc : 0 ≤ cutM₀ := by have := one_le_cutM₂; rw [cutM₀_def]; positivity
  let Δ₁ := |x₁ - x₂| + dist p₁.1.1 p₂.1.1; let Δ₂ := dist p₁.1.2 p₂.1.2
  let L_G := 9 / 2 * cutM₁ * gcK c s * δ ^ 2; let C_m := dh₀ c s δ * Δ₁ + dg₀ c s δ * Δ₂
  rw [perronRawDeriv, perronRawDeriv, ← integral_sub (integrableOn_perronDeriv hc hδ hs1' p₁ x₁)
    (integrableOn_perronDeriv hc hδ hs1' p₂ x₂)]
  refine (abs_integral_Iic_le_of_exp_bound C_m (half_pos hc)
    ((integrableOn_perronDeriv hc hδ hs1' p₁ x₁).sub
      (integrableOn_perronDeriv hc hδ hs1' p₂ x₂)) fun τ hτ ↦ ?_).trans_eq
    (by dsimp [C_m, Δ₁, Δ₂]; field_simp [hc.ne'])
  rw [Real.norm_eq_abs]
  let q₁ := (pflow hc hδ p₁ x₁ τ, p₁.1.1 (pflow hc hδ p₁ x₁ τ))
  let q₂ := (pflow hc hδ p₂ x₂ τ, p₂.1.1 (pflow hc hδ p₂ x₂ τ))
  let D := Δ₁ * Real.exp (-fcL c δ * τ); have hD : 0 ≤ D := by positivity
  have hφ : |q₁.1 - q₂.1| ≤ D := (abs_sub_le _ _ _).trans
    ((add_le_add (redFlow_dist_init_le hc hδ (perron_lip p₁) x₁ x₂ hτ)
      (redFlow_dist_h_le hc hδ (perron_lip p₁) (perron_lip p₂) x₂ hτ)).trans (by rw [← add_mul]))
  have hexp1 : 1 ≤ Real.exp (-fcL c δ * τ) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hLF.le) hτ)
  have hdq : dist q₁ q₂ ≤ 2 * D := by
    have hl := (perron_lip p₁).dist_le_mul q₁.1 q₂.1
    have hb := BoundedContinuousFunction.dist_coe_le_dist q₂.1 (f := p₁.1.1) (g := p₂.1.1)
    simp only [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq] at hl hb
    have h1 := hl.trans (mul_le_mul_of_nonneg_left hφ (by norm_num))
    have h2 : |p₁.1.1 q₂.1 - q₂.2| ≤ D :=
      (hb.trans (le_mul_of_one_le_right dist_nonneg hexp1)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (Real.exp_pos _).le)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (by linarith) ((abs_sub_le _ (p₁.1.1 q₂.1) _).trans (by linarith))
  have hgp : |p₁.1.2 q₁.1 - p₂.1.2 q₂.1| ≤ D + Δ₂ := by
    have h1 := (perron_lip_snd p₁).dist_le_mul q₁.1 q₂.1
    have h2 := BoundedContinuousFunction.dist_coe_le_dist q₂.1 (f := p₁.1.2) (g := p₂.1.2)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    exact (abs_sub_le _ (p₁.1.2 q₂.1) _).trans (add_le_add (h1.trans hφ) h2)
  have ⟨hg1, hg2⟩ := abs_gc₁_and_gc₂_sub_le (s := s) hc hδ q₁ q₂
  have hp12 : |p₁.1.2 q₁.1| ≤ 2⁻¹ :=
    (BoundedContinuousFunction.norm_coe_le_norm p₁.1.2 q₁.1).trans (perron_norm_snd_le p₁)
  let A₁ := gc₁ c s δ q₁ + gc₂ c s δ q₁ * p₁.1.2 q₁.1
  let A₂ := gc₁ c s δ q₂ + gc₂ c s δ q₂ * p₂.1.2 q₂.1
  have hA2 : |A₂| ≤ L_G := abs_perrongc₀ombo_le hc hδ p₂ q₂.1
  have hG2bd := abs_gc₂_le (s := s) hc hδ q₂
  let α := 9 * gcK c s * cutM₀ * δ + 9 * cutM₁ * gcK c s * δ ^ 2
  have hA12 : |A₁ - A₂| ≤ α * D + L_G * Δ₂ := by
    rw [show A₁ - A₂ = (gc₁ c s δ q₁ - gc₁ c s δ q₂) + (gc₂ c s δ q₁ - gc₂ c s δ q₂) *
        p₁.1.2 q₁.1 + gc₂ c s δ q₂ * (p₁.1.2 q₁.1 - p₂.1.2 q₂.1) by dsimp [A₁, A₂]; ring]
    have htri : |gc₁ c s δ q₁ - gc₁ c s δ q₂ + (gc₂ c s δ q₁ - gc₂ c s δ q₂) * p₁.1.2 q₁.1 +
        gc₂ c s δ q₂ * (p₁.1.2 q₁.1 - p₂.1.2 q₂.1)| ≤ |gc₁ c s δ q₁ - gc₁ c s δ q₂| +
        |gc₂ c s δ q₁ - gc₂ c s δ q₂| * |p₁.1.2 q₁.1| +
        |gc₂ c s δ q₂| * |p₁.1.2 q₁.1 - p₂.1.2 q₂.1| :=
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq (by simp [abs_mul])
    calc _ ≤ _ := htri
      _ ≤ 3 * gcK c s * cutM₀ * δ * (2 * D) + (3 * gcK c s * cutM₀ * δ * (2 * D)) * 2⁻¹ +
          (3 * cutM₁ * gcK c s * δ ^ 2) * (D + Δ₂) :=
        add_le_add (add_le_add
          (hg1.trans (mul_le_mul_of_nonneg_left hdq (by positivity)))
          (mul_le_mul (hg2.trans (mul_le_mul_of_nonneg_left hdq (by positivity))) hp12
            (abs_nonneg _) (by positivity)))
          (mul_le_mul hG2bd hgp (abs_nonneg _) (by positivity))
      _ ≤ α * D + L_G * Δ₂ := by
          dsimp [α, L_G]; linarith [show 0 ≤ cutM₁ * gcK c s * δ ^ 2 * D by positivity,
            show 0 ≤ cutM₁ * gcK c s * δ ^ 2 * Δ₂ by positivity]
  have hv1 : |pflowDeriv hc hδ p₁ x₁ τ| ≤ Real.exp (-fcL c δ * τ) :=
    (abs_of_pos (pflowDeriv_pos hc hδ p₁ x₁ τ)).trans_le (pflowDeriv_le hc hδ p₁ x₁ hτ)
  have htau_exp : -τ ≤ (c / 4)⁻¹ * Real.exp (-(c / 4) * τ) :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(c / 4) * τ)] :
      -(c / 4) * τ ≤ Real.exp (-(c / 4) * τ))
      (by positivity : 0 ≤ (c / 4)⁻¹)).trans_eq' (by field_simp [hc.ne'])
  let M_v := (24 * c⁻¹ * cutM₀ * δ + fcL c δ) * Δ₁ + fcL c δ * Δ₂
  have hMv : 0 ≤ M_v := by positivity
  have hv12 : |pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ| ≤
      (4 / c) * Real.exp ((-2 * fcL c δ - c / 4) * τ) * M_v := by
    refine (pflowDeriv_diff_le hc hδ p₁ p₂ x₁ x₂ hτ).trans ?_
    rw [show (-2 * fcL c δ - c / 4) * τ = -2 * fcL c δ * τ + -(c / 4) * τ by ring,
      Real.exp_add, show 4 / c = (c / 4)⁻¹ by field_simp]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htau_exp (Real.exp_pos _).le) hMv).trans_eq (by ring)
  rw [Pi.sub_apply, show Real.exp (c * τ) * A₁ * pflowDeriv hc hδ p₁ x₁ τ -
      Real.exp (c * τ) * A₂ * pflowDeriv hc hδ p₂ x₂ τ =
      Real.exp (c * τ) * ((A₁ - A₂) * pflowDeriv hc hδ p₁ x₁ τ +
        A₂ * (pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ)) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |(A₁ - A₂) * pflowDeriv hc hδ p₁ x₁ τ +
      A₂ * (pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ)| ≤
      |A₁ - A₂| * |pflowDeriv hc hδ p₁ x₁ τ| +
      |A₂| * |pflowDeriv hc hδ p₁ x₁ τ - pflowDeriv hc hδ p₂ x₂ τ| :=
    (abs_add_le _ _).trans_eq (by simp [abs_mul])
  calc Real.exp (c * τ) * _
      ≤ Real.exp (c * τ) * ((α * D + L_G * Δ₂) * Real.exp (-fcL c δ * τ) +
          L_G * ((4 / c) * Real.exp ((-2 * fcL c δ - c / 4) * τ) * M_v)) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add
          (mul_le_mul hA12 hv1 (abs_nonneg _) (by positivity))
          (mul_le_mul hA2 hv12 (abs_nonneg _) (by positivity)))) (Real.exp_pos _).le
    _ = α * Δ₁ * (Real.exp (c * τ) * Real.exp (-2 * fcL c δ * τ)) +
          L_G * Δ₂ * (Real.exp (c * τ) * Real.exp (-fcL c δ * τ)) +
          L_G * (4 / c) * M_v * (Real.exp (c * τ) * Real.exp ((-2 * fcL c δ - c / 4) * τ)) := by
        dsimp only [D]; rw [show -2 * fcL c δ * τ = -fcL c δ * τ + -fcL c δ * τ by ring,
          Real.exp_add]; ring
    _ ≤ C_m * Real.exp ((c / 2) * τ) := by
        have h1 := exp_mul_exp_le hτ (by linarith : c / 2 ≤ c + -2 * fcL c δ)
        have h2 := exp_mul_exp_le hτ (by linarith : c / 2 ≤ c + -fcL c δ)
        have h3 := exp_mul_exp_le hτ (by linarith : c / 2 ≤ c + (-2 * fcL c δ - c / 4))
        have hsum : (α * Δ₁ + L_G * Δ₂ + L_G * (4 / c) * M_v) * Real.exp ((c / 2) * τ) =
            C_m * Real.exp ((c / 2) * τ) := by
          congr 1; dsimp only [C_m, dh₀, dg₀, α, L_G, M_v]; ring
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α * Δ₁),
          mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L_G * Δ₂),
          mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ L_G * (4 / c) * M_v)]

private noncomputable def perronMap {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ ≤ c / 8)
    (hs2 : 3 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹)
    (hs3 : gcK c s * δ ^ 3 / c ≤ δ / 2)
    (hs4 : 9 / 2 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹)
    (hs5 : (2 / c) * dh₀ c s δ ≤ 1)
    (p : perronC1Set δ) : perronC1Set δ :=
  let hlip : LipschitzWith (2⁻¹ : ℝ≥0) (perronRaw hc hδ s p) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq]
      refine (perron_diff_integral_le hc hδ (by linarith) p p x₁ x₂ |x₁ - x₂|
        fun τ hτ ↦ max_le (redFlow_dist_init_le hc hδ (perron_lip p) x₁ x₂ hτ) ?_).trans
        (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _))
      have hd := (perron_lip p).dist_le_mul (pflow hc hδ p x₁ τ) (pflow hc hδ p x₂ τ)
      rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq] at hd
      exact (hd.trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num))).trans
        (redFlow_dist_init_le hc hδ (perron_lip p) x₁ x₂ hτ)
  let glip : LipschitzWith 1 (perronRawDeriv hc hδ s p) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      have hd := perronRawDeriv_diff_le (s := s) hc hδ hs1 p p x₁ x₂
      simp only [dist_self, add_zero, mul_zero] at hd; rw [← mul_assoc] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_right hs5 (abs_nonneg _)).trans_eq (one_mul _))
  let h_b : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨perronRaw hc hδ s p, hlip.continuous⟩ (2 * (gcK c s * δ ^ 3 / c)) fun x y ↦ by
      rw [ContinuousMap.coe_mk, Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (abs_perronRaw_le hc hδ p x)
        (abs_perronRaw_le hc hδ p y) |>.trans_eq (by ring))
  let g_b : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨perronRawDeriv hc hδ s p, glip.continuous⟩
    (2 * ((9 / 2 * cutM₁ * gcK c s * δ ^ 2) / (c - fcL c δ))) fun x y ↦ by
      rw [ContinuousMap.coe_mk, Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (abs_perronRawDeriv_le (s := s) hc hδ (by linarith) p x)
        (abs_perronRawDeriv_le (s := s) hc hδ (by linarith) p y) |>.trans_eq (by ring))
  ⟨(h_b, g_b), (mem_perronC1Set_iff).mpr ⟨perronRaw_zero hc hδ p,
    fun x ↦ by simpa [h_b, g_b, BoundedContinuousFunction.mkOfBound_coe] using
      hasDerivAt_perronRaw hc hδ (by linarith) p x,
    (BoundedContinuousFunction.norm_le (by
      have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
      exact (div_nonneg (mul_nonneg hK (pow_nonneg hδ.le 3)) hc.le).trans hs3)).mpr fun x ↦
      (abs_perronRaw_le hc hδ p x).trans hs3,
    (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun x ↦
      (abs_perronRawDeriv_le hc hδ (by linarith) p x).trans hs4,
    glip⟩⟩

private lemma contractingWith_perronMap {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hs1 : fcL c δ ≤ c / 8)
    (hs2 : 3 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹)
    (hs3 : gcK c s * δ ^ 3 / c ≤ δ / 2)
    (hs4 : 9 / 2 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹)
    (hs5 : (2 / c) * dh₀ c s δ ≤ 1 / 4)
    (hs6 : 6 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹)
    (hs7 : (2 / c) * dg₀ c s δ ≤ 1 / 4) :
    ContractingWith (2⁻¹ : ℝ≥0)
      (perronMap hc hδ hs1 hs2 hs3 hs4 (hs5.trans (by norm_num))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  let m := max (dist p₁.1.1 p₂.1.1) (dist p₁.1.2 p₂.1.2)
  have hm : 0 ≤ m := le_max_of_le_left dist_nonneg
  rw [Subtype.dist_eq, Prod.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]; change max _ _ ≤ 2⁻¹ * m
  refine max_le ?_ ?_
  · rw [BoundedContinuousFunction.dist_le (mul_nonneg (by positivity) hm)]; intro x₀
    rw [Real.dist_eq, perronMap, perronMap, BoundedContinuousFunction.mkOfBound_coe,
      BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, ContinuousMap.coe_mk]
    refine (perron_diff_integral_le hc hδ (by linarith) p₁ p₂ x₀ x₀ (2 * dist p₁.1.1 p₂.1.1)
      fun τ hτ ↦ ?_).trans ?_
    · have hφ := redFlow_dist_h_le hc hδ (perron_lip p₁) (perron_lip p₂) x₀ hτ
      have hexp1 : 1 ≤ Real.exp (-fcL c δ * τ) :=
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (fcL_pos hc hδ).le) hτ)
      have ha := (perron_lip p₁).dist_le_mul (pflow hc hδ p₁ x₀ τ) (pflow hc hδ p₂ x₀ τ)
      have hb := BoundedContinuousFunction.dist_coe_le_dist (pflow hc hδ p₂ x₀ τ)
        (f := p₁.1.1) (g := p₂.1.1)
      simp only [NNReal.coe_inv, NNReal.coe_ofNat, Real.dist_eq] at ha hb
      have h1 := ha.trans (mul_le_mul_of_nonneg_left hφ (by positivity))
      have h2 := hb.trans (le_mul_of_one_le_right dist_nonneg hexp1)
      simp only [pflow_def] at h1 h2 ⊢
      have h2eq : 2 * dist p₁.1.1 p₂.1.1 * Real.exp (-fcL c δ * τ) =
          2 * (dist p₁.1.1 p₂.1.1 * Real.exp (-fcL c δ * τ)) := by ring
      have hde : 0 ≤ dist p₁.1.1 p₂.1.1 * Real.exp (-fcL c δ * τ) :=
        mul_nonneg dist_nonneg (Real.exp_pos _).le
      exact max_le (hφ.trans (by linarith))
        ((abs_sub_le _ (p₁.1.1 (redFlow hc hδ (perron_lip p₂) x₀ τ)) _).trans (by linarith))
    · rw [show 3 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) * (2 * dist p₁.1.1 p₂.1.1) =
          (6 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ)) * dist p₁.1.1 p₂.1.1 by ring]
      exact (mul_le_mul_of_nonneg_right hs6 dist_nonneg).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  · rw [BoundedContinuousFunction.dist_le (mul_nonneg (by positivity) hm)]; intro x₀
    rw [Real.dist_eq, perronMap, perronMap, BoundedContinuousFunction.mkOfBound_coe,
      BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, ContinuousMap.coe_mk]
    have hd := perronRawDeriv_diff_le (s := s) hc hδ hs1 p₁ p₂ x₀ x₀
    simp only [sub_self, abs_zero, zero_add] at hd
    refine hd.trans ?_; rw [mul_add, ← mul_assoc, ← mul_assoc]
    have h1 := (mul_le_mul_of_nonneg_right hs5 dist_nonneg).trans
      (mul_le_mul_of_nonneg_left (le_max_left (dist p₁.1.1 p₂.1.1) (dist p₁.1.2 p₂.1.2))
        (by norm_num))
    have h2 := (mul_le_mul_of_nonneg_right hs7 dist_nonneg).trans
      (mul_le_mul_of_nonneg_left (le_max_right (dist p₁.1.1 p₂.1.1) (dist p₁.1.2 p₂.1.2))
        (by norm_num))
    linarith

private lemma exists_perron_fixedPoint {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (p₀ : perronC1Set δ),
      fcL c δ ≤ c / 8 ∧ (∀ x : ℝ, p₀.1.1 x = perronRaw hc hδ s p₀ x) := by
  have hK : 0 < gcK c s := by rw [gcK_def]; positivity
  have hM1 : 1 ≤ cutM₁ := one_le_cutM₁; have hM2 : 1 ≤ cutM₂ := one_le_cutM₂
  have hMc : 0 < cutM₀ := by rw [cutM₀_def]; positivity
  let B := (8 / c) * (9 * gcK c s * cutM₀ + 9 * cutM₁ * gcK c s +
    (18 * cutM₁ * gcK c s / c) * (24 * c⁻¹ * cutM₀ + 24 * cutM₁ * c⁻¹))
  let A : ℝ := 1 + 24 * cutM₁ * c⁻¹ * 8 / c + 48 * cutM₁ * gcK c s / c + 2 * gcK c s / c + B
  have hA : 0 < A := by dsimp [A, B]; positivity
  have hA1 : 0 ≤ 24 * cutM₁ * c⁻¹ * 8 / c := by positivity
  have hA2 : 0 ≤ 48 * cutM₁ * gcK c s / c := by positivity
  have hA3 : 0 ≤ 2 * gcK c s / c := by positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let δ : ℝ := min 1 A⁻¹; have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr hA)
  have hδ1 : δ ≤ 1 := min_le_left _ _; have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hδA : A * δ ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le).trans_eq
    (mul_inv_cancel₀ hA.ne')
  have hcoeff : ∀ {C : ℝ}, 0 ≤ C → C ≤ A → C * δ ^ 2 ≤ 1 := fun {C} hC hCA ↦
    (mul_le_mul_of_nonneg_left hδsq hC).trans ((mul_le_mul_of_nonneg_right hCA hδ.le).trans hδA)
  have hs1 : fcL c δ ≤ c / 8 := by
    rw [fcL_apply, ← div_le_one (by positivity : 0 < c / 8)]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hcoeff (C := 24 * cutM₁ * c⁻¹ * 8 / c) (by positivity) (by dsimp [A]; linarith)
  have hcLF : c / 2 ≤ c - fcL c δ := by linarith
  have hs6 : 6 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹ := by
    have h12 : (48 * cutM₁ * gcK c s / c) * δ ^ 2 ≤ 1 :=
      hcoeff (by positivity) (by dsimp [A]; linarith)
    calc _ ≤ 6 * cutM₁ * gcK c s * δ ^ 2 / (c / 2) := by gcongr
      _ ≤ 2⁻¹ := by linarith [show 6 * cutM₁ * gcK c s * δ ^ 2 / (c / 2) =
          (1 / 4) * ((48 * cutM₁ * gcK c s / c) * δ ^ 2) by ring]
  have h0_le : 0 ≤ cutM₁ * gcK c s * δ ^ 2 := by positivity
  have hs2 : 3 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹ :=
    (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans hs6
  have hs4 : 9 / 2 * cutM₁ * gcK c s * δ ^ 2 / (c - fcL c δ) ≤ 2⁻¹ :=
    (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans hs6
  have hs3 : gcK c s * δ ^ 3 / c ≤ δ / 2 := by
    have h2K : (2 * gcK c s / c) * δ ^ 2 ≤ 1 := hcoeff (by positivity) (by dsimp [A]; linarith)
    calc gcK c s * δ ^ 3 / c = (1 / 2) * ((2 * gcK c s / c) * δ ^ 2) * δ := by ring
      _ ≤ δ / 2 := by nlinarith
  have hs5 : (2 / c) * dh₀ c s δ ≤ 1 / 4 := by
    have hδsq1 : δ ^ 2 ≤ 1 := hδsq.trans hδ1
    calc (2 / c) * dh₀ c s δ
        ≤ (2 / c) * ((9 * gcK c s * cutM₀ + 9 * cutM₁ * gcK c s +
            (18 * cutM₁ * gcK c s / c) * (24 * c⁻¹ * cutM₀ + 24 * cutM₁ * c⁻¹)) * δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [dh₀]; rw [fcL_apply]
          calc _ ≤ (9 * gcK c s * cutM₀ * δ + 9 * cutM₁ * gcK c s * δ) +
                  (18 * cutM₁ * gcK c s * 1 / c) *
                    (24 * c⁻¹ * cutM₀ * δ + 24 * cutM₁ * c⁻¹ * δ) := by gcongr
            _ = _ := by ring
      _ ≤ (1 / 4) * (A * δ) := by
          rw [show (2 / c) * ((9 * gcK c s * cutM₀ + 9 * cutM₁ * gcK c s +
            (18 * cutM₁ * gcK c s / c) * (24 * c⁻¹ * cutM₀ + 24 * cutM₁ * c⁻¹)) * δ) =
            (1 / 4) * (B * δ) by dsimp [B]; ring]; gcongr; dsimp [A]; linarith
      _ ≤ 1 / 4 := by linarith
  have hs7 : (2 / c) * dg₀ c s δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by
      dsimp [dg₀, dh₀]; linarith [show 0 ≤ cutM₁ * gcK c s * δ ^ 2 by positivity,
        show 0 ≤ gcK c s * cutM₀ * δ by positivity,
        show 0 ≤ (18 * cutM₁ * gcK c s * δ ^ 2 / c) * (24 * c⁻¹ * cutM₀ * δ) by positivity])
      (by positivity)).trans hs5
  have hcs : CompleteSpace (perronC1Set δ) := (isClosed_perronC1Set δ).completeSpace_coe
  have hne : Nonempty (perronC1Set δ) := nonempty_perronC1Set hδ.le
  let T := perronMap hc hδ hs1 hs2 hs3 hs4 (hs5.trans (by norm_num))
  have hcontr := contractingWith_perronMap hc hδ hs1 hs2 hs3 hs4 hs5 hs6 hs7
  refine ⟨δ, hδ, hcontr.fixedPoint T, hs1, fun x ↦ ?_⟩
  simpa [T, perronMap, BoundedContinuousFunction.mkOfBound_coe] using
    (congrArg (fun p : perronC1Set δ ↦ p.1.1 x) hcontr.fixedPoint_isFixedPt).symm

end PerronContraction

/-! ### 2. Local C¹ Center Manifold at the Origin -/

section LocalCenterManifold

private lemma le_of_barrier_hasDerivAt {a b B : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (ha : f a ≤ B)
    (hbarrier : ∀ u ∈ Ico a b, f u = B → ∃ d < 0, HasDerivAt f d u) : f b ≤ B := by
  by_contra! hgt
  let S : Set ℝ := Icc a b ∩ f ⁻¹' Iic B
  have hS_closed : IsClosed S := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := bddAbove_Icc.mono Set.inter_subset_left
  let t₀ := sSup S
  have ht₀ : t₀ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, ha⟩ hS_bdd
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀.1.2 fun heq ↦ by
    have hmem : f t₀ ≤ B := ht₀.2; rw [heq] at hmem; linarith
  have hft₀ : f t₀ = B := by
    refine le_antisymm ht₀.2 (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf_cont t₀ ht₀.1).tendsto
      (B - f t₀) (sub_pos.mpr hlt)
    let t₁ := min b (t₀ + r / 2)
    have ht₀_le : t₀ ≤ t₁ := le_min ht₀_lt.le (by linarith)
    have ht₁_mem : t₁ ∈ S := ⟨⟨ht₀.1.1.trans ht₀_le, min_le_left _ _⟩, by
      have hb := hball ⟨ht₀.1.1.trans ht₀_le, min_le_left _ _⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_le)]
        linarith [min_le_right b (t₀ + r / 2)])
      rw [Real.dist_eq] at hb; simp only [Set.mem_preimage, Set.mem_Iic]
      linarith [(abs_lt.mp hb).2]⟩
    exact (lt_min ht₀_lt (by linarith)).not_ge (le_csSup hS_bdd ht₁_mem)
  obtain ⟨d, hd_neg, hd⟩ := hbarrier t₀ ⟨ht₀.1.1, ht₀_lt⟩ hft₀
  obtain ⟨k, hk_neg, hk_mem⟩ := ((hd.tendsto_slope_zero_right.eventually
    (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsGT (sub_pos.mpr ht₀_lt))).exists
  have hk_lt : f (t₀ + k) < f t₀ := by
    rw [smul_eq_mul] at hk_neg
    nlinarith [mul_lt_mul_of_pos_left hk_neg hk_mem.1, mul_inv_cancel₀ hk_mem.1.ne']
  exact (lt_add_of_pos_right t₀ hk_mem.1).not_ge (le_csSup hS_bdd
    ⟨⟨by linarith [ht₀.1.1, hk_mem.1], by linarith [hk_mem.2]⟩, hk_lt.le.trans ht₀.2⟩)

private lemma mul_cube_ge_of_abs_le_half {u v : ℝ} (hv : |v| ≤ |u| / 2) :
    u ^ 4 / 8 ≤ u * (u + v) ^ 3 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hv
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hu zero_le_two)
      (by linarith [(abs_le.mp hv).1]) 3) hu).trans_eq' (by ring)
  · rw [abs_of_nonpos hu] at hv
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ -(u / 2))
      (by linarith [(abs_le.mp hv).2] : -(u / 2) ≤ -(u + v)) 3
    have hpow' : (u + v) ^ 3 ≤ (u / 2) ^ 3 := by
      linarith [show (-(u / 2)) ^ 3 = -(u / 2) ^ 3 by ring,
        show (-(u + v)) ^ 3 = -(u + v) ^ 3 by ring]
    exact (mul_le_mul_of_nonpos_left hpow' hu).trans_eq' (by ring)

private lemma abs_cubic_tail_le {u v M₀ : ℝ}
    (hv_half : |v| ≤ |u| / 2) (hv_cube : |v| ≤ M₀ * |u| ^ 3) :
    |3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3| ≤ (19 / 4) * M₀ * |u| ^ 5 := by
  have h1 : 3 * |u| ^ 2 * |v| ≤ 3 * M₀ * |u| ^ 5 :=
    (mul_le_mul_of_nonneg_left hv_cube (by positivity)).trans_eq (by ring)
  have h2 : 3 * |u| * |v| ^ 2 ≤ (3 / 2) * M₀ * |u| ^ 5 := by
    rw [show 3 * |u| * |v| ^ 2 = (3 * |u| * |v|) * |v| by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv_half (by positivity)) hv_cube
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |v| ^ 3 ≤ (1 / 4) * M₀ * |u| ^ 5 := by
    rw [show |v| ^ 3 = |v| ^ 2 * |v| by ring]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv_half 2) hv_cube
      (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have htri : |3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3| ≤
      3 * |u| ^ 2 * |v| + 3 * |u| * |v| ^ 2 + |v| ^ 3 :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
      (by simp [abs_mul, abs_pow])
  linarith

private lemma perron_fixedPoint_cube_bound {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₀ : perronC1Set δ) (hs1 : fcL c δ ≤ c / 8)
    (hfix : ∀ x : ℝ, p₀.1.1 x = perronRaw hc hδ s p₀ x) (x₀ : ℝ) :
    |p₀.1.1 x₀| ≤ (8 * gcK c s / (5 * c)) * |x₀| ^ 3 := by
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  let r : ℝ := 5 * c / 8
  rw [hfix x₀, perronRaw]
  refine (abs_integral_Iic_le_of_exp_bound (gcK c s * |x₀| ^ 3) (by positivity : 0 < r)
    (integrableOn_perronRaw hc hδ p₀ x₀) fun τ hτ ↦ ?_).trans_eq (by dsimp [r]; ring)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hG := abs_gcδ_le (s := s) hc hδ
    ((perron_abs_le p₀ (pflow hc hδ p₀ x₀ τ)).trans (half_le_self (abs_nonneg _)))
  have hpow : |pflow hc hδ p₀ x₀ τ| ^ 3 ≤ |x₀| ^ 3 * Real.exp (-3 * fcL c δ * τ) :=
    (abs_pow_le_exp_mul 3
      (redFlow_abs_le hc hδ (perron_lip p₀) (perron_zero p₀) x₀ hτ)).trans_eq
      (by simp only [Nat.cast_ofNat]; ring)
  calc _ ≤ Real.exp (c * τ) * (gcK c s * (|x₀| ^ 3 * Real.exp (-3 * fcL c δ * τ))) :=
        mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hpow hK))
          (Real.exp_pos _).le
    _ = (gcK c s * |x₀| ^ 3) * (Real.exp (c * τ) * Real.exp (-3 * fcL c δ * τ)) := by ring
    _ ≤ (gcK c s * |x₀| ^ 3) * Real.exp (r * τ) := by
        gcongr; exact exp_mul_exp_le hτ (by dsimp only [r]; linarith)

private lemma perron_fixedPoint_quartic_err {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₀ : perronC1Set δ) (hs1 : fcL c δ ≤ c / 8)
    (hfix : ∀ x : ℝ, p₀.1.1 x = perronRaw hc hδ s p₀ x) :
    let M₀ := 8 * gcK c s / (5 * c)
    let A₁ := gcK c s * M₀ * δ + 24 * c⁻¹ ^ 2 * (8 / c) * δ
    let A₂ := (gcK c s + c⁻¹) * δ ^ 3 * (2 / δ) ^ 4
    let C₀ := 4 * max A₁ A₂ / c
    0 < C₀ ∧ ∀ x₀ : ℝ, |x₀| ≤ δ → |p₀.1.1 x₀ - c⁻¹ ^ 2 * x₀ ^ 3| ≤ C₀ * |x₀| ^ 4 := by
  intro M₀ A₁ A₂ C₀
  have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hA₂ : 0 < A₂ := by dsimp [A₂]; positivity
  refine ⟨by dsimp [C₀]; positivity, fun x₀ hx₀ ↦ ?_⟩
  let h : ℝ → ℝ := p₀.1.1; let φf : ℝ → ℝ := pflow hc hδ p₀ x₀
  have hint_lead : IntegrableOn (fun τ : ℝ ↦ Real.exp (c * τ) * (c⁻¹ * x₀ ^ 3))
      (Iic (0 : ℝ)) volume := (integrableOn_exp_mul_Iic hc 0).mul_const (c⁻¹ * x₀ ^ 3)
  have hlead_eq : ∫ τ in Iic (0 : ℝ), Real.exp (c * τ) * (c⁻¹ * x₀ ^ 3) = c⁻¹ ^ 2 * x₀ ^ 3 := by
    rw [integral_mul_const, integral_exp_mul_Iic hc 0, mul_zero, Real.exp_zero, one_div]; ring
  rw [hfix x₀, perronRaw, ← hlead_eq, ← integral_sub (integrableOn_perronRaw hc hδ p₀ x₀) hint_lead]
  refine (abs_integral_Iic_le_of_exp_bound (max A₁ A₂ * |x₀| ^ 4) (by positivity : 0 < c / 4)
    ((integrableOn_perronRaw hc hδ p₀ x₀).sub hint_lead) fun τ hτ ↦ ?_).trans_eq
    (by dsimp [C₀]; ring)
  rw [Pi.sub_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hτ' : τ ≤ 0 := hτ
  have hflow := redFlow_abs_le hc hδ (perron_lip p₀) (perron_zero p₀) x₀ hτ'
  have hx5 : |x₀| ^ 5 ≤ δ * |x₀| ^ 4 :=
    (pow_succ' |x₀| 4).symm ▸ mul_le_mul_of_nonneg_right hx₀ (by positivity)
  rcases le_or_gt |φf τ| (δ / 2) with hle | hgt
  · have hG := abs_gcδ_sub_le (s := s) hc hδ
      ((perron_abs_le p₀ (φf τ)).trans (half_le_self (abs_nonneg _)))
    rw [cutoff_eq_self hδ hle] at hG
    have hcube_h := perron_fixedPoint_cube_bound hc hδ p₀ hs1 hfix (φf τ)
    have hpow5 : |φf τ| ^ 5 ≤ |x₀| ^ 5 * Real.exp (-5 * fcL c δ * τ) :=
      (abs_pow_le_exp_mul 5 hflow).trans_eq (by simp only [Nat.cast_ofNat]; ring)
    have hexp5 : Real.exp (c * τ) * Real.exp (-5 * fcL c δ * τ) ≤ Real.exp ((c / 4) * τ) :=
      exp_mul_exp_le hτ' (by linarith)
    have hterm1 : Real.exp (c * τ) * |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * φf τ ^ 3| ≤
        gcK c s * M₀ * δ * |x₀| ^ 4 * Real.exp ((c / 4) * τ) := by
      dsimp only [h, M₀]
      have hG' : |gcδ c s δ (φf τ, p₀.1.1 (φf τ)) - c⁻¹ * φf τ ^ 3| ≤
          gcK c s * |φf τ| ^ 2 * (8 * gcK c s / (5 * c) * |φf τ| ^ 3) := hG.trans (by gcongr)
      calc _ ≤ Real.exp (c * τ) * (gcK c s * |φf τ| ^ 2 * (8 * gcK c s / (5 * c) * |φf τ| ^ 3)) :=
            mul_le_mul_of_nonneg_left hG' (Real.exp_pos _).le
        _ ≤ gcK c s * (8 * gcK c s / (5 * c)) * |x₀| ^ 5 *
              (Real.exp (c * τ) * Real.exp (-5 * fcL c δ * τ)) := by
            rw [show gcK c s * |φf τ| ^ 2 * (8 * gcK c s / (5 * c) * |φf τ| ^ 3) =
              gcK c s * (8 * gcK c s / (5 * c)) * |φf τ| ^ 5 by ring,
              ← mul_assoc, mul_comm (Real.exp _)]
            have := mul_le_mul_of_nonneg_left hpow5
              (by positivity : 0 ≤ gcK c s * (8 * gcK c s / (5 * c)))
            linarith [show Real.exp (c * τ) * (gcK c s * (8 * gcK c s / (5 * c)) *
              (|x₀| ^ 5 * Real.exp (-5 * fcL c δ * τ))) = gcK c s * (8 * gcK c s / (5 * c)) *
              |x₀| ^ 5 * (Real.exp (c * τ) * Real.exp (-5 * fcL c δ * τ)) by ring,
              mul_le_mul_of_nonneg_left this (Real.exp_pos (c * τ)).le]
        _ ≤ gcK c s * (8 * gcK c s / (5 * c)) * (δ * |x₀| ^ 4) * Real.exp ((c / 4) * τ) := by gcongr
        _ = _ := by ring
    have hquad : |φf τ ^ 2 + φf τ * x₀ + x₀ ^ 2| ≤ 3 * |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ) := by
      have hexp1 : 1 ≤ Real.exp (-fcL c δ * τ) :=
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (fcL_pos hc hδ).le) hτ')
      have htri : |φf τ ^ 2 + φf τ * x₀ + x₀ ^ 2| ≤ |φf τ| ^ 2 + |φf τ| * |x₀| + |x₀| ^ 2 :=
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
          (by simp [abs_pow, abs_mul])
      have h2 : |φf τ| ^ 2 ≤ |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ) :=
        (abs_pow_le_exp_mul 2 hflow).trans_eq (by simp only [Nat.cast_ofNat]; ring)
      have h12 : |φf τ| * |x₀| ≤ |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ) :=
        (mul_le_mul hflow (le_mul_of_one_le_right (abs_nonneg _) hexp1) (abs_nonneg _)
          (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]; congr 2; ring)
      have h02 : |x₀| ^ 2 ≤ |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ) :=
        le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by nlinarith [(fcL_pos hc hδ).le]))
      linarith
    have htau_exp : -τ ≤ (8 / c) * Real.exp (-(c / 8) * τ) :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(c / 8) * τ)] :
        -(c / 8) * τ ≤ Real.exp (-(c / 8) * τ))
        (by positivity : 0 ≤ 8 / c)).trans_eq' (by field_simp [hc.ne'])
    have hterm2 : Real.exp (c * τ) * (c⁻¹ * |φf τ ^ 3 - x₀ ^ 3|) ≤
        24 * c⁻¹ ^ 2 * (8 / c) * δ * |x₀| ^ 4 * Real.exp ((c / 4) * τ) := by
      have hsub : |pflow hc hδ p₀ x₀ τ - x₀| ≤
          8 * c⁻¹ * |x₀| ^ 3 * ((8 / c) * Real.exp (-(c / 8) * τ)) * Real.exp (-3 * fcL c δ * τ) :=
        (redFlow_sub_self_le hc hδ p₀ x₀ hτ').trans (by gcongr)
      rw [show φf τ ^ 3 - x₀ ^ 3 = (φf τ - x₀) * (φf τ ^ 2 + φf τ * x₀ + x₀ ^ 2) by ring, abs_mul]
      dsimp only [φf]
      calc Real.exp (c * τ) * (c⁻¹ * (|pflow hc hδ p₀ x₀ τ - x₀| *
              |pflow hc hδ p₀ x₀ τ ^ 2 + pflow hc hδ p₀ x₀ τ * x₀ + x₀ ^ 2|))
          ≤ Real.exp (c * τ) * (c⁻¹ * ((8 * c⁻¹ * |x₀| ^ 3 *
              ((8 / c) * Real.exp (-(c / 8) * τ)) * Real.exp (-3 * fcL c δ * τ)) *
              (3 * |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ)))) := by gcongr
        _ ≤ 24 * c⁻¹ ^ 2 * (8 / c) * (δ * |x₀| ^ 4) *
              (Real.exp ((c - c / 8) * τ) * Real.exp (-5 * fcL c δ * τ)) := by
            rw [show Real.exp (c * τ) * (c⁻¹ * ((8 * c⁻¹ * |x₀| ^ 3 *
              ((8 / c) * Real.exp (-(c / 8) * τ)) * Real.exp (-3 * fcL c δ * τ)) *
              (3 * |x₀| ^ 2 * Real.exp (-2 * fcL c δ * τ)))) = 24 * c⁻¹ ^ 2 * (8 / c) * |x₀| ^ 5 *
              ((Real.exp (c * τ) * Real.exp (-(c / 8) * τ)) *
                (Real.exp (-3 * fcL c δ * τ) * Real.exp (-2 * fcL c δ * τ))) by ring]
            gcongr; exacts [exp_mul_exp_le hτ' (by linarith), exp_mul_exp_le hτ' (by linarith)]
        _ ≤ 24 * c⁻¹ ^ 2 * (8 / c) * (δ * |x₀| ^ 4) * Real.exp ((c / 4) * τ) := by
            gcongr; exact exp_mul_exp_le hτ' (by linarith)
        _ = _ := by ring
    have htri : |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * x₀ ^ 3| ≤
        |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * φf τ ^ 3| + c⁻¹ * |φf τ ^ 3 - x₀ ^ 3| :=
      (abs_sub_le _ (c⁻¹ * φf τ ^ 3) _).trans_eq (by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)])
    calc Real.exp (c * τ) * |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * x₀ ^ 3|
        ≤ Real.exp (c * τ) * |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * φf τ ^ 3| +
            Real.exp (c * τ) * (c⁻¹ * |φf τ ^ 3 - x₀ ^ 3|) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ ≤ A₁ * |x₀| ^ 4 * Real.exp ((c / 4) * τ) := by dsimp [A₁]; linarith
      _ ≤ (max A₁ A₂ * |x₀| ^ 4) * Real.exp ((c / 4) * τ) := by gcongr; exact le_max_left _ _
  · have h1_le : 1 ≤ ((2 / δ) * |x₀|) * Real.exp (-fcL c δ * τ) := by
      have hlt : 1 < (2 / δ) * |φf τ| := by rw [div_mul_eq_mul_div, one_lt_div hδ]; linarith
      exact hlt.le.trans ((mul_le_mul_of_nonneg_left hflow (by positivity)).trans_eq (by ring))
    have h1_pow : 1 ≤ (2 / δ) ^ 4 * |x₀| ^ 4 * Real.exp (-4 * fcL c δ * τ) := by
      have hp := pow_le_pow_left₀ zero_le_one h1_le 4
      rw [one_pow, mul_pow, mul_pow, ← Real.exp_nat_mul] at hp
      exact hp.trans_eq (by simp only [Nat.cast_ofNat]; ring)
    have hGbd : |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * x₀ ^ 3| ≤ (gcK c s + c⁻¹) * δ ^ 3 := by
      have hx3 : |c⁻¹ * x₀ ^ 3| ≤ c⁻¹ * δ ^ 3 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hc), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx₀ 3) (by positivity)
      exact (abs_sub _ _).trans
        ((add_le_add (abs_gcδ_le_delta (s := s) hc hδ _) hx3).trans_eq (by ring))
    calc Real.exp (c * τ) * |gcδ c s δ (φf τ, h (φf τ)) - c⁻¹ * x₀ ^ 3|
        ≤ Real.exp (c * τ) * ((gcK c s + c⁻¹) * δ ^ 3 *
            ((2 / δ) ^ 4 * |x₀| ^ 4 * Real.exp (-4 * fcL c δ * τ))) := by
          gcongr; exact hGbd.trans (le_mul_of_one_le_right (by positivity) h1_pow)
      _ ≤ A₂ * |x₀| ^ 4 * Real.exp ((c / 4) * τ) := by
          rw [show Real.exp (c * τ) * ((gcK c s + c⁻¹) * δ ^ 3 * ((2 / δ) ^ 4 * |x₀| ^ 4 *
            Real.exp (-4 * fcL c δ * τ))) = A₂ * |x₀| ^ 4 *
            (Real.exp (c * τ) * Real.exp (-4 * fcL c δ * τ)) by dsimp [A₂]; ring]
          gcongr; exact exp_mul_exp_le hτ (by linarith)
      _ ≤ (max A₁ A₂ * |x₀| ^ 4) * Real.exp ((c / 4) * τ) := by gcongr; exact le_max_right _ _

private lemma hasDerivAt_perron_comp_pflow {c s δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₀ : perronC1Set δ) (hfix : ∀ x : ℝ, p₀.1.1 x = perronRaw hc hδ s p₀ x)
    (x₀ t : ℝ) :
    HasDerivAt (fun u ↦ p₀.1.1 (pflow hc hδ p₀ x₀ u))
      (-c * p₀.1.1 (pflow hc hδ p₀ x₀ t) +
        gcδ c s δ (pflow hc hδ p₀ x₀ t, p₀.1.1 (pflow hc hδ p₀ x₀ t))) t := by
  let φf : ℝ → ℝ := pflow hc hδ p₀ x₀
  let g : ℝ → ℝ := fun v ↦ gcδ c s δ (φf v, p₀.1.1 (φf v))
  let F : ℝ → ℝ := fun v ↦ Real.exp (c * v) * g v
  have hfc₀ont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((lipschitzWith_gcδ hc hδ).continuous.comp (continuous_perronPair hc hδ p₀ x₀))
  have hF_int : ∀ u : ℝ, IntegrableOn F (Iic u) volume := fun u ↦
    ((integrableOn_exp_mul_Iic hc u).const_mul (gcK c s * δ ^ 3)).mono'
      hfc₀ont.aestronglyMeasurable (ae_of_all _ fun v ↦ norm_exp_gcδ_le hc hδ v _)
  have hshift : ∀ u : ℝ, p₀.1.1 (φf u) = Real.exp (-c * u) * ∫ v in Iic u, F v := fun u ↦ by
    rw [hfix (φf u), perronRaw]
    have hadd : (fun τ ↦ Real.exp (c * τ) *
        gcδ c s δ (pflow hc hδ p₀ (φf u) τ, p₀.1.1 (pflow hc hδ p₀ (φf u) τ))) =
        fun τ ↦ Real.exp (-c * u) * F (u + τ) := by
      ext τ
      have hfl : pflow hc hδ p₀ (φf u) τ = φf (u + τ) :=
        (ODE.globalSolution_add (redField c δ p₀.1.1)
          (lipschitzWith_redField hc hδ (perron_lip p₀)) x₀ u τ).symm
      rw [hfl]; dsimp only [F, g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hadd, integral_const_mul]; congr 1
    have hmp := (measurePreserving_add_left volume u).setIntegral_preimage_emb
      (Homeomorph.addLeft u).measurableEmbedding F (Iic u)
    rwa [show (fun τ : ℝ ↦ u + τ) ⁻¹' Iic u = Iic (0 : ℝ) by ext τ; simp] at hmp
  let a : ℝ := t - 1; have ha : a < t := by dsimp [a]; linarith
  have hsplit_fn : ∀ {u : ℝ}, a ≤ u → (∫ v in Iic a, F v) + ∫ v in a..u, F v = ∫ v in Iic u, F v :=
    fun {u} hau ↦ by
      rw [intervalIntegral.integral_of_le hau,
        ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          ((hF_int u).mono_set (Iic_subset_Iic.mpr hau))
          ((hF_int u).mono_set Ioc_subset_Iic_self), Set.Iic_union_Ioc_eq_Iic hau]
  have hev : (fun u ↦ p₀.1.1 (φf u)) =ᶠ[𝓝 t]
      fun u ↦ Real.exp (-c * u) * ((∫ v in Iic a, F v) + ∫ v in a..u, F v) := by
    filter_upwards [Ioi_mem_nhds ha] with u hu; rw [hshift u, hsplit_fn hu.le]
  have hd_int : HasDerivAt (fun u ↦ (∫ v in Iic a, F v) + ∫ v in a..u, F v) (F t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hfc₀ont.intervalIntegrable a t)
      (hfc₀ont.stronglyMeasurableAtFilter _ _) hfc₀ont.continuousAt).const_add _
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (-c * u)) (-c * Real.exp (-c * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-c)).exp
  refine ((hd_exp.mul hd_int).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hsplit_fn ha.le]
  calc (-c * Real.exp (-c * t)) * (∫ v in Iic t, F v) + Real.exp (-c * t) * F t
      = -c * (Real.exp (-c * t) * ∫ v in Iic t, F v) +
          Real.exp (-c * t) * (Real.exp (c * t) * g t) := by dsimp only [F]; ring
    _ = -c * p₀.1.1 (φf t) + g t := by
        rw [← hshift t, ← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring,
          Real.exp_zero, one_mul]

private lemma pflow_abs_le_half_delta {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (p₀ : perronC1Set δ) {x₀ : ℝ} (hx₀ : |x₀| ≤ δ / 2) {t : ℝ} (ht : 0 ≤ t) :
    |pflow hc hδ p₀ x₀ t| ≤ δ / 2 := by
  let φtilde := pflow hc hδ p₀ x₀
  have hsq : φtilde t ^ 2 ≤ (δ / 2) ^ 2 := by
    refine le_of_barrier_hasDerivAt (f := fun u ↦ φtilde u ^ 2) ht
      ((ODE.continuous_globalSolution_apply _ _ x₀).pow 2).continuousOn
      (by rw [show φtilde 0 = x₀ from ODE.globalSolution_zero _ _ x₀, ← sq_abs x₀]; gcongr)
      fun u _ hu_eq ↦ ?_
    have habs : |φtilde u| = δ / 2 :=
      (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
    have hd1 := ODE.hasDerivAt_globalSolution (redField c δ p₀.1.1)
      (lipschitzWith_redField hc hδ (perron_lip p₀)) x₀ u
    rw [redField_apply, fcδ_apply, cutoff_eq_self hδ habs.le,
      cutoff_eq_self hδ ((perron_abs_le p₀ _).trans (by linarith)), fc₀_apply] at hd1
    refine ⟨-2 * c⁻¹ * φtilde u * (φtilde u + p₀.1.1 (φtilde u)) ^ 3, ?_,
      (hd1.pow 2).congr_deriv (by ring)⟩
    have hpos_prod : 0 < φtilde u * (φtilde u + p₀.1.1 (φtilde u)) ^ 3 :=
      (by rw [show φtilde u ^ 4 = (|φtilde u| ^ 2) ^ 2 by rw [sq_abs]; ring, habs]
          positivity : 0 < φtilde u ^ 4 / 8).trans_le
        (mul_cube_ge_of_abs_le_half (perron_abs_le p₀ (φtilde u)))
    nlinarith [inv_pos.mpr hc]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

/-- Local `C¹` center manifold at the origin `E₀ = (0, 0)` for `diagDesingField c s` and
`desingField c s` with cubic tangency `h(x) = c⁻² x³ + O(x⁴)`, constructed via the Perron
integral contraction fixed point. -/
theorem exists_localCenterManifold {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    ∃ (δ C : ℝ) (h : ℝ → ℝ),
      0 < δ ∧ 0 < C ∧ ContDiff ℝ 1 h ∧ h 0 = 0 ∧ deriv h 0 = 0 ∧
      (∀ x : ℝ, |x| ≤ δ → |h x - c⁻¹ ^ 2 * x ^ 3| ≤ C * |x| ^ 4) ∧
      (∀ x₀ : ℝ, |x₀| ≤ δ / 2 →
        ∃ φtilde : ℝ → ℝ,
          φtilde 0 = x₀ ∧
          (∀ t ≥ 0, |φtilde t| ≤ δ / 2 ∧ |h (φtilde t)| ≤ δ / 2) ∧
          Tendsto (fun t ↦ (φtilde t, h (φtilde t))) atTop (𝓝 (0, 0)) ∧
          (∀ t ≥ 0,
            HasDerivAt (fun u ↦ (φtilde u, h (φtilde u)))
              (diagDesingField c s (φtilde t, h (φtilde t))) t ∧
            |deriv φtilde t + c⁻¹ * φtilde t ^ 3| ≤ C * |φtilde t| ^ 4) ∧
          (let φ : ℝ → ℝ := fun u ↦ (diagInv c (φtilde u, h (φtilde u))).1
           let ψ : ℝ → ℝ := fun u ↦ (diagInv c (φtilde u, h (φtilde u))).2
           ∀ t ≥ 0,
             HasDerivAt (fun u ↦ (φ u, ψ u)) (desingField c s (φ t, ψ t)) t ∧
             |ψ t + c⁻¹ * (φ t + c⁻¹ * ψ t) ^ 3| ≤ c * C * |φ t + c⁻¹ * ψ t| ^ 4 ∧
             |deriv φ t + c⁻¹ * φ t ^ 3| ≤ C * |φ t| ^ 4)) := by
  obtain ⟨δ, hδ, p₀, hs1, hfix⟩ := exists_perron_fixedPoint hc s
  let h : ℝ → ℝ := p₀.1.1; have hK : 0 ≤ gcK c s := by rw [gcK_def]; positivity
  let M₀ : ℝ := 8 * gcK c s / (5 * c); have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hcube := perron_fixedPoint_cube_bound hc hδ p₀ hs1 hfix
  obtain ⟨hC₀_pos, hquart⟩ := perron_fixedPoint_quartic_err hc hδ p₀ hs1 hfix
  let C₀ := 4 * max (gcK c s * M₀ * δ + 24 * c⁻¹ ^ 2 * (8 / c) * δ)
    ((gcK c s + c⁻¹) * δ ^ 3 * (2 / δ) ^ 4) / c
  let C₁ : ℝ := (19 / 4) * c⁻¹ * M₀ * δ
  let C₂ : ℝ := 16 * (c * C₀ + ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * δ)
  let C : ℝ := max C₀ (max C₁ C₂)
  have hcd : ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (perron_hasDerivAt p₀ x).differentiableAt,
      (funext fun x ↦ (perron_hasDerivAt p₀ x).deriv) ▸ p₀.1.2.continuous⟩
  have hd0 : deriv h 0 = 0 := by
    refine (hasDerivAt_iff_isLittleO_nhds_zero.mpr
      (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)).deriv
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min one_pos (div_pos hε (by positivity : 0 < M₀ + 1)))] with k hk
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hk
    have hk1 : |k| ≤ 1 := hk.le.trans (min_le_left _ _)
    have hke : (M₀ + 1) * |k| ≤ ε :=
      (mul_le_mul_of_nonneg_left (hk.le.trans (min_le_right _ _)) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    rw [zero_add, show h 0 = 0 from perron_zero p₀, smul_zero, sub_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |h k| ≤ M₀ * |k| ^ 3 := hcube k
      _ ≤ (M₀ + 1) * |k| * 1 * |k| := by
          rw [show M₀ * |k| ^ 3 = M₀ * |k| * |k| * |k| by ring]; gcongr; linarith
      _ ≤ ε * |k| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hke (abs_nonneg k)
  refine ⟨δ, C, h, hδ, lt_max_of_lt_left hC₀_pos, hcd, perron_zero p₀, hd0, fun x hx ↦
    (hquart x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  intro x₀ hx₀; let φtilde : ℝ → ℝ := pflow hc hδ p₀ x₀
  have hbox : ∀ t ≥ 0, |φtilde t| ≤ δ / 2 ∧ |h (φtilde t)| ≤ δ / 2 := fun t ht ↦
    have hb := pflow_abs_le_half_delta hc hδ p₀ hx₀ ht
    ⟨hb, (perron_abs_le p₀ _).trans (by linarith)⟩
  have hderiv_fst : ∀ t ≥ 0, HasDerivAt φtilde (-c⁻¹ * (φtilde t + h (φtilde t)) ^ 3) t :=
    fun t ht ↦ by
      have hb := hbox t ht
      have h1 := ODE.hasDerivAt_globalSolution (redField c δ p₀.1.1)
        (lipschitzWith_redField hc hδ (perron_lip p₀)) x₀ t
      rwa [redField_apply, fcδ_apply, cutoff_eq_self hδ hb.1, cutoff_eq_self hδ hb.2, fc₀_apply]
        at h1
  have hderiv_snd : ∀ t ≥ 0, HasDerivAt (fun u ↦ h (φtilde u))
      (-c * h (φtilde t) + gc₀ c s (φtilde t, h (φtilde t))) t := fun t ht ↦ by
    have hb := hbox t ht; have h2 := hasDerivAt_perron_comp_pflow hc hδ p₀ hfix x₀ t
    rwa [gcδ_apply, cutoff_eq_self hδ hb.1, cutoff_eq_self hδ hb.2] at h2
  have hderiv_pair : ∀ t ≥ 0, HasDerivAt (fun u ↦ (φtilde u, h (φtilde u)))
      (diagDesingField c s (φtilde t, h (φtilde t))) t := fun t ht ↦ by
    have hpair := (hderiv_fst t ht).prodMk (hderiv_snd t ht); rwa [diagDesingField_eq, fc₀_apply]
  have hderiv_sq : ∀ t ≥ 0, HasDerivAt (fun u ↦ φtilde u ^ 2)
      (-2 * c⁻¹ * φtilde t * (φtilde t + h (φtilde t)) ^ 3) t := fun t ht ↦
    ((hderiv_fst t ht).pow 2).congr_deriv (by ring)
  have hanti : AntitoneOn (fun u ↦ φtilde u ^ 2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((ODE.continuous_globalSolution_apply _ _ x₀).pow 2).continuousOn
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hderiv_sq t ht.le).hasDerivWithinAt)
      fun t _ ↦ by
        have := mul_cube_ge_of_abs_le_half (perron_abs_le p₀ (φtilde t))
        nlinarith [inv_pos.mpr hc, show 0 ≤ φtilde t ^ 4 / 8 by positivity]
  have hsq_lim : Tendsto (fun t ↦ φtilde t ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have h_exists : ∃ t₀ ≥ 0, φtilde t₀ ^ 2 < ε := by
      by_contra! hge
      let T : ℝ := 4 * c * x₀ ^ 2 / ε ^ 2 + 1; have hT : 0 < T := by positivity
      have hcont_rhs : Continuous fun u ↦ -2 * c⁻¹ * φtilde u * (φtilde u + h (φtilde u)) ^ 3 :=
        ((ODE.continuous_globalSolution_apply _ _ x₀).const_mul (-2 * c⁻¹)).mul
          (((ODE.continuous_globalSolution_apply _ _ x₀).add
            (p₀.1.1.continuous.comp (ODE.continuous_globalSolution_apply _ _ x₀))).pow 3)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
        (fun u hu ↦ hderiv_sq u (by rw [uIcc_of_le hT.le] at hu; exact hu.1))
        (hcont_rhs.intervalIntegrable 0 T)
      have hint_le : φtilde T ^ 2 - φtilde 0 ^ 2 ≤
          ∫ _ in (0 : ℝ)..T, (-(1 / (4 * c)) * ε ^ 2) := by
        rw [← hFTC]; refine intervalIntegral.integral_mono_on hT.le
          (hcont_rhs.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T) fun u hu ↦ ?_
        have h1 := mul_cube_ge_of_abs_le_half (perron_abs_le p₀ (φtilde u))
        have h2 : ε ^ 2 ≤ φtilde u ^ 4 := by
          have := hge u hu.1
          nlinarith [sq_nonneg (φtilde u), show φtilde u ^ 4 = (φtilde u ^ 2) ^ 2 by ring]
        nlinarith [inv_pos.mpr hc,
          show 2 * c⁻¹ * (ε ^ 2 / 8) = (1 / (4 * c)) * ε ^ 2 by field_simp; ring]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        show φtilde 0 = x₀ from ODE.globalSolution_zero _ _ x₀] at hint_le
      have heq : x₀ ^ 2 + T * (-(1 / (4 * c)) * ε ^ 2) = -(ε ^ 2 / (4 * c)) := by
        dsimp [T]; field_simp [hc.ne', hε.ne']; ring
      nlinarith [sq_nonneg (φtilde T), show (0 : ℝ) < ε ^ 2 / (4 * c) by positivity]
    obtain ⟨t₀, ht₀, hlt⟩ := h_exists
    exact ⟨t₀, fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (hanti ht₀ (ht₀.trans ht) ht).trans_lt hlt⟩
  have hφ_lim : Tendsto φtilde atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsq_lim ⊢; intro ε hε
    obtain ⟨T, hT⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε); refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hlt
    rw [Real.dist_eq, sub_zero]; exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hlt
  have hh_lim : Tendsto (fun t ↦ h (φtilde t)) atTop (𝓝 0) :=
    (perron_zero p₀) ▸ p₀.1.1.continuous.continuousAt.tendsto.comp hφ_lim
  refine ⟨φtilde, ODE.globalSolution_zero _ _ x₀, hbox,
    hφ_lim.prodMk_nhds hh_lim, fun t ht ↦ ?_, ?_⟩
  · refine ⟨hderiv_pair t ht, ?_⟩
    let u := φtilde t; let v := h u
    have hu_bd : |u| ≤ δ := (hbox t ht).1.trans (by linarith)
    have h5 : |u| ^ 5 ≤ δ * |u| ^ 4 :=
      (pow_succ' |u| 4).symm ▸ mul_le_mul_of_nonneg_right hu_bd (by positivity)
    rw [show deriv φtilde t + c⁻¹ * u ^ 3 = -c⁻¹ * (3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3) by
      rw [(hderiv_fst t ht).deriv]; ring, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc)]
    calc c⁻¹ * |3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3|
        ≤ c⁻¹ * ((19 / 4) * M₀ * (δ * |u| ^ 4)) :=
          mul_le_mul_of_nonneg_left ((abs_cubic_tail_le (perron_abs_le p₀ u) (hcube u)).trans
            (mul_le_mul_of_nonneg_left h5 (by positivity))) (by positivity)
      _ = C₁ * |u| ^ 4 := by dsimp [C₁]; ring
      _ ≤ C * |u| ^ 4 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
  · intro φ ψ t ht
    have hconj := congrArg (diagInv c)
      (diagTransform_desingField_diagInv hc.ne' s (φtilde t, h (φtilde t)))
    rw [diagInv_diagTransform hc.ne'] at hconj
    have hd_φ : HasDerivAt φ (-c⁻¹ * (φtilde t + h (φtilde t)) ^ 3 +
        (-c * h (φtilde t) + gc₀ c s (φtilde t, h (φtilde t)))) t := by
      rw [show φ = fun u ↦ φtilde u + h (φtilde u) from funext fun u ↦ diagInv_fst c _]
      exact (hderiv_fst t ht).add (hderiv_snd t ht)
    have hd_ψ : HasDerivAt ψ (-c * (-c * h (φtilde t) + gc₀ c s (φtilde t, h (φtilde t)))) t := by
      rw [show ψ = fun u ↦ -c * h (φtilde u) from funext fun u ↦ diagInv_snd c _]
      exact (hderiv_snd t ht).const_mul (-c)
    have hd_inv : HasDerivAt (fun u ↦ (φ u, ψ u)) (desingField c s (φ t, ψ t)) t := by
      have heq : desingField c s (φ t, ψ t) =
          (-c⁻¹ * (φtilde t + h (φtilde t)) ^ 3 +
            (-c * h (φtilde t) + gc₀ c s (φtilde t, h (φtilde t))),
           -c * (-c * h (φtilde t) + gc₀ c s (φtilde t, h (φtilde t)))) := by
        rw [show (φ t, ψ t) = diagInv c (φtilde t, h (φtilde t)) from rfl, hconj]
        ext <;> simp only [diagInv_fst, diagInv_snd, diagDesingField_eq, fc₀_apply]
      rw [heq]; exact hd_φ.prodMk hd_ψ
    refine ⟨hd_inv, ?_, ?_⟩
    · let u := φtilde t; have hu_bd : |u| ≤ δ := (hbox t ht).1.trans (by linarith)
      have htr : φ t + c⁻¹ * ψ t = u := by
        dsimp only [φ, ψ]; rw [diagInv_fst, diagInv_snd]; field_simp [hc.ne']; ring
      have hψ_eq : ψ t + c⁻¹ * (φ t + c⁻¹ * ψ t) ^ 3 = -c * (h u - c⁻¹ ^ 2 * u ^ 3) := by
        rw [htr]; dsimp only [ψ]; rw [diagInv_snd]; field_simp [hc.ne']; ring
      rw [hψ_eq, htr, abs_mul, abs_neg, abs_of_pos hc]
      calc c * |h u - c⁻¹ ^ 2 * u ^ 3|
          ≤ c * C₀ * |u| ^ 4 :=
            (mul_le_mul_of_nonneg_left (hquart u hu_bd) hc.le).trans_eq (by dsimp [C₀, M₀]; ring)
        _ ≤ c * C * |u| ^ 4 := by gcongr; exact le_max_left C₀ (max C₁ C₂)
    · let u := φtilde t; let v := h u; have hu_bd : |u| ≤ δ := (hbox t ht).1.trans (by linarith)
      have hφ_eq : φ t = u + v := diagInv_fst c _
      have hdecomp : deriv φ t + c⁻¹ * φ t ^ 3 = -c * (v - c⁻¹ ^ 2 * u ^ 3) -
          c * s * (u + v) ^ 2 * v + c⁻¹ * (3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3) := by
        rw [hd_φ.deriv, gc₀_apply, hφ_eq]; field_simp [hc.ne']; ring
      have hterm1 : |-c * (v - c⁻¹ ^ 2 * u ^ 3)| ≤ c * C₀ * |u| ^ 4 := by
        rw [abs_mul, abs_neg, abs_of_pos hc]
        exact (mul_le_mul_of_nonneg_left (hquart u hu_bd) hc.le).trans_eq (by dsimp [C₀, M₀]; ring)
      have hterm2 : |c * s * (u + v) ^ 2 * v| ≤ (9 / 4) * c * s * M₀ * |u| ^ 5 := by
        have huv_le : |u + v| ≤ (3 / 2) * |u| :=
          (abs_add_le _ _).trans (by linarith [perron_abs_le p₀ u])
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hs, abs_pow]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huv_le 2)
          (by positivity)) (hcube u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm3 : |c⁻¹ * (3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3)| ≤
          (19 / 4) * c⁻¹ * M₀ * |u| ^ 5 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
        exact (mul_le_mul_of_nonneg_left (abs_cubic_tail_le (perron_abs_le p₀ u) (hcube u))
          (by positivity)).trans_eq (by ring)
      have htri_all : |deriv φ t + c⁻¹ * φ t ^ 3| ≤
          |-c * (v - c⁻¹ ^ 2 * u ^ 3)| + |c * s * (u + v) ^ 2 * v| +
            |c⁻¹ * (3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3)| :=
        hdecomp ▸ (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have h5 : |u| ^ 5 ≤ δ * |u| ^ 4 :=
        (pow_succ' |u| 4).symm ▸ mul_le_mul_of_nonneg_right hu_bd (by positivity)
      have h4_φ : |u| ^ 4 ≤ 16 * |φ t| ^ 4 :=
        (pow_le_pow_left₀ (abs_nonneg _) (by
          have : |u| ≤ |u + v| + |v| := by simpa using abs_add_le (u + v) (-v)
          rw [hφ_eq]; linarith [perron_abs_le p₀ u] : |u| ≤ 2 * |φ t|) 4).trans_eq (by ring)
      calc |deriv φ t + c⁻¹ * φ t ^ 3|
          ≤ (c * C₀ + ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * δ) * |u| ^ 4 := by
            have : ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * |u| ^ 5 ≤
                ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * (δ * |u| ^ 4) := by gcongr
            linarith [show (c * C₀ + ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * δ) * |u| ^ 4 =
              c * C₀ * |u| ^ 4 + ((9 / 4) * c * s + (19 / 4) * c⁻¹) * M₀ * (δ * |u| ^ 4) by ring]
        _ ≤ C * |φ t| ^ 4 :=
            ((mul_le_mul_of_nonneg_left h4_φ (by positivity)).trans_eq (by dsimp [C₂]; ring)).trans
              (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
                (by positivity))

end LocalCenterManifold

/-! ### 3. Slow-Wedge Decay and Center-Equation Asymptotics -/

section CenterEquationAsymptotics

private lemma upper_barrier_eventually {T b m : ℝ} (hm : 0 < m) {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ T, HasDerivAt f (f' t) t) (hneg : ∀ t ≥ T, b ≤ f t → f' t ≤ -m) :
    ∀ᶠ t in atTop, f t ≤ b := by
  have h_ex : ∃ t₁ ≥ T, f t₁ < b := by
    by_contra! hge
    let T₁ : ℝ := T + (max (f T - b) 0 + 1) / m
    have hT₁ : T < T₁ := by
      dsimp [T₁]; linarith [show 0 < (max (f T - b) 0 + 1) / m by positivity]
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f f' hT₁
      (fun u hu ↦ (hf u hu.1).continuousAt.continuousWithinAt) (fun u hu ↦ hf u hu.1.le)
    have hle : f' ξ ≤ -m := hneg ξ hξ.1.le (hge ξ hξ.1.le)
    have heq : f T₁ - f T = f' ξ * (T₁ - T) :=
      hsl.symm ▸ (div_mul_cancel₀ _ (sub_ne_zero.mpr hT₁.ne')).symm
    have hprod : m * (T₁ - T) = max (f T - b) 0 + 1 := by dsimp [T₁]; field_simp [hm.ne']; ring
    have hbd : b ≤ f T₁ := hge T₁ hT₁.le; nlinarith [le_max_left (f T - b) 0, hT₁]
  obtain ⟨t₁, ht₁, hlt₁⟩ := h_ex
  exact eventually_atTop.mpr ⟨t₁, fun t ht ↦ le_of_barrier_hasDerivAt ht
    (fun u hu ↦ (hf u (ht₁.trans hu.1)).continuousAt.continuousWithinAt) hlt₁.le
    fun u hu hfu ↦ ⟨f' u, (hneg u (ht₁.trans hu.1) hfu.ge).trans_lt (by linarith),
      hf u (ht₁.trans hu.1)⟩⟩

private lemma lower_barrier_eventually {T b m : ℝ} (hm : 0 < m) {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ T, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ T, f t ≤ b → m ≤ f' t) :
    ∀ᶠ t in atTop, b ≤ f t :=
  (upper_barrier_eventually (T := T) (b := -b) hm (fun t ht ↦ (hf t ht).neg) fun t ht hle ↦ by
    simp only [Pi.neg_apply] at hle ⊢; linarith [hpos t ht (by linarith)]).mono fun t ht ↦ by
    simp only [Pi.neg_apply] at ht; linarith

private lemma tendsto_of_barriers {f f' : ℝ → ℝ} (l : ℝ)
    (hbar : ∀ ε > 0, ∃ (T b m : ℝ), 0 < b ∧ b < ε ∧ 0 < m ∧
      (∀ t ≥ T, HasDerivAt f (f' t) t) ∧
      (∀ t ≥ T, l + b ≤ f t → f' t ≤ -m) ∧ (∀ t ≥ T, f t ≤ l - b → m ≤ f' t)) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, b, m, _, hbε, hm, hf, hub, hlb⟩ := hbar ε hε
  exact eventually_atTop.mp (((upper_barrier_eventually hm hf hub).and
    (lower_barrier_eventually hm hf hlb)).mono fun t ⟨hu, hl⟩ ↦ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

/-- Along any positive forward-convergent trajectory of `desingField c s` lying eventually in the
slow wedge `-(c / 2) * φ t ≤ ψ t`, the slope ratio satisfies `ψ / φ → 0`, the cubic ratio
satisfies `ψ / φ³ → -c⁻¹`, `φ²` solves `TauCeti.IsCenterEquationSolution (2 / c)`, and hence
`t * φ(t)² → c / 2`. -/
theorem tendsto_mul_sq_of_positive_slowWedge {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t ≥ 0, HasDerivAt φ (desingField c s (φ t, ψ t)).1 t)
    (hψ : ∀ t ≥ 0, HasDerivAt ψ (desingField c s (φ t, ψ t)).2 t)
    (hφ_pos : ∀ t ≥ 0, 0 < φ t)
    (hlim : Tendsto (fun t ↦ (φ t, ψ t)) atTop (𝓝 (0, 0)))
    (hwedge : ∀ᶠ t in atTop, -(c / 2) * φ t ≤ ψ t) :
    Tendsto (fun t ↦ ψ t / φ t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ψ t / φ t ^ 3) atTop (𝓝 (-c⁻¹)) ∧
    TauCeti.IsCenterEquationSolution (2 / c) (fun t ↦ φ t ^ 2)
      (fun t ↦ 2 * φ t * (desingField c s (φ t, ψ t)).1) ∧
    Tendsto (fun t ↦ t * φ t ^ 2) atTop (𝓝 (c / 2)) := by
  have hφ_lim : Tendsto φ atTop (𝓝 0) := (continuous_fst.tendsto (0, 0)).comp hlim
  have h1s_lim : Tendsto (fun t ↦ 1 + s * φ t ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((hφ_lim.pow 2).const_mul s)
  let lam : ℝ → ℝ := fun t ↦ ψ t / φ t
  let lam' : ℝ → ℝ := fun t ↦ -(1 + s * φ t ^ 2) * lam t * (lam t + c) - φ t ^ 2
  have hlam_deriv : ∀ t ≥ 0, HasDerivAt lam (lam' t) t := fun t ht ↦
    ((hψ t ht).div (hφ t ht) (hφ_pos t ht).ne').congr_deriv (by
      dsimp only [lam, lam']; rw [desingField_fst, desingField_snd]
      field_simp [(hφ_pos t ht).ne']; ring)
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    refine tendsto_of_barriers (f' := lam') 0 fun ε hε ↦ ?_
    let ε₀ : ℝ := min (ε / 2) (c / 4); have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
    have hε₀_c : ε₀ ≤ c / 4 := min_le_right _ _
    have hφ2_ev : ∀ᶠ t in atTop, φ t ^ 2 ≤ c * ε₀ / 4 :=
      ((by simpa using hφ_lim.pow 2 : Tendsto (fun t ↦ φ t ^ 2) atTop (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : 0 < c * ε₀ / 4))).mono fun _ ht ↦ ht.le
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (hwedge.and hφ2_ev))
    refine ⟨T, ε₀, c * ε₀ / 4, hε₀, (min_le_left _ _).trans_lt (half_lt_self hε), by positivity,
      fun t ht ↦ hlam_deriv t (hT t ht).1, fun t ht hge ↦ ?_, fun t ht hle ↦ ?_⟩
    · have h1s : 1 ≤ 1 + s * φ t ^ 2 := by nlinarith [sq_nonneg (φ t)]
      have hfac : c * ε₀ ≤ lam t * (lam t + c) := by nlinarith
      have hprod : c * ε₀ ≤ (1 + s * φ t ^ 2) * lam t * (lam t + c) :=
        (hfac.trans (le_mul_of_one_le_left ((mul_pos hc hε₀).le.trans hfac) h1s)).trans_eq
          (mul_assoc _ _ _).symm
      dsimp [lam']; linarith [sq_nonneg (φ t), mul_pos hc hε₀]
    · obtain ⟨ht0, hwed_t, hφ2_t⟩ := hT t ht
      have hlam_lb : -(c / 2) ≤ lam t :=
        (le_div_iff₀ (hφ_pos t ht0)).mpr hwed_t
      have h1s : 1 ≤ 1 + s * φ t ^ 2 := by nlinarith [sq_nonneg (φ t)]
      have hpos_prod : c * ε₀ / 2 ≤ -(lam t * (lam t + c)) := by nlinarith
      have hnonneg : 0 ≤ -(lam t * (lam t + c)) := (by positivity : 0 ≤ c * ε₀ / 2).trans hpos_prod
      have hmul : c * ε₀ / 2 ≤ -((1 + s * φ t ^ 2) * lam t * (lam t + c)) :=
        hpos_prod.trans (by nlinarith [mul_le_mul_of_nonneg_right h1s hnonneg])
      dsimp [lam']; linarith
  let w : ℝ → ℝ := fun t ↦ ψ t / φ t ^ 3
  let a : ℝ → ℝ := fun t ↦ (1 + s * φ t ^ 2) * (c + 3 * lam t)
  have hw_deriv : ∀ t ≥ 0, HasDerivAt w (-a t * w t - 1) t := fun t ht ↦
    ((hψ t ht).div ((hφ t ht).pow 3) (pow_ne_zero 3 (hφ_pos t ht).ne')).congr_deriv (by
      dsimp only [w, a, lam]
      simp only [Pi.pow_apply, desingField_fst, desingField_snd, Nat.reduceSub]
      field_simp [(hφ_pos t ht).ne']; ring)
  have ha_lim : Tendsto a atTop (𝓝 c) := by
    simpa using h1s_lim.mul (by simpa using tendsto_const_nhds.add (hlam_lim.const_mul 3))
  have hw_lim : Tendsto w atTop (𝓝 (-c⁻¹)) := by
    refine tendsto_of_barriers (f' := fun t ↦ -a t * w t - 1) (-c⁻¹) fun ε hε ↦ ?_
    have ha_lb : ∀ᶠ t in atTop, c / 2 ≤ a t :=
      (ha_lim.eventually (lt_mem_nhds (by linarith : c / 2 < c))).mono fun _ ht ↦ ht.le
    have herr_bd : ∀ᶠ t in atTop, |a t * (-c⁻¹) + 1| ≤ c * ε / 8 :=
      (((by simpa [mul_neg, mul_inv_cancel₀ hc.ne'] using (ha_lim.mul_const (-c⁻¹)).add_const 1 :
        Tendsto (fun t ↦ a t * (-c⁻¹) + 1) atTop (𝓝 0))).eventually
        (Metric.closedBall_mem_nhds 0 (by positivity : 0 < c * ε / 8))).mono
        fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (ha_lb.and herr_bd))
    refine ⟨T, ε / 2, c * ε / 8, half_pos hε, half_lt_self hε, by positivity,
      fun t ht ↦ hw_deriv t (hT t ht).1, fun t ht hge ↦ ?_, fun t ht hle ↦ ?_⟩
    · obtain ⟨_, ha_t, herr_t⟩ := hT t ht
      linarith [(abs_le.mp herr_t).1, show (c / 2) * (ε / 2) ≤ a t * (w t - (-c⁻¹)) by nlinarith,
        show -a t * w t - 1 = -a t * (w t - (-c⁻¹)) - (a t * (-c⁻¹) + 1) by ring]
    · obtain ⟨_, ha_t, herr_t⟩ := hT t ht
      linarith [(abs_le.mp herr_t).2, show (c / 2) * (ε / 2) ≤ a t * (-c⁻¹ - w t) by nlinarith,
        show -a t * w t - 1 = a t * (-c⁻¹ - w t) - (a t * (-c⁻¹) + 1) by ring]
  have hce : TauCeti.IsCenterEquationSolution (2 / c) (fun t ↦ φ t ^ 2)
      (fun t ↦ 2 * φ t * (desingField c s (φ t, ψ t)).1) := by
    refine ⟨(eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ((hφ t ht).pow 2).congr_deriv (by ring),
      (Asymptotics.isLittleO_iff_tendsto' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht h0 ↦
        absurd h0 (pow_ne_zero 2 (pow_ne_zero 2 (hφ_pos t ht).ne')))).mpr ?_,
      by simpa using hφ_lim.pow 2⟩
    refine ((((hw_lim.const_mul 2).mul h1s_lim).add_const (2 / c)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)).trans_eq
      (by congr 1; field_simp [hc.ne']; ring)
    dsimp only [w]; rw [desingField_fst]; field_simp [(hφ_pos t ht).ne']
  have hne : ¬ (fun t ↦ φ t ^ 2) =ᶠ[atTop] 0 := fun hzero ↦ by
    obtain ⟨t, ht0, ht_eq⟩ := ((eventually_ge_atTop (0 : ℝ)).and hzero).exists
    exact (pow_pos (hφ_pos t ht0) 2).ne' ht_eq
  exact ⟨hlam_lim, hw_lim, hce, by
    have ht := hce.tendsto_mul (by positivity : 0 < 2 / c) hne; rwa [inv_div] at ht⟩

/-- For `0 < s` and `criticalSpeed s ≤ c`, the asymptotic slope `M_+ = asympSlopePlus c s`
satisfies `-(c / 2) ≤ M_+`. -/
theorem neg_half_le_asympSlopePlus {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    -(c / 2) ≤ asympSlopePlus c s := by
  rw [asympSlopePlus_def, le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ Real.sqrt (c ^ 2 * s ^ 2 - 4 * s) := by
    simpa only [Real.sqrt_zero] using Real.sqrt_le_sqrt (discriminant_nonneg_of_le hs hc)
  nlinarith [show -(c / 2) * (2 * s) = -c * s by ring]

/-- Slow-wedge center-equation asymptotics specialized to trajectories in the `M_+` wedge
`0 < φ t ∧ asympSlopePlus c s * φ t < ψ t ∧ ψ t < 0` for `criticalSpeed s ≤ c`. -/
theorem tendsto_mul_sq_of_asympSlopePlus_wedge {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t ≥ 0, HasDerivAt φ (desingField c s (φ t, ψ t)).1 t)
    (hψ : ∀ t ≥ 0, HasDerivAt ψ (desingField c s (φ t, ψ t)).2 t)
    (hwedge : ∀ t ≥ 0, 0 < φ t ∧ asympSlopePlus c s * φ t < ψ t ∧ ψ t < 0)
    (hlim : Tendsto (fun t ↦ (φ t, ψ t)) atTop (𝓝 (0, 0))) :
    Tendsto (fun t ↦ ψ t / φ t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ψ t / φ t ^ 3) atTop (𝓝 (-c⁻¹)) ∧
    TauCeti.IsCenterEquationSolution (2 / c) (fun t ↦ φ t ^ 2)
      (fun t ↦ 2 * φ t * (desingField c s (φ t, ψ t)).1) ∧
    Tendsto (fun t ↦ t * φ t ^ 2) atTop (𝓝 (c / 2)) :=
  tendsto_mul_sq_of_positive_slowWedge ((criticalSpeed_pos hs).trans_le hc) hs.le hφ hψ
    (fun t ht ↦ (hwedge t ht).1) hlim
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      have h1 := mul_le_mul_of_nonneg_right (neg_half_le_asympSlopePlus hs hc)
        (hwedge t ht).1.le
      linarith [(hwedge t ht).2.1])

end CenterEquationAsymptotics

end Papers.arxiv_2605_07198
