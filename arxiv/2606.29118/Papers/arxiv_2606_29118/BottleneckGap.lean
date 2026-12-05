module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2606_29118.Combinators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Tactic

/-!
# Bottleneck-Gap Profile Across the Compensability Spectrum

Smoothness, even/odd hyperbolic decomposition, exact maximization condition for the even
component at the geometric mean ($\alpha = 0$), first and second derivatives at $\alpha = 0$,
and local-maximum / Taylor displacement bounds for the bottleneck-gap profile $g(\alpha)$ across
the power-mean compensability spectrum.

## Main declarations

- `Papers.arxiv_2606_29118.bottleneckGap`, `Papers.arxiv_2606_29118.gapEven`,
  `Papers.arxiv_2606_29118.gapOdd`, `Papers.arxiv_2606_29118.channelLogRatio`,
  `Papers.arxiv_2606_29118.varphi`, `Papers.arxiv_2606_29118.imbalanceTilt`:
  bottleneck-gap profile, even/odd parts, log-ratio $\Delta$, log-deviation $\varphi_\alpha$, and
  imbalance tilt $Y_\alpha$.
- `Papers.arxiv_2606_29118.varphi_neg`, `Papers.arxiv_2606_29118.varphi_eq_log_cosh`,
  `Papers.arxiv_2606_29118.varphi_eq_intervalIntegral`,
  `Papers.arxiv_2606_29118.contDiff_powerMean_param`,
  `Papers.arxiv_2606_29118.contDiff_bottleneckGap`: oddness, nonsingular integral formula, and
  $C^\infty$ smoothness of $M_\alpha$ and $g(\alpha)$.
- `Papers.arxiv_2606_29118.gapEven_add_gapOdd`, `Papers.arxiv_2606_29118.even_gapEven`,
  `Papers.arxiv_2606_29118.odd_gapOdd`, `Papers.arxiv_2606_29118.gapEven_eq`,
  `Papers.arxiv_2606_29118.gapOdd_eq`: Proposition (Bottleneck-gap profile), part (a).
- `Papers.arxiv_2606_29118.gapEven_zero`, `Papers.arxiv_2606_29118.imbalanceTilt_nonneg`,
  `Papers.arxiv_2606_29118.gapEven_zero_sub`,
  `Papers.arxiv_2606_29118.gapEven_isMax_zero_iff`: Proposition (Bottleneck-gap profile),
  part (b).
- `Papers.arxiv_2606_29118.deriv_bottleneckGap_zero`,
  `Papers.arxiv_2606_29118.deriv2_bottleneckGap_zero`,
  `Papers.arxiv_2606_29118.exists_delta_m_deriv2_le`,
  `Papers.arxiv_2606_29118.bottleneckGap_unique_crit_bound`,
  `Papers.arxiv_2606_29118.bottleneckGap_localMax_spec`: Proposition (Bottleneck-gap profile),
  part (c).
- `Papers.arxiv_2606_29118.witnessCoherentMeasure`,
  `Papers.arxiv_2606_29118.witnessIncoherentMeasure`,
  `Papers.arxiv_2606_29118.bottleneckGap_witness_nonvacuity`: concrete non-degenerate probability
  measures on $[1/10, 1]^2$ witnessing maximization of the even gap at $\alpha = 0$.

## Source correspondence

In `coherence_metric_paper_arxiv.tex` (`arXiv:2606.29118v1`):
- Section 4.4: bottleneck-gap profile and parts (a), (b), (c).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2606_29118

/-! ### Section 1: Bottleneck-Gap Profile and Auxiliary Quantities -/

/-- Bottleneck-gap profile $g(\alpha) = \mathbb{E}_{D_{\mathrm{H}}}[M_\alpha(A, T)] -
\mathbb{E}_{D_{\mathrm{R}}}[M_\alpha(A, T)]$ comparing coherent and incoherent bottleneck-edge
laws across the power-mean compensability spectrum. -/
def bottleneckGap (D_H D_R : Measure (ℝ × ℝ)) (α : ℝ) : ℝ :=
  (∫ x, powerMean α x.1 x.2 ∂D_H) - (∫ x, powerMean α x.1 x.2 ∂D_R)

theorem bottleneckGap_def (D_H D_R : Measure (ℝ × ℝ)) (α : ℝ) :
    bottleneckGap D_H D_R α =
      (∫ x, powerMean α x.1 x.2 ∂D_H) - (∫ x, powerMean α x.1 x.2 ∂D_R) := by rfl

@[simp]
theorem bottleneckGap_zero (D_H D_R : Measure (ℝ × ℝ)) :
    bottleneckGap D_H D_R 0 =
      (∫ x, coherenceGM x.1 x.2 ∂D_H) - (∫ x, coherenceGM x.1 x.2 ∂D_R) := by
  simp [bottleneckGap_def]

/-- Even component $E(\alpha) = (g(\alpha) + g(-\alpha)) / 2$ of a real-valued profile $g$. -/
def gapEven (g : ℝ → ℝ) (α : ℝ) : ℝ := (g α + g (-α)) / 2

theorem gapEven_def (g : ℝ → ℝ) (α : ℝ) : gapEven g α = (g α + g (-α)) / 2 := by rfl

@[simp]
theorem gapEven_apply (g : ℝ → ℝ) (α : ℝ) : gapEven g α = (g α + g (-α)) / 2 := by rfl

/-- Odd component $O(\alpha) = (g(\alpha) - g(-\alpha)) / 2$ of a real-valued profile $g$. -/
def gapOdd (g : ℝ → ℝ) (α : ℝ) : ℝ := (g α - g (-α)) / 2

theorem gapOdd_def (g : ℝ → ℝ) (α : ℝ) : gapOdd g α = (g α - g (-α)) / 2 := by rfl

@[simp]
theorem gapOdd_apply (g : ℝ → ℝ) (α : ℝ) : gapOdd g α = (g α - g (-α)) / 2 := by rfl

/-- Log-ratio $\Delta(A, T) = \log A - \log T$ between the two coherence channels. -/
def channelLogRatio (x : ℝ × ℝ) : ℝ := Real.log x.1 - Real.log x.2

theorem channelLogRatio_def (x : ℝ × ℝ) :
    channelLogRatio x = Real.log x.1 - Real.log x.2 := by rfl

@[simp]
theorem channelLogRatio_apply (x : ℝ × ℝ) :
    channelLogRatio x = Real.log x.1 - Real.log x.2 := by rfl

/-- Log-deviation $\varphi_\alpha(a, t) = \log M_\alpha(a, t) - \log M_0(a, t)$ of the power mean
from the geometric mean. -/
def varphi (α a t : ℝ) : ℝ := Real.log (powerMean α a t) - Real.log (coherenceGM a t)

theorem varphi_def (α a t : ℝ) :
    varphi α a t = Real.log (powerMean α a t) - Real.log (coherenceGM a t) := by rfl

@[simp]
theorem varphi_zero (a t : ℝ) : varphi 0 a t = 0 := by simp [varphi_def]

/-- Imbalance tilt $Y_\alpha(A, T) = M_0(A, T) (\cosh \varphi_\alpha(A, T) - 1)$. -/
def imbalanceTilt (α : ℝ) (x : ℝ × ℝ) : ℝ :=
  coherenceGM x.1 x.2 * (Real.cosh (varphi α x.1 x.2) - 1)

theorem imbalanceTilt_def (α : ℝ) (x : ℝ × ℝ) :
    imbalanceTilt α x = coherenceGM x.1 x.2 * (Real.cosh (varphi α x.1 x.2) - 1) := by rfl

@[simp]
theorem imbalanceTilt_zero (x : ℝ × ℝ) : imbalanceTilt 0 x = 0 := by
  simp [imbalanceTilt_def]

/-! ### Section 2: Oddness, Hyperbolic Integral Formula, and $C^\infty$ Smoothness -/

/-- Reflection oddness $\varphi_{-\alpha}(a, t) = -\varphi_\alpha(a, t)$ for positive channels. -/
theorem varphi_neg (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    varphi (-α) a t = -varphi α a t := by
  have hm_neg : 0 < powerMean (-α) a t := powerMean_pos (-α) ha ht
  have hm_pos : 0 < powerMean α a t := powerMean_pos α ha ht
  have hgm_pos : 0 < coherenceGM a t := coherenceGM_pos ha ht
  have hmul : powerMean (-α) a t * powerMean α a t = coherenceGM a t * coherenceGM a t := by
    rw [powerMean_neg_mul α ha ht, coherenceGM_def, Real.mul_self_sqrt (mul_pos ha ht).le]
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul hm_neg.ne' hm_pos.ne', Real.log_mul hgm_pos.ne' hgm_pos.ne'] at hlog
  rw [varphi_def, varphi_def]
  linarith

/-- For fixed positive channels $a, t > 0$, $\alpha \mapsto \varphi_\alpha(a, t)$ is an odd
function on $\mathbb{R}$. -/
theorem function_odd_varphi {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Function.Odd (fun α ↦ varphi α a t) :=
  fun α ↦ varphi_neg α ha ht

/-- Multiplicative representation $M_\alpha(a, t) = M_0(a, t) \exp(\varphi_\alpha(a, t))$ for
positive channels. -/
theorem powerMean_eq_coherenceGM_mul_exp_varphi (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    powerMean α a t = coherenceGM a t * Real.exp (varphi α a t) := by
  have hm_pos : 0 < powerMean α a t := powerMean_pos α ha ht
  have hgm_pos : 0 < coherenceGM a t := coherenceGM_pos ha ht
  rw [varphi_def, Real.exp_sub, Real.exp_log hm_pos, Real.exp_log hgm_pos,
    mul_div_cancel₀ _ hgm_pos.ne']

/-- Closed-form hyperbolic expression
$\varphi_\alpha(a, t) = \frac{1}{\alpha} \log \cosh\bigl(\alpha (\log a - \log t) / 2\bigr)$
for $\alpha \ne 0$ and $a, t > 0$. -/
theorem varphi_eq_log_cosh {α a t : ℝ} (hα : α ≠ 0) (ha : 0 < a) (ht : 0 < t) :
    varphi α a t = (1 / α) * Real.log (Real.cosh (α * ((Real.log a - Real.log t) / 2))) := by
  have hm_pos : 0 < powerMean α a t := powerMean_pos α ha ht
  have hgm_pos : 0 < coherenceGM a t := coherenceGM_pos ha ht
  have hpow_m : powerMean α a t ^ α = (a ^ α + t ^ α) / 2 := by
    rw [powerMean_of_ne_zero_of_pos hα ha ht, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hα, Real.rpow_one]
  have hpow_gm : coherenceGM a t ^ α = Real.exp (α * ((Real.log a + Real.log t) / 2)) := by
    rw [coherenceGM_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos ha ht).le,
      Real.rpow_def_of_pos (mul_pos ha ht), Real.log_mul ha.ne' ht.ne']
    ring_nf
  have hexp_a : a ^ α =
      Real.exp (α * ((Real.log a + Real.log t) / 2)) *
        Real.exp (α * ((Real.log a - Real.log t) / 2)) := by
    rw [Real.rpow_def_of_pos ha, ← Real.exp_add]
    ring_nf
  have hexp_t : t ^ α =
      Real.exp (α * ((Real.log a + Real.log t) / 2)) *
        Real.exp (-(α * ((Real.log a - Real.log t) / 2))) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    ring_nf
  have hcosh_eq :
      Real.cosh (α * ((Real.log a - Real.log t) / 2)) =
        (powerMean α a t / coherenceGM a t) ^ α := by
    rw [Real.div_rpow hm_pos.le hgm_pos.le, hpow_m, hpow_gm, hexp_a, hexp_t, Real.cosh_eq]
    have hne : Real.exp (α * ((Real.log a + Real.log t) / 2)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  have hlog := congrArg Real.log hcosh_eq
  rw [Real.log_rpow (div_pos hm_pos hgm_pos), Real.log_div hm_pos.ne' hgm_pos.ne',
    ← varphi_def] at hlog
  rw [hlog, one_div, inv_mul_cancel_left₀ hα]

/-- Nonsingular integral representation
$\varphi_\alpha(a, t) = \int_0^1 \frac{\log a - \log t}{2}
\tanh\bigl(\alpha \frac{\log a - \log t}{2} s\bigr)\,ds$
valid across all $\alpha \in \mathbb{R}$, including $\alpha = 0$. -/
theorem varphi_eq_intervalIntegral (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    varphi α a t =
      ∫ s in (0 : ℝ)..1,
        ((Real.log a - Real.log t) / 2) * Real.tanh (α * ((Real.log a - Real.log t) / 2) * s) := by
  set δ : ℝ := (Real.log a - Real.log t) / 2
  rcases eq_or_ne α 0 with rfl | hα
  · simp [varphi_zero]
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ (1 / α) * Real.log (Real.cosh (α * δ * u)))
          (δ * Real.tanh (α * δ * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ ↦ α * δ * u) (α * δ) s := by
        simpa using (hasDerivAt_id s).const_mul (α * δ)
      have hlc : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cosh (α * δ * u)))
          (Real.tanh (α * δ * s) * (α * δ)) s :=
        (Real.hasDerivAt_log_cosh (α * δ * s)).comp s hlin
      convert hlc.const_mul (1 / α) using 1
      field_simp [hα]
    have hint : IntervalIntegrable (fun s : ℝ ↦ δ * Real.tanh (α * δ * s)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact continuous_const.mul (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, varphi_eq_log_cosh hα ha ht]
    simp [δ]

private lemma contDiffOn_varphi_param_aux :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ varphi p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
  let U : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  have hU_open : IsOpen U := isOpen_univ.prod (isOpen_Ioi.prod isOpen_Ioi)
  let deltaFn : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ (Real.log p.2.1 - Real.log p.2.2) / 2
  have hlog1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ Real.log p.2.1) U :=
    ContDiffOn.log (by fun_prop) (fun p hp ↦ hp.2.1.ne')
  have hlog2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ Real.log p.2.2) U :=
    ContDiffOn.log (by fun_prop) (fun p hp ↦ hp.2.2.ne')
  have hdelta : ContDiffOn ℝ (⊤ : ℕ∞) deltaFn U := (hlog1.sub hlog2).div_const 2
  let integrand : (ℝ × (ℝ × ℝ)) × ℝ → ℝ :=
    fun q ↦ deltaFn q.1 * Real.tanh (q.1.1 * deltaFn q.1 * q.2)
  have hint_cd : ContDiffOn ℝ (⊤ : ℕ∞) integrand (U ×ˢ Set.uIcc 0 1) := by
    have hd1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ deltaFn q.1)
        (U ×ˢ Set.uIcc 0 1) :=
      hdelta.comp contDiff_fst.contDiffOn (fun q hq ↦ hq.1)
    have hα : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ q.1.1)
        (U ×ˢ Set.uIcc 0 1) := by fun_prop
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ q.2)
        (U ×ˢ Set.uIcc 0 1) := by fun_prop
    exact hd1.mul (Real.contDiff_tanh.comp_contDiffOn ((hα.mul hd1).mul hs))
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) ↦ ∫ s in (0 : ℝ)..1, integrand (p, s)) U :=
    ContDiffOn.parametric_intervalIntegral hU_open hint_cd
  refine hparam.congr (fun p hp ↦ ?_)
  exact varphi_eq_intervalIntegral p.1 hp.2.1 hp.2.2

/-- Joint $C^\infty$ smoothness of $(\alpha, a, t) \mapsto M_\alpha(a, t)$ on
$\mathbb{R} \times (0, \infty)^2$. -/
theorem contDiffOn_powerMean_param :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ powerMean p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
  let U : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
  have hgm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ coherenceGM p.2.1 p.2.2) U := by
    have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 * p.2.2) U := by fun_prop
    have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) ↦ √(p.2.1 * p.2.2)) U :=
      hprod.sqrt (fun p hp ↦ (mul_pos hp.2.1 hp.2.2).ne')
    refine hsqrt.congr (fun p _ ↦ ?_)
    rw [coherenceGM_def]
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) ↦ Real.exp (varphi p.1 p.2.1 p.2.2)) U :=
    contDiffOn_varphi_param_aux.exp
  refine (hgm.mul hexp).congr (fun p hp ↦ ?_)
  exact powerMean_eq_coherenceGM_mul_exp_varphi p.1 hp.2.1 hp.2.2

/-- For fixed positive channels $a, t > 0$, $\alpha \mapsto M_\alpha(a, t)$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_powerMean_param {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α ↦ powerMean α a t) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_powerMean_param.comp
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ ↦ (α, (a, t)))).contDiffOn ?_
  intro α _
  exact ⟨Set.mem_univ α, ha, ht⟩

private lemma box_subset_pos_quadrant {ε : ℝ} (hε0 : 0 < ε) :
    Set.Icc ε 1 ×ˢ Set.Icc ε 1 ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
  fun _ hx ↦ ⟨lt_of_lt_of_le hε0 hx.1.1, lt_of_lt_of_le hε0 hx.2.1⟩

private lemma ae_mem_box {ε : ℝ} {D : Measure (ℝ × ℝ)}
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    ∀ᵐ x ∂D, x ∈ Set.Icc ε 1 ×ˢ Set.Icc ε 1 :=
  ae_iff.mpr hD

private lemma integrable_of_continuousOn_box {ε : ℝ} {D : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure D] (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Set.Icc ε 1 ×ˢ Set.Icc ε 1)) :
    Integrable f D := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have h_on : Integrable f (D.restrict box) :=
    hf.integrableOn_of_subset_isCompact hbox_comp hbox_meas Set.Subset.rfl
      (measure_ne_top D box)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_box hD)] at h_on

private lemma contDiff_integral_powerMean {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun α ↦ ∫ x, powerMean α x.1 x.2 ∂D) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsub : (Set.univ : Set ℝ) ×ˢ box ⊆
      (Set.univ : Set ℝ) ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.prod_mono_right (box_subset_pos_quadrant hε0)
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α (x : ℝ × ℝ) ↦ powerMean α x.1 x.2).uncurry ((Set.univ : Set ℝ) ×ˢ box) :=
    contDiffOn_powerMean_param.mono hsub
  have hcd_set : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α ↦ ∫ x in box, powerMean α x.1 x.2 ∂D) Set.univ :=
    ContDiffOn.parametric_integral isOpen_univ hbox_comp Set.Subset.rfl hf_cd
      (measure_ne_top D box)
  rw [← contDiffOn_univ]
  refine hcd_set.congr (fun α _ ↦ ?_)
  exact integral_eq_setIntegral (ae_mem_box hD) (fun x ↦ powerMean α x.1 x.2)

/-- Smoothness of the bottleneck-gap profile: $g \in C^\infty(\mathbb{R})$ for any Borel
probability measures $D_{\mathrm{H}}, D_{\mathrm{R}}$ supported on $[\varepsilon, 1]^2$ with
$\varepsilon > 0$. -/
theorem contDiff_bottleneckGap {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (bottleneckGap D_H D_R) := by
  have h_eq : bottleneckGap D_H D_R =
      fun α ↦ (∫ x, powerMean α x.1 x.2 ∂D_H) - (∫ x, powerMean α x.1 x.2 ∂D_R) := by
    ext α; exact bottleneckGap_def D_H D_R α
  rw [h_eq]
  exact (contDiff_integral_powerMean hε0 D_H hD_H).sub (contDiff_integral_powerMean hε0 D_R hD_R)

/-! ### Section 3: Proposition (Bottleneck-Gap Profile), Parts (a) and (b) -/

/-- Decomposition $g = E + O$ of any profile $g$ into its even and odd parts. -/
theorem gapEven_add_gapOdd (g : ℝ → ℝ) : g = gapEven g + gapOdd g := by
  ext α
  simp only [Pi.add_apply, gapEven_apply, gapOdd_apply]
  ring

/-- The even component `gapEven g` is an even function on $\mathbb{R}$. -/
theorem even_gapEven (g : ℝ → ℝ) : Function.Even (gapEven g) := by
  intro α
  simp only [gapEven_apply, neg_neg]
  ring

/-- The odd component `gapOdd g` is an odd function on $\mathbb{R}$. -/
theorem odd_gapOdd (g : ℝ → ℝ) : Function.Odd (gapOdd g) := by
  intro α
  simp only [gapOdd_apply, neg_neg]
  ring

private lemma continuousOn_coherenceGM_box {ε : ℝ} :
    ContinuousOn (fun x : ℝ × ℝ ↦ coherenceGM x.1 x.2) (Set.Icc ε 1 ×ˢ Set.Icc ε 1) := by
  have hprod : ContinuousOn (fun x : ℝ × ℝ ↦ x.1 * x.2) (Set.Icc ε 1 ×ˢ Set.Icc ε 1) :=
    (continuous_fst.mul continuous_snd).continuousOn
  refine (hprod.sqrt).congr (fun x _ ↦ ?_)
  rw [coherenceGM_def]

private lemma continuousOn_varphi_box {ε : ℝ} (hε0 : 0 < ε) (α : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ ↦ varphi α x.1 x.2) (Set.Icc ε 1 ×ˢ Set.Icc ε 1) := by
  refine (contDiffOn_varphi_param_aux.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn ?_)
  intro x hx
  exact ⟨Set.mem_univ α, box_subset_pos_quadrant hε0 hx⟩

private lemma integrable_coherenceGM_exp_varphi {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ coherenceGM x.1 x.2 * Real.exp (varphi α x.1 x.2)) D :=
  integrable_of_continuousOn_box hD
    (continuousOn_coherenceGM_box.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_varphi_box hε0 α)))

private lemma integrable_coherenceGM_exp_neg_varphi {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ coherenceGM x.1 x.2 * Real.exp (-varphi α x.1 x.2)) D :=
  integrable_of_continuousOn_box hD
    (continuousOn_coherenceGM_box.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_varphi_box hε0 α).neg))

private lemma integral_powerMean_eq_exp_varphi {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ))
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    (∫ x, powerMean α x.1 x.2 ∂D) =
      ∫ x, coherenceGM x.1 x.2 * Real.exp (varphi α x.1 x.2) ∂D := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_box hD] with x hx
  have hpos := box_subset_pos_quadrant hε0 hx
  exact powerMean_eq_coherenceGM_mul_exp_varphi α hpos.1 hpos.2

private lemma integral_powerMean_neg_eq_exp_neg_varphi {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ))
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    (∫ x, powerMean (-α) x.1 x.2 ∂D) =
      ∫ x, coherenceGM x.1 x.2 * Real.exp (-varphi α x.1 x.2) ∂D := by
  rw [integral_powerMean_eq_exp_varphi hε0 D hD (-α)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_box hD] with x hx
  have hpos := box_subset_pos_quadrant hε0 hx
  rw [varphi_neg α hpos.1 hpos.2]

/-- **Proposition (Bottleneck-gap profile), Part (a) (even part)**:
$E(\alpha) = \mathbb{E}_{\mathrm{H}}[M_0 \cosh \varphi_\alpha] -
\mathbb{E}_{\mathrm{R}}[M_0 \cosh \varphi_\alpha]$. -/
theorem gapEven_eq {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    gapEven (bottleneckGap D_H D_R) α =
      (∫ x, coherenceGM x.1 x.2 * Real.cosh (varphi α x.1 x.2) ∂D_H) -
      (∫ x, coherenceGM x.1 x.2 * Real.cosh (varphi α x.1 x.2) ∂D_R) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hsingle : ∀ (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D],
      D boxᶜ = 0 →
        ((∫ x, powerMean α x.1 x.2 ∂D) + (∫ x, powerMean (-α) x.1 x.2 ∂D)) / 2 =
          ∫ x, coherenceGM x.1 x.2 * Real.cosh (varphi α x.1 x.2) ∂D := by
    intro D _ hD
    rw [integral_powerMean_eq_exp_varphi hε0 D hD α,
      integral_powerMean_neg_eq_exp_neg_varphi hε0 D hD α,
      ← integral_add (integrable_coherenceGM_exp_varphi hε0 D hD α)
        (integrable_coherenceGM_exp_neg_varphi hε0 D hD α),
      ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [Real.cosh_eq]; ring
  rw [gapEven_apply, bottleneckGap_def, bottleneckGap_def]
  have h1 := hsingle D_H hD_H
  have h2 := hsingle D_R hD_R
  linarith

/-- **Proposition (Bottleneck-gap profile), Part (a) (odd part)**:
$O(\alpha) = \mathbb{E}_{\mathrm{H}}[M_0 \sinh \varphi_\alpha] -
\mathbb{E}_{\mathrm{R}}[M_0 \sinh \varphi_\alpha]$. -/
theorem gapOdd_eq {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    gapOdd (bottleneckGap D_H D_R) α =
      (∫ x, coherenceGM x.1 x.2 * Real.sinh (varphi α x.1 x.2) ∂D_H) -
      (∫ x, coherenceGM x.1 x.2 * Real.sinh (varphi α x.1 x.2) ∂D_R) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hsingle : ∀ (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D],
      D boxᶜ = 0 →
        ((∫ x, powerMean α x.1 x.2 ∂D) - (∫ x, powerMean (-α) x.1 x.2 ∂D)) / 2 =
          ∫ x, coherenceGM x.1 x.2 * Real.sinh (varphi α x.1 x.2) ∂D := by
    intro D _ hD
    rw [integral_powerMean_eq_exp_varphi hε0 D hD α,
      integral_powerMean_neg_eq_exp_neg_varphi hε0 D hD α,
      ← integral_sub (integrable_coherenceGM_exp_varphi hε0 D hD α)
        (integrable_coherenceGM_exp_neg_varphi hε0 D hD α),
      ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [Real.sinh_eq]; ring
  rw [gapOdd_apply, bottleneckGap_def, bottleneckGap_def]
  have h1 := hsingle D_H hD_H
  have h2 := hsingle D_R hD_R
  linarith

/-- Value of the even gap at $\alpha = 0$: $E(0) = \mu_{\mathrm{H}} - \mu_{\mathrm{R}}$. -/
theorem gapEven_zero (D_H D_R : Measure (ℝ × ℝ)) :
    gapEven (bottleneckGap D_H D_R) 0 =
      (∫ x, coherenceGM x.1 x.2 ∂D_H) - (∫ x, coherenceGM x.1 x.2 ∂D_R) := by
  simp [gapEven_apply, bottleneckGap_zero]

/-- Nonnegativity of the imbalance tilt $Y_\alpha(A, T) = M_0(A, T)(\cosh \varphi_\alpha - 1) \ge 0$
whenever $A, T \ge 0$. -/
theorem imbalanceTilt_nonneg (α : ℝ) {x : ℝ × ℝ} :
    0 ≤ imbalanceTilt α x := by
  rw [imbalanceTilt_def]
  exact mul_nonneg (coherenceGM_nonneg x.1 x.2) (sub_nonneg.mpr (Real.one_le_cosh _))

/-- **Proposition (Bottleneck-gap profile), Part (b) (excess identity)**:
$E(0) - E(\alpha) = \mathbb{E}_{\mathrm{R}}[Y_\alpha] - \mathbb{E}_{\mathrm{H}}[Y_\alpha]$. -/
theorem gapEven_zero_sub {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    gapEven (bottleneckGap D_H D_R) 0 - gapEven (bottleneckGap D_H D_R) α =
      (∫ x, imbalanceTilt α x ∂D_R) - (∫ x, imbalanceTilt α x ∂D_H) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hsingle : ∀ (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D],
      D boxᶜ = 0 →
        (∫ x, coherenceGM x.1 x.2 ∂D) -
          (∫ x, coherenceGM x.1 x.2 * Real.cosh (varphi α x.1 x.2) ∂D) =
          -(∫ x, imbalanceTilt α x ∂D) := by
    intro D _ hD
    have hint_gm : Integrable (fun x : ℝ × ℝ ↦ coherenceGM x.1 x.2) D :=
      integrable_of_continuousOn_box hD continuousOn_coherenceGM_box
    have hint_cosh : Integrable (fun x : ℝ × ℝ ↦
        coherenceGM x.1 x.2 * Real.cosh (varphi α x.1 x.2)) D :=
      integrable_of_continuousOn_box hD
        (continuousOn_coherenceGM_box.mul
          (Real.continuous_cosh.comp_continuousOn (continuousOn_varphi_box hε0 α)))
    rw [← integral_sub hint_gm hint_cosh, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [imbalanceTilt_def]; ring
  rw [gapEven_zero, gapEven_eq hε0 D_H D_R hD_H hD_R α]
  have h1 := hsingle D_H hD_H
  have h2 := hsingle D_R hD_R
  linarith

/-- **Proposition (Bottleneck-gap profile), Part (b) (maximization characterization)**:
the even part $E$ is maximized at $\alpha = 0$ if and only if
$\mathbb{E}_{\mathrm{H}}[Y_\alpha] \le \mathbb{E}_{\mathrm{R}}[Y_\alpha]$ for all $\alpha$. -/
theorem gapEven_isMax_zero_iff {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    (∀ α : ℝ, gapEven (bottleneckGap D_H D_R) α ≤ gapEven (bottleneckGap D_H D_R) 0) ↔
      ∀ α : ℝ, (∫ x, imbalanceTilt α x ∂D_H) ≤ (∫ x, imbalanceTilt α x ∂D_R) := by
  constructor
  · intro hmax α
    have hsub := gapEven_zero_sub hε0 D_H D_R hD_H hD_R α
    linarith [hmax α]
  · intro htilt α
    have hsub := gapEven_zero_sub hε0 D_H D_R hD_H hD_R α
    linarith [htilt α]

/-! ### Section 4: Proposition (Bottleneck-Gap Profile), Part (c) -/

private lemma hasDerivAt_setIntegral_of_contDiffOn {H' : Type*} [NormedAddCommGroup H']
    [NormedSpace ℝ H'] [MeasurableSpace H'] [OpensMeasurableSpace H'] {μ : Measure H'}
    {F : ℝ → H' → ℝ} {k s : Set H'} (hk : IsCompact k) (hs : MeasurableSet s)
    (hsk : s ⊆ k) (hμ : μ s ≠ ⊤) (hF : ContDiffOn ℝ 1 F.uncurry (Set.univ ×ˢ k)) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ a in s, F x a ∂μ)
      (∫ a in s, deriv (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have h1 := _root_.hasFDerivAt_integral_of_contDiffOn
    (isOpen_univ.mem_nhds (Set.mem_univ x₀)) hk hμ hsk hF
  have hfderiv_cont : ContinuousOn (fun a : H' ↦ fderiv ℝ (fun x ↦ F x a) x₀) k := by
    have hcd := (hF.fderiv_left isOpen_univ (n := 0)).continuousOn
    exact hcd.comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha ↦ ⟨trivial, ha⟩)
  have hφ_int : Integrable (fun a : H' ↦ fderiv ℝ (fun x ↦ F x a) x₀) (μ.restrict s) :=
    hfderiv_cont.integrableOn_of_subset_isCompact hk hs hsk hμ
  have happ := ContinuousLinearMap.integral_apply hφ_int (1 : ℝ)
  have h2 := h1.hasDerivAt
  rw [happ] at h2
  exact h2

private lemma hasDerivAt_varphi_param (α : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun β ↦ varphi β a t)
      (∫ s in (0 : ℝ)..1,
        ((Real.log a - Real.log t) / 2) ^ 2 * s /
          Real.cosh (α * ((Real.log a - Real.log t) / 2) * s) ^ 2) α := by
  set δ : ℝ := (Real.log a - Real.log t) / 2
  let ψ : ℝ → ℝ → ℝ := fun β s ↦ δ * Real.tanh (β * δ * s)
  have hψ_cd : ContDiffOn ℝ 1 ψ.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) ψ.uncurry := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.1 * δ * q.2) := by fun_prop
      exact contDiff_const.mul (Real.contDiff_tanh.comp harg)
    exact (hcd.of_le (by simp)).contDiffOn
  have hd_set := hasDerivAt_setIntegral_of_contDiffOn (μ := volume) isCompact_Icc
    measurableSet_Ioc Set.Ioc_subset_Icc_self
    ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne hψ_cd α
  have hfun_eq : (fun β ↦ ∫ s in Set.Ioc (0 : ℝ) 1, ψ β s) = (fun β ↦ varphi β a t) := by
    ext β
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      varphi_eq_intervalIntegral β ha ht]
  rw [hfun_eq, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hd_set
  refine hd_set.congr_deriv ?_
  refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
  have hlin : HasDerivAt (fun γ : ℝ ↦ γ * δ * s) (δ * s) α := by
    simpa [mul_assoc] using (hasDerivAt_id α).mul_const (δ * s)
  have htanh1 : HasDerivAt (fun γ : ℝ ↦ Real.tanh (γ * δ * s))
      ((1 / Real.cosh (α * δ * s) ^ 2) * (δ * s)) α := by
    have hdiv := hlin.sinh.div hlin.cosh (Real.cosh_pos (α * δ * s)).ne'
    have hfun : (fun γ : ℝ ↦ Real.sinh (γ * δ * s)) / (fun γ : ℝ ↦ Real.cosh (γ * δ * s)) =
        (fun γ : ℝ ↦ Real.tanh (γ * δ * s)) := by
      ext γ; exact (Real.tanh_eq_sinh_div_cosh _).symm
    rw [hfun] at hdiv
    convert hdiv using 1
    have hnum : (Real.cosh (α * δ * s) * (δ * s)) * Real.cosh (α * δ * s) -
        Real.sinh (α * δ * s) * (Real.sinh (α * δ * s) * (δ * s)) = δ * s := by
      have hcs := Real.cosh_sq_sub_sinh_sq (α * δ * s)
      linear_combination (δ * s) * hcs
    rw [hnum, one_div_mul_eq_div]
  have htanh : HasDerivAt (fun γ : ℝ ↦ ψ γ s)
      (δ * ((1 / Real.cosh (α * δ * s) ^ 2) * (δ * s))) α :=
    htanh1.const_mul δ
  rw [htanh.deriv]
  ring

private lemma deriv_varphi_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    deriv (fun β ↦ varphi β a t) 0 = (Real.log a - Real.log t) ^ 2 / 8 := by
  rw [(hasDerivAt_varphi_param 0 ha ht).deriv]
  set δ : ℝ := (Real.log a - Real.log t) / 2
  have hcongr : (∫ s in (0 : ℝ)..1, δ ^ 2 * s / Real.cosh (0 * δ * s) ^ 2) =
      ∫ s in (0 : ℝ)..1, δ ^ 2 * s := by
    refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
    simp
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ δ ^ 2 * u ^ 2 / 2) (δ ^ 2 * s) s := by
    intro s _
    convert (((hasDerivAt_pow 2 s).const_mul (δ ^ 2)).div_const 2) using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ δ ^ 2 * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [δ]
  ring

private lemma deriv2_varphi_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    deriv (deriv (fun β ↦ varphi β a t)) 0 = 0 := by
  set δ : ℝ := (Real.log a - Real.log t) / 2
  let ψ₂ : ℝ → ℝ → ℝ := fun β s ↦ δ ^ 2 * s / Real.cosh (β * δ * s) ^ 2
  have hψ₂_cd : ContDiffOn ℝ 1 ψ₂.uncurry (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) ψ₂.uncurry := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.1 * δ * q.2) := by fun_prop
      have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ δ ^ 2 * q.2) := by fun_prop
      have hden : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ Real.cosh (q.1 * δ * q.2) ^ 2) :=
        (Real.contDiff_cosh.comp harg).pow 2
      exact hnum.div hden (fun q ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
    exact (hcd.of_le (by simp)).contDiffOn
  have hd_set := hasDerivAt_setIntegral_of_contDiffOn (μ := volume) isCompact_Icc
    measurableSet_Ioc Set.Ioc_subset_Icc_self
    ((measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne hψ₂_cd 0
  have hfun_eq : (fun β ↦ ∫ s in Set.Ioc (0 : ℝ) 1, ψ₂ β s) =
      deriv (fun β ↦ varphi β a t) := by
    ext β
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      (hasDerivAt_varphi_param β ha ht).deriv]
  rw [hfun_eq, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hd_set
  rw [hd_set.deriv]
  have hzero : (∫ s in (0 : ℝ)..1, deriv (fun γ ↦ ψ₂ γ s) 0) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
    have hlin : HasDerivAt (fun γ : ℝ ↦ γ * δ * s) (δ * s) (0 : ℝ) := by
      simpa [mul_assoc] using (hasDerivAt_id (0 : ℝ)).mul_const (δ * s)
    have hcosh : HasDerivAt (fun γ : ℝ ↦ Real.cosh (γ * δ * s))
        (Real.sinh (0 * δ * s) * (δ * s)) (0 : ℝ) := hlin.cosh
    have hpow : HasDerivAt (fun γ : ℝ ↦ Real.cosh (γ * δ * s) ^ 2)
        (2 * Real.cosh (0 * δ * s) ^ (2 - 1) * (Real.sinh (0 * δ * s) * (δ * s))) (0 : ℝ) :=
      hcosh.pow 2
    have hdiv := (hasDerivAt_const (0 : ℝ) (δ ^ 2 * s)).div hpow
      (pow_ne_zero 2 (Real.cosh_pos _).ne')
    have hdiv0 : deriv ((fun _ : ℝ ↦ δ ^ 2 * s) / (fun γ ↦ Real.cosh (γ * δ * s) ^ 2)) 0 = 0 := by
      simpa using hdiv.deriv
    exact hdiv0
  rw [hzero, intervalIntegral.integral_zero]

/-- First derivative of $\alpha \mapsto M_\alpha(a, t)$ at $\alpha = 0$ for positive channels:
$\left.\frac{d}{d\alpha}\right|_{\alpha=0} M_\alpha(a, t) =
\frac{1}{8} M_0(a, t) (\log a - \log t)^2$. -/
theorem deriv_powerMean_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    deriv (fun α ↦ powerMean α a t) 0 = coherenceGM a t * (Real.log a - Real.log t) ^ 2 / 8 := by
  have hd_phi : HasDerivAt (fun α : ℝ ↦ varphi α a t) (deriv (fun β ↦ varphi β a t) 0) (0 : ℝ) :=
    (hasDerivAt_varphi_param 0 ha ht).congr_deriv (hasDerivAt_varphi_param 0 ha ht).deriv.symm
  have hd_exp : HasDerivAt (fun α ↦ coherenceGM a t * Real.exp (varphi α a t))
      (coherenceGM a t * (Real.exp (varphi 0 a t) * deriv (fun β ↦ varphi β a t) 0)) 0 :=
    hd_phi.exp.const_mul (coherenceGM a t)
  have hfun_eq : (fun α ↦ coherenceGM a t * Real.exp (varphi α a t)) =
      (fun α ↦ powerMean α a t) := by
    ext α; exact (powerMean_eq_coherenceGM_mul_exp_varphi α ha ht).symm
  rw [hfun_eq] at hd_exp
  rw [hd_exp.deriv, varphi_zero, Real.exp_zero, one_mul, deriv_varphi_zero ha ht]
  ring

/-- Second derivative of $\alpha \mapsto M_\alpha(a, t)$ at $\alpha = 0$ for positive channels:
$\left.\frac{d^2}{d\alpha^2}\right|_{\alpha=0} M_\alpha(a, t) =
\frac{1}{64} M_0(a, t) (\log a - \log t)^4$. -/
theorem deriv2_powerMean_zero {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    deriv^[2] (fun α ↦ powerMean α a t) 0 =
      coherenceGM a t * (Real.log a - Real.log t) ^ 4 / 64 := by
  change deriv (deriv (fun α ↦ powerMean α a t)) 0 = _
  have hderiv_all : ∀ α : ℝ,
      deriv (fun β ↦ powerMean β a t) α =
        coherenceGM a t * Real.exp (varphi α a t) * deriv (fun β ↦ varphi β a t) α := by
    intro α
    have hd_phi : HasDerivAt (fun β : ℝ ↦ varphi β a t) (deriv (fun β ↦ varphi β a t) α) α :=
      (hasDerivAt_varphi_param α ha ht).congr_deriv (hasDerivAt_varphi_param α ha ht).deriv.symm
    have hd_exp : HasDerivAt (fun β ↦ coherenceGM a t * Real.exp (varphi β a t))
        (coherenceGM a t * (Real.exp (varphi α a t) * deriv (fun β ↦ varphi β a t) α)) α :=
      hd_phi.exp.const_mul (coherenceGM a t)
    have hfun_eq : (fun β ↦ coherenceGM a t * Real.exp (varphi β a t)) =
        (fun β ↦ powerMean β a t) := by
      ext β; exact (powerMean_eq_coherenceGM_mul_exp_varphi β ha ht).symm
    rw [hfun_eq] at hd_exp
    rw [hd_exp.deriv]
    ring
  have hd_phi0 : HasDerivAt (fun α : ℝ ↦ varphi α a t) (deriv (fun β ↦ varphi β a t) 0) (0 : ℝ) :=
    (hasDerivAt_varphi_param 0 ha ht).congr_deriv (hasDerivAt_varphi_param 0 ha ht).deriv.symm
  have hd_gm_exp : HasDerivAt (fun α ↦ coherenceGM a t * Real.exp (varphi α a t))
      (coherenceGM a t * (Real.exp (varphi 0 a t) * deriv (fun β ↦ varphi β a t) 0)) 0 :=
    hd_phi0.exp.const_mul (coherenceGM a t)
  have hd_dphi0 : DifferentiableAt ℝ (deriv (fun β ↦ varphi β a t)) 0 := by
    have hcd_phi1 : ContDiff ℝ (⊤ : ℕ∞) (fun α ↦ varphi α a t) := by
      rw [← contDiffOn_univ]
      refine contDiffOn_varphi_param_aux.comp
        (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ ↦ (α, (a, t)))).contDiffOn ?_
      intro α _
      exact ⟨Set.mem_univ α, ha, ht⟩
    rw [← iteratedDeriv_one]
    exact hcd_phi1.differentiable_iteratedDeriv 1 (by simp) 0
  have hd_prod := hd_gm_exp.mul hd_dphi0.hasDerivAt
  have hfun_eq2 : ((fun α ↦ coherenceGM a t * Real.exp (varphi α a t)) *
      deriv (fun β ↦ varphi β a t)) = deriv (fun α ↦ powerMean α a t) := by
    ext α; exact (hderiv_all α).symm
  rw [hfun_eq2] at hd_prod
  rw [hd_prod.deriv, varphi_zero, Real.exp_zero, one_mul, deriv_varphi_zero ha ht,
    deriv2_varphi_zero ha ht]
  ring

private lemma deriv_integral_powerMean {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) (α : ℝ) :
    deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D) α =
      ∫ x, deriv (fun β ↦ powerMean β x.1 x.2) α ∂D := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsub : (Set.univ : Set ℝ) ×ˢ box ⊆
      (Set.univ : Set ℝ) ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.prod_mono_right (box_subset_pos_quadrant hε0)
  have hf_cd : ContDiffOn ℝ 1
      (fun β (x : ℝ × ℝ) ↦ powerMean β x.1 x.2).uncurry ((Set.univ : Set ℝ) ×ˢ box) :=
    ((contDiffOn_powerMean_param.mono hsub).of_le (by simp))
  have hd_set := hasDerivAt_setIntegral_of_contDiffOn (μ := D) hbox_comp hbox_meas
    Set.Subset.rfl (measure_ne_top D box) hf_cd α
  have hfun_eq : (fun β ↦ ∫ x in box, powerMean β x.1 x.2 ∂D) =
      (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D) := by
    ext β; exact (integral_eq_setIntegral (ae_mem_box hD) (fun x ↦ powerMean β x.1 x.2)).symm
  rw [hfun_eq, ← integral_eq_setIntegral (ae_mem_box hD)
    (fun x ↦ deriv (fun β ↦ powerMean β x.1 x.2) α)] at hd_set
  exact hd_set.deriv

private lemma deriv2_integral_powerMean_zero {ε : ℝ} (hε0 : 0 < ε)
    (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : D (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    deriv^[2] (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D) 0 =
      ∫ x, deriv^[2] (fun β ↦ powerMean β x.1 x.2) 0 ∂D := by
  change deriv (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D)) 0 =
    ∫ x, deriv (deriv (fun β ↦ powerMean β x.1 x.2)) 0 ∂D
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsub : (Set.univ : Set ℝ) ×ˢ box ⊆
      (Set.univ : Set ℝ) ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.prod_mono_right (box_subset_pos_quadrant hε0)
  have hf1_cd : ContDiffOn ℝ 1
      (fun β (x : ℝ × ℝ) ↦ deriv (fun γ ↦ powerMean γ x.1 x.2) β).uncurry
      ((Set.univ : Set ℝ) ×ˢ box) := by
    have hf_succ : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1)
        (fun β (x : ℝ × ℝ) ↦ powerMean β x.1 x.2).uncurry
        ((Set.univ : Set ℝ) ×ˢ box) :=
      (contDiffOn_powerMean_param.mono hsub).of_le (by simp)
    have hfl : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (fun β ↦ powerMean β p.2.1 p.2.2) p.1)
        ((Set.univ : Set ℝ) ×ˢ box) :=
      hf_succ.fderiv_left isOpen_univ
    have htop : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun β (x : ℝ × ℝ) ↦ deriv (fun γ ↦ powerMean γ x.1 x.2) β).uncurry
        ((Set.univ : Set ℝ) ×ˢ box) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfl
    exact htop.of_le (by simp)
  have hd_set := hasDerivAt_setIntegral_of_contDiffOn (μ := D) hbox_comp hbox_meas
    Set.Subset.rfl (measure_ne_top D box) hf1_cd 0
  have hfun_eq : (fun α ↦ ∫ x in box, deriv (fun β ↦ powerMean β x.1 x.2) α ∂D) =
      deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D) := by
    ext α
    rw [← integral_eq_setIntegral (ae_mem_box hD)
      (fun x ↦ deriv (fun β ↦ powerMean β x.1 x.2) α), ← deriv_integral_powerMean hε0 D hD α]
  rw [hfun_eq, ← integral_eq_setIntegral (ae_mem_box hD)
    (fun x ↦ deriv (deriv (fun β ↦ powerMean β x.1 x.2)) 0)] at hd_set
  exact hd_set.deriv

/-- **Proposition (Bottleneck-gap profile), Part (c) (first derivative at $\alpha = 0$)**:
$g'(0) = \frac{1}{8}\bigl(\mathbb{E}_{\mathrm{H}}[M_0 \Delta^2] -
\mathbb{E}_{\mathrm{R}}[M_0 \Delta^2]\bigr)$. -/
theorem deriv_bottleneckGap_zero {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    deriv (bottleneckGap D_H D_R) 0 =
      (1 / 8) * ((∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 2 ∂D_H) -
                 (∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 2 ∂D_R)) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hsingle : ∀ (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D],
      D boxᶜ = 0 →
        deriv (fun α ↦ ∫ x, powerMean α x.1 x.2 ∂D) 0 =
          (1 / 8) * ∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 2 ∂D := by
    intro D _ hD
    rw [deriv_integral_powerMean hε0 D hD 0, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_box hD] with x hx
    have hpos := box_subset_pos_quadrant hε0 hx
    rw [deriv_powerMean_zero hpos.1 hpos.2, channelLogRatio_apply]
    ring
  have h_eq : bottleneckGap D_H D_R =
      (fun α ↦ ∫ x, powerMean α x.1 x.2 ∂D_H) - (fun α ↦ ∫ x, powerMean α x.1 x.2 ∂D_R) := by
    ext α; exact bottleneckGap_def D_H D_R α
  have hd_sub :=
    ((contDiff_integral_powerMean hε0 D_H hD_H).differentiable (by simp) 0).hasDerivAt.sub
      ((contDiff_integral_powerMean hε0 D_R hD_R).differentiable (by simp) 0).hasDerivAt
  rw [h_eq, hd_sub.deriv, hsingle D_H hD_H, hsingle D_R hD_R]
  ring

/-- **Proposition (Bottleneck-gap profile), Part (c) (second derivative at $\alpha = 0$)**:
$g''(0) = \frac{1}{64}\bigl(\mathbb{E}_{\mathrm{H}}[M_0 \Delta^4] -
\mathbb{E}_{\mathrm{R}}[M_0 \Delta^4]\bigr)$. -/
theorem deriv2_bottleneckGap_zero {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0) :
    deriv^[2] (bottleneckGap D_H D_R) 0 =
      (1 / 64) * ((∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 4 ∂D_H) -
                  (∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 4 ∂D_R)) := by
  let box : Set (ℝ × ℝ) := Set.Icc ε 1 ×ˢ Set.Icc ε 1
  have hcd_H := contDiff_integral_powerMean hε0 D_H hD_H
  have hcd_R := contDiff_integral_powerMean hε0 D_R hD_R
  have hderiv_sub : deriv (bottleneckGap D_H D_R) =
      (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_H)) -
        (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_R)) := by
    ext α
    have h_eq : bottleneckGap D_H D_R =
        (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_H) - (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_R) := by
      ext β; exact bottleneckGap_def D_H D_R β
    have hd_sub := (hcd_H.differentiable (by simp) α).hasDerivAt.sub
      (hcd_R.differentiable (by simp) α).hasDerivAt
    rw [h_eq, hd_sub.deriv]
    rfl
  have hd_H : DifferentiableAt ℝ (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_H)) 0 := by
    rw [← iteratedDeriv_one]
    exact hcd_H.differentiable_iteratedDeriv 1 (by simp) 0
  have hd_R : DifferentiableAt ℝ (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_R)) 0 := by
    rw [← iteratedDeriv_one]
    exact hcd_R.differentiable_iteratedDeriv 1 (by simp) 0
  have hsingle : ∀ (D : Measure (ℝ × ℝ)) [IsProbabilityMeasure D],
      D boxᶜ = 0 →
        deriv^[2] (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D) 0 =
          (1 / 64) * ∫ x, coherenceGM x.1 x.2 * channelLogRatio x ^ 4 ∂D := by
    intro D _ hD
    rw [deriv2_integral_powerMean_zero hε0 D hD, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_box hD] with x hx
    have hpos := box_subset_pos_quadrant hε0 hx
    rw [deriv2_powerMean_zero hpos.1 hpos.2, channelLogRatio_apply]
    ring
  change deriv (deriv (bottleneckGap D_H D_R)) 0 = _
  rw [hderiv_sub, (hd_H.hasDerivAt.sub hd_R.hasDerivAt).deriv]
  have h1 := hsingle D_H hD_H
  have h2 := hsingle D_R hD_R
  change deriv (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_H)) 0 = _ at h1
  change deriv (deriv (fun β ↦ ∫ x, powerMean β x.1 x.2 ∂D_R)) 0 = _ at h2
  rw [h1, h2]
  ring

/-- Local uniform concavity around $\alpha = 0$: if $g \in C^\infty(\mathbb{R})$ satisfies
$g''(0) < 0$, there exist $\delta > 0$ and $m > 0$ such that $g''(\alpha) \le -m$ on
$[-\delta, \delta]$. -/
theorem exists_delta_m_deriv2_le {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hconc : deriv^[2] g 0 < 0) :
    ∃ δ > 0, ∃ m > 0, ∀ α ∈ Set.Icc (-δ) δ, deriv^[2] g α ≤ -m := by
  have hcont2 : Continuous (deriv^[2] g) := by
    rw [← iteratedDeriv_eq_iterate]
    exact hg.continuous_iteratedDeriv 2 (by simp)
  set m : ℝ := -deriv^[2] g 0 / 2
  have hm : 0 < m := by dsimp only [m]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt m hm
  refine ⟨r / 2, half_pos hr, m, hm, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hα.1, hα.2]
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have hlt : deriv^[2] g α - deriv^[2] g 0 < -deriv^[2] g 0 / 2 := hclose.2
  dsimp only [m]
  linarith

/-- **Proposition (Bottleneck-gap profile), Part (c) (unique critical point and Taylor bound)**:
for any $g \in C^\infty(\mathbb{R})$ with $g'' \le -m < 0$ on $[-\delta, \delta]$ ($\delta > 0$)
and $|g'(0)| < m\delta$, $g$ has a unique critical point $\alpha^\ast \in (-\delta, \delta)$, which
is a strict local maximum on $[-\delta, \delta]$ and satisfies
$|\alpha^\ast| \le |g'(0)| / m$ and
$|\alpha^\ast + g'(0)/g''(0)| \le \frac{L_3}{2 m^3} g'(0)^2$ where
$L_3 = \sup_{[-\delta, \delta]} |g'''|$. -/
theorem bottleneckGap_unique_crit_bound {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hconc : ∀ α ∈ Set.Icc (-δ) δ, deriv^[2] g α ≤ -m)
    (hsmall : |deriv g 0| < m * δ) :
    ∃ α_star ∈ Set.Ioo (-δ) δ,
      deriv g α_star = 0 ∧
      (∀ α ∈ Set.Ioo (-δ) δ, deriv g α = 0 → α = α_star) ∧
      IsLocalMax g α_star ∧
      (∀ α ∈ Set.Icc (-δ) δ, α ≠ α_star → g α < g α_star) ∧
      |α_star| ≤ |deriv g 0| / m ∧
      |α_star + deriv g 0 / deriv^[2] g 0| ≤
        (sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) / (2 * m ^ 3)) * deriv g 0 ^ 2 := by
  have hcont1 : Continuous (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg.continuous_iteratedDeriv 1 (by simp)
  have hdiff1 : Differentiable ℝ (deriv g) := by
    rw [← iteratedDeriv_one]
    exact hg.differentiable_iteratedDeriv 1 (by simp)
  have hanti : StrictAntiOn (deriv g) (Set.Icc (-δ) δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-δ) δ) hcont1.continuousOn (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    have hle : deriv (deriv g) x ≤ -m := hconc x ⟨hx.1.le, hx.2.le⟩
    linarith
  have hd_pos_end : 0 < deriv g (-δ) := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv g) (neg_lt_zero.mpr hδ)
      hcont1.continuousOn (fun x _ ↦ hdiff1.differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Set.Icc (-δ) δ := ⟨hc.1.le, hc.2.le.trans hδ.le⟩
    have hle : deriv (deriv g) c ≤ -m := hconc c hc_mem
    rw [hslope, sub_neg_eq_add, zero_add, div_le_iff₀ hδ] at hle
    linarith [neg_abs_le (deriv g 0)]
  have hd_neg_end : deriv g δ < 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv g) hδ
      hcont1.continuousOn (fun x _ ↦ hdiff1.differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Set.Icc (-δ) δ := ⟨(neg_lt_zero.mpr hδ).le.trans hc.1.le, hc.2.le⟩
    have hle : deriv (deriv g) c ≤ -m := hconc c hc_mem
    rw [hslope, sub_zero, div_le_iff₀ hδ] at hle
    linarith [le_abs_self (deriv g 0)]
  have hivt := intermediate_value_Icc (by linarith : -δ ≤ δ) hcont1.neg.continuousOn
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-deriv g (-δ)) (-deriv g δ) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨α_star, hα_icc, hα_neg_zero⟩ := hivt hzero_mem
  have hα_zero : deriv g α_star = 0 := neg_eq_zero.mp hα_neg_zero
  have hα_ioo : α_star ∈ Set.Ioo (-δ) δ := by
    refine ⟨lt_of_le_of_ne hα_icc.1 ?_, lt_of_le_of_ne hα_icc.2 ?_⟩
    · intro h; rw [← h] at hα_zero; linarith
    · intro h; rw [h] at hα_zero; linarith
  have huniq : ∀ α ∈ Set.Ioo (-δ) δ, deriv g α = 0 → α = α_star := by
    intro α hα h0
    rcases lt_trichotomy α α_star with hlt | rfl | hgt
    · exact False.elim ((hanti ⟨hα.1.le, hα.2.le⟩ hα_icc hlt).ne (hα_zero.trans h0.symm))
    · rfl
    · exact False.elim ((hanti hα_icc ⟨hα.1.le, hα.2.le⟩ hgt).ne (h0.trans hα_zero.symm))
  have hdiff0 : Differentiable ℝ g := hg.differentiable (by simp)
  have hstrict_max : ∀ α ∈ Set.Icc (-δ) δ, α ≠ α_star → g α < g α_star := by
    intro α hα hne
    rcases lt_trichotomy α α_star with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hdiff0.continuous.continuousOn
        (fun x _ ↦ hdiff0.differentiableAt.differentiableWithinAt)
      have hc_icc : c ∈ Set.Icc (-δ) δ := ⟨hα.1.trans hc.1.le, hc.2.le.trans hα_icc.2⟩
      have hdc : 0 < deriv g c := by
        rw [← hα_zero]
        exact hanti hc_icc hα_icc hc.2
      rw [hslope, lt_div_iff₀ (sub_pos.mpr hlt)] at hdc
      linarith
    · exact False.elim (hne rfl)
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hgt hdiff0.continuous.continuousOn
        (fun x _ ↦ hdiff0.differentiableAt.differentiableWithinAt)
      have hc_icc : c ∈ Set.Icc (-δ) δ := ⟨hα_icc.1.trans hc.1.le, hc.2.le.trans hα.2⟩
      have hdc : deriv g c < 0 := by
        rw [← hα_zero]
        exact hanti hα_icc hc_icc hc.1
      rw [hslope, div_lt_iff₀ (sub_pos.mpr hgt)] at hdc
      linarith
  have hlocal_max : IsLocalMax g α_star := by
    have hmax_on : IsMaxOn g (Set.Icc (-δ) δ) α_star := by
      intro α hα
      by_cases h : α = α_star
      · simp [h]
      · exact (hstrict_max α hα h).le
    exact hmax_on.isLocalMax (Icc_mem_nhds hα_ioo.1 hα_ioo.2)
  have habs_bound : |α_star| ≤ |deriv g 0| / m := by
    rcases lt_trichotomy α_star 0 with hneg | rfl | hpos
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv g) hneg hcont1.continuousOn
        (fun x _ ↦ hdiff1.differentiableAt.differentiableWithinAt)
      have hc_icc : c ∈ Set.Icc (-δ) δ := ⟨hα_icc.1.trans hc.1.le, hc.2.le.trans hδ.le⟩
      have hle : deriv (deriv g) c ≤ -m := hconc c hc_icc
      rw [hslope, hα_zero, zero_sub, sub_zero, div_le_iff₀ (neg_pos.mpr hneg)] at hle
      rw [abs_of_neg hneg, le_div_iff₀ hm]
      linarith [neg_abs_le (deriv g 0)]
    · rw [abs_zero]
      exact div_nonneg (abs_nonneg _) hm.le
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv g) hpos hcont1.continuousOn
        (fun x _ ↦ hdiff1.differentiableAt.differentiableWithinAt)
      have hc_icc : c ∈ Set.Icc (-δ) δ :=
        ⟨(neg_lt_zero.mpr hδ).le.trans hc.1.le, hc.2.le.trans hα_icc.2⟩
      have hle : deriv (deriv g) c ≤ -m := hconc c hc_icc
      rw [hslope, hα_zero, zero_sub, sub_zero, div_le_iff₀ hpos] at hle
      rw [abs_of_pos hpos, le_div_iff₀ hm]
      linarith [le_abs_self (deriv g 0)]
  have htaylor_bound :
      |α_star + deriv g 0 / deriv^[2] g 0| ≤
        (sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) / (2 * m ^ 3)) * deriv g 0 ^ 2 := by
    by_cases hα0 : α_star = 0
    · subst hα0
      rw [hα_zero]
      simp
    · have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
        rw [contDiff_iff_iteratedDeriv]
        refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩
        · rw [← iteratedDeriv_succ']; exact hg.continuous_iteratedDeriv (k + 1) (by simp)
        · rw [← iteratedDeriv_succ']
          exact hg.differentiable_iteratedDeriv (k + 1)
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k + 1)))
      have hcd_d1 : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (deriv g) (Set.uIcc 0 α_star) :=
        (hcd1.of_le (by simp)).contDiffOn
      obtain ⟨ξ, hξ_ioo, htaylor⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (Ne.symm hα0) hcd_d1
      have hudiff : UniqueDiffOn ℝ (Set.uIcc 0 α_star) := uniqueDiffOn_uIcc (Ne.symm hα0)
      have hcd_d1_at : ContDiffAt ℝ 1 (deriv g) 0 :=
        (hcd1.of_le (by simp)).contDiffAt
      have htaylor_eval : taylorWithinEval (deriv g) 1 (Set.uIcc 0 α_star) 0 α_star =
          deriv g 0 + α_star * deriv^[2] g 0 := by
        rw [taylorWithinEval_succ (deriv g) 0 (Set.uIcc 0 α_star) 0 α_star,
          taylor_within_zero_eval, zero_add,
          iteratedDerivWithin_eq_iteratedDeriv hudiff hcd_d1_at Set.left_mem_uIcc,
          iteratedDeriv_one]
        simp [smul_eq_mul]
      have hid3 : iteratedDeriv (1 + 1) (deriv g) ξ = deriv^[3] g ξ := by
        rw [← iteratedDeriv_succ', iteratedDeriv_eq_iterate]
      rw [hα_zero, htaylor_eval, hid3] at htaylor
      have hd2_le : deriv^[2] g 0 ≤ -m := hconc 0 ⟨by linarith, by linarith⟩
      have hd2_neg : deriv^[2] g 0 < 0 := lt_of_le_of_lt hd2_le (neg_lt_zero.mpr hm)
      have hm_le_abs : m ≤ |deriv^[2] g 0| := by
        rw [abs_of_neg hd2_neg]
        linarith
      have hrem_eq : α_star + deriv g 0 / deriv^[2] g 0 =
          -(deriv^[3] g ξ * α_star ^ 2) / (2 * deriv^[2] g 0) := by
        have ht' : -(deriv g 0 + α_star * deriv^[2] g 0) = deriv^[3] g ξ * α_star ^ 2 / 2 := by
          simpa [Nat.factorial] using htaylor
        have hlin : deriv^[3] g ξ * α_star ^ 2 = -2 * (deriv g 0 + α_star * deriv^[2] g 0) := by
          linarith
        calc
          α_star + deriv g 0 / deriv^[2] g 0
              = (α_star * deriv^[2] g 0 + deriv g 0) / deriv^[2] g 0 := by
                rw [add_div, mul_div_cancel_right₀ _ hd2_neg.ne]
          _ = (2 * (α_star * deriv^[2] g 0 + deriv g 0)) / (2 * deriv^[2] g 0) := by
                rw [mul_div_mul_left _ _ two_ne_zero]
          _ = -(deriv^[3] g ξ * α_star ^ 2) / (2 * deriv^[2] g 0) := by
                congr 1; linarith
      have hξ_icc : ξ ∈ Set.Icc (-δ) δ :=
        ⟨(lt_min (neg_lt_zero.mpr hδ) hα_ioo.1).le.trans hξ_ioo.1.le,
         hξ_ioo.2.le.trans (max_lt hδ hα_ioo.2).le⟩
      have hcont3 : Continuous (fun α ↦ |deriv^[3] g α|) := by
        rw [← iteratedDeriv_eq_iterate]
        exact (hg.continuous_iteratedDeriv 3 (by simp)).abs
      have hbdd : BddAbove ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) :=
        (isCompact_Icc.image hcont3).bddAbove
      have hd3_le : |deriv^[3] g ξ| ≤ sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) :=
        le_csSup hbdd (Set.mem_image_of_mem _ hξ_icc)
      have hL3_nonneg : 0 ≤ sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) :=
        le_trans (abs_nonneg _) hd3_le
      have hα_sq_le : α_star ^ 2 ≤ deriv g 0 ^ 2 / m ^ 2 := by
        rw [← sq_abs, ← sq_abs (deriv g 0), ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_bound 2
      rw [hrem_eq, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg α_star)]
      calc
        |deriv^[3] g ξ| * α_star ^ 2 / (2 * |deriv^[2] g 0|)
            ≤ sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) *
                (deriv g 0 ^ 2 / m ^ 2) / (2 * m) := by
              gcongr
        _ = (sSup ((fun α ↦ |deriv^[3] g α|) '' Set.Icc (-δ) δ) / (2 * m ^ 3)) * deriv g 0 ^ 2 := by
              rw [mul_div_assoc, div_div, show m ^ 2 * (2 * m) = 2 * m ^ 3 by ring]
              ring
  exact ⟨α_star, hα_ioo, hα_zero, huniq, hlocal_max, hstrict_max, habs_bound, htaylor_bound⟩

/-- Specialized local-maximum and displacement bound for the bottleneck-gap profile
`g = bottleneckGap D_H D_R` under concavity $g''(0) < 0$. -/
theorem bottleneckGap_localMax_spec {ε : ℝ} (hε0 : 0 < ε)
    (D_H D_R : Measure (ℝ × ℝ)) [IsProbabilityMeasure D_H] [IsProbabilityMeasure D_R]
    (hD_H : D_H (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    (hD_R : D_R (Set.Icc ε 1 ×ˢ Set.Icc ε 1)ᶜ = 0)
    {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hconc : ∀ α ∈ Set.Icc (-δ) δ, deriv^[2] (bottleneckGap D_H D_R) α ≤ -m)
    (hsmall : |deriv (bottleneckGap D_H D_R) 0| < m * δ) :
    ∃ α_star ∈ Set.Ioo (-δ) δ,
      deriv (bottleneckGap D_H D_R) α_star = 0 ∧
      (∀ α ∈ Set.Ioo (-δ) δ, deriv (bottleneckGap D_H D_R) α = 0 → α = α_star) ∧
      IsLocalMax (bottleneckGap D_H D_R) α_star ∧
      (∀ α ∈ Set.Icc (-δ) δ, α ≠ α_star →
        bottleneckGap D_H D_R α < bottleneckGap D_H D_R α_star) ∧
      |α_star| ≤ |deriv (bottleneckGap D_H D_R) 0| / m ∧
      |α_star + deriv (bottleneckGap D_H D_R) 0 / deriv^[2] (bottleneckGap D_H D_R) 0| ≤
        (sSup ((fun α ↦ |deriv^[3] (bottleneckGap D_H D_R) α|) '' Set.Icc (-δ) δ) /
          (2 * m ^ 3)) * deriv (bottleneckGap D_H D_R) 0 ^ 2 :=
  bottleneckGap_unique_crit_bound (contDiff_bottleneckGap hε0 D_H D_R hD_H hD_R)
    hδ hm hconc hsmall

/-! ### Section 5: Non-Degenerate Two-Point Witness on $[1/10, 1]^2$ -/

/-- Coherent bottleneck-edge law concentrated at the balanced high-coherence point
$(4/5, 4/5) \in [1/10, 1]^2$. -/
def witnessCoherentMeasure : Measure (ℝ × ℝ) :=
  Measure.dirac (4 / 5, 4 / 5)

/-- Incoherent bottleneck-edge law placing equal mass $1/2$ on the two imbalanced points
$(9/10, 1/10)$ and $(1/10, 9/10)$ in $[1/10, 1]^2$. -/
def witnessIncoherentMeasure : Measure (ℝ × ℝ) :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (9 / 10, 1 / 10)) +
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 10, 9 / 10))

instance : IsProbabilityMeasure witnessCoherentMeasure := by
  dsimp only [witnessCoherentMeasure]
  infer_instance

instance : IsProbabilityMeasure witnessIncoherentMeasure := by
  refine ⟨?_⟩
  simp [witnessIncoherentMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_witnessIncoherent (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂witnessIncoherentMeasure =
      (1 / 2 : ℝ) * f (9 / 10, 1 / 10) + (1 / 2 : ℝ) * f (1 / 10, 9 / 10) := by
  dsimp only [witnessIncoherentMeasure]
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (9 / 10, 1 / 10)) :=
    (integrable_dirac (f := f) (a := (9 / 10, 1 / 10)) eNorm_lt_top).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 10, 9 / 10)) :=
    (integrable_dirac (f := f) (a := (1 / 10, 9 / 10)) eNorm_lt_top).smul_measure (by norm_num)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-- Non-vacuity witness for Proposition `prop:gap-profile`: on the concrete pair
`(witnessCoherentMeasure, witnessIncoherentMeasure)` supported on $[1/10, 1]^2$, the even gap
profile attains its global maximum $1/2$ at $\alpha = 0$ (strictly for $\alpha \ne 0$), while
$g'(0) < 0$ displaces the peak of $g$ itself away from $0$. -/
theorem bottleneckGap_witness_nonvacuity :
    witnessCoherentMeasure (Set.Icc (1 / 10 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) 1)ᶜ = 0 ∧
    witnessIncoherentMeasure (Set.Icc (1 / 10 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) 1)ᶜ = 0 ∧
    gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 = 1 / 2 ∧
    (∀ α : ℝ, gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) α ≤
      gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0) ∧
    (∀ α : ℝ, α ≠ 0 → gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) α <
      gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0) ∧
    deriv (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 < 0 := by
  let box : Set (ℝ × ℝ) := Set.Icc (1 / 10 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) 1
  have hpH : (4 / 5, 4 / 5) ∈ box := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hpR1 : (9 / 10, 1 / 10) ∈ box := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hpR2 : (1 / 10, 9 / 10) ∈ box := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hsuppH : witnessCoherentMeasure boxᶜ = 0 := by
    simp [witnessCoherentMeasure, Measure.dirac_apply,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpH)]
  have hsuppR : witnessIncoherentMeasure boxᶜ = 0 := by
    simp only [witnessIncoherentMeasure, add_apply, smul_apply,
      Measure.dirac_apply,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpR1),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hpR2),
      smul_zero, add_zero]
  have hgmH : coherenceGM (4 / 5) (4 / 5) = 4 / 5 := coherenceGM_self (by norm_num)
  have hgmR1 : coherenceGM (9 / 10) (1 / 10) = 3 / 10 := by
    rw [coherenceGM_def, show (9 / 10 : ℝ) * (1 / 10) = (3 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hgmR2 : coherenceGM (1 / 10) (9 / 10) = 3 / 10 := by
    rw [coherenceGM_comm, hgmR1]
  have hE0 : gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 = 1 / 2 := by
    rw [gapEven_zero, witnessCoherentMeasure, integral_dirac, integral_witnessIncoherent,
      hgmH, hgmR1, hgmR2]
    norm_num
  have htiltH : ∀ α : ℝ,
      (∫ x, imbalanceTilt α x ∂witnessCoherentMeasure) = 0 := by
    intro α
    rw [witnessCoherentMeasure, integral_dirac, imbalanceTilt_def, varphi_def]
    dsimp only
    rw [powerMean_self α (by norm_num), hgmH, sub_self, Real.cosh_zero, sub_self, mul_zero]
  have htilt_le : ∀ α : ℝ,
      (∫ x, imbalanceTilt α x ∂witnessCoherentMeasure) ≤
        (∫ x, imbalanceTilt α x ∂witnessIncoherentMeasure) := by
    intro α
    rw [htiltH α, integral_witnessIncoherent]
    exact add_nonneg (mul_nonneg (by norm_num) (imbalanceTilt_nonneg α))
      (mul_nonneg (by norm_num) (imbalanceTilt_nonneg α))
  have hmax : ∀ α : ℝ,
      gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) α ≤
        gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 :=
    (gapEven_isMax_zero_iff (by norm_num : (0 : ℝ) < 1 / 10)
      witnessCoherentMeasure witnessIncoherentMeasure hsuppH hsuppR).mpr htilt_le
  have hstrict : ∀ α : ℝ, α ≠ 0 →
      gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) α <
        gapEven (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 := by
    intro α hα
    have hsub := gapEven_zero_sub (by norm_num : (0 : ℝ) < 1 / 10)
      witnessCoherentMeasure witnessIncoherentMeasure hsuppH hsuppR α
    rw [htiltH α, sub_zero, integral_witnessIncoherent] at hsub
    have hpm_ne : powerMean α (9 / 10) (1 / 10) ≠ coherenceGM (9 / 10) (1 / 10) := by
      rw [← powerMean_zero]
      have hmono := powerMean_strictMonoOn (by norm_num : (0 : ℝ) < 9 / 10)
        (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
      rcases lt_or_gt_of_ne hα with hlt | hgt
      · exact (hmono trivial trivial hlt).ne
      · exact (hmono trivial trivial hgt).ne'
    have hphi_ne : varphi α (9 / 10) (1 / 10) ≠ 0 := by
      intro h0
      have heq := powerMean_eq_coherenceGM_mul_exp_varphi α
        (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 1 / 10)
      rw [h0, Real.exp_zero, mul_one] at heq
      exact hpm_ne heq
    have hcosh_gt : 1 < Real.cosh (varphi α (9 / 10) (1 / 10)) := by
      have hid : 2 * (Real.cosh (varphi α (9 / 10) (1 / 10)) - 1) =
          (Real.exp (varphi α (9 / 10) (1 / 10) / 2) -
            Real.exp (-(varphi α (9 / 10) (1 / 10) / 2))) ^ 2 := by
        rw [Real.cosh_eq]
        have hmul : Real.exp (varphi α (9 / 10) (1 / 10) / 2) *
            Real.exp (-(varphi α (9 / 10) (1 / 10) / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos_sq : Real.exp (varphi α (9 / 10) (1 / 10)) =
            Real.exp (varphi α (9 / 10) (1 / 10) / 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        have hneg_sq : Real.exp (-varphi α (9 / 10) (1 / 10)) =
            Real.exp (-(varphi α (9 / 10) (1 / 10) / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        linarith
      have hdiff_ne : Real.exp (varphi α (9 / 10) (1 / 10) / 2) ≠
          Real.exp (-(varphi α (9 / 10) (1 / 10) / 2)) := by
        intro heq
        have harg := Real.exp_injective heq
        exact hphi_ne (by linarith)
      have hsq_pos : 0 < (Real.exp (varphi α (9 / 10) (1 / 10) / 2) -
          Real.exp (-(varphi α (9 / 10) (1 / 10) / 2))) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff_ne)
      linarith
    have htiltR1_pos : 0 < imbalanceTilt α (9 / 10, 1 / 10) := by
      rw [imbalanceTilt_def, hgmR1]
      exact mul_pos (by norm_num) (sub_pos.mpr hcosh_gt)
    have htiltR2_nonneg : 0 ≤ imbalanceTilt α (1 / 10, 9 / 10) := imbalanceTilt_nonneg α
    linarith
  have hd_neg : deriv (bottleneckGap witnessCoherentMeasure witnessIncoherentMeasure) 0 < 0 := by
    rw [deriv_bottleneckGap_zero (by norm_num : (0 : ℝ) < 1 / 10)
      witnessCoherentMeasure witnessIncoherentMeasure hsuppH hsuppR,
      witnessCoherentMeasure, integral_dirac, integral_witnessIncoherent,
      channelLogRatio_apply, channelLogRatio_apply, channelLogRatio_apply,
      sub_self, zero_pow two_ne_zero, mul_zero, hgmR1, hgmR2]
    have hlog9 : Real.log (9 / 10 : ℝ) - Real.log (1 / 10 : ℝ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have h9 : (9 / 10 : ℝ) = 1 / 10 :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) h
      norm_num at h9
    have hlog19 : Real.log (1 / 10 : ℝ) - Real.log (9 / 10 : ℝ) ≠ 0 := by
      intro h
      exact hlog9 (by linarith)
    have hsq1 : 0 < (Real.log (9 / 10 : ℝ) - Real.log (1 / 10 : ℝ)) ^ 2 := sq_pos_of_ne_zero hlog9
    have hsq2 : 0 < (Real.log (1 / 10 : ℝ) - Real.log (9 / 10 : ℝ)) ^ 2 := sq_pos_of_ne_zero hlog19
    linarith
  exact ⟨hsuppH, hsuppR, hE0, hmax, hstrict, hd_neg⟩

end Papers.arxiv_2606_29118
