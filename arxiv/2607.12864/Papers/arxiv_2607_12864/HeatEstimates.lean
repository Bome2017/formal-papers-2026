module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Spatial Muller's Ratchet: Heat Semigroup Estimates and Local Lipschitz Regularity

Gaussian heat kernel and speed-$m$ Brownian semigroup identities, approximate-identity convergence
at $t \downarrow 0$, spatial and temporal Gaussian kernel increment bounds, parabolic Hölder
regularity and joint continuity of $\ell_1$-valued mild Duhamel integrals, and local Lipschitz
continuity / $L_\infty$ measurability of `reactionTerm` under standard Lean axioms
(`arXiv:2607.12864`).

## Main declarations

* `gaussianKernel_semigroup`, `heatSemigroup_eq_convolution`, `heatSemigroupReal_eq_convolution`,
  `abs_heatSemigroupReal_le`, `norm_heatSemigroup_le`, `isNonnegSeq_heatSemigroup`,
  `heatSemigroup_add`: Chapman–Kolmogorov identity, convolution bridges, $L_\infty$ contraction,
  cone preservation, and semigroup property of `heatSemigroup`.
* `tendsto_heatSemigroupReal_nhdsWithin_zero`, `tendsto_heatSemigroup_nhdsWithin_zero`:
  approximate-identity convergence $(P_t g)(x) \to g(x_0)$ as $(t, x) \to (0^+, x_0)$.
* `gaussianKernel_spatial_increment`, `gaussianKernel_temporal_increment`: spatial and temporal
  Gaussian kernel increment estimates.
* `heat_holder_ell1`, `continuousOn_heat_duhamel_ell1`: parabolic Hölder estimate on
  $[\delta, T] \times \mathbb{R}$ and joint continuity on $(0, T] \times \mathbb{R}$.
* `reactionTerm_lipschitz_on_bounded`, `stronglyMeasurable_reactionTerm_comp`,
  `memLp_top_reactionTerm_comp`: local Lipschitz continuity on bounded subsets of $\ell_1^+$,
  Bochner measurability, and $L_\infty$ preservation of `reactionTerm`.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_Gaussian_kernel}`, `\label{Paper02_semigroup_BM_action_ell_1_functions}`:
    `gaussianKernel_semigroup`, `heatSemigroup_eq_convolution`, `heatSemigroupReal_eq_convolution`,
    `tendsto_heatSemigroupReal_nhdsWithin_zero`, `tendsto_heatSemigroup_nhdsWithin_zero`,
    `heatSemigroup_add`.
  * `\label{Paper02_gaussian_estimates_standard}`, `\label{Paper02_gaussian_spatial_increment}`,
    `\label{Paper02_gaussian_temporal_increment}`: `gaussianKernel_spatial_increment`,
    `gaussianKernel_temporal_increment`.
  * `\label{Paper02lem:heat_continuity_ell1}`, `\label{Paper02_pre_step_holder}`:
    `heat_holder_ell1`, `continuousOn_heat_duhamel_ell1`.
  * `\label{Paper02_lipschitz_continuity_reaction_term_PDE}`, `\label{Paper02_trivial_estimate}`:
    `reactionTerm_lipschitz_on_bounded`, `stronglyMeasurable_reactionTerm_comp`,
    `memLp_top_reactionTerm_comp`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set TauCeti
open scoped Convolution ENNReal NNReal Topology lp Polynomial

/-! ### 1. Gaussian Kernel and Speed-$m$ Heat Semigroup Properties -/

/-- Spatial symmetry $p(t, -x) = p(t, x)$ of the speed-$m$ Gaussian heat kernel. -/
lemma gaussianKernel_neg (m t x : ℝ) : gaussianKernel m t (-x) = gaussianKernel m t x := by
  simp [gaussianKernel_def]

/-- Pointwise upper bound $p(t, x) \le (2\pi m t)^{-1/2}$ on the speed-$m$ Gaussian heat kernel. -/
lemma gaussianKernel_le_inv_sqrt {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    gaussianKernel m t x ≤ 1 / √(2 * π * m * t) := by
  rw [gaussianKernel_def]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Unit total mass $\int_{\mathbb{R}} p(t, x)\,dx = 1$ of the speed-$m$ Gaussian heat kernel. -/
theorem integral_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    ∫ x : ℝ, gaussianKernel m t x = 1 := by
  simp_rw [gaussianKernel_eq_heatKernel hm ht]; exact TauCeti.integral_heatKernel (by positivity)

/-- Lebesgue integrability of the speed-$m$ Gaussian heat kernel on $\mathbb{R}$ for $m, t > 0$. -/
theorem integrable_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ gaussianKernel m t x) volume := by
  simp_rw [gaussianKernel_eq_heatKernel hm ht]; exact TauCeti.integrable_heatKernel (by positivity)

/-- Translation-invariant unit mass $\int_{\mathbb{R}} p(t, x - y)\,dy = 1$ for $m, t > 0$. -/
theorem integral_gaussianKernel_sub {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, gaussianKernel m t (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun y : ℝ ↦ gaussianKernel m t y) volume x]
  exact integral_gaussianKernel hm ht

/-- Lebesgue integrability of $y \mapsto p(t, x - y)$ on $\mathbb{R}$ for $m, t > 0$. -/
theorem integrable_gaussianKernel_sub {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianKernel m t (x - y)) volume :=
  (integrable_gaussianKernel hm ht).comp_sub_left x

/-- Chapman–Kolmogorov semigroup identity for the speed-$m$ Gaussian heat kernel. -/
theorem gaussianKernel_semigroup {m t s : ℝ} (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) (x z : ℝ) :
    ∫ y : ℝ, gaussianKernel m t (x - y) * gaussianKernel m s (y - z) =
      gaussianKernel m (t + s) (x - z) := by
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ)
    (t := m * t / 2) (s := m * s / 2) (by positivity) (by positivity)) (x - z)
  rw [convolution_def, show m * t / 2 + m * s / 2 = m * (t + s) / 2 by ring,
    ← gaussianKernel_eq_heatKernel hm (add_pos ht hs)] at hconv
  rw [← hconv, show (fun y : ℝ ↦ gaussianKernel m t (x - y) * gaussianKernel m s (y - z)) =
      fun y ↦ gaussianKernel m t (x - y) * gaussianKernel m s ((x - z) - (x - y)) from
    funext fun y ↦ by congr 2; ring,
    integral_sub_left_eq_self
      (fun w : ℝ ↦ gaussianKernel m t w * gaussianKernel m s ((x - z) - w)) volume x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    simp [ContinuousLinearMap.lsmul_apply, gaussianKernel_eq_heatKernel hm ht,
      gaussianKernel_eq_heatKernel hm hs])

/-- Bridge from `heatSemigroup m t v` to convolution with `TauCeti.heatKernel (m * t / 2)`. -/
theorem heatSemigroup_eq_convolution {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (v : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m t v x = (TauCeti.heatKernel (m * t / 2) ⋆ v) x := by
  rw [heatSemigroup_of_pos ht, convolution_def]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans
    (integral_sub_left_eq_self (fun w : ℝ ↦ TauCeti.heatKernel (m * t / 2) w • v (x - w)) volume x)
  simp [gaussianKernel_eq_heatKernel hm ht]

/-- Bridge from `heatSemigroupReal m t g` to convolution with `TauCeti.heatKernel (m * t / 2)`. -/
theorem heatSemigroupReal_eq_convolution {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (g : ℝ → ℝ) (x : ℝ) :
    heatSemigroupReal m t g x = (TauCeti.heatKernel (m * t / 2) ⋆ g) x := by
  rw [heatSemigroupReal_of_pos ht, convolution_def]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans
    (integral_sub_left_eq_self (fun w : ℝ ↦ TauCeti.heatKernel (m * t / 2) w * g (x - w)) volume x)
  simp [gaussianKernel_eq_heatKernel hm ht]

private lemma tendsto_scale_time_prod_nhdsWithin {m x₀ : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ ↦ (m * p.1 / 2, p.2)) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0 ×ˢ 𝓝 x₀) := by
  have ht_cont : Continuous (fun t : ℝ ↦ m * t / 2) :=
    (continuous_const.mul continuous_id).div_const 2
  have ht_lim : Tendsto (fun t : ℝ ↦ m * t / 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (ht_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [mul_zero, zero_div] at h
  have ht : Tendsto (fun t : ℝ ↦ m * t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim,
      Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        rw [mem_Ioi]; positivity⟩
  exact ht.prodMap tendsto_id

/-- Approximate-identity convergence $(P_t g)(x) \to g(x_0)$ as $(t, x) \to (0^+, x_0)$ for
essentially bounded measurable $g : \mathbb{R} \to \mathbb{R}$ continuous at $x_0$. -/
theorem tendsto_heatSemigroupReal_nhdsWithin_zero {m : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ᵐ y ∂volume, |g y| ≤ M)
    {x₀ : ℝ} (hx₀ : ContinuousAt g x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ heatSemigroupReal m p.1 g p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (g x₀)) := by
  have hM' : ∀ᵐ y ∂volume, ‖g y‖ ≤ M := hM.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hconv := (TauCeti.tendsto_heatKernel_convolution hg hM' hx₀).comp
    (tendsto_scale_time_prod_nhdsWithin hm)
  refine hconv.congr' (Filter.eventuallyEq_of_mem (prod_mem_prod self_mem_nhdsWithin univ_mem)
    fun p hp ↦ ?_)
  exact (heatSemigroupReal_eq_convolution hm hp.1 g p.2).symm

/-- Approximate-identity convergence $(P_t v)(x) \to v(x_0)$ as $(t, x) \to (0^+, x_0)$ for
essentially bounded measurable $v : \mathbb{R} \to \ell_1$ continuous at $x_0$. -/
theorem tendsto_heatSemigroup_nhdsWithin_zero {m : ℝ} (hm : 0 < m)
    {v : ℝ → ℓ¹(ℕ, ℝ)} (hv : AEStronglyMeasurable v volume) {M : ℝ} (hM : ∀ᵐ y ∂volume, ‖v y‖ ≤ M)
    {x₀ : ℝ} (hx₀ : ContinuousAt v x₀) :
    Tendsto (fun p : ℝ × ℝ ↦ heatSemigroup m p.1 v p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (v x₀)) := by
  have hconv := (TauCeti.tendsto_heatKernel_convolution hv hM hx₀).comp
    (tendsto_scale_time_prod_nhdsWithin hm)
  refine hconv.congr' (Filter.eventuallyEq_of_mem (prod_mem_prod self_mem_nhdsWithin univ_mem)
    fun p hp ↦ ?_)
  exact (heatSemigroup_eq_convolution hm hp.1 v p.2).symm

/-- Joint measurability of $(t, x) \mapsto p(t, x)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_gaussianKernel_pair (m : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianKernel m p.1 p.2) := by
  simp_rw [gaussianKernel_def]
  fun_prop

/-- Spatial continuity of $x \mapsto p(t, x)$ for $m, t > 0$. -/
theorem continuous_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    Continuous (fun w : ℝ ↦ gaussianKernel m t w) :=
  (TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) (m * t / 2)).continuous.congr
    fun w ↦ (gaussianKernel_eq_heatKernel hm ht w).symm

/-- Bochner integrability of $y \mapsto p(t, x - y) \cdot v(y)$ for essentially bounded measurable
$v : \mathbb{R} \to \ell_1$ and $m, t > 0$. -/
theorem integrable_gaussianKernel_smul {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {v : ℝ → ℓ¹(ℕ, ℝ)} (hv : AEStronglyMeasurable v volume) {M : ℝ}
    (hM : ∀ᵐ y ∂volume, ‖v y‖ ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianKernel m t (x - y) • v y) volume :=
  ((integrable_gaussianKernel_sub hm ht x).mul_const M).mono'
    (((continuous_gaussianKernel hm ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hv)
    (hM.mono fun y hy ↦ by
      rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg m t (x - y))]
      exact mul_le_mul_of_nonneg_left hy (gaussianKernel_nonneg m t (x - y)))

/-- Lebesgue integrability of $y \mapsto p(t, x - y) g(y)$ for essentially bounded measurable
$g : \mathbb{R} \to \mathbb{R}$ and $m, t > 0$. -/
theorem integrable_gaussianKernel_mul {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ᵐ y ∂volume, |g y| ≤ M)
    (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianKernel m t (x - y) * g y) volume :=
  ((integrable_gaussianKernel_sub hm ht x).mul_const M).mono'
    (((continuous_gaussianKernel hm ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg)
    (hM.mono fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg m t (x - y))]
      exact mul_le_mul_of_nonneg_left hy (gaussianKernel_nonneg m t (x - y)))

/-- Almost-everywhere norm bound $\|g(x)\| \le \|g\|_{L_\infty(\mu)}$ for $g \in L_\infty(\mu)$. -/
theorem ae_norm_le_eLpNorm_toReal {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {g : α → E} (hg : MemLp g ⊤ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ (eLpNorm g ⊤ μ).toReal :=
  (eNorm_ae_le_eLpNormEssSup g μ).mono fun x hx ↦
    (ENNReal.ofReal_le_iff_le_toReal hg.eLpNorm_lt_top.ne).mp
      (by rw [← coe_nnNorm (g x), ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm,
        eLpNorm_exponent_top]; exacts [hx, hg.aestronglyMeasurable])

/-- $L_\infty$ contraction of the scalar speed-$m$ heat semigroup $P_t$. -/
theorem abs_heatSemigroupReal_le {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {g : ℝ → ℝ} {M : ℝ} (hM : ∀ᵐ y ∂volume, |g y| ≤ M) (x : ℝ) :
    |heatSemigroupReal m t g x| ≤ M := by
  rw [heatSemigroupReal_eq_convolution hm ht, ← Real.norm_eq_abs]
  exact TauCeti.norm_heatKernel_convolution_le (by positivity)
    (hM.mono fun y hy ↦ by rwa [Real.norm_eq_abs]) x

/-- $L_\infty$ contraction of the $\ell_1$-valued speed-$m$ heat semigroup $P_t$. -/
theorem norm_heatSemigroup_le {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {v : ℝ → ℓ¹(ℕ, ℝ)} {M : ℝ} (hM : ∀ᵐ y ∂volume, ‖v y‖ ≤ M) (x : ℝ) :
    ‖heatSemigroup m t v x‖ ≤ M := by
  rw [heatSemigroup_eq_convolution hm ht]
  exact TauCeti.norm_heatKernel_convolution_le (by positivity) hM x

/-- Pointwise preservation of the non-negative cone $\ell_1^+$ under `heatSemigroup`. -/
theorem isNonnegSeq_heatSemigroup {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    {v : ℝ → ℓ¹(ℕ, ℝ)} (hv : AEStronglyMeasurable v volume) {M : ℝ}
    (hM : ∀ᵐ y ∂volume, ‖v y‖ ≤ M) (hnn : ∀ y : ℝ, IsNonnegSeq (v y)) (x : ℝ) :
    IsNonnegSeq (heatSemigroup m t v x) := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [heatSemigroup_zero]; exact hnn x
  · rw [heatSemigroup_of_pos htpos]
    exact isNonnegSeq_integral (integrable_gaussianKernel_smul hm htpos hv hM x)
      (Filter.Eventually.of_forall fun y ↦ (hnn y).smul (gaussianKernel_nonneg m t (x - y)))

/-- Semigroup property $P_{t+s} v = P_t (P_s v)$ for essentially bounded measurable $v$. -/
theorem heatSemigroup_add {m t s : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hs : 0 ≤ s)
    {v : ℝ → ℓ¹(ℕ, ℝ)} (hv : AEStronglyMeasurable v volume) {M : ℝ}
    (hM : ∀ᵐ y ∂volume, ‖v y‖ ≤ M) (x : ℝ) :
    heatSemigroup m (t + s) v x = heatSemigroup m t (heatSemigroup m s v) x := by
  rcases ht.eq_or_lt with rfl | htpos; · simp
  rcases hs.eq_or_lt with rfl | hspos; · simp [funext (heatSemigroup_zero m v)]
  rw [heatSemigroup_of_pos (add_pos htpos hspos), heatSemigroup_of_pos htpos]
  simp_rw [heatSemigroup_of_pos hspos]
  have hae : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (gaussianKernel m t (x - p.1) * gaussianKernel m s (p.1 - p.2)) • v p.2)
      (volume.prod volume) :=
    ((((continuous_gaussianKernel hm htpos).comp
      ((continuous_const (y := x)).sub continuous_fst)).mul
      ((continuous_gaussianKernel hm hspos).comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable).smul hv.comp_snd
  have hslice (y : ℝ) : Integrable
      (fun z : ℝ ↦ (gaussianKernel m t (x - y) * gaussianKernel m s (y - z)) • v z) volume :=
    ((integrable_gaussianKernel_smul hm hspos hv hM y).smul (gaussianKernel m t (x - y))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [mul_smul])
  have hfub : Integrable
      (fun p : ℝ × ℝ ↦ (gaussianKernel m t (x - p.1) * gaussianKernel m s (p.1 - p.2)) • v p.2)
      (volume.prod volume) := by
    refine (integrable_prod_iff hae).mpr ⟨Filter.Eventually.of_forall hslice,
      ((integrable_gaussianKernel_sub hm htpos x).mul_const M).mono'
        hae.norm.integral_prod_right' (Filter.Eventually.of_forall fun y ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_ae (hslice y).norm (((integrable_gaussianKernel_sub hm hspos y).const_mul
      (gaussianKernel m t (x - y))).mul_const M) (hM.mono fun z hz ↦ ?_)).trans_eq ?_
    · dsimp only; rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (gaussianKernel_nonneg _ _ _) (gaussianKernel_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left hz
        (mul_nonneg (gaussianKernel_nonneg _ _ _) (gaussianKernel_nonneg _ _ _))
    · simp_rw [mul_assoc]
      rw [integral_const_mul, integral_mul_const, integral_gaussianKernel_sub hm hspos y, one_mul]
  rw [show (∫ y : ℝ, gaussianKernel m t (x - y) • ∫ z : ℝ, gaussianKernel m s (y - z) • v z) =
      ∫ y : ℝ, ∫ z : ℝ, (gaussianKernel m t (x - y) * gaussianKernel m s (y - z)) • v z from
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [mul_smul])),
    integral_integral_swap hfub]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [integral_smul_const, gaussianKernel_semigroup hm htpos hspos x z])

/-! ### 2. Spatial and Temporal Gaussian Kernel Increment Estimates -/

private lemma abs_exp_neg_sq_div_two_sub_le (u v : ℝ) :
    |exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2)| ≤
      2 * |u - v| * (exp (-(u ^ 2) / 4) + exp (-(v ^ 2) / 4)) := by
  have hcore {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      |exp (-(a ^ 2) / 2) - exp (-(b ^ 2) / 2)| ≤ 2 * (b - a) * exp (-(a ^ 2) / 4) := by
    have hbound : ∀ ξ ∈ Icc a b, ‖-ξ * exp (-(ξ ^ 2) / 2)‖ ≤ 2 * exp (-(a ^ 2) / 4) := by
      intro ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (ha.trans hξ.1),
        abs_of_pos (exp_pos _), show exp (-(ξ ^ 2) / 2) = exp (-(ξ ^ 2) / 4) * exp (-(ξ ^ 2) / 4) by
          rw [← exp_add]; congr 1; ring, ← mul_assoc]
      have hxe : ξ * exp (-(ξ ^ 2) / 4) ≤ 2 := by
        rw [neg_div, exp_neg, ← div_eq_mul_inv]
        exact (div_le_iff₀ (exp_pos _)).mpr
          (by nlinarith [add_one_le_exp (ξ ^ 2 / 4), sq_nonneg (ξ - 2)])
      exact mul_le_mul hxe (exp_le_exp.mpr (by nlinarith [hξ.1, ha])) (exp_pos _).le (by norm_num)
    have hderiv (ξ : ℝ) :
        HasDerivAt (fun z : ℝ ↦ exp (-(z ^ 2) / 2)) (-ξ * exp (-(ξ ^ 2) / 2)) ξ := by
      let q : ℝ → ℝ := fun z ↦ -(z ^ 2) / 2
      exact ((((hasDerivAt_pow 2 ξ).neg.div_const 2).congr_deriv
        (by push_cast; ring) : HasDerivAt q (-ξ) ξ).exp).congr_deriv (by dsimp [q]; ring)
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (hderiv ξ).hasDerivWithinAt) hbound ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simp only [Real.norm_eq_abs] at hmvt
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt; linarith
  have h_abs : |exp (-(u ^ 2) / 2) - exp (-(v ^ 2) / 2)| ≤
      2 * |(|u| - |v|)| * (exp (-(u ^ 2) / 4) + exp (-(v ^ 2) / 4)) := by
    rcases le_total |u| |v| with h | h
    · have hc := hcore (abs_nonneg u) h; rw [sq_abs, sq_abs] at hc
      rw [abs_sub_comm |u| |v|, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hc.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (by linarith))
    · have hc := hcore (abs_nonneg v) h; rw [sq_abs, sq_abs] at hc
      rw [abs_sub_comm (exp _), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hc.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (by linarith))
  exact h_abs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) (by norm_num)) (by positivity))

/-- Spatial increment estimate for the speed-$m$ Gaussian heat kernel
(`\label{Paper02_gaussian_spatial_increment}`). -/
theorem gaussianKernel_spatial_increment {m : ℝ} (hm : 0 < m) :
    ∃ C₁ > 0, ∀ t > 0, ∀ x y : ℝ,
      |gaussianKernel m t x - gaussianKernel m t y| ≤
        (C₁ * |x - y| / √t) * (gaussianKernel m (2 * t) x + gaussianKernel m (2 * t) y) := by
  refine ⟨2 * √2 / √m, by positivity, fun t ht x y ↦ ?_⟩
  have hmt : 0 < m * t := mul_pos hm ht
  let u : ℝ := x / √(m * t); let v : ℝ := y / √(m * t)
  have hu2 : u ^ 2 = x ^ 2 / (m * t) := by dsimp [u]; rw [div_pow, sq_sqrt hmt.le]
  have hv2 : v ^ 2 = y ^ 2 / (m * t) := by dsimp [v]; rw [div_pow, sq_sqrt hmt.le]
  have huv : |u - v| = |x - y| / (√m * √t) := by
    dsimp [u, v]; rw [← sub_div, abs_div, abs_of_pos (sqrt_pos.mpr hmt), sqrt_mul hm.le]
  have hconst : 1 / √(2 * π * m * t) = √2 * (1 / √(2 * π * m * (2 * t))) := by
    rw [show 2 * π * m * (2 * t) = 2 * (2 * π * m * t) by ring,
      Real.sqrt_mul two_pos.le (2 * π * m * t)]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * π * m * t)).ne']
  rw [gaussianKernel_def, gaussianKernel_def, gaussianKernel_def, gaussianKernel_def,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / √(2 * π * m * t)),
    show -(x ^ 2) / (2 * m * t) = -(u ^ 2) / 2 by rw [hu2]; ring,
    show -(y ^ 2) / (2 * m * t) = -(v ^ 2) / 2 by rw [hv2]; ring]
  refine (mul_le_mul_of_nonneg_left (abs_exp_neg_sq_div_two_sub_le u v) (by positivity)).trans_eq ?_
  rw [show -(u ^ 2) / 4 = -(x ^ 2) / (2 * m * (2 * t)) by rw [hu2]; ring,
    show -(v ^ 2) / 4 = -(y ^ 2) / (2 * m * (2 * t)) by rw [hv2]; ring, huv, hconst]; ring

private lemma integrable_abs_mul_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ |y| * gaussianKernel m t y) volume :=
  (TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) (t := m * t / 2)
    (by positivity) (α := 1) zero_le_one).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [← gaussianKernel_eq_heatKernel hm ht, Real.norm_eq_abs, Real.rpow_one])

private lemma integral_abs_mul_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    ∫ y : ℝ, |y| * gaussianKernel m t y = √(2 * m * t / π) := by
  have hmt : 0 < m * t := mul_pos hm ht
  let q : ℝ → ℝ := fun y ↦ -(y ^ 2) / (2 * m * t)
  have hIoi : ∫ y in Ioi (0 : ℝ), y * exp (q y) = m * t := by
    let F : ℝ → ℝ := fun y ↦ -(m * t) * exp (q y)
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ ↦ -(m * t) * exp (-(y ^ 2) / (2 * m * t)))
          atTop (𝓝 (-(m * t) * 0)) :=
        (tendsto_exp_atBot.comp (Tendsto.atBot_div_const (by positivity)
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))).const_mul
          (-(m * t))
      rwa [mul_zero] at h0
    have hderiv (y : ℝ) : HasDerivAt F (y * exp (q y)) y := by
      have hq : HasDerivAt q (-y / (m * t)) y :=
        (((hasDerivAt_pow 2 y).neg.div_const (2 * m * t)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by simp [q])).congr_deriv
          (by push_cast; field_simp [hmt.ne'])
      exact (hq.exp.const_mul (-(m * t))).congr_deriv (by
        have hne : m * t ≠ 0 := hmt.ne'
        calc -(m * t) * (exp (q y) * (-y / (m * t)))
            = ((m * t) * (y / (m * t))) * exp (q y) := by ring
          _ = y * exp (q y) := by rw [mul_div_cancel₀ y hne])
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun y _ ↦ hderiv y) (fun y hy ↦ mul_nonneg (le_of_lt hy) (exp_pos _).le) hF_lim
    simpa [F, q] using hint
  have heven : ∫ y : ℝ, |y| * exp (q y) = 2 * ∫ y in Ioi (0 : ℝ), y * exp (q y) := by
    simpa [q, sq_abs] using integral_comp_abs (f := fun u : ℝ ↦ u * exp (q u))
  rw [show (fun y : ℝ ↦ |y| * gaussianKernel m t y) =
      fun y ↦ (1 / √(2 * π * m * t)) * (|y| * exp (q y)) from
    funext fun y ↦ by rw [gaussianKernel_def]; dsimp [q]; ring, integral_const_mul, heven, hIoi,
    show 2 * π * m * t = (2 * m * t) * π by ring, sqrt_mul (by positivity),
    sqrt_div (by positivity) π]
  field_simp [(sqrt_pos.mpr (by positivity)).ne', (sqrt_pos.mpr pi_pos).ne']
  nlinarith [mul_self_sqrt (by positivity : 0 ≤ 2 * m * t)]

/-- Temporal $L^1$ increment estimate for the speed-$m$ Gaussian heat kernel
(`\label{Paper02_gaussian_temporal_increment}`). -/
theorem gaussianKernel_temporal_increment {m : ℝ} (hm : 0 < m) :
    ∃ C₂ > 0, ∀ t > 0, ∀ t' ≥ 0,
      ∫ x : ℝ, |gaussianKernel m (t + t') x - gaussianKernel m t x| ≤ C₂ * √(t' / t) := by
  obtain ⟨C₁, hC₁, hsp⟩ := gaussianKernel_spatial_increment hm
  refine ⟨2 * C₁ * √(2 * m / π), by positivity, fun t ht t' ht' ↦ ?_⟩
  rcases ht'.eq_or_lt with rfl | ht'pos; · simp
  have h2t : 0 < 2 * t := by positivity
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦ (C₁ / √t) * (|p.2| * gaussianKernel m t' p.2 *
      (gaussianKernel m (2 * t) (p.1 - p.2) + gaussianKernel m (2 * t) p.1)))
      (volume.prod volume) := by
    have hae : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ |p.2| * gaussianKernel m t' p.2 *
          (gaussianKernel m (2 * t) (p.1 - p.2) + gaussianKernel m (2 * t) p.1))
        (volume.prod volume) :=
      (((continuous_abs.comp continuous_snd).mul
        ((continuous_gaussianKernel hm ht'pos).comp continuous_snd)).mul
        (((continuous_gaussianKernel hm h2t).comp (continuous_fst.sub continuous_snd)).add
          ((continuous_gaussianKernel hm h2t).comp continuous_fst))).aestronglyMeasurable
    refine Integrable.const_mul ((integrable_prod_iff' hae).mpr ⟨Filter.Eventually.of_forall fun y ↦
      (((integrable_gaussianKernel hm h2t).comp_sub_right y).add
        (integrable_gaussianKernel hm h2t)).const_mul (|y| * gaussianKernel m t' y),
      ((integrable_abs_mul_gaussianKernel hm ht'pos).mul_const 2).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)⟩) _
    dsimp only
    have hnorm : (fun x : ℝ ↦ ‖|y| * gaussianKernel m t' y *
        (gaussianKernel m (2 * t) (x - y) + gaussianKernel m (2 * t) x)‖) =
        fun x ↦ |y| * gaussianKernel m t' y *
          (gaussianKernel m (2 * t) (x - y) + gaussianKernel m (2 * t) x) :=
      funext fun _ ↦ Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
        (gaussianKernel_nonneg _ _ _)) (add_nonneg (gaussianKernel_nonneg _ _ _)
        (gaussianKernel_nonneg _ _ _)))
    rw [hnorm, integral_const_mul,
      integral_add ((integrable_gaussianKernel hm h2t).comp_sub_right y)
        (integrable_gaussianKernel hm h2t),
      integral_sub_right_eq_self (fun x ↦ gaussianKernel m (2 * t) x) y,
      integral_gaussianKernel hm h2t]; ring
  calc (∫ x : ℝ, |gaussianKernel m (t + t') x - gaussianKernel m t x|)
      ≤ ∫ x : ℝ, ∫ y : ℝ, (C₁ / √t) * (|y| * gaussianKernel m t' y *
          (gaussianKernel m (2 * t) (x - y) + gaussianKernel m (2 * t) x)) := by
        refine integral_mono_ae (((integrable_gaussianKernel hm (add_pos ht ht'pos)).sub
          (integrable_gaussianKernel hm ht)).abs) hmaj_int.integral_prod_left
          (((integrable_prod_iff hmaj_int.aestronglyMeasurable).mp hmaj_int).1.mono fun x hmx ↦ ?_)
        dsimp only
        have hint1 : Integrable (fun y : ℝ ↦ gaussianKernel m t (x - y) * gaussianKernel m t' y)
            volume :=
          ((integrable_gaussianKernel hm ht'pos).const_mul (1 / √(2 * π * m * t))).mono'
            (((continuous_gaussianKernel hm ht).comp
              ((continuous_const (y := x)).sub continuous_id)).mul
              (continuous_gaussianKernel hm ht'pos)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg _ _ _),
                abs_of_nonneg (gaussianKernel_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_right (gaussianKernel_le_inv_sqrt hm ht (x - y))
                (gaussianKernel_nonneg _ _ _))
        have hgt : gaussianKernel m (t + t') x =
            ∫ y : ℝ, gaussianKernel m t (x - y) * gaussianKernel m t' y := by
          have hs := (gaussianKernel_semigroup hm ht ht'pos x 0).symm
          simp_rw [sub_zero] at hs; exact hs
        rw [hgt, show gaussianKernel m t x =
              ∫ y : ℝ, gaussianKernel m t x * gaussianKernel m t' y by
            rw [integral_const_mul, integral_gaussianKernel hm ht'pos, mul_one],
          ← integral_sub hint1 ((integrable_gaussianKernel hm ht'pos).const_mul _),
          ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hmx (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg m t' y)]
        have hsp_xy := hsp t ht (x - y) x; rw [show (x - y) - x = -y by ring, abs_neg] at hsp_xy
        exact (mul_le_mul_of_nonneg_right hsp_xy (gaussianKernel_nonneg m t' y)).trans_eq (by ring)
    _ = ∫ y : ℝ, (2 * C₁ / √t) * (|y| * gaussianKernel m t' y) := by
        rw [integral_integral_swap hmaj_int]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [integral_const_mul, integral_const_mul,
            integral_add ((integrable_gaussianKernel hm h2t).comp_sub_right y)
              (integrable_gaussianKernel hm h2t),
            integral_sub_right_eq_self (fun x ↦ gaussianKernel m (2 * t) x) y,
            integral_gaussianKernel hm h2t]; ring)
    _ = 2 * C₁ * √(2 * m / π) * √(t' / t) := by
        rw [integral_const_mul, integral_abs_mul_gaussianKernel hm ht'pos,
          show 2 * m * t' / π = (2 * m / π) * t' by ring,
          sqrt_mul (by positivity : 0 ≤ 2 * m / π), sqrt_div ht'pos.le t]; ring

/-! ### 3. Parabolic Hölder Continuity of $\ell_1$-Valued Mild Integrals -/

private lemma integral_inv_sqrt_sub_Icc {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Icc (0 : ℝ) t, (√(t - τ))⁻¹ = 2 * √t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (√u)⁻¹) (a := 0) (b := t) t
  simp only [sub_self, sub_zero] at hsub
  have hcongr : ∫ u in (0 : ℝ)..t, (√u)⁻¹ = ∫ u in (0 : ℝ)..t, u ^ (-(1 : ℝ) / 2) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le ht] at hu; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1.le, neg_div])
  rw [hsub, hcongr, integral_rpow (Or.inl (by norm_num)),
    show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
    ← Real.sqrt_eq_rpow]; ring

private lemma integrableOn_inv_sqrt_sub_Icc {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun τ : ℝ ↦ (√(t - τ))⁻¹) (Icc 0 t) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (r := -(1 : ℝ) / 2) (by norm_num)).comp_sub_left t
  simp only [sub_self, sub_zero] at hcomp; refine hcomp.symm.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτI hne
  rw [uIoc_of_le ht] at hτI
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_pos.mpr (lt_of_le_of_ne hτI.2 hne)).le, neg_div]

private lemma measurable_heatSemigroup_duhamel (m : ℝ)
    {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable (Function.uncurry g)) (t x : ℝ) :
    StronglyMeasurable (fun τ : ℝ ↦ heatSemigroup m (t - τ) (g τ) x) := by
  simp_rw [heatSemigroup_def]
  exact StronglyMeasurable.ite
    (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    ((((measurable_gaussianKernel_pair m).comp
      ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd))).stronglyMeasurable.smul hg).integral_prod_right)
    (hg.comp_measurable (measurable_id.prodMk measurable_const))

/-- Fubini slice bound $\|g(\tau, y)\| \le \|g\|_{L_\infty([0, T] \times \mathbb{R})}$ for almost
every $\tau \in [0, T]$ and almost every $y \in \mathbb{R}$. -/
theorem ae_slab_slice_norm_le {T : ℝ} {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : MemLp (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))) :
    ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), ∀ᵐ y ∂volume,
      ‖g τ y‖ ≤ (eLpNorm (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal := by
  let M : ℝ := (eLpNorm (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc 0 T ×ˢ univ)), ‖Function.uncurry g p‖ ≤ M :=
    ae_norm_le_eLpNorm_toReal hg_bdd
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm.measurable measurable_const)] at hae
  exact hae

/-- Integrability of the Duhamel time integrand for essentially bounded measurable $g$. -/
theorem integrableOn_heatSemigroup_duhamel {m T : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : MemLp (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (t - τ) (g τ) x) (Icc 0 t) volume := by
  refine (integrableOn_const (C := (eLpNorm (Function.uncurry g) ⊤
    (volume.restrict (Icc 0 T ×ˢ univ))).toReal) measure_Icc_lt_top.ne).mono'
    (measurable_heatSemigroup_duhamel m hg t x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      (ae_slab_slice_norm_le hg hg_bdd),
    ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hτM hne
  exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hτM x

/-- Parabolic Hölder estimate for
$v(t, x) = (P_t f)(x) + \int_0^t (P_{t-\tau} g(\tau, \cdot))(x)\,d\tau$ on
$[\delta, T] \times \mathbb{R}$ (`\label{Paper02lem:heat_continuity_ell1}`,
`\label{Paper02_pre_step_holder}`). -/
theorem heat_holder_ell1 {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf_meas : StronglyMeasurable f) (hf_bdd : MemLp f ⊤ volume)
    {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hg_meas : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : MemLp (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ)))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) :
    ∃ C > 0, ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
      ‖(heatSemigroup m t₁ f x₁ + ∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₁) -
        (heatSemigroup m t₂ f x₂ + ∫ τ in Icc (0 : ℝ) t₂, heatSemigroup m (t₂ - τ) (g τ) x₂)‖ ≤
        C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hsp⟩ := gaussianKernel_spatial_increment hm
  obtain ⟨C₂, hC₂, htm⟩ := gaussianKernel_temporal_increment hm
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  let Mg : ℝ := (eLpNorm (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal
  have hMf0 : 0 ≤ Mf := ENNReal.toReal_nonneg; have hMg0 : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hf_ae := ae_norm_le_eLpNorm_toReal hf_bdd
  have hg_ae_prod := ae_slab_slice_norm_le hg_meas hg_bdd
  have hgs_meas (τ : ℝ) : AEStronglyMeasurable (g τ) volume :=
    (hg_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h_slice_sp {t M : ℝ} {h : ℝ → ℓ¹(ℕ, ℝ)} (ht : 0 < t) (hM0 : 0 ≤ M)
      (hmeas : AEStronglyMeasurable h volume) (hM : ∀ᵐ y ∂volume, ‖h y‖ ≤ M) (x₁ x₂ : ℝ) :
      ‖heatSemigroup m t h x₁ - heatSemigroup m t h x₂‖ ≤
        (2 * C₁ * M * |x₁ - x₂|) * (√t)⁻¹ := by
    have h2t : 0 < 2 * t := by positivity
    rw [heatSemigroup_of_pos ht, heatSemigroup_of_pos ht,
      ← integral_sub (integrable_gaussianKernel_smul hm ht hmeas hM x₁)
        (integrable_gaussianKernel_smul hm ht hmeas hM x₂)]
    refine (norm_integral_le_of_norm_le (((integrable_gaussianKernel_sub hm h2t x₁).add
      (integrable_gaussianKernel_sub hm h2t x₂)).const_mul
      ((C₁ * |x₁ - x₂| / √t) * M)) (hM.mono fun y hy ↦ ?_)).trans_eq ?_
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hsp' := hsp t ht (x₁ - y) (x₂ - y)
      rw [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by ring] at hsp'
      have hgk_nn : 0 ≤ gaussianKernel m (2 * t) (x₁ - y) + gaussianKernel m (2 * t) (x₂ - y) :=
        add_nonneg (gaussianKernel_nonneg _ _ _) (gaussianKernel_nonneg _ _ _)
      exact (mul_le_mul hsp' hy (norm_nonneg _)
        (mul_nonneg (by positivity) hgk_nn)).trans_eq (by dsimp only [Pi.add_apply]; ring)
    · dsimp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (integrable_gaussianKernel_sub hm h2t x₁)
        (integrable_gaussianKernel_sub hm h2t x₂),
        integral_gaussianKernel_sub hm h2t x₁, integral_gaussianKernel_sub hm h2t x₂]; ring
  have h_slice_tm {t t' M : ℝ} {h : ℝ → ℓ¹(ℕ, ℝ)} (ht : 0 < t) (ht' : 0 ≤ t') (hM0 : 0 ≤ M)
      (hmeas : AEStronglyMeasurable h volume) (hM : ∀ᵐ y ∂volume, ‖h y‖ ≤ M) (x : ℝ) :
      ‖heatSemigroup m (t + t') h x - heatSemigroup m t h x‖ ≤ (C₂ * M * √t') * (√t)⁻¹ := by
    have hpos : 0 < t + t' := by linarith
    rw [heatSemigroup_of_pos hpos, heatSemigroup_of_pos ht,
      ← integral_sub (integrable_gaussianKernel_smul hm hpos hmeas hM x)
        (integrable_gaussianKernel_smul hm ht hmeas hM x)]
    have hmaj : Integrable
        (fun y : ℝ ↦ |gaussianKernel m (t + t') (x - y) - gaussianKernel m t (x - y)| * M)
        volume :=
      (((integrable_gaussianKernel_sub hm hpos x).sub
        (integrable_gaussianKernel_sub hm ht x)).abs).mul_const M
    refine (norm_integral_le_of_norm_le hmaj (hM.mono fun y hy ↦ by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))).trans ?_
    rw [integral_mul_const, integral_sub_left_eq_self
      (fun w : ℝ ↦ |gaussianKernel m (t + t') w - gaussianKernel m t w|) volume x]
    have htm' := htm t ht t' ht'; rw [sqrt_div ht' t] at htm'
    exact (mul_le_mul_of_nonneg_right htm' hM0).trans_eq (by ring)
  let v : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦
    heatSemigroup m t f x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (g τ) x
  let C_x : ℝ := C₁ * (2 * Mf / √δ + 4 * Mg * √T)
  let C_t : ℝ := √T * (1 + 2 * C₂) * Mg + C₂ * Mf / √δ
  have h_space (t₁ : ℝ) (ht₁ : t₁ ∈ Icc δ T) (x₁ x₂ : ℝ) :
      ‖v t₁ x₁ - v t₁ x₂‖ ≤ C_x * |x₁ - x₂| := by
    have ht₁_pos : 0 < t₁ := hδ.1.trans_le ht₁.1
    have h1 := ((h_slice_sp ht₁_pos hMf0 hf_meas.aestronglyMeasurable hf_ae x₁ x₂).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ (sqrt_pos.mpr hδ.1) (sqrt_le_sqrt ht₁.1))
        (by positivity))).trans_eq (show (2 * C₁ * Mf * |x₁ - x₂|) * (√δ)⁻¹ =
          (2 * C₁ * Mf / √δ) * |x₁ - x₂| by ring)
    have h2 : ‖(∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₁) -
        (∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₂)‖ ≤
        (4 * C₁ * Mg * √T) * |x₁ - x₂| := by
      rw [← integral_sub
        (integrableOn_heatSemigroup_duhamel hm hg_meas hg_bdd ⟨ht₁_pos.le, ht₁.2⟩ x₁)
        (integrableOn_heatSemigroup_duhamel hm hg_meas hg_bdd ⟨ht₁_pos.le, ht₁.2⟩ x₂)]
      refine (norm_integral_le_of_norm_le ((integrableOn_inv_sqrt_sub_Icc ht₁_pos.le).const_mul
        (2 * C₁ * Mg * |x₁ - x₂|)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₁.2) hg_ae_prod,
          ae_restrict_of_ae (Measure.ae_ne volume t₁)] with τ hτ hτM hne
        exact h_slice_sp (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hMg0 (hgs_meas τ) hτM x₁ x₂
      · rw [integral_const_mul, integral_inv_sqrt_sub_Icc ht₁_pos.le]
        have hsq : √t₁ ≤ √T := sqrt_le_sqrt ht₁.2
        calc 2 * C₁ * Mg * |x₁ - x₂| * (2 * √t₁)
            ≤ 2 * C₁ * Mg * |x₁ - x₂| * (2 * √T) := by gcongr
          _ = (4 * C₁ * Mg * √T) * |x₁ - x₂| := by ring
    rw [show v t₁ x₁ - v t₁ x₂ = (heatSemigroup m t₁ f x₁ - heatSemigroup m t₁ f x₂) +
      ((∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₁) -
        ∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₂) by dsimp [v]; abel]
    linarith [norm_add_le (heatSemigroup m t₁ f x₁ - heatSemigroup m t₁ f x₂)
      ((∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₁) -
        ∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x₂),
      show C_x * |x₁ - x₂| = (2 * C₁ * Mf / √δ) * |x₁ - x₂| + (4 * C₁ * Mg * √T) * |x₁ - x₂| by
        dsimp [C_x]; ring]
  have h_time_le (t₁ : ℝ) (ht₁ : t₁ ∈ Icc δ T) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc δ T) (hle : t₁ ≤ t₂)
      (x : ℝ) : ‖v t₂ x - v t₁ x‖ ≤ C_t * √(t₂ - t₁) := by
    have ht₁_pos : 0 < t₁ := hδ.1.trans_le ht₁.1
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
    have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
    have h1 : ‖heatSemigroup m t₂ f x - heatSemigroup m t₁ f x‖ ≤
        (C₂ * Mf / √δ) * √(t₂ - t₁) := by
      have hb := h_slice_tm ht₁_pos hdt hMf0 hf_meas.aestronglyMeasurable hf_ae x
      rw [show t₁ + (t₂ - t₁) = t₂ by ring] at hb
      exact (hb.trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (sqrt_pos.mpr hδ.1) (sqrt_le_sqrt ht₁.1)) (by positivity))).trans_eq (by ring)
    have hint2 := integrableOn_heatSemigroup_duhamel hm hg_meas hg_bdd ⟨ht₂_pos.le, ht₂.2⟩ x
    have hint1 := integrableOn_heatSemigroup_duhamel hm hg_meas hg_bdd ⟨ht₁_pos.le, ht₁.2⟩ x
    have hsub_Ioc := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁_pos.le ht₂.2)
    have h2_tail : ‖∫ τ in Ioc t₁ t₂, heatSemigroup m (t₂ - τ) (g τ) x‖ ≤
        √T * Mg * √(t₂ - t₁) := by
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (C := Mg) measure_Ioc_lt_top.ne) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hsub_Ioc hg_ae_prod,
          ae_restrict_of_ae (Measure.ae_ne volume t₂)] with τ hτ hτM hne
        exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hτM x
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal hdt]
        have hsq_dt : √(t₂ - t₁) ≤ √T := sqrt_le_sqrt (by linarith [ht₁.1, ht₂.2, hδ.1])
        calc (t₂ - t₁) * Mg = (√(t₂ - t₁) * √(t₂ - t₁)) * Mg := by rw [mul_self_sqrt hdt]
          _ ≤ (√T * √(t₂ - t₁)) * Mg :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_dt (sqrt_nonneg _)) hMg0
          _ = √T * Mg * √(t₂ - t₁) := by ring
    have h2_main : ‖∫ τ in Icc (0 : ℝ) t₁,
          (heatSemigroup m (t₂ - τ) (g τ) x - heatSemigroup m (t₁ - τ) (g τ) x)‖ ≤
        2 * C₂ * √T * Mg * √(t₂ - t₁) := by
      refine (norm_integral_le_of_norm_le ((integrableOn_inv_sqrt_sub_Icc ht₁_pos.le).const_mul
        (C₂ * Mg * √(t₂ - t₁))) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₁.2) hg_ae_prod,
          ae_restrict_of_ae (Measure.ae_ne volume t₁)] with τ hτ hτM hne
        have hb := h_slice_tm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hdt hMg0 (hgs_meas τ) hτM x
        rwa [show t₁ - τ + (t₂ - t₁) = t₂ - τ by ring] at hb
      · rw [integral_const_mul, integral_inv_sqrt_sub_Icc ht₁_pos.le]
        have hsq : √t₁ ≤ √T := sqrt_le_sqrt ht₁.2
        calc C₂ * Mg * √(t₂ - t₁) * (2 * √t₁)
            ≤ C₂ * Mg * √(t₂ - t₁) * (2 * √T) := by gcongr
          _ = 2 * C₂ * √T * Mg * √(t₂ - t₁) := by ring
    have hdiff_int : (∫ τ in Icc (0 : ℝ) t₂, heatSemigroup m (t₂ - τ) (g τ) x) -
        (∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x) =
        (∫ τ in Icc (0 : ℝ) t₁,
            (heatSemigroup m (t₂ - τ) (g τ) x - heatSemigroup m (t₁ - τ) (g τ) x)) +
          ∫ τ in Ioc t₁ t₂, heatSemigroup m (t₂ - τ) (g τ) x := by
      have hdisj : Disjoint (Icc (0 : ℝ) t₁) (Ioc t₁ t₂) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
      rw [← Icc_union_Ioc_eq_Icc ht₁_pos.le hle,
        setIntegral_union hdisj measurableSet_Ioc (hint2.mono_set (Icc_subset_Icc_right hle))
          (hint2.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₁_pos.le))),
        add_sub_right_comm, ← integral_sub (hint2.mono_set (Icc_subset_Icc_right hle)) hint1]
    rw [show v t₂ x - v t₁ x = (heatSemigroup m t₂ f x - heatSemigroup m t₁ f x) +
      ((∫ τ in Icc (0 : ℝ) t₂, heatSemigroup m (t₂ - τ) (g τ) x) -
        ∫ τ in Icc (0 : ℝ) t₁, heatSemigroup m (t₁ - τ) (g τ) x) by dsimp [v]; abel, hdiff_int]
    linarith [norm_add_le (heatSemigroup m t₂ f x - heatSemigroup m t₁ f x)
        ((∫ τ in Icc (0 : ℝ) t₁,
            (heatSemigroup m (t₂ - τ) (g τ) x - heatSemigroup m (t₁ - τ) (g τ) x)) +
          ∫ τ in Ioc t₁ t₂, heatSemigroup m (t₂ - τ) (g τ) x),
      norm_add_le (∫ τ in Icc (0 : ℝ) t₁,
        (heatSemigroup m (t₂ - τ) (g τ) x - heatSemigroup m (t₁ - τ) (g τ) x))
        (∫ τ in Ioc t₁ t₂, heatSemigroup m (t₂ - τ) (g τ) x),
      show C_t * √(t₂ - t₁) = (C₂ * Mf / √δ) * √(t₂ - t₁) +
        (2 * C₂ * √T * Mg * √(t₂ - t₁) + √T * Mg * √(t₂ - t₁)) by dsimp [C_t]; ring]
  have hCx0 : 0 ≤ C_x := by dsimp [C_x]; have := hδ.1; positivity
  have hCt0 : 0 ≤ C_t := by dsimp [C_t]; have := hδ.1; positivity
  refine ⟨C_x + C_t + T, by positivity, fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_⟩
  have htime : ‖v t₁ x₂ - v t₂ x₂‖ ≤ C_t * |t₁ - t₂| ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; rcases le_total t₁ t₂ with h | h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact h_time_le t₁ ht₁ t₂ ht₂ h x₂
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact h_time_le t₂ ht₂ t₁ ht₁ h x₂
  calc ‖v t₁ x₁ - v t₂ x₂‖
      ≤ ‖v t₁ x₁ - v t₁ x₂‖ + ‖v t₁ x₂ - v t₂ x₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_x * |x₁ - x₂| + C_t * |t₁ - t₂| ^ ((1 : ℝ) / 2) := add_le_add (h_space t₁ ht₁ x₁ x₂) htime
    _ ≤ (C_x + C_t + T) * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
        nlinarith [abs_nonneg (x₁ - x₂), rpow_nonneg (abs_nonneg (t₁ - t₂)) ((1 : ℝ) / 2)]

/-- Joint continuity of $v(t, x) = (P_t f)(x) + \int_0^t (P_{t-\tau} g(\tau, \cdot))(x)\,d\tau$
on $(0, T] \times \mathbb{R}$ (`\label{Paper02lem:heat_continuity_ell1}`). -/
theorem continuousOn_heat_duhamel_ell1 {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf_meas : StronglyMeasurable f) (hf_bdd : MemLp f ⊤ volume)
    {g : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hg_meas : StronglyMeasurable (Function.uncurry g))
    (hg_bdd : MemLp (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      heatSemigroup m p.1 f p.2 + ∫ τ in Icc (0 : ℝ) p.1, heatSemigroup m (p.1 - τ) (g τ) p.2)
      (Ioc (0 : ℝ) T ×ˢ univ) := by
  intro p₀ hp₀
  obtain ⟨C, hC, hhol⟩ := heat_holder_ell1 hm hT hf_meas hf_bdd hg_meas hg_bdd
    (δ := p₀.1 / 2) ⟨half_pos hp₀.1.1, by linarith [hp₀.1.1, hp₀.1.2]⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let η : ℝ := min (p₀.1 / 2) (min (ε / (2 * C)) ((ε / (2 * C)) ^ 2))
  refine ⟨η, lt_min (half_pos hp₀.1.1) (lt_min (by positivity) (by positivity)),
    fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist; rw [dist_eq_norm]
  refine (hhol p.1 ⟨by linarith [(abs_lt.mp (hdist.1.trans_le (min_le_left _ _))).1], hp.1.2⟩
    p₀.1 ⟨by linarith [hp₀.1.1], hp₀.1.2⟩ p.2 p₀.2).trans_lt ?_
  have hx_lt : |p.2 - p₀.2| < ε / (2 * C) :=
    hdist.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_lt : |p.1 - p₀.1| ^ ((1 : ℝ) / 2) < ε / (2 * C) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : 0 ≤ ε / (2 * C))]
    exact Real.sqrt_lt_sqrt (abs_nonneg _)
      (hdist.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  calc C * (|p.2 - p₀.2| + |p.1 - p₀.1| ^ ((1 : ℝ) / 2))
      < C * (ε / C) := mul_lt_mul_of_pos_left
        (by linarith [show ε / (2 * C) + ε / (2 * C) = ε / C by ring]) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-! ### 4. Local Lipschitz Continuity and $L_\infty$ Measurability of `reactionTerm` -/

private lemma polynomial_lipschitz_on_Icc (P : Polynomial ℝ) (A : ℝ) :
    ∃ K ≥ 0, ∀ a ∈ Icc (0 : ℝ) A, ∀ b ∈ Icc (0 : ℝ) A, |P.eval a - P.eval b| ≤ K * |a - b| := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ P.derivative.eval u) P.derivative.continuous.continuousOn
  refine ⟨max K 0, le_max_right K 0, fun a ha b hb ↦ ?_⟩
  have hmvt := (convex_Icc (0 : ℝ) A).norm_image_sub_le_of_norm_hasDerivWithin_le (C := max K 0)
    (fun u _ ↦ (Polynomial.hasDerivAt P u).hasDerivWithinAt)
    (fun u hu ↦ (hK u hu).trans (le_max_left _ _)) hb ha
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt

/-- Local Lipschitz continuity of `reactionTerm` on bounded subsets of $\ell_1^+$
(`\label{Paper02_lipschitz_continuity_reaction_term_PDE}`). -/
theorem reactionTerm_lipschitz_on_bounded {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {A : ℝ} (hA : 0 < A) :
    ∃ L > 0, ∀ z z' : ℓ¹(ℕ, ℝ), IsNonnegSeq z → IsNonnegSeq z' → ‖z‖ ≤ A → ‖z'‖ ≤ A →
      ‖reactionTerm s qPos qNeg μ z - reactionTerm s qPos qNeg μ z'‖ ≤ L * ‖z - z'‖ := by
  obtain ⟨Kp, hKp, hLipP⟩ := polynomial_lipschitz_on_Icc qPos A
  obtain ⟨Kn, hKn, hLipN⟩ := polynomial_lipschitz_on_Icc qNeg A
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ qPos.eval u) qPos.continuous.continuousOn
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ qNeg.eval u) qNeg.continuous.continuousOn
  let M : ℝ := max Bp 0 + max Bn 0 + A * (Kp + Kn) + A
  refine ⟨M, by positivity, fun z z' hz hz' hzA hz'A ↦ ?_⟩
  rw [norm_lp_one_eq_tsum_abs]
  have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have hz_nn : 0 ≤ ‖z‖ := hz.norm_eq_tsum ▸ tsum_nonneg hz
  have hqp : 0 ≤ qPos.eval ‖z‖ := hq.eval_nonneg_pos ‖z‖ hz_nn
  have hqn : 0 ≤ qNeg.eval ‖z‖ := hq.eval_nonneg_neg ‖z‖ hz_nn
  have hqpB : qPos.eval ‖z‖ ≤ max Bp 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBp ‖z‖ ⟨hz_nn, hzA⟩)).trans (le_max_left _ _)
  have hqnB : qNeg.eval ‖z‖ ≤ max Bn 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBn ‖z‖ ⟨hz_nn, hzA⟩)).trans (le_max_left _ _)
  have hPdiff := (hLipP ‖z‖ ⟨hz_nn, hzA⟩ ‖z'‖ ⟨norm_nonneg z', hz'A⟩).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z z') hKp)
  have hNdiff := (hLipN ‖z‖ ⟨hz_nn, hzA⟩ ‖z'‖ ⟨norm_nonneg z', hz'A⟩).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z z') hKn)
  have hconv_sum {a : ℕ → ℝ} (ha : Summable a) :
      Summable (fun k : ℕ ↦ (1 - μ) * a k + μ * (if 1 ≤ k then a (k - 1) else 0)) ∧
        (∑' k : ℕ, ((1 - μ) * a k + μ * (if 1 ≤ k then a (k - 1) else 0))) = ∑' k : ℕ, a k := by
    have hsh : Summable (fun k : ℕ ↦ if 1 ≤ k then a (k - 1) else 0) := by
      rw [← summable_nat_add_iff 1]; simpa using ha
    refine ⟨(ha.mul_left _).add (hsh.mul_left _), ?_⟩
    have hsp := hsh.sum_add_tsum_nat_add 1
    have h0 : (∑ k ∈ Finset.range 1, if 1 ≤ k then a (k - 1) else (0 : ℝ)) = 0 := by simp
    have h1 : (∑' k : ℕ, if 1 ≤ k + 1 then a (k + 1 - 1) else 0) = ∑' k : ℕ, a k :=
      tsum_congr fun _ ↦ by simp
    rw [Summable.tsum_add (ha.mul_left _) (hsh.mul_left _), tsum_mul_left, tsum_mul_left,
      show (∑' k : ℕ, if 1 ≤ k then a (k - 1) else 0) = ∑' k : ℕ, a k by linarith]; ring
  have hsum_d : Summable (fun k : ℕ ↦ |z k - z' k|) := by
    simpa [lp.coeFn_sub, Pi.sub_apply] using summable_abs_lp_one (z - z')
  have hsum_z' : Summable (fun k : ℕ ↦ z' k) := summable_lp_one z'
  let maj (k : ℕ) : ℝ :=
    qPos.eval ‖z‖ *
        ((1 - μ) * |z k - z' k| + μ * (if 1 ≤ k then |z (k - 1) - z' (k - 1)| else 0)) +
      qNeg.eval ‖z‖ * |z k - z' k| +
      |qPos.eval ‖z‖ - qPos.eval ‖z'‖| *
        ((1 - μ) * z' k + μ * (if 1 ≤ k then z' (k - 1) else 0)) +
      |qNeg.eval ‖z‖ - qNeg.eval ‖z'‖| * z' k
  have hmaj_s : Summable maj :=
    ((((hconv_sum hsum_d).1.mul_left _).add (hsum_d.mul_left _)).add
      ((hconv_sum hsum_z').1.mul_left _)).add (hsum_z'.mul_left _)
  have hcoord (k : ℕ) :
      |(reactionTerm s qPos qNeg μ z - reactionTerm s qPos qNeg μ z') k| ≤ maj k := by
    rw [lp.coeFn_sub, Pi.sub_apply, reactionTerm_apply hs, reactionTerm_apply hs,
      reactionTermCoord_def, reactionTermCoord_def]
    let Az : ℝ := s k * (1 - μ) * z k + (if 1 ≤ k then s (k - 1) * μ * z (k - 1) else 0)
    let Az' : ℝ := s k * (1 - μ) * z' k + (if 1 ≤ k then s (k - 1) * μ * z' (k - 1) else 0)
    change |(qPos.eval ‖z‖ * Az - qNeg.eval ‖z‖ * z k) -
      (qPos.eval ‖z'‖ * Az' - qNeg.eval ‖z'‖ * z' k)| ≤ _
    rw [show (qPos.eval ‖z‖ * Az - qNeg.eval ‖z‖ * z k) -
        (qPos.eval ‖z'‖ * Az' - qNeg.eval ‖z'‖ * z' k) =
        qPos.eval ‖z‖ * (Az - Az') + (qPos.eval ‖z‖ - qPos.eval ‖z'‖) * Az' -
          (qNeg.eval ‖z‖ * (z k - z' k) + (qNeg.eval ‖z‖ - qNeg.eval ‖z'‖) * z' k) by ring]
    have hAd : |Az - Az'| ≤ (1 - μ) * |z k - z' k| +
        μ * (if 1 ≤ k then |z (k - 1) - z' (k - 1)| else 0) := by
      rw [show Az - Az' = s k * (1 - μ) * (z k - z' k) +
          (if 1 ≤ k then s (k - 1) * μ * (z (k - 1) - z' (k - 1)) else 0) by
        dsimp [Az, Az']; split_ifs <;> ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (hs.nonneg k), abs_of_nonneg h1m]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one k) h1m)
          (abs_nonneg _)).trans_eq (by ring)
      · split_ifs with hk
        · rw [abs_mul, abs_mul, abs_of_nonneg (hs.nonneg _), abs_of_nonneg hμ.1]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one _) hμ.1)
            (abs_nonneg _)).trans_eq (by ring)
        · simp
    have hAz'_le : |Az'| ≤ (1 - μ) * z' k + μ * (if 1 ≤ k then z' (k - 1) else 0) := by
      have hsh_nn : 0 ≤ (if 1 ≤ k then s (k - 1) * μ * z' (k - 1) else 0) := by
        split_ifs; · exact mul_nonneg (mul_nonneg (hs.nonneg _) hμ.1) (hz' _)
        · exact le_rfl
      rw [abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hs.nonneg k) h1m) (hz' k)) hsh_nn)]
      refine add_le_add ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hs.le_one k) h1m) (hz' k)).trans_eq (by ring)) ?_
      split_ifs with hk
      · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.le_one _) hμ.1)
          (hz' _)).trans_eq (by ring)
      · simp
    have ht1 : |qPos.eval ‖z‖ * (Az - Az')| ≤ qPos.eval ‖z‖ *
        ((1 - μ) * |z k - z' k| + μ * (if 1 ≤ k then |z (k - 1) - z' (k - 1)| else 0)) := by
      rw [abs_mul, abs_of_nonneg hqp]; exact mul_le_mul_of_nonneg_left hAd hqp
    have ht2 : |(qPos.eval ‖z‖ - qPos.eval ‖z'‖) * Az'| ≤ |qPos.eval ‖z‖ - qPos.eval ‖z'‖| *
        ((1 - μ) * z' k + μ * (if 1 ≤ k then z' (k - 1) else 0)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAz'_le (abs_nonneg _)
    have ht3 : |qNeg.eval ‖z‖ * (z k - z' k)| = qNeg.eval ‖z‖ * |z k - z' k| := by
      rw [abs_mul, abs_of_nonneg hqn]
    have ht4 : |(qNeg.eval ‖z‖ - qNeg.eval ‖z'‖) * z' k| =
        |qNeg.eval ‖z‖ - qNeg.eval ‖z'‖| * z' k := by rw [abs_mul, abs_of_nonneg (hz' k)]
    dsimp only [maj]
    linarith [abs_sub (qPos.eval ‖z‖ * (Az - Az') + (qPos.eval ‖z‖ - qPos.eval ‖z'‖) * Az')
      (qNeg.eval ‖z‖ * (z k - z' k) + (qNeg.eval ‖z‖ - qNeg.eval ‖z'‖) * z' k),
      abs_add_le (qPos.eval ‖z‖ * (Az - Az')) ((qPos.eval ‖z‖ - qPos.eval ‖z'‖) * Az'),
      abs_add_le (qNeg.eval ‖z‖ * (z k - z' k)) ((qNeg.eval ‖z‖ - qNeg.eval ‖z'‖) * z' k)]
  have htsum_d : ∑' k : ℕ, |z k - z' k| = ‖z - z'‖ := (norm_lp_one_eq_tsum_abs (z - z')).symm
  calc (∑' k : ℕ, |(reactionTerm s qPos qNeg μ z - reactionTerm s qPos qNeg μ z') k|)
      ≤ ∑' k : ℕ, maj k := (summable_abs_lp_one _).tsum_le_tsum hcoord hmaj_s
    _ = (qPos.eval ‖z‖ + qNeg.eval ‖z‖) * ‖z - z'‖ +
          (|qPos.eval ‖z‖ - qPos.eval ‖z'‖| + |qNeg.eval ‖z‖ - qNeg.eval ‖z'‖|) * ‖z'‖ := by
        dsimp [maj]
        rw [Summable.tsum_add ((((hconv_sum hsum_d).1.mul_left _).add (hsum_d.mul_left _)).add
            ((hconv_sum hsum_z').1.mul_left _)) (hsum_z'.mul_left _),
          Summable.tsum_add (((hconv_sum hsum_d).1.mul_left _).add (hsum_d.mul_left _))
            ((hconv_sum hsum_z').1.mul_left _),
          Summable.tsum_add ((hconv_sum hsum_d).1.mul_left _) (hsum_d.mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
          (hconv_sum hsum_d).2, (hconv_sum hsum_z').2, htsum_d, ← hz'.norm_eq_tsum]; ring
    _ ≤ (max Bp 0 + max Bn 0) * ‖z - z'‖ + (Kp * ‖z - z'‖ + Kn * ‖z - z'‖) * A :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hqpB hqnB) (norm_nonneg _))
          (mul_le_mul (add_le_add hPdiff hNdiff) hz'A (norm_nonneg _) (by positivity))
    _ ≤ M * ‖z - z'‖ := by dsimp [M]; nlinarith [norm_nonneg (z - z')]

/-- Bochner measurability of $a \mapsto F(g(a))$ for Bochner measurable $g : \alpha \to \ell_1$. -/
theorem stronglyMeasurable_reactionTerm_comp {α : Type*} [MeasurableSpace α]
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    {g : α → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun a : α ↦ reactionTerm s qPos qNeg μ (g a)) := by
  rw [stronglyMeasurable_lp_one_iff]; intro k
  have hcoord (j : ℕ) : Measurable (fun a : α ↦ g a j) :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).continuous.comp_stronglyMeasurable hg).measurable
  rw [show (fun a : α ↦ reactionTerm s qPos qNeg μ (g a) k) = fun a ↦
      qPos.eval ‖g a‖ *
        (s k * (1 - μ) * g a k + if 1 ≤ k then s (k - 1) * μ * g a (k - 1) else 0) -
      qNeg.eval ‖g a‖ * g a k from
    funext fun a ↦ by simp [reactionTerm_apply hs, reactionTermCoord_def]]
  have hshift : Measurable (fun a : α ↦ if 1 ≤ k then s (k - 1) * μ * g a (k - 1) else 0) := by
    split_ifs; · exact measurable_const.mul (hcoord (k - 1))
    · exact measurable_const
  exact ((qPos.continuous.measurable.comp hg.norm.measurable).mul
    ((measurable_const.mul (hcoord k)).add hshift)).sub
    ((qNeg.continuous.measurable.comp hg.norm.measurable).mul (hcoord k))

/-- Essential boundedness $F \circ g \in L_\infty(\nu; \ell_1)$ for essentially bounded
non-negative $g : \alpha \to \ell_1$ (`\label{Paper02_trivial_estimate}`). -/
theorem memLp_top_reactionTerm_comp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {g : α → ℓ¹(ℕ, ℝ)} (hg : StronglyMeasurable g)
    (hnn : ∀ᵐ a ∂ν, IsNonnegSeq (g a)) (hbdd : MemLp g ⊤ ν) :
    MemLp (fun a : α ↦ reactionTerm s qPos qNeg μ (g a)) ⊤ ν := by
  let Mg : ℝ := (eLpNorm g ⊤ ν).toReal
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Mg)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ qPos.eval r) qPos.continuous.continuousOn
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Mg)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ qNeg.eval r) qNeg.continuous.continuousOn
  refine memLp_top_of_bound (stronglyMeasurable_reactionTerm_comp hs hg).aestronglyMeasurable
    ((max Bp 0 + max Bn 0) * Mg) ?_
  filter_upwards [hnn, ae_norm_le_eLpNorm_toReal hbdd] with a ha hga
  have hqp : qPos.eval ‖g a‖ ≤ max Bp 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBp ‖g a‖ ⟨norm_nonneg _, hga⟩)).trans
      (le_max_left _ _)
  have hqn : qNeg.eval ‖g a‖ ≤ max Bn 0 :=
    ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBn ‖g a‖ ⟨norm_nonneg _, hga⟩)).trans
      (le_max_left _ _)
  exact (norm_reactionTerm_le hs hq hμ ha).trans
    ((mul_comm _ _).trans_le (mul_le_mul (add_le_add hqp hqn) hga (norm_nonneg _) (by positivity)))

end Papers.arxiv_2607_12864
