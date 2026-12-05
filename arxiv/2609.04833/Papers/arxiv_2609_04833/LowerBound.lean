module
/- Source paper attribution (adapted work):
Authors: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
Title: Norm of the generalized Hilbert operator on weighted Bergman spaces.
Source: arXiv:2609.04833v1, https://arxiv.org/abs/2609.04833v1.
Copyright (c) 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed WITHOUT WARRANTY OF ANY KIND (CC BY 4.0 Section 5).
Modifications: Adapted and formalized in Lean 4 by Formal Papers; no endorsement by the original
authors is implied. -/

public import Papers.arxiv_2609_04833.Boundedness

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Sharp Norm Lower Bound for the Generalized Hilbert Operator $\mathcal{H}_b$ on $A_\alpha^p$

Formalizes the sharp norm lower bound
$\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \ge B\bigl(\frac{\alpha + 2}{p},\,
b + 1 - \frac{\alpha + 2}{p}\bigr)$ for all $-1 < \alpha$, $0 \le b$, $1 < p < \infty$, and
$\alpha + 2 < p(b + 1)$ (Theorem 3.2).

## Main declarations

* `Papers.«arxiv-2609.04833».differentiableOn_one_sub_cpow_neg`, `memLp_one_sub_cpow_neg`,
  `powerSubOne`, `powerSubOne_def`, `powerSubOne_apply_of_mem`, `powerSubOne_apply_of_notMem`:
  the holomorphic power family $f_s(z) = (1 - z)^{-s}$ in `Complex.DiskWeightedBergmanSpace p α`
  whenever $p s < \alpha + 2$.
* `Papers.«arxiv-2609.04833».genHilbertIntegral_powerSubOne`:
  exact Möbius-transformed integral representation
  $\mathcal{H}_b(f_s)(z) = (1 - z)^{-s} \int_0^1 u^{b - s} (1 - u z)^{s - 1}\,\mathrm{d}u$ for
  $z \in \mathbb{D}$.
* `Papers.«arxiv-2609.04833».beta_le_norm_genHilbertCLM`:
  sharp lower bound `ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) ≤
  ‖genHilbertCLM b p α hp hbp‖` for `-1 < α`, `0 ≤ b`, `1 < p`, and `α + 2 < p * (b + 1)`.

## Source correspondence

Formalizes Theorem 3.2 (lines 1051–1103: `\label{thm2}`) of
`GeneralizedhilbertOperators+20260802.tex`.

## Formalization notes

In the proof of Theorem 3.2 (line 1057), the source introduces the auxiliary parameter range
$1 < \gamma < \min\{\alpha + 2, p\}$ before letting $\gamma \to \alpha + 2$ via Stirling's formula,
which would prevent $\gamma \to \alpha + 2$ when $p \le \alpha + 2$. We establish Theorem 3.2 in
its full stated generality ($-1 < \alpha$, $0 \le b$, $1 < p$, $\alpha + 2 < p(b + 1)$) without
Stirling's formula by proving the exact identity
$\mathcal{H}_b((1 - z)^{-s}) = (1 - z)^{-s} \int_0^1 u^{b - s} (1 - u z)^{s - 1}\,\mathrm{d}u$
via the involutive Möbius substitution $t = \frac{1 - u}{1 - u x}$ on $(0, 1)$ and analytic
continuation to $\mathbb{D}$, then bounding the integral factor near $z = 1$ uniformly in
$s = \frac{\alpha + 2}{p} - \delta$ as $\delta \to 0^+$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Papers.arxiv_2609_04833

/-! ### 1. Elementary Power Bounds and the Power Family $(1 - z)^{-s}$ in $A_\alpha^p$ -/

section PowerFamily

private lemma p_pos_lb {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma alpha_add_one_pos_lb {α : ℝ} [Fact (-1 < α)] : 0 < α + 1 := by
  linarith [(Fact.out : -1 < α)]

private lemma rpow_le_max_of_mem_Icc {x lo hi : ℝ} (c : ℝ) (hlo : 0 < lo)
    (hx : x ∈ Icc lo hi) : x ^ c ≤ max (lo ^ c) (hi ^ c) := by
  rcases le_or_gt 0 c with hc | hc
  · exact (Real.rpow_le_rpow (hlo.le.trans hx.1) hx.2 hc).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo hx.1 hc.le).trans (le_max_left _ _)

private lemma one_sub_mem_slitPlane_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - w ∈ slitPlane :=
  Or.inl <| by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm w, mem_ball_zero_iff.mp hw]

private lemma one_sub_mul_mem_slitPlane {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (u : ℂ) * z ∈ slitPlane := by
  refine one_sub_mem_slitPlane_of_mem_ball ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hu0]
  exact (mul_le_of_le_one_left (norm_nonneg z) hu1).trans_lt (mem_ball_zero_iff.mp hz)

private lemma norm_one_sub_mul_mem_Icc {u R : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) (hR : R ≤ 1) :
    ‖1 - (u : ℂ) * z‖ ∈ Icc (1 - R) 2 := by
  have hmul : ‖(u : ℂ) * z‖ ≤ R := by
    rw [norm_mul, Complex.norm_of_nonneg hu0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu1).trans hz
  refine ⟨?_, ?_⟩
  · have htri := norm_sub_norm_le (1 : ℂ) ((u : ℂ) * z)
    rw [norm_one] at htri; linarith
  · have htri := norm_sub_le (1 : ℂ) ((u : ℂ) * z)
    rw [norm_one] at htri; linarith

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    ‖w ^ (c : ℂ)‖ = ‖w‖ ^ c := by
  rw [Complex.norm_cpow_of_ne_zero hw, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]

private lemma norm_one_sub_cpow_neg_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : ℝ) :
    ‖(1 - z) ^ (-(s : ℂ))‖ = ‖1 - z‖ ^ (-s) := by
  rw [← Complex.ofReal_neg]
  exact norm_cpow_ofReal_of_ne_zero (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)) (-s)

/-- Holomorphicity of $z \mapsto (1 - z)^{-s}$ on `ball (0 : ℂ) 1` for every real exponent `s`. -/
theorem differentiableOn_one_sub_cpow_neg (s : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-(s : ℂ))) (ball (0 : ℂ) 1) :=
  ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
    fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz

private lemma lintegral_norm_one_sub_rpow_lt_top {α t : ℝ}
    (ht1 : 1 < t) (ht2 : t < α + 2) :
    ∫⁻ z, ENNReal.ofReal (‖1 - z‖ ^ (-t)) ∂weightedDiskAreaMeasure α < ∞ := by
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hf_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖1 - z‖ ^ (-t))) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const (-t)).ennreal_ofReal
  rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hw_meas.aemeasurable hf_meas.aemeasurable,
    lintegral_diskAreaMeasure_eq_polar _ (hw_meas.mul hf_meas)]
  let C_t : ℝ := max (4 * Real.pi) (2 ^ (t / 2 + 1) * Real.pi / (t - 1))
  have hC_nn : 0 ≤ C_t := le_trans (by positivity [Real.pi_pos]) (le_max_left _ _)
  have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg zero_le_two α
  have hrad_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
            ENNReal.ofReal (‖1 - circleMap 0 r θ‖ ^ (-t)) ≤
        ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_t * (1 - r) ^ (α + 1 - t)) := by
    rintro r ⟨hr0, hr1⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hper : Function.Periodic (fun θ : ℝ ↦
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t)) (2 * Real.pi) := fun θ ↦ by
      dsimp only
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (-Real.pi)..Real.pi,
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t) := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) 0
      rwa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    have hcirc : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t)) ≤
        ENNReal.ofReal (C_t / (1 - r) ^ (t - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (((continuous_norm_one_sub_mul_exp_rpow hr0.le hr1).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift]
      exact ENNReal.ofReal_le_ofReal (norm_one_sub_mul_exp_rpow_le_explicit ht1 hr0.le hr1)
    have hθ_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) *
            ENNReal.ofReal (‖1 - circleMap 0 r θ‖ ^ (-t)) =
        ENNReal.ofReal ((1 - r ^ 2) ^ α) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-t)) := by
      rw [← lintegral_const_mul _
        ((continuous_norm_one_sub_mul_exp_rpow hr0.le hr1).measurable.ennreal_ofReal)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [norm_circleMap_zero, abs_of_pos hr0, circleMap_zero, mul_comm (θ : ℂ) Complex.I]
    have hr_le : r * (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α := by
      have h1rsq : (1 - r ^ 2) ^ α = (1 - r) ^ α * (1 + r) ^ α := by
        rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow h1r.le (by linarith)]
      have h1pr : (1 + r) ^ α ≤ max ((1 : ℝ) ^ α) ((2 : ℝ) ^ α) :=
        rpow_le_max_of_mem_Icc α zero_lt_one ⟨by linarith, by linarith⟩
      rw [Real.one_rpow] at h1pr
      exact (mul_le_mul hr1.le (h1rsq ▸ mul_le_mul_of_nonneg_left h1pr (Real.rpow_nonneg h1r.le _))
        (Real.rpow_nonneg (by nlinarith) _) zero_le_one).trans_eq (by ring)
    rw [hθ_eq, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le]
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal hr_le) hcirc bot_le bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg h1r.le,
      show max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α * (C_t * (1 - r) ^ (-(t - 1))) =
        max 1 ((2 : ℝ) ^ α) * C_t * ((1 - r) ^ α * (1 - r) ^ (-(t - 1))) by ring,
      ← Real.rpow_add h1r, show α + -(t - 1) = α + 1 - t by ring]
  have hint : IntegrableOn (fun r : ℝ ↦ max 1 ((2 : ℝ) ^ α) * C_t * (1 - r) ^ (α + 1 - t))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_one_sub_rpow_Ioo (by linarith : -1 < α + 1 - t)).const_mul _
  calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1, _
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C_t * (1 - r) ^ (α + 1 - t)) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hrad_bd) _
    _ = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal
          (∫ r in Ioo (0 : ℝ) 1, max 1 ((2 : ℝ) ^ α) * C_t * (1 - r) ^ (α + 1 - t)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono
          fun r hr ↦ by
            have h1r_nn : 0 ≤ (1 - r) ^ (α + 1 - t) :=
              Real.rpow_nonneg (sub_pos.mpr hr.2).le _
            positivity)]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Weighted Bergman $L^p(\mathrm{d}A_\alpha)$ integrability of $z \mapsto (1 - z)^{-s}$ when
`p * s < α + 2`. -/
theorem memLp_one_sub_cpow_neg {p α s : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hs : p * s < α + 2) :
    MemLp (fun z : ℂ ↦ (1 - z) ^ (-(s : ℂ))) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := p_pos_lb (p := p)
  have hα1 : 0 < α + 1 := alpha_add_one_pos_lb (α := α)
  let t : ℝ := max ((α + 3) / 2) ((p * s + (α + 2)) / 2)
  have ht1 : 1 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht2 : t < α + 2 := max_lt (by linarith) (by linarith)
  have hps_le : p * s ≤ t := le_trans (by linarith) (le_max_right _ _)
  have hdiff := differentiableOn_one_sub_cpow_neg s
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      hdiff.continuousOn), ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) ?_
  have hdom : ∫⁻ z, ‖(1 - z) ^ (-(s : ℂ))‖ₑ ^ p ∂weightedDiskAreaMeasure α ≤
      ENNReal.ofReal (2 ^ (t - p * s)) *
        ∫⁻ z, ENNReal.ofReal (‖1 - z‖ ^ (-t)) ∂weightedDiskAreaMeasure α := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (2 ^ (t - p * s))) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr
      (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz))
    have h1z_le2 : ‖1 - z‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) z
      rw [norm_one] at h; linarith [mem_ball_zero_iff.mp hz]
    have hdiv := Real.rpow_le_rpow_of_exponent_ge (div_pos h1z_pos two_pos)
      ((div_le_one two_pos).mpr h1z_le2) (by linarith : -t ≤ -(p * s))
    rw [Real.div_rpow h1z_pos.le zero_le_two, Real.div_rpow h1z_pos.le zero_le_two] at hdiv
    have hpt : ‖1 - z‖ ^ (-(p * s)) ≤ 2 ^ (t - p * s) * ‖1 - z‖ ^ (-t) := by
      have h2t : 0 < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos two_pos _
      have h2ps : 0 < (2 : ℝ) ^ (-(p * s)) := Real.rpow_pos_of_pos two_pos _
      have hm := (div_le_div_iff₀ h2ps h2t).mp hdiv
      calc ‖1 - z‖ ^ (-(p * s))
          ≤ ‖1 - z‖ ^ (-t) * (2 : ℝ) ^ (-(p * s)) / (2 : ℝ) ^ (-t) :=
            (le_div_iff₀ h2t).mpr hm
        _ = 2 ^ (t - p * s) * ‖1 - z‖ ^ (-t) := by
            rw [mul_div_assoc, ← Real.rpow_sub two_pos,
              show -(p * s) - -t = t - p * s by ring, mul_comm]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      norm_one_sub_cpow_neg_of_mem_ball hz, ← Real.rpow_mul (norm_nonneg _),
      show -s * p = -(p * s) by ring,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    exact ENNReal.ofReal_le_ofReal hpt
  exact (hdom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_norm_one_sub_rpow_lt_top ht1 ht2))).ne

/-- The holomorphic power family $f_s(z) = (1 - z)^{-s}$ in `DiskWeightedBergmanSpace p α` when
`p * s < α + 2` (extended by `0` outside `ball (0 : ℂ) 1`). -/
def powerSubOne (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ} (hs : p * s < α + 2) :
    DiskWeightedBergmanSpace p α :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (fun z ↦ (1 - z) ^ (-(s : ℂ)))
    (differentiableOn_one_sub_cpow_neg s) (memLp_one_sub_cpow_neg hs)

/-- Definitional expansion of `powerSubOne`. -/
theorem powerSubOne_def (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ} (hs : p * s < α + 2)
    (z : ℂ) :
    powerSubOne p α hs z = (ball (0 : ℂ) 1).indicator (fun w ↦ (1 - w) ^ (-(s : ℂ))) z := rfl

@[simp, grind =]
theorem powerSubOne_apply_of_mem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : p * s < α + 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    powerSubOne p α hs z = (1 - z) ^ (-(s : ℂ)) :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `ball (0 : ℂ) 1`, `powerSubOne` vanishes. -/
@[grind =]
theorem powerSubOne_apply_of_notMem (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℝ}
    (hs : p * s < α + 2) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    powerSubOne p α hs z = 0 :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

end PowerFamily

/-! ### 2. Exact Action of $\mathcal{H}_b$ on $(1 - z)^{-s}$ via Möbius Substitution -/

section ExactIdentity

private def auxKernel (b s : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ((u ^ (b - s) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ)

private lemma continuousOn_auxKernel_integrand_Ioc (b s : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (c : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ((u ^ (b - s) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ (c : ℂ))
      (Ioc (0 : ℝ) 1) :=
  (Complex.continuous_ofReal.continuousOn.comp
    (continuousOn_id.rpow_const fun _ (hu : _ ∈ Ioc (0 : ℝ) 1) ↦ Or.inl hu.1.ne')
      (mapsTo_univ _ _)).mul
    ((continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul
      continuousOn_const)).cpow_const fun _ (hu : _ ∈ Ioc (0 : ℝ) 1) ↦
        one_sub_mul_mem_slitPlane hu.1.le hu.2 hz)

private lemma intervalIntegrable_auxKernel_integrand {b s : ℝ} (hbs : -1 < b - s)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (c : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ ((u ^ (b - s) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ (c : ℂ))
      volume 0 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  let M : ℝ := max ((1 - ‖z‖) ^ c) (2 ^ c)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hbs)).const_mul M).mono'
    ((continuousOn_auxKernel_integrand_Ioc b s hz c).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hIcc := norm_one_sub_mul_mem_Icc hu.1.le hu.2 le_rfl hz1.le
  have hne : 1 - (u : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1z.trans_le hIcc.1)
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
    norm_cpow_ofReal_of_ne_zero hne, mul_comm]
  exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem_Icc c h1z hIcc)
    (Real.rpow_nonneg hu.1.le _)

private lemma differentiableOn_auxKernel {b s : ℝ} (hbs : -1 < b - s) :
    DifferentiableOn ℂ (auxKernel b s) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let R : ℝ := (‖z₀‖ + 1) / 2
  have hR_gt : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have h1R : 0 < 1 - R := sub_pos.mpr hR_lt
  let F : ℂ → ℝ → ℂ := fun z u ↦
    ((u ^ (b - s) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    ((u ^ (b - s) : ℝ) : ℂ) *
      (((s - 1 : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((s - 2 : ℝ) : ℂ) * -(u : ℂ))
  let C_R : ℝ := |s - 1| * max ((1 - R) ^ (s - 2)) (2 ^ (s - 2))
  have hs_nhds : ball (0 : ℂ) R ∈ 𝓝 z₀ :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR_gt)
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (F z) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_auxKernel_integrand_Ioc b s hz (s - 1)).aestronglyMeasurable
      measurableSet_Ioc
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    have hc : ContinuousOn (F' z₀) (Ioc (0 : ℝ) 1) := by
      refine ContinuousOn.congr ((continuousOn_auxKernel_integrand_Ioc b s hz₀ (s - 2)).mul
        ((continuousOn_const (c := ((s - 1 : ℝ) : ℂ))).mul
          Complex.continuous_ofReal.continuousOn.neg)) fun u _ ↦ ?_
      simp only [F', Pi.mul_apply, Pi.neg_apply]; ring
    exact hc.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ ball (0 : ℂ) R,
      ‖F' z u‖ ≤ C_R * u ^ (b - s) := by
    refine Eventually.of_forall fun u hu z hzR ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hzR' : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hzR).le
    have hIcc := norm_one_sub_mul_mem_Icc hu.1.le hu.2 hzR' hR_lt.le
    have hne : 1 - (u : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1R.trans_le hIcc.1)
    dsimp only [F', C_R]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg
      (Real.rpow_nonneg hu.1.le _), Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_of_nonneg hu.1.le, norm_cpow_ofReal_of_ne_zero hne]
    calc u ^ (b - s) * (|s - 1| * ‖1 - (u : ℂ) * z‖ ^ (s - 2) * u)
        ≤ u ^ (b - s) * (|s - 1| * max ((1 - R) ^ (s - 2)) (2 ^ (s - 2)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc (s - 2) h1R hIcc) (abs_nonneg _))
            hu.2 hu.1.le (mul_nonneg (abs_nonneg _)
              (le_trans (Real.rpow_nonneg h1R.le _) (le_max_left _ _))))
            (Real.rpow_nonneg hu.1.le _)
      _ = |s - 1| * max ((1 - R) ^ (s - 2)) (2 ^ (s - 2)) * u ^ (b - s) := by ring
  have h_diff : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 → ∀ z ∈ ball (0 : ℂ) R,
      HasDerivAt (fun w ↦ F w u) (F' z u) z := by
    refine Eventually.of_forall fun u hu z hzR ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hzB : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hR_lt.le hzR
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (u : ℂ) * w) (-(u : ℂ)) z := by
      simpa using (((hasDerivAt_id z).const_mul (u : ℂ)).const_sub (1 : ℂ))
    have hpow := (hlin.cpow_const (c := ((s - 1 : ℝ) : ℂ))
      (one_sub_mul_mem_slitPlane hu.1.le hu.2 hzB)).const_mul ((u ^ (b - s) : ℝ) : ℂ)
    refine hpow.congr_deriv ?_
    dsimp only [F']
    rw [show ((s - 1 : ℝ) : ℂ) - 1 = ((s - 2 : ℝ) : ℂ) by push_cast; ring]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (intervalIntegrable_auxKernel_integrand hbs hz₀ (s - 1)) hF'_meas h_bound
    ((intervalIntegral.intervalIntegrable_rpow' hbs).const_mul C_R)
    h_diff).2.differentiableAt.differentiableWithinAt

private lemma real_moebius_involution {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - u) / (1 - u * x) ∈ Ioo (0 : ℝ) 1 ∧
      (1 - (1 - u) / (1 - u * x)) / (1 - ((1 - u) / (1 - u * x)) * x) = u := by
  have hden : 0 < 1 - u * x := by nlinarith [hx.1, hx.2, hu.1, hu.2]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  refine ⟨⟨div_pos (sub_pos.mpr hu.2) hden,
    (div_lt_one hden).mpr (by nlinarith [hx.1, hx.2, hu.1])⟩, ?_⟩
  have hden2 : 1 - u * x - (1 - u) * x = 1 - x := by ring
  field_simp [hden.ne']
  rw [hden2]
  field_simp [h1x.ne']
  ring

private lemma genHilbertIntegral_powerSubOne_real {b p α s : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbs : -1 < b - s) (hs : p * s < α + 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    genHilbertIntegral b (powerSubOne p α hs) (x : ℂ) =
      (1 - (x : ℂ)) ^ (-(s : ℂ)) * auxKernel b s (x : ℂ) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hxB : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hx.1.le]; exact hx.2
  let φ : ℝ → ℝ := fun u ↦ (1 - u) / (1 - u * x)
  let φ' : ℝ → ℝ := fun u ↦ -(1 - x) / (1 - u * x) ^ 2
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' u) (Ioo 0 1) u := fun u hu ↦ by
    have hden : 1 - u * x ≠ 0 := (by nlinarith [hx.1, hx.2, hu.1, hu.2] : 0 < 1 - u * x).ne'
    have hd := ((hasDerivAt_id u).const_sub 1).div
      (((hasDerivAt_id u).mul_const x).const_sub 1) hden
    exact (hd.congr_deriv (by dsimp [φ']; ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 := (real_moebius_involution hx hu₁).2
    have h2 := (real_moebius_involution hx hu₂).2
    dsimp only [φ] at heq
    rw [heq] at h1; exact h1.symm.trans h2
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; exact (real_moebius_involution hx hu).1
    · intro ht; exact ⟨φ t, (real_moebius_involution hx ht).1, (real_moebius_involution hx ht).2⟩
  let g_t : ℝ → ℝ := fun t ↦ (1 - t) ^ (b - s) / (1 - t * x) ^ (b + 1)
  let g_u : ℝ → ℝ := fun u ↦ u ^ (b - s) * (1 - u * x) ^ (s - 1)
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hφ_deriv hφ_inj g_t
  rw [hφ_img] at hchg
  have hpt_chg : ∀ u ∈ Ioo (0 : ℝ) 1, |φ' u| • g_t (φ u) = (1 - x) ^ (-s) * g_u u := by
    intro u hu
    have hden : 0 < 1 - u * x := by nlinarith [hx.1, hx.2, hu.1, hu.2]
    have h1φ : 1 - φ u = u * (1 - x) / (1 - u * x) := by dsimp [φ]; field_simp [hden.ne']; ring
    have h1φx : 1 - φ u * x = (1 - x) / (1 - u * x) := by dsimp [φ]; field_simp [hden.ne']; ring
    have habs : |φ' u| = (1 - x) * (1 - u * x) ^ (-2 : ℝ) := by
      dsimp [φ']
      rw [neg_div, abs_neg, abs_of_pos (div_pos h1x (sq_pos_of_pos hden)), div_eq_mul_inv,
        ← Real.rpow_natCast (1 - u * x) 2, ← Real.rpow_neg hden.le]
      norm_num
    dsimp only [g_t, g_u]
    rw [smul_eq_mul, habs, h1φ, h1φx, Real.div_rpow (mul_nonneg hu.1.le h1x.le) hden.le,
      Real.mul_rpow hu.1.le h1x.le, Real.div_rpow h1x.le hden.le]
    have h_x_pow : (1 - x) * ((1 - x) ^ (b - s) / (1 - x) ^ (b + 1)) = (1 - x) ^ (-s) := by
      calc (1 - x) * ((1 - x) ^ (b - s) / (1 - x) ^ (b + 1))
          = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (b - s - (b + 1)) := by
            rw [Real.rpow_one, ← Real.rpow_sub h1x]
        _ = (1 - x) ^ (-s) := by rw [← Real.rpow_add h1x]; congr 1; ring
    have h_den_pow : (1 - u * x) ^ (-2 : ℝ) *
        ((1 - u * x) ^ (b + 1) / (1 - u * x) ^ (b - s)) = (1 - u * x) ^ (s - 1) := by
      rw [← Real.rpow_sub hden, ← Real.rpow_add hden]
      congr 1; ring
    calc (1 - x) * (1 - u * x) ^ (-2 : ℝ) *
          (u ^ (b - s) * (1 - x) ^ (b - s) / (1 - u * x) ^ (b - s) /
            ((1 - x) ^ (b + 1) / (1 - u * x) ^ (b + 1)))
        = ((1 - x) * ((1 - x) ^ (b - s) / (1 - x) ^ (b + 1))) *
            (u ^ (b - s) * ((1 - u * x) ^ (-2 : ℝ) *
              ((1 - u * x) ^ (b + 1) / (1 - u * x) ^ (b - s)))) := by
          field_simp [(Real.rpow_pos_of_pos hden _).ne', (Real.rpow_pos_of_pos h1x _).ne']
      _ = (1 - x) ^ (-s) * (u ^ (b - s) * (1 - u * x) ^ (s - 1)) := by rw [h_x_pow, h_den_pow]
  rw [setIntegral_congr_fun measurableSet_Ioo hpt_chg, integral_const_mul] at hchg
  have hint_t : IntegrableOn g_t (Ioo (0 : ℝ) 1) volume := by
    have hc : ContinuousOn g_t (Ioo (0 : ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr ht.2).ne').div
        ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl <| by
            dsimp; exact (by nlinarith [ht.1, ht.2, hx.1, hx.2] : 0 < 1 - t * x).ne')
        fun t ht ↦ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2, hx.1, hx.2]) _).ne'
    refine ((integrableOn_one_sub_rpow_Ioo hbs).const_mul
      (max ((1 - x) ^ (-(b + 1))) 1)).mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hden_Icc : 1 - t * x ∈ Icc (1 - x) 1 :=
      ⟨by nlinarith [ht.1, ht.2, hx.1], by nlinarith [ht.1, hx.1]⟩
    have hbd := rpow_le_max_of_mem_Icc (-(b + 1)) h1x hden_Icc
    rw [Real.one_rpow] at hbd
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
      (Real.rpow_nonneg (h1x.le.trans hden_Icc.1) _)), div_eq_mul_inv,
      ← Real.rpow_neg (h1x.le.trans hden_Icc.1), mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  have hint_u : IntegrableOn g_u (Ioo (0 : ℝ) 1) volume := by
    have hc : ContinuousOn g_u (Ioo (0 : ℝ) 1) :=
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl hu.1.ne').mul
        ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
          fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ Or.inl <| by
            dsimp; exact (by nlinarith [hu.1, hu.2, hx.1, hx.2] : 0 < 1 - u * x).ne')
    refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hbs)).const_mul
        (max ((1 - x) ^ (s - 1)) 1)).mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hden_Icc : 1 - u * x ∈ Icc (1 - x) 1 :=
      ⟨by nlinarith [hu.1, hu.2, hx.1], by nlinarith [hu.1, hx.1]⟩
    have hbd := rpow_le_max_of_mem_Icc (s - 1) h1x hden_Icc
    rw [Real.one_rpow] at hbd
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (h1x.le.trans hden_Icc.1) _)), mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hu.1.le _)
  have hLHS : genHilbertIntegral b (powerSubOne p α hs) (x : ℂ) =
      ((∫ t in Ioo (0 : ℝ) 1, g_t t : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_t
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [genHilbertIntegral_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1tx : 0 < 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
    have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
    dsimp only [g_t]
    rw [powerSubOne_apply_of_mem p α hs htB,
      show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      show 1 - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow h1t.le, ← Complex.ofReal_cpow h1tx.le,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Real.rpow_add h1t,
      show -s + b = b - s by ring]
  have hRHS : auxKernel b s (x : ℂ) = ((∫ u in Ioo (0 : ℝ) 1, g_u u : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_u
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [auxKernel, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1ux : 0 < 1 - u * x := by nlinarith [hu.1, hu.2, hx.1, hx.2]
    dsimp only [g_u]
    rw [show 1 - (u : ℂ) * (x : ℂ) = ((1 - u * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1ux.le, Complex.ofReal_mul]
  rw [hLHS, hchg, Complex.ofReal_mul, hRHS,
    show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_neg, Complex.ofReal_cpow h1x.le]

/-- Exact integral representation of $\mathcal{H}_b((1 - z)^{-s})$ on the open unit disc:
for `α + 2 < p * (b + 1)` and `p * s < α + 2`,
$\mathcal{H}_b(f_s)(z) = (1 - z)^{-s} \int_0^1 u^{b - s} (1 - u z)^{s - 1}\,\mathrm{d}u$ for all
`z ∈ ball (0 : ℂ) 1`. -/
theorem genHilbertIntegral_powerSubOne {b p α s : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hbp : α + 2 < p * (b + 1)) (hs : p * s < α + 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genHilbertIntegral b (powerSubOne p α hs) z =
      (1 - z) ^ (-(s : ℂ)) *
        ∫ u in (0 : ℝ)..1,
          ((u ^ (b - s) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) := by
  have hp0 : 0 < p := p_pos_lb (p := p)
  have hbs : -1 < b - s := by
    have hsb : s < b + 1 := lt_of_mul_lt_mul_left (hs.trans hbp) hp0.le
    linarith
  have hLHS_an : AnalyticOnNhd ℂ (genHilbertIntegral b (powerSubOne p α hs)) (ball (0 : ℂ) 1) :=
    (differentiableOn_genHilbertIntegral hbp (powerSubOne p α hs)).analyticOnNhd isOpen_ball
  have hRHS_an : AnalyticOnNhd ℂ (fun w ↦ (1 - w) ^ (-(s : ℂ)) * auxKernel b s w)
      (ball (0 : ℂ) 1) :=
    ((differentiableOn_one_sub_cpow_neg s).mul
      (differentiableOn_auxKernel hbs)).analyticOnNhd isOpen_ball
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  let xSeq : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 4)
  have hx_mem : ∀ n : ℕ, xSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [xSeq]; linarith [one_div_pos.mpr hn], by dsimp [xSeq]; linarith⟩
  have hseq_tendsto : Tendsto (fun n : ℕ ↦ (xSeq n : ℂ)) atTop (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ?_)
    · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have hr : Tendsto xSeq atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa [xSeq] using tendsto_const_nhds.add h0
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa [Function.comp_def, z₀] using hc
    · rw [mem_compl_singleton_iff]
      intro heq
      have hreal := Complex.ofReal_injective heq
      have hpos : 0 < 1 / ((n : ℝ) + 4) := one_div_pos.mpr (by positivity)
      dsimp only [xSeq] at hreal
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀,
      genHilbertIntegral b (powerSubOne p α hs) w =
        (1 - w) ^ (-(s : ℂ)) * auxKernel b s w :=
    hseq_tendsto.frequently ((Eventually.of_forall fun n ↦
      genHilbertIntegral_powerSubOne_real hbs hs (hx_mem n)).frequently)
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq hz

end ExactIdentity

/-! ### 3. Uniform Boundary Estimate for `auxKernel b s z` Near `z = 1` -/

section UniformBoundaryLimit

private lemma intervalIntegrable_beta_ofReal {b s : ℝ} (hs0 : 0 < s) (hsb : s < b + 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ ((u ^ (b - s) : ℝ) : ℂ) * (((1 - u) ^ (s - 1) : ℝ) : ℂ)) volume 0 1 := by
  have hii : IntervalIntegrable (fun u : ℝ ↦ u ^ (b - s) * (1 - u) ^ (s - 1)) volume 0 1 := by
    simpa [show b + 1 - s - 1 = b - s by ring] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (sub_pos.mpr hsb) hs0
        (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩)
  rw [intervalIntegrable_iff] at hii ⊢
  simpa [IntegrableOn, Complex.ofReal_mul] using Complex.ofRealCLM.integrable_comp hii

private lemma auxKernel_sub_beta_eq (b : ℝ) {s : ℝ} (hs0 : 0 < s) (hsb : s < b + 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    auxKernel b s z - (ProbabilityTheory.beta s (b + 1 - s) : ℂ) =
      ∫ u in (0 : ℝ)..1, ((u ^ (b - s) : ℝ) : ℂ) *
        ((1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) - (((1 - u) ^ (s - 1) : ℝ) : ℂ)) := by
  have hbs_pos : 0 < b + 1 - s := sub_pos.mpr hsb
  have hbs : -1 < b - s := by linarith
  have hbeta_real : ProbabilityTheory.beta s (b + 1 - s) =
      ∫ u in (0 : ℝ)..1, u ^ (b - s) * (1 - u) ^ (s - 1) := by
    rw [ProbabilityTheory.beta_comm, ← TauCeti.integral_rpow_mul_one_sub_rpow hbs_pos hs0]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show b + 1 - s - 1 = b - s by ring]
  have hbeta_c : (ProbabilityTheory.beta s (b + 1 - s) : ℂ) =
      ∫ u in (0 : ℝ)..1, ((u ^ (b - s) : ℝ) : ℂ) * (((1 - u) ^ (s - 1) : ℝ) : ℂ) := by
    rw [hbeta_real, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Complex.ofReal_mul]
  rw [auxKernel, hbeta_c, ← intervalIntegral.integral_sub
    (intervalIntegrable_auxKernel_integrand hbs hz (s - 1))
    (intervalIntegrable_beta_ofReal hs0 hsb)]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [mul_sub]

private lemma norm_auxKernel_diff_le_dom {b a s : ℝ}
    (hs_mem : s ∈ Icc (a / 2) a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖((u ^ (b - s) : ℝ) : ℂ) *
        ((1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) - (((1 - u) ^ (s - 1) : ℝ) : ℂ))‖ ≤
      2 * (u ^ (b - a) * (1 - u) ^ (a / 2 - 1) + 2 ^ a * u ^ (b - a)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hu_pow : u ^ (b - s) ≤ u ^ (b - a) :=
    Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2.le (by linarith [hs_mem.2])
  have h1u_pow : (1 - u) ^ (s - 1) ≤ (1 - u) ^ (a / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_ge h1u (by linarith [hu.1]) (by linarith [hs_mem.1])
  have h2_pow : (2 : ℝ) ^ (s - 1) ≤ 2 ^ a :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hs_mem.2])
  have hIcc : ‖1 - (u : ℂ) * z‖ ∈ Icc (1 - u) 2 := by
    refine ⟨?_, ?_⟩
    · have hmul : ‖(u : ℂ) * z‖ ≤ u := by
        rw [norm_mul, Complex.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_right hu.1.le (mem_ball_zero_iff.mp hz).le
      have htri := norm_sub_norm_le (1 : ℂ) ((u : ℂ) * z)
      rw [norm_one] at htri; linarith
    · exact (norm_one_sub_mul_mem_Icc hu.1.le hu.2.le (mem_ball_zero_iff.mp hz).le le_rfl).2
  have hne : 1 - (u : ℂ) * z ≠ 0 := norm_pos_iff.mp (h1u.trans_le hIcc.1)
  have hterm1 : ‖(1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ)‖ ≤ (1 - u) ^ (a / 2 - 1) + 2 ^ a := by
    rw [norm_cpow_ofReal_of_ne_zero hne]
    calc ‖1 - (u : ℂ) * z‖ ^ (s - 1)
        ≤ max ((1 - u) ^ (s - 1)) (2 ^ (s - 1)) := rpow_le_max_of_mem_Icc (s - 1) h1u hIcc
      _ ≤ max ((1 - u) ^ (a / 2 - 1)) (2 ^ a) := max_le_max h1u_pow h2_pow
      _ ≤ (1 - u) ^ (a / 2 - 1) + 2 ^ a :=
          max_le (le_add_of_nonneg_right (by positivity))
            (le_add_of_nonneg_left (Real.rpow_nonneg h1u.le _))
  have hterm2 : ‖(((1 - u) ^ (s - 1) : ℝ) : ℂ)‖ ≤ (1 - u) ^ (a / 2 - 1) + 2 ^ a := by
    rw [Complex.norm_of_nonneg (Real.rpow_nonneg h1u.le _)]
    exact h1u_pow.trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
  calc u ^ (b - s) * ‖(1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) - (((1 - u) ^ (s - 1) : ℝ) : ℂ)‖
      ≤ u ^ (b - a) * (2 * ((1 - u) ^ (a / 2 - 1) + 2 ^ a)) :=
        mul_le_mul hu_pow ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
          (Real.rpow_nonneg hu.1.le _)
    _ = 2 * (u ^ (b - a) * (1 - u) ^ (a / 2 - 1) + 2 ^ a * u ^ (b - a)) := by ring

private lemma norm_cpow_sub_ofReal_le_on_Ioc {a s η u : ℝ} (ha0 : 0 < a)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hs_mem : s ∈ Icc (a / 2) a)
    (hu : u ∈ Ioc (0 : ℝ) (1 - η)) {z : ℂ} (hz1 : ‖z - 1‖ ≤ η / 2) :
    ‖(1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) - (((1 - u) ^ (s - 1) : ℝ) : ℂ)‖ ≤
      (a + 1) * max ((η / 2) ^ (a / 2 - 2)) (2 ^ a) * ‖z - 1‖ := by
  have h1u_ge : η ≤ 1 - u := by linarith [hu.2]
  have hη2 : 0 < η / 2 := half_pos hη.1
  let B := closedBall ((1 - u : ℝ) : ℂ) (η / 2)
  let M_η : ℝ := (a + 1) * max ((η / 2) ^ (a / 2 - 2)) (2 ^ a)
  have hdiff_B : ∀ w ∈ B, DifferentiableAt ℂ (fun ξ : ℂ ↦ ξ ^ ((s - 1 : ℝ) : ℂ)) w := by
    intro w hw
    have hw_dist : ‖w - ((1 - u : ℝ) : ℂ)‖ ≤ η / 2 := mem_closedBall_iff_norm.mp hw
    have hw_re : 0 < w.re := by
      have hre := Complex.abs_re_le_norm (w - ((1 - u : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      linarith [(abs_le.mp (hre.trans hw_dist)).1]
    exact (differentiableAt_id.cpow_const (Or.inl hw_re))
  have hderiv_B : ∀ w ∈ B,
      ‖deriv (fun ξ : ℂ ↦ ξ ^ ((s - 1 : ℝ) : ℂ)) w‖ ≤ M_η := by
    intro w hw
    have hw_dist : ‖w - ((1 - u : ℝ) : ℂ)‖ ≤ η / 2 := mem_closedBall_iff_norm.mp hw
    have hw_re : η / 2 ≤ w.re := by
      have hre := Complex.abs_re_le_norm (w - ((1 - u : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      linarith [(abs_le.mp (hre.trans hw_dist)).1]
    have hw_lo : η / 2 ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    have hw_hi : ‖w‖ ≤ 2 := by
      have htri := norm_add_le (w - ((1 - u : ℝ) : ℂ)) ((1 - u : ℝ) : ℂ)
      rw [sub_add_cancel, Complex.norm_of_nonneg (by linarith [hη.1] : 0 ≤ 1 - u)] at htri
      linarith [hu.1, hη.2]
    have hd := (Complex.hasStrictDerivAt_cpow_const (c := ((s - 1 : ℝ) : ℂ))
      (Or.inl (hη2.trans_le hw_re))).hasDerivAt.deriv
    rw [hd, show ((s - 1 : ℝ) : ℂ) - 1 = ((s - 2 : ℝ) : ℂ) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      norm_cpow_ofReal_of_ne_zero (norm_pos_iff.mp (hη2.trans_le hw_lo))]
    have hs1_abs : |s - 1| ≤ a + 1 :=
      abs_le.mpr ⟨by linarith [hs_mem.1, ha0], by linarith [hs_mem.2]⟩
    have hw_pow : ‖w‖ ^ (s - 2) ≤ max ((η / 2) ^ (a / 2 - 2)) (2 ^ a) :=
      (rpow_le_max_of_mem_Icc (s - 2) hη2 ⟨hw_lo, hw_hi⟩).trans (max_le_max
        (Real.rpow_le_rpow_of_exponent_ge hη2 (by linarith [hη.2]) (by linarith [hs_mem.1]))
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hs_mem.2])))
    exact mul_le_mul hs1_abs hw_pow (Real.rpow_nonneg (norm_nonneg w) _) (by linarith)
  have hx_mem : ((1 - u : ℝ) : ℂ) ∈ B := mem_closedBall_self hη2.le
  have hy_mem : 1 - (u : ℂ) * z ∈ B := by
    rw [mem_closedBall_iff_norm,
      show 1 - (u : ℂ) * z - ((1 - u : ℝ) : ℂ) = -(u : ℂ) * (z - 1) by push_cast; ring,
      norm_mul, norm_neg, Complex.norm_of_nonneg hu.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.2, hη.1])).trans hz1
  have hmvt := (convex_closedBall ((1 - u : ℝ) : ℂ) (η / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff_B hderiv_B hx_mem hy_mem
  have hM_nn : 0 ≤ M_η := mul_nonneg (by linarith)
    (le_trans (Real.rpow_nonneg hη2.le _) (le_max_left _ _))
  rw [← Complex.ofReal_cpow (by linarith [hη.1] : 0 ≤ 1 - u),
    show 1 - (u : ℂ) * z - ((1 - u : ℝ) : ℂ) = -(u : ℂ) * (z - 1) by push_cast; ring,
    norm_mul, norm_neg, Complex.norm_of_nonneg hu.1.le] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.2, hη.1])) hM_nn)

private lemma exists_radius_auxKernel_sub_beta_le {b a : ℝ} (ha0 : 0 < a) (hab : a < b + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ ∈ Ioo (0 : ℝ) 1, ∀ {s : ℝ}, s ∈ Icc (a / 2) a →
      ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ∈ ball (1 : ℂ) r₁ →
        ‖auxKernel b s z - (ProbabilityTheory.beta s (b + 1 - s) : ℂ)‖ ≤ ε := by
  have hba_pos : 0 < b + 1 - a := sub_pos.mpr hab
  have hba : -1 < b - a := by linarith
  let C_u : ℝ := max ((1 / 2 : ℝ) ^ (b - a)) 1
  let tailBound : ℝ → ℝ := fun η ↦ 2 * C_u * (|η| ^ (a / 2) / (a / 2) + 2 ^ a * η)
  have htail_cont : ContinuousAt tailBound 0 :=
    (continuous_const.mul (((continuous_abs.rpow_const fun _ ↦
      Or.inr (half_pos ha0).le).div_const _).add (continuous_const.mul continuous_id))).continuousAt
  have htail_zero : tailBound 0 = 0 := by
    dsimp [tailBound]
    rw [abs_zero, Real.zero_rpow (half_pos ha0).ne', zero_div, mul_zero, add_zero, mul_zero]
  obtain ⟨η, hη_lt, hη_mem⟩ :=
    (((htail_cont.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (htail_zero ▸ half_pos hε))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h1η_pos : 0 < 1 - η := by linarith [hη_mem.2]
  let M_η : ℝ := (a + 1) * max ((η / 2) ^ (a / 2 - 2)) (2 ^ a)
  have hM_nn : 0 ≤ M_η := mul_nonneg (by linarith)
    (le_trans (by positivity : (0 : ℝ) ≤ 2 ^ a) (le_max_right _ _))
  let L_η : ℝ := M_η / (b + 1 - a) + 1
  have hL_pos : 0 < L_η := by dsimp [L_η]; positivity
  let r₁ : ℝ := min (η / 2) (ε / (4 * L_η))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hη_mem.1) (div_pos hε (by positivity))
  have hr₁_lt1 : r₁ < 1 := (min_le_left _ _).trans_lt (by linarith [hη_mem.2])
  refine ⟨r₁, ⟨hr₁_pos, hr₁_lt1⟩, fun {s} hs_mem {z} hz hz1 ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ha0) hs_mem.1
  have hsb : s < b + 1 := hs_mem.2.trans_lt hab
  have hbs : -1 < b - s := by linarith
  have hz1_norm : ‖z - 1‖ < r₁ := by simpa [dist_eq_norm] using mem_ball.mp hz1
  let diff : ℝ → ℂ := fun u ↦ ((u ^ (b - s) : ℝ) : ℂ) *
    ((1 - (u : ℂ) * z) ^ ((s - 1 : ℝ) : ℂ) - (((1 - u) ^ (s - 1) : ℝ) : ℂ))
  have hii_diff : IntervalIntegrable diff volume 0 1 :=
    ((intervalIntegrable_auxKernel_integrand hbs hz (s - 1)).sub
      (intervalIntegrable_beta_ofReal hs0 hsb)).congr fun u _ ↦ (mul_sub _ _ _).symm
  have hii_left := hii_diff.mono_set (by
    rw [uIcc_of_le h1η_pos.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by linarith [hη_mem.1]))
  have hii_right := hii_diff.mono_set (by
    rw [uIcc_of_le (by linarith [hη_mem.1] : 1 - η ≤ 1), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left h1η_pos.le)
  have hleft_bd : ‖∫ u in (0 : ℝ)..(1 - η), diff u‖ ≤ ε / 2 := by
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le h1η_pos.le
      (f := diff) (g := fun u ↦ (M_η * ‖z - 1‖) * u ^ (b - a))
      (Eventually.of_forall fun u hu ↦ by
        have hu_pow : u ^ (b - s) ≤ u ^ (b - a) :=
          Real.rpow_le_rpow_of_exponent_ge hu.1 (by linarith [hu.2, hη_mem.1])
            (by linarith [hs_mem.2])
        have hlip := norm_cpow_sub_ofReal_le_on_Ioc ha0 hη_mem hs_mem hu
          (hz1_norm.le.trans (min_le_left _ _))
        dsimp only [diff]
        rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
        exact (mul_le_mul hu_pow hlip (norm_nonneg _) (Real.rpow_nonneg hu.1.le _)).trans_eq
          (mul_comm _ _))
      ((intervalIntegral.intervalIntegrable_rpow' hba).const_mul _)
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hba),
      show b - a + 1 = b + 1 - a by ring, Real.zero_rpow hba_pos.ne', sub_zero] at hnorm_le
    have hpow_le1 : (1 - η) ^ (b + 1 - a) ≤ 1 :=
      Real.rpow_le_one h1η_pos.le (by linarith [hη_mem.1]) hba_pos.le
    have hL_le : M_η * (1 / (b + 1 - a)) ≤ L_η := by dsimp [L_η]; rw [mul_one_div]; linarith
    calc ‖∫ u in (0 : ℝ)..(1 - η), diff u‖
        ≤ M_η * ‖z - 1‖ * ((1 - η) ^ (b + 1 - a) / (b + 1 - a)) := hnorm_le
      _ ≤ M_η * ‖z - 1‖ * (1 / (b + 1 - a)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le1 hba_pos.le)
            (mul_nonneg hM_nn (norm_nonneg _))
      _ = M_η * (1 / (b + 1 - a)) * ‖z - 1‖ := by ring
      _ ≤ L_η * (ε / (4 * L_η)) :=
          (mul_le_mul hL_le hz1_norm.le (norm_nonneg _) hL_pos.le).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le)
      _ = ε / 4 := by field_simp [hL_pos.ne']
      _ ≤ ε / 2 := by linarith
  have hright_bd : ‖∫ u in (1 - η)..1, diff u‖ ≤ ε / 2 := by
    have hae_ne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
    have h1_ii : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (a / 2 - 1)) volume (1 - η) 1 := by
      have hc := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := η)
        (by linarith [half_pos ha0] : -1 < a / 2 - 1)).comp_sub_left 1).symm
      simpa [sub_zero] using hc
    have hii_tail : IntervalIntegrable
        (fun u : ℝ ↦ 2 * C_u * ((1 - u) ^ (a / 2 - 1) + 2 ^ a)) volume (1 - η) 1 :=
      (h1_ii.add (intervalIntegrable_const (c := (2 : ℝ) ^ a))).const_mul (2 * C_u)
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
      (by linarith [hη_mem.1] : 1 - η ≤ 1)
      (hae_ne1.mono fun u hu_ne1 hu_mem ↦ by
        have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨h1η_pos.trans hu_mem.1, lt_of_le_of_ne hu_mem.2 hu_ne1⟩
        have hu_pow : u ^ (b - a) ≤ C_u := by
          have h := rpow_le_max_of_mem_Icc (b - a) (by norm_num : (0 : ℝ) < 1 / 2)
            ⟨by linarith [hη_mem.2, hu_mem.1], hu_mem.2⟩
          rwa [Real.one_rpow] at h
        refine (norm_auxKernel_diff_le_dom (b := b) (a := a) hs_mem hz hu_Ioo).trans ?_
        have h1u_nn : 0 ≤ (1 - u) ^ (a / 2 - 1) := Real.rpow_nonneg (sub_nonneg.mpr hu_mem.2) _
        have h2a_nn : 0 ≤ (2 : ℝ) ^ a := by positivity
        nlinarith)
      hii_tail
    have heval_tail : ∫ u in (1 - η)..1, 2 * C_u * ((1 - u) ^ (a / 2 - 1) + 2 ^ a) =
        tailBound η := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add h1_ii (intervalIntegrable_const (c := (2 : ℝ) ^ a)),
        intervalIntegral.integral_const, smul_eq_mul]
      have hc := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (a / 2 - 1)) 1
        (a := 1 - η) (b := 1)
      simp only [sub_self, sub_sub_cancel] at hc
      rw [hc, integral_rpow (Or.inl (by linarith [half_pos ha0])),
        show a / 2 - 1 + 1 = a / 2 by ring, Real.zero_rpow (half_pos ha0).ne', sub_zero]
      dsimp [tailBound]
      rw [abs_of_pos hη_mem.1]; ring
    rw [heval_tail] at hnorm_le
    exact hnorm_le.trans hη_lt.le
  rw [auxKernel_sub_beta_eq b hs0 hsb hz]
  change ‖∫ u in (0 : ℝ)..1, diff u‖ ≤ ε
  rw [← intervalIntegral.integral_add_adjacent_intervals hii_left hii_right]
  exact (norm_add_le _ _).trans (by linarith)

end UniformBoundaryLimit

/-! ### 4. Divergence of $\|f_\delta\|_{A_\alpha^p}$ and Proof of Theorem 3.2 -/

section MainLowerBound

private lemma norm_one_sub_circleMap_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 - r) :
    ‖1 - circleMap 0 r θ‖ ≤ 2 * (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdecomp : 1 - circleMap 0 r θ =
      ((1 - r : ℝ) : ℂ) - (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [circleMap_zero, mul_comm (θ : ℂ) Complex.I]; push_cast; ring
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ θ := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rwa [Real.norm_of_nonneg hθ0] at h
  rw [hdecomp]
  calc ‖((1 - r : ℝ) : ℂ) - (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1)‖
      ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1)‖ :=
        norm_sub_le _ _
    _ = (1 - r) + r * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
        rw [Complex.norm_of_nonneg h1r.le, norm_mul, Complex.norm_of_nonneg hr0.le]
    _ ≤ (1 - r) + 1 * (1 - r) := by
        have : r * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 1 * (1 - r) :=
          mul_le_mul hr1.le (hexp.trans hθ1) (norm_nonneg _) zero_le_one
        linarith
    _ = 2 * (1 - r) := by ring

private lemma circleAverage_powerSubOne_ge {p α s r : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hs0 : 0 ≤ s) (hs : p * s < α + 2) (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * (1 - r) ^ (1 - p * s) ≤
      Real.circleAverage (fun z ↦ ‖powerSubOne p α hs z‖ ^ p) 0 r := by
  have hp0 : 0 < p := p_pos_lb (p := p)
  have hps_nn : 0 ≤ p * s := mul_nonneg hp0.le hs0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_lt : 1 - r ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let f := powerSubOne p α hs
  let gθ : ℝ → ℝ := fun θ ↦ ‖f (circleMap 0 r θ)‖ ^ p
  have hgθ_cont : Continuous gθ := by
    have hc : Continuous (fun θ : ℝ ↦ ‖1 - circleMap 0 r θ‖ ^ (-s)) := by
      refine Continuous.rpow_const ((continuous_const.sub (continuous_circleMap 0 r)).norm)
        fun θ ↦ Or.inl ?_
      have hcm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
      exact (norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hcm))).ne'
    refine (hc.rpow_const fun _ ↦ Or.inr hp0.le).congr fun θ ↦ ?_
    have hcm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
    dsimp only [gθ, f]
    rw [powerSubOne_apply_of_mem p α hs hcm, norm_one_sub_cpow_neg_of_mem_ball hcm]
  have hint_θ : (1 - r) * (2 * (1 - r)) ^ (-(p * s)) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), gθ θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := 1 - r) (c := 2 * Real.pi)
      (hgθ_cont.intervalIntegrable _ _) (hgθ_cont.intervalIntegrable _ _)
    have hrem_nn : 0 ≤ ∫ θ in (1 - r)..(2 * Real.pi), gθ θ :=
      intervalIntegral.integral_nonneg h1r_lt fun θ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsub_lb : ∫ θ in (0 : ℝ)..(1 - r), (2 * (1 - r)) ^ (-(p * s)) ≤
        ∫ θ in (0 : ℝ)..(1 - r), gθ θ := by
      refine intervalIntegral.integral_mono_on h1r.le (intervalIntegrable_const (μ := volume))
        (hgθ_cont.intervalIntegrable _ _) fun θ hθ ↦ ?_
      have hcm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
      have hcm_pos : 0 < ‖1 - circleMap 0 r θ‖ :=
        norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hcm))
      dsimp only [gθ, f]
      rw [powerSubOne_apply_of_mem p α hs hcm, norm_one_sub_cpow_neg_of_mem_ball hcm,
        ← Real.rpow_mul (norm_nonneg _), show -s * p = -(p * s) by ring]
      exact Real.rpow_le_rpow_of_nonpos hcm_pos
        (norm_one_sub_circleMap_le hr0 hr1 hθ.1 hθ.2) (neg_nonpos.mpr hps_nn)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub_lb
    linarith
  rw [Real.circleAverage_def, smul_eq_mul]
  have h2pow : (2 : ℝ) ^ (-(α + 2)) ≤ 2 ^ (-(p * s)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc (2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * (1 - r) ^ (1 - p * s)
      ≤ (2 * Real.pi)⁻¹ * 2 ^ (-(p * s)) * (1 - r) ^ (1 - p * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow (by positivity))
          (Real.rpow_nonneg h1r.le _)
    _ = (2 * Real.pi)⁻¹ * ((1 - r) * (2 * (1 - r)) ^ (-(p * s))) := by
        rw [Real.mul_rpow zero_le_two h1r.le,
          show (1 - r) * (2 ^ (-(p * s)) * (1 - r) ^ (-(p * s))) =
            2 ^ (-(p * s)) * ((1 - r) ^ (1 : ℝ) * (1 - r) ^ (-(p * s))) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_add h1r, show 1 + -(p * s) = 1 - p * s by ring]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), gθ θ :=
        mul_le_mul_of_nonneg_left hint_θ (by positivity)

private lemma powerSubOne_norm_rpow_ge {p α δ : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hδ0 : 0 < δ) (hδ_hi : p * δ ≤ 1) (hs0 : 0 ≤ (α + 2) / p - δ)
    (hs : p * ((α + 2) / p - δ) < α + 2) :
    ((2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * min 1 ((2 : ℝ) ^ α) / (2 * p)) * δ⁻¹ ≤
      ‖powerSubOne p α hs‖ ^ p := by
  have hp0 : 0 < p := p_pos_lb (p := p)
  let s : ℝ := (α + 2) / p - δ
  let f := powerSubOne p α hs
  have hps_eq : p * s = α + 2 - p * δ := by dsimp [s]; field_simp [hp0.ne']
  let c_α : ℝ := (2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * min 1 ((2 : ℝ) ^ α)
  have hc_pos : 0 < c_α := by
    have hmin_pos : 0 < min 1 ((2 : ℝ) ^ α) := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
    dsimp [c_α]; positivity [Real.pi_pos]
  have hcircle_lb : ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      c_α * (1 - r) ^ (p * δ - 1) ≤
        2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
    rintro r ⟨hr_half, hr1⟩
    have hr0 : 0 < r := by linarith
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have havg_lb := circleAverage_powerSubOne_ge hs0 hs hr0 hr1
    have hwt_lb : min 1 ((2 : ℝ) ^ α) * (1 - r) ^ α ≤ 2 * r * (1 - r ^ 2) ^ α := by
      have h1pr : min 1 ((2 : ℝ) ^ α) ≤ (1 + r) ^ α := by
        rcases le_or_gt 0 α with hα0 | hα0
        · exact (min_le_left _ _).trans
            (by simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one (by linarith) hα0)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hα0.le)
      have h1rsq : (1 - r ^ 2) ^ α = (1 - r) ^ α * (1 + r) ^ α := by
        rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, Real.mul_rpow h1r.le (by linarith)]
      calc min 1 ((2 : ℝ) ^ α) * (1 - r) ^ α
          = 1 * ((1 - r) ^ α * min 1 ((2 : ℝ) ^ α)) := by ring
        _ ≤ (2 * r) * ((1 - r) ^ α * (1 + r) ^ α) :=
            mul_le_mul (by linarith)
              (mul_le_mul_of_nonneg_left h1pr (Real.rpow_nonneg h1r.le _))
              (mul_nonneg (Real.rpow_nonneg h1r.le _)
                (le_min zero_le_one (Real.rpow_nonneg zero_le_two _)))
              (by linarith)
        _ = 2 * r * (1 - r ^ 2) ^ α := by rw [h1rsq]
    calc c_α * (1 - r) ^ (p * δ - 1)
        = (min 1 ((2 : ℝ) ^ α) * (1 - r) ^ α) *
            ((2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * (1 - r) ^ (1 - p * s)) := by
          dsimp [c_α]
          have hexp : (1 - r) ^ α * (1 - r) ^ (1 - p * s) = (1 - r) ^ (p * δ - 1) := by
            rw [← Real.rpow_add h1r, show α + (1 - p * s) = p * δ - 1 by linarith [hps_eq]]
          rw [← hexp]; ring
      _ ≤ (2 * r * (1 - r ^ 2) ^ α) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
          mul_le_mul hwt_lb havg_lb
            (mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (Real.rpow_nonneg h1r.le _))
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by nlinarith) _))
  have hrad_int := integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow
  have hrad_sub : ∫ r in Ioo (1 / 2 : ℝ) 1,
        2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      ∫ r in Ioo (0 : ℝ) 1,
        2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r := by
    refine setIntegral_mono_set hrad_int ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      (Eventually.of_forall fun r hr ↦ Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2) hr)
    exact mul_nonneg (mul_nonneg (by linarith [hr.1])
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _))
      (Real.circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hlow_int : IntegrableOn (fun r : ℝ ↦ c_α * (1 - r) ^ (p * δ - 1))
      (Ioo (1 / 2 : ℝ) 1) volume :=
    ((integrableOn_one_sub_rpow_Ioo (by linarith [mul_pos hp0 hδ0] : -1 < p * δ - 1)).mono_set
      (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2))).const_mul c_α
  have hmono_half : ∫ r in Ioo (1 / 2 : ℝ) 1, c_α * (1 - r) ^ (p * δ - 1) ≤
      ∫ r in Ioo (1 / 2 : ℝ) 1,
        2 * r * (1 - r ^ 2) ^ α * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r :=
    setIntegral_mono_on hlow_int
      (hrad_int.mono_set (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      measurableSet_Ioo hcircle_lb
  have heval_half : ∫ r in Ioo (1 / 2 : ℝ) 1, c_α * (1 - r) ^ (p * δ - 1) =
      c_α * ((1 / 2 : ℝ) ^ (p * δ) / (p * δ)) := by
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (p * δ - 1)) 1
      (a := (1 / 2 : ℝ)) (b := 1)
    simp only [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
    rw [hc, integral_rpow (Or.inl (by linarith [mul_pos hp0 hδ0])),
      show p * δ - 1 + 1 = p * δ by ring, Real.zero_rpow (mul_pos hp0 hδ0).ne', sub_zero]
  have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (p * δ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hδ_hi
    rwa [Real.rpow_one] at h
  rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral,
    integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow]
  calc (c_α / (2 * p)) * δ⁻¹
      = c_α * ((1 / 2 : ℝ) / (p * δ)) := by field_simp [hp0.ne', hδ0.ne']
    _ ≤ c_α * ((1 / 2 : ℝ) ^ (p * δ) / (p * δ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hhalf_ge (mul_pos hp0 hδ0).le) hc_pos.le
    _ = ∫ r in Ioo (1 / 2 : ℝ) 1, c_α * (1 - r) ^ (p * δ - 1) := heval_half.symm
    _ ≤ _ := hmono_half.trans hrad_sub

private lemma setIntegral_compl_ball_powerSubOne_le {p α s r₁ : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hs0 : 0 ≤ s) (hs : p * s < α + 2) :
    ∫ z in (ball (1 : ℂ) r₁)ᶜ, ‖powerSubOne p α hs z‖ ^ p ∂weightedDiskAreaMeasure α ≤
      (α + 1)⁻¹ * r₁ ^ (-(α + 2)) := by
  have hp0 : 0 < p := p_pos_lb (p := p)
  have hps_nn : 0 ≤ p * s := mul_nonneg hp0.le hs0
  have hpt : ∀ᵐ z ∂(weightedDiskAreaMeasure α).restrict (ball (1 : ℂ) r₁)ᶜ,
      ‖powerSubOne p α hs z‖ ^ p ≤ r₁ ^ (-(α + 2)) := by
    filter_upwards [ae_restrict_of_ae (ae_mem_ball_weightedDiskAreaMeasure α),
      ae_restrict_mem isOpen_ball.measurableSet.compl] with z hz hz_out
    have hdist : r₁ ≤ ‖1 - z‖ := by
      have h : r₁ ≤ dist z 1 := not_lt.mp (mem_ball.not.mp hz_out)
      rwa [dist_eq_norm, norm_sub_rev] at h
    rw [powerSubOne_apply_of_mem p α hs hz, norm_one_sub_cpow_neg_of_mem_ball hz,
      ← Real.rpow_mul (norm_nonneg _), show -s * p = -(p * s) by ring]
    exact (Real.rpow_le_rpow_of_nonpos hr₁.1 hdist (neg_nonpos.mpr hps_nn)).trans
      (Real.rpow_le_rpow_of_exponent_ge hr₁.1 hr₁.2.le (by linarith))
  calc ∫ z in (ball (1 : ℂ) r₁)ᶜ, ‖powerSubOne p α hs z‖ ^ p ∂weightedDiskAreaMeasure α
      ≤ ∫ _z in (ball (1 : ℂ) r₁)ᶜ, r₁ ^ (-(α + 2)) ∂weightedDiskAreaMeasure α :=
        integral_mono_ae (powerSubOne p α hs).integrable_norm_rpow.integrableOn
          (integrableOn_const (by exact measure_ne_top _ _)) hpt
    _ ≤ ∫ _z, r₁ ^ (-(α + 2)) ∂weightedDiskAreaMeasure α :=
        setIntegral_le_integral (integrable_const _)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg hr₁.1.le _)
    _ = (α + 1)⁻¹ * r₁ ^ (-(α + 2)) := by
        rw [integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]

private lemma continuousAt_beta_sub {b a : ℝ} (hb1 : 0 < b + 1) (ha : 0 < a)
    (hba : 0 < b + 1 - a) :
    ContinuousAt (fun s : ℝ ↦ ProbabilityTheory.beta s (b + 1 - s)) a := by
  have h1 : ContinuousAt Real.Gamma a :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h2 : ContinuousAt (fun s : ℝ ↦ Real.Gamma (b + 1 - s)) a :=
    (Real.differentiableAt_Gamma fun m ↦
      by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt
  have hcongr : (fun s : ℝ ↦ ProbabilityTheory.beta s (b + 1 - s)) =
      fun s : ℝ ↦ Real.Gamma s * Real.Gamma (b + 1 - s) / Real.Gamma (b + 1) := by
    ext s; rw [ProbabilityTheory.beta, add_sub_cancel]
  rw [hcongr]
  exact (h1.mul h2).div continuousAt_const (Real.Gamma_pos_of_pos hb1).ne'

/-- Sharp operator-norm lower bound for `genHilbertCLM`:
for `-1 < α`, `0 ≤ b`, `1 < p`, and `α + 2 < p * (b + 1)`,
$\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} \ge B\bigl(\frac{\alpha + 2}{p},\,
b + 1 - \frac{\alpha + 2}{p}\bigr)$. -/
theorem beta_le_norm_genHilbertCLM (b p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hb : 0 ≤ b) (hp : 1 < p) (hbp : α + 2 < p * (b + 1)) :
    ProbabilityTheory.beta ((α + 2) / p) (b + 1 - (α + 2) / p) ≤
      ‖genHilbertCLM b p α hp hbp‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1 : 0 < α + 1 := alpha_add_one_pos_lb (α := α)
  have hb1 : 0 < b + 1 := add_pos_of_nonneg_of_pos hb zero_lt_one
  let a : ℝ := (α + 2) / p
  have ha0 : 0 < a := div_pos (by linarith) hp0
  have hab : a < b + 1 := (div_lt_iff₀ hp0).mpr (by linarith)
  let B₀ : ℝ := ProbabilityTheory.beta a (b + 1 - a)
  let T := genHilbertCLM b p α hp hbp
  change B₀ ≤ ‖T‖
  refine le_of_forall_pos_le_add fun η_tol hη_tol ↦ ?_
  let ε : ℝ := η_tol / 2
  have hε : 0 < ε := half_pos hη_tol
  by_cases hB_small : B₀ - 2 * ε ≤ 0
  · linarith [norm_nonneg T, show 2 * ε = η_tol by dsimp [ε]; ring]
  push Not at hB_small
  have hBε_pos : 0 < B₀ - ε := by linarith
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := exists_radius_auxKernel_sub_beta_le ha0 hab (half_pos hε)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_beta_sub hb1 ha0 (sub_pos.mpr hab))
      (ε / 2) (half_pos hε)
  let c₁ : ℝ := (2 * Real.pi)⁻¹ * 2 ^ (-(α + 2)) * min 1 ((2 : ℝ) ^ α) / (2 * p)
  have hc₁_pos : 0 < c₁ := by
    have hmin_pos : 0 < min 1 ((2 : ℝ) ^ α) := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
    dsimp [c₁]; positivity [Real.pi_pos]
  let C_out : ℝ := (α + 1)⁻¹ * r₁ ^ (-(α + 2))
  let q_ratio : ℝ := 1 - ((B₀ - 2 * ε) / (B₀ - ε)) ^ p
  have hq_pos : 0 < q_ratio := by
    have hpow_lt1 : ((B₀ - 2 * ε) / (B₀ - ε)) ^ p < 1 :=
      Real.rpow_lt_one (div_nonneg hB_small.le hBε_pos.le)
        ((div_lt_one hBε_pos).mpr (by linarith)) hp0
    dsimp [q_ratio]; linarith
  let δ₂ : ℝ := c₁ * q_ratio / (C_out + 1)
  have hC_out_nn : 0 ≤ C_out := mul_nonneg (inv_nonneg.mpr hα1.le) (Real.rpow_nonneg hr₁.1.le _)
  have hδ₂_pos : 0 < δ₂ := div_pos (mul_pos hc₁_pos hq_pos) (by linarith)
  let δ : ℝ := min (min (a / 2) (1 / p)) (min (δ₁ / 2) (δ₂ / 2))
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos ha0) (one_div_pos.mpr hp0))
    (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_a2 : δ ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_1p : δ ≤ 1 / p := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
    (half_lt_self hδ₁_pos))
  have hδ_lt_δ₂ : δ < δ₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
    (half_lt_self hδ₂_pos))
  let s : ℝ := a - δ
  have hs_mem : s ∈ Icc (a / 2) a := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hs0 : 0 ≤ s := by linarith [hs_mem.1]
  have hps_lt : p * s < α + 2 := by
    have hpa : p * a = α + 2 := by dsimp [a]; field_simp [hp0.ne']
    nlinarith [mul_pos hp0 hδ0]
  let f := powerSubOne p α hps_lt
  have hpδ_le1 : p * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ_1p hp0.le).trans_eq (mul_one_div_cancel hp0.ne')
  have hf_norm_lb : c₁ * δ⁻¹ ≤ ‖f‖ ^ p := powerSubOne_norm_rpow_ge hδ0 hpδ_le1 hs0 hps_lt
  have hf_norm_pos : 0 < ‖f‖ ^ p := (mul_pos hc₁_pos (inv_pos.mpr hδ0)).trans_le hf_norm_lb
  have hbeta_close : B₀ - ε / 2 ≤ ProbabilityTheory.beta s (b + 1 - s) := by
    have hd := hδ₁_bd (by
      rw [Real.dist_eq, show s - a = -δ by dsimp [s]; ring, abs_neg, abs_of_pos hδ0]
      exact hδ_lt_δ₁)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hS_pt : ∀ᵐ z ∂(weightedDiskAreaMeasure α).restrict (ball (1 : ℂ) r₁),
      (B₀ - ε) ^ p * ‖f z‖ ^ p ≤ ‖T f z‖ ^ p := by
    filter_upwards [ae_restrict_of_ae (ae_mem_ball_weightedDiskAreaMeasure α),
      ae_restrict_mem isOpen_ball.measurableSet] with z hz hz1
    have hK_lb : B₀ - ε ≤ ‖auxKernel b s z‖ := by
      have htri := norm_sub_norm_le (ProbabilityTheory.beta s (b + 1 - s) : ℂ) (auxKernel b s z)
      rw [norm_sub_rev (ProbabilityTheory.beta s (b + 1 - s) : ℂ),
        Complex.norm_of_nonneg (ProbabilityTheory.beta_pos
          (lt_of_lt_of_le (half_pos ha0) hs_mem.1) (sub_pos.mpr (hs_mem.2.trans_lt hab))).le]
        at htri
      linarith [hr₁_bd hs_mem hz hz1]
    have hTf_eq : T f z = f z * auxKernel b s z := by
      dsimp only [T, f]
      rw [genHilbertCLM_apply_of_mem hp hbp _ hz, genHilbertIntegral_powerSubOne hbp hps_lt hz,
        powerSubOne_apply_of_mem p α hps_lt hz]; rfl
    rw [hTf_eq, mul_comm (f z), norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hBε_pos.le hK_lb hp0.le)
      (Real.rpow_nonneg (norm_nonneg (f z)) p)
  have hS_int : (B₀ - ε) ^ p * ∫ z in ball (1 : ℂ) r₁, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α ≤
      ‖T‖ ^ p * ‖f‖ ^ p := by
    calc (B₀ - ε) ^ p * ∫ z in ball (1 : ℂ) r₁, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α
        = ∫ z in ball (1 : ℂ) r₁, (B₀ - ε) ^ p * ‖f z‖ ^ p ∂weightedDiskAreaMeasure α :=
          (integral_const_mul ((B₀ - ε) ^ p) (fun z : ℂ ↦ ‖f z‖ ^ p)).symm
      _ ≤ ∫ z in ball (1 : ℂ) r₁, ‖T f z‖ ^ p ∂weightedDiskAreaMeasure α :=
          integral_mono_ae (f.integrable_norm_rpow.integrableOn.const_mul _)
            (T f).integrable_norm_rpow.integrableOn hS_pt
      _ ≤ ∫ z, ‖T f z‖ ^ p ∂weightedDiskAreaMeasure α :=
          setIntegral_le_integral (T f).integrable_norm_rpow
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖T f‖ ^ p := (DiskWeightedBergmanSpace.norm_rpow_eq_integral (T f)).symm
      _ ≤ (‖T‖ * ‖f‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm f) hp0.le
      _ = ‖T‖ ^ p * ‖f‖ ^ p := Real.mul_rpow (norm_nonneg T) (norm_nonneg f)
  have hS_ge : ‖f‖ ^ p - C_out ≤ ∫ z in ball (1 : ℂ) r₁, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α := by
    have hsp := integral_add_compl (s := ball (1 : ℂ) r₁) isOpen_ball.measurableSet
      f.integrable_norm_rpow
    rw [← DiskWeightedBergmanSpace.norm_rpow_eq_integral f] at hsp
    linarith [setIntegral_compl_ball_powerSubOne_le hr₁ hs0 hps_lt]
  have hratio_small : C_out / ‖f‖ ^ p ≤ q_ratio := by
    have hδ_inv : (C_out + 1) / (c₁ * q_ratio) < δ⁻¹ := by
      rw [lt_inv_comm₀ (div_pos (by linarith) (mul_pos hc₁_pos hq_pos)) hδ0, inv_div]
      exact hδ_lt_δ₂
    have hnorm_gt : C_out / q_ratio < ‖f‖ ^ p := by
      calc C_out / q_ratio
          ≤ (C_out + 1) / q_ratio := div_le_div_of_nonneg_right (by linarith) hq_pos.le
        _ = c₁ * ((C_out + 1) / (c₁ * q_ratio)) := by field_simp [hc₁_pos.ne']
        _ < c₁ * δ⁻¹ := mul_lt_mul_of_pos_left hδ_inv hc₁_pos
        _ ≤ ‖f‖ ^ p := hf_norm_lb
    exact (div_le_iff₀ hf_norm_pos).mpr
      (((div_le_iff₀ hq_pos).mp hnorm_gt.le).trans_eq (mul_comm _ _))
  have hTp_ge : (B₀ - 2 * ε) ^ p ≤ ‖T‖ ^ p := by
    have hq_le : ((B₀ - 2 * ε) / (B₀ - ε)) ^ p ≤ 1 - C_out / ‖f‖ ^ p := by
      dsimp [q_ratio] at hratio_small; linarith
    calc (B₀ - 2 * ε) ^ p
        = (B₀ - ε) ^ p * ((B₀ - 2 * ε) / (B₀ - ε)) ^ p := by
          rw [Real.div_rpow hB_small.le hBε_pos.le, mul_div_cancel₀ _
            (Real.rpow_pos_of_pos hBε_pos _).ne']
      _ ≤ (B₀ - ε) ^ p * (1 - C_out / ‖f‖ ^ p) :=
          mul_le_mul_of_nonneg_left hq_le (Real.rpow_nonneg hBε_pos.le _)
      _ = (B₀ - ε) ^ p * (‖f‖ ^ p - C_out) / ‖f‖ ^ p := by field_simp [hf_norm_pos.ne']
      _ ≤ ((B₀ - ε) ^ p * ∫ z in ball (1 : ℂ) r₁, ‖f z‖ ^ p ∂weightedDiskAreaMeasure α) /
            ‖f‖ ^ p :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hS_ge (Real.rpow_nonneg hBε_pos.le _)) hf_norm_pos.le
      _ ≤ ‖T‖ ^ p * ‖f‖ ^ p / ‖f‖ ^ p := div_le_div_of_nonneg_right hS_int hf_norm_pos.le
      _ = ‖T‖ ^ p := mul_div_cancel_right₀ _ hf_norm_pos.ne'
  have hT_ge : B₀ - 2 * ε ≤ ‖T‖ :=
    (Real.rpow_le_rpow_iff hB_small.le (norm_nonneg T) hp0).mp hTp_ge
  linarith [show 2 * ε = η_tol by dsimp [ε]; ring]

end MainLowerBound

end Papers.arxiv_2609_04833

end
