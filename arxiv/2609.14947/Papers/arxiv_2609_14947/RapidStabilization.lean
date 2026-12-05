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

public import Papers.arxiv_2609_14947.AbelTransmutation
public import Papers.arxiv_2609_14947.ClosedLoopSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rapid Stabilization Theorem and Smooth Closed-Loop PDE Characterization

Completes the formalization of Theorem 1 (`\label{thm:rapid}`, `\eqref{eq:rapidfb}`,
`\eqref{eq:ratedecay}`) for Krstic, *The Heavy Chain PDE: Rapid Stabilization by Backstepping*
(`arXiv:2609.14947v1`), connecting the conjugated semigroup generator `closedLoopGen` on
`ChainStateSpace c₀ hc₀` to the smooth heavy-chain boundary value problem with feedback law
\eqref{eq:rapidfb}.

## Main declarations

- `closedLoopGen_smooth_iff`, `closedLoopGen_smooth_apply`,
  `closedLoopGen_smooth_integral_gains`: smooth PDE characterization of `D(closedLoopGen)` and
  its action `(u, v) ↦ (v, (x u_x)_x)` under the free-end vanishing tension condition
  $\lim_{x\to 0^+} x u_x(x) = 0$ and the trolley rapid feedback law \eqref{eq:rapidfb} (in both
  the Riemann functional form `rapidFeedbackLaw` and the distributed-gain form
  `gainVelTrue`/`gainStrainTrue`).
- `isClassicalSolution_targetWaveGen_of_closedLoop`: mapping of classical closed-loop
  solutions to the exponentially rescaled conservative spring target `targetWaveGen`.
- `isMildSolution_closedLoop_tendsto_zero`, `norm_sq_eq_normc0_closedLoop_decay`: convergence
  to rest as $t \to \infty$ and exponential decay in the explicit \eqref{eq:normc0} energy norm.
- `rapid_stabilization`: unified Theorem 1 (`thm:rapid`) bundling kernel well-posedness, bounded
  invertibility, plant-to-target transformation and smooth feedback equivalence, mild and
  classical Cauchy well-posedness, and exponential decay \eqref{eq:ratedecay}.

## Source correspondence

- `\label{thm:rapid}`, `\label{eq:rapidfb}`, `\label{eq:ratedecay}`, `\label{eq:normc0}`:
  `closedLoopGen_smooth_iff`, `closedLoopGen_smooth_apply`, `closedLoopGen_smooth_integral_gains`,
  `isClassicalSolution_targetWaveGen_of_closedLoop`, `norm_sq_eq_normc0_closedLoop_decay`,
  `rapid_stabilization`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.14947/Kernels.lean` for `\label{eq:Egron}` and
`Papers/arxiv-2609.14947/KernelGains.lean` for `\label{eq:gain1}`--`\label{eq:gain2}`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Private Bridge Helpers: Pointwise vs. $L^2$ Backstepping and Coordinate Calculus -/

private lemma ae_mem_Ioo_μ01_rapid : ∀ᵐ x ∂μ01, x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private lemma ae_mem_Ioo_μ02_rapid : ∀ᵐ xh ∂μ02, xh ∈ Set.Ioo (0 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Ioo

private lemma isFiniteMeasure_μ02_rapid : IsFiniteMeasure μ02 :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private lemma integrable_volterra_kernel_slice (K : ℝ → ℝ → ℝ)
    (hK_cont : ContDiffOn ℝ 1 (Function.uncurry K) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hK_bd : ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |K xh yh| ≤ C * √(yh / xh))
    (f : L2Riemann) {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    IntegrableOn (fun yh ↦ K xh yh * (f : ℝ → ℝ) yh) (Set.Ioo (0 : ℝ) xh) volume := by
  obtain ⟨C, hCpos, hC⟩ := hK_bd
  have := isFiniteMeasure_μ02_rapid
  have hf_full : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 2) volume :=
    (Lp.memLp f).integrable one_le_two
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) xh) volume :=
    hf_full.mono_set (Set.Ioo_subset_Ioo_right hxh.2.le)
  have hK_slice : ContinuousOn (K xh) (Set.Ioo (0 : ℝ) xh) :=
    hK_cont.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun yh hyh ↦ ⟨hxh.1, hyh.1⟩
  refine (hf_int.norm.const_mul C).mono' ?_ ?_
  · exact (hK_slice.aestronglyMeasurable measurableSet_Ioo).mul hf_int.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
    have hsq : √(yh / xh) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ((div_le_one hxh.1).mpr hyh.2.le)
    have hK_le : |K xh yh| ≤ C :=
      (hC xh yh hxh.1 hxh.2.le hyh.1.le hyh.2.le).trans
        ((mul_le_mul_of_nonneg_left hsq hCpos.le).trans_eq (mul_one C))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)

private lemma backstepTransform_ae_eq_pointwise (lam : ℝ) {p : L2RiemannPair} {Φ : ℝ → ℝ × ℝ}
    (hp1 : (p.fst : ℝ → ℝ) =ᵐ[μ02] fun y ↦ (Φ y).1)
    (hp2 : (p.snd : ℝ → ℝ) =ᵐ[μ02] fun y ↦ (Φ y).2) :
    ((backstepTransform lam p).fst : ℝ → ℝ) =ᵐ[μ02]
        (fun xh ↦ (backstepTransformPointwise lam Φ xh).1) ∧
      ((backstepTransform lam p).snd : ℝ → ℝ) =ᵐ[μ02]
        (fun xh ↦ (backstepTransformPointwise lam Φ xh).2) := by
  obtain ⟨C, hCpos, hC⟩ := kernel_abs_le_sqrt lam
  have hcd := kernel_contDiffOn lam
  have hbd_le (K g₁ g₂ g₃ : ℝ → ℝ → ℝ)
      (heq : ∀ x y, |K x y| + |g₁ x y| + |g₂ x y| + |g₃ x y| =
        |kernelXX lam x y| + |kernelXY lam x y| + |kernelYX lam x y| + |kernelYY lam x y|) :
      ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
        |K xh yh| ≤ C * √(yh / xh) :=
    ⟨C, hCpos, fun x y hx1 hx2 hy1 hy2 ↦ by
      linarith [hC x y hx1 hx2 hy1 hy2, heq x y, abs_nonneg (g₁ x y), abs_nonneg (g₂ x y),
        abs_nonneg (g₃ x y)]⟩
  have hpair (K₁ K₂ : ℝ → ℝ → ℝ)
      (hK₁ : ContDiffOn ℝ 1 (Function.uncurry K₁) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (hK₂ : ContDiffOn ℝ 1 (Function.uncurry K₂) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (hb₁ : ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
        |K₁ xh yh| ≤ C * √(yh / xh))
      (hb₂ : ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
        |K₂ xh yh| ≤ C * √(yh / xh))
      {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
      (∫ yh in Set.Ioo 0 xh, K₁ xh yh * p.fst yh) +
          (∫ yh in Set.Ioo 0 xh, K₂ xh yh * p.snd yh) =
        ∫ yh in (0 : ℝ)..xh, K₁ xh yh * (Φ yh).1 + K₂ xh yh * (Φ yh).2 := by
    have hi₁ := integrable_volterra_kernel_slice K₁ hK₁ hb₁ p.fst hxh
    have hi₂ := integrable_volterra_kernel_slice K₂ hK₂ hb₂ p.snd hxh
    have hae₁ : (fun yh ↦ K₁ xh yh * p.fst yh) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) xh)]
        fun yh ↦ K₁ xh yh * (Φ yh).1 :=
      Eventually.mono (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hxh.2.le) le_rfl)
        hp1) fun _ h ↦ by dsimp only; rw [h]
    have hae₂ : (fun yh ↦ K₂ xh yh * p.snd yh) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) xh)]
        fun yh ↦ K₂ xh yh * (Φ yh).2 :=
      Eventually.mono (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hxh.2.le) le_rfl)
        hp2) fun _ h ↦ by dsimp only; rw [h]
    have hj₁ : IntegrableOn (fun yh ↦ K₁ xh yh * (Φ yh).1) (Set.Ioo (0 : ℝ) xh) volume :=
      hi₁.congr_fun_ae hae₁
    have hj₂ : IntegrableOn (fun yh ↦ K₂ xh yh * (Φ yh).2) (Set.Ioo (0 : ℝ) xh) volume :=
      hi₂.congr_fun_ae hae₂
    rw [integral_congr_ae hae₁, integral_congr_ae hae₂, ← integral_add hj₁ hj₂,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxh.1.le]
  rw [backstepTransform_apply, expMultCLM_apply, backstepVolterraCLM_apply]
  constructor
  · filter_upwards [expScalarMultCLM_ae_eq lam
        (p.fst - (volterraOpXX lam p.fst + volterraOpXY lam p.snd)),
      Lp.coeFn_sub p.fst (volterraOpXX lam p.fst + volterraOpXY lam p.snd),
      Lp.coeFn_add (volterraOpXX lam p.fst) (volterraOpXY lam p.snd),
      volterraOpXX_ae_eq lam p.fst, volterraOpXY_ae_eq lam p.snd, hp1,
      ae_mem_Ioo_μ02_rapid] with xh he hs ha hv1 hv2 h1 hxh
    change ((expScalarMultCLM lam (p.fst - (volterraOpXX lam p.fst + volterraOpXY lam p.snd)) :
      L2Riemann) : ℝ → ℝ) xh = _
    rw [he, hs, Pi.sub_apply, ha, Pi.add_apply, hv1, hv2, h1, backstepTransformPointwise_def]
    dsimp only
    rw [hpair (kernelXX lam) (kernelXY lam) hcd.1 hcd.2.1
      (hbd_le (kernelXX lam) (kernelXY lam) (kernelYX lam) (kernelYY lam) fun _ _ ↦ rfl)
      (hbd_le (kernelXY lam) (kernelXX lam) (kernelYX lam) (kernelYY lam) fun _ _ ↦ by abel)
      hxh]
  · filter_upwards [expScalarMultCLM_ae_eq (-lam)
        (p.snd - (volterraOpYX lam p.fst + volterraOpYY lam p.snd)),
      Lp.coeFn_sub p.snd (volterraOpYX lam p.fst + volterraOpYY lam p.snd),
      Lp.coeFn_add (volterraOpYX lam p.fst) (volterraOpYY lam p.snd),
      volterraOpYX_ae_eq lam p.fst, volterraOpYY_ae_eq lam p.snd, hp2,
      ae_mem_Ioo_μ02_rapid] with xh he hs ha hv1 hv2 h2 hxh
    change ((expScalarMultCLM (-lam) (p.snd - (volterraOpYX lam p.fst + volterraOpYY lam p.snd)) :
      L2Riemann) : ℝ → ℝ) xh = _
    rw [he, hs, Pi.sub_apply, ha, Pi.add_apply, hv1, hv2, h2, backstepTransformPointwise_def]
    dsimp only
    rw [hpair (kernelYX lam) (kernelYY lam) hcd.2.2.1 hcd.2.2.2
      (hbd_le (kernelYX lam) (kernelXX lam) (kernelXY lam) (kernelYY lam) fun _ _ ↦ by abel)
      (hbd_le (kernelYY lam) (kernelXX lam) (kernelXY lam) (kernelYX lam) fun _ _ ↦ by abel)
      hxh]

private lemma riemannL2Equiv_comp_ae_eq_pointwise {f g : L2Chain} {F G : ℝ → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[μ01] F) (hg : (g : ℝ → ℝ) =ᵐ[μ01] G) :
    ((riemannL2Equiv (WithLp.toLp 2 (f, g))).fst : ℝ → ℝ) =ᵐ[μ02]
        (fun xh ↦ (riemannFromVelStrain (fun y ↦ F (xFromXh y)) (fun y ↦ G (xFromXh y)) xh).1) ∧
      ((riemannL2Equiv (WithLp.toLp 2 (f, g))).snd : ℝ → ℝ) =ᵐ[μ02]
        (fun xh ↦ (riemannFromVelStrain (fun y ↦ F (xFromXh y)) (fun y ↦ G (xFromXh y)) xh).2) := by
  have h1 := ae_comp_xFromXh_of_ae_μ01 hf
  have h2 := ae_comp_xFromXh_of_ae_μ01 hg
  constructor
  · filter_upwards [riemannL2Equiv_fst_ae_eq (WithLp.toLp 2 (f, g)), h1, h2] with xh hfst hF hG
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd] at hfst
    rw [hfst, hF, hG, riemannFromVelStrain_def]
  · filter_upwards [riemannL2Equiv_snd_ae_eq (WithLp.toLp 2 (f, g)), h1, h2] with xh hsnd hF hG
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd] at hsnd
    rw [hsnd, hF, hG, riemannFromVelStrain_def]

private lemma riemannL2Equiv_symm_comp_ae_eq_pointwise {p : L2RiemannPair} {Φ : ℝ → ℝ × ℝ}
    (hp1 : (p.fst : ℝ → ℝ) =ᵐ[μ02] fun y ↦ (Φ y).1)
    (hp2 : (p.snd : ℝ → ℝ) =ᵐ[μ02] fun y ↦ (Φ y).2) :
    ((riemannL2Equiv.symm p).fst : ℝ → ℝ) =ᵐ[μ01]
        (fun x ↦ targetCompanionFromRiemann (xhCoord x)
          (Φ (xhCoord x)).1 (Φ (xhCoord x)).2) ∧
      ((riemannL2Equiv.symm p).snd : ℝ → ℝ) =ᵐ[μ01]
        (fun x ↦ targetDispFromRiemann (xhCoord x)
          (Φ (xhCoord x)).1 (Φ (xhCoord x)).2) := by
  have h1 := ae_comp_xhCoord_of_ae_μ02 hp1
  have h2 := ae_comp_xhCoord_of_ae_μ02 hp2
  constructor
  · filter_upwards [riemannL2Equiv_symm_fst_ae_eq p, h1, h2] with x hfst hx1 hx2
    rw [hfst, hx1, hx2]
  · filter_upwards [riemannL2Equiv_symm_snd_ae_eq p, h1, h2] with x hsnd hx1 hx2
    rw [hsnd, hx1, hx2]

private lemma xFromXh_contDiff : ContDiff ℝ (⊤ : WithTop ℕ∞) xFromXh := by
  rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
  exact (contDiff_id.pow 2).div_const 4

private lemma xFromXh_mapsTo_Ioc : Set.MapsTo xFromXh (Set.Ioc (0 : ℝ) 2) (Set.Ioc (0 : ℝ) 1) := by
  intro xh hxh; rw [xFromXh_def]
  exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩

private lemma xFromXh_mapsTo_Ioo : Set.MapsTo xFromXh (Set.Ioo (0 : ℝ) 2) (Set.Ioo (0 : ℝ) 1) := by
  intro xh hxh; rw [xFromXh_def]
  exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩

private lemma xhCoord_contDiffOn_one : ContDiffOn ℝ 1 xhCoord (Set.Ioc (0 : ℝ) 1) := by
  rw [show xhCoord = fun x : ℝ ↦ 2 * √x from funext xhCoord_def]
  exact contDiffOn_const.mul (ContDiffOn.sqrt contDiffOn_id fun x hx ↦ hx.1.ne')

private lemma xhCoord_mapsTo_Ioc : Set.MapsTo xhCoord (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 2) := by
  intro x hx; rw [xhCoord_def]
  exact ⟨mul_pos zero_lt_two (Real.sqrt_pos.mpr hx.1),
    by nlinarith [Real.sqrt_le_sqrt hx.2, Real.sqrt_one]⟩

private lemma xhCoord_mapsTo_Ioo : Set.MapsTo xhCoord (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) := by
  intro x hx; rw [xhCoord_def]
  have hlt : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  exact ⟨mul_pos zero_lt_two (Real.sqrt_pos.mpr hx.1), by linarith⟩

private lemma sqrt_xFromXh_eq {xh : ℝ} (hxh : 0 ≤ xh) : √(xFromXh xh) = xh / 2 := by
  rw [xFromXh_def, show xh ^ 2 / 4 = (xh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]

private lemma hasDerivAt_xFromXh (xh : ℝ) : HasDerivAt xFromXh (xh / 2) xh := by
  rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
  exact ((hasDerivAt_pow 2 xh).div_const 4).congr_deriv (by ring)

private lemma hasDerivAt_xhCoord {x : ℝ} (hx : 0 < x) : HasDerivAt xhCoord (1 / √x) x := by
  rw [show xhCoord = fun t : ℝ ↦ 2 * √t from funext xhCoord_def]
  refine ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hx).ne']

private lemma contDiffOn_riemannFromVelStrain_comp {Ur Ut : ℝ → ℝ}
    (hUr : ContDiffOn ℝ 1 Ur (Set.Ioc (0 : ℝ) 1))
    (hUt : ContDiffOn ℝ 1 Ut (Set.Ioc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1
      (fun xh ↦ (riemannFromVelStrain (fun y ↦ Ur (xFromXh y))
        (fun y ↦ Ut (xFromXh y)) xh).1) (Set.Ioc (0 : ℝ) 2) ∧
    ContDiffOn ℝ 1
      (fun xh ↦ (riemannFromVelStrain (fun y ↦ Ur (xFromXh y))
        (fun y ↦ Ut (xFromXh y)) xh).2) (Set.Ioc (0 : ℝ) 2) := by
  have hUr' : ContDiffOn ℝ 1 (fun y ↦ Ur (xFromXh y)) (Set.Ioc (0 : ℝ) 2) :=
    hUr.comp (xFromXh_contDiff.contDiffOn.of_le le_top) xFromXh_mapsTo_Ioc
  have hUt' : ContDiffOn ℝ 1 (fun y ↦ Ut (xFromXh y)) (Set.Ioc (0 : ℝ) 2) :=
    hUt.comp (xFromXh_contDiff.contDiffOn.of_le le_top) xFromXh_mapsTo_Ioc
  have hsq : ContDiffOn ℝ 1 (fun y : ℝ ↦ √y / 2) (Set.Ioc (0 : ℝ) 2) :=
    (ContDiffOn.sqrt contDiffOn_id fun y (hy : y ∈ Set.Ioc (0 : ℝ) 2) ↦ hy.1.ne').div_const 2
  exact ⟨(hsq.mul (hUr'.add hUt')).congr fun y _ ↦ (riemannFromVelStrain_apply _ _ y).symm ▸ rfl,
    (hsq.mul (hUr'.sub hUt')).congr fun y _ ↦ (riemannFromVelStrain_apply _ _ y).symm ▸ rfl⟩

private lemma riemannSpatialOp_riemannFromVelStrain_comp {Ur Ut : ℝ → ℝ}
    (hUr : ContDiffOn ℝ 1 Ur (Set.Ioc (0 : ℝ) 1))
    (hUt : ContDiffOn ℝ 1 Ut (Set.Ioc (0 : ℝ) 1))
    {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    riemannSpatialOp
        (riemannFromVelStrain (fun y ↦ Ur (xFromXh y)) (fun y ↦ Ut (xFromXh y))) xh =
      riemannFromVelStrain
        (fun y ↦ √(xFromXh y) * deriv Ut (xFromXh y))
        (fun y ↦ √(xFromXh y) * deriv Ur (xFromXh y) + Ur (xFromXh y) / (2 * √(xFromXh y)))
        xh := by
  have hx : xFromXh xh ∈ Set.Ioo (0 : ℝ) 1 := xFromXh_mapsTo_Ioo hxh
  have hnhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 (xFromXh xh) :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩
  have hUr_at : HasDerivAt Ur (deriv Ur (xFromXh xh)) (xFromXh xh) :=
    ((hUr.differentiableOn one_ne_zero (xFromXh xh) (Set.Ioo_subset_Ioc_self hx)).differentiableAt
      hnhds).hasDerivAt
  have hUt_at : HasDerivAt Ut (deriv Ut (xFromXh xh)) (xFromXh xh) :=
    ((hUt.differentiableOn one_ne_zero (xFromXh xh) (Set.Ioo_subset_Ioc_self hx)).differentiableAt
      hnhds).hasDerivAt
  have hUr_xh : HasDerivAt (fun y ↦ Ur (xFromXh y))
      (√(xFromXh xh) * deriv Ur (xFromXh xh)) xh := by
    rw [sqrt_xFromXh_eq hxh.1.le, mul_comm]
    exact hUr_at.comp xh (hasDerivAt_xFromXh xh)
  have hUt_xh : HasDerivAt (fun y ↦ Ut (xFromXh y))
      (√(xFromXh xh) * deriv Ut (xFromXh xh)) xh := by
    rw [sqrt_xFromXh_eq hxh.1.le, mul_comm]
    exact hUt_at.comp xh (hasDerivAt_xFromXh xh)
  have hsq_half : HasDerivAt (fun y : ℝ ↦ √y / 2) (1 / (4 * √xh)) xh := by
    refine ((Real.hasDerivAt_sqrt hxh.1.ne').div_const 2).congr_deriv ?_; ring
  have hd1 := hsq_half.mul (hUr_xh.add hUt_xh)
  have hd2 := hsq_half.mul (hUr_xh.sub hUt_xh)
  have hsq_xh : 0 < √xh := Real.sqrt_pos.mpr hxh.1
  have hsq_x : 0 < √(xFromXh xh) := Real.sqrt_pos.mpr hx.1
  have heq1 : (fun y ↦ (riemannFromVelStrain (fun t ↦ Ur (xFromXh t))
      (fun t ↦ Ut (xFromXh t)) y).1) =
      (fun y ↦ √y / 2) * ((fun y ↦ Ur (xFromXh y)) + fun y ↦ Ut (xFromXh y)) :=
    funext fun y ↦ (riemannFromVelStrain_apply _ _ y).symm ▸ rfl
  have heq2 : (fun y ↦ (riemannFromVelStrain (fun t ↦ Ur (xFromXh t))
      (fun t ↦ Ut (xFromXh t)) y).2) =
      (fun y ↦ √y / 2) * ((fun y ↦ Ur (xFromXh y)) - fun y ↦ Ut (xFromXh y)) :=
    funext fun y ↦ (riemannFromVelStrain_apply _ _ y).symm ▸ rfl
  rw [riemannSpatialOp_def]
  rw [heq1, heq2, hd1.deriv, hd2.deriv, riemannFromVelStrain_apply, riemannFromVelStrain_apply,
    sqrt_xFromXh_eq hxh.1.le]
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ext <;> field_simp [hxh.1.ne', hsq_xh.ne', hsq_x.ne'] <;>
    rw [Real.sq_sqrt hxh.1.le] <;> ring

private lemma targetDisp_contDiffOn_one {F : ℝ → ℝ × ℝ}
    (hF₁ : ContDiffOn ℝ 1 (fun y ↦ (F y).1) (Set.Ioc (0 : ℝ) 2))
    (hF₂ : ContDiffOn ℝ 1 (fun y ↦ (F y).2) (Set.Ioc (0 : ℝ) 2)) :
    ContDiffOn ℝ 1 (fun x ↦ targetDispFromRiemann (xhCoord x)
        (F (xhCoord x)).1 (F (xhCoord x)).2) (Set.Ioc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 (fun x ↦ targetCompanionFromRiemann (xhCoord x)
        (F (xhCoord x)).1 (F (xhCoord x)).2) (Set.Ioc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ 1 (fun x ↦ (F (xhCoord x)).1) (Set.Ioc (0 : ℝ) 1) :=
    hF₁.comp xhCoord_contDiffOn_one xhCoord_mapsTo_Ioc
  have h2 : ContDiffOn ℝ 1 (fun x ↦ (F (xhCoord x)).2) (Set.Ioc (0 : ℝ) 1) :=
    hF₂.comp xhCoord_contDiffOn_one xhCoord_mapsTo_Ioc
  have hsq : ContDiffOn ℝ 1 (fun x ↦ √(xhCoord x)) (Set.Ioc (0 : ℝ) 1) :=
    ContDiffOn.sqrt xhCoord_contDiffOn_one fun x hx ↦
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr hx.1)).ne'
  have hne : ∀ x ∈ Set.Ioc (0 : ℝ) 1, √(xhCoord x) ≠ 0 := fun x hx ↦
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hx.1))).ne'
  exact ⟨((h1.sub h2).div hsq hne).congr fun x _ ↦ targetDispFromRiemann_def _ _ _,
    ((h1.add h2).div hsq hne).congr fun x _ ↦ targetCompanionFromRiemann_def _ _ _⟩

private lemma deriv_targetDisp_eq_targetCompanion {F : ℝ → ℝ × ℝ}
    (hF₁ : ContDiffOn ℝ 1 (fun y ↦ (F y).1) (Set.Ioc (0 : ℝ) 2))
    (hF₂ : ContDiffOn ℝ 1 (fun y ↦ (F y).2) (Set.Ioc (0 : ℝ) 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    √x * deriv (fun t ↦ targetDispFromRiemann (xhCoord t)
        (F (xhCoord t)).1 (F (xhCoord t)).2) x =
      targetCompanionFromRiemann (xhCoord x)
        (riemannSpatialOp F (xhCoord x)).1 (riemannSpatialOp F (xhCoord x)).2 := by
  have hxh : xhCoord x ∈ Set.Ioo (0 : ℝ) 2 := xhCoord_mapsTo_Ioo hx
  have hnhds : Set.Ioc (0 : ℝ) 2 ∈ 𝓝 (xhCoord x) :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩
  have hd1 : HasDerivAt (fun y ↦ (F y).1) (deriv (fun y ↦ (F y).1) (xhCoord x)) (xhCoord x) :=
    ((hF₁.differentiableOn one_ne_zero (xhCoord x)
      (Set.Ioo_subset_Ioc_self hxh)).differentiableAt hnhds).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ (F y).2) (deriv (fun y ↦ (F y).2) (xhCoord x)) (xhCoord x) :=
    ((hF₂.differentiableOn one_ne_zero (xhCoord x)
      (Set.Ioo_subset_Ioc_self hxh)).differentiableAt hnhds).hasDerivAt
  have hsq_pos : 0 < √(xhCoord x) := Real.sqrt_pos.mpr hxh.1
  have hG : HasDerivAt (fun y ↦ targetDispFromRiemann y (F y).1 (F y).2)
      (((deriv (fun y ↦ (F y).1) (xhCoord x) - deriv (fun y ↦ (F y).2) (xhCoord x)) *
          √(xhCoord x) -
        ((F (xhCoord x)).1 - (F (xhCoord x)).2) * (1 / (2 * √(xhCoord x)))) / xhCoord x)
      (xhCoord x) := by
    have hdiv := (hd1.sub hd2).div (Real.hasDerivAt_sqrt hxh.1.ne') hsq_pos.ne'
    rw [show (fun y ↦ targetDispFromRiemann y (F y).1 (F y).2) =
        ((fun y ↦ (F y).1) - fun y ↦ (F y).2) / fun y ↦ √y from
      funext fun y ↦ targetDispFromRiemann_def _ _ _]
    exact hdiv.congr_deriv (by
      dsimp only [Pi.sub_apply, Pi.div_apply]; rw [Real.sq_sqrt hxh.1.le])
  have hcomp := hG.comp x (hasDerivAt_xhCoord hx.1)
  change HasDerivAt (fun t ↦ targetDispFromRiemann (xhCoord t) (F (xhCoord t)).1 (F (xhCoord t)).2)
    _ x at hcomp
  rw [hcomp.deriv, targetCompanionFromRiemann_def, riemannSpatialOp_def]
  dsimp only
  have hsqx : 0 < √x := Real.sqrt_pos.mpr hx.1
  field_simp [hxh.1.ne', hsq_pos.ne', hsqx.ne']
  rw [Real.sq_sqrt hxh.1.le]; ring

private lemma deriv_mul_targetCompanion_eq_targetDisp {F : ℝ → ℝ × ℝ}
    (hF₁ : ContDiffOn ℝ 1 (fun y ↦ (F y).1) (Set.Ioc (0 : ℝ) 2))
    (hF₂ : ContDiffOn ℝ 1 (fun y ↦ (F y).2) (Set.Ioc (0 : ℝ) 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun t ↦ √t * targetCompanionFromRiemann (xhCoord t)
        (F (xhCoord t)).1 (F (xhCoord t)).2) x =
      targetDispFromRiemann (xhCoord x)
        (riemannSpatialOp F (xhCoord x)).1 (riemannSpatialOp F (xhCoord x)).2 := by
  have hxh : xhCoord x ∈ Set.Ioo (0 : ℝ) 2 := xhCoord_mapsTo_Ioo hx
  have hnhds : Set.Ioc (0 : ℝ) 2 ∈ 𝓝 (xhCoord x) :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 2, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxh⟩
  have hd1 : HasDerivAt (fun y ↦ (F y).1) (deriv (fun y ↦ (F y).1) (xhCoord x)) (xhCoord x) :=
    ((hF₁.differentiableOn one_ne_zero (xhCoord x)
      (Set.Ioo_subset_Ioc_self hxh)).differentiableAt hnhds).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ (F y).2) (deriv (fun y ↦ (F y).2) (xhCoord x)) (xhCoord x) :=
    ((hF₂.differentiableOn one_ne_zero (xhCoord x)
      (Set.Ioo_subset_Ioc_self hxh)).differentiableAt hnhds).hasDerivAt
  have hsq_pos : 0 < √(xhCoord x) := Real.sqrt_pos.mpr hxh.1
  have hH : HasDerivAt (fun y ↦ targetCompanionFromRiemann y (F y).1 (F y).2)
      (((deriv (fun y ↦ (F y).1) (xhCoord x) + deriv (fun y ↦ (F y).2) (xhCoord x)) *
          √(xhCoord x) -
        ((F (xhCoord x)).1 + (F (xhCoord x)).2) * (1 / (2 * √(xhCoord x)))) / xhCoord x)
      (xhCoord x) := by
    have hdiv := (hd1.add hd2).div (Real.hasDerivAt_sqrt hxh.1.ne') hsq_pos.ne'
    rw [show (fun y ↦ targetCompanionFromRiemann y (F y).1 (F y).2) =
        ((fun y ↦ (F y).1) + fun y ↦ (F y).2) / fun y ↦ √y from
      funext fun y ↦ targetCompanionFromRiemann_def _ _ _]
    exact hdiv.congr_deriv (by
      dsimp only [Pi.add_apply, Pi.div_apply]; rw [Real.sq_sqrt hxh.1.le])
  have hcomp := hH.comp x (hasDerivAt_xhCoord hx.1)
  have hmul := (Real.hasDerivAt_sqrt hx.1.ne').mul hcomp
  change HasDerivAt (fun t ↦ √t * targetCompanionFromRiemann (xhCoord t)
    (F (xhCoord t)).1 (F (xhCoord t)).2) _ x at hmul
  rw [hmul.deriv, targetDispFromRiemann_def, riemannSpatialOp_def]
  dsimp only [Function.comp_apply, targetCompanionFromRiemann_def]
  have hsqx : 0 < √x := Real.sqrt_pos.mpr hx.1
  have hxh_eq : xhCoord x = 2 * √x := xhCoord_def x
  field_simp [hxh.1.ne', hsq_pos.ne', hsqx.ne']
  rw [Real.sq_sqrt hxh.1.le, hxh_eq]; ring

private lemma impulseWeightedOp_neg_stiff_eq_grad {c₀ : ℝ} {hc₀ : 0 < c₀}
    {u_phys : ℝ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    {h_stiff : L2Chain}
    (hh_stiff : (h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x) :
    impulseWeightedOp (-h_stiff) = chainVGrad c₀ hc₀ u := by
  have htip := tendsto_mul_deriv_nhdsGT_zero hu_c2 hgrad hh_stiff
  let q : ℝ → ℝ := fun t ↦ t * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) t
  have hq1 : ContDiffOn ℝ 1 q (Set.Ioc (0 : ℝ) 1) :=
    contDiffOn_id.mul (hu_c2.derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num))
  have hq'_cont : ContinuousOn (derivWithin q (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hq1.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num)
  have h_neg_ae : ((-h_stiff : L2Chain) : ℝ → ℝ) =ᵐ[μ01]
      fun s ↦ deriv (fun t ↦ t * deriv u_phys t) s := by
    filter_upwards [Lp.coeFn_neg h_stiff, hh_stiff] with s hn hh
    rw [hn, Pi.neg_apply, hh, neg_neg]
  have h_int_full : IntegrableOn ((-h_stiff : L2Chain) : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (-h_stiff)).integrable one_le_two
  refine Lp.ext ?_
  filter_upwards [impulseWeightedOp_ae_eq (-h_stiff), hgrad, ae_mem_Ioo_μ01_rapid] with x hx hg hx01
  have h_int_x : IntegrableOn ((-h_stiff : L2Chain) : ℝ → ℝ) (Set.Ioo (0 : ℝ) x) volume :=
    h_int_full.mono_set (Set.Ioo_subset_Ioo_right hx01.2.le)
  have hint_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) x,
      ∫ s in ε..x, ((-h_stiff : L2Chain) : ℝ → ℝ) s =
        x * deriv u_phys x - ε * deriv u_phys ε := fun ε hε ↦ by
    have hIcc : Set.Icc ε x ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨lt_of_lt_of_le hε.1 ht.1, ht.2.trans hx01.2.le⟩
    have hae : ((-h_stiff : L2Chain) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo ε x)]
        derivWithin q (Set.Ioc (0 : ℝ) 1) := by
      filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo hε.1.le hx01.2.le) le_rfl)
        h_neg_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsm
      have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hε.1 hsm.1, hsm.2.trans hx01.2⟩
      have hev : q =ᶠ[𝓝 s] fun t ↦ t * deriv u_phys t := by
        filter_upwards [isOpen_Ioo.mem_nhds hs01] with t ht
        dsimp only [q]
        rw [derivWithin_of_mem_nhds
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, ht⟩)]
      rw [hs, derivWithin_of_mem_nhds
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hs01⟩), hev.deriv_eq]
    have hftc : ∫ s in ε..x, derivWithin q (Set.Ioc (0 : ℝ) 1) s = q x - q ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le (hq1.continuousOn.mono hIcc)
        (fun s hs ↦ ((hq1.differentiableOn one_ne_zero s
          (hIcc (Set.Ioo_subset_Icc_self hs))).hasDerivWithinAt.hasDerivAt
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
            ⟨lt_trans hε.1 hs.1, hs.2.trans hx01.2⟩⟩)))
        ((hq'_cont.mono hIcc).intervalIntegrable_of_Icc hε.2.le)
    rw [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.2.le, hftc]
    dsimp only [q]
    rw [derivWithin_of_mem_nhds
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx01⟩),
      derivWithin_of_mem_nhds
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
          ⟨hε.1, hε.2.trans hx01.2⟩⟩)]
  have hlim_l : Tendsto (fun ε : ℝ ↦ ∫ s in ε..x, ((-h_stiff : L2Chain) : ℝ → ℝ) s) (𝓝[>] 0)
      (𝓝 (∫ s in Set.Ioo 0 x, ((-h_stiff : L2Chain) : ℝ → ℝ) s)) := by
    have hint_eq : (fun ε : ℝ ↦ ∫ s in ε..x, ((-h_stiff : L2Chain) : ℝ → ℝ) s) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε ↦ ∫ s, (Set.Ioi ε).indicator ((-h_stiff : L2Chain) : ℝ → ℝ) s
          ∂(volume.restrict (Set.Ioo 0 x)) := by
      filter_upwards [Ioo_mem_nhdsGT hx01.1] with ε hε
      have hinter : Set.Ioi ε ∩ Set.Ioo (0 : ℝ) x = Set.Ioo ε x := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hε.1.trans h1, h3⟩⟩
      rw [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo,
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hinter]
    refine Tendsto.congr' hint_eq.symm
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ ‖((-h_stiff : L2Chain) : ℝ → ℝ) s‖)
        (Filter.Eventually.of_forall fun _ ↦ h_int_x.aestronglyMeasurable.indicator
          measurableSet_Ioi)
        (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun s ↦ by
          by_cases hs : s ∈ Set.Ioi ε <;> simp [hs])
        h_int_x.integrable.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
    simp [Set.mem_Ioi.mpr hε.2]
  have hlim_r : Tendsto (fun ε : ℝ ↦ x * deriv u_phys x - ε * deriv u_phys ε) (𝓝[>] 0)
      (𝓝 (x * deriv u_phys x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htip
  have heq_int : (∫ s in Set.Ioo 0 x, ((-h_stiff : L2Chain) : ℝ → ℝ) s) = x * deriv u_phys x :=
    tendsto_nhds_unique (hlim_l.congr' (Eventually.mono (Ioo_mem_nhdsGT hx01.1) hint_eps)) hlim_r
  have hsq : 0 < √x := Real.sqrt_pos.mpr hx01.1
  rw [hx, hg]
  change (if 0 < x then (1 / √x) * ∫ s in Set.Ioo 0 x, ((-h_stiff : L2Chain) : ℝ → ℝ) s else 0) =
    √x * deriv u_phys x
  split_ifs
  · rw [heq_int]
    calc (1 / √x) * (x * deriv u_phys x)
        = (1 / √x) * ((√x * √x) * deriv u_phys x) := by rw [Real.mul_self_sqrt hx01.1.le]
      _ = √x * deriv u_phys x := by field_simp [hsq.ne']
  · exact absurd hx01.1 ‹_›

private lemma trolley_eval_smooth (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ)
    {u_phys v_phys : ℝ → ℝ} (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    {z : ChainStateSpace c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    (htrace : chainVTrace c₀ hc₀ z.fst = u_phys 1)
    (hvel : (z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys) :
    let w_phys := impulseWeightedVal z.snd
    let Φ_d := riemannFromVelStrain (fun xh ↦ w_phys (xFromXh xh))
      (fun xh ↦ u_phys (xFromXh xh))
    let TΦ_d := backstepTransformPointwise lam Φ_d
    let Φ_state := riemannFromVelStrain
      (fun xh ↦ √(xFromXh xh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh xh))
      (fun xh ↦ v_phys (xFromXh xh))
    let TΦ_state := backstepTransformPointwise lam Φ_state
    trolleyPsi c₀ hc₀ lam z = targetDispFromRiemann 2 (TΦ_d 2).1 (TΦ_d 2).2 ∧
    trolleyOmega c₀ hc₀ lam z = targetCompanionFromRiemann 2 (TΦ_d 2).1 (TΦ_d 2).2 ∧
    trolleyStateI1 c₀ hc₀ lam z =
      riemannFeedbackI1 lam
        (fun yh ↦ √(xFromXh yh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh yh))
        (fun yh ↦ v_phys (xFromXh yh)) ∧
    trolleyStateI2 c₀ hc₀ lam z =
      riemannFeedbackI2 lam
        (fun yh ↦ √(xFromXh yh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh yh))
        (fun yh ↦ v_phys (xFromXh yh)) ∧
    targetCompanionFromRiemann 2 (TΦ_state 2).1 (TΦ_state 2).2 =
      Real.cosh (2 * lam) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 +
        Real.sinh (2 * lam) * v_phys 1 -
        (Real.exp (2 * lam) * trolleyStateI1 c₀ hc₀ lam z +
          Real.exp (-2 * lam) * trolleyStateI2 c₀ hc₀ lam z) / √2 := by
  intro w_phys Φ_d TΦ_d Φ_state TΦ_state
  have hu_ae : (chainVToL2 c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] u_phys :=
    chainVToL2_smooth_ae_eq_c1 (hu_c2.of_le one_le_two) hgrad htrace
  have hw_ae : (impulseWeightedOp z.snd : ℝ → ℝ) =ᵐ[μ01] w_phys := impulseWeightedOp_ae_eq z.snd
  have hw1 : (∫ x in Set.Ioo (0 : ℝ) 1, z.snd x) = w_phys 1 := by
    change ∫ x in Set.Ioo (0 : ℝ) 1, z.snd x =
      if 0 < (1 : ℝ) then (1 / √1) * ∫ s in Set.Ioo 0 1, z.snd s else 0
    simp [zero_lt_one]
  have hd_ae := riemannL2Equiv_comp_ae_eq_pointwise hw_ae hu_ae
  have hJ1 : trolleyJ1 c₀ hc₀ lam z =
      ∫ yh in (0 : ℝ)..2, kernelXX lam 2 yh * (Φ_d yh).1 + kernelXY lam 2 yh * (Φ_d yh).2 := by
    rw [trolleyJ1_apply, dispRiemannLift_apply, trolleyI1_apply_eq_integral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hd_ae.1, hd_ae.2] with yh h1 h2
    rw [h1, h2]
  have hJ2 : trolleyJ2 c₀ hc₀ lam z =
      ∫ yh in (0 : ℝ)..2, kernelYX lam 2 yh * (Φ_d yh).1 + kernelYY lam 2 yh * (Φ_d yh).2 := by
    rw [trolleyJ2_apply, dispRiemannLift_apply, trolleyI2_apply_eq_integral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hd_ae.1, hd_ae.2] with yh h1 h2
    rw [h1, h2]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hx2 : xFromXh 2 = 1 := by rw [xFromXh_def]; norm_num
  have hpsi : trolleyPsi c₀ hc₀ lam z = targetDispFromRiemann 2 (TΦ_d 2).1 (TΦ_d 2).2 := by
    rw [trolleyPsi_apply, targetDispFromRiemann_def, htrace, hw1, hJ1, hJ2]
    dsimp only [TΦ_d]
    rw [backstepTransformPointwise_def]
    dsimp only [Φ_d]
    rw [riemannFromVelStrain_apply, hx2, Real.cosh_eq, Real.sinh_eq, neg_mul,
      show 2 * lam = lam * 2 by ring, show -(lam * 2) = -lam * 2 by ring]
    field_simp [hs2]; ring
  have homega : trolleyOmega c₀ hc₀ lam z =
      targetCompanionFromRiemann 2 (TΦ_d 2).1 (TΦ_d 2).2 := by
    rw [trolleyOmega_apply, targetCompanionFromRiemann_def, htrace, hw1, hJ1, hJ2]
    dsimp only [TΦ_d]
    rw [backstepTransformPointwise_def]
    dsimp only [Φ_d]
    rw [riemannFromVelStrain_apply, hx2, Real.cosh_eq, Real.sinh_eq, neg_mul,
      show 2 * lam = lam * 2 by ring, show -(lam * 2) = -lam * 2 by ring]
    field_simp [hs2]; ring
  have hgrad_dw : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ √(xFromXh (xhCoord x)) *
        derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh (xhCoord x)) := by
    filter_upwards [hgrad, ae_mem_Ioo_μ01_rapid] with x hx hm
    rw [hx, xFromXh_xhCoord hm.1.le, derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hm⟩)]
  have hvel_dw : (z.snd : ℝ → ℝ) =ᵐ[μ01] fun x ↦ v_phys (xFromXh (xhCoord x)) := by
    filter_upwards [hvel, ae_mem_Ioo_μ01_rapid] with x hv hm
    rw [hv, xFromXh_xhCoord hm.1.le]
  have hI1 : trolleyStateI1 c₀ hc₀ lam z =
      riemannFeedbackI1 lam
        (fun yh ↦ √(xFromXh yh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh yh))
        (fun yh ↦ v_phys (xFromXh yh)) := by
    rw [trolleyStateI1_apply]; exact trolleyI1_riemannL2Equiv_of_ae lam hgrad_dw hvel_dw
  have hI2 : trolleyStateI2 c₀ hc₀ lam z =
      riemannFeedbackI2 lam
        (fun yh ↦ √(xFromXh yh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh yh))
        (fun yh ↦ v_phys (xFromXh yh)) := by
    rw [trolleyStateI2_apply]; exact trolleyI2_riemannL2Equiv_of_ae lam hgrad_dw hvel_dw
  have hT2 := targetCompanion_at_two_eq lam
    (fun yh ↦ √(xFromXh yh) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh yh))
    (fun yh ↦ v_phys (xFromXh yh))
  dsimp only at hT2
  rw [hx2, Real.sqrt_one, one_mul, ← hI1, ← hI2] at hT2
  exact ⟨hpsi, homega, hI1, hI2, hT2⟩

private lemma backstep_smooth_setup (c₀ : ℝ) (hc₀ : 0 < c₀) (lam : ℝ)
    {u_phys v_phys : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    {z : ChainStateSpace c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    (htrace : chainVTrace c₀ hc₀ z.fst = u_phys 1)
    (hvel : (z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys)
    {h_stiff g_v : L2Chain}
    (hh_stiff : (h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x)
    (hg_v : (g_v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv v_phys x) :
    ∃ (v_V : ChainV c₀ hc₀) (ψ : ℝ → ℝ),
      chainVGrad c₀ hc₀ v_V = g_v ∧
      chainVTrace c₀ hc₀ v_V = v_phys 1 ∧
      (chainVToL2 c₀ hc₀ v_V : ℝ → ℝ) =ᵐ[μ01] v_phys ∧
      ContDiffOn ℝ 2 ψ (Set.Ioc (0 : ℝ) 1) ∧
      (chainVGrad c₀ hc₀ (augmentedBackstepEquiv c₀ hc₀ lam z).fst : ℝ → ℝ) =ᵐ[μ01]
        (fun x ↦ √x * deriv ψ x) ∧
      chainVTrace c₀ hc₀ (augmentedBackstepEquiv c₀ hc₀ lam z).fst = ψ 1 ∧
      ((augmentedBackstepEquiv c₀ hc₀ lam z).snd =
        chainVToL2 c₀ hc₀ ((augmentedBackstepEquiv c₀ hc₀ lam
          (WithLp.toLp 2 (v_V, -h_stiff))).fst +
          lam • (augmentedBackstepEquiv c₀ hc₀ lam z).fst)) ∧
      (((-(augmentedBackstepEquiv c₀ hc₀ lam (WithLp.toLp 2 (v_V, -h_stiff))).snd -
          lam • (augmentedBackstepEquiv c₀ hc₀ lam z).snd : L2Chain) : ℝ → ℝ) =ᵐ[μ01]
        fun x ↦ -deriv (fun t ↦ t * deriv ψ t) x) ∧
      (derivWithin ψ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * ψ 1 ↔
        derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 =
          rapidFeedbackLaw c₀ lam (trolleyPsi c₀ hc₀ lam z)
            (trolleyOmega c₀ hc₀ lam z) (v_phys 1)
            (trolleyStateI1 c₀ hc₀ lam z) (trolleyStateI2 c₀ hc₀ lam z)) := by
  obtain ⟨v_V, hv_grad, hv_trace, hv_ae⟩ := exists_chainV_of_smooth_c1 c₀ hc₀ hv_c1 hg_v
  let z' := augmentedBackstepEquiv c₀ hc₀ lam z
  let w_pair : ChainStateSpace c₀ hc₀ := WithLp.toLp 2 (v_V, -h_stiff)
  let z'' := augmentedBackstepEquiv c₀ hc₀ lam w_pair
  let w_phys := impulseWeightedVal z.snd
  let du_phys : ℝ → ℝ := fun x ↦ √x * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) x
  let Φ_d := riemannFromVelStrain (fun xh ↦ w_phys (xFromXh xh)) (fun xh ↦ u_phys (xFromXh xh))
  let Φ_state := riemannFromVelStrain (fun xh ↦ du_phys (xFromXh xh))
    (fun xh ↦ v_phys (xFromXh xh))
  let TΦ_d := backstepTransformPointwise lam Φ_d
  let TΦ_state := backstepTransformPointwise lam Φ_state
  let ψ : ℝ → ℝ := fun x ↦ targetDispFromRiemann (xhCoord x) (TΦ_d (xhCoord x)).1
    (TΦ_d (xhCoord x)).2
  let ω : ℝ → ℝ := fun x ↦ targetCompanionFromRiemann (xhCoord x) (TΦ_d (xhCoord x)).1
    (TΦ_d (xhCoord x)).2
  have hw_c2 : ContDiffOn ℝ 2 w_phys (Set.Ioc (0 : ℝ) 1) :=
    impulseWeightedVal_contDiffOn_two hv_c1 hvel
  have hdu_c1 : ContDiffOn ℝ 1 du_phys (Set.Ioc (0 : ℝ) 1) :=
    (ContDiffOn.sqrt contDiffOn_id fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.ne').mul
      (hu_c2.derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hu_ae : (chainVToL2 c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] u_phys :=
    chainVToL2_smooth_ae_eq_c1 (hu_c2.of_le one_le_two) hgrad htrace
  have hw_ae : (impulseWeightedOp z.snd : ℝ → ℝ) =ᵐ[μ01] w_phys := impulseWeightedOp_ae_eq z.snd
  have hΦ_d_c1 := contDiffOn_riemannFromVelStrain_comp (hw_c2.of_le one_le_two)
    (hu_c2.of_le one_le_two)
  have hΦ_s_c1 := contDiffOn_riemannFromVelStrain_comp hdu_c1 hv_c1
  have hu_tip : Tendsto (fun xh ↦ √xh * u_phys (xFromXh xh)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sqrt_mul_xh_of_mem_chainV_c1 (hu_c2.of_le one_le_two) hgrad
  have hw_tip : Tendsto (fun xh ↦ √xh * w_phys (xFromXh xh)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sqrt_mul_xh_impulseWeightedVal z.snd
  have hΦ_d_tip : Tendsto (fun y ↦ √y * (Φ_d y).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y ↦ √y * (Φ_d y).2) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt0 : Tendsto (fun y : ℝ ↦ √y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt.tendsto
    have hlim (s : ℝ) : Tendsto (fun y : ℝ ↦ √y * (√y / 2 * (w_phys (xFromXh y) +
        s * u_phys (xFromXh y)))) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun y : ℝ ↦ √y * (√y / 2 * (w_phys (xFromXh y) +
            s * u_phys (xFromXh y)))) =
          fun y : ℝ ↦ (√y / 2) * (√y * w_phys (xFromXh y) +
            s * (√y * u_phys (xFromXh y))) := by
        ext y; ring
      rw [heq]
      simpa using (hsqrt0.div_const 2).mul (hw_tip.add (tendsto_const_nhds.mul hu_tip))
    exact ⟨by simpa [Φ_d, riemannFromVelStrain_apply] using hlim 1,
      by simpa [Φ_d, riemannFromVelStrain_apply, sub_eq_add_neg] using hlim (-1)⟩
  have hux_tip : Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_deriv_nhdsGT_zero hu_c2 hgrad hh_stiff
  have hv_tip : Tendsto (fun x ↦ √x * v_phys x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sqrt_mul_of_mem_chainV_c1 hv_c1 hg_v
  have hΦ_s_tip : Tendsto (fun y ↦ √y * (Φ_state y).1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y ↦ √y * (Φ_state y).2) (𝓝[>] 0) (𝓝 0) := by
    have hcomp_lim {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
        Tendsto (fun y : ℝ ↦ f (xFromXh y)) (𝓝[>] 0) (𝓝 0) := by
      refine hf.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : Continuous xFromXh := xFromXh_contDiff.continuous
        simpa [xFromXh_def] using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [xFromXh_def]; exact div_pos (sq_pos_of_pos hy) (by norm_num)
    have hdu_xh : Tendsto (fun y ↦ √(xFromXh y) * du_phys (xFromXh y)) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun y ↦ √(xFromXh y) * du_phys (xFromXh y)) =ᶠ[𝓝[>] 0]
          fun y ↦ (xFromXh y) * deriv u_phys (xFromXh y) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with y hy
        have hx : xFromXh y ∈ Set.Ioo (0 : ℝ) 1 := xFromXh_mapsTo_Ioo hy
        dsimp only [du_phys]
        rw [derivWithin_of_mem_nhds
            (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩),
          ← mul_assoc, Real.mul_self_sqrt hx.1.le]
      exact (hcomp_lim hux_tip).congr' hev.symm
    have hv_xh : Tendsto (fun y ↦ √(xFromXh y) * v_phys (xFromXh y)) (𝓝[>] 0) (𝓝 0) :=
      hcomp_lim hv_tip
    have hlim (s : ℝ) : Tendsto (fun y : ℝ ↦ √y * (√y / 2 * (du_phys (xFromXh y) +
        s * v_phys (xFromXh y)))) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun y : ℝ ↦ √y * (√y / 2 * (du_phys (xFromXh y) +
            s * v_phys (xFromXh y)))) =ᶠ[𝓝[>] 0]
          fun y : ℝ ↦ √(xFromXh y) * du_phys (xFromXh y) +
            s * (√(xFromXh y) * v_phys (xFromXh y)) := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        rw [sqrt_xFromXh_eq hy.le]
        calc √y * (√y / 2 * (du_phys (xFromXh y) + s * v_phys (xFromXh y)))
            = (√y * √y) / 2 * (du_phys (xFromXh y) + s * v_phys (xFromXh y)) := by ring
          _ = y / 2 * du_phys (xFromXh y) + s * (y / 2 * v_phys (xFromXh y)) := by
              rw [Real.mul_self_sqrt hy.le]; ring
      simpa using (hdu_xh.add (tendsto_const_nhds.mul hv_xh)).congr' hev.symm
    exact ⟨by simpa [Φ_state, riemannFromVelStrain_apply] using hlim 1,
      by simpa [Φ_state, riemannFromVelStrain_apply, sub_eq_add_neg] using hlim (-1)⟩
  have hTΦ_d_c1 := contDiffOn_backstepTransformPointwise_one lam hΦ_d_c1.1 hΦ_d_c1.2
    hΦ_d_tip.1 hΦ_d_tip.2
  have hTΦ_s_c1 := contDiffOn_backstepTransformPointwise_one lam hΦ_s_c1.1 hΦ_s_c1.2
    hΦ_s_tip.1 hΦ_s_tip.2
  have hω_c1 : ContDiffOn ℝ 1 ω (Set.Ioc (0 : ℝ) 1) :=
    (targetDisp_contDiffOn_one hTΦ_d_c1.1 hTΦ_d_c1.2).2
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Set.Ioc (0 : ℝ) 1) :=
    (targetDisp_contDiffOn_one hTΦ_d_c1.1 hTΦ_d_c1.2).1
  have hgrad_dw : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] du_phys := by
    filter_upwards [hgrad, ae_mem_Ioo_μ01_rapid] with x hx hm
    dsimp only [du_phys]
    rw [hx, derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hm⟩)]
  have hAd_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 2, riemannSpatialOp Φ_d y = Φ_state y := fun y hy ↦ by
    have hA := riemannSpatialOp_riemannFromVelStrain_comp (hw_c2.of_le one_le_two)
      (hu_c2.of_le one_le_two) hy
    have hxy : xFromXh y ∈ Set.Ioo (0 : ℝ) 1 := xFromXh_mapsTo_Ioo hy
    have hdw_eq : deriv u_phys (xFromXh y) = derivWithin u_phys (Set.Ioc (0 : ℝ) 1) (xFromXh y) :=
      (derivWithin_of_mem_nhds
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxy⟩)).symm
    have hode := impulseWeightedVal_ode hv_c1 hvel hxy
    dsimp only [Φ_d, Φ_state, du_phys, w_phys] at hA ⊢
    rw [hA, riemannFromVelStrain_apply, riemannFromVelStrain_apply, hdw_eq, hode]
  have hint_lp (g : L2Riemann) : IntegrableOn (fun y ↦ √y * g y) (Set.Ioo (0 : ℝ) 2) volume := by
    have := isFiniteMeasure_μ02_rapid
    have hg_int : IntegrableOn (g : ℝ → ℝ) (Set.Ioo (0 : ℝ) 2) volume :=
      (Lp.memLp g).integrable one_le_two
    refine (hg_int.norm.const_mul √2).mono' ?_ ?_
    · exact (Real.continuous_sqrt.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        hg_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hy.2.le) (abs_nonneg _)
  have hAd_int : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ_d y).1)
        (Set.Ioo (0 : ℝ) 2) volume ∧
      IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ_d y).2)
        (Set.Ioo (0 : ℝ) 2) volume := by
    have hs_ae := riemannL2Equiv_comp_ae_eq_pointwise hgrad_dw hvel
    let q := riemannL2Equiv (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd))
    constructor
    · refine (hint_lp q.fst).congr_fun_ae ?_
      filter_upwards [hs_ae.1, ae_restrict_mem measurableSet_Ioo] with y hy hm
      rw [hAd_eq y hm, hy]
    · refine (hint_lp q.snd).congr_fun_ae ?_
      filter_upwards [hs_ae.2, ae_restrict_mem measurableSet_Ioo] with y hy hm
      rw [hAd_eq y hm, hy]
  have hspatial_d : ∀ y ∈ Set.Ioo (0 : ℝ) 2,
      riemannSpatialOp TΦ_d y =
        (lam * (TΦ_d y).1 + (TΦ_state y).1, lam * (TΦ_d y).2 + (TΦ_state y).2) := fun y hy ↦ by
    have hsi := backstepTransformPointwise_spatial_intertwining lam hΦ_d_c1.1 hΦ_d_c1.2
      hΦ_d_tip.1 hΦ_d_tip.2 hAd_int.1 hAd_int.2 hy
    have hcongr : backstepTransformPointwise lam (riemannSpatialOp Φ_d) y = TΦ_state y := by
      dsimp only [TΦ_state]; rw [backstepTransformPointwise_def, backstepTransformPointwise_def]
      rw [hAd_eq y hy]
      have hint1 : (∫ yh in (0 : ℝ)..y, kernelXX lam y yh * (riemannSpatialOp Φ_d yh).1 +
            kernelXY lam y yh * (riemannSpatialOp Φ_d yh).2) =
          ∫ yh in (0 : ℝ)..y, kernelXX lam y yh * (Φ_state yh).1 +
            kernelXY lam y yh * (Φ_state yh).2 :=
        intervalIntegral.integral_congr_Ioo_of_le hy.1.le fun yh hyh ↦ by
          rw [hAd_eq yh ⟨hyh.1, hyh.2.trans hy.2⟩]
      have hint2 : (∫ yh in (0 : ℝ)..y, kernelYX lam y yh * (riemannSpatialOp Φ_d yh).1 +
            kernelYY lam y yh * (riemannSpatialOp Φ_d yh).2) =
          ∫ yh in (0 : ℝ)..y, kernelYX lam y yh * (Φ_state yh).1 +
            kernelYY lam y yh * (Φ_state yh).2 :=
        intervalIntegral.integral_congr_Ioo_of_le hy.1.le fun yh hyh ↦ by
          rw [hAd_eq yh ⟨hyh.1, hyh.2.trans hy.2⟩]
      rw [hint1, hint2]
    dsimp only [TΦ_d]; rw [hsi, hcongr]
  let rhs_dψ : ℝ → ℝ := fun x ↦
    (lam * ω x + targetCompanionFromRiemann (xhCoord x)
      (TΦ_state (xhCoord x)).1 (TΦ_state (xhCoord x)).2) / √x
  have hderiv_ψ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv ψ x = rhs_dψ x := fun x hx ↦ by
    have hd := deriv_targetDisp_eq_targetCompanion hTΦ_d_c1.1 hTΦ_d_c1.2 hx
    have hxh := xhCoord_mapsTo_Ioo hx
    have hs := hspatial_d (xhCoord x) hxh
    change √x * deriv ψ x = _ at hd
    rw [hs, targetCompanionFromRiemann_def, show (lam * (TΦ_d (xhCoord x)).1 +
        (TΦ_state (xhCoord x)).1 + (lam * (TΦ_d (xhCoord x)).2 + (TΦ_state (xhCoord x)).2)) /
        √(xhCoord x) = lam * ω x + targetCompanionFromRiemann (xhCoord x)
          (TΦ_state (xhCoord x)).1 (TΦ_state (xhCoord x)).2 by
        dsimp only [ω]; rw [targetCompanionFromRiemann_def, targetCompanionFromRiemann_def]; ring]
      at hd
    exact (eq_div_iff (Real.sqrt_pos.mpr hx.1).ne').mpr (by linarith)
  have hrhs_c1 : ContDiffOn ℝ 1 rhs_dψ (Set.Ioc (0 : ℝ) 1) := by
    have hc_comp := (targetDisp_contDiffOn_one hTΦ_s_c1.1 hTΦ_s_c1.2).2
    have hsq : ContDiffOn ℝ 1 (fun x : ℝ ↦ √x) (Set.Ioc (0 : ℝ) 1) :=
      ContDiffOn.sqrt contDiffOn_id fun x hx ↦ hx.1.ne'
    exact ((contDiffOn_const.mul hω_c1).add hc_comp).div hsq
      fun x hx ↦ (Real.sqrt_pos.mpr hx.1).ne'
  obtain ⟨hψ_c2, hψ_dw1⟩ := contDiffOn_two_of_contDiffOn_one_deriv_eq zero_lt_one hψ_c1 hrhs_c1
    hderiv_ψ
  let p_d : L2RiemannPair := dispRiemannLift c₀ hc₀ z
  let p_s : L2RiemannPair := riemannL2Equiv (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd))
  let p_acc : L2RiemannPair := riemannL2Equiv (WithLp.toLp 2 (g_v, -h_stiff))
  have hp_d_ae := riemannL2Equiv_comp_ae_eq_pointwise hw_ae hu_ae
  have hT_d := backstepTransform_ae_eq_pointwise lam (p := p_d) hp_d_ae.1 hp_d_ae.2
  have hp_s_ae := riemannL2Equiv_comp_ae_eq_pointwise hgrad_dw hvel
  have hT_s := backstepTransform_ae_eq_pointwise lam (p := p_s) hp_s_ae.1 hp_s_ae.2
  let dv_phys : ℝ → ℝ := fun x ↦ √x * deriv v_phys x
  let stiff_phys : ℝ → ℝ := fun x ↦ deriv (fun t ↦ t * deriv u_phys t) x
  let Φ_acc := riemannFromVelStrain (fun y ↦ dv_phys (xFromXh y)) (fun y ↦ stiff_phys (xFromXh y))
  let TΦ_acc := backstepTransformPointwise lam Φ_acc
  have hneg_stiff_ae : ((-h_stiff : L2Chain) : ℝ → ℝ) =ᵐ[μ01] stiff_phys := by
    filter_upwards [Lp.coeFn_neg h_stiff, hh_stiff] with x hn hh
    rw [hn, Pi.neg_apply, hh, neg_neg]
  have hp_acc_ae := riemannL2Equiv_comp_ae_eq_pointwise (f := g_v) (g := -h_stiff)
    hg_v hneg_stiff_ae
  have hT_acc := backstepTransform_ae_eq_pointwise lam (p := p_acc) hp_acc_ae.1 hp_acc_ae.2
  have hsp : shiftedStatePair c₀ hc₀ lam z =
      WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd) +
        lam • WithLp.toLp 2 (impulseWeightedOp z.snd, chainVToL2 c₀ hc₀ z.fst) := by
    rw [WithLp.ext_iff]; rfl
  let q_z : L2RiemannPair := backstepTransform lam p_s + lam • backstepTransform lam p_d
  have hz'_pair : targetShiftedPair c₀ hc₀ lam z = riemannL2Equiv.symm q_z := by
    rw [targetShiftedPair_apply, hsp, map_add, map_smul, map_add, map_smul]; rfl
  have hqz_ae : (q_z.fst : ℝ → ℝ) =ᵐ[μ02] (fun y ↦ (TΦ_state y).1 + lam * (TΦ_d y).1) ∧
      (q_z.snd : ℝ → ℝ) =ᵐ[μ02] (fun y ↦ (TΦ_state y).2 + lam * (TΦ_d y).2) := by
    constructor
    · filter_upwards [Lp.coeFn_add (backstepTransform lam p_s).fst
          (lam • (backstepTransform lam p_d).fst),
        Lp.coeFn_smul lam (backstepTransform lam p_d).fst, hT_s.1, hT_d.1] with y ha hs h1 h2
      change ((backstepTransform lam p_s).fst + lam • (backstepTransform lam p_d).fst :
        L2Riemann) y = _
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]
    · filter_upwards [Lp.coeFn_add (backstepTransform lam p_s).snd
          (lam • (backstepTransform lam p_d).snd),
        Lp.coeFn_smul lam (backstepTransform lam p_d).snd, hT_s.2, hT_d.2] with y ha hs h1 h2
      change ((backstepTransform lam p_s).snd + lam • (backstepTransform lam p_d).snd :
        L2Riemann) y = _
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h2]
  have hz'_grad : (chainVGrad c₀ hc₀ z'.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv ψ x := by
    have hsym := (riemannL2Equiv_symm_comp_ae_eq_pointwise
      (Φ := fun y ↦ ((TΦ_state y).1 + lam * (TΦ_d y).1, (TΦ_state y).2 + lam * (TΦ_d y).2))
      hqz_ae.1 hqz_ae.2).1
    rw [← hz'_pair] at hsym
    filter_upwards [hsym, ae_mem_Ioo_μ01_rapid] with x hx hm
    rw [augmentedBackstepEquiv_fst_grad]
    rw [hx, targetCompanionFromRiemann_def, hderiv_ψ x hm]
    dsimp only [rhs_dψ, ω]
    rw [targetCompanionFromRiemann_def, targetCompanionFromRiemann_def]
    have hsqx : √x ≠ 0 := (Real.sqrt_pos.mpr hm.1).ne'
    have hsqxh : √(xhCoord x) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hm.1))).ne'
    field_simp [hsqx, hsqxh]; ring
  have htr_all := trolley_eval_smooth c₀ hc₀ lam hu_c2 hgrad htrace hvel
  have hz'_trace : chainVTrace c₀ hc₀ z'.fst = ψ 1 := by
    rw [augmentedBackstepEquiv_fst_trace, htr_all.1]
    dsimp only [ψ]; rw [show xhCoord 1 = 2 by rw [xhCoord_def]; norm_num]
  have himp_stiff : impulseWeightedOp (-h_stiff) = chainVGrad c₀ hc₀ z.fst :=
    impulseWeightedOp_neg_stiff_eq_grad hu_c2 hgrad hh_stiff
  have hv_snd : chainVToL2 c₀ hc₀ v_V = z.snd := Lp.ext (hv_ae.trans hvel.symm)
  have hz'_snd : z'.snd = chainVToL2 c₀ hc₀ (z''.fst + lam • z'.fst) := by
    have hsum : dispBackstepPair c₀ hc₀ lam w_pair + lam • dispBackstepPair c₀ hc₀ lam z =
        targetShiftedPair c₀ hc₀ lam z := by
      have hrl : dispRiemannLift c₀ hc₀ w_pair + lam • dispRiemannLift c₀ hc₀ z =
          riemannL2Equiv (shiftedStatePair c₀ hc₀ lam z) := by
        rw [dispRiemannLift_apply, dispRiemannLift_apply]; dsimp only [w_pair]
        rw [WithLp.toLp_fst, WithLp.toLp_snd, himp_stiff, hv_snd, ← map_smul, ← map_add, ← hsp]
      rw [dispBackstepPair_apply, dispBackstepPair_apply, ← map_smul, ← map_add, ← map_smul,
        ← map_add, hrl, ← targetShiftedPair_apply]
    dsimp only [z', z'']
    rw [map_add, map_smul, augmentedBackstepEquiv_apply, augmentedBackstepEquiv_apply,
      chainVToL2_augmentedBackstepOp, chainVToL2_augmentedBackstepOp]
    change _ = (dispBackstepPair c₀ hc₀ lam w_pair + lam • dispBackstepPair c₀ hc₀ lam z).snd
    rw [hsum, augmentedBackstepOp_snd]
  have hAs_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 2, riemannSpatialOp Φ_state y = Φ_acc y := fun y hy ↦ by
    have hA := riemannSpatialOp_riemannFromVelStrain_comp hdu_c1 hv_c1 hy
    have hxy : xFromXh y ∈ Set.Ioo (0 : ℝ) 1 := xFromXh_mapsTo_Ioo hy
    have hIoc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 (xFromXh y) :=
      mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hxy⟩
    have hdu_diff : DifferentiableAt ℝ du_phys (xFromXh y) :=
      ((hdu_c1.differentiableOn one_ne_zero (xFromXh y)
        (Set.Ioo_subset_Ioc_self hxy)).differentiableAt hIoc)
    have hev : (fun t ↦ t * deriv u_phys t) =ᶠ[𝓝 (xFromXh y)] fun t ↦ √t * du_phys t := by
      filter_upwards [isOpen_Ioo.mem_nhds hxy] with t ht
      dsimp only [du_phys]
      rw [derivWithin_of_mem_nhds
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, ht⟩),
        ← mul_assoc, Real.mul_self_sqrt ht.1.le]
    have hd_prod : deriv (fun t ↦ √t * du_phys t) (xFromXh y) =
        1 / (2 * √(xFromXh y)) * du_phys (xFromXh y) +
          √(xFromXh y) * deriv du_phys (xFromXh y) :=
      ((Real.hasDerivAt_sqrt hxy.1.ne').mul hdu_diff.hasDerivAt).deriv
    have hstiff : √(xFromXh y) * deriv du_phys (xFromXh y) +
        du_phys (xFromXh y) / (2 * √(xFromXh y)) = stiff_phys (xFromXh y) := by
      dsimp only [stiff_phys]; rw [hev.deriv_eq, hd_prod]; ring
    dsimp only [Φ_state, Φ_acc, dv_phys] at hA ⊢
    rw [hA, riemannFromVelStrain_apply, riemannFromVelStrain_apply, hstiff]
  have hAs_int : IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ_state y).1)
        (Set.Ioo (0 : ℝ) 2) volume ∧
      IntegrableOn (fun y ↦ √y * (riemannSpatialOp Φ_state y).2)
        (Set.Ioo (0 : ℝ) 2) volume := by
    constructor
    · refine (hint_lp p_acc.fst).congr_fun_ae ?_
      filter_upwards [hp_acc_ae.1, ae_restrict_mem measurableSet_Ioo] with y hy hm
      rw [hAs_eq y hm, hy]
    · refine (hint_lp p_acc.snd).congr_fun_ae ?_
      filter_upwards [hp_acc_ae.2, ae_restrict_mem measurableSet_Ioo] with y hy hm
      rw [hAs_eq y hm, hy]
  have hspatial_s : ∀ y ∈ Set.Ioo (0 : ℝ) 2,
      riemannSpatialOp TΦ_state y =
        (lam * (TΦ_state y).1 + (TΦ_acc y).1, lam * (TΦ_state y).2 + (TΦ_acc y).2) := fun y hy ↦ by
    have hsi := backstepTransformPointwise_spatial_intertwining lam hΦ_s_c1.1 hΦ_s_c1.2
      hΦ_s_tip.1 hΦ_s_tip.2 hAs_int.1 hAs_int.2 hy
    have hcongr : backstepTransformPointwise lam (riemannSpatialOp Φ_state) y = TΦ_acc y := by
      dsimp only [TΦ_acc]; rw [backstepTransformPointwise_def, backstepTransformPointwise_def]
      rw [hAs_eq y hy]
      have hint1 : (∫ yh in (0 : ℝ)..y, kernelXX lam y yh * (riemannSpatialOp Φ_state yh).1 +
            kernelXY lam y yh * (riemannSpatialOp Φ_state yh).2) =
          ∫ yh in (0 : ℝ)..y, kernelXX lam y yh * (Φ_acc yh).1 +
            kernelXY lam y yh * (Φ_acc yh).2 :=
        intervalIntegral.integral_congr_Ioo_of_le hy.1.le fun yh hyh ↦ by
          rw [hAs_eq yh ⟨hyh.1, hyh.2.trans hy.2⟩]
      have hint2 : (∫ yh in (0 : ℝ)..y, kernelYX lam y yh * (riemannSpatialOp Φ_state yh).1 +
            kernelYY lam y yh * (riemannSpatialOp Φ_state yh).2) =
          ∫ yh in (0 : ℝ)..y, kernelYX lam y yh * (Φ_acc yh).1 +
            kernelYY lam y yh * (Φ_acc yh).2 :=
        intervalIntegral.integral_congr_Ioo_of_le hy.1.le fun yh hyh ↦ by
          rw [hAs_eq yh ⟨hyh.1, hyh.2.trans hy.2⟩]
      rw [hint1, hint2]
    dsimp only [TΦ_state]; rw [hsi, hcongr]
  let f1 : ℝ → ℝ := fun t ↦ √t * targetCompanionFromRiemann (xhCoord t)
    (TΦ_d (xhCoord t)).1 (TΦ_d (xhCoord t)).2
  let f2 : ℝ → ℝ := fun t ↦ √t * targetCompanionFromRiemann (xhCoord t)
    (TΦ_state (xhCoord t)).1 (TΦ_state (xhCoord t)).2
  have hderiv_flux : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun t ↦ t * deriv ψ t) x =
        targetDispFromRiemann (xhCoord x)
          ((TΦ_acc (xhCoord x)).1 + 2 * lam * (TΦ_state (xhCoord x)).1 +
            lam ^ 2 * (TΦ_d (xhCoord x)).1)
          ((TΦ_acc (xhCoord x)).2 + 2 * lam * (TΦ_state (xhCoord x)).2 +
            lam ^ 2 * (TΦ_d (xhCoord x)).2) := fun x hx ↦ by
    have hev : (fun t ↦ t * deriv ψ t) =ᶠ[𝓝 x] fun t ↦ lam * f1 t + f2 t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [hderiv_ψ t ht]
      dsimp only [rhs_dψ, f1, f2, ω]
      have hsqt : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
      let A := targetCompanionFromRiemann (xhCoord t) (TΦ_d (xhCoord t)).1 (TΦ_d (xhCoord t)).2
      let B := targetCompanionFromRiemann (xhCoord t) (TΦ_state (xhCoord t)).1
        (TΦ_state (xhCoord t)).2
      calc t * ((lam * A + B) / √t)
          = (√t * √t) * ((lam * A + B) / √t) := by rw [Real.mul_self_sqrt ht.1.le]
        _ = lam * (√t * A) + √t * B := by field_simp [hsqt]
    have hIoc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩
    have hsq_at : DifferentiableAt ℝ (fun t : ℝ ↦ √t) x :=
      (Real.hasDerivAt_sqrt hx.1.ne').differentiableAt
    have hd_at : DifferentiableAt ℝ f1 x := hsq_at.mul
      ((hω_c1.differentiableOn one_ne_zero x (Set.Ioo_subset_Ioc_self hx)).differentiableAt hIoc)
    have hs_at : DifferentiableAt ℝ f2 x := hsq_at.mul
      (((targetDisp_contDiffOn_one hTΦ_s_c1.1 hTΦ_s_c1.2).2.differentiableOn one_ne_zero x
        (Set.Ioo_subset_Ioc_self hx)).differentiableAt hIoc)
    have hlin : deriv (fun t ↦ lam * f1 t + f2 t) x = lam * deriv f1 x + deriv f2 x := by
      rw [deriv_fun_add (hd_at.const_mul lam) hs_at, deriv_const_mul lam hd_at]
    have hd1 := deriv_mul_targetCompanion_eq_targetDisp hTΦ_d_c1.1 hTΦ_d_c1.2 hx
    have hd2 := deriv_mul_targetCompanion_eq_targetDisp hTΦ_s_c1.1 hTΦ_s_c1.2 hx
    have hxh := xhCoord_mapsTo_Ioo hx
    rw [hev.deriv_eq, hlin]
    change lam * deriv f1 x + deriv f2 x = _
    rw [hd1, hd2, hspatial_d (xhCoord x) hxh, hspatial_s (xhCoord x) hxh,
      targetDispFromRiemann_def, targetDispFromRiemann_def, targetDispFromRiemann_def]
    ring
  have hw_sp : shiftedStatePair c₀ hc₀ lam w_pair =
      WithLp.toLp 2 (g_v, -h_stiff) + lam • WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd) := by
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ ?_
    · change chainVGrad c₀ hc₀ v_V + lam • impulseWeightedOp (-h_stiff) =
        g_v + lam • chainVGrad c₀ hc₀ z.fst
      rw [hv_grad, himp_stiff]
    · change -h_stiff + lam • chainVToL2 c₀ hc₀ v_V = -h_stiff + lam • z.snd
      rw [hv_snd]
  let q_acc : L2RiemannPair := backstepTransform lam p_acc +
    (2 * lam) • backstepTransform lam p_s + (lam ^ 2) • backstepTransform lam p_d
  have hacc_pair : targetShiftedPair c₀ hc₀ lam w_pair + lam • targetShiftedPair c₀ hc₀ lam z =
      riemannL2Equiv.symm q_acc := by
    simp only [targetShiftedPair_apply, hw_sp, hsp, q_acc, p_acc, p_s, p_d,
      dispRiemannLift_apply, map_add, map_smul]
    module
  have hcomp_ae (A B C : L2Riemann) (f g h : ℝ → ℝ)
      (hA : (A : ℝ → ℝ) =ᵐ[μ02] f) (hB : (B : ℝ → ℝ) =ᵐ[μ02] g) (hC : (C : ℝ → ℝ) =ᵐ[μ02] h) :
      ((A + (2 * lam) • B + (lam ^ 2) • C : L2Riemann) : ℝ → ℝ) =ᵐ[μ02]
        fun y ↦ f y + 2 * lam * g y + lam ^ 2 * h y := by
    filter_upwards [Lp.coeFn_add (A + (2 * lam) • B) ((lam ^ 2) • C),
      Lp.coeFn_add A ((2 * lam) • B), Lp.coeFn_smul (2 * lam) B, Lp.coeFn_smul (lam ^ 2) C,
      hA, hB, hC] with y ha1 ha2 hs1 hs2 h1 h2 h3
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h1, h2, h3]
  have hqacc_ae : (q_acc.fst : ℝ → ℝ) =ᵐ[μ02]
        (fun y ↦ (TΦ_acc y).1 + 2 * lam * (TΦ_state y).1 + lam ^ 2 * (TΦ_d y).1) ∧
      (q_acc.snd : ℝ → ℝ) =ᵐ[μ02]
        (fun y ↦ (TΦ_acc y).2 + 2 * lam * (TΦ_state y).2 + lam ^ 2 * (TΦ_d y).2) :=
    ⟨hcomp_ae _ _ _ _ _ _ hT_acc.1 hT_s.1 hT_d.1, hcomp_ae _ _ _ _ _ _ hT_acc.2 hT_s.2 hT_d.2⟩
  have hz''_stiff : (((-z''.snd - lam • z'.snd : L2Chain) : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ -deriv (fun t ↦ t * deriv ψ t) x) := by
    have hsym := (riemannL2Equiv_symm_comp_ae_eq_pointwise
      (Φ := fun y ↦ ((TΦ_acc y).1 + 2 * lam * (TΦ_state y).1 + lam ^ 2 * (TΦ_d y).1,
        (TΦ_acc y).2 + 2 * lam * (TΦ_state y).2 + lam ^ 2 * (TΦ_d y).2))
      hqacc_ae.1 hqacc_ae.2).2
    rw [← hacc_pair] at hsym
    have hneg_eq : (-z''.snd - lam • z'.snd : L2Chain) =
        -(targetShiftedPair c₀ hc₀ lam w_pair + lam • targetShiftedPair c₀ hc₀ lam z).snd := by
      dsimp only [z', z'']
      rw [augmentedBackstepEquiv_snd, augmentedBackstepEquiv_snd, WithLp.add_snd, WithLp.smul_snd]
      abel
    rw [hneg_eq]
    filter_upwards [Lp.coeFn_neg
        (targetShiftedPair c₀ hc₀ lam w_pair + lam • targetShiftedPair c₀ hc₀ lam z).snd,
      hsym, ae_mem_Ioo_μ01_rapid] with x hn hs hm
    rw [hn, Pi.neg_apply, hs, hderiv_flux x hm]
  refine ⟨v_V, ψ, hv_grad, hv_trace, hv_ae, hψ_c2, hz'_grad, hz'_trace, hz'_snd, hz''_stiff, ?_⟩
  have hbc1 : derivWithin ψ (Set.Ioc (0 : ℝ) 1) 1 =
      lam * ω 1 + targetCompanionFromRiemann 2 (TΦ_state 2).1 (TΦ_state 2).2 := by
    rw [hψ_dw1]; dsimp only [rhs_dψ]
    rw [Real.sqrt_one, div_one, show xhCoord 1 = 2 by rw [xhCoord_def]; norm_num]
  rw [hbc1]; dsimp only [ψ, ω]
  rw [show xhCoord 1 = 2 by rw [xhCoord_def]; norm_num, ← htr_all.1, ← htr_all.2.1,
    htr_all.2.2.2.2]
  have hiff := rapidFeedbackLaw_iff_targetBC c₀ lam (trolleyPsi c₀ hc₀ lam z)
    (trolleyOmega c₀ hc₀ lam z) (derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1) (v_phys 1)
    (trolleyStateI1 c₀ hc₀ lam z) (trolleyStateI2 c₀ hc₀ lam z)
  have heq : (Real.cosh (2 * lam) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 +
        Real.sinh (2 * lam) * v_phys 1 -
        (Real.exp (2 * lam) * trolleyStateI1 c₀ hc₀ lam z +
          Real.exp (-2 * lam) * trolleyStateI2 c₀ hc₀ lam z) / √2) +
      lam * trolleyOmega c₀ hc₀ lam z + c₀ * trolleyPsi c₀ hc₀ lam z = 0 ↔
      lam * trolleyOmega c₀ hc₀ lam z +
        (Real.cosh (2 * lam) * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 +
          Real.sinh (2 * lam) * v_phys 1 -
          (Real.exp (2 * lam) * trolleyStateI1 c₀ hc₀ lam z +
            Real.exp (-2 * lam) * trolleyStateI2 c₀ hc₀ lam z) / √2) =
        -c₀ * trolleyPsi c₀ hc₀ lam z := by
    constructor <;> intro h <;> linarith
  rw [← heq]
  exact hiff

/-! ### Section 1: Smooth Closed-Loop PDE Domain, Generator Action, and Distributed Gains -/

section SmoothClosedLoopPDE

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Smooth closed-loop domain characterization (`\label{thm:rapid}`, `\eqref{eq:rapidfb}`,
`\eqref{eq:tip}`): for a state `z = (u, v) ∈ ChainStateSpace c₀ hc₀` represented by smooth
profiles `u_phys ∈ C²((0, 1])` and `v_phys ∈ C¹((0, 1])` with `(x u_x)_x ∈ L²(0, 1)` and
`√x v_x ∈ L²(0, 1)`, `z ∈ D(closedLoopGen lam)` holds iff `lim_{x→0⁺} x u_x(x) = 0` and
`u_x(1)` obeys the rapid stabilization feedback law \eqref{eq:rapidfb}. -/
theorem closedLoopGen_smooth_iff (lam : ℝ) {u_phys v_phys : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    {z : ChainStateSpace c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    (htrace : chainVTrace c₀ hc₀ z.fst = u_phys 1)
    (hvel : (z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys)
    {h_stiff g_v : L2Chain}
    (hh_stiff : (h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x)
    (hg_v : (g_v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv v_phys x) :
    z ∈ (closedLoopGen c₀ hc₀ lam).domain ↔
      Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] 0) (𝓝 0) ∧
        derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 =
          rapidFeedbackLaw c₀ lam (trolleyPsi c₀ hc₀ lam z)
            (trolleyOmega c₀ hc₀ lam z) (v_phys 1)
            (trolleyStateI1 c₀ hc₀ lam z) (trolleyStateI2 c₀ hc₀ lam z) := by
  obtain ⟨v_V, ψ, _, _, _, hψ_c2, hz'_grad, hz'_trace, hz'_snd, hz''_stiff, hbc_iff⟩ :=
    backstep_smooth_setup c₀ hc₀ lam hu_c2 hv_c1 hgrad htrace hvel hh_stiff hg_v
  have htip_u : Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_deriv_nhdsGT_zero hu_c2 hgrad hh_stiff
  let z' := augmentedBackstepEquiv c₀ hc₀ lam z
  let w_pair : ChainStateSpace c₀ hc₀ := WithLp.toLp 2 (v_V, -h_stiff)
  let z'' := augmentedBackstepEquiv c₀ hc₀ lam w_pair
  rw [mem_closedLoopGen_domain_iff, mem_targetWaveGen_domain_iff]
  change (chainVToL2 c₀ hc₀ z'.fst ∈ (chainStiffnessL c₀ hc₀).domain ∧
      z'.snd ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap) ↔ _
  have hrng : z'.snd ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap :=
    ⟨z''.fst + lam • z'.fst, hz'_snd.symm⟩
  have hbc_dom : chainVToL2 c₀ hc₀ z'.fst ∈ (chainStiffnessL c₀ hc₀).domain ↔
      derivWithin ψ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * ψ 1 := by
    constructor
    · intro hdom
      exact (chainStiffnessL_smooth_characterization c₀ hc₀ hψ_c2 hz'_grad hz'_trace hz''_stiff
        hdom).2.1
    · intro hbc_ψ
      exact (mem_chainStiffnessL_of_smooth c₀ hc₀ hψ_c2 hz'_grad hz'_trace hz''_stiff hbc_ψ).1
  constructor
  · rintro ⟨hdom, _⟩
    exact ⟨htip_u, hbc_iff.mp (hbc_dom.mp hdom)⟩
  · rintro ⟨_, hfb⟩
    exact ⟨hbc_dom.mpr (hbc_iff.mpr hfb), hrng⟩

/-- Concrete PDE action of `closedLoopGen` on smooth domain elements (`\label{thm:rapid}`):
for `z = (u, v) ∈ D(closedLoopGen lam)` represented by `(u_phys, v_phys)`,
`closedLoopGen lam z = (v, (x u_x)_x)`. -/
theorem closedLoopGen_smooth_apply (lam : ℝ) {u_phys v_phys : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    {z : ChainStateSpace c₀ hc₀} (hz : z ∈ (closedLoopGen c₀ hc₀ lam).domain)
    (hgrad : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    (htrace : chainVTrace c₀ hc₀ z.fst = u_phys 1)
    (hvel : (z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys)
    {h_stiff g_v : L2Chain}
    (hh_stiff : (h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x)
    (hg_v : (g_v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv v_phys x) :
    ∃ v_V : ChainV c₀ hc₀,
      chainVGrad c₀ hc₀ v_V = g_v ∧
      chainVTrace c₀ hc₀ v_V = v_phys 1 ∧
      (chainVToL2 c₀ hc₀ v_V : ℝ → ℝ) =ᵐ[μ01] v_phys ∧
      closedLoopGen c₀ hc₀ lam ⟨z, hz⟩ = WithLp.toLp 2 (v_V, -h_stiff) := by
  obtain ⟨v_V, ψ, hv_grad, hv_trace, hv_ae, hψ_c2, hz'_grad, hz'_trace, hz'_snd, hz''_stiff, _⟩ :=
    backstep_smooth_setup c₀ hc₀ lam hu_c2 hv_c1 hgrad htrace hvel hh_stiff hg_v
  refine ⟨v_V, hv_grad, hv_trace, hv_ae, ?_⟩
  let T := augmentedBackstepEquiv c₀ hc₀ lam
  let z' := T z
  let w_pair : ChainStateSpace c₀ hc₀ := WithLp.toLp 2 (v_V, -h_stiff)
  let z'' := T w_pair
  have hTz : z' ∈ (targetWaveGen c₀ hc₀).domain :=
    (mem_closedLoopGen_domain_iff c₀ hc₀ lam).mp hz
  have hu' : chainVToL2 c₀ hc₀ z'.fst ∈ (chainStiffnessL c₀ hc₀).domain :=
    ((mem_targetWaveGen_domain_iff c₀ hc₀).mp hTz).1
  have hL := (chainStiffnessL_smooth_characterization c₀ hc₀ hψ_c2 hz'_grad hz'_trace hz''_stiff
    hu').2.2
  have htarget_eq : targetWaveGen c₀ hc₀ ⟨z', hTz⟩ = z'' + lam • z' := by
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ ?_
    · refine chainVToL2_injective c₀ hc₀ ?_
      change chainVToL2 c₀ hc₀ (targetWaveGen c₀ hc₀ ⟨z', hTz⟩).fst =
        chainVToL2 c₀ hc₀ (z'' + lam • z').fst
      rw [targetWaveGen_apply_fst]
      exact hz'_snd
    · change (targetWaveGen c₀ hc₀ ⟨z', hTz⟩).snd = (z'' + lam • z').snd
      rw [targetWaveGen_apply_snd, hL]
      rw [WithLp.add_snd, WithLp.smul_snd]
      abel
  rw [closedLoopGen_apply]
  change T.symm (targetWaveGen c₀ hc₀ ⟨z', hTz⟩) - lam • z = w_pair
  rw [htarget_eq, map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  abel

/-- Distributed-gain form of the closed-loop generator domain condition (`\eqref{eq:rapidfb}`):
when `y_phys` continuously extends `√x u_x` to `[0, 1]` and `v_phys` is continuous on `[0, 1]`,
the feedback law in `closedLoopGen_smooth_iff` evaluates explicitly as the collocated mismatched
impedance `-tanh(2λ) u_t(1)` plus the distributed velocity and strain integrals of
`gainVelTrue` and `gainStrainTrue` (`y_phys x / √x = u_x(x)` on `(0, 1]`). -/
theorem closedLoopGen_smooth_integral_gains (lam : ℝ) {u_phys v_phys y_phys : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1))
    (hv_c1 : ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1))
    (hv_c0 : ContinuousOn v_phys (Set.Icc (0 : ℝ) 1))
    (hy_c : ContinuousOn y_phys (Set.Icc (0 : ℝ) 1))
    (hy_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1, y_phys x = √x * derivWithin u_phys (Set.Ioc (0 : ℝ) 1) x)
    {z : ChainStateSpace c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x)
    (htrace : chainVTrace c₀ hc₀ z.fst = u_phys 1)
    (hvel : (z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys)
    {h_stiff g_v : L2Chain}
    (hh_stiff : (h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x)
    (hg_v : (g_v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv v_phys x) :
    z ∈ (closedLoopGen c₀ hc₀ lam).domain ↔
      Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] 0) (𝓝 0) ∧
        derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 =
          -(c₀ / Real.cosh (2 * lam)) * trolleyPsi c₀ hc₀ lam z -
            (lam / Real.cosh (2 * lam)) * trolleyOmega c₀ hc₀ lam z -
            Real.tanh (2 * lam) * v_phys 1 +
            ∫ x in (0 : ℝ)..1, gainVelTrue lam x * v_phys x +
              gainStrainTrue lam x * (y_phys x / √x) := by
  have hy_ae : (chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ y_phys (xFromXh (xhCoord x)) := by
    filter_upwards [hgrad, ae_mem_Ioo_μ01_rapid] with x hg hm
    rw [hg, xFromXh_xhCoord hm.1.le, hy_eq x (Set.Ioo_subset_Ioc_self hm),
      derivWithin_of_mem_nhds
        (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hm⟩)]
  have hv_ae : (z.snd : ℝ → ℝ) =ᵐ[μ01] fun x ↦ v_phys (xFromXh (xhCoord x)) := by
    filter_upwards [hvel, ae_mem_Ioo_μ01_rapid] with x hv hm
    rw [hv, xFromXh_xhCoord hm.1.le]
  have hI1 : trolleyStateI1 c₀ hc₀ lam z =
      riemannFeedbackI1 lam (fun yh ↦ y_phys (xFromXh yh)) (fun yh ↦ v_phys (xFromXh yh)) := by
    rw [trolleyStateI1_apply]
    exact trolleyI1_riemannL2Equiv_of_ae lam hy_ae hv_ae
  have hI2 : trolleyStateI2 c₀ hc₀ lam z =
      riemannFeedbackI2 lam (fun yh ↦ y_phys (xFromXh yh)) (fun yh ↦ v_phys (xFromXh yh)) := by
    rw [trolleyStateI2_apply]
    exact trolleyI2_riemannL2Equiv_of_ae lam hy_ae hv_ae
  have hgains := rapidFeedbackLaw_eq_integral_gains c₀ lam (trolleyPsi c₀ hc₀ lam z)
    (trolleyOmega c₀ hc₀ lam z) hy_c hv_c0
  rw [closedLoopGen_smooth_iff c₀ hc₀ lam hu_c2 hv_c1 hgrad htrace hvel hh_stiff hg_v,
    hI1, hI2, hgains]

end SmoothClosedLoopPDE

/-! ### Section 2: Target Classical Correspondence, Convergence, and Unified Theorem 1 -/

section RapidStabilizationMain

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Exponentially rescaled classical correspondence (`\label{thm:rapid}`,
`chain05.tex:444-448`): if `u` is a classical solution of the closed-loop Cauchy problem
`closedLoopGen lam` starting at `z ∈ D(closedLoopGen lam)`, then
`φ(t) = e^{λ t} augmentedBackstepEquiv lam (u t)` is a classical solution of the conservative
target wave problem `targetWaveGen`, and the augmented target norm satisfies
`‖augmentedBackstepEquiv lam (u t)‖ = e^{-λ t} ‖augmentedBackstepEquiv lam z‖` identically for
all `t ≥ 0`. -/
theorem isClassicalSolution_targetWaveGen_of_closedLoop (lam : ℝ)
    {z : ChainStateSpace c₀ hc₀} {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam) z u) :
    TauCeti.Semigroups.IsClassicalSolution (targetWaveGen c₀ hc₀)
        (augmentedBackstepEquiv c₀ hc₀ lam z)
        (fun t ↦ Real.exp (lam * t) • augmentedBackstepEquiv c₀ hc₀ lam (u t)) ∧
      ∀ t ≥ 0,
        ‖augmentedBackstepEquiv c₀ hc₀ lam (u t)‖ =
          Real.exp (-lam * t) * ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ := by
  let T := augmentedBackstepEquiv c₀ hc₀ lam
  let φ : ℝ → ChainStateSpace c₀ hc₀ := fun t ↦ Real.exp (lam * t) • T (u t)
  have hz_dom : T z ∈ (targetWaveGen c₀ hc₀).domain := by
    have hz_u0 : u 0 ∈ (closedLoopGen c₀ hc₀ lam).domain := hu.mem_domain le_rfl
    rw [hu.apply_zero] at hz_u0
    exact (mem_closedLoopGen_domain_iff c₀ hc₀ lam).mp hz_u0
  have hφ_eq : ∀ t : ℝ, 0 ≤ t → φ t = targetConservativeGroup c₀ hc₀ t (T z) := fun t ht ↦ by
    dsimp only [φ]
    rw [isClassicalSolution_closedLoop_unique c₀ hc₀ lam hu ht,
      closedLoopSemigroup_realOperator_apply, ContinuousLinearEquiv.apply_symm_apply,
      targetDampedSemigroup_realOperator_of_nonneg, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
    exact ht
  have hcl_cons := isClassicalSolution_targetConservativeGroup c₀ hc₀ ⟨T z, hz_dom⟩
  rcases (TauCeti.Semigroups.isClassicalSolution_iff).mp hcl_cons with
    ⟨_, u', hu'_cont, hu'_deriv⟩
  have hcl_φ : TauCeti.Semigroups.IsClassicalSolution (targetWaveGen c₀ hc₀) (T z) φ := by
    refine (TauCeti.Semigroups.isClassicalSolution_iff).mpr ?_
    refine ⟨by simp [φ, hu.apply_zero], u', hu'_cont, fun t ht ↦ ?_⟩
    obtain ⟨hut, hder, heq⟩ := hu'_deriv t ht
    have hφ_ev : φ =ᶠ[𝓝[Set.Ici 0] t] fun s ↦ targetConservativeGroup c₀ hc₀ s (T z) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hφ_eq s hs
    have hut_φ : φ t ∈ (targetWaveGen c₀ hc₀).domain := by rw [hφ_eq t ht]; exact hut
    refine ⟨hut_φ, hder.congr_of_eventuallyEq hφ_ev (hφ_eq t ht), ?_⟩
    rw [heq]
    exact congrArg (targetWaveGen c₀ hc₀) (Subtype.ext (hφ_eq t ht).symm)
  refine ⟨hcl_φ, fun t ht ↦ ?_⟩
  rw [isClassicalSolution_closedLoop_unique c₀ hc₀ lam hu ht,
    closedLoopSemigroup_realOperator_apply, ContinuousLinearEquiv.apply_symm_apply,
    norm_targetDampedSemigroup_apply c₀ hc₀ lam ht]

/-- Asymptotic convergence to zero (`\label{thm:rapid}`): for `λ > 0`, along every mild solution
`u` of `closedLoopGen lam`, the energy norm `‖u t‖`, the `L²(0, 1)` displacement
`‖chainVToL2 (u t).fst‖`, and the trolley displacement `|chainVTrace (u t).fst|` all tend to `0`
as `t → ∞`. -/
theorem isMildSolution_closedLoop_tendsto_zero (lam : ℝ) (hlam : 0 < lam)
    {z : ChainStateSpace c₀ hc₀} {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u) :
    Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖chainVToL2 c₀ hc₀ (u t).fst‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ |chainVTrace c₀ hc₀ (u t).fst|) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  have hnorm0 : Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun t ↦ closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t) * ‖u 0‖)
        ?_ ?_ ?_)
    · filter_upwards with _; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_norm]
      exact isMildSolution_closedLoop_decay c₀ hc₀ lam hu ht
    · simpa [mul_zero, zero_mul] using
        (tendsto_const_nhds.mul hexp0).mul tendsto_const_nhds
  have hdisp0 : Tendsto (fun t ↦ ‖chainVToL2 c₀ hc₀ (u t).fst‖) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun t ↦ √2 * (1 + 1 / √c₀) * closedLoopDecayConst c₀ hc₀ lam *
          Real.exp (-lam * t) * ‖u 0‖) ?_ ?_ ?_)
    · filter_upwards with _; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_norm]
      exact disp_decay_of_isMildSolution c₀ hc₀ lam hu ht
    · simpa [mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul hexp0).mul tendsto_const_nhds)
  have htr0 : Tendsto (fun t ↦ |chainVTrace c₀ hc₀ (u t).fst|) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun t ↦ (1 / √c₀) * ‖u t‖) ?_ ?_ ?_)
    · filter_upwards with _; exact norm_nonneg _
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_abs]
      refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
      rw [sq_abs, mul_pow, one_div_pow, Real.sq_sqrt hc₀.le, one_div_mul_eq_div, le_div_iff₀ hc₀,
        norm_sq_chainStateSpace]
      nlinarith [sq_nonneg ‖chainVGrad c₀ hc₀ (u t).fst‖, sq_nonneg ‖(u t).snd‖]
    · simpa [mul_zero] using tendsto_const_nhds.mul hnorm0
  exact ⟨hnorm0, hdisp0, htr0⟩

/-- Explicit `\eqref{eq:normc0}` squared-norm form of `\eqref{eq:ratedecay}` for every mild
solution of the closed loop. -/
theorem norm_sq_eq_normc0_closedLoop_decay (lam : ℝ) {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖chainVGrad c₀ hc₀ (u t).fst‖ ^ 2 + ‖(u t).snd‖ ^ 2 +
        c₀ * (chainVTrace c₀ hc₀ (u t).fst) ^ 2 ≤
      (closedLoopDecayConst c₀ hc₀ lam * Real.exp (-lam * t)) ^ 2 *
        (‖chainVGrad c₀ hc₀ (u 0).fst‖ ^ 2 + ‖(u 0).snd‖ ^ 2 +
          c₀ * (chainVTrace c₀ hc₀ (u 0).fst) ^ 2) := by
  rw [← norm_sq_chainStateSpace c₀ hc₀ (u t), ← norm_sq_chainStateSpace c₀ hc₀ (u 0)]
  have hdec := isMildSolution_closedLoop_decay c₀ hc₀ lam hu ht
  have hsq := pow_le_pow_left₀ (norm_nonneg (u t)) hdec 2
  simpa only [mul_pow] using hsq

end RapidStabilizationMain

/-- Vanishing of the distributed strain feedback gain at the free end (`\label{fig:gains}`,
`chain05.tex:729`): $g_2^{\lambda,\mathrm{true}}(0) = 0$. -/
theorem gainStrainTrue_zero (lam : ℝ) : gainStrainTrue lam 0 = 0 := by
  change √0 * _ / _ = 0
  simp

/-- **Theorem 1: Rapid Stabilization** (`\label{thm:rapid}`, `\eqref{eq:rapidfb}`,
`\eqref{eq:ratedecay}`, `\eqref{eq:normc0}`, `chain05.tex:416-427`):
For every prescribed decay rate `λ > 0` and trolley spring stiffness `c₀ > 0`:
1. The singular kernel system \eqref{eq:Ksystem}--\eqref{eq:branchcond} admits a unique solution
   satisfying the Frobenius bound `|K| ≤ C_λ √(ŷ/x̂)`, inducing boundedly invertible Volterra and
   augmented backstepping equivalences `backstepTransformEquiv lam` and
   `augmentedBackstepEquiv c₀ hc₀ lam` (`𝒯_λ⁻¹ = 𝒯_{-λ}`, `N_u ≍ N_ψ`, \eqref{eq:normequiv}).
2. `backstepTransformPointwise lam` intertwines the heavy-chain Riemann system \eqref{eq:sys} with
   the exponentially damped target \eqref{eq:tgt}, and the target spring boundary condition
   \eqref{eq:tgtbc} holds iff `u_x(1)` obeys the rapid feedback law \eqref{eq:rapidfb}.
3. On smooth `C²((0, 1]) × C¹((0, 1])` states, `z ∈ D(closedLoopGen lam)` iff the free-end
   condition `lim_{x→0⁺} x u_x(x) = 0` and \eqref{eq:rapidfb} hold, acting by `(v, (x u_x)_x)`.
4. The closed-loop Cauchy problem generates a $C_0$-semigroup `closedLoopSemigroup` with unique mild
   solutions for every initial state in `ChainStateSpace c₀ hc₀` and unique classical solutions for
   every initial state in `D(closedLoopGen lam)`.
5. Mild solutions obey \eqref{eq:ratedecay}, `‖(u, u_t)(t)‖ ≤ M_{λ,c₀} e^{-λ t} ‖(u, u_t)(0)‖`,
   with `M_{λ,c₀} ≥ 1` in the \eqref{eq:normc0} energy norm, together with `L²(0, 1)` displacement
   decay and asymptotic convergence of state, displacement, and trolley trace to zero as `t → ∞`
   (and zero non-trivial static equilibria by `static_equilibrium_unique`). -/
theorem rapid_stabilization {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam : 0 < lam) :
    (∃ C > 0, (∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
        |kernelXX lam xh yh| + |kernelXY lam xh yh| +
          |kernelYX lam xh yh| + |kernelYY lam xh yh| ≤ C * √(yh / xh)) ∧
      (backstepTransformEquiv lam).symm = backstepTransformEquiv (-lam) ∧
      (augmentedBackstepEquiv c₀ hc₀ lam).symm = augmentedBackstepEquiv c₀ hc₀ (-lam) ∧
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ z : ChainStateSpace c₀ hc₀,
        K₁ * ‖z‖ ^ 2 ≤ ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ∧
          ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ≤ K₂ * ‖z‖ ^ 2) ∧
    ((∀ {T : ℝ} {Φ Φt : ℝ → ℝ → ℝ × ℝ},
        ContinuousOn (fun q : ℝ × ℝ ↦ (√q.1 * (Φ q.1 q.2).1, √q.1 * (Φ q.1 q.2).2))
          (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T) →
        ContinuousOn (fun q : ℝ × ℝ ↦ (√q.1 * (Φt q.1 q.2).1, √q.1 * (Φt q.1 q.2).2))
          (Set.Icc (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) T) →
        (∀ xh ∈ Set.Ioo (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun s ↦ (Φ xh s).1) (Φt xh t).1 t ∧
            HasDerivAt (fun s ↦ (Φ xh s).2) (Φt xh t).2 t) →
        (∀ xh ∈ Set.Icc (0 : ℝ) 2, ∀ t ∈ Set.Ioo (0 : ℝ) T,
          HasDerivAt (fun s ↦ √xh * (Φ xh s).1) (√xh * (Φt xh t).1) t ∧
            HasDerivAt (fun s ↦ √xh * (Φ xh s).2) (√xh * (Φt xh t).2) t) →
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          ContDiffOn ℝ 1 (fun xh ↦ (Φ xh t).1) (Set.Ioc (0 : ℝ) 2) ∧
          ContDiffOn ℝ 1 (fun xh ↦ (Φ xh t).2) (Set.Ioc (0 : ℝ) 2)) →
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          Tendsto (fun y ↦ √y * (Φ y t).1) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun y ↦ √y * (Φ y t).2) (𝓝[>] 0) (𝓝 0)) →
        (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
          (Φt xh t).1 = (riemannSpatialOp (fun y ↦ Φ y t) xh).1 ∧
          (Φt xh t).2 = (riemannSpatialOp (fun y ↦ Φ y t) xh).2) →
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          IntegrableOn (fun y ↦ √y * (riemannSpatialOp (fun z ↦ Φ z t) y).1)
            (Set.Ioo (0 : ℝ) 2) volume ∧
          IntegrableOn (fun y ↦ √y * (riemannSpatialOp (fun z ↦ Φ z t) y).2)
            (Set.Ioo (0 : ℝ) 2) volume) →
        ∀ {xh t : ℝ}, xh ∈ Set.Ioo (0 : ℝ) 2 → t ∈ Set.Ioo (0 : ℝ) T →
          let TΦ : ℝ → ℝ → ℝ × ℝ := fun y s ↦ backstepTransformPointwise lam (fun z ↦ Φ z s) y
          HasDerivAt (fun s ↦ (TΦ xh s).1)
            (deriv (fun y ↦ (TΦ y t).1) xh + (TΦ xh t).2 / (2 * xh) - lam * (TΦ xh t).1) t ∧
          HasDerivAt (fun s ↦ (TΦ xh s).2)
            (-deriv (fun y ↦ (TΦ y t).2) xh - (TΦ xh t).1 / (2 * xh) - lam * (TΦ xh t).2) t) ∧
      ∀ psi1 omega1 ux1 ut1 I1 I2 : ℝ,
        (Real.cosh (2 * lam) * ux1 + Real.sinh (2 * lam) * ut1 -
            (Real.exp (2 * lam) * I1 + Real.exp (-2 * lam) * I2) / √2) +
            lam * omega1 + c₀ * psi1 = 0 ↔
          ux1 = rapidFeedbackLaw c₀ lam psi1 omega1 ut1 I1 I2) ∧
    (∀ {u_phys v_phys : ℝ → ℝ},
      ContDiffOn ℝ 2 u_phys (Set.Ioc (0 : ℝ) 1) →
      ContDiffOn ℝ 1 v_phys (Set.Ioc (0 : ℝ) 1) →
      ∀ {z : ChainStateSpace c₀ hc₀},
      ((chainVGrad c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv u_phys x) →
      chainVTrace c₀ hc₀ z.fst = u_phys 1 →
      ((z.snd : ℝ → ℝ) =ᵐ[μ01] v_phys) →
      ∀ {h_stiff g_v : L2Chain},
      ((h_stiff : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv u_phys t) x) →
      ((g_v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv v_phys x) →
      (z ∈ (closedLoopGen c₀ hc₀ lam).domain ↔
        Tendsto (fun x ↦ x * deriv u_phys x) (𝓝[>] 0) (𝓝 0) ∧
          derivWithin u_phys (Set.Ioc (0 : ℝ) 1) 1 =
            rapidFeedbackLaw c₀ lam (trolleyPsi c₀ hc₀ lam z)
              (trolleyOmega c₀ hc₀ lam z) (v_phys 1)
              (trolleyStateI1 c₀ hc₀ lam z) (trolleyStateI2 c₀ hc₀ lam z)) ∧
      (∀ hz : z ∈ (closedLoopGen c₀ hc₀ lam).domain,
        ∃ v_V : ChainV c₀ hc₀,
          chainVGrad c₀ hc₀ v_V = g_v ∧
          chainVTrace c₀ hc₀ v_V = v_phys 1 ∧
          (chainVToL2 c₀ hc₀ v_V : ℝ → ℝ) =ᵐ[μ01] v_phys ∧
          closedLoopGen c₀ hc₀ lam ⟨z, hz⟩ = WithLp.toLp 2 (v_V, -h_stiff))) ∧
    ((∀ z : ChainStateSpace c₀ hc₀,
        TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z
          (fun t ↦ (closedLoopSemigroup c₀ hc₀ lam).realOperator t z) ∧
        ∀ u : ℝ → ChainStateSpace c₀ hc₀,
          TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u →
          ∀ t ≥ 0, u t = (closedLoopSemigroup c₀ hc₀ lam).realOperator t z) ∧
      (∀ z : (closedLoopGen c₀ hc₀ lam).domain,
        TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam)
          (z : ChainStateSpace c₀ hc₀)
          (fun t ↦ (closedLoopSemigroup c₀ hc₀ lam).realOperator t (z : ChainStateSpace c₀ hc₀)) ∧
        ∀ u : ℝ → ChainStateSpace c₀ hc₀,
          TauCeti.Semigroups.IsClassicalSolution (closedLoopGen c₀ hc₀ lam)
            (z : ChainStateSpace c₀ hc₀) u →
          ∀ t ≥ 0, u t =
            (closedLoopSemigroup c₀ hc₀ lam).realOperator t (z : ChainStateSpace c₀ hc₀))) ∧
    (∃ M ≥ 1, ∀ (z : ChainStateSpace c₀ hc₀) (u : ℝ → ChainStateSpace c₀ hc₀),
      TauCeti.Semigroups.IsMildSolution (closedLoopGen c₀ hc₀ lam) z u →
      (∀ t ≥ 0, ‖u t‖ ≤ M * Real.exp (-lam * t) * ‖u 0‖ ∧
        ‖chainVToL2 c₀ hc₀ (u t).fst‖ ≤
          √2 * (1 + 1 / √c₀) * M * Real.exp (-lam * t) * ‖u 0‖) ∧
      Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖chainVToL2 c₀ hc₀ (u t).fst‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ |chainVTrace c₀ hc₀ (u t).fst|) atTop (𝓝 0)) ∧
    (∀ c : ℝ,
      let u : ℝ → ℝ := fun x ↦ c * Real.besselI 0 (2 * lam * √x)
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun t ↦ t * deriv u t) x = lam ^ 2 * u x) ∧
      Tendsto (fun x ↦ x * deriv u x) (𝓝[>] 0) (𝓝 0) ∧
      (derivWithin u (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * u 1 → c = 0)) := by
  obtain ⟨_, _, _, _, C, hCpos, hC⟩ := kernel_well_posedness lam
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := norm_equiv_targetState c₀ hc₀ lam
  refine ⟨⟨C, hCpos, hC, backstepTransformEquiv_symm lam, augmentedBackstepEquiv_symm c₀ hc₀ lam,
      K₁, K₂, hK₁, hK₂, hK⟩,
    ⟨fun {T Φ Φt} h1 h2 h3 h4 h5 h6 h7 h8 {xh t} hx ht ↦
        backstepTransformPointwise_intertwining lam h1 h2 h3 h4 h5 h6 h7 h8 hx ht,
      fun psi1 omega1 ux1 ut1 I1 I2 ↦
        rapidFeedbackLaw_iff_targetBC c₀ lam psi1 omega1 ux1 ut1 I1 I2⟩,
    fun {u_phys v_phys} hu hv {z} hgrad htr hvel {h_stiff g_v} hstiff hgv ↦
      ⟨closedLoopGen_smooth_iff c₀ hc₀ lam hu hv hgrad htr hvel hstiff hgv,
        fun hz ↦ closedLoopGen_smooth_apply c₀ hc₀ lam hu hv hz hgrad htr hvel hstiff hgv⟩,
    ⟨fun z ↦ ⟨isMildSolution_closedLoop c₀ hc₀ lam z,
        fun u hu t ht ↦ isMildSolution_closedLoop_unique c₀ hc₀ lam hu ht⟩,
      fun z ↦ ⟨isClassicalSolution_closedLoop c₀ hc₀ lam z,
        fun u hu t ht ↦ isClassicalSolution_closedLoop_unique c₀ hc₀ lam hu ht⟩⟩,
    ⟨closedLoopDecayConst c₀ hc₀ lam, one_le_closedLoopDecayConst c₀ hc₀ lam,
      fun z u hu ↦ ⟨fun t ht ↦ ⟨isMildSolution_closedLoop_decay c₀ hc₀ lam hu ht,
          disp_decay_of_isMildSolution c₀ hc₀ lam hu ht⟩,
        isMildSolution_closedLoop_tendsto_zero c₀ hc₀ lam hlam hu⟩⟩,
    fun c ↦ static_equilibrium_unique hc₀ hlam⟩

end Papers.arxiv_2609_14947

