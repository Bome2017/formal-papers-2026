module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilhan Kim, "Information-Geometric
   Decomposition of Generalization Error in Unsupervised Learning", arXiv:2604.12340 (v1),
   https://arxiv.org/abs/2604.12340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12340.EpsilonPCAModel
public import Papers.arxiv_2604_12340.MarchenkoPasturAsymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Generalization Error, Optimal Cutoff, and Three-Regime Phase Diagram

This module formalizes Sections 4.4 and 4.5 of Gilhan Kim, *Information-Geometric Decomposition of
Generalization Error in Unsupervised Learning* (`arXiv:2604.12340v1`):

1. **Asymptotic generalization-error decomposition**: in the high-dimensional Marchenko–Pastur
   limit $N_V, D \to \infty$ with $\alpha = N_V / D \in (0, 1)$, the normalized generalization
   error decomposes as $\mathrm{GE}(r) = \mathrm{ME}(r) + \mathrm{Data\ bias}(r)$ with
   $2\,\mathrm{ME}(r)/N_V = (1 - r)(f(\epsilon) - 1)$ and
   $2\,\mathrm{Data\ bias}(r)/N_V = I_{-1}(\Lambda_{\mathrm{cut}}(r)) +
   I_{\log}(\Lambda_{\mathrm{cut}}(r)) - r$, both non-negative on $r \in [0, 1]$.
2. **Marginal-rate balance and first-order optimality**: differentiating in $r$ cancels the
   Marchenko–Pastur density prefactor, yielding
   $\frac{d}{dr}[2\,\mathrm{ME}/N_V] = -(f(\epsilon) - 1)$,
   $\frac{d}{dr}[2\,\mathrm{Data\ bias}/N_V] = f(\Lambda_{\mathrm{cut}}(r)) - 1$, and
   $\frac{d}{dr}[2\,\mathrm{GE}/N_V] = f(\Lambda_{\mathrm{cut}}(r)) - f(\epsilon)$.
3. **Closed-form optimal cutoff (`\label{thm:optimal-cutoff}`)**: for
   $\epsilon \in (\lambda_-(\alpha), 1)$, $r^* = \int_\epsilon^{\lambda_+(\alpha)}
   p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda$ ($\Lambda_{\mathrm{cut}}(r^*) = \epsilon$) is the
   unique interior local minimum of $\mathrm{GE}$ on $(0, 1)$, with positive curvature
   $\frac{d^2}{dr^2}[2\,\mathrm{GE}/N_V]|_{r=r^*} =
   \frac{1 - \epsilon}{\epsilon^2 p_{\mathrm{MP}}(\epsilon; \alpha)} > 0$, whereas any partner
   root $\widetilde{\lambda} > 1$ of $f(\lambda) = f(\epsilon)$ in $(\lambda_-, \lambda_+)$ is a
   strict local maximum.
4. **Three-regime phase diagram (`\label{prop:phase}`) and collapse threshold
   (`\label{eq:eps-star}`)**: for $\epsilon \in (0, 1]$, the global minimizer $r^* \in [0, 1]$
   exhibits a retain-all phase ($r^* = 1$ for $0 < \epsilon \le \lambda_-(\alpha)$), an interior
   phase ($r^* = R(\epsilon; \alpha)$ for $\lambda_-(\alpha) < \epsilon < \epsilon_*(\alpha)$),
   and a collapse phase ($r^* = 0$ for $\epsilon_*(\alpha) \le \epsilon \le 1$), where
   $\epsilon_*(\alpha) \in (\lambda_-(\alpha), 1)$ is the unique interior-boundary crossover.
5. **Phase-diagram boundary counterexample and intended-domain non-vacuity witness**: explicit
   verification that at $\alpha = 1/100, \epsilon = 2$ (omitting $\epsilon \le 1$ from
   Proposition 2(R3)), $r = 1$ strictly beats $r = 0$, whereas $(\alpha, \epsilon) = (1/4, 1/2)$
   lies in the interior phase.

## Main declarations

* `Papers.arxiv_2604_12340.asympME`, `Papers.arxiv_2604_12340.asympDataBias`,
  `Papers.arxiv_2604_12340.asympGE`,
  `Papers.arxiv_2604_12340.asympDataBias_nonneg`: asymptotic GE components and non-negativity.
* `Papers.arxiv_2604_12340.hasDerivAt_two_mul_asympME`,
  `Papers.arxiv_2604_12340.hasDerivAt_two_mul_asympDataBias`,
  `Papers.arxiv_2604_12340.hasDerivAt_two_mul_asympGE`: marginal rates and first derivative.
* `Papers.arxiv_2604_12340.optimal_cutoff_isLocalMin`,
  `Papers.arxiv_2604_12340.optimal_cutoff_unique_localMin`: closed-form optimal cutoff
  $\lambda_{\mathrm{cut}}^* = \epsilon$ and second-order non-degeneracy.
* `Papers.arxiv_2604_12340.existsUnique_collapseThreshold`,
  `Papers.arxiv_2604_12340.global_min_retain_all`,
  `Papers.arxiv_2604_12340.global_min_interior`,
  `Papers.arxiv_2604_12340.global_min_collapse`: three-regime phase diagram and unique collapse
  threshold $\epsilon_*(\alpha)$.
* `Papers.arxiv_2604_12340.errata_phase_diagram_counterexample`,
  `Papers.arxiv_2604_12340.intended_domain_interior_witness`: counterexample at
  $(\alpha, \epsilon) = (1/100, 2)$ and interior-regime witness at $(1/4, 1/2)$.

## Source correspondence

* `\label{eq:ME-r}`, `\label{eq:DB-r}`, `\label{eq:GE-decomp-asymp}` in
  `main_arxiv.tex`: `asympME`, `asympDataBias`, `asympGE`.
* `\label{eq:dME-dDB}`, `\label{eq:dGEdr}`: `hasDerivAt_two_mul_asympME`,
  `hasDerivAt_two_mul_asympDataBias`, `hasDerivAt_two_mul_asympGE`.
* `\label{thm:optimal-cutoff}` (`\label{eq:optcut}`, `\label{eq:NKopt}`):
  `optimal_cutoff_isLocalMin`, `optimal_cutoff_unique_localMin`.
* `\label{prop:phase}` (`\label{eq:eps-star}`): `existsUnique_collapseThreshold`,
  `global_min_retain_all`, `global_min_interior`, `global_min_collapse` (R3 formalized under the
  noise-floor hypothesis $\epsilon \le 1$; see `errata_phase_diagram_counterexample` and
  `Papers/arxiv_2604_12340/README.md`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_2604_12340

/-! ### 1. Asymptotic GE decomposition and non-negativity -/

/-- Normalized asymptotic model error $\mathrm{ME}(r) / N_V = \frac{1}{2}(1 - r)(f(\epsilon) - 1)$
(`\label{eq:ME-r}`). -/
noncomputable def asympME (r ε : ℝ) : ℝ :=
  2⁻¹ * ((1 - r) * (gaussianCost ε - 1))

/-- Normalized asymptotic data bias
$\mathrm{Data\ bias}(r) / N_V = \frac{1}{2}(I_{-1}(\Lambda_{\mathrm{cut}}(r; \alpha)) +
I_{\log}(\Lambda_{\mathrm{cut}}(r; \alpha)) - r)$ (`\label{eq:DB-r}`). -/
noncomputable def asympDataBias (α r : ℝ) : ℝ :=
  2⁻¹ * (mpInvMoment α (mpCutoff α r) + mpLogMoment α (mpCutoff α r) - r)

/-- Normalized asymptotic generalization error
$\mathrm{GE}(r) / N_V = \mathrm{ME}(r) / N_V + \mathrm{Data\ bias}(r) / N_V$
(`\label{eq:GE-decomp-asymp}`). -/
noncomputable def asympGE (α r ε : ℝ) : ℝ :=
  asympME r ε + asympDataBias α r

/-- Integral representation of the normalized asymptotic data bias for $r \in [0, 1]$:
$2\,\mathrm{Data\ bias}(r)/N_V = \int_{\Lambda_{\mathrm{cut}}(r)}^{\lambda_+}
(f(\lambda) - 1)\,p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda$. -/
theorem two_mul_asympDataBias_eq_integral {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    2 * asympDataBias α r =
      ∫ t in mpCutoff α r..marchenkoPasturUpperEdge α,
        (gaussianCost t - 1) * marchenkoPasturDensity α t := by
  have hcut := mpCutoff_mem_Icc hα0 hα1 hr
  have hlow_pos : 0 < marchenkoPasturLowerEdge α := marchenkoPasturLowerEdge_pos hα1
  have hcont_mp : Continuous (marchenkoPasturDensity α) :=
    continuous_marchenkoPasturDensity hα0 hα1
  have hint_inv : IntervalIntegrable (fun t ↦ marchenkoPasturDensity α t / t) volume
      (mpCutoff α r) (marchenkoPasturUpperEdge α) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hcont_mp.continuousOn.div continuousOn_id fun t ht ↦ ?_
    rw [uIcc_of_le hcut.2] at ht
    exact (lt_of_lt_of_le (lt_of_lt_of_le hlow_pos hcut.1) ht.1).ne'
  have hint_log : IntervalIntegrable (fun t ↦ Real.log t * marchenkoPasturDensity α t) volume
      (mpCutoff α r) (marchenkoPasturUpperEdge α) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ hcont_mp.continuousOn
    refine Real.continuousOn_log.mono fun t ht ↦ ?_
    rw [uIcc_of_le hcut.2] at ht
    exact (lt_of_lt_of_le (lt_of_lt_of_le hlow_pos hcut.1) ht.1).ne'
  have hint_mp : IntervalIntegrable (marchenkoPasturDensity α) volume
      (mpCutoff α r) (marchenkoPasturUpperEdge α) :=
    hcont_mp.intervalIntegrable _ _
  have hr_eq : r = ∫ t in mpCutoff α r..marchenkoPasturUpperEdge α, marchenkoPasturDensity α t :=
    (mpUpperTailRank_mpCutoff hα0 hα1 hr).symm
  have hlhs : 2 * asympDataBias α r =
      mpInvMoment α (mpCutoff α r) + mpLogMoment α (mpCutoff α r) - r := by
    rw [asympDataBias]
    ring
  rw [hlhs, mpInvMoment_def, mpLogMoment_def]
  nth_rw 3 [hr_eq]
  rw [← intervalIntegral.integral_add hint_inv hint_log,
    ← intervalIntegral.integral_sub (hint_inv.add hint_log) hint_mp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [gaussianCost_def]
  ring

/-- Non-negativity of the asymptotic model error for $\epsilon > 0$ and $r \le 1$. -/
theorem asympME_nonneg {r ε : ℝ} (hr1 : r ≤ 1) (hε0 : 0 < ε) : 0 ≤ asympME r ε := by
  rw [asympME]
  have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have h2 : 0 ≤ gaussianCost ε - 1 := sub_nonneg.mpr (one_le_gaussianCost hε0)
  positivity

/-- Non-negativity of the asymptotic data bias for $\alpha \in (0, 1)$ and $r \in [0, 1]$. -/
theorem asympDataBias_nonneg {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ asympDataBias α r := by
  have hcut := mpCutoff_mem_Icc hα0 hα1 hr
  have h2 : 0 ≤ 2 * asympDataBias α r := by
    rw [two_mul_asympDataBias_eq_integral hα0 hα1 hr]
    refine intervalIntegral.integral_nonneg hcut.2 fun t ht ↦ ?_
    have ht_pos : 0 < t :=
      lt_of_lt_of_le (lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) hcut.1) ht.1
    exact mul_nonneg (sub_nonneg.mpr (one_le_gaussianCost ht_pos))
      (marchenkoPasturDensity_nonneg α t)
  linarith

/-- Boundary value of `asympGE` at $r = 0$. -/
@[simp]
theorem asympGE_zero {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    asympGE α 0 ε = 2⁻¹ * (gaussianCost ε - 1) := by
  simp [asympGE, asympME, asympDataBias, mpCutoff_zero hα0 hα1]

/-- Boundary value of `asympGE` at $r = 1$. -/
theorem asympGE_one {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    asympGE α 1 ε =
      2⁻¹ * (mpInvMoment α (marchenkoPasturLowerEdge α) +
        mpLogMoment α (marchenkoPasturLowerEdge α) - 1) := by
  simp [asympGE, asympME, asympDataBias, mpCutoff_one hα0 hα1]

/-! ### 2. Marginal-rate balance and first/second derivatives in $r$ -/

/-- Marginal rate of model error (`\label{eq:dME-dDB}`):
$\frac{d}{dr}[2\,\mathrm{ME}/N_V] = -(f(\epsilon) - 1)$. -/
theorem hasDerivAt_two_mul_asympME (r ε : ℝ) :
    HasDerivAt (fun t ↦ 2 * asympME t ε) (-(gaussianCost ε - 1)) r := by
  have heq : (fun t ↦ 2 * asympME t ε) = fun t ↦ (1 - t) * (gaussianCost ε - 1) := by
    ext t
    simp [asympME]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r :=
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv (by ring)
  convert hd.mul_const (gaussianCost ε - 1) using 1
  ring

/-- Marginal rate of data bias (`\label{eq:dME-dDB}`):
$\frac{d}{dr}[2\,\mathrm{Data\ bias}/N_V] = f(\Lambda_{\mathrm{cut}}(r; \alpha)) - 1$. -/
theorem hasDerivAt_two_mul_asympDataBias {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ 2 * asympDataBias α t) (gaussianCost (mpCutoff α r) - 1) r := by
  have heq : (fun t ↦ 2 * asympDataBias α t) =
      fun t ↦ mpInvMoment α (mpCutoff α t) + mpLogMoment α (mpCutoff α t) - t := by
    ext t
    simp [asympDataBias]
  rw [heq]
  have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
  have hcut_pos : 0 < mpCutoff α r := lt_trans (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1
  have hp_pos : 0 < marchenkoPasturDensity α (mpCutoff α r) :=
    marchenkoPasturDensity_pos hα0 hα1 hcut_mem
  have hd_cut := hasDerivAt_mpCutoff hα0 hα1 hr
  have hd_inv := (hasDerivAt_mpInvMoment hα0 hα1 hcut_pos hcut_mem.2.le).comp r hd_cut
  have hd_log := (hasDerivAt_mpLogMoment hα0 hα1 hcut_pos hcut_mem.2.le).comp r hd_cut
  refine ((hd_inv.add hd_log).sub (hasDerivAt_id r)).congr_deriv ?_
  rw [gaussianCost_def]
  field_simp [hp_pos.ne', hcut_pos.ne']

/-- First derivative of total asymptotic GE (`\label{eq:dGEdr}`):
$\frac{d}{dr}[2\,\mathrm{GE}/N_V] = f(\Lambda_{\mathrm{cut}}(r; \alpha)) - f(\epsilon)$. -/
theorem hasDerivAt_two_mul_asympGE {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ε : ℝ) :
    HasDerivAt (fun t ↦ 2 * asympGE α t ε) (gaussianCost (mpCutoff α r) - gaussianCost ε) r := by
  have heq : (fun t ↦ 2 * asympGE α t ε) =
      fun t ↦ 2 * asympME t ε + 2 * asympDataBias α t := by
    ext t
    simp [asympGE, mul_add]
  rw [heq]
  convert (hasDerivAt_two_mul_asympME r ε).add (hasDerivAt_two_mul_asympDataBias hα0 hα1 hr) using 1
  ring

/-- First derivative of `asympGE α · ε` on $(0, 1)$. -/
theorem hasDerivAt_asympGE {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ε : ℝ) :
    HasDerivAt (fun t ↦ asympGE α t ε)
      (2⁻¹ * (gaussianCost (mpCutoff α r) - gaussianCost ε)) r := by
  have heq : (fun t ↦ asympGE α t ε) = fun t ↦ 2⁻¹ * (2 * asympGE α t ε) := by
    ext t
    ring
  rw [heq]
  exact (hasDerivAt_two_mul_asympGE hα0 hα1 hr ε).const_mul 2⁻¹

/-- Continuity of `asympGE α · ε` on $[0, 1]$. -/
theorem continuousOn_asympGE {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ε : ℝ) :
    ContinuousOn (fun t ↦ asympGE α t ε) (Icc (0 : ℝ) 1) := by
  have hcont_cut : ContinuousOn (mpCutoff α) (Icc 0 1) := continuousOn_mpCutoff hα0 hα1
  have hcont_mp : Continuous (marchenkoPasturDensity α) :=
    continuous_marchenkoPasturDensity hα0 hα1
  have hcont_inv : Continuous (mpInvMoment α) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have heq : mpInvMoment α =
        fun y ↦ -(∫ t in marchenkoPasturUpperEdge α..y, marchenkoPasturDensity α t / t) := by
      ext y; rw [mpInvMoment_def, intervalIntegral.integral_symm]
    rw [heq]
    refine Continuous.continuousAt (Continuous.neg ?_)
    have hcont_f : Continuous
        (fun t : ℝ ↦ marchenkoPasturDensity α t / max t (marchenkoPasturLowerEdge α / 2)) := by
      refine hcont_mp.div (continuous_id.max continuous_const) fun t ↦ ?_
      have hmax : 0 < max t (marchenkoPasturLowerEdge α / 2) :=
        lt_of_lt_of_le (half_pos (marchenkoPasturLowerEdge_pos hα1)) (le_max_right t _)
      exact hmax.ne'
    have heq2 : (fun y ↦ ∫ t in marchenkoPasturUpperEdge α..y, marchenkoPasturDensity α t / t) =
        fun y ↦ ∫ t in marchenkoPasturUpperEdge α..y,
          marchenkoPasturDensity α t / max t (marchenkoPasturLowerEdge α / 2) := by
      ext y
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      by_cases ht_supp : t ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)
      · rw [max_eq_left (by linarith [marchenkoPasturLowerEdge_pos hα1, ht_supp.1])]
      · simp [marchenkoPasturDensity_of_notMem_Ioo ht_supp]
    rw [heq2]
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont_f.intervalIntegrable a b) _
  have hcont_log : Continuous (mpLogMoment α) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have heq : mpLogMoment α = fun y ↦
        -(∫ t in marchenkoPasturUpperEdge α..y, Real.log t * marchenkoPasturDensity α t) := by
      ext y; rw [mpLogMoment_def, intervalIntegral.integral_symm]
    rw [heq]
    refine Continuous.continuousAt (Continuous.neg ?_)
    have hcont_f : Continuous (fun t : ℝ ↦
        Real.log (max t (marchenkoPasturLowerEdge α / 2)) * marchenkoPasturDensity α t) := by
      refine Continuous.mul ?_ hcont_mp
      exact Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun t ↦
        (lt_of_lt_of_le (half_pos (marchenkoPasturLowerEdge_pos hα1)) (le_max_right t _)).ne'
    have heq2 :
        (fun y ↦ ∫ t in marchenkoPasturUpperEdge α..y, Real.log t * marchenkoPasturDensity α t) =
        fun y ↦ ∫ t in marchenkoPasturUpperEdge α..y,
          Real.log (max t (marchenkoPasturLowerEdge α / 2)) * marchenkoPasturDensity α t := by
      ext y
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      by_cases ht_supp : t ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)
      · rw [max_eq_left (by linarith [marchenkoPasturLowerEdge_pos hα1, ht_supp.1])]
      · simp [marchenkoPasturDensity_of_notMem_Ioo ht_supp]
    rw [heq2]
    exact intervalIntegral.continuous_primitive (fun a b ↦ hcont_f.intervalIntegrable a b) _
  unfold asympGE asympME asympDataBias
  have hcont_me : ContinuousOn (fun t ↦ 2⁻¹ * ((1 - t) * (gaussianCost ε - 1))) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  have hcont_db : ContinuousOn
      (fun t ↦ 2⁻¹ * (mpInvMoment α (mpCutoff α t) + mpLogMoment α (mpCutoff α t) - t))
      (Icc 0 1) :=
    continuousOn_const.mul (((hcont_inv.comp_continuousOn hcont_cut).add
      (hcont_log.comp_continuousOn hcont_cut)).sub continuousOn_id)
  exact hcont_me.add hcont_db

/-- Second derivative of $2\,\mathrm{GE}/N_V$ on $(0, 1)$:
$\frac{d^2}{dr^2}[2\,\mathrm{GE}/N_V] = -\frac{f'(\Lambda_{\mathrm{cut}}(r; \alpha))}{
p_{\mathrm{MP}}(\Lambda_{\mathrm{cut}}(r; \alpha); \alpha)}$. -/
theorem hasDerivAt_deriv_two_mul_asympGE {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ε : ℝ) :
    HasDerivAt (deriv (fun t ↦ 2 * asympGE α t ε))
      (-(((mpCutoff α r - 1) / (mpCutoff α r) ^ 2) /
        marchenkoPasturDensity α (mpCutoff α r))) r := by
  have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
  have hcut_pos : 0 < mpCutoff α r := lt_trans (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1
  have hp_pos : 0 < marchenkoPasturDensity α (mpCutoff α r) :=
    marchenkoPasturDensity_pos hα0 hα1 hcut_mem
  have hd_cut := hasDerivAt_mpCutoff hα0 hα1 hr
  have hd_cost := (hasDerivAt_gaussianCost hcut_pos.ne').comp r hd_cut
  have hd_sub := hd_cost.sub_const (gaussianCost ε)
  refine (hd_sub.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  exact (hasDerivAt_two_mul_asympGE hα0 hα1 ht ε).deriv

/-! ### 3. Closed-form optimal cutoff $\lambda_{\mathrm{cut}}^* = \epsilon$ -/

/-- **Closed-form optimal cutoff in $\epsilon$-PCA** (`\label{thm:optimal-cutoff}`):
for $\alpha \in (0, 1)$ and $\epsilon \in (\lambda_-(\alpha), 1)$, the rank ratio
$r^* = \int_\epsilon^{\lambda_+(\alpha)} p_{\mathrm{MP}}(\lambda; \alpha)\,d\lambda \in (0, 1)$
satisfies $\Lambda_{\mathrm{cut}}(r^*; \alpha) = \epsilon$, has vanishing first derivative and
strictly positive second derivative
$\frac{d^2}{dr^2}[2\,\mathrm{GE}/N_V]|_{r=r^*} =
\frac{1 - \epsilon}{\epsilon^2 p_{\mathrm{MP}}(\epsilon; \alpha)} > 0$,
and is a strict local minimum of $\mathrm{GE}$ on $(0, 1)$. -/
theorem optimal_cutoff_isLocalMin {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_low : marchenkoPasturLowerEdge α < ε) (hε_one : ε < 1) :
    let r_star := mpUpperTailRank α ε
    r_star ∈ Ioo (0 : ℝ) 1 ∧
    mpCutoff α r_star = ε ∧
    deriv (fun t ↦ asympGE α t ε) r_star = 0 ∧
    HasDerivAt (deriv (fun t ↦ 2 * asympGE α t ε))
      ((1 - ε) / (ε ^ 2 * marchenkoPasturDensity α ε)) r_star ∧
    0 < (1 - ε) / (ε ^ 2 * marchenkoPasturDensity α ε) ∧
    IsLocalMin (fun t ↦ asympGE α t ε) r_star := by
  dsimp only
  set r_star := mpUpperTailRank α ε
  have hε_mem : ε ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
    ⟨hε_low, hε_one.trans (one_lt_marchenkoPasturUpperEdge hα0)⟩
  have hr_mem : r_star ∈ Ioo (0 : ℝ) 1 :=
    image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ hε_mem
  have hcut_eq : mpCutoff α r_star = ε :=
    mpCutoff_mpUpperTailRank hα0 hα1 ⟨hε_mem.1.le, hε_mem.2.le⟩
  have hd1 := hasDerivAt_asympGE hα0 hα1 hr_mem ε
  rw [hcut_eq, sub_self, mul_zero] at hd1
  have hd2 := hasDerivAt_deriv_two_mul_asympGE hα0 hα1 hr_mem ε
  rw [hcut_eq] at hd2
  have hε_pos : 0 < ε := lt_trans (marchenkoPasturLowerEdge_pos hα1) hε_low
  have hp_pos : 0 < marchenkoPasturDensity α ε := marchenkoPasturDensity_pos hα0 hα1 hε_mem
  have hd2_val : -(((ε - 1) / ε ^ 2) / marchenkoPasturDensity α ε) =
      (1 - ε) / (ε ^ 2 * marchenkoPasturDensity α ε) := by
    field_simp [hε_pos.ne', hp_pos.ne']
    ring
  rw [hd2_val] at hd2
  have hd2_pos : 0 < (1 - ε) / (ε ^ 2 * marchenkoPasturDensity α ε) :=
    div_pos (sub_pos.mpr hε_one) (mul_pos (sq_pos_of_pos hε_pos) hp_pos)
  refine ⟨hr_mem, hcut_eq, hd1.deriv, hd2, hd2_pos, ?_⟩
  let r_one := mpUpperTailRank α 1
  have h1_mem : (1 : ℝ) ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
    ⟨marchenkoPasturLowerEdge_lt_one hα0 hα1, one_lt_marchenkoPasturUpperEdge hα0⟩
  have hr1_lt : r_one < r_star :=
    strictAntiOn_mpUpperTailRank hα0 hα1 ⟨hε_mem.1.le, hε_mem.2.le⟩
      ⟨h1_mem.1.le, h1_mem.2.le⟩ hε_one
  have hr1_pos : 0 < r_one :=
    (image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ h1_mem).1
  have hanti_left : StrictAntiOn (fun t ↦ asympGE α t ε) (Icc r_one r_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_asympGE hα0 hα1 ε).mono (Icc_subset_Icc hr1_pos.le hr_mem.2.le))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr1_pos.trans ht.1, ht.2.trans hr_mem.2⟩
    rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
    have hcut_gt : ε < mpCutoff α t := by
      rw [← hcut_eq]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨ht_oo.1.le, ht_oo.2.le⟩
        ⟨hr_mem.1.le, hr_mem.2.le⟩ ht.2
    have hcut_lt1 : mpCutoff α t < 1 := by
      have h1_cut : mpCutoff α r_one = 1 :=
        mpCutoff_mpUpperTailRank hα0 hα1 ⟨h1_mem.1.le, h1_mem.2.le⟩
      rw [← h1_cut]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨hr1_pos.le, (hr1_lt.trans hr_mem.2).le⟩
        ⟨ht_oo.1.le, ht_oo.2.le⟩ ht.1
    have hcost_lt : gaussianCost (mpCutoff α t) < gaussianCost ε :=
      strictAntiOn_gaussianCost_Ioc ⟨hε_pos, hε_one.le⟩
        ⟨hε_pos.trans hcut_gt, hcut_lt1.le⟩ hcut_gt
    linarith
  have hmono_right : StrictMonoOn (fun t ↦ asympGE α t ε) (Icc r_star 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_asympGE hα0 hα1 ε).mono (Icc_subset_Icc hr_mem.1.le le_rfl))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr_mem.1.trans ht.1, ht.2⟩
    rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
    have hcut_lt : mpCutoff α t < ε := by
      rw [← hcut_eq]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨hr_mem.1.le, hr_mem.2.le⟩
        ⟨ht_oo.1.le, ht_oo.2.le⟩ ht.1
    have hcut_pos : 0 < mpCutoff α t :=
      lt_trans (marchenkoPasturLowerEdge_pos hα1) (mpCutoff_mem_Ioo hα0 hα1 ht_oo).1
    have hcost_gt : gaussianCost ε < gaussianCost (mpCutoff α t) :=
      strictAntiOn_gaussianCost_Ioc ⟨hcut_pos, (hcut_lt.trans hε_one).le⟩
        ⟨hε_pos, hε_one.le⟩ hcut_lt
    linarith
  filter_upwards [Ioo_mem_nhds hr1_lt hr_mem.2] with t ht
  rcases le_total t r_star with hle | hge
  · exact hanti_left.antitoneOn ⟨ht.1.le, hle⟩ ⟨hr1_lt.le, le_rfl⟩ hle
  · exact hmono_right.monotoneOn ⟨le_rfl, hr_mem.2.le⟩ ⟨hge, ht.2.le⟩ hge

/-- **Uniqueness of the interior local minimum and saddle/maximum nature of the partner root**
(`\label{thm:optimal-cutoff}`): on $(0, 1)$, $r^* = R(\epsilon; \alpha)$ is the unique local
minimum of $\mathrm{GE}$; any other critical point $r \in (0, 1)$ corresponds to the upper root
$\widetilde{\lambda} > 1$ of $f(\lambda) = f(\epsilon)$ and has strictly negative second
derivative (a strict local maximum). -/
theorem optimal_cutoff_unique_localMin {α ε r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_low : marchenkoPasturLowerEdge α < ε) (hε_one : ε < 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hmin : IsLocalMin (fun t ↦ asympGE α t ε) r) :
    r = mpUpperTailRank α ε := by
  have hε_pos : 0 < ε := lt_trans (marchenkoPasturLowerEdge_pos hα1) hε_low
  have hcrit : deriv (fun t ↦ asympGE α t ε) r = 0 := hmin.deriv_eq_zero
  rw [(hasDerivAt_asympGE hα0 hα1 hr ε).deriv] at hcrit
  have hcost_eq : gaussianCost (mpCutoff α r) = gaussianCost ε := by linarith
  have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
  have hcut_pos : 0 < mpCutoff α r := lt_trans (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1
  rcases le_or_gt (mpCutoff α r) 1 with hle1 | hgt1
  · have hcut_eq : mpCutoff α r = ε :=
      strictAntiOn_gaussianCost_Ioc.injOn ⟨hcut_pos, hle1⟩ ⟨hε_pos, hε_one.le⟩ hcost_eq
    rw [← hcut_eq, mpUpperTailRank_mpCutoff hα0 hα1 ⟨hr.1.le, hr.2.le⟩]
  · exfalso
    have hd2 := hasDerivAt_deriv_two_mul_asympGE hα0 hα1 hr ε
    have hp_pos : 0 < marchenkoPasturDensity α (mpCutoff α r) :=
      marchenkoPasturDensity_pos hα0 hα1 hcut_mem
    have hd2_neg :
        -(((mpCutoff α r - 1) / (mpCutoff α r) ^ 2) /
          marchenkoPasturDensity α (mpCutoff α r)) < 0 := by
      rw [neg_lt_zero]
      exact div_pos (div_pos (sub_pos.mpr hgt1) (sq_pos_of_pos hcut_pos)) hp_pos
    have hd1_zero : deriv (fun t ↦ 2 * asympGE α t ε) r = 0 := by
      rw [(hasDerivAt_two_mul_asympGE hα0 hα1 hr ε).deriv, hcost_eq, sub_self]
    have htend : Tendsto (fun h : ℝ ↦ h⁻¹ • (deriv (fun s ↦ 2 * asympGE α s ε) (r + h) -
        deriv (fun s ↦ 2 * asympGE α s ε) r)) (𝓝[>] 0)
        (𝓝 (-(((mpCutoff α r - 1) / (mpCutoff α r) ^ 2) /
          marchenkoPasturDensity α (mpCutoff α r)))) :=
      hd2.tendsto_slope_zero_right
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (htend.eventually (gt_mem_nhds hd2_neg))
    obtain ⟨b, hb_pos, hb_min⟩ := Metric.mem_nhds_iff.mp hmin
    let r₁ := min (r + δ / 2) (min (r + b / 2) ((r + 1) / 2))
    have hr_lt_r1 : r < r₁ := by
      dsimp only [r₁]
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith [hr.2]))
    have hr1_lt1 : r₁ < 1 := by
      dsimp only [r₁]
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hr.2])
    have hanti_seg : StrictAntiOn (fun t ↦ 2 * asympGE α t ε) (Icc r r₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (((continuousOn_asympGE hα0 hα1 ε).const_mul 2).mono
          (Icc_subset_Icc hr.1.le hr1_lt1.le)) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hh_pos : 0 < t - r := sub_pos.mpr ht.1
      have hh_mem : t - r ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
        refine ⟨?_, hh_pos⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hh_pos.le]
        have ht_le : t ≤ r + δ / 2 := ht.2.le.trans (min_le_left _ _)
        linarith
      have hslope : (t - r)⁻¹ * deriv (fun s ↦ 2 * asympGE α s ε) t < 0 := by
        have hmem := hδ_ball hh_mem
        change (t - r)⁻¹ • (deriv (fun s ↦ 2 * asympGE α s ε) (r + (t - r)) -
          deriv (fun s ↦ 2 * asympGE α s ε) r) < 0 at hmem
        rwa [hd1_zero, sub_zero, smul_eq_mul, add_sub_cancel] at hmem
      have hinv_pos : 0 < (t - r)⁻¹ := inv_pos.mpr hh_pos
      nlinarith
    have hge_r1_lt : asympGE α r₁ ε < asympGE α r ε := by
      have h2 := hanti_seg ⟨le_rfl, hr_lt_r1.le⟩ ⟨hr_lt_r1.le, le_rfl⟩ hr_lt_r1
      linarith
    have hr1_in_ball : r₁ ∈ Metric.ball r b := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_lt_r1)]
      have hr1_le : r₁ ≤ r + b / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    linarith [show asympGE α r ε ≤ asympGE α r₁ ε from hb_min hr1_in_ball]

/-! ### 4. Three-regime phase structure and unique collapse threshold -/

/-- Endpoint cost inequality across the Marchenko–Pastur bulk (`\label{prop:phase}`):
for $\alpha \in (0, 1)$, $f(\lambda_+(\alpha)) < f(\lambda_-(\alpha))$. -/
theorem gaussianCost_marchenkoPasturUpperEdge_lt_gaussianCost_marchenkoPasturLowerEdge {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    gaussianCost (marchenkoPasturUpperEdge α) < gaussianCost (marchenkoPasturLowerEdge α) := by
  let x := Real.sqrt α
  have hx0 : 0 < x := Real.sqrt_pos.mpr hα0
  have hx1 : x < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα0.le hα1
  let g : ℝ → ℝ := fun t ↦ 4 * t / (1 - t ^ 2) ^ 2 - 2 * Real.log ((1 + t) / (1 - t))
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (4 * t ^ 2 * (5 - t ^ 2) / (1 - t ^ 2) ^ 3) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hd_num : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hd_sq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        ring
      convert (hasDerivAt_const t (1 : ℝ)).sub h2 using 1
      ring
    have hd_den : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2)
        (2 * (1 - t ^ 2) * (-2 * t)) t := by
      have hpow := hd_sq.pow 2
      convert hpow using 1
      ring
    have hd_rat : HasDerivAt (fun s : ℝ ↦ 4 * s / (1 - s ^ 2) ^ 2)
        ((4 * (1 - t ^ 2) ^ 2 - 4 * t * (2 * (1 - t ^ 2) * (-2 * t))) /
          ((1 - t ^ 2) ^ 2) ^ 2) t :=
      hd_num.div hd_den (pow_ne_zero 2 h1t2.ne')
    have hd_add : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_quot : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      hd_add.div hd_sub h1t.ne'
    have hd_log : HasDerivAt (fun s : ℝ ↦ 2 * Real.log ((1 + s) / (1 - s)))
        (2 * (((1 + t) / (1 - t))⁻¹ *
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2))) t := by
      convert (hd_quot.log (div_pos h1pt h1t).ne').const_mul 2 using 1
      ring
    convert hd_rat.sub hd_log using 1
    field_simp [h1t.ne', h1pt.ne', h1t2.ne']
    ring
  have hg_cont : ContinuousOn g (Icc 0 x) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2) fun t ht ↦ ?_
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact pow_ne_zero 2 h1t2.ne'
    · refine continuousOn_const.mul (Real.continuousOn_log.comp ?_ fun t ht ↦ ?_)
      · refine (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
        linarith [ht.2]
      · have h1t : 0 < 1 - t := by linarith [ht.2]
        have h1pt : 0 < 1 + t := by linarith [ht.1]
        exact (div_pos h1pt h1t).ne'
  have hg_mono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx1⟩
    rw [(hg_deriv t ht_oo).deriv]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht_oo.1, ht_oo.2]
    have h5 : 0 < 5 - t ^ 2 := by nlinarith [ht_oo.2]
    exact div_pos (mul_pos (mul_pos four_pos (sq_pos_of_pos ht_oo.1)) h5) (pow_pos h1t2 3)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx_pos : 0 < g x := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hdiff_eq : gaussianCost (marchenkoPasturLowerEdge α) -
      gaussianCost (marchenkoPasturUpperEdge α) = g x := by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1px : 0 < 1 + x := by linarith
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    rw [gaussianCost_def, gaussianCost_def, marchenkoPasturLowerEdge_def,
      marchenkoPasturUpperEdge_def]
    change 1 / (1 - x) ^ 2 + Real.log ((1 - x) ^ 2) -
      (1 / (1 + x) ^ 2 + Real.log ((1 + x) ^ 2)) = g x
    rw [Real.log_pow, Real.log_pow]
    dsimp only [g]
    have hlog_div : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
      Real.log_div h1px.ne' h1x.ne'
    rw [hlog_div]
    field_simp [h1x.ne', h1px.ne', h1x2.ne']
    ring
  linarith

/-- **Regime (R1) — Retain-all phase** (`\label{prop:phase}`): for $\alpha \in (0, 1)$ and
$0 < \epsilon \le \lambda_-(\alpha)$, $r \mapsto \mathrm{GE}(\alpha, r, \epsilon)$ is strictly
decreasing on $[0, 1]$, so $r^* = 1$ is the unique global minimizer on $[0, 1]$. -/
theorem global_min_retain_all {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε_le : ε ≤ marchenkoPasturLowerEdge α) :
    ∀ r ∈ Icc (0 : ℝ) 1, r ≠ 1 → asympGE α 1 ε < asympGE α r ε := by
  have hanti : StrictAntiOn (fun t ↦ asympGE α t ε) (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuousOn_asympGE hα0 hα1 ε) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hasDerivAt_asympGE hα0 hα1 hr ε).deriv]
    have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
    have hcut_pos : 0 < mpCutoff α r := lt_trans (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1
    have hcost_lt_low :
        gaussianCost (mpCutoff α r) < gaussianCost (marchenkoPasturLowerEdge α) := by
      rcases le_or_gt (mpCutoff α r) 1 with hle1 | hgt1
      · exact strictAntiOn_gaussianCost_Ioc
          ⟨marchenkoPasturLowerEdge_pos hα1, (marchenkoPasturLowerEdge_lt_one hα0 hα1).le⟩
          ⟨hcut_pos, hle1⟩ hcut_mem.1
      · have hlt_up : gaussianCost (mpCutoff α r) < gaussianCost (marchenkoPasturUpperEdge α) :=
          strictMonoOn_gaussianCost_Ici
            (hgt1.le : mpCutoff α r ∈ Ici 1)
            ((one_lt_marchenkoPasturUpperEdge hα0).le : marchenkoPasturUpperEdge α ∈ Ici 1)
            hcut_mem.2
        exact hlt_up.trans
          (gaussianCost_marchenkoPasturUpperEdge_lt_gaussianCost_marchenkoPasturLowerEdge hα0 hα1)
    have hcost_low_le_eps : gaussianCost (marchenkoPasturLowerEdge α) ≤ gaussianCost ε :=
      strictAntiOn_gaussianCost_Ioc.antitoneOn
        ⟨hε0, hε_le.trans (marchenkoPasturLowerEdge_lt_one hα0 hα1).le⟩
        ⟨marchenkoPasturLowerEdge_pos hα1, (marchenkoPasturLowerEdge_lt_one hα0 hα1).le⟩ hε_le
    linarith
  intro r hr hr1
  exact hanti hr ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hr.2 hr1)

/-- Interior-minus-boundary GE gap
$\Delta(\epsilon) = \mathrm{GE}(\alpha, R(\epsilon; \alpha), \epsilon) -
\mathrm{GE}(\alpha, 0, \epsilon)$. -/
noncomputable def interiorBoundaryGap (α ε : ℝ) : ℝ :=
  asympGE α (mpUpperTailRank α ε) ε - asympGE α 0 ε

private lemma two_mul_interiorBoundaryGap_eq {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : ε ∈ Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) :
    2 * interiorBoundaryGap α ε =
      mpInvMoment α ε + mpLogMoment α ε - mpUpperTailRank α ε * gaussianCost ε := by
  have hcut : mpCutoff α (mpUpperTailRank α ε) = ε := mpCutoff_mpUpperTailRank hα0 hα1 hε
  rw [interiorBoundaryGap, asympGE_zero hα0 hα1, asympGE, asympME, asympDataBias, hcut]
  ring

private lemma hasDerivAt_two_mul_interiorBoundaryGap {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : ε ∈ Ioo (marchenkoPasturLowerEdge α) 1) :
    HasDerivAt (fun t ↦ 2 * interiorBoundaryGap α t)
      (-(mpUpperTailRank α ε * ((ε - 1) / ε ^ 2))) ε := by
  have hε_pos : 0 < ε := lt_trans (marchenkoPasturLowerEdge_pos hα1) hε.1
  have hε_up : ε < marchenkoPasturUpperEdge α := hε.2.trans (one_lt_marchenkoPasturUpperEdge hα0)
  have hd_inv := hasDerivAt_mpInvMoment hα0 hα1 hε_pos hε_up.le
  have hd_log := hasDerivAt_mpLogMoment hα0 hα1 hε_pos hε_up.le
  have hd_rank := hasDerivAt_mpUpperTailRank hα0 hα1 (x := ε)
  have hd_cost := hasDerivAt_gaussianCost hε_pos.ne'
  have hd_prod := hd_rank.mul hd_cost
  have hd_all := (hd_inv.add hd_log).sub hd_prod
  refine (hd_all.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hε.1 hε_up] with t ht
    change 2 * interiorBoundaryGap α t =
      mpInvMoment α t + mpLogMoment α t - mpUpperTailRank α t * gaussianCost t
    exact two_mul_interiorBoundaryGap_eq hα0 hα1 ⟨ht.1.le, ht.2.le⟩
  · simp only [gaussianCost_def, one_div]
    ring

/-- **Existence and uniqueness of the collapse threshold $\epsilon_*(\alpha)$**
(`\label{eq:eps-star}`, `\label{prop:phase}`): for $\alpha \in (0, 1)$, there exists a unique
$\epsilon_* \in (\lambda_-(\alpha), 1)$ such that
$\mathrm{GE}(\alpha, R(\epsilon_*; \alpha), \epsilon_*) = \mathrm{GE}(\alpha, 0, \epsilon_*)$.
Moreover, $\mathrm{GE}(\alpha, R(\epsilon; \alpha), \epsilon) < \mathrm{GE}(\alpha, 0, \epsilon)$
for $\epsilon \in [\lambda_-(\alpha), \epsilon_*)$ and
$\mathrm{GE}(\alpha, R(\epsilon; \alpha), \epsilon) > \mathrm{GE}(\alpha, 0, \epsilon)$
for $\epsilon \in (\epsilon_*, 1]$. -/
theorem existsUnique_collapseThreshold {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! ε_star : ℝ, ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1 ∧
      interiorBoundaryGap α ε_star = 0 ∧
      (∀ ε ∈ Ico (marchenkoPasturLowerEdge α) ε_star, interiorBoundaryGap α ε < 0) ∧
      (∀ ε ∈ Ioc ε_star 1, 0 < interiorBoundaryGap α ε) := by
  have hlow_lt1 : marchenkoPasturLowerEdge α < 1 := marchenkoPasturLowerEdge_lt_one hα0 hα1
  have h1_lt_up : 1 < marchenkoPasturUpperEdge α := one_lt_marchenkoPasturUpperEdge hα0
  have hcont : ContinuousOn (fun t ↦ 2 * interiorBoundaryGap α t)
      (Icc (marchenkoPasturLowerEdge α) 1) := by
    refine ContinuousOn.congr ?_ fun t ht ↦
      two_mul_interiorBoundaryGap_eq hα0 hα1 ⟨ht.1, ht.2.trans h1_lt_up.le⟩
    have hcont_inv : ContinuousOn (mpInvMoment α) (Icc (marchenkoPasturLowerEdge α) 1) := by
      refine continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun x ↦ ?_)
      have hx_pos : 0 < x.1 := lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) x.2.1
      have hx_le : x.1 ≤ marchenkoPasturUpperEdge α := x.2.2.trans h1_lt_up.le
      exact ((hasDerivAt_mpInvMoment hα0 hα1 hx_pos hx_le).continuousAt).comp
        continuous_subtype_val.continuousAt
    have hcont_log : ContinuousOn (mpLogMoment α) (Icc (marchenkoPasturLowerEdge α) 1) := by
      refine continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun x ↦ ?_)
      have hx_pos : 0 < x.1 := lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) x.2.1
      have hx_le : x.1 ≤ marchenkoPasturUpperEdge α := x.2.2.trans h1_lt_up.le
      exact ((hasDerivAt_mpLogMoment hα0 hα1 hx_pos hx_le).continuousAt).comp
        continuous_subtype_val.continuousAt
    have hcont_cost : ContinuousOn gaussianCost (Icc (marchenkoPasturLowerEdge α) 1) :=
      continuousOn_gaussianCost.mono fun t ht ↦
        lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) ht.1
    exact (hcont_inv.add hcont_log).sub
      ((continuous_mpUpperTailRank hα0 hα1).continuousOn.mul hcont_cost)
  have hmono : StrictMonoOn (fun t ↦ 2 * interiorBoundaryGap α t)
      (Icc (marchenkoPasturLowerEdge α) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun ε hε ↦ ?_
    rw [interior_Icc] at hε
    rw [(hasDerivAt_two_mul_interiorBoundaryGap hα0 hα1 hε).deriv]
    have hε_pos : 0 < ε := lt_trans (marchenkoPasturLowerEdge_pos hα1) hε.1
    have hε_mem : ε ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
      ⟨hε.1, hε.2.trans h1_lt_up⟩
    have hr_pos : 0 < mpUpperTailRank α ε :=
      (image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ hε_mem).1
    have hf'_neg : (ε - 1) / ε ^ 2 < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hε.2) (sq_pos_of_pos hε_pos)
    nlinarith
  have hneg_low : 2 * interiorBoundaryGap α (marchenkoPasturLowerEdge α) < 0 := by
    rw [interiorBoundaryGap, mpUpperTailRank_marchenkoPasturLowerEdge hα0 hα1, asympGE_one hα0 hα1,
      asympGE_zero hα0 hα1]
    have hzero_int : gaussianCost (marchenkoPasturLowerEdge α) - 1 =
        ∫ t in marchenkoPasturLowerEdge α..marchenkoPasturUpperEdge α,
          (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t := by
      rw [intervalIntegral.integral_const_mul, integral_marchenkoPasturDensity_Icc hα0 hα1, mul_one]
    have hsub_eq : 2 * (2⁻¹ * (mpInvMoment α (marchenkoPasturLowerEdge α) +
        mpLogMoment α (marchenkoPasturLowerEdge α) - 1) -
        2⁻¹ * (gaussianCost (marchenkoPasturLowerEdge α) - 1)) =
        (mpInvMoment α (marchenkoPasturLowerEdge α) +
          mpLogMoment α (marchenkoPasturLowerEdge α) - 1) -
          (gaussianCost (marchenkoPasturLowerEdge α) - 1) := by ring
    have hdb_eq : mpInvMoment α (marchenkoPasturLowerEdge α) +
        mpLogMoment α (marchenkoPasturLowerEdge α) - 1 =
        2 * asympDataBias α 1 := by
      simp [asympDataBias, mpCutoff_one hα0 hα1]
    rw [hsub_eq, hdb_eq,
      two_mul_asympDataBias_eq_integral hα0 hα1 ⟨zero_le_one, le_rfl⟩,
      mpCutoff_one hα0 hα1, hzero_int]
    have hcont_mp := continuous_marchenkoPasturDensity hα0 hα1
    have hcont_f : ContinuousOn gaussianCost
        (Icc (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α)) :=
      continuousOn_gaussianCost.mono fun t ht ↦
        lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) ht.1
    have hint1 : IntervalIntegrable (fun t ↦ (gaussianCost t - 1) * marchenkoPasturDensity α t)
        volume (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
      ((hcont_f.sub continuousOn_const).mul hcont_mp.continuousOn).intervalIntegrable_of_Icc
        (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α)
    have hint2 : IntervalIntegrable
        (fun t ↦ (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t)
        volume (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
      (continuousOn_const.mul hcont_mp.continuousOn).intervalIntegrable_of_Icc
        (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge α)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hneg_sub : 0 < ∫ t in marchenkoPasturLowerEdge α..marchenkoPasturUpperEdge α,
        ((gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t -
          (gaussianCost t - 1) * marchenkoPasturDensity α t) := by
      refine intervalIntegral.integral_pos
        (marchenkoPasturLowerEdge_lt_marchenkoPasturUpperEdge_iff.mpr hα0) ?_ ?_ ?_
      · exact ((continuousOn_const.sub hcont_f).mul hcont_mp.continuousOn).congr fun t _ ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          ring
      · intro t ht
        have hcost_le : gaussianCost t ≤ gaussianCost (marchenkoPasturLowerEdge α) := by
          rcases le_or_gt t 1 with hle1 | hgt1
          · exact strictAntiOn_gaussianCost_Ioc.antitoneOn
              ⟨marchenkoPasturLowerEdge_pos hα1, hlow_lt1.le⟩
              ⟨lt_trans (marchenkoPasturLowerEdge_pos hα1) ht.1, hle1⟩ ht.1.le
          · exact (strictMonoOn_gaussianCost_Ici.monotoneOn
              (hgt1.le : t ∈ Ici 1) (h1_lt_up.le : marchenkoPasturUpperEdge α ∈ Ici 1) ht.2).trans
              (gaussianCost_marchenkoPasturUpperEdge_lt_gaussianCost_marchenkoPasturLowerEdge
                hα0 hα1).le
        have hsub_nonneg : 0 ≤ gaussianCost (marchenkoPasturLowerEdge α) - gaussianCost t :=
          sub_nonneg.mpr hcost_le
        have hd_nonneg := marchenkoPasturDensity_nonneg α t
        have hfactor :
            (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t -
            (gaussianCost t - 1) * marchenkoPasturDensity α t =
            (gaussianCost (marchenkoPasturLowerEdge α) - gaussianCost t) *
              marchenkoPasturDensity α t := by ring
        rw [hfactor]
        exact mul_nonneg hsub_nonneg hd_nonneg
      · refine ⟨1, ⟨hlow_lt1.le, h1_lt_up.le⟩, ?_⟩
        have hfactor :
            (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α 1 -
            (gaussianCost 1 - 1) * marchenkoPasturDensity α 1 =
            (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α 1 := by
          simp [gaussianCost_one]
        rw [hfactor]
        exact mul_pos
          (sub_pos.mpr
            (one_lt_gaussianCost_of_ne_one (marchenkoPasturLowerEdge_pos hα1) hlow_lt1.ne))
          (marchenkoPasturDensity_pos hα0 hα1 ⟨hlow_lt1, h1_lt_up⟩)
    have hneg_flip :
        (∫ t in marchenkoPasturLowerEdge α..marchenkoPasturUpperEdge α,
          ((gaussianCost t - 1) * marchenkoPasturDensity α t -
            (gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t)) =
        -(∫ t in marchenkoPasturLowerEdge α..marchenkoPasturUpperEdge α,
          ((gaussianCost (marchenkoPasturLowerEdge α) - 1) * marchenkoPasturDensity α t -
            (gaussianCost t - 1) * marchenkoPasturDensity α t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hneg_flip]
    linarith
  have hpos_one : 0 < 2 * interiorBoundaryGap α 1 := by
    rw [interiorBoundaryGap, asympGE_zero hα0 hα1, gaussianCost_one, sub_self, mul_zero, sub_zero,
      asympGE, asympME, gaussianCost_one, sub_self, mul_zero, mul_zero, zero_add]
    have hr1_mem : mpUpperTailRank α 1 ∈ Ioo (0 : ℝ) 1 :=
      image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ ⟨hlow_lt1, h1_lt_up⟩
    rw [two_mul_asympDataBias_eq_integral hα0 hα1 ⟨hr1_mem.1.le, hr1_mem.2.le⟩,
      mpCutoff_mpUpperTailRank hα0 hα1 ⟨hlow_lt1.le, h1_lt_up.le⟩]
    refine intervalIntegral.integral_pos h1_lt_up ?_ ?_ ?_
    · have hcont_f : ContinuousOn gaussianCost (Icc 1 (marchenkoPasturUpperEdge α)) :=
        continuousOn_gaussianCost.mono fun t ht ↦ zero_lt_one.trans_le ht.1
      exact ((hcont_f.sub continuousOn_const).mul
        (continuous_marchenkoPasturDensity hα0 hα1).continuousOn)
    · intro t ht
      exact mul_nonneg (sub_nonneg.mpr (one_le_gaussianCost (zero_lt_one.trans ht.1)))
        (marchenkoPasturDensity_nonneg α t)
    · let mid := (1 + marchenkoPasturUpperEdge α) / 2
      have hmid_oo : mid ∈ Ioo (1 : ℝ) (marchenkoPasturUpperEdge α) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      refine ⟨mid, ⟨hmid_oo.1.le, hmid_oo.2.le⟩, mul_pos
        (sub_pos.mpr (one_lt_gaussianCost_of_ne_one (zero_lt_one.trans hmid_oo.1) hmid_oo.1.ne'))
        (marchenkoPasturDensity_pos hα0 hα1 ⟨hlow_lt1.trans hmid_oo.1, hmid_oo.2⟩)⟩
  have hivt := intermediate_value_Icc hlow_lt1.le hcont
  obtain ⟨ε_star, hεs_mem, hεs_eq⟩ := hivt ⟨hneg_low.le, hpos_one.le⟩
  dsimp only at hεs_eq
  have hεs_oo : ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1 := by
    refine ⟨lt_of_le_of_ne hεs_mem.1 fun h ↦ ?_, lt_of_le_of_ne hεs_mem.2 fun h ↦ ?_⟩
    · rw [← h] at hεs_eq; linarith
    · rw [h] at hεs_eq; linarith
  have hgap_zero : interiorBoundaryGap α ε_star = 0 := by linarith
  refine ⟨ε_star, ⟨hεs_oo, hgap_zero, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hlt := hmono ⟨hε.1, (hε.2.trans hεs_oo.2).le⟩ hεs_mem hε.2
    linarith
  · have hlt := hmono hεs_mem ⟨(hεs_oo.1.trans hε.1).le, hε.2⟩ hε.1
    linarith
  · exact hmono.injOn ⟨hy.1.1.le, hy.1.2.le⟩ hεs_mem (by linarith [hy.2.1])

private lemma min_zero_or_interior_lt_all_nonzero {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_low : marchenkoPasturLowerEdge α < ε) (hε_one : ε < 1) :
    ∀ r ∈ Ioc (0 : ℝ) 1, r ≠ mpUpperTailRank α ε →
      min (asympGE α 0 ε) (asympGE α (mpUpperTailRank α ε) ε) < asympGE α r ε := by
  have hε_pos : 0 < ε := lt_trans (marchenkoPasturLowerEdge_pos hα1) hε_low
  have hε_mem : ε ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
    ⟨hε_low, hε_one.trans (one_lt_marchenkoPasturUpperEdge hα0)⟩
  set r_star := mpUpperTailRank α ε
  have hr_mem : r_star ∈ Ioo (0 : ℝ) 1 :=
    image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ hε_mem
  have hcut_eq : mpCutoff α r_star = ε :=
    mpCutoff_mpUpperTailRank hα0 hα1 ⟨hε_mem.1.le, hε_mem.2.le⟩
  let r_one := mpUpperTailRank α 1
  have h1_mem : (1 : ℝ) ∈ Ioo (marchenkoPasturLowerEdge α) (marchenkoPasturUpperEdge α) :=
    ⟨marchenkoPasturLowerEdge_lt_one hα0 hα1, one_lt_marchenkoPasturUpperEdge hα0⟩
  have hr1_mem : r_one ∈ Ioo (0 : ℝ) 1 :=
    image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ h1_mem
  have hr1_lt_star : r_one < r_star :=
    strictAntiOn_mpUpperTailRank hα0 hα1 ⟨hε_mem.1.le, hε_mem.2.le⟩
      ⟨h1_mem.1.le, h1_mem.2.le⟩ hε_one
  have h1_cut : mpCutoff α r_one = 1 :=
    mpCutoff_mpUpperTailRank hα0 hα1 ⟨h1_mem.1.le, h1_mem.2.le⟩
  have hmono_right : StrictMonoOn (fun t ↦ asympGE α t ε) (Icc r_star 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_asympGE hα0 hα1 ε).mono (Icc_subset_Icc hr_mem.1.le le_rfl))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr_mem.1.trans ht.1, ht.2⟩
    rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
    have hcut_lt : mpCutoff α t < ε := by
      rw [← hcut_eq]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨hr_mem.1.le, hr_mem.2.le⟩
        ⟨ht_oo.1.le, ht_oo.2.le⟩ ht.1
    have hcut_pos : 0 < mpCutoff α t :=
      lt_trans (marchenkoPasturLowerEdge_pos hα1) (mpCutoff_mem_Ioo hα0 hα1 ht_oo).1
    have hcost_gt : gaussianCost ε < gaussianCost (mpCutoff α t) :=
      strictAntiOn_gaussianCost_Ioc ⟨hcut_pos, (hcut_lt.trans hε_one).le⟩
        ⟨hε_pos, hε_one.le⟩ hcut_lt
    linarith
  have hanti_mid : StrictAntiOn (fun t ↦ asympGE α t ε) (Icc r_one r_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_asympGE hα0 hα1 ε).mono (Icc_subset_Icc hr1_mem.1.le hr_mem.2.le))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr1_mem.1.trans ht.1, ht.2.trans hr_mem.2⟩
    rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
    have hcut_gt : ε < mpCutoff α t := by
      rw [← hcut_eq]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨ht_oo.1.le, ht_oo.2.le⟩
        ⟨hr_mem.1.le, hr_mem.2.le⟩ ht.2
    have hcut_lt1 : mpCutoff α t < 1 := by
      rw [← h1_cut]
      exact strictAntiOn_mpCutoff hα0 hα1 ⟨hr1_mem.1.le, hr1_mem.2.le⟩
        ⟨ht_oo.1.le, ht_oo.2.le⟩ ht.1
    have hcost_lt : gaussianCost (mpCutoff α t) < gaussianCost ε :=
      strictAntiOn_gaussianCost_Ioc ⟨hε_pos, hε_one.le⟩
        ⟨hε_pos.trans hcut_gt, hcut_lt1.le⟩ hcut_gt
    linarith
  have hleft_branch : ∀ r ∈ Ioo (0 : ℝ) r_star,
      min (asympGE α 0 ε) (asympGE α r_star ε) < asympGE α r ε := by
    rcases le_or_gt (gaussianCost (marchenkoPasturUpperEdge α)) (gaussianCost ε) with
      hup_le | hup_gt
    · have hanti_left : StrictAntiOn (fun t ↦ asympGE α t ε) (Icc (0 : ℝ) r_one) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          ((continuousOn_asympGE hα0 hα1 ε).mono (Icc_subset_Icc le_rfl hr1_mem.2.le))
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr1_mem.2⟩
        rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
        have hcut_gt1 : 1 < mpCutoff α t := by
          rw [← h1_cut]
          exact strictAntiOn_mpCutoff hα0 hα1 ⟨ht_oo.1.le, ht_oo.2.le⟩
            ⟨hr1_mem.1.le, hr1_mem.2.le⟩ ht.2
        have hcut_lt_up : mpCutoff α t < marchenkoPasturUpperEdge α :=
          (mpCutoff_mem_Ioo hα0 hα1 ht_oo).2
        have hcost_lt : gaussianCost (mpCutoff α t) < gaussianCost ε :=
          (strictMonoOn_gaussianCost_Ici (hcut_gt1.le : mpCutoff α t ∈ Ici 1)
            ((one_lt_marchenkoPasturUpperEdge hα0).le : marchenkoPasturUpperEdge α ∈ Ici 1)
            hcut_lt_up).trans_le hup_le
        linarith
      intro r hr
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      rcases le_or_gt r r_one with hle1 | hgt1
      · exact (hanti_mid ⟨le_rfl, hr1_lt_star.le⟩ ⟨hr1_lt_star.le, le_rfl⟩ hr1_lt_star).trans_le
          (hanti_left.antitoneOn ⟨hr.1.le, hle1⟩ ⟨hr1_mem.1.le, le_rfl⟩ hle1)
      · exact hanti_mid ⟨hgt1.le, hr.2.le⟩ ⟨hr1_lt_star.le, le_rfl⟩ hr.2
    · let g : ℝ → ℝ := fun t ↦ gaussianCost (mpCutoff α t)
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) r_one) := by
        refine continuousOn_gaussianCost.comp
          ((continuousOn_mpCutoff hα0 hα1).mono (Icc_subset_Icc le_rfl hr1_mem.2.le)) fun t ht ↦ ?_
        have hm := mpCutoff_mem_Icc hα0 hα1 ⟨ht.1, ht.2.trans hr1_mem.2.le⟩
        exact lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) hm.1
      have hg0 : g 0 = gaussianCost (marchenkoPasturUpperEdge α) := by
        simp [g, mpCutoff_zero hα0 hα1]
      have hgr1 : g r_one = 1 := by simp [g, h1_cut, gaussianCost_one]
      have hfε_gt1 : 1 < gaussianCost ε := one_lt_gaussianCost_of_ne_one hε_pos hε_one.ne
      have hmem_ivt : gaussianCost ε ∈ Icc (g r_one) (g 0) :=
        ⟨by rw [hgr1]; exact hfε_gt1.le, by rw [hg0]; exact hup_gt.le⟩
      obtain ⟨r_tilde, hrt_mem, hrt_eq⟩ :=
        intermediate_value_Icc' hr1_mem.1.le hg_cont hmem_ivt
      have hrt_pos : 0 < r_tilde := by
        refine lt_of_le_of_ne hrt_mem.1 fun h ↦ ?_
        rw [← h, hg0] at hrt_eq
        linarith
      have hrt_lt1 : r_tilde < r_one := by
        refine lt_of_le_of_ne hrt_mem.2 fun h ↦ ?_
        rw [h, hgr1] at hrt_eq
        linarith
      have hrt_oo : r_tilde ∈ Ioo (0 : ℝ) 1 := ⟨hrt_pos, hrt_lt1.trans hr1_mem.2⟩
      have hcut_rt_gt1 : 1 < mpCutoff α r_tilde := by
        rw [← h1_cut]
        exact strictAntiOn_mpCutoff hα0 hα1 ⟨hrt_oo.1.le, hrt_oo.2.le⟩
          ⟨hr1_mem.1.le, hr1_mem.2.le⟩ hrt_lt1
      have hmono_0_rt : StrictMonoOn (fun t ↦ asympGE α t ε) (Icc (0 : ℝ) r_tilde) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((continuousOn_asympGE hα0 hα1 ε).mono
            (Icc_subset_Icc le_rfl (hrt_lt1.trans hr1_mem.2).le)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hrt_oo.2⟩
        rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
        have hcut_gt : mpCutoff α r_tilde < mpCutoff α t :=
          strictAntiOn_mpCutoff hα0 hα1 ⟨ht_oo.1.le, ht_oo.2.le⟩
            ⟨hrt_oo.1.le, hrt_oo.2.le⟩ ht.2
        have hcost_gt : gaussianCost ε < gaussianCost (mpCutoff α t) := by
          rw [← hrt_eq]
          exact strictMonoOn_gaussianCost_Ici (hcut_rt_gt1.le : mpCutoff α r_tilde ∈ Ici 1)
            ((hcut_rt_gt1.trans hcut_gt).le : mpCutoff α t ∈ Ici 1) hcut_gt
        linarith
      have hanti_rt_r1 : StrictAntiOn (fun t ↦ asympGE α t ε) (Icc r_tilde r_one) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          ((continuousOn_asympGE hα0 hα1 ε).mono
            (Icc_subset_Icc hrt_pos.le hr1_mem.2.le)) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hrt_pos.trans ht.1, ht.2.trans hr1_mem.2⟩
        rw [(hasDerivAt_asympGE hα0 hα1 ht_oo ε).deriv]
        have hcut_gt1 : 1 < mpCutoff α t := by
          rw [← h1_cut]
          exact strictAntiOn_mpCutoff hα0 hα1 ⟨ht_oo.1.le, ht_oo.2.le⟩
            ⟨hr1_mem.1.le, hr1_mem.2.le⟩ ht.2
        have hcut_lt_rt : mpCutoff α t < mpCutoff α r_tilde :=
          strictAntiOn_mpCutoff hα0 hα1 ⟨hrt_oo.1.le, hrt_oo.2.le⟩
            ⟨ht_oo.1.le, ht_oo.2.le⟩ ht.1
        have hcost_lt : gaussianCost (mpCutoff α t) < gaussianCost ε := by
          rw [← hrt_eq]
          exact strictMonoOn_gaussianCost_Ici (hcut_gt1.le : mpCutoff α t ∈ Ici 1)
            (hcut_rt_gt1.le : mpCutoff α r_tilde ∈ Ici 1) hcut_lt_rt
        linarith
      intro r hr
      rcases le_or_gt r r_tilde with hle_rt | hgt_rt
      · refine lt_of_le_of_lt (min_le_left _ _) ?_
        exact hmono_0_rt ⟨le_rfl, hrt_pos.le⟩ ⟨hr.1.le, hle_rt⟩ hr.1
      · refine lt_of_le_of_lt (min_le_right _ _) ?_
        rcases le_or_gt r r_one with hle1 | hgt1
        · exact (hanti_mid ⟨le_rfl, hr1_lt_star.le⟩ ⟨hr1_lt_star.le, le_rfl⟩ hr1_lt_star).trans_le
            (hanti_rt_r1.antitoneOn ⟨hgt_rt.le, hle1⟩ ⟨hrt_lt1.le, le_rfl⟩ hle1)
        · exact hanti_mid ⟨hgt1.le, hr.2.le⟩ ⟨hr1_lt_star.le, le_rfl⟩ hr.2
  intro r hr hr_ne
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · exact hleft_branch r ⟨hr.1, hlt⟩
  · exact lt_of_le_of_lt (min_le_right _ _)
      (hmono_right ⟨le_rfl, hr_mem.2.le⟩ ⟨hgt.le, hr.2⟩ hgt)

/-- **Regime (R2) — Interior phase** (`\label{prop:phase}`): for $\alpha \in (0, 1)$ and
$\lambda_-(\alpha) < \epsilon < \epsilon_*(\alpha)$, the interior cutoff rank
$r^* = R(\epsilon; \alpha) \in (0, 1)$ is the unique global minimizer of
$\mathrm{GE}(\alpha, \cdot, \epsilon)$ on $[0, 1]$. -/
theorem global_min_interior {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_low : marchenkoPasturLowerEdge α < ε)
    (hε_lt_star : ∀ ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1,
      interiorBoundaryGap α ε_star = 0 → ε < ε_star) :
    ∀ r ∈ Icc (0 : ℝ) 1, r ≠ mpUpperTailRank α ε →
      asympGE α (mpUpperTailRank α ε) ε < asympGE α r ε := by
  obtain ⟨ε_star, ⟨hεs_oo, hεs_zero, hneg_left, _⟩, _⟩ := existsUnique_collapseThreshold hα0 hα1
  have hε_lt : ε < ε_star := hε_lt_star ε_star hεs_oo hεs_zero
  have hε_one : ε < 1 := hε_lt.trans hεs_oo.2
  have hgap_neg : interiorBoundaryGap α ε < 0 := hneg_left ε ⟨hε_low.le, hε_lt⟩
  have hgap_def : interiorBoundaryGap α ε =
      asympGE α (mpUpperTailRank α ε) ε - asympGE α 0 ε := rfl
  intro r hr hr_ne
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · linarith
  · have hmin := min_zero_or_interior_lt_all_nonzero hα0 hα1 hε_low hε_one r ⟨hpos, hr.2⟩ hr_ne
    have hmin_eq : min (asympGE α 0 ε) (asympGE α (mpUpperTailRank α ε) ε) =
        asympGE α (mpUpperTailRank α ε) ε :=
      min_eq_right (by linarith)
    rwa [hmin_eq] at hmin

/-- **Regime (R3) — Collapse phase** (`\label{prop:phase}`, repaired with $\epsilon \le 1$):
for $\alpha \in (0, 1)$ and $\epsilon_*(\alpha) \le \epsilon \le 1$, $r^* = 0$ globally minimizes
$\mathrm{GE}(\alpha, \cdot, \epsilon)$ on $[0, 1]$ (strictly for
$\epsilon_*(\alpha) < \epsilon \le 1$). -/
theorem global_min_collapse {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_one : ε ≤ 1) (hε_ge_star : ∀ ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1,
      interiorBoundaryGap α ε_star = 0 → ε_star ≤ ε) :
    (∀ r ∈ Icc (0 : ℝ) 1, asympGE α 0 ε ≤ asympGE α r ε) ∧
    ((∀ ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1,
      interiorBoundaryGap α ε_star = 0 → ε_star < ε) →
      ∀ r ∈ Icc (0 : ℝ) 1, r ≠ 0 → asympGE α 0 ε < asympGE α r ε) := by
  obtain ⟨ε_star, ⟨hεs_oo, hεs_zero, _, hpos_right⟩, _⟩ := existsUnique_collapseThreshold hα0 hα1
  have hε_ge : ε_star ≤ ε := hε_ge_star ε_star hεs_oo hεs_zero
  have hε_low : marchenkoPasturLowerEdge α < ε := hεs_oo.1.trans_le hε_ge
  rcases eq_or_lt_of_le hε_one with rfl | hε_lt1
  · have hstrict_one : ∀ r ∈ Icc (0 : ℝ) 1, r ≠ 0 → asympGE α 0 1 < asympGE α r 1 := by
      intro r hr hr0
      rw [asympGE_zero hα0 hα1, gaussianCost_one, sub_self, mul_zero,
        asympGE, asympME, gaussianCost_one, sub_self, mul_zero, mul_zero, zero_add]
      have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hcut_lt : mpCutoff α r < marchenkoPasturUpperEdge α := by
        rw [← mpCutoff_zero hα0 hα1]
        exact strictAntiOn_mpCutoff hα0 hα1 ⟨le_rfl, zero_le_one⟩ hr hr_pos
      have hcut_mem := mpCutoff_mem_Icc hα0 hα1 hr
      have hpos_int : 0 < 2 * asympDataBias α r := by
        rw [two_mul_asympDataBias_eq_integral hα0 hα1 hr]
        refine intervalIntegral.integral_pos hcut_lt ?_ ?_ ?_
        · have hcont_f : ContinuousOn gaussianCost
              (Icc (mpCutoff α r) (marchenkoPasturUpperEdge α)) :=
            continuousOn_gaussianCost.mono fun t ht ↦
              lt_of_lt_of_le (lt_of_lt_of_le (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1) ht.1
          exact ((hcont_f.sub continuousOn_const).mul
            (continuous_marchenkoPasturDensity hα0 hα1).continuousOn)
        · intro t ht
          have ht_pos : 0 < t :=
            lt_trans (marchenkoPasturLowerEdge_pos hα1) (lt_of_le_of_lt hcut_mem.1 ht.1)
          exact mul_nonneg (sub_nonneg.mpr (one_le_gaussianCost ht_pos))
            (marchenkoPasturDensity_nonneg α t)
        · set m := max (1 : ℝ) (mpCutoff α r)
          let mid := (m + marchenkoPasturUpperEdge α) / 2
          have h1_lt_up := one_lt_marchenkoPasturUpperEdge hα0
          have hmax_lt : m < marchenkoPasturUpperEdge α := max_lt h1_lt_up hcut_lt
          have hm_lt_mid : m < mid := by dsimp only [mid]; linarith
          have hmid_lt_up : mid < marchenkoPasturUpperEdge α := by dsimp only [mid]; linarith
          have hmid : mid ∈ Ioo (mpCutoff α r) (marchenkoPasturUpperEdge α) :=
            ⟨lt_of_le_of_lt (le_max_right _ _) hm_lt_mid, hmid_lt_up⟩
          have hmid_gt1 : 1 < mid :=
            lt_of_le_of_lt (le_max_left _ _) hm_lt_mid
          refine ⟨mid, ⟨hmid.1.le, hmid.2.le⟩, mul_pos
            (sub_pos.mpr (one_lt_gaussianCost_of_ne_one (zero_lt_one.trans hmid_gt1) hmid_gt1.ne'))
            (marchenkoPasturDensity_pos hα0 hα1 ⟨lt_of_le_of_lt hcut_mem.1 hmid.1, hmid.2⟩)⟩
      linarith
    exact ⟨fun r hr ↦ if h0 : r = 0 then h0 ▸ le_rfl else (hstrict_one r hr h0).le,
      fun _ r hr hr0 ↦ hstrict_one r hr hr0⟩
  · have hgap_nonneg : 0 ≤ interiorBoundaryGap α ε := by
      rcases eq_or_lt_of_le hε_ge with rfl | hgt
      · exact hεs_zero.ge
      · exact (hpos_right ε ⟨hgt, hε_lt1.le⟩).le
    have hgap_def : interiorBoundaryGap α ε =
        asympGE α (mpUpperTailRank α ε) ε - asympGE α 0 ε := rfl
    refine ⟨fun r hr ↦ ?_, fun hstrict r hr hr0 ↦ ?_⟩
    · rcases eq_or_lt_of_le hr.1 with rfl | hpos
      · exact le_rfl
      · by_cases hstar : r = mpUpperTailRank α ε
        · rw [hstar]
          linarith
        · have hmin :=
            min_zero_or_interior_lt_all_nonzero hα0 hα1 hε_low hε_lt1 r ⟨hpos, hr.2⟩ hstar
          have hmin_eq : min (asympGE α 0 ε) (asympGE α (mpUpperTailRank α ε) ε) = asympGE α 0 ε :=
            min_eq_left (by linarith)
          rw [hmin_eq] at hmin
          exact hmin.le
    · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hε_gt : ε_star < ε := hstrict ε_star hεs_oo hεs_zero
      have hgap_pos : 0 < interiorBoundaryGap α ε := hpos_right ε ⟨hε_gt, hε_lt1.le⟩
      by_cases hstar : r = mpUpperTailRank α ε
      · rw [hstar]
        linarith
      · have hmin :=
          min_zero_or_interior_lt_all_nonzero hα0 hα1 hε_low hε_lt1 r ⟨hpos, hr.2⟩ hstar
        have hmin_eq : min (asympGE α 0 ε) (asympGE α (mpUpperTailRank α ε) ε) = asympGE α 0 ε :=
          min_eq_left (by linarith)
        rwa [hmin_eq] at hmin

/-! ### 5. Phase-diagram boundary counterexample and intended-domain non-vacuity witness -/

/-- **Counterexample to the unrestricted collapse claim in Proposition 2(R3)**
(`\label{prop:phase}`): at $\alpha = 1/100$ and $\epsilon = 2$, the standing assumptions
$\alpha \in (0, 1)$, $\epsilon > 0$, and $\epsilon \ge \epsilon_*(1/100)$ hold, yet
$\mathrm{GE}(1/100, 1, 2) < \mathrm{GE}(1/100, 0, 2)$, so $r^* = 0$ is not the global
minimizer when $\epsilon \le 1$ is omitted. -/
theorem errata_phase_diagram_counterexample :
    let α : ℝ := 1 / 100
    let ε : ℝ := 2
    0 < α ∧ α < 1 ∧ 0 < ε ∧
    (∀ ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1,
      interiorBoundaryGap α ε_star = 0 → ε_star ≤ ε) ∧
    asympGE α 1 ε < asympGE α 0 ε := by
  dsimp only
  have hα0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hα1 : (1 / 100 : ℝ) < 1 := by norm_num
  refine ⟨hα0, hα1, by norm_num, fun ε_star hεs _ ↦ by linarith [hεs.2], ?_⟩
  have hs : Real.sqrt (1 / 100) = 1 / 10 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hlow : marchenkoPasturLowerEdge (1 / 100) = 81 / 100 := by
    rw [marchenkoPasturLowerEdge_def, hs]
    norm_num
  have hup : marchenkoPasturUpperEdge (1 / 100) = 121 / 100 := by
    rw [marchenkoPasturUpperEdge_def, hs]
    norm_num
  have hanti : StrictAntiOn (fun t ↦ asympGE (1 / 100) t 2) (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuousOn_asympGE hα0 hα1 2) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hasDerivAt_asympGE hα0 hα1 hr 2).deriv]
    have hcut_mem := mpCutoff_mem_Ioo hα0 hα1 hr
    have hcut_pos : 0 < mpCutoff (1 / 100) r :=
      lt_trans (marchenkoPasturLowerEdge_pos hα1) hcut_mem.1
    have hcost_lt_low :
        gaussianCost (mpCutoff (1 / 100) r) <
          gaussianCost (marchenkoPasturLowerEdge (1 / 100)) := by
      rcases le_or_gt (mpCutoff (1 / 100) r) 1 with hle1 | hgt1
      · exact strictAntiOn_gaussianCost_Ioc
          ⟨marchenkoPasturLowerEdge_pos hα1, (marchenkoPasturLowerEdge_lt_one hα0 hα1).le⟩
          ⟨hcut_pos, hle1⟩ hcut_mem.1
      · exact (strictMonoOn_gaussianCost_Ici
          (hgt1.le : mpCutoff (1 / 100) r ∈ Ici 1)
          ((one_lt_marchenkoPasturUpperEdge hα0).le : marchenkoPasturUpperEdge (1 / 100) ∈ Ici 1)
          hcut_mem.2).trans
          (gaussianCost_marchenkoPasturUpperEdge_lt_gaussianCost_marchenkoPasturLowerEdge hα0 hα1)
    have hlow_lt_2 : gaussianCost (marchenkoPasturLowerEdge (1 / 100)) < gaussianCost 2 := by
      rw [hlow, gaussianCost_def, gaussianCost_def]
      have hlog1 : Real.log (81 / 100) ≤ -(19 / 100 : ℝ) := by
        have h := Real.add_one_le_exp (-(19 / 100 : ℝ))
        have hlt : (81 / 100 : ℝ) ≤ Real.exp (-(19 / 100 : ℝ)) := by linarith
        rw [← Real.log_exp (-(19 / 100 : ℝ))]
        exact Real.log_le_log (by norm_num) hlt
      have hlog2 : (11 / 20 : ℝ) < Real.log 2 := by
        have hA : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        have hB : (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(3 / 10 : ℝ))]
        have hprod_neg : (21 / 40 : ℝ) ≤ Real.exp (-(11 / 20 : ℝ)) := by
          have hexp : Real.exp (-(11 / 20 : ℝ)) =
              Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(3 / 10 : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            norm_num
          rw [hexp]
          nlinarith
        have hpos_neg : 0 < Real.exp (-(11 / 20 : ℝ)) := Real.exp_pos _
        have hprod : Real.exp (11 / 20 : ℝ) * Real.exp (-(11 / 20 : ℝ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 : Real.exp (11 / 20 : ℝ) < 2 := by nlinarith
        rw [← Real.log_exp (11 / 20 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) h2
      have hnum : (1 : ℝ) / (81 / 100) - 19 / 100 < 1 / 2 + 11 / 20 := by norm_num
      linarith
    linarith
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-- **Intended-domain non-vacuity witness**: at $\alpha = 1/4$ and $\epsilon = 1/2$, we have
$\lambda_-(1/4) = 1/4 < 1/2 < \epsilon_*(1/4)$, placing $(\alpha, \epsilon) = (1/4, 1/2)$ strictly
inside the interior phase (R2) with nontrivial optimal rank ratio
$r^* = \int_{1/2}^{9/4} p_{\mathrm{MP}}(\lambda; 1/4)\,d\lambda \in (0, 1)$. -/
theorem intended_domain_interior_witness :
    let α : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    0 < α ∧ α < 1 ∧ marchenkoPasturLowerEdge α < ε ∧ ε < 1 ∧
    (∀ ε_star ∈ Ioo (marchenkoPasturLowerEdge α) 1,
      interiorBoundaryGap α ε_star = 0 → ε < ε_star) ∧
    mpUpperTailRank α ε ∈ Ioo (0 : ℝ) 1 := by
  dsimp only
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hlow : marchenkoPasturLowerEdge (1 / 4) = 1 / 4 := by
    rw [marchenkoPasturLowerEdge_def, hs]; norm_num
  have hup : marchenkoPasturUpperEdge (1 / 4) = 9 / 4 := by
    rw [marchenkoPasturUpperEdge_def, hs]; norm_num
  have hε_low : marchenkoPasturLowerEdge (1 / 4) < 1 / 2 := by rw [hlow]; norm_num
  have hr_mem : mpUpperTailRank (1 / 4) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    image_mpUpperTailRank_Ioo hα0 hα1 ▸ mem_image_of_mem _ ⟨hε_low, by rw [hup]; norm_num⟩
  refine ⟨hα0, hα1, hε_low, by norm_num, fun ε_star hεs hεs_zero ↦ ?_, hr_mem⟩
  have hgap_neg : interiorBoundaryGap (1 / 4) (1 / 2) < 0 := by
    have h2 : 2 * interiorBoundaryGap (1 / 4) (1 / 2) < 0 := by
      rw [two_mul_interiorBoundaryGap_eq hα0 hα1 ⟨hε_low.le, by rw [hup]; norm_num⟩]
      have hcost_eq : mpUpperTailRank (1 / 4) (1 / 2) * gaussianCost (1 / 2) =
          ∫ t in (1 / 2 : ℝ)..marchenkoPasturUpperEdge (1 / 4),
            gaussianCost (1 / 2) * marchenkoPasturDensity (1 / 4) t := by
        rw [intervalIntegral.integral_const_mul, mpUpperTailRank_def, mul_comm]
      have hcont_mp := continuous_marchenkoPasturDensity hα0 hα1
      have hcont_f : ContinuousOn gaussianCost
          (Icc (1 / 2 : ℝ) (marchenkoPasturUpperEdge (1 / 4))) :=
        continuousOn_gaussianCost.mono fun t ht ↦ lt_of_lt_of_le (by norm_num) ht.1
      have hle_up : (1 / 2 : ℝ) ≤ marchenkoPasturUpperEdge (1 / 4) := by rw [hup]; norm_num
      have hint_inv : IntervalIntegrable (fun t ↦ marchenkoPasturDensity (1 / 4) t / t) volume
          (1 / 2 : ℝ) (marchenkoPasturUpperEdge (1 / 4)) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle_up ?_
        refine hcont_mp.continuousOn.div continuousOn_id fun t ht ↦ ?_
        linarith [ht.1]
      have hint_log : IntervalIntegrable
          (fun t ↦ Real.log t * marchenkoPasturDensity (1 / 4) t) volume
          (1 / 2 : ℝ) (marchenkoPasturUpperEdge (1 / 4)) := by
        refine ContinuousOn.intervalIntegrable_of_Icc hle_up ?_
        refine ContinuousOn.mul ?_ hcont_mp.continuousOn
        refine Real.continuousOn_log.mono fun t ht ↦ ?_
        have ht_pos : 0 < t := by linarith [ht.1]
        exact ht_pos.ne'
      have hint_c : IntervalIntegrable
          (fun t ↦ gaussianCost (1 / 2) * marchenkoPasturDensity (1 / 4) t) volume
          (1 / 2 : ℝ) (marchenkoPasturUpperEdge (1 / 4)) :=
        (continuousOn_const.mul hcont_mp.continuousOn).intervalIntegrable
      rw [mpInvMoment_def, mpLogMoment_def, hcost_eq,
        ← intervalIntegral.integral_add hint_inv hint_log,
        ← intervalIntegral.integral_sub (hint_inv.add hint_log) hint_c]
      have hpos_neg : 0 < ∫ t in (1 / 2 : ℝ)..marchenkoPasturUpperEdge (1 / 4),
          (gaussianCost (1 / 2) - gaussianCost t) * marchenkoPasturDensity (1 / 4) t := by
        have hlt_up : (1 / 2 : ℝ) < marchenkoPasturUpperEdge (1 / 4) := by rw [hup]; norm_num
        have hcost_up_lt :
            gaussianCost (marchenkoPasturUpperEdge (1 / 4)) < gaussianCost (1 / 2) := by
          rw [hup, gaussianCost_def, gaussianCost_def]
          have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
          have hlog_94 : Real.log (9 / 4 : ℝ) = Real.log 9 - Real.log 4 :=
            Real.log_div (by norm_num) (by norm_num)
          have hlog_92 : Real.log (9 / 2 : ℝ) = Real.log 9 - Real.log 2 :=
            Real.log_div (by norm_num) (by norm_num)
          have hlog_4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, Real.log_pow, Nat.cast_ofNat]
          have hexp_bound : (9 / 2 : ℝ) < Real.exp (14 / 9) := by
            have hsum := Real.sum_le_exp_of_nonneg (x := (14 / 9 : ℝ)) (by norm_num) 5
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
            norm_num at hsum
            linarith
          have hlog_bound : Real.log (9 / 2) < 14 / 9 := by
            rw [← Real.log_exp (14 / 9)]
            exact Real.log_lt_log (by norm_num) hexp_bound
          have hval1 : (1 : ℝ) / (9 / 4) = 4 / 9 := by norm_num
          have hval2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
          linarith
        refine intervalIntegral.integral_pos hlt_up ?_ ?_ ?_
        · exact ((continuousOn_const.sub hcont_f).mul hcont_mp.continuousOn)
        · intro t ht
          have hcost_le : gaussianCost t ≤ gaussianCost (1 / 2) := by
            rcases le_or_gt t 1 with hle1 | hgt1
            · exact strictAntiOn_gaussianCost_Ioc.antitoneOn
                ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], hle1⟩ ht.1.le
            · have hup_ge1 : (marchenkoPasturUpperEdge (1 / 4) : ℝ) ∈ Ici 1 := by
                change 1 ≤ marchenkoPasturUpperEdge (1 / 4)
                rw [hup]; norm_num
              exact (strictMonoOn_gaussianCost_Ici.monotoneOn
                (hgt1.le : t ∈ Ici 1) hup_ge1 ht.2).trans hcost_up_lt.le
          exact mul_nonneg (sub_nonneg.mpr hcost_le) (marchenkoPasturDensity_nonneg (1 / 4) t)
        · refine ⟨1, ⟨by norm_num, by rw [hup]; norm_num⟩, ?_⟩
          rw [gaussianCost_one]
          exact mul_pos (sub_pos.mpr (one_lt_gaussianCost_of_ne_one (by norm_num) (by norm_num)))
            (marchenkoPasturDensity_pos hα0 hα1 ⟨by rw [hlow]; norm_num, by rw [hup]; norm_num⟩)
      have hcongr : (∫ t in (1 / 2 : ℝ)..marchenkoPasturUpperEdge (1 / 4),
          (marchenkoPasturDensity (1 / 4) t / t + Real.log t * marchenkoPasturDensity (1 / 4) t -
            gaussianCost (1 / 2) * marchenkoPasturDensity (1 / 4) t)) =
          -(∫ t in (1 / 2 : ℝ)..marchenkoPasturUpperEdge (1 / 4),
            (gaussianCost (1 / 2) - gaussianCost t) * marchenkoPasturDensity (1 / 4) t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [gaussianCost_def]
        ring
      linarith
    linarith
  obtain ⟨ε₀, ⟨_, hε₀_zero, hneg_left, hpos_right⟩, _⟩ := existsUnique_collapseThreshold hα0 hα1
  have hε_lt_ε₀ : (1 / 2 : ℝ) < ε₀ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hpos_right (1 / 2) ⟨hlt, by norm_num⟩]
  have hεs_eq_ε₀ : ε_star = ε₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hneg_left ε_star ⟨hεs.1.le, hlt⟩]
    · linarith [hpos_right ε_star ⟨hgt, hεs.2.le⟩]
  linarith

end Papers.arxiv_2604_12340
