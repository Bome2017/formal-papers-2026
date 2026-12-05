module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import Papers.arxiv_2611_11230.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Half-Line Balance Laws, Soliton Values, and First-Order Shifts

Formalization of Section 2 of `arXiv:2611.11230v1`: the mass and Robin
energy balance laws for the inhomogeneous half-line focusing NLS problem, exact conservation
for homogeneous Robin data, evaluation on the Robin-compatible $1$-soliton, and compatibility of
the first-order mass and energy frequency shifts.

## Main declarations

- `Papers.arxiv_2611_11230.halfLineMass_hasDerivAt`: mass balance law `\label{lem:bal}` (2.1).
- `Papers.arxiv_2611_11230.halfLineRobinEnergy_hasDerivAt`: energy balance law
  `\label{lem:bal}` (2.2).
- `Papers.arxiv_2611_11230.halfLineMass_const_of_homog` and
  `Papers.arxiv_2611_11230.halfLineRobinEnergy_const_of_homog`: conservation for $h = 0$.
- `Papers.arxiv_2611_11230.robinOneSoliton_boundary_bc`,
  `Papers.arxiv_2611_11230.robinOneSoliton_isFullLineFocusingNLSSolution`,
  `Papers.arxiv_2611_11230.robinOneSoliton_isHalfLineRobinNLSSolution`: PDE and Robin boundary
  condition for `robinOneSoliton`.
- `Papers.arxiv_2611_11230.halfLineMass_robinOneSoliton` and
  `Papers.arxiv_2611_11230.halfLineRobinEnergy_robinOneSoliton`: Theorem 2.2.
- `Papers.arxiv_2611_11230.robinOneSoliton_wall_trace`,
  `Papers.arxiv_2611_11230.robinOneSoliton_wall_trace_hasDerivAt`,
  `Papers.arxiv_2611_11230.firstOrder_mass_energy_shift_compat`: Section 2.2 first-order
  shift compatibility.

## Source correspondence

- `\label{lem:bal}`: `halfLineMass_hasDerivAt`, `halfLineRobinEnergy_hasDerivAt`,
  `halfLineMass_const_of_homog`, `halfLineRobinEnergy_const_of_homog`.
- `\label{prop:val}`, `\label{eq:values}`: `halfLineMass_robinOneSoliton`,
  `halfLineRobinEnergy_robinOneSoliton`.
- `\label{eq:first}`: `robinOneSoliton_wall_trace`, `robinOneSoliton_wall_trace_hasDerivAt`,
  `firstOrder_mass_energy_shift_compat`.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2611_11230

/-! ### Private calculus helpers -/

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).im) f'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_norm_sq_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z ↦ ‖f z‖ ^ 2) (2 * (star (f x) * f').re) x := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
  refine (((hasDerivAt_re_comp hf).pow 2).add ((hasDerivAt_im_comp hf).pow 2)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_star_mul_im {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ (star (f y) * g y).im) ((star f' * g x + star (f x) * g').im) x :=
  hasDerivAt_im_comp
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf).mul hg)

private lemma hasDerivAt_star_mul_re {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ (star (f y) * g y).re) ((star f' * g x + star (f x) * g').re) x :=
  hasDerivAt_re_comp
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf).mul hg)

private lemma contDiffAt_uncurry_Ioi_ball {u : ℝ → ℝ → ℂ} {t₀ ε : ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε))
    {x t : ℝ} (hx : x ∈ Ioi (0 : ℝ)) (ht : t ∈ Metric.ball t₀ ε) :
    ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
  (hu.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).contDiffAt
    ((isOpen_Ioi.prod Metric.isOpen_ball).mem_nhds ⟨hx, ht⟩)

private lemma contDiffOn_slice_x {u : ℝ → ℝ → ℂ} {t₀ ε t : ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε))
    (ht : t ∈ Metric.ball t₀ ε) :
    ContDiffOn ℝ 2 (fun x ↦ u x t) (Ici (0 : ℝ)) :=
  hu.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun y ↦ a * y + b) a x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).add_const b

private lemma hasDerivAt_deriv_of_contDiffAt {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have hd : ContDiffAt ℝ 1 (deriv f) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right le_rfl
    have h1 := hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa only [fderiv_apply_one_eq_deriv] using h1
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd.differentiableAt one_ne_zero).hasDerivAt

private lemma continuousOn_deriv_Ioi_of_contDiffOn {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Ici (0 : ℝ))) : ContinuousOn (deriv f) (Ioi (0 : ℝ)) := by
  have hfd := hf.continuousOn_fderivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hc0 : ContinuousOn (derivWithin f (Ici (0 : ℝ))) (Ioi (0 : ℝ)) := by
    rw [show derivWithin f (Ici (0 : ℝ)) = fun x ↦ fderivWithin ℝ f (Ici (0 : ℝ)) x 1 from
      funext fun _ ↦ fderivWithin_derivWithin.symm]
    exact (hfd.clm_apply continuousOn_const).mono Ioi_subset_Ici_self
  refine hc0.congr fun x hx ↦ ?_
  have hda : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (Ici_mem_nhds hx)).differentiableAt (by norm_num)
  exact (hda.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 x (mem_Ici.mpr (le_of_lt hx)))).symm

private lemma continuousWithinAt_deriv_spatial_zero {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Ici (0 : ℝ))) (hf0 : DifferentiableAt ℝ f 0) :
    ContinuousWithinAt (deriv f) (Ici (0 : ℝ)) 0 := by
  have hfd := hf.continuousOn_fderivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hcont : ContinuousOn (derivWithin f (Ici (0 : ℝ))) (Ici (0 : ℝ)) := by
    rw [show derivWithin f (Ici (0 : ℝ)) = fun x ↦ fderivWithin ℝ f (Ici (0 : ℝ)) x 1 from
      funext fun _ ↦ fderivWithin_derivWithin.symm]
    exact hfd.clm_apply continuousOn_const
  refine (hcont 0 self_mem_Ici).congr ?_ ?_
  · intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · exact (hf0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm
    · have hda := (hf.contDiffAt (Ici_mem_nhds hx_pos)).differentiableAt (by norm_num)
      exact (hda.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 x (mem_Ici.mpr (le_of_lt hx_pos)))).symm
  · exact (hf0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm

private lemma continuousOn_deriv_time_Ici {u : ℝ → ℝ → ℂ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε)) :
    ContinuousOn (fun x ↦ deriv (fun s ↦ u x s) t₀) (Ici (0 : ℝ)) := by
  have hud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε) :=
    (uniqueDiffOn_Ici 0).prod Metric.isOpen_ball.uniqueDiffOn
  have hfd : ContinuousOn
      (fun x ↦ fderivWithin ℝ (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε)
        (x, t₀) (0, 1)) (Ici (0 : ℝ)) :=
    ((hu.continuousOn_fderivWithin hud (by norm_num)).comp
      (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, Metric.mem_ball_self hε⟩).clm_apply continuousOn_const
  refine hfd.congr fun x hx ↦ ?_
  have hγ : HasDerivWithinAt (fun s ↦ (x, s)) (0, 1) (Metric.ball t₀ ε) t₀ :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_const t₀ x).prodMk (hasDerivAt_id t₀))
  have hF : HasFDerivWithinAt (Function.uncurry u)
      (fderivWithin ℝ (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε) (x, t₀))
      (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε) (x, t₀) :=
    (hu.differentiableOn (by norm_num) (x, t₀)
      ⟨hx, Metric.mem_ball_self hε⟩).hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (fun s ↦ u x s)
      (fderivWithin ℝ (Function.uncurry u)
        (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε) (x, t₀) (0, 1))
      (Metric.ball t₀ ε) t₀ :=
    hF.comp_hasDerivWithinAt t₀ hγ fun _ hs ↦ ⟨hx, hs⟩
  exact (hcomp.hasDerivAt (Metric.ball_mem_nhds t₀ hε)).deriv

private lemma eq_of_hasDerivAt_eq_zero_of_continuousWithinAt {F : ℝ → ℝ}
    (hcont0 : ContinuousWithinAt F (Ici (0 : ℝ)) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F 0 t) :
    ∀ t ∈ Ici (0 : ℝ), F t = F 0 := by
  have hconst_pos : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), F s = F t :=
    fun s hs t ht ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hderiv r hr).deriv) hs ht
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    hcont0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hF1 : F 1 = F 0 := by
    have hconst1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), F s = F 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hconst_pos s hs 1 zero_lt_one
    exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hconst1)
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · rfl
  · exact (hconst_pos t ht_pos 1 zero_lt_one).trans hF1

/-! ### Lemma 2.1: Mass and Robin energy balance laws -/

/-- **Mass balance law (`\label{lem:bal}`, eq. (2.1)).** For a smooth decaying solution of the
focusing cubic NLS on $(0, \infty)$ near $t_0$ satisfying $u_x(0, t) + q\,u(0, t) = h(t)$,
$\frac{d}{dt} \mathcal{N}(u(\cdot, t))\big|_{t = t_0}
  = 2\,\mathrm{Im}\bigl(\overline{u(0, t_0)}\,h(t_0)\bigr)$. -/
theorem halfLineMass_hasDerivAt {u : ℝ → ℝ → ℂ} {q : ℝ} {h : ℝ → ℂ}
    {t₀ ε : ℝ} (hε : 0 < ε)
    (hu_smooth : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε))
    (hu_diff0 : ∀ t ∈ Metric.ball t₀ ε, DifferentiableAt ℝ (fun x ↦ u x t) 0)
    (hpde : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      Complex.I * deriv (fun s ↦ u x s) t + iteratedDeriv 2 (fun y ↦ u y t) x +
        ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0)
    (hbc : ∀ t ∈ Metric.ball t₀ ε, deriv (fun x ↦ u x t) 0 + (q : ℂ) * u 0 t = h t)
    (hdecay : Tendsto (fun x ↦ u x t₀) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ u y t₀) x) atTop (𝓝 0))
    (hint₀ : IntegrableOn (fun x ↦ ‖u x t₀‖ ^ 2) (Ioi (0 : ℝ)))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hbound : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      ‖deriv (fun s ↦ ‖u x s‖ ^ 2) t‖ ≤ bound x) :
    HasDerivAt (fun t ↦ halfLineMass (fun x ↦ u x t))
      (2 * (star (u 0 t₀) * h t₀).im) t₀ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t x ↦ ‖u x t‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun t x ↦ 2 * (star (u x t) * deriv (fun s ↦ u x s) t).re
  have hF_diff : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ F s x) (F' t x) t := fun x hx t ht ↦
    hasDerivAt_norm_sq_comp (((contDiffAt_uncurry_Ioi_ball hu_smooth hx ht).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).hasDerivAt
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    exact (((contDiffOn_slice_x hu_smooth ht).continuousOn.mono
      Ioi_subset_Ici_self).norm.pow 2).aestronglyMeasurable measurableSet_Ioi
  have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    have hcu := (contDiffOn_slice_x hu_smooth ht₀).continuousOn.mono Ioi_subset_Ici_self
    have hct := (continuousOn_deriv_time_Ici hε hu_smooth).mono Ioi_subset_Ici_self
    exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hcu).mul hct))).aestronglyMeasurable
      measurableSet_Ioi
  have hbound_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ ε, ‖F' t x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    simpa only [F, (hF_diff x hx t ht).deriv] using hbound x hx t ht
  have hdiff_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    exact hF_diff x hx t ht
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hε) hF_meas hint₀ hF'_meas hbound_ae hbound_int hdiff_ae
  let G : ℝ → ℝ := fun x ↦ -2 * (star (u x t₀) * deriv (fun y ↦ u y t₀) x).im
  have hG_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (F' t₀ x) x := by
    intro x hx
    have hcx : ContDiffAt ℝ 2 (fun y ↦ u y t₀) x :=
      (contDiffAt_uncurry_Ioi_ball hu_smooth hx ht₀).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hd0 : HasDerivAt (fun y ↦ u y t₀) (deriv (fun y ↦ u y t₀) x) x :=
      (hcx.differentiableAt (by norm_num)).hasDerivAt
    have hd1 := hasDerivAt_deriv_of_contDiffAt hcx
    have hut : deriv (fun s ↦ u x s) t₀ =
        Complex.I * (iteratedDeriv 2 (fun y ↦ u y t₀) x +
          ((2 * ‖u x t₀‖ ^ 2 : ℝ) : ℂ) * u x t₀) := by
      have hmul := congrArg (Complex.I * ·) (hpde x hx t₀ ht₀)
      simp only [mul_zero, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hmul
      linear_combination -hmul
    refine ((hasDerivAt_star_mul_im hd0 hd1).const_mul (-2)).congr_deriv ?_
    simp only [F', hut, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hG_cont0 : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    have hcu0 := (contDiffOn_slice_x hu_smooth ht₀).continuousOn 0 self_mem_Ici
    have hcd0 := continuousWithinAt_deriv_spatial_zero (contDiffOn_slice_x hu_smooth ht₀)
      (hu_diff0 t₀ ht₀)
    exact continuousWithinAt_const.mul (Complex.continuous_im.continuousAt.comp_continuousWithinAt
      ((Complex.continuous_conj.continuousAt.comp_continuousWithinAt hcu0).mul hcd0))
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlim : Tendsto (fun x ↦ -2 * (star (u x t₀) * deriv (fun y ↦ u y t₀) x).im) atTop
        (𝓝 (-2 * (star (0 : ℂ) * 0).im)) :=
      tendsto_const_nhds.mul (Complex.continuous_im.continuousAt.tendsto.comp
        ((Complex.continuous_conj.continuousAt.tendsto.comp hdecay.1).mul hdecay.2))
    simpa only [map_zero, mul_zero, Complex.zero_im] using hlim
  have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv hF'_int hG_lim
  have hmass_eq : (fun t ↦ halfLineMass (fun x ↦ u x t)) =
      fun t ↦ ∫ x in Ioi (0 : ℝ), F t x :=
    funext fun t ↦ halfLineMass_def _
  rw [hmass_eq]
  refine hderiv_int.congr_deriv ?_
  rw [hint_eq, zero_sub]
  have hbc0 : deriv (fun y ↦ u y t₀) 0 = h t₀ - (q : ℂ) * u 0 t₀ :=
    eq_sub_of_add_eq (hbc t₀ ht₀)
  simp only [G, hbc0, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Robin energy balance law (`\label{lem:bal}`, eq. (2.2)).** For a smooth decaying solution of
the focusing cubic NLS on $(0, \infty)$ near $t_0$ satisfying $u_x(0, t) + q\,u(0, t) = h(t)$,
$\frac{d}{dt} \mathcal{E}_q(u(\cdot, t))\big|_{t = t_0}
  = -2\,\mathrm{Re}\bigl(\overline{u_t(0, t_0)}\,h(t_0)\bigr)$. -/
theorem halfLineRobinEnergy_hasDerivAt {u : ℝ → ℝ → ℂ} {q : ℝ} {h : ℝ → ℂ}
    {t₀ ε : ℝ} (hε : 0 < ε)
    (hu_smooth : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Metric.ball t₀ ε))
    (hu_diff0 : ∀ t ∈ Metric.ball t₀ ε, DifferentiableAt ℝ (fun x ↦ u x t) 0)
    (hpde : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      Complex.I * deriv (fun s ↦ u x s) t + iteratedDeriv 2 (fun y ↦ u y t) x +
        ((2 * ‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0)
    (hbc : ∀ t ∈ Metric.ball t₀ ε, deriv (fun x ↦ u x t) 0 + (q : ℂ) * u 0 t = h t)
    (hdecay : Tendsto (fun x ↦ deriv (fun y ↦ u y t₀) x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (fun s ↦ u x s) t₀) atTop (𝓝 0))
    (hint₀ : IntegrableOn
      (fun x ↦ ‖deriv (fun y ↦ u y t₀) x‖ ^ 2 - ‖u x t₀‖ ^ 4) (Ioi (0 : ℝ)))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hbound : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      ‖deriv (fun s ↦ ‖deriv (fun y ↦ u y s) x‖ ^ 2 - ‖u x s‖ ^ 4) t‖ ≤
        bound x) :
    HasDerivAt (fun t ↦ halfLineRobinEnergy q (fun x ↦ u x t))
      (-2 * (star (deriv (fun s ↦ u 0 s) t₀) * h t₀).re) t₀ := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let E : ℝ → ℝ → ℝ := fun t x ↦ ‖deriv (fun y ↦ u y t) x‖ ^ 2 - ‖u x t‖ ^ 4
  let E' : ℝ → ℝ → ℝ := fun t x ↦
    2 * (star (deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) * deriv (fun y ↦ u y t) x).re -
      4 * ‖u x t‖ ^ 2 * (star (u x t) * deriv (fun s ↦ u x s) t).re
  have hcomm : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ deriv (fun y ↦ u y s) x)
        (deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) t := by
    intro x hx t ht
    have hswap : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u p.2 p.1) (t, x) :=
      (contDiffAt_uncurry_Ioi_ball hu_smooth hx ht).comp (t, x)
        (contDiffAt_snd.prodMk contDiffAt_fst)
    have hsw := deriv_deriv_comm (g := fun p : ℝ × ℝ ↦ u p.2 p.1)
      (by rwa [minSmoothness_of_isRCLikeNormedField])
    simpa only [hsw] using hswap.differentiableAt_deriv_snd.hasDerivAt
  have hE_diff : ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun s ↦ E s x) (E' t x) t := by
    intro x hx t ht
    have hd_u : HasDerivAt (fun s ↦ u x s) (deriv (fun s ↦ u x s) t) t :=
      (((contDiffAt_uncurry_Ioi_ball hu_smooth hx ht).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)).hasDerivAt
    have hd_ux := hasDerivAt_norm_sq_comp (hcomm x hx t ht)
    have hd_u4 : HasDerivAt (fun s ↦ ‖u x s‖ ^ 4)
        (4 * ‖u x t‖ ^ 2 * (star (u x t) * deriv (fun s ↦ u x s) t).re) t := by
      rw [show (fun s ↦ ‖u x s‖ ^ 4) = fun s ↦ (‖u x s‖ ^ 2) ^ 2 from
        funext fun s ↦ by ring]
      exact ((hasDerivAt_norm_sq_comp hd_u).pow 2).congr_deriv (by ring)
    have hmul : (star (deriv (fun y ↦ u y t) x) *
          deriv (fun y ↦ deriv (fun s ↦ u y s) t) x).re =
        (star (deriv (fun y ↦ deriv (fun s ↦ u y s) t) x) *
          deriv (fun y ↦ u y t) x).re := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    exact (hd_ux.sub hd_u4).congr_deriv (by simp only [E', hmul])
  have hE_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (E t) μ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have hsl := contDiffOn_slice_x hu_smooth ht
    have hcu := hsl.continuousOn.mono Ioi_subset_Ici_self
    have hcux := continuousOn_deriv_Ioi_of_contDiffOn hsl
    exact ((hcux.norm.pow 2).sub (hcu.norm.pow 4)).aestronglyMeasurable measurableSet_Ioi
  have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  have hE'_meas : AEStronglyMeasurable (E' t₀) μ := by
    have hsl := contDiffOn_slice_x hu_smooth ht₀
    have hcu := hsl.continuousOn.mono Ioi_subset_Ici_self
    have hcux := continuousOn_deriv_Ioi_of_contDiffOn hsl
    have hcut := (continuousOn_deriv_time_Ici hε hu_smooth).mono Ioi_subset_Ici_self
    have hcutx : ContinuousOn (fun x ↦ deriv (fun y ↦ deriv (fun s ↦ u y s) t₀) x)
        (Ioi (0 : ℝ)) := by
      have hu1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ u p.2 p.1)
          (Metric.ball t₀ ε ×ˢ Ioi (0 : ℝ)) :=
        (hu_smooth.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).comp
          (contDiffOn_snd.prodMk contDiffOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
      have hc1 : ContDiffOn ℝ 1 (fun x ↦ deriv (fun s ↦ u x s) t₀) (Ioi (0 : ℝ)) :=
        fun x hx ↦ (TauCeti.contDiffAt_deriv_slice_left (n := 1)
          (hu1.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioi).mem_nhds
            ⟨ht₀, hx⟩))).contDiffWithinAt
      have hfd := hc1.continuousOn_fderivWithin isOpen_Ioi.uniqueDiffOn le_rfl
      have hc0 : ContinuousOn
          (derivWithin (fun y ↦ deriv (fun s ↦ u y s) t₀) (Ioi (0 : ℝ)))
          (Ioi (0 : ℝ)) := by
        rw [show derivWithin (fun y ↦ deriv (fun s ↦ u y s) t₀) (Ioi (0 : ℝ)) =
            fun x ↦ fderivWithin ℝ (fun y ↦ deriv (fun s ↦ u y s) t₀)
              (Ioi (0 : ℝ)) x 1 from funext fun _ ↦ fderivWithin_derivWithin.symm]
        exact hfd.clm_apply continuousOn_const
      refine hc0.congr fun x hx ↦ ?_
      have hda := (hc1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
      exact (hda.hasDerivAt.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hx)).symm
    have h1 : ContinuousOn
        (fun x ↦ 2 * (star (deriv (fun y ↦ deriv (fun s ↦ u y s) t₀) x) *
          deriv (fun y ↦ u y t₀) x).re) (Ioi (0 : ℝ)) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hcutx).mul hcux))
    have h2 : ContinuousOn
        (fun x ↦ 4 * ‖u x t₀‖ ^ 2 * (star (u x t₀) * deriv (fun s ↦ u x s) t₀).re)
        (Ioi (0 : ℝ)) :=
      (continuousOn_const.mul (hcu.norm.pow 2)).mul (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hcu).mul hcut))
    exact (h1.sub h2).aestronglyMeasurable measurableSet_Ioi
  have hbound_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ ε, ‖E' t x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    simpa only [E, (hE_diff x hx t ht).deriv] using hbound x hx t ht
  have hdiff_ae : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (E · x) (E' t x) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    exact hE_diff x hx t ht
  obtain ⟨hE'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ hε) hE_meas hint₀ hE'_meas hbound_ae hbound_int hdiff_ae
  let G : ℝ → ℝ := fun x ↦
    2 * (star (deriv (fun s ↦ u x s) t₀) * deriv (fun y ↦ u y t₀) x).re
  have hG_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (E' t₀ x) x := by
    intro x hx
    have hcx : ContDiffAt ℝ 2 (fun y ↦ u y t₀) x :=
      (contDiffAt_uncurry_Ioi_ball hu_smooth hx ht₀).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hswap : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u p.2 p.1) (t₀, x) :=
      (contDiffAt_uncurry_Ioi_ball hu_smooth hx ht₀).comp (t₀, x)
        (contDiffAt_snd.prodMk contDiffAt_fst)
    have hd_ut : HasDerivAt (fun y ↦ deriv (fun s ↦ u y s) t₀)
        (deriv (fun y ↦ deriv (fun s ↦ u y s) t₀) x) x :=
      (TauCeti.contDiffAt_deriv_slice_left (n := 1) hswap |>.differentiableAt
        one_ne_zero).hasDerivAt
    have hd_ux := hasDerivAt_deriv_of_contDiffAt hcx
    have huxx : iteratedDeriv 2 (fun y ↦ u y t₀) x =
        -(Complex.I * deriv (fun s ↦ u x s) t₀) -
          ((2 * ‖u x t₀‖ ^ 2 : ℝ) : ℂ) * u x t₀ := by
      linear_combination hpde x hx t₀ ht₀
    refine ((hasDerivAt_star_mul_re hd_ut hd_ux).const_mul 2).congr_deriv ?_
    simp only [E', huxx, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hG_cont0 : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    have hct0 := continuousOn_deriv_time_Ici hε hu_smooth 0 self_mem_Ici
    have hcd0 := continuousWithinAt_deriv_spatial_zero (contDiffOn_slice_x hu_smooth ht₀)
      (hu_diff0 t₀ ht₀)
    exact continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((Complex.continuous_conj.continuousAt.comp_continuousWithinAt hct0).mul hcd0))
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun x ↦ 2 * (star (deriv (fun s ↦ u x s) t₀) * deriv (fun y ↦ u y t₀) x).re)
        atTop (𝓝 (2 * (star (0 : ℂ) * 0).re)) :=
      tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
        ((Complex.continuous_conj.continuousAt.tendsto.comp hdecay.2).mul hdecay.1))
    simpa only [map_zero, mul_zero, Complex.zero_re] using hlim
  have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv hE'_int hG_lim
  have hbdy_diff : HasDerivAt (fun t ↦ q * ‖u 0 t‖ ^ 2)
      (2 * q * (star (u 0 t₀) * deriv (fun s ↦ u 0 s) t₀).re) t₀ := by
    have h0_smooth : ContDiffOn ℝ 2 (fun s ↦ u 0 s) (Metric.ball t₀ ε) :=
      hu_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hs ↦ ⟨self_mem_Ici, hs⟩
    have hd0 : HasDerivAt (fun s ↦ u 0 s) (deriv (fun s ↦ u 0 s) t₀) t₀ :=
      ((h0_smooth.contDiffAt (Metric.ball_mem_nhds t₀ hε)).differentiableAt
        (by norm_num)).hasDerivAt
    exact ((hasDerivAt_norm_sq_comp hd0).const_mul q).congr_deriv (by ring)
  have henergy_eq : (fun t ↦ halfLineRobinEnergy q (fun x ↦ u x t)) =
      fun t ↦ (∫ x in Ioi (0 : ℝ), E t x) - q * ‖u 0 t‖ ^ 2 :=
    funext fun t ↦ halfLineRobinEnergy_def q _
  rw [henergy_eq]
  refine (hderiv_int.sub hbdy_diff).congr_deriv ?_
  rw [hint_eq, zero_sub]
  have hbc0 : deriv (fun y ↦ u y t₀) 0 = h t₀ - (q : ℂ) * u 0 t₀ :=
    eq_sub_of_add_eq (hbc t₀ ht₀)
  simp only [G, hbc0, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Mass conservation for homogeneous Robin data (`\label{lem:bal}`, $h = 0$).** -/
theorem halfLineMass_const_of_homog {u : ℝ → ℝ → ℂ} {q : ℝ} {u₀ : ℝ → ℂ}
    (hsol : IsHalfLineRobinNLSSolution q 0 u₀ u)
    (hu_smooth : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (hdecay : ∀ t ∈ Ioi (0 : ℝ),
      Tendsto (fun x ↦ u x t) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 0))
    (hint : ∀ t ∈ Ioi (0 : ℝ), IntegrableOn (fun x ↦ ‖u x t‖ ^ 2) (Ioi (0 : ℝ)))
    (hdom : ∀ t₀ ∈ Ioi (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound (Ioi (0 : ℝ)) ∧
      ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε ∩ Ioi (0 : ℝ),
        ‖deriv (fun s ↦ ‖u x s‖ ^ 2) t‖ ≤ bound x)
    (hcont0 : ContinuousWithinAt (fun t ↦ halfLineMass (fun x ↦ u x t)) (Ici (0 : ℝ)) 0) :
    ∀ t ∈ Ici (0 : ℝ), halfLineMass (fun x ↦ u x t) = halfLineMass (fun x ↦ u x 0) := by
  obtain ⟨_, _, hdiff0, hpde, hbc, _⟩ := isHalfLineRobinNLSSolution_iff.mp hsol
  refine eq_of_hasDerivAt_eq_zero_of_continuousWithinAt hcont0 fun t₀ ht₀ ↦ ?_
  obtain ⟨ε, hε, bound, hbound_int, hbound⟩ := hdom t₀ ht₀
  let ε' : ℝ := min ε (t₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos (mem_Ioi.mp ht₀))
  have hsub : Metric.ball t₀ ε' ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
    have hdist : |t - t₀| < t₀ / 2 :=
      lt_of_lt_of_le (by rw [← Real.dist_eq]; exact Metric.mem_ball.mp ht) (min_le_right _ _)
    have ht0 : 0 < t₀ := mem_Ioi.mp ht₀
    have hlt := (abs_lt.mp hdist).1
    rw [mem_Ioi]; linarith
  have hsub_ball : Metric.ball t₀ ε' ⊆ Metric.ball t₀ ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hd := halfLineMass_hasDerivAt (u := u) (q := q) (h := 0) hε'
    (hu_smooth.mono (prod_mono Subset.rfl hsub))
    (fun t ht ↦ hdiff0 t (hsub ht))
    (fun x hx t ht ↦ hpde x hx t (hsub ht))
    (fun t ht ↦ hbc t (hsub ht))
    (hdecay t₀ ht₀)
    (hint t₀ ht₀)
    hbound_int
    (fun x hx t ht ↦ hbound x hx t ⟨hsub_ball ht, hsub ht⟩)
  simpa only [Pi.zero_apply, mul_zero, Complex.zero_im] using hd

/-- **Robin energy conservation for homogeneous Robin data (`\label{lem:bal}`, $h = 0$).** -/
theorem halfLineRobinEnergy_const_of_homog {u : ℝ → ℝ → ℂ} {q : ℝ}
    {u₀ : ℝ → ℂ} (hsol : IsHalfLineRobinNLSSolution q 0 u₀ u)
    (hu_smooth : ContDiffOn ℝ 2 (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (hdecay : ∀ t ∈ Ioi (0 : ℝ),
      Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (fun s ↦ u x s) t) atTop (𝓝 0))
    (hint : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ ‖deriv (fun y ↦ u y t) x‖ ^ 2 - ‖u x t‖ ^ 4)
        (Ioi (0 : ℝ)))
    (hdom : ∀ t₀ ∈ Ioi (0 : ℝ), ∃ ε > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound (Ioi (0 : ℝ)) ∧
      ∀ x ∈ Ioi (0 : ℝ), ∀ t ∈ Metric.ball t₀ ε ∩ Ioi (0 : ℝ),
        ‖deriv (fun s ↦ ‖deriv (fun y ↦ u y s) x‖ ^ 2 - ‖u x s‖ ^ 4) t‖ ≤
          bound x)
    (hcont0 :
      ContinuousWithinAt (fun t ↦ halfLineRobinEnergy q (fun x ↦ u x t)) (Ici (0 : ℝ)) 0) :
    ∀ t ∈ Ici (0 : ℝ),
      halfLineRobinEnergy q (fun x ↦ u x t) = halfLineRobinEnergy q (fun x ↦ u x 0) := by
  obtain ⟨_, _, hdiff0, hpde, hbc, _⟩ := isHalfLineRobinNLSSolution_iff.mp hsol
  refine eq_of_hasDerivAt_eq_zero_of_continuousWithinAt hcont0 fun t₀ ht₀ ↦ ?_
  obtain ⟨ε, hε, bound, hbound_int, hbound⟩ := hdom t₀ ht₀
  let ε' : ℝ := min ε (t₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos (mem_Ioi.mp ht₀))
  have hsub : Metric.ball t₀ ε' ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
    have hdist : |t - t₀| < t₀ / 2 :=
      lt_of_lt_of_le (by rw [← Real.dist_eq]; exact Metric.mem_ball.mp ht) (min_le_right _ _)
    have ht0 : 0 < t₀ := mem_Ioi.mp ht₀
    have hlt := (abs_lt.mp hdist).1
    rw [mem_Ioi]; linarith
  have hsub_ball : Metric.ball t₀ ε' ⊆ Metric.ball t₀ ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hd := halfLineRobinEnergy_hasDerivAt (u := u) (q := q) (h := 0) hε'
    (hu_smooth.mono (prod_mono Subset.rfl hsub))
    (fun t ht ↦ hdiff0 t (hsub ht))
    (fun x hx t ht ↦ hpde x hx t (hsub ht))
    (fun t ht ↦ hbc t (hsub ht))
    (hdecay t₀ ht₀)
    (hint t₀ ht₀)
    hbound_int
    (fun x hx t ht ↦ hbound x hx t ⟨hsub_ball ht, hsub ht⟩)
  simpa only [Pi.zero_apply, mul_zero, Complex.zero_re] using hd

/-! ### Robin 1-soliton PDE/BC and Theorem 2.2 -/

private lemma hasDerivAt_real_tanh (y : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh y)⁻¹ ^ 2) y := by
  have hcosh_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  rw [show Real.tanh = fun z ↦ Real.sinh z / Real.cosh z from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hcosh_ne).congr_deriv ?_
  have hsq : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
  field_simp [hcosh_ne]
  nlinarith

private lemma one_sub_tanh_sq (y : ℝ) : 1 - Real.tanh y ^ 2 = (Real.cosh y)⁻¹ ^ 2 := by
  have hcosh_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hsq : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  linarith

private lemma tendsto_real_tanh_atTop : Tendsto Real.tanh atTop (𝓝 (1 : ℝ)) := by
  have hsub : Tendsto (fun y : ℝ ↦ Real.exp (-2 * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y))) atTop
      (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hsub).div (tendsto_const_nhds.add hsub) (by norm_num)
  rw [sub_zero, add_zero, div_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun y ↦ ?_)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp y ≠ 0 := Real.exp_ne_zero y
  rw [show Real.exp (-2 * y) = Real.exp (-y) / Real.exp y by
    rw [show -2 * y = -y - y by ring, Real.exp_sub]]
  field_simp [hexp]

private lemma robinOneSoliton_norm_sq {A c₀ s : ℝ} (hs : s = 1 ∨ s = -1) (x t : ℝ) :
    ‖robinOneSoliton A c₀ s x t‖ ^ 2 = A ^ 2 * (Real.cosh (A * x + c₀))⁻¹ ^ 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_exp : ‖Complex.exp (Complex.I * (A ^ 2 * t : ℝ))‖ = 1 := by
    simpa only [← Complex.ofReal_mul] using Complex.norm_exp_I_mul_ofReal (A ^ 2 * t)
  rw [robinOneSoliton_apply, norm_mul, Complex.norm_real, hnorm_exp, mul_one,
    Real.norm_eq_abs, sq_abs]
  calc (s * A * (Real.cosh (A * x + c₀))⁻¹) ^ 2
      = s ^ 2 * (A ^ 2 * (Real.cosh (A * x + c₀))⁻¹ ^ 2) := by ring
    _ = A ^ 2 * (Real.cosh (A * x + c₀))⁻¹ ^ 2 := by rw [hs2, one_mul]

private lemma robinOneSoliton_hasDerivAt_x (A c₀ s x t : ℝ) :
    HasDerivAt (fun y ↦ robinOneSoliton A c₀ s y t)
      ((-(s * A ^ 2 * Real.sinh (A * x + c₀) * (Real.cosh (A * x + c₀))⁻¹ ^ 2) : ℝ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ))) x := by
  have hθ := hasDerivAt_affine A c₀ x
  have hch : HasDerivAt (fun y ↦ Real.cosh (A * y + c₀)) (Real.sinh (A * x + c₀) * A) x :=
    (Real.hasDerivAt_cosh _).comp x hθ
  have hinv := hch.inv (Real.cosh_pos _).ne'
  have hreal : HasDerivAt (fun y ↦ ((s * A * (Real.cosh (A * y + c₀))⁻¹ : ℝ) : ℂ))
      ((-(s * A ^ 2 * Real.sinh (A * x + c₀) *
        (Real.cosh (A * x + c₀))⁻¹ ^ 2) : ℝ) : ℂ) x := by
    refine ((hinv.const_mul (s * A)).ofReal_comp).congr_deriv ?_
    congr 1; ring
  rw [show (fun y ↦ robinOneSoliton A c₀ s y t) = fun y ↦
      ((s * A * (Real.cosh (A * y + c₀))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) from
    funext fun y ↦ robinOneSoliton_apply ..]
  exact hreal.mul_const _

private lemma robinOneSoliton_deriv_x (A c₀ s x t : ℝ) :
    deriv (fun y ↦ robinOneSoliton A c₀ s y t) x =
      ((-(s * A ^ 2 * Real.sinh (A * x + c₀) *
        (Real.cosh (A * x + c₀))⁻¹ ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) :=
  (robinOneSoliton_hasDerivAt_x A c₀ s x t).deriv

private lemma robinOneSoliton_iteratedDeriv2_x (A c₀ s x t : ℝ) :
    iteratedDeriv 2 (fun y ↦ robinOneSoliton A c₀ s y t) x =
      ((s * A ^ 3 * (Real.cosh (A * x + c₀))⁻¹ -
        2 * s * A ^ 3 * (Real.cosh (A * x + c₀))⁻¹ ^ 3 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv (fun y ↦ robinOneSoliton A c₀ s y t) = fun y ↦
      ((-(s * A ^ 2 * Real.sinh (A * y + c₀) *
        (Real.cosh (A * y + c₀))⁻¹ ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) from
    funext fun y ↦ robinOneSoliton_deriv_x A c₀ s y t]
  have hθ := hasDerivAt_affine A c₀ x
  have hsh : HasDerivAt (fun y ↦ Real.sinh (A * y + c₀)) (Real.cosh (A * x + c₀) * A) x :=
    (Real.hasDerivAt_sinh _).comp x hθ
  have hch : HasDerivAt (fun y ↦ Real.cosh (A * y + c₀)) (Real.sinh (A * x + c₀) * A) x :=
    (Real.hasDerivAt_cosh _).comp x hθ
  have hinv2 : HasDerivAt (fun y ↦ (Real.cosh (A * y + c₀))⁻¹ ^ 2)
      (2 * (Real.cosh (A * x + c₀))⁻¹ *
        (-(Real.sinh (A * x + c₀) * A) / Real.cosh (A * x + c₀) ^ 2)) x := by
    have h0 := (hch.inv (Real.cosh_pos _).ne').pow 2
    dsimp only [Pi.pow_apply, Pi.inv_apply] at h0
    convert h0 using 1; norm_num
  have hprod : HasDerivAt
      (fun y ↦ -(s * A ^ 2 * Real.sinh (A * y + c₀) * (Real.cosh (A * y + c₀))⁻¹ ^ 2))
      (-(s * A ^ 2 * (Real.cosh (A * x + c₀) * A * (Real.cosh (A * x + c₀))⁻¹ ^ 2 +
        Real.sinh (A * x + c₀) * (2 * (Real.cosh (A * x + c₀))⁻¹ *
          (-(Real.sinh (A * x + c₀) * A) / Real.cosh (A * x + c₀) ^ 2))))) x := by
    have h0 := ((hsh.mul hinv2).const_mul (s * A ^ 2)).neg
    convert h0 using 1
    ext y; simp only [Pi.neg_apply, Pi.mul_apply]; ring
  have hcosh_ne : Real.cosh (A * x + c₀) ≠ 0 := (Real.cosh_pos _).ne'
  have hsq : Real.cosh (A * x + c₀) ^ 2 - Real.sinh (A * x + c₀) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hderiv_val : -(s * A ^ 2 *
      (Real.cosh (A * x + c₀) * A * (Real.cosh (A * x + c₀))⁻¹ ^ 2 +
        Real.sinh (A * x + c₀) * (2 * (Real.cosh (A * x + c₀))⁻¹ *
          (-(Real.sinh (A * x + c₀) * A) / Real.cosh (A * x + c₀) ^ 2)))) =
      s * A ^ 3 * (Real.cosh (A * x + c₀))⁻¹ -
        2 * s * A ^ 3 * (Real.cosh (A * x + c₀))⁻¹ ^ 3 := by
    field_simp [hcosh_ne]
    linear_combination -2 * s * A ^ 3 * hsq
  exact ((hprod.congr_deriv hderiv_val).ofReal_comp.mul_const _).deriv

private lemma robinOneSoliton_contDiff_x (A c₀ s t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ robinOneSoliton A c₀ s x t) := by
  rw [show (fun x ↦ robinOneSoliton A c₀ s x t) = fun x ↦
      Complex.ofRealCLM (s * A * (Real.cosh (A * x + c₀))⁻¹) *
        Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) from
    funext fun x ↦ robinOneSoliton_apply ..]
  have hcosh : ContDiff ℝ 2 (fun x : ℝ ↦ Real.cosh (A * x + c₀)) :=
    Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hinv := hcosh.inv fun x ↦ (Real.cosh_pos _).ne'
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinv)).mul contDiff_const

private lemma robinOneSoliton_hasDerivAt_t (A c₀ s x t : ℝ) :
    HasDerivAt (fun τ ↦ robinOneSoliton A c₀ s x τ)
      (Complex.I * (A ^ 2 : ℂ) * robinOneSoliton A c₀ s x t) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (A ^ 2 * τ : ℝ)))
      (Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) * (Complex.I * (A ^ 2 : ℂ))) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ A ^ 2 * τ) (A ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (A ^ 2)
    have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((A ^ 2 * τ : ℝ) : ℂ))
        (Complex.I * (A ^ 2 : ℂ)) t := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
        h1.ofReal_comp.const_mul Complex.I
    exact hlin.cexp
  rw [show (fun τ ↦ robinOneSoliton A c₀ s x τ) = fun τ ↦
      ((s * A * (Real.cosh (A * x + c₀))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (A ^ 2 * τ : ℝ)) from
    funext fun τ ↦ robinOneSoliton_apply ..]
  refine (hexp.const_mul _).congr_deriv ?_
  rw [robinOneSoliton_apply]; ring

/-- **Robin boundary condition for `robinOneSoliton`.** For $A > 0$, $s \in \{\pm 1\}$, and
$\tanh c_0 = q / A$, the $1$-soliton satisfies $u_x(0, t) + q\,u(0, t) = 0$ for all
$t \in \mathbb{R}$. -/
theorem robinOneSoliton_boundary_bc {A c₀ s q : ℝ} (hA : 0 < A) (_hs : s = 1 ∨ s = -1)
    (hc₀ : Real.tanh c₀ = q / A) (t : ℝ) :
    deriv (fun x ↦ robinOneSoliton A c₀ s x t) 0 +
      (q : ℂ) * robinOneSoliton A c₀ s 0 t = 0 := by
  rw [robinOneSoliton_deriv_x, robinOneSoliton_apply, mul_zero, zero_add]
  have hsinh : Real.sinh c₀ = (q / A) * Real.cosh c₀ := by
    rw [← hc₀, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos c₀).ne']
  have hcosh_ne : Real.cosh c₀ ≠ 0 := (Real.cosh_pos c₀).ne'
  have hA_ne : A ≠ 0 := hA.ne'
  have halg : -(s * A ^ 2 * Real.sinh c₀ * (Real.cosh c₀)⁻¹ ^ 2) +
      q * (s * A * (Real.cosh c₀)⁻¹) = 0 := by
    rw [hsinh]; field_simp [hcosh_ne, hA_ne]; ring
  set E : ℂ := Complex.exp (Complex.I * (A ^ 2 * t : ℝ))
  set a : ℝ := -(s * A ^ 2 * Real.sinh c₀ * (Real.cosh c₀)⁻¹ ^ 2)
  set b : ℝ := s * A * (Real.cosh c₀)⁻¹
  calc (a : ℂ) * E + (q : ℂ) * ((b : ℂ) * E)
      = ((a + q * b : ℝ) : ℂ) * E := by push_cast; ring
    _ = 0 := by rw [halg, Complex.ofReal_zero, zero_mul]

/-- **Full-line focusing NLS verification for `robinOneSoliton`.** For $s \in \{\pm 1\}$,
`robinOneSoliton A c₀ s` is a classical full-line solution of
$i u_t + u_{xx} + 2|u|^2 u = 0$. -/
theorem robinOneSoliton_isFullLineFocusingNLSSolution {A c₀ s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsFullLineFocusingNLSSolution (robinOneSoliton A c₀ s) := by
  rw [isFullLineFocusingNLSSolution_iff]
  refine ⟨fun t x ↦ (robinOneSoliton_hasDerivAt_t A c₀ s x t).differentiableAt,
    fun t ↦ robinOneSoliton_contDiff_x A c₀ s t, fun t x ↦ ?_⟩
  rw [(robinOneSoliton_hasDerivAt_t A c₀ s x t).deriv, robinOneSoliton_iteratedDeriv2_x,
    robinOneSoliton_norm_sq hs, robinOneSoliton_apply]
  set c : ℝ := (Real.cosh (A * x + c₀))⁻¹
  set E : ℂ := Complex.exp (Complex.I * (A ^ 2 * t : ℝ))
  have halg : -(A ^ 2 * (s * A * c)) + (s * A ^ 3 * c - 2 * s * A ^ 3 * c ^ 3) +
      2 * (A ^ 2 * c ^ 2) * (s * A * c) = 0 := by ring
  calc Complex.I * (Complex.I * (A ^ 2 : ℂ) * (((s * A * c : ℝ) : ℂ) * E)) +
        ((s * A ^ 3 * c - 2 * s * A ^ 3 * c ^ 3 : ℝ) : ℂ) * E +
        ((2 * (A ^ 2 * c ^ 2) : ℝ) : ℂ) * (((s * A * c : ℝ) : ℂ) * E)
      = (Complex.I * Complex.I * ((A ^ 2 * (s * A * c) : ℝ) : ℂ) +
          ((s * A ^ 3 * c - 2 * s * A ^ 3 * c ^ 3 +
            2 * (A ^ 2 * c ^ 2) * (s * A * c) : ℝ) : ℂ)) * E := by push_cast; ring
    _ = ((-(A ^ 2 * (s * A * c)) + (s * A ^ 3 * c - 2 * s * A ^ 3 * c ^ 3) +
          2 * (A ^ 2 * c ^ 2) * (s * A * c) : ℝ) : ℂ) * E := by
        rw [Complex.I_mul_I]; push_cast; ring
    _ = 0 := by rw [halg, Complex.ofReal_zero, zero_mul]

/-- **Half-line homogeneous Robin NLS verification for `robinOneSoliton`.** For $A > 0$,
$s \in \{\pm 1\}$, and $\tanh c_0 = q / A$, `robinOneSoliton A c₀ s` solves the half-line
focusing NLS problem with homogeneous Robin parameter $q$. -/
theorem robinOneSoliton_isHalfLineRobinNLSSolution {A c₀ s q : ℝ} (hA : 0 < A)
    (hs : s = 1 ∨ s = -1) (hc₀ : Real.tanh c₀ = q / A) :
    IsHalfLineRobinNLSSolution q 0 (fun x ↦ robinOneSoliton A c₀ s x 0)
      (robinOneSoliton A c₀ s) := by
  have hfull := isFullLineFocusingNLSSolution_iff.mp
    (robinOneSoliton_isFullLineFocusingNLSSolution (A := A) (c₀ := c₀) hs)
  rw [isHalfLineRobinNLSSolution_iff]
  refine ⟨fun x _ t _ ↦ hfull.1 t x, fun t _ ↦ (hfull.2.1 t).contDiffOn,
    fun t _ ↦ (robinOneSoliton_hasDerivAt_x A c₀ s 0 t).differentiableAt,
    fun x _ t _ ↦ hfull.2.2 t x, fun t _ ↦ robinOneSoliton_boundary_bc hA hs hc₀ t,
    fun _ _ ↦ rfl⟩

/-- **Theorem 2.2 — Mass of the Robin 1-soliton.**
For $A > 0$, $s \in \{\pm 1\}$, and $\tanh c_0 = q / A$,
$\mathcal{N}(u(\cdot, t)) = A - q$. -/
theorem halfLineMass_robinOneSoliton {A c₀ s q : ℝ} (hA : 0 < A) (hs : s = 1 ∨ s = -1)
    (hc₀ : Real.tanh c₀ = q / A) (t : ℝ) :
    halfLineMass (fun x ↦ robinOneSoliton A c₀ s x t) = A - q := by
  rw [halfLineMass_def]
  let g : ℝ → ℝ := fun x ↦ A * Real.tanh (A * x + c₀)
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt g (‖robinOneSoliton A c₀ s x t‖ ^ 2) x := fun x ↦ by
    refine (((hasDerivAt_real_tanh (A * x + c₀)).comp x
      (hasDerivAt_affine A c₀ x)).const_mul A).congr_deriv ?_
    rw [robinOneSoliton_norm_sq hs]; ring
  have hg_lim : Tendsto g atTop (𝓝 A) := by
    have hθ_lim : Tendsto (fun x : ℝ ↦ A * x + c₀) atTop atTop :=
      (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
    change Tendsto (fun x ↦ A * (Real.tanh ∘ fun y ↦ A * y + c₀) x) atTop (𝓝 A)
    simpa only [mul_one] using tendsto_const_nhds.mul (tendsto_real_tanh_atTop.comp hθ_lim)
  have hint : IntegrableOn (fun x ↦ ‖robinOneSoliton A c₀ s x t‖ ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg (hg_deriv 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hg_deriv x) (fun x _ ↦ sq_nonneg _) hg_lim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hg_deriv x) hint hg_lim]
  simp only [g, mul_zero, zero_add, hc₀]
  have hA_ne : A ≠ 0 := hA.ne'
  field_simp [hA_ne]

/-- **Theorem 2.2 — Robin energy of the Robin 1-soliton.** For $A > 0$, $s \in \{\pm 1\}$, and
$\tanh c_0 = q / A$,
$\mathcal{E}_q(u(\cdot, t)) = -\frac{1}{3}(A^3 - q^3)$. -/
theorem halfLineRobinEnergy_robinOneSoliton {A c₀ s q : ℝ} (hA : 0 < A)
    (hs : s = 1 ∨ s = -1) (hc₀ : Real.tanh c₀ = q / A) (t : ℝ) :
    halfLineRobinEnergy q (fun x ↦ robinOneSoliton A c₀ s x t) = -(A ^ 3 - q ^ 3) / 3 := by
  rw [halfLineRobinEnergy_def]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_exp : ‖Complex.exp (Complex.I * (A ^ 2 * t : ℝ))‖ = 1 := by
    simpa only [← Complex.ofReal_mul] using Complex.norm_exp_I_mul_ofReal (A ^ 2 * t)
  have hnorm4 : ∀ x, ‖robinOneSoliton A c₀ s x t‖ ^ 4 =
      A ^ 4 * (Real.cosh (A * x + c₀))⁻¹ ^ 4 := fun x ↦ by
    rw [show ‖robinOneSoliton A c₀ s x t‖ ^ 4 =
      (‖robinOneSoliton A c₀ s x t‖ ^ 2) ^ 2 by ring, robinOneSoliton_norm_sq hs]
    ring
  have hderiv_norm2 : ∀ x, ‖deriv (fun y ↦ robinOneSoliton A c₀ s y t) x‖ ^ 2 =
      A ^ 4 * Real.tanh (A * x + c₀) ^ 2 * (Real.cosh (A * x + c₀))⁻¹ ^ 2 := fun x ↦ by
    rw [robinOneSoliton_deriv_x, norm_mul, Complex.norm_real, hnorm_exp, mul_one,
      Real.norm_eq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh]
    calc (-(s * A ^ 2 * Real.sinh (A * x + c₀) * (Real.cosh (A * x + c₀))⁻¹ ^ 2)) ^ 2
        = s ^ 2 * (A ^ 4 * (Real.sinh (A * x + c₀) / Real.cosh (A * x + c₀)) ^ 2 *
          (Real.cosh (A * x + c₀))⁻¹ ^ 2) := by ring
      _ = A ^ 4 * (Real.sinh (A * x + c₀) / Real.cosh (A * x + c₀)) ^ 2 *
          (Real.cosh (A * x + c₀))⁻¹ ^ 2 := by rw [hs2, one_mul]
  have hθ_lim : Tendsto (fun x : ℝ ↦ A * x + c₀) atTop atTop :=
    (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
  let g₁ : ℝ → ℝ := fun x ↦ A ^ 3 / 3 * Real.tanh (A * x + c₀) ^ 3
  have hg₁_deriv : ∀ x : ℝ,
      HasDerivAt g₁
        (‖deriv (fun y ↦ robinOneSoliton A c₀ s y t) x‖ ^ 2) x := fun x ↦ by
    have ht1 := (hasDerivAt_real_tanh (A * x + c₀)).comp x (hasDerivAt_affine A c₀ x)
    refine ((ht1.pow 3).const_mul (A ^ 3 / 3)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hderiv_norm2]; ring
  have hg₁_lim : Tendsto g₁ atTop (𝓝 (A ^ 3 / 3)) := by
    change Tendsto (fun x ↦ A ^ 3 / 3 * (Real.tanh ∘ fun y ↦ A * y + c₀) x ^ 3) atTop
      (𝓝 (A ^ 3 / 3))
    simpa only [one_pow, mul_one] using
      tendsto_const_nhds.mul ((tendsto_real_tanh_atTop.comp hθ_lim).pow 3)
  have hint₁ : IntegrableOn
      (fun x ↦ ‖deriv (fun y ↦ robinOneSoliton A c₀ s y t) x‖ ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg (hg₁_deriv 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hg₁_deriv x) (fun x _ ↦ sq_nonneg _) hg₁_lim
  have int₁ :
      (∫ x in Ioi (0 : ℝ), ‖deriv (fun y ↦ robinOneSoliton A c₀ s y t) x‖ ^ 2) =
        A ^ 3 / 3 - A ^ 3 / 3 * Real.tanh c₀ ^ 3 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hg₁_deriv x) hint₁ hg₁_lim]
    simp only [g₁, mul_zero, zero_add]
  let g₂ : ℝ → ℝ := fun x ↦
    A ^ 3 * (Real.tanh (A * x + c₀) - Real.tanh (A * x + c₀) ^ 3 / 3)
  have hg₂_deriv : ∀ x : ℝ,
      HasDerivAt g₂ (‖robinOneSoliton A c₀ s x t‖ ^ 4) x := fun x ↦ by
    have ht1 := (hasDerivAt_real_tanh (A * x + c₀)).comp x (hasDerivAt_affine A c₀ x)
    refine ((ht1.sub ((ht1.pow 3).div_const 3)).const_mul (A ^ 3)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hnorm4]
    calc A ^ 3 * ((Real.cosh (A * x + c₀))⁻¹ ^ 2 * A -
          3 * Real.tanh (A * x + c₀) ^ 2 * ((Real.cosh (A * x + c₀))⁻¹ ^ 2 * A) / 3)
        = A ^ 4 * (Real.cosh (A * x + c₀))⁻¹ ^ 2 *
            (1 - Real.tanh (A * x + c₀) ^ 2) := by ring
      _ = A ^ 4 * (Real.cosh (A * x + c₀))⁻¹ ^ 4 := by
          rw [one_sub_tanh_sq]; ring
  have hg₂_lim : Tendsto g₂ atTop (𝓝 (A ^ 3 * (1 - 1 / 3))) := by
    have hlim := tendsto_real_tanh_atTop.comp hθ_lim
    change Tendsto (fun x ↦ A ^ 3 * ((Real.tanh ∘ fun y ↦ A * y + c₀) x -
      (Real.tanh ∘ fun y ↦ A * y + c₀) x ^ 3 / 3)) atTop (𝓝 (A ^ 3 * (1 - 1 / 3)))
    simpa only [one_pow] using tendsto_const_nhds.mul (hlim.sub ((hlim.pow 3).div_const 3))
  have hint₂ : IntegrableOn
      (fun x ↦ ‖robinOneSoliton A c₀ s x t‖ ^ 4) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg (hg₂_deriv 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hg₂_deriv x) (fun x _ ↦ by positivity) hg₂_lim
  have int₂ : (∫ x in Ioi (0 : ℝ), ‖robinOneSoliton A c₀ s x t‖ ^ 4) =
      A ^ 3 * (1 - 1 / 3) - A ^ 3 * (Real.tanh c₀ - Real.tanh c₀ ^ 3 / 3) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hg₂_deriv x) hint₂ hg₂_lim]
    simp only [g₂, mul_zero, zero_add]
  rw [integral_sub hint₁ hint₂, int₁, int₂, robinOneSoliton_norm_sq hs, mul_zero,
    zero_add, ← one_sub_tanh_sq c₀, hc₀]
  have hA_ne : A ≠ 0 := hA.ne'
  field_simp [hA_ne]; ring

/-! ### Section 2.2: First-order frequency shift -/

/-- **Wall Dirichlet trace of the Robin 1-soliton.** For $A > 0$, $s \in \{\pm 1\}$, and
$\tanh c_0 = q / A$,
$u(0, t) = s \sqrt{A^2 - q^2}\,e^{i A^2 t}$. -/
theorem robinOneSoliton_wall_trace {A c₀ s q : ℝ} (hA : 0 < A) (_hs : s = 1 ∨ s = -1)
    (hc₀ : Real.tanh c₀ = q / A) (t : ℝ) :
    robinOneSoliton A c₀ s 0 t =
      (s * Real.sqrt (A ^ 2 - q ^ 2) : ℝ) * Complex.exp (Complex.I * (A ^ 2 * t : ℝ)) := by
  rw [robinOneSoliton_apply, mul_zero, zero_add]
  have hA_ne : A ≠ 0 := hA.ne'
  have hsech : A * (Real.cosh c₀)⁻¹ = Real.sqrt (A ^ 2 - q ^ 2) := by
    have hsq : (A * (Real.cosh c₀)⁻¹) ^ 2 = A ^ 2 - q ^ 2 := by
      calc (A * (Real.cosh c₀)⁻¹) ^ 2
          = A ^ 2 * (Real.cosh c₀)⁻¹ ^ 2 := by ring
        _ = A ^ 2 * (1 - Real.tanh c₀ ^ 2) := by rw [one_sub_tanh_sq]
        _ = A ^ 2 * (1 - (q / A) ^ 2) := by rw [hc₀]
        _ = A ^ 2 - q ^ 2 := by field_simp [hA_ne]
    have hnonneg : 0 ≤ A * (Real.cosh c₀)⁻¹ :=
      mul_nonneg hA.le (inv_nonneg.mpr (Real.cosh_pos c₀).le)
    rw [← hsq, Real.sqrt_sq hnonneg]
  rw [mul_assoc, hsech]

/-- **Time derivative of the wall Dirichlet trace.** For all $t \in \mathbb{R}$,
$\partial_t u(0, t) = i A^2 u(0, t)$. -/
theorem robinOneSoliton_wall_trace_hasDerivAt (A c₀ s t : ℝ) :
    HasDerivAt (fun τ ↦ robinOneSoliton A c₀ s 0 τ)
      (Complex.I * (A ^ 2 : ℂ) * robinOneSoliton A c₀ s 0 t) t :=
  robinOneSoliton_hasDerivAt_t A c₀ s 0 t

/-- **First-order mass/energy shift compatibility.**
For $A > 0$, $s \in \{\pm 1\}$, $\tanh c_0 = q / A$, and $h \in L^1(0, \infty)$, the first-order
amplitude shifts derived from the mass balance (2.1) and energy balance (2.2) coincide and both
equal $2 s \sqrt{A^2 - q^2}\,\mathrm{Im}\int_0^\infty h(t)\,e^{-i A^2 t}\,dt$. -/
theorem firstOrder_mass_energy_shift_compat {A c₀ s q : ℝ} {h : ℝ → ℂ}
    (hA : 0 < A) (hs : s = 1 ∨ s = -1) (hc₀ : Real.tanh c₀ = q / A)
    (_hh : IntegrableOn h (Ioi (0 : ℝ))) :
    2 * (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).im =
        (A ^ 2)⁻¹ * (2 * (∫ t in Ioi (0 : ℝ),
          star (deriv (fun τ ↦ robinOneSoliton A c₀ s 0 τ) t) * h t).re) ∧
      2 * (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).im =
        2 * s * Real.sqrt (A ^ 2 - q ^ 2) *
          (∫ t in Ioi (0 : ℝ), h t * Complex.exp (-Complex.I * (A ^ 2 * t : ℝ))).im := by
  have htrace := robinOneSoliton_wall_trace hA hs hc₀
  have hconj_exp : ∀ t : ℝ,
      star (Complex.exp (Complex.I * (A ^ 2 * t : ℝ))) =
        Complex.exp (-Complex.I * (A ^ 2 * t : ℝ)) := fun t ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hstar_trace : ∀ t, star (robinOneSoliton A c₀ s 0 t) * h t =
      ((s * Real.sqrt (A ^ 2 - q ^ 2) : ℝ) : ℂ) *
        (h t * Complex.exp (-Complex.I * (A ^ 2 * t : ℝ))) := fun t ↦ by
    rw [htrace, star_mul, hconj_exp, Complex.star_def, Complex.conj_ofReal]
    ring
  have hderiv_trace : ∀ t,
      star (deriv (fun τ ↦ robinOneSoliton A c₀ s 0 τ) t) * h t =
        (-Complex.I * (A ^ 2 : ℂ)) * (star (robinOneSoliton A c₀ s 0 t) * h t) := fun t ↦ by
    rw [(robinOneSoliton_wall_trace_hasDerivAt A c₀ s t).deriv]
    simp only [star_mul, Complex.star_def, map_pow, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmass_int_eq :
      (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t) =
        ((s * Real.sqrt (A ^ 2 - q ^ 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), h t * Complex.exp (-Complex.I * (A ^ 2 * t : ℝ)) := by
    simp_rw [hstar_trace, integral_const_mul]
  have henergy_int_eq :
      (∫ t in Ioi (0 : ℝ), star (deriv (fun τ ↦ robinOneSoliton A c₀ s 0 τ) t) * h t) =
        (-Complex.I * (A ^ 2 : ℂ)) *
          ∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t := by
    simp_rw [hderiv_trace, integral_const_mul]
  have hmass_im :
      2 * (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).im =
        2 * s * Real.sqrt (A ^ 2 - q ^ 2) *
          (∫ t in Ioi (0 : ℝ), h t * Complex.exp (-Complex.I * (A ^ 2 * t : ℝ))).im := by
    rw [hmass_int_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have henergy_re :
      (A ^ 2)⁻¹ * (2 * (∫ t in Ioi (0 : ℝ),
        star (deriv (fun τ ↦ robinOneSoliton A c₀ s 0 τ) t) * h t).re) =
        2 * (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).im := by
    rw [henergy_int_eq]
    have hre : ((-Complex.I * (A ^ 2 : ℂ)) *
        ∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).re =
        A ^ 2 * (∫ t in Ioi (0 : ℝ), star (robinOneSoliton A c₀ s 0 t) * h t).im := by
      simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    have hA_ne : A ^ 2 ≠ 0 := pow_ne_zero 2 hA.ne'
    field_simp [hA_ne]
  exact ⟨henergy_re.symm, hmass_im⟩

end Papers.arxiv_2611_11230
