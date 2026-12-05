module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Yu Ye, Xiao-Liu Wang, "Type-II
   Singularities of Immersed Locally Convex Curves Evolving under Generalized Anisotropic Gage
   Area-Preserving Flows with Slow Curvature Speeds", arXiv:2610.35064,
   https://arxiv.org/abs/2610.35064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35064.Basic
public import Papers.arxiv_2610_35064.Comparison

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Preliminary Variation Formulas, Gradient Estimate, and Concentration Estimate

Evolution formulas for Euclidean length, signed area, and anisotropic length along the
generalized anisotropic Gage area-preserving flow

`∂_t X = (κ_σ^α - λ(t)) N`  (`0 < α ≤ 1`),

together with the maximum-principle gradient estimate, the spatial concentration estimate near
points of maximal curvature speed, and upper/lower ODE barrier comparisons for `v`.

## Main declarations

* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.hasDerivAt_L`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.deriv_L_eq`: Euclidean length variation
  `L'(t) = -∫_0^{2mπ} (v - λ) dθ = -∫_0^{2mπ} v dθ + 2mπ λ(t)` (`\eqref{eq:Lprime-basic}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.hasDerivAt_A`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.area_preserved`: preservation of signed area
  `A'(t) = 0` and `A(t) = A(0)` (`\label{lem:monotone}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.hasDerivAt_Ls`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.deriv_Ls_eq`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.deriv_Ls_nonpos`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.antitoneOn_Ls`: dissipation of anisotropic length
  `L_σ'(t) = -∫_0^{2mπ} (κ_σ - λ^{1/α})(κ_σ^α - λ) (φ / v^{1/α}) dθ ≤ 0`
  (`\label{lem:monotone}`, `\eqref{eq:Ls-dissipation}`).
* `Papers.«arxiv-2610.35064».gradientEnergy`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.gradient_estimate`: spacetime maximum-principle
  bound on `Ψ = v^2 + v_θ^2` (`\label{lem:gradient}`, `\eqref{eq:gradient-est}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.concentration_estimate`: uniform neighborhood lower
  bound near spacetime maxima of `v` (`\label{lem:concentration}`, `\eqref{eq:concentration}`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.v_upper_comparison`,
  `Papers.«arxiv-2610.35064».AnisotropicGageFlow.v_lower_comparison`: ODE barrier upper and lower
  bounds for `v` (`Section 2.1`, `Section 3`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`).
* Section 2 (`\label{sec:prelim}`): `\eqref{eq:Lprime-basic}`, Lemma 2.1 (`\label{lem:monotone}`),
  Lemma 2.2 (`\label{lem:gradient}`), Lemma 2.3 (`\label{lem:concentration}`), and ODE barrier
  comparisons in Section 2.1 and Section 3.

-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### Periodicity, integration by parts, and calculus helpers -/

private lemma periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {P : ℝ} (hf : Differentiable ℝ f) (hper : Periodic f P) :
    Periodic (deriv f) P := by
  intro θ
  have hplus : HasDerivAt (fun x ↦ x + P) 1 θ := by simpa using (hasDerivAt_id θ).add_const P
  have hcomp : deriv (f ∘ fun x ↦ x + P) θ = deriv f (θ + P) := by
    have hd := (hf (θ + P)).hasDerivAt.scomp θ hplus
    simpa using hd.deriv
  have heq : (f ∘ fun x ↦ x + P) = f := funext hper
  rw [← hcomp, heq]

private lemma integral_mul_deriv_eq_zero_of_periodic {u v : ℝ → ℝ} {P : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu_per : Periodic u P) (hv_per : Periodic v P) :
    ∫ θ in (0 : ℝ)..P, u θ * deriv v θ = -∫ θ in (0 : ℝ)..P, deriv u θ * v θ := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hv1 : Differentiable ℝ v := hv.differentiable (by simp)
  have hdu_cont : Continuous (deriv u) := by simpa using (hu.iterate_deriv 1).continuous
  have hdv_cont : Continuous (deriv v) := by simpa using (hv.iterate_deriv 1).continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu1.continuous.continuousOn hv1.continuous.continuousOn
    (fun x _ ↦ (hu1 x).hasDerivAt) (fun x _ ↦ (hv1 x).hasDerivAt)
    (hdu_cont.intervalIntegrable 0 P) (hdv_cont.intervalIntegrable 0 P)
  have hb0 : u P = u 0 := by simpa using hu_per 0
  have hb1 : v P = v 0 := by simpa using hv_per 0
  rw [hibp, hb0, hb1, sub_self, zero_sub]

private lemma integral_mul_deriv2_eq_of_periodic {u v : ℝ → ℝ} {P : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu_per : Periodic u P) (hv_per : Periodic v P) :
    ∫ θ in (0 : ℝ)..P, u θ * deriv (deriv v) θ =
      ∫ θ in (0 : ℝ)..P, deriv (deriv u) θ * v θ := by
  have hdu : ContDiff ℝ ∞ (deriv u) := by simpa using hu.iterate_deriv 1
  have hdv : ContDiff ℝ ∞ (deriv v) := by simpa using hv.iterate_deriv 1
  rw [integral_mul_deriv_eq_zero_of_periodic hu hdv hu_per
      (periodic_deriv_of_periodic (hv.differentiable (by simp)) hv_per),
    integral_mul_deriv_eq_zero_of_periodic hdu hv
      (periodic_deriv_of_periodic (hu.differentiable (by simp)) hu_per) hv_per, neg_neg]

private lemma continuousOn_intervalIntegral {s : Set ℝ} {a b : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (s ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ θ in a..b, F t θ) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun p : s × ℝ ↦ F p.1.1 p.2) :=
    hF.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun p ↦ ⟨p.1.2, mem_univ _⟩
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t : s ↦ F t.1) h1 a b

private lemma hasDerivAt_integral_of_smooth {T a b : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Ioo 0 T ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (uncurry F') (Ioo 0 T ×ˢ Icc a b))
    (hdiff : ∀ t ∈ Ioo 0 T, ∀ θ ∈ Icc a b, HasDerivAt (fun s ↦ F s θ) (F' t θ) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun t ↦ ∫ θ in a..b, F t θ) (∫ θ in a..b, F' t₀ θ) t₀ := by
  set r : ℝ := min t₀ (T - t₀) / 2
  have hr : 0 < r := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  set K : Set ℝ := Icc (t₀ - r) (t₀ + r)
  have hK_sub : K ⊆ Ioo 0 T := fun s hs ↦ by
    have hr1 : r ≤ t₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hr2 : r ≤ (T - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK_nhds : K ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hKR_ne : (K ×ˢ Icc a b).Nonempty :=
    (nonempty_Icc.mpr (by linarith)).prod (nonempty_Icc.mpr hab)
  obtain ⟨⟨s_max, θ_max⟩, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hKR_ne
    ((hF'_cont.mono (prod_mono hK_sub Subset.rfl)).norm)
  set M : ℝ := ‖F' s_max θ_max‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Ι a b)) := by
    filter_upwards [hK_nhds] with t ht
    have hct : ContinuousOn (F t) (Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hK_sub ht, hθ⟩
    rw [uIoc_of_le hab]
    exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t₀) volume a b :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ ↦ ⟨ht₀, hθ⟩).intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι a b)) := by
    have hct : ContinuousOn (F' t₀) (Icc a b) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨ht₀, hθ⟩
    rw [uIoc_of_le hab]
    exact (hct.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι a b → ∀ t ∈ K, ‖F' t θ‖ ≤ M := by
    refine Filter.Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le hab] at hθ
    have hp : (t, θ) ∈ K ×ˢ Icc a b := ⟨ht, Ioc_subset_Icc_self hθ⟩
    exact hmax hp
  have hdiff' : ∀ᵐ θ ∂volume, θ ∈ Ι a b → ∀ t ∈ K, HasDerivAt (fun s ↦ F s θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ hθ t ht ↦ ?_
    rw [uIoc_of_le hab] at hθ
    exact hdiff t (hK_sub ht) θ (Ioc_subset_Icc_self hθ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hK_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff').2

private lemma contDiffOn_partial_theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {s : Set ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (uncurry fun θ t ↦ deriv (fun θ' ↦ f θ' t) θ) (univ ×ˢ s) := by
  have hl := ContDiffOn.fderiv_left isOpen_univ (n := ∞) hf
  have hclm : ContDiffOn ℝ ∞
      (fun x : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ f y x.2) x.1 (1 : ℝ)) (univ ×ˢ s) :=
    hl.clm_apply contDiffOn_const
  refine hclm.congr fun x _ ↦ ?_
  simp [uncurry, fderiv_eq_smul_deriv]

private lemma deriv_eq_zero_of_isMaxOn_univ {f : ℝ → ℝ} {x₀ : ℝ} (hmax : IsMaxOn f univ x₀) :
    deriv f x₀ = 0 := by
  have hloc : IsLocalMax f x₀ := Filter.Eventually.of_forall fun x ↦ hmax (mem_univ x)
  exact hloc.deriv_eq_zero

private lemma second_deriv_nonpos_of_isMaxOn_univ {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hmax : IsMaxOn f univ x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf' : ContDiff ℝ ∞ (deriv f) := by simpa using hf.iterate_deriv 1
  have hf'1 : Differentiable ℝ (deriv f) := hf'.differentiable (by simp)
  have hf'' : Continuous (deriv (deriv f)) := by simpa using (hf'.iterate_deriv 1).continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf''.continuousAt (x := x₀))
    (deriv (deriv f) x₀ / 2) (half_pos hpos)
  have hderiv_pos : ∀ x ∈ Ioo x₀ (x₀ + δ), 0 < deriv f x := by
    intro x hx
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hx.1
      hf'1.continuous.continuousOn fun y _ ↦ (hf'1 y).hasDerivAt
    have habs := hδ (x := c) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc.1, hδ_pos], by linarith [hc.2, hx.2]⟩)
    rw [Real.dist_eq, abs_lt] at habs
    have hpos_c : 0 < deriv (deriv f) c := by linarith [habs.1]
    rw [deriv_eq_zero_of_isMaxOn_univ hmax, sub_zero] at hslope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp (hslope ▸ hpos_c)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith : x₀ < x₀ + δ / 2)
    hf1.continuous.continuousOn fun y _ ↦ (hf1 y).hasDerivAt
  have hdiv : 0 < (f (x₀ + δ / 2) - f x₀) / (x₀ + δ / 2 - x₀) :=
    hslope ▸ hderiv_pos c ⟨hc.1, by linarith [hc.2]⟩
  have hlt : f x₀ < f (x₀ + δ / 2) := by
    linarith [(div_pos_iff_of_pos_right (by linarith : 0 < x₀ + δ / 2 - x₀)).mp hdiv]
  have hle : f (x₀ + δ / 2) ≤ f x₀ := hmax (mem_univ _)
  linarith

private lemma second_deriv_nonneg_of_isMinOn_univ {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hmin : IsMinOn f univ x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  have h1 := second_deriv_nonpos_of_isMaxOn_univ hf.neg fun x _ ↦ neg_le_neg (hmin (mem_univ x))
  have hf' : ContDiff ℝ ∞ (deriv f) := by simpa using hf.iterate_deriv 1
  have heq : deriv (deriv fun x ↦ -f x) x₀ = -deriv (deriv f) x₀ := by
    have h' : (deriv fun x ↦ -f x) = fun x ↦ -deriv f x := funext fun x ↦ deriv.neg
    rw [h']; exact ((hf'.differentiable (by simp) x₀).hasDerivAt.neg).deriv
  linarith

private lemma deriv_nonneg_of_isMaxOn_Ioc {f : ℝ → ℝ} {a b s₀ f' : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ ≤ b) (hmax : IsMaxOn f (Icc a b) s₀)
    (hderiv : HasDerivAt f f' s₀) :
    0 ≤ f' := by
  by_contra hneg; push Not at hneg
  have hlim := hasDerivAt_iff_tendsto_slope.mp hderiv
  rw [Metric.tendsto_nhds] at hlim
  have hev := hlim (-f' / 2) (half_pos (neg_pos.mpr hneg))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set r : ℝ := min ((s₀ - a) / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos (sub_pos.mpr has₀)) (half_pos hδ_pos)
  set s : ℝ := s₀ - r
  have hslope := hδ (y := s) (by
    rw [Real.dist_eq, abs_lt]
    have hr_le : r ≤ δ / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩) (by
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith)
  rw [Real.dist_eq, abs_lt, slope_def_field] at hslope
  have hs_mem : s ∈ Icc a b := by
    have hr_le : r ≤ (s₀ - a) / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hquot_nn : 0 ≤ (f s - f s₀) / (s - s₀) :=
    div_nonneg_of_nonpos (sub_nonpos.mpr (hmax hs_mem)) (by linarith)
  linarith [hslope.2]

private lemma deriv_nonpos_of_isMinOn_Ioc {f : ℝ → ℝ} {a b s₀ f' : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ ≤ b) (hmin : IsMinOn f (Icc a b) s₀)
    (hderiv : HasDerivAt f f' s₀) :
    f' ≤ 0 := by
  have h1 := deriv_nonneg_of_isMaxOn_Ioc has₀ hs₀b (fun s hs ↦ neg_le_neg (hmin hs)) hderiv.neg
  linarith

/-! ### Length, area, and anisotropic length evolution (`Section 2.1` & `Lemma 2.1`) -/

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

private lemma κσ_rpow_alpha {θ t : ℝ} (ht : t ∈ Ico 0 T) : (flow.κσ θ t) ^ α = flow.v θ t := by
  rw [κσ_def, ← Real.rpow_mul (flow.v_pos θ t ht).le, one_div_mul_cancel flow.hα_pos.ne',
    Real.rpow_one]

private lemma v_time_smooth_at (θ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (flow.v θ) s := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hv_open : ContDiffOn ℝ ∞ (uncurry flow.v) (univ ×ˢ Ioo 0 T) :=
    flow.v_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hv_at : ContDiffAt ℝ ∞ (uncurry flow.v) (θ, s) :=
    hv_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ, hs⟩)
  exact hv_at.comp s (contDiffAt_const.prodMk contDiffAt_id)

private lemma X_time_smooth_at (θ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (flow.X θ) s := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hX_open : ContDiffOn ℝ ∞ (uncurry flow.X) (univ ×ˢ Ioo 0 T) :=
    flow.X_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hX_at : ContDiffAt ℝ ∞ (uncurry flow.X) (θ, s) :=
    hX_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ, hs⟩)
  exact hX_at.comp s (contDiffAt_const.prodMk contDiffAt_id)

private lemma v_theta_smooth_on :
    ContDiffOn ℝ ∞ (uncurry fun θ t ↦ deriv (fun θ' ↦ flow.v θ' t) θ) (univ ×ˢ Ico 0 T) :=
  contDiffOn_partial_theta flow.v_smooth

private lemma v_theta2_smooth_on :
    ContDiffOn ℝ ∞ (uncurry fun θ t ↦ deriv (deriv (fun θ' ↦ flow.v θ' t)) θ)
      (univ ×ˢ Ico 0 T) :=
  contDiffOn_partial_theta flow.v_theta_smooth_on

private lemma v_theta3_smooth_on :
    ContDiffOn ℝ ∞ (uncurry fun θ t ↦ deriv (deriv (deriv (fun θ' ↦ flow.v θ' t))) θ)
      (univ ×ˢ Ico 0 T) :=
  contDiffOn_partial_theta flow.v_theta2_smooth_on

private lemma v_swap_continuousOn :
    ContinuousOn (uncurry fun s θ ↦ flow.v θ s) (Ico 0 T ×ˢ univ) :=
  flow.v_smooth.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
    fun p hp ↦ ⟨mem_univ p.2, hp.1⟩

private lemma density_swap_continuousOn :
    ContinuousOn (uncurry fun s θ ↦ a.φ θ / (flow.v θ s) ^ (1 / α)) (Ico 0 T ×ˢ univ) := by
  have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2) (Ico 0 T ×ˢ univ) :=
    (a.φ_smooth.continuous.comp continuous_snd).continuousOn
  refine hφ_c.div (flow.v_swap_continuousOn.rpow_const fun p hp ↦
    Or.inl (flow.v_pos p.2 p.1 hp.1).ne') ?_
  intro p hp
  exact (Real.rpow_pos_of_pos (flow.v_pos p.2 p.1 hp.1) _).ne'

private lemma L_continuousOn : ContinuousOn flow.L (Ico 0 T) :=
  continuousOn_intervalIntegral flow.density_swap_continuousOn

private lemma lam_continuousOn : ContinuousOn flow.lam (Ico 0 T) := by
  have hnum : ContinuousOn (fun t ↦ nonlocalNumerator m a α (fun θ ↦ flow.v θ t)) (Ico 0 T) := by
    refine continuousOn_intervalIntegral ?_
    have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.φ p.2) (Ico 0 T ×ˢ univ) :=
      (a.φ_smooth.continuous.comp continuous_snd).continuousOn
    exact hφ_c.mul (flow.v_swap_continuousOn.rpow_const fun p hp ↦
      Or.inl (flow.v_pos p.2 p.1 hp.1).ne')
  exact hnum.div flow.L_continuousOn fun t ht ↦ (flow.L_pos ht).ne'

private lemma laplace_sub_lam_continuousOn :
    ContinuousOn (uncurry fun s θ ↦
      deriv (deriv (fun θ' ↦ flow.v θ' s)) θ + flow.v θ s - flow.lam s)
      (Ioo 0 T ×ˢ Icc 0 (period m)) := by
  have hsub : Ioo 0 T ×ˢ Icc 0 (period m) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Ico_self (subset_univ _)
  have hv2_c : ContinuousOn (uncurry fun s θ ↦ deriv (deriv (fun θ' ↦ flow.v θ' s)) θ)
      (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    flow.v_theta2_smooth_on.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp ↦ ⟨mem_univ p.2, Ioo_subset_Ico_self hp.1⟩
  have hlam_c : ContinuousOn (fun p : ℝ × ℝ ↦ flow.lam p.1) (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    (flow.lam_continuousOn.mono Ioo_subset_Ico_self).comp continuous_fst.continuousOn
      fun _ hp ↦ hp.1
  exact (hv2_c.add (flow.v_swap_continuousOn.mono hsub)).sub hlam_c

private lemma hasDerivAt_arcDensity {θ t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ a.φ θ / (flow.v θ s) ^ (1 / α))
      (-(deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t)) t := by
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hv0 : 0 < flow.v θ t := flow.v_pos θ t ht_ico
  have hv_diff : HasDerivAt (flow.v θ) (deriv (flow.v θ) t) t :=
    ((flow.v_time_smooth_at θ ht).differentiableAt (by simp)).hasDerivAt
  have hrpow : HasDerivAt (fun s ↦ (flow.v θ s) ^ (1 / α))
      ((1 / α) * (flow.v θ t) ^ (1 / α - 1) * deriv (flow.v θ) t) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).comp t hv_diff
  have hpow_ne : (flow.v θ t) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
  have hinv := (hrpow.inv hpow_ne).const_mul (a.φ θ)
  have heq : (fun s ↦ a.φ θ / (flow.v θ s) ^ (1 / α)) =
      fun s ↦ a.φ θ * ((flow.v θ s) ^ (1 / α))⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq]; convert hinv using 1
  rw [flow.v_evol θ t ht]
  have hpow_cancel : (flow.v θ t) ^ (1 / α - 1) * (flow.v θ t) ^ (1 + 1 / α) =
      ((flow.v θ t) ^ (1 / α)) ^ 2 := by
    calc (flow.v θ t) ^ (1 / α - 1) * (flow.v θ t) ^ (1 + 1 / α)
        = (flow.v θ t) ^ ((1 / α - 1) + (1 + 1 / α)) := (Real.rpow_add hv0 _ _).symm
      _ = (flow.v θ t) ^ ((1 / α) * (2 : ℝ)) := by congr 1; ring
      _ = ((flow.v θ t) ^ (1 / α)) ^ (2 : ℝ) := Real.rpow_mul hv0.le _ _
      _ = ((flow.v θ t) ^ (1 / α)) ^ 2 := by norm_num
  set d : ℝ := (flow.v θ t) ^ (1 / α)
  set d1 : ℝ := (flow.v θ t) ^ (1 / α - 1)
  have hpow_cancel' : d1 * (flow.v θ t) ^ (1 + 1 / α) = d ^ 2 := hpow_cancel
  rw [show flow.lam t = nonlocalTerm m a α (fun θ' ↦ flow.v θ' t) from rfl]
  set B : ℝ := deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t -
    nonlocalTerm m a α (fun θ' ↦ flow.v θ' t)
  have hfactor : a.φ θ * (-(1 / α * d1 * (α / a.φ θ * (flow.v θ t) ^ (1 + 1 / α) * B)) / d ^ 2) =
      -(d1 * (flow.v θ t) ^ (1 + 1 / α) / d ^ 2) * B := by
    have ha : (1 / α) * (α / a.φ θ) * a.φ θ = 1 := by
      have hφ_ne : a.φ θ ≠ 0 := (a.φ_pos θ).ne'
      rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ flow.hα_pos.ne', one_mul, inv_mul_cancel₀ hφ_ne]
    calc a.φ θ * (-(1 / α * d1 * (α / a.φ θ * (flow.v θ t) ^ (1 + 1 / α) * B)) / d ^ 2)
        = -(((1 / α) * (α / a.φ θ) * a.φ θ) *
            (d1 * (flow.v θ t) ^ (1 + 1 / α) / d ^ 2) * B) := by ring
      _ = -(d1 * (flow.v θ t) ^ (1 + 1 / α) / d ^ 2) * B := by rw [ha]; ring
  rw [hfactor, hpow_cancel', div_self (pow_ne_zero 2 hpow_ne)]
  ring

private lemma integral_v_sub_lam_mul_density_eq_zero {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ θ in (0 : ℝ)..period m,
      (flow.v θ t - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α)) = 0 := by
  have hv_cont : Continuous (fun θ ↦ flow.v θ t) := (flow.v_slice_smooth ht).continuous
  have hden_cont : Continuous (fun θ ↦ a.φ θ / (flow.v θ t) ^ (1 / α)) :=
    a.φ_smooth.continuous.div (hv_cont.rpow_const fun θ ↦ Or.inl (flow.v_pos θ t ht).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (flow.v_pos θ t ht) _).ne'
  have hsub : (fun θ ↦ (flow.v θ t - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α))) =
      fun θ ↦ a.φ θ * (flow.v θ t) ^ (1 - 1 / α) -
        flow.lam t * (a.φ θ / (flow.v θ t) ^ (1 / α)) := by
    funext θ; have hv0 := flow.v_pos θ t ht
    rw [sub_eq_add_neg, sub_eq_add_neg (1 : ℝ), Real.rpow_add hv0, Real.rpow_one,
      Real.rpow_neg hv0.le, div_eq_mul_inv]; ring
  have hrpow_cont : Continuous (fun θ ↦ (flow.v θ t) ^ (1 - 1 / α)) :=
    hv_cont.rpow_const fun θ ↦ Or.inl (flow.v_pos θ t ht).ne'
  have h1 : IntervalIntegrable (fun θ ↦ a.φ θ * (flow.v θ t) ^ (1 - 1 / α)) volume 0 (period m) :=
    (a.φ_smooth.continuous.mul hrpow_cont).intervalIntegrable 0 (period m)
  have h2 : IntervalIntegrable (fun θ ↦ flow.lam t * (a.φ θ / (flow.v θ t) ^ (1 / α)))
      volume 0 (period m) :=
    (continuous_const.mul hden_cont).intervalIntegrable 0 (period m)
  rw [hsub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hL_ne : angleLength m a α (fun θ ↦ flow.v θ t) ≠ 0 := (flow.L_pos ht).ne'
  change nonlocalNumerator m a α (fun θ ↦ flow.v θ t) -
    (nonlocalNumerator m a α (fun θ ↦ flow.v θ t) / angleLength m a α (fun θ ↦ flow.v θ t)) *
      angleLength m a α (fun θ ↦ flow.v θ t) = 0
  rw [div_mul_cancel₀ _ hL_ne, sub_self]

/-- First variation of Euclidean length: `L'(t) = -∫_0^{2mπ} (v(θ, t) - λ(t)) dθ` for `t ∈ (0, T)`.
-/
theorem hasDerivAt_L {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt flow.L (-∫ θ in (0 : ℝ)..period m, (flow.v θ t - flow.lam t)) t := by
  have hint := hasDerivAt_integral_of_smooth (period_nonneg m)
    (flow.density_swap_continuousOn.mono (prod_mono Ioo_subset_Ico_self (subset_univ _)))
    (flow.laplace_sub_lam_continuousOn.neg.congr fun _ _ ↦ rfl)
    (fun s hs θ _ ↦ flow.hasDerivAt_arcDensity hs) ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s := flow.v_slice_smooth ht_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ flow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ flow.v θ' t))) := by
    simpa using hv1_s.iterate_deriv 1
  have hftc : (∫ θ in (0 : ℝ)..period m, deriv (deriv (fun θ' ↦ flow.v θ' t)) θ) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun θ _ ↦ hv1_s.differentiable (by simp) θ) (hv2_s.continuous.intervalIntegrable _ _)]
    have h0 : deriv (fun θ' ↦ flow.v θ' t) (period m) = deriv (fun θ' ↦ flow.v θ' t) 0 := by
      simpa using periodic_deriv_of_periodic
        (hv_s.differentiable (by simp)) (flow.v_periodic t ht_ico) 0
    rw [h0, sub_self]
  have hint_eval : (∫ θ in (0 : ℝ)..period m,
      (deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t)) =
      ∫ θ in (0 : ℝ)..period m, (flow.v θ t - flow.lam t) := by
    have hsub : (fun θ ↦ deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t) =
        fun θ ↦ deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + (flow.v θ t - flow.lam t) := by
      funext θ; ring
    rw [hsub, intervalIntegral.integral_add
      (f := deriv (deriv (fun θ' ↦ flow.v θ' t))) (g := fun θ ↦ flow.v θ t - flow.lam t)
      (hv2_s.continuous.intervalIntegrable _ _)
      ((hv_s.continuous.sub continuous_const).intervalIntegrable _ _), hftc, zero_add]
  rw [intervalIntegral.integral_neg, hint_eval] at hint
  exact hint

/-- Expanded first variation of Euclidean length: `L'(t) = -∫_0^{2mπ} v(θ, t) dθ + 2mπ λ(t)` for `t
∈ (0, T)`. -/
theorem deriv_L_eq {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv flow.L t = -(∫ θ in (0 : ℝ)..period m, flow.v θ t) + period m * flow.lam t := by
  rw [(flow.hasDerivAt_L ht).deriv,
    intervalIntegral.integral_sub
      ((flow.v_slice_smooth (Ioo_subset_Ico_self ht)).continuous.intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, neg_sub]
  ring

/-! ### Area preservation and anisotropic length dissipation (`Lemma 2.1`) -/

private lemma A_eq_integral_density {t : ℝ} (ht : t ∈ Ico 0 T) :
    flow.A t = -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m,
      inner ℝ (flow.X θ t) (innerNormal θ) * (a.φ θ / (flow.v θ t) ^ (1 / α)) := by
  rw [A_def, signedArea_def]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpos : 0 ≤ a.φ θ / (flow.v θ t) ^ (1 / α) :=
    div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (flow.v_pos θ t ht).le _)
  rw [flow.X_tangent θ t ht, norm_smul, Real.norm_of_nonneg hpos, norm_unitTangent, mul_one]

/-- Preservation of signed area: `A'(t) = 0` on `(0, T)`. -/
theorem hasDerivAt_A {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt flow.A 0 t := by
  let ρ : ℝ → ℝ → ℝ := fun s θ ↦ a.φ θ / (flow.v θ s) ^ (1 / α)
  let F : ℝ → ℝ → ℝ := fun s θ ↦ inner ℝ (flow.X θ s) (innerNormal θ) * ρ s θ
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    (flow.v θ s - flow.lam s) * ρ s θ -
      inner ℝ (flow.X θ s) (innerNormal θ) *
        (deriv (deriv (fun θ' ↦ flow.v θ' s)) θ + flow.v θ s - flow.lam s)
  have hsub : Ioo 0 T ×ˢ Icc 0 (period m) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Ico_self (subset_univ _)
  have hX_c : ContinuousOn (uncurry fun s θ ↦ flow.X θ s) (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    flow.X_smooth.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp ↦ ⟨mem_univ p.2, Ioo_subset_Ico_self hp.1⟩
  have hXN_c : ContinuousOn (fun p : ℝ × ℝ ↦ inner ℝ (flow.X p.2 p.1) (innerNormal p.2))
      (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    hX_c.inner (contDiff_innerNormal.continuous.comp continuous_snd).continuousOn
  have hlam_c : ContinuousOn (fun p : ℝ × ℝ ↦ flow.lam p.1) (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    (flow.lam_continuousOn.mono Ioo_subset_Ico_self).comp
      continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hdiff : ∀ s ∈ Ioo 0 T, ∀ θ ∈ Icc 0 (period m), HasDerivAt (fun r ↦ F r θ) (F' s θ) s := by
    intro s hs θ _
    have hX_d : HasDerivAt (fun r ↦ inner ℝ (flow.X θ r) (innerNormal θ))
        (flow.v θ s - flow.lam s) s := by
      have hd := (((flow.X_time_smooth_at θ hs).differentiableAt (by simp)).hasDerivAt).inner
        (𝕜 := ℝ) (hasDerivAt_const s (innerNormal θ))
      rw [flow.normal_speed_eq hs, flow.κσ_rpow_alpha (Ioo_subset_Ico_self hs)] at hd
      simpa only [inner_zero_right, zero_add] using hd
    have hmul := hX_d.mul (flow.hasDerivAt_arcDensity (θ := θ) hs)
    convert hmul using 1
    dsimp only [F', ρ]; ring
  have hint := hasDerivAt_integral_of_smooth (period_nonneg m)
    ((hXN_c.mul (flow.density_swap_continuousOn.mono hsub)).congr fun _ _ ↦ rfl)
    ((((flow.v_swap_continuousOn.mono hsub).sub hlam_c).mul
      (flow.density_swap_continuousOn.mono hsub) |>.sub
      (hXN_c.mul flow.laplace_sub_lam_continuousOn)).congr fun _ _ ↦ rfl) hdiff ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  let u : ℝ → ℝ := fun θ ↦ inner ℝ (flow.X θ t) (innerNormal θ)
  let w : ℝ → ℝ := fun θ ↦ inner ℝ (flow.X θ t) (unitTangent θ)
  have hu_smooth : ContDiff ℝ ∞ u :=
    (flow.X_slice_smooth ht_ico).inner (𝕜 := ℝ) contDiff_innerNormal
  have hw_smooth : ContDiff ℝ ∞ w :=
    (flow.X_slice_smooth ht_ico).inner (𝕜 := ℝ) contDiff_unitTangent
  have hu_per : Periodic u (period m) := fun θ ↦ by
    change inner ℝ (flow.X (θ + period m) t) (innerNormal (θ + period m)) =
      inner ℝ (flow.X θ t) (innerNormal θ)
    have hXp : flow.X (θ + period m) t = flow.X θ t := flow.X_periodic t ht_ico θ
    rw [hXp, innerNormal_periodic m θ]
  have hw_per : Periodic w (period m) := fun θ ↦ by
    change inner ℝ (flow.X (θ + period m) t) (unitTangent (θ + period m)) =
      inner ℝ (flow.X θ t) (unitTangent θ)
    have hXp : flow.X (θ + period m) t = flow.X θ t := flow.X_periodic t ht_ico θ
    rw [hXp, unitTangent_periodic m θ]
  have hdu : ∀ θ, deriv u θ = -w θ := fun θ ↦ by
    have hd := (((flow.X_slice_smooth ht_ico).differentiable (by simp) θ).hasDerivAt).inner
      (𝕜 := ℝ) (hasDerivAt_innerNormal θ)
    rw [flow.X_tangent θ t ht_ico, inner_smul_left, RCLike.conj_to_real,
      inner_unitTangent_innerNormal, mul_zero, add_zero, inner_neg_right] at hd
    exact hd.deriv
  have hdw : ∀ θ, deriv w θ = ρ t θ + u θ := fun θ ↦ by
    have hd := (((flow.X_slice_smooth ht_ico).differentiable (by simp) θ).hasDerivAt).inner
      (𝕜 := ℝ) (hasDerivAt_unitTangent θ)
    rw [flow.X_tangent θ t ht_ico, inner_smul_left, RCLike.conj_to_real,
      inner_unitTangent_self, mul_one, add_comm] at hd
    exact hd.deriv
  have hd2u : ∀ θ, deriv (deriv u) θ = -(ρ t θ + u θ) := fun θ ↦ by
    have heq : deriv u = fun x ↦ -w x := funext hdu
    have hneg_d : HasDerivAt (fun x ↦ -w x) (-deriv w θ) θ :=
      (hw_smooth.differentiable (by simp) θ).hasDerivAt.neg
    rw [heq, hneg_d.deriv, hdw θ]
  have hv_s : ContDiff ℝ ∞ (fun θ ↦ flow.v θ t) := flow.v_slice_smooth ht_ico
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ flow.v θ' t))) := by
    simpa using (hv_s.iterate_deriv 1).iterate_deriv 1
  have hρ_c1 : Continuous (ρ t) :=
    a.φ_smooth.continuous.div
      (hv_s.continuous.rpow_const fun θ ↦ Or.inl (flow.v_pos θ t ht_ico).ne')
      fun θ ↦ (Real.rpow_pos_of_pos (flow.v_pos θ t ht_ico) _).ne'
  have hint_u : ∫ θ in (0 : ℝ)..period m, u θ = -flow.L t := by
    have hftc : (∫ θ in (0 : ℝ)..period m, deriv w θ) = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun θ _ ↦ hw_smooth.differentiable (by simp) θ)
        ((hw_smooth.iterate_deriv 1).continuous.intervalIntegrable _ _)]
      have h0 : w (period m) = w 0 := by simpa using hw_per 0
      rw [h0, sub_self]
    have heq : (fun θ ↦ deriv w θ) = fun θ ↦ ρ t θ + u θ := funext hdw
    rw [heq, intervalIntegral.integral_add (hρ_c1.intervalIntegrable _ _)
      (hu_smooth.continuous.intervalIntegrable _ _)] at hftc
    change flow.L t + ∫ θ in (0 : ℝ)..period m, u θ = 0 at hftc
    linarith
  have hsecond : ∫ θ in (0 : ℝ)..period m,
      u θ * (deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t) = 0 := by
    have hsplit :
        (fun θ ↦ u θ * (deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t)) =
        fun θ ↦ (u θ * deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + u θ * flow.v θ t) -
          flow.lam t * u θ := by funext θ; ring
    have ha : IntervalIntegrable (fun θ ↦ u θ * deriv (deriv (fun θ' ↦ flow.v θ' t)) θ)
        volume 0 (period m) :=
      (hu_smooth.continuous.mul hv2_s.continuous).intervalIntegrable 0 (period m)
    have hb : IntervalIntegrable (fun θ ↦ u θ * flow.v θ t) volume 0 (period m) :=
      (hu_smooth.continuous.mul hv_s.continuous).intervalIntegrable 0 (period m)
    have hc : IntervalIntegrable (fun θ ↦ flow.lam t * u θ) volume 0 (period m) :=
      (continuous_const.mul hu_smooth.continuous).intervalIntegrable 0 (period m)
    rw [hsplit, intervalIntegral.integral_sub (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      integral_mul_deriv2_eq_of_periodic hu_smooth hv_s hu_per (flow.v_periodic t ht_ico),
      intervalIntegral.integral_const_mul, hint_u]
    have hd2_int : IntervalIntegrable (fun θ ↦ deriv (deriv u) θ * flow.v θ t)
        volume 0 (period m) :=
      (((hu_smooth.iterate_deriv 1).iterate_deriv 1).continuous.mul
        hv_s.continuous).intervalIntegrable 0 (period m)
    rw [← intervalIntegral.integral_add hd2_int hb]
    have hpt : (fun θ ↦ deriv (deriv u) θ * flow.v θ t + u θ * flow.v θ t) =
        fun θ ↦ -(ρ t θ * flow.v θ t) := by funext θ; rw [hd2u θ]; ring
    rw [hpt, intervalIntegral.integral_neg]
    have hzero := flow.integral_v_sub_lam_mul_density_eq_zero ht_ico
    have heq : (fun θ ↦ (flow.v θ t - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α))) =
        fun θ ↦ ρ t θ * flow.v θ t - flow.lam t * ρ t θ := by funext θ; dsimp only [ρ]; ring
    have hint_rv : IntervalIntegrable (fun θ ↦ ρ t θ * flow.v θ t) volume 0 (period m) :=
      (hρ_c1.mul hv_s.continuous).intervalIntegrable 0 (period m)
    have hint_lr : IntervalIntegrable (fun θ ↦ flow.lam t * ρ t θ) volume 0 (period m) :=
      (continuous_const.mul hρ_c1).intervalIntegrable 0 (period m)
    rw [heq, intervalIntegral.integral_sub hint_rv hint_lr,
      intervalIntegral.integral_const_mul] at hzero
    change (∫ θ in (0 : ℝ)..period m, ρ t θ * flow.v θ t) - flow.lam t * flow.L t = 0 at hzero
    linarith
  have h1_int : IntervalIntegrable
      (fun θ ↦ (flow.v θ t - flow.lam t) * ρ t θ) volume 0 (period m) :=
    ((hv_s.continuous.sub continuous_const).mul hρ_c1).intervalIntegrable 0 (period m)
  have h2_int : IntervalIntegrable
      (fun θ ↦ u θ * (deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t - flow.lam t))
      volume 0 (period m) :=
    (hu_smooth.continuous.mul ((hv2_s.continuous.add hv_s.continuous).sub
      continuous_const)).intervalIntegrable 0 (period m)
  have hF'_zero : ∫ θ in (0 : ℝ)..period m, F' t θ = 0 := by
    dsimp only [F']
    rw [intervalIntegral.integral_sub h1_int h2_int,
      flow.integral_v_sub_lam_mul_density_eq_zero ht_ico, hsecond, sub_zero]
  rw [hF'_zero] at hint
  have hscaled : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, F s θ) 0 t := by
    simpa using hint.const_mul (-(1 / 2 : ℝ))
  have hA_eq : flow.A =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..period m, F s θ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact flow.A_eq_integral_density (Ioo_subset_Ico_self hs)
  exact hscaled.congr_of_eventuallyEq hA_eq

/-- Signed area is constant along the flow: `A(t) = A(0)` for all `t ∈ [0, T)`. -/
theorem area_preserved {t : ℝ} (ht : t ∈ Ico 0 T) :
    flow.A t = flow.A 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hA_cont : ContinuousOn flow.A (Icc 0 t) := by
      have hI : ContinuousOn (fun s ↦ ∫ θ in (0 : ℝ)..period m,
          inner ℝ (flow.X θ s) (innerNormal θ) * (a.φ θ / (flow.v θ s) ^ (1 / α))) (Ico 0 T) := by
        refine continuousOn_intervalIntegral ?_
        have hX_c : ContinuousOn (uncurry fun s θ ↦ flow.X θ s) (Ico 0 T ×ˢ univ) :=
          flow.X_smooth.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
            fun p hp ↦ ⟨mem_univ p.2, hp.1⟩
        exact (hX_c.inner (contDiff_innerNormal.continuous.comp continuous_snd).continuousOn).mul
          flow.density_swap_continuousOn
      exact (continuousOn_const.mul (hI.mono (Icc_subset_Ico_right ht.2))).congr
        fun s hs ↦ flow.A_eq_integral_density (Icc_subset_Ico_right ht.2 hs)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope flow.A (fun _ ↦ (0 : ℝ)) ht_pos
      hA_cont fun s hs ↦ flow.hasDerivAt_A ⟨hs.1, lt_trans hs.2 ht.2⟩
    have hsub : (flow.A t - flow.A 0) / (t - 0) = 0 := hslope.symm
    rw [sub_zero, div_eq_zero_iff] at hsub
    rcases hsub with h0 | ht0
    · exact sub_eq_zero.mp h0
    · linarith

/-- First variation of anisotropic length: `L_σ'(t) = -∫_0^{2mπ} (κ_σ - λ^{1/α})(κ_σ^α - λ) (φ /
v^{1/α}) dθ` for `t ∈ (0, T)`. -/
theorem hasDerivAt_Ls {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt flow.Ls
      (-∫ θ in (0 : ℝ)..period m,
        (flow.κσ θ t - (flow.lam t) ^ (1 / α)) * ((flow.κσ θ t) ^ α - flow.lam t) *
          (a.φ θ / (flow.v θ t) ^ (1 / α))) t := by
  let F : ℝ → ℝ → ℝ := fun s θ ↦ a.σ θ * a.φ θ / (flow.v θ s) ^ (1 / α)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    a.σ θ * (-(deriv (deriv (fun θ' ↦ flow.v θ' s)) θ + flow.v θ s - flow.lam s))
  have hσ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.σ p.2) (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    (a.smooth.continuous.comp continuous_snd).continuousOn
  have hF_cont : ContinuousOn (uncurry F) (Ioo 0 T ×ˢ Icc 0 (period m)) :=
    (hσ_c.mul (flow.density_swap_continuousOn.mono
      (prod_mono Ioo_subset_Ico_self (subset_univ _)))).congr fun p _ ↦ by dsimp [F, uncurry]; ring
  have hint := hasDerivAt_integral_of_smooth (period_nonneg m) hF_cont
    ((hσ_c.mul flow.laplace_sub_lam_continuousOn.neg).congr fun _ _ ↦ rfl)
    (fun s hs θ _ ↦ by
      have heq : (fun r ↦ F r θ) = fun r ↦ a.σ θ * (a.φ θ / (flow.v θ r) ^ (1 / α)) := by
        funext r; dsimp [F]; ring
      rw [heq]; exact (flow.hasDerivAt_arcDensity (θ := θ) hs).const_mul (a.σ θ)) ht
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (fun θ ↦ flow.v θ t) := flow.v_slice_smooth ht_ico
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ flow.v θ' t))) := by
    simpa using (hv_s.iterate_deriv 1).iterate_deriv 1
  have h1 : IntervalIntegrable (fun θ ↦ a.σ θ * deriv (deriv (fun θ' ↦ flow.v θ' t)) θ)
      volume 0 (period m) :=
    (a.smooth.continuous.mul hv2_s.continuous).intervalIntegrable 0 (period m)
  have h2 : IntervalIntegrable (fun θ ↦ a.σ θ * flow.v θ t) volume 0 (period m) :=
    (a.smooth.continuous.mul hv_s.continuous).intervalIntegrable 0 (period m)
  have h3 : IntervalIntegrable (fun θ ↦ a.σ θ * flow.lam t) volume 0 (period m) :=
    (a.smooth.continuous.mul continuous_const).intervalIntegrable 0 (period m)
  have hd2σ_v : IntervalIntegrable (fun θ ↦ deriv (deriv a.σ) θ * flow.v θ t) volume 0 (period m) :=
    (((a.smooth.iterate_deriv 1).iterate_deriv 1).continuous.mul
      hv_s.continuous).intervalIntegrable 0 (period m)
  have hF'_eq : (∫ θ in (0 : ℝ)..period m, F' t θ) =
      -∫ θ in (0 : ℝ)..period m,
        (flow.κσ θ t - (flow.lam t) ^ (1 / α)) * ((flow.κσ θ t) ^ α - flow.lam t) *
          (a.φ θ / (flow.v θ t) ^ (1 / α)) := by
    have hsplit : F' t = fun θ ↦
        -((a.σ θ * deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + a.σ θ * flow.v θ t) -
          a.σ θ * flow.lam t) := by funext θ; dsimp [F']; ring
    rw [hsplit, intervalIntegral.integral_neg, intervalIntegral.integral_sub (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      integral_mul_deriv2_eq_of_periodic a.smooth hv_s a.periodic (flow.v_periodic t ht_ico),
      ← intervalIntegral.integral_add hd2σ_v h2,
      intervalIntegral.integral_mul_const, a.integral_σ_eq_totalAnisotropicCurvature]
    have hφv : (fun θ ↦ deriv (deriv a.σ) θ * flow.v θ t + a.σ θ * flow.v θ t) =
        fun θ ↦ a.φ θ * flow.v θ t := by funext θ; rw [a.φ_def]; ring
    have hKlam : a.totalAnisotropicCurvature * flow.lam t =
        ∫ θ in (0 : ℝ)..period m, a.φ θ * flow.lam t := by
      rw [a.totalAnisotropicCurvature_def, ← intervalIntegral.integral_mul_const]
    have hint_φv : IntervalIntegrable (fun θ ↦ a.φ θ * flow.v θ t) volume 0 (period m) :=
      (a.φ_smooth.continuous.mul hv_s.continuous).intervalIntegrable 0 (period m)
    have hint_φl : IntervalIntegrable (fun θ ↦ a.φ θ * flow.lam t) volume 0 (period m) :=
      (a.φ_smooth.continuous.mul continuous_const).intervalIntegrable 0 (period m)
    rw [hφv, hKlam, ← intervalIntegral.integral_sub hint_φv hint_φl]
    congr 1
    have hsub1 : (∫ θ in (0 : ℝ)..period m, (a.φ θ * flow.v θ t - a.φ θ * flow.lam t)) =
        ∫ θ in (0 : ℝ)..period m,
          flow.κσ θ t * ((flow.κσ θ t) ^ α - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hpow_ne : (flow.v θ t) ^ (1 / α) ≠ 0 :=
        (Real.rpow_pos_of_pos (flow.v_pos θ t ht_ico) _).ne'
      rw [flow.κσ_rpow_alpha ht_ico]
      change (a.φ θ * flow.v θ t - a.φ θ * flow.lam t) =
        (flow.v θ t) ^ (1 / α) * (flow.v θ t - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α))
      field_simp [hpow_ne]
    have hzero2 : (∫ θ in (0 : ℝ)..period m,
        (flow.lam t) ^ (1 / α) * ((flow.κσ θ t) ^ α - flow.lam t) *
          (a.φ θ / (flow.v θ t) ^ (1 / α))) = 0 := by
      have heq2 : (fun θ ↦ (flow.lam t) ^ (1 / α) * ((flow.κσ θ t) ^ α - flow.lam t) *
          (a.φ θ / (flow.v θ t) ^ (1 / α))) =
          fun θ ↦ (flow.lam t) ^ (1 / α) *
            ((flow.v θ t - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α))) := by
        funext θ; rw [flow.κσ_rpow_alpha ht_ico]; ring
      rw [heq2, intervalIntegral.integral_const_mul,
        flow.integral_v_sub_lam_mul_density_eq_zero ht_ico, mul_zero]
    have hden_c : Continuous (fun θ ↦ a.φ θ / (flow.v θ t) ^ (1 / α)) :=
      a.φ_smooth.continuous.div
        (hv_s.continuous.rpow_const fun θ ↦ Or.inl (flow.v_pos θ t ht_ico).ne')
        fun θ ↦ (Real.rpow_pos_of_pos (flow.v_pos θ t ht_ico) _).ne'
    have hκ_c : Continuous (fun θ ↦ flow.κσ θ t) :=
      hv_s.continuous.rpow_const fun θ ↦ Or.inl (flow.v_pos θ t ht_ico).ne'
    have hκa_c : Continuous (fun θ ↦ (flow.κσ θ t) ^ α - flow.lam t) :=
      (hκ_c.rpow_const fun θ ↦ Or.inl (flow.κσ_pos ht_ico).ne').sub continuous_const
    calc (∫ θ in (0 : ℝ)..period m, (a.φ θ * flow.v θ t - a.φ θ * flow.lam t))
        = (∫ θ in (0 : ℝ)..period m,
            flow.κσ θ t * ((flow.κσ θ t) ^ α - flow.lam t) * (a.φ θ / (flow.v θ t) ^ (1 / α))) -
          (∫ θ in (0 : ℝ)..period m,
            (flow.lam t) ^ (1 / α) * ((flow.κσ θ t) ^ α - flow.lam t) *
              (a.φ θ / (flow.v θ t) ^ (1 / α))) := by rw [hsub1, hzero2, sub_zero]
      _ = ∫ θ in (0 : ℝ)..period m,
            (flow.κσ θ t - (flow.lam t) ^ (1 / α)) * ((flow.κσ θ t) ^ α - flow.lam t) *
              (a.φ θ / (flow.v θ t) ^ (1 / α)) := by
          refine (intervalIntegral.integral_sub
            (((hκ_c.mul hκa_c).mul hden_c).intervalIntegrable 0 (period m))
            (((continuous_const.mul hκa_c).mul hden_c).intervalIntegrable 0 (period m))).symm.trans
            (intervalIntegral.integral_congr fun θ _ ↦ ?_)
          dsimp only [Pi.mul_apply, Pi.sub_apply]; ring
  rw [hF'_eq] at hint
  exact hint

/-- Derivative formula for anisotropic length. -/
theorem deriv_Ls_eq {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv flow.Ls t =
      -∫ θ in (0 : ℝ)..period m,
        (flow.κσ θ t - (flow.lam t) ^ (1 / α)) * ((flow.κσ θ t) ^ α - flow.lam t) *
          (a.φ θ / (flow.v θ t) ^ (1 / α)) :=
  (flow.hasDerivAt_Ls ht).deriv

/-- Non-positivity of the anisotropic length time derivative. -/
theorem deriv_Ls_nonpos {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv flow.Ls t ≤ 0 := by
  rw [flow.deriv_Ls_eq ht, neg_nonpos]
  refine intervalIntegral.integral_nonneg (period_nonneg m) fun θ _ ↦ ?_
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hκ_pos : 0 < flow.κσ θ t := flow.κσ_pos ht_ico
  have hlam_pos : 0 < flow.lam t := flow.lam_pos ht_ico
  have hlam_rpow : ((flow.lam t) ^ (1 / α)) ^ α = flow.lam t := by
    rw [← Real.rpow_mul hlam_pos.le, one_div_mul_cancel flow.hα_pos.ne', Real.rpow_one]
  refine mul_nonneg ?_ (div_nonneg (a.φ_pos θ).le (Real.rpow_nonneg (flow.v_pos θ t ht_ico).le _))
  rcases le_total (flow.κσ θ t) ((flow.lam t) ^ (1 / α)) with hle | hge
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (by rw [← hlam_rpow]; exact sub_nonpos.mpr (Real.rpow_le_rpow hκ_pos.le hle flow.hα_pos.le))
  · exact mul_nonneg (sub_nonneg.mpr hge) (by
      rw [← hlam_rpow]
      exact sub_nonneg.mpr
        (Real.rpow_le_rpow (Real.rpow_nonneg hlam_pos.le (1 / α)) hge flow.hα_pos.le))

/-- Anisotropic length `L_σ(t)` is antitone on `[0, T)`. -/
theorem antitoneOn_Ls : AntitoneOn flow.Ls (Ico 0 T) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hLs_cont : ContinuousOn flow.Ls (Icc t₁ t₂) := by
      have hI : ContinuousOn (fun s ↦ ∫ θ in (0 : ℝ)..period m,
          a.σ θ * a.φ θ / (flow.v θ s) ^ (1 / α)) (Ico 0 T) := by
        refine continuousOn_intervalIntegral ?_
        have hσ_c : ContinuousOn (fun p : ℝ × ℝ ↦ a.σ p.2) (Ico 0 T ×ˢ univ) :=
          (a.smooth.continuous.comp continuous_snd).continuousOn
        exact (hσ_c.mul flow.density_swap_continuousOn).congr fun p _ ↦ by dsimp [uncurry]; ring
      exact hI.mono (Icc_subset_Ico ht₁.1 ht₂.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope flow.Ls (deriv flow.Ls) hlt hLs_cont
      fun s hs ↦ (flow.hasDerivAt_Ls
        ⟨lt_of_le_of_lt ht₁.1 hs.1, lt_trans hs.2 ht₂.2⟩).differentiableAt.hasDerivAt
    have hnonpos : (flow.Ls t₂ - flow.Ls t₁) / (t₂ - t₁) ≤ 0 :=
      hslope ▸ flow.deriv_Ls_nonpos ⟨lt_of_le_of_lt ht₁.1 hc.1, lt_trans hc.2 ht₂.2⟩
    have hsub_np : flow.Ls t₂ - flow.Ls t₁ ≤ 0 :=
      (div_nonpos_iff.mp hnonpos).resolve_left (fun h ↦ by linarith [h.2]) |>.1
    linarith

/-- Anisotropic length is bounded by its initial value: `L_σ(t) ≤ L_σ(0)` for `t ∈ [0, T)`. -/
theorem Ls_le_zero {t : ℝ} (ht : t ∈ Ico 0 T) : flow.Ls t ≤ flow.Ls 0 :=
  flow.antitoneOn_Ls ⟨le_rfl, flow.hT_pos⟩ ht ht.1

end AnisotropicGageFlow

/-! ### Gradient estimate and concentration estimate (`Lemma 2.2` & `Lemma 2.3`) -/

/-- Gradient energy `Ψ(θ, t):= v(θ, t)^2 + v_θ(θ, t)^2`. -/
@[expose] def gradientEnergy {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (θ t : ℝ) : ℝ :=
  (flow.v θ t) ^ 2 + (deriv (fun θ' ↦ flow.v θ' t) θ) ^ 2

theorem gradientEnergy_def {m : ℕ} {a : Anisotropy m} {α T : ℝ}
    (flow : AnisotropicGageFlow m a α T) (θ t : ℝ) :
    gradientEnergy flow θ t = (flow.v θ t) ^ 2 + (deriv (fun θ' ↦ flow.v θ' t) θ) ^ 2 := rfl

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

private lemma exists_spacetime_max (hm : 0 < m) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 (period m) ×ˢ Icc t₀ t₁))
    (hF_per : ∀ s ∈ Icc t₀ t₁, Periodic (fun θ ↦ F θ s) (period m)) :
    ∃ θ₀ s₀, θ₀ ∈ Icc 0 (period m) ∧ s₀ ∈ Icc t₀ t₁ ∧
      ∀ θ, ∀ s ∈ Icc t₀ t₁, F θ s ≤ F θ₀ s₀ := by
  let R : Set (ℝ × ℝ) := Icc 0 (period m) ×ˢ Icc t₀ t₁
  have hR_ne : R.Nonempty := (nonempty_Icc.mpr (period_nonneg m)).prod (nonempty_Icc.mpr ht)
  obtain ⟨⟨θ₀, s₀⟩, hmem₀, hmax₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hR_ne hF_cont
  refine ⟨θ₀, s₀, hmem₀.1, hmem₀.2, fun θ s hs ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (hF_per s hs).exists_mem_Ico (period_pos hm) θ 0
  rw [zero_add] at hy; rw [hy_eq]
  have hmem : (y, s) ∈ R := ⟨Ico_subset_Icc_self hy, hs⟩
  exact hmax₀ hmem

private lemma exists_spacetime_min (hm : 0 < m) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc 0 (period m) ×ˢ Icc t₀ t₁))
    (hF_per : ∀ s ∈ Icc t₀ t₁, Periodic (fun θ ↦ F θ s) (period m)) :
    ∃ θ₀ s₀, θ₀ ∈ Icc 0 (period m) ∧ s₀ ∈ Icc t₀ t₁ ∧
      ∀ θ, ∀ s ∈ Icc t₀ t₁, F θ₀ s₀ ≤ F θ s := by
  obtain ⟨θ₀, s₀, hθ₀, hs₀, hmax⟩ :=
    exists_spacetime_max hm ht (F := fun θ s ↦ -F θ s) (hF_cont.neg.congr fun _ _ ↦ rfl)
      fun s hs θ ↦ by
        change -F (θ + period m) s = -F θ s
        have hFp : F (θ + period m) s = F θ s := hF_per s hs θ
        rw [hFp]
  exact ⟨θ₀, s₀, hθ₀, hs₀, fun θ s hs ↦ neg_le_neg_iff.mp (hmax θ s hs)⟩

private lemma gradientEnergy_periodic {t : ℝ} (ht : t ∈ Ico 0 T) :
    Periodic (fun θ ↦ gradientEnergy flow θ t) (period m) := fun θ ↦ by
  have hd_per := periodic_deriv_of_periodic
    ((flow.v_slice_smooth ht).differentiable (by simp)) (flow.v_periodic t ht)
  unfold gradientEnergy; dsimp only
  have hvp : flow.v (θ + period m) t = flow.v θ t := flow.v_periodic t ht θ
  have hdp : deriv (fun θ' ↦ flow.v θ' t) (θ + period m) = deriv (fun θ' ↦ flow.v θ' t) θ :=
    hd_per θ
  rw [hvp, hdp]

private lemma gradientEnergy_smooth_on :
    ContDiffOn ℝ ∞ (uncurry (gradientEnergy flow)) (univ ×ˢ Ico 0 T) :=
  (flow.v_smooth.pow 2).add (flow.v_theta_smooth_on.pow 2)

private lemma deriv_time_deriv_theta_v {θ t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (fun s ↦ deriv (fun θ' ↦ flow.v θ' s) θ) t =
      deriv (fun θ' ↦ deriv (flow.v θ') t) θ := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hv_open : ContDiffOn ℝ ∞ (uncurry flow.v) (univ ×ˢ Ioo 0 T) :=
    flow.v_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hv_at : ContDiffAt ℝ ∞ (uncurry flow.v) (θ, t) :=
    hv_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ, ht⟩)
  have hsymm := hv_at.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hL_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry flow.v) p) (θ, t) :=
    (hv_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s ↦ deriv (fun θ' ↦ flow.v θ' s) θ)
      (fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t) (0, 1) (1, 0)) t := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry flow.v) p (1, 0))
        ((fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t)).flip (1, 0)) (θ, t) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (θ, t))).congr_fderiv (by simp)
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry flow.v) (θ, s) (1, 0))
        (fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t) (0, 1) (1, 0)) t := by
      have hp : HasDerivAt (fun s ↦ (θ, s)) (0, 1) t :=
        (hasDerivAt_const t θ).prodMk (hasDerivAt_id t)
      simpa [Function.comp_def] using hd1.comp_hasDerivAt t hp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hmem : (θ, s) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T := ⟨mem_univ θ, hs⟩
    have hvs := ((hv_open.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hp : HasDerivAt (fun θ' ↦ (θ', s)) (1, 0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ s)
    simpa [Function.comp_def, uncurry] using (hvs.comp_hasDerivAt θ hp).deriv
  have h2 : HasDerivAt (fun θ' ↦ deriv (flow.v θ') t)
      (fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t) (1, 0) (0, 1)) θ := by
    have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry flow.v) p (0, 1))
        ((fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t)).flip (0, 1)) (θ, t) :=
      (hL_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (θ, t))).congr_fderiv (by simp)
    have hcomp : HasDerivAt (fun θ' ↦ fderiv ℝ (uncurry flow.v) (θ', t) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry flow.v)) (θ, t) (1, 0) (0, 1)) θ := by
      have hp : HasDerivAt (fun θ' ↦ (θ', t)) (1, 0) θ :=
        (hasDerivAt_id θ).prodMk (hasDerivAt_const θ t)
      simpa [Function.comp_def] using hd1.comp_hasDerivAt θ hp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards with θ'
    have hmem : (θ', t) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T := ⟨mem_univ θ', ht⟩
    have hvθ := ((hv_open.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hp : HasDerivAt (fun s ↦ (θ', s)) (0, 1) t :=
      (hasDerivAt_const t θ').prodMk (hasDerivAt_id t)
    simpa [Function.comp_def, uncurry] using (hvθ.comp_hasDerivAt t hp).deriv
  rw [h1.deriv, h2.deriv, hsymm]

private lemma deriv_theta_v_evol {θ t : ℝ} (ht : t ∈ Ioo 0 T)
    (hvanish : deriv (deriv (fun θ' ↦ flow.v θ' t)) θ + flow.v θ t = 0) :
    deriv (fun θ' ↦ deriv (flow.v θ') t) θ =
      (α * flow.lam t * deriv a.φ θ * (flow.v θ t) ^ flow.p) / (a.φ θ) ^ 2 -
        (α * flow.p * flow.lam t * (flow.v θ t) ^ (flow.p - 1) *
          deriv (fun θ' ↦ flow.v θ' t) θ) / a.φ θ +
        (α * (flow.v θ t) ^ flow.p / a.φ θ) *
          (deriv (fun θ' ↦ flow.v θ' t) θ +
            deriv (deriv (deriv (fun θ' ↦ flow.v θ' t))) θ) := by
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv0 : 0 < flow.v θ t := flow.v_pos θ t ht_ico
  have hφ0 : 0 < a.φ θ := a.φ_pos θ
  have hv_s := flow.v_slice_smooth ht_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ flow.v θ' t)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ flow.v θ' t))) := by
    simpa using hv1_s.iterate_deriv 1
  have hv_d := (hv_s.differentiable (by simp) θ).hasDerivAt
  have hv1_d := (hv1_s.differentiable (by simp) θ).hasDerivAt
  have hv2_d := (hv2_s.differentiable (by simp) θ).hasDerivAt
  have hrpow := (Real.hasDerivAt_rpow_const (p := flow.p) (Or.inl hv0.ne')).comp θ hv_d
  have hinv_φ := ((a.φ_smooth.differentiable (by simp) θ).hasDerivAt).inv hφ0.ne'
  have hpref : HasDerivAt (fun θ' ↦ α * (a.φ θ')⁻¹ * (flow.v θ' t) ^ flow.p)
      (α * (-(deriv a.φ θ) / (a.φ θ) ^ 2) * (flow.v θ t) ^ flow.p +
        α * (a.φ θ)⁻¹ * (flow.p * (flow.v θ t) ^ (flow.p - 1) *
          deriv (fun θ' ↦ flow.v θ' t) θ)) θ := by
    have hprod_d := (hinv_φ.const_mul α).mul hrpow
    refine hprod_d.congr_deriv ?_
    simp [Pi.inv_apply]
  have hfac : HasDerivAt
      (fun θ' ↦ deriv (deriv (fun θ'' ↦ flow.v θ'' t)) θ' + flow.v θ' t - flow.lam t)
      (deriv (deriv (deriv (fun θ' ↦ flow.v θ' t))) θ + deriv (fun θ' ↦ flow.v θ' t) θ) θ :=
    (hv2_d.add hv_d).sub_const (flow.lam t)
  have hprod := hpref.mul hfac
  have heq : deriv (fun θ' ↦ deriv (flow.v θ') t) θ =
      deriv ((fun θ' ↦ α * (a.φ θ')⁻¹ * (flow.v θ' t) ^ flow.p) *
        fun θ' ↦ deriv (deriv (fun θ'' ↦ flow.v θ'' t)) θ' + flow.v θ' t - flow.lam t) θ := by
    congr 1; funext θ'; dsimp; rw [flow.v_evol θ' t ht, p_def, lam_def]; ring
  have hvanish_lam :
      deriv (deriv (fun θ'' ↦ flow.v θ'' t)) θ + flow.v θ t - flow.lam t = -flow.lam t := by
    linarith
  rw [heq, hprod.deriv, hvanish_lam]
  field_simp [hφ0.ne']; ring

private lemma gradientEnergy_le_at_interior_max {φ_min M_dφ θ₀ s₀ ε : ℝ}
    (hφ_pos : 0 < φ_min) (hφ_min : φ_min ≤ a.φ θ₀)
    (hM_dφ_nn : 0 ≤ M_dφ) (hM_dφ : |deriv a.φ θ₀| ≤ M_dφ)
    (hs₀_ioo : s₀ ∈ Ioo 0 T) (hε : 0 < ε)
    (hmax_θ : IsMaxOn (fun θ ↦ gradientEnergy flow θ s₀) univ θ₀)
    (ht_nn : 0 ≤ deriv (fun s ↦ gradientEnergy flow θ₀ s - ε * s) s₀) :
    gradientEnergy flow θ₀ s₀ ≤ (1 + M_dφ ^ 2 / (4 * φ_min ^ 2)) * (flow.v θ₀ s₀) ^ 2 := by
  have hs₀_ico : s₀ ∈ Ico 0 T := Ioo_subset_Ico_self hs₀_ioo
  set v₀ : ℝ := flow.v θ₀ s₀
  set v₁ : ℝ := deriv (fun θ' ↦ flow.v θ' s₀) θ₀
  set v₂ : ℝ := deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀
  set v₃ : ℝ := deriv (deriv (deriv (fun θ' ↦ flow.v θ' s₀))) θ₀
  have hv_s := flow.v_slice_smooth hs₀_ico
  have hv1_s : ContDiff ℝ ∞ (deriv (fun θ' ↦ flow.v θ' s₀)) := by simpa using hv_s.iterate_deriv 1
  have hv2_s : ContDiff ℝ ∞ (deriv (deriv (fun θ' ↦ flow.v θ' s₀))) := by
    simpa using hv1_s.iterate_deriv 1
  have hdg : ∀ θ, deriv (fun θ' ↦ gradientEnergy flow θ' s₀) θ =
      2 * deriv (fun θ' ↦ flow.v θ' s₀) θ *
        (flow.v θ s₀ + deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ) := fun θ ↦ by
    have hd1 := (hv_s.differentiable (by simp) θ).hasDerivAt
    have hd2 := (hv1_s.differentiable (by simp) θ).hasDerivAt
    have hsq1 : HasDerivAt (fun θ' ↦ (flow.v θ' s₀) ^ 2)
        (2 * flow.v θ s₀ * deriv (fun θ' ↦ flow.v θ' s₀) θ) θ := by
      convert hd1.mul hd1 using 1 <;> [funext x; ring]
      exact sq _
    have hsq2 : HasDerivAt (fun θ' ↦ (deriv (fun θ'' ↦ flow.v θ'' s₀) θ') ^ 2)
        (2 * deriv (fun θ' ↦ flow.v θ' s₀) θ *
          deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ) θ := by
      convert hd2.mul hd2 using 1 <;> [funext x; ring]
      exact sq _
    have hdsum := hsq1.add hsq2
    have heq_sum : ((fun θ' ↦ (flow.v θ' s₀) ^ 2) +
        fun θ' ↦ (deriv (fun θ'' ↦ flow.v θ'' s₀) θ') ^ 2) =
        fun θ' ↦ gradientEnergy flow θ' s₀ := rfl
    rw [heq_sum] at hdsum
    rw [hdsum.deriv]; ring
  have hdg₀ : 2 * v₁ * (v₀ + v₂) = 0 := by
    have h0 := deriv_eq_zero_of_isMaxOn_univ hmax_θ; rw [hdg θ₀] at h0; exact h0
  rcases eq_or_ne v₁ 0 with hv₁_zero | hv₁_ne
  · change v₀ ^ 2 + v₁ ^ 2 ≤ _
    rw [hv₁_zero]; have hnn : 0 ≤ (M_dφ ^ 2 / (4 * φ_min ^ 2)) * v₀ ^ 2 := by positivity
    linarith
  · have hvanish : v₂ + v₀ = 0 := by
      rcases mul_eq_zero.mp hdg₀ with h2v1 | hv02
      · exfalso; apply hv₁_ne; linarith
      · linarith
    have hd2g_np : 2 * v₁ * (v₁ + v₃) ≤ 0 := by
      have hd := (((hv1_s.differentiable (by simp) θ₀).hasDerivAt.const_mul 2).mul
        ((hv_s.differentiable (by simp) θ₀).hasDerivAt.add
          (hv2_s.differentiable (by simp) θ₀).hasDerivAt)).deriv
      have heq2 : ((fun y ↦ 2 * deriv (fun θ' ↦ flow.v θ' s₀) y) *
          ((fun θ ↦ flow.v θ s₀) + deriv (deriv (fun θ' ↦ flow.v θ' s₀)))) =
          deriv (fun θ' ↦ gradientEnergy flow θ' s₀) :=
        funext fun θ ↦ (hdg θ).symm
      rw [heq2] at hd
      have hsec := second_deriv_nonpos_of_isMaxOn_univ ((hv_s.pow 2).add (hv1_s.pow 2)) hmax_θ
      change deriv (deriv fun θ' ↦ gradientEnergy flow θ' s₀) θ₀ ≤ 0 at hsec
      rw [hd] at hsec
      dsimp only [Pi.add_apply] at hsec
      have hzero : v₀ + v₂ = 0 := by linarith
      rw [hzero, mul_zero, zero_add] at hsec
      exact hsec
    have hvt_d := ((flow.v_time_smooth_at θ₀ hs₀_ioo).differentiableAt (by simp)).hasDerivAt
    have hv1t_d : HasDerivAt (fun s ↦ deriv (fun θ' ↦ flow.v θ' s) θ₀)
        (deriv (fun θ' ↦ deriv (flow.v θ') s₀) θ₀) s₀ := by
      rw [← flow.deriv_time_deriv_theta_v hs₀_ioo]
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
      have hv1_open : ContDiffOn ℝ ∞ (uncurry fun θ s ↦ deriv (fun θ' ↦ flow.v θ' s) θ)
          (univ ×ˢ Ioo 0 T) :=
        flow.v_theta_smooth_on.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
      have hv1_at : ContDiffAt ℝ ∞ (uncurry fun θ s ↦ deriv (fun θ' ↦ flow.v θ' s) θ) (θ₀, s₀) :=
        hv1_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ₀, hs₀_ioo⟩)
      have hmap : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (θ₀, s)) s₀ := contDiffAt_const.prodMk contDiffAt_id
      exact ((hv1_at.comp s₀ hmap).differentiableAt (by simp)).hasDerivAt
    have hΦt_d : HasDerivAt (fun s ↦ gradientEnergy flow θ₀ s - ε * s)
        (2 * v₀ * deriv (flow.v θ₀) s₀ +
          2 * v₁ * deriv (fun θ' ↦ deriv (flow.v θ') s₀) θ₀ - ε) s₀ := by
      have hsq1 : HasDerivAt (fun s ↦ (flow.v θ₀ s) ^ 2)
          (2 * v₀ * deriv (flow.v θ₀) s₀) s₀ := by
        convert hvt_d.mul hvt_d using 1 <;> [funext s; ring]
        exact sq _
      have hsq2 : HasDerivAt (fun s ↦ (deriv (fun θ' ↦ flow.v θ' s) θ₀) ^ 2)
          (2 * v₁ * deriv (fun θ' ↦ deriv (flow.v θ') s₀) θ₀) s₀ := by
        convert hv1t_d.mul hv1t_d using 1 <;> [funext s; ring]
        exact sq _
      have hsub := (hsq1.add hsq2).sub (by simpa using (hasDerivAt_id s₀).const_mul ε)
      exact hsub
    rw [hΦt_d.deriv] at ht_nn
    have hv_evol₀ : deriv (flow.v θ₀) s₀ = -(α * flow.lam s₀ * v₀ ^ flow.p) / a.φ θ₀ := by
      rw [flow.v_evol θ₀ s₀ hs₀_ioo,
        show nonlocalTerm m a α (fun θ' ↦ flow.v θ' s₀) = flow.lam s₀ from rfl,
        show deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ - flow.lam s₀ = -flow.lam s₀
          by dsimp [v₂, v₀] at hvanish; linarith]
      change (α / a.φ θ₀) * v₀ ^ flow.p * (-flow.lam s₀) = _; ring
    have hv₀_pos : 0 < v₀ := flow.v_pos θ₀ s₀ hs₀_ico
    have hφ₀_pos : 0 < a.φ θ₀ := a.φ_pos θ₀
    have hlam_pos : 0 < flow.lam s₀ := flow.lam_pos hs₀_ico
    have hα_pos : 0 < α := flow.hα_pos
    have hp_ge : 2 ≤ flow.p := flow.two_le_p
    have hpow_rel : v₀ ^ flow.p = v₀ ^ (flow.p - 1) * v₀ := by
      have h1 : flow.p = (flow.p - 1) + 1 := by ring
      conv_lhs => rw [h1]
      rw [Real.rpow_add hv₀_pos, Real.rpow_one]
    have hΦt_expand : 2 * v₀ * deriv (flow.v θ₀) s₀ +
        2 * v₁ * deriv (fun θ' ↦ deriv (flow.v θ') s₀) θ₀ =
        -(2 * α * flow.lam s₀ * v₀ ^ (flow.p - 1) / a.φ θ₀) *
          (v₀ ^ 2 + flow.p * v₁ ^ 2 - (deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁) +
          (α * v₀ ^ flow.p / a.φ θ₀) * (2 * v₁ * (v₁ + v₃)) := by
      rw [hv_evol₀, flow.deriv_theta_v_evol hs₀_ioo hvanish]
      change 2 * v₀ * (-(α * flow.lam s₀ * v₀ ^ flow.p) / a.φ θ₀) +
        2 * v₁ * ((α * flow.lam s₀ * deriv a.φ θ₀ * v₀ ^ flow.p) / (a.φ θ₀) ^ 2 -
          (α * flow.p * flow.lam s₀ * v₀ ^ (flow.p - 1) * v₁) / a.φ θ₀ +
          (α * v₀ ^ flow.p / a.φ θ₀) * (v₁ + v₃)) = _
      rw [hpow_rel]; field_simp [hφ₀_pos.ne']; ring
    have hterm_lap : (α * v₀ ^ flow.p / a.φ θ₀) * (2 * v₁ * (v₁ + v₃)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg hα_pos.le (Real.rpow_nonneg hv₀_pos.le _)) hφ₀_pos.le) hd2g_np
    have hquad_bound : 2 * v₁ ^ 2 ≤ v₀ ^ 2 + flow.p * v₁ ^ 2 := by
      nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hpref_pos : 0 < 2 * α * flow.lam s₀ * v₀ ^ (flow.p - 1) / a.φ θ₀ :=
      div_pos (mul_pos (mul_pos (mul_pos two_pos hα_pos) hlam_pos)
        (Real.rpow_pos_of_pos hv₀_pos _)) hφ₀_pos
    have hquad_neg : 2 * v₁ ^ 2 - (deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁ < 0 := by
      have h1 : 0 < -(2 * α * flow.lam s₀ * v₀ ^ (flow.p - 1) / a.φ θ₀) *
          (v₀ ^ 2 + flow.p * v₁ ^ 2 - (deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁) := by linarith
      have h2 : v₀ ^ 2 + flow.p * v₁ ^ 2 - (deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁ < 0 := by nlinarith
      linarith
    have habs_v₁ : |v₁| ≤ (M_dφ / (2 * φ_min)) * v₀ := by
      have hsq_le : 2 * |v₁| ^ 2 ≤ (|deriv a.φ θ₀| / a.φ θ₀) * v₀ * |v₁| := by
        calc 2 * |v₁| ^ 2 = 2 * v₁ ^ 2 := by rw [sq_abs]
          _ ≤ (deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁ := by linarith
          _ ≤ |(deriv a.φ θ₀ / a.φ θ₀) * v₀ * v₁| := le_abs_self _
          _ = (|deriv a.φ θ₀| / a.φ θ₀) * v₀ * |v₁| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos hφ₀_pos, abs_of_pos hv₀_pos]
      have habs_pos : 0 < |v₁| := abs_pos.mpr hv₁_ne
      have hdiv_le : |deriv a.φ θ₀| / a.φ θ₀ ≤ M_dφ / φ_min :=
        div_le_div₀ hM_dφ_nn hM_dφ hφ_pos hφ_min
      have h2 : 2 * |v₁| ≤ (|deriv a.φ θ₀| / a.φ θ₀) * v₀ := by nlinarith [sq_abs v₁]
      calc |v₁| ≤ (|deriv a.φ θ₀| / (2 * a.φ θ₀)) * v₀ := by
            have : |v₁| = (2 * |v₁|) / 2 := by ring
            rw [this, show |deriv a.φ θ₀| / (2 * a.φ θ₀) * v₀ =
              ((|deriv a.φ θ₀| / a.φ θ₀) * v₀) / 2 by ring]
            linarith
        _ ≤ (M_dφ / (2 * φ_min)) * v₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hv₀_pos.le
            have : |deriv a.φ θ₀| / (2 * a.φ θ₀) = (|deriv a.φ θ₀| / a.φ θ₀) / 2 := by ring
            rw [this, show M_dφ / (2 * φ_min) = (M_dφ / φ_min) / 2 by ring]; linarith
    have hv₁_sq : v₁ ^ 2 ≤ (M_dφ ^ 2 / (4 * φ_min ^ 2)) * v₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_v₁ 2
      rw [sq_abs] at hsq
      calc v₁ ^ 2 ≤ ((M_dφ / (2 * φ_min)) * v₀) ^ 2 := hsq
        _ = (M_dφ ^ 2 / (4 * φ_min ^ 2)) * v₀ ^ 2 := by ring
    change v₀ ^ 2 + v₁ ^ 2 ≤ (1 + M_dφ ^ 2 / (4 * φ_min ^ 2)) * v₀ ^ 2
    linarith

/-- Gradient estimate: `sup_{ℝ × [0, t₁]} (v^2 + v_θ^2) ≤ max (C_φ M_v^2) C_I`, where `C_φ = 1 +
M_{dφ}^2 / (4 φ_min^2)`. -/
theorem gradient_estimate {φ_min M_dφ t₁ M_v C_I : ℝ}
    (hφ_pos : 0 < φ_min) (hφ_min : ∀ θ, φ_min ≤ a.φ θ)
    (hM_dφ_nn : 0 ≤ M_dφ) (hM_dφ : ∀ θ, |deriv a.φ θ| ≤ M_dφ)
    (ht₁ : t₁ ∈ Ico 0 T) (_hMv_nn : 0 ≤ M_v)
    (hv_bound : ∀ θ, ∀ s ∈ Icc 0 t₁, flow.v θ s ≤ M_v)
    (_hCI_nn : 0 ≤ C_I) (hCI : ∀ θ, gradientEnergy flow θ 0 ≤ C_I) :
    ∀ θ, ∀ s ∈ Icc 0 t₁,
      gradientEnergy flow θ s ≤ max ((1 + M_dφ ^ 2 / (4 * φ_min ^ 2)) * M_v ^ 2) C_I := by
  let C_φ : ℝ := 1 + M_dφ ^ 2 / (4 * φ_min ^ 2)
  let B : ℝ := max (C_φ * M_v ^ 2) C_I
  have hCφ_ge_one : 1 ≤ C_φ := by
    dsimp [C_φ]; have : 0 ≤ M_dφ ^ 2 / (4 * φ_min ^ 2) := by positivity
    linarith
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · intro θ s hs; rw [le_antisymm hs.2 hs.1]; exact (hCI θ).trans (le_max_right _ _)
  · have hε_bound : ∀ ε > 0, ∀ θ, ∀ s ∈ Icc 0 t₁, gradientEnergy flow θ s - ε * s ≤ B := by
      intro ε hε
      let Φ : ℝ → ℝ → ℝ := fun θ s ↦ gradientEnergy flow θ s - ε * s
      have hΦ_cont : ContinuousOn (uncurry Φ) (Icc 0 (period m) ×ˢ Icc 0 t₁) :=
        (flow.gradientEnergy_smooth_on.continuousOn.mono
          (prod_mono (subset_univ _) (Icc_subset_Ico_right ht₁.2))).sub
          (continuous_const.mul continuous_snd).continuousOn
      have hΦ_per : ∀ s ∈ Icc 0 t₁, Periodic (fun θ ↦ Φ θ s) (period m) := fun s hs θ ↦ by
        have hp := flow.gradientEnergy_periodic (Icc_subset_Ico_right ht₁.2 hs) θ
        dsimp at hp; dsimp [Φ]; rw [hp]
      obtain ⟨θ₀, s₀, _, hs₀, hmax_all⟩ := exists_spacetime_max flow.hm ht₁_pos.le hΦ_cont hΦ_per
      have hbound₀ : Φ θ₀ s₀ ≤ B := by
        rcases eq_or_lt_of_le hs₀.1 with hs₀_zero | hs₀_pos
        · dsimp [Φ]; rw [← hs₀_zero, mul_zero, sub_zero]; exact (hCI θ₀).trans (le_max_right _ _)
        · have hs₀_ioo : s₀ ∈ Ioo 0 T := ⟨hs₀_pos, lt_of_le_of_lt hs₀.2 ht₁.2⟩
          have hs₀_ico : s₀ ∈ Ico 0 T := Ioo_subset_Ico_self hs₀_ioo
          have hmax_θ : IsMaxOn (fun θ ↦ gradientEnergy flow θ s₀) univ θ₀ := fun θ _ ↦
            (sub_le_sub_iff_right (ε * s₀)).mp (hmax_all θ s₀ hs₀)
          have hΦt_diff : DifferentiableAt ℝ (fun s ↦ Φ θ₀ s) s₀ := by
            have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
            have hv1_open : ContDiffOn ℝ ∞ (uncurry fun θ s ↦ deriv (fun θ' ↦ flow.v θ' s) θ)
                (univ ×ˢ Ioo 0 T) :=
              flow.v_theta_smooth_on.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
            have hv1_at : ContDiffAt ℝ ∞
                (uncurry fun θ s ↦ deriv (fun θ' ↦ flow.v θ' s) θ) (θ₀, s₀) :=
              hv1_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ₀, hs₀_ioo⟩)
            have hmap : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (θ₀, s)) s₀ :=
              contDiffAt_const.prodMk contDiffAt_id
            have hv1_s := hv1_at.comp s₀ hmap
            exact (((ContDiffAt.pow (flow.v_time_smooth_at θ₀ hs₀_ioo) 2).add (hv1_s.pow 2)).sub
              (contDiffAt_const.mul contDiffAt_id)).differentiableAt (by simp)
          have ht_nn := deriv_nonneg_of_isMaxOn_Ioc hs₀_pos hs₀.2
            (fun s hs ↦ hmax_all θ₀ s hs) hΦt_diff.hasDerivAt
          have hint_bound := flow.gradientEnergy_le_at_interior_max hφ_pos (hφ_min θ₀)
            hM_dφ_nn (hM_dφ θ₀) hs₀_ioo hε hmax_θ ht_nn
          have hv₀_le : (flow.v θ₀ s₀) ^ 2 ≤ M_v ^ 2 := by
            have hv₀_pos := flow.v_pos θ₀ s₀ hs₀_ico
            nlinarith [hv_bound θ₀ s₀ hs₀]
          have h1 : gradientEnergy flow θ₀ s₀ ≤ C_φ * M_v ^ 2 := by
            dsimp [C_φ] at hint_bound ⊢; nlinarith
          dsimp [Φ]; have : 0 ≤ ε * s₀ := mul_nonneg hε.le hs₀_pos.le
          linarith [le_max_left (C_φ * M_v ^ 2) C_I]
      intro θ s hs; exact (hmax_all θ s hs).trans hbound₀
    intro θ s hs
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    have h1 := hε_bound (ε' / t₁) (div_pos hε' ht₁_pos) θ s hs
    have h2 : (ε' / t₁) * s ≤ ε' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht₁_pos]; nlinarith [hs.2]
    linarith

/-- Concentration estimate: for every `0 < ε < 1/2`, there exist `δ > 0` and `C₀ > 0` independent of
`(θ₀, t₀)` such that at any spacetime maximum `(θ₀, t₀)` of `v` on `ℝ × [0, t₀]`, `(1 - ε) v(θ₀, t₀)
≤ v(θ, t₀) + C₀ ε` whenever `|θ - θ₀| < δ`. -/
theorem concentration_estimate {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ δ > 0, ∃ C₀ > 0, ∀ {t₀ θ₀ : ℝ}, t₀ ∈ Ico 0 T →
      (∀ θ, ∀ s ∈ Icc 0 t₀, flow.v θ s ≤ flow.v θ₀ t₀) →
      ∀ θ, |θ - θ₀| < δ → (1 - ε) * flow.v θ₀ t₀ ≤ flow.v θ t₀ + C₀ * ε := by
  obtain ⟨φ_min, _, hφ_pos, hφ_bounds⟩ := a.exists_φ_bounds flow.hm
  obtain ⟨M_dφ, hM_dφ_nn, hM_dφ⟩ := a.exists_deriv_φ_bound flow.hm
  have ht0_ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, flow.hT_pos⟩
  have hcont0 : Continuous (fun θ ↦ gradientEnergy flow θ 0) :=
    ((flow.v_slice_smooth ht0_ico).continuous.pow 2).add
      (((flow.v_slice_smooth ht0_ico).iterate_deriv 1).continuous.pow 2)
  obtain ⟨θ_init, _, hmax_init⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (period_nonneg m)) hcont0.continuousOn
  set C_I : ℝ := max 0 (gradientEnergy flow θ_init 0)
  have hCI_nn : 0 ≤ C_I := le_max_left _ _
  have hCI : ∀ θ, gradientEnergy flow θ 0 ≤ C_I := fun θ ↦ by
    obtain ⟨y, hy, hy_eq⟩ :=
      (flow.gradientEnergy_periodic ht0_ico).exists_mem_Ico (period_pos flow.hm) θ 0
    rw [zero_add] at hy; rw [hy_eq]
    have hle := hmax_init (Ico_subset_Icc_self hy); dsimp only at hle
    exact hle.trans (le_max_right _ _)
  set C_φ : ℝ := 1 + M_dφ ^ 2 / (4 * φ_min ^ 2)
  have hCφ_pos : 0 < C_φ := by
    dsimp [C_φ]; have : 0 ≤ M_dφ ^ 2 / (4 * φ_min ^ 2) := by positivity
    linarith
  have hsqrt_Cφ_pos : 0 < Real.sqrt C_φ := Real.sqrt_pos.mpr hCφ_pos
  refine ⟨ε / Real.sqrt C_φ, div_pos hε.1 hsqrt_Cφ_pos,
    Real.sqrt C_I / Real.sqrt C_φ + 1, by positivity, ?_⟩
  intro t₀ θ₀ ht₀ hv_max θ hdist
  set M_v : ℝ := flow.v θ₀ t₀
  have hMv_pos : 0 < M_v := flow.v_pos θ₀ t₀ ht₀
  have hgrad := flow.gradient_estimate hφ_pos (fun x ↦ (hφ_bounds x).1)
    hM_dφ_nn hM_dφ ht₀ hMv_pos.le hv_max hCI_nn hCI
  have hderiv_bound : ∀ x : ℝ, |deriv (fun θ' ↦ flow.v θ' t₀) x| ≤
      Real.sqrt C_φ * M_v + Real.sqrt C_I := fun x ↦ by
    have hx := hgrad x t₀ ⟨ht₀.1, le_rfl⟩
    have hsq1 : (deriv (fun θ' ↦ flow.v θ' t₀) x) ^ 2 ≤ gradientEnergy flow x t₀ := by
      dsimp [gradientEnergy]; linarith [sq_nonneg (flow.v x t₀)]
    have hmax_le : max (C_φ * M_v ^ 2) C_I ≤ C_φ * M_v ^ 2 + C_I := by
      have h1 : 0 ≤ C_φ * M_v ^ 2 := by positivity
      exact max_le (by linarith) (by linarith)
    have hsq_le : |deriv (fun θ' ↦ flow.v θ' t₀) x| ^ 2 ≤
        (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2 := by
      rw [sq_abs]
      have h1 : (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2 =
          C_φ * M_v ^ 2 + C_I + 2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by
        calc (Real.sqrt C_φ * M_v + Real.sqrt C_I) ^ 2
            = (Real.sqrt C_φ) ^ 2 * M_v ^ 2 + (Real.sqrt C_I) ^ 2 +
                2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by ring
          _ = C_φ * M_v ^ 2 + C_I + 2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by
              rw [Real.sq_sqrt hCφ_pos.le, Real.sq_sqrt hCI_nn]
      have hcross : 0 ≤ 2 * Real.sqrt C_φ * M_v * Real.sqrt C_I := by positivity
      linarith
    nlinarith [abs_nonneg (deriv (fun θ' ↦ flow.v θ' t₀) x),
      show 0 ≤ Real.sqrt C_φ * M_v + Real.sqrt C_I by positivity]
  have hv_diff : Differentiable ℝ (fun θ' ↦ flow.v θ' t₀) :=
    (flow.v_slice_smooth ht₀).differentiable (by simp)
  have hdiff_le : flow.v θ₀ t₀ - flow.v θ t₀ ≤
      (Real.sqrt C_φ * M_v + Real.sqrt C_I) * |θ - θ₀| := by
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun θ' ↦ flow.v θ' t₀)
        (deriv (fun θ' ↦ flow.v θ' t₀)) hlt hv_diff.continuous.continuousOn
        fun y _ ↦ (hv_diff y).hasDerivAt
      have hsub_pos : 0 < θ₀ - θ := sub_pos.mpr hlt
      have habs_eq : |θ - θ₀| = θ₀ - θ := by linarith [abs_of_neg (sub_neg.mpr hlt)]
      have h1 : flow.v θ₀ t₀ - flow.v θ t₀ = deriv (fun θ' ↦ flow.v θ' t₀) c * (θ₀ - θ) := by
        rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
      rw [h1, habs_eq]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hderiv_bound c)) hsub_pos.le
    · simp
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun θ' ↦ flow.v θ' t₀)
        (deriv (fun θ' ↦ flow.v θ' t₀)) hgt hv_diff.continuous.continuousOn
        fun y _ ↦ (hv_diff y).hasDerivAt
      have hc_bound := hderiv_bound c
      have hsub_pos : 0 < θ - θ₀ := sub_pos.mpr hgt
      have habs_eq : |θ - θ₀| = θ - θ₀ := abs_of_pos hsub_pos
      have h1 : flow.v θ t₀ - flow.v θ₀ t₀ = deriv (fun θ' ↦ flow.v θ' t₀) c * (θ - θ₀) := by
        rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
      have hneg : -(flow.v θ t₀ - flow.v θ₀ t₀) ≤ |deriv (fun θ' ↦ flow.v θ' t₀) c| * (θ - θ₀) := by
        rw [h1]; nlinarith [neg_le_abs (deriv (fun θ' ↦ flow.v θ' t₀) c)]
      rw [habs_eq]; nlinarith
  have hstep : (Real.sqrt C_φ * M_v + Real.sqrt C_I) * |θ - θ₀| ≤
      ε * M_v + (Real.sqrt C_I / Real.sqrt C_φ + 1) * ε := by
    have hmul := mul_le_mul_of_nonneg_left hdist.le
      (show 0 ≤ Real.sqrt C_φ * M_v + Real.sqrt C_I by positivity)
    have hprod : (Real.sqrt C_φ * M_v + Real.sqrt C_I) * (ε / Real.sqrt C_φ) =
        ε * M_v + (Real.sqrt C_I / Real.sqrt C_φ) * ε := by
      field_simp [hsqrt_Cφ_pos.ne']
    linarith [hε.1]
  dsimp [M_v] at hdiff_le hstep
  linarith

end AnisotropicGageFlow

end Papers.arxiv_2610_35064

end
