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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# ODE Barrier Comparison Principles for Curvature Speed

Upper and lower maximum-principle ODE barrier comparison estimates for the generalized curvature
speed `v = κ_σ^α` along the generalized anisotropic Gage area-preserving flow

`∂_t X = (κ_σ^α - λ(t)) N`  (`0 < α ≤ 1`).

## Main declarations

* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.v_upper_comparison`: upper ODE barrier bound
  `v(θ, t) ≤ M₀ (1 - (α p M₀^p / φ_min)(t - t₀))^{-1/p}` before the ODE blow-up time
  (`Section 3`).
* `Papers.«arxiv-2610.35064».AnisotropicGageFlow.v_lower_comparison`: lower ODE barrier bound
  `v(θ, t) ≥ (m₀^{1 - p} + (α (p - 1) M / φ_min) t)^{1 / (1 - p)}` on `[0, t₁]`
  (`Section 2.1`).

## Source correspondence

* Source: `Type-II_Singularitiy_under_Anisotropic_Gage_flow.tex`
  (`arXiv:2610.35064`), Section 2.1 and Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_35064

open Filter Function Set Topology
open scoped ContDiff Real

/-! ### Spacetime extremum and derivative sign helpers -/

private lemma exists_spacetime_max {m : ℕ} (hm : 0 < m) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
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

private lemma exists_spacetime_min {m : ℕ} (hm : 0 < m) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {F : ℝ → ℝ → ℝ}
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

/-! ### Upper and lower ODE barrier comparison estimates (`Section 2.1` & `Section 3`) -/

namespace AnisotropicGageFlow

variable {m : ℕ} {a : Anisotropy m} {α T : ℝ} (flow : AnisotropicGageFlow m a α T)

private lemma v_time_smooth_at (θ : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ContDiffAt ℝ ∞ (flow.v θ) s := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have hv_open : ContDiffOn ℝ ∞ (uncurry flow.v) (univ ×ˢ Ioo 0 T) :=
    flow.v_smooth.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)
  have hv_at : ContDiffAt ℝ ∞ (uncurry flow.v) (θ, s) :=
    hv_open.contDiffAt (hopen.mem_nhds ⟨mem_univ θ, hs⟩)
  exact hv_at.comp s (contDiffAt_const.prodMk contDiffAt_id)

private def upperBarrier (p M₀ c t₀ s : ℝ) : ℝ :=
  M₀ * (1 - c * (s - t₀)) ^ (-1 / p)

private def lowerBarrier (p m₀ c s : ℝ) : ℝ :=
  (m₀ ^ (1 - p) + c * s) ^ (1 / (1 - p))

/-- Upper ODE barrier comparison for `v`: if `v(·, t₀) ≤ M₀` with `M₀ > 0`, then `v(θ, t) ≤ M₀ (1 -
(α p M₀^p / φ_min)(t - t₀))^{-1/p}` before the ODE blow-up time. -/
theorem v_upper_comparison {φ_min : ℝ} (hφ_pos : 0 < φ_min) (hφ_min : ∀ θ, φ_min ≤ a.φ θ)
    {t₀ M₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (hM₀_pos : 0 < M₀) (hM₀ : ∀ θ, flow.v θ t₀ ≤ M₀)
    {θ t : ℝ} (ht : t ∈ Ico t₀ T)
    (ht_blow : α * flow.p * M₀ ^ flow.p * (t - t₀) < φ_min) :
    flow.v θ t ≤ M₀ * (1 - (α * flow.p * M₀ ^ flow.p / φ_min) * (t - t₀)) ^ (-1 / flow.p) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · simp [hM₀ θ]
  · set t₁ : ℝ := t
    have ht₁_ico : t₁ ∈ Ico 0 T := ⟨le_trans ht₀.1 ht.1, ht.2⟩
    have hp_pos : 0 < flow.p := by linarith [flow.two_le_p]
    have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht_gt
    have hM₀p_pos : 0 < M₀ ^ flow.p := Real.rpow_pos_of_pos hM₀_pos _
    have hbase_coeff_pos : 0 < α * flow.p * M₀ ^ flow.p :=
      mul_pos (mul_pos flow.hα_pos hp_pos) hM₀p_pos
    obtain ⟨θ_max, s_max, _, _, hv_max_all⟩ := exists_spacetime_max flow.hm ht_gt.le
      (flow.v_smooth.continuousOn.mono (prod_mono (subset_univ _) (Icc_subset_Ico ht₀.1 ht₁_ico.2)))
      (fun s hs θ' ↦ flow.v_periodic s (Icc_subset_Ico ht₀.1 ht₁_ico.2 hs) θ')
    set M_max : ℝ := max M₀ (flow.v θ_max s_max)
    have hMmax_pos : 0 < M_max := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
    have hv_le_Mmax : ∀ θ', ∀ s ∈ Icc t₀ t₁, flow.v θ' s ≤ M_max := fun θ' s hs ↦
      (hv_max_all θ' s hs).trans (le_max_right _ _)
    have hMmax_pow_pos : 0 < M_max ^ flow.p := Real.rpow_pos_of_pos hMmax_pos _
    set K : ℝ := (α / φ_min) * (flow.p + 1) * M_max ^ flow.p + 1
    have hK_pos : 0 < K := by
      dsimp [K]
      have hdiv_pos : 0 < α / φ_min := div_pos flow.hα_pos hφ_pos
      have hp1_pos : 0 < flow.p + 1 := by linarith
      linarith [mul_pos (mul_pos hdiv_pos hp1_pos) hMmax_pow_pos]
    set ε_max : ℝ := (φ_min - α * flow.p * M₀ ^ flow.p * (t₁ - t₀)) / (t₁ - t₀)
    have hεmax_pos : 0 < ε_max := div_pos (sub_pos.mpr ht_blow) hdt_pos
    have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) ε_max,
        flow.v θ t₁ ≤
          upperBarrier flow.p M₀ ((α * flow.p * M₀ ^ flow.p + ε) / φ_min) t₀ t₁ := by
      intro ε hε
      set c : ℝ := (α * flow.p * M₀ ^ flow.p + ε) / φ_min
      have hc_pos : 0 < c := div_pos (add_pos hbase_coeff_pos hε.1) hφ_pos
      have hbase_pos : ∀ s ∈ Icc t₀ t₁, 0 < 1 - c * (s - t₀) := fun s hs ↦ by
        have h1 : c * (s - t₀) ≤ c * (t₁ - t₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t₀) hc_pos.le
        have hlt_eps : ε < (φ_min - α * flow.p * M₀ ^ flow.p * (t₁ - t₀)) / (t₁ - t₀) := hε.2
        have h2 : (α * flow.p * M₀ ^ flow.p + ε) * (t₁ - t₀) < φ_min := by
          have hlt := (lt_div_iff₀ hdt_pos).mp hlt_eps
          linarith
        have h3 : c * (t₁ - t₀) < 1 := by
          dsimp [c]; rw [div_mul_eq_mul_div, div_lt_one hφ_pos]; exact h2
        linarith
      let W : ℝ → ℝ := upperBarrier flow.p M₀ c t₀
      have hW_pos : ∀ s ∈ Icc t₀ t₁, 0 < W s := fun s hs ↦
        mul_pos hM₀_pos (Real.rpow_pos_of_pos (hbase_pos s hs) _)
      have hW_deriv : ∀ s ∈ Icc t₀ t₁,
          HasDerivAt W (((α * flow.p * M₀ ^ flow.p + ε) / (α * flow.p * M₀ ^ flow.p)) *
            (α / φ_min) * (W s) ^ (flow.p + 1)) s := by
        intro s hs
        have hb_d : HasDerivAt (fun r ↦ 1 - c * (r - t₀)) (-c) s := by
          have h1 : HasDerivAt (fun r ↦ c * (r - t₀)) (c * 1) s :=
            ((hasDerivAt_id s).sub_const t₀).const_mul c
          convert (hasDerivAt_const s (1 : ℝ)).sub h1 using 1; ring
        have hmul := ((Real.hasDerivAt_rpow_const (p := -1 / flow.p)
          (Or.inl (hbase_pos s hs).ne')).comp s hb_d).const_mul M₀
        refine hmul.congr_deriv ?_
        dsimp [W, upperBarrier]
        rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg (hbase_pos s hs).le _),
          ← Real.rpow_mul (hbase_pos s hs).le]
        have hexp : (-1 / flow.p - 1) = (-1 / flow.p) * (flow.p + 1) := by
          field_simp [hp_pos.ne']; ring
        have hM0_split : M₀ ^ (flow.p + 1) = M₀ * M₀ ^ flow.p := by
          rw [add_comm, Real.rpow_add hM₀_pos, Real.rpow_one]
        rw [hexp, hM0_split]
        generalize (1 - c * (s - t₀)) ^ (-1 / flow.p * (flow.p + 1)) = B
        have hc_def : c = (α * flow.p * M₀ ^ flow.p + ε) / φ_min := rfl
        rw [hc_def]
        field_simp [hp_pos.ne', hφ_pos.ne', hbase_coeff_pos.ne', flow.hα_pos.ne']
      have hW_cont : ContinuousOn W (Icc t₀ t₁) :=
        fun s hs ↦ (hW_deriv s hs).continuousAt.continuousWithinAt
      let D : ℝ → ℝ → ℝ := fun θ' s ↦ Real.exp (-K * (s - t₀)) * (flow.v θ' s - W s)
      have hD_cont : ContinuousOn (uncurry D) (Icc 0 (period m) ×ˢ Icc t₀ t₁) :=
        (((continuous_const.mul (continuous_snd.sub continuous_const)).rexp).continuousOn.mul
          ((flow.v_smooth.continuousOn.mono
            (prod_mono (subset_univ _) (Icc_subset_Ico ht₀.1 ht₁_ico.2))).sub
            (hW_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)))
      have hD_per : ∀ s ∈ Icc t₀ t₁, Periodic (fun θ' ↦ D θ' s) (period m) := fun s hs θ' ↦ by
        have hp := flow.v_periodic s (Icc_subset_Ico ht₀.1 ht₁_ico.2 hs) θ'
        dsimp at hp; dsimp [D]; rw [hp]
      obtain ⟨θ₀, s₀, _, hs₀, hmax_all⟩ := exists_spacetime_max flow.hm ht_gt.le hD_cont hD_per
      have hD_le : D θ₀ s₀ ≤ 0 := by
        rcases eq_or_lt_of_le hs₀.1 with hs₀_t₀ | hs₀_gt
        · dsimp [D, W, upperBarrier]
          rw [← hs₀_t₀, sub_self, mul_zero, Real.exp_zero, one_mul, mul_zero, sub_zero,
            Real.one_rpow, mul_one]
          linarith [hM₀ θ₀]
        · by_contra hpos; push Not at hpos
          have hs₀_ioo : s₀ ∈ Ioo 0 T :=
            ⟨lt_of_le_of_lt ht₀.1 hs₀_gt, lt_of_le_of_lt hs₀.2 ht₁_ico.2⟩
          have hs₀_ico : s₀ ∈ Ico 0 T := Ioo_subset_Ico_self hs₀_ioo
          have hexp_pos : 0 < Real.exp (-K * (s₀ - t₀)) := Real.exp_pos _
          have hv_gt_W : W s₀ < flow.v θ₀ s₀ := by
            dsimp [D] at hpos
            have hdiff_pos : 0 < flow.v θ₀ s₀ - W s₀ := pos_of_mul_pos_right hpos hexp_pos.le
            linarith
          have hv2_np : deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ ≤ 0 := by
            refine second_deriv_nonpos_of_isMaxOn_univ (flow.v_slice_smooth hs₀_ico) fun θ' _ ↦ ?_
            have hle := hmax_all θ' s₀ hs₀
            dsimp [D] at hle
            have hsub := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hexp_pos.le)
            rw [inv_mul_cancel_left₀ hexp_pos.ne', inv_mul_cancel_left₀ hexp_pos.ne'] at hsub
            exact (sub_le_sub_iff_right (W s₀)).mp hsub
          have hW_gt : (α / φ_min) * (W s₀) ^ (flow.p + 1) ≤ deriv W s₀ := by
            rw [(hW_deriv s₀ hs₀).deriv]
            have hratio : 1 ≤ (α * flow.p * M₀ ^ flow.p + ε) / (α * flow.p * M₀ ^ flow.p) := by
              rw [one_le_div hbase_coeff_pos]; linarith [hε.1]
            have hrhs_nn : 0 ≤ (α / φ_min) * (W s₀) ^ (flow.p + 1) :=
              mul_nonneg (div_nonneg flow.hα_pos.le hφ_pos.le)
                (Real.rpow_nonneg (hW_pos s₀ hs₀).le _)
            nlinarith
          have hv_evol_le : deriv (flow.v θ₀) s₀ ≤ (α / φ_min) * (flow.v θ₀ s₀) ^ (flow.p + 1) := by
            rw [flow.v_evol θ₀ s₀ hs₀_ioo,
              show nonlocalTerm m a α (fun θ' ↦ flow.v θ' s₀) = flow.lam s₀ from rfl]
            have hlam_s₀ := flow.lam_pos hs₀_ico
            have hbrack : deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ - flow.lam s₀ ≤
                flow.v θ₀ s₀ := by linarith
            have hpref_le : α / a.φ θ₀ ≤ α / φ_min :=
              div_le_div_of_nonneg_left flow.hα_pos.le hφ_pos (hφ_min θ₀)
            have hv0_pos := flow.v_pos θ₀ s₀ hs₀_ico
            have hpref_nn : 0 ≤ (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p :=
              mul_nonneg (div_nonneg flow.hα_pos.le (a.φ_pos θ₀).le) (Real.rpow_nonneg hv0_pos.le _)
            have hrhs_nn : 0 ≤ (α / φ_min) * (flow.v θ₀ s₀) ^ (flow.p + 1) :=
              mul_nonneg (div_nonneg flow.hα_pos.le hφ_pos.le) (Real.rpow_nonneg hv0_pos.le _)
            rcases le_total 0 (deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ +
                flow.v θ₀ s₀ - flow.lam s₀) with hpos_b | hneg_b
            · calc (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ (1 + 1 / α) *
                    (deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ - flow.lam s₀)
                  ≤ (α / φ_min) * (flow.v θ₀ s₀) ^ flow.p * flow.v θ₀ s₀ := by
                    change (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p * _ ≤ _
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_right hpref_le (Real.rpow_nonneg hv0_pos.le _))
                      hbrack hpos_b (mul_nonneg (div_nonneg flow.hα_pos.le hφ_pos.le)
                        (Real.rpow_nonneg hv0_pos.le _))
                _ = (α / φ_min) * (flow.v θ₀ s₀) ^ (flow.p + 1) := by
                    rw [add_comm flow.p 1, Real.rpow_add hv0_pos, Real.rpow_one]; ring
            · have hnp : (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ (1 + 1 / α) *
                  (deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ - flow.lam s₀) ≤ 0 := by
                change (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p * _ ≤ 0
                exact mul_nonpos_of_nonneg_of_nonpos hpref_nn hneg_b
              exact hnp.trans hrhs_nn
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (flow.p + 1))
            (fun y : ℝ ↦ (flow.p + 1) * y ^ flow.p) hv_gt_W
            (continuousOn_id.rpow_const fun y hy ↦ Or.inl ((hW_pos s₀ hs₀).trans_le hy.1).ne')
            fun y hy ↦ by
              simpa using Real.hasDerivAt_rpow_const (p := flow.p + 1)
                (Or.inl ((hW_pos s₀ hs₀).trans hy.1).ne')
          have hξ_pos : 0 < ξ := (hW_pos s₀ hs₀).trans hξ.1
          have hξ_le : ξ ≤ M_max := hξ.2.le.trans (hv_le_Mmax θ₀ s₀ hs₀)
          have hmvt : (flow.v θ₀ s₀) ^ (flow.p + 1) - (W s₀) ^ (flow.p + 1) ≤
              (flow.p + 1) * M_max ^ flow.p * (flow.v θ₀ s₀ - W s₀) := by
            have hdiff_sub : 0 < flow.v θ₀ s₀ - W s₀ := sub_pos.mpr hv_gt_W
            have heq_s := (div_eq_iff hdiff_sub.ne').mp hslope.symm
            have hpow_le : ξ ^ flow.p ≤ M_max ^ flow.p :=
              Real.rpow_le_rpow hξ_pos.le hξ_le hp_pos.le
            have hcoef_le : (flow.p + 1) * ξ ^ flow.p ≤ (flow.p + 1) * M_max ^ flow.p :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
            nlinarith
          have hDt_d : HasDerivAt (fun s ↦ D θ₀ s)
              (Real.exp (-K * (s₀ - t₀)) *
                ((deriv (flow.v θ₀) s₀ - deriv W s₀) - K * (flow.v θ₀ s₀ - W s₀))) s₀ := by
            have hexp_d : HasDerivAt (fun s ↦ Real.exp (-K * (s - t₀)))
                (Real.exp (-K * (s₀ - t₀)) * (-K)) s₀ := by
              have hlin : HasDerivAt (fun s ↦ -K * (s - t₀)) (-K) s₀ := by
                simpa using ((hasDerivAt_id s₀).sub_const t₀).const_mul (-K)
              exact (Real.hasDerivAt_exp _).comp s₀ hlin
            have hdiff_d : HasDerivAt (fun s ↦ flow.v θ₀ s - W s)
                (deriv (flow.v θ₀) s₀ - deriv W s₀) s₀ :=
              ((flow.v_time_smooth_at θ₀ hs₀_ioo).differentiableAt (by simp)).hasDerivAt.sub
                ((hW_deriv s₀ hs₀).deriv ▸ hW_deriv s₀ hs₀)
            convert hexp_d.mul hdiff_d using 1; ring
          have hDt_nn :=
            deriv_nonneg_of_isMaxOn_Ioc hs₀_gt hs₀.2 (fun s hs ↦ hmax_all θ₀ s hs) hDt_d
          have hinner_nn : 0 ≤ (deriv (flow.v θ₀) s₀ - deriv W s₀) - K * (flow.v θ₀ s₀ - W s₀) :=
            nonneg_of_mul_nonneg_right hDt_nn hexp_pos
          have hinner_lt : (deriv (flow.v θ₀) s₀ - deriv W s₀) - K * (flow.v θ₀ s₀ - W s₀) < 0 := by
            have h1 : deriv (flow.v θ₀) s₀ - deriv W s₀ ≤
                (α / φ_min) * ((flow.v θ₀ s₀) ^ (flow.p + 1) - (W s₀) ^ (flow.p + 1)) := by
              nlinarith [div_pos flow.hα_pos hφ_pos]
            have h2 : (α / φ_min) * ((flow.v θ₀ s₀) ^ (flow.p + 1) - (W s₀) ^ (flow.p + 1)) ≤
                (α / φ_min) * ((flow.p + 1) * M_max ^ flow.p * (flow.v θ₀ s₀ - W s₀)) :=
              mul_le_mul_of_nonneg_left hmvt (div_nonneg flow.hα_pos.le hφ_pos.le)
            have h3 : (α / φ_min) * ((flow.p + 1) * M_max ^ flow.p * (flow.v θ₀ s₀ - W s₀)) =
                (K - 1) * (flow.v θ₀ s₀ - W s₀) := by
              dsimp [K]; ring
            nlinarith [sub_pos.mpr hv_gt_W]
          linarith
      have hD_t1 : D θ t₁ ≤ 0 := (hmax_all θ t₁ ⟨ht_gt.le, le_rfl⟩).trans hD_le
      dsimp [D, W] at hD_t1
      have hsub_np : flow.v θ t₁ - upperBarrier flow.p M₀ c t₀ t₁ ≤ 0 :=
        nonpos_of_mul_nonpos_right hD_t1 (Real.exp_pos _)
      linarith
    have hcont_eps : ContinuousAt
        (fun ε : ℝ ↦ upperBarrier flow.p M₀ ((α * flow.p * M₀ ^ flow.p + ε) / φ_min) t₀ t₁) 0 := by
      have hbase0 : 1 - ((α * flow.p * M₀ ^ flow.p + 0) / φ_min) * (t₁ - t₀) ≠ 0 := by
        have hlt : ((α * flow.p * M₀ ^ flow.p + 0) / φ_min) * (t₁ - t₀) < 1 := by
          rw [add_zero, div_mul_eq_mul_div, div_lt_one hφ_pos]; exact ht_blow
        linarith
      unfold upperBarrier
      exact continuousAt_const.mul
        ((continuousAt_const.sub (((continuousAt_const.add continuousAt_id).div_const φ_min).mul
          continuousAt_const)).rpow_const (Or.inl hbase0))
    have hseq : Tendsto (fun n : ℕ ↦ ε_max / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := hcont_eps.tendsto.comp hseq
    simp only [Function.comp_def, add_zero] at hlim
    change flow.v θ t₁ ≤ upperBarrier flow.p M₀ ((α * flow.p * M₀ ^ flow.p) / φ_min) t₀ t₁
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hεn : ε_max / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) ε_max := by
      refine ⟨div_pos hεmax_pos (by positivity), ?_⟩
      calc ε_max / ((n : ℝ) + 2) ≤ ε_max / 2 := div_le_div₀ hεmax_pos.le le_rfl zero_lt_two hn2
        _ < ε_max := half_lt_self hεmax_pos
    exact hε_bound (ε_max / ((n : ℝ) + 2)) hεn

/-- Lower ODE barrier comparison for `v`: if `0 < m₀ ≤ v(·, 0)` and `v ≤ M` on `ℝ × [0, t₁]`, then
`v(θ, t) ≥ (m₀^{1 - p} + (α (p - 1) M / φ_min) t)^{1 / (1 - p)}` for all `t ∈ [0, t₁]`. -/
theorem v_lower_comparison {φ_min : ℝ} (hφ_pos : 0 < φ_min) (hφ_min : ∀ θ, φ_min ≤ a.φ θ)
    {t₁ M m₀ : ℝ} (ht₁ : t₁ ∈ Ico 0 T) (hM_pos : 0 < M)
    (hM : ∀ θ, ∀ s ∈ Icc 0 t₁, flow.v θ s ≤ M)
    (hm₀_pos : 0 < m₀) (hm₀ : ∀ θ, m₀ ≤ flow.v θ 0)
    {θ t : ℝ} (ht : t ∈ Icc 0 t₁) :
    (m₀ ^ (1 - flow.p) + (α * (flow.p - 1) * M / φ_min) * t) ^ (1 / (1 - flow.p)) ≤ flow.v θ t := by
  have hp_gt : 1 < flow.p := by linarith [flow.two_le_p]
  have h1p_neg : 1 - flow.p < 0 := sub_neg.mpr hp_gt
  set c : ℝ := α * (flow.p - 1) * M / φ_min
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos flow.hα_pos (sub_pos.mpr hp_gt)) hM_pos) hφ_pos
  have hbase_pos : ∀ s ∈ Icc 0 t₁, 0 < m₀ ^ (1 - flow.p) + c * s := fun s hs ↦ by
    have h1 : 0 < m₀ ^ (1 - flow.p) := Real.rpow_pos_of_pos hm₀_pos _
    have h2 : 0 ≤ c * s := mul_nonneg hc_pos.le hs.1
    linarith
  let w : ℝ → ℝ := lowerBarrier flow.p m₀ c
  have hw_pos : ∀ s ∈ Icc 0 t₁, 0 < w s := fun s hs ↦ Real.rpow_pos_of_pos (hbase_pos s hs) _
  have hw0 : w 0 = m₀ := by
    dsimp [w, lowerBarrier]
    rw [mul_zero, add_zero, ← Real.rpow_mul hm₀_pos.le,
      mul_one_div_cancel h1p_neg.ne, Real.rpow_one]
  have hw_deriv : ∀ s ∈ Icc 0 t₁, HasDerivAt w (-(α * M / φ_min) * (w s) ^ flow.p) s := by
    intro s hs
    have hb_d : HasDerivAt (fun r ↦ m₀ ^ (1 - flow.p) + c * r) c s := by
      convert (hasDerivAt_const s (m₀ ^ (1 - flow.p))).add ((hasDerivAt_id s).const_mul c) using 1
      · funext r; rfl
      · ring
    have hrpow := ((Real.hasDerivAt_rpow_const (p := 1 / (1 - flow.p))
      (Or.inl (hbase_pos s hs).ne')).comp s hb_d)
    refine hrpow.congr_deriv ?_
    dsimp [w, lowerBarrier]
    rw [← Real.rpow_mul (hbase_pos s hs).le]
    have hexp : (1 / (1 - flow.p)) * flow.p = 1 / (1 - flow.p) - 1 := by
      field_simp [h1p_neg.ne]; ring
    rw [hexp]
    generalize (m₀ ^ (1 - flow.p) + c * s) ^ (1 / (1 - flow.p) - 1) = B
    have hcoeff : (1 / (1 - flow.p)) * c = -(α * M / φ_min) := by
      have hsub : 1 - flow.p = -(flow.p - 1) := by ring
      rw [show c = α * (flow.p - 1) * M / φ_min from rfl, hsub]
      field_simp [(sub_pos.mpr hp_gt).ne', hφ_pos.ne']
    calc 1 / (1 - flow.p) * B * c = (1 / (1 - flow.p) * c) * B := by ring
      _ = -(α * M / φ_min) * B := by rw [hcoeff]
  have hw_cont : ContinuousOn w (Icc 0 t₁) :=
    fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
  · rw [le_antisymm ht.2 ht.1]; change w 0 ≤ flow.v θ 0; rw [hw0]; exact hm₀ θ
  · have hε_bound : ∀ ε > 0, ∀ θ', ∀ s ∈ Icc 0 t₁, 0 ≤ flow.v θ' s - w s + ε * s := by
      intro ε hε
      let D : ℝ → ℝ → ℝ := fun θ' s ↦ flow.v θ' s - w s + ε * s
      have hD_cont : ContinuousOn (uncurry D) (Icc 0 (period m) ×ˢ Icc 0 t₁) :=
        ((flow.v_smooth.continuousOn.mono
          (prod_mono (subset_univ _) (Icc_subset_Ico_right ht₁.2))).sub
          (hw_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)).add
          (continuous_const.mul continuous_snd).continuousOn
      have hD_per : ∀ s ∈ Icc 0 t₁, Periodic (fun θ' ↦ D θ' s) (period m) := fun s hs θ' ↦ by
        have hp := flow.v_periodic s (Icc_subset_Ico_right ht₁.2 hs) θ'
        dsimp at hp; dsimp [D]; rw [hp]
      obtain ⟨θ₀, s₀, _, hs₀, hmin_all⟩ := exists_spacetime_min flow.hm ht₁_pos.le hD_cont hD_per
      have hD_nn : 0 ≤ D θ₀ s₀ := by
        rcases eq_or_lt_of_le hs₀.1 with hs₀_zero | hs₀_pos
        · dsimp [D]; rw [← hs₀_zero, mul_zero, add_zero, hw0]; linarith [hm₀ θ₀]
        · by_contra hneg; push Not at hneg
          have hs₀_ioo : s₀ ∈ Ioo 0 T := ⟨hs₀_pos, lt_of_le_of_lt hs₀.2 ht₁.2⟩
          have hs₀_ico : s₀ ∈ Ico 0 T := Ioo_subset_Ico_self hs₀_ioo
          have hv2_nn : 0 ≤ deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ :=
            second_deriv_nonneg_of_isMinOn_univ (flow.v_slice_smooth hs₀_ico) fun θ' _ ↦
              (sub_le_sub_iff_right (w s₀)).mp
                ((add_le_add_iff_right (ε * s₀)).mp (hmin_all θ' s₀ hs₀))
          have hDt_d : HasDerivAt (fun s ↦ D θ₀ s)
              (deriv (flow.v θ₀) s₀ - (-(α * M / φ_min) * (w s₀) ^ flow.p) + ε) s₀ :=
            ((((flow.v_time_smooth_at θ₀ hs₀_ioo).differentiableAt (by simp)).hasDerivAt).sub
              (hw_deriv s₀ hs₀)).add (by simpa using (hasDerivAt_id s₀).const_mul ε)
          have hDt_np :=
            deriv_nonpos_of_isMinOn_Ioc hs₀_pos hs₀.2 (fun s hs ↦ hmin_all θ₀ s hs) hDt_d
          have hv_lt_w : flow.v θ₀ s₀ < w s₀ := by
            dsimp [D] at hneg
            have : 0 ≤ ε * s₀ := mul_nonneg hε.le hs₀_pos.le
            linarith
          have hlam_le : flow.lam s₀ ≤ M :=
            nonlocalTerm_le_of_le flow.hm a α (flow.v_slice_smooth hs₀_ico).continuous
              (fun x ↦ flow.v_pos x s₀ hs₀_ico) fun x _ ↦ hM x s₀ hs₀
          have hv0_pos := flow.v_pos θ₀ s₀ hs₀_ico
          have hv_evol_ge : -(α * M / φ_min) * (flow.v θ₀ s₀) ^ flow.p ≤
              deriv (flow.v θ₀) s₀ := by
            rw [flow.v_evol θ₀ s₀ hs₀_ioo,
              show nonlocalTerm m a α (fun θ' ↦ flow.v θ' s₀) = flow.lam s₀ from rfl]
            have hbrack : -M ≤ deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ -
                flow.lam s₀ := by linarith
            have hpref_le : α / a.φ θ₀ ≤ α / φ_min :=
              div_le_div_of_nonneg_left flow.hα_pos.le hφ_pos (hφ_min θ₀)
            have hpref_nn : 0 ≤ (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p :=
              mul_nonneg (div_nonneg flow.hα_pos.le (a.φ_pos θ₀).le) (Real.rpow_nonneg hv0_pos.le _)
            have hstep1 : -(α * M / φ_min) * (flow.v θ₀ s₀) ^ flow.p ≤
                -(α * M / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p := by
              have hmul := mul_le_mul_of_nonneg_right hpref_le (Real.rpow_nonneg hv0_pos.le flow.p)
              have heq1 : -(α * M / φ_min) * (flow.v θ₀ s₀) ^ flow.p =
                  -((α / φ_min) * (flow.v θ₀ s₀) ^ flow.p) * M := by ring
              have heq2 : -(α * M / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p =
                  -((α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p) * M := by ring
              rw [heq1, heq2]; nlinarith
            have hstep2 : -(α * M / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p ≤
                (α / a.φ θ₀) * (flow.v θ₀ s₀) ^ (1 + 1 / α) *
                  (deriv (deriv (fun θ' ↦ flow.v θ' s₀)) θ₀ + flow.v θ₀ s₀ - flow.lam s₀) := by
              have heq3 : -(α * M / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p =
                  ((α / a.φ θ₀) * (flow.v θ₀ s₀) ^ (1 + 1 / α)) * (-M) := by
                change -(α * M / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p =
                  ((α / a.φ θ₀) * (flow.v θ₀ s₀) ^ flow.p) * (-M); ring
              rw [heq3]; exact mul_le_mul_of_nonneg_left hbrack hpref_nn
            exact hstep1.trans hstep2
          have hpow_lt : (flow.v θ₀ s₀) ^ flow.p < (w s₀) ^ flow.p :=
            Real.rpow_lt_rpow hv0_pos.le hv_lt_w (by linarith)
          have hstrict : -(α * M / φ_min) * (w s₀) ^ flow.p <
              -(α * M / φ_min) * (flow.v θ₀ s₀) ^ flow.p := by
            have hcoeff_pos : 0 < α * M / φ_min := div_pos (mul_pos flow.hα_pos hM_pos) hφ_pos
            nlinarith
          generalize hw_val : w s₀ = w₀ at hDt_np hstrict
          linarith
      intro θ' s hs; exact hD_nn.trans (hmin_all θ' s hs)
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    have h1 := hε_bound (ε' / t₁) (div_pos hε' ht₁_pos) θ t ht
    have h2 : (ε' / t₁) * t ≤ ε' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht₁_pos]; nlinarith [ht.2]
    change 0 ≤ flow.v θ t - w t + (ε' / t₁) * t at h1
    change w t ≤ flow.v θ t + ε'
    linarith

end AnisotropicGageFlow

end Papers.arxiv_2610_35064

end
