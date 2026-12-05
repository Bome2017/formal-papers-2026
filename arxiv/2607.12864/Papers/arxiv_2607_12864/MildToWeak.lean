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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2607_12864.HeatEstimates
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Spatial Muller's Ratchet: Mild-to-Weak Distributional Solution Bridge

Integration-by-parts and Fubini identities for the speed-$m$ Gaussian heat kernel against compactly
supported parabolic test functions $\varphi \in \mathscr{C}^{1,2}_c([0, \infty) \times \mathbb{R};
\mathbb{R})$, proving under standard Lean axioms that every non-negative mild solution satisfying
the standing slice and slab $L_\infty$ conditions is a distributional weak solution
(`arXiv:2607.12864`).

## Main declarations

* `isWeakSolution_of_isMildSolution`: every non-negative mild solution `IsMildSolution` satisfying
  $u(0, \cdot) = f$ a.e., $u|_{[0, T] \times \mathbb{R}} \in L_\infty$ for all $T > 0$, and the
  a.e. slice Duhamel identity at every $T > 0$ is a distributional weak solution `IsWeakSolution`.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_lem_equiv_mild_weak_sol}`,
    `\label{Paper02_appendix_section_proof_auxiliary_no_technical_lemmas}` (Lemma 5.4 and Appendix
    A.3 proof): `isWeakSolution_of_isMildSolution`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set TauCeti
open scoped ENNReal Laplacian NNReal Topology lp Polynomial

/-! ### 1. Parabolic Test-Function Bounds and Heat-Kernel Integration by Parts -/

private lemma parabolicTestFunction_bounds {φ : ℝ → ℝ → ℝ} (hφ : IsParabolicTestFunction φ)
    (T : ℝ) :
    ∃ R > 0, ∃ C > 0,
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → φ t x = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → derivWithin (fun s ↦ φ s x) (Ici 0) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → deriv (deriv (φ t)) x = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |φ t x| ≤ C) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |derivWithin (fun s ↦ φ s x) (Ici 0) t| ≤ C) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |deriv (deriv (φ t)) x| ≤ C) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp
    (hφ.hasCompactSupport.image continuous_snd).isBounded
  let R : ℝ := max R₀ 0 + 1
  have hzero : ∀ t ≥ 0, ∀ x : ℝ, R < |x| → φ t x = 0 := fun t ht x hx ↦ by
    by_contra hne; have hbx := hR₀ ⟨(⟨t, ht⟩, x), subset_tsupport _ hne, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hbx
    linarith [le_max_left R₀ 0]
  have hzero_t : ∀ t ≥ 0, ∀ x : ℝ, R < |x| → derivWithin (fun s ↦ φ s x) (Ici 0) t = 0 :=
    fun t ht x hx ↦ by
      have heq : (fun s : ℝ ↦ φ s x) =ᶠ[𝓝[Ici 0] t] fun _ ↦ 0 :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hzero s hs x hx
      rw [heq.derivWithin_eq (hzero t ht x hx)]; simp
  have hzero_x : ∀ t ≥ 0, ∀ x : ℝ, R < |x| → deriv (φ t) x = 0 := fun t ht x hx ↦ by
    have heq : φ t =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
        fun y hy ↦ hzero t ht y hy
    rw [heq.deriv_eq, deriv_const]
  have hzero_xx : ∀ t ≥ 0, ∀ x : ℝ, R < |x| → deriv (deriv (φ t)) x = 0 := fun t ht x hx ↦ by
    have heq : deriv (φ t) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx)
        fun y hy ↦ hzero_x t ht y hy
    rw [heq.deriv_eq, deriv_const]
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-R) R
  have hS_sub : S ⊆ Ici (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨hp.1.1, trivial⟩
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hS_sub)
  obtain ⟨C1, hC1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ.continuousOn_deriv_time.mono hS_sub)
  obtain ⟨C3, hC3⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ.continuousOn_deriv2_space.mono hS_sub)
  let C : ℝ := max (max C0 C1) (max C3 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right C3 1).trans (le_max_right _ _))
  have hbd {F : ℝ → ℝ → ℝ} {B : ℝ} (hB : B ≤ C) (hS_bd : ∀ p ∈ S, ‖F p.1 p.2‖ ≤ B)
      (h_out : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → F t x = 0) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |F t x| ≤ C := fun t ht x ↦ by
    by_cases hx : R < |x|
    · rw [h_out t ht x hx, abs_zero]; exact hC.le
    · push Not at hx; exact (Real.norm_eq_abs _ ▸ hS_bd (t, x) ⟨ht, abs_le.mp hx⟩).trans hB
  exact ⟨R, by positivity, C, hC,
    fun t ht ↦ hzero t ht.1, fun t ht ↦ hzero_t t ht.1, fun t ht ↦ hzero_xx t ht.1,
    hbd (F := φ) ((le_max_left _ _).trans (le_max_left _ _)) hC0 (fun t ht ↦ hzero t ht.1),
    hbd (F := fun t x ↦ derivWithin (fun s ↦ φ s x) (Ici 0) t)
      ((le_max_right _ _).trans (le_max_left _ _)) hC1 (fun t ht ↦ hzero_t t ht.1),
    hbd (F := fun t x ↦ deriv (deriv (φ t)) x)
      ((le_max_left _ _).trans (le_max_right _ _)) hC3 (fun t ht ↦ hzero_xx t ht.1)⟩

private lemma laplacian_eq_deriv_deriv_1d {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    Δ g x = deriv (deriv g) x := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ
  rw [laplacian_eq_sum_fderiv_fderiv_apply b
    ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide) x),
    Finset.univ_unique, Finset.sum_singleton]
  have hb0 : b default = (1 : ℝ) := OrthonormalBasis.singleton_apply default
  simp only [hb0, fderiv_apply_one_eq_deriv]

private lemma gaussianKernel_ibp_full {m : ℝ} (hm : 0 < m)
    {φ : ℝ → ℝ → ℝ} (hφ : IsParabolicTestFunction φ)
    {τ T : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ < T) (y : ℝ) :
    ∫ t in Icc τ T, ∫ x : ℝ,
      gaussianKernel m (t - τ) (x - y) *
        (derivWithin (fun s ↦ φ s x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x) =
      (∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) - φ τ y := by
  obtain ⟨R, _, C, hC, hφ0, _, _, hφb, hφtb, hφxxb⟩ := parabolicTestFunction_bounds hφ (T + 1)
  let H : ℝ → ℝ := fun t ↦ heatSemigroupReal m (t - τ) (φ t) y
  let G : ℝ → ℝ := fun t ↦ heatSemigroupReal m (t - τ)
    (fun x ↦ derivWithin (fun s ↦ φ s x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x) y
  have hφ_lip {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) (T + 1)) (hb : b ∈ Icc (0 : ℝ) (T + 1)) (x : ℝ) :
      |φ a x - φ b x| ≤ C * |a - b| := by
    have hmvt := (convex_Icc (0 : ℝ) (T + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r (hr : r ∈ Icc 0 (T + 1)) ↦
        (hφ.hasDerivWithinAt_time r hr.1 x).mono Icc_subset_Ici_self)
      (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hφtb r hr x) hb ha
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hH_deriv : ∀ t ∈ Ioo τ (T + 1), HasDerivAt H (G t) t := by
    intro t ht; have ht_pos : 0 < t - τ := sub_pos.mpr ht.1; have ht0 : 0 ≤ t := hτ0.trans ht.1.le
    have hsupp_t : HasCompactSupport (φ t) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx ↦
        abs_le.mp (by by_contra hgt; push Not at hgt; exact hx (hφ0 t ⟨ht0, ht.2.le⟩ x hgt))
    have h1 : HasDerivAt (fun s : ℝ ↦ heatSemigroupReal m (s - τ) (φ t) y)
        (∫ x : ℝ, gaussianKernel m (t - τ) (y - x) * ((m / 2) * deriv (deriv (φ t)) x)) t := by
      have hK := TauCeti.hasDerivAt_heatKernel_convolution_of_hasCompactSupport (E := ℝ) (F := ℝ)
        (hφ.contDiff_space t ht0) hsupp_t (t := m * (t - τ) / 2) (by positivity) y
      have hlin : HasDerivAt (fun s : ℝ ↦ m * (s - τ) / 2) (m / 2) t :=
        ((((hasDerivAt_id t).sub_const τ).const_mul m).div_const 2).congr_deriv (by ring)
      refine ((hK.comp t hlin).congr_of_eventuallyEq ((eventually_gt_nhds ht.1).mono fun s hs ↦
        heatSemigroupReal_eq_convolution hm (sub_pos.mpr hs) (φ t) y)).congr_deriv ?_
      rw [← heatSemigroupReal_eq_convolution hm ht_pos, heatSemigroupReal_of_pos ht_pos,
        mul_comm, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [laplacian_eq_deriv_deriv_1d (hφ.contDiff_space t ht0) x]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ heatSemigroupReal m (s - τ) (fun x ↦ φ s x - φ t x) y)
        (∫ x : ℝ, gaussianKernel m (t - τ) (y - x) * derivWithin (fun r ↦ φ r x) (Ici 0) t) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hdct : Tendsto (fun s : ℝ ↦ ∫ x : ℝ, gaussianKernel m (s - τ) (y - x) *
            ((s - t)⁻¹ * (φ s x - φ t x))) (𝓝[≠] t)
          (𝓝 (∫ x : ℝ, gaussianKernel m (t - τ) (y - x) *
            derivWithin (fun r ↦ φ r x) (Ici 0) t)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x : ℝ ↦ (Icc (-R) R).indicator
            (fun _ : ℝ ↦ (1 / √(2 * π * m * ((t - τ) / 2))) * C) x) ?_ ?_
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc) ?_
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht.1)]
            with s hs
          exact (((continuous_gaussianKernel hm (sub_pos.mpr hs)).comp
            (continuous_const.sub continuous_id)).mul (continuous_const.mul
              ((hφ.contDiff_space s (hτ0.trans hs.le)).continuous.sub
                (hφ.contDiff_space t ht0).continuous))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin,
            eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds
              (show (t + τ) / 2 < t by linarith [ht.1]) ht.2)] with s (hsne : s ≠ t) hs
          refine Filter.Eventually.of_forall fun x ↦ ?_
          have hs_pos : (t - τ) / 2 < s - τ := by linarith [hs.1]
          have hs0 : 0 ≤ s := by linarith [hs.1, ht.1, hτ0]
          by_cases hxr : R < |x|
          · rw [hφ0 s ⟨hs0, hs.2.le⟩ x hxr, hφ0 t ⟨ht0, ht.2.le⟩ x hxr, sub_self, mul_zero,
              mul_zero, norm_zero]
            exact indicator_nonneg (fun _ _ ↦ by positivity) x
          · push Not at hxr
            rw [indicator_of_mem (abs_le.mp hxr), Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussianKernel_nonneg _ _ _), abs_mul, abs_inv]
            have hK_bd := (gaussianKernel_le_inv_sqrt hm ((half_pos ht_pos).trans hs_pos)
              (y - x)).trans (one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity))
                (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs_pos.le (by positivity))))
            have hq_bd : |s - t|⁻¹ * |φ s x - φ t x| ≤ C :=
              (mul_le_mul_of_nonneg_left (hφ_lip ⟨hs0, hs.2.le⟩ ⟨ht0, ht.2.le⟩ x)
                (inv_nonneg.mpr (abs_nonneg (s - t)))).trans_eq
                (by field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hsne)])
            exact mul_le_mul hK_bd hq_bd (by positivity) (by positivity)
        · refine Filter.Eventually.of_forall fun x ↦ ?_
          have hK_c : ContinuousAt (fun s : ℝ ↦ gaussianKernel m (s - τ) (y - x)) t := by
            simp only [gaussianKernel_def]
            exact ContinuousAt.mul (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)))
              (sqrt_pos.mpr (by positivity)).ne')
              (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
                (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)) (by positivity)))
          simpa [slope_def_field, div_eq_inv_mul] using
            (hK_c.tendsto.mono_left nhdsWithin_le_nhds).mul
              (hasDerivAt_iff_tendsto_slope.mp ((hφ.hasDerivWithinAt_time t ht0 x).hasDerivAt
                (Ici_mem_nhds (lt_of_le_of_lt hτ0 ht.1))))
      refine hdct.congr' ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds ht.1)).mono fun s hs ↦ ?_)
      have h0 : heatSemigroupReal m (t - τ) (fun x ↦ φ t x - φ t x) y = 0 := by
        rw [heatSemigroupReal_of_pos ht_pos]
        simp
      simp only [slope_def_field, h0, sub_zero, div_eq_inv_mul]
      rw [heatSemigroupReal_of_pos (sub_pos.mpr hs), ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hH_eq : H =ᶠ[𝓝 t] fun s : ℝ ↦
        heatSemigroupReal m (s - τ) (fun x ↦ φ s x - φ t x) y +
          heatSemigroupReal m (s - τ) (φ t) y := by
      filter_upwards [eventually_gt_nhds ht.1, eventually_lt_nhds ht.2] with s hsτ hsT
      have hs0 : 0 ≤ s := hτ0.trans hsτ.le; dsimp [H]
      rw [heatSemigroupReal_of_pos (sub_pos.mpr hsτ),
        heatSemigroupReal_of_pos (sub_pos.mpr hsτ),
        heatSemigroupReal_of_pos (sub_pos.mpr hsτ)]
      have hi_s := integrable_gaussianKernel_mul hm (sub_pos.mpr hsτ)
        (hφ.contDiff_space s hs0).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall (hφb s ⟨hs0, hsT.le⟩)) y
      have hi_t := integrable_gaussianKernel_mul hm (sub_pos.mpr hsτ)
        (hφ.contDiff_space t ht0).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall (hφb t ⟨ht0, ht.2.le⟩)) y
      rw [← integral_add ((hi_s.sub hi_t).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)) hi_t]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    refine ((h2.add h1).congr_of_eventuallyEq hH_eq).congr_deriv ?_
    have hi_a : Integrable
        (fun x : ℝ ↦ gaussianKernel m (t - τ) (y - x) *
          derivWithin (fun s ↦ φ s x) (Ici 0) t) volume :=
      integrable_gaussianKernel_mul hm ht_pos
        (g := fun x ↦ derivWithin (fun s ↦ φ s x) (Ici 0) t)
        (hφ.continuousOn_deriv_time.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht0, trivial⟩).aestronglyMeasurable
        (Filter.Eventually.of_forall (hφtb t ⟨ht0, ht.2.le⟩)) y
    have hi_b : Integrable
        (fun x : ℝ ↦ gaussianKernel m (t - τ) (y - x) *
          ((m / 2) * deriv (deriv (φ t)) x)) volume :=
      integrable_gaussianKernel_mul hm ht_pos
        (g := fun x ↦ (m / 2) * deriv (deriv (φ t)) x) (M := (m / 2) * C)
        (continuous_const.mul (hφ.continuousOn_deriv2_space.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht0, trivial⟩)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
          exact mul_le_mul_of_nonneg_left (hφxxb t ⟨ht0, ht.2.le⟩ x) (by positivity)) y
    dsimp [G]
    rw [heatSemigroupReal_of_pos ht_pos, ← integral_add hi_a hi_b]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hH_tau : Tendsto H (𝓝[>] τ) (𝓝 (φ τ y)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hconv := tendsto_heatSemigroupReal_nhdsWithin_zero hm
      (hφ.contDiff_space τ hτ0).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (hφb τ ⟨hτ0, by linarith⟩))
      ((hφ.contDiff_space τ hτ0).continuous.continuousAt (x := y))
    have hsub_lim : Tendsto (fun s : ℝ ↦ s - τ) (𝓝[>] τ) (𝓝 0) := by
      have hc := ((continuous_sub_right τ).continuousAt (x := τ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi τ))
      rwa [sub_self] at hc
    have hmap : Tendsto (fun s : ℝ ↦ (s - τ, y)) (𝓝[>] τ) (𝓝[>] 0 ×ˢ 𝓝 y) :=
      Tendsto.prodMk (tendsto_nhdsWithin_iff.mpr
        ⟨hsub_lim, Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : τ < s) ↦
          sub_pos.mpr hs⟩) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (hconv.comp hmap) (ε / 2)
      (half_pos hε), eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hτT),
      eventually_nhdsWithin_of_eventually_nhds
        (Metric.ball_mem_nhds τ (by positivity : 0 < ε / (2 * C)))]
      with s (hsτ : τ < s) h1 hsT h2
    have hi_s := integrable_gaussianKernel_mul hm (sub_pos.mpr hsτ)
      (hφ.contDiff_space s (hτ0.trans hsτ.le)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (hφb s ⟨hτ0.trans hsτ.le, by linarith [hsT.le]⟩)) y
    have hi_τ := integrable_gaussianKernel_mul hm (sub_pos.mpr hsτ)
      (hφ.contDiff_space τ hτ0).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (hφb τ ⟨hτ0, by linarith⟩)) y
    have hsub_int : (∫ x : ℝ, gaussianKernel m (s - τ) (y - x) * (φ s x - φ τ x)) =
        (∫ x : ℝ, gaussianKernel m (s - τ) (y - x) * φ s x) -
          ∫ x : ℝ, gaussianKernel m (s - τ) (y - x) * φ τ x :=
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)).trans
        (integral_sub hi_s hi_τ)
    have hsplit : H s - φ τ y = (heatSemigroupReal m (s - τ) (φ τ) y - φ τ y) +
        heatSemigroupReal m (s - τ) (fun x ↦ φ s x - φ τ x) y := by
      dsimp [H]
      rw [heatSemigroupReal_of_pos (sub_pos.mpr hsτ),
        heatSemigroupReal_of_pos (sub_pos.mpr hsτ),
        heatSemigroupReal_of_pos (sub_pos.mpr hsτ), hsub_int]
      ring
    have hd2 := abs_heatSemigroupReal_le hm (sub_pos.mpr hsτ) (Filter.Eventually.of_forall fun x ↦
      hφ_lip ⟨hτ0.trans hsτ.le, by linarith [hsT.le]⟩ ⟨hτ0, by linarith⟩ x) y
    dsimp only [Function.comp_apply] at h1
    rw [Real.dist_eq] at h1 h2
    rw [Real.dist_eq, hsplit]
    have hC2 : C * |s - τ| < ε / 2 :=
      (mul_lt_mul_of_pos_left h2 hC).trans_eq (by field_simp [hC.ne'])
    linarith [abs_add_le (heatSemigroupReal m (s - τ) (φ τ) y - φ τ y)
      (heatSemigroupReal m (s - τ) (fun x ↦ φ s x - φ τ x) y)]
  have hG_int : IntervalIntegrable G volume τ T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτT.le]
    refine (integrableOn_const (C := C + (m / 2) * C) measure_Icc_lt_top.ne).mono'
      ((stronglyMeasurable_deriv H).aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume τ)] with t ht hne
      exact (hH_deriv t ⟨lt_of_le_of_ne ht.1 hne.symm, by linarith [ht.2]⟩).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume τ)] with t ht hne
      rw [Real.norm_eq_abs]
      exact abs_heatSemigroupReal_le hm (sub_pos.mpr (lt_of_le_of_ne ht.1 hne.symm))
        (Filter.Eventually.of_forall fun x ↦ (abs_add_le _ _).trans (add_le_add
          (hφtb t ⟨hτ0.trans ht.1, by linarith [ht.2]⟩ x) (by
            rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
            exact mul_le_mul_of_nonneg_left (hφxxb t ⟨hτ0.trans ht.1, by linarith [ht.2]⟩ x)
              (by positivity)))) y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτT
    (fun t ht ↦ hH_deriv t ⟨ht.1, by linarith [ht.2]⟩) hG_int hH_tau
    ((hH_deriv T ⟨hτT, by linarith⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hτT.le, ← integral_Icc_eq_integral_Ioc] at hftc
  have hG_eq : ∫ t in Icc τ T, G t = ∫ t in Icc τ T, ∫ x : ℝ, gaussianKernel m (t - τ) (x - y) *
      (derivWithin (fun s ↦ φ s x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume τ)] with t ht hne
    dsimp [G]
    rw [heatSemigroupReal_of_pos (sub_pos.mpr (lt_of_le_of_ne ht.1 hne.symm))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [show y - x = -(x - y) by ring, gaussianKernel_neg])
  have hHT : H T = ∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x := by
    dsimp [H]
    rw [heatSemigroupReal_of_pos (sub_pos.mpr hτT)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [show y - x = -(x - y) by ring, gaussianKernel_neg])
  rw [← hG_eq, hftc, hHT]

/-! ### 2. Unified Space-Time Fubini Identity and Distributional Weak Solution Bridge -/

private lemma weak_kernel_ibp_fubini {m T R C M : ℝ} (hm : 0 < m) (hT : 0 < T) (hC : 0 < C)
    (hM0 : 0 ≤ M) {φ : ℝ → ℝ → ℝ} (hφ : IsParabolicTestFunction φ)
    (hφ0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → φ t x = 0)
    (hφt0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → derivWithin (fun s ↦ φ s x) (Ici 0) t = 0)
    (hφxx0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → deriv (deriv (φ t)) x = 0)
    (hφb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |φ t x| ≤ C)
    (hφtb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |derivWithin (fun s ↦ φ s x) (Ici 0) t| ≤ C)
    (hφxxb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |deriv (deriv (φ t)) x| ≤ C)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ τ ∂ν, τ ∈ Ico (0 : ℝ) T)
    {Fk : ℝ → ℝ → ℝ} (hFk_m : StronglyMeasurable (Function.uncurry Fk))
    (hFk_sl : ∀ᵐ τ ∂ν, ∀ᵐ y ∂volume, |Fk τ y| ≤ M) :
    let Lφ : ℝ → ℝ → ℝ := fun t x ↦
      derivWithin (fun r ↦ φ r x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x
    Integrable (fun p : ℝ × ℝ ↦ Lφ p.1 p.2 *
      ∫ τ in Iio p.1, (∫ y : ℝ, gaussianKernel m (p.1 - τ) (p.2 - y) * Fk τ y) ∂ν)
      ((volume.restrict (Icc 0 T)).prod volume) ∧
    Integrable (fun x : ℝ ↦ φ T x *
      ∫ τ, (∫ y : ℝ, gaussianKernel m (T - τ) (x - y) * Fk τ y) ∂ν) volume ∧
    (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x *
      ∫ τ in Iio t, (∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * Fk τ y) ∂ν) =
      (∫ x : ℝ, φ T x * ∫ τ, (∫ y : ℝ, gaussianKernel m (T - τ) (x - y) * Fk τ y) ∂ν) -
        ∫ τ, (∫ y : ℝ, φ τ y * Fk τ y) ∂ν := by
  intro Lφ
  have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨measure_Icc_lt_top⟩
  let μs : Measure (ℝ × ℝ) := (volume.restrict (Icc 0 T)).prod volume
  let μν : Measure (ℝ × ℝ) := ν.prod volume
  have hμs_eq : μs = volume.restrict (Icc (0 : ℝ) T ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μs, p.1 ∈ Icc (0 : ℝ) T := by
    rw [hμs_eq]
    exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun _ h ↦ h.1
  let CL : ℝ := C + (m / 2) * C
  have hLφ0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → Lφ t x = 0 := fun t ht x hx ↦ by
    dsimp [Lφ]; rw [hφt0 t ht x hx, hφxx0 t ht x hx]; ring
  have hLφb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |Lφ t x| ≤ CL := fun t ht x ↦
    (abs_add_le _ _).trans (add_le_add (hφtb t ht x) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
      exact mul_le_mul_of_nonneg_left (hφxxb t ht x) (by positivity)))
  have hFk_sm (τ : ℝ) : AEStronglyMeasurable (Fk τ) volume :=
    (hFk_m.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hK_bd {c dt x τ : ℝ} (hdt : 0 < dt) (hτb : ∀ᵐ y ∂volume, |Fk τ y| ≤ M) :
      ∫ y : ℝ, ‖c * gaussianKernel m dt (x - y) * Fk τ y‖ ≤ |c| * M := by
    refine (integral_mono_ae (((integrable_gaussianKernel_mul hm hdt (hFk_sm τ) hτb x).const_mul c)
        |>.congr (Filter.Eventually.of_forall fun _ ↦ by ring)).norm
      ((integrable_gaussianKernel_sub hm hdt x).const_mul (|c| * M))
      (hτb.mono fun y hy ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (gaussianKernel_nonneg _ _ _)]
        exact (mul_le_mul_of_nonneg_left hy
          (mul_nonneg (abs_nonneg _) (gaussianKernel_nonneg _ _ _))).trans_eq
          (by ring))).trans_eq ?_
    rw [integral_const_mul, integral_gaussianKernel_sub hm hdt x, mul_one]
  have h_fub {α : Type} [MeasurableSpace α] {μα : Measure α} [SFinite μα]
      {g tf xf : α → ℝ} {CG : ℝ} (hCG : 0 ≤ CG) (hgm : AEStronglyMeasurable g μα)
      (htm : Measurable tf) (hxm : Measurable xf)
      (hgi : Integrable
        (fun a ↦ (Icc (-R) R).indicator (fun _ ↦ ν.real univ * (CG * M)) (xf a)) μα)
      (hgb : ∀ a : α, (tf a ∈ Icc (0 : ℝ) T) → |g a| ≤ CG ∧ (R < |xf a| → g a = 0))
      (ht_ae : ∀ᵐ a ∂μα, tf a ∈ Icc (0 : ℝ) T) :
      let K : α × (ℝ × ℝ) → ℝ := fun q ↦
        if q.2.1 < tf q.1 then
          g q.1 * gaussianKernel m (tf q.1 - q.2.1) (xf q.1 - q.2.2) * Fk q.2.1 q.2.2
        else 0
      (∀ a : α, tf a ∈ Icc (0 : ℝ) T → Integrable (fun r ↦ K (a, r)) μν) ∧
        Integrable K (μα.prod μν) := by
    intro K
    have hsl (a : α) (ha : tf a ∈ Icc (0 : ℝ) T) : Integrable (fun r ↦ K (a, r)) μν := by
      have haes : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ K (a, r)) μν :=
        ((((measurable_const (a := g a)).mul ((measurable_gaussianKernel_pair m).comp
          (((measurable_const (a := tf a)).sub measurable_fst).prodMk
            ((measurable_const (a := xf a)).sub measurable_snd)))).mul
          hFk_m.measurable).aestronglyMeasurable.indicator
          (measurableSet_lt measurable_fst (measurable_const (a := tf a)))).congr
          (Filter.Eventually.of_forall fun r ↦ by simp [K, Set.indicator_apply, Function.uncurry])
      refine (integrable_prod_iff haes).mpr ⟨hFk_sl.mono fun τ hτ ↦ ?_,
        (integrable_const (CG * M)).mono' haes.norm.integral_prod_right'
          (hFk_sl.mono fun τ hτb ↦ ?_)⟩
      · by_cases hlt : τ < tf a
        · simpa only [K, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mul_assoc] using
            (integrable_gaussianKernel_mul hm (sub_pos.mpr hlt) (hFk_sm τ) hτ (xf a)).const_mul _
        · simp [K, hlt]
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hlt : τ < tf a
        · simp_rw [K, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          exact (hK_bd (sub_pos.mpr hlt) hτb).trans (mul_le_mul_of_nonneg_right (hgb a ha).1 hM0)
        · dsimp only [K]; simp only [hlt, ↓reduceIte, norm_zero, integral_zero]; positivity
    refine ⟨hsl, ?_⟩
    have hae : AEStronglyMeasurable K (μα.prod μν) :=
      (((hgm.comp_fst.mul (((measurable_gaussianKernel_pair m).comp
        (((htm.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
          ((hxm.comp measurable_fst).sub
            (measurable_snd.comp measurable_snd)))).aestronglyMeasurable)).mul
        hFk_m.aestronglyMeasurable.comp_snd).indicator
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (htm.comp measurable_fst))).congr
        (Filter.Eventually.of_forall fun q ↦ by simp [K, Set.indicator_apply, Function.uncurry])
    refine (integrable_prod_iff hae).mpr ⟨ht_ae.mono hsl,
      hgi.mono' hae.norm.integral_prod_right' (ht_ae.mono fun a ha ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hxr : R < |xf a|
    · have hz : ∀ r : ℝ × ℝ, ‖K (a, r)‖ = 0 := fun r ↦ by
        dsimp [K]; split_ifs <;> simp [(hgb a ha).2 hxr]
      simp_rw [hz, integral_zero]; exact indicator_nonneg (fun _ _ ↦ by positivity) (xf a)
    · push Not at hxr; dsimp only [μν]
      rw [indicator_of_mem (abs_le.mp hxr), integral_prod _ (hsl a ha).norm]
      refine (integral_mono_ae (hsl a ha).norm.integral_prod_left
        (integrable_const (CG * M)) (hFk_sl.mono fun τ hτb ↦ ?_)).trans_eq (by simp [smul_eq_mul])
      by_cases hlt : τ < tf a
      · simp_rw [K, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact (hK_bd (sub_pos.mpr hlt) hτb).trans (mul_le_mul_of_nonneg_right (hgb a ha).1 hM0)
      · dsimp only [K]; simp only [hlt, ↓reduceIte, norm_zero, integral_zero]; positivity
  have hsub_slab : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have hL_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Lφ p.1 p.2) μs := by
    rw [hμs_eq]; exact ((hφ.continuousOn_deriv_time.add
      (hφ.continuousOn_deriv2_space.const_smul (m / 2))).mono hsub_slab).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨hH4_slice, hH4_fub⟩ := h_fub (μα := μs) (g := fun p ↦ Lφ p.1 p.2)
    (tf := Prod.fst) (xf := Prod.snd) (CG := CL) (by positivity) hL_m measurable_fst measurable_snd
    (((integrableOn_const (C := ν.real univ * (CL * M)) (s := Icc (-R) R)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).comp_snd
      (volume.restrict (Icc 0 T)))
    (fun p hp ↦ ⟨hLφb p.1 hp p.2, hLφ0 p.1 hp p.2⟩) hmem
  obtain ⟨hK_T_sl, hK_T_fub⟩ := h_fub (μα := volume) (g := φ T) (tf := fun _ ↦ T) (xf := id)
    (CG := C) hC.le (hφ.contDiff_space T hT.le).continuous.aestronglyMeasurable
    measurable_const measurable_id
    ((integrableOn_const (C := ν.real univ * (C * M)) (s := Icc (-R) R)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun x _ ↦ ⟨hφb T ⟨hT.le, le_rfl⟩ x, hφ0 T ⟨hT.le, le_rfl⟩ x⟩)
    (Filter.Eventually.of_forall fun _ ↦ ⟨hT.le, le_rfl⟩)
  let H4 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    if q.2.1 < q.1.1 then Lφ q.1.1 q.1.2 * gaussianKernel m (q.1.1 - q.2.1) (q.1.2 - q.2.2) *
      Fk q.2.1 q.2.2 else 0
  have hν_lt : ∀ᵐ r : ℝ × ℝ ∂μν, r.1 < T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_fst measurable_const)).mpr
      (hν.mono fun _ hτ ↦ Filter.Eventually.of_forall fun _ ↦ hτ.2)
  have hT4_slice (x : ℝ) : Integrable (fun r : ℝ × ℝ ↦
      φ T x * gaussianKernel m (T - r.1) (x - r.2) * Fk r.1 r.2) μν :=
    (hK_T_sl x ⟨hT.le, le_rfl⟩).congr (hν_lt.mono fun r hr ↦ by simp [hr])
  have hT4_fub : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
      φ T q.1 * gaussianKernel m (T - q.2.1) (q.1 - q.2.2) * Fk q.2.1 q.2.2) (volume.prod μν) :=
    hK_T_fub.congr ((Measure.ae_prod_iff_ae_ae
      (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)).mpr
      (Filter.Eventually.of_forall fun _ ↦ hν_lt) |>.mono fun q (hq : q.2.1 < T) ↦ by simp [hq])
  have hH4_in (p : ℝ × ℝ) (hp : p.1 ∈ Icc (0 : ℝ) T) :
      (∫ r : ℝ × ℝ, H4 (p, r) ∂μν) = Lφ p.1 p.2 *
        ∫ τ in Iio p.1, (∫ y : ℝ, gaussianKernel m (p.1 - τ) (p.2 - y) * Fk τ y) ∂ν := by
    dsimp only [μν]; rw [integral_prod _ (hH4_slice p hp), ← integral_const_mul,
      ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    by_cases hlt : τ < p.1
    · rw [indicator_of_mem hlt]
      dsimp only [H4]
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    · rw [indicator_of_notMem hlt]
      dsimp only [H4]
      simp [hlt]
  have hT4_in (x : ℝ) :
      (∫ r : ℝ × ℝ, φ T x * gaussianKernel m (T - r.1) (x - r.2) * Fk r.1 r.2 ∂μν) =
        φ T x * ∫ τ, (∫ y : ℝ, gaussianKernel m (T - τ) (x - y) * Fk τ y) ∂ν := by
    dsimp only [μν]; rw [integral_prod _ (hT4_slice x), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  refine ⟨hH4_fub.integral_prod_left.congr (hmem.mono hH4_in),
    hT4_fub.integral_prod_left.congr (Filter.Eventually.of_forall hT4_in), ?_⟩
  have hT4_right : Integrable (fun r : ℝ × ℝ ↦
      Fk r.1 r.2 * ∫ x : ℝ, gaussianKernel m (T - r.1) (x - r.2) * φ T x) μν :=
    hT4_fub.integral_prod_right.congr (Filter.Eventually.of_forall fun r ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  have hFφ_int : Integrable (fun r : ℝ × ℝ ↦ φ r.1 r.2 * Fk r.1 r.2) μν := by
    have hm_sub : ∀ᵐ r : ℝ × ℝ ∂μν, r ∈ Ici (0 : ℝ) ×ˢ univ :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ici.prod MeasurableSet.univ)).mpr
        (hν.mono fun _ hτ ↦ Filter.Eventually.of_forall fun _ ↦ ⟨hτ.1, trivial⟩)
    have hφc : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ φ r.1 r.2) μν :=
      ((hφ.continuousOn.comp_continuous
        ((continuous_id.max (continuous_const (y := (0 : ℝ)))).comp continuous_fst |>.prodMk
          continuous_snd)
        fun _ ↦ ⟨le_max_right _ _, trivial⟩).aestronglyMeasurable).congr
        (hm_sub.mono fun r hr ↦ by simp [Function.uncurry, max_eq_left hr.1])
    refine (((integrableOn_const (C := C * M) (s := Icc (-R) R)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).comp_snd ν).mono'
      (hφc.mul hFk_m.aestronglyMeasurable) ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae ((measurableSet_Ico.preimage measurable_fst).inter
      (measurableSet_le hFk_m.norm.measurable measurable_const))).mpr
      (hν.mp (hFk_sl.mono fun _ h1 h2 ↦ h1.mono fun _ hy ↦ ⟨h2, hy⟩))] with r ⟨hr, hFr⟩
    by_cases hxr : R < |r.2|
    · rw [hφ0 r.1 ⟨hr.1, hr.2.le⟩ r.2 hxr, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) r.2
    · push Not at hxr; rw [indicator_of_mem (abs_le.mp hxr), Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφb r.1 ⟨hr.1, hr.2.le⟩ r.2) hFr (abs_nonneg _) hC.le
  have hlhs : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x *
        ∫ τ in Iio t, (∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * Fk τ y) ∂ν) =
      ∫ p : ℝ × ℝ, (∫ r : ℝ × ℝ, H4 (p, r) ∂μν) ∂μs := by
    rw [integral_prod _ hH4_fub.integral_prod_left]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hH4_in (t, x) ht).symm))
  have hswap : (∫ p : ℝ × ℝ, (∫ r : ℝ × ℝ, H4 (p, r) ∂μν) ∂μs) =
      ∫ τ, (∫ y : ℝ, Fk τ y *
        ((∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) - φ τ y)) ∂ν := by
    rw [integral_integral_swap hH4_fub, integral_prod _ hH4_fub.integral_prod_right]
    refine integral_congr_ae (hν.mp ((Measure.ae_ae_of_ae_prod
      ((integrable_prod_iff' hH4_fub.aestronglyMeasurable).mp hH4_fub).1).mono fun τ hτy hτ ↦ ?_))
    refine integral_congr_ae (hτy.mono fun y hy ↦ ?_)
    dsimp only [μs] at hy ⊢
    have hibp : ∫ t in Ioc τ T, ∫ x : ℝ, gaussianKernel m (t - τ) (x - y) * Lφ t x =
        (∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) - φ τ y := by
      rw [← integral_Icc_eq_integral_Ioc]
      exact gaussianKernel_ibp_full hm hφ hτ.1 hτ.2 y
    have hind : ∫ t in Icc (0 : ℝ) T, (Ioc τ T).indicator
          (fun t ↦ Fk τ y * ∫ x : ℝ, gaussianKernel m (t - τ) (x - y) * Lφ t x) t =
        Fk τ y * ((∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) - φ τ y) := by
      rw [setIntegral_indicator measurableSet_Ioc,
        (Set.inter_eq_right (s := Icc (0 : ℝ) T) (t := Ioc τ T)).mpr
          (fun _ ht ↦ ⟨hτ.1.trans ht.1.le, ht.2⟩),
        integral_const_mul, hibp]
    rw [integral_prod _ hy, ← hind]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
    by_cases hlt : τ < t
    · have hmem_t : t ∈ Ioc τ T := ⟨hlt, ht.2⟩
      rw [indicator_of_mem hmem_t]
      dsimp only [H4]
      simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    · have hnmem_t : t ∉ Ioc τ T := fun h ↦ hlt h.1
      rw [indicator_of_notMem hnmem_t]
      dsimp only [H4]
      simp [hlt]
  have hT4_eq : (∫ τ, (∫ y : ℝ, Fk τ y *
        ∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) ∂ν) =
      ∫ x : ℝ, φ T x * ∫ τ, (∫ y : ℝ, gaussianKernel m (T - τ) (x - y) * Fk τ y) ∂ν := by
    rw [show (∫ τ, (∫ y : ℝ, Fk τ y * ∫ x : ℝ, gaussianKernel m (T - τ) (x - y) * φ T x) ∂ν) =
        ∫ r : ℝ × ℝ, (∫ x : ℝ, φ T x * gaussianKernel m (T - r.1) (x - r.2) * Fk r.1 r.2) ∂μν by
      dsimp only [μν]; rw [integral_prod _ hT4_fub.integral_prod_right]
      exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))),
      ← integral_integral_swap hT4_fub]
    exact integral_congr_ae (Filter.Eventually.of_forall hT4_in)
  dsimp only [μν] at hT4_right hFφ_int
  have hsub_int : Integrable (fun r : ℝ × ℝ ↦
      Fk r.1 r.2 * (∫ x : ℝ, gaussianKernel m (T - r.1) (x - r.2) * φ T x) -
        φ r.1 r.2 * Fk r.1 r.2) (ν.prod volume) := hT4_right.sub hFφ_int
  rw [hlhs, hswap, ← hT4_eq, ← integral_prod _ hT4_right, ← integral_prod _ hFφ_int,
    ← integral_sub hT4_right hFφ_int, integral_prod _ hsub_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun _ ↦ by ring))

/-- Every non-negative mild solution that satisfies the initial condition almost everywhere, is
essentially bounded on $[0, T] \times \mathbb{R}$ for every $T > 0$, and satisfies the Duhamel
identity at every $T > 0$ for almost every $x \in \mathbb{R}$ is a distributional weak solution
(`\label{Paper02_lem_equiv_mild_weak_sol}`). -/
theorem isWeakSolution_of_isMildSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hu_nn : ∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (u t x))
    (hu_mild : IsMildSolution m s qPos qNeg μ f u)
    (h_init : ∀ᵐ x ∂volume, u 0 x = f x)
    (h_bdd : ∀ T > 0, MemLp (Function.uncurry u) ⊤ (volume.restrict (Icc 0 T ×ˢ univ)))
    (h_slice : ∀ T > 0, ∀ᵐ x ∂volume,
      IntegrableOn (fun t : ℝ ↦
        heatSemigroup m (T - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) x) (Icc 0 T) volume ∧
      u T x = heatSemigroup m T f x +
        ∫ t in Icc (0 : ℝ) T,
          heatSemigroup m (T - t) (fun y ↦ reactionTerm s qPos qNeg μ (u t y)) x) :
    IsWeakSolution m s qPos qNeg μ f u := by
  let F : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦ reactionTerm s qPos qNeg μ (u t x)
  have hF_meas : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_reactionTerm_comp hs hu_mild.stronglyMeasurable
  have hF_bdd : ∀ T > 0, MemLp (Function.uncurry F) ⊤ (volume.restrict (Icc 0 T ×ˢ univ)) :=
    fun T hT ↦ memLp_top_reactionTerm_comp hs hq hμ hu_mild.stronglyMeasurable
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦
        hu_nn p.1 hp.1.1 p.2) (h_bdd T hT)
  have h_loc {W : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hWm : StronglyMeasurable (Function.uncurry W))
      (hWb : ∀ T > 0, MemLp (Function.uncurry W) ⊤ (volume.restrict (Icc 0 T ×ˢ univ)))
      (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKsub : K ⊆ Ici (0 : ℝ) ×ˢ univ) :
      IntegrableOn (Function.uncurry W) K volume := by
    obtain ⟨T₀, hT₀⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp
      (hK.image continuous_fst).isBounded
    let T : ℝ := max T₀ 0 + 1
    have hsub : K ⊆ Icc 0 T ×ˢ univ := fun p hp ↦ by
      have h1 := hT₀ ⟨p, hp, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      exact ⟨⟨(hKsub hp).1, by linarith [(abs_le.mp h1).2, le_max_left T₀ 0]⟩, trivial⟩
    have hae := ae_restrict_of_ae_restrict_of_subset hsub
      (ae_norm_le_eLpNorm_toReal (hWb T (by positivity)))
    exact (integrableOn_const (C := (eLpNorm (Function.uncurry W) ⊤
      (volume.restrict (Icc 0 T ×ˢ univ))).toReal) hK.measure_lt_top.ne).mono'
      hWm.aestronglyMeasurable hae
  have h_slice_bdd (T : ℝ) (hT : 0 ≤ T) : ∃ B ≥ 0, ∀ᵐ x ∂volume, ‖u T x‖ ≤ B := by
    let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
    rcases hT.eq_or_lt with rfl | hTpos
    · exact ⟨Mf, ENNReal.toReal_nonneg, h_init.mp ((ae_norm_le_eLpNorm_toReal hf.memLp_top).mono
        fun x hfx h0 ↦ by rwa [h0])⟩
    · let MF : ℝ := (eLpNorm (Function.uncurry F) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal
      refine ⟨Mf + T * MF, add_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hTpos.le ENNReal.toReal_nonneg), ?_⟩
      filter_upwards [h_slice T hTpos] with x ⟨_, hx⟩
      rw [hx]
      have h2 : ‖∫ t in Icc (0 : ℝ) T, heatSemigroup m (T - t) (F t) x‖ ≤ T * MF := by
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := MF) measure_Icc_lt_top.ne) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_slab_slice_norm_le hF_meas (hF_bdd T hTpos),
            ae_restrict_of_ae (Measure.ae_ne volume T)] with τ hτ hτM hne
          exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hτM x
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hTpos.le]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_heatSemigroup_le hm hTpos (ae_norm_le_eLpNorm_toReal hf.memLp_top) x) h2)
  refine ⟨hu_mild.stronglyMeasurable, h_loc hu_mild.stronglyMeasurable h_bdd, h_init,
    fun T hT K hK ↦ by
      obtain ⟨B, _, hB⟩ := h_slice_bdd T hT
      exact (integrableOn_const (C := B) hK.measure_lt_top.ne).mono'
        (hu_mild.stronglyMeasurable.comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_restrict_of_ae hB),
    h_loc hF_meas hF_bdd, ?_⟩
  intro φ hφ T hT
  have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨measure_Icc_lt_top⟩
  obtain ⟨R, _, C, hC, hφ0, hφt0, hφxx0, hφb, hφtb, hφxxb⟩ := parabolicTestFunction_bounds hφ T
  let μs : Measure (ℝ × ℝ) := (volume.restrict (Icc 0 T)).prod volume
  have hμs_eq : μs = volume.restrict (Icc (0 : ℝ) T ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_sl := ae_slab_slice_norm_le hu_mild.stronglyMeasurable (h_bdd T hT)
  have hF_sl := ae_slab_slice_norm_le hF_meas (hF_bdd T hT)
  have hf_ae := ae_norm_le_eLpNorm_toReal hf.memLp_top
  have h_int_slice {w : ℝ → ℓ¹(ℕ, ℝ)} {g : ℝ → ℝ} {B : ℝ} (hwm : StronglyMeasurable w)
      (hwb : ∀ᵐ x ∂volume, ‖w x‖ ≤ B) (hgc : Continuous g)
      (hg0 : ∀ x : ℝ, R < |x| → g x = 0) (hgb : ∀ x : ℝ, |g x| ≤ C) (hB : 0 ≤ B) :
      Integrable (fun x : ℝ ↦ g x • w x) volume :=
    ((integrableOn_const (C := C * B) (s := Icc (-R) R)
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).mono'
      (hgc.aestronglyMeasurable.smul hwm.aestronglyMeasurable) (hwb.mono fun x hx ↦ by
        by_cases hxr : R < |x|
        · rw [hg0 x hxr, zero_smul, norm_zero]; exact indicator_nonneg (fun _ _ ↦ by positivity) x
        · push Not at hxr; rw [indicator_of_mem (abs_le.mp hxr), norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hgb x) hx (norm_nonneg _) hC.le)
  have hsub_slab : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have h_int_prod {W : ℝ → ℝ → ℓ¹(ℕ, ℝ)} {G : ℝ → ℝ → ℝ} {MW CG : ℝ}
      (hWm : StronglyMeasurable (Function.uncurry W))
      (hWb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ᵐ x ∂volume, ‖W t x‖ ≤ MW)
      (hGc : ContinuousOn (Function.uncurry G) (Ici (0 : ℝ) ×ˢ univ))
      (hG0 : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, R < |x| → G t x = 0)
      (hGb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |G t x| ≤ CG) (hCG : 0 ≤ CG) (hMW : 0 ≤ MW) :
      IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, G t x • W t x) (Icc 0 T) volume ∧
        ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Integrable (fun x : ℝ ↦ G t x • W t x) volume := by
    have hGm : AEStronglyMeasurable (Function.uncurry G) μs := by
      rw [hμs_eq]; exact (hGc.mono hsub_slab).aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)
    have hprod : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2 • W p.1 p.2) μs := by
      refine (((integrableOn_const (C := CG * MW) (s := Icc (-R) R)
        measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).comp_snd
        (volume.restrict (Icc 0 T))).mono' (hGm.smul hWm.aestronglyMeasurable) ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂μs, p.1 ∈ Icc (0 : ℝ) T := by
        rw [hμs_eq]; exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
          fun _ hp ↦ hp.1
      filter_upwards [hmem, (Measure.ae_prod_iff_ae_ae
        (measurableSet_le hWm.norm.measurable measurable_const)).mpr hWb] with p hp hWp
      by_cases hxr : R < |p.2|
      · rw [hG0 p.1 hp p.2 hxr, zero_smul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) p.2
      · push Not at hxr; rw [indicator_of_mem (abs_le.mp hxr), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hGb p.1 hp p.2) hWp (norm_nonneg _) hCG
    exact ⟨hprod.integral_prod_left, ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1⟩
  obtain ⟨BT, hBT0, hBT⟩ := h_slice_bdd T hT.le
  obtain ⟨B0, hB00, hB0⟩ := h_slice_bdd 0 le_rfl
  have hu_sm (t : ℝ) : StronglyMeasurable (u t) :=
    hu_mild.stronglyMeasurable.comp_measurable
      ((measurable_const (a := t)).prodMk measurable_id)
  have hi_dt := h_int_prod (G := fun t x ↦ derivWithin (fun r ↦ φ r x) (Ici 0) t)
    hu_mild.stronglyMeasurable hu_sl hφ.continuousOn_deriv_time hφt0 hφtb hC.le
    ENNReal.toReal_nonneg
  have hi_dx := h_int_prod (G := fun t x ↦ (m / 2) * deriv (deriv (φ t)) x)
    hu_mild.stronglyMeasurable hu_sl (hφ.continuousOn_deriv2_space.const_smul (m / 2))
    (fun t ht x hx ↦ by rw [hφxx0 t ht x hx, mul_zero])
    (fun t ht x ↦ by
      rw [abs_mul, abs_of_pos (by positivity : 0 < m / 2)]
      exact mul_le_mul_of_nonneg_left (hφxxb t ht x) (by positivity))
    (by positivity) ENNReal.toReal_nonneg
  have hi_F := h_int_prod (G := φ) hF_meas hF_sl hφ.continuousOn hφ0 hφb hC.le ENNReal.toReal_nonneg
  rw [isWeakSolution_distributional_iff_coord
    (h_int_slice (hu_sm T) hBT (hφ.contDiff_space T hT.le).continuous (hφ0 T ⟨hT.le, le_rfl⟩)
      (hφb T ⟨hT.le, le_rfl⟩) hBT0)
    (h_int_slice (hu_sm 0) hB0 (hφ.contDiff_space 0 le_rfl).continuous (hφ0 0 ⟨le_rfl, hT.le⟩)
      (hφb 0 ⟨le_rfl, hT.le⟩) hB00)
    hi_dt.1 hi_dt.2 hi_dx.1 hi_dx.2 hi_F.1 hi_F.2]
  intro k
  let Lφ : ℝ → ℝ → ℝ := fun t x ↦
    derivWithin (fun r ↦ φ r x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x
  have hfk_sm : StronglyMeasurable (Function.uncurry fun (_ : ℝ) (y : ℝ) ↦ f y k) :=
    ((stronglyMeasurable_lp_one_iff.mp hf.stronglyMeasurable k).comp
      measurable_snd).stronglyMeasurable
  have hFk_m : StronglyMeasurable (Function.uncurry fun t y ↦ F t y k) :=
    (stronglyMeasurable_lp_one_iff.mp hF_meas k).stronglyMeasurable
  obtain ⟨hA_raw, hT_raw, h_hom_raw⟩ := weak_kernel_ibp_fubini hm hT hC ENNReal.toReal_nonneg hφ
    hφ0 hφt0 hφxx0 hφb hφtb hφxxb (ν := Measure.dirac 0)
    ((ae_dirac_iff measurableSet_Ico).mpr ⟨le_rfl, hT⟩) hfk_sm
    (Filter.Eventually.of_forall fun _ ↦
      hf_ae.mono fun y hy ↦ (abs_apply_le_norm_lp_one (f y) k).trans hy)
  obtain ⟨hH4_raw, hT4_int, h_duh_raw⟩ := weak_kernel_ibp_fubini hm hT hC ENNReal.toReal_nonneg hφ
    hφ0 hφt0 hφxx0 hφb hφtb hφxxb (ν := volume.restrict (Icc 0 T))
    ((ae_restrict_mem measurableSet_Icc).mp ((ae_restrict_of_ae (Measure.ae_ne volume T)).mono
      fun τ hne hτ ↦ ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩)) hFk_m
    (hF_sl.mono fun _ hτ ↦ hτ.mono fun y hy ↦ (abs_apply_le_norm_lp_one _ k).trans hy)
  simp only [integral_dirac, sub_zero] at hT_raw h_hom_raw
  have h_dirac_pos {t x : ℝ} (ht : 0 < t) :
      (∫ τ in Iio t, (∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * f y k) ∂Measure.dirac 0) =
        ∫ y : ℝ, gaussianKernel m t (x - y) * f y k := by
    classical
    rw [setIntegral_dirac, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mpr ht) h, sub_zero]
  have h_slab_Iio {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      (∫ τ in Iio t, (∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k)
        ∂volume.restrict (Icc 0 T)) =
        ∫ τ in Icc (0 : ℝ) t, ∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k := by
    rw [Measure.restrict_restrict measurableSet_Iio,
      show Iio t ∩ Icc (0 : ℝ) T = Ico 0 t by
        ext τ; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc]
  have hmem_pos : ∀ᵐ p : ℝ × ℝ ∂μs, p.1 ∈ Icc (0 : ℝ) T ∧ 0 < p.1 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.inter measurableSet_Ioi).preimage
      measurable_fst)).mpr ((ae_restrict_mem measurableSet_Icc).mp
      ((ae_restrict_of_ae (Measure.ae_ne volume 0)).mono fun t hne ht ↦
        Filter.Eventually.of_forall fun _ ↦ ⟨ht, lt_of_le_of_ne ht.1 hne.symm⟩))
  have hA_int : Integrable (fun p : ℝ × ℝ ↦
      Lφ p.1 p.2 * ∫ y : ℝ, gaussianKernel m p.1 (p.2 - y) * f y k) μs :=
    hA_raw.congr (hmem_pos.mono fun p ⟨_, hp⟩ ↦
      congr_arg (Lφ p.1 p.2 * ·) (h_dirac_pos hp))
  have hH4_int : Integrable (fun p : ℝ × ℝ ↦
      Lφ p.1 p.2 * ∫ τ in Icc (0 : ℝ) p.1,
        ∫ y : ℝ, gaussianKernel m (p.1 - τ) (p.2 - y) * F τ y k) μs :=
    hH4_raw.congr (hmem_pos.mono fun p ⟨hp, _⟩ ↦
      congr_arg (Lφ p.1 p.2 * ·) (h_slab_Iio hp))
  have h_homog : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ,
        Lφ t x * ∫ y : ℝ, gaussianKernel m t (x - y) * f y k) =
      (∫ x : ℝ, φ T x * ∫ y : ℝ, gaussianKernel m T (x - y) * f y k) -
        ∫ y : ℝ, φ 0 y * f y k := by
    rw [← h_hom_raw]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with t ht hne
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congr_arg (Lφ t x * ·) (h_dirac_pos (x := x) (lt_of_le_of_ne ht.1 hne.symm)).symm)
  have h_duh : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x *
        ∫ τ in Icc (0 : ℝ) t, ∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k) =
      (∫ x : ℝ, φ T x * ∫ τ in Icc (0 : ℝ) T, ∫ y : ℝ,
        gaussianKernel m (T - τ) (x - y) * F τ y k) -
        ∫ τ in Icc (0 : ℝ) T, ∫ y : ℝ, φ τ y * F τ y k := by
    rw [← h_duh_raw]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congr_arg (Lφ t x * ·) (h_slab_Iio (x := x) ht).symm))
  have h_coord_int {α : Type} [MeasurableSpace α] {ν : Measure α} {g : α → ℓ¹(ℕ, ℝ)}
      (hg : Integrable g ν) : Integrable (fun x ↦ g x k) ν := by
    have hm_c : AEStronglyMeasurable (fun x ↦ g x k) ν :=
      (stronglyMeasurable_lp_one_iff.mp hg.aestronglyMeasurable.stronglyMeasurable_mk
        k).aestronglyMeasurable.congr
        (hg.aestronglyMeasurable.ae_eq_mk.symm.mono fun _ hx ↦
          congr_arg (fun v : ℓ¹(ℕ, ℝ) ↦ v k) hx)
    exact hg.norm.mono' hm_c (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_apply_le_norm_lp_one (g x) k)
  have hL_sum :
      (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k) +
        (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, ((m / 2) * deriv (deriv (φ t)) x) * u t x k) =
        ∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x * u t x k := by
    have h1 : Integrable (fun t : ℝ ↦
        ∫ x : ℝ, derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k) (volume.restrict (Icc 0 T)) :=
      (h_coord_int hi_dt.1).congr (hi_dt.2.mono fun t ht ↦ integral_lp_one_apply ht k)
    have h2 : Integrable (fun t : ℝ ↦
        ∫ x : ℝ, ((m / 2) * deriv (deriv (φ t)) x) * u t x k) (volume.restrict (Icc 0 T)) :=
      (h_coord_int hi_dx.1).congr (hi_dx.2.mono fun t ht ↦ integral_lp_one_apply ht k)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (hi_dt.2.mp (hi_dx.2.mono fun t h2x h1x ↦ ?_))
    have h1x' : Integrable (fun x : ℝ ↦
        derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k) volume := h_coord_int h1x
    have h2x' : Integrable (fun x : ℝ ↦
        ((m / 2) * deriv (deriv (φ t)) x) * u t x k) volume := h_coord_int h2x
    change (∫ x : ℝ, derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k) +
        (∫ x : ℝ, ((m / 2) * deriv (deriv (φ t)) x) * u t x k) =
      ∫ x : ℝ, Lφ t x * u t x k
    rw [← integral_add h1x' h2x']
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change derivWithin (fun τ ↦ φ τ x) (Ici 0) t * u t x k +
          ((m / 2) * deriv (deriv (φ t)) x) * u t x k =
        (derivWithin (fun τ ↦ φ τ x) (Ici 0) t + (m / 2) * deriv (deriv (φ t)) x) * u t x k
      ring)
  have h_mild_coord {t x : ℝ} (ht : 0 < t)
      (hdu : IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (t - τ) (F τ) x) (Icc 0 t) volume ∧
        u t x = heatSemigroup m t f x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (F τ) x)
      (htT : t ≤ T) :
      u t x k = (∫ y : ℝ, gaussianKernel m t (x - y) * f y k) +
        ∫ τ in Icc (0 : ℝ) t, ∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k := by
    rw [hdu.2, lp.coeFn_add, Pi.add_apply,
      heatSemigroup_apply_of_integrable
        (fun h ↦ integrable_gaussianKernel_smul hm h hf.stronglyMeasurable.aestronglyMeasurable
          hf_ae x) k,
      heatSemigroupReal_of_pos ht, integral_lp_one_apply hdu.1 k]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htT) hF_sl,
      ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hτM hne
    have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
    rw [heatSemigroup_apply_of_integrable (fun h ↦ integrable_gaussianKernel_smul hm h (v := F τ)
      (hF_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hτM x) k, heatSemigroupReal_of_pos hpos]
  have hu_T_eq : (∫ x : ℝ, φ T x * u T x k) =
      (∫ x : ℝ, φ T x * ∫ y : ℝ, gaussianKernel m T (x - y) * f y k) +
        ∫ x : ℝ, φ T x * ∫ τ in Icc (0 : ℝ) T, ∫ y : ℝ,
          gaussianKernel m (T - τ) (x - y) * F τ y k := by
    rw [← integral_add hT_raw hT4_int]
    exact integral_congr_ae ((h_slice T hT).mono fun x hx ↦ by
      change φ T x * u T x k =
        φ T x * (∫ y : ℝ, gaussianKernel m T (x - y) * f y k) +
          φ T x * ∫ τ in Icc (0 : ℝ) T, ∫ y : ℝ, gaussianKernel m (T - τ) (x - y) * F τ y k
      rw [h_mild_coord hT hx le_rfl]
      ring)
  have hu_0_eq : (∫ x : ℝ, φ 0 x * u 0 x k) = ∫ y : ℝ, φ 0 y * f y k :=
    integral_congr_ae (h_init.mono fun x hx ↦ by
      change φ 0 x * u 0 x k = φ 0 x * f x k
      rw [hx])
  have hu_L_eq : (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x * u t x k) =
      (∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x * ∫ y : ℝ, gaussianKernel m t (x - y) * f y k) +
        ∫ t in Icc (0 : ℝ) T, ∫ x : ℝ, Lφ t x *
          ∫ τ in Icc (0 : ℝ) t, ∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k := by
    have hsub : ∀ᵐ p : ℝ × ℝ ∂μs,
        IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (p.1 - τ) (F τ) p.2) (Icc 0 p.1) volume ∧
        u p.1 p.2 = heatSemigroup m p.1 f p.2 +
          ∫ τ in Icc (0 : ℝ) p.1, heatSemigroup m (p.1 - τ) (F τ) p.2 := by
      rw [hμs_eq]; exact ae_restrict_of_ae_restrict_of_subset hsub_slab hu_mild.duhamel_ae
    dsimp only [μs] at hA_int hH4_int ⊢
    have hsum_int : Integrable (fun p : ℝ × ℝ ↦
        Lφ p.1 p.2 * (∫ y : ℝ, gaussianKernel m p.1 (p.2 - y) * f y k) +
          Lφ p.1 p.2 * ∫ τ in Icc (0 : ℝ) p.1,
            ∫ y : ℝ, gaussianKernel m (p.1 - τ) (p.2 - y) * F τ y k)
        ((volume.restrict (Icc 0 T)).prod volume) := hA_int.add hH4_int
    rw [← integral_prod _ hA_int, ← integral_prod _ hH4_int, ← integral_add hA_int hH4_int,
      integral_prod _ hsum_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0), Measure.ae_ae_of_ae_prod hsub] with t ht hne hx
    exact integral_congr_ae (hx.mono fun x hdu ↦ by
      change Lφ t x * u t x k =
        Lφ t x * (∫ y : ℝ, gaussianKernel m t (x - y) * f y k) +
          Lφ t x * ∫ τ in Icc (0 : ℝ) t, ∫ y : ℝ, gaussianKernel m (t - τ) (x - y) * F τ y k
      rw [h_mild_coord (lt_of_le_of_ne ht.1 hne.symm) hdu ht.2]
      ring)
  linarith [hL_sum, h_homog, h_duh, hu_T_eq, hu_0_eq, hu_L_eq]

end Papers.arxiv_2607_12864
