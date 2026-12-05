module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.FlowErgodicOpt
public import Papers.arxiv_2608_02933.Nonautonomous
public import Papers.arxiv_2608_02933.ScalarOneSided

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hyperbolicity, Time-Averaging, Block Comparison, and Local-vs-Global Intensity

Distinction between local hyperbolic persistence, classical Krylov–Bogoliubov–Mitropolsky (UKBM)
time-averaging, and global controlled basin intensity (`arXiv:2608.02933v1`), proved under standard
Lean axioms:

1. **Exponentially attracting graphs, trapping tubes, and local hyperbolicity vs global intensity**:
   `IsUniformlyExpAttractingGraph` and its implication of `IsUniformlyAttractingGraph`, the one-way
   robust trapping-tube lower bound on `naIntensity`, and the explicit scalar barrier family
   `hyperbolicBarrierField η` showing fixed linearized rate `-1` (and uniform exponential rate
   `1 / 2` on `(-∞, η / 2)`) while global intensity `η / 4` tends to `0` as `η → 0⁺`.
2. **UKBM time-averaging, gauge limit, and unique-ergodicity spatial integral**: `HasUKBMAverage`,
   `ukbmGauge` convergence as `ε → 0⁺`, continuous-time uniform ergodic convergence from
   `Dynamics.flowInvariantProbSet θ = {ν}`, and the finite-net Lipschitz spatial integral UKBM
   theorem on compact sets in finite dimensions.
3. **Conditional fixed-block comparison under averaging**: fiberwise discrete block intensity
   `naDiscreteBlockIntensity`, finiteness on nontrivial normed spaces, Lipschitz/defect bound
   `|μ₁ - μ₂| ≤ Δ_h + M_h * η` pivoting through `Φ₁` without Lipschitz assumptions on `Φ₂`, and
   specializations to constant averaged graphs and fixed seed graphs.
4. **Local agreement vs global intensity**: disproof of simultaneous `f₁(x) = -x` on `[-1, 1]`,
   `b₁ > 1`, and `max_{[0, b₁]} (-f₁) = 1` for any function differentiable at `1`, paired with
   smooth (`ContDiff ℝ (⊤ : ℕ∞)`) forward-complete constructions for both shrunk neighborhoods
   `[-θ, θ]` (`0 < θ < 1`, intensities `1` and `M > 1`) and the exact unit neighborhood `[-1, 1]`
   (intensities `1 < M₁ < M₂`).

## Main declarations

* `Papers.«arxiv-2608.02933».IsUniformlyExpAttractingGraph`,
  `Papers.«arxiv-2608.02933».IsUniformlyExpAttractingGraph.isUniformlyAttractingGraph`,
  `Papers.«arxiv-2608.02933».le_naIntensity_of_trappingTube`,
  `Papers.«arxiv-2608.02933».hyperbolicBarrierField`,
  `Papers.«arxiv-2608.02933».continuousIntensity_hyperbolicBarrierField`,
  `Papers.«arxiv-2608.02933».tendsto_continuousIntensity_hyperbolicBarrierField`
* `Papers.«arxiv-2608.02933».HasUKBMAverage`, `Papers.«arxiv-2608.02933».ukbmGauge`,
  `Papers.«arxiv-2608.02933».tendsto_ukbmGauge_nhdsGT_zero`,
  `Papers.«arxiv-2608.02933».uniform_tendsto_birkhoffAvg_of_uniqueErgodic`,
  `Papers.«arxiv-2608.02933».hasUKBMAverage_of_uniqueErgodic`
* `Papers.«arxiv-2608.02933».naDiscreteMapReachable`,
  `Papers.«arxiv-2608.02933».naDiscreteBlockIntensity`,
  `Papers.«arxiv-2608.02933».abs_naDiscreteBlockIntensity_sub_le`,
  `Papers.«arxiv-2608.02933».abs_naDiscreteBlockIntensity_averaged_sub_le`,
  `Papers.«arxiv-2608.02933».abs_naDiscreteBlockIntensity_same_graph_sub_le`
* `Papers.«arxiv-2608.02933».not_max_neg_eq_one_of_differentiableAt_one`,
  `Papers.«arxiv-2608.02933».localAgreementField`,
  `Papers.«arxiv-2608.02933».exists_smooth_local_agreement_intensity_one_and_M`,
  `Papers.«arxiv-2608.02933».exists_smooth_unit_agreement_distinct_intensities`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{subsec:averaging-limitations}`, `\label{prop:hyperbolicity-intensity-distinction}`,
  `\label{eq:slow-nonautonomous-system}`, `\label{eq:averaged-system}`,
  `\label{eq:averaging-map-defect}`, `\label{eq:averaging-graph-defect}`,
  `\label{prop:averaged-block-comparison}`, `\label{eq:averaged-block-intensity-comparison}`,
  `\label{ex:local-agreement-global-intensity}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Right-Escape One-Sided Scalar Attractor and Intensity Helpers -/

section RightEscapeScalar

private lemma forwardFlow_neg_conj {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    forwardFlow (fun z ↦ -f (-z)) t y = -forwardFlow f t (-y) := by
  have hlg : LocallyLipschitz (fun z ↦ -f (-z)) :=
    LocallyLipschitz.neg (hlip.comp LipschitzWith.id.neg.locallyLipschitz)
  refine (eq_forwardFlow_of_isGlobalForwardODESol (γ := fun s ↦ -forwardFlow f s (-y)) hlg
    ⟨by dsimp only; rw [forwardFlow_zero, neg_neg], fun _ _ ↦ trivial, fun s hs ↦ ?_⟩ ht).symm
  dsimp only; rw [neg_neg]
  exact (hasDerivWithinAt_forwardFlow hf (-y) hs).fun_neg

private lemma tendsto_zero_of_mapsTo_Icc {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {x : ℝ} (hx : 0 < x)
    (hmem : ∀ t ≥ 0, forwardFlow f t x ∈ Icc 0 x)
    (hanti : AntitoneOn (fun t ↦ forwardFlow f t x) (Ici 0))
    (hneg : ∀ y ∈ Ioc 0 x, f y < 0) : Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 0) := by
  let S : Set ℝ := (fun t : ℝ ↦ forwardFlow f t x) '' Ici 0
  have hS_ne : S.Nonempty := ⟨forwardFlow f 0 x, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hmem t ht).1⟩
  let L : ℝ := sInf S
  have hL_ge : 0 ≤ L := le_csInf hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact (hmem t ht).1)
  have hL_le_x : L ≤ x := by simpa using csInf_le hS_bdd ⟨0, le_rfl, rfl⟩
  have htend : Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right L hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [csInf_le hS_bdd ⟨t, hT0.trans ht, rfl⟩],
      by linarith [hanti hT0 (hT0.trans ht) ht]⟩
  suffices hL0 : L = 0 from hL0 ▸ htend
  by_contra hL_ne
  have hL_pos : 0 < L := hL_ge.lt_of_ne' hL_ne
  obtain ⟨xMax, hxMax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL_le_x)
    hlip.continuous.continuousOn
  have hc_neg : f xMax < 0 := hneg xMax ⟨hL_pos.trans_le hxMax.1, hxMax.2⟩
  have hp : 0 < -f xMax := neg_pos.mpr hc_neg
  let T₁ : ℝ := x / (-f xMax) + 1
  have hT₁ : 0 < T₁ := by positivity
  have hint : ∫ s in 0..T₁, f (forwardFlow f s x) ≤ T₁ * f xMax := by
    calc ∫ s in 0..T₁, f (forwardFlow f s x) ≤ ∫ _ in 0..T₁, f xMax :=
          intervalIntegral.integral_mono_on hT₁.le
            (((hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf x)).mono
              Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₁.le) intervalIntegrable_const
            fun s hs ↦ hmax ⟨csInf_le hS_bdd ⟨s, hs.1, rfl⟩, (hmem s hs.1).2⟩
      _ = T₁ * f xMax := by simp [smul_eq_mul]
  have hlt0 : x + T₁ * f xMax < 0 := by
    have hmul : T₁ * (-f xMax) = x - f xMax := by
      dsimp [T₁]; rw [add_mul, div_mul_cancel₀ x hp.ne', one_mul, sub_eq_add_neg]
    linarith [show T₁ * (-f xMax) = -(T₁ * f xMax) by ring]
  linarith [forwardFlow_eq_add_intervalIntegral hlip hf hT₁.le x, (hmem T₁ hT₁.le).1]

/-- For a locally Lipschitz forward-complete scalar vector field `f` with attracting equilibrium `0`
and right unstable equilibrium `b > 0` (`f > 0` on `(-∞, 0)` and `f < 0` on `(0, b)`), `{0}` is a
continuous-time attractor with `basin f {0} = Iio b`. -/
theorem isAttractor_zero_and_basin_eq_Iio {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b : ℝ} (hb : 0 < b) (hf0 : f 0 = 0) (hfb : f b = 0)
    (hf_pos_neg : ∀ x < 0, 0 < f x) (hf_neg_pos : ∀ x ∈ Ioo 0 b, f x < 0) :
    IsAttractor f {0} ∧ basin f {0} = Iio b := by
  have hattr_pt : ∀ x < b, Tendsto (fun t ↦ infDist (forwardFlow f t x) {0}) atTop (𝓝 0) := by
    intro x hx
    suffices h0 : Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 0) by
      simpa [infDist_singleton, Real.dist_eq] using h0.abs
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · let g : ℝ → ℝ := fun z ↦ -f (-z)
      have hlg : LocallyLipschitz g :=
        LocallyLipschitz.neg (hlip.comp LipschitzWith.id.neg.locallyLipschitz)
      have hfc_g : IsForwardComplete g := fun y ↦ ⟨fun s ↦ -forwardFlow f s (-y),
        by dsimp only; rw [forwardFlow_zero, neg_neg], fun _ _ ↦ trivial, fun s hs ↦ by
          dsimp only [g]; rw [neg_neg]; exact (hasDerivWithinAt_forwardFlow hf (-y) hs).fun_neg⟩
      have hg0 : g 0 = 0 := by simp [g, hf0]
      have hg_np : ∀ z ≥ 0, g z ≤ 0 := fun z hz ↦
        hz.eq_or_lt.elim (fun h ↦ by rw [← h, hg0])
          (fun h ↦ neg_nonpos.mpr (hf_pos_neg (-z) (neg_lt_zero.mpr h)).le)
      have hg_lim := tendsto_zero_of_mapsTo_Icc hlg hfc_g (neg_pos.mpr hx_neg)
        (fun t ht ↦ ⟨by simpa [hg0, forwardFlow_eq_self_of_apply_eq_zero hlg hg0 t] using
          monotone_forwardFlow hlg hfc_g ht (neg_pos.mpr hx_neg).le,
          forwardFlow_le_of_ge hlg hfc_g hg0 hg_np ht (neg_pos.mpr hx_neg).le⟩)
        (fun s hs t _ hst ↦ by
          dsimp only
          rw [show t = (t - s) + s by ring, forwardFlow_add hlg hfc_g (sub_nonneg.mpr hst) hs]
          exact forwardFlow_le_of_ge hlg hfc_g hg0 hg_np (sub_nonneg.mpr hst)
            (by simpa [forwardFlow_eq_self_of_apply_eq_zero hlg hg0 s] using
              monotone_forwardFlow hlg hfc_g hs (neg_pos.mpr hx_neg).le))
        (fun z hz ↦ neg_lt_zero.mpr (hf_pos_neg (-z) (neg_lt_zero.mpr hz.1)))
      exact (hg_lim.neg.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [forwardFlow_neg_conj hlip hf ht (-x), neg_neg, neg_neg])).trans (by simp)
    · exact tendsto_const_nhds.congr fun t ↦ (forwardFlow_eq_self_of_apply_eq_zero hlip hf0 t).symm
    · have hnp_on : ∀ z ∈ Icc 0 b, f z ≤ 0 := fun z hz ↦
        hz.1.eq_or_lt.elim (fun h ↦ by rw [← h, hf0]) fun h0 ↦
          hz.2.eq_or_lt.elim (fun hb' ↦ by rw [hb', hfb]) (fun hlt ↦ (hf_neg_pos z ⟨h0, hlt⟩).le)
      have hle_self : ∀ {z}, z ∈ Icc 0 b → ∀ t ≥ 0, forwardFlow f t z ≤ z := fun {z} hz t ht ↦ by
        have hint : ∫ s in 0..t, f (forwardFlow f s z) ≤ 0 :=
          (intervalIntegral.integral_mono_on ht
            (((hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf z)).mono
              Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) intervalIntegrable_const
            fun s hs ↦
              hnp_on _ (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hf0 hfb hs.1 hz)).trans_eq
            intervalIntegral.integral_zero
        linarith [forwardFlow_eq_add_intervalIntegral hlip hf ht z]
      exact tendsto_zero_of_mapsTo_Icc hlip hf hx_pos
        (fun t ht ↦ ⟨(mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hf0 hfb ht ⟨hx_pos.le, hx.le⟩).1,
          hle_self ⟨hx_pos.le, hx.le⟩ t ht⟩)
        (fun s hs t _ hst ↦ by
          dsimp only
          rw [show t = (t - s) + s by ring, forwardFlow_add hlip hf (sub_nonneg.mpr hst) hs]
          exact hle_self (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hf0 hfb hs ⟨hx_pos.le, hx.le⟩)
            _ (sub_nonneg.mpr hst))
        (fun y hy ↦ hf_neg_pos y ⟨hy.1, hy.2.trans_lt hx⟩)
  refine ⟨⟨singleton_nonempty 0, isCompact_singleton, fun t _ ↦ by
      rw [image_singleton, forwardFlow_eq_self_of_apply_eq_zero hlip hf0 t],
    Ioo (-1) (b / 2), isOpen_Ioo, singleton_subset_iff.mpr ⟨by norm_num, half_pos hb⟩,
    fun x hx ↦ hattr_pt x (hx.2.trans (half_lt_self hb))⟩, ?_⟩
  ext x; rw [mem_basin_iff, mem_Iio]; refine ⟨fun hx ↦ ?_, hattr_pt x⟩
  by_contra! hge
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (half_pos hb)))
  have hlt := hT (max T 0) (le_max_left _ _)
  have hge_b : b ≤ forwardFlow f (max T 0) x := by
    simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfb (max T 0)] using
      monotone_forwardFlow hlip hf (le_max_right T 0) hge
  rw [infDist_singleton, Real.dist_eq, sub_zero, abs_of_nonneg (hb.le.trans hge_b)] at hlt
  linarith

/-- Right-escape scalar intensity formula: for locally Lipschitz forward-complete `f : ℝ → ℝ` with
`0 < b`, `f 0 = f b = 0`, `f < 0` on `(0, b)`, `basin f {0} = Iio b`, and `f(x) → +∞` as `x → -∞`,
`continuousIntensityENNReal f {0}` and `continuousIntensity f {0}` equal `sSup_{[0, b]} (-f)`. -/
theorem continuousIntensity_zero_eq_sSup_neg {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b : ℝ} (hb : 0 < b) (hf0 : f 0 = 0) (hfb : f b = 0)
    (hf_neg : ∀ x ∈ Ioo 0 b, f x < 0) (hbasin : basin f {0} = Iio b)
    (hgrowth : ∀ r ≥ 0, ∃ xMinus < 0, ∀ x ≤ xMinus, r ≤ f x) :
    continuousIntensityENNReal f {0} = ENNReal.ofReal (sSup ((fun x ↦ -f x) '' Icc 0 b)) ∧
      continuousIntensity f {0} = sSup ((fun x ↦ -f x) '' Icc 0 b) := by
  let g : ℝ → ℝ := fun y ↦ -f (-y)
  have hlip_g : LocallyLipschitz g :=
    LocallyLipschitz.neg (hlip.comp LipschitzWith.id.neg.locallyLipschitz)
  have hctrl_iff : ∀ {u γ : ℝ → ℝ} {x₀ t : ℝ}, IsControlledTrajectoryOn g u x₀ t γ ↔
      IsControlledTrajectoryOn f (fun s ↦ -u s) (-x₀) t (fun s ↦ -γ s) := fun {u γ x₀ t} ↦
    ⟨fun ⟨ht, hc, heq⟩ ↦ ⟨ht, hc.neg, fun s hs ↦ by
        have h := congrArg Neg.neg (heq s hs); rw [neg_add, ← intervalIntegral.integral_neg] at h
        refine h.trans (congrArg (-x₀ + ·) (intervalIntegral.integral_congr fun τ _ ↦ ?_))
        dsimp only [g]; ring⟩,
      fun ⟨ht, hc, heq⟩ ↦ ⟨ht, by simpa using hc.neg, fun s hs ↦ by
        have h := congrArg Neg.neg (heq s hs)
        rw [neg_add, neg_neg, neg_neg, ← intervalIntegral.integral_neg] at h
        refine h.trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr fun τ _ ↦ ?_))
        dsimp only [g]; ring⟩⟩
  have hadm_neg : ∀ {r t : ℝ} {u : ℝ → ℝ},
      u ∈ admissibleControls r t ↔ (fun s ↦ -u s) ∈ admissibleControls r t := fun {r t u} ↦ by
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · simp [admissibleControls_of_neg hneg]
    · simp only [admissibleControls_zero, mem_singleton_iff]
      exact ⟨fun h ↦ by subst h; ext; simp, fun h ↦ by ext s; simpa using congrFun h s⟩
    · simp only [mem_admissibleControls_of_pos hpos]
      have hneg_fn : (fun s ↦ -u s) = -u := by ext; rfl
      exact ⟨fun ⟨hm, hn⟩ ↦ ⟨hneg_fn ▸ hm.neg, by rw [hneg_fn, eLpNorm_neg]; exact hn⟩,
        fun ⟨hm, hn⟩ ↦ ⟨by rw [hneg_fn] at hm; exact (neg_neg u) ▸ hm.neg,
          by rw [hneg_fn, eLpNorm_neg] at hn; exact hn⟩⟩
  have hreach_eq : ∀ r : ℝ, reachableSet g r {0} = -reachableSet f r {0} := fun r ↦ by
    ext y; simp only [mem_reachableSet_iff, mem_exactReachableSet_iff, mem_singleton_iff,
      Set.mem_neg]
    exact ⟨fun ⟨t, ht, _, rfl, u, hu, γ, hγ, hy⟩ ↦
        ⟨t, ht, 0, rfl, _, hadm_neg.mp hu, _, by simpa using hctrl_iff.mp hγ, by simp [hy]⟩,
      fun ⟨t, ht, _, rfl, u, hu, γ, hγ, hy⟩ ↦
        ⟨t, ht, 0, rfl, _, hadm_neg.mp hu, fun s ↦ -γ s, hctrl_iff.mpr (by simpa using hγ),
          by simp [hy]⟩⟩
  have hbasin_g : basin g {0} = Ioi (-b) := by
    ext y; rw [mem_basin_iff, mem_Ioi, neg_lt, ← mem_Iio, ← hbasin, mem_basin_iff]
    refine ⟨fun hy ↦ hy.congr' ?_, fun hy ↦ hy.congr' ?_⟩ <;>
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [g, forwardFlow_neg_conj hlip hf ht y, infDist_singleton]
  have hcl_neg : ∀ S : Set ℝ, closure (-S) = -closure S := fun S ↦ by
    simpa [Homeomorph.coe_neg, image_neg_eq_neg] using ((Homeomorph.neg ℝ).image_closure S).symm
  have henn : continuousIntensityENNReal g {0} = continuousIntensityENNReal f {0} := by
    rw [continuousIntensityENNReal_def, continuousIntensityENNReal_def]
    congr 1; ext z; refine exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [hbasin_g, hbasin, hreach_eq r, hcl_neg]
    refine ⟨fun ⟨K, hK, hsub⟩ ↦ ⟨-K, ⟨by simpa using hK.isCompact.neg, ?_⟩,
        fun y hy ↦ Set.mem_neg.mpr (hsub (Set.mem_neg.mpr (by rw [neg_neg]; exact hy)))⟩,
      fun ⟨K, hK, hsub⟩ ↦ ⟨-K, ⟨by simpa using hK.isCompact.neg, ?_⟩,
        fun y hy ↦ Set.mem_neg.mpr (hsub (Set.mem_neg.mp hy))⟩⟩
    · rw [isOpen_Iio.interior_eq]; intro y hy
      have := hK.subset_interior (Set.mem_neg.mp hy)
      rw [isOpen_Ioi.interior_eq, mem_Ioi] at this
      rw [mem_Iio, ← neg_neg y]; exact neg_lt.mp this
    · rw [isOpen_Ioi.interior_eq]; intro y hy
      have := hK.subset_interior (Set.mem_neg.mp hy)
      rw [isOpen_Iio.interior_eq, mem_Iio] at this; exact neg_lt.mpr this
  have hg_img : g '' Icc (-b) 0 = (fun x ↦ -f x) '' Icc 0 b := by
    ext z; simp only [mem_image, mem_Icc, g]
    exact ⟨fun ⟨y, ⟨h1, h2⟩, hz⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, hz⟩,
      fun ⟨x, ⟨h1, h2⟩, hz⟩ ↦ ⟨-x, ⟨by linarith, by linarith⟩, by simpa using hz⟩⟩
  have hgsup := continuousIntensityENNReal_singleton_eq_ofReal_sSup hlip_g (neg_lt_zero.mpr hb)
    (by simp [g, hfb]) (by simp [g, hf0])
    (fun y hy ↦ neg_pos.mpr (hf_neg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)) hbasin_g
    (fun r hr ↦ let ⟨xM, hxM_lt, hxM⟩ := hgrowth r hr
      ⟨-xM, neg_pos.mpr hxM_lt, fun y hy ↦ by simp only [g]; linarith [hxM (-y) (by linarith)]⟩)
  obtain ⟨_, hpos, _⟩ := exists_mem_Ioo_eq_sSup_and_pos
    (show ContinuousOn (fun x ↦ -f x) (Icc 0 b) from hlip.continuous.neg.continuousOn) hb
    (by simp [hf0]) (by simp [hfb]) (fun x hx ↦ neg_pos.mpr (hf_neg x hx))
  rw [← henn, hgsup, hg_img]
  exact ⟨rfl, by rw [continuousIntensity_def, ← henn, hgsup, hg_img, ENNReal.toReal_ofReal hpos.le]⟩

end RightEscapeScalar

/-! ## 2. Exponentially Attracting Graphs, Trapping Tubes, and Hyperbolicity vs Intensity -/

section ExpAttractingAndBarrier

section GeneralCocycle
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- An invariant graph `a : Ω → E` is **uniformly exponentially attracting** if there exist
`C ≥ 1`, `lam > 0`, and an open neighborhood `U` of `invariantGraphSet a` on which
`‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ ≤ C * Real.exp (-lam * t) * ‖p.2 - a p.1‖` for all
`t ≥ 0`. -/
def IsUniformlyExpAttractingGraph (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (a : Ω → E) : Prop :=
  IsInvariantGraph θ f hcont hL a ∧ ∃ C ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∃ U : Set (Ω × E),
    IsOpen U ∧ invariantGraphSet a ⊆ U ∧ ∀ p ∈ U, ∀ t ≥ 0,
      ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ ≤ C * Real.exp (-lam * t) * ‖p.2 - a p.1‖

/-- Defining equality for `IsUniformlyExpAttractingGraph`. -/
theorem isUniformlyExpAttractingGraph_def (θ : Flow ℝ Ω) (f : Ω → E → E)
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (a : Ω → E) :
    IsUniformlyExpAttractingGraph θ f hcont hL a =
      (IsInvariantGraph θ f hcont hL a ∧ ∃ C ≥ (1 : ℝ), ∃ lam > (0 : ℝ), ∃ U : Set (Ω × E),
        IsOpen U ∧ invariantGraphSet a ⊆ U ∧ ∀ p ∈ U, ∀ t ≥ 0,
          ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖ ≤
            C * Real.exp (-lam * t) * ‖p.2 - a p.1‖) := by rfl

/-- Every uniformly exponentially attracting invariant graph is uniformly attracting. -/
theorem IsUniformlyExpAttractingGraph.isUniformlyAttractingGraph {θ : Flow ℝ Ω} {f : Ω → E → E}
    {hcont : Continuous (Function.uncurry f)} {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)}
    {a : Ω → E} (hexp : IsUniformlyExpAttractingGraph θ f hcont hL a) :
    IsUniformlyAttractingGraph θ f hcont hL a := by
  obtain ⟨ha, C, hC, lam, hlam, U, hUo, hAU, hbd⟩ := hexp
  let V : Set (Ω × E) := { p | ‖p.2 - a p.1‖ < 1 }
  have hVo : IsOpen V :=
    isOpen_Iio.preimage (continuous_snd.sub (ha.continuous.comp continuous_fst)).norm
  refine ⟨ha, U ∩ V, hUo.inter hVo, fun p hp ↦ ⟨hAU hp, ?_⟩, fun ε hε ↦ ?_⟩
  · change ‖p.2 - a p.1‖ < 1; rw [mem_invariantGraphSet_iff.mp hp, sub_self, norm_zero]
    exact zero_lt_one
  · have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atBot_iff.mpr (Filter.tendsto_id.const_mul_atTop hlam))).congr
          fun t ↦ congrArg Real.exp (by dsimp; ring)
    have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-lam * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp_lim.const_mul C
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T 0, le_max_right _ _, fun t ht p hp ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    calc ‖naFlow θ f hcont hL t p.1 p.2 - a (θ t p.1)‖
        ≤ C * Real.exp (-lam * t) * ‖p.2 - a p.1‖ := hbd p hp.1 t ht0
      _ ≤ C * Real.exp (-lam * t) * 1 :=
          mul_le_mul_of_nonneg_left hp.2.le (mul_nonneg (zero_le_one.trans hC) (Real.exp_nonneg _))
      _ = C * Real.exp (-lam * t) := mul_one _
      _ < ε := hT t ((le_max_left T 0).trans ht)

/-- **One-way trapping-tube bridge (extended-real)**: if `K` is compactly contained in `fiberBasin`
and traps `naReachableSet θ f r (invariantGraphSet a)` (`r ≥ 0`), then
`ENNReal.ofReal r ≤ naIntensityENNReal θ f hcont hL a`. -/
theorem ofReal_le_naIntensityENNReal_of_trappingTube {θ : Flow ℝ Ω} {f : Ω → E → E}
    {hcont : Continuous (Function.uncurry f)} {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)}
    {a : Ω → E} {K : Set (Ω × E)} {r : ℝ} (hr : 0 ≤ r)
    (hK : CompactlyContained K (fiberBasin θ f hcont hL a))
    (htrap : closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K) :
    ENNReal.ofReal r ≤ naIntensityENNReal θ f hcont hL a :=
  ofReal_le_naIntensityENNReal hr ⟨K, hK, htrap⟩

/-- **One-way trapping-tube bridge (real-valued)**: if `K` is compactly contained in `fiberBasin`
and `r`-robustly traps `naReachableSet θ f r (invariantGraphSet a)` (`r ≥ 0`), then
`r ≤ naIntensity θ f hcont hL a` whenever `naIntensityENNReal θ f hcont hL a ≠ ⊤`. -/
theorem le_naIntensity_of_trappingTube {θ : Flow ℝ Ω} {f : Ω → E → E}
    {hcont : Continuous (Function.uncurry f)} {L : ℝ≥0} {hL : ∀ ω, LipschitzWith L (f ω)}
    {a : Ω → E} {K : Set (Ω × E)} {r : ℝ} (hr : 0 ≤ r)
    (hfin : naIntensityENNReal θ f hcont hL a ≠ ⊤)
    (hK : CompactlyContained K (fiberBasin θ f hcont hL a))
    (htrap : closure (naReachableSet θ f r (invariantGraphSet a)) ⊆ K) :
    r ≤ naIntensity θ f hcont hL a :=
  le_naIntensity_of_admissible hr hfin ⟨K, hK, htrap⟩

end GeneralCocycle

/-- Explicit globally Lipschitz scalar family $f_\eta$ (`η > 0`) agreeing with $-x + x^2 / \eta$ on
$[-\eta, 2\eta]$ and clamped by its tangent lines of slope $\pm 3$ outside $[-\eta, 2\eta]$. -/
def hyperbolicBarrierField (η x : ℝ) : ℝ :=
  if x ≤ -η then -η - 3 * x
  else if x ≤ 2 * η then -x + x ^ 2 / η
  else 3 * x - 4 * η

/-- Defining equality for `hyperbolicBarrierField`. -/
theorem hyperbolicBarrierField_def (η x : ℝ) :
    hyperbolicBarrierField η x =
      if x ≤ -η then -η - 3 * x
      else if x ≤ 2 * η then -x + x ^ 2 / η
      else 3 * x - 4 * η := by rfl

/-- On `[0, η]` (`η > 0`), `hyperbolicBarrierField η x = -x + x ^ 2 / η`. -/
theorem hyperbolicBarrierField_of_mem_Icc {η x : ℝ} (hη : 0 < η) (hx : x ∈ Icc 0 η) :
    hyperbolicBarrierField η x = -x + x ^ 2 / η := by
  rw [hyperbolicBarrierField_def]; split_ifs <;> linarith [hx.1, hx.2]

/-- `0` is an equilibrium of `hyperbolicBarrierField η` for every `η > 0`. -/
@[simp] theorem hyperbolicBarrierField_zero {η : ℝ} (hη : 0 < η) :
    hyperbolicBarrierField η 0 = 0 := by
  rw [hyperbolicBarrierField_of_mem_Icc hη ⟨le_rfl, hη.le⟩]; ring

/-- `η` is an equilibrium of `hyperbolicBarrierField η` for every `η > 0`. -/
@[simp] theorem hyperbolicBarrierField_self {η : ℝ} (hη : 0 < η) :
    hyperbolicBarrierField η η = 0 := by
  rw [hyperbolicBarrierField_of_mem_Icc hη ⟨hη.le, le_rfl⟩]; field_simp [hη.ne']; ring

/-- For every `η > 0`, `hyperbolicBarrierField η` has derivative `-1` at `0`. -/
theorem hasDerivAt_hyperbolicBarrierField_zero {η : ℝ} (hη : 0 < η) :
    HasDerivAt (hyperbolicBarrierField η) (-1) 0 := by
  have hev : hyperbolicBarrierField η =ᶠ[𝓝 0] fun x ↦ -x + x ^ 2 / η := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hη) (by positivity : (0 : ℝ) < 2 * η)] with x hx
    rw [hyperbolicBarrierField_def]; split_ifs <;> linarith [hx.1, hx.2]
  have hd : HasDerivAt (fun x : ℝ ↦ -x + x ^ 2 / η) (-1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).fun_neg.fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const η)).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq hev

/-- Fixed linearized attraction rate `deriv (hyperbolicBarrierField η) 0 = -1` for all `η > 0`. -/
theorem deriv_hyperbolicBarrierField_zero {η : ℝ} (hη : 0 < η) :
    deriv (hyperbolicBarrierField η) 0 = -1 :=
  (hasDerivAt_hyperbolicBarrierField_zero hη).deriv

/-- For every `η > 0`, `hyperbolicBarrierField η` is globally `3`-Lipschitz (uniformly in `η`). -/
theorem lipschitzWith_hyperbolicBarrierField {η : ℝ} (hη : 0 < η) :
    LipschitzWith 3 (hyperbolicBarrierField η) := by
  have hmid : ∀ {u v : ℝ}, -η ≤ u → u ≤ v → v ≤ 2 * η →
      |(-u + u ^ 2 / η) - (-v + v ^ 2 / η)| ≤ 3 * (v - u) := fun {u v} hu huv hv ↦ by
    have hid : (-u + u ^ 2 / η) - (-v + v ^ 2 / η) = (v - u) * (1 - (u + v) / η) := by
      field_simp [hη.ne']; ring
    have habs : |1 - (u + v) / η| ≤ 3 := abs_le.mpr
      ⟨by linarith [(div_le_iff₀ hη).mpr (by linarith : u + v ≤ 4 * η)],
       by linarith [(le_div_iff₀ hη).mpr (by linarith : -2 * η ≤ u + v)]⟩
    rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv), mul_comm]
    exact mul_le_mul_of_nonneg_right habs (sub_nonneg.mpr huv)
  have hle_case : ∀ x y : ℝ, x ≤ y →
      |hyperbolicBarrierField η x - hyperbolicBarrierField η y| ≤ 3 * (y - x) := fun x y hxy ↦ by
    have hl : -(-η) + (-η) ^ 2 / η = 2 * η := by field_simp [hη.ne']; ring
    have hr : -(2 * η) + (2 * η) ^ 2 / η = 2 * η := by field_simp [hη.ne']; ring
    rw [hyperbolicBarrierField_def, hyperbolicBarrierField_def]
    split_ifs with hx1 hy1 hy2 hx2 hy1' hy2'
    · rw [show -η - 3 * x - (-η - 3 * y) = 3 * (y - x) by ring, abs_of_nonneg (by linarith)]
    · calc |-η - 3 * x - (-y + y ^ 2 / η)|
          ≤ |(-η - 3 * x) - 2 * η| + |(-(-η) + (-η) ^ 2 / η) - (-y + y ^ 2 / η)| := by
            simpa only [hl] using abs_sub_le (-η - 3 * x) (2 * η) (-y + y ^ 2 / η)
        _ ≤ 3 * (-η - x) + 3 * (y - -η) := add_le_add
            (by rw [show -η - 3 * x - 2 * η = 3 * (-η - x) by ring, abs_of_nonneg (by linarith)])
            (hmid le_rfl (by linarith) hy2)
        _ = 3 * (y - x) := by ring
    · rw [show -η - 3 * x - (3 * y - 4 * η) = 3 * (η - x - y) by ring, abs_le]
      exact ⟨by linarith, by linarith⟩
    · linarith
    · exact hmid (by linarith) hxy hy2'
    · calc |-x + x ^ 2 / η - (3 * y - 4 * η)|
          ≤ |(-x + x ^ 2 / η) - (-(2 * η) + (2 * η) ^ 2 / η)| + |2 * η - (3 * y - 4 * η)| := by
            simpa only [hr] using abs_sub_le (-x + x ^ 2 / η) (2 * η) (3 * y - 4 * η)
        _ ≤ 3 * (2 * η - x) + 3 * (y - 2 * η) := add_le_add (hmid (by linarith) hx2 le_rfl)
            (by rw [show 2 * η - (3 * y - 4 * η) = -(3 * (y - 2 * η)) by ring, abs_neg,
                  abs_of_nonneg (by linarith)])
        _ = 3 * (y - x) := by ring
    · linarith
    · linarith
    · rw [show 3 * x - 4 * η - (3 * y - 4 * η) = -(3 * (y - x)) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]; push_cast
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle_case x y hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle_case y x hyx

/-- `hyperbolicBarrierField η` is forward complete on `ℝ` for every `η > 0`. -/
theorem isForwardComplete_hyperbolicBarrierField {η : ℝ} (hη : 0 < η) :
    IsForwardComplete (hyperbolicBarrierField η) :=
  isForwardComplete_of_lipschitzWith (lipschitzWith_hyperbolicBarrierField hη)

/-- Uniform exponential attraction of `0` on `(-∞, η / 2)` with rate `1 / 2` and constant `C = 1`.
-/
theorem abs_forwardFlow_hyperbolicBarrierField_le {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : x < η / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    |forwardFlow (hyperbolicBarrierField η) t x| ≤ Real.exp (-(1 / 2) * t) * |x| := by
  have hlip := (lipschitzWith_hyperbolicBarrierField hη).locallyLipschitz
  have hfc := isForwardComplete_hyperbolicBarrierField hη
  have hquad : ∀ y ≤ η / 2, y * hyperbolicBarrierField η y ≤ -(1 / 2) * y ^ 2 := fun y hy ↦ by
    rw [hyperbolicBarrierField_def]; split_ifs with h1 h2
    · have hp : 0 ≤ (-y) * (-(5 / 2) * y - η) := mul_nonneg (by linarith) (by linarith)
      linarith [show (-y) * (-(5 / 2) * y - η) = -(1 / 2) * y ^ 2 - y * (-η - 3 * y) by ring]
    · have hp : 0 ≤ y ^ 2 * (η / 2 - y) / η :=
        div_nonneg (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy)) hη.le
      have hid : -(1 / 2) * y ^ 2 - y * (-y + y ^ 2 / η) = y ^ 2 * (η / 2 - y) / η := by
        field_simp [hη.ne']; ring
      linarith
    · linarith
  have hhalf_le : ∀ s ≥ 0, forwardFlow (hyperbolicBarrierField η) s x ≤ η / 2 := fun s hs ↦ by
    refine (monotone_forwardFlow hlip hfc hs hx.le).trans ?_
    have hint : ∫ τ in 0..s, hyperbolicBarrierField η
        (forwardFlow (hyperbolicBarrierField η) τ (η / 2)) ≤ 0 :=
      (intervalIntegral.integral_mono_on hs
        (((hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hfc _)).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc hs) intervalIntegrable_const
        fun τ hτ ↦ by
          have hm := mapsTo_forwardFlow_Icc_of_eq_zero hlip hfc (hyperbolicBarrierField_zero hη)
            (hyperbolicBarrierField_self hη) hτ.1 (⟨by positivity, by linarith⟩ : η / 2 ∈ Icc 0 η)
          change hyperbolicBarrierField η _ ≤ 0
          rw [hyperbolicBarrierField_of_mem_Icc hη hm]
          have hp : 0 ≤ forwardFlow (hyperbolicBarrierField η) τ (η / 2) *
              (η - forwardFlow (hyperbolicBarrierField η) τ (η / 2)) / η :=
            div_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2)) hη.le
          have hid : -(-forwardFlow (hyperbolicBarrierField η) τ (η / 2) +
              (forwardFlow (hyperbolicBarrierField η) τ (η / 2)) ^ 2 / η) =
              forwardFlow (hyperbolicBarrierField η) τ (η / 2) *
                (η - forwardFlow (hyperbolicBarrierField η) τ (η / 2)) / η := by
            field_simp [hη.ne']; ring
          linarith).trans_eq intervalIntegral.integral_zero
    linarith [forwardFlow_eq_add_intervalIntegral hlip hfc hs (η / 2)]
  let γ : ℝ → ℝ := fun s ↦ forwardFlow (hyperbolicBarrierField η) s x
  let E_fn : ℝ → ℝ := fun s ↦ Real.exp s * (γ s) ^ 2
  have hE_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivAt E_fn (Real.exp s * ((γ s) ^ 2 + 2 * γ s * hyperbolicBarrierField η (γ s))) s :=
    fun s hs ↦ by
      have hs' : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
      exact ((Real.hasDerivAt_exp s).fun_mul
        ((hasDerivAt_forwardFlow hfc x hs'.1).fun_pow 2)).congr_deriv
          (by dsimp [γ]; norm_num; ring)
  have hE_anti : AntitoneOn E_fn (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (Real.continuous_exp.continuousOn.mul
      (((continuousOn_forwardFlow_time hfc x).mono Icc_subset_Ici_self).pow 2))
    (fun s hs ↦ (hE_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Ioo 0 t := by rwa [interior_Icc] at hs
      rw [(hE_deriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg s)
        (by linarith [hquad (γ s) (hhalf_le s hs'.1.le)]))
  have hm := mul_le_mul_of_nonneg_left (hE_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (Real.exp_nonneg (-t))
  dsimp [E_fn, γ] at hm
  rw [Real.exp_zero, one_mul, forwardFlow_zero, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul] at hm
  have hsq : |γ t| ^ 2 ≤ (Real.exp (-(1 / 2) * t) * |x|) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
    exact hm.trans_eq (congrArg (· * x ^ 2) (congrArg Real.exp (by push_cast; ring)))
  have hnonneg : 0 ≤ Real.exp (-(1 / 2) * t) * |x| := by positivity
  simpa only [abs_abs, abs_of_nonneg hnonneg] using sq_le_sq.mp hsq

/-- Over any topological base `(Ω, θ)`, the constant equilibrium graph `0` of
`hyperbolicBarrierField η` (`η > 0`) is uniformly exponentially attracting (`C = 1`, `lam = 1 / 2`).
-/
theorem isUniformlyExpAttractingGraph_hyperbolicBarrierField {Ω : Type*} [TopologicalSpace Ω]
    (θ : Flow ℝ Ω) {η : ℝ} (hη : 0 < η) :
    IsUniformlyExpAttractingGraph θ (fun _ ↦ hyperbolicBarrierField η)
      (continuous_uncurry_const (lipschitzWith_hyperbolicBarrierField hη).continuous)
      (fun _ ↦ lipschitzWith_hyperbolicBarrierField hη) (fun _ ↦ 0) := by
  refine ⟨isInvariantGraph_const_of_eq_zero θ (lipschitzWith_hyperbolicBarrierField hη)
      (hyperbolicBarrierField_zero hη), 1, le_rfl, 1 / 2, by norm_num, univ ×ˢ Iio (η / 2),
    isOpen_univ.prod isOpen_Iio,
    fun p hp ↦ ⟨trivial, by rw [mem_invariantGraphSet_iff.mp hp]; exact half_pos hη⟩,
    fun p hp t ht ↦ ?_⟩
  have hflow : naFlow θ (fun _ ↦ hyperbolicBarrierField η)
      (continuous_uncurry_const (lipschitzWith_hyperbolicBarrierField hη).continuous)
      (fun _ ↦ lipschitzWith_hyperbolicBarrierField hη) t p.1 p.2 =
      forwardFlow (hyperbolicBarrierField η) t p.2 := by
    have hsol : IsNAControlledTrajectoryOn θ (fun _ ↦ hyperbolicBarrierField η) 0 p.1 p.2 t
        (fun s ↦ forwardFlow (hyperbolicBarrierField η) s p.2) :=
      ⟨ht, (continuousOn_forwardFlow_time (isForwardComplete_hyperbolicBarrierField hη) p.2).mono
        Icc_subset_Ici_self, fun s hs ↦ by
          simpa using forwardFlow_eq_add_intervalIntegral
            (lipschitzWith_hyperbolicBarrierField hη).locallyLipschitz
            (isForwardComplete_hyperbolicBarrierField hη) hs.1 p.2⟩
    exact (naFlow_eq_naControlledTrajectory_zero θ _ _ _ ht p.1 p.2 ⟨ht, le_rfl⟩).trans
      (eq_naControlledTrajectory θ _ _ _ ht integrableOn_zero hsol ⟨ht, le_rfl⟩).symm
  rw [hflow, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_forwardFlow_hyperbolicBarrierField_le hη hp.2 ht

/-- `{0}` is a continuous-time attractor of `hyperbolicBarrierField η` with basin `Iio η` (`η > 0`).
-/
theorem isAttractor_and_basin_hyperbolicBarrierField {η : ℝ} (hη : 0 < η) :
    IsAttractor (hyperbolicBarrierField η) {0} ∧ basin (hyperbolicBarrierField η) {0} = Iio η := by
  refine isAttractor_zero_and_basin_eq_Iio
    (lipschitzWith_hyperbolicBarrierField hη).locallyLipschitz
    (isForwardComplete_hyperbolicBarrierField hη) hη (hyperbolicBarrierField_zero hη)
    (hyperbolicBarrierField_self hη) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [hyperbolicBarrierField_def]; split_ifs with h1 h2
    · linarith
    · linarith [div_nonneg (sq_nonneg x) hη.le]
    · linarith
  · rw [hyperbolicBarrierField_of_mem_Icc hη (Ioo_subset_Icc_self hx)]
    have hp : 0 < x * (η - x) / η := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) hη
    have hid : -(-x + x ^ 2 / η) = x * (η - x) / η := by field_simp [hη.ne']; ring
    linarith

/-- Exact continuous-time intensity `continuousIntensity (hyperbolicBarrierField η) {0} = η / 4`
for every `η > 0`. -/
theorem continuousIntensity_hyperbolicBarrierField {η : ℝ} (hη : 0 < η) :
    continuousIntensity (hyperbolicBarrierField η) {0} = η / 4 := by
  have hsup := (continuousIntensity_zero_eq_sSup_neg
    (lipschitzWith_hyperbolicBarrierField hη).locallyLipschitz
    (isForwardComplete_hyperbolicBarrierField hη) hη (hyperbolicBarrierField_zero hη)
    (hyperbolicBarrierField_self hη)
    (fun x hx ↦ by
      rw [hyperbolicBarrierField_of_mem_Icc hη (Ioo_subset_Icc_self hx)]
      have hp : 0 < x * (η - x) / η := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) hη
      have hid : -(-x + x ^ 2 / η) = x * (η - x) / η := by field_simp [hη.ne']; ring
      linarith)
    (isAttractor_and_basin_hyperbolicBarrierField hη).2
    (fun r hr ↦ ⟨-η - r, by linarith, fun x hx ↦ by
      rw [hyperbolicBarrierField_def]; split_ifs <;> linarith⟩)).2
  rw [hsup]
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr hη.le).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [hyperbolicBarrierField_of_mem_Icc hη hx]
    have hsq : 0 ≤ (x - η / 2) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
    have hid : η / 4 - -(-x + x ^ 2 / η) = (x - η / 2) ^ 2 / η := by field_simp [hη.ne']; ring
    linarith
  · have hmid : -hyperbolicBarrierField η (η / 2) = η / 4 := by
      rw [hyperbolicBarrierField_of_mem_Icc hη ⟨by linarith, by linarith⟩]
      field_simp [hη.ne']; ring
    exact hmid ▸ le_csSup
      (isCompact_Icc.image (lipschitzWith_hyperbolicBarrierField hη).continuous.neg).bddAbove
      ⟨η / 2, ⟨by linarith, by linarith⟩, rfl⟩

/-- Nonautonomous intensity of the constant graph `0` for `hyperbolicBarrierField η` over any
nonempty compact base flow `(Ω, θ)` equals `η / 4`. -/
theorem naIntensity_hyperbolicBarrierField {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (θ : Flow ℝ Ω) {η : ℝ} (hη : 0 < η) :
    naIntensity θ (fun _ ↦ hyperbolicBarrierField η)
      (continuous_uncurry_const (lipschitzWith_hyperbolicBarrierField hη).continuous)
      (fun _ ↦ lipschitzWith_hyperbolicBarrierField hη) (fun _ ↦ 0) = η / 4 := by
  rw [naIntensity_const_eq θ (lipschitzWith_hyperbolicBarrierField hη) 0,
    continuousIntensity_hyperbolicBarrierField hη]

/-- **Separation of local hyperbolicity and global intensity**: along `hyperbolicBarrierField η`
(`η > 0`), `deriv (hyperbolicBarrierField η) 0 = -1` remains fixed while
`continuousIntensity (hyperbolicBarrierField η) {0} → 0` as `η → 0⁺`. -/
theorem tendsto_continuousIntensity_hyperbolicBarrierField :
    (∀ η > 0, deriv (hyperbolicBarrierField η) 0 = -1) ∧
      Tendsto (fun η ↦ continuousIntensity (hyperbolicBarrierField η) {0}) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun η hη ↦ deriv_hyperbolicBarrierField_zero hη, ?_⟩
  have hlin : Tendsto (fun η : ℝ ↦ η / 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.div_const (4 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlin.congr' (by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (continuousIntensity_hyperbolicBarrierField hη).symm)

end ExpAttractingAndBarrier

/-! ## 3. UKBM Time-Averaging, Gauge Convergence, and Unique-Ergodicity Spatial Integral -/

section UKBMAveraging

section GaugeAndConvergence
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform Krylov–Bogoliubov–Mitropolsky (UKBM) condition**: `(1 / T) • ∫ t in 0..T, f (θ t ω) x`
converges to `fBar x` as `T → ∞` uniformly over `(ω, x) ∈ univ ×ˢ B`. -/
def HasUKBMAverage (f : Ω → E → E) (fBar : E → E) (θ : ℝ → Ω → Ω) (B : Set E) : Prop :=
  ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ ω : Ω, ∀ x ∈ B,
    ‖(1 / T) • (∫ t in 0..T, f (θ t ω) x) - fBar x‖ < ε

/-- Defining equality for `HasUKBMAverage`. -/
theorem hasUKBMAverage_def (f : Ω → E → E) (fBar : E → E) (θ : ℝ → Ω → Ω) (B : Set E) :
    HasUKBMAverage f fBar θ B = ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ ω : Ω, ∀ x ∈ B,
      ‖(1 / T) • (∫ t in 0..T, f (θ t ω) x) - fBar x‖ < ε := by rfl

/-- The **UKBM averaging gauge** $\widetilde{\delta}_B(\varepsilon) =
\sup_{\omega \in \Omega, x \in B, 0 \le R, \varepsilon R \le 1}
\varepsilon \|\int_0^R (f(\theta_t \omega, x) - \overline{f}(x))\,dt\|$. -/
def ukbmGauge (f : Ω → E → E) (fBar : E → E) (θ : ℝ → Ω → Ω) (B : Set E) (ε : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ ω : Ω, ∃ x ∈ B, ∃ R : ℝ, 0 ≤ R ∧ ε * R ≤ 1 ∧
    y = ε * ‖∫ t in 0..R, (f (θ t ω) x - fBar x)‖ }

/-- Defining equality for `ukbmGauge`. -/
theorem ukbmGauge_def (f : Ω → E → E) (fBar : E → E) (θ : ℝ → Ω → Ω) (B : Set E) (ε : ℝ) :
    ukbmGauge f fBar θ B ε = sSup { y : ℝ | ∃ ω : Ω, ∃ x ∈ B, ∃ R : ℝ, 0 ≤ R ∧ ε * R ≤ 1 ∧
      y = ε * ‖∫ t in 0..R, (f (θ t ω) x - fBar x)‖ } := by rfl

/-- Under `HasUKBMAverage f fBar θ B` and boundedness of `f(ω, x) - fBar(x)` on `Ω × B`, the UKBM
gauge `ukbmGauge f fBar θ B ε` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_ukbmGauge_nhdsGT_zero [CompleteSpace E] [Nonempty Ω] {f : Ω → E → E}
    {fBar : E → E} {θ : ℝ → Ω → Ω} {B : Set E} (hB : B.Nonempty)
    (hukbm : HasUKBMAverage f fBar θ B)
    (hint : ∀ ω : Ω, ∀ x ∈ B, ∀ R ≥ 0, IntervalIntegrable (fun t ↦ f (θ t ω) x) volume 0 R)
    (hbdd : ∃ M ≥ 0, ∀ ω : Ω, ∀ x ∈ B, ‖f ω x - fBar x‖ ≤ M) :
    Tendsto (ukbmGauge f fBar θ B) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  obtain ⟨x₀, hx₀⟩ := hB
  obtain ⟨M, hM0, hM⟩ := hbdd
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  obtain ⟨T₀, hT₀, havg⟩ := hukbm (η / 2) (half_pos hη)
  let δ : ℝ := (η / 2) / (M * T₀ + 1)
  refine ⟨δ, by positivity, fun ε (hε : 0 < ε) hε_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_lt
  let S : Set ℝ := { y : ℝ | ∃ ω : Ω, ∃ x ∈ B, ∃ R : ℝ, 0 ≤ R ∧ ε * R ≤ 1 ∧
    y = ε * ‖∫ t in 0..R, (f (θ t ω) x - fBar x)‖ }
  have h0_mem : (0 : ℝ) ∈ S := ⟨ω₀, x₀, hx₀, 0, le_rfl, by simp, by simp⟩
  have hle_half : ∀ y ∈ S, y ≤ η / 2 := by
    rintro _ ⟨ω, x, hx, R, hR0, hεR, rfl⟩
    rcases lt_or_ge R T₀ with hlt | hge
    · have hnorm : ‖∫ t in 0..R, (f (θ t ω) x - fBar x)‖ ≤ M * R := by
        simpa [sub_zero, abs_of_nonneg hR0, mul_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := M)
            (fun t _ ↦ hM (θ t ω) x hx)
      calc ε * ‖∫ t in 0..R, (f (θ t ω) x - fBar x)‖
          ≤ ε * (M * R) := mul_le_mul_of_nonneg_left hnorm hε.le
        _ ≤ ε * (M * T₀ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hlt.le hM0]) hε.le
        _ ≤ δ * (M * T₀ + 1) := mul_le_mul_of_nonneg_right hε_lt.le (by positivity)
        _ = η / 2 := div_mul_cancel₀ _ (by positivity)
    · have hR_pos : 0 < R := hT₀.trans_le hge
      have hsplit : (∫ t in 0..R, (f (θ t ω) x - fBar x)) =
          R • ((1 / R) • (∫ t in 0..R, f (θ t ω) x) - fBar x) := by
        rw [intervalIntegral.integral_sub (hint ω x hx R hR0) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
          mul_one_div_cancel hR_pos.ne', one_smul]
      rw [hsplit, norm_smul, Real.norm_of_nonneg hR0, ← mul_assoc]
      exact (mul_le_mul hεR (havg R hge ω x hx).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [Real.dist_eq, sub_zero, ukbmGauge_def]
  change |sSup S| < η
  rw [abs_of_nonneg (le_csSup ⟨η / 2, hle_half⟩ h0_mem)]
  linarith [csSup_le ⟨0, h0_mem⟩ hle_half]

end GaugeAndConvergence

section UniqueErgodicityUKBM
variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]

/-- **Continuous-time uniform ergodic theorem**: if `θ : ℝ → Ω → Ω` is a jointly continuous additive
flow on a nonempty compact metric space `Ω` with `Dynamics.flowInvariantProbSet θ = {ν}`, then for
every continuous `q : Ω → ℝ`, `(1 / T) * ∫ t in 0..T, q (θ t ω)` converges uniformly in `ω : Ω` to
`∫ ω', q ω' ∂(ν : Measure Ω)` as `T → ∞`. -/
theorem uniform_tendsto_birkhoffAvg_of_uniqueErgodic {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {ν : ProbabilityMeasure Ω} (huniq : Dynamics.flowInvariantProbSet θ = {ν})
    {q : Ω → ℝ} (hq : Continuous q) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ ω : Ω,
      |(1 / T) * (∫ t in 0..T, q (θ t ω)) - ∫ ω', q ω' ∂(ν : Measure Ω)| < ε := by
  have hmax_eq : Dynamics.ergodicMax θ Set.univ q = ∫ ω', q ω' ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMax_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csSup_singleton]
  have hmin_eq : Dynamics.ergodicMin θ Set.univ q = ∫ ω', q ω' ∂(ν : Measure Ω) := by
    rw [Dynamics.ergodicMin_def, Dynamics.flowInvariantProbOn_univ, huniq, image_singleton,
      csInf_singleton]
  have ht_max := hmax_eq ▸ Dynamics.tendsto_maxBirkhoffAvg_div_ergodicMax hθ_cont hθ_add
    isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  have ht_min := hmin_eq ▸ Dynamics.tendsto_minBirkhoffAvg_div_ergodicMin hθ_cont hθ_add
    isCompact_univ univ_nonempty (fun _ _ _ _ ↦ mem_univ _) hq
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp ht_max ε hε
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp ht_min ε hε
  refine ⟨max 1 (max T₁ T₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT ω ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hcont_I := Dynamics.continuous_flowBirkhoffIntegral hθ_cont hq T
  have hlo : Dynamics.minBirkhoffAvg θ Set.univ q T / T ≤ (1 / T) * ∫ t in 0..T, q (θ t ω) := by
    rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
    exact div_le_div_of_nonneg_right
      (csInf_le (isCompact_univ.image hcont_I).bddBelow ⟨ω, trivial, rfl⟩) hT_pos.le
  have hhi : (1 / T) * ∫ t in 0..T, q (θ t ω) ≤ Dynamics.maxBirkhoffAvg θ Set.univ q T / T := by
    rw [one_div_mul_eq_div, ← Dynamics.flowBirkhoffIntegral_def]
    exact div_le_div_of_nonneg_right
      (le_csSup (isCompact_univ.image hcont_I).bddAbove ⟨ω, trivial, rfl⟩) hT_pos.le
  have hd1 := hT₁ T (((le_max_left T₁ T₂).trans (le_max_right 1 _)).trans hT)
  have hd2 := hT₂ T (((le_max_right T₁ T₂).trans (le_max_right 1 _)).trans hT)
  rw [Real.dist_eq] at hd1 hd2; rw [abs_lt]
  exact ⟨by linarith [(abs_lt.mp hd2).1], by linarith [(abs_lt.mp hd1).2]⟩

omit [Nonempty Ω] in
private lemma integrable_of_continuous_compact {E : Type*} [NormedAddCommGroup E] {q : Ω → E}
    (hq : Continuous q) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable q μ := by
  obtain ⟨R, hR⟩ := (isCompact_range hq).isBounded.subset_closedBall 0
  exact Integrable.of_bound hq.aestronglyMeasurable R
    (Filter.Eventually.of_forall fun ω' ↦ mem_closedBall_zero_iff.mp (hR ⟨ω', rfl⟩))

private lemma uniform_tendsto_birkhoffAvg_finiteDim_of_uniqueErgodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {θ : ℝ → Ω → Ω}
    (hθ_cont : Continuous (Function.uncurry θ)) (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω))
    {ν : ProbabilityMeasure Ω} (huniq : Dynamics.flowInvariantProbSet θ = {ν})
    {q : Ω → E} (hq : Continuous q) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ ω : Ω,
      ‖(1 / T) • (∫ t in 0..T, q (θ t ω)) - ∫ ω', q ω' ∂(ν : Measure Ω)‖ < ε := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFunL
  let ℓ : Fin d → (E →L[ℝ] ℝ) := fun i ↦ (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  intro ε hε
  let C : ℝ := ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ + 1
  have hC : 0 < C := by positivity
  let η : ℝ := ε / C
  have hη : 0 < η := div_pos hε hC
  have hcoord : ∀ i : Fin d, ∃ T_i > 0, ∀ T ≥ T_i, ∀ ω : Ω,
      |(1 / T) * (∫ t in 0..T, ℓ i (q (θ t ω))) - ∫ ω', ℓ i (q ω') ∂(ν : Measure Ω)| < η :=
    fun i ↦ uniform_tendsto_birkhoffAvg_of_uniqueErgodic hθ_cont hθ_add huniq
      ((ℓ i).continuous.comp hq) η hη
  choose T_fn _ hT_bd using hcoord
  let T₀ : ℝ := max 1 ↑((Finset.univ : Finset (Fin d)).sup fun i ↦ Real.toNNReal (T_fn i))
  refine ⟨T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT ω ↦ ?_⟩
  let v : E := (1 / T) • (∫ t in 0..T, q (θ t ω)) - ∫ ω', q ω' ∂(ν : Measure Ω)
  have hq_t : IntervalIntegrable (fun t ↦ q (θ t ω)) volume 0 T :=
    (hq.comp (hθ_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 T
  have hq_ν : Integrable q (ν : Measure Ω) := integrable_of_continuous_compact hq (ν : Measure Ω)
  have hev_le : ‖e v‖ ≤ η := (pi_norm_le_iff_of_nonneg hη.le).mpr fun i ↦ by
    have hTi : T_fn i ≤ T := ((Real.le_coe_toNNReal (T_fn i)).trans (NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun j ↦ Real.toNNReal (T_fn j)) (Finset.mem_univ i)))).trans
      ((le_max_right 1 _).trans hT)
    have hval : e v i = (1 / T) * (∫ t in 0..T, ℓ i (q (θ t ω))) -
        ∫ ω', ℓ i (q ω') ∂(ν : Measure Ω) := by
      change ℓ i v = _
      rw [map_sub, map_smul, smul_eq_mul, ← (ℓ i).intervalIntegral_comp_comm hq_t,
        ← (ℓ i).integral_comp_comm hq_ν]
    rw [Real.norm_eq_abs, hval]; exact (hT_bd i T hTi ω).le
  calc ‖v‖ = ‖e.symm (e v)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * ‖e v‖ :=
        (e.symm : (Fin d → ℝ) →L[ℝ] E).le_opNorm (e v)
    _ ≤ ‖(e.symm : (Fin d → ℝ) →L[ℝ] E)‖ * η := mul_le_mul_of_nonneg_left hev_le (norm_nonneg _)
    _ < C * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Spatial integral UKBM theorem under unique ergodicity**: if `(Ω, θ)` is uniquely ergodic with
unique invariant probability measure `ν`, `E` is finite-dimensional, `B ⊆ E` is compact, `f` is
jointly continuous, and `f ω` is uniformly `L`-Lipschitz on `B`, then `HasUKBMAverage` holds on `B`
with spatial average `fBar x = ∫ ω, f ω x ∂(ν : Measure Ω)`. -/
theorem hasUKBMAverage_of_uniqueErgodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {θ : ℝ → Ω → Ω} (hθ_cont : Continuous (Function.uncurry θ))
    (hθ_add : ∀ s t ω, θ (s + t) ω = θ s (θ t ω)) {ν : ProbabilityMeasure Ω}
    (huniq : Dynamics.flowInvariantProbSet θ = {ν}) {f : Ω → E → E}
    (hf_cont : Continuous (Function.uncurry f)) {B : Set E} (hB : IsCompact B) {L : ℝ≥0}
    (hLip : ∀ ω : Ω, LipschitzOnWith L (f ω) B) :
    HasUKBMAverage f (fun x ↦ ∫ ω', f ω' x ∂(ν : Measure Ω)) θ B := by
  intro ε hε
  let δ : ℝ := ε / (3 * ((L : ℝ) + 1))
  obtain ⟨net, hnet_sub, hnet_fin, hnet_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hB.totallyBounded δ (div_pos hε (by positivity))
  have hpt : ∀ y : E, ∃ T_y > 0, ∀ T ≥ T_y, ∀ ω : Ω,
      ‖(1 / T) • (∫ t in 0..T, f (θ t ω) y) - ∫ ω', f ω' y ∂(ν : Measure Ω)‖ < ε / 3 :=
    fun y ↦ uniform_tendsto_birkhoffAvg_finiteDim_of_uniqueErgodic hθ_cont hθ_add huniq
      (hf_cont.comp (continuous_id.prodMk continuous_const)) (ε / 3) (by positivity)
  choose T_fn _ hT_bd using hpt
  let T₀ : ℝ := max 1 ↑(hnet_fin.toFinset.sup fun y ↦ Real.toNNReal (T_fn y))
  refine ⟨T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT ω x hx ↦ ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  obtain ⟨y, hy_net, hxy_ball⟩ := mem_iUnion₂.mp (hnet_cov hx)
  have hyB : y ∈ B := hnet_sub hy_net
  have hxy : dist x y ≤ δ := (mem_ball.mp hxy_ball).le
  have hT_y : T_fn y ≤ T := ((Real.le_coe_toNNReal (T_fn y)).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun z ↦ Real.toNNReal (T_fn z))
      (hnet_fin.mem_toFinset.mpr hy_net)))).trans ((le_max_right 1 _).trans hT)
  have horb_int : ∀ z : E, IntervalIntegrable (fun t ↦ f (θ t ω) z) volume 0 T := fun z ↦
    (hf_cont.comp ((hθ_cont.comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_const)).intervalIntegrable 0 T
  have h1 : ‖(1 / T) • (∫ t in 0..T, f (θ t ω) x) - (1 / T) • (∫ t in 0..T, f (θ t ω) y)‖ ≤
      (L : ℝ) * δ := by
    rw [← smul_sub, ← intervalIntegral.integral_sub (horb_int x) (horb_int y), norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hT0.le)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := (L : ℝ) * δ) (f := fun t ↦ f (θ t ω) x - f (θ t ω) y) fun t _ ↦ by
        rw [← dist_eq_norm]
        exact ((hLip (θ t ω)).dist_le_mul x hx y hyB).trans
          (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
    rw [sub_zero, abs_of_pos hT0] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [hT0.ne'])
  have h3 : ‖(∫ ω', f ω' y ∂(ν : Measure Ω)) - ∫ ω', f ω' x ∂(ν : Measure Ω)‖ ≤ (L : ℝ) * δ := by
    have hi : ∀ z : E, Integrable (fun ω' ↦ f ω' z) (ν : Measure Ω) := fun z ↦
      integrable_of_continuous_compact (hf_cont.comp (continuous_id.prodMk continuous_const)) _
    rw [← integral_sub (hi y) (hi x)]
    refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) * δ)
      (Filter.Eventually.of_forall fun ω' ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
    rw [norm_sub_rev, ← dist_eq_norm]
    exact ((hLip ω').dist_le_mul x hx y hyB).trans
      (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
  have hLδ : (L : ℝ) * δ < ε / 3 :=
    (mul_lt_mul_of_pos_right (lt_add_one (L : ℝ)) (by dsimp [δ]; positivity)).trans_eq
      (by dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < (L : ℝ) + 1).ne'])
  let d₁ : E := (1 / T) • (∫ t in 0..T, f (θ t ω) x) - (1 / T) • (∫ t in 0..T, f (θ t ω) y)
  let d₂ : E := (1 / T) • (∫ t in 0..T, f (θ t ω) y) - ∫ ω', f ω' y ∂(ν : Measure Ω)
  let d₃ : E := (∫ ω', f ω' y ∂(ν : Measure Ω)) - ∫ ω', f ω' x ∂(ν : Measure Ω)
  have hsum : (1 / T) • (∫ t in 0..T, f (θ t ω) x) - ∫ ω', f ω' x ∂(ν : Measure Ω) =
      d₁ + (d₂ + d₃) := by dsimp [d₁, d₂, d₃]; abel
  have hd₂ : ‖d₂‖ < ε / 3 := hT_bd y T hT_y ω
  calc ‖(1 / T) • (∫ t in 0..T, f (θ t ω) x) - ∫ ω', f ω' x ∂(ν : Measure Ω)‖
      = ‖d₁ + (d₂ + d₃)‖ := by rw [hsum]
    _ ≤ ‖d₁‖ + ‖d₂ + d₃‖ := norm_add_le d₁ (d₂ + d₃)
    _ ≤ ‖d₁‖ + (‖d₂‖ + ‖d₃‖) := add_le_add le_rfl (norm_add_le d₂ d₃)
    _ < ε := by linarith [h1, hd₂, h3, hLδ]

end UniqueErgodicityUKBM
end UKBMAveraging

/-! ## 4. Conditional Fixed-Block Comparison under Averaging -/

section AveragedBlockComparison
variable {Ω E : Type*}

section Definitions
variable [NormedAddCommGroup E]

/-- Recursive **discrete fiberwise exact-step reachable set** for a general fiber map
`Φ : Ω → E → E` over base step map `θ_h : Ω → Ω`. -/
def naDiscreteMapExactReachable (Φ : Ω → E → E) (θ_h : Ω → Ω) (ε : ℝ) (S : Set (Ω × E)) :
    ℕ → Set (Ω × E)
  | 0 => S
  | k + 1 => if 0 < ε then
      { q | ∃ p ∈ naDiscreteMapExactReachable Φ θ_h ε S k,
        q.1 = θ_h p.1 ∧ ‖q.2 - Φ p.1 p.2‖ < ε }
    else if ε = 0 then
      (fun p : Ω × E ↦ (θ_h p.1, Φ p.1 p.2)) '' naDiscreteMapExactReachable Φ θ_h ε S k
    else ∅

/-- Zero-step evaluation of `naDiscreteMapExactReachable`. -/
@[simp, grind =] theorem naDiscreteMapExactReachable_zero (Φ : Ω → E → E) (θ_h : Ω → Ω) (ε : ℝ)
    (S : Set (Ω × E)) : naDiscreteMapExactReachable Φ θ_h ε S 0 = S := by rfl

/-- Positive-radius successor step of `naDiscreteMapExactReachable`. -/
theorem naDiscreteMapExactReachable_succ_of_pos (Φ : Ω → E → E) (θ_h : Ω → Ω) {ε : ℝ}
    (hε : 0 < ε) (S : Set (Ω × E)) (k : ℕ) :
    naDiscreteMapExactReachable Φ θ_h ε S (k + 1) =
      { q | ∃ p ∈ naDiscreteMapExactReachable Φ θ_h ε S k,
        q.1 = θ_h p.1 ∧ ‖q.2 - Φ p.1 p.2‖ < ε } := by
  simp [naDiscreteMapExactReachable, hε]

/-- Zero-radius successor step of `naDiscreteMapExactReachable`. -/
@[simp] theorem naDiscreteMapExactReachable_succ_zero (Φ : Ω → E → E) (θ_h : Ω → Ω)
    (S : Set (Ω × E)) (k : ℕ) :
    naDiscreteMapExactReachable Φ θ_h 0 S (k + 1) =
      (fun p : Ω × E ↦ (θ_h p.1, Φ p.1 p.2)) '' naDiscreteMapExactReachable Φ θ_h 0 S k := by
  simp [naDiscreteMapExactReachable]

/-- Negative-radius successor step of `naDiscreteMapExactReachable`. -/
theorem naDiscreteMapExactReachable_succ_of_neg (Φ : Ω → E → E) (θ_h : Ω → Ω) {ε : ℝ}
    (hε : ε < 0) (S : Set (Ω × E)) (k : ℕ) :
    naDiscreteMapExactReachable Φ θ_h ε S (k + 1) = ∅ := by
  simp [naDiscreteMapExactReachable, not_lt_of_gt hε, hε.ne]

/-- Unrestricted **discrete fiberwise reachable set** for `(θ_h, Φ)`. -/
def naDiscreteMapReachable (Φ : Ω → E → E) (θ_h : Ω → Ω) (ε : ℝ) (S : Set (Ω × E)) :
    Set (Ω × E) :=
  ⋃ k : ℕ, naDiscreteMapExactReachable Φ θ_h ε S k

/-- Defining equality for `naDiscreteMapReachable`. -/
theorem naDiscreteMapReachable_def (Φ : Ω → E → E) (θ_h : Ω → Ω) (ε : ℝ) (S : Set (Ω × E)) :
    naDiscreteMapReachable Φ θ_h ε S = ⋃ k : ℕ, naDiscreteMapExactReachable Φ θ_h ε S k := by rfl

/-- Exact agreement between `naDiscreteMapReachable` for `Φ = naFlow θ f hcont hL h` and
`naDiscreteReachableSet`. -/
@[simp] theorem naDiscreteMapReachable_naFlow_eq [TopologicalSpace Ω] [NormedSpace ℝ E]
    [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E) (hcont : Continuous (Function.uncurry f))
    {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω)) (ε h : ℝ) (S : Set (Ω × E)) :
    naDiscreteMapReachable (naFlow θ f hcont hL h) (θ h) ε S =
      naDiscreteReachableSet θ f hcont hL ε h S := by
  rw [naDiscreteMapReachable_def, naDiscreteReachableSet_def]
  congr 1; ext k : 1
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases lt_trichotomy ε 0 with hneg | rfl | hpos
    · rw [naDiscreteMapExactReachable_succ_of_neg _ _ hneg,
        naDiscreteExactReachable_succ_of_neg θ f hcont hL hneg]
    · rw [naDiscreteMapExactReachable_succ_zero, naDiscreteExactReachable_succ_zero, ih]
      rfl
    · rw [naDiscreteMapExactReachable_succ_of_pos _ _ hpos,
        naDiscreteExactReachable_succ_of_pos θ f hcont hL hpos, ih]

/-- For an autonomous fiber map `F : E → E` over a surjective base step `θ_h`, the fiberwise
discrete reachable set from `univ ×ˢ S₀` equals `univ ×ˢ discreteReachableSet F ε S₀`. -/
theorem naDiscreteMapReachable_const_eq {F : E → E} {θ_h : Ω → Ω} (hsurj : Surjective θ_h)
    (ε : ℝ) (S₀ : Set E) : naDiscreteMapReachable (fun _ ↦ F) θ_h ε (univ ×ˢ S₀) =
      univ ×ˢ discreteReachableSet F ε S₀ := by
  have hstep : ∀ k : ℕ, naDiscreteMapExactReachable (fun _ ↦ F) θ_h ε (univ ×ˢ S₀) k =
      univ ×ˢ discreteExactReachable F ε S₀ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases lt_trichotomy ε 0 with hneg | rfl | hpos
      · rw [naDiscreteMapExactReachable_succ_of_neg _ _ hneg,
          discreteExactReachable_succ_of_neg F hneg, prod_empty]
      · rw [naDiscreteMapExactReachable_succ_zero, discreteExactReachable_succ_zero, ih]
        ext ⟨ω, y⟩; simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists]
        exact ⟨fun ⟨_, x, hx, hpair⟩ ↦ ⟨x, hx, (Prod.mk.inj hpair).2⟩,
          fun ⟨x, hx, hy⟩ ↦ let ⟨ω', hω'⟩ := hsurj ω; ⟨ω', x, hx, Prod.ext hω' hy⟩⟩
      · rw [naDiscreteMapExactReachable_succ_of_pos _ _ hpos,
          discreteExactReachable_succ_of_pos F hpos, ih]
        ext ⟨ω, y⟩; simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_iUnion₂,
          mem_ball, dist_eq_norm, Prod.exists]
        exact ⟨fun ⟨_, x, hx, _, hy⟩ ↦ ⟨x, hx, hy⟩,
          fun ⟨x, hx, hy⟩ ↦ let ⟨ω', hω'⟩ := hsurj ω; ⟨ω', x, hx, hω'.symm, hy⟩⟩
  rw [naDiscreteMapReachable_def, discreteReachableSet_def]
  ext ⟨ω, y⟩; simp [hstep]

/-- Monotonicity of `naDiscreteMapExactReachable` in `ε` and `S`. -/
theorem naDiscreteMapExactReachable_mono {Φ : Ω → E → E} {θ_h : Ω → Ω} {ε₁ ε₂ : ℝ}
    {S₁ S₂ : Set (Ω × E)} (hε : ε₁ ≤ ε₂) (hS : S₁ ⊆ S₂) (k : ℕ) :
    naDiscreteMapExactReachable Φ θ_h ε₁ S₁ k ⊆ naDiscreteMapExactReachable Φ θ_h ε₂ S₂ k := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rcases lt_trichotomy ε₁ 0 with hneg | rfl | hpos
    · rw [naDiscreteMapExactReachable_succ_of_neg _ _ hneg]; exact empty_subset _
    · rcases hε.eq_or_lt with rfl | hpos₂
      · rw [naDiscreteMapExactReachable_succ_zero, naDiscreteMapExactReachable_succ_zero]
        exact image_mono ih
      · rw [naDiscreteMapExactReachable_succ_zero,
          naDiscreteMapExactReachable_succ_of_pos _ _ hpos₂]
        rintro _ ⟨p, hp, rfl⟩; exact ⟨p, ih hp, rfl, by simp [hpos₂]⟩
    · rw [naDiscreteMapExactReachable_succ_of_pos _ _ hpos,
        naDiscreteMapExactReachable_succ_of_pos _ _ (hpos.trans_le hε)]
      exact fun _ ⟨p, hp, h1, h2⟩ ↦ ⟨p, ih hp, h1, h2.trans_le hε⟩

/-- Monotonicity of `naDiscreteMapReachable` in `ε` and `S`. -/
theorem naDiscreteMapReachable_mono {Φ : Ω → E → E} {θ_h : Ω → Ω} {ε₁ ε₂ : ℝ}
    {S₁ S₂ : Set (Ω × E)} (hε : ε₁ ≤ ε₂) (hS : S₁ ⊆ S₂) :
    naDiscreteMapReachable Φ θ_h ε₁ S₁ ⊆ naDiscreteMapReachable Φ θ_h ε₂ S₂ :=
  iUnion_mono fun k ↦ naDiscreteMapExactReachable_mono hε hS k

variable [TopologicalSpace Ω]

/-- Extended-real **nonautonomous fiberwise discrete block intensity**
$\mu_{h, B}^{\mathrm{na}}(S) \in [0, \infty]$ relative to trapping block `Ω × B`. -/
def naDiscreteBlockIntensityENNReal (Φ : Ω → E → E) (θ_h : Ω → Ω) (B : Set E)
    (S : Set (Ω × E)) : ℝ≥0∞ :=
  sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
    closure (naDiscreteMapReachable Φ θ_h ε S) ⊆ univ ×ˢ interior B }

/-- Defining equality for `naDiscreteBlockIntensityENNReal`. -/
theorem naDiscreteBlockIntensityENNReal_def (Φ : Ω → E → E) (θ_h : Ω → Ω) (B : Set E)
    (S : Set (Ω × E)) :
    naDiscreteBlockIntensityENNReal Φ θ_h B S =
      sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
        closure (naDiscreteMapReachable Φ θ_h ε S) ⊆ univ ×ˢ interior B } := by rfl

/-- Real-valued **nonautonomous fiberwise discrete block intensity**
$\mu_{h, B}^{\mathrm{na}}(S)$. -/
def naDiscreteBlockIntensity (Φ : Ω → E → E) (θ_h : Ω → Ω) (B : Set E) (S : Set (Ω × E)) : ℝ :=
  (naDiscreteBlockIntensityENNReal Φ θ_h B S).toReal

/-- Defining equality for `naDiscreteBlockIntensity`. -/
theorem naDiscreteBlockIntensity_def (Φ : Ω → E → E) (θ_h : Ω → Ω) (B : Set E) (S : Set (Ω × E)) :
    naDiscreteBlockIntensity Φ θ_h B S =
      (naDiscreteBlockIntensityENNReal Φ θ_h B S).toReal := by rfl

/-- Nonnegativity of `naDiscreteBlockIntensity`. -/
theorem naDiscreteBlockIntensity_nonneg (Φ : Ω → E → E) (θ_h : Ω → Ω) (B : Set E)
    (S : Set (Ω × E)) : 0 ≤ naDiscreteBlockIntensity Φ θ_h B S := ENNReal.toReal_nonneg

/-- Finiteness of `naDiscreteBlockIntensityENNReal` when `B` is compact, `S` is nonempty, and `E`
is a nontrivial real normed space. -/
theorem naDiscreteBlockIntensityENNReal_lt_top [NormedSpace ℝ E] [Nontrivial E]
    (Φ : Ω → E → E) (θ_h : Ω → Ω) {B : Set E} (hB : IsCompact B) {S : Set (Ω × E)}
    (hS : S.Nonempty) : naDiscreteBlockIntensityENNReal Φ θ_h B S < ⊤ := by
  obtain ⟨⟨ω₀, x₀⟩, hp₀⟩ := hS
  obtain ⟨R, hB_sub⟩ := hB.isBounded.subset_closedBall (Φ ω₀ x₀)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let M : ℝ := max R 0 + 1
  refine (sSup_le ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
  rintro _ ⟨ε, _, rfl, hsub⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hgt
  have hε_pos : 0 < ε := (by positivity : (0 : ℝ) < M).trans hgt
  let y : E := Φ ω₀ x₀ + ((max R 0 + 1 / 2) / ‖v‖) • v
  have hy_eq : ‖y - Φ ω₀ x₀‖ = max R 0 + 1 / 2 := by
    dsimp [y]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']
  have hmem1 : (θ_h ω₀, y) ∈ naDiscreteMapReachable Φ θ_h ε S := mem_iUnion.mpr ⟨1, by
    rw [naDiscreteMapExactReachable_succ_of_pos _ _ hε_pos]
    exact ⟨(ω₀, x₀), hp₀, rfl, by rw [hy_eq]; dsimp [M] at hgt; linarith⟩⟩
  have hy_le_R : ‖y - Φ ω₀ x₀‖ ≤ R := by
    simpa [dist_eq_norm] using
      mem_closedBall.mp (hB_sub (interior_subset (hsub (subset_closure hmem1)).2))
  linarith [le_max_left R 0]

end Definitions

section BlockComparisonTheorems
variable [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [TopologicalSpace Ω] [CompactSpace Ω] [NormedSpace ℝ E] in
private lemma step_transfer_from_graph {Φ₁ Φ₂ : Ω → E → E} {θ_h : Ω → Ω} {B : Set E}
    {a₁ a₂ : Ω → E} {Δ_h M_h η : ℝ} (hΔ0 : 0 ≤ Δ_h) (hM0 : 0 ≤ M_h) (hη0 : 0 ≤ η)
    (hΔ : ∀ ω, ∀ x ∈ B, ‖Φ₁ ω x - Φ₂ ω x‖ ≤ Δ_h)
    (hseed : ∀ ω, ‖Φ₁ ω (a₁ ω) - Φ₂ ω (a₂ ω)‖ ≤ Δ_h + M_h * η) {ε : ℝ} (hε : 0 < ε)
    (hstay : naDiscreteMapReachable Φ₁ θ_h (ε + Δ_h + M_h * η) (invariantGraphSet a₁) ⊆
      univ ×ˢ interior B) :
    ∀ k : ℕ, naDiscreteMapExactReachable Φ₂ θ_h ε (invariantGraphSet a₂) (k + 1) ⊆
      naDiscreteMapExactReachable Φ₁ θ_h (ε + Δ_h + M_h * η) (invariantGraphSet a₁) (k + 1) := by
  have hε' : 0 < ε + Δ_h + M_h * η := by positivity
  intro k; induction k with
  | zero =>
    rw [naDiscreteMapExactReachable_succ_of_pos _ _ hε,
      naDiscreteMapExactReachable_succ_of_pos _ _ hε']
    rintro q ⟨⟨ω, x⟩, hp, hq1, hq2⟩
    rw [naDiscreteMapExactReachable_zero, mem_invariantGraphSet_iff] at hp; dsimp at hp hq1 hq2
    subst hp; refine ⟨(ω, a₁ ω), rfl, hq1, ?_⟩
    calc ‖q.2 - Φ₁ ω (a₁ ω)‖
        ≤ ‖q.2 - Φ₂ ω (a₂ ω)‖ + ‖Φ₁ ω (a₁ ω) - Φ₂ ω (a₂ ω)‖ := by
          rw [norm_sub_rev (Φ₁ ω (a₁ ω))]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε + (Δ_h + M_h * η) := add_lt_add_of_lt_of_le hq2 (hseed ω)
      _ = ε + Δ_h + M_h * η := by ring
  | succ k ih =>
    rw [naDiscreteMapExactReachable_succ_of_pos _ _ hε,
      naDiscreteMapExactReachable_succ_of_pos _ _ hε']
    rintro q ⟨p, hp, hq1, hq2⟩
    have hp₁ := ih hp
    refine ⟨p, hp₁, hq1, ?_⟩
    calc ‖q.2 - Φ₁ p.1 p.2‖
        ≤ ‖q.2 - Φ₂ p.1 p.2‖ + ‖Φ₁ p.1 p.2 - Φ₂ p.1 p.2‖ := by
          rw [norm_sub_rev (Φ₁ p.1 p.2)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε + Δ_h := add_lt_add_of_lt_of_le hq2
          (hΔ p.1 p.2 (interior_subset (hstay (mem_iUnion.mpr ⟨k + 1, hp₁⟩)).2))
      _ ≤ ε + Δ_h + M_h * η := le_add_of_nonneg_right (mul_nonneg hM0 hη0)

omit [CompactSpace Ω] [NormedSpace ℝ E] in
private lemma naDiscreteBlockIntensity_eq_zero_of_forall_subset {Φ : Ω → E → E} {θ_h : Ω → Ω}
    {B : Set E} {S : Set (Ω × E)}
    (h : ∀ r ≥ 0, closure (naDiscreteMapReachable Φ θ_h r S) ⊆ univ ×ˢ interior B) :
    naDiscreteBlockIntensity Φ θ_h B S = 0 := by
  have htop : naDiscreteBlockIntensityENNReal Φ θ_h B S = ⊤ := eq_top_iff.mpr <|
    le_sSup_iff.mpr fun b hb ↦ by
      by_contra! hlt
      have hle : ENNReal.ofReal (b.toReal + 1) ≤ ENNReal.ofReal b.toReal :=
        (hb ⟨b.toReal + 1, by positivity, rfl, h _ (by positivity)⟩).trans_eq
          (ENNReal.ofReal_toReal hlt.ne_top).symm
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one b.toReal)).not_ge hle
  rw [naDiscreteBlockIntensity_def, htop, ENNReal.toReal_top]

private lemma blockIntensity_sub_le_core {Φ₁ Φ₂ : Ω → E → E} {θ_h : Ω → Ω} {B : Set E}
    (hB : IsCompact B) {a₁ a₂ : Ω → E} (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (ha₁B : ∀ ω, a₁ ω ∈ interior B) (ha₂B : ∀ ω, a₂ ω ∈ interior B)
    {Δ_h M_h η : ℝ} (hΔ0 : 0 ≤ Δ_h) (hM0 : 0 ≤ M_h) (hη0 : 0 ≤ η)
    (hΔ : ∀ ω, ∀ x ∈ B, ‖Φ₁ ω x - Φ₂ ω x‖ ≤ Δ_h)
    (hseed : ∀ ω, ‖Φ₁ ω (a₁ ω) - Φ₂ ω (a₂ ω)‖ ≤ Δ_h + M_h * η) :
    |naDiscreteBlockIntensity Φ₁ θ_h B (invariantGraphSet a₁) -
      naDiscreteBlockIntensity Φ₂ θ_h B (invariantGraphSet a₂)| ≤ Δ_h + M_h * η := by
  by_cases hΩ : Nonempty Ω
  · by_cases hE : Nontrivial E
    · have hfin₁ := naDiscreteBlockIntensityENNReal_lt_top Φ₁ θ_h hB (invariantGraphSet_nonempty a₁)
      have hfin₂ := naDiscreteBlockIntensityENNReal_lt_top Φ₂ θ_h hB (invariantGraphSet_nonempty a₂)
      have hhalf : ∀ {Ψ₁ Ψ₂ : Ω → E → E} {g₁ g₂ : Ω → E}, Continuous g₂ →
          (∀ ω, g₂ ω ∈ interior B) → (∀ ω, ∀ x ∈ B, ‖Ψ₁ ω x - Ψ₂ ω x‖ ≤ Δ_h) →
          (∀ ω, ‖Ψ₁ ω (g₁ ω) - Ψ₂ ω (g₂ ω)‖ ≤ Δ_h + M_h * η) →
          naDiscreteBlockIntensityENNReal Ψ₂ θ_h B (invariantGraphSet g₂) < ⊤ →
          naDiscreteBlockIntensity Ψ₁ θ_h B (invariantGraphSet g₁) - (Δ_h + M_h * η) ≤
            naDiscreteBlockIntensity Ψ₂ θ_h B (invariantGraphSet g₂) := by
        intro Ψ₁ Ψ₂ g₁ g₂ hg₂ hg₂B hΔ' hseed' hfin_Ψ₂
        refine le_of_forall_lt_imp_le_of_dense fun ε hlt ↦ ?_
        rcases le_or_gt ε 0 with hε0 | hε_pos
        · exact hε0.trans (naDiscreteBlockIntensity_nonneg _ _ _ _)
        · have hε'_lt : ε + Δ_h + M_h * η <
              naDiscreteBlockIntensity Ψ₁ θ_h B (invariantGraphSet g₁) := by linarith
          have hfin_Ψ₁ : naDiscreteBlockIntensityENNReal Ψ₁ θ_h B (invariantGraphSet g₁) ≠ ⊤ :=
            fun htop ↦ by
              rw [naDiscreteBlockIntensity_def, htop, ENNReal.toReal_top] at hε'_lt
              linarith [mul_nonneg hM0 hη0]
          obtain ⟨_, ⟨ε₁, _, rfl, hsub₁⟩, hlt₁⟩ := lt_sSup_iff.mp
            ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin_Ψ₁).mpr hε'_lt)
          have hle_ε₁ : ε + Δ_h + M_h * η ≤ ε₁ :=
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt₁).le
          have hcl₁ : closure (naDiscreteMapReachable Ψ₁ θ_h (ε + Δ_h + M_h * η)
              (invariantGraphSet g₁)) ⊆ univ ×ˢ interior B :=
            (closure_mono (naDiscreteMapReachable_mono hle_ε₁ Subset.rfl)).trans hsub₁
          have htr := step_transfer_from_graph hΔ0 hM0 hη0 hΔ' hseed' hε_pos
            (subset_closure.trans hcl₁)
          have hunion : naDiscreteMapReachable Ψ₂ θ_h ε (invariantGraphSet g₂) =
              invariantGraphSet g₂ ∪
                ⋃ k : ℕ, naDiscreteMapExactReachable Ψ₂ θ_h ε (invariantGraphSet g₂) (k + 1) := by
            ext q; simp only [naDiscreteMapReachable_def, mem_iUnion, mem_union]
            exact ⟨fun ⟨k, hk⟩ ↦ by
                cases k with | zero => exact Or.inl hk | succ k => exact Or.inr ⟨k, hk⟩,
              fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩⟩
          have hcl_g₂ : closure (invariantGraphSet g₂) ⊆ univ ×ˢ interior B :=
            (closure_minimal (t := univ ×ˢ range g₂)
              (fun p hp ↦ ⟨trivial, p.1, (mem_invariantGraphSet_iff.mp hp).symm⟩)
              (isClosed_univ.prod (isCompact_range hg₂).isClosed)).trans
                (prod_mono Subset.rfl (range_subset_iff.mpr hg₂B))
          have hcl_pos : closure (⋃ k : ℕ, naDiscreteMapExactReachable Ψ₂ θ_h ε
              (invariantGraphSet g₂) (k + 1)) ⊆ univ ×ˢ interior B :=
            (closure_mono (iUnion_subset fun k ↦ (htr k).trans
              (subset_iUnion (naDiscreteMapExactReachable Ψ₁ θ_h (ε + Δ_h + M_h * η)
                (invariantGraphSet g₁)) (k + 1)))).trans hcl₁
          exact (ENNReal.ofReal_le_iff_le_toReal hfin_Ψ₂.ne).mp (le_sSup ⟨ε, hε_pos.le, rfl, by
            rw [hunion, closure_union]; exact union_subset hcl_g₂ hcl_pos⟩)
      have hb1 := hhalf ha₂ ha₂B hΔ hseed hfin₂
      have hb2 := hhalf ha₁ ha₁B (fun ω x hx ↦ by rw [norm_sub_rev]; exact hΔ ω x hx)
        (fun ω ↦ by rw [norm_sub_rev]; exact hseed ω) hfin₁
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨ω₀⟩ := hΩ
      have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
      have hall : ∀ Φ g r (_ : 0 ≤ r), closure (naDiscreteMapReachable Φ θ_h r g) ⊆
          univ ×ˢ interior B := fun _ _ _ _ p _ ↦ ⟨trivial, hsub.elim p.2 (a₁ ω₀) ▸ ha₁B ω₀⟩
      rw [naDiscreteBlockIntensity_eq_zero_of_forall_subset (hall _ _),
        naDiscreteBlockIntensity_eq_zero_of_forall_subset (hall _ _), sub_self, abs_zero]
      positivity
  · have hE : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have hall : ∀ Φ g r (_ : 0 ≤ r), closure (naDiscreteMapReachable Φ θ_h r g) ⊆
        univ ×ˢ interior B := fun _ _ _ _ ⟨ω, _⟩ _ ↦ hE.elim ω
    rw [naDiscreteBlockIntensity_eq_zero_of_forall_subset (hall _ _),
      naDiscreteBlockIntensity_eq_zero_of_forall_subset (hall _ _), sub_self, abs_zero]
    positivity

/-- **Conditional fixed-block comparison**: if `B` is compact, continuous graphs `a₁, a₂` lie in
`interior B`, `Φ₁ ω` is uniformly `M_h`-Lipschitz on `B`, `‖Φ₁ ω x - Φ₂ ω x‖ ≤ Δ_h` on `Ω × B`,
and `‖a₁ ω - a₂ ω‖ ≤ η` on `Ω`, then the fiberwise discrete block intensities differ by at most
`Δ_h + M_h * η` (with no Lipschitz assumption on `Φ₂`). -/
theorem abs_naDiscreteBlockIntensity_sub_le {Φ₁ Φ₂ : Ω → E → E} {θ_h : Ω → Ω} {B : Set E}
    (hB : IsCompact B) {a₁ a₂ : Ω → E} (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
    (ha₁B : ∀ ω, a₁ ω ∈ interior B) (ha₂B : ∀ ω, a₂ ω ∈ interior B) {M_h : ℝ≥0}
    (hLip₁ : ∀ ω, LipschitzOnWith M_h (Φ₁ ω) B) {Δ_h η : ℝ} (hΔ0 : 0 ≤ Δ_h) (hη0 : 0 ≤ η)
    (hΔ : ∀ ω, ∀ x ∈ B, ‖Φ₁ ω x - Φ₂ ω x‖ ≤ Δ_h) (hη : ∀ ω, ‖a₁ ω - a₂ ω‖ ≤ η) :
    |naDiscreteBlockIntensity Φ₁ θ_h B (invariantGraphSet a₁) -
      naDiscreteBlockIntensity Φ₂ θ_h B (invariantGraphSet a₂)| ≤ Δ_h + (M_h : ℝ) * η := by
  refine blockIntensity_sub_le_core hB ha₁ ha₂ ha₁B ha₂B hΔ0 M_h.coe_nonneg hη0 hΔ fun ω ↦ ?_
  calc ‖Φ₁ ω (a₁ ω) - Φ₂ ω (a₂ ω)‖
      ≤ ‖Φ₁ ω (a₁ ω) - Φ₁ ω (a₂ ω)‖ + ‖Φ₁ ω (a₂ ω) - Φ₂ ω (a₂ ω)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M_h : ℝ) * ‖a₁ ω - a₂ ω‖ + Δ_h := add_le_add
        (by simpa [dist_eq_norm] using
          (hLip₁ ω).dist_le_mul (a₁ ω) (interior_subset (ha₁B ω)) (a₂ ω) (interior_subset (ha₂B ω)))
        (hΔ ω (a₂ ω) (interior_subset (ha₂B ω)))
    _ ≤ Δ_h + (M_h : ℝ) * η := by linarith [mul_le_mul_of_nonneg_left (hη ω) M_h.coe_nonneg]

/-- **Averaged block intensity comparison**: specialization of `abs_naDiscreteBlockIntensity_sub_le`
to the nonautonomous cocycle `naFlow θ f hcont hL h` with graph `a` and the autonomous averaged flow
`forwardFlow fBar h` with constant graph `aBar`. -/
theorem abs_naDiscreteBlockIntensity_averaged_sub_le [CompleteSpace E] (θ : Flow ℝ Ω)
    (f : Ω → E → E) (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0}
    (hL : ∀ ω, LipschitzWith L (f ω)) (fBar : E → E) {h : ℝ} {B : Set E} (hB : IsCompact B)
    {a : Ω → E} (ha : Continuous a) {aBar : E} (haB : ∀ ω, a ω ∈ interior B)
    (haBarB : aBar ∈ interior B) {M_h : ℝ≥0}
    (hLip₁ : ∀ ω, LipschitzOnWith M_h (naFlow θ f hcont hL h ω) B) {Δ_h η : ℝ}
    (hΔ0 : 0 ≤ Δ_h) (hη0 : 0 ≤ η)
    (hΔ : ∀ ω, ∀ x ∈ B, ‖naFlow θ f hcont hL h ω x - forwardFlow fBar h x‖ ≤ Δ_h)
    (hη : ∀ ω, ‖a ω - aBar‖ ≤ η) :
    |naDiscreteBlockIntensity (naFlow θ f hcont hL h) (θ h) B (invariantGraphSet a) -
      naDiscreteBlockIntensity (fun _ ↦ forwardFlow fBar h) (θ h) B
        (invariantGraphSet (fun _ ↦ aBar))| ≤ Δ_h + (M_h : ℝ) * η :=
  abs_naDiscreteBlockIntensity_sub_le hB ha continuous_const haB (fun _ ↦ haBarB) hLip₁ hΔ0 hη0
    hΔ hη

/-- **Fixed-seed block intensity comparison**: when both discrete block intensities are initiated
from the same continuous graph `a` inside `interior B`, the term `M_h * η` vanishes and no Lipschitz
constant `M_h` is required. -/
theorem abs_naDiscreteBlockIntensity_same_graph_sub_le {Φ₁ Φ₂ : Ω → E → E} {θ_h : Ω → Ω}
    {B : Set E} (hB : IsCompact B) {a : Ω → E} (ha : Continuous a) (haB : ∀ ω, a ω ∈ interior B)
    {Δ_h : ℝ} (hΔ0 : 0 ≤ Δ_h) (hΔ : ∀ ω, ∀ x ∈ B, ‖Φ₁ ω x - Φ₂ ω x‖ ≤ Δ_h) :
    |naDiscreteBlockIntensity Φ₁ θ_h B (invariantGraphSet a) -
      naDiscreteBlockIntensity Φ₂ θ_h B (invariantGraphSet a)| ≤ Δ_h := by
  simpa using blockIntensity_sub_le_core hB ha ha haB haB hΔ0 le_rfl le_rfl hΔ
    fun ω ↦ by simpa using hΔ ω (a ω) (interior_subset (haB ω))

end BlockComparisonTheorems
end AveragedBlockComparison

/-! ## 5. Local Agreement vs Global Intensity: Counterexample and Smooth Repairs -/

section LocalAgreementVsGlobalIntensity

/-- **Counterexample to unit-interval smooth agreement with unit barrier**: if `f₁ : ℝ → ℝ` is
differentiable at `1` and satisfies `f₁ x = -x` for all `x ∈ [-1, 1]`, then for every `b₁ > 1` there
exists `x ∈ (1, b₁)` with `1 < -f₁ x`. -/
theorem exists_mem_Ioo_one_lt_neg_of_differentiableAt_one {f₁ : ℝ → ℝ}
    (hdiff : DifferentiableAt ℝ f₁ 1) (hagree : ∀ x ∈ Icc (-1 : ℝ) 1, f₁ x = -x) {b₁ : ℝ}
    (hb₁ : 1 < b₁) : ∃ x ∈ Ioo 1 b₁, 1 < -f₁ x := by
  let g : ℝ → ℝ := fun x ↦ -f₁ x
  have hg_left : HasDerivWithinAt g 1 (Icc 0 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).hasDerivWithinAt).congr
      (fun x hx ↦ by simp [g, hagree x ⟨by linarith [hx.1], hx.2⟩])
      (by simp [g, hagree 1 ⟨by norm_num, le_rfl⟩])
  have hg_deriv : HasDerivAt g (-deriv f₁ 1) 1 := hdiff.hasDerivAt.fun_neg
  have h1_eq : -deriv f₁ 1 = 1 :=
    UniqueDiffWithinAt.eq_deriv (Icc 0 1)
      (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 1 ⟨zero_le_one, le_rfl⟩)
      hg_deriv.hasDerivWithinAt hg_left
  rw [h1_eq] at hg_deriv
  have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
    (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.mpr ht.out.ne')
  obtain ⟨t, ht1, ht2⟩ := ((hsl.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (Ioo_mem_nhdsGT (sub_pos.mpr hb₁))).exists
  have hgt : 1 / 2 < t⁻¹ * (g (1 + t) - g 1) := by simpa [smul_eq_mul] using ht1
  have hg1 : g 1 = 1 := by simp [g, hagree 1 ⟨by norm_num, le_rfl⟩]
  have hpos_diff : t / 2 < g (1 + t) - 1 := by
    have := mul_lt_mul_of_pos_left hgt ht2.1
    rwa [← mul_assoc, mul_inv_cancel₀ ht2.1.ne', one_mul, hg1, mul_one_div] at this
  exact ⟨1 + t, ⟨by linarith [ht2.1], by linarith [ht2.2]⟩, by
    dsimp [g] at hpos_diff; linarith [ht2.1]⟩

/-- If `f₁ : ℝ → ℝ` is differentiable at `1`, continuous on `[0, b₁]` (`b₁ > 1`), and agrees with
`-x` on `[-1, 1]`, then `1 < sSup ((fun x ↦ -f₁ x) '' Icc 0 b₁)` (so the maximum cannot equal `1`).
-/
theorem not_max_neg_eq_one_of_differentiableAt_one {f₁ : ℝ → ℝ}
    (hdiff : DifferentiableAt ℝ f₁ 1) (hagree : ∀ x ∈ Icc (-1 : ℝ) 1, f₁ x = -x) {b₁ : ℝ}
    (hb₁ : 1 < b₁) (hcont : ContinuousOn f₁ (Icc 0 b₁)) :
    1 < sSup ((fun x ↦ -f₁ x) '' Icc 0 b₁) ∧ sSup ((fun x ↦ -f₁ x) '' Icc 0 b₁) ≠ 1 := by
  obtain ⟨x, hx, h1x⟩ := exists_mem_Ioo_one_lt_neg_of_differentiableAt_one hdiff hagree hb₁
  have hlt : 1 < sSup ((fun x ↦ -f₁ x) '' Icc 0 b₁) :=
    h1x.trans_le <| le_csSup (isCompact_Icc.image_of_continuousOn hcont.neg).bddAbove
      ⟨x, ⟨by linarith [hx.1], hx.2.le⟩, rfl⟩
  exact ⟨hlt, hlt.ne'⟩

/-- Smooth (`ContDiff ℝ (⊤ : ℕ∞)`) parametrized scalar vector field agreeing identically with `-x`
on `(-∞, θ]`, possessing attracting equilibrium `0` (`f'(0) = -1`), right basin boundary
`μ + 1 / 2`, and exact global intensity `μ` for every `0 < θ < μ`. -/
def localAgreementField (θ μ x : ℝ) : ℝ :=
  -(μ + (x - μ) * (1 - Real.smoothTransition ((x - θ) / (μ - θ))) -
    2 * μ * Real.smoothTransition (x - μ))

/-- Defining equality for `localAgreementField`. -/
theorem localAgreementField_def (θ μ x : ℝ) :
    localAgreementField θ μ x =
      -(μ + (x - μ) * (1 - Real.smoothTransition ((x - θ) / (μ - θ))) -
        2 * μ * Real.smoothTransition (x - μ)) := by rfl

/-- `localAgreementField θ μ` is `C^∞` (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem contDiff_localAgreementField (θ μ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (localAgreementField θ μ) := by
  unfold localAgreementField
  refine (contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))) |>.sub
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)))).neg

/-- For `0 < θ < μ` and `x ≤ θ`, `localAgreementField θ μ x = -x`. -/
theorem localAgreementField_of_le {θ μ x : ℝ} (hθμ : θ < μ) (hx : x ≤ θ) :
    localAgreementField θ μ x = -x := by
  rw [localAgreementField_def, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hθμ).le),
    Real.smoothTransition.zero_of_nonpos (by linarith : x - μ ≤ 0)]
  ring

/-- For `0 < θ < μ` and `x ≥ μ + 1`, `localAgreementField θ μ x = μ`. -/
theorem localAgreementField_of_ge {θ μ x : ℝ} (hθμ : θ < μ) (hx : μ + 1 ≤ x) :
    localAgreementField θ μ x = μ := by
  rw [localAgreementField_def, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hθμ)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - μ)]
  ring

private lemma smoothTransition_one_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]; field_simp [hp.ne']; ring

private lemma smoothTransition_lt_one_half {u : ℝ} (hu : u < 1 / 2) :
    Real.smoothTransition u < 1 / 2 := by
  rcases le_or_gt u 0 with hu0 | hupos
  · rw [Real.smoothTransition.zero_of_nonpos hu0]; norm_num
  · have hlt1 : expNegInvGlue u < expNegInvGlue (1 / 2) := by
      simp only [expNegInvGlue, not_le.mpr hupos, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, ↓reduceIte,
        Real.exp_lt_exp, neg_lt_neg_iff]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hupos).mpr hu
    have hlt : expNegInvGlue u < expNegInvGlue (1 - u) :=
      hlt1.trans_le (expNegInvGlue.monotone (by linarith : (1 / 2 : ℝ) ≤ 1 - u))
    rw [Real.smoothTransition, div_lt_iff₀ (Real.smoothTransition.pos_denom u)]
    linarith

/-- Complete dynamical and intensity characterization of `localAgreementField θ μ` for `0 < θ < μ`.
-/
theorem localAgreementField_spec {θ μ : ℝ} (hθ : 0 < θ) (hθμ : θ < μ) :
    ContDiff ℝ (⊤ : ℕ∞) (localAgreementField θ μ) ∧
      IsForwardComplete (localAgreementField θ μ) ∧
      (∀ x ∈ Icc (-θ) θ, localAgreementField θ μ x = -x) ∧
      deriv (localAgreementField θ μ) 0 = -1 ∧
      IsAttractor (localAgreementField θ μ) {0} ∧
      basin (localAgreementField θ μ) {0} = Iio (μ + 1 / 2) ∧
      continuousIntensity (localAgreementField θ μ) {0} = μ := by
  have hμ_pos : 0 < μ := hθ.trans hθμ
  let f := localAgreementField θ μ
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_localAgreementField θ μ
  obtain ⟨xMax, _, hmax_d⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : θ - 1 ≤ μ + 2))
    ((hsmooth.of_le (by simp) : ContDiff ℝ 1 f).continuous_deriv le_rfl).norm.continuousOn
  let M : ℝ≥0 := Real.toNNReal (max ‖deriv f xMax‖ 1)
  have hlip : LipschitzWith M f := lipschitzWith_of_nnNorm_deriv_le
    (hsmooth.differentiable (by simp)) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      rcases lt_or_ge x θ with hx_lt | hx_ge
      · have hd : HasDerivAt f (-1) x := ((hasDerivAt_id x).neg).congr_of_eventuallyEq (by
          filter_upwards [gt_mem_nhds hx_lt] with y hy; exact localAgreementField_of_le hθμ hy.le)
        rw [hd.deriv, norm_neg, norm_one]
        exact (le_max_right _ _).trans (Real.le_coe_toNNReal _)
      · rcases le_or_gt x (μ + 1) with hx_le | hx_gt
        · exact (hmax_d ⟨by linarith, by linarith⟩).trans
            ((le_max_left _ _).trans (Real.le_coe_toNNReal _))
        · have hd : HasDerivAt f 0 x := (hasDerivAt_const x μ).congr_of_eventuallyEq (by
            filter_upwards [lt_mem_nhds hx_gt] with y hy; exact localAgreementField_of_ge hθμ hy.le)
          rw [hd.deriv, norm_zero]; exact M.coe_nonneg
  have hfc : IsForwardComplete f := isForwardComplete_of_lipschitzWith hlip
  have hf0 : f 0 = 0 := by dsimp [f]; rw [localAgreementField_of_le hθμ hθ.le]; ring
  have hderiv0 : deriv f 0 = -1 := (((hasDerivAt_id (0 : ℝ)).neg).congr_of_eventuallyEq (by
    filter_upwards [gt_mem_nhds hθ] with y hy; exact localAgreementField_of_le hθμ hy.le)).deriv
  let b : ℝ := μ + 1 / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hfb : f b = 0 := by
    dsimp [f, b]; rw [localAgreementField_def, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hθμ)).mpr (by linarith)), show μ + 1 / 2 - μ = 1 / 2 by ring,
      smoothTransition_one_half]; ring
  have hf_neg_Ioo : ∀ x ∈ Ioo 0 b, f x < 0 := fun x hx ↦ by
    rcases le_or_gt x θ with hxθ | hxθ
    · dsimp [f]; rw [localAgreementField_of_le hθμ hxθ]; linarith [hx.1]
    · rcases le_or_gt x μ with hxμ | hxμ
      · dsimp [f]; rw [localAgreementField_def,
          Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hxμ)]
        have hp : 0 ≤ (μ - x) * Real.smoothTransition ((x - θ) / (μ - θ)) :=
          mul_nonneg (sub_nonneg.mpr hxμ) (Real.smoothTransition.nonneg _)
        linarith [hx.1]
      · dsimp [f]; rw [localAgreementField_def, Real.smoothTransition.one_of_one_le
          ((one_le_div (sub_pos.mpr hθμ)).mpr (by linarith))]
        have hn : 2 * μ * (Real.smoothTransition (x - μ) - 1 / 2) < 0 :=
          mul_neg_of_pos_of_neg (by positivity)
            (sub_neg.mpr (smoothTransition_lt_one_half (by dsimp [b] at hx; linarith [hx.2])))
        linarith
  obtain ⟨hattr, hbas⟩ := isAttractor_zero_and_basin_eq_Iio hlip.locallyLipschitz hfc hb_pos
    hf0 hfb (fun x hx ↦ by
      dsimp [f]; rw [localAgreementField_of_le hθμ (hx.le.trans hθ.le)]; linarith) hf_neg_Ioo
  have hint : continuousIntensity f {0} = μ := by
    rw [(continuousIntensity_zero_eq_sSup_neg hlip.locallyLipschitz hfc hb_pos hf0 hfb hf_neg_Ioo
      hbas fun r hr ↦ ⟨-r - 1, by linarith, fun x hx ↦ by
        dsimp [f]; rw [localAgreementField_of_le hθμ (by linarith)]; linarith⟩).2]
    refine le_antisymm (csSup_le ((nonempty_Icc.mpr hb_pos.le).image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      dsimp [f]; rw [localAgreementField_def, neg_neg]
      rcases le_or_gt x μ with hxμ | hxμ
      · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hxμ)]
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxμ)
          (sub_nonneg.mpr (Real.smoothTransition.le_one ((x - θ) / (μ - θ))))]
      · rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hθμ)).mpr (by linarith))]
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * μ) (Real.smoothTransition.nonneg (x - μ))]
    · have hμ_val : -f μ = μ := by
        dsimp [f]; rw [localAgreementField_def, sub_self, Real.smoothTransition.zero]; ring
      exact hμ_val ▸ le_csSup (isCompact_Icc.image hlip.continuous.neg).bddAbove
        ⟨μ, ⟨hμ_pos.le, by dsimp [b]; linarith⟩, rfl⟩
  exact ⟨hsmooth, hfc, fun x hx ↦ localAgreementField_of_le hθμ hx.2, hderiv0, hattr, hbas, hint⟩

/-- **Smooth repair 1 (arbitrary `θ ∈ (0, 1)` and `M > 1`)**: two `C^∞` forward-complete scalar
vector fields agreeing identically with `-x` on `[-θ, θ]` with hyperbolic attractor `{0}` and global
intensities `1` and `M`. -/
theorem exists_smooth_local_agreement_intensity_one_and_M {θ M : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hM : 1 < M) :
    ∃ (f₁ fM : ℝ → ℝ) (b₁ bM : ℝ), θ < b₁ ∧ θ < bM ∧
      ContDiff ℝ (⊤ : ℕ∞) f₁ ∧ ContDiff ℝ (⊤ : ℕ∞) fM ∧
      IsForwardComplete f₁ ∧ IsForwardComplete fM ∧
      (∀ x ∈ Icc (-θ) θ, f₁ x = -x ∧ fM x = -x) ∧ deriv f₁ 0 = -1 ∧ deriv fM 0 = -1 ∧
      IsAttractor f₁ {0} ∧ IsAttractor fM {0} ∧
      basin f₁ {0} = Iio b₁ ∧ basin fM {0} = Iio bM ∧
      continuousIntensity f₁ {0} = 1 ∧ continuousIntensity fM {0} = M := by
  obtain ⟨hs₁, hfc₁, hag₁, hd₁, ha₁, hb₁, hi₁⟩ := localAgreementField_spec hθ.1 hθ.2
  obtain ⟨hsM, hfcM, hagM, hdM, haM, hbM, hiM⟩ := localAgreementField_spec hθ.1 (hθ.2.trans hM)
  exact ⟨localAgreementField θ 1, localAgreementField θ M, 1 + 1 / 2, M + 1 / 2,
    by linarith [hθ.2], by linarith [hθ.2], hs₁, hsM, hfc₁, hfcM,
    fun x hx ↦ ⟨hag₁ x hx, hagM x hx⟩, hd₁, hdM, ha₁, haM, hb₁, hbM, hi₁, hiM⟩

/-- **Smooth repair 2 (exact unit neighborhood `[-1, 1]`, arbitrary `1 < M₁ < M₂`)**: two `C^∞`
forward-complete scalar vector fields agreeing identically with `-x` on `[-1, 1]` with hyperbolic
attractor `{0}` and distinct global intensities `M₁ < M₂`. -/
theorem exists_smooth_unit_agreement_distinct_intensities {M₁ M₂ : ℝ} (hM₁ : 1 < M₁)
    (hM₁₂ : M₁ < M₂) :
    ∃ (f₁ f₂ : ℝ → ℝ) (b₁ b₂ : ℝ), 1 < b₁ ∧ 1 < b₂ ∧
      ContDiff ℝ (⊤ : ℕ∞) f₁ ∧ ContDiff ℝ (⊤ : ℕ∞) f₂ ∧
      IsForwardComplete f₁ ∧ IsForwardComplete f₂ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, f₁ x = -x ∧ f₂ x = -x) ∧ deriv f₁ 0 = -1 ∧ deriv f₂ 0 = -1 ∧
      IsAttractor f₁ {0} ∧ IsAttractor f₂ {0} ∧
      basin f₁ {0} = Iio b₁ ∧ basin f₂ {0} = Iio b₂ ∧
      continuousIntensity f₁ {0} = M₁ ∧ continuousIntensity f₂ {0} = M₂ := by
  obtain ⟨hs₁, hfc₁, hag₁, hd₁, ha₁, hb₁, hi₁⟩ := localAgreementField_spec zero_lt_one hM₁
  obtain ⟨hs₂, hfc₂, hag₂, hd₂, ha₂, hb₂, hi₂⟩ :=
    localAgreementField_spec zero_lt_one (hM₁.trans hM₁₂)
  exact ⟨localAgreementField 1 M₁, localAgreementField 1 M₂, M₁ + 1 / 2, M₂ + 1 / 2,
    by linarith, by linarith, hs₁, hs₂, hfc₁, hfc₂, fun x hx ↦ ⟨hag₁ x hx, hag₂ x hx⟩,
    hd₁, hd₂, ha₁, ha₂, hb₁, hb₂, hi₁, hi₂⟩

end LocalAgreementVsGlobalIntensity

end Papers.arxiv_2608_02933
