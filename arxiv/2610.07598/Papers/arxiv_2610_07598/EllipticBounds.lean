module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities
public import Papers.arxiv_2610_07598.SobolevBounds

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unweighted and Weighted Elliptic Estimates and `L^∞(D)` Sobolev Mode Bounds

Unweighted and `y`-weighted elliptic estimates for `Δ_k φ = ω` (`φ|_{∂D} = 0`), uniform 1D
Gagliardo-Nirenberg `L^∞(D)` bounds for `φ`, `∂_y φ`, and `y ∂_y φ`, `L²(D) ↪ L^∞(D)` membership,
and conjugate-mode `(-k)` norm identities for Nangao Zhang, *Stability threshold of the Poiseuille
flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under
standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 3 (`\eqref{3.2}`–`\eqref{3.9}`) and Section 4
(`\eqref{psi}`, `\eqref{i521}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex
open scoped Topology Interval

/-! ### 1. `L²(D)` Arithmetic and Uniform Gagliardo-Nirenberg / `L^∞(D)` Bounds -/

theorem yNormSq_add_eq {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNormSq D (fun y ↦ f y + g y) = yNormSq D f + 2 * yInnerRe D f g + yNormSq D g := by
  have hfg : MemLp (fun y ↦ f y + g y) 2 D.measure := hf.add hg
  rw [← yInnerRe_self_eq_yNormSq D (fun y ↦ f y + g y), yInnerRe_add_left hf hg hfg,
    yInnerRe_add_right hf hf hg, yInnerRe_add_right hg hf hg,
    yInnerRe_self_eq_yNormSq, yInnerRe_self_eq_yNormSq, yInnerRe_comm D g f]; ring

theorem yNormSq_sub_eq {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNormSq D (fun y ↦ f y - g y) = yNormSq D f - 2 * yInnerRe D f g + yNormSq D g := by
  have hfg : MemLp (fun y ↦ f y - g y) 2 D.measure := hf.sub hg
  rw [← yInnerRe_self_eq_yNormSq D (fun y ↦ f y - g y), yInnerRe_sub_left hf hg hfg,
    yInnerRe_sub_right hf hf hg, yInnerRe_sub_right hg hf hg,
    yInnerRe_self_eq_yNormSq, yInnerRe_self_eq_yNormSq, yInnerRe_comm D g f]; ring

theorem yNorm_add_le {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNorm D (fun y ↦ f y + g y) ≤ yNorm D f + yNorm D g := by
  rw [← Real.sqrt_sq (add_nonneg (yNorm_nonneg D f) (yNorm_nonneg D g)), yNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [yNormSq_add_eq hf hg, add_sq, sq_yNorm, sq_yNorm]
  linarith [abs_le.mp (abs_yInnerRe_le_yNorm_mul_yNorm hf hg)]

private theorem hasDerivAt_norm_sq_complex' {g : ℝ → ℂ} {y : ℝ} (hg : DifferentiableAt ℝ g y) :
    HasDerivAt (fun z ↦ ‖g z‖ ^ 2) (2 * (g y * starRingEnd ℂ (dyFun g y)).re) y := by
  have hfn : (fun z ↦ ‖g z‖ ^ 2) = ⇑Complex.reCLM ∘ fun z ↦ g z * starRingEnd ℂ (g z) := by
    ext z; simp only [Function.comp_apply, Complex.reCLM_apply]; rw [Complex.mul_conj']; norm_cast
  have hconj : HasDerivAt (fun z ↦ starRingEnd ℂ (g z)) (starRingEnd ℂ (dyFun g y)) y := by
    rw [dyFun_apply]
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt
  have hmul : HasDerivAt (fun z ↦ g z * starRingEnd ℂ (g z))
      (dyFun g y * starRingEnd ℂ (g y) + g y * starRingEnd ℂ (dyFun g y)) y :=
    (hg.hasDerivAt.mul hconj).congr_deriv (by rw [dyFun_apply g y])
  refine hfn ▸ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hmul).congr_deriv ?_
  simp only [Complex.reCLM_apply]
  rw [show dyFun g y * starRingEnd ℂ (g y) = starRingEnd ℂ (g y * starRingEnd ℂ (dyFun g y)) by
    rw [map_mul, Complex.conj_conj, mul_comm], Complex.add_re, Complex.conj_re]; ring

theorem yNorm_y_dyFun_xMode_neg (D : VerticalDomain) (f : Torus2Pi → ℝ → ℝ) (k : ℤ) :
    yNorm D (fun y ↦ (y : ℂ) * dyFun (xMode f (-k)) y) =
      yNorm D (fun y ↦ (y : ℂ) * dyFun (xMode f k) y) := by
  rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
  congr 2; ext y; rw [dyFun_xMode_neg f k y, norm_mul, norm_mul, Complex.norm_conj]

/-- Every differentiable `L²(D)` function with `L²(D)` derivative belongs to `L^∞(D)`. -/
theorem memLp_top_of_memLp_dy {D : VerticalDomain} {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hdy : MemLp (dyFun g) 2 D.measure) :
    MemLp g ⊤ D.measure := by
  have hint_deriv : Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) D.measure := by
    simpa [Complex.reCLM_apply, Complex.mul_re] using
      Complex.reCLM.integrable_comp ((integrable_mul_conj_of_memLp hg hdy).const_mul 2)
  have hint_sq : Integrable (fun w ↦ ‖g w‖ ^ 2) D.measure := integrable_norm_sq_of_memLp hg
  have hle1 : ∀ w, ‖g w‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1 → ‖g w‖ ≤ 1 := fun w hw ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖g w‖)] at hw
    nlinarith [norm_nonneg (g w)]
  have hbound_exists : ∃ C : ℝ, ∀ y ∈ D.domainSet, ‖g y‖ ≤ C := by
    cases D with
    | channel =>
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_diff.continuous.continuousOn
      exact ⟨C, fun y hy ↦ by rw [VerticalDomain.domainSet_channel] at hy; exact hC y hy⟩
    | halfLine =>
      rw [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine] at hint_sq hint_deriv
      have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
        (fun z _ ↦ hasDerivAt_norm_sq_complex' (hg_diff z))
        (IntegrableOn.mono_set hint_deriv Ioi_subset_Ici_self)
        (IntegrableOn.mono_set hint_sq Ioi_subset_Ici_self)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_diff.continuous.continuousOn (s := Set.Icc 0 (max M 0)))
      refine ⟨max C₀ 1, fun y hy ↦ ?_⟩
      rw [VerticalDomain.domainSet_halfLine] at hy
      rcases le_or_gt y (max M 0) with hle | hgt
      · exact (hC₀ y ⟨hy, hle⟩).trans (le_max_left _ _)
      · exact (hle1 y (hM y ((le_max_left M 0).trans hgt.le))).trans (le_max_right _ _)
    | wholeLine =>
      rw [VerticalDomain.measure_def, VerticalDomain.domainSet_wholeLine,
        Measure.restrict_univ] at hint_sq hint_deriv
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
        (a := 0) (fun z _ ↦ hasDerivAt_norm_sq_complex' (hg_diff z)) hint_deriv.integrableOn
        hint_sq.integrableOn).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp ((tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
        (a := 0) (fun z _ ↦ hasDerivAt_norm_sq_complex' (hg_diff z)) hint_deriv.integrableOn
        hint_sq.integrableOn).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_diff.continuous.continuousOn (s := Set.Icc (min M₁ M₂) (max M₁ M₂)))
      refine ⟨max C₀ 1, fun y _ ↦ ?_⟩
      by_cases h1 : y ≤ min M₁ M₂
      · exact (hle1 y (hM₁ y (h1.trans (min_le_left _ _)))).trans (le_max_right _ _)
      · push Not at h1
        by_cases h2 : max M₁ M₂ ≤ y
        · exact (hle1 y (hM₂ y ((le_max_right _ _).trans h2))).trans (le_max_right _ _)
        · push Not at h2; exact (hC₀ y ⟨h1.le, h2.le⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hbound_exists
  refine memLp_top_of_bound hg_diff.continuous.aestronglyMeasurable C ?_
  rw [VerticalDomain.measure_def]; exact (ae_restrict_mem D.measurableSet_domainSet).mono hC

/-- On `[-1, 1]`, any `C¹` complex function vanishing at `0` satisfies
`‖g‖_{L^∞[-1,1]}^2 ≤ 2 ‖g‖_{L²[-1,1]} ‖∂_y g‖_{L²[-1,1]}`. -/
theorem ySupNorm_sq_channel_le_two_mul_of_zero_at_zero {g : ℝ → ℂ} (hg_diff : Differentiable ℝ g)
    (hg : MemLp g 2 VerticalDomain.channel.measure)
    (hdy : MemLp (dyFun g) 2 VerticalDomain.channel.measure) (hzero : g 0 = 0) :
    ySupNorm .channel g ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
  have hint_deriv : IntegrableOn (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
      (Set.Icc (-1) 1) volume := by
    have h : Integrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
        VerticalDomain.channel.measure := by
      simpa only [Complex.reCLM_apply] using
        (Complex.reCLM.integrable_comp (integrable_mul_conj_of_memLp hg hdy)).const_mul 2
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at h
  have hint_norm : IntegrableOn (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) (Set.Icc (-1) 1) volume := by
    have h : Integrable (fun w ↦ 2 * (‖g w‖ * ‖dyFun g w‖)) VerticalDomain.channel.measure := by
      simpa only [Pi.mul_apply] using (hg.norm.integrable_mul hdy.norm).const_mul 2
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at h
  have hsup : ySupNorm .channel g ≤
      Real.sqrt (2 * yNorm .channel g * yNorm .channel (dyFun g)) := by
    refine ySupNorm_le_of_forall_mem (Real.sqrt_nonneg _) fun y hy ↦ ?_
    rw [VerticalDomain.domainSet_channel] at hy
    have hsub : Set.uIoc 0 y ⊆ Set.Icc (-1 : ℝ) 1 := fun z hz ↦ by
      rcases Set.mem_uIoc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint_uIoc :
        IntervalIntegrable (fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re) volume 0 y := by
      rcases le_total 0 y with hle | hle
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_deriv.mono_set fun z hz ↦ hsub (Set.uIoc_of_le hle ▸ hz))
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_deriv.mono_set fun z hz ↦ hsub (Set.uIoc_of_ge hle ▸ hz))).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_norm_sq_complex' (hg_diff z)) hint_uIoc
    rw [hzero, norm_zero, zero_pow two_ne_zero, sub_zero] at hftc
    have hsq_le : ‖g y‖ ^ 2 ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
      calc ‖g y‖ ^ 2 = |∫ w in (0 : ℝ)..y, 2 * (g w * starRingEnd ℂ (dyFun g w)).re| := by
              rw [hftc, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ∫ w in Set.uIoc 0 y, ‖2 * (g w * starRingEnd ℂ (dyFun g w)).re‖ := by
              rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, ← Real.norm_eq_abs]
              split_ifs <;> simp only [one_smul, neg_smul, norm_neg] <;>
                exact norm_integral_le_integral_norm
                  (f := fun w ↦ 2 * (g w * starRingEnd ℂ (dyFun g w)).re)
        _ ≤ ∫ w in Set.uIoc 0 y, 2 * (‖g w‖ * ‖dyFun g w‖) :=
              setIntegral_mono_on (hint_deriv.mono_set hsub).norm (hint_norm.mono_set hsub)
                measurableSet_uIoc fun w _ ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
                  gcongr; simpa using Complex.abs_re_le_norm (g w * starRingEnd ℂ (dyFun g w))
        _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, 2 * (‖g w‖ * ‖dyFun g w‖) :=
              setIntegral_mono_set hint_norm (ae_of_all _ fun _ ↦ by positivity)
                hsub.eventuallySubset
        _ = 2 * ∫ w, ‖g w‖ * ‖dyFun g w‖ ∂VerticalDomain.channel.measure := by
              rw [← VerticalDomain.domainSet_channel, ← VerticalDomain.measure_def,
                integral_const_mul]
        _ ≤ 2 * yNorm .channel g * yNorm .channel (dyFun g) := by
              linarith [integral_norm_mul_le_yNorm_mul_yNorm hg hdy]
    rw [← Real.sqrt_sq (norm_nonneg (g y))]; exact Real.sqrt_le_sqrt hsq_le
  exact (pow_le_pow_left₀ (ySupNorm_nonneg .channel g) hsup 2).trans_eq
    (Real.sq_sqrt (by positivity [yNorm_nonneg .channel g, yNorm_nonneg .channel (dyFun g)]))

theorem ySupNorm_sq_φ_le {D : VerticalDomain} {φ : ℝ → ℂ} (regφ : ModeProfileRegular D φ) :
    ySupNorm D φ ^ 2 ≤ yNorm D φ * yNorm D (dyFun φ) :=
  ySupNorm_sq_le_of_bdry_zero regφ.diff_g regφ.memLp_g regφ.memLp_dy regφ.bdry_zero

theorem ySupNorm_sq_dyFun_φ_le {D : VerticalDomain} {φ : ℝ → ℂ} (regφ : ModeProfileRegular D φ) :
    ySupNorm D (dyFun φ) ^ 2 ≤ 2 * yNorm D (dyFun φ) * yNorm D (dyyFun φ) :=
  ySupNorm_dyFun_sq_le regφ.diff_g regφ.diff_dy regφ.memLp_dy regφ.memLp_dyy regφ.bdry_zero

theorem dyFun_y_mul_dyFun {g : ℝ → ℂ} (hdy : Differentiable ℝ (dyFun g)) :
    dyFun (fun y : ℝ ↦ (y : ℂ) * dyFun g y) = fun y : ℝ ↦ dyFun g y + (y : ℂ) * dyyFun g y := by
  ext y; rw [dyFun_apply, dyyFun_apply]
  have hy : HasDerivAt (⇑Complex.ofRealCLM) 1 y := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)
  change deriv (⇑Complex.ofRealCLM * dyFun g) y = _
  rw [(hy.mul (hdy y).hasDerivAt).deriv, one_mul, Complex.ofRealCLM_apply, dyFun_apply,
    show deriv g = dyFun g from funext fun z ↦ (dyFun_apply g z).symm]

theorem ySupNorm_sq_y_dyFun_le {D : VerticalDomain} {φ : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ)
    (hmem : MemLp (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y) 2 D.measure) :
    ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ^ 2 ≤
      2 * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) *
        yNorm D (dyFun fun y : ℝ ↦ (y : ℂ) * dyFun φ y) := by
  let g : ℝ → ℂ := fun y ↦ (y : ℂ) * dyFun φ y
  have hg_diff : Differentiable ℝ g := fun y ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).differentiableAt).mul
      (regφ.diff_dy y)
  have hdy_g : MemLp (dyFun g) 2 D.measure := by
    rw [dyFun_y_mul_dyFun regφ.diff_dy]; exact regφ.memLp_dy.add hmem
  cases D with
  | wholeLine =>
      have h1 := ySupNorm_sq_le_of_bdry_zero hg_diff regφ.memLp_y_dy hdy_g fun _ hy ↦ by
        simp at hy
      linarith [mul_nonneg (yNorm_nonneg .wholeLine g) (yNorm_nonneg .wholeLine (dyFun g))]
  | halfLine =>
      have h1 := ySupNorm_sq_le_of_bdry_zero hg_diff regφ.memLp_y_dy hdy_g fun y hy ↦ by
        simp only [VerticalDomain.boundarySet_halfLine, Set.mem_singleton_iff] at hy; simp [g, hy]
      linarith [mul_nonneg (yNorm_nonneg .halfLine g) (yNorm_nonneg .halfLine (dyFun g))]
  | channel =>
      exact ySupNorm_sq_channel_le_two_mul_of_zero_at_zero hg_diff regφ.memLp_y_dy hdy_g (by simp)

/-! ### 2. Unweighted and Weighted Elliptic Identities and Estimates -/

private theorem yNormSq_real_mul (D : VerticalDomain) (c : ℝ) (g : ℝ → ℂ) :
    yNormSq D (fun y ↦ (c : ℂ) * g y) = c ^ 2 * yNormSq D g := by
  rw [yNormSq_def, yNormSq_def, show (fun y : ℝ ↦ ‖(c : ℂ) * g y‖ ^ 2) =
      fun y ↦ c ^ 2 * ‖g y‖ ^ 2 from funext fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]

theorem yNormSq_dyy_add_modeGradSq_eq {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNormSq D (dyyFun φ) + 2 * (k : ℝ) ^ 2 * yNormSq D (dyFun φ) +
      (k : ℝ) ^ 4 * yNormSq D φ = yNormSq D ω := by
  have hcongr := yNormSq_congr_domainSet fun y hy ↦ (hlap y hy).symm
  have hml : modeLap k φ = fun y ↦ dyyFun φ y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * φ y := by
    ext y; rw [modeLap_apply]; push_cast; rfl
  have hsub := yNormSq_sub_eq regφ.memLp_dyy (regφ.memLp_g.const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))
  have hibp : yInnerRe D (dyyFun φ) (fun y ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * φ y) =
      -(k : ℝ) ^ 2 * yNormSq D (dyFun φ) := by
    rw [yInnerRe_const_mul_right, ← dyFun_dyFun φ, yInnerRe_dyFun_left regφ.diff_dy regφ.diff_g
      regφ.memLp_dy regφ.memLp_g ((dyFun_dyFun φ).symm ▸ regφ.memLp_dyy) regφ.memLp_dy
      (fun y hy ↦ Or.inr (regφ.bdry_zero y hy)), yInnerRe_self_eq_yNormSq]; ring
  have hnorm_k := yNormSq_real_mul D ((k : ℝ) ^ 2) φ
  rw [hcongr, hml, hsub, hibp, hnorm_k]; ring

private theorem sqrt_le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ b) : a ≤ Real.sqrt b :=
  (Real.sqrt_sq ha).symm ▸ Real.sqrt_le_sqrt h

private theorem le_add_sqrt_of_sq_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b ^ 2 + c) : a ≤ b + Real.sqrt c := by
  refine (sqrt_le_sqrt_of_sq_le ha h).trans ?_
  rw [← Real.sqrt_sq (add_nonneg hb (Real.sqrt_nonneg c))]
  exact Real.sqrt_le_sqrt (by rw [add_sq, Real.sq_sqrt hc]; nlinarith [Real.sqrt_nonneg c])

theorem yNorm_dyyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNorm D (dyyFun φ) ≤ yNorm D ω := by
  have hid := yNormSq_dyy_add_modeGradSq_eq regφ hlap
  rw [yNorm_def, yNorm_def]; exact Real.sqrt_le_sqrt (by
    linarith [mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D (dyFun φ)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4) (yNormSq_nonneg D φ)])

theorem abs_mul_yNorm_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    |(k : ℝ)| * yNorm D (dyFun φ) ≤ yNorm D ω := by
  have hid := yNormSq_dyy_add_modeGradSq_eq regφ hlap
  rw [yNorm_def D ω]; refine sqrt_le_sqrt_of_sq_le (by positivity [yNorm_nonneg D (dyFun φ)]) ?_
  rw [mul_pow, sq_abs, sq_yNorm]
  linarith [yNormSq_nonneg D (dyyFun φ), mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4)
    (yNormSq_nonneg D φ), mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D (dyFun φ))]

theorem sq_mul_yNorm_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    (k : ℝ) ^ 2 * yNorm D φ ≤ yNorm D ω := by
  have hid := yNormSq_dyy_add_modeGradSq_eq regφ hlap
  rw [yNorm_def D ω]; refine sqrt_le_sqrt_of_sq_le (by positivity [yNorm_nonneg D φ]) ?_
  rw [mul_pow, sq_yNorm, show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring]
  linarith [yNormSq_nonneg D (dyyFun φ),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2) (yNormSq_nonneg D (dyFun φ))]

theorem abs_mul_sqrt_modeGradSq_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    |(k : ℝ)| * Real.sqrt (modeGradSq D k φ) ≤ yNorm D ω := by
  have hid := yNormSq_dyy_add_modeGradSq_eq regφ hlap
  rw [yNorm_def]; refine sqrt_le_sqrt_of_sq_le (by positivity) ?_
  rw [mul_pow, sq_abs, Real.sq_sqrt (modeGradSq_nonneg D k φ), modeGradSq_def]
  linarith [yNormSq_nonneg D (dyyFun φ),
    mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D (dyFun φ))]

theorem yNorm_dyFun_le_sqrt_modeGradSq (D : VerticalDomain) (k : ℤ) (φ : ℝ → ℂ) :
    yNorm D (dyFun φ) ≤ Real.sqrt (modeGradSq D k φ) := by
  rw [yNorm_def, modeGradSq_def]
  exact Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D φ)])

theorem abs_mul_yNorm_le_sqrt_modeGradSq (D : VerticalDomain) (k : ℤ) (φ : ℝ → ℂ) :
    |(k : ℝ)| * yNorm D φ ≤ Real.sqrt (modeGradSq D k φ) := by
  refine sqrt_le_sqrt_of_sq_le (mul_nonneg (abs_nonneg _) (yNorm_nonneg _ _)) ?_
  rw [mul_pow, sq_abs, sq_yNorm, modeGradSq_def]; linarith [yNormSq_nonneg D (dyFun φ)]

theorem memLp_y_dyyFun_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    MemLp (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y) 2 D.measure := by
  refine (hyω.add (regφ.memLp_y_g.const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))).ae_eq ?_
  rw [VerticalDomain.measure_def]
  filter_upwards [ae_restrict_mem D.measurableSet_domainSet] with y hy
  have h := hlap y hy; rw [modeLap_apply] at h
  change (y : ℂ) * ω y + (((k : ℝ) ^ 2 : ℝ) : ℂ) * ((y : ℂ) * φ y) = (y : ℂ) * dyyFun φ y
  rw [← h]; push_cast; ring

theorem yNormSq_y_dyy_add_y_modeGradSq_eq {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y) +
      2 * (k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) +
      (k : ℝ) ^ 4 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * φ y) =
      yNormSq D (fun y : ℝ ↦ (y : ℂ) * ω y) + 2 * (k : ℝ) ^ 2 * yNormSq D φ := by
  have hcongr : yNormSq D (fun y : ℝ ↦ (y : ℂ) * ω y) = yNormSq D
      (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * ((y : ℂ) * φ y)) :=
    yNormSq_congr_domainSet fun y hy ↦ by
      have h := hlap y hy; rw [modeLap_apply] at h; rw [← h]; push_cast; ring
  have hsub := yNormSq_sub_eq (memLp_y_dyyFun_of_modeLap regφ hyω hlap)
    (regφ.memLp_y_g.const_mul (((k : ℝ) ^ 2 : ℝ) : ℂ))
  have hibp_base := yInnerRe_y_sq_mul_modeLap (k := 0) regφ
  rw [show modeLap 0 φ = dyyFun φ from funext fun _ ↦ by simp,
    show weightedModeGradSq D 0 φ = yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) by
      (simp [weightedModeGradSq_def])] at hibp_base
  have hre_eq : yInnerRe D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y) (fun y : ℝ ↦ (y : ℂ) * φ y) =
      yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * φ y) (dyyFun φ) := by
    rw [yInnerRe_comm, yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal]; ring
  have hibp : yInnerRe D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y)
      (fun y : ℝ ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * ((y : ℂ) * φ y)) =
      (k : ℝ) ^ 2 * (yNormSq D φ - yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y)) := by
    rw [yInnerRe_const_mul_right, hre_eq, hibp_base]
  have hnorm_k := yNormSq_real_mul D ((k : ℝ) ^ 2) (fun y : ℝ ↦ (y : ℂ) * φ y)
  rw [hcongr, hsub, hibp, hnorm_k]; ring

theorem yNorm_y_dyyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNorm D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y) ≤
      yNorm D (fun y : ℝ ↦ (y : ℂ) * ω y) + Real.sqrt 2 * Real.sqrt (modeGradSq D k φ) := by
  have hid := yNormSq_y_dyy_add_y_modeGradSq_eq regφ hyω hlap
  have hkφ : (k : ℝ) ^ 2 * yNormSq D φ ≤ modeGradSq D k φ := by
    rw [modeGradSq_def]; linarith [yNormSq_nonneg D (dyFun φ)]
  have hle := le_add_sqrt_of_sq_le (yNorm_nonneg D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y))
    (yNorm_nonneg D (fun y : ℝ ↦ (y : ℂ) * ω y)) (mul_nonneg zero_le_two (modeGradSq_nonneg D k φ))
    (by
      rw [sq_yNorm, sq_yNorm]
      have h1 : 0 ≤ 2 * (k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) := by
        positivity [yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y)]
      have h2 : 0 ≤ (k : ℝ) ^ 4 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * φ y) := by
        positivity [yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * φ y)]
      linarith)
  rwa [Real.sqrt_mul zero_le_two] at hle

theorem abs_mul_yNorm_y_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ≤
      yNorm D (fun y : ℝ ↦ (y : ℂ) * ω y) + Real.sqrt (modeGradSq D k φ) := by
  have hid := yNormSq_y_dyy_add_y_modeGradSq_eq regφ hyω hlap
  have hkφ : (k : ℝ) ^ 2 * yNormSq D φ ≤ modeGradSq D k φ := by
    rw [modeGradSq_def]; linarith [yNormSq_nonneg D (dyFun φ)]
  refine le_add_sqrt_of_sq_le (mul_nonneg (abs_nonneg _) (yNorm_nonneg _ _))
    (yNorm_nonneg _ _) (modeGradSq_nonneg D k φ) ?_
  rw [mul_pow, sq_abs, sq_yNorm, sq_yNorm]
  linarith [yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * dyyFun φ y),
    yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * ω y),
    mul_nonneg (sq_nonneg (k : ℝ)) (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y)),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4)
      (yNormSq_nonneg D (fun y : ℝ ↦ (y : ℂ) * φ y))]

theorem yNorm_y_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} (hk : k ≠ 0) {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ≤
      yNorm D (fun y : ℝ ↦ (y : ℂ) * ω y) + Real.sqrt (modeGradSq D k φ) :=
  (le_mul_of_one_le_left (yNorm_nonneg _ _) (by exact_mod_cast Int.one_le_abs hk)).trans
    (abs_mul_yNorm_y_dyFun_le_of_modeLap regφ hyω hlap)

theorem yNorm_dyFun_y_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    yNorm D (dyFun fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ≤
      yNorm D (fun y : ℝ ↦ (y : ℂ) * ω y) + 3 * Real.sqrt (modeGradSq D k φ) := by
  have htri := yNorm_add_le regφ.memLp_dy (memLp_y_dyyFun_of_modeLap regφ hyω hlap)
  rw [dyFun_y_mul_dyFun regφ.diff_dy]
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith [yNorm_dyFun_le_sqrt_modeGradSq D k φ, yNorm_y_dyyFun_le_of_modeLap regφ hyω hlap,
    mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg (modeGradSq D k φ))]

theorem ySupNorm_sq_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    |(k : ℝ)| * ySupNorm D (dyFun φ) ^ 2 ≤ 2 * yNormSq D ω := by
  have h23 := mul_le_mul (abs_mul_yNorm_dyFun_le_of_modeLap regφ hlap)
    (yNorm_dyyFun_le_of_modeLap regφ hlap) (yNorm_nonneg _ _) (yNorm_nonneg _ _)
  calc |(k : ℝ)| * ySupNorm D (dyFun φ) ^ 2
      ≤ |(k : ℝ)| * (2 * yNorm D (dyFun φ) * yNorm D (dyyFun φ)) :=
        mul_le_mul_of_nonneg_left (ySupNorm_sq_dyFun_φ_le regφ) (abs_nonneg _)
    _ = 2 * ((|(k : ℝ)| * yNorm D (dyFun φ)) * yNorm D (dyyFun φ)) := by ring
    _ ≤ 2 * (yNorm D ω * yNorm D ω) := mul_le_mul_of_nonneg_left h23 zero_le_two
    _ = 2 * yNormSq D ω := by rw [← sq, sq_yNorm]

theorem ySupNorm_sq_y_dyFun_le_of_modeLap {D : VerticalDomain} {k : ℤ} (hk : k ≠ 0) {φ ω : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) (hyω : MemLp (fun y : ℝ ↦ (y : ℂ) * ω y) 2 D.measure)
    (hlap : ∀ y ∈ D.domainSet, modeLap k φ y = ω y) :
    ySupNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun φ y) ^ 2 ≤
      16 * (yNormSq D (fun y : ℝ ↦ (y : ℂ) * ω y) + modeGradSq D k φ) := by
  have h1 := ySupNorm_sq_y_dyFun_le regφ (memLp_y_dyyFun_of_modeLap regφ hyω hlap)
  have h23 := mul_le_mul (yNorm_y_dyFun_le_of_modeLap hk regφ hyω hlap)
    (yNorm_dyFun_y_dyFun_le_of_modeLap regφ hyω hlap) (yNorm_nonneg _ _)
    (add_nonneg (yNorm_nonneg _ _) (by positivity))
  set A := yNorm D (fun y : ℝ ↦ (y : ℂ) * ω y); set B := Real.sqrt (modeGradSq D k φ)
  have hsq : 2 * (A + B) * (A + 3 * B) ≤ 16 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
  rw [sq_yNorm, Real.sq_sqrt (modeGradSq_nonneg D k φ)] at hsq; linarith

theorem abs_mul_ySupNorm_sq_le_half_modeGradSq {D : VerticalDomain} {k : ℤ} {φ : ℝ → ℂ}
    (regφ : ModeProfileRegular D φ) :
    |(k : ℝ)| * ySupNorm D φ ^ 2 ≤ (1 / 2 : ℝ) * modeGradSq D k φ := by
  have h1 := mul_le_mul_of_nonneg_left (ySupNorm_sq_φ_le regφ) (abs_nonneg (k : ℝ))
  have h2 : 2 * ((|(k : ℝ)| * yNorm D φ) * yNorm D (dyFun φ)) ≤
      (|(k : ℝ)| * yNorm D φ) ^ 2 + yNorm D (dyFun φ) ^ 2 := by
    nlinarith [sq_nonneg (|(k : ℝ)| * yNorm D φ - yNorm D (dyFun φ))]
  rw [mul_pow, sq_abs, sq_yNorm, sq_yNorm, add_comm, ← modeGradSq_def] at h2; linarith

theorem abs_mul_ySupNorm_le_sqrt_modeGradSq {D : VerticalDomain} {l : ℤ} (hl : l ≠ 0)
    {φ : ℝ → ℂ} (regφ : ModeProfileRegular D φ) :
    |(l : ℝ)| * ySupNorm D φ ≤ Real.sqrt (|(l : ℝ)| * modeGradSq D l φ) := by
  have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  refine sqrt_le_sqrt_of_sq_le (mul_nonneg hl_pos.le (ySupNorm_nonneg D φ)) ?_
  have hsup := ySupNorm_sq_le_of_bdry_zero regφ.diff_g regφ.memLp_g regφ.memLp_dy regφ.bdry_zero
  calc (|(l : ℝ)| * ySupNorm D φ) ^ 2 = |(l : ℝ)| ^ 2 * ySupNorm D φ ^ 2 := mul_pow _ _ _
    _ ≤ |(l : ℝ)| ^ 2 * (yNorm D φ * yNorm D (dyFun φ)) :=
          mul_le_mul_of_nonneg_left hsup (sq_nonneg _)
    _ = |(l : ℝ)| * ((|(l : ℝ)| * yNorm D φ) * yNorm D (dyFun φ)) := by ring
    _ ≤ |(l : ℝ)| * (Real.sqrt (modeGradSq D l φ) * Real.sqrt (modeGradSq D l φ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (abs_mul_yNorm_le_sqrt_modeGradSq D l φ)
            (yNorm_dyFun_le_sqrt_modeGradSq D l φ) (yNorm_nonneg D _) (Real.sqrt_nonneg _))
            hl_pos.le
    _ = |(l : ℝ)| * modeGradSq D l φ := by rw [Real.mul_self_sqrt (modeGradSq_nonneg D l φ)]

theorem abs_mul_ySupNorm_dyFun_le_sqrt_abs_mul_yNorm {D : VerticalDomain} {l : ℤ}
    (hl : l ≠ 0) {φ ω : ℝ → ℂ} (regφ : ModeProfileRegular D φ)
    (hlap : ∀ y ∈ D.domainSet, modeLap l φ y = ω y) :
    |(l : ℝ)| * ySupNorm D (dyFun φ) ≤ Real.sqrt 2 * |(l : ℝ)| ^ (1 / 2 : ℝ) * yNorm D ω := by
  have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  have hsup := ySupNorm_dyFun_sq_le regφ.diff_g regφ.diff_dy regφ.memLp_dy regφ.memLp_dyy
    regφ.bdry_zero
  have hhl : (|(l : ℝ)| ^ (1 / 2 : ℝ)) ^ 2 = |(l : ℝ)| := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hl_pos.le]; norm_num
  refine (sqrt_le_sqrt_of_sq_le (b := (Real.sqrt 2 * |(l : ℝ)| ^ (1 / 2 : ℝ) * yNorm D ω) ^ 2)
    (mul_nonneg hl_pos.le (ySupNorm_nonneg D _)) ?_).trans_eq ?_
  · calc (|(l : ℝ)| * ySupNorm D (dyFun φ)) ^ 2 = |(l : ℝ)| ^ 2 * ySupNorm D (dyFun φ) ^ 2 :=
          mul_pow _ _ _
      _ ≤ |(l : ℝ)| ^ 2 * (2 * yNorm D (dyFun φ) * yNorm D (dyyFun φ)) :=
            mul_le_mul_of_nonneg_left hsup (sq_nonneg _)
      _ = 2 * |(l : ℝ)| * ((|(l : ℝ)| * yNorm D (dyFun φ)) * yNorm D (dyyFun φ)) := by ring
      _ ≤ 2 * |(l : ℝ)| * (yNorm D ω * yNorm D ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (abs_mul_yNorm_dyFun_le_of_modeLap regφ hlap)
              (yNorm_dyyFun_le_of_modeLap regφ hlap) (yNorm_nonneg D _) (yNorm_nonneg D _))
              (by positivity)
      _ = (Real.sqrt 2 * |(l : ℝ)| ^ (1 / 2 : ℝ) * yNorm D ω) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hhl]; ring
  · exact Real.sqrt_sq (by positivity [yNorm_nonneg D ω])

theorem abs_mul_ySupNorm_mul_yNorm_dyFun_le {D : VerticalDomain} {l : ℤ} (hl : l ≠ 0)
    {φ : ℝ → ℂ} (regφ : ModeProfileRegular D φ) :
    |(l : ℝ)| * ySupNorm D φ * yNorm D (dyFun φ) ≤ |(l : ℝ)| * modeGradSq D l φ := by
  have hG : 0 ≤ modeGradSq D l φ := modeGradSq_nonneg D l φ
  have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
  calc |(l : ℝ)| * ySupNorm D φ * yNorm D (dyFun φ)
      ≤ Real.sqrt (|(l : ℝ)| * modeGradSq D l φ) * Real.sqrt (modeGradSq D l φ) :=
          mul_le_mul (abs_mul_ySupNorm_le_sqrt_modeGradSq hl regφ)
            (yNorm_dyFun_le_sqrt_modeGradSq D l φ) (yNorm_nonneg D _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (|(l : ℝ)| * modeGradSq D l φ) * Real.sqrt (|(l : ℝ)| * modeGradSq D l φ) := by
          gcongr; exact le_mul_of_one_le_left hG hl1
    _ = |(l : ℝ)| * modeGradSq D l φ :=
          Real.mul_self_sqrt (mul_nonneg (by linarith) hG)

end Papers.arxiv_2610_07598
