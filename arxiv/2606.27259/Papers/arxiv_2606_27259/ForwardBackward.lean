module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.Operators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationarity, Conservation of Probability, and Forward-Backward Equivalence

This module formalizes Sections 2.3–2.5 of Chenqi Jiang and Miranda Holmes-Cerfon,
*"A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion"*
(`arXiv:2606.27259v1`), in Lean under standard Lean axioms:

1. **Finite-interval and half-line weak stationarity (`weak_stationary_identity`)**: for
   `π = π̃ (1 + κ δ₀)` with `ℒ^* π̃ = 0` and reflecting boundary flux `j_π̃(0) = 0`, every test
   function `f` obeying `stickyBC` satisfies `⟨π, ℒ f⟩ = 0`.
2. **Conservation of total probability (`hasDerivAt_totalProbability_eq_zero`,
   `hasDerivAt_totalProbability_eq_zero_of_solves_FP`)**: differentiation under the integral sign
   and the divergence/flux theorem give `d/dt (∫_0^∞ p₁(t, x) dx + p₀(t)) = 0`.
3. **Forward-backward adjoint equivalence (`adjoint_identity_of_FP`,
   `adjoint_identity_iff_FP`)**: `⟨f, ∂_t ρ⟩ = ⟨ℒ f, ρ⟩` holds for all `C²` test functions `f`
   satisfying the sticky boundary condition if and only if `p₁` solves the sticky Fokker-Planck
   system.

## Source correspondence

* `main.tex`, Sections 2.3–2.5 (Eqs. (2.5), (2.7), (2.8), (2.9), and (2.10)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2606_27259

section ForwardBackwardIdentities

private lemma hasDerivWithinAt_of_contDiffOn_one {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici 0)) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt g (derivWithin g (Set.Ici 0) x) (Set.Ici 0) x :=
  ((hg.differentiableOn (by norm_num)) x hx).hasDerivWithinAt

private lemma contDiffOn_diffCoeff {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ (Set.Ici 0)) :
    ContDiffOn ℝ 2 (diffCoeff σ) (Set.Ici 0) :=
  ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hσ.pow 2)).congr fun _ _ ↦ by
    simp [diffCoeff_apply]

private lemma contDiffOn_flux {b a p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ici 0)) (ha : ContDiffOn ℝ 2 a (Set.Ici 0))
    (hb : ContDiffOn ℝ 1 b (Set.Ici 0)) :
    ContDiffOn ℝ 1 (flux b a p) (Set.Ici 0) :=
  (hb.mul (hp.of_le (by norm_num))).sub
    ((ha.mul hp).derivWithin (m := 1) (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num))

private lemma continuousOn_formalAdjoint {b a p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ici 0)) (ha : ContDiffOn ℝ 2 a (Set.Ici 0))
    (hb : ContDiffOn ℝ 1 b (Set.Ici 0)) :
    ContinuousOn (formalAdjoint b a p) (Set.Ici 0) := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have hflux_cd := contDiffOn_flux hp ha hb
  have hfa : formalAdjoint b a p = -derivWithin (flux b a p) (Set.Ici 0) :=
    funext (formalAdjoint_eq_neg_derivWithin_flux b a p)
  rw [hfa]
  exact (hflux_cd.continuousOn_derivWithin hu (by norm_num)).neg

private lemma flux_zero_of_eq_zero_ge {b a p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ici 0)) (ha : ContDiffOn ℝ 2 a (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (hp_supp : ∀ x, R ≤ x → p x = 0) {x : ℝ} (hx : R ≤ x) :
    flux b a p x = 0 := by
  have hpx : p x = 0 := hp_supp x hx
  have hap_cd : ContDiffOn ℝ 2 (fun y ↦ a y * p y) (Set.Ici 0) := ha.mul hp
  have hd_Ici0 : HasDerivWithinAt (fun y ↦ a y * p y)
      (derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x) (Set.Ici 0) x :=
    ((hap_cd.differentiableOn (by norm_num)) x (hR.le.trans hx)).hasDerivWithinAt
  have hzero : HasDerivWithinAt (fun y ↦ a y * p y) 0 (Set.Ici x) x :=
    (hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr
      (fun y hy ↦ by simp [hp_supp y (hx.trans hy)]) (by simp [hpx])
  have hd_eq : derivWithin (fun y ↦ a y * p y) (Set.Ici 0) x = 0 :=
    ((hd_Ici0.mono (Set.Ici_subset_Ici.mpr (hR.le.trans hx))).derivWithin
      (uniqueDiffOn_Ici x x self_mem_Ici)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Ici x x self_mem_Ici))
  simp [flux_apply, hpx, hd_eq]

private lemma formalAdjoint_zero_of_eq_zero_ge {b a p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ici 0)) (ha : ContDiffOn ℝ 2 a (Set.Ici 0))
    (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (hp_supp : ∀ x, R ≤ x → p x = 0) {x : ℝ} (hx : R ≤ x) :
    formalAdjoint b a p x = 0 := by
  have hflux_cd := contDiffOn_flux hp ha hb
  have hd_Ici0 : HasDerivWithinAt (flux b a p)
      (derivWithin (flux b a p) (Set.Ici 0) x) (Set.Ici 0) x :=
    ((hflux_cd.differentiableOn (by norm_num)) x (hR.le.trans hx)).hasDerivWithinAt
  have hzero : HasDerivWithinAt (flux b a p) 0 (Set.Ici x) x :=
    (hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr
      (fun y hy ↦ flux_zero_of_eq_zero_ge hp ha hR hp_supp (hx.trans hy))
      (flux_zero_of_eq_zero_ge hp ha hR hp_supp hx)
  have hd_eq : derivWithin (flux b a p) (Set.Ici 0) x = 0 :=
    ((hd_Ici0.mono (Set.Ici_subset_Ici.mpr (hR.le.trans hx))).derivWithin
      (uniqueDiffOn_Ici x x self_mem_Ici)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Ici x x self_mem_Ici))
  rw [formalAdjoint_eq_neg_derivWithin_flux, hd_eq, neg_zero]

private lemma integrableOn_Ici_of_continuousOn_support {g : ℝ → ℝ} {R : ℝ} (_hR : 0 < R)
    (hg_cont : ContinuousOn g (Set.Icc 0 R)) (hg_supp : ∀ x, R < x → g x = 0) :
    IntegrableOn g (Set.Ici 0) volume := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have heq : (Set.Ioi (0 : ℝ)).indicator g = (Set.Ioc 0 R).indicator g := by
    ext x; by_cases hx0 : 0 < x <;> by_cases hxR : x ≤ R
    · simp [hx0, hxR]
    · simp [hx0, hg_supp x (lt_of_not_ge hxR), hxR]
    · simp [hx0]
    · simp [hx0, hxR]
  change IntegrableOn g (Set.Ioi 0) volume
  rw [← integrable_indicator_iff measurableSet_Ioi, heq, integrable_indicator_iff measurableSet_Ioc]
  exact hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma setIntegral_Ici_eq_interval_of_supp {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_supp : ∀ x, R ≤ x → g x = 0) :
    ∫ x in Set.Ici (0 : ℝ), g x = ∫ x in (0 : ℝ)..R, g x := by
  rw [intervalIntegral.integral_of_le hR.le, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have heq : (Set.Ioi (0 : ℝ)).indicator g = (Set.Ioc 0 R).indicator g := by
    ext x; by_cases hx0 : 0 < x <;> by_cases hxR : x ≤ R
    · simp [hx0, hxR]
    · simp [hx0, hg_supp x (le_of_not_ge hxR), hxR]
    · simp [hx0]
    · simp [hx0, hxR]
  change ∫ x in Set.Ioi 0, g x = ∫ x in Set.Ioc 0 R, g x
  rw [← integral_indicator measurableSet_Ioi, heq, integral_indicator measurableSet_Ioc]

/-- Finite-interval integration-by-parts identity for `generatorOf` and `formalAdjoint` on
`[0, R]`. -/
theorem integral_Icc_mul_generatorOf {f p a b : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hp : ContDiffOn ℝ 2 p (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, p x * generatorOf b a f x =
      (∫ x in (0 : ℝ)..R, f x * formalAdjoint b a p x) +
      (f R * flux b a p R + p R * a R * derivWithin f (Set.Ici 0) R) -
      (f 0 * flux b a p 0 + p 0 * a 0 * derivWithin f (Set.Ici 0) 0) := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  let B (y : ℝ) : ℝ := f y * flux b a p y + p y * a y * derivWithin f (Set.Ici 0) y
  have hflux_cd := contDiffOn_flux hp ha hb
  have hB_cd : ContDiffOn ℝ 1 B (Set.Ici 0) :=
    ((hf.of_le (by norm_num)).mul hflux_cd).add
      (((hp.of_le (by norm_num)).mul (ha.of_le (by norm_num))).mul
        (hf.derivWithin (m := 1) hu (by norm_num)))
  have hB_cont : ContinuousOn B (Set.Icc 0 R) :=
    hB_cd.continuousOn.mono Set.Icc_subset_Ici_self
  have hB'_cont : ContinuousOn (derivWithin B (Set.Ici 0)) (Set.Icc 0 R) :=
    (hB_cd.continuousOn_derivWithin hu (by norm_num)).mono Set.Icc_subset_Ici_self
  have hB_deriv : ∀ x ∈ Set.Ioo 0 R, HasDerivAt B (derivWithin B (Set.Ici 0) x) x := fun x hx ↦
    (hasDerivWithinAt_of_contDiffOn_one hB_cd hx.1.le).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds hx.1) Set.Ioi_subset_Ici_self)
  have hftc : ∫ x in (0 : ℝ)..R, derivWithin B (Set.Ici 0) x = B R - B 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hB_cont hB_deriv
      (hB'_cont.intervalIntegrable_of_Icc hR)
  have hR_cont : ContinuousOn (fun x ↦ f x * formalAdjoint b a p x) (Set.Icc 0 R) :=
    (hf.continuousOn.mul (continuousOn_formalAdjoint hp ha hb)).mono Set.Icc_subset_Ici_self
  have hcongr : ∫ x in (0 : ℝ)..R, p x * generatorOf b a f x =
      ∫ x in (0 : ℝ)..R, (f x * formalAdjoint b a p x + derivWithin B (Set.Ici 0) x) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hR] at hx
      exact mul_generatorOf_eq_mul_formalAdjoint_add_derivWithin hf hp ha hb hx.1
  rw [hcongr, intervalIntegral.integral_add (hR_cont.intervalIntegrable_of_Icc hR)
    (hB'_cont.intervalIntegrable_of_Icc hR), hftc]
  dsimp [B]; ring

/-- **Weak stationary identity**: for `π = π̃ (1 + κ δ₀)` where `π̃` solves `ℒ^* π̃ = 0` on
`[0, ∞)` with reflecting boundary condition `flux b a π̃ 0 = 0`, any `f` satisfying the sticky
boundary condition `stickyBCOf b a κ f` and vanishing boundary flux at infinity obeys
`∫_0^∞ π̃(x) ℒ f(x) dx + π̃(0) κ ℒ f(0) = 0`. -/
theorem weak_stationary_identity {f piTilde a b : ℝ → ℝ} {κ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hpi : ContDiffOn ℝ 2 piTilde (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hstat : ∀ x ∈ Set.Ici (0 : ℝ), formalAdjoint b a piTilde x = 0)
    (hrefl0 : flux b a piTilde 0 = 0)
    (hbc : stickyBCOf b a κ f)
    (hint : IntegrableOn (fun x ↦ piTilde x * generatorOf b a f x) (Set.Ici 0) volume)
    (hinf : Tendsto (fun R ↦ f R * flux b a piTilde R +
      piTilde R * a R * derivWithin f (Set.Ici 0) R) atTop (𝓝 0)) :
    (∫ x in Set.Ici (0 : ℝ), piTilde x * generatorOf b a f x) +
      piTilde 0 * κ * generatorOf b a f 0 = 0 := by
  have hint_Ioi : IntegrableOn (fun x ↦ piTilde x * generatorOf b a f x) (Set.Ioi 0) volume :=
    hint.mono_set Set.Ioi_subset_Ici_self
  have htend_Ioi : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, piTilde x * generatorOf b a f x)
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), piTilde x * generatorOf b a f x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hev : (fun R ↦ ∫ x in (0 : ℝ)..R, piTilde x * generatorOf b a f x) =ᶠ[atTop]
      fun R ↦ (f R * flux b a piTilde R + piTilde R * a R * derivWithin f (Set.Ici 0) R) -
        piTilde 0 * a 0 * derivWithin f (Set.Ici 0) 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [integral_Icc_mul_generatorOf hf hpi ha hb hR]
    have h0 : ∫ x in (0 : ℝ)..R, f x * formalAdjoint b a piTilde x = 0 := by
      rw [intervalIntegral.integral_of_le hR]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hstat x hx.1.le, mul_zero]
    rw [h0, zero_add, hrefl0, mul_zero, zero_add]
  have hlim0 : Tendsto (fun R ↦ (f R * flux b a piTilde R +
        piTilde R * a R * derivWithin f (Set.Ici 0) R) -
      piTilde 0 * a 0 * derivWithin f (Set.Ici 0) 0) atTop
      (𝓝 (0 - piTilde 0 * a 0 * derivWithin f (Set.Ici 0) 0)) :=
    hinf.sub_const _
  have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), piTilde x * generatorOf b a f x =
      -(piTilde 0 * a 0 * derivWithin f (Set.Ici 0) 0) := by
    simpa only [zero_sub] using tendsto_nhds_unique (htend_Ioi.congr' hev) hlim0
  have hIci_eq : ∫ x in Set.Ici (0 : ℝ), piTilde x * generatorOf b a f x =
      ∫ x in Set.Ioi (0 : ℝ), piTilde x * generatorOf b a f x :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [hIci_eq, hIoi_eq]
  have hbc' : a 0 * derivWithin f (Set.Ici 0) 0 = κ * generatorOf b a f 0 := hbc
  linear_combination -(piTilde 0) * hbc'

/-- **Weak stationary identity for compactly supported `f`**: when `f` has compact support and
satisfies `stickyBC b σ κ f`, the integrability and decay conditions at infinity hold
automatically. -/
theorem weak_stationary_identity_of_compactSupport {f piTilde σ b : ℝ → ℝ} {κ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hf_cpt : HasCompactSupport f)
    (hpi : ContDiffOn ℝ 2 piTilde (Set.Ici 0))
    (hσ : ContDiffOn ℝ 2 σ (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hstat : ∀ x ∈ Set.Ici (0 : ℝ), formalAdjoint b (diffCoeff σ) piTilde x = 0)
    (hrefl0 : flux b (diffCoeff σ) piTilde 0 = 0)
    (hbc : stickyBC b σ κ f) :
    (∫ x in Set.Ici (0 : ℝ), piTilde x * generator b σ f x) +
      piTilde 0 * κ * generator b σ f 0 = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  have ha_cd := contDiffOn_diffCoeff hσ
  obtain ⟨R, hR0, hR⟩ : ∃ R > (0 : ℝ), ∀ x, R ≤ x → f x = 0 := by
    obtain ⟨M, hM⟩ := IsCompact.bddAbove hf_cpt
    refine ⟨max M 1 + 1, by positivity, fun x hx ↦ ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    exact not_lt_of_ge (hM hmem) (lt_of_le_of_lt (le_max_left M 1) (by linarith))
  have hzero_on : ∀ x > R, f x = 0 ∧ derivWithin f (Set.Ici 0) x = 0 ∧
      derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x = 0 := by
    intro x hx
    have hf_ev : f =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦ hR y (le_of_lt hy)
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioi_mem_nhds (hR0.trans hx)) Set.Ioi_subset_Ici_self
    have h1 : derivWithin f (Set.Ici 0) x = 0 := by
      rw [derivWithin_of_mem_nhds hnhds, hf_ev.deriv_eq]; simp
    have hf'_ev : derivWithin f (Set.Ici 0) =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦ by
        change derivWithin f (Set.Ici 0) y = 0
        have hy0 : Set.Ici (0 : ℝ) ∈ 𝓝 y :=
          Filter.mem_of_superset (Ioi_mem_nhds (hR0.trans hy)) Set.Ioi_subset_Ici_self
        have hfy : f =ᶠ[𝓝 y] 0 :=
          Filter.mem_of_superset (Ioi_mem_nhds hy) fun z hz ↦ hR z (le_of_lt hz)
        rw [derivWithin_of_mem_nhds hy0, hfy.deriv_eq]; simp
    have h2 : derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) x = 0 := by
      rw [derivWithin_of_mem_nhds hnhds, hf'_ev.deriv_eq]; simp
    exact ⟨hR x hx.le, h1, h2⟩
  have hgen_cont : ContinuousOn (generator b σ f) (Set.Ici 0) :=
    (hb.continuousOn.mul (hf.continuousOn_derivWithin hu (by norm_num))).add
      (ha_cd.continuousOn.mul
        ((hf.derivWithin (m := 1) hu (by norm_num)).continuousOn_derivWithin hu (by norm_num)))
  have hint : IntegrableOn (fun x ↦ piTilde x * generator b σ f x) (Set.Ici 0) volume :=
    integrableOn_Ici_of_continuousOn_support (by positivity : 0 < R + 1)
      ((hpi.continuousOn.mul hgen_cont).mono Set.Icc_subset_Ici_self)
      fun x hx ↦ by
        obtain ⟨_, h1, h2⟩ := hzero_on x (by linarith)
        simp [generator_apply, h1, h2]
  have hinf : Tendsto (fun x ↦ f x * flux b (diffCoeff σ) piTilde x +
      piTilde x * diffCoeff σ x * derivWithin f (Set.Ici 0) x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    obtain ⟨hf0, h1, _⟩ := hzero_on x hx
    simp [hf0, h1]
  exact weak_stationary_identity hf hpi ha_cd hb hstat hrefl0
    ((stickyBC_iff_stickyBCOf b σ κ f).mp hbc) hint hinf

/-- Total probability `∫_0^∞ p₁(t, x) dx + p₀(t)`. -/
def totalProbability (p₁ : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Set.Ici (0 : ℝ), p₁ t x) + p₀ t

/-- Definitional unfolding for `totalProbability`. -/
theorem totalProbability_def (p₁ : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) :
    totalProbability p₁ p₀ = fun t ↦ (∫ x in Set.Ici (0 : ℝ), p₁ t x) + p₀ t := rfl

/-- Pointwise evaluation of `totalProbability`. -/
@[simp, grind =]
theorem totalProbability_apply (p₁ : ℝ → ℝ → ℝ) (p₀ : ℝ → ℝ) (t : ℝ) :
    totalProbability p₁ p₀ t = (∫ x in Set.Ici (0 : ℝ), p₁ t x) + p₀ t := rfl

/-- **Conservation of total probability**: if `p₁(t, ·)` is compactly supported in `[0, R]` and
evolves via `∂_t p₁ = ℒ^* p₁` while the boundary atom `p₀(t)` evolves via `∂_t p₀ = -j|_{x=0}`,
then `d/dt (∫_0^∞ p₁(t, x) dx + p₀(t)) = 0`. -/
theorem hasDerivAt_totalProbability_eq_zero {p₁ p₁_t : ℝ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    {b a : ℝ → ℝ} {t₀ R : ℝ} (hR : 0 < R)
    {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hp₁_cont : ContinuousOn (Function.uncurry p₁) (s ×ˢ Set.Icc 0 R))
    (hp₁_t_cont : ContinuousOn (Function.uncurry p₁_t) (s ×ˢ Set.Icc 0 R))
    (hp₁_t_deriv : ∀ t ∈ s, ∀ x ∈ Set.Icc 0 R, HasDerivAt (fun r ↦ p₁ r x) (p₁_t t x) t)
    (hp₁_supp : ∀ t ∈ s, ∀ x, R ≤ x → p₁ t x = 0)
    (hp₁_cd : ContDiffOn ℝ 2 (p₁ t₀) (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hfp : ∀ x ∈ Set.Ici (0 : ℝ), p₁_t t₀ x = formalAdjoint b a (p₁ t₀) x)
    (hp₀_deriv : HasDerivAt p₀ (-flux b a (p₁ t₀) 0) t₀) :
    HasDerivAt (totalProbability p₁ p₀) 0 t₀ := by
  have hu : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici (0 : ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let u := Metric.closedBall t₀ (ε / 2)
  have hu_nhds : u ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (half_pos hε)
  have hu_sub : u ⊆ s := fun t ht ↦ hball (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp ht).trans_lt (half_lt_self hε)))
  have hu_cpt : IsCompact (u ×ˢ Set.Icc 0 R) := (isCompact_closedBall t₀ (ε / 2)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hu_cpt.exists_bound_of_continuousOn
    (hp₁_t_cont.mono (Set.prod_mono hu_sub Subset.rfl))
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (p₁ t) (volume.restrict (Ι 0 R)) :=
    Filter.mem_of_superset hu_nhds fun t ht ↦
      ((hp₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨hu_sub ht, hx⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [Set.uIoc_of_le hR.le]; exact Set.Ioc_subset_Icc_self)
          le_rfl)
  have hF_int : IntervalIntegrable (p₁ t₀) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      (((hp₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨mem_of_mem_nhds hs, hx⟩).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hF'_meas : AEStronglyMeasurable (p₁_t t₀) (volume.restrict (Ι 0 R)) :=
    ((hp₁_t_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨mem_of_mem_nhds hs, hx⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hR.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have h_leibniz := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hu_nhds hF_meas hF_int hF'_meas
    (.of_forall fun x hx t ht ↦ by
      rw [Set.uIoc_of_le hR.le] at hx
      exact hM (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩)
    (intervalIntegrable_const)
    (.of_forall fun x hx t ht ↦ by
      rw [Set.uIoc_of_le hR.le] at hx
      exact hp₁_t_deriv t (hu_sub ht) x (Set.Ioc_subset_Icc_self hx))).2
  have hev_int : (fun t ↦ ∫ x in Set.Ici (0 : ℝ), p₁ t x) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ x in (0 : ℝ)..R, p₁ t x := by
    filter_upwards [hs] with t ht
    exact setIntegral_Ici_eq_interval_of_supp hR (hp₁_supp t ht)
  have hp₁_t0_deriv : HasDerivAt (fun t ↦ ∫ x in Set.Ici (0 : ℝ), p₁ t x)
      (∫ x in (0 : ℝ)..R, p₁_t t₀ x) t₀ :=
    h_leibniz.congr_of_eventuallyEq hev_int
  have hflux_cd := contDiffOn_flux hp₁_cd ha hb
  have hflux_R : flux b a (p₁ t₀) R = 0 :=
    flux_zero_of_eq_zero_ge hp₁_cd ha hR (hp₁_supp t₀ (mem_of_mem_nhds hs)) le_rfl
  have hflux_cont : ContinuousOn (flux b a (p₁ t₀)) (Set.Icc 0 R) :=
    hflux_cd.continuousOn.mono Set.Icc_subset_Ici_self
  have hflux'_cont : ContinuousOn (derivWithin (flux b a (p₁ t₀)) (Set.Ici 0)) (Set.Icc 0 R) :=
    (hflux_cd.continuousOn_derivWithin hu (by norm_num)).mono Set.Icc_subset_Ici_self
  have hflux_deriv : ∀ x ∈ Set.Ioo 0 R,
      HasDerivAt (flux b a (p₁ t₀)) (derivWithin (flux b a (p₁ t₀)) (Set.Ici 0) x) x :=
    fun x hx ↦ (hasDerivWithinAt_of_contDiffOn_one hflux_cd hx.1.le).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds hx.1) Set.Ioi_subset_Ici_self)
  have hftc : ∫ x in (0 : ℝ)..R, p₁_t t₀ x = flux b a (p₁ t₀) 0 := by
    have hcongr : ∫ x in (0 : ℝ)..R, p₁_t t₀ x =
        -∫ x in (0 : ℝ)..R, derivWithin (flux b a (p₁ t₀)) (Set.Ici 0) x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hR.le] at hx
      rw [hfp x hx.1, formalAdjoint_eq_neg_derivWithin_flux]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hflux_cont hflux_deriv
      (hflux'_cont.intervalIntegrable_of_Icc hR.le), hflux_R]
    ring
  rw [hftc] at hp₁_t0_deriv
  exact (hp₁_t0_deriv.fun_add hp₀_deriv).congr_deriv (add_neg_cancel _)

/-- **Conservation of total probability under the Fokker-Planck closure `p₀(t) = κ p₁(t, 0)`**:
for compactly supported smooth `p₁` solving the forward sticky Fokker-Planck system,
`d/dt (∫_0^∞ p₁(t, x) dx + κ p₁(t, 0)) = 0`. -/
theorem hasDerivAt_totalProbability_eq_zero_of_solves_FP {p₁ p₁_t : ℝ → ℝ → ℝ}
    {b a : ℝ → ℝ} {κ t₀ R : ℝ} (hR : 0 < R) {s : Set ℝ} (hs : s ∈ 𝓝 t₀)
    (hp₁_cont : ContinuousOn (Function.uncurry p₁) (s ×ˢ Set.Icc 0 R))
    (hp₁_t_cont : ContinuousOn (Function.uncurry p₁_t) (s ×ˢ Set.Icc 0 R))
    (hp₁_t_deriv : ∀ t ∈ s, ∀ x ∈ Set.Icc 0 R, HasDerivAt (fun r ↦ p₁ r x) (p₁_t t x) t)
    (hp₁_supp : ∀ t ∈ s, ∀ x, R ≤ x → p₁ t x = 0)
    (hp₁_cd : ContDiffOn ℝ 2 (p₁ t₀) (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hfp : ∀ x ∈ Set.Ici (0 : ℝ), p₁_t t₀ x = formalAdjoint b a (p₁ t₀) x)
    (hfp_bc : κ * formalAdjoint b a (p₁ t₀) 0 = -flux b a (p₁ t₀) 0) :
    HasDerivAt (totalProbability p₁ (fun t ↦ κ * p₁ t 0)) 0 t₀ := by
  have hp₀_deriv : HasDerivAt (fun t ↦ κ * p₁ t 0) (-flux b a (p₁ t₀) 0) t₀ := by
    have hd := (hp₁_t_deriv t₀ (mem_of_mem_nhds hs) 0 ⟨le_rfl, hR.le⟩).const_mul κ
    rwa [hfp 0 self_mem_Ici, hfp_bc] at hd
  exact hasDerivAt_totalProbability_eq_zero hR hs hp₁_cont hp₁_t_cont hp₁_t_deriv hp₁_supp
    hp₁_cd ha hb hfp hp₀_deriv

/-- Sticky pairing `⟨g, ρ⟩ = ∫_0^∞ g(x) p(x) dx + κ g(0) p(0)` against the sticky measure
`ρ = p (1 + κ δ₀)`. -/
def stickyPairing (g : ℝ → ℝ) (κ : ℝ) (p : ℝ → ℝ) : ℝ :=
  (∫ x in Set.Ici (0 : ℝ), g x * p x) + κ * g 0 * p 0

/-- Definitional unfolding for `stickyPairing`. -/
theorem stickyPairing_def (g : ℝ → ℝ) (κ : ℝ) (p : ℝ → ℝ) :
    stickyPairing g κ p = (∫ x in Set.Ici (0 : ℝ), g x * p x) + κ * g 0 * p 0 := rfl

/-- Pointwise evaluation of `stickyPairing`. -/
@[simp, grind =]
theorem stickyPairing_apply (g : ℝ → ℝ) (κ : ℝ) (p : ℝ → ℝ) :
    stickyPairing g κ p = (∫ x in Set.Ici (0 : ℝ), g x * p x) + κ * g 0 * p 0 := rfl

private lemma stickyPairing_generatorOf_eq {f p a b : ℝ → ℝ} {κ R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hp : ContDiffOn ℝ 2 p (Set.Ici 0))
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hp_supp : ∀ x, R ≤ x → p x = 0) (hbc : stickyBCOf b a κ f) :
    stickyPairing (generatorOf b a f) κ p =
      (∫ x in Set.Ici (0 : ℝ), f x * formalAdjoint b a p x) - f 0 * flux b a p 0 := by
  have hflux_R : flux b a p R = 0 := flux_zero_of_eq_zero_ge hp ha hR hp_supp le_rfl
  have hpR : p R = 0 := hp_supp R le_rfl
  have hint_eq1 : ∫ x in Set.Ici (0 : ℝ), generatorOf b a f x * p x =
      ∫ x in (0 : ℝ)..R, p x * generatorOf b a f x := by
    rw [← setIntegral_Ici_eq_interval_of_supp hR (fun x hx ↦ by simp [hp_supp x hx])]
    exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ mul_comm _ _
  have hint_eq2 : ∫ x in Set.Ici (0 : ℝ), f x * formalAdjoint b a p x =
      ∫ x in (0 : ℝ)..R, f x * formalAdjoint b a p x :=
    setIntegral_Ici_eq_interval_of_supp hR fun x hx ↦ by
      rw [formalAdjoint_zero_of_eq_zero_ge hp ha hb hR hp_supp hx, mul_zero]
  have hibp := integral_Icc_mul_generatorOf hf hp ha hb hR.le
  rw [stickyPairing_apply, hint_eq1, hibp, ← hint_eq2, hflux_R, hpR]
  have hbc' : a 0 * derivWithin f (Set.Ici 0) 0 = κ * generatorOf b a f 0 := hbc
  linear_combination -(p 0) * hbc'

/-- Exact difference identity between `⟨f, ∂_t ρ⟩` and `⟨ℒ f, ρ⟩` for any `C²` test function `f`
satisfying `stickyBCOf b a κ f` and compactly supported `p₁`. -/
theorem stickyPairing_sub_generator_eq {f p₁ p₁_t a b : ℝ → ℝ} {κ R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hp₁ : ContDiffOn ℝ 2 p₁ (Set.Ici 0))
    (hp₁_t_cont : ContinuousOn p₁_t (Set.Ici 0))
    (hp₁_supp : ∀ x, R ≤ x → p₁ x = 0) (hp₁_t_supp : ∀ x, R ≤ x → p₁_t x = 0)
    (ha : ContDiffOn ℝ 2 a (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hbc : stickyBCOf b a κ f) :
    stickyPairing f κ p₁_t - stickyPairing (generatorOf b a f) κ p₁ =
      (∫ x in Set.Ici (0 : ℝ), f x * (p₁_t x - formalAdjoint b a p₁ x)) +
        f 0 * (κ * p₁_t 0 + flux b a p₁ 0) := by
  have hint_pt : IntegrableOn (fun x ↦ f x * p₁_t x) (Set.Ici 0) volume :=
    integrableOn_Ici_of_continuousOn_support hR
      ((hf.continuousOn.mul hp₁_t_cont).mono Set.Icc_subset_Ici_self)
      fun x hx ↦ by simp [hp₁_t_supp x hx.le]
  have hint_fa : IntegrableOn (fun x ↦ f x * formalAdjoint b a p₁ x) (Set.Ici 0) volume :=
    integrableOn_Ici_of_continuousOn_support hR
      ((hf.continuousOn.mul (continuousOn_formalAdjoint hp₁ ha hb)).mono Set.Icc_subset_Ici_self)
      fun x hx ↦ by rw [formalAdjoint_zero_of_eq_zero_ge hp₁ ha hb hR hp₁_supp hx.le, mul_zero]
  have hsub_int : (∫ x in Set.Ici (0 : ℝ), f x * p₁_t x) -
      (∫ x in Set.Ici (0 : ℝ), f x * formalAdjoint b a p₁ x) =
      ∫ x in Set.Ici (0 : ℝ), f x * (p₁_t x - formalAdjoint b a p₁ x) := by
    rw [← integral_sub hint_pt hint_fa]
    exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by ring
  rw [stickyPairing_generatorOf_eq hR hf hp₁ ha hb hp₁_supp hbc, stickyPairing_apply]
  linarith [hsub_int]

/-- **Forward-backward adjoint identity (`⟨f, ∂_t ρ⟩ = ⟨ℒ f, ρ⟩`)**: for compactly supported
smooth `p₁` solving the sticky Fokker-Planck equation and any `C²` test function `f` satisfying
`stickyBC b σ κ f`, `stickyPairing f κ p₁_t = stickyPairing (generator b σ f) κ p₁`. -/
theorem adjoint_identity_of_FP {f p₁ p₁_t σ b : ℝ → ℝ} {κ R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hp₁ : ContDiffOn ℝ 2 p₁ (Set.Ici 0))
    (hp₁_t_cont : ContinuousOn p₁_t (Set.Ici 0))
    (hp₁_supp : ∀ x, R ≤ x → p₁ x = 0) (hp₁_t_supp : ∀ x, R ≤ x → p₁_t x = 0)
    (hσ : ContDiffOn ℝ 2 σ (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0))
    (hbc : stickyBC b σ κ f)
    (hfp : ∀ x ∈ Set.Ici (0 : ℝ), p₁_t x = formalAdjoint b (diffCoeff σ) p₁ x)
    (hfp_bc : κ * formalAdjoint b (diffCoeff σ) p₁ 0 = -flux b (diffCoeff σ) p₁ 0) :
    stickyPairing f κ p₁_t = stickyPairing (generator b σ f) κ p₁ := by
  have hdiff := stickyPairing_sub_generator_eq hR hf hp₁ hp₁_t_cont hp₁_supp hp₁_t_supp
    (contDiffOn_diffCoeff hσ) hb ((stickyBC_iff_stickyBCOf b σ κ f).mp hbc)
  have h0_int : ∫ x in Set.Ici (0 : ℝ),
      f x * (p₁_t x - formalAdjoint b (diffCoeff σ) p₁ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hfp x hx, sub_self, mul_zero]
  have h0_bc : κ * p₁_t 0 + flux b (diffCoeff σ) p₁ 0 = 0 := by
    rw [hfp 0 self_mem_Ici, hfp_bc]; ring
  rw [h0_int, h0_bc, mul_zero, add_zero] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma stickyBC_of_eventuallyEq_const {b σ : ℝ → ℝ} {κ c : ℝ} {f : ℝ → ℝ}
    (hf : f =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c) : stickyBC b σ κ f := by
  have h0 : derivWithin f (Set.Ici 0) 0 = 0 := by
    have hd : HasDerivAt f 0 0 := (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq hf
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
  have hev_deriv : derivWithin f (Set.Ici 0) =ᶠ[𝓝[Set.Ici (0 : ℝ)] (0 : ℝ)] 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf
    change ∀ᶠ y in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), derivWithin f (Set.Ici 0) y = 0
    rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun y hy hy0 ↦ ?_⟩
    have hf_y : f =ᶠ[𝓝 y] fun _ ↦ c :=
      Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun z hz ↦
        hball (lt_of_le_of_lt (dist_triangle z y 0) (by linarith))⟩
    have hd_y : HasDerivAt f 0 y := (hasDerivAt_const y c).congr_of_eventuallyEq hf_y
    exact hd_y.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) y hy0)
  have h00 : derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) 0 = 0 := by
    have hd2 : HasDerivWithinAt (fun y ↦ derivWithin f (Set.Ici 0) y) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev_deriv h0
    exact hd2.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)
  simp [stickyBC_iff, h0, h00]

/-- **Forward-backward equivalence**: for compactly supported `C²` `p₁` with continuous `p₁_t`,
`⟨f, ∂_t ρ⟩ = ⟨ℒ f, ρ⟩` holds for every `C²` test function `f` satisfying `stickyBC b σ κ f`
if and only if `p₁` solves the sticky Fokker-Planck equation `∂_t p₁ = ℒ^* p₁` on `[0, ∞)` and
`κ ℒ^* p₁(0) = -j(0)`. -/
theorem adjoint_identity_iff_FP {p₁ p₁_t σ b : ℝ → ℝ} {κ R : ℝ} (hR : 0 < R)
    (hp₁ : ContDiffOn ℝ 2 p₁ (Set.Ici 0)) (hp₁_t_cont : ContinuousOn p₁_t (Set.Ici 0))
    (hp₁_supp : ∀ x, R ≤ x → p₁ x = 0) (hp₁_t_supp : ∀ x, R ≤ x → p₁_t x = 0)
    (hσ : ContDiffOn ℝ 2 σ (Set.Ici 0)) (hb : ContDiffOn ℝ 1 b (Set.Ici 0)) :
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → stickyBC b σ κ f →
        stickyPairing f κ p₁_t = stickyPairing (generator b σ f) κ p₁) ↔
      ((∀ x ∈ Set.Ici (0 : ℝ), p₁_t x = formalAdjoint b (diffCoeff σ) p₁ x) ∧
        κ * formalAdjoint b (diffCoeff σ) p₁ 0 = -flux b (diffCoeff σ) p₁ 0) := by
  have ha_cd := contDiffOn_diffCoeff hσ
  refine ⟨fun hall ↦ ?_, fun ⟨hfp, hfp_bc⟩ f hf hbc ↦
    adjoint_identity_of_FP hR hf.contDiffOn hp₁ hp₁_t_cont hp₁_supp hp₁_t_supp hσ hb hbc
      hfp hfp_bc⟩
  let g (x : ℝ) : ℝ := p₁_t x - formalAdjoint b (diffCoeff σ) p₁ x
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hp₁_t_cont.sub (continuousOn_formalAdjoint hp₁ ha_cd hb)
  have hg_pos : ∀ x₀ > (0 : ℝ), g x₀ = 0 := by
    intro x₀ hx₀
    by_contra hne
    wlog hpos : 0 < g x₀ generalizing p₁ p₁_t with h
    · have hfa_neg : formalAdjoint b (diffCoeff σ) (-p₁) =
          -formalAdjoint b (diffCoeff σ) p₁ := by
        ext y
        let H := fun z ↦ diffCoeff σ z * p₁ z
        have heq1 : (fun z ↦ diffCoeff σ z * (-p₁) z) = -H := by ext z; simp [H]
        have hd_neg (w : ℝ) : derivWithin (fun z ↦ diffCoeff σ z * (-p₁) z) (Set.Ici 0) w =
            -derivWithin H (Set.Ici 0) w := by
          rw [heq1, derivWithin.neg]
        have heq2 : (fun w ↦ -b w * (-p₁) w +
              derivWithin (fun z ↦ diffCoeff σ z * (-p₁) z) (Set.Ici 0) w) =
            -(fun w ↦ -b w * p₁ w + derivWithin H (Set.Ici 0) w) := by
          ext w; rw [hd_neg w]; simp [H]; ring
        change derivWithin (fun w ↦ -b w * (-p₁) w +
          derivWithin (fun z ↦ diffCoeff σ z * (-p₁) z) (Set.Ici 0) w) (Set.Ici 0) y = _
        rw [heq2, derivWithin.neg]
        rfl
      have hneg : 0 < (-p₁_t) x₀ - formalAdjoint b (diffCoeff σ) (-p₁) x₀ := by
        rw [hfa_neg]
        have hlt : p₁_t x₀ - formalAdjoint b (diffCoeff σ) p₁ x₀ < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) hne
        simp only [Pi.neg_apply, sub_neg_eq_add]; linarith
      refine h hp₁.neg hp₁_t_cont.neg (fun x hx ↦ by simp [hp₁_supp x hx])
        (fun x hx ↦ by simp [hp₁_t_supp x hx])
        (fun f hf hbc ↦ by
          have h1 : stickyPairing f κ (-p₁_t) = -stickyPairing f κ p₁_t := by
            simp only [stickyPairing_apply, Pi.neg_apply, mul_neg, integral_neg]; ring
          have h2 : stickyPairing (generator b σ f) κ (fun x ↦ -p₁ x) =
              -stickyPairing (generator b σ f) κ p₁ := by
            simp only [stickyPairing_apply, mul_neg, integral_neg]; ring
          rw [h1, h2, hall f hf hbc])
        (hp₁_t_cont.neg.sub (continuousOn_formalAdjoint hp₁.neg ha_cd hb))
        (ne_of_gt hneg) hneg
    have hnhds : {x : ℝ | 0 < x ∧ 0 < g x} ∈ 𝓝 x₀ := by
      have h1 : Set.Ioi (0 : ℝ) ∈ 𝓝 x₀ := Ioi_mem_nhds hx₀
      have h2 : {x : ℝ | 0 < g x} ∈ 𝓝[Set.Ici 0] x₀ :=
        (hg_cont x₀ hx₀.le).eventually (Ioi_mem_nhds hpos)
      rw [nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset h1 Set.Ioi_subset_Ici_self)] at h2
      exact Filter.inter_mem h1 h2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let δ : ℝ := min ε (x₀ / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hx₀)
    let bump : ContDiffBump x₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    have hbump_cd : ContDiff ℝ 2 (bump : ℝ → ℝ) := bump.contDiff
    have hzero_near0 : (bump : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      refine Metric.eventually_nhds_iff.mpr ⟨x₀ / 2, half_pos hx₀, fun y hy ↦ ?_⟩
      apply bump.zero_of_le_dist
      rw [Real.dist_eq] at hy ⊢
      have hy_lt : y < x₀ / 2 := (abs_lt.mp (by simpa using hy)).2
      have hδ_le : bump.rOut ≤ x₀ / 2 := min_le_right _ _
      linarith [le_abs_self (x₀ - y), abs_sub_comm y x₀]
    have hbc : stickyBC b σ κ (bump : ℝ → ℝ) := stickyBC_of_eventuallyEq_const hzero_near0
    have hdiff := stickyPairing_sub_generator_eq hR hbump_cd.contDiffOn hp₁ hp₁_t_cont hp₁_supp
      hp₁_t_supp ha_cd hb ((stickyBC_iff_stickyBCOf b σ κ bump).mp hbc)
    rw [show generatorOf b (diffCoeff σ) (bump : ℝ → ℝ) = generator b σ bump from rfl,
      hall bump hbump_cd hbc, sub_self, hzero_near0.eq_of_nhds, Pi.zero_apply, zero_mul,
      add_zero] at hdiff
    have hnn_int : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ (bump : ℝ → ℝ) x * g x := fun x _ ↦ by
      by_cases hx : dist x x₀ < bump.rOut
      · exact mul_nonneg bump.nonneg (hball (lt_of_lt_of_le hx (min_le_left _ _))).2.le
      · rw [bump.zero_of_le_dist (not_lt.mp hx), zero_mul]
    have hint_g : IntegrableOn (fun x ↦ (bump : ℝ → ℝ) x * g x) (Set.Ici 0) volume := by
      refine integrableOn_Ici_of_continuousOn_support (by positivity : 0 < x₀ + δ)
        ((hbump_cd.continuous.continuousOn.mul hg_cont).mono Set.Icc_subset_Ici_self)
        fun x hx ↦ ?_
      have hdist : bump.rOut ≤ dist x x₀ := by
        rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self (x - x₀))
      rw [bump.zero_of_le_dist hdist, zero_mul]
    let a₀ : ℝ := x₀ - δ / 4
    let b₀ : ℝ := x₀ + δ / 4
    have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith
    have hIcc_sub : Set.Icc a₀ b₀ ⊆ Set.Ici 0 := fun x hx ↦ by
      change 0 ≤ x
      dsimp [a₀] at hx
      have hδ_le : δ ≤ x₀ / 2 := min_le_right _ _
      linarith [hx.1, hδ_le, hx₀]
    have hIcc_ball : ∀ x ∈ Set.Icc a₀ b₀, x ∈ Metric.closedBall x₀ bump.rIn := fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [a₀, b₀, bump] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    have hIcc_pos : ∀ x ∈ Set.Icc a₀ b₀, 0 < (bump : ℝ → ℝ) x * g x := fun x hx ↦ by
      rw [bump.one_of_mem_closedBall (hIcc_ball x hx), one_mul]
      refine (hball ?_).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [a₀, b₀] at hx ⊢
      have hδε : δ ≤ ε := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hcont_ab : ContinuousOn (fun x ↦ (bump : ℝ → ℝ) x * g x) (Set.Icc a₀ b₀) :=
      hbump_cd.continuous.continuousOn.mul (hg_cont.mono hIcc_sub)
    obtain ⟨xm, hxm_mem, hxm_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨x₀, by dsimp [a₀, b₀]; constructor <;> linarith⟩ hcont_ab
    let m := (bump : ℝ → ℝ) xm * g xm
    have hm_pos : 0 < m := hIcc_pos xm hxm_mem
    have hint_ge : ∫ x in Set.Icc a₀ b₀, (bump : ℝ → ℝ) x * g x ≤
        ∫ x in Set.Ici (0 : ℝ), (bump : ℝ → ℝ) x * g x :=
      setIntegral_mono_set hint_g (ae_restrict_of_forall_mem measurableSet_Ici hnn_int)
        (.of_forall fun _ h ↦ hIcc_sub h)
    have hint_min : m * (b₀ - a₀) ≤ ∫ x in Set.Icc a₀ b₀, (bump : ℝ → ℝ) x * g x := by
      have hconst : ∫ _ in Set.Icc a₀ b₀, m = m * (b₀ - a₀) := by
        simp [Measure.real, Real.volume_Icc, hab₀.le, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (by simp))
        hcont_ab.integrableOn_Icc measurableSet_Icc fun x hx ↦ hxm_min hx
    have hpos_int : 0 < ∫ x in Set.Ici (0 : ℝ), (bump : ℝ → ℝ) x * g x :=
      lt_of_lt_of_le (mul_pos hm_pos (sub_pos.mpr hab₀)) (hint_min.trans hint_ge)
    linarith [hdiff]
  have hg_all : ∀ x ∈ Set.Ici (0 : ℝ), g x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hgt
    · have htend_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n ↦ by change 0 ≤ _; positivity)
      have htend_g : Tendsto (fun n : ℕ ↦ g ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (g 0)) :=
        (hg_cont 0 self_mem_Ici).tendsto.comp htend_seq
      have hzero_seq : (fun n : ℕ ↦ g ((1 : ℝ) / ((n : ℝ) + 1))) = 0 :=
        funext fun n ↦ hg_pos _ (by positivity)
      rw [hzero_seq] at htend_g
      exact tendsto_nhds_unique htend_g tendsto_const_nhds
    · exact hg_pos x hgt
  have hfp : ∀ x ∈ Set.Ici (0 : ℝ), p₁_t x = formalAdjoint b (diffCoeff σ) p₁ x := fun x hx ↦
    sub_eq_zero.mp (hg_all x hx)
  refine ⟨hfp, ?_⟩
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb₀_cd : ContDiff ℝ 2 (b₀ : ℝ → ℝ) := b₀.contDiff
  have hb₀_bc : stickyBC b σ κ (b₀ : ℝ → ℝ) := stickyBC_of_eventuallyEq_const b₀.eventuallyEq_one
  have hdiff₀ := stickyPairing_sub_generator_eq hR hb₀_cd.contDiffOn hp₁ hp₁_t_cont hp₁_supp
    hp₁_t_supp ha_cd hb ((stickyBC_iff_stickyBCOf b σ κ b₀).mp hb₀_bc)
  have h0_int : ∫ x in Set.Ici (0 : ℝ), b₀ x * (p₁_t x - formalAdjoint b (diffCoeff σ) p₁ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [show p₁_t x - formalAdjoint b (diffCoeff σ) p₁ x = g x from rfl, hg_all x hx, mul_zero]
  have hb₀_0 : (b₀ : ℝ → ℝ) 0 = 1 :=
    b₀.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  rw [show generatorOf b (diffCoeff σ) (b₀ : ℝ → ℝ) = generator b σ b₀ from rfl,
    hall b₀ hb₀_cd hb₀_bc, sub_self, h0_int, zero_add, hb₀_0, one_mul,
    hfp 0 self_mem_Ici] at hdiff₀
  linarith [hdiff₀]

end ForwardBackwardIdentities

end Papers.arxiv_2606_27259

end
end
