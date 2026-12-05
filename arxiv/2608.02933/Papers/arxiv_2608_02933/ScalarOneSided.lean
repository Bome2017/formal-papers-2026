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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Sided Scalar Sampling Bounds, Smooth Superconvergence, and the Sharp Kink Benchmark

One-dimensional theory of continuous and sampled attractor intensities for scalar autonomous
systems $\dot{x} = f(x)$ whose basin $\mathcal{D}(\{a\}) = (b, \infty)$ is bounded on the escape
side only, formalized under standard Lean axioms:

1. **Scalar semiflow monotonicity and controlled barriers**: order-preservation of `forwardFlow f t`
   on `ℝ`, positive invariance of `[b, a]` between equilibria, and left/right $L^\infty$-controlled
   barriers.
2. **One-sided continuous and sampled intensity formulas and bounds**: exact identities
   $\mu(\{a\}) = \max_{x \in [b, a]} f(x)$ and $\mu_h(\{a\}) = \max_{x \in [b, a]} (\phi^h(x) - x)$,
   Grönwall-free upper bound and localized lower bound
   $\mu(\{a\}) \frac{1 - e^{-L h}}{L h} \le \frac{\mu_h(\{a\})}{h} \le \mu(\{a\})$, and convergence
   from below as $h \to 0^+$.
3. **Second-order convergence for smooth scalar folds**: for $f \in C^2([b, a])$ with
   $L_2 = \sup_{[b, a]} |f''|$,
   $0 \le \mu(\{a\}) - \frac{\mu_h(\{a\})}{h} \le \frac{L_2 \mu(\{a\})^2}{6} h^2$.
4. **Sharp first-order piecewise-linear benchmark**: explicit flow and intensities for
   $f(x) = \min(x, 1 - x)$ with attractor $\{1\}$ and basin $(0, \infty)$, giving
   $\mu(\{1\}) = 1/2$, $\mu_h(\{1\}) = 1 - e^{-h/2}$ uniquely maximized at
   $x_h^* = \frac{1}{2} e^{-h/2}$, and
   $\frac{\mu_h(\{1\})}{h} = \frac{1}{2} - \frac{h}{8} + O(h^2)$.

## Main declarations

* `Papers.«arxiv-2608.02933».monotone_forwardFlow`,
  `Papers.«arxiv-2608.02933».controlledTrajectory_ge_of_gt_control`,
  `Papers.«arxiv-2608.02933».controlledTrajectory_le_of_le_neg_control`
* `Papers.«arxiv-2608.02933».continuousIntensity_singleton_eq_sSup`,
  `Papers.«arxiv-2608.02933».sampledIntensity_singleton_eq_sSup`,
  `Papers.«arxiv-2608.02933».sampledIntensity_div_bounds`,
  `Papers.«arxiv-2608.02933».scalar_one_sided_sampling`,
  `Papers.«arxiv-2608.02933».tendsto_sampledIntensity_div_nhdsGT_zero`
* `Papers.«arxiv-2608.02933».scalar_second_order_convergence`
* `Papers.«arxiv-2608.02933».sharpScalarField`, `Papers.«arxiv-2608.02933».sharpScalarFlow`,
  `Papers.«arxiv-2608.02933».forwardFlow_sharpScalarField_eq`,
  `Papers.«arxiv-2608.02933».isAttractor_sharpScalarField`,
  `Papers.«arxiv-2608.02933».basin_sharpScalarField`,
  `Papers.«arxiv-2608.02933».continuousIntensity_sharpScalarField`,
  `Papers.«arxiv-2608.02933».sampledIntensity_sharpScalarField`,
  `Papers.«arxiv-2608.02933».isBigO_sampledIntensity_sharpScalarField_sub`,
  `Papers.«arxiv-2608.02933».tendsto_sampledIntensity_sharpScalarField_first_order`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{prop:scalar-one-sided}`, `\label{eq:scalar-one-sided-continuous}`,
  `\label{eq:scalar-one-sided-discrete}`, `\label{eq:scalar-one-sided-bounds}`,
  `\label{rem:one-sided-scope}`, `\label{cor:scalar-second-order}`,
  `\label{ex:sharp-scalar}`, `\label{rem:smooth-superconvergence}`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Scalar Semiflow Monotonicity, Equilibria, and Controlled Barriers -/

section ScalarBarriers

/-- For a locally Lipschitz forward-complete scalar vector field `f : ℝ → ℝ` and `t ≥ 0`, the
time-`t` map `forwardFlow f t` is order-preserving on `ℝ`. -/
theorem monotone_forwardFlow {f : ℝ → ℝ} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {t : ℝ} (ht : 0 ≤ t) : Monotone (forwardFlow f t) := by
  intro x y hxy
  by_contra! hlt
  have hxy_lt : x < y := hxy.lt_of_ne fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hcont : ContinuousOn (fun s ↦ forwardFlow f s x - forwardFlow f s y) (Icc 0 t) :=
    ((continuousOn_forwardFlow_time hf x).sub (continuousOn_forwardFlow_time hf y)).mono
      Icc_subset_Ici_self
  have h0_mem : (0 : ℝ) ∈ Icc (forwardFlow f 0 x - forwardFlow f 0 y)
      (forwardFlow f t x - forwardFlow f t y) := by
    simp only [forwardFlow_zero, mem_Icc]; exact ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτ, heq⟩ := intermediate_value_Icc ht hcont h0_mem
  have hτ_eq : forwardFlow f τ x = forwardFlow f τ y := sub_eq_zero.mp heq
  have hft_eq : forwardFlow f t x = forwardFlow f t y := by
    rw [show t = (t - τ) + τ by ring, forwardFlow_add hlip hf (sub_nonneg.mpr hτ.2) hτ.1 x,
      hτ_eq, ← forwardFlow_add hlip hf (sub_nonneg.mpr hτ.2) hτ.1 y]
  exact hlt.ne' hft_eq

/-- An equilibrium `f c = 0` of a locally Lipschitz vector field is fixed by `forwardFlow f t`. -/
theorem forwardFlow_eq_self_of_apply_eq_zero {f : ℝ → ℝ} (hlip : LocallyLipschitz f) {c : ℝ}
    (hc : f c = 0) (t : ℝ) : forwardFlow f t c = c := by
  rcases le_or_gt t 0 with ht | ht
  · exact forwardFlow_of_nonpos f ht c
  · refine (eq_forwardFlow_of_isGlobalForwardODESol (γ := fun _ ↦ c) hlip
      ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ ?_⟩ ht.le).symm
    rw [hc]; exact (hasDerivAt_const s c).hasDerivWithinAt

/-- The closed interval `[b, a]` between equilibria `f b = 0` and `f a = 0` is positively invariant
under `forwardFlow f t` (`t ≥ 0`). -/
theorem mapsTo_forwardFlow_Icc_of_eq_zero {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hfb : f b = 0) (hfa : f a = 0) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (forwardFlow f t) (Icc b a) (Icc b a) := fun x hx ↦
  ⟨by simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfb t] using
      monotone_forwardFlow hlip hf ht hx.1,
    by simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfa t] using
      monotone_forwardFlow hlip hf ht hx.2⟩

private lemma apply_nonneg_on_Icc {f : ℝ → ℝ} {b a : ℝ} (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) {x : ℝ} (hx : x ∈ Icc b a) : 0 ≤ f x := by
  rcases hx.1.eq_or_lt with rfl | hbx
  · simp [hfb]
  · exact hx.2.eq_or_lt.elim (fun h ↦ by rw [h, hfa]) (fun hxa ↦ (hf_pos x ⟨hbx, hxa⟩).le)

/-- On `[b, a]` where `f b = f a = 0` and `f > 0` on `(b, a)`, `forwardFlow f t x ≥ x` for `t ≥ 0`.
-/
theorem le_forwardFlow_of_mem_Icc {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc b a) :
    x ≤ forwardFlow f t x := by
  have hint : 0 ≤ ∫ s in 0..t, f (forwardFlow f s x) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      apply_nonneg_on_Icc hfb hfa hf_pos
        (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hs.1 hx)
  linarith [forwardFlow_eq_add_intervalIntegral hlip hf ht x]

/-- At every interior point `x ∈ (b, a)` where `f > 0`, `forwardFlow f h x > x` for `h > 0`. -/
theorem lt_forwardFlow_of_mem_Ioo {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioo b a) :
    x < forwardFlow f h x := by
  have hfx : 0 < f x := hf_pos x hx
  have hfg_c : ContinuousOn (fun s ↦ f (forwardFlow f s x)) (Icc 0 h) :=
    hlip.continuous.comp_continuousOn
      ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self)
  obtain ⟨δ, hδ_pos, hδ_cl⟩ := Metric.continuousWithinAt_iff.mp
    (hfg_c 0 ⟨le_rfl, hh.le⟩) (f x / 2) (half_pos hfx)
  let σ : ℝ := min h (δ / 2)
  have hσ_pos : 0 < σ := lt_min hh (half_pos hδ_pos)
  have hσ_le : σ ≤ h := min_le_left h (δ / 2)
  have hge_half : ∀ s ∈ Icc 0 σ, f x / 2 ≤ f (forwardFlow f s x) := fun s hs ↦ by
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact (hs.2.trans (min_le_right h (δ / 2))).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ_cl ⟨hs.1, hs.2.trans hσ_le⟩ hdist
    simp only [forwardFlow_zero, Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).1]
  have hint_0σ : σ * (f x / 2) ≤ ∫ s in 0..σ, f (forwardFlow f s x) := by
    calc σ * (f x / 2)
      _ = ∫ _ in 0..σ, (f x / 2) := by simp [smul_eq_mul]; ring
      _ ≤ ∫ s in 0..σ, f (forwardFlow f s x) :=
          intervalIntegral.integral_mono_on hσ_pos.le intervalIntegrable_const
            ((hfg_c.mono (Icc_subset_Icc_right hσ_le)).intervalIntegrable_of_Icc hσ_pos.le) hge_half
  have hint_σh : 0 ≤ ∫ s in σ..h, f (forwardFlow f s x) :=
    intervalIntegral.integral_nonneg hσ_le fun s hs ↦ apply_nonneg_on_Icc hfb hfa hf_pos
      (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa (hσ_pos.le.trans hs.1)
        (Ioo_subset_Icc_self hx))
  have hsplit : (∫ s in 0..σ, f (forwardFlow f s x)) + (∫ s in σ..h, f (forwardFlow f s x)) =
      ∫ s in 0..h, f (forwardFlow f s x) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hfg_c.mono (Icc_subset_Icc_right hσ_le)).intervalIntegrable_of_Icc hσ_pos.le)
      ((hfg_c.mono (Icc_subset_Icc_left hσ_pos.le)).intervalIntegrable_of_Icc hσ_le)
  linarith [hsplit, forwardFlow_eq_add_intervalIntegral hlip hf hh.le x,
    mul_pos hσ_pos (half_pos hfx)]

/-- On `[a, ∞)` where `f a = 0` and `f ≤ 0`, `forwardFlow f t x ≤ x` for all `t ≥ 0`. -/
theorem forwardFlow_le_of_ge {f : ℝ → ℝ} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {a : ℝ} (hfa : f a = 0) (hf_nonpos : ∀ x ≥ a, f x ≤ 0) {t : ℝ} (ht : 0 ≤ t) {x : ℝ}
    (hx : a ≤ x) : forwardFlow f t x ≤ x := by
  have hfg_c : ContinuousOn (fun s ↦ f (forwardFlow f s x)) (Icc 0 t) :=
    hlip.continuous.comp_continuousOn
      ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self)
  have hint : ∫ s in 0..t, f (forwardFlow f s x) ≤ ∫ _ in 0..t, (0 : ℝ) :=
    intervalIntegral.integral_mono_on ht (hfg_c.intervalIntegrable_of_Icc ht)
      intervalIntegrable_const fun s hs ↦ hf_nonpos _ <| by
        simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfa s] using
          monotone_forwardFlow hlip hf hs.1 hx
  rw [intervalIntegral.integral_zero] at hint
  linarith [forwardFlow_eq_add_intervalIntegral hlip hf ht x]

private lemma sub_eq_intervalIntegral_controlled {f u γ : ℝ → ℝ} {x₀ t τ σ : ℝ}
    (hf : Continuous f) (hu : IntegrableOn u (Icc 0 t))
    (hγ : IsControlledTrajectoryOn f u x₀ t γ) (hτ0 : 0 ≤ τ) (hτσ : τ ≤ σ) (hσt : σ ≤ t) :
    γ σ - γ τ = ∫ s in τ..σ, (f (γ s) + u s) := by
  have hg : IntegrableOn (fun s ↦ f (γ s) + u s) (Icc 0 t) :=
    (hf.comp_continuousOn hγ.continuousOn).integrableOn_Icc.add hu
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ0).mpr
    (hg.mono_set (Icc_subset_Icc_right (hτσ.trans hσt)))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hτσ).mpr
    (hg.mono_set (Icc_subset_Icc hτ0 hσt))
  rw [hγ.eq_add_intervalIntegral ⟨hτ0.trans hτσ, hσt⟩,
    hγ.eq_add_intervalIntegral ⟨hτ0, hτσ.trans hσt⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  ring

/-- **Left controlled barrier**: if `f c > r ≥ 0`, no controlled trajectory of $\dot{x} = f(x) + u$
with `u ∈ admissibleControls r t` crosses `c` from right to left. -/
theorem controlledTrajectory_ge_of_gt_control {f u γ : ℝ → ℝ} {r x₀ t c t₀ t₁ : ℝ}
    (hf : Continuous f) (hr : 0 ≤ r) (hfc : r < f c) (hu : u ∈ admissibleControls r t)
    (hγ : IsControlledTrajectoryOn f u x₀ t γ) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t)
    (hc₀ : c ≤ γ t₀) : c ≤ γ t₁ := by
  by_contra! hlt
  let S : Set ℝ := Icc t₀ t₁ ∩ γ ⁻¹' Ici c
  have hS_cl : IsClosed S :=
    (hγ.continuousOn.mono (Icc_subset_Icc ht₀ ht₁)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_bdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
  let τ : ℝ := sSup S
  have hτ_mem : τ ∈ S := hS_cl.csSup_mem ⟨t₀, ⟨le_rfl, ht₀₁⟩, hc₀⟩ hS_bdd
  have hγτ_ge : c ≤ γ τ := hτ_mem.2
  have hτ_lt : τ < t₁ := hτ_mem.1.2.lt_of_ne fun heq ↦ by rw [heq] at hγτ_ge; linarith
  have hlt_right : ∀ s ∈ Ioc τ t₁, γ s < c := fun s hs ↦ by
    by_contra! hge
    exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hτ_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
  have hγτ_eq : γ τ = c := by
    refine le_antisymm ?_ hγτ_ge
    by_contra! hgt
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc' hτ_lt.le
      (hγ.continuousOn.mono (Icc_subset_Icc (ht₀.trans hτ_mem.1.1) ht₁)) ⟨hlt.le, hgt.le⟩
    have hs_gt : τ < s := hs.1.lt_of_ne fun heq ↦ by rw [← heq] at hsc; linarith
    exact (hlt_right s ⟨hs_gt, hs.2⟩).ne hsc
  let ε : ℝ := (f c - r) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hfc)
  have hfg_c : ContinuousOn (fun s ↦ f (γ s)) (Icc 0 t) := hf.comp_continuousOn hγ.continuousOn
  obtain ⟨ρ, hρ_pos, hρ_cl⟩ := Metric.continuousWithinAt_iff.mp
    (hfg_c τ ⟨ht₀.trans hτ_mem.1.1, hτ_mem.1.2.trans ht₁⟩) ε hε_pos
  let σ : ℝ := min t₁ (τ + ρ / 2)
  have hσ_ioc : σ ∈ Ioc τ t₁ := ⟨lt_min hτ_lt (by linarith), min_le_left _ _⟩
  have hf_ge : ∀ s ∈ Icc τ σ, r + ε ≤ f (γ s) := fun s hs ↦ by
    have hdist : dist s τ < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_iff_le_add'.mpr (hs.2.trans (min_le_right _ _))).trans_lt (by linarith)
    have hcl := hρ_cl ⟨ht₀.trans (hτ_mem.1.1.trans hs.1), (hs.2.trans hσ_ioc.2).trans ht₁⟩ hdist
    rw [hγτ_eq, Real.dist_eq] at hcl; have := (abs_lt.mp hcl).1; dsimp [ε] at this ⊢; linarith
  have hu_int : IntegrableOn u (Icc 0 t) := integrableOn_of_mem_admissibleControls hu
  have hae_ge : ∀ᵐ s ∂volume.restrict (Ioc τ σ), ε ≤ f (γ s) + u s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_norm_le_of_mem_admissibleControls hr hu)] with s hus hs
    have hu_ge : -r ≤ u s := by
      have := hus ⟨ht₀.trans (hτ_mem.1.1.trans hs.1.le), (hs.2.trans hσ_ioc.2).trans ht₁⟩
      rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (u s)]
    linarith [hf_ge s (Ioc_subset_Icc_self hs)]
  have hi_rhs : IntervalIntegrable (fun s ↦ f (γ s) + u s) volume τ σ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ_ioc.1.le).mpr
      ((hfg_c.integrableOn_Icc.add hu_int).mono_set
        (Icc_subset_Icc (ht₀.trans hτ_mem.1.1) (hσ_ioc.2.trans ht₁)))
  have hint_ge : (σ - τ) * ε ≤ ∫ s in τ..σ, (f (γ s) + u s) := by
    calc (σ - τ) * ε
      _ = ∫ _ in τ..σ, ε := by simp [smul_eq_mul]
      _ ≤ ∫ s in τ..σ, (f (γ s) + u s) := by
          rw [intervalIntegral.integral_of_le hσ_ioc.1.le,
            intervalIntegral.integral_of_le hσ_ioc.1.le]
          exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hσ_ioc.1.le).mp hi_rhs) hae_ge
  have hsub := sub_eq_intervalIntegral_controlled hf hu_int hγ
    (ht₀.trans hτ_mem.1.1) hσ_ioc.1.le (hσ_ioc.2.trans ht₁)
  linarith [hγτ_eq, hlt_right σ hσ_ioc, mul_pos (sub_pos.mpr hσ_ioc.1) hε_pos]

/-- **Right controlled barrier**: if `r ≥ 0` and `f x ≤ -r` for all `x ≥ c`, no controlled
trajectory of $\dot{x} = f(x) + u$ with `u ∈ admissibleControls r t` crosses `c` from left to right.
-/
theorem controlledTrajectory_le_of_le_neg_control {f u γ : ℝ → ℝ} {r x₀ t c t₀ t₁ : ℝ}
    (hf : Continuous f) (hr : 0 ≤ r) (hfc : ∀ x ≥ c, f x ≤ -r) (hu : u ∈ admissibleControls r t)
    (hγ : IsControlledTrajectoryOn f u x₀ t γ) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t)
    (hc₀ : γ t₀ ≤ c) : γ t₁ ≤ c := by
  by_contra! hgt
  let S : Set ℝ := Icc t₀ t₁ ∩ γ ⁻¹' Iic c
  have hS_cl : IsClosed S :=
    (hγ.continuousOn.mono (Icc_subset_Icc ht₀ ht₁)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
  let τ : ℝ := sSup S
  have hτ_mem : τ ∈ S := hS_cl.csSup_mem ⟨t₀, ⟨le_rfl, ht₀₁⟩, hc₀⟩ hS_bdd
  have hγτ_le : γ τ ≤ c := hτ_mem.2
  have hτ_lt : τ < t₁ := hτ_mem.1.2.lt_of_ne fun heq ↦ by rw [heq] at hγτ_le; linarith
  have hgt_right : ∀ s ∈ Ioc τ t₁, c < γ s := fun s hs ↦ by
    by_contra! hle
    exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hτ_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
  have hu_int : IntegrableOn u (Icc 0 t) := integrableOn_of_mem_admissibleControls hu
  have hae_le : ∀ᵐ s ∂volume.restrict (Ioc τ t₁), f (γ s) + u s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_norm_le_of_mem_admissibleControls hr hu)] with s hus hs
    have hu_le : u s ≤ r := (le_abs_self (u s)).trans
      (Real.norm_eq_abs (u s) ▸ hus ⟨ht₀.trans (hτ_mem.1.1.trans hs.1.le), hs.2.trans ht₁⟩)
    linarith [hfc (γ s) (hgt_right s hs).le]
  have hint_le : ∫ s in τ..t₁, (f (γ s) + u s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hτ_lt.le]; exact integral_nonpos_of_ae hae_le
  have hsub := sub_eq_intervalIntegral_controlled hf hu_int hγ
    (ht₀.trans hτ_mem.1.1) hτ_lt.le ht₁
  linarith

/-- **Far-right unperturbed decay bound**: if `r ≥ 0` and `f x ≤ -r` for all `x ≥ c`, then
`forwardFlow f h x ≤ max (x - r * h) c` for all `h ≥ 0` and `x : ℝ`. -/
theorem forwardFlow_le_max_sub_mul {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {r c h : ℝ} (hr : 0 ≤ r) (hfc : ∀ x ≥ c, f x ≤ -r) (hh : 0 ≤ h)
    (x : ℝ) : forwardFlow f h x ≤ max (x - r * h) c := by
  have hγ_ctrl : IsControlledTrajectoryOn f 0 x h (fun s ↦ forwardFlow f s x) :=
    ⟨hh, (continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self, fun s hs ↦ by
      simpa using forwardFlow_eq_add_intervalIntegral hlip hf hs.1 x⟩
  by_cases hall : ∀ s ∈ Icc 0 h, c ≤ forwardFlow f s x
  · have hint : ∫ s in 0..h, f (forwardFlow f s x) ≤ -r * h := by
      calc ∫ s in 0..h, f (forwardFlow f s x)
        _ ≤ ∫ _ in 0..h, (-r) := intervalIntegral.integral_mono_on hh
            (((hlip.continuous.comp_continuousOn
              (continuousOn_forwardFlow_time hf x)).mono
                Icc_subset_Ici_self).intervalIntegrable_of_Icc hh)
            intervalIntegrable_const (fun s hs ↦ hfc _ (hall s hs))
        _ = -r * h := by simp [smul_eq_mul]; ring
    exact (by linarith [forwardFlow_eq_add_intervalIntegral hlip hf hh x] :
      forwardFlow f h x ≤ x - r * h).trans (le_max_left _ _)
  · push Not at hall
    obtain ⟨s₀, hs₀, hlt⟩ := hall
    exact (controlledTrajectory_le_of_le_neg_control hlip.continuous le_rfl
      (fun z hz ↦ by linarith [hfc z hz]) (zero_mem_admissibleControls le_rfl h) hγ_ctrl
      hs₀.1 hs₀.2 le_rfl hlt.le).trans (le_max_right _ _)

end ScalarBarriers

/-! ## 2. One-Sided Continuous and Sampled Intensity Formulas and Bounds -/

section OneSidedIntensity

/-- Under `b < a`, `f b = f a = 0`, and `f > 0` on `(b, a)`, any continuous `f` on `[b, a]` attains
a strictly positive maximum on `[b, a]` at an interior point `xStar ∈ (b, a)`. -/
theorem exists_mem_Ioo_eq_sSup_and_pos {f : ℝ → ℝ} {b a : ℝ} (hf : ContinuousOn f (Icc b a))
    (hba : b < a) (hfb : f b = 0) (hfa : f a = 0) (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) :
    IsGreatest (f '' Icc b a) (sSup (f '' Icc b a)) ∧ 0 < sSup (f '' Icc b a) ∧
      ∃ xStar ∈ Ioo b a, f xStar = sSup (f '' Icc b a) := by
  have hcomp : IsCompact (f '' Icc b a) := isCompact_Icc.image_of_continuousOn hf
  have hgreat : IsGreatest (f '' Icc b a) (sSup (f '' Icc b a)) :=
    ⟨hcomp.sSup_mem ((nonempty_Icc.mpr hba.le).image f), fun _ hy ↦ le_csSup hcomp.bddAbove hy⟩
  have hmid : (b + a) / 2 ∈ Ioo b a := ⟨by linarith, by linarith⟩
  have hpos : 0 < sSup (f '' Icc b a) :=
    (hf_pos _ hmid).trans_le (hgreat.2 ⟨(b + a) / 2, Ioo_subset_Icc_self hmid, rfl⟩)
  obtain ⟨xStar, hxStar, hfx⟩ := hgreat.1
  refine ⟨hgreat, hpos, xStar, ⟨hxStar.1.lt_of_ne fun hb ↦ by rw [← hb, hfb] at hfx; linarith,
    hxStar.2.lt_of_ne fun ha ↦ by rw [ha, hfa] at hfx; linarith⟩, hfx⟩

private lemma const_neg_mem_admissibleControls {r' r t : ℝ} (hr'0 : 0 ≤ r') (hr'r : r' < r) :
    (fun _ : ℝ ↦ -r') ∈ admissibleControls r t := by
  have hr : 0 < r := hr'0.trans_lt hr'r
  rw [mem_admissibleControls_of_pos hr]
  have hle : eLpNorm (fun _ : ℝ ↦ -r') ⊤ (volume.restrict (Icc 0 t)) ≤ ENNReal.ofReal r' := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := volume.restrict (Icc 0 t))
      aestronglyMeasurable_const (C := r')
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hr'0])
  exact ⟨aestronglyMeasurable_const, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'r)⟩

/-- Extended-real one-sided scalar continuous-intensity formula
`continuousIntensityENNReal f {a} = ENNReal.ofReal (sSup (f '' Icc b a))`. -/
theorem continuousIntensityENNReal_singleton_eq_ofReal_sSup {f : ℝ → ℝ}
    (hlip : LocallyLipschitz f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) :
    continuousIntensityENNReal f {a} = ENNReal.ofReal (sSup (f '' Icc b a)) := by
  set μ : ℝ := sSup (f '' Icc b a)
  obtain ⟨hgreat, hμ_pos, xStar, hxStar, hfxStar⟩ :=
    exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa hf_pos
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, K, hK, hsub⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hgt
    let r' : ℝ := (μ + r) / 2
    have hr'_μ : μ < r' := by dsimp [r']; linarith
    have hr'_r : r' < r := by dsimp [r']; linarith
    have hr'0 : 0 < r' := hμ_pos.trans hr'_μ
    let proj : ℝ → ℝ := fun x ↦ max b (min a x)
    have hproj_mem : ∀ x, proj x ∈ Icc b a := fun x ↦
      ⟨le_max_left _ _, max_le hba.le (min_le_left _ _)⟩
    have hproj_id : ∀ {x}, x ∈ Icc b a → proj x = x := fun hx ↦ by
      dsimp [proj]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, proj, max_def, min_def]
      split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    obtain ⟨L₀, hL₀⟩ := ((locallyLipschitzOn_univ.mpr hlip).mono (subset_univ (Icc b a)))
      |>.exists_lipschitzOnWith_of_compact isCompact_Icc
    let fc : ℝ → ℝ := fun x ↦ f (proj x)
    have hfc_lip : LipschitzWith L₀ fc := LipschitzWith.of_dist_le_mul fun x y ↦ by
      calc dist (f (proj x)) (f (proj y))
        _ ≤ L₀ * dist (proj x) (proj y) := hL₀.dist_le_mul _ (hproj_mem x) _ (hproj_mem y)
        _ ≤ L₀ * (1 * dist x y) :=
            mul_le_mul_of_nonneg_left (hproj_lip.dist_le_mul x y) L₀.coe_nonneg
        _ = L₀ * dist x y := by ring
    let T₁ : ℝ := (a - b) / (r' - μ) + 1
    have hT₁_pos : 0 < T₁ := add_pos_of_pos_of_nonneg
      (div_pos (sub_pos.mpr hba) (sub_pos.mpr hr'_μ)) zero_le_one
    let u : ℝ → ℝ := fun _ ↦ -r'
    have hu_int : IntegrableOn u (Icc 0 T₁) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    let γ : ℝ → ℝ := controlledTrajectory hfc_lip hT₁_pos.le hu_int a
    have hγ : IsControlledTrajectoryOn fc u a T₁ γ :=
      isControlledTrajectoryOn_controlledTrajectory hfc_lip hT₁_pos.le hu_int a
    have hγ_le_a : ∀ s ∈ Icc 0 T₁, γ s ≤ a := fun s hs ↦ by
      have hfc_le : ∀ x ≥ a, fc x - r' ≤ -(0 : ℝ) := fun x hx ↦ by
        have hpx : proj x = a := by dsimp [proj]; rw [min_eq_left hx, max_eq_right hba.le]
        have hf0 : fc x = 0 := by dsimp [fc]; rw [hpx, hfa]
        linarith
      have hγ_shift : IsControlledTrajectoryOn (fun x ↦ fc x - r') 0 a T₁ γ :=
        ⟨hT₁_pos.le, hγ.continuousOn, fun τ hτ ↦ by
          simpa [u, sub_eq_add_neg] using hγ.eq_add_intervalIntegral hτ⟩
      exact controlledTrajectory_le_of_le_neg_control (hfc_lip.continuous.sub continuous_const)
        le_rfl hfc_le (zero_mem_admissibleControls le_rfl T₁)
        hγ_shift le_rfl hs.1 hs.2 (by rw [hγ.apply_zero])
    have hγ_T₁_lt : γ T₁ < b := by
      have hbound : ∀ s ∈ Icc 0 T₁, fc (γ s) + u s ≤ μ - r' := fun s _ ↦ by
        have hle_μ : f (proj (γ s)) ≤ μ := hgreat.2 ⟨proj (γ s), hproj_mem (γ s), rfl⟩
        dsimp [fc, u]; linarith
      have hint : ∫ s in 0..T₁, (fc (γ s) + u s) ≤ T₁ * (μ - r') := by
        calc ∫ s in 0..T₁, (fc (γ s) + u s)
          _ ≤ ∫ _ in 0..T₁, (μ - r') := intervalIntegral.integral_mono_on hT₁_pos.le
              (((hfc_lip.continuous.comp_continuousOn hγ.continuousOn).add
                continuousOn_const).intervalIntegrable_of_Icc hT₁_pos.le)
              intervalIntegrable_const hbound
          _ = T₁ * (μ - r') := by simp [smul_eq_mul]; ring
      have heq := hγ.eq_add_intervalIntegral ⟨hT₁_pos.le, le_rfl⟩
      have hcalc : a + T₁ * (μ - r') = b - (r' - μ) := by
        dsimp [T₁]; field_simp [(sub_pos.mpr hr'_μ).ne']; ring
      linarith
    let Bset : Set ℝ := Icc 0 T₁ ∩ γ ⁻¹' Iic b
    have hB_cl : IsClosed Bset :=
      hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hB_bdd : BddBelow Bset := bddBelow_Icc.mono inter_subset_left
    let τ : ℝ := sInf Bset
    have hτ_mem : τ ∈ Bset := hB_cl.csInf_mem ⟨T₁, ⟨hT₁_pos.le, le_rfl⟩, hγ_T₁_lt.le⟩ hB_bdd
    have hγ_gt_b : ∀ s ∈ Ico 0 τ, b < γ s := fun s hs ↦ by
      by_contra! hle
      exact hs.2.not_ge (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hle⟩)
    have hγτ_eq : γ τ = b := by
      refine le_antisymm hτ_mem.2 ?_
      by_contra! hlt_b
      obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc' hτ_mem.1.1
        (hγ.continuousOn.mono (Icc_subset_Icc_right hτ_mem.1.2))
        ⟨hlt_b.le, by rw [hγ.apply_zero]; exact hba.le⟩
      have hs_lt : s < τ := hs.2.lt_of_ne fun heq ↦ by rw [heq] at hsb; linarith
      exact (hγ_gt_b s ⟨hs.1, hs_lt⟩).ne' hsb
    have hγ_in_Icc : ∀ s ∈ Icc 0 τ, γ s ∈ Icc b a := fun s hs ↦
      ⟨hs.2.eq_or_lt.elim (fun h ↦ h ▸ hγτ_eq.ge) (fun hlt_τ ↦ (hγ_gt_b s ⟨hs.1, hlt_τ⟩).le),
        hγ_le_a s ⟨hs.1, hs.2.trans hτ_mem.1.2⟩⟩
    have hγ_f : IsControlledTrajectoryOn f u a τ γ := by
      refine ⟨hτ_mem.1.1, hγ.continuousOn.mono (Icc_subset_Icc_right hτ_mem.1.2), fun s hs ↦ ?_⟩
      rw [hγ.eq_add_intervalIntegral ⟨hs.1, hs.2.trans hτ_mem.1.2⟩]
      congr 1; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hs.1] at hσ; dsimp [fc]; rw [hproj_id (hγ_in_Icc σ ⟨hσ.1, hσ.2.trans hs.2⟩)]
    have hb_mem : b ∈ reachableSet f r {a} := mem_reachableSet_iff.mpr
      ⟨τ, hτ_mem.1.1, a, rfl, u, const_neg_mem_admissibleControls hr'0.le hr'_r, γ, hγ_f, hγτ_eq⟩
    have hb_basin : b ∈ basin f {a} := hK.subset (hsub (subset_closure hb_mem))
    rw [hbasin, mem_Ioi] at hb_basin
    exact lt_irrefl b hb_basin
  · by_contra! hlt
    obtain ⟨z, hgt, hlt_μ⟩ := exists_between hlt
    have hz_ne_top : z ≠ ⊤ := (hlt_μ.trans ENNReal.ofReal_lt_top).ne
    let r : ℝ := z.toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hrz : ENNReal.ofReal r = z := ENNReal.ofReal_toReal hz_ne_top
    have hr_lt : r < μ := (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mp (hrz ▸ hlt_μ)
    obtain ⟨xPlus, hxPlus_gt, hxPlus⟩ := hdecay r hr0
    let K : Set ℝ := Icc xStar xPlus
    have hK_cc : CompactlyContained K (basin f {a}) := by
      rw [hbasin, compactlyContained_of_isOpen isOpen_Ioi]
      exact ⟨isCompact_Icc, fun y hy ↦ hxStar.1.trans_le hy.1⟩
    have hreach_sub : reachableSet f r {a} ⊆ K := fun y hy ↦ by
      obtain ⟨t, ht, x₀, hx₀, u, hu, γ, hγ, rfl⟩ := mem_reachableSet_iff.mp hy
      rw [mem_singleton_iff] at hx₀; subst hx₀
      exact ⟨controlledTrajectory_ge_of_gt_control hlip.continuous hr0 (hfxStar.symm ▸ hr_lt)
          hu hγ le_rfl ht le_rfl (by rw [hγ.apply_zero]; exact hxStar.2.le),
        controlledTrajectory_le_of_le_neg_control hlip.continuous hr0 hxPlus
          hu hγ le_rfl ht le_rfl (by rw [hγ.apply_zero]; exact hxPlus_gt.le)⟩
    have hle := ofReal_le_continuousIntensityENNReal hr0
      ⟨K, hK_cc, closure_minimal hreach_sub isClosed_Icc⟩
    rw [hrz] at hle; exact hgt.not_ge hle

/-- Real-valued one-sided scalar continuous-intensity formula
`continuousIntensity f {a} = sSup (f '' Icc b a)`. -/
theorem continuousIntensity_singleton_eq_sSup {f : ℝ → ℝ} (hlip : LocallyLipschitz f) {b a : ℝ}
    (hba : b < a) (hfb : f b = 0) (hfa : f a = 0) (hf_pos : ∀ x ∈ Ioo b a, 0 < f x)
    (hbasin : basin f {a} = Ioi b) (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) :
    continuousIntensity f {a} = sSup (f '' Icc b a) := by
  obtain ⟨_, hμ_pos, _⟩ :=
    exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa hf_pos
  rw [continuousIntensity_def,
    continuousIntensityENNReal_singleton_eq_ofReal_sSup hlip hba hfb hfa hf_pos hbasin hdecay,
    ENNReal.toReal_ofReal hμ_pos.le]

/-- `continuousIntensity f {a}` is the strictly positive maximum of `f` on `[b, a]`. -/
theorem isGreatest_continuousIntensity_singleton {f : ℝ → ℝ} (hlip : LocallyLipschitz f) {b a : ℝ}
    (hba : b < a) (hfb : f b = 0) (hfa : f a = 0) (hf_pos : ∀ x ∈ Ioo b a, 0 < f x)
    (hbasin : basin f {a} = Ioi b) (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) :
    IsGreatest (f '' Icc b a) (continuousIntensity f {a}) ∧ 0 < continuousIntensity f {a} := by
  rw [continuousIntensity_singleton_eq_sSup hlip hba hfb hfa hf_pos hbasin hdecay]
  obtain ⟨hg, hp, _⟩ := exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa
    hf_pos
  exact ⟨hg, hp⟩

/-- Under `h > 0` and the one-sided scalar drift hypotheses, `x ↦ forwardFlow f h x - x` attains a
strictly positive maximum on `[b, a]` at an interior point `x_h ∈ (b, a)`. -/
theorem isGreatest_forwardFlow_sub_Icc {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) {h : ℝ} (hh : 0 < h) :
    IsGreatest ((fun x ↦ forwardFlow f h x - x) '' Icc b a)
        (sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a)) ∧
      0 < sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) ∧
      ∃ xh ∈ Ioo b a, forwardFlow f h xh - xh =
        sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) :=
  exists_mem_Ioo_eq_sSup_and_pos
    (((continuous_forwardFlow_apply hlip hf hh.le).sub continuous_id).continuousOn) hba
    (by rw [forwardFlow_eq_self_of_apply_eq_zero hlip hfb h, sub_self])
    (by rw [forwardFlow_eq_self_of_apply_eq_zero hlip hfa h, sub_self])
    (fun x hx ↦ sub_pos.mpr (lt_forwardFlow_of_mem_Ioo hlip hf hfb hfa hf_pos hh hx))

/-- Extended-real one-sided scalar sampled-intensity formula for `h > 0`. -/
theorem sampledIntensityENNReal_singleton_eq_ofReal_sSup {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {h : ℝ} (hh : 0 < h) :
    sampledIntensityENNReal f h {a} =
      ENNReal.ofReal (sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a)) := by
  let F : ℝ → ℝ := forwardFlow f h
  let gh : ℝ → ℝ := fun x ↦ F x - x
  set εh : ℝ := sSup (gh '' Icc b a)
  obtain ⟨hgreat, hεh_pos, xh, hxh, hfxh⟩ :=
    isGreatest_forwardFlow_sub_Icc hlip hf hba hfb hfa hf_pos hh
  have hdbasin : discreteBasin F {a} = Ioi b :=
    (discreteBasin_forwardFlow_eq_basin hlip hf hA hh).trans hbasin
  have hF_mono : Monotone F := monotone_forwardFlow hlip hf hh.le
  rw [sampledIntensityENNReal_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨ε, _, rfl, K, hK, hsub⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hgt
    let ε' : ℝ := (εh + ε) / 2
    have hε'_gt : εh < ε' := by dsimp [ε']; linarith
    have hε'_lt : ε' < ε := by dsimp [ε']; linarith
    have hε'_pos : 0 < ε' := hεh_pos.trans hε'_gt
    let δ : ℝ := ε' - εh
    have hδ_pos : 0 < δ := sub_pos.mpr hε'_gt
    let x : ℕ → ℝ := Nat.rec a fun _ z ↦ F z - ε'
    have hx_gt_b : ∀ k : ℕ, b < x k := fun k ↦ by
      have horb : x k ∈ discreteExactReachable F ε {a} k := by
        rw [mem_discreteExactReachable_iff_orbit (hε'_pos.trans hε'_lt)]
        refine ⟨x, rfl, rfl, fun j _ ↦ ?_⟩
        change ‖(F (x j) - ε') - F (x j)‖ < ε
        simpa [Real.norm_eq_abs, abs_of_pos hε'_pos] using hε'_lt
      have hmem := hK.subset (hsub (subset_closure (mem_discreteReachableSet_iff.mpr ⟨k, horb⟩)))
      rwa [hdbasin, mem_Ioi] at hmem
    have hx_dec : ∀ k : ℕ, x k ≤ a - k * δ := by
      intro k
      induction k with
      | zero => dsimp [x]; simp
      | succ k ih =>
        change F (x k) - ε' ≤ a - ((k + 1 : ℕ) : ℝ) * δ
        push_cast
        rcases le_or_gt (x k) a with hle_a | hgt_a
        · have hgh_le : F (x k) - x k ≤ εh := hgreat.2 ⟨x k, ⟨(hx_gt_b k).le, hle_a⟩, rfl⟩
          dsimp [δ]; linarith
        · have hFle : F (x k) ≤ x k := forwardFlow_le_of_ge hlip hf hfa hf_nonpos hh.le hgt_a.le
          dsimp [δ]; linarith
    let N : ℕ := ⌊(a - b) / δ⌋₊ + 1
    have hN_gt : a - b < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((a - b) / δ))
      dsimp [N]; push_cast; linarith
    linarith [hx_dec N, hx_gt_b N]
  · let r : ℝ := εh / h
    have hr_pos : 0 < r := div_pos hεh_pos hh
    obtain ⟨xPlus, hxPlus_gt, hxPlus⟩ := hdecay r hr_pos.le
    let M : ℝ := xPlus + εh
    let K : Set ℝ := Icc xh M
    have hK_cc : CompactlyContained K (discreteBasin F {a}) := by
      rw [hdbasin, compactlyContained_of_isOpen isOpen_Ioi]
      exact ⟨isCompact_Icc, fun y hy ↦ hxh.1.trans_le hy.1⟩
    have hFM_le : F M ≤ M - εh := by
      have h1 := forwardFlow_le_max_sub_mul hlip hf hr_pos.le hxPlus hh.le M
      have hrh : r * h = εh := div_mul_cancel₀ εh hh.ne'
      exact h1.trans_eq (by rw [hrh]; dsimp [M]; simp)
    have hreach_sub : ∀ N : ℕ, discreteExactReachable F εh {a} N ⊆ K := by
      intro N
      induction N with
      | zero =>
        intro y hy; rw [discreteExactReachable_zero, mem_singleton_iff] at hy; subst hy
        exact ⟨hxh.2.le, by dsimp [M]; linarith⟩
      | succ N ih =>
        rw [discreteExactReachable_succ_of_pos F hεh_pos]
        intro y hy
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
        have hzK : z ∈ K := ih hz
        rw [mem_ball, Real.dist_eq] at hyz
        have hfxh' : F xh - xh = εh := hfxh
        have hF_lo : xh + εh ≤ F z := by linarith [hF_mono hzK.1]
        have hF_hi : F z ≤ M - εh := (hF_mono hzK.2).trans hFM_le
        exact ⟨by linarith [(abs_lt.mp hyz).1], by linarith [(abs_lt.mp hyz).2]⟩
    exact ofReal_le_discreteIntensityENNReal hεh_pos.le
      ⟨K, hK_cc, closure_minimal (iUnion_subset hreach_sub) isClosed_Icc⟩

/-- Real-valued one-sided scalar sampled-intensity formula
`sampledIntensity f h {a} = sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a)` for `h > 0`. -/
theorem sampledIntensity_singleton_eq_sSup {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {h : ℝ} (hh : 0 < h) :
    sampledIntensity f h {a} = sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) := by
  obtain ⟨_, hεh_pos, _⟩ := isGreatest_forwardFlow_sub_Icc hlip hf hba hfb hfa hf_pos hh
  rw [sampledIntensity_def, discreteIntensity_def, ← sampledIntensityENNReal_def,
    sampledIntensityENNReal_singleton_eq_ofReal_sSup hlip hf hba hfb hfa hf_pos hf_nonpos
      hA hbasin hdecay hh,
    ENNReal.toReal_ofReal hεh_pos.le]

/-- `sampledIntensity f h {a}` is the strictly positive maximum of `forwardFlow f h x - x` on
`[b, a]` for `h > 0`. -/
theorem isGreatest_sampledIntensity_singleton {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {h : ℝ} (hh : 0 < h) :
    IsGreatest ((fun x ↦ forwardFlow f h x - x) '' Icc b a) (sampledIntensity f h {a}) ∧
      0 < sampledIntensity f h {a} := by
  rw [sampledIntensity_singleton_eq_sSup hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hh]
  obtain ⟨hg, hp, _⟩ := isGreatest_forwardFlow_sub_Icc hlip hf hba hfb hfa hf_pos hh
  exact ⟨hg, hp⟩

/-- **Grönwall-free upper bound** for one-sided scalar sampling: for every `h > 0`,
`sampledIntensity f h {a} / h ≤ continuousIntensity f {a}`. -/
theorem sampledIntensity_div_le_continuousIntensity {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {h : ℝ} (hh : 0 < h) :
    sampledIntensity f h {a} / h ≤ continuousIntensity f {a} := by
  set μ : ℝ := sSup (f '' Icc b a)
  obtain ⟨hgreat_f, _, _⟩ :=
    exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa hf_pos
  rw [continuousIntensity_singleton_eq_sSup hlip hba hfb hfa hf_pos hbasin hdecay,
    sampledIntensity_singleton_eq_sSup hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hh,
    div_le_iff₀ hh]
  refine csSup_le ((nonempty_Icc.mpr hba.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hint : ∫ s in 0..h, f (forwardFlow f s x) ≤ μ * h := by
    calc ∫ s in 0..h, f (forwardFlow f s x)
      _ ≤ ∫ _ in 0..h, μ := intervalIntegral.integral_mono_on hh.le
          (((hlip.continuous.comp_continuousOn
            (continuousOn_forwardFlow_time hf x)).mono
              Icc_subset_Ici_self).intervalIntegrable_of_Icc hh.le)
          intervalIntegrable_const (fun s hs ↦
            hgreat_f.2 ⟨forwardFlow f s x,
              mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hs.1 hx, rfl⟩)
      _ = μ * h := by simp [smul_eq_mul]; ring
  linarith [forwardFlow_eq_add_intervalIntegral hlip hf hh.le x]

/-- **One-sided scalar lower bound**: if `LipschitzOnWith L f (Icc b a)`, then for every `h > 0`,
`sampledIntensity f h {a} / h` is bounded below by `continuousIntensity f {a}` times
`(1 - Real.exp (-L * h)) / (L * h)` (interpreted as `1` when `L = 0`). -/
theorem le_sampledIntensity_div_of_lipschitzOnWith {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc b a)) {h : ℝ} (hh : 0 < h) :
    (if (L : ℝ) = 0 then 1 else (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h)) *
        continuousIntensity f {a} ≤ sampledIntensity f h {a} / h := by
  set μ : ℝ := sSup (f '' Icc b a)
  obtain ⟨_, _, xStar, hxStar_oo, hfxStar⟩ :=
    exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa hf_pos
  have hxStar : xStar ∈ Icc b a := Ioo_subset_Icc_self hxStar_oo
  obtain ⟨hgreat_F, _, _⟩ := isGreatest_forwardFlow_sub_Icc hlip hf hba hfb hfa hf_pos hh
  rw [continuousIntensity_singleton_eq_sSup hlip hba hfb hfa hf_pos hbasin hdecay,
    sampledIntensity_singleton_eq_sSup hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hh]
  let G : ℝ → ℝ := fun s ↦ forwardFlow f s xStar - xStar
  have hGh_le : G h ≤ sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) :=
    hgreat_F.2 ⟨xStar, hxStar, rfl⟩
  have hfg_ge : ∀ s ≥ 0, μ - (L : ℝ) * G s ≤ f (forwardFlow f s xStar) := fun s hs ↦ by
    have hmem : forwardFlow f s xStar ∈ Icc b a :=
      mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hs hxStar
    have hnonneg : 0 ≤ G s :=
      sub_nonneg.mpr (le_forwardFlow_of_mem_Icc hlip hf hfb hfa hf_pos hs hxStar)
    have hdist := hL.dist_le_mul xStar hxStar (forwardFlow f s xStar) hmem
    rw [Real.dist_eq, Real.dist_eq, hfxStar, abs_sub_comm (xStar : ℝ), abs_of_nonneg hnonneg]
      at hdist
    linarith [le_abs_self (μ - f (forwardFlow f s xStar))]
  by_cases hL0 : (L : ℝ) = 0
  · simp only [hL0, ↓reduceIte, one_mul, le_div_iff₀ hh]
    have hint : μ * h ≤ ∫ s in 0..h, f (forwardFlow f s xStar) := by
      calc μ * h
        _ = ∫ _ in 0..h, μ := by simp [smul_eq_mul]; ring
        _ ≤ ∫ s in 0..h, f (forwardFlow f s xStar) := intervalIntegral.integral_mono_on hh.le
            intervalIntegrable_const
            (((hlip.continuous.comp_continuousOn
              (continuousOn_forwardFlow_time hf xStar)).mono
                Icc_subset_Ici_self).intervalIntegrable_of_Icc hh.le)
            (fun s hs ↦ by simpa [hL0] using hfg_ge s hs.1)
    have heq : G h = ∫ s in 0..h, f (forwardFlow f s xStar) := by
      dsimp [G]; linarith [forwardFlow_eq_add_intervalIntegral hlip hf hh.le xStar]
    linarith
  · simp only [hL0, ↓reduceIte]
    let H : ℝ → ℝ :=
      fun s ↦ Real.exp ((L : ℝ) * s) * G s - μ * (Real.exp ((L : ℝ) * s) - 1) / (L : ℝ)
    have hH_cont : ContinuousOn H (Icc 0 h) := by
      have hG_c : ContinuousOn G (Icc 0 h) :=
        ((continuousOn_forwardFlow_time hf xStar).mono Icc_subset_Ici_self).sub continuousOn_const
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hG_c).sub ?_
      exact (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).sub continuous_const)).div_const _ |>.continuousOn
    have hH_deriv : ∀ s ∈ Ioo 0 h,
        HasDerivAt H (Real.exp ((L : ℝ) * s) * (f (forwardFlow f s xStar) + (L : ℝ) * G s - μ))
          s := fun s hs ↦ by
      have hd_exp : HasDerivAt (fun τ ↦ Real.exp ((L : ℝ) * τ))
          ((L : ℝ) * Real.exp ((L : ℝ) * s)) s :=
        (((hasDerivAt_id' s).const_mul (L : ℝ)).exp).congr_deriv (by ring)
      have hd_G : HasDerivAt G (f (forwardFlow f s xStar)) s :=
        (hasDerivAt_forwardFlow hf xStar hs.1).sub_const xStar
      have hd_rhs : HasDerivAt (fun τ ↦ μ * (Real.exp ((L : ℝ) * τ) - 1) / (L : ℝ))
          (μ * ((L : ℝ) * Real.exp ((L : ℝ) * s)) / (L : ℝ)) s :=
        ((hd_exp.sub_const 1).const_mul μ).div_const (L : ℝ)
      refine ((hd_exp.mul hd_G).sub hd_rhs).congr_deriv ?_
      field_simp [hL0]; ring
    have hH_mono : MonotoneOn H (Icc 0 h) := monotoneOn_of_deriv_nonneg (convex_Icc 0 h) hH_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs; exact (hH_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hH_deriv s hs).deriv]
        exact mul_nonneg (Real.exp_nonneg _) (by linarith [hfg_ge s hs.1.le]))
    have hHh_nn : 0 ≤ H h := (show H 0 = 0 by simp [H, G]) ▸
      hH_mono ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩ hh.le
    have hGh_ge : μ * (1 - Real.exp (-(L : ℝ) * h)) / (L : ℝ) ≤ G h := by
      have hmul := mul_le_mul_of_nonneg_left
        (sub_nonneg.mp hHh_nn) (Real.exp_nonneg (-(L : ℝ) * h))
      have hprod : Real.exp (-(L : ℝ) * h) * Real.exp ((L : ℝ) * h) = 1 := by
        rw [← Real.exp_add, show -(L : ℝ) * h + (L : ℝ) * h = 0 by ring, Real.exp_zero]
      have hexp1 : Real.exp (-(L : ℝ) * h) * (Real.exp ((L : ℝ) * h) * G h) = G h := by
        rw [← mul_assoc, hprod, one_mul]
      have hexp2 : Real.exp (-(L : ℝ) * h) * (μ * (Real.exp ((L : ℝ) * h) - 1) / (L : ℝ)) =
          μ * (1 - Real.exp (-(L : ℝ) * h)) / (L : ℝ) := by
        calc Real.exp (-(L : ℝ) * h) * (μ * (Real.exp ((L : ℝ) * h) - 1) / (L : ℝ))
          _ = μ * (Real.exp (-(L : ℝ) * h) * Real.exp ((L : ℝ) * h) -
                Real.exp (-(L : ℝ) * h)) / (L : ℝ) := by ring
          _ = μ * (1 - Real.exp (-(L : ℝ) * h)) / (L : ℝ) := by rw [hprod]
      rwa [hexp1, hexp2] at hmul
    rw [le_div_iff₀ hh]
    calc (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h) * μ * h
      _ = μ * (1 - Real.exp (-(L : ℝ) * h)) / (L : ℝ) := by field_simp [hL0, hh.ne']
      _ ≤ G h := hGh_ge
      _ ≤ sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) := hGh_le

/-- Combined two-sided one-sided scalar sampling bounds for `h > 0`. -/
theorem sampledIntensity_div_bounds {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc b a)) {h : ℝ} (hh : 0 < h) :
    (if (L : ℝ) = 0 then 1 else (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h)) *
        continuousIntensity f {a} ≤ sampledIntensity f h {a} / h ∧
      sampledIntensity f h {a} / h ≤ continuousIntensity f {a} :=
  ⟨le_sampledIntensity_div_of_lipschitzOnWith hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin
      hdecay hL hh,
    sampledIntensity_div_le_continuousIntensity hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin
      hdecay hh⟩

/-- **One-sided sampling theorem for scalar systems**: continuous intensity formula, sampled
intensity formula, and two-sided sampling bounds depending only on `f` restricted to `[b, a]`. -/
theorem scalar_one_sided_sampling {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) {L : ℝ≥0}
    (hL : LipschitzOnWith L f (Icc b a)) {h : ℝ} (hh : 0 < h) :
    continuousIntensity f {a} = sSup (f '' Icc b a) ∧
      sampledIntensity f h {a} = sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) ∧
      (if (L : ℝ) = 0 then 1 else (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h)) *
          continuousIntensity f {a} ≤ sampledIntensity f h {a} / h ∧
      sampledIntensity f h {a} / h ≤ continuousIntensity f {a} :=
  ⟨continuousIntensity_singleton_eq_sSup hlip hba hfb hfa hf_pos hbasin hdecay,
    sampledIntensity_singleton_eq_sSup hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hh,
    sampledIntensity_div_bounds hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hL hh⟩

/-- As `h → 0⁺`, `sampledIntensity f h {a} / h` converges to `continuousIntensity f {a}` from
below. -/
theorem tendsto_sampledIntensity_div_nhdsLE {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) :
    Tendsto (fun h ↦ sampledIntensity f h {a} / h) (𝓝[>] 0)
      (𝓝[≤] (continuousIntensity f {a})) := by
  obtain ⟨L, hL⟩ := ((locallyLipschitzOn_univ.mpr hlip).mono (subset_univ (Icc b a)))
    |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hprefac : Tendsto
      (fun h : ℝ ↦ if (L : ℝ) = 0 then (1 : ℝ) else (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h))
      (𝓝[>] 0) (𝓝 1) := by
    by_cases hL0 : (L : ℝ) = 0
    · simp [hL0]
    · simp only [hL0, ↓reduceIte]
      have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (-(L : ℝ) * h)) (-(L : ℝ)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-(L : ℝ))).exp
      have hslope0 : Tendsto (fun h : ℝ ↦ (Real.exp (-(L : ℝ) * h) - 1) / h) (𝓝[≠] 0)
          (𝓝 (-(L : ℝ))) := by
        simpa [slope_def_field, div_eq_inv_mul, neg_mul] using
          hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hslope : Tendsto (fun h : ℝ ↦ (Real.exp (-(L : ℝ) * h) - 1) / h) (𝓝[>] 0)
          (𝓝 (-(L : ℝ))) :=
        hslope0.mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ mem_compl_singleton_iff.mpr hx.out.ne')
      have hdiv : Tendsto (fun h : ℝ ↦ -((Real.exp (-(L : ℝ) * h) - 1) / h) / (L : ℝ))
          (𝓝[>] 0) (𝓝 (-(-(L : ℝ)) / (L : ℝ))) := hslope.neg.div_const (L : ℝ)
      rw [neg_neg, div_self hL0] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      field_simp [hL0, hh.ne']; ring
  have hlo_lim : Tendsto
      (fun h : ℝ ↦
        (if (L : ℝ) = 0 then (1 : ℝ) else (1 - Real.exp (-(L : ℝ) * h)) / ((L : ℝ) * h)) *
          continuousIntensity f {a})
      (𝓝[>] 0) (𝓝 (continuousIntensity f {a})) := by
    simpa only [one_mul] using hprefac.mul_const (continuousIntensity f {a})
  have hlim : Tendsto (fun h ↦ sampledIntensity f h {a} / h) (𝓝[>] 0)
      (𝓝 (continuousIntensity f {a})) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact le_sampledIntensity_div_of_lipschitzOnWith hlip hf hba hfb hfa hf_pos hf_nonpos
        hA hbasin hdecay hL hh
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact sampledIntensity_div_le_continuousIntensity hlip hf hba hfb hfa hf_pos hf_nonpos
        hA hbasin hdecay hh
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact sampledIntensity_div_le_continuousIntensity hlip hf hba hfb hfa hf_pos hf_nonpos
    hA hbasin hdecay hh

/-- Convergence `sampledIntensity f h {a} / h → continuousIntensity f {a}` as `h → 0⁺` for
one-sided scalar systems. -/
theorem tendsto_sampledIntensity_div_nhdsGT_zero {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r) :
    Tendsto (fun h ↦ sampledIntensity f h {a} / h) (𝓝[>] 0) (𝓝 (continuousIntensity f {a})) :=
  tendsto_nhds_of_tendsto_nhdsWithin
    (tendsto_sampledIntensity_div_nhdsLE hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay)

end OneSidedIntensity

/-! ## 3. Second-Order Convergence for Smooth Scalar Folds -/

section SmoothSecondOrder

private lemma quadratic_lower_bound_of_contDiffOn_two {f : ℝ → ℝ} {b a xStar : ℝ} (hba : b < a)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc b a)) (hxStar : xStar ∈ Ioo b a)
    (hmax : ∀ z ∈ Icc b a, f z ≤ f xStar) {y : ℝ} (hy : y ∈ Icc b a) :
    f xStar - sSup ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a) / 2 *
        (y - xStar) ^ 2 ≤ f y := by
  let L₂ : ℝ := sSup ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a)
  rcases eq_or_ne xStar y with rfl | hne
  · simp
  · have hu_ba : UniqueDiffOn ℝ (Icc b a) := uniqueDiffOn_Icc hba
    have hf''_cont : ContinuousOn (fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) (Icc b a) :=
      (hf_c2.continuousOn_iteratedDerivWithin (by norm_num) hu_ba).norm
    have hcomp : IsCompact ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a) :=
      isCompact_Icc.image_of_continuousOn hf''_cont
    have hf_J : ContDiffOn ℝ ((1 + 1 : ℕ)) f (uIcc xStar y) :=
      hf_c2.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hxStar) hy)
    obtain ⟨x', hx'_oo, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf_J
    have hloc_max : IsLocalMax f xStar :=
      Filter.eventually_of_mem (Icc_mem_nhds hxStar.1 hxStar.2) hmax
    have hderiv0 : deriv f xStar = 0 := IsLocalMax.deriv_eq_zero hloc_max
    have hdiff_xStar : DifferentiableAt ℝ f xStar :=
      (hf_c2.contDiffAt (Icc_mem_nhds hxStar.1 hxStar.2)).differentiableAt (by norm_num)
    have hd_within : derivWithin f (uIcc xStar y) xStar = 0 := by
      rw [hdiff_xStar.derivWithin (uniqueDiffOn_uIcc hne xStar left_mem_uIcc), hderiv0]
    have htaylor1 : taylorWithinEval f 1 (uIcc xStar y) xStar y = f xStar := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd_within]; simp
    have hx'_ba_oo : x' ∈ Ioo b a :=
      ⟨(le_min hxStar.1.le hy.1).trans_lt hx'_oo.1, hx'_oo.2.trans_le (max_le hxStar.2.le hy.2)⟩
    have hit_eq : iteratedDeriv 2 f x' = iteratedDerivWithin 2 f (Icc b a) x' :=
      (iteratedDerivWithin_eq_iteratedDeriv hu_ba
        (hf_c2.contDiffAt (Icc_mem_nhds hx'_ba_oo.1 hx'_ba_oo.2))
        (Ioo_subset_Icc_self hx'_ba_oo)).symm
    have hneg_le : -L₂ ≤ iteratedDerivWithin 2 f (Icc b a) x' :=
      (abs_le.mp (le_csSup hcomp.bddAbove ⟨x', Ioo_subset_Icc_self hx'_ba_oo, rfl⟩)).1
    rw [htaylor1, show (1 + 1 : ℕ) = 2 from rfl, hit_eq,
      show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at htaylor
    linarith [mul_le_mul_of_nonneg_right hneg_le (sq_nonneg (y - xStar))]

/-- **Second-order convergence for smooth scalar folds**: if in addition `f` is `C^2` on `[b, a]`
with $L_2 = \sup_{[b, a]} |f''|$, then
`0 ≤ continuousIntensity f {a} - sampledIntensity f h {a} / h` and the gap is at most
$L_2 \mu(\{a\})^2 h^2 / 6$ for every `h > 0`. -/
theorem scalar_second_order_convergence {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc b a)) {h : ℝ} (hh : 0 < h) :
    0 ≤ continuousIntensity f {a} - sampledIntensity f h {a} / h ∧
      continuousIntensity f {a} - sampledIntensity f h {a} / h ≤
        sSup ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a) *
          (continuousIntensity f {a}) ^ 2 / 6 * h ^ 2 := by
  refine ⟨sub_nonneg.mpr (sampledIntensity_div_le_continuousIntensity hlip hf hba hfb hfa hf_pos
    hf_nonpos hA hbasin hdecay hh), ?_⟩
  set μ : ℝ := sSup (f '' Icc b a)
  set L₂ : ℝ := sSup ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a)
  obtain ⟨hgreat_f, _, xStar, hxStar, hfxStar⟩ :=
    exists_mem_Ioo_eq_sSup_and_pos hlip.continuous.continuousOn hba hfb hfa hf_pos
  obtain ⟨hgreat_F, _, _⟩ := isGreatest_forwardFlow_sub_Icc hlip hf hba hfb hfa hf_pos hh
  have hf''_cont : ContinuousOn (fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) (Icc b a) :=
    (hf_c2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hba)).norm
  have hL₂_nn : 0 ≤ L₂ := (abs_nonneg _).trans <|
    le_csSup (isCompact_Icc.image_of_continuousOn hf''_cont).bddAbove
      ⟨b, left_mem_Icc.mpr hba.le, rfl⟩
  rw [continuousIntensity_singleton_eq_sSup hlip hba hfb hfa hf_pos hbasin hdecay,
    sampledIntensity_singleton_eq_sSup hlip hf hba hfb hfa hf_pos hf_nonpos hA hbasin hdecay hh]
  have hxStar_Icc : xStar ∈ Icc b a := Ioo_subset_Icc_self hxStar
  have hdisp : ∀ s ≥ 0, forwardFlow f s xStar - xStar ≤ s * μ := fun s hs ↦ by
    have hint : ∫ σ in 0..s, f (forwardFlow f σ xStar) ≤ s * μ := by
      calc ∫ σ in 0..s, f (forwardFlow f σ xStar)
        _ ≤ ∫ _ in 0..s, μ := intervalIntegral.integral_mono_on hs
            (((hlip.continuous.comp_continuousOn
              (continuousOn_forwardFlow_time hf xStar)).mono
                Icc_subset_Ici_self).intervalIntegrable_of_Icc hs)
            intervalIntegrable_const (fun σ hσ ↦
              hgreat_f.2 ⟨forwardFlow f σ xStar,
                mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hσ.1 hxStar_Icc, rfl⟩)
        _ = s * μ := by simp [smul_eq_mul]
    linarith [forwardFlow_eq_add_intervalIntegral hlip hf hs xStar]
  have hpt : ∀ s ∈ Icc 0 h,
      μ - L₂ / 2 * μ ^ 2 * s ^ 2 ≤ f (forwardFlow f s xStar) := fun s hs ↦ by
    have hmem : forwardFlow f s xStar ∈ Icc b a :=
      mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hs.1 hxStar_Icc
    have hquad := quadratic_lower_bound_of_contDiffOn_two hba hf_c2 hxStar
      (fun z hz ↦ hfxStar ▸ hgreat_f.2 ⟨z, hz, rfl⟩) hmem
    rw [hfxStar] at hquad
    have hnn : 0 ≤ forwardFlow f s xStar - xStar :=
      sub_nonneg.mpr (le_forwardFlow_of_mem_Icc hlip hf hfb hfa hf_pos hs.1 hxStar_Icc)
    have hsq_le : (forwardFlow f s xStar - xStar) ^ 2 ≤ μ ^ 2 * s ^ 2 :=
      (pow_le_pow_left₀ hnn (hdisp s hs.1) 2).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ L₂ / 2)]
  have hint_poly : ∫ s in 0..h, (μ - L₂ / 2 * μ ^ 2 * s ^ 2) = h * μ - L₂ * μ ^ 2 / 6 * h ^ 3 := by
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ L₂ / 2 * μ ^ 2 * s ^ 2) volume 0 h :=
      ((continuous_const.mul (continuous_pow 2)).continuousOn).intervalIntegrable_of_Icc hh.le
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 + 1 ≠ 0)]; ring
  have hGh_ge : h * μ - L₂ * μ ^ 2 / 6 * h ^ 3 ≤ forwardFlow f h xStar - xStar := by
    rw [← hint_poly, forwardFlow_eq_add_intervalIntegral hlip hf hh.le xStar, add_sub_cancel_left]
    exact intervalIntegral.integral_mono_on hh.le
      (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn)
        |>.intervalIntegrable_of_Icc hh.le)
      (((hlip.continuous.comp_continuousOn
        (continuousOn_forwardFlow_time hf xStar)).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc hh.le)
      hpt
  have hsub_le : μ * h - sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) ≤
      L₂ * μ ^ 2 / 6 * h ^ 3 := by linarith [hgreat_F.2 ⟨xStar, hxStar_Icc, rfl⟩]
  have hdiv := div_le_div_of_nonneg_right hsub_le hh.le
  have hlhs : (μ * h - sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a)) / h =
      μ - sSup ((fun x ↦ forwardFlow f h x - x) '' Icc b a) / h := by field_simp [hh.ne']
  have hrhs : L₂ * μ ^ 2 / 6 * h ^ 3 / h = L₂ * μ ^ 2 / 6 * h ^ 2 := by field_simp [hh.ne']
  rwa [hlhs, hrhs] at hdiv

/-- Asymptotic $O(h^2)$ superconvergence rate for smooth one-sided scalar folds as `h → 0⁺`. -/
theorem isBigO_scalar_second_order_convergence {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_nonpos : ∀ x ≥ a, f x ≤ 0)
    (hA : IsAttractor f {a}) (hbasin : basin f {a} = Ioi b)
    (hdecay : ∀ r ≥ 0, ∃ xPlus > a, ∀ x ≥ xPlus, f x ≤ -r)
    (hf_c2 : ContDiffOn ℝ 2 f (Icc b a)) :
    (fun h ↦ continuousIntensity f {a} - sampledIntensity f h {a} / h) =O[𝓝[>] 0]
      (fun h ↦ h ^ 2) := by
  refine IsBigO.of_bound
    (sSup ((fun x ↦ |iteratedDerivWithin 2 f (Icc b a) x|) '' Icc b a) *
      (continuousIntensity f {a}) ^ 2 / 6) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  obtain ⟨h0, hle⟩ := scalar_second_order_convergence hlip hf hba hfb hfa hf_pos hf_nonpos
    hA hbasin hdecay hf_c2 hh
  rwa [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]

end SmoothSecondOrder

/-! ## 4. Sharp First-Order Piecewise-Linear Kink Benchmark -/

section SharpScalarBenchmark

/-- The piecewise-linear scalar vector field `f(x) = x` for `x ≤ 1 / 2` and `1 - x` for
`x > 1 / 2`, exhibiting an interior kink at `x = 1 / 2` and sharp `O(h)` sampling rate. -/
def sharpScalarField (x : ℝ) : ℝ := if x ≤ 1 / 2 then x else 1 - x

/-- Defining equality for `sharpScalarField`. -/
theorem sharpScalarField_def (x : ℝ) :
    sharpScalarField x = if x ≤ 1 / 2 then x else 1 - x := rfl

/-- Value of `sharpScalarField` on `(-∞, 1 / 2]`. -/
@[grind =]
theorem sharpScalarField_of_le {x : ℝ} (hx : x ≤ 1 / 2) : sharpScalarField x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Value of `sharpScalarField` on `[1 / 2, ∞)`. -/
theorem sharpScalarField_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : sharpScalarField x = 1 - x := by
  dsimp only [sharpScalarField]; split_ifs <;> linarith

/-- Value of `sharpScalarField` on `(1 / 2, ∞)`. -/
@[grind =]
theorem sharpScalarField_of_gt {x : ℝ} (hx : 1 / 2 < x) : sharpScalarField x = 1 - x :=
  sharpScalarField_of_ge hx.le

/-- Representation of `sharpScalarField` as `min x (1 - x)`. -/
theorem sharpScalarField_eq_min (x : ℝ) : sharpScalarField x = min x (1 - x) := by
  dsimp only [sharpScalarField]; split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

/-- `sharpScalarField` vanishes at the unstable equilibrium `0`. -/
@[simp, grind =] theorem sharpScalarField_zero : sharpScalarField 0 = 0 := by
  norm_num [sharpScalarField]

/-- `sharpScalarField` vanishes at the attracting equilibrium `1`. -/
@[simp, grind =] theorem sharpScalarField_one : sharpScalarField 1 = 0 := by
  norm_num [sharpScalarField]

/-- `sharpScalarField` attains value `2⁻¹` at the interior kink `2⁻¹`. -/
@[simp, grind =] theorem sharpScalarField_inv_two : sharpScalarField 2⁻¹ = 2⁻¹ := by
  norm_num [sharpScalarField]

/-- `sharpScalarField` attains value `1 / 2` at the interior kink `1 / 2`. -/
theorem sharpScalarField_one_half : sharpScalarField (1 / 2) = 1 / 2 := by
  norm_num [sharpScalarField]

/-- `sharpScalarField` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sharpScalarField : LipschitzWith 1 sharpScalarField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, sharpScalarField_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- `sharpScalarField` is forward complete on `ℝ`. -/
theorem isForwardComplete_sharpScalarField : IsForwardComplete sharpScalarField :=
  isForwardComplete_of_lipschitzWith lipschitzWith_sharpScalarField

/-- Strict positivity of `sharpScalarField` on `(0, 1)`. -/
theorem sharpScalarField_pos_on_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < sharpScalarField x := fun x hx ↦ by
  rw [sharpScalarField_eq_min]; exact lt_min hx.1 (sub_pos.mpr hx.2)

/-- Nonpositivity of `sharpScalarField` on `[1, ∞)`. -/
theorem sharpScalarField_nonpos_of_ge_one : ∀ x ≥ (1 : ℝ), sharpScalarField x ≤ 0 := fun x hx ↦ by
  rw [sharpScalarField_of_ge (by linarith)]; linarith

/-- Coercive linear decay of `sharpScalarField` on `[1, ∞)`. -/
theorem exists_gt_one_sharpScalarField_le_neg :
    ∀ r ≥ (0 : ℝ), ∃ xPlus > (1 : ℝ), ∀ x ≥ xPlus, sharpScalarField x ≤ -r := fun r hr ↦
  ⟨r + 2, by linarith, fun x hx ↦ by rw [sharpScalarField_of_ge (by linarith)]; linarith⟩

/-- Explicit forward flow formula for `sharpScalarField` at `t ≥ 0`. -/
def sharpScalarFlow (t x : ℝ) : ℝ :=
  if x ≤ (1 / 2) * Real.exp (-t) then x * Real.exp t
  else if x < 1 / 2 then 1 - Real.exp (-t) / (4 * x)
  else 1 + (x - 1) * Real.exp (-t)

/-- Defining equality for `sharpScalarFlow`. -/
theorem sharpScalarFlow_def (t x : ℝ) :
    sharpScalarFlow t x =
      if x ≤ (1 / 2) * Real.exp (-t) then x * Real.exp t
      else if x < 1 / 2 then 1 - Real.exp (-t) / (4 * x)
      else 1 + (x - 1) * Real.exp (-t) := rfl

/-- Pre-kink branch of `sharpScalarFlow` when `x ≤ (1 / 2) * Real.exp (-t)`. -/
@[grind =]
theorem sharpScalarFlow_of_le {t x : ℝ} (hx : x ≤ (1 / 2) * Real.exp (-t)) :
    sharpScalarFlow t x = x * Real.exp t :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Kink-crossing branch of `sharpScalarFlow` when `(1 / 2) * Real.exp (-t) < x < 1 / 2`. -/
theorem sharpScalarFlow_of_gt_of_lt {t x : ℝ} (hlo : (1 / 2) * Real.exp (-t) < x)
    (hhi : x < 1 / 2) : sharpScalarFlow t x = 1 - Real.exp (-t) / (4 * x) := by
  dsimp only [sharpScalarFlow]; split_ifs <;> linarith

/-- Post-kink branch of `sharpScalarFlow` when `t ≥ 0` and `1 / 2 ≤ x`. -/
theorem sharpScalarFlow_of_ge_half {t x : ℝ} (ht : 0 ≤ t) (hx : 1 / 2 ≤ x) :
    sharpScalarFlow t x = 1 + (x - 1) * Real.exp (-t) := by
  dsimp only [sharpScalarFlow]
  split_ifs with h1 h2
  · rcases ht.eq_or_lt with rfl | ht_pos
    · have hx_eq : x = 1 / 2 := le_antisymm (by simpa using h1) hx
      subst hx_eq; norm_num
    · have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  · linarith
  · rfl

/-- Exact agreement between `forwardFlow sharpScalarField t x` and `sharpScalarFlow t x` for all
`t ≥ 0` and `x : ℝ`. -/
theorem forwardFlow_sharpScalarField_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    forwardFlow sharpScalarField t x = sharpScalarFlow t x := by
  have hlip := lipschitzWith_sharpScalarField.locallyLipschitz
  have hf := isForwardComplete_sharpScalarField
  have hcase_ge : ∀ {s y : ℝ}, 0 ≤ s → 1 / 2 ≤ y →
      forwardFlow sharpScalarField s y = 1 + (y - 1) * Real.exp (-s) := fun {s y} hs hy ↦ by
    refine (eq_forwardFlow_of_isGlobalForwardODESol (γ := fun τ ↦ 1 + (y - 1) * Real.exp (-τ))
      hlip ⟨by simp, fun _ _ ↦ trivial, fun τ (hτ : 0 ≤ τ) ↦ ?_⟩ hs).symm
    have hge_half : 1 / 2 ≤ 1 + (y - 1) * Real.exp (-τ) := by
      have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_nonneg (-τ)]
    rw [sharpScalarField_of_ge hge_half]
    exact ((((hasDerivAt_neg τ).exp.const_mul (y - 1)).const_add 1).congr_deriv
      (by ring)).hasDerivWithinAt
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [sharpScalarFlow_of_le (hx0.trans (by positivity))]
    refine (eq_forwardFlow_of_isGlobalForwardODESol (γ := fun τ ↦ x * Real.exp τ) hlip
      ⟨by simp, fun _ _ ↦ trivial, fun τ _ ↦ ?_⟩ ht).symm
    rw [sharpScalarField_of_le
      ((mul_nonpos_of_nonpos_of_nonneg hx0 (Real.exp_nonneg _)).trans (by norm_num))]
    exact ((Real.hasDerivAt_exp τ).const_mul x).hasDerivWithinAt
  · rcases le_or_gt (1 / 2) x with hx_ge | hx_lt
    · rw [sharpScalarFlow_of_ge_half ht hx_ge]; exact hcase_ge ht hx_ge
    · by_cases hx_exp : x ≤ (1 / 2) * Real.exp (-t)
      · rw [sharpScalarFlow_of_le hx_exp]
        refine (eq_forwardFlow_of_isLocalForwardODESol (γ := fun τ ↦ x * Real.exp τ) hlip hf
          ⟨ht, by simp, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩ ⟨ht, le_rfl⟩).symm
        have hle_half : x * Real.exp τ ≤ 1 / 2 := by
          calc x * Real.exp τ
            _ ≤ ((1 / 2) * Real.exp (-t)) * Real.exp t :=
                mul_le_mul hx_exp (Real.exp_le_exp.mpr hτ.2) (Real.exp_nonneg _) (by positivity)
            _ = 1 / 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [sharpScalarField_of_le hle_half]
        exact ((Real.hasDerivAt_exp τ).const_mul x).hasDerivWithinAt
      · have hx_gt : (1 / 2) * Real.exp (-t) < x := not_le.mp hx_exp
        rw [sharpScalarFlow_of_gt_of_lt hx_gt hx_lt]
        let tStar : ℝ := -Real.log (2 * x)
        have h2x_pos : 0 < 2 * x := by linarith
        have htStar_pos : 0 < tStar := neg_pos.mpr (Real.log_neg h2x_pos (by linarith))
        have hexp_neg_tStar : Real.exp (-tStar) = 2 * x := by
          dsimp [tStar]; rw [neg_neg, Real.exp_log h2x_pos]
        have hexp_tStar : Real.exp tStar = (2 * x)⁻¹ := by
          dsimp [tStar]; rw [Real.exp_neg, Real.exp_log h2x_pos]
        have htStar_lt : tStar < t := by
          linarith [Real.exp_lt_exp.mp (show Real.exp (-t) < Real.exp (-tStar) by linarith)]
        have hit_half : forwardFlow sharpScalarField tStar x = 1 / 2 := by
          have hsol : ODE.IsLocalForwardODESol sharpScalarField univ x tStar
              (fun s ↦ x * Real.exp s) := by
            refine ⟨htStar_pos.le, by simp, fun _ _ ↦ trivial, fun τ hτ ↦ ?_⟩
            have hle_half : x * Real.exp τ ≤ 1 / 2 := by
              calc x * Real.exp τ
                _ ≤ x * Real.exp tStar :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hτ.2) hx_pos.le
                _ = 1 / 2 := by rw [hexp_tStar]; field_simp [hx_pos.ne']
            rw [sharpScalarField_of_le hle_half]
            exact ((Real.hasDerivAt_exp τ).const_mul x).hasDerivWithinAt
          rw [← eq_forwardFlow_of_isLocalForwardODESol hlip hf hsol ⟨htStar_pos.le, le_rfl⟩,
            hexp_tStar]
          field_simp [hx_pos.ne']
        calc forwardFlow sharpScalarField t x
          _ = forwardFlow sharpScalarField ((t - tStar) + tStar) x := by rw [sub_add_cancel]
          _ = forwardFlow sharpScalarField (t - tStar) (1 / 2) := by
              rw [forwardFlow_add hlip hf (sub_nonneg.mpr htStar_lt.le) htStar_pos.le x, hit_half]
          _ = 1 + (1 / 2 - 1) * Real.exp (-(t - tStar)) :=
              hcase_ge (sub_nonneg.mpr htStar_lt.le) le_rfl
          _ = 1 - Real.exp (-t) / (4 * x) := by
              rw [show -(t - tStar) = -t + tStar by ring, Real.exp_add, hexp_tStar]
              field_simp [hx_pos.ne']; ring

/-- The singleton `{1}` is a continuous-time attractor of `sharpScalarField`. -/
theorem isAttractor_sharpScalarField : IsAttractor sharpScalarField {1} := by
  refine ⟨singleton_nonempty 1, isCompact_singleton, fun t _ ↦ ?_,
    Ioi (1 / 2), isOpen_Ioi, singleton_subset_iff.mpr (by norm_num), fun x (hx : 1 / 2 < x) ↦ ?_⟩
  · rw [image_singleton, forwardFlow_eq_self_of_apply_eq_zero
      lipschitzWith_sharpScalarField.locallyLipschitz sharpScalarField_one t]
  · have hlim : Tendsto (fun t : ℝ ↦ |(x - 1) * Real.exp (-t)|) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (x - 1)).abs
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [infDist_singleton, forwardFlow_sharpScalarField_eq ht x,
      sharpScalarFlow_of_ge_half ht hx.le, Real.dist_eq]
    ring_nf

/-- The basin of attraction of `{1}` under `sharpScalarField` is `(0, ∞)`. -/
theorem basin_sharpScalarField : basin sharpScalarField {1} = Ioi 0 := by
  ext x; rw [mem_basin_iff, mem_Ioi]
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine ⟨fun hx ↦ ?_, fun hx_pos ↦ ?_⟩
  · by_contra! hx_le
    have hge1 : ∀ t ≥ (0 : ℝ), 1 ≤ infDist (forwardFlow sharpScalarField t x) {1} := fun t ht ↦ by
      rw [infDist_singleton, forwardFlow_sharpScalarField_eq ht x,
        sharpScalarFlow_of_le (hx_le.trans (by positivity)), Real.dist_eq]
      have hnp : x * Real.exp t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_le (Real.exp_nonneg _)
      rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    linarith [hge1 (max T 0) (le_max_right _ _), hT (max T 0) (le_max_left _ _)]
  · rcases le_or_gt (1 / 2) x with hx_ge | hx_lt
    · have hlim : Tendsto (fun t : ℝ ↦ |(x - 1) * Real.exp (-t)|) atTop (𝓝 0) := by
        simpa using (hlim_exp.const_mul (x - 1)).abs
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [infDist_singleton, forwardFlow_sharpScalarField_eq ht x,
        sharpScalarFlow_of_ge_half ht hx_ge, Real.dist_eq]
      ring_nf
    · have h2x_pos : 0 < 2 * x := by linarith
      have hlim : Tendsto (fun t : ℝ ↦ |-(Real.exp (-t) / (4 * x))|) atTop (𝓝 0) := by
        simpa using ((hlim_exp.div_const (4 * x)).neg).abs
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (max 0 (-Real.log (2 * x) + 1))] with t ht
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have hlo : (1 / 2) * Real.exp (-t) < x := by
        have hgt : -Real.log (2 * x) < t := by linarith [(le_max_right 0 _).trans ht]
        have hexp := Real.exp_lt_exp.mpr (show -t < Real.log (2 * x) by linarith)
        rw [Real.exp_log h2x_pos] at hexp; linarith
      rw [infDist_singleton, forwardFlow_sharpScalarField_eq ht0 x,
        sharpScalarFlow_of_gt_of_lt hlo hx_lt, Real.dist_eq]
      ring_nf

/-- Extended-real continuous intensity of `{1}` under `sharpScalarField` equals `1 / 2`. -/
theorem continuousIntensityENNReal_sharpScalarField :
    continuousIntensityENNReal sharpScalarField {1} = ENNReal.ofReal (1 / 2) := by
  rw [continuousIntensityENNReal_singleton_eq_ofReal_sSup
    lipschitzWith_sharpScalarField.locallyLipschitz zero_lt_one sharpScalarField_zero
    sharpScalarField_one sharpScalarField_pos_on_Ioo basin_sharpScalarField
    exists_gt_one_sharpScalarField_le_neg]
  congr 1
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨x, _, rfl⟩
    rw [sharpScalarField_eq_min]
    exact (le_or_gt x (1 / 2)).elim (fun h ↦ (min_le_left _ _).trans h)
      (fun h ↦ (min_le_right _ _).trans (by linarith))
  · exact sharpScalarField_one_half ▸
      le_csSup (isCompact_Icc.image lipschitzWith_sharpScalarField.continuous).bddAbove
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Exact continuous intensity `continuousIntensity sharpScalarField {1} = 1 / 2`. -/
theorem continuousIntensity_sharpScalarField :
    continuousIntensity sharpScalarField {1} = 1 / 2 := by
  rw [continuousIntensity_def, continuousIntensityENNReal_sharpScalarField,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma sharpScalar_disp_gap {h : ℝ} (hh : 0 < h) (x : ℝ) :
    forwardFlow sharpScalarField h x - x ≤ 1 - Real.exp (-h / 2) ∧
      (forwardFlow sharpScalarField h x - x = 1 - Real.exp (-h / 2) →
        x = (1 / 2) * Real.exp (-h / 2)) := by
  rw [forwardFlow_sharpScalarField_eq hh.le x]
  have hsq_exp : (1 / 2) * (1 - Real.exp (-h)) < 1 - Real.exp (-h / 2) := by
    let r : ℝ := Real.exp (-h / 2)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr_sq : Real.exp (-h) = r ^ 2 := by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hr_sq]
    have hpos : 0 < (1 / 2) * (1 - r) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr_lt.ne'))
    linarith [show (1 - r) - (1 / 2) * (1 - r ^ 2) = (1 / 2) * (1 - r) ^ 2 by ring]
  rcases le_or_gt (1 / 2) x with hx_ge | hx_lt
  · rw [sharpScalarFlow_of_ge_half hh.le hx_ge]
    have hexp_lt : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle : (1 + (x - 1) * Real.exp (-h)) - x ≤ (1 / 2) * (1 - Real.exp (-h)) := by
      nlinarith
    exact ⟨hle.trans hsq_exp.le, fun heq ↦ absurd (heq ▸ hle.trans_lt hsq_exp) (lt_irrefl _)⟩
  · by_cases hx_exp : x ≤ (1 / 2) * Real.exp (-h)
    · rw [sharpScalarFlow_of_le hx_exp]
      have hexp_gt : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
      have hprod : Real.exp (-h) * Real.exp h = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hle : x * Real.exp h - x ≤ (1 / 2) * (1 - Real.exp (-h)) := by
        linarith [mul_le_mul_of_nonneg_right hx_exp (by linarith : 0 ≤ Real.exp h - 1)]
      exact ⟨hle.trans hsq_exp.le, fun heq ↦ absurd (heq ▸ hle.trans_lt hsq_exp) (lt_irrefl _)⟩
    · have hx_gt : (1 / 2) * Real.exp (-h) < x := not_le.mp hx_exp
      have hx_pos : 0 < x := (by positivity : (0 : ℝ) < (1 / 2) * Real.exp (-h)).trans hx_gt
      rw [sharpScalarFlow_of_gt_of_lt hx_gt hx_lt]
      have hdiff : (1 - Real.exp (-h / 2)) - ((1 - Real.exp (-h) / (4 * x)) - x) =
          (x - (1 / 2) * Real.exp (-h / 2)) ^ 2 / x := by
        have hsq : Real.exp (-h) = (Real.exp (-h / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hsq]; field_simp [hx_pos.ne']; ring
      refine ⟨by linarith [div_nonneg (sq_nonneg (x - (1 / 2) * Real.exp (-h / 2))) hx_pos.le],
        fun heq ↦ ?_⟩
      have hsq0 : (x - (1 / 2) * Real.exp (-h / 2)) ^ 2 = 0 :=
        (div_eq_zero_iff.mp (by linarith)).resolve_right hx_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Pointwise upper bound on `ℝ` (and in particular on `[0, 1]`) for the step displacement of
`sharpScalarField` (`h > 0`): `forwardFlow sharpScalarField h x - x ≤ 1 - Real.exp (-h / 2)`. -/
theorem forwardFlow_sharpScalarField_sub_le {h : ℝ} (hh : 0 < h) (x : ℝ) :
    forwardFlow sharpScalarField h x - x ≤ 1 - Real.exp (-h / 2) :=
  (sharpScalar_disp_gap hh x).1

/-- Unique maximization of `forwardFlow sharpScalarField h x - x` (both on `[0, 1]` and globally on
`ℝ`) at `x = (1 / 2) * Real.exp (-h / 2)` for `h > 0`. -/
theorem forwardFlow_sharpScalarField_sub_eq_iff {h : ℝ} (hh : 0 < h) (x : ℝ) :
    forwardFlow sharpScalarField h x - x = 1 - Real.exp (-h / 2) ↔
      x = (1 / 2) * Real.exp (-h / 2) := by
  refine ⟨(sharpScalar_disp_gap hh x).2, fun hxeq ↦ ?_⟩
  subst hxeq
  have hlo : (1 / 2) * Real.exp (-h) < (1 / 2) * Real.exp (-h / 2) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
  have hhi : (1 / 2) * Real.exp (-h / 2) < 1 / 2 := by
    simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith))
      (by norm_num : (0 : ℝ) < 1 / 2)
  rw [forwardFlow_sharpScalarField_eq hh.le, sharpScalarFlow_of_gt_of_lt hlo hhi]
  have hsq : Real.exp (-h) = (Real.exp (-h / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsq]; field_simp [(Real.exp_pos (-h / 2)).ne']; ring

/-- Exact sampled discrete intensity
`sampledIntensity sharpScalarField h {1} = 1 - Real.exp (-h / 2)` for every `h > 0`. -/
theorem sampledIntensity_sharpScalarField {h : ℝ} (hh : 0 < h) :
    sampledIntensity sharpScalarField h {1} = 1 - Real.exp (-h / 2) := by
  have hlip := lipschitzWith_sharpScalarField.locallyLipschitz
  have hf := isForwardComplete_sharpScalarField
  rw [sampledIntensity_singleton_eq_sSup hlip hf zero_lt_one sharpScalarField_zero
    sharpScalarField_one sharpScalarField_pos_on_Ioo sharpScalarField_nonpos_of_ge_one
    isAttractor_sharpScalarField basin_sharpScalarField exists_gt_one_sharpScalarField_le_neg hh]
  obtain ⟨hgreat, _, _⟩ := isGreatest_forwardFlow_sub_Icc hlip hf zero_lt_one sharpScalarField_zero
    sharpScalarField_one sharpScalarField_pos_on_Ioo hh
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨x, _, rfl⟩; exact forwardFlow_sharpScalarField_sub_le hh x
  · let xStar : ℝ := (1 / 2) * Real.exp (-h / 2)
    have hxStar_mem : xStar ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by
        have : Real.exp (-h / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        dsimp [xStar]; linarith⟩
    exact ((forwardFlow_sharpScalarField_sub_eq_iff hh xStar).mpr rfl) ▸
      hgreat.2 ⟨xStar, hxStar_mem, rfl⟩

private lemma exp_neg_sub_quad_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let φ₁ : ℝ → ℝ := fun s ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)
  have hφ₁_deriv : ∀ s, HasDerivAt φ₁ (Real.exp (-s) - (1 - s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ + τ ^ 2 / 2) (-1 + s) s :=
      ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
        ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)
    exact (hd1.sub (hasDerivAt_neg s).exp).congr_deriv (by ring)
  have hφ₁_nn : ∀ s ≥ (0 : ℝ), 0 ≤ φ₁ s := fun s hs ↦ by
    have hmono : MonotoneOn φ₁ (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun τ _ ↦ (hφ₁_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hφ₁_deriv τ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ; rw [(hφ₁_deriv τ).deriv]; linarith [Real.add_one_le_exp (-τ)])
    exact (show φ₁ 0 = 0 by simp [φ₁]) ▸ hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  let φ₂ : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hφ₂_deriv : ∀ s, HasDerivAt φ₂ (φ₁ s) s := fun s ↦ by
    have hd_poly : HasDerivAt (fun τ : ℝ ↦ 1 - τ + τ ^ 2 / 2 - τ ^ 3 / 6)
        (-1 + s - s ^ 2 / 2) s :=
      (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv
        (by ring)
    exact ((hasDerivAt_neg s).exp.sub hd_poly).congr_deriv (by dsimp [φ₁]; ring)
  have hφ₂_mono : MonotoneOn φ₂ (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun τ _ ↦ (hφ₂_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hφ₂_deriv τ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ by rw [interior_Icc] at hτ; rw [(hφ₂_deriv τ).deriv]; exact hφ₁_nn τ hτ.1.le)
  have hφ₂_nn : 0 ≤ φ₂ u := (show φ₂ 0 = 0 by simp [φ₂]) ▸ hφ₂_mono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  exact ⟨sub_nonneg.mp hφ₂_nn, sub_nonneg.mp (hφ₁_nn u hu)⟩

private lemma sharpScalarField_sampled_error_bounds {h : ℝ} (hh : 0 < h) :
    0 ≤ sampledIntensity sharpScalarField h {1} / h - (1 / 2 - h / 8) ∧
      sampledIntensity sharpScalarField h {1} / h - (1 / 2 - h / 8) ≤ h ^ 2 / 48 := by
  rw [sampledIntensity_sharpScalarField hh]
  obtain ⟨hlo, hhi⟩ := exp_neg_sub_quad_bounds (u := h / 2) (by positivity)
  rw [show -(h / 2) = -h / 2 by ring] at hlo hhi
  have hnum_nn : 0 ≤ (1 - Real.exp (-h / 2)) - h * (1 / 2 - h / 8) := by linarith
  have hnum_le : (1 - Real.exp (-h / 2)) - h * (1 / 2 - h / 8) ≤ h ^ 3 / 48 := by linarith
  have heq : (1 - Real.exp (-h / 2)) / h - (1 / 2 - h / 8) =
      ((1 - Real.exp (-h / 2)) - h * (1 / 2 - h / 8)) / h := by field_simp [hh.ne']
  rw [heq]
  refine ⟨div_nonneg hnum_nn hh.le, ?_⟩
  exact (div_le_div_of_nonneg_right hnum_le hh.le).trans_eq (by field_simp [hh.ne'])

/-- Second-order asymptotic expansion
`sampledIntensity sharpScalarField h {1} / h = 1 / 2 - h / 8 + O(h ^ 2)` as `h → 0⁺`. -/
theorem isBigO_sampledIntensity_sharpScalarField_sub :
    (fun h ↦ sampledIntensity sharpScalarField h {1} / h - (1 / 2 - h / 8)) =O[𝓝[>] 0]
      (fun h ↦ h ^ 2) := by
  refine IsBigO.of_bound (1 / 48) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  obtain ⟨h0, hle⟩ := sharpScalarField_sampled_error_bounds hh
  rw [Real.norm_eq_abs, abs_of_nonneg h0, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
  linarith

/-- Nonzero exact first-order slope `-1 / 8` of `sampledIntensity sharpScalarField h {1} / h` as
`h → 0⁺`, lying strictly inside the `L = 1` interval `[-1 / 4, 0]`. -/
theorem tendsto_sampledIntensity_sharpScalarField_first_order :
    Tendsto
      (fun h ↦ (sampledIntensity sharpScalarField h {1} / h -
        continuousIntensity sharpScalarField {1}) / h)
      (𝓝[>] 0) (𝓝 (-1 / 8)) := by
  rw [continuousIntensity_sharpScalarField]
  have hhi_lim : Tendsto (fun h : ℝ ↦ -1 / 8 + h / 48) (𝓝[>] 0) (𝓝 (-1 / 8)) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.div_const 48) :
      Tendsto (fun h : ℝ ↦ -1 / 8 + h / 48) (𝓝 0) (𝓝 (-1 / 8 + 0 / 48))).mono_left
      nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    obtain ⟨h0, _⟩ := sharpScalarField_sampled_error_bounds hh
    calc (-1 / 8 : ℝ)
      _ = (-h / 8) / h := by field_simp [hh.ne']
      _ ≤ (sampledIntensity sharpScalarField h {1} / h - 1 / 2) / h :=
          div_le_div_of_nonneg_right (by linarith) hh.le
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    obtain ⟨_, hle⟩ := sharpScalarField_sampled_error_bounds hh
    calc (sampledIntensity sharpScalarField h {1} / h - 1 / 2) / h
      _ ≤ (-h / 8 + h ^ 2 / 48) / h := div_le_div_of_nonneg_right (by linarith) hh.le
      _ = -1 / 8 + h / 48 := by field_simp [hh.ne']

/-- Sharpness of the `O(h)` sampling error: the difference
`sampledIntensity sharpScalarField h {1} / h - continuousIntensity sharpScalarField {1}` is not
`o(h)` as `h → 0⁺`. -/
theorem not_isLittleO_sampledIntensity_sharpScalarField :
    ¬ ((fun h ↦ sampledIntensity sharpScalarField h {1} / h -
        continuousIntensity sharpScalarField {1}) =o[𝓝[>] 0] id) := by
  intro ho
  have hlim0 : Tendsto
      (fun h ↦ (sampledIntensity sharpScalarField h {1} / h -
        continuousIntensity sharpScalarField {1}) / h)
      (𝓝[>] 0) (𝓝 0) := by
    have hnorm := (isLittleO_iff_tendsto' ?_).mp ho
    · simpa [id_eq] using hnorm
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) h0
      exact (hh.ne' h0).elim
  have heq : (-1 / 8 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_sampledIntensity_sharpScalarField_first_order hlim0
  norm_num at heq

/-- `sharpScalarField` is not differentiable at its interior kink `x = 1 / 2`. -/
theorem not_differentiableAt_sharpScalarField_one_half :
    ¬ DifferentiableAt ℝ sharpScalarField (1 / 2) := by
  intro hd
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
  have hr : Tendsto (fun t : ℝ ↦ t⁻¹ • (sharpScalarField (1 / 2 + t) - sharpScalarField (1 / 2)))
      (𝓝[>] 0) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [sharpScalarField_of_ge (by linarith), sharpScalarField_one_half, smul_eq_mul]
    field_simp [ht.ne']; ring
  have hl : Tendsto (fun t : ℝ ↦ t⁻¹ • (sharpScalarField (1 / 2 + t) - sharpScalarField (1 / 2)))
      (𝓝[<] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [sharpScalarField_of_le (by linarith), sharpScalarField_one_half, smul_eq_mul]
    field_simp [ht.ne]; ring
  have h1 : deriv sharpScalarField (1 / 2) = -1 := tendsto_nhds_unique
    (hsl.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
      mem_compl_singleton_iff.mpr hx.out.ne')) hr
  have h2 : deriv sharpScalarField (1 / 2) = 1 := tendsto_nhds_unique
    (hsl.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Iio (0 : ℝ)) ↦
      mem_compl_singleton_iff.mpr hx.out.ne)) hl
  linarith

/-- `sharpScalarField` fails to be `C^2` on `[0, 1]` because its maximizer `1 / 2 ∈ (0, 1)` is a
kink. -/
theorem not_contDiffOn_two_sharpScalarField :
    ¬ ContDiffOn ℝ 2 sharpScalarField (Icc 0 1) := fun hc2 ↦
  not_differentiableAt_sharpScalarField_one_half <|
    (hc2.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by norm_num)

end SharpScalarBenchmark

end Papers.arxiv_2608_02933
