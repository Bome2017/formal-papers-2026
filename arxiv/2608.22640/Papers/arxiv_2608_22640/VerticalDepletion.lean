module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.VerticalAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Nutrient Depletion Regimes and Exponential Convergence Estimates

Quantitative depletion estimates and exponential large-height convergence rates for the
one-dimensional vertical steady-state nutrient profile (`arXiv:2608.22640v1`): quadratic-to-
exponential crossover at `c(z_star) = 1`, sharp finite-height hyperbolic-cosine and infinite-height
exponential depletion bounds, flux-energy function `verticalFluxXi`, exact quadrature and sharp
flux bounds for `z_star`, exponential decay of `c_{a, ∞}`, uniform exponential convergence
`c_{a, h} → c_{a, ∞}` on `[-a, h]`, and exponential convergence `z_h → z_inf` (with compiling
counterexamples and sharp repairs for three Section 3.3 discrepancies).

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  Section 3.3 (`\label{p:depletion}`, lines 2420–2620) & Section 3.3 (`\label{p:exponential}`,
  lines 2638–2926).
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2608_22640

/-! ### Part 1: Monod-threshold depletion (`c(z_star) = 1`) and flux-energy bounds -/

section MonodDepletion

variable {a d₀ c₀ h : ℝ}

/-- Existence and uniqueness of the Monod threshold height `zStar ∈ [0, h]` where
`verticalSteadySol a d₀ c₀ h zStar = 1` whenever `c(h) ≤ 1 ≤ c(0)`. -/
theorem existsUnique_verticalMonodHeight (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    ∃! zStar ∈ Icc 0 h, verticalSteadySol a d₀ c₀ h zStar = 1 := by
  obtain ⟨zStar, hz_mem, hz_eq⟩ := intermediate_value_Icc' hh.le
    (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn ⟨hch, hc0⟩
  exact ⟨zStar, ⟨hz_mem, hz_eq⟩, fun z ⟨hz', hz'_eq⟩ ↦
    (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).injOn hz' hz_mem
      (hz'_eq.trans hz_eq.symm)⟩

/-- Unique Monod threshold height `zStar ∈ [0, h]` where `verticalSteadySol a d₀ c₀ h zStar = 1`
(defined as `0` outside the regime `0 < a, d₀, c₀, h` and `c(h) ≤ 1 ≤ c(0)`). -/
def verticalMonodHeight (a d₀ c₀ h : ℝ) : ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h ∧
      verticalSteadySol a d₀ c₀ h h ≤ 1 ∧ 1 ≤ verticalSteadySol a d₀ c₀ h 0 then
    (existsUnique_verticalMonodHeight hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2.1 hcond.2.2.2.2.2).choose else 0

private lemma verticalMonodHeight_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    verticalMonodHeight a d₀ c₀ h ∈ Icc 0 h ∧
      verticalSteadySol a d₀ c₀ h (verticalMonodHeight a d₀ c₀ h) = 1 := by
  rw [verticalMonodHeight, dite_eq_left ⟨ha, hd₀, hc₀, hh, hch, hc0⟩]
  exact (existsUnique_verticalMonodHeight ha hd₀ hc₀ hh hch hc0).choose_spec.1

/-- Membership `verticalMonodHeight a d₀ c₀ h ∈ [0, h]` under `c(h) ≤ 1 ≤ c(0)`. -/
theorem verticalMonodHeight_mem_Icc (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    verticalMonodHeight a d₀ c₀ h ∈ Icc 0 h := (verticalMonodHeight_spec ha hd₀ hc₀ hh hch hc0).1

/-- Defining level equation `verticalSteadySol a d₀ c₀ h (verticalMonodHeight a d₀ c₀ h) = 1`. -/
theorem verticalSteadySol_verticalMonodHeight (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) (hch : verticalSteadySol a d₀ c₀ h h ≤ 1)
    (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    verticalSteadySol a d₀ c₀ h (verticalMonodHeight a d₀ c₀ h) = 1 :=
  (verticalMonodHeight_spec ha hd₀ hc₀ hh hch hc0).2

/-- Uniqueness characterization of `verticalMonodHeight a d₀ c₀ h` on `[0, h]`. -/
theorem verticalMonodHeight_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0)
    {z : ℝ} (hz : z ∈ Icc 0 h) (hcz : verticalSteadySol a d₀ c₀ h z = 1) :
    z = verticalMonodHeight a d₀ c₀ h :=
  (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).injOn hz
    (verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0)
    (hcz.trans (verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0).symm)

private lemma monotoneOn_Icc {f f' : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn f (Icc u v))
    (hd : ∀ s ∈ Ioo u v, HasDerivAt f (f' s) s) (hnn : ∀ s ∈ Ioo u v, 0 ≤ f' s) :
    MonotoneOn f (Icc u v) :=
  monotoneOn_of_deriv_nonneg (convex_Icc u v) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro s hs; rw [(hd s hs).deriv]; exact hnn s hs)

private lemma antitoneOn_Icc {f f' : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn f (Icc u v))
    (hd : ∀ s ∈ Ioo u v, HasDerivAt f (f' s) s) (hnp : ∀ s ∈ Ioo u v, f' s ≤ 0) :
    AntitoneOn f (Icc u v) :=
  antitoneOn_of_deriv_nonpos (convex_Icc u v) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro s hs; rw [(hd s hs).deriv]; exact hnp s hs)

private lemma monotoneOn_Ici {f f' : ℝ → ℝ} {u : ℝ} (hc : ContinuousOn f (Ici u))
    (hd : ∀ s ∈ Ioi u, HasDerivAt f (f' s) s) (hnn : ∀ s ∈ Ioi u, 0 ≤ f' s) :
    MonotoneOn f (Ici u) :=
  monotoneOn_of_deriv_nonneg (convex_Ici u) hc
    (by rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ici]; intro s hs; rw [(hd s hs).deriv]; exact hnn s hs)

private lemma antitoneOn_Ici {f f' : ℝ → ℝ} {u : ℝ} (hc : ContinuousOn f (Ici u))
    (hd : ∀ s ∈ Ioi u, HasDerivAt f (f' s) s) (hnp : ∀ s ∈ Ioi u, f' s ≤ 0) :
    AntitoneOn f (Ici u) :=
  antitoneOn_of_deriv_nonpos (convex_Ici u) hc
    (by rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ici]; intro s hs; rw [(hd s hs).deriv]; exact hnp s hs)

private lemma derivWithin_colony_contDiffOn (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContDiffOn ℝ 1 (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h)) (Icc 0 h) :=
  (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.derivWithin
    (uniqueDiffOn_Icc hh) (by norm_num)

private lemma hasDerivAt_derivWithin_colony (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {s : ℝ} (hs : s ∈ Ioo 0 h) :
    HasDerivAt (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h))
      (monodRate (verticalSteadySol a d₀ c₀ h s)) s := by
  have hd := (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hh)).mp
    (derivWithin_colony_contDiffOn ha hd₀ hc₀ hh)).1 s (Ioo_subset_Icc_self hs)
    |>.differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have hev : derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) =ᶠ[𝓝 s]
      deriv (verticalSteadySol a d₀ c₀ h) := eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    fun _ hw ↦ (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh hw).deriv.symm
  rwa [Filter.EventuallyEq.deriv_eq hev, deriv2_verticalSteadySol_colony ha hd₀ hc₀ hh hs] at hd

private lemma monodRate_comp_colony_continuousOn (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₂ : z₂ ≤ h) :
    ContinuousOn (fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s)) (Icc z₁ z₂) :=
  contDiffOn_monodRate.continuousOn.comp ((verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony
    |>.continuousOn.mono (Icc_subset_Icc hz₁ hz₂)) fun _ hs ↦ mem_Ioi.mpr
      (by linarith [verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hz₁, hs.1], hs.2.trans hz₂⟩])

private lemma integral_monodRate_on_subinterval (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ h) :
    (∫ s in z₁..z₂, monodRate (verticalSteadySol a d₀ c₀ h s)) =
      derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z₂ -
        derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) z₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz₁₂
    ((derivWithin_colony_contDiffOn ha hd₀ hc₀ hh).continuousOn.mono (Icc_subset_Icc hz₁ hz₂))
    (fun _ hs ↦ hasDerivAt_derivWithin_colony ha hd₀ hc₀ hh ⟨hz₁.trans_lt hs.1, hs.2.trans_le hz₂⟩)
    ((monodRate_comp_colony_continuousOn ha hd₀ hc₀ hh hz₁ hz₂).mono
      (by rw [uIcc_of_le hz₁₂])).intervalIntegrable

private lemma verticalSteadySol_drop_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) {z₁ M : ℝ} (hz₁ : 0 ≤ z₁) (hz₁h : z₁ ≤ h) :
    ((∀ s ∈ Icc z₁ h, monodRate (verticalSteadySol a d₀ c₀ h s) ≤ M) →
      verticalSteadySol a d₀ c₀ h z₁ - verticalSteadySol a d₀ c₀ h h ≤ M / 2 * (h - z₁) ^ 2) ∧
    ((∀ s ∈ Icc z₁ h, M ≤ monodRate (verticalSteadySol a d₀ c₀ h s)) →
      M / 2 * (h - z₁) ^ 2 ≤ verticalSteadySol a d₀ c₀ h z₁ - verticalSteadySol a d₀ c₀ h h) := by
  have hhd_q : ∀ z : ℝ, HasDerivAt (fun t ↦ M / 2 * (h - t) ^ 2) (-M * (h - z)) z := fun z ↦
    ((((hasDerivAt_const z h).sub (hasDerivAt_id' z)).pow 2).const_mul (M / 2)).congr_deriv
      (by simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hcont : ContinuousOn (fun t ↦ verticalSteadySol a d₀ c₀ h t - M / 2 * (h - t) ^ 2)
      (Icc z₁ h) := ((verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono
    (Icc_subset_Icc_left hz₁)).sub fun s _ ↦ (hhd_q s).continuousAt.continuousWithinAt
  have hhd : ∀ z ∈ Ioo z₁ h,
      HasDerivAt (fun t ↦ verticalSteadySol a d₀ c₀ h t - M / 2 * (h - t) ^ 2)
        (M * (h - z) - ∫ s in z..h, monodRate (verticalSteadySol a d₀ c₀ h s)) z := fun z hz ↦ by
    have hi := integral_monodRate_on_subinterval ha hd₀ hc₀ hh (hz₁.trans hz.1.le) hz.2.le le_rfl
    rw [derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh] at hi
    exact ((hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hz₁.trans_lt hz.1, hz.2⟩).sub
      (hhd_q z)).congr_deriv (by linarith)
  have hint : ∀ z ∈ Ioo z₁ h, IntervalIntegrable
      (fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s)) MeasureTheory.volume z h := fun z hz ↦
    ((monodRate_comp_colony_continuousOn ha hd₀ hc₀ hh (hz₁.trans hz.1.le) le_rfl).mono
      (by rw [uIcc_of_le hz.2.le])).intervalIntegrable
  refine ⟨fun hleM ↦ ?_, fun hgeM ↦ ?_⟩
  · have hle := monotoneOn_Icc hcont hhd (fun z hz ↦ by
      have h1 := intervalIntegral.integral_mono_on hz.2.le (hint z hz) intervalIntegrable_const
        fun s hs ↦ hleM s ⟨hz.1.le.trans hs.1, hs.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith) ⟨le_rfl, hz₁h⟩
        ⟨hz₁h, le_rfl⟩ hz₁h
    dsimp only at hle; rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hle; linarith
  · have hle := antitoneOn_Icc hcont hhd (fun z hz ↦ by
      have h1 := intervalIntegral.integral_mono_on hz.2.le intervalIntegrable_const (hint z hz)
        fun s hs ↦ hgeM s ⟨hz.1.le.trans hs.1, hs.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith) ⟨le_rfl, hz₁h⟩
        ⟨hz₁h, le_rfl⟩ hz₁h
    dsimp only at hle; rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hle; linarith

/-- Quadratic upper bound on the active growth layer `0 ≤ z ≤ zStar`:
`c(z) ≤ (1 + (zStar - z) / √2)^2`. -/
theorem verticalSteadySol_le_quad_of_le_monodHeight (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) (hch : verticalSteadySol a d₀ c₀ h h ≤ 1)
    (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) {z : ℝ}
    (hz : z ∈ Icc 0 (verticalMonodHeight a d₀ c₀ h)) :
    verticalSteadySol a d₀ c₀ h z ≤
      (1 + (verticalMonodHeight a d₀ c₀ h - z) / Real.sqrt 2) ^ 2 := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0
  have hcont : ContinuousOn (fun t ↦ Real.sqrt (verticalSteadySol a d₀ c₀ h t) + t / Real.sqrt 2)
      (Icc 0 (verticalMonodHeight a d₀ c₀ h)) := (Real.continuous_sqrt.comp_continuousOn
    ((verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono
      (Icc_subset_Icc_right hzS.2))).add (continuousOn_id.div_const (Real.sqrt 2))
  have hle := monotoneOn_Icc (f' := fun s ↦ derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s /
      (2 * Real.sqrt (verticalSteadySol a d₀ c₀ h s)) + 1 / Real.sqrt 2) hcont (fun s hs ↦
      (((Real.hasDerivAt_sqrt (verticalSteadySol_pos ha hd₀ hc₀ hh
        ⟨by linarith [hs.1], hs.2.le.trans hzS.2⟩).ne').comp s
        (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hs.1, hs.2.trans_le hzS.2⟩)).add
        ((hasDerivAt_id' s).div_const (Real.sqrt 2))).congr_deriv (by ring))
      (fun s hs ↦ by
        have hpos := verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2.le.trans hzS.2⟩
        have hsq := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨hs.1.le, hs.2.le.trans hzS.2⟩
        have hP_ch := monodPotential_nonneg (u := verticalSteadySol a d₀ c₀ h h)
          (by linarith [(verticalSteadySol_bounds ha hd₀ hc₀ hh).1])
        have hdn := derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh
          ⟨hs.1.le, hs.2.le.trans hzS.2⟩
        have h1 : -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s ≤
            Real.sqrt 2 * Real.sqrt (verticalSteadySol a d₀ c₀ h s) := by
          rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (neg_nonneg.mpr hdn), neg_sq]
          exact Real.sqrt_le_sqrt (by linarith [monodPotential_le_self hpos.le])
        have hsc := Real.sqrt_pos.mpr hpos; have hs2 := Real.sqrt_pos.mpr (zero_lt_two (α := ℝ))
        rw [show derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s /
            (2 * Real.sqrt (verticalSteadySol a d₀ c₀ h s)) + 1 / Real.sqrt 2 =
            (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s + Real.sqrt 2 *
              Real.sqrt (verticalSteadySol a d₀ c₀ h s)) /
              (2 * Real.sqrt (verticalSteadySol a d₀ c₀ h s)) by
          have := Real.mul_self_sqrt (zero_le_two (α := ℝ)); field_simp [hsc.ne', hs2.ne']
          nlinarith]
        exact div_nonneg (by linarith) (by positivity)) hz ⟨hzS.1, le_rfl⟩ hz.2
  dsimp only at hle; rw [hczS, Real.sqrt_one] at hle
  have hsqrt_le : Real.sqrt (verticalSteadySol a d₀ c₀ h z) ≤
      1 + (verticalMonodHeight a d₀ c₀ h - z) / Real.sqrt 2 := by rw [sub_div]; linarith
  simpa only [Real.sq_sqrt (verticalSteadySol_pos ha hd₀ hc₀ hh
    ⟨by linarith [hz.1], hz.2.trans hzS.2⟩).le] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-- Exponential lower bound on the depleted layer `zStar ≤ z ≤ h`: `exp(-(z - zStar)) ≤ c(z)`. -/
theorem verticalSteadySol_ge_exp_of_monodHeight_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) (hch : verticalSteadySol a d₀ c₀ h h ≤ 1)
    (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) {z : ℝ}
    (hz : z ∈ Icc (verticalMonodHeight a d₀ c₀ h) h) :
    Real.exp (-(z - verticalMonodHeight a d₀ c₀ h)) ≤ verticalSteadySol a d₀ c₀ h z := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0
  have hcont : ContinuousOn (fun t ↦ verticalSteadySol a d₀ c₀ h t * Real.exp t)
      (Icc (verticalMonodHeight a d₀ c₀ h) h) := ((verticalSteadySol_spec ha hd₀ hc₀
    hh).contDiffOn_colony.continuousOn.mono (Icc_subset_Icc_left hzS.1)).mul
      Real.continuous_exp.continuousOn
  have hle := monotoneOn_Icc (f' := fun s ↦ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s +
      verticalSteadySol a d₀ c₀ h s) * Real.exp s) hcont (fun s hs ↦
      ((hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hzS.1.trans_lt hs.1, hs.2⟩).mul
        (Real.hasDerivAt_exp s)).congr_deriv (by ring)) (fun s hs ↦ by
      have hpos := verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hzS.1, hs.1], hs.2.le⟩
      have hsq := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨hzS.1.trans hs.1.le, hs.2.le⟩
      have hP_ch := monodPotential_nonneg (u := verticalSteadySol a d₀ c₀ h h)
        (by linarith [(verticalSteadySol_bounds ha hd₀ hc₀ hh).1])
      have hdn := derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh ⟨hzS.1.trans hs.1.le, hs.2.le⟩
      have : (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s) ^ 2 ≤
          (verticalSteadySol a d₀ c₀ h s) ^ 2 := by linarith [monodPotential_le_sq_div_two hpos.le]
      exact mul_nonneg (by nlinarith) (Real.exp_pos s).le) ⟨le_rfl, hzS.2⟩ hz hz.1
  dsimp only at hle; rw [hczS, one_mul] at hle
  have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-z)).le
  rwa [← Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    show verticalMonodHeight a d₀ c₀ h + -z = -(z - verticalMonodHeight a d₀ c₀ h) by ring] at this

private lemma wronskian_cosh_comparison (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {zStar z k : ℝ} (hzS0 : 0 ≤ zStar) (hzSh : zStar ≤ h)
    (hczS : verticalSteadySol a d₀ c₀ h zStar = 1) (hz : z ∈ Icc zStar h) :
    ((∀ s ∈ Ioo zStar h, 0 ≤ (k ^ 2 - 1 / (1 + verticalSteadySol a d₀ c₀ h s)) *
        verticalSteadySol a d₀ c₀ h s * Real.cosh (k * (h - s))) →
      Real.cosh (k * (h - z)) / Real.cosh (k * (h - zStar)) ≤ verticalSteadySol a d₀ c₀ h z) ∧
    ((∀ s ∈ Ioo zStar h, (k ^ 2 - 1 / (1 + verticalSteadySol a d₀ c₀ h s)) *
        verticalSteadySol a d₀ c₀ h s * Real.cosh (k * (h - s)) ≤ 0) →
      verticalSteadySol a d₀ c₀ h z ≤ Real.cosh (k * (h - z)) / Real.cosh (k * (h - zStar))) := by
  let c := verticalSteadySol a d₀ c₀ h; let v : ℝ → ℝ := fun s ↦ Real.cosh (k * (h - s))
  let dv : ℝ → ℝ := fun s ↦ -k * Real.sinh (k * (h - s))
  let W : ℝ → ℝ := fun s ↦ c s * dv s - derivWithin c (Icc 0 h) s * v s
  have hsub : Icc zStar h ⊆ Icc 0 h := Icc_subset_Icc_left hzS0
  have hcont_c := (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono hsub
  have hv_hd : ∀ s : ℝ, HasDerivAt v (dv s) s := fun s ↦ ((Real.hasDerivAt_cosh _).comp s
    (by simpa using ((hasDerivAt_const s h).sub (hasDerivAt_id' s)).const_mul k)).congr_deriv
      (by dsimp [dv]; ring)
  have hdv_hd : ∀ s : ℝ, HasDerivAt dv (k ^ 2 * v s) s := fun s ↦ (((Real.hasDerivAt_sinh _).comp s
    (by simpa using ((hasDerivAt_const s h).sub (hasDerivAt_id' s)).const_mul k)).const_mul
      (-k)).congr_deriv (by dsimp [v]; ring)
  have hW_cont : ContinuousOn W (Icc zStar h) :=
    (hcont_c.mul fun s _ ↦ (hdv_hd s).continuousAt.continuousWithinAt).sub
      (((derivWithin_colony_contDiffOn ha hd₀ hc₀ hh).continuousOn.mono hsub).mul
        fun s _ ↦ (hv_hd s).continuousAt.continuousWithinAt)
  have hW_hd : ∀ s ∈ Ioo zStar h, HasDerivAt W ((k ^ 2 - 1 / (1 + c s)) * c s * v s) s :=
    fun s hs ↦ (((hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hzS0.trans_lt hs.1, hs.2⟩).mul
      (hdv_hd s)).sub ((hasDerivAt_derivWithin_colony ha hd₀ hc₀ hh ⟨hzS0.trans_lt hs.1, hs.2⟩).mul
      (hv_hd s))).congr_deriv (by rw [monodRate_def]; ring)
  have hW_h : W h = 0 := by simp [W, dv, c, derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh]
  have hq_cont : ContinuousOn (fun s ↦ c s / v s) (Icc zStar h) := hcont_c.div
    (fun s _ ↦ (hv_hd s).continuousAt.continuousWithinAt) fun _ _ ↦ (Real.cosh_pos _).ne'
  have hq_hd : ∀ s ∈ Ioo zStar h, HasDerivAt (fun t ↦ c t / v t) (-W s / (v s) ^ 2) s :=
    fun s hs ↦ ((hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh ⟨hzS0.trans_lt hs.1, hs.2⟩).div
      (hv_hd s) (Real.cosh_pos _).ne').congr_deriv (by dsimp [W]; ring)
  refine ⟨fun hsign ↦ ?_, fun hsign ↦ ?_⟩
  · have hW_mono := monotoneOn_Icc hW_cont hW_hd hsign
    have hle := monotoneOn_Icc hq_cont hq_hd (fun s hs ↦ div_nonneg (by
      have := hW_mono (Ioo_subset_Icc_self hs) ⟨hzSh, le_rfl⟩ hs.2.le; linarith) (sq_nonneg _))
      ⟨le_rfl, hzSh⟩ hz hz.1
    dsimp [v, c] at hle; rw [hczS] at hle
    simpa only [one_div_mul_eq_div] using (le_div_iff₀ (Real.cosh_pos (k * (h - z)))).mp hle
  · have hW_anti := antitoneOn_Icc hW_cont hW_hd hsign
    have hle := antitoneOn_Icc hq_cont hq_hd (fun s hs ↦ div_nonpos_of_nonpos_of_nonneg (by
      have := hW_anti (Ioo_subset_Icc_self hs) ⟨hzSh, le_rfl⟩ hs.2.le; linarith) (sq_nonneg _))
      ⟨le_rfl, hzSh⟩ hz hz.1
    dsimp [v, c] at hle; rw [hczS] at hle
    simpa only [one_div_mul_eq_div] using (div_le_iff₀ (Real.cosh_pos (k * (h - z)))).mp hle

/-- Sharp two-sided hyperbolic-cosine depletion bounds for the finite-height profile on
`[zStar, h]`, respecting the Neumann top boundary condition `c'(h) = 0`:
`cosh(h - z) / cosh(h - zStar) ≤ c(z) ≤ cosh((h - z) / √2) / cosh((h - zStar) / √2)`. -/
theorem verticalSteadySol_cosh_bounds_of_monodHeight_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) (hch : verticalSteadySol a d₀ c₀ h h ≤ 1)
    (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) {z : ℝ}
    (hz : z ∈ Icc (verticalMonodHeight a d₀ c₀ h) h) :
    Real.cosh (h - z) / Real.cosh (h - verticalMonodHeight a d₀ c₀ h) ≤
        verticalSteadySol a d₀ c₀ h z ∧ verticalSteadySol a d₀ c₀ h z ≤
          Real.cosh ((h - z) / Real.sqrt 2) /
            Real.cosh ((h - verticalMonodHeight a d₀ c₀ h) / Real.sqrt 2) := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0
  have h1 := (wronskian_cosh_comparison ha hd₀ hc₀ hh hzS.1 hzS.2 hczS hz (k := 1)).1 fun s hs ↦ by
    have hpos := verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hzS.1, hs.1], hs.2.le⟩
    exact mul_nonneg (mul_nonneg (by rw [one_pow, sub_nonneg, div_le_one (by linarith)]; linarith)
      hpos.le) (Real.cosh_pos _).le
  have h2 := (wronskian_cosh_comparison ha hd₀ hc₀ hh hzS.1 hzS.2 hczS hz
      (k := 1 / Real.sqrt 2)).2 fun s hs ↦ by
    have hpos := verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hzS.1, hs.1], hs.2.le⟩
    have hle1 : verticalSteadySol a d₀ c₀ h s ≤ 1 := by
      simpa only [hczS] using (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
        hzS ⟨hzS.1.trans hs.1.le, hs.2.le⟩ hs.1.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two, sub_nonpos]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)) hpos.le) (Real.cosh_pos _).le
  exact ⟨by simpa only [one_mul] using h1, by simpa only [one_div_mul_eq_div] using h2⟩

/-- Repaired exponential upper bound `c(z) ≤ 2 * exp(-(z - zStar) / √2)` for the finite-height
profile on `[zStar, h]`. -/
theorem verticalSteadySol_exp_upper_of_monodHeight_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) (hch : verticalSteadySol a d₀ c₀ h h ≤ 1)
    (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) {z : ℝ}
    (hz : z ∈ Icc (verticalMonodHeight a d₀ c₀ h) h) :
    verticalSteadySol a d₀ c₀ h z ≤
      2 * Real.exp (-(z - verticalMonodHeight a d₀ c₀ h) / Real.sqrt 2) := by
  refine (verticalSteadySol_cosh_bounds_of_monodHeight_le ha hd₀ hc₀ hh hch hc0 hz).2.trans ?_
  set A := (h - z) / Real.sqrt 2; set B := (h - verticalMonodHeight a d₀ c₀ h) / Real.sqrt 2
  have hA_nn : 0 ≤ A := div_nonneg (sub_nonneg.mpr hz.2) (Real.sqrt_nonneg _)
  have hnum : Real.cosh A ≤ Real.exp A := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (show -A ≤ A by linarith)]
  have hden : Real.exp B / 2 ≤ Real.cosh B := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-B)]
  refine (div_le_div₀ (Real.exp_pos A).le hnum (by positivity) hden).trans_eq ?_
  rw [div_div_eq_mul_div, mul_comm (Real.exp A) 2, mul_div_assoc, ← Real.exp_sub]
  congr 2; dsimp [A, B]; ring

/-- For the infinite-height profile `verticalInfSol a d₀ c₀` (where `2 Λ(c(∞)) = 0`), the exact
two-sided exponential depletion bounds `exp(-(z - zStar)) ≤ c_∞(z) ≤ exp(-(z - zStar) / √3)` hold
for every `z ≥ zStar` whenever `c_∞(zStar) = 1` with `zStar ≥ 0`. -/
theorem verticalInfSol_exp_bounds_of_monodHeight_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {zStar z : ℝ} (hzS_nn : 0 ≤ zStar) (hczS : verticalInfSol a d₀ c₀ zStar = 1) (hz : zStar ≤ z) :
    Real.exp (-(z - zStar)) ≤ verticalInfSol a d₀ c₀ z ∧
      verticalInfSol a d₀ c₀ z ≤ Real.exp (-(z - zStar) / Real.sqrt 3) := by
  have hcont_mul : ∀ k : ℝ, ContinuousOn (fun t ↦ verticalInfSol a d₀ c₀ t * Real.exp (k * t))
      (Ici zStar) := fun k ↦ ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mono
    fun _ hs ↦ hzS_nn.trans hs).mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn
  have hhd_mul : ∀ k : ℝ, ∀ s ∈ Ioi zStar, HasDerivAt (fun t ↦ verticalInfSol a d₀ c₀ t *
      Real.exp (k * t)) ((-Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ s)) +
      k * verticalInfSol a d₀ c₀ s) * Real.exp (k * s)) s := fun k s hs ↦
    ((hasDerivAt_verticalInfSol_colony ha hd₀ hc₀ (hzS_nn.trans_lt hs)).mul
      (by simpa [mul_comm, one_mul] using ((hasDerivAt_id' s).const_mul k).exp)).congr_deriv
      (by ring)
  have h1 := monotoneOn_Ici (hcont_mul 1) (hhd_mul 1) (fun s hs ↦ by
    have hpos := (verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hs.out])).1
    have := (Real.sqrt_le_sqrt (show 2 * monodPotential (verticalInfSol a d₀ c₀ s) ≤
      (verticalInfSol a d₀ c₀ s) ^ 2 by linarith [monodPotential_le_sq_div_two hpos.le])).trans
      (Real.sqrt_sq hpos.le).le
    exact mul_nonneg (by linarith) (Real.exp_pos _).le) le_rfl hz hz
  have h2 := antitoneOn_Ici (hcont_mul (1 / Real.sqrt 3)) (hhd_mul (1 / Real.sqrt 3)) (fun s hs ↦ by
    have hpos := (verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hs.out])).1
    have hP := sq_div_six_le_monodPotential hpos.le (by
      simpa only [hczS] using (strictAntiOn_verticalInfSol_colony ha hd₀ hc₀).antitoneOn hzS_nn
        (hzS_nn.trans hs.out.le) hs.out.le)
    have hsq : 1 / Real.sqrt 3 * verticalInfSol a d₀ c₀ s ≤
        Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ s)) :=
      (Real.sqrt_sq (mul_nonneg (by positivity) hpos.le)).symm.le.trans (Real.sqrt_le_sqrt (by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) le_rfl hz hz
  dsimp only at h1 h2; rw [hczS, one_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
    rwa [← Real.exp_add, mul_assoc, ← Real.exp_add, show 1 * zStar + -z = -(z - zStar) by ring,
      show 1 * z + -z = 0 by ring, Real.exp_zero, mul_one] at this
  · have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / Real.sqrt 3 * z))).le
    rwa [← Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      show 1 / Real.sqrt 3 * zStar + -(1 / Real.sqrt 3 * z) = -(z - zStar) / Real.sqrt 3
        by ring] at this

/-- Universal failure of the unguarded finite-height upper exponential bound
`c(z) ≤ exp(-(z - zStar) / √3)` at `z = h` whenever `2 / 3 < c(h) < 1 ≤ c(0)`. -/
theorem verticalSteadySol_gt_exp_div_sqrt_three_of_two_thirds_lt (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) (hlow : 2 / 3 < verticalSteadySol a d₀ c₀ h h)
    (hch : verticalSteadySol a d₀ c₀ h h < 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    Real.exp (-(h - verticalMonodHeight a d₀ c₀ h) / Real.sqrt 3) <
      verticalSteadySol a d₀ c₀ h h := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch.le hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch.le hc0
  have hch_pos : 0 < verticalSteadySol a d₀ c₀ h h := by linarith
  have hdrop := (verticalSteadySol_drop_bounds ha hd₀ hc₀ hh hzS.1 hzS.2 (M := 1 / 2)).1
    fun s hs ↦ by
      have hle1 : verticalSteadySol a d₀ c₀ h s ≤ 1 := by
        simpa only [hczS] using (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
          hzS ⟨hzS.1.trans hs.1, hs.2⟩ hs.1
      rw [← monodRate_one]
      exact monotoneOn_monodRate
        (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hzS.1, hs.1], hs.2⟩).le)
        (mem_Ici.mpr zero_le_one) hle1
  rw [hczS] at hdrop
  have hdist_ge : 2 * Real.sqrt (1 - verticalSteadySol a d₀ c₀ h h) ≤
      h - verticalMonodHeight a d₀ c₀ h := by
    have : (2 * Real.sqrt (1 - verticalSteadySol a d₀ c₀ h h)) ^ 2 ≤
        (h - verticalMonodHeight a d₀ c₀ h) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    nlinarith [sub_nonneg.mpr hzS.2, Real.sqrt_nonneg (1 - verticalSteadySol a d₀ c₀ h h)]
  have hlog_bound : -Real.log (verticalSteadySol a d₀ c₀ h h) <
      (3 / 2) * (1 - verticalSteadySol a d₀ c₀ h h) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hch_pos)
    rw [Real.log_inv, show (verticalSteadySol a d₀ c₀ h h)⁻¹ - 1 =
      (1 - verticalSteadySol a d₀ c₀ h h) / verticalSteadySol a d₀ c₀ h h by
        field_simp [hch_pos.ne']] at h1
    have : (1 - verticalSteadySol a d₀ c₀ h h) / verticalSteadySol a d₀ c₀ h h <
        (3 / 2) * (1 - verticalSteadySol a d₀ c₀ h h) := by rw [div_lt_iff₀ hch_pos]; nlinarith
    linarith
  have hsq_lt : (3 / 2) * (1 - verticalSteadySol a d₀ c₀ h h) <
      2 * Real.sqrt (1 - verticalSteadySol a d₀ c₀ h h) / Real.sqrt 3 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : ((3 / 2) * (1 - verticalSteadySol a d₀ c₀ h h) * Real.sqrt 3) ^ 2 <
        (2 * Real.sqrt (1 - verticalSteadySol a d₀ c₀ h h)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - verticalSteadySol a d₀ c₀ h h)]
  rw [← Real.exp_log hch_pos, neg_div]
  exact Real.exp_lt_exp.mpr
    (by linarith [div_le_div_of_nonneg_right hdist_ge (Real.sqrt_nonneg (3 : ℝ))])

/-- Concrete counterexample showing that the finite-height upper exponential depletion bound
`c(z) ≤ exp(-(z - zStar) / √3)` fails at `a = 1`, `d₀ = 10`, `c₀ = 5 / 4`, `h = 11 / 10`, `z = h`,
while all hypotheses `c(h) ≤ 1 ≤ c(0)` hold. -/
theorem exists_verticalSteadySol_gt_exp_div_sqrt_three :
    ∃ a d₀ c₀ h : ℝ, 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h ∧
      verticalSteadySol a d₀ c₀ h h ≤ 1 ∧ 1 ≤ verticalSteadySol a d₀ c₀ h 0 ∧
      Real.exp (-(h - verticalMonodHeight a d₀ c₀ h) / Real.sqrt 3) <
        verticalSteadySol a d₀ c₀ h h := by
  let a : ℝ := 1; let d₀ : ℝ := 10; let c₀ : ℝ := 5 / 4; let h : ℝ := 11 / 10
  have ha : 0 < a := (by norm_num [a]); have hd₀ : 0 < d₀ := (by norm_num [d₀])
  have hc₀ : 0 < c₀ := (by norm_num [c₀]); have hh : 0 < h := (by norm_num [h])
  have hμ_ge : (21 / 20 : ℝ) ≤ verticalLimZero a d₀ c₀ := by
    by_contra hlt; push Not at hlt
    have hμ := verticalLimZero_mem_Ioo ha hd₀ hc₀
    have hP_le := (monodPotential_le_self hμ.1.le).trans hlt.le
    have : (d₀ / a) ^ 2 * (c₀ - verticalLimZero a d₀ c₀) ^ 2 > 4 := by dsimp [a, d₀, c₀]; nlinarith
    linarith [verticalLimZero_sq_eq ha hd₀ hc₀]
  have hc0_gt : (21 / 20 : ℝ) < verticalSteadySol a d₀ c₀ h 0 := by
    have hgt := verticalInfSol_lt_verticalSteadySol ha hd₀ hc₀ hh ⟨by linarith, hh.le⟩
    rw [verticalInfSol_at_zero ha hd₀ hc₀] at hgt; linarith
  have hch_lt : verticalSteadySol a d₀ c₀ h h < 1 := by
    by_contra hge; push Not at hge
    have hdrop := (verticalSteadySol_drop_bounds ha hd₀ hc₀ hh le_rfl hh.le (M := 1 / 2)).2
      fun s hs ↦ by
        have hge1 := hge.trans ((strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
          hs ⟨hh.le, le_rfl⟩ hs.2)
        rw [← monodRate_one]
        exact monotoneOn_monodRate (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) hge1
    have hc0_lt := (verticalSteadySol_bounds ha hd₀ hc₀ hh).2.2
    dsimp [c₀, h] at hc0_lt hdrop; linarith
  have hch_gt : (2 / 3 : ℝ) < verticalSteadySol a d₀ c₀ h h := by
    have hdrop := (verticalSteadySol_drop_bounds ha hd₀ hc₀ hh le_rfl hh.le (M := 5 / 9)).1
      fun s hs ↦ by
        rw [← show monodRate c₀ = 5 / 9 by rw [monodRate_def]; norm_num [c₀]]
        exact monotoneOn_monodRate
          (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2⟩).le)
          (mem_Ici.mpr hc₀.le) (verticalSteadySol_le_c₀ ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2⟩)
    dsimp [h] at hdrop; linarith
  exact ⟨a, d₀, c₀, h, ha, hd₀, hc₀, hh, hch_lt.le, by linarith,
    verticalSteadySol_gt_exp_div_sqrt_three_of_two_thirds_lt ha hd₀ hc₀ hh hch_gt hch_lt
      (by linarith)⟩

/-! ### Flux-energy function `ξ(q)`, quadrature, and Section 3.3 flux-bound discrepancy -/

/-- Flux-energy function `ξ(q) = q^2 + 2 * (monodPotential 1 - monodPotential (c₀ + q / (d₀ / a)))`
evaluating `[c'(zStar)]^2` in terms of the interface flux `q = c'(0^+)`. -/
def verticalFluxXi (a d₀ c₀ q : ℝ) : ℝ :=
  q ^ 2 + 2 * (monodPotential 1 - monodPotential (c₀ + q / (d₀ / a)))

/-- Unfolds `verticalFluxXi`. -/
theorem verticalFluxXi_def (a d₀ c₀ q : ℝ) :
    verticalFluxXi a d₀ c₀ q =
      q ^ 2 + 2 * (monodPotential 1 - monodPotential (c₀ + q / (d₀ / a))) := by rfl

/-- First-integral evaluation `[c'(zStar)]^2 = verticalFluxXi a d₀ c₀ (c'(0^+))`. -/
theorem sq_derivWithin_verticalMonodHeight (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) (verticalMonodHeight a d₀ c₀ h)) ^ 2 =
      verticalFluxXi a d₀ c₀ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0
  have hsq0 := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨le_rfl, hh.le⟩
  have hsqz := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh hzS
  have hc0_eq : verticalSteadySol a d₀ c₀ h 0 =
      c₀ + derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 / (d₀ / a) := by
    rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh,
      mul_div_cancel_left₀ _ (div_pos hd₀ ha).ne']; ring
  rw [verticalFluxXi_def, ← hc0_eq, hczS] at *; linarith

/-- Nonnegativity `0 ≤ verticalFluxXi a d₀ c₀ (c'(0^+))` whenever `c(h) ≤ 1 ≤ c(0)`. -/
theorem verticalFluxXi_nonneg_at_flux (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    0 ≤ verticalFluxXi a d₀ c₀ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) := by
  rw [← sq_derivWithin_verticalMonodHeight ha hd₀ hc₀ hh hch hc0]; exact sq_nonneg _

private lemma continuousOn_verticalFluxXi (ha : 0 < a) (hd₀ : 0 < d₀) :
    ContinuousOn (verticalFluxXi a d₀ c₀) (Icc (-(d₀ / a) * c₀) 0) := by
  have hκ : 0 < d₀ / a := div_pos hd₀ ha
  refine (continuousOn_id.pow 2).add (continuousOn_const.mul (continuousOn_const.sub
    (contDiffOn_monodPotential.continuousOn.comp
      (continuousOn_const.add (continuousOn_id.div_const (d₀ / a))) fun q hq ↦ ?_)))
  have hdiv := div_le_div_of_nonneg_right (show -(c₀ * (d₀ / a)) ≤ q by linarith [hq.1]) hκ.le
  rw [neg_div, mul_div_cancel_right₀ c₀ hκ.ne'] at hdiv; exact mem_Ioi.mpr (by linarith)

/-- Strict decrease of `q ↦ verticalFluxXi a d₀ c₀ q` on `[-(d₀ / a) * c₀, 0]`. -/
theorem strictAntiOn_verticalFluxXi (ha : 0 < a) (hd₀ : 0 < d₀) :
    StrictAntiOn (verticalFluxXi a d₀ c₀) (Icc (-(d₀ / a) * c₀) 0) := by
  have hκ : 0 < d₀ / a := div_pos hd₀ ha
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_verticalFluxXi ha hd₀) fun q hq ↦
    ?_
  rw [interior_Icc] at hq
  have harg_pos : 0 < c₀ + q / (d₀ / a) := by
    have hdiv := div_lt_div_of_pos_right (show -(c₀ * (d₀ / a)) < q by linarith [hq.1]) hκ
    rw [neg_div, mul_div_cancel_right₀ c₀ hκ.ne'] at hdiv; linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
  have hlin : HasDerivAt (fun s : ℝ ↦ c₀ + s / (d₀ / a)) (1 / (d₀ / a)) q := by
    simpa using ((hasDerivAt_id' q).div_const (d₀ / a)).const_add c₀
  have hd : HasDerivAt (verticalFluxXi a d₀ c₀)
      (2 * q - 2 * monodRate (c₀ + q / (d₀ / a)) / (d₀ / a)) q :=
    (h1.add (((hasDerivAt_const q (monodPotential 1)).sub
      ((hasDerivAt_monodPotential (by linarith)).comp q hlin)).const_mul 2)).congr_deriv (by ring)
  rw [hd.deriv]; have hr_pos := monodRate_pos harg_pos
  have : 0 < 2 * monodRate (c₀ + q / (d₀ / a)) / (d₀ / a) := by positivity
  linarith [hq.2]

private lemma exists_verticalFluxZero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) :
    ∃ qh ∈ Ioo ((d₀ / a) * (1 - c₀)) 0, verticalFluxXi a d₀ c₀ qh = 0 := by
  have hκ : 0 < d₀ / a := div_pos hd₀ ha
  set q₀ := (d₀ / a) * (1 - c₀)
  have hq₀_neg : q₀ < 0 := mul_neg_of_pos_of_neg hκ (by linarith)
  have hcont : ContinuousOn (verticalFluxXi a d₀ c₀) (Icc q₀ 0) :=
    (continuousOn_verticalFluxXi (c₀ := c₀) ha hd₀).mono
      (Icc_subset_Icc_left (by nlinarith [show q₀ = (d₀ / a) * (1 - c₀) from rfl]))
  have hξq₀ : 0 < verticalFluxXi a d₀ c₀ q₀ := by
    rw [verticalFluxXi_def, show c₀ + q₀ / (d₀ / a) = 1 by
      dsimp [q₀]; rw [mul_div_cancel_left₀ _ hκ.ne']; ring, sub_self, mul_zero, add_zero]
    exact sq_pos_of_ne_zero hq₀_neg.ne
  have hξ0 : verticalFluxXi a d₀ c₀ 0 < 0 := by
    rw [verticalFluxXi_def, zero_pow two_ne_zero, zero_div, add_zero, zero_add]
    linarith [strictMonoOn_monodPotential_Ici (mem_Ici.mpr zero_le_one)
      (mem_Ici.mpr (by linarith)) hc₀]
  obtain ⟨qh, hqh_mem, hqh_eq⟩ := intermediate_value_Icc' hq₀_neg.le hcont ⟨hξ0.le, hξq₀.le⟩
  exact ⟨qh, ⟨lt_of_le_of_ne hqh_mem.1 fun h ↦ by rw [← h] at hqh_eq; linarith,
    lt_of_le_of_ne hqh_mem.2 fun h ↦ by rw [h] at hqh_eq; linarith⟩, hqh_eq⟩

/-- Unique zero `q_h ∈ ((d₀ / a) * (1 - c₀), 0)` of `verticalFluxXi a d₀ c₀` for `1 < c₀`
(corresponding to the flux when `c(h) = 1`, i.e., `zStar = h`). -/
def verticalFluxZero (a d₀ c₀ : ℝ) : ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 1 < c₀ then
    (exists_verticalFluxZero hcond.1 hcond.2.1 hcond.2.2).choose else 0

/-- Membership `verticalFluxZero a d₀ c₀ ∈ ((d₀ / a) * (1 - c₀), 0)` for `1 < c₀`. -/
theorem verticalFluxZero_mem_Ioo (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) :
    verticalFluxZero a d₀ c₀ ∈ Ioo ((d₀ / a) * (1 - c₀)) 0 := by
  rw [verticalFluxZero, dite_eq_left ⟨ha, hd₀, hc₀⟩]
  exact (exists_verticalFluxZero ha hd₀ hc₀).choose_spec.1

/-- Defining equation `verticalFluxXi a d₀ c₀ (verticalFluxZero a d₀ c₀) = 0`. -/
theorem verticalFluxXi_verticalFluxZero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) :
    verticalFluxXi a d₀ c₀ (verticalFluxZero a d₀ c₀) = 0 := by
  rw [verticalFluxZero, dite_eq_left ⟨ha, hd₀, hc₀⟩]
  exact (exists_verticalFluxZero ha hd₀ hc₀).choose_spec.2

/-- Uniqueness of `verticalFluxZero a d₀ c₀` on `[-(d₀ / a) * c₀, 0]`. -/
theorem verticalFluxZero_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) {q : ℝ}
    (hq : q ∈ Icc (-(d₀ / a) * c₀) 0) (hξ : verticalFluxXi a d₀ c₀ q = 0) :
    q = verticalFluxZero a d₀ c₀ := by
  have hmem := verticalFluxZero_mem_Ioo ha hd₀ hc₀
  exact (strictAntiOn_verticalFluxXi ha hd₀).injOn hq ⟨by nlinarith [hmem.1, div_pos hd₀ ha],
    hmem.2.le⟩ (hξ.trans (verticalFluxXi_verticalFluxZero ha hd₀ hc₀).symm)

/-- Ordering of the flux thresholds and membership `c'(0^+) ∈ [q₀, q_h]` whenever
`c(h) ≤ 1 ≤ c(0)`. -/
theorem verticalFlux_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    -(d₀ / a) * c₀ < (d₀ / a) * (1 - c₀) ∧ (d₀ / a) * (1 - c₀) < verticalFluxZero a d₀ c₀ ∧
      verticalFluxZero a d₀ c₀ < 0 ∧ derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 ∈
        Icc ((d₀ / a) * (1 - c₀)) (verticalFluxZero a d₀ c₀) := by
  have hb := verticalSteadySol_bounds ha hd₀ hc₀ hh; have hc₀_gt1 : 1 < c₀ := hc0.trans_lt hb.2.2
  have hκ : 0 < d₀ / a := div_pos hd₀ ha; have hqh := verticalFluxZero_mem_Ioo ha hd₀ hc₀_gt1
  have hq_eq := derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh
  refine ⟨by nlinarith, hqh.1, hqh.2, ⟨by rw [hq_eq]; nlinarith, ?_⟩⟩
  by_contra hgt; push Not at hgt
  have hlt := strictAntiOn_verticalFluxXi (c₀ := c₀) ha hd₀ ⟨by nlinarith [hqh.1], hqh.2.le⟩
    ⟨by rw [hq_eq]; nlinarith [hb.1, hb.2.1], by rw [hq_eq]; nlinarith [hb.2.2]⟩ hgt
  rw [verticalFluxXi_verticalFluxZero ha hd₀ hc₀_gt1] at hlt
  linarith [verticalFluxXi_nonneg_at_flux ha hd₀ hc₀ hh hch hc0]

/-- Sharp two-sided flux bounds on the Monod threshold height `zStar` in terms of `q = c'(0^+)`
and `ξ(q) = verticalFluxXi a d₀ c₀ q`:
`(-q - √ξ(q)) / monodRate (c₀ + q / (d₀ / a)) ≤ zStar ≤ -2 * (q + √ξ(q))`. -/
theorem verticalMonodHeight_flux_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    let q := derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0
    let ξ := verticalFluxXi a d₀ c₀ q
    (-q - Real.sqrt ξ) / monodRate (c₀ + q / (d₀ / a)) ≤ verticalMonodHeight a d₀ c₀ h ∧
      verticalMonodHeight a d₀ c₀ h ≤ -2 * (q + Real.sqrt ξ) := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch hc0
  have hc0_eq : verticalSteadySol a d₀ c₀ h 0 =
      c₀ + derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 / (d₀ / a) := by
    rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh,
      mul_div_cancel_left₀ _ (div_pos hd₀ ha).ne']; ring
  have hdzS : derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) (verticalMonodHeight a d₀ c₀ h) =
      -Real.sqrt (verticalFluxXi a d₀ c₀ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0)) :=
    by have := congrArg Real.sqrt (sq_derivWithin_verticalMonodHeight ha hd₀ hc₀ hh hch hc0)
       rw [Real.sqrt_sq_eq_abs,
         abs_of_nonpos (derivWithin_verticalSteadySol_nonpos ha hd₀ hc₀ hh hzS)] at this; linarith
  have hint := integral_monodRate_on_subinterval ha hd₀ hc₀ hh le_rfl hzS.1 hzS.2
  rw [hdzS] at hint
  have hψ := ((monodRate_comp_colony_continuousOn ha hd₀ hc₀ hh le_rfl hzS.2).mono
    (by rw [uIcc_of_le hzS.1])).intervalIntegrable (μ := MeasureTheory.volume)
  have hlower := intervalIntegral.integral_mono_on hzS.1
    (intervalIntegrable_const (c := (1 / 2 : ℝ))) hψ fun s hs ↦ by
      have hge1 : 1 ≤ verticalSteadySol a d₀ c₀ h s := by
        simpa only [hczS] using (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
          ⟨hs.1, hs.2.trans hzS.2⟩ hzS hs.2
      rw [← monodRate_one]
      exact monotoneOn_monodRate (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) hge1
  have hupper := intervalIntegral.integral_mono_on hzS.1 hψ
    (intervalIntegrable_const (c := monodRate (verticalSteadySol a d₀ c₀ h 0))) fun s hs ↦
      monotoneOn_monodRate (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hh
        ⟨by linarith [hs.1], hs.2.trans hzS.2⟩).le) (mem_Ici.mpr (by linarith))
        ((strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
          ⟨le_rfl, hh.le⟩ ⟨hs.1, hs.2.trans hzS.2⟩ hs.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint] at hlower hupper
  have hrate_pos : 0 < monodRate
      (c₀ + derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 / (d₀ / a)) := by
    rw [← hc0_eq]; exact monodRate_pos (by linarith)
  dsimp only; exact ⟨(div_le_iff₀ hrate_pos).mpr (by rw [← hc0_eq]; linarith), by linarith⟩

/-- Exact quadrature representation of the Monod threshold height `zStar` for `c(h) < 1 ≤ c(0)`:
`zStar = ∫ u in 1..(c₀ + q / (d₀ / a)), 1 / √(ξ(q) + 2 * (Λ(u) - Λ(1)))`. -/
theorem verticalMonodHeight_eq_integral (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h < 1) (hc0 : 1 ≤ verticalSteadySol a d₀ c₀ h 0) :
    let q := derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0
    verticalMonodHeight a d₀ c₀ h =
      ∫ u in (1 : ℝ)..(c₀ + q / (d₀ / a)),
        1 / Real.sqrt (verticalFluxXi a d₀ c₀ q + 2 * (monodPotential u - monodPotential 1)) := by
  have hzS := verticalMonodHeight_mem_Icc ha hd₀ hc₀ hh hch.le hc0
  have hczS := verticalSteadySol_verticalMonodHeight ha hd₀ hc₀ hh hch.le hc0
  have hzS_lt : verticalMonodHeight a d₀ c₀ h < h :=
    lt_of_le_of_ne hzS.2 fun heq ↦ by rw [heq] at hczS; linarith
  have hc0_eq : verticalSteadySol a d₀ c₀ h 0 =
      c₀ + derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 / (d₀ / a) := by
    rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh,
      mul_div_cancel_left₀ _ (div_pos hd₀ ha).ne']; ring
  have hξ_pos : 0 < verticalFluxXi a d₀ c₀
      (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) := by
    rw [← sq_derivWithin_verticalMonodHeight ha hd₀ hc₀ hh hch.le hc0]
    exact sq_pos_of_ne_zero (derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh ⟨hzS.1, hzS_lt⟩).ne
  let f : ℝ → ℝ := fun u ↦ 1 / Real.sqrt
    (verticalFluxXi a d₀ c₀ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) +
      2 * (monodPotential u - monodPotential 1))
  have hf_cont : ContinuousOn f (Icc 1 (verticalSteadySol a d₀ c₀ h 0)) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add (continuousOn_const.mul ((contDiffOn_monodPotential.continuousOn.mono
        fun _ hs ↦ mem_Ioi.mpr (by linarith [hs.1])).sub continuousOn_const)))) fun u hu ↦ by
      have := strictMonoOn_monodPotential_Ici.monotoneOn (mem_Ici.mpr zero_le_one)
        (mem_Ici.mpr (by linarith [hu.1])) hu.1
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsub_img : verticalSteadySol a d₀ c₀ h '' uIcc 0 (verticalMonodHeight a d₀ c₀ h) ⊆
      Icc 1 (verticalSteadySol a d₀ c₀ h 0) := by
    rintro _ ⟨s, hs, rfl⟩; rw [uIcc_of_le hzS.1] at hs
    have hanti := (strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
    exact ⟨by simpa only [hczS] using hanti ⟨hs.1, hs.2.trans hzS.2⟩ hzS hs.2,
      hanti ⟨le_rfl, hh.le⟩ ⟨hs.1, hs.2.trans hzS.2⟩ hs.1⟩
  have hsub_eq := intervalIntegral.integral_comp_mul_deriv'' (a := 0)
    (b := verticalMonodHeight a d₀ c₀ h) (f := verticalSteadySol a d₀ c₀ h)
    (f' := derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h)) (g := f)
    ((verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn.mono
      (by rw [uIcc_of_le hzS.1]; exact Icc_subset_Icc_right hzS.2))
    (fun s hs ↦ by rw [min_eq_left hzS.1, max_eq_right hzS.1] at hs
                   exact (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh
                     ⟨hs.1, hs.2.trans_le hzS.2⟩).hasDerivWithinAt)
    ((derivWithin_colony_contDiffOn ha hd₀ hc₀ hh).continuousOn.mono
      (by rw [uIcc_of_le hzS.1]; exact Icc_subset_Icc_right hzS.2)) (hf_cont.mono hsub_img)
  have hcongr : (∫ s in (0 : ℝ)..(verticalMonodHeight a d₀ c₀ h),
      (f ∘ verticalSteadySol a d₀ c₀ h) s * derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s) =
      ∫ _ in (0 : ℝ)..(verticalMonodHeight a d₀ c₀ h), (-1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hzS.1] at hs
      have hsq_s := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh ⟨hs.1, hs.2.trans hzS.2⟩
      have hsq_z := sq_derivWithin_verticalSteadySol ha hd₀ hc₀ hh hzS
      have hsq_ξ := sq_derivWithin_verticalMonodHeight ha hd₀ hc₀ hh hch.le hc0
      have hrad : verticalFluxXi a d₀ c₀ (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0) +
          2 * (monodPotential (verticalSteadySol a d₀ c₀ h s) - monodPotential 1) =
          (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s) ^ 2 := by
        rw [hczS] at hsq_z; linarith
      have hneg := derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh ⟨hs.1, hs.2.trans_lt hzS_lt⟩
      dsimp only [Function.comp_apply, f]
      rw [hrad, Real.sqrt_sq_eq_abs, abs_of_neg hneg]; field_simp [hneg.ne]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hczS,
    intervalIntegral.integral_symm (1 : ℝ) (verticalSteadySol a d₀ c₀ h 0), hc0_eq] at hsub_eq
  dsimp only; linarith

/-- Strict disproof of the paper's unguarded closed-form formula `zStar = -2 (q₀ + √ξ(q))`:
whenever `c(h) ≤ 1 < c(0)`, the true Monod threshold height is strictly smaller than
`-2 * ((d₀ / a) * (1 - c₀) + √(verticalFluxXi a d₀ c₀ (c'(0^+))))`. -/
theorem verticalMonodHeight_lt_paper_rhs (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    (hch : verticalSteadySol a d₀ c₀ h h ≤ 1) (hc0 : 1 < verticalSteadySol a d₀ c₀ h 0) :
    let q := derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0
    let q₀ := (d₀ / a) * (1 - c₀)
    verticalMonodHeight a d₀ c₀ h < -2 * (q₀ + Real.sqrt (verticalFluxXi a d₀ c₀ q)) := by
  have hub := (verticalMonodHeight_flux_bounds ha hd₀ hc₀ hh hch hc0.le).2
  have hq := derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh
  dsimp only at hub ⊢; rw [hq] at hub ⊢; nlinarith [div_pos hd₀ ha]

/-- Concrete compiling counterexample to the paper's closed-form formula `zStar = -2 (q₀ + √ξ(q))`
satisfying all standing hypotheses `0 < a, d₀, c₀, h` and `c(h) ≤ 1 ≤ c(0)`. -/
theorem exists_verticalMonodHeight_ne_paper_rhs :
    ∃ a d₀ c₀ h : ℝ, 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h ∧
      verticalSteadySol a d₀ c₀ h h ≤ 1 ∧ 1 ≤ verticalSteadySol a d₀ c₀ h 0 ∧
      verticalMonodHeight a d₀ c₀ h ≠ -2 * ((d₀ / a) * (1 - c₀) +
        Real.sqrt (verticalFluxXi a d₀ c₀
          (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0))) := by
  let a : ℝ := 1; let d₀ : ℝ := 2; let c₀ : ℝ := 2
  have ha : 0 < a := by norm_num [a]
  have hd₀ : 0 < d₀ := by norm_num [d₀]
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hμ_gt : 1 < verticalLimZero a d₀ c₀ := by
    by_contra hle; push Not at hle
    have hP_le := (monodPotential_le_self (verticalLimZero_mem_Ioo ha hd₀ hc₀).1.le).trans hle
    have : 4 ≤ (d₀ / a) ^ 2 * (c₀ - verticalLimZero a d₀ c₀) ^ 2 := by dsimp [a, d₀, c₀]; nlinarith
    linarith [verticalLimZero_sq_eq ha hd₀ hc₀]
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    ((tendsto_verticalSteadySol_at_height_atTop ha hd₀ hc₀).eventually (Iio_mem_nhds zero_lt_one))
  let h : ℝ := max H 1; have hh : 0 < h := by positivity
  have hch : verticalSteadySol a d₀ c₀ h h < 1 := hH h (le_max_left H 1)
  have hc0 : 1 < verticalSteadySol a d₀ c₀ h 0 := by
    have hgt := verticalInfSol_lt_verticalSteadySol ha hd₀ hc₀ hh ⟨by linarith, hh.le⟩
    rw [verticalInfSol_at_zero ha hd₀ hc₀] at hgt; linarith
  exact ⟨a, d₀, c₀, h, ha, hd₀, hc₀, hh, hch.le, hc0.le,
    (verticalMonodHeight_lt_paper_rhs ha hd₀ hc₀ hh hch.le hc0).ne⟩

end MonodDepletion

/-! ### Part 2: Exponential decay of `c_{a, ∞}` and convergence of `c_{a, h}` and level sets -/

section ExponentialDecay

variable {a d₀ c₀ h ν : ℝ}

/-- Exponential decay rate `γ(c₀) = √(2 * monodPotential c₀) / c₀ > 0`. -/
def verticalDecayRate (c₀ : ℝ) : ℝ := Real.sqrt (2 * monodPotential c₀) / c₀

/-- Prefactor `C₁(c₀) = 4 * c₀ / verticalDecayRate c₀ > 0` for uniform exponential convergence. -/
def verticalDecayConst (c₀ : ℝ) : ℝ := 4 * c₀ / verticalDecayRate c₀

/-- Positivity `0 < verticalDecayRate c₀` for `0 < c₀`. -/
theorem verticalDecayRate_pos (hc₀ : 0 < c₀) : 0 < verticalDecayRate c₀ :=
  div_pos (Real.sqrt_pos.mpr (by linarith [(monodPotential_pos_iff (by linarith)).mpr hc₀.ne'])) hc₀

/-- Positivity `0 < verticalDecayConst c₀` for `0 < c₀`. -/
theorem verticalDecayConst_pos (hc₀ : 0 < c₀) : 0 < verticalDecayConst c₀ :=
  div_pos (by linarith) (verticalDecayRate_pos hc₀)

/-- Derivative-concentration bound `|deriv (verticalInfSol a d₀ c₀) z| ≤ verticalInfSol a d₀ c₀ z`
for all `z > 0`. -/
theorem abs_deriv_verticalInfSol_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z : ℝ}
    (hz : 0 < z) : |deriv (verticalInfSol a d₀ c₀) z| ≤ verticalInfSol a d₀ c₀ z := by
  have hpos := (verticalInfSol_bounds ha hd₀ hc₀ (z := z) (by linarith)).1
  rw [deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hz, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (by linarith [monodPotential_le_sq_div_two hpos.le])).trans
    (Real.sqrt_sq hpos.le).le

/-- Exponential upper bound `verticalInfSol a d₀ c₀ z ≤ c₀ * exp(-verticalDecayRate c₀ * z)`
for all `z ≥ 0`. -/
theorem verticalInfSol_le_exp_decay (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z : ℝ}
    (hz : 0 ≤ z) : verticalInfSol a d₀ c₀ z ≤ c₀ * Real.exp (-verticalDecayRate c₀ * z) := by
  have hcont : ContinuousOn (fun t ↦ verticalInfSol a d₀ c₀ t *
      Real.exp (verticalDecayRate c₀ * t)) (Ici 0) :=
    (contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hle := antitoneOn_Ici (f' := fun s ↦ (-Real.sqrt (2 * monodPotential
      (verticalInfSol a d₀ c₀ s)) + verticalInfSol a d₀ c₀ s * verticalDecayRate c₀) *
      Real.exp (verticalDecayRate c₀ * s)) hcont (fun s hs ↦
    ((hasDerivAt_verticalInfSol_colony ha hd₀ hc₀ hs).mul (by simpa [mul_comm, one_mul] using
      ((hasDerivAt_id' s).const_mul (verticalDecayRate c₀)).exp)).congr_deriv (by ring_nf))
    (fun s hs ↦ by
      have hpos := (verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hs.out])).1
      have h0 := (strictAntiOn_verticalInfSol_colony ha hd₀ hc₀).antitoneOn le_rfl hs.out.le
        hs.out.le
      rw [verticalInfSol_at_zero ha hd₀ hc₀] at h0
      have hP_gt := div_sq_mul_sq_lt_monodPotential hpos
        (h0.trans_lt (verticalLimZero_mem_Ioo ha hd₀ hc₀).2)
      have hP_nn := monodPotential_nonneg (by linarith : (-1 : ℝ) < c₀)
      have hγ_le : verticalDecayRate c₀ * verticalInfSol a d₀ c₀ s ≤
          Real.sqrt (2 * monodPotential (verticalInfSol a d₀ c₀ s)) :=
        (Real.sqrt_sq (mul_nonneg (verticalDecayRate_pos hc₀).le hpos.le)).symm.le.trans
          (Real.sqrt_le_sqrt (by
            rw [mul_pow, verticalDecayRate, div_pow, Real.sq_sqrt (by linarith), mul_div_assoc]
            linarith))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) le_rfl hz hz
  dsimp only at hle; rw [mul_zero, Real.exp_zero, mul_one, verticalInfSol_at_zero ha hd₀ hc₀] at hle
  have hmul := mul_le_mul_of_nonneg_right (hle.trans (verticalLimZero_mem_Ioo ha hd₀ hc₀).2.le)
    (Real.exp_pos (-verticalDecayRate c₀ * z)).le
  rwa [mul_assoc, ← Real.exp_add, show verticalDecayRate c₀ * z + -verticalDecayRate c₀ * z = 0
    by ring, Real.exp_zero, mul_one] at hmul

/-- Combined exponential decay bounds `|c'_∞(z)| ≤ c_∞(z) ≤ c₀ * exp(-γ z)` for `z > 0`. -/
theorem verticalInfSol_exp_decay_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z : ℝ}
    (hz : 0 < z) : |deriv (verticalInfSol a d₀ c₀) z| ≤ verticalInfSol a d₀ c₀ z ∧
      verticalInfSol a d₀ c₀ z ≤ c₀ * Real.exp (-verticalDecayRate c₀ * z) :=
  ⟨abs_deriv_verticalInfSol_le ha hd₀ hc₀ hz, verticalInfSol_le_exp_decay ha hd₀ hc₀ hz.le⟩

private lemma sq_le_two_mul_sq_zero_add_mul_integral_sq {f f' : ℝ → ℝ} {h z : ℝ} (hz0 : 0 ≤ z)
    (hzh : z ≤ h) (hf : ContinuousOn f (Icc 0 h)) (hf' : ContinuousOn f' (Icc 0 h))
    (hhd : ∀ s ∈ Ioo 0 h, HasDerivAt f (f' s) s) :
    (f z) ^ 2 ≤ 2 * (f 0) ^ 2 + 2 * h * ∫ s in (0 : ℝ)..h, (f' s) ^ 2 := by
  have hsub : uIcc 0 z ⊆ Icc 0 h := by rw [uIcc_of_le hz0]; exact Icc_subset_Icc_right hzh
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz0
    (hf.mono (Icc_subset_Icc_right hzh)) (fun s hs ↦ hhd s ⟨hs.1, hs.2.trans_le hzh⟩)
    (hf'.mono hsub).intervalIntegrable
  have hsq_cont : ContinuousOn (fun s ↦ (f' s) ^ 2) (Icc 0 h) := hf'.pow 2
  have hcs : (∫ s in (0 : ℝ)..z, f' s) ^ 2 ≤ z * ∫ s in (0 : ℝ)..z, (f' s) ^ 2 := by
    let I := ∫ s in (0 : ℝ)..z, f' s
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..z, (z * f' s - I) ^ 2 :=
      intervalIntegral.integral_nonneg hz0 fun _ _ ↦ sq_nonneg _
    have h1 := ((hsq_cont.const_mul (z ^ 2)).mono hsub).intervalIntegrable
      (μ := MeasureTheory.volume)
    have h2 := ((hf'.const_mul (2 * z * I)).mono hsub).intervalIntegrable
      (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_congr
        (g := fun s ↦ z ^ 2 * (f' s) ^ 2 - 2 * z * I * f' s + I ^ 2) (fun _ _ ↦ by ring),
      intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hnn
    rcases hz0.eq_or_lt with rfl | hz_pos; · simp
    nlinarith [show z ^ 2 * (∫ s in (0 : ℝ)..z, (f' s) ^ 2) - 2 * z * I * I + z * I ^ 2 =
      z * (z * (∫ s in (0 : ℝ)..z, (f' s) ^ 2) - I ^ 2) by ring]
  have hsplit : (∫ s in (0 : ℝ)..z, (f' s) ^ 2) ≤ ∫ s in (0 : ℝ)..h, (f' s) ^ 2 := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hsq_cont.mono hsub).intervalIntegrable
      (hsq_cont.mono (by rw [uIcc_of_le hzh]; exact Icc_subset_Icc_left hz0)).intervalIntegrable
    linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hzh
      fun s _ ↦ sq_nonneg (f' s)]
  have h1 : (f z) ^ 2 ≤ 2 * (f 0) ^ 2 + 2 * (f z - f 0) ^ 2 := by
    nlinarith [sq_nonneg (f 0 - (f z - f 0))]
  rw [← hint] at h1
  nlinarith [mul_le_mul hzh hsplit (intervalIntegral.integral_nonneg hz0 fun _ _ ↦ sq_nonneg _)
    (hz0.trans hzh)]

private lemma mul_exp_le_const_mul_exp_half (hc₀ : 0 < c₀) (h : ℝ) :
    2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h) ≤
      verticalDecayConst c₀ * Real.exp (-verticalDecayRate c₀ * h / 2) := by
  have hγ : 0 < verticalDecayRate c₀ := verticalDecayRate_pos hc₀
  have h1 : h * Real.exp (-verticalDecayRate c₀ * h / 2) ≤ 2 / verticalDecayRate c₀ := by
    rw [show -verticalDecayRate c₀ * h / 2 = -(verticalDecayRate c₀ * h / 2) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hγ]
    linarith [Real.add_one_le_exp (verticalDecayRate c₀ * h / 2)]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-verticalDecayRate c₀ * h / 2)).le)
    (show 0 ≤ 2 * c₀ by linarith)
  have hL : 2 * c₀ * (h * Real.exp (-verticalDecayRate c₀ * h / 2) *
      Real.exp (-verticalDecayRate c₀ * h / 2)) =
      2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h) := by
    rw [mul_assoc h, ← Real.exp_add, show -verticalDecayRate c₀ * h / 2 +
      -verticalDecayRate c₀ * h / 2 = -verticalDecayRate c₀ * h by ring]; ring
  rw [hL] at hmul; rw [verticalDecayConst]
  linarith [show 2 * c₀ * (2 / verticalDecayRate c₀ * Real.exp (-verticalDecayRate c₀ * h / 2)) =
    4 * c₀ / verticalDecayRate c₀ * Real.exp (-verticalDecayRate c₀ * h / 2) by ring]

/-- Sharp uniform convergence estimate `|c_h(z) - c_∞(z)| ≤ 2 * c₀ * h * exp(-γ h)` on `[-a, h]`
for all `h > 1 / (d₀ / a)`. -/
theorem abs_verticalSteadySol_sub_verticalInfSol_le_mul_exp (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) {h : ℝ} (hh_gt : 1 / (d₀ / a) < h) {z : ℝ} (hz : z ∈ Icc (-a) h) :
    |verticalSteadySol a d₀ c₀ h z - verticalInfSol a d₀ c₀ z| ≤
      2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h) := by
  have hκ : 0 < d₀ / a := div_pos hd₀ ha
  have hh : 0 < h := (div_pos zero_lt_one hκ).trans hh_gt
  have hκh : 1 < (d₀ / a) * h := by rwa [div_lt_iff₀ hκ, mul_comm] at hh_gt
  let u : ℝ → ℝ := fun s ↦ verticalSteadySol a d₀ c₀ h s - verticalInfSol a d₀ c₀ s
  let u' : ℝ → ℝ := fun s ↦ derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) s -
    derivWithin (verticalInfSol a d₀ c₀) (Ici 0) s
  have hu_cont : ContinuousOn u (Icc 0 h) :=
    (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn.sub
      ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mono fun _ hs ↦ hs.1)
  have hcd1_inf : ContDiffOn ℝ 1 (derivWithin (verticalInfSol a d₀ c₀) (Ici 0)) (Ici 0) :=
    ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ∞)).derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hu'_cont : ContinuousOn u' (Icc 0 h) :=
    (derivWithin_colony_contDiffOn ha hd₀ hc₀ hh).continuousOn.sub
      (hcd1_inf.continuousOn.mono fun _ hs ↦ hs.1)
  have hu_hd : ∀ s ∈ Ioo 0 h, HasDerivAt u (u' s) s := fun s hs ↦ by
    have h2 := hasDerivAt_verticalInfSol_colony ha hd₀ hc₀ hs.1
    rw [← derivWithin_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hs.1.le] at h2
    exact (hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh hs).sub h2
  have hu'_hd : ∀ s ∈ Ioo 0 h, HasDerivAt u'
      (monodRate (verticalSteadySol a d₀ c₀ h s) - monodRate (verticalInfSol a d₀ c₀ s)) s :=
    fun s hs ↦ by
      have hd := ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hcd1_inf).1 s
        hs.1.le).differentiableAt (Ici_mem_nhds hs.1)).hasDerivAt
      have hev : derivWithin (verticalInfSol a d₀ c₀) (Ici 0) =ᶠ[𝓝 s]
          deriv (verticalInfSol a d₀ c₀) := eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs.1)
        fun w hw ↦ by
          rw [derivWithin_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ (mem_Ioi.mp hw).le,
            deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hw]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv2_verticalInfSol_colony ha hd₀ hc₀ hs.1] at hd
      exact (hasDerivAt_derivWithin_colony ha hd₀ hc₀ hh hs).sub hd
  have hψ_cont : ContinuousOn (fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s) -
      monodRate (verticalInfSol a d₀ c₀ s)) (Icc 0 h) :=
    (monodRate_comp_colony_continuousOn ha hd₀ hc₀ hh le_rfl le_rfl).sub
      (contDiffOn_monodRate.continuousOn.comp
        ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mono fun _ hs ↦ hs.1)
        fun s hs ↦ mem_Ioi.mpr
          (by linarith [(verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hs.1])).1]))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := h)
    (u := u) (v := u') (u' := u')
    (v' := fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s) - monodRate (verticalInfSol a d₀ c₀ s))
    (by rw [uIcc_of_le hh.le]; exact hu_cont) (by rw [uIcc_of_le hh.le]; exact hu'_cont)
    (fun s hs ↦ by rw [min_eq_left hh.le, max_eq_right hh.le] at hs; exact hu_hd s hs)
    (fun s hs ↦ by rw [min_eq_left hh.le, max_eq_right hh.le] at hs; exact hu'_hd s hs)
    (hu'_cont.mono (by rw [uIcc_of_le hh.le])).intervalIntegrable
    (hψ_cont.mono (by rw [uIcc_of_le hh.le])).intervalIntegrable
  have hu'0 : u' 0 = (d₀ / a) * u 0 := by
    dsimp [u', u]; rw [derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh,
      derivWithin_verticalInfSol_colony_zero ha hd₀ hc₀, verticalInfSol_at_zero ha hd₀ hc₀]; ring
  have hu'h : u' h = -deriv (verticalInfSol a d₀ c₀) h := by
    dsimp [u']; rw [derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh, zero_sub,
      derivWithin_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hh.le,
      deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hh]
  have hnonneg_A : 0 ≤ ∫ s in (0 : ℝ)..h, u s *
      (monodRate (verticalSteadySol a d₀ c₀ h s) - monodRate (verticalInfSol a d₀ c₀ s)) :=
    intervalIntegral.integral_nonneg hh.le fun s hs ↦ by
      have hcs_pos := verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hs.1], hs.2⟩
      have hci_pos := (verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hs.1])).1
      rw [monodRate_sub_monodRate (by linarith) (by linarith)]
      dsimp [u]; rw [mul_div_assoc', ← sq]; exact div_nonneg (sq_nonneg _) (by positivity)
  have henergy : (d₀ / a) * (u 0) ^ 2 + ∫ s in (0 : ℝ)..h, (u' s) ^ 2 ≤
      c₀ * Real.exp (-verticalDecayRate c₀ * h) * |u h| := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (u' s) ^ 2) (fun _ _ ↦ (sq _).symm),
      hu'0, hu'h] at hibp
    have hdec := verticalInfSol_exp_decay_bounds ha hd₀ hc₀ hh
    have hbh : -deriv (verticalInfSol a d₀ c₀) h * u h ≤
        c₀ * Real.exp (-verticalDecayRate c₀ * h) * |u h| := (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_right (hdec.1.trans hdec.2) (abs_nonneg _))
    linarith [show u 0 * (d₀ / a * u 0) = (d₀ / a) * (u 0) ^ 2 by ring,
      show u h * -deriv (verticalInfSol a d₀ c₀) h =
        -deriv (verticalInfSol a d₀ c₀) h * u h by ring]
  have hftc_h := sq_le_two_mul_sq_zero_add_mul_integral_sq hh.le le_rfl hu_cont hu'_cont hu_hd
  have hexp2 : Real.exp (-verticalDecayRate c₀ * h) ^ 2 =
      Real.exp (-2 * verticalDecayRate c₀ * h) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hstep : (d₀ / a) * (u 0) ^ 2 + ∫ s in (0 : ℝ)..h, (u' s) ^ 2 ≤
      2 * c₀ ^ 2 * h * Real.exp (-2 * verticalDecayRate c₀ * h) := by
    have := sq_nonneg (2 * h * c₀ * Real.exp (-verticalDecayRate c₀ * h) - |u h|)
    rw [sub_sq, sq_abs] at this
    have h4m := mul_le_mul_of_nonneg_left henergy (show 0 ≤ 4 * h by positivity)
    have hmul_sq : (2 * h * c₀ * Real.exp (-verticalDecayRate c₀ * h)) ^ 2 =
        4 * h ^ 2 * c₀ ^ 2 * Real.exp (-2 * verticalDecayRate c₀ * h) := by
      rw [mul_pow, mul_pow, mul_pow, hexp2]; ring
    nlinarith [sq_nonneg (u 0)]
  have hcol_bound : ∀ w ∈ Icc 0 h, |u w| ≤ 2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h) :=
    fun w hw ↦ by
      have hftc_w := sq_le_two_mul_sq_zero_add_mul_integral_sq hw.1 hw.2 hu_cont hu'_cont hu_hd
      have hsq_le : (u w) ^ 2 ≤ (2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h)) ^ 2 := by
        rw [show (2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h)) ^ 2 =
          2 * h * (2 * c₀ ^ 2 * h * Real.exp (-2 * verticalDecayRate c₀ * h)) by
            rw [mul_pow, mul_pow, mul_pow, hexp2]; ring]; nlinarith [sq_nonneg (u 0)]
      rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_sq (show 0 ≤ 2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h) by positivity)]
      exact Real.sqrt_le_sqrt hsq_le
  rcases le_or_gt z 0 with hz0 | hz0
  · have hdiff : u z = ((a + z) / a) * u 0 := by
      dsimp [u]; rw [verticalSteadySol_agar_eq ha hd₀ hc₀ hh hz0,
        verticalInfSol_agar_eq ha hd₀ hc₀ hz0, verticalInfSol_at_zero ha hd₀ hc₀]
      field_simp [ha.ne']; ring
    change |u z| ≤ _; rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hz.1]) ha.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one ha).mpr (by linarith))).trans
      (hcol_bound 0 ⟨le_rfl, hh.le⟩)
  · exact hcol_bound z ⟨hz0.le, hz.2⟩

/-- Paper's uniform exponential convergence estimate on `[-a, h]`:
`|c_h(z) - c_∞(z)| ≤ C₁ * exp(-γ h / 2)` for all `h > 1 / (d₀ / a)` and `z ∈ [-a, h]`. -/
theorem abs_verticalSteadySol_sub_verticalInfSol_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {h : ℝ} (hh_gt : 1 / (d₀ / a) < h) {z : ℝ} (hz : z ∈ Icc (-a) h) :
    |verticalSteadySol a d₀ c₀ h z - verticalInfSol a d₀ c₀ z| ≤
      verticalDecayConst c₀ * Real.exp (-verticalDecayRate c₀ * h / 2) :=
  (abs_verticalSteadySol_sub_verticalInfSol_le_mul_exp ha hd₀ hc₀ hh_gt hz).trans
    (mul_exp_le_const_mul_exp_half hc₀ h)

/-- Supremum form of the uniform exponential convergence estimate on `[-a, h]`. -/
theorem sSup_abs_verticalSteadySol_sub_verticalInfSol_le (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) {h : ℝ} (hh_gt : 1 / (d₀ / a) < h) :
    sSup ((fun z ↦ |verticalSteadySol a d₀ c₀ h z - verticalInfSol a d₀ c₀ z|) '' Icc (-a) h) ≤
      verticalDecayConst c₀ * Real.exp (-verticalDecayRate c₀ * h / 2) := by
  have hh : 0 < h := (div_pos zero_lt_one (div_pos hd₀ ha)).trans hh_gt
  exact csSup_le ⟨_, ⟨0, ⟨by linarith, hh.le⟩, rfl⟩⟩ fun _ ⟨z, hz, hval⟩ ↦
    hval ▸ abs_verticalSteadySol_sub_verticalInfSol_le ha hd₀ hc₀ hh_gt hz

/-! ### Level-set heights `z_inf`, `z_h`, and Section 3.3 level-set slope discrepancy -/

/-- Threshold height `h_ν = max((d₀ / a) * (c₀ - c_∞(0)) / monodRate ν, 1 / (d₀ / a))`
above which the level `c_h(z) = ν` is achieved strictly below `h_ν`. -/
def verticalLevelThreshold (a d₀ c₀ ν : ℝ) : ℝ :=
  max ((d₀ / a) * (c₀ - verticalInfSol a d₀ c₀ 0) / monodRate ν) (1 / (d₀ / a))

/-- Positivity `0 < verticalLevelThreshold a d₀ c₀ ν` for `0 < a, d₀`. -/
theorem verticalLevelThreshold_pos (ha : 0 < a) (hd₀ : 0 < d₀) :
    0 < verticalLevelThreshold a d₀ c₀ ν :=
  lt_of_lt_of_le (div_pos zero_lt_one (div_pos hd₀ ha)) (le_max_right _ _)

private lemma existsUnique_verticalInfLevel (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) : ∃! z ∈ Ioi (-a), verticalInfSol a d₀ c₀ z = ν := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_verticalInfSol_atTop ha hd₀ hc₀).eventually (Iio_mem_nhds hν.1))
  have haM : -a ≤ max M 0 := by linarith [le_max_right M 0]
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' haM
    (continuous_verticalInfSol ha hd₀ hc₀).continuousOn
    ⟨(hM (max M 0) (le_max_left M 0)).le,
      by rw [verticalInfSol_at_neg_agar ha hd₀ hc₀]; exact hν.2.le⟩
  have hz_gt : -a < z := lt_of_le_of_ne hz_mem.1 fun h ↦ by
    rw [← h, verticalInfSol_at_neg_agar ha hd₀ hc₀] at hz_eq; linarith [hν.2]
  exact ⟨z, ⟨hz_gt, hz_eq⟩, fun z' ⟨hz'_gt, hz'_eq⟩ ↦
    (strictAntiOn_verticalInfSol ha hd₀ hc₀).injOn (mem_Ici.mpr hz'_gt.le) (mem_Ici.mpr hz_gt.le)
      (hz'_eq.trans hz_eq.symm)⟩

/-- Unique limiting level-set height `z_inf ∈ (-a, ∞)` satisfying `verticalInfSol a d₀ c₀ z_inf = ν`
for `ν ∈ (0, c₀)` (defined as `0` outside the valid parameter range). -/
def verticalInfLevel (a d₀ c₀ ν : ℝ) : ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ ν ∈ Ioo 0 c₀ then
    (existsUnique_verticalInfLevel hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose else 0

private lemma verticalInfLevel_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) :
    -a < verticalInfLevel a d₀ c₀ ν ∧ verticalInfSol a d₀ c₀ (verticalInfLevel a d₀ c₀ ν) = ν := by
  rw [verticalInfLevel, dite_eq_left ⟨ha, hd₀, hc₀, hν⟩]
  exact (existsUnique_verticalInfLevel ha hd₀ hc₀ hν).choose_spec.1

/-- Lower bound `-a < verticalInfLevel a d₀ c₀ ν` for `ν ∈ (0, c₀)`. -/
theorem verticalInfLevel_gt_neg_agar (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) : -a < verticalInfLevel a d₀ c₀ ν :=
  (verticalInfLevel_spec ha hd₀ hc₀ hν).1

/-- Defining equation `verticalInfSol a d₀ c₀ (verticalInfLevel a d₀ c₀ ν) = ν`. -/
theorem verticalInfSol_verticalInfLevel (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) : verticalInfSol a d₀ c₀ (verticalInfLevel a d₀ c₀ ν) = ν :=
  (verticalInfLevel_spec ha hd₀ hc₀ hν).2

/-- Uniqueness of `verticalInfLevel a d₀ c₀ ν` on `[-a, ∞)`. -/
theorem verticalInfLevel_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {z : ℝ} (hz : -a ≤ z) (hcz : verticalInfSol a d₀ c₀ z = ν) :
    z = verticalInfLevel a d₀ c₀ ν :=
  (strictAntiOn_verticalInfSol ha hd₀ hc₀).injOn hz (verticalInfLevel_gt_neg_agar ha hd₀ hc₀ hν).le
    (hcz.trans (verticalInfSol_verticalInfLevel ha hd₀ hc₀ hν).symm)

/-- For every `h > verticalLevelThreshold a d₀ c₀ ν`, the finite-height profile satisfies
`c_h(h_ν) < ν`. -/
theorem verticalSteadySol_at_levelThreshold_lt (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalSteadySol a d₀ c₀ h (verticalLevelThreshold a d₀ c₀ ν) < ν := by
  have hhν_pos : 0 < verticalLevelThreshold a d₀ c₀ ν := verticalLevelThreshold_pos ha hd₀
  have hh : 0 < h := hhν_pos.trans hh_gt
  by_contra hge; push Not at hge
  have hint := integral_monodRate_on_subinterval ha hd₀ hc₀ hh le_rfl hhν_pos.le hh_gt.le
  have hψ : IntervalIntegrable (fun s ↦ monodRate (verticalSteadySol a d₀ c₀ h s))
      MeasureTheory.volume 0 (verticalLevelThreshold a d₀ c₀ ν) :=
    ((monodRate_comp_colony_continuousOn ha hd₀ hc₀ hh le_rfl hh_gt.le).mono
      (by rw [uIcc_of_le hhν_pos.le])).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hhν_pos.le
    (intervalIntegrable_const (c := monodRate ν)) hψ fun s hs ↦ by
      have hcs_ge := hge.trans ((strictAntiOn_verticalSteadySol_colony ha hd₀ hc₀ hh).antitoneOn
        ⟨hs.1, hs.2.trans hh_gt.le⟩ ⟨hhν_pos.le, hh_gt.le⟩ hs.2)
      exact monotoneOn_monodRate (mem_Ici.mpr hν.1.le) (mem_Ici.mpr (hν.1.le.trans hcs_ge)) hcs_ge
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint,
    derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh] at hmono
  have := (div_le_iff₀ (monodRate_pos hν.1)).mp
    (le_max_left ((d₀ / a) * (c₀ - verticalInfSol a d₀ c₀ 0) / monodRate ν) (1 / (d₀ / a)))
  change (d₀ / a) * (c₀ - verticalInfSol a d₀ c₀ 0) ≤
    verticalLevelThreshold a d₀ c₀ ν * monodRate ν at this
  nlinarith [derivWithin_verticalSteadySol_neg ha hd₀ hc₀ hh ⟨hhν_pos.le, hh_gt⟩,
    verticalInfSol_lt_verticalSteadySol ha hd₀ hc₀ hh ⟨by linarith, hh.le⟩, div_pos hd₀ ha]

private lemma existsUnique_verticalSteadyLevel (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    ∃! z ∈ Ioo (-a) h, verticalSteadySol a d₀ c₀ h z = ν := by
  have hh : 0 < h := (verticalLevelThreshold_pos ha hd₀).trans hh_gt
  have haT : -a ≤ verticalLevelThreshold a d₀ c₀ ν := by
    linarith [verticalLevelThreshold_pos (c₀ := c₀) (ν := ν) ha hd₀]
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' haT
    (continuous_verticalSteadySol ha hd₀ hc₀ hh).continuousOn
    ⟨(verticalSteadySol_at_levelThreshold_lt ha hd₀ hc₀ hν hh_gt).le,
      by rw [verticalSteadySol_at_neg_agar ha hd₀ hc₀ hh]; exact hν.2.le⟩
  have hz_gt : -a < z := lt_of_le_of_ne hz_mem.1 fun h' ↦ by
    rw [← h', verticalSteadySol_at_neg_agar ha hd₀ hc₀ hh] at hz_eq; linarith [hν.2]
  exact ⟨z, ⟨⟨hz_gt, hz_mem.2.trans_lt hh_gt⟩, hz_eq⟩, fun z' ⟨hz'_mem, hz'_eq⟩ ↦
    (strictAntiOn_verticalSteadySol ha hd₀ hc₀ hh).injOn (Ioo_subset_Icc_self hz'_mem)
      ⟨hz_gt.le, (hz_mem.2.trans_lt hh_gt).le⟩ (hz'_eq.trans hz_eq.symm)⟩

/-- Unique finite-height level-set height `z_h ∈ (-a, h)` satisfying
`verticalSteadySol a d₀ c₀ h z_h = ν` for `ν ∈ (0, c₀)` and
`h > verticalLevelThreshold a d₀ c₀ ν`. -/
def verticalSteadyLevel (a d₀ c₀ h ν : ℝ) : ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ ν ∈ Ioo 0 c₀ ∧ verticalLevelThreshold a d₀ c₀ ν < h then
    (existsUnique_verticalSteadyLevel hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2).choose else 0

private lemma verticalSteadyLevel_spec (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalSteadyLevel a d₀ c₀ h ν ∈ Ioo (-a) h ∧
      verticalSteadySol a d₀ c₀ h (verticalSteadyLevel a d₀ c₀ h ν) = ν := by
  rw [verticalSteadyLevel, dite_eq_left ⟨ha, hd₀, hc₀, hν, hh_gt⟩]
  exact (existsUnique_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt).choose_spec.1

/-- Membership `verticalSteadyLevel a d₀ c₀ h ν ∈ (-a, h)`. -/
theorem verticalSteadyLevel_mem_Ioo (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalSteadyLevel a d₀ c₀ h ν ∈ Ioo (-a) h := (verticalSteadyLevel_spec ha hd₀ hc₀ hν hh_gt).1

/-- Defining equation `verticalSteadySol a d₀ c₀ h (verticalSteadyLevel a d₀ c₀ h ν) = ν`. -/
theorem verticalSteadySol_verticalSteadyLevel (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalSteadySol a d₀ c₀ h (verticalSteadyLevel a d₀ c₀ h ν) = ν :=
  (verticalSteadyLevel_spec ha hd₀ hc₀ hν hh_gt).2

/-- Uniqueness of `verticalSteadyLevel a d₀ c₀ h ν` on `[-a, h]`. -/
theorem verticalSteadyLevel_eq (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h)
    {z : ℝ} (hz : z ∈ Icc (-a) h) (hcz : verticalSteadySol a d₀ c₀ h z = ν) :
    z = verticalSteadyLevel a d₀ c₀ h ν :=
  (strictAntiOn_verticalSteadySol ha hd₀ hc₀
      ((verticalLevelThreshold_pos ha hd₀).trans hh_gt)).injOn
    hz (Ioo_subset_Icc_self (verticalSteadyLevel_mem_Ioo ha hd₀ hc₀ hν hh_gt))
    (hcz.trans (verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt).symm)

/-- Strict comparison `z_inf < z_h` for all `h > verticalLevelThreshold a d₀ c₀ ν`. -/
theorem verticalInfLevel_lt_verticalSteadyLevel (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalInfLevel a d₀ c₀ ν < verticalSteadyLevel a d₀ c₀ h ν := by
  have hh : 0 < h := (verticalLevelThreshold_pos ha hd₀).trans hh_gt
  have hzh := verticalSteadyLevel_mem_Ioo ha hd₀ hc₀ hν hh_gt
  have hlt := verticalInfSol_lt_verticalSteadySol ha hd₀ hc₀ hh ⟨hzh.1, hzh.2.le⟩
  rw [verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt] at hlt
  by_contra hge; push Not at hge
  linarith [(strictAntiOn_verticalInfSol ha hd₀ hc₀).antitoneOn hzh.1.le
      (verticalInfLevel_gt_neg_agar ha hd₀ hc₀ hν).le hge,
    verticalInfSol_verticalInfLevel ha hd₀ hc₀ hν]

/-- Upper bound `z_h < verticalLevelThreshold a d₀ c₀ ν` for all
`h > verticalLevelThreshold a d₀ c₀ ν`. -/
theorem verticalSteadyLevel_lt_levelThreshold (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    verticalSteadyLevel a d₀ c₀ h ν < verticalLevelThreshold a d₀ c₀ ν := by
  have hhν_pos : 0 < verticalLevelThreshold a d₀ c₀ ν := verticalLevelThreshold_pos ha hd₀
  have hzh := verticalSteadyLevel_mem_Ioo ha hd₀ hc₀ hν hh_gt
  by_contra hge; push Not at hge
  linarith [(strictAntiOn_verticalSteadySol ha hd₀ hc₀ (hhν_pos.trans hh_gt)).antitoneOn
    ⟨by linarith, hh_gt.le⟩ (Ioo_subset_Icc_self hzh) hge,
    verticalSteadySol_at_levelThreshold_lt ha hd₀ hc₀ hν hh_gt,
    verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt]

/-- Colony-region slope lower bound `|deriv (verticalInfSol a d₀ c₀) h_ν|` used in the paper's
constant `C₂ = C₁ / |c'_∞(h_ν)|`. -/
def verticalLevelSlope (a d₀ c₀ ν : ℝ) : ℝ :=
  |deriv (verticalInfSol a d₀ c₀) (verticalLevelThreshold a d₀ c₀ ν)|

/-- Repaired global slope lower bound on `[-a, h_ν]`: `min ((c₀ - c_∞(0)) / a) |c'_∞(h_ν)|`. -/
def verticalLevelSlopeRepaired (a d₀ c₀ ν : ℝ) : ℝ :=
  min ((c₀ - verticalInfSol a d₀ c₀ 0) / a) (verticalLevelSlope a d₀ c₀ ν)

/-- Positivity `0 < verticalLevelSlope a d₀ c₀ ν`. -/
theorem verticalLevelSlope_pos (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    0 < verticalLevelSlope a d₀ c₀ ν := by
  have hhν : 0 < verticalLevelThreshold a d₀ c₀ ν := verticalLevelThreshold_pos ha hd₀
  rw [verticalLevelSlope, deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hhν, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos := (verticalInfSol_bounds ha hd₀ hc₀ (z := verticalLevelThreshold a d₀ c₀ ν)
    (by linarith)).1
  exact Real.sqrt_pos.mpr (by linarith [(monodPotential_pos_iff (by linarith)).mpr hpos.ne'])

/-- Positivity `0 < verticalLevelSlopeRepaired a d₀ c₀ ν`. -/
theorem verticalLevelSlopeRepaired_pos (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    0 < verticalLevelSlopeRepaired a d₀ c₀ ν :=
  lt_min (by rw [verticalInfSol_at_zero ha hd₀ hc₀]
             exact div_pos (sub_pos.mpr (verticalLimZero_mem_Ioo ha hd₀ hc₀).2) ha)
    (verticalLevelSlope_pos ha hd₀ hc₀)

private lemma infSol_diff_ge_slope_mul (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {z₁ z₂ H : ℝ}
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ H) (hH : 0 < H) :
    |deriv (verticalInfSol a d₀ c₀) H| * (z₂ - z₁) ≤
      verticalInfSol a d₀ c₀ z₁ - verticalInfSol a d₀ c₀ z₂ := by
  have hcont : ContinuousOn
      (fun t ↦ verticalInfSol a d₀ c₀ t - deriv (verticalInfSol a d₀ c₀) H * t) (Icc z₁ z₂) :=
    ((contDiffOn_verticalInfSol_colony ha hd₀ hc₀).continuousOn.mono
      fun _ (hs : _ ∈ Icc z₁ z₂) ↦ hz₁.trans hs.1).sub (continuousOn_const.mul continuousOn_id)
  have hle := antitoneOn_Icc hcont (fun s hs ↦
      (hasDerivAt_verticalInfSol_colony ha hd₀ hc₀ (hz₁.trans_lt hs.1)).sub
        (by simpa using (hasDerivAt_id' s).const_mul (deriv (verticalInfSol a d₀ c₀) H)))
    (fun s hs ↦ by
      rw [deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hH]
      have hP_le := strictMonoOn_monodPotential_Ici.monotoneOn
        (mem_Ici.mpr (verticalInfSol_bounds ha hd₀ hc₀ (z := H) (by linarith)).1.le)
        (mem_Ici.mpr (verticalInfSol_bounds ha hd₀ hc₀ (z := s) (by linarith [hz₁, hs.1])).1.le)
        ((strictAntiOn_verticalInfSol_colony ha hd₀ hc₀).antitoneOn (hz₁.trans hs.1.le) hH.le
          (hs.2.le.trans hz₂))
      linarith [Real.sqrt_le_sqrt (show 2 * monodPotential (verticalInfSol a d₀ c₀ H) ≤
        2 * monodPotential (verticalInfSol a d₀ c₀ s) by linarith)]) ⟨le_rfl, hz₁₂⟩
    ⟨hz₁₂, le_rfl⟩ hz₁₂
  dsimp only at hle
  rw [abs_of_nonpos (by rw [deriv_verticalInfSol_colony_eq_neg_sqrt ha hd₀ hc₀ hH]
                        exact neg_nonpos.mpr (Real.sqrt_nonneg _))]; nlinarith

/-- Paper's level-set exponential convergence bound with exact constant
`C₂ = verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ ν`, valid whenever the level lies in the
colony region `ν ≤ verticalInfSol a d₀ c₀ 0` (i.e., `z_inf ≥ 0`). -/
theorem abs_verticalSteadyLevel_sub_verticalInfLevel_le_of_le (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) (hν_le : ν ≤ verticalInfSol a d₀ c₀ 0)
    {h : ℝ} (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    |verticalSteadyLevel a d₀ c₀ h ν - verticalInfLevel a d₀ c₀ ν| ≤
      (verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ ν) *
        Real.exp (-verticalDecayRate c₀ * h / 2) := by
  have hzInf_nn : 0 ≤ verticalInfLevel a d₀ c₀ ν := by
    by_contra hlt; push Not at hlt
    have hgt := strictAntiOn_verticalInfSol ha hd₀ hc₀
      (verticalInfLevel_gt_neg_agar ha hd₀ hc₀ hν).le (by linarith : -a ≤ 0) hlt
    rw [verticalInfSol_verticalInfLevel ha hd₀ hc₀ hν] at hgt; linarith
  have hlt_z := verticalInfLevel_lt_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt
  have hm := infSol_diff_ge_slope_mul ha hd₀ hc₀ hzInf_nn hlt_z.le
    (verticalSteadyLevel_lt_levelThreshold ha hd₀ hc₀ hν hh_gt).le
    (verticalLevelThreshold_pos ha hd₀)
  have hprof := (le_abs_self _).trans (abs_verticalSteadySol_sub_verticalInfSol_le ha hd₀ hc₀
    (lt_of_le_of_lt (le_max_right _ _) hh_gt)
    (Ioo_subset_Icc_self (verticalSteadyLevel_mem_Ioo ha hd₀ hc₀ hν hh_gt)))
  rw [abs_of_pos (sub_pos.mpr hlt_z), div_mul_eq_mul_div,
    le_div_iff₀ (verticalLevelSlope_pos (ν := ν) ha hd₀ hc₀), verticalLevelSlope]
  linarith [verticalInfSol_verticalInfLevel ha hd₀ hc₀ hν,
    verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt]

/-- Sharp repaired level-set bound `|z_h - z_inf| ≤ (2 c₀ h exp(-γ h)) / m_rep` valid for ALL
`ν ∈ (0, c₀)` (both in the colony and in the agar) and ALL `h > h_ν`. -/
theorem abs_verticalSteadyLevel_sub_verticalInfLevel_le_mul_exp (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ}
    (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    |verticalSteadyLevel a d₀ c₀ h ν - verticalInfLevel a d₀ c₀ ν| ≤
      (2 * c₀ * h * Real.exp (-verticalDecayRate c₀ * h)) /
        verticalLevelSlopeRepaired a d₀ c₀ ν := by
  set m := verticalLevelSlopeRepaired a d₀ c₀ ν
  have hlt_z := verticalInfLevel_lt_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt
  have hzh_lt := verticalSteadyLevel_lt_levelThreshold ha hd₀ hc₀ hν hh_gt
  have hagar_slope : ∀ {x y : ℝ}, -a ≤ x → x ≤ y → y ≤ 0 →
      m * (y - x) ≤ verticalInfSol a d₀ c₀ x - verticalInfSol a d₀ c₀ y := fun {x y} _ hxy hy0 ↦ by
    rw [verticalInfSol_agar_eq ha hd₀ hc₀ (hxy.trans hy0), verticalInfSol_agar_eq ha hd₀ hc₀ hy0,
      show ((verticalLimZero a d₀ c₀ - c₀) / a * x + verticalLimZero a d₀ c₀) -
        ((verticalLimZero a d₀ c₀ - c₀) / a * y + verticalLimZero a d₀ c₀) =
        ((c₀ - verticalInfSol a d₀ c₀ 0) / a) * (y - x) by
          rw [verticalInfSol_at_zero ha hd₀ hc₀]; ring]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hxy)
  have hcol_slope : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ verticalLevelThreshold a d₀ c₀ ν →
      m * (y - x) ≤ verticalInfSol a d₀ c₀ x - verticalInfSol a d₀ c₀ y := fun {x y} hx hxy hy ↦
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hxy)).trans
      (infSol_diff_ge_slope_mul ha hd₀ hc₀ hx hxy hy (verticalLevelThreshold_pos ha hd₀))
  have hdiff_ge : m * (verticalSteadyLevel a d₀ c₀ h ν - verticalInfLevel a d₀ c₀ ν) ≤
      verticalInfSol a d₀ c₀ (verticalInfLevel a d₀ c₀ ν) -
        verticalInfSol a d₀ c₀ (verticalSteadyLevel a d₀ c₀ h ν) := by
    have hzInf_gt := verticalInfLevel_gt_neg_agar ha hd₀ hc₀ hν
    rcases le_or_gt 0 (verticalInfLevel a d₀ c₀ ν) with hz0 | hz0
    · exact hcol_slope hz0 hlt_z.le hzh_lt.le
    · rcases le_or_gt (verticalSteadyLevel a d₀ c₀ h ν) 0 with hzh0 | hzh0
      · exact hagar_slope hzInf_gt.le hlt_z.le hzh0
      · linarith [hagar_slope hzInf_gt.le hz0.le le_rfl, hcol_slope le_rfl hzh0.le hzh_lt.le]
  have hprof := (le_abs_self _).trans
    (abs_verticalSteadySol_sub_verticalInfSol_le_mul_exp ha hd₀ hc₀
      (lt_of_le_of_lt (le_max_right _ _) hh_gt)
      (Ioo_subset_Icc_self (verticalSteadyLevel_mem_Ioo ha hd₀ hc₀ hν hh_gt)))
  rw [abs_of_pos (sub_pos.mpr hlt_z), le_div_iff₀ (verticalLevelSlopeRepaired_pos ha hd₀ hc₀)]
  linarith [verticalInfSol_verticalInfLevel ha hd₀ hc₀ hν,
    verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀ hν hh_gt]

/-- Sharp repaired exponential level-set bound valid for ALL `ν ∈ (0, c₀)` and ALL `h > h_ν`:
`|z_h - z_inf| ≤ (C₁ / m_rep) * exp(-γ h / 2)`. -/
theorem abs_verticalSteadyLevel_sub_verticalInfLevel_le_repaired (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) {ν : ℝ} (hν : ν ∈ Ioo 0 c₀) {h : ℝ}
    (hh_gt : verticalLevelThreshold a d₀ c₀ ν < h) :
    |verticalSteadyLevel a d₀ c₀ h ν - verticalInfLevel a d₀ c₀ ν| ≤
      (verticalDecayConst c₀ / verticalLevelSlopeRepaired a d₀ c₀ ν) *
        Real.exp (-verticalDecayRate c₀ * h / 2) := by
  refine (abs_verticalSteadyLevel_sub_verticalInfLevel_le_mul_exp ha hd₀ hc₀ hν hh_gt).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_exp_le_const_mul_exp_half hc₀ h)
    (verticalLevelSlopeRepaired_pos ha hd₀ hc₀).le

private lemma deriv2_congr_open {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hfg : EqOn f g U)
    {z : ℝ} (hz : z ∈ U) : deriv (deriv f) z = deriv (deriv g) z :=
  Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (hU.mem_nhds hz) fun _ hw ↦
    Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (hU.mem_nhds hw) hfg))

private lemma verticalSteadySol_scale_colony {a d₀ c₀ h s : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) (hs : 0 < s) :
    EqOn (verticalSteadySol (s * a) (s * d₀) c₀ h) (verticalSteadySol a d₀ c₀ h) (Icc 0 h) := by
  have hsa : 0 < s * a := mul_pos hs ha; have hsd₀ : 0 < s * d₀ := mul_pos hs hd₀
  let v₀ := verticalSteadySol a d₀ c₀ h 0
  have hv₀ : 0 < v₀ := (verticalSteadySol_bounds ha hd₀ hc₀ hh).1.trans
    (verticalSteadySol_bounds ha hd₀ hc₀ hh).2.1
  let g : ℝ → ℝ := fun z ↦ ((v₀ - c₀) / (s * a)) * z + v₀
  have hd : ∀ z : ℝ, HasDerivAt g ((v₀ - c₀) / (s * a)) z := fun z ↦ by
    simpa [g] using ((hasDerivAt_id' z).const_mul ((v₀ - c₀) / (s * a))).add_const v₀
  have hg_c2 : ContDiffOn ℝ 2 g (Icc (-(s * a)) 0) :=
    (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  let cs : ℝ → ℝ := fun z ↦ if z ≤ 0 then g z else verticalSteadySol a d₀ c₀ h z
  have hA : EqOn cs g (Icc (-(s * a)) 0) := fun _ hz ↦ by simp [cs, hz.2]
  have hC : EqOn cs (verticalSteadySol a d₀ c₀ h) (Icc 0 h) := fun _ hz ↦ by
    rcases hz.1.eq_or_lt with rfl | h0 <;> simp [cs, g, v₀, *]
  have hspec := verticalSteadySol_spec ha hd₀ hc₀ hh
  have hsol : IsVerticalSteadySol (s * a) (s * d₀) c₀ h cs := by
    rw [isVerticalSteadySol_def]
    refine ⟨by rw [← Icc_union_Icc_eq_Icc (by linarith) hh.le]
               exact (hg_c2.continuousOn.congr hA).union_of_isClosed
                 (hspec.contDiffOn_colony.continuousOn.congr hC) isClosed_Icc isClosed_Icc,
      fun z hz ↦ (le_or_gt z 0).elim (fun h0 ↦ by
        rw [hA ⟨hz.1, h0⟩, show g z = ((-z) / (s * a)) * c₀ + ((s * a + z) / (s * a)) * v₀ by
          dsimp [g]; field_simp [hsa.ne']; ring]
        nlinarith [div_nonneg (show 0 ≤ -z by linarith) hsa.le,
          div_nonneg (show 0 ≤ s * a + z by linarith [hz.1]) hsa.le])
        (fun h0 ↦ by rw [hC ⟨h0.le, hz.2⟩]; exact hspec.nonneg ⟨by linarith, hz.2⟩),
      hg_c2.congr hA, fun z hz ↦ by
        rw [deriv2_congr_open isOpen_Ioo (hA.mono Ioo_subset_Icc_self) hz,
          show deriv g = fun _ ↦ (v₀ - c₀) / (s * a) from funext fun w ↦ (hd w).deriv, deriv_const],
      hspec.contDiffOn_colony.congr hC, fun z hz ↦ by
        rw [deriv2_congr_open isOpen_Ioo (hC.mono Ioo_subset_Icc_self) hz,
          hspec.deriv2_colony hz, hC (Ioo_subset_Icc_self hz)],
      by rw [derivWithin_congr hC (hC ⟨le_rfl, hh.le⟩),
          derivWithin_congr hA (hA ⟨by linarith, le_rfl⟩),
          (hd 0).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (neg_lt_zero.mpr hsa) 0 ⟨by linarith, le_rfl⟩),
          derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh]
         dsimp [v₀]; field_simp [hs.ne', ha.ne'],
      by rw [hA ⟨le_rfl, by linarith⟩]; dsimp [g]; field_simp [hsa.ne']; ring,
      by rw [derivWithin_congr hC (hC ⟨hh.le, le_rfl⟩), hspec.derivWithin_at_height]⟩
  exact fun _ hz ↦ ((verticalSteadySol_eq hsa hsd₀ hc₀ hh hsol)
    ⟨by linarith [hz.1], hz.2⟩).symm.trans (hC hz)

/-- Counterexample showing that the paper's unguarded level-set constant
`C₂ = C₁ / |c'_∞(h_ν)|` fails when `ν > c_∞(0)` and the agar thickness `a` is large at fixed
diffusivity-thickness ratio `d₀ / a = 1 / 2`. -/
theorem exists_verticalSteadyLevel_sub_gt_paper_bound :
    ∃ a d₀ c₀ ν h : ℝ, 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ ν ∈ Ioo 0 c₀ ∧
      verticalLevelThreshold a d₀ c₀ ν < h ∧
      (verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ ν) *
          Real.exp (-verticalDecayRate c₀ * h / 2) <
        |verticalSteadyLevel a d₀ c₀ h ν - verticalInfLevel a d₀ c₀ ν| := by
  let d₁ : ℝ := 1 / 2; let c₀ : ℝ := 3 / 2; let ν : ℝ := 1
  have ha₁ : (0 : ℝ) < 1 := zero_lt_one; have hd₁ : 0 < d₁ := (by norm_num [d₁])
  have hc₀ : 0 < c₀ := (by norm_num [c₀]); have hν : ν ∈ Ioo 0 c₀ := (by norm_num [ν, c₀])
  have hμ₁_mem := verticalLimZero_mem_Ioo ha₁ hd₁ hc₀
  have hμ_lt : verticalLimZero 1 d₁ c₀ < 1 := by
    by_contra hge; push Not at hge
    have h16 := (by simpa using sq_div_six_le_monodPotential zero_le_one le_rfl :
      (1 / 6 : ℝ) ≤ monodPotential 1).trans (strictMonoOn_monodPotential_Ici.monotoneOn
        (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hμ₁_mem.1.le) hge)
    have hsq_le : (c₀ - verticalLimZero 1 d₁ c₀) ^ 2 ≤ 1 / 4 :=
      (pow_le_pow_left₀ (by linarith [hμ₁_mem.2])
        (by dsimp [c₀]; linarith : c₀ - verticalLimZero 1 d₁ c₀ ≤ 1 / 2) 2).trans_eq (by norm_num)
    have : (d₁ / 1) ^ 2 * (c₀ - verticalLimZero 1 d₁ c₀) ^ 2 ≤ 1 / 16 := by dsimp [d₁]; linarith
    linarith [verticalLimZero_sq_eq ha₁ hd₁ hc₀]
  obtain ⟨H, hH⟩ := eventually_atTop.mp
    ((tendsto_verticalSteadySol_zero_height_atTop ha₁ hd₁ hc₀).eventually (Iio_mem_nhds hμ_lt))
  let T₁ := verticalLevelThreshold 1 d₁ c₀ ν
  have hT₁ : 0 < T₁ := verticalLevelThreshold_pos ha₁ hd₁
  let h : ℝ := max (T₁ + 1) H
  have hh_gt₁ : T₁ < h := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hh_pos : 0 < h := hT₁.trans hh_gt₁
  let μ₁ := verticalLimZero 1 d₁ c₀; let u₁ := verticalSteadySol 1 d₁ c₀ h 0
  have hc0_h_lt : u₁ < 1 := hH h (le_max_right _ _)
  have hdiff0_pos : 0 < u₁ - μ₁ := by
    have := verticalInfSol_lt_verticalSteadySol ha₁ hd₁ hc₀ hh_pos ⟨by linarith, hh_pos.le⟩
    rw [verticalInfSol_at_zero ha₁ hd₁ hc₀] at this; exact sub_pos.mpr this
  have hu₁_lt_c₀ : u₁ < c₀ := (verticalSteadySol_bounds ha₁ hd₁ hc₀ hh_pos).2.2
  set Δ := (1 - μ₁) / (c₀ - μ₁) - (1 - u₁) / (c₀ - u₁)
  have hΔ_pos : 0 < Δ := by
    have h1 : 0 < c₀ - μ₁ := (by linarith [hμ₁_mem.2]); have h2 : 0 < c₀ - u₁ := (by linarith)
    rw [show Δ = (c₀ - 1) * (u₁ - μ₁) / ((c₀ - μ₁) * (c₀ - u₁)) by
      dsimp [Δ]; field_simp [h1.ne', h2.ne']; ring]
    have : 0 < c₀ - 1 := (by norm_num [c₀]); positivity
  let m₀ := Real.sqrt (2 * monodPotential (μ₁ * Real.exp (-T₁)))
  have hm₀_pos : 0 < m₀ := Real.sqrt_pos.mpr (by
    have hp : 0 < μ₁ * Real.exp (-T₁) := mul_pos hμ₁_mem.1 (Real.exp_pos _)
    linarith [(monodPotential_pos_iff (by linarith)).mpr hp.ne'])
  set B := (verticalDecayConst c₀ / m₀) * Real.exp (-verticalDecayRate c₀ * h / 2)
  have hB_pos : 0 < B := mul_pos (div_pos (verticalDecayConst_pos hc₀) hm₀_pos) (Real.exp_pos _)
  set s := B / Δ + 1; have hs : 0 < s := by positivity
  have hsa : 0 < s * 1 := mul_pos hs zero_lt_one; have hsd : 0 < s * d₁ := mul_pos hs hd₁
  have hμ_eq : verticalLimZero (s * 1) (s * d₁) c₀ = μ₁ :=
    (verticalLimZero_eq_of_sqrt_eq hsa hsd hc₀ hμ₁_mem.1.le
      (by rw [show (s * d₁) / (s * 1) = d₁ / 1 by field_simp [hs.ne']]
          exact verticalLimZero_eq_sqrt ha₁ hd₁ hc₀)).symm
  have hthresh_eq : verticalLevelThreshold (s * 1) (s * d₁) c₀ ν = T₁ := by
    dsimp [verticalLevelThreshold, T₁]; rw [show (s * d₁) / (s * 1) = d₁ / 1 by field_simp [hs.ne'],
      verticalInfSol_at_zero hsa hsd hc₀, verticalInfSol_at_zero ha₁ hd₁ hc₀, hμ_eq]
  have hh_gts : verticalLevelThreshold (s * 1) (s * d₁) c₀ ν < h := by rwa [hthresh_eq]
  have hm₀_le : m₀ ≤ verticalLevelSlope (s * 1) (s * d₁) c₀ ν := by
    have hge := monotoneOn_Ici (f' := fun t ↦ (-Real.sqrt (2 * monodPotential
        (verticalInfSol (s * 1) (s * d₁) c₀ t)) + verticalInfSol (s * 1) (s * d₁) c₀ t) *
        Real.exp t) ((contDiffOn_verticalInfSol_colony hsa hsd hc₀).continuousOn.mul
        Real.continuous_exp.continuousOn) (fun t ht ↦ ((hasDerivAt_verticalInfSol_colony
        hsa hsd hc₀ ht).mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)) (fun t ht ↦ by
        have hp := (verticalInfSol_bounds hsa hsd hc₀ (z := t) (by linarith [ht.out])).1
        have := (Real.sqrt_le_sqrt (show 2 * monodPotential (verticalInfSol (s * 1) (s * d₁) c₀ t) ≤
          (verticalInfSol (s * 1) (s * d₁) c₀ t) ^ 2 by
            linarith [monodPotential_le_sq_div_two hp.le])).trans (Real.sqrt_sq hp.le).le
        exact mul_nonneg (by linarith) (Real.exp_pos t).le) le_rfl hT₁.le hT₁.le
    rw [Pi.mul_apply, Pi.mul_apply, Real.exp_zero, mul_one,
      verticalInfSol_at_zero hsa hsd hc₀, hμ_eq] at hge
    have hc_ge : μ₁ * Real.exp (-T₁) ≤ verticalInfSol (s * 1) (s * d₁) c₀ T₁ := by
      have := mul_le_mul_of_nonneg_right hge (Real.exp_pos (-T₁)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    rw [verticalLevelSlope, hthresh_eq, deriv_verticalInfSol_colony_eq_neg_sqrt hsa hsd hc₀ hT₁,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hP_le := strictMonoOn_monodPotential_Ici.monotoneOn
      (mem_Ici.mpr (mul_nonneg hμ₁_mem.1.le (Real.exp_pos _).le))
      (mem_Ici.mpr (mul_nonneg hμ₁_mem.1.le (Real.exp_pos _).le |>.trans hc_ge)) hc_ge
    exact Real.sqrt_le_sqrt (by linarith)
  have hagar_root : ∀ v : ℝ, v < 1 → v < c₀ → -s * ((1 - v) / (c₀ - v)) ∈ Icc (-(s * 1)) 0 ∧
      ((v - c₀) / (s * 1)) * (-s * ((1 - v) / (c₀ - v))) + v = ν := fun v hv1 hvc ↦ by
    have hle1 : (1 - v) / (c₀ - v) ≤ 1 := (div_le_one (by linarith)).mpr (by dsimp [c₀]; linarith)
    have hnn : 0 ≤ (1 - v) / (c₀ - v) := div_nonneg (by linarith) (by linarith)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    field_simp [hs.ne', (show c₀ - v ≠ 0 by linarith)]; norm_num [ν]; ring
  have hzInf_eq : verticalInfLevel (s * 1) (s * d₁) c₀ ν = -s * ((1 - μ₁) / (c₀ - μ₁)) := by
    have hr := hagar_root μ₁ hμ_lt hμ₁_mem.2
    refine (verticalInfLevel_eq hsa hsd hc₀ hν hr.1.1 ?_).symm
    rw [verticalInfSol_agar_eq hsa hsd hc₀ hr.1.2, hμ_eq]; exact hr.2
  have hzh_eq : verticalSteadyLevel (s * 1) (s * d₁) c₀ h ν = -s * ((1 - u₁) / (c₀ - u₁)) := by
    have hr := hagar_root u₁ hc0_h_lt hu₁_lt_c₀
    refine (verticalSteadyLevel_eq hsa hsd hc₀ hν hh_gts ⟨hr.1.1, hr.1.2.trans hh_pos.le⟩ ?_).symm
    rw [verticalSteadySol_agar_eq hsa hsd hc₀ hh_pos hr.1.2,
      verticalSteadySol_scale_colony ha₁ hd₁ hc₀ hh_pos hs ⟨le_rfl, hh_pos.le⟩]; exact hr.2
  refine ⟨s * 1, s * d₁, c₀, ν, h, hsa, hsd, hc₀, hν, hh_gts, ?_⟩
  rw [hzh_eq, hzInf_eq, show -s * ((1 - u₁) / (c₀ - u₁)) - -s * ((1 - μ₁) / (c₀ - μ₁)) =
    s * Δ by dsimp [Δ]; ring, abs_of_pos (mul_pos hs hΔ_pos)]
  have hB_ge := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (verticalDecayConst_pos hc₀).le hm₀_pos hm₀_le)
    (Real.exp_pos (-verticalDecayRate c₀ * h / 2)).le
  have hcalc : s * Δ = B + Δ := by dsimp [s]; field_simp [hΔ_pos.ne']
  dsimp [B] at hcalc; linarith

end ExponentialDecay

end Papers.arxiv_2608_22640

end
