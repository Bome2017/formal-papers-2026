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

public import Papers.arxiv_2606_27259.GeneralMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Local Error Analysis for General Sticky Diffusions

Formalizes the one-step local weak error estimates across all three boundary-layer situations,
the exterior Euler-Maruyama region under linear growth, and the cumulative boundary-layer error
bound of Sections 4.2, 4.4.1, and Appendix A.2 of `arXiv:2606.27259v1` under standard Lean axioms.

## Main declarations

* `thm_local_err_cont_scheme_diffusion` — Situation 1 (`Ω_b`, `b(0) ≠ σ(0)^2 / (2κ)`).
* `lemma_first_mom_est_reflection_layer_diffusion` — first-moment estimate on `Ω_r`.
* `thm_local_err_cont_scheme_diffusion_ring` — Situation 2 (`Ω_r`).
* `lemma_1st_2nd_mom_combination_generator_diffusion_special` — first-moment estimate on `Ω_b`
  in the resonant case `b(0) = σ(0)^2 / (2κ)`.
* `thm_local_err_cont_scheme_diffusion_special` — Situation 3 (`Ω_{br}`, `b(0) = σ(0)^2 / (2κ)`).
* `thm_local_err_cont_scheme_diffusion_general` — Theorem 4.3 (`Ω_{br}` and exterior `Ω_e`).
* `corollary_local_err_diffusion` — Corollary 4.3.1 (cumulative boundary-layer local error).

## Source correspondence & errata

* `main.tex`, Sections 4.2, 4.4.1 & Appendix A.2
  (`thm:local_err_cont_scheme_diffusion`, `lemma:first_mom_est_reflection_layer_diffusion`,
  `thm:local_err_cont_scheme_diffusion_ring`,
  `lemma:1st_2nd_mom_combination_generator_diffusion_special`,
  `thm:local_err_cont_scheme_diffusion_special`, `thm:local_err_cont_scheme_diffusion_general`,
  `corollary:local_err_diffusion`).
* Source discrepancies: None (note that Situation 2 on `Ω_r` holds without requiring
  `b(0) ≠ σ(0)^2 / (2κ)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology Nat

namespace Papers.arxiv_2606_27259

/-! ### Section 1: Taylor and time-space reduction helpers -/

private theorem abs_le_max_of_mem_Icc {x a b : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩

private theorem iteratedDerivWithin_subset_eqOn {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f t) :
    ∀ k ≤ m, Set.EqOn (iteratedDerivWithin k f s) (iteratedDerivWithin k f t) s := by
  intro k hk; induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz; have hklt : k < m := Nat.lt_of_succ_le hk
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (ih hklt.le) (ih hklt.le hz)]
    exact derivWithin_subset hst (hs z hz)
      (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hklt) ht z (hst hz))

private theorem taylorWithinEval_subset_eq {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {n m : ℕ} (hnm : n ≤ m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f t) {x₀ x : ℝ} (hx₀ : x₀ ∈ s) :
    taylorWithinEval f n s x₀ x = taylorWithinEval f n t x₀ x := by
  simp only [taylor_within_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [iteratedDerivWithin_subset_eqOn hst hs ht hf k
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hnm) hx₀]

private theorem taylor_lagrange_on {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f s) {x₀ x : ℝ} (hx : x₀ ≠ x) (hsub : uIcc x₀ x ⊆ s) :
    ∃ x' ∈ uIoo x₀ x, f x - taylorWithinEval f n s x₀ x =
      iteratedDerivWithin (n + 1) f s x' * (x - x₀) ^ (n + 1) / (n + 1)! := by
  have hu := uniqueDiffOn_uIcc hx; have hf_u := hf.mono hsub
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange hx hf_u.of_succ
    ((hf_u.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) hu).mono Ioo_subset_Icc_self)
  refine ⟨x', hx', ?_⟩
  rw [← taylorWithinEval_subset_eq hsub hu hs (Nat.le_succ n) hf left_mem_uIcc, heq,
    iteratedDerivWithin_subset_eqOn hsub hu hs hf (n + 1) le_rfl (uIoo_subset_uIcc_self hx')]

private theorem abs_sub_taylorWithinEval_on_le {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {n : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1) f s) {M x₀ x : ℝ} (hsub : uIcc x₀ x ⊆ s)
    (hM : ∀ y ∈ uIcc x₀ x, |iteratedDerivWithin (n + 1) f s y| ≤ M) :
    |f x - taylorWithinEval f n s x₀ x| ≤ M * |x - x₀| ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp
  obtain ⟨y, hy, hfy⟩ := taylor_lagrange_on hs hf hx hsub
  rw [hfy, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  gcongr; exact hM y (uIoo_subset_uIcc_self hy)

private theorem iteratedDerivWithin_add_eq {s : Set ℝ} (k m : ℕ) (f : ℝ → ℝ) :
    iteratedDerivWithin k (iteratedDerivWithin m f s) s = iteratedDerivWithin (k + m) f s := by
  ext z
  rw [iteratedDerivWithin_eq_iterate,
    show iteratedDerivWithin m f s = (fun g ↦ derivWithin g s)^[m] f from
      funext fun _ ↦ iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate]

private theorem contDiffOn_iteratedDerivWithin {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {m k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (k + m : ℕ) f s) :
    ContDiffOn ℝ k (iteratedDerivWithin m f s) s :=
  (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr
    ⟨fun j hj ↦ by
      rw [iteratedDerivWithin_add_eq j m f]
      exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.add_le_add_right hj m) hs,
     fun j hj ↦ by
      rw [iteratedDerivWithin_add_eq j m f]
      exact hf.differentiableOn_iteratedDerivWithin
        (by exact_mod_cast Nat.add_lt_add_right hj m) hs⟩

private theorem uIcc_subset_Ici_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uIcc x y ⊆ Set.Ici (0 : ℝ) := fun _ hz ↦
  (Set.mem_uIcc.mp hz).elim (fun ⟨h1, _⟩ ↦ hx.trans h1) (fun ⟨h2, _⟩ ↦ hy.trans h2)

private theorem contDiffOn_derivWithin_bound {f : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 r₀)) :
    ∃ D ≥ 0, ∀ y ∈ Set.Icc 0 r₀, |derivWithin f (Set.Icc 0 r₀) y| ≤ D := by
  have hc : ContinuousOn (derivWithin f (Set.Icc 0 r₀)) (Set.Icc 0 r₀) := by
    rw [← iteratedDerivWithin_one]
    exact hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hr₀)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max D 0, le_max_right _ _, fun y hy ↦ (hD y hy).trans (le_max_left _ _)⟩

private theorem diffusion_time_reduction {b σ : ℝ → ℝ} {κ T Mtt t h x : ℝ}
    (hT : 0 < T) (ht0 : 0 ≤ t) (hh : 0 < h) (htT : t + h ≤ T) (hx0 : 0 ≤ x)
    (hb : Measurable b) (hσ : Measurable σ) {u : ℝ → ℝ → ℝ}
    (hsol : DiffusionBackwardSol b σ κ T u)
    (hMtt : ∀ s ∈ Set.Icc 0 T, ∀ z ∈ Set.Ici 0,
      |iteratedDerivWithin 2 (fun r ↦ u r z) (Set.Icc 0 T) s| ≤ Mtt) :
    |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤
      |∫ y, (u (t + h) y - u (t + h) x) ∂diffusionKernel b σ κ h hb hσ x -
        h * generator b σ (u (t + h)) x| +
      (1 / 2 : ℝ) * Mtt * h ^ 2 := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  have ht' : t + h ∈ Set.Icc 0 T := ⟨by linarith, htT⟩
  have hsub : uIcc (t + h) t ⊆ Set.Icc 0 T := by
    rw [uIcc_comm, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc ht0 htT
  have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Icc hT) (n := 1) (hsol.2.1 x hx0)
    hsub (fun s hs ↦ hMtt s (hsub hs) x hx0)
  have hpoly : taylorWithinEval (fun s ↦ u s x) 1 (Set.Icc 0 T) (t + h) t =
      u (t + h) x + h * generator b σ (u (t + h)) x := by
    have hd : derivWithin (fun s ↦ u s x) (Set.Icc 0 T) (t + h) =
        -generator b σ (u (t + h)) x := by linarith [hsol.2.2.1 (t + h) ht' x hx0]
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd]
    norm_num; ring
  rw [hpoly, show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh,
    show ((1 + 1 : ℕ)! : ℝ) = 2 by norm_num] at hbound
  have hi_u : Integrable (fun y ↦ u (t + h) y - u (t + h) x)
      (diffusionKernel b σ κ h hb hσ x) :=
    integrable_diffusionKernel_of_continuousOn hb hσ hh hx0
      ((hsol.1 (t + h) ht').continuousOn.sub continuousOn_const)
  have heq : ∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x =
      (∫ y, (u (t + h) y - u (t + h) x) ∂diffusionKernel b σ κ h hb hσ x -
        h * generator b σ (u (t + h)) x) -
      (u t x - (u (t + h) x + h * generator b σ (u (t + h)) x)) := by
    rw [show (fun y ↦ u (t + h) y - u t x) =
      fun y ↦ (u (t + h) y - u (t + h) x) + (u (t + h) x - u t x) from funext fun _ ↦ by ring,
      integral_add hi_u (integrable_const _), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]; ring
  rw [heq]; exact (abs_sub _ _).trans (by linarith)

private theorem diffusion_spatial_order2 {b σ : ℝ → ℝ} {κ M3 h x : ℝ}
    (hh : 0 < h) (hx0 : 0 ≤ x) (hb : Measurable b) (hσ : Measurable σ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ici 0))
    (hM3 : ∀ z ∈ Set.Ici 0, |iteratedDerivWithin 3 f (Set.Ici 0) z| ≤ M3) :
    |∫ y, (f y - f x) ∂diffusionKernel b σ κ h hb hσ x - h * generator b σ f x -
        (derivWithin f (Set.Ici 0) x *
            (∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
            (∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x - σ x ^ 2 * h))| ≤
      (1 / 6 : ℝ) * M3 * ∫ y, |y - x| ^ 3 ∂diffusionKernel b σ κ h hb hσ x := by
  let μ := diffusionKernel b σ κ h hb hσ x
  let Rx : ℝ → ℝ := fun y ↦ f y - f x - derivWithin f (Set.Ici 0) x * (y - x) -
    (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2
  have hc_Rx : ContinuousOn Rx (Set.Ici 0) := ((hf.continuousOn.sub continuousOn_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hi1 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x)) μ :=
    integrable_diffusionKernel_of_continuousOn hb hσ hh hx0 (by fun_prop)
  have hi2 : Integrable (fun y ↦ (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
      (y - x) ^ 2) μ :=
    integrable_diffusionKernel_of_continuousOn hb hσ hh hx0 (by fun_prop)
  have hi12 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) μ := hi1.add hi2
  have hiRx : Integrable Rx μ := integrable_diffusionKernel_of_continuousOn hb hσ hh hx0 hc_Rx
  have hgen : generator b σ f x = b x * derivWithin f (Set.Ici 0) x +
      (1 / 2 : ℝ) * (σ x) ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) x := by
    rw [generator_apply, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hid : ∫ y, (f y - f x) ∂μ - h * generator b σ f x -
      (derivWithin f (Set.Ici 0) x * (∫ y, (y - x) ∂μ - b x * h) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
          (∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h)) = ∫ y, Rx y ∂μ := by
    rw [show (fun y ↦ f y - f x) = fun y ↦ (derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) + Rx y from
        funext fun y ↦ by dsimp only [Rx]; ring,
      integral_add hi12 hiRx, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, hgen]; ring
  rw [hid]
  have hi_b : Integrable (fun y ↦ (1 / 6 : ℝ) * M3 * |y - x| ^ 3) μ :=
    integrable_diffusionKernel_of_continuousOn hb hσ hh hx0 (by fun_prop)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hiRx.abs hi_b
    ((diffusionKernel_ae_nonneg hb hσ hh x).mono fun y hy ↦ ?_)).trans_eq
      (integral_const_mul _ _))
  dsimp only
  have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Ici 0) (n := 2) hf
    (uIcc_subset_Ici_of_nonneg hx0 hy)
    (fun z hz ↦ hM3 z (uIcc_subset_Ici_of_nonneg hx0 hy hz))
  have hpoly : taylorWithinEval f 2 (Set.Ici 0) x y =
      f x + derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one]; norm_num; ring
  rw [hpoly, show ((2 + 1 : ℕ)! : ℝ) = 6 by norm_num] at hbound
  rw [show Rx y = f y - (f x + derivWithin f (Set.Ici 0) x * (y - x) +
    (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) by
      dsimp only [Rx]; ring]
  exact hbound.trans_eq (by ring)

private lemma mem_ioo_min4 {a b c d h : ℝ} (hh : h ∈ Set.Ioo 0 (min (min a b) (min c d))) :
    h ∈ Set.Ioo 0 a ∧ h ∈ Set.Ioo 0 b ∧ h ∈ Set.Ioo 0 c ∧ h ∈ Set.Ioo 0 d :=
  ⟨⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩

private lemma mem_ioo_min5 {a b c d e h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min (min a b) (min c (min d e)))) :
    h ∈ Set.Ioo 0 a ∧ h ∈ Set.Ioo 0 b ∧ h ∈ Set.Ioo 0 c ∧ h ∈ Set.Ioo 0 d ∧ h ∈ Set.Ioo 0 e :=
  ⟨⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩,
   ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

private lemma mem_ioo_min6 {a b c d e f h : ℝ}
    (hh : h ∈ Set.Ioo 0 (min (min a b) (min c (min d (min e f))))) :
    h ∈ Set.Ioo 0 a ∧ h ∈ Set.Ioo 0 b ∧ h ∈ Set.Ioo 0 c ∧ h ∈ Set.Ioo 0 d ∧
      h ∈ Set.Ioo 0 e ∧ h ∈ Set.Ioo 0 f := by
  obtain ⟨ha, hb, hc, hd, hef⟩ := mem_ioo_min5 hh
  exact ⟨ha, hb, hc, hd, ⟨hef.1, hef.2.trans_le (min_le_left _ _)⟩,
    ⟨hef.1, hef.2.trans_le (min_le_right _ _)⟩⟩

/-! ### Section 2: Boundary-layer local error — Situation 1 (`b(0) ≠ σ(0)^2 / (2κ)`) -/

/-- Local one-step error estimate on `diffusionBoundaryLayer σ h` in Situation 1
(`b 0 ≠ σ 0 ^ 2 / (2 * κ)`): `|𝔼_x[u(t + h, X_{k+1}) - u(t, x)]| ≤ C * (h ^ 2 + h * x)`. -/
theorem thm_local_err_cont_scheme_diffusion {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ))
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ C > 0, ∀ {t h x : ℝ}, 0 ≤ t → h ∈ Set.Ioo 0 δ → t + h ≤ T →
      x ∈ diffusionBoundaryLayer σ h →
      |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤ C * (h ^ 2 + h * x) := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨δ₁, _, C_bc, hC_bc, hBC⟩ := lemma_sticky_bc_at_x_diffusion hκ hT hreg hlin hnondeg
    (fun s hs ↦ (hsol.1 s hs).of_le (by norm_num))
    (fun j hj ↦ hsp j (by fin_cases hj <;> simp)) hsol.2.2.2
  obtain ⟨δ₂, _, K₃, _, hComb⟩ :=
    lemma_1st_2nd_mom_combination_generator_diffusion hκ hreg hlin hb hσ hnondeg
  obtain ⟨δ₃, _, C₁, hC₁, hMom1⟩ :=
    lemma_1st_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ hnondeg
  obtain ⟨δ₄, _, K₄, _, hMom3⟩ :=
    lemma_3rd_abs_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ
  obtain ⟨M₂, hM₂⟩ := hsp 2 (by simp); obtain ⟨M₃, hM₃⟩ := hsp 3 (by simp)
  obtain ⟨Mtt, hMtt⟩ := htm
  let N₂ := max M₂ 0; let N₃ := max M₃ 0; let Ntt := max Mtt 0
  have hN₂ : 0 ≤ N₂ := le_max_right _ _; have hN₃ : 0 ≤ N₃ := le_max_right _ _
  have hNtt : 0 ≤ Ntt := le_max_right _ _
  let B_M := max |b₁| |b₂|; have hB_M : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let K_e1 := C₁ * (2 + σ₂ * Real.sqrt 3) + B_M
  let C := (1 / 2 : ℝ) * N₂ * K₃ + K_e1 * C_bc + (1 / 6 : ℝ) * N₃ * K₄ + (1 / 2 : ℝ) * Ntt + 1
  refine ⟨min (min δ₀ δ₁) (min δ₂ (min δ₃ (min δ₄ 1))), by positivity, C, by positivity,
    fun {t h x} ht0 hh htT hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh1'⟩ := mem_ioo_min6 hh
  have hh_le1 : h ≤ 1 := hh1'.2.le
  have ht' : t + h ∈ Set.Icc 0 T := ⟨by linarith, htT⟩
  let f := u (t + h); let μ := diffusionKernel b σ κ h hb hσ x
  have ht_red := diffusion_time_reduction (Mtt := Ntt) hT ht0 hh_pos htT hx.1 hb hσ hsol
    (fun s hs z hz ↦ (hMtt s hs z hz).trans (le_max_left Mtt 0))
  have hsp_red := diffusion_spatial_order2 (κ := κ) (b := b) (σ := σ) (M3 := N₃) hh_pos hx.1
    hb hσ ((hsol.1 (t + h) ht').of_le (by norm_num))
    (fun z hz ↦ (hM₃ (t + h) ht' z hz).trans (le_max_left M₃ 0))
  let E₁ := ∫ y, (y - x) ∂μ; let E₂ := ∫ y, (y - x) ^ 2 ∂μ
  let Re := derivWithin f (Set.Ici 0) x -
    (x + diffusionM b σ κ x) * iteratedDerivWithin 2 f (Set.Ici 0) x
  let R₃ := 2 * (E₁ - h * b x) * (x + diffusionM b σ κ x) + E₂ - σ x ^ 2 * h
  have hlead_eq : derivWithin f (Set.Ici 0) x * (E₁ - b x * h) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (E₂ - σ x ^ 2 * h) =
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * R₃ + (E₁ - b x * h) * Re := by
    dsimp only [Re, R₃]; ring
  obtain ⟨_, hbx, _⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hx_ub : x ≤ σ₂ * Real.sqrt 3 := (hBnd hh0 hx).trans (by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg 3)
      (Real.sqrt_le_one.mpr hh_le1)) hσ₂.le)
  have hE1_sub : |E₁ - b x * h| ≤ K_e1 * h := by
    have h1 := hMom1 hh3 hx
    have hsum : h + h * x + h ^ 2 ≤ (2 + σ₂ * Real.sqrt 3) * h := by
      nlinarith only [hh_pos, hh_le1, hx_ub]
    have hbh : |b x * h| ≤ B_M * h := by
      rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_right hbx_abs hh_pos.le
    refine (abs_sub _ _).trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left hsum hC₁.le))
      hbh).trans_eq ?_)
    dsimp only [K_e1]; ring
  have hb_R3 : |(1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * R₃| ≤
      (1 / 2 : ℝ) * N₂ * K₃ * (h ^ 2 + h * x) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hc : |R₃| ≤ K₃ * (h * x + h ^ 2) := hComb hh2 hx |>.2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      ((hM₂ (t + h) ht' x hx.1).trans (le_max_left M₂ 0)) (by positivity))
      hc (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb_Re : |(E₁ - b x * h) * Re| ≤ K_e1 * C_bc * (h ^ 2 + h * x) := by
    rw [abs_mul]
    exact (mul_le_mul hE1_sub (hBC hh1 ht' hx).2 (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hb_lead : |derivWithin f (Set.Ici 0) x * (E₁ - b x * h) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (E₂ - σ x ^ 2 * h)| ≤
      ((1 / 2 : ℝ) * N₂ * K₃ + K_e1 * C_bc) * (h ^ 2 + h * x) := by
    rw [hlead_eq]; exact (abs_add_le _ _).trans (by linarith only [hb_R3, hb_Re])
  have hb_rx : (1 / 6 : ℝ) * N₃ * ∫ y, |y - x| ^ 3 ∂μ ≤
      (1 / 6 : ℝ) * N₃ * K₄ * (h ^ 2 + h * x) :=
    (mul_le_mul_of_nonneg_left (hMom3 hh4 (Or.inl hx)) (by positivity)).trans_eq (by ring)
  have htri := abs_sub_le (∫ y, (f y - f x) ∂μ - h * generator b σ f x)
    (derivWithin f (Set.Ici 0) x * (E₁ - b x * h) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (E₂ - σ x ^ 2 * h)) 0
  simp only [sub_zero] at htri
  have hhx_nn : 0 ≤ h * x := mul_nonneg hh_pos.le hx.1
  have h_tot : |∫ y, (u (t + h) y - u t x) ∂μ| ≤
      ((1 / 2 : ℝ) * N₂ * K₃ + K_e1 * C_bc + (1 / 6 : ℝ) * N₃ * K₄ + (1 / 2 : ℝ) * Ntt) *
        (h ^ 2 + h * x) := by
    dsimp only [f, μ, E₁, E₂] at *
    nlinarith only [ht_red, hsp_red, htri, hb_lead, hb_rx, hNtt, hhx_nn]
  exact h_tot.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
    (add_nonneg (sq_nonneg h) hhx_nn))

/-! ### Section 3: Reflection-layer moments and Situation 2 (`Ω_r`) -/

private theorem integral_linear_interval (c d a b : ℝ) :
    ∫ z in a..b, (c * z + d) = c * (b ^ 2 - a ^ 2) / 2 + d * (b - a) := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun z : ℝ ↦ c * z).intervalIntegrable
      a b) (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- First-moment estimate on the negative-drift reflection strip `diffusionReflectionLayer b σ h`:
`|𝔼_x[ΔX_k] - b(x) h| ≤ C * (h * x + h ^ 2)`. -/
theorem lemma_first_mom_est_reflection_layer_diffusion {b σ : ℝ → ℝ} {κ : ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ →
      ∀ {x : ℝ}, x ∈ diffusionReflectionLayer b σ h →
        |∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h| ≤ C * (h * x + h ^ 2) := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, _, hσ₁, _, _, _, _, _, hExt, _⟩ :=
    diffusionExtLayer_bounds hreg hlin
  let B_M := max |b₁| |b₂|; have hB_M : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let C := B_M ^ 2 / (6 * σ₁ ^ 2) + 1
  refine ⟨min δ₀ (σ₁ ^ 2 / (B_M ^ 2 + 1)), by positivity, C, by positivity,
    fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inr hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  let r := Real.sqrt (3 * h); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hlt : (B_M ^ 2 + 1) * h < σ₁ ^ 2 :=
    (mul_lt_mul_of_pos_left (hh.2.trans_le (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp)
  have hbh_le : |b x * h| ≤ σ x * r := by
    have hsq : (B_M * h) ^ 2 < (σ₁ * r) ^ 2 := by
      dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hlt, sq_pos_of_pos hσ₁, hh_pos, sq_nonneg B_M, sq_nonneg h]
    rw [abs_mul, abs_of_pos hh_pos]
    exact ((mul_le_mul_of_nonneg_right hbx_abs hh_pos.le).trans
      (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq).le).trans
      (mul_le_mul_of_nonneg_right hσx.1 hr_pos.le)
  obtain ⟨hx0, hgt, hle⟩ := hx
  let zs : ℝ := -(x + b x * h) / σ x
  have hzs_ge : -r ≤ zs := by dsimp only [zs]; rw [le_div_iff₀ hσ_pos]; linarith
  have hzs_le : zs ≤ r := by
    dsimp only [zs]; rw [div_le_iff₀ hσ_pos]; linarith [(abs_le.mp hbh_le).1]
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun z ↦ |x + σ x * z + b x * h|) volume u v :=
    fun u v ↦ (by fun_prop : Continuous fun z ↦ |x + σ x * z + b x * h|).intervalIntegrable u v
  have hint_left : ∫ z in (-r)..zs, |x + σ x * z + b x * h| =
      (-σ x) * (zs ^ 2 - (-r) ^ 2) / 2 + (-x - b x * h) * (zs - (-r)) :=
    (intervalIntegral.integral_congr fun z hz ↦ by
      have hz' := Set.uIcc_of_le hzs_ge ▸ hz
      have hle_z : σ x * z ≤ -(x + b x * h) := by
        have := (le_div_iff₀ hσ_pos).mp hz'.2; linarith
      rw [abs_of_nonpos (by linarith)]; ring).trans
      (integral_linear_interval (-σ x) (-x - b x * h) (-r) zs)
  have hint_right : ∫ z in zs..r, |x + σ x * z + b x * h| =
      σ x * (r ^ 2 - zs ^ 2) / 2 + (x + b x * h) * (r - zs) :=
    (intervalIntegral.integral_congr fun z hz ↦ by
      have hz' := Set.uIcc_of_le hzs_le ▸ hz
      have hge_z : -(x + b x * h) ≤ σ x * z := by
        have := (div_le_iff₀ hσ_pos).mp hz'.1; linarith
      rw [abs_of_nonneg (by linarith)]; ring).trans
      (integral_linear_interval (σ x) (x + b x * h) zs r)
  have hexact : ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h =
      (σ x * r - x - b x * h) ^ 2 / (2 * σ x * r) := by
    rw [integral_sub (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0
        (by fun_prop : ContinuousOn (fun y : ℝ ↦ y) (Set.Ici 0))) (integrable_const x),
      integral_const, integral_diffusionKernel_of_gt hb hσ hh_pos hgt
        (by fun_prop : ContinuousOn (fun y : ℝ ↦ y) (Set.Ici 0)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-r) zs) (hint zs r),
      hint_left, hint_right]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    dsimp only [zs]; field_simp [hσ_pos.ne', hr_pos.ne']; ring
  rw [hexact, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
  have hnum : (σ x * r - x - b x * h) ^ 2 ≤ B_M ^ 2 * h ^ 2 := by
    have hd_nn : 0 ≤ σ x * r - x - b x * h := by linarith
    have hd_ub : σ x * r - x - b x * h ≤ B_M * h := by
      have := mul_le_mul_of_nonneg_right (neg_le_abs (b x)) hh_pos.le
      have := mul_le_mul_of_nonneg_right hbx_abs hh_pos.le
      linarith
    exact (pow_le_pow_left₀ hd_nn hd_ub 2).trans_eq (by ring)
  have hden_x : 6 * σ₁ ^ 2 * h ≤ 2 * σ x * r * x := by
    have hr2 : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
    have hx_ge : σ₁ * r ≤ x := (mul_le_mul_of_nonneg_right hσx.1 hr_pos.le).trans hgt.le
    have h2 : 2 * σ₁ * r ≤ 2 * σ x * r := by gcongr; exact hσx.1
    nlinarith only [mul_le_mul h2 hx_ge (by positivity) (by positivity), hr2]
  have hmain : (σ x * r - x - b x * h) ^ 2 / (2 * σ x * r) ≤
      (B_M ^ 2 / (6 * σ₁ ^ 2)) * (h * x) := by
    rw [div_le_iff₀ (by positivity)]
    calc (σ x * r - x - b x * h) ^ 2 ≤ B_M ^ 2 * h ^ 2 := hnum
      _ = (B_M ^ 2 / (6 * σ₁ ^ 2)) * h * (6 * σ₁ ^ 2 * h) := by field_simp [hσ₁.ne']
      _ ≤ (B_M ^ 2 / (6 * σ₁ ^ 2)) * h * (2 * σ x * r * x) :=
          mul_le_mul_of_nonneg_left hden_x (by positivity)
      _ = B_M ^ 2 / (6 * σ₁ ^ 2) * (h * x) * (2 * σ x * r) := by ring
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg h)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
      (add_nonneg (mul_nonneg hh_pos.le hx0) (sq_nonneg h))))

private theorem integral_poly4_unifStep {h : ℝ} (hh : 0 < h) (a₄ a₃ a₂ a₁ a₀ : ℝ) :
    ∫ z, (a₄ * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) ∂unifStep h =
      a₄ * ((9 / 5 : ℝ) * h ^ 2) + a₂ * h + a₀ := by
  have _ := isProbabilityMeasure_unifStep hh
  have hi : ∀ k : ℕ, Integrable (fun z : ℝ ↦ z ^ k) (unifStep h) := fun k ↦
    integrable_unifStep_of_continuousOn _ (by fun_prop)
  have h4 : Integrable (fun z : ℝ ↦ a₄ * z ^ 4) (unifStep h) := (hi 4).const_mul a₄
  have h3 : Integrable (fun z : ℝ ↦ a₃ * z ^ 3) (unifStep h) := (hi 3).const_mul a₃
  have h2 : Integrable (fun z : ℝ ↦ a₂ * z ^ 2) (unifStep h) := (hi 2).const_mul a₂
  have h1 : Integrable (fun z : ℝ ↦ a₁ * z) (unifStep h) :=
    integrable_unifStep_of_continuousOn _ (by fun_prop)
  have h0 : Integrable (fun _ : ℝ ↦ a₀) (unifStep h) := integrable_const a₀
  have h43 : Integrable (fun z : ℝ ↦ a₄ * z ^ 4 + a₃ * z ^ 3) (unifStep h) := h4.add h3
  have h432 : Integrable (fun z : ℝ ↦ a₄ * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2) (unifStep h) :=
    h43.add h2
  have h4321 : Integrable (fun z : ℝ ↦ a₄ * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z)
      (unifStep h) := h432.add h1
  rw [integral_add h4321 h0, integral_add h432 h1, integral_add h43 h2, integral_add h4 h3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, unifStep_moment_four hh, unifStep_moment_three hh,
    unifStep_moment_two hh, unifStep_moment_one hh]
  simp

private theorem second_mom_est_reflection_layer {b σ : ℝ → ℝ} {κ : ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ →
      ∀ {x : ℝ}, x ∈ diffusionReflectionLayer b σ h →
        |∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x - σ x ^ 2 * h| ≤
          C * (h * x + h ^ 2) := by
  obtain ⟨δ₀, _, r₀, hr₀, b₁, b₂, _, _, _, _, _, _, _, _, hExt, _⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨δ₁, _, C₁, hC₁, hMom1⟩ :=
    lemma_first_mom_est_reflection_layer_diffusion (κ := κ) hreg hlin hb hσ
  let B_M := max |b₁| |b₂|
  let C := B_M ^ 2 + 2 * r₀ * C₁ + 1
  refine ⟨min δ₀ δ₁, by positivity, C, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  obtain ⟨hx_r₀, hbx, _⟩ := hExt ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩ (Or.inr hx)
  have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hgt : σ x * Real.sqrt (3 * h) < x := hx.2.1
  let w : ℝ → ℝ := fun z ↦ x + σ x * z + b x * h
  have hm_abs : Measurable fun z ↦ |w z| := by fun_prop
  have hi_w1 : Integrable (fun z ↦ (w z - x) ^ 2) (unifStep h) :=
    integrable_unifStep_of_continuousOn _ (by fun_prop)
  have hi_w2 : Integrable (fun z ↦ |w z| - x) (unifStep h) :=
    integrable_unifStep_of_continuousOn _ (by fun_prop)
  have hi_w3 : Integrable (fun z ↦ σ x * z + b x * h) (unifStep h) :=
    integrable_unifStep_of_continuousOn _ (by fun_prop)
  have hi_diff : Integrable (fun z ↦ (|w z| - x) - (σ x * z + b x * h)) (unifStep h) :=
    hi_w2.sub hi_w3
  have hi_2x : Integrable (fun z ↦ 2 * x * ((|w z| - x) - (σ x * z + b x * h))) (unifStep h) :=
    hi_diff.const_mul (2 * x)
  have hE1 : ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x = ∫ z, (|w z| - x) ∂unifStep h := by
    rw [diffusionKernel_apply_of_gt hgt, integral_map hm_abs.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ y - x).aestronglyMeasurable]
  have hE2 : ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x =
      ∫ z, (|w z| - x) ^ 2 ∂unifStep h := by
    rw [diffusionKernel_apply_of_gt hgt, integral_map hm_abs.aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ (y - x) ^ 2).aestronglyMeasurable]
  have hquad : ∫ z, (w z - x) ^ 2 ∂unifStep h = σ x ^ 2 * h + (b x * h) ^ 2 := by
    rw [show (fun z ↦ (w z - x) ^ 2) = fun z ↦
        0 * z ^ 4 + 0 * z ^ 3 + σ x ^ 2 * z ^ 2 + (2 * σ x * (b x * h)) * z + (b x * h) ^ 2 from
        funext fun z ↦ by dsimp only [w]; ring,
      integral_poly4_unifStep hh_pos]; ring
  have hlin_z : ∫ z, (σ x * z + b x * h) ∂unifStep h = b x * h := by
    rw [show (fun z ↦ σ x * z + b x * h) =
        fun z ↦ 0 * z ^ 4 + 0 * z ^ 3 + 0 * z ^ 2 + σ x * z + b x * h from
        funext fun _ ↦ by ring,
      integral_poly4_unifStep hh_pos]; ring
  have hid : ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x - σ x ^ 2 * h =
      (b x * h) ^ 2 - 2 * x * (∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h) := by
    rw [hE2, hE1, show (fun z ↦ (|w z| - x) ^ 2) =
        fun z ↦ (w z - x) ^ 2 - 2 * x * ((|w z| - x) - (σ x * z + b x * h)) from
        funext fun z ↦ by dsimp only [w]; nlinarith only [sq_abs (x + σ x * z + b x * h)],
      integral_sub hi_w1 hi_2x, integral_const_mul,
      integral_sub hi_w2 hi_w3, hquad, hlin_z]; ring
  rw [hid]
  have hb2 : (b x * h) ^ 2 ≤ B_M ^ 2 * (h * x + h ^ 2) := by
    have h1 : (b x * h) ^ 2 ≤ B_M ^ 2 * h ^ 2 := by
      rw [mul_pow, ← sq_abs (b x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbx_abs 2) (sq_nonneg h)
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hh_pos.le hx.1))
      (sq_nonneg B_M))
  have hm1 := hMom1 ⟨hh_pos, hh.2.trans_le (min_le_right _ _)⟩ hx
  have hx_m1 : |2 * x * (∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h)| ≤
      2 * r₀ * C₁ * (h * x + h ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hx.1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx_r₀.2 zero_le_two) hm1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h_tot : |(b x * h) ^ 2 -
      2 * x * (∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x - b x * h)| ≤
      (B_M ^ 2 + 2 * r₀ * C₁) * (h * x + h ^ 2) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith only [hb2, hx_m1])
  exact h_tot.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
    (add_nonneg (mul_nonneg hh_pos.le hx.1) (sq_nonneg h)))

/-- Local one-step error estimate on `diffusionReflectionLayer b σ h` in Situation 2
(holds unconditionally for all `b 0`):
`|𝔼_x[u(t + h, X_{k+1}) - u(t, x)]| ≤ C * (h ^ 2 + h * x)`. -/
theorem thm_local_err_cont_scheme_diffusion_ring {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ)
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ C > 0, ∀ {t h x : ℝ}, 0 ≤ t → h ∈ Set.Ioo 0 δ → t + h ≤ T →
      x ∈ diffusionReflectionLayer b σ h →
      |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤ C * (h ^ 2 + h * x) := by
  obtain ⟨δ₁, _, C₁, _, hMom1⟩ :=
    lemma_first_mom_est_reflection_layer_diffusion (κ := κ) hreg hlin hb hσ
  obtain ⟨δ₂, _, C₂, _, hMom2⟩ := second_mom_est_reflection_layer (κ := κ) hreg hlin hb hσ
  obtain ⟨δ₃, _, K₄, _, hMom3⟩ :=
    lemma_3rd_abs_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ
  obtain ⟨M₁, hM₁⟩ := hsp 1 (by simp); obtain ⟨M₂, hM₂⟩ := hsp 2 (by simp)
  obtain ⟨M₃, hM₃⟩ := hsp 3 (by simp); obtain ⟨Mtt, hMtt⟩ := htm
  let N₁ := max M₁ 0; let N₂ := max M₂ 0; let N₃ := max M₃ 0; let Ntt := max Mtt 0
  have hN₁ : 0 ≤ N₁ := le_max_right _ _; have hN₂ : 0 ≤ N₂ := le_max_right _ _
  have hN₃ : 0 ≤ N₃ := le_max_right _ _; have hNtt : 0 ≤ Ntt := le_max_right _ _
  let C := N₁ * C₁ + (1 / 2 : ℝ) * N₂ * C₂ + (1 / 6 : ℝ) * N₃ * K₄ + (1 / 2 : ℝ) * Ntt + 1
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, C, by positivity,
    fun {t h x} ht0 hh htT hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have ht' : t + h ∈ Set.Icc 0 T := ⟨by linarith, htT⟩
  let f := u (t + h); let μ := diffusionKernel b σ κ h hb hσ x
  have ht_red := diffusion_time_reduction (Mtt := Ntt) hT ht0 hh_pos htT hx.1 hb hσ hsol
    (fun s hs z hz ↦ (hMtt s hs z hz).trans (le_max_left Mtt 0))
  have hsp_red := diffusion_spatial_order2 (κ := κ) (b := b) (σ := σ) (M3 := N₃) hh_pos hx.1
    hb hσ ((hsol.1 (t + h) ht').of_le (by norm_num))
    (fun z hz ↦ (hM₃ (t + h) ht' z hz).trans (le_max_left M₃ 0))
  have hf1 : |derivWithin f (Set.Ici 0) x| ≤ N₁ := by
    rw [← iteratedDerivWithin_one]; exact (hM₁ (t + h) ht' x hx.1).trans (le_max_left M₁ 0)
  have hf2 : |iteratedDerivWithin 2 f (Set.Ici 0) x| ≤ N₂ :=
    (hM₂ (t + h) ht' x hx.1).trans (le_max_left M₂ 0)
  have hb1 : |derivWithin f (Set.Ici 0) x * (∫ y, (y - x) ∂μ - b x * h)| ≤
      N₁ * C₁ * (h ^ 2 + h * x) := by
    rw [abs_mul]
    exact (mul_le_mul hf1 (hMom1 ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩ hx)
      (abs_nonneg _) hN₁).trans_eq (by ring)
  have hb2 : |(1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
      (∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h)| ≤ (1 / 2 : ℝ) * N₂ * C₂ * (h ^ 2 + h * x) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hf2 (by positivity))
      (hMom2 ⟨hh_pos, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ hx)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb3 : (1 / 6 : ℝ) * N₃ * ∫ y, |y - x| ^ 3 ∂μ ≤
      (1 / 6 : ℝ) * N₃ * K₄ * (h ^ 2 + h * x) :=
    (mul_le_mul_of_nonneg_left
      (hMom3 ⟨hh_pos, hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ (Or.inr hx))
      (by positivity)).trans_eq (by ring)
  have hb_lead := (abs_add_le _ _).trans (add_le_add hb1 hb2)
  have htri := abs_sub_le (∫ y, (f y - f x) ∂μ - h * generator b σ f x)
    (derivWithin f (Set.Ici 0) x * (∫ y, (y - x) ∂μ - b x * h) +
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
        (∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h)) 0
  simp only [sub_zero] at htri
  have hhx_nn : 0 ≤ h * x := mul_nonneg hh_pos.le hx.1
  have h_tot : |∫ y, (u (t + h) y - u t x) ∂μ| ≤
      (N₁ * C₁ + (1 / 2 : ℝ) * N₂ * C₂ + (1 / 6 : ℝ) * N₃ * K₄ + (1 / 2 : ℝ) * Ntt) *
        (h ^ 2 + h * x) := by
    dsimp only [f, μ] at *
    nlinarith only [ht_red, hsp_red, htri, hb_lead, hb3, hNtt, hhx_nn]
  exact h_tot.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [])
    (add_nonneg (sq_nonneg h) hhx_nn))

/-! ### Section 4: Resonant case `b(0) = σ(0)^2 / (2κ)` — Situation 3 -/

/-- Boundary-layer first-moment estimate in the resonant case `b 0 = σ 0 ^ 2 / (2 * κ)`:
`|𝔼_x[ΔX_k] - h * b x| ≤ C * (h * x + h ^ 2)` on `diffusionBoundaryLayer σ h`. -/
theorem lemma_1st_2nd_mom_combination_generator_diffusion_special {b σ : ℝ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hspec : b 0 = σ 0 ^ 2 / (2 * κ)) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ →
      ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
        |(∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x) - h * b x| ≤ C * (h * x + h ^ 2) := by
  obtain ⟨δ₀, _, r₀, hr₀, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, hbcd, hσcd, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨δ₁, _, hlam_unit⟩ := lemma_bound_on_lambda_diffusion hκ hreg hlin
  obtain ⟨δ₂, _, C₁, _, hE1⟩ := lemma_1st_mom_diffusion hκ hreg hlin hb hσ
  let g : ℝ → ℝ := fun y ↦ σ y ^ 2 - 2 * κ * b y
  have hg_cd : ContDiffOn ℝ 2 g (Set.Icc 0 r₀) :=
    (hσcd.pow 2).sub (contDiffOn_const.mul hbcd)
  obtain ⟨Dg, hDg, hg_deriv⟩ := contDiffOn_derivWithin_bound hr₀ hg_cd
  let B_M := max |b₁| |b₂|; have hB_M : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let C := C₁ + 2 * σ₂ ^ 2 * Dg / (κ * σ₁ ^ 2) + 1
  refine ⟨min (min δ₀ δ₁) (min δ₂ (σ₁ ^ 2 / (12 * B_M ^ 2 + 1))), by positivity, C,
    by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  obtain ⟨hh0, hh1, hh2, _⟩ := mem_ioo_min4 hh
  obtain ⟨hx_r₀, hbx, hσx⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  let r := Real.sqrt (3 * h); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h2BM : 2 * B_M * r ≤ σ₁ := by
    have h12 : 12 * B_M ^ 2 * h ≤ σ₁ ^ 2 := (by nlinarith :
      12 * B_M ^ 2 * h ≤ (12 * B_M ^ 2 + 1) * h).trans ((mul_le_mul_of_nonneg_left
        (hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
        (by positivity)).trans_eq (by field_simp))
    exact le_of_pow_le_pow_left₀ two_ne_zero hσ₁.le (by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [h12, hh_pos])
  have hden_pos : 0 < ((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h :=
    lt_of_lt_of_le (by positivity) (diffusionLambda_den_ge hκ hσ₁ hh_pos hbx_abs hσx h2BM)
  let lam := diffusionLambda b σ κ h x
  let A_h := lam * x ^ 2 / (2 * r * σ x) + σ x * lam * r / 2 + lam * b x * h - x
  have hlam_mul : lam * (((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h) =
      ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h := by
    dsimp only [lam, r]; rw [diffusionLambda_def]; exact div_mul_cancel₀ _ hden_pos.ne'
  have halg : 2 * κ * σ x ^ 2 * (A_h - h * b x) =
      (1 - lam) * (σ x ^ 2 * h + x ^ 2) * g x := by
    have key : (((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
        (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h) *
        (2 * κ * σ x ^ 2 * (A_h - h * b x) - (1 - lam) * (σ x ^ 2 * h + x ^ 2) * g x) =
      (lam * (((κ * σ x) / r + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
        (σ x) ^ 3 * κ * r + (σ x) ^ 4 * h) -
        (((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h)) *
        (κ * σ x * x ^ 2 / r + κ * σ x ^ 3 * r + 2 * κ * σ x ^ 2 * b x * h +
          (σ x ^ 2 * h + x ^ 2) * ((σ x) ^ 2 - 2 * κ * b x)) := by
      dsimp only [A_h, g]; field_simp [hr_pos.ne', hσ_pos.ne']; ring
    rw [hlam_mul, sub_self, zero_mul] at key
    linarith [(mul_eq_zero.mp key).resolve_left hden_pos.ne']
  have hg_bnd : |g x| ≤ Dg * x := by
    have hsub : uIcc 0 x ⊆ Set.Icc 0 r₀ := by
      rw [uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx_r₀.2
    have hb := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Icc hr₀) (n := 0)
      (hg_cd.of_le (by norm_num)) hsub (fun y hy ↦ by
        rw [iteratedDerivWithin_one]; exact hg_deriv y (hsub hy))
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [hspec]; field_simp [hκ.ne']; ring
    rw [taylor_within_zero_eval, hg0, sub_zero, sub_zero, abs_of_nonneg hx.1] at hb
    simpa using hb
  have hlu := hlam_unit hh1 hx
  have hx2 : x ^ 2 ≤ 3 * σ₂ ^ 2 * h := (pow_le_pow_left₀ hx.1 (hBnd hh0 hx) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  have hAh_bnd : |A_h - h * b x| ≤ (2 * σ₂ ^ 2 * Dg / (κ * σ₁ ^ 2)) * (h * x) := by
    have h2k_ge : 2 * κ * σ₁ ^ 2 ≤ 2 * κ * σ x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ₁.le hσx.1 2) (by positivity)
    have hnum_le : |(1 - lam) * (σ x ^ 2 * h + x ^ 2) * g x| ≤ 4 * σ₂ ^ 2 * Dg * (h * x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlu.2),
        abs_of_nonneg (by positivity)]
      have h1 : (1 - lam) * (σ x ^ 2 * h + x ^ 2) ≤ 4 * σ₂ ^ 2 * h :=
        (mul_le_of_le_one_left (by positivity) (by linarith [hlu.1])).trans
          (by nlinarith [pow_le_pow_left₀ hσ_pos.le hσx.2 2, hx2, hh_pos])
      exact (mul_le_mul h1 hg_bnd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have heq_abs : (2 * κ * σ x ^ 2) * |A_h - h * b x| =
        |(1 - lam) * (σ x ^ 2 * h + x ^ 2) * g x| := by
      rw [← abs_of_pos (by positivity : 0 < 2 * κ * σ x ^ 2), ← abs_mul, halg]
    have hmul : (2 * κ * σ₁ ^ 2) * |A_h - h * b x| ≤ 4 * σ₂ ^ 2 * Dg * (h * x) :=
      (mul_le_mul_of_nonneg_right h2k_ge (abs_nonneg _)).trans (heq_abs.le.trans hnum_le)
    exact ((le_div_iff₀' (by positivity : 0 < 2 * κ * σ₁ ^ 2)).mpr hmul).trans_eq
      (by field_simp [hκ.ne', hσ₁.ne']; ring)
  let E₁ := ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x
  have h1 : |E₁ - A_h| ≤ C₁ * (h * x + h ^ 2) := hE1 hh2 hx
  have htri : |E₁ - h * b x| ≤ |E₁ - A_h| + |A_h - h * b x| := by
    simpa [sub_add_sub_cancel] using abs_add_le (E₁ - A_h) (A_h - h * b x)
  have hnn : 0 ≤ h * x + h ^ 2 := add_nonneg (mul_nonneg hh_pos.le hx.1) (sq_nonneg h)
  have h_tot : |E₁ - h * b x| ≤ (C₁ + 2 * σ₂ ^ 2 * Dg / (κ * σ₁ ^ 2)) * (h * x + h ^ 2) := by
    nlinarith only [htri, h1, hAh_bnd, sq_nonneg h,
      (by positivity : 0 ≤ 2 * σ₂ ^ 2 * Dg / (κ * σ₁ ^ 2))]
  exact h_tot.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only []) hnn)

/-- Local one-step error estimate on `diffusionExtLayer b σ h` in Situation 3
(`b 0 = σ 0 ^ 2 / (2 * κ)`): `|𝔼_x[u(t + h, X_{k+1}) - u(t, x)]| ≤ C * (h ^ 2 + h * x)`. -/
theorem thm_local_err_cont_scheme_diffusion_special {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hspec : b 0 = σ 0 ^ 2 / (2 * κ))
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ C > 0, ∀ {t h x : ℝ}, 0 ≤ t → h ∈ Set.Ioo 0 δ → t + h ≤ T →
      x ∈ diffusionExtLayer b σ h →
      |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤ C * (h ^ 2 + h * x) := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  obtain ⟨δ₁, _, C₁, _, hMom1⟩ :=
    lemma_1st_2nd_mom_combination_generator_diffusion_special hκ hreg hlin hb hσ hspec
  obtain ⟨δ₂, _, K₄, _, hMom3⟩ :=
    lemma_3rd_abs_mom_order_negative_drifted_diffusion hκ hreg hlin hb hσ
  obtain ⟨δ_r, _, C_r, hC_r, hRing⟩ :=
    thm_local_err_cont_scheme_diffusion_ring hκ hT hreg hlin hb hσ hsol hsp htm
  obtain ⟨_, _, _, _, hσ0, _⟩ := hreg
  obtain ⟨M₁, hM₁⟩ := hsp 1 (by simp); obtain ⟨M₃, hM₃⟩ := hsp 3 (by simp)
  obtain ⟨Mtt, hMtt⟩ := htm
  let N₁ := max M₁ 0; let N₃ := max M₃ 0; let Ntt := max Mtt 0
  have hN₁ : 0 ≤ N₁ := le_max_right _ _; have hN₃ : 0 ≤ N₃ := le_max_right _ _
  have hNtt : 0 ≤ Ntt := le_max_right _ _
  let B_M := max |b₁| |b₂|; have hB_M : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  let C_b := N₁ * C₁ + (1 / 2 : ℝ) * N₃ * (7 * σ₂ ^ 2 + 2 * B_M ^ 2) +
    (1 / 6 : ℝ) * N₃ * K₄ + (1 / 2 : ℝ) * Ntt + 1
  let C := max C_b C_r
  refine ⟨min (min δ₀ δ₁) (min δ₂ (min δ_r 1)), by positivity, C,
    lt_of_lt_of_le hC_r (le_max_right _ _), fun {t h x} ht0 hh htT hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  obtain ⟨hh0, hh1, hh2, hh_r, hh1'⟩ := mem_ioo_min5 hh
  rcases hx with hx_b | hx_r
  · have hh_le1 : h ≤ 1 := hh1'.2.le
    have ht' : t + h ∈ Set.Icc 0 T := ⟨by linarith, htT⟩
    let f := u (t + h); let μ := diffusionKernel b σ κ h hb hσ x
    have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
    obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx_b)
    have hbx_abs := abs_le_max_of_mem_Icc hbx
    have hσ_abs : |σ x| ≤ σ₂ := abs_of_nonneg (hσ₁.le.trans hσx.1) |>.trans_le hσx.2
    have ht_red := diffusion_time_reduction (Mtt := Ntt) hT ht0 hh_pos htT hx_b.1 hb hσ hsol
      (fun s hs z hz ↦ (hMtt s hs z hz).trans (le_max_left Mtt 0))
    have hsp_red := diffusion_spatial_order2 (κ := κ) (b := b) (σ := σ) (M3 := N₃) hh_pos hx_b.1
      hb hσ ((hsol.1 (t + h) ht').of_le (by norm_num))
      (fun z hz ↦ (hM₃ (t + h) ht' z hz).trans (le_max_left M₃ 0))
    have hf2_zero : iteratedDerivWithin 2 f (Set.Ici 0) 0 = 0 := by
      have hbc := (stickyBC_iff b σ κ f).mp (hsol.2.2.2 (t + h) ht')
      rw [show derivWithin (fun y ↦ derivWithin f (Set.Ici 0) y) (Set.Ici 0) 0 =
        iteratedDerivWithin 2 f (Set.Ici 0) 0 by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one], hspec] at hbc
      have hmul0 : κ * (σ 0) ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) 0 = 0 := by
        have h2k : (2 * κ : ℝ) ≠ 0 := by positivity
        field_simp [h2k] at hbc
        nlinarith only [hbc]
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_pos hκ (sq_pos_of_pos hσ0)).ne'
    have hf2_x : |iteratedDerivWithin 2 f (Set.Ici 0) x| ≤ N₃ * x := by
      have hf2_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f (Set.Ici 0)) (Set.Ici 0) :=
        contDiffOn_iteratedDerivWithin (uniqueDiffOn_Ici 0) (m := 2) (k := 1)
          ((hsol.1 (t + h) ht').of_le (by norm_num : ((1 + 2 : ℕ) : WithTop ℕ∞) ≤ 4))
      have hb := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Ici 0) (n := 0) (M := N₃) hf2_cd
        (uIcc_subset_Ici_of_nonneg le_rfl hx_b.1) fun z hz ↦ by
          rw [iteratedDerivWithin_add_eq 1 2 f]
          exact (hM₃ (t + h) ht' z (uIcc_subset_Ici_of_nonneg le_rfl hx_b.1 hz)).trans
            (le_max_left M₃ 0)
      rw [taylor_within_zero_eval, hf2_zero, sub_zero, sub_zero, abs_of_nonneg hx_b.1] at hb
      simpa using hb
    have hE2_le : ∫ y, (y - x) ^ 2 ∂μ ≤ (6 * σ₂ ^ 2 + 2 * B_M ^ 2) * h := by
      have h_abs : ∀ y ∈ Set.Icc 0 (x + |σ x| * Real.sqrt (3 * h) + |b x| * h),
          (y - x) ^ 2 ≤ (σ₂ * Real.sqrt (3 * h) + B_M * h) ^ 2 := fun y hy ↦
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith only [hy.1, hBnd hh0 hx_b, mul_nonneg hB_M hh_pos.le,
              mul_nonneg hσ₂.le (Real.sqrt_nonneg (3 * h))],
            (by linarith only [hy.2] : y - x ≤ |σ x| * Real.sqrt (3 * h) + |b x| * h).trans
              (add_le_add (mul_le_mul_of_nonneg_right hσ_abs (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_right hbx_abs hh_pos.le))⟩) 2)
      have h_int := integral_mono_ae (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos
        hx_b.1 (by fun_prop : ContinuousOn (fun y : ℝ ↦ (y - x) ^ 2) (Set.Ici 0)))
        (integrable_const (μ := μ) _)
        ((diffusionKernel_ae_mem_Icc hb hσ hh_pos hx_b.1).mono h_abs)
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        at h_int
      have hbh2 : B_M ^ 2 * h ^ 2 ≤ B_M ^ 2 * h :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hh_pos, hh_le1] : h ^ 2 ≤ h) (sq_nonneg B_M)
      dsimp only [μ] at h_int ⊢
      nlinarith only [h_int, sq_nonneg (σ₂ * Real.sqrt (3 * h) - B_M * h),
        Real.sq_sqrt (by positivity : 0 ≤ 3 * h), hbh2]
    have hE2_sub : |∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h| ≤ (7 * σ₂ ^ 2 + 2 * B_M ^ 2) * h := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        abs_of_nonneg (mul_nonneg (sq_nonneg _) hh_pos.le)]
      have hσ2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hσ₁.le.trans hσx.1) hσx.2 2) hh_pos.le
      linarith only [hE2_le, hσ2]
    have hf1 : |derivWithin f (Set.Ici 0) x| ≤ N₁ := by
      rw [← iteratedDerivWithin_one]
      exact (hM₁ (t + h) ht' x hx_b.1).trans (le_max_left M₁ 0)
    have hb1 : |derivWithin f (Set.Ici 0) x * (∫ y, (y - x) ∂μ - b x * h)| ≤
        N₁ * C₁ * (h ^ 2 + h * x) := by
      rw [abs_mul, show b x * h = h * b x by ring]
      exact (mul_le_mul hf1 (hMom1 hh1 hx_b) (abs_nonneg _) hN₁).trans_eq (by ring)
    have hb2 : |(1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
        (∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h)| ≤
        (1 / 2 : ℝ) * N₃ * (7 * σ₂ ^ 2 + 2 * B_M ^ 2) * (h ^ 2 + h * x) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hc7 : 0 ≤ 7 * σ₂ ^ 2 + 2 * B_M ^ 2 := by positivity
      have hm := (mul_le_mul (mul_le_mul_of_nonneg_left hf2_x (by positivity)) hE2_sub
        (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hN₃ hx_b.1))).trans_eq
        (by ring : (1 / 2 : ℝ) * (N₃ * x) * ((7 * σ₂ ^ 2 + 2 * B_M ^ 2) * h) =
          (1 / 2 : ℝ) * N₃ * (7 * σ₂ ^ 2 + 2 * B_M ^ 2) * (h * x))
      exact hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg h))
        (mul_nonneg (mul_nonneg (by norm_num) hN₃) hc7))
    have hb3 : (1 / 6 : ℝ) * N₃ * ∫ y, |y - x| ^ 3 ∂μ ≤
        (1 / 6 : ℝ) * N₃ * K₄ * (h ^ 2 + h * x) :=
      (mul_le_mul_of_nonneg_left (hMom3 hh2 (Or.inl hx_b)) (by positivity)).trans_eq (by ring)
    have hb_lead := (abs_add_le _ _).trans (add_le_add hb1 hb2)
    have htri := abs_sub_le (∫ y, (f y - f x) ∂μ - h * generator b σ f x)
      (derivWithin f (Set.Ici 0) x * (∫ y, (y - x) ∂μ - b x * h) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
          (∫ y, (y - x) ^ 2 ∂μ - σ x ^ 2 * h)) 0
    simp only [sub_zero] at htri
    have hhx_nn : 0 ≤ h * x := mul_nonneg hh_pos.le hx_b.1
    have h_tot : |∫ y, (u (t + h) y - u t x) ∂μ| ≤ C_b * (h ^ 2 + h * x) := by
      dsimp only [f, μ, C_b] at *
      nlinarith only [ht_red, hsp_red, htri, hb_lead, hb3, hNtt, hhx_nn, sq_nonneg h]
    exact h_tot.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (sq_nonneg h) hhx_nn))
  · exact (hRing ht0 hh_r htT hx_r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (sq_nonneg h) (mul_nonneg hh_pos.le hx_r.1)))

/-! ### Section 5: General local error (Theorem 4.3) and Corollary 4.3.1 -/

private theorem ext_step_nonneg {b σ : ℝ → ℝ} {r₀ σstar L h x z : ℝ}
    (hr₀ : 0 < r₀) (hσstar : 0 < σstar) (hL : 0 < L)
    (hσ_ge : ∀ y ∈ Set.Icc 0 r₀, σstar ≤ σ y)
    (hgrowth : ∀ y : ℝ, 0 ≤ y → |b y| + |σ y| ≤ L * (1 + y))
    (hh_pos : 0 < h) (h_small : L * (1 + 1 / r₀) * (Real.sqrt (3 * h) + h) ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hx_not : x ∉ diffusionExtLayer b σ h)
    (hz : z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h))) :
    σ x * Real.sqrt (3 * h) < x ∧ 0 ≤ x + σ x * z + b x * h := by
  have hgt : σ x * Real.sqrt (3 * h) < x :=
    lt_of_not_ge fun hle ↦ hx_not (Or.inl ⟨hx0, hle⟩)
  refine ⟨hgt, ?_⟩
  rcases le_or_gt x r₀ with hxr | hxr
  · have hσ_pos : 0 < σ x := hσstar.trans_le (hσ_ge x ⟨hx0, hxr⟩)
    have hrefl : 0 < x - σ x * Real.sqrt (3 * h) + b x * h :=
      lt_of_not_ge fun hle ↦ hx_not (Or.inr ⟨hx0, hgt, hle⟩)
    have hmul : -σ x * Real.sqrt (3 * h) ≤ σ x * z := by
      have := mul_le_mul_of_nonneg_left hz.1 hσ_pos.le; linarith
    linarith
  · have h1x : 1 + x ≤ (1 + 1 / r₀) * x := by
      have h1 : 1 ≤ x / r₀ := (one_le_div hr₀).mpr hxr.le
      have h2 : (1 + 1 / r₀) * x = x + x / r₀ := by ring
      linarith
    have h_abs : |σ x * z + b x * h| ≤
        (|b x| + |σ x|) * (Real.sqrt (3 * h) + h) := by
      have h1 := (abs_add_le (σ x * z) (b x * h)).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_pos hh_pos])
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg (σ x))
      nlinarith [h1, h2, abs_nonneg (b x), abs_nonneg (σ x), Real.sqrt_nonneg (3 * h), hh_pos.le]
    have h_half : |σ x * z + b x * h| ≤ x / 2 := by
      have hsn : 0 ≤ Real.sqrt (3 * h) + h := add_nonneg (Real.sqrt_nonneg _) hh_pos.le
      calc |σ x * z + b x * h|
          ≤ L * (1 + x) * (Real.sqrt (3 * h) + h) :=
            h_abs.trans (mul_le_mul_of_nonneg_right (hgrowth x hx0) hsn)
        _ ≤ L * ((1 + 1 / r₀) * x) * (Real.sqrt (3 * h) + h) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x hL.le) hsn
        _ = x * (L * (1 + 1 / r₀) * (Real.sqrt (3 * h) + h)) := by ring
        _ ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left h_small hx0
        _ = x / 2 := by ring
    linarith [(abs_le.mp h_half).1, hx0]

private theorem ext_moment_pow {b σ : ℝ → ℝ} {κ h : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) {x : ℝ}
    (hgt : σ x * Real.sqrt (3 * h) < x)
    (hnn : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), 0 ≤ x + σ x * z + b x * h)
    (m : ℕ) :
    ∫ y, (y - x) ^ m ∂diffusionKernel b σ κ h hb hσ x =
      ∫ z, (σ x * z + b x * h) ^ m ∂unifStep h := by
  rw [diffusionKernel_apply_of_gt hgt, integral_map
    (by fun_prop : Measurable fun z ↦ |x + σ x * z + b x * h|).aemeasurable
    (by fun_prop : Continuous fun y : ℝ ↦ (y - x) ^ m).aestronglyMeasurable]
  refine integral_congr_ae ((ae_mem_Icc_unifStep hh).mono fun z hz ↦ ?_)
  dsimp only; rw [abs_of_nonneg (hnn z hz)]; ring

private theorem one_add_pow_four_le {x : ℝ} : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := by
  have hq : 0 ≤ 7 * (x + 5 / 7) ^ 2 + 24 / 7 := by positivity
  have hid : 8 * (1 + x ^ 4) - (1 + x) ^ 4 =
      (x - 1) ^ 2 * (7 * (x + 5 / 7) ^ 2 + 24 / 7) := by ring
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) hq]

/-- Classical decidability of membership in `diffusionExtLayer b σ h` for piecewise bounds. -/
instance instDecidableMemDiffusionExtLayer (b σ : ℝ → ℝ) (h x : ℝ) :
    Decidable (x ∈ diffusionExtLayer b σ h) :=
  Classical.propDecidable _

/-- General one-step local error estimate for the modified Euler-Maruyama scheme: `O(h^2 + h x)` on
the extended boundary layer `diffusionExtLayer b σ h` and `O(h^2 (1 + x^4))` in the exterior. -/
theorem thm_local_err_cont_scheme_diffusion_general {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ)
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ M > 0, ∀ {t h x : ℝ}, 0 ≤ t → h ∈ Set.Ioo 0 δ → t + h ≤ T → 0 ≤ x →
      |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤
        if x ∈ diffusionExtLayer b σ h then M * (h ^ 2 + h * x)
        else M * h ^ 2 * (1 + x ^ 4) := by
  have h_br : ∃ δ_br > 0, ∃ M_br > 0, ∀ {t h x : ℝ}, 0 ≤ t → h ∈ Set.Ioo 0 δ_br →
      t + h ≤ T → x ∈ diffusionExtLayer b σ h →
      |∫ y, (u (t + h) y - u t x) ∂diffusionKernel b σ κ h hb hσ x| ≤ M_br * (h ^ 2 + h * x) := by
    by_cases hspec : b 0 = σ 0 ^ 2 / (2 * κ)
    · exact thm_local_err_cont_scheme_diffusion_special hκ hT hreg hlin hb hσ hspec hsol hsp htm
    · obtain ⟨δ₁, hδ₁, C₁, hC₁, hS1⟩ :=
        thm_local_err_cont_scheme_diffusion hκ hT hreg hlin hb hσ hspec hsol hsp htm
      obtain ⟨δ₂, hδ₂, C₂, _, hS2⟩ :=
        thm_local_err_cont_scheme_diffusion_ring hκ hT hreg hlin hb hσ hsol hsp htm
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
        fun {t h x} ht0 hh htT hx ↦ ?_⟩
      rcases hx with hx_b | hx_r
      · exact (hS1 ht0 ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ htT hx_b).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (add_nonneg (sq_nonneg h) (mul_nonneg hh.1.le hx_b.1)))
      · exact (hS2 ht0 ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ htT hx_r).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (sq_nonneg h) (mul_nonneg hh.1.le hx_r.1)))
  obtain ⟨δ_br, hδ_br, M_br, hM_br, hBr⟩ := h_br
  obtain ⟨r₀, hr₀, _, _, _, σstar, hσstar, hσ_ge⟩ := hreg
  obtain ⟨L, hL, hgrowth⟩ := hlin
  obtain ⟨M₂, hM₂⟩ := hsp 2 (by simp); obtain ⟨M₃, hM₃⟩ := hsp 3 (by simp)
  obtain ⟨M₄, hM₄⟩ := hsp 4 (by simp); obtain ⟨Mtt, hMtt⟩ := htm
  let N₂ := max M₂ 0; let N₃ := max M₃ 0; let N₄ := max M₄ 0; let Ntt := max Mtt 0
  have hN₂ : 0 ≤ N₂ := le_max_right _ _; have hN₃ : 0 ≤ N₃ := le_max_right _ _
  have hN₄ : 0 ≤ N₄ := le_max_right _ _; have hNtt : 0 ≤ Ntt := le_max_right _ _
  let A := L * (1 + 1 / r₀); have hA : 0 < A := by positivity
  let η := 1 / (4 * A); have hη : 0 < η := by positivity
  let M_ext := 4 * N₂ * L ^ 2 + (16 / 3 : ℝ) * N₃ * L ^ 3 + (44 / 15 : ℝ) * N₄ * L ^ 4 +
    (1 / 2 : ℝ) * Ntt + 1
  let M := max M_br M_ext
  refine ⟨min δ_br (min 1 (min (η ^ 2 / 3) η)), by positivity, M,
    lt_of_lt_of_le hM_br (le_max_left _ _), fun {t h x} ht0 hh htT hx0 ↦ ?_⟩
  split_ifs with hx_in
  · exact (hBr ht0 ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ htT hx_in).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (sq_nonneg h) (mul_nonneg hh.1.le hx0)))
  · have hh_pos : 0 < h := hh.1
    have hh_le1 : h ≤ 1 := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h_small : A * (Real.sqrt (3 * h) + h) ≤ 1 / 2 := by
      have hr_η : Real.sqrt (3 * h) ≤ η := (Real.sqrt_le_left hη.le).mpr
        ((mul_le_mul_of_nonneg_left (hh.2.le.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) (by norm_num)).trans_eq (by ring))
      have hh_η : h ≤ η := hh.2.le.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
      calc A * (Real.sqrt (3 * h) + h) ≤ A * (2 * η) :=
            mul_le_mul_of_nonneg_left (by linarith) hA.le
        _ = 1 / 2 := by dsimp only [η]; field_simp [hA.ne']; ring
    have hpt := fun (z : ℝ) hz ↦
      ext_step_nonneg (z := z) hr₀ hσstar hL hσ_ge hgrowth hh_pos h_small hx0 hx_in hz
    have hgt : σ x * Real.sqrt (3 * h) < x :=
      (hpt 0 ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩).1
    have hnn_z : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)),
        0 ≤ x + σ x * z + b x * h := fun z hz ↦ (hpt z hz).2
    have hm1 : ∫ y, (y - x) ∂diffusionKernel b σ κ h hb hσ x = b x * h := by
      simpa only [pow_one] using (ext_moment_pow (κ := κ) hb hσ hh_pos hgt hnn_z 1).trans (by
        rw [show (fun z ↦ (σ x * z + b x * h) ^ 1) =
          fun z ↦ 0 * z ^ 4 + 0 * z ^ 3 + 0 * z ^ 2 + σ x * z + b x * h from
            funext fun _ ↦ by ring, integral_poly4_unifStep hh_pos]; ring)
    have hm2 : ∫ y, (y - x) ^ 2 ∂diffusionKernel b σ κ h hb hσ x =
        σ x ^ 2 * h + b x ^ 2 * h ^ 2 :=
      (ext_moment_pow (κ := κ) hb hσ hh_pos hgt hnn_z 2).trans (by
        rw [show (fun z ↦ (σ x * z + b x * h) ^ 2) = fun z ↦
          0 * z ^ 4 + 0 * z ^ 3 + σ x ^ 2 * z ^ 2 + (2 * σ x * (b x * h)) * z + b x ^ 2 * h ^ 2
          from funext fun _ ↦ by ring, integral_poly4_unifStep hh_pos]; ring)
    have hm3 : ∫ y, (y - x) ^ 3 ∂diffusionKernel b σ κ h hb hσ x =
        3 * b x * σ x ^ 2 * h ^ 2 + b x ^ 3 * h ^ 3 :=
      (ext_moment_pow (κ := κ) hb hσ hh_pos hgt hnn_z 3).trans (by
        rw [show (fun z ↦ (σ x * z + b x * h) ^ 3) = fun z ↦
          0 * z ^ 4 + σ x ^ 3 * z ^ 3 + (3 * b x * σ x ^ 2 * h) * z ^ 2 +
            (3 * σ x * b x ^ 2 * h ^ 2) * z + b x ^ 3 * h ^ 3
          from funext fun _ ↦ by ring, integral_poly4_unifStep hh_pos]; ring)
    have hm4 : ∫ y, (y - x) ^ 4 ∂diffusionKernel b σ κ h hb hσ x =
        (9 / 5 : ℝ) * σ x ^ 4 * h ^ 2 + 6 * b x ^ 2 * σ x ^ 2 * h ^ 3 + b x ^ 4 * h ^ 4 :=
      (ext_moment_pow (κ := κ) hb hσ hh_pos hgt hnn_z 4).trans (by
        rw [show (fun z ↦ (σ x * z + b x * h) ^ 4) = fun z ↦
          σ x ^ 4 * z ^ 4 + (4 * σ x ^ 3 * b x * h) * z ^ 3 +
            (6 * b x ^ 2 * σ x ^ 2 * h ^ 2) * z ^ 2 +
            (4 * σ x * b x ^ 3 * h ^ 3) * z + b x ^ 4 * h ^ 4
          from funext fun _ ↦ by ring, integral_poly4_unifStep hh_pos]; ring)
    have ht' : t + h ∈ Set.Icc 0 T := ⟨by linarith, htT⟩
    let f := u (t + h); let μ := diffusionKernel b σ κ h hb hσ x
    have hf_cd : ContDiffOn ℝ 4 f (Set.Ici 0) := hsol.1 (t + h) ht'
    have ht_red := diffusion_time_reduction (Mtt := Ntt) hT ht0 hh_pos htT hx0 hb hσ hsol
      (fun s hs z hz ↦ (hMtt s hs z hz).trans (le_max_left Mtt 0))
    let Rx4 : ℝ → ℝ := fun y ↦ f y - f x - derivWithin f (Set.Ici 0) x * (y - x) -
      (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 -
      (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3
    have hc_Rx4 : ContinuousOn Rx4 (Set.Ici 0) := (((hf_cd.continuousOn.sub continuousOn_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn
    have hi1 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x)) μ :=
      integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0 (by fun_prop)
    have hi2 : Integrable (fun y ↦ (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x *
        (y - x) ^ 2) μ :=
      integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0 (by fun_prop)
    have hi3 : Integrable (fun y ↦ (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x *
        (y - x) ^ 3) μ :=
      integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0 (by fun_prop)
    have hi12 : Integrable (fun y ↦ derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) μ := hi1.add hi2
    have hi123 : Integrable (fun y ↦ (derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) μ := hi12.add hi3
    have hi4 : Integrable Rx4 μ :=
      integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0 hc_Rx4
    have hgen : generator b σ f x = b x * derivWithin f (Set.Ici 0) x +
        (1 / 2 : ℝ) * (σ x) ^ 2 * iteratedDerivWithin 2 f (Set.Ici 0) x := by
      rw [generator_apply, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hsp_eq : ∫ y, (f y - f x) ∂μ - h * generator b σ f x =
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (b x ^ 2 * h ^ 2) +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x *
          (3 * b x * σ x ^ 2 * h ^ 2 + b x ^ 3 * h ^ 3) + ∫ y, Rx4 y ∂μ := by
      rw [show (fun y ↦ f y - f x) = fun y ↦ ((derivWithin f (Set.Ici 0) x * (y - x) +
          (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2) +
          (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) + Rx4 y from
          funext fun y ↦ by dsimp only [Rx4]; ring,
        integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, hgen]
      dsimp only [μ]; rw [hm1, hm2, hm3]; ring
    have hb_Rx4 : |∫ y, Rx4 y ∂μ| ≤
        (1 / 24 : ℝ) * N₄ * ((9 / 5 : ℝ) * σ x ^ 4 * h ^ 2 +
          6 * b x ^ 2 * σ x ^ 2 * h ^ 3 + b x ^ 4 * h ^ 4) := by
      have hi_b : Integrable (fun y ↦ (1 / 24 : ℝ) * N₄ * (y - x) ^ 4) μ :=
        integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx0 (by fun_prop)
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi4.abs hi_b
        ((diffusionKernel_ae_nonneg hb hσ hh_pos x).mono fun y hy ↦ ?_)).trans_eq
          ((integral_const_mul _ _).trans (by dsimp only [μ]; rw [hm4])))
      dsimp only
      have hbound := abs_sub_taylorWithinEval_on_le (uniqueDiffOn_Ici 0) (n := 3) (M := N₄) hf_cd
        (uIcc_subset_Ici_of_nonneg hx0 hy) fun z hz ↦
          (hM₄ (t + h) ht' z (uIcc_subset_Ici_of_nonneg hx0 hy hz)).trans (le_max_left M₄ 0)
      have hpoly : taylorWithinEval f 3 (Set.Ici 0) x y =
          f x + derivWithin f (Set.Ici 0) x * (y - x) +
            (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 +
            (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3 := by
        rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
          taylor_within_zero_eval, iteratedDerivWithin_one]; norm_num; ring
      have hpow4 : |y - x| ^ 4 = (y - x) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hpoly, hpow4, show ((3 + 1 : ℕ)! : ℝ) = 24 by norm_num] at hbound
      rw [show Rx4 y = f y - (f x + derivWithin f (Set.Ici 0) x * (y - x) +
        (1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (y - x) ^ 2 +
        (1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x * (y - x) ^ 3) by
          dsimp only [Rx4]; ring]
      exact hbound.trans_eq (by ring)
    let S := L * (1 + x)
    have hS_nn : 0 ≤ S := by positivity
    have hbx_S : |b x| ≤ S := (le_add_of_nonneg_right (abs_nonneg _)).trans (hgrowth x hx0)
    have hσx_S : |σ x| ≤ S := (le_add_of_nonneg_left (abs_nonneg _)).trans (hgrowth x hx0)
    have h1x_le4 : ∀ k ∈ ({2, 3, 4} : Finset ℕ), (1 + x) ^ k ≤ 8 * (1 + x ^ 4) := fun k hk ↦ by
      have hge1 : 1 ≤ 1 + x := by linarith
      rcases (by simpa using hk : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
      · exact (pow_le_pow_right₀ hge1 (by omega : 2 ≤ 4)).trans one_add_pow_four_le
      · exact (pow_le_pow_right₀ hge1 (by omega : 3 ≤ 4)).trans one_add_pow_four_le
      · exact one_add_pow_four_le
    have hbx2 : b x ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs (b x)]; exact pow_le_pow_left₀ (abs_nonneg _) hbx_S 2
    have hσx2 : σ x ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs (σ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hσx_S 2
    have hh3_le : h ^ 3 ≤ h ^ 2 := by nlinarith only [hh_pos, hh_le1, sq_nonneg h]
    have hh4_le : h ^ 4 ≤ h ^ 2 := by
      nlinarith only [hh_pos, hh_le1, hh3_le, pow_nonneg hh_pos.le 3]
    have ht1 : |(1 / 2 : ℝ) * iteratedDerivWithin 2 f (Set.Ici 0) x * (b x ^ 2 * h ^ 2)| ≤
        4 * N₂ * L ^ 2 * h ^ 2 * (1 + x ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (mul_nonneg (sq_nonneg (b x)) (sq_nonneg h))]
      have hf2 := (hM₂ (t + h) ht' x hx0).trans (le_max_left M₂ 0)
      have hp2 := h1x_le4 2 (by simp)
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hf2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (mul_le_mul_of_nonneg_right hbx2 (sq_nonneg h)) (by positivity) (by positivity)
      have hS2 : S ^ 2 = L ^ 2 * (1 + x) ^ 2 := by dsimp only [S]; ring
      rw [hS2] at hm
      exact hm.trans (by
        calc (1 / 2 : ℝ) * N₂ * (L ^ 2 * (1 + x) ^ 2 * h ^ 2)
            = (1 / 2 : ℝ) * N₂ * L ^ 2 * h ^ 2 * (1 + x) ^ 2 := by ring
          _ ≤ (1 / 2 : ℝ) * N₂ * L ^ 2 * h ^ 2 * (8 * (1 + x ^ 4)) :=
              mul_le_mul_of_nonneg_left hp2 (by positivity)
          _ = 4 * N₂ * L ^ 2 * h ^ 2 * (1 + x ^ 4) := by ring)
    have ht2 : |(1 / 6 : ℝ) * iteratedDerivWithin 3 f (Set.Ici 0) x *
        (3 * b x * σ x ^ 2 * h ^ 2 + b x ^ 3 * h ^ 3)| ≤
        (16 / 3 : ℝ) * N₃ * L ^ 3 * h ^ 2 * (1 + x ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      have hf3 := (hM₃ (t + h) ht' x hx0).trans (le_max_left M₃ 0)
      have hp3 := h1x_le4 3 (by simp)
      have he3 : |3 * b x * σ x ^ 2 * h ^ 2 + b x ^ 3 * h ^ 3| ≤ 4 * S ^ 3 * h ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonneg (sq_nonneg (σ x)), abs_of_nonneg (sq_nonneg h),
          abs_mul, abs_pow, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
        have ha : 3 * |b x| * σ x ^ 2 * h ^ 2 ≤ 3 * S * S ^ 2 * h ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hbx_S (by norm_num))
            hσx2 (sq_nonneg _) (by positivity)) (sq_nonneg h)
        have hb' : |b x| ^ 3 * h ^ 3 ≤ S ^ 3 * h ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbx_S 3) hh3_le (by positivity)
            (by positivity)
        linarith only [ha, hb']
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hf3 (by norm_num : (0 : ℝ) ≤ 1 / 6)) he3
        (abs_nonneg _) (by positivity)
      have hS3 : S ^ 3 = L ^ 3 * (1 + x) ^ 3 := by dsimp only [S]; ring
      rw [hS3] at hm
      exact hm.trans (by
        calc (1 / 6 : ℝ) * N₃ * (4 * (L ^ 3 * (1 + x) ^ 3) * h ^ 2)
            = (2 / 3 : ℝ) * N₃ * L ^ 3 * h ^ 2 * (1 + x) ^ 3 := by ring
          _ ≤ (2 / 3 : ℝ) * N₃ * L ^ 3 * h ^ 2 * (8 * (1 + x ^ 4)) :=
              mul_le_mul_of_nonneg_left hp3 (by positivity)
          _ = (16 / 3 : ℝ) * N₃ * L ^ 3 * h ^ 2 * (1 + x ^ 4) := by ring)
    have ht3 : (1 / 24 : ℝ) * N₄ * ((9 / 5 : ℝ) * σ x ^ 4 * h ^ 2 +
        6 * b x ^ 2 * σ x ^ 2 * h ^ 3 + b x ^ 4 * h ^ 4) ≤
        (44 / 15 : ℝ) * N₄ * L ^ 4 * h ^ 2 * (1 + x ^ 4) := by
      have hp4 := h1x_le4 4 (by simp)
      have hσ4 : σ x ^ 4 ≤ S ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hσx2 2
      have hb4 : b x ^ 4 ≤ S ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hbx2 2
      have hb2σ2 : b x ^ 2 * σ x ^ 2 ≤ S ^ 4 :=
        (mul_le_mul hbx2 hσx2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have he4 : (9 / 5 : ℝ) * σ x ^ 4 * h ^ 2 + 6 * b x ^ 2 * σ x ^ 2 * h ^ 3 +
          b x ^ 4 * h ^ 4 ≤ (44 / 5 : ℝ) * S ^ 4 * h ^ 2 := by
        have i1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ4
          (by norm_num : (0 : ℝ) ≤ 9 / 5)) (sq_nonneg h)
        have i2 := mul_le_mul (mul_le_mul_of_nonneg_left hb2σ2 (by norm_num : (0 : ℝ) ≤ 6))
          hh3_le (pow_nonneg hh_pos.le 3) (by positivity)
        have i3 := mul_le_mul hb4 hh4_le (pow_nonneg hh_pos.le 4) (pow_nonneg hS_nn 4)
        linarith only [i1, i2, i3]
      have hS4 : S ^ 4 = L ^ 4 * (1 + x) ^ 4 := by dsimp only [S]; ring
      rw [hS4] at he4
      exact (mul_le_mul_of_nonneg_left he4 (by positivity)).trans (by
        calc (1 / 24 : ℝ) * N₄ * ((44 / 5 : ℝ) * (L ^ 4 * (1 + x) ^ 4) * h ^ 2)
            = (11 / 30 : ℝ) * N₄ * L ^ 4 * h ^ 2 * (1 + x) ^ 4 := by ring
          _ ≤ (11 / 30 : ℝ) * N₄ * L ^ 4 * h ^ 2 * (8 * (1 + x ^ 4)) :=
              mul_le_mul_of_nonneg_left hp4 (by positivity)
          _ = (44 / 15 : ℝ) * N₄ * L ^ 4 * h ^ 2 * (1 + x ^ 4) := by ring)
    have hsp_le : |∫ y, (f y - f x) ∂μ - h * generator b σ f x| ≤
        (4 * N₂ * L ^ 2 + (16 / 3 : ℝ) * N₃ * L ^ 3 + (44 / 15 : ℝ) * N₄ * L ^ 4) *
          h ^ 2 * (1 + x ^ 4) := by
      rw [hsp_eq]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ht1 ht2)) (hb_Rx4.trans ht3))).trans_eq (by ring)
    have hx4_nn : 0 ≤ x ^ 4 := by positivity
    have htt_le : (1 / 2 : ℝ) * Ntt * h ^ 2 ≤ (1 / 2 : ℝ) * Ntt * h ^ 2 * (1 + x ^ 4) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h_tot : |∫ y, (u (t + h) y - u t x) ∂μ| ≤ M_ext * h ^ 2 * (1 + x ^ 4) := by
      dsimp only [f, μ, M_ext] at *
      nlinarith only [ht_red, hsp_le, htt_le, sq_nonneg h, hx4_nn]
    exact h_tot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h)) (by positivity))

/-- Cumulative boundary-layer local error bound for the modified Euler-Maruyama scheme: summing
the expected absolute one-step local errors in `diffusionExtLayer b σ h` over `N` steps
(`N * h = T`) gives `M₁ * (h + h * ∑ E[X_k 1_{X_k ∈ Ω_{br}}])` uniformly in `x₀ ≥ 0`, `N`, and
`h < δ`. -/
theorem corollary_local_err_diffusion {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ)
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ M₁ > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = T →
        ∑ k ∈ Finset.range N,
          ∫ ω, |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k))
              ∂diffusionKernel b σ κ h hb hσ (ω k)| *
            (diffusionExtLayer b σ h).indicator 1 (ω k)
            ∂diffusionChainLaw b σ κ h x₀ hb hσ hh ≤
          M₁ * (h + h * ∑ k ∈ Finset.range N,
            ∫ ω, ω k * (diffusionExtLayer b σ h).indicator 1 (ω k)
              ∂diffusionChainLaw b σ κ h x₀ hb hσ hh) := by
  obtain ⟨δ₀, hδ₀, r₀, hr₀, _, _, _, _, _, _, _, _, _, _, hExt, _⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨δ₁, hδ₁, M, hM_pos, hM⟩ :=
    thm_local_err_cont_scheme_diffusion_general hκ hT hreg hlin hb hσ hsol hsp htm
  let M₁ : ℝ := M * max T 1
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, M₁,
    mul_pos hM_pos (lt_of_lt_of_le zero_lt_one (le_max_right T 1)),
    fun {x₀} _hx₀ {N h} hh hh_lt hNh ↦ ?_⟩
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let I : Set ℝ := diffusionExtLayer b σ h
  have hI_meas : MeasurableSet I :=
    (measurableSet_Ici.inter (measurableSet_le measurable_id (hσ.mul measurable_const))).union
      (measurableSet_Ici.inter ((measurableSet_lt (hσ.mul measurable_const) measurable_id).inter
        (measurableSet_le ((measurable_id.sub (hσ.mul measurable_const)).add
          (hb.mul measurable_const)) measurable_const)))
  have hI_sub : ∀ {x : ℝ}, x ∈ I → x ∈ Set.Icc 0 r₀ := fun hx ↦
    (hExt ⟨hh, hh_lt.trans_le (min_le_left _ _)⟩ hx).1
  have hstep : ∀ k ∈ Finset.range N,
      ∫ ω, |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k))
          ∂diffusionKernel b σ κ h hb hσ (ω k)| * I.indicator 1 (ω k) ∂P ≤
        M * h ^ 2 + M * h * ∫ ω, ω k * I.indicator 1 (ω k) ∂P := by
    intro k hk
    have ht0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
    have hth : (k : ℝ) * h + h ≤ T :=
      (by push_cast; ring : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h).symm ▸
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hk) hh.le).trans_eq
          hNh)
    have hth_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, by push_cast; linarith⟩
    have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
    have h1 : StronglyMeasurable (fun ω : ℕ → ℝ ↦
        |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k))
            ∂diffusionKernel b σ κ h hb hσ (ω k)| * I.indicator 1 (ω k)) := by
      have hcont_f : Continuous fun p : ℝ × ℝ ↦
          u ((k + 1 : ℕ) * h) (max p.2 0) - u (k * h) (max p.1 0) :=
        ((hsol.1 _ hth_mem).continuousOn.comp_continuous (continuous_snd.max continuous_const)
          (fun _ ↦ le_max_right _ _)).sub ((hsol.1 _ ht_mem).continuousOn.comp_continuous
            (continuous_fst.max continuous_const) (fun _ ↦ le_max_right _ _))
      have h_eq : (fun x : ℝ ↦
          |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x)
              ∂diffusionKernel b σ κ h hb hσ x| * I.indicator 1 x) =
          fun x : ℝ ↦
            |∫ y, (u ((k + 1 : ℕ) * h) (max y 0) - u (k * h) (max x 0))
                ∂diffusionKernel b σ κ h hb hσ x| * I.indicator 1 x := by
        ext x; by_cases hx : x ∈ I
        · congr 2; exact integral_congr_ae ((diffusionKernel_ae_nonneg hb hσ hh x).mono fun y hy ↦
            by simp [max_eq_left hy, max_eq_left (hI_sub hx).1])
        · simp [Set.indicator_of_notMem hx]
      have hx_sm : StronglyMeasurable fun x : ℝ ↦
          |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x)
              ∂diffusionKernel b σ κ h hb hσ x| * I.indicator 1 x := by
        rw [h_eq]; exact (continuous_abs.comp_stronglyMeasurable
          hcont_f.stronglyMeasurable.integral_kernel_prod_right').mul
          (stronglyMeasurable_const.indicator hI_meas)
      exact hx_sm.comp_measurable (measurable_pi_apply k)
    have hpt_in : ∀ {x : ℝ}, x ∈ I →
        |∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) x) ∂diffusionKernel b σ κ h hb hσ x| ≤
          M * h ^ 2 + M * h * x := fun {x} hx ↦ by
      have hle := hM ht0 ⟨hh, hh_lt.trans_le (min_le_right _ _)⟩ hth (hI_sub hx).1
      rw [ite_eq_left hx, show (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] at hle
      exact hle.trans_eq (by ring)
    have h_int_lhs := Integrable.mono' (integrable_const (M * h ^ 2 + M * h * r₀))
      h1.aestronglyMeasurable (ae_of_all P fun ω ↦ by
        by_cases hx : ω k ∈ I
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)), Set.indicator_of_mem hx,
            Pi.one_apply, mul_one]
          exact (hpt_in hx).trans (by gcongr; exact (hI_sub hx).2)
        · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]; positivity)
    have h_int_rhs : Integrable (fun ω : ℕ → ℝ ↦ ω k * I.indicator 1 (ω k)) P :=
      Integrable.mono' (integrable_const r₀)
        ((measurable_pi_apply k).mul ((measurable_const.indicator hI_meas).comp
          (measurable_pi_apply k))).aestronglyMeasurable (ae_of_all P fun ω ↦ by
          by_cases hx : ω k ∈ I
          · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (hI_sub hx).1]; exact (hI_sub hx).2
          · simp [Set.indicator_of_notMem hx, hr₀.le])
    have h_rhs_sum : Integrable (fun ω : ℕ → ℝ ↦ M * h ^ 2 + M * h * (ω k * I.indicator 1 (ω k)))
        P := (integrable_const _).add (h_int_rhs.const_mul _)
    refine (integral_mono h_int_lhs h_rhs_sum fun ω ↦ by
      by_cases hx : ω k ∈ I
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hpt_in hx
      · rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, mul_zero, add_zero]
        positivity).trans_eq (by
      rw [integral_add (integrable_const _) (h_int_rhs.const_mul _), integral_const,
        integral_const_mul]; simp)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by
      by_cases hx : ω k ∈ I
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact (hI_sub hx).1
      · simp [Set.indicator_of_notMem hx]
  calc _ ≤ ∑ k ∈ Finset.range N, (M * h ^ 2 + M * h * ∫ ω, ω k * I.indicator 1 (ω k) ∂P) :=
        Finset.sum_le_sum hstep
    _ = (M * T) * h + M * h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← hNh]; ring
    _ ≤ M₁ * (h + h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P) := by
        have hM_le : M ≤ M₁ :=
          (mul_one M).symm.trans_le (mul_le_mul_of_nonneg_left (le_max_right T 1) hM_pos.le)
        have hMT : M * T ≤ M₁ := mul_le_mul_of_nonneg_left (le_max_left T 1) hM_pos.le
        nlinarith [mul_nonneg hh.le hsum_nn]

end Papers.arxiv_2606_27259

end
