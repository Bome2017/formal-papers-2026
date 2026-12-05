module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, "Equivalence of Finite- and
   Fixed-time Stability to Asymptotic Stability", arXiv:2603.22802,
   https://arxiv.org/abs/2603.22802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22802.Preliminaries
public import Papers.arxiv_2603_22802.ModifiedSpectral

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fixed-Time Stability of Norm-Normalized Dynamical Systems (`arXiv:2603.22802`, Section IV)

Formalization of Section IV (`\label{sec: AS FTS equivalence}`, lines 411–569) of Kunal Garg,
*"Equivalence of Finite- and Fixed-time Stability to Asymptotic Stability"* (`arXiv:2603.22802`),
built on `Papers.arxiv_2603_22802.Preliminaries` and
`Papers.arxiv_2603_22802.ModifiedSpectral` under standard Lean axioms:

- **Global forward well-posedness**: `hasUniqueForwardSolutions_normPowerField` and
  `hasUniqueForwardSolutions_piecewiseNormField` proved unconditionally from Section IV's
  coercivity, nonvanishing, and spectral hypotheses via
  `ODE.existsUnique_globalAutoODESol_of_lyapunov_locallyLipschitz_off`.
- **Theorem 4 (`\label{thm: FxTS second order}`, lines 425–478)**: global asymptotic stability of
  $\dot{x} = f(x)$ and fixed-time stability of `normPowerField f p q` ($0 < p < 1$, $q < 0$) with
  bound $T(x_0) \le \frac{1}{\lambda_0(1 - (2-p)/2)} + \frac{1}{\lambda_0((2-q)/2 - 1)}$.
- **Theorem 5 (`\label{thm: FxTS second order gradient field}`, lines 499–565)**: fixed-time
  stability of `piecewiseNormField f α β (piecewiseMatchConst α β)` ($0 < \alpha < 1$, $\beta < 0$)
  for $f = -\nabla U$ via two-phase nonsmooth comparison on the Clarke regular max functional
  $W(x) = \max(c\|f(x)\|^{2-\alpha}, c\|f(x)\|^{2-\beta})$, yielding the exact uniform
  settling-time bound of `main.tex:562`:
  $$T_M = \frac{2 c^{p-2}}{(2-\alpha)\lambda_0(1-p)} +
    \frac{2 c^{q-2}}{(2-\beta)\lambda_0(q-1)}.$$

## Main declarations

- `Papers.arxiv_2603_22802.hasUniqueForwardSolutions_normPowerField`,
  `Papers.arxiv_2603_22802.gas_and_normPower_fxts`,
  `Papers.arxiv_2603_22802.gas_and_normPower_isFixedTimeStable` (Theorem 4).
- `Papers.arxiv_2603_22802.hasUniqueForwardSolutions_piecewiseNormField`,
  `Papers.arxiv_2603_22802.piecewiseNorm_gradient_fxts`,
  `Papers.arxiv_2603_22802.piecewiseNorm_gradient_isFixedTimeStable` (Theorem 5).
-/

public section

namespace Papers.arxiv_2603_22802

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace Matrix

/-! ### 1. Shared Lyapunov Stability, Comparison, and Clarke Max Calculus Helpers -/

section Helpers

private lemma lam₀_pos_of_spectral {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {lam₀ : ℝ}
    (hspec : IsUniformPosDefSpectral H lam₀ ∨ IsUniformSecondEigOrthogonalKernel H f lam₀) :
    0 < lam₀ := by rcases hspec with ⟨_, hlam, _⟩ | ⟨_, hlam, _⟩ <;> exact hlam

private lemma isCompact_sublevel_of_tendsto_atTop {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cont : Continuous V)
    (hV_rad : Filter.Tendsto V (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    (c : ℝ) : IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := by
  obtain ⟨K, hK, hKc⟩ :=
    Filter.mem_cocompact.mp (hV_rad.eventually (Filter.eventually_gt_atTop c))
  exact hK.of_isClosed_subset (isClosed_le hV_cont continuous_const) fun x hx ↦
    by_contra fun hxK ↦ not_lt_of_ge hx (hKc hxK)

private lemma exists_pos_min_sublevel_outside_ball {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : Continuous V) (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    (hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (c ε : ℝ) (hε : 0 < ε) :
    ∃ m > 0, ∀ y : EuclideanSpace ℝ (Fin n), V y ≤ c → ε ≤ ‖y‖ → m ≤ V y := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | V y ≤ c} ∩ {y | ε ≤ ‖y‖}
  have hS_comp : IsCompact S :=
    (hV_comp c).inter_right (isClosed_le (continuous_const (y := ε)) continuous_norm)
  rcases S.eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, fun y hyc hyε ↦ by have : y ∈ S := ⟨hyc, hyε⟩; simp [hemp] at this⟩
  · obtain ⟨y₀, hy₀, hy₀_min⟩ := hS_comp.exists_isMinOn hne hV_cont.continuousOn
    refine ⟨V y₀, hV_pos y₀ fun h0 ↦ ?_, fun y hyc hyε ↦ hy₀_min ⟨hyc, hyε⟩⟩
    have h2 : ε ≤ ‖y₀‖ := hy₀.2; rw [h0, norm_zero] at h2; linarith

private lemma isLyapunovStable_of_lyapunov_noninc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    (hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    (hV_noninc : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, V (x t) ≤ V (x 0)) : IsLyapunovStable f := by
  intro ε hε
  obtain ⟨m, hm, hm_le⟩ := exists_pos_min_sublevel_outside_ball hV_cont hV_pos hV_comp 1 ε hε
  obtain ⟨δ, hδ, hball_V⟩ :=
    Metric.continuousAt_iff.mp hV_cont.continuousAt (min 1 m) (lt_min zero_lt_one hm)
  refine ⟨δ, hδ, fun x hx hx0 t ht ↦ ?_⟩
  have hVx0 : V (x 0) < min 1 m := by
    have hlt := hball_V (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
    rw [hV0, Real.dist_eq, sub_zero] at hlt; exact (abs_lt.mp hlt).2
  have hVxt_lt : V (x t) < min 1 m := (hV_noninc x hx t ht).trans_lt hVx0
  by_contra hnot; push Not at hnot
  linarith [hm_le (x t) (lt_of_lt_of_le hVxt_lt (min_le_left _ _)).le hnot,
    lt_of_lt_of_le hVxt_lt (min_le_right _ _)]

private lemma tendsto_zero_of_lyapunov_tendsto_zero {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_cont : Continuous V) (hV_pos : ∀ x, x ≠ 0 → 0 < V x)
    (hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c})
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hV_noninc : ∀ t ≥ 0, V (x t) ≤ V (x 0))
    (hV_lim : Filter.Tendsto (fun t ↦ V (x t)) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm, hm_le⟩ :=
    exists_pos_min_sublevel_outside_ball hV_cont hV_pos hV_comp (V (x 0)) ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hV_lim m hm
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have hVt_lt : V (x t) < m := by
    have h1 := hN t (le_of_max_le_left ht)
    rw [Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
  have hlt_norm : ‖x t‖ < ε := by
    by_contra hge; push Not at hge
    linarith [hm_le (x t) (hV_noninc t (le_of_max_le_right ht)) hge]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; exact hlt_norm

private lemma norm_sq_rpow_half_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (r : ℝ) : (inner ℝ v v) ^ (r / 2) = ‖v‖ ^ r := by
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; ring

private lemma hasFDerivAt_norm_rpow_of_ne {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (r : ℝ) :
    HasFDerivAt (fun y ↦ ‖f y‖ ^ r)
      ((r * ‖f x‖ ^ (r - 2)) •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f x)).comp (fderiv ℝ f x))) x := by
  have hu_pos : 0 < inner ℝ (f x) (f x) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfx)
  have hcomp := (Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl hu_pos.ne')).comp_hasFDerivAt x
    (hf.hasFDerivAt.inner (𝕜 := ℝ) hf.hasFDerivAt)
  rw [show (fun y ↦ ‖f y‖ ^ r) = fun y ↦ (inner ℝ (f y) (f y)) ^ (r / 2) by
    ext y; exact (norm_sq_rpow_half_eq (f y) r).symm]
  refine hcomp.congr_fderiv ?_; ext v
  have hpow : (inner ℝ (f x) (f x)) ^ (r / 2 - 1) = ‖f x‖ ^ (r - 2) := by
    rw [show r / 2 - 1 = (r - 2) / 2 by ring]; exact norm_sq_rpow_half_eq (f x) (r - 2)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    smul_eq_mul]
  rw [hpow, real_inner_comm (fderiv ℝ f x v) (f x)]; ring

private lemma hasFDerivAt_norm_rpow_of_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hfx : f x = 0)
    {r : ℝ} (hr1 : 1 < r) :
    HasFDerivAt (fun y ↦ ‖f y‖ ^ r) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  set L : ℝ := ‖fderiv ℝ f x‖ + 1
  have hL_pos : 0 < L := by positivity
  have hdiff_bound : ∀ᶠ y in nhds x, ‖f y‖ ≤ L * ‖y - x‖ := by
    filter_upwards [hf.hasFDerivAt.isLittleO.bound zero_lt_one] with y hy
    rw [hfx, sub_zero, one_mul] at hy
    have htri : ‖f y‖ ≤ ‖f y - fderiv ℝ f x (y - x)‖ + ‖fderiv ℝ f x (y - x)‖ := by
      simpa [sub_add_cancel] using norm_add_le (f y - fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x))
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (y - x)
    dsimp only [L]; nlinarith [norm_nonneg (y - x)]
  have hsmall_pow : ∀ᶠ y in nhds x, ‖f y‖ ^ (r - 1) ≤ ε / L := by
    have ht : Filter.Tendsto (fun y ↦ ‖f y‖ ^ (r - 1)) (nhds x) (nhds (‖f x‖ ^ (r - 1))) :=
      hf.continuousAt.norm.tendsto.rpow_const (Or.inr hr1_pos.le)
    rw [hfx, norm_zero, Real.zero_rpow hr1_pos.ne'] at ht
    exact ht.eventually (ge_mem_nhds (div_pos hε hL_pos))
  filter_upwards [hdiff_bound, hsmall_pow] with y hy_norm hy_pow
  rw [hfx, norm_zero, Real.zero_rpow hr0.ne', sub_zero, zero_apply, sub_zero,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hsplit : ‖f y‖ ^ r = ‖f y‖ * ‖f y‖ ^ (r - 1) := by
    by_cases hfy0 : f y = 0
    · simp [hfy0, Real.zero_rpow hr0.ne']
    · nth_rw 2 [← Real.rpow_one ‖f y‖]
      rw [← Real.rpow_add (norm_pos_iff.mpr hfy0)]; congr 1; ring
  calc ‖f y‖ ^ r = ‖f y‖ * ‖f y‖ ^ (r - 1) := hsplit
    _ ≤ (L * ‖y - x‖) * (ε / L) :=
        mul_le_mul hy_norm hy_pow (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    _ = ε * ‖y - x‖ := by field_simp [hL_pos.ne']

private lemma contDiff_norm_rpow_of_one_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) {r : ℝ} (hr1 : 1 < r) : ContDiff ℝ 1 (fun y ↦ ‖f y‖ ^ r) := by
  classical
  let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun y ↦ if f y = 0 then 0 else (r * ‖f y‖ ^ (r - 2)) •
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f y)).comp (fderiv ℝ f y))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hfx0 : f x = 0
    · simpa [f', hfx0] using (hasFDerivAt_norm_rpow_of_eq_zero
        (hf.differentiable one_ne_zero x) hfx0 hr1).differentiableAt
    · simpa [f', hfx0] using
        (hasFDerivAt_norm_rpow_of_ne (hf.differentiable one_ne_zero x) hfx0 r).differentiableAt
  · have hfderiv_eq : fderiv ℝ (fun y ↦ ‖f y‖ ^ r) = f' := by
      ext x : 1; dsimp only [f']; split_ifs with hfx0
      · exact (hasFDerivAt_norm_rpow_of_eq_zero (hf.differentiable one_ne_zero x) hfx0 hr1).fderiv
      · exact (hasFDerivAt_norm_rpow_of_ne (hf.differentiable one_ne_zero x) hfx0 r).fderiv
    rw [hfderiv_eq, continuous_iff_continuousAt]; intro z
    by_cases hfz : f z = 0
    · rw [ContinuousAt, show f' z = 0 by simp [f', hfz], tendsto_zero_iff_norm_tendsto_zero]
      set M : ℝ := ‖fderiv ℝ f z‖ + 1
      have hM_bd : ∀ᶠ y in nhds z, ‖fderiv ℝ f y‖ ≤ M := by
        filter_upwards [Metric.tendsto_nhds.mp
          ((hf.continuous_fderiv one_ne_zero).continuousAt.tendsto) 1 zero_lt_one] with y hy
        rw [dist_eq_norm] at hy
        have htri : ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f y - fderiv ℝ f z‖ + ‖fderiv ℝ f z‖ := by
          simpa [sub_add_cancel] using norm_add_le (fderiv ℝ f y - fderiv ℝ f z) (fderiv ℝ f z)
        dsimp only [M]; linarith
      have hdom : ∀ᶠ y in nhds z, ‖f' y‖ ≤ r * M * ‖f y‖ ^ (r - 1) := by
        filter_upwards [hM_bd] with y hyM
        dsimp only [f']; split_ifs with hfy0
        · simp only [norm_zero]; positivity
        · have hn : 0 < ‖f y‖ := norm_pos_iff.mpr hfy0
          have hdual_norm : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f y)).comp
              (fderiv ℝ f y)‖ ≤ ‖f y‖ * ‖fderiv ℝ f y‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
          have hpow_eq : ‖f y‖ ^ (r - 2) * ‖f y‖ = ‖f y‖ ^ (r - 1) := by
            nth_rw 2 [← Real.rpow_one ‖f y‖]; rw [← Real.rpow_add hn]; congr 1; ring
          calc ‖(r * ‖f y‖ ^ (r - 2)) •
                  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f y)).comp
                    (fderiv ℝ f y))‖
              ≤ r * ‖f y‖ ^ (r - 2) * (‖f y‖ * ‖fderiv ℝ f y‖) := by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left hdual_norm (by positivity)
            _ = r * (‖f y‖ ^ (r - 2) * ‖f y‖) * ‖fderiv ℝ f y‖ := by ring
            _ ≤ r * (‖f y‖ ^ (r - 2) * ‖f y‖) * M :=
                  mul_le_mul_of_nonneg_left hyM (by positivity)
            _ = r * M * ‖f y‖ ^ (r - 1) := by rw [hpow_eq]; ring
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hdom (by
        simpa [hfz, Real.zero_rpow (sub_pos.mpr hr1).ne'] using
          ((hf.continuous.norm.tendsto z).rpow_const
            (Or.inr (sub_pos.mpr hr1).le)).const_mul (r * M))
    · refine (((continuousAt_const (y := r)).mul ((hf.continuous.norm.continuousAt).rpow_const
          (p := r - 2) (Or.inl (norm_ne_zero_iff.mpr hfz)))).smul
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)) ℝ).continuous₂.continuousAt.comp₂
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
            hf.continuous.continuousAt)
          (hf.continuous_fderiv one_ne_zero).continuousAt)).congr ?_
      filter_upwards [(isOpen_ne.preimage hf.continuous).mem_nhds hfz] with y (hy : f y ≠ 0)
      simp [f', hy]

private lemma tendsto_strictFDeriv_slope {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (hφ : HasStrictFDerivAt φ L x) :
    Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (φ (p.1 + p.2 • v) - φ p.1) / p.2)
      (nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds (L v)) := by
  by_cases hv : v = 0
  · subst hv; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_prod_iff.mpr
      ⟨Set.univ, Filter.univ_mem, Set.Ioi (0 : ℝ), self_mem_nhdsWithin, fun _ h ↦ h⟩] with p _
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (hφ.isLittleO.bound (div_pos (half_pos hε) hv_pos))
    have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0),
        p.1 + p.2 • v ∈ Metric.ball x r := by
      have hfst : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1)
          (nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds x) := Filter.tendsto_fst
      have hsnd : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2)
          (nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.tendsto_snd.mono_right nhdsWithin_le_nhds
      have hten := hfst.add (hsnd.smul (tendsto_const_nhds (x := v)))
      rw [zero_smul, add_zero] at hten; exact hten (Metric.ball_mem_nhds x hr)
    filter_upwards [Filter.tendsto_fst.eventually (Metric.ball_mem_nhds x hr), h2,
      Filter.tendsto_snd.eventually self_mem_nhdsWithin] with p hp1 hp2 hp3
    have hdist : dist (p.1 + p.2 • v, p.1) (x, x) < r := by
      rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hp2) (Metric.mem_ball.mp hp1)
    have hb := hball (Metric.mem_ball.mpr hdist)
    change ‖φ (p.1 + p.2 • v) - φ p.1 - L ((p.1 + p.2 • v) - p.1)‖ ≤
      (ε / 2 / ‖v‖) * ‖(p.1 + p.2 • v) - p.1‖ at hb
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hp3.le,
      Real.norm_eq_abs] at hb
    have habs : |φ (p.1 + p.2 • v) - φ p.1 - p.2 * L v| < ε * p.2 := by
      have hmul : ε / 2 / ‖v‖ * (p.2 * ‖v‖) = (ε / 2) * p.2 := by field_simp
      exact abs_lt.mpr ⟨by nlinarith [(abs_le.mp hb).1], by nlinarith [(abs_le.mp hb).2]⟩
    rw [Real.dist_eq, abs_lt, show (φ (p.1 + p.2 • v) - φ p.1) / p.2 - L v =
      (φ (p.1 + p.2 • v) - φ p.1 - p.2 * L v) / p.2 by field_simp [hp3.ne']]
    exact ⟨(lt_div_iff₀ hp3).mpr (by linarith [(abs_lt.mp habs).1]),
      (div_lt_iff₀ hp3).mpr (by linarith [(abs_lt.mp habs).2])⟩

private lemma clarkeDirDeriv_max_le_of_contDiff {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (x v : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeDirDeriv (fun y ↦ max (f₁ y) (f₂ y)) x v ≤
      ((max (fderiv ℝ f₁ x v) (fderiv ℝ f₂ x v) : ℝ) : EReal) := by
  have hs₁ := (hf₁.contDiffAt (x := x)).hasStrictFDerivAt
    ((hf₁.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero
  have hs₂ := (hf₂.contDiffAt (x := x)).hasStrictFDerivAt
    ((hf₂.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero
  let M : ℝ := max (fderiv ℝ f₁ x v) (fderiv ℝ f₂ x v)
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hb not_top_lt
  | coe r =>
    by_contra hnot; push Not at hnot
    have hε : 0 < r - M := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hnot)
    have hM1 : (fderiv ℝ f₁ x) v ≤ M := le_max_left _ _
    have hM2 : (fderiv ℝ f₂ x) v ≤ M := le_max_right _ _
    have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0),
        (((max (f₁ (p.1 + p.2 • v)) (f₂ (p.1 + p.2 • v)) - max (f₁ p.1) (f₂ p.1)) / p.2 : ℝ) :
          EReal) ≤ (r : EReal) := by
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_strictFDeriv_slope (v := v) hs₁) (r - M) hε,
        Metric.tendsto_nhds.mp (tendsto_strictFDeriv_slope (v := v) hs₂) (r - M) hε,
        Filter.tendsto_snd.eventually self_mem_nhdsWithin] with p hp1 hp2 hp_pos
      change 0 < p.2 at hp_pos
      rw [Real.dist_eq, abs_lt] at hp1 hp2
      have hmax_sub : max (f₁ (p.1 + p.2 • v)) (f₂ (p.1 + p.2 • v)) - max (f₁ p.1) (f₂ p.1) ≤
          max (f₁ (p.1 + p.2 • v) - f₁ p.1) (f₂ (p.1 + p.2 • v) - f₂ p.1) := by
        cases le_total (f₁ p.1) (f₂ p.1) <;>
          cases le_total (f₁ (p.1 + p.2 • v)) (f₂ (p.1 + p.2 • v)) <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_max_left (f₁ (p.1 + p.2 • v) - f₁ p.1) (f₂ (p.1 + p.2 • v) - f₂ p.1),
            le_max_right (f₁ (p.1 + p.2 • v) - f₁ p.1) (f₂ (p.1 + p.2 • v) - f₂ p.1)]
      refine EReal.coe_le_coe_iff.mpr ((div_le_div_of_nonneg_right hmax_sub hp_pos.le).trans ?_)
      rw [div_le_iff₀ hp_pos]; refine max_le ?_ ?_
      · exact (div_le_iff₀ hp_pos).mp (by linarith [hp1.2, hM1])
      · exact (div_le_iff₀ hp_pos).mp (by linarith [hp2.2, hM2])
    rw [Filter.limsup_eq] at hb
    exact not_le_of_gt hb (sInf_le hev)

private lemma isClarkeRegular_max_of_contDiff {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) :
    IsClarkeRegular (fun y ↦ max (f₁ y) (f₂ y)) := by
  intro x
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max (f₁ y) (f₂ y)
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt W x := by
    obtain ⟨K₁, hK₁, U₁, hU₁, hlip₁⟩ := (isClarkeRegular_of_contDiff hf₁ x).1
    obtain ⟨K₂, hK₂, U₂, hU₂, hlip₂⟩ := (isClarkeRegular_of_contDiff hf₂ x).1
    refine ⟨max K₁ K₂, le_max_of_le_left hK₁, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩
    have h1 := hlip₁ y hy.1 z hz.1; have h2 := hlip₂ y hy.2 z hz.2
    have hmax : |max (f₁ y) (f₂ y) - max (f₁ z) (f₂ z)| ≤ max |f₁ y - f₁ z| |f₂ y - f₂ z| := by
      rw [abs_sub_le_iff]; constructor <;>
        (rw [sub_le_iff_le_add]; cases le_total (f₁ z) (f₂ z) <;> cases le_total (f₁ y) (f₂ y) <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_abs_self (f₁ y - f₁ z), neg_le_abs (f₁ y - f₁ z),
            le_abs_self (f₂ y - f₂ z), neg_le_abs (f₂ y - f₂ z),
            le_max_left |f₁ y - f₁ z| |f₂ y - f₂ z|, le_max_right |f₁ y - f₁ z| |f₂ y - f₂ z|])
    exact hmax.trans ((max_le_max h1 h2).trans (max_mul_of_nonneg K₁ K₂ (norm_nonneg _)).symm.le)
  have hreg_of_lt : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      g₁ x < g₂ x → IsClarkeRegularAt (fun y ↦ max (g₁ y) (g₂ y)) x := by
    intro g₁ g₂ hg₁ hg₂ hlt
    have hev : (fun y ↦ max (g₁ y) (g₂ y)) =ᶠ[nhds x] g₂ := by
      filter_upwards [(isOpen_lt hg₁.continuous hg₂.continuous).mem_nhds hlt] with y hy
      exact max_eq_right hy.le
    exact isClarkeRegularAt_of_hasStrictFDerivAt (((hg₂.contDiffAt (x := x)).hasStrictFDerivAt
      ((hg₂.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero).congr_of_eventuallyEq hev.symm)
  rcases lt_trichotomy (f₁ x) (f₂ x) with hlt | heq | hgt
  · exact hreg_of_lt hf₁ hf₂ hlt
  · refine ⟨hlip,
      (VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt hlip).mpr fun v ↦ ?_⟩
    let M : ℝ := max (fderiv ℝ f₁ x v) (fderiv ℝ f₂ x v)
    have hd_of : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 g →
        Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (g (x + h • v) - g x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ g x v)) := fun hg ↦ by
      have hreg := VariationalAnalysis.hasRightDirDerivAt_iff.mp
        ((VariationalAnalysis.isClarkeRegularAt_iff_hasRightDirDerivAt
          (isClarkeRegular_of_contDiff hg x).1).mp (isClarkeRegular_of_contDiff hg x).2 v)
      have hs := (hg.contDiffAt (x := x)).hasStrictFDerivAt
        ((hg.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero
      rw [hs.clarkeDirDeriv_eq v, EReal.toReal_coe] at hreg
      exact hreg.congr fun h ↦ by ring
    have hdW : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (W (x + h • v) - W x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
      refine ((hd_of hf₁).max (hd_of hf₂)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [W]
      rw [heq, max_self, ← max_sub_sub_right, mul_max_of_nonneg _ _ (inv_nonneg.mpr hh.le)]
    obtain ⟨K, hK⟩ := hlip
    have hupper : (VariationalAnalysis.clarkeDirDeriv W x v).toReal ≤ M :=
      EReal.toReal_le_toReal (clarkeDirDeriv_max_le_of_contDiff hf₁ hf₂ x v)
        (hK.clarkeDirDeriv_ne_bot v) (EReal.coe_ne_top M)
    have hlower : M ≤ (VariationalAnalysis.clarkeDirDeriv W x v).toReal := by
      refine EReal.toReal_le_toReal ?_ (EReal.coe_ne_bot M) (hK.clarkeDirDeriv_ne_top v)
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]; refine le_sInf fun B hB ↦ ?_
      have hline : Filter.Tendsto (fun h : ℝ ↦ (x, h)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0)) :=
        Filter.Tendsto.prodMk tendsto_const_nhds Filter.tendsto_id
      refine le_of_tendsto ((continuous_coe_real_ereal.tendsto M).comp hdW) ?_
      filter_upwards [hline.eventually hB] with h hh; simpa [div_eq_inv_mul, mul_comm] using hh
    rw [le_antisymm hupper hlower]; exact hdW.congr fun h ↦ by ring
  · simpa only [W, max_comm] using hreg_of_lt hf₂ hf₁ hgt

private lemma setValuedLieDeriv_max_le_of_contDiff {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (x : EuclideanSpace ℝ (Fin n))
    {a : ℝ} (ha : a ∈ setValuedLieDeriv g (fun y ↦ max (f₁ y) (f₂ y)) x) :
    a ≤ max (smoothLieDeriv g f₁ x) (smoothLieDeriv g f₂ x) := by
  rcases ha with ⟨η, hη, rfl⟩
  rw [smoothLieDeriv_fderiv, smoothLieDeriv_fderiv]
  have hη' := (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hη) (g x)
  obtain ⟨K, hK⟩ := (isClarkeRegular_max_of_contDiff hf₁ hf₂ x).1
  exact (EReal.toReal_le_toReal hη' (EReal.coe_ne_bot _) (hK.clarkeDirDeriv_ne_top (g x))).trans
    ((EReal.toReal_le_toReal (clarkeDirDeriv_max_le_of_contDiff hf₁ hf₂ x (g x))
      (hK.clarkeDirDeriv_ne_bot (g x)) (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _))

private lemma isAbsolutelyContinuousOn_of_le {h : ℝ → ℝ}
    (h_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn h 0 T) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ODE.IsAbsolutelyContinuousOn h a b := by
  obtain ⟨dg, hdg_int, hdg_rep⟩ := h_ac b (ha.trans_lt hab)
  have hdg_ab : IntervalIntegrable dg MeasureTheory.volume a b :=
    hdg_int.mono_set (by
      rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (ha.trans hab.le)]
      exact Set.Icc_subset_Icc_left ha)
  refine ⟨dg, hdg_ab, fun t ht ↦ ?_⟩
  have h0a : IntervalIntegrable dg MeasureTheory.volume 0 a :=
    hdg_int.mono_set (by
      rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans hab.le)]
      exact Set.Icc_subset_Icc_right hab.le)
  have hat : IntervalIntegrable dg MeasureTheory.volume a t :=
    hdg_ab.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_right ht.2)
  rw [hdg_rep t ⟨ha.trans ht.1, ht.2⟩, hdg_rep a ⟨ha, hab.le⟩, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals h0a hat]

private lemma antitoneOn_of_ac_ae_deriv_nonpos {h : ℝ → ℝ}
    (h_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn h 0 T)
    (h_deriv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
      ∃ d : ℝ, HasDerivAt h d t ∧ d ≤ 0) :
    AntitoneOn h (Set.Ici 0) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
    have h_ab := isAbsolutelyContinuousOn_of_le h_ac ha0 hlt
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)), deriv h t ≤ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici] at h_deriv
      filter_upwards [h_deriv] with t ht ht_icc
      obtain ⟨d, hd, hd_le⟩ := ht (ha0.trans ht_icc.1)
      rwa [hd.deriv]
    exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hlt.le h_ab hae

private lemma ac_rpow_barrier {h : ℝ → ℝ} {M r a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hM : 0 < M) (hr : r ≠ 1)
    (h_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn h 0 T)
    (h_pos : ∀ s ∈ Set.Icc a b, 0 < h s)
    (h_deriv : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
      ∃ d : ℝ, HasDerivAt h d s ∧ (s ∈ Set.Icc a b → 0 < h s → d ≤ -M * (h s) ^ r)) :
    (h b) ^ (1 - r) / (M * (1 - r)) ≤ (h a) ^ (1 - r) / (M * (1 - r)) - (b - a) := by
  let F : ℝ → ℝ := fun u ↦ u ^ (1 - r) / (M * (1 - r))
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hF_deriv : ∀ u > 0, HasDerivAt F (u ^ (-r) / M) u := fun u hu ↦ by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).div_const (M * (1 - r))).congr_deriv ?_
    rw [show 1 - r - 1 = -r by ring, mul_comm M (1 - r), ← div_div, mul_div_cancel_left₀ _ h1r_ne]
  have hF_c1 : ∀ u ∈ h '' Set.uIcc a b, ContDiffAt ℝ 1 F u := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.uIcc_of_le hab.le] at hs
    exact (Real.contDiffAt_rpow_const_of_ne (h_pos s hs).ne').div_const (M * (1 - r))
  obtain ⟨dg, hdg_int, hdg_rep⟩ := isAbsolutelyContinuousOn_of_le h_ac ha0 hab
  have h_ac_ab : AbsolutelyContinuousOnInterval h a b :=
    (((lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
        simp : LipschitzWith 1 (fun y : ℝ ↦ h a + y)).comp_absolutelyContinuousOnInterval
      (hdg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := a) Set.left_mem_uIcc)).congr
      fun t ht ↦ (hdg_rep t ((Set.uIcc_of_le hab.le) ▸ ht)).symm)
  have hFh_ac := h_ac_ab.comp_of_contDiffAt (φ := F) hF_c1
  have hae_Fh : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc a b)), deriv (F ∘ h) s ≤ -1 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici] at h_deriv
    filter_upwards [h_deriv] with s hs hs_icc
    obtain ⟨d, hd, hle⟩ := hs (ha0.trans hs_icc.1)
    have hs_pos : 0 < h s := h_pos s hs_icc
    rw [((hF_deriv (h s) hs_pos).comp s hd).deriv]
    calc ((h s) ^ (-r) / M) * d ≤ ((h s) ^ (-r) / M) * (-M * (h s) ^ r) :=
          mul_le_mul_of_nonneg_left (hle hs_icc hs_pos)
            (div_nonneg (Real.rpow_nonneg hs_pos.le _) hM.le)
      _ = -((h s) ^ (-r) * (h s) ^ r) := by field_simp [hM.ne']
      _ = -1 := by rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
  have hint_le := intervalIntegral.integral_mono_ae_restrict hab.le
    (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional hFh_ac)
    intervalIntegrable_const hae_Fh
  rw [AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional hFh_ac,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  change F (h b) - F (h a) ≤ (b - a) * (-1 : ℝ) at hint_le
  dsimp only [F] at hint_le; linarith

end Helpers

/-! ### 2. Theorem 4 (`\label{thm: FxTS second order}`, Lines 425–478) -/

section Theorem4

/-- Global forward existence and uniqueness of solutions for `normPowerField f p q` under the
hypotheses of Theorem 4, proved via coercivity of `‖f x‖ ^ 2`,
away-from-origin Lipschitz continuity, and the uniform spectral lower bound on
`symNegJacobian f`. -/
theorem hasUniqueForwardSolutions_normPowerField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ ‖f x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {p q lam₀ : ℝ} (hp1 : p < 1) (hq : q < 0)
    (hspec : IsUniformPosDefSpectral (symNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (symNegJacobian f) f lam₀) :
    HasUniqueForwardSolutions (normPowerField f p q) := by
  have hlam₀ : 0 < lam₀ := lam₀_pos_of_spectral hspec
  let g := normPowerField f p q
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖f x‖ ^ 2
  have hV_cont : Continuous V := hf.continuous.norm.pow 2
  have hV0 : V 0 = 0 := by simp [V, hf0]
  have hV_pos : ∀ x ≠ 0, 0 < V x := fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr (hfne x hx))
  have hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} :=
    isCompact_sublevel_of_tendsto_atTop hV_cont
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcoerc)
  have hV_deriv : ∀ x ≠ 0, ∃ V' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt V V' x ∧ V' (g x) ≤ 0 := by
    intro x hx
    have hfx : f x ≠ 0 := hfne x hx
    have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    have hVd := hasFDerivAt_norm_rpow_of_ne (hf.differentiable one_ne_zero x) hfx 2
    simp only [sub_self, Real.rpow_zero, mul_one, show (fun y ↦ ‖f y‖ ^ (2 : ℝ)) = V from
      funext fun y ↦ Real.rpow_natCast ‖f y‖ 2] at hVd
    refine ⟨_, hVd, ?_⟩
    let c_scale : ℝ := (‖f x‖ ^ p)⁻¹ + (‖f x‖ ^ q)⁻¹
    have hc_pos : 0 < c_scale := add_pos
      (inv_pos.mpr (Real.rpow_pos_of_pos hnfx p)) (inv_pos.mpr (Real.rpow_pos_of_pos hnfx q))
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, g, normPowerField_of_ne f p q hx,
      map_smul]
    have hinner : ((‖f x‖ ^ p)⁻¹ + (‖f x‖ ^ q)⁻¹) * (2 * inner ℝ (f x) (fderiv ℝ f x (f x))) =
        c_scale * (-inner ℝ (f x) (Matrix.toEuclideanLin (symNegJacobian f x) (f x))) := by
      dsimp only [c_scale]; rw [inner_toEuclideanLin_symNegJacobian]; ring
    rw [hinner]
    have hspec_bd := inner_toEuclideanLin_ge_of_spectral hf0 hspec x
    have hlam_nn : 0 ≤ lam₀ * ‖f x‖ ^ 2 := mul_nonneg hlam₀.le (sq_nonneg _)
    nlinarith
  have h := ODE.existsUnique_globalAutoODESol_of_lyapunov_locallyLipschitz_off
    (continuous_normPowerField hf.continuous hf0 hp1 hq)
    (exists_ball_lipschitzOnWith_normPowerField hf hfne p q)
    hV_cont hV0 hV_pos hV_comp hV_deriv
  exact fun x₀ ↦ ⟨h.1 x₀, h.2 x₀⟩

/-- **Theorem 4 (`\label{thm: FxTS second order}`, lines 425–478 of `main.tex`)**:
Assume $f : \mathbb{R}^n \to \mathbb{R}^n$ is $C^1$ with $f(0) = 0$, $f(x) \ne 0$ for $x \ne 0$,
coercive ($\lim_{\|x\| \to \infty} \|f(x)\| = \infty$), $0 < p < 1$, $q < 0$, and
$H(x) = -(\nabla f(x) + \nabla f(x)^T)$ satisfies either spectral condition `(i)` or `(ii)` with
lower bound $\lambda_0 > 0$. Then:
(a) The origin is globally asymptotically stable (`IsGloballyAsymptoticallyStable f`) for
    $\dot{x} = f(x)$; and
(b) The origin is fixed-time stable for `normPowerField f p q` with settling-time function bounded
    uniformly by
    $$T(x_0) \le \frac{1}{\lambda_0(1 - (2-p)/2)} + \frac{1}{\lambda_0((2-q)/2 - 1)}.$$ -/
theorem gas_and_normPower_fxts {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ ‖f x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {p q lam₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0)
    (hspec : IsUniformPosDefSpectral (symNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (symNegJacobian f) f lam₀) :
    IsGloballyAsymptoticallyStable f ∧
      IsLyapunovStable (normPowerField f p q) ∧
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x₀, 0 ≤ T x₀ ∧
          T x₀ ≤ 1 / (lam₀ * (1 - (2 - p) / 2)) + 1 / (lam₀ * ((2 - q) / 2 - 1))) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution (normPowerField f p q) x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0 := by
  have hlam₀ : 0 < lam₀ := lam₀_pos_of_spectral hspec
  have huniq_mod : HasUniqueForwardSolutions (normPowerField f p q) :=
    hasUniqueForwardSolutions_normPowerField hf hf0 hfne hcoerc hp1 hq hspec
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖f x‖ ^ 2
  have hV_cont : Continuous V := hf.continuous.norm.pow 2
  have hV0 : V 0 = 0 := by simp [V, hf0]
  have hV_pos : ∀ x, x ≠ 0 → 0 < V x := fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr (hfne x hx))
  have hV_rad : Filter.Tendsto V (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcoerc
  have hV_comp : ∀ c : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} :=
    isCompact_sublevel_of_tendsto_atTop hV_cont hV_rad
  have hV_exp : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, V (x t) ≤ V (x 0) * Real.exp (-lam₀ * t) := by
    intro x hx t ht
    let V' : ℝ → ℝ := fun s ↦
      -inner ℝ (f (x s)) (Matrix.toEuclideanLin (symNegJacobian f (x s)) (f (x s)))
    have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (V ∘ x) (V' s) (Set.Ici s) s :=
      fun s (hs : 0 ≤ s) ↦ (ODE.hasDerivWithinAt_norm_sq
        ((hf.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivWithinAt s
          ((hx.2 s hs).mono (Set.Ici_subset_Ici.mpr hs)))).congr_deriv (by
        dsimp only [V', Function.comp_apply]; rw [inner_toEuclideanLin_symNegJacobian]; ring)
    have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -lam₀ * (V ∘ x) s := fun s _ ↦ by
      dsimp only [V', Function.comp_apply, V]
      linarith [inner_toEuclideanLin_ge_of_spectral hf0 hspec (x s)]
    simpa [Function.comp_apply, sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (hV_cont.comp_continuousOn hx.continuousOn) hVd hle ht
  have hV_noninc : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution f x →
      ∀ t ≥ 0, V (x t) ≤ V (x 0) := fun x hx t ht ↦ (hV_exp x hx t ht).trans
    (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hgas : IsGloballyAsymptoticallyStable f := by
    refine ⟨by simp, isLyapunovStable_of_lyapunov_noninc hV_cont hV0 hV_pos hV_comp hV_noninc,
      fun x hx _ ↦ ?_⟩
    exact tendsto_zero_of_lyapunov_tendsto_zero hV_cont hV_pos hV_comp (hV_noninc x hx)
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hV_exp x hx t ht⟩)
        (by simpa using (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam₀))).const_mul (V (x 0))))
  let g := normPowerField f p q; let α' : ℝ := (2 - p) / 2; let β' : ℝ := (2 - q) / 2
  have hdini : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution g x →
      ∀ t ≥ 0, x t ≠ 0 →
        upperRightDiniDeriv (V ∘ x) t ≤
          ((-lam₀ * (V (x t)) ^ α' - lam₀ * (V (x t)) ^ β' : ℝ) : EReal) := by
    intro x hx t ht hxt
    have hfxs : HasDerivWithinAt (fun u ↦ f (x u)) (fderiv ℝ f (x t) (g (x t))) (Set.Ici t) t :=
      (hf.differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivWithinAt t
        ((hx.2 t ht).mono (Set.Ici_subset_Ici.mpr ht))
    change upperRightDiniDeriv (fun u ↦ ‖f (x u)‖ ^ 2) t ≤ _
    rw [upperRightDiniDeriv_eq_of_hasDerivWithinAt (ODE.hasDerivWithinAt_norm_sq hfxs),
      EReal.coe_le_coe_iff]
    have hnfx : 0 < ‖f (x t)‖ := norm_pos_iff.mpr (hfne (x t) hxt)
    let c_scale : ℝ := (‖f (x t)‖ ^ p)⁻¹ + (‖f (x t)‖ ^ q)⁻¹
    have hc_pos : 0 < c_scale := add_pos
      (inv_pos.mpr (Real.rpow_pos_of_pos hnfx p)) (inv_pos.mpr (Real.rpow_pos_of_pos hnfx q))
    have hpow_aux : ∀ r : ℝ,
        ‖f (x t)‖ ^ 2 * (‖f (x t)‖ ^ r)⁻¹ = (V (x t)) ^ ((2 - r) / 2) := fun r ↦ by
      dsimp only [V]; rw [← Real.rpow_natCast ‖f (x t)‖ 2, ← Real.rpow_neg hnfx.le,
        ← Real.rpow_add hnfx, ← Real.rpow_mul hnfx.le]; congr 1; ring
    rw [show 2 * inner ℝ (f (x t)) (fderiv ℝ f (x t) (g (x t))) =
        c_scale * (-inner ℝ (f (x t)) (Matrix.toEuclideanLin (symNegJacobian f (x t)) (f (x t)))) by
      dsimp only [g, c_scale]; rw [normPowerField_of_ne f p q hxt, map_smul,
        real_inner_smul_right, inner_toEuclideanLin_symNegJacobian]; ring]
    calc c_scale * (-inner ℝ (f (x t)) (Matrix.toEuclideanLin (symNegJacobian f (x t)) (f (x t))))
        ≤ c_scale * (-(lam₀ * ‖f (x t)‖ ^ 2)) := mul_le_mul_of_nonneg_left
            (neg_le_neg (inner_toEuclideanLin_ge_of_spectral hf0 hspec (x t))) hc_pos.le
      _ = -lam₀ * (‖f (x t)‖ ^ 2 * (‖f (x t)‖ ^ p)⁻¹ + ‖f (x t)‖ ^ 2 * (‖f (x t)‖ ^ q)⁻¹) := by
            dsimp only [c_scale]; ring
      _ = -lam₀ * (V (x t)) ^ α' - lam₀ * (V (x t)) ^ β' := by rw [hpow_aux p, hpow_aux q]; ring
  obtain ⟨hlyap_mod, T, hT_bd, hT_conv⟩ :=
    isFixedTimeStable_of_dini_rpow_add (normPowerField_zero f p q) huniq_mod hV_cont hV0 hV_pos
      hlam₀ hlam₀ (by dsimp only [α']; linarith) (by dsimp only [α']; linarith)
      (by dsimp only [β']; linarith) hdini
  exact ⟨hgas, hlyap_mod, T, hT_bd, hT_conv⟩

/-- **Theorem 4 (packaged as `IsFixedTimeStable`)**: under the assumptions of
`gas_and_normPower_fxts`, $\dot{x} = f(x)$ is globally asymptotically stable and
`normPowerField f p q` is fixed-time stable. -/
theorem gas_and_normPower_isFixedTimeStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ ‖f x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop)
    {p q lam₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : q < 0)
    (hspec : IsUniformPosDefSpectral (symNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (symNegJacobian f) f lam₀) :
    IsGloballyAsymptoticallyStable f ∧ IsFixedTimeStable (normPowerField f p q) := by
  have hlam₀ : 0 < lam₀ := lam₀_pos_of_spectral hspec
  obtain ⟨hgas, hlyap, T, hT_bd, hT_conv⟩ :=
    gas_and_normPower_fxts hf hf0 hfne hcoerc hp0 hp1 hq hspec
  exact ⟨hgas, hlyap, T, _, add_pos (one_div_pos.mpr (mul_pos hlam₀ (by linarith)))
    (one_div_pos.mpr (mul_pos hlam₀ (by linarith))), hT_bd, hT_conv⟩

end Theorem4

/-! ### 3. Theorem 5 (`\label{thm: FxTS second order gradient field}`, Lines 499–565) -/

section Theorem5

private lemma lineIntegralPotential_nonneg_and_pos_of_spectral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hfne : ∀ x ≠ 0, f x ≠ 0) {lam₀ : ℝ}
    (hspec : IsUniformPosDefSpectral (halfSymNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (halfSymNegJacobian f) f lam₀) :
    (∀ x, 0 ≤ lineIntegralPotential f x) ∧ (∀ x, x ≠ 0 → 0 < lineIntegralPotential f x) := by
  have hpsd_all : ∀ y ≠ 0, (halfSymNegJacobian f y).PosSemidef := by
    intro y hy; rcases hspec with ⟨hn1, hlam_pos, hpos⟩ | ⟨_, _, _, hpsd, _⟩
    · obtain ⟨hH, heig⟩ := hpos y hy
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact (hH.posDef_of_eigenvalues₀_last_pos (lt_of_lt_of_le hlam_pos heig)).posSemidef
    · exact hpsd y hy
  have hnonneg : ∀ x, 0 ≤ lineIntegralPotential f x := by
    intro x; by_cases hx : x = 0
    · subst hx; simp
    · let h : ℝ → ℝ := fun s ↦ inner ℝ (f (s • x)) x
      have hh0 : h 0 = 0 := by simp [h, hf0]
      have hh_anti : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ 0 := by
        intro s hs; rcases eq_or_lt_of_le hs.1 with rfl | _
        · exact hh0.le
        · have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
              HasDerivAt (fun t : ℝ ↦ inner ℝ (f (t • x)) x)
                (-inner ℝ x (Matrix.toEuclideanLin (halfSymNegJacobian f (u • x)) x)) u :=
            fun u _ ↦ (((hf.differentiable one_ne_zero (u • x)).hasFDerivAt.comp_hasDerivAt u
              (by simpa using (hasDerivAt_id u).smul_const x)).inner (𝕜 := ℝ)
              (hasDerivAt_const u x)).congr_deriv (by
                rw [inner_toEuclideanLin_halfSymNegJacobian,
                  real_inner_comm ((fderiv ℝ f (u • x)) x) x]; simp)
          have hanti : AntitoneOn (fun t : ℝ ↦ inner ℝ (f (t • x)) x) (Set.Icc 0 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
              ((hf.continuous.comp ((continuous_id : Continuous (fun t : ℝ ↦ t)).smul
                continuous_const)).inner continuous_const).continuousOn
              (fun u hu ↦ (hderiv u (by simpa using hu)).differentiableAt.differentiableWithinAt)
              (fun u hu ↦ by
                have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hu
                rw [(hderiv u hu').deriv]
                have hpos := (hpsd_all (u • x) (smul_ne_zero hu'.1.ne' hx)).2
                  (Finsupp.onFinset Finset.univ (fun i ↦ x.ofLp i) (fun _ _ ↦ Finset.mem_univ _))
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpos
                simp only [Finsupp.sum_fintype, Finsupp.onFinset_apply, star_trivial, mul_zero,
                  implies_true] at hpos
                have hquad :
                    0 ≤ inner ℝ x (Matrix.toEuclideanLin (halfSymNegJacobian f (u • x)) x) := by
                  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                    Finset.mul_sum, mul_comm, mul_left_comm] using hpos
                linarith)
          have hle0 := hanti (Set.left_mem_Icc.mpr zero_le_one) hs hs.1
          change h s ≤ h 0 at hle0; linarith
      have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, -h u :=
        intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ neg_nonneg.mpr (hh_anti u hu)
      rw [intervalIntegral.integral_neg] at hint_nonneg
      rw [lineIntegralPotential_def]; exact hint_nonneg
  refine ⟨hnonneg, fun x hx ↦ ?_⟩
  let V := lineIntegralPotential f
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • f x) (f x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f x)).const_add x
  have hgrad0 : HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-f x))
      (x + (0 : ℝ) • f x) := by
    simpa using (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).hasFDerivAt
  have hderiv : HasDerivAt (fun s : ℝ ↦ V (x + s • f x)) (-(‖f x‖ ^ 2)) 0 := by
    have hcomp := hgrad0.comp_hasDerivAt 0 hline
    exact hcomp.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
  have hneg : -(‖f x‖ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hfne x hx)))
  have hsl_ev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      slope (fun s ↦ V (x + s • f x)) 0 s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := ({0} : Set ℝ)ᶜ)
        fun _ hs ↦ ne_of_gt hs)).eventually (gt_mem_nhds hneg)
  obtain ⟨s, hs_pos, hs_sl⟩ :=
    (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hsl_ev)
  dsimp only [slope] at hs_sl
  change (s - 0)⁻¹ • (V (x + s • f x) -ᵥ V (x + (0 : ℝ) • f x)) < 0 at hs_sl
  rw [zero_smul, add_zero, vsub_eq_sub, sub_zero, smul_eq_mul,
    inv_mul_lt_iff₀ hs_pos, mul_zero] at hs_sl
  linarith [hnonneg (x + s • f x)]

/-- Global forward existence and uniqueness of solutions for `piecewiseNormField f α β c` under
the gradient-field, potential-coercivity, and spectral hypotheses of Theorem 5. -/
theorem hasUniqueForwardSolutions_piecewiseNormField {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ -lineIntegralPotential f x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    {α β c lam₀ : ℝ} (hα1 : α < 1) (hβ : β < 0) (hc : 0 < c)
    (hspec : IsUniformPosDefSpectral (halfSymNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (halfSymNegJacobian f) f lam₀) :
    HasUniqueForwardSolutions (piecewiseNormField f α β c) := by
  let g := piecewiseNormField f α β c
  let V := lineIntegralPotential f
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).continuousAt
  have hV0 : V 0 = 0 := lineIntegralPotential_zero f
  obtain ⟨_, hV_pos⟩ := lineIntegralPotential_nonneg_and_pos_of_spectral hgrad hf hf0 hfne hspec
  have hV_comp : ∀ r : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ r} :=
    isCompact_sublevel_of_tendsto_atTop hV_cont (Filter.tendsto_neg_atBot_iff.mp hcoerc)
  have hV_deriv : ∀ x ≠ 0, ∃ V' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt V V' x ∧ V' (g x) ≤ 0 := by
    intro x hx
    have hVd := (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).hasFDerivAt
    refine ⟨_, hVd, ?_⟩
    have hlie : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-f x) (g x) =
        smoothLieDeriv g V x := by
      rw [smoothLieDeriv_fderiv, hVd.fderiv]
    rw [hlie]
    have hfx0 : f x ≠ 0 := hfne x hx
    by_cases hfx1 : ‖f x‖ ≤ 1
    · rw [smoothLieDeriv_lineIntegralPotential_of_le_one hgrad hf.continuous α β c hx hfx0 hfx1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [smoothLieDeriv_lineIntegralPotential_of_one_lt hgrad hf.continuous α β c hx
        (lt_of_not_ge hfx1)]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have h := ODE.existsUnique_globalAutoODESol_of_lyapunov_locallyLipschitz_off
    (continuous_piecewiseNormField hf.continuous hf0 hα1 hβ)
    (exists_ball_lipschitzOnWith_piecewiseNormField hf hfne α β c)
    hV_cont hV0 hV_pos hV_comp hV_deriv
  exact fun x₀ ↦ ⟨h.1 x₀, h.2 x₀⟩

/-- **Theorem 5 (`\label{thm: FxTS second order gradient field}`, lines 499–565 of `main.tex`)**:
Assume $f : \mathbb{R}^n \to \mathbb{R}^n$ is a $C^1$ negative gradient field ($f = -\nabla U$)
with $f(0) = 0$, $f(x) \ne 0$ for $x \ne 0$, coercive potential
$V(x) = -\int_0^x f(y)^T\,dy \to \infty$ as $\|x\| \to \infty$, $0 < \alpha < 1$, $\beta < 0$,
$c = \mathrm{piecewiseMatchConst}\;\alpha\;\beta$, and $H(x) = -\frac{1}{2}(\nabla f(x) +
\nabla f(x)^T)$ satisfies either spectral condition `(i)` or `(ii)` with lower bound
$\lambda_0 > 0$. Then the origin is fixed-time stable for `piecewiseNormField f α β c` with the
exact uniform settling-time bound of `main.tex:562`:
$$T(x_0) \le \frac{2 c^{p-2}}{(2-\alpha)\lambda_0(1-p)} +
  \frac{2 c^{q-2}}{(2-\beta)\lambda_0(q-1)}.$$ -/
theorem piecewiseNorm_gradient_fxts {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ -lineIntegralPotential f x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    {α β lam₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : β < 0)
    (hspec : IsUniformPosDefSpectral (halfSymNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (halfSymNegJacobian f) f lam₀) :
    let c := piecewiseMatchConst α β
    let p := (2 - 2 * α) / (2 - α); let q := (2 - 2 * β) / (2 - β)
    let T_M := 2 * c ^ (p - 2) / ((2 - α) * lam₀ * (1 - p)) +
      2 * c ^ (q - 2) / ((2 - β) * lam₀ * (q - 1))
    IsLyapunovStable (piecewiseNormField f α β c) ∧
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x₀, 0 ≤ T x₀ ∧ T x₀ ≤ T_M) ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsOdeSolution (piecewiseNormField f α β c) x → x 0 = x₀ →
            Filter.Tendsto x (nhdsWithin (T x₀) (Set.Ici 0)) (nhds 0) ∧ ∀ t ≥ T x₀, x t = 0 := by
  intro c p q T_M
  have hlam₀ : 0 < lam₀ := lam₀_pos_of_spectral hspec
  have hc_pos : 0 < c := piecewiseMatchConst_pos hα1 hβ
  have hc_lt1 : c < 1 := piecewiseMatchConst_lt_one hα0 hα1 hβ
  have hp0 : 0 < p := div_pos (by linarith) (by linarith)
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by linarith)]; linarith
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have huniq : HasUniqueForwardSolutions (piecewiseNormField f α β c) :=
    hasUniqueForwardSolutions_piecewiseNormField hgrad hf hf0 hfne hcoerc hα1 hβ hc_pos hspec
  let g := piecewiseNormField f α β c
  let V := lineIntegralPotential f
  have hg_cont : Continuous g := continuous_piecewiseNormField hf.continuous hf0 hα1 hβ
  have hg0 : g 0 = 0 := piecewiseNormField_zero f α β c
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_lineIntegralPotential hgrad hf.continuous x).continuousAt
  have hV0 : V 0 = 0 := lineIntegralPotential_zero f
  have hV_comp : ∀ r : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ r} :=
    isCompact_sublevel_of_tendsto_atTop hV_cont (Filter.tendsto_neg_atBot_iff.mp hcoerc)
  obtain ⟨_, hV_pos⟩ :=
    lineIntegralPotential_nonneg_and_pos_of_spectral hgrad hf hf0 hfne hspec
  have hLV_nonpos : ∀ x, smoothLieDeriv g V x ≤ 0 := by
    intro x; by_cases hx : x = 0
    · subst hx
      rw [smoothLieDeriv_fderiv,
        (hasGradientAt_lineIntegralPotential hgrad hf.continuous 0).hasFDerivAt.fderiv, hg0,
        map_zero]
    · have hfx0 : f x ≠ 0 := hfne x hx
      by_cases hfx1 : ‖f x‖ ≤ 1
      · rw [smoothLieDeriv_lineIntegralPotential_of_le_one hgrad hf.continuous α β c hx hfx0 hfx1]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [smoothLieDeriv_lineIntegralPotential_of_one_lt hgrad hf.continuous α β c hx
          (lt_of_not_ge hfx1)]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
  have hV_noninc : ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsOdeSolution g x →
      ∀ t ≥ 0, V (x t) ≤ V (x 0) := by
    intro x hx t ht
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (V ∘ x) (smoothLieDeriv g V (x s)) s :=
      fun s hs ↦ by
        refine ((hasGradientAt_lineIntegralPotential hgrad hf.continuous
          (x s)).hasFDerivAt.comp_hasDerivAt s (hx.hasDerivAt hs.1)).congr_deriv ?_
        rw [smoothLieDeriv_fderiv,
          (hasGradientAt_lineIntegralPotential hgrad hf.continuous (x s)).hasFDerivAt.fderiv]
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (hV_cont.comp_continuousOn (hx.continuousOn.mono Set.Icc_subset_Ici_self))
      (fun s hs ↦ (hderiv s (by simpa using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo (0 : ℝ) t := by simpa using hs
        rw [(hderiv s hs').deriv]; exact hLV_nonpos (x s))
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hlyap : IsLyapunovStable g :=
    isLyapunovStable_of_lyapunov_noninc hV_cont hV0 hV_pos hV_comp hV_noninc
  let W₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c * ‖f x‖ ^ (2 - α)
  let W₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c * ‖f x‖ ^ (2 - β)
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (W₁ x) (W₂ x)
  have hW₁_c1 : ContDiff ℝ 1 W₁ :=
    contDiff_const.mul (contDiff_norm_rpow_of_one_lt hf (by linarith))
  have hW₂_c1 : ContDiff ℝ 1 W₂ :=
    contDiff_const.mul (contDiff_norm_rpow_of_one_lt hf (by linarith))
  have hW_reg : IsClarkeRegular W := isClarkeRegular_max_of_contDiff hW₁_c1 hW₂_c1
  have hW_nonneg : ∀ x, 0 ≤ W x := fun x ↦
    le_max_of_le_left (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  have hW_zero_iff : ∀ x, W x = 0 ↔ x = 0 := by
    intro x
    refine ⟨fun hW0 ↦ ?_, fun hx0 ↦ by subst hx0; simp [W, W₁, W₂, hf0,
      Real.zero_rpow (show 2 - α ≠ 0 by linarith), Real.zero_rpow (show 2 - β ≠ 0 by linarith)]⟩
    have hrpow0 : ‖f x‖ ^ (2 - α) = 0 := ((mul_eq_zero.mp (le_antisymm
      (hW0 ▸ le_max_left (W₁ x) (W₂ x))
      (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))).resolve_left hc_pos.ne')
    by_contra hx0
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hfne x hx0)) _).ne' hrpow0
  have hspec_rpow : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), f x ≠ 0 → r < 2 →
      -(c ^ 2 * (2 - r) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
        ‖f x‖ ^ (-2 * r)) ≤ -c ^ 2 * (2 - r) * lam₀ * ‖f x‖ ^ (2 - 2 * r) := by
    intro x r hfx0 hr2; have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx0
    have hpow : ‖f x‖ ^ 2 * ‖f x‖ ^ (-2 * r) = ‖f x‖ ^ (2 - 2 * r) := by
      rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add hnfx]; congr 1; ring
    have hcoeff : 0 ≤ c ^ 2 * (2 - r) * ‖f x‖ ^ (-2 * r) := by
      have : 0 < 2 - r := by linarith
      positivity
    calc -(c ^ 2 * (2 - r) * inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
            ‖f x‖ ^ (-2 * r))
        ≤ -(c ^ 2 * (2 - r) * ‖f x‖ ^ (-2 * r) * (lam₀ * ‖f x‖ ^ 2)) := by
            nlinarith [mul_le_mul_of_nonneg_left (inner_toEuclideanLin_ge_of_spectral hf0 hspec x)
              hcoeff]
      _ = -c ^ 2 * (2 - r) * lam₀ * ‖f x‖ ^ (2 - 2 * r) := by rw [← hpow]; ring
  have hLW₁_le : ∀ x ≠ 0, ‖f x‖ ≤ 1 →
      smoothLieDeriv g W₁ x ≤ -c ^ 2 * (2 - α) * lam₀ * ‖f x‖ ^ (2 - 2 * α) := by
    intro x hx hfx1; have hfx0 : f x ≠ 0 := hfne x hx
    have hd_neg : fderiv ℝ (fun y ↦ -W₁ y) x = -fderiv ℝ W₁ x :=
      ((hW₁_c1.differentiable one_ne_zero x).hasFDerivAt.neg).fderiv
    have hd : smoothLieDeriv g W₁ x = -smoothLieDeriv g (fun y ↦ -W₁ y) x := by
      rw [smoothLieDeriv_fderiv, smoothLieDeriv_fderiv, hd_neg, neg_apply]
      ring
    rw [hd, show (fun y ↦ -W₁ y) = fun y ↦ -c * ‖f y‖ ^ (2 - α) by ext y; dsimp only [W₁]; ring,
      smoothLieDeriv_branch_of_le_one hf α β c hx hfx0 hfx1]
    exact hspec_rpow x α hfx0 (by linarith)
  have hLW₂_le : ∀ x ≠ 0, 1 ≤ ‖f x‖ →
      smoothLieDeriv g W₂ x ≤ -c ^ 2 * (2 - β) * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by
    intro x hx hfx1; have hfx0 : f x ≠ 0 := hfne x hx
    have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr hfx0
    have hg_val : g x = (c * (‖f x‖ ^ β)⁻¹) • f x := by
      dsimp only [g]; rcases eq_or_lt_of_le hfx1 with h_eq1 | h_gt1
      · rw [piecewiseNormField_of_ne_of_le_one f α β c hx (by linarith), ← h_eq1,
          Real.one_rpow, Real.one_rpow]
      · exact piecewiseNormField_of_ne_of_one_lt f α β c hx h_gt1
    have hd_W₂ : HasFDerivAt W₂ ((c * ((2 - β) * ‖f x‖ ^ (2 - β - 2))) •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (f x)).comp (fderiv ℝ f x))) x := by
      simpa [W₂, mul_smul] using
        (hasFDerivAt_norm_rpow_of_ne (hf.differentiable one_ne_zero x) hfx0 (2 - β)).const_mul c
    have hLW₂_eq : smoothLieDeriv g W₂ x = -(c ^ 2 * (2 - β) *
        inner ℝ (f x) (Matrix.toEuclideanLin (halfSymNegJacobian f x) (f x)) *
        ‖f x‖ ^ (-2 * β)) := by
      rw [smoothLieDeriv_fderiv, hd_W₂.fderiv, hg_val]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rw [inner_toEuclideanLin_halfSymNegJacobian, ← Real.rpow_neg hnfx.le]
      have hpow_b : ‖f x‖ ^ (2 - β - 2) * ‖f x‖ ^ (-β) = ‖f x‖ ^ (-2 * β) := by
        rw [← Real.rpow_add hnfx]; congr 1; ring
      calc c * ‖f x‖ ^ (-β) *
              (c * ((2 - β) * ‖f x‖ ^ (2 - β - 2)) * inner ℝ (f x) (fderiv ℝ f x (f x)))
          = c ^ 2 * (2 - β) * inner ℝ (f x) (fderiv ℝ f x (f x)) *
              (‖f x‖ ^ (2 - β - 2) * ‖f x‖ ^ (-β)) := by ring
        _ = -(c ^ 2 * (2 - β) * (-inner ℝ (f x) (fderiv ℝ f x (f x))) * ‖f x‖ ^ (-2 * β)) := by
              rw [hpow_b]; ring
    rw [hLW₂_eq]; exact hspec_rpow x β hfx0 (by linarith)
  have hs_of_gt : ∀ {F₁ F₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)},
      ContDiff ℝ 1 F₁ → ContDiff ℝ 1 F₂ → F₂ x < F₁ x →
      HasStrictFDerivAt (fun y ↦ max (F₁ y) (F₂ y)) (innerSL ℝ (gradient F₁ x)) x := by
    intro F₁ F₂ x hF₁ hF₂ hgt
    have hev : (fun y ↦ max (F₁ y) (F₂ y)) =ᶠ[nhds x] F₁ := by
      filter_upwards [(isOpen_lt hF₂.continuous hF₁.continuous).mem_nhds hgt] with y hy
      exact max_eq_left hy.le
    refine ((hF₁.contDiffAt (x := x)).hasStrictFDerivAt
      ((hF₁.differentiable one_ne_zero x).hasFDerivAt) one_ne_zero).congr_of_eventuallyEq
      hev.symm |>.congr_fderiv ?_
    ext v; simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h2α : 0 < 2 - α := by linarith
  have h2β : 0 < 2 - β := by linarith
  let k₁ : ℝ := ((2 - α) / 2) * c ^ (2 - p) * lam₀
  let k₂ : ℝ := ((2 - β) / 2) * c ^ (2 - q) * lam₀
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  have hW_dec_le1 : ∀ x ≠ 0, W x ≤ 1 → ∀ a ∈ setValuedLieDeriv g W x, a ≤ -k₁ * (W x) ^ p := by
    intro x hx _ a ha
    have hnfx : 0 < ‖f x‖ := norm_pos_iff.mpr (hfne x hx)
    have hpow_c : c ^ (2 - p) * c ^ p = c ^ 2 := by
      rw [← Real.rpow_add hc_pos, show 2 - p + p = 2 by ring, Real.rpow_two]
    rcases lt_trichotomy ‖f x‖ 1 with hlt1 | heq1 | hgt1
    · have hW₁_gt : W₂ x < W₁ x := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_exponent_gt hnfx hlt1 (by linarith)) hc_pos
      have hWx_eq : W x = W₁ x := max_eq_left hW₁_gt.le
      rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt g
        (hs_of_gt hW₁_c1 hW₂_c1 hW₁_gt), Set.mem_singleton_iff] at ha
      subst ha
      have hkW : k₁ * (W x) ^ p = ((2 - α) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ (2 - 2 * α) := by
        rw [hWx_eq]; dsimp only [W₁, k₁]
        rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hnfx.le _), ← Real.rpow_mul hnfx.le,
          show (2 - α) * p = 2 - 2 * α by dsimp only [p]; field_simp [h2α.ne']]
        calc ((2 - α) / 2) * c ^ (2 - p) * lam₀ * (c ^ p * ‖f x‖ ^ (2 - 2 * α))
            = ((2 - α) / 2) * (c ^ (2 - p) * c ^ p) * lam₀ * ‖f x‖ ^ (2 - 2 * α) := by ring
          _ = ((2 - α) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ (2 - 2 * α) := by rw [hpow_c]
      have hle_bd := hLW₁_le x hx hlt1.le
      have hpos_term : 0 ≤ c ^ 2 * (2 - α) * lam₀ * ‖f x‖ ^ (2 - 2 * α) := by positivity
      change smoothLieDeriv g W₁ x ≤ -k₁ * (W x) ^ p; linarith
    · have hWx_eq : W x = c := by simp [W, W₁, W₂, heq1]
      have hkW : k₁ * (W x) ^ p = ((2 - α) / 2) * c ^ 2 * lam₀ := by
        rw [hWx_eq]; dsimp only [k₁]
        calc ((2 - α) / 2) * c ^ (2 - p) * lam₀ * c ^ p
            = ((2 - α) / 2) * (c ^ (2 - p) * c ^ p) * lam₀ := by ring
          _ = ((2 - α) / 2) * c ^ 2 * lam₀ := by rw [hpow_c]
      have h1_le := hLW₁_le x hx heq1.le; have h2_le := hLW₂_le x hx heq1.ge
      rw [heq1, Real.one_rpow, mul_one] at h1_le h2_le
      have hpos_term : 0 ≤ c ^ 2 * (2 - α) * lam₀ := by positivity
      have hαβ_le : -c ^ 2 * (2 - β) * lam₀ ≤ -c ^ 2 * (2 - α) * lam₀ := by
        nlinarith [sq_nonneg c]
      exact (setValuedLieDeriv_max_le_of_contDiff g hW₁_c1 hW₂_c1 x ha).trans
        (by rw [show -k₁ * (W x) ^ p = -(k₁ * (W x) ^ p) by ring, hkW]
            refine max_le ?_ ?_ <;> linarith)
    · have hW₂_gt : W₁ x < W₂ x := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_exponent_lt hgt1 (by linarith)) hc_pos
      have hWx_eq : W x = W₂ x := max_eq_right hW₂_gt.le
      have hs₂ : HasStrictFDerivAt W (innerSL ℝ (gradient W₂ x)) x := by
        simpa only [W, max_comm] using hs_of_gt hW₂_c1 hW₁_c1 hW₂_gt
      rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt g hs₂, Set.mem_singleton_iff] at ha
      subst ha
      have hkW : k₁ * (W x) ^ p = ((2 - α) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ ((2 - β) * p) := by
        rw [hWx_eq]; dsimp only [W₂, k₁]
        rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hnfx.le _), ← Real.rpow_mul hnfx.le]
        calc ((2 - α) / 2) * c ^ (2 - p) * lam₀ * (c ^ p * ‖f x‖ ^ ((2 - β) * p))
            = ((2 - α) / 2) * (c ^ (2 - p) * c ^ p) * lam₀ * ‖f x‖ ^ ((2 - β) * p) := by ring
          _ = ((2 - α) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ ((2 - β) * p) := by rw [hpow_c]
      have hrpow_le : ‖f x‖ ^ ((2 - β) * p) ≤ ‖f x‖ ^ (2 - 2 * β) :=
        Real.rpow_le_rpow_of_exponent_le hgt1.le (by nlinarith)
      have hcoeff_le : ((2 - α) / 2) * c ^ 2 * lam₀ ≤ c ^ 2 * (2 - β) * lam₀ := by
        nlinarith [mul_nonneg (sq_nonneg c) hlam₀.le]
      have hkW_le : k₁ * (W x) ^ p ≤ c ^ 2 * (2 - β) * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by
        rw [hkW]; exact mul_le_mul hcoeff_le hrpow_le (Real.rpow_nonneg hnfx.le _) (by positivity)
      have hle_bd := hLW₂_le x hx hgt1.le
      change smoothLieDeriv g W₂ x ≤ -k₁ * (W x) ^ p; linarith
  have hW_dec_gt1 : ∀ x, 1 < W x → ∀ a ∈ setValuedLieDeriv g W x, a ≤ -k₂ * (W x) ^ q := by
    intro x hWx_gt1 a ha
    have hgt1 : 1 < ‖f x‖ := by
      by_contra hle1; push Not at hle1
      have hW₁_lt : W₁ x < 1 := (mul_le_of_le_one_right hc_pos.le
        (Real.rpow_le_one (norm_nonneg _) hle1 h2α.le)).trans_lt hc_lt1
      have hW₂_lt : W₂ x < 1 := (mul_le_of_le_one_right hc_pos.le
        (Real.rpow_le_one (norm_nonneg _) hle1 h2β.le)).trans_lt hc_lt1
      exact not_le_of_gt hWx_gt1 (max_le hW₁_lt.le hW₂_lt.le)
    have hfx0 : f x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith
    have hx : x ≠ 0 := fun h0 ↦ hfx0 (h0 ▸ hf0)
    have hnfx : 0 < ‖f x‖ := zero_lt_one.trans hgt1
    have hW₂_gt : W₁ x < W₂ x := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt hgt1 (by linarith)) hc_pos
    have hWx_eq : W x = W₂ x := max_eq_right hW₂_gt.le
    have hs₂ : HasStrictFDerivAt W (innerSL ℝ (gradient W₂ x)) x := by
      simpa only [W, max_comm] using hs_of_gt hW₂_c1 hW₁_c1 hW₂_gt
    rw [setValuedLieDeriv_eq_singleton_of_hasStrictFDerivAt g hs₂, Set.mem_singleton_iff] at ha
    subst ha
    have hpow_c : c ^ (2 - q) * c ^ q = c ^ 2 := by
      rw [← Real.rpow_add hc_pos, show 2 - q + q = 2 by ring, Real.rpow_two]
    have hkW : k₂ * (W x) ^ q = ((2 - β) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by
      rw [hWx_eq]; dsimp only [W₂, k₂]
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hnfx.le _), ← Real.rpow_mul hnfx.le,
        show (2 - β) * q = 2 - 2 * β by dsimp only [q]; field_simp [h2β.ne']]
      calc ((2 - β) / 2) * c ^ (2 - q) * lam₀ * (c ^ q * ‖f x‖ ^ (2 - 2 * β))
          = ((2 - β) / 2) * (c ^ (2 - q) * c ^ q) * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by ring
        _ = ((2 - β) / 2) * c ^ 2 * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by rw [hpow_c]
    have hle_bd := hLW₂_le x hx hgt1.le
    have hpos_term : 0 ≤ c ^ 2 * (2 - β) * lam₀ * ‖f x‖ ^ (2 - 2 * β) := by positivity
    change smoothLieDeriv g W₂ x ≤ -k₂ * (W x) ^ q; linarith
  have hW_nonpos : ∀ x, ∀ a ∈ setValuedLieDeriv g W x, a ≤ 0 := by
    intro x a ha
    by_cases hx0 : x = 0
    · subst hx0
      have h0_1 : smoothLieDeriv g W₁ 0 = 0 := by rw [smoothLieDeriv_fderiv, hg0, map_zero]
      have h0_2 : smoothLieDeriv g W₂ 0 = 0 := by rw [smoothLieDeriv_fderiv, hg0, map_zero]
      exact (setValuedLieDeriv_max_le_of_contDiff g hW₁_c1 hW₂_c1 0 ha).trans_eq
        (by rw [h0_1, h0_2, max_self])
    · by_cases hWx1 : W x ≤ 1
      · exact (hW_dec_le1 x hx0 hWx1 a ha).trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₁_pos.le)
            (Real.rpow_nonneg (hW_nonneg x) _))
      · exact (hW_dec_gt1 x (lt_of_not_ge hWx1) a ha).trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₂_pos.le)
            (Real.rpow_nonneg (hW_nonneg x) _))
  let T₁ : ℝ := 2 * c ^ (q - 2) / ((2 - β) * lam₀ * (q - 1))
  let T₂ : ℝ := 2 * c ^ (p - 2) / ((2 - α) * lam₀ * (1 - p))
  have hT₁_pos : 0 < T₁ := div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc_pos _))
    (mul_pos (mul_pos h2β hlam₀) (sub_pos.mpr hq1))
  have hT₂_pos : 0 < T₂ := div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc_pos _))
    (mul_pos (mul_pos h2α hlam₀) (sub_pos.mpr hp1))
  have hT₁_eq : T₁ = 1 / (k₂ * (q - 1)) := by
    dsimp only [T₁, k₂]
    rw [show c ^ (2 - q) = (c ^ (q - 2))⁻¹ by rw [← Real.rpow_neg hc_pos.le]; congr 1; ring]
    field_simp [h2β.ne', hlam₀.ne', (sub_pos.mpr hq1).ne']
  have hT₂_eq : T₂ = 1 / (k₁ * (1 - p)) := by
    dsimp only [T₂, k₁]
    rw [show c ^ (2 - p) = (c ^ (p - 2))⁻¹ by rw [← Real.rpow_neg hc_pos.le]; congr 1; ring]
    field_simp [h2α.ne', hlam₀.ne', (sub_pos.mpr hp1).ne']
  have hTM_pos : 0 < T_M := add_pos hT₂_pos hT₁_pos
  have hTM_eq : T₁ + T₂ = T_M := add_comm T₁ T₂
  have hreach_TM : ∀ x₀ : EuclideanSpace ℝ (Fin n), flowOfUnique g huniq x₀ T_M = 0 := by
    intro x₀; by_cases hx₀0 : x₀ = 0
    · rw [hx₀0, flowOfUnique_zero_eq_zero hg0 huniq hTM_pos.le]
    · let γ := flowOfUnique g huniq x₀
      obtain ⟨hac_W, hae_W⟩ := ac_and_ae_hasDerivAt_mem_setValuedLieDeriv hg_cont
        ((isFilippovSolution_iff_isOdeSolution_of_continuous hg_cont).mpr
          (flowOfUnique_spec huniq x₀).1) hW_reg
      have hWγ_anti : AntitoneOn (W ∘ γ) (Set.Ici 0) :=
        antitoneOn_of_ac_ae_deriv_nonpos hac_W
          (hae_W.mono fun t ⟨dW, hdW, hmem, _⟩ ↦ ⟨dW, hdW, hW_nonpos (γ t) dW hmem⟩)
      have hWT₁_le1 : W (γ T₁) ≤ 1 := by
        by_contra hgt1; push Not at hgt1
        have hpos_Icc : ∀ s ∈ Set.Icc 0 T₁, 0 < (W ∘ γ) s := fun s hs ↦
          (zero_lt_one.trans hgt1).trans_le (hWγ_anti hs.1 hT₁_pos.le hs.2)
        have hbar := ac_rpow_barrier (h := W ∘ γ) (M := k₂) (r := q) le_rfl hT₁_pos hk₂_pos
          hq1.ne' hac_W hpos_Icc (hae_W.mono fun s ⟨dW, hdW, hmem, _⟩ ↦
            ⟨dW, hdW, fun hs_icc _ ↦ hW_dec_gt1 (γ s)
              (hgt1.trans_le (hWγ_anti hs_icc.1 hT₁_pos.le hs_icc.2)) dW hmem⟩)
        dsimp only [Function.comp_apply] at hbar
        have hneg_rew : ∀ x : ℝ, x / (k₂ * (1 - q)) = -(x / (k₂ * (q - 1))) := fun x ↦ by
          rw [show k₂ * (1 - q) = -(k₂ * (q - 1)) by ring, div_neg]
        rw [hneg_rew, hneg_rew, sub_zero] at hbar
        have hbar' : -(W (γ T₁) ^ (1 - q) / (k₂ * (q - 1))) ≤
            -(W (γ 0) ^ (1 - q) / (k₂ * (q - 1))) - 1 / (k₂ * (q - 1)) := by rwa [← hT₁_eq]
        have hWT₁_rpow : (W (γ T₁)) ^ (1 - q) < 1 := by
          simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hgt1 (sub_neg.mpr hq1)
        have hb1 : 0 < (1 - (W (γ T₁)) ^ (1 - q)) / (k₂ * (q - 1)) :=
          div_pos (sub_pos.mpr hWT₁_rpow) (mul_pos hk₂_pos (sub_pos.mpr hq1))
        have hb2 : 0 < (W (γ 0)) ^ (1 - q) / (k₂ * (q - 1)) :=
          div_pos (Real.rpow_pos_of_pos (hpos_Icc 0 ⟨le_rfl, hT₁_pos.le⟩) _)
            (mul_pos hk₂_pos (sub_pos.mpr hq1))
        have hT₁_sub : 1 / (k₂ * (q - 1)) - (W (γ T₁)) ^ (1 - q) / (k₂ * (q - 1)) =
            (1 - (W (γ T₁)) ^ (1 - q)) / (k₂ * (q - 1)) := by rw [sub_div]
        linarith
      have hWTM_zero : W (γ T_M) = 0 := by
        rw [← hTM_eq]; by_contra hne0
        have hpos_end : 0 < W (γ (T₁ + T₂)) :=
          lt_of_le_of_ne (hW_nonneg (γ (T₁ + T₂))) (Ne.symm hne0)
        have hpos_Icc : ∀ s ∈ Set.Icc T₁ (T₁ + T₂), 0 < (W ∘ γ) s := fun s hs ↦
          hpos_end.trans_le (hWγ_anti (hT₁_pos.le.trans hs.1) (add_pos hT₁_pos hT₂_pos).le hs.2)
        have hbar := ac_rpow_barrier (h := W ∘ γ) (M := k₁) (r := p) hT₁_pos.le
          (by linarith : T₁ < T₁ + T₂) hk₁_pos hp1.ne hac_W hpos_Icc
          (hae_W.mono fun s ⟨dW, hdW, hmem, _⟩ ↦
            ⟨dW, hdW, fun hs_icc _ ↦ by
              have hle1 : W (γ s) ≤ 1 :=
                (hWγ_anti hT₁_pos.le (hT₁_pos.le.trans hs_icc.1) hs_icc.1).trans hWT₁_le1
              have hsne : γ s ≠ 0 := fun h0 ↦
                (hpos_Icc s hs_icc).ne' ((hW_zero_iff (γ s)).mpr h0)
              exact hW_dec_le1 (γ s) hsne hle1 dW hmem⟩)
        dsimp only [Function.comp_apply] at hbar
        have h1_pos : 0 < (W (γ (T₁ + T₂))) ^ (1 - p) / (k₁ * (1 - p)) :=
          div_pos (Real.rpow_pos_of_pos hpos_end _) (mul_pos hk₁_pos (sub_pos.mpr hp1))
        have hWT₁_pos : 0 < W (γ T₁) := hpos_Icc T₁ ⟨le_rfl, by linarith⟩
        have hWT₁_rpow : (W (γ T₁)) ^ (1 - p) ≤ 1 := by
          simpa using Real.rpow_le_rpow hWT₁_pos.le hWT₁_le1 (sub_pos.mpr hp1).le
        have h2_le := div_le_div_of_nonneg_right hWT₁_rpow (mul_pos hk₁_pos (sub_pos.mpr hp1)).le
        rw [add_sub_cancel_left] at hbar
        have hbar' : (W (γ (T₁ + T₂))) ^ (1 - p) / (k₁ * (1 - p)) ≤
            (W (γ T₁)) ^ (1 - p) / (k₁ * (1 - p)) - 1 / (k₁ * (1 - p)) := by rwa [← hT₂_eq]
        linarith
      exact (hW_zero_iff _).mp hWTM_zero
  let S : EuclideanSpace ℝ (Fin n) → Set ℝ :=
    fun x₀ ↦ {t : ℝ | 0 ≤ t ∧ flowOfUnique g huniq x₀ t = 0}
  have hS_closed : ∀ x₀, IsClosed (S x₀) := fun x₀ ↦ by
    rw [show S x₀ = Set.Ici 0 ∩ (Set.Ici 0 ∩ flowOfUnique g huniq x₀ ⁻¹' {0}) by ext t; simp [S]]
    exact isClosed_Ici.inter
      ((flowOfUnique_spec huniq x₀).1.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici
        (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))))
  let T : EuclideanSpace ℝ (Fin n) → ℝ := fun x₀ ↦ sInf (S x₀)
  refine ⟨hlyap, T, ?_, ?_⟩
  · intro x₀; exact ⟨((hS_closed x₀).csInf_mem ⟨T_M, hTM_pos.le, hreach_TM x₀⟩
      ⟨0, fun _ h ↦ h.1⟩).1, csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hTM_pos.le, hreach_TM x₀⟩⟩
  · intro x₀ x hx hx0
    have hTS : T x₀ ∈ S x₀ :=
      (hS_closed x₀).csInf_mem ⟨T_M, hTM_pos.le, hreach_TM x₀⟩ ⟨0, fun _ h ↦ h.1⟩
    have hzero : ∀ t ≥ T x₀, x t = 0 := fun t ht ↦ by
      have h1 := flowOfUnique_eq_of_isOdeSolution huniq hx hx0 (hTS.1.trans ht)
      have h2 := flowOfUnique_add huniq x₀ hTS.1 (sub_nonneg.mpr ht); rw [add_sub_cancel] at h2
      rw [h1, h2, hTS.2, flowOfUnique_zero_eq_zero hg0 huniq (sub_nonneg.mpr ht)]
    have hcont := (hx.continuousOn (T x₀) hTS.1).tendsto
    rw [hzero (T x₀) le_rfl] at hcont; exact ⟨hcont, hzero⟩

/-- **Theorem 5 (packaged as `IsFixedTimeStable`)**: under the assumptions of
`piecewiseNorm_gradient_fxts`, the origin is fixed-time stable for
`piecewiseNormField f α β (piecewiseMatchConst α β)`. -/
theorem piecewiseNorm_gradient_isFixedTimeStable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : IsGradientField f) (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hfne : ∀ x ≠ 0, f x ≠ 0)
    (hcoerc : Filter.Tendsto (fun x ↦ -lineIntegralPotential f x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    {α β lam₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : β < 0)
    (hspec : IsUniformPosDefSpectral (halfSymNegJacobian f) lam₀ ∨
      IsUniformSecondEigOrthogonalKernel (halfSymNegJacobian f) f lam₀) :
    IsFixedTimeStable (piecewiseNormField f α β (piecewiseMatchConst α β)) := by
  have hlam₀ : 0 < lam₀ := lam₀_pos_of_spectral hspec
  have hc_pos : 0 < piecewiseMatchConst α β := piecewiseMatchConst_pos hα1 hβ
  have hp1 : (2 - 2 * α) / (2 - α) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hq1 : 1 < (2 - 2 * β) / (2 - β) := by rw [one_lt_div (by linarith)]; linarith
  obtain ⟨hlyap, T, hT_bd, hT_conv⟩ :=
    piecewiseNorm_gradient_fxts hgrad hf hf0 hfne hcoerc hα0 hα1 hβ hspec
  exact ⟨hlyap, T, _, add_pos (div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc_pos _))
      (mul_pos (mul_pos (by linarith) hlam₀) (sub_pos.mpr hp1)))
    (div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc_pos _))
      (mul_pos (mul_pos (by linarith) hlam₀) (sub_pos.mpr hq1))), hT_bd, hT_conv⟩

end Theorem5

end Papers.arxiv_2603_22802
