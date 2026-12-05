module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17143.Aitken

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Convergence-Rate Analysis for 1D Aitken-Accelerated Schwarz

This module formalizes the repaired Section 2.4.2 scalar convergence-rate theorems for
Aitken-accelerated Schwarz in Giulia Sambataro and Irina Tezaur, *On the role of relaxation and
acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), proved under standard Lean axioms.

## Main declarations

- **Affine residual exactness (`RepairedTheorem1A`)**:
  `Papers.«arxiv-2603.17143».aitkenStep_of_affine_residual`,
  `Papers.«arxiv-2603.17143».hasConvOrder_two_of_affine_residual`.
- **Two-evaluation Steffensen–Aitken quadratic convergence (`RepairedTheorem1B`)**:
  `Papers.«arxiv-2603.17143».exists_lipschitzOnWith_deriv_of_contDiffAt_two`,
  `Papers.«arxiv-2603.17143».exists_aitkenStep_unrelaxed_quad_bound`,
  `Papers.«arxiv-2603.17143».steffensenAitkenSeq`,
  `Papers.«arxiv-2603.17143».exists_hasConvOrder_two_steffensenAitkenSeq`.
- **General $C^2$ dynamic Aitken secant bounds and golden-ratio order (`RepairedTheorem1C`)**:
  `Papers.«arxiv-2603.17143».exists_aitkenStep_bilinear_bound`,
  `Papers.«arxiv-2603.17143».exists_dynamicAitken_twoStep_and_rOrder`,
  `Papers.«arxiv-2603.17143».hasConvOrder_goldenRatio_of_bilinear_sandwich`,
  `Papers.«arxiv-2603.17143».hasConvOrder_goldenRatio_nonlinearCounterexampleSeq`.

## Source correspondence

- Section 2.4.2 (`\label{sec:aitken_conv_rate}`, Theorem 1 `\label{thm:aitken_conv}`,
  `\eqref{eq:linear_conv_fp}`–`\eqref{eq:aitken_p2}`, and local-convergence remark at lines
  761–766): `aitkenStep_of_affine_residual`, `hasConvOrder_two_of_affine_residual`,
  `exists_aitkenStep_bilinear_bound`, `exists_aitkenStep_unrelaxed_quad_bound`,
  `steffensenAitkenSeq`, `exists_hasConvOrder_two_steffensenAitkenSeq`,
  `exists_dynamicAitken_twoStep_and_rOrder`, `hasConvOrder_goldenRatio_of_bilinear_sandwich`,
  `hasConvOrder_goldenRatio_nonlinearCounterexampleSeq`.
-/

public section

namespace Papers.arxiv_2603_17143

section RepairedTheorem1A

/-- When $T(g) - g = a(g - g^\star)$ with $a \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$,
`aitkenParam` equals $-1 / a$ and `aitkenStep` hits $g^\star$ in one step. -/
theorem aitkenStep_of_affine_residual {T : ℝ → ℝ} {gStar a : ℝ} (ha : a ≠ 0)
    (hAff : ∀ g : ℝ, andersonResidual T g = a * (g - gStar))
    {gPrev gCurr : ℝ} (hne : gCurr ≠ gPrev) :
    aitkenParam T gPrev gCurr = -1 / a ∧ aitkenStep T gPrev gCurr = gStar := by
  have hdiff : andersonResidual T gCurr - andersonResidual T gPrev = a * (gCurr - gPrev) := by
    rw [hAff gCurr, hAff gPrev]; ring
  have hδ : andersonResidual T gCurr ≠ andersonResidual T gPrev := fun heq ↦
    (mul_ne_zero ha (sub_ne_zero.mpr hne)) (by rw [← hdiff, sub_eq_zero.mpr heq])
  have hparam : aitkenParam T gPrev gCurr = -1 / a := by
    rw [aitkenParam_real_eq_neg_div T hδ, hdiff]; field_simp [ha, sub_ne_zero.mpr hne]
  refine ⟨hparam, ?_⟩
  rw [aitkenStep_apply, hparam, hAff gCurr, smul_eq_mul]; field_simp [ha]; ring

/-- If $T(g) - g = a(g - g^\star)$ with $a \ne 0$, every `IsAitkenScheduleSeq` with $N_0 \ge 2$
and $\rho_1 \ne 0$ reaches $g^\star$ at $k = N_0 + 1$ and converges with Q-order $p = 2$. -/
theorem hasConvOrder_two_of_affine_residual {T : ℝ → ℝ} {gStar a ρ₁ : ℝ} {N₀ : ℕ} {g : ℕ → ℝ}
    (ha : a ≠ 0) (hAff : ∀ x : ℝ, andersonResidual T x = a * (x - gStar))
    (hN₀ : 2 ≤ N₀) (hρ₁ : ρ₁ ≠ 0) (hSched : IsAitkenScheduleSeq T ρ₁ N₀ g) :
    (∀ k ≥ N₀ + 1, g k = gStar) ∧ HasConvOrder g gStar 2 := by
  have hSchedPair := isAitkenScheduleSeq_iff.mp hSched
  have hFix : Function.IsFixedPt T gStar :=
    andersonResidual_eq_zero_iff_isFixedPt.mp (by rw [hAff gStar, sub_self, mul_zero])
  have hhit : g (N₀ + 1) = gStar := by
    rw [hSchedPair.2 N₀ hN₀ le_rfl]; by_cases heq : g N₀ = g (N₀ - 1)
    · have hwarm : g N₀ = krasnoselskiiAvg ρ₁ T (g (N₀ - 1)) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ N₀)] using
          hSchedPair.1 (N₀ - 1) (by omega) (Or.inr (by omega))
      have hsub : g N₀ - g (N₀ - 1) = ρ₁ * (a * (g (N₀ - 1) - gStar)) := by
        rw [hwarm, krasnoselskiiAvg_sub_self, ← andersonResidual_apply, hAff, smul_eq_mul]
      rw [heq, sub_self] at hsub
      have hgprev := sub_eq_zero.mp
        (((mul_eq_zero.mp hsub.symm).resolve_left hρ₁ |> mul_eq_zero.mp).resolve_left ha)
      rw [heq.trans hgprev, aitkenStep_of_isFixedPt_right _ hFix]
    · exact (aitkenStep_of_affine_residual ha hAff heq).2
  have hall : ∀ k ≥ N₀ + 1, g k = gStar := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hhit
    | succ k _ ih =>
      rw [hSchedPair.2 k (by omega) (by omega), ih, aitkenStep_of_isFixedPt_right _ hFix]
  exact ⟨hall, hasConvOrder_two_iff.mpr ⟨tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨N₀ + 1, fun k hk ↦ (hall k hk).symm⟩),
    1, one_pos, N₀ + 1, fun k hk ↦ by rw [hall k hk, hall (k + 1) (by omega)]; simp⟩⟩

end RepairedTheorem1A

section SmoothAitkenAnalysis

/-- Local $C^2$ regularity near $g^\star$ implies differentiability and a Lipschitz derivative on
a closed ball around $g^\star$. -/
theorem exists_lipschitzOnWith_deriv_of_contDiffAt_two {T : ℝ → ℝ} {gStar : ℝ}
    (hC2 : ContDiffAt ℝ 2 T gStar) :
    ∃ r > 0, (∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x) ∧
      ∃ K : NNReal, LipschitzOnWith K (deriv T) (Metric.closedBall gStar r) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hC2.contDiffOn (le_refl 2) (by simp)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  set r := r₀ / 2; have hsub : Metric.closedBall gStar r ⊆ Metric.ball gStar r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀)
  have hcd_ball : ContDiffOn ℝ 2 T (Metric.ball gStar r₀) := hU_cd.mono hball
  have hcd_deriv : ContDiffOn ℝ 1 (deriv T) (Metric.ball gStar r₀) :=
    hcd_ball.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall gStar r).exists_bound_of_continuousOn
    ((hcd_deriv.deriv_of_isOpen Metric.isOpen_ball (m := 0) (by norm_num)).continuousOn.mono hsub)
  exact ⟨r, half_pos hr₀, fun x hx ↦ (hcd_ball.contDiffAt
      (Metric.isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by norm_num),
    Real.toNNReal M, Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hcd_deriv.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      (fun x hx ↦ NNReal.coe_le_coe.mp ((coe_nnNorm _).trans_le
        ((hM x hx).trans (Real.le_coe_toNNReal M)))) (convex_closedBall gStar r)⟩

private theorem linear_remainder_bounds {T : ℝ → ℝ} {gStar r : ℝ} {K : NNReal}
    (hFix : Function.IsFixedPt T gStar) (hr : 0 < r)
    (hDiff : ∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x)
    (hLip : LipschitzOnWith K (deriv T) (Metric.closedBall gStar r)) :
    let R : ℝ → ℝ := fun x ↦ T x - gStar - deriv T gStar * (x - gStar)
    (∀ s, 0 ≤ s → s ≤ r → ∀ x ∈ Metric.closedBall gStar s, ∀ y ∈ Metric.closedBall gStar s,
      |R y - R x| ≤ (K : ℝ) * s * |y - x|) ∧
    (∀ x ∈ Metric.closedBall gStar r, |R x| ≤ (K : ℝ) * |x - gStar| ^ 2) ∧
    (∀ g₀ ∈ Metric.closedBall gStar r, ∀ g₁ ∈ Metric.closedBall gStar r,
      |(g₀ - gStar) * R g₁ - (g₁ - gStar) * R g₀| ≤
        4 * (K : ℝ) * |g₁ - gStar| * |g₀ - gStar| * |g₁ - g₀|) := by
  intro R
  have hR_deriv : ∀ x ∈ Metric.closedBall gStar r,
      HasDerivAt R (deriv T x - deriv T gStar) x := fun x hx ↦
    (((hDiff x hx).hasDerivAt.sub_const gStar).sub
      (((hasDerivAt_id x).sub_const gStar).const_mul (deriv T gStar))).congr_deriv (by ring)
  have hball_lip : ∀ s, 0 ≤ s → s ≤ r → ∀ x ∈ Metric.closedBall gStar s,
      ∀ y ∈ Metric.closedBall gStar s, |R y - R x| ≤ (K : ℝ) * s * |y - x| := by
    intro s _ hsr x hx y hy
    have hsub := Metric.closedBall_subset_closedBall (x := gStar) hsr
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun z hz ↦ (hR_deriv z (hsub hz)).differentiableAt)
      (fun z hz ↦ by
        rw [(hR_deriv z (hsub hz)).deriv, Real.norm_eq_abs]
        have h1 : |deriv T z - deriv T gStar| ≤ (K : ℝ) * |z - gStar| := by
          simpa [Real.dist_eq] using hLip.dist_le_mul z (hsub hz) gStar
            (Metric.mem_closedBall_self hr.le)
        exact h1.trans (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hz) K.coe_nonneg))
      (convex_closedBall gStar s) hx hy
    simpa [Real.norm_eq_abs] using hmvt
  have hquad : ∀ x ∈ Metric.closedBall gStar r, |R x| ≤ (K : ℝ) * |x - gStar| ^ 2 := fun x hx ↦ by
    have hb := hball_lip |x - gStar| (abs_nonneg _) (by simpa [Real.dist_eq] using hx)
      gStar (by simp) x (by simp [Real.dist_eq])
    rw [show R gStar = 0 by simp [R, hFix.eq], sub_zero] at hb
    linarith [show (K : ℝ) * |x - gStar| * |x - gStar| = (K : ℝ) * |x - gStar| ^ 2 by ring]
  have hcore : ∀ g₀ ∈ Metric.closedBall gStar r, ∀ g₁ ∈ Metric.closedBall gStar r,
      |g₁ - gStar| ≤ |g₀ - gStar| → |(g₀ - gStar) * R g₁ - (g₁ - gStar) * R g₀| ≤
        4 * (K : ℝ) * |g₁ - gStar| * |g₀ - gStar| * |g₁ - g₀| := by
    intro g₀ hg₀ g₁ hg₁ hle; set e₀ := g₀ - gStar; set e₁ := g₁ - gStar
    by_cases hhalf : |e₁| ≤ (1 / 2) * |e₀|
    · have hgap : (1 / 2) * |e₀| ≤ |g₁ - g₀| := by
        linarith [show |e₀| - |e₁| ≤ |g₁ - g₀| by
          simpa [e₀, e₁, abs_sub_comm] using abs_sub_abs_le_abs_sub e₀ e₁]
      calc |e₀ * R g₁ - e₁ * R g₀| ≤ |e₀| * |R g₁| + |e₁| * |R g₀| := by
            simpa [abs_mul] using abs_sub (e₀ * R g₁) (e₁ * R g₀)
        _ ≤ |e₀| * ((K : ℝ) * |e₁| ^ 2) + |e₁| * ((K : ℝ) * |e₀| ^ 2) := by
            gcongr; exacts [hquad g₁ hg₁, hquad g₀ hg₀]
        _ = (K : ℝ) * |e₁| * |e₀| * (|e₁| + |e₀|) := by ring
        _ ≤ (K : ℝ) * |e₁| * |e₀| * (4 * |g₁ - g₀|) := by gcongr; linarith
        _ = 4 * (K : ℝ) * |e₁| * |e₀| * |g₁ - g₀| := by ring
    · push Not at hhalf
      have hlip_s := hball_lip |e₀| (abs_nonneg _) (by simpa [e₀, Real.dist_eq] using hg₀)
        g₀ (by simp [e₀, Real.dist_eq]) g₁ (by simpa [e₁, Real.dist_eq] using hle)
      rw [show e₀ * R g₁ - e₁ * R g₀ = e₀ * (R g₁ - R g₀) - (g₁ - g₀) * R g₀ by
        simp only [e₀, e₁]; ring]
      calc |e₀ * (R g₁ - R g₀) - (g₁ - g₀) * R g₀|
          ≤ |e₀| * |R g₁ - R g₀| + |g₁ - g₀| * |R g₀| := by
            simpa [abs_mul] using abs_sub (e₀ * (R g₁ - R g₀)) ((g₁ - g₀) * R g₀)
        _ ≤ |e₀| * ((K : ℝ) * |e₀| * |g₁ - g₀|) + |g₁ - g₀| * ((K : ℝ) * |e₀| ^ 2) := by
            gcongr; exact hquad g₀ hg₀
        _ = 2 * (K : ℝ) * |e₀| * |g₁ - g₀| * |e₀| := by ring
        _ ≤ 2 * (K : ℝ) * |e₀| * |g₁ - g₀| * (2 * |e₁|) := by gcongr; linarith
        _ = 4 * (K : ℝ) * |e₁| * |e₀| * |g₁ - g₀| := by ring
  refine ⟨hball_lip, hquad, fun g₀ hg₀ g₁ hg₁ ↦ ?_⟩
  rcases le_total |g₁ - gStar| |g₀ - gStar| with hle | hge
  · exact hcore g₀ hg₀ g₁ hg₁ hle
  · rw [abs_sub_comm, abs_sub_comm g₁ g₀]; linarith [hcore g₁ hg₁ g₀ hg₀ hge]

/-- Master bilinear secant bound: when $T(g^\star) = g^\star$, $T'(g^\star) \ne 1$, and $T'$ is
$K$-Lipschitz on $\overline{B}(g^\star, r)$, distinct points in a small closed ball satisfy
$|\mathrm{aitkenStep}(T, g_{\mathrm{prev}}, g_{\mathrm{curr}}) - g^\star| \le
C |g_{\mathrm{curr}} - g^\star| |g_{\mathrm{prev}} - g^\star|$. -/
theorem exists_aitkenStep_bilinear_bound {T : ℝ → ℝ} {gStar r : ℝ} {K : NNReal}
    (hFix : Function.IsFixedPt T gStar) (hr : 0 < r)
    (hDiff : ∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x)
    (hLip : LipschitzOnWith K (deriv T) (Metric.closedBall gStar r))
    (hLam : deriv T gStar ≠ 1) :
    ∃ δ ∈ Set.Ioc 0 r, ∃ C > 0,
      ∀ gPrev ∈ Metric.closedBall gStar δ, ∀ gCurr ∈ Metric.closedBall gStar δ,
        gCurr ≠ gPrev → andersonResidual T gCurr ≠ andersonResidual T gPrev ∧
          |aitkenStep T gPrev gCurr - gStar| ≤ C * |gCurr - gStar| * |gPrev - gStar| := by
  obtain ⟨hball_lip, _, hcross⟩ := linear_remainder_bounds hFix hr hDiff hLip
  set lam := deriv T gStar; set R : ℝ → ℝ := fun x ↦ T x - gStar - lam * (x - gStar)
  have hgap : 0 < |lam - 1| := abs_pos.mpr (sub_ne_zero.mpr hLam)
  set δ := min r (|lam - 1| / (2 * ((K : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min hr (div_pos hgap (by positivity))
  have hδ_le_r : δ ≤ r := min_le_left _ _
  set C := max 1 (8 * (K : ℝ) / |lam - 1|)
  refine ⟨δ, ⟨hδ_pos, hδ_le_r⟩, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro gPrev hgPrev gCurr hgCurr hne
  have hR_lip := hball_lip δ hδ_pos.le hδ_le_r gPrev hgPrev gCurr hgCurr
  have hKδ : (K : ℝ) * δ ≤ |lam - 1| / 2 := by
    calc (K : ℝ) * δ ≤ ((K : ℝ) + 1) * (|lam - 1| / (2 * ((K : ℝ) + 1))) := by
          have := min_le_right r (|lam - 1| / (2 * ((K : ℝ) + 1)))
          nlinarith [K.coe_nonneg, div_pos hgap (show (0 : ℝ) < 2 * ((K : ℝ) + 1) by positivity)]
      _ = |lam - 1| / 2 := by field_simp [show (2 : ℝ) * ((K : ℝ) + 1) ≠ 0 by positivity]
  have hres_eq : andersonResidual T gCurr - andersonResidual T gPrev =
      (lam - 1) * (gCurr - gPrev) + (R gCurr - R gPrev) := by
    simp only [andersonResidual_apply, R]; ring
  have hden_lb : (|lam - 1| / 2) * |gCurr - gPrev| ≤
      |andersonResidual T gCurr - andersonResidual T gPrev| := by
    rw [hres_eq]
    have htri := abs_add_le ((lam - 1) * (gCurr - gPrev) + (R gCurr - R gPrev))
      (-(R gCurr - R gPrev))
    rw [add_neg_cancel_right, abs_neg, abs_mul] at htri
    linarith [hR_lip.trans (mul_le_mul_of_nonneg_right hKδ (abs_nonneg _))]
  have hden_pos : 0 < |andersonResidual T gCurr - andersonResidual T gPrev| :=
    lt_of_lt_of_le (mul_pos (half_pos hgap) (abs_pos.mpr (sub_ne_zero.mpr hne))) hden_lb
  have hres_ne : andersonResidual T gCurr ≠ andersonResidual T gPrev :=
    sub_ne_zero.mp (abs_pos.mp hden_pos)
  refine ⟨hres_ne, ?_⟩
  rw [aitkenStep_real_sub_fixedPt T gStar hres_ne, abs_div,
    show (gPrev - gStar) * (T gCurr - gStar) - (gCurr - gStar) * (T gPrev - gStar) =
      (gPrev - gStar) * R gCurr - (gCurr - gStar) * R gPrev by simp only [R]; ring,
    div_le_iff₀ hden_pos]
  have hC_ge : 8 * (K : ℝ) / |lam - 1| ≤ C := le_max_right _ _
  calc |(gPrev - gStar) * R gCurr - (gCurr - gStar) * R gPrev|
      ≤ 4 * (K : ℝ) * |gCurr - gStar| * |gPrev - gStar| * |gCurr - gPrev| :=
        hcross _ (Metric.closedBall_subset_closedBall hδ_le_r hgPrev) _
          (Metric.closedBall_subset_closedBall hδ_le_r hgCurr)
    _ = (8 * (K : ℝ) / |lam - 1|) * |gCurr - gStar| * |gPrev - gStar| *
          ((|lam - 1| / 2) * |gCurr - gPrev|) := by field_simp [ne_of_gt hgap]; ring
    _ ≤ C * |gCurr - gStar| * |gPrev - gStar| *
          |andersonResidual T gCurr - andersonResidual T gPrev| := by gcongr

/-- Single Aitken extrapolation on an unrelaxed step: when $|T'(g^\star)| < 1$,
`aitkenStep T g₁ (T g₁)` obeys a quadratic error bound in $|g_1 - g^\star|^2$ (and in
$|T(g_1) - g^\star|^2$ when $T'(g^\star) \ne 0$). -/
theorem exists_aitkenStep_unrelaxed_quad_bound {T : ℝ → ℝ} {gStar r : ℝ} {K : NNReal}
    (hFix : Function.IsFixedPt T gStar) (hr : 0 < r)
    (hDiff : ∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x)
    (hLip : LipschitzOnWith K (deriv T) (Metric.closedBall gStar r))
    (hLam : |deriv T gStar| < 1) :
    ∃ δ ∈ Set.Ioc 0 r, ∃ C > 0,
      (∀ g₁ ∈ Metric.closedBall gStar δ,
        |aitkenStep T g₁ (T g₁) - gStar| ≤ C * |g₁ - gStar| ^ 2) ∧
      (deriv T gStar ≠ 0 → ∃ C' > 0, ∀ g₁ ∈ Metric.closedBall gStar δ,
        |aitkenStep T g₁ (T g₁) - gStar| ≤ C' * |T g₁ - gStar| ^ 2) := by
  have hne1 : deriv T gStar ≠ 1 := fun h ↦ by rw [h, abs_one] at hLam; exact lt_irrefl 1 hLam
  obtain ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, C₁, hC₁_pos, hbi⟩ :=
    exists_aitkenStep_bilinear_bound hFix hr hDiff hLip hne1
  obtain ⟨_, hquadR, _⟩ := linear_remainder_bounds hFix hr hDiff hLip
  set lam := deriv T gStar
  set ε := min ((1 - |lam|) / 2) (if lam = 0 then 1 else |lam| / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by
    split_ifs with h0; exacts [zero_lt_one, half_pos (abs_pos.mpr h0)])
  set δ := min δ₁ (ε / ((K : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hε_pos (by positivity))
  have hδ_le_r : δ ≤ r := (min_le_left _ _).trans hδ₁_le
  have hT_approx : ∀ x ∈ Metric.closedBall gStar δ,
      |(T x - gStar) - lam * (x - gStar)| ≤ ε * |x - gStar| := fun x hx ↦ by
    have hq := hquadR x (Metric.closedBall_subset_closedBall hδ_le_r hx)
    dsimp only at hq
    have hxδ : |x - gStar| ≤ δ := by simpa [Real.dist_eq] using hx
    have hKδ : (K : ℝ) * δ ≤ ε := by
      calc (K : ℝ) * δ ≤ ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
            have := min_le_right δ₁ (ε / ((K : ℝ) + 1))
            nlinarith [K.coe_nonneg, div_pos hε_pos (show (0 : ℝ) < (K : ℝ) + 1 by positivity)]
        _ = ε := mul_div_cancel₀ _ (by positivity)
    calc |(T x - gStar) - lam * (x - gStar)| ≤ ((K : ℝ) * |x - gStar|) * |x - gStar| := by
          linarith [show (K : ℝ) * |x - gStar| ^ 2 = ((K : ℝ) * |x - gStar|) * |x - gStar| by ring]
      _ ≤ ((K : ℝ) * δ) * |x - gStar| := by gcongr
      _ ≤ ε * |x - gStar| := by gcongr
  have hquad1 : ∀ g₁ ∈ Metric.closedBall gStar δ,
      |aitkenStep T g₁ (T g₁) - gStar| ≤ C₁ * |g₁ - gStar| ^ 2 := fun g₁ hg₁ ↦ by
    by_cases hg : g₁ = gStar
    · subst hg; rw [hFix.eq, aitkenStep_of_isFixedPt_right _ hFix]; simp
    · have ha := hT_approx g₁ hg₁
      have htri := abs_sub_abs_le_abs_sub (T g₁ - gStar) (lam * (g₁ - gStar)); rw [abs_mul] at htri
      have hlt_self : |T g₁ - gStar| < |g₁ - gStar| := by
        nlinarith [min_le_left ((1 - |lam|) / 2) (if lam = 0 then 1 else |lam| / 2),
          abs_pos.mpr (sub_ne_zero.mpr hg)]
      have hg₁_δ₁ := Metric.closedBall_subset_closedBall (min_le_left _ _) hg₁
      have hTg₁_δ₁ : T g₁ ∈ Metric.closedBall gStar δ₁ := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        linarith [show |g₁ - gStar| ≤ δ₁ by simpa [Real.dist_eq] using hg₁_δ₁]
      have hle_self : |T g₁ - gStar| ≤ |g₁ - gStar| := le_of_lt hlt_self
      calc |aitkenStep T g₁ (T g₁) - gStar| ≤ C₁ * |T g₁ - gStar| * |g₁ - gStar| :=
            (hbi g₁ hg₁_δ₁ (T g₁) hTg₁_δ₁ (fun heq ↦ (ne_of_lt hlt_self) (by rw [heq]))).2
        _ ≤ C₁ * |g₁ - gStar| * |g₁ - gStar| := by gcongr
        _ = C₁ * |g₁ - gStar| ^ 2 := by ring
  refine ⟨δ, ⟨hδ_pos, hδ_le_r⟩, C₁, hC₁_pos, hquad1, fun hlam0 ↦
    ⟨C₁ * (2 / |lam|) ^ 2, by positivity, fun g₁ hg₁ ↦ ?_⟩⟩
  have ha := hT_approx g₁ hg₁; have hε2 : ε ≤ |lam| / 2 := by simp [ε, hlam0]
  have htri := abs_sub_abs_le_abs_sub (lam * (g₁ - gStar)) (T g₁ - gStar)
  rw [abs_mul, abs_sub_comm (lam * (g₁ - gStar))] at htri
  have hinv : |g₁ - gStar| ≤ (2 / |lam|) * |T g₁ - gStar| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hlam0)]; nlinarith [abs_nonneg (g₁ - gStar)]
  calc |aitkenStep T g₁ (T g₁) - gStar| ≤ C₁ * |g₁ - gStar| ^ 2 := hquad1 g₁ hg₁
    _ ≤ C₁ * ((2 / |lam|) * |T g₁ - gStar|) ^ 2 := by gcongr
    _ = (C₁ * (2 / |lam|) ^ 2) * |T g₁ - gStar| ^ 2 := by ring

/-- Steffensen–Aitken sequence $s_{k+1} = \mathrm{aitkenStep}(T, s_k, T(s_k))$. -/
noncomputable def steffensenAitkenSeq (T : ℝ → ℝ) (s₀ : ℝ) : ℕ → ℝ
  | 0 => s₀
  | k + 1 => aitkenStep T (steffensenAitkenSeq T s₀ k) (T (steffensenAitkenSeq T s₀ k))

theorem steffensenAitkenSeq_def (T : ℝ → ℝ) (s₀ : ℝ) :
    steffensenAitkenSeq T s₀ = fun
      | 0 => s₀
      | k + 1 => aitkenStep T (steffensenAitkenSeq T s₀ k) (T (steffensenAitkenSeq T s₀ k)) := by
  ext (_ | _) <;> rfl

@[simp, grind =] theorem steffensenAitkenSeq_zero (T : ℝ → ℝ) (s₀ : ℝ) :
    steffensenAitkenSeq T s₀ 0 = s₀ := by rfl
@[simp, grind =] theorem steffensenAitkenSeq_succ (T : ℝ → ℝ) (s₀ : ℝ) (k : ℕ) :
    steffensenAitkenSeq T s₀ (k + 1) =
      aitkenStep T (steffensenAitkenSeq T s₀ k) (T (steffensenAitkenSeq T s₀ k)) := by rfl

/-- Quadratic convergence of two-evaluation Steffensen–Aitken iteration: for $s_0$ sufficiently
close to $g^\star$, `steffensenAitkenSeq T s₀` converges quadratically. -/
theorem exists_hasConvOrder_two_steffensenAitkenSeq {T : ℝ → ℝ} {gStar r : ℝ} {K : NNReal}
    (hFix : Function.IsFixedPt T gStar) (hr : 0 < r)
    (hDiff : ∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x)
    (hLip : LipschitzOnWith K (deriv T) (Metric.closedBall gStar r))
    (hLam : |deriv T gStar| < 1) :
    ∃ δ₀ ∈ Set.Ioc 0 r, ∀ s₀ ∈ Metric.closedBall gStar δ₀,
      HasConvOrder (steffensenAitkenSeq T s₀) gStar 2 := by
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, C, hC_pos, hquad, _⟩ :=
    exists_aitkenStep_unrelaxed_quad_bound hFix hr hDiff hLip hLam
  set δ₀ := min δ (1 / (2 * C))
  have hCδ₀ : C * δ₀ ≤ 1 / 2 := by
    calc C * δ₀ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = 1 / 2 := by field_simp [ne_of_gt hC_pos]
  refine ⟨δ₀, ⟨lt_min hδ_pos (by positivity), (min_le_left _ _).trans hδ_le⟩, fun s₀ hs₀ ↦ ?_⟩
  set s := steffensenAitkenSeq T s₀
  have hin : ∀ k : ℕ, |s k - gStar| ≤ (1 / 2 : ℝ) ^ k * δ₀ ∧ s k ∈ Metric.closedBall gStar δ₀ :=
    fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa [s, Real.dist_eq] using hs₀, hs₀⟩
      | succ k ih =>
        have hq : |s (k + 1) - gStar| ≤ C * |s k - gStar| ^ 2 :=
          hquad (s k) (Metric.closedBall_subset_closedBall (min_le_left _ _) ih.2)
        have hsk_le : |s k - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using ih.2
        have hhalf : |s (k + 1) - gStar| ≤ (1 / 2) * |s k - gStar| := by
          calc |s (k + 1) - gStar| ≤ (C * |s k - gStar|) * |s k - gStar| := by
                linarith [show C * |s k - gStar| ^ 2 = (C * |s k - gStar|) * |s k - gStar| by ring]
            _ ≤ (C * δ₀) * |s k - gStar| := by gcongr
            _ ≤ (1 / 2) * |s k - gStar| := by gcongr
        refine ⟨?_, by
          rw [Metric.mem_closedBall, Real.dist_eq]; linarith [abs_nonneg (s k - gStar)]⟩
        calc |s (k + 1) - gStar|
            ≤ (1 / 2) * ((1 / 2) ^ k * δ₀) := hhalf.trans (by gcongr; exact ih.1)
          _ = (1 / 2) ^ (k + 1) * δ₀ := by ring
  refine hasConvOrder_two_iff.mpr ⟨?_, C, hC_pos, 0, fun k _ ↦
    hquad (s k) (Metric.closedBall_subset_closedBall (min_le_left _ _) (hin k).2)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (a := fun k ↦ (1 / 2 : ℝ) ^ k * δ₀)
    (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using (hin k).1)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const δ₀)

private theorem golden_ratio_identities (φ α : ℝ)
    (hφ : φ = (1 + Real.sqrt 5) / 2) (hα : α = (Real.sqrt 5 - 1) / 2) :
    1 < φ ∧ φ < 2 ∧ 0 < α ∧ α < 1 ∧ 1 + α = φ ∧
      φ ^ 2 = φ + 1 ∧ φ * α = 1 ∧ α + α * α = 1 := by
  subst hφ hα; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, h5]
  have hhi : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, h5]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by ring,
    by nlinarith [h5], by nlinarith [h5], by nlinarith [h5]⟩

/-- Dynamic Aitken two-step quadratic bound and golden-ratio R-order convergence: once a dynamic
Aitken trajectory enters $\overline{B}(g^\star, \delta_0)$ with strict error decrease (or at
$g^\star$), it obeys $|g_{k+1} - g^\star| \le C |g_{k-1} - g^\star|^2$, converges to $g^\star$,
and satisfies golden-ratio R-order convergence. -/
theorem exists_dynamicAitken_twoStep_and_rOrder {T : ℝ → ℝ} {gStar r : ℝ} {K : NNReal}
    (hFix : Function.IsFixedPt T gStar) (hr : 0 < r)
    (hDiff : ∀ x ∈ Metric.closedBall gStar r, DifferentiableAt ℝ T x)
    (hLip : LipschitzOnWith K (deriv T) (Metric.closedBall gStar r))
    (hLam : deriv T gStar ≠ 1) :
    ∃ δ₀ ∈ Set.Ioc 0 r, ∃ C > 0, ∃ M > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (g : ℕ → ℝ) (k₀ : ℕ), 1 ≤ k₀ →
        (∀ k ≥ k₀, g (k + 1) = aitkenStep T (g (k - 1)) (g k)) →
        g (k₀ - 1) ∈ Metric.closedBall gStar δ₀ → g k₀ ∈ Metric.closedBall gStar δ₀ →
        (g k₀ = gStar ∨ |g k₀ - gStar| < |g (k₀ - 1) - gStar|) →
          (∀ k ≥ k₀, |g (k + 1) - gStar| ≤ C * |g (k - 1) - gStar| ^ 2) ∧
          Filter.Tendsto g Filter.atTop (nhds gStar) ∧
          (∀ k ≥ k₀, |g k - gStar| ≤ M * θ ^ (((1 + Real.sqrt 5) / 2) ^ (k - k₀))) := by
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, C, hC_pos, hbi⟩ :=
    exists_aitkenStep_bilinear_bound hFix hr hDiff hLip hLam
  set δ₀ := min δ (1 / (4 * C))
  have hCδ₀ : C * δ₀ ≤ 1 / 4 := by
    calc C * δ₀ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = 1 / 4 := by field_simp [ne_of_gt hC_pos]
  refine ⟨δ₀, ⟨lt_min hδ_pos (by positivity), (min_le_left _ _).trans hδ_le⟩, C, hC_pos, 1 / C,
    div_pos one_pos hC_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro g k₀ _ hrec hprev₀ hcurr₀ hinit
  have hstep_bi : ∀ x ∈ Metric.closedBall gStar δ₀, ∀ y ∈ Metric.closedBall gStar δ₀,
      (y = gStar ∨ |y - gStar| < |x - gStar|) →
        |aitkenStep T x y - gStar| ≤ C * |y - gStar| * |x - gStar| := by
    rintro x hx y hy (rfl | hlt)
    · rw [aitkenStep_of_isFixedPt_right _ hFix, sub_self, abs_zero]; positivity
    · exact (hbi x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) y
        (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
        (fun heq ↦ (ne_of_lt hlt) (by rw [heq]))).2
  have hinv : ∀ k ≥ k₀, g (k - 1) ∈ Metric.closedBall gStar δ₀ ∧
      g k ∈ Metric.closedBall gStar δ₀ ∧ (g k = gStar ∨ |g k - gStar| < |g (k - 1) - gStar|) ∧
      |g (k + 1) - gStar| ≤ C * |g k - gStar| * |g (k - 1) - gStar| := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => exact ⟨hprev₀, hcurr₀, hinit, hrec k₀ le_rfl ▸ hstep_bi _ hprev₀ _ hcurr₀ hinit⟩
    | succ k _ ih =>
      obtain ⟨hprev_in, hgk_in, _, hgk1_bi⟩ := ih
      have hp_le : |g (k - 1) - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using hprev_in
      have hq : |g (k + 1) - gStar| ≤ (1 / 4) * |g k - gStar| := by
        calc |g (k + 1) - gStar| ≤ |g k - gStar| * (C * |g (k - 1) - gStar|) := by linarith
          _ ≤ |g k - gStar| * (C * δ₀) := by gcongr
          _ ≤ |g k - gStar| * (1 / 4) := by gcongr
          _ = (1 / 4) * |g k - gStar| := by ring
      have hgk1_in : g (k + 1) ∈ Metric.closedBall gStar δ₀ := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        have hgk_le : |g k - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using hgk_in
        linarith [abs_nonneg (g k - gStar)]
      have hnext : g (k + 1) = gStar ∨ |g (k + 1) - gStar| < |g k - gStar| := by
        by_cases h0 : g k = gStar
        · exact Or.inl (sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [h0] using hq)))
        · exact Or.inr (by linarith [abs_pos.mpr (sub_ne_zero.mpr h0)])
      refine ⟨hgk_in, hgk1_in, hnext, ?_⟩
      rw [hrec (k + 1) (by omega), Nat.add_sub_cancel]; exact hstep_bi _ hgk_in _ hgk1_in hnext
  have htwo : ∀ k ≥ k₀, |g (k + 1) - gStar| ≤ C * |g (k - 1) - gStar| ^ 2 := fun k hk ↦ by
    obtain ⟨_, _, hcond, hbi_k⟩ := hinv k hk
    have hle : |g k - gStar| ≤ |g (k - 1) - gStar| :=
      hcond.elim (fun h0 ↦ by rw [h0, sub_self, abs_zero]; exact abs_nonneg _) le_of_lt
    calc |g (k + 1) - gStar| ≤ C * |g k - gStar| * |g (k - 1) - gStar| := hbi_k
      _ ≤ C * |g (k - 1) - gStar| * |g (k - 1) - gStar| := by gcongr
      _ = C * |g (k - 1) - gStar| ^ 2 := by ring
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  obtain ⟨_, hφ2, _, _, _, hφ_sq, _, _⟩ :=
    golden_ratio_identities φ ((Real.sqrt 5 - 1) / 2) rfl rfl
  have hv : ∀ m : ℕ, C * |g (k₀ + m) - gStar| ≤ (1 / 2 : ℝ) ^ (φ ^ m) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih => match m with
      | 0 =>
        simp only [Nat.add_zero, pow_zero, Real.rpow_one]
        linarith [mul_le_mul_of_nonneg_left (show |g k₀ - gStar| ≤ δ₀ by
          simpa [Real.dist_eq] using hcurr₀) hC_pos.le]
      | 1 =>
        have hp : |g (k₀ - 1) - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using hprev₀
        have hc : |g k₀ - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using hcurr₀
        have h16 : C * |g (k₀ + 1) - gStar| ≤ (1 / 4) * (1 / 4) := by
          calc C * |g (k₀ + 1) - gStar| ≤ (C * |g k₀ - gStar|) * (C * |g (k₀ - 1) - gStar|) := by
                linarith [mul_le_mul_of_nonneg_left (hinv k₀ le_rfl).2.2.2 hC_pos.le]
            _ ≤ (C * δ₀) * (C * δ₀) := by gcongr
            _ ≤ (1 / 4) * (1 / 4) := by gcongr
        have hpow_le : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (φ ^ 1) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, pow_one]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (le_of_lt hφ2)
        linarith
      | n + 2 =>
        have hbi_n := (hinv (k₀ + n + 1) (by omega)).2.2.2
        rw [show k₀ + n + 1 - 1 = k₀ + n by omega, show k₀ + n + 1 + 1 = k₀ + (n + 2) by omega,
          show k₀ + n + 1 = k₀ + (n + 1) by omega] at hbi_n
        have hφ_rec : φ ^ (n + 1) + φ ^ n = φ ^ (n + 2) := by
          calc φ ^ (n + 1) + φ ^ n = φ ^ n * (φ + 1) := by ring
            _ = φ ^ n * φ ^ 2 := by rw [hφ_sq]
            _ = φ ^ (n + 2) := by ring
        calc C * |g (k₀ + (n + 2)) - gStar|
            ≤ (C * |g (k₀ + (n + 1)) - gStar|) * (C * |g (k₀ + n) - gStar|) := by
              linarith [mul_le_mul_of_nonneg_left hbi_n hC_pos.le]
          _ ≤ (1 / 2 : ℝ) ^ (φ ^ (n + 1)) * (1 / 2 : ℝ) ^ (φ ^ n) := by
              gcongr; exacts [ih (n + 1) (by omega), ih n (by omega)]
          _ = (1 / 2 : ℝ) ^ (φ ^ (n + 2)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), hφ_rec]
  have hgeom : ∀ m : ℕ, |g (m + k₀) - gStar| ≤ (1 / 4 : ℝ) ^ m * δ₀ := fun m ↦ by
    induction m with
    | zero => simpa [Real.dist_eq] using hcurr₀
    | succ m ihm =>
      obtain ⟨hprev_in, _, _, hbi_m⟩ := hinv (m + k₀) (by omega)
      have hp_le : |g (m + k₀ - 1) - gStar| ≤ δ₀ := by simpa [Real.dist_eq] using hprev_in
      have hstep4 : |g (m + 1 + k₀) - gStar| ≤ (1 / 4) * |g (m + k₀) - gStar| := by
        rw [show m + 1 + k₀ = m + k₀ + 1 by omega]
        calc |g (m + k₀ + 1) - gStar| ≤ |g (m + k₀) - gStar| * (C * |g (m + k₀ - 1) - gStar|) := by
              linarith
          _ ≤ |g (m + k₀) - gStar| * (C * δ₀) := by gcongr
          _ ≤ |g (m + k₀) - gStar| * (1 / 4) := by gcongr
          _ = (1 / 4) * |g (m + k₀) - gStar| := by ring
      calc |g (m + 1 + k₀) - gStar| ≤ (1 / 4) * ((1 / 4) ^ m * δ₀) := hstep4.trans (by gcongr)
        _ = (1 / 4) ^ (m + 1) * δ₀ := by ring
  refine ⟨htwo, (Filter.tendsto_add_atTop_iff_nat k₀).mp (by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm' (a := fun m ↦ (1 / 4 : ℝ) ^ m * δ₀)
      (Filter.Eventually.of_forall fun m ↦ by simpa [Real.norm_eq_abs] using hgeom m)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const δ₀)), fun k hk ↦ ?_⟩
  have hvk := hv (k - k₀); rw [Nat.add_sub_cancel' hk] at hvk
  rw [one_div_mul_eq_div, le_div_iff₀' hC_pos]; exact hvk

/-- Golden-ratio Q-order from a bilateral secant sandwich: any nonzero convergent sequence obeying
$c_1 |g_k - g^\star| |g_{k-1} - g^\star| \le |g_{k+1} - g^\star| \le
c_2 |g_k - g^\star| |g_{k-1} - g^\star|$ ($0 < c_1 \le c_2$) converges with Q-order
$(1 + \sqrt{5}) / 2$. -/
theorem hasConvOrder_goldenRatio_of_bilinear_sandwich {g : ℕ → ℝ} {gStar c₁ c₂ : ℝ} {k₀ : ℕ}
    (htend : Filter.Tendsto g Filter.atTop (nhds gStar))
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hne : ∀ k ≥ k₀, g k ≠ gStar)
    (hsandwich : ∀ k ≥ k₀ + 1,
      c₁ * |g k - gStar| * |g (k - 1) - gStar| ≤ |g (k + 1) - gStar| ∧
        |g (k + 1) - gStar| ≤ c₂ * |g k - gStar| * |g (k - 1) - gStar|) :
    HasConvOrder g gStar ((1 + Real.sqrt 5) / 2) := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2; set α : ℝ := (Real.sqrt 5 - 1) / 2
  obtain ⟨hφ1, _, hα0, _, h1_add_α, _, hφα, hα_sum⟩ := golden_ratio_identities φ α rfl rfl
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hpow_id : ∀ x : ℝ, 0 ≤ x → (x ^ φ) ^ α = x := fun x hx ↦ by
    rw [← Real.rpow_mul hx, hφα, Real.rpow_one]
  set e : ℕ → ℝ := fun k ↦ |g k - gStar|
  have he_pos : ∀ k ≥ k₀, 0 < e k := fun k hk ↦ abs_pos.mpr (sub_ne_zero.mpr (hne k hk))
  have he0_φ : 0 < e k₀ ^ φ := Real.rpow_pos_of_pos (he_pos k₀ le_rfl) φ
  have he1_pos : 0 < e (k₀ + 1) := he_pos (k₀ + 1) (by omega)
  set B := max 1 (max (e (k₀ + 1) / e k₀ ^ φ)
    (max ((c₁ * e k₀ ^ φ / e (k₀ + 1)) ^ φ) (c₂ ^ φ / c₁)))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_α_pos : 0 < B ^ α := Real.rpow_pos_of_pos hB_pos α
  set A := c₁ / B ^ α; have hA_pos : 0 < A := div_pos hc₁ hB_α_pos
  have hc₂_le_BA : c₂ ≤ B * A ^ α := by
    have hdiv : A ^ α = c₁ ^ α / B ^ (α * α) := by
      rw [Real.div_rpow hc₁.le hB_α_pos.le α, ← Real.rpow_mul hB_pos.le α α]
    have hB_eq : B = B ^ α * B ^ (α * α) := by
      rw [← Real.rpow_add hB_pos α (α * α), hα_sum, Real.rpow_one]
    have hB_α2 : B ^ (α * α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hB_pos (α * α))
    have hBA : B * A ^ α = (c₁ * B) ^ α := by
      calc B * A ^ α = (B ^ α * B ^ (α * α)) * (c₁ ^ α / B ^ (α * α)) := by rw [← hB_eq, hdiv]
        _ = c₁ ^ α * B ^ α := by field_simp [hB_α2]
        _ = (c₁ * B) ^ α := (Real.mul_rpow hc₁.le hB_pos.le).symm
    have hB_ge : c₂ ^ φ / c₁ ≤ B :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [hBA, ← hpow_id c₂ hc₂.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hc₁).mp hB_ge) hα0.le
  have hstep_ind : ∀ k ≥ k₀, A * e k ^ φ ≤ e (k + 1) ∧ e (k + 1) ≤ B * e k ^ φ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨?_, (div_le_iff₀ he0_φ).mp ((le_max_left _ _).trans (le_max_right _ _))⟩
      have hB_ge : (c₁ * e k₀ ^ φ / e (k₀ + 1)) ^ φ ≤ B :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hBα_ge : c₁ * e k₀ ^ φ / e (k₀ + 1) ≤ B ^ α := by
        rw [← hpow_id (c₁ * e k₀ ^ φ / e (k₀ + 1)) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hB_ge hα0.le
      dsimp only [A]; rw [div_mul_eq_mul_div, div_le_iff₀' hB_α_pos]
      exact (div_le_iff₀ he1_pos).mp hBα_ge
    | succ k hk ih =>
      have hek_pos := he_pos k hk; have hek1_pos := he_pos (k + 1) (by omega)
      have hlo_α : A ^ α * e k ≤ e (k + 1) ^ α := by
        rw [← hpow_id (e k) hek_pos.le, ← Real.mul_rpow hA_pos.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) ih.1 hα0.le
      have hhi_α : e (k + 1) ^ α ≤ B ^ α * e k := by
        rw [← hpow_id (e k) hek_pos.le, ← Real.mul_rpow hB_pos.le (by positivity)]
        exact Real.rpow_le_rpow hek1_pos.le ih.2 hα0.le
      have hek1_φ : e (k + 1) * e (k + 1) ^ α = e (k + 1) ^ φ := by
        rw [← h1_add_α, Real.rpow_add hek1_pos 1 α, Real.rpow_one]
      have hAα_pos : 0 < A ^ α := Real.rpow_pos_of_pos hA_pos α
      have hprod_lo : e (k + 1) * e k ≤ e (k + 1) ^ φ / A ^ α :=
        (le_div_iff₀' hAα_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlo_α hek1_pos.le])
      have hprod_hi : e (k + 1) ^ φ / B ^ α ≤ e (k + 1) * e k :=
        (div_le_iff₀' hB_α_pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hhi_α hek1_pos.le])
      have hsand := hsandwich (k + 1) (by omega); rw [Nat.add_sub_cancel] at hsand
      have hc₂_div : c₂ / A ^ α ≤ B := (div_le_iff₀ hAα_pos).mpr hc₂_le_BA
      exact ⟨by calc A * e (k + 1) ^ φ = c₁ * (e (k + 1) ^ φ / B ^ α) := by dsimp only [A]; ring
          _ ≤ c₁ * (e (k + 1) * e k) := by gcongr
          _ ≤ e (k + 2) := by linarith [hsand.1],
        by calc e (k + 2) ≤ c₂ * (e (k + 1) * e k) := by linarith [hsand.2]
          _ ≤ c₂ * (e (k + 1) ^ φ / A ^ α) := by gcongr
          _ = (c₂ / A ^ α) * e (k + 1) ^ φ := by ring
          _ ≤ B * e (k + 1) ^ φ := by gcongr⟩
  rw [hasConvOrder_iff]
  exact ⟨htend, B, hB_pos, fun h1 ↦ absurd h1 (ne_of_gt hφ1), k₀, fun k hk ↦ (hstep_ind k hk).2⟩

/-- On `nonlinearSchwarzOp`, the dynamic Aitken sequence `nonlinearCounterexampleSeq` (which fails
$p = 2$) achieves sharp golden-ratio Q-order $p = (1 + \sqrt{5}) / 2$. -/
theorem hasConvOrder_goldenRatio_nonlinearCounterexampleSeq :
    HasConvOrder nonlinearCounterexampleSeq 0 ((1 + Real.sqrt 5) / 2) := by
  obtain ⟨_, _, hne0, htend, _, _⟩ := nonlinearCounterexample_fails_order_two
  refine hasConvOrder_goldenRatio_of_bilinear_sandwich (k₀ := 1) htend
    (by norm_num : (0 : ℝ) < 99 / 1700) (by norm_num : (99 / 1700 : ℝ) ≤ 101 / 1400) hne0 ?_
  intro k hk; simpa using nonlinearCounterexampleSeq_bilateral_bounds k hk

end SmoothAitkenAnalysis

end Papers.arxiv_2603_17143
