/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_2606_22322.DiagonalAndCritical
public import TauCeti.Dynamics.Flow.Variational
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analytical Tools for Lyapunov-Center Continuation (Appendix C)

This module provides the local smooth-cutoff ODE flow, Hadamard factorization, $C^2$ quadratic
remainder bounds, linearized harmonic/hyperbolic oscillator uniqueness, and time-reversal
half-period/quarter-period reflection lemmas used to construct the small-amplitude Lyapunov-center
periodic orbit families of `arXiv:2606.22322v2` in `Papers.arxiv_2606_22322.EquilibriumOrbits`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.exists_smooth_cutoff_flow`: smooth bump truncation of a local
  $C^\infty$ vector field to a globally Lipschitz, globally $C^\infty$ ODE flow.
* `Papers.arxiv_2606_22322.hadamard_factor`,
  `Papers.arxiv_2606_22322.exists_quad_bound_of_contDiffAt`: smooth Hadamard factorization
  $f(\rho, y) = \rho M(\rho, y)$ and $C^2$ quadratic Taylor remainder bound.
* `Papers.arxiv_2606_22322.linear_oscillator_elliptic_eq`,
  `Papers.arxiv_2606_22322.linear_oscillator_hyperbolic_eq`: uniqueness of 2D elliptic and
  hyperbolic linear oscillator trajectories.
* `Papers.arxiv_2606_22322.quarter_to_half_reversal`,
  `Papers.arxiv_2606_22322.periodic_of_halfPeriod_reversal`: quarter-period and half-period
  time-reversal reflection principles for periodic orbits.
* `Papers.arxiv_2606_22322.exists_lyapunov_minus_first_quadrant`: four-dimensional shooting and
  double-reflection construction of the first-quadrant $e_-$ Lyapunov-center periodic family.

## Source correspondence

* Lyapunov-center continuation around equilibria:
  `main_JBC_.tex`, Appendix C (`arXiv:2606.22322v2`, lines
  1765–1987).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology MeasureTheory intervalIntegral
open scoped InnerProductSpace NNReal

/-! ### 1. Smooth bump truncation and global smooth ODE flow -/

/-- Smoothly truncate a vector field `v` that is $C^\infty$ on `Metric.ball a r` (`r > 0`) to a
globally Lipschitz, globally $C^\infty$ vector field `vCut` agreeing with `v` on
`Metric.closedBall a (r / 4)`, so that `ODE.globalSolution vCut hvK` is jointly $C^\infty$ in
initial condition and time. -/
theorem exists_smooth_cutoff_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [HasContDiffBump E] [ProperSpace E]
    {v : E → E} {a : E} {r : ℝ} (hr : 0 < r) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Metric.ball a r)) :
    ∃ (vCut : E → E) (K : ℝ≥0) (hvK : LipschitzWith K vCut),
      ContDiff ℝ (⊤ : ℕ∞) vCut ∧
      (∀ x ∈ Metric.closedBall a (r / 4), vCut x = v x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ ODE.globalSolution vCut hvK p.1 p.2) := by
  let b : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let vCut : E → E := fun x ↦ b x • v x
  have hb_zero : ∀ x ∈ (Metric.closedBall a (r / 2))ᶜ, b x = 0 := by
    intro x hx
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hx
    exact b.zero_of_le_dist hx.le
  have hCut_smooth : ContDiff ℝ (⊤ : ℕ∞) vCut := by
    rw [← contDiffOn_univ]
    have hcov : (Set.univ : Set E) ⊆ Metric.ball a r ∪ (Metric.closedBall a (r / 2))ᶜ := by
      intro x _
      by_cases hx : x ∈ Metric.closedBall a (r / 2)
      · left; rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
      · right; exact hx
    refine (ContDiffOn.union_of_isOpen ?_ ?_ Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl).mono hcov
    · exact (b.contDiff (n := (⊤ : ℕ∞))).contDiffOn.smul hv
    · exact contDiffOn_const (c := (0 : E)).congr fun x hx ↦ by simp [vCut, hb_zero x hx]
  have hfderiv_cont : Continuous fun x ↦ ‖fderiv ℝ vCut x‖ :=
    (hCut_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall a (r / 2)).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hbound : ∀ x : E, ‖fderiv ℝ vCut x‖₊ ≤ K := by
    intro x
    change ‖fderiv ℝ vCut x‖ ≤ max C 0
    by_cases hx : x ∈ Metric.closedBall a (r / 2)
    · simpa using (hC x hx).trans (le_max_left C 0)
    · have hzero_on : vCut =ᶠ[nhds x] fun _ ↦ (0 : E) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        simp [vCut, hb_zero y hy]
      have hfd : fderiv ℝ vCut x = 0 := by rw [hzero_on.fderiv_eq, fderiv_const_apply]
      simp [hfd]
  have hvK : LipschitzWith K vCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hCut_smooth.differentiable (by simp)) hbound
  have hCut_succ : ContDiff ℝ ((⊤ : ℕ∞) + 1) vCut := by simpa using hCut_smooth
  refine ⟨vCut, K, hvK, hCut_smooth, fun x hx ↦ by simp [vCut, b.one_of_mem_closedBall hx],
    ODE.contDiff_globalSolution (n := ⊤) vCut hvK hCut_succ⟩

/-! ### 2. Hadamard factorization and $C^2$ quadratic Taylor bound -/

/-- Hadamard factorization for a smooth family `f : ℝ → E → ℝ` vanishing at `ρ = 0`:
`f ρ y = ρ * M ρ y` with `M` jointly $C^\infty$ and `M 0 y = ∂_ρ f(0, y)`. -/
theorem hadamard_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f))
    (hf0 : ∀ y : E, f 0 y = 0) :
    ∃ M : ℝ → E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) ∧
      (∀ ρ y, f ρ y = ρ * M ρ y) ∧
      (∀ y, M 0 y = deriv (fun r ↦ f r y) 0) := by
  let M : ℝ → E → ℝ := fun ρ y ↦ ∫ s in (0 : ℝ)..1, deriv (fun r ↦ f r y) (s * ρ)
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by simp)
  have hderiv_eq : ∀ (r : ℝ) (y : E),
      deriv (fun t ↦ f t y) r = fderiv ℝ (Function.uncurry f) (r, y) (1, 0) := by
    intro r y
    have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, (0 : E)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
    have h2 : HasDerivAt (Function.uncurry f ∘ fun t : ℝ ↦ (t, y))
        (fderiv ℝ (Function.uncurry f) (r, y) (1, 0)) r :=
      (hf_diff (r, y)).hasFDerivAt.comp_hasDerivAt r h1
    exact h2.deriv
  have hderiv_smooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × E) × ℝ ↦ deriv (fun r ↦ f r q.1.2) (q.2 * q.1.1)) := by
    have heq : (fun q : (ℝ × E) × ℝ ↦ deriv (fun r ↦ f r q.1.2) (q.2 * q.1.1)) =
        fun q : (ℝ × E) × ℝ ↦
          (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E)))
            (fderiv ℝ (Function.uncurry f) (q.2 * q.1.1, q.1.2)) := by
      ext q
      exact hderiv_eq (q.2 * q.1.1) q.1.2
    rw [heq]
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry f)) := by
      have h1 : ContDiff ℝ ((⊤ : ℕ∞) + 1) (Function.uncurry f) := by simpa using hf
      exact h1.fderiv_right le_rfl
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × E) × ℝ ↦ (q.2 * q.1.1, q.1.2)) :=
      (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).contDiff.comp (hfd.comp harg)
  have hM_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry M) := by
    rw [← contDiffOn_univ]
    let G : (ℝ × E) → ℝ → ℝ := fun p s ↦ deriv (fun r ↦ f r p.2) (s * p.1)
    have hG : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (Set.univ ×ˢ Set.uIcc 0 1) :=
      hderiv_smooth.contDiffOn
    exact ContDiffOn.parametric_intervalIntegral isOpen_univ hG
  refine ⟨M, hM_smooth, ?_, ?_⟩
  · intro ρ y
    have hFTC : ∫ s in (0 : ℝ)..1, deriv (fun r ↦ f r y) (s * ρ) * ρ =
        f (1 * ρ) y - f (0 * ρ) y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ f (s * ρ) y)
        (f' := fun s : ℝ ↦ deriv (fun r ↦ f r y) (s * ρ) * ρ)
        (fun s _ ↦ ?_) ?_
      · have hlin : HasDerivAt (fun t : ℝ ↦ t * ρ) ρ s := by
          simpa using (hasDerivAt_id s).mul_const ρ
        have hf_at : HasDerivAt (fun r ↦ f r y) (deriv (fun r ↦ f r y) (s * ρ)) (s * ρ) := by
          rw [hderiv_eq]
          exact (hf_diff (s * ρ, y)).hasFDerivAt.comp_hasDerivAt (s * ρ)
            ((hasDerivAt_id (s * ρ)).prodMk (hasDerivAt_const (s * ρ) y))
        exact hf_at.comp s hlin
      · have hcont : Continuous fun s : ℝ ↦ deriv (fun r ↦ f r y) (s * ρ) * ρ := by
          have hc := hderiv_smooth.continuous.comp
            (continuous_const.prodMk continuous_id : Continuous fun s : ℝ ↦ ((ρ, y), s))
          exact hc.mul continuous_const
        exact hcont.intervalIntegrable 0 1
    simp only [one_mul, zero_mul, hf0 y, sub_zero] at hFTC
    rw [intervalIntegral.integral_mul_const] at hFTC
    linarith [show M ρ y * ρ = ρ * M ρ y by ring]
  · intro y
    simp [M]

/-- Quadratic remainder bound `|f ρ - (c + d * ρ)| ≤ C * ρ ^ 2` near `ρ = 0` for any $C^2$
function `f : ℝ → ℝ` with `f 0 = c` and `deriv f 0 = d`. -/
theorem exists_quad_bound_of_contDiffAt {f : ℝ → ℝ} {c d : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = c) (hfd : deriv f 0 = d) :
    ∃ r > 0, ∃ C > 0, ∀ ρ, |ρ| < r → |f ρ - (c + d * ρ)| ≤ C * ρ ^ 2 := by
  let g : ℝ → ℝ := fun ρ ↦ f ρ - (c + d * ρ)
  have hg : ContDiffAt ℝ 2 g 0 :=
    hf.sub (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgd : deriv g 0 = 0 := by
    have hd1 : HasDerivAt f d 0 := hfd ▸ (hf.differentiableAt (by decide)).hasDerivAt
    have hd2 : HasDerivAt (fun ρ : ℝ ↦ c + d * ρ) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c
    exact (hd1.sub hd2).deriv.trans (sub_self d)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn (m := 2) (le_refl 2) (by decide)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
  have hg_ball : ContDiffOn ℝ 2 g (Metric.ball 0 r) :=
    hU_cd.mono (Metric.ball_subset_closedBall.trans hr_sub)
  have hdg_cd : ContDiffOn ℝ 1 (deriv g) (Metric.ball 0 r) :=
    hg_ball.deriv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hddg_cont : ContinuousOn (deriv (deriv g)) (Metric.ball 0 r) :=
    hdg_cd.continuousOn_deriv_of_isOpen Metric.isOpen_ball (le_refl 1)
  have hsub_half : Metric.closedBall (0 : ℝ) (r / 2) ⊆ Metric.ball 0 r := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (r / 2)).exists_bound_of_continuousOn
    ((hddg_cont.mono hsub_half).norm)
  let C : ℝ := max M 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hdg_bound : ∀ y ∈ Metric.closedBall (0 : ℝ) (r / 2), |deriv g y| ≤ C * |y| := by
    intro y hy
    have hdiff_on : ∀ z ∈ Metric.closedBall (0 : ℝ) (r / 2),
        HasDerivWithinAt (deriv g) (deriv (deriv g) z) (Metric.closedBall 0 (r / 2)) z := by
      intro z hz
      exact ((hdg_cd.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hsub_half hz))).hasDerivAt.hasDerivWithinAt
    have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) (r / 2) :=
      Metric.mem_closedBall_self (by positivity)
    have hmv := (convex_closedBall (0 : ℝ) (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_on (fun z hz ↦ by
        have h := (hM z hz).trans (le_max_left M 1)
        simpa only [Real.norm_eq_abs, abs_abs] using h) h0_mem hy
    simpa [hgd, Real.norm_eq_abs] using hmv
  refine ⟨r / 2, by positivity, C, hC_pos, fun ρ hρ ↦ ?_⟩
  have habs_le : ∀ y ∈ Set.uIcc (0 : ℝ) ρ, |y| ≤ |ρ| := by
    intro y hy
    rcases le_total 0 ρ with h0ρ | hρ0
    · rw [Set.uIcc_of_le h0ρ] at hy
      rw [abs_of_nonneg hy.1, abs_of_nonneg h0ρ]
      exact hy.2
    · rw [Set.uIcc_of_ge hρ0] at hy
      rw [abs_of_nonpos hy.2, abs_of_nonpos hρ0]
      linarith [hy.1]
  have hseg_sub : Set.uIcc (0 : ℝ) ρ ⊆ Metric.closedBall (0 : ℝ) (r / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [habs_le y hy, hρ]
  have hg_diff_on : ∀ y ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivWithinAt g (deriv g y) (Set.uIcc 0 ρ) y := by
    intro y hy
    exact ((hg_ball.differentiableOn (by decide)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub_half (hseg_sub hy)))).hasDerivAt.hasDerivWithinAt
  have hmv2 := (convex_uIcc (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_diff_on (fun y hy ↦ by
      calc ‖deriv g y‖ = |deriv g y| := Real.norm_eq_abs _
        _ ≤ C * |y| := hdg_bound y (hseg_sub hy)
        _ ≤ C * |ρ| := mul_le_mul_of_nonneg_left (habs_le y hy) hC_pos.le)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [hg0, sub_zero, Real.norm_eq_abs] at hmv2
  calc |g ρ| ≤ C * |ρ| * |ρ| := hmv2
    _ = C * ρ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ### 3. Linear 2D oscillator uniqueness -/

private lemma linear_oscillator_2d_eq {c a : ℝ} {x y : ℝ → ℝ × ℝ}
    (hx0 : x 0 = (a, 0)) (hy0 : y 0 = (a, 0))
    (hdx : ∀ t : ℝ, HasDerivAt x ((x t).2, c * (x t).1) t)
    (hdy : ∀ t : ℝ, HasDerivAt y ((y t).2, c * (y t).1) t) :
    ∀ t : ℝ, x t = y t := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (c • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL_apply : ∀ p : ℝ × ℝ, L p = (p.2, c * p.1) := fun p ↦ by ext <;> simp [L]
  have heq1 := ODE.eq_globalSolution L L.lipschitzWith (fun t ↦ by rw [hL_apply]; exact hdx t)
  have heq2 := ODE.eq_globalSolution L L.lipschitzWith (fun t ↦ by rw [hL_apply]; exact hdy t)
  intro t
  have h1 := congrFun heq1 t
  have h2 := congrFun heq2 t
  rw [hx0] at h1
  rw [hy0] at h2
  exact h1.trans h2.symm

/-- Uniqueness for the elliptic 2D linear oscillator `x₁' = x₂`, `x₂' = -ω^2 x₁` starting at
`(a, 0)`. -/
theorem linear_oscillator_elliptic_eq {ω a : ℝ} {x : ℝ → ℝ × ℝ}
    (hx0 : x 0 = (a, 0))
    (hdx : ∀ t : ℝ, HasDerivAt x ((x t).2, -ω ^ 2 * (x t).1) t) :
    ∀ t : ℝ, x t = (a * Real.cos (ω * t), -a * ω * Real.sin (ω * t)) :=
  linear_oscillator_2d_eq hx0 (by simp) hdx fun t ↦
    (((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul a
      |>.congr_deriv (by ring)).prodMk
      (((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul (-a * ω)
        |>.congr_deriv (by ring))

/-- Uniqueness for the hyperbolic 2D linear oscillator `x₁' = x₂`, `x₂' = μ^2 x₁` starting at
`(a, 0)`. -/
theorem linear_oscillator_hyperbolic_eq {μ a : ℝ} {x : ℝ → ℝ × ℝ}
    (hx0 : x 0 = (a, 0))
    (hdx : ∀ t : ℝ, HasDerivAt x ((x t).2, μ ^ 2 * (x t).1) t) :
    ∀ t : ℝ, x t = (a * Real.cosh (μ * t), a * μ * Real.sinh (μ * t)) :=
  linear_oscillator_2d_eq hx0 (by simp) hdx fun t ↦
    (((Real.hasDerivAt_cosh (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)).const_mul a
      |>.congr_deriv (by ring)).prodMk
      (((Real.hasDerivAt_sinh (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)).const_mul (a * μ)
        |>.congr_deriv (by ring))

/-! ### 4. Time-reversal reflection and periodic orbit extension -/

/-- Quarter-period to half-period reflection for a time-reversible vector field: if `γ` stays
in `Metric.ball c δ` on `[0, τ]` (`τ > 0`) and `R` is a linear isometric involution fixing `c` and
`γ τ` with `v (R y) = -R (v y)` on `Metric.ball c δ`, then `γ` stays in `Metric.ball c δ` on
`[0, 2 * τ]` and `γ (2 * τ) = R (γ 0)`. -/
theorem quarter_to_half_reversal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hvK : LipschitzWith K v)
    (R : E →L[ℝ] E) (hR_iso : ∀ x, ‖R x‖ = ‖x‖)
    {x₀ c : E} {δ τ : ℝ} (hτ : 0 < τ) (hRc : R c = c)
    (hball : ∀ t ∈ Set.Icc 0 τ, ODE.globalSolution v hvK x₀ t ∈ Metric.ball c δ)
    (hR_mid : R (ODE.globalSolution v hvK x₀ τ) = ODE.globalSolution v hvK x₀ τ)
    (hR_vf : ∀ y ∈ Metric.ball c δ, v (R y) = -R (v y)) :
    (∀ t ∈ Set.Icc 0 (2 * τ),
      ODE.globalSolution v hvK x₀ t =
        if t ≤ τ then ODE.globalSolution v hvK x₀ t
        else R (ODE.globalSolution v hvK x₀ (2 * τ - t))) ∧
    (∀ t ∈ Set.Icc 0 (2 * τ), ODE.globalSolution v hvK x₀ t ∈ Metric.ball c δ) ∧
    ODE.globalSolution v hvK x₀ (2 * τ) = R (ODE.globalSolution v hvK x₀ 0) := by
  set γ := ODE.globalSolution v hvK x₀
  let η : ℝ → E := fun t ↦ if t ≤ τ then γ t else R (γ (2 * τ - t))
  have hη_ball : ∀ t ∈ Set.Icc 0 (2 * τ), η t ∈ Metric.ball c δ := by
    intro t ht
    dsimp [η]
    split_ifs with hle
    · exact hball t ⟨ht.1, hle⟩
    · have hsub : 2 * τ - t ∈ Set.Icc 0 τ := ⟨by linarith [ht.2], by linarith⟩
      have hb := hball (2 * τ - t) hsub
      rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
      calc ‖R (γ (2 * τ - t)) - c‖ = ‖R (γ (2 * τ - t)) - R c‖ := by rw [hRc]
        _ = ‖R (γ (2 * τ - t) - c)‖ := by rw [← R.map_sub]
        _ = ‖γ (2 * τ - t) - c‖ := hR_iso _
        _ < δ := hb
  have hderiv_refl : ∀ t ∈ Set.Icc τ (2 * τ),
      HasDerivAt (fun s : ℝ ↦ R (γ (2 * τ - s))) (v (R (γ (2 * τ - t)))) t := by
    intro t ht
    have hsub : 2 * τ - t ∈ Set.Icc 0 τ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * τ - s) (-1) t :=
      ((hasDerivAt_id t).neg.const_add (2 * τ)).congr_deriv (by ring)
    have hcomp : HasDerivAt (γ ∘ fun s : ℝ ↦ 2 * τ - s) (-v (γ (2 * τ - t))) t := by
      simpa using (ODE.hasDerivAt_globalSolution v hvK x₀ (2 * τ - t)).scomp t hlin
    have hRcomp : HasDerivAt (R ∘ (γ ∘ fun s : ℝ ↦ 2 * τ - s)) (R (-v (γ (2 * τ - t)))) t :=
      R.hasFDerivAt.comp_hasDerivAt t hcomp
    refine hRcomp.congr_deriv ?_
    rw [R.map_neg, ← hR_vf (γ (2 * τ - t)) (hball (2 * τ - t) hsub)]
  have hη_deriv : ∀ t ∈ Set.Icc 0 (2 * τ), HasDerivAt η (v (η t)) t := by
    intro t ht
    rcases lt_trichotomy t τ with hlt | heq | hgt
    · have hev : η =ᶠ[nhds t] γ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [η, le_of_lt hs]
      have hηt : η t = γ t := by simp [η, le_of_lt hlt]
      rw [hηt]
      exact (ODE.hasDerivAt_globalSolution v hvK x₀ t).congr_of_eventuallyEq hev
    · subst heq
      have hηt : η t = γ t := by simp [η]
      have hleft : HasDerivWithinAt η (v (η t)) (Set.Iic t) t := by
        rw [hηt]
        refine (ODE.hasDerivAt_globalSolution v hvK x₀ t).hasDerivWithinAt.congr ?_ hηt
        intro s hs
        have hs' : s ≤ t := hs
        dsimp [η]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs'))]
      have hright : HasDerivWithinAt η (v (η t)) (Set.Ici t) t := by
        have hηt' : η t = R (γ (2 * t - t)) := by
          have hsub : 2 * t - t = t := by ring
          rw [hηt, hsub, hR_mid]
        rw [hηt']
        refine (hderiv_refl t ⟨le_rfl, by linarith⟩).hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          rcases eq_or_lt_of_le hs with rfl | hgt'
          · have hsub : 2 * t - t = t := by ring
            simp [η, hsub, hR_mid]
          · simp [η, not_le.mpr hgt']
        · have hsub : 2 * t - t = t := by ring
          simp [η, hsub, hR_mid]
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hev : η =ᶠ[nhds t] fun s ↦ R (γ (2 * τ - s)) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [η, not_le.mpr hs]
      have hηt : η t = R (γ (2 * τ - t)) := by simp [η, not_le.mpr hgt]
      rw [hηt]
      exact (hderiv_refl t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq hev
  have heq_Icc : ∀ t ∈ Set.Icc 0 (2 * τ), γ t = η t := by
    intro t ht
    have hIC : IsIntegralCurveOn η (fun _ y ↦ v y) (Set.Icc 0 (2 * τ)) :=
      fun s hs ↦ (hη_deriv s hs).hasDerivWithinAt
    have h0 : η 0 = γ 0 := by simp [η, hτ.le]
    have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvK hIC
      (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    have hflow' : η t = γ t := by
      simpa [TauCeti.flowOfLipschitz_apply, h0, γ] using hflow
    exact hflow'.symm
  refine ⟨heq_Icc, fun t ht ↦ ?_, ?_⟩
  · rw [heq_Icc t ht]; exact hη_ball t ht
  · have h2τ : 2 * τ ∈ Set.Icc 0 (2 * τ) := ⟨by linarith, le_rfl⟩
    rw [heq_Icc (2 * τ) h2τ]
    have hnot : ¬ (2 * τ ≤ τ) := by linarith
    have hsub : 2 * τ - 2 * τ = 0 := by ring
    dsimp [η]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hsub]

/-- Half-period to full-period reflection for a time-reversible vector field: if in addition `R`
fixes the initial point `x₀`, then `γ` is globally `2 * τ`-periodic, stays in `Metric.ball c δ`
for all `t : ℝ`, and satisfies `γ (2 * τ - t) = R (γ t)` for all `t : ℝ`. -/
theorem periodic_of_halfPeriod_reversal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hvK : LipschitzWith K v)
    (R : E →L[ℝ] E) (hR_inv : ∀ x, R (R x) = x) (hR_iso : ∀ x, ‖R x‖ = ‖x‖)
    {x₀ c : E} {δ τ : ℝ} (hτ : 0 < τ) (hRx₀ : R x₀ = x₀) (hRc : R c = c)
    (hball : ∀ t ∈ Set.Icc 0 τ, ODE.globalSolution v hvK x₀ t ∈ Metric.ball c δ)
    (hR_mid : R (ODE.globalSolution v hvK x₀ τ) = ODE.globalSolution v hvK x₀ τ)
    (hR_vf : ∀ y ∈ Metric.ball c δ, v (R y) = -R (v y)) :
    Function.Periodic (ODE.globalSolution v hvK x₀) (2 * τ) ∧
    (∀ t : ℝ, ODE.globalSolution v hvK x₀ t ∈ Metric.ball c δ) ∧
    (∀ t : ℝ, ODE.globalSolution v hvK x₀ (2 * τ - t) = R (ODE.globalSolution v hvK x₀ t)) := by
  set γ := ODE.globalSolution v hvK x₀
  obtain ⟨_, hball2, h2τ⟩ := quarter_to_half_reversal hvK R hR_iso hτ hRc hball hR_mid hR_vf
  have hγ0 : γ 0 = x₀ := ODE.globalSolution_zero v hvK x₀
  have h2τ_eq : γ (2 * τ) = x₀ := by
    calc γ (2 * τ) = R (γ 0) := h2τ
      _ = R x₀ := by rw [hγ0]
      _ = x₀ := hRx₀
  have hper : Function.Periodic γ (2 * τ) := by
    intro t
    calc γ (t + 2 * τ) = γ (2 * τ + t) := by rw [add_comm]
      _ = ODE.globalSolution v hvK (γ (2 * τ)) t := ODE.globalSolution_add v hvK x₀ (2 * τ) t
      _ = ODE.globalSolution v hvK x₀ t := by rw [h2τ_eq]
      _ = γ t := rfl
  have hall_ball : ∀ t : ℝ, γ t ∈ Metric.ball c δ := by
    intro t
    have hT : 0 < 2 * τ := by positivity
    let k : ℤ := ⌊t / (2 * τ)⌋
    let s : ℝ := t - k * (2 * τ)
    have hs_mem : s ∈ Set.Icc 0 (2 * τ) := by
      refine ⟨?_, ?_⟩
      · have := Int.floor_le (t / (2 * τ))
        rw [le_div_iff₀ hT] at this
        dsimp [s]; linarith
      · have := Int.lt_floor_add_one (t / (2 * τ))
        rw [div_lt_iff₀ hT] at this
        dsimp [s]; linarith
    have ht_eq : t = s + (k : ℝ) * (2 * τ) := by
      dsimp [s]; ring
    have hper_k : γ (s + (k : ℝ) * (2 * τ)) = γ s := hper.int_mul k s
    rw [ht_eq, hper_k]
    exact hball2 s hs_mem
  have hrefl : ∀ t : ℝ, γ (2 * τ - t) = R (γ t) := by
    let ζ : ℝ → E := fun t ↦ R (γ (2 * τ - t))
    have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ (v (ζ t)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * τ - s) (-1) t :=
        ((hasDerivAt_id t).neg.const_add (2 * τ)).congr_deriv (by ring)
      have hcomp : HasDerivAt (γ ∘ fun s : ℝ ↦ 2 * τ - s) (-v (γ (2 * τ - t))) t := by
        simpa using (ODE.hasDerivAt_globalSolution v hvK x₀ (2 * τ - t)).scomp t hlin
      refine (R.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv ?_
      rw [R.map_neg, ← hR_vf (γ (2 * τ - t)) (hall_ball (2 * τ - t))]
    have hζ0 : ζ 0 = γ 0 := by simp [ζ, h2τ_eq, hγ0, hRx₀]
    have heq := ODE.eq_globalSolution v hvK hζ_deriv
    intro t
    have ht := congrFun heq t
    have hζt : ζ t = γ t := by
      calc ζ t = ODE.globalSolution v hvK (ζ 0) t := ht
        _ = ODE.globalSolution v hvK (γ 0) t := by rw [hζ0]
        _ = ODE.globalSolution v hvK x₀ t := by rw [hγ0]
        _ = γ t := rfl
    calc γ (2 * τ - t) = R (R (γ (2 * τ - t))) := (hR_inv _).symm
      _ = R (ζ t) := rfl
      _ = R (γ t) := by rw [hζt]
  exact ⟨hper, hall_ball, hrefl⟩

/-! ### 5. Implicit Function Theorem and tube-lemma helpers -/

/-- Invertibility of the second partial derivative of `f : ℝ × ℝ → ℝ` from a nonzero 1D
derivative along the second coordinate. -/
theorem isInvertible_fderiv_inr_of_deriv_ne_zero {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt (fun t : ℝ ↦ f (x.1, t)) c x.2)
    (hc : c ≠ 0) :
    (fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun y ↦ c * y
      invFun := fun y ↦ c⁻¹ * y
      left_inv := fun y ↦ inv_mul_cancel_left₀ hc y
      right_inv := fun y ↦ mul_inv_cancel_left₀ hc y
      map_add' := fun a b ↦ mul_add c a b
      map_smul' := fun r a ↦ by simp [mul_left_comm]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_⟩
  ext
  have h1 : HasDerivAt (fun t : ℝ ↦ (x.1, t)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have h2 : HasDerivAt (f ∘ fun t : ℝ ↦ (x.1, t)) (fderiv ℝ f x (0, 1)) x.2 :=
    hf.hasFDerivAt.comp_hasDerivAt x.2 h1
  have h3 : fderiv ℝ f x (0, 1) = c := h2.unique hd
  simp [e, h3]

/-- Invertibility of an anti-diagonal $2 \times 2$ linear map `(dα, dτ) ↦ (b * dτ, a * dα)` on
`ℝ × ℝ` with `a ≠ 0` and `b ≠ 0`. -/
theorem isInvertible_fderiv_inr_antidiag {f : ℝ × (ℝ × ℝ) → ℝ × ℝ} {x : ℝ × (ℝ × ℝ)}
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfd : ∀ p : ℝ × ℝ,
      (fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p = (b * p.2, a * p.1)) :
    (fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (b * p.2, a * p.1)
      invFun := fun q ↦ (a⁻¹ * q.2, b⁻¹ * q.1)
      left_inv := fun p ↦ by ext <;> simp [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ hb]
      right_inv := fun q ↦ by ext <;> simp [mul_inv_cancel_left₀ hb, mul_inv_cancel_left₀ ha]
      map_add' := fun p q ↦ by ext <;> simp [mul_add]
      map_smul' := fun r p ↦ by ext <;> simp [mul_left_comm]
      continuous_toFun :=
        (continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst)
      continuous_invFun :=
        (continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst) }
  refine ⟨e, ?_⟩
  ext <;> simp [e, hfd]

/-- Tube-lemma neighborhood around `ρ = 0` for an open property holding on `{0} ×ˢ s` with `s`
compact. -/
theorem exists_abs_lt_forall_compact {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) {P : ℝ → α → Prop} (hopen : IsOpen {q : ℝ × α | P q.1 q.2})
    (h0 : ∀ y ∈ s, P 0 y) :
    ∃ r > 0, ∀ ρ : ℝ, |ρ| < r → ∀ y ∈ s, P ρ y := by
  have hsub : ({(0 : ℝ)} ×ˢ s) ⊆ {q : ℝ × α | P q.1 q.2} := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact h0 y hy
  obtain ⟨U, V, hU, _, h0U, hsV, hUV⟩ := generalized_tube_lemma isCompact_singleton hs hopen hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU 0 (h0U rfl)
  refine ⟨r, hr_pos, fun ρ hρ y hy ↦ ?_⟩
  have hρU : ρ ∈ U := hr_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hρ)
  have hmem : (ρ, y) ∈ U ×ˢ V := ⟨hρU, hsV hy⟩
  exact hUV hmem

private lemma deriv_even_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (heven : ∀ᶠ ρ in nhds (0 : ℝ), f (-ρ) = f ρ) : deriv f 0 = 0 := by
  have hd : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by decide)).hasDerivAt
  have hd' : HasDerivAt f (deriv f 0) (-0) := by rwa [neg_zero]
  have hd_comp : HasDerivAt (f ∘ Neg.neg) (deriv f 0 * (-1)) 0 :=
    hd'.comp 0 (hasDerivAt_neg (0 : ℝ))
  linarith [(hd_comp.congr_of_eventuallyEq (heven.mono fun _ h ↦ h.symm)).unique hd]

private lemma exists_quad_bound_of_even_contDiffAt {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = c)
    (heven : ∀ᶠ ρ in nhds (0 : ℝ), f (-ρ) = f ρ) :
    ∃ r > 0, ∃ C > 0, ∀ ρ, |ρ| < r → |f ρ - c| ≤ C * ρ ^ 2 := by
  obtain ⟨r, hr, C, hC, hb⟩ := exists_quad_bound_of_contDiffAt hf hf0 (deriv_even_zero hf heven)
  exact ⟨r, hr, C, hC, fun ρ hρ ↦ by simpa using hb ρ hρ⟩

private lemma quad_to_lin_bound {f : ℝ → ℝ} {c d C ρ : ℝ} (hC : 0 ≤ C)
    (hquad : |f ρ - (c + d * ρ)| ≤ C * ρ ^ 2) (hρ1 : |ρ| < 1) :
    |f ρ - c| ≤ (|d| + C) * |ρ| := by
  calc |f ρ - c| = |(f ρ - (c + d * ρ)) + d * ρ| := by ring_nf
    _ ≤ |f ρ - (c + d * ρ)| + |d * ρ| := abs_add_le _ _
    _ ≤ C * ρ ^ 2 + |d| * |ρ| := by rw [abs_mul]; linarith
    _ = C * |ρ| * |ρ| + |d| * |ρ| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ C * 1 * |ρ| + |d| * |ρ| := by gcongr
    _ = (|d| + C) * |ρ| := by ring

/-- Derivative at `ρ = 0` of `ODE.globalSolution` along a differentiable curve of initial data. -/
lemma deriv_globalSolution_comp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hvK : LipschitzWith K v)
    (hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v) {γ₀ : ℝ → E} {v₀ : E}
    (hγ₀ : HasDerivAt γ₀ v₀ 0) (t : ℝ) :
    deriv (fun ρ ↦ ODE.globalSolution v hvK (γ₀ ρ) t) 0 =
      fderiv ℝ (TauCeti.flowOfLipschitz v hvK t) (γ₀ 0) v₀ := by
  have hd_flow := (TauCeti.differentiable_flowOfLipschitz_apply hvK
    (hv_smooth.of_le (by simp)) t) (γ₀ 0)
  rw [show (fun ρ ↦ ODE.globalSolution v hvK (γ₀ ρ) t) =
      (TauCeti.flowOfLipschitz v hvK t) ∘ γ₀ from
    funext fun ρ ↦ (TauCeti.flowOfLipschitz_apply hvK t (γ₀ ρ)).symm]
  exact (HasFDerivAt.comp_hasDerivAt (F := E) 0 hd_flow.hasFDerivAt hγ₀).deriv

/-- First partial derivative of `Function.uncurry f` at `(0, y₀)` equals `deriv (f · y₀) 0`. -/
lemma partial_fst_zero_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} (hf : Differentiable ℝ (Function.uncurry f)) (y₀ : E) :
    fderiv ℝ (Function.uncurry f) (0, y₀) (1, 0) = deriv (fun ρ ↦ f ρ y₀) 0 := by
  have h1 := (hf (0, y₀)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y₀))
  have h2 : HasDerivAt (fun ρ ↦ f ρ y₀) (deriv (fun ρ ↦ f ρ y₀) 0) 0 :=
    ((hf.comp (differentiable_id.prodMk (differentiable_const y₀))) 0).hasDerivAt
  exact h1.unique h2

/-- Directional derivative of `Function.uncurry f` along `(0, v)` at `(0, y₀)`. -/
lemma partial_snd_zero_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} (hf : Differentiable ℝ (Function.uncurry f)) {y₀ v : E} {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f 0 (y₀ + t • v)) c 0) :
    fderiv ℝ (Function.uncurry f) (0, y₀) (0, v) = c := by
  have hpath : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), y₀ + t • v)) (0, v) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk
      (((hasDerivAt_const 0 y₀).add ((hasDerivAt_id 0).smul_const v)).congr_deriv (by simp))
  have hpt : ((0 : ℝ), y₀ + (0 : ℝ) • v) = (0, y₀) := by simp
  have hf0 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0, y₀))
      ((0 : ℝ), y₀ + (0 : ℝ) • v) := by
    rw [hpt]; exact (hf (0, y₀)).hasFDerivAt
  have hd' : HasDerivAt (Function.uncurry f ∘ fun t : ℝ ↦ ((0 : ℝ), y₀ + t • v)) c 0 := hd
  exact (hf0.comp_hasDerivAt 0 hpath).unique hd'

/-- Vanishing directional derivative of `Function.uncurry f` along `(0, v)` when `f 0` is constant
along `y₀ + t • v`. -/
lemma partial_snd_zero_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    {y₀ v : E} {c : ℝ} (hconst : ∀ t : ℝ, f 0 (y₀ + t • v) = c) :
    fderiv ℝ (Function.uncurry f) (0, y₀) (0, v) = 0 :=
  partial_snd_zero_eq_deriv hf
    (by rw [show (fun t ↦ f 0 (y₀ + t • v)) = fun _ ↦ c from funext hconst]
        exact hasDerivAt_const 0 c)

private noncomputable def projU : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private noncomputable def projV : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
private noncomputable def projPu : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
private noncomputable def projPv : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
private noncomputable def toE2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def diagFlipCLM (sU sV sPu sPv : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  let lin : PhaseSpace →ₗ[ℝ] PhaseSpace :=
    { toFun := fun w ↦ mkPhase (sU * posX w) (sV * posY w) (sPu * momX w) (sPv * momY w)
      map_add' := fun a b ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
          exact mul_add _ _ _
      map_smul' := fun r a ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase, RingHom.id_apply] <;>
          exact mul_left_comm _ _ _ }
  lin.toContinuousLinearMap

private lemma diagFlipCLM_coords (sU sV sPu sPv : ℝ) (w : PhaseSpace) :
    posX (diagFlipCLM sU sV sPu sPv w) = sU * posX w ∧
    posY (diagFlipCLM sU sV sPu sPv w) = sV * posY w ∧
    momX (diagFlipCLM sU sV sPu sPv w) = sPu * momX w ∧
    momY (diagFlipCLM sU sV sPu sPv w) = sPv * momY w :=
  ⟨posX_mkPhase .., posY_mkPhase .., momX_mkPhase .., momY_mkPhase ..⟩

private lemma diagFlipCLM_invol {sU sV sPu sPv : ℝ}
    (h1 : sU ^ 2 = 1) (h2 : sV ^ 2 = 1) (h3 : sPu ^ 2 = 1) (h4 : sPv ^ 2 = 1) (w : PhaseSpace) :
    diagFlipCLM sU sV sPu sPv (diagFlipCLM sU sV sPu sPv w) = w := by
  apply phaseSpace_ext <;> simp only [diagFlipCLM_coords]
  · linear_combination posX w * h1
  · linear_combination posY w * h2
  · linear_combination momX w * h3
  · linear_combination momY w * h4

private lemma diagFlipCLM_isometry {sU sV sPu sPv : ℝ}
    (h1 : |sU| = 1) (h2 : |sV| = 1) (h3 : |sPu| = 1) (h4 : |sPv| = 1) (w : PhaseSpace) :
    ‖diagFlipCLM sU sV sPu sPv w‖ = ‖w‖ := by
  obtain ⟨c1, c2, c3, c4⟩ := diagFlipCLM_coords sU sV sPu sPv w
  have hfst : ‖(diagFlipCLM sU sV sPu sPv w).1‖ = ‖w.1‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]
    congr 1
    change |posX (diagFlipCLM sU sV sPu sPv w)| ^ 2 +
        |posY (diagFlipCLM sU sV sPu sPv w)| ^ 2 = |posX w| ^ 2 + |posY w| ^ 2
    rw [c1, c2, abs_mul, abs_mul, h1, h2, one_mul, one_mul]
  have hsnd : ‖(diagFlipCLM sU sV sPu sPv w).2‖ = ‖w.2‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs]
    congr 1
    change |momX (diagFlipCLM sU sV sPu sPv w)| ^ 2 +
        |momY (diagFlipCLM sU sV sPu sPv w)| ^ 2 = |momX w| ^ 2 + |momY w| ^ 2
    rw [c3, c4, abs_mul, abs_mul, h3, h4, one_mul, one_mul]
  simp [Prod.norm_def, hfst, hsnd]

private lemma diag_vecField_flip {γ κ : ℝ} {S : PhaseSpace →L[ℝ] PhaseSpace} {sV sPu sPv : ℝ}
    (hS : ∀ w, posX (S w) = posX w ∧ posY (S w) = sV * posY w ∧
      momX (S w) = sPu * momX w ∧ momY (S w) = sPv * momY w)
    (hsV : sV ^ 2 = 1) (hsPu : sPu = -1) (hsPv : sPv = -sV)
    {w : PhaseSpace} (hw : posX w ^ 2 ≠ posY w ^ 2) :
    symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) (S w) =
      -S (symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS w
  have hw' : posX (S w) ^ 2 ≠ posY (S w) ^ 2 := by
    rw [h1, h2, mul_pow, hsV, one_mul]; exact hw
  rw [symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ hw',
    symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ hw]
  set vw := mkPhase (momX w) (momY w)
    (-(2 * posX w - 8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2) /
        (posX w ^ 2 - posY w ^ 2) ^ 3 + κ * posX w * (posX w ^ 2 - posY w ^ 2)))
    (-(2 * posY w + 8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2) /
        (posX w ^ 2 - posY w ^ 2) ^ 3 - κ * posY w * (posX w ^ 2 - posY w ^ 2)))
  obtain ⟨v1, v2, v3, v4⟩ := hS vw
  apply phaseSpace_ext
  · change _ = -posX (S vw); rw [v1]; simp [vw, h3, hsPu]
  · change _ = -posY (S vw); rw [v2]; simp [vw, h4, hsPv]
  · change _ = -momX (S vw); rw [v3]; simp [vw, h1, h2, mul_pow, hsV, hsPu]
  · change _ = -momY (S vw); rw [v4]; simp [vw, h1, h2, mul_pow, hsV, hsPv]; ring

/-! ### 6. Four-dimensional first-quadrant $e_-$ Lyapunov-center shooting -/

private theorem diag_cutoff_flow_and_linearization {γ κ ze : ℝ}
    (heq : 0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0)
    (hΩ : 0 < 8 + 4 * κ * ze) :
    let Ωminus := Real.sqrt (8 + 4 * κ * ze)
    let we : PhaseSpace := mkPhase (Real.sqrt (2 * ze)) 0 0 0
    ∃ (r₁ : ℝ) (vCut : PhaseSpace → PhaseSpace) (K : ℝ≥0) (hvK : LipschitzWith K vCut)
      (S_anti R_time : PhaseSpace →L[ℝ] PhaseSpace),
      0 < r₁ ∧
      (∀ w ∈ Metric.ball we (r₁ / 4),
        vCut w = symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) w ∧
        diagRotationInv w ∈ quadrant 1 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace × ℝ ↦ ODE.globalSolution vCut hvK p.1 p.2) ∧
      (∀ τ : ℝ, ODE.globalSolution vCut hvK we τ = we) ∧
      (∀ α τ : ℝ,
        let dΦ := deriv (fun ρ ↦
          ODE.globalSolution vCut hvK (mkPhase (Real.sqrt (2 * ze) + ρ * α) ρ 0 0) τ) 0
        posY dΦ = Real.cos (Ωminus * τ) ∧
        momY dΦ = -Ωminus * Real.sin (Ωminus * τ) ∧
        (∀ ωPlus : ℝ, 0 < ωPlus → ωPlus ^ 2 = 8 + 12 * κ * ze →
          momX dΦ = -α * ωPlus * Real.sin (ωPlus * τ)) ∧
        (∀ μPlus : ℝ, 0 < μPlus → μPlus ^ 2 = -(8 + 12 * κ * ze) →
          momX dΦ = α * μPlus * Real.sinh (μPlus * τ))) ∧
      (∀ w, S_anti (S_anti w) = w) ∧
      (∀ w, ‖S_anti w‖ = ‖w‖) ∧
      (S_anti we = we) ∧
      (∀ w, posX (S_anti w) = posX w ∧ posY (S_anti w) = -posY w ∧
        momX (S_anti w) = -momX w ∧ momY (S_anti w) = momY w) ∧
      (∀ y ∈ Metric.ball we (r₁ / 4), vCut (S_anti y) = -S_anti (vCut y)) ∧
      (∀ w, R_time (R_time w) = w) ∧
      (∀ w, ‖R_time w‖ = ‖w‖) ∧
      (R_time we = we) ∧
      (∀ w, posX (R_time w) = posX w ∧ posY (R_time w) = posY w ∧
        momX (R_time w) = -momX w ∧ momY (R_time w) = -momY w) ∧
      (∀ y ∈ Metric.ball we (r₁ / 4), vCut (R_time y) = -R_time (vCut y)) := by
  intro Ωminus we
  have hΩ_sq : Ωminus ^ 2 = 8 + 4 * κ * ze := Real.sq_sqrt hΩ.le
  have hze : 0 < ze := heq.1
  have hγ_eq : γ = κ * ze ^ 3 + ze ^ 2 := by linarith [heq.2]
  let ue : ℝ := Real.sqrt (2 * ze)
  have hue_pos : 0 < ue := Real.sqrt_pos.mpr (by positivity)
  have hue_ne : ue ≠ 0 := hue_pos.ne'
  have hue_sq : ue ^ 2 = 2 * ze := Real.sq_sqrt (by positivity)
  have hue4 : ue ^ 4 = 4 * ze ^ 2 := by linear_combination (ue ^ 2 + 2 * ze) * hue_sq
  have hue6 : ue ^ 6 = 8 * ze ^ 3 := by
    linear_combination (ue ^ 4 + 2 * ze * ue ^ 2 + 4 * ze ^ 2) * hue_sq
  let r₁ : ℝ := ue / 4
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hball_safe : ∀ w ∈ Metric.ball we r₁,
      posX w ^ 2 ≠ posY w ^ 2 ∧ diagRotationInv w ∈ quadrant 1 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hx : |posX w - ue| ≤ ‖w - we‖ := by
      have h1 : |posX w - posX we| ≤ ‖(w - we).1‖ := by
        change |(w - we).1.ofLp 0| ≤ ‖(w - we).1‖
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - we).1 (0 : Fin 2)
      simpa [we, ue] using h1.trans (norm_fst_le (w - we))
    have hy : |posY w| ≤ ‖w - we‖ := by
      have h2 : |posY w - posY we| ≤ ‖(w - we).1‖ := by
        change |(w - we).1.ofLp 1| ≤ ‖(w - we).1‖
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - we).1 (1 : Fin 2)
      simpa [we] using h2.trans (norm_fst_le (w - we))
    have hU_lo : ue - r₁ < posX w := by linarith [(abs_lt.mp (hx.trans_lt hw)).1]
    obtain ⟨hy1, hy2⟩ := abs_lt.mp (hy.trans_lt hw)
    have hsum_pos : 0 < posX w + posY w := by dsimp [r₁] at hU_lo hy1; linarith
    have hdiff_pos : 0 < posX w - posY w := by dsimp [r₁] at hU_lo hy2; linarith
    refine ⟨fun hsq ↦ mul_ne_zero hdiff_pos.ne' hsum_pos.ne' (by linear_combination hsq), ?_⟩
    rw [mem_quadrant]
    have hX : posX (diagRotationInv w) = (posX w + posY w) / Real.sqrt 2 := posX_mkPhase ..
    have hY : posY (diagRotationInv w) = (posX w - posY w) / Real.sqrt 2 := posY_mkPhase ..
    rw [hX, hY]; simp only [one_mul]
    exact ⟨div_pos hsum_pos (Real.sqrt_pos.mpr (by norm_num)),
      div_pos hdiff_pos (Real.sqrt_pos.mpr (by norm_num))⟩
  let fU : PhaseSpace → ℝ := fun w ↦
    -(2 * posX w - 8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2) /
        (posX w ^ 2 - posY w ^ 2) ^ 3 + κ * posX w * (posX w ^ 2 - posY w ^ 2))
  let fV : PhaseSpace → ℝ := fun w ↦
    -(2 * posY w + 8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2) /
        (posX w ^ 2 - posY w ^ 2) ^ 3 - κ * posY w * (posX w ^ 2 - posY w ^ 2))
  let vDiag : PhaseSpace → PhaseSpace := fun w ↦ mkPhase (momX w) (momY w) (fU w) (fV w)
  have hvDiag_eq : ∀ w ∈ Metric.ball we r₁,
      vDiag w = symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) w := fun w hw ↦
    (symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ (hball_safe w hw).1).symm
  have hvDiag_cd : ContDiffOn ℝ (⊤ : ℕ∞) vDiag (Metric.ball we r₁) := by
    have hU : ContDiffOn ℝ (⊤ : ℕ∞) posX (Metric.ball we r₁) := projU.contDiff.contDiffOn
    have hV : ContDiffOn ℝ (⊤ : ℕ∞) posY (Metric.ball we r₁) := projV.contDiff.contDiffOn
    have hPu : ContDiffOn ℝ (⊤ : ℕ∞) momX (Metric.ball we r₁) := projPu.contDiff.contDiffOn
    have hPv : ContDiffOn ℝ (⊤ : ℕ∞) momY (Metric.ball we r₁) := projPv.contDiff.contDiffOn
    have hD_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ ((posX w ^ 2 - posY w ^ 2) ^ 3)⁻¹)
        (Metric.ball we r₁) :=
      (((hU.pow 2).sub (hV.pow 2)).pow 3).inv fun w hw ↦
        pow_ne_zero 3 (sub_ne_zero.mpr (hball_safe w hw).1)
    have hfU_cd : ContDiffOn ℝ (⊤ : ℕ∞) fU (Metric.ball we r₁) := by
      rw [show fU = fun w ↦ -(2 * posX w - (8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2)) *
          ((posX w ^ 2 - posY w ^ 2) ^ 3)⁻¹ + κ * posX w * (posX w ^ 2 - posY w ^ 2)) from
        funext fun w ↦ by simp [fU, div_eq_mul_inv]]
      exact (((contDiffOn_const.mul hU).sub
        (((contDiffOn_const.mul hU).mul ((hU.pow 2).add (contDiffOn_const.mul (hV.pow 2)))).mul
          hD_inv)).add ((contDiffOn_const.mul hU).mul ((hU.pow 2).sub (hV.pow 2)))).neg
    have hfV_cd : ContDiffOn ℝ (⊤ : ℕ∞) fV (Metric.ball we r₁) := by
      rw [show fV = fun w ↦ -(2 * posY w + (8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2)) *
          ((posX w ^ 2 - posY w ^ 2) ^ 3)⁻¹ - κ * posY w * (posX w ^ 2 - posY w ^ 2)) from
        funext fun w ↦ by simp [fV, div_eq_mul_inv]]
      exact (((contDiffOn_const.mul hV).add
        (((contDiffOn_const.mul hV).mul ((contDiffOn_const.mul (hU.pow 2)).add (hV.pow 2))).mul
          hD_inv)).sub ((contDiffOn_const.mul hV).mul ((hU.pow 2).sub (hV.pow 2)))).neg
    have hq_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : PhaseSpace ↦ ![momX w, momY w])
        (Metric.ball we r₁) := contDiffOn_pi.2 fun i ↦ by fin_cases i <;> assumption
    have hp_pi : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : PhaseSpace ↦ ![fU w, fV w])
        (Metric.ball we r₁) := contDiffOn_pi.2 fun i ↦ by fin_cases i <;> assumption
    exact (toE2.contDiff.comp_contDiffOn hq_pi).prodMk (toE2.contDiff.comp_contDiffOn hp_pi)
  obtain ⟨vCut, K, hvK, hvCut_smooth, hvCut_eq, hΦ_smooth⟩ :=
    exists_smooth_cutoff_flow hr₁ hvDiag_cd
  have hvCut_we : vCut we = 0 := by
    rw [hvCut_eq we (Metric.mem_closedBall_self (div_nonneg hr₁.le (by norm_num)))]
    apply phaseSpace_ext <;>
      simp only [vDiag, fU, fV, we, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
        posX_zero, posY_zero, momX_zero, momY_zero]
    · change -(2 * ue - 8 * γ * ue * (ue ^ 2 + 3 * 0 ^ 2) / (ue ^ 2 - 0 ^ 2) ^ 3 +
        κ * ue * (ue ^ 2 - 0 ^ 2)) = 0
      field_simp [hue_ne]; ring_nf
      calc ue ^ 3 * γ * 8 - ue ^ 7 * 2 - ue ^ 9 * κ
          = ue ^ 3 * (8 * γ - 2 * ue ^ 4 - κ * ue ^ 6) := by ring
        _ = ue ^ 3 * (8 * (κ * ze ^ 3 + ze ^ 2) - 2 * (4 * ze ^ 2) - κ * (8 * ze ^ 3)) := by
            rw [hγ_eq, hue4, hue6]
        _ = 0 := by ring
    · simp
  let ωPlusSq : ℝ := 8 + 12 * κ * ze
  let L_diag : PhaseSpace →L[ℝ] PhaseSpace :=
    (toE2.comp ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then projPu else projPv))).prod
      (toE2.comp ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (-ωPlusSq) • projU else (-Ωminus ^ 2) • projV)))
  have hL_apply : ∀ δw : PhaseSpace,
      L_diag δw = mkPhase (momX δw) (momY δw) (-ωPlusSq * posX δw) (-Ωminus ^ 2 * posY δw) :=
    fun δw ↦ by
      apply phaseSpace_ext <;>
        simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
        rfl
  have hfd_vCut : fderiv ℝ vCut we = L_diag := by
    have hev : vCut =ᶠ[nhds we] vDiag := by
      filter_upwards [Metric.closedBall_mem_nhds we (by positivity : 0 < r₁ / 4)] with x hx
      exact hvCut_eq x hx
    have hdU : HasFDerivAt posX projU we := projU.hasFDerivAt
    have hdV : HasFDerivAt posY projV we := projV.hasFDerivAt
    have hdPu : HasFDerivAt momX projPu we := projPu.hasFDerivAt
    have hdPv : HasFDerivAt momY projPv we := projPv.hasFDerivAt
    have hdD := ((hdU.pow 2).sub (hdV.pow 2)).pow 3
    have hD_ne : (posX we ^ 2 - posY we ^ 2) ^ 3 ≠ 0 := by
      have hbase : posX we ^ 2 - posY we ^ 2 = ue ^ 2 := by
        simp only [we, posX_mkPhase, posY_mkPhase]; ring
      rw [hbase]; exact pow_ne_zero 3 (pow_ne_zero 2 hue_ne)
    have hdD_inv := (hasDerivAt_inv hD_ne).comp_hasFDerivAt we hdD
    have hue8 : ue ^ 8 = 16 * ze ^ 4 := by linear_combination (ue ^ 4 + 4 * ze ^ 2) * hue4
    have hue10 : ue ^ 10 = 32 * ze ^ 5 := by
      calc ue ^ 10 = ue ^ 4 * ue ^ 6 := by ring
        _ = (4 * ze ^ 2) * (8 * ze ^ 3) := by rw [hue4, hue6]
        _ = 32 * ze ^ 5 := by ring
    have hdfU : HasFDerivAt fU ((-ωPlusSq) • projU) we := by
      have hfU_eq : fU = fun w ↦ -(2 * posX w - (8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2)) *
          ((posX w ^ 2 - posY w ^ 2) ^ 3)⁻¹ + κ * posX w * (posX w ^ 2 - posY w ^ 2)) :=
        funext fun w ↦ by simp [fU, div_eq_mul_inv]
      rw [hfU_eq]
      have hnum := (hdU.const_mul (8 * γ)).mul ((hdU.pow 2).add ((hdV.pow 2).const_mul 3))
      refine (((hdU.const_mul 2).sub (hnum.mul hdD_inv)).add
        ((hdU.const_mul κ).mul ((hdU.pow 2).sub (hdV.pow 2)))).neg.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun δw ↦ ?_
      simp only [we, posX_mkPhase, posY_mkPhase, projU, projV, EuclideanSpace.proj,
        Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Nat.add_one_sub_one, nsmul_eq_mul,
        Nat.cast_ofNat, pow_one, neg_smul, smul_neg, Function.comp_apply, smul_add,
        neg_add_rev, neg_sub, add_apply, neg_apply, smul_apply, smul_eq_mul, sub_apply]
      rw [show Real.sqrt (2 * ze) = ue from rfl]
      field_simp [hue_ne]; ring_nf
      simp only [hue4, hue8, hue10, hγ_eq, ωPlusSq]; ring
    have hdfV : HasFDerivAt fV ((-Ωminus ^ 2) • projV) we := by
      have hfV_eq : fV = fun w ↦ -(2 * posY w + (8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2)) *
          ((posX w ^ 2 - posY w ^ 2) ^ 3)⁻¹ - κ * posY w * (posX w ^ 2 - posY w ^ 2)) :=
        funext fun w ↦ by simp [fV, div_eq_mul_inv]
      rw [hfV_eq]
      have hnum := (hdV.const_mul (8 * γ)).mul (((hdU.pow 2).const_mul 3).add (hdV.pow 2))
      refine (((hdV.const_mul 2).add (hnum.mul hdD_inv)).sub
        ((hdV.const_mul κ).mul ((hdU.pow 2).sub (hdV.pow 2)))).neg.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun δw ↦ ?_
      simp only [we, posX_mkPhase, posY_mkPhase, projU, projV, EuclideanSpace.proj,
        Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Nat.add_one_sub_one, nsmul_eq_mul,
        Nat.cast_ofNat, pow_one, neg_smul, smul_neg, Function.comp_apply, smul_add,
        neg_sub, sub_apply, add_apply, smul_apply, smul_eq_mul, neg_apply]
      rw [show Real.sqrt (2 * ze) = ue from rfl]
      field_simp [hue_ne]; ring_nf
      simp only [hue4, hue8, hue10, hγ_eq, hΩ_sq]; ring
    have hd_pi1 : HasFDerivAt (fun x : PhaseSpace ↦ ![momX x, momY x])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then projPu else projPv) we :=
      hasFDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
    have hd_pi2 : HasFDerivAt (fun x : PhaseSpace ↦ ![fU x, fV x])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (-ωPlusSq) • projU else (-Ωminus ^ 2) • projV) we :=
      hasFDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
    rw [hev.fderiv_eq]
    exact ((toE2.hasFDerivAt.comp we hd_pi1).prodMk (toE2.hasFDerivAt.comp we hd_pi2)).fderiv
  have hΦ_we : ∀ τ : ℝ, ODE.globalSolution vCut hvK we τ = we := by
    have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ we) (vCut ((fun _ : ℝ ↦ we) t)) t := fun t ↦ by
      rw [hvCut_we]; exact hasDerivAt_const t we
    intro τ; exact (congrFun (ODE.eq_globalSolution vCut hvK hconst) τ).symm
  let S_anti : PhaseSpace →L[ℝ] PhaseSpace := diagFlipCLM 1 (-1) (-1) 1
  let R_time : PhaseSpace →L[ℝ] PhaseSpace := diagFlipCLM 1 1 (-1) (-1)
  have hS_coords : ∀ w : PhaseSpace,
      posX (S_anti w) = posX w ∧ posY (S_anti w) = -posY w ∧
      momX (S_anti w) = -momX w ∧ momY (S_anti w) = momY w := fun w ↦ by
    obtain ⟨c1, c2, c3, c4⟩ := diagFlipCLM_coords 1 (-1) (-1) 1 w
    exact ⟨by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4⟩
  have hR_coords : ∀ w : PhaseSpace,
      posX (R_time w) = posX w ∧ posY (R_time w) = posY w ∧
      momX (R_time w) = -momX w ∧ momY (R_time w) = -momY w := fun w ↦ by
    obtain ⟨c1, c2, c3, c4⟩ := diagFlipCLM_coords 1 1 (-1) (-1) w
    exact ⟨by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4⟩
  have hS_we : S_anti we = we := by
    apply phaseSpace_ext <;> simp [hS_coords, we]
  have hR_we : R_time we = we := by
    apply phaseSpace_ext <;> simp [hR_coords, we]
  have hS_iso : ∀ w, ‖S_anti w‖ = ‖w‖ :=
    diagFlipCLM_isometry (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hR_iso : ∀ w, ‖R_time w‖ = ‖w‖ :=
    diagFlipCLM_isometry (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hflip_vCut : ∀ {S : PhaseSpace →L[ℝ] PhaseSpace} {sV sPu sPv : ℝ},
      (∀ w, posX (S w) = posX w ∧ posY (S w) = sV * posY w ∧
        momX (S w) = sPu * momX w ∧ momY (S w) = sPv * momY w) →
      sV ^ 2 = 1 → sPu = -1 → sPv = -sV → S we = we → (∀ w, ‖S w‖ = ‖w‖) →
      ∀ y ∈ Metric.ball we (r₁ / 4), vCut (S y) = -S (vCut y) := by
    intro S sV sPu sPv hSc hsV hsPu hsPv hSwe hSiso y hy
    have hy' : S y ∈ Metric.ball we (r₁ / 4) := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      calc ‖S y - we‖ = ‖S (y - we)‖ := by rw [map_sub, hSwe]
        _ = ‖y - we‖ := hSiso _
        _ < r₁ / 4 := hy
    have hy_r1 : y ∈ Metric.ball we r₁ := Metric.ball_subset_ball (by linarith) hy
    have hy'_r1 : S y ∈ Metric.ball we r₁ := Metric.ball_subset_ball (by linarith) hy'
    rw [hvCut_eq (S y) (Metric.ball_subset_closedBall hy'),
      hvCut_eq y (Metric.ball_subset_closedBall hy),
      hvDiag_eq (S y) hy'_r1, hvDiag_eq y hy_r1]
    exact diag_vecField_flip hSc hsV hsPu hsPv (hball_safe y hy_r1).1
  refine ⟨r₁, vCut, K, hvK, S_anti, R_time, hr₁, ?_, hΦ_smooth, hΦ_we, ?_,
    diagFlipCLM_invol (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hS_iso, hS_we, hS_coords,
    hflip_vCut (S := S_anti) (sV := -1) (sPu := -1) (sPv := 1)
      (fun w ↦ by
        obtain ⟨a, b, c, d⟩ := hS_coords w; exact ⟨a, by linarith, by linarith, by linarith⟩)
      (by norm_num) rfl (by norm_num) hS_we hS_iso,
    diagFlipCLM_invol (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hR_iso, hR_we, hR_coords,
    hflip_vCut (S := R_time) (sV := 1) (sPu := -1) (sPv := -1)
      (fun w ↦ by
        obtain ⟨a, b, c, d⟩ := hR_coords w; exact ⟨a, by linarith, by linarith, by linarith⟩)
      (by norm_num) rfl (by norm_num) hR_we hR_iso⟩
  · intro w hw
    have hw_r1 : w ∈ Metric.ball we r₁ := Metric.ball_subset_ball (by linarith) hw
    exact ⟨(hvCut_eq w (Metric.ball_subset_closedBall hw)).trans (hvDiag_eq w hw_r1),
      (hball_safe w hw_r1).2⟩
  · intro α τ
    let wInit : ℝ → PhaseSpace := fun ρ ↦ mkPhase (ue + ρ * α) ρ 0 0
    let w : ℝ → PhaseSpace := fun t ↦
      fderiv ℝ (TauCeti.flowOfLipschitz vCut hvK t) we (mkPhase α 1 0 0)
    have hd_init : HasDerivAt wInit (mkPhase α 1 0 0) 0 := by
      have h1 : HasDerivAt (fun ρ : ℝ ↦ ![ue + ρ * α, ρ]) ![α, 1] 0 :=
        hasDerivAt_pi.2 fun i ↦ by
          fin_cases i
          · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const α).const_add ue
          · exact hasDerivAt_id (0 : ℝ)
      refine ((toE2.hasFDerivAt.comp_hasDerivAt 0 h1).prodMk
        (toE2.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_const 0 ![(0 : ℝ), (0 : ℝ)]))).congr_deriv ?_
      apply phaseSpace_ext <;>
        simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
        rfl
    have hdw : ∀ t : ℝ, HasDerivAt w (L_diag (w t)) t := fun t ↦ by
      have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hvK
        (hvCut_smooth.of_le (by simp)) we (mkPhase α 1 0 0) t
      have hflow0 : TauCeti.flowOfLipschitz vCut hvK t we = we := by
        simpa [TauCeti.flowOfLipschitz_apply] using hΦ_we t
      rw [hflow0, hfd_vCut] at hvar; exact hvar
    have hw0 : w 0 = mkPhase α 1 0 0 := by
      have hid : TauCeti.flowOfLipschitz vCut hvK 0 = id := by
        ext x <;> simp [TauCeti.flowOfLipschitz_apply]
      simp [w, hid]
    have hlin_2d : ∀ {p q : PhaseSpace →L[ℝ] ℝ} {c : ℝ},
        (∀ δw, p (L_diag δw) = q δw) → (∀ δw, q (L_diag δw) = c * p δw) →
        ∀ t, HasDerivAt (fun s ↦ (p (w s), q (w s)))
          ((p (w t), q (w t)).2, c * (p (w t), q (w t)).1) t := fun {p q} {c} hpL hqL t ↦
      ((HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.hasFDerivAt (f := p))
        (hdw t)).congr_deriv (hpL (w t))).prodMk
        ((HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.hasFDerivAt (f := q))
          (hdw t)).congr_deriv (hqL (w t)))
    have hprojV : ∀ δw : PhaseSpace, projV (L_diag δw) = projPv δw := fun δw ↦ by
      change posY (L_diag δw) = momY δw; simp [hL_apply]
    have hprojPv : ∀ δw : PhaseSpace, projPv (L_diag δw) = -Ωminus ^ 2 * projV δw := fun δw ↦ by
      change momY (L_diag δw) = -Ωminus ^ 2 * posY δw; simp [hL_apply]
    have hvy : ∀ t : ℝ, (posY (w t), momY (w t)) =
        (Real.cos (Ωminus * t), -Ωminus * Real.sin (Ωminus * t)) := fun t ↦ by
      simpa using linear_oscillator_elliptic_eq (x := fun s ↦ (posY (w s), momY (w s))) (a := 1)
        (by simp [hw0]) (hlin_2d (p := projV) (q := projPv) hprojV hprojPv) t
    have hprojU : ∀ δw : PhaseSpace, projU (L_diag δw) = projPu δw := fun δw ↦ by
      change posX (L_diag δw) = momX δw; simp [hL_apply]
    have hprojPu : ∀ δw : PhaseSpace, projPu (L_diag δw) = -ωPlusSq * projU δw := fun δw ↦ by
      change momX (L_diag δw) = -ωPlusSq * posX δw; simp [hL_apply]
    have hwInit0 : wInit 0 = we := by
      change mkPhase (ue + 0 * α) 0 0 0 = mkPhase ue 0 0 0; rw [zero_mul, add_zero]
    dsimp only
    rw [show deriv (fun ρ ↦ ODE.globalSolution vCut hvK (wInit ρ) τ) 0 = w τ by
      have h0 := deriv_globalSolution_comp_zero hvK hvCut_smooth hd_init τ
      rwa [hwInit0] at h0]
    refine ⟨congrArg Prod.fst (hvy τ), congrArg Prod.snd (hvy τ), ?_, ?_⟩
    · intro ωPlus _ hωsq
      exact congrArg Prod.snd (linear_oscillator_elliptic_eq
        (by simp [hw0] : (posX (w 0), momX (w 0)) = (α, 0))
        (hlin_2d (p := projU) (q := projPu) hprojU
          (fun δw ↦ by rw [hprojPu δw, hωsq])) τ)
    · intro μPlus _ hμsq
      exact congrArg Prod.snd (linear_oscillator_hyperbolic_eq
        (by simp [hw0] : (posX (w 0), momX (w 0)) = (α, 0))
        (hlin_2d (p := projU) (q := projPu) hprojU
          (fun δw ↦ by rw [hprojPu δw, show -ωPlusSq = μPlus ^ 2 from hμsq.symm])) τ)

/-- First-quadrant ($\sigma_1 = \sigma_2 = 1$) shooting and double-reflection construction for the
$e_-$ Lyapunov-center family in rotated diagonal coordinates $(u, v, P_u, P_v)$ around
$w_e = (\sqrt{2 z_e}, 0, 0, 0)$. -/
theorem exists_lyapunov_minus_first_quadrant {γ κ ze : ℝ}
    (heq : 0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0)
    (hΩ : 0 < 8 + 4 * κ * ze)
    (hnonres : ∀ m : ℕ, 8 + 12 * κ * ze ≠ 4 * (m : ℝ) ^ 2 * (8 + 4 * κ * ze)) :
    let Ωminus := Real.sqrt (8 + 4 * κ * ze)
    ∃ (ρ₀ : ℝ) (Tminus : ℝ → ℝ) (wfamily : ℝ → ℝ → PhaseSpace),
      0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tminus ρ) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t, diagRotationInv (wfamily ρ t) ∈ quadrant 1 1) ∧
      (∀ ρ, |ρ| < ρ₀ → momX (wfamily ρ 0) = 0 ∧ momY (wfamily ρ 0) = 0) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        |posX (wfamily ρ 0) - Real.sqrt (2 * ze)| ≤ C * ρ ^ 2 ∧ posY (wfamily ρ 0) = ρ) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        let w := wfamily ρ (3 * Tminus ρ / 4)
        |posX w - Real.sqrt (2 * ze)| ≤ C * ρ ^ 2 ∧
        posY w = 0 ∧ momX w = 0 ∧
        |momY w - Ωminus * ρ| ≤ C * ρ ^ 2) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t,
        HasDerivAt (wfamily ρ)
          (symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) (wfamily ρ t)) t) ∧
      (∀ ρ, |ρ| < ρ₀ → Function.Periodic (wfamily ρ) (Tminus ρ)) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ → |Tminus ρ - 2 * Real.pi / Ωminus| ≤ C * ρ ^ 2) ∧
      Tendsto (fun ρ ↦ wfamily ρ 0) (nhds 0) (nhds (mkPhase (Real.sqrt (2 * ze)) 0 0 0)) := by
  intro Ωminus
  have hΩ_pos : 0 < Ωminus := Real.sqrt_pos.mpr hΩ
  have hΩ_sq : Ωminus ^ 2 = 8 + 4 * κ * ze := Real.sq_sqrt hΩ.le
  let ue : ℝ := Real.sqrt (2 * ze)
  let we : PhaseSpace := mkPhase ue 0 0 0
  let ωPlusSq : ℝ := 8 + 12 * κ * ze
  obtain ⟨r₁, vCut, K, hvK, S_anti, R_time, hr₁, hball_safe, hΦ_smooth, hΦ_we, hlin_sol,
    hS_inv, hS_iso, hS_we, hS_coords, hS_vf, hR_inv, hR_iso, hR_we, hR_coords, hR_vf⟩ :=
    diag_cutoff_flow_and_linearization heq hΩ
  let wInit : ℝ → ℝ → PhaseSpace := fun ρ α ↦ mkPhase (ue + ρ * α) ρ 0 0
  have hwInit_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry wInit) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ![ue + p.1 * p.2, p.1]) :=
      contDiff_pi.2 fun i ↦ by
        fin_cases i
        · exact contDiff_const.add (contDiff_fst.mul contDiff_snd)
        · exact contDiff_fst
    exact (toE2.contDiff.comp h1).prodMk (toE2.contDiff.comp contDiff_const)
  let Φ : ℝ → ℝ → ℝ → PhaseSpace := fun ρ α τ ↦ ODE.globalSolution vCut hvK (wInit ρ α) τ
  have hΦ_uncurry : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) :=
    hΦ_smooth.comp ((hwInit_smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
      contDiff_snd.snd)
  have hΦ0 : ∀ α τ : ℝ, Φ 0 α τ = we := fun α τ ↦ by
    have hw0 : wInit 0 α = we := by simp [wInit, we]
    dsimp [Φ]; rw [hw0]; exact hΦ_we τ
  let τ₀ : ℝ := Real.pi / (2 * Ωminus)
  have hτ₀_pos : 0 < τ₀ := div_pos Real.pi_pos (by positivity)
  obtain ⟨ρ₁, hρ₁, htube⟩ := exists_abs_lt_forall_compact
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (4 * τ₀ + 1))
    (isCompact_Icc.prod isCompact_Icc)
    (P := fun ρ (p : ℝ × ℝ) ↦ ‖Φ ρ p.1 p.2 - we‖ < r₁ / 4)
    (isOpen_lt ((hΦ_uncurry.continuous.sub continuous_const).norm) continuous_const)
    (fun p _ ↦ by simpa [hΦ0 p.1 p.2] using (div_pos hr₁ (by norm_num : (0 : ℝ) < 4)))
  let vFn : ℝ → (ℝ × ℝ) → ℝ := fun ρ p ↦ posY (Φ ρ p.1 p.2)
  let puFn : ℝ → (ℝ × ℝ) → ℝ := fun ρ p ↦ momX (Φ ρ p.1 p.2)
  obtain ⟨Vtilde, hVt_smooth, hv_fac, hVt0⟩ := hadamard_factor (f := vFn)
    (projV.contDiff.comp hΦ_uncurry) (fun p ↦ by simp [vFn, hΦ0 p.1 p.2, we])
  obtain ⟨Putilde, hPut_smooth, hpu_fac, hPut0⟩ := hadamard_factor (f := puFn)
    (projPu.contDiff.comp hΦ_uncurry) (fun p ↦ by simp [puFn, hΦ0 p.1 p.2, we])
  have hΦ_diff : Differentiable ℝ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) :=
    hΦ_uncurry.differentiable (by simp)
  have hVt0_eq : ∀ α τ : ℝ, Vtilde 0 (α, τ) = Real.cos (Ωminus * τ) := fun α τ ↦ by
    rw [hVt0 (α, τ)]
    dsimp [vFn]
    have hd1 : HasDerivAt (fun ρ : ℝ ↦ Φ ρ α τ) (deriv (fun ρ ↦ Φ ρ α τ) 0) 0 :=
      ((hΦ_diff.comp (differentiable_id.prodMk (differentiable_const (α, τ)))) 0).hasDerivAt
    exact ((projV.hasFDerivAt.comp_hasDerivAt 0 hd1).deriv).trans (hlin_sol α τ).1
  have hPut0_eq : ∀ α τ : ℝ, Putilde 0 (α, τ) = momX (deriv (fun ρ ↦ Φ ρ α τ) 0) := fun α τ ↦ by
    rw [hPut0 (α, τ)]
    dsimp [puFn]
    have hd1 : HasDerivAt (fun ρ : ℝ ↦ Φ ρ α τ) (deriv (fun ρ ↦ Φ ρ α τ) 0) 0 :=
      ((hΦ_diff.comp (differentiable_id.prodMk (differentiable_const (α, τ)))) 0).hasDerivAt
    exact (projPu.hasFDerivAt.comp_hasDerivAt 0 hd1).deriv
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (Vtilde q.1 q.2, Putilde q.1 q.2)
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := hVt_smooth.prodMk hPut_smooth
  have hG_cd2 : ContDiffAt ℝ 2 G (0, (0, τ₀)) := (hG_smooth.contDiffAt).of_le (by decide)
  have hG_base : G (0, (0, τ₀)) = (0, 0) := by
    ext
    · dsimp [G]; rw [hVt0_eq 0 τ₀]
      have hpi2 : Ωminus * τ₀ = Real.pi / 2 := by dsimp [τ₀]; field_simp [hΩ_pos.ne']
      simp [hpi2]
    · dsimp [G]; rw [hPut0_eq 0 τ₀]
      rcases lt_trichotomy ωPlusSq 0 with hneg | hzero | hpos
      · have hμ : 0 < Real.sqrt (-ωPlusSq) := Real.sqrt_pos.mpr (by linarith)
        rw [(hlin_sol 0 τ₀).2.2.2 _ hμ (Real.sq_sqrt (by linarith : 0 ≤ -ωPlusSq))]; simp
      · exact False.elim (hnonres 0 (by simpa [ωPlusSq] using hzero))
      · have hω := Real.sqrt_pos.mpr hpos
        rw [(hlin_sol 0 τ₀).2.2.1 _ hω (Real.sq_sqrt hpos.le)]; simp
  have ha_ne : ∃ a : ℝ, a ≠ 0 ∧ ∀ α : ℝ, Putilde 0 (α, τ₀) = a * α := by
    rcases lt_trichotomy ωPlusSq 0 with hneg | hzero | hpos
    · let μPlus := Real.sqrt (-ωPlusSq)
      have hμ_pos : 0 < μPlus := Real.sqrt_pos.mpr (by linarith)
      have hsinh_pos : 0 < Real.sinh (μPlus * τ₀) := Real.sinh_pos_iff.mpr (mul_pos hμ_pos hτ₀_pos)
      refine ⟨μPlus * Real.sinh (μPlus * τ₀), mul_ne_zero hμ_pos.ne' hsinh_pos.ne', fun α ↦ ?_⟩
      rw [hPut0_eq α τ₀, (hlin_sol α τ₀).2.2.2 μPlus hμ_pos (Real.sq_sqrt (by linarith))]; ring
    · exact False.elim (hnonres 0 (by simpa [ωPlusSq] using hzero))
    · let ωPlus := Real.sqrt ωPlusSq
      have hω_pos : 0 < ωPlus := Real.sqrt_pos.mpr hpos
      have hω_sq : ωPlus ^ 2 = ωPlusSq := Real.sq_sqrt hpos.le
      have hsin_ne : Real.sin (ωPlus * τ₀) ≠ 0 := by
        intro hsin0
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
        have hk_pos : 0 < k := by
          by_contra hle; push Not at hle
          have hk0 : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          have hprod : 0 < ωPlus * τ₀ := mul_pos hω_pos hτ₀_pos
          nlinarith [Real.pi_pos]
        let m : ℕ := k.toNat
        have hm_cast : (m : ℝ) = (k : ℝ) := by
          have : (m : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
          exact_mod_cast this
        have hω_eq : ωPlus = 2 * (m : ℝ) * Ωminus := by
          have h1 : ωPlus * (Real.pi / (2 * Ωminus)) = (m : ℝ) * Real.pi := by
            rw [hm_cast]; exact hk.symm
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hΩ_pos.ne', hpi_ne] at h1 ⊢; linarith
        apply hnonres m
        calc 8 + 12 * κ * ze = ωPlusSq := rfl
          _ = ωPlus ^ 2 := hω_sq.symm
          _ = (2 * (m : ℝ) * Ωminus) ^ 2 := by rw [hω_eq]
          _ = 4 * (m : ℝ) ^ 2 * Ωminus ^ 2 := by ring
          _ = 4 * (m : ℝ) ^ 2 * (8 + 4 * κ * ze) := by rw [hΩ_sq]
      refine ⟨-ωPlus * Real.sin (ωPlus * τ₀), mul_ne_zero (neg_ne_zero.mpr hω_pos.ne') hsin_ne,
        fun α ↦ ?_⟩
      rw [hPut0_eq α τ₀, (hlin_sol α τ₀).2.2.1 ωPlus hω_pos hω_sq]; ring
  obtain ⟨a, ha_ne0, hPut0_lin⟩ := ha_ne
  have hG_inv : (fderiv ℝ G (0, (0, τ₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    refine isInvertible_fderiv_inr_antidiag ha_ne0 (neg_ne_zero.mpr hΩ_pos.ne') fun p ↦ ?_
    have hG_diff : Differentiable ℝ G := hG_smooth.differentiable (by simp)
    have hVt_diff : Differentiable ℝ (Function.uncurry Vtilde) :=
      hVt_smooth.differentiable (by simp)
    have hPut_diff : Differentiable ℝ (Function.uncurry Putilde) :=
      hPut_smooth.differentiable (by simp)
    have hfst : (fderiv ℝ G (0, (0, τ₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p =
        (fderiv ℝ (Function.uncurry Vtilde) (0, (0, τ₀)) (0, p),
         fderiv ℝ (Function.uncurry Putilde) (0, (0, τ₀)) (0, p)) := by
      have hp : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), ((0 : ℝ), τ₀) + t • p)) (0, p) 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).prodMk
          (((hasDerivAt_const 0 ((0 : ℝ), τ₀)).add
            ((hasDerivAt_id (0 : ℝ)).smul_const p)).congr_deriv (by simp))
      have hpt : ((0 : ℝ), ((0 : ℝ), τ₀) + (0 : ℝ) • p) = (0, (0, τ₀)) := by simp
      have hG0 : HasFDerivAt G (fderiv ℝ G (0, (0, τ₀)))
          ((0 : ℝ), ((0 : ℝ), τ₀) + (0 : ℝ) • p) := by
        rw [hpt]; exact (hG_diff (0, (0, τ₀))).hasFDerivAt
      have hVt0' : HasFDerivAt (Function.uncurry Vtilde)
          (fderiv ℝ (Function.uncurry Vtilde) (0, (0, τ₀)))
          ((0 : ℝ), ((0 : ℝ), τ₀) + (0 : ℝ) • p) := by
        rw [hpt]; exact (hVt_diff (0, (0, τ₀))).hasFDerivAt
      have hPut0' : HasFDerivAt (Function.uncurry Putilde)
          (fderiv ℝ (Function.uncurry Putilde) (0, (0, τ₀)))
          ((0 : ℝ), ((0 : ℝ), τ₀) + (0 : ℝ) • p) := by
        rw [hpt]; exact (hPut_diff (0, (0, τ₀))).hasFDerivAt
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp _ hG0).comp_hasDerivAt 0 hp
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _ hG0).comp_hasDerivAt 0 hp
      ext
      · simpa using h1.unique (hVt0'.comp_hasDerivAt 0 hp)
      · simpa using h2.unique (hPut0'.comp_hasDerivAt 0 hp)
    rw [hfst]
    have hVt_α : fderiv ℝ (Function.uncurry Vtilde) (0, (0, τ₀)) (0, (1, 0)) = 0 :=
      partial_snd_zero_eq_zero hVt_diff (y₀ := (0, τ₀)) (v := (1, 0))
        (c := Real.cos (Ωminus * τ₀)) fun α ↦ by simpa using hVt0_eq α τ₀
    have hVt_τ : fderiv ℝ (Function.uncurry Vtilde) (0, (0, τ₀)) (0, (0, 1)) = -Ωminus := by
      refine partial_snd_zero_eq_deriv hVt_diff ?_
      rw [show (fun t : ℝ ↦ Vtilde 0 ((0, τ₀) + t • (0, 1))) =
          fun t ↦ Real.cos (Ωminus * (τ₀ + t)) from
        funext fun t ↦ by simpa using hVt0_eq 0 (τ₀ + t)]
      refine ((Real.hasDerivAt_cos (Ωminus * (τ₀ + 0))).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_add τ₀).const_mul Ωminus)).congr_deriv ?_
      have hpi2 : Ωminus * (τ₀ + 0) = Real.pi / 2 := by
        rw [add_zero]; dsimp [τ₀]; field_simp [hΩ_pos.ne']
      rw [hpi2, Real.sin_pi_div_two]; ring
    have hPut_α : fderiv ℝ (Function.uncurry Putilde) (0, (0, τ₀)) (0, (1, 0)) = a := by
      refine partial_snd_zero_eq_deriv hPut_diff ?_
      rw [show (fun α : ℝ ↦ Putilde 0 ((0, τ₀) + α • (1, 0))) = fun α ↦ a * α from
        funext fun α ↦ by simpa using hPut0_lin α]
      exact ((hasDerivAt_id (0 : ℝ)).const_mul a).congr_deriv (by ring)
    have hPut_τ : fderiv ℝ (Function.uncurry Putilde) (0, (0, τ₀)) (0, (0, 1)) = 0 :=
      partial_snd_zero_eq_zero hPut_diff (y₀ := (0, τ₀)) (v := (0, 1)) (c := 0) fun t ↦ by
        have harg : ((0, τ₀) + t • ((0 : ℝ), (1 : ℝ))) = (0, τ₀ + t) := by ext <;> simp
        simp only [harg, hPut0_eq 0 (τ₀ + t)]
        rcases lt_trichotomy ωPlusSq 0 with hneg | hzero | hpos
        · have hμ : 0 < Real.sqrt (-ωPlusSq) := Real.sqrt_pos.mpr (by linarith)
          rw [(hlin_sol 0 (τ₀ + t)).2.2.2 _ hμ (Real.sq_sqrt (by linarith))]; simp
        · exact False.elim (hnonres 0 (by simpa [ωPlusSq] using hzero))
        · have hω := Real.sqrt_pos.mpr hpos
          rw [(hlin_sol 0 (τ₀ + t)).2.2.1 _ hω (Real.sq_sqrt hpos.le)]; simp
    have h0p : ((0 : ℝ), p) = p.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        p.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
    ext
    · dsimp; rw [h0p, map_add, map_smul, map_smul, hVt_α, hVt_τ]; ring
    · dsimp; rw [h0p, map_add, map_smul, map_smul, hPut_α, hPut_τ]; ring
  let ψ : ℝ → ℝ × ℝ := hG_cd2.implicitFunction (by decide) hG_inv
  have hψ0 : ψ 0 = (0, τ₀) := hG_cd2.implicitFunction_apply_self (by decide) hG_inv
  have hψ_cd2 : ContDiffAt ℝ 2 ψ 0 := hG_cd2.contDiffAt_implicitFunction (by decide) hG_inv
  have hev_G : ∀ᶠ ρ in nhds (0 : ℝ), G (ρ, ψ ρ) = (0, 0) := by
    simpa [hG_base] using hG_cd2.eventually_apply_implicitFunction (by decide) hG_inv
  have hev_iff : ∀ᶠ q in nhds ((0 : ℝ), ((0 : ℝ), τ₀)), G q = (0, 0) ↔ ψ q.1 = q.2 := by
    simpa [hG_base] using hG_cd2.eventually_apply_eq_iff_implicitFunction (by decide) hG_inv
  let αMinus : ℝ → ℝ := fun ρ ↦ (ψ ρ).1
  let τMinus : ℝ → ℝ := fun ρ ↦ (ψ ρ).2
  have hα0 : αMinus 0 = 0 := congrArg Prod.fst hψ0
  have hτ0 : τMinus 0 = τ₀ := congrArg Prod.snd hψ0
  have hα_cd2 : ContDiffAt ℝ 2 αMinus 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hψ_cd2
  have hτ_cd2 : ContDiffAt ℝ 2 τMinus 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hψ_cd2
  have hev_all : ∀ᶠ ρ in nhds (0 : ℝ),
      |ρ| < ρ₁ ∧ |αMinus ρ| < 1 ∧ 0 < τMinus ρ ∧ 4 * τMinus ρ < 4 * τ₀ + 1 ∧
      Vtilde ρ (αMinus ρ, τMinus ρ) = 0 ∧ Putilde ρ (αMinus ρ, τMinus ρ) = 0 := by
    have h1 : ∀ᶠ ρ in nhds (0 : ℝ), |ρ| < ρ₁ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ₁] with ρ hρ
      simpa [Metric.mem_ball, Real.dist_eq] using hρ
    have h2 : ∀ᶠ ρ in nhds (0 : ℝ), ψ ρ ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo 0 (τ₀ + 1 / 4) := by
      refine hψ_cd2.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_)
      rw [hψ0]; exact ⟨by norm_num, ⟨hτ₀_pos, by linarith⟩⟩
    filter_upwards [h1, h2, hev_G] with ρ hρ1 hρ2 hρ3
    refine ⟨hρ1, abs_lt.mpr hρ2.1, hρ2.2.1, by linarith [hρ2.2.2],
      congrArg Prod.fst hρ3, congrArg Prod.snd hρ3⟩
  have hfull_props : ∀ ρ : ℝ,
      |ρ| < ρ₁ ∧ |αMinus ρ| < 1 ∧ 0 < τMinus ρ ∧ 4 * τMinus ρ < 4 * τ₀ + 1 ∧
      Vtilde ρ (αMinus ρ, τMinus ρ) = 0 ∧ Putilde ρ (αMinus ρ, τMinus ρ) = 0 →
      (∀ t : ℝ, Φ ρ (αMinus ρ) t ∈ Metric.ball we (r₁ / 4)) ∧
      Function.Periodic (Φ ρ (αMinus ρ)) (4 * τMinus ρ) ∧
      Φ ρ (αMinus ρ) (2 * τMinus ρ) = wInit (-ρ) (-αMinus ρ) ∧
      Φ ρ (αMinus ρ) (3 * τMinus ρ) = R_time (Φ ρ (αMinus ρ) (τMinus ρ)) := by
    intro ρ ⟨hρ1, hα1, hτpos, h4τlt, hVtρ, hPutρ⟩
    have hv0 : posY (Φ ρ (αMinus ρ) (τMinus ρ)) = 0 := by
      change vFn ρ (αMinus ρ, τMinus ρ) = 0; rw [hv_fac, hVtρ, mul_zero]
    have hpu0 : momX (Φ ρ (αMinus ρ) (τMinus ρ)) = 0 := by
      change puFn ρ (αMinus ρ, τMinus ρ) = 0; rw [hpu_fac, hPutρ, mul_zero]
    have hS_mid : S_anti (Φ ρ (αMinus ρ) (τMinus ρ)) = Φ ρ (αMinus ρ) (τMinus ρ) := by
      obtain ⟨s1, s2, s3, s4⟩ := hS_coords (Φ ρ (αMinus ρ) (τMinus ρ))
      apply phaseSpace_ext <;> simp [s1, s2, s3, s4, hv0, hpu0]
    have hball_seg1 : ∀ t ∈ Set.Icc (0 : ℝ) (τMinus ρ),
        ODE.globalSolution vCut hvK (wInit ρ (αMinus ρ)) t ∈ Metric.ball we (r₁ / 4) :=
      fun t ht ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        exact htube ρ hρ1 (αMinus ρ, t)
          ⟨⟨le_of_lt (abs_lt.mp hα1).1, le_of_lt (abs_lt.mp hα1).2⟩,
           ⟨ht.1, by linarith [ht.2, hτpos, h4τlt]⟩⟩
    obtain ⟨_, hball_2τ, h2τ_eq⟩ := quarter_to_half_reversal hvK S_anti hS_iso hτpos hS_we
      hball_seg1 hS_mid hS_vf
    have h2τ_wInit : Φ ρ (αMinus ρ) (2 * τMinus ρ) = wInit (-ρ) (-αMinus ρ) := by
      calc Φ ρ (αMinus ρ) (2 * τMinus ρ) = S_anti (Φ ρ (αMinus ρ) 0) := h2τ_eq
        _ = S_anti (wInit ρ (αMinus ρ)) := by simp [Φ]
        _ = wInit (-ρ) (-αMinus ρ) := by
          obtain ⟨s1, s2, s3, s4⟩ := hS_coords (wInit ρ (αMinus ρ))
          apply phaseSpace_ext <;> simp [s1, s2, s3, s4, wInit]
    have hR_mid : R_time (Φ ρ (αMinus ρ) (2 * τMinus ρ)) = Φ ρ (αMinus ρ) (2 * τMinus ρ) := by
      rw [h2τ_wInit]; apply phaseSpace_ext <;> simp [hR_coords, wInit]
    have hR_init : R_time (wInit ρ (αMinus ρ)) = wInit ρ (αMinus ρ) := by
      apply phaseSpace_ext <;> simp [hR_coords, wInit]
    obtain ⟨hper2, hall_ball, hrefl2⟩ := periodic_of_halfPeriod_reversal hvK R_time hR_inv hR_iso
      (mul_pos (by norm_num) hτpos) hR_init hR_we hball_2τ hR_mid hR_vf
    have hper4 : Function.Periodic (Φ ρ (αMinus ρ)) (4 * τMinus ρ) := by
      rwa [show 2 * (2 * τMinus ρ) = 4 * τMinus ρ by ring] at hper2
    have h3τ : Φ ρ (αMinus ρ) (3 * τMinus ρ) = R_time (Φ ρ (αMinus ρ) (τMinus ρ)) := by
      have h := hrefl2 (τMinus ρ)
      rwa [show 2 * (2 * τMinus ρ) - τMinus ρ = 3 * τMinus ρ by ring] at h
    exact ⟨hall_ball, hper4, h2τ_wInit, h3τ⟩
  have hev_symm : ∀ᶠ ρ in nhds (0 : ℝ), ψ (-ρ) = (-αMinus ρ, τMinus ρ) := by
    have htend :
        Tendsto (fun ρ : ℝ ↦ (-ρ, (-αMinus ρ, τMinus ρ))) (nhds 0) (nhds (0, (0, τ₀))) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ -ρ) (nhds 0) (nhds 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      have h2 : Tendsto (fun ρ : ℝ ↦ -αMinus ρ) (nhds 0) (nhds 0) := by
        convert hα_cd2.continuousAt.neg.tendsto using 1; simp [hα0]
      exact h1.prodMk_nhds (h2.prodMk_nhds (by simpa [hτ0] using hτ_cd2.continuousAt.tendsto))
    filter_upwards [hev_all, htend.eventually hev_iff] with ρ hρ hiff
    rw [← hiff]
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp [hα0, hτ0, hG_base]
    · have hneg_ne : -ρ ≠ 0 := neg_ne_zero.mpr hρ0
      obtain ⟨_, _, h2τ_wInit, h3τ⟩ := hfull_props ρ hρ
      have hstep : Φ (-ρ) (-αMinus ρ) (τMinus ρ) = Φ ρ (αMinus ρ) (3 * τMinus ρ) := by
        calc Φ (-ρ) (-αMinus ρ) (τMinus ρ) =
              ODE.globalSolution vCut hvK (Φ ρ (αMinus ρ) (2 * τMinus ρ)) (τMinus ρ) := by
                simp [Φ, h2τ_wInit]
          _ = Φ ρ (αMinus ρ) (2 * τMinus ρ + τMinus ρ) :=
              (ODE.globalSolution_add vCut hvK (wInit ρ (αMinus ρ)) _ _).symm
          _ = Φ ρ (αMinus ρ) (3 * τMinus ρ) := by ring_nf
      have hv_3τ : posY (Φ (-ρ) (-αMinus ρ) (τMinus ρ)) = 0 := by
        rw [hstep, h3τ, (hR_coords _).2.1]
        change vFn ρ (αMinus ρ, τMinus ρ) = 0
        rw [hv_fac, hρ.2.2.2.2.1, mul_zero]
      have hpu_3τ : momX (Φ (-ρ) (-αMinus ρ) (τMinus ρ)) = 0 := by
        rw [hstep, h3τ, (hR_coords _).2.2.1, neg_eq_zero]
        change puFn ρ (αMinus ρ, τMinus ρ) = 0
        rw [hpu_fac, hρ.2.2.2.2.2, mul_zero]
      have hVt_neg : Vtilde (-ρ) (-αMinus ρ, τMinus ρ) = 0 := by
        have hfac := hv_fac (-ρ) (-αMinus ρ, τMinus ρ)
        change posY (Φ (-ρ) (-αMinus ρ) (τMinus ρ)) = _ at hfac
        rw [hv_3τ] at hfac; exact (mul_eq_zero.mp hfac.symm).resolve_left hneg_ne
      have hPut_neg : Putilde (-ρ) (-αMinus ρ, τMinus ρ) = 0 := by
        have hfac := hpu_fac (-ρ) (-αMinus ρ, τMinus ρ)
        change momX (Φ (-ρ) (-αMinus ρ) (τMinus ρ)) = _ at hfac
        rw [hpu_3τ] at hfac; exact (mul_eq_zero.mp hfac.symm).resolve_left hneg_ne
      ext <;> simp [G, hVt_neg, hPut_neg]
  have hev_τ_even : ∀ᶠ ρ in nhds (0 : ℝ), τMinus (-ρ) = τMinus ρ :=
    hev_symm.mono fun ρ hρ ↦ show (ψ (-ρ)).2 = (-αMinus ρ, τMinus ρ).2 from congrArg Prod.snd hρ
  have hdτ0 : deriv τMinus 0 = 0 := deriv_even_zero hτ_cd2 hev_τ_even
  let U_sec : ℝ → ℝ := fun ρ ↦ posX (Φ ρ (αMinus ρ) (3 * τMinus ρ))
  let Pv_sec : ℝ → ℝ := fun ρ ↦ momY (Φ ρ (αMinus ρ) (3 * τMinus ρ))
  have hpath3 : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (ρ, (αMinus ρ, 3 * τMinus ρ))) 0 :=
    contDiffAt_id.prodMk (hα_cd2.prodMk (contDiffAt_const.mul hτ_cd2))
  have hΦ3_cd2 : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ Φ ρ (αMinus ρ) (3 * τMinus ρ)) 0 :=
    (hΦ_uncurry.contDiffAt).of_le (by decide) |>.comp 0 hpath3
  have hdPv_sec0 : deriv Pv_sec 0 = Ωminus := by
    have hd_path : HasDerivAt (fun ρ : ℝ ↦ (ρ, (αMinus ρ, 3 * τMinus ρ)))
        (1, (deriv αMinus 0, 3 * deriv τMinus 0)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk
        ((hα_cd2.differentiableAt (by decide)).hasDerivAt.prodMk
          ((hτ_cd2.differentiableAt (by decide)).hasDerivAt.const_mul 3))
    have hd_comp : HasDerivAt (fun ρ : ℝ ↦ Φ ρ (αMinus ρ) (3 * τMinus ρ))
        (fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) (0, (0, 3 * τ₀))
          (1, (deriv αMinus 0, 0))) 0 := by
      have hd_at :=
        (hΦ_diff ((0 : ℝ), (αMinus 0, 3 * τMinus 0))).hasFDerivAt.comp_hasDerivAt 0 hd_path
      rw [hα0, hτ0, hdτ0, mul_zero] at hd_at; exact hd_at
    refine (projPv.hasFDerivAt.comp_hasDerivAt 0 hd_comp).deriv.trans ?_
    have hvec_decomp : ((1 : ℝ), (deriv αMinus 0, (0 : ℝ))) =
        ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + deriv αMinus 0 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      ext <;> simp
    rw [hvec_decomp, map_add, map_smul, map_add, map_smul, smul_eq_mul]
    have hfd_ρ : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) (0, (0, 3 * τ₀))
        (1, (0, 0)) = deriv (fun ρ ↦ Φ ρ 0 (3 * τ₀)) 0 := by
      have h2 := (hΦ_diff (0, (0, 3 * τ₀))).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 ((0 : ℝ), 3 * τ₀)))
      have h3 : HasDerivAt (fun ρ ↦ Φ ρ 0 (3 * τ₀)) (deriv (fun ρ ↦ Φ ρ 0 (3 * τ₀)) 0) 0 :=
        ((hΦ_diff.comp (differentiable_id.prodMk
          (differentiable_const ((0 : ℝ), 3 * τ₀)))) 0).hasDerivAt
      exact h2.unique h3
    have hfd_α : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) (0, (0, 3 * τ₀))
        (0, (1, 0)) = 0 := by
      have h2 := (hΦ_diff (0, (0, 3 * τ₀))).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (3 * τ₀))))
      simp only [id_eq] at h2
      have hconst : ((fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2.1 q.2.2) ∘
          fun α : ℝ ↦ ((0 : ℝ), (α, 3 * τ₀))) = fun _ ↦ we := funext fun α ↦ hΦ0 α (3 * τ₀)
      rw [hconst] at h2; exact h2.unique (hasDerivAt_const 0 we)
    rw [hfd_ρ, hfd_α, map_zero, mul_zero, add_zero]
    change momY (deriv (fun ρ ↦ Φ ρ 0 (3 * τ₀)) 0) = Ωminus
    rw [(hlin_sol 0 (3 * τ₀)).2.1]
    have h3pi2 : Ωminus * (3 * τ₀) = Real.pi / 2 + Real.pi := by
      dsimp [τ₀]; field_simp [hΩ_pos.ne']; ring
    rw [h3pi2, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hU_cd2 : ContDiffAt ℝ 2 U_sec 0 := projU.contDiff.contDiffAt.comp 0 hΦ3_cd2
  have hPv_cd2 : ContDiffAt ℝ 2 Pv_sec 0 := projPv.contDiff.contDiffAt.comp 0 hΦ3_cd2
  obtain ⟨r_α, hr_α, C_α, hC_α, hα_quad⟩ :=
    exists_quad_bound_of_contDiffAt hα_cd2 hα0 (rfl : deriv αMinus 0 = deriv αMinus 0)
  obtain ⟨r_τ, hr_τ, C_τ, hC_τ, hτ_quad⟩ :=
    exists_quad_bound_of_even_contDiffAt hτ_cd2 hτ0 hev_τ_even
  obtain ⟨r_U, hr_U, C_U, hC_U, hU_quad⟩ :=
    exists_quad_bound_of_even_contDiffAt hU_cd2 (c := ue)
      (by simp [U_sec, hα0, hτ0, hΦ0, we]) (by
        filter_upwards [hev_all, hev_symm] with ρ hρ hsym
        obtain ⟨_, hper4, h2τ_wInit, h3τ⟩ := hfull_props ρ hρ
        have hα_neg : αMinus (-ρ) = -αMinus ρ :=
          show (ψ (-ρ)).1 = (-αMinus ρ, τMinus ρ).1 from congrArg Prod.fst hsym
        have hτ_neg : τMinus (-ρ) = τMinus ρ :=
          show (ψ (-ρ)).2 = (-αMinus ρ, τMinus ρ).2 from congrArg Prod.snd hsym
        have h5τ : Φ (-ρ) (-αMinus ρ) (3 * τMinus ρ) = Φ ρ (αMinus ρ) (τMinus ρ) := by
          calc Φ (-ρ) (-αMinus ρ) (3 * τMinus ρ) =
                ODE.globalSolution vCut hvK (Φ ρ (αMinus ρ) (2 * τMinus ρ)) (3 * τMinus ρ) := by
                  simp [Φ, h2τ_wInit]
            _ = Φ ρ (αMinus ρ) (2 * τMinus ρ + 3 * τMinus ρ) :=
                (ODE.globalSolution_add vCut hvK (wInit ρ (αMinus ρ)) _ _).symm
            _ = Φ ρ (αMinus ρ) (τMinus ρ + 4 * τMinus ρ) := by ring_nf
            _ = Φ ρ (αMinus ρ) (τMinus ρ) := hper4 (τMinus ρ)
        dsimp [U_sec]; rw [hα_neg, hτ_neg, h5τ, h3τ, (hR_coords _).1])
  obtain ⟨r_Pv, hr_Pv, C_Pv, hC_Pv, hPv_quad⟩ :=
    exists_quad_bound_of_contDiffAt hPv_cd2 (c := 0)
      (by simp [Pv_sec, hα0, hτ0, hΦ0, we]) hdPv_sec0
  obtain ⟨r_ev, hr_ev, hball_ev⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  let ρ₀ := min (min r_α 1) (min r_τ (min r_U (min r_Pv r_ev)))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hr_α zero_lt_one)
    (lt_min hr_τ (lt_min hr_U (lt_min hr_Pv hr_ev)))
  have hmem_ev : ∀ {ρ : ℝ}, |ρ| < ρ₀ → ρ ∈ Metric.ball (0 : ℝ) r_ev := fun hρ ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨ρ₀, fun ρ ↦ 4 * τMinus ρ, fun ρ t ↦ Φ ρ (αMinus ρ) t, hρ₀,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; linarith [(hball_ev ρ (hmem_ev hρ)).2.2.1]
  · intro ρ hρ t; exact (hball_safe _ ((hfull_props ρ (hball_ev ρ (hmem_ev hρ))).1 t)).2
  · intro ρ _; simp [Φ, wInit]
  · refine ⟨|deriv αMinus 0| + C_α, by positivity, fun ρ hρ ↦ ?_⟩
    have hα_b := hα_quad ρ (hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hα_abs : |αMinus ρ| ≤ (|deriv αMinus 0| + C_α) * |ρ| := by
      simpa only [sub_zero] using quad_to_lin_bound hC_α.le hα_b
        (hρ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine ⟨?_, by simp [Φ, wInit]⟩
    calc |posX (Φ ρ (αMinus ρ) 0) - Real.sqrt (2 * ze)| = |ρ| * |αMinus ρ| := by
          simp [Φ, wInit, ue, abs_mul]
      _ ≤ |ρ| * ((|deriv αMinus 0| + C_α) * |ρ|) := mul_le_mul_of_nonneg_left hα_abs (abs_nonneg ρ)
      _ = (|deriv αMinus 0| + C_α) * ρ ^ 2 := by
          rw [← mul_assoc, mul_comm |ρ|, mul_assoc, ← sq, sq_abs]
  · refine ⟨max C_U C_Pv, lt_of_lt_of_le hC_U (le_max_left _ _), fun ρ hρ ↦ ?_⟩
    have hGρ := (hball_ev ρ (hmem_ev hρ)).2.2.2.2
    have h3τ := (hfull_props ρ (hball_ev ρ (hmem_ev hρ))).2.2.2
    have h4div : 3 * (4 * τMinus ρ) / 4 = 3 * τMinus ρ := by ring
    dsimp only; rw [h4div]
    have hv0 : posY (Φ ρ (αMinus ρ) (τMinus ρ)) = 0 := by
      change vFn ρ (αMinus ρ, τMinus ρ) = 0; rw [hv_fac, hGρ.1, mul_zero]
    have hpu0 : momX (Φ ρ (αMinus ρ) (τMinus ρ)) = 0 := by
      change puFn ρ (αMinus ρ, τMinus ρ) = 0; rw [hpu_fac, hGρ.2, mul_zero]
    have hPvb := hPv_quad ρ (hρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
    dsimp [Pv_sec] at hPvb; simp only [zero_add] at hPvb
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hU_quad ρ (hρ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ))
    · rw [h3τ, (hR_coords _).2.1]; exact hv0
    · rw [h3τ, (hR_coords _).2.2.1, hpu0, neg_zero]
    · exact hPvb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ρ))
  · intro ρ hρ t
    have hall := (hfull_props ρ (hball_ev ρ (hmem_ev hρ))).1 t
    have hsol := ODE.hasDerivAt_globalSolution vCut hvK (wInit ρ (αMinus ρ)) t
    rw [(hball_safe _ hall).1] at hsol; exact hsol
  · intro ρ hρ; exact (hfull_props ρ (hball_ev ρ (hmem_ev hρ))).2.1
  · refine ⟨4 * C_τ, by positivity, fun ρ hρ ↦ ?_⟩
    have hτb := hτ_quad ρ (hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc |4 * τMinus ρ - 2 * Real.pi / Ωminus| = 4 * |τMinus ρ - τ₀| := by
          rw [show 4 * τMinus ρ - 2 * Real.pi / Ωminus = 4 * (τMinus ρ - τ₀) by
            dsimp [τ₀]; field_simp [hΩ_pos.ne']; ring, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 4 * (C_τ * ρ ^ 2) := mul_le_mul_of_nonneg_left hτb (by norm_num)
      _ = (4 * C_τ) * ρ ^ 2 := by ring
  · have hinit_cont : ContinuousAt (fun ρ : ℝ ↦ wInit ρ (αMinus ρ)) 0 :=
      (hwInit_smooth.continuous.tendsto (0, αMinus 0)).comp
        (continuousAt_id.prodMk hα_cd2.continuousAt)
    have ht := hinit_cont.tendsto
    rw [show wInit 0 (αMinus 0) = mkPhase (Real.sqrt (2 * ze)) 0 0 0 by simp [wInit, hα0, ue]] at ht
    simpa [Φ] using ht

end Papers.arxiv_2606_22322
