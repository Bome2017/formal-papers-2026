module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Henry Alston, Thibault
   Bertrand, "Finite-Time Optimal Control by Noisy Traps", arXiv:2605.06424 (v1),
   https://arxiv.org/abs/2605.06424v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2605_06424.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Optimal Stiffening and Softening Control by Noisy Harmonic Traps

This module formalizes Section 3 of `arXiv:2605.06424v1` ("Finite-Time Optimal Control by Noisy
Traps" by Luca Cocconi, Henry Alston, and Thibault Bertrand), where the trap center is fixed at the
origin and the mean stiffness `λ(t)` is driven from `λ₀` to `λ_T` under zero-mean fast Markovian
stiffness fluctuations of variance `σ_k²`:
1. Fast-switching variance ODE `w' = -2 λ w + 2 D`, equivalence with centered
   `SolvesTransportMomentODEs`, integration-by-parts reduction from `stiffeningTotalWork` to
   `stiffeningReducedWork`, and pointwise Euler-Lagrange equation via `TauCeti.eulerLagrange1D`.
2. Hyperbolic-cosine ansatz `stiffeningCoshSol`, Euler-Lagrange stationarity, and closed-form mean
   work `stiffeningWorkCosh`.
3. Large-`c` exponential limit `stiffeningExpSol` and `stiffeningWorkInfty`, global variational
   lower bound establishing the two-parameter infimum reduction, unconstrained optimal duration
   `unconstrainedOptimalStiffeningDuration` with zero-time collapse above `criticalStiffeningNoise`,
   and small-`T` asymptotic expansion.
4. End-point-constrained problem `w(T) = D / λ_T`, `cosh`-ansatz solvability via
   `stiffeningConstrainedParam` strictly above `stiffeningMinDuration`, full positive BVP solution
   `stiffeningBVPSol` for all `T > 0`, closed-form `constrainedStiffeningWork`, and strict unique
   global minimum at `T_min`.

## Main declarations

* Variance ODE, work reduction, and Euler-Lagrange: `SolvesStiffeningVarianceODE`,
  `stiffeningInteriorWork`, `stiffeningTotalWork`, `stiffeningReducedWork`,
  `stiffeningTotalWork_eq_stiffeningReducedWork`, `eulerLagrange1D_stiffening_eq`,
  `eulerLagrange1D_stiffening_eq_zero_iff`.
* Hyperbolic-cosine ansatz and work: `stiffeningCoshSol`, `stiffeningBoundaryF`,
  `stiffeningActionS`, `stiffeningWorkCosh`, `stiffeningReducedWork_coshSol`.
* Large-`c` limit and unconstrained optimization: `stiffeningExpSol`, `stiffeningWorkInfty`,
  `exists_stiffeningWorkInfty_le_stiffeningReducedWork`,
  `iInf_stiffeningWorkCosh_eq_iInf_stiffeningWorkInfty`, `criticalStiffeningNoise`,
  `unconstrainedOptimalStiffeningDuration`, `stiffeningWorkInfty_smallT_isBigO`.
* End-point-constrained optimization and discrepancy: `stiffeningMinDuration`,
  `stiffeningConstrainedParam`, `stiffeningBVPSol`,
  `stiffening_cosh_ansatz_discrepancy_counterexample`, `constrainedStiffeningWork`,
  `constrainedStiffeningWork_le_stiffeningReducedWork`,
  `constrainedStiffeningWork_gt_of_ne_minDuration`.

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Section 3
  (`\label{sec:stiffening}`, lines 341–439): `\label{eq:w_stiff_fast}`, and
  `\label{fig:stiffening}`.

## Formalization Notes

* Statement discrepancy / formalization note on `\label{eq:sol_EL_stiff}` and
  `\label{eq:constrained_opT_stiff}` (`arXiv:2605.06424v1`, `main_rework.tex`, lines 371–376 and
  427–437): the hyperbolic-cosine family
  `w_c(t) = D cosh²[σ_k(t - 2c)] / (λ₀ cosh²(2c σ_k))` parameterizes only those positive solutions
  of `w'² - 2 w'' w + 4 σ_k² w² = 0` with `w(0) = D / λ₀` that satisfy `|w'(0)| < 2 σ_k w(0)`.
  Consequently, imposing `w_c(T) = D / λ_T` admits a real parameter `c` (given via `Real.artanh`)
  if and only if `T > T_min = ln(λ_T / λ₀) / (2 σ_k)`, whereas the Euler-Lagrange ODE itself admits
  the smooth strictly positive boundary-value solution
  `w(t) = ((√(D/λ₀) sinh(σ_k(T - t)) + √(D/λ_T) sinh(σ_k t)) / sinh(σ_k T))²` for every `T > 0`
  (including `0 < T ≤ T_min`, witnessed at `D = 1, λ₀ = 1, λ_T = 3, σ_k = 1, T = ln 3 / 4` by
  `stiffening_cosh_ansatz_discrepancy_counterexample`), and minimizing the resulting constrained
  mean work over all `T > 0` yields the strict unique global minimum `T* = T_min` analytically. -/

public section

namespace Papers.arxiv_2605_06424

open Filter MeasureTheory Set Asymptotics
open scoped ContDiff Interval Topology

private lemma integral_congr_Ioo {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Set.Ioo 0 T, f t = g t) :
    (∫ t in (0 : ℝ)..T, f t) = ∫ t in (0 : ℝ)..T, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton T)] with t ht hmem
  rw [Set.uIoc_of_le hT] at hmem
  exact h t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

/-! ### 1. Fast-switching variance ODE, boundary-jump work, and Euler-Lagrange equation -/

/-- Predicate expressing that the positional variance `w` solves the fast-switching stiffening ODE
`w'(t) = -2 λ(t) w(t) + 2 D` on a time domain `s` when the trap center is fixed at the origin and
the stiffness fluctuations have zero mean. -/
def SolvesStiffeningVarianceODE (lam : ℝ → ℝ) (D : ℝ) (w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt w (-2 * lam t * w t + 2 * D) t

lemma solvesStiffeningVarianceODE_def (lam : ℝ → ℝ) (D : ℝ) (w : ℝ → ℝ) (s : Set ℝ) :
    SolvesStiffeningVarianceODE lam D w s ↔
      ∀ t ∈ s, HasDerivAt w (-2 * lam t * w t + 2 * D) t := by rfl

@[simp]
lemma solvesStiffeningVarianceODE_iff {lam : ℝ → ℝ} {D : ℝ} {w : ℝ → ℝ} {s : Set ℝ} :
    SolvesStiffeningVarianceODE lam D w s ↔
      ∀ t ∈ s, HasDerivAt w (-2 * lam t * w t + 2 * D) t := by rfl

/-- When the trap center and mean position vanish identically, `SolvesStiffeningVarianceODE`
coincides with `SolvesTransportMomentODEs` with stiffness protocol `lam`. -/
theorem solvesStiffeningVarianceODE_iff_solvesTransportMomentODEs
    (lam : ℝ → ℝ) (D : ℝ) (w : ℝ → ℝ) (s : Set ℝ) :
    SolvesStiffeningVarianceODE lam D w s ↔
      SolvesTransportMomentODEs lam (fun _ ↦ 0) D (fun _ ↦ 0) w s := by
  rw [solvesStiffeningVarianceODE_iff, solvesTransportMomentODEs_iff]
  refine ⟨fun hw ↦ ⟨fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ),
    fun t ht ↦ by simpa using hw t ht⟩, fun ⟨_, hw⟩ t ht ↦ by simpa using hw t ht⟩

/-- Along any nonvanishing variance trajectory solving `SolvesStiffeningVarianceODE`, the stiffness
protocol is uniquely determined by `λ(t) = (2 D - w'(t)) / (2 w(t))`. -/
theorem SolvesStiffeningVarianceODE.lam_eq {lam : ℝ → ℝ} {D : ℝ} {w : ℝ → ℝ} {s : Set ℝ}
    (hODE : SolvesStiffeningVarianceODE lam D w s) {t : ℝ} (ht : t ∈ s) (hw : w t ≠ 0) :
    lam t = (2 * D - deriv w t) / (2 * w t) := by
  rw [(hODE t ht).deriv]; field_simp; ring

/-- Conversely, setting `λ(t) = (2 D - w'(t)) / (2 w(t))` solves `SolvesStiffeningVarianceODE` for
any differentiable nonvanishing variance trajectory `w` on `s`. -/
theorem solvesStiffeningVarianceODE_of_lam_eq {lam : ℝ → ℝ} {D : ℝ} {w : ℝ → ℝ} {s : Set ℝ}
    (hw_diff : ∀ t ∈ s, DifferentiableAt ℝ w t) (hw_ne : ∀ t ∈ s, w t ≠ 0)
    (hlam : ∀ t ∈ s, lam t = (2 * D - deriv w t) / (2 * w t)) :
    SolvesStiffeningVarianceODE lam D w s := fun t ht ↦ by
  have hwt := hw_ne t ht
  exact (hw_diff t ht).hasDerivAt.congr_deriv (by rw [hlam t ht]; field_simp; ring)

/-- Interior fast-switching stiffening work `∫_0^T (λ'(t) w(t) / 2 + σ_k² w(t)) dt` on `(0, T)`. -/
noncomputable def stiffeningInteriorWork (sigK : ℝ) (lam w : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (deriv lam t * w t / 2 + sigK ^ 2 * w t)

lemma stiffeningInteriorWork_def (sigK : ℝ) (lam w : ℝ → ℝ) (T : ℝ) :
    stiffeningInteriorWork sigK lam w T =
      ∫ t in (0 : ℝ)..T, (deriv lam t * w t / 2 + sigK ^ 2 * w t) := by rfl

/-- Total fast-switching stiffening work over `[0, T]`, incorporating instantaneous boundary
stiffness jumps `λ₀ → λ(0)` at `t = 0` and `λ(T) → λ_T` at `t = T`. -/
noncomputable def stiffeningTotalWork (sigK lam0 lamT : ℝ) (lam w : ℝ → ℝ) (T : ℝ) : ℝ :=
  (lam 0 - lam0) * w 0 / 2 + stiffeningInteriorWork sigK lam w T + (lamT - lam T) * w T / 2

lemma stiffeningTotalWork_def (sigK lam0 lamT : ℝ) (lam w : ℝ → ℝ) (T : ℝ) :
    stiffeningTotalWork sigK lam0 lamT lam w T =
      (lam 0 - lam0) * w 0 / 2 + stiffeningInteriorWork sigK lam w T +
        (lamT - lam T) * w T / 2 := by rfl

/-- Reduced fast-switching stiffening work functional expressed purely in terms of `w`:
`((λ_T w(T) - D log w(T)) - (λ₀ w(0) - D log w(0))) / 2 + ∫_0^T (w'(t)² / (4 w(t)) + σ_k² w(t)) dt`.
-/
noncomputable def stiffeningReducedWork (D sigK lam0 lamT : ℝ) (w : ℝ → ℝ) (T : ℝ) : ℝ :=
  ((lamT * w T - D * Real.log (w T)) - (lam0 * w 0 - D * Real.log (w 0))) / 2 +
    ∫ t in (0 : ℝ)..T, (deriv w t ^ 2 / (4 * w t) + sigK ^ 2 * w t)

lemma stiffeningReducedWork_def (D sigK lam0 lamT : ℝ) (w : ℝ → ℝ) (T : ℝ) :
    stiffeningReducedWork D sigK lam0 lamT w T =
      ((lamT * w T - D * Real.log (w T)) - (lam0 * w 0 - D * Real.log (w 0))) / 2 +
        ∫ t in (0 : ℝ)..T, (deriv w t ^ 2 / (4 * w t) + sigK ^ 2 * w t) := by rfl

/-- When `λ(0) = λ₀` and `λ(T) = λ_T` without boundary jumps, `stiffeningTotalWork` reduces to
`stiffeningInteriorWork`. -/
theorem stiffeningTotalWork_eq_stiffeningInteriorWork {sigK lam0 lamT : ℝ} {lam w : ℝ → ℝ}
    {T : ℝ} (h0 : lam 0 = lam0) (hT : lam T = lamT) :
    stiffeningTotalWork sigK lam0 lamT lam w T = stiffeningInteriorWork sigK lam w T := by
  simp [stiffeningTotalWork_def, h0, hT]

/-- Integration-by-parts reduction of the fast-switching stiffening work: for any `C²` strictly
positive variance trajectory `w` on `[0, T]` (`0 ≤ T`) and stiffness protocol `lam` solving
`SolvesStiffeningVarianceODE lam D w (Set.Icc 0 T)`, `stiffeningTotalWork` equals
`stiffeningReducedWork`. -/
theorem stiffeningTotalWork_eq_stiffeningReducedWork {D sigK lam0 lamT : ℝ} {lam w : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hw : ContDiff ℝ 2 w) (hw_pos : ∀ t ∈ Set.Icc 0 T, 0 < w t)
    (hODE : SolvesStiffeningVarianceODE lam D w (Set.Icc 0 T)) :
    stiffeningTotalWork sigK lam0 lamT lam w T =
      stiffeningReducedWork D sigK lam0 lamT w T := by
  have hw_cd1 : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1 + 1) w from hw).deriv'
  have hc2 : Continuous (deriv (deriv w)) :=
    (show ContDiff ℝ (0 + 1) (deriv w) from hw_cd1).deriv'.continuous
  let Ψ : ℝ → ℝ := fun s ↦ (D - deriv w s / 2 - D * Real.log (w s)) / 2
  let ψ' : ℝ → ℝ := fun s ↦ -deriv (deriv w) s / 4 - D * deriv w s / (2 * w s)
  let Lf : ℝ → ℝ := fun s ↦ deriv w s ^ 2 / (4 * w s) + sigK ^ 2 * w s
  have hΨ_hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt Ψ (ψ' s) s := fun s hs ↦ by
    have hd1 := (hw.differentiable two_ne_zero s).hasDerivAt
    have hd2 := (hw_cd1.differentiable one_ne_zero s).hasDerivAt
    exact (((hasDerivAt_const s D).fun_sub (hd2.div_const 2)).fun_sub
      ((hd1.log (hw_pos s hs).ne').const_mul D) |>.div_const 2).congr_deriv (by dsimp [ψ']; ring)
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact (hc2.continuousOn.neg.div_const 4).sub
      ((continuousOn_const.mul hw_cd1.continuous.continuousOn).div
        (continuousOn_const.mul hw.continuous.continuousOn) fun s hs ↦
          mul_ne_zero two_ne_zero (hw_pos s hs).ne')
  have hLf_cont : ContinuousOn Lf (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact ((hw_cd1.continuous.pow 2).continuousOn.div
      (continuousOn_const.mul hw.continuous.continuousOn) fun s hs ↦
        mul_ne_zero four_ne_zero (hw_pos s hs).ne').add
      (continuousOn_const.mul hw.continuous.continuousOn)
  have hioo : ∀ t ∈ Set.Ioo 0 T, deriv lam t * w t / 2 + sigK ^ 2 * w t = ψ' t + Lf t := by
    intro t ht
    have hwt_ne : w t ≠ 0 := (hw_pos t ⟨ht.1.le, ht.2.le⟩).ne'
    have hlam_ev : lam =ᶠ[𝓝 t] fun r ↦ (2 * D - deriv w r) / (2 * w r) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact hODE.lam_eq ⟨hr.1.le, hr.2.le⟩ (hw_pos r ⟨hr.1.le, hr.2.le⟩).ne'
    have hlam_hd := ((hasDerivAt_const t (2 * D)).fun_sub
      (hw_cd1.differentiable one_ne_zero t).hasDerivAt).fun_div
      ((hw.differentiable two_ne_zero t).hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hwt_ne)
    rw [hlam_ev.deriv_eq, hlam_hd.deriv]; dsimp [ψ', Lf]; field_simp; ring
  have hint_eq : stiffeningInteriorWork sigK lam w T =
      (Ψ T - Ψ 0) + ∫ t in (0 : ℝ)..T, Lf t := by
    rw [stiffeningInteriorWork_def, integral_congr_Ioo hT hioo,
      intervalIntegral.integral_add hψ'_cont.intervalIntegrable hLf_cont.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
        (fun s hs ↦ (hΨ_hd s hs).continuousAt.continuousWithinAt)
        (fun t ht ↦ hΨ_hd t ⟨ht.1.le, ht.2.le⟩) hψ'_cont.intervalIntegrable]
  have hl0 : lam 0 * w 0 = D - deriv w 0 / 2 := by
    have := (hw_pos 0 ⟨le_rfl, hT⟩).ne'; rw [hODE.lam_eq ⟨le_rfl, hT⟩ this]; field_simp
  have hlT : lam T * w T = D - deriv w T / 2 := by
    have := (hw_pos T ⟨hT, le_rfl⟩).ne'; rw [hODE.lam_eq ⟨hT, le_rfl⟩ this]; field_simp
  rw [stiffeningTotalWork_def, hint_eq, stiffeningReducedWork_def]
  dsimp [Ψ, Lf]; linear_combination (hl0 - hlT) / 2

/-- Pointwise evaluation of `TauCeti.eulerLagrange1D` on the fast-switching stiffening Lagrangian
`(wdot, wval, _) ↦ wdot² / (4 wval) + σ_k² wval` along a `C²` positive trajectory `w` at `t`. -/
theorem eulerLagrange1D_stiffening_eq (sigK : ℝ) {w : ℝ → ℝ} {t : ℝ}
    (hw : ContDiffAt ℝ 2 w t) (hw_pos : 0 < w t) :
    TauCeti.eulerLagrange1D (fun (wdot, wval, _) ↦ wdot ^ 2 / (4 * wval) + sigK ^ 2 * wval) w t =
      -(deriv w t ^ 2 - 2 * deriv (deriv w) t * w t + 4 * sigK ^ 2 * w t ^ 2) /
        (4 * w t ^ 2) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (wdot, wval, _) ↦ wdot ^ 2 / (4 * wval) + sigK ^ 2 * wval
  have hm_ev : TauCeti.lagrangianMomentum L w =ᶠ[𝓝 t] fun s ↦ deriv w s / (2 * w s) := by
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds hw_pos)] with s hs
    have hs_ne : w s ≠ 0 := hs.ne'
    have hvel : HasDerivAt (fun v ↦ v ^ 2 / (4 * w s) + sigK ^ 2 * w s)
        (deriv w s / (2 * w s)) (deriv w s) := by
      refine ((((hasDerivAt_id (deriv w s)).fun_pow 2).div_const (4 * w s)).fun_add
        (hasDerivAt_const (deriv w s) (sigK ^ 2 * w s))).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, add_zero]; field_simp; ring
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def, hvel.deriv]
  have hd1 := (hw.differentiableAt two_ne_zero).hasDerivAt
  have hd2 := ((hw.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hwt_ne : w t ≠ 0 := hw_pos.ne'
  have hm_hd := hd2.fun_div (hd1.const_mul 2) (by positivity)
  have hpos_hd : HasDerivAt (fun q ↦ deriv w t ^ 2 / (4 * q) + sigK ^ 2 * q)
      (-(deriv w t ^ 2) / (4 * w t ^ 2) + sigK ^ 2) (w t) := by
    refine (((hasDerivAt_const (w t) (deriv w t ^ 2)).fun_div
      ((hasDerivAt_id (w t)).const_mul 4) (mul_ne_zero four_ne_zero hwt_ne)).fun_add
      ((hasDerivAt_id (w t)).const_mul (sigK ^ 2))).congr_deriv ?_
    simp only [id_eq, mul_one, zero_mul, zero_sub]; field_simp
  change TauCeti.eulerLagrange1D L w t = _
  rw [TauCeti.eulerLagrange1D_def, hm_ev.deriv_eq, hm_hd.deriv,
    TauCeti.lagrangianPosDeriv_def, hpos_hd.deriv]; field_simp; ring

/-- Vanishing of `TauCeti.eulerLagrange1D` for the fast-switching stiffening Lagrangian at
`w(t) > 0` is equivalent to the stiffening Euler-Lagrange ODE
`w'(t)² - 2 w''(t) w(t) + 4 σ_k² w(t)² = 0`. -/
theorem eulerLagrange1D_stiffening_eq_zero_iff (sigK : ℝ) {w : ℝ → ℝ} {t : ℝ}
    (hw : ContDiffAt ℝ 2 w t) (hw_pos : 0 < w t) :
    TauCeti.eulerLagrange1D
        (fun (wdot, wval, _) ↦ wdot ^ 2 / (4 * wval) + sigK ^ 2 * wval) w t = 0 ↔
      deriv w t ^ 2 - 2 * deriv (deriv w) t * w t + 4 * sigK ^ 2 * w t ^ 2 = 0 := by
  rw [eulerLagrange1D_stiffening_eq sigK hw hw_pos, div_eq_zero_iff]
  have hden : 4 * w t ^ 2 ≠ 0 := by positivity
  simp only [hden, or_false, neg_eq_zero]

/-! ### Private square-root oscillator helpers (`z'' = σ_k² z ⟹ w = z²` solves E-L) -/

private lemma sq_solves_stiffening_el {sigK : ℝ} {z z' : ℝ → ℝ}
    (hz1 : ∀ t, HasDerivAt z (z' t) t) (hz2 : ∀ t, HasDerivAt z' (sigK ^ 2 * z t) t) (t : ℝ) :
    deriv (fun s ↦ z s ^ 2) t ^ 2 - 2 * deriv (deriv (fun s ↦ z s ^ 2)) t * (z t ^ 2) +
      4 * sigK ^ 2 * (z t ^ 2) ^ 2 = 0 := by
  have hw1 : deriv (fun r ↦ z r ^ 2) = fun s ↦ 2 * z s * z' s := funext fun s ↦
    (((hz1 s).fun_pow 2).congr_deriv (by simp [pow_one])).deriv
  have hw2 : HasDerivAt (fun s ↦ 2 * z s * z' s) (2 * (z' t ^ 2 + sigK ^ 2 * z t ^ 2)) t :=
    (((hz1 t).const_mul 2).fun_mul (hz2 t)).congr_deriv (by ring)
  rw [hw1, hw2.deriv]; ring

private lemma integral_stiffening_action_sq {sigK T : ℝ} {z z' : ℝ → ℝ}
    (hz1 : ∀ t, HasDerivAt z (z' t) t) (hz2 : ∀ t, HasDerivAt z' (sigK ^ 2 * z t) t)
    (hz_ne : ∀ t ∈ Set.uIcc 0 T, z t ≠ 0) :
    (∫ t in (0 : ℝ)..T, (deriv (fun s ↦ z s ^ 2) t ^ 2 / (4 * z t ^ 2) + sigK ^ 2 * z t ^ 2)) =
      z T * z' T - z 0 * z' 0 := by
  have hw1 : ∀ s, deriv (fun r ↦ z r ^ 2) s = 2 * z s * z' s := fun s ↦
    (((hz1 s).fun_pow 2).congr_deriv (by simp [pow_one])).deriv
  let g : ℝ → ℝ := fun t ↦ z' t ^ 2 + sigK ^ 2 * z t ^ 2
  have hcongr : Set.EqOn
      (fun t ↦ deriv (fun s ↦ z s ^ 2) t ^ 2 / (4 * z t ^ 2) + sigK ^ 2 * z t ^ 2)
      g (Set.uIcc 0 T) := fun t ht ↦ by
    have hzt : z t ≠ 0 := hz_ne t ht; dsimp [g]; rw [hw1 t]; field_simp; ring
  have hprod : ∀ t, HasDerivAt (fun s ↦ z s * z' s) (g t) t := fun t ↦
    ((hz1 t).fun_mul (hz2 t)).congr_deriv (by dsimp [g]; ring)
  have hcz : Continuous z := Differentiable.continuous fun t ↦ (hz1 t).differentiableAt
  have hcz' : Continuous z' := Differentiable.continuous fun t ↦ (hz2 t).differentiableAt
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod t)
      (((hcz'.pow 2).add (continuous_const.mul (hcz.pow 2))).intervalIntegrable 0 T)]

/-! ### 2. Hyperbolic-cosine ansatz `w_c(t)` and closed-form work `W̄(T; c)` -/

/-- One-parameter hyperbolic-cosine family
`w_c(t) = D cosh²(σ_k (t - 2 c)) / (λ₀ cosh²(2 c σ_k))` solving the stiffening Euler-Lagrange
equation with initial variance `w_c(0) = D / λ₀`. -/
noncomputable def stiffeningCoshSol (D lam0 sigK c t : ℝ) : ℝ :=
  D * Real.cosh (sigK * (t - 2 * c)) ^ 2 / (lam0 * Real.cosh (2 * c * sigK) ^ 2)

lemma stiffeningCoshSol_def (D lam0 sigK c : ℝ) :
    stiffeningCoshSol D lam0 sigK c = fun t ↦
      D * Real.cosh (sigK * (t - 2 * c)) ^ 2 / (lam0 * Real.cosh (2 * c * sigK) ^ 2) := by rfl

@[simp]
lemma stiffeningCoshSol_apply (D lam0 sigK c t : ℝ) :
    stiffeningCoshSol D lam0 sigK c t =
      D * Real.cosh (sigK * (t - 2 * c)) ^ 2 / (lam0 * Real.cosh (2 * c * sigK) ^ 2) := by rfl

/-- `stiffeningCoshSol` is strictly positive at every time `t` for `0 < D` and `0 < lam0`. -/
theorem stiffeningCoshSol_pos {D lam0 : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0) (sigK c t : ℝ) :
    0 < stiffeningCoshSol D lam0 sigK c t := by
  rw [stiffeningCoshSol_apply]
  exact div_pos (mul_pos hD (sq_pos_of_pos (Real.cosh_pos _)))
    (mul_pos hlam0 (sq_pos_of_pos (Real.cosh_pos _)))

/-- Equilibrium initial value `w_c(0) = D / λ₀` of `stiffeningCoshSol`. -/
theorem stiffeningCoshSol_zero (D lam0 sigK c : ℝ) :
    stiffeningCoshSol D lam0 sigK c 0 = D / lam0 := by
  rw [stiffeningCoshSol_apply, show sigK * (0 - 2 * c) = -(2 * c * sigK) by ring, Real.cosh_neg]
  exact mul_div_mul_right D lam0 (sq_pos_of_pos (Real.cosh_pos _)).ne'

/-- Smoothness of `stiffeningCoshSol` in time. -/
theorem contDiff_stiffeningCoshSol (D lam0 sigK c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (stiffeningCoshSol D lam0 sigK c) := by
  rw [stiffeningCoshSol_def]
  exact (contDiff_const.mul ((Real.contDiff_cosh.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2)).div_const _

/-- Every member of `stiffeningCoshSol` has initial velocity strictly bounded by
`|w_c'(0)| < 2 σ_k w_c(0)` when `0 < D`, `0 < lam0`, and `0 < sigK`. -/
theorem abs_deriv_stiffeningCoshSol_zero_lt {D lam0 sigK : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0)
    (hsig : 0 < sigK) (c : ℝ) :
    |deriv (stiffeningCoshSol D lam0 sigK c) 0| <
      2 * sigK * stiffeningCoshSol D lam0 sigK c 0 := by
  have hd : HasDerivAt (stiffeningCoshSol D lam0 sigK c)
      (-2 * sigK * (D / lam0) * Real.tanh (2 * c * sigK)) 0 := by
    have harg : HasDerivAt (fun t : ℝ ↦ sigK * (t - 2 * c)) sigK 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).sub_const (2 * c)).const_mul sigK
    refine ((((harg.cosh.fun_pow 2).const_mul D).div_const
      (lam0 * Real.cosh (2 * c * sigK) ^ 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [show sigK * (0 - 2 * c) = -(2 * c * sigK) by ring, Real.cosh_neg, Real.sinh_neg,
      Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos (2 * c * sigK)).ne'; have hl := hlam0.ne'; field_simp
  rw [hd.deriv, stiffeningCoshSol_zero]
  have habs : |Real.tanh (2 * c * sigK)| < 1 :=
    abs_lt.mpr (Real.tanh_bijOn.mapsTo (Set.mem_univ _))
  have hpos_pref : 0 < 2 * sigK * (D / lam0) := by positivity
  rw [show -2 * sigK * (D / lam0) * Real.tanh (2 * c * sigK) =
    -(2 * sigK * (D / lam0)) * Real.tanh (2 * c * sigK) by ring,
    abs_mul, abs_neg, abs_of_pos hpos_pref]
  simpa using mul_lt_mul_of_pos_left habs hpos_pref

/-- `stiffeningCoshSol` satisfies the stiffening Euler-Lagrange ODE
`w_c'(t)² - 2 w_c''(t) w_c(t) + 4 σ_k² w_c(t)² = 0` for all `t : ℝ`. -/
theorem stiffeningCoshSol_solves_el (D lam0 sigK c t : ℝ) :
    deriv (stiffeningCoshSol D lam0 sigK c) t ^ 2 -
        2 * deriv (deriv (stiffeningCoshSol D lam0 sigK c)) t *
          stiffeningCoshSol D lam0 sigK c t +
        4 * sigK ^ 2 * stiffeningCoshSol D lam0 sigK c t ^ 2 = 0 := by
  let K : ℝ := D / (lam0 * Real.cosh (2 * c * sigK) ^ 2)
  let f : ℝ → ℝ := fun s ↦ Real.cosh (sigK * (s - 2 * c))
  let f' : ℝ → ℝ := fun s ↦ sigK * Real.sinh (sigK * (s - 2 * c))
  have harg : ∀ s, HasDerivAt (fun r : ℝ ↦ sigK * (r - 2 * c)) sigK s := fun s ↦ by
    simpa using ((hasDerivAt_id s).sub_const (2 * c)).const_mul sigK
  have hf1 : ∀ s, HasDerivAt f (f' s) s := fun s ↦ by simpa [f, f', mul_comm] using (harg s).cosh
  have hf2 : ∀ s, HasDerivAt f' (sigK ^ 2 * f s) s := fun s ↦
    ((harg s).sinh.const_mul sigK).congr_deriv (by dsimp [f]; ring)
  have heq : stiffeningCoshSol D lam0 sigK c = fun s ↦ K * f s ^ 2 := by
    ext s; simp [stiffeningCoshSol_apply, K, f, div_eq_mul_inv]; ring
  have hsq := sq_solves_stiffening_el hf1 hf2 t
  have hd1 : deriv (fun s ↦ K * f s ^ 2) = fun s ↦ K * deriv (fun r ↦ f r ^ 2) s :=
    funext fun _ ↦ deriv_const_mul_field K
  have hd2 : deriv (deriv (fun s ↦ K * f s ^ 2)) t = K * deriv (deriv (fun r ↦ f r ^ 2)) t := by
    rw [hd1, deriv_const_mul_field]
  rw [heq, hd2, hd1]; dsimp; linear_combination K ^ 2 * hsq

/-- Boundary contribution `f(T; c) = λ_T w_c(T) - D log w_c(T)` to the mean stiffening work under
the hyperbolic-cosine ansatz. -/
noncomputable def stiffeningBoundaryF (D lam0 lamT sigK T c : ℝ) : ℝ :=
  lamT * stiffeningCoshSol D lam0 sigK c T - D * Real.log (stiffeningCoshSol D lam0 sigK c T)

lemma stiffeningBoundaryF_def (D lam0 lamT sigK T c : ℝ) :
    stiffeningBoundaryF D lam0 lamT sigK T c =
      lamT * stiffeningCoshSol D lam0 sigK c T -
        D * Real.log (stiffeningCoshSol D lam0 sigK c T) := by rfl

/-- Action integral contribution
`s(T; c) = (D σ_k / λ₀) (sinh(σ_k T) cosh(σ_k (T - 4 c)) / cosh²(2 c σ_k))` under `w_c`. -/
noncomputable def stiffeningActionS (D lam0 sigK T c : ℝ) : ℝ :=
  (D * sigK / lam0) *
    (Real.sinh (sigK * T) * Real.cosh (sigK * (T - 4 * c)) / Real.cosh (2 * c * sigK) ^ 2)

lemma stiffeningActionS_def (D lam0 sigK T c : ℝ) :
    stiffeningActionS D lam0 sigK T c =
      (D * sigK / lam0) *
        (Real.sinh (sigK * T) * Real.cosh (sigK * (T - 4 * c)) /
          Real.cosh (2 * c * sigK) ^ 2) := by rfl

/-- Closed-form mean stiffening work
`W̄(T; c) = (f(T; c) - D + D log(D / λ₀)) / 2 + s(T; c)` evaluated along `stiffeningCoshSol`. -/
noncomputable def stiffeningWorkCosh (D lam0 lamT sigK T c : ℝ) : ℝ :=
  (stiffeningBoundaryF D lam0 lamT sigK T c - D + D * Real.log (D / lam0)) / 2 +
    stiffeningActionS D lam0 sigK T c

lemma stiffeningWorkCosh_def (D lam0 lamT sigK T c : ℝ) :
    stiffeningWorkCosh D lam0 lamT sigK T c =
      (stiffeningBoundaryF D lam0 lamT sigK T c - D + D * Real.log (D / lam0)) / 2 +
        stiffeningActionS D lam0 sigK T c := by rfl

/-- Closed-form evaluation of `stiffeningReducedWork` along `stiffeningCoshSol` (`0 < D`,
`0 < lam0`): `stiffeningReducedWork` equals `stiffeningWorkCosh`. -/
theorem stiffeningReducedWork_coshSol {D lam0 : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0)
    (lamT sigK T c : ℝ) :
    stiffeningReducedWork D sigK lam0 lamT (stiffeningCoshSol D lam0 sigK c) T =
       stiffeningWorkCosh D lam0 lamT sigK T c := by
  let a : ℝ := Real.sqrt (D / lam0) / Real.cosh (2 * c * sigK)
  let z : ℝ → ℝ := fun t ↦ a * Real.cosh (sigK * (t - 2 * c))
  let z' : ℝ → ℝ := fun t ↦ a * sigK * Real.sinh (sigK * (t - 2 * c))
  have ha_sq : a ^ 2 = D / (lam0 * Real.cosh (2 * c * sigK) ^ 2) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (by positivity), div_div]
  have hw_eq : stiffeningCoshSol D lam0 sigK c = fun t ↦ z t ^ 2 := by
    ext t; dsimp [z]; rw [mul_pow, ha_sq, stiffeningCoshSol_apply]; ring
  have harg : ∀ t, HasDerivAt (fun r : ℝ ↦ sigK * (r - 2 * c)) sigK t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const (2 * c)).const_mul sigK
  have hz1 : ∀ t, HasDerivAt z (z' t) t := fun t ↦
    ((harg t).cosh.const_mul a).congr_deriv (by dsimp [z']; ring)
  have hz2 : ∀ t, HasDerivAt z' (sigK ^ 2 * z t) t := fun t ↦
    ((harg t).sinh.const_mul (a * sigK)).congr_deriv (by dsimp [z]; ring)
  have hz_ne : ∀ t ∈ Set.uIcc 0 T, z t ≠ 0 := fun t _ ↦ by
    dsimp [z, a]
    exact (mul_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.cosh_pos _))
      (Real.cosh_pos _)).ne'
  have hint : (∫ t in (0 : ℝ)..T, (deriv (stiffeningCoshSol D lam0 sigK c) t ^ 2 /
      (4 * stiffeningCoshSol D lam0 sigK c t) +
      sigK ^ 2 * stiffeningCoshSol D lam0 sigK c t)) = z T * z' T - z 0 * z' 0 := by
    rw [hw_eq]; exact integral_stiffening_action_sq hz1 hz2 hz_ne
  have htrig : Real.cosh (sigK * (T - 2 * c)) * Real.sinh (sigK * (T - 2 * c)) -
      Real.cosh (sigK * (0 - 2 * c)) * Real.sinh (sigK * (0 - 2 * c)) =
      Real.sinh (sigK * T) * Real.cosh (sigK * (T - 4 * c)) := by
    set A : ℝ := sigK * (T - 2 * c); set B : ℝ := sigK * (0 - 2 * c)
    rw [show sigK * T = A - B by dsimp [A, B]; ring,
      show sigK * (T - 4 * c) = A + B by dsimp [A, B]; ring, Real.sinh_sub, Real.cosh_add]
    linear_combination Real.cosh B * Real.sinh B * Real.cosh_sq_sub_sinh_sq A -
      Real.cosh A * Real.sinh A * Real.cosh_sq_sub_sinh_sq B
  have hact : z T * z' T - z 0 * z' 0 = stiffeningActionS D lam0 sigK T c := by
    rw [show z T * z' T - z 0 * z' 0 = a ^ 2 * sigK *
      (Real.cosh (sigK * (T - 2 * c)) * Real.sinh (sigK * (T - 2 * c)) -
        Real.cosh (sigK * (0 - 2 * c)) * Real.sinh (sigK * (0 - 2 * c))) by dsimp [z, z']; ring,
      ha_sq, htrig, stiffeningActionS_def]; ring
  rw [stiffeningReducedWork_def, hint, hact, stiffeningCoshSol_zero,
    mul_div_cancel₀ D hlam0.ne', stiffeningWorkCosh_def, stiffeningBoundaryF_def]; ring

/-! ### 3. Large-`c` limit, global variational bound, unconstrained `T*`, and small-`T` expansion -/

/-- Asymptotic large-`c` variance trajectory `w_∞(t) = (D / λ₀) exp(-2 σ_k t)`. -/
noncomputable def stiffeningExpSol (D lam0 sigK t : ℝ) : ℝ :=
  (D / lam0) * Real.exp (-2 * sigK * t)

lemma stiffeningExpSol_def (D lam0 sigK : ℝ) :
    stiffeningExpSol D lam0 sigK = fun t ↦ (D / lam0) * Real.exp (-2 * sigK * t) := by rfl

@[simp]
lemma stiffeningExpSol_apply (D lam0 sigK t : ℝ) :
    stiffeningExpSol D lam0 sigK t = (D / lam0) * Real.exp (-2 * sigK * t) := by rfl

/-- Initial value `w_∞(0) = D / λ₀` of `stiffeningExpSol`. -/
theorem stiffeningExpSol_zero (D lam0 sigK : ℝ) :
    stiffeningExpSol D lam0 sigK 0 = D / lam0 := by simp [stiffeningExpSol_apply]

/-- Strict positivity of `stiffeningExpSol` for `0 < D` and `0 < lam0`. -/
theorem stiffeningExpSol_pos {D lam0 : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0) (sigK t : ℝ) :
    0 < stiffeningExpSol D lam0 sigK t := by rw [stiffeningExpSol_apply]; positivity

/-- Asymptotic large-`c` mean stiffening work
`W̄_∞(T) = (D / 2) ((λ_T - 2 σ_k) / λ₀) exp(-2 σ_k T) + D σ_k T + D (σ_k / λ₀ - 1 / 2)`. -/
noncomputable def stiffeningWorkInfty (D lam0 lamT sigK T : ℝ) : ℝ :=
  (D / 2) * ((lamT - 2 * sigK) / lam0) * Real.exp (-2 * sigK * T) +
    D * sigK * T + D * (sigK / lam0 - 1 / 2)

lemma stiffeningWorkInfty_def (D lam0 lamT sigK : ℝ) :
    stiffeningWorkInfty D lam0 lamT sigK = fun T ↦
      (D / 2) * ((lamT - 2 * sigK) / lam0) * Real.exp (-2 * sigK * T) +
        D * sigK * T + D * (sigK / lam0 - 1 / 2) := by rfl

@[simp]
lemma stiffeningWorkInfty_apply (D lam0 lamT sigK T : ℝ) :
    stiffeningWorkInfty D lam0 lamT sigK T =
      (D / 2) * ((lamT - 2 * sigK) / lam0) * Real.exp (-2 * sigK * T) +
        D * sigK * T + D * (sigK / lam0 - 1 / 2) := by rfl

private lemma tendsto_tanh_two_mul_atTop {sigK : ℝ} (hsig : 0 < sigK) :
    Tendsto (fun c : ℝ ↦ Real.tanh (2 * c * sigK)) atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp ((Filter.tendsto_id.const_mul_atTop
    (by positivity : 0 < 2 * sigK)).congr fun _ ↦ by simp only [id_eq]; ring)

/-- Pointwise convergence `w_c(t) → w_∞(t)` as `c → +∞` for `0 < sigK`. -/
theorem tendsto_stiffeningCoshSol_atTop {sigK : ℝ} (hsig : 0 < sigK) (D lam0 t : ℝ) :
    Tendsto (fun c ↦ stiffeningCoshSol D lam0 sigK c t)
      atTop (𝓝 (stiffeningExpSol D lam0 sigK t)) := by
  have hrew : (fun c ↦ stiffeningCoshSol D lam0 sigK c t) = fun c ↦ (D / lam0) *
      (Real.cosh (sigK * t) - Real.sinh (sigK * t) * Real.tanh (2 * c * sigK)) ^ 2 := by
    ext c
    have hc : Real.cosh (2 * c * sigK) ≠ 0 := (Real.cosh_pos _).ne'
    have hdiv : Real.cosh (sigK * (t - 2 * c)) / Real.cosh (2 * c * sigK) =
        Real.cosh (sigK * t) - Real.sinh (sigK * t) * Real.tanh (2 * c * sigK) := by
      rw [show sigK * (t - 2 * c) = sigK * t - 2 * c * sigK by ring,
        Real.cosh_sub, Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [stiffeningCoshSol_apply, ← hdiv, div_pow]; ring
  have hlim : Tendsto (fun c : ℝ ↦
      (D / lam0) * (Real.cosh (sigK * t) - Real.sinh (sigK * t) * Real.tanh (2 * c * sigK)) ^ 2)
      atTop (𝓝 ((D / lam0) * (Real.cosh (sigK * t) - Real.sinh (sigK * t) * 1) ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_tanh_two_mul_atTop hsig))).pow 2)
  have htarget : (D / lam0) * (Real.cosh (sigK * t) - Real.sinh (sigK * t) * 1) ^ 2 =
      stiffeningExpSol D lam0 sigK t := by
    rw [mul_one, Real.cosh_sub_sinh, sq, ← Real.exp_add, stiffeningExpSol_apply]; congr 2; ring
  rwa [hrew, ← htarget]

/-- Convergence `W̄(T; c) → W̄_∞(T)` as `c → +∞` for `0 < D`, `0 < lam0`, and `0 < sigK`. -/
theorem tendsto_stiffeningWorkCosh_atTop {D lam0 sigK : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0)
    (hsig : 0 < sigK) (lamT T : ℝ) :
    Tendsto (fun c ↦ stiffeningWorkCosh D lam0 lamT sigK T c)
      atTop (𝓝 (stiffeningWorkInfty D lam0 lamT sigK T)) := by
  have hw_lim := tendsto_stiffeningCoshSol_atTop hsig D lam0 T
  have hw_pos : 0 < stiffeningExpSol D lam0 sigK T := stiffeningExpSol_pos hD hlam0 sigK T
  have hf_lim : Tendsto (fun c ↦ stiffeningBoundaryF D lam0 lamT sigK T c)
      atTop (𝓝 (lamT * stiffeningExpSol D lam0 sigK T -
        D * Real.log (stiffeningExpSol D lam0 sigK T))) := by
    simp_rw [stiffeningBoundaryF_def]
    exact (tendsto_const_nhds.mul hw_lim).sub
      (tendsto_const_nhds.mul ((Real.continuousAt_log hw_pos.ne').tendsto.comp hw_lim))
  have hact_rew : (fun c ↦ stiffeningActionS D lam0 sigK T c) = fun c ↦
      (D * sigK / lam0) * (Real.sinh (sigK * T) *
        (Real.cosh (sigK * T) * (1 + Real.tanh (2 * c * sigK) ^ 2) -
          Real.sinh (sigK * T) * (2 * Real.tanh (2 * c * sigK)))) := by
    ext c
    let u : ℝ := 2 * c * sigK
    have hc : Real.cosh (2 * c * sigK) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : Real.cosh (sigK * (T - 4 * c)) =
        Real.cosh (sigK * T) * (Real.cosh u ^ 2 + Real.sinh u ^ 2) -
          Real.sinh (sigK * T) * (2 * Real.sinh u * Real.cosh u) := by
      rw [show sigK * (T - 4 * c) = sigK * T - (u + u) by dsimp [u]; ring,
        Real.cosh_sub, Real.cosh_add, Real.sinh_add]; ring
    rw [stiffeningActionS_def, h1]; dsimp [u]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have htanh := tendsto_tanh_two_mul_atTop hsig
  have hs_lim : Tendsto (fun c ↦ stiffeningActionS D lam0 sigK T c) atTop
      (𝓝 ((D * sigK / lam0) * (Real.sinh (sigK * T) *
        (Real.cosh (sigK * T) * (1 + 1 ^ 2) - Real.sinh (sigK * T) * (2 * 1))))) := by
    rw [hact_rew]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add (htanh.pow 2))).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul htanh))))
  have htarget : ((lamT * stiffeningExpSol D lam0 sigK T -
        D * Real.log (stiffeningExpSol D lam0 sigK T) - D + D * Real.log (D / lam0)) / 2 +
      (D * sigK / lam0) * (Real.sinh (sigK * T) *
        (Real.cosh (sigK * T) * (1 + 1 ^ 2) - Real.sinh (sigK * T) * (2 * 1)))) =
      stiffeningWorkInfty D lam0 lamT sigK T := by
    have hlog : Real.log (stiffeningExpSol D lam0 sigK T) =
        Real.log (D / lam0) - 2 * sigK * T := by
      rw [stiffeningExpSol_apply, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
      ring
    have hsh : Real.sinh (sigK * T) *
        (Real.cosh (sigK * T) * (1 + 1 ^ 2) - Real.sinh (sigK * T) * (2 * 1)) =
        1 - Real.exp (-2 * sigK * T) := by
      have he1 : Real.exp (sigK * T) * Real.exp (-(sigK * T)) = 1 := by rw [← Real.exp_add]; simp
      have he2 : Real.exp (-(sigK * T)) * Real.exp (-(sigK * T)) = Real.exp (-2 * sigK * T) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.sinh_eq, Real.cosh_eq]; linear_combination he1 - he2
    rw [hlog, hsh, stiffeningExpSol_apply, stiffeningWorkInfty_apply]
    have := hlam0.ne'; field_simp; ring
  rw [← htarget]; simp_rw [stiffeningWorkCosh_def]
  exact (((hf_lim.sub tendsto_const_nhds).add tendsto_const_nhds).div_const 2).add hs_lim

/-- `stiffeningReducedWork` evaluated directly on the asymptotic trajectory `stiffeningExpSol`
equals `stiffeningWorkInfty` (`0 < D`, `0 < lam0`). -/
theorem stiffeningReducedWork_expSol {D lam0 : ℝ} (hD : 0 < D) (hlam0 : 0 < lam0)
    (lamT sigK T : ℝ) :
    stiffeningReducedWork D sigK lam0 lamT (stiffeningExpSol D lam0 sigK) T =
      stiffeningWorkInfty D lam0 lamT sigK T := by
  let a : ℝ := Real.sqrt (D / lam0)
  let z : ℝ → ℝ := fun t ↦ a * Real.exp (-sigK * t)
  let z' : ℝ → ℝ := fun t ↦ -a * sigK * Real.exp (-sigK * t)
  have ha_sq : a ^ 2 = D / lam0 := Real.sq_sqrt (by positivity)
  have hw_eq : stiffeningExpSol D lam0 sigK = fun t ↦ z t ^ 2 := by
    ext t; dsimp [z]; rw [mul_pow, ha_sq, sq (Real.exp _), ← Real.exp_add, stiffeningExpSol_apply]
    congr 2; ring
  have hz1 : ∀ t, HasDerivAt z (z' t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (-sigK)).exp.const_mul a).congr_deriv (by simp [z']; ring)
  have hz2 : ∀ t, HasDerivAt z' (sigK ^ 2 * z t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (-sigK)).exp.const_mul (-a * sigK)).congr_deriv
      (by simp [z]; ring)
  have hz_ne : ∀ t ∈ Set.uIcc 0 T, z t ≠ 0 := fun t _ ↦ by
    dsimp [z, a]; exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)).ne'
  have hint : (∫ t in (0 : ℝ)..T, (deriv (stiffeningExpSol D lam0 sigK) t ^ 2 /
      (4 * stiffeningExpSol D lam0 sigK t) + sigK ^ 2 * stiffeningExpSol D lam0 sigK t)) =
      z T * z' T - z 0 * z' 0 := by rw [hw_eq]; exact integral_stiffening_action_sq hz1 hz2 hz_ne
  have hact : z T * z' T - z 0 * z' 0 = (D * sigK / lam0) * (1 - Real.exp (-2 * sigK * T)) := by
    have hexp_sq : Real.exp (-sigK * T) * Real.exp (-sigK * T) = Real.exp (-2 * sigK * T) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show z T * z' T - z 0 * z' 0 =
      -sigK * a ^ 2 * (Real.exp (-sigK * T) * Real.exp (-sigK * T)) + sigK * a ^ 2 by
        dsimp [z, z']; simp only [mul_zero, Real.exp_zero, mul_one]; ring, ha_sq, hexp_sq]; ring
  have hlog : Real.log (stiffeningExpSol D lam0 sigK T) =
      Real.log (D / lam0) - 2 * sigK * T := by
    rw [stiffeningExpSol_apply, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [stiffeningReducedWork_def, hint, hact, hlog, stiffeningExpSol_zero,
    stiffeningExpSol_apply, stiffeningWorkInfty_apply]
  have := hlam0.ne'; field_simp; ring

private lemma action_integral_ge_sigK_mul_abs_sub (sigK : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 T)) (hw_pos : ∀ t ∈ Set.Icc 0 T, 0 < w t) :
    sigK * |w T - w 0| ≤ ∫ t in (0 : ℝ)..T, (deriv w t ^ 2 / (4 * w t) + sigK ^ 2 * w t) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  let v : ℝ → ℝ := derivWithin w (Set.Icc 0 T)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
  have hv_ioo : ∀ t ∈ Set.Ioo 0 T, deriv w t = v t := fun t ht ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  let g : ℝ → ℝ := fun t ↦ v t ^ 2 / (4 * w t) + sigK ^ 2 * w t
  have hg_int : IntervalIntegrable g volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT]
    exact ((hv_cont.pow 2).div (continuousOn_const.mul hw.continuousOn) fun t ht ↦
      mul_ne_zero four_ne_zero (hw_pos t ht).ne').add (continuousOn_const.mul hw.continuousOn)
  have hv_int : IntervalIntegrable v volume 0 T :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hT])
  have hftc_v : ∫ t in (0 : ℝ)..T, v t = w T - w 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hw.continuousOn
      (fun t ht ↦ ?_) hv_int
    have hd := ((hw.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
    rwa [hv_ioo t ht] at hd
  rw [integral_congr_Ioo (g := g) hT (fun t ht ↦ by dsimp [g]; rw [hv_ioo t ht])]
  have h1 : (-sigK) * (w T - w 0) ≤ ∫ t in (0 : ℝ)..T, g t := by
    have hle : ∀ t ∈ Set.Icc 0 T, (-sigK) * v t ≤ g t := fun t ht ↦ by
      have hwt : 0 < w t := hw_pos t ht
      have hsq : 0 ≤ (v t + 2 * sigK * w t) ^ 2 / (4 * w t) := by positivity
      have hid : g t - (-sigK) * v t = (v t + 2 * sigK * w t) ^ 2 / (4 * w t) := by
        dsimp [g]; field_simp; ring
      linarith
    have hm := intervalIntegral.integral_mono_on hT (hv_int.const_mul (-sigK)) hg_int hle
    rwa [intervalIntegral.integral_const_mul, hftc_v] at hm
  have h2 : sigK * (w T - w 0) ≤ ∫ t in (0 : ℝ)..T, g t := by
    have hle : ∀ t ∈ Set.Icc 0 T, sigK * v t ≤ g t := fun t ht ↦ by
      have hwt : 0 < w t := hw_pos t ht
      have hsq : 0 ≤ (v t - 2 * sigK * w t) ^ 2 / (4 * w t) := by positivity
      have hid : g t - sigK * v t = (v t - 2 * sigK * w t) ^ 2 / (4 * w t) := by
        dsimp [g]; field_simp; ring
      linarith
    have hm := intervalIntegral.integral_mono_on hT (hv_int.const_mul sigK) hg_int hle
    rwa [intervalIntegral.integral_const_mul, hftc_v] at hm
  rcases le_total 0 (w T - w 0) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; linarith

/-- Global variational lower bound for noisy stiffening (`0 < D`, `0 < lam0`, `lam0 ≤ lamT`,
`0 < sigK`): for every `0 ≤ T` and every `C¹` strictly positive variance trajectory `w` on `[0, T]`
starting at equilibrium `w(0) = D / λ₀`, the explicit duration `T' ≥ 0` (`0` if `w(T) ≥ D / λ₀`,
`-log(λ₀ w(T) / D) / (2 σ_k)` otherwise) satisfies
`W̄_∞(T') ≤ stiffeningReducedWork D sigK lam0 lamT w T`. -/
theorem exists_stiffeningWorkInfty_le_stiffeningReducedWork {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlam_le : lam0 ≤ lamT) (hsig : 0 < sigK) (hT : 0 ≤ T)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 T)) (hw_pos : ∀ t ∈ Set.Icc 0 T, 0 < w t)
    (hw0 : w 0 = D / lam0) :
    let T' := if D / lam0 ≤ w T then 0 else -Real.log (lam0 * w T / D) / (2 * sigK)
    0 ≤ T' ∧ stiffeningWorkInfty D lam0 lamT sigK T' ≤
      stiffeningReducedWork D sigK lam0 lamT w T := by
  dsimp only
  have hwT_pos : 0 < w T := hw_pos T ⟨hT, le_rfl⟩
  have hact := action_integral_ge_sigK_mul_abs_sub sigK hT hw hw_pos
  set q : ℝ := lam0 * w T / D
  have hq_pos : 0 < q := by positivity
  have hwT_eq : w T = (D / lam0) * q := by
    dsimp [q]; have := hlam0.ne'; have := hD.ne'; field_simp
  have hlog_diff : Real.log (w T) - Real.log (w 0) = Real.log q := by
    rw [hwT_eq, hw0, Real.log_mul (by positivity) hq_pos.ne']; ring
  have hbnd : ((lamT * w T - D * Real.log (w T)) - (lam0 * w 0 - D * Real.log (w 0))) / 2 =
      (lamT * (D / lam0) * q - D - D * Real.log q) / 2 := by
    have hl0 : lam0 * (D / lam0) = D := mul_div_cancel₀ D hlam0.ne'
    linear_combination -D * hlog_diff / 2 + lamT * hwT_eq / 2 - lam0 * hw0 / 2 - hl0 / 2
  split_ifs with hge
  · refine ⟨le_rfl, ?_⟩
    have hq_ge : 1 ≤ q := by
      have h1 : D / lam0 ≤ (D / lam0) * q := hwT_eq ▸ hge
      have : 0 < D / lam0 := by positivity
      nlinarith
    have habs : |w T - w 0| = (D / lam0) * (q - 1) := by
      rw [hwT_eq, hw0, show (D / lam0) * q - D / lam0 = (D / lam0) * (q - 1) by ring,
        abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    have h1 : D * Real.log q ≤ D * (q - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq_pos) hD.le
    have h2 : D * (q - 1) ≤ lamT * (D / lam0) * (q - 1) := by
      have hlam_r : 1 ≤ lamT / lam0 := (one_le_div hlam0).mpr hlam_le
      have hdq : 0 ≤ D * (q - 1) := mul_nonneg hD.le (by linarith)
      rw [show lamT * (D / lam0) * (q - 1) = (lamT / lam0) * (D * (q - 1)) by ring]; nlinarith
    have hw0_inf : stiffeningWorkInfty D lam0 lamT sigK 0 = (lamT * (D / lam0) - D) / 2 := by
      rw [stiffeningWorkInfty_apply]; simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
      have := hlam0.ne'; field_simp; ring
    rw [stiffeningReducedWork_def, hbnd, hw0_inf]; rw [habs] at hact
    have hsig_nn : 0 ≤ sigK * ((D / lam0) * (q - 1)) :=
      mul_nonneg hsig.le (mul_nonneg (by positivity) (by linarith))
    linarith
  · push Not at hge
    have hq_lt : q < 1 := by
      have h1 : (D / lam0) * q < D / lam0 := hwT_eq ▸ hge
      have : 0 < D / lam0 := by positivity
      nlinarith
    set T' : ℝ := -Real.log q / (2 * sigK)
    have hT'_pos : 0 < T' := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt)) (by positivity)
    refine ⟨hT'_pos.le, ?_⟩
    have hexp_T' : Real.exp (-2 * sigK * T') = q := by
      rw [show -2 * sigK * T' = Real.log q by dsimp [T']; have := hsig.ne'; field_simp,
        Real.exp_log hq_pos]
    have hlin_T' : D * sigK * T' = -D * Real.log q / 2 := by
      dsimp [T']; have := hsig.ne'; field_simp
    have habs : |w T - w 0| = (D / lam0) * (1 - q) := by
      rw [hwT_eq, hw0, show (D / lam0) * q - D / lam0 = -((D / lam0) * (1 - q)) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    have hinf_eq : stiffeningWorkInfty D lam0 lamT sigK T' =
        (lamT * (D / lam0) * q - D - D * Real.log q) / 2 + sigK * ((D / lam0) * (1 - q)) := by
      rw [stiffeningWorkInfty_apply, hexp_T', hlin_T']; have := hlam0.ne'; field_simp; ring
    rw [stiffeningReducedWork_def, hbnd, hinf_eq]; rw [habs] at hact; linarith

/-- Critical stiffness fluctuation level `σ_{k,c} = (λ_T - λ₀) / 2` above which the unconstrained
optimal stiffening duration collapses to zero. -/
noncomputable def criticalStiffeningNoise (lam0 lamT : ℝ) : ℝ :=
  (lamT - lam0) / 2

lemma criticalStiffeningNoise_def (lam0 lamT : ℝ) :
    criticalStiffeningNoise lam0 lamT = (lamT - lam0) / 2 := by rfl

/-- Unconstrained optimal stiffening duration
`T* = log((λ_T - 2 σ_k) / λ₀) / (2 σ_k)` if `σ_k < σ_{k,c}`, and `0` otherwise. -/
noncomputable def unconstrainedOptimalStiffeningDuration (lam0 lamT sigK : ℝ) : ℝ :=
  if sigK < criticalStiffeningNoise lam0 lamT then
    Real.log ((lamT - 2 * sigK) / lam0) / (2 * sigK)
  else 0

lemma unconstrainedOptimalStiffeningDuration_def (lam0 lamT sigK : ℝ) :
    unconstrainedOptimalStiffeningDuration lam0 lamT sigK =
      if sigK < criticalStiffeningNoise lam0 lamT then
        Real.log ((lamT - 2 * sigK) / lam0) / (2 * sigK)
      else 0 := by rfl

/-- Subcritical unconstrained stiffening (`σ_k < σ_{k,c}`): `unconstrainedOptimalStiffeningDuration`
is strictly positive and is the strict unique global minimizer of `stiffeningWorkInfty` on `[0, ∞)`.
-/
theorem stiffeningWorkInfty_gt_of_lt_critical {D lam0 lamT sigK : ℝ} (hD : 0 < D)
    (hlam0 : 0 < lam0) (hsig : 0 < sigK) (hlt : sigK < criticalStiffeningNoise lam0 lamT) :
    0 < unconstrainedOptimalStiffeningDuration lam0 lamT sigK ∧
      ∀ T ∈ Set.Ici (0 : ℝ), T ≠ unconstrainedOptimalStiffeningDuration lam0 lamT sigK →
        stiffeningWorkInfty D lam0 lamT sigK
            (unconstrainedOptimalStiffeningDuration lam0 lamT sigK) <
          stiffeningWorkInfty D lam0 lamT sigK T := by
  have hopt_eq : unconstrainedOptimalStiffeningDuration lam0 lamT sigK =
      Real.log ((lamT - 2 * sigK) / lam0) / (2 * sigK) := by
    rw [unconstrainedOptimalStiffeningDuration_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  rw [criticalStiffeningNoise_def] at hlt
  have h1lt : 1 < (lamT - 2 * sigK) / lam0 := (one_lt_div hlam0).mpr (by linarith)
  have hα_pos : 0 < (lamT - 2 * sigK) / lam0 := by linarith
  set Tstar : ℝ := Real.log ((lamT - 2 * sigK) / lam0) / (2 * sigK)
  rw [hopt_eq]
  refine ⟨div_pos (Real.log_pos h1lt) (by positivity), fun T _ hne ↦ ?_⟩
  set u : ℝ := 2 * sigK * (T - Tstar)
  have hu_ne : -u ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by nlinarith))
  have hexp_star : ((lamT - 2 * sigK) / lam0) * Real.exp (-2 * sigK * Tstar) = 1 := by
    rw [show -2 * sigK * Tstar = -Real.log ((lamT - 2 * sigK) / lam0) by
      dsimp [Tstar]; have := hsig.ne'; field_simp,
      Real.exp_neg, Real.exp_log hα_pos, mul_inv_cancel₀ hα_pos.ne']
  have hexp_T : ((lamT - 2 * sigK) / lam0) * Real.exp (-2 * sigK * T) = Real.exp (-u) := by
    rw [show -2 * sigK * T = -2 * sigK * Tstar + (-u) by dsimp [u]; ring,
      Real.exp_add, ← mul_assoc, hexp_star, one_mul]
  have hdiff : stiffeningWorkInfty D lam0 lamT sigK T -
      stiffeningWorkInfty D lam0 lamT sigK Tstar = (D / 2) * (Real.exp (-u) - 1 + u) := by
    rw [stiffeningWorkInfty_apply, stiffeningWorkInfty_apply]
    linear_combination (D / 2) * hexp_T - (D / 2) * hexp_star
  have hstrict : 0 < Real.exp (-u) - 1 + u := by linarith [Real.add_one_lt_exp hu_ne]
  have hpos_diff : 0 < (D / 2) * (Real.exp (-u) - 1 + u) := by positivity
  linarith

/-- Supercritical and critical unconstrained stiffening (`σ_{k,c} ≤ σ_k`): the optimal duration
collapses to `0`, the strict unique global minimizer of `stiffeningWorkInfty` on `[0, ∞)`. -/
theorem stiffeningWorkInfty_gt_of_ge_critical {D lam0 lamT sigK : ℝ} (hD : 0 < D)
    (hlam0 : 0 < lam0) (hsig : 0 < sigK) (hge : criticalStiffeningNoise lam0 lamT ≤ sigK) :
    unconstrainedOptimalStiffeningDuration lam0 lamT sigK = 0 ∧
      ∀ T ∈ Set.Ici (0 : ℝ), T ≠ 0 →
        stiffeningWorkInfty D lam0 lamT sigK 0 < stiffeningWorkInfty D lam0 lamT sigK T := by
  have hopt_eq : unconstrainedOptimalStiffeningDuration lam0 lamT sigK = 0 := by
    rw [unconstrainedOptimalStiffeningDuration_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)]
  refine ⟨hopt_eq, fun T hT hne ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_le_of_ne hT hne.symm
  rw [criticalStiffeningNoise_def] at hge
  have hα_le : (lamT - 2 * sigK) / lam0 ≤ 1 := (div_le_one hlam0).mpr (by linarith)
  set v : ℝ := 2 * sigK * T
  have hv_pos : 0 < v := by positivity
  have hexp : Real.exp (-v) - 1 < 0 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hv_pos)
  have hmul : Real.exp (-v) - 1 ≤ ((lamT - 2 * sigK) / lam0) * (Real.exp (-v) - 1) := by nlinarith
  have hv_strict : 0 < Real.exp (-v) - 1 + v := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hv_pos.ne')]
  have hdiff : stiffeningWorkInfty D lam0 lamT sigK T - stiffeningWorkInfty D lam0 lamT sigK 0 =
      (D / 2) * (((lamT - 2 * sigK) / lam0) * (Real.exp (-v) - 1) + v) := by
    rw [stiffeningWorkInfty_apply, stiffeningWorkInfty_apply]
    simp only [mul_zero, Real.exp_zero, mul_one, add_zero]; dsimp [v]; ring
  have hinner : 0 < ((lamT - 2 * sigK) / lam0) * (Real.exp (-v) - 1) + v := by linarith
  have hpos_diff : 0 < (D / 2) * (((lamT - 2 * sigK) / lam0) * (Real.exp (-v) - 1) + v) := by
    positivity
  linarith

private lemma stiffeningWorkInfty_opt_le {D lam0 lamT sigK T : ℝ} (hD : 0 < D)
    (hlam0 : 0 < lam0) (hsig : 0 < sigK) (hT : 0 ≤ T) :
    0 ≤ unconstrainedOptimalStiffeningDuration lam0 lamT sigK ∧
      stiffeningWorkInfty D lam0 lamT sigK
          (unconstrainedOptimalStiffeningDuration lam0 lamT sigK) ≤
        stiffeningWorkInfty D lam0 lamT sigK T := by
  by_cases hlt : sigK < criticalStiffeningNoise lam0 lamT
  · obtain ⟨hpos, hmin⟩ := stiffeningWorkInfty_gt_of_lt_critical hD hlam0 hsig hlt
    refine ⟨hpos.le, ?_⟩
    rcases eq_or_ne T (unconstrainedOptimalStiffeningDuration lam0 lamT sigK) with rfl | hne
    · exact le_rfl
    · exact (hmin T hT hne).le
  · obtain ⟨hz, hmin⟩ := stiffeningWorkInfty_gt_of_ge_critical hD hlam0 hsig (not_lt.mp hlt)
    rw [hz]; refine ⟨le_rfl, ?_⟩
    rcases eq_or_ne T 0 with rfl | hne
    · exact le_rfl
    · exact (hmin T hT hne).le

/-- Analytical proof of the two-parameter unconstrained infimum reduction (`0 < D`, `0 < lam0`,
`lam0 ≤ lamT`, `0 < sigK`): both `stiffeningWorkCosh` on `[0, ∞) × ℝ` and `stiffeningWorkInfty` on
`[0, ∞)` are bounded below, and their infima coincide at
`stiffeningWorkInfty D lam0 lamT sigK (unconstrainedOptimalStiffeningDuration lam0 lamT sigK)`. -/
theorem iInf_stiffeningWorkCosh_eq_iInf_stiffeningWorkInfty {D lam0 lamT sigK : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlam_le : lam0 ≤ lamT) (hsig : 0 < sigK) :
    BddBelow (Set.range fun p : {T : ℝ // 0 ≤ T} × ℝ ↦
        stiffeningWorkCosh D lam0 lamT sigK p.1.1 p.2) ∧
      BddBelow (Set.range fun T : {T : ℝ // 0 ≤ T} ↦
        stiffeningWorkInfty D lam0 lamT sigK T.1) ∧
      (⨅ p : {T : ℝ // 0 ≤ T} × ℝ, stiffeningWorkCosh D lam0 lamT sigK p.1.1 p.2) =
        (⨅ T : {T : ℝ // 0 ≤ T}, stiffeningWorkInfty D lam0 lamT sigK T.1) ∧
      (⨅ T : {T : ℝ // 0 ≤ T}, stiffeningWorkInfty D lam0 lamT sigK T.1) =
        stiffeningWorkInfty D lam0 lamT sigK
          (unconstrainedOptimalStiffeningDuration lam0 lamT sigK) := by
  set Topt : ℝ := unconstrainedOptimalStiffeningDuration lam0 lamT sigK
  set Wmin : ℝ := stiffeningWorkInfty D lam0 lamT sigK Topt
  have hTopt_nn : 0 ≤ Topt := (stiffeningWorkInfty_opt_le hD hlam0 hsig le_rfl).1
  have hcosh_ge : ∀ p : {T : ℝ // 0 ≤ T} × ℝ,
      Wmin ≤ stiffeningWorkCosh D lam0 lamT sigK p.1.1 p.2 := fun ⟨⟨T, hT⟩, c⟩ ↦ by
    rw [← stiffeningReducedWork_coshSol hD hlam0]
    have hvar := exists_stiffeningWorkInfty_le_stiffeningReducedWork hD hlam0 hlam_le hsig hT
      (contDiff_stiffeningCoshSol D lam0 sigK c).contDiffOn
      (fun t _ ↦ stiffeningCoshSol_pos hD hlam0 sigK c t) (stiffeningCoshSol_zero D lam0 sigK c)
    exact (stiffeningWorkInfty_opt_le hD hlam0 hsig hvar.1).2.trans hvar.2
  have hinf_ge : ∀ T : {T : ℝ // 0 ≤ T}, Wmin ≤ stiffeningWorkInfty D lam0 lamT sigK T.1 :=
    fun ⟨T, hT⟩ ↦ (stiffeningWorkInfty_opt_le hD hlam0 hsig hT).2
  have hbdd_cosh : BddBelow (Set.range fun p : {T : ℝ // 0 ≤ T} × ℝ ↦
      stiffeningWorkCosh D lam0 lamT sigK p.1.1 p.2) :=
    ⟨Wmin, by rintro _ ⟨p, rfl⟩; exact hcosh_ge p⟩
  have hbdd_inf : BddBelow (Set.range fun T : {T : ℝ // 0 ≤ T} ↦
      stiffeningWorkInfty D lam0 lamT sigK T.1) :=
    ⟨Wmin, by rintro _ ⟨T, rfl⟩; exact hinf_ge T⟩
  have hiInf_infty : (⨅ T : {T : ℝ // 0 ≤ T}, stiffeningWorkInfty D lam0 lamT sigK T.1) = Wmin :=
    le_antisymm (ciInf_le hbdd_inf ⟨Topt, hTopt_nn⟩) (le_ciInf hinf_ge)
  have hiInf_cosh : (⨅ p : {T : ℝ // 0 ≤ T} × ℝ,
      stiffeningWorkCosh D lam0 lamT sigK p.1.1 p.2) = Wmin :=
    le_antisymm (ge_of_tendsto' (tendsto_stiffeningWorkCosh_atTop hD hlam0 hsig lamT Topt) fun c ↦
      ciInf_le hbdd_cosh (⟨Topt, hTopt_nn⟩, c)) (le_ciInf hcosh_ge)
  exact ⟨hbdd_cosh, hbdd_inf, hiInf_cosh.trans hiInf_infty.symm, hiInf_infty⟩

/-- Zero-duration value `W̄_∞(0) = (D / 2) (λ_T / λ₀ - 1)` of `stiffeningWorkInfty`. -/
theorem stiffeningWorkInfty_zero (D lam0 lamT sigK : ℝ) :
    stiffeningWorkInfty D lam0 lamT sigK 0 = (D / 2) * (lamT / lam0 - 1) := by
  rw [stiffeningWorkInfty_apply]; simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
  by_cases hl : lam0 = 0
  · subst hl; simp; ring
  · field_simp; ring

/-- Initial derivative `W̄_∞'(0) = (2 D σ_k / λ₀) (σ_k - (λ_T - λ₀) / 2)` (`lam0 ≠ 0`). -/
theorem hasDerivAt_stiffeningWorkInfty_zero {lam0 : ℝ} (hlam0 : lam0 ≠ 0) (D lamT sigK : ℝ) :
    HasDerivAt (stiffeningWorkInfty D lam0 lamT sigK)
      ((2 * D * sigK / lam0) * (sigK - (lamT - lam0) / 2)) 0 := by
  rw [stiffeningWorkInfty_def]
  have hexp : HasDerivAt (fun T : ℝ ↦ Real.exp (-2 * sigK * T)) (-2 * sigK) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * sigK)).exp
  refine (((hexp.const_mul ((D / 2) * ((lamT - 2 * sigK) / lam0))).fun_add
    ((hasDerivAt_id (0 : ℝ)).const_mul (D * sigK))).fun_add
    (hasDerivAt_const (0 : ℝ) (D * (sigK / lam0 - 1 / 2)))).congr_deriv ?_
  simp only [mul_one, add_zero]; field_simp; ring

/-- Quadratic small-`T` Taylor remainder `W̄_∞(T) - (W̄_∞(0) + W̄_∞'(0) T) = O(T²)` as `T → 0`. -/
theorem stiffeningWorkInfty_smallT_isBigO {lam0 : ℝ} (hlam0 : lam0 ≠ 0) (D lamT sigK : ℝ) :
    (fun T ↦ stiffeningWorkInfty D lam0 lamT sigK T -
        (stiffeningWorkInfty D lam0 lamT sigK 0 +
          (2 * D * sigK / lam0) * (sigK - (lamT - lam0) / 2) * T)) =O[𝓝 0]
      (fun T ↦ T ^ 2) := by
  let C : ℝ := (D / 2) * ((lamT - 2 * sigK) / lam0)
  have hrem : ∀ T : ℝ, stiffeningWorkInfty D lam0 lamT sigK T -
        (stiffeningWorkInfty D lam0 lamT sigK 0 +
          (2 * D * sigK / lam0) * (sigK - (lamT - lam0) / 2) * T) =
      C * (Real.exp (-2 * sigK * T) - 1 - (-2 * sigK * T)) := fun T ↦ by
    rw [stiffeningWorkInfty_apply, stiffeningWorkInfty_zero]; dsimp [C]; field_simp; ring
  rw [Asymptotics.isBigO_iff]; refine ⟨|C| * (4 * sigK ^ 2), ?_⟩
  have hcont : ContinuousAt (fun T : ℝ ↦ |-2 * sigK * T|) 0 :=
    (continuous_const.mul continuous_id).abs.continuousAt
  filter_upwards [hcont.preimage_mem_nhds
    (by simpa using Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with T hT
  rw [hrem T, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
  exact (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hT) (abs_nonneg C)).trans_eq
    (by ring)

/-- Exact sign-change trichotomy of `W̄_∞'(0)` across `criticalStiffeningNoise`. -/
theorem deriv_stiffeningWorkInfty_zero_sign_trichotomy {D lam0 sigK : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hsig : 0 < sigK) (lamT : ℝ) :
    (deriv (stiffeningWorkInfty D lam0 lamT sigK) 0 < 0 ↔
        sigK < criticalStiffeningNoise lam0 lamT) ∧
      (deriv (stiffeningWorkInfty D lam0 lamT sigK) 0 = 0 ↔
        sigK = criticalStiffeningNoise lam0 lamT) ∧
      (0 < deriv (stiffeningWorkInfty D lam0 lamT sigK) 0 ↔
        criticalStiffeningNoise lam0 lamT < sigK) := by
  rw [(hasDerivAt_stiffeningWorkInfty_zero hlam0.ne' D lamT sigK).deriv,
    criticalStiffeningNoise_def]
  have hpref : 0 < 2 * D * sigK / lam0 := by positivity
  refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpref (by linarith)⟩,
    ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, mul_zero]⟩,
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hpref (by linarith)⟩⟩
  rcases mul_eq_zero.mp h with h0 | h0 <;> linarith

/-! ### 4. End-point-constrained stiffening (`w(T) = D / λ_T`), discrepancy, and global optimum -/

/-- Minimum duration threshold `T_min = log(λ_T / λ₀) / (2 σ_k)` for end-point-constrained
stiffening within the hyperbolic-cosine ansatz. -/
noncomputable def stiffeningMinDuration (lam0 lamT sigK : ℝ) : ℝ :=
  Real.log (lamT / lam0) / (2 * sigK)

lemma stiffeningMinDuration_def (lam0 lamT sigK : ℝ) :
    stiffeningMinDuration lam0 lamT sigK = Real.log (lamT / lam0) / (2 * sigK) := by rfl

/-- Strict positivity of `stiffeningMinDuration` in the stiffening regime `0 < lam0 < lamT`. -/
theorem stiffeningMinDuration_pos {lam0 lamT sigK : ℝ} (hlam0 : 0 < lam0)
    (hlt : lam0 < lamT) (hsig : 0 < sigK) :
    0 < stiffeningMinDuration lam0 lamT sigK := by
  rw [stiffeningMinDuration_def]
  exact div_pos (Real.log_pos ((one_lt_div hlam0).mpr hlt)) (by positivity)

/-- Integration constant `c(T) = artanh((cosh(σ_k T) - √(λ₀ / λ_T)) / sinh(σ_k T)) / (2 σ_k)`
enforcing `w_c(T) = D / λ_T` for `T > T_min`. -/
noncomputable def stiffeningConstrainedParam (lam0 lamT sigK T : ℝ) : ℝ :=
  Real.artanh ((Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T)) /
    (2 * sigK)

lemma stiffeningConstrainedParam_def (lam0 lamT sigK T : ℝ) :
    stiffeningConstrainedParam lam0 lamT sigK T =
      Real.artanh ((Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T)) /
        (2 * sigK) := by rfl

private lemma stiffeningCoshSol_eq_end_iff_tanh {D lam0 lamT sigK T c : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    stiffeningCoshSol D lam0 sigK c T = D / lamT ↔
      Real.tanh (2 * c * sigK) =
        (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T) := by
  have hsinh_pos : 0 < Real.sinh (sigK * T) := Real.sinh_pos_iff.mpr (by positivity)
  have hcosh_pos : 0 < Real.cosh (2 * c * sigK) := Real.cosh_pos _
  have hcoshT_pos : 0 < Real.cosh (sigK * (T - 2 * c)) := Real.cosh_pos _
  have hr_pos : 0 < Real.sqrt (lam0 / lamT) := Real.sqrt_pos.mpr (by positivity)
  have hsq_iff : stiffeningCoshSol D lam0 sigK c T = D / lamT ↔
      (Real.cosh (sigK * (T - 2 * c)) / Real.cosh (2 * c * sigK)) ^ 2 =
        Real.sqrt (lam0 / lamT) ^ 2 := by
    rw [stiffeningCoshSol_apply, Real.sq_sqrt (by positivity), div_pow]
    have hD_ne := hD.ne'; have hl0_ne := hlam0.ne'; have hlT_ne := hlamT.ne'
    have hc_ne : Real.cosh (2 * c * sigK) ^ 2 ≠ 0 := by positivity
    constructor <;> intro h <;> { field_simp at h ⊢; linarith }
  have hlin : Real.cosh (sigK * (T - 2 * c)) / Real.cosh (2 * c * sigK) =
      Real.cosh (sigK * T) - Real.sinh (sigK * T) * Real.tanh (2 * c * sigK) := by
    rw [show sigK * (T - 2 * c) = sigK * T - 2 * c * sigK by ring,
      Real.cosh_sub, Real.tanh_eq_sinh_div_cosh]
    have hc_ne := hcosh_pos.ne'; field_simp
  rw [hsq_iff, sq_eq_sq₀ (by positivity) hr_pos.le, hlin]
  have hs_ne := hsinh_pos.ne'; constructor <;> intro h <;> { field_simp at h ⊢; linarith }

private lemma stiffeningConstrainedArg_mem_Ioo_iff {lam0 lamT sigK T : ℝ}
    (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T) ∈
        Set.Ioo (-1 : ℝ) 1 ↔
      stiffeningMinDuration lam0 lamT sigK < T := by
  have hlamT : 0 < lamT := hlam0.trans hlt
  have hx_pos : 0 < sigK * T := by positivity
  have hsinh_pos : 0 < Real.sinh (sigK * T) := Real.sinh_pos_iff.mpr hx_pos
  set r : ℝ := Real.sqrt (lam0 / lamT)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact (div_lt_one hlamT).mpr hlt
  have hgt_neg1 : -1 < (Real.cosh (sigK * T) - r) / Real.sinh (sigK * T) := by
    rw [lt_div_iff₀ hsinh_pos]
    have hsum : Real.cosh (sigK * T) + Real.sinh (sigK * T) = Real.exp (sigK * T) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_gt1 : 1 < Real.exp (sigK * T) := Real.one_lt_exp_iff.mpr hx_pos
    linarith
  rw [Set.mem_Ioo, and_iff_right hgt_neg1, div_lt_one hsinh_pos]
  have hdiff : Real.cosh (sigK * T) - Real.sinh (sigK * T) = Real.exp (-(sigK * T)) :=
    Real.cosh_sub_sinh (sigK * T)
  rw [show (Real.cosh (sigK * T) - r < Real.sinh (sigK * T)) ↔ Real.exp (-(sigK * T)) < r by
      constructor <;> intro h <;> linarith,
    stiffeningMinDuration_def, div_lt_iff₀ (by positivity),
    ← sq_lt_sq₀ (Real.exp_pos _).le hr_pos.le]
  have hexp2 : Real.exp (-(sigK * T)) ^ 2 = (Real.exp (sigK * T * 2))⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hr2 : r ^ 2 = (lamT / lam0)⁻¹ := by dsimp [r]; rw [Real.sq_sqrt (by positivity), inv_div]
  rw [hexp2, hr2, inv_lt_inv₀ (Real.exp_pos _) (div_pos hlamT hlam0),
    ← Real.log_lt_iff_lt_exp (div_pos hlamT hlam0)]
  exact Iff.of_eq (by ring_nf)

/-- Within the `cosh` family `stiffeningCoshSol` (`0 < D`, `0 < lam0 < lamT`, `0 < sigK`, `0 < T`),
a real parameter `c` satisfying `w_c(T) = D / λ_T` exists if and only if
`stiffeningMinDuration lam0 lamT sigK < T`. -/
theorem exists_stiffeningCoshSol_eq_end_iff {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    (∃ c : ℝ, stiffeningCoshSol D lam0 sigK c T = D / lamT) ↔
      stiffeningMinDuration lam0 lamT sigK < T := by
  have hlamT : 0 < lamT := hlam0.trans hlt
  rw [← stiffeningConstrainedArg_mem_Ioo_iff hlam0 hlt hsig hT]
  set ξ : ℝ := (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T)
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hξ ↦ ⟨Real.artanh ξ / (2 * sigK), ?_⟩⟩
  · have hc' : Real.tanh (2 * c * sigK) = ξ :=
      (stiffeningCoshSol_eq_end_iff_tanh hD hlam0 hlamT hsig hT).mp hc
    rw [← hc']; exact Real.tanh_bijOn.mapsTo (Set.mem_univ _)
  · rw [stiffeningCoshSol_eq_end_iff_tanh hD hlam0 hlamT hsig hT,
      show 2 * (Real.artanh ξ / (2 * sigK)) * sigK = Real.artanh ξ by have := hsig.ne'; field_simp]
    exact Real.tanh_artanh hξ

/-- For `T > stiffeningMinDuration lam0 lamT sigK` (`0 < D`, `0 < lam0 < lamT`, `0 < sigK`), the
`Real.artanh` argument lies in `(-1, 1)` and `stiffeningConstrainedParam` is the unique `c : ℝ`
satisfying `stiffeningCoshSol D lam0 sigK c T = D / lamT`. -/
theorem stiffeningCoshSol_eq_end_iff_eq_constrainedParam {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK)
    (hT_gt : stiffeningMinDuration lam0 lamT sigK < T) :
    (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T) ∈
        Set.Ioo (-1 : ℝ) 1 ∧
      ∀ c : ℝ, stiffeningCoshSol D lam0 sigK c T = D / lamT ↔
        c = stiffeningConstrainedParam lam0 lamT sigK T := by
  have hT_pos : 0 < T := (stiffeningMinDuration_pos hlam0 hlt hsig).trans hT_gt
  have hlamT : 0 < lamT := hlam0.trans hlt
  have hmem : (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T) ∈
      Set.Ioo (-1 : ℝ) 1 := (stiffeningConstrainedArg_mem_Ioo_iff hlam0 hlt hsig hT_pos).mpr hT_gt
  refine ⟨hmem, fun c ↦ ?_⟩
  rw [stiffeningCoshSol_eq_end_iff_tanh hD hlam0 hlamT hsig hT_pos, stiffeningConstrainedParam_def]
  set ξ : ℝ := (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T)
  have hs : sigK ≠ 0 := hsig.ne'
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← h, Real.artanh_tanh]; field_simp
  · rintro rfl
    rw [show 2 * (Real.artanh ξ / (2 * sigK)) * sigK = Real.artanh ξ by field_simp]
    exact Real.tanh_artanh hmem

/-- Full positive boundary-value solution
`w(t) = ((√(D / λ₀) sinh(σ_k (T - t)) + √(D / λ_T) sinh(σ_k t)) / sinh(σ_k T))²` of the stiffening
Euler-Lagrange ODE on `[0, T]` for any `T > 0`. -/
noncomputable def stiffeningBVPSol (D lam0 lamT sigK T t : ℝ) : ℝ :=
  ((Real.sqrt (D / lam0) * Real.sinh (sigK * (T - t)) +
      Real.sqrt (D / lamT) * Real.sinh (sigK * t)) / Real.sinh (sigK * T)) ^ 2

lemma stiffeningBVPSol_def (D lam0 lamT sigK T : ℝ) :
    stiffeningBVPSol D lam0 lamT sigK T = fun t ↦
      ((Real.sqrt (D / lam0) * Real.sinh (sigK * (T - t)) +
          Real.sqrt (D / lamT) * Real.sinh (sigK * t)) / Real.sinh (sigK * T)) ^ 2 := by rfl

@[simp]
lemma stiffeningBVPSol_apply (D lam0 lamT sigK T t : ℝ) :
    stiffeningBVPSol D lam0 lamT sigK T t =
      ((Real.sqrt (D / lam0) * Real.sinh (sigK * (T - t)) +
          Real.sqrt (D / lamT) * Real.sinh (sigK * t)) / Real.sinh (sigK * T)) ^ 2 := by rfl

/-- Smoothness of `stiffeningBVPSol` in time. -/
theorem contDiff_stiffeningBVPSol (D lam0 lamT sigK T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (stiffeningBVPSol D lam0 lamT sigK T) := by
  rw [stiffeningBVPSol_def]
  exact (((contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul contDiff_id)))).div_const _).pow 2

private noncomputable def bvpRoot (D lam0 lamT sigK T s : ℝ) : ℝ :=
  (Real.sqrt (D / lam0) * Real.sinh (sigK * (T - s)) +
    Real.sqrt (D / lamT) * Real.sinh (sigK * s)) / Real.sinh (sigK * T)

private noncomputable def bvpRootDeriv (D lam0 lamT sigK T s : ℝ) : ℝ :=
  sigK * (-Real.sqrt (D / lam0) * Real.cosh (sigK * (T - s)) +
    Real.sqrt (D / lamT) * Real.cosh (sigK * s)) / Real.sinh (sigK * T)

private lemma hasDerivAt_bvpRoot (D lam0 lamT sigK T s : ℝ) :
    HasDerivAt (bvpRoot D lam0 lamT sigK T) (bvpRootDeriv D lam0 lamT sigK T s) s ∧
      HasDerivAt (bvpRootDeriv D lam0 lamT sigK T)
        (sigK ^ 2 * bvpRoot D lam0 lamT sigK T s) s := by
  have harg1 : HasDerivAt (fun r : ℝ ↦ sigK * (T - r)) (-sigK) s := by
    simpa using ((hasDerivAt_const s T).fun_sub (hasDerivAt_id s)).const_mul sigK
  have harg2 : HasDerivAt (fun r : ℝ ↦ sigK * r) sigK s := by
    simpa using (hasDerivAt_id s).const_mul sigK
  exact ⟨((((harg1.sinh.const_mul _).fun_add (harg2.sinh.const_mul _)).div_const _)).congr_deriv
      (by dsimp [bvpRootDeriv]; ring),
    (((((harg1.cosh.const_mul _).fun_add (harg2.cosh.const_mul _)).const_mul sigK).div_const
      _)).congr_deriv (by dsimp [bvpRoot]; ring)⟩

private lemma bvpRoot_pos_on_Icc {D lam0 lamT sigK T t : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) : 0 < bvpRoot D lam0 lamT sigK T t := by
  dsimp [bvpRoot]
  have ha : 0 < Real.sqrt (D / lam0) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (D / lamT) := Real.sqrt_pos.mpr (by positivity)
  refine div_pos ?_ (Real.sinh_pos_iff.mpr (mul_pos hsig hT))
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [sub_zero, mul_zero, Real.sinh_zero, add_zero]
    exact mul_pos ha (Real.sinh_pos_iff.mpr (mul_pos hsig hT))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le (Real.sinh_nonneg_iff.mpr (mul_nonneg hsig.le (sub_nonneg.mpr ht.2))))
      (mul_pos hb (Real.sinh_pos_iff.mpr (mul_pos hsig ht_pos)))

/-- For every `0 < T` (including `0 < T ≤ T_min`), `stiffeningBVPSol` is strictly positive on
`[0, T]`, matches both boundary conditions `w(0) = D / λ₀` and `w(T) = D / λ_T`, and solves the
stiffening Euler-Lagrange ODE for all `t : ℝ`. -/
theorem stiffeningBVPSol_properties {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    (∀ t ∈ Set.Icc 0 T, 0 < stiffeningBVPSol D lam0 lamT sigK T t) ∧
      stiffeningBVPSol D lam0 lamT sigK T 0 = D / lam0 ∧
      stiffeningBVPSol D lam0 lamT sigK T T = D / lamT ∧
      ∀ t : ℝ, deriv (stiffeningBVPSol D lam0 lamT sigK T) t ^ 2 -
        2 * deriv (deriv (stiffeningBVPSol D lam0 lamT sigK T)) t *
          stiffeningBVPSol D lam0 lamT sigK T t +
        4 * sigK ^ 2 * stiffeningBVPSol D lam0 lamT sigK T t ^ 2 = 0 := by
  have hS_ne : Real.sinh (sigK * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hsig hT)).ne'
  refine ⟨fun t ht ↦ sq_pos_of_pos (bvpRoot_pos_on_Icc hD hlam0 hlamT hsig hT ht),
    ?_, ?_, fun t ↦ sq_solves_stiffening_el
      (fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).1)
      (fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).2) t⟩
  · rw [stiffeningBVPSol_apply]; simp only [sub_zero, mul_zero, Real.sinh_zero, add_zero]
    rw [mul_div_cancel_right₀ _ hS_ne, Real.sq_sqrt (by positivity)]
  · rw [stiffeningBVPSol_apply]; simp only [sub_self, mul_zero, Real.sinh_zero, zero_add]
    rw [mul_div_cancel_right₀ _ hS_ne, Real.sq_sqrt (by positivity)]

/-- Above `stiffeningMinDuration`, `stiffeningCoshSol` at `stiffeningConstrainedParam` coincides
identically with `stiffeningBVPSol`. -/
theorem stiffeningCoshSol_constrainedParam_eq_bvpSol {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK)
    (hT_gt : stiffeningMinDuration lam0 lamT sigK < T) :
    stiffeningCoshSol D lam0 sigK (stiffeningConstrainedParam lam0 lamT sigK T) =
      stiffeningBVPSol D lam0 lamT sigK T := by
  have hT_pos : 0 < T := (stiffeningMinDuration_pos hlam0 hlt hsig).trans hT_gt
  have hlamT : 0 < lamT := hlam0.trans hlt
  have hmem := (stiffeningCoshSol_eq_end_iff_eq_constrainedParam hD hlam0 hlt hsig hT_gt).1
  set c : ℝ := stiffeningConstrainedParam lam0 lamT sigK T
  have htanh : Real.tanh (2 * c * sigK) =
      (Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T) := by
    dsimp [c]; rw [stiffeningConstrainedParam_def,
      show 2 * (Real.artanh ((Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) /
          Real.sinh (sigK * T)) / (2 * sigK)) * sigK =
        Real.artanh ((Real.cosh (sigK * T) - Real.sqrt (lam0 / lamT)) / Real.sinh (sigK * T)) by
          have := hsig.ne'; field_simp, Real.tanh_artanh hmem]
  have hS_ne : Real.sinh (sigK * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hsig hT_pos)).ne'
  have hc_ne : Real.cosh (2 * c * sigK) ≠ 0 := (Real.cosh_pos _).ne'
  have hsqrt_mul : Real.sqrt (D / lam0) * Real.sqrt (lam0 / lamT) = Real.sqrt (D / lamT) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; have := hlam0.ne'; field_simp
  ext t
  have hcos_div : Real.cosh (sigK * (t - 2 * c)) / Real.cosh (2 * c * sigK) =
      Real.cosh (sigK * t) - Real.sinh (sigK * t) * Real.tanh (2 * c * sigK) := by
    rw [show sigK * (t - 2 * c) = sigK * t - 2 * c * sigK by ring,
      Real.cosh_sub, Real.tanh_eq_sinh_div_cosh]; field_simp
  have hsinh_diff : Real.cosh (sigK * t) * Real.sinh (sigK * T) -
      Real.sinh (sigK * t) * Real.cosh (sigK * T) = Real.sinh (sigK * (T - t)) := by
    rw [show sigK * (T - t) = sigK * T - sigK * t by ring, Real.sinh_sub]; ring
  have hroot : Real.sqrt (D / lam0) *
      (Real.cosh (sigK * (t - 2 * c)) / Real.cosh (2 * c * sigK)) =
      bvpRoot D lam0 lamT sigK T t := by
    rw [hcos_div, htanh]; dsimp [bvpRoot]; rw [← hsinh_diff, ← hsqrt_mul]; field_simp; ring
  rw [← show (Real.sqrt (D / lam0) *
      (Real.cosh (sigK * (t - 2 * c)) / Real.cosh (2 * c * sigK))) ^ 2 =
      stiffeningCoshSol D lam0 sigK c t by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), stiffeningCoshSol_apply]; ring,
    hroot, stiffeningBVPSol_apply]; rfl

/-- Concrete witness at `D = 1, λ₀ = 1, λ_T = 3, σ_k = 1` and `T = T_min / 2 = log 3 / 4 > 0`
demonstrating that `stiffeningCoshSol` admits no real parameter `c` with `w_c(T) = 1 / 3`, whereas
`stiffeningBVPSol` is a smooth strictly positive solution on `[0, T]` of the Euler-Lagrange ODE
with `w(0) = 1` and `w(T) = 1 / 3`. -/
theorem stiffening_cosh_ansatz_discrepancy_counterexample :
    let T := stiffeningMinDuration 1 3 1 / 2
    T = Real.log 3 / 4 ∧ 0 < T ∧ T ≤ stiffeningMinDuration 1 3 1 ∧
      (¬ ∃ c : ℝ, stiffeningCoshSol 1 1 1 c T = 1 / 3) ∧
      ContDiff ℝ (⊤ : ℕ∞) (stiffeningBVPSol 1 1 3 1 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < stiffeningBVPSol 1 1 3 1 T t) ∧
      stiffeningBVPSol 1 1 3 1 T 0 = 1 ∧ stiffeningBVPSol 1 1 3 1 T T = 1 / 3 ∧
      ∀ t : ℝ, deriv (stiffeningBVPSol 1 1 3 1 T) t ^ 2 -
        2 * deriv (deriv (stiffeningBVPSol 1 1 3 1 T)) t * stiffeningBVPSol 1 1 3 1 T t +
        4 * (1 : ℝ) ^ 2 * stiffeningBVPSol 1 1 3 1 T t ^ 2 = 0 := by
  dsimp only
  have hmin_pos : 0 < stiffeningMinDuration 1 3 1 :=
    stiffeningMinDuration_pos zero_lt_one (by norm_num) zero_lt_one
  set T : ℝ := stiffeningMinDuration 1 3 1 / 2
  have hT_pos : 0 < T := half_pos hmin_pos
  have hT_le : T ≤ stiffeningMinDuration 1 3 1 := (half_lt_self hmin_pos).le
  have hno_c : ¬ ∃ c : ℝ, stiffeningCoshSol 1 1 1 c T = 1 / 3 := by
    rw [exists_stiffeningCoshSol_eq_end_iff (D := 1) (lam0 := 1) (lamT := 3) (sigK := 1)
      zero_lt_one zero_lt_one (by norm_num) zero_lt_one hT_pos]
    exact not_lt.mpr hT_le
  obtain ⟨hbvp_pos, hbvp_0, hbvp_T, hbvp_el⟩ :=
    stiffeningBVPSol_properties (D := 1) (lam0 := 1) (lamT := 3) (sigK := 1) (T := T)
      zero_lt_one zero_lt_one (by norm_num) zero_lt_one hT_pos
  rw [div_one] at hbvp_0
  exact ⟨by dsimp [T]; rw [stiffeningMinDuration_def]; ring, hT_pos, hT_le, hno_c,
    contDiff_stiffeningBVPSol 1 1 3 1 T, hbvp_pos, hbvp_0, hbvp_T, hbvp_el⟩

/-- Closed-form end-point-constrained mean stiffening work
`(D / 2) log(λ_T / λ₀) + D σ_k (((1 / λ₀ + 1 / λ_T) cosh(σ_k T) - 2 / √(λ₀ λ_T)) / sinh(σ_k T))`
valid for every duration `T > 0`. -/
noncomputable def constrainedStiffeningWork (D lam0 lamT sigK T : ℝ) : ℝ :=
  (D / 2) * Real.log (lamT / lam0) +
    D * sigK * (((1 / lam0 + 1 / lamT) * Real.cosh (sigK * T) -
      2 / Real.sqrt (lam0 * lamT)) / Real.sinh (sigK * T))

lemma constrainedStiffeningWork_def (D lam0 lamT sigK : ℝ) :
    constrainedStiffeningWork D lam0 lamT sigK = fun T ↦
      (D / 2) * Real.log (lamT / lam0) +
        D * sigK * (((1 / lam0 + 1 / lamT) * Real.cosh (sigK * T) -
          2 / Real.sqrt (lam0 * lamT)) / Real.sinh (sigK * T)) := by rfl

@[simp]
lemma constrainedStiffeningWork_apply (D lam0 lamT sigK T : ℝ) :
    constrainedStiffeningWork D lam0 lamT sigK T =
      (D / 2) * Real.log (lamT / lam0) +
        D * sigK * (((1 / lam0 + 1 / lamT) * Real.cosh (sigK * T) -
          2 / Real.sqrt (lam0 * lamT)) / Real.sinh (sigK * T)) := by rfl

/-- Closed-form evaluation of `stiffeningReducedWork` along `stiffeningBVPSol` for any `T > 0`. -/
theorem stiffeningReducedWork_bvpSol {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    stiffeningReducedWork D sigK lam0 lamT (stiffeningBVPSol D lam0 lamT sigK T) T =
      constrainedStiffeningWork D lam0 lamT sigK T := by
  let z := bvpRoot D lam0 lamT sigK T; let z' := bvpRootDeriv D lam0 lamT sigK T
  have hS_ne : Real.sinh (sigK * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hsig hT)).ne'
  have hz_ne : ∀ t ∈ Set.uIcc 0 T, z t ≠ 0 := by
    rw [Set.uIcc_of_le hT.le]; exact fun t ht ↦ (bvpRoot_pos_on_Icc hD hlam0 hlamT hsig hT ht).ne'
  have hint : (∫ t in (0 : ℝ)..T, (deriv (stiffeningBVPSol D lam0 lamT sigK T) t ^ 2 /
      (4 * stiffeningBVPSol D lam0 lamT sigK T t) +
      sigK ^ 2 * stiffeningBVPSol D lam0 lamT sigK T t)) = z T * z' T - z 0 * z' 0 :=
    integral_stiffening_action_sq (fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).1)
      (fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).2) hz_ne
  obtain ⟨_, hw0, hwT, _⟩ := stiffeningBVPSol_properties hD hlam0 hlamT hsig hT
  let a : ℝ := Real.sqrt (D / lam0); let b : ℝ := Real.sqrt (D / lamT)
  have ha_sq : a ^ 2 = D / lam0 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = D / lamT := Real.sq_sqrt (by positivity)
  have hab : a * b = D / Real.sqrt (lam0 * lamT) := by
    dsimp [a, b]; rw [← Real.sqrt_mul (by positivity),
      show (D / lam0) * (D / lamT) = D ^ 2 / (lam0 * lamT) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hD.le]
  have hz0 : z 0 = a := by
    dsimp [z, bvpRoot, a]; simp only [sub_zero, mul_zero, Real.sinh_zero, add_zero]
    exact mul_div_cancel_right₀ a hS_ne
  have hzT : z T = b := by
    dsimp [z, bvpRoot, b]; simp only [sub_self, mul_zero, Real.sinh_zero, zero_add]
    exact mul_div_cancel_right₀ b hS_ne
  have hz'0 : z' 0 = sigK * (-a * Real.cosh (sigK * T) + b) / Real.sinh (sigK * T) := by
    dsimp [z', bvpRootDeriv, a, b]; simp
  have hz'T : z' T = sigK * (-a + b * Real.cosh (sigK * T)) / Real.sinh (sigK * T) := by
    dsimp [z', bvpRootDeriv, a, b]; simp
  have hact : z T * z' T - z 0 * z' 0 = D * sigK *
      (((1 / lam0 + 1 / lamT) * Real.cosh (sigK * T) - 2 / Real.sqrt (lam0 * lamT)) /
        Real.sinh (sigK * T)) := by
    rw [hz0, hzT, hz'0, hz'T, show b * (sigK * (-a + b * Real.cosh (sigK * T)) /
          Real.sinh (sigK * T)) - a * (sigK * (-a * Real.cosh (sigK * T) + b) /
          Real.sinh (sigK * T)) = sigK * ((a ^ 2 + b ^ 2) * Real.cosh (sigK * T) - 2 * (a * b)) /
          Real.sinh (sigK * T) by field_simp; ring, ha_sq, hb_sq, hab]; ring
  have hbnd : ((lamT * (D / lamT) - D * Real.log (D / lamT)) -
      (lam0 * (D / lam0) - D * Real.log (D / lam0))) / 2 = (D / 2) * Real.log (lamT / lam0) := by
    have hlog : Real.log (D / lam0) - Real.log (D / lamT) = Real.log (lamT / lam0) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1
      have := hD.ne'; have := hlam0.ne'; have := hlamT.ne'; field_simp
    rw [mul_div_cancel₀ D hlam0.ne', mul_div_cancel₀ D hlamT.ne']
    linear_combination (D / 2) * hlog
  rw [stiffeningReducedWork_def, hw0, hwT, hbnd, hint, hact, constrainedStiffeningWork_apply]

/-- Above `stiffeningMinDuration`, `stiffeningWorkCosh` at `stiffeningConstrainedParam` agrees with
`constrainedStiffeningWork`. -/
theorem stiffeningWorkCosh_constrainedParam_eq {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK)
    (hT_gt : stiffeningMinDuration lam0 lamT sigK < T) :
    stiffeningWorkCosh D lam0 lamT sigK T (stiffeningConstrainedParam lam0 lamT sigK T) =
      constrainedStiffeningWork D lam0 lamT sigK T := by
  have hT_pos : 0 < T := (stiffeningMinDuration_pos hlam0 hlt hsig).trans hT_gt
  rw [← stiffeningReducedWork_coshSol hD hlam0,
    stiffeningCoshSol_constrainedParam_eq_bvpSol hD hlam0 hlt hsig hT_gt,
    stiffeningReducedWork_bvpSol hD hlam0 (hlam0.trans hlt) hsig hT_pos]

/-- Variational optimality of `stiffeningBVPSol` at fixed duration `T > 0`: among all `C¹` strictly
positive variance trajectories `w` on `[0, T]` with `w(0) = D / λ₀` and `w(T) = D / λ_T`,
`stiffeningBVPSol` minimizes `stiffeningReducedWork`, attaining `constrainedStiffeningWork`. -/
theorem constrainedStiffeningWork_le_stiffeningReducedWork {D lam0 lamT sigK T : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Set.Icc 0 T)) (hw_pos : ∀ t ∈ Set.Icc 0 T, 0 < w t)
    (hw0 : w 0 = D / lam0) (hwT : w T = D / lamT) :
    constrainedStiffeningWork D lam0 lamT sigK T ≤
      stiffeningReducedWork D sigK lam0 lamT w T := by
  rw [← stiffeningReducedWork_bvpSol hD hlam0 hlamT hsig hT]
  obtain ⟨_, hb0, hbT, _⟩ := stiffeningBVPSol_properties hD hlam0 hlamT hsig hT
  have hS_ne : Real.sinh (sigK * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hsig hT)).ne'
  let z0 := bvpRoot D lam0 lamT sigK T; let z0' := bvpRootDeriv D lam0 lamT sigK T
  let z : ℝ → ℝ := fun s ↦ Real.sqrt (w s); let v : ℝ → ℝ := derivWithin w (Set.Icc 0 T)
  let z' : ℝ → ℝ := fun s ↦ v s / (2 * z s)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := hw.continuousOn.sqrt
  have hz'_cont : ContinuousOn z' (Set.Icc 0 T) :=
    hv_cont.div (continuousOn_const.mul hz_cont) fun t ht ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hw_pos t ht)).ne'
  have hz0_cont : Continuous z0 :=
    Differentiable.continuous fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).1.differentiableAt
  have hz0'_cont : Continuous z0' :=
    Differentiable.continuous fun s ↦ (hasDerivAt_bvpRoot D lam0 lamT sigK T s).2.differentiableAt
  let Φ : ℝ → ℝ := fun s ↦ z0' s * (z s - z0 s)
  let φ' : ℝ → ℝ := fun s ↦ sigK ^ 2 * z0 s * (z s - z0 s) + z0' s * (z' s - z0' s)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
    hz0'_cont.continuousOn.mul (hz_cont.sub hz0_cont.continuousOn)
  have hφ'_int : IntervalIntegrable φ' volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT.le]
    exact ((continuousOn_const.mul hz0_cont.continuousOn).mul
      (hz_cont.sub hz0_cont.continuousOn)).add
      (hz0'_cont.continuousOn.mul (hz'_cont.sub hz0'_cont.continuousOn))
  have hΦ_hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Φ (φ' t) t := fun t ht ↦ by
    have hdw : HasDerivAt w (v t) t := by
      have hd := ((hw.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
      rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hd
    have hdz : HasDerivAt z (z' t) t := hdw.sqrt (hw_pos t ⟨ht.1.le, ht.2.le⟩).ne'
    exact (hasDerivAt_bvpRoot D lam0 lamT sigK T t).2.fun_mul
      (hdz.fun_sub (hasDerivAt_bvpRoot D lam0 lamT sigK T t).1)
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, z, z0, bvpRoot]; rw [hw0]; simp only [sub_zero, mul_zero, Real.sinh_zero, add_zero]
    rw [mul_div_cancel_right₀ _ hS_ne, sub_self, mul_zero]
  have hΦT : Φ T = 0 := by
    dsimp [Φ, z, z0, bvpRoot]; rw [hwT]; simp only [sub_self, mul_zero, Real.sinh_zero, zero_add]
    rw [mul_div_cancel_right₀ _ hS_ne, sub_self, mul_zero]
  have hint_φ' : ∫ t in (0 : ℝ)..T, φ' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hΦ_cont hΦ_hd hφ'_int,
      hΦT, hΦ0, sub_self]
  let gw : ℝ → ℝ := fun t ↦ z' t ^ 2 + sigK ^ 2 * z t ^ 2
  let g0 : ℝ → ℝ := fun t ↦ z0' t ^ 2 + sigK ^ 2 * z0 t ^ 2
  have hgw_int : IntervalIntegrable gw volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT.le]
    exact (hz'_cont.pow 2).add (continuousOn_const.mul (hz_cont.pow 2))
  have hg0_int : IntervalIntegrable g0 volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hT.le]
    exact (hz0'_cont.continuousOn.pow 2).add (continuousOn_const.mul (hz0_cont.continuousOn.pow 2))
  have hioo_w : ∀ t ∈ Set.Ioo 0 T, deriv w t ^ 2 / (4 * w t) + sigK ^ 2 * w t = gw t := by
    intro t ht
    have hwt : 0 < w t := hw_pos t ⟨ht.1.le, ht.2.le⟩
    have hvt : deriv w t = v t := (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    dsimp [gw, z']; rw [hvt, div_pow, mul_pow, Real.sq_sqrt hwt.le]; field_simp; ring
  have hcongr_0 : Set.EqOn
      (fun t ↦ deriv (stiffeningBVPSol D lam0 lamT sigK T) t ^ 2 /
        (4 * stiffeningBVPSol D lam0 lamT sigK T t) +
        sigK ^ 2 * stiffeningBVPSol D lam0 lamT sigK T t) g0 (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT.le]; intro t ht
    have hz0t_ne : z0 t ≠ 0 := (bvpRoot_pos_on_Icc hD hlam0 hlamT hsig hT ht).ne'
    have hdbvp : HasDerivAt (stiffeningBVPSol D lam0 lamT sigK T) (2 * z0 t * z0' t) t :=
      (((hasDerivAt_bvpRoot D lam0 lamT sigK T t).1.fun_pow 2).congr_deriv (by simp [pow_one]; rfl))
    dsimp [g0]; rw [hdbvp.deriv]
    change (2 * z0 t * z0' t) ^ 2 / (4 * z0 t ^ 2) + sigK ^ 2 * z0 t ^ 2 =
      z0' t ^ 2 + sigK ^ 2 * z0 t ^ 2
    field_simp; ring
  have hpt_ge : ∀ t ∈ Set.Icc 0 T, g0 t + 2 * φ' t ≤ gw t := fun t _ ↦ by
    have hsq : 0 ≤ (z' t - z0' t) ^ 2 + sigK ^ 2 * (z t - z0 t) ^ 2 := by positivity
    have hid : gw t - (g0 t + 2 * φ' t) = (z' t - z0' t) ^ 2 + sigK ^ 2 * (z t - z0 t) ^ 2 := by
      dsimp [gw, g0, φ']; ring
    linarith
  have h0 : ∫ t in (0 : ℝ)..T, (g0 t + 2 * φ' t) = ∫ t in (0 : ℝ)..T, g0 t := by
    rw [intervalIntegral.integral_add hg0_int (hφ'_int.const_mul 2),
      intervalIntegral.integral_const_mul, hint_φ', mul_zero, add_zero]
  have hint_le : ∫ t in (0 : ℝ)..T, g0 t ≤ ∫ t in (0 : ℝ)..T, gw t := by
    rw [← h0]
    exact intervalIntegral.integral_mono_on hT.le (hg0_int.add (hφ'_int.const_mul 2)) hgw_int hpt_ge
  rw [stiffeningReducedWork_def, stiffeningReducedWork_def, hw0, hwT, hb0, hbT,
    integral_congr_Ioo hT.le hioo_w, intervalIntegral.integral_congr hcongr_0]; linarith

private lemma one_div_add_one_div_eq_two_cosh_minDuration {lam0 lamT sigK : ℝ}
    (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) :
    1 / lam0 + 1 / lamT =
      (2 / Real.sqrt (lam0 * lamT)) *
        Real.cosh (sigK * stiffeningMinDuration lam0 lamT sigK) := by
  have harg : sigK * stiffeningMinDuration lam0 lamT sigK =
      Real.log (Real.sqrt (lamT / lam0)) := by
    rw [stiffeningMinDuration_def, Real.log_sqrt (by positivity)]; have := hsig.ne'; field_simp
  have hr_pos : 0 < Real.sqrt (lamT / lam0) := Real.sqrt_pos.mpr (by positivity)
  rw [harg, Real.cosh_eq, Real.exp_log hr_pos, Real.exp_neg, Real.exp_log hr_pos,
    Real.sqrt_div hlamT.le, Real.sqrt_mul hlam0.le]
  have hs0 := (Real.sqrt_pos.mpr hlam0).ne'; have hsT := (Real.sqrt_pos.mpr hlamT).ne'
  field_simp; rw [Real.sq_sqrt hlam0.le, Real.sq_sqrt hlamT.le]; ring

private lemma hasDerivAt_constrainedStiffeningWork {D lam0 lamT sigK T : ℝ}
    (hlam0 : 0 < lam0) (hlamT : 0 < lamT) (hsig : 0 < sigK) (hT : 0 < T) :
    HasDerivAt (constrainedStiffeningWork D lam0 lamT sigK)
      ((2 * D * sigK ^ 2 / Real.sqrt (lam0 * lamT)) *
        ((Real.cosh (sigK * T) - Real.cosh (sigK * stiffeningMinDuration lam0 lamT sigK)) /
          Real.sinh (sigK * T) ^ 2)) T := by
  set xmin : ℝ := sigK * stiffeningMinDuration lam0 lamT sigK
  have hrew : constrainedStiffeningWork D lam0 lamT sigK = fun s ↦
      (D / 2) * Real.log (lamT / lam0) + (2 * D * sigK / Real.sqrt (lam0 * lamT)) *
        ((Real.cosh xmin * Real.cosh (sigK * s) - 1) / Real.sinh (sigK * s)) := by
    ext s; rw [constrainedStiffeningWork_apply,
      one_div_add_one_div_eq_two_cosh_minDuration hlam0 hlamT hsig]; dsimp [xmin]; ring
  rw [hrew]
  have hS_ne : Real.sinh (sigK * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hsig hT)).ne'
  have harg : HasDerivAt (fun s : ℝ ↦ sigK * s) sigK T := by
    simpa using (hasDerivAt_id T).const_mul sigK
  have hnum : HasDerivAt (fun s ↦ Real.cosh xmin * Real.cosh (sigK * s) - 1)
      (Real.cosh xmin * (Real.sinh (sigK * T) * sigK)) T := by
    simpa using ((harg.cosh).const_mul (Real.cosh xmin)).fun_sub (hasDerivAt_const T 1)
  refine ((hasDerivAt_const T ((D / 2) * Real.log (lamT / lam0))).fun_add
    ((hnum.fun_div harg.sinh hS_ne).const_mul
      (2 * D * sigK / Real.sqrt (lam0 * lamT)))).congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq (sigK * T)
  have hrt_ne : Real.sqrt (lam0 * lamT) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp; linear_combination -2 * D * sigK ^ 2 * Real.cosh xmin * hsq

/-- Global behavior and strict unique global minimum of `constrainedStiffeningWork` over `T > 0`
(`0 < D`, `0 < lam0 < lamT`, `0 < sigK`): `constrainedStiffeningWork` is strictly decreasing on
`(0, T_min]`, strictly increasing on `[T_min, ∞)`, and achieves its strict unique global minimum on
`(0, ∞)` at `T* = stiffeningMinDuration lam0 lamT sigK`. -/
theorem constrainedStiffeningWork_gt_of_ne_minDuration {D lam0 lamT sigK : ℝ}
    (hD : 0 < D) (hlam0 : 0 < lam0) (hlt : lam0 < lamT) (hsig : 0 < sigK) :
    StrictAntiOn (constrainedStiffeningWork D lam0 lamT sigK)
        (Set.Ioc 0 (stiffeningMinDuration lam0 lamT sigK)) ∧
      StrictMonoOn (constrainedStiffeningWork D lam0 lamT sigK)
        (Set.Ici (stiffeningMinDuration lam0 lamT sigK)) ∧
      ∀ T ∈ Set.Ioi (0 : ℝ), T ≠ stiffeningMinDuration lam0 lamT sigK →
        constrainedStiffeningWork D lam0 lamT sigK (stiffeningMinDuration lam0 lamT sigK) <
          constrainedStiffeningWork D lam0 lamT sigK T := by
  have hlamT : 0 < lamT := hlam0.trans hlt
  set Tmin : ℝ := stiffeningMinDuration lam0 lamT sigK
  have hTmin_pos : 0 < Tmin := stiffeningMinDuration_pos hlam0 hlt hsig
  have hcont_ioi : ContinuousOn (constrainedStiffeningWork D lam0 lamT sigK) (Set.Ioi 0) :=
    fun s hs ↦
      (hasDerivAt_constrainedStiffeningWork hlam0 hlamT hsig hs).continuousAt.continuousWithinAt
  have hpref_pos : 0 < 2 * D * sigK ^ 2 / Real.sqrt (lam0 * lamT) := by positivity
  have hanti : StrictAntiOn (constrainedStiffeningWork D lam0 lamT sigK) (Set.Ioc 0 Tmin) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Tmin) (hcont_ioi.mono fun s hs ↦ hs.1)
      fun s hs ↦ ?_
    rw [interior_Ioc] at hs; rw [(hasDerivAt_constrainedStiffeningWork hlam0 hlamT hsig hs.1).deriv]
    have hcosh_lt : Real.cosh (sigK * s) < Real.cosh (sigK * Tmin) := by
      rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos hsig hs.1), abs_of_pos (mul_pos hsig hTmin_pos)]
      exact mul_lt_mul_of_pos_left hs.2 hsig
    exact mul_neg_of_pos_of_neg hpref_pos (div_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hsig hs.1))))
  have hmono : StrictMonoOn (constrainedStiffeningWork D lam0 lamT sigK) (Set.Ici Tmin) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici Tmin)
      (hcont_ioi.mono fun s (hs : Tmin ≤ s) ↦ hTmin_pos.trans_le hs) fun s hs ↦ ?_
    rw [interior_Ici] at hs; have hs_pos : 0 < s := hTmin_pos.trans hs
    rw [(hasDerivAt_constrainedStiffeningWork hlam0 hlamT hsig hs_pos).deriv]
    have hcosh_gt : Real.cosh (sigK * Tmin) < Real.cosh (sigK * s) := by
      rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos hsig hTmin_pos), abs_of_pos (mul_pos hsig hs_pos)]
      exact mul_lt_mul_of_pos_left hs hsig
    exact mul_pos hpref_pos (div_pos (by linarith)
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hsig hs_pos))))
  refine ⟨hanti, hmono, fun T hT hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt_T | hgt_T
  · exact hanti ⟨hT, hlt_T.le⟩ ⟨hTmin_pos, le_rfl⟩ hlt_T
  · exact hmono (le_rfl : Tmin ≤ Tmin) hgt_T.le hgt_T

end Papers.arxiv_2605_06424
