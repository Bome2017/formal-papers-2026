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
public import Papers.arxiv_2605_06424.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Finite-Time Optimal Transport and Critical Controller-Noise Transition

This module formalizes the fast-switching optimal transport theory of `arXiv:2605.06424v1`
("Finite-Time Optimal Control by Noisy Traps" by Luca Cocconi, Henry Alston, and Thibault
Bertrand) under standard Lean axioms:

1. The fast-switching interior mean work functional `fastTransportInteriorWork`, the literal
   Lagrange-multiplier functional `fastTransportLagrangeWorkLiteral`, instantaneous endpoint
   trap-center jump work `trapJumpWork`, total fast-switching transport work
   `fastTransportTotalWork`, and constant-speed work `transportWorkConstSpeed`.
2. Direct variational derivation of the coupled Euler-Lagrange equations via
   `TauCeti.eulerLagrange1D`, exact general solution of the Lagrange-multiplier ODE, invariance
   of equilibrium positional variance `w(t) - u(t)^2 = D / k̄`, and global variational optimality
   of constant-speed protocols over all smooth control trajectories.
3. Unconstrained optimization over transport speed `optimalTransportSpeed` and protocol duration
   `unconstrainedOptimalDuration`, existence of the critical stiffness variance
   `criticalTransportVar` above which the optimal duration collapses strictly to zero, the
   quasistatic divergence as `σ_k² → 0⁺`, and the small-duration Taylor expansion with slope
   `smallTTransportSlope` changing sign at `criticalTransportVar`.
4. Endpoint-constrained optimal transport (`u(T) = λ_T`) with cost `constrainedTransportWork` and
   strictly positive optimal duration `constrainedOptimalDuration` for all positive controller
   variance, removing the zero-duration transition.

## Main declarations

* `Papers.arxiv_2605_06424.fastTransportInteriorWork`
* `Papers.arxiv_2605_06424.fastTransportLagrangeWorkLiteral`
* `Papers.arxiv_2605_06424.trapJumpWork`
* `Papers.arxiv_2605_06424.fastTransportTotalWork`
* `Papers.arxiv_2605_06424.transportWorkConstSpeed`
* `Papers.arxiv_2605_06424.eulerLagrange1D_transportMean`
* `Papers.arxiv_2605_06424.eulerLagrange1D_transportSecondMoment`
* `Papers.arxiv_2605_06424.transportVariance_eq_equilibrium`
* `Papers.arxiv_2605_06424.transportWorkConstSpeed_le_fastTransportTotalWork`
* `Papers.arxiv_2605_06424.optimalTransportSpeed`
* `Papers.arxiv_2605_06424.optimizedTransportWork`
* `Papers.arxiv_2605_06424.criticalTransportVar`
* `Papers.arxiv_2605_06424.unconstrainedOptimalDuration`
* `Papers.arxiv_2605_06424.smallTTransportSlope`
* `Papers.arxiv_2605_06424.constrainedTransportWork`
* `Papers.arxiv_2605_06424.constrainedOptimalDuration`

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Subsection "Optimal
  control" (lines 194–297): `\label{eq:w_OT_fast}`, and
  `\label{eq:constrained_opT_transport}`, together with `\label{fig:transport}`.

## Formalization Notes

Statement discrepancy / formalization note (`arXiv:2605.06424v1`, `main_rework.tex`,
`\label{eq:work_avg}` versus `\label{eq:OT_work_c}`): the boundary term
`[\dot{u}^2 / (2 \bar{k})]_0^T` in `\label{eq:work_avg}` arises from integrating by parts solely
on the smooth open interior `(0^+, T^-)` where `\lambda = u + \dot{u} / \bar{k}`. Substituting the
constant-speed trajectory `u(t) = c t` literally into `\label{eq:work_avg}` yields `0` for
`[\dot{u}^2 / (2 \bar{k})]_0^T` rather than the boundary penalty
`(\bar{k} / 2) (\lambda_T - c T)^2` appearing in `\label{eq:OT_work_c}` (witnessed at benchmark
parameters in `lagrangeWorkLiteral_ne_transportWorkConstSpeed_benchmark`). Including the
instantaneous protocol endpoint-jump work contributions (`trapJumpWork`) at `t = 0`
(`0 → \lambda(0^+)`) and `t = T` (`\lambda(T^-) → \lambda_T`) cancels
`[\dot{u}^2 / (2 \bar{k})]_0^T` (`fastTransportTotalWork_eq_boundary_add_integral`) and yields
`\label{eq:OT_work_c}` identically (`fastTransportTotalWork_constSpeed`).
-/

public section

namespace Papers.arxiv_2605_06424

open MeasureTheory Filter Topology Asymptotics

/-! ### Fast-switching work functionals, endpoint jumps, and constant-speed work -/

/-- Fast-switching interior mean work functional over `[0, T]` depending on the stiffness process
solely through its stationary mean `kBar` and variance `sigSq`:
`∫_0^T [k̄ λ'(t)(λ(t) - u(t)) + σ_k² (λ(t)² + w(t) - 2 λ(t) u(t))] dt`. -/
noncomputable def fastTransportInteriorWork (kBar sigSq : ℝ) (lam u w : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (kBar * deriv lam t * (lam t - u t) + sigSq * (lam t ^ 2 + w t - 2 * lam t * u t))

/-- Definitional expansion of `fastTransportInteriorWork`. -/
lemma fastTransportInteriorWork_def (kBar sigSq : ℝ) (lam u w : ℝ → ℝ) (T : ℝ) :
    fastTransportInteriorWork kBar sigSq lam u w T =
      ∫ t in (0 : ℝ)..T,
        (kBar * deriv lam t * (lam t - u t) + sigSq * (lam t ^ 2 + w t - 2 * lam t * u t)) := by
  rfl

/-- Literal Lagrange-multiplier work functional obtained by eliminating `λ = u + u'/k̄` on the
smooth interior and enforcing the second-moment ODE via a multiplier `lamW`. -/
noncomputable def fastTransportLagrangeWorkLiteral (kBar sigSq D : ℝ) (u w lamW : ℝ → ℝ)
    (T : ℝ) : ℝ :=
  (deriv u T ^ 2 / (2 * kBar) - deriv u 0 ^ 2 / (2 * kBar)) +
    ∫ t in (0 : ℝ)..T,
      ((1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2) +
        lamW t * (deriv w t + 2 * kBar * w t - 2 * u t * deriv u t -
          2 * kBar * u t ^ 2 - 2 * D))

/-- Definitional expansion of `fastTransportLagrangeWorkLiteral`. -/
lemma fastTransportLagrangeWorkLiteral_def (kBar sigSq D : ℝ) (u w lamW : ℝ → ℝ) (T : ℝ) :
    fastTransportLagrangeWorkLiteral kBar sigSq D u w lamW T =
      (deriv u T ^ 2 / (2 * kBar) - deriv u 0 ^ 2 / (2 * kBar)) +
        ∫ t in (0 : ℝ)..T,
          ((1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2) +
            lamW t * (deriv w t + 2 * kBar * w t - 2 * u t * deriv u t -
              2 * kBar * u t ^ 2 - 2 * D)) := by
  rfl

/-- On a smooth interior trajectory solving the fast-switching moment ODEs with `0 < kBar` and
`lam t = u t + deriv u t / kBar`, `fastTransportInteriorWork` coincides identically with
`fastTransportLagrangeWorkLiteral` for any multiplier trajectory `lamW`. -/
theorem fastTransportInteriorWork_eq_lagrangeWorkLiteral {kBar sigSq D T : ℝ}
    {lam u w : ℝ → ℝ} (lamW : ℝ → ℝ) (hk : 0 < kBar) (hu : ContDiff ℝ 2 u)
    (hlam : ∀ t, lam t = u t + deriv u t / kBar)
    (hode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam D u w (Set.uIcc 0 T)) :
    fastTransportInteriorWork kBar sigSq lam u w T =
      fastTransportLagrangeWorkLiteral kBar sigSq D u w lamW T := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hdu_diff : ContDiff ℝ 1 (deriv u) :=
    contDiff_iff_contDiffAt.mpr fun t ↦ hu.contDiffAt.derivWithin (m := 1) le_rfl
  have hddu_cont : Continuous (deriv (deriv u)) := by simpa using hdu_diff.continuous_deriv le_rfl
  have hdlam : ∀ t, deriv lam t = deriv u t + deriv (deriv u) t / kBar := fun t ↦ by
    have h1 := (hu.differentiable (by decide)).differentiableAt (x := t) |>.hasDerivAt
    have h2 := (hdu_diff.differentiable one_ne_zero).differentiableAt (x := t) |>.hasDerivAt
    rw [funext hlam]; exact (h1.add (h2.div_const kBar)).deriv
  have hw_ode := (solvesTransportMomentODEs_iff.mp hode).2
  have hw_cont : ContinuousOn w (Set.uIcc 0 T) := fun t ht ↦
    (hw_ode t ht).continuousAt.continuousWithinAt
  have hint_eq : Set.EqOn
      (fun t ↦ kBar * deriv lam t * (lam t - u t) +
        sigSq * (lam t ^ 2 + w t - 2 * lam t * u t))
      (fun t ↦ deriv u t * deriv (deriv u) t / kBar +
        ((1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2)))
      (Set.uIcc 0 T) := fun t _ ↦ by dsimp only; rw [hdlam t, hlam t]; field_simp; ring
  have hrhs_eq : Set.EqOn
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2) +
        lamW t * (deriv w t + 2 * kBar * w t - 2 * u t * deriv u t -
          2 * kBar * u t ^ 2 - 2 * D))
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2))
      (Set.uIcc 0 T) := fun t ht ↦ by
    dsimp only
    have hres : deriv w t + 2 * kBar * w t - 2 * u t * deriv u t -
        2 * kBar * u t ^ 2 - 2 * D = 0 := by
      rw [(hw_ode t ht).deriv, hlam t]; field_simp; ring
    simp [hres]
  have hiA : IntervalIntegrable (fun t ↦ deriv u t * deriv (deriv u) t / kBar) volume 0 T :=
    ((hdu_diff.continuous.mul hddu_cont).div_const kBar).intervalIntegrable 0 T
  have hiB : IntervalIntegrable
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2)) volume 0 T :=
    ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (hdu_diff.continuous.continuousOn.pow 2)).add
      (continuousOn_const.mul (hw_cont.sub (hu.continuous.continuousOn.pow 2))))
  have hftc : (∫ t in (0 : ℝ)..T, deriv u t * deriv (deriv u) t / kBar) =
      deriv u T ^ 2 / (2 * kBar) - deriv u 0 ^ 2 / (2 * kBar) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ deriv u t ^ 2 / (2 * kBar)) (fun t _ ↦ ?_) hiA
    have h2 := (hdu_diff.differentiable one_ne_zero).differentiableAt (x := t) |>.hasDerivAt
    convert (h2.pow 2).div_const (2 * kBar) using 1; field_simp; ring
  rw [fastTransportInteriorWork_def, fastTransportLagrangeWorkLiteral_def,
    intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_add hiA hiB, hftc,
    intervalIntegral.integral_congr hrhs_eq]

/-- Instantaneous mean work `(k̄ / 2) ((λ_after - u)² - (λ_before - u)²)` performed at an endpoint
jump of the trap center from `lamBefore` to `lamAfter` at mean probe position `uVal`. -/
noncomputable def trapJumpWork (kBar uVal lamBefore lamAfter : ℝ) : ℝ :=
  (kBar / 2) * ((lamAfter - uVal) ^ 2 - (lamBefore - uVal) ^ 2)

/-- Definitional expansion of `trapJumpWork`. -/
lemma trapJumpWork_def (kBar uVal lamBefore lamAfter : ℝ) :
    trapJumpWork kBar uVal lamBefore lamAfter =
      (kBar / 2) * ((lamAfter - uVal) ^ 2 - (lamBefore - uVal) ^ 2) := by rfl

/-- An instantaneous jump with equal pre- and post-jump trap centers performs zero work. -/
@[simp]
lemma trapJumpWork_self (kBar uVal lamVal : ℝ) :
    trapJumpWork kBar uVal lamVal lamVal = 0 := by simp [trapJumpWork_def]

/-- Total fast-switching transport work over `[0, T]` connecting boundary trap centers `lam0` at
`t = 0⁻` and `lamT` at `t = T⁺` via a smooth interior protocol `lam` on `(0, T)`. -/
noncomputable def fastTransportTotalWork (kBar sigSq lam0 lamT : ℝ) (lam u w : ℝ → ℝ)
    (T : ℝ) : ℝ :=
  trapJumpWork kBar (u 0) lam0 (lam 0) +
    fastTransportInteriorWork kBar sigSq lam u w T +
    trapJumpWork kBar (u T) (lam T) lamT

/-- Definitional expansion of `fastTransportTotalWork`. -/
lemma fastTransportTotalWork_def (kBar sigSq lam0 lamT : ℝ) (lam u w : ℝ → ℝ) (T : ℝ) :
    fastTransportTotalWork kBar sigSq lam0 lamT lam u w T =
      trapJumpWork kBar (u 0) lam0 (lam 0) +
        fastTransportInteriorWork kBar sigSq lam u w T +
        trapJumpWork kBar (u T) (lam T) lamT := by rfl

/-- Including endpoint trap-center jump work cancels the interior integration-by-parts boundary
terms and yields the exact positive-definite quadratic representation of total transport work. -/
theorem fastTransportTotalWork_eq_boundary_add_integral {kBar sigSq D lamT T : ℝ}
    {lam u w : ℝ → ℝ} (hk : 0 < kBar) (hT : 0 ≤ T) (hu0 : u 0 = 0)
    (hlam : ContDiff ℝ 1 lam)
    (hode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam D u w (Set.Icc 0 T)) :
    fastTransportTotalWork kBar sigSq 0 lamT lam u w T =
      (kBar / 2) * (lamT - u T) ^ 2 +
        ∫ t in (0 : ℝ)..T,
          ((1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2)) := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  obtain ⟨hu_ode, hw_ode⟩ := solvesTransportMomentODEs_iff.mp hode
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hdlam_cont : Continuous (deriv lam) := by simpa using hlam.continuous_deriv le_rfl
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun t ht ↦
    (hu_ode t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := fun t ht ↦
    (hw_ode t ht).continuousAt.continuousWithinAt
  have hdu_eq : ∀ t ∈ Set.Icc 0 T, deriv u t = -kBar * (u t - lam t) := fun t ht ↦
    (hu_ode t ht).deriv
  have hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    (continuousOn_const.mul (hu_cont.sub hlam.continuous.continuousOn)).congr hdu_eq
  let g : ℝ → ℝ := fun t ↦ (kBar / 2) * (lam t - u t) ^ 2
  let g' : ℝ → ℝ := fun t ↦ kBar * (lam t - u t) * (deriv lam t + kBar * (u t - lam t))
  have hg_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt g (g' t) t := by
    rw [huIcc]; intro t ht
    have hl := (hlam.differentiable one_ne_zero).differentiableAt (x := t) |>.hasDerivAt
    convert ((hl.sub (hu_ode t ht)).pow 2).const_mul (kBar / 2) using 1
    simp only [g', Pi.sub_apply]; ring
  have hg'_int : IntervalIntegrable g' volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact (continuousOn_const.mul (hlam.continuous.continuousOn.sub hu_cont)).mul
      (hdlam_cont.continuousOn.add (continuousOn_const.mul
        (hu_cont.sub hlam.continuous.continuousOn)))
  have hiB : IntervalIntegrable
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2)) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
    exact (continuousOn_const.mul (hdu_cont.pow 2)).add
      (continuousOn_const.mul (hw_cont.sub (hu_cont.pow 2)))
  have hint_eq : Set.EqOn
      (fun t ↦ kBar * deriv lam t * (lam t - u t) +
        sigSq * (lam t ^ 2 + w t - 2 * lam t * u t))
      (fun t ↦ g' t + ((1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2)))
      (Set.uIcc 0 T) := by
    rw [huIcc]; intro t ht; dsimp only [g']; rw [hdu_eq t ht]; field_simp; ring
  rw [fastTransportTotalWork_def, fastTransportInteriorWork_def,
    intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_add hg'_int hiB,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int]
  simp only [trapJumpWork_def, g, hu0]; ring

/-- Mean transport work `(1 + σ_k² / k̄²) c² T + (σ_k² D / k̄) T + (k̄ / 2) (λ_T - c T)²` along a
constant-speed mean trajectory `u(t) = c t` of duration `T` with final trap center `lamT`. -/
noncomputable def transportWorkConstSpeed (kBar sigSq D lamT T c : ℝ) : ℝ :=
  (1 + sigSq / kBar ^ 2) * c ^ 2 * T + (sigSq * D / kBar) * T + (kBar / 2) * (lamT - c * T) ^ 2

/-- Definitional expansion of `transportWorkConstSpeed`. -/
lemma transportWorkConstSpeed_def (kBar sigSq D lamT T c : ℝ) :
    transportWorkConstSpeed kBar sigSq D lamT T c =
      (1 + sigSq / kBar ^ 2) * c ^ 2 * T + (sigSq * D / kBar) * T +
        (kBar / 2) * (lamT - c * T) ^ 2 := by rfl

/-- The constant-speed trajectory `u(t) = c t`, `w(t) = D / k̄ + c² t²` driven by the interior
protocol `λ(t) = c t + c / k̄` solves the fast-switching moment ODEs on all of `ℝ` with equilibrium
initial values `u(0) = 0` and `w(0) = D / k̄`. -/
theorem solvesTransportMomentODEs_constSpeed {kBar D c : ℝ} (hk : 0 < kBar) :
    SolvesTransportMomentODEs (fun _ ↦ kBar) (fun t ↦ c * t + c / kBar) D
      (fun t ↦ c * t) (fun t ↦ D / kBar + c ^ 2 * t ^ 2) Set.univ ∧
      (fun t ↦ c * t) 0 = 0 ∧
      (fun t ↦ D / kBar + c ^ 2 * t ^ 2) 0 = D / kBar := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  refine ⟨solvesTransportMomentODEs_iff.mpr ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩, by ring, by ring⟩
  · convert (hasDerivAt_id' t).const_mul c using 1; field_simp; ring
  · have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    convert (ht2.const_mul (c ^ 2)).const_add (D / kBar) using 1; field_simp; ring

/-- Along the constant-speed trajectory `u(t) = c t`, `w(t) = D / k̄ + c² t²`,
`λ(t) = c t + c / k̄`, total fast-switching transport work equals `transportWorkConstSpeed`. -/
theorem fastTransportTotalWork_constSpeed {kBar sigSq D lamT T c : ℝ} (hk : 0 < kBar) :
    fastTransportTotalWork kBar sigSq 0 lamT (fun t ↦ c * t + c / kBar)
      (fun t ↦ c * t) (fun t ↦ D / kBar + c ^ 2 * t ^ 2) T =
      transportWorkConstSpeed kBar sigSq D lamT T c := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hdlam : ∀ t, deriv (fun s ↦ c * s + c / kBar) t = c := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ c * s + c / kBar) c t := by
      simpa using ((hasDerivAt_id' t).const_mul c).add_const (c / kBar)
    exact hd.deriv
  have hcongr : (fun t ↦
      kBar * deriv (fun s ↦ c * s + c / kBar) t * ((c * t + c / kBar) - c * t) +
        sigSq * ((c * t + c / kBar) ^ 2 + (D / kBar + c ^ 2 * t ^ 2) -
          2 * (c * t + c / kBar) * (c * t))) =
      fun _ ↦ (1 + sigSq / kBar ^ 2) * c ^ 2 + sigSq * D / kBar := by
    ext t; rw [hdlam t]; field_simp; ring
  rw [fastTransportTotalWork_def, fastTransportInteriorWork_def, hcongr,
    intervalIntegral.integral_const, transportWorkConstSpeed_def]
  simp only [trapJumpWork_def, sub_zero, smul_eq_mul]; field_simp; ring

/-- Along the constant-speed trajectory `u(t) = c t`, `w(t) = D / k̄ + c² t²`, the literal interior
functional `fastTransportLagrangeWorkLiteral` omits precisely the endpoint jump penalty
`(k̄ / 2) (λ_T - c T)²`. -/
theorem transportWorkConstSpeed_sub_lagrangeWorkLiteral_constSpeed
    {kBar sigSq D lamT T c : ℝ} (lamW : ℝ → ℝ) (hk : 0 < kBar) :
    transportWorkConstSpeed kBar sigSq D lamT T c -
      fastTransportLagrangeWorkLiteral kBar sigSq D (fun t ↦ c * t)
        (fun t ↦ D / kBar + c ^ 2 * t ^ 2) lamW T =
      (kBar / 2) * (lamT - c * T) ^ 2 := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hdu : ∀ t, deriv (fun s : ℝ ↦ c * s) t = c := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
    exact hd.deriv
  have hdw : ∀ t, deriv (fun s : ℝ ↦ D / kBar + c ^ 2 * s ^ 2) t = 2 * c ^ 2 * t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    convert ((ht2.const_mul (c ^ 2)).const_add (D / kBar)).deriv using 1; ring
  have hcongr : (fun t ↦
      (1 + sigSq / kBar ^ 2) * deriv (fun s : ℝ ↦ c * s) t ^ 2 +
        sigSq * ((D / kBar + c ^ 2 * t ^ 2) - (c * t) ^ 2) +
        lamW t * (deriv (fun s : ℝ ↦ D / kBar + c ^ 2 * s ^ 2) t +
          2 * kBar * (D / kBar + c ^ 2 * t ^ 2) -
          2 * (c * t) * deriv (fun s : ℝ ↦ c * s) t - 2 * kBar * (c * t) ^ 2 - 2 * D)) =
      fun _ ↦ (1 + sigSq / kBar ^ 2) * c ^ 2 + sigSq * D / kBar := by
    ext t; rw [hdu t, hdw t]
    have hres : 2 * c ^ 2 * t + 2 * kBar * (D / kBar + c ^ 2 * t ^ 2) -
        2 * (c * t) * c - 2 * kBar * (c * t) ^ 2 - 2 * D = 0 := by field_simp; ring
    rw [hres]; ring
  rw [fastTransportLagrangeWorkLiteral_def, hdu T, hdu 0, hcongr,
    intervalIntegral.integral_const, transportWorkConstSpeed_def]
  simp only [sub_self, zero_add, sub_zero, smul_eq_mul]; ring

/-- Concrete benchmark discrepancy witness (`D = 1`, `kBar = 1`, `sigSq = 1`, `lamT = 1`,
`T = 1`, `c = 1 / 5`): the literal interior functional `fastTransportLagrangeWorkLiteral` differs
from `transportWorkConstSpeed` by `8 / 25`, and in particular the two quantities are unequal. -/
theorem lagrangeWorkLiteral_ne_transportWorkConstSpeed_benchmark (lamW : ℝ → ℝ) :
    transportWorkConstSpeed 1 1 1 1 1 (1 / 5) -
        fastTransportLagrangeWorkLiteral 1 1 1 (fun t ↦ (1 / 5 : ℝ) * t)
          (fun t ↦ 1 + (1 / 5 : ℝ) ^ 2 * t ^ 2) lamW 1 = 8 / 25 ∧
      fastTransportLagrangeWorkLiteral 1 1 1 (fun t ↦ (1 / 5 : ℝ) * t)
        (fun t ↦ 1 + (1 / 5 : ℝ) ^ 2 * t ^ 2) lamW 1 ≠
        transportWorkConstSpeed 1 1 1 1 1 (1 / 5) := by
  have hdiff := transportWorkConstSpeed_sub_lagrangeWorkLiteral_constSpeed
    (kBar := 1) (sigSq := 1) (D := 1) (lamT := 1) (T := 1) (c := 1 / 5) lamW zero_lt_one
  simp only [div_one] at hdiff
  have hval : ((1 : ℝ) / 2) * (1 - 1 / 5 * 1) ^ 2 = 8 / 25 := by norm_num
  rw [hval] at hdiff
  exact ⟨hdiff, fun heq ↦ by linarith⟩

/-! ### Euler-Lagrange equations, variance invariance, and global protocol optimality -/

/-- Pointwise Euler-Lagrange operator `TauCeti.eulerLagrange1D` of the constrained transport
integrand with respect to the mean trajectory `u`. -/
theorem eulerLagrange1D_transportMean {kBar sigSq D t : ℝ} {u : ℝ → ℝ} (w : ℝ → ℝ)
    {lamW : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u t) (hlamW : DifferentiableAt ℝ lamW t) :
    TauCeti.eulerLagrange1D
      (fun (udot, uval, s) ↦
        (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
          lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot -
            2 * kBar * uval ^ 2 - 2 * D)) u t =
      -2 * (-(1 + sigSq / kBar ^ 2) * deriv (deriv u) t +
        u t * (deriv lamW t - 2 * kBar * lamW t - sigSq)) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (udot, uval, s) ↦
    (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
      lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot - 2 * kBar * uval ^ 2 - 2 * D)
  have hmom : TauCeti.lagrangianMomentum L u =
      fun s ↦ 2 * (1 + sigSq / kBar ^ 2) * deriv u s - 2 * lamW s * u s := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    let Cv := sigSq * (w s - u s ^ 2) +
      lamW s * (deriv w s + 2 * kBar * w s - 2 * kBar * u s ^ 2 - 2 * D)
    have hfun : (fun v ↦ L (v, u s, s)) =
        fun v ↦ (1 + sigSq / kBar ^ 2) * v ^ 2 + ((-2 * lamW s * u s) * v + Cv) := by
      ext v; simp only [L, Cv]; ring
    have hid := hasDerivAt_id' (deriv u s)
    have hsq : HasDerivAt (fun v : ℝ ↦ (1 + sigSq / kBar ^ 2) * v ^ 2)
        ((1 + sigSq / kBar ^ 2) * (2 * deriv u s)) (deriv u s) := by
      convert (hid.pow 2).const_mul (1 + sigSq / kBar ^ 2) using 1; ring
    have hlin : HasDerivAt (fun v : ℝ ↦ (-2 * lamW s * u s) * v)
        (-2 * lamW s * u s) (deriv u s) := by simpa using hid.const_mul (-2 * lamW s * u s)
    rw [hfun]; convert (hsq.add (hlin.add_const Cv)).deriv using 1; ring
  have hpos : TauCeti.lagrangianPosDeriv L (deriv u t) (u t) t =
      -2 * sigSq * u t - 2 * lamW t * deriv u t - 4 * kBar * lamW t * u t := by
    rw [TauCeti.lagrangianPosDeriv_def]
    let Cq := (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * w t +
      lamW t * (deriv w t + 2 * kBar * w t - 2 * D)
    have hfun : (fun q ↦ L (deriv u t, q, t)) =
        fun q ↦ (-sigSq - 2 * kBar * lamW t) * q ^ 2 + ((-2 * lamW t * deriv u t) * q + Cq) := by
      ext q; simp only [L, Cq]; ring
    have hid := hasDerivAt_id' (u t)
    have hquad : HasDerivAt (fun q : ℝ ↦ (-sigSq - 2 * kBar * lamW t) * q ^ 2)
        ((-sigSq - 2 * kBar * lamW t) * (2 * u t)) (u t) := by
      convert (hid.pow 2).const_mul (-sigSq - 2 * kBar * lamW t) using 1; ring
    have hlin : HasDerivAt (fun q : ℝ ↦ (-2 * lamW t * deriv u t) * q)
        (-2 * lamW t * deriv u t) (u t) := by simpa using hid.const_mul (-2 * lamW t * deriv u t)
    rw [hfun]; convert (hquad.add (hlin.add_const Cq)).deriv using 1; ring
  have hu1 := ((hu.of_le (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hu2 := ((hu.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hdmom : deriv (TauCeti.lagrangianMomentum L u) t =
      2 * (1 + sigSq / kBar ^ 2) * deriv (deriv u) t -
        2 * (deriv lamW t * u t + lamW t * deriv u t) := by
    rw [hmom]
    have hfun : (fun s ↦ 2 * (1 + sigSq / kBar ^ 2) * deriv u s - 2 * lamW s * u s) =
        fun s ↦ 2 * (1 + sigSq / kBar ^ 2) * deriv u s - 2 * (lamW s * u s) := by ext s; ring
    rw [hfun]
    exact ((hu2.const_mul (2 * (1 + sigSq / kBar ^ 2))).sub
      ((hlamW.hasDerivAt.mul hu1).const_mul 2)).deriv
  change TauCeti.eulerLagrange1D L u t = _
  rw [TauCeti.eulerLagrange1D_def, hdmom, hpos]; ring

/-- Stationarity equivalence for the first Euler-Lagrange equation in `u`. -/
theorem eulerLagrange1D_transportMean_eq_zero_iff {kBar sigSq D t : ℝ} {u : ℝ → ℝ} (w : ℝ → ℝ)
    {lamW : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u t) (hlamW : DifferentiableAt ℝ lamW t) :
    TauCeti.eulerLagrange1D
      (fun (udot, uval, s) ↦
        (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
          lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot -
            2 * kBar * uval ^ 2 - 2 * D)) u t = 0 ↔
      -(1 + sigSq / kBar ^ 2) * deriv (deriv u) t +
        u t * (deriv lamW t - 2 * kBar * lamW t - sigSq) = 0 := by
  rw [eulerLagrange1D_transportMean w hu hlamW]
  constructor <;> intro h <;> linarith

/-- Pointwise Euler-Lagrange operator `TauCeti.eulerLagrange1D` of the constrained transport
integrand with respect to the second positional moment `w`. -/
theorem eulerLagrange1D_transportSecondMoment (kBar sigSq D : ℝ) (u w lamW : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D
      (fun (wdot, wval, s) ↦
        (1 + sigSq / kBar ^ 2) * deriv u s ^ 2 + sigSq * (wval - u s ^ 2) +
          lamW s * (wdot + 2 * kBar * wval - 2 * u s * deriv u s -
            2 * kBar * u s ^ 2 - 2 * D)) w t =
      deriv lamW t - 2 * kBar * lamW t - sigSq := by
  let Lw : ℝ × ℝ × ℝ → ℝ := fun (wdot, wval, s) ↦
    (1 + sigSq / kBar ^ 2) * deriv u s ^ 2 + sigSq * (wval - u s ^ 2) +
      lamW s * (wdot + 2 * kBar * wval - 2 * u s * deriv u s - 2 * kBar * u s ^ 2 - 2 * D)
  have hmom : TauCeti.lagrangianMomentum Lw w = lamW := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    let Cv := (1 + sigSq / kBar ^ 2) * deriv u s ^ 2 + sigSq * (w s - u s ^ 2) +
      lamW s * (2 * kBar * w s - 2 * u s * deriv u s - 2 * kBar * u s ^ 2 - 2 * D)
    have hfun : (fun v ↦ Lw (v, w s, s)) = fun v ↦ lamW s * v + Cv := by
      ext v; simp only [Lw, Cv]; ring
    have hv : HasDerivAt (fun v : ℝ ↦ lamW s * v + Cv) (lamW s) (deriv w s) := by
      simpa using ((hasDerivAt_id' (deriv w s)).const_mul (lamW s)).add_const Cv
    rw [hfun]; exact hv.deriv
  have hpos : TauCeti.lagrangianPosDeriv Lw (deriv w t) (w t) t = sigSq + 2 * kBar * lamW t := by
    rw [TauCeti.lagrangianPosDeriv_def]
    let Cq := (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 - sigSq * u t ^ 2 +
      lamW t * (deriv w t - 2 * u t * deriv u t - 2 * kBar * u t ^ 2 - 2 * D)
    have hfun : (fun q ↦ Lw (deriv w t, q, t)) = fun q ↦ (sigSq + 2 * kBar * lamW t) * q + Cq := by
      ext q; simp only [Lw, Cq]; ring
    have hq : HasDerivAt (fun q : ℝ ↦ (sigSq + 2 * kBar * lamW t) * q + Cq)
        (sigSq + 2 * kBar * lamW t) (w t) := by
      simpa using ((hasDerivAt_id' (w t)).const_mul (sigSq + 2 * kBar * lamW t)).add_const Cq
    rw [hfun]; exact hq.deriv
  change TauCeti.eulerLagrange1D Lw w t = _
  rw [TauCeti.eulerLagrange1D_def, hmom, hpos]; ring

/-- Every exponential trajectory `Λ_w(t) = Λ_0 exp(2 k̄ t) - σ_k² / (2 k̄)` solves the multiplier
Euler-Lagrange equation `Λ_w'(t) - 2 k̄ Λ_w(t) - σ_k² = 0` for `0 < kBar`, and conversely every
differentiable solution on `ℝ` has this form. -/
theorem transportMultiplier_ode_iff_exists_const {kBar sigSq : ℝ} (hk : 0 < kBar)
    {lamW : ℝ → ℝ} (hlamW : Differentiable ℝ lamW) :
    (∀ t, deriv lamW t - 2 * kBar * lamW t - sigSq = 0) ↔
      ∃ lam0Const : ℝ,
        ∀ t, lamW t = lam0Const * Real.exp (2 * kBar * t) - sigSq / (2 * kBar) := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  constructor
  · intro hode
    refine ⟨lamW 0 + sigSq / (2 * kBar), fun t ↦ ?_⟩
    let F : ℝ → ℝ := fun s ↦ (lamW s + sigSq / (2 * kBar)) * Real.exp (-2 * kBar * s)
    have hF_deriv : ∀ s, HasDerivAt F 0 s := fun s ↦ by
      have hl := hlamW.differentiableAt (x := s) |>.hasDerivAt.add_const (sigSq / (2 * kBar))
      have he : HasDerivAt (fun r ↦ Real.exp (-2 * kBar * r))
          (Real.exp (-2 * kBar * s) * (-2 * kBar)) s := by
        convert ((hasDerivAt_id' s).const_mul (-2 * kBar)).exp using 1; ring
      convert hl.mul he using 1
      have hlin : deriv lamW s = 2 * kBar * lamW s + sigSq := by linarith [hode s]
      rw [hlin]; field_simp; ring
    have hF_eq : F t = F 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) t 0
    have h0 : F 0 = lamW 0 + sigSq / (2 * kBar) := by simp [F]
    have ht_exp : F t * Real.exp (2 * kBar * t) = lamW t + sigSq / (2 * kBar) := by
      dsimp only [F]; rw [mul_assoc, ← Real.exp_add]
      have hneg : -2 * kBar * t + 2 * kBar * t = 0 := by ring
      rw [hneg, Real.exp_zero, mul_one]
    linarith [congrArg (· * Real.exp (2 * kBar * t)) (hF_eq.trans h0)]
  · rintro ⟨lam0Const, hform⟩ t
    have hd : HasDerivAt lamW (lam0Const * (Real.exp (2 * kBar * t) * (2 * kBar))) t := by
      rw [funext hform]
      have he : HasDerivAt (fun s ↦ Real.exp (2 * kBar * s))
          (Real.exp (2 * kBar * t) * (2 * kBar)) t := by
        convert ((hasDerivAt_id' t).const_mul (2 * kBar)).exp using 1; ring
      exact (he.const_mul lam0Const).sub_const (sigSq / (2 * kBar))
    rw [hd.deriv, hform t]; field_simp; ring

/-- Explicit evaluation confirming that `Λ_0 exp(2 k̄ t) - σ_k² / (2 k̄)` solves the multiplier
Euler-Lagrange equation pointwise for every integration constant `lam0Const`. -/
theorem transportMultiplier_deriv_eq_zero {kBar sigSq : ℝ} (hk : 0 < kBar)
    (lam0Const t : ℝ) :
    deriv (fun s ↦ lam0Const * Real.exp (2 * kBar * s) - sigSq / (2 * kBar)) t -
      2 * kBar * (lam0Const * Real.exp (2 * kBar * t) - sigSq / (2 * kBar)) - sigSq = 0 := by
  have hdiff : Differentiable ℝ
      (fun s ↦ lam0Const * Real.exp (2 * kBar * s) - sigSq / (2 * kBar)) :=
    ((Real.differentiable_exp.comp (differentiable_id.const_mul (2 * kBar))).const_mul
      lam0Const).sub_const _
  exact ((transportMultiplier_ode_iff_exists_const hk hdiff).mpr ⟨lam0Const, fun _ ↦ rfl⟩) t

/-- Whenever the multiplier Euler-Lagrange equation holds and `0 < kBar`, `0 ≤ sigSq`, the mean
Euler-Lagrange equation reduces cleanly to `u''(t) = 0`. -/
theorem transportMean_secondDeriv_eq_zero_iff {kBar sigSq t : ℝ} {u lamW : ℝ → ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq)
    (hlamW : deriv lamW t - 2 * kBar * lamW t - sigSq = 0) :
    (-(1 + sigSq / kBar ^ 2) * deriv (deriv u) t +
        u t * (deriv lamW t - 2 * kBar * lamW t - sigSq) = 0 ↔
        deriv (deriv u) t = 0) ∧
      (-(1 + sigSq / kBar ^ 2) * deriv (deriv u) t = 0 ↔ deriv (deriv u) t = 0) := by
  have hpos : 0 < 1 + sigSq / kBar ^ 2 := by positivity
  have hiff : -(1 + sigSq / kBar ^ 2) * deriv (deriv u) t = 0 ↔ deriv (deriv u) t = 0 := by
    rw [neg_mul, neg_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hpos.ne', fun h ↦ Or.inr h⟩
  rw [hlamW, mul_zero, add_zero]; exact ⟨hiff, hiff⟩

/-- Variance invariance across arbitrary protocols: for any trajectory `(u, w)` solving the
fast-switching moment ODEs on `[0, T]` with equilibrium initial variance `w(0) - u(0)² = D / k̄`,
the positional variance remains identically equal to `D / k̄` throughout `[0, T]`. -/
theorem transportVariance_eq_equilibrium {kBar D T : ℝ} {lam u w : ℝ → ℝ}
    (hk : 0 < kBar) (hode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam D u w (Set.Icc 0 T))
    (hvar0 : w 0 - u 0 ^ 2 = D / kBar) :
    ∀ t ∈ Set.Icc 0 T, w t - u t ^ 2 = D / kBar := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  obtain ⟨hu_ode, hw_ode⟩ := solvesTransportMomentODEs_iff.mp hode
  intro t ht
  let F : ℝ → ℝ := fun s ↦ (w s - u s ^ 2 - D / kBar) * Real.exp (2 * kBar * s)
  have hF_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) s := fun s hs ↦ by
    have hu2 : HasDerivAt (fun r ↦ u r ^ 2) (2 * u s * (-kBar * (u s - lam s))) s := by
      convert (hu_ode s hs).pow 2 using 1; ring
    have hv := ((hw_ode s hs).sub hu2).sub_const (D / kBar)
    have he : HasDerivAt (fun r ↦ Real.exp (2 * kBar * r))
        (Real.exp (2 * kBar * s) * (2 * kBar)) s := by
      convert ((hasDerivAt_id' s).const_mul (2 * kBar)).exp using 1; ring
    have hF : HasDerivAt F 0 s := by
      convert hv.mul he using 1; simp only [Pi.sub_apply]; field_simp; ring
    exact hF.hasDerivWithinAt
  have hF_eq : F t = F 0 :=
    isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hF_deriv ht ⟨le_rfl, ht.1.trans ht.2⟩
  have hFt : F t = 0 := hF_eq.trans (by simp [F, hvar0])
  linarith [(mul_eq_zero.mp hFt).resolve_right (Real.exp_ne_zero (2 * kBar * t))]

/-- Global variational optimality over all smooth protocols: for any `C¹` protocol `lam` and moment
trajectory `(u, w)` solving the fast-switching moment ODEs on `[0, T]` (`0 < T`) from equilibrium
initial conditions `u(0) = 0`, `w(0) = D / k̄`, the constant-speed protocol of speed `c = u(T) / T`
achieves less or equal total transport work. -/
theorem transportWorkConstSpeed_le_fastTransportTotalWork {kBar sigSq D lamT T : ℝ}
    {lam u w : ℝ → ℝ} (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 < T)
    (hlam : ContDiff ℝ 1 lam)
    (hode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam D u w (Set.Icc 0 T))
    (hu0 : u 0 = 0) (hw0 : w 0 = D / kBar) :
    transportWorkConstSpeed kBar sigSq D lamT T (u T / T) ≤
      fastTransportTotalWork kBar sigSq 0 lamT lam u w T := by
  have hT_le : 0 ≤ T := hT.le
  rw [fastTransportTotalWork_eq_boundary_add_integral hk hT_le hu0 hlam hode]
  have hvar := transportVariance_eq_equilibrium hk hode (by simp [hu0, hw0])
  obtain ⟨hu_ode, _⟩ := solvesTransportMomentODEs_iff.mp hode
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT_le
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun t ht ↦
    (hu_ode t ht).continuousAt.continuousWithinAt
  have hdu_eq : ∀ t ∈ Set.Icc 0 T, deriv u t = -kBar * (u t - lam t) := fun t ht ↦
    (hu_ode t ht).deriv
  have hdu_cont : ContinuousOn (deriv u) (Set.Icc 0 T) :=
    (continuousOn_const.mul (hu_cont.sub hlam.continuous.continuousOn)).congr hdu_eq
  set c := u T / T
  have hcT : c * T = u T := div_mul_cancel₀ (u T) hT.ne'
  have hdu_int : IntervalIntegrable (deriv u) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rwa [huIcc]
  have hdu2_int : IntervalIntegrable (fun t ↦ deriv u t ^ 2) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]; exact hdu_cont.pow 2
  have hint_du : (∫ t in (0 : ℝ)..T, deriv u t) = c * T := by
    have hftc : (∫ t in (0 : ℝ)..T, deriv u t) = u T - u 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hdu_int
      rw [huIcc]; intro t ht; rw [hdu_eq t ht]; exact hu_ode t ht
    rw [hftc, hu0, sub_zero, hcT]
  have hcs : c ^ 2 * T ≤ ∫ t in (0 : ℝ)..T, deriv u t ^ 2 := by
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (deriv u t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hT_le fun t _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (deriv u t - c) ^ 2) =
        fun t ↦ (deriv u t ^ 2 - 2 * c * deriv u t) + c ^ 2 := by ext t; ring
    rw [hexp, intervalIntegral.integral_add (hdu2_int.sub (hdu_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hdu2_int (hdu_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, hint_du, intervalIntegral.integral_const] at hnonneg
    simp only [sub_zero, smul_eq_mul] at hnonneg; nlinarith
  have hrhs_congr : Set.EqOn
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (w t - u t ^ 2))
      (fun t ↦ (1 + sigSq / kBar ^ 2) * deriv u t ^ 2 + sigSq * (D / kBar))
      (Set.uIcc 0 T) := by rw [huIcc]; intro t ht; dsimp only; rw [hvar t ht]
  rw [intervalIntegral.integral_congr hrhs_congr,
    intervalIntegral.integral_add (hdu2_int.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    transportWorkConstSpeed_def, hcT]
  simp only [sub_zero, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 + sigSq / kBar ^ 2)
  have hlin_eq : T * (sigSq * (D / kBar)) = sigSq * D / kBar * T := by ring
  have hmul_eq : (1 + sigSq / kBar ^ 2) * (c ^ 2 * T) =
      (1 + sigSq / kBar ^ 2) * c ^ 2 * T := by ring
  linarith

/-! ### Unconstrained optimal speed, critical variance, and small-duration expansion -/

/-- Unconstrained optimal constant transport speed
`c*(T) = k̄ λ_T / (2 (1 + σ_k² / k̄²) + k̄ T)` at fixed duration `T`. -/
noncomputable def optimalTransportSpeed (kBar sigSq lamT T : ℝ) : ℝ :=
  kBar * lamT / (2 * (1 + sigSq / kBar ^ 2) + kBar * T)

/-- Definitional expansion of `optimalTransportSpeed`. -/
lemma optimalTransportSpeed_def (kBar sigSq lamT T : ℝ) :
    optimalTransportSpeed kBar sigSq lamT T =
      kBar * lamT / (2 * (1 + sigSq / kBar ^ 2) + kBar * T) := by rfl

/-- Speed-optimized unconstrained transport work `W̄(T; c*(T))`. -/
noncomputable def optimizedTransportWork (kBar sigSq D lamT T : ℝ) : ℝ :=
  transportWorkConstSpeed kBar sigSq D lamT T (optimalTransportSpeed kBar sigSq lamT T)

/-- Definitional expansion of `optimizedTransportWork`. -/
lemma optimizedTransportWork_def (kBar sigSq D lamT T : ℝ) :
    optimizedTransportWork kBar sigSq D lamT T =
      transportWorkConstSpeed kBar sigSq D lamT T (optimalTransportSpeed kBar sigSq lamT T) := by
  rfl

/-- Exact completing-the-square identity expressing `transportWorkConstSpeed` around
`optimalTransportSpeed`. -/
theorem transportWorkConstSpeed_sub_optimized {kBar sigSq D lamT T c : ℝ}
    (hden : 2 * (1 + sigSq / kBar ^ 2) + kBar * T ≠ 0) :
    transportWorkConstSpeed kBar sigSq D lamT T c -
      optimizedTransportWork kBar sigSq D lamT T =
      ((1 + sigSq / kBar ^ 2) * T + (kBar / 2) * T ^ 2) *
        (c - optimalTransportSpeed kBar sigSq lamT T) ^ 2 := by
  set Q := 2 * (1 + sigSq / kBar ^ 2) + kBar * T
  have hQ_ne : Q ≠ 0 := hden
  have hsub : 1 + sigSq / kBar ^ 2 = (Q - kBar * T) / 2 := by simp only [Q]; ring
  rw [optimizedTransportWork_def, transportWorkConstSpeed_def, transportWorkConstSpeed_def,
    optimalTransportSpeed_def]
  change (1 + sigSq / kBar ^ 2) * c ^ 2 * T + sigSq * D / kBar * T +
      kBar / 2 * (lamT - c * T) ^ 2 -
      ((1 + sigSq / kBar ^ 2) * (kBar * lamT / Q) ^ 2 * T + sigSq * D / kBar * T +
        kBar / 2 * (lamT - kBar * lamT / Q * T) ^ 2) =
    ((1 + sigSq / kBar ^ 2) * T + kBar / 2 * T ^ 2) * (c - kBar * lamT / Q) ^ 2
  have hcancel : (1 + sigSq / kBar ^ 2) * c ^ 2 * T + sigSq * D / kBar * T +
      kBar / 2 * (lamT - c * T) ^ 2 -
      ((1 + sigSq / kBar ^ 2) * (kBar * lamT / Q) ^ 2 * T + sigSq * D / kBar * T +
        kBar / 2 * (lamT - kBar * lamT / Q * T) ^ 2) =
      (1 + sigSq / kBar ^ 2) * c ^ 2 * T + kBar / 2 * (lamT - c * T) ^ 2 -
        ((1 + sigSq / kBar ^ 2) * (kBar * lamT / Q) ^ 2 * T +
          kBar / 2 * (lamT - kBar * lamT / Q * T) ^ 2) := by ring
  rw [hcancel, hsub]; field_simp [hQ_ne]; ring

/-- For `0 < kBar`, `0 ≤ sigSq`, and `0 < T`, `optimalTransportSpeed` is the strict unique global
minimizer of `c ↦ transportWorkConstSpeed kBar sigSq D lamT T c` over all `c : ℝ`. -/
theorem isMinOn_transportWorkConstSpeed {kBar sigSq D lamT T : ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 < T) :
    IsMinOn (transportWorkConstSpeed kBar sigSq D lamT T) Set.univ
        (optimalTransportSpeed kBar sigSq lamT T) ∧
      ∀ c : ℝ, c ≠ optimalTransportSpeed kBar sigSq lamT T →
        optimizedTransportWork kBar sigSq D lamT T <
          transportWorkConstSpeed kBar sigSq D lamT T c := by
  have hden : 0 < 2 * (1 + sigSq / kBar ^ 2) + kBar * T := by positivity
  have hA : 0 < (1 + sigSq / kBar ^ 2) * T + (kBar / 2) * T ^ 2 := by positivity
  refine ⟨isMinOn_iff.mpr fun c _ ↦ ?_, fun c hc ↦ ?_⟩
  · have hid := transportWorkConstSpeed_sub_optimized (D := D) (lamT := lamT) (c := c) hden.ne'
    have hnn := mul_nonneg hA.le (sq_nonneg (c - optimalTransportSpeed kBar sigSq lamT T))
    rw [← optimizedTransportWork_def]; linarith
  · have hid := transportWorkConstSpeed_sub_optimized (D := D) (lamT := lamT) (c := c) hden.ne'
    have hpos := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))
    linarith

/-- Simplified rational formula for `optimizedTransportWork` whenever `0 < kBar` and the
denominator `2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T` is nonzero. -/
theorem optimizedTransportWork_eq_rat_of_ne {kBar sigSq D lamT T : ℝ} (hk : 0 < kBar)
    (hden : 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T ≠ 0) :
    optimizedTransportWork kBar sigSq D lamT T =
      (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) +
        (sigSq * D / kBar) * T := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  set P := 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T
  have hP_ne : P ≠ 0 := hden
  have hQ_eq : 2 * (1 + sigSq / kBar ^ 2) + kBar * T = P / kBar ^ 2 := by
    simp only [P]; field_simp
  have hsub : 1 + sigSq / kBar ^ 2 = (P - kBar ^ 3 * T) / (2 * kBar ^ 2) := by
    simp only [P]; field_simp; ring
  rw [optimizedTransportWork_def, optimalTransportSpeed_def, hQ_eq, transportWorkConstSpeed_def,
    hsub]
  change (P - kBar ^ 3 * T) / (2 * kBar ^ 2) * (kBar * lamT / (P / kBar ^ 2)) ^ 2 * T +
      sigSq * D / kBar * T + kBar / 2 * (lamT - kBar * lamT / (P / kBar ^ 2) * T) ^ 2 =
    (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / P + sigSq * D / kBar * T
  have hP_def : P = 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T := rfl
  field_simp [hP_ne, hk_ne]; rw [hP_def]; ring

/-- Simplified rational form of `optimizedTransportWork` for all `0 ≤ T` when `0 < kBar` and
`0 ≤ sigSq`. -/
theorem optimizedTransportWork_eq_rat {kBar sigSq D lamT T : ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 ≤ T) :
    optimizedTransportWork kBar sigSq D lamT T =
      (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) +
        (sigSq * D / kBar) * T :=
  optimizedTransportWork_eq_rat_of_ne hk
    (by positivity : 0 < 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T).ne'

/-- At zero duration `T = 0`, `optimizedTransportWork` equals the instantaneous quench cost
`k̄ λ_T² / 2`. -/
@[simp]
theorem optimizedTransportWork_zero (kBar sigSq D lamT : ℝ) :
    optimizedTransportWork kBar sigSq D lamT 0 = kBar * lamT ^ 2 / 2 := by
  rw [optimizedTransportWork_def, transportWorkConstSpeed_def]; ring

/-- Critical controller stiffness variance
`σ_{k,c}² = (k̄² / 2) (√(1 + k̄ λ_T² / D) - 1)` governing the collapse of the optimal unconstrained
transport duration to zero. -/
noncomputable def criticalTransportVar (kBar D lamT : ℝ) : ℝ :=
  (kBar ^ 2 / 2) * (Real.sqrt (1 + kBar * lamT ^ 2 / D) - 1)

/-- Definitional expansion of `criticalTransportVar`. -/
lemma criticalTransportVar_def (kBar D lamT : ℝ) :
    criticalTransportVar kBar D lamT =
      (kBar ^ 2 / 2) * (Real.sqrt (1 + kBar * lamT ^ 2 / D) - 1) := by rfl

/-- Unconstrained optimal transport duration `T*`, equal to
`λ_T √((σ_k² + k̄²) / (D σ_k² k̄)) - 2 (σ_k² + k̄²) / k̄³` below `criticalTransportVar` and `0` at
or above `criticalTransportVar`. -/
noncomputable def unconstrainedOptimalDuration (kBar sigSq D lamT : ℝ) : ℝ :=
  if sigSq < criticalTransportVar kBar D lamT then
    lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
      2 * (sigSq + kBar ^ 2) / kBar ^ 3
  else 0

/-- Definitional expansion of `unconstrainedOptimalDuration`. -/
lemma unconstrainedOptimalDuration_def (kBar sigSq D lamT : ℝ) :
    unconstrainedOptimalDuration kBar sigSq D lamT =
      if sigSq < criticalTransportVar kBar D lamT then
        lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
          2 * (sigSq + kBar ^ 2) / kBar ^ 3
      else 0 := by rfl

/-- Exact algebraic factorization linking `4 D σ_k² (σ_k² + k̄²) - k̄⁵ λ_T²` to
`sigSq - criticalTransportVar kBar D lamT`. -/
private lemma criticalTransportVar_factorization {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) :
    4 * D * sigSq * (sigSq + kBar ^ 2) - kBar ^ 5 * lamT ^ 2 =
      2 * D * (sigSq - criticalTransportVar kBar D lamT) *
        ((2 * sigSq + kBar ^ 2) + kBar ^ 2 * Real.sqrt (1 + kBar * lamT ^ 2 / D)) := by
  have hD_ne : D ≠ 0 := hD.ne'
  have hsq : Real.sqrt (1 + kBar * lamT ^ 2 / D) ^ 2 = 1 + kBar * lamT ^ 2 / D :=
    Real.sq_sqrt (by positivity)
  rw [criticalTransportVar_def]
  calc
    4 * D * sigSq * (sigSq + kBar ^ 2) - kBar ^ 5 * lamT ^ 2
        = D * ((2 * sigSq + kBar ^ 2) ^ 2 - kBar ^ 4 * (1 + kBar * lamT ^ 2 / D)) := by
          field_simp; ring
    _ = D * ((2 * sigSq + kBar ^ 2) ^ 2 -
          kBar ^ 4 * Real.sqrt (1 + kBar * lamT ^ 2 / D) ^ 2) := by rw [hsq]
    _ = 2 * D * (sigSq - (kBar ^ 2 / 2) * (Real.sqrt (1 + kBar * lamT ^ 2 / D) - 1)) *
          ((2 * sigSq + kBar ^ 2) + kBar ^ 2 * Real.sqrt (1 + kBar * lamT ^ 2 / D)) := by ring

/-- Sign equivalence between `4 D σ_k² (σ_k² + k̄²) - k̄⁵ λ_T²` and
`sigSq - criticalTransportVar kBar D lamT` when `0 < kBar`, `0 < D`, and `0 ≤ sigSq`. -/
private lemma four_mul_sigSq_sub_pow_five_sign {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 ≤ sigSq) :
    (4 * D * sigSq * (sigSq + kBar ^ 2) < kBar ^ 5 * lamT ^ 2 ↔
        sigSq < criticalTransportVar kBar D lamT) ∧
      (4 * D * sigSq * (sigSq + kBar ^ 2) = kBar ^ 5 * lamT ^ 2 ↔
        sigSq = criticalTransportVar kBar D lamT) ∧
      (kBar ^ 5 * lamT ^ 2 < 4 * D * sigSq * (sigSq + kBar ^ 2) ↔
        criticalTransportVar kBar D lamT < sigSq) := by
  have hfac := criticalTransportVar_factorization (sigSq := sigSq) (lamT := lamT) hk hD
  set S := (2 * sigSq + kBar ^ 2) + kBar ^ 2 * Real.sqrt (1 + kBar * lamT ^ 2 / D)
  have hS : 0 < S := by
    have : 0 ≤ Real.sqrt (1 + kBar * lamT ^ 2 / D) := Real.sqrt_nonneg _
    positivity
  have h2DS : 0 < 2 * D * S := mul_pos (by positivity) hS
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hge; push Not at hge
    have : 0 ≤ sigSq - criticalTransportVar kBar D lamT := sub_nonneg.mpr hge
    nlinarith
  · have : sigSq - criticalTransportVar kBar D lamT < 0 := sub_neg.mpr h
    nlinarith
  · have h0 : (sigSq - criticalTransportVar kBar D lamT) * (2 * D * S) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_right h2DS.ne']
  · rw [sub_eq_zero.mpr h] at hfac; linarith
  · by_contra hle; push Not at hle
    have : sigSq - criticalTransportVar kBar D lamT ≤ 0 := sub_nonpos.mpr hle
    nlinarith
  · have : 0 < sigSq - criticalTransportVar kBar D lamT := sub_pos.mpr h
    nlinarith

/-- The interior stationary duration candidate is strictly positive if and only if the controller
stiffness variance lies strictly below `criticalTransportVar`. -/
theorem lt_criticalTransportVar_iff_pos {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) (hlamT : 0 < lamT) :
    sigSq < criticalTransportVar kBar D lamT ↔
      0 < lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
        2 * (sigSq + kBar ^ 2) / kBar ^ 3 := by
  rw [← (four_mul_sigSq_sub_pow_five_sign hk hD hsig.le).1]
  set A := 2 * (sigSq + kBar ^ 2) / kBar ^ 3
  set B := lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar))
  have hA_pos : 0 < A := by positivity
  have hrad_pos : 0 < (sigSq + kBar ^ 2) / (D * sigSq * kBar) := by positivity
  have hB_pos : 0 < B := mul_pos hlamT (Real.sqrt_pos.mpr hrad_pos)
  have hdiff_sq : B ^ 2 - A ^ 2 =
      (sigSq + kBar ^ 2) * (kBar ^ 5 * lamT ^ 2 - 4 * D * sigSq * (sigSq + kBar ^ 2)) /
        (D * sigSq * kBar ^ 6) := by
    simp only [A, B, mul_pow, Real.sq_sqrt hrad_pos.le]; field_simp; ring
  have hden_pos : 0 < D * sigSq * kBar ^ 6 := by positivity
  constructor
  · intro hlt
    have hsq_pos : 0 < B ^ 2 - A ^ 2 := by
      rw [hdiff_sq]; exact div_pos (mul_pos (by positivity) (sub_pos.mpr hlt)) hden_pos
    nlinarith [add_pos hB_pos hA_pos]
  · intro hpos
    have hsq_pos : 0 < B ^ 2 - A ^ 2 := by nlinarith [sub_pos.mp hpos]
    rw [hdiff_sq, div_pos_iff_of_pos_right hden_pos] at hsq_pos
    have hnum_pos : 0 < sigSq + kBar ^ 2 := by positivity
    nlinarith

/-- Pairwise difference identity for `optimizedTransportWork` on `[0, ∞)`. -/
private lemma optimizedTransportWork_sub_eq {kBar sigSq D T₁ T₂ : ℝ} (lamT : ℝ)
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    let u₁ := 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T₁
    let u₂ := 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T₂
    let uStar := kBar ^ 3 * lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar))
    optimizedTransportWork kBar sigSq D lamT T₂ -
        optimizedTransportWork kBar sigSq D lamT T₁ =
      (sigSq * D / (kBar * u₁ * u₂)) * (T₂ - T₁) * (u₁ * u₂ - uStar ^ 2) := by
  intro u₁ u₂ uStar
  have hu₁ : 0 < u₁ := by positivity
  have hu₂ : 0 < u₂ := by positivity
  have hrad_nn : 0 ≤ (sigSq + kBar ^ 2) / (D * sigSq * kBar) := by positivity
  have huStar_sq :
      uStar ^ 2 = kBar ^ 6 * lamT ^ 2 * ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) := by
    simp only [uStar, mul_pow, Real.sq_sqrt hrad_nn]; ring
  rw [optimizedTransportWork_eq_rat hk hsig.le hT₂, optimizedTransportWork_eq_rat hk hsig.le hT₁]
  change (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / u₂ + sigSq * D / kBar * T₂ -
      ((kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / u₁ + sigSq * D / kBar * T₁) = _
  rw [huStar_sq]
  have hu_diff : u₂ - u₁ = kBar ^ 3 * (T₂ - T₁) := by simp only [u₁, u₂]; ring
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have hsig_ne : sigSq ≠ 0 := hsig.ne'
  have hu₁_ne : u₁ ≠ 0 := hu₁.ne'
  have hu₂_ne : u₂ ≠ 0 := hu₂.ne'
  field_simp
  linear_combination (kBar ^ 2 + sigSq) * kBar ^ 3 * lamT ^ 2 * D * sigSq * hu_diff

/-- Below `criticalTransportVar`, `unconstrainedOptimalDuration` is strictly positive and is the
strict unique global minimizer of `optimizedTransportWork` over `[0, ∞)`. -/
theorem isMinOn_optimizedTransportWork_of_lt {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) (hlamT : 0 < lamT)
    (hlt : sigSq < criticalTransportVar kBar D lamT) :
    0 < unconstrainedOptimalDuration kBar sigSq D lamT ∧
      IsMinOn (optimizedTransportWork kBar sigSq D lamT) (Set.Ici 0)
        (unconstrainedOptimalDuration kBar sigSq D lamT) ∧
      ∀ T ∈ Set.Ici (0 : ℝ), T ≠ unconstrainedOptimalDuration kBar sigSq D lamT →
        optimizedTransportWork kBar sigSq D lamT
            (unconstrainedOptimalDuration kBar sigSq D lamT) <
          optimizedTransportWork kBar sigSq D lamT T := by
  have hTstar_eq : unconstrainedOptimalDuration kBar sigSq D lamT =
      lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
        2 * (sigSq + kBar ^ 2) / kBar ^ 3 := by
    rw [unconstrainedOptimalDuration_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  have hTstar_pos : 0 < unconstrainedOptimalDuration kBar sigSq D lamT :=
    hTstar_eq ▸ (lt_criticalTransportVar_iff_pos hk hD hsig hlamT).mp hlt
  set Tstar := unconstrainedOptimalDuration kBar sigSq D lamT
  have hu1_eq : 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * Tstar =
      kBar ^ 3 * lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) := by
    rw [hTstar_eq]; have := hk.ne'; field_simp; ring
  have hquad : ∀ T : ℝ, 0 ≤ T →
      optimizedTransportWork kBar sigSq D lamT T -
        optimizedTransportWork kBar sigSq D lamT Tstar =
        (sigSq * D * kBar ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T)) *
          (T - Tstar) ^ 2 := fun T hT ↦ by
    have hid := optimizedTransportWork_sub_eq lamT hk hD hsig hTstar_pos.le hT
    dsimp only at hid; rw [hid]
    set uStar := kBar ^ 3 * lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar))
    set uT := 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T
    have hu1 : 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * Tstar = uStar := hu1_eq
    rw [hu1]
    have huStar_ne : uStar ≠ 0 :=
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne'
    have huT_ne : uT ≠ 0 := (by positivity : 0 < uT).ne'
    have hk_ne : kBar ≠ 0 := hk.ne'
    have hu_sub : uT - uStar = kBar ^ 3 * (T - Tstar) := by rw [← hu1]; simp only [uT]; ring
    calc
      sigSq * D / (kBar * uStar * uT) * (T - Tstar) * (uStar * uT - uStar ^ 2)
          = sigSq * D / (kBar * uT) * (T - Tstar) * (uT - uStar) := by field_simp
      _ = sigSq * D * kBar ^ 2 / uT * (T - Tstar) ^ 2 := by rw [hu_sub]; field_simp
  refine ⟨hTstar_pos, isMinOn_iff.mpr fun T hT ↦ ?_, fun T hT hne ↦ ?_⟩
  · have hT0 : 0 ≤ T := hT
    have hcoeff : 0 < sigSq * D * kBar ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) := by
      positivity
    linarith [hquad T hT0, mul_nonneg hcoeff.le (sq_nonneg (T - Tstar))]
  · have hT0 : 0 ≤ T := hT
    have hcoeff : 0 < sigSq * D * kBar ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) := by
      positivity
    linarith [hquad T hT0, mul_pos hcoeff (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

/-- At or above `criticalTransportVar`, `unconstrainedOptimalDuration` collapses to `0` and `0` is
the strict unique global minimizer of `optimizedTransportWork` over `[0, ∞)`. -/
theorem isMinOn_optimizedTransportWork_zero_of_le {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) (hlamT : 0 < lamT)
    (hle : criticalTransportVar kBar D lamT ≤ sigSq) :
    unconstrainedOptimalDuration kBar sigSq D lamT = 0 ∧
      IsMinOn (optimizedTransportWork kBar sigSq D lamT) (Set.Ici 0) 0 ∧
      ∀ T ∈ Set.Ici (0 : ℝ), T ≠ 0 →
        optimizedTransportWork kBar sigSq D lamT 0 <
          optimizedTransportWork kBar sigSq D lamT T := by
  have hTstar0 : unconstrainedOptimalDuration kBar sigSq D lamT = 0 := by
    rw [unconstrainedOptimalDuration_def,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hle)]
  have hraw_np : lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
      2 * (sigSq + kBar ^ 2) / kBar ^ 3 ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact not_lt.mpr hle ((lt_criticalTransportVar_iff_pos hk hD hsig hlamT).mpr hpos)
  set uStar := kBar ^ 3 * lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar))
  set β := 2 * (kBar ^ 2 + sigSq)
  have huStar_le : uStar ≤ β := by
    have hmul := mul_nonpos_of_nonneg_of_nonpos (pow_pos hk 3).le hraw_np
    have hexp : kBar ^ 3 * (lamT * Real.sqrt ((sigSq + kBar ^ 2) / (D * sigSq * kBar)) -
        2 * (sigSq + kBar ^ 2) / kBar ^ 3) = uStar - β := by
      simp only [uStar, β]; have := hk.ne'; field_simp; ring
    linarith
  have hstrict : ∀ T : ℝ, 0 < T →
      optimizedTransportWork kBar sigSq D lamT 0 <
        optimizedTransportWork kBar sigSq D lamT T := fun T hT ↦ by
    have hid := optimizedTransportWork_sub_eq lamT hk hD hsig le_rfl hT.le
    dsimp only at hid
    set uT := β + kBar ^ 3 * T
    have huStar_pos : 0 < uStar :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have hβ_pos : 0 < β := by positivity
    have huT_gt : β < uT := by simp only [uT]; linarith [mul_pos (pow_pos hk 3) hT]
    have huT_pos : 0 < uT := hβ_pos.trans huT_gt
    have hprod_gt : uStar ^ 2 < β * uT :=
      (pow_le_pow_left₀ huStar_pos.le huStar_le 2).trans_lt (by nlinarith)
    have hrhs_pos : 0 < (sigSq * D / (kBar * β * uT)) * (T - 0) * (β * uT - uStar ^ 2) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (sub_pos.mpr hprod_gt)
    have hid0 : optimizedTransportWork kBar sigSq D lamT T -
        optimizedTransportWork kBar sigSq D lamT 0 =
        (sigSq * D / (kBar * β * uT)) * (T - 0) * (β * uT - uStar ^ 2) := by
      simpa [β, uT, uStar] using hid
    linarith
  refine ⟨hTstar0, isMinOn_iff.mpr fun T hT ↦ ?_, fun T hT hne ↦ hstrict T
    (lt_of_le_of_ne hT hne.symm)⟩
  rcases eq_or_lt_of_le (show 0 ≤ T from hT) with rfl | hpos
  · exact le_rfl
  · exact (hstrict T hpos).le

/-- Quasistatic equilibrium limit: as controller stiffness variance `sigSq → 0⁺`, the unconstrained
optimal protocol duration diverges to `+∞`. -/
theorem tendsto_unconstrainedOptimalDuration_nhdsGT_zero {kBar D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hlamT : 0 < lamT) :
    Tendsto (fun sigSq ↦ unconstrainedOptimalDuration kBar sigSq D lamT)
      (𝓝[>] 0) atTop := by
  have hcrit_pos : 0 < criticalTransportVar kBar D lamT := by
    rw [criticalTransportVar_def]
    have hgt1 : 1 < 1 + kBar * lamT ^ 2 / D := by
      have : 0 < kBar * lamT ^ 2 / D := by positivity
      linarith
    have hsqrt : 1 < Real.sqrt (1 + kBar * lamT ^ 2 / D) := by
      have h := Real.sqrt_lt_sqrt zero_le_one hgt1
      rwa [Real.sqrt_one] at h
    exact mul_pos (by positivity) (sub_pos.mpr hsqrt)
  have hδ_pos : 0 < min (criticalTransportVar kBar D lamT) 1 := lt_min hcrit_pos zero_lt_one
  have hev : (fun sigSq : ℝ ↦
      lamT * Real.sqrt ((kBar / D) * sigSq⁻¹) - 2 * (1 + kBar ^ 2) / kBar ^ 3) ≤ᶠ[𝓝[>] 0]
      (fun sigSq ↦ unconstrainedOptimalDuration kBar sigSq D lamT) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with sigSq hmem
    have hsig_pos : 0 < sigSq := hmem.1
    have hsig_crit : sigSq < criticalTransportVar kBar D lamT :=
      lt_of_lt_of_le hmem.2 (min_le_left _ _)
    have hsig_one : sigSq ≤ 1 := (lt_of_lt_of_le hmem.2 (min_le_right _ _)).le
    rw [unconstrainedOptimalDuration_def, ite_eq_left_iff.mpr fun h ↦ absurd hsig_crit h]
    have hrad_le : (kBar / D) * sigSq⁻¹ ≤ (sigSq + kBar ^ 2) / (D * sigSq * kBar) := by
      have h1 : (kBar / D) * sigSq⁻¹ = kBar ^ 2 / (D * sigSq * kBar) := by
        have := hk.ne'; have := hD.ne'; have := hsig_pos.ne'; field_simp
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsub_le : 2 * (sigSq + kBar ^ 2) / kBar ^ 3 ≤ 2 * (1 + kBar ^ 2) / kBar ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) hlamT.le]
  have ht1 : Tendsto (fun sigSq : ℝ ↦ (kBar / D) * sigSq⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  have ht2 := Filter.Tendsto.const_mul_atTop hlamT (Real.tendsto_sqrt_atTop.comp ht1)
  have ht3 : Tendsto
      (fun sigSq : ℝ ↦
        lamT * Real.sqrt ((kBar / D) * sigSq⁻¹) - 2 * (1 + kBar ^ 2) / kBar ^ 3)
      (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-(2 * (1 + kBar ^ 2) / kBar ^ 3)) ht2
  exact tendsto_atTop_mono' (𝓝[>] 0) hev ht3

/-- Linear slope `W̄'(0; c*) = σ_k² (D / k̄ - k̄⁴ λ_T² / (4 σ_k² (k̄² + σ_k²)))` of the
small-duration expansion of `optimizedTransportWork` at `T = 0`. -/
noncomputable def smallTTransportSlope (kBar sigSq D lamT : ℝ) : ℝ :=
  sigSq * (D / kBar - kBar ^ 4 * lamT ^ 2 / (4 * sigSq * (kBar ^ 2 + sigSq)))

/-- Definitional expansion of `smallTTransportSlope`. -/
lemma smallTTransportSlope_def (kBar sigSq D lamT : ℝ) :
    smallTTransportSlope kBar sigSq D lamT =
      sigSq * (D / kBar - kBar ^ 4 * lamT ^ 2 / (4 * sigSq * (kBar ^ 2 + sigSq))) := by rfl

/-- Exact algebraic Taylor remainder formula for `optimizedTransportWork` around `T = 0`. -/
private lemma optimizedTransportWork_sub_linear_eq {kBar sigSq D lamT T : ℝ}
    (hk : 0 < kBar) (hsig : 0 < sigSq)
    (hden : 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T ≠ 0) :
    optimizedTransportWork kBar sigSq D lamT T -
      (optimizedTransportWork kBar sigSq D lamT 0 +
        smallTTransportSlope kBar sigSq D lamT * T) =
      (kBar ^ 7 * lamT ^ 2 /
        (4 * (kBar ^ 2 + sigSq) * (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T))) * T ^ 2 := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hsig_ne : sigSq ≠ 0 := hsig.ne'
  set A := kBar ^ 2 + sigSq
  have hA_ne : A ≠ 0 := by positivity
  set P := 2 * A + kBar ^ 3 * T
  have hP_ne : P ≠ 0 := hden
  rw [optimizedTransportWork_eq_rat_of_ne hk hden, optimizedTransportWork_zero,
    smallTTransportSlope_def]
  change A * kBar * lamT ^ 2 / P + sigSq * D / kBar * T -
      (kBar * lamT ^ 2 / 2 + sigSq * (D / kBar - kBar ^ 4 * lamT ^ 2 / (4 * sigSq * A)) * T) =
    kBar ^ 7 * lamT ^ 2 / (4 * A * P) * T ^ 2
  have hP_def : P = 2 * A + kBar ^ 3 * T := rfl
  field_simp [hk_ne, hsig_ne, hA_ne, hP_ne]; rw [hP_def]; ring

/-- `optimizedTransportWork` has exact derivative `smallTTransportSlope` at `T = 0` whenever
`0 < kBar` and `0 < sigSq`. -/
theorem hasDerivAt_optimizedTransportWork_zero {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hsig : 0 < sigSq) :
    HasDerivAt (optimizedTransportWork kBar sigSq D lamT)
      (smallTTransportSlope kBar sigSq D lamT) 0 := by
  set r := (kBar ^ 2 + sigSq) / kBar ^ 3
  have hr_pos : 0 < r := by positivity
  have hks_pos : 0 < kBar ^ 2 + sigSq := by positivity
  let fRat : ℝ → ℝ := fun T ↦
    (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) +
      (sigSq * D / kBar) * T
  have hev : fRat =ᶠ[𝓝 0] optimizedTransportWork kBar sigSq D lamT := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with T hT
    have h1 : -(kBar ^ 2 + sigSq) < kBar ^ 3 * T := by
      have hlt := mul_lt_mul_of_pos_left hT.1 (pow_pos hk 3)
      have hr_eq : kBar ^ 3 * (-r) = -(kBar ^ 2 + sigSq) := by
        simp only [r]; have := hk.ne'; field_simp
      rwa [hr_eq] at hlt
    exact (optimizedTransportWork_eq_rat_of_ne hk (by linarith)).symm
  have hfRat : HasDerivAt fRat (smallTTransportSlope kBar sigSq D lamT) 0 := by
    have hden0 : 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * (0 : ℝ) ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun T ↦ 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) (kBar ^ 3) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (kBar ^ 3)).const_add
        (2 * (kBar ^ 2 + sigSq))
    have hd_div : HasDerivAt
        (fun T ↦ (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 /
          (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T))
        (-(((kBar ^ 2 + sigSq) * kBar * lamT ^ 2) * kBar ^ 3) /
          (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * 0) ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℝ) ((kBar ^ 2 + sigSq) * kBar * lamT ^ 2)).div
        hd_den hden0 using 1; ring
    have hd_lin : HasDerivAt (fun T : ℝ ↦ (sigSq * D / kBar) * T) (sigSq * D / kBar) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (sigSq * D / kBar)
    convert hd_div.add hd_lin using 1
    rw [smallTTransportSlope_def]
    set A := kBar ^ 2 + sigSq
    have hA_ne : A ≠ 0 := hks_pos.ne'
    have hk_ne : kBar ≠ 0 := hk.ne'
    have hsig_ne : sigSq ≠ 0 := hsig.ne'
    change sigSq * (D / kBar - kBar ^ 4 * lamT ^ 2 / (4 * sigSq * A)) =
      -(A * kBar * lamT ^ 2 * kBar ^ 3) / (2 * A + kBar ^ 3 * 0) ^ 2 + sigSq * D / kBar
    field_simp [hk_ne, hsig_ne, hA_ne]; ring
  exact hfRat.congr_of_eventuallyEq hev.symm

/-- Small-duration quadratic Taylor remainder bound
`W̄(T; c*) - (W̄(0; c*) + W̄'(0; c*) T) = O(T²)` as `T → 0`. -/
theorem optimizedTransportWork_sub_linear_isBigO {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hsig : 0 < sigSq) :
    (fun T ↦ optimizedTransportWork kBar sigSq D lamT T -
        (optimizedTransportWork kBar sigSq D lamT 0 +
          smallTTransportSlope kBar sigSq D lamT * T)) =O[𝓝 0]
      (fun T ↦ T ^ 2) := by
  set r := (kBar ^ 2 + sigSq) / kBar ^ 3
  have hr_pos : 0 < r := by positivity
  refine IsBigO.of_bound (kBar ^ 7 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq) ^ 2)) ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with T hT
  have hden_ge : kBar ^ 2 + sigSq ≤ 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T := by
    have h1 := mul_lt_mul_of_pos_left hT.1 (pow_pos hk 3)
    have hr_eq : kBar ^ 3 * (-r) = -(kBar ^ 2 + sigSq) := by
      simp only [r]; have := hk.ne'; field_simp
    rw [hr_eq] at h1; linarith
  have hden_pos : 0 < 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T :=
    (by positivity : 0 < kBar ^ 2 + sigSq).trans_le hden_ge
  rw [optimizedTransportWork_sub_linear_eq hk hsig hden_pos.ne']
  have hcoeff_nn : 0 ≤ kBar ^ 7 * lamT ^ 2 /
      (4 * (kBar ^ 2 + sigSq) * (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T)) := by positivity
  have hcoeff_le : kBar ^ 7 * lamT ^ 2 /
      (4 * (kBar ^ 2 + sigSq) * (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T)) ≤
      kBar ^ 7 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn, abs_sq]
  exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg T)

/-- Exact sign-change trichotomy of `smallTTransportSlope` across `criticalTransportVar`. -/
theorem smallTTransportSlope_sign_trichotomy {kBar sigSq D : ℝ} (lamT : ℝ)
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) :
    (smallTTransportSlope kBar sigSq D lamT < 0 ↔
        sigSq < criticalTransportVar kBar D lamT) ∧
      (smallTTransportSlope kBar sigSq D lamT = 0 ↔
        sigSq = criticalTransportVar kBar D lamT) ∧
      (0 < smallTTransportSlope kBar sigSq D lamT ↔
        criticalTransportVar kBar D lamT < sigSq) := by
  set A := kBar ^ 2 + sigSq
  have hA_pos : 0 < A := by positivity
  have hrat : smallTTransportSlope kBar sigSq D lamT =
      (4 * D * sigSq * (sigSq + kBar ^ 2) - kBar ^ 5 * lamT ^ 2) / (4 * kBar * A) := by
    rw [smallTTransportSlope_def]
    have hk_ne : kBar ≠ 0 := hk.ne'
    have hsig_ne : sigSq ≠ 0 := hsig.ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    change sigSq * (D / kBar - kBar ^ 4 * lamT ^ 2 / (4 * sigSq * A)) = _
    field_simp [hk_ne, hsig_ne, hA_ne]; simp only [A]; ring
  have hden_pos : 0 < 4 * kBar * A := by positivity
  have htri := four_mul_sigSq_sub_pow_five_sign (lamT := lamT) hk hD hsig.le
  rw [hrat]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ div_neg_of_neg_of_pos (sub_neg.mpr (htri.1.mpr h)) hden_pos⟩,
    ?_, ?_⟩
  · have hm := mul_neg_of_neg_of_pos h hden_pos
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
    exact htri.1.mp (sub_neg.mp hm)
  · rw [div_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (sub_eq_zero.mpr (htri.2.1.mpr h))⟩
    exact h.elim (fun hnum ↦ htri.2.1.mp (sub_eq_zero.mp hnum))
      (fun hden ↦ absurd hden hden_pos.ne')
  · rw [div_pos_iff_of_pos_right hden_pos, sub_pos]; exact htri.2.2

/-! ### Endpoint-constrained optimal transport (`u(T) = λ_T`) -/

/-- For positive protocol duration `0 < T`, a constant-speed mean trajectory `u(t) = c t` satisfies
the endpoint constraint `u(T) = lamT` if and only if `c = lamT / T`. -/
theorem constSpeed_endpoint_iff {lamT T c : ℝ} (hT : 0 < T) :
    c * T = lamT ↔ c = lamT / T :=
  ⟨fun h ↦ eq_div_of_mul_eq hT.ne' h, fun h ↦ by rw [h, div_mul_cancel₀ _ hT.ne']⟩

/-- Endpoint-constrained transport work
`W̄_C(T) = (1 + σ_k² / k̄²) (λ_T² / T) + (σ_k² D / k̄) T`. -/
noncomputable def constrainedTransportWork (kBar sigSq D lamT T : ℝ) : ℝ :=
  (1 + sigSq / kBar ^ 2) * (lamT ^ 2 / T) + (sigSq * D / kBar) * T

/-- Definitional expansion of `constrainedTransportWork`. -/
lemma constrainedTransportWork_def (kBar sigSq D lamT T : ℝ) :
    constrainedTransportWork kBar sigSq D lamT T =
      (1 + sigSq / kBar ^ 2) * (lamT ^ 2 / T) + (sigSq * D / kBar) * T := by rfl

/-- Substituting the endpoint-constrained speed `c = lamT / T` (`0 < T`) into
`transportWorkConstSpeed` eliminates the boundary penalty and recovers
`constrainedTransportWork`. -/
theorem transportWorkConstSpeed_div_eq_constrained {kBar sigSq D lamT T : ℝ} (hT : 0 < T) :
    transportWorkConstSpeed kBar sigSq D lamT T (lamT / T) =
      constrainedTransportWork kBar sigSq D lamT T := by
  have hT_ne : T ≠ 0 := hT.ne'
  rw [transportWorkConstSpeed_def, constrainedTransportWork_def]; field_simp; ring

/-- Among all `C¹` protocols solving the fast-switching moment ODEs from equilibrium initial
conditions `u(0) = 0`, `w(0) = D / k̄` and satisfying the endpoint constraint `u(T) = lamT`
(`0 < T`), `constrainedTransportWork` is a global lower bound on total transport work. -/
theorem constrainedTransportWork_le_fastTransportTotalWork {kBar sigSq D lamT T : ℝ}
    {lam u w : ℝ → ℝ} (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 < T)
    (hlam : ContDiff ℝ 1 lam)
    (hode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam D u w (Set.Icc 0 T))
    (hu0 : u 0 = 0) (hw0 : w 0 = D / kBar) (huT : u T = lamT) :
    constrainedTransportWork kBar sigSq D lamT T ≤
      fastTransportTotalWork kBar sigSq 0 lamT lam u w T := by
  rw [← transportWorkConstSpeed_div_eq_constrained hT, ← huT]
  exact transportWorkConstSpeed_le_fastTransportTotalWork hk hsig hT hlam hode hu0 hw0

/-- Endpoint-constrained optimal duration
`T*_C = √((1 + σ_k² / k̄²) (λ_T² k̄ / (σ_k² D)))`. -/
noncomputable def constrainedOptimalDuration (kBar sigSq D lamT : ℝ) : ℝ :=
  Real.sqrt ((1 + sigSq / kBar ^ 2) * (lamT ^ 2 * kBar / (sigSq * D)))

/-- Definitional expansion of `constrainedOptimalDuration`. -/
lemma constrainedOptimalDuration_def (kBar sigSq D lamT : ℝ) :
    constrainedOptimalDuration kBar sigSq D lamT =
      Real.sqrt ((1 + sigSq / kBar ^ 2) * (lamT ^ 2 * kBar / (sigSq * D))) := by rfl

/-- For `0 < kBar`, `0 < D`, `0 < sigSq`, and `lamT ≠ 0`, `constrainedOptimalDuration` remains
strictly positive for every positive controller variance (removing the zero-time transition) and is
the strict unique global minimizer of `constrainedTransportWork` over `(0, ∞)`. -/
theorem isMinOn_constrainedTransportWork {kBar sigSq D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hsig : 0 < sigSq) (hlamT : lamT ≠ 0) :
    0 < constrainedOptimalDuration kBar sigSq D lamT ∧
      IsMinOn (constrainedTransportWork kBar sigSq D lamT) (Set.Ioi 0)
        (constrainedOptimalDuration kBar sigSq D lamT) ∧
      ∀ T ∈ Set.Ioi (0 : ℝ), T ≠ constrainedOptimalDuration kBar sigSq D lamT →
        constrainedTransportWork kBar sigSq D lamT
            (constrainedOptimalDuration kBar sigSq D lamT) <
          constrainedTransportWork kBar sigSq D lamT T := by
  have hlamT_sq : 0 < lamT ^ 2 := sq_pos_of_ne_zero hlamT
  have hrad_pos : 0 < (1 + sigSq / kBar ^ 2) * (lamT ^ 2 * kBar / (sigSq * D)) := by positivity
  set Tc := constrainedOptimalDuration kBar sigSq D lamT
  have hTc_pos : 0 < Tc := Real.sqrt_pos.mpr hrad_pos
  have hTc_sq : Tc ^ 2 = (1 + sigSq / kBar ^ 2) * (lamT ^ 2 * kBar / (sigSq * D)) :=
    Real.sq_sqrt hrad_pos.le
  have hquad : ∀ T : ℝ, 0 < T →
      constrainedTransportWork kBar sigSq D lamT T -
        constrainedTransportWork kBar sigSq D lamT Tc =
        (sigSq * D / (kBar * T)) * (T - Tc) ^ 2 := fun T hT ↦ by
    rw [constrainedTransportWork_def, constrainedTransportWork_def]
    have hA : (1 + sigSq / kBar ^ 2) * lamT ^ 2 = (sigSq * D / kBar) * Tc ^ 2 := by
      rw [hTc_sq]; have := hk.ne'; have := hD.ne'; have := hsig.ne'; field_simp
    have hk_ne : kBar ≠ 0 := hk.ne'
    have hT_ne : T ≠ 0 := hT.ne'
    have hTc_ne : Tc ≠ 0 := hTc_pos.ne'
    calc
      (1 + sigSq / kBar ^ 2) * (lamT ^ 2 / T) + sigSq * D / kBar * T -
          ((1 + sigSq / kBar ^ 2) * (lamT ^ 2 / Tc) + sigSq * D / kBar * Tc)
          = (1 + sigSq / kBar ^ 2) * lamT ^ 2 / T + sigSq * D / kBar * T -
              ((1 + sigSq / kBar ^ 2) * lamT ^ 2 / Tc + sigSq * D / kBar * Tc) := by ring
      _ = (sigSq * D / kBar) * Tc ^ 2 / T + sigSq * D / kBar * T -
            ((sigSq * D / kBar) * Tc ^ 2 / Tc + sigSq * D / kBar * Tc) := by rw [hA]
      _ = sigSq * D / (kBar * T) * (T - Tc) ^ 2 := by field_simp; ring
  refine ⟨hTc_pos, isMinOn_iff.mpr fun T hT ↦ ?_, fun T hT hne ↦ ?_⟩
  · have hT0 : 0 < T := hT
    linarith [hquad T hT0, mul_nonneg (by positivity : 0 ≤ sigSq * D / (kBar * T))
      (sq_nonneg (T - Tc))]
  · have hT0 : 0 < T := hT
    linarith [hquad T hT0, mul_pos (by positivity : 0 < sigSq * D / (kBar * T))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

/-- Quasistatic equilibrium limit for endpoint-constrained transport: as controller stiffness
variance `sigSq → 0⁺`, `constrainedOptimalDuration` diverges to `+∞`. -/
theorem tendsto_constrainedOptimalDuration_nhdsGT_zero {kBar D lamT : ℝ}
    (hk : 0 < kBar) (hD : 0 < D) (hlamT : lamT ≠ 0) :
    Tendsto (fun s ↦ constrainedOptimalDuration kBar s D lamT) (𝓝[>] 0) atTop := by
  have hlamT_sq : 0 < lamT ^ 2 := sq_pos_of_ne_zero hlamT
  have hev : (fun s : ℝ ↦ Real.sqrt ((lamT ^ 2 * kBar / D) * s⁻¹)) ≤ᶠ[𝓝[>] 0]
      (fun s ↦ constrainedOptimalDuration kBar s D lamT) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [constrainedOptimalDuration_def]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 1 ≤ 1 + s / kBar ^ 2 := by linarith [show 0 ≤ s / kBar ^ 2 by positivity]
    have h2 : (lamT ^ 2 * kBar / D) * s⁻¹ = lamT ^ 2 * kBar / (s * D) := by
      have := hD.ne'; have := hs.ne'; field_simp
    rw [h2]; exact le_mul_of_one_le_left (by positivity) h1
  have ht1 : Tendsto (fun s : ℝ ↦ (lamT ^ 2 * kBar / D) * s⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  exact tendsto_atTop_mono' (𝓝[>] 0) hev (Real.tendsto_sqrt_atTop.comp ht1)

end Papers.arxiv_2605_06424
