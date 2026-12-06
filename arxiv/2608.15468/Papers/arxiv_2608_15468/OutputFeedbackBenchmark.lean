module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.OutputFeedbackExistence
public import Papers.arxiv_2608_15468.OutputFeedbackGlobal
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.HurwitzISS
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Closed-Loop Non-Vacuity Witness and Source Discrepancy Counterexamples

Formalization of the Section 5 multi-observer output-feedback closed-loop benchmark witness and
the genuine-carrier counterexamples for the mathematical discrepancies in Sections 4.1, 4.3, and
4.4 of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `fixed_eps_limit_counterexample`: for every fixed `ε > 0` on the Section 5 benchmark plant
  with sinusoidal disturbance `d(t) = 2 sin(10 t)` and peaking-free initialization `yHat 0 = y 0`,
  `δ(η(t), y(t), t) + l(t) / k_p` retains a non-vanishing `O(ε)` steady-state oscillation and does
  not converge to `0` as `t → ∞` (Section 4.1, eqs. `(21)`--`(22)`).
* `slidingVar_injection_counterexample`: on the Section 5 benchmark plant, the derivative of
  `s(t) = y(t) - K ηHat(t)` along `IsIdealReducedObserver` differs from eq. `(36)` whenever
  `-K L Abar₁ (η - ηHat) ≠ 0` (Section 4.3, eq. `(36)` vs. Section 4.4, eq. `(40)`).
* `section5OutputFeedback_nonvacuity`: joint closed-loop non-vacuity witness on the full uncertain
  Section 5 nonminimum-phase plant (`A₀ = [1]`, `B₀ = [-1]`, `Abar₁ = [1]`, `Bbar₁ = 1`,
  `ΔA₁ = [1]`, `ΔB₁ = 1 / 2`, `k_p = 1`, `d(t) = 2 sin(10 t)`, `K = [3]`, `L = [3]`, `c = 1`)
  starting from the non-equilibrium Section 5 initial state `η(0) = [3]`, `y(0) = 3`,
  `yHat(0) = 3`, `Z(0) = [-9]` (`ηHat(0) = [0]`, `s(0) = 3 ≠ 0`), proving global Filippov
  existence via `outputFeedback_stabilization`, uniform boundedness, finite-time reaching, and
  asymptotic convergence `(s, η, y, ηHat, δ - d) → 0`.
* `substitutedObserver_closedLoop_counterexample`: closed-loop Filippov counterexample on the
  nominal Section 5 plant (`ΔA₁ = 0`, `ΔB₁ = 0`, `d = 0`) from `η(0) = [3]`, `y(0) = 3`,
  `yHat(0) = 3`, `Z(0) = [-9]` proving that for every `ε > 0` and `c > 0`, a global closed-loop
  trajectory of `IsSubstitutedOutputFeedbackFilippovSol` exists and **every** such trajectory
  fails `s(t) → 0 ∧ η(t) → 0 ∧ y(t) → 0`.
* `fixed_eps_lyapunov_stability_counterexample`: closed-loop counterexample on the uncertain
  Section 5 plant with smooth bounded Lipschitz constant disturbance `d(t) = 2` proving that for
  every `ε > 0` and `c ∈ (0, 2)`, a global closed-loop trajectory of `IsOutputFeedbackFilippovSol`
  exists from `(0, 0, 0, 0)` and **every** such trajectory exits a fixed radius `r ≤ |y t|`,
  refuting `(0, 0)` equilibrium invariance and fixed-`ε` Lyapunov stability.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.1, equations `(21)`--`(22)`: `fixed_eps_limit_counterexample`.
- Section 4.3 (`Application of the Estimated Variables in the Control Law`), equation `(36)`:
  `slidingVar_injection_counterexample`.
- Section 4.4 (`Stability Analysis`) and Section 5 (`Simulation Results`, `nonMinimum.tex:588-605`):
  `section5OutputFeedback_nonvacuity`, `substitutedObserver_closedLoop_counterexample`,
  `fixed_eps_lyapunov_stability_counterexample`.

## Formalization Notes

1. **Fixed-`ε` sinusoidal lag in eqs. `(21)`--`(22)`**: for any fixed `ε > 0`, `δ + l / k_p`
   does not converge to `0` under
   `d(t) = 2 sin(10 t)`, witnessed with `yHat 0 = y 0 = 0` and `ηHat = η` by
   `fixed_eps_limit_counterexample`.
2. **Omitted observer-injection term in eq. `(36)`**: differentiating
   `s = y - K ηHat` along the ideal reduced-order observer eq. `(27)`
   introduces `-K L Abar₁ (η - ηHat)` (included in eq. `(40)`), witnessed
   by `slidingVar_injection_counterexample`.
3. **Closed-loop instability under the substituted reduced-order observer `(33)`--`(34)`**:
   coupling eqs. `(33)`--`(34)` in place
   of the ideal observer eqs. `(27)`--`(28)` and `(32)` cancels `-L Abar₁ (η - ηHat)`
   and creates a control-invariant unstable mode `φ' = r φ` (`r > 0`,
   `ε r² + (2 ε + 1) r - 1 = 0`), witnessed in closed loop for all `ε > 0` and `c > 0` by
   `substitutedObserver_closedLoop_counterexample`.
4. **Failure of fixed-`ε` Lyapunov stability of `(0, 0)` when `c < |d(t₀)|`**: under `d(t) = 2`
   with `c ∈ (0, 2)` and peaking-free `(0, 0, 0, 0)` initialization (`ρ(0) = c < 2 = |d(0)|`),
   every `IsOutputFeedbackFilippovSol` exits a positive radius `r ≤ |y t|`, witnessed by
   `fixed_eps_lyapunov_stability_counterexample`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Open-Loop Errata Counterexamples on the Benchmark Plant -/

section ErrataOpenLoopWitnesses

/-- Fixed-`ε` sinusoidal lag counterexample: on the benchmark plant with `d(t) = 2 sin(10 t)`, for
**every** fixed `ε > 0` there exist a normal-form plant trajectory and a peaking-free
(`yHat 0 = y 0`) high-gain output observer with zero state-estimation error (`ηHat = η`) along
which `δ(η(t), y(t), t) + l(t) / k_p` does not converge to `0` as `t → ∞`. -/
theorem fixed_eps_limit_counterexample :
    ∀ ε > (0 : ℝ),
      ∃ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
          u section5Disturbance 0 η y ∧
        IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0 yHat y ηHat ∧
        yHat 0 = y 0 ∧ ηHat = η ∧
        ¬ Tendsto (fun t ↦
          lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
            section5Disturbance (η t) (y t) t +
          auxFilterVar ε (yHat t) (y t) / section5Kp) atTop (𝓝 0) := by
  intro ε hε
  let D : ℝ := 1 + 100 * ε ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let a : ℝ := 20 * ε ^ 2 / D
  let b : ℝ := -2 * ε / D
  let u : ℝ → ℝ := fun t ↦ -section5Disturbance t
  let yHat : ℝ → ℝ := fun t ↦
    a * (Real.cos (10 * t) - Real.exp (-t / ε)) + b * Real.sin (10 * t)
  have hnorm : IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
      u section5Disturbance 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isNormalFormTrajectory_iff ..).2 fun t _ ↦
    ⟨(hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv
        (by simp [scalarToEuclid_zero]),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, section5Kp_def])⟩
  have hyHat_obs : IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0
      yHat (fun _ ↦ 0) (fun _ ↦ 0) := isHighGainOutputObserver_iff.mpr fun t _ ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (10 * s)) (-10 * Real.sin (10 * t)) t := by
      simpa [mul_comm] using HasDerivAt.cos ((hasDerivAt_id t).const_mul (10 : ℝ))
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (10 * s)) (10 * Real.cos (10 * t)) t := by
      simpa [mul_comm] using HasDerivAt.sin ((hasDerivAt_id t).const_mul (10 : ℝ))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / ε)) (-(1 / ε) * Real.exp (-t / ε)) t := by
      simpa [neg_div, one_div, mul_comm] using ((hasDerivAt_id t).neg.div_const ε).exp
    have hd := ((hcos.fun_sub hexp).const_mul a).fun_add (hsin.const_mul b)
    refine hd.congr_deriv ?_
    simp only [yHat, u, a, b, D, section5Bbar₁_def, section5Kp_def, section5Disturbance_def,
      map_zero, PiLp.zero_apply, mul_zero, add_zero, zero_add, sub_zero]
    field_simp [hε.ne', hD_pos.ne']
    ring
  refine ⟨u, yHat, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, hnorm, hyHat_obs,
    by simp [yHat], rfl, fun htend ↦ ?_⟩
  let seq : ℕ → ℝ := fun k ↦ (Real.pi / 5) * (k : ℝ)
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos Real.pi_pos (by norm_num))
  have hsub_zero : Tendsto (fun k : ℕ ↦
      lumpedUncertainty section5Kp (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) (1 / 2)
        section5Disturbance (0 : EuclideanSpace ℝ (Fin 1)) 0 (seq k) +
      auxFilterVar ε (yHat (seq k)) 0 / section5Kp) atTop (𝓝 0) :=
    htend.comp hseq_top
  have hval : ∀ k : ℕ,
      lumpedUncertainty section5Kp (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) (1 / 2)
        section5Disturbance (0 : EuclideanSpace ℝ (Fin 1)) 0 (seq k) +
      auxFilterVar ε (yHat (seq k)) 0 / section5Kp =
      (20 * ε / D) * (1 - Real.exp (-seq k / ε)) := fun k ↦ by
    have harg : 10 * seq k = 0 + (k : ℝ) * (2 * Real.pi) := by dsimp only [seq]; ring
    have hsin_k : Real.sin (10 * seq k) = 0 := by
      rw [harg, Real.sin_periodic.nat_mul k 0, Real.sin_zero]
    have hcos_k : Real.cos (10 * seq k) = 1 := by
      rw [harg, Real.cos_periodic.nat_mul k 0, Real.cos_zero]
    simp only [lumpedUncertainty_apply, auxFilterVar_apply, section5Kp_def,
      section5Disturbance_def, yHat, a, b, map_zero, PiLp.zero_apply, mul_zero, add_zero,
      sub_zero, div_one, hsin_k, hcos_k]
    field_simp [hε.ne', hD_pos.ne']
    ring
  have hlim_pos : Tendsto (fun k : ℕ ↦ (20 * ε / D) * (1 - Real.exp (-seq k / ε)))
      atTop (𝓝 (20 * ε / D)) := by
    have hneg_top : Tendsto (fun k : ℕ ↦ -(seq k / ε)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hseq_top.atTop_div_const hε)
    have hexp_zero : Tendsto (fun k : ℕ ↦ Real.exp (-seq k / ε)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hneg_top).congr fun k ↦ by simp [neg_div]
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero).const_mul (20 * ε / D)
  have hsub_lim : Tendsto (fun k : ℕ ↦
      lumpedUncertainty section5Kp (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) (1 / 2)
        section5Disturbance (0 : EuclideanSpace ℝ (Fin 1)) 0 (seq k) +
      auxFilterVar ε (yHat (seq k)) 0 / section5Kp) atTop (𝓝 (20 * ε / D)) :=
    hlim_pos.congr fun k ↦ (hval k).symm
  have heq_zero : 20 * ε / D = 0 := tendsto_nhds_unique hsub_lim hsub_zero
  have hpos : 0 < 20 * ε / D := div_pos (by positivity) hD_pos
  linarith

/-- On the benchmark plant (`K = [3]`, `L = [3]`, `Abar₁ = [1]`), the derivative of
`s(t) = slidingVar K (ηHat t) (y t)` along `IsIdealReducedObserver` does not equal the expression
omitting the observer-injection term `-K L Abar₁ (η - ηHat)`. -/
theorem slidingVar_injection_counterexample :
    ∃ (u y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)) (s' : ℝ),
      IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η y ∧
      IsIdealReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp
        section5ObserverGain u (fun t ↦ lumpedUncertainty section5Kp
          (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Disturbance (η t) (y t) t) 0 Z ηHat y ∧
      HasDerivAt (fun t ↦ slidingVar section5StateFeedbackGain (ηHat t) (y t)) s' 0 ∧
      s' ≠ (matCLM section5Abar₁ (η 0)) 0 + section5Bbar₁ * y 0 +
        section5Kp * (u 0 + lumpedUncertainty section5Kp
          (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Disturbance (η 0) (y 0) 0) -
        (matCLM (section5StateFeedbackGain * section5A₀) (ηHat 0)) 0 -
        (matCLM (section5StateFeedbackGain * section5B₀) (scalarToEuclid (y 0))) 0 := by
  let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuclid (Real.exp t)
  let u : ℝ → ℝ := fun t ↦ -2 * Real.exp t - section5Disturbance t
  let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuclid (Real.exp t - Real.exp (-2 * t))
  have hnorm : IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
      u section5Disturbance 0 η (fun _ ↦ 0) := (isNormalFormTrajectory_iff ..).2 fun t _ ↦ ⟨
    (HasDerivAt.scalarToEuclid (Real.hasDerivAt_exp t)).congr_deriv (by
      refine PiLp.ext fun i ↦ ?_; fin_cases i
      simp only [η, matCLM_apply, Fin.sum_univ_one, section5A₀_apply, section5B₀_apply,
        scalarToEuclid_apply, PiLp.add_apply, one_mul, mul_zero, add_zero]),
    (hasDerivAt_const t 0).congr_deriv (by
      simp only [η, u, section5B₁_def, section5Kp_def, matCLM_apply, Fin.sum_univ_one,
        section5A₁_apply, scalarToEuclid_apply]; ring)⟩
  have hd2 : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hideal : IsIdealReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁
      section5Kp section5ObserverGain u (fun t ↦ lumpedUncertainty section5Kp
        (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Disturbance (η t) 0 t)
      0 Z Z (fun _ ↦ 0) := isIdealReducedObserver_iff.mpr fun t _ ↦ ⟨
    (HasDerivAt.scalarToEuclid ((Real.hasDerivAt_exp t).fun_sub (hd2 t))).congr_deriv (by
      refine PiLp.ext fun i ↦ ?_; fin_cases i
      simp only [Z, η, u, section5Bbar₁_def, section5Kp_def, lumpedUncertainty_apply,
        matCLM_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_one,
        section5A₀_apply, section5B₀_apply, section5Abar₁_apply, section5ObserverGain_apply,
        Matrix.of_apply, scalarToEuclid_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring),
    by simp⟩
  have hds : HasDerivAt (fun t ↦ slidingVar section5StateFeedbackGain (Z t) 0) (-9) 0 := by
    have hfun : (fun t ↦ slidingVar section5StateFeedbackGain (Z t) 0) =
        fun t ↦ -3 * (Real.exp t - Real.exp (-2 * t)) := funext fun t ↦ by
      simp only [Z, slidingVar_apply, matCLM_apply, Fin.sum_univ_one,
        section5StateFeedbackGain_apply, scalarToEuclid_apply]
      ring
    rw [hfun]
    exact (((Real.hasDerivAt_exp 0).fun_sub (hd2 0)).const_mul (-3 : ℝ)).congr_deriv
      (by norm_num)
  refine ⟨u, fun _ ↦ 0, η, Z, Z, -9, hnorm, hideal, hds, ?_⟩
  simp only [η, u, Z, section5Bbar₁_def, section5Kp_def, section5Disturbance_def,
    lumpedUncertainty_apply, matCLM_apply, Matrix.mul_apply, Fin.sum_univ_one,
    section5Abar₁_apply, section5StateFeedbackGain_apply, section5A₀_apply, section5B₀_apply,
    Matrix.of_apply, scalarToEuclid_apply, Real.exp_zero, mul_zero, Real.sin_zero, sub_self]
  norm_num

end ErrataOpenLoopWitnesses

/-! ### Closed-Loop Non-Vacuity Witness and Substituted-Observer Counterexample -/

section ClosedLoopBenchmarkWitnesses

/-- Joint closed-loop non-vacuity witness on the uncertain nonminimum-phase benchmark plant
(`A₀ = [1]`, `B₀ = [-1]`, `Abar₁ = [1]`, `Bbar₁ = 1`, `ΔA₁ = [1]`, `ΔB₁ = 1 / 2`, `k_p = 1`,
`d(t) = 2 sin(10 t)`, `K = [3]`, `L = [3]`, `c = 1`) from the non-equilibrium initial condition
`η(0) = [3]`, `y(0) = 3`, `yHat(0) = 3`, `Z(0) = [-9]` (`ηHat(0) = [0]`, `s(0) = 3 ≠ 0`):
Assumptions `(A1)`--`(A3)`, uniform Lipschitz regularity of `d`, and Hurwitz gain conditions hold
jointly, and there exists `ε₀ > 0` uniform over all initial states such that for every
`ε ∈ (0, ε₀)`, a global closed-loop Filippov trajectory exists, remains uniformly bounded, reaches
`s(t) = 0` in finite time, and satisfies `s(t) → 0`, `η(t) → 0`, `y(t) → 0`, `ηHat(t) → 0`, and
`δ(η(t), y(t), t) - d(t) → 0`. -/
theorem section5OutputFeedback_nonvacuity :
    IsNonminimumPhase section5A₀ ∧
    IsUniformlyBoundedFrom 0 section5Disturbance ∧
    (∃ L_d ≥ 0, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |section5Disturbance s - section5Disturbance t| ≤ L_d * |s - t|) ∧
    DifferentiableOn ℝ section5Disturbance (Ici 0) ∧
    IsUniformlyBoundedFrom 0 (deriv section5Disturbance) ∧
    IsCompactUncertaintySet section5UncertaintySet ∧
    Matrix.IsHurwitzStable (section5A₀ + section5B₀ * section5StateFeedbackGain) ∧
    Matrix.IsHurwitzStable (section5A₀ - section5ObserverGain * section5Abar₁) ∧
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        η 0 = scalarToEuclid 3 ∧ y 0 = 3 ∧ yHat 0 = 3 ∧ ηHat 0 = 0 ∧
        η 0 ≠ ηHat 0 ∧ slidingVar section5StateFeedbackGain (ηHat 0) (y 0) = 3 ∧
        IsOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain
          (Matrix.of fun _ _ ↦ 1) (1 / 2)
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp 1)
          section5Disturbance ε 0 yHat y η Z ηHat ∧
        (∃ M_xy ≥ 0, ∀ t ≥ 0, ‖η t‖ ≤ M_xy ∧ |y t| ≤ M_xy) ∧
        (∃ T_r ≥ 0, ∀ t ≥ T_r, slidingVar section5StateFeedbackGain (ηHat t) (y t) = 0) ∧
        Tendsto (fun t ↦ slidingVar section5StateFeedbackGain (ηHat t) (y t)) atTop (𝓝 0) ∧
        Tendsto η atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 0) ∧
        Tendsto ηHat atTop (𝓝 0) ∧
        Tendsto (fun t ↦ lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
          section5Disturbance (η t) (y t) t - section5Disturbance t) atTop (𝓝 0) := by
  obtain ⟨hnmp, hA2, hA3, _, _⟩ := section5Plant_satisfies_assumptions 0
  have hd_lip : ∃ L_d ≥ 0, ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |section5Disturbance s - section5Disturbance t| ≤ L_d * |s - t| := by
    refine ⟨20, by norm_num, fun s _ t _ ↦ ?_⟩
    rw [section5Disturbance_def, section5Disturbance_def, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Real.sin (10 * s) - Real.sin (10 * t)|
        ≤ 2 * |10 * s - 10 * t| := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _)
            (by norm_num)
      _ = 20 * |s - t| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; ring
  have hd_has : ∀ t : ℝ, HasDerivAt section5Disturbance (20 * Real.cos (10 * t)) t := fun t ↦ by
    have hfun : section5Disturbance = fun s ↦ 2 * Real.sin (10 * s) :=
      funext section5Disturbance_def
    rw [hfun]
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (10 * s)) (10 * Real.cos (10 * t)) t := by
      simpa [mul_comm] using HasDerivAt.sin ((hasDerivAt_id t).const_mul (10 : ℝ))
    exact (hsin.const_mul 2).congr_deriv (by ring)
  have hd_diff : DifferentiableOn ℝ section5Disturbance (Ici 0) := fun t _ ↦
    (hd_has t).differentiableAt.differentiableWithinAt
  have hd_deriv : IsUniformlyBoundedFrom 0 (deriv section5Disturbance) :=
    (isUniformlyBoundedFrom_iff ..).2 ⟨20, by norm_num, fun t _ ↦ by
      rw [(hd_has t).deriv, abs_mul, abs_of_pos (by norm_num)]
      calc 20 * |Real.cos (10 * t)| ≤ 20 * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
        _ = 20 := mul_one 20⟩
  have hHK : Matrix.IsHurwitzStable (section5A₀ + section5B₀ * section5StateFeedbackGain) := by
    simpa only [section5StateFeedbackGain_def] using section5StateFeedbackGain_isHurwitzStable
  have hHL : Matrix.IsHurwitzStable (section5A₀ - section5ObserverGain * section5Abar₁) := by
    simpa only [section5ObserverGain_def, section5Abar₁_def] using
      section5ObserverGain_isHurwitzStable
  have hkp : section5Kp ≠ 0 := by simp [section5Kp_def]
  obtain ⟨ε₀, hε₀, hstab⟩ := outputFeedback_stabilization hkp zero_lt_one hA2 hd_lip hA3 hHK hHL
  have hd_cont : Continuous section5Disturbance := by
    have hfun : section5Disturbance = fun s ↦ 2 * Real.sin (10 * s) :=
      funext section5Disturbance_def
    rw [hfun]; fun_prop
  refine ⟨hnmp, hA2, hd_lip, hd_diff, hd_deriv, hA3, hHK, hHL, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨yHat, y, η, Z, ηHat, hη0, hy0, hyHat0, hZ0, hsol⟩ :=
    exists_isOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
      section5Kp section5ObserverGain section5StateFeedbackGain
      (Matrix.of fun _ _ ↦ 1) (1 / 2) 1 ε 0 hkp zero_le_one hε.1
      (fun _ _ ↦ hd_cont.aestronglyMeasurable) hA2
      (scalarToEuclid 3) 3 3 (scalarToEuclid (-9))
  have hηHat0 : ηHat 0 = 0 := by
    rw [(isOutputFeedbackFilippovSol_iff.mp hsol).1 0 le_rfl, hZ0, hy0]
    refine PiLp.ext fun i ↦ ?_; fin_cases i
    simp [matCLM_apply, section5ObserverGain_apply, scalarToEuclid_apply]; norm_num
  have hne0 : η 0 ≠ ηHat 0 := by
    rw [hη0, hηHat0]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [scalarToEuclid_apply] at h0
  have hs0 : slidingVar section5StateFeedbackGain (ηHat 0) (y 0) = 3 := by
    rw [hy0, hηHat0, slidingVar_apply, map_zero, PiLp.zero_apply, sub_zero]
  have hmem_Ω : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ), (1 / 2 : ℝ)) ∈ section5UncertaintySet := by
    simp [section5UncertaintySet_def]
  obtain ⟨hbdd, hreach, hs_z, hη_z, hy_z, hηHat_z, hδ_z⟩ :=
    hstab ε hε _ _ hmem_Ω yHat y η Z ηHat hsol
  exact ⟨yHat, y, η, Z, ηHat, hη0, hy0, hyHat0, hηHat0, hne0, hs0, hsol,
    hbdd, hreach, hs_z, hη_z, hy_z, hηHat_z, hδ_z⟩

private abbrev SubJoint :=
  (EuclideanSpace ℝ (Fin 1) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin 1))

private noncomputable def subModeCLM (r : ℝ) : SubJoint →L[ℝ] ℝ :=
  let pEta : SubJoint →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
          (ℝ × EuclideanSpace ℝ (Fin 1))))
  let pY : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pYHat : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pZ : SubJoint →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
          (ℝ × EuclideanSpace ℝ (Fin 1))))
  (pEta - (pZ + pY.smulRight 3)) - (pYHat - pY).smulRight (2 + r)

private noncomputable def subOutputDiffCLM : SubJoint →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  let pY : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pYHat : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  scalarToEuclidCLM.comp (pYHat - pY)

private lemma neg_inv_eps_isHurwitzStable {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsHurwitzStable (Matrix.of fun (_ _ : Fin 1) ↦ -(1 / ε)) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  have hrow := congrFun hmv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] at hrow
  have hz : z = ((-(1 / ε) : ℝ) : ℂ) := by
    push_cast; exact mul_right_cancel₀ hv0 (by simpa [one_div] using hrow.symm)
  rw [hz, Complex.ofReal_re]
  exact neg_lt_zero.mpr (one_div_pos.mpr hε)

/-- Closed-loop counterexample refuting global stabilization under the substituted reduced-order
state observer (`IsSubstitutedOutputFeedbackFilippovSol`): on the nominal nonminimum-phase
benchmark plant (`A₀ = [1]`, `B₀ = [-1]`, `Abar₁ = [1]`, `Bbar₁ = 1`, `ΔA₁ = 0`, `ΔB₁ = 0`,
`k_p = 1`, `d = 0`, `K = [3]`, `L = [3]`) starting from `η(0) = [3]`, `y(0) = 3`, `yHat(0) = 3`,
`Z(0) = [-9]` (`ηHat(0) = [0]`), for **every** `ε > 0` and **every** `c > 0`:
1. A global closed-loop Filippov trajectory of `IsSubstitutedOutputFeedbackFilippovSol` exists; and
2. **Every** closed-loop Filippov trajectory of `IsSubstitutedOutputFeedbackFilippovSol` from that
   initial state fails `s(t) → 0 ∧ η(t) → 0 ∧ y(t) → 0`. -/
theorem substitutedObserver_closedLoop_counterexample :
    ∀ ε > (0 : ℝ), ∀ c > (0 : ℝ),
      (∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        η 0 = scalarToEuclid 3 ∧ y 0 = 3 ∧ yHat 0 = 3 ∧ Z 0 = scalarToEuclid (-9) ∧
        IsSubstitutedOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain 0 0
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c)
          (fun _ ↦ 0) ε 0 yHat y η Z ηHat) ∧
      (∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        η 0 = scalarToEuclid 3 → y 0 = 3 → yHat 0 = 3 → Z 0 = scalarToEuclid (-9) →
        IsSubstitutedOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain 0 0
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c)
          (fun _ ↦ 0) ε 0 yHat y η Z ηHat →
        ¬ (Tendsto (fun t ↦ slidingVar section5StateFeedbackGain (ηHat t) (y t)) atTop (𝓝 0) ∧
            Tendsto η atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0))) := by
  intro ε hε c hc
  have hzero_bdd : IsUniformlyBoundedFrom 0 (fun _ : ℝ ↦ (0 : ℝ)) :=
    (isUniformlyBoundedFrom_iff ..).2 ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  refine ⟨exists_isSubstitutedOutputFeedbackFilippovSol
      section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp section5ObserverGain
      section5StateFeedbackGain 0 0 c ε 0 (by simp [section5Kp_def]) hc.le hε
      (fun _ _ ↦ aestronglyMeasurable_const) hzero_bdd
      (scalarToEuclid 3) 3 3 (scalarToEuclid (-9)), ?_⟩
  intro yHat y η Z ηHat hη0 hy0 hyHat0 hZ0 hsol ⟨hs_z, hη_z, hy_z⟩
  obtain ⟨hηHat_eq, hinc⟩ := isSubstitutedOutputFeedbackFilippovSol_iff.mp hsol
  let disc : ℝ := (2 * ε + 1) ^ 2 + 4 * ε
  have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
  let r : ℝ := (-(2 * ε + 1) + Real.sqrt disc) / (2 * ε)
  have hr_pos : 0 < r := by
    have hlt : 2 * ε + 1 < Real.sqrt disc := by
      rw [Real.lt_sqrt (by positivity)]; dsimp only [disc]; linarith
    dsimp only [r]; exact div_pos (by linarith) (by positivity)
  have hr_sq : ε * r ^ 2 + (2 * ε + 1) * r - 1 = 0 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
    have h2ε : (2 * ε) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    dsimp only [r]; field_simp [h2ε]; dsimp only [disc] at hsq; linear_combination hsq
  let γ : ℝ → SubJoint := fun t ↦ ((η t, y t), (yHat t, Z t))
  let φ : ℝ → ℝ := fun t ↦ subModeCLM r (γ t)
  have hφ_apply : ∀ p : SubJoint,
      subModeCLM r p = (p.1.1 0 - (p.2.2 0 + 3 * p.1.2)) - (2 + r) * (p.2.1 - p.1.2) :=
    fun p ↦ by
      dsimp only [subModeCLM]
      simp only [sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, smul_eq_mul]
      ring
  have hφ0 : φ 0 = 3 := by
    dsimp only [φ, γ]
    rw [hφ_apply, hη0, hy0, hyHat0, hZ0]
    simp [scalarToEuclid_apply]; ring
  have hφ_lb : ∀ t ≥ 0, 3 * Real.exp (r * t) ≤ φ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [mul_zero, Real.exp_zero, mul_one, hφ0]
    · obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 t ht_pos
      let P : SubJoint →L[ℝ] ℝ := -subModeCLM r
      have hvP : IntervalIntegrable (fun s ↦ P (v s)) volume 0 t :=
        ⟨P.integrable_comp hv_int.1, P.integrable_comp hv_int.2⟩
      have hrepP : ∀ s ∈ Icc 0 t, (-φ) s = (-φ) 0 + ∫ q in (0 : ℝ)..s, P (v q) := fun s hs ↦ by
        have hsub : uIcc 0 s ⊆ uIcc 0 t :=
          uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
        have h1 := congrArg P (hrep s hs)
        change (-φ) s = P (γ 0 + ∫ q in (0 : ℝ)..s, v q) at h1
        rw [h1, map_add, P.intervalIntegral_comp_comm (hv_int.mono_set hsub)]
        rfl
      have hf_ac : ODE.IsAbsolutelyContinuousOn (-φ) 0 t := ⟨fun s ↦ P (v s), hvP, hrepP⟩
      have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht_pos.le hvP hrepP
      have hae_le : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv (-φ) s ≤ -(-r) * (-φ) s := by
        filter_upwards [hae_d, hae] with s hds hmem
        rcases hmem with ⟨u, _, hveq⟩
        rw [hds.deriv]
        simp only [P, φ, neg_apply, Pi.neg_apply, neg_neg]
        rw [hveq, hφ_apply, hφ_apply]
        simp only [section5Bbar₁_def, section5Kp_def, auxFilterVar_apply, matCLM_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.zero_apply, Fin.sum_univ_one, section5A₀_apply, section5B₀_apply,
          section5Abar₁_apply, section5ObserverGain_apply, scalarToEuclid_apply,
          PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
        have hident : -((1 * (η s) 0 + -1 * y s -
              ((1 - 3 * 1) * ((Z s) 0 + 3 * y s) + (-1 - 1 * 3) * y s -
                3 * (1 * u - (yHat s - y s) / ε) +
                3 * ((1 + 0) * (η s) 0 + (1 + 0) * y s + 1 * (u + 0)))) -
              (2 + r) * ((1 * ((Z s) 0 + 3 * y s) + 1 * y s + 1 * u - (yHat s - y s) / ε) -
                ((1 + 0) * (η s) 0 + (1 + 0) * y s + 1 * (u + 0)))) =
            r * -(((η s) 0 - ((Z s) 0 + 3 * y s)) - (2 + r) * (yHat s - y s)) := by
          field_simp [hε.ne']
          linear_combination -(yHat s - y s) * hr_sq
        exact hident.le
      have hgron := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le
        (ρ := -r) ht_pos.le hf_ac hae_le
      simp only [Pi.neg_apply, neg_neg, sub_zero, hφ0] at hgron
      linarith
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop 0] with t ht; exact hφ_lb t ht)
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr_pos)).const_mul_atTop
        (by norm_num))
  have hη0_z : Tendsto (fun t ↦ (η t) 0) atTop (𝓝 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp hη_z
  have hηHat0_z : Tendsto (fun t ↦ (ηHat t) 0) atTop (𝓝 0) := by
    have hlin := (hy_z.sub hs_z).div_const (3 : ℝ)
    rw [sub_zero, zero_div] at hlin
    refine hlin.congr fun t ↦ ?_
    simp only [slidingVar_apply, matCLM_apply, Fin.sum_univ_one, section5StateFeedbackGain_apply]
    ring
  have he_z : Tendsto (fun t ↦ (ηHat t) 0 - (η t) 0) atTop (𝓝 0) := by
    simpa only [sub_zero] using hηHat0_z.sub hη0_z
  have hw_lin : ODE.IsLinearCaratheodorySolFrom
      (matCLM (Matrix.of fun (_ _ : Fin 1) ↦ -(1 / ε)))
      (fun t ↦ scalarToEuclid ((ηHat t) 0 - (η t) 0)) 0
      (fun t ↦ subOutputDiffCLM (γ t)) := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    have hη_c : ContinuousOn (fun t ↦ (η t) 0) (Ici 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
        (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
          (ContinuousLinearMap.fst ℝ _ _)).continuous.comp_continuousOn hinc.1)
    have hy_c : ContinuousOn y (Ici 0) :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
        (ContinuousLinearMap.fst ℝ _ _)).continuous.comp_continuousOn hinc.1
    have hZ_c : ContinuousOn (fun t ↦ (Z t) 0) (Ici 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
        (((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ _ _)).continuous.comp_continuousOn hinc.1)
    have hηHat_c : ContinuousOn (fun t ↦ (ηHat t) 0) (Ici 0) :=
      (hZ_c.add ((continuousOn_const (c := (3 : ℝ))).mul hy_c)).congr fun t ht ↦ by
        rw [hηHat_eq t ht]; simp [matCLM_apply, section5ObserverGain_apply, scalarToEuclid_apply]
    have hsc_c : Continuous (scalarToEuclid : ℝ → EuclideanSpace ℝ (Fin 1)) :=
      continuous_scalarToEuclid
    have hg_c : ContinuousOn (fun t ↦ scalarToEuclid ((ηHat t) 0 - (η t) 0)) (Ici 0) :=
      hsc_c.comp_continuousOn (hηHat_c.sub hη_c)
    refine ⟨subOutputDiffCLM.continuous.comp_continuousOn hinc.1, fun T hT ↦ ?_⟩
    refine ⟨(hg_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le, fun t ht ↦ ?_⟩
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T hT
    have hsub : uIcc 0 t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)
    have h1 := congrArg subOutputDiffCLM (hrep t ht)
    change subOutputDiffCLM (γ t) = subOutputDiffCLM (γ 0 + ∫ s in (0 : ℝ)..t, v s) at h1
    rw [h1, map_add, ← subOutputDiffCLM.intervalIntegral_comp_comm (hv_int.mono_set hsub)]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_icc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)] with s hs hsmem
    have hmem : s ∈ Icc 0 t := Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem)
    rcases hs hmem with ⟨u, _, hveq⟩
    have hηHat_s := hηHat_eq s hmem.1
    rw [hveq]
    refine PiLp.ext fun i ↦ ?_; fin_cases i
    dsimp only [subOutputDiffCLM, γ]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, scalarToEuclidCLM_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hηHat_s, section5Bbar₁_def,
      section5Kp_def, matCLM_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply,
      Fin.sum_univ_one, section5Abar₁_apply, scalarToEuclid_apply, PiLp.add_apply]
    ring
  have hCLM_w : (matCLM (Matrix.of fun (_ _ : Fin 1) ↦ -(1 / ε))).IsHurwitzStable := by
    rw [matCLM_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr (neg_inv_eps_isHurwitzStable hε)
  have hsc_c : Continuous (scalarToEuclid : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    continuous_scalarToEuclid
  have hg_z : Tendsto (fun t ↦ scalarToEuclid ((ηHat t) 0 - (η t) 0)) atTop (𝓝 0) := by
    have hc0 := hsc_c.tendsto 0
    rw [scalarToEuclid_zero] at hc0
    exact hc0.comp he_z
  have hw_vec_z := ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero
    hCLM_w hw_lin hg_z
  have hw_z : Tendsto (fun t ↦ yHat t - y t) atTop (𝓝 0) := by
    have hp0 := ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp hw_vec_z
    simpa only [Function.comp_def, PiLp.zero_apply, subOutputDiffCLM,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', scalarToEuclidCLM_apply, scalarToEuclid_apply] using hp0
  have hφ_z : Tendsto φ atTop (𝓝 0) := by
    have hcomb := (hη0_z.sub hηHat0_z).sub (hw_z.const_mul (2 + r))
    rw [sub_self, mul_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    dsimp only [φ, γ]
    rw [hφ_apply]
    have hηHat_t := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hηHat_eq t ht)
    simp only [PiLp.add_apply, matCLM_apply, Fin.sum_univ_one, section5ObserverGain_apply,
      scalarToEuclid_apply] at hηHat_t
    rw [hηHat_t]
  exact not_tendsto_nhds_of_tendsto_atTop hφ_top 0 hφ_z

/-- Fixed-`ε` Lyapunov-stability and equilibrium counterexample: on the Section 5 uncertain
nonminimum-phase benchmark plant (`A₀ = [1]`, `B₀ = [-1]`, `Abar₁ = [1]`, `Bbar₁ = 1`,
`ΔA₁ = [1]`, `ΔB₁ = 1 / 2`, `k_p = 1`, `K = [3]`, `L = [3]`) with constant smooth uniformly
bounded (`|d(t)| ≤ 2`) and uniformly Lipschitz (`L_d = 0`) disturbance `d(t) = 2`, for **every**
`ε > 0` and **every** `c ∈ (0, 2)`:
1. A global closed-loop trajectory of `IsOutputFeedbackFilippovSol` exists from the peaking-free
   zero initial state `η(0) = 0`, `y(0) = 0`, `yHat(0) = 0`, `Z(0) = 0` (`ηHat(0) = 0`); and
2. There exists `r > 0` (independent of the trajectory) such that along **every** global
   closed-loop trajectory from `(0, 0, 0, 0)`, there exists `t > 0` with `r ≤ |y t|`, so
   `(η, y) = (0, 0)` is neither an equilibrium nor fixed-`ε` Lyapunov stable. -/
theorem fixed_eps_lyapunov_stability_counterexample :
    ∀ ε > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) 2,
      (∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
        η 0 = 0 ∧ y 0 = 0 ∧ yHat 0 = 0 ∧ Z 0 = 0 ∧
        IsOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
          section5Kp section5ObserverGain section5StateFeedbackGain
          (Matrix.of fun _ _ ↦ 1) (1 / 2)
          (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5StateFeedbackGain section5Kp c)
          (fun _ ↦ 2) ε 0 yHat y η Z ηHat) ∧
      (∃ r > (0 : ℝ),
        ∀ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
          η 0 = 0 → y 0 = 0 → yHat 0 = 0 → Z 0 = 0 →
          IsOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
            section5Kp section5ObserverGain section5StateFeedbackGain
            (Matrix.of fun _ _ ↦ 1) (1 / 2)
            (canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
              section5StateFeedbackGain section5Kp c)
            (fun _ ↦ 2) ε 0 yHat y η Z ηHat →
          ∃ t > (0 : ℝ), r ≤ |y t|) := by
  intro ε hε c ⟨hc_pos, hc_lt2⟩
  have htwo_bdd : IsUniformlyBoundedFrom 0 (fun _ : ℝ ↦ (2 : ℝ)) :=
    (isUniformlyBoundedFrom_iff ..).2 ⟨2, by norm_num, fun _ _ ↦ by norm_num⟩
  refine ⟨exists_isOutputFeedbackFilippovSol section5A₀ section5B₀ section5Abar₁ section5Bbar₁
      section5Kp section5ObserverGain section5StateFeedbackGain
      (Matrix.of fun _ _ ↦ 1) (1 / 2) c ε 0 (by simp [section5Kp_def]) hc_pos.le hε
      (fun _ _ ↦ aestronglyMeasurable_const) htwo_bdd 0 0 0 0, ?_⟩
  let T₁ : ℝ := min (ε * Real.log (4 / (c + 2))) (1 / 2)
  have hlog_pos : 0 < Real.log (4 / (c + 2)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hT₁_pos : 0 < T₁ := lt_min (mul_pos hε hlog_pos) (by norm_num)
  let r : ℝ := min ((2 - c) / 52) (((2 - c) / 8) * T₁)
  have hr_pos : 0 < r := lt_min (by linarith) (mul_pos (by linarith) hT₁_pos)
  refine ⟨r, hr_pos, fun yHat y η Z ηHat hη0 hy0 hyHat0 hZ0 hsol ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hy_lt : ∀ t ∈ Icc 0 T₁, |y t| ≤ r := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hy0, abs_zero]; exact hr_pos.le
    · exact (hno t ht_pos).le
  have hHL : Matrix.IsHurwitzStable (section5A₀ - section5ObserverGain * section5Abar₁) := by
    simpa only [section5ObserverGain_def, section5Abar₁_def] using
      section5ObserverGain_isHurwitzStable
  obtain ⟨K_e, α_e, _, _, herr_bd, _⟩ :=
    hsol.exists_exp_decay_observer (by simp [section5Kp_def]) hHL
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  have hηHat0 : ηHat 0 = 0 := by
    rw [hηHat_eq 0 le_rfl, hZ0, hy0, scalarToEuclid_zero, map_zero, add_zero]
  have hηHat_eq_η : ∀ t ≥ (0 : ℝ), ηHat t = η t := fun t ht ↦ by
    have hbd := herr_bd t ht
    simp only [hη0, hηHat0, sub_zero, norm_zero, mul_zero] at hbd
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hbd)).symm
  let pEta : SubJoint →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pY : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pYHat : SubJoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
        (ℝ × EuclideanSpace ℝ (Fin 1)))
  let pL : SubJoint →L[ℝ] ℝ := (pYHat - pY).smulRight (1 / ε)
  let pEta0 : SubJoint →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp pEta
  obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T₁ hT₁_pos
  have hη0_cont : ContinuousOn (fun t ↦ (η t) 0) (Icc 0 T₁) :=
    (pEta0.continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self
  have hη0_int : ∀ s ∈ Icc 0 T₁,
      |(η s) 0| ≤ r * T₁ + ∫ τ in (0 : ℝ)..s, 1 * |(η τ) 0| := fun s hs ↦ by
    have hsub : uIcc 0 s ⊆ uIcc 0 T₁ :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
    have h1 := congrArg pEta0 (hrep s hs)
    have hrep_η : (η s) 0 = ∫ τ in (0 : ℝ)..s, (v τ).1.1 0 := by
      rw [map_add, ← pEta0.intervalIntegral_comp_comm (hv_int.mono_set hsub)] at h1
      simpa [pEta0, pEta, hη0] using h1
    have hsub_icc : Icc 0 s ⊆ Icc 0 T₁ := Icc_subset_Icc_right hs.2
    have hcongr : ∫ τ in (0 : ℝ)..s, (v τ).1.1 0 = ∫ τ in (0 : ℝ)..s, ((η τ) 0 - y τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)] with τ hτ hmem
      have hmem' : τ ∈ Icc 0 s := Ioc_subset_Icc_self (uIoc_of_le hs.1 ▸ hmem)
      rcases hτ hmem' with ⟨u, _, hveq⟩
      rw [hveq]
      simp [matCLM_apply, section5A₀_apply, section5B₀_apply, scalarToEuclid_apply]; ring
    rw [hrep_η, hcongr]
    have h_int_sub : IntervalIntegrable (fun τ ↦ (η τ) 0 - y τ) volume 0 s :=
      ((hη0_cont.mono (Icc_subset_Icc_right hs.2)).sub
        ((pY.continuous.comp_continuousOn hinc.1).mono
          ((Icc_subset_Icc_right hs.2).trans Icc_subset_Ici_self))).intervalIntegrable_of_Icc hs.1
    have h_int_rhs : IntervalIntegrable (fun τ ↦ |(η τ) 0| + r) volume 0 s :=
      ((hη0_cont.abs.mono (Icc_subset_Icc_right hs.2)).add
        continuousOn_const).intervalIntegrable_of_Icc hs.1
    calc |(∫ τ in (0 : ℝ)..s, ((η τ) 0 - y τ))|
        ≤ ∫ τ in (0 : ℝ)..s, |(η τ) 0 - y τ| :=
            intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ τ in (0 : ℝ)..s, (|(η τ) 0| + r) := by
            refine intervalIntegral.integral_mono_on hs.1 h_int_sub.abs h_int_rhs fun τ hτ ↦ ?_
            calc |(η τ) 0 - y τ| ≤ |(η τ) 0| + |y τ| := abs_sub _ _
              _ ≤ |(η τ) 0| + r :=
                  add_le_add le_rfl (hy_lt τ ⟨hτ.1, hτ.2.trans hs.2⟩)
      _ = (∫ τ in (0 : ℝ)..s, |(η τ) 0|) + r * (s - 0) := by
            rw [intervalIntegral.integral_add
              ((hη0_cont.abs.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
              continuousOn_const.intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul,
              mul_comm]
      _ ≤ r * T₁ + ∫ τ in (0 : ℝ)..s, 1 * |(η τ) 0| := by
            have hsr : r * (s - 0) ≤ r * T₁ :=
              mul_le_mul_of_nonneg_left (by linarith [hs.2]) hr_pos.le
            simp only [one_mul]; linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hη0_cont.abs
    (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc
    (Eventually.of_forall fun _ ↦ zero_le_one) hη0_int
  have hη0_le : ∀ t ∈ Icc 0 T₁, |(η t) 0| ≤ r := fun t ht ↦ by
    have h1 := hgron t ht
    have hint_t : (∫ s in (0 : ℝ)..t, (1 : ℝ)) = t := by simp
    rw [hint_t] at h1
    have hT₁_half : T₁ ≤ 1 / 2 := min_le_right _ _
    have hexp_half : Real.exp t ≤ 2 := by
      have h_le_e : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (ht.2.trans hT₁_half)
      have hexp_inv : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hexp_mul : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc |(η t) 0| ≤ (r * T₁) * Real.exp t := h1
      _ ≤ (r * (1 / 2)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT₁_half hr_pos.le) hexp_half
            (Real.exp_pos _).le (by positivity)
      _ = r := by ring
  let l : ℝ → ℝ := fun t ↦ auxFilterVar ε (yHat t) (y t)
  have hl_int : ∀ t ∈ Icc 0 T₁,
      l t = -Real.exp (-t / ε) *
        ∫ s in (0 : ℝ)..t, Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε) := fun t ht ↦ by
    have hl_cont : ContinuousOn l (Icc 0 T₁) := by
      refine (pL.continuous.comp_continuousOn hinc.1).mono Icc_subset_Ici_self |>.congr
        fun s _ ↦ ?_
      simp [l, pL, pYHat, pY, auxFilterVar_apply, div_eq_mul_inv, mul_comm]
    have hvL : IntervalIntegrable (fun s ↦ pL (v s)) volume 0 t :=
      ⟨pL.integrable_comp (hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc_of_le ht.1 ht.2))).1,
       pL.integrable_comp (hv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc_of_le ht.1 ht.2))).2⟩
    have hrepL : ∀ s ∈ Icc 0 t, l s = l 0 + ∫ τ in (0 : ℝ)..s, pL (v τ) := fun s hs ↦ by
      have hsub : uIcc 0 s ⊆ uIcc 0 T₁ :=
        uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 (hs.2.trans ht.2))
      have h1 := congrArg pL (hrep s ⟨hs.1, hs.2.trans ht.2⟩)
      have hl_eq : ∀ q, pL ((η q, y q), (yHat q, Z q)) = l q := fun q ↦ by
        simp [l, pL, pYHat, pY, auxFilterVar_apply, div_eq_mul_inv, mul_comm]
      rw [map_add, ← pL.intervalIntegral_comp_comm (hv_int.mono_set hsub)] at h1
      dsimp only at h1
      rw [hl_eq s, hl_eq 0] at h1
      exact h1
    have hl_ac : ODE.IsAbsolutelyContinuousOn l 0 t := ⟨fun s ↦ pL (v s), hvL, hrepL⟩
    have hl_ae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht.1 hvL hrepL
    let g : ℝ → ℝ := fun s ↦ -((2 + (η s) 0 + (1 / 2) * y s) / ε)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((continuousOn_const.add (hη0_cont.mono (Icc_subset_Icc_right ht.2))).add
        (continuousOn_const.mul ((pY.continuous.comp_continuousOn hinc.1).mono
          ((Icc_subset_Icc_right ht.2).trans Icc_subset_Ici_self)))).div_const ε |>.neg
    have hsub_icc : Icc 0 t ⊆ Icc 0 T₁ := Icc_subset_Icc_right ht.2
    have hl_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt l (g s - l s / ε) s := by
      filter_upwards [hl_ae_d, ae_restrict_of_ae_restrict_of_subset hsub_icc hae,
        ae_restrict_mem measurableSet_Icc] with s hds hmem hsmem
      rcases hmem with ⟨u, _, hveq⟩
      have hηH_s : (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) 0 = (η s) 0 := by
        rw [← hηHat_eq s hsmem.1]
        exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) (hηHat_eq_η s hsmem.1)
      refine hds.congr_deriv ?_
      rw [hveq]
      dsimp only [pL, pYHat, pY, g, l]
      simp only [ContinuousLinearMap.smulRight_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, auxFilterVar_apply, matCLM_apply,
        Matrix.add_apply, Fin.sum_univ_one, section5Abar₁_apply, section5Bbar₁_def,
        section5Kp_def, Matrix.of_apply, hηH_s]
      field_simp [hε.ne']
      ring
    let exp_f : ℝ → ℝ := fun s ↦ Real.exp (s / ε)
    have hl_ac_int : AbsolutelyContinuousOnInterval l 0 t :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hvL)).mpr hrepL).1
    have hexp_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.exp (s / ε)) (uIcc 0 t) :=
      (Real.contDiff_exp.comp (contDiff_id.div_const ε)).contDiffOn
    have hexp_ac : AbsolutelyContinuousOnInterval exp_f 0 t :=
      hexp_cd.absolutelyContinuousOnInterval
    have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ exp_f s * l s) 0 t :=
      hexp_ac.mul hl_ac_int
    have hprod_int : IntegrableOn (fun s ↦ exp_f s * g s) (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_id.div_const ε)).continuousOn.mul
        hg_cont).integrableOn_Icc
    have hprod_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        HasDerivAt (fun s ↦ exp_f s * l s) (exp_f s * g s) s := by
      filter_upwards [hl_ae] with s hs
      have hexp_d : HasDerivAt exp_f (exp_f s / ε) s :=
        (((hasDerivAt_id s).div_const ε).exp).congr_deriv (by simp [exp_f, div_eq_mul_inv])
      refine (hexp_d.mul hs).congr_deriv ?_
      ring
    have hfund := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht.1 hprod_int).mp ⟨hprod_ac, hprod_ae⟩ t ⟨ht.1, le_rfl⟩
    have hl0 : l 0 = 0 := by simp [l, auxFilterVar_apply, hyHat0, hy0]
    rw [hl0, mul_zero, zero_add] at hfund
    have hl_eq : l t = Real.exp (-t / ε) * ∫ s in (0 : ℝ)..t, exp_f s * g s := by
      have hmul := congrArg (fun x ↦ Real.exp (-t / ε) * x) hfund
      dsimp only [exp_f] at hmul ⊢
      rw [← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      simpa only [neg_div] using hmul
    rw [hl_eq]
    have hneg_int : ∫ s in (0 : ℝ)..t, exp_f s * g s =
        -∫ s in (0 : ℝ)..t, Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [exp_f, g]; ring
    rw [hneg_int]; ring
  have hl_le : ∀ t ∈ Icc 0 T₁, |l t| ≤ (2 - c) / 2 + (3 / 2) * r := fun t ht ↦ by
    rw [hl_int t ht, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    let F : ℝ → ℝ := fun s ↦ Real.exp (s / ε) * ((2 + (3 / 2) * r) / ε)
    have hF_cont : Continuous F :=
      (Real.continuous_exp.comp (continuous_id.div_const ε)).mul continuous_const
    have hf_cont : ContinuousOn
        (fun s ↦ Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε)) (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_id.div_const ε)).continuousOn).mul
        (((continuousOn_const.add (hη0_cont.mono (Icc_subset_Icc_right ht.2))).add
          (continuousOn_const.mul ((pY.continuous.comp_continuousOn hinc.1).mono
            (Icc_subset_Icc_right ht.2 |>.trans Icc_subset_Ici_self)))).div_const ε)
    have hF_val : ∫ s in (0 : ℝ)..t, F s = (2 + (3 / 2) * r) * (Real.exp (t / ε) - 1) := by
      have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q ↦ (2 + (3 / 2) * r) * Real.exp (q / ε))
          (F s) s := fun s _ ↦ by
        have hd := (((hasDerivAt_id s).div_const ε).exp).const_mul (2 + (3 / 2) * r)
        exact hd.congr_deriv (by dsimp only [F, id_eq]; field_simp [hε.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hF_cont.continuousOn.intervalIntegrable_of_Icc ht.1), zero_div, Real.exp_zero]
      ring
    have habs_int :
        |∫ s in (0 : ℝ)..t, Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε)| ≤
          ∫ s in (0 : ℝ)..t, F s := by
      calc |∫ s in (0 : ℝ)..t, Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε)|
          ≤ ∫ s in (0 : ℝ)..t, |Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε)| :=
              intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, F s := by
              refine intervalIntegral.integral_mono_on ht.1
                (hf_cont.abs.intervalIntegrable_of_Icc ht.1)
                (hF_cont.continuousOn.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
              rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hε]
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right ?_ hε.le) (Real.exp_pos _).le
              have hη_s := hη0_le s ⟨hs.1, hs.2.trans ht.2⟩
              have hy_s := hy_lt s ⟨hs.1, hs.2.trans ht.2⟩
              have hle1 : |2 + (η s) 0 + (1 / 2) * y s| ≤
                  |2 + (η s) 0| + |(1 / 2) * y s| := abs_add_le _ _
              have hle2 : |2 + (η s) 0| ≤ 2 + |(η s) 0| := by
                simpa using abs_add_le (2 : ℝ) ((η s) 0)
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hle1
              linarith
    have hexp_lb : (c + 2) / 4 ≤ Real.exp (-t / ε) := by
      have hT₁_log : T₁ ≤ ε * Real.log (4 / (c + 2)) := min_le_left _ _
      have ht_div : -Real.log (4 / (c + 2)) ≤ -t / ε := by
        have h1 : t ≤ ε * Real.log (4 / (c + 2)) := ht.2.trans hT₁_log
        have h2 : t / ε ≤ Real.log (4 / (c + 2)) := (div_le_iff₀' hε).mpr h1
        linarith [neg_div ε t]
      calc (c + 2) / 4 = (4 / (c + 2))⁻¹ := by field_simp
        _ = Real.exp (-Real.log (4 / (c + 2))) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) (by linarith))]
        _ ≤ Real.exp (-t / ε) := Real.exp_le_exp.mpr ht_div
    have hprod_eq : Real.exp (-t / ε) * ((2 + (3 / 2) * r) * (Real.exp (t / ε) - 1)) =
        (2 + (3 / 2) * r) * (1 - Real.exp (-t / ε)) := by
      have hmul : Real.exp (-t / ε) * Real.exp (t / ε) = 1 := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
      linear_combination (2 + (3 / 2) * r) * hmul
    calc Real.exp (-t / ε) *
          |∫ s in (0 : ℝ)..t, Real.exp (s / ε) * ((2 + (η s) 0 + (1 / 2) * y s) / ε)|
        ≤ Real.exp (-t / ε) * ∫ s in (0 : ℝ)..t, F s :=
            mul_le_mul_of_nonneg_left habs_int (Real.exp_pos _).le
      _ = (2 + (3 / 2) * r) * (1 - Real.exp (-t / ε)) := by rw [hF_val, hprod_eq]
      _ ≤ 2 * (1 - Real.exp (-t / ε)) + (3 / 2) * r * 1 := by
            have h1e : 1 - Real.exp (-t / ε) ≤ 1 := by linarith [Real.exp_pos (-t / ε)]
            have h0e : 0 ≤ 1 - Real.exp (-t / ε) := by
              have hle : Real.exp (-t / ε) ≤ 1 := Real.exp_le_one_iff.mpr
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1) hε.le)
              linarith
            nlinarith
      _ ≤ 2 * (1 - (c + 2) / 4) + (3 / 2) * r := by linarith
      _ = (2 - c) / 2 + (3 / 2) * r := by ring
  have hy_T₁ : ((2 - c) / 4) * T₁ ≤ y T₁ := by
    have h1 := congrArg pY (hrep T₁ ⟨hT₁_pos.le, le_rfl⟩)
    have hrep_y : y T₁ = ∫ s in (0 : ℝ)..T₁, (v s).1.2 := by
      rw [map_add, ← pY.intervalIntegral_comp_comm hv_int] at h1
      simpa [pY, hy0] using h1
    have h_op1x1 : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ), ‖M‖ = |M 0 0| := fun M ↦ by
      rw [← opNorm_matCLM]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun w ↦ ?_) ?_
      · rw [← abs_euclidScalar_eq_norm (matCLM M w), euclidScalar_def, matCLM_apply,
          Fin.sum_univ_one, abs_mul, ← euclidScalar_def w, abs_euclidScalar_eq_norm]
      · have h_lb := (matCLM M).le_opNorm (scalarToEuclid 1)
        rw [norm_scalarToEuclid, abs_one, mul_one, ← abs_euclidScalar_eq_norm,
          euclidScalar_def, matCLM_apply, Fin.sum_univ_one, scalarToEuclid_apply, mul_one] at h_lb
        exact h_lb
    have hv_lb : ∀ᵐ s ∂volume.restrict (Icc 0 T₁), (2 - c) / 4 ≤ (v s).1.2 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hmem hsmem
      rcases hmem with ⟨u, hu, hveq⟩
      obtain ⟨w, hw, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu
      have hw_le : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
      have hη_s := hη0_le s hsmem
      have hy_s := hy_lt s hsmem
      have hl_s := hl_le s hsmem
      have hρ_le : canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
          section5Bbar₁ section5StateFeedbackGain section5Kp c s (ηHat s) (y s) (l s) ≤
          (19 / 2) * r + (2 + c) / 2 := by
        have hKA₀ : ‖section5StateFeedbackGain * section5A₀‖ = 3 := by
          rw [h_op1x1]
          simp [Matrix.mul_apply, section5StateFeedbackGain_apply, section5A₀_apply]
        have hKB₀ : ‖section5StateFeedbackGain * section5B₀‖ = 3 := by
          rw [h_op1x1]
          simp [Matrix.mul_apply, section5StateFeedbackGain_apply, section5B₀_apply]
        have hAbar₁ : ‖section5Abar₁‖ = 1 := by
          rw [h_op1x1]
          simp [section5Abar₁_apply]
        have hηHat_norm : ‖ηHat s‖ = |(η s) 0| := by
          rw [hηHat_eq_η s hsmem.1, EuclideanSpace.norm_eq]
          simp [Real.sqrt_sq_eq_abs]
        rw [canonicalOutputFeedbackModulation_apply, hAbar₁, hKA₀, hKB₀, hηHat_norm]
        simp only [section5Bbar₁_def, section5Kp_def, abs_one, div_one, one_mul]
        linarith
      have hρ_le' : canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
          section5Bbar₁ section5StateFeedbackGain section5Kp c s
          (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) (y s)
          (auxFilterVar ε (yHat s) (y s)) ≤ (19 / 2) * r + (2 + c) / 2 := by
        rw [← hηHat_eq s hsmem.1]
        exact hρ_le
      have hu_lb : -((19 / 2) * r + (2 + c) / 2) ≤ u := by
        rw [hu_eq]
        have hsgn : -ODE.scalarSgn section5Kp = -1 := by simp [section5Kp_def]
        have hρ_nn : 0 ≤ canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
            section5Bbar₁ section5StateFeedbackGain section5Kp c s
            (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) (y s)
            (auxFilterVar ε (yHat s) (y s)) := by
          rw [canonicalOutputFeedbackModulation_apply]
          positivity
        have hmul_le : |(-1 : ℝ) *
            canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
              section5StateFeedbackGain section5Kp c s
              (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) (y s)
              (auxFilterVar ε (yHat s) (y s)) * w| ≤
            (19 / 2) * r + (2 + c) / 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hρ_nn]
          calc canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
                  section5Bbar₁ section5StateFeedbackGain section5Kp c s
                  (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) (y s)
                  (auxFilterVar ε (yHat s) (y s)) * |w|
              ≤ canonicalOutputFeedbackModulation section5A₀ section5B₀ section5Abar₁
                  section5Bbar₁ section5StateFeedbackGain section5Kp c s
                  (Z s + matCLM section5ObserverGain (scalarToEuclid (y s))) (y s)
                  (auxFilterVar ε (yHat s) (y s)) * 1 := mul_le_mul_of_nonneg_left hw_le hρ_nn
            _ ≤ (19 / 2) * r + (2 + c) / 2 := by linarith
        rw [hsgn]
        exact neg_le_of_abs_le hmul_le
      rw [hveq]
      simp only [section5Bbar₁_def, section5Kp_def, matCLM_apply, Matrix.add_apply,
        Fin.sum_univ_one, section5Abar₁_apply, Matrix.of_apply]
      have hr52 : r ≤ (2 - c) / 52 := min_le_left _ _
      linarith [abs_le.mp hη_s, abs_le.mp hy_s]
    have hvY_int : IntervalIntegrable (fun s ↦ (v s).1.2) volume 0 T₁ :=
      ⟨pY.integrable_comp hv_int.1, pY.integrable_comp hv_int.2⟩
    rw [hrep_y]
    calc ((2 - c) / 4) * T₁
        = ∫ _ in (0 : ℝ)..T₁, (2 - c) / 4 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ ∫ s in (0 : ℝ)..T₁, (v s).1.2 :=
            intervalIntegral.integral_mono_ae_restrict hT₁_pos.le
              continuousOn_const.intervalIntegrable hvY_int hv_lb
  have hr_T₁ : r ≤ ((2 - c) / 8) * T₁ := min_le_right _ _
  have hy_gt : r < |y T₁| := by
    have hy_pos : r < y T₁ := by linarith
    exact hy_pos.trans_le (le_abs_self _)
  have hy_le := hy_lt T₁ ⟨hT₁_pos.le, le_rfl⟩
  linarith

end ClosedLoopBenchmarkWitnesses

end Papers.arxiv_2608_15468
