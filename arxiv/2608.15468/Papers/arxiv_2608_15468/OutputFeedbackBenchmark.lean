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

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.1, equations `(21)`--`(22)`: `fixed_eps_limit_counterexample`.
- Section 4.3 (`Application of the Estimated Variables in the Control Law`), equation `(36)`:
  `slidingVar_injection_counterexample`.
- Section 4.4 (`Stability Analysis`) and Section 5 (`Simulation Results`, `nonMinimum.tex:588-605`):
  `section5OutputFeedback_nonvacuity`, `substitutedObserver_closedLoop_counterexample`.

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
      u section5Disturbance 0 (fun _ ↦ 0) (fun _ ↦ 0) := fun t _ ↦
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
      u section5Disturbance 0 η (fun _ ↦ 0) := fun t _ ↦ ⟨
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
  have hd_deriv : IsUniformlyBoundedFrom 0 (deriv section5Disturbance) := by
    refine ⟨20, by norm_num, fun t _ ↦ ?_⟩
    rw [(hd_has t).deriv, abs_mul, abs_of_pos (by norm_num)]
    calc 20 * |Real.cos (10 * t)| ≤ 20 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)
      _ = 20 := mul_one 20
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
  let scCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := scalarToEuclid
      map_add' := scalarToEuclid_add
      map_smul' := scalarToEuclid_smul
      cont := continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id) }
  scCLM.comp (pYHat - pY)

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
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩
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
      continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id)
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
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, hηHat_s, section5Bbar₁_def, section5Kp_def, matCLM_apply,
      Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_one, section5Abar₁_apply,
      scalarToEuclid_apply, PiLp.add_apply]
    ring
  have hCLM_w : (matCLM (Matrix.of fun (_ _ : Fin 1) ↦ -(1 / ε))).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr (neg_inv_eps_isHurwitzStable hε)
  have hsc_c : Continuous (scalarToEuclid : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id)
  have hg_z : Tendsto (fun t ↦ scalarToEuclid ((ηHat t) 0 - (η t) 0)) atTop (𝓝 0) := by
    have hc0 := hsc_c.tendsto 0
    rw [scalarToEuclid_zero] at hc0
    exact hc0.comp he_z
  have hw_vec_z := ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero
    hCLM_w hw_lin hg_z
  have hw_z : Tendsto (fun t ↦ yHat t - y t) atTop (𝓝 0) := by
    have hp0 := ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp hw_vec_z
    exact hp0.congr fun t ↦ rfl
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

end ClosedLoopBenchmarkWitnesses

end Papers.arxiv_2608_15468
