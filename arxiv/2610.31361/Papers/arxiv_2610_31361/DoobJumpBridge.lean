module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2610_31361.JumpBridge
public import Papers.arxiv_2610_31361.PerStateAction
public import Papers.arxiv_2610_31361.VertexGauge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Doob's h-Transform, Backward Kolmogorov ODE, and Gibbs–Doob Principle

This module builds on `JumpProcess.lean`, `JumpBridge.lean`, and `VertexGauge.lean` to formalize
Doob's `h`-transform on finite-state continuous-time Markov jump processes, the backward Kolmogorov
equation, pathwise telescoping and compensator cancellation, the terminal exponential tilt
identity, the Gibbs–Doob variational principle, exact terminal-marginal matching for the discrete
Schrödinger bridge problem, and masked peptide sequence edit-graph instantiations for
`arXiv:2610.31361` (`arXiv:2610.31361v1`) under standard Lean axioms.

## Main declarations

* `doobHarmonic`, `doobPotential`, `doobControl`, `doobRates`, `doobPathLaw`:
  Doob's harmonic function `h(x, t)`, vertex potential `v_t(x) = log h(x, t)`, optimal control,
  and transformed path law `ℙ^h`.
* `doobHarmonic_sub_eq_integral`, `hasDerivWithinAt_doobHarmonic`,
  `ae_hasDerivAt_doobHarmonic`, `stepJumpRate`, `stepTerminalReward`,
  `isBoundedJumpRate_stepJumpRate`, `not_differentiableWithinAt_doobHarmonic_stepJumpRate`,
  `doobPotential_sub_eq_integral`:
  integral, continuity-point, and unconditional almost-everywhere backward Kolmogorov equations,
  the step-rate counterexample to everywhere differentiability, and the log-potential ODE.
* `girsanovLogDensity_doobControl`, `doobPathLaw_eq_tilted`, `rnDeriv_doobPathLaw`,
  `toReal_klDiv_doobPathLaw`, `gibbs_doob_variational_min_iff`:
  pathwise telescoping cancellation, terminal exponential tilt equivalence, forward KL identity,
  and uniqueness of the Gibbs–Doob variational minimizer.
* `jumpTerminalMarginal`, `doobPathLaw_terminal_marginal`, `terminalBridgeReward`,
  `doobPathLaw_schrodingerBridge_unique_min`:
  explicit terminal marginal of `doobPathLaw`, terminal log-density reward `φ = log(q_1 / p^0_T)`,
  exact terminal-marginal matching `ℙ^*(X_T = ·) = q_1`, and unique minimization of `klDiv Q ℙ_0`
  over all path probability measures `Q` with terminal marginal `q_1`.
* `jumpSeqRefRates`, `jumpSeqRefRates_apply_update`,
  `jumpSeqRefRates_eq_zero_of_not_isEditEdge`, `isBoundedJumpRate_jumpSeqRefRates`,
  `peptideJumpNonVacuity`:
  masked sequence edit-graph reference jump rates on `PeptideSeq V L` via `seqUnmask`, vanishing
  outside `IsEditEdge`, and concrete peptide Schrödinger-bridge witness.

## Source correspondence

* `\label{sec:background}`, `\label{eq:sb}`: `jumpSeqRefRates`,
  `jumpSeqRefRates_apply_update`, `jumpSeqRefRates_eq_zero_of_not_isEditEdge`,
  `isBoundedJumpRate_jumpSeqRefRates`, `jumpTerminalMarginal`, `terminalBridgeReward`,
  `doobPathLaw_schrodingerBridge_unique_min`, `peptideJumpNonVacuity`.
* `\label{eq:doob-control}`, `\label{eq:app-gibbs}`:
  `doobHarmonic`, `doobPotential`, `doobControl`, `doobRates`, `doobPathLaw`,
  `hasDerivWithinAt_doobHarmonic`, `ae_hasDerivAt_doobHarmonic`, `stepJumpRate`,
  `stepTerminalReward`, `isBoundedJumpRate_stepJumpRate`,
  `not_differentiableWithinAt_doobHarmonic_stepJumpRate`, `doobPotential_sub_eq_integral`,
  `girsanovLogDensity_doobControl`, `doobPathLaw_eq_tilted`, `rnDeriv_doobPathLaw`,
  `toReal_klDiv_doobPathLaw`, `gibbs_doob_variational_min_iff`, `doobPathLaw_terminal_marginal`.

## Formalization Notes

In `arXiv:2610.31361v1`, Appendix `\label{app:gibbs}` inherits bounded measurable rates $R^0_t$
from Appendix `\label{app:girsanov}` and states in Lemma `\label{lem:backward}` that $h(x, t)$ is
differentiable in $t$ everywhere on $[0, T]$. Discontinuous bounded measurable step rates can have
distinct one-sided derivatives at jump discontinuities (`isBoundedJumpRate_stepJumpRate`,
`not_differentiableWithinAt_doobHarmonic_stepJumpRate`). Unconditional almost-everywhere
differentiability (`ae_hasDerivAt_doobHarmonic`) and Carathéodory integral identities
(`doobHarmonic_sub_eq_integral`, `doobPotential_sub_eq_integral`) hold for all bounded measurable
rates (suffices for Fact `\label{fact:gibbs}`), while pointwise differentiability holds at
continuity points (`hasDerivWithinAt_doobHarmonic`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real InformationTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_31361

/-! ### Doob's h-transform, backward Kolmogorov equation, and Gibbs–Doob principle -/

/-- Doob's harmonic function `h(x, t) = 𝔼_{ℙ^0_{x, t}}[exp(φ(X_T))]` on `[0, T]`, extended
by its boundary values `h(x, 0)` for `t < 0` and `exp(φ(x))` for `T < t`. -/
def doobHarmonic {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (x : X) (t : ℝ) : ℝ :=
  if t < 0 then ∫ γ, Real.exp (φ (pathStateAt γ T)) ∂jumpPathLawFrom R0 x 0 T
  else if t ≤ T then ∫ γ, Real.exp (φ (pathStateAt γ T)) ∂jumpPathLawFrom R0 x t T
  else Real.exp (φ x)

/-- Vertex potential `v_t(x) = log h(x, t)` associated with terminal reward `φ`. -/
def doobPotential {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.log (doobHarmonic R0 φ T x t)

/-- Optimal discrete-gradient edge control `u^*_t(x, y) = v_t(y) - v_t(x)` of Doob's transform. -/
def doobControl {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (t : ℝ) (x y : X) : ℝ :=
  doobPotential R0 φ T t y - doobPotential R0 φ T t x

/-- Doob `h`-transformed jump rates `R^h_t(x, y) = R^0_t(x, y) exp(u^*_t(x, y))`. -/
abbrev doobRates {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) : ℝ → X → X → ℝ :=
  controlledRates R0 (doobControl R0 φ T)

/-- Path law `ℙ^h` of the Doob `h`-transformed jump chain started from `x₀` at `t = 0`. -/
abbrev doobPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (x₀ : X) (T : ℝ) : Measure (JumpPath X) :=
  jumpPathLaw (doobRates R0 φ T) x₀ T

theorem doobHarmonic_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x t = ∫ γ, Real.exp (φ (pathStateAt γ T)) ∂jumpPathLawFrom R0 x t T := by
  simp [doobHarmonic, not_lt.2 ht.1, ht.2]

theorem doobPotential_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (t : ℝ) (x : X) :
    doobPotential R0 φ T t x = Real.log (doobHarmonic R0 φ T x t) := by rfl

theorem doobControl_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (φ : X → ℝ) (T : ℝ) (t : ℝ) (x y : X) :
    doobControl R0 φ T t x y = doobPotential R0 φ T t y - doobPotential R0 φ T t x := by rfl

theorem doobHarmonic_eq_tsum {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x t = ∑' n : ℕ, fiberExpectation R0 (fun y ↦ Real.exp (φ y)) n x t T := by
  rw [doobHarmonic_def R0 φ T x ht]
  exact integral_jumpPathLawFrom_eq_tsum hR0 x ht (fun y ↦ Real.exp (φ y))

/-- Terminal boundary condition `h(x, T) = exp(φ(x))` for `doobHarmonic`. -/
theorem doobHarmonic_terminal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) :
    doobHarmonic R0 φ T x T = Real.exp (φ x) := by
  rw [doobHarmonic_eq_tsum hR0 φ x ⟨hR0.nonneg_horizon, le_rfl⟩,
    tsum_eq_single 0 fun n hn ↦ ?_, fiberExpectation_zero]
  · simp
  · rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
    exact fiberExpectation_succ_eq_zero_of_le R0 (fun y ↦ Real.exp (φ y)) m x le_rfl

theorem doobPotential_terminal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) :
    doobPotential R0 φ T T x = φ x := by
  rw [doobPotential_def, doobHarmonic_terminal hR0 φ x, Real.log_exp]

private theorem integrable_exp_terminal {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R : ℝ → X → X → ℝ} {T : ℝ}
    (hR : IsBoundedJumpRate R T) (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun γ : JumpPath X ↦ Real.exp (φ (pathStateAt γ T)))
      (jumpPathLawFrom R x t T) := by
  let B := ∑ y : X, Real.exp (φ y)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun y _ ↦ (Real.exp_pos _).le
  have hB : ∀ y, Real.exp (φ y) ≤ B := fun y ↦
    Finset.single_le_sum (fun z _ ↦ (Real.exp_pos _).le) (Finset.mem_univ y)
  have hm : Measurable (fun γ : JumpPath X ↦ Real.exp (φ (pathStateAt γ T))) :=
    (measurable_of_countable (fun y : X ↦ Real.exp (φ y))).comp (measurable_pathStateAt T)
  exact integrable_jumpPathLawFrom_of_le_pow hR x ht hm hB0 zero_le_one fun n _ _ _ _ ↦ by
    rw [one_pow, mul_one, abs_of_pos (Real.exp_pos _)]; exact hB _

/-- Uniform positive lower and upper bounds on `doobHarmonic` over `[0, T]`:
if `m ≤ φ(y) ≤ B` for all `y`, then `exp m ≤ h(x, t) ≤ exp B`. -/
theorem doobHarmonic_mem_Icc {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    {φ : X → ℝ} {m B : ℝ} (hm : ∀ y, m ≤ φ y) (hB : ∀ y, φ y ≤ B)
    (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x t ∈ Set.Icc (Real.exp m) (Real.exp B) := by
  have _ := isProbabilityMeasure_jumpPathLawFrom hR0 x ht
  have hint := integrable_exp_terminal hR0 φ x ht
  rw [doobHarmonic_def R0 φ T x ht]
  refine ⟨?_, ?_⟩
  · have hle := integral_mono (integrable_const (Real.exp m)) hint
      fun γ ↦ Real.exp_le_exp.2 (hm (pathStateAt γ T))
    simpa using hle
  · have hle := integral_mono hint (integrable_const (Real.exp B))
      fun γ ↦ Real.exp_le_exp.2 (hB (pathStateAt γ T))
    simpa using hle

theorem doobHarmonic_pos {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) (t : ℝ) : 0 < doobHarmonic R0 φ T x t := by
  let m : ℝ := - ∑ y : X, |φ y|
  have hm : ∀ y, m ≤ φ y := fun y ↦ by
    have h1 : |φ y| ≤ ∑ z : X, |φ z| :=
      Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) (Finset.mem_univ y)
    linarith [neg_abs_le (φ y)]
  let B : ℝ := ∑ y : X, |φ y|
  have hB : ∀ y, φ y ≤ B := fun y ↦
    (le_abs_self (φ y)).trans
      (Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) (Finset.mem_univ y))
  by_cases ht0 : t < 0
  · simp only [doobHarmonic, ht0, ↓reduceIte]
    rw [← doobHarmonic_def R0 φ T x ⟨le_rfl, hR0.nonneg_horizon⟩]
    exact lt_of_lt_of_le (Real.exp_pos m)
      (doobHarmonic_mem_Icc hR0 hm hB x ⟨le_rfl, hR0.nonneg_horizon⟩).1
  · by_cases htT : t ≤ T
    · exact lt_of_lt_of_le (Real.exp_pos m) (doobHarmonic_mem_Icc hR0 hm hB x ⟨not_lt.1 ht0, htT⟩).1
    · simp [doobHarmonic, ht0, htT, Real.exp_pos]

private theorem fiberExpectation_exp_le {X : Type*} [Fintype X] [DecidableEq X]
    {R0 : ℝ → X → X → ℝ} {T M : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Set.Icc 0 T, ∀ x y, R0 t x y ≤ M)
    (φ : X → ℝ) (n : ℕ) (z : X) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    fiberExpectation R0 (fun y ↦ Real.exp (φ y)) n z s T ≤
      (Fintype.card X : ℝ) * (∑ y : X, Real.exp (φ y)) *
        (((Fintype.card X : ℝ) * M * T) ^ n / (n.factorial : ℝ)) := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  let G : X → ℝ := fun y ↦ Real.exp (φ y)
  let BG : ℝ := ∑ y : X, G y
  have hBG0 : 0 ≤ BG := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hBG (y : X) : G y ≤ BG :=
    Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ y)
  have hcard : (validJumpStatesFinset z n).card ≤ (Fintype.card X) ^ (n + 1) := by
    simpa using Finset.card_le_univ (validJumpStatesFinset z n)
  calc fiberExpectation R0 G n z s T
      ≤ ∑ _xs ∈ validJumpStatesFinset z n,
          M ^ n * BG * ((T - s) ^ n / (n.factorial : ℝ)) := by
        rw [fiberExpectation_def]
        refine Finset.sum_le_sum fun xs _ ↦ ?_
        have hm_τ : Measurable (fun τ : Fin n → ℝ ↦ pathLikelihoodFrom R0 s T ⟨n, (τ, xs)⟩ *
            G (xs (Fin.last n))) := by
          have hm0 : Measurable (fun τ : Fin n → ℝ ↦ jumpPathMk X n (τ, xs)) :=
            (measurable_sigma_mk_jumpPath n).comp
              (measurable_id.prodMk (measurable_const (a := xs)))
          simpa [jumpPathMk_eq] using ((measurable_pathLikelihoodFrom hR0.measurable_rate s T).comp
            hm0).mul_const (G (xs (Fin.last n)))
        have hint : IntegrableOn (fun τ : Fin n → ℝ ↦ pathLikelihoodFrom R0 s T ⟨n, (τ, xs)⟩ *
            G (xs (Fin.last n))) (orderedJumpTimesOn n s T) volume := by
          refine Integrable.mono'
            (integrableOn_const (C := M ^ n * BG) (volume_orderedJumpTimesOn_lt_top n s T).ne)
            hm_τ.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem (measurableSet_orderedJumpTimesOn n s T)] with τ hτ
          rw [Real.norm_of_nonneg (mul_nonneg (pathLikelihoodFrom_nonneg hR0 hs hτ xs)
            (Real.exp_pos _).le)]
          exact mul_le_mul (pathLikelihoodFrom_le_pow hR0 hM0 hM hs hτ xs) (hBG _)
            (Real.exp_pos _).le (pow_nonneg hM0 n)
        refine (setIntegral_mono_on hint
          (integrableOn_const (volume_orderedJumpTimesOn_lt_top n s T).ne)
          (measurableSet_orderedJumpTimesOn n s T) fun τ hτ ↦
            mul_le_mul (pathLikelihoodFrom_le_pow hR0 hM0 hM hs hτ xs) (hBG _)
              (Real.exp_pos _).le (pow_nonneg hM0 n)).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, volume_real_orderedJumpTimesOn_eq n hs.2, mul_comm]
    _ ≤ ((Fintype.card X : ℝ) ^ (n + 1)) * (M ^ n * BG * (T ^ n / (n.factorial : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ (n + 1) := by positivity
        refine mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hs.2)
            (by linarith [hs.1]) n) (Nat.cast_nonneg _))
          (mul_nonneg (pow_nonneg hM0 n) hBG0)) ?_ h1
        exact mul_nonneg (mul_nonneg (pow_nonneg hM0 n) hBG0)
          (div_nonneg (pow_nonneg (sub_nonneg.2 hs.2) n) (Nat.cast_nonneg _))
    _ = (Fintype.card X : ℝ) * BG *
          (((Fintype.card X : ℝ) * M * T) ^ n / (n.factorial : ℝ)) := by
        rw [pow_succ', mul_pow, mul_pow]; ring

/-- Duhamel integral equation for `doobHarmonic` on `[0, T]`. -/
theorem doobHarmonic_eq_duhamel {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x t =
      Real.exp (- ∫ s in t..T, totalOutRate R0 s x) * Real.exp (φ x) +
        ∫ t₁ in Set.Ioo t T, Real.exp (- ∫ s in t..t₁, totalOutRate R0 s x) *
          ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * doobHarmonic R0 φ T z t₁ := by
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  let G : X → ℝ := fun y ↦ Real.exp (φ y)
  have hsum_fib (z : X) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
      Summable (fun n ↦ fiberExpectation R0 G n z s T) :=
    Summable.of_nonneg_of_le (fun n ↦ fiberExpectation_nonneg hR0 (fun _ ↦ (Real.exp_pos _).le)
      n z hs) (fun n ↦ fiberExpectation_exp_le hR0 hM0 hM φ n z hs)
      ((Real.summable_pow_div_factorial _).mul_left _)
  rw [doobHarmonic_eq_tsum hR0 φ x ht,
    (hsum_fib x ht).tsum_eq_zero_add, fiberExpectation_zero]
  congr 1
  simp_rw [fun n ↦ fiberExpectation_succ hR0 G n x ht]
  let fn (n : ℕ) (t₁ : ℝ) : ℝ :=
    Real.exp (- ∫ s in t..t₁, totalOutRate R0 s x) *
      ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * fiberExpectation R0 G n z t₁ T
  have hfn_int (n : ℕ) : IntegrableOn (fn n) (Set.Ioo t T) volume :=
    integrableOn_weighted_erase_sum hR0 x ht measurableSet_Ioo Set.Ioo_subset_Icc_self
      (fun z ↦ continuousOn_fiberExpectation hR0 G n z)
  have hfn_nn (n : ℕ) : ∀ᵐ t₁ ∂volume.restrict (Set.Ioo t T), 0 ≤ fn n t₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t₁ ht₁
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hR0.rate_nonneg t₁ ⟨ht.1.trans ht₁.1.le, ht₁.2.le⟩ x z)
        (fiberExpectation_nonneg hR0 (fun _ ↦ (Real.exp_pos _).le) n z
          ⟨ht.1.trans ht₁.1.le, ht₁.2.le⟩))
  have hsum_norm : Summable (fun n ↦ ∫ t₁ in Set.Ioo t T, ‖fn n t₁‖) := by
    have heq : (fun n ↦ ∫ t₁ in Set.Ioo t T, ‖fn n t₁‖) =
        fun n ↦ fiberExpectation R0 G (n + 1) x t T := by
      ext n; rw [fiberExpectation_succ hR0 G n x ht]
      exact integral_congr_ae ((hfn_nn n).mono fun t₁ hnn ↦ Real.norm_of_nonneg hnn)
    rw [heq]; exact (summable_nat_add_iff 1).2 (hsum_fib x ht)
  have hsum_ne_top : (∑' n, ∫⁻ t₁ in Set.Ioo t T, ‖fn n t₁‖ₑ) ≠ ⊤ := by
    have heq : (fun n ↦ ∫⁻ t₁ in Set.Ioo t T, ‖fn n t₁‖ₑ) =
        fun n ↦ ENNReal.ofReal (∫ t₁ in Set.Ioo t T, ‖fn n t₁‖) := by
      ext n
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfn_int n)]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hsum_norm]
    exact ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integral_tsum (fun n ↦ (hfn_int n).aestronglyMeasurable) hsum_ne_top]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
  have ht₁Icc : t₁ ∈ Set.Icc 0 T := ⟨ht.1.trans ht₁.1.le, ht₁.2.le⟩
  dsimp only [fn]
  have hsum_comm :
      (∑' n : ℕ, Real.exp (- ∫ s in t..t₁, totalOutRate R0 s x) *
          ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * fiberExpectation R0 G n z t₁ T) =
        Real.exp (- ∫ s in t..t₁, totalOutRate R0 s x) *
          ∑' n : ℕ, ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * fiberExpectation R0 G n z t₁ T := by
    rw [← tsum_mul_left]
  rw [hsum_comm, Summable.tsum_finsetSum fun z _ ↦ (hsum_fib z ht₁Icc).mul_left (R0 t₁ x z)]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tsum_mul_left, ← doobHarmonic_eq_tsum hR0 φ z ht₁Icc]

theorem continuousOn_doobHarmonic {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) :
    ContinuousOn (doobHarmonic R0 φ T x) (Set.Icc 0 T) := by
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  let G : X → ℝ := fun y ↦ Real.exp (φ y)
  let BG : ℝ := ∑ y : X, G y
  refine (continuousOn_tsum (fun n ↦ continuousOn_fiberExpectation hR0 G n x)
    ((Real.summable_pow_div_factorial ((Fintype.card X : ℝ) * M * T)).mul_left
      ((Fintype.card X : ℝ) * BG)) fun n s hs ↦ ?_).congr fun s hs ↦
    doobHarmonic_eq_tsum hR0 φ x hs
  rw [Real.norm_of_nonneg (fiberExpectation_nonneg hR0 (fun _ ↦ (Real.exp_pos _).le) n x hs)]
  exact fiberExpectation_exp_le hR0 hM0 hM φ n x hs

theorem measurable_doobHarmonic {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) :
    Measurable (fun t ↦ doobHarmonic R0 φ T x t) := by
  have heq : doobHarmonic R0 φ T x =
      (Set.Icc 0 T).piecewise (doobHarmonic R0 φ T x)
        ((Set.Iio (0 : ℝ)).piecewise (fun _ ↦ doobHarmonic R0 φ T x 0)
          (fun _ ↦ Real.exp (φ x))) := by
    ext t
    by_cases ht : t ∈ Set.Icc 0 T
    · simp [Set.piecewise_eq_of_mem _ _ _ ht]
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
      by_cases ht0 : t < 0
      · rw [Set.piecewise_eq_of_mem _ _ _ ht0]
        simp [doobHarmonic, ht0, hR0.nonneg_horizon]
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht0]
        have htT : ¬ t ≤ T := fun hle ↦ ht ⟨not_lt.1 ht0, hle⟩
        simp [doobHarmonic, ht0, htT]
  have h1 : Measurable ((Set.Icc 0 T).piecewise (doobHarmonic R0 φ T x) 0) :=
    ContinuousOn.measurable_piecewise (continuousOn_doobHarmonic hR0 φ x)
      continuous_zero.continuousOn measurableSet_Icc
  have h2 : Measurable ((Set.Iio (0 : ℝ)).piecewise (fun _ ↦ doobHarmonic R0 φ T x 0)
      (fun _ ↦ Real.exp (φ x))) :=
    ContinuousOn.measurable_piecewise continuousOn_const continuousOn_const measurableSet_Iio
  intro s hs
  have hpre : ((Set.Icc 0 T).piecewise (doobHarmonic R0 φ T x)
      ((Set.Iio (0 : ℝ)).piecewise (fun _ ↦ doobHarmonic R0 φ T x 0)
        (fun _ ↦ Real.exp (φ x)))) ⁻¹' s =
      (Set.Icc 0 T ∩ ((Set.Icc 0 T).piecewise (doobHarmonic R0 φ T x) 0 ⁻¹' s)) ∪
      ((Set.Icc 0 T)ᶜ ∩ ((Set.Iio (0 : ℝ)).piecewise (fun _ ↦ doobHarmonic R0 φ T x 0)
        (fun _ ↦ Real.exp (φ x)) ⁻¹' s)) := by
    ext t; by_cases ht : t ∈ Set.Icc 0 T <;> simp [ht]
  rw [heq, hpre]
  exact (measurableSet_Icc.inter (h1 hs)).union (measurableSet_Icc.compl.inter (h2 hs))

private theorem doobHarmonic_eq_exp_mul_primitive {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x t =
      Real.exp (∫ s in 0..t, totalOutRate R0 s x) *
        (Real.exp (- ∫ s in 0..T, totalOutRate R0 s x) * Real.exp (φ x) +
          ∫ t₁ in t..T, Real.exp (- ∫ s in 0..t₁, totalOutRate R0 s x) *
            ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * doobHarmonic R0 φ T z t₁) := by
  rw [doobHarmonic_eq_duhamel hR0 φ x ht, mul_add]
  congr 1
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_totalOutRate hR0 ⟨le_rfl, hR0.nonneg_horizon⟩ ht x)
      (intervalIntegrable_totalOutRate hR0 ht ⟨hR0.nonneg_horizon, le_rfl⟩ x)
    have hlin : - ∫ s in t..T, totalOutRate R0 s x =
        (∫ s in 0..t, totalOutRate R0 s x) + - ∫ s in 0..T, totalOutRate R0 s x := by
      linarith [hadj]
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, hlin, Real.exp_add]
  · rw [intervalIntegral.integral_of_le ht.2, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_totalOutRate hR0 ⟨le_rfl, hR0.nonneg_horizon⟩ ht x)
      (intervalIntegrable_totalOutRate hR0 ht ⟨ht.1.trans ht₁.1.le, ht₁.2.le⟩ x)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; linarith [hadj]

private theorem absCont_const_real (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const' (K := 0) c).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem ac_exp_comp {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (f t)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  let B := max C 0
  have hexp_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) Real.exp (Set.Icc (-B) B) :=
    contDiff_exp.contDiffOn
  obtain ⟨L, hL⟩ := hexp_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hL.comp_absolutelyContinuousOnInterval (fun u hu ↦
    abs_le.1 ((Real.norm_eq_abs (f u) ▸ hC u hu).trans (le_max_left C 0))) hf

private theorem exp_integral_mul_sub_integral_eq
    {f K : ℝ → ℝ} {T c a b : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hK : IntervalIntegrable K volume 0 T)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    Real.exp (∫ s in 0..b, f s) * (c + ∫ t₁ in b..T, K t₁) -
      Real.exp (∫ s in 0..a, f s) * (c + ∫ t₁ in a..T, K t₁) =
      ∫ t in a..b,
        Real.exp (∫ s in 0..t, f s) * f t * (c + ∫ t₁ in t..T, K t₁) -
          Real.exp (∫ s in 0..t, f s) * K t := by
  let I0 : ℝ → ℝ := fun t ↦ ∫ s in 0..t, f s
  let E : ℝ → ℝ := fun t ↦ Real.exp (I0 t)
  let Ktot : ℝ := c + ∫ t₁ in 0..T, K t₁
  let J : ℝ → ℝ := fun t ↦ Ktot - ∫ t₁ in 0..t, K t₁
  have hJ_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) : J t = c + ∫ t₁ in t..T, K t₁ := by
    have h0t : IntervalIntegrable K volume 0 t :=
      hK.mono_set (by rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)
    have htT : IntervalIntegrable K volume t T :=
      hK.mono_set (by rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc ht ⟨hT, le_rfl⟩)
    have hadj : (∫ t₁ in 0..t, K t₁) + ∫ t₁ in t..T, K t₁ = ∫ t₁ in 0..T, K t₁ :=
      intervalIntegral.integral_add_adjacent_intervals h0t htT
    have hsub : (∫ t₁ in 0..T, K t₁) - ∫ t₁ in 0..t, K t₁ = ∫ t₁ in t..T, K t₁ :=
      sub_eq_of_eq_add' hadj.symm
    dsimp only [J, Ktot]
    rw [add_sub_assoc, hsub]
  have h0uIcc : (0 : ℝ) ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hab_uIcc : Set.uIcc a b ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc ha hb
  have hI0_ac : AbsolutelyContinuousOnInterval I0 a b :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral h0uIcc).mono hab_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E a b := ac_exp_comp hI0_ac
  have hK_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ t₁ in 0..t, K t₁) a b :=
    (hK.absolutelyContinuousOnInterval_intervalIntegral h0uIcc).mono hab_uIcc
  have hJ_ac : AbsolutelyContinuousOnInterval J a b :=
    (absCont_const_real Ktot a b).fun_sub hK_ac
  have hftc : ∫ t in a..b, deriv (fun s ↦ E s * J s) t = E b * J b - E a * J a :=
    (hE_ac.fun_mul hJ_ac).integral_deriv_eq_sub
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      deriv (fun s ↦ E s * J s) t = E t * f t * (c + ∫ t₁ in t..T, K t₁) - E t * K t := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hf.ae_hasDerivAt_integral, hK.ae_hasDerivAt_integral] with t ht1 ht2 ht_mem
    have htIcc : t ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc ht_mem)
    have htuIcc : t ∈ Set.uIcc 0 T := by rwa [Set.uIcc_of_le hT]
    have hdE : HasDerivAt E (E t * f t) t := by
      have hd := (ht1 htuIcc 0 h0uIcc).exp
      simpa only [E, I0, mul_comm] using hd
    have hdJ : HasDerivAt J (- K t) t := by
      have hd_prim := ht2 htuIcc 0 h0uIcc
      have hd_c := hasDerivAt_const t Ktot
      have hd_s : HasDerivAt J (0 - K t) t := hd_c.fun_sub hd_prim
      simpa only [zero_sub] using hd_s
    have hdEJ : HasDerivAt (fun s ↦ E s * J s) (E t * f t * J t - E t * K t) t :=
      (hdE.mul hdJ).congr_deriv (by ring)
    rw [hdEJ.deriv, hJ_eq htIcc]
  rw [← hJ_eq hb, ← hJ_eq ha, ← hftc]
  exact intervalIntegral.integral_congr_ae_restrict hae_deriv

/-- Integral backward Kolmogorov equation for `doobHarmonic` on `[0, T]` without any continuity
assumption on `R0`. -/
theorem doobHarmonic_sub_eq_integral {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    doobHarmonic R0 φ T x b - doobHarmonic R0 φ T x a =
      - ∫ t in a..b, ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t - doobHarmonic R0 φ T x t) := by
  let f (s : ℝ) : ℝ := totalOutRate R0 s x
  let K (t₁ : ℝ) : ℝ := Real.exp (- ∫ s in 0..t₁, f s) *
    ∑ z ∈ Finset.univ.erase x, R0 t₁ x z * doobHarmonic R0 φ T z t₁
  let c : ℝ := Real.exp (- ∫ s in 0..T, f s) * Real.exp (φ x)
  have hf_int : IntervalIntegrable f volume 0 T :=
    intervalIntegrable_totalOutRate hR0 ⟨le_rfl, hR0.nonneg_horizon⟩
      ⟨hR0.nonneg_horizon, le_rfl⟩ x
  have hK_int : IntervalIntegrable K volume 0 T := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hR0.nonneg_horizon]
    exact integrableOn_weighted_erase_sum hR0 x ⟨le_rfl, hR0.nonneg_horizon⟩
      measurableSet_Ioc Set.Ioc_subset_Icc_self (continuousOn_doobHarmonic hR0 φ)
  have hh_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      doobHarmonic R0 φ T x t = Real.exp (∫ s in 0..t, f s) * (c + ∫ t₁ in t..T, K t₁) :=
    doobHarmonic_eq_exp_mul_primitive hR0 φ x ht
  rw [hh_eq hb, hh_eq ha, exp_integral_mul_sub_integral_eq hR0.nonneg_horizon hf_int hK_int ha hb,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun t ht_mem ↦ ?_
  have htIcc : t ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc ht_mem)
  have hEK : Real.exp (∫ s in 0..t, f s) * K t =
      ∑ z ∈ Finset.univ.erase x, R0 t x z * doobHarmonic R0 φ T z t := by
    dsimp only [K]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hEf : Real.exp (∫ s in 0..t, f s) * f t * (c + ∫ t₁ in t..T, K t₁) =
      f t * doobHarmonic R0 φ T x t := by
    rw [hh_eq htIcc]; ring
  rw [hEf, hEK]
  change f t * doobHarmonic R0 φ T x t -
      ∑ z ∈ Finset.univ.erase x, R0 t x z * doobHarmonic R0 φ T z t =
    - ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t - doobHarmonic R0 φ T x t)
  dsimp only [f]
  rw [totalOutRate_eq_sum_erase hR0 htIcc x, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [sub_self, mul_zero, zero_add, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

private theorem continuousWithinAt_finsetSum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {A : Set α} {t : α}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) A t) :
    ContinuousWithinAt (fun x ↦ ∑ i ∈ s, f i x) A t := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousWithinAt_const]
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, ContinuousWithinAt (f j) A t := fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)
    have hadd := (hf i (Finset.mem_insert_self i s)).add (ih hf')
    change ContinuousWithinAt (fun x ↦ f i x + ∑ j ∈ s, f j x) A t at hadd
    simpa [Finset.sum_insert hi] using hadd

private theorem mem_Icc_neg_absSum_absSum {X : Type*} [Fintype X] (φ : X → ℝ) (y : X) :
    -(∑ z : X, |φ z|) ≤ φ y ∧ φ y ≤ ∑ z : X, |φ z| := by
  have h1 : |φ y| ≤ ∑ z : X, |φ z| :=
    Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) (Finset.mem_univ y)
  exact ⟨by linarith [neg_abs_le (φ y)], (le_abs_self (φ y)).trans h1⟩

private theorem intervalIntegrable_doobGenerator {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (φ : X → ℝ) (x : X) {b : ℝ} (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable
      (fun s ↦ - ∑ y : X, R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s))
      volume 0 b := by
  obtain ⟨M, hM0, hM⟩ := hR0.bounded
  let Bφ := ∑ y : X, |φ y|
  have hBφ : ∀ y, φ y ≤ Bφ := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).2
  have hmφ : ∀ y, -Bφ ≤ φ y := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).1
  have hg_meas : Measurable
      (fun s ↦ - ∑ y : X, R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s)) :=
    (Finset.measurable_sum Finset.univ fun y _ ↦
      (hR0.measurable_rate x y).mul
        ((measurable_doobHarmonic hR0 φ y).sub (measurable_doobHarmonic hR0 φ x))).neg
  refine intervalIntegrable_of_measurable_bounded hg_meas ⟨le_rfl, hR0.nonneg_horizon⟩ hb
    (B := (Fintype.card X : ℝ) * (M * (2 * Real.exp Bφ))) fun s hs ↦ ?_
  have hbd (z : X) : |doobHarmonic R0 φ T z s| ≤ Real.exp Bφ := by
    have hm := doobHarmonic_mem_Icc hR0 hmφ hBφ z hs
    rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos (-Bφ)) hm.1)]; exact hm.2
  calc |(- ∑ y : X, R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s))|
      ≤ ∑ y : X, |R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s)| := by
        rw [abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : X, M * (2 * Real.exp Bφ) := Finset.sum_le_sum fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg s hs x y)]
        exact mul_le_mul (hM s hs x y) ((abs_sub _ _).trans (by linarith [hbd y, hbd x]))
          (abs_nonneg _) hM0
    _ = (Fintype.card X : ℝ) * (M * (2 * Real.exp Bφ)) := by simp

/-- Pointwise backward Kolmogorov ODE:
whenever the outgoing rates `s ↦ R0 s x y` are continuous within `[0, T]` at `t`,
`s ↦ doobHarmonic R0 φ T x s` is differentiable within `[0, T]` at `t` with derivative
`- ∑ y, R0 t x y (h(y, t) - h(x, t))`. -/
theorem hasDerivWithinAt_doobHarmonic {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hcont : ∀ y, ContinuousWithinAt (fun s ↦ R0 s x y) (Set.Icc 0 T) t) :
    HasDerivWithinAt (doobHarmonic R0 φ T x)
      (- ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t - doobHarmonic R0 φ T x t))
      (Set.Icc 0 T) t := by
  let _ : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
  let g (s : ℝ) : ℝ := - ∑ y : X, R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s)
  have hg_meas : Measurable g :=
    (Finset.measurable_sum Finset.univ fun y _ ↦
      (hR0.measurable_rate x y).mul
        ((measurable_doobHarmonic hR0 φ y).sub (measurable_doobHarmonic hR0 φ x))).neg
  have hg_int : IntervalIntegrable g volume 0 t := intervalIntegrable_doobGenerator hR0 φ x ht
  have hg_cont : ContinuousWithinAt g (Set.Icc 0 T) t :=
    ContinuousWithinAt.neg <| continuousWithinAt_finsetSum Finset.univ fun y _ ↦
      (hcont y).mul (((continuousOn_doobHarmonic hR0 φ y).continuousWithinAt ht).sub
        ((continuousOn_doobHarmonic hR0 φ x).continuousWithinAt ht))
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t)
    (s := Set.Icc 0 T) (t := Set.Icc 0 T) hg_int
    hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont
  have heq_on : ∀ s ∈ Set.Icc 0 T,
      doobHarmonic R0 φ T x s = doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u := fun s hs ↦ by
    have hsub := doobHarmonic_sub_eq_integral hR0 φ x ⟨le_rfl, hR0.nonneg_horizon⟩ hs
    dsimp only [g]; rw [intervalIntegral.integral_neg]; linarith
  have hd_sum : HasDerivWithinAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u) (g t)
      (Set.Icc 0 T) t := by
    have hd_s := (hasDerivWithinAt_const t (Set.Icc 0 T) (doobHarmonic R0 φ T x 0)).add hftc
    change HasDerivWithinAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u)
      (0 + g t) (Set.Icc 0 T) t at hd_s
    rwa [zero_add] at hd_s
  exact hd_sum.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun s hs ↦ heq_on s hs) (heq_on t ht)

/-- Almost-everywhere backward Kolmogorov ODE: for any bounded measurable jump rate `R0`
(`IsBoundedJumpRate R0 T`), `s ↦ doobHarmonic R0 φ T x s` is almost everywhere differentiable on
`(0, T)` with derivative `- ∑ y, R0 t x y (h(y, t) - h(x, t))`. -/
theorem ae_hasDerivAt_doobHarmonic {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      HasDerivAt (doobHarmonic R0 φ T x)
        (- ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t - doobHarmonic R0 φ T x t)) t := by
  let g (s : ℝ) : ℝ := - ∑ y : X, R0 s x y * (doobHarmonic R0 φ T y s - doobHarmonic R0 φ T x s)
  have h0T_int : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_doobGenerator hR0 φ x ⟨hR0.nonneg_horizon, le_rfl⟩
  have hh_eq : ∀ s ∈ Set.Icc 0 T,
      doobHarmonic R0 φ T x s = doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u := fun s hs ↦ by
    have hsub := doobHarmonic_sub_eq_integral hR0 φ x ⟨le_rfl, hR0.nonneg_horizon⟩ hs
    dsimp only [g]; rw [intervalIntegral.integral_neg]; linarith
  have h0uIcc : (0 : ℝ) ∈ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hR0.nonneg_horizon]; exact ⟨le_rfl, hR0.nonneg_horizon⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h0T_int.ae_hasDerivAt_integral] with t ht_d ht_mem
  have htuIcc : t ∈ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hR0.nonneg_horizon]; exact Set.Ioo_subset_Icc_self ht_mem
  have hnhds : Set.Icc 0 T ∈ 𝓝 t :=
    mem_nhds_iff.2 ⟨Set.Ioo 0 T, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht_mem⟩
  have hd_prim : HasDerivAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u) (g t) t := by
    have hd_s := (hasDerivAt_const t (doobHarmonic R0 φ T x 0)).add (ht_d htuIcc 0 h0uIcc)
    change HasDerivAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u) (0 + g t) t at hd_s
    rwa [zero_add] at hd_s
  exact hd_prim.congr_of_eventuallyEq (eventually_of_mem hnhds fun s hs ↦ hh_eq s hs)

/-- Bounded measurable jump rate kernel on `Fin 2` switching on the transition `0 → 1` at
`t = 1 / 2`. -/
def stepJumpRate (t : ℝ) (x y : Fin 2) : ℝ :=
  if x = 0 ∧ y = 1 ∧ 1 / 2 ≤ t then 1 else 0

theorem stepJumpRate_def (t : ℝ) (x y : Fin 2) :
    stepJumpRate t x y = if x = 0 ∧ y = 1 ∧ 1 / 2 ≤ t then 1 else 0 := by rfl

/-- Terminal reward on `Fin 2` assigning `log 2` to state `1` and `0` to state `0`. -/
def stepTerminalReward (x : Fin 2) : ℝ :=
  if x = 1 then Real.log 2 else 0

theorem stepTerminalReward_def (x : Fin 2) :
    stepTerminalReward x = if x = 1 then Real.log 2 else 0 := by rfl

/-- `stepJumpRate` is a valid bounded measurable jump rate kernel on `[0, 1]`. -/
theorem isBoundedJumpRate_stepJumpRate : IsBoundedJumpRate stepJumpRate 1 := by
  refine ⟨zero_le_one, fun x y ↦ ?_, fun t _ x y ↦ ?_, fun t _ x ↦ ?_,
    ⟨1, zero_le_one, fun t _ x y ↦ ?_⟩⟩
  · by_cases hxy : x = 0 ∧ y = 1
    · have heq : (fun t ↦ stepJumpRate t x y) =
          (Set.Ici (1 / 2 : ℝ)).piecewise (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
        ext t; simp [stepJumpRate, hxy.1, hxy.2, Set.piecewise]
      rw [heq]
      exact ContinuousOn.measurable_piecewise continuousOn_const continuousOn_const
        measurableSet_Ici
    · have heq : (fun t ↦ stepJumpRate t x y) = fun _ ↦ 0 := by
        ext t; simp only [stepJumpRate, ite_eq_right_iff]; rintro ⟨hx, hy, _⟩
        exact absurd ⟨hx, hy⟩ hxy
      rw [heq]; exact measurable_const
  · simp only [stepJumpRate]; split_ifs <;> norm_num
  · simp only [stepJumpRate, ite_eq_right_iff]; rintro ⟨rfl, h01, _⟩; exact absurd h01 (by decide)
  · simp only [stepJumpRate]; split_ifs <;> norm_num

/-- Under the bounded measurable jump rate `stepJumpRate`, `doobHarmonic` has left derivative `0`
and right derivative `-exp(-1 / 2) < 0` at `t = 1 / 2`, so it is not differentiable within `[0, 1]`
at `t = 1 / 2`. -/
theorem not_differentiableWithinAt_doobHarmonic_stepJumpRate :
    ¬ DifferentiableWithinAt ℝ (doobHarmonic stepJumpRate stepTerminalReward 1 0)
      (Set.Icc 0 1) (1 / 2) := by
  let h := doobHarmonic stepJumpRate stepTerminalReward 1
  have hR : IsBoundedJumpRate stepJumpRate 1 := isBoundedJumpRate_stepJumpRate
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hh1 (s : ℝ) (hs : s ∈ Set.Icc 0 1) : h 1 s = 2 := by
    have hsub := doobHarmonic_sub_eq_integral hR stepTerminalReward 1 hs ⟨zero_le_one, le_rfl⟩
    have hzero : (∫ u in s..1, ∑ y : Fin 2, stepJumpRate u 1 y * (h y u - h 1 u)) = 0 := by
      have hrate (u : ℝ) (y : Fin 2) : stepJumpRate u 1 y = 0 := by
        simp only [stepJumpRate, ite_eq_right_iff]; rintro ⟨h10, _, _⟩; exact absurd h10 (by decide)
      simp [hrate]
    have hterm : h 1 1 = 2 := by
      dsimp only [h]
      rw [doobHarmonic_terminal hR stepTerminalReward 1, stepTerminalReward_def]
      simp [Real.exp_log zero_lt_two]
    dsimp only [h] at hsub ⊢; linarith
  have hh0_left (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / 2)) : h 0 t = h 0 (1 / 2) := by
    have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hsub := doobHarmonic_sub_eq_integral hR stepTerminalReward 0 ht1 hhalf
    have hzero : (∫ s in t..(1 / 2), ∑ y : Fin 2, stepJumpRate s 0 y * (h y s - h 0 s)) = 0 := by
      rw [intervalIntegral.integral_of_le ht.2, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hs0 : stepJumpRate s 0 y = 0 := by
        simp only [stepJumpRate, ite_eq_right_iff]; rintro ⟨_, _, hle⟩; linarith [hs.2]
      simp [hs0]
    dsimp only [h] at hsub ⊢; linarith
  intro hd
  let D := derivWithin (h 0) (Set.Icc 0 1) (1 / 2)
  have hd' : HasDerivWithinAt (h 0) D (Set.Icc 0 1) (1 / 2) := hd.hasDerivWithinAt
  have hd_left : HasDerivWithinAt (h 0) D (Set.Icc 0 (1 / 2)) (1 / 2) :=
    hd'.mono fun s hs ↦ ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hd_zero : HasDerivWithinAt (h 0) 0 (Set.Icc 0 (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Icc 0 (1 / 2)) (h 0 (1 / 2))).congr
      (fun s hs ↦ hh0_left s hs) (hh0_left (1 / 2) ⟨by norm_num, le_rfl⟩)
  have hud_left : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) _ ⟨by norm_num, le_rfl⟩
  have hD0 : D = 0 := hud_left.eq_deriv _ hd_left hd_zero
  let g (s : ℝ) : ℝ := - ∑ y : Fin 2, stepJumpRate s 0 y * (h y s - h 0 s)
  have hg_meas : Measurable g :=
    (Finset.measurable_sum Finset.univ fun y _ ↦
      (hR.measurable_rate 0 y).mul
        ((measurable_doobHarmonic hR stepTerminalReward y).sub
          (measurable_doobHarmonic hR stepTerminalReward 0))).neg
  have hg_int : IntervalIntegrable g volume 0 (1 / 2) :=
    intervalIntegrable_doobGenerator hR stepTerminalReward 0 hhalf
  have hg_eq_right (s : ℝ) (hs : s ∈ Set.Icc (1 / 2) 1) : g s = h 0 s - 2 := by
    have hs01 : s ∈ Set.Icc 0 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
    dsimp only [g]
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · have hr01 : stepJumpRate s 0 1 = 1 := by simp only [stepJumpRate, hs.1, and_self, ↓reduceIte]
      rw [hr01, hh1 s hs01]; ring
    · intro b _ hb; simp [stepJumpRate, hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hg_cont : ContinuousWithinAt g (Set.Icc (1 / 2) 1) (1 / 2) := by
    have hsub_set : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 :=
      fun s hs ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
    have hc0 : ContinuousWithinAt (fun s ↦ h 0 s - 2) (Set.Icc (1 / 2) 1) (1 / 2) :=
      (((continuousOn_doobHarmonic hR stepTerminalReward 0).continuousWithinAt hhalf).mono
        hsub_set).sub continuousWithinAt_const
    exact hc0.congr (fun s hs ↦ hg_eq_right s hs) (hg_eq_right (1 / 2) ⟨le_rfl, by norm_num⟩)
  let _ : Fact ((1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1) := ⟨⟨le_rfl, by norm_num⟩⟩
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 1 / 2)
    (s := Set.Icc (1 / 2) 1) (t := Set.Icc (1 / 2) 1) hg_int
    hg_meas.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont
  have heq_right (s : ℝ) (hs : s ∈ Set.Icc (1 / 2) 1) :
      h 0 s = h 0 0 + ∫ u in 0..s, g u := by
    have hs01 : s ∈ Set.Icc 0 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
    have hsub := doobHarmonic_sub_eq_integral hR stepTerminalReward 0 ⟨le_rfl, zero_le_one⟩ hs01
    dsimp only [g, h] at hsub ⊢
    rw [intervalIntegral.integral_neg]; linarith
  have hd_sum : HasDerivWithinAt (fun s ↦ h 0 0 + ∫ u in 0..s, g u) (g (1 / 2))
      (Set.Icc (1 / 2) 1) (1 / 2) := by
    have hd_s := (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Icc (1 / 2) 1) (h 0 0)).add hftc
    change HasDerivWithinAt (fun s ↦ h 0 0 + ∫ u in 0..s, g u) (0 + g (1 / 2))
      (Set.Icc (1 / 2) 1) (1 / 2) at hd_s
    rwa [zero_add] at hd_s
  have hd_right_val : HasDerivWithinAt (h 0) (h 0 (1 / 2) - 2) (Set.Icc (1 / 2) 1) (1 / 2) := by
    rw [← hg_eq_right (1 / 2) ⟨le_rfl, by norm_num⟩]
    exact hd_sum.congr (fun s hs ↦ heq_right s hs) (heq_right (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hd_right : HasDerivWithinAt (h 0) D (Set.Icc (1 / 2) 1) (1 / 2) :=
    hd'.mono fun s hs ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
  have hud_right : UniqueDiffWithinAt ℝ (Set.Icc (1 / 2 : ℝ) 1) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) _ ⟨le_rfl, by norm_num⟩
  have hD_right : D = h 0 (1 / 2) - 2 := hud_right.eq_deriv _ hd_right hd_right_val
  have hh0_eq_two : h 0 (1 / 2) = 2 := by linarith
  let φc : Fin 2 → ℝ := fun _ ↦ Real.log 2
  have hc (z : Fin 2) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
      doobHarmonic stepJumpRate φc 1 z s = 2 := by
    have hm := doobHarmonic_mem_Icc hR (φ := φc) (m := Real.log 2) (B := Real.log 2)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) z hs
    rw [Real.exp_log zero_lt_two] at hm
    exact le_antisymm hm.2 hm.1
  have hduh1 := doobHarmonic_eq_duhamel hR stepTerminalReward 0 hhalf
  have hduh2 := doobHarmonic_eq_duhamel hR φc 0 hhalf
  rw [hc 0 hhalf] at hduh2
  have hint_eq :
      (∫ t₁ in Set.Ioo (1 / 2) 1,
          Real.exp (- ∫ s in (1 / 2)..t₁, totalOutRate stepJumpRate s 0) *
            ∑ z ∈ Finset.univ.erase 0, stepJumpRate t₁ 0 z * h z t₁) =
        ∫ t₁ in Set.Ioo (1 / 2) 1,
          Real.exp (- ∫ s in (1 / 2)..t₁, totalOutRate stepJumpRate s 0) *
            ∑ z ∈ Finset.univ.erase 0, stepJumpRate t₁ 0 z *
              doobHarmonic stepJumpRate φc 1 z t₁ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    have ht₁01 : t₁ ∈ Set.Icc 0 1 := ⟨by linarith [ht₁.1], ht₁.2.le⟩
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hne : z ≠ 0 := Finset.ne_of_mem_erase hz
    have hz0 : z.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, hh1 t₁ ht₁01, hc 1 ht₁01]
  have hrw0 : Real.exp (stepTerminalReward 0) = 1 := by simp [stepTerminalReward]
  have hrwc : Real.exp (φc 0) = 2 := Real.exp_log zero_lt_two
  dsimp only [h] at hh0_eq_two hint_eq
  rw [hh0_eq_two, hrw0, mul_one] at hduh1
  rw [hrwc, ← hint_eq] at hduh2
  have hexp_pos : 0 < Real.exp (- ∫ s in (1 / 2)..1, totalOutRate stepJumpRate s 0) :=
    Real.exp_pos _
  linarith

theorem isBoundedControl_doobControl {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) : IsBoundedControl (doobControl R0 φ T) T := by
  let Bφ := ∑ y : X, |φ y|
  have hBφ : ∀ y, φ y ≤ Bφ := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).2
  have hmφ : ∀ y, -Bφ ≤ φ y := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).1
  have hBφ0 : 0 ≤ Bφ := Finset.sum_nonneg fun y _ ↦ abs_nonneg (φ y)
  refine ⟨fun x y ↦ (measurable_doobHarmonic hR0 φ y).log.sub
      (measurable_doobHarmonic hR0 φ x).log, ⟨2 * Bφ, by positivity, fun t ht x y ↦ ?_⟩⟩
  have hmem (z : X) : doobPotential R0 φ T t z ∈ Set.Icc (-Bφ) Bφ := by
    have hm := doobHarmonic_mem_Icc hR0 hmφ hBφ z ht
    rw [doobPotential_def]
    exact ⟨by rw [← Real.log_exp (-Bφ)]; exact Real.log_le_log (Real.exp_pos _) hm.1,
      by rw [← Real.log_exp Bφ]; exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hm.1) hm.2⟩
  calc |doobControl R0 φ T t x y|
      = |doobPotential R0 φ T t y - doobPotential R0 φ T t x| := rfl
    _ ≤ |doobPotential R0 φ T t y| + |doobPotential R0 φ T t x| := abs_sub _ _
    _ ≤ Bφ + Bφ := add_le_add (abs_le.2 (hmem y)) (abs_le.2 (hmem x))
    _ = 2 * Bφ := by ring

/-- Exact log-harmonic potential ODE: on `[a, b] ⊆ [0, T]`, the increment
`v_b(x) - v_a(x)` equals `- ∫ t in a..b, ∑ y, R0 t x y (exp(u^*_t(x, y)) - 1)`. -/
theorem doobPotential_sub_eq_integral {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x : X) {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    doobPotential R0 φ T b x - doobPotential R0 φ T a x =
      - ∫ t in a..b, ∑ y : X, R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1) := by
  let Bφ := ∑ y : X, |φ y|
  have hBφ : ∀ y, φ y ≤ Bφ := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).2
  have hmφ : ∀ y, -Bφ ≤ φ y := fun y ↦ (mem_Icc_neg_absSum_absSum φ y).1
  let g (t : ℝ) : ℝ := - ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t - doobHarmonic R0 φ T x t)
  have h0T_int : IntervalIntegrable g volume 0 T :=
    intervalIntegrable_doobGenerator hR0 φ x ⟨hR0.nonneg_horizon, le_rfl⟩
  have hh_eq : ∀ t ∈ Set.uIcc a b,
      doobHarmonic R0 φ T x t = doobHarmonic R0 φ T x 0 + ∫ u in 0..t, g u := fun t ht ↦ by
    have htIcc := Set.uIcc_subset_Icc ha hb ht
    have hsub := doobHarmonic_sub_eq_integral hR0 φ x ⟨le_rfl, hR0.nonneg_horizon⟩ htIcc
    dsimp only [g]; rw [intervalIntegral.integral_neg]; linarith
  have hprim_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..t, g u) 0 T :=
    (absCont_const_real (doobHarmonic R0 φ T x 0) 0 T).fun_add
      (h0T_int.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [Set.uIcc_of_le hR0.nonneg_horizon]; exact ⟨le_rfl, hR0.nonneg_horizon⟩))
  have hprim_ab :
      AbsolutelyContinuousOnInterval (fun t ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..t, g u) a b :=
    hprim_ac.mono (by rw [Set.uIcc_of_le hR0.nonneg_horizon]; exact Set.uIcc_subset_Icc ha hb)
  have hh_ac : AbsolutelyContinuousOnInterval (doobHarmonic R0 φ T x) a b :=
    hprim_ab.congr fun t ht ↦ (hh_eq t ht).symm
  have hlog_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) Real.log
      (Set.Icc (Real.exp (-Bφ)) (Real.exp Bφ)) :=
    (Real.contDiffOn_log.mono fun z hz ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hz.1))
  obtain ⟨L, hL⟩ := hlog_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hv_ac : AbsolutelyContinuousOnInterval (fun t ↦ doobPotential R0 φ T t x) a b :=
    hL.comp_absolutelyContinuousOnInterval (fun t ht ↦
      doobHarmonic_mem_Icc hR0 hmφ hBφ x (Set.uIcc_subset_Icc ha hb ht)) hh_ac
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      deriv (fun s ↦ doobPotential R0 φ T s x) t =
        - ∑ y : X, R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hneq_a : ∀ᵐ t : ℝ, t ≠ min a b := ae_iff.2 (by simp)
    have hneq_b : ∀ᵐ t : ℝ, t ≠ max a b := ae_iff.2 (by simp)
    filter_upwards [h0T_int.ae_hasDerivAt_integral, hneq_a, hneq_b] with
      t ht_d hna hnb ht_mem
    have htuIcc : t ∈ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hR0.nonneg_horizon]
      exact Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc ht_mem)
    have ht_ab_uIcc := Set.uIoc_subset_uIcc ht_mem
    have ht_ab_Ioo : t ∈ Set.Ioo (min a b) (max a b) :=
      ⟨lt_of_le_of_ne ht_ab_uIcc.1 (Ne.symm hna), lt_of_le_of_ne ht_ab_uIcc.2 hnb⟩
    have hIoo_sub : Set.Ioo (min a b) (max a b) ⊆ Set.uIcc a b := Set.Ioo_subset_Icc_self
    have hnhds : Set.uIcc a b ∈ 𝓝 t :=
      mem_nhds_iff.2 ⟨Set.Ioo (min a b) (max a b), hIoo_sub, isOpen_Ioo, ht_ab_Ioo⟩
    have h0uIcc : (0 : ℝ) ∈ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hR0.nonneg_horizon]; exact ⟨le_rfl, hR0.nonneg_horizon⟩
    have hd_prim : HasDerivAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u) (g t) t := by
      have hd_i := ht_d htuIcc 0 h0uIcc
      have hd_s := (hasDerivAt_const t (doobHarmonic R0 φ T x 0)).add hd_i
      change HasDerivAt (fun s ↦ doobHarmonic R0 φ T x 0 + ∫ u in 0..s, g u) (0 + g t) t at hd_s
      rwa [zero_add] at hd_s
    have hd_h : HasDerivAt (doobHarmonic R0 φ T x) (g t) t :=
      hd_prim.congr_of_eventuallyEq (eventually_of_mem hnhds fun s hs ↦ hh_eq s hs)
    have hpos_x : 0 < doobHarmonic R0 φ T x t := doobHarmonic_pos hR0 φ x t
    have hd_log : HasDerivAt (fun s ↦ doobPotential R0 φ T s x)
        (g t / doobHarmonic R0 φ T x t) t :=
      ((Real.hasDerivAt_log hpos_x.ne').comp t hd_h).congr_deriv (by ring)
    rw [hd_log.deriv]
    have hratio (y : X) :
        Real.exp (doobControl R0 φ T t x y) =
          doobHarmonic R0 φ T y t / doobHarmonic R0 φ T x t := by
      simp only [doobControl_def, doobPotential_def, Real.exp_sub,
        Real.exp_log (doobHarmonic_pos hR0 φ y t), Real.exp_log hpos_x]
    calc g t / doobHarmonic R0 φ T x t
        = - ∑ y : X, R0 t x y * (doobHarmonic R0 φ T y t / doobHarmonic R0 φ T x t - 1) := by
          simp only [g, neg_div, Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hne := hpos_x.ne'; field_simp [hne]
      _ = - ∑ y : X, R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1) := by
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hratio y]
  rw [← hv_ac.integral_deriv_eq_sub, intervalIntegral.integral_congr_ae_restrict hae_deriv,
    intervalIntegral.integral_neg]

/-- Pathwise telescoping and compensator cancellation identity:
along any valid trajectory `γ` with `τ ∈ orderedJumpTimes n T`, the Doob Girsanov log-density
collapses to `φ(X_T) - log h(x₀, 0)`. -/
theorem girsanovLogDensity_doobControl {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) {x₀ : X} {n : ℕ} {τ : Fin n → ℝ} (hτ : τ ∈ orderedJumpTimes n T)
    {xs : Fin (n + 1) → X} (hxs : xs ∈ validJumpStatesFinset x₀ n) :
    girsanovLogDensity R0 (doobControl R0 φ T) T ⟨n, (τ, xs)⟩ =
      φ (pathStateAt ⟨n, (τ, xs)⟩ T) - Real.log (doobHarmonic R0 φ T x₀ 0) := by
  have hT := hR0.nonneg_horizon
  have hu := isBoundedControl_doobControl hR0 φ
  have hmono := monotone_jumpEndpoint hT hτ
  have hend (j : Fin (n + 2)) : jumpEndpoint 0 T τ j ∈ Set.Icc 0 T :=
    ⟨by simpa using hmono (Fin.zero_le j), by simpa using hmono (Fin.le_last j)⟩
  let v : ℝ → X → ℝ := fun t x ↦ doobPotential R0 φ T t x
  have htele : (∑ k : Fin n, doobControl R0 φ T (τ k) (xs k.castSucc) (xs k.succ)) +
      ∑ j : Fin (n + 1),
        (v (jumpEndpoint 0 T τ j.succ) (xs j) - v (jumpEndpoint 0 T τ j.castSucc) (xs j)) =
      v T (xs (Fin.last n)) - v 0 (xs 0) := by
    cases n with
    | zero =>
      have hj1 : jumpEndpoint 0 T τ (1 : Fin 2) = T := jumpEndpoint_last 0 T τ
      simp [jumpEndpoint_zero 0 T τ, hj1]
    | succ m =>
      rw [Fin.sum_univ_castSucc (n := m + 1)]
      have hlast_s : jumpEndpoint 0 T τ (Fin.last (m + 1)).succ = T := by simp
      have hlast_c : jumpEndpoint 0 T τ (Fin.last (m + 1)).castSucc = τ (Fin.last m) := by
        rw [← jumpEndpoint_castSucc_succ 0 T τ (Fin.last m)]; rfl
      rw [hlast_s, hlast_c]
      have hpair :
          (∑ k : Fin (m + 1), doobControl R0 φ T (τ k) (xs k.castSucc) (xs k.succ)) +
            ∑ k : Fin (m + 1),
              (v (jumpEndpoint 0 T τ k.castSucc.succ) (xs k.castSucc) -
                v (jumpEndpoint 0 T τ k.castSucc.castSucc) (xs k.castSucc)) =
            ∑ k : Fin (m + 1),
              (v (jumpEndpoint 0 T τ k.succ.castSucc) (xs k.succ) -
                v (jumpEndpoint 0 T τ k.castSucc.castSucc) (xs k.castSucc)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsc : (jumpEndpoint 0 T τ k.succ.castSucc : ℝ) =
            jumpEndpoint 0 T τ k.castSucc.succ := rfl
        dsimp only [doobControl, v]; rw [hsc, jumpEndpoint_castSucc_succ]; ring
      have htele2 := sum_fin_sub (fun k : Fin (m + 2) ↦ v (jumpEndpoint 0 T τ k.castSucc) (xs k))
      have h0 : jumpEndpoint 0 T τ (0 : Fin (m + 2)).castSucc = 0 := by simp
      rw [h0, hlast_c] at htele2; linarith
  have hg_int (x : X) : IntervalIntegrable
      (fun t ↦ ∑ y : X, R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1)) volume 0 T := by
    obtain ⟨M, hM0, hM⟩ := hR0.bounded
    obtain ⟨U, _, hU⟩ := hu.bounded
    exact intervalIntegrable_of_measurable_bounded
      (Finset.measurable_sum Finset.univ fun y _ ↦
        (hR0.measurable_rate x y).mul ((hu.measurable_control x y).exp.sub_const 1))
      ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ (B := (Fintype.card X : ℝ) * (M * (Real.exp U + 1)))
      fun t ht ↦ by
        calc |∑ y : X, R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1)|
            ≤ ∑ y : X, |R0 t x y * (Real.exp (doobControl R0 φ T t x y) - 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : X, M * (Real.exp U + 1) := Finset.sum_le_sum fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hR0.rate_nonneg t ht x y)]
              have he : Real.exp (doobControl R0 φ T t x y) ≤ Real.exp U :=
                Real.exp_le_exp.2 ((le_abs_self _).trans (hU t ht x y))
              exact mul_le_mul (hM t ht x y)
                ((abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith))
                (abs_nonneg _) hM0
          _ = (Fintype.card X : ℝ) * (M * (Real.exp U + 1)) := by simp
  have hint_sum :
      (∫ t in 0..T, ∑ y : X, R0 t (pathStateAt ⟨n, (τ, xs)⟩ t) y *
          (Real.exp (doobControl R0 φ T t (pathStateAt ⟨n, (τ, xs)⟩ t) y) - 1)) =
        - ∑ j : Fin (n + 1),
            (v (jumpEndpoint 0 T τ j.succ) (xs j) - v (jumpEndpoint 0 T τ j.castSucc) (xs j)) := by
    rw [integral_pathStateAt_eq_sum xs hT hτ hg_int, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpot := doobPotential_sub_eq_integral hR0 φ (xs j) (hend j.castSucc) (hend j.succ)
    change _ = - (v (jumpEndpoint 0 T τ j.succ) (xs j) -
      v (jumpEndpoint 0 T τ j.castSucc) (xs j))
    linarith
  rw [girsanovLogDensity_def, hint_sum, sub_neg_eq_add, htele, pathStateAt_end xs hτ,
    (mem_validJumpStatesFinset.1 hxs).1]
  simp only [v]
  rw [doobPotential_terminal hR0 φ (xs (Fin.last n)), doobPotential_def]

/-- Exact Gibbs–Doob terminal exponential tilt identity:
`doobPathLaw R0 φ x₀ T` equals `(jumpPathLaw R0 x₀ T).tilted (fun γ ↦ φ (pathStateAt γ T))`. -/
theorem doobPathLaw_eq_tilted {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) :
    doobPathLaw R0 φ x₀ T =
      (jumpPathLaw R0 x₀ T).tilted (fun γ ↦ φ (pathStateAt γ T)) := by
  let P0 := jumpPathLaw R0 x₀ T
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hu := isBoundedControl_doobControl hR0 φ
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  have heq_ae :
      (fun γ : JumpPath X ↦ Real.exp (girsanovLogDensity R0 (doobControl R0 φ T) T γ)) =ᵐ[P0]
      fun γ ↦ Real.exp (φ (pathStateAt γ T)) / ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 := by
    have hae : ∀ᵐ γ ∂P0,
        γ.2.1 ∈ orderedJumpTimes γ.1 T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1 := by
      dsimp only [P0]; rw [jumpPathLaw_def, jumpPathLawFrom_def]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T)
    filter_upwards [hae] with ⟨n, (τ, xs)⟩ ⟨hτ, hxs⟩
    rw [girsanovLogDensity_doobControl hR0 φ hτ hxs, Real.exp_sub,
      Real.exp_log (doobHarmonic_pos hR0 φ x₀ 0),
      doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩]
  rw [doobPathLaw,
    jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀,
    tilted_eq_withDensity_nnreal,
    withDensity_congr_ae (heq_ae.mono fun γ hγ ↦ congrArg ENNReal.ofReal hγ)]
  refine withDensity_congr_ae (ae_of_all _ fun γ ↦ ?_)
  have hint_pos : 0 < ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 := by
    rw [← doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩]
    exact doobHarmonic_pos hR0 φ x₀ 0
  have hnn : 0 ≤ Real.exp (φ (pathStateAt γ T)) / ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 :=
    div_nonneg (Real.exp_pos _).le hint_pos.le
  exact ENNReal.ofReal_eq_coe_nnreal hnn

/-- Exact Radon–Nikodym derivative `dℙ^h / dℙ_0 = exp(φ(X_T) - log h(x₀, 0))` almost everywhere
under `ℙ_0`. -/
theorem rnDeriv_doobPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) :
    (doobPathLaw R0 φ x₀ T).rnDeriv (jumpPathLaw R0 x₀ T) =ᵐ[jumpPathLaw R0 x₀ T]
      fun γ ↦ ENNReal.ofReal (Real.exp (φ (pathStateAt γ T)) /
        doobHarmonic R0 φ T x₀ 0) := by
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hlog :
      (fun γ ↦ ENNReal.ofReal (Real.exp (girsanovLogDensity R0 (doobControl R0 φ T) T γ))) =ᵐ[
        jumpPathLaw R0 x₀ T]
      fun γ ↦ ENNReal.ofReal (Real.exp (φ (pathStateAt γ T)) / doobHarmonic R0 φ T x₀ 0) := by
    have hae : ∀ᵐ γ ∂jumpPathLaw R0 x₀ T,
        γ.2.1 ∈ orderedJumpTimes γ.1 T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1 := by
      rw [jumpPathLaw_def, jumpPathLawFrom_def]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T)
    filter_upwards [hae] with ⟨n, (τ, xs)⟩ ⟨hτ, hxs⟩
    rw [girsanovLogDensity_doobControl hR0 φ hτ hxs, Real.exp_sub,
      Real.exp_log (doobHarmonic_pos hR0 φ x₀ 0)]
  exact (rnDeriv_jumpPathLaw_controlledRates hR0 (isBoundedControl_doobControl hR0 φ) x₀).trans
    hlog

/-- Forward KL divergence of Doob's `h`-transformed law:
`KL(ℙ^h ‖ ℙ_0) = 𝔼_{ℙ^h}[φ(X_T)] - log h(x₀, 0)`. -/
theorem toReal_klDiv_doobPathLaw {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) :
    (klDiv (doobPathLaw R0 φ x₀ T) (jumpPathLaw R0 x₀ T)).toReal =
      (∫ γ, φ (pathStateAt γ T) ∂doobPathLaw R0 φ x₀ T) -
        Real.log (doobHarmonic R0 φ T x₀ 0) := by
  let P0 := jumpPathLaw R0 x₀ T
  let Ph := doobPathLaw R0 φ x₀ T
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hu := isBoundedControl_doobControl hR0 φ
  have hRu := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have _ := isProbabilityMeasure_jumpPathLaw hRu x₀
  have hac := absolutelyContinuous_jumpPathLaw_controlledRates hR0 hu x₀
  have hllr :
      llr Ph P0 =ᵐ[Ph] fun γ ↦ φ (pathStateAt γ T) - Real.log (doobHarmonic R0 φ T x₀ 0) := by
    have hae_valid : ∀ᵐ γ ∂Ph,
        γ.2.1 ∈ orderedJumpTimes γ.1 T ∧ γ.2.2 ∈ validJumpStatesFinset x₀ γ.1 := by
      refine hac.ae_le ?_
      dsimp only [P0]; rw [jumpPathLaw_def, jumpPathLawFrom_def]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        (ae_mem_valid_of_jumpBaseMeasureFrom x₀ 0 T)
    have hllr_g : llr Ph P0 =ᵐ[Ph] girsanovLogDensity R0 (doobControl R0 φ T) T := by
      have hPh_w : Ph = P0.withDensity
          (fun γ ↦ ENNReal.ofReal (Real.exp (girsanovLogDensity R0 (doobControl R0 φ T) T γ))) :=
        jumpPathLaw_controlledRates_eq_withDensity hR0 hu.measurable_control hu.bounded x₀
      rw [hPh_w]
      exact (withDensity_absolutelyContinuous P0 _).ae_le <| TauCeti.llr_withDensity_exp
        (measurable_girsanovLogDensity hR0.measurable_rate hu.measurable_control T).aemeasurable
    filter_upwards [hllr_g, hae_valid] with ⟨n, (τ, xs)⟩ h1 ⟨hτ, hxs⟩
    rwa [girsanovLogDensity_doobControl hR0 φ hτ hxs] at h1
  have hφ_int : Integrable (fun γ : JumpPath X ↦ φ (pathStateAt γ T)) Ph := by
    let B := ∑ y : X, |φ y|
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hB : ∀ y, |φ y| ≤ B := fun y ↦
      Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z)) (Finset.mem_univ y)
    exact integrable_jumpPathLawFrom_of_le_pow hRu x₀ ⟨le_rfl, hR0.nonneg_horizon⟩
      ((measurable_of_countable φ).comp (measurable_pathStateAt T)) hB0 zero_le_one
      fun n _ _ _ _ ↦ by rw [one_pow, mul_one]; exact hB _
  rw [toReal_klDiv_of_measure_eq hac (by simp), MeasureTheory.integral_congr_ae hllr,
    MeasureTheory.integral_sub hφ_int (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul]
  change (∫ γ, φ (pathStateAt γ T) ∂Ph) - 1 * Real.log (doobHarmonic R0 φ T x₀ 0) = _
  rw [one_mul]

/-- Gibbs–Doob variational principle:
over all probability measures `ℚ` on `JumpPath X` with `klDiv ℚ (jumpPathLaw R0 x₀ T) ≠ ⊤`,
the variational free energy `klDiv ℚ ℙ_0 - 𝔼_ℚ[φ(X_T)]` is uniquely minimized by
`doobPathLaw R0 φ x₀ T`, with minimum value `-log h(x₀, 0)`. -/
theorem gibbs_doob_variational_min_iff {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ : X) (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q]
    (hQ : klDiv Q (jumpPathLaw R0 x₀ T) ≠ ⊤) :
    (klDiv Q (jumpPathLaw R0 x₀ T)).toReal - ∫ γ, φ (pathStateAt γ T) ∂Q ≥
        - Real.log (doobHarmonic R0 φ T x₀ 0) ∧
      (((klDiv Q (jumpPathLaw R0 x₀ T)).toReal - ∫ γ, φ (pathStateAt γ T) ∂Q =
          - Real.log (doobHarmonic R0 φ T x₀ 0)) ↔ Q = doobPathLaw R0 φ x₀ T) := by
  let P0 := jumpPathLaw R0 x₀ T
  let Ph := doobPathLaw R0 φ x₀ T
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have _ := isProbabilityMeasure_jumpPathLaw
    (isBoundedJumpRate_controlledRates hR0 (isBoundedControl_doobControl hR0 φ).measurable_control
      (isBoundedControl_doobControl hR0 φ).bounded) x₀
  have hPh_eq : Ph = P0.tilted (fun γ ↦ φ (pathStateAt γ T)) :=
    doobPathLaw_eq_tilted hR0 φ x₀
  have hf_exp_int : Integrable (fun γ ↦ Real.exp (φ (pathStateAt γ T))) P0 :=
    integrable_exp_terminal hR0 φ x₀ ⟨le_rfl, hR0.nonneg_horizon⟩
  have hf_int_Q : Integrable (fun γ ↦ φ (pathStateAt γ T)) Q := by
    let B := ∑ y : X, |φ y|
    exact Integrable.of_bound ((measurable_of_countable φ).comp
      (measurable_pathStateAt T)).aestronglyMeasurable B (ae_of_all _ fun γ ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (φ z))
          (Finset.mem_univ (pathStateAt γ T)))
  set Z : ℝ := ∫ γ, Real.exp (φ (pathStateAt γ T)) ∂P0
  have hZ_eq : Z = doobHarmonic R0 φ T x₀ 0 :=
    (doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩).symm
  have hZ_pos : 0 < Z := hZ_eq ▸ doobHarmonic_pos hR0 φ x₀ 0
  let g (γ : JumpPath X) : ℝ := φ (pathStateAt γ T) - Real.log Z
  have hg_int_Q : Integrable g Q := hf_int_Q.sub (integrable_const _)
  have hexp_g_eq : (fun γ ↦ Real.exp (g γ)) = fun γ ↦ Real.exp (φ (pathStateAt γ T)) / Z := by
    ext γ; simp [g, Real.exp_sub, Real.exp_log hZ_pos]
  have heg_int_P0 : Integrable (Set.univ.indicator fun γ ↦ Real.exp (g γ)) P0 := by
    simpa [Set.indicator_univ, hexp_g_eq] using hf_exp_int.div_const Z
  have h_le := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int_Q hf_exp_int
  have h_nn : 0 ≤ (klDiv Q P0).toReal - (∫ γ, φ (pathStateAt γ T) ∂Q - Real.log Z) := by
    have htoReal := ENNReal.toReal_mono hQ h_le
    rcases le_or_gt 0 (∫ γ, φ (pathStateAt γ T) ∂Q - Real.log Z) with hpos | hneg
    · rw [ENNReal.toReal_ofReal hpos] at htoReal
      exact sub_nonneg.2 htoReal
    · have hkl_nn : 0 ≤ (klDiv Q P0).toReal := ENNReal.toReal_nonneg
      linarith
  have hge :
      (klDiv Q P0).toReal - ∫ γ, φ (pathStateAt γ T) ∂Q ≥
        - Real.log (doobHarmonic R0 φ T x₀ 0) := by
    rw [← hZ_eq]; linarith
  refine ⟨hge, ?_⟩
  have h_int_exp_g : ∫ γ, (Set.univ.indicator (fun η ↦ Real.exp (g η)) γ - 1) ∂P0 = 0 := by
    simp only [Set.indicator_univ, hexp_g_eq]
    rw [integral_sub (hf_exp_int.div_const Z) (integrable_const 1), integral_div,
      div_self hZ_pos.ne', integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have h_lhs_eq : (∫ γ, g γ ∂Q) - ∫ γ, (Set.univ.indicator (fun η ↦ Real.exp (g η)) γ - 1) ∂P0 =
      (∫ γ, φ (pathStateAt γ T) ∂Q) - Real.log Z := by
    rw [h_int_exp_g, sub_zero, integral_sub hf_int_Q (integrable_const _), integral_const,
      probReal_univ]
    simp
  have hiff := TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
    (s := Set.univ) (ae_of_all _ fun _ ↦ Set.mem_univ _) hg_int_Q heg_int_P0 hQ
  have hdens_eq : P0.withDensity (fun γ ↦ ENNReal.ofReal (Set.univ.indicator
      (fun η ↦ Real.exp (g η)) γ)) = Ph := by
    rw [hPh_eq, tilted_eq_withDensity_nnreal]
    refine withDensity_congr_ae (ae_of_all _ fun γ ↦ ?_)
    simp only [Set.indicator_univ, hexp_g_eq]
    have hnn : 0 ≤ Real.exp (φ (pathStateAt γ T)) / Z := div_nonneg (Real.exp_pos _).le hZ_pos.le
    exact ENNReal.ofReal_eq_coe_nnreal hnn
  rw [h_lhs_eq, hdens_eq] at hiff
  constructor
  · intro heq
    apply hiff.1
    rw [hZ_eq]
    linarith
  · intro heq
    have heq' := hiff.2 heq
    rw [hZ_eq] at heq'
    linarith

/-! ### Terminal-marginal matching and discrete Schrödinger bridge optimality -/

/-- Reference terminal marginal probability `p^0_T(x) = ℙ_0(X_T = x)` of `jumpPathLaw R0 x₀ T`. -/
def jumpTerminalMarginal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) (x : X) : ℝ :=
  (jumpPathLaw R0 x₀ T).real {γ | pathStateAt γ T = x}

theorem jumpTerminalMarginal_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) (x : X) :
    jumpTerminalMarginal R0 x₀ T x = (jumpPathLaw R0 x₀ T).real {γ | pathStateAt γ T = x} := by
  rfl

private theorem integral_comp_pathStateAt_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (Q : Measure (JumpPath X)) [IsFiniteMeasure Q] (T : ℝ)
    (g : X → ℝ) :
    ∫ γ, g (pathStateAt γ T) ∂Q = ∑ x : X, Q.real {γ | pathStateAt γ T = x} * g x := by
  have hm (x : X) : MeasurableSet {γ : JumpPath X | pathStateAt γ T = x} :=
    (measurable_pathStateAt T) (measurableSet_singleton x)
  have hpt : (fun γ : JumpPath X ↦ g (pathStateAt γ T)) =
      fun γ ↦ ∑ x : X, ({η : JumpPath X | pathStateAt η T = x}).indicator (fun _ ↦ g x) γ :=
    funext fun γ ↦ by
      classical
      rw [Finset.sum_eq_single (pathStateAt γ T)]
      · simp
      · intro x _ hx; exact Set.indicator_of_notMem (by simpa using hx.symm) _
      · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hpt, integral_finsetSum Finset.univ fun x _ ↦ (integrable_const (g x)).indicator (hm x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator (hm x), setIntegral_const, smul_eq_mul]

/-- The reference terminal marginal `jumpTerminalMarginal R0 x₀ T` is a probability distribution
on `X`. -/
theorem isProbDist_jumpTerminalMarginal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (x₀ : X) : IsProbDist (jumpTerminalMarginal R0 x₀ T) := by
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have h1 := integral_comp_pathStateAt_eq_sum (jumpPathLaw R0 x₀ T) T (fun _ ↦ (1 : ℝ))
  simpa [jumpTerminalMarginal_def] using h1.symm

/-- Explicit terminal marginal of Doob's `h`-transformed path law:
`ℙ^h(X_T = x) = p^0_T(x) exp(φ(x)) / h(x₀, 0)`. -/
theorem doobPathLaw_terminal_marginal {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ} (hR0 : IsBoundedJumpRate R0 T)
    (φ : X → ℝ) (x₀ x : X) :
    (doobPathLaw R0 φ x₀ T).real {γ | pathStateAt γ T = x} =
      jumpTerminalMarginal R0 x₀ T x * Real.exp (φ x) / doobHarmonic R0 φ T x₀ 0 := by
  let P0 := jumpPathLaw R0 x₀ T
  let Z := doobHarmonic R0 φ T x₀ 0
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hZ_pos : 0 < Z := doobHarmonic_pos hR0 φ x₀ 0
  have hZ_int : ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 = Z :=
    (doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩).symm
  have hint_pos : 0 < ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 := hZ_int.symm ▸ hZ_pos
  have hdens : doobPathLaw R0 φ x₀ T =
      P0.withDensity (fun γ ↦ ENNReal.ofReal (Real.exp (φ (pathStateAt γ T)) / Z)) := by
    rw [doobPathLaw_eq_tilted hR0 φ x₀, tilted_eq_withDensity_nnreal]
    refine withDensity_congr_ae (ae_of_all _ fun γ ↦ ?_)
    have hnn : 0 ≤ Real.exp (φ (pathStateAt γ T)) / ∫ η, Real.exp (φ (pathStateAt η T)) ∂P0 :=
      div_nonneg (Real.exp_pos _).le hint_pos.le
    exact (ENNReal.ofReal_eq_coe_nnreal hnn).symm.trans (by rw [hZ_int])
  let S : Set (JumpPath X) := {γ | pathStateAt γ T = x}
  have hS : MeasurableSet S := (measurable_pathStateAt T) (measurableSet_singleton x)
  have hmeas : doobPathLaw R0 φ x₀ T S = ENNReal.ofReal (Real.exp (φ x) / Z) * P0 S := by
    rw [hdens, withDensity_apply _ hS]
    calc ∫⁻ γ in S, ENNReal.ofReal (Real.exp (φ (pathStateAt γ T)) / Z) ∂P0
        = ∫⁻ _γ in S, ENNReal.ofReal (Real.exp (φ x) / Z) ∂P0 :=
          setLIntegral_congr_fun hS fun γ hγ ↦ by simp [S] at hγ; simp [hγ]
      _ = ENNReal.ofReal (Real.exp (φ x) / Z) * P0 S := setLIntegral_const S _
  rw [Measure.real_def, hmeas, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), ← Measure.real_def,
    ← jumpTerminalMarginal_def]
  dsimp only [Z]; ring

/-- Terminal log-density reward `φ(x) = log(q_1(x) / p^0_T(x))` on `{x | 0 < p^0_T(x)}` (and `0`
outside) realizing a target terminal distribution `q_1` via Doob's `h`-transform. -/
def terminalBridgeReward {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) (q1 : X → ℝ) (x : X) : ℝ :=
  if 0 < jumpTerminalMarginal R0 x₀ T x then
    Real.log (q1 x / jumpTerminalMarginal R0 x₀ T x)
  else 0

theorem terminalBridgeReward_def {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (R0 : ℝ → X → X → ℝ) (x₀ : X) (T : ℝ) (q1 : X → ℝ) (x : X) :
    terminalBridgeReward R0 x₀ T q1 x =
      if 0 < jumpTerminalMarginal R0 x₀ T x then
        Real.log (q1 x / jumpTerminalMarginal R0 x₀ T x)
      else 0 := by rfl

/-- Terminal-marginal Schrödinger bridge theorem:
for any target probability distribution `q_1` on `X` sharing the support of the reference terminal
marginal `p^0_T = jumpTerminalMarginal R0 x₀ T`, the Doob `h`-transformed law `ℙ^*` induced by
`φ = terminalBridgeReward R0 x₀ T q1` satisfies:
1. normalization `h(x₀, 0) = 1`,
2. exact terminal marginal matching `ℙ^*(X_T = x) = q_1(x)` for all `x` and pushforward equality
   `ℙ^*.map (fun γ ↦ pathStateAt γ T) = hq1.toPMF.toMeasure`,
3. exact optimal value `klDiv ℙ^* ℙ_0 = ENNReal.ofReal (discreteKL q_1 p^0_T)`, and
4. Schrödinger bridge optimality and uniqueness: for every path probability measure `Q` with
   terminal marginal `q_1`, `klDiv ℙ^* ℙ_0 ≤ klDiv Q ℙ_0`, with equality (when `klDiv Q ℙ_0 ≠ ⊤`)
   if and only if `Q = ℙ^*`. -/
theorem doobPathLaw_schrodingerBridge_unique_min {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R0 : ℝ → X → X → ℝ} {T : ℝ}
    (hR0 : IsBoundedJumpRate R0 T) (x₀ : X) {q1 : X → ℝ} (hq1 : IsProbDist q1)
    (hsupp : ∀ x, 0 < q1 x ↔ 0 < jumpTerminalMarginal R0 x₀ T x) :
    let φ := terminalBridgeReward R0 x₀ T q1
    let Pstar := doobPathLaw R0 φ x₀ T
    let P0 := jumpPathLaw R0 x₀ T
    doobHarmonic R0 φ T x₀ 0 = 1 ∧
      (∀ x, Pstar.real {γ | pathStateAt γ T = x} = q1 x) ∧
      Measure.map (fun γ ↦ pathStateAt γ T) Pstar = hq1.toPMF.toMeasure ∧
      klDiv Pstar P0 = ENNReal.ofReal (discreteKL q1 (jumpTerminalMarginal R0 x₀ T)) ∧
      ∀ (Q : Measure (JumpPath X)) [IsProbabilityMeasure Q],
        (∀ x, Q.real {γ | pathStateAt γ T = x} = q1 x) →
          klDiv Pstar P0 ≤ klDiv Q P0 ∧
            (klDiv Q P0 ≠ ⊤ → (klDiv Q P0 = klDiv Pstar P0 ↔ Q = Pstar)) := by
  intro φ Pstar P0
  have _ := isProbabilityMeasure_jumpPathLaw hR0 x₀
  have hu := isBoundedControl_doobControl hR0 φ
  have _ := isProbabilityMeasure_jumpPathLaw
    (isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded) x₀
  have hprod (x : X) : jumpTerminalMarginal R0 x₀ T x * Real.exp (φ x) = q1 x := by
    by_cases hp : 0 < jumpTerminalMarginal R0 x₀ T x
    · have hqx : 0 < q1 x := (hsupp x).2 hp
      dsimp only [φ]; rw [terminalBridgeReward_def]; simp only [hp, ↓reduceIte]
      rw [Real.exp_log (div_pos hqx hp), mul_div_cancel₀ _ hp.ne']
    · have hp0 : jumpTerminalMarginal R0 x₀ T x = 0 :=
        le_antisymm (not_lt.1 hp) measureReal_nonneg
      have hq0 : q1 x = 0 :=
        le_antisymm (not_lt.1 fun hq ↦ hp ((hsupp x).1 hq)) (hq1.1 x)
      simp [hp0, hq0]
  have hharm : doobHarmonic R0 φ T x₀ 0 = 1 := by
    rw [doobHarmonic_def R0 φ T x₀ ⟨le_rfl, hR0.nonneg_horizon⟩, ← jumpPathLaw_def,
      integral_comp_pathStateAt_eq_sum (jumpPathLaw R0 x₀ T) T (fun x ↦ Real.exp (φ x))]
    simp_rw [← jumpTerminalMarginal_def, hprod]
    exact hq1.2
  have hmarg (x : X) : Pstar.real {γ | pathStateAt γ T = x} = q1 x := by
    dsimp only [Pstar]
    rw [doobPathLaw_terminal_marginal hR0 φ x₀ x, hharm, div_one, hprod x]
  have hmap : Measure.map (fun γ ↦ pathStateAt γ T) Pstar = hq1.toPMF.toMeasure := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply (measurable_pathStateAt T) (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hq1.toPMF_apply]
    change Pstar {γ | pathStateAt γ T = x} = ENNReal.ofReal (q1 x)
    rw [← hmarg x, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top Pstar _)]
  have hkl_sum : ∑ x : X, q1 x * φ x = discreteKL q1 (jumpTerminalMarginal R0 x₀ T) := by
    rw [discreteKL_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hp : 0 < jumpTerminalMarginal R0 x₀ T x
    · dsimp only [φ]; rw [terminalBridgeReward_def]; simp [hp]
    · have hq0 : q1 x = 0 :=
        le_antisymm (not_lt.1 fun hq ↦ hp ((hsupp x).1 hq)) (hq1.1 x)
      simp [hq0]
  have hPstar_ne_top : klDiv Pstar P0 ≠ ⊤ := by
    dsimp only [Pstar, P0, doobPathLaw, doobRates]
    rw [klDiv_jumpPathLaw_controlledRates hR0 hu x₀]
    exact ENNReal.ofReal_ne_top
  have hPstar_toReal : (klDiv Pstar P0).toReal = discreteKL q1 (jumpTerminalMarginal R0 x₀ T) := by
    rw [toReal_klDiv_doobPathLaw hR0 φ x₀, hharm, Real.log_one, sub_zero,
      integral_comp_pathStateAt_eq_sum Pstar T φ]
    simp_rw [hmarg]
    exact hkl_sum
  have hPstar_kl : klDiv Pstar P0 =
      ENNReal.ofReal (discreteKL q1 (jumpTerminalMarginal R0 x₀ T)) := by
    rw [← hPstar_toReal, ENNReal.ofReal_toReal hPstar_ne_top]
  refine ⟨hharm, hmarg, hmap, hPstar_kl, fun Q _ hQ_marg ↦ ?_⟩
  have hQ_int : ∫ γ, φ (pathStateAt γ T) ∂Q = (klDiv Pstar P0).toReal := by
    rw [integral_comp_pathStateAt_eq_sum Q T φ, hPstar_toReal]
    simp_rw [hQ_marg]
    exact hkl_sum
  refine ⟨?_, fun hQ_top ↦ ?_⟩
  · by_cases hQ_top : klDiv Q P0 = ⊤
    · exact hQ_top ▸ le_top
    · have hgd := (gibbs_doob_variational_min_iff hR0 φ x₀ Q hQ_top).1
      rw [hharm, Real.log_one, neg_zero] at hgd
      change (klDiv Q P0).toReal - ∫ γ, φ (pathStateAt γ T) ∂Q ≥ 0 at hgd
      rw [← ENNReal.ofReal_toReal hPstar_ne_top, ← ENNReal.ofReal_toReal hQ_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨fun heq ↦ ?_, fun hQP ↦ by rw [hQP]⟩
    have htr : (klDiv Q P0).toReal = (klDiv Pstar P0).toReal := congrArg ENNReal.toReal heq
    exact (gibbs_doob_variational_min_iff hR0 φ x₀ Q hQ_top).2.1
      (by rw [hharm, Real.log_one, neg_zero]; dsimp only [P0] at htr; linarith)

/-! ### Masked sequence edit-graph reference rates and peptide bridge non-vacuity -/

/-- Reference continuous-time Markov chain rates `R^0_t(x, y)` on masked sequences
`PeptideSeq V L` with masking intensity `λ_t` and token conditionals `r_t(a | x, i)`, using
`VertexGauge.seqUnmask`. -/
def jumpSeqRefRates {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ → ℝ) (r : ℝ → PeptideSeq V L → Fin L → V → ℝ)
    (t : ℝ) (x y : PeptideSeq V L) : ℝ :=
  ∑ i : Fin L, ∑ a : V,
    if x i = none ∧ y = seqUnmask x i a then lam t * r t x i a else 0

theorem jumpSeqRefRates_def {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ → ℝ) (r : ℝ → PeptideSeq V L → Fin L → V → ℝ)
    (t : ℝ) (x y : PeptideSeq V L) :
    jumpSeqRefRates lam r t x y =
      ∑ i : Fin L, ∑ a : V,
        if x i = none ∧ y = seqUnmask x i a then lam t * r t x i a else 0 := by rfl

theorem jumpSeqRefRates_apply_update {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ → ℝ) (r : ℝ → PeptideSeq V L → Fin L → V → ℝ)
    (t : ℝ) {x : PeptideSeq V L} {i : Fin L} (hxi : x i = none) (a : V) :
    jumpSeqRefRates lam r t x (seqUnmask x i a) = lam t * r t x i a := by
  rw [jumpSeqRefRates, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp [hxi]
    · intro b _ hba
      have hne : seqUnmask x i a ≠ seqUnmask x i b := fun h ↦ hba <| Option.some.inj <| by
        simpa using (congrFun h i).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : seqUnmask x i a ≠ seqUnmask x j b := fun h ↦ by
      have hi := congrFun h i
      rw [seqUnmask_same, seqUnmask_ne x b hji.symm, hxi] at hi
      exact Option.some_ne_none a hi
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ i))

/-- Off the unmasking edit graph (`¬ IsEditEdge x y`), `jumpSeqRefRates` vanishes. -/
theorem jumpSeqRefRates_eq_zero_of_not_isEditEdge {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (lam : ℝ → ℝ) (r : ℝ → PeptideSeq V L → Fin L → V → ℝ) (t : ℝ)
    {x y : PeptideSeq V L} (h : ¬ IsEditEdge x y) :
    jumpSeqRefRates lam r t x y = 0 := by
  rw [jumpSeqRefRates_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  have hne : ¬ (x i = none ∧ y = seqUnmask x i a) := fun hia ↦ h (isEditEdge_iff.2 ⟨i, a, hia⟩)
  simp [hne]

theorem isBoundedJumpRate_jumpSeqRefRates {L : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {lam : ℝ → ℝ} {r : ℝ → PeptideSeq V L → Fin L → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hlam_m : Measurable lam) (hr_m : ∀ x i a, Measurable (fun t ↦ r t x i a))
    (hlam_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ lam t) (hlam_bdd : ∃ Λ ≥ 0, ∀ t ∈ Set.Icc 0 T, lam t ≤ Λ)
    (hr_nn : ∀ t ∈ Set.Icc 0 T, ∀ x i a, 0 ≤ r t x i a)
    (hr_le : ∀ t ∈ Set.Icc 0 T, ∀ x i a, r t x i a ≤ 1) :
    IsBoundedJumpRate (jumpSeqRefRates lam r) T := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := hlam_bdd
  refine ⟨hT, fun x y ↦ ?_, fun t ht x y ↦ ?_, fun t _ x ↦ ?_,
    ⟨(L : ℝ) * (Fintype.card V : ℝ) * Λ, by positivity, fun t ht x y ↦ ?_⟩⟩
  · refine Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    by_cases h : x i = none ∧ y = seqUnmask x i a
    · simp only [h, and_self, ↓reduceIte]; exact hlam_m.mul (hr_m x i a)
    · simp only [h, ↓reduceIte]; exact measurable_const
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hlam_nn t ht) (hr_nn t ht x i a)
    · exact le_rfl
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : ¬ (x i = none ∧ x = seqUnmask x i a) := fun ⟨hxi, hx⟩ ↦
      (IsEditEdge.ne ⟨i, a, hxi, hx⟩) rfl
    simp [hne]
  · calc jumpSeqRefRates lam r t x y
        ≤ ∑ _i : Fin L, ∑ _a : V, Λ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ by
          split_ifs
          · exact (mul_le_mul (hΛ t ht) (hr_le t ht x i a) (hr_nn t ht x i a) hΛ0).trans_eq
              (mul_one Λ)
          · exact hΛ0
      _ = (L : ℝ) * (Fintype.card V : ℝ) * Λ := by simp [mul_assoc]

/-- Non-vacuity witness on the genuine masked peptide sequence edit graph
`PeptideSeq AminoAcid 3`: the reference jump rates, Doob control, Doob-transformed rates, and
probability path laws are simultaneously bounded, well-posed, and realize the variational
free-energy minimum. -/
theorem peptideJumpNonVacuity :
    let X := PeptideSeq AminoAcid 3
    let _ : MeasurableSpace X := ⊤
    let lam : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ → X → Fin 3 → AminoAcid → ℝ := fun _ _ _ _ ↦ 1 / 20
    let R0 : ℝ → X → X → ℝ := jumpSeqRefRates lam r
    let φ : X → ℝ := fun x ↦ if x 0 = some 0 then 1 else 0
    let x₀ : X := allMaskedSeq AminoAcid 3
    IsBoundedJumpRate R0 1 ∧
      IsBoundedControl (doobControl R0 φ 1) 1 ∧
      IsProbabilityMeasure (doobPathLaw R0 φ x₀ 1) ∧
      ((klDiv (doobPathLaw R0 φ x₀ 1) (jumpPathLaw R0 x₀ 1)).toReal -
          ∫ γ, φ (pathStateAt γ 1) ∂doobPathLaw R0 φ x₀ 1 =
        - Real.log (doobHarmonic R0 φ 1 x₀ 0)) := by
  intro X _ lam r R0 φ x₀
  have _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have hR0 : IsBoundedJumpRate R0 1 :=
    isBoundedJumpRate_jumpSeqRefRates (L := 3) (V := AminoAcid) (T := 1) zero_le_one
      measurable_const (fun _ _ _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
      ⟨1, zero_le_one, fun _ _ ↦ le_rfl⟩ (fun _ _ _ _ _ ↦ by norm_num)
      (fun _ _ _ _ _ ↦ by norm_num)
  have hu := isBoundedControl_doobControl hR0 φ
  have hRh := isBoundedJumpRate_controlledRates hR0 hu.measurable_control hu.bounded
  have hprob := isProbabilityMeasure_jumpPathLaw hRh x₀
  refine ⟨hR0, hu, hprob, ?_⟩
  rw [toReal_klDiv_doobPathLaw hR0 φ x₀]
  ring

end Papers.arxiv_2610_31361
