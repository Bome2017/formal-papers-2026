module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.EquilibriumSampling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.Martingale.AdaptiveStrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Discrete-Time Equilibrium Sampling Error Estimates (§2.4.2)

This module formalizes Section 2.4.2 (`\label{sec:error_dt_equilibrium}`, lines 417–510) of
`arXiv:2605.10507` under standard Lean axioms (with the $O(\Delta t)$ comparison against
continuous-time asymptotic variance proved in `SamplingError.DiscreteVariance`):

1. Discrete-time trajectory average estimator `discreteTimeEst`, discrete Poisson equation
   `discretePoisson_eq`, martingale difference increments `discreteMartingaleInc`, and telescoping
   martingale decomposition `discreteTimeEst_poisson_martingale_eq`.
2. Almost-sure ergodicity `ae_tendsto_discreteTimeEst_of_isDoeblinMinorized` for arbitrary initial
   distributions under `n₀`-step Doeblin minorization.
3. Algebraic derivation of the Talay–Tubaro invariant-measure weak expansion
   `talayTubaro_algebraic_expansion` from one-step transition operator expansions and Poisson
   equations, together with uniform `O(Δt^α)` error bounds `talayTubaro_eq_expansion_bound`.
4. Finite-horizon `O(1/(N Δt))` bias bound `discreteTimeEst_bias_le`, discrete asymptotic variance
   `discreteAsymptoticVar` and its autocorrelation series representation
   `discreteAsymptoticVar_eq_autocorr_tsum`, Markov chain central limit theorem
   `tendstoInDistribution_discreteTimeEst_of_isDoeblinMinorized`, and asymptotic variance scaling
   limit `tendsto_mul_variance_discreteTimeEst`.

## Source correspondence

* `noneq_review.tex` §2.4.2 (`\label{sec:error_dt_equilibrium}`, L417–510):
  `discreteTimeEst` (`\label{eq:estimator_discrete_time}`, L423),
  `ae_tendsto_discreteTimeEst_of_isDoeblinMinorized` (L427),
  `talayTubaro_algebraic_expansion` (`\label{eq:error_discretised_pi}`, L431–436),
  `talayTubaro_eq_expansion_bound` (L431),
  `discretePoissonSol`, `discretePoisson_eq` (L472),
  `discreteMartingaleInc`, `condExp_discreteMartingaleInc_eq_zero` (L476),
  `discreteTimeEst_poisson_martingale_eq` (L481–484),
  `discreteTimeEst_bias_le` (L486),
  `discreteAsymptoticVar`, `discreteAsymptoticVar_eq_autocorr_tsum` (L488–497),
  `tendstoInDistribution_discreteTimeEst_of_isDoeblinMinorized` (L488),
  `tendsto_mul_variance_discreteTimeEst` (L488).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

section DiscreteTimeError

/-- Discrete-time trajectory average estimator
$\widehat{\varphi}_{N_{\mathrm{iter}},\Delta t} =
N_{\mathrm{iter}}^{-1}\sum_{n=1}^{N_{\mathrm{iter}}} \varphi(x^n)$. -/
noncomputable def discreteTimeEst {E : Type*} (φ : E → ℝ) (N : ℕ) (x : ℕ → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (x n)

/-- Function-level definitional equation for `discreteTimeEst`. -/
theorem discreteTimeEst_def {E : Type*} (φ : E → ℝ) (N : ℕ) :
    discreteTimeEst φ N = fun x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (x n) := by
  rfl

/-- Pointwise evaluation of `discreteTimeEst`. -/
@[simp, grind =]
theorem discreteTimeEst_apply {E : Type*} (φ : E → ℝ) (N : ℕ) (x : ℕ → E) :
    discreteTimeEst φ N x = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (x n) := by
  rfl

/-- Discrete Poisson solution $\Phi_{\Delta t}(x) = \Delta t \cdot \kappa.\mathrm{poissonSolution}
\,\pi_{\Delta t}\,\varphi\,x$ solving $(1 - P_{\Delta t})/\Delta t \, \Phi_{\Delta t} =
\varphi - \int \varphi\,\mathrm{d}\pi_{\Delta t}$. -/
noncomputable def discretePoissonSol {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) (x : E) : ℝ :=
  Δt * κ.poissonSolution π_dt φ x

/-- Function-level definitional equation for `discretePoissonSol`. -/
theorem discretePoissonSol_def {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) :
    discretePoissonSol Δt κ π_dt φ = fun x ↦ Δt * κ.poissonSolution π_dt φ x := by
  rfl

/-- Pointwise evaluation of `discretePoissonSol`. -/
@[simp, grind =]
theorem discretePoissonSol_apply {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) (x : E) :
    discretePoissonSol Δt κ π_dt φ x = Δt * κ.poissonSolution π_dt φ x := by
  rfl

/-- **Discrete Poisson equation**: under $n_0$-step Doeblin minorization,
`Δt⁻¹ * (Φ_{Δt} x - (P_{Δt} Φ_{Δt}) x) = φ x - ∫ y, φ y ∂π_{Δt}`. -/
theorem discretePoisson_eq {E : Type*} [MeasurableSpace E] {Δt : ℝ} (hΔt : Δt ≠ 0)
    {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π_dt : Measure E}
    [IsProbabilityMeasure π_dt] (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀)
    (hε : 0 < ε) (hπ : κ.Invariant π_dt) {φ : E → ℝ} {M : ℝ}
    (hf : Measurable φ) (hf_bdd : ∀ y, |φ y| ≤ M) (x : E) :
    Δt⁻¹ * (discretePoissonSol Δt κ π_dt φ x -
        κ.integralOp (discretePoissonSol Δt κ π_dt φ) x) =
      φ x - ∫ y, φ y ∂π_dt := by
  have hop : κ.integralOp (discretePoissonSol Δt κ π_dt φ) x =
      Δt * κ.integralOp (κ.poissonSolution π_dt φ) x := by
    rw [Kernel.integralOp_apply, Kernel.integralOp_apply]
    exact integral_const_mul Δt _
  rw [discretePoissonSol_apply, hop, ← mul_sub, ← mul_assoc, inv_mul_cancel₀ hΔt, one_mul]
  exact Kernel.poissonSolution_sub_integralOp hD hn₀ hε hπ hf hf_bdd x

/-- Discrete Poisson martingale increment
$M_n(\omega) = \Phi_{\Delta t}(\omega(n+1)) - (P_{\Delta t} \Phi_{\Delta t})(\omega n)$. -/
noncomputable def discreteMartingaleInc {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (Φ_dt : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  Φ_dt (ω (n + 1)) - κ.integralOp Φ_dt (ω n)

/-- Function-level definitional equation for `discreteMartingaleInc`. -/
theorem discreteMartingaleInc_def {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (Φ_dt : E → ℝ) (n : ℕ) :
    discreteMartingaleInc κ Φ_dt n = fun ω ↦ Φ_dt (ω (n + 1)) - κ.integralOp Φ_dt (ω n) := by
  rfl

/-- Pointwise evaluation of `discreteMartingaleInc`. -/
@[simp, grind =]
theorem discreteMartingaleInc_apply {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (Φ_dt : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    discreteMartingaleInc κ Φ_dt n ω = Φ_dt (ω (n + 1)) - κ.integralOp Φ_dt (ω n) := by
  rfl

private lemma condExp_eval_succ_markovChainLaw {E : Type*} [MeasurableSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] (κ : Kernel E E) [IsMarkovKernel κ]
    {ψ : E → ℝ} {B : ℝ} (hψ : Measurable ψ) (hψ_bdd : ∀ x, |ψ x| ≤ B) (n : ℕ) :
    (markovChainLaw μ₀ κ)[fun ω ↦ ψ (ω (n + 1)) | Filtration.piLE n] =ᵐ[markovChainLaw μ₀ κ]
      fun ω ↦ κ.integralOp ψ (ω n) := by
  have hint : Integrable (fun y : ℕ → E ↦ ψ (y 1))
      (markovChainLaw ((κ ^ n : Kernel E E) ∘ₘ μ₀) κ) :=
    Integrable.of_bound (hψ.comp (measurable_pi_apply 1)).aestronglyMeasurable B
      (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd (y 1))
  have hce := Measure.condExp_shift_iterate_markovChainLaw μ₀ κ n hint
  rw [show (fun x : ℕ → E ↦ ψ (((shift E)^[n] x) 1)) = fun ω ↦ ψ (ω (n + 1)) by
    ext ω; rw [shift_iterate_apply, Nat.add_comm]] at hce
  refine hce.trans (.of_forall fun ω ↦ ?_); dsimp only
  have hmap := Measure.markovChainLaw_map_eval (Measure.dirac (ω n)) κ 1
  rw [Measure.dirac_bind (κ ^ 1).measurable, pow_one] at hmap
  rw [Kernel.integralOp_apply, ← hmap, integral_map (measurable_pi_apply 1).aemeasurable
    hψ.aestronglyMeasurable]

/-- Martingale difference property `E[M_n | ℱ_n] = 0` and `E[M_n] = 0` under `markovChainLaw`. -/
theorem condExp_discreteMartingaleInc_eq_zero {E : Type*} [MeasurableSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] (κ : Kernel E E) [IsMarkovKernel κ]
    {Φ_dt : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hΦ : Measurable Φ_dt) (hΦ_bdd : ∀ x, |Φ_dt x| ≤ B)
    (n : ℕ) :
    ((markovChainLaw μ₀ κ)[discreteMartingaleInc κ Φ_dt n | Filtration.piLE n] =ᵐ[
        markovChainLaw μ₀ κ] 0) ∧
      ∫ ω, discreteMartingaleInc κ Φ_dt n ω ∂markovChainLaw μ₀ κ = 0 := by
  set Q := markovChainLaw μ₀ κ
  set h := κ.integralOp Φ_dt
  have hh_meas : Measurable h := κ.measurable_integralOp hΦ
  have hh_bdd : ∀ x, |h x| ≤ B := κ.abs_integralOp_le hB0 hΦ_bdd
  have hsm0 : StronglyMeasurable[Filtration.piLE n] (fun ω : ℕ → E ↦ h (ω n)) :=
    hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE n)
  have hint1 : Integrable (fun ω : ℕ → E ↦ Φ_dt (ω (n + 1))) Q :=
    Integrable.of_bound (hΦ.comp (measurable_pi_apply _)).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hΦ_bdd _)
  have hint0 : Integrable (fun ω : ℕ → E ↦ h (ω n)) Q :=
    Integrable.of_bound (hh_meas.comp (measurable_pi_apply _)).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hh_bdd _)
  have hce_sub := condExp_sub hint1 hint0 (Filtration.piLE n)
  have hce1 := condExp_eval_succ_markovChainLaw (μ₀ := μ₀) κ hΦ hΦ_bdd n
  have hce0 : Q[fun ω ↦ h (ω n) | Filtration.piLE n] =ᵐ[Q] fun ω ↦ h (ω n) :=
    .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ n) hsm0 hint0) ω
  have hce_zero : Q[discreteMartingaleInc κ Φ_dt n | Filtration.piLE n] =ᵐ[Q] 0 := by
    filter_upwards [hce_sub, hce1, hce0] with ω hs h1 h0
    have hs' : Q[fun ω' ↦ Φ_dt (ω' (n + 1)) - h (ω' n) | Filtration.piLE n] ω =
        Q[fun ω' ↦ Φ_dt (ω' (n + 1)) | Filtration.piLE n] ω -
          Q[fun ω' ↦ h (ω' n) | Filtration.piLE n] ω := hs
    rw [discreteMartingaleInc_def]
    change Q[fun ω' ↦ Φ_dt (ω' (n + 1)) - h (ω' n) | Filtration.piLE n] ω = 0
    rw [hs', h1, h0, sub_self]
  refine ⟨hce_zero, ?_⟩
  rw [← integral_condExp (μ := Q) (Filtration.le Filtration.piLE n), integral_congr_ae hce_zero]
  simp only [Pi.zero_apply, integral_zero]

/-- **Discrete Poisson–martingale decomposition**:
`φ̂_{N,Δt} - ∫ φ dπ_{Δt} = (Φ_{Δt}(x¹) - Φ_{Δt}(x^{N+1}))/(N Δt) + (N Δt)⁻¹ ∑_{n=1}^N M_n`. -/
theorem discreteTimeEst_poisson_martingale_eq {E : Type*} [MeasurableSpace E]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (κ : Kernel E E) (π_dt : Measure E) (φ Φ_dt : E → ℝ)
    (hpoisson : ∀ x, Δt⁻¹ * (Φ_dt x - κ.integralOp Φ_dt x) = φ x - ∫ y, φ y ∂π_dt)
    {N : ℕ} (hN : N ≠ 0) (ω : ℕ → E) :
    discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt =
      (Φ_dt (ω 1) - Φ_dt (ω (N + 1))) / ((N : ℝ) * Δt) +
        ((N : ℝ) * Δt)⁻¹ * ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hsum_mean : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (φ (ω n) - ∫ y, φ y ∂π_dt) =
      discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt := by
    rw [discreteTimeEst_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hterm (n : ℕ) : φ (ω n) - ∫ y, φ y ∂π_dt =
      Δt⁻¹ * ((Φ_dt (ω n) - Φ_dt (ω (n + 1))) + discreteMartingaleInc κ Φ_dt n ω) := by
    rw [← hpoisson (ω n), discreteMartingaleInc_apply]; ring
  have htele : ∑ n ∈ Finset.Icc 1 N, (Φ_dt (ω n) - Φ_dt (ω (n + 1))) =
      Φ_dt (ω 1) - Φ_dt (ω (N + 1)) := by
    have hshift : ∑ n ∈ Finset.Icc 1 N, (Φ_dt (ω n) - Φ_dt (ω (n + 1))) =
        ∑ k ∈ Finset.range N, (Φ_dt (ω (k + 1)) - Φ_dt (ω ((k + 1) + 1))) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
        rw [Nat.sub_add_cancel hn1]
    rw [hshift, Finset.sum_range_sub' (fun k ↦ Φ_dt (ω (k + 1)))]
  rw [← hsum_mean]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, htele]
  field_simp [hN_pos.ne', hΔt]

/-- **Discrete almost-sure ergodicity**: under `n₀`-step Doeblin minorization, `discreteTimeEst`
converges almost surely under `markovChainLaw μ₀ κ` to `∫ φ dπ_{Δt}` for any initial probability
measure `μ₀` and bounded measurable observable `φ`. -/
theorem ae_tendsto_discreteTimeEst_of_isDoeblinMinorized
    {E : Type*} [MeasurableSpace E] {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π_dt : Measure E} [IsProbabilityMeasure π_dt]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π_dt)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    {φ : E → ℝ} {M : ℝ} (hf : Measurable φ) (hf_bdd : ∀ y, |φ y| ≤ M) :
    ∀ᵐ ω ∂markovChainLaw μ₀ κ,
      Tendsto (fun N : ℕ ↦ discreteTimeEst φ N ω) atTop (𝓝 (∫ y, φ y ∂π_dt)) := by
  set Q := markovChainLaw μ₀ κ
  let Φ₁ : E → ℝ := discretePoissonSol 1 κ π_dt φ
  have hΦ_meas : Measurable Φ₁ :=
    measurable_const.mul (Kernel.measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd)
  obtain ⟨B, hB0, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  have hΦ_bdd (x : E) : |Φ₁ x| ≤ B := by
    simpa [Φ₁, discretePoissonSol_apply] using hg_bdd x
  have hh_meas : Measurable (κ.integralOp Φ₁) := κ.measurable_integralOp hΦ_meas
  have hh_bdd (x : E) : |κ.integralOp Φ₁ x| ≤ B := κ.abs_integralOp_le hB0 hΦ_bdd x
  let ℱ₁ : Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ ‹MeasurableSpace E›)) :=
    ⟨fun k ↦ Filtration.piLE (k + 1),
      fun _ _ h ↦ Filtration.piLE.mono (Nat.add_le_add_right h 1),
      fun k ↦ Filtration.piLE.le (k + 1)⟩
  let e : ℕ → (ℕ → E) → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => discreteMartingaleInc κ Φ₁ (k + 1) ω
  have he_abs (k : ℕ) (ω : ℕ → E) : |e (k + 1) ω| ≤ 2 * B := by
    dsimp only [e]; rw [discreteMartingaleInc_apply]
    exact (abs_sub _ _).trans (by linarith [hΦ_bdd (ω (k + 2)), hh_bdd (ω (k + 1))])
  have he_sm (k : ℕ) : StronglyMeasurable[ℱ₁ (k + 1)] (e (k + 1)) := by
    change StronglyMeasurable[Filtration.piLE (k + 2)] (discreteMartingaleInc κ Φ₁ (k + 1))
    exact (hΦ_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (k + 2))).sub
      ((hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (k + 1))).mono
        (Filtration.piLE.mono (Nat.le_succ (k + 1))))
  have he_L2 (k : ℕ) : MemLp (e (k + 1)) 2 Q :=
    MemLp.of_bound ((he_sm k).mono (ℱ₁.le (k + 1))).aestronglyMeasurable (2 * B)
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using he_abs k ω)
  have he_cond (k : ℕ) : Q[e (k + 1) | ℱ₁ k] =ᵐ[Q] 0 :=
    (condExp_discreteMartingaleInc_eq_zero (μ₀ := μ₀) κ hB0 hΦ_meas hΦ_bdd (k + 1)).1
  have he_bdd : ∀ᵐ ω ∂Q, ∃ C : ℝ, ∀ k : ℕ, Q[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ₁ k] ω ≤ C := by
    have hall : ∀ k : ℕ, ∀ᵐ ω ∂Q, Q[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ₁ k] ω ≤ (2 * B) ^ 2 := by
      intro k
      have hmono := condExp_mono (m := ℱ₁ k) (μ := Q) (he_L2 k).integrable_sq
        (integrable_const ((2 * B) ^ 2)) (.of_forall fun ω' ↦ by
          dsimp only; rw [← sq_abs (e (k + 1) ω')]
          exact pow_le_pow_left₀ (abs_nonneg _) (he_abs k ω') 2)
      filter_upwards [hmono] with ω hω
      rw [condExp_const (ℱ₁.le k) ((2 * B) ^ 2)] at hω
      exact hω
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    exact ⟨(2 * B) ^ 2, hω⟩
  have hslln := ae_tendsto_inv_mul_sum_Icc_mul_zero (ℱ := ℱ₁) (P := Q) (e := e)
    he_sm he_L2 he_cond he_bdd (Z := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩)
  have hpoisson := discretePoisson_eq one_ne_zero hD hn₀ hε hπ hf hf_bdd
  filter_upwards [hslln] with ω hs
  have hbdry : Tendsto (fun N : ℕ ↦ (Φ₁ (ω 1) - Φ₁ (ω (N + 1))) / (N : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (?_ : ∀ᶠ N : ℕ in atTop,
        ‖(Φ₁ (ω 1) - Φ₁ (ω (N + 1))) / (N : ℝ)‖ ≤ (2 * B) / (N : ℝ))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hΦ_bdd (ω 1), hΦ_bdd (ω (N + 1))])) hN_pos.le
  have hmart_lim : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ₁ n ω) atTop (𝓝 0) := by
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [e]
  have hsub_lim : Tendsto (fun N : ℕ ↦ discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun N : ℕ ↦
        (Φ₁ (ω 1) - Φ₁ (ω (N + 1))) / (N : ℝ) +
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ₁ n ω) atTop (𝓝 0) := by
      simpa only [add_zero] using hbdry.add hmart_lim
    refine hsum0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hd := discreteTimeEst_poisson_martingale_eq one_ne_zero κ π_dt φ Φ₁ hpoisson
      (by omega : N ≠ 0) ω
    simpa only [mul_one] using hd.symm
  simpa only [sub_add_cancel, zero_add] using hsub_lim.add_const (∫ y, φ y ∂π_dt)

/-- **Algebraic Talay–Tubaro weak expansion of the discrete invariant measure**: if `π_{Δt}` is
`P_{Δt}`-invariant (`∫ (P_{Δt} Φ) dπ_{Δt} = ∫ Φ dπ_{Δt}`), `Φ` solves the continuous Poisson
equation `-L₀ Φ = φ - ∫ φ dπ`, the one-step transition operator admits the expansion
`P_{Δt} Φ = Φ + Δt * L₀ Φ + Δt ^ (α + 1) * L_lead Φ + Δt ^ (α + 2) * ρ_{Δt}`, and `f_{α+1}`
satisfies the weighted adjoint identity `∫ (L_lead Φ) dπ = ∫ φ f_{α+1} dπ`, then subtracting `Φ`,
integrating against `π_{Δt}`, and dividing by `Δt > 0` yields
`∫ φ dπ_{Δt} = ∫ φ dπ + Δt ^ α * ∫ φ f_{α+1} dπ + Δt ^ (α + 1) * R_{φ, Δt}` with uniformly bounded
remainder `|R_{φ, Δt}| ≤ C_lead + C_rem`. -/
theorem talayTubaro_algebraic_expansion {E : Type*} [MeasurableSpace E]
    {π : Measure E} {π_dt : ℝ → Measure E}
    {P_dt : ℝ → (E → ℝ) → E → ℝ} {L₀ L_lead : (E → ℝ) → E → ℝ}
    {ρ_dt : ℝ → E → ℝ} {φ Φ f_corr : E → ℝ}
    {α : ℕ} {C_lead C_rem Δt₀ : ℝ}
    (hπ_dt : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → IsProbabilityMeasure (π_dt Δt))
    (hpoisson : ∀ x, -L₀ Φ x = φ x - ∫ y, φ y ∂π)
    (hop_exp : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → ∀ x,
      P_dt Δt Φ x =
        Φ x + Δt * L₀ Φ x + Δt ^ (α + 1) * L_lead Φ x + Δt ^ (α + 2) * ρ_dt Δt x)
    (hinv : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → ∫ x, P_dt Δt Φ x ∂(π_dt Δt) = ∫ x, Φ x ∂(π_dt Δt))
    (hΦ_int : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → Integrable Φ (π_dt Δt))
    (hφ_int : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → Integrable φ (π_dt Δt))
    (hlead_int : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → Integrable (L_lead Φ) (π_dt Δt))
    (hρ_int : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → Integrable (ρ_dt Δt) (π_dt Δt))
    (hadj : ∫ x, L_lead Φ x ∂π = ∫ x, φ x * f_corr x ∂π)
    (hlead_diff : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      |(∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π| ≤ C_lead * Δt)
    (hρ_bdd : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → |∫ x, ρ_dt Δt x ∂(π_dt Δt)| ≤ C_rem) :
    ∃ R_rem : ℝ → ℝ,
      (∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
        ∫ x, φ x ∂(π_dt Δt) =
          ∫ x, φ x ∂π + Δt ^ α * ∫ x, φ x * f_corr x ∂π + Δt ^ (α + 1) * R_rem Δt) ∧
      (∀ Δt, 0 < Δt → Δt ≤ Δt₀ → |R_rem Δt| ≤ C_lead + C_rem) := by
  let R_rem : ℝ → ℝ := fun Δt ↦
    ((∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π) / Δt + ∫ x, ρ_dt Δt x ∂(π_dt Δt)
  refine ⟨R_rem, fun Δt hΔt hle ↦ ?_, fun Δt hΔt hle ↦ ?_⟩
  · have : IsProbabilityMeasure (π_dt Δt) := hπ_dt Δt hΔt hle
    have hL₀_eq : L₀ Φ = fun x ↦ (∫ y, φ y ∂π) - φ x := by
      ext x; linarith [hpoisson x]
    have hL₀_int : Integrable (L₀ Φ) (π_dt Δt) := by
      rw [hL₀_eq]; exact (integrable_const _).sub (hφ_int Δt hΔt hle)
    have hRHS_eq : P_dt Δt Φ = fun x ↦
        (Φ x + Δt * L₀ Φ x) + (Δt ^ (α + 1) * L_lead Φ x + Δt ^ (α + 2) * ρ_dt Δt x) := by
      ext x; rw [hop_exp Δt hΔt hle x]; ring
    have hint_P : ∫ x, P_dt Δt Φ x ∂(π_dt Δt) =
        ∫ x, Φ x ∂(π_dt Δt) + Δt * ((∫ y, φ y ∂π) - ∫ x, φ x ∂(π_dt Δt)) +
          Δt ^ (α + 1) * ∫ x, L_lead Φ x ∂(π_dt Δt) +
          Δt ^ (α + 2) * ∫ x, ρ_dt Δt x ∂(π_dt Δt) := by
      rw [hRHS_eq]
      dsimp only
      rw [integral_add
          (f := fun x ↦ Φ x + Δt * L₀ Φ x)
          (g := fun x ↦ Δt ^ (α + 1) * L_lead Φ x + Δt ^ (α + 2) * ρ_dt Δt x)
          ((hΦ_int Δt hΔt hle).add (hL₀_int.const_mul Δt))
          (((hlead_int Δt hΔt hle).const_mul _).add ((hρ_int Δt hΔt hle).const_mul _)),
        integral_add (f := Φ) (g := fun x ↦ Δt * L₀ Φ x)
          (hΦ_int Δt hΔt hle) (hL₀_int.const_mul Δt),
        integral_add
          (f := fun x ↦ Δt ^ (α + 1) * L_lead Φ x) (g := fun x ↦ Δt ^ (α + 2) * ρ_dt Δt x)
          ((hlead_int Δt hΔt hle).const_mul _) ((hρ_int Δt hΔt hle).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      have hint_L₀ : ∫ x, L₀ Φ x ∂(π_dt Δt) = (∫ y, φ y ∂π) - ∫ x, φ x ∂(π_dt Δt) := by
        rw [hL₀_eq, integral_sub (integrable_const _) (hφ_int Δt hΔt hle),
          integral_const, probReal_univ, one_smul]
      rw [hint_L₀]; ring
    have hzero : Δt * ((∫ x, φ x ∂(π_dt Δt)) - ∫ y, φ y ∂π) =
        Δt ^ (α + 1) * ∫ x, L_lead Φ x ∂(π_dt Δt) +
          Δt ^ (α + 2) * ∫ x, ρ_dt Δt x ∂(π_dt Δt) := by
      linarith [hinv Δt hΔt hle, hint_P]
    have hdiv : (∫ x, φ x ∂(π_dt Δt)) - ∫ y, φ y ∂π =
        Δt ^ α * ∫ x, L_lead Φ x ∂(π_dt Δt) +
          Δt ^ (α + 1) * ∫ x, ρ_dt Δt x ∂(π_dt Δt) := by
      have h1 : Δt * ((∫ x, φ x ∂(π_dt Δt)) - ∫ y, φ y ∂π) =
          Δt * (Δt ^ α * ∫ x, L_lead Φ x ∂(π_dt Δt) +
            Δt ^ (α + 1) * ∫ x, ρ_dt Δt x ∂(π_dt Δt)) := by
        rw [hzero]; simp only [pow_succ']; ring
      exact mul_left_cancel₀ hΔt.ne' h1
    dsimp only [R_rem]
    rw [← hadj]
    have hsplit_R : Δt ^ (α + 1) *
        (((∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π) / Δt +
          ∫ x, ρ_dt Δt x ∂(π_dt Δt)) =
        Δt ^ α * ((∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π) +
          Δt ^ (α + 1) * ∫ x, ρ_dt Δt x ∂(π_dt Δt) := by
      rw [pow_succ']; field_simp [hΔt.ne']
    linarith
  · dsimp only [R_rem]
    calc |((∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π) / Δt +
            ∫ x, ρ_dt Δt x ∂(π_dt Δt)|
        ≤ |((∫ x, L_lead Φ x ∂(π_dt Δt)) - ∫ x, L_lead Φ x ∂π) / Δt| +
            |∫ x, ρ_dt Δt x ∂(π_dt Δt)| := abs_add_le _ _
      _ ≤ C_lead + C_rem := by
          refine add_le_add ?_ (hρ_bdd Δt hΔt hle)
          rw [abs_div, abs_of_pos hΔt, div_le_iff₀ hΔt]
          exact hlead_diff Δt hΔt hle

/-- **Talay–Tubaro equilibrium invariant-measure error bound**:
`|\int φ dπ_{Δt} - \int φ dπ| ≤ (|\int φ f_{α+1} dπ| + max C 0 * Δt₀) Δt^α` and `=O(Δt^α)`. -/
theorem talayTubaro_eq_expansion_bound {E : Type*} [MeasurableSpace E]
    {π : Measure E} {π_dt : ℝ → Measure E} {φ f_corr : E → ℝ} {R_rem : ℝ → ℝ}
    {α : ℕ} {C Δt₀ : ℝ} (hΔt₀ : 0 < Δt₀)
    (hexp : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      ∫ x, φ x ∂(π_dt Δt) =
        ∫ x, φ x ∂π + Δt ^ α * ∫ x, φ x * f_corr x ∂π + Δt ^ (α + 1) * R_rem Δt)
    (hrem : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → |R_rem Δt| ≤ C) :
    (∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      |∫ x, φ x ∂(π_dt Δt) - ∫ x, φ x ∂π| ≤
        (|∫ x, φ x * f_corr x ∂π| + max C 0 * Δt₀) * Δt ^ α) ∧
      (fun Δt : ℝ ↦ ∫ x, φ x ∂(π_dt Δt) - ∫ x, φ x ∂π) =O[𝓝[>] (0 : ℝ)]
        fun Δt : ℝ ↦ Δt ^ α := by
  let K : ℝ := |∫ x, φ x * f_corr x ∂π| + max C 0 * Δt₀
  have hbd : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ → |∫ x, φ x ∂(π_dt Δt) - ∫ x, φ x ∂π| ≤ K * Δt ^ α := by
    intro Δt h1 h2
    have hdiff : ∫ x, φ x ∂(π_dt Δt) - ∫ x, φ x ∂π =
        Δt ^ α * ∫ x, φ x * f_corr x ∂π + Δt ^ (α + 1) * R_rem Δt := by
      linarith [hexp Δt h1 h2]
    rw [hdiff]
    have hpow : Δt ^ (α + 1) = Δt * Δt ^ α := by rw [pow_succ']
    calc |Δt ^ α * ∫ x, φ x * f_corr x ∂π + Δt ^ (α + 1) * R_rem Δt|
        ≤ |Δt ^ α * ∫ x, φ x * f_corr x ∂π| + |Δt ^ (α + 1) * R_rem Δt| := abs_add_le _ _
      _ = Δt ^ α * |∫ x, φ x * f_corr x ∂π| + Δt * Δt ^ α * |R_rem Δt| := by
          rw [abs_mul, abs_mul, hpow, abs_of_nonneg (pow_nonneg h1.le _),
            abs_of_nonneg (mul_nonneg h1.le (pow_nonneg h1.le _))]
      _ ≤ Δt ^ α * |∫ x, φ x * f_corr x ∂π| + Δt₀ * Δt ^ α * max C 0 := by
          gcongr
          exact (hrem Δt h1 h2).trans (le_max_left C 0)
      _ = K * Δt ^ α := by dsimp only [K]; ring
  refine ⟨hbd, Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT hΔt₀] with Δt hΔt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hΔt.1.le _)]
  exact hbd Δt hΔt.1 hΔt.2.le

/-- **Finite-$N$ bias identity and $O(1/(N Δt))$ bound** for `discreteTimeEst`. -/
theorem discreteTimeEst_bias_le {E : Type*} [MeasurableSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {Δt : ℝ} (hΔt : 0 < Δt)
    (κ : Kernel E E) [IsMarkovKernel κ] (π_dt : Measure E)
    {φ Φ_dt : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hΦ : Measurable Φ_dt)
    (hΦ_bdd : ∀ x, |Φ_dt x| ≤ B)
    (hpoisson : ∀ x, Δt⁻¹ * (Φ_dt x - κ.integralOp Φ_dt x) = φ x - ∫ y, φ y ∂π_dt)
    {N : ℕ} (hN : N ≠ 0) :
    ((∫ ω, discreteTimeEst φ N ω ∂markovChainLaw μ₀ κ) - ∫ y, φ y ∂π_dt =
        ((∫ ω, Φ_dt (ω 1) ∂markovChainLaw μ₀ κ) -
          ∫ ω, Φ_dt (ω (N + 1)) ∂markovChainLaw μ₀ κ) / ((N : ℝ) * Δt)) ∧
      |(∫ ω, discreteTimeEst φ N ω ∂markovChainLaw μ₀ κ) - ∫ y, φ y ∂π_dt| ≤
        2 * B / ((N : ℝ) * Δt) := by
  set Q := markovChainLaw μ₀ κ
  have hΦ_eval_int (k : ℕ) : Integrable (fun ω : ℕ → E ↦ Φ_dt (ω k)) Q :=
    Integrable.of_bound (hΦ.comp (measurable_pi_apply k)).aestronglyMeasurable B
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hΦ_bdd (ω k))
  have hh_meas : Measurable (κ.integralOp Φ_dt) := κ.measurable_integralOp hΦ
  have hh_bdd : ∀ x, |κ.integralOp Φ_dt x| ≤ B := κ.abs_integralOp_le hB0 hΦ_bdd
  have hM_int (n : ℕ) : Integrable (discreteMartingaleInc κ Φ_dt n) Q :=
    (hΦ_eval_int (n + 1)).sub
      (Integrable.of_bound (hh_meas.comp (measurable_pi_apply n)).aestronglyMeasurable B
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hh_bdd (ω n)))
  have hM_zero (n : ℕ) : ∫ ω, discreteMartingaleInc κ Φ_dt n ω ∂Q = 0 :=
    (condExp_discreteMartingaleInc_eq_zero κ hB0 hΦ hΦ_bdd n).2
  have hdecomp : ∀ ω, discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt =
      (Φ_dt (ω 1) - Φ_dt (ω (N + 1))) / ((N : ℝ) * Δt) +
        ((N : ℝ) * Δt)⁻¹ * ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω :=
    discreteTimeEst_poisson_martingale_eq hΔt.ne' κ π_dt φ Φ_dt hpoisson hN
  have hφ_meas : Measurable φ := by
    have heq : φ = fun x ↦ Δt⁻¹ * (Φ_dt x - κ.integralOp Φ_dt x) + ∫ y, φ y ∂π_dt := by
      ext x; linarith [hpoisson x]
    rw [heq]; exact (measurable_const.mul (hΦ.sub hh_meas)).add measurable_const
  have hφ_bdd : ∀ x, |φ x| ≤ Δt⁻¹ * (2 * B) + |∫ y, φ y ∂π_dt| := fun x ↦ by
    have h1 : φ x = Δt⁻¹ * (Φ_dt x - κ.integralOp Φ_dt x) + ∫ y, φ y ∂π_dt := by
      linarith [hpoisson x]
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hΔt)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hΦ_bdd x, hh_bdd x]))
      (inv_pos.mpr hΔt).le
  have hest_int : Integrable (fun ω : ℕ → E ↦ discreteTimeEst φ N ω) Q :=
    (integrable_finsetSum (Finset.Icc 1 N) fun n _ ↦
      Integrable.of_bound (hφ_meas.comp (measurable_pi_apply n)).aestronglyMeasurable
        (Δt⁻¹ * (2 * B) + |∫ y, φ y ∂π_dt|)
        (.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, Function.comp_apply] using hφ_bdd (ω n))).const_mul _
  have heq_mean : (∫ ω, discreteTimeEst φ N ω ∂Q) - ∫ y, φ y ∂π_dt =
      ((∫ ω, Φ_dt (ω 1) ∂Q) - ∫ ω, Φ_dt (ω (N + 1)) ∂Q) / ((N : ℝ) * Δt) := by
    rw [← show ∫ _ : ℕ → E, ∫ y, φ y ∂π_dt ∂Q = ∫ y, φ y ∂π_dt by simp [probReal_univ]]
    rw [← integral_sub hest_int (integrable_const _)]
    simp_rw [hdecomp]
    rw [integral_add
        (f := fun ω ↦ (Φ_dt (ω 1) - Φ_dt (ω (N + 1))) / ((N : ℝ) * Δt))
        (g := fun ω ↦ ((N : ℝ) * Δt)⁻¹ * ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω)
        (((hΦ_eval_int 1).sub (hΦ_eval_int (N + 1))).div_const _)
        ((integrable_finsetSum (Finset.Icc 1 N) fun n _ ↦ hM_int n).const_mul _),
      integral_const_mul, integral_finsetSum (Finset.Icc 1 N) fun n _ ↦ hM_int n]
    simp_rw [hM_zero, Finset.sum_const_zero, mul_zero, add_zero, integral_div]
    rw [integral_sub (f := fun ω : ℕ → E ↦ Φ_dt (ω 1)) (g := fun ω : ℕ → E ↦ Φ_dt (ω (N + 1)))
      (hΦ_eval_int 1) (hΦ_eval_int (N + 1))]
  refine ⟨heq_mean, ?_⟩
  rw [heq_mean, abs_div, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔt.le)]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hΔt.le)
  calc |(∫ ω, Φ_dt (ω 1) ∂Q) - ∫ ω, Φ_dt (ω (N + 1)) ∂Q|
      ≤ |∫ ω, Φ_dt (ω 1) ∂Q| + |∫ ω, Φ_dt (ω (N + 1)) ∂Q| := abs_sub _ _
    _ ≤ (∫ ω, |Φ_dt (ω 1)| ∂Q) + ∫ ω, |Φ_dt (ω (N + 1))| ∂Q := by
        gcongr
        · simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω : ℕ → E ↦ Φ_dt (ω 1))
        · simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω : ℕ → E ↦ Φ_dt (ω (N + 1)))
    _ ≤ B + B := by
        gcongr
        · exact (integral_mono (hΦ_eval_int 1).abs (integrable_const B) fun ω ↦ hΦ_bdd _).trans_eq
            (by simp [probReal_univ])
        · exact (integral_mono (hΦ_eval_int (N + 1)).abs (integrable_const B) fun ω ↦
            hΦ_bdd _).trans_eq (by simp [probReal_univ])
    _ = 2 * B := by ring

/-- Discrete-time asymptotic variance $v_{\varphi,\Delta t} = \Delta t \cdot
\kappa.\mathrm{asymptoticVariance}\,\pi_{\Delta t}\,\varphi$. -/
noncomputable def discreteAsymptoticVar {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) : ℝ :=
  Δt * κ.asymptoticVariance π_dt φ

/-- Function-level definitional equation for `discreteAsymptoticVar`. -/
theorem discreteAsymptoticVar_def {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) :
    discreteAsymptoticVar Δt κ π_dt φ = Δt * κ.asymptoticVariance π_dt φ := by
  rfl

/-- Pointwise evaluation of `discreteAsymptoticVar`. -/
@[simp, grind =]
theorem discreteAsymptoticVar_apply {E : Type*} [MeasurableSpace E] (Δt : ℝ)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) :
    discreteAsymptoticVar Δt κ π_dt φ = Δt * κ.asymptoticVariance π_dt φ := by
  rfl

/-- Nonnegativity of `discreteAsymptoticVar` for `Δt ≥ 0`. -/
theorem discreteAsymptoticVar_nonneg {E : Type*} [MeasurableSpace E] {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (κ : Kernel E E) (π_dt : Measure E) (φ : E → ℝ) :
    0 ≤ discreteAsymptoticVar Δt κ π_dt φ :=
  mul_nonneg hΔt (κ.asymptoticVariance_nonneg π_dt φ)

private lemma integrable_of_bounded' {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd y)

/-- **Autocorrelation series expansion of `discreteAsymptoticVar`**:
`v_{φ,Δt} = Δt ∫ (Π_{Δt} φ)² dπ_{Δt} + 2 Δt ∑_{n=1}^∞ ∫ (Π_{Δt} φ)(x) (P_{Δt}^n (Π_{Δt} φ))(x)
dπ_{Δt}(x)`. -/
theorem discreteAsymptoticVar_eq_autocorr_tsum {E : Type*} [MeasurableSpace E]
    (Δt : ℝ) {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π_dt : Measure E} [IsProbabilityMeasure π_dt]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π_dt)
    {φ : E → ℝ} {M : ℝ} (hf : Measurable φ) (hf_bdd : ∀ y, |φ y| ≤ M) :
    discreteAsymptoticVar Δt κ π_dt φ =
      Δt * ∫ x, (centeringProj π_dt φ x) ^ 2 ∂π_dt +
        2 * Δt * ∑' n : ℕ, ∫ x,
          centeringProj π_dt φ x * ((κ ^ (n + 1)).integralOp (centeringProj π_dt φ) x) ∂π_dt := by
  let φ₀ : E → ℝ := centeringProj π_dt φ
  have hφ₀_eq : φ₀ = fun y ↦ φ y - ∫ z, φ z ∂π_dt := funext fun y ↦ centeringProj_apply π_dt φ y
  let g : E → ℝ := κ.poissonSolution π_dt φ
  have hφ₀_meas : Measurable φ₀ := by rw [hφ₀_eq]; exact hf.sub measurable_const
  let M₀ : ℝ := max M 0 + |∫ y, φ y ∂π_dt|
  have hM₀_nn : 0 ≤ M₀ := add_nonneg (le_max_right M 0) (abs_nonneg _)
  have hφ₀_bdd : ∀ x, |φ₀ x| ≤ M₀ := fun x ↦ by
    dsimp only [φ₀]; rw [centeringProj_apply]
    exact (abs_sub _ _).trans (add_le_add ((hf_bdd x).trans (le_max_left M 0)) le_rfl)
  have hg_meas : Measurable g := Kernel.measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd
  obtain ⟨B, hB0, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  have hvar_sub := Kernel.asymptoticVariance_eq_sub hD hn₀ hε hπ hf hf_bdd
  have hPg_eq : ∀ x, κ.integralOp g x = g x - φ₀ x := fun x ↦ by
    have hp := Kernel.poissonSolution_sub_integralOp hD hn₀ hε hπ hf hf_bdd x
    dsimp only [g, φ₀]; rw [centeringProj_apply]; linarith
  have hgsq_int : Integrable (fun x ↦ g x ^ 2) π_dt :=
    integrable_of_bounded' (hg_meas.pow_const 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2
  have hφ₀g_int : Integrable (fun x ↦ 2 * (φ₀ x * g x)) π_dt :=
    integrable_of_bounded' (measurable_const.mul (hφ₀_meas.mul hg_meas)) fun x ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hφ₀_bdd x) (hg_bdd x) (abs_nonneg _) hM₀_nn)
        zero_le_two
  have hφ₀sq_int : Integrable (fun x ↦ φ₀ x ^ 2) π_dt :=
    integrable_of_bounded' (hφ₀_meas.pow_const 2) fun x ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ₀_bdd x) 2
  have hvar_gφ : κ.asymptoticVariance π_dt φ =
      2 * ∫ x, φ₀ x * g x ∂π_dt - ∫ x, φ₀ x ^ 2 ∂π_dt := by
    have hPgsq_int : Integrable (fun x ↦ κ.integralOp g x ^ 2) π_dt :=
      integrable_of_bounded' ((κ.measurable_integralOp hg_meas).pow_const 2) fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (κ.abs_integralOp_le hB0 hg_bdd x) 2
    rw [hvar_sub, ← integral_sub hgsq_int hPgsq_int]
    have hrew2 : (fun x ↦ g x ^ 2 - κ.integralOp g x ^ 2) =
        fun x ↦ 2 * (φ₀ x * g x) - φ₀ x ^ 2 := by
      ext x; rw [hPg_eq x]; ring
    rw [integral_congr_ae (.of_forall fun x ↦ congrFun hrew2 x),
      integral_sub hφ₀g_int hφ₀sq_int, integral_const_mul]
  obtain ⟨C, _, r, hr0, hr1, hgeom⟩ :=
    Kernel.exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd
  let F : ℕ → E → ℝ := fun n x ↦ φ₀ x * ((κ ^ n).integralOp φ₀ x)
  have hF_meas (n : ℕ) : Measurable (F n) :=
    hφ₀_meas.mul ((κ ^ n).measurable_integralOp hφ₀_meas)
  have hF_bdd (n : ℕ) (x : E) : |F n x| ≤ M₀ * C * r ^ n := by
    rw [abs_mul, mul_assoc]
    have hg_n := hgeom n x
    rw [← hφ₀_eq] at hg_n
    exact mul_le_mul (hφ₀_bdd x) hg_n (abs_nonneg _) hM₀_nn
  have hF_int (n : ℕ) : Integrable (F n) π_dt := integrable_of_bounded' (hF_meas n) (hF_bdd n)
  have hF_sum : Summable fun n ↦ ∫ x, ‖F n x‖ ∂π_dt :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (integral_mono (hF_int n).norm (integrable_const _) fun x ↦ by
        simpa only [Real.norm_eq_abs] using hF_bdd n x).trans_eq (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (M₀ * C))
  have hg_series : (fun x ↦ φ₀ x * g x) = fun x ↦ ∑' n : ℕ, F n x := by
    ext x
    have hg_eq : g x = ∑' n : ℕ, (κ ^ n).integralOp φ₀ x := by
      simpa only [g, hφ₀_eq] using Kernel.poissonSolution_apply κ π_dt φ x
    rw [hg_eq]
    have hsum_x := Kernel.summable_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd x
    rw [← hφ₀_eq] at hsum_x
    exact (hsum_x.tsum_mul_left (φ₀ x)).symm
  have hint_tsum : ∫ x, φ₀ x * g x ∂π_dt = ∑' n : ℕ, ∫ x, F n x ∂π_dt := by
    rw [hg_series]
    refine integral_tsum (fun n ↦ (hF_int n).aestronglyMeasurable) ?_
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hsum_int : Summable fun n : ℕ ↦ ∫ x, F n x ∂π_dt :=
    Summable.of_norm_bounded hF_sum fun n ↦ by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (F n)
  have hsplit := hsum_int.tsum_eq_zero_add
  have hF0 : ∫ x, F 0 x ∂π_dt = ∫ x, φ₀ x ^ 2 ∂π_dt := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [F, Kernel.integralOp_pow_zero κ hφ₀_meas x, sq]
  rw [discreteAsymptoticVar_apply, hvar_gφ, hint_tsum, hsplit, hF0]
  ring

/-- **Markov chain central limit theorem for `discreteTimeEst`** via
`ProbabilityTheory.Kernel.tendstoInDistribution_Icc_of_isDoeblinMinorized`. -/
theorem tendstoInDistribution_discreteTimeEst_of_isDoeblinMinorized
    {E : Type*} [MeasurableSpace E] {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π_dt μ₀ : Measure E}
    [IsProbabilityMeasure π_dt] [IsProbabilityMeasure μ₀]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π_dt)
    {φ : E → ℝ} {M : ℝ} (hf : Measurable φ) (hf_bdd : ∀ y, |φ y| ≤ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨discreteAsymptoticVar Δt κ π_dt φ,
        discreteAsymptoticVar_nonneg hΔt κ π_dt φ⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → E) ↦
        Real.sqrt ((N : ℝ) * Δt) * (discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  let σ₀ : NNReal := ⟨κ.asymptoticVariance π_dt φ, κ.asymptoticVariance_nonneg π_dt φ⟩
  rcases eq_or_lt_of_le hΔt with rfl | hΔt_pos
  · simp only [mul_zero, Real.sqrt_zero, zero_mul]
    have hZ_var0 : (⟨discreteAsymptoticVar 0 κ π_dt φ,
        discreteAsymptoticVar_nonneg hΔt κ π_dt φ⟩ : NNReal) = (0 : NNReal) :=
      Subtype.ext (by simp [discreteAsymptoticVar_apply])
    have hZ_dirac : P'.map Z = Measure.dirac 0 := by
      rw [hZ.map_eq, hZ_var0, gaussianReal_zero_var]
    have hmap : ∀ _ : ℕ, (markovChainLaw μ₀ κ).map (fun _ : ℕ → E ↦ (0 : ℝ)) = Measure.dirac 0 :=
      fun _ ↦ by rw [Measure.map_const, measure_univ, one_smul]
    refine ⟨fun _ ↦ measurable_const.aemeasurable, hZ.aemeasurable, ?_⟩
    have hpm : (fun n : ℕ ↦ (⟨(markovChainLaw μ₀ κ).map (fun _ : ℕ → E ↦ (0 : ℝ)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) = fun _ ↦ ⟨P'.map Z, inferInstance⟩ := funext fun n ↦
      Subtype.ext ((hmap n).trans hZ_dirac.symm)
    rw [hpm]
    exact tendsto_const_nhds
  · have hZ_scale : HasLaw (fun ω' ↦ (Real.sqrt Δt)⁻¹ * Z ω')
        (gaussianReal 0 σ₀) P' := by
      have hlaw := gaussianReal_const_mul hZ (Real.sqrt Δt)⁻¹
      convert hlaw using 2
      · exact (mul_zero _).symm
      · apply Subtype.ext
        change (κ.asymptoticVariance π_dt φ) =
          ((Real.sqrt Δt)⁻¹ ^ 2) * discreteAsymptoticVar Δt κ π_dt φ
        rw [inv_pow, Real.sq_sqrt hΔt_pos.le, discreteAsymptoticVar_apply]
        field_simp [hΔt_pos.ne']
    have hclt := Kernel.tendstoInDistribution_Icc_of_isDoeblinMinorized (μ₀ := μ₀)
      hD hn₀ hε hπ hf hf_bdd hZ_scale
    have hmul_cont : Continuous (fun x : ℝ ↦ Real.sqrt Δt * x) :=
      continuous_const.mul continuous_id
    have hcomp := hclt.continuous_comp hmul_cont
    refine TendstoInDistribution.congr (fun N ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω' ↦ ?_)
      hcomp
    · rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        dsimp only [Function.comp_def]
        rw [discreteTimeEst_apply]
        have hsum_c : (∑ k ∈ Finset.Icc 1 N, (φ (ω k) - ∫ y, φ y ∂π_dt)) =
            (∑ k ∈ Finset.Icc 1 N, φ (ω k)) - (N : ℝ) * ∫ y, φ y ∂π_dt := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
        rw [hsum_c, Real.sqrt_mul (Nat.cast_nonneg N)]
        have hsqrt_inv : Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹) = 1 := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg N), mul_inv_cancel₀ hN_pos.ne', Real.sqrt_one]
        calc Real.sqrt Δt * (Real.sqrt ((N : ℝ)⁻¹) *
                ((∑ k ∈ Finset.Icc 1 N, φ (ω k)) - (N : ℝ) * ∫ y, φ y ∂π_dt))
            = Real.sqrt Δt * ((Real.sqrt (N : ℝ) * (N : ℝ)⁻¹) *
                ((∑ k ∈ Finset.Icc 1 N, φ (ω k)) - (N : ℝ) * ∫ y, φ y ∂π_dt)) := by
              congr 1; congr 1
              calc Real.sqrt ((N : ℝ)⁻¹)
                  = (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ)⁻¹)) * Real.sqrt ((N : ℝ)⁻¹) := by
                    rw [hsqrt_inv, one_mul]
                _ = Real.sqrt (N : ℝ) *
                    (Real.sqrt ((N : ℝ)⁻¹) * Real.sqrt ((N : ℝ)⁻¹)) := by ring
                _ = Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ := by
                    rw [← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
                      Real.sqrt_mul_self (inv_nonneg.mpr (Nat.cast_nonneg N))]
          _ = Real.sqrt (N : ℝ) * Real.sqrt Δt *
                ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, φ (ω k) - ∫ y, φ y ∂π_dt) := by
              field_simp [hN_pos.ne']
    · dsimp only [Function.comp_def]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hΔt_pos).ne', one_mul]

/-- **Exact discrete variance scaling limit**: under stationarity `μ₀ = π_{Δt}`,
`lim_{N → ∞} (N * Δt) * Var(φ̂_{N,Δt}) = v_{φ,Δt}`. -/
theorem tendsto_mul_variance_discreteTimeEst {E : Type*} [MeasurableSpace E]
    {Δt : ℝ} (hΔt : 0 < Δt) {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π_dt : Measure E} [IsProbabilityMeasure π_dt]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π_dt)
    {φ : E → ℝ} {M : ℝ} (hf : Measurable φ) (hf_bdd : ∀ y, |φ y| ≤ M) :
    Tendsto (fun N : ℕ ↦
        (N : ℝ) * Δt * variance (fun ω : ℕ → E ↦ discreteTimeEst φ N ω) (markovChainLaw π_dt κ))
      atTop (𝓝 (discreteAsymptoticVar Δt κ π_dt φ)) := by
  set Q := markovChainLaw π_dt κ
  set g : E → ℝ := κ.poissonSolution π_dt φ
  set Φ_dt : E → ℝ := discretePoissonSol Δt κ π_dt φ
  have hg_meas : Measurable g := Kernel.measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd
  obtain ⟨B₀, hB₀0, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  let B : ℝ := Δt * B₀
  have hB0 : 0 ≤ B := mul_nonneg hΔt.le hB₀0
  have hΦ_meas : Measurable Φ_dt := measurable_const.mul hg_meas
  have hΦ_bdd (x : E) : |Φ_dt x| ≤ B := by
    dsimp only [Φ_dt]
    rw [discretePoissonSol_apply, abs_mul, abs_of_pos hΔt]
    exact mul_le_mul_of_nonneg_left (hg_bdd x) hΔt.le
  set h : E → ℝ := κ.integralOp Φ_dt
  have hh_meas : Measurable h := κ.measurable_integralOp hΦ_meas
  have hh_bdd (x : E) : |h x| ≤ B := κ.abs_integralOp_le hB0 hΦ_bdd x
  have hQ_stat (k : ℕ) : Q.map (fun ω : ℕ → E ↦ ω k) = π_dt := by
    rw [Measure.markovChainLaw_map_eval, hπ.pow k]
  have hM_mem (n : ℕ) : MemLp (discreteMartingaleInc κ Φ_dt n) 2 Q :=
    MemLp.of_bound (((hΦ_meas.comp (measurable_pi_apply (n + 1))).sub
      (hh_meas.comp (measurable_pi_apply n))).aestronglyMeasurable) (2 * B)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, discreteMartingaleInc_apply]
        exact (abs_sub _ _).trans (by linarith [hΦ_bdd (ω (n + 1)), hh_bdd (ω n)]))
  have hM_sm (n : ℕ) :
      StronglyMeasurable[Filtration.piLE (n + 1)] (discreteMartingaleInc κ Φ_dt n) :=
    ((hΦ_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (n + 1))).sub
      ((hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE n)).mono
        (Filtration.piLE.mono (Nat.le_succ n))))
  have hM_orth : ∀ m n : ℕ, m < n →
      ∫ ω, discreteMartingaleInc κ Φ_dt m ω * discreteMartingaleInc κ Φ_dt n ω ∂Q = 0 := by
    intro m n hmn
    have hsm_m : StronglyMeasurable[Filtration.piLE n] (discreteMartingaleInc κ Φ_dt m) :=
      (hM_sm m).mono (Filtration.piLE.mono (Nat.succ_le_of_lt hmn))
    have hce := condExp_mul_of_stronglyMeasurable_left hsm_m
      ((hM_mem m).integrable_mul (hM_mem n)) ((hM_mem n).integrable one_le_two)
    have hce0 := (condExp_discreteMartingaleInc_eq_zero (μ₀ := π_dt) κ hB0 hΦ_meas hΦ_bdd n).1
    rw [← integral_condExp (μ := Q) (Filtration.le Filtration.piLE n)]
    have hz_ae : Q[(fun ω' ↦ discreteMartingaleInc κ Φ_dt m ω' *
        discreteMartingaleInc κ Φ_dt n ω') | Filtration.piLE n] =ᵐ[Q] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hce, hce0] with ω hc hz
      change (Q[discreteMartingaleInc κ Φ_dt m * discreteMartingaleInc κ Φ_dt n |
          Filtration.piLE n]) ω = 0
      have hz' : (Q[discreteMartingaleInc κ Φ_dt n | Filtration.piLE n]) ω = 0 := hz
      rw [hc, Pi.mul_apply, hz', mul_zero]
    rw [integral_congr_ae hz_ae, integral_zero]
  have hM_sq (n : ℕ) :
      ∫ ω, discreteMartingaleInc κ Φ_dt n ω ^ 2 ∂Q = Δt * discreteAsymptoticVar Δt κ π_dt φ := by
    have hΦ1_sq : ∫ ω, Φ_dt (ω (n + 1)) ^ 2 ∂Q = ∫ x, Φ_dt x ^ 2 ∂π_dt := by
      have hm : AEStronglyMeasurable (fun x : E ↦ Φ_dt x ^ 2) (Q.map (fun ω : ℕ → E ↦ ω (n + 1))) :=
        (hΦ_meas.pow_const 2).aestronglyMeasurable
      have hi := integral_map (μ := Q) (φ := fun ω : ℕ → E ↦ ω (n + 1))
        (f := fun x : E ↦ Φ_dt x ^ 2) (measurable_pi_apply (n + 1)).aemeasurable hm
      rw [hQ_stat (n + 1)] at hi
      exact hi.symm
    have hh_sq : ∫ ω, h (ω n) ^ 2 ∂Q = ∫ x, h x ^ 2 ∂π_dt := by
      have hm : AEStronglyMeasurable (fun x : E ↦ h x ^ 2) (Q.map (fun ω : ℕ → E ↦ ω n)) :=
        (hh_meas.pow_const 2).aestronglyMeasurable
      have hi := integral_map (μ := Q) (φ := fun ω : ℕ → E ↦ ω n)
        (f := fun x : E ↦ h x ^ 2) (measurable_pi_apply n).aemeasurable hm
      rw [hQ_stat n] at hi
      exact hi.symm
    have hcross : ∫ ω, Φ_dt (ω (n + 1)) * h (ω n) ∂Q = ∫ x, h x ^ 2 ∂π_dt := by
      have hΦ1_mem : MemLp (fun ω : ℕ → E ↦ Φ_dt (ω (n + 1))) 2 Q :=
        MemLp.of_bound (hΦ_meas.comp (measurable_pi_apply (n + 1))).aestronglyMeasurable B
          (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hΦ_bdd _)
      have hh0_mem : MemLp (fun ω : ℕ → E ↦ h (ω n)) 2 Q :=
        MemLp.of_bound (hh_meas.comp (measurable_pi_apply n)).aestronglyMeasurable B
          (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hh_bdd _)
      have hsm_h : StronglyMeasurable[Filtration.piLE n] (fun ω : ℕ → E ↦ h (ω n)) :=
        hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE n)
      have hce := condExp_mul_of_stronglyMeasurable_right hsm_h
        (hΦ1_mem.integrable_mul hh0_mem) (hΦ1_mem.integrable one_le_two)
      have hce1 := condExp_eval_succ_markovChainLaw (μ₀ := π_dt) κ hΦ_meas hΦ_bdd n
      rw [← integral_condExp (μ := Q) (Filtration.le Filtration.piLE n)]
      have hce_sq : Q[fun ω : ℕ → E ↦ Φ_dt (ω (n + 1)) * h (ω n) | Filtration.piLE n] =ᵐ[Q]
          fun ω ↦ h (ω n) ^ 2 := by
        filter_upwards [hce, hce1] with ω hc h1
        change Q[fun ω' ↦ Φ_dt (ω' (n + 1)) * h (ω' n) | Filtration.piLE n] ω = _ at hc
        have h1' : Q[fun ω' ↦ Φ_dt (ω' (n + 1)) | Filtration.piLE n] ω = h (ω n) := h1
        rw [hc, Pi.mul_apply, h1', sq]
      rw [integral_congr_ae hce_sq]
      exact hh_sq
    have hΦ1_sq_int : Integrable (fun ω : ℕ → E ↦ Φ_dt (ω (n + 1)) ^ 2) Q :=
      integrable_of_bounded' ((hΦ_meas.comp (measurable_pi_apply (n + 1))).pow_const 2) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ_bdd _) 2
    have hcross_int : Integrable (fun ω : ℕ → E ↦ 2 * (Φ_dt (ω (n + 1)) * h (ω n))) Q :=
      integrable_of_bounded'
        (measurable_const.mul ((hΦ_meas.comp (measurable_pi_apply (n + 1))).mul
          (hh_meas.comp (measurable_pi_apply n)))) fun ω ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hΦ_bdd _) (hh_bdd _) (abs_nonneg _) hB0)
          zero_le_two
    have hh_sq_int : Integrable (fun ω : ℕ → E ↦ h (ω n) ^ 2) Q :=
      integrable_of_bounded' ((hh_meas.comp (measurable_pi_apply n)).pow_const 2) fun ω ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd _) 2
    have hexp : ∫ ω, discreteMartingaleInc κ Φ_dt n ω ^ 2 ∂Q =
        ∫ x, Φ_dt x ^ 2 ∂π_dt - ∫ x, h x ^ 2 ∂π_dt := by
      have hrew : (fun ω : ℕ → E ↦ discreteMartingaleInc κ Φ_dt n ω ^ 2) =
          fun ω ↦ (Φ_dt (ω (n + 1)) ^ 2 - 2 * (Φ_dt (ω (n + 1)) * h (ω n))) + h (ω n) ^ 2 := by
        ext ω; rw [discreteMartingaleInc_apply]; ring
      rw [hrew, integral_add (μ := Q)
          (f := fun ω : ℕ → E ↦ Φ_dt (ω (n + 1)) ^ 2 - 2 * (Φ_dt (ω (n + 1)) * h (ω n)))
          (g := fun ω : ℕ → E ↦ h (ω n) ^ 2) (hΦ1_sq_int.sub hcross_int) hh_sq_int,
        integral_sub (μ := Q) (f := fun ω : ℕ → E ↦ Φ_dt (ω (n + 1)) ^ 2)
          (g := fun ω : ℕ → E ↦ 2 * (Φ_dt (ω (n + 1)) * h (ω n))) hΦ1_sq_int hcross_int,
        integral_const_mul, hΦ1_sq, hcross, hh_sq]
      ring
    have hvar_sub := Kernel.asymptoticVariance_eq_sub hD hn₀ hε hπ hf hf_bdd
    have hΦ_pi : ∫ x, Φ_dt x ^ 2 ∂π_dt = Δt ^ 2 * ∫ x, g x ^ 2 ∂π_dt := by
      have hrew : (fun x ↦ Φ_dt x ^ 2) = fun x ↦ Δt ^ 2 * g x ^ 2 := by
        ext x; dsimp only [Φ_dt]; rw [discretePoissonSol_apply]; ring
      rw [hrew, integral_const_mul]
    have hh_pi : ∫ x, h x ^ 2 ∂π_dt = Δt ^ 2 * ∫ x, κ.integralOp g x ^ 2 ∂π_dt := by
      have hrew : (fun x ↦ h x ^ 2) = fun x ↦ Δt ^ 2 * κ.integralOp g x ^ 2 := by
        ext x
        have hop : h x = Δt * κ.integralOp g x := by
          dsimp only [h]
          rw [Kernel.integralOp_apply, Kernel.integralOp_apply, ← integral_const_mul]
          rfl
        rw [hop]; ring
      rw [hrew, integral_const_mul]
    rw [hexp, hΦ_pi, hh_pi, ← mul_sub, ← hvar_sub, discreteAsymptoticVar_apply]; ring
  have hsum_sq (N : ℕ) :
      ∫ ω, (∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω) ^ 2 ∂Q =
        (N : ℝ) * (Δt * discreteAsymptoticVar Δt κ π_dt φ) := by
    have hrew : (fun ω : ℕ → E ↦
        (∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω) ^ 2) =
        fun ω ↦ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          discreteMartingaleInc κ Φ_dt p.1 ω * discreteMartingaleInc κ Φ_dt p.2 ω := by
      ext ω; rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_product']
    rw [hrew, integral_finsetSum (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
        (f := fun (p : ℕ × ℕ) (ω : ℕ → E) ↦
          discreteMartingaleInc κ Φ_dt p.1 ω * discreteMartingaleInc κ Φ_dt p.2 ω)
        fun p _ ↦ (hM_mem p.1).integrable_mul (hM_mem p.2), Finset.sum_product]
    have hrow (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        ∑ k ∈ Finset.Icc 1 N,
          ∫ ω, discreteMartingaleInc κ Φ_dt n ω * discreteMartingaleInc κ Φ_dt k ω ∂Q =
          Δt * discreteAsymptoticVar Δt κ π_dt φ := by
      rw [Finset.sum_eq_single n]
      · simp_rw [← sq]; exact hM_sq n
      · intro k _ hkn
        rcases lt_trichotomy n k with hlt | rfl | hgt
        · exact hM_orth n k hlt
        · exact absurd rfl hkn
        · rw [show (fun ω ↦ discreteMartingaleInc κ Φ_dt n ω *
              discreteMartingaleInc κ Φ_dt k ω) =
              fun ω ↦ discreteMartingaleInc κ Φ_dt k ω * discreteMartingaleInc κ Φ_dt n ω from
            funext fun _ ↦ mul_comm _ _]
          exact hM_orth k n hgt
      · intro hn'; exact absurd hn hn'
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let vφ : ℝ := discreteAsymptoticVar Δt κ π_dt φ
  have hvφ_nn : 0 ≤ vφ := discreteAsymptoticVar_nonneg hΔt.le κ π_dt φ
  let C₂ : ℝ := 4 * B ^ 2
  have hdiff_le : ∀ N : ℕ, 1 ≤ N →
      |(N : ℝ) * Δt * variance (fun ω : ℕ → E ↦ discreteTimeEst φ N ω) Q - vφ| ≤
        2 * Real.sqrt (vφ * C₂ / ((N : ℝ) * Δt)) + C₂ / ((N : ℝ) * Δt) := fun N hN ↦ by
    have hN_ne : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let M_N (ω : ℕ → E) : ℝ := ∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω
    let B_N (ω : ℕ → E) : ℝ := Φ_dt (ω 1) - Φ_dt (ω (N + 1))
    let B₀ (ω : ℕ → E) : ℝ := B_N ω - ∫ ω', B_N ω' ∂Q
    have hM_N_mem : MemLp M_N 2 Q := memLp_finsetSum (Finset.Icc 1 N) fun n _ ↦ hM_mem n
    have hB_N_mem : MemLp B_N 2 Q :=
      MemLp.of_bound (((hΦ_meas.comp (measurable_pi_apply 1)).sub
        (hΦ_meas.comp (measurable_pi_apply (N + 1)))).aestronglyMeasurable) (2 * B)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith [hΦ_bdd (ω 1), hΦ_bdd (ω (N + 1))]))
    have hB₀_mem : MemLp B₀ 2 Q := hB_N_mem.sub (memLp_const _)
    have hB₀_L2 : ∫ ω, B₀ ω ^ 2 ∂Q ≤ C₂ := by
      have hvarB : ∫ ω, B₀ ω ^ 2 ∂Q = variance B_N Q :=
        (variance_eq_integral hB_N_mem.aemeasurable).symm
      have hle_B2 : variance B_N Q ≤ ∫ ω, B_N ω ^ 2 ∂Q := by
        rw [variance_eq_sub hB_N_mem]; dsimp only [Pi.pow_apply]
        linarith [sq_nonneg (∫ ω, B_N ω ∂Q)]
      have hbd : ∫ ω, B_N ω ^ 2 ∂Q ≤ C₂ := by
        calc ∫ ω, B_N ω ^ 2 ∂Q ≤ ∫ _ : ℕ → E, C₂ ∂Q :=
              integral_mono hB_N_mem.integrable_sq (integrable_const C₂) fun ω ↦ by
                have h1 : |B_N ω| ≤ 2 * B :=
                  (abs_sub _ _).trans (by linarith [hΦ_bdd (ω 1), hΦ_bdd (ω (N + 1))])
                rw [← sq_abs (B_N ω)]
                exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by dsimp only [C₂]; ring)
          _ = C₂ := by simp [probReal_univ]
      exact hvarB.symm ▸ hle_B2.trans hbd
    have hdecomp := discreteTimeEst_poisson_martingale_eq hΔt.ne' κ π_dt φ Φ_dt
      (discretePoisson_eq hΔt.ne' hD hn₀ hε hπ hf hf_bdd) hN_ne
    have hbias := discreteTimeEst_bias_le (μ₀ := π_dt) hΔt κ π_dt hB0 hΦ_meas hΦ_bdd
      (discretePoisson_eq hΔt.ne' hD hn₀ hε hπ hf hf_bdd) hN_ne
    have hY_mem : MemLp (fun ω : ℕ → E ↦ discreteTimeEst φ N ω) 2 Q := by
      have heq : (fun ω ↦ discreteTimeEst φ N ω) =
          fun ω ↦ (∫ y, φ y ∂π_dt) + ((N : ℝ) * Δt)⁻¹ * (B_N ω + M_N ω) := by
        ext ω
        have h1 : discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt =
            B_N ω / ((N : ℝ) * Δt) + ((N : ℝ) * Δt)⁻¹ * M_N ω := hdecomp ω
        rw [div_eq_inv_mul] at h1; linarith
      rw [heq]; exact (memLp_const _).add ((hB_N_mem.add hM_N_mem).const_mul _)
    have hY_sub_eq : (fun ω ↦ discreteTimeEst φ N ω - ∫ ω', discreteTimeEst φ N ω' ∂Q) =
        fun ω ↦ ((N : ℝ) * Δt)⁻¹ * (M_N ω + B₀ ω) := by
      ext ω
      have hB_int : ∫ ω', B_N ω' ∂Q =
          (∫ ω', Φ_dt (ω' 1) ∂Q) - ∫ ω', Φ_dt (ω' (N + 1)) ∂Q :=
        integral_sub
          (Integrable.of_bound (hΦ_meas.comp (measurable_pi_apply 1)).aestronglyMeasurable B
            (.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hΦ_bdd _))
          (Integrable.of_bound (hΦ_meas.comp (measurable_pi_apply (N + 1))).aestronglyMeasurable B
            (.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hΦ_bdd _))
      have h1 : discreteTimeEst φ N ω - ∫ y, φ y ∂π_dt =
          B_N ω / ((N : ℝ) * Δt) + ((N : ℝ) * Δt)⁻¹ * M_N ω := hdecomp ω
      have h2 : (∫ ω', discreteTimeEst φ N ω' ∂Q) - ∫ y, φ y ∂π_dt =
          (∫ ω', B_N ω' ∂Q) / ((N : ℝ) * Δt) := by
        rw [hB_int]; exact hbias.1
      rw [div_eq_inv_mul] at h1 h2
      dsimp only [B₀]; linarith
    have hMB_int : Integrable (fun ω ↦ M_N ω * B₀ ω) Q := hM_N_mem.integrable_mul hB₀_mem
    have hMB_abs : |∫ ω, M_N ω * B₀ ω ∂Q| ≤ Real.sqrt (((N : ℝ) * Δt * vφ) * C₂) := by
      have hcs : |⟪hM_N_mem.toLp M_N, hB₀_mem.toLp B₀⟫_ℝ| ≤
          ‖hM_N_mem.toLp M_N‖ * ‖hB₀_mem.toLp B₀‖ := abs_real_inner_le_norm _ _
      have hinner_eq : ⟪hM_N_mem.toLp M_N, hB₀_mem.toLp B₀⟫_ℝ = ∫ ω, M_N ω * B₀ ω ∂Q := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hM_N_mem.coeFn_toLp, hB₀_mem.coeFn_toLp] with ω h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hM_norm : ‖hM_N_mem.toLp M_N‖ = Real.sqrt ((N : ℝ) * Δt * vφ) := by
        have hsq : ‖hM_N_mem.toLp M_N‖ ^ 2 = (N : ℝ) * Δt * vφ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ ω, inner ℝ ((hM_N_mem.toLp M_N : (ℕ → E) → ℝ) ω)
              ((hM_N_mem.toLp M_N : (ℕ → E) → ℝ) ω) ∂Q = ∫ ω, M_N ω ^ 2 ∂Q := by
            refine integral_congr_ae ?_
            filter_upwards [hM_N_mem.coeFn_toLp] with ω hω
            rw [hω, RCLike.inner_apply, conj_trivial, sq]
          rw [heq]; change ∫ ω, (∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω) ^ 2 ∂Q = _
          simpa only [mul_assoc] using hsum_sq N
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hB₀_norm : ‖hB₀_mem.toLp B₀‖ ≤ Real.sqrt C₂ := by
        have hsq : ‖hB₀_mem.toLp B₀‖ ^ 2 ≤ C₂ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : ∫ ω, inner ℝ ((hB₀_mem.toLp B₀ : (ℕ → E) → ℝ) ω)
              ((hB₀_mem.toLp B₀ : (ℕ → E) → ℝ) ω) ∂Q = ∫ ω, B₀ ω ^ 2 ∂Q := by
            refine integral_congr_ae ?_
            filter_upwards [hB₀_mem.coeFn_toLp] with ω hω
            rw [hω, RCLike.inner_apply, conj_trivial, sq]
          rw [heq]; exact hB₀_L2
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      rw [hinner_eq, hM_norm] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_left hB₀_norm (Real.sqrt_nonneg _)).trans_eq
        (Real.sqrt_mul (mul_nonneg (mul_nonneg hN_pos.le hΔt.le) hvφ_nn) C₂).symm)
    have hvar_exp : variance (fun ω ↦ discreteTimeEst φ N ω) Q =
        ((N : ℝ) * Δt)⁻¹ ^ 2 *
          (∫ ω, M_N ω ^ 2 ∂Q + 2 * ∫ ω, M_N ω * B₀ ω ∂Q + ∫ ω, B₀ ω ^ 2 ∂Q) := by
      rw [variance_eq_integral hY_mem.aemeasurable]
      have hrew : (fun ω ↦ (discreteTimeEst φ N ω - ∫ ω', discreteTimeEst φ N ω' ∂Q) ^ 2) =
          fun ω ↦ ((N : ℝ) * Δt)⁻¹ ^ 2 * (M_N ω ^ 2 + 2 * (M_N ω * B₀ ω) + B₀ ω ^ 2) := by
        ext ω
        have hsub : discreteTimeEst φ N ω - ∫ ω', discreteTimeEst φ N ω' ∂Q =
            ((N : ℝ) * Δt)⁻¹ * (M_N ω + B₀ ω) := congrFun hY_sub_eq ω
        rw [hsub]; ring
      rw [hrew, integral_const_mul]
      congr 1
      rw [integral_add (μ := Q)
          (f := fun ω : ℕ → E ↦ M_N ω ^ 2 + 2 * (M_N ω * B₀ ω)) (g := fun ω : ℕ → E ↦ B₀ ω ^ 2)
          (hM_N_mem.integrable_sq.add (hMB_int.const_mul 2)) hB₀_mem.integrable_sq,
        integral_add (μ := Q)
          (f := fun ω : ℕ → E ↦ M_N ω ^ 2) (g := fun ω : ℕ → E ↦ 2 * (M_N ω * B₀ ω))
          hM_N_mem.integrable_sq (hMB_int.const_mul 2), integral_const_mul]
    have hND_pos : 0 < (N : ℝ) * Δt := mul_pos hN_pos hΔt
    have hM_N_sq : ∫ ω, M_N ω ^ 2 ∂Q = (N : ℝ) * Δt * vφ := by
      change ∫ ω, (∑ n ∈ Finset.Icc 1 N, discreteMartingaleInc κ Φ_dt n ω) ^ 2 ∂Q = _
      simpa only [mul_assoc] using hsum_sq N
    have hdiff_id : (N : ℝ) * Δt * variance (fun ω ↦ discreteTimeEst φ N ω) Q - vφ =
        2 * ((N : ℝ) * Δt)⁻¹ * ∫ ω, M_N ω * B₀ ω ∂Q + ((N : ℝ) * Δt)⁻¹ * ∫ ω, B₀ ω ^ 2 ∂Q := by
      rw [hvar_exp, hM_N_sq]; field_simp [hND_pos.ne']; ring
    rw [hdiff_id]
    have hB₀_sq_nn : 0 ≤ ∫ ω, B₀ ω ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    calc |2 * ((N : ℝ) * Δt)⁻¹ * ∫ ω, M_N ω * B₀ ω ∂Q + ((N : ℝ) * Δt)⁻¹ * ∫ ω, B₀ ω ^ 2 ∂Q|
        ≤ |2 * ((N : ℝ) * Δt)⁻¹ * ∫ ω, M_N ω * B₀ ω ∂Q| +
            |((N : ℝ) * Δt)⁻¹ * ∫ ω, B₀ ω ^ 2 ∂Q| := abs_add_le _ _
      _ = 2 * ((N : ℝ) * Δt)⁻¹ * |∫ ω, M_N ω * B₀ ω ∂Q| +
            ((N : ℝ) * Δt)⁻¹ * ∫ ω, B₀ ω ^ 2 ∂Q := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos (inv_pos.mpr hND_pos),
            abs_mul, abs_of_pos (inv_pos.mpr hND_pos), abs_of_nonneg hB₀_sq_nn]
      _ ≤ 2 * ((N : ℝ) * Δt)⁻¹ * Real.sqrt (((N : ℝ) * Δt * vφ) * C₂) +
            ((N : ℝ) * Δt)⁻¹ * C₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hMB_abs (by positivity))
            (mul_le_mul_of_nonneg_left hB₀_L2 (inv_pos.mpr hND_pos).le)
      _ = 2 * Real.sqrt (vφ * C₂ / ((N : ℝ) * Δt)) + C₂ / ((N : ℝ) * Δt) := by
          congr 1
          · rw [← Real.sqrt_sq (inv_pos.mpr hND_pos).le, mul_assoc,
              ← Real.sqrt_mul (sq_nonneg ((N : ℝ) * Δt)⁻¹)]
            congr 2; field_simp [hND_pos.ne']
          · rw [div_eq_inv_mul]
  have hlim_zero : Tendsto (fun N : ℕ ↦
      2 * Real.sqrt (vφ * C₂ / ((N : ℝ) * Δt)) + C₂ / ((N : ℝ) * Δt)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ (N : ℝ) * Δt) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hΔt
    have hdiv1 : Tendsto (fun N : ℕ ↦ vφ * C₂ / ((N : ℝ) * Δt)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have hdiv2 : Tendsto (fun N : ℕ ↦ C₂ / ((N : ℝ) * Δt)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have hsqrt : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (vφ * C₂ / ((N : ℝ) * Δt))) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hdiv1).const_mul 2
    simpa only [add_zero] using hsqrt.add hdiv2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
  filter_upwards [eventually_ge_atTop 1] with N hN
  simpa only [Real.norm_eq_abs] using hdiff_le N hN

end DiscreteTimeError

end Papers.arxiv_2605_10507
