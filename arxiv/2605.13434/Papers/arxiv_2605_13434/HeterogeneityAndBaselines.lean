module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13434.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Necessity of Bounded Heterogeneity, Delay-Adaptive Baselines, and 1D Examples

Formalization of Sections 7, 8.2, and 10 of Mahran–Maranjyan–Richtárik (`arXiv:2605.13434v1`):
single-cycle divergence without bounded heterogeneity (`heterogeneity_necessity_counterexample`),
`BoundedGradDiff → BoundedHeterogeneity` and quadratic separation, `τ_DA` inequalities and
steady-state cyclic delay (`steadyDelay`, `delayAdaptiveGamma`), counterexamples to the constant
delay claim (`eq:delta-i`) on `(1, 2)` and `(1, 100)` with sharp repaired bounds
(`sum_one_add_steadyDelay_eq_cycleLen`, `delayAdaptiveGamma_ge`), and Section 10 1D minimizers.

In Section 8.2 (`eq:delta-i`), the paper asserts that under `IsHarmonicPeriods`, steady-state
delays are constant per worker (`δ_i = τ_i * n / τ_H - 1`), giving `Γ_i = γ τ_max τ_H / (n τ_i^2)`,
`α = γ (τ_max τ_H / n) ∑ τ_i^{-2}`, and `A = γ^2 (τ_max τ_H^2 / n^2) ∑ τ_i^{-3}`. This fails
on `(1, 2)` and `(1, 100)`: worker 0 attains both `0` and `1`, and `Γ_0`, `α`, `A` strictly exceed
the claimed formulas. Repaired statements appear in `sum_one_add_steadyDelay_eq_cycleLen`,
`avg_steadyDelay_eq`, and `delayAdaptiveGamma_ge`.

## Main declarations

* `Papers.arxiv_2605_13434.necessityObj`,
  `Papers.arxiv_2605_13434.heterogeneity_necessity_counterexample`,
  `Papers.arxiv_2605_13434.BoundedGradDiff.to_boundedHeterogeneity`,
  `Papers.arxiv_2605_13434.quadratic_boundedGradDiff_forces_eq`,
  `Papers.arxiv_2605_13434.quadratic_separation_one_three`: Section 7 necessity & separation.
* `Papers.arxiv_2605_13434.delayAdaptiveMeanTime`,
  `Papers.arxiv_2605_13434.harmonicMeanTime_le_delayAdaptiveMeanTime`,
  `Papers.arxiv_2605_13434.delayAdaptiveMeanTime_le_mul_minTime`,
  `Papers.arxiv_2605_13434.delayAdaptiveMeanTime_lt_arithMeanTime_one_ten`,
  `Papers.arxiv_2605_13434.arithMeanTime_lt_delayAdaptiveMeanTime_skew`:
  Section 8.2 `τ_DA` bounds.
* `Papers.arxiv_2605_13434.steadyDelay`, `Papers.arxiv_2605_13434.delayAdaptiveGamma`,
  `Papers.arxiv_2605_13434.delayAdaptiveAlpha`, `Papers.arxiv_2605_13434.delayAdaptiveSqSum`,
  `Papers.arxiv_2605_13434.one_two_nonconstant_steadyDelay`,
  `Papers.arxiv_2605_13434.delayAdaptiveGamma_one_two_zero`,
  `Papers.arxiv_2605_13434.delayAdaptiveAlpha_one_two`,
  `Papers.arxiv_2605_13434.delayAdaptiveSqSum_one_two`,
  `Papers.arxiv_2605_13434.delayAdaptiveGamma_one_hundred_zero`,
  `Papers.arxiv_2605_13434.sum_one_add_steadyDelay_eq_cycleLen`,
  `Papers.arxiv_2605_13434.avg_steadyDelay_eq`,
  `Papers.arxiv_2605_13434.delayAdaptiveGamma_ge`: Section 8.2 disproofs and sharp repairs.
* `Papers.arxiv_2605_13434.exTenOneObj`,
  `Papers.arxiv_2605_13434.exTenOne_uniformObj_isMinOn_iff`,
  `Papers.arxiv_2605_13434.exTenOne_freqWeightedObj_isMinOn_iff`,
  `Papers.arxiv_2605_13434.exTenTwoObj`,
  `Papers.arxiv_2605_13434.exTenTwo_uniformObj_isMinOn_iff`,
  `Papers.arxiv_2605_13434.exTenTwo_workerZero_isMinOn_iff`,
  `Papers.arxiv_2605_13434.exTenTwo_freqWeightedObj_isMinOn_iff`: Section 10 1D examples.

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* Section 7 (`\label{sec:on_the_bounded_data_heterogeneity_assumption}`, L1541–1604):
  `heterogeneity_necessity_counterexample`, `BoundedGradDiff.to_boundedHeterogeneity`,
  `quadratic_boundedGradDiff_forces_eq`, `quadratic_separation_one_three`.
* Section 8.2 (`\label{sub:delay_adaptive_asgd}`, L1622–1678): `steadyDelay`,
  `delayAdaptiveGamma`, `delayAdaptiveAlpha`, `delayAdaptiveSqSum`, `delayAdaptiveMeanTime`,
  `harmonicMeanTime_le_delayAdaptiveMeanTime`, `delayAdaptiveMeanTime_le_mul_minTime`,
  `delayAdaptiveMeanTime_lt_arithMeanTime_one_ten`,
  `arithMeanTime_lt_delayAdaptiveMeanTime_skew`.
* Section 10 (`\label{sec:further_experiments}`, L1712–1778): `exTenOne_*`, `exTenTwo_*`.

## Formalization Notes

Appendix Section 8.2 (`\label{eq:delta-i}`, L1643–1654) is refuted by
`one_two_nonconstant_steadyDelay`, `delayAdaptiveGamma_one_two_zero`,
`delayAdaptiveGamma_canonical_one_two_zero`, `delayAdaptiveAlpha_one_two`,
`delayAdaptiveSqSum_one_two`, `delayAdaptiveGamma_one_hundred_zero`, and
`delayAdaptiveGamma_canonical_one_hundred_zero`; sharp repaired statements appear in
`sum_one_add_steadyDelay_eq_cycleLen`, `avg_steadyDelay_eq`, and `delayAdaptiveGamma_ge`.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_13434

/-! ### Section 7: Necessity and Relaxation of Bounded Heterogeneity -/

section HeterogeneitySection7

private lemma gradient_half_sq_add_mul (a b x : ℝ) :
    gradient (fun y : ℝ ↦ a / 2 * y ^ 2 + b * y) x = a * x + b := by
  have h1 : HasGradientAt (fun y : ℝ ↦ a / 2 * y ^ 2) (a * x) x := by
    have heq : (fun y : ℝ ↦ a / 2 * y ^ 2) = fun y : ℝ ↦ a / 2 * ‖y‖ ^ 2 + 0 := by
      ext y; simp [Real.norm_eq_abs]
    rw [heq]; simpa [smul_eq_mul] using TauCeti.hasGradientAt_mul_norm_sq_add (E := ℝ) a 0 x
  have h2 : HasGradientAt (fun y : ℝ ↦ b * y) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).hasGradientAt'
  have hfn : (fun y : ℝ ↦ a / 2 * y ^ 2 + b * y) =
      (fun y : ℝ ↦ a / 2 * y ^ 2) + fun y : ℝ ↦ b * y := rfl
  rw [hfn, TauCeti.gradient_add h1.differentiableAt h2.differentiableAt, h1.gradient, h2.gradient]

/-- Two-worker 1D objectives `F₁(x) = x^2 / 2 - c x`, `F₂(x) = x^2 / 2 + c x` (Section 7). -/
def necessityObj (c : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x ↦ x ^ 2 / 2 - c * x, fun x ↦ x ^ 2 / 2 + c * x]

/-- Evaluation of `necessityObj c` at worker `0`. -/
@[simp] theorem necessityObj_zero (c x : ℝ) : necessityObj c 0 x = x ^ 2 / 2 - c * x := by rfl

/-- Evaluation of `necessityObj c` at worker `1`. -/
@[simp] theorem necessityObj_one (c x : ℝ) : necessityObj c 1 x = x ^ 2 / 2 + c * x := by rfl

/-- Equal-weighted global objective for `necessityObj c` equals `x ↦ x^2 / 2`. -/
theorem uniformObj_necessityObj (c x : ℝ) : uniformObj 2 (necessityObj c) x = x ^ 2 / 2 := by
  rw [uniformObj_apply, Fin.sum_univ_two, necessityObj_zero, necessityObj_one]; ring

/-- Gradient of `necessityObj c 0` at `x` equals `x - c`. -/
theorem gradient_necessityObj_zero (c x : ℝ) : gradient (necessityObj c 0) x = x - c := by
  have h : necessityObj c 0 = fun y : ℝ ↦ 1 / 2 * y ^ 2 + (-c) * y := by
    ext y; simp [necessityObj_zero]; ring
  rw [h, gradient_half_sq_add_mul]; ring

/-- Gradient of `necessityObj c 1` at `x` equals `x + c`. -/
theorem gradient_necessityObj_one (c x : ℝ) : gradient (necessityObj c 1) x = x + c := by
  have h : necessityObj c 1 = fun y : ℝ ↦ 1 / 2 * y ^ 2 + c * y := by
    ext y; simp [necessityObj_one]; ring
  rw [h, gradient_half_sq_add_mul]; ring

/-- Gradient of `uniformObj 2 (necessityObj c)` at `x` equals `x`. -/
theorem gradient_uniformObj_necessityObj (c x : ℝ) :
    gradient (uniformObj 2 (necessityObj c)) x = x := by
  have h : uniformObj 2 (necessityObj c) = fun y : ℝ ↦ 1 / 2 * y ^ 2 + 0 * y := by
    ext y; rw [uniformObj_necessityObj]; ring
  rw [h, gradient_half_sq_add_mul]; ring

/-- Constant gradient deviation `‖∇F_i(x) - ∇F(x)‖ = |c|` for `necessityObj c`. -/
theorem norm_gradient_sub_necessityObj (c : ℝ) (i : Fin 2) (x : ℝ) :
    ‖gradient (necessityObj c i) x - gradient (uniformObj 2 (necessityObj c)) x‖ = |c| := by
  revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · rw [gradient_necessityObj_zero, gradient_uniformObj_necessityObj]; simp [Real.norm_eq_abs]
  · rw [gradient_necessityObj_one, gradient_uniformObj_necessityObj]; simp [Real.norm_eq_abs]

private lemma isHarmonicPeriods_one_nat {N : ℕ} (hN : 1 ≤ N) :
    IsHarmonicPeriods (![1, (N : ℝ)] : Fin 2 → ℝ) := by
  rw [isHarmonicPeriods_iff, Fin.forall_fin_two]
  refine ⟨⟨by norm_num, Nat.cast_pos.mpr hN⟩, ?_⟩; simp only [Fin.forall_fin_two]
  exact ⟨⟨Or.inl ⟨1, Nat.one_pos, by norm_num⟩, Or.inr ⟨N, hN, by simp⟩⟩,
    ⟨Or.inl ⟨N, hN, by simp⟩, Or.inl ⟨1, Nat.one_pos, by simp⟩⟩⟩

private lemma maxTime_one_nat {N : ℕ} (hN : 1 ≤ N) : maxTime (![1, (N : ℝ)] : Fin 2 → ℝ) = N := by
  rw [maxTime_def]; refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (Finset.le_sup' (![1, (N : ℝ)] : Fin 2 → ℝ) (Finset.mem_univ 1))
  revert i; rw [Fin.forall_fin_two]
  exact ⟨fun _ ↦ by simpa using (by exact_mod_cast hN : (1 : ℝ) ≤ N), fun _ ↦ by simp⟩

private lemma workerCount_one_nat {N : ℕ} (hN : 1 ≤ N) :
    workerCount (![1, (N : ℝ)] : Fin 2 → ℝ) 0 = N ∧
      workerCount (![1, (N : ℝ)] : Fin 2 → ℝ) 1 = 1 ∧
      cycleLen (![1, (N : ℝ)] : Fin 2 → ℝ) = N + 1 := by
  have hw0 : workerCount (![1, (N : ℝ)] : Fin 2 → ℝ) 0 = N := by
    rw [workerCount_def, maxTime_one_nat hN]; simp
  have hw1 : workerCount (![1, (N : ℝ)] : Fin 2 → ℝ) 1 = 1 := by
    rw [workerCount_def, maxTime_one_nat hN]; simp [(Nat.cast_pos.mpr hN).ne']
  exact ⟨hw0, hw1, by rw [cycleLen_def, Fin.sum_univ_two, hw0, hw1]⟩

/-- Computation times `(1, 2)` satisfy `IsHarmonicPeriods`. -/
theorem isHarmonicPeriods_one_two : IsHarmonicPeriods (![1, 2] : Fin 2 → ℝ) := by
  simpa using isHarmonicPeriods_one_nat (N := 2) (by decide)

/-- Cycle length for `τ = ![1, 2]` equals `3`. -/
theorem cycleLen_one_two : cycleLen (![1, 2] : Fin 2 → ℝ) = 3 := by
  simpa using (workerCount_one_nat (N := 2) (by decide)).2.2

/-- Harmonic mean computation time for `τ = ![1, 2]` equals `4 / 3`. -/
theorem harmonicMeanTime_one_two : harmonicMeanTime (![1, 2] : Fin 2 → ℝ) = 4 / 3 := by
  rw [harmonicMeanTime_def, Fin.sum_univ_two]; norm_num

/-- Deterministic gradient oracle returning exact local gradients `gradient (F_loc i) x`. -/
def detOracle {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F_loc : Fin n → E → ℝ) : Fin n → E → ℝ → E :=
  fun i x _ ↦ gradient (F_loc i) x

/-- Point-mass sample measure `Measure.dirac 0` on `ℝ` for deterministic oracles. -/
def diracOracleMeasure (n : ℕ) : Fin n → Measure ℝ := fun _ ↦ Measure.dirac 0

/-- `detOracle F_loc` satisfies `UnbiasedStochGrad` under any family of probability measures. -/
theorem unbiasedStochGrad_detOracle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F_loc : Fin n → E → ℝ)
    {D : Fin n → Measure ℝ} (hD : ∀ i, IsProbabilityMeasure (D i)) :
    UnbiasedStochGrad F_loc (detOracle F_loc) D := by
  rw [unbiasedStochGrad_iff]; intro i x; have : IsProbabilityMeasure (D i) := hD i
  exact ⟨integrable_const _, by simp [detOracle]⟩

/-- `detOracle F_loc` has zero variance under any family of probability measures. -/
theorem boundedGradVariance_detOracle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F_loc : Fin n → E → ℝ)
    {D : Fin n → Measure ℝ} (hD : ∀ i, IsProbabilityMeasure (D i)) :
    BoundedGradVariance F_loc (detOracle F_loc) D 0 := by
  rw [boundedGradVariance_iff]; refine ⟨le_rfl, fun i x ↦ ?_⟩
  have : IsProbabilityMeasure (D i) := hD i; simp [detOracle]

/-- `detOracle F_loc` with `diracOracleMeasure n` satisfies `UnbiasedStochGrad` and
`BoundedGradVariance _ _ _ 0`. -/
theorem detOracle_dirac_assumptions {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F_loc : Fin n → E → ℝ) :
    UnbiasedStochGrad F_loc (detOracle F_loc) (diracOracleMeasure n) ∧
      BoundedGradVariance F_loc (detOracle F_loc) (diracOracleMeasure n) 0 := by
  have hprob : ∀ i : Fin n, IsProbabilityMeasure (diracOracleMeasure n i) := fun _ ↦ by
    rw [diracOracleMeasure]; infer_instance
  exact ⟨unbiasedStochGrad_detOracle F_loc hprob, boundedGradVariance_detOracle F_loc hprob⟩

/-- Explicit cyclic update schedule `![0, 0, 1]` for `τ = ![1, 2]` in Section 7. -/
def necessitySchedule : Fin 3 → Fin 2 := ![0, 0, 1]

/-- `necessitySchedule` defines a valid cyclic schedule for `τ = ![1, 2]`. -/
theorem isCyclicSchedule_necessitySchedule :
    IsCyclicSchedule (![1, 2] : Fin 2 → ℝ) (necessitySchedule ∘ Fin.cast cycleLen_one_two) := by
  rw [isCyclicSchedule_iff, Fin.forall_fin_two]
  have hcard : ∀ i : Fin 2,
      (Finset.univ.filter fun k : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) ↦
        (necessitySchedule ∘ Fin.cast cycleLen_one_two) k = i).card =
      (Finset.univ.filter fun k : Fin 3 ↦ necessitySchedule k = i).card := fun i ↦
    Finset.card_equiv (Fin.castOrderIso cycleLen_one_two).toEquiv fun k ↦ by simp
  have hwc := workerCount_one_nat (N := 2) (by decide); norm_num at hwc
  rw [hcard 0, hcard 1, hwc.1, hwc.2.1]; exact ⟨by decide, by decide⟩

/-- Under `τ = ![1, 2]`, rescaled stepsize with parameter `3 * γ` equals `![γ, 2 * γ]`. -/
theorem rescaledStepsize_one_two (γ : ℝ) :
    rescaledStepsize (![1, 2] : Fin 2 → ℝ) (3 * γ) = ![γ, 2 * γ] := by
  ext i; rw [rescaledStepsize_apply, harmonicMeanTime_one_two]
  have hm : maxTime (![1, 2] : Fin 2 → ℝ) = 2 := by
    simpa using maxTime_one_nat (N := 2) (by decide)
  rw [hm]; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp; ring, by simp; ring⟩

/-- Deterministic gradient sequence for `necessityObj c` along `necessitySchedule`. -/
def necessityGradSeq (c : ℝ) : ℕ → ℝ → ℝ :=
  fun t x ↦ gradient (necessityObj c (periodicWorker (Nat.zero_lt_succ 2) necessitySchedule t)) x

private lemma necessity_pws :
    periodicWorker (Nat.zero_lt_succ 2) necessitySchedule 0 = 0 ∧
      periodicWorker (Nat.zero_lt_succ 2) necessitySchedule 1 = 0 ∧
      periodicWorker (Nat.zero_lt_succ 2) necessitySchedule 2 = 1 := by
  simp [periodicWorker_def, necessitySchedule]

/-- Closed-form inner iterate `x_1^0 = x₀ (1 - γ) + γ c` in Section 7. -/
theorem necessity_cyclicIterate_one (c γ x₀ : ℝ) :
    cyclicIterate (Nat.zero_lt_succ 2) necessitySchedule
        (rescaledStepsize (![1, 2] : Fin 2 → ℝ) (3 * γ)) (necessityGradSeq c) x₀ 0 1 =
      x₀ * (1 - γ) + γ * c := by
  rw [cyclicIterate_eq_asgdIterate (hk := by decide), Nat.zero_mul, Nat.zero_add,
    asgdIterate_succ, asgdIterate_zero, asgdWorkerModel_zero, workerStepsize_apply,
    rescaledStepsize_one_two]
  simp only [necessityGradSeq, necessity_pws.1, Matrix.cons_val_zero,
    gradient_necessityObj_zero, smul_eq_mul]; ring

/-- Closed-form inner iterate `x_2^0 = x₀ (1 - γ)^2 + c (2 γ - γ^2)` in Section 7. -/
theorem necessity_cyclicIterate_two (c γ x₀ : ℝ) :
    cyclicIterate (Nat.zero_lt_succ 2) necessitySchedule
        (rescaledStepsize (![1, 2] : Fin 2 → ℝ) (3 * γ)) (necessityGradSeq c) x₀ 0 2 =
      x₀ * (1 - γ) ^ 2 + c * (2 * γ - γ ^ 2) := by
  have hx1 := necessity_cyclicIterate_one c γ x₀
  rw [cyclicIterate_eq_asgdIterate (hk := by decide), Nat.zero_mul, Nat.zero_add,
    rescaledStepsize_one_two] at hx1
  rw [cyclicIterate_eq_asgdIterate (hk := by decide), Nat.zero_mul, Nat.zero_add,
    rescaledStepsize_one_two, asgdIterate_succ, workerStepsize_apply]
  have hs := asgdWorkerModel_succ_self x₀ (periodicWorker (Nat.zero_lt_succ 2) necessitySchedule)
    (workerStepsize (Nat.zero_lt_succ 2) necessitySchedule ![γ, 2 * γ]) (necessityGradSeq c) 0
  rw [necessity_pws.1] at hs; rw [hx1, necessity_pws.2.1, hs.trans hx1]
  simp only [necessityGradSeq, necessity_pws.2.1, Matrix.cons_val_zero,
    gradient_necessityObj_zero, smul_eq_mul]; ring

/-- Closed-form end-of-cycle iterate `x^1 = x₀ (1 - 4 γ + γ^2) - γ^2 c` in Section 7. -/
theorem necessity_cycleIterate_one (c γ x₀ : ℝ) :
    cycleIterate (Nat.zero_lt_succ 2) necessitySchedule
        (rescaledStepsize (![1, 2] : Fin 2 → ℝ) (3 * γ)) (necessityGradSeq c) x₀ 1 =
      x₀ * (1 - 4 * γ + γ ^ 2) - γ ^ 2 * c := by
  have hx2 := necessity_cyclicIterate_two c γ x₀
  rw [cyclicIterate_eq_asgdIterate (hk := by decide), Nat.zero_mul, Nat.zero_add,
    rescaledStepsize_one_two] at hx2
  rw [cycleIterate_eq_asgdIterate, Nat.one_mul, rescaledStepsize_one_two,
    asgdIterate_succ, workerStepsize_apply]
  have hy1 : asgdWorkerModel x₀ (periodicWorker (Nat.zero_lt_succ 2) necessitySchedule)
      (workerStepsize (Nat.zero_lt_succ 2) necessitySchedule ![γ, 2 * γ])
      (necessityGradSeq c) 2 1 = x₀ := by
    rw [asgdWorkerModel_succ_ne _ _ _ _ 1 (by rw [necessity_pws.2.1]; decide),
      asgdWorkerModel_succ_ne _ _ _ _ 0 (by rw [necessity_pws.1]; decide), asgdWorkerModel_zero]
  rw [hx2, necessity_pws.2.2, hy1]
  simp only [necessityGradSeq, necessity_pws.2.2, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    gradient_necessityObj_one, smul_eq_mul]; ring

/-- Section 7 necessity counterexample: for `γ > 0`, starting from `‖∇F(x₀)‖ < 1`, any
`c > (1 + |x₀ (1 - 4 γ + γ^2)|) / γ^2` forces `‖∇F(x^1)‖ > 1` after one cycle. -/
theorem heterogeneity_necessity_counterexample {c γ x₀ : ℝ} (hγ : 0 < γ)
    (hx₀ : ‖gradient (uniformObj 2 (necessityObj c)) x₀‖ < 1)
    (hc : (1 + |x₀ * (1 - 4 * γ + γ ^ 2)|) / γ ^ 2 < c) :
    ‖gradient (uniformObj 2 (necessityObj c)) x₀‖ < 1 ∧
      1 < ‖gradient (uniformObj 2 (necessityObj c))
        (cycleIterate (Nat.zero_lt_succ 2) necessitySchedule
          (rescaledStepsize (![1, 2] : Fin 2 → ℝ) (3 * γ)) (necessityGradSeq c) x₀ 1)‖ := by
  refine ⟨hx₀, ?_⟩
  rw [necessity_cycleIterate_one, gradient_uniformObj_necessityObj, Real.norm_eq_abs]
  have hc_mul : 1 + |x₀ * (1 - 4 * γ + γ ^ 2)| < γ ^ 2 * c := by
    nlinarith [(div_lt_iff₀ (sq_pos_of_pos hγ)).mp hc]
  have htri := abs_sub_abs_le_abs_sub (γ ^ 2 * c) (x₀ * (1 - 4 * γ + γ ^ 2))
  rw [abs_of_pos (by linarith [abs_nonneg (x₀ * (1 - 4 * γ + γ ^ 2))]),
    abs_sub_comm (γ ^ 2 * c)] at htri
  linarith

/-- `BoundedGradDiff F_loc F ξ` implies `BoundedHeterogeneity F_loc F (√2 ξ) √2`. -/
theorem BoundedGradDiff.to_boundedHeterogeneity {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F_loc : Fin n → E → ℝ} {F : E → ℝ} {ξ : ℝ}
    (h : BoundedGradDiff F_loc F ξ) :
    BoundedHeterogeneity F_loc F (Real.sqrt 2 * ξ) (Real.sqrt 2) := by
  rw [boundedGradDiff_iff] at h; rw [boundedHeterogeneity_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg 2) h.1, Real.sqrt_nonneg 2, fun i x ↦ ?_⟩
  have hnorm : ‖gradient (F_loc i) x‖ ≤
      ‖gradient (F_loc i) x - gradient F x‖ + ‖gradient F x‖ := by
    simpa [sub_add_cancel] using norm_add_le (gradient (F_loc i) x - gradient F x) (gradient F x)
  have hsq : ‖gradient (F_loc i) x‖ ^ 2 ≤
      2 * ‖gradient (F_loc i) x - gradient F x‖ ^ 2 + 2 * ‖gradient F x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖gradient (F_loc i) x - gradient F x‖ - ‖gradient F x‖)]
  have := h.2 i x
  calc ‖gradient (F_loc i) x‖ ^ 2 ≤ 2 * ξ ^ 2 + 2 * ‖gradient F x‖ ^ 2 := by nlinarith
    _ = (Real.sqrt 2 * ξ) ^ 2 + (Real.sqrt 2) ^ 2 * ‖gradient F x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Pair of 1D quadratic local objectives `F₁(x) = a/2 x^2`, `F₂(x) = b/2 x^2`. -/
def quadPairObj (a b : ℝ) : Fin 2 → ℝ → ℝ := ![fun x ↦ a / 2 * x ^ 2, fun x ↦ b / 2 * x ^ 2]

private lemma gradient_quadPairObj (a b x : ℝ) :
    gradient (quadPairObj a b 0) x = a * x ∧ gradient (quadPairObj a b 1) x = b * x ∧
      gradient (uniformObj 2 (quadPairObj a b)) x = (a + b) / 2 * x := by
  have h0 : quadPairObj a b 0 = fun y : ℝ ↦ a / 2 * y ^ 2 + 0 * y := by ext y; simp [quadPairObj]
  have h1 : quadPairObj a b 1 = fun y : ℝ ↦ b / 2 * y ^ 2 + 0 * y := by ext y; simp [quadPairObj]
  have hu : uniformObj 2 (quadPairObj a b) = fun y : ℝ ↦ ((a + b) / 2) / 2 * y ^ 2 + 0 * y := by
    ext y; rw [uniformObj_apply, Fin.sum_univ_two, h0, h1]; ring
  rw [h0, h1, hu, gradient_half_sq_add_mul, gradient_half_sq_add_mul, gradient_half_sq_add_mul]
  exact ⟨by ring, by ring, by ring⟩

/-- On quadratics `F₁(x) = a/2 x^2`, `F₂(x) = b/2 x^2`, `BoundedGradDiff` forces `a = b`. -/
theorem quadratic_boundedGradDiff_forces_eq {a b ξ : ℝ}
    (h : BoundedGradDiff (quadPairObj a b) (uniformObj 2 (quadPairObj a b)) ξ) : a = b := by
  rw [boundedGradDiff_iff] at h; by_contra hab
  let x : ℝ := 2 * (ξ + 1) / (a - b); have h0 := h.2 0 x
  obtain ⟨hg0, _, hgu⟩ := gradient_quadPairObj a b x
  rw [hg0, hgu, Real.norm_eq_abs, sq_abs] at h0
  rw [show a * x - (a + b) / 2 * x = ξ + 1 by
    dsimp [x]; field_simp [sub_ne_zero.mpr hab]; ring] at h0
  nlinarith [h.1]

/-- When `a + b ≠ 0`, `quadPairObj a b` satisfies `BoundedHeterogeneity` with `ζ = 0` and
`ρ = 2 * max |a| |b| / |a + b|`. -/
theorem quadratic_boundedHeterogeneity {a b : ℝ} (hab : a + b ≠ 0) :
    BoundedHeterogeneity (quadPairObj a b) (uniformObj 2 (quadPairObj a b)) 0
      (2 * max |a| |b| / |a + b|) := by
  rw [boundedHeterogeneity_iff]; refine ⟨le_rfl, by positivity, fun i x ↦ ?_⟩
  obtain ⟨hg0, hg1, hgu⟩ := gradient_quadPairObj a b x
  simp_rw [hgu, Real.norm_eq_abs, sq_abs]; rw [zero_pow two_ne_zero, zero_add]
  have hcoeff :
      (2 * max |a| |b| / |a + b|) ^ 2 * ((a + b) / 2 * x) ^ 2 = (max |a| |b|) ^ 2 * x ^ 2 := by
    field_simp [abs_ne_zero.mpr hab]; rw [sq_abs (a + b)]
  rw [hcoeff]; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · rw [hg0]; have ha : a ^ 2 ≤ (max |a| |b|) ^ 2 :=
      by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
    nlinarith [sq_nonneg x]
  · rw [hg1]; have hb : b ^ 2 ≤ (max |a| |b|) ^ 2 :=
      by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
    nlinarith [sq_nonneg x]

/-- Concrete `(1, 3)` separation between `BoundedGradDiff` and `BoundedHeterogeneity`. -/
theorem quadratic_separation_one_three :
    (∀ ξ : ℝ, ¬ BoundedGradDiff (quadPairObj 1 3) (uniformObj 2 (quadPairObj 1 3)) ξ) ∧
      BoundedHeterogeneity (quadPairObj 1 3) (uniformObj 2 (quadPairObj 1 3)) 0 (3 / 2) := by
  refine ⟨fun ξ h ↦ absurd (quadratic_boundedGradDiff_forces_eq h) (by norm_num), ?_⟩
  have hhet := quadratic_boundedHeterogeneity (a := 1) (b := 3) (by norm_num)
  rw [show 2 * max |(1 : ℝ)| |(3 : ℝ)| / |(1 : ℝ) + 3| = 3 / 2 by norm_num] at hhet; exact hhet

end HeterogeneitySection7

/-! ### Section 8.2: Delay-Adaptive ASGD and Steady-State Cyclic Delay -/

section DelayAdaptiveSection8

/-- Delay-adaptive mean computation time `τ_DA = n * (∑ i, τ_i^{-3}) / (∑ i, τ_i^{-2})^2`. -/
def delayAdaptiveMeanTime {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (∑ i : Fin n, (τ i)⁻¹ ^ 3) / (∑ i : Fin n, (τ i)⁻¹ ^ 2) ^ 2

/-- Defining equation for `delayAdaptiveMeanTime`. -/
theorem delayAdaptiveMeanTime_def {n : ℕ} (τ : Fin n → ℝ) :
    delayAdaptiveMeanTime τ =
      (n : ℝ) * (∑ i : Fin n, (τ i)⁻¹ ^ 3) / (∑ i : Fin n, (τ i)⁻¹ ^ 2) ^ 2 := by rfl

/-- When all workers have equal computation time `c > 0`, `delayAdaptiveMeanTime τ = c`. -/
theorem delayAdaptiveMeanTime_eq_of_const {n : ℕ} [NeZero n] {τ : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hτ : ∀ i, τ i = c) : delayAdaptiveMeanTime τ = c := by
  rw [delayAdaptiveMeanTime_def]
  simp_rw [hτ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0), hc.ne']

/-- Lower bound `τ_H ≤ τ_DA` for positive computation times. -/
theorem harmonicMeanTime_le_delayAdaptiveMeanTime {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : ∀ i, 0 < τ i) : harmonicMeanTime τ ≤ delayAdaptiveMeanTime τ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv : ∀ i : Fin n, 0 < (τ i)⁻¹ := fun i ↦ inv_pos.mpr (hτ i)
  have hs1 : 0 < ∑ i : Fin n, (τ i)⁻¹ := Finset.sum_pos (fun i _ ↦ hinv i) Finset.univ_nonempty
  have hs2 : 0 < ∑ i : Fin n, (τ i)⁻¹ ^ 2 :=
    Finset.sum_pos (fun i _ ↦ pow_pos (hinv i) 2) Finset.univ_nonempty
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ Real.sqrt (τ i)⁻¹) (fun i : Fin n ↦ (τ i)⁻¹ * Real.sqrt (τ i)⁻¹)
  simp_rw [mul_left_comm (Real.sqrt _), Real.mul_self_sqrt (hinv _).le, mul_pow,
    Real.sq_sqrt (hinv _).le, ← sq, show ∀ x : ℝ, x ^ 2 * x = x ^ 3 from fun x ↦ by ring] at hcs
  rw [harmonicMeanTime_def, delayAdaptiveMeanTime_def, div_le_div_iff₀ hs1 (sq_pos_of_pos hs2)]
  nlinarith

/-- Upper bound `τ_DA ≤ n * τ_min` for positive computation times. -/
theorem delayAdaptiveMeanTime_le_mul_minTime {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : ∀ i, 0 < τ i) : delayAdaptiveMeanTime τ ≤ (n : ℝ) * minTime τ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmin : 0 < minTime τ := minTime_pos hτ
  have hs2 : 0 < ∑ i : Fin n, (τ i)⁻¹ ^ 2 :=
    Finset.sum_pos (fun i _ ↦ pow_pos (inv_pos.mpr (hτ i)) 2) Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty τ
  have hs3 : ∑ i : Fin n, (τ i)⁻¹ ^ 3 ≤ (minTime τ)⁻¹ * ∑ i : Fin n, (τ i)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := (inv_le_inv₀ (hτ i) hmin).mpr (minTime_le τ i)
    calc (τ i)⁻¹ ^ 3 = (τ i)⁻¹ * (τ i)⁻¹ ^ 2 := by ring
      _ ≤ (minTime τ)⁻¹ * (τ i)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hi₀_le : (minTime τ)⁻¹ ^ 2 ≤ ∑ i : Fin n, (τ i)⁻¹ ^ 2 := by
    rw [show minTime τ = τ i₀ by rw [minTime_def, hi₀]]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (τ i)⁻¹) (Finset.mem_univ i₀)
  rw [delayAdaptiveMeanTime_def, div_le_iff₀ (sq_pos_of_pos hs2)]
  calc (n : ℝ) * ∑ i : Fin n, (τ i)⁻¹ ^ 3
      ≤ (n : ℝ) * ((minTime τ)⁻¹ * ∑ i : Fin n, (τ i)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hs3 hn.le
    _ = ((n : ℝ) * minTime τ * (minTime τ)⁻¹ ^ 2) * ∑ i : Fin n, (τ i)⁻¹ ^ 2 := by
        field_simp [hmin.ne']
    _ ≤ ((n : ℝ) * minTime τ * ∑ i : Fin n, (τ i)⁻¹ ^ 2) * ∑ i : Fin n, (τ i)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi₀_le (mul_nonneg hn.le hmin.le)) hs2.le
    _ = (n : ℝ) * minTime τ * (∑ i : Fin n, (τ i)⁻¹ ^ 2) ^ 2 := by ring

/-- Numerical skew bound for `τ = ![1, 10]`: `τ_DA < τ_A` (Section 8.2). -/
theorem delayAdaptiveMeanTime_lt_arithMeanTime_one_ten :
    delayAdaptiveMeanTime (![1, 10] : Fin 2 → ℝ) < arithMeanTime (![1, 10] : Fin 2 → ℝ) := by
  rw [delayAdaptiveMeanTime_def, arithMeanTime_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; norm_num

/-- Numerical skew bound for `n = 10`, `τ = (1, 2, ..., 2)`: `τ_A < τ_DA` (Section 8.2). -/
theorem arithMeanTime_lt_delayAdaptiveMeanTime_skew :
    arithMeanTime (fun i : Fin 10 ↦ if i.val = 0 then (1 : ℝ) else 2) <
      delayAdaptiveMeanTime (fun i : Fin 10 ↦ if i.val = 0 then (1 : ℝ) else 2) := by
  let τ : Fin 10 → ℝ := fun i ↦ if i.val = 0 then 1 else 2
  have hval : ∀ i ∈ Finset.univ.erase (0 : Fin 10), τ i = 2 := fun i hi ↦ by
    simp [τ, Fin.val_eq_zero_iff, (Finset.mem_erase.mp hi).1]
  have hsum : ∀ (f : ℝ → ℝ), ∑ i : Fin 10, f (τ i) = f 1 + 9 * f 2 := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f (τ i)) (Finset.mem_univ 0),
      Finset.sum_congr rfl fun i hi ↦ by rw [hval i hi],
      Finset.sum_const, (by decide : (Finset.univ.erase (0 : Fin 10)).card = 9), nsmul_eq_mul]
    simp [τ]
  have hs1 : ∑ i : Fin 10, τ i = 19 := by have h := hsum id; norm_num at h; exact h
  have hs2 : ∑ i : Fin 10, (τ i)⁻¹ ^ 2 = 13 / 4 := by rw [hsum (fun x ↦ x⁻¹ ^ 2)]; norm_num
  have hs3 : ∑ i : Fin 10, (τ i)⁻¹ ^ 3 = 17 / 8 := by rw [hsum (fun x ↦ x⁻¹ ^ 3)]; norm_num
  rw [arithMeanTime_def, delayAdaptiveMeanTime_def, hs1, hs2, hs3]; norm_num

private def prevDeliverySet {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (k : Fin K) :
    Finset ℕ := (Finset.range (K + k.val)).filter fun s ↦ periodicWorker hK sched s = sched k

private lemma mem_prevDeliverySet_self {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (k : Fin K) : k.val ∈ prevDeliverySet hK sched k :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_add_of_pos_left hK),
    by simp [periodicWorker_def, Nat.mod_eq_of_lt k.isLt]⟩

private def prevDelivery {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (k : Fin K) : ℕ :=
  (prevDeliverySet hK sched k).max' ⟨k.val, mem_prevDeliverySet_self hK sched k⟩

private lemma prevDelivery_lt {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (k : Fin K) :
    prevDelivery hK sched k < K + k.val := Finset.mem_range.mp (Finset.mem_filter.mp
  (Finset.max'_mem _ ⟨k.val, mem_prevDeliverySet_self hK sched k⟩)).1

private lemma periodicWorker_prevDelivery {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (k : Fin K) : periodicWorker hK sched (prevDelivery hK sched k) = sched k :=
  (Finset.mem_filter.mp (Finset.max'_mem _ ⟨k.val, mem_prevDeliverySet_self hK sched k⟩)).2

/-- Steady-state cyclic gradient delay `δ_k = K + k - 1 - prevDelivery k`: the number of
updates strictly between the previous delivery of `sched k` before `K + k` and `K + k`. -/
def steadyDelay {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (k : Fin K) : ℕ :=
  K + k.val - 1 - prevDelivery hK sched k

/-- `steadyDelay hK sched k < K`. -/
theorem steadyDelay_lt {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (k : Fin K) :
    steadyDelay hK sched k < K := by
  have hle := Finset.le_max' _ _ (mem_prevDeliverySet_self hK sched k)
  change k.val ≤ prevDelivery hK sched k at hle; rw [steadyDelay]; omega

private lemma periodicWorker_add_mul {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n)
    (r s : ℕ) : periodicWorker hK sched (r * K + s) = periodicWorker hK sched s := by
  simp [periodicWorker_def, Nat.add_mod, Nat.mul_mod_left]

/-- Exact delay interpretation in cycle `m ≥ 1`: letting `last = (m - 1) * K + prevDelivery k`,
`steadyDelay hK sched k` equals `(Finset.Ioo last (m * K + k)).card`, no updates by `sched k`
occur strictly between `last` and `m * K + k`, and `cyclicWorkerModel ... m k (sched k)` equals
`asgdIterate ... (m * K + k - steadyDelay hK sched k)`. -/
theorem exists_lastDelivery_steadyDelay {n K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ) (g_seq : ℕ → E → E) (x₀ : E)
    {m : ℕ} (hm : 1 ≤ m) (k : Fin K) :
    ∃ last : ℕ, last < m * K + k.val ∧ periodicWorker hK sched last = sched k ∧
      (∀ s, last < s → s < m * K + k.val → periodicWorker hK sched s ≠ sched k) ∧
      (Finset.Ioo last (m * K + k.val)).card = steadyDelay hK sched k ∧
      cyclicWorkerModel hK sched γ_w g_seq x₀ m k.val (sched k) =
        asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
          (m * K + k.val - steadyDelay hK sched k) := by
  let last := (m - 1) * K + prevDelivery hK sched k; refine ⟨last, ?_⟩
  have hprev_lt : prevDelivery hK sched k < K + k.val := prevDelivery_lt hK sched k
  have hm_eq : m * K + k.val = (m - 1) * K + (K + k.val) := by
    calc m * K + k.val = (m - 1 + 1) * K + k.val := by rw [Nat.sub_add_cancel hm]
      _ = (m - 1) * K + (K + k.val) := by ring
  have hw_last : periodicWorker hK sched last = sched k := by
    dsimp [last]; rw [periodicWorker_add_mul, periodicWorker_prevDelivery]
  have hno : ∀ s, last < s → s < m * K + k.val → periodicWorker hK sched s ≠ sched k :=
    fun s h1 h2 hEq ↦ by
      rw [show s = (m - 1) * K + (s - (m - 1) * K) by dsimp [last] at h1; omega,
        periodicWorker_add_mul] at hEq
      have hle := Finset.le_max' (prevDeliverySet hK sched k) (s - (m - 1) * K)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq⟩)
      change s - (m - 1) * K ≤ prevDelivery hK sched k at hle; dsimp [last] at h1; omega
  have hinv : ∀ j, j ≤ m * K + k.val - (last + 1) →
      asgdWorkerModel x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
          (last + 1 + j) (sched k) =
        asgdIterate x₀ (periodicWorker hK sched) (workerStepsize hK sched γ_w) g_seq
          (last + 1) := fun j hj ↦ by
    induction j with
    | zero => rw [Nat.add_zero, ← hw_last, asgdWorkerModel_succ_self]
    | succ j ih =>
      rw [← Nat.add_assoc, asgdWorkerModel_succ_ne _ _ _ _ (last + 1 + j)
        (hno _ (by dsimp [last]; omega) (by omega)).symm, ih (Nat.le_of_succ_le hj)]
  have hfinal := hinv (m * K + k.val - (last + 1)) le_rfl
  rw [Nat.add_sub_of_le (by dsimp [last]; omega)] at hfinal
  have hread : m * K + k.val - steadyDelay hK sched k = last + 1 := by
    rw [steadyDelay]; dsimp [last]; omega
  rw [cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w g_seq x₀ (Nat.le_of_lt k.isLt), hread]
  exact ⟨by dsimp [last]; omega, hw_last, hno,
    by rw [Nat.card_Ioo, steadyDelay]; dsimp [last]; omega, hfinal⟩

/-- Aggregate cycle stepsize `Γ_i = ∑_{k : i_k = i} γ / (1 + δ_k)` for Delay-Adaptive ASGD
(`eq:cap-gamma`). -/
def delayAdaptiveGamma {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ)
    (i : Fin n) : ℝ :=
  ∑ k : Fin K, if sched k = i then γ / (1 + (steadyDelay hK sched k : ℝ)) else 0

/-- Defining equation for `delayAdaptiveGamma`. -/
theorem delayAdaptiveGamma_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ)
    (i : Fin n) : delayAdaptiveGamma hK sched γ i =
      ∑ k : Fin K, if sched k = i then γ / (1 + (steadyDelay hK sched k : ℝ)) else 0 := by rfl

private lemma steadyDelay_unique_one {K : ℕ} (hK : 0 < K) (hK2 : 2 ≤ K)
    {sched : Fin K → Fin 2} {k₁ : Fin K} (hk₁ : ∀ k : Fin K, sched k = 1 ↔ k = k₁) :
    let k_after : Fin K := ⟨(k₁.val + 1) % K, Nat.mod_lt _ hK⟩
    k_after ≠ k₁ ∧ (∀ k : Fin K, k ≠ k₁ → sched k = 0) ∧
      steadyDelay hK sched k₁ = K - 1 ∧ steadyDelay hK sched k_after = 1 ∧
      (∀ k : Fin K, k ≠ k₁ → k ≠ k_after → steadyDelay hK sched k = 0) := by
  intro k_after
  have h0 : ∀ k : Fin K, k ≠ k₁ → sched k = 0 := fun k hk ↦ Fin.ext (by
    have := (sched k).isLt; have hne : (sched k).val ≠ 1 := fun hv ↦ hk ((hk₁ k).mp (Fin.ext hv))
    omega)
  have hka_ne : k_after ≠ k₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [k_after] at hv
    by_cases hlt : k₁.val + 1 < K
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show k₁.val + 1 = K by omega, Nat.mod_self] at hv; omega
  have hd1 : steadyDelay hK sched k₁ = K - 1 := by
    have hprev : prevDelivery hK sched k₁ = k₁.val := by
      apply le_antisymm _ (Finset.le_max' _ _ (mem_prevDeliverySet_self hK sched k₁))
      have hmem := Finset.mem_filter.mp (Finset.max'_mem (prevDeliverySet hK sched k₁)
        ⟨k₁.val, mem_prevDeliverySet_self hK sched k₁⟩)
      have hdiv : prevDelivery hK sched k₁ % K = k₁.val := congrArg Fin.val <| (hk₁ _).mp <|
        by simpa [periodicWorker_def] using hmem.2.trans ((hk₁ k₁).mpr rfl)
      have hdecomp := Nat.div_add_mod (prevDelivery hK sched k₁) K; rw [hdiv] at hdecomp
      have hlt : prevDelivery hK sched k₁ < K + k₁.val := Finset.mem_range.mp hmem.1
      have hq : prevDelivery hK sched k₁ / K = 0 := by
        by_contra hq0; have := Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero hq0); omega
      rw [hq, mul_zero, zero_add] at hdecomp; exact hdecomp.symm.le
    rw [steadyDelay, hprev]; omega
  have hsucc_mod : ∀ {a b : ℕ}, a < K → b < K → (a + 1) % K = (b + 1) % K → a = b :=
    fun {a b} ha hb h ↦ by
      by_cases ha1 : a + 1 < K <;> by_cases hb1 : b + 1 < K
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h; omega
      · rw [Nat.mod_eq_of_lt ha1, show b + 1 = K by omega, Nat.mod_self] at h; omega
      · rw [show a + 1 = K by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at h; omega
      · omega
  have hmod_step : ∀ {k : Fin K}, (K + k.val - 1) % K = k₁.val ↔ k = k_after := fun {k} ↦ by
    have hadd1 : ((K + k.val - 1) + 1) % K = k.val := by
      rw [show K + k.val - 1 + 1 = K + k.val by omega, Nat.add_mod, Nat.mod_self, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
    refine ⟨fun hsm ↦ Fin.ext (by rw [← hadd1, ← Nat.mod_add_mod, hsm]), fun hk ↦ ?_⟩
    subst hk; exact hsucc_mod (Nat.mod_lt _ hK) k₁.isLt (by rw [Nat.mod_add_mod]; exact hadd1)
  have hd_after : steadyDelay hK sched k_after = 1 := by
    let s₀ := K + k_after.val - 1; let s₁ := K + k_after.val - 2
    have hs₀_mod : s₀ % K = k₁.val := hmod_step.mpr rfl
    have hs₀_w : periodicWorker hK sched s₀ = 1 := by
      rw [periodicWorker_def, (Fin.ext hs₀_mod : (⟨s₀ % K, Nat.mod_lt _ hK⟩ : Fin K) = k₁),
        (hk₁ k₁).mpr rfl]
    have hs₁_mod : s₁ % K ≠ k₁.val := fun heq ↦ by
      have h1 : (s₁ + 1) % K = s₀ % K := congrArg (· % K) (by dsimp [s₀, s₁]; omega)
      rw [hs₀_mod, ← Nat.mod_add_mod, heq] at h1
      exact hka_ne (Fin.ext (by dsimp [k_after]; exact h1))
    have hprev : prevDelivery hK sched k_after = s₁ := by
      apply le_antisymm
      · have hlt := prevDelivery_lt hK sched k_after
        have hne : prevDelivery hK sched k_after ≠ s₀ := fun h ↦ by
          have hp := periodicWorker_prevDelivery hK sched k_after
          rw [h, hs₀_w, h0 k_after hka_ne] at hp; exact absurd hp (by decide)
        dsimp [s₁]; omega
      · exact Finset.le_max' _ s₁ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by dsimp [s₁]; omega),
            (by rw [periodicWorker_def]; exact h0 _ fun h ↦ hs₁_mod (congrArg Fin.val h) :
              periodicWorker hK sched s₁ = 0).trans (h0 k_after hka_ne).symm⟩)
    rw [steadyDelay, hprev]; dsimp [s₁]; omega
  have hd_other : ∀ k : Fin K, k ≠ k₁ → k ≠ k_after → steadyDelay hK sched k = 0 := by
    intro k hk1 hka; let s₀ := K + k.val - 1
    have hs₀_w : periodicWorker hK sched s₀ = 0 := by
      rw [periodicWorker_def]
      exact h0 _ fun h ↦ hka (hmod_step.mp (congrArg Fin.val h))
    have hprev : prevDelivery hK sched k = s₀ := by
      apply le_antisymm (Nat.le_pred_of_lt (prevDelivery_lt hK sched k))
      exact Finset.le_max' _ s₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp [s₀]; omega), hs₀_w.trans (h0 k hk1).symm⟩)
    rw [steadyDelay, hprev]; dsimp [s₀]; omega
  exact ⟨hka_ne, h0, hd1, hd_after, hd_other⟩

private lemma delay_summary_one_nat {N : ℕ} (hN : 2 ≤ N)
    {sched : Fin (cycleLen (![1, (N : ℝ)] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, (N : ℝ)] : Fin 2 → ℝ) sched) (γ : ℝ) :
    let hτ := isHarmonicPeriods_one_nat (N := N) (by omega)
    let hK := cycleLen_pos hτ
    (Finset.univ.filter fun k ↦ sched k = 0 ∧ steadyDelay hK sched k = 0).card = N - 1 ∧
      (Finset.univ.filter fun k ↦ sched k = 0 ∧ steadyDelay hK sched k = 1).card = 1 ∧
      (∀ k, sched k = 1 → steadyDelay hK sched k = N) ∧
      delayAdaptiveGamma hK sched γ 0 = γ / 2 + ((N - 1 : ℕ) : ℝ) * γ ∧
      delayAdaptiveGamma hK sched γ 1 = γ / ((N + 1 : ℕ) : ℝ) := by
  intro hτ hK
  have hwc := workerCount_one_nat (N := N) (by omega)
  have hK_eq : cycleLen (![1, (N : ℝ)] : Fin 2 → ℝ) = N + 1 := hwc.2.2
  have hcard1 : (Finset.univ.filter fun k ↦ sched k = 1).card = 1 := by
    rw [isCyclicSchedule_iff.mp hsched 1, hwc.2.1]
  obtain ⟨k₁, hk₁_set⟩ := Finset.card_eq_one.mp hcard1
  have hk₁ : ∀ k, sched k = 1 ↔ k = k₁ := fun k ↦ by simpa using (Finset.ext_iff.mp hk₁_set k : _)
  obtain ⟨hka_ne, h0, hd1, hd_after, hd_other⟩ := steadyDelay_unique_one hK (by omega) hk₁
  let k_after : Fin (cycleLen (![1, (N : ℝ)] : Fin 2 → ℝ)) :=
    ⟨(k₁.val + 1) % cycleLen (![1, (N : ℝ)] : Fin 2 → ℝ), Nat.mod_lt _ hK⟩
  have hset0 : (Finset.univ.filter fun k ↦ sched k = 0 ∧ steadyDelay hK sched k = 0) =
      (Finset.univ.erase k₁).erase k_after := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨fun ⟨hk0, hdel⟩ ↦ ?_, fun ⟨hnea, hne1, _⟩ ↦ ⟨h0 k hne1, hd_other k hne1 hnea⟩⟩
    have hne1 : k ≠ k₁ := fun h ↦ by rw [h, (hk₁ k₁).mpr rfl] at hk0; exact absurd hk0 (by decide)
    exact ⟨fun h ↦ by rw [h, hd_after] at hdel; exact absurd hdel (by decide), hne1, trivial⟩
  have hset1 : (Finset.univ.filter fun k ↦ sched k = 0 ∧ steadyDelay hK sched k = 1) =
      {k_after} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hk0, hdel⟩ ↦ ?_, fun h ↦ h ▸ ⟨h0 k_after hka_ne, hd_after⟩⟩
    have hne1 : k ≠ k₁ := fun h ↦ by rw [h, (hk₁ k₁).mpr rfl] at hk0; exact absurd hk0 (by decide)
    by_contra hnea; rw [hd_other k hne1 hnea] at hdel; exact absurd hdel (by decide)
  have hka_mem : k_after ∈ Finset.univ.erase k₁ :=
    Finset.mem_erase.mpr ⟨hka_ne, Finset.mem_univ _⟩
  have hcard_c0 : ((Finset.univ.erase k₁).erase k_after).card = N - 1 := by
    rw [Finset.card_erase_of_mem hka_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, hK_eq]; omega
  have h0_sum : delayAdaptiveGamma hK sched γ 0 = γ / 2 + ((N - 1 : ℕ) : ℝ) * γ := by
    rw [delayAdaptiveGamma_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁),
      ← Finset.add_sum_erase (Finset.univ.erase k₁) _ hka_mem]
    have hda : steadyDelay hK sched k_after = 1 := hd_after
    have ht3 : ∀ k ∈ (Finset.univ.erase k₁).erase k_after,
        (if sched k = 0 then γ / (1 + (steadyDelay hK sched k : ℝ)) else 0) = γ := fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk; simp [h0 k hk.2.1, hd_other k hk.2.1 hk.1]
    simp [(hk₁ k₁).mpr rfl, h0 k_after hka_ne, hda, Finset.sum_congr rfl ht3, hcard_c0]
    norm_num
  have h1_sum : delayAdaptiveGamma hK sched γ 1 = γ / ((N + 1 : ℕ) : ℝ) := by
    rw [delayAdaptiveGamma_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
    have ht1 : (if sched k₁ = 1 then γ / (1 + (steadyDelay hK sched k₁ : ℝ)) else 0) =
        γ / ((N + 1 : ℕ) : ℝ) := by
      simp only [(hk₁ k₁).mpr rfl, ↓reduceIte, hd1, hK_eq]
      rw [show 1 + ((N + 1 - 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) by
        rw [Nat.add_sub_cancel]; norm_cast; ring]
    have ht2 : ∑ k ∈ Finset.univ.erase k₁,
        (if sched k = 1 then γ / (1 + (steadyDelay hK sched k : ℝ)) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [h0 k (Finset.mem_erase.mp hk).1]
    rw [ht1, ht2, add_zero]
  refine ⟨by rw [hset0, hcard_c0], by rw [hset1, Finset.card_singleton],
    fun k hk ↦ by rw [(hk₁ k).mp hk, hd1, hK_eq]; omega, h0_sum, h1_sum⟩

/-- Erratum counterexample (`τ = ![1, 2]`): for any cyclic schedule, worker `0` attains both
`steadyDelay = 1` and `steadyDelay = 0`, refuting constant per-worker delay (`eq:delta-i`). -/
theorem one_two_nonconstant_steadyDelay
    {sched : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 2] : Fin 2 → ℝ) sched) :
    (∃ k_one k_zero, sched k_one = 0 ∧ sched k_zero = 0 ∧
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_two) sched k_one = 1 ∧
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_two) sched k_zero = 0) ∧
      ¬ ∃ δ : ℕ, ∀ k, sched k = 0 →
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_two) sched k = δ := by
  have hds := delay_summary_one_nat (N := 2) (by decide) (by simpa using hsched) 1
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by rw [hds.1]; decide)
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by rw [hds.2.1]; decide)
  rw [Finset.mem_filter] at hk₀ hk₁
  refine ⟨⟨k₁, k₀, hk₁.2.1, hk₀.2.1, hk₁.2.2, hk₀.2.2⟩, fun ⟨δ, hδ⟩ ↦ ?_⟩
  have h1 := hδ k₁ hk₁.2.1; have h0 := hδ k₀ hk₀.2.1
  rw [hk₁.2.2] at h1; rw [hk₀.2.2] at h0; omega

/-- Erratum counterexample (`τ = ![1, 2]`): `delayAdaptiveGamma sched γ 0 = 3 * γ / 2 ≠ 4 * γ / 3`
for `γ ≠ 0`. -/
theorem delayAdaptiveGamma_one_two_zero
    {sched : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 2] : Fin 2 → ℝ) sched) (γ : ℝ) :
    delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two) sched γ 0 = 3 * γ / 2 ∧
      (γ ≠ 0 →
        delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two) sched γ 0 ≠ 4 * γ / 3) := by
  have hds := (delay_summary_one_nat (N := 2) (by decide) (by simpa using hsched) γ).2.2.2.1
  have h32 : delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two) sched γ 0 =
      3 * γ / 2 := by norm_num at hds; simpa using (by linarith : _ = _)
  exact ⟨h32, fun hγ heq ↦ hγ (by rw [h32] at heq; linarith)⟩

/-- Specialization of the `(1, 2)` erratum counterexample to `canonicalSchedule ![1, 2]`. -/
theorem delayAdaptiveGamma_canonical_one_two_zero (γ : ℝ) :
    (¬ ∃ δ : ℕ, ∀ k, canonicalSchedule (![1, 2] : Fin 2 → ℝ) k = 0 →
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_two)
          (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) k = δ) ∧
      delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two)
        (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ 0 = 3 * γ / 2 ∧
      (γ ≠ 0 →
        delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two)
          (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ 0 ≠ 4 * γ / 3) :=
  ⟨(one_two_nonconstant_steadyDelay (isCyclicSchedule_canonicalSchedule _)).2,
    delayAdaptiveGamma_one_two_zero (isCyclicSchedule_canonicalSchedule _) γ⟩

/-- Total cycle stepsize `α_DA = ∑ k, γ / (1 + δ_k)` of Delay-Adaptive ASGD over one cycle. -/
def delayAdaptiveAlpha {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ) : ℝ :=
  ∑ k : Fin K, γ / (1 + (steadyDelay hK sched k : ℝ))

/-- Defining equation for `delayAdaptiveAlpha`. -/
theorem delayAdaptiveAlpha_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ) :
    delayAdaptiveAlpha hK sched γ =
      ∑ k : Fin K, γ / (1 + (steadyDelay hK sched k : ℝ)) := by rfl

/-- Sum of squared Delay-Adaptive ASGD stepsizes `A_DA = ∑ k, (γ / (1 + δ_k))^2` over one cycle. -/
def delayAdaptiveSqSum {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ) : ℝ :=
  ∑ k : Fin K, (γ / (1 + (steadyDelay hK sched k : ℝ))) ^ 2

/-- Defining equation for `delayAdaptiveSqSum`. -/
theorem delayAdaptiveSqSum_def {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (γ : ℝ) :
    delayAdaptiveSqSum hK sched γ =
      ∑ k : Fin K, (γ / (1 + (steadyDelay hK sched k : ℝ))) ^ 2 := by rfl

/-- Erratum counterexample (`τ = ![1, 2]`): actual Delay-Adaptive cycle stepsize `α_DA = 11 γ / 6`
differs from the `eq:delta-i` claim `γ (τ_max τ_H / n) ∑ τ_i^{-2} = 5 γ / 3` whenever `γ ≠ 0`. -/
theorem delayAdaptiveAlpha_one_two
    {sched : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 2] : Fin 2 → ℝ) sched) (γ : ℝ) :
    delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two) sched γ = 11 * γ / 6 ∧
      (γ ≠ 0 →
        delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two) sched γ ≠
          γ * (maxTime (![1, 2] : Fin 2 → ℝ) * harmonicMeanTime (![1, 2] : Fin 2 → ℝ) / 2) *
            ∑ i : Fin 2, ((![1, 2] : Fin 2 → ℝ) i)⁻¹ ^ 2) := by
  have hsum_gamma :
      delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two) sched γ =
        ∑ i : Fin 2, delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two) sched γ i := by
    rw [delayAdaptiveAlpha_def]
    simp_rw [delayAdaptiveGamma_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have h116 : delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two) sched γ =
      11 * γ / 6 := by
    have h0 := (delayAdaptiveGamma_one_two_zero hsched γ).1
    have h1 : delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_two) sched γ 1 = γ / 3 := by
      have hds := (delay_summary_one_nat (N := 2) (by decide) (by simpa using hsched) γ).2.2.2.2
      norm_num at hds
      simpa using hds
    rw [hsum_gamma, Fin.sum_univ_two, h0, h1]
    ring
  have hmax : maxTime (![1, 2] : Fin 2 → ℝ) = 2 := by
    simpa using maxTime_one_nat (N := 2) (by decide)
  refine ⟨h116, fun hγ heq ↦ hγ ?_⟩
  rw [h116, hmax, harmonicMeanTime_one_two, Fin.sum_univ_two] at heq
  norm_num at heq
  linarith

/-- Erratum counterexample (`τ = ![1, 2]`): actual Delay-Adaptive squared-stepsize sum
`A_DA = 49 γ^2 / 36` differs from `γ^2 (τ_max τ_H^2 / n^2) ∑ τ_i^{-3} = γ^2` whenever `γ ≠ 0`. -/
theorem delayAdaptiveSqSum_one_two
    {sched : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 2] : Fin 2 → ℝ) sched) (γ : ℝ) :
    delayAdaptiveSqSum (cycleLen_pos isHarmonicPeriods_one_two) sched γ = 49 * γ ^ 2 / 36 ∧
      (γ ≠ 0 →
        delayAdaptiveSqSum (cycleLen_pos isHarmonicPeriods_one_two) sched γ ≠
          γ ^ 2 * (maxTime (![1, 2] : Fin 2 → ℝ) *
            harmonicMeanTime (![1, 2] : Fin 2 → ℝ) ^ 2 / (2 : ℝ) ^ 2) *
            ∑ i : Fin 2, ((![1, 2] : Fin 2 → ℝ) i)⁻¹ ^ 3) := by
  have hK := cycleLen_pos isHarmonicPeriods_one_two
  have hwc := workerCount_one_nat (N := 2) (by decide)
  have hcard1 : (Finset.univ.filter fun k ↦ sched k = 1).card = 1 := by
    rw [isCyclicSchedule_iff.mp hsched 1]; exact hwc.2.1
  obtain ⟨k₁, hk₁_set⟩ := Finset.card_eq_one.mp hcard1
  have hk₁ : ∀ k, sched k = 1 ↔ k = k₁ := fun k ↦ by simpa using (Finset.ext_iff.mp hk₁_set k : _)
  obtain ⟨hka_ne, _, hd1, hd_after, hd_other⟩ :=
    steadyDelay_unique_one hK (by rw [cycleLen_one_two]; decide) hk₁
  let k_after : Fin (cycleLen (![1, 2] : Fin 2 → ℝ)) :=
    ⟨(k₁.val + 1) % cycleLen (![1, 2] : Fin 2 → ℝ), Nat.mod_lt _ hK⟩
  have hka_mem : k_after ∈ Finset.univ.erase k₁ :=
    Finset.mem_erase.mpr ⟨hka_ne, Finset.mem_univ _⟩
  have hcard_rest : ((Finset.univ.erase k₁).erase k_after).card = 1 := by
    rw [Finset.card_erase_of_mem hka_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, cycleLen_one_two]
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard_rest
  have hk₀_mem : k₀ ∈ (Finset.univ.erase k₁).erase k_after := by rw [hk₀]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hk₀_mem
  have hd0 : steadyDelay hK sched k₀ = 0 := hd_other k₀ hk₀_mem.2.1 hk₀_mem.1
  have hA49 : delayAdaptiveSqSum hK sched γ = 49 * γ ^ 2 / 36 := by
    rw [delayAdaptiveSqSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁),
      ← Finset.add_sum_erase (Finset.univ.erase k₁) _ hka_mem, hk₀, Finset.sum_singleton]
    have hd1_eq : steadyDelay hK sched k₁ = 2 := by rw [hd1, cycleLen_one_two]
    have hda_eq : steadyDelay hK sched k_after = 1 := hd_after
    rw [hd1_eq, hda_eq, hd0]
    norm_num
    ring
  have hmax : maxTime (![1, 2] : Fin 2 → ℝ) = 2 := by
    simpa using maxTime_one_nat (N := 2) (by decide)
  refine ⟨hA49, fun hγ heq ↦ hγ ?_⟩
  rw [hA49, hmax, harmonicMeanTime_one_two, Fin.sum_univ_two] at heq
  norm_num at heq
  have hsq : γ ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp hsq

/-- Specialization of the `α_DA` and `A_DA` `(1, 2)` counterexamples to
`canonicalSchedule ![1, 2]`. -/
theorem delayAdaptive_alpha_sq_canonical_one_two (γ : ℝ) :
    delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two)
        (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ = 11 * γ / 6 ∧
      delayAdaptiveSqSum (cycleLen_pos isHarmonicPeriods_one_two)
        (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ = 49 * γ ^ 2 / 36 ∧
      (γ ≠ 0 →
        delayAdaptiveAlpha (cycleLen_pos isHarmonicPeriods_one_two)
            (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ ≠ 5 * γ / 3 ∧
          delayAdaptiveSqSum (cycleLen_pos isHarmonicPeriods_one_two)
            (canonicalSchedule (![1, 2] : Fin 2 → ℝ)) γ ≠ γ ^ 2) := by
  have ha := delayAdaptiveAlpha_one_two (isCyclicSchedule_canonicalSchedule _) γ
  have hb := delayAdaptiveSqSum_one_two (isCyclicSchedule_canonicalSchedule _) γ
  have hmax : maxTime (![1, 2] : Fin 2 → ℝ) = 2 := by
    simpa using maxTime_one_nat (N := 2) (by decide)
  refine ⟨ha.1, hb.1, fun hγ ↦ ⟨?_, ?_⟩⟩
  · have hneq := ha.2 hγ
    rw [hmax, harmonicMeanTime_one_two, Fin.sum_univ_two] at hneq
    norm_num at hneq
    exact fun heq ↦ hneq (by rw [heq]; ring)
  · have hneq := hb.2 hγ
    rw [hmax, harmonicMeanTime_one_two, Fin.sum_univ_two] at hneq
    norm_num at hneq
    exact fun heq ↦ hneq (by rw [heq]; ring)

/-- Computation times `(1, 100)` satisfy `IsHarmonicPeriods`. -/
theorem isHarmonicPeriods_one_hundred : IsHarmonicPeriods (![1, 100] : Fin 2 → ℝ) := by
  simpa using isHarmonicPeriods_one_nat (N := 100) (by decide)

/-- Cycle length for `τ = ![1, 100]` equals `101`. -/
theorem cycleLen_one_hundred : cycleLen (![1, 100] : Fin 2 → ℝ) = 101 := by
  simpa using (workerCount_one_nat (N := 100) (by decide)).2.2

/-- Exact delay slot counts for `τ = ![1, 100]`: `99` slots of worker `0` have delay `0`,
`1` slot has delay `1`, and worker `1`'s slot has delay `100`. -/
theorem steadyDelay_one_hundred_counts
    {sched : Fin (cycleLen (![1, 100] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 100] : Fin 2 → ℝ) sched) :
    (Finset.univ.filter fun k ↦ sched k = 0 ∧
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_hundred) sched k = 0).card = 99 ∧
      (Finset.univ.filter fun k ↦ sched k = 0 ∧
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_hundred) sched k = 1).card = 1 ∧
      (∀ k, sched k = 1 →
        steadyDelay (cycleLen_pos isHarmonicPeriods_one_hundred) sched k = 100) := by
  have hds := delay_summary_one_nat (N := 100) (by decide) (by simpa using hsched) 1
  simpa using ⟨hds.1, hds.2.1, hds.2.2.1⟩

/-- Erratum counterexample (`τ = ![1, 100]`): `delayAdaptiveGamma sched γ 0 = 199 * γ / 2 ≠
10000 * γ / 101` for `γ ≠ 0`. -/
theorem delayAdaptiveGamma_one_hundred_zero
    {sched : Fin (cycleLen (![1, 100] : Fin 2 → ℝ)) → Fin 2}
    (hsched : IsCyclicSchedule (![1, 100] : Fin 2 → ℝ) sched) (γ : ℝ) :
    delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred) sched γ 0 = 199 * γ / 2 ∧
      delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred) sched γ 1 = γ / 101 ∧
      (γ ≠ 0 →
        delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred) sched γ 0 ≠
          10000 * γ / 101) := by
  have hds := (delay_summary_one_nat (N := 100) (by decide) (by simpa using hsched) γ).2.2.2
  have h199 : delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred) sched γ 0 =
      199 * γ / 2 := by have h := hds.1; norm_num at h; simpa using (by linarith : _ = _)
  have h101 : delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred) sched γ 1 =
      γ / 101 := by have h := hds.2; norm_num at h; simpa using h
  exact ⟨h199, h101, fun hγ heq ↦ hγ (by rw [h199] at heq; linarith)⟩

/-- Specialization of the `(1, 100)` erratum counterexample to `canonicalSchedule ![1, 100]`. -/
theorem delayAdaptiveGamma_canonical_one_hundred_zero (γ : ℝ) :
    delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred)
        (canonicalSchedule (![1, 100] : Fin 2 → ℝ)) γ 0 = 199 * γ / 2 ∧
      (γ ≠ 0 →
        delayAdaptiveGamma (cycleLen_pos isHarmonicPeriods_one_hundred)
          (canonicalSchedule (![1, 100] : Fin 2 → ℝ)) γ 0 ≠ 10000 * γ / 101) :=
  let h := delayAdaptiveGamma_one_hundred_zero (isCyclicSchedule_canonicalSchedule _) γ
  ⟨h.1, h.2.2⟩

/-- General partition identity: for any cyclic schedule `sched : Fin K → Fin n` in which worker
`i` appears at least once, `∑_{k : sched k = i} (1 + steadyDelay k) = K`. -/
theorem sum_one_add_steadyDelay_eq {n K : ℕ} (hK : 0 < K) (sched : Fin K → Fin n) (i : Fin n)
    (hne : (Finset.univ.filter fun k : Fin K ↦ sched k = i).Nonempty) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ sched k = i),
        (1 + (steadyDelay hK sched k : ℝ)) = (K : ℝ) := by
  let I := Finset.univ.filter fun k : Fin K ↦ sched k = i; let k_last := I.max' hne
  have hk_last_sched : sched k_last = i := (Finset.mem_filter.mp (Finset.max'_mem I hne)).2
  let J : Fin K → Finset ℕ := fun k ↦ Finset.Ioc (prevDelivery hK sched k) (K + k.val)
  have hJ_card : ∀ k ∈ I, (J k).card = 1 + steadyDelay hK sched k := fun k _ ↦ by
    have := prevDelivery_lt hK sched k; rw [Nat.card_Ioc, steadyDelay]; omega
  have hk_last_le_prev : ∀ k ∈ I, k_last.val ≤ prevDelivery hK sched k := fun k hk ↦ by
    have hki : sched k = i := (Finset.mem_filter.mp hk).2
    refine Finset.le_max' (prevDeliverySet hK sched k) k_last.val (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := k_last.isLt; omega), ?_⟩)
    simp only [periodicWorker_def, Nat.mod_eq_of_lt k_last.isLt, Fin.eta, hk_last_sched, hki]
  have hbiUnion : I.biUnion J = Finset.Ioc k_last.val (K + k_last.val) := by
    ext s; rw [Finset.mem_biUnion, Finset.mem_Ioc]; constructor
    · rintro ⟨k, hk, hs⟩; rw [Finset.mem_Ioc] at hs
      have hkle : k.val ≤ k_last.val := Finset.le_max' I k hk
      exact ⟨lt_of_le_of_lt (hk_last_le_prev k hk) hs.1, le_trans hs.2 (by omega)⟩
    · rintro ⟨hs1, hs2⟩
      let T := (Finset.Ico s (K + k_last.val + 1)).filter fun t ↦ periodicWorker hK sched t = i
      have hT_ne : T.Nonempty := ⟨K + k_last.val, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hs2, by omega⟩, by simpa [Nat.one_mul] using
          (periodicWorker_mul_add hK sched 1 k_last.isLt).trans hk_last_sched⟩⟩
      let t_min := T.min' hT_ne; have ht_mem := Finset.mem_filter.mp (Finset.min'_mem T hT_ne)
      have ht_lo : s ≤ t_min := (Finset.mem_Ico.mp ht_mem.1).1
      have ht_hi : t_min < K + k_last.val + 1 := (Finset.mem_Ico.mp ht_mem.1).2
      have hK_le : K ≤ t_min := by
        by_contra hlt; have ht_lt : t_min < K := not_le.mp hlt; let k' : Fin K := ⟨t_min, ht_lt⟩
        have hmod : (⟨t_min % K, Nat.mod_lt t_min hK⟩ : Fin K) = k' :=
          Fin.ext (Nat.mod_eq_of_lt ht_lt)
        have hpw : periodicWorker hK sched t_min = sched k' := by simp [periodicWorker_def, hmod]
        have hle : k'.val ≤ k_last.val := Finset.le_max' I k'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw ▸ ht_mem.2⟩)
        have : k'.val = t_min := rfl; omega
      have hk_lt : t_min - K < K := by have := k_last.isLt; omega
      let k : Fin K := ⟨t_min - K, hk_lt⟩; have hk_val : k.val = t_min - K := rfl
      have hk_mem : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← periodicWorker_mul_add hK sched 1 hk_lt, show 1 * K + k.val = t_min by omega]
        exact ht_mem.2⟩
      have hprev_lt_s : prevDelivery hK sched k < s := by
        by_contra hle; have hprev_lt := prevDelivery_lt hK sched k
        have hprev_mem : prevDelivery hK sched k ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨not_lt.mp hle, by omega⟩,
            (periodicWorker_prevDelivery hK sched k).trans (Finset.mem_filter.mp hk_mem).2⟩
        have hmin := Finset.min'_le T _ hprev_mem
        change t_min ≤ prevDelivery hK sched k at hmin; omega
      exact ⟨k, hk_mem, Finset.mem_Ioc.mpr ⟨hprev_lt_s, by omega⟩⟩
  have hdisj : (I : Set (Fin K)).PairwiseDisjoint J := by
    intro k₁ hk₁ k₂ hk₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro s hs₁ hs₂; rw [Finset.mem_Ioc] at hs₁ hs₂
    have hi₁ : sched k₁ = i := (Finset.mem_filter.mp hk₁).2
    have hi₂ : sched k₂ = i := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
    · have hpw := periodicWorker_mul_add hK sched 1 k₁.isLt; rw [Nat.one_mul, hi₁, ← hi₂] at hpw
      have hle := Finset.le_max' (prevDeliverySet hK sched k₂) (K + k₁.val)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpw⟩)
      change K + k₁.val ≤ prevDelivery hK sched k₂ at hle; omega
    · exact hne (Fin.ext heq)
    · have hpw := periodicWorker_mul_add hK sched 1 k₂.isLt; rw [Nat.one_mul, hi₂, ← hi₁] at hpw
      have hle := Finset.le_max' (prevDeliverySet hK sched k₁) (K + k₂.val)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpw⟩)
      change K + k₂.val ≤ prevDelivery hK sched k₁ at hle; omega
  have hnat : ∑ k ∈ I, (1 + steadyDelay hK sched k) = K := by
    calc ∑ k ∈ I, (1 + steadyDelay hK sched k)
        = ∑ k ∈ I, (J k).card := Finset.sum_congr rfl fun k hk ↦ (hJ_card k hk).symm
      _ = (I.biUnion J).card := (Finset.card_biUnion hdisj).symm
      _ = (Finset.Ioc k_last.val (K + k_last.val)).card := by rw [hbiUnion]
      _ = K := by rw [Nat.card_Ioc]; omega
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hcast; exact hcast

/-- Sharp repaired cycle-sum identity: `∑_{k : sched k = i} (1 + steadyDelay k) = cycleLen τ`. -/
theorem sum_one_add_steadyDelay_eq_cycleLen {n : ℕ} [NeZero n] {τ : Fin n → ℝ}
    (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (i : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ sched k = i),
        (1 + (steadyDelay (cycleLen_pos hτ) sched k : ℝ)) = (cycleLen τ : ℝ) :=
  sum_one_add_steadyDelay_eq (cycleLen_pos hτ) sched i (by
    rw [← Finset.card_pos, isCyclicSchedule_iff.mp hsched i]; exact workerCount_pos hτ i)

/-- Sharp repaired cycle-average delay:
`K_i⁻¹ ∑_{k : sched k = i} steadyDelay k = τ_i * n / τ_H - 1`. -/
theorem avg_steadyDelay_eq {n : ℕ} [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) (i : Fin n) :
    (workerCount τ i : ℝ)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k ↦ sched k = i),
          (steadyDelay (cycleLen_pos hτ) sched k : ℝ) =
      τ i * (n : ℝ) / harmonicMeanTime τ - 1 := by
  have hsum := sum_one_add_steadyDelay_eq_cycleLen hτ hsched i
  have hcard : ((Finset.univ.filter fun k ↦ sched k = i).card : ℝ) = workerCount τ i := by
    rw [isCyclicSchedule_iff.mp hsched i]
  have hdelay_sum : ∑ k ∈ Finset.univ.filter (fun k ↦ sched k = i),
      (steadyDelay (cycleLen_pos hτ) sched k : ℝ) = (cycleLen τ : ℝ) - (workerCount τ i : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hsum; linarith
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  rw [hdelay_sum, mul_sub, inv_mul_cancel₀ (Nat.cast_pos.mpr (workerCount_pos hτ i)).ne',
    cycleLen_eq_mul_div_harmonicMeanTime hτ, workerCount_cast_eq_div hτ i]
  field_simp [(maxTime_pos hpos).ne', (harmonicMeanTime_pos hpos).ne', (hpos i).ne']

/-- Sharp repaired lower bound for `delayAdaptiveGamma`: for `γ ≥ 0`,
`γ * τ_max * τ_H / (n * τ_i^2) ≤ delayAdaptiveGamma sched γ i`. -/
theorem delayAdaptiveGamma_ge {n : ℕ} [NeZero n] {τ : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched) {γ : ℝ}
    (hγ : 0 ≤ γ) (i : Fin n) :
    γ * maxTime τ * harmonicMeanTime τ / ((n : ℝ) * τ i ^ 2) ≤
      delayAdaptiveGamma (cycleLen_pos hτ) sched γ i := by
  let I := Finset.univ.filter fun k ↦ sched k = i
  let a : Fin (cycleLen τ) → ℝ := fun k ↦ 1 + (steadyDelay (cycleLen_pos hτ) sched k : ℝ)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun k ↦ Real.sqrt (a k)) (fun k ↦ (Real.sqrt (a k))⁻¹)
  have hfg : ∑ k ∈ I, Real.sqrt (a k) * (Real.sqrt (a k))⁻¹ = (workerCount τ i : ℝ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha_pos k)),
      Finset.sum_const, nsmul_eq_mul, mul_one, isCyclicSchedule_iff.mp hsched i]
  have hf2 : ∑ k ∈ I, Real.sqrt (a k) ^ 2 = (cycleLen τ : ℝ) := by
    rw [Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_pos k).le]
    exact sum_one_add_steadyDelay_eq_cycleLen hτ hsched i
  have hg2 : ∑ k ∈ I, (Real.sqrt (a k))⁻¹ ^ 2 = ∑ k ∈ I, (a k)⁻¹ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow, Real.sq_sqrt (ha_pos k).le]
  rw [hfg, hf2, hg2] at hcs
  have hinv_ge : (workerCount τ i : ℝ) ^ 2 / (cycleLen τ : ℝ) ≤ ∑ k ∈ I, (a k)⁻¹ :=
    (div_le_iff₀' (Nat.cast_pos.mpr (cycleLen_pos hτ))).mpr hcs
  have hgamma_eq : delayAdaptiveGamma (cycleLen_pos hτ) sched γ i = γ * ∑ k ∈ I, (a k)⁻¹ := by
    rw [delayAdaptiveGamma_def, Finset.mul_sum, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [a]; ring
  have hpos := (isHarmonicPeriods_iff.mp hτ).1
  have hleft : γ * maxTime τ * harmonicMeanTime τ / ((n : ℝ) * τ i ^ 2) =
      γ * ((workerCount τ i : ℝ) ^ 2 / (cycleLen τ : ℝ)) := by
    rw [workerCount_cast_eq_div hτ i, cycleLen_eq_mul_div_harmonicMeanTime hτ]
    field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0),
      (maxTime_pos hpos).ne', (harmonicMeanTime_pos hpos).ne', (hpos i).ne']
  rw [hgamma_eq, hleft]; exact mul_le_mul_of_nonneg_left hinv_ge hγ

end DelayAdaptiveSection8

/-! ### Section 10: 1D Examples -/

section ExamplesSection10

private lemma isMinOn_sq_add_const_iff {a b c : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hf : ∀ y, f y = a * (y - c) ^ 2 + b) (x : ℝ) : IsMinOn f Set.univ x ↔ x = c := by
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun h y ↦ ?_⟩
  · have hle := hmin c; rw [hf x, hf c] at hle
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x - c)] : (x - c) ^ 2 = 0)]
  · subst h; rw [hf x, hf y]; nlinarith [sq_nonneg (y - x)]

/-- Two-worker 1D objectives `F₁(x) = (x - 4)^2`, `F₂(x) = 2(x + 3)^2` (Section 10.1). -/
def exTenOneObj : Fin 2 → ℝ → ℝ := ![fun x ↦ (x - 4) ^ 2, fun x ↦ 2 * (x + 3) ^ 2]

/-- Unique global minimizer of `uniformObj 2 exTenOneObj` is `-2/3` (Section 10.1). -/
theorem exTenOne_uniformObj_isMinOn_iff (x : ℝ) :
    IsMinOn (uniformObj 2 exTenOneObj) Set.univ x ↔ x = -2 / 3 :=
  isMinOn_sq_add_const_iff (a := 3 / 2) (b := 49 / 3) (c := -2 / 3) (by norm_num) _ (fun y ↦ by
    rw [uniformObj_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((y - 4) ^ 2 + 2 * (y + 3) ^ 2) = _; ring) x

/-- Unique global minimizer of `freqWeightedObj ![1, 2] exTenOneObj` is `1/2` (Section 10.1). -/
theorem exTenOne_freqWeightedObj_isMinOn_iff (x : ℝ) :
    IsMinOn (freqWeightedObj (![1, 2] : Fin 2 → ℝ) exTenOneObj) Set.univ x ↔ x = 1 / 2 :=
  isMinOn_sq_add_const_iff (a := 4 / 3) (b := 49 / 3) (c := 1 / 2) (by norm_num) _ (fun y ↦ by
    rw [freqWeightedObj_apply, Fin.sum_univ_two, freqWeights_apply, freqWeights_apply,
      Fin.sum_univ_two]
    change (1 : ℝ)⁻¹ / (1⁻¹ + 2⁻¹) * (y - 4) ^ 2 + 2⁻¹ / (1⁻¹ + 2⁻¹) * (2 * (y + 3) ^ 2) = _
    norm_num; ring) x

/-- Two-worker 1D objectives `F₁(x) = (x - 1)^2`, `F₂(x) = (x + 1)^2` (Section 10.2). -/
def exTenTwoObj : Fin 2 → ℝ → ℝ := ![fun x ↦ (x - 1) ^ 2, fun x ↦ (x + 1) ^ 2]

/-- Unique global minimizer of `uniformObj 2 exTenTwoObj` is `0` (Section 10.2). -/
theorem exTenTwo_uniformObj_isMinOn_iff (x : ℝ) :
    IsMinOn (uniformObj 2 exTenTwoObj) Set.univ x ↔ x = 0 :=
  isMinOn_sq_add_const_iff (a := 1) (b := 1) (c := 0) one_pos _ (fun y ↦ by
    rw [uniformObj_apply, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((y - 1) ^ 2 + (y + 1) ^ 2) = _; ring) x

/-- Unique global minimizer of `exTenTwoObj 0` (`F₁(x) = (x - 1)^2`) is `1` (Section 10.2). -/
theorem exTenTwo_workerZero_isMinOn_iff (x : ℝ) :
    IsMinOn (exTenTwoObj 0) Set.univ x ↔ x = 1 :=
  isMinOn_sq_add_const_iff (a := 1) (b := 0) (c := 1) one_pos _ (fun y ↦ by
    change (y - 1) ^ 2 = _; ring) x

/-- Unique global minimizer of `freqWeightedObj ![1, 100] exTenTwoObj` is `99 / 101`
(Section 10.2). -/
theorem exTenTwo_freqWeightedObj_isMinOn_iff (x : ℝ) :
    IsMinOn (freqWeightedObj (![1, 100] : Fin 2 → ℝ) exTenTwoObj) Set.univ x ↔
      x = 99 / 101 :=
  isMinOn_sq_add_const_iff (a := 1) (b := 400 / 10201) (c := 99 / 101) one_pos _ (fun y ↦ by
    rw [freqWeightedObj_apply, Fin.sum_univ_two, freqWeights_apply, freqWeights_apply,
      Fin.sum_univ_two]
    change (1 : ℝ)⁻¹ / (1⁻¹ + 100⁻¹) * (y - 1) ^ 2 + 100⁻¹ / (1⁻¹ + 100⁻¹) * (y + 1) ^ 2 = _
    norm_num; ring) x

end ExamplesSection10

end Papers.arxiv_2605_13434

end
