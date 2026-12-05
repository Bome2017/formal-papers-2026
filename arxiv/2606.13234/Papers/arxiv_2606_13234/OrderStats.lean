module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Uniform order-statistic spacings and Poisson-weighted moments

This module develops the order-statistics and Poisson-series moment identities needed for the
exact velocity-position step $\mathscr{S}_h^{\mathrm{E}}$ and the Lyapunov drift analysis of
`[EBE]` / `[SEBES]` in A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from mixture
distributions* (`arXiv:2606.13234v1`).

## Main definitions

* `Papers.arxiv_2606_13234.unitUniformMeasure`: Lebesgue measure restricted to `(0, 1]`.
* `Papers.arxiv_2606_13234.uniformIntervalMeasure`: uniform probability law on `(0, t]` for
  `0 < t` (and `Measure.dirac 0` otherwise).
* `Papers.arxiv_2606_13234.orderStatTuple`, `Papers.arxiv_2606_13234.orderStatMeasure`:
  sorted `n`-tuple of i.i.d. uniform samples on `[0, t]` and its pushforward probability law.
* `Papers.arxiv_2606_13234.jumpBoundary`, `Papers.arxiv_2606_13234.jumpSpacing`:
  augmented jump boundaries `0 = τ₀ ≤ τ₁ ≤ ⋯ ≤ τₙ ≤ τₙ₊₁ = t` and inter-jump spacings
  `τ_{i+1} - τ_i`.
* `Papers.arxiv_2606_13234.coeffA`, `Papers.arxiv_2606_13234.coeffB`,
  `Papers.arxiv_2606_13234.sigmaVV`, `Papers.arxiv_2606_13234.aCoeff`,
  `Papers.arxiv_2606_13234.sigmaXX`, `Papers.arxiv_2606_13234.sigmaXV`:
  the random coefficients and Cholesky covariance entries for the $\mathrm{E}$-step.

## Main results

* `integral_orderStat_jumpBoundary`, `integral_orderStat_jumpSpacing`: exact order-statistic
  expectations `E[τ_i] = t * i / (n + 1)` and `E[τ_{k+1} - τ_k] = t / (n + 1)`.
* `aCoeff_succ_rec`, `sigmaXV_sq_le_sigmaXX_mul_sigmaVV`: recurrence and Cauchy-Schwarz
  nonnegativity of the conditional Schur complement `σ_xx - σ_xv^2 / σ_vv ≥ 0`.
* `poissonExp_coeffB`, `poissonExp_coeffB_sq`, `poissonExp_coeffA`,
  `poissonExp_coeffA_mul_coeffB`: exact Poisson expectations over `N ~ Poisson(λ t)`.
* Explicit uniform quadratic remainder bounds for `E[B]`, `E[B^2]`, `E[A]`, `E[A * B]`,
  `E[A^2]`, `E[sigmaXX]`, `E[|sigmaXV|]`, and `E[1 - cos^{2N} φ]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

/-! ### Uniform and order-statistics measures -/

/-- The standard uniform probability measure on `(0, 1]`. -/
def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

theorem unitUniformMeasure_def :
    unitUniformMeasure = volume.restrict (Set.Ioc 0 1) :=
  rfl

private theorem unitUniformMeasure_eq_tauCeti :
    unitUniformMeasure = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [unitUniformMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]

/-- The uniform probability measure on `(0, 1]` is a probability measure. -/
instance isProbabilityMeasure_unitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := by
  rw [unitUniformMeasure_eq_tauCeti]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one

/-- The uniform probability measure on `(0, t]` when `0 < t`, and `Measure.dirac 0` otherwise. -/
def uniformIntervalMeasure (t : ℝ) : Measure ℝ :=
  if 0 < t then (ENNReal.ofReal t)⁻¹ • volume.restrict (Set.Ioc 0 t) else Measure.dirac 0

theorem uniformIntervalMeasure_def (t : ℝ) :
    uniformIntervalMeasure t =
      if 0 < t then (ENNReal.ofReal t)⁻¹ • volume.restrict (Set.Ioc 0 t)
      else Measure.dirac 0 :=
  rfl

@[simp]
theorem uniformIntervalMeasure_one :
    uniformIntervalMeasure 1 = unitUniformMeasure := by
  simp [uniformIntervalMeasure, unitUniformMeasure]

@[simp]
theorem uniformIntervalMeasure_zero :
    uniformIntervalMeasure 0 = Measure.dirac 0 := by
  simp [uniformIntervalMeasure]

private theorem uniformIntervalMeasure_eq_tauCeti {t : ℝ} (ht : 0 < t) :
    uniformIntervalMeasure t = TauCeti.Probability.uniformMeasure 0 t := by
  rw [uniformIntervalMeasure_def, ite_eq_left ht, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero]

/-- For every `t : ℝ`, `uniformIntervalMeasure t` is a probability measure. -/
instance isProbabilityMeasure_uniformIntervalMeasure (t : ℝ) :
    IsProbabilityMeasure (uniformIntervalMeasure t) := by
  by_cases ht : 0 < t
  · rw [uniformIntervalMeasure_eq_tauCeti ht]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  · rw [uniformIntervalMeasure_def, ite_eq_right ht]
    infer_instance

/-- When `0 < t`, `uniformIntervalMeasure t` is the pushforward of `unitUniformMeasure` under
`(t * ·)`. -/
theorem map_unitUniformMeasure_mul {t : ℝ} (ht : 0 < t) :
    unitUniformMeasure.map (fun x : ℝ ↦ t * x) = uniformIntervalMeasure t := by
  rw [unitUniformMeasure_eq_tauCeti, uniformIntervalMeasure_eq_tauCeti ht]
  simpa only [zero_add, sub_zero] using TauCeti.Probability.map_uniformMeasure_affine ht

/-- When `0 ≤ t`, `uniformIntervalMeasure t` is supported a.e. on `[0, t]`. -/
theorem ae_mem_Icc_uniformIntervalMeasure {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂(uniformIntervalMeasure t), x ∈ Set.Icc 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [uniformIntervalMeasure_zero]
  · rw [uniformIntervalMeasure_eq_tauCeti ht_pos]
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    exact Set.Ioc_subset_Icc_self hx

/-- The increasingly sorted `n`-tuple obtained from `u : Fin n → ℝ`. -/
def orderStatTuple {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  u ∘ Tuple.sort u

theorem orderStatTuple_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    orderStatTuple u i = u (Tuple.sort u i) :=
  rfl

private theorem orderStatTuple_eq_tauCeti {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    orderStatTuple u i = TauCeti.orderStatistic i u :=
  (TauCeti.orderStatistic_def i u).symm

/-- `orderStatTuple u` is monotone. -/
theorem monotone_orderStatTuple {n : ℕ} (u : Fin n → ℝ) :
    Monotone (orderStatTuple u) :=
  Tuple.monotone_sort u

/-- `orderStatTuple` is measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_orderStatTuple (n : ℕ) :
    Measurable (orderStatTuple (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hfn : (fun u : Fin n → ℝ ↦ orderStatTuple u i) = TauCeti.orderStatistic i := by
    funext u
    exact orderStatTuple_eq_tauCeti u i
  rw [hfn]
  exact TauCeti.measurable_orderStatistic i

/-- Scaling a tuple by a nonnegative scalar commutes with sorting into `orderStatTuple`. -/
theorem orderStatTuple_smul {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (u : Fin n → ℝ) :
    orderStatTuple (fun j ↦ t * u j) = fun i ↦ t * orderStatTuple u i := by
  funext i
  rw [orderStatTuple_eq_tauCeti, orderStatTuple_eq_tauCeti]
  exact TauCeti.orderStatistic_comp_of_monotone (t * ·) (monotone_mul_left_of_nonneg ht) i u

private theorem measurable_smul_pi (n : ℕ) (t : ℝ) :
    Measurable (fun (τ : Fin n → ℝ) i ↦ t * τ i) :=
  measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)

/-- The law of the sorted `n`-tuple of independent uniform samples on `[0, t]`. -/
def orderStatMeasure (n : ℕ) (t : ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi (fun _ : Fin n ↦ uniformIntervalMeasure t)).map orderStatTuple

theorem orderStatMeasure_def (n : ℕ) (t : ℝ) :
    orderStatMeasure n t =
      (Measure.pi (fun _ : Fin n ↦ uniformIntervalMeasure t)).map orderStatTuple :=
  rfl

/-- `orderStatMeasure n t` is a probability measure for all `n : ℕ` and `t : ℝ`. -/
instance isProbabilityMeasure_orderStatMeasure (n : ℕ) (t : ℝ) :
    IsProbabilityMeasure (orderStatMeasure n t) := by
  refine ⟨?_⟩
  rw [orderStatMeasure_def, Measure.map_apply (measurable_orderStatTuple n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- When `0 < t`, `orderStatMeasure n t` is the coordinatewise `t`-scaling pushforward of
`orderStatMeasure n 1`. -/
theorem orderStatMeasure_eq_map_smul {n : ℕ} {t : ℝ} (ht : 0 < t) :
    orderStatMeasure n t = (orderStatMeasure n 1).map (fun τ i ↦ t * τ i) := by
  have hpi : (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure t) =
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).map (fun u j ↦ t * u j) := by
    simp_rw [← map_unitUniformMeasure_mul ht]
    rw [← Measure.pi_map_pi (f := fun _ : Fin n ↦ fun x : ℝ ↦ t * x)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
  have hcomp : orderStatTuple ∘ (fun (u : Fin n → ℝ) j ↦ t * u j) =
      (fun τ i ↦ t * τ i) ∘ orderStatTuple := by
    funext u
    exact orderStatTuple_smul ht.le u
  rw [orderStatMeasure_def, hpi,
    Measure.map_map (measurable_orderStatTuple n) (measurable_smul_pi n t),
    hcomp, ← Measure.map_map (measurable_smul_pi n t) (measurable_orderStatTuple n),
    ← uniformIntervalMeasure_one, ← orderStatMeasure_def]

/-- When `0 ≤ t`, samples from `orderStatMeasure n t` lie a.e. in `[0, t]^n` and are monotone. -/
theorem ae_mem_Icc_and_monotone_orderStatMeasure {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ τ ∂(orderStatMeasure n t), (∀ k, τ k ∈ Set.Icc 0 t) ∧ Monotone τ := by
  have h1set : {τ : Fin n → ℝ | ∀ k, τ k ∈ Set.Icc 0 t} =
      ⋂ k : Fin n, (fun τ : Fin n → ℝ ↦ τ k) ⁻¹' Set.Icc 0 t := by ext τ; simp
  have h2set : {τ : Fin n → ℝ | Monotone τ} =
      ⋂ (i : Fin n) (j : Fin n), if i ≤ j then {τ | τ i ≤ τ j} else Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Monotone]
    exact ⟨fun h i j ↦ by split_ifs with hij <;> [exact h hij; trivial],
      fun h i j hij ↦ by simpa [hij] using h i j⟩
  have hset : MeasurableSet {τ : Fin n → ℝ | (∀ k, τ k ∈ Set.Icc 0 t) ∧ Monotone τ} := by
    have hinter : {τ : Fin n → ℝ | (∀ k, τ k ∈ Set.Icc 0 t) ∧ Monotone τ} =
        {τ : Fin n → ℝ | ∀ k, τ k ∈ Set.Icc 0 t} ∩ {τ : Fin n → ℝ | Monotone τ} := rfl
    rw [hinter]
    refine (h1set ▸ MeasurableSet.iInter fun k ↦
      measurableSet_Icc.preimage (measurable_pi_apply k)).inter ?_
    rw [h2set]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · exact MeasurableSet.univ
  rw [orderStatMeasure_def, ae_map_iff (measurable_orderStatTuple n).aemeasurable hset]
  have h_ae : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure t),
      ∀ j, u j ∈ Set.Icc 0 t :=
    ae_all_iff.mpr fun _ ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_mem_Icc_uniformIntervalMeasure ht)
  filter_upwards [h_ae] with u hu
  exact ⟨fun k ↦ hu (Tuple.sort u k), monotone_orderStatTuple u⟩

/-- Conditional a.e. boundedness and monotonicity of `orderStatMeasure n t`. -/
theorem ae_mem_Icc_and_monotone_orderStatMeasure_imp (n : ℕ) (t : ℝ) :
    ∀ᵐ τ ∂(orderStatMeasure n t), 0 ≤ t → (∀ k, τ k ∈ Set.Icc 0 t) ∧ Monotone τ := by
  by_cases ht : 0 ≤ t
  · filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht] with τ hτ _ using hτ
  · exact Filter.Eventually.of_forall fun _ h ↦ (ht h).elim

/-! ### Jump boundaries and inter-jump spacings -/

/-- Augmented jump times on `[0, t]`: `0` at index `0`, `τ ⟨i - 1, _⟩` for `1 ≤ i ≤ n`, and `t`
for `i > n`. -/
def jumpBoundary (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i = 0 then 0 else if hi : i ≤ n then τ ⟨i - 1, by omega⟩ else t

@[simp]
theorem jumpBoundary_zero (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) :
    jumpBoundary n t τ 0 = 0 := by
  simp [jumpBoundary]

@[simp]
theorem jumpBoundary_succ_fin {n : ℕ} (t : ℝ) (τ : Fin n → ℝ) (j : Fin n) :
    jumpBoundary n t τ (j.1 + 1) = τ j := by
  simp [jumpBoundary, j.isLt]

@[simp]
theorem jumpBoundary_of_gt {n : ℕ} (t : ℝ) (τ : Fin n → ℝ) {i : ℕ} (hi : n < i) :
    jumpBoundary n t τ i = t := by
  have hi0 : i ≠ 0 := by omega
  have hin : ¬ i ≤ n := not_le.mpr hi
  simp [jumpBoundary, hi0, hin]

theorem jumpBoundary_succ_self (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) :
    jumpBoundary n t τ (n + 1) = t :=
  jumpBoundary_of_gt t τ (Nat.lt_succ_self n)

@[fun_prop]
theorem measurable_jumpBoundary (n : ℕ) (t : ℝ) (i : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ jumpBoundary n t τ i) := by
  by_cases hi0 : i = 0
  · subst hi0; simp [jumpBoundary]
  · by_cases hin : i ≤ n
    · have hfn : (fun τ : Fin n → ℝ ↦ jumpBoundary n t τ i) =
          fun τ ↦ τ ⟨i - 1, by omega⟩ := funext fun τ ↦ by simp [jumpBoundary, hi0, hin]
      exact hfn ▸ measurable_pi_apply _
    · have hfn : (fun τ : Fin n → ℝ ↦ jumpBoundary n t τ i) = fun _ ↦ t :=
        funext fun τ ↦ by simp [jumpBoundary, hi0, hin]
      exact hfn ▸ measurable_const

/-- The `i`-th inter-jump spacing `τ_{i+1} - τ_i` for `τ : Fin n → ℝ` on `[0, t]`. -/
def jumpSpacing (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) (i : ℕ) : ℝ :=
  jumpBoundary n t τ (i + 1) - jumpBoundary n t τ i

theorem jumpSpacing_def (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) (i : ℕ) :
    jumpSpacing n t τ i = jumpBoundary n t τ (i + 1) - jumpBoundary n t τ i :=
  rfl

@[fun_prop]
theorem measurable_jumpSpacing (n : ℕ) (t : ℝ) (i : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ jumpSpacing n t τ i) :=
  (measurable_jumpBoundary n t (i + 1)).sub (measurable_jumpBoundary n t i)

/-- Monotonicity of `jumpBoundary` for monotone tuples bounded in `[0, t]`. -/
theorem monotone_jumpBoundary {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    Monotone (jumpBoundary n t τ) := by
  intro i j hij
  dsimp only [jumpBoundary]
  split_ifs
  · exact le_rfl
  · exact (hIcc _).1
  · exact ht
  · omega
  · exact hmono (Fin.mk_le_mk.mpr (by omega))
  · exact (hIcc _).2
  · omega
  · omega
  · exact le_rfl

/-- Every `jumpBoundary` value lies in `[0, t]` when `τ` takes values in `[0, t]`. -/
theorem jumpBoundary_mem_Icc {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (i : ℕ) :
    jumpBoundary n t τ i ∈ Set.Icc 0 t := by
  dsimp only [jumpBoundary]
  split_ifs
  · exact ⟨le_rfl, ht⟩
  · exact hIcc _
  · exact ⟨ht, le_rfl⟩

/-- Nonnegativity of `jumpSpacing` for monotone tuples bounded in `[0, t]`. -/
theorem jumpSpacing_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) (i : ℕ) :
    0 ≤ jumpSpacing n t τ i :=
  sub_nonneg.mpr (monotone_jumpBoundary ht hIcc hmono (Nat.le_succ i))

/-- Each `jumpSpacing` is bounded above by `t` when `τ` takes values in `[0, t]`. -/
theorem jumpSpacing_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (i : ℕ) :
    jumpSpacing n t τ i ≤ t := by
  have hi := (jumpBoundary_mem_Icc ht hIcc i).1
  have hi1 := (jumpBoundary_mem_Icc ht hIcc (i + 1)).2
  dsimp only [jumpSpacing]
  linarith

/-- The `(n + 1)` inter-jump spacings telescope to `t`. -/
@[simp]
theorem sum_jumpSpacing_range (n : ℕ) (t : ℝ) (τ : Fin n → ℝ) :
    ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i = t := by
  simp_rw [jumpSpacing_def]
  rw [Finset.sum_range_sub (fun i ↦ jumpBoundary n t τ i) (n + 1),
    jumpBoundary_succ_self, jumpBoundary_zero, sub_zero]

/-- Any partial sum of spacings over a subset of `Finset.range (n + 1)` is at most `t`. -/
theorem sum_jumpSpacing_subset_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) {s : Finset ℕ}
    (hs : s ⊆ Finset.range (n + 1)) :
    ∑ i ∈ s, jumpSpacing n t τ i ≤ t := by
  calc
    ∑ i ∈ s, jumpSpacing n t τ i
        ≤ ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ jumpSpacing_nonneg ht hIcc hmono i
    _ = t := sum_jumpSpacing_range n t τ

/-! ### Order-statistic expectations -/

/-- Integrability of `jumpBoundary n t · i` under `orderStatMeasure n t`. -/
theorem integrable_jumpBoundary {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    Integrable (fun τ : Fin n → ℝ ↦ jumpBoundary n t τ i) (orderStatMeasure n t) := by
  refine Integrable.of_bound (measurable_jumpBoundary n t i).aestronglyMeasurable t ?_
  filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht] with τ hτ
  have hmem := jumpBoundary_mem_Icc ht hτ.1 i
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Integrability of `jumpSpacing n t · i` under `orderStatMeasure n t`. -/
theorem integrable_jumpSpacing {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    Integrable (fun τ : Fin n → ℝ ↦ jumpSpacing n t τ i) (orderStatMeasure n t) :=
  (integrable_jumpBoundary ht (i + 1)).sub (integrable_jumpBoundary ht i)

/-- Expectation of the `i`-th order statistic on `[0, t]`: `E[τ_i] = t * (i + 1) / (n + 1)`. -/
theorem integral_orderStat_eval {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ∫ τ, τ i ∂(orderStatMeasure n t) = t * ((i : ℝ) + 1) / ((n : ℝ) + 1) := by
  have h1 : ∫ τ, τ i ∂(orderStatMeasure n 1) = ((i : ℝ) + 1) / ((n : ℝ) + 1) := by
    have ha : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (n : ℝ) - i := by rw [sub_pos]; exact_mod_cast i.isLt
    have heq : (fun u : Fin n → ℝ ↦ orderStatTuple u i) = TauCeti.orderStatistic i :=
      funext fun u ↦ orderStatTuple_eq_tauCeti u i
    have him := integral_map
      (μ := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.measurable_orderStatistic i).aemeasurable measurable_id.aestronglyMeasurable
    simp only [id_eq] at him
    rw [orderStatMeasure_def, uniformIntervalMeasure_one, unitUniformMeasure_eq_tauCeti,
      integral_map (measurable_orderStatTuple n).aemeasurable
        (measurable_pi_apply i).aestronglyMeasurable,
      heq, ← him, TauCeti.Probability.map_orderStatistic_pi_uniformMeasure i,
      TauCeti.Probability.integral_id_betaMeasure ha hb]
    ring_nf
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hzero : (fun τ : Fin n → ℝ ↦ τ i) =ᵐ[orderStatMeasure n 0] fun _ ↦ 0 := by
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure le_rfl] with τ hτ
      have h0 := hτ.1 i
      simp only [Set.mem_Icc] at h0
      linarith
    rw [integral_congr_ae hzero]
    simp
  · rw [orderStatMeasure_eq_map_smul ht_pos,
      integral_map (measurable_smul_pi n t).aemeasurable
        (measurable_pi_apply i).aestronglyMeasurable]
    change ∫ τ, t * τ i ∂(orderStatMeasure n 1) = _
    rw [integral_const_mul, h1]
    ring

/-- Expectation of the `i`-th jump boundary on `[0, t]` (`0 ≤ i ≤ n + 1`):
`E[τ_i] = t * i / (n + 1)`. -/
theorem integral_orderStat_jumpBoundary {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {i : ℕ}
    (hi : i ≤ n + 1) :
    ∫ τ, jumpBoundary n t τ i ∂(orderStatMeasure n t) =
      t * (i : ℝ) / ((n : ℝ) + 1) := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hin : i ≤ n
    · have hfn : (fun τ : Fin n → ℝ ↦ jumpBoundary n t τ i) =
          fun τ ↦ τ ⟨i - 1, by omega⟩ := funext fun τ ↦ by simp [jumpBoundary, hi0, hin]
      rw [hfn, integral_orderStat_eval ht ⟨i - 1, by omega⟩]
      have hcast : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hi0)]; ring
      rw [hcast]
    · have hin1 : i = n + 1 := by omega
      subst hin1
      simp only [jumpBoundary_succ_self, integral_const, probReal_univ, smul_eq_mul, one_mul,
        Nat.cast_add, Nat.cast_one]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp

/-- Expectation of each inter-jump spacing on `[0, t]` (`k ≤ n`):
`E[τ_{k+1} - τ_k] = t / (n + 1)`. -/
theorem integral_orderStat_jumpSpacing {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : k ≤ n) :
    ∫ τ, jumpSpacing n t τ k ∂(orderStatMeasure n t) = t / ((n : ℝ) + 1) := by
  simp_rw [jumpSpacing_def]
  rw [integral_sub (integrable_jumpBoundary ht (k + 1)) (integrable_jumpBoundary ht k),
    integral_orderStat_jumpBoundary ht (by omega),
    integral_orderStat_jumpBoundary ht (by omega)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ### Random coefficients and Cholesky covariance entries for the E-step -/

/-- Random velocity-to-position drift coefficient `A_n = ∑_{i=0}^n cos^i(φ) (τ_{i+1} - τ_i)`. -/
def coeffA (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (Real.cos φ) ^ i * jumpSpacing n t τ i

/-- Deterministic velocity damping coefficient `B_n = cos^n(φ)`. -/
def coeffB (φ : ℝ) (n : ℕ) : ℝ :=
  (Real.cos φ) ^ n

/-- Normalized velocity variance `σ_{vv} = (1 - cos^{2n}(φ)) / sin^2(φ)` for `n ≥ 1`, and `1`
for `n = 0`. -/
def sigmaVV (φ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (1 - (Real.cos φ) ^ (2 * n)) / (Real.sin φ) ^ 2

/-- Weights `a_l = ∑_{i=l}^n (τ_{i+1} - τ_i) cos^{i-l}(φ)` (`1 ≤ l ≤ n`) appearing in the
Cholesky factorization of the velocity-position covariance. -/
def aCoeff (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc l n, jumpSpacing n t τ i * (Real.cos φ) ^ (i - l)

/-- Position variance factor `σ_{xx} = ∑_{l=1}^n a_l^2` (`0` when `n = 0`). -/
def sigmaXX (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  if n = 0 then 0 else ∑ l ∈ Finset.range n, (aCoeff φ t τ (l + 1)) ^ 2

/-- Position-velocity covariance factor `σ_{xv} = ∑_{l=1}^n a_l cos^{n-l}(φ)`
(`0` when `n = 0`). -/
def sigmaXV (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  if n = 0 then 0
  else ∑ l ∈ Finset.range n, aCoeff φ t τ (l + 1) * (Real.cos φ) ^ (n - (l + 1))

theorem coeffA_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    coeffA φ t τ =
      ∑ i ∈ Finset.range (n + 1), (Real.cos φ) ^ i * jumpSpacing n t τ i :=
  rfl

theorem coeffB_def (φ : ℝ) (n : ℕ) : coeffB φ n = (Real.cos φ) ^ n :=
  rfl

theorem sigmaVV_def (φ : ℝ) (n : ℕ) :
    sigmaVV φ n = if n = 0 then 1 else (1 - (Real.cos φ) ^ (2 * n)) / (Real.sin φ) ^ 2 :=
  rfl

theorem aCoeff_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) (l : ℕ) :
    aCoeff φ t τ l =
      ∑ i ∈ Finset.Icc l n, jumpSpacing n t τ i * (Real.cos φ) ^ (i - l) :=
  rfl

theorem sigmaXX_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    sigmaXX φ t τ =
      if n = 0 then 0 else ∑ l ∈ Finset.range n, (aCoeff φ t τ (l + 1)) ^ 2 :=
  rfl

theorem sigmaXV_def (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    sigmaXV φ t τ =
      if n = 0 then 0
      else ∑ l ∈ Finset.range n, aCoeff φ t τ (l + 1) * (Real.cos φ) ^ (n - (l + 1)) :=
  rfl

theorem sigmaVV_zero (φ : ℝ) : sigmaVV φ 0 = 1 := by simp [sigmaVV]
theorem sigmaXX_zero (φ t : ℝ) (τ : Fin 0 → ℝ) : sigmaXX φ t τ = 0 := by simp [sigmaXX]
theorem sigmaXV_zero (φ t : ℝ) (τ : Fin 0 → ℝ) : sigmaXV φ t τ = 0 := by simp [sigmaXV]

theorem sigmaXX_eq_sum_Icc (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    sigmaXX φ t τ = ∑ l ∈ Finset.Icc 1 n, (aCoeff φ t τ l) ^ 2 := by
  cases n with
  | zero => simp [sigmaXX]
  | succ m =>
    simp only [sigmaXX, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        by have := Finset.mem_Icc.mp hb; omega⟩)
      (fun _ _ ↦ rfl)

theorem sigmaXV_eq_sum_Icc (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    sigmaXV φ t τ = ∑ l ∈ Finset.Icc 1 n, aCoeff φ t τ l * (Real.cos φ) ^ (n - l) := by
  cases n with
  | zero => simp [sigmaXV]
  | succ m =>
    simp only [sigmaXV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        by have := Finset.mem_Icc.mp hb; omega⟩)
      (fun _ _ ↦ rfl)

@[fun_prop]
theorem measurable_coeffA (φ t : ℝ) (n : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ coeffA φ t τ) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_jumpSpacing n t i)

@[fun_prop]
theorem measurable_aCoeff (φ t : ℝ) (n l : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ aCoeff φ t τ l) :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_jumpSpacing n t i).mul measurable_const

@[fun_prop]
theorem measurable_sigmaXX (φ t : ℝ) (n : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ sigmaXX φ t τ) := by
  cases n with
  | zero => simp [sigmaXX]
  | succ m =>
    simp only [sigmaXX, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.measurable_sum _ fun l _ ↦ (measurable_aCoeff φ t (m + 1) (l + 1)).pow_const 2

@[fun_prop]
theorem measurable_sigmaXV (φ t : ℝ) (n : ℕ) :
    Measurable (fun τ : Fin n → ℝ ↦ sigmaXV φ t τ) := by
  cases n with
  | zero => simp [sigmaXV]
  | succ m =>
    simp only [sigmaXV, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Finset.measurable_sum _ fun l _ ↦
      (measurable_aCoeff φ t (m + 1) (l + 1)).mul measurable_const

/-- Backward recurrence for `a_l`: `a_l = (τ_{l+1} - τ_l) + cos(φ) * a_{l+1}` for `l ≤ n`. -/
theorem aCoeff_succ_rec (φ t : ℝ) {n : ℕ} (τ : Fin n → ℝ) {l : ℕ} (hl : l ≤ n) :
    aCoeff φ t τ l = jumpSpacing n t τ l + Real.cos φ * aCoeff φ t τ (l + 1) := by
  have hins : Finset.Icc l n = insert l (Finset.Icc (l + 1) n) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : l ∉ Finset.Icc (l + 1) n := by simp only [Finset.mem_Icc]; omega
  rw [aCoeff, aCoeff, hins, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hil : l + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [show i - l = (i - (l + 1)) + 1 by omega, pow_succ']
  ring

/-- When `sin(φ) ≠ 0` and `n ≠ 0`, `σ_{vv}` equals the geometric sum `∑_{k=0}^{n-1} cos^{2k}(φ)`.
-/
theorem geom_sum_cos_sq_eq_sigmaVV {φ : ℝ} (hsin : Real.sin φ ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range n, ((Real.cos φ) ^ 2) ^ k = sigmaVV φ n := by
  rw [sigmaVV, ite_eq_right hn]
  have hsin_sq : (Real.sin φ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have h1c : 1 - (Real.cos φ) ^ 2 = (Real.sin φ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have hgeom := geom_sum_mul_neg ((Real.cos φ) ^ 2) n
  rw [h1c, ← pow_mul] at hgeom
  exact eq_div_of_mul_eq hsin_sq hgeom

/-- Nonnegativity of the Schur complement `σ_{xv}^2 ≤ σ_{xx} * σ_{vv}` when `sin(φ) ≠ 0`. -/
theorem sigmaXV_sq_le_sigmaXX_mul_sigmaVV {φ : ℝ} (hsin : Real.sin φ ≠ 0) (t : ℝ)
    {n : ℕ} (τ : Fin n → ℝ) :
    (sigmaXV φ t τ) ^ 2 ≤ sigmaXX φ t τ * sigmaVV φ n := by
  by_cases hn : n = 0
  · subst hn; simp [sigmaXV_zero, sigmaXX_zero, sigmaVV_zero]
  · have hvv : sigmaVV φ n = ∑ l ∈ Finset.range n, ((Real.cos φ) ^ (n - (l + 1))) ^ 2 := by
      rw [← geom_sum_cos_sq_eq_sigmaVV hsin hn,
        ← Finset.sum_range_reflect (fun k ↦ ((Real.cos φ) ^ 2) ^ k) n]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hln : l < n := Finset.mem_range.mp hl
      rw [show n - 1 - l = n - (l + 1) by omega, ← pow_mul, ← pow_mul, mul_comm]
    rw [sigmaXV, ite_eq_right hn, sigmaXX, ite_eq_right hn, hvv]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun l ↦ aCoeff φ t τ (l + 1)) (fun l ↦ (Real.cos φ) ^ (n - (l + 1)))

/-- Nonnegativity of `sigmaVV φ n` for all `φ : ℝ` and `n : ℕ`. -/
theorem sigmaVV_nonneg (φ : ℝ) (n : ℕ) : 0 ≤ sigmaVV φ n := by
  by_cases hn : n = 0
  · simp [sigmaVV, hn]
  · rw [sigmaVV, ite_eq_right hn]
    have hpow : (Real.cos φ) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq φ])
    exact div_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)

/-- Lower bound `1 ≤ sigmaVV φ n` whenever `sin(φ) ≠ 0`. -/
theorem one_le_sigmaVV {φ : ℝ} (hsin : Real.sin φ ≠ 0) (n : ℕ) : 1 ≤ sigmaVV φ n := by
  by_cases hn : n = 0
  · simp [sigmaVV, hn]
  · rw [← geom_sum_cos_sq_eq_sigmaVV hsin hn]
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)
    calc (1 : ℝ) = ((Real.cos φ) ^ 2) ^ 0 := (pow_zero _).symm
      _ ≤ ∑ k ∈ Finset.range n, ((Real.cos φ) ^ 2) ^ k :=
        Finset.single_le_sum (fun _ _ ↦ pow_nonneg (sq_nonneg _) _) h0

/-- Nonnegativity and unit upper bound for `coeffB` when `0 ≤ cos(φ)`. -/
theorem coeffB_nonneg {φ : ℝ} (hcos : 0 ≤ Real.cos φ) (n : ℕ) : 0 ≤ coeffB φ n :=
  pow_nonneg hcos n

theorem coeffB_le_one (φ : ℝ) (n : ℕ) : coeffB φ n ≤ 1 := by
  calc coeffB φ n ≤ |coeffB φ n| := le_abs_self _
    _ = |Real.cos φ| ^ n := abs_pow _ _
    _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)

/-- Strict positivity of `coeffA` when `0 < t` and `0 < cos(φ)`. -/
theorem coeffA_pos_of_cos_pos {φ t : ℝ} (ht : 0 < t) (hcos : 0 < Real.cos φ) {n : ℕ}
    {τ : Fin n → ℝ} (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    0 < coeffA φ t τ := by
  have hcos1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hmono_pow : ∀ i ∈ Finset.range (n + 1), (Real.cos φ) ^ n ≤ (Real.cos φ) ^ i :=
    fun i hi ↦ pow_le_pow_of_le_one hcos.le hcos1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hsum : (Real.cos φ) ^ n * t ≤ coeffA φ t τ := by
    calc (Real.cos φ) ^ n * t
        = ∑ _i ∈ Finset.range (n + 1), (Real.cos φ) ^ n * jumpSpacing n t τ _i := by
          rw [← Finset.mul_sum, sum_jumpSpacing_range]
      _ ≤ coeffA φ t τ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_right (hmono_pow i hi)
            (jumpSpacing_nonneg ht.le hIcc hmono i)
  exact lt_of_lt_of_le (mul_pos (pow_pos hcos n) ht) hsum

/-- Pointwise bound `|coeffA φ t τ| ≤ t` for monotone tuples in `[0, t]`. -/
theorem abs_coeffA_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    |coeffA φ t τ| ≤ t := by
  calc
    |coeffA φ t τ| ≤ ∑ i ∈ Finset.range (n + 1), |(Real.cos φ) ^ i * jumpSpacing n t τ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), jumpSpacing n t τ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (jumpSpacing_nonneg ht hIcc hmono i), abs_pow]
      calc |Real.cos φ| ^ i * jumpSpacing n t τ i
          ≤ 1 * jumpSpacing n t τ i := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
            (jumpSpacing_nonneg ht hIcc hmono i)
        _ = jumpSpacing n t τ i := one_mul _
    _ = t := sum_jumpSpacing_range n t τ

/-- Nonnegativity and upper bound `0 ≤ coeffA φ t τ ≤ t` when `0 ≤ cos(φ)`. -/
theorem coeffA_mem_Icc {φ t : ℝ} (ht : 0 ≤ t) (hcos : 0 ≤ Real.cos φ) {n : ℕ}
    {τ : Fin n → ℝ} (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    coeffA φ t τ ∈ Set.Icc 0 t :=
  ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hcos i)
    (jumpSpacing_nonneg ht hIcc hmono i), (le_abs_self _).trans (abs_coeffA_le ht hIcc hmono)⟩

/-- Pointwise bound `|a_l| ≤ t` for monotone tuples in `[0, t]`. -/
theorem abs_aCoeff_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) (l : ℕ) :
    |aCoeff φ t τ l| ≤ t := by
  calc
    |aCoeff φ t τ l| ≤ ∑ i ∈ Finset.Icc l n, |jumpSpacing n t τ i * (Real.cos φ) ^ (i - l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc l n, jumpSpacing n t τ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (jumpSpacing_nonneg ht hIcc hmono i), abs_pow]
      calc jumpSpacing n t τ i * |Real.cos φ| ^ (i - l)
          ≤ jumpSpacing n t τ i * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
            (jumpSpacing_nonneg ht hIcc hmono i)
        _ = jumpSpacing n t τ i := mul_one _
    _ ≤ t := sum_jumpSpacing_subset_le ht hIcc hmono fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)

/-- Nonnegativity of `sigmaXX`. -/
theorem sigmaXX_nonneg {φ t : ℝ} {n : ℕ} (τ : Fin n → ℝ) :
    0 ≤ sigmaXX φ t τ := by
  by_cases hn : n = 0
  · simp [sigmaXX, hn]
  · rw [sigmaXX, ite_eq_right hn]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise bound `sigmaXX φ t τ ≤ n * t^2` for monotone tuples in `[0, t]`. -/
theorem sigmaXX_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    sigmaXX φ t τ ≤ (n : ℝ) * t ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [sigmaXX]
  · rw [sigmaXX, ite_eq_right hn]
    calc ∑ l ∈ Finset.range n, (aCoeff φ t τ (l + 1)) ^ 2
        ≤ ∑ _l ∈ Finset.range n, t ^ 2 := Finset.sum_le_sum fun l _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_aCoeff_le ht hIcc hmono (l + 1)) 2
      _ = (n : ℝ) * t ^ 2 := by simp

/-- Pointwise bound `|sigmaXV φ t τ| ≤ n * t` for monotone tuples in `[0, t]`. -/
theorem abs_sigmaXV_le {φ t : ℝ} (ht : 0 ≤ t) {n : ℕ} {τ : Fin n → ℝ}
    (hIcc : ∀ k, τ k ∈ Set.Icc 0 t) (hmono : Monotone τ) :
    |sigmaXV φ t τ| ≤ (n : ℝ) * t := by
  by_cases hn : n = 0
  · subst hn; simp [sigmaXV]
  · rw [sigmaXV, ite_eq_right hn]
    calc |∑ l ∈ Finset.range n, aCoeff φ t τ (l + 1) * (Real.cos φ) ^ (n - (l + 1))|
        ≤ ∑ l ∈ Finset.range n, |aCoeff φ t τ (l + 1) * (Real.cos φ) ^ (n - (l + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.range n, t := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_pow]
          calc |aCoeff φ t τ (l + 1)| * |Real.cos φ| ^ (n - (l + 1))
              ≤ t * 1 ^ (n - (l + 1)) := by
                gcongr
                · exact abs_aCoeff_le ht hIcc hmono (l + 1)
                · exact Real.abs_cos_le_one φ
            _ = t := by simp
      _ = (n : ℝ) * t := by simp

/-- Conditional expectation of `coeffA` under `orderStatMeasure n t` (`0 ≤ t`). -/
theorem orderStatExp_coeffA (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ τ, coeffA φ t τ ∂(orderStatMeasure n t) =
      if Real.cos φ = 1 then t
      else t * (1 - (Real.cos φ) ^ (n + 1)) / (((n : ℝ) + 1) * (1 - Real.cos φ)) := by
  simp_rw [coeffA_def]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_jumpSpacing ht i).const_mul _]
  simp_rw [integral_const_mul]
  have hsum : ∑ i ∈ Finset.range (n + 1), (Real.cos φ) ^ i *
      ∫ τ, jumpSpacing n t τ i ∂(orderStatMeasure n t) =
      (∑ i ∈ Finset.range (n + 1), (Real.cos φ) ^ i) * (t / ((n : ℝ) + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_orderStat_jumpSpacing ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [hsum]
  split_ifs with hcos
  · simp only [hcos, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [geom_sum_eq hcos]
    have hdiv : (Real.cos φ ^ (n + 1) - 1) / (Real.cos φ - 1) =
        (1 - Real.cos φ ^ (n + 1)) / (1 - Real.cos φ) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hdiv, div_mul_div_comm, mul_comm (1 - Real.cos φ ^ (n + 1)) t,
      mul_comm (1 - Real.cos φ) ((n : ℝ) + 1)]

/-! ### Exact Poisson expectations -/

private theorem hasSum_expSeries_succ (a : ℝ) :
    HasSum (fun n : ℕ ↦ a ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp a - 1) := by
  have hexp : HasSum (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp a
  simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) 1).mpr hexp

private theorem cos_lt_one_of_Ioc_pi_div_two {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    Real.cos φ < 1 := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := Set.left_mem_Icc.mpr Real.pi_pos.le
  have hmemφ : φ ∈ Set.Icc 0 Real.pi := ⟨hφ0.le, by linarith [Real.pi_pos]⟩
  simpa only [Real.cos_zero] using Real.strictAntiOn_cos hmem0 hmemφ hφ0

/-- Exact Poisson expectation of `B_n = cos^n(φ)`: `E[B_N] = exp(-r * (1 - cos φ))`. -/
theorem poissonExp_coeffB (r : ℝ≥0) (φ : ℝ) :
    ∫ n : ℕ, coeffB φ n ∂(poissonMeasure r) = Real.exp (-(r : ℝ) * (1 - Real.cos φ)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, coeffB_def]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.cos φ)).tsum_eq]
  ring_nf

/-- Exact Poisson expectation of `B_n^2 = cos^{2n}(φ)`: `E[B_N^2] = exp(-r * sin^2 φ)`. -/
theorem poissonExp_coeffB_sq (r : ℝ≥0) (φ : ℝ) :
    ∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure r) =
      Real.exp (-(r : ℝ) * (Real.sin φ) ^ 2) := by
  rw [integral_poissonMeasure]
  have hsq : ∀ n : ℕ, (coeffB φ n) ^ 2 = ((Real.cos φ) ^ 2) ^ n := fun n ↦ by
    rw [coeffB_def, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [smul_eq_mul, hsq]
  rw [(TauCeti.Probability.hasSum_pow_poissonMeasure r ((Real.cos φ) ^ 2)).tsum_eq]
  have hsin : (Real.cos φ) ^ 2 - 1 = -(Real.sin φ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [hsin]
  ring_nf

/-- Exact Poisson expectation of `1 - cos^{2N}(φ)`: `E[1 - cos^{2N}(φ)] = 1 - exp(-r * sin^2 φ)`.
-/
theorem poissonExp_one_sub_coeffB_sq (r : ℝ≥0) (φ : ℝ) :
    ∫ n : ℕ, (1 - (Real.cos φ) ^ (2 * n)) ∂(poissonMeasure r) =
      1 - Real.exp (-(r : ℝ) * (Real.sin φ) ^ 2) := by
  have h1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (poissonMeasure r) := integrable_const 1
  have h2 : Integrable (fun n : ℕ ↦ (coeffB φ n) ^ 2) (poissonMeasure r) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [coeffB_def, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, abs_pow]
    have hpow1 : |Real.cos φ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
    nlinarith [pow_nonneg (abs_nonneg (Real.cos φ)) n]
  have hrewrite : (fun n : ℕ ↦ 1 - (Real.cos φ) ^ (2 * n)) =
      fun n : ℕ ↦ 1 - (coeffB φ n) ^ 2 := funext fun n ↦ by rw [coeffB_def, ← pow_mul, mul_comm n 2]
  rw [hrewrite, integral_sub h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
    poissonExp_coeffB_sq]

/-- Exact Poisson expectation of `E[coeffA | N]`:
`t` if `cos(φ) = 1`, else `(1 - exp(-λ * t * (1 - cos φ))) / (λ * (1 - cos φ))`. -/
theorem poissonExp_coeffA {lmd t : ℝ} (hlmd : 0 < lmd) (ht : 0 ≤ t) (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd.le ht⟩) =
      if Real.cos φ = 1 then t
      else (1 - Real.exp (-(lmd * t * (1 - Real.cos φ)))) / (lmd * (1 - Real.cos φ)) := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd.le ht⟩
  change ∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r) = _
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, orderStatExp_coeffA φ ht]
  split_ifs with hcos
  · simp_rw [mul_comm _ t]
    rw [tsum_mul_left, (hasSum_one_poissonMeasure r).tsum_eq, mul_one]
  · have h1c : 1 - Real.cos φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hcos)
    have hdenom : lmd * (1 - Real.cos φ) ≠ 0 := mul_ne_zero hlmd.ne' h1c
    have hsub := ((hasSum_expSeries_succ (lmd * t)).sub
      (hasSum_expSeries_succ (lmd * t * Real.cos φ))).mul_left
        (Real.exp (-(lmd * t)) / (lmd * (1 - Real.cos φ)))
    have hterm : (fun n : ℕ ↦
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) *
          (t * (1 - (Real.cos φ) ^ (n + 1)) / (((n : ℝ) + 1) * (1 - Real.cos φ)))) =
        fun n : ℕ ↦ (Real.exp (-(lmd * t)) / (lmd * (1 - Real.cos φ))) *
          ((lmd * t) ^ (n + 1) / ((n + 1).factorial : ℝ) -
            (lmd * t * Real.cos φ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      funext n
      have hr : (r : ℝ) = lmd * t := rfl
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hr, hfac, mul_pow, pow_succ', pow_succ' (lmd * t)]
      field_simp
      ring
    rw [hterm, hsub.tsum_eq]
    have hexp1 : Real.exp (-(lmd * t)) * Real.exp (lmd * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp (-(lmd * t)) * Real.exp (lmd * t * Real.cos φ) =
        Real.exp (-(lmd * t * (1 - Real.cos φ))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(lmd * t)) / (lmd * (1 - Real.cos φ)) *
          ((Real.exp (lmd * t) - 1) - (Real.exp (lmd * t * Real.cos φ) - 1))
        = (Real.exp (-(lmd * t)) * Real.exp (lmd * t) -
            Real.exp (-(lmd * t)) * Real.exp (lmd * t * Real.cos φ)) /
            (lmd * (1 - Real.cos φ)) := by ring
      _ = (1 - Real.exp (-(lmd * t * (1 - Real.cos φ)))) / (lmd * (1 - Real.cos φ)) := by
        rw [hexp1, hexp2]

/-- Simplified form of `poissonExp_coeffA` when `0 < φ ≤ π/2` (so `cos φ < 1`). -/
theorem poissonExp_coeffA_of_Ioc_pi_div_two {lmd t φ : ℝ} (hlmd : 0 < lmd) (ht : 0 ≤ t)
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    ∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd.le ht⟩) =
      (1 - Real.exp (-(lmd * t * (1 - Real.cos φ)))) / (lmd * (1 - Real.cos φ)) := by
  rw [poissonExp_coeffA hlmd ht φ, ite_eq_right (cos_lt_one_of_Ioc_pi_div_two hφ0 hφpi).ne]

/-- Exact Poisson expectation of `E[coeffA * coeffB | N]` when `cos φ ≠ 0` and `cos φ ≠ 1`:
`(exp(-λ t (1 - cos φ)) - exp(-λ t sin^2 φ)) / (λ * cos φ * (1 - cos φ))`. -/
theorem poissonExp_coeffA_mul_coeffB_of_ne {lmd t φ : ℝ} (hlmd : 0 < lmd) (ht : 0 ≤ t)
    (hcos0 : Real.cos φ ≠ 0) (hcos1 : Real.cos φ ≠ 1) :
    ∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd.le ht⟩) =
      (Real.exp (-(lmd * t * (1 - Real.cos φ))) - Real.exp (-(lmd * t * (Real.sin φ) ^ 2))) /
        (lmd * Real.cos φ * (1 - Real.cos φ)) := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd.le ht⟩
  change ∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
      ∂(poissonMeasure r) = _
  have hinner : ∀ n : ℕ, ∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t) =
      (Real.cos φ) ^ n * (t * (1 - (Real.cos φ) ^ (n + 1)) /
        (((n : ℝ) + 1) * (1 - Real.cos φ))) := fun n ↦ by
    rw [integral_mul_const, coeffB_def, orderStatExp_coeffA φ ht n, ite_eq_right hcos1, mul_comm]
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, hinner]
  have h1c : 1 - Real.cos φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hcos1)
  have hdenom : lmd * Real.cos φ * (1 - Real.cos φ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlmd.ne' hcos0) h1c
  have hsub := ((hasSum_expSeries_succ (lmd * t * Real.cos φ)).sub
    (hasSum_expSeries_succ (lmd * t * (Real.cos φ) ^ 2))).mul_left
      (Real.exp (-(lmd * t)) / (lmd * Real.cos φ * (1 - Real.cos φ)))
  have hterm : (fun n : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) *
        ((Real.cos φ) ^ n * (t * (1 - (Real.cos φ) ^ (n + 1)) /
          (((n : ℝ) + 1) * (1 - Real.cos φ))))) =
      fun n : ℕ ↦ (Real.exp (-(lmd * t)) / (lmd * Real.cos φ * (1 - Real.cos φ))) *
        ((lmd * t * Real.cos φ) ^ (n + 1) / ((n + 1).factorial : ℝ) -
          (lmd * t * (Real.cos φ) ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    funext n
    have hr : (r : ℝ) = lmd * t := rfl
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac0 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hpow_c2 : (lmd * t * (Real.cos φ) ^ 2) ^ (n + 1) =
        (lmd * t) ^ (n + 1) * (Real.cos φ) ^ n * (Real.cos φ) ^ (n + 1) * Real.cos φ := by
      rw [mul_pow, ← pow_mul, show 2 * (n + 1) = n + (n + 1) + 1 by omega, pow_add, pow_add,
        pow_one]
      ring
    rw [hr, hfac, hpow_c2, mul_pow, pow_succ' (lmd * t), pow_succ' (Real.cos φ)]
    field_simp
    ring
  rw [hterm, hsub.tsum_eq]
  have hexp1 : Real.exp (-(lmd * t)) * Real.exp (lmd * t * Real.cos φ) =
      Real.exp (-(lmd * t * (1 - Real.cos φ))) := by rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(lmd * t)) * Real.exp (lmd * t * (Real.cos φ) ^ 2) =
      Real.exp (-(lmd * t * (Real.sin φ) ^ 2)) := by
    rw [← Real.exp_add]; congr 1
    have hsin : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [hsin]; ring
  calc Real.exp (-(lmd * t)) / (lmd * Real.cos φ * (1 - Real.cos φ)) *
        ((Real.exp (lmd * t * Real.cos φ) - 1) -
          (Real.exp (lmd * t * (Real.cos φ) ^ 2) - 1))
      = (Real.exp (-(lmd * t)) * Real.exp (lmd * t * Real.cos φ) -
          Real.exp (-(lmd * t)) * Real.exp (lmd * t * (Real.cos φ) ^ 2)) /
          (lmd * Real.cos φ * (1 - Real.cos φ)) := by ring
    _ = (Real.exp (-(lmd * t * (1 - Real.cos φ))) -
          Real.exp (-(lmd * t * (Real.sin φ) ^ 2))) /
          (lmd * Real.cos φ * (1 - Real.cos φ)) := by rw [hexp1, hexp2]

/-- Exact Poisson expectation of `E[coeffA * coeffB | N]` for `0 < φ < π/2`. -/
theorem poissonExp_coeffA_mul_coeffB {lmd t φ : ℝ} (hlmd : 0 < lmd) (ht : 0 ≤ t)
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2) :
    ∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd.le ht⟩) =
      (Real.exp (-(lmd * t * (1 - Real.cos φ))) - Real.exp (-(lmd * t * (Real.sin φ) ^ 2))) /
        (lmd * Real.cos φ * (1 - Real.cos φ)) :=
  poissonExp_coeffA_mul_coeffB_of_ne hlmd ht
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφpi⟩).ne'
    (cos_lt_one_of_Ioc_pi_div_two hφ0 hφpi.le).ne

/-- Exact Poisson expectation of `E[coeffA * coeffB | N]` at `φ = π/2`: equals `t * exp(-λ t)`.
-/
theorem poissonExp_coeffA_mul_coeffB_pi_div_two {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) :
    ∫ n : ℕ, (∫ τ, coeffA (Real.pi / 2) t τ * coeffB (Real.pi / 2) n ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) =
      t * Real.exp (-(lmd * t)) := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change ∫ n : ℕ, (∫ τ, coeffA (Real.pi / 2) t τ * coeffB (Real.pi / 2) n
      ∂(orderStatMeasure n t)) ∂(poissonMeasure r) = _
  rw [integral_poissonMeasure]
  have hterm : ∀ n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) •
      (∫ τ, coeffA (Real.pi / 2) t τ * coeffB (Real.pi / 2) n ∂(orderStatMeasure n t)) =
      if n = 0 then t * Real.exp (-(lmd * t)) else 0 := by
    intro n
    cases n with
    | zero =>
      have hr : (r : ℝ) = lmd * t := rfl
      have hA : ∀ τ : Fin 0 → ℝ, coeffA (Real.pi / 2) t τ = t := fun τ ↦ by
        simp [coeffA_def, jumpSpacing_def]
      simp [coeffB_def, hA, hr, mul_comm]
    | succ m =>
      simp [coeffB_def, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero m)]
  rw [tsum_congr hterm, tsum_ite_eq 0 (fun _ ↦ t * Real.exp (-(lmd * t)))]

/-! ### Explicit non-asymptotic bounds and quadratic remainder estimates -/

private theorem zero_le_exp_neg_sub_one_sub (x : ℝ) :
    0 ≤ Real.exp (-x) - (1 - x) := by
  linarith [Real.add_one_le_exp (-x)]

private theorem monotone_half_sq_sub_exp_rem :
    Monotone (fun s : ℝ ↦ s ^ 2 / 2 - (Real.exp (-s) - (1 - s))) := by
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (Real.exp (-s) - (1 - s))
  have hderiv : ∀ s : ℝ, HasDerivAt g (Real.exp (-s) - (1 - s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) s s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 2)
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w) - (1 - w)) (1 - Real.exp (-s)) s := by
      convert (by simpa using (hasDerivAt_neg s).exp :
        HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-s)) s).sub
        (by simpa using (hasDerivAt_id s).const_sub 1 :
          HasDerivAt (fun w : ℝ ↦ (1 : ℝ) - w) (-1) s) using 1
      ring
    convert h1.sub h2 using 1
    ring
  refine monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt) fun s ↦ ?_
  rw [(hderiv s).deriv]
  exact zero_le_exp_neg_sub_one_sub s

private theorem exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  have hg0 := monotone_half_sq_sub_exp_rem hx
  dsimp only at hg0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero] at hg0
  linarith

private theorem exp_neg_sub_one_sub_diff_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ (Real.exp (-v) - (1 - v)) - (Real.exp (-u) - (1 - u)) ∧
      (Real.exp (-v) - (1 - v)) - (Real.exp (-u) - (1 - u)) ≤ ((v + u) / 2) * (v - u) := by
  constructor
  · have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h3 : 0 ≤ Real.exp (-u) := (Real.exp_pos (-u)).le
    have h4 : Real.exp (-u) * (1 - Real.exp (-(v - u))) ≤ 1 * (v - u) :=
      (mul_le_mul_of_nonneg_left h1 h3).trans
        (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr huv))
    have hexp : Real.exp (-u) * Real.exp (-(v - u)) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  · have hguv := monotone_half_sq_sub_exp_rem huv
    dsimp only at hguv
    linarith

/-- Explicit uniform quadratic error bound for `E[B_N]` (`0 ≤ λ`, `0 ≤ t`):
`|E[B_N] - (1 - λ (1 - cos φ) t)| ≤ (λ^2 (1 - cos φ)^2 / 2) * t^2`. -/
theorem abs_poissonExp_coeffB_sub_linear {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    |∫ n : ℕ, coeffB φ n ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) -
        (1 - lmd * (1 - Real.cos φ) * t)| ≤
      (lmd ^ 2 * (1 - Real.cos φ) ^ 2 / 2) * t ^ 2 := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change |∫ n : ℕ, coeffB φ n ∂(poissonMeasure r) - (1 - lmd * (1 - Real.cos φ) * t)| ≤ _
  rw [poissonExp_coeffB r φ]
  have hr : (r : ℝ) = lmd * t := rfl
  have hx : 0 ≤ lmd * (1 - Real.cos φ) * t :=
    mul_nonneg (mul_nonneg hlmd (sub_nonneg.mpr (Real.cos_le_one φ))) ht
  have h0 := zero_le_exp_neg_sub_one_sub (lmd * (1 - Real.cos φ) * t)
  have h1 := exp_neg_sub_one_sub_le hx
  rw [hr, show -(lmd * t) * (1 - Real.cos φ) = -(lmd * (1 - Real.cos φ) * t) by ring,
    abs_of_nonneg h0]
  linarith [show (lmd * (1 - Real.cos φ) * t) ^ 2 / 2 =
    (lmd ^ 2 * (1 - Real.cos φ) ^ 2 / 2) * t ^ 2 by ring]

/-- Simplified uniform bound `|E[B_N] - (1 - λ (1 - cos φ) t)| ≤ 2 λ^2 t^2`. -/
theorem abs_poissonExp_coeffB_sub_linear_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    |∫ n : ℕ, coeffB φ n ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) -
        (1 - lmd * (1 - Real.cos φ) * t)| ≤
      2 * lmd ^ 2 * t ^ 2 := by
  have hcos2 : (1 - Real.cos φ) ^ 2 ≤ 4 := by
    nlinarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
  calc |∫ n : ℕ, coeffB φ n ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) -
          (1 - lmd * (1 - Real.cos φ) * t)|
      ≤ (lmd ^ 2 * (1 - Real.cos φ) ^ 2 / 2) * t ^ 2 :=
        abs_poissonExp_coeffB_sub_linear hlmd ht φ
    _ ≤ (lmd ^ 2 * 4 / 2) * t ^ 2 := by gcongr
    _ = 2 * lmd ^ 2 * t ^ 2 := by ring

/-- Explicit uniform quadratic error bound for `E[B_N^2]`:
`|E[B_N^2] - (1 - λ sin^2(φ) t)| ≤ (λ^2 / 2) * t^2`. -/
theorem abs_poissonExp_coeffB_sq_sub_linear {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    |∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) -
        (1 - lmd * (Real.sin φ) ^ 2 * t)| ≤
      (lmd ^ 2 / 2) * t ^ 2 := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change |∫ n : ℕ, (coeffB φ n) ^ 2 ∂(poissonMeasure r) - (1 - lmd * (Real.sin φ) ^ 2 * t)| ≤ _
  rw [poissonExp_coeffB_sq r φ]
  have hr : (r : ℝ) = lmd * t := rfl
  have hx : 0 ≤ lmd * (Real.sin φ) ^ 2 * t := mul_nonneg (mul_nonneg hlmd (sq_nonneg _)) ht
  have h0 := zero_le_exp_neg_sub_one_sub (lmd * (Real.sin φ) ^ 2 * t)
  have h1 := exp_neg_sub_one_sub_le hx
  have hsin4 : (Real.sin φ) ^ 4 ≤ 1 := by
    have hs1 : (Real.sin φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [sq_nonneg (Real.sin φ)]
  rw [hr, show -(lmd * t) * (Real.sin φ) ^ 2 = -(lmd * (Real.sin φ) ^ 2 * t) by ring,
    abs_of_nonneg h0]
  calc Real.exp (-(lmd * (Real.sin φ) ^ 2 * t)) - (1 - lmd * (Real.sin φ) ^ 2 * t)
      ≤ (lmd * (Real.sin φ) ^ 2 * t) ^ 2 / 2 := h1
    _ = (lmd ^ 2 * (Real.sin φ) ^ 4 / 2) * t ^ 2 := by ring
    _ ≤ (lmd ^ 2 * 1 / 2) * t ^ 2 := by gcongr
    _ = (lmd ^ 2 / 2) * t ^ 2 := by ring

/-- Explicit uniform quadratic error bound for `E[A]`: `|E[A] - t| ≤ λ t^2`. -/
theorem abs_poissonExp_coeffA_sub_self {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    |∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) - t| ≤
      lmd * t ^ 2 := by
  rcases hlmd.eq_or_lt with rfl | hlmd_pos
  · let r : ℝ≥0 := ⟨0 * t, mul_nonneg le_rfl ht⟩
    have hr0 : r = 0 := Subtype.ext (zero_mul t)
    change |∫ n : ℕ, (∫ τ, coeffA φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r) - t| ≤ _
    rw [hr0, TauCeti.Probability.poissonMeasure_zero, integral_dirac,
      orderStatExp_coeffA φ ht 0]
    by_cases hcos : Real.cos φ = 1
    · simp [hcos]
    · have h1c : 1 - Real.cos φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hcos)
      rw [ite_eq_right hcos]
      simp only [Nat.cast_zero, zero_add, pow_one, one_mul]
      field_simp
      simp
  · rw [poissonExp_coeffA hlmd_pos ht φ]
    split_ifs with hcos
    · simp only [sub_self, abs_zero]
      positivity
    · have hcos_lt : Real.cos φ < 1 := lt_of_le_of_ne (Real.cos_le_one φ) hcos
      set α := lmd * (1 - Real.cos φ)
      have hα_pos : 0 < α := mul_pos hlmd_pos (sub_pos.mpr hcos_lt)
      have heq : (1 - Real.exp (-(lmd * t * (1 - Real.cos φ)))) / (lmd * (1 - Real.cos φ)) - t =
          -((Real.exp (-(α * t)) - (1 - α * t)) / α) := by
        have hα_ne : α ≠ 0 := hα_pos.ne'
        rw [show lmd * t * (1 - Real.cos φ) = α * t by simp only [α]; ring]
        field_simp
        ring
      rw [heq, abs_neg, abs_div, abs_of_nonneg (zero_le_exp_neg_sub_one_sub (α * t)),
        abs_of_pos hα_pos]
      calc (Real.exp (-(α * t)) - (1 - α * t)) / α
          ≤ ((α * t) ^ 2 / 2) / α := div_le_div_of_nonneg_right
            (exp_neg_sub_one_sub_le (mul_nonneg hα_pos.le ht)) hα_pos.le
        _ = (lmd * (1 - Real.cos φ) / 2) * t ^ 2 := by
          have hα_ne : α ≠ 0 := hα_pos.ne'
          simp only [α]; field_simp
        _ ≤ (lmd * 2 / 2) * t ^ 2 := by gcongr; linarith [Real.neg_one_le_cos φ]
        _ = lmd * t ^ 2 := by ring

/-- Explicit uniform quadratic error bound for `E[A * B]` when `0 < φ ≤ π/2` and `0 ≤ λ`,
`0 ≤ t`: `|E[A * B] - t| ≤ λ * t^2`. -/
theorem abs_poissonExp_coeffA_mul_coeffB_sub_self {lmd t φ : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t)
    (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    |∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) - t| ≤
      lmd * t ^ 2 := by
  rcases hlmd.eq_or_lt with rfl | hlmd_pos
  · let r : ℝ≥0 := ⟨0 * t, mul_nonneg le_rfl ht⟩
    have hr0 : r = 0 := Subtype.ext (zero_mul t)
    change |∫ n : ℕ, (∫ τ, coeffA φ t τ * coeffB φ n ∂(orderStatMeasure n t))
        ∂(poissonMeasure r) - t| ≤ _
    rw [hr0, TauCeti.Probability.poissonMeasure_zero, integral_dirac]
    simp [coeffB_def, coeffA_def, jumpSpacing_def]
  · rcases hφpi.eq_or_lt with rfl | hφ_lt
    · rw [poissonExp_coeffA_mul_coeffB_pi_div_two hlmd ht]
      have h0 : 0 ≤ t * (1 - Real.exp (-(lmd * t))) :=
        mul_nonneg ht (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlmd ht))))
      rw [show t * Real.exp (-(lmd * t)) - t = -(t * (1 - Real.exp (-(lmd * t)))) by ring,
        abs_neg, abs_of_nonneg h0]
      have h1 : 1 - Real.exp (-(lmd * t)) ≤ lmd * t := by
        linarith [Real.add_one_le_exp (-(lmd * t))]
      calc t * (1 - Real.exp (-(lmd * t))) ≤ t * (lmd * t) := by gcongr
        _ = lmd * t ^ 2 := by ring
    · rw [poissonExp_coeffA_mul_coeffB hlmd_pos ht hφ0 hφ_lt]
      have hcos_pos : 0 < Real.cos φ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩
      have hcos_lt : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ0 hφpi
      set a := lmd * (1 - Real.cos φ)
      set b := lmd * (Real.sin φ) ^ 2
      have hsin_sq : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq φ]
      have hba : b - a = lmd * Real.cos φ * (1 - Real.cos φ) := by simp only [a, b, hsin_sq]; ring
      have hba_pos : 0 < b - a := hba ▸ mul_pos (mul_pos hlmd_pos hcos_pos) (sub_pos.mpr hcos_lt)
      have ha_nn : 0 ≤ a * t := mul_nonneg (mul_nonneg hlmd (sub_nonneg.mpr hcos_lt.le)) ht
      have hab : a ≤ b := le_of_lt (sub_pos.mp hba_pos)
      have hdiff := exp_neg_sub_one_sub_diff_bounds ha_nn (mul_le_mul_of_nonneg_right hab ht)
      have heq : (Real.exp (-(lmd * t * (1 - Real.cos φ))) -
            Real.exp (-(lmd * t * (Real.sin φ) ^ 2))) /
            (lmd * Real.cos φ * (1 - Real.cos φ)) - t =
          -(((Real.exp (-(b * t)) - (1 - b * t)) -
            (Real.exp (-(a * t)) - (1 - a * t))) / (b - a)) := by
        have hba_ne : b - a ≠ 0 := hba_pos.ne'
        rw [← hba, show lmd * t * (1 - Real.cos φ) = a * t by simp only [a]; ring,
          show lmd * t * (Real.sin φ) ^ 2 = b * t by simp only [b]; ring]
        field_simp
        ring
      rw [heq, abs_neg, abs_div, abs_of_nonneg hdiff.1, abs_of_pos hba_pos]
      have hbound_num : (Real.exp (-(b * t)) - (1 - b * t)) -
          (Real.exp (-(a * t)) - (1 - a * t)) ≤ ((b + a) / 2 * t ^ 2) * (b - a) := by
        linarith [hdiff.2,
          show (b * t + a * t) / 2 * (b * t - a * t) = ((b + a) / 2 * t ^ 2) * (b - a) by ring]
      calc ((Real.exp (-(b * t)) - (1 - b * t)) -
            (Real.exp (-(a * t)) - (1 - a * t))) / (b - a)
          ≤ (((b + a) / 2 * t ^ 2) * (b - a)) / (b - a) :=
            div_le_div_of_nonneg_right hbound_num hba_pos.le
        _ = (b + a) / 2 * t ^ 2 := by
          have hba_ne : b - a ≠ 0 := hba_pos.ne'
          field_simp
        _ ≤ b * t ^ 2 := by gcongr; linarith [hba_pos]
        _ ≤ lmd * t ^ 2 := by
          gcongr
          have hs1 : (Real.sin φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
          calc b = lmd * (Real.sin φ) ^ 2 := rfl
            _ ≤ lmd * 1 := by gcongr
            _ = lmd := mul_one lmd

/-- Conditional second-moment bound `E[A^2 | N = n] ≤ t^2` (`0 ≤ t`, all `φ`). -/
theorem orderStatExp_coeffA_sq_le (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t) ≤ t ^ 2 := by
  have hle : ∀ᵐ τ ∂(orderStatMeasure n t), (coeffA φ t τ) ^ 2 ≤ t ^ 2 := by
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht] with τ hτ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeffA_le ht hτ.1 hτ.2) 2
  have hint : Integrable (fun τ : Fin n → ℝ ↦ (coeffA φ t τ) ^ 2) (orderStatMeasure n t) :=
    Integrable.of_bound ((measurable_coeffA φ t n).pow_const 2).aestronglyMeasurable (t ^ 2)
      (hle.mono fun _ h ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using h)
  calc ∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t)
      ≤ ∫ _ : Fin n → ℝ, t ^ 2 ∂(orderStatMeasure n t) :=
        integral_mono_ae hint (integrable_const _) hle
    _ = t ^ 2 := by simp

/-- Poisson second-moment bound `E[A^2] ≤ t^2` (`0 ≤ λ`, `0 ≤ t`, all `φ`). -/
theorem poissonExp_coeffA_sq_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) ≤
      t ^ 2 := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change ∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t)) ∂(poissonMeasure r) ≤ t ^ 2
  have hint : Integrable (fun n : ℕ ↦ ∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t))
      (poissonMeasure r) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (t ^ 2)
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact orderStatExp_coeffA_sq_le φ ht n)
  calc ∫ n : ℕ, (∫ τ, (coeffA φ t τ) ^ 2 ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
      ≤ ∫ _ : ℕ, t ^ 2 ∂(poissonMeasure r) :=
        integral_mono hint (integrable_const _) (orderStatExp_coeffA_sq_le φ ht)
    _ = t ^ 2 := by simp

/-- Conditional bound `E[σ_{xx} | N = n] ≤ n * t^2` (`0 ≤ t`). -/
theorem orderStatExp_sigmaXX_le (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t) ≤ (n : ℝ) * t ^ 2 := by
  have hle : ∀ᵐ τ ∂(orderStatMeasure n t), sigmaXX φ t τ ≤ (n : ℝ) * t ^ 2 := by
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht] with τ hτ
    exact sigmaXX_le ht hτ.1 hτ.2
  have hint : Integrable (fun τ : Fin n → ℝ ↦ sigmaXX φ t τ) (orderStatMeasure n t) :=
    Integrable.of_bound (measurable_sigmaXX φ t n).aestronglyMeasurable ((n : ℝ) * t ^ 2)
      (hle.mono fun τ h ↦ by simpa [Real.norm_of_nonneg (sigmaXX_nonneg τ)] using h)
  calc ∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t)
      ≤ ∫ _ : Fin n → ℝ, (n : ℝ) * t ^ 2 ∂(orderStatMeasure n t) :=
        integral_mono_ae hint (integrable_const _) hle
    _ = (n : ℝ) * t ^ 2 := by simp

/-- Poisson expectation bound `E[σ_{xx}] ≤ λ * t^3` (`0 ≤ λ`, `0 ≤ t`). -/
theorem poissonExp_sigmaXX_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) ≤
      lmd * t ^ 3 := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r) ≤ _
  have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hdom : Integrable (fun n : ℕ ↦ (n : ℝ) * t ^ 2) (poissonMeasure r) :=
    hnat.mul_const (t ^ 2)
  have hint : Integrable (fun n : ℕ ↦ ∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
      (poissonMeasure r) :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sigmaXX_nonneg _)]
        exact orderStatExp_sigmaXX_le φ ht n)
  calc ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
      ≤ ∫ n : ℕ, (n : ℝ) * t ^ 2 ∂(poissonMeasure r) :=
        integral_mono hint hdom (orderStatExp_sigmaXX_le φ ht)
    _ = (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r)) * t ^ 2 := integral_mul_const _ _
    _ = (r : ℝ) * t ^ 2 := by rw [TauCeti.Probability.integral_natCast_poissonMeasure]
    _ = lmd * t ^ 3 := by have hr : (r : ℝ) = lmd * t := rfl; rw [hr]; ring

/-- Linear-in-`t` bound `E[σ_{xx}] ≤ λ * t` when `0 ≤ t ≤ 1`. -/
theorem poissonExp_sigmaXX_le_linear {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht0⟩) ≤
      lmd * t := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ t := by nlinarith
  exact (poissonExp_sigmaXX_le hlmd ht0 φ).trans (mul_le_mul_of_nonneg_left ht3 hlmd)

/-- Conditional bound `E[|σ_{xv}| | N = n] ≤ n * t` (`0 ≤ t`). -/
theorem orderStatExp_abs_sigmaXV_le (φ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t) ≤ (n : ℝ) * t := by
  have hle : ∀ᵐ τ ∂(orderStatMeasure n t), |sigmaXV φ t τ| ≤ (n : ℝ) * t := by
    filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht] with τ hτ
    exact abs_sigmaXV_le ht hτ.1 hτ.2
  have hint : Integrable (fun τ : Fin n → ℝ ↦ |sigmaXV φ t τ|) (orderStatMeasure n t) :=
    Integrable.of_bound
      (continuous_abs.measurable.comp (measurable_sigmaXV φ t n)).aestronglyMeasurable
      ((n : ℝ) * t) (hle.mono fun _ h ↦ by simpa [Real.norm_eq_abs, abs_abs] using h)
  calc ∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t)
      ≤ ∫ _ : Fin n → ℝ, (n : ℝ) * t ∂(orderStatMeasure n t) :=
        integral_mono_ae hint (integrable_const _) hle
    _ = (n : ℝ) * t := by simp

/-- Poisson expectation bound `E[|σ_{xv}|] ≤ λ * t^2` (`0 ≤ λ`, `0 ≤ t`). -/
theorem poissonExp_abs_sigmaXV_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) ≤
      lmd * t ^ 2 := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change ∫ n : ℕ, (∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t)) ∂(poissonMeasure r) ≤ _
  have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hdom : Integrable (fun n : ℕ ↦ (n : ℝ) * t) (poissonMeasure r) := hnat.mul_const t
  have hint : Integrable (fun n : ℕ ↦ ∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t))
      (poissonMeasure r) :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        exact orderStatExp_abs_sigmaXV_le φ ht n)
  calc ∫ n : ℕ, (∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t)) ∂(poissonMeasure r)
      ≤ ∫ n : ℕ, (n : ℝ) * t ∂(poissonMeasure r) :=
        integral_mono hint hdom (orderStatExp_abs_sigmaXV_le φ ht)
    _ = (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r)) * t := integral_mul_const _ _
    _ = (r : ℝ) * t := by rw [TauCeti.Probability.integral_natCast_poissonMeasure]
    _ = lmd * t ^ 2 := by have hr : (r : ℝ) = lmd * t := rfl; rw [hr]; ring

/-- Linear-in-`t` bound `E[|σ_{xv}|] ≤ λ * t` when `0 ≤ t ≤ 1`. -/
theorem poissonExp_abs_sigmaXV_le_linear {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, |sigmaXV φ t τ| ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht0⟩) ≤
      lmd * t := by
  have ht2 : t ^ 2 ≤ t := by nlinarith
  exact (poissonExp_abs_sigmaXV_le hlmd ht0 φ).trans (mul_le_mul_of_nonneg_left ht2 hlmd)

/-- Explicit Poisson bound `E[1 - cos^{2N}(φ)] ≤ λ * t`. -/
theorem poissonExp_one_sub_coeffB_sq_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht : 0 ≤ t) (φ : ℝ) :
    ∫ n : ℕ, (1 - (Real.cos φ) ^ (2 * n)) ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht⟩) ≤
      lmd * t := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht⟩
  change ∫ n : ℕ, (1 - (Real.cos φ) ^ (2 * n)) ∂(poissonMeasure r) ≤ lmd * t
  rw [poissonExp_one_sub_coeffB_sq r φ]
  have hr : (r : ℝ) = lmd * t := rfl
  have h1 : 1 - Real.exp (-(r : ℝ) * (Real.sin φ) ^ 2) ≤ (r : ℝ) * (Real.sin φ) ^ 2 := by
    linarith [Real.add_one_le_exp (-(r : ℝ) * (Real.sin φ) ^ 2)]
  have hs1 : (Real.sin φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  calc 1 - Real.exp (-(r : ℝ) * (Real.sin φ) ^ 2)
      ≤ (r : ℝ) * (Real.sin φ) ^ 2 := h1
    _ ≤ (r : ℝ) * 1 := by gcongr
    _ = lmd * t := by rw [mul_one, hr]

/-- Linear-in-`t` bound on the Cholesky trace factor `sin^2(φ) σ_{xx} + (1 - cos^{2N} φ)`:
its Poisson expectation is at most `2 * λ * t` when `0 ≤ t ≤ 1`. -/
theorem poissonExp_traceFactor_le {lmd t : ℝ} (hlmd : 0 ≤ lmd) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (φ : ℝ) :
    ∫ n : ℕ, (∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n)))
        ∂(orderStatMeasure n t))
        ∂(poissonMeasure ⟨lmd * t, mul_nonneg hlmd ht0⟩) ≤
      2 * lmd * t := by
  let r : ℝ≥0 := ⟨lmd * t, mul_nonneg hlmd ht0⟩
  change ∫ n : ℕ, (∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n)))
      ∂(orderStatMeasure n t)) ∂(poissonMeasure r) ≤ 2 * lmd * t
  have hinner : ∀ n : ℕ,
      ∫ τ, ((Real.sin φ) ^ 2 * sigmaXX φ t τ + (1 - (Real.cos φ) ^ (2 * n)))
          ∂(orderStatMeasure n t) =
        (Real.sin φ) ^ 2 * (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t)) +
          (1 - (Real.cos φ) ^ (2 * n)) := fun n ↦ by
    have hsig : Integrable (fun τ : Fin n → ℝ ↦ sigmaXX φ t τ) (orderStatMeasure n t) := by
      refine Integrable.of_bound (measurable_sigmaXX φ t n).aestronglyMeasurable
          ((n : ℝ) * t ^ 2) ?_
      filter_upwards [ae_mem_Icc_and_monotone_orderStatMeasure ht0] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (sigmaXX_nonneg τ)]
      exact sigmaXX_le ht0 hτ.1 hτ.2
    rw [integral_add (hsig.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hinner]
  have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hsxx : Integrable (fun n : ℕ ↦ ∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
      (poissonMeasure r) :=
    (hnat.mul_const (t ^ 2)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sigmaXX_nonneg _)]
        exact orderStatExp_sigmaXX_le φ ht0 n)
  have hvv : Integrable (fun n : ℕ ↦ 1 - (Real.cos φ) ^ (2 * n)) (poissonMeasure r) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hle1 : |Real.cos φ ^ (2 * n)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
    have hle2 : |(1 : ℝ) - Real.cos φ ^ (2 * n)| ≤ |(1 : ℝ)| + |Real.cos φ ^ (2 * n)| :=
      abs_sub 1 (Real.cos φ ^ (2 * n))
    rw [Real.norm_eq_abs]
    linarith [abs_one (α := ℝ)]
  rw [integral_add (hsxx.const_mul _) hvv, integral_const_mul]
  have hs1 : (Real.sin φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have hxx_nn : 0 ≤ ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
      ∂(poissonMeasure r) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sigmaXX_nonneg _
  have h1 := poissonExp_sigmaXX_le_linear hlmd ht0 ht1 φ
  have h2 := poissonExp_one_sub_coeffB_sq_le hlmd ht0 φ
  calc (Real.sin φ) ^ 2 * ∫ n : ℕ, (∫ τ, sigmaXX φ t τ ∂(orderStatMeasure n t))
          ∂(poissonMeasure r) +
        ∫ n : ℕ, (1 - (Real.cos φ) ^ (2 * n)) ∂(poissonMeasure r)
      ≤ 1 * (lmd * t) + lmd * t := by gcongr
    _ = 2 * lmd * t := by ring

end Papers.arxiv_2606_13234
