module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic Sequences, Deterministic Decay, and Stepsize Properties

Formalizes the stochastic sequence convergence lemmas (Lemmas 1–2), the repaired deterministic
linear-decay rate lemma (Lemma 5) together with a concrete counterexample to the printed constant
in the source paper, and the summability/asymptotic properties of the polynomial iteration and
quantization step-size schedules (`algoStepSize` and `quantStepsize`) for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lemma1_almostSupermartingale_tendsto_zero`, `lemma1_almostSupermartingale_from_T`:
  scalar Robbins–Siegmund convergence to zero (Lemma 1) and its time-shifted form.
- `lemma2_vec_almostSupermartingale`, `lemma2_vec_almostSupermartingale_from_T`:
  vector Robbins–Siegmund convergence and boundedness (Lemma 2) and its time-shifted form.
- `lemma5RepairedConst`, `lemma5_linear_decay_bound`: repaired Chen–Wang deterministic decay
  rate lemma (Lemma 5).
- `lemma5PaperConst`, `lemma5_paper_const_counterexample`: counterexample witnessing that the
  printed constant in Lemma 5 of the source paper fails at `T₁ = 0, t = 0, ϰ = 99/100, n = 2`.
- `not_summable_algoStepSize`, `summable_algoStepSize_sq`, `summable_algoStepSize_div_succ`,
  `summable_quantStepsize_sq`, `summable_algoStepSize_div_quantStepsize`,
  `summable_algoStepSize_div_succ_quantStepsize`, `tendsto_algoStepSize_zero`,
  `tendsto_quantStepsize_zero`, `sum_algoStepSize_ge`: polynomial step-size properties.

## Source correspondence

- `...tex`: Lemma 1 (`lemma 1`), Lemma 2 (`lemma 2`), Lemma 5
  (`lemma 5`), Algorithm 1 step sizes (`algorithm1`), and Remark 2 partial-sum rate bound.
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology

noncomputable section

section Helpers

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (T₀ : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k + T₀)
  mono' _ _ h := ℱ.mono (Nat.add_le_add_right h T₀)
  le' k := ℱ.le (k + T₀)

private lemma sum_pi_mul_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {r : ℕ} (π : Fin r → ℝ) (f : Fin r → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (s : Finset (Fin r)) : Integrable (fun ω ↦ ∑ i ∈ s, π i * f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, π i * f i ω) =
        (fun ω ↦ π a * f a ω) + (fun ω ↦ ∑ i ∈ s, π i * f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]; exact ((hf a).const_mul (π a)).add ih

private lemma condExp_sum_pi_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (m : MeasurableSpace Ω) {r : ℕ} (π : Fin r → ℝ)
    (f : Fin r → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) (s : Finset (Fin r)) :
    μ[fun ω ↦ ∑ i ∈ s, π i * f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, π i * μ[f i | m] ω := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact EventuallyEq.of_eq (condExp_zero (μ := μ) (m := m))
  | @insert a s ha ih =>
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, π i * f i ω) =
        (fun ω ↦ π a * f a ω) + (fun ω ↦ ∑ i ∈ s, π i * f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hadd]
    filter_upwards [condExp_add ((hf a).const_mul (π a)) (sum_pi_mul_integrable π f hf s) m,
      condExp_smul (π a) (f a) m, ih] with ω hω hs hih
    simp only [Pi.add_apply, Finset.sum_insert ha] at hω ⊢
    rw [hω, hih]
    change μ[π a • f a | m] ω + _ = (π a • μ[f a | m]) ω + _
    rw [hs]

end Helpers

section Lemma1

/-- **Lemma 1 (Scalar almost-supermartingale convergence to zero)**: for a nonnegative strongly
adapted process `v` satisfying `μ[v (t + 1) | ℱ t] ≤ᵐ[μ] (1 + α t - q t) * v t + p t` with
a.s. summable `α, p ≥ 0` and deterministic non-summable `q ≥ 0`, both `∑ t, q t * v t < ∞` and
`v t → 0` hold almost surely. -/
theorem lemma1_almostSupermartingale_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v α p : ℕ → Ω → ℝ} {q : ℕ → ℝ}
    (hv_adp : StronglyAdapted ℱ v) (hα_adp : StronglyAdapted ℱ α) (hp_adp : StronglyAdapted ℱ p)
    (hv_int : ∀ t, Integrable (v t) μ)
    (hv_nn : ∀ t, 0 ≤ᵐ[μ] v t) (hα_nn : ∀ t, 0 ≤ᵐ[μ] α t) (hp_nn : ∀ t, 0 ≤ᵐ[μ] p t)
    (hq_nn : ∀ t, 0 ≤ q t) (hq_ns : ¬ Summable q)
    (hα_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ α t ω)) (hp_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ p t ω))
    (hcond : ∀ t, μ[v (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 + α t ω - q t) * v t ω + p t ω) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦ q t * v t ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ v t ω) atTop (𝓝 0) := by
  let D : ℕ → Ω → ℝ := fun t ω ↦ q t * v t ω
  have hRS : IsAlmostSupermartingale v α D p ℱ μ := isAlmostSupermartingale_iff.mpr
    ⟨hv_adp, hα_adp, fun t ↦ stronglyMeasurable_const.mul (hv_adp t), hp_adp, hv_int, hv_nn,
      hα_nn, fun t ↦ by filter_upwards [hv_nn t] with ω hω using mul_nonneg (hq_nn t) hω,
      hp_nn, fun t ↦ by filter_upwards [hcond t] with ω hω; dsimp [D]; linarith⟩
  obtain ⟨hD_sum, hv_lim⟩ := hRS.ae_summable_and_exists_tendsto hα_sum hp_sum
  refine ⟨hD_sum, ?_⟩
  filter_upwards [hD_sum, hv_lim] with ω hDω ⟨c, hc0, hc_lim⟩
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hc_lim.eventually (lt_mem_nhds (half_lt_self hc_pos)))
    have hq_tail : Summable (fun k ↦ (c / 2) * q (k + N)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (half_pos hc_pos).le (hq_nn (k + N))) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hDω)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)).le (hq_nn (k + N))
    exact hq_ns ((summable_nat_add_iff N).mp
      ((summable_mul_left_iff (half_pos hc_pos).ne').mp hq_tail))
  simpa only [hc_zero] using hc_lim

/-- **Time-shifted Lemma 1**: scalar almost-supermartingale convergence starting from `t ≥ T₀`. -/
theorem lemma1_almostSupermartingale_from_T
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v α p : ℕ → Ω → ℝ} {q : ℕ → ℝ} (T₀ : ℕ)
    (hv_adp : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (v t))
    (hα_adp : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (α t))
    (hp_adp : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (p t))
    (hv_int : ∀ t ≥ T₀, Integrable (v t) μ)
    (hv_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] v t) (hα_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] α t)
    (hp_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] p t) (hq_nn : ∀ t ≥ T₀, 0 ≤ q t) (hq_ns : ¬ Summable q)
    (hα_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ α t ω)) (hp_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ p t ω))
    (hcond : ∀ t ≥ T₀,
      μ[v (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 + α t ω - q t) * v t ω + p t ω) :
    (∀ᵐ ω ∂μ, Summable (fun t ↦ q t * v t ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ v t ω) atTop (𝓝 0) := by
  have hshift := lemma1_almostSupermartingale_tendsto_zero (ℱ := shiftFiltration ℱ T₀)
    (v := fun k ↦ v (k + T₀)) (α := fun k ↦ α (k + T₀)) (p := fun k ↦ p (k + T₀))
    (q := fun k ↦ q (k + T₀))
    (fun k ↦ hv_adp _ (Nat.le_add_left T₀ k)) (fun k ↦ hα_adp _ (Nat.le_add_left T₀ k))
    (fun k ↦ hp_adp _ (Nat.le_add_left T₀ k)) (fun k ↦ hv_int _ (Nat.le_add_left T₀ k))
    (fun k ↦ hv_nn _ (Nat.le_add_left T₀ k)) (fun k ↦ hα_nn _ (Nat.le_add_left T₀ k))
    (fun k ↦ hp_nn _ (Nat.le_add_left T₀ k)) (fun k ↦ hq_nn _ (Nat.le_add_left T₀ k))
    (mt (summable_nat_add_iff T₀).mp hq_ns)
    (by filter_upwards [hα_sum] with ω hω using (summable_nat_add_iff T₀).mpr hω)
    (by filter_upwards [hp_sum] with ω hω using (summable_nat_add_iff T₀).mpr hω)
    (fun k ↦ by
      have heq : k + 1 + T₀ = k + T₀ + 1 := by omega
      change μ[v (k + 1 + T₀) | ℱ (k + T₀)] ≤ᵐ[μ] _
      simpa only [heq] using hcond (k + T₀) (Nat.le_add_left T₀ k))
  exact ⟨by filter_upwards [hshift.1] with ω hω using (summable_nat_add_iff T₀).mp hω,
    by filter_upwards [hshift.2] with ω hω using (tendsto_add_atTop_iff_nat T₀).mp hω⟩

end Lemma1

section Lemma2

/-- **Lemma 2 (Vector almost-supermartingale convergence and boundedness)**: under a positive left
weight vector `π` satisfying `π ᵥ* V t ω ≤ π` and `0 ≤ π ᵥ* H t ω` a.s. and coordinatewise
conditional bound `μ[v (t + 1) | ℱ t] ≤ᵐ[μ] V t *ᵥ v t + a t * (∑ j, v t j) + b t - H t *ᵥ u t`,
the weighted sum `∑ i, π i * v t ω i` converges a.s. to a nonnegative limit, `v t ω` is a.s.
uniformly bounded, and `∑ t, (π ᵥ* H t ω) ⬝ᵥ u t ω < ∞` a.s. -/
theorem lemma2_vec_almostSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r p : ℕ}
    {v : ℕ → Ω → (Fin r → ℝ)} {u : ℕ → Ω → (Fin p → ℝ)} {a b : ℕ → Ω → ℝ}
    {V : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ} {H : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ}
    {π : Fin r → ℝ}
    (hv_adp : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ v t ω i))
    (hu_adp : ∀ t j, StronglyMeasurable[ℱ t] (fun ω ↦ u t ω j))
    (ha_adp : StronglyAdapted ℱ a) (hb_adp : StronglyAdapted ℱ b)
    (hV_adp : ∀ t i j, StronglyMeasurable[ℱ t] (fun ω ↦ V t ω i j))
    (hH_adp : ∀ t i j, StronglyMeasurable[ℱ t] (fun ω ↦ H t ω i j))
    (hv_int : ∀ t i, Integrable (fun ω ↦ v t ω i) μ)
    (hv_nn : ∀ t i, 0 ≤ᵐ[μ] fun ω ↦ v t ω i) (hu_nn : ∀ t j, 0 ≤ᵐ[μ] fun ω ↦ u t ω j)
    (ha_nn : ∀ t, 0 ≤ᵐ[μ] a t) (hb_nn : ∀ t, 0 ≤ᵐ[μ] b t)
    (hπ_pos : ∀ i, 0 < π i)
    (hV_le : ∀ t, ∀ᵐ ω ∂μ, π ᵥ* V t ω ≤ π) (hH_nn : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ π ᵥ* H t ω)
    (ha_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ a t ω)) (hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω))
    (hcond : ∀ t i, μ[fun ω ↦ v (t + 1) ω i | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (V t ω *ᵥ v t ω) i + a t ω * (∑ j, v t ω j) + b t ω - (H t ω *ᵥ u t ω) i) :
    (∀ᵐ ω ∂μ, ∃ c ≥ 0, Tendsto (fun t ↦ ∑ i, π i * v t ω i) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂μ, ∃ M ≥ 0, ∀ t i, v t ω i ≤ M) ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ (π ᵥ* H t ω) ⬝ᵥ u t ω)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨ae_of_all _ fun _ ↦ ⟨0, le_rfl, by simp⟩,
      ae_of_all _ fun _ ↦ ⟨0, le_rfl, fun _ i ↦ Fin.elim0 i⟩, ae_of_all _ fun ω ↦ ?_⟩
    have hzero : (fun t ↦ (π ᵥ* H t ω) ⬝ᵥ u t ω) = fun _ ↦ 0 :=
      funext fun t ↦ by simp [dotProduct, Matrix.vecMul]
    rw [hzero]; exact summable_zero
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let πMin : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hπMin_pos : 0 < πMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hπMin_le : ∀ i, πMin ≤ π i := fun i ↦ Finset.inf'_le π (Finset.mem_univ i)
  let πSum : ℝ := ∑ i : Fin r, π i
  have hπSum_pos : 0 < πSum := Finset.sum_pos (fun i _ ↦ hπ_pos i) Finset.univ_nonempty
  let Vtilde : ℕ → Ω → ℝ := fun t ω ↦ ∑ i : Fin r, π i * v t ω i
  let β : ℕ → Ω → ℝ := fun t ω ↦ (πSum / πMin) * a t ω
  let D : ℕ → Ω → ℝ := fun t ω ↦ (π ᵥ* H t ω) ⬝ᵥ u t ω
  let ξ : ℕ → Ω → ℝ := fun t ω ↦ πSum * b t ω
  have hcond_tilde : ∀ t,
      μ[Vtilde (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 + β t ω) * Vtilde t ω - D t ω + ξ t ω := by
    intro t
    have hce := condExp_sum_pi_mul (ℱ t) π (fun i ω ↦ v (t + 1) ω i) (hv_int (t + 1)) Finset.univ
    filter_upwards [hce, ae_all_iff.mpr (hcond t),
      ae_all_iff.mpr (hv_nn t), ha_nn t, hV_le t] with ω hceω hcondω hvω haω hVω
    have hstep : μ[Vtilde (t + 1) | ℱ t] ω ≤
        ∑ i : Fin r, π i * ((V t ω *ᵥ v t ω) i + a t ω * (∑ j, v t ω j) + b t ω -
          (H t ω *ᵥ u t ω) i) := by
      rw [hceω]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcondω i) (hπ_pos i).le
    have hexpand :
        ∑ i : Fin r, π i * ((V t ω *ᵥ v t ω) i + a t ω * (∑ j, v t ω j) + b t ω -
          (H t ω *ᵥ u t ω) i) =
          (π ᵥ* V t ω) ⬝ᵥ v t ω + πSum * a t ω * (∑ j, v t ω j) + ξ t ω - D t ω := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : ∑ i : Fin r, π i * (V t ω *ᵥ v t ω) i = (π ᵥ* V t ω) ⬝ᵥ v t ω := by
        rw [← Matrix.dotProduct_mulVec]; rfl
      have h4 : ∑ i : Fin r, π i * (H t ω *ᵥ u t ω) i = D t ω := by
        dsimp [D]; rw [← Matrix.dotProduct_mulVec]; rfl
      rw [h1, h4]; dsimp [πSum, ξ]; ring
    have hV_bound : (π ᵥ* V t ω) ⬝ᵥ v t ω ≤ Vtilde t ω :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hVω j) (hvω j)
    have hsum_v_bound : ∑ j : Fin r, v t ω j ≤ Vtilde t ω / πMin := by
      rw [le_div_iff₀ hπMin_pos, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [mul_comm (v t ω j) πMin]; exact mul_le_mul_of_nonneg_right (hπMin_le j) (hvω j)
    have ha_bound : πSum * a t ω * (∑ j, v t ω j) ≤ β t ω * Vtilde t ω := by
      calc πSum * a t ω * (∑ j, v t ω j) ≤ πSum * a t ω * (Vtilde t ω / πMin) :=
            mul_le_mul_of_nonneg_left hsum_v_bound (mul_nonneg hπSum_pos.le haω)
        _ = β t ω * Vtilde t ω := by dsimp [β]; ring
    linarith
  have hRS : IsAlmostSupermartingale Vtilde β D ξ ℱ μ := isAlmostSupermartingale_iff.mpr
    ⟨fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        stronglyMeasurable_const.mul (hv_adp t i),
      fun t ↦ stronglyMeasurable_const.mul (ha_adp t),
      fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          stronglyMeasurable_const.mul (hH_adp t i j)).mul (hu_adp t j),
      fun t ↦ stronglyMeasurable_const.mul (hb_adp t),
      fun t ↦ sum_pi_mul_integrable π (fun i ω ↦ v t ω i) (hv_int t) Finset.univ,
      fun t ↦ by filter_upwards [ae_all_iff.mpr (hv_nn t)] with ω hω using
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_pos i).le (hω i),
      fun t ↦ by filter_upwards [ha_nn t] with ω hω using
        mul_nonneg (div_nonneg hπSum_pos.le hπMin_pos.le) hω,
      fun t ↦ by filter_upwards [hH_nn t, ae_all_iff.mpr (hu_nn t)] with ω hHω huω using
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hHω j) (huω j),
      fun t ↦ by filter_upwards [hb_nn t] with ω hω using mul_nonneg hπSum_pos.le hω,
      hcond_tilde⟩
  obtain ⟨hD_sum, hVt_lim⟩ := hRS.ae_summable_and_exists_tendsto
    (by filter_upwards [ha_sum] with ω hω using hω.mul_left (πSum / πMin))
    (by filter_upwards [hb_sum] with ω hω using hω.mul_left πSum)
  refine ⟨hVt_lim, ?_, hD_sum⟩
  filter_upwards [hVt_lim, ae_all_iff.mpr fun t ↦ ae_all_iff.mpr (hv_nn t)] with ω ⟨c, _, hc⟩ hvω
  obtain ⟨B, hB⟩ := hc.bddAbove_range
  refine ⟨max (B / πMin) 0, le_max_right _ _, fun t i ↦ ?_⟩
  have hVt_le_B : Vtilde t ω ≤ B := hB ⟨t, rfl⟩
  have hterm_le : πMin * v t ω i ≤ Vtilde t ω :=
    (mul_le_mul_of_nonneg_right (hπMin_le i) (hvω t i)).trans
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hπ_pos j).le (hvω t j)) (Finset.mem_univ i))
  exact ((le_div_iff₀ hπMin_pos).mpr (by linarith)).trans (le_max_left _ _)

/-- **Time-shifted Lemma 2**: vector almost-supermartingale convergence starting from `t ≥ T₀`. -/
theorem lemma2_vec_almostSupermartingale_from_T
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {r p : ℕ} (T₀ : ℕ)
    {v : ℕ → Ω → (Fin r → ℝ)} {u : ℕ → Ω → (Fin p → ℝ)} {a b : ℕ → Ω → ℝ}
    {V : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ} {H : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ}
    {π : Fin r → ℝ}
    (hv_adp : ∀ t ≥ T₀, ∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ v t ω i))
    (hu_adp : ∀ t ≥ T₀, ∀ j, StronglyMeasurable[ℱ t] (fun ω ↦ u t ω j))
    (ha_adp : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (a t))
    (hb_adp : ∀ t ≥ T₀, StronglyMeasurable[ℱ t] (b t))
    (hV_adp : ∀ t ≥ T₀, ∀ i j, StronglyMeasurable[ℱ t] (fun ω ↦ V t ω i j))
    (hH_adp : ∀ t ≥ T₀, ∀ i j, StronglyMeasurable[ℱ t] (fun ω ↦ H t ω i j))
    (hv_int : ∀ t ≥ T₀, ∀ i, Integrable (fun ω ↦ v t ω i) μ)
    (hv_nn : ∀ t ≥ T₀, ∀ i, 0 ≤ᵐ[μ] fun ω ↦ v t ω i)
    (hu_nn : ∀ t ≥ T₀, ∀ j, 0 ≤ᵐ[μ] fun ω ↦ u t ω j)
    (ha_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] a t) (hb_nn : ∀ t ≥ T₀, 0 ≤ᵐ[μ] b t)
    (hπ_pos : ∀ i, 0 < π i)
    (hV_le : ∀ t ≥ T₀, ∀ᵐ ω ∂μ, π ᵥ* V t ω ≤ π) (hH_nn : ∀ t ≥ T₀, ∀ᵐ ω ∂μ, 0 ≤ π ᵥ* H t ω)
    (ha_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ a t ω)) (hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω))
    (hcond : ∀ t ≥ T₀, ∀ i, μ[fun ω ↦ v (t + 1) ω i | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (V t ω *ᵥ v t ω) i + a t ω * (∑ j, v t ω j) + b t ω - (H t ω *ᵥ u t ω) i) :
    (∀ᵐ ω ∂μ, ∃ c ≥ 0, Tendsto (fun t ↦ ∑ i, π i * v t ω i) atTop (𝓝 c)) ∧
      (∀ᵐ ω ∂μ, ∃ M ≥ 0, ∀ t i, v t ω i ≤ M) ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ (π ᵥ* H t ω) ⬝ᵥ u t ω)) := by
  obtain ⟨h1, h2, h3⟩ := lemma2_vec_almostSupermartingale (ℱ := shiftFiltration ℱ T₀)
    (v := fun k ↦ v (k + T₀)) (u := fun k ↦ u (k + T₀))
    (a := fun k ↦ a (k + T₀)) (b := fun k ↦ b (k + T₀))
    (V := fun k ↦ V (k + T₀)) (H := fun k ↦ H (k + T₀)) (π := π)
    (fun k i ↦ hv_adp _ (Nat.le_add_left T₀ k) i) (fun k j ↦ hu_adp _ (Nat.le_add_left T₀ k) j)
    (fun k ↦ ha_adp _ (Nat.le_add_left T₀ k)) (fun k ↦ hb_adp _ (Nat.le_add_left T₀ k))
    (fun k i j ↦ hV_adp _ (Nat.le_add_left T₀ k) i j)
    (fun k i j ↦ hH_adp _ (Nat.le_add_left T₀ k) i j)
    (fun k i ↦ hv_int _ (Nat.le_add_left T₀ k) i) (fun k i ↦ hv_nn _ (Nat.le_add_left T₀ k) i)
    (fun k j ↦ hu_nn _ (Nat.le_add_left T₀ k) j) (fun k ↦ ha_nn _ (Nat.le_add_left T₀ k))
    (fun k ↦ hb_nn _ (Nat.le_add_left T₀ k)) hπ_pos
    (fun k ↦ hV_le _ (Nat.le_add_left T₀ k)) (fun k ↦ hH_nn _ (Nat.le_add_left T₀ k))
    (by filter_upwards [ha_sum] with ω hω using (summable_nat_add_iff T₀).mpr hω)
    (by filter_upwards [hb_sum] with ω hω using (summable_nat_add_iff T₀).mpr hω)
    (fun k i ↦ by
      have heq : k + 1 + T₀ = k + T₀ + 1 := by omega
      change μ[fun ω ↦ v (k + 1 + T₀) ω i | ℱ (k + T₀)] ≤ᵐ[μ] _
      simpa only [heq] using hcond (k + T₀) (Nat.le_add_left T₀ k) i)
  refine ⟨by filter_upwards [h1] with ω ⟨c, hc0, hc⟩ using
      ⟨c, hc0, (tendsto_add_atTop_iff_nat T₀).mp hc⟩, ?_,
    by filter_upwards [h3] with ω hω using (summable_nat_add_iff T₀).mp hω⟩
  filter_upwards [h2] with ω ⟨M', hM', hle⟩
  let initSum : ℝ := ∑ t ∈ Finset.range T₀, ∑ i : Fin r, max (v t ω i) 0
  have hinit_nn : 0 ≤ initSum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨M' + initSum, add_nonneg hM' hinit_nn, fun t i ↦ ?_⟩
  by_cases ht : T₀ ≤ t
  · have := hle (t - T₀) i; rw [Nat.sub_add_cancel ht] at this; linarith
  · have hle_i : max (v t ω i) (0 : ℝ) ≤ ∑ j : Fin r, max (v t ω j) (0 : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (v t ω j) (0 : ℝ)) (Finset.mem_univ i)
    have hle_t : ∑ j : Fin r, max (v t ω j) (0 : ℝ) ≤ initSum := by
      dsimp [initSum]
      exact Finset.single_le_sum
        (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_right (v s ω j) (0 : ℝ))
        (Finset.mem_range.mpr (Nat.lt_of_not_le ht))
    linarith [le_max_left (v t ω i) (0 : ℝ)]

end Lemma2

section Lemma5

/-- Repaired Chen–Wang constant $\Xi'$ for the linear-contraction decay bound in Lemma 5. -/
def lemma5RepairedConst (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) : ℝ :=
  (vT₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * (1 - ϰ))) *
      (n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n +
    (2 ^ n + (1 - ϰ) ^ (-(3 / 2 : ℝ)) *
      (2 * n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n) / ϰ

lemma lemma5RepairedConst_def (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) :
    lemma5RepairedConst ϰ n η₀ vT₁ T₁ =
      (vT₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * (1 - ϰ))) *
          (n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n +
        (2 ^ n + (1 - ϰ) ^ (-(3 / 2 : ℝ)) *
          (2 * n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n) / ϰ := by rfl

@[simp]
lemma lemma5RepairedConst_apply (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) :
    lemma5RepairedConst ϰ n η₀ vT₁ T₁ =
      (vT₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * (1 - ϰ))) *
          (n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n +
        (2 ^ n + (1 - ϰ) ^ (-(3 / 2 : ℝ)) *
          (2 * n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n) / ϰ := by rfl

lemma lemma5RepairedConst_pos {ϰ n η₀ vT₁ : ℝ} {T₁ : ℕ}
    (hϰ : ϰ ∈ Set.Ioo (0 : ℝ) 1) (hn : 0 < n) (hη : 0 < η₀) (hv : 0 ≤ vT₁) :
    0 < lemma5RepairedConst ϰ n η₀ vT₁ T₁ := by
  rw [lemma5RepairedConst_apply]
  have hr_pos : 0 < 1 - ϰ := sub_pos.mpr hϰ.2
  have hlog : 0 < -Real.log (1 - ϰ) := neg_pos.mpr (Real.log_neg hr_pos (sub_lt_self 1 hϰ.1))
  have hϰ_pos : 0 < ϰ := hϰ.1
  positivity

private lemma rpow_mul_exp_neg_le {x α n : ℝ} (hx : 0 < x) (hα : 0 < α) (hn : 0 < n) :
    x ^ n * Real.exp (-α * x) ≤ (n / (Real.exp 1 * α)) ^ n := by
  have hu : (α * x / n) * Real.exp (-(α * x / n)) ≤ (Real.exp 1)⁻¹ := by
    have h1 : α * x / n ≤ Real.exp (α * x / n) * (Real.exp 1)⁻¹ := by
      calc α * x / n = (α * x / n - 1) + 1 := by ring
        _ ≤ Real.exp (α * x / n - 1) := Real.add_one_le_exp _
        _ = Real.exp (α * x / n) * (Real.exp 1)⁻¹ := by rw [Real.exp_sub, div_eq_mul_inv]
    calc (α * x / n) * Real.exp (-(α * x / n))
        ≤ (Real.exp (α * x / n) * (Real.exp 1)⁻¹) * Real.exp (-(α * x / n)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (Real.exp (α * x / n) * Real.exp (-(α * x / n))) * (Real.exp 1)⁻¹ := by ring
      _ = (Real.exp 1)⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hbase : x * Real.exp (-(α * x / n)) ≤ n / (Real.exp 1 * α) := by
    have hmul := mul_le_mul_of_nonneg_left hu (div_nonneg hn.le hα.le)
    have hL : (n / α) * ((α * x / n) * Real.exp (-(α * x / n))) =
        x * Real.exp (-(α * x / n)) := by field_simp [hα.ne', hn.ne']
    have hR : (n / α) * (Real.exp 1)⁻¹ = n / (Real.exp 1 * α) := by
      field_simp [hα.ne', (Real.exp_pos 1).ne']
    rwa [hL, hR] at hmul
  have hrpow := Real.rpow_le_rpow (mul_nonneg hx.le (Real.exp_pos _).le) hbase hn.le
  rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
  have hexp_arg : -(α * x / n) * n = -α * x := by field_simp [hn.ne']
  simpa only [hexp_arg] using hrpow

private lemma linear_decay_unroll {v : ℕ → ℝ} {r η₀ n : ℝ} {T₁ : ℕ}
    (hr : 0 ≤ r) (hrec : ∀ t ≥ T₁, v (t + 1) ≤ r * v t + η₀ / ((t : ℝ) + 1) ^ n) (k : ℕ) :
    v (T₁ + k) ≤ r ^ k * v T₁ +
      ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * (η₀ / (((T₁ + j : ℕ) : ℝ) + 1) ^ n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hrec (T₁ + k) (Nat.le_add_right T₁ k)
    have hadd : v (T₁ + (k + 1)) ≤ r * (r ^ k * v T₁ +
        ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * (η₀ / (((T₁ + j : ℕ) : ℝ) + 1) ^ n)) +
        η₀ / (((T₁ + k : ℕ) : ℝ) + 1) ^ n := by
      rw [show T₁ + (k + 1) = T₁ + k + 1 by omega]
      exact hstep.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hr) _)
    refine hadd.trans_eq ?_
    rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ]
    have hsum_eq : ∑ j ∈ Finset.range k,
        r * (r ^ (k - 1 - j) * (η₀ / (((T₁ + j : ℕ) : ℝ) + 1) ^ n)) =
        ∑ j ∈ Finset.range k,
          r ^ (k + 1 - 1 - j) * (η₀ / (((T₁ + j : ℕ) : ℝ) + 1) ^ n) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - j = k - 1 - j + 1 by omega, pow_succ', mul_assoc]
    rw [hsum_eq, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_assoc]

private lemma lemma5_tail_sum_bound {ϰ n : ℝ} (hϰ : ϰ ∈ Set.Ioo (0 : ℝ) 1) (hn : 0 < n)
    (T₁ t : ℕ) :
    ∑ j ∈ Finset.range (t - T₁), (1 - ϰ) ^ (t - T₁ - 1 - j) *
      (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n ≤
      (2 ^ n + (1 - ϰ) ^ (-(3 / 2 : ℝ)) *
        (2 * n / (Real.exp 1 * (-Real.log (1 - ϰ)))) ^ n) / ϰ := by
  let r : ℝ := 1 - ϰ
  let α : ℝ := -Real.log r
  let k : ℕ := t - T₁
  let m : ℕ := t / 2
  let f : ℕ → ℝ := fun j ↦
    r ^ (k - 1 - j) * (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n
  have hr_pos : 0 < r := sub_pos.mpr hϰ.2
  have hr_lt : r < 1 := sub_lt_self 1 hϰ.1
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
  have hgeom_le : ∀ N : ℕ, ∑ i ∈ Finset.range N, r ^ i ≤ 1 / ϰ := fun N ↦ by
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
      show 1 - r = ϰ by dsimp [r]; ring, div_le_div_iff_of_pos_right (by linarith)]
    linarith [pow_nonneg hr_pos.le N]
  have hupper : ∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ T₁ + j), f j ≤ 2 ^ n / ϰ := by
    have hle1 : ∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ T₁ + j), f j ≤
        ∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ T₁ + j), r ^ (k - 1 - j) * 2 ^ n :=
      Finset.sum_le_sum fun j hj ↦ by
        have hm_le : m ≤ T₁ + j := (Finset.mem_filter.mp hj).2
        have hratio_le : ((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          exact_mod_cast (show t + 1 ≤ 2 * (T₁ + j + 1) by dsimp [m] at hm_le; omega)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hratio_le hn.le) (pow_nonneg hr_pos.le _)
    calc ∑ j ∈ (Finset.range k).filter (fun j ↦ m ≤ T₁ + j), f j
        ≤ ∑ j ∈ Finset.range k, r ^ (k - 1 - j) * 2 ^ n := hle1.trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (pow_nonneg hr_pos.le _) (Real.rpow_nonneg zero_le_two n))
      _ = (∑ i ∈ Finset.range k, r ^ i) * 2 ^ n := by
          rw [← Finset.sum_mul, Finset.sum_range_reflect (fun i ↦ r ^ i) k]
      _ ≤ (1 / ϰ) * 2 ^ n :=
          mul_le_mul_of_nonneg_right (hgeom_le k) (Real.rpow_nonneg zero_le_two n)
      _ = 2 ^ n / ϰ := by ring
  have hlower : ∑ j ∈ (Finset.range k).filter (fun j ↦ ¬ m ≤ T₁ + j), f j ≤
      r ^ (-(3 / 2 : ℝ)) * (2 * n / (Real.exp 1 * α)) ^ n / ϰ := by
    let S := (Finset.range k).filter (fun j ↦ ¬ m ≤ T₁ + j)
    let coeff : ℝ := r ^ (-(3 / 2 : ℝ)) * (2 * n / (Real.exp 1 * α)) ^ n
    have hr_tm : r ^ (t - m) ≤ r ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_natCast r (t - m)]
      refine Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le ?_
      rw [div_le_iff₀ zero_lt_two]; exact_mod_cast (show t ≤ (t - m) * 2 by dsimp [m]; omega)
    have hr_split : r ^ ((t : ℝ) / 2) = r ^ (((t : ℝ) + 1) / 2) * r ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hr_exp : r ^ (((t : ℝ) + 1) / 2) = Real.exp (-(α / 2) * ((t : ℝ) + 1)) := by
      conv_lhs => rw [← Real.exp_log hr_pos, ← Real.exp_mul]
      congr 1; dsimp [α]; ring
    have hexp_t : ((t : ℝ) + 1) ^ n * r ^ (((t : ℝ) + 1) / 2) ≤
        (2 * n / (Real.exp 1 * α)) ^ n := by
      rw [hr_exp, show 2 * n / (Real.exp 1 * α) = n / (Real.exp 1 * (α / 2)) by ring]
      exact rpow_mul_exp_neg_le ht1_pos (half_pos hα_pos) hn
    have hprod_bound : r ^ (t - m) * ((t : ℝ) + 1) ^ n ≤ coeff := by
      have hr_neg : r ^ (-(1 / 2 : ℝ)) ≤ r ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le (by norm_num)
      calc r ^ (t - m) * ((t : ℝ) + 1) ^ n
          ≤ (r ^ (((t : ℝ) + 1) / 2) * r ^ (-(3 / 2 : ℝ))) * ((t : ℝ) + 1) ^ n :=
            mul_le_mul_of_nonneg_right (hr_tm.trans (hr_split ▸
              mul_le_mul_of_nonneg_left hr_neg (Real.rpow_nonneg hr_pos.le _))) (by positivity)
        _ = r ^ (-(3 / 2 : ℝ)) * (((t : ℝ) + 1) ^ n * r ^ (((t : ℝ) + 1) / 2)) := by ring
        _ ≤ coeff := mul_le_mul_of_nonneg_left hexp_t (Real.rpow_nonneg hr_pos.le _)
    have hterm_le : ∀ j ∈ S, f j ≤ coeff * r ^ (m - 1 - (T₁ + j)) := fun j hj ↦ by
      have hj_lt_m : T₁ + j < m := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
      have hm_le_t : m ≤ t := Nat.div_le_self t 2
      have hratio_le : (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n ≤ ((t : ℝ) + 1) ^ n :=
        Real.rpow_le_rpow (by positivity)
          (div_le_self ht1_pos.le (by linarith [show (0 : ℝ) ≤ ((T₁ + j : ℕ) : ℝ) by positivity]))
          hn.le
      calc f j
          = r ^ (m - 1 - (T₁ + j)) *
              (r ^ (t - m) * (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n) := by
            dsimp [f]; rw [show k - 1 - j = (t - m) + (m - 1 - (T₁ + j)) by omega, pow_add]; ring
        _ ≤ r ^ (m - 1 - (T₁ + j)) * (r ^ (t - m) * ((t : ℝ) + 1) ^ n) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hratio_le (pow_nonneg hr_pos.le _))
              (pow_nonneg hr_pos.le _)
        _ ≤ r ^ (m - 1 - (T₁ + j)) * coeff :=
            mul_le_mul_of_nonneg_left hprod_bound (pow_nonneg hr_pos.le _)
        _ = coeff * r ^ (m - 1 - (T₁ + j)) := by ring
    let g : ℕ → ℕ := fun j ↦ m - 1 - (T₁ + j)
    have hsum_r : ∑ j ∈ S, r ^ g j ≤ 1 / ϰ := by
      calc ∑ j ∈ S, r ^ g j = ∑ i ∈ S.image g, r ^ i :=
            (Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq ↦ by
              have h1 : T₁ + j₁ < m := Nat.lt_of_not_le (Finset.mem_filter.mp hj₁).2
              have h2 : T₁ + j₂ < m := Nat.lt_of_not_le (Finset.mem_filter.mp hj₂).2
              dsimp [g] at hEq; omega).symm
        _ ≤ ∑ i ∈ Finset.range m, r ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
              have h1 : T₁ + j < m := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
              exact Finset.mem_range.mpr (by dsimp [g]; omega))
              fun _ _ _ ↦ pow_nonneg hr_pos.le _
        _ ≤ 1 / ϰ := hgeom_le m
    calc ∑ j ∈ S, f j ≤ ∑ j ∈ S, coeff * r ^ g j := Finset.sum_le_sum hterm_le
      _ = coeff * ∑ j ∈ S, r ^ g j := (Finset.mul_sum _ _ _).symm
      _ ≤ coeff * (1 / ϰ) := mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = coeff / ϰ := by ring
  change ∑ j ∈ Finset.range k, f j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j ↦ m ≤ T₁ + j) f, add_div]
  exact add_le_add hupper hlower

/-- **Lemma 5 (Repaired Chen–Wang deterministic linear-decay bound)**: if `v ≥ 0` satisfies
`v (t + 1) ≤ (1 - ϰ) * v t + η₀ / (t + 1) ^ n` for all `t ≥ T₁`, with `ϰ ∈ (0, 1)`, `η₀ > 0`,
and `n > 0`, then `v t ≤ lemma5RepairedConst ϰ n η₀ (v T₁) T₁ * (η₀ / (t + 1) ^ n)` for all
`t ≥ T₁`. -/
theorem lemma5_linear_decay_bound (v : ℕ → ℝ) (hv : ∀ t, 0 ≤ v t) {ϰ n η₀ : ℝ}
    (hϰ : ϰ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η₀) (hn : 0 < n) (T₁ : ℕ)
    (hrec : ∀ t ≥ T₁, v (t + 1) ≤ (1 - ϰ) * v t + η₀ / ((t : ℝ) + 1) ^ n) :
    ∀ t ≥ T₁, v t ≤ lemma5RepairedConst ϰ n η₀ (v T₁) T₁ * (η₀ / ((t : ℝ) + 1) ^ n) := by
  intro t ht
  let r : ℝ := 1 - ϰ
  have hr_pos : 0 < r := sub_pos.mpr hϰ.2
  let α : ℝ := -Real.log r
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hr_pos (sub_lt_self 1 hϰ.1))
  have ht1_pos : 0 < (t : ℝ) + 1 := by positivity
  have ht1n_pos : 0 < ((t : ℝ) + 1) ^ n := Real.rpow_pos_of_pos ht1_pos n
  have hηt_pos : 0 < η₀ / ((t : ℝ) + 1) ^ n := div_pos hη ht1n_pos
  rw [← div_le_iff₀ hηt_pos]
  let k : ℕ := t - T₁
  have hk_eq : T₁ + k = t := Nat.add_sub_of_le ht
  have hunroll := linear_decay_unroll hr_pos.le hrec k
  rw [hk_eq] at hunroll
  have hdiv : v t / (η₀ / ((t : ℝ) + 1) ^ n) ≤
      (v T₁ * ((t : ℝ) + 1) ^ n / η₀) * r ^ k +
        ∑ j ∈ Finset.range k, r ^ (k - 1 - j) *
          (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n := by
    calc v t / (η₀ / ((t : ℝ) + 1) ^ n)
        ≤ (r ^ k * v T₁ + ∑ j ∈ Finset.range k,
            r ^ (k - 1 - j) * (η₀ / (((T₁ + j : ℕ) : ℝ) + 1) ^ n)) /
            (η₀ / ((t : ℝ) + 1) ^ n) := div_le_div_of_nonneg_right hunroll hηt_pos.le
      _ = (v T₁ * ((t : ℝ) + 1) ^ n / η₀) * r ^ k +
            ∑ j ∈ Finset.range k, r ^ (k - 1 - j) *
              (((t : ℝ) + 1) / (((T₁ + j : ℕ) : ℝ) + 1)) ^ n := by
          rw [add_div, Finset.sum_div]; congr 1
          · field_simp [hη.ne', ht1n_pos.ne']
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hbase : 0 < ((T₁ + j : ℕ) : ℝ) + 1 := by positivity
            rw [Real.div_rpow ht1_pos.le hbase.le]
            field_simp [hη.ne', (Real.rpow_pos_of_pos hbase n).ne']
  have hterm1 : (v T₁ * ((t : ℝ) + 1) ^ n / η₀) * r ^ k ≤
      (v T₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * r)) * (n / (Real.exp 1 * α)) ^ n := by
    have hrpow_le : ((t : ℝ) + 1) ^ n ≤ ((T₁ : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ n := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow ht1_pos.le ?_ hn.le
      rw [show (t : ℝ) = (T₁ : ℝ) + (k : ℝ) by exact_mod_cast hk_eq.symm]
      nlinarith [show (0 : ℝ) ≤ (T₁ : ℝ) * (k : ℝ) by positivity]
    have hr_pow_exp : r ^ (k + 1) = Real.exp (-α * ((k : ℝ) + 1)) := by
      conv_lhs => rw [← Real.exp_log hr_pos, ← Real.exp_nat_mul]
      congr 1; push_cast; dsimp [α]; ring
    calc (v T₁ * ((t : ℝ) + 1) ^ n / η₀) * r ^ k
        ≤ (v T₁ * (((T₁ : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ n) / η₀) * r ^ k := by
          gcongr; exact hv T₁
      _ = (v T₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * r)) * (((k : ℝ) + 1) ^ n * r ^ (k + 1)) := by
          rw [pow_succ']; field_simp [hη.ne', hr_pos.ne']
      _ ≤ (v T₁ * ((T₁ : ℝ) + 1) ^ n / (η₀ * r)) * (n / (Real.exp 1 * α)) ^ n :=
          mul_le_mul_of_nonneg_left
            (hr_pow_exp ▸ rpow_mul_exp_neg_le (by positivity) hα_pos hn)
            (div_nonneg (mul_nonneg (hv T₁) (Real.rpow_nonneg (by positivity) n))
              (mul_nonneg hη.le hr_pos.le))
  rw [lemma5RepairedConst_apply]
  exact hdiv.trans (add_le_add hterm1 (lemma5_tail_sum_bound hϰ hn T₁ t))

/-- Printed constant $\Xi$ from Lemma 5 of the source paper. -/
def lemma5PaperConst (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) : ℝ :=
  (4 * n / (Real.exp 1 * Real.log (2 / (2 - ϰ)))) ^ n *
    (vT₁ * (1 - ϰ) ^ (1 - (T₁ : ℝ)) / η₀ + 2 / ϰ)

lemma lemma5PaperConst_def (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) :
    lemma5PaperConst ϰ n η₀ vT₁ T₁ =
      (4 * n / (Real.exp 1 * Real.log (2 / (2 - ϰ)))) ^ n *
        (vT₁ * (1 - ϰ) ^ (1 - (T₁ : ℝ)) / η₀ + 2 / ϰ) := by rfl

@[simp]
lemma lemma5PaperConst_apply (ϰ n η₀ vT₁ : ℝ) (T₁ : ℕ) :
    lemma5PaperConst ϰ n η₀ vT₁ T₁ =
      (4 * n / (Real.exp 1 * Real.log (2 / (2 - ϰ)))) ^ n *
        (vT₁ * (1 - ϰ) ^ (1 - (T₁ : ℝ)) / η₀ + 2 / ϰ) := by rfl

/-- **Counterexample to the printed constant in Lemma 5**: at `T₁ = 0`, `t = 0`, `ϰ = 99 / 100`,
`n = 2`, `η₀ = 1`, and `v 0 = 10 ^ 6` (with `v (t + 1) = 0`), all hypotheses of Lemma 5 hold while
`v 0 ≤ lemma5PaperConst ϰ n η₀ (v 0) 0 * (η₀ / (0 + 1) ^ n)` fails. -/
theorem lemma5_paper_const_counterexample :
    ∃ (v : ℕ → ℝ) (ϰ n η₀ : ℝ) (T₁ : ℕ),
      (∀ t, 0 ≤ v t) ∧ ϰ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < η₀ ∧ 0 < n ∧
      (∀ t ≥ T₁, v (t + 1) ≤ (1 - ϰ) * v t + η₀ / ((t : ℝ) + 1) ^ n) ∧
      ¬ (∀ t ≥ T₁, v t ≤ lemma5PaperConst ϰ n η₀ (v T₁) T₁ * (η₀ / ((t : ℝ) + 1) ^ n)) := by
  let v : ℕ → ℝ := fun t ↦ if t = 0 then (10 : ℝ) ^ 6 else 0
  refine ⟨v, 99 / 100, 2, 1, 0, fun t ↦ by dsimp [v]; split_ifs <;> positivity,
    by norm_num, one_pos, two_pos, ?_, ?_⟩
  · intro t _
    have h0 : v (t + 1) = 0 := by simp [v]
    have hv_nn : 0 ≤ v t := by dsimp [v]; split_ifs <;> positivity
    linarith [show (0 : ℝ) ≤ (1 - 99 / 100) * v t + 1 / ((t : ℝ) + 1) ^ (2 : ℝ) by positivity]
  · intro hbound
    have h0 := hbound 0 le_rfl
    have hlog_ge : (3 / 5 : ℝ) ≤ Real.log (2 / (2 - 99 / 100)) := by
      have h54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      have hlog_pow : Real.log ((5 / 4 : ℝ) ^ (3 : ℕ)) ≤ Real.log (2 / (2 - 99 / 100)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog_pow; linarith
    have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hden_gt : (162 / 100 : ℝ) < Real.exp 1 * Real.log (2 / (2 - 99 / 100)) := by nlinarith
    have hfrac_lt : 4 * (2 : ℝ) / (Real.exp 1 * Real.log (2 / (2 - 99 / 100))) < 5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hsq_lt : (4 * (2 : ℝ) / (Real.exp 1 * Real.log (2 / (2 - 99 / 100)))) ^ (2 : ℝ) < 25 := by
      have hfrac_nn : 0 ≤ 4 * (2 : ℝ) / (Real.exp 1 * Real.log (2 / (2 - 99 / 100))) := by
        positivity
      rw [Real.rpow_two]; nlinarith
    have hv0 : v 0 = (10 : ℝ) ^ 6 := by simp [v]
    rw [lemma5PaperConst_apply, hv0] at h0
    set X : ℝ := (4 * (2 : ℝ) / (Real.exp 1 * Real.log (2 / (2 - 99 / 100)))) ^ (2 : ℝ)
    have hfac2 : (10 : ℝ) ^ 6 * (1 - (99 / 100 : ℝ)) ^ (1 - ((0 : ℕ) : ℝ)) / 1 +
        2 / (99 / 100 : ℝ) < 10003 := by norm_num
    have hfac2_nn : 0 ≤ (10 : ℝ) ^ 6 * (1 - (99 / 100 : ℝ)) ^ (1 - ((0 : ℕ) : ℝ)) / 1 +
        2 / (99 / 100 : ℝ) := by norm_num
    rw [show (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ (2 : ℝ) = 1 by norm_num, mul_one] at h0
    nlinarith

end Lemma5

section StepSizes

/-- For `lam0 > 0` and `nu ≤ 1`, `algoStepSize lam0 nu` is not summable. -/
theorem not_summable_algoStepSize {lam0 nu : ℝ} (hlam0 : 0 < lam0) (hnu : nu ≤ 1) :
    ¬ Summable (algoStepSize lam0 nu) := by
  have heq : algoStepSize lam0 nu = polyStepSize lam0 1 nu :=
    funext fun t ↦ (algoStepSize_apply lam0 nu t).trans (polyStepSize_apply lam0 1 nu t).symm
  rw [heq, summable_polyStepSize_iff hlam0 one_pos]; exact not_lt.mpr hnu

/-- Under `IsValidAlgoParams`, `algoStepSize lam0 nu` is not summable. -/
lemma IsValidAlgoParams.not_summable_algoStepSize {m : ℕ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (h : IsValidAlgoParams lam0 nu d0 sigma) : ¬ Summable (algoStepSize lam0 nu) :=
  let ⟨hlam0, _, hnu2, _⟩ := isValidAlgoParams_iff.mp h
  Papers.arxiv_2605_29845.not_summable_algoStepSize hlam0 hnu2.le

/-- For `1 / 2 < nu`, the squared step sizes `algoStepSize lam0 nu t ^ 2` are summable. -/
theorem summable_algoStepSize_sq {lam0 nu : ℝ} (hnu : 1 / 2 < nu) :
    Summable (fun t ↦ algoStepSize lam0 nu t ^ 2) := by
  have heq : (fun t ↦ algoStepSize lam0 nu t ^ 2) =
      fun t ↦ lam0 ^ 2 * polyStepSize 1 1 (2 * nu) t := funext fun t ↦ by
    rw [algoStepSize_apply, polyStepSize_apply, div_pow, mul_comm 2 nu,
      Real.rpow_mul (by positivity) nu 2, Real.rpow_two, mul_one_div]
  rw [heq]; exact ((summable_polyStepSize_iff one_pos one_pos).mpr (by linarith)).mul_left _

/-- Under `IsValidAlgoParams`, `algoStepSize lam0 nu t ^ 2` is summable. -/
lemma IsValidAlgoParams.summable_algoStepSize_sq {m : ℕ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (h : IsValidAlgoParams lam0 nu d0 sigma) : Summable (fun t ↦ algoStepSize lam0 nu t ^ 2) :=
  Papers.arxiv_2605_29845.summable_algoStepSize_sq (isValidAlgoParams_iff.mp h).2.1

/-- For `0 < nu`, `algoStepSize lam0 nu t / (t + 1)` is summable. -/
theorem summable_algoStepSize_div_succ {lam0 nu : ℝ} (hnu : 0 < nu) :
    Summable (fun t ↦ algoStepSize lam0 nu t / ((t : ℝ) + 1)) := by
  have heq : (fun t ↦ algoStepSize lam0 nu t / ((t : ℝ) + 1)) =
      fun t ↦ lam0 * polyStepSize 1 1 (nu + 1) t := funext fun t ↦ by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [algoStepSize_apply, polyStepSize_apply, div_div, Real.rpow_add_one hpos.ne', mul_one_div]
  rw [heq]; exact ((summable_polyStepSize_iff one_pos one_pos).mpr (by linarith)).mul_left _

/-- Under `IsValidAlgoParams`, `algoStepSize lam0 nu t / (t + 1)` is summable. -/
lemma IsValidAlgoParams.summable_algoStepSize_div_succ {m : ℕ} {lam0 nu : ℝ}
    {d0 sigma : Fin m → ℝ} (h : IsValidAlgoParams lam0 nu d0 sigma) :
    Summable (fun t ↦ algoStepSize lam0 nu t / ((t : ℝ) + 1)) :=
  Papers.arxiv_2605_29845.summable_algoStepSize_div_succ
    (by linarith [(isValidAlgoParams_iff.mp h).2.1])

/-- For `1 / 2 < sigma`, the squared quantization step sizes `quantStepsize d0 sigma t ^ 2` are
summable. -/
theorem summable_quantStepsize_sq {d0 sigma : ℝ} (hsigma : 1 / 2 < sigma) :
    Summable (fun t ↦ quantStepsize d0 sigma t ^ 2) := by
  have heq : (fun t ↦ quantStepsize d0 sigma t ^ 2) = fun t ↦ algoStepSize d0 sigma t ^ 2 :=
    funext fun t ↦ by rw [quantStepsize_apply, algoStepSize_apply]
  rw [heq]; exact summable_algoStepSize_sq hsigma

/-- Under `IsValidAlgoParams`, each agent's squared quantization step size is summable. -/
lemma IsValidAlgoParams.summable_quantStepsize_sq {m : ℕ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (h : IsValidAlgoParams lam0 nu d0 sigma) (i : Fin m) :
    Summable (fun t ↦ quantStepsize (d0 i) (sigma i) t ^ 2) :=
  Papers.arxiv_2605_29845.summable_quantStepsize_sq
    ((isValidAlgoParams_iff.mp h).2.2.2.2.1 i)

/-- Under `IsValidAlgoParams`, the sum of squared quantization step sizes across agents is
summable. -/
lemma IsValidAlgoParams.summable_sum_quantStepsize_sq {m : ℕ} {lam0 nu : ℝ}
    {d0 sigma : Fin m → ℝ} (h : IsValidAlgoParams lam0 nu d0 sigma) :
    Summable (fun t ↦ ∑ i : Fin m, quantStepsize (d0 i) (sigma i) t ^ 2) :=
  summable_sum fun i _ ↦ h.summable_quantStepsize_sq i

/-- For `d0 ≠ 0` and `1 < nu - sigma`, `algoStepSize lam0 nu t / quantStepsize d0 sigma t` is
summable. -/
theorem summable_algoStepSize_div_quantStepsize {lam0 nu d0 sigma : ℝ}
    (hd0 : d0 ≠ 0) (h : 1 < nu - sigma) :
    Summable (fun t ↦ algoStepSize lam0 nu t / quantStepsize d0 sigma t) := by
  have heq : (fun t ↦ algoStepSize lam0 nu t / quantStepsize d0 sigma t) =
      fun t ↦ (lam0 / d0) * polyStepSize 1 1 (nu - sigma) t := funext fun t ↦ by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [algoStepSize_apply, quantStepsize_apply, polyStepSize_apply, Real.rpow_sub hpos]
    field_simp [hd0, (Real.rpow_pos_of_pos hpos nu).ne', (Real.rpow_pos_of_pos hpos sigma).ne']
  rw [heq]; exact ((summable_polyStepSize_iff one_pos one_pos).mpr h).mul_left _

/-- For `d0 ≠ 0` and `sigma < nu`,
`(algoStepSize lam0 nu t / (t + 1)) / quantStepsize d0 sigma t` is summable. -/
theorem summable_algoStepSize_div_succ_quantStepsize {lam0 nu d0 sigma : ℝ}
    (hd0 : d0 ≠ 0) (h : sigma < nu) :
    Summable (fun t ↦ (algoStepSize lam0 nu t / ((t : ℝ) + 1)) / quantStepsize d0 sigma t) := by
  have heq : (fun t ↦ (algoStepSize lam0 nu t / ((t : ℝ) + 1)) / quantStepsize d0 sigma t) =
      fun t ↦ (lam0 / d0) * polyStepSize 1 1 (1 + nu - sigma) t := funext fun t ↦ by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [algoStepSize_apply, quantStepsize_apply, polyStepSize_apply,
      Real.rpow_sub hpos, Real.rpow_add hpos, Real.rpow_one]
    field_simp [hd0, hpos.ne', (Real.rpow_pos_of_pos hpos nu).ne',
      (Real.rpow_pos_of_pos hpos sigma).ne']
  rw [heq]; exact ((summable_polyStepSize_iff one_pos one_pos).mpr (by linarith)).mul_left _

/-- Under `IsValidAlgoParams`, `(algoStepSize lam0 nu t / (t + 1)) / quantStepsize (d0 i)
(sigma i) t` is summable for every agent `i`. -/
lemma IsValidAlgoParams.summable_algoStepSize_div_succ_quantStepsize {m : ℕ} {lam0 nu : ℝ}
    {d0 sigma : Fin m → ℝ} (h : IsValidAlgoParams lam0 nu d0 sigma) (i : Fin m) :
    Summable (fun t ↦ (algoStepSize lam0 nu t / ((t : ℝ) + 1)) /
      quantStepsize (d0 i) (sigma i) t) :=
  let ⟨_, _, _, hd0, _, _, hsigma_nu⟩ := isValidAlgoParams_iff.mp h
  Papers.arxiv_2605_29845.summable_algoStepSize_div_succ_quantStepsize
    (hd0 i).ne' (hsigma_nu i)

/-- For `0 < nu`, `algoStepSize lam0 nu t` converges to `0` as `t → ∞`. -/
theorem tendsto_algoStepSize_zero {lam0 nu : ℝ} (hnu : 0 < nu) :
    Tendsto (algoStepSize lam0 nu) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (-nu)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hnu).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmul : Tendsto (fun t : ℕ ↦ lam0 * ((t : ℝ) + 1) ^ (-nu)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrpow.const_mul lam0
  refine hmul.congr fun t ↦ ?_
  rw [algoStepSize_apply, Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- For `0 < sigma`, `quantStepsize d0 sigma t` converges to `0` as `t → ∞`. -/
theorem tendsto_quantStepsize_zero {d0 sigma : ℝ} (hsigma : 0 < sigma) :
    Tendsto (quantStepsize d0 sigma) atTop (𝓝 0) := by
  have heq : quantStepsize d0 sigma = algoStepSize d0 sigma :=
    funext fun t ↦ (quantStepsize_apply d0 sigma t).trans (algoStepSize_apply d0 sigma t).symm
  rw [heq]; exact tendsto_algoStepSize_zero hsigma

/-- Lower bound on the partial sums of `algoStepSize` for `t ≥ 1`, used for the convergence rate
in Remark 2: `lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ Finset.range t, algoStepSize lam0 nu k`. -/
theorem sum_algoStepSize_ge {lam0 nu : ℝ} (hlam0 : 0 ≤ lam0) (hnu : 0 ≤ nu) {t : ℕ} (ht : 1 ≤ t) :
    lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ Finset.range t, algoStepSize lam0 nu k := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
  have hterm : ∀ k ∈ Finset.range t, lam0 / (t : ℝ) ^ nu ≤ algoStepSize lam0 nu k := by
    intro k hk
    have hk1_le : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    rw [algoStepSize_apply]
    exact div_le_div_of_nonneg_left hlam0 (Real.rpow_pos_of_pos (by positivity) nu)
      (Real.rpow_le_rpow (by positivity) hk1_le hnu)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have heq : (t : ℝ) * (lam0 / (t : ℝ) ^ nu) = lam0 * (t : ℝ) ^ (1 - nu) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
  rwa [heq] at hsum

/-- Under `IsValidAlgoParams`, `lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ range t, algoStepSize lam0 nu k`
for all `t ≥ 1`. -/
lemma IsValidAlgoParams.sum_algoStepSize_ge {m : ℕ} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    (h : IsValidAlgoParams lam0 nu d0 sigma) {t : ℕ} (ht : 1 ≤ t) :
    lam0 * (t : ℝ) ^ (1 - nu) ≤ ∑ k ∈ Finset.range t, algoStepSize lam0 nu k :=
  let ⟨hlam0, hnu1, _⟩ := isValidAlgoParams_iff.mp h
  Papers.arxiv_2605_29845.sum_algoStepSize_ge hlam0.le (by linarith) ht

end StepSizes

end

end Papers.arxiv_2605_29845
