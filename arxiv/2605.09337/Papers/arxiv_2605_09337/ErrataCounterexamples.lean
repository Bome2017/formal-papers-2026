module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.DriftProcess

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Counterexamples for Source Statement Discrepancies in `arXiv:2605.09337v1`

This module formalizes compiling counterexamples on genuine probability and Euclidean carriers
satisfying every standing and local assumption of `arXiv:2605.09337v1`
(`neurips_2026.tex`) for three statements whose printed forms
require statement repairs established elsewhere in this formalization.

## Main declarations

* `Papers.arxiv_2605_09337.CounterexampleSpace`,
  `Papers.arxiv_2605_09337.counterexampleMeasure`,
  `Papers.arxiv_2605_09337.counterexampleFiltration`,
  `Papers.arxiv_2605_09337.counterexample_lemma_B2b_missing_factor_N`.
* `Papers.arxiv_2605_09337.AsyncArrivalSpace`, `Papers.arxiv_2605_09337.arrivalCoinMeasure`,
  `Papers.arxiv_2605_09337.asyncArrivalMeasure`,
  `Papers.arxiv_2605_09337.asyncArrivalFiltration`,
  `Papers.arxiv_2605_09337.counterexample_lemma_B8_unbound_worker`.
* `Papers.arxiv_2605_09337.delayPMF`, `Papers.arxiv_2605_09337.delayMeasure`,
  `Papers.arxiv_2605_09337.memLp_delay_id_delayMeasure`,
  `Papers.arxiv_2605_09337.counterexample_delay_expectation_order`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Lemma B.2(b) (`\label{lem:approximated gradient}`, lines 3277–3283):
    `counterexample_lemma_B2b_missing_factor_N`.
  * Lemma B.9 (`\label{descentineq}`, lines 4352–4365; lines 4618 and 5676):
    `counterexample_lemma_B8_unbound_worker`.
  * Assumption 5 (`\label{ass:delay}`, lines 631–636), Table 4
    (`\label{tab:constants_tracking_error}`, line 5463), and Equation
     (lines 5519–5530): `counterexample_delay_expectation_order`.

## Formalization notes

* Lemma B.2(b) (`\label{lem:approximated gradient}`, line 3282 of `arXiv:2605.09337v1`): omits
  the factor $N$ (and $m$) on $\frac{K m}{\lambda_n^2}$ and the $+\,\mathcal{O}(\lambda_n^2)$
  Taylor-bias term; on `Fin 2 × Bool` ($d = m = K = \lambda_0 = 1, N = 2$),
  $\mathbb{E}[\|\widetilde{h}^{(0)}(0)\|^2 \mid \mathcal{F}_0] = 2 > 1$
  (`counterexample_lemma_B2b_missing_factor_N`).
* Lemma B.9 (`\label{descentineq}`, line 4360 of `arXiv:2605.09337v1`, repeated lines 4618 and
  5676): writes $2 \alpha_n |\mathcal{A}^c| \|e_n^{(w)}\|_1$ with $w$ unbound instead of
  $2 \alpha_n \sum_{w \in \mathcal{A}^c} \|e_n^{(w)}\|_1$; when $e_0^{(0)} = 0$ and
  $e_0^{(1)} = -2 e_0$, the printed inequality fails for all $\eta > 0$
  (`counterexample_lemma_B8_unbound_worker`).
* Equation  (line 5520 of `arXiv:2605.09337v1`) and Table 4 row
  $j = 3$ (line 5463): under $\mathbb{E}[\tau^2] < \infty$ and $\alpha_n = (1 + n)^{-0.91}$,
  $\mathbb{E}[D_n] = \Omega((1 + n)^{-3/2})$ exceeds $C_D \mathbb{E}[\tau^2] \alpha_n^2$ for every
  $C_D > 0$ (`counterexample_delay_expectation_order`).
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

/-! ### 1. Fast-Drift Second-Moment Variance Factor Counterexample -/

/-- Four-element sample space `Fin 2 × Bool` carrying a uniform binary worker arrival and an
independent Rademacher evaluation sign. -/
abbrev CounterexampleSpace := Fin 2 × Bool

/-- Uniform probability measure on `CounterexampleSpace = Fin 2 × Bool`. -/
noncomputable def counterexampleMeasure : Measure CounterexampleSpace :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

/-- `counterexampleMeasure` is a probability measure on `CounterexampleSpace`. -/
scoped instance instIsProbabilityMeasureCounterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure where
  measure_univ := by
    change ((4 : ℝ≥0∞)⁻¹ • Measure.count) (Set.univ : Set CounterexampleSpace) = 1
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    have hcard : Fintype.card CounterexampleSpace = 4 := by decide
    rw [hcard, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Filtration on `CounterexampleSpace` that is trivial (`⊥`) at step `0` and equals the ambient
discrete $\sigma$-algebra at all positive steps `n + 1`. -/
def counterexampleFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace CounterexampleSpace) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' _ _ hij := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs <;> [exact bot_le; exact le_rfl]

/-- At step `0`, `counterexampleFiltration` is the trivial $\sigma$-algebra `⊥`. -/
@[simp, grind =]
theorem counterexampleFiltration_zero : counterexampleFiltration 0 = ⊥ := by
  simp [counterexampleFiltration]

/-- At positive steps `n + 1`, `counterexampleFiltration` is the full discrete $\sigma$-algebra. -/
@[simp, grind =]
theorem counterexampleFiltration_succ (n : ℕ) :
    counterexampleFiltration (n + 1) = (inferInstance : MeasurableSpace CounterexampleSpace) := by
  simp [counterexampleFiltration]

private def counterexampleNoiseFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace CounterexampleSpace) where
  seq n := if n = 0 then MeasurableSpace.comap Prod.snd inferInstance else inferInstance
  mono' _ _ hij := by
    dsimp only; split_ifs <;> first | exact le_rfl | exact measurable_snd.comap_le | omega
  le' _ := by split_ifs <;> [exact measurable_snd.comap_le; exact le_rfl]

private theorem integral_counterexampleMeasure (g : CounterexampleSpace → ℝ) :
    ∫ ω, g ω ∂counterexampleMeasure =
      (4 : ℝ)⁻¹ * (g (0, true) + g (0, false) + g (1, true) + g (1, false)) := by
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ω : CounterexampleSpace, counterexampleMeasure.real {ω} = (4 : ℝ)⁻¹ :=
    fun ω ↦ by simp [Measure.real, counterexampleMeasure, smul_apply]
  simp_rw [hreal, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  ring

private theorem isDictionaryBound_fullCoordDict_one (N : ℕ) :
    IsDictionaryBound (fullCoordDict 1 N) 1 := by
  refine ⟨one_pos, fun w j ↦ ?_, fun w z ↦ ?_⟩
  · rw [fullCoordDict_apply, PiLp.norm_single, norm_one]
  · rw [dictTranspose_fullCoordDict, one_mul]

/-- Concrete genuine-carrier counterexample showing that under a smooth coercive quadratic
objective ($d = 1, L = 1$), bounded directionally robust full-coordinate dictionary ($m = 1,
N = 2, \bar{A} = 1, \mathcal{A} = \emptyset$), valid zeroth-order step-size schedule with
$\lambda_0 = 1$, zero-mean unit-variance Rademacher evaluation noise ($K = 1$) satisfying
`IsZerothOrderOracleNoise`, and uniform worker-direction arrivals independent of the evaluation
noise, the conditional second moment of honest worker $w = 0$ at step $0$ equals $2$, strictly
exceeding the unscaled expression
$2 m N \|(A^{(0)})^\top \nabla f(x_0) - y_0^{(0)}\|^2 + \frac{K m}{\lambda_0^2} = 1$. -/
theorem counterexample_lemma_B2b_missing_factor_N :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : WorkerDictionary 1 2 1) (A_adv : Finset (Fin 2)) (α β lam : ℕ → ℝ)
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace CounterexampleSpace))
      (l₀ : CounterexampleSpace → Fin 2) (i₀ : CounterexampleSpace → Fin 1)
      (x₀ : CounterexampleSpace → EuclideanSpace ℝ (Fin 1))
      (y₀ : CounterexampleSpace → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ζ₁ ζ₂ : CounterexampleSpace → Fin 2 → Fin 1 → ℝ),
      IsSmoothCoerciveObjective f gradf 1 ∧ IsDictionaryBound A 1 ∧
        SatisfiesDirectionalRobustness A A_adv ∧ IsZerothOrderStepSizeSchedule α β lam ∧
        (0 : Fin 2) ∈ A_advᶜ ∧ (∀ n, counterexampleFiltration n ≤ 𝒢 n) ∧
        (∀ n, 𝒢 n ≤ counterexampleFiltration (n + 1)) ∧
        StronglyMeasurable[counterexampleFiltration 0] x₀ ∧
        (∀ w, StronglyMeasurable[counterexampleFiltration 0] (fun ω ↦ y₀ ω w)) ∧
        Measurable[counterexampleFiltration 1] l₀ ∧ Measurable[counterexampleFiltration 1] i₀ ∧
        (∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise counterexampleMeasure counterexampleFiltration 𝒢
          0 f gradf (A w) x₀ (lam 0) (fun ω ↦ ζ₁ ω w) (fun ω ↦ ζ₂ ω w) 1) ∧
        (∀ (w : Fin 2) (j : Fin 1),
          counterexampleMeasure[fun ω ↦ if l₀ ω = w ∧ i₀ ω = j then (1 : ℝ) else 0 | 𝒢 0] =ᵐ[
            counterexampleMeasure] fun _ ↦ ((1 : ℝ) * (2 : ℝ))⁻¹) ∧
        (∀ (w : Fin 2) (j : Fin 1) (ω : CounterexampleSpace),
          counterexampleMeasure[fun ω' ↦ if l₀ ω' = w ∧ i₀ ω' = j then (1 : ℝ) else 0 |
            counterexampleFiltration 0] ω = ((1 : ℝ) * (2 : ℝ))⁻¹) ∧
        (∀ ω : CounterexampleSpace,
          counterexampleMeasure[fun ω' ↦
            ‖asyncFastDrift
              (fun u ↦ zerothOrderResponse f A (x₀ ω') (lam 0) (ζ₁ ω' u) (ζ₂ ω' u) u)
              (y₀ ω') (l₀ ω') (i₀ ω') 0‖ ^ 2 | counterexampleFiltration 0] ω = 2) ∧
        (∀ ω : CounterexampleSpace,
          2 * (1 : ℝ) * (2 : ℝ) * ‖dictTranspose A 0 (gradf (x₀ ω)) - y₀ ω 0‖ ^ 2 +
            (1 : ℝ) * (1 : ℝ) / (lam 0) ^ 2 = 1) ∧
        (∀ ω : CounterexampleSpace,
          2 * (1 : ℝ) * (2 : ℝ) * ‖dictTranspose A 0 (gradf (x₀ ω)) - y₀ ω 0‖ ^ 2 +
              (1 : ℝ) * (1 : ℝ) / (lam 0) ^ 2 <
            counterexampleMeasure[fun ω' ↦
              ‖asyncFastDrift
                (fun u ↦ zerothOrderResponse f A (x₀ ω') (lam 0) (ζ₁ ω' u) (ζ₂ ω' u) u)
                (y₀ ω') (l₀ ω') (i₀ ω') 0‖ ^ 2 | counterexampleFiltration 0] ω) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ((1 : ℝ) / 2) * ‖x‖ ^ 2
  let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 : ℝ) • x
  let A : WorkerDictionary 1 2 1 := fullCoordDict 1 2
  let A_adv : Finset (Fin 2) := ∅
  let α : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (91 / 100)
  let β : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (4 / 5)
  let lam : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (1 / 4)
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace CounterexampleSpace) :=
    counterexampleNoiseFiltration
  let l₀ : CounterexampleSpace → Fin 2 := Prod.fst
  let i₀ : CounterexampleSpace → Fin 1 := fun _ ↦ 0
  let x₀ : CounterexampleSpace → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y₀ : CounterexampleSpace → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let ζ₁ : CounterexampleSpace → Fin 2 → Fin 1 → ℝ := fun ω _ _ ↦ if ω.2 then 1 else -1
  let ζ₂ : CounterexampleSpace → Fin 2 → Fin 1 → ℝ := fun ω _ _ ↦ if ω.2 then -1 else 1
  have hlam0 : lam 0 = 1 := by dsimp only [lam]; rw [ProbabilityTheory.polyStepSize_apply]; norm_num
  have hFG : ∀ n, counterexampleFiltration n ≤ 𝒢 n := fun n ↦ by
    cases n <;> [ (rw [counterexampleFiltration_zero]; exact bot_le);
      (rw [counterexampleFiltration_succ]; exact le_rfl) ]
  have hGF : ∀ n, 𝒢 n ≤ counterexampleFiltration (n + 1) := fun n ↦ by
    rw [counterexampleFiltration_succ]; exact 𝒢.le n
  have horacle : ∀ w ∈ A_advᶜ, IsZerothOrderOracleNoise counterexampleMeasure
      counterexampleFiltration 𝒢 0 f gradf (A w) x₀ (lam 0) (fun ω ↦ ζ₁ ω w)
      (fun ω ↦ ζ₂ ω w) 1 := fun w _ ↦
    { le_G := hFG 0
      lam_pos := by rw [hlam0]; exact one_pos
      K_pos := one_pos
      stronglyMeasurable_dirGrad := by dsimp only [x₀]; exact stronglyMeasurable_const
      memLp_dirGrad := MemLp.of_discrete
      stronglyMeasurable_bias := by dsimp only [x₀]; exact stronglyMeasurable_const
      memLp_bias := MemLp.of_discrete
      stronglyMeasurable_ζ₁ := fun _ ↦
        ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (comap_measurable (m := (inferInstance : MeasurableSpace Bool))
            Prod.snd)).stronglyMeasurable
      stronglyMeasurable_ζ₂ := fun _ ↦
        ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (-1 : ℝ) else 1)).comp
          (comap_measurable (m := (inferInstance : MeasurableSpace Bool))
            Prod.snd)).stronglyMeasurable
      memLp_ζ₁ := fun _ ↦ MemLp.of_discrete
      memLp_ζ₂ := fun _ ↦ MemLp.of_discrete
      condExp_ζ₁ := fun _ ↦ Filter.EventuallyEq.of_eq <| by
        rw [counterexampleFiltration_zero, condExp_bot]; ext _
        rw [Pi.zero_apply, integral_counterexampleMeasure]; norm_num [ζ₁]
      condExp_ζ₂ := fun _ ↦ Filter.EventuallyEq.of_eq <| by
        rw [counterexampleFiltration_zero, condExp_bot]; ext _
        rw [Pi.zero_apply, integral_counterexampleMeasure]; norm_num [ζ₂]
      condExp_sq_ζ₁_le := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        rw [counterexampleFiltration_zero, condExp_bot, integral_counterexampleMeasure]
        norm_num [ζ₁]
      condExp_sq_ζ₂_le := fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        rw [counterexampleFiltration_zero, condExp_bot, integral_counterexampleMeasure]
        norm_num [ζ₂] }
  have hunif_G : ∀ (w : Fin 2) (j : Fin 1),
      counterexampleMeasure[fun ω ↦ if l₀ ω = w ∧ i₀ ω = j then (1 : ℝ) else 0 | 𝒢 0] =ᵐ[
        counterexampleMeasure] fun _ ↦ ((1 : ℝ) * (2 : ℝ))⁻¹ := fun w j ↦ by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le 0) Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    obtain ⟨t, _, rfl⟩ := hs
    have hsm : MeasurableSet (Prod.snd ⁻¹' t : Set CounterexampleSpace) := MeasurableSet.of_discrete
    rw [← integral_indicator hsm, ← integral_indicator hsm, integral_counterexampleMeasure,
      integral_counterexampleMeasure]
    by_cases ht : true ∈ t <;> by_cases hfl : false ∈ t <;>
      fin_cases w <;> fin_cases j <;> simp [Set.indicator, l₀, i₀, ht, hfl] <;> norm_num
  have hunif_F : ∀ (w : Fin 2) (j : Fin 1) (ω : CounterexampleSpace),
      counterexampleMeasure[fun ω' ↦ if l₀ ω' = w ∧ i₀ ω' = j then (1 : ℝ) else 0 |
        counterexampleFiltration 0] ω = ((1 : ℝ) * (2 : ℝ))⁻¹ := fun w j _ ↦ by
    rw [counterexampleFiltration_zero, condExp_bot, integral_counterexampleMeasure]
    fin_cases w <;> fin_cases j <;> norm_num [l₀, i₀]
  have hh_val : ∀ ω : CounterexampleSpace,
      ‖asyncFastDrift (fun u ↦ zerothOrderResponse f A (x₀ ω) (lam 0) (ζ₁ ω u) (ζ₂ ω u) u)
        (y₀ ω) (l₀ ω) (i₀ ω) 0‖ ^ 2 = if ω.1 = 0 then 4 else 0 := by
    rintro ⟨w, b⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, asyncFastDrift_apply,
      zerothOrderResponse_apply, hlam0]
    have hf_neg : f (-A 0 0) = f (A 0 0) := by dsimp only [f]; rw [norm_neg]
    dsimp only [x₀, y₀, l₀, i₀, ζ₁, ζ₂]
    rw [zero_add, zero_sub, one_smul, hf_neg]
    fin_cases w <;> cases b <;> simp [Real.norm_eq_abs] <;> norm_num
  have hce_h : ∀ ω : CounterexampleSpace,
      counterexampleMeasure[fun ω' ↦
        ‖asyncFastDrift (fun u ↦ zerothOrderResponse f A (x₀ ω') (lam 0) (ζ₁ ω' u) (ζ₂ ω' u) u)
          (y₀ ω') (l₀ ω') (i₀ ω') 0‖ ^ 2 | counterexampleFiltration 0] ω = 2 := fun _ ↦ by
    rw [counterexampleFiltration_zero, condExp_bot, integral_counterexampleMeasure]
    simp only [hh_val]; norm_num
  have hunrep_rhs : ∀ ω : CounterexampleSpace,
      2 * (1 : ℝ) * (2 : ℝ) * ‖dictTranspose A 0 (gradf (x₀ ω)) - y₀ ω 0‖ ^ 2 +
        (1 : ℝ) * (1 : ℝ) / (lam 0) ^ 2 = 1 := fun _ ↦ by
    dsimp only [x₀, y₀, gradf]
    rw [smul_zero, dictTranspose_zero, sub_zero, norm_zero, hlam0]; norm_num
  refine ⟨f, gradf, A, A_adv, α, β, lam, 𝒢, l₀, i₀, x₀, y₀, ζ₁, ζ₂,
    isSmoothCoerciveObjective_quadratic one_pos, isDictionaryBound_fullCoordDict_one 2,
    satisfiesDirectionalRobustness_fullCoord (by decide),
    isZerothOrderStepSizeSchedule_remark_example, by simp [A_adv], hFG, hGF,
    stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    by rw [counterexampleFiltration_succ]; exact Measurable.of_discrete,
    by rw [counterexampleFiltration_succ]; exact measurable_const,
    horacle, hunif_G, hunif_F, hce_h, hunrep_rhs, fun ω ↦ ?_⟩
  rw [hunrep_rhs ω, hce_h ω]; norm_num

/-! ### 2. Slow-Timescale Descent Unbound-Worker Counterexample -/

/-- Infinite arrival sample space `ℕ → Fin 2` modeling sequential uniform binary worker arrivals
across all iterations `n : ℕ`. -/
abbrev AsyncArrivalSpace := ℕ → Fin 2

/-- Uniform probability measure on `Fin 2`. -/
noncomputable def arrivalCoinMeasure : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- `arrivalCoinMeasure` is a probability measure on `Fin 2`. -/
scoped instance instIsProbabilityMeasureArrivalCoinMeasure :
    IsProbabilityMeasure arrivalCoinMeasure where
  measure_univ := by
    change ((2 : ℝ≥0∞)⁻¹ • Measure.count) (Set.univ : Set (Fin 2)) = 1
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Product probability measure of independent uniform worker arrivals on `AsyncArrivalSpace`. -/
noncomputable def asyncArrivalMeasure : Measure AsyncArrivalSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ arrivalCoinMeasure)

/-- `asyncArrivalMeasure` is a probability measure on `AsyncArrivalSpace`. -/
scoped instance instIsProbabilityMeasureAsyncArrivalMeasure :
    IsProbabilityMeasure asyncArrivalMeasure := by
  dsimp only [asyncArrivalMeasure]; infer_instance

/-- Natural arrival filtration `ℱ_n = σ(ω 0, …, ω (n - 1))` on `AsyncArrivalSpace`. -/
noncomputable def asyncArrivalFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace AsyncArrivalSpace) where
  seq n := ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk ↦ Nat.lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

/-- At step `0`, `asyncArrivalFiltration` is the trivial $\sigma$-algebra `⊥`. -/
@[simp, grind =]
theorem asyncArrivalFiltration_zero : asyncArrivalFiltration 0 = ⊥ := by
  simp [asyncArrivalFiltration]

private theorem integral_arrivalCoinMeasure (g : Fin 2 → ℝ) :
    ∫ w : Fin 2, g w ∂arrivalCoinMeasure = (2 : ℝ)⁻¹ * (g 0 + g 1) := by
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ w : Fin 2, arrivalCoinMeasure.real {w} = (2 : ℝ)⁻¹ := fun w ↦ by
    simp [Measure.real, arrivalCoinMeasure, smul_apply]
  simp_rw [hreal, smul_eq_mul, Fin.sum_univ_two]; ring

private theorem asyncArrivalMeasure_hasUniformArrival :
    HasUniformArrival asyncArrivalMeasure asyncArrivalFiltration
      (fun n ω ↦ ω n) (fun _ _ ↦ (0 : Fin 1)) where
  m_pos := one_pos
  N_pos := two_pos
  stronglyMeasurable_indicator n w j := by
    have hm_n : Measurable[asyncArrivalFiltration (n + 1)]
        (fun ω : AsyncArrivalSpace ↦ ω n) :=
      (comap_measurable (m := (inferInstance : MeasurableSpace (Fin 2)))
        (fun ω : AsyncArrivalSpace ↦ ω n)).mono
        (le_iSup₂ (f := fun k _ ↦
          MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance) n
          (Nat.lt_succ_self n)) le_rfl
    have hj : (0 : Fin 1) = j := Subsingleton.elim 0 j
    have hset : MeasurableSet[asyncArrivalFiltration (n + 1)]
        {ω : AsyncArrivalSpace | ω n = w ∧ (0 : Fin 1) = j} := by
      have heq : {ω : AsyncArrivalSpace | ω n = w ∧ (0 : Fin 1) = j} =
          (fun ω : AsyncArrivalSpace ↦ ω n) ⁻¹' {w} := by ext ω; simp [hj]
      rw [heq]; exact hm_n (measurableSet_singleton w)
    exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  condExp_indicator n w j := by
    have hindep_all : ProbabilityTheory.iIndep
        (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance)
        asyncArrivalMeasure :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ arrivalCoinMeasure)
        (X := fun _ (x : Fin 2) ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({n} : Set ℕ) (Set.Iio n) :=
      Set.disjoint_singleton_left.mpr (lt_irrefl n)
    have hindep_sup : ProbabilityTheory.Indep
        (⨆ k ∈ ({n} : Set ℕ),
          MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance)
        (asyncArrivalFiltration n) asyncArrivalMeasure :=
      ProbabilityTheory.indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le) hindep_all hdisj
    have hindep_n : ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω n) inferInstance)
        (asyncArrivalFiltration n) asyncArrivalMeasure := by
      have hsup : (⨆ k ∈ ({n} : Set ℕ),
          MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance) =
          MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω n) inferInstance :=
        le_antisymm (iSup₂_le fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk])
          (le_iSup₂ (f := fun k _ ↦
            MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance)
            n (Set.mem_singleton n))
      rwa [hsup] at hindep_sup
    have hf_meas : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : AsyncArrivalSpace ↦ ω n) inferInstance]
        (fun ω : AsyncArrivalSpace ↦ if ω n = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0) := by
      have hm := comap_measurable (m := (inferInstance : MeasurableSpace (Fin 2)))
        (fun ω : AsyncArrivalSpace ↦ ω n)
      have hj : (0 : Fin 1) = j := Subsingleton.elim 0 j
      have hset : MeasurableSet[MeasurableSpace.comap
          (fun ω : AsyncArrivalSpace ↦ ω n) inferInstance]
          {ω : AsyncArrivalSpace | ω n = w ∧ (0 : Fin 1) = j} := by
        have heq : {ω : AsyncArrivalSpace | ω n = w ∧ (0 : Fin 1) = j} =
            (fun ω : AsyncArrivalSpace ↦ ω n) ⁻¹' {w} := by ext ω; simp [hj]
        rw [heq]; exact hm (measurableSet_singleton w)
      exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
    have hce := MeasureTheory.condExp_indep_eq ((measurable_pi_apply n).comap_le)
      (asyncArrivalFiltration.le n) hf_meas hindep_n
    have hint_eq : ∫ ω, (if ω n = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0)
        ∂asyncArrivalMeasure = ((1 : ℝ) * (2 : ℝ))⁻¹ := by
      let g : Fin 2 → ℝ := fun u ↦ if u = w ∧ (0 : Fin 1) = j then (1 : ℝ) else 0
      have hmap : asyncArrivalMeasure.map (fun ω : AsyncArrivalSpace ↦ ω n) =
          arrivalCoinMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ arrivalCoinMeasure) n
      have h1 : ∫ ω, g (ω n) ∂asyncArrivalMeasure = ∫ u, g u ∂arrivalCoinMeasure := by
        rw [← hmap]
        exact (integral_map (measurable_pi_apply n).aemeasurable
          (StronglyMeasurable.of_discrete.aestronglyMeasurable)).symm
      change ∫ ω, g (ω n) ∂asyncArrivalMeasure = ((1 : ℝ) * (2 : ℝ))⁻¹
      rw [h1, integral_arrivalCoinMeasure]
      fin_cases w <;> fin_cases j <;> norm_num [g]
    filter_upwards [hce] with ω hω
    simpa [hint_eq] using hω

/-- Deterministic recursive execution of the signed two-timescale algorithm on `AsyncArrivalSpace`
starting from `x₀ = e₀`, `y₀(0) = e₀`, `y₀(1) = -e₀` with zero delay and noiseless two-point
evaluations. -/
private noncomputable def b8StepState (α_alg β_alg lam : ℕ → ℝ) :
    ℕ → AsyncArrivalSpace → EuclideanSpace ℝ (Fin 1) × (Fin 2 → EuclideanSpace ℝ (Fin 1))
  | 0, _ =>
      (EuclideanSpace.single 0 (1 : ℝ),
        fun w ↦ if w = 0 then EuclideanSpace.single 0 (1 : ℝ)
          else -EuclideanSpace.single 0 (1 : ℝ))
  | n + 1, ω =>
      let prev := b8StepState α_alg β_alg lam n ω
      (farSignStepX (fullCoordDict 1 2) {ω n} (fun _ ↦ {0}) (α_alg n) prev.1 prev.2,
       farSignStepY {ω n} (fun _ ↦ {0}) (β_alg n) prev.2
         (farSignZerothOrderResp
           (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2)
           (fullCoordDict 1 2) ∅ (fun _ ↦ prev.1) (lam n) 0 0 0))

private theorem zero_noise_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    (μ[fun _ : Ω ↦ (0 : ℝ) | ℱ n] =ᵐ[μ] 0) ∧
      (μ[fun _ : Ω ↦ ((0 : ℝ) ^ 2) | ℱ n] ≤ᵐ[μ] fun _ ↦ (1 : ℝ)) := by
  refine ⟨by change μ[(0 : Ω → ℝ) | ℱ n] =ᵐ[_] 0; rw [condExp_zero], ?_⟩
  have hce : μ[fun _ : Ω ↦ ((0 : ℝ) ^ 2) | ℱ n] = fun _ ↦ 0 := by
    simp only [zero_pow (by decide : 2 ≠ 0)]; exact condExp_const (μ := μ) (ℱ.le n) (0 : ℝ)
  rw [hce]; exact Filter.Eventually.of_forall fun _ ↦ zero_le_one

/-- Complete infinite-horizon counterexample on `AsyncArrivalSpace = ℕ → Fin 2` satisfying
`IsSmoothCoerciveObjective`, `IsDictionaryBound`, `SatisfiesDirectionalRobustness`,
`IsZerothOrderStepSizeSchedule`, `HasUniformArrival`, zero staleness, exact signed slow/fast
recursions, and `IsTwoTimescaleDriftProcess` ($d = 1, m = 1, N = 2, \mathcal{A} = \emptyset,
L = 1, \bar{A} = 1, K_5 = 2$), where honest worker $w = 0$ has zero tracking error
$e_0^{(0)} = 0$ while $e_0^{(1)} = -2 e_0$, so for every $\eta > 0$ and every sample path $\omega$,
$f(x_0) - \alpha_0 \eta \|\nabla f(x_0)\|_1 + 2 \alpha_0 |\mathcal{A}^c| \|e_0^{(0)}\|_1 +
\frac{L}{2} \alpha_0^2 K_5^2 < \mathbb{E}[f(x_1) \mid \mathcal{F}_0](\omega)$. -/
theorem counterexample_lemma_B8_unbound_worker :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : WorkerDictionary 1 2 1) (A_adv : Finset (Fin 2)) (α_alg β_alg lam α β : ℕ → ℝ)
      (x : ℕ → AsyncArrivalSpace → EuclideanSpace ℝ (Fin 1))
      (y : ℕ → AsyncArrivalSpace → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (τ_w : ℕ → AsyncArrivalSpace → Fin 2 → ℕ)
      (ζ₁ ζ₂ : ℕ → AsyncArrivalSpace → Fin 2 → Fin 1 → ℝ)
      (Y_adv : ℕ → AsyncArrivalSpace → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsSmoothCoerciveObjective f gradf 1 ∧ IsDictionaryBound A 1 ∧
        SatisfiesDirectionalRobustness A A_adv ∧
        IsZerothOrderStepSizeSchedule α_alg β_alg lam ∧
        IsZerothOrderStepSizeSchedule α β lam ∧
        (∀ n, α n = α_alg n / ((1 : ℝ) * (2 : ℝ)) ∧ β n = β_alg n / ((1 : ℝ) * (2 : ℝ))) ∧
        (0 : Fin 2) ∈ A_advᶜ ∧
        HasUniformArrival asyncArrivalMeasure asyncArrivalFiltration
          (fun n ω ↦ ω n) (fun _ _ ↦ (0 : Fin 1)) ∧
        (∀ n ω, x (n + 1) ω =
          farSignStepX A {ω n} (fun _ ↦ {(0 : Fin 1)}) (α_alg n) (x n ω) (y n ω)) ∧
        (∀ n ω w, y (n + 1) ω w =
          farSignStepY {ω n} (fun _ ↦ {(0 : Fin 1)}) (β_alg n) (y n ω)
            (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
              (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)) w) ∧
        IsTwoTimescaleDriftProcess asyncArrivalMeasure asyncArrivalFiltration A A_adv gradf
          α β lam x y τ_w (fun n ω ↦ asyncSlowDrift A (y n ω) (ω n) 0)
          (fun n ω w ↦ asyncFastDrift
            (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n)
              (ζ₁ n ω) (ζ₂ n ω) (Y_adv n ω)) (y n ω) (ω n) 0 w)
          (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
          1 8 4 0 8 2 ∧
        (∀ η > 0, ∀ ω : AsyncArrivalSpace,
          f (x 0 ω) - α 0 * η * l1Norm (gradf (x 0 ω)) +
              2 * α 0 * (A_advᶜ.card : ℝ) *
                l1Norm (y 0 ω 0 - dictTranspose A 0 (gradf (x 0 ω))) +
              ((1 : ℝ) / 2) * α 0 ^ 2 * (2 : ℝ) ^ 2 <
            asyncArrivalMeasure[fun ω' ↦ f (x 1 ω') | asyncArrivalFiltration 0] ω) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2
  let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ (1 : ℝ) • z
  let A : WorkerDictionary 1 2 1 := fullCoordDict 1 2
  let A_adv : Finset (Fin 2) := ∅
  let α_alg : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (91 / 100)
  let β_alg : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (4 / 5)
  let lam : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (1 / 4)
  let α : ℕ → ℝ := fun n ↦ α_alg n / ((1 : ℝ) * (2 : ℝ))
  let β : ℕ → ℝ := fun n ↦ β_alg n / ((1 : ℝ) * (2 : ℝ))
  let x : ℕ → AsyncArrivalSpace → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ (b8StepState α_alg β_alg lam n ω).1
  let y : ℕ → AsyncArrivalSpace → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ (b8StepState α_alg β_alg lam n ω).2
  let τ_w : ℕ → AsyncArrivalSpace → Fin 2 → ℕ := fun _ _ _ ↦ 0
  have hsched_alg : IsZerothOrderStepSizeSchedule α_alg β_alg lam :=
    isZerothOrderStepSizeSchedule_remark_example
  have hl_meas : ∀ n, Measurable[asyncArrivalFiltration (n + 1)]
      (fun ω : AsyncArrivalSpace ↦ ω n) :=
    fun n ↦ (comap_measurable (m := (inferInstance : MeasurableSpace (Fin 2)))
      (fun ω : AsyncArrivalSpace ↦ ω n)).mono
      (le_iSup₂ (f := fun k _ ↦
        MeasurableSpace.comap (fun ω : AsyncArrivalSpace ↦ ω k) inferInstance) n
        (Nat.lt_succ_self n)) le_rfl
  have hproc : IsTwoTimescaleDriftProcess asyncArrivalMeasure asyncArrivalFiltration A A_adv gradf
      α β lam x y τ_w (fun n ω ↦ asyncSlowDrift A (y n ω) (ω n) 0)
      (fun n ω w ↦ asyncFastDrift
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n ω u) ω) (lam n) 0 0 0)
        (y n ω) (ω n) 0 w)
      (fun n ω w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n ω w) ω) (lam n) w)
      1 8 4 0 8 2 := by
    have h0 := IsTwoTimescaleDriftProcess.ofZerothOrder (μ := asyncArrivalMeasure)
      (ℱ := asyncArrivalFiltration) (𝒢 := asyncArrivalFiltration)
      (isSmoothCoerciveObjective_quadratic one_pos) (isDictionaryBound_fullCoordDict_one 2) A_adv
      (fun _ ↦ le_rfl) (fun n ↦ asyncArrivalFiltration.mono (Nat.le_succ n))
      α_alg β_alg lam hsched_alg.lam_pos (fun n ω ↦ ω n) (fun _ _ ↦ (0 : Fin 1))
      asyncArrivalMeasure_hasUniformArrival hl_meas (fun _ ↦ measurable_const) x y τ_w 0 0 0
      one_pos stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
      (memLp_const _) (fun _ _ ↦ memLp_const _)
      (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ Nat.zero_le _)
      (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ stronglyMeasurable_const)
      (fun _ _ _ _ ↦ memLp_const 0) (fun _ _ _ _ ↦ memLp_const 0)
      (fun n _ _ _ ↦ (zero_noise_condExp asyncArrivalMeasure asyncArrivalFiltration n).1)
      (fun n _ _ _ ↦ (zero_noise_condExp asyncArrivalMeasure asyncArrivalFiltration n).1)
      (fun n _ _ _ ↦ (zero_noise_condExp asyncArrivalMeasure asyncArrivalFiltration n).2)
      (fun n _ _ _ ↦ (zero_noise_condExp asyncArrivalMeasure asyncArrivalFiltration n).2)
      (fun _ _ hw ↦ False.elim (Finset.notMem_empty _ hw))
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    convert h0 using 1 <;> (try dsimp only [α, β]) <;> norm_num
  have hα0 : α_alg 0 = 1 := by
    dsimp only [α_alg]; rw [ProbabilityTheory.polyStepSize_apply]; norm_num
  have hαsa0 : α 0 = (2 : ℝ)⁻¹ := by dsimp only [α]; rw [hα0]; norm_num
  have hfx0 : ∀ ω : AsyncArrivalSpace, f (x 0 ω) = 1 / 2 := fun _ ↦ by
    dsimp only [f, x, b8StepState]; rw [PiLp.norm_single, norm_one, one_pow, mul_one]
  have hgrad0 : ∀ ω : AsyncArrivalSpace, l1Norm (gradf (x 0 ω)) = 1 := fun _ ↦ by
    dsimp only [gradf, x, b8StepState]
    rw [one_smul, l1Norm_def, Fin.sum_univ_one, PiLp.single_eq_same, abs_one]
  have herr0 : ∀ ω : AsyncArrivalSpace,
      l1Norm (y 0 ω 0 - dictTranspose A 0 (gradf (x 0 ω))) = 0 := fun ω ↦ by
    have heq : y 0 ω 0 = dictTranspose A 0 (gradf (x 0 ω)) := by
      dsimp only [y, x, b8StepState, gradf, A]; rw [one_smul, dictTranspose_fullCoordDict]; simp
    rw [heq, sub_self, l1Norm_zero]
  have hx1_val : ∀ ω : AsyncArrivalSpace,
      x 1 ω = if ω 0 = 0 then 0 else (2 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1 := fun ω ↦ by
    dsimp only [x, b8StepState]
    rw [farSignStepX_def, Finset.sum_singleton, Finset.sum_singleton, hα0, one_smul,
      fullCoordDict_apply]
    rcases (by omega : ω 0 = 0 ∨ ω 0 = 1) with h0 | h1
    · simp only [h0, ↓reduceIte, PiLp.single_eq_same,
        ODE.scalarSgn_of_neg (by norm_num : (-1 : ℝ) < 0), neg_one_smul, add_neg_cancel]
    · simp only [h1, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, PiLp.neg_apply,
        PiLp.single_eq_same, neg_neg, ODE.scalarSgn_of_pos zero_lt_one, one_smul, two_smul]
  have hfx1_val : ∀ ω : AsyncArrivalSpace, f (x 1 ω) = if ω 0 = 0 then 0 else 2 := fun ω ↦ by
    rw [hx1_val ω]; dsimp only [f]
    by_cases h0 : ω 0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        PiLp.norm_single, norm_one]; norm_num
  have hce_fx1 : ∀ ω : AsyncArrivalSpace,
      asyncArrivalMeasure[fun ω' ↦ f (x 1 ω') | asyncArrivalFiltration 0] ω = 1 := fun _ ↦ by
    rw [asyncArrivalFiltration_zero, condExp_bot]
    have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ arrivalCoinMeasure) 0
    let g : Fin 2 → ℝ := fun u ↦ if u = 0 then 0 else 2
    rw [show (fun ω' : AsyncArrivalSpace ↦ f (x 1 ω')) = fun ω' ↦ g (ω' 0) from funext hfx1_val]
    have hint : ∫ ω', g (ω' 0) ∂asyncArrivalMeasure = ∫ u, g u ∂arrivalCoinMeasure := by
      rw [← hmap]
      exact (integral_map (measurable_pi_apply 0).aemeasurable
        (StronglyMeasurable.of_discrete.aestronglyMeasurable)).symm
    rw [hint, integral_arrivalCoinMeasure]; norm_num [g]
  refine ⟨f, gradf, A, A_adv, α_alg, β_alg, lam, α, β, x, y, τ_w, 0, 0, 0,
    isSmoothCoerciveObjective_quadratic one_pos, isDictionaryBound_fullCoordDict_one 2,
    satisfiesDirectionalRobustness_fullCoord (by decide), hsched_alg,
    isZerothOrderStepSizeSchedule_div_const hsched_alg (by norm_num),
    fun _ ↦ ⟨rfl, rfl⟩, by simp [A_adv], asyncArrivalMeasure_hasUniformArrival,
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hproc, fun η hη ω ↦ ?_⟩
  rw [hfx0 ω, hgrad0 ω, herr0 ω, hαsa0, hce_fx1 ω]
  rw [(by decide : (A_advᶜ : Finset (Fin 2)).card = 2)]; linarith

/-! ### 3. Heavy-Tailed Staleness Expectation Order Counterexample -/

/-- Heavy-tailed discrete probability mass function on `ℕ` with survival probability
`P(m ≥ n) = (n + 1) ^ (-5/2)`:
`delayPMF m = (m + 1) ^ (-5/2) - (m + 2) ^ (-5/2)`. -/
noncomputable def delayPMF (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) - ((m : ℝ) + 2) ^ (-(5 / 2 : ℝ))

/-- Nonnegativity of `delayPMF m` for every `m : ℕ`. -/
theorem delayPMF_nonneg (m : ℕ) : 0 ≤ delayPMF m := by
  dsimp only [delayPMF]
  have hpow : ((m : ℝ) + 2) ^ (-(5 / 2 : ℝ)) ≤ ((m : ℝ) + 1) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  linarith

private theorem sum_range_delayPMF_tail (n K : ℕ) :
    ∑ k ∈ Finset.range K, delayPMF (n + k) =
      ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) - (((n + K : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, delayPMF]; push_cast; ring

private theorem hasSum_delayPMF_tail (n : ℕ) :
    HasSum (fun k : ℕ ↦ delayPMF (n + k)) (((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ delayPMF_nonneg (n + k))]
  simp_rw [sum_range_delayPMF_tail]
  have hlim : Tendsto (fun K : ℕ ↦ (((n + K : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ))) atTop (𝓝 0) := by
    have hshift : (fun K : ℕ ↦ (((n + K : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ))) =
        fun K : ℕ ↦ (((K + n : ℕ) : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by ext K; rw [add_comm n K]
    rw [hshift]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)))
  simpa using tendsto_const_nhds.sub hlim

/-- Discrete probability measure on `ℕ` weighted by `delayPMF`. -/
noncomputable def delayMeasure : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ ENNReal.ofReal (delayPMF m) • Measure.dirac m)

/-- `delayMeasure` is a probability measure on `ℕ`. -/
scoped instance instIsProbabilityMeasureDelayMeasure : IsProbabilityMeasure delayMeasure where
  measure_univ := by
    rw [delayMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hsum := hasSum_delayPMF_tail 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow] at hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg delayPMF_nonneg hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]

private theorem delayPMF_le_deriv (m : ℕ) :
    delayPMF m ≤ (5 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-(7 / 2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hab : (m : ℝ) + 1 < (m : ℝ) + 2 := by linarith
  have hderiv : ∀ x ∈ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2),
      HasDerivAt (fun t : ℝ ↦ t ^ (-(5 / 2 : ℝ)))
        (-(5 / 2 : ℝ) * x ^ (-(7 / 2 : ℝ))) x := fun x hx ↦ by
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := -(5 / 2 : ℝ))
      (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
    rwa [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by ring] at hd
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-(5 / 2 : ℝ)))
      (Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (f := fun t : ℝ ↦ t ^ (-(5 / 2 : ℝ)))
      (f' := fun t : ℝ ↦ -(5 / 2 : ℝ) * t ^ (-(7 / 2 : ℝ))) hab hcont
      (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨c, hc_mem, hc_eq⟩
  rw [show ((m : ℝ) + 2) - ((m : ℝ) + 1) = 1 by ring, div_one] at hc_eq
  rw [show delayPMF m = (5 / 2 : ℝ) * c ^ (-(7 / 2 : ℝ)) by dsimp only [delayPMF]; linarith]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hm_pos hc_mem.1.le (by norm_num)) (by norm_num)

private theorem integrable_of_delayMeasure_nonneg {g : ℕ → ℝ} (hg_nn : ∀ m, 0 ≤ g m)
    (hg_sum : Summable (fun m : ℕ ↦ delayPMF m * g m)) :
    Integrable g delayMeasure ∧ ∫ m : ℕ, g m ∂delayMeasure = ∑' m : ℕ, delayPMF m * g m := by
  have hdir : ∀ m : ℕ,
      Integrable g (ENNReal.ofReal (delayPMF m) • Measure.dirac m) ∧
        ∫ x, g x ∂(ENNReal.ofReal (delayPMF m) • Measure.dirac m) = delayPMF m * g m ∧
        ∫ x, ‖g x‖ ∂(ENNReal.ofReal (delayPMF m) • Measure.dirac m) = delayPMF m * g m := by
    intro m
    have hint : Integrable g (ENNReal.ofReal (delayPMF m) • Measure.dirac m) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
    refine ⟨hint, ?_, ?_⟩
    · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (delayPMF_nonneg m),
        smul_eq_mul]
    · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (delayPMF_nonneg m),
        smul_eq_mul, Real.norm_of_nonneg (hg_nn m)]
  have hint_sum : Integrable g delayMeasure := by
    rw [delayMeasure, integrable_sum_measure_iff]
    exact ⟨fun m ↦ (hdir m).1, by simpa only [fun m ↦ (hdir m).2.2] using hg_sum⟩
  exact ⟨hint_sum, by
    rw [delayMeasure, integral_sum_measure hint_sum]
    exact tsum_congr fun m ↦ (hdir m).2.1⟩

private theorem summable_delayPMF_mul_sq :
    Summable (fun m : ℕ ↦ delayPMF m * (m : ℝ) ^ 2) := by
  have hbound : ∀ m : ℕ, delayPMF m * (m : ℝ) ^ 2 ≤
      (5 / 2 : ℝ) * ProbabilityTheory.polyStepSize 1 1 (3 / 2) m := fun m ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsq_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hrpow : ((m : ℝ) + 1) ^ (-(7 / 2 : ℝ)) * ((m : ℝ) + 1) ^ 2 =
        ProbabilityTheory.polyStepSize 1 1 (3 / 2) m := by
      rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_add hm1,
        ProbabilityTheory.polyStepSize_apply, one_div, ← Real.rpow_neg hm1.le]
      congr 1; ring
    calc delayPMF m * (m : ℝ) ^ 2
        ≤ (5 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-(7 / 2 : ℝ)) * ((m : ℝ) + 1) ^ 2 :=
          mul_le_mul (delayPMF_le_deriv m) hsq_le (sq_nonneg _) (by positivity)
      _ = (5 / 2 : ℝ) * (((m : ℝ) + 1) ^ (-(7 / 2 : ℝ)) * ((m : ℝ) + 1) ^ 2) := by ring
      _ = (5 / 2 : ℝ) * ProbabilityTheory.polyStepSize 1 1 (3 / 2) m := by rw [hrpow]
  exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (delayPMF_nonneg m) (sq_nonneg _)) hbound
    (((ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos).mpr (by norm_num)).mul_left _)

/-- The canonical dominating delay `m ↦ (m : ℝ)` belongs to $L^2(\text{delayMeasure})$, so
$\mathbb{E}[\tau^2] < \infty$. -/
theorem memLp_delay_id_delayMeasure : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 delayMeasure := by
  have hint : Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) delayMeasure :=
    (integrable_of_delayMeasure_nonneg (fun m ↦ sq_nonneg _) summable_delayPMF_mul_sq).1
  rw [memLp_two_iff_integrable_sq (StronglyMeasurable.of_discrete.aestronglyMeasurable)]
  simpa using hint

private noncomputable def delayStepState (α β lam : ℕ → ℝ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1))
  | 0, _ => (0, 0)
  | n + 1, m =>
      let prev : ℕ → EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
        fun k ↦ if k ≤ n then delayStepState α β lam k m else (0, 0)
      (farSignStepX (fullCoordDict 1 1) {0} (fun _ ↦ {0}) (α n) (prev n).1 (prev n).2,
       farSignStepY {0} (fun _ ↦ {0}) (β n) (prev n).2
         (farSignZerothOrderResp
           (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2)
           (fullCoordDict 1 1) ∅ (fun _ ↦ (prev (n - min m n)).1) (lam n) 0 0 0))
termination_by n _ => n

private def delayConstFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

/-- Concrete genuine-carrier counterexample on `delayMeasure` (`IsProbabilityMeasure delayMeasure`,
`MemLp (fun m : ℕ ↦ (m : ℝ)) 2 delayMeasure`, `0 < ∫ m, (m : ℝ) ^ 2 ∂delayMeasure`) constructing a
complete `IsTwoTimescaleDriftProcess` execution ($d = 1, N = 1, m = 1, \mathcal{A} = \emptyset,
L = 1, \bar{A} = 1, K_2 = 4, K_5 = 1$) with causal adapted delays $\tau_n(m) = \min(m, n) \le m$,
polynomial step sizes $\alpha_n = (1 + n)^{-0.91}$, $\beta_n = \frac{1}{36}(1 + n)^{-0.8} <
\frac{1}{2(4 K_2 + 1)}$, and $\lambda_n = (1 + n)^{-0.25}$ such that for every constant $C_D > 0$
there exists an iteration $n \ge 1$ satisfying
$C_D \mathbb{E}[\tau^2] \alpha_n^2 < \mathbb{E}[D_n]$. -/
theorem counterexample_delay_expectation_order :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A : WorkerDictionary 1 1 1) (A_adv : Finset (Fin 1))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (α β lam : ℕ → ℝ)
      (x : ℕ → ℕ → EuclideanSpace ℝ (Fin 1))
      (y : ℕ → ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1)) (τ_w : ℕ → ℕ → Fin 1 → ℕ)
      (Y_adv : ℕ → ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure delayMeasure ∧ IsSmoothCoerciveObjective f gradf 1 ∧
        IsDictionaryBound A 1 ∧ SatisfiesDirectionalRobustness A A_adv ∧
        (α = ProbabilityTheory.polyStepSize 1 1 (91 / 100)) ∧
        (β = ProbabilityTheory.polyStepSize (1 / 36) 1 (4 / 5)) ∧
        (lam = ProbabilityTheory.polyStepSize 1 1 (1 / 4)) ∧
        IsZerothOrderStepSizeSchedule α β lam ∧
        (∀ n : ℕ, β n < 1 / (2 * (4 * (4 : ℝ) + 1))) ∧
        MemLp (fun m : ℕ ↦ (m : ℝ)) 2 delayMeasure ∧
        (0 < ∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure) ∧
        (∀ (n m : ℕ) (w : Fin 1), τ_w n m w ≤ n ∧ τ_w n m w ≤ m) ∧
        IsTwoTimescaleDriftProcess delayMeasure ℱ A A_adv gradf α β lam x y τ_w
          (fun n m ↦ asyncSlowDrift A (y n m) 0 0)
          (fun n m w ↦ asyncFastDrift
            (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n m u) m) (lam n) 0 0
              (Y_adv n m)) (y n m) 0 0 w)
          (fun n m w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n m w) m) (lam n) w)
          1 4 2 0 4 1 ∧
        (∀ C_D > 0, ∃ n : ℕ, 1 ≤ n ∧
          C_D * (∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure) * α n ^ 2 <
            ∫ m : ℕ,
              ((4 * (4 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * β n ^ 2 +
                (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) * (τ_w n m 0 : ℝ) *
                ∑ k ∈ Finset.Ico (n - τ_w n m 0) n, α k ^ 2) ∂delayMeasure) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2
  let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ (1 : ℝ) • z
  let A : WorkerDictionary 1 1 1 := fullCoordDict 1 1
  let A_adv : Finset (Fin 1) := ∅
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ) := delayConstFiltration
  let α : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (91 / 100)
  let β₀ : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (4 / 5)
  let β : ℕ → ℝ := ProbabilityTheory.polyStepSize (1 / 36) 1 (4 / 5)
  let lam : ℕ → ℝ := ProbabilityTheory.polyStepSize 1 1 (1 / 4)
  let x : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun n m ↦ (delayStepState α β lam n m).1
  let y : ℕ → ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun n m ↦ (delayStepState α β lam n m).2
  let τ_w : ℕ → ℕ → Fin 1 → ℕ := fun n m _ ↦ min m n
  let D_n : ℕ → ℕ → ℝ := fun n m ↦
    (4 * (4 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * β n ^ 2 +
      (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) *
      (τ_w n m 0 : ℝ) * ∑ k ∈ Finset.Ico (n - τ_w n m 0) n, α k ^ 2
  have hsched0 : IsZerothOrderStepSizeSchedule α β₀ lam :=
    isZerothOrderStepSizeSchedule_remark_example
  have hβ_eq : β = fun n ↦ (1 / 36 : ℝ) * β₀ n := by
    ext n; dsimp only [β, β₀]
    rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply]; ring
  have hsched : IsZerothOrderStepSizeSchedule α β lam :=
    { toIsStepSizeSchedule := by
        simpa only [one_mul, ← hβ_eq] using
          hsched0.toIsStepSizeSchedule.const_mul one_pos (by norm_num : (0 : ℝ) < 1 / 36)
      lam_pos := hsched0.lam_pos
      summable_β_sq_div_lam_sq := by
        rw [show (fun n ↦ β n ^ 2 / lam n ^ 2) =
            fun n ↦ (1 / 36 : ℝ) ^ 2 * (β₀ n ^ 2 / lam n ^ 2) by ext n; rw [hβ_eq]; ring]
        exact hsched0.summable_β_sq_div_lam_sq.mul_left _
      summable_β_mul_lam := by
        rw [show (fun n ↦ β n * lam n) = fun n ↦ (1 / 36 : ℝ) * (β₀ n * lam n) by
            ext n; rw [hβ_eq]; ring]
        exact hsched0.summable_β_mul_lam.mul_left _ }
  have hβ_small : ∀ n : ℕ, β n < 1 / (2 * (4 * (4 : ℝ) + 1)) := fun n ↦ by
    dsimp only [β]; rw [ProbabilityTheory.polyStepSize_apply]
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (4 / 5 : ℝ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 36) hge1]
  have hunif : HasUniformArrival delayMeasure ℱ
      (fun _ _ ↦ (0 : Fin 1)) (fun _ _ ↦ (0 : Fin 1)) :=
    { m_pos := one_pos
      N_pos := one_pos
      stronglyMeasurable_indicator := fun _ _ _ ↦ stronglyMeasurable_const
      condExp_indicator := fun n w j ↦ by
        simp only [Subsingleton.elim w 0, Subsingleton.elim j 0, and_self, ↓reduceIte,
          Nat.cast_one, mul_one, inv_one]
        rw [condExp_const (ℱ.le n)] }
  have hx0 : x 0 = 0 := by ext m i; dsimp only [x]; rw [delayStepState]; rfl
  have hy0 : ∀ w : Fin 1, (fun m ↦ y 0 m w) = 0 := fun w ↦ by
    ext m i; dsimp only [y]; rw [delayStepState]; rfl
  have hstepX : ∀ n m, x (n + 1) m =
      farSignStepX A {0} (fun _ ↦ {0}) (α n) (x n m) (y n m) := fun n m ↦ by
    dsimp only [x, y, A]; (conv_lhs => rw [delayStepState]); simp
  have hstepY : ∀ n m w, y (n + 1) m w =
      farSignStepY {0} (fun _ ↦ {0}) (β n) (y n m)
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n m u) m) (lam n) 0 0 0) w :=
    fun n m w ↦ by
      dsimp only [x, y, τ_w, f, A, A_adv]; (conv_lhs => rw [delayStepState])
      simp [Nat.sub_le n (min m n)]
  have hproc : IsTwoTimescaleDriftProcess delayMeasure ℱ A A_adv gradf α β lam x y τ_w
      (fun n m ↦ asyncSlowDrift A (y n m) 0 0)
      (fun n m w ↦ asyncFastDrift
        (farSignZerothOrderResp f A A_adv (fun u ↦ x (n - τ_w n m u) m) (lam n) 0 0 0)
        (y n m) 0 0 w)
      (fun n m w ↦ zerothOrderBiasVec f gradf A (x (n - τ_w n m w) m) (lam n) w)
      1 4 2 0 4 1 := by
    have hproc0 := IsTwoTimescaleDriftProcess.ofZerothOrder (μ := delayMeasure)
      (ℱ := ℱ) (𝒢 := ℱ) (isSmoothCoerciveObjective_quadratic one_pos)
      (isDictionaryBound_fullCoordDict_one 1) A_adv (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      α β lam hsched.lam_pos (fun _ _ ↦ (0 : Fin 1)) (fun _ _ ↦ (0 : Fin 1))
      hunif (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) x y τ_w 0 0 0
      one_pos (by rw [hx0]; exact stronglyMeasurable_const)
      (fun w ↦ by rw [hy0 w]; exact stronglyMeasurable_const)
      (by rw [hx0]; exact memLp_const 0) (fun w _ ↦ by rw [hy0 w]; exact memLp_const 0)
      (fun _ n ↦ by
        change StronglyMeasurable (fun m : ℕ ↦ min m n)
        exact (measurable_of_countable _).stronglyMeasurable)
      (fun n m _ ↦ Nat.min_le_right m n)
      (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ stronglyMeasurable_const)
      (fun _ _ _ _ ↦ memLp_const 0) (fun _ _ _ _ ↦ memLp_const 0)
      (fun n _ _ _ ↦ (zero_noise_condExp delayMeasure ℱ n).1)
      (fun n _ _ _ ↦ (zero_noise_condExp delayMeasure ℱ n).1)
      (fun n _ _ _ ↦ (zero_noise_condExp delayMeasure ℱ n).2)
      (fun n _ _ _ ↦ (zero_noise_condExp delayMeasure ℱ n).2)
      (fun _ _ hw ↦ False.elim (Finset.notMem_empty _ hw)) hstepX hstepY
    convert hproc0 using 1 <;> norm_num
  have hE_sum := summable_delayPMF_mul_sq
  have hE_pos : 0 < ∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure := by
    rw [(integrable_of_delayMeasure_nonneg (fun m ↦ sq_nonneg _) hE_sum).2]
    have hlt : (3 : ℝ) ^ (-(5 / 2 : ℝ)) < (2 : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
    have h1 : 0 < delayPMF 1 * ((1 : ℕ) : ℝ) ^ 2 := by dsimp only [delayPMF]; norm_num; linarith
    exact h1.trans_le (hE_sum.le_tsum 1 (fun m _ ↦ mul_nonneg (delayPMF_nonneg m) (sq_nonneg _)))
  have htail_int : ∀ n : ℕ,
      Integrable (fun m : ℕ ↦ if n ≤ m then (1 : ℝ) else 0) delayMeasure ∧
        ∫ m : ℕ, (if n ≤ m then (1 : ℝ) else 0) ∂delayMeasure =
          ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := fun n ↦ by
    have hsum_all : Summable (fun m : ℕ ↦ delayPMF m * (if n ≤ m then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (delayPMF_nonneg m) (by split_ifs <;> norm_num))
        (fun m ↦ by split_ifs <;> simp [delayPMF_nonneg m]) (hasSum_delayPMF_tail 0).summable
    have hpair := integrable_of_delayMeasure_nonneg (fun m ↦ by split_ifs <;> norm_num) hsum_all
    refine ⟨hpair.1, hpair.2.trans ?_⟩
    have hsplit := hsum_all.sum_add_tsum_nat_add n
    have hzero : ∑ m ∈ Finset.range n, delayPMF m * (if n ≤ m then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [not_le.mpr (Finset.mem_range.mp hm)]
    rw [hzero, zero_add, show (fun k : ℕ ↦ delayPMF (k + n) * (if n ≤ k + n then (1 : ℝ) else 0)) =
        fun k : ℕ ↦ delayPMF (n + k) by ext k; simp [add_comm k n]] at hsplit
    rw [← hsplit, (hasSum_delayPMF_tail n).tsum_eq]
  have hDn_bdd : ∀ n m : ℕ,
      D_n n m ≤ (16 * β n ^ 2 + 1) * (n : ℝ) * ∑ k ∈ Finset.range n, α k ^ 2 := fun n m ↦ by
    have hsum_le : ∑ k ∈ Finset.Ico (n - τ_w n m 0) n, α k ^ 2 ≤ ∑ k ∈ Finset.range n, α k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ ↦ sq_nonneg _)
    dsimp only [D_n]
    rw [show 4 * (4 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * β n ^ 2 +
        (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 16 * β n ^ 2 + 1 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_right m n))
      (by positivity)) hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hDn_int : ∀ n : ℕ, Integrable (D_n n) delayMeasure := fun n ↦
    Integrable.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable)
      ((16 * β n ^ 2 + 1) * (n : ℝ) * ∑ k ∈ Finset.range n, α k ^ 2)
      (ae_of_all _ fun m ↦ by
        rw [Real.norm_of_nonneg (by dsimp only [D_n]; positivity)]; exact hDn_bdd n m)
  have hα0 : α 0 = 1 := by dsimp only [α]; rw [ProbabilityTheory.polyStepSize_apply]; norm_num
  have hDn_lower : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) ≤ ∫ m, D_n n m ∂delayMeasure := fun n hn ↦ by
    have hpt : ∀ m : ℕ, (n : ℝ) * (if n ≤ m then (1 : ℝ) else 0) ≤ D_n n m := fun m ↦ by
      by_cases hm : n ≤ m
      · have h0_mem : (0 : ℕ) ∈ Finset.Ico 0 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have hsum_ge : α 0 ^ 2 ≤ ∑ k ∈ Finset.Ico 0 n, α k ^ 2 :=
          Finset.single_le_sum (f := fun k ↦ α k ^ 2) (fun _ _ ↦ sq_nonneg _) h0_mem
        rw [hα0, one_pow] at hsum_ge
        simp only [hm, ↓reduceIte, mul_one, D_n, τ_w, Nat.min_eq_right hm, Nat.sub_self]
        calc (n : ℝ)
            ≤ (4 * (4 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * β n ^ 2 +
                (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) * (n : ℝ) * 1 := by
              nlinarith [sq_nonneg (β n), Nat.cast_nonneg (α := ℝ) n]
          _ ≤ (4 * (4 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * β n ^ 2 +
                (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) * (n : ℝ) *
                ∑ k ∈ Finset.Ico 0 n, α k ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      · simp only [hm, ↓reduceIte, mul_zero]; dsimp only [D_n]; positivity
    have hint_mono := integral_mono ((htail_int n).1.const_mul (n : ℝ)) (hDn_int n) hpt
    rwa [integral_const_mul, (htail_int n).2] at hint_mono
  refine ⟨f, gradf, A, A_adv, ℱ, α, β, lam, x, y, τ_w, 0, inferInstance,
    isSmoothCoerciveObjective_quadratic one_pos, isDictionaryBound_fullCoordDict_one 1,
    satisfiesDirectionalRobustness_fullCoord (by decide), rfl, rfl, rfl, hsched, hβ_small,
    memLp_delay_id_delayMeasure, hE_pos,
    fun n m _ ↦ ⟨Nat.min_le_right m n, Nat.min_le_left m n⟩, hproc, fun C_D hCD ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(8 / 25 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8 / 25)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually
    (gt_mem_nhds (inv_pos.mpr (mul_pos (mul_pos two_pos hCD) hE_pos))))
  let n : ℕ := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right N₀ 1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ge : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
  have hlow_rpow : (2 : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤ ∫ m, D_n n m ∂delayMeasure := by
    have hsplit_pow : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) =
        ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one ((n : ℝ) + 1)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : (2 : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
        (n : ℝ) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
      rw [← hsplit_pow]; nlinarith [Real.rpow_pos_of_pos hn_pos (-(5 / 2 : ℝ))]
    exact h1.trans (hDn_lower n hn1)
  have hαn_sq : α n ^ 2 = ((n : ℝ) + 1) ^ (-(8 / 25 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [α]
    rw [ProbabilityTheory.polyStepSize_apply, one_div, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_natCast (((n : ℝ) + 1) ^ (-(91 / 100 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos]
    congr 1; ring
  have hlt : C_D * (∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure) * ((n : ℝ) + 1) ^ (-(8 / 25 : ℝ)) <
      (2 : ℝ)⁻¹ := by
    have hCE_pos : 0 < 2 * C_D * ∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure :=
      mul_pos (mul_pos two_pos hCD) hE_pos
    have hmul := mul_lt_mul_of_pos_left (hN₀ n (le_max_left N₀ 1)) hCE_pos
    rw [mul_inv_cancel₀ hCE_pos.ne'] at hmul; linarith
  refine ⟨n, hn1, ?_⟩
  calc C_D * (∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure) * α n ^ 2
      = (C_D * (∫ m : ℕ, (m : ℝ) ^ 2 ∂delayMeasure) * ((n : ℝ) + 1) ^ (-(8 / 25 : ℝ))) *
          ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hαn_sq]; ring
    _ < (2 : ℝ)⁻¹ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hn_pos _)
    _ ≤ ∫ m, D_n n m ∂delayMeasure := hlow_rpow

end Papers.arxiv_2605_09337
