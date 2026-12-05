module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Probability.Process.Filtration
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total-Variation Transfer and Adaptive Bernoulli Bounds (`arXiv:2608.02920`, §§2.1 & 2.3)

This module proves Sections 2.1 and 2.3 of Amit Nir and David Peleg, *"Diameter-Free Distributed
Frequency Control for Graph Coloring in the CONGEST Model"* (`arXiv:2608.02920`), unconditionally
under standard Lean axioms:

* **Section 2.1 (`fact:event-comparison`, Eq. `eq:total-variation`)**: total-variation event
  maximization and event-probability transfer.
* **Section 2.3 (`fact:adaptive-bernoulli`, Eqs. `eq:adaptive-mgf` & `eq:adaptive-bernstein`)**:
  adaptive Bernoulli MGF and Bernstein–Chernoff concentration bounds, proved both for general
  measure-theoretic filtrations and for finite `seqProcess` executions.

Section 2.2 (Dobrushin interdependence and Paulin's self-bounding inequality) is proved in
`Papers.arxiv_2608_02920.Dobrushin`.

## Main definitions

* `Papers.arxiv_2608_02920.pmfExpect`: finite `PMF` expectation.

## Main results

* `Papers.arxiv_2608_02920.tvd_eq_sup_event`: Eq. `eq:total-variation`.
* `Papers.arxiv_2608_02920.event_comparison`: Fact 2.1 (`fact:event-comparison`).
* `Papers.arxiv_2608_02920.adaptive_bernoulli_mgf`,
  `Papers.arxiv_2608_02920.adaptive_bernoulli_bernstein`: Fact 2.3 (`fact:adaptive-bernoulli`).
* `Papers.arxiv_2608_02920.seqProcess_adaptive_bernoulli_mgf`,
  `Papers.arxiv_2608_02920.seqProcess_adaptive_bernoulli_bernstein`: finite `seqProcess` form
  of Fact 2.3.
-/

public section

namespace Papers.arxiv_2608_02920

open Finset Cslib.Probability Cslib.Probability.PMF MeasureTheory
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Finite PMF Expectation Helpers -/

/-- Expectation `E_P[f]` of a real-valued function `f` under a probability mass function `P` on
a finite space `Ω`. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, (P x).toReal * f x

/-- Finite-sum expansion of `pmfExpect`. -/
theorem pmfExpect_eq_sum {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) :
    pmfExpect P f = ∑ x : Ω, (P x).toReal * f x := by
  rw [pmfExpect]

/-- Expectation of a constant equals that constant. -/
theorem pmfExpect_const {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) :
    pmfExpect P (fun _ => c) = c := by
  rw [pmfExpect, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Expectation of a nonnegative function is nonnegative. -/
theorem pmfExpect_nonneg {Ω : Type*} [Fintype Ω] (P : PMF Ω) {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ pmfExpect P f :=
  Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Monotonicity of finite PMF expectation. -/
theorem pmfExpect_mono {Ω : Type*} [Fintype Ω] (P : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : pmfExpect P f ≤ pmfExpect P g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Additivity of finite PMF expectation. -/
theorem pmfExpect_add {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f g : Ω → ℝ) :
    pmfExpect P (fun x => f x + g x) = pmfExpect P f + pmfExpect P g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

/-- Scalar multiplication commutes with finite PMF expectation. -/
theorem pmfExpect_smul {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExpect P (fun x => c * f x) = c * pmfExpect P f := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expectation of a finite sum equals the sum of expectations. -/
theorem pmfExpect_sum {Ω ι : Type*} [Fintype Ω] (P : PMF Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    pmfExpect P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pmfExpect P (f i) := by
  simp only [pmfExpect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Markov's inequality for nonnegative real functions on a finite `PMF`. -/
theorem pmf_markov {Ω : Type*} [Fintype Ω] (P : PMF Ω) {f : Ω → ℝ} {a : ℝ}
    (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) :
    (P.toOuterMeasure {x | a ≤ f x}).toReal ≤ pmfExpect P f / a := by
  classical
  rw [le_div_iff₀ ha, toOuterMeasure_apply_toReal, Finset.sum_mul, pmfExpect]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : a ≤ f x
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hx ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hf x)

/-! ### Section 2.1: Total-Variation Distance and Event Comparison -/

/-- Total-variation distance equals `max_{E ⊆ Ω} |ν(E) - ν'(E)|` (Eq. `eq:total-variation`). -/
theorem tvd_eq_sup_event {Ω : Type*} [Fintype Ω] (ν ν' : PMF Ω) :
    dist ν ν' =
      Finset.univ.sup' Finset.univ_nonempty fun E : Finset Ω =>
        |(ν.toOuterMeasure (E : Set Ω)).toReal - (ν'.toOuterMeasure (E : Set Ω)).toReal| := by
  classical
  apply le_antisymm
  · set E : Finset Ω := Finset.univ.filter fun ω => (ν' ω).toReal < (ν ω).toReal
    have hE : dist ν ν' =
        (ν.toOuterMeasure (E : Set Ω)).toReal - (ν'.toOuterMeasure (E : Set Ω)).toReal := by
      rw [dist_eq_sum_filter_lt, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : (ν' ω).toReal < (ν ω).toReal <;> simp [E, hω]
    calc dist ν ν'
        ≤ |(ν.toOuterMeasure (E : Set Ω)).toReal - (ν'.toOuterMeasure (E : Set Ω)).toReal| := by
          rw [hE]; exact le_abs_self _
      _ ≤ _ := Finset.le_sup' (f := fun S : Finset Ω =>
          |(ν.toOuterMeasure (S : Set Ω)).toReal - (ν'.toOuterMeasure (S : Set Ω)).toReal|)
          (Finset.mem_univ E)
  · refine Finset.sup'_le _ _ fun E _ => ?_
    exact abs_toOuterMeasure_toReal_sub_le_dist ν ν' (E : Set Ω)

/-- **Fact 2.1 (`fact:event-comparison`)**: If an event `E` satisfies `P_{ν'}[E] ≥ 1 - β`, then
`P_ν[E] ≥ 1 - β - TVD(ν, ν')`. -/
theorem event_comparison {Ω : Type*} [Fintype Ω] (ν ν' : PMF Ω) (E : Set Ω) {β : ℝ}
    (hE : 1 - β ≤ (ν'.toOuterMeasure E).toReal) :
    1 - β - dist ν ν' ≤ (ν.toOuterMeasure E).toReal := by
  have h := abs_le.mp (abs_toOuterMeasure_toReal_sub_le_dist ν ν' E)
  linarith

/-! ### Section 2.3: Adaptive Bernoulli Sums -/

/-- Elementary Bernstein inequality: for all `u ≥ 0`,
`u² / (2 * (1 + u / 3)) ≤ (1 + u) * log (1 + u) - u`. -/
private theorem bernstein_h_ge {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ (1 + u) * Real.log (1 + u) - u := by
  let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - 3 * x ^ 2 / (6 + 2 * x)
  let f' : ℝ → ℝ := fun x => Real.log (1 + x) - (36 * x + 6 * x ^ 2) / (6 + 2 * x) ^ 2
  have hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f' (x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3)) x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 1 + x ≠ 0 := by linarith
    have h6x : 6 + 2 * x ≠ 0 := by linarith
    have h3x : 3 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      exact hlin.log h1x
    have hdnum : HasDerivAt (fun t : ℝ => 36 * t + 6 * t ^ 2) (36 + 12 * x) x := by
      have ha : HasDerivAt (fun t : ℝ => 36 * t) 36 x := by
        simpa using (hasDerivAt_id x).const_mul (36 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => 6 * t ^ 2) (12 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (6 : ℝ) using 1; ring
      exact ha.fun_add hb
    have hdden : HasDerivAt (fun t : ℝ => (6 + 2 * t) ^ 2) (4 * (6 + 2 * x)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 6 + 2 * t) 2 x := by
        simpa using (hasDerivAt_const x (6 : ℝ)).fun_add ((hasDerivAt_id x).const_mul (2 : ℝ))
      convert hlin.pow 2 using 1; ring
    have hdq := hdnum.fun_div hdden (pow_ne_zero 2 h6x)
    have hsub := hd1.fun_sub hdq
    have hval : 1 / (1 + x) - ((36 + 12 * x) * (6 + 2 * x) ^ 2 -
        (36 * x + 6 * x ^ 2) * (4 * (6 + 2 * x))) / ((6 + 2 * x) ^ 2) ^ 2 =
        x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3) := by
      have h62 : 6 + 2 * x = 2 * (3 + x) := by ring
      rw [h62]
      field_simp; ring
    rwa [hval] at hsub
  have hf'_mono : MonotoneOn f' (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have hlin1 : ContinuousOn (fun x : ℝ => 1 + x) (Set.Ici 0) :=
        continuousOn_const.fun_add continuousOn_id
      have hlin6 : ContinuousOn (fun x : ℝ => 6 + 2 * x) (Set.Ici 0) :=
        continuousOn_const.fun_add (continuousOn_const.fun_mul continuousOn_id)
      have h1 : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Set.Ici 0) :=
        hlin1.log (fun x hx => by linarith [Set.mem_Ici.mp hx])
      have hnum : ContinuousOn (fun x : ℝ => 36 * x + 6 * x ^ 2) (Set.Ici 0) :=
        (continuousOn_const.fun_mul continuousOn_id).fun_add
          (continuousOn_const.fun_mul (continuousOn_pow 2))
      have h2 : ContinuousOn (fun x : ℝ => (36 * x + 6 * x ^ 2) / (6 + 2 * x) ^ 2) (Set.Ici 0) :=
        ContinuousOn.div hnum (hlin6.pow 2)
          (fun x hx => pow_ne_zero 2 (by linarith [Set.mem_Ici.mp hx]))
      exact h1.fun_sub h2
    · rw [interior_Ici]
      exact fun x hx => (hf'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hf'_deriv x hx).deriv]
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      positivity
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 1 + x ≠ 0 := by linarith
    have h6x : 6 + 2 * x ≠ 0 := by linarith
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := ha.log h1x
    have hd1 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := ha.fun_mul hb
    have hda : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1; ring
    have hdb : HasDerivAt (fun t : ℝ => 6 + 2 * t) 2 x := by
      simpa using (hasDerivAt_const x (6 : ℝ)).fun_add ((hasDerivAt_id x).const_mul (2 : ℝ))
    have hdq := hda.fun_div hdb h6x
    have hsub := (hd1.fun_sub (hasDerivAt_id x)).fun_sub hdq
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 -
        (6 * x * (6 + 2 * x) - 3 * x ^ 2 * 2) / (6 + 2 * x) ^ 2 = f' x := by
      dsimp only [f']
      field_simp; ring
    rwa [hval] at hsub
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have hlin1 : ContinuousOn (fun x : ℝ => 1 + x) (Set.Ici 0) :=
        continuousOn_const.fun_add continuousOn_id
      have hlin6 : ContinuousOn (fun x : ℝ => 6 + 2 * x) (Set.Ici 0) :=
        continuousOn_const.fun_add (continuousOn_const.fun_mul continuousOn_id)
      have h1 : ContinuousOn (fun x : ℝ => (1 + x) * Real.log (1 + x) - x) (Set.Ici 0) :=
        (hlin1.fun_mul (hlin1.log (fun x hx => by linarith [Set.mem_Ici.mp hx]))).fun_sub
          continuousOn_id
      have h2 : ContinuousOn (fun x : ℝ => 3 * x ^ 2 / (6 + 2 * x)) (Set.Ici 0) :=
        ContinuousOn.div (continuousOn_const.fun_mul (continuousOn_pow 2)) hlin6
          (fun x hx => by linarith [Set.mem_Ici.mp hx])
      exact h1.fun_sub h2
    · rw [interior_Ici]
      exact fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hf_deriv x hx).deriv]
      have hf'0 : f' 0 = 0 := by simp [f']
      linarith [hf'_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx.le hx.le]
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  dsimp only [f] at hle hf0
  have hrew : u ^ 2 / (2 * (1 + u / 3)) = 3 * u ^ 2 / (6 + 2 * u) := by
    have h6u : 6 + 2 * u ≠ 0 := by linarith
    have h1u : 1 + u / 3 ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- Core optimization step converting the Poisson-type MGF bound `exp((e^ϑ - 1) μ)` into the
Bernstein–Chernoff tail `exp(-x)` at threshold `μ + √(2 μ x) + (2 / 3) x`. -/
private theorem bernstein_opt_exponent {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) :
    let t := Real.sqrt (2 * μ * x) + 2 * x / 3
    let ϑ := Real.log (1 + t / μ)
    0 ≤ ϑ ∧ (Real.exp ϑ - 1) * μ - ϑ * (μ + t) ≤ -x := by
  intro t ϑ
  have ht0 : 0 ≤ t := by positivity
  have h1 : 1 ≤ 1 + t / μ := by
    have : 0 ≤ t / μ := by positivity
    linarith
  have hϑ0 : 0 ≤ ϑ := Real.log_nonneg h1
  refine ⟨hϑ0, ?_⟩
  have hexp : Real.exp ϑ = 1 + t / μ := Real.exp_log (by linarith)
  have hrew : (Real.exp ϑ - 1) * μ - ϑ * (μ + t) =
      -μ * ((1 + t / μ) * Real.log (1 + t / μ) - t / μ) := by
    rw [hexp]
    have hμne : μ ≠ 0 := hμ.ne'
    dsimp only [ϑ]; field_simp; ring
  rw [hrew]
  have hh := bernstein_h_ge (u := t / μ) (by positivity)
  have hquad : x ≤ t ^ 2 / (2 * (μ + t / 3)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : t ^ 2 = 2 * μ * x + 4 / 3 * x * Real.sqrt (2 * μ * x) + 4 / 9 * x ^ 2 := by
      dsimp only [t]
      have hr : Real.sqrt (2 * μ * x) ^ 2 = 2 * μ * x := Real.sq_sqrt (by positivity)
      nlinarith
    have hrhs : x * (2 * (μ + t / 3)) =
        2 * μ * x + 2 / 3 * x * Real.sqrt (2 * μ * x) + 4 / 9 * x ^ 2 := by
      dsimp only [t]; ring
    have hnn : 0 ≤ x * Real.sqrt (2 * μ * x) := by positivity
    linarith
  have hscale : μ * ((t / μ) ^ 2 / (2 * (1 + (t / μ) / 3))) = t ^ 2 / (2 * (μ + t / 3)) := by
    have hμne : μ ≠ 0 := hμ.ne'
    have hden1 : 1 + t / μ / 3 ≠ 0 := by positivity
    have hden2 : μ + t / 3 ≠ 0 := by positivity
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh hμ.le]

/-- **Fact 2.3, MGF bound (`fact:adaptive-bernoulli`, Eq. `eq:adaptive-mgf`)**: For adapted
`{0, 1}`-valued random variables `Y_0, …, Y_{N-1}` with `P[Y_j = 1 | ℱ_j] ≤ q_j` a.s. and
`μ = ∑_{j < N} q_j`, every `ϑ ≥ 0` satisfies `E[exp(ϑ ∑ Y_j)] ≤ exp((e^ϑ - 1) μ)`. -/
theorem adaptive_bernoulli_mgf {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (N : ℕ) (Y : ℕ → Ω → ℝ) (q : ℕ → ℝ)
    (hY_meas : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hY_bin : ∀ j < N, ∀ ω, Y j ω = 0 ∨ Y j ω = 1)
    (hcond : ∀ j < N, P[Y j | ℱ j] ≤ᵐ[P] fun _ => q j)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    ∫ ω, Real.exp (ϑ * ∑ j ∈ Finset.range N, Y j ω) ∂P ≤
      Real.exp ((Real.exp ϑ - 1) * ∑ j ∈ Finset.range N, q j) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hY_meas' : ∀ j < k, StronglyMeasurable[ℱ (j + 1)] (Y j) :=
      fun j hj => hY_meas j (Nat.lt_succ_of_lt hj)
    have hY_bin' : ∀ j < k, ∀ ω, Y j ω = 0 ∨ Y j ω = 1 :=
      fun j hj => hY_bin j (Nat.lt_succ_of_lt hj)
    have hcond' : ∀ j < k, P[Y j | ℱ j] ≤ᵐ[P] fun _ => q j :=
      fun j hj => hcond j (Nat.lt_succ_of_lt hj)
    let S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range k, Y j ω
    have hS_meas : StronglyMeasurable[ℱ k] S :=
      Finset.stronglyMeasurable_fun_sum (Finset.range k) fun j hj =>
        (hY_meas' j (Finset.mem_range.mp hj)).mono (ℱ.mono (Finset.mem_range.mp hj))
    have hExpS_meas : StronglyMeasurable[ℱ k] (fun ω => Real.exp (ϑ * S ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul ϑ)
    have hS_bdd : ∀ ω, 0 ≤ S ω ∧ S ω ≤ (k : ℝ) := fun ω =>
      ⟨Finset.sum_nonneg fun j hj => by
          rcases hY_bin' j (Finset.mem_range.mp hj) ω with h0 | h1 <;> linarith,
        (Finset.sum_le_sum fun j hj => show Y j ω ≤ 1 by
          rcases hY_bin' j (Finset.mem_range.mp hj) ω with h0 | h1 <;> linarith).trans
          (by simp)⟩
    have hYk_meas : StronglyMeasurable[m0] (Y k) :=
      (hY_meas k (Nat.lt_succ_self k)).mono (ℱ.le (k + 1))
    have hYk_int : Integrable (Y k) P :=
      Integrable.of_bound hYk_meas.aestronglyMeasurable 1 (ae_of_all P fun ω => by
        rcases hY_bin k (Nat.lt_succ_self k) ω with h0 | h1
        · simp [h0]
        · simp [h1])
    have hExpS_int : Integrable (fun ω => Real.exp (ϑ * S ω)) P :=
      Integrable.of_bound (hExpS_meas.mono (ℱ.le k)).aestronglyMeasurable
        (Real.exp (ϑ * k)) (ae_of_all P fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS_bdd ω).2 hϑ))
    have hExpY_eq : ∀ ω, Real.exp (ϑ * Y k ω) = 1 + (Real.exp ϑ - 1) * Y k ω := fun ω => by
      rcases hY_bin k (Nat.lt_succ_self k) ω with h0 | h1
      · simp [h0]
      · simp [h1]
    have hExpY_int : Integrable (fun ω => Real.exp (ϑ * Y k ω)) P := by
      simp_rw [hExpY_eq]; exact (integrable_const 1).add (hYk_int.const_mul _)
    have hprod_int : Integrable (fun ω => Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω)) P := by
      have hm : StronglyMeasurable[m0] (fun ω => Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω)) :=
        (hExpS_meas.mono (ℱ.le k)).mul
          (Real.continuous_exp.comp_stronglyMeasurable (hYk_meas.const_mul ϑ))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (Real.exp (ϑ * k) * Real.exp ϑ) (ae_of_all P fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have hYk1 : Y k ω ≤ 1 := by rcases hY_bin k (Nat.lt_succ_self k) ω with h0 | h1 <;> linarith
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS_bdd ω).2 hϑ))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    have hcond_expY : P[fun ω => Real.exp (ϑ * Y k ω) | ℱ k] ≤ᵐ[P]
        fun _ => 1 + (Real.exp ϑ - 1) * q k := by
      have h1 : P[fun ω => Real.exp (ϑ * Y k ω) | ℱ k] =ᵐ[P]
          P[fun ω => (1 : ℝ) + (Real.exp ϑ - 1) * Y k ω | ℱ k] :=
        condExp_congr_ae (ae_of_all P hExpY_eq)
      have h2 : P[fun ω => (1 : ℝ) + (Real.exp ϑ - 1) * Y k ω | ℱ k] =ᵐ[P]
          (fun _ => (1 : ℝ)) + (Real.exp ϑ - 1) • P[Y k | ℱ k] := by
        have hadd := condExp_add (integrable_const (1 : ℝ)) (hYk_int.smul (Real.exp ϑ - 1)) (ℱ k)
        have hconst := condExp_const (m := ℱ k) (μ := P) (ℱ.le k) (1 : ℝ)
        have hsmul := condExp_smul (μ := P) (Real.exp ϑ - 1) (Y k) (ℱ k)
        filter_upwards [hadd, hsmul] with ω hω1 hω2
        change P[(fun _ => (1 : ℝ)) + (Real.exp ϑ - 1) • Y k | ℱ k] ω =
          1 + (Real.exp ϑ - 1) * P[Y k | ℱ k] ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hω1 hω2
        rw [hω1, hconst]
        exact congrArg (1 + ·) hω2
      have hc0 : 0 ≤ Real.exp ϑ - 1 := by linarith [Real.one_le_exp hϑ]
      filter_upwards [h1, h2, hcond k (Nat.lt_succ_self k)] with ω hω1 hω2 hω3
      rw [hω1, hω2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hω3 hc0]
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := ℱ k)
      hExpS_meas hprod_int hExpY_int
    have hstep_ae : P[fun ω => Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω) | ℱ k] ≤ᵐ[P]
        fun ω => Real.exp (ϑ * S ω) * Real.exp ((Real.exp ϑ - 1) * q k) := by
      filter_upwards [hpull, hcond_expY] with ω hω1 hω2
      have h1 : P[fun ω => Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω) | ℱ k] ω =
          Real.exp (ϑ * S ω) * P[fun ω => Real.exp (ϑ * Y k ω) | ℱ k] ω := hω1
      rw [h1]
      have h2 : 1 + (Real.exp ϑ - 1) * q k ≤ Real.exp ((Real.exp ϑ - 1) * q k) := by
        linarith [Real.add_one_le_exp ((Real.exp ϑ - 1) * q k)]
      exact mul_le_mul_of_nonneg_left (hω2.trans h2) (Real.exp_pos _).le
    have hsplit : ∀ ω, Real.exp (ϑ * ∑ j ∈ Finset.range (k + 1), Y j ω) =
        Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω) := fun ω => by
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    simp_rw [hsplit]
    calc ∫ ω, Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω) ∂P
        = ∫ ω, P[fun ω => Real.exp (ϑ * S ω) * Real.exp (ϑ * Y k ω) | ℱ k] ω ∂P :=
          (integral_condExp (ℱ.le k)).symm
      _ ≤ ∫ ω, Real.exp (ϑ * S ω) * Real.exp ((Real.exp ϑ - 1) * q k) ∂P :=
          integral_mono_ae integrable_condExp (hExpS_int.mul_const _) hstep_ae
      _ = (∫ ω, Real.exp (ϑ * S ω) ∂P) * Real.exp ((Real.exp ϑ - 1) * q k) :=
          integral_mul_const _ _
      _ ≤ Real.exp ((Real.exp ϑ - 1) * ∑ j ∈ Finset.range k, q j) *
            Real.exp ((Real.exp ϑ - 1) * q k) :=
          mul_le_mul_of_nonneg_right (ih hY_meas' hY_bin' hcond') (Real.exp_pos _).le
      _ = Real.exp ((Real.exp ϑ - 1) * ∑ j ∈ Finset.range (k + 1), q j) := by
          rw [← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- **Fact 2.3, Bernstein–Chernoff tail (`fact:adaptive-bernoulli`, Eq. `eq:adaptive-bernstein`)**:
Under the hypotheses of `adaptive_bernoulli_mgf`, with `0 ≤ q j`, for every `x ≥ 0`,
`P[∑ Y_j > μ + √(2 μ x) + 2 x / 3] ≤ exp(-x)`. -/
theorem adaptive_bernoulli_bernstein {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (N : ℕ) (Y : ℕ → Ω → ℝ) (q : ℕ → ℝ)
    (hY_meas : ∀ j < N, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hY_bin : ∀ j < N, ∀ ω, Y j ω = 0 ∨ Y j ω = 1)
    (hq : ∀ j < N, 0 ≤ q j)
    (hcond : ∀ j < N, P[Y j | ℱ j] ≤ᵐ[P] fun _ => q j)
    {x : ℝ} (hx : 0 ≤ x) :
    let μ := ∑ j ∈ Finset.range N, q j
    P.real {ω | μ + Real.sqrt (2 * μ * x) + 2 * x / 3 < ∑ j ∈ Finset.range N, Y j ω} ≤
      Real.exp (-x) := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun j hj => hq j (Finset.mem_range.mp hj)
  rcases eq_or_lt_of_le hμ0 with hμzero | hμpos
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp only [neg_zero, Real.exp_zero]
      exact measureReal_le_one
    · have hq0 : ∀ j < N, q j = 0 := by
        intro j hj
        by_contra hne
        have hpos : 0 < q j := lt_of_le_of_ne (hq j hj) (Ne.symm hne)
        have hle : q j ≤ μ := Finset.single_le_sum (f := q)
          (fun i hi => hq i (Finset.mem_range.mp hi)) (Finset.mem_range.mpr hj)
        linarith
      have hY0 : ∀ j < N, Y j =ᵐ[P] 0 := by
        intro j hj
        have hmeas : StronglyMeasurable[m0] (Y j) := (hY_meas j hj).mono (ℱ.le (j + 1))
        have hint : Integrable (Y j) P :=
          Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all P fun ω => by
            rcases hY_bin j hj ω with h0 | h1
            · simp [h0]
            · simp [h1])
        have hnn : 0 ≤ᵐ[P] Y j := ae_of_all P fun ω => by
          change (0 : ℝ) ≤ Y j ω
          rcases hY_bin j hj ω with h0 | h1 <;> linarith
        have hint0 : ∫ ω, Y j ω ∂P ≤ 0 := by
          calc ∫ ω, Y j ω ∂P = ∫ ω, P[Y j | ℱ j] ω ∂P := (integral_condExp (ℱ.le j)).symm
            _ ≤ ∫ _ω, (0 : ℝ) ∂P := integral_mono_ae integrable_condExp (integrable_const 0)
                (by simpa [hq0 j hj] using hcond j hj)
            _ = 0 := by simp
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
          (le_antisymm hint0 (integral_nonneg_of_ae hnn))
      have hsum0 : (fun ω => ∑ j ∈ Finset.range N, Y j ω) =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.range N : Set ℕ), Y j ω = 0 :=
          (ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
            fun j hj => hY0 j (Finset.mem_range.mp hj)
        filter_upwards [hall] with ω hω
        simp [Finset.sum_eq_zero fun j hj => hω j hj]
      have hnull : P {ω | μ + Real.sqrt (2 * μ * x) + 2 * x / 3 <
          ∑ j ∈ Finset.range N, Y j ω} = 0 := by
        refine measure_mono_null (t := {ω | ∑ j ∈ Finset.range N, Y j ω ≠ 0}) ?_ hsum0
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hpos : 0 < μ + Real.sqrt (2 * μ * x) + 2 * x / 3 := by positivity
        linarith
      rw [Measure.real, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · obtain ⟨hϑ0, hexp_opt⟩ := bernstein_opt_exponent hμpos hx
    set t := Real.sqrt (2 * μ * x) + 2 * x / 3
    set ϑ := Real.log (1 + t / μ)
    set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N, Y j ω
    have hS_meas : StronglyMeasurable[m0] S :=
      Finset.stronglyMeasurable_fun_sum (Finset.range N) fun j hj =>
        (hY_meas j (Finset.mem_range.mp hj)).mono (ℱ.le (j + 1))
    have hExpS_int : Integrable (fun ω => Real.exp (ϑ * S ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul ϑ)).aestronglyMeasurable
        (Real.exp (ϑ * N)) (ae_of_all P fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hϑ0)
          exact (Finset.sum_le_sum fun j hj => show Y j ω ≤ 1 by
            rcases hY_bin j (Finset.mem_range.mp hj) ω with h0 | h1 <;> linarith).trans
            (by simp))
    have hsub : {ω | μ + t < S ω} ⊆ {ω | Real.exp (ϑ * (μ + t)) ≤ Real.exp (ϑ * S ω)} :=
      fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hϑ0)
    have hmarkov : Real.exp (ϑ * (μ + t)) *
        P.real {ω | Real.exp (ϑ * (μ + t)) ≤ Real.exp (ϑ * S ω)} ≤
        ∫ ω, Real.exp (ϑ * S ω) ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ => (Real.exp_pos _).le) hExpS_int _
    have hmono : P.real {ω | μ + t < S ω} ≤
        P.real {ω | Real.exp (ϑ * (μ + t)) ≤ Real.exp (ϑ * S ω)} :=
      measureReal_mono hsub
    have hmgf := adaptive_bernoulli_mgf ℱ N Y q hY_meas hY_bin hcond hϑ0
    have hle : P.real {ω | μ + t < S ω} ≤
        Real.exp ((Real.exp ϑ - 1) * μ) / Real.exp (ϑ * (μ + t)) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
    have hgoal : P.real {ω | μ + t < S ω} ≤ Real.exp (-x) :=
      hle.trans (by rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr hexp_opt)
    simpa [t, S, add_assoc] using hgoal

/-- Indicator count of adapted events `E` along a length-`N` trajectory `h : Fin N → α`. -/
noncomputable def seqEventCount {α : Type*} (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (N : ℕ) (h : Fin N → α) : ℝ :=
  ∑ t : Fin N,
    (E t.1 (fun j : Fin t.1 => h (Fin.castLT j (lt_trans j.isLt t.isLt)))).indicator
      (fun _ => (1 : ℝ)) (h t)

/-- Finite-sum expansion of `seqEventCount`. -/
theorem seqEventCount_eq_sum {α : Type*} (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (N : ℕ) (h : Fin N → α) :
    seqEventCount E N h =
      ∑ t : Fin N,
        (E t.1 (fun j : Fin t.1 => h (Fin.castLT j (lt_trans j.isLt t.isLt)))).indicator
          (fun _ => (1 : ℝ)) (h t) := by
  rw [seqEventCount]

/-- Finite `seqProcess` MGF form of Fact 2.3 (`fact:adaptive-bernoulli`). -/
theorem seqProcess_adaptive_bernoulli_mgf {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (q : ℕ → ℝ) (N : ℕ)
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal ≤ q t)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    pmfExpect (seqProcess step N) (fun h => Real.exp (ϑ * seqEventCount E N h)) ≤
      Real.exp ((Real.exp ϑ - 1) * ∑ t ∈ Finset.range N, q t) := by
  classical
  induction N with
  | zero => simp [seqEventCount, pmfExpect_const]
  | succ k ih =>
    have hsnoc : ∀ (h : Fin k → α) (a : α),
        seqEventCount E (k + 1) (Fin.snoc (α := fun _ => α) h a) =
          seqEventCount E k h + (E k h).indicator (fun _ => (1 : ℝ)) a := by
      intro h a
      simp only [seqEventCount, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hcast : Fin.snoc (α := fun _ => α) h a (Fin.castSucc t) = h t := by simp
        have hpref : (fun j : Fin t.1 =>
            Fin.snoc (α := fun _ => α) h a
              (Fin.castLT j (lt_trans j.isLt (Fin.castSucc t).isLt))) =
            (fun j : Fin t.1 => h (Fin.castLT j (lt_trans j.isLt t.isLt))) := by
          funext j
          have : (Fin.castLT j (lt_trans j.isLt (Fin.castSucc t).isLt)) =
              Fin.castSucc (Fin.castLT j (lt_trans j.isLt t.isLt)) := rfl
          rw [this]; simp
        simp only [Fin.val_castSucc, hcast, hpref]
      · simp only [Fin.val_last, Fin.snoc_last]
        have hpref : (fun j : Fin k =>
            Fin.snoc (α := fun _ => α) h a
              (Fin.castLT j (lt_trans j.isLt (Fin.is_lt (Fin.last k))))) = h := by
          funext j
          have : (Fin.castLT j (lt_trans j.isLt (Fin.is_lt (Fin.last k)))) = Fin.castSucc j := rfl
          rw [this]; simp
        simp only [hpref]
    have hstep_sum : pmfExpect (seqProcess step (k + 1))
          (fun h => Real.exp (ϑ * seqEventCount E (k + 1) h)) =
        ∑ h : Fin k → α, (seqProcess step k h).toReal *
          ∑ a : α, (step k h a).toReal *
            Real.exp (ϑ * seqEventCount E (k + 1) (Fin.snoc h a)) := by
      have htsum := tsum_toReal_seqProcess_step step k
        (g := fun h => Real.exp (ϑ * seqEventCount E (k + 1) h))
        (C := Real.exp (ϑ * (k + 1))) fun h => by
          rw [abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hϑ)
          have hle : seqEventCount E (k + 1) h ≤ ∑ _t : Fin (k + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => Set.indicator_apply_le' (fun _ => le_rfl)
              (fun _ => zero_le_one)
          simpa using hle
      simpa only [pmfExpect, tsum_fintype] using htsum
    rw [hstep_sum]
    have hinner : ∀ h : Fin k → α, h ∈ (seqProcess step k).support →
        ∑ a : α, (step k h a).toReal * Real.exp (ϑ * seqEventCount E (k + 1) (Fin.snoc h a)) ≤
          Real.exp (ϑ * seqEventCount E k h) * Real.exp ((Real.exp ϑ - 1) * q k) := by
      intro h hh
      have hrew : ∀ a : α, Real.exp (ϑ * seqEventCount E (k + 1) (Fin.snoc h a)) =
          Real.exp (ϑ * seqEventCount E k h) *
            (1 + (Real.exp ϑ - 1) * (E k h).indicator (fun _ => (1 : ℝ)) a) := by
        intro a
        rw [hsnoc, mul_add, Real.exp_add]
        congr 1
        by_cases ha : a ∈ E k h <;> simp [Set.indicator, ha]
      simp_rw [hrew]
      have hpull : ∑ a : α, (step k h a).toReal *
          (Real.exp (ϑ * seqEventCount E k h) *
            (1 + (Real.exp ϑ - 1) * (E k h).indicator (fun _ => (1 : ℝ)) a)) =
          Real.exp (ϑ * seqEventCount E k h) *
            (1 + (Real.exp ϑ - 1) * ((step k h).toOuterMeasure (E k h)).toReal) := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        have h1 : ∑ a : α, (step k h a).toReal * (1 + (Real.exp ϑ - 1) *
            (E k h).indicator (fun _ => (1 : ℝ)) a) =
            1 + (Real.exp ϑ - 1) * ∑ a : α, (step k h a).toReal *
              if a ∈ E k h then (1 : ℝ) else 0 := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_toReal, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ E k h
          · simp [Set.indicator, ha]; ring
          · simp [Set.indicator, ha]
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hc0 : 0 ≤ Real.exp ϑ - 1 := by linarith [Real.one_le_exp hϑ]
      have hqle := hcond k (Nat.lt_succ_self k) h hh
      calc 1 + (Real.exp ϑ - 1) * ((step k h).toOuterMeasure (E k h)).toReal
          ≤ 1 + (Real.exp ϑ - 1) * q k := by linarith [mul_le_mul_of_nonneg_left hqle hc0]
        _ ≤ Real.exp ((Real.exp ϑ - 1) * q k) := by
            linarith [Real.add_one_le_exp ((Real.exp ϑ - 1) * q k)]
    calc ∑ h : Fin k → α, (seqProcess step k h).toReal *
            ∑ a : α, (step k h a).toReal *
              Real.exp (ϑ * seqEventCount E (k + 1) (Fin.snoc h a))
        ≤ ∑ h : Fin k → α, (seqProcess step k h).toReal *
            (Real.exp (ϑ * seqEventCount E k h) * Real.exp ((Real.exp ϑ - 1) * q k)) := by
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hh : h ∈ (seqProcess step k).support
          · exact mul_le_mul_of_nonneg_left (hinner h hh) ENNReal.toReal_nonneg
          · rw [PMF.mem_support_iff, not_not] at hh; simp [hh]
      _ = pmfExpect (seqProcess step k) (fun h => Real.exp (ϑ * seqEventCount E k h)) *
            Real.exp ((Real.exp ϑ - 1) * q k) := by
          rw [pmfExpect, Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ => by ring
      _ ≤ Real.exp ((Real.exp ϑ - 1) * ∑ t ∈ Finset.range k, q t) *
            Real.exp ((Real.exp ϑ - 1) * q k) :=
          mul_le_mul_of_nonneg_right
            (ih (fun t ht => hcond t (Nat.lt_succ_of_lt ht))) (Real.exp_pos _).le
      _ = Real.exp ((Real.exp ϑ - 1) * ∑ t ∈ Finset.range (k + 1), q t) := by
          rw [← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- Finite `seqProcess` Bernstein–Chernoff form of Fact 2.3 (`fact:adaptive-bernoulli`). -/
theorem seqProcess_adaptive_bernoulli_bernstein {α : Type*} [Finite α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (q : ℕ → ℝ) (N : ℕ)
    (hq : ∀ t < N, 0 ≤ q t)
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal ≤ q t)
    {x : ℝ} (hx : 0 ≤ x) :
    let μ := ∑ t ∈ Finset.range N, q t
    ((seqProcess step N).toOuterMeasure
      {h | μ + Real.sqrt (2 * μ * x) + 2 * x / 3 < seqEventCount E N h}).toReal ≤
      Real.exp (-x) := by
  classical
  let _ := Fintype.ofFinite α
  intro μ
  have hS_nn : ∀ h : Fin N → α, 0 ≤ seqEventCount E N h := fun h =>
    Finset.sum_nonneg fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun t ht => hq t (Finset.mem_range.mp ht)
  rcases eq_or_lt_of_le hμ0 with hμzero | hμpos
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp only [neg_zero, Real.exp_zero]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)
    · have hmgf : pmfExpect (seqProcess step N)
          (fun h => Real.exp (1 * seqEventCount E N h)) ≤ Real.exp ((Real.exp 1 - 1) * μ) :=
        seqProcess_adaptive_bernoulli_mgf step E q N hcond (ϑ := 1) zero_le_one
      rw [← hμzero, mul_zero, Real.exp_zero] at hmgf
      have hS0 : ∀ h ∈ (seqProcess step N).support, seqEventCount E N h = 0 := by
        intro h hh
        by_contra hne
        have hSpos : 0 < seqEventCount E N h := lt_of_le_of_ne (hS_nn h) (Ne.symm hne)
        have hgt1 : 1 < Real.exp (1 * seqEventCount E N h) := by
          rw [one_mul]; exact Real.one_lt_exp_iff.mpr hSpos
        have hsum_gt : 1 < pmfExpect (seqProcess step N)
            (fun h' => Real.exp (1 * seqEventCount E N h')) := by
          calc (1 : ℝ) = pmfExpect (seqProcess step N) (fun _ => 1) :=
                (pmfExpect_const (seqProcess step N) 1).symm
            _ < pmfExpect (seqProcess step N) (fun h' => Real.exp (1 * seqEventCount E N h')) := by
                refine Finset.sum_lt_sum (fun h' _ => ?_) ⟨h, Finset.mem_univ h, ?_⟩
                · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  exact Real.one_le_exp (mul_nonneg zero_le_one (hS_nn h'))
                · exact mul_lt_mul_of_pos_left hgt1 (ENNReal.toReal_pos hh (PMF.apply_ne_top _ h))
        linarith
      have hprob0 : ((seqProcess step N).toOuterMeasure
          {h | μ + Real.sqrt (2 * μ * x) + 2 * x / 3 < seqEventCount E N h}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun h _ => ?_
        by_cases hh : h ∈ (seqProcess step N).support
        · rw [ite_eq_right (by simp only [Set.mem_ofPred_eq, hS0 h hh, not_lt]; positivity)]
        · rw [PMF.mem_support_iff, not_not] at hh; simp [hh]
      rw [hprob0]
      exact (Real.exp_pos _).le
  · obtain ⟨hϑ0, hexp_opt⟩ := bernstein_opt_exponent hμpos hx
    set t := Real.sqrt (2 * μ * x) + 2 * x / 3
    set ϑ := Real.log (1 + t / μ)
    have hsub : {h | μ + t < seqEventCount E N h} ⊆
        {h | Real.exp (ϑ * (μ + t)) ≤ Real.exp (ϑ * seqEventCount E N h)} :=
      fun h hh => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hh) hϑ0)
    have hmgf := seqProcess_adaptive_bernoulli_mgf step E q N hcond hϑ0
    calc ((seqProcess step N).toOuterMeasure
            {h | μ + Real.sqrt (2 * μ * x) + 2 * x / 3 < seqEventCount E N h}).toReal
        = ((seqProcess step N).toOuterMeasure {h | μ + t < seqEventCount E N h}).toReal := by
          simp only [t, add_assoc]
      _ ≤ ((seqProcess step N).toOuterMeasure
            {h | Real.exp (ϑ * (μ + t)) ≤ Real.exp (ϑ * seqEventCount E N h)}).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            ((seqProcess step N).toOuterMeasure.mono hsub)
      _ ≤ pmfExpect (seqProcess step N) (fun h => Real.exp (ϑ * seqEventCount E N h)) /
            Real.exp (ϑ * (μ + t)) :=
          pmf_markov (seqProcess step N) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)
      _ ≤ Real.exp ((Real.exp ϑ - 1) * μ) / Real.exp (ϑ * (μ + t)) :=
          div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = Real.exp ((Real.exp ϑ - 1) * μ - ϑ * (μ + t)) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr hexp_opt

end Papers.arxiv_2608_02920
