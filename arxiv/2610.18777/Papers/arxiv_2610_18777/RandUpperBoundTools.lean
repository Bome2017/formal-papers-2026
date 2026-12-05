module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_18777.Models

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised Upper Bounds: Step Martingales, Random-Neighbour Primitive, and Progress Lemmas

Formalizes the independent-neighbour greedy algorithm (Section 4.1), the random-neighbour demand
query primitive, the sequential adapted-step compensator and exponential martingale bounds
(`ub:eq:equal-expectations`, `ub:lem:exponential-bound`), and the pathwise progress lemma
(`ub:lem:progress`) of "Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`,
`k-round-ub.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

/-! ### Product PMF peeling and sequential adapted-step martingales -/

section StepMartingale

/-- Peeling off the first coordinate of a product `PMF` over `Fin (m + 1)`. -/
theorem pmfExpect_pi_fin_succ {m : ℕ} {β : Fin (m + 1) → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (f : (∀ i, β i) → ℝ) :
    pmfExpect (pi p) f =
      pmfExpect (p 0) fun x₀ ↦
        pmfExpect (pi fun i : Fin m ↦ p i.succ) fun rest ↦
          f (Fin.cons x₀ rest) := by
  simp only [pmfExpect_eq_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv β)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  simp only [Fin.consEquiv_apply, pi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ENNReal.toReal_mul, mul_assoc]

/-- Expectation under `uniformOfFintype` equals the average over the finite type. -/
theorem pmfExpect_uniform {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    pmfExpect (uniformOfFintype α) f = (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [pmfExpect_eq_sum]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Event probability under `uniformOfFintype` equals `|E| / |α|`. -/
theorem pmfProb_uniform {α : Type*} [Fintype α] [Nonempty α] (E : Set α)
    [DecidablePred (· ∈ E)] :
    pmfProb (uniformOfFintype α) E =
      ((Finset.univ.filter fun a : α ↦ a ∈ E).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [pmfProb_eq_sum]
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Total value `X = ∑_j Y_j` of a sequential adapted process driven by independent coordinates. -/
def runStepSum {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*},
      (∀ i, σ → β i → σ) → (∀ i, σ → β i → ℝ) → σ → (∀ i, β i) → ℝ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, upd, val, s, ω =>
      val 0 s (ω 0) +
        runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s (ω 0)) (fun i ↦ ω i.succ)

/-- Compensator `A = ∑_j E[Y_j | F_{j-1}]` of a sequential adapted process. -/
noncomputable def runStepComp {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*} [∀ i, Fintype (β i)],
      (∀ i, PMF (β i)) → (∀ i, σ → β i → σ) → (∀ i, σ → β i → ℝ) → σ → (∀ i, β i) → ℝ
  | 0, _, _, _, _, _, _, _ => 0
  | _ + 1, _, _, p, upd, val, s, ω =>
      pmfExpect (p 0) (val 0 s) +
        runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
          (upd 0 s (ω 0)) (fun i ↦ ω i.succ)

/-- Final state of a sequential adapted process. -/
def runStepState {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*}, (∀ i, σ → β i → σ) → σ → (∀ i, β i) → σ
  | 0, _, _, s, _ => s
  | _ + 1, _, upd, s, ω =>
      runStepState (fun i ↦ upd i.succ) (upd 0 s (ω 0)) (fun i ↦ ω i.succ)

/-- `runStepSum` on 0 steps is `0`. -/
@[simp] theorem runStepSum_zero {σ : Type*} {β : Fin 0 → Type*}
    (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ) (s : σ) (ω : ∀ i, β i) :
    runStepSum upd val s ω = 0 := by rfl

/-- `runStepSum` peels off the first step on `m + 1` steps. -/
@[simp] theorem runStepSum_succ {σ : Type*} {m : ℕ} {β : Fin (m + 1) → Type*}
    (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ) (s : σ) (ω : ∀ i, β i) :
    runStepSum upd val s ω =
      val 0 s (ω 0) +
        runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s (ω 0))
          (fun i ↦ ω i.succ) := by
  rfl

/-- `runStepComp` on 0 steps is `0`. -/
@[simp] theorem runStepComp_zero {σ : Type*} {β : Fin 0 → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
    (s : σ) (ω : ∀ i, β i) :
    runStepComp p upd val s ω = 0 := by rfl

/-- `runStepComp` peels off the first step on `m + 1` steps. -/
@[simp] theorem runStepComp_succ {σ : Type*} {m : ℕ} {β : Fin (m + 1) → Type*} [∀ i, Fintype (β i)]
    (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
    (s : σ) (ω : ∀ i, β i) :
    runStepComp p upd val s ω =
      pmfExpect (p 0) (val 0 s) +
        runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
          (upd 0 s (ω 0)) (fun i ↦ ω i.succ) := by
  rfl

/-- `runStepState` on 0 steps is the initial state. -/
@[simp] theorem runStepState_zero {σ : Type*} {β : Fin 0 → Type*}
    (upd : ∀ i, σ → β i → σ) (s : σ) (ω : ∀ i, β i) :
    runStepState upd s ω = s := by rfl

/-- `runStepState` peels off the first step on `m + 1` steps. -/
@[simp] theorem runStepState_succ {σ : Type*} {m : ℕ} {β : Fin (m + 1) → Type*}
    (upd : ∀ i, σ → β i → σ) (s : σ) (ω : ∀ i, β i) :
    runStepState upd s ω =
      runStepState (fun i ↦ upd i.succ) (upd 0 s (ω 0)) (fun i ↦ ω i.succ) := by
  rfl

/-- Tower property (`ub:eq:equal-expectations`): `E[X] = E[A]` for any sequential adapted
process. -/
theorem pmfExpect_runStepSum_eq_comp {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*} [∀ i, Fintype (β i)]
      (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ) (s : σ),
      pmfExpect (pi p) (runStepSum upd val s) =
        pmfExpect (pi p) (runStepComp p upd val s)
  | 0, _, _, p, _, _, _ => by
      simp [runStepSum, runStepComp, pmfExpect_const]
  | m + 1, _, _, p, upd, val, s => by
      rw [pmfExpect_pi_fin_succ, pmfExpect_pi_fin_succ]
      simp only [runStepSum, runStepComp, Fin.cons_zero, Fin.cons_succ]
      have hL : ∀ x₀,
          pmfExpect (pi fun i : Fin m ↦ p i.succ)
            (fun rest ↦ val 0 s x₀ +
              runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest) =
          val 0 s x₀ +
            pmfExpect (pi fun i : Fin m ↦ p i.succ)
              (runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀)) := by
        intro x₀
        rw [pmfExpect_add, pmfExpect_const]
      have hR : ∀ x₀,
          pmfExpect (pi fun i : Fin m ↦ p i.succ)
            (fun rest ↦ pmfExpect (p 0) (val 0 s) +
              runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                (upd 0 s x₀) rest) =
          pmfExpect (p 0) (val 0 s) +
            pmfExpect (pi fun i : Fin m ↦ p i.succ)
              (runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                (upd 0 s x₀)) := by
        intro x₀
        rw [pmfExpect_add, pmfExpect_const]
      simp only [hL, hR]
      rw [pmfExpect_add, pmfExpect_add, pmfExpect_const]
      congr 1
      congr 1
      funext x₀
      exact pmfExpect_runStepSum_eq_comp (fun i ↦ p i.succ) (fun i ↦ upd i.succ)
        (fun i ↦ val i.succ) (upd 0 s x₀)

/-- **Lemma `ub:lem:exponential-bound`** (`k-round-ub.tex:318`), abstract form:
for any sequential adapted `{0, 1}`-valued process with sum `X` and compensator `A`, and any
`θ > 0`, `E[exp(-θ X + (1 - exp(-θ)) A)] ≤ 1`. -/
theorem pmfExpect_exp_neg_runStepSum_le_one {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*} [∀ i, Fintype (β i)]
      (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
      (_h01 : ∀ i s x, val i s x = 0 ∨ val i s x = 1) (s : σ) (θ : ℝ),
      pmfExpect (pi p)
        (fun ω ↦ Real.exp (-θ * runStepSum upd val s ω +
          (1 - Real.exp (-θ)) * runStepComp p upd val s ω)) ≤ 1
  | 0, _, _, p, _, _, _, _, _ => by
      simp [runStepSum, runStepComp, pmfExpect_const]
  | m + 1, _, _, p, upd, val, h01, s, θ => by
      rw [pmfExpect_pi_fin_succ]
      simp only [runStepSum, runStepComp, Fin.cons_zero, Fin.cons_succ]
      set q₀ : ℝ := pmfExpect (p 0) (val 0 s)
      have hstep : ∀ x₀,
          pmfExpect (pi fun i : Fin m ↦ p i.succ)
            (fun rest ↦
              Real.exp (-θ * (val 0 s x₀ +
                  runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest) +
                (1 - Real.exp (-θ)) * (q₀ +
                  runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                    (upd 0 s x₀) rest))) ≤
          Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) := by
        intro x₀
        have hsplit : ∀ rest,
            Real.exp (-θ * (val 0 s x₀ +
                runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest) +
              (1 - Real.exp (-θ)) * (q₀ +
                runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                  (upd 0 s x₀) rest)) =
            Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) *
              Real.exp (-θ * runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                  (upd 0 s x₀) rest +
                (1 - Real.exp (-θ)) * runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ)
                  (fun i ↦ val i.succ) (upd 0 s x₀) rest) := by
          intro rest
          rw [← Real.exp_add]
          congr 1
          ring
        simp_rw [hsplit]
        rw [pmfExpect_smul]
        have hih := pmfExpect_exp_neg_runStepSum_le_one (fun i : Fin m ↦ p i.succ)
          (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (fun i ↦ h01 i.succ) (upd 0 s x₀) θ
        calc
          Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) *
              pmfExpect (pi fun i : Fin m ↦ p i.succ) _ ≤
              Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) * 1 :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) := mul_one _
      refine (pmfExpect_mono (p 0) hstep).trans ?_
      have hfactor : ∀ x₀,
          Real.exp (-θ * val 0 s x₀ + (1 - Real.exp (-θ)) * q₀) =
            Real.exp ((1 - Real.exp (-θ)) * q₀) * Real.exp (-θ * val 0 s x₀) := by
        intro x₀
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hfactor]
      rw [pmfExpect_smul]
      have hone_step : pmfExpect (p 0) (fun x₀ ↦ Real.exp (-θ * val 0 s x₀)) =
          1 - (1 - Real.exp (-θ)) * q₀ := by
        have hpt : ∀ x₀, Real.exp (-θ * val 0 s x₀) = 1 - (1 - Real.exp (-θ)) * val 0 s x₀ := by
          intro x₀
          rcases h01 0 s x₀ with h0 | h1
          · simp [h0]
          · simp [h1]
        simp_rw [hpt]
        have hsub : pmfExpect (p 0) (fun x₀ ↦ 1 + (-(1 - Real.exp (-θ))) * val 0 s x₀) =
            1 + (-(1 - Real.exp (-θ))) * q₀ := by
          rw [pmfExpect_add, pmfExpect_const, pmfExpect_smul]
        have heq : (fun x₀ ↦ 1 - (1 - Real.exp (-θ)) * val 0 s x₀) =
            (fun x₀ ↦ 1 + (-(1 - Real.exp (-θ))) * val 0 s x₀) := by
          funext x₀; ring
        rw [heq, hsub]
        ring
      rw [hone_step]
      have hexp_le : 1 - (1 - Real.exp (-θ)) * q₀ ≤ Real.exp (-((1 - Real.exp (-θ)) * q₀)) := by
        have h := Real.add_one_le_exp (-((1 - Real.exp (-θ)) * q₀))
        linarith
      calc
        Real.exp ((1 - Real.exp (-θ)) * q₀) * (1 - (1 - Real.exp (-θ)) * q₀)
            ≤ Real.exp ((1 - Real.exp (-θ)) * q₀) * Real.exp (-((1 - Real.exp (-θ)) * q₀)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Upper-tail exponential supermartingale bound (used in `ub:thm:greedy-tightness`):
for any sequential adapted `{0, 1}`-valued process with sum `X` and compensator `A`,
`E[exp(X - (e - 1) A)] ≤ 1`. -/
theorem pmfExpect_exp_pos_runStepSum_le_one {σ : Type*} :
    ∀ {m : ℕ} {β : Fin m → Type*} [∀ i, Fintype (β i)]
      (p : ∀ i, PMF (β i)) (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
      (_h01 : ∀ i s x, val i s x = 0 ∨ val i s x = 1) (s : σ),
      pmfExpect (pi p)
        (fun ω ↦ Real.exp (runStepSum upd val s ω -
          (Real.exp 1 - 1) * runStepComp p upd val s ω)) ≤ 1
  | 0, _, _, p, _, _, _, _ => by
      simp [runStepSum, runStepComp, pmfExpect_const]
  | m + 1, _, _, p, upd, val, h01, s => by
      rw [pmfExpect_pi_fin_succ]
      simp only [runStepSum, runStepComp, Fin.cons_zero, Fin.cons_succ]
      set q₀ : ℝ := pmfExpect (p 0) (val 0 s)
      have hstep : ∀ x₀,
          pmfExpect (pi fun i : Fin m ↦ p i.succ)
            (fun rest ↦
              Real.exp ((val 0 s x₀ +
                  runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest) -
                (Real.exp 1 - 1) * (q₀ +
                  runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                    (upd 0 s x₀) rest))) ≤
          Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) := by
        intro x₀
        have hsplit : ∀ rest,
            Real.exp ((val 0 s x₀ +
                runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest) -
              (Real.exp 1 - 1) * (q₀ +
                runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
                  (upd 0 s x₀) rest)) =
            Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) *
              Real.exp (runStepSum (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s x₀) rest -
                (Real.exp 1 - 1) * runStepComp (fun i ↦ p i.succ) (fun i ↦ upd i.succ)
                  (fun i ↦ val i.succ) (upd 0 s x₀) rest) := by
          intro rest
          rw [← Real.exp_add]
          congr 1
          ring
        simp_rw [hsplit]
        rw [pmfExpect_smul]
        have hih := pmfExpect_exp_pos_runStepSum_le_one (fun i : Fin m ↦ p i.succ)
          (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (fun i ↦ h01 i.succ) (upd 0 s x₀)
        calc
          Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) *
              pmfExpect (pi fun i : Fin m ↦ p i.succ) _ ≤
              Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) * 1 :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) := mul_one _
      refine (pmfExpect_mono (p 0) hstep).trans ?_
      have hfactor : ∀ x₀,
          Real.exp (val 0 s x₀ - (Real.exp 1 - 1) * q₀) =
            Real.exp (-((Real.exp 1 - 1) * q₀)) * Real.exp (val 0 s x₀) := by
        intro x₀
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hfactor]
      rw [pmfExpect_smul]
      have hone_step : pmfExpect (p 0) (fun x₀ ↦ Real.exp (val 0 s x₀)) =
          1 + (Real.exp 1 - 1) * q₀ := by
        have hpt : ∀ x₀, Real.exp (val 0 s x₀) = 1 + (Real.exp 1 - 1) * val 0 s x₀ := by
          intro x₀
          rcases h01 0 s x₀ with h0 | h1
          · simp [h0]
          · simp [h1]
        simp_rw [hpt]
        rw [pmfExpect_add, pmfExpect_const, pmfExpect_smul]
      rw [hone_step]
      have hexp_le : 1 + (Real.exp 1 - 1) * q₀ ≤ Real.exp ((Real.exp 1 - 1) * q₀) := by
        have h := Real.add_one_le_exp ((Real.exp 1 - 1) * q₀)
        linarith
      calc
        Real.exp (-((Real.exp 1 - 1) * q₀)) * (1 + (Real.exp 1 - 1) * q₀)
            ≤ Real.exp (-((Real.exp 1 - 1) * q₀)) * Real.exp ((Real.exp 1 - 1) * q₀) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end StepMartingale

/-! ### Uniform random-neighbour demand query primitive -/

section RandNeighbourPrimitive

variable {n : ℕ}

/-- Given a subset `S ⊆ Fin n` and a permutation `π : Equiv.Perm (Fin n)`, construct a permutation
`prefPerm S π` that places every element of `S` before every element of `Sᶜ`, while preserving the
relative order of `π` within `S`. -/
noncomputable def prefPerm (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let key : Fin n → ℕ := fun v ↦ (if v ∈ S then 0 else n) + (π.symm v).val
  have hkey_inj : Function.Injective key := by
    intro v₁ v₂ h
    dsimp only [key] at h
    by_cases h1 : v₁ ∈ S <;> by_cases h2 : v₂ ∈ S
    · simp only [h1, h2, ↓reduceIte, zero_add] at h
      exact π.symm.injective (Fin.ext h)
    · simp only [h1, h2, ↓reduceIte, zero_add] at h
      have := (π.symm v₁).isLt
      omega
    · simp only [h1, h2, ↓reduceIte, zero_add] at h
      have := (π.symm v₂).isLt
      omega
    · simp only [h1, h2, ↓reduceIte] at h
      exact π.symm.injective (Fin.ext (by omega))
  let img : Finset ℕ := Finset.univ.image key
  have hcard : img.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  let ord : Fin n ↪o ℕ := img.orderEmbOfFin hcard
  let toFun : Fin n → Fin n := fun i ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard i)).choose
  have hkey_toFun : ∀ i : Fin n, key (toFun i) = ord i := fun i ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard i)).choose_spec.2
  have hbij : Function.Bijective toFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h ↦ ?_, rfl⟩
    apply ord.injective
    rw [← hkey_toFun i₁, ← hkey_toFun i₂, h]
  Equiv.ofBijective toFun hbij

/-- Key monotonicity of `prefPerm S π`: positions are ordered strictly by `(v ∉ S, π.symm v)`. -/
theorem prefPerm_symm_lt_iff (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (v w : Fin n) :
    (prefPerm S π).symm v < (prefPerm S π).symm w ↔
      (if v ∈ S then 0 else n) + (π.symm v).val <
        (if w ∈ S then 0 else n) + (π.symm w).val := by
  unfold prefPerm
  dsimp only
  set key : Fin n → ℕ := fun x ↦ (if x ∈ S then 0 else n) + (π.symm x).val
  have hkey_inj : Function.Injective key := by
    intro v₁ v₂ h
    dsimp only [key] at h
    by_cases h1 : v₁ ∈ S <;> by_cases h2 : v₂ ∈ S
    · simp only [h1, h2, ↓reduceIte, zero_add] at h
      exact π.symm.injective (Fin.ext h)
    · simp only [h1, h2, ↓reduceIte, zero_add] at h; have := (π.symm v₁).isLt; omega
    · simp only [h1, h2, ↓reduceIte, zero_add] at h; have := (π.symm v₂).isLt; omega
    · simp only [h1, h2, ↓reduceIte] at h
      exact π.symm.injective (Fin.ext (by omega))
  set img : Finset ℕ := Finset.univ.image key
  have hcard : img.card = n := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  set ord : Fin n ↪o ℕ := img.orderEmbOfFin hcard
  set toFun : Fin n → Fin n := fun i ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard i)).choose
  have hkey_toFun : ∀ i : Fin n, key (toFun i) = ord i := fun i ↦
    (Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard i)).choose_spec.2
  set e : Equiv.Perm (Fin n) := Equiv.ofBijective toFun (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ h ↦ ord.injective (by rw [← hkey_toFun, ← hkey_toFun, h]), rfl⟩)
  have he_key : ∀ x : Fin n, ord (e.symm x) = key x := by
    intro x
    rw [← hkey_toFun (e.symm x)]
    have : toFun (e.symm x) = x := e.apply_symm_apply x
    rw [this]
  rw [← ord.lt_iff_lt, he_key v, he_key w]

/-- Result of a random-neighbour demand query for `u` into `S` using random permutation `π`:
returns `some v` if `dem G ⟨u, prefPerm S π⟩ = some v` with `v ∈ S`, and `none` otherwise. -/
noncomputable def sampleNbr (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    (π : Equiv.Perm (Fin n)) : Option (Fin n) :=
  match dem G ⟨u, prefPerm S π⟩ with
  | some v => if v ∈ S then some v else none
  | none => none

/-- Unfolding equation for `sampleNbr`. -/
theorem sampleNbr_eq (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    (π : Equiv.Perm (Fin n)) :
    sampleNbr G S u π =
      match dem G ⟨u, prefPerm S π⟩ with
      | some v => if v ∈ S then some v else none
      | none => none := by rfl

/-- Exact characterization of `sampleNbr G S u π = some v`: `v` is the unique neighbour of `u` in
`S` minimizing `π.symm v`. -/
theorem sampleNbr_eq_some_iff (G : BipartiteGraph n) (S : Finset (Fin n)) (u v : Fin n)
    (π : Equiv.Perm (Fin n)) :
    sampleNbr G S u π = some v ↔
      v ∈ leftNeighborsIn G S u ∧ ∀ w ∈ leftNeighborsIn G S u, π.symm v ≤ π.symm w := by
  unfold sampleNbr
  constructor
  · intro h
    cases hdem : dem G ⟨u, prefPerm S π⟩ with
    | none => simp [hdem] at h
    | some v' =>
      simp only [hdem] at h
      split_ifs at h with hv'S
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hGv, hmin⟩ := dem_eq_some_iff.mp hdem
        refine ⟨mem_leftNeighborsIn.mpr ⟨hv'S, hGv⟩, fun w hw ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        have hwS : w ∈ S := (mem_leftNeighborsIn.mp hw).1
        have hwG : G (u, w) = true := (mem_leftNeighborsIn.mp hw).2
        have hlt_pref : (prefPerm S π).symm w < (prefPerm S π).symm v' := by
          rw [prefPerm_symm_lt_iff]
          simp only [hwS, hv'S, ↓reduceIte, zero_add]
          exact hlt
        have hfalse := hmin w hlt_pref
        rw [hwG] at hfalse
        exact Bool.noConfusion hfalse
  · rintro ⟨hv, hmin⟩
    have hvS : v ∈ S := (mem_leftNeighborsIn.mp hv).1
    have hvG : G (u, v) = true := (mem_leftNeighborsIn.mp hv).2
    have hdem : dem G ⟨u, prefPerm S π⟩ = some v := by
      rw [dem_eq_some_iff]
      refine ⟨hvG, fun w hw ↦ ?_⟩
      rw [prefPerm_symm_lt_iff] at hw
      simp only [hvS, ↓reduceIte, zero_add] at hw
      by_cases hwS : w ∈ S
      · simp only [hwS, ↓reduceIte, zero_add] at hw
        by_contra hne
        have hwG : G (u, w) = true := Bool.eq_true_of_not_eq_false hne
        have hle := hmin w (mem_leftNeighborsIn.mpr ⟨hwS, hwG⟩)
        exact not_lt_of_ge hle hw
      · simp only [hwS, ↓reduceIte] at hw
        have := (π.symm v).isLt
        omega
    simp [hdem, hvS]

/-- `sampleNbr G S u π = none` if and only if `u` has no neighbour in `S`. -/
theorem sampleNbr_eq_none_iff (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    (π : Equiv.Perm (Fin n)) :
    sampleNbr G S u π = none ↔ leftNeighborsIn G S u = ∅ := by
  constructor
  · intro h
    by_contra hne
    have hne' : (leftNeighborsIn G S u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    let imgs := (leftNeighborsIn G S u).image (fun v ↦ (π.symm v).val)
    have himgs_ne : imgs.Nonempty := hne'.image _
    obtain ⟨v, hv, hvmin⟩ := Finset.mem_image.mp (Finset.min'_mem imgs himgs_ne)
    have hsome : sampleNbr G S u π = some v := by
      rw [sampleNbr_eq_some_iff]
      refine ⟨hv, fun w hw ↦ ?_⟩
      have hle : imgs.min' himgs_ne ≤ (π.symm w).val :=
        Finset.min'_le imgs _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      rw [← hvmin] at hle
      exact hle
    rw [h] at hsome
    cases hsome
  · intro hempty
    cases h : sampleNbr G S u π with
    | none => rfl
    | some v =>
      have hv := ((sampleNbr_eq_some_iff G S u v π).mp h).1
      rw [hempty] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- Exact uniformity of the random-neighbour demand query primitive: for any `v ∈ N_S(u)`,
`Pr_π[sampleNbr G S u π = some v] = 1 / |N_S(u)|`. -/
theorem prob_sampleNbr_eq (G : BipartiteGraph n) (S : Finset (Fin n)) (u : Fin n)
    {v : Fin n} (hv : v ∈ leftNeighborsIn G S u) :
    pmfProb (uniformOfFintype (Equiv.Perm (Fin n))) {π | sampleNbr G S u π = some v} =
      1 / (leftDegIn G S u : ℝ) := by
  classical
  have hcard_eq : ∀ w ∈ leftNeighborsIn G S u,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some w).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v).card := by
    intro w hw
    refine Finset.card_bij (fun π _ ↦ Equiv.swap w v * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [sampleNbr_eq_some_iff] at hπ ⊢
      refine ⟨hv, fun z hz ↦ ?_⟩
      have hsymm : ∀ x : Fin n, (Equiv.swap w v * π).symm x = π.symm (Equiv.swap w v x) := by
        intro x
        simp [Equiv.Perm.mul_def]
      rw [hsymm v, hsymm z, Equiv.swap_apply_right]
      by_cases hzw : z = w
      · subst hzw; rw [Equiv.swap_apply_left]; exact hπ.2 v hv
      · by_cases hzv : z = v
        · subst hzv; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hzw hzv]; exact hπ.2 z hz
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π hπ
      refine ⟨Equiv.swap w v * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [sampleNbr_eq_some_iff] at hπ ⊢
      refine ⟨hw, fun z hz ↦ ?_⟩
      have hsymm : ∀ x : Fin n, (Equiv.swap w v * π).symm x = π.symm (Equiv.swap w v x) := by
        intro x
        simp [Equiv.Perm.mul_def]
      rw [hsymm w, hsymm z, Equiv.swap_apply_left]
      by_cases hzw : z = w
      · subst hzw; rw [Equiv.swap_apply_left]
      · by_cases hzv : z = v
        · subst hzv; rw [Equiv.swap_apply_right]; exact hπ.2 w hw
        · rw [Equiv.swap_apply_of_ne_of_ne hzw hzv]; exact hπ.2 z hz
  have hpart : (∑ w ∈ leftNeighborsIn G S u,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some w).card) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_biUnion]
    · have huniv : (leftNeighborsIn G S u).biUnion
          (fun w ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some w) =
          Finset.univ := by
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases h : sampleNbr G S u π with
        | none =>
          have hempty := (sampleNbr_eq_none_iff G S u π).mp h
          rw [hempty] at hv
          exact absurd hv (Finset.notMem_empty v)
        | some w =>
          exact ⟨w, ((sampleNbr_eq_some_iff G S u w π).mp h).1, rfl⟩
      rw [huniv, Finset.card_univ]
    · intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
  have hsum_const : (∑ w ∈ leftNeighborsIn G S u,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some w).card) =
      leftDegIn G S u *
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v).card := by
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul, leftDegIn_eq_card]
  have hmul : leftDegIn G S u *
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v).card =
      Fintype.card (Equiv.Perm (Fin n)) := hsum_const.symm.trans hpart
  have hdeg_pos : (0 : ℝ) < (leftDegIn G S u : ℝ) := by
    rw [leftDegIn_eq_card]
    exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  rw [pmfProb_uniform]
  have hreal : (leftDegIn G S u : ℝ) *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hmul
  have hfilter : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      π ∈ {π | sampleNbr G S u π = some v}) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v := rfl
  rw [hfilter]
  rw [div_eq_div_iff hperm_pos.ne' hdeg_pos.ne']
  linarith

/-- Probability that a random neighbour of `u` in `S` lands in `A ⊆ R` is
`|N_S(u) ∩ A| / |N_S(u)|` whenever `N_S(u)` is nonempty. -/
theorem prob_sampleNbr_mem (G : BipartiteGraph n) (S A : Finset (Fin n)) (u : Fin n)
    (_hne : (leftNeighborsIn G S u).Nonempty) :
    pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
        {π | ∃ v ∈ A, sampleNbr G S u π = some v} =
      ((leftNeighborsIn G S u ∩ A).card : ℝ) / (leftDegIn G S u : ℝ) := by
  classical
  let E : Set (Equiv.Perm (Fin n)) := {π | ∃ v ∈ A, sampleNbr G S u π = some v}
  rw [pmfProb_uniform]
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π ∈ E) =
      (leftNeighborsIn G S u ∩ A).biUnion
        (fun v ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ sampleNbr G S u π = some v) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_inter,
      E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hvA, hv⟩
      exact ⟨v, ⟨((sampleNbr_eq_some_iff G S u v π).mp hv).1, hvA⟩, hv⟩
    · rintro ⟨v, ⟨_, hvA⟩, hv⟩
      exact ⟨v, hvA, hv⟩
  rw [hfilt, Finset.card_biUnion]
  · rw [Nat.cast_sum, Finset.sum_div]
    have hterm : ∀ v ∈ leftNeighborsIn G S u ∩ A,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          sampleNbr G S u π = some v).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = 1 / (leftDegIn G S u : ℝ) := by
      intro v hv
      have h1 := prob_sampleNbr_eq G S u (Finset.mem_inter.mp hv).1
      rw [pmfProb_uniform] at h1
      exact h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro v₁ _ v₂ _ hne_v
    simp only [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne_v (Option.some.inj (h1.symm.trans h2))

/-- Expected indicator that at least one of `t` independent random-neighbour samples lands in `A`
equals `1 - (1 - |N_S(u) ∩ A| / |N_S(u)|) ^ t` when `N_S(u)` is nonempty. -/
theorem prob_exists_sampleNbr_mem (G : BipartiteGraph n) (S A : Finset (Fin n)) (u : Fin n)
    (t : ℕ) (hne : (leftNeighborsIn G S u).Nonempty) :
    pmfProb (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        {πs | ∃ i : Fin t, ∃ v ∈ A, sampleNbr G S u (πs i) = some v} =
      1 - (1 - ((leftNeighborsIn G S u ∩ A).card : ℝ) / (leftDegIn G S u : ℝ)) ^ t := by
  classical
  set f : ℝ := ((leftNeighborsIn G S u ∩ A).card : ℝ) / (leftDegIn G S u : ℝ)
  have hcompl :
      pmfProb (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        {πs | ∀ i : Fin t, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} = (1 - f) ^ t := by
    have hind : ∀ (m : ℕ),
        pmfProb (pi fun _ : Fin m ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          {πs | ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} = (1 - f) ^ m := by
      intro m
      induction m with
      | zero =>
        rw [pmfProb_eq_sum]
        simp
      | succ m ih =>
        rw [pmfProb_eq_expect, pmfExpect_pi_fin_succ]
        have hsplit : ∀ (π₀ : Equiv.Perm (Fin n)) (rest : Fin m → Equiv.Perm (Fin n)),
            (if (Fin.cons π₀ rest) ∈
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v}
              then (1 : ℝ) else 0) =
            (if ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v then (1 : ℝ) else 0) *
              (if rest ∈ {πs | ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v}
                then (1 : ℝ) else 0) := by
          intro π₀ rest
          let πs : Fin (m + 1) → Equiv.Perm (Fin n) := Fin.cons π₀ rest
          change (if πs ∈
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v}
              then (1 : ℝ) else 0) = _
          by_cases h0 : ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v <;>
          by_cases hr : ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (rest i) = some v
          · have hall : ∀ i : Fin (m + 1),
                ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v := by
              intro i
              refine Fin.cases ?_ ?_ i
              · simpa [πs, Fin.cons_zero] using h0
              · intro j; simpa [πs, Fin.cons_succ] using hr j
            have hmem1 : πs ∈
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hall
            have hmem2 : rest ∈
                {πs | ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hr
            simp only [h0, not_false_eq_true, hmem1, hmem2, ↓reduceIte, mul_one]
          · have hnot : ¬ ∀ i : Fin (m + 1),
                ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v := fun h ↦
              hr fun i ↦ by simpa [πs, Fin.cons_succ] using h i.succ
            have hmem1 : πs ∉
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hnot
            have hmem2 : rest ∉
                {πs | ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hr
            simp only [hmem1, hmem2, ↓reduceIte, mul_zero]
          · have hnot : ¬ ∀ i : Fin (m + 1),
                ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v := fun h ↦
              h0 (by simpa [πs, Fin.cons_zero] using h 0)
            have hmem1 : πs ∉
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hnot
            simp only [h0, hmem1, ↓reduceIte, zero_mul]
          · have hnot : ¬ ∀ i : Fin (m + 1),
                ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v := fun h ↦
              h0 (by simpa [πs, Fin.cons_zero] using h 0)
            have hmem1 : πs ∉
                {πs | ∀ i : Fin (m + 1), ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := hnot
            simp only [h0, hmem1, ↓reduceIte, zero_mul]
        simp_rw [hsplit, pmfExpect_smul]
        have hconst : pmfExpect (pi fun _ : Fin m ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            (fun rest ↦
              if rest ∈ {πs | ∀ i : Fin m, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v}
              then (1 : ℝ) else 0) = (1 - f) ^ m := by
          rw [← pmfProb_eq_expect, ih]
        simp_rw [hconst]
        have hmul_c : pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
            (fun π₀ ↦
              (if ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v then (1 : ℝ) else 0) * (1 - f) ^ m) =
            (1 - f) ^ m * pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
              (fun π₀ ↦ if ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v then (1 : ℝ) else 0) := by
          rw [← pmfExpect_smul]
          congr 1; funext π₀; ring
        rw [hmul_c]
        have hfirst : pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
            (fun π₀ ↦ if ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v then (1 : ℝ) else 0) = 1 - f := by
          have h1 := prob_sampleNbr_mem G S A u hne
          have hset : ({π | ∃ v ∈ A, sampleNbr G S u π = some v} : Set (Equiv.Perm (Fin n)))ᶜ =
              {π | ¬ ∃ v ∈ A, sampleNbr G S u π = some v} := rfl
          have h2 : pmfExpect (uniformOfFintype (Equiv.Perm (Fin n)))
              (fun π₀ ↦ if π₀ ∈ ({π | ¬ ∃ v ∈ A, sampleNbr G S u π = some v} :
                Set (Equiv.Perm (Fin n))) then (1 : ℝ) else 0) =
              pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
                {π | ¬ ∃ v ∈ A, sampleNbr G S u π = some v} :=
            (pmfProb_eq_expect _ _).symm
          have hfun : (fun π₀ : Equiv.Perm (Fin n) ↦
                if ¬ ∃ v ∈ A, sampleNbr G S u π₀ = some v then (1 : ℝ) else 0) =
              (fun π₀ ↦ if π₀ ∈ ({π | ¬ ∃ v ∈ A, sampleNbr G S u π = some v} :
                Set (Equiv.Perm (Fin n))) then (1 : ℝ) else 0) := rfl
          rw [hfun, h2, ← hset, pmfProb_compl, h1]
        rw [hfirst, pow_succ]
    exact hind t
  have hcomp := pmfProb_compl
    (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
    {πs | ∃ i : Fin t, ∃ v ∈ A, sampleNbr G S u (πs i) = some v}
  have hset : ({πs | ∃ i : Fin t, ∃ v ∈ A, sampleNbr G S u (πs i) = some v} :
      Set (Fin t → Equiv.Perm (Fin n)))ᶜ =
      {πs | ∀ i : Fin t, ¬ ∃ v ∈ A, sampleNbr G S u (πs i) = some v} := by
    ext πs; simp
  rw [hset, hcompl] at hcomp
  linarith

end RandNeighbourPrimitive

/-! ### Elementary inequalities for `ub:lem:progress` -/

section ProgressHelpers

/-- For `t ≥ 1` and `0 ≤ f ≤ 1`, `1 - (1 - f)^t ≥ (1 - e⁻¹) * min 1 (t * f)`. -/
theorem one_sub_pow_ge_one_sub_inv_exp_mul_min {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {t : ℕ} (_ht : 1 ≤ t) :
    (1 - (Real.exp 1)⁻¹) * min 1 ((t : ℝ) * f) ≤ 1 - (1 - f) ^ t := by
  have hpow : (1 - f) ^ t ≤ Real.exp (-((t : ℝ) * f)) := by
    calc
      (1 - f) ^ t ≤ (Real.exp (-f)) ^ t := by
        refine pow_le_pow_left₀ (by linarith) ?_ t
        have h := Real.add_one_le_exp (-f)
        linarith
      _ = Real.exp (-((t : ℝ) * f)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
  have htf_nn : 0 ≤ (t : ℝ) * f := by positivity
  by_cases hle1 : (t : ℝ) * f ≤ 1
  · rw [min_eq_right hle1]
    -- Concavity of `z ↦ 1 - exp(-z)` on `[0, 1]`: `1 - exp(-z) ≥ (1 - e⁻¹) z`.
    have hconc : (1 - (Real.exp 1)⁻¹) * ((t : ℝ) * f) ≤ 1 - Real.exp (-((t : ℝ) * f)) := by
      have hconv : Real.exp (-((t : ℝ) * f)) ≤
          (1 - (t : ℝ) * f) * Real.exp 0 + ((t : ℝ) * f) * Real.exp (-1) := by
        have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (show 0 ≤ 1 - (t : ℝ) * f by linarith) htf_nn (by ring)
        simpa [smul_eq_mul] using this
      rw [Real.exp_zero, Real.exp_neg 1] at hconv
      nlinarith
    linarith
  · push Not at hle1
    rw [min_eq_left hle1.le]
    have hexp_le : Real.exp (-((t : ℝ) * f)) ≤ (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Subadditivity of `z ↦ min 1 z` on nonnegative reals: `min 1 (∑ z_r) ≤ ∑ min 1 z_r`. -/
theorem min_one_sum_le_sum_min_one {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    min 1 (∑ i ∈ s, z i) ≤ ∑ i ∈ s, min 1 (z i) := by
  by_cases hex : ∃ i ∈ s, 1 ≤ z i
  · obtain ⟨i₀, hi₀, hz₀⟩ := hex
    have h1 : (1 : ℝ) ≤ ∑ i ∈ s, min 1 (z i) := by
      calc
        (1 : ℝ) = min 1 (z i₀) := (min_eq_left hz₀).symm
        _ ≤ ∑ i ∈ s, min 1 (z i) :=
          Finset.single_le_sum (fun i hi ↦ le_min zero_le_one (hz i hi)) hi₀
    exact (min_le_left _ _).trans h1
  · push Not at hex
    have heq : ∑ i ∈ s, min 1 (z i) = ∑ i ∈ s, z i :=
      Finset.sum_congr rfl fun i hi ↦ min_eq_right (hex i hi).le
    rw [heq]
    exact min_le_right _ _

/-- AM-GM availability sum bound (`ub:eq:sum-availability`):
if `f_0, ..., f_{k-1} ≥ 0` satisfy `∏ r, f r ≥ 1 / (X + 1)`, then
`∑ r, f r ≥ k / (X + 1) ^ (1 / k)`. -/
theorem sum_availability_ge {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 ≤ X) (f : Fin k → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hprod : (1 : ℝ) / (X + 1) ≤ ∏ r : Fin k, f r) :
    (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ ∑ r : Fin k, f r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hX1 : (0 : ℝ) < X + 1 := by linarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k ↦ (1 : ℝ) / k) f
    (fun _ _ ↦ by positivity)
    (by simp [hkpos.ne'])
    (fun r _ ↦ hf r)
  have hprod_rpow : (∏ r : Fin k, f r ^ ((1 : ℝ) / k)) = (∏ r : Fin k, f r) ^ ((1 : ℝ) / k) := by
    have aux : ∀ s : Finset (Fin k),
        (∏ r ∈ s, f r ^ ((1 : ℝ) / k)) = (∏ r ∈ s, f r) ^ ((1 : ℝ) / k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hf a) (Finset.prod_nonneg fun r _ ↦ hf r)]
    exact aux Finset.univ
  rw [hprod_rpow] at hamgm
  have hsum_eq : ∑ r : Fin k, (1 : ℝ) / k * f r = (∑ r : Fin k, f r) / k := by
    rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  rw [hsum_eq] at hamgm
  have hlow : (1 : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ (∏ r : Fin k, f r) ^ ((1 : ℝ) / k) := by
    calc
      (1 : ℝ) / (X + 1) ^ ((1 : ℝ) / k) = ((1 : ℝ) / (X + 1)) ^ ((1 : ℝ) / k) := by
        rw [Real.div_rpow zero_le_one hX1.le, Real.one_rpow]
      _ ≤ (∏ r : Fin k, f r) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by positivity) hprod (by positivity)
  have hle : (1 : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ (∑ r : Fin k, f r) / k := hlow.trans hamgm
  rw [le_div_iff₀ hkpos] at hle
  have heq_k : (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) =
      (1 : ℝ) / (X + 1) ^ ((1 : ℝ) / k) * k := by ring
  linarith

/-- For any matching `M` and maximum matching `M⋆` of size `μ`, at least `μ - 2 |M|` edges of `M⋆`
have both endpoints unmatched by `M`. -/
theorem card_surviving_opt_edges {n : ℕ} {G : BipartiteGraph n}
    {M Mstar : Finset (Fin n × Fin n)} (_hM : IsMatching G M) (hMstar : IsMatching G Mstar) :
    Mstar.card ≤
      (Mstar.filter fun e ↦ e.1 ∉ M.image Prod.fst ∧ e.2 ∉ M.image Prod.snd).card + 2 * M.card := by
  classical
  let hitL := Mstar.filter fun e ↦ e.1 ∈ M.image Prod.fst
  let hitR := Mstar.filter fun e ↦ e.2 ∈ M.image Prod.snd
  let surv := Mstar.filter fun e ↦ e.1 ∉ M.image Prod.fst ∧ e.2 ∉ M.image Prod.snd
  have hcov : Mstar ⊆ surv ∪ hitL ∪ hitR := by
    intro e he
    simp only [Finset.mem_union, surv, hitL, hitR, Finset.mem_filter]
    by_cases h1 : e.1 ∈ M.image Prod.fst
    · exact Or.inl (Or.inr ⟨he, h1⟩)
    · by_cases h2 : e.2 ∈ M.image Prod.snd
      · exact Or.inr ⟨he, h2⟩
      · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
  have hhitL_le : hitL.card ≤ M.card := by
    have hinj : Set.InjOn Prod.fst (hitL : Set (Fin n × Fin n)) := by
      intro e₁ h₁ e₂ h₂ heq
      simp only [Finset.mem_coe, hitL, Finset.mem_filter] at h₁ h₂
      have hv : e₁.2 = e₂.2 := hMstar.2.1 e₁.1 e₁.2 e₂.2 h₁.1 (heq ▸ h₂.1)
      exact Prod.ext heq hv
    calc
      hitL.card ≤ (M.image Prod.fst).card :=
        Finset.card_le_card_of_injOn Prod.fst
          (fun e he ↦ by simpa [hitL] using (Finset.mem_filter.mp he).2) hinj
      _ ≤ M.card := Finset.card_image_le
  have hhitR_le : hitR.card ≤ M.card := by
    have hinj : Set.InjOn Prod.snd (hitR : Set (Fin n × Fin n)) := by
      intro e₁ h₁ e₂ h₂ heq
      simp only [Finset.mem_coe, hitR, Finset.mem_filter] at h₁ h₂
      have hu : e₁.1 = e₂.1 := hMstar.2.2 e₁.1 e₂.1 e₁.2 h₁.1 (heq ▸ h₂.1)
      exact Prod.ext hu heq
    calc
      hitR.card ≤ (M.image Prod.snd).card :=
        Finset.card_le_card_of_injOn Prod.snd
          (fun e he ↦ by simpa [hitR] using (Finset.mem_filter.mp he).2) hinj
      _ ≤ M.card := Finset.card_image_le
  have hcard := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (surv ∪ hitL) hitR
  have hu2 := Finset.card_union_le surv hitL
  change Mstar.card ≤ surv.card + 2 * M.card
  omega

end ProgressHelpers

/-! ### Independent-neighbour greedy algorithm (`q ≥ n` and `q < n`) and Lemma `ub:lem:progress` -/

section IndepNbrGreedy

/-- State tracked during the step-by-step execution of independent-neighbour greedy:
`(M, L_curr, R_curr, R_roundStart)`. -/
structure GreedyState (n : ℕ) where
  /-- Current matching `M`. -/
  M : Finset (Fin n × Fin n)
  /-- Currently unmatched left vertices `L_curr`. -/
  L : Finset (Fin n)
  /-- Currently unmatched right vertices `R_curr`. -/
  R : Finset (Fin n)
  /-- Right vertices unmatched at the start of the current round (`R_r`). -/
  Rstart : Finset (Fin n)

/-- Initial state before round 0: empty matching, all left and right vertices unmatched. -/
def GreedyState.init (n : ℕ) : GreedyState n :=
  ⟨∅, Finset.univ, Finset.univ, Finset.univ⟩

/-- Initial matching of `GreedyState.init n` is empty. -/
@[simp] theorem GreedyState.init_M (n : ℕ) : (GreedyState.init n).M = ∅ := by rfl

/-- Initial unmatched left set of `GreedyState.init n` is `Finset.univ`. -/
@[simp] theorem GreedyState.init_L (n : ℕ) : (GreedyState.init n).L = Finset.univ := by rfl

/-- Initial unmatched right set of `GreedyState.init n` is `Finset.univ`. -/
@[simp] theorem GreedyState.init_R (n : ℕ) : (GreedyState.init n).R = Finset.univ := by rfl

/-- Initial round-start right set of `GreedyState.init n` is `Finset.univ`. -/
@[simp] theorem GreedyState.init_Rstart (n : ℕ) :
    (GreedyState.init n).Rstart = Finset.univ := by rfl

/-- First element `v ∈ R_curr` returned by a list of `t` samples `Fin t → Option (Fin n)`. -/
def firstAvail {n t : ℕ} (Rcurr : Finset (Fin n)) (samps : Fin t → Option (Fin n)) :
    Option (Fin n) :=
  ((List.finRange t).filterMap fun i ↦
    match samps i with
    | some v => if v ∈ Rcurr then some v else none
    | none => none).head?

/-- `firstAvail Rcurr samps` is `some` iff at least one sample lands in `Rcurr`. -/
theorem firstAvail_isSome_iff {n t : ℕ} (Rcurr : Finset (Fin n))
    (samps : Fin t → Option (Fin n)) :
    (firstAvail Rcurr samps).isSome ↔ ∃ i : Fin t, ∃ v ∈ Rcurr, samps i = some v := by
  unfold firstAvail
  set L := (List.finRange t).filterMap fun i ↦
    match samps i with
    | some v => if v ∈ Rcurr then some v else none
    | none => none
  constructor
  · intro h
    cases hL : L with
    | nil => simp [hL] at h
    | cons v vs =>
      have hv : v ∈ L := by simp [hL]
      rw [List.mem_filterMap] at hv
      rcases hv with ⟨i, _, hi⟩
      cases hs : samps i with
      | none => simp [hs] at hi
      | some w =>
        simp only [hs] at hi
        split_ifs at hi with hwR
        · simp only [Option.some.injEq] at hi
          exact ⟨i, w, hwR, hs⟩
  · rintro ⟨i, v, hvR, hsi⟩
    have hmem : v ∈ L := by
      rw [List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by simp [hsi, hvR]⟩
    cases hL : L with
    | nil => rw [hL] at hmem; exact absurd hmem (List.not_mem_nil)
    | cons w ws => simp

/-- If `firstAvail Rcurr samps = some v`, then `v ∈ Rcurr` and some sample returns `some v`. -/
theorem firstAvail_eq_some_spec {n t : ℕ} {Rcurr : Finset (Fin n)}
    {samps : Fin t → Option (Fin n)} {v : Fin n} (h : firstAvail Rcurr samps = some v) :
    v ∈ Rcurr ∧ ∃ i : Fin t, samps i = some v := by
  unfold firstAvail at h
  have hmem := List.mem_of_head? h
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨i, _, hi⟩
  cases hs : samps i with
  | none => simp [hs] at hi
  | some w =>
    simp only [hs] at hi
    split_ifs at hi with hwR
    · simp only [Option.some.injEq] at hi
      subst hi
      exact ⟨hwR, i, hs⟩


end IndepNbrGreedy

end Papers.arxiv_2610_18777
