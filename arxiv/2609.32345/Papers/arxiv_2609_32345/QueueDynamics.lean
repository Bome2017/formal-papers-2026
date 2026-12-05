module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Two-Phase Random Environment Queue Dynamics, Palm Calculus, and Singular Perturbations

Continuous-time Markov environment dynamics on `Fin 2`, countable-state birth-and-death global
balance and Palm calculus on `Fin 2 × ℕ`, and finite-buffer continuous-time Markov chain
stationarity and singular-perturbation limits (both rapid environment oscillations and slow phase
transitions) for queues in a two-phase random environment.

## Main declarations

* **Two-phase continuous-time Markov environment (`Fin 2`)**:
  `otherPhase`, `twoPhaseEnvGen`, `isMarkovGenerator_twoPhaseEnvGen`, `twoPhaseEnvMarginal`,
  `twoPhaseEnvMarginal_vecMul_gen`, `eq_twoPhaseEnvMarginal_of_vecMul_eq_zero`,
  `ratioEnvMarginal`, `twoPhaseEnvMarginal_eq_ratioEnvMarginal`,
  `tendsto_twoPhaseEnvMarginal_of_tendsto_div`, `avgRate`, `avgRate_ratioEnvMarginal`.
* **Countable-state two-phase birth-and-death global balance and Palm calculus (`Fin 2 × ℕ`)**:
  `IsTwoPhaseQueueStationary`, `IsTwoPhaseQueueStationary.level_balance`,
  `IsTwoPhaseQueueStationary.prefix_switch_balance`,
  `IsTwoPhaseQueueStationary.abs_phase_switch_diff_le`,
  `IsTwoPhaseQueueStationary.tsum_eq_twoPhaseEnvMarginal`,
  `IsTwoPhaseQueueStationary.palm_denom_pos_of_le`, `twoPhasePalmDist`,
  `twoPhasePalmPhaseMarginal`, `twoPhasePalmPosterior`,
  `twoPhasePalmPosterior_eq_div_sum_palm`, `twoPhasePalmDist_div_phaseMarginal`.
* **Finite-buffer two-phase queue and singular-perturbation limits**:
  `truncGeomDist`, `truncStrategyProdDist`, `twoPhaseFinBufferGen`,
  `isMarkovGenerator_twoPhaseFinBufferGen`, `existsUnique_twoPhaseFinBufferStationaryVec`,
  `twoPhaseFinBufferStationaryVec`, `twoPhaseFinBufferStationary`,
  `isTwoPhaseQueueStationary_twoPhaseFinBufferStationary`,
  `tendsto_twoPhaseFinBufferStationary_rapid`, `tendsto_twoPhaseFinBufferStationary_slow`,
  `tendsto_twoPhaseFinBufferStationary_slow_threshold`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 1 (Introduction, two-phase CTMC environment rate matrix and stationary phase marginals):
  `otherPhase`, `twoPhaseEnvGen`, `isMarkovGenerator_twoPhaseEnvGen`, `twoPhaseEnvMarginal`,
  `eq_twoPhaseEnvMarginal_of_vecMul_eq_zero`, `ratioEnvMarginal`,
  `tendsto_twoPhaseEnvMarginal_of_tendsto_div`, `avgRate`.
* Section 3, Section 4, and
  Section 5: `IsTwoPhaseQueueStationary`,
  `IsTwoPhaseQueueStationary.level_balance`, `IsTwoPhaseQueueStationary.prefix_switch_balance`,
  `IsTwoPhaseQueueStationary.tsum_eq_twoPhaseEnvMarginal`,
  `IsTwoPhaseQueueStationary.palm_denom_pos_of_le`, `twoPhasePalmDist`,
  `twoPhasePalmPhaseMarginal`, `twoPhasePalmPosterior`, `twoPhasePalmPosterior_eq_div_sum_palm`,
  `twoPhasePalmDist_div_phaseMarginal`.
* Section 3.1 and Section 3.2:
  `truncGeomDist`, `truncStrategyProdDist`, `twoPhaseFinBufferGen`,
  `twoPhaseFinBufferStationary`, `isTwoPhaseQueueStationary_twoPhaseFinBufferStationary`,
  `tendsto_twoPhaseFinBufferStationary_rapid`, `tendsto_twoPhaseFinBufferStationary_slow`,
  `tendsto_twoPhaseFinBufferStationary_slow_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Two-phase continuous-time Markov environment (`Fin 2`) -/

section TwoPhaseEnvironment

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Opposite phase `1 - i` of a two-phase random environment `Fin 2`, via `Equiv.swap 0 1`. -/
def otherPhase (i : Fin 2) : Fin 2 := Equiv.swap 0 1 i
theorem otherPhase_def (i : Fin 2) : otherPhase i = Equiv.swap 0 1 i := rfl
@[simp, grind =] theorem otherPhase_zero : otherPhase 0 = 1 := rfl
@[simp, grind =] theorem otherPhase_one : otherPhase 1 = 0 := rfl
@[simp, grind =] theorem otherPhase_otherPhase (i : Fin 2) : otherPhase (otherPhase i) = i := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;> rfl
/-- The opposite phase of `i : Fin 2` is distinct from `i`. -/
theorem otherPhase_ne_self (i : Fin 2) : otherPhase i ≠ i := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;> decide
/-- Exhaustive two-phase dichotomy: any `j : Fin 2` equals either `i` or `otherPhase i`. -/
theorem eq_or_eq_otherPhase (i j : Fin 2) : j = i ∨ j = otherPhase i := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl <;> decide

private lemma sum_fin_two_eq_add_otherPhase {M : Type*} [AddCommMonoid M] (f : Fin 2 → M)
    (i : Fin 2) : ∑ j : Fin 2, f j = f i + f (otherPhase i) := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [Fin.sum_univ_two, add_comm]

/-- Infinitesimal generator matrix `[[-η₀, η₀], [η₁, -η₁]]` of a two-phase continuous-time Markov
environment switching out of phase `i` at rate `eta i`. -/
def twoPhaseEnvGen (eta : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = i then -eta i else eta i
theorem twoPhaseEnvGen_def (eta : Fin 2 → ℝ) :
    twoPhaseEnvGen eta = Matrix.of fun i j ↦ if j = i then -eta i else eta i := rfl
@[simp, grind =] theorem twoPhaseEnvGen_apply (eta : Fin 2 → ℝ) (i j : Fin 2) :
    twoPhaseEnvGen eta i j = if j = i then -eta i else eta i := rfl
/-- When both switching rates are nonnegative, `twoPhaseEnvGen eta` is a Markov generator. -/
theorem isMarkovGenerator_twoPhaseEnvGen {eta : Fin 2 → ℝ} (heta : ∀ i, 0 ≤ eta i) :
    (twoPhaseEnvGen eta).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun i j hij ↦ by rw [twoPhaseEnvGen_apply, ite_eq_right hij.symm]; exact heta i,
    fun i ↦ by rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [Fin.sum_univ_two]⟩

/-- Stationary marginal phase distribution `i ↦ η_{otherPhase i} / (η₀ + η₁)` of the two-phase
continuous-time Markov environment. -/
noncomputable def twoPhaseEnvMarginal (eta : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ eta (otherPhase i) / (eta 0 + eta 1)
theorem twoPhaseEnvMarginal_def (eta : Fin 2 → ℝ) :
    twoPhaseEnvMarginal eta = fun i ↦ eta (otherPhase i) / (eta 0 + eta 1) := rfl
@[simp, grind =] theorem twoPhaseEnvMarginal_apply (eta : Fin 2 → ℝ) (i : Fin 2) :
    twoPhaseEnvMarginal eta i = eta (otherPhase i) / (eta 0 + eta 1) := rfl
/-- Strict positivity of `twoPhaseEnvMarginal eta` under strictly positive switching rates. -/
theorem twoPhaseEnvMarginal_pos {eta : Fin 2 → ℝ} (heta : ∀ i, 0 < eta i) (i : Fin 2) :
    0 < twoPhaseEnvMarginal eta i := div_pos (heta (otherPhase i)) (add_pos (heta 0) (heta 1))
/-- Nonnegativity of `twoPhaseEnvMarginal eta` under nonnegative switching rates. -/
theorem twoPhaseEnvMarginal_nonneg {eta : Fin 2 → ℝ} (heta : ∀ i, 0 ≤ eta i) (i : Fin 2) :
    0 ≤ twoPhaseEnvMarginal eta i := div_nonneg (heta (otherPhase i)) (add_nonneg (heta 0) (heta 1))
/-- The stationary weights `twoPhaseEnvMarginal eta` sum to `1` when `eta 0 + eta 1 ≠ 0`. -/
theorem sum_twoPhaseEnvMarginal {eta : Fin 2 → ℝ} (heta : eta 0 + eta 1 ≠ 0) :
    ∑ i, twoPhaseEnvMarginal eta i = 1 := by
  rw [Fin.sum_univ_two, twoPhaseEnvMarginal_apply, twoPhaseEnvMarginal_apply, otherPhase_zero,
    otherPhase_one, ← add_div, add_comm (eta 1) (eta 0)]
  exact div_self heta
/-- `twoPhaseEnvMarginal eta` is a left null vector of `twoPhaseEnvGen eta`. -/
theorem twoPhaseEnvMarginal_vecMul_gen (eta : Fin 2 → ℝ) :
    twoPhaseEnvMarginal eta ᵥ* twoPhaseEnvGen eta = 0 := by
  ext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoPhaseEnvMarginal_apply,
      twoPhaseEnvGen_apply, otherPhase_zero, otherPhase_one, ↓reduceIte, one_ne_zero, zero_ne_one,
      Pi.zero_apply] <;> ring
/-- Uniqueness of the normalized stationary distribution of `twoPhaseEnvGen eta` when
`eta 0 + eta 1 ≠ 0`. -/
theorem eq_twoPhaseEnvMarginal_of_vecMul_eq_zero {p eta : Fin 2 → ℝ}
    (hpQ : p ᵥ* twoPhaseEnvGen eta = 0) (hsum : ∑ i, p i = 1) (heta : eta 0 + eta 1 ≠ 0) :
    p = twoPhaseEnvMarginal eta := by
  have h0 : p 0 * -eta 0 + p 1 * eta 1 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congr_fun hpQ 0
  have hs : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
  ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [twoPhaseEnvMarginal_apply, otherPhase_zero, eq_div_iff heta]
    linear_combination eta 1 * hs - h0
  · rw [twoPhaseEnvMarginal_apply, otherPhase_one, eq_div_iff heta]
    linear_combination eta 0 * hs + h0

/-- Asymptotic stationary phase distribution `![1 / (1 + C), C / (1 + C)]` parameterized by the
limiting switching-rate ratio `C = lim (η₀ / η₁)`. -/
noncomputable def ratioEnvMarginal (C : ℝ) : Fin 2 → ℝ := ![1 / (1 + C), C / (1 + C)]
theorem ratioEnvMarginal_def (C : ℝ) : ratioEnvMarginal C = ![1 / (1 + C), C / (1 + C)] := rfl
@[simp, grind =] theorem ratioEnvMarginal_zero (C : ℝ) : ratioEnvMarginal C 0 = 1 / (1 + C) := rfl
@[simp, grind =] theorem ratioEnvMarginal_one (C : ℝ) : ratioEnvMarginal C 1 = C / (1 + C) := rfl
/-- Strict positivity of `ratioEnvMarginal C` for `0 < C`. -/
theorem ratioEnvMarginal_pos {C : ℝ} (hC : 0 < C) (i : Fin 2) : 0 < ratioEnvMarginal C i := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact div_pos one_pos (by linarith)
  · exact div_pos hC (by linarith)
/-- Nonnegativity of `ratioEnvMarginal C` for `0 ≤ C`. -/
theorem ratioEnvMarginal_nonneg {C : ℝ} (hC : 0 ≤ C) (i : Fin 2) : 0 ≤ ratioEnvMarginal C i := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · exact div_nonneg zero_le_one (by linarith)
  · exact div_nonneg hC (by linarith)
/-- The asymptotic phase weights `ratioEnvMarginal C` sum to `1` whenever `1 + C ≠ 0`. -/
theorem sum_ratioEnvMarginal {C : ℝ} (hC : 1 + C ≠ 0) : ∑ i, ratioEnvMarginal C i = 1 := by
  rw [Fin.sum_univ_two, ratioEnvMarginal_zero, ratioEnvMarginal_one, ← add_div]; exact div_self hC
/-- Expresses `twoPhaseEnvMarginal eta` as `ratioEnvMarginal (eta 0 / eta 1)` when `eta 1 ≠ 0`
and `eta 0 + eta 1 ≠ 0`. -/
theorem twoPhaseEnvMarginal_eq_ratioEnvMarginal {eta : Fin 2 → ℝ} (heta1 : eta 1 ≠ 0)
    (heta_sum : eta 0 + eta 1 ≠ 0) :
    twoPhaseEnvMarginal eta = ratioEnvMarginal (eta 0 / eta 1) := by
  have h1C : 1 + eta 0 / eta 1 ≠ 0 := by
    rw [one_add_div heta1, add_comm]; exact div_ne_zero heta_sum heta1
  ext i; rcases fin_two_eq_zero_or_one i with rfl | rfl
  · rw [twoPhaseEnvMarginal_apply, otherPhase_zero, ratioEnvMarginal_zero,
      div_eq_div_iff heta_sum h1C, mul_add, mul_one, one_mul, mul_div_cancel₀ _ heta1, add_comm]
  · rw [twoPhaseEnvMarginal_apply, otherPhase_one, ratioEnvMarginal_one,
      div_eq_div_iff heta_sum h1C, one_add_div heta1]; ring
/-- Convergence of `twoPhaseEnvMarginal (etaFam x)` to `ratioEnvMarginal C` along any filter along
which `etaFam x 0 / etaFam x 1 → C` (`1 + C ≠ 0`). -/
theorem tendsto_twoPhaseEnvMarginal_of_tendsto_div {α : Type*} {l : Filter α}
    {etaFam : α → Fin 2 → ℝ} {C : ℝ} (hC : 1 + C ≠ 0)
    (heta : ∀ᶠ x in l, etaFam x 1 ≠ 0 ∧ etaFam x 0 + etaFam x 1 ≠ 0)
    (hratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ twoPhaseEnvMarginal (etaFam x)) l (𝓝 (ratioEnvMarginal C)) := by
  refine Tendsto.congr'
    (heta.mono fun x hx ↦ (twoPhaseEnvMarginal_eq_ratioEnvMarginal hx.1 hx.2).symm)
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  rcases fin_two_eq_zero_or_one i with rfl | rfl
  · simp_rw [ratioEnvMarginal_zero]; exact tendsto_const_nhds.div (tendsto_const_nhds.add hratio) hC
  · simp_rw [ratioEnvMarginal_one]; exact hratio.div (tendsto_const_nhds.add hratio) hC

/-- Phase-averaged rate `pEnv 0 * rate 0 + pEnv 1 * rate 1` of a two-phase rate vector `rate`. -/
def avgRate (pEnv rate : Fin 2 → ℝ) : ℝ := pEnv 0 * rate 0 + pEnv 1 * rate 1
theorem avgRate_def (pEnv rate : Fin 2 → ℝ) :
    avgRate pEnv rate = pEnv 0 * rate 0 + pEnv 1 * rate 1 := rfl
/-- Expresses `avgRate pEnv rate` as a finite sum over `Fin 2`. -/
theorem avgRate_eq_sum (pEnv rate : Fin 2 → ℝ) : avgRate pEnv rate = ∑ i, pEnv i * rate i := by
  rw [Fin.sum_univ_two, avgRate_def]
/-- Strict positivity of `avgRate pEnv rate` for strictly positive weights and rates. -/
theorem avgRate_pos {pEnv rate : Fin 2 → ℝ} (hp : ∀ i, 0 < pEnv i) (hr : ∀ i, 0 < rate i) :
    0 < avgRate pEnv rate := add_pos (mul_pos (hp 0) (hr 0)) (mul_pos (hp 1) (hr 1))
/-- Nonnegativity of `avgRate pEnv rate` for nonnegative weights and rates. -/
theorem avgRate_nonneg {pEnv rate : Fin 2 → ℝ} (hp : ∀ i, 0 ≤ pEnv i) (hr : ∀ i, 0 ≤ rate i) :
    0 ≤ avgRate pEnv rate := add_nonneg (mul_nonneg (hp 0) (hr 0)) (mul_nonneg (hp 1) (hr 1))
/-- Explicit rational formula for `avgRate (ratioEnvMarginal C) rate` when `1 + C ≠ 0`. -/
theorem avgRate_ratioEnvMarginal {C : ℝ} (hC : 1 + C ≠ 0) (rate : Fin 2 → ℝ) :
    avgRate (ratioEnvMarginal C) rate = (rate 0 + C * rate 1) / (1 + C) := by
  rw [avgRate_def, ratioEnvMarginal_zero, ratioEnvMarginal_one, eq_div_iff hC]
  calc (1 / (1 + C) * rate 0 + C / (1 + C) * rate 1) * (1 + C)
      = (rate 0 + C * rate 1) / (1 + C) * (1 + C) := by ring
    _ = rate 0 + C * rate 1 := div_mul_cancel₀ _ hC

end TwoPhaseEnvironment

/-! ### 2. Countable-state two-phase birth-and-death global balance and Palm calculus -/

section CountableQueueAndPalm

/-- Global-balance stationarity predicate for a countable-state birth-and-death queue on
`Fin 2 × ℕ` with arrival rates `lam`, service rates `mu`, phase-switching rates `eta`, and
state-dependent joining strategy `a : Fin 2 → ℕ → ℝ`. -/
def IsTwoPhaseQueueStationary (lam mu eta : Fin 2 → ℝ) (a : Fin 2 → ℕ → ℝ)
    (p : Fin 2 → ℕ → ℝ) : Prop :=
  (∀ i n, 0 ≤ p i n) ∧ Summable (Function.uncurry p) ∧ (∑' x : Fin 2 × ℕ, p x.1 x.2 = 1) ∧
    (∀ i, (a i 0 * lam i + eta i) * p i 0 =
      mu i * p i 1 + eta (otherPhase i) * p (otherPhase i) 0) ∧
    (∀ i n, (a i (n + 1) * lam i + mu i + eta i) * p i (n + 1) =
      a i n * lam i * p i n + mu i * p i (n + 2) + eta (otherPhase i) * p (otherPhase i) (n + 1))

theorem isTwoPhaseQueueStationary_def (lam mu eta : Fin 2 → ℝ) (a : Fin 2 → ℕ → ℝ)
    (p : Fin 2 → ℕ → ℝ) :
    IsTwoPhaseQueueStationary lam mu eta a p ↔
      (∀ i n, 0 ≤ p i n) ∧ Summable (Function.uncurry p) ∧ (∑' x : Fin 2 × ℕ, p x.1 x.2 = 1) ∧
        (∀ i, (a i 0 * lam i + eta i) * p i 0 =
          mu i * p i 1 + eta (otherPhase i) * p (otherPhase i) 0) ∧
        (∀ i n, (a i (n + 1) * lam i + mu i + eta i) * p i (n + 1) =
          a i n * lam i * p i n + mu i * p i (n + 2) +
            eta (otherPhase i) * p (otherPhase i) (n + 1)) := Iff.rfl

@[simp, grind =] theorem isTwoPhaseQueueStationary_iff {lam mu eta : Fin 2 → ℝ}
    {a : Fin 2 → ℕ → ℝ} {p : Fin 2 → ℕ → ℝ} :
    IsTwoPhaseQueueStationary lam mu eta a p ↔
      (∀ i n, 0 ≤ p i n) ∧ Summable (Function.uncurry p) ∧ (∑' x : Fin 2 × ℕ, p x.1 x.2 = 1) ∧
        (∀ i, (a i 0 * lam i + eta i) * p i 0 =
          mu i * p i 1 + eta (otherPhase i) * p (otherPhase i) 0) ∧
        (∀ i n, (a i (n + 1) * lam i + mu i + eta i) * p i (n + 1) =
          a i n * lam i * p i n + mu i * p i (n + 2) +
            eta (otherPhase i) * p (otherPhase i) (n + 1)) := Iff.rfl

section StationaryConsequences

variable {lam mu eta : Fin 2 → ℝ} {a : Fin 2 → ℕ → ℝ} {p : Fin 2 → ℕ → ℝ}

/-- Pointwise nonnegativity of a stationary queue distribution. -/
theorem IsTwoPhaseQueueStationary.nonneg (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (i : Fin 2) (n : ℕ) : 0 ≤ p i n := hp.1 i n
/-- Joint summability of `Function.uncurry p` on `Fin 2 × ℕ`. -/
theorem IsTwoPhaseQueueStationary.summable_uncurry
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) : Summable (Function.uncurry p) := hp.2.1
/-- Total-mass normalization `∑' x : Fin 2 × ℕ, p x.1 x.2 = 1`. -/
theorem IsTwoPhaseQueueStationary.tsum_uncurry
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) : ∑' x : Fin 2 × ℕ, p x.1 x.2 = 1 := hp.2.2.1
/-- Boundary global balance equation at queue length `0` in phase `i`. -/
theorem IsTwoPhaseQueueStationary.balance_zero (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (i : Fin 2) :
    (a i 0 * lam i + eta i) * p i 0 = mu i * p i 1 + eta (otherPhase i) * p (otherPhase i) 0 :=
  hp.2.2.2.1 i
/-- Interior global balance equation at queue length `n + 1` in phase `i`. -/
theorem IsTwoPhaseQueueStationary.balance_succ (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (i : Fin 2) (n : ℕ) :
    (a i (n + 1) * lam i + mu i + eta i) * p i (n + 1) =
      a i n * lam i * p i n + mu i * p i (n + 2) +
        eta (otherPhase i) * p (otherPhase i) (n + 1) := hp.2.2.2.2 i n
/-- Summability of `p i` along queue levels for each phase `i : Fin 2`. -/
theorem IsTwoPhaseQueueStationary.summable_phase (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (i : Fin 2) : Summable (p i) :=
  hp.summable_uncurry.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
/-- Every stationary probability entry `p i n` is bounded above by `1`. -/
theorem IsTwoPhaseQueueStationary.le_one (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (i : Fin 2) (n : ℕ) : p i n ≤ 1 :=
  calc p i n = Function.uncurry p (i, n) := rfl
    _ ≤ ∑' x : Fin 2 × ℕ, Function.uncurry p x :=
        hp.summable_uncurry.le_tsum (i, n) fun x _ ↦ hp.nonneg x.1 x.2
    _ = 1 := hp.tsum_uncurry
/-- The two phase-marginal series sum to `1`: `(∑' n, p 0 n) + (∑' n, p 1 n) = 1`. -/
theorem IsTwoPhaseQueueStationary.tsum_add_tsum
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) : (∑' n, p 0 n) + (∑' n, p 1 n) = 1 := by
  have hprod := hp.summable_uncurry.tsum_prod
  simp only [Function.uncurry_apply_pair, tsum_fintype, Fin.sum_univ_two] at hprod
  exact hprod.symm.trans hp.tsum_uncurry

/-- Exact level-cut flux balance across the cut between queue lengths `n` and `n + 1`. -/
theorem IsTwoPhaseQueueStationary.level_balance (hp : IsTwoPhaseQueueStationary lam mu eta a p)
    (n : ℕ) : a 0 n * lam 0 * p 0 n + a 1 n * lam 1 * p 1 n =
      mu 0 * p 0 (n + 1) + mu 1 * p 1 (n + 1) := by
  induction n with
  | zero =>
    have b0 := hp.balance_zero 0; have b1 := hp.balance_zero 1
    simp only [otherPhase_zero, otherPhase_one] at b0 b1; linarith
  | succ n ih =>
    have b0 := hp.balance_succ 0 n; have b1 := hp.balance_succ 1 n
    simp only [otherPhase_zero, otherPhase_one] at b0 b1; linarith

/-- Telescoped phase-switch flux identity on `{0, ..., n}` for an arbitrary phase `i : Fin 2`. -/
theorem IsTwoPhaseQueueStationary.prefix_switch_balance_phase
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) (i : Fin 2) (n : ℕ) :
    eta i * (∑ k ∈ range (n + 1), p i k) -
        eta (otherPhase i) * (∑ k ∈ range (n + 1), p (otherPhase i) k) =
      mu i * p i (n + 1) - a i n * lam i * p i n := by
  induction n with
  | zero => have b0 := hp.balance_zero i; rw [range_one, sum_singleton, sum_singleton]; linarith
  | succ n ih =>
    have bs := hp.balance_succ i n
    rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]; linarith

/-- Telescoped phase-switch flux identity on `{0, ..., n}` between phases `0` and `1`. -/
theorem IsTwoPhaseQueueStationary.prefix_switch_balance
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) (n : ℕ) :
    eta 0 * (∑ k ∈ range (n + 1), p 0 k) - eta 1 * (∑ k ∈ range (n + 1), p 1 k) =
      mu 0 * p 0 (n + 1) - a 0 n * lam 0 * p 0 n := hp.prefix_switch_balance_phase 0 n

/-- Pointwise bound on the phase-switching flux discrepancy `|eta 0 * p 0 n - eta 1 * p 1 n|`
under a uniform bound `|a 0 n| ≤ M`. -/
theorem IsTwoPhaseQueueStationary.abs_phase_switch_diff_le
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) {M : ℝ} (ha : ∀ n, |a 0 n| ≤ M)
    (hlam : 0 ≤ lam 0) (hmu : 0 ≤ mu 0) (n : ℕ) :
    |eta 0 * p 0 n - eta 1 * p 1 n| ≤ 2 * (M * lam 0 + mu 0) := by
  have hM : 0 ≤ M := (abs_nonneg (a 0 0)).trans (ha 0)
  have hterm_a (k : ℕ) : |a 0 k * lam 0 * p 0 k| ≤ M * lam 0 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (hp.nonneg 0 k)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha k) hlam)
      (hp.nonneg 0 k)).trans ((mul_le_mul_of_nonneg_left (hp.le_one 0 k)
        (mul_nonneg hM hlam)).trans_eq (mul_one _))
  have hterm_mu (k : ℕ) : |mu 0 * p 0 k| ≤ mu 0 := by
    rw [abs_mul, abs_of_nonneg hmu, abs_of_nonneg (hp.nonneg 0 k)]
    exact (mul_le_mul_of_nonneg_left (hp.le_one 0 k) hmu).trans_eq (mul_one _)
  cases n with
  | zero =>
    have b0 := hp.balance_zero 0; rw [otherPhase_zero] at b0
    rw [show eta 0 * p 0 0 - eta 1 * p 1 0 = mu 0 * p 0 1 - a 0 0 * lam 0 * p 0 0 by linarith]
    exact (abs_sub _ _).trans ((add_le_add (hterm_mu 1) (hterm_a 0)).trans
      (by linarith [mul_nonneg hM hlam]))
  | succ k =>
    have bs := hp.balance_succ 0 k; rw [otherPhase_zero] at bs
    rw [show eta 0 * p 0 (k + 1) - eta 1 * p 1 (k + 1) =
      (a 0 k * lam 0 * p 0 k - a 0 (k + 1) * lam 0 * p 0 (k + 1)) +
        (mu 0 * p 0 (k + 2) - mu 0 * p 0 (k + 1)) by linarith]
    exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans
      ((add_le_add (add_le_add (hterm_a k) (hterm_a (k + 1)))
        (add_le_add (hterm_mu (k + 2)) (hterm_mu (k + 1)))).trans_eq (by ring)))

/-- Exact stationary phase marginal theorem: when `eta 0 + eta 1 ≠ 0` and `a 0` is bounded, the
marginal probability of phase `i` equals `twoPhaseEnvMarginal eta i`. -/
theorem IsTwoPhaseQueueStationary.tsum_eq_twoPhaseEnvMarginal
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) (heta : eta 0 + eta 1 ≠ 0)
    (ha_bdd : ∃ M, ∀ n, |a 0 n| ≤ M) (i : Fin 2) : ∑' n, p i n = twoPhaseEnvMarginal eta i := by
  obtain ⟨M, hM⟩ := ha_bdd
  have hp0_zero : Tendsto (p 0) atTop (𝓝 0) := (hp.summable_phase 0).tendsto_atTop_zero
  have hp0_shift : Tendsto (fun n ↦ p 0 (n + 1)) atTop (𝓝 0) :=
    hp0_zero.comp (tendsto_add_atTop_nat 1)
  have hp0_succ_zero : Tendsto (fun n ↦ mu 0 * p 0 (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hp0_shift
  have ha_zero : Tendsto (fun n ↦ a 0 n * lam 0 * p 0 n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := M * |lam 0|)).mul hp0_zero)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp.nonneg 0 n)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM n) (abs_nonneg (lam 0))) (hp.nonneg 0 n)
  have hrhs : Tendsto (fun n ↦ mu 0 * p 0 (n + 1) - a 0 n * lam 0 * p 0 n) atTop (𝓝 0) := by
    simpa only [sub_zero] using hp0_succ_zero.sub ha_zero
  have hsum0 : Tendsto (fun n ↦ ∑ k ∈ range (n + 1), p 0 k) atTop (𝓝 (∑' k, p 0 k)) :=
    (hp.summable_phase 0).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsum1 : Tendsto (fun n ↦ ∑ k ∈ range (n + 1), p 1 k) atTop (𝓝 (∑' k, p 1 k)) :=
    (hp.summable_phase 1).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hbal_eq : eta 0 * (∑' k, p 0 k) - eta 1 * (∑' k, p 1 k) = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds.mul hsum0).sub (tendsto_const_nhds.mul hsum1))
      (by simpa only [hp.prefix_switch_balance] using hrhs)
  let pEnv : Fin 2 → ℝ := fun j ↦ ∑' n, p j n
  have hvec : pEnv ᵥ* twoPhaseEnvGen eta = 0 := by
    ext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
      simp only [pEnv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoPhaseEnvGen_apply,
        ↓reduceIte, one_ne_zero, zero_ne_one, Pi.zero_apply] <;> linarith
  have htot : ∑ j, pEnv j = 1 := by rw [Fin.sum_univ_two]; exact hp.tsum_add_tsum
  exact congr_fun (eq_twoPhaseEnvMarginal_of_vecMul_eq_zero hvec htot heta) i

/-- Downward closure of the Palm arrival-rate support: when arrival and service rates are strictly
positive, positivity of `lam 0 * p 0 n + lam 1 * p 1 n` propagates downward to every `m ≤ n`. -/
theorem IsTwoPhaseQueueStationary.palm_denom_pos_of_le
    (hp : IsTwoPhaseQueueStationary lam mu eta a p) (hlam : ∀ i, 0 < lam i)
    (hmu : ∀ i, 0 < mu i) {m n : ℕ} (hmn : m ≤ n)
    (hn : 0 < lam 0 * p 0 n + lam 1 * p 1 n) : 0 < lam 0 * p 0 m + lam 1 * p 1 m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    refine ih ?_; by_contra hle; push Not at hle
    have hp_z (i : Fin 2) : p i (m + d) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right
        (by rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
          linarith [mul_nonneg (hlam 0).le (hp.nonneg 0 (m + d)),
            mul_nonneg (hlam 1).le (hp.nonneg 1 (m + d))]) (hlam i)) (hp.nonneg i (m + d))
    have hbal := hp.level_balance (m + d)
    rw [hp_z 0, hp_z 1, mul_zero, mul_zero, add_zero] at hbal
    have hq_z (i : Fin 2) : p i (m + d + 1) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right
        (by rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
          linarith [mul_nonneg (hmu 0).le (hp.nonneg 0 (m + d + 1)),
            mul_nonneg (hmu 1).le (hp.nonneg 1 (m + d + 1))]) (hmu i)) (hp.nonneg i (m + d + 1))
    rw [← Nat.add_assoc, hq_z 0, hq_z 1] at hn; linarith

end StationaryConsequences

section PalmDistributions

/-- Joint Palm probability `λ_i p_{i, n} / (pEnv_0 λ_0 + pEnv_1 λ_1)` of observing phase `i` and
queue length `n` upon an arrival epoch. -/
noncomputable def twoPhasePalmDist (lam pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (i : Fin 2) (n : ℕ) : ℝ := lam i * p i n / avgRate pEnv lam
theorem twoPhasePalmDist_def (lam pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    twoPhasePalmDist lam pEnv p = fun i n ↦ lam i * p i n / avgRate pEnv lam := rfl
@[simp, grind =] theorem twoPhasePalmDist_apply (lam pEnv : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (i : Fin 2) (n : ℕ) : twoPhasePalmDist lam pEnv p i n = lam i * p i n / avgRate pEnv lam := rfl

/-- Marginal Palm probability `λ_i pEnv_i / (pEnv_0 λ_0 + pEnv_1 λ_1)` of observing environment
phase `i` upon an arrival epoch. -/
noncomputable def twoPhasePalmPhaseMarginal (lam pEnv : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  lam i * pEnv i / avgRate pEnv lam
theorem twoPhasePalmPhaseMarginal_def (lam pEnv : Fin 2 → ℝ) :
    twoPhasePalmPhaseMarginal lam pEnv = fun i ↦ lam i * pEnv i / avgRate pEnv lam := rfl
@[simp, grind =] theorem twoPhasePalmPhaseMarginal_apply (lam pEnv : Fin 2 → ℝ) (i : Fin 2) :
    twoPhasePalmPhaseMarginal lam pEnv i = lam i * pEnv i / avgRate pEnv lam := rfl

/-- Posterior Palm probability `λ_i p_{i, n} / (λ_0 p_{0, n} + λ_1 p_{1, n})` of phase `i` given
that an arriving customer observes queue length `n`. -/
noncomputable def twoPhasePalmPosterior (lam : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (i : Fin 2) (n : ℕ) : ℝ := lam i * p i n / (lam 0 * p 0 n + lam 1 * p 1 n)
theorem twoPhasePalmPosterior_def (lam : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ) :
    twoPhasePalmPosterior lam p = fun i n ↦ lam i * p i n / (lam 0 * p 0 n + lam 1 * p 1 n) := rfl
@[simp, grind =] theorem twoPhasePalmPosterior_apply (lam : Fin 2 → ℝ) (p : Fin 2 → ℕ → ℝ)
    (i : Fin 2) (n : ℕ) :
    twoPhasePalmPosterior lam p i n = lam i * p i n / (lam 0 * p 0 n + lam 1 * p 1 n) := rfl

variable {lam pEnv : Fin 2 → ℝ} {p : Fin 2 → ℕ → ℝ}

/-- Pointwise nonnegativity of `twoPhasePalmDist`. -/
theorem twoPhasePalmDist_nonneg (hlam : ∀ i, 0 ≤ lam i) (hpEnv : ∀ i, 0 ≤ pEnv i)
    (hp : ∀ i n, 0 ≤ p i n) (i : Fin 2) (n : ℕ) : 0 ≤ twoPhasePalmDist lam pEnv p i n :=
  div_nonneg (mul_nonneg (hlam i) (hp i n)) (avgRate_nonneg hpEnv hlam)
/-- Pointwise nonnegativity of `twoPhasePalmPhaseMarginal`. -/
theorem twoPhasePalmPhaseMarginal_nonneg (hlam : ∀ i, 0 ≤ lam i) (hpEnv : ∀ i, 0 ≤ pEnv i)
    (i : Fin 2) : 0 ≤ twoPhasePalmPhaseMarginal lam pEnv i :=
  div_nonneg (mul_nonneg (hlam i) (hpEnv i)) (avgRate_nonneg hpEnv hlam)
/-- Pointwise nonnegativity of `twoPhasePalmPosterior`. -/
theorem twoPhasePalmPosterior_nonneg (hlam : ∀ i, 0 ≤ lam i) (hp : ∀ i n, 0 ≤ p i n)
    (i : Fin 2) (n : ℕ) : 0 ≤ twoPhasePalmPosterior lam p i n :=
  div_nonneg (mul_nonneg (hlam i) (hp i n))
    (add_nonneg (mul_nonneg (hlam 0) (hp 0 n)) (mul_nonneg (hlam 1) (hp 1 n)))
/-- Summability of `twoPhasePalmDist lam pEnv p i` along queue levels from `Summable (p i)`. -/
theorem summable_twoPhasePalmDist {i : Fin 2} (hp : Summable (p i)) :
    Summable (twoPhasePalmDist lam pEnv p i) := by
  have heq : twoPhasePalmDist lam pEnv p i = fun n ↦ (lam i / avgRate pEnv lam) * p i n := by
    ext n; rw [twoPhasePalmDist_apply, div_mul_eq_mul_div]
  rw [heq]; exact hp.mul_left _
/-- Joint summability of `Function.uncurry (twoPhasePalmDist lam pEnv p)` on `Fin 2 × ℕ`. -/
theorem summable_uncurry_twoPhasePalmDist (lam pEnv : Fin 2 → ℝ)
    (hp : Summable (Function.uncurry p)) :
    Summable (Function.uncurry (twoPhasePalmDist lam pEnv p)) := by
  let g := twoPhasePalmDist lam pEnv p
  have hfiber (i : Fin 2) : Summable (fun x : Fin 2 × ℕ ↦ if x.1 = i then g i x.2 else 0) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hinj.summable_iff (fun x hx ↦ ite_eq_right fun h ↦ hx ⟨x.2, Prod.ext h.symm rfl⟩)]
    have hcomp : ((fun x : Fin 2 × ℕ ↦ if x.1 = i then g i x.2 else 0) ∘ fun n ↦ (i, n)) = g i := by
      ext n; simp
    rw [hcomp]; exact summable_twoPhasePalmDist (hp.comp_injective hinj)
  have hdecomp : Function.uncurry g =
      (fun x : Fin 2 × ℕ ↦ if x.1 = 0 then g 0 x.2 else 0) +
        (fun x : Fin 2 × ℕ ↦ if x.1 = 1 then g 1 x.2 else 0) := by
    ext ⟨i, n⟩; rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp
  rw [hdecomp]; exact (hfiber 0).add (hfiber 1)

/-- Summing `twoPhasePalmDist lam pEnv p i n` over `n` yields `twoPhasePalmPhaseMarginal`. -/
theorem tsum_twoPhasePalmDist (lam pEnv : Fin 2 → ℝ) {i : Fin 2} (hpEnv : ∑' n, p i n = pEnv i) :
    ∑' n, twoPhasePalmDist lam pEnv p i n = twoPhasePalmPhaseMarginal lam pEnv i := by
  have heq : (fun n ↦ twoPhasePalmDist lam pEnv p i n) =
      fun n ↦ (lam i / avgRate pEnv lam) * p i n := by
    ext n; rw [twoPhasePalmDist_apply, div_mul_eq_mul_div]
  rw [heq, tsum_mul_left, hpEnv, div_mul_eq_mul_div, twoPhasePalmPhaseMarginal_apply]
/-- `twoPhasePalmPhaseMarginal lam pEnv` sums to `1` over `Fin 2` when `avgRate pEnv lam ≠ 0`. -/
theorem sum_twoPhasePalmPhaseMarginal (havg : avgRate pEnv lam ≠ 0) :
    ∑ i, twoPhasePalmPhaseMarginal lam pEnv i = 1 := by
  rw [Fin.sum_univ_two, twoPhasePalmPhaseMarginal_apply, twoPhasePalmPhaseMarginal_apply,
    ← add_div, mul_comm (lam 0), mul_comm (lam 1), ← avgRate_def]
  exact div_self havg
/-- Total-mass normalization of `twoPhasePalmDist` over `Fin 2 × ℕ`. -/
theorem tsum_uncurry_twoPhasePalmDist (hp : Summable (Function.uncurry p))
    (hpEnv : ∀ i, ∑' n, p i n = pEnv i) (havg : avgRate pEnv lam ≠ 0) :
    ∑' x : Fin 2 × ℕ, twoPhasePalmDist lam pEnv p x.1 x.2 = 1 := by
  have hsum := (summable_uncurry_twoPhasePalmDist lam pEnv hp).tsum_prod
  simp only [Function.uncurry_apply_pair, tsum_fintype] at hsum
  change ∑' x : Fin 2 × ℕ, Function.uncurry (twoPhasePalmDist lam pEnv p) x = 1
  rw [hsum, sum_congr rfl fun i _ ↦ tsum_twoPhasePalmDist lam pEnv (hpEnv i)]
  exact sum_twoPhasePalmPhaseMarginal havg
/-- The Palm posterior weights at level `n` sum to `1` when `lam 0 * p 0 n + lam 1 * p 1 n ≠ 0`. -/
theorem twoPhasePalmPosterior_zero_add_one {n : ℕ} (hdenom : lam 0 * p 0 n + lam 1 * p 1 n ≠ 0) :
    twoPhasePalmPosterior lam p 0 n + twoPhasePalmPosterior lam p 1 n = 1 := by
  rw [twoPhasePalmPosterior_apply, twoPhasePalmPosterior_apply, ← add_div]; exact div_self hdenom
/-- Finite-sum form of normalization for `twoPhasePalmPosterior` at queue length `n`. -/
theorem sum_twoPhasePalmPosterior {n : ℕ} (hdenom : lam 0 * p 0 n + lam 1 * p 1 n ≠ 0) :
    ∑ i, twoPhasePalmPosterior lam p i n = 1 := by
  rw [Fin.sum_univ_two]; exact twoPhasePalmPosterior_zero_add_one hdenom
/-- Bayes conditioning identity expressing `twoPhasePalmPosterior` from `twoPhasePalmDist`. -/
theorem twoPhasePalmPosterior_eq_div_sum_palm (p : Fin 2 → ℕ → ℝ) (i : Fin 2) (n : ℕ)
    (havg : avgRate pEnv lam ≠ 0) :
    twoPhasePalmPosterior lam p i n = twoPhasePalmDist lam pEnv p i n /
      (twoPhasePalmDist lam pEnv p 0 n + twoPhasePalmDist lam pEnv p 1 n) := by
  rw [twoPhasePalmDist_apply, twoPhasePalmDist_apply, twoPhasePalmDist_apply, ← add_div,
    div_div_div_cancel_right₀ havg, twoPhasePalmPosterior_apply]
/-- Conditional PASTA given the environment phase: conditioning the joint Palm distribution on
environment phase `i` cancels `lam i` and `avgRate pEnv lam`, yielding `p i n / pEnv i`. -/
theorem twoPhasePalmDist_div_phaseMarginal (p : Fin 2 → ℕ → ℝ) {i : Fin 2} (n : ℕ)
    (hlam : lam i ≠ 0) (hpEnv : pEnv i ≠ 0) (havg : avgRate pEnv lam ≠ 0) :
    twoPhasePalmDist lam pEnv p i n / twoPhasePalmPhaseMarginal lam pEnv i = p i n / pEnv i := by
  have hmarg_ne : twoPhasePalmPhaseMarginal lam pEnv i ≠ 0 :=
    div_ne_zero (mul_ne_zero hlam hpEnv) havg
  rw [div_eq_div_iff hmarg_ne hpEnv, twoPhasePalmDist_apply, twoPhasePalmPhaseMarginal_apply]; ring

end PalmDistributions

end CountableQueueAndPalm

/-! ### 3. Finite-buffer two-phase queue and singular-perturbation limits -/

section FiniteBufferAndPerturbations

/-- Truncated geometric distribution on `{0, ..., nBar}` with traffic ratio `ρ`, extended by `0`
for `n > nBar`. -/
noncomputable def truncGeomDist (ρ : ℝ) (nBar n : ℕ) : ℝ :=
  if n ≤ nBar then ρ ^ n / ∑ k ∈ range (nBar + 1), ρ ^ k else 0
theorem truncGeomDist_def (ρ : ℝ) (nBar n : ℕ) :
    truncGeomDist ρ nBar n = if n ≤ nBar then ρ ^ n / ∑ k ∈ range (nBar + 1), ρ ^ k else 0 := rfl
@[simp, grind =] theorem truncGeomDist_of_le (ρ : ℝ) {nBar n : ℕ} (hn : n ≤ nBar) :
    truncGeomDist ρ nBar n = ρ ^ n / ∑ k ∈ range (nBar + 1), ρ ^ k := ite_eq_left hn
@[simp, grind =] theorem truncGeomDist_of_gt (ρ : ℝ) {nBar n : ℕ} (hn : nBar < n) :
    truncGeomDist ρ nBar n = 0 := ite_eq_right (not_le.mpr hn)
/-- Closed-form geometric-series evaluation `(1 - ρ) / (1 - ρ ^ (nBar + 1)) * ρ ^ n` of
`truncGeomDist ρ nBar n` when `ρ ≠ 1` and `n ≤ nBar`. -/
theorem truncGeomDist_eq_div_of_ne_one {ρ : ℝ} (hρ : ρ ≠ 1) {nBar n : ℕ} (hn : n ≤ nBar) :
    truncGeomDist ρ nBar n = (1 - ρ) / (1 - ρ ^ (nBar + 1)) * ρ ^ n := by
  rw [truncGeomDist_of_le ρ hn, geom_sum_eq hρ,
    show (ρ ^ (nBar + 1) - 1) / (ρ - 1) = (1 - ρ ^ (nBar + 1)) / (1 - ρ) by
      rw [show ρ ^ (nBar + 1) - 1 = -(1 - ρ ^ (nBar + 1)) by ring,
        show ρ - 1 = -(1 - ρ) by ring, neg_div_neg_eq], div_div_eq_mul_div]; ring
/-- At unit traffic ratio `ρ = 1`, `truncGeomDist 1 nBar n` is `(nBar + 1 : ℝ)⁻¹` for `n ≤ nBar`.
-/
theorem truncGeomDist_one {nBar n : ℕ} (hn : n ≤ nBar) :
    truncGeomDist 1 nBar n = (nBar + 1 : ℝ)⁻¹ := by rw [truncGeomDist_of_le 1 hn]; simp [one_div]

/-- Truncated strategy-weighted product-form distribution on `{0, ..., nBar}` proportional to
`ρ ^ n * ∏ k ∈ range n, a k`, extended by `0` for `n > nBar`. -/
noncomputable def truncStrategyProdDist (ρ : ℝ) (a : ℕ → ℝ) (nBar n : ℕ) : ℝ :=
  if n ≤ nBar then
    (ρ ^ n * ∏ k ∈ range n, a k) / ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k)
  else 0
theorem truncStrategyProdDist_def (ρ : ℝ) (a : ℕ → ℝ) (nBar n : ℕ) :
    truncStrategyProdDist ρ a nBar n = if n ≤ nBar then
      (ρ ^ n * ∏ k ∈ range n, a k) / ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k)
    else 0 := rfl
@[simp, grind =] theorem truncStrategyProdDist_of_le (ρ : ℝ) (a : ℕ → ℝ) {nBar n : ℕ}
    (hn : n ≤ nBar) : truncStrategyProdDist ρ a nBar n =
      (ρ ^ n * ∏ k ∈ range n, a k) / ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k) :=
  ite_eq_left hn
@[simp, grind =] theorem truncStrategyProdDist_of_gt (ρ : ℝ) (a : ℕ → ℝ) {nBar n : ℕ}
    (hn : nBar < n) : truncStrategyProdDist ρ a nBar n = 0 := ite_eq_right (not_le.mpr hn)

private lemma sum_strategyProd_pos_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {a : ℕ → ℝ} {nBar : ℕ}
    (ha : ∀ k < nBar, 0 ≤ a k) :
    0 < ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k) := by
  have hnn : ∀ m ∈ range (nBar + 1), 0 ≤ ρ ^ m * ∏ k ∈ range m, a k := fun m hm ↦
    mul_nonneg (pow_nonneg hρ m) (prod_nonneg fun k hk ↦
      ha k (lt_of_lt_of_le (mem_range.mp hk) (Nat.lt_succ_iff.mp (mem_range.mp hm))))
  have h0 : (1 : ℝ) ≤ ∑ m ∈ range (nBar + 1), (ρ ^ m * ∏ k ∈ range m, a k) := by
    simpa using single_le_sum hnn (mem_range.mpr (Nat.succ_pos nBar))
  linarith

private lemma sum_geom_pos_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (nBar : ℕ) :
    0 < ∑ k ∈ range (nBar + 1), ρ ^ k := by
  simpa using sum_strategyProd_pos_of_nonneg hρ (a := fun _ ↦ 1) (nBar := nBar)
    fun _ _ ↦ zero_le_one

/-- Under a pure threshold policy (`∀ k < nBar, a k = 1`), `truncStrategyProdDist` equals
`truncGeomDist`. -/
theorem truncStrategyProdDist_eq_truncGeomDist (ρ : ℝ) {a : ℕ → ℝ} {nBar : ℕ}
    (ha : ∀ k < nBar, a k = 1) (n : ℕ) :
    truncStrategyProdDist ρ a nBar n = truncGeomDist ρ nBar n := by
  rw [truncStrategyProdDist_def, truncGeomDist_def]
  have hprod (m : ℕ) (hm : m ≤ nBar) : ∏ k ∈ range m, a k = 1 :=
    prod_eq_one fun k hk ↦ ha k (lt_of_lt_of_le (mem_range.mp hk) hm)
  split_ifs with hn
  · rw [hprod n hn, mul_one]; congr 1
    exact sum_congr rfl fun m hm ↦ by
      rw [hprod m (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_one]
  · rfl
/-- Nonnegativity of `truncStrategyProdDist ρ a nBar n` for `0 ≤ ρ` and `∀ k < nBar, 0 ≤ a k`. -/
theorem truncStrategyProdDist_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {a : ℕ → ℝ} {nBar : ℕ}
    (ha : ∀ k < nBar, 0 ≤ a k) (n : ℕ) : 0 ≤ truncStrategyProdDist ρ a nBar n := by
  rw [truncStrategyProdDist_def]; split_ifs with hn
  · exact div_nonneg (mul_nonneg (pow_nonneg hρ n)
        (prod_nonneg fun k hk ↦ ha k (lt_of_lt_of_le (mem_range.mp hk) hn)))
      (sum_strategyProd_pos_of_nonneg hρ ha).le
  · exact le_rfl
/-- Strict positivity of `truncStrategyProdDist ρ a nBar n` on `{0, ..., nBar}`. -/
theorem truncStrategyProdDist_pos {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℝ} {nBar n : ℕ}
    (ha : ∀ k < nBar, 0 < a k) (hn : n ≤ nBar) : 0 < truncStrategyProdDist ρ a nBar n := by
  rw [truncStrategyProdDist_of_le ρ a hn]
  exact div_pos
    (mul_pos (pow_pos hρ n) (prod_pos fun k hk ↦ ha k (lt_of_lt_of_le (mem_range.mp hk) hn)))
    (sum_strategyProd_pos_of_nonneg hρ.le fun k hk ↦ (ha k hk).le)
/-- Normalization of `truncStrategyProdDist ρ a nBar` over `range (nBar + 1)`. -/
theorem sum_truncStrategyProdDist {ρ : ℝ} (hρ : 0 ≤ ρ) {a : ℕ → ℝ} {nBar : ℕ}
    (ha : ∀ k < nBar, 0 ≤ a k) :
    ∑ n ∈ range (nBar + 1), truncStrategyProdDist ρ a nBar n = 1 := by
  rw [sum_congr rfl fun n hn ↦
      truncStrategyProdDist_of_le ρ a (Nat.lt_succ_iff.mp (mem_range.mp hn)),
    ← sum_div, div_self (sum_strategyProd_pos_of_nonneg hρ ha).ne']
/-- Nonnegativity of `truncGeomDist ρ nBar n` for `0 ≤ ρ`. -/
theorem truncGeomDist_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (nBar n : ℕ) : 0 ≤ truncGeomDist ρ nBar n := by
  rw [← truncStrategyProdDist_eq_truncGeomDist ρ (a := fun _ ↦ 1) (fun _ _ ↦ rfl) n]
  exact truncStrategyProdDist_nonneg hρ (fun _ _ ↦ zero_le_one) n
/-- Strict positivity of `truncGeomDist ρ nBar n` on `{0, ..., nBar}` for `0 < ρ`. -/
theorem truncGeomDist_pos {ρ : ℝ} (hρ : 0 < ρ) {nBar n : ℕ} (hn : n ≤ nBar) :
    0 < truncGeomDist ρ nBar n := by
  rw [← truncStrategyProdDist_eq_truncGeomDist ρ (a := fun _ ↦ 1) (fun _ _ ↦ rfl) n]
  exact truncStrategyProdDist_pos hρ (fun _ _ ↦ one_pos) hn
/-- Normalization of `truncGeomDist ρ nBar` over `range (nBar + 1)` for `0 ≤ ρ`. -/
theorem sum_truncGeomDist {ρ : ℝ} (hρ : 0 ≤ ρ) (nBar : ℕ) :
    ∑ n ∈ range (nBar + 1), truncGeomDist ρ nBar n = 1 := by
  simp_rw [← truncStrategyProdDist_eq_truncGeomDist ρ (a := fun _ ↦ 1)
    (nBar := nBar) (fun _ _ ↦ rfl)]
  exact sum_truncStrategyProdDist hρ fun _ _ ↦ zero_le_one

/-- Infinitesimal generator matrix of the finite-buffer two-phase queue on
`Fin 2 × Fin (nBar + 1)` with arrival rates `lam`, service rates `mu`, phase-switching rates
`eta`, and joining probabilities `a`. -/
def twoPhaseFinBufferGen (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ) :
    Matrix (Fin 2 × Fin (nBar + 1)) (Fin 2 × Fin (nBar + 1)) ℝ :=
  Matrix.of fun x y ↦
    if y = x then
      -((if x.2.val < nBar then a x.2.val * lam x.1 else 0) +
        (if 0 < x.2.val then mu x.1 else 0) + eta x.1)
    else if y.1 = x.1 ∧ y.2.val = x.2.val + 1 then a x.2.val * lam x.1
    else if y.1 = x.1 ∧ x.2.val = y.2.val + 1 then mu x.1
    else if y.1 = otherPhase x.1 ∧ y.2 = x.2 then eta x.1
    else 0
theorem twoPhaseFinBufferGen_def (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ) :
    twoPhaseFinBufferGen lam mu eta a nBar = Matrix.of fun x y ↦
      if y = x then
        -((if x.2.val < nBar then a x.2.val * lam x.1 else 0) +
          (if 0 < x.2.val then mu x.1 else 0) + eta x.1)
      else if y.1 = x.1 ∧ y.2.val = x.2.val + 1 then a x.2.val * lam x.1
      else if y.1 = x.1 ∧ x.2.val = y.2.val + 1 then mu x.1
      else if y.1 = otherPhase x.1 ∧ y.2 = x.2 then eta x.1
      else 0 := rfl
@[simp, grind =] theorem twoPhaseFinBufferGen_apply (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (nBar : ℕ) (x y : Fin 2 × Fin (nBar + 1)) :
    twoPhaseFinBufferGen lam mu eta a nBar x y =
      if y = x then
        -((if x.2.val < nBar then a x.2.val * lam x.1 else 0) +
          (if 0 < x.2.val then mu x.1 else 0) + eta x.1)
      else if y.1 = x.1 ∧ y.2.val = x.2.val + 1 then a x.2.val * lam x.1
      else if y.1 = x.1 ∧ x.2.val = y.2.val + 1 then mu x.1
      else if y.1 = otherPhase x.1 ∧ y.2 = x.2 then eta x.1
      else 0 := rfl

private lemma twoPhaseFinBufferGen_same_phase (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ)
    (i : Fin 2) (m l : Fin (nBar + 1)) :
    twoPhaseFinBufferGen lam mu eta a nBar (i, m) (i, l) =
      (if l = m then -((if m.val < nBar then a m.val * lam i else 0) +
        (if 0 < m.val then mu i else 0) + eta i) else 0) +
      (if l.val = m.val + 1 then a m.val * lam i else 0) +
      (if m.val = l.val + 1 then mu i else 0) := by
  rw [twoPhaseFinBufferGen_apply]
  rcases eq_or_ne l m with rfl | hlm
  · have hne1 : ¬ l.val = l.val + 1 := by omega
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne1, ite_eq_right hne1, add_zero, add_zero]
  · rw [ite_eq_right (fun h ↦ hlm (Prod.mk.inj h).2), ite_eq_right hlm, zero_add]
    by_cases hup : l.val = m.val + 1
    · rw [ite_eq_left ⟨rfl, hup⟩, ite_eq_left hup, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (fun h ↦ hup h.2), ite_eq_right hup, zero_add]
      by_cases hdn : m.val = l.val + 1
      · rw [ite_eq_left ⟨rfl, hdn⟩, ite_eq_left hdn]
      · rw [ite_eq_right (fun h ↦ hdn h.2), ite_eq_right hdn,
          ite_eq_right (fun h ↦ (otherPhase_ne_self i).symm h.1)]

private lemma twoPhaseFinBufferGen_otherPhase (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ)
    (i : Fin 2) (m l : Fin (nBar + 1)) :
    twoPhaseFinBufferGen lam mu eta a nBar (i, m) (otherPhase i, l) =
      if l = m then eta i else 0 := by
  rw [twoPhaseFinBufferGen_apply]; have hne : otherPhase i ≠ i := otherPhase_ne_self i
  simp [show (otherPhase i, l) ≠ (i, m) from fun h ↦ hne (Prod.mk.inj h).1, hne]

private lemma sum_fin_ite_succ {nBar : ℕ} (f : Fin (nBar + 1) → ℝ) (m : Fin (nBar + 1)) :
    (∑ l : Fin (nBar + 1), if l.val = m.val + 1 then f l else 0) =
      if hm : m.val < nBar then f ⟨m.val + 1, Nat.succ_lt_succ hm⟩ else 0 := by
  by_cases hm : m.val < nBar
  · rw [dite_eq_left hm, Fintype.sum_eq_single ⟨m.val + 1, Nat.succ_lt_succ hm⟩
      fun l hl ↦ ite_eq_right fun hv ↦ hl (Fin.ext hv), ite_eq_left rfl]
  · rw [dite_eq_right hm]; exact sum_eq_zero fun l _ ↦ ite_eq_right (by have := l.isLt; omega)

private lemma sum_fin_ite_pred {nBar : ℕ} (f : Fin (nBar + 1) → ℝ) (m : Fin (nBar + 1)) :
    (∑ l : Fin (nBar + 1), if m.val = l.val + 1 then f l else 0) =
      if hm0 : 0 < m.val then f ⟨m.val - 1, by have := m.isLt; omega⟩ else 0 := by
  by_cases hm0 : 0 < m.val
  · rw [dite_eq_left hm0, Fintype.sum_eq_single ⟨m.val - 1, by have := m.isLt; omega⟩
      fun l hl ↦ ite_eq_right fun hv ↦ hl (Fin.ext (by dsimp only; omega)),
      ite_eq_left (by dsimp only; omega)]
  · rw [dite_eq_right hm0]; exact sum_eq_zero fun l _ ↦ ite_eq_right (by omega)

/-- When arrival, service, phase-switching, and interior joining rates are nonnegative,
`twoPhaseFinBufferGen lam mu eta a nBar` is a conservative Markov generator. -/
theorem isMarkovGenerator_twoPhaseFinBufferGen {lam mu eta : Fin 2 → ℝ} {a : ℕ → ℝ} {nBar : ℕ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 ≤ mu i) (heta : ∀ i, 0 ≤ eta i)
    (ha : ∀ k < nBar, 0 ≤ a k) : (twoPhaseFinBufferGen lam mu eta a nBar).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun x y hxy ↦ ?_, fun ⟨i, m⟩ ↦ ?_⟩
  · rw [twoPhaseFinBufferGen_apply, ite_eq_right hxy.symm]; split_ifs
    · exact mul_nonneg (ha x.2.val (by have := y.2.isLt; omega)) (hlam x.1)
    · exact hmu x.1
    · exact heta x.1
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_fin_two_eq_add_otherPhase _ i]
    simp_rw [twoPhaseFinBufferGen_same_phase, twoPhaseFinBufferGen_otherPhase, sum_add_distrib,
      sum_ite_eq', sum_fin_ite_succ (fun _ ↦ a m.val * lam i) m,
      sum_fin_ite_pred (fun _ ↦ mu i) m, dite_eq_ite]
    simp only [mem_univ, ↓reduceIte]; ring

private lemma vecMul_twoPhaseFinBufferGen_apply (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ)
    (π : Fin 2 × Fin (nBar + 1) → ℝ) (i : Fin 2) (l : Fin (nBar + 1)) :
    (π ᵥ* twoPhaseFinBufferGen lam mu eta a nBar) (i, l) =
      -((if l.val < nBar then a l.val * lam i else 0) +
          (if 0 < l.val then mu i else 0) + eta i) * π (i, l) +
        (if hl0 : 0 < l.val then
          a (l.val - 1) * lam i * π (i, ⟨l.val - 1, by have := l.isLt; omega⟩) else 0) +
        (if hln : l.val < nBar then mu i * π (i, ⟨l.val + 1, Nat.succ_lt_succ hln⟩) else 0) +
        eta (otherPhase i) * π (otherPhase i, l) := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, sum_fin_two_eq_add_otherPhase _ i]
  have hother (m : Fin (nBar + 1)) :
      twoPhaseFinBufferGen lam mu eta a nBar (otherPhase i, m) (i, l) =
        if l = m then eta (otherPhase i) else 0 := by
    simpa only [otherPhase_otherPhase] using
      twoPhaseFinBufferGen_otherPhase lam mu eta a nBar (otherPhase i) m l
  simp_rw [hother, twoPhaseFinBufferGen_same_phase, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, sum_fin_ite_pred (fun m ↦ π (i, m) * (a m.val * lam i)) l,
    sum_fin_ite_succ (fun m ↦ π (i, m) * mu i) l]
  split_ifs <;> ring

private noncomputable def finBufferUnifChain (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ) :
    Matrix (Fin 2 × Fin (nBar + 1)) (Fin 2 × Fin (nBar + 1)) ℝ :=
  Matrix.uniformizedChain (twoPhaseFinBufferGen lam mu eta a nBar)
    (Matrix.maxDepartureRate (twoPhaseFinBufferGen lam mu eta a nBar) + 1)

private lemma isIrreducible_finBufferUnifChain {lam mu eta : Fin 2 → ℝ} {a : ℕ → ℝ} {nBar : ℕ}
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (ha : ∀ k < nBar, 0 < a k) : (finBufferUnifChain lam mu eta a nBar).IsIrreducible := by
  let Q := twoPhaseFinBufferGen lam mu eta a nBar
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_twoPhaseFinBufferGen
    (fun i ↦ (hlam i).le) (fun i ↦ (hmu i).le) (fun i ↦ (heta i).le) (fun k hk ↦ (ha k hk).le)
  let Λ : ℝ := Matrix.maxDepartureRate Q + 1
  have hΛ_pos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hdep_lt (x : Fin 2 × Fin (nBar + 1)) : Matrix.departureRate Q x < Λ := by
    linarith [Matrix.departureRate_le_maxDepartureRate Q x]
  have hP_sto : IsStochasticMatrix (finBufferUnifChain lam mu eta a nBar) :=
    Matrix.isStochasticMatrix_uniformizedChain hQ hΛ_pos fun x ↦ (hdep_lt x).le
  have hdiag_pos (x : Fin 2 × Fin (nBar + 1)) :
      (finBufferUnifChain lam mu eta a nBar).supportDigraph.Adj x x := by
    change 0 < Matrix.uniformizedChain Q Λ x x
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate x]
    linarith [(div_lt_one hΛ_pos).mpr (hdep_lt x),
      show Λ⁻¹ * -Matrix.departureRate Q x = -(Matrix.departureRate Q x / Λ) by ring]
  have hoff_adj {x y : Fin 2 × Fin (nBar + 1)} (hxy : x ≠ y) (hq : 0 < Q x y) :
      (finBufferUnifChain lam mu eta a nBar).supportDigraph.Adj x y := by
    change 0 < Matrix.uniformizedChain Q Λ x y
    rw [Matrix.uniformizedChain_of_ne _ Λ hxy]; exact mul_pos (inv_pos.mpr hΛ_pos) hq
  have hdown (i : Fin 2) (k : ℕ) : ∀ hk : k < nBar + 1,
      Relation.ReflTransGen (finBufferUnifChain lam mu eta a nBar).supportDigraph.Adj
        (i, ⟨k, hk⟩) (i, 0) := by
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk; let m₁ : Fin (nBar + 1) := ⟨k + 1, hk⟩; let m₀ : Fin (nBar + 1) := ⟨k, by omega⟩
      have h1 : m₀ ≠ m₁ := fun h ↦ by have hv := Fin.mk.inj_iff.mp h; omega
      have hq : 0 < Q (i, m₁) (i, m₀) := by
        rw [show Q (i, m₁) (i, m₀) = twoPhaseFinBufferGen lam mu eta a nBar (i, m₁) (i, m₀) from
          rfl, twoPhaseFinBufferGen_same_phase]
        simp only [m₀, m₁, h1, ↓reduceIte, show ¬ k = k + 1 + 1 by omega, add_zero, zero_add]
        exact hmu i
      exact Relation.ReflTransGen.head
        (hoff_adj (fun h ↦ h1 (Prod.mk.inj h).2.symm) hq) (ih m₀.isLt)
  have hup (i : Fin 2) (k : ℕ) : ∀ hk : k < nBar + 1,
      Relation.ReflTransGen (finBufferUnifChain lam mu eta a nBar).supportDigraph.Adj
        (i, 0) (i, ⟨k, hk⟩) := by
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk; let m₀ : Fin (nBar + 1) := ⟨k, by omega⟩; let m₁ : Fin (nBar + 1) := ⟨k + 1, hk⟩
      have h1 : m₁ ≠ m₀ := fun h ↦ by have hv := Fin.mk.inj_iff.mp h; omega
      have hq : 0 < Q (i, m₀) (i, m₁) := by
        rw [show Q (i, m₀) (i, m₁) = twoPhaseFinBufferGen lam mu eta a nBar (i, m₀) (i, m₁) from
          rfl, twoPhaseFinBufferGen_same_phase]
        simp only [m₀, m₁, h1, ↓reduceIte, show ¬ k = k + 1 + 1 by omega, zero_add, add_zero]
        exact mul_pos (ha k (by omega)) (hlam i)
      exact (ih m₀.isLt).tail (hoff_adj (fun h ↦ h1 (Prod.mk.inj h).2.symm) hq)
  have hphase (i j : Fin 2) :
      Relation.ReflTransGen (finBufferUnifChain lam mu eta a nBar).supportDigraph.Adj
        (i, 0) (j, 0) := by
    rcases eq_or_eq_otherPhase i j with rfl | rfl
    · exact .refl
    · exact .single (hoff_adj (fun h ↦ (otherPhase_ne_self i).symm (Prod.mk.inj h).1)
        (by change 0 < twoPhaseFinBufferGen lam mu eta a nBar (i, 0) (otherPhase i, 0)
            rw [twoPhaseFinBufferGen_otherPhase, ite_eq_left rfl]; exact heta i))
  rw [Matrix.isIrreducible_iff_forall_transGen (fun i j ↦ hP_sto.nonneg i j)]
  rintro ⟨i, m⟩ ⟨j, l⟩
  refine Relation.TransGen.head' (hdiag_pos (i, m)) ?_
  simpa only [Fin.eta] using
    ((hdown i m.val m.isLt).trans (hphase i j)).trans (hup j l.val l.isLt)

section FinBufferStationaryAPI

variable {lam mu eta : Fin 2 → ℝ} {a : ℕ → ℝ} {nBar : ℕ}

/-- Existence and uniqueness of the strictly positive stationary probability vector of
`twoPhaseFinBufferGen lam mu eta a nBar` under strictly positive rates. -/
theorem existsUnique_twoPhaseFinBufferStationaryVec
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (ha : ∀ k < nBar, 0 < a k) :
    ∃! π : Fin 2 × Fin (nBar + 1) → ℝ,
      (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧ π ᵥ* twoPhaseFinBufferGen lam mu eta a nBar = 0 := by
  have hQ := isMarkovGenerator_twoPhaseFinBufferGen
    (fun i ↦ (hlam i).le) (fun i ↦ (hmu i).le) (fun i ↦ (heta i).le) (fun k hk ↦ (ha k hk).le)
  let Λ : ℝ := Matrix.maxDepartureRate (twoPhaseFinBufferGen lam mu eta a nBar) + 1
  have hΛ_pos : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hP_sto := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ_pos fun x ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate (twoPhaseFinBufferGen lam mu eta a nBar) x]
  have hP_row : finBufferUnifChain lam mu eta a nBar ∈
      Matrix.rowStochastic ℝ (Fin 2 × Fin (nBar + 1)) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨hP_sto.nonneg, hP_sto.row_sum⟩
  have hstat_iff (π : Fin 2 × Fin (nBar + 1) → ℝ) :
      π ᵥ* finBufferUnifChain lam mu eta a nBar = π ↔
        π ᵥ* twoPhaseFinBufferGen lam mu eta a nBar = 0 := by
    rw [← isStationaryMeasure_iff]
    exact Matrix.isStationaryMeasure_uniformizedChain_iff _ hΛ_pos.ne' π
  simpa only [hstat_iff] using Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    hP_row (isIrreducible_finBufferUnifChain hlam hmu heta ha)

/-- Stationary probability vector on `Fin 2 × Fin (nBar + 1)` of the finite-buffer queue. -/
noncomputable def twoPhaseFinBufferStationaryVec (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (nBar : ℕ) : Fin 2 × Fin (nBar + 1) → ℝ :=
  Classical.epsilon fun π ↦
    (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧ π ᵥ* twoPhaseFinBufferGen lam mu eta a nBar = 0
theorem twoPhaseFinBufferStationaryVec_def (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ) (nBar : ℕ) :
    twoPhaseFinBufferStationaryVec lam mu eta a nBar = Classical.epsilon fun π ↦
      (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧ π ᵥ* twoPhaseFinBufferGen lam mu eta a nBar = 0 := rfl

private lemma twoPhaseFinBufferStationaryVec_spec
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (ha : ∀ k < nBar, 0 < a k) :
    (∀ x, 0 < twoPhaseFinBufferStationaryVec lam mu eta a nBar x) ∧
      (∑ x, twoPhaseFinBufferStationaryVec lam mu eta a nBar x = 1) ∧
      twoPhaseFinBufferStationaryVec lam mu eta a nBar ᵥ*
        twoPhaseFinBufferGen lam mu eta a nBar = 0 :=
  Classical.epsilon_spec (existsUnique_twoPhaseFinBufferStationaryVec hlam hmu heta ha).exists

/-- Strict positivity of `twoPhaseFinBufferStationaryVec` on `Fin 2 × Fin (nBar + 1)`. -/
theorem twoPhaseFinBufferStationaryVec_pos (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) (x : Fin 2 × Fin (nBar + 1)) :
    0 < twoPhaseFinBufferStationaryVec lam mu eta a nBar x :=
  (twoPhaseFinBufferStationaryVec_spec hlam hmu heta ha).1 x
/-- Total-mass normalization of `twoPhaseFinBufferStationaryVec`. -/
theorem sum_twoPhaseFinBufferStationaryVec (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) :
    ∑ x, twoPhaseFinBufferStationaryVec lam mu eta a nBar x = 1 :=
  (twoPhaseFinBufferStationaryVec_spec hlam hmu heta ha).2.1
/-- Stationarity `π ᵥ* twoPhaseFinBufferGen = 0` of `twoPhaseFinBufferStationaryVec`. -/
theorem twoPhaseFinBufferStationaryVec_vecMul_gen (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) :
    twoPhaseFinBufferStationaryVec lam mu eta a nBar ᵥ*
      twoPhaseFinBufferGen lam mu eta a nBar = 0 :=
  (twoPhaseFinBufferStationaryVec_spec hlam hmu heta ha).2.2
/-- Sign-free uniqueness of `twoPhaseFinBufferStationaryVec` among normalized left null vectors. -/
theorem eq_twoPhaseFinBufferStationaryVec (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) {ν : Fin 2 × Fin (nBar + 1) → ℝ}
    (hν_sum : ∑ x, ν x = 1) (hνQ : ν ᵥ* twoPhaseFinBufferGen lam mu eta a nBar = 0) :
    ν = twoPhaseFinBufferStationaryVec lam mu eta a nBar := by
  have hQ := isMarkovGenerator_twoPhaseFinBufferGen
    (fun i ↦ (hlam i).le) (fun i ↦ (hmu i).le) (fun i ↦ (heta i).le) (fun k hk ↦ (ha k hk).le)
  have hΛ_pos : 0 < Matrix.maxDepartureRate (twoPhaseFinBufferGen lam mu eta a nBar) + 1 := by
    linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hπP : twoPhaseFinBufferStationaryVec lam mu eta a nBar ᵥ*
      finBufferUnifChain lam mu eta a nBar = twoPhaseFinBufferStationaryVec lam mu eta a nBar := by
    rw [← isStationaryMeasure_iff]
    exact (Matrix.isStationaryMeasure_uniformizedChain_iff _ hΛ_pos.ne' _).mpr
      (twoPhaseFinBufferStationaryVec_vecMul_gen hlam hmu heta ha)
  have hνP : ν ᵥ* finBufferUnifChain lam mu eta a nBar = ν := by
    rw [← isStationaryMeasure_iff]
    exact (Matrix.isStationaryMeasure_uniformizedChain_iff _ hΛ_pos.ne' _).mpr hνQ
  have hrec := (Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq
    (isIrreducible_finBufferUnifChain hlam hmu heta ha)
    (twoPhaseFinBufferStationaryVec_pos hlam hmu heta ha)
    (sum_twoPhaseFinBufferStationaryVec hlam hmu heta ha) hπP
    (fun h ↦ by simp [h] at hν_sum) hνP).2
  simpa only [hν_sum, inv_one, one_smul] using hrec

/-- Stationary distribution of the finite-buffer two-phase queue extended to `Fin 2 → ℕ → ℝ` by
setting probabilities to `0` for `n > nBar`. -/
noncomputable def twoPhaseFinBufferStationary (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (nBar : ℕ) (i : Fin 2) (n : ℕ) : ℝ :=
  if hn : n ≤ nBar then
    twoPhaseFinBufferStationaryVec lam mu eta a nBar (i, ⟨n, Nat.lt_succ_of_le hn⟩)
  else 0
theorem twoPhaseFinBufferStationary_def (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (nBar : ℕ) (i : Fin 2) (n : ℕ) :
    twoPhaseFinBufferStationary lam mu eta a nBar i n = if hn : n ≤ nBar then
      twoPhaseFinBufferStationaryVec lam mu eta a nBar (i, ⟨n, Nat.lt_succ_of_le hn⟩) else 0 := rfl
@[simp, grind =] theorem twoPhaseFinBufferStationary_of_le (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (i : Fin 2) {n : ℕ} (hn : n ≤ nBar) :
    twoPhaseFinBufferStationary lam mu eta a nBar i n =
      twoPhaseFinBufferStationaryVec lam mu eta a nBar (i, ⟨n, Nat.lt_succ_of_le hn⟩) :=
  dite_eq_left hn
@[simp, grind =] theorem twoPhaseFinBufferStationary_of_gt (lam mu eta : Fin 2 → ℝ) (a : ℕ → ℝ)
    (i : Fin 2) {n : ℕ} (hn : nBar < n) :
    twoPhaseFinBufferStationary lam mu eta a nBar i n = 0 := dite_eq_right (not_le.mpr hn)
/-- Strict positivity of `twoPhaseFinBufferStationary` on `{0, ..., nBar}` under positive rates. -/
theorem twoPhaseFinBufferStationary_pos (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) (i : Fin 2) {n : ℕ} (hn : n ≤ nBar) :
    0 < twoPhaseFinBufferStationary lam mu eta a nBar i n := by
  rw [twoPhaseFinBufferStationary_of_le _ _ _ _ i hn]
  exact twoPhaseFinBufferStationaryVec_pos hlam hmu heta ha _
/-- Pointwise nonnegativity of `twoPhaseFinBufferStationary` for all `(i, n)`. -/
theorem twoPhaseFinBufferStationary_nonneg (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) (i : Fin 2) (n : ℕ) :
    0 ≤ twoPhaseFinBufferStationary lam mu eta a nBar i n := by
  by_cases hn : n ≤ nBar
  · exact (twoPhaseFinBufferStationary_pos hlam hmu heta ha i hn).le
  · rw [twoPhaseFinBufferStationary_of_gt _ _ _ _ i (not_le.mp hn)]
/-- Finite-buffer normalization `∑ i, ∑ n ∈ range (nBar + 1), p i n = 1`. -/
theorem sum_twoPhaseFinBufferStationary (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (ha : ∀ k < nBar, 0 < a k) :
    ∑ i : Fin 2, ∑ n ∈ range (nBar + 1),
      twoPhaseFinBufferStationary lam mu eta a nBar i n = 1 := by
  have hinner (i : Fin 2) : ∑ n ∈ range (nBar + 1),
      twoPhaseFinBufferStationary lam mu eta a nBar i n =
        ∑ m : Fin (nBar + 1), twoPhaseFinBufferStationaryVec lam mu eta a nBar (i, m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun m _ ↦
      twoPhaseFinBufferStationary_of_le _ _ _ _ i (Nat.lt_succ_iff.mp m.isLt)
  simp_rw [hinner, ← Fintype.sum_prod_type]
  exact sum_twoPhaseFinBufferStationaryVec hlam hmu heta ha

/-- Embedding theorem: extending `twoPhaseFinBufferStationary` by `0` above `nBar` satisfies
`IsTwoPhaseQueueStationary` with truncated strategy `fun _ k ↦ if k < nBar then a k else 0`. -/
theorem isTwoPhaseQueueStationary_twoPhaseFinBufferStationary
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (ha : ∀ k < nBar, 0 < a k) :
    IsTwoPhaseQueueStationary lam mu eta (fun _ k ↦ if k < nBar then a k else 0)
      (twoPhaseFinBufferStationary lam mu eta a nBar) := by
  have hQ0 := twoPhaseFinBufferStationaryVec_vecMul_gen hlam hmu heta ha
  have hsupp : ∀ x : Fin 2 × ℕ, x ∉ (univ : Finset (Fin 2)) ×ˢ range (nBar + 1) →
      Function.uncurry (twoPhaseFinBufferStationary lam mu eta a nBar) x = 0 := fun ⟨i, n⟩ hx ↦ by
    simp only [mem_product, mem_univ, mem_range, true_and, not_lt] at hx
    exact twoPhaseFinBufferStationary_of_gt _ _ _ _ i hx
  refine ⟨twoPhaseFinBufferStationary_nonneg hlam hmu heta ha, summable_of_ne_finset_zero hsupp,
    ?_, fun i ↦ ?_, fun i n ↦ ?_⟩
  · change ∑' x : Fin 2 × ℕ,
      Function.uncurry (twoPhaseFinBufferStationary lam mu eta a nBar) x = 1
    rw [tsum_eq_sum hsupp, sum_product]; exact sum_twoPhaseFinBufferStationary hlam hmu heta ha
  · dsimp only; have h0 := congr_fun hQ0 (i, 0)
    rw [vecMul_twoPhaseFinBufferGen_apply, Pi.zero_apply] at h0
    simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, ↓reduceDIte, add_zero] at h0
    rw [twoPhaseFinBufferStationary_of_le _ _ _ _ i (Nat.zero_le _),
      twoPhaseFinBufferStationary_of_le _ _ _ _ (otherPhase i) (Nat.zero_le _),
      show (⟨0, Nat.lt_succ_of_le (Nat.zero_le nBar)⟩ : Fin (nBar + 1)) = 0 from rfl]
    by_cases hnB : 0 < nBar
    · simp only [hnB, ↓reduceIte, ↓reduceDIte, zero_add] at h0 ⊢
      rw [twoPhaseFinBufferStationary_of_le _ _ _ _ i hnB]; linarith
    · simp only [hnB, ↓reduceIte, ↓reduceDIte, zero_add, add_zero] at h0 ⊢
      rw [twoPhaseFinBufferStationary_of_gt _ _ _ _ i (by omega)]; linarith
  · dsimp only; by_cases hn1 : n + 1 ≤ nBar
    · let l : Fin (nBar + 1) := ⟨n + 1, Nat.lt_succ_of_le hn1⟩
      have hl := congr_fun hQ0 (i, l); rw [vecMul_twoPhaseFinBufferGen_apply, Pi.zero_apply] at hl
      have hl0 : 0 < l.val := Nat.succ_pos n
      rw [ite_eq_left hl0, dite_eq_left hl0,
        show (⟨l.val - 1, by have := l.isLt; omega⟩ : Fin (nBar + 1)) = ⟨n, by omega⟩ from
          Fin.ext (Nat.add_sub_cancel n 1), Nat.add_sub_cancel n 1] at hl
      have hn_lt : n < nBar := by omega
      rw [ite_eq_left hn_lt, twoPhaseFinBufferStationary_of_le _ _ _ _ i hn_lt.le,
        twoPhaseFinBufferStationary_of_le _ _ _ _ i hn1,
        twoPhaseFinBufferStationary_of_le _ _ _ _ (otherPhase i) hn1]
      by_cases hn1_lt : n + 1 < nBar
      · have hln : l.val < nBar := hn1_lt; rw [ite_eq_left hln, dite_eq_left hln] at hl
        rw [ite_eq_left hn1_lt, twoPhaseFinBufferStationary_of_le _ _ _ _ i hn1_lt]
        change (a l.val * lam i + mu i + eta i) * _ = _; linarith
      · have hln : ¬ l.val < nBar := hn1_lt
        rw [ite_eq_right hln, dite_eq_right hln, add_zero, zero_add] at hl
        rw [ite_eq_right hn1_lt, twoPhaseFinBufferStationary_of_gt _ _ _ _ i (by omega)]; linarith
    · rw [ite_eq_right (show ¬ n < nBar by omega),
        twoPhaseFinBufferStationary_of_gt _ _ _ _ i (not_le.mp hn1),
        twoPhaseFinBufferStationary_of_gt _ _ _ _ (otherPhase i) (not_le.mp hn1),
        twoPhaseFinBufferStationary_of_gt _ _ _ _ i (show nBar < n + 2 by omega)]; ring

end FinBufferStationaryAPI

section SingularPerturbation

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [sum_insert hb]
    exact (hf b (mem_insert_self b s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_of_isCompact_of_unique_mapClusterPt {α X : Type*} [TopologicalSpace X]
    {l : Filter α} {f : α → X} {K : Set X} {q₀ : X} (hK : IsCompact K)
    (hfK : ∀ᶠ x in l, f x ∈ K) (huniq : ∀ q ∈ K, MapClusterPt q l f → q = q₀) :
    Tendsto f l (𝓝 q₀) := by
  rw [tendsto_nhds]; intro V hV hq₀V; by_contra hnot
  have hfreq : ∃ᶠ x in l, f x ∈ K ∩ Vᶜ :=
    (Filter.not_eventually.mp hnot).and_eventually hfK |>.mono fun _ hx ↦ ⟨hx.2, hx.1⟩
  let _ : (Filter.map f l ⊓ 𝓟 (K ∩ Vᶜ)).NeBot :=
    Filter.frequently_mem_iff_neBot.mp fun h ↦ hfreq (Filter.eventually_map.mp h)
  obtain ⟨q, ⟨hqK, hqVc⟩, hcl⟩ :=
    (hK.inter_right hV.isClosed_compl).exists_clusterPt (f := Filter.map f l ⊓ 𝓟 (K ∩ Vᶜ))
      inf_le_right
  exact hqVc (huniq q hqK (hcl.mono inf_le_left) ▸ hq₀V)

private lemma neBot_inf_comap_of_mapClusterPt {α X : Type*} [TopologicalSpace X]
    {l : Filter α} {f : α → X} {q : X} (hcl : MapClusterPt q l f) :
    (l ⊓ Filter.comap f (𝓝 q)).NeBot := by
  refine Filter.forall_mem_nonempty_iff_neBot.mp fun s hs ↦ ?_
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := Filter.mem_inf_iff_superset.mp hs
  obtain ⟨u, hu, hu_sub⟩ := Filter.mem_comap.mp hs₂
  let _ : (𝓝 q ⊓ Filter.map f l).NeBot := hcl
  obtain ⟨y, hyu, x, hxs₁, rfl⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem_inf hu (Filter.mem_map.mpr (Filter.mem_of_superset hs₁
      (Set.subset_preimage_image f s₁))))
  exact ⟨x, hsub ⟨hxs₁, hu_sub hyu⟩⟩

variable {α : Type*} {l : Filter α} {lam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ}
  {a : ℕ → ℝ} {C : ℝ} {nBar : ℕ}

private lemma tendsto_twoPhaseFinBufferStationary_of_cluster (qLim : Fin 2 → ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (ha : ∀ k < nBar, 0 < a k)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i) (hq_gt : ∀ i {n}, nBar < n → qLim i n = 0)
    (huniq : ∀ (q : Fin 2 → ℕ → ℝ) (L : Filter α), L.NeBot → L ≤ l →
      (∀ j k, Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar j k)
        L (𝓝 (q j k))) → ∀ j, ∀ k ≤ nBar, q j k = qLim j k)
    (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar i n) l
      (𝓝 (qLim i n)) := by
  by_cases hn : n ≤ nBar
  · let g : α → Fin 2 → Fin (nBar + 1) → ℝ :=
      fun x j m ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar j m.val
    let K : Set (Fin 2 → Fin (nBar + 1) → ℝ) :=
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hgK : ∀ᶠ x in l, g x ∈ K := heta_pos.mono fun x hx j _ m _ ↦ by
      have hp := isTwoPhaseQueueStationary_twoPhaseFinBufferStationary hlam hmu hx ha
      exact ⟨hp.nonneg j m.val, hp.le_one j m.val⟩
    have hconv : Tendsto g l (𝓝 (fun j m ↦ qLim j m.val)) := by
      refine tendsto_of_isCompact_of_unique_mapClusterPt hK hgK fun c _ hcl ↦ ?_
      let L : Filter α := l ⊓ Filter.comap g (𝓝 c)
      have hg_lim : Tendsto g L (𝓝 c) := tendsto_comap.mono_left inf_le_right
      let q : Fin 2 → ℕ → ℝ :=
        fun j k ↦ if hk : k ≤ nBar then c j ⟨k, Nat.lt_succ_of_le hk⟩ else 0
      have hq_lim (j : Fin 2) (k : ℕ) :
          Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar j k)
            L (𝓝 (q j k)) := by
        by_cases hk : k ≤ nBar
        · simpa only [q, dite_eq_left hk] using
            tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg_lim j) ⟨k, Nat.lt_succ_of_le hk⟩
        · simp only [q, dite_eq_right hk,
            twoPhaseFinBufferStationary_of_gt _ _ _ _ j (not_le.mp hk)]
          exact tendsto_const_nhds
      ext j m; have hm : m.val ≤ nBar := Nat.lt_succ_iff.mp m.isLt
      simpa only [q, dite_eq_left hm, Fin.eta] using
        huniq q L (neBot_inf_comap_of_mapClusterPt hcl) inf_le_left hq_lim j m.val hm
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv i) ⟨n, Nat.lt_succ_of_le hn⟩
  · simp only [twoPhaseFinBufferStationary_of_gt _ _ _ _ i (not_le.mp hn), hq_gt i (not_le.mp hn)]
    exact tendsto_const_nhds

/-- **Rapid-oscillation singular-perturbation limit**: as `etaFam x 1 → ∞` with
`etaFam x 0 / etaFam x 1 → C > 0` under a threshold joining policy (`a k = 1` for `k < nBar`),
the finite-buffer stationary distribution converges pointwise to the product of
`ratioEnvMarginal C` and the averaged-rate truncated geometric distribution `truncGeomDist`. -/
theorem tendsto_twoPhaseFinBufferStationary_rapid
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (ha : ∀ k < nBar, a k = 1) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar i n) l
      (𝓝 (ratioEnvMarginal C i *
        truncGeomDist (avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu)
          nBar n)) := by
  let ρBar : ℝ := avgRate (ratioEnvMarginal C) lam / avgRate (ratioEnvMarginal C) mu
  have ha_pos : ∀ k < nBar, 0 < a k := fun k hk ↦ by rw [ha k hk]; exact one_pos
  have h1C_pos : 0 < 1 + C := by linarith
  have hmuBar_pos : 0 < avgRate (ratioEnvMarginal C) mu :=
    avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hρBar_pos : 0 < ρBar := div_pos (avgRate_pos (ratioEnvMarginal_pos hC) hlam) hmuBar_pos
  refine tendsto_twoPhaseFinBufferStationary_of_cluster
    (fun j k ↦ ratioEnvMarginal C j * truncGeomDist ρBar nBar k) hlam hmu ha_pos heta_pos
    (fun j {_} hn_gt ↦ by rw [truncGeomDist_of_gt _ hn_gt, mul_zero])
    (fun q L hL_ne hLl hq_lim ↦ ?_) i n
  let _ : L.NeBot := hL_ne
  have heta_L : ∀ᶠ x in L, ∀ j, 0 < etaFam x j := heta_pos.filter_mono hLl
  have hsum_q : ∑ j : Fin 2, ∑ k ∈ range (nBar + 1), q j k = 1 :=
    tendsto_nhds_unique
      (tendsto_sum_finset _ fun j _ ↦ tendsto_sum_finset _ fun k _ ↦ hq_lim j k)
      (tendsto_const_nhds.congr' (heta_L.mono fun x hx ↦
        (sum_twoPhaseFinBufferStationary hlam hmu hx ha_pos).symm))
  have hphase_q (k : ℕ) : q 1 k = C * q 0 k := by
    have hdiff_lim := (((heta_ratio.mono_left hLl).mul (hq_lim 0 k)).sub (hq_lim 1 k))
    have hdiff_zero : Tendsto (fun x ↦ (etaFam x 0 / etaFam x 1) *
        twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 k -
        twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 k) L (𝓝 0) := by
      refine squeeze_zero_norm' (heta_L.mono fun x hx ↦ ?_)
        (tendsto_const_nhds.div_atTop (heta_top.mono_left hLl) :
          Tendsto (fun x ↦ 2 * (1 * lam 0 + mu 0) / etaFam x 1) L (𝓝 0))
      have hp := isTwoPhaseQueueStationary_twoPhaseFinBufferStationary hlam hmu hx ha_pos
      have ha_le (r : ℕ) : |(if r < nBar then a r else 0)| ≤ (1 : ℝ) := by
        split_ifs with hr; · rw [ha r hr, abs_one]
        · rw [abs_zero]; exact zero_le_one
      have hb := hp.abs_phase_switch_diff_le ha_le (hlam 0).le (hmu 0).le k
      have h1_pos : 0 < etaFam x 1 := hx 1
      rw [Real.norm_eq_abs, show (etaFam x 0 / etaFam x 1) *
        twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 k -
        twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 k =
        (etaFam x 0 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 0 k -
          etaFam x 1 * twoPhaseFinBufferStationary lam mu (etaFam x) a nBar 1 k) /
          etaFam x 1 by field_simp [h1_pos.ne'], abs_div, abs_of_pos h1_pos]
      exact div_le_div_of_nonneg_right hb h1_pos.le
    linarith [tendsto_nhds_unique hdiff_lim hdiff_zero]
  have hpow_q0 (k : ℕ) : k ≤ nBar → q 0 k = ρBar ^ k * q 0 0 := by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_le; have hk : k < nBar := Nat.lt_of_succ_le hk_le
      have hbal_ev := heta_L.mono fun x hx ↦ by
        have hp := (isTwoPhaseQueueStationary_twoPhaseFinBufferStationary hlam hmu hx
          ha_pos).level_balance k
        simp only [ite_eq_left hk, ha k hk, one_mul] at hp; exact hp.symm
      have hbal_q : lam 0 * q 0 k + lam 1 * q 1 k = mu 0 * q 0 (k + 1) + mu 1 * q 1 (k + 1) :=
        tendsto_nhds_unique
          ((tendsto_const_nhds.mul (hq_lim 0 k)).add (tendsto_const_nhds.mul (hq_lim 1 k)))
          (((tendsto_const_nhds.mul (hq_lim 0 (k + 1))).add
            (tendsto_const_nhds.mul (hq_lim 1 (k + 1)))).congr' hbal_ev)
      rw [hphase_q k, hphase_q (k + 1)] at hbal_q
      have havg_eq : avgRate (ratioEnvMarginal C) lam * q 0 k =
          avgRate (ratioEnvMarginal C) mu * q 0 (k + 1) := by
        rw [avgRate_ratioEnvMarginal h1C_pos.ne' lam, avgRate_ratioEnvMarginal h1C_pos.ne' mu]
        have hlin : (lam 0 + C * lam 1) * q 0 k = (mu 0 + C * mu 1) * q 0 (k + 1) := by linarith
        calc (lam 0 + C * lam 1) / (1 + C) * q 0 k
            = (lam 0 + C * lam 1) * q 0 k / (1 + C) := by ring
          _ = (mu 0 + C * mu 1) * q 0 (k + 1) / (1 + C) := by rw [hlin]
          _ = (mu 0 + C * mu 1) / (1 + C) * q 0 (k + 1) := by ring
      have hstep : q 0 (k + 1) = ρBar * q 0 k := by
        rw [eq_comm, show ρBar = avgRate (ratioEnvMarginal C) lam /
          avgRate (ratioEnvMarginal C) mu from rfl, div_mul_eq_mul_div, div_eq_iff hmuBar_pos.ne']
        linarith
      rw [hstep, ih hk.le, pow_succ']; ring
  have h0 : ∑ k ∈ range (nBar + 1), q 0 k = q 0 0 * ∑ k ∈ range (nBar + 1), ρBar ^ k := by
    rw [sum_congr rfl fun k hk ↦ hpow_q0 k (Nat.lt_succ_iff.mp (mem_range.mp hk)),
      ← sum_mul, mul_comm]
  have h1 : ∑ k ∈ range (nBar + 1), q 1 k = C * (q 0 0 * ∑ k ∈ range (nBar + 1), ρBar ^ k) := by
    simp_rw [hphase_q, ← mul_sum, h0]
  rw [Fin.sum_univ_two, h0, h1] at hsum_q
  have hq00_eq : q 0 0 = ratioEnvMarginal C 0 / ∑ k ∈ range (nBar + 1), ρBar ^ k := by
    rw [ratioEnvMarginal_zero, eq_div_iff (sum_geom_pos_of_nonneg hρBar_pos.le nBar).ne',
      eq_comm, div_eq_iff h1C_pos.ne']; linarith
  intro j k hk
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · rw [hpow_q0 k hk, hq00_eq, truncGeomDist_of_le _ hk]; ring
  · rw [hphase_q k, hpow_q0 k hk, hq00_eq, ratioEnvMarginal_zero, ratioEnvMarginal_one,
      truncGeomDist_of_le _ hk]; ring

/-- **Slow-transition singular-perturbation limit**: as `etaFam x 1 → 0` with
`etaFam x 0 / etaFam x 1 → C > 0` and strictly positive interior joining probabilities `a k > 0`
(`k < nBar`), the finite-buffer stationary distribution converges pointwise to the product of
`ratioEnvMarginal C i` and the within-phase distribution `truncStrategyProdDist (lam i / mu i)`. -/
theorem tendsto_twoPhaseFinBufferStationary_slow
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (ha : ∀ k < nBar, 0 < a k) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar i n) l
      (𝓝 (ratioEnvMarginal C i * truncStrategyProdDist (lam i / mu i) a nBar n)) := by
  have heta0_zero : Tendsto (fun x ↦ etaFam x 0) l (𝓝 0) :=
    Tendsto.congr' (heta_pos.mono fun x hx ↦ div_mul_cancel₀ _ (hx 1).ne')
      (by simpa only [mul_zero] using heta_ratio.mul heta_zero)
  have heta_both_zero (j : Fin 2) : Tendsto (fun x ↦ etaFam x j) l (𝓝 0) := by
    rcases fin_two_eq_zero_or_one j with rfl | rfl; exacts [heta0_zero, heta_zero]
  have hmarg_lim := tendsto_twoPhaseEnvMarginal_of_tendsto_div (by linarith : 1 + C ≠ 0)
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have ha_bdd : ∃ M, ∀ k, |(if k < nBar then a k else 0)| ≤ M :=
    ⟨∑ m ∈ range nBar, |a m|, fun k ↦ by
      split_ifs with hk
      · exact single_le_sum (fun m _ ↦ abs_nonneg (a m)) (mem_range.mpr hk)
      · rw [abs_zero]; exact sum_nonneg fun m _ ↦ abs_nonneg (a m)⟩
  refine tendsto_twoPhaseFinBufferStationary_of_cluster
    (fun j k ↦ ratioEnvMarginal C j * truncStrategyProdDist (lam j / mu j) a nBar k)
    hlam hmu ha heta_pos
    (fun j {_} hn_gt ↦ by rw [truncStrategyProdDist_of_gt _ _ hn_gt, mul_zero])
    (fun q L hL_ne hLl hq_lim ↦ ?_) i n
  let _ : L.NeBot := hL_ne
  have heta_L : ∀ᶠ x in L, ∀ j, 0 < etaFam x j := heta_pos.filter_mono hLl
  have hmarg_q (j : Fin 2) : ∑ k ∈ range (nBar + 1), q j k = ratioEnvMarginal C j := by
    have hmarg_ev : (fun x ↦ ∑ k ∈ range (nBar + 1),
        twoPhaseFinBufferStationary lam mu (etaFam x) a nBar j k) =ᶠ[L]
        fun x ↦ twoPhaseEnvMarginal (etaFam x) j := heta_L.mono fun x hx ↦ by
      have hp := isTwoPhaseQueueStationary_twoPhaseFinBufferStationary hlam hmu hx ha
      have hts := hp.tsum_eq_twoPhaseEnvMarginal (add_pos (hx 0) (hx 1)).ne' ha_bdd j
      rw [tsum_eq_sum fun k hk ↦
        twoPhaseFinBufferStationary_of_gt _ _ _ _ j (not_lt.mp (mt mem_range.mpr hk))] at hts
      exact hts
    exact tendsto_nhds_unique (tendsto_sum_finset _ fun k _ ↦ hq_lim j k)
      (((tendsto_pi_nhds.mp hmarg_lim j).mono_left hLl).congr' hmarg_ev.symm)
  have hprod_q (j : Fin 2) (k : ℕ) :
      k ≤ nBar → q j k = ((lam j / mu j) ^ k * ∏ s ∈ range k, a s) * q j 0 := by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk_le; have hk : k < nBar := Nat.lt_of_succ_le hk_le
      have hpref (r : Fin 2) := tendsto_sum_finset (range (k + 1)) fun s _ ↦ hq_lim r s
      have hlhs_zero := ((((heta_both_zero j).mono_left hLl).mul (hpref j)).sub
        (((heta_both_zero (otherPhase j)).mono_left hLl).mul (hpref (otherPhase j))))
      rw [zero_mul, zero_mul, sub_zero] at hlhs_zero
      have hrhs_ev := heta_L.mono fun x hx ↦ by
        have hp := (isTwoPhaseQueueStationary_twoPhaseFinBufferStationary hlam hmu hx
          ha).prefix_switch_balance_phase j k
        simp only [ite_eq_left hk] at hp; exact hp
      have hzero := tendsto_nhds_unique
        ((tendsto_const_nhds.mul (hq_lim j (k + 1))).sub (tendsto_const_nhds.mul (hq_lim j k)))
        (hlhs_zero.congr' hrhs_ev)
      have hstep : q j (k + 1) = (lam j / mu j) * a k * q j k := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (hmu j).ne']; linarith
      rw [hstep, ih hk.le, pow_succ, prod_range_succ]; ring
  intro j k hk
  have hZ_pos : 0 < ∑ m ∈ range (nBar + 1), ((lam j / mu j) ^ m * ∏ s ∈ range m, a s) :=
    sum_strategyProd_pos_of_nonneg (div_pos (hlam j) (hmu j)).le fun m hm ↦ (ha m hm).le
  have hsum_j : ∑ m ∈ range (nBar + 1), q j m =
      q j 0 * ∑ m ∈ range (nBar + 1), ((lam j / mu j) ^ m * ∏ s ∈ range m, a s) := by
    rw [sum_congr rfl fun m hm ↦ hprod_q j m (Nat.lt_succ_iff.mp (mem_range.mp hm)),
      ← sum_mul, mul_comm]
  rw [hmarg_q j] at hsum_j
  have hqj0 : q j 0 = ratioEnvMarginal C j /
      ∑ m ∈ range (nBar + 1), ((lam j / mu j) ^ m * ∏ s ∈ range m, a s) := by
    rw [eq_div_iff hZ_pos.ne']; linarith
  rw [hprod_q j k hk, hqj0, truncStrategyProdDist_of_le _ _ hk]; ring

/-- **Slow-transition threshold specialization**: under a pure threshold policy (`a k = 1` for
`k < nBar`), as `etaFam x 1 → 0` with `etaFam x 0 / etaFam x 1 → C > 0`, the finite-buffer
stationary distribution converges pointwise to
`ratioEnvMarginal C i * truncGeomDist (lam i / mu i) nBar n`. -/
theorem tendsto_twoPhaseFinBufferStationary_slow_threshold
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (ha : ∀ k < nBar, a k = 1) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ twoPhaseFinBufferStationary lam mu (etaFam x) a nBar i n) l
      (𝓝 (ratioEnvMarginal C i * truncGeomDist (lam i / mu i) nBar n)) := by
  rw [← truncStrategyProdDist_eq_truncGeomDist (lam i / mu i) ha n]
  exact tendsto_twoPhaseFinBufferStationary_slow hlam hmu hC
    (fun k hk ↦ by rw [ha k hk]; exact one_pos) heta_pos heta_zero heta_ratio i n

end SingularPerturbation

end FiniteBufferAndPerturbations

end Papers.arxiv_2609_32345
