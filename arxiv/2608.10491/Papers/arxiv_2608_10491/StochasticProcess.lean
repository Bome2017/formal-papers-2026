module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Sharayu Moharir, Neeraja
   Sahasrabudhe, "Opinion Dynamics with Memory Loss and Communication Delays", arXiv:2608.10491,
   https://arxiv.org/abs/2608.10491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10491.Defs
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Stochastic Opinion Process via Ionescu–Tulcea Trajectory Construction

Genuine probability-space formalization of the binary opinion-dynamics stochastic process with
pairwise finitely recent memory sets, affine relative biases, and optional persistent bot forcing
(`arXiv:2608.10491`).

## Main declarations

* `piBernoulliPMF`: product Bernoulli PMF on `Fin N → Bool`.
* `relBias`: time-indexed pairwise relative bias `X_{ij, t}(ω)`.
* `stepProb`, `effectiveDrift`: conditional probability of opinion `true` (`1`) for each agent
  given past trajectories.
* `opinionStepKernel`: Markov transition kernel predicting `Z_{·, n+1}` from history up to time `n`.
* `forcedOpinionMeasure`, `opinionMeasure`: Ionescu–Tulcea path measures on `ℕ → (Fin N → Bool)`.
* `forcedBelief`, `opinionBelief`, `beliefBlockVec`: marginal agent beliefs
  `P_i(t) = ℙ(Z_{i, t} = 1)` and their `(L + 1)`-block state vectors.
* `condExp_forcedOpinion_succ`, `forcedBelief_succ`, `forcedBelief_post`,
  `beliefBlockVec_recurrence`: conditional expectation, delayed linear belief recursion, and
  repaired `(L + 1)`-block companion recursion.

## Source correspondence

Corresponds to `main.tex` (`sec:model`, and the repaired `(L + 1)`-block
form of `\label{eqn:X}`, plus `\label{eqn:P_calc_bots}` for the bot-forced extension).

## Formalization Notes

See `README.md#formalization-notes` regarding the pre-activation boundary at `t = T + 1`, the
filtration memory index at `t - 1`, and the lag-$(L + 1)$ shift in the companion recursion.
-/

@[expose] public section

open Filter MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Matrix BigOperators

namespace Papers.arxiv_2608_10491

/-! ### 1. Product Bernoulli distributions on `Fin N → Bool` -/

/-- Product of independent Bernoulli probability mass functions on `Fin N → Bool` with marginal
success probabilities `p i ∈ [0, 1]`. -/
noncomputable def piBernoulliPMF {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    PMF (Fin N → Bool) :=
  PMF.ofFintype
    (fun b ↦ ∏ i : Fin N, ENNReal.ofReal (if b i then p i else 1 - p i))
    (by
      rw [← Fintype.prod_sum
        (fun i (v : Bool) ↦ ENNReal.ofReal (if v then p i else 1 - p i))]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (hp i).1 (sub_nonneg.mpr (hp i).2)]
      simp)

theorem piBernoulliPMF_def {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    piBernoulliPMF p hp =
      PMF.ofFintype (fun b ↦ ∏ i : Fin N, ENNReal.ofReal (if b i then p i else 1 - p i))
        (by
          rw [← Fintype.prod_sum
            (fun i (v : Bool) ↦ ENNReal.ofReal (if v then p i else 1 - p i))]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (hp i).1 (sub_nonneg.mpr (hp i).2)]
          simp) := rfl

@[simp, grind =]
theorem piBernoulliPMF_apply {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (b : Fin N → Bool) :
    piBernoulliPMF p hp b = ∏ i : Fin N, ENNReal.ofReal (if b i then p i else 1 - p i) := rfl

/-- Singleton measure mass under `(piBernoulliPMF p hp).toMeasure`. -/
theorem piBernoulliPMF_toMeasure_singleton {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (b : Fin N → Bool) :
    (piBernoulliPMF p hp).toMeasure {b} =
      ∏ i : Fin N, ENNReal.ofReal (if b i then p i else 1 - p i) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), piBernoulliPMF_apply]

/-- Marginal event probability `ℙ(b i = true) = p i` under `piBernoulliPMF`. -/
theorem piBernoulliPMF_toMeasure_setOf_true {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : Fin N) :
    (piBernoulliPMF p hp).toMeasure {b : Fin N → Bool | b i = true} = ENNReal.ofReal (p i) := by
  classical
  rw [PMF.toMeasure_apply_fintype]
  let w : Fin N → Bool → ℝ≥0∞ := fun k v ↦
    if k = i then (if v = true then ENNReal.ofReal (p i) else 0)
    else ENNReal.ofReal (if v then p k else 1 - p k)
  have hterm : ∀ b : Fin N → Bool,
      {b : Fin N → Bool | b i = true}.indicator (piBernoulliPMF p hp) b =
        ∏ k : Fin N, w k (b k) := fun b ↦ by
    by_cases hbi : b i = true
    · rw [Set.indicator_of_mem hbi, piBernoulliPMF_apply]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [w, hbi]
      · simp [w, hki]
    · rw [Set.indicator_of_notMem hbi]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [w, hbi]
  simp_rw [hterm]
  rw [← Fintype.prod_sum w]
  calc ∏ k : Fin N, ∑ v : Bool, w k v
      = ∏ k : Fin N, (if k = i then ENNReal.ofReal (p i) else 1) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp [w]
        · simp only [w, hki, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (hp k).1 (sub_nonneg.mpr (hp k).2)]
          simp
    _ = ENNReal.ofReal (p i) := by simp

/-- All-false probability `ℙ(∀ j, b j = false) = ∏ j, ENNReal.ofReal (1 - p j)`. -/
theorem piBernoulliPMF_toMeasure_setOf_all_false {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (piBernoulliPMF p hp).toMeasure {b : Fin N → Bool | ∀ j, b j = false} =
      ∏ i : Fin N, ENNReal.ofReal (1 - p i) := by
  have heq : {b : Fin N → Bool | ∀ j, b j = false} = {(fun _ ↦ false)} := by
    ext b
    simp [funext_iff]
  rw [heq, piBernoulliPMF_toMeasure_singleton]
  simp

/-- Integrability of the `Bool`-to-`ℝ` indicator of coordinate `i` under `piBernoulliPMF`. -/
theorem integrable_piBernoulliPMF_indicator {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : Fin N) :
    Integrable (fun b : Fin N → Bool ↦ if b i then (1 : ℝ) else 0)
      (piBernoulliPMF p hp).toMeasure :=
  Integrable.of_finite

/-- Expectation of `if b i then 1 else 0` under `piBernoulliPMF` equals `p i`. -/
@[simp]
theorem integral_piBernoulliPMF_indicator {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : Fin N) :
    ∫ b : Fin N → Bool, (if b i then (1 : ℝ) else 0) ∂(piBernoulliPMF p hp).toMeasure = p i := by
  have heq : (fun b : Fin N → Bool ↦ if b i then (1 : ℝ) else 0) =
      {b : Fin N → Bool | b i = true}.indicator (1 : (Fin N → Bool) → ℝ) := by
    ext b
    by_cases hbi : b i = true <;> simp [hbi]
  rw [heq, integral_indicator_one .of_discrete, measureReal_def,
    piBernoulliPMF_toMeasure_setOf_true, ENNReal.toReal_ofReal (hp i).1]

/-! ### 2. Relative biases, prefix extension, and conditional step probabilities -/

/-- Pairwise relative bias `X_{ij, t}(ω)`: equals `X₀` at `t = 0`, and
`c₁ i + c₂ i * ∑ n ∈ S.sets j i t, (if ω n j then 1 else 0)` for `t ≥ 1`. -/
def relBias {N : ℕ} (S : MemorySchedule N) (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ)
    (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i j : Fin N) : ℝ :=
  if t = 0 then X₀
  else c₁ i + c₂ i * ∑ n ∈ S.sets j i t, if ω n j then (1 : ℝ) else 0

theorem relBias_def {N : ℕ} (S : MemorySchedule N) (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ)
    (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i j : Fin N) :
    relBias S c₁ c₂ X₀ t ω i j =
      if t = 0 then X₀
      else c₁ i + c₂ i * ∑ n ∈ S.sets j i t, if ω n j then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem relBias_zero {N : ℕ} (S : MemorySchedule N) (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ)
    (ω : ℕ → (Fin N → Bool)) (i j : Fin N) :
    relBias S c₁ c₂ X₀ 0 ω i j = X₀ := rfl

@[simp, grind =]
theorem relBias_succ {N : ℕ} (S : MemorySchedule N) (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ)
    (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i j : Fin N) :
    relBias S c₁ c₂ X₀ (t + 1) ω i j =
      c₁ i + c₂ i * ∑ n ∈ S.sets j i (t + 1), if ω n j then (1 : ℝ) else 0 := rfl

/-- Relative biases always remain in `[0, 1]` under initial, pre-activation, and post-activation
feasibility conditions. -/
theorem relBias_mem_Icc {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (ω : ℕ → (Fin N → Bool))
    (i j : Fin N) :
    0 ≤ relBias S c₁ c₂ X₀ t ω i j ∧ relBias S c₁ c₂ X₀ t ω i j ≤ 1 := by
  cases t with
  | zero =>
    rw [relBias_zero]
    exact hX₀
  | succ t =>
    rw [relBias_succ]
    classical
    let K : ℕ := ((S.sets j i (t + 1)).filter fun n ↦ ω n j = true).card
    have hsum : ∑ n ∈ S.sets j i (t + 1), (if ω n j then (1 : ℝ) else 0) = (K : ℝ) := by
      simp [K, Finset.sum_boole]
    rw [hsum]
    by_cases htT : t + 1 ≤ S.activationTime
    · have hcard : K < S.activationTime := by
        have h1 : K ≤ (S.sets j i (t + 1)).card := Finset.card_filter_le _ _
        have h2 : (S.sets j i (t + 1)).card = t := by
          rw [hS.sets_pre j i (Nat.succ_pos t) htT, Nat.card_Ico]
          omega
        omega
      exact hpre i K hcard
    · have hgt : S.activationTime < t + 1 := Nat.lt_of_not_ge htT
      have hK : K ≤ S.memorySize :=
        (Finset.card_filter_le _ _).trans_eq (hS.card_sets j i hgt)
      exact (hnh i).affine_mem_Icc hK

/-- `relBias S c₁ c₂ X₀ t ω i j` depends only on coordinates strictly prior to `t`. -/
theorem relBias_eq_of_eqOn {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (t : ℕ) {ω₁ ω₂ : ℕ → (Fin N → Bool)}
    (heq : ∀ n < t, ω₁ n = ω₂ n) (i j : Fin N) :
    relBias S c₁ c₂ X₀ t ω₁ i j = relBias S c₁ c₂ X₀ t ω₂ i j := by
  cases t with
  | zero => simp
  | succ t =>
    simp only [relBias_succ]
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [heq n (hS.mem_bounds hn).2]

/-- Total forcing drift `effectiveDrift S_mat b c₁ i = c₁ i * (∑ j, S_mat i j) + b i`, which
reduces to `c₁ i` when `S_mat` is row-stochastic and `b = 0`, and to `G.botForcing c₁` in the
bot-augmented setting. -/
def effectiveDrift {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (b c₁ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ c₁ i * ∑ j : Fin N, S_mat i j + b i

theorem effectiveDrift_def {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (b c₁ : Fin N → ℝ) :
    effectiveDrift S_mat b c₁ = fun i ↦ c₁ i * ∑ j : Fin N, S_mat i j + b i := rfl

@[simp, grind =]
theorem effectiveDrift_apply {N : ℕ} (S_mat : Matrix (Fin N) (Fin N) ℝ) (b c₁ : Fin N → ℝ)
    (i : Fin N) :
    effectiveDrift S_mat b c₁ i = c₁ i * ∑ j : Fin N, S_mat i j + b i := rfl

/-- When `S_mat` is row-stochastic and `b = 0`, `effectiveDrift` equals `c₁`. -/
@[simp]
theorem effectiveDrift_rowStochastic_zero {N : ℕ} {S_mat : Matrix (Fin N) (Fin N) ℝ}
    (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N)) (c₁ : Fin N → ℝ) :
    effectiveDrift S_mat 0 c₁ = c₁ := by
  ext i
  rw [effectiveDrift_apply, Pi.zero_apply, Matrix.sum_row_of_mem_rowStochastic hsto i, mul_one,
    add_zero]

/-- Conditional probability that agent `i` expresses opinion `1` (`true`) at time `t + 1`,
given trajectory `ω` up to time `t`. -/
def stepProb {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (b c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) : ℝ :=
  (∑ j : Fin N, S_mat i j * relBias S c₁ c₂ X₀ t ω i j) + b i

theorem stepProb_def {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (b c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat b c₁ c₂ X₀ t ω i =
      (∑ j : Fin N, S_mat i j * relBias S c₁ c₂ X₀ t ω i j) + b i := rfl

@[simp]
theorem stepProb_zero {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (b c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat b c₁ c₂ X₀ 0 ω i = (∑ j : Fin N, S_mat i j) * X₀ + b i := by
  simp [stepProb_def, Finset.sum_mul]

theorem stepProb_succ {N : ℕ} (S : MemorySchedule N) (S_mat : Matrix (Fin N) (Fin N) ℝ)
    (b c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat b c₁ c₂ X₀ (t + 1) ω i =
      effectiveDrift S_mat b c₁ i +
        c₂ i * ∑ j : Fin N, S_mat i j * ∑ n ∈ S.sets j i (t + 1), if ω n j then 1 else 0 := by
  rw [stepProb_def, effectiveDrift_apply]
  simp only [relBias_succ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hmul : ∀ j : Fin N,
      S_mat i j * (c₂ i * ∑ n ∈ S.sets j i (t + 1), if ω n j = true then (1 : ℝ) else 0) =
        c₂ i * (S_mat i j * ∑ n ∈ S.sets j i (t + 1), if ω n j = true then 1 else 0) :=
    fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum]
  ring

/-- `stepProb` takes values in `[0, 1]` whenever `S_mat` and `b` are nonnegative with row sum
`∑ j, S_mat i j + b i ≤ 1` and all relative biases lie in `[0, 1]`. -/
theorem stepProb_mem_Icc {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    (t : ℕ) (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    0 ≤ stepProb S S_mat b c₁ c₂ X₀ t ω i ∧ stepProb S S_mat b c₁ c₂ X₀ t ω i ≤ 1 := by
  rw [stepProb_def]
  have hrel := fun j ↦ relBias_mem_Icc hS hX₀ hpre hnh t ω i j
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS_nn i j) (hrel j).1) (hb_nn i)
  · have hle : ∑ j, S_mat i j * relBias S c₁ c₂ X₀ t ω i j ≤ ∑ j, S_mat i j :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hrel j).2 (hS_nn i j)
    linarith [hrow i]

/-- Zero-padding extension of a finite prefix `u : (m : Finset.Iic n) → Fin N → Bool` to
`ℕ → Fin N → Bool`. -/
def extendPrefix {N : ℕ} (n : ℕ) (u : (m : Finset.Iic n) → Fin N → Bool) :
    ℕ → (Fin N → Bool) :=
  fun m ↦ if h : m ≤ n then u ⟨m, Finset.mem_Iic.mpr h⟩ else fun _ ↦ false

theorem extendPrefix_def {N : ℕ} (n : ℕ) (u : (m : Finset.Iic n) → Fin N → Bool) :
    extendPrefix n u =
      fun m ↦ if h : m ≤ n then u ⟨m, Finset.mem_Iic.mpr h⟩ else fun _ ↦ false := rfl

@[simp]
theorem extendPrefix_apply_le {N : ℕ} (n : ℕ) (u : (m : Finset.Iic n) → Fin N → Bool)
    {m : ℕ} (hm : m ≤ n) :
    extendPrefix n u m = u ⟨m, Finset.mem_Iic.mpr hm⟩ := by
  rw [extendPrefix_def]
  simp [hm]

/-- Evaluating `stepProb` on `extendPrefix n (frestrictLe n ω)` recovers `stepProb` on `ω`. -/
theorem stepProb_extendPrefix_frestrictLe {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    (S_mat : Matrix (Fin N) (Fin N) ℝ) (b c₁ c₂ : Fin N → ℝ) (X₀ : ℝ) (n : ℕ)
    (ω : ℕ → (Fin N → Bool)) (i : Fin N) :
    stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n (frestrictLe n ω)) i =
      stepProb S S_mat b c₁ c₂ X₀ n ω i := by
  rw [stepProb_def, stepProb_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine relBias_eq_of_eqOn hS c₁ c₂ X₀ n (fun m hm ↦ ?_) i j
  rw [extendPrefix_apply_le n _ hm.le]
  rfl

/-! ### 3. Ionescu–Tulcea Markov transition kernel and trajectory path measure -/

/-- One-step Ionescu–Tulcea transition kernel from the prefix history up to time `n` to the
expressed opinions `Z_{·, n+1} : Fin N → Bool`. -/
noncomputable def opinionStepKernel {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    (n : ℕ) : Kernel ((m : Finset.Iic n) → Fin N → Bool) (Fin N → Bool) :=
  Kernel.ofPMF fun u ↦ piBernoulliPMF
    (fun i ↦ stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n u) i)
    (fun i ↦ stepProb_mem_Icc hS hS_nn hb_nn hrow hX₀ hpre hnh n (extendPrefix n u) i)

theorem opinionStepKernel_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ) :
    opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh n =
      Kernel.ofPMF fun u ↦ piBernoulliPMF
        (fun i ↦ stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n u) i)
        (fun i ↦ stepProb_mem_Icc hS hS_nn hb_nn hrow hX₀ hpre hnh n (extendPrefix n u) i) := rfl

noncomputable instance instIsMarkovKernelOpinionStepKernel {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ) :
    IsMarkovKernel (opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh n) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton transition mass of `opinionStepKernel`. -/
@[simp]
theorem opinionStepKernel_apply_singleton {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ)
    (u : (m : Finset.Iic n) → Fin N → Bool) (v : Fin N → Bool) :
    opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh n u {v} =
      ∏ i : Fin N, ENNReal.ofReal
        (if v i then stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n u) i
         else 1 - stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n u) i) := by
  rw [opinionStepKernel_def, Kernel.ofPMF_apply_singleton, piBernoulliPMF_apply]

/-- Expected opinion indicator of agent `i` under `opinionStepKernel`. -/
@[simp]
theorem integral_opinionStepKernel_indicator {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ)
    (u : (m : Finset.Iic n) → Fin N → Bool) (i : Fin N) :
    ∫ v, (if v i then (1 : ℝ) else 0)
        ∂(opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh n u) =
      stepProb S S_mat b c₁ c₂ X₀ n (extendPrefix n u) i := by
  rw [opinionStepKernel_def, Kernel.ofPMF_apply, integral_piBernoulliPMF_indicator]

/-- Canonical Ionescu–Tulcea path measure on `ℕ → (Fin N → Bool)` for the opinion dynamics process
with optional external drift `b`. -/
noncomputable def forcedOpinionMeasure {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) : Measure (ℕ → (Fin N → Bool)) :=
  ProbabilityTheory.Kernel.trajMeasure (Measure.dirac (fun _ ↦ false))
    (opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh)

theorem forcedOpinionMeasure_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh =
      ProbabilityTheory.Kernel.trajMeasure (Measure.dirac (fun _ ↦ false))
        (opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh) := rfl

noncomputable instance instIsProbabilityMeasureForcedOpinionMeasure {N : ℕ}
    {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    IsProbabilityMeasure (forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))

/-- Bot-free opinion dynamics path measure on `ℕ → (Fin N → Bool)` for a row-stochastic matrix
`S_mat`. -/
noncomputable def opinionMeasure {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) : Measure (ℕ → (Fin N → Bool)) :=
  forcedOpinionMeasure hS (S_mat := S_mat) (b := 0) (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
    (fun _ ↦ le_rfl)
    (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
    hX₀ hpre hnh

theorem opinionMeasure_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    opinionMeasure hS hsto hX₀ hpre hnh =
      forcedOpinionMeasure hS (S_mat := S_mat) (b := 0)
        (Matrix.mem_rowStochastic_iff_sum.mp hsto).1 (fun _ ↦ le_rfl)
        (fun i ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i])
        hX₀ hpre hnh := rfl

noncomputable instance instIsProbabilityMeasureOpinionMeasure {N : ℕ}
    {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    IsProbabilityMeasure (opinionMeasure hS hsto hX₀ hpre hnh) := by
  rw [opinionMeasure_def]
  infer_instance

/-- Pointwise realization of `forcedOpinionMeasure` as the `Kernel.traj` kernel at time `0`. -/
theorem forcedOpinionMeasure_eq_traj {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) :
    forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh =
      ProbabilityTheory.Kernel.traj
        (opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh) 0 (fun _ _ ↦ false) := by
  rw [forcedOpinionMeasure_def, ProbabilityTheory.Kernel.trajMeasure, Measure.map_dirac,
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-! ### 4. Conditional expectation, cylinder transitions, and delayed belief recursion -/

/-- **Conditional expectation identity** `E[Z_{i, n + 1} | ℱ_n] = stepProb ... n ω i` for the
Ionescu–Tulcea opinion process. -/
theorem condExp_forcedOpinion_succ {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ) (i : Fin N) :
    (forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh)[
        fun ω ↦ if ω (n + 1) i then (1 : ℝ) else 0 | MeasureTheory.Filtration.piLE n] =ᵐ[
        forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh]
      fun ω ↦ stepProb S S_mat b c₁ c₂ X₀ n ω i := by
  let κ := opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh
  let x₀ : (i : Finset.Iic 0) → Fin N → Bool := fun _ _ ↦ false
  let f : (ℕ → Fin N → Bool) → ℝ := fun ω ↦ if ω (n + 1) i then (1 : ℝ) else 0
  have hmeas_g : Measurable (fun v : Fin N → Bool ↦ if v i then (1 : ℝ) else 0) := .of_discrete
  have hf_int : Integrable f (Kernel.traj κ 0 x₀) :=
    Integrable.of_bound (hmeas_g.comp (measurable_pi_apply (n + 1))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by by_cases h : ω (n + 1) i = true <;> simp [f, h])
  have hce : (Kernel.traj κ 0 x₀)[f | MeasureTheory.Filtration.piLE n] =ᵐ[Kernel.traj κ 0 x₀]
      fun ω ↦ ∫ y, f y ∂Kernel.traj κ n (frestrictLe n ω) :=
    Kernel.condExp_traj (X := fun _ ↦ Fin N → Bool) (Nat.zero_le n) hf_int
  have hpt : ∀ ω : ℕ → Fin N → Bool,
      ∫ y, f y ∂Kernel.traj κ n (frestrictLe n ω) = stepProb S S_mat b c₁ c₂ X₀ n ω i := fun ω ↦ by
    have hmap : (Kernel.traj κ n (frestrictLe n ω)).map (fun y : ℕ → Fin N → Bool ↦ y (n + 1)) =
        κ n (frestrictLe n ω) := by
      rw [← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self]
    have hint_eq : ∫ y, f y ∂Kernel.traj κ n (frestrictLe n ω) =
        ∫ v, (if v i then (1 : ℝ) else 0) ∂κ n (frestrictLe n ω) := by
      rw [← hmap, integral_map (measurable_pi_apply (n + 1)).aemeasurable
        hmeas_g.aestronglyMeasurable]
    exact hint_eq.trans ((integral_opinionStepKernel_indicator hS hS_nn hb_nn hrow hX₀ hpre hnh n
      (frestrictLe n ω) i).trans (stepProb_extendPrefix_frestrictLe hS S_mat b c₁ c₂ X₀ n ω i))
  rw [forcedOpinionMeasure_eq_traj hS hS_nn hb_nn hrow hX₀ hpre hnh]
  exact hce.trans (ae_of_all _ hpt)

/-- One-step prefix-and-next-state cylinder transition formula for `forcedOpinionMeasure`. -/
theorem forcedOpinion_measure_preimage_frestrictLe_inter_succ {N : ℕ}
    {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ)
    {A : Set ((m : Finset.Iic n) → Fin N → Bool)} (hA : MeasurableSet A) (v : Fin N → Bool) :
    forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh
        {ω | frestrictLe n ω ∈ A ∧ ω (n + 1) = v} =
      ∫⁻ u in A, opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh n u {v}
        ∂((forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh).map (frestrictLe n)) := by
  let μ := forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh
  let κ := opinionStepKernel hS hS_nn hb_nn hrow hX₀ hpre hnh
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ Fin N → Bool) (μ₀ := Measure.dirac (fun _ ↦ false)) (κ := κ) (a := n)
  change (μ.map (frestrictLe n)) ⊗ₘ κ n = μ.map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) at hcomp
  have hset : {ω : ℕ → Fin N → Bool | frestrictLe n ω ∈ A ∧ ω (n + 1) = v} =
      (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ⁻¹' (A ×ˢ {v}) := by
    ext ω
    simp [Set.mem_prod]
  rw [hset, ← Measure.map_apply (by fun_prop) (hA.prod (measurableSet_singleton v)), ← hcomp,
    Measure.compProd_apply_prod hA (measurableSet_singleton v)]

/-- Exact sum reindexing between post-activation memory sets `S.sets j i t` (`T < t`) and
`delayOffsets S j i`. -/
theorem IsFinitelyRecent.sum_sets_eq_sum_delayOffsets {N : ℕ} {S : MemorySchedule N}
    (hS : IsFinitelyRecent S) (j i : Fin N) {t : ℕ} (ht : S.activationTime < t)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ S.sets j i t, f m = ∑ k ∈ delayOffsets S j i, f (t - k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ t - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    have hk_le := (hS.mem_delayOffsets_bounds hk).2
    exact (hS.mem_sets_iff_delayOffsets j i ht (t - k)).mpr ⟨k, hk, by omega, rfl⟩
  · intro a ha b hb hab
    have ha_le := (hS.mem_delayOffsets_bounds ha).2
    have hb_le := (hS.mem_delayOffsets_bounds hb).2
    omega
  · intro m hm
    obtain ⟨k, hk, _, rfl⟩ := (hS.mem_sets_iff_delayOffsets j i ht m).mp hm
    exact ⟨k, hk, rfl⟩

/-- Agent belief `P_i(t) = ℙ(Z_{i, t} = 1)` under `forcedOpinionMeasure`. -/
noncomputable def forcedBelief {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) : ℝ :=
  (forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh).real {ω | ω t i = true}

theorem forcedBelief_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) :
    forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i =
      (forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh).real {ω | ω t i = true} := rfl

/-- Bot-free agent belief `P_i(t) = ℙ(Z_{i, t} = 1)` under `opinionMeasure`. -/
noncomputable def opinionBelief {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) : ℝ :=
  (opinionMeasure hS hsto hX₀ hpre hnh).real {ω | ω t i = true}

theorem opinionBelief_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) :
    opinionBelief hS hsto hX₀ hpre hnh t i =
      (opinionMeasure hS hsto hX₀ hpre hnh).real {ω | ω t i = true} := rfl

/-- Identification of `opinionBelief` with `forcedBelief` at zero bot forcing. -/
theorem opinionBelief_eq_forcedBelief {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) :
    opinionBelief hS hsto hX₀ hpre hnh t i =
      forcedBelief hS (S_mat := S_mat) (b := 0) (Matrix.mem_rowStochastic_iff_sum.mp hsto).1
        (fun _ ↦ le_rfl)
        (fun j ↦ by rw [Pi.zero_apply, add_zero, (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 j])
        hX₀ hpre hnh t i := by
  simp only [opinionBelief_def, forcedBelief_def, opinionMeasure_def]

/-- Every agent belief lies in `[0, 1]`. -/
theorem forcedBelief_mem_Icc {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) :
    0 ≤ forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i ∧
      forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Belief expressed as expectation of the `{0, 1}` indicator random variable `Z_{i, t}`. -/
theorem forcedBelief_eq_integral {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) (i : Fin N) :
    forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i =
      ∫ ω, (if ω t i then (1 : ℝ) else 0)
        ∂(forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh) := by
  have heq : (fun ω : ℕ → Fin N → Bool ↦ if ω t i then (1 : ℝ) else 0) =
      {ω : ℕ → Fin N → Bool | ω t i = true}.indicator 1 := by
    ext ω
    by_cases h : ω t i = true <;> simp [h]
  have hmeas : MeasurableSet {ω : ℕ → Fin N → Bool | ω t i = true} :=
    (measurableSet_singleton true).preimage ((measurable_pi_apply i).comp (measurable_pi_apply t))
  rw [forcedBelief_def, heq, integral_indicator_one hmeas]

/-- Initial belief at `t = 1` equals `(∑ j, S_mat i j) * X₀ + b i`. -/
@[simp]
theorem forcedBelief_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (i : Fin N) :
    forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh 1 i = (∑ j : Fin N, S_mat i j) * X₀ + b i := by
  let μ := forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh
  have hce := condExp_forcedOpinion_succ hS hS_nn hb_nn hrow hX₀ hpre hnh 0 i
  calc forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh 1 i
      = ∫ ω, (if ω 1 i then (1 : ℝ) else 0) ∂μ :=
        forcedBelief_eq_integral hS hS_nn hb_nn hrow hX₀ hpre hnh 1 i
    _ = ∫ ω, μ[fun ω ↦ if ω 1 i then (1 : ℝ) else 0 | Filtration.piLE 0] ω ∂μ :=
        (integral_condExp (Filtration.piLE.le 0)).symm
    _ = ∫ ω, stepProb S S_mat b c₁ c₂ X₀ 0 ω i ∂μ := integral_congr_ae hce
    _ = ∫ _ : ℕ → Fin N → Bool, ((∑ j : Fin N, S_mat i j) * X₀ + b i) ∂μ := by
        simp_rw [stepProb_zero]
    _ = (∑ j : Fin N, S_mat i j) * X₀ + b i := by
        rw [integral_const, probReal_univ, one_smul]

/-- Initial bot-free belief at `t = 1` equals `X₀`. -/
@[simp]
theorem opinionBelief_one {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hsto : S_mat ∈ Matrix.rowStochastic ℝ (Fin N))
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (i : Fin N) :
    opinionBelief hS hsto hX₀ hpre hnh 1 i = X₀ := by
  rw [opinionBelief_eq_forcedBelief, forcedBelief_one,
    (Matrix.mem_rowStochastic_iff_sum.mp hsto).2 i, one_mul, Pi.zero_apply, add_zero]

/-- **Pre- and post-activation belief equation** for `t = n + 2 ≥ 2`:
`P_i(n + 2) = effectiveDrift S_mat b c₁ i + c₂ i * ∑ j, S_mat i j * ∑ m ∈ ..., P_j(m)`. -/
theorem forcedBelief_succ {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (n : ℕ) (i : Fin N) :
    forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (n + 2) i =
      effectiveDrift S_mat b c₁ i +
        c₂ i * ∑ j : Fin N, S_mat i j *
          ∑ m ∈ S.sets j i (n + 1), forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh m j := by
  let μ := forcedOpinionMeasure hS hS_nn hb_nn hrow hX₀ hpre hnh
  have hint_ind : ∀ m (j : Fin N),
      Integrable (fun ω : ℕ → Fin N → Bool ↦ if ω m j then (1 : ℝ) else 0) μ :=
    fun m j ↦ Integrable.of_bound
      ((Measurable.of_discrete (f := fun v : Fin N → Bool ↦ if v j then (1 : ℝ) else 0)).comp
        (measurable_pi_apply m)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by by_cases h : ω m j = true <;> simp [h])
  have hce := condExp_forcedOpinion_succ hS hS_nn hb_nn hrow hX₀ hpre hnh (n + 1) i
  have hterm : ∀ j : Fin N,
      Integrable (fun ω : ℕ → Fin N → Bool ↦
        S_mat i j * ∑ m ∈ S.sets j i (n + 1), if ω m j then (1 : ℝ) else 0) μ :=
    fun j ↦ (integrable_finsetSum _ fun m _ ↦ hint_ind m j).const_mul (S_mat i j)
  calc forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (n + 2) i
      = ∫ ω, (if ω (n + 2) i then (1 : ℝ) else 0) ∂μ :=
        forcedBelief_eq_integral hS hS_nn hb_nn hrow hX₀ hpre hnh (n + 2) i
    _ = ∫ ω, μ[fun ω ↦ if ω (n + 2) i then (1 : ℝ) else 0 | Filtration.piLE (n + 1)] ω ∂μ :=
        (integral_condExp (Filtration.piLE.le (n + 1))).symm
    _ = ∫ ω, stepProb S S_mat b c₁ c₂ X₀ (n + 1) ω i ∂μ := integral_congr_ae hce
    _ = ∫ ω, (effectiveDrift S_mat b c₁ i +
          c₂ i * ∑ j : Fin N, S_mat i j *
            ∑ m ∈ S.sets j i (n + 1), if ω m j then (1 : ℝ) else 0) ∂μ := by
        simp_rw [stepProb_succ]
    _ = effectiveDrift S_mat b c₁ i +
          c₂ i * ∑ j : Fin N, S_mat i j *
            ∑ m ∈ S.sets j i (n + 1), forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh m j := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ ↦ hterm j).const_mul
          (c₂ i)), integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum _ fun j _ ↦ hterm j]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hint_ind m j]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact (forcedBelief_eq_integral hS hS_nn hb_nn hrow hX₀ hpre hnh m j).symm

/-- **Post-activation delay recursion** (`t ≥ S.activationTime + 2`) expressed directly over
`delayOffsets S j i`. -/
theorem forcedBelief_post {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    {t : ℕ} (ht : S.activationTime + 2 ≤ t) (i : Fin N) :
    forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh t i =
      effectiveDrift S_mat b c₁ i +
        c₂ i * ∑ j : Fin N, S_mat i j *
          ∑ k ∈ delayOffsets S j i,
            forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - 1 - k) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hlt : S.activationTime < m + (S.activationTime + 1) := by omega
  have hsucc := forcedBelief_succ hS hS_nn hb_nn hrow hX₀ hpre hnh (m + S.activationTime) i
  rw [show m + S.activationTime + 2 = m + (S.activationTime + 2) by omega,
    show m + S.activationTime + 1 = m + (S.activationTime + 1) by omega] at hsucc
  rw [hsucc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simpa [show m + (S.activationTime + 2) - 1 = m + (S.activationTime + 1) by omega] using
    hS.sum_sets_eq_sum_delayOffsets j i hlt
      (fun r ↦ forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh r j)

/-- Stacked `(L + 1)`-block belief vector `(P(t), P(t - 1), …, P(t - L))` in
`Fin (memoryDepth S + 1) × Fin N → ℝ`. -/
noncomputable def beliefBlockVec {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) :
    (Fin (memoryDepth S + 1) × Fin N) → ℝ :=
  fun r ↦ forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - r.1.1) r.2

theorem beliefBlockVec_def {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ) :
    beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t =
      fun r ↦ forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - r.1.1) r.2 := rfl

@[simp, grind =]
theorem beliefBlockVec_apply {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂) (t : ℕ)
    (r : Fin (memoryDepth S + 1) × Fin N) :
    beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t r =
      forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - r.1.1) r.2 := rfl

/-- **Repaired `(L + 1)`-block companion recursion** for post-activation beliefs (`t ≥ T + 1`):
`beliefBlockVec (t + 1) = repairedCompanion S ... *ᵥ beliefBlockVec t + headBlockVec (...)`. -/
theorem beliefBlockVec_recurrence {N : ℕ} {S : MemorySchedule N} (hS : IsFinitelyRecent S)
    {S_mat : Matrix (Fin N) (Fin N) ℝ} (hS_nn : ∀ i j, 0 ≤ S_mat i j)
    {b : Fin N → ℝ} (hb_nn : ∀ i, 0 ≤ b i) (hrow : ∀ i, ∑ j, S_mat i j + b i ≤ 1)
    {c₁ c₂ : Fin N → ℝ} {X₀ : ℝ} (hX₀ : 0 ≤ X₀ ∧ X₀ ≤ 1)
    (hpre : ∀ i, ∀ K < S.activationTime, 0 ≤ c₁ i + c₂ i * K ∧ c₁ i + c₂ i * K ≤ 1)
    (hnh : IsNonHomoFeasible S.memorySize c₁ c₂)
    {t : ℕ} (ht : S.activationTime + 1 ≤ t) :
    beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh (t + 1) =
      repairedCompanion S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S) *ᵥ
          beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t +
        headBlockVec (effectiveDrift S_mat b c₁) := by
  ext ⟨k, i⟩
  rw [Pi.add_apply, repairedCompanion_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Fin.cases ?_ (fun m ↦ ?_) k
  · rw [beliefBlockVec_apply, Fin.val_zero, Nat.sub_zero, headBlockVec_apply, Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      forcedBelief_post hS hS_nn hb_nn hrow hX₀ hpre hnh (by omega) i, Fin.sum_univ_succ]
    have h0 : ∑ j : Fin N,
        blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S))
            (0, i) (0, j) *
          beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (0, j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [blockCompanion_apply, Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        shiftedBlockCoeffs_zero, Matrix.zero_apply, zero_mul]
    rw [h0, zero_add, add_comm]
    congr 1
    have hterm : ∀ (m : Fin (memoryDepth S)) (j : Fin N),
        blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S))
            (0, i) (m.succ, j) *
          beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (m.succ, j) =
          c₂ i * (S_mat i j *
            (if m.1 + 1 ∈ delayOffsets S j i then
              forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - (m.1 + 1)) j
             else 0)) := fun m j ↦ by
      rw [blockCompanion_apply, Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        shiftedBlockCoeffs_succ, Matrix.hadamard_apply, nonHomoCoeffMatrix_apply,
        indicatorMatrix_apply, beliefBlockVec_apply, Fin.val_succ]
      by_cases hmem : m.1 + 1 ∈ delayOffsets S j i <;> simp [hmem, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hsub : delayOffsets S j i ⊆ Finset.Icc 1 (memoryDepth S) := fun d hd ↦
      Finset.mem_Icc.mpr ⟨(hS.mem_delayOffsets_bounds hd).1, le_memoryDepth_of_mem_delayOffsets hd⟩
    have hbij :
        ∑ m : Fin (memoryDepth S), (if m.1 + 1 ∈ delayOffsets S j i then
            forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - (m.1 + 1)) j else 0) =
          ∑ d ∈ Finset.Icc 1 (memoryDepth S), (if d ∈ delayOffsets S j i then
            forcedBelief hS hS_nn hb_nn hrow hX₀ hpre hnh (t - d) j else 0) := by
      refine Finset.sum_bij (fun m _ ↦ m.1 + 1)
        (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, m.2⟩)
        (fun a _ b _ h ↦ Fin.ext (by omega)) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hd1, hdL⟩ := Finset.mem_Icc.mp hd
      exact ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    symm
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.add_sub_cancel]
  · rw [beliefBlockVec_apply, Fin.val_succ, Nat.succ_sub_succ, headBlockVec_apply, Fin.val_succ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)), add_zero]
    have hrow_m : ∀ l : Fin (memoryDepth S + 1),
        ∑ j : Fin N,
            blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S))
                (m.succ, i) (l, j) *
              beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (l, j) =
          if l = m.castSucc then
            beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (m.castSucc, i)
          else 0 := fun l ↦ by
      by_cases hlm : l = m.castSucc
      · subst hlm
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hcol : ∀ j : Fin N,
            blockCompanion (shiftedBlockCoeffs S (nonHomoCoeffMatrix c₂ S_mat) (memoryDepth S))
                (m.succ, i) (m.castSucc, j) *
              beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (m.castSucc, j) =
              if j = i then
                beliefBlockVec hS hS_nn hb_nn hrow hX₀ hpre hnh t (m.castSucc, i)
              else 0 := fun j ↦ by
          rw [blockCompanion_apply, Fin.val_succ,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)), Fin.val_castSucc,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          by_cases hji : j = i
          · subst hji; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hji)), zero_mul,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
        simp_rw [hcol]
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlm)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : l.1 ≠ m.1 := fun h ↦ hlm (Fin.ext (by rw [Fin.val_castSucc]; exact h))
        simp [blockCompanion_apply, hne]
    simp_rw [hrow_m]
    simp

end Papers.arxiv_2608_10491
