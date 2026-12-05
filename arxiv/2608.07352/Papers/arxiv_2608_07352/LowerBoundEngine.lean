module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Adaptive Query Lower-Bound Engine

This module provides the shared query-by-query simulation and Pascal-identity multi-block
lower-bound machinery used across Sections 2.2 and 3 of arXiv:2608.07352:

* Product-measure update identities `measure_pi_eq_lintegral_update` and
  `measure_pi_eq_lintegral_update_symm` allowing induction over hidden blocks without changing the
  ambient product type `Fin k → α`.
* The query-by-query simulator (`SimState`, `nextQuery`, `applyAnswer`, `simRun`, `finalOutput`)
  and its exact equivalence with batched `AdaptiveQueryAlg.run` under `QueryBound`.
* Block-local oracles `blockOracle` and unified Pascal-identity adaptive bounds:
  - `pascal_hitAll_bound`: hitting all `k` independent blocks in `M` adaptive queries has
    probability at most `C(M, k) * p ^ k`.
  - `neverHit_recovery_measure_zero`: under an atomless block distribution, recovering a target
    containing an injective block-identifying point without hitting all `k` blocks has probability
    `0`.
  - `pascal_discrete_recovery_bound`: for finite uniform blocks (`|α| = κ`), recovering an
    injectively encoded target across `k` blocks in `M` adaptive queries has probability at most
    `C(M + k, k) * (1 / κ) ^ k`.
* Stirling-type exponential bounds (`choose_mul_pow_le_exp_pow`) and Yao's minimax averaging lemma
  (`yao_lower_bound`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace Papers.arxiv_2608_07352

/-! ### Product-Measure Update Identities & Combinatorial Bounds -/

section ProductUpdate

/-- Updating a single coordinate `i₀` of `u ~ ν^⊗k` with an independent draw `a ~ ν` preserves
the product probability measure `Measure.pi (fun _ : Fin k ↦ ν)`. -/
theorem measurePreserving_update_pi {k : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : Fin k) :
    MeasurePreserving (fun p : α × (Fin k → α) ↦ Function.update p.2 i₀ p.1)
      (ν.prod (Measure.pi fun _ : Fin k ↦ ν)) (Measure.pi fun _ : Fin k ↦ ν) := by
  have hmeas : Measurable fun p : α × (Fin k → α) ↦ Function.update p.2 i₀ p.1 := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hji : j = i₀
    · subst hji
      simpa using measurable_fst
    · have hfn : (fun p : α × (Fin k → α) ↦ Function.update p.2 i₀ p.1 j) =
          (fun f : Fin k → α ↦ f j) ∘ Prod.snd := by
        funext p
        simp [Function.update, hji]
      rw [hfn]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun p : α × (Fin k → α) ↦ Function.update p.2 i₀ p.1) ⁻¹' Set.univ.pi s =
        s i₀ ×ˢ Set.univ.pi (Function.update s i₀ Set.univ) := by
    ext ⟨a, u⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i₀, fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji; simp
      · simpa [Function.update, hji] using h j
    · rintro ⟨ha, hu⟩ j
      by_cases hji : j = i₀
      · subst hji; simpa using ha
      · simpa [Function.update, hji] using hu j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod :
      ν (s i₀) * ∏ j : Fin k, ν (Function.update s i₀ Set.univ j) = ∏ j : Fin k, ν (s j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ν (Function.update s i₀ Set.univ j))
      (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ν (s j)) (Finset.mem_univ i₀)]
    simp only [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp [Function.update, hji]
  exact hprod

/-- Disintegrating a measurable event `E ⊆ Fin k → α` along coordinate `i₀` (outer integral over
the new value `a : α`, inner measure over `u : Fin k → α`). -/
theorem measure_pi_eq_lintegral_update {k : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : Fin k)
    {E : Set (Fin k → α)} (hE : MeasurableSet E) :
    Measure.pi (fun _ : Fin k ↦ ν) E =
      ∫⁻ a, Measure.pi (fun _ : Fin k ↦ ν) {u | Function.update u i₀ a ∈ E} ∂ν := by
  have hmp := measurePreserving_update_pi ν i₀
  rw [← hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage hmp.measurable)]
  rfl

/-- Symmetric disintegration of a measurable event `E ⊆ Fin k → α` along coordinate `i₀` (outer
integral over `u : Fin k → α`, inner measure over the single coordinate `a : α`). -/
theorem measure_pi_eq_lintegral_update_symm {k : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (i₀ : Fin k)
    {E : Set (Fin k → α)} (hE : MeasurableSet E) :
    Measure.pi (fun _ : Fin k ↦ ν) E =
      ∫⁻ u, ν {a | Function.update u i₀ a ∈ E} ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  have hmp := measurePreserving_update_pi ν i₀
  rw [← hmp.measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm (hE.preimage hmp.measurable)]
  rfl

/-- Elementary exponential upper bound on `C(M, k) * p ^ k` for `k ≥ 1`, `p ≥ 0`:
`C(M, k) * p ^ k ≤ (e * M * p / k) ^ k`. -/
theorem choose_mul_pow_le_exp_pow {M k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp : 0 ≤ p) :
    (Nat.choose M k : ℝ) * p ^ k ≤ (Real.exp 1 * (M : ℝ) * p / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hfact_pos : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchoose_le : (Nat.choose M k : ℝ) * (k ! : ℝ) ≤ (M : ℝ) ^ k := by
    have h1 : Nat.choose M k * k ! = Nat.descFactorial M k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : Nat.descFactorial M k ≤ M ^ k := Nat.descFactorial_le_pow M k
    exact_mod_cast h1 ▸ h2
  have hchoose : (Nat.choose M k : ℝ) ≤ (M : ℝ) ^ k / (k ! : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hchoose_le
  have hexp : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hterm :
        (k : ℝ) ^ k / (k ! : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i ! : ℝ))
        (fun i _ ↦ by positivity) hmem
    exact hterm.trans hsum
  have hexp_pow : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    (Nat.choose M k : ℝ) * p ^ k
        ≤ ((M : ℝ) ^ k / (k ! : ℝ)) * p ^ k :=
          mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp k)
    _ = ((k : ℝ) ^ k / (k ! : ℝ)) * ((M : ℝ) * p / (k : ℝ)) ^ k := by
          rw [div_pow, mul_pow]
          field_simp [hkpos.ne', hfact_pos.ne']
    _ ≤ Real.exp (k : ℝ) * ((M : ℝ) * p / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hexp (pow_nonneg (by positivity) k)
    _ = (Real.exp 1 * (M : ℝ) * p / (k : ℝ)) ^ k := by
          rw [hexp_pow, ← mul_pow]
          congr 1
          ring

/-- **Yao's Minimax Principle (Tonelli averaging)**: if a measurable randomized algorithm `R`
succeeds on every instance `θ` with probability at least `p` (under `R.prob`), while every
deterministic realization `R.alg ω` succeeds with probability at most `B` under a prior probability
measure `μ` on `Θ`, then `p ≤ B`. -/
theorem yao_lower_bound {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Θ} [IsProbabilityMeasure μ]
    {S : Set (Ω × Θ)} (hS : MeasurableSet S)
    {p B : ℝ≥0∞}
    (hsucc : ∀ θ, p ≤ P {ω | (ω, θ) ∈ S})
    (hdet : ∀ ω, μ {θ | (ω, θ) ∈ S} ≤ B) : p ≤ B := by
  have h1 : p ≤ (P.prod μ) S := by
    rw [Measure.prod_apply_symm hS]
    calc
      p = ∫⁻ _ : Θ, p ∂μ := by simp
      _ ≤ ∫⁻ θ, P {ω | (ω, θ) ∈ S} ∂μ := lintegral_mono hsucc
  have h2 : (P.prod μ) S ≤ B := by
    rw [Measure.prod_apply hS]
    calc
      ∫⁻ ω, μ {θ | (ω, θ) ∈ S} ∂P ≤ ∫⁻ _ : Ω, B ∂P := lintegral_mono hdet
      _ = B := by simp
  exact h1.trans h2

end ProductUpdate

/-! ### Query-by-Query Simulator for Batched `AdaptiveQueryAlg` -/

section Simulator

variable {Q Ans Out : Type*}

/-- State of the query-by-query simulator for a batched `AdaptiveQueryAlg`:
`(completed transcript, active batch, index into active batch, pairs collected in active batch)`.
Represented as a product tuple so it inherits Mathlib's canonical `MeasurableSpace`. -/
abbrev SimState (Q Ans : Type*) :=
  FinSeq (Q × Ans) × FinSeq Q × ℕ × FinSeq (Q × Ans)

/-- Initial simulator state before any queries are issued. -/
def initSimState : SimState Q Ans :=
  (FinSeq.empty, FinSeq.empty, 0, FinSeq.empty)

/-- The next single query issued by `alg` from simulator state `st`, or `none` if `alg` has
halted or emitted an empty batch. -/
def nextQuery (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) : Option Q :=
  if h : st.2.2.1 < st.2.1.1 then
    some (st.2.1.2 ⟨st.2.2.1, h⟩)
  else
    match alg.step st.1 with
    | .inl _ => none
    | .inr batch =>
      if hb : 0 < batch.1 then some (batch.2 ⟨0, hb⟩) else none

/-- Advance simulator state `st` by feeding oracle answer `a` to `nextQuery alg st`. -/
def applyAnswer (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) (a : Ans) :
    SimState Q Ans :=
  if h : st.2.2.1 < st.2.1.1 then
    let q := st.2.1.2 ⟨st.2.2.1, h⟩
    let inProg' := FinSeq.append st.2.2.2 (FinSeq.singleton (q, a))
    if st.2.2.1 + 1 < st.2.1.1 then
      (st.1, st.2.1, st.2.2.1 + 1, inProg')
    else
      (FinSeq.append st.1 inProg', FinSeq.empty, 0, FinSeq.empty)
  else
    match alg.step st.1 with
    | .inl _ => st
    | .inr batch =>
      if hb : 0 < batch.1 then
        let q := batch.2 ⟨0, hb⟩
        let inProg' := FinSeq.singleton (q, a)
        if 1 < batch.1 then
          (st.1, batch, 1, inProg')
        else
          (FinSeq.append st.1 inProg', FinSeq.empty, 0, FinSeq.empty)
      else st

/-- Run the query-by-query simulator for `m` single-query steps against oracle `o`. -/
def simRun (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) :
    ℕ → SimState Q Ans → SimState Q Ans
  | 0, st => st
  | m + 1, st =>
    match nextQuery alg st with
    | none => st
    | some q => simRun alg o m (applyAnswer alg st (o q))

/-- Final output of `alg` at simulator state `st` (defined when no batch is in progress and
`alg.step st.1 = Sum.inl out`). -/
def finalOutput (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) : Option Out :=
  if st.2.2.1 < st.2.1.1 then none
  else
    match alg.step st.1 with
    | .inl out => some out
    | .inr _ => none

theorem nextQuery_eq (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) :
    nextQuery alg st =
      if h : st.2.2.1 < st.2.1.1 then some (st.2.1.2 ⟨st.2.2.1, h⟩)
      else match alg.step st.1 with
        | .inl _ => none
        | .inr batch => if hb : 0 < batch.1 then some (batch.2 ⟨0, hb⟩) else none := by rfl

theorem applyAnswer_eq (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) (a : Ans) :
    applyAnswer alg st a =
      if h : st.2.2.1 < st.2.1.1 then
        let q := st.2.1.2 ⟨st.2.2.1, h⟩
        let inProg' := FinSeq.append st.2.2.2 (FinSeq.singleton (q, a))
        if st.2.2.1 + 1 < st.2.1.1 then (st.1, st.2.1, st.2.2.1 + 1, inProg')
        else (FinSeq.append st.1 inProg', FinSeq.empty, 0, FinSeq.empty)
      else match alg.step st.1 with
        | .inl _ => st
        | .inr batch =>
          if hb : 0 < batch.1 then
            let q := batch.2 ⟨0, hb⟩
            let inProg' := FinSeq.singleton (q, a)
            if 1 < batch.1 then (st.1, batch, 1, inProg')
            else (FinSeq.append st.1 inProg', FinSeq.empty, 0, FinSeq.empty)
          else st := by rfl

@[simp]
theorem simRun_zero (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (st : SimState Q Ans) :
    simRun alg o 0 st = st := by rfl

theorem simRun_succ (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (m : ℕ)
    (st : SimState Q Ans) :
    simRun alg o (m + 1) st =
      match nextQuery alg st with
      | none => st
      | some q => simRun alg o m (applyAnswer alg st (o q)) := by rfl

theorem finalOutput_eq (alg : AdaptiveQueryAlg Q Ans Out) (st : SimState Q Ans) :
    finalOutput alg st =
      if st.2.2.1 < st.2.1.1 then none
      else match alg.step st.1 with
        | .inl out => some out
        | .inr _ => none := by rfl

/-- Additivity of `simRun`: running `m₁ + m₂` steps is running `m₁` steps then `m₂` steps. -/
theorem simRun_add (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans) (m₁ m₂ : ℕ)
    (st : SimState Q Ans) :
    simRun alg o (m₁ + m₂) st = simRun alg o m₂ (simRun alg o m₁ st) := by
  induction m₁ generalizing st with
  | zero => simp [simRun]
  | succ k ih =>
    rw [Nat.succ_add, simRun, simRun]
    cases hq : nextQuery alg st with
    | none =>
      clear ih
      induction m₂ with
      | zero => rfl
      | succ j _ =>
        rw [simRun, hq]
    | some q =>
      exact ih (applyAnswer alg st (o q))

/-- Extensionality helper for `FinSeq α`. -/
private theorem finSeq_ext {α : Type*} {s t : FinSeq α} (h1 : s.1 = t.1)
    (h2 : ∀ (i : ℕ) (hi : i < s.1), s.2 ⟨i, hi⟩ = t.2 ⟨i, h1 ▸ hi⟩) : s = t := by
  rcases s with ⟨m, f⟩
  rcases t with ⟨n, g⟩
  simp only at h1
  subst h1
  congr 1
  funext ⟨i, hi⟩
  exact h2 i hi

/-- Prefix of a `FinSeq` of length `j ≤ s.1`. -/
private def finSeqTake {α : Type*} (s : FinSeq α) (j : ℕ) (hj : j ≤ s.1) : FinSeq α :=
  ⟨j, fun i ↦ s.2 ⟨i.val, lt_of_lt_of_le i.isLt hj⟩⟩

private theorem finSeqTake_append_singleton {α : Type*} (s : FinSeq α) {j : ℕ} (hj : j < s.1) :
    FinSeq.append (finSeqTake s j hj.le) (FinSeq.singleton (s.2 ⟨j, hj⟩)) =
      finSeqTake s (j + 1) hj := by
  change (⟨j + 1, Fin.append (finSeqTake s j hj.le).2
    (FinSeq.singleton (s.2 ⟨j, hj⟩)).2⟩ : FinSeq α) = ⟨j + 1, (finSeqTake s (j + 1) hj).2⟩
  congr 1
  funext ⟨i, hi⟩
  by_cases hij : i < j
  · have h := Fin.append_left (finSeqTake s j hj.le).2
      (FinSeq.singleton (s.2 ⟨j, hj⟩)).2 ⟨i, hij⟩
    dsimp only [finSeqTake] at h ⊢
    exact h
  · have hieq : i = j := by omega
    subst hieq
    have h := Fin.append_right (finSeqTake s i hj.le).2
      (FinSeq.singleton (s.2 ⟨i, hj⟩)).2 ⟨0, Nat.zero_lt_one⟩
    exact h.trans (FinSeq.singleton_snd (s.2 ⟨i, hj⟩) ⟨0, Nat.zero_lt_one⟩)

private theorem finSeqTake_self {α : Type*} (s : FinSeq α) :
    finSeqTake s s.1 le_rfl = s :=
  finSeq_ext rfl fun _ _ ↦ rfl

/-- Executing a full nonempty batch of length `b` in `simRun` consumes `b` single-query steps and
commits `batch.map (q ↦ (q, o q))` to `completed`. -/
private theorem simRun_batch_complete (alg : AdaptiveQueryAlg Q Ans Out) (o : Q → Ans)
    (hist : FinSeq (Q × Ans)) (batch : FinSeq Q) (hb : 0 < batch.1)
    (hstep : alg.step hist = Sum.inr batch) :
    simRun alg o batch.1 (hist, FinSeq.empty, 0, FinSeq.empty) =
      (FinSeq.append hist (batch.map fun q ↦ (q, o q)), FinSeq.empty, 0, FinSeq.empty) := by
  set mapped := batch.map fun q ↦ (q, o q)
  have hmlen : mapped.1 = batch.1 := rfl
  have hmid : ∀ rem j (hj : j + (rem + 1) = batch.1),
      simRun alg o (rem + 1) (hist, batch, j, finSeqTake mapped j (by omega)) =
        (FinSeq.append hist mapped, FinSeq.empty, 0, FinSeq.empty) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hlt : j < batch.1 := by omega
      have hnq : nextQuery alg (hist, batch, j, finSeqTake mapped j (by omega)) =
          some (batch.2 ⟨j, hlt⟩) := by
        simp [nextQuery, hlt]
      rw [simRun, hnq]
      dsimp only
      have hmlt : j < mapped.1 := by omega
      have happ : FinSeq.append (finSeqTake mapped j (by omega))
          (FinSeq.singleton (batch.2 ⟨j, hlt⟩, o (batch.2 ⟨j, hlt⟩))) =
          finSeqTake mapped (j + 1) (by omega) :=
        finSeqTake_append_singleton mapped (j := j) hmlt
      have hlast : ¬ j + 1 < batch.1 := by omega
      have htake_eq : finSeqTake mapped (j + 1) (by omega) = mapped := by
        have h1 : j + 1 = mapped.1 := by omega
        exact finSeq_ext h1 fun i hi ↦ rfl
      have haa : applyAnswer alg (hist, batch, j, finSeqTake mapped j (by omega))
          (o (batch.2 ⟨j, hlt⟩)) =
          (FinSeq.append hist mapped, FinSeq.empty, 0, FinSeq.empty) := by
        simp [applyAnswer, hlt, hlast, happ, htake_eq]
      rw [haa, simRun]
    | succ r ih =>
      intro j hj
      have hlt : j < batch.1 := by omega
      have hnq : nextQuery alg (hist, batch, j, finSeqTake mapped j (by omega)) =
          some (batch.2 ⟨j, hlt⟩) := by
        simp [nextQuery, hlt]
      rw [simRun, hnq]
      dsimp only
      have hmlt : j < mapped.1 := by omega
      have happ : FinSeq.append (finSeqTake mapped j (by omega))
          (FinSeq.singleton (batch.2 ⟨j, hlt⟩, o (batch.2 ⟨j, hlt⟩))) =
          finSeqTake mapped (j + 1) (by omega) :=
        finSeqTake_append_singleton mapped (j := j) hmlt
      have hlast : j + 1 < batch.1 := by omega
      have haa : applyAnswer alg (hist, batch, j, finSeqTake mapped j (by omega))
          (o (batch.2 ⟨j, hlt⟩)) =
          (hist, batch, j + 1, finSeqTake mapped (j + 1) (by omega)) := by
        simp [applyAnswer, hlt, hlast, happ]
      rw [haa]
      exact ih (j + 1) (by omega)
  have hnq0 : nextQuery alg (hist, FinSeq.empty, 0, FinSeq.empty) = some (batch.2 ⟨0, hb⟩) := by
    simp [nextQuery, hstep, hb]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hb
  have hblen : batch.1 = r + 1 := by omega
  clear hr
  rw [hblen, simRun, hnq0]
  dsimp only
  have hs1 : (FinSeq.singleton (batch.2 ⟨0, hb⟩, o (batch.2 ⟨0, hb⟩))).1 = 1 := rfl
  by_cases h1 : 1 < batch.1
  · have hsing : FinSeq.singleton (batch.2 ⟨0, hb⟩, o (batch.2 ⟨0, hb⟩)) =
        finSeqTake mapped 1 (by omega) := by
      refine finSeq_ext rfl fun i hi ↦ ?_
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    have haa : applyAnswer alg (hist, FinSeq.empty, 0, FinSeq.empty) (o (batch.2 ⟨0, hb⟩)) =
        (hist, batch, 1, finSeqTake mapped 1 (by omega)) := by
      simp [applyAnswer, hstep, hb, h1, hsing]
    rw [haa]
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    subst hr'
    exact hmid r' 1 (by omega)
  · have hr0 : r = 0 := by omega
    subst hr0
    have hsing : FinSeq.singleton (batch.2 ⟨0, hb⟩, o (batch.2 ⟨0, hb⟩)) = mapped := by
      refine finSeq_ext (by omega) fun i hi ↦ ?_
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
    have haa : applyAnswer alg (hist, FinSeq.empty, 0, FinSeq.empty) (o (batch.2 ⟨0, hb⟩)) =
        (FinSeq.append hist mapped, FinSeq.empty, 0, FinSeq.empty) := by
      simp [applyAnswer, hstep, hb, h1, hsing]
    rw [haa, simRun]

/-- **Simulation Equivalence**: if `alg` obeys `QueryBound alg o M` and terminates with output
`out`, then running `simRun` for `M` single-query steps from `initSimState` reaches a halted state
with `finalOutput alg (simRun alg o M initSimState) = some out`. -/
theorem finalOutput_simRun_eq_some_of_outputs {alg : AdaptiveQueryAlg Q Ans Out} {o : Q → Ans}
    {M : ℕ} {out : Out} (hM : alg.QueryBound o M) (hout : alg.Outputs o out) :
    finalOutput alg (simRun alg o M initSimState) = some out := by
  have hrunM : (alg.run o M).2.2 = some out := alg.run_eq_some_of_queryBound hM hout
  have hsim_round : ∀ t,
      simRun alg o (alg.run o t).1.1 initSimState =
        ((alg.run o t).1, FinSeq.empty, 0, FinSeq.empty) := by
    intro t
    induction t with
    | zero =>
      rw [AdaptiveQueryAlg.run_zero]
      cases alg.step FinSeq.empty <;> rfl
    | succ k ih =>
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun : alg.run o k with ⟨hist, r, res⟩
      rw [hrun] at ih
      cases res with
      | some o' => exact ih
      | none =>
        dsimp only
        cases hstep : alg.step hist with
        | inl o' => exact ih
        | inr batch =>
          have hbpos : 0 < batch.1 := by
            by_contra h0
            have hb0 : batch.1 = 0 := Nat.eq_zero_of_not_pos h0
            have hnone_k : (alg.run o k).2.2 = none := by rw [hrun]
            have hnever := alg.run_none_of_empty_batch o hnone_k ⟨batch, by rwa [hrun], hb0⟩
            obtain ⟨t₀, ht₀⟩ := AdaptiveQueryAlg.outputs_iff.mp hout
            rcases le_total k t₀ with hle | hle
            · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
              have hcontr := (hnever d).2
              rw [ht₀] at hcontr
              simp at hcontr
            · have hcontr := congrArg (fun x ↦ x.2.2) (alg.run_eq_of_isSome_le ht₀ hle)
              rw [hnone_k, ht₀] at hcontr
              simp at hcontr
          have hbatch := simRun_batch_complete alg o hist batch hbpos hstep
          dsimp only
          cases alg.step (FinSeq.append hist (batch.map fun q ↦ (q, o q))) <;>
            · simp only [FinSeq.append_fst, FinSeq.map_fst]
              rw [simRun_add, ih, hbatch]
  have hlenM : (alg.run o M).1.1 ≤ M := (AdaptiveQueryAlg.queryBound_iff.mp hM) M
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlenM
  have hstep_inl : alg.step (alg.run o M).1 = Sum.inl out :=
    alg.step_eq_inl_of_run_eq_some hrunM
  have hnq_none : nextQuery alg ((alg.run o M).1, FinSeq.empty, 0, FinSeq.empty) = none := by
    simp [nextQuery, hstep_inl]
  have hstay : ∀ j,
      simRun alg o j ((alg.run o M).1, FinSeq.empty, 0, FinSeq.empty) =
        ((alg.run o M).1, FinSeq.empty, 0, FinSeq.empty) := by
    intro j
    induction j with
    | zero => rfl
    | succ j' _ => rw [simRun, hnq_none]
  rw [hd, simRun_add, hsim_round M, hstay d]
  simp [finalOutput, hstep_inl]

end Simulator

/-! ### Block-Local Oracles and Unified Pascal-Identity Adaptive Lower Bounds -/

section PascalMultiBlock

variable {Q Ans Out α : Type*} {k : ℕ}

/-- A block-local oracle family parameterized by `u : Fin k → α`: queries assigned to `none` or
that miss `Hits i q (u i)` receive `baseOracle q` (independent of `u`); queries assigned to
`some i` that hit `Hits i q (u i)` receive `hitAns i (u i)`. -/
def blockOracle (baseOracle : Q → Ans) (blockOf : Q → Option (Fin k))
    (Hits : Fin k → Q → α → Prop) [∀ i q a, Decidable (Hits i q a)]
    (hitAns : Fin k → α → Ans) (u : Fin k → α) (q : Q) : Ans :=
  match blockOf q with
  | none => baseOracle q
  | some i => if Hits i q (u i) then hitAns i (u i) else baseOracle q

/-- The finite set of blocks `i : Fin k` hit during `m` single-query simulator steps from state
`st` against `blockOracle`. -/
def simHitSet (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (u : Fin k → α) : ℕ → SimState Q Ans → Finset (Fin k)
  | 0, _ => ∅
  | m + 1, st =>
    match nextQuery alg st with
    | none => ∅
    | some q =>
      let o := blockOracle baseOracle blockOf Hits hitAns u
      let rest := simHitSet alg baseOracle blockOf Hits hitAns u m (applyAnswer alg st (o q))
      match blockOf q with
      | none => rest
      | some i => if Hits i q (u i) then insert i rest else rest

/-- Merge fixed coordinates `u₀` on `D` with fresh coordinates `u` on `Dᶜ`. -/
def mergeBlocks (D : Finset (Fin k)) (u₀ u : Fin k → α) : Fin k → α :=
  fun j ↦ if j ∈ D then u₀ j else u j

theorem blockOracle_eq (baseOracle : Q → Ans) (blockOf : Q → Option (Fin k))
    (Hits : Fin k → Q → α → Prop) [∀ i q a, Decidable (Hits i q a)]
    (hitAns : Fin k → α → Ans) (u : Fin k → α) (q : Q) :
    blockOracle baseOracle blockOf Hits hitAns u q =
      match blockOf q with
      | none => baseOracle q
      | some i => if Hits i q (u i) then hitAns i (u i) else baseOracle q := by rfl

@[simp]
theorem simHitSet_zero (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (u : Fin k → α) (st : SimState Q Ans) :
    simHitSet alg baseOracle blockOf Hits hitAns u 0 st = ∅ := by rfl

theorem simHitSet_succ (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (u : Fin k → α) (m : ℕ) (st : SimState Q Ans) :
    simHitSet alg baseOracle blockOf Hits hitAns u (m + 1) st =
      match nextQuery alg st with
      | none => ∅
      | some q =>
        let o := blockOracle baseOracle blockOf Hits hitAns u
        let rest := simHitSet alg baseOracle blockOf Hits hitAns u m (applyAnswer alg st (o q))
        match blockOf q with
        | none => rest
        | some i => if Hits i q (u i) then insert i rest else rest := by rfl

@[simp]
theorem mergeBlocks_apply (D : Finset (Fin k)) (u₀ u : Fin k → α) (j : Fin k) :
    mergeBlocks D u₀ u j = if j ∈ D then u₀ j else u j := by rfl

theorem mergeBlocks_empty (u₀ u : Fin k → α) :
    mergeBlocks (∅ : Finset (Fin k)) u₀ u = u := by
  funext j
  simp [mergeBlocks]

private theorem mergeBlocks_update {D : Finset (Fin k)} {i₀ : Fin k} (hi₀ : i₀ ∉ D)
    (u₀ u : Fin k → α) (a : α) :
    mergeBlocks D u₀ (Function.update u i₀ a) =
      mergeBlocks (insert i₀ D) (Function.update u₀ i₀ a) u := by
  funext j
  by_cases hji : j = i₀
  · subst hji
    simp [mergeBlocks, hi₀]
  · simp [mergeBlocks, hji]

/-- **Unified Continuous/General Pascal Hit-All Bound**:
Let `alg` be any deterministic adaptive algorithm, `ν` a probability measure on `α`, and `p ≥ 0`
such that for every block `i` and query `q` with `blockOf q = some i`, the hit set
`{a | Hits i q a}` is measurable with `ν`-measure at most `p`. Assuming every hit-all event is
measurable, for any fixed revealed set `D : Finset (Fin k)`, fixed `u₀`, and simulator state `st`:
the product measure of `u ~ ν^⊗k` on which `m` queries from `st` hit every block in `Dᶜ` is at
most `C(m, k - |D|) * p ^ (k - |D|)`. -/
theorem pascal_hitAll_bound [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    {p : ℝ} (hp : 0 ≤ p)
    (hHitMeas : ∀ i q, blockOf q = some i → MeasurableSet {a : α | Hits i q a})
    (hHitProb : ∀ i q, blockOf q = some i → ν {a : α | Hits i q a} ≤ ENNReal.ofReal p)
    (hEventMeas : ∀ (m : ℕ) (D : Finset (Fin k)) (u₀ : Fin k → α) (st : SimState Q Ans),
      MeasurableSet {u : Fin k → α |
        Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) m st}) :
    ∀ (m : ℕ) (D : Finset (Fin k)) (u₀ : Fin k → α) (st : SimState Q Ans),
      Measure.pi (fun _ : Fin k ↦ ν)
        {u : Fin k → α |
          Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) m st} ≤
        ENNReal.ofReal ((Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card)) := by
  intro m
  induction m with
  | zero =>
    intro D u₀ st
    by_cases hD : D.card = k
    · have hsub : k - D.card = 0 := by omega
      rw [hsub]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, ENNReal.ofReal_one]
      exact prob_le_one
    · have hne : Dᶜ.Nonempty := by
        have hlt : D.card < Fintype.card (Fin k) := by
          have hle : D.card ≤ k := by simpa using Finset.card_le_univ D
          simp only [Fintype.card_fin]
          omega
        rw [← Finset.card_pos, Finset.card_compl]
        omega
      have hemp :
          {u : Fin k → α |
            Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) 0 st} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, simHitSet, Finset.subset_empty, mem_empty_iff_false, iff_false]
        exact hne.ne_empty
      rw [hemp, measure_empty]
      exact zero_le
  | succ m ih =>
    intro D u₀ st
    by_cases hD : D.card = k
    · have hsub : k - D.card = 0 := by omega
      rw [hsub]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, ENNReal.ofReal_one]
      exact prob_le_one
    · have hDlt : D.card < k := by
        have hle : D.card ≤ k := by simpa using Finset.card_le_univ D
        omega
      cases hnq : nextQuery alg st with
      | none =>
        have hne : Dᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
          omega
        have hemp :
            {u : Fin k → α |
              Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                (mergeBlocks D u₀ u) (m + 1) st} = ∅ := by
          ext u
          simp only [mem_ofPred_eq, simHitSet, hnq, Finset.subset_empty, mem_empty_iff_false,
            iff_false]
          exact hne.ne_empty
        rw [hemp, measure_empty]
        exact zero_le
      | some q =>
        cases hblk : blockOf q with
        | none =>
          have hsub :
              {u : Fin k → α |
                Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                  (mergeBlocks D u₀ u) (m + 1) st} ⊆
              {u : Fin k → α |
                Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                  (mergeBlocks D u₀ u) m (applyAnswer alg st (baseOracle q))} := by
            intro u hu
            simpa [simHitSet, hnq, blockOracle, hblk] using hu
          have hle1 := (measure_mono hsub).trans (ih D u₀ (applyAnswer alg st (baseOracle q)))
          have hchoose : (Nat.choose m (k - D.card) : ℝ) ≤ Nat.choose (m + 1) (k - D.card) := by
            exact_mod_cast Nat.choose_le_succ m (k - D.card)
          exact hle1.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp _)))
        | some i₀ =>
          by_cases hi₀D : i₀ ∈ D
          · let ans := if Hits i₀ q (u₀ i₀) then hitAns i₀ (u₀ i₀) else baseOracle q
            have hsub :
                {u : Fin k → α |
                  Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u) (m + 1) st} ⊆
                {u : Fin k → α |
                  Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u) m (applyAnswer alg st ans)} := by
              intro u hu
              have hmerge_i₀ : mergeBlocks D u₀ u i₀ = u₀ i₀ := by simp [mergeBlocks, hi₀D]
              simp only [mem_ofPred_eq, simHitSet, hnq, blockOracle, hblk, hmerge_i₀] at hu
              change Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                (mergeBlocks D u₀ u) m (applyAnswer alg st ans)
              intro j hj
              have hjne : j ≠ i₀ := fun heq ↦ (Finset.mem_compl.mp hj) (heq ▸ hi₀D)
              by_cases hhit : Hits i₀ q (u₀ i₀)
              · simp only [hhit, ↓reduceIte] at hu
                have hmem := hu hj
                rw [Finset.mem_insert] at hmem
                rcases hmem with rfl | hrest
                · exact (hjne rfl).elim
                · simpa [ans, hhit] using hrest
              · simp only [hhit, ↓reduceIte] at hu
                simpa [ans, hhit] using hu hj
            have hle1 := (measure_mono hsub).trans (ih D u₀ (applyAnswer alg st ans))
            have hchoose : (Nat.choose m (k - D.card) : ℝ) ≤ Nat.choose (m + 1) (k - D.card) := by
              exact_mod_cast Nat.choose_le_succ m (k - D.card)
            exact hle1.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp _)))
          · set E := {u : Fin k → α |
              Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) (m + 1) st}
            set Cq : Set α := {a : α | Hits i₀ q a}
            set HitSet : Set (Fin k → α) := E ∩ {u | u i₀ ∈ Cq}
            set MissSet : Set (Fin k → α) := E ∩ {u | u i₀ ∉ Cq}
            have hE_sub : E ⊆ HitSet ∪ MissSet := fun u hu ↦ by
              by_cases hc : u i₀ ∈ Cq
              · exact Or.inl ⟨hu, hc⟩
              · exact Or.inr ⟨hu, hc⟩
            have hCq_meas : MeasurableSet Cq := hHitMeas i₀ q hblk
            have hHitSet_meas : MeasurableSet HitSet :=
              (hEventMeas (m + 1) D u₀ st).inter (hCq_meas.preimage (measurable_pi_apply i₀))
            have hMiss_sub :
                MissSet ⊆ {u : Fin k → α |
                  Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u) m (applyAnswer alg st (baseOracle q))} := by
              intro u ⟨huE, huMiss⟩
              have hnot : ¬ Hits i₀ q (u i₀) := huMiss
              simpa [E, simHitSet, hnq, blockOracle, hblk, hi₀D, hnot] using huE
            have hMiss_le :
                Measure.pi (fun _ : Fin k ↦ ν) MissSet ≤
                  ENNReal.ofReal ((Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card)) :=
              (measure_mono hMiss_sub).trans (ih D u₀ (applyAnswer alg st (baseOracle q)))
            have hDins_card : (insert i₀ D).card = D.card + 1 := Finset.card_insert_of_notMem hi₀D
            have hrem_eq : k - (insert i₀ D).card = k - D.card - 1 := by omega
            have hHit_le :
                Measure.pi (fun _ : Fin k ↦ ν) HitSet ≤
                  ENNReal.ofReal (p * ((Nat.choose m (k - D.card - 1) : ℝ) *
                    p ^ (k - D.card - 1))) := by
              rw [measure_pi_eq_lintegral_update ν i₀ hHitSet_meas]
              have hslice : ∀ a : α,
                  Measure.pi (fun _ : Fin k ↦ ν) {u | Function.update u i₀ a ∈ HitSet} ≤
                    Cq.indicator (fun _ ↦ ENNReal.ofReal
                      ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1))) a := by
                intro a
                by_cases ha : a ∈ Cq
                · simp only [Set.indicator_of_mem ha]
                  have hsub_a :
                      {u | Function.update u i₀ a ∈ HitSet} ⊆
                        {u | (insert i₀ D)ᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns
                          (mergeBlocks (insert i₀ D) (Function.update u₀ i₀ a) u) m
                          (applyAnswer alg st (hitAns i₀ a))} := by
                    intro u hu
                    have huE : Function.update u i₀ a ∈ E := hu.1
                    have hma : mergeBlocks D u₀ (Function.update u i₀ a) =
                        mergeBlocks (insert i₀ D) (Function.update u₀ i₀ a) u :=
                      mergeBlocks_update hi₀D u₀ u a
                    have hmi₀ : mergeBlocks D u₀ (Function.update u i₀ a) i₀ = a := by
                      simp [mergeBlocks, hi₀D]
                    have hhit_a : Hits i₀ q a := ha
                    simp only [E, mem_ofPred_eq, simHitSet, hnq, blockOracle, hblk, hmi₀,
                      hhit_a, ↓reduceIte] at huE
                    rw [hma] at huE
                    intro j hj
                    have hjD : j ∈ Dᶜ := by
                      rw [Finset.mem_compl] at hj ⊢
                      exact fun h ↦ hj (Finset.mem_insert_of_mem h)
                    have hjne : j ≠ i₀ := by
                      rw [Finset.mem_compl] at hj
                      exact fun h ↦ hj (h ▸ Finset.mem_insert_self i₀ D)
                    have hmem := huE hjD
                    rw [Finset.mem_insert] at hmem
                    rcases hmem with rfl | hrest
                    · exact (hjne rfl).elim
                    · exact hrest
                  have hih := (measure_mono hsub_a).trans
                    (ih (insert i₀ D) (Function.update u₀ i₀ a) (applyAnswer alg st (hitAns i₀ a)))
                  rwa [hrem_eq] at hih
                · simp only [Set.indicator_of_notMem ha]
                  have hemp_a : {u | Function.update u i₀ a ∈ HitSet} = ∅ := by
                    ext u
                    simp [HitSet, ha]
                  rw [hemp_a, measure_empty]
              calc
                ∫⁻ a, Measure.pi (fun _ : Fin k ↦ ν) {u | Function.update u i₀ a ∈ HitSet} ∂ν
                    ≤ ∫⁻ a, Cq.indicator (fun _ ↦ ENNReal.ofReal
                        ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1))) a ∂ν :=
                      lintegral_mono hslice
                _ = ν Cq * ENNReal.ofReal
                      ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1)) := by
                      rw [lintegral_indicator_const hCq_meas, mul_comm]
                _ ≤ ENNReal.ofReal p * ENNReal.ofReal
                      ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1)) := by
                      gcongr
                      exact hHitProb i₀ q hblk
                _ = ENNReal.ofReal (p * ((Nat.choose m (k - D.card - 1) : ℝ) *
                      p ^ (k - D.card - 1))) := (ENNReal.ofReal_mul hp).symm
            have hrpos : 1 ≤ k - D.card := by omega
            have hpow_eq : p * p ^ (k - D.card - 1) = p ^ (k - D.card) := by
              rw [← pow_succ']
              congr 1
              omega
            have hpascal :
                p * ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1)) +
                  (Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card) =
                (Nat.choose (m + 1) (k - D.card) : ℝ) * p ^ (k - D.card) := by
              have hch :
                  Nat.choose m (k - D.card - 1) + Nat.choose m (k - D.card) =
                    Nat.choose (m + 1) (k - D.card) := by
                obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - D.card ≠ 0)
                rw [hr']
                simp [Nat.choose_succ_succ]
              have hchR :
                  (Nat.choose m (k - D.card - 1) : ℝ) + (Nat.choose m (k - D.card) : ℝ) =
                    (Nat.choose (m + 1) (k - D.card) : ℝ) := by exact_mod_cast hch
              calc
                p * ((Nat.choose m (k - D.card - 1) : ℝ) * p ^ (k - D.card - 1)) +
                    (Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card)
                    = (Nat.choose m (k - D.card - 1) : ℝ) * (p * p ^ (k - D.card - 1)) +
                        (Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card) := by ring
                _ = ((Nat.choose m (k - D.card - 1) : ℝ) + (Nat.choose m (k - D.card) : ℝ)) *
                      p ^ (k - D.card) := by rw [hpow_eq]; ring
                _ = (Nat.choose (m + 1) (k - D.card) : ℝ) * p ^ (k - D.card) := by rw [hchR]
            calc
              Measure.pi (fun _ : Fin k ↦ ν) E
                  ≤ Measure.pi (fun _ : Fin k ↦ ν) (HitSet ∪ MissSet) := measure_mono hE_sub
              _ ≤ Measure.pi (fun _ : Fin k ↦ ν) HitSet +
                    Measure.pi (fun _ : Fin k ↦ ν) MissSet := measure_union_le _ _
              _ ≤ ENNReal.ofReal (p * ((Nat.choose m (k - D.card - 1) : ℝ) *
                    p ^ (k - D.card - 1))) +
                  ENNReal.ofReal ((Nat.choose m (k - D.card) : ℝ) * p ^ (k - D.card)) :=
                    add_le_add hHit_le hMiss_le
              _ = ENNReal.ofReal ((Nat.choose (m + 1) (k - D.card) : ℝ) * p ^ (k - D.card)) := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity), hpascal]

/-- If block `i₀` is never hit during `m` simulator steps against `blockOracle u`, then `simRun`
produces the exact same final state as when block `i₀` is masked out (forced to miss). -/
theorem simRun_eq_of_notMem_simHitSet (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (i₀ : Fin k) (u : Fin k → α) :
    ∀ (m : ℕ) (st : SimState Q Ans),
      i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m st →
      simRun alg (blockOracle baseOracle blockOf Hits hitAns u) m st =
        simRun alg (fun q ↦ if blockOf q = some i₀ then baseOracle q
          else blockOracle baseOracle blockOf Hits hitAns u q) m st := by
  intro m
  induction m with
  | zero => intro st _; rfl
  | succ m ih =>
    intro st hnot
    rw [simRun, simRun]
    cases hnq : nextQuery alg st with
    | none => rfl
    | some q =>
      dsimp only
      have hq_eq :
          blockOracle baseOracle blockOf Hits hitAns u q =
            if blockOf q = some i₀ then baseOracle q
            else blockOracle baseOracle blockOf Hits hitAns u q := by
        by_cases hbi : blockOf q = some i₀
        · simp only [hbi, ↓reduceIte]
          simp only [simHitSet, hnq, hbi] at hnot
          have hmiss : ¬ Hits i₀ q (u i₀) := by
            intro hhit
            simp only [hhit, ↓reduceIte] at hnot
            exact hnot (Finset.mem_insert_self i₀ _)
          simp [blockOracle, hbi, hmiss]
        · simp only [hbi, ↓reduceIte]
      have hnot_rest :
          i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m
            (applyAnswer alg st (blockOracle baseOracle blockOf Hits hitAns u q)) := by
        simp only [simHitSet, hnq] at hnot
        cases hbq : blockOf q with
        | none => simpa [hbq] using hnot
        | some i =>
          simp only [hbq] at hnot
          split_ifs at hnot with hhit
          · exact fun h ↦ hnot (Finset.mem_insert_of_mem h)
          · exact hnot
      rw [← hq_eq]
      exact ih _ hnot_rest

/-- **Atomless Never-Hit Lemma**: if every singleton `{a}` has `ν`-measure `0`, and recovery
requires that for each `i₀ : Fin k`, an injective coordinate point `pin i₀ (u i₀)` lies in the
returned finite set `out.toSet`, then recovering without hitting all `k` blocks has product measure
`0`. -/
theorem neverHit_recovery_measure_zero {E : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (hAtomless : ∀ a : α, ν {a} = 0)
    (alg : AdaptiveQueryAlg Q Ans (FinSeq E)) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (pin : Fin k → α → E) (hpin_inj : ∀ i, Function.Injective (pin i))
    (m : ℕ) {S : Set (Fin k → α)} (hS_meas : MeasurableSet S)
    (hS_sub : ∀ u ∈ S,
      (∃ out : FinSeq E,
        finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns u) m initSimState) =
          some out ∧ ∀ i : Fin k, pin i (u i) ∈ out.toSet) ∧
      ¬ (Finset.univ ⊆ simHitSet alg baseOracle blockOf Hits hitAns u m initSimState))
    (hHit_meas : ∀ i₀ : Fin k,
      MeasurableSet {u : Fin k → α |
        i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m initSimState}) :
    Measure.pi (fun _ : Fin k ↦ ν) S = 0 := by
  have hcov : S ⊆ ⋃ i₀ : Fin k, S ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m
      initSimState} := by
    intro u hu
    obtain ⟨_, hnotall⟩ := hS_sub u hu
    have hex : ∃ i₀ : Fin k,
        i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m initSimState := by
      by_contra hall
      push Not at hall
      exact hnotall (fun i _ ↦ hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    exact mem_iUnion.mpr ⟨i₀, hu, hi₀⟩
  refine le_antisymm ?_ zero_le
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
  rw [nonpos_iff_eq_zero, tsum_eq_zero_iff]
  intro i₀
  set Si := S ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m initSimState}
  have hSi_meas : MeasurableSet Si := hS_meas.inter (hHit_meas i₀)
  rw [measure_pi_eq_lintegral_update_symm ν i₀ hSi_meas]
  have hzero : ∀ u : Fin k → α, ν {a : α | Function.update u i₀ a ∈ Si} = 0 := by
    intro u
    let oMask : Q → Ans := fun q ↦
      if blockOf q = some i₀ then baseOracle q
      else blockOracle baseOracle blockOf Hits hitAns u q
    have hoMask_eq : ∀ a q,
        (if blockOf q = some i₀ then baseOracle q
          else blockOracle baseOracle blockOf Hits hitAns (Function.update u i₀ a) q) =
        oMask q := by
      intro a q
      by_cases hbi : blockOf q = some i₀
      · simp [oMask, hbi]
      · simp only [oMask, hbi, ↓reduceIte]
        cases hbq : blockOf q with
        | none => simp [blockOracle, hbq]
        | some j =>
          have hji : j ≠ i₀ := fun h ↦ hbi (hbq.trans (congrArg some h))
          simp [blockOracle, hbq, hji]
    let stMask := simRun alg oMask m initSimState
    cases houtM : finalOutput alg stMask with
    | none =>
      have hemp : {a : α | Function.update u i₀ a ∈ Si} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ha
        obtain ⟨⟨out, hout, _⟩, _⟩ := hS_sub _ ha.1
        have hsim := simRun_eq_of_notMem_simHitSet alg baseOracle blockOf Hits hitAns i₀
          (Function.update u i₀ a) m initSimState ha.2
        have hfn : (fun q ↦ if blockOf q = some i₀ then baseOracle q
            else blockOracle baseOracle blockOf Hits hitAns (Function.update u i₀ a) q) = oMask :=
          funext (hoMask_eq a)
        rw [hfn] at hsim
        rw [hsim] at hout
        change finalOutput alg stMask = some out at hout
        rw [houtM] at hout
        simp at hout
      rw [hemp, measure_empty]
    | some out =>
      have hfin : {a : α | Function.update u i₀ a ∈ Si}.Finite := by
        have hsub : {a : α | Function.update u i₀ a ∈ Si} ⊆ pin i₀ ⁻¹' out.toSet := by
          intro a ha
          obtain ⟨⟨out', hout', hpin'⟩, _⟩ := hS_sub _ ha.1
          have hsim := simRun_eq_of_notMem_simHitSet alg baseOracle blockOf Hits hitAns i₀
            (Function.update u i₀ a) m initSimState ha.2
          have hfn : (fun q ↦ if blockOf q = some i₀ then baseOracle q
              else blockOracle baseOracle blockOf Hits hitAns (Function.update u i₀ a) q) = oMask :=
            funext (hoMask_eq a)
          rw [hfn] at hsim
          rw [hsim] at hout'
          change finalOutput alg stMask = some out' at hout'
          rw [houtM] at hout'
          have heq : out = out' := Option.some.inj hout'
          rw [heq]
          simpa using hpin' i₀
        exact (out.toSet_finite.preimage (hpin_inj i₀).injOn).subset hsub
      have hsub_fin : {a : α | Function.update u i₀ a ∈ Si} ⊆ (hfin.toFinset : Set α) := by
        intro a ha
        exact hfin.mem_toFinset.mpr ha
      refine le_antisymm ((measure_mono hsub_fin).trans ?_) zero_le
      calc
        ν (hfin.toFinset : Set α)
            = ν (⋃ a ∈ hfin.toFinset, ({a} : Set α)) := by
              congr 1
              ext a
              simp
        _ ≤ ∑ a ∈ hfin.toFinset, ν {a} := measure_biUnion_finset_le _ _
        _ = 0 := by simp [hAtomless]
  simp [hzero]

/-- **Unified Discrete Pascal Recovery Bound** (for finite uniform blocks `α` of size `κ = |α|`):
if a deterministic adaptive algorithm `alg` runs for `m` single-query steps against `blockOracle`
where each query in block `i` hits at most `1` value of `α`, and `target : (Fin k → α) → Out` is
injective, then the fraction of `u : Fin k → α` on which `alg` outputs `target (mergeBlocks D u₀ u)`
is at most `C(m + r, r) * (1 / κ) ^ r` (for `r = k - D.card`). -/
theorem pascal_discrete_recovery_bound [Fintype α] [Nonempty α]
    (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (target : (Fin k → α) → Out)
    (htarget_inj : Function.Injective target)
    (hHitCard : ∀ i q, blockOf q = some i →
      (Finset.univ.filter fun a : α ↦ Hits i q a).card ≤ 1) :
    ∀ (m : ℕ) (D : Finset (Fin k)) (u₀ : Fin k → α) (st : SimState Q Ans),
      (({u : Fin k → α |
          finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
            (mergeBlocks D u₀ u)) m st) = some (target (mergeBlocks D u₀ u))}.ncard : ℝ) /
        ((Fintype.card α : ℝ) ^ k)) ≤
        (Nat.choose (m + (k - D.card)) (k - D.card) : ℝ) *
          ((1 : ℝ) / (Fintype.card α : ℝ)) ^ (k - D.card) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let κ : ℕ := Fintype.card α
  have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  let ν : Measure α := ((κ : ℝ≥0∞)⁻¹) • Measure.count
  have _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)
  have hν_card : ∀ s : Finset α, ν (s : Set α) = ENNReal.ofReal ((s.card : ℝ) / (κ : ℝ)) := by
    intro s
    simp only [ν, smul_apply, smul_eq_mul]
    rw [Measure.count_apply_finset]
    rw [ENNReal.ofReal_div_of_pos hκpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  have hpi_card : ∀ s : Finset (Fin k → α),
      Measure.pi (fun _ : Fin k ↦ ν) (s : Set (Fin k → α)) =
        ENNReal.ofReal ((s.card : ℝ) / ((κ : ℝ) ^ k)) := by
    intro s
    have hsing : ∀ u : Fin k → α,
        Measure.pi (fun _ : Fin k ↦ ν) ({u} : Set (Fin k → α)) =
          ENNReal.ofReal ((1 : ℝ) / ((κ : ℝ) ^ k)) := by
      intro u
      have heq : ({u} : Set (Fin k → α)) = Set.univ.pi fun i ↦ {u i} := by
        ext v; simp [funext_iff]
      rw [heq, Measure.pi_pi]
      have h1 : ∀ i : Fin k, ν ({u i} : Set α) = ENNReal.ofReal ((1 : ℝ) / (κ : ℝ)) := fun i ↦ by
        simpa using hν_card {u i}
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), one_div, inv_pow, one_div]
    have hs_eq : (s : Set (Fin k → α)) = ⋃ u ∈ s, ({u} : Set (Fin k → α)) := by
      ext u; simp
    have hdisj : (s : Set (Fin k → α)).PairwiseDisjoint fun u ↦ ({u} : Set (Fin k → α)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hs_eq, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp only [hsing, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast s.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hmain :
      ∀ (m : ℕ) (D : Finset (Fin k)) (u₀ : Fin k → α) (st : SimState Q Ans),
        Measure.pi (fun _ : Fin k ↦ ν)
          {u : Fin k → α |
            finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
              (mergeBlocks D u₀ u)) m st) = some (target (mergeBlocks D u₀ u))} ≤
          ENNReal.ofReal ((Nat.choose (m + (k - D.card)) (k - D.card) : ℝ) *
            ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card)) := by
    intro m
    induction m with
    | zero =>
      intro D u₀ st
      simp only [simRun_zero]
      set E := {u : Fin k → α | finalOutput alg st = some (target (mergeBlocks D u₀ u))}
      by_cases hEne : E.Nonempty
      · obtain ⟨u₁, hu₁⟩ := hEne
        have hsub : E ⊆ Set.univ.pi fun j : Fin k ↦ if j ∈ D then Set.univ else {u₁ j} := by
          intro u hu j _
          by_cases hj : j ∈ D
          · simp [hj]
          · simp only [hj, ↓reduceIte, mem_singleton_iff]
            have hteq : target (mergeBlocks D u₀ u) = target (mergeBlocks D u₀ u₁) := by
              have h1 : some (target (mergeBlocks D u₀ u)) = finalOutput alg st := hu.symm
              have h2 : some (target (mergeBlocks D u₀ u₁)) = finalOutput alg st := hu₁.symm
              exact Option.some.inj (h1.trans h2.symm)
            have hmeq := congrFun (htarget_inj hteq) j
            simpa [mergeBlocks, hj] using hmeq
        have hle := measure_mono (μ := Measure.pi fun _ : Fin k ↦ ν) hsub
        rw [Measure.pi_pi] at hle
        have hprod :
            ∏ j : Fin k, ν (if j ∈ D then Set.univ else {u₁ j}) =
              ENNReal.ofReal (((1 : ℝ) / (κ : ℝ)) ^ (k - D.card)) := by
          have h1 : ∀ j : Fin k, ν (if j ∈ D then Set.univ else {u₁ j}) =
              if j ∈ D then 1 else ENNReal.ofReal ((1 : ℝ) / (κ : ℝ)) := fun j ↦ by
            by_cases hj : j ∈ D
            · simp [hj]
            · simpa [hj] using hν_card {u₁ j}
          simp only [h1, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          have hcard : (Finset.univ.filter fun j : Fin k ↦ j ∉ D).card = k - D.card := by
            have : Finset.univ.filter (fun j : Fin k ↦ j ∉ D) = Dᶜ := by ext j; simp
            rw [this, Finset.card_compl, Fintype.card_fin]
          rw [hcard, ← ENNReal.ofReal_pow (by positivity)]
        rw [hprod] at hle
        simpa using hle
      · rw [Set.not_nonempty_iff_eq_empty.mp hEne, measure_empty]
        exact zero_le
    | succ m ih =>
      intro D u₀ st
      have hch_step : (Nat.choose (m + (k - D.card)) (k - D.card) : ℝ) ≤
          Nat.choose (m + 1 + (k - D.card)) (k - D.card) := by
        have h1 : m + 1 + (k - D.card) = (m + (k - D.card)) + 1 := by omega
        rw [h1]
        exact_mod_cast Nat.choose_le_succ (m + (k - D.card)) (k - D.card)
      cases hnq : nextQuery alg st with
      | none =>
        have hsame :
            {u : Fin k → α |
              finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                (mergeBlocks D u₀ u)) (m + 1) st) = some (target (mergeBlocks D u₀ u))} =
            {u : Fin k → α |
              finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                (mergeBlocks D u₀ u)) m st) = some (target (mergeBlocks D u₀ u))} := by
          ext u
          have hst1 : simRun alg (blockOracle baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u))
              (m + 1) st = st := by rw [simRun, hnq]
          have hst2 : simRun alg (blockOracle baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u))
              m st = st := by
            cases m with
            | zero => rfl
            | succ m' => rw [simRun, hnq]
          simp only [mem_ofPred_eq, hst1, hst2]
        rw [hsame]
        exact (ih D u₀ st).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hch_step (pow_nonneg (by positivity) _)))
      | some q =>
        cases hblk : blockOf q with
        | none =>
          have hsame :
              {u : Fin k → α |
                finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                  (mergeBlocks D u₀ u)) (m + 1) st) = some (target (mergeBlocks D u₀ u))} =
              {u : Fin k → α |
                finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                  (mergeBlocks D u₀ u)) m (applyAnswer alg st (baseOracle q))) =
                  some (target (mergeBlocks D u₀ u))} := by
            ext u
            simp [simRun, hnq, blockOracle, hblk]
          rw [hsame]
          exact (ih D u₀ (applyAnswer alg st (baseOracle q))).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hch_step (pow_nonneg (by positivity) _)))
        | some i₀ =>
          by_cases hi₀D : i₀ ∈ D
          · let ans := if Hits i₀ q (u₀ i₀) then hitAns i₀ (u₀ i₀) else baseOracle q
            have hsame :
                {u : Fin k → α |
                  finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u)) (m + 1) st) = some (target (mergeBlocks D u₀ u))} =
                {u : Fin k → α |
                  finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u)) m (applyAnswer alg st ans)) =
                    some (target (mergeBlocks D u₀ u))} := by
              ext u
              simp [simRun, hnq, blockOracle, hblk, hi₀D, ans]
            rw [hsame]
            exact (ih D u₀ (applyAnswer alg st ans)).trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hch_step (pow_nonneg (by positivity) _)))
          · have hDlt : D.card < k := by
              have hle : (insert i₀ D).card ≤ k := by simpa using Finset.card_le_univ (insert i₀ D)
              rw [Finset.card_insert_of_notMem hi₀D] at hle
              omega
            set E := {u : Fin k → α |
              finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                (mergeBlocks D u₀ u)) (m + 1) st) = some (target (mergeBlocks D u₀ u))}
            set Cq : Set α := {a : α | Hits i₀ q a}
            set HitSet : Set (Fin k → α) := E ∩ {u | u i₀ ∈ Cq}
            set MissSet : Set (Fin k → α) := E ∩ {u | u i₀ ∉ Cq}
            have hE_sub : E ⊆ HitSet ∪ MissSet := fun u hu ↦ by
              by_cases hc : u i₀ ∈ Cq
              · exact Or.inl ⟨hu, hc⟩
              · exact Or.inr ⟨hu, hc⟩
            have hMiss_sub :
                MissSet ⊆ {u : Fin k → α |
                  finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                    (mergeBlocks D u₀ u)) m (applyAnswer alg st (baseOracle q))) =
                    some (target (mergeBlocks D u₀ u))} := by
              intro u ⟨huE, huMiss⟩
              have hnot : ¬ Hits i₀ q (u i₀) := huMiss
              simpa [E, simRun, hnq, blockOracle, hblk, hi₀D, hnot] using huE
            have hMiss_le := (measure_mono hMiss_sub).trans
              (ih D u₀ (applyAnswer alg st (baseOracle q)))
            have hCq_le : ν Cq ≤ ENNReal.ofReal ((1 : ℝ) / (κ : ℝ)) := by
              have hCq_eq :
                  Cq = ((Finset.univ.filter fun a : α ↦ Hits i₀ q a : Finset α) : Set α) := by
                ext a; simp [Cq]
              rw [hCq_eq, hν_card]
              refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hκpos.le)
              exact_mod_cast hHitCard i₀ q hblk
            have hDins_card : (insert i₀ D).card = D.card + 1 := Finset.card_insert_of_notMem hi₀D
            have hrem_eq : k - (insert i₀ D).card = k - D.card - 1 := by omega
            have hHit_le :
                Measure.pi (fun _ : Fin k ↦ ν) HitSet ≤
                  ENNReal.ofReal (((1 : ℝ) / (κ : ℝ)) *
                    ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                      ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1))) := by
              rw [measure_pi_eq_lintegral_update ν i₀ MeasurableSet.of_discrete]
              have hslice : ∀ a : α,
                  Measure.pi (fun _ : Fin k ↦ ν) {u | Function.update u i₀ a ∈ HitSet} ≤
                    Cq.indicator (fun _ ↦ ENNReal.ofReal
                      ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                        ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1))) a := by
                intro a
                by_cases ha : a ∈ Cq
                · simp only [Set.indicator_of_mem ha]
                  have hsub_a :
                      {u | Function.update u i₀ a ∈ HitSet} ⊆
                        {u | finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
                          (mergeBlocks (insert i₀ D) (Function.update u₀ i₀ a) u)) m
                          (applyAnswer alg st (hitAns i₀ a))) =
                          some (target (mergeBlocks (insert i₀ D)
                            (Function.update u₀ i₀ a) u))} := by
                    intro u hu
                    have huE : Function.update u i₀ a ∈ E := hu.1
                    have hma := mergeBlocks_update hi₀D u₀ u a
                    have hmi₀ : mergeBlocks D u₀ (Function.update u i₀ a) i₀ = a := by
                      simp [mergeBlocks, hi₀D]
                    have hhit_a : Hits i₀ q a := ha
                    simp only [E, mem_ofPred_eq, simRun, hnq, blockOracle, hblk, hmi₀,
                      hhit_a, ↓reduceIte] at huE
                    simpa [hma] using huE
                  have hih := (measure_mono hsub_a).trans
                    (ih (insert i₀ D) (Function.update u₀ i₀ a) (applyAnswer alg st (hitAns i₀ a)))
                  rwa [hrem_eq] at hih
                · simp only [Set.indicator_of_notMem ha]
                  have hemp_a : {u | Function.update u i₀ a ∈ HitSet} = ∅ := by
                    ext u; simp [HitSet, ha]
                  rw [hemp_a, measure_empty]
              calc
                ∫⁻ a, Measure.pi (fun _ : Fin k ↦ ν) {u | Function.update u i₀ a ∈ HitSet} ∂ν
                    ≤ ∫⁻ a, Cq.indicator (fun _ ↦ ENNReal.ofReal
                        ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                          ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1))) a ∂ν :=
                      lintegral_mono hslice
                _ = ν Cq * ENNReal.ofReal
                      ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                        ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1)) := by
                      rw [lintegral_indicator_const MeasurableSet.of_discrete, mul_comm]
                _ ≤ ENNReal.ofReal ((1 : ℝ) / (κ : ℝ)) * ENNReal.ofReal
                      ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                        ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1)) := by
                      gcongr
                _ = ENNReal.ofReal (((1 : ℝ) / (κ : ℝ)) *
                      ((Nat.choose (m + (k - D.card - 1)) (k - D.card - 1) : ℝ) *
                        ((1 : ℝ) / (κ : ℝ)) ^ (k - D.card - 1))) :=
                      (ENNReal.ofReal_mul (by positivity)).symm
            set r := k - D.card
            have hrpos : 1 ≤ r := by omega
            have hpow_eq : ((1 : ℝ) / (κ : ℝ)) * ((1 : ℝ) / (κ : ℝ)) ^ (r - 1) =
                ((1 : ℝ) / (κ : ℝ)) ^ r := by
              rw [← pow_succ']
              congr 1
              omega
            have hch_le :
                Nat.choose (m + (r - 1)) (r - 1) + Nat.choose (m + r) r ≤
                  Nat.choose (m + 1 + r) r := by
              have h1 : Nat.choose (m + (r - 1)) (r - 1) ≤ Nat.choose (m + r) (r - 1) :=
                Nat.choose_le_choose (r - 1) (by omega)
              have h2 : Nat.choose (m + r) (r - 1) + Nat.choose (m + r) r =
                  Nat.choose (m + 1 + r) r := by
                obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
                have hmr : m + 1 + r = (m + r) + 1 := by omega
                rw [hmr, hr']
                simp [Nat.choose_succ_succ]
              omega
            have hchR :
                (Nat.choose (m + (r - 1)) (r - 1) : ℝ) + (Nat.choose (m + r) r : ℝ) ≤
                  (Nat.choose (m + 1 + r) r : ℝ) := by exact_mod_cast hch_le
            have hsum_le :
                ((1 : ℝ) / (κ : ℝ)) * ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) *
                  ((1 : ℝ) / (κ : ℝ)) ^ (r - 1)) +
                  (Nat.choose (m + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r ≤
                (Nat.choose (m + 1 + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r := by
              calc
                ((1 : ℝ) / (κ : ℝ)) * ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) *
                    ((1 : ℝ) / (κ : ℝ)) ^ (r - 1)) +
                    (Nat.choose (m + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r
                    = ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) + (Nat.choose (m + r) r : ℝ)) *
                        ((1 : ℝ) / (κ : ℝ)) ^ r := by
                          have : ((1 : ℝ) / (κ : ℝ)) * ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) *
                              ((1 : ℝ) / (κ : ℝ)) ^ (r - 1)) =
                            (Nat.choose (m + (r - 1)) (r - 1) : ℝ) *
                              (((1 : ℝ) / (κ : ℝ)) * ((1 : ℝ) / (κ : ℝ)) ^ (r - 1)) := by ring
                          rw [this, hpow_eq]; ring
                _ ≤ (Nat.choose (m + 1 + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r :=
                    mul_le_mul_of_nonneg_right hchR (pow_nonneg (by positivity) r)
            calc
              Measure.pi (fun _ : Fin k ↦ ν) E
                  ≤ Measure.pi (fun _ : Fin k ↦ ν) (HitSet ∪ MissSet) := measure_mono hE_sub
              _ ≤ Measure.pi (fun _ : Fin k ↦ ν) HitSet +
                    Measure.pi (fun _ : Fin k ↦ ν) MissSet := measure_union_le _ _
              _ ≤ ENNReal.ofReal (((1 : ℝ) / (κ : ℝ)) *
                    ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ (r - 1))) +
                  ENNReal.ofReal ((Nat.choose (m + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r) :=
                    add_le_add hHit_le hMiss_le
              _ = ENNReal.ofReal (((1 : ℝ) / (κ : ℝ)) *
                    ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ (r - 1)) +
                    (Nat.choose (m + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r) :=
                    (ENNReal.ofReal_add (by positivity) (by positivity)).symm
              _ ≤ ENNReal.ofReal ((Nat.choose (m + 1 + r) r : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ r) :=
                    ENNReal.ofReal_le_ofReal hsum_le
  intro m D u₀ st
  set S : Finset (Fin k → α) := Finset.univ.filter fun u : Fin k → α ↦
    finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u))
      m st) = some (target (mergeBlocks D u₀ u))
  have hmeas := hmain m D u₀ st
  have hS_eq : (S : Set (Fin k → α)) =
      {u : Fin k → α |
        finalOutput alg (simRun alg (blockOracle baseOracle blockOf Hits hitAns
          (mergeBlocks D u₀ u)) m st) = some (target (mergeBlocks D u₀ u))} := by
    ext u; simp [S]
  rw [← hS_eq, Set.ncard_coe_finset]
  rw [← hS_eq, hpi_card S] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas

end PascalMultiBlock

end Papers.arxiv_2608_07352
