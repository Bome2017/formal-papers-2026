module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Positivity

/-!
# Rewrite System Showdown: Core Definitions and Algorithm 1

Core definitions for the formalization of Qiantan Hong, Rupanshu Soi, Yihong Zhang, and
Alex Aiken, *Rewrite System Showdown: Stochastic Search vs. EqSat* (`arXiv:2605.19005`).

## Main definitions

- `Papers.arxiv_2605_19005.Refines`: directed rewrite reachability (`Relation.ReflTransGen`),
  modeling the refinement preorder explored by stochastic search (`main.tex:606`).
- `Papers.arxiv_2605_19005.RewriteEquiv`: symmetric-transitive rewrite equivalence
  (`Relation.EqvGen`), modeling the equivalence relation explored by equality saturation
  (`main.tex:104-107, 606`).
- `Papers.arxiv_2605_19005.boltzmannWeight`, `boltzmannPartition`, `boltzmannPMF`,
  `boltzmannChain`: the Gibbs/Boltzmann proposal kernel
  `P(t → t') ∝ exp(-(β / 2) * (C t' - C t))` on finite nonempty proposal sets (`main.tex:198-199`,
  Algorithm 1 `main.tex:229-230`), packaged as a `Cslib.Probability.MarkovChain`.
- `Papers.arxiv_2605_19005.tempSchedule`: the cyclic soft-restart inverse-temperature schedule
  from Algorithm 1 (`main.tex:224-228`).
- `Papers.arxiv_2605_19005.SearchConfig`, `ThreadState`, `ThreadStep`, `ThreadTrace`,
  `parallelBest`: operational model of Algorithm 1 (`alg:stochastic-search`, `main.tex:217-241`).
-/

public section

namespace Papers.arxiv_2605_19005

open scoped ENNReal BigOperators

/-! ### Rewrite refinement vs. equivalence (§1, §4 `main.tex:104-107, 606`) -/

/-- Directed rewrite refinement `t →_R* t'` induced by a one-step rewrite relation `R`,
corresponding to the preorder explored by stochastic search (`main.tex:606`). -/
public def Refines {α : Type*} (R : α → α → Prop) (s t : α) : Prop :=
  Relation.ReflTransGen R s t

/-- Symmetric-transitive rewrite equivalence `t ↔_R* t'` induced by a one-step rewrite relation
`R`, corresponding to the equivalence relation induced by EqSat (`main.tex:104-107, 606`). -/
public def RewriteEquiv {α : Type*} (R : α → α → Prop) (s t : α) : Prop :=
  Relation.EqvGen R s t

/-- Characterization of `Refines` via `Relation.ReflTransGen`. -/
public theorem refines_iff {α : Type*} {R : α → α → Prop} {s t : α} :
    Refines R s t ↔ Relation.ReflTransGen R s t := by rfl

/-- Characterization of `RewriteEquiv` via `Relation.EqvGen`. -/
public theorem rewriteEquiv_iff {α : Type*} {R : α → α → Prop} {s t : α} :
    RewriteEquiv R s t ↔ Relation.EqvGen R s t := by rfl

/-- Reflexivity of directed rewrite refinement. -/
public theorem refines_refl {α : Type*} (R : α → α → Prop) (t : α) : Refines R t t := by
  exact Relation.ReflTransGen.refl

/-- Single-step inclusion into directed rewrite refinement. -/
public theorem refines_single {α : Type*} {R : α → α → Prop} {s t : α} (h : R s t) :
    Refines R s t := by
  exact Relation.ReflTransGen.single h

/-- Transitivity of directed rewrite refinement. -/
public theorem refines_trans {α : Type*} {R : α → α → Prop} {s t u : α}
    (h₁ : Refines R s t) (h₂ : Refines R t u) : Refines R s u := by
  exact Relation.ReflTransGen.trans h₁ h₂

/-- A `k`-step rewrite chain (`Relation.RelatesInSteps`) witnesses directed refinement. -/
public theorem refines_of_relatesInSteps {α : Type*} {R : α → α → Prop} {s t : α} {k : ℕ}
    (h : Relation.RelatesInSteps R s t k) : Refines R s t := by
  exact h.reflTransGen

/-- Directed rewrite refinement implies symmetric-transitive rewrite equivalence
(`main.tex:606`). -/
public theorem refines_imp_rewriteEquiv {α : Type*} {R : α → α → Prop} {s t : α}
    (h : Refines R s t) : RewriteEquiv R s t := by
  rw [refines_iff] at h
  rw [rewriteEquiv_iff]
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- Reflexivity of rewrite equivalence. -/
public theorem rewriteEquiv_refl {α : Type*} (R : α → α → Prop) (t : α) :
    RewriteEquiv R t t := by
  exact Relation.EqvGen.refl t

/-- Single-step inclusion into rewrite equivalence. -/
public theorem rewriteEquiv_rel {α : Type*} {R : α → α → Prop} {s t : α} (h : R s t) :
    RewriteEquiv R s t := by
  exact Relation.EqvGen.rel s t h

/-- Symmetry of rewrite equivalence. -/
public theorem rewriteEquiv_symm {α : Type*} {R : α → α → Prop} {s t : α}
    (h : RewriteEquiv R s t) : RewriteEquiv R t s := by
  exact Relation.EqvGen.symm _ _ h

/-- Transitivity of rewrite equivalence. -/
public theorem rewriteEquiv_trans {α : Type*} {R : α → α → Prop} {s t u : α}
    (h₁ : RewriteEquiv R s t) (h₂ : RewriteEquiv R t u) : RewriteEquiv R s u := by
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-! ### Boltzmann proposal distribution & Markov chain (§2, Alg. 1 `main.tex:198-199, 229-230`) -/

/-- Unnormalized Boltzmann proposal weight `exp(-(β / 2) * (C t' - C t))` from `t` to `t'`
at inverse temperature `β` (`main.tex:198`, Algorithm 1 line 9). -/
public noncomputable def boltzmannWeight {α : Type*} (C : α → ℝ) (β : ℝ) (t t' : α) : ℝ :=
  Real.exp (-(β / 2) * (C t' - C t))

/-- Every Boltzmann proposal weight is strictly positive. -/
public theorem boltzmannWeight_pos {α : Type*} (C : α → ℝ) (β : ℝ) (t t' : α) :
    0 < boltzmannWeight C β t t' := by
  exact Real.exp_pos _

/-- Explicit evaluation formula for `boltzmannWeight`. -/
public theorem boltzmannWeight_eq {α : Type*} (C : α → ℝ) (β : ℝ) (t t' : α) :
    boltzmannWeight C β t t' = Real.exp (-(β / 2) * (C t' - C t)) := by
  rfl

/-- Partition function `Z(t) = ∑ u ∈ P t, exp(-(β / 2) * (C u - C t))` normalizing the Boltzmann
proposal probabilities over a finite proposal set `P t`. -/
public noncomputable def boltzmannPartition {α : Type*} (P : α → Finset α) (C : α → ℝ) (β : ℝ)
    (t : α) : ℝ :=
  ∑ u ∈ P t, boltzmannWeight C β t u

/-- The partition function over any nonempty finite proposal set is strictly positive. -/
public theorem boltzmannPartition_pos {α : Type*} {P : α → Finset α} (hP : ∀ x, (P x).Nonempty)
    (C : α → ℝ) (β : ℝ) (t : α) : 0 < boltzmannPartition P C β t := by
  exact Finset.sum_pos (fun u _ ↦ boltzmannWeight_pos C β t u) (hP t)

/-- Evaluation formula for `boltzmannPartition`. -/
public theorem boltzmannPartition_eq {α : Type*} (P : α → Finset α) (C : α → ℝ) (β : ℝ)
    (t : α) : boltzmannPartition P C β t = ∑ u ∈ P t, boltzmannWeight C β t u := by
  rfl

/-- Single-step Boltzmann proposal `PMF` over `P t` with probabilities proportional to
`exp(-(β / 2) * (C t' - C t))` (`main.tex:198-199`, Algorithm 1 lines 9–10). -/
public noncomputable def boltzmannPMF {α : Type*} [DecidableEq α] (P : α → Finset α)
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) (t : α) : PMF α :=
  PMF.ofFinset
    (fun t' ↦ if t' ∈ P t then
      ENNReal.ofReal (boltzmannWeight C β t t' / boltzmannPartition P C β t) else 0)
    (P t)
    (by
      have hZpos : 0 < boltzmannPartition P C β t := boltzmannPartition_pos hP C β t
      have hsum :
          ∑ u ∈ P t,
            (if u ∈ P t then
              ENNReal.ofReal (boltzmannWeight C β t u / boltzmannPartition P C β t) else 0) =
          ∑ u ∈ P t, ENNReal.ofReal (boltzmannWeight C β t u / boltzmannPartition P C β t) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [hu]
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg
        (fun u _ ↦ div_nonneg (boltzmannWeight_pos C β t u).le hZpos.le)]
      rw [← Finset.sum_div, ← boltzmannPartition_eq, div_self hZpos.ne', ENNReal.ofReal_one])
    (fun t' ht' ↦ by simp [ht'])

/-- Pointwise evaluation of `boltzmannPMF` on a candidate proposal `t' ∈ P t`. -/
public theorem boltzmannPMF_apply_of_mem {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) {t t' : α} (ht' : t' ∈ P t) :
    boltzmannPMF P hP C β t t' =
      ENNReal.ofReal (boltzmannWeight C β t t' / boltzmannPartition P C β t) := by
  simp [boltzmannPMF, ht']

/-- `boltzmannPMF` assigns zero probability outside `P t`. -/
public theorem boltzmannPMF_apply_of_notMem {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) {t t' : α} (ht' : t' ∉ P t) :
    boltzmannPMF P hP C β t t' = 0 := by
  simp [boltzmannPMF, ht']

/-- The fixed-temperature stochastic search Markov chain (`Cslib.Probability.MarkovChain`)
generated by `boltzmannPMF` (`main.tex:196-200`). -/
public noncomputable def boltzmannChain {α : Type*} [DecidableEq α] (P : α → Finset α)
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) : Cslib.Probability.MarkovChain α :=
  ⟨boltzmannPMF P hP C β⟩

/-- Pointwise transition probabilities of `boltzmannChain`. -/
public theorem boltzmannChain_apply {α : Type*} [DecidableEq α] {P : α → Finset α}
    (hP : ∀ x, (P x).Nonempty) (C : α → ℝ) (β : ℝ) (t t' : α) :
    boltzmannChain P hP C β t t' = boltzmannPMF P hP C β t t' := by
  rfl

/-! ### Algorithm 1 (`alg:stochastic-search`, `main.tex:217-241`) -/

/-- Cyclic soft-restart inverse-temperature schedule of Algorithm 1 (`main.tex:224-228`):
`β_n = 0` during the exploration window `n mod n_soft < E` and `β_n = β` during exploitation. -/
public def tempSchedule (β : ℝ) (nSoft exploreSteps n : ℕ) : ℝ :=
  if n % nSoft < exploreSteps then 0 else β

/-- Hyperparameter configuration for Algorithm 1 (`alg:stochastic-search`, `main.tex:220`). -/
@[ext]
public structure SearchConfig where
  /-- Number of parallel worker threads `B`. -/
  budget : ℕ
  /-- Exploitation inverse temperature `β`. -/
  beta : ℝ
  /-- Soft restart period `n_soft`. -/
  nSoft : ℕ
  /-- Exploration window length `E` per soft restart period. -/
  exploreSteps : ℕ
  /-- Hard restart stall threshold `n_hard`. -/
  nHard : ℕ

/-- Per-thread mutable state `(n, n_stall, t, t*)` in Algorithm 1 (`main.tex:222-237`). -/
@[ext]
public structure ThreadState (α : Type*) where
  /-- Total proposals accepted so far (`n`). -/
  stepCount : ℕ
  /-- Consecutive non-improving steps (`n_stall`). -/
  stallCount : ℕ
  /-- Current concrete term (`t`). -/
  current : α
  /-- Lowest-cost term observed by this thread (`t*_i`). -/
  best : α

/-- Initial state of a worker thread starting from `t₀` (`main.tex:222`). -/
public def ThreadState.init {α : Type*} (t₀ : α) : ThreadState α :=
  ⟨0, 0, t₀, t₀⟩

/-- Deterministic state update of one iteration of the `while` loop in Algorithm 1
(`main.tex:231-236`), given a sampled proposal `t'`. -/
public noncomputable def ThreadState.advance {α : Type*} (C : α → ℝ) (s : ThreadState α)
    (t' : α) : ThreadState α := by
  classical
  exact if C t' < C s.best then
    ⟨s.stepCount + 1, 0, t', t'⟩
  else
    ⟨s.stepCount + 1, s.stallCount + 1, t', s.best⟩

/-- Valid single-step transition of Algorithm 1's `while` loop (`main.tex:223-237`):
while `n_stall < n_hard`, sample `t' ∈ P s.current` and update the state via `advance`. -/
public def ThreadStep {α : Type*} (P : α → Finset α) (C : α → ℝ) (nHard : ℕ)
    (s s' : ThreadState α) : Prop :=
  s.stallCount < nHard ∧ ∃ t' ∈ P s.current, s' = s.advance C t'

/-- Characterization of `ThreadStep`. -/
public theorem threadStep_iff {α : Type*} {P : α → Finset α} {C : α → ℝ} {nHard : ℕ}
    {s s' : ThreadState α} :
    ThreadStep P C nHard s s' ↔ s.stallCount < nHard ∧ ∃ t' ∈ P s.current, s' = s.advance C t' := by
  rfl

/-- A valid finite execution trace of a single Algorithm 1 thread starting from `t₀`
(`main.tex:222-237`). -/
public def ThreadTrace {α : Type*} (P : α → Finset α) (C : α → ℝ) (nHard : ℕ) (t₀ : α) :
    List (ThreadState α) → Prop
  | [] => False
  | s₀ :: rest =>
    s₀ = ThreadState.init t₀ ∧ (s₀ :: rest).IsChain (ThreadStep P C nHard)

/-- Characterization of `ThreadTrace` on nonempty traces. -/
public theorem threadTrace_cons_iff {α : Type*} {P : α → Finset α} {C : α → ℝ} {nHard : ℕ}
    {t₀ : α} {s₀ : ThreadState α} {rest : List (ThreadState α)} :
    ThreadTrace P C nHard t₀ (s₀ :: rest) ↔
      s₀ = ThreadState.init t₀ ∧ (s₀ :: rest).IsChain (ThreadStep P C nHard) := by
  rfl

/-- An empty list is never a valid `ThreadTrace`. -/
@[simp] public theorem not_threadTrace_nil {α : Type*} (P : α → Finset α) (C : α → ℝ)
    (nHard : ℕ) (t₀ : α) : ¬ ThreadTrace P C nHard t₀ [] := by
  simp [ThreadTrace]

/-- Parallel aggregation step of Algorithm 1 (`main.tex:239`): selects a minimum-cost term
among the best terms `{t*_1, …, t*_B}` returned by `B` threads (for `B ≥ 1`). -/
public noncomputable def parallelBest {α : Type*} {B : ℕ} (hB : 0 < B) (C : α → ℝ)
    (results : Fin B → α) : α :=
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  results (Classical.choose (Finset.exists_min_image Finset.univ (fun i ↦ C (results i))
    Finset.univ_nonempty))

/-- Step count of the initial thread state is `0`. -/
@[simp] public theorem ThreadState.init_stepCount {α : Type*} (t₀ : α) :
    (ThreadState.init t₀).stepCount = 0 := by rfl

/-- Stall count of the initial thread state is `0`. -/
@[simp] public theorem ThreadState.init_stallCount {α : Type*} (t₀ : α) :
    (ThreadState.init t₀).stallCount = 0 := by rfl

/-- Current term of the initial thread state is `t₀`. -/
@[simp] public theorem ThreadState.init_current {α : Type*} (t₀ : α) :
    (ThreadState.init t₀).current = t₀ := by rfl

/-- Best term of the initial thread state is `t₀`. -/
@[simp] public theorem ThreadState.init_best {α : Type*} (t₀ : α) :
    (ThreadState.init t₀).best = t₀ := by rfl

/-- Advancing a thread always increments `stepCount` by `1`. -/
@[simp] public theorem ThreadState.advance_stepCount {α : Type*} (C : α → ℝ)
    (s : ThreadState α) (t' : α) : (s.advance C t').stepCount = s.stepCount + 1 := by
  classical
  simp only [ThreadState.advance]
  split_ifs <;> rfl

/-- Advancing a thread sets `current` to the proposed term `t'`. -/
@[simp] public theorem ThreadState.advance_current {α : Type*} (C : α → ℝ)
    (s : ThreadState α) (t' : α) : (s.advance C t').current = t' := by
  classical
  simp only [ThreadState.advance]
  split_ifs <;> rfl

/-- When `C t' < C s.best`, `advance` updates `best` to `t'` and resets `stallCount` to `0`. -/
public theorem ThreadState.advance_of_lt {α : Type*} {C : α → ℝ} {s : ThreadState α} {t' : α}
    (h : C t' < C s.best) : s.advance C t' = ⟨s.stepCount + 1, 0, t', t'⟩ := by
  classical
  simp [ThreadState.advance, h]

/-- When `C s.best ≤ C t'`, `advance` preserves `best` and increments `stallCount`. -/
public theorem ThreadState.advance_of_le {α : Type*} {C : α → ℝ} {s : ThreadState α} {t' : α}
    (h : C s.best ≤ C t') : s.advance C t' = ⟨s.stepCount + 1, s.stallCount + 1, t', s.best⟩ := by
  classical
  simp [ThreadState.advance, not_lt.mpr h]

/-- Exploration-phase temperature value (`main.tex:224-225`). -/
public theorem tempSchedule_of_lt {β : ℝ} {nSoft exploreSteps n : ℕ}
    (h : n % nSoft < exploreSteps) : tempSchedule β nSoft exploreSteps n = 0 := by
  simp [tempSchedule, h]

/-- Exploitation-phase temperature value (`main.tex:226-227`). -/
public theorem tempSchedule_of_le {β : ℝ} {nSoft exploreSteps n : ℕ}
    (h : exploreSteps ≤ n % nSoft) : tempSchedule β nSoft exploreSteps n = β := by
  simp [tempSchedule, not_lt.mpr h]

/-- `parallelBest` returns one of the thread results `results i`. -/
public theorem parallelBest_mem_range {α : Type*} {B : ℕ} (hB : 0 < B) (C : α → ℝ)
    (results : Fin B → α) : ∃ i : Fin B, parallelBest hB C results = results i := by
  exact ⟨_, rfl⟩

/-- `parallelBest` achieves cost less than or equal to every thread's best term (`main.tex:239`). -/
public theorem parallelBest_le {α : Type*} {B : ℕ} (hB : 0 < B) (C : α → ℝ)
    (results : Fin B → α) (i : Fin B) : C (parallelBest hB C results) ≤ C (results i) := by
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have hspec := Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun j ↦ C (results j)) Finset.univ_nonempty)
  exact hspec.2 i (Finset.mem_univ i)

end Papers.arxiv_2605_19005

end
