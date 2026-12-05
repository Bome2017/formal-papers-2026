module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Baseline CNF Saturation Index (`SatIndex`) for `arXiv:2602.23401`

This module formalizes Section 2 of *Grammar-Constrained (CFL) Reachability: Subcubic
Preprocessing, Indexing Trade-offs, and Structured Decoding Semantics* (`arXiv:2602.23401`,
`main.tex:128-267`):

* `SatWitness` and `SatIndex` (Definition 2.1, `main.tex:131-145`).
* Worklist saturation algorithm `satIndexBuild` (Algorithm 1, `main.tex:149-189`) with explicit
  operation accounting (`satIndexBuildSteps`) and insertion timestamps.
* `satIndexBuild_correct` (Theorem 2.1 / `thm:sat-correct`, `main.tex:192-221`): exact
  equivalence `M_A[u, v] = true ↔ (u, v) ∈ R_A` for every CNF grammar `g`.
* `satIndexBuild_bounds` (Theorem 2.2 / `thm:sat-bounds`, `main.tex:223-246`): `O(|P| · n^3)`
  time (explicitly `≤ 3 · |P| · n^3`, backed by the per-rule triple bound
  `≤ 2 · |T_{A → B C}|`), `O(|N| · n^2)` matrix and witness space, and `O(1)` query lookup.
* `satExtractPath` and `satExtractPath_trace_mem` (Algorithm 2 / `alg:extract`,
  `main.tex:249-262`), plus output-linear extraction cost `satExtractSteps_le` (`≤ 2 · |π| + 1`)
  when `S` does not occur on right-hand sides if `S → ε ∈ P` (including every
  `Cslib.ChomskyNormalFormGrammar`).
-/

public section

namespace Papers.arxiv_2602_23401

/-! ### Definition 2.1: Saturation index and witness records (`main.tex:131-145`) -/

/-- Witness record stored in `W[A, u, v]` by `SatIndex` (`main.tex:138-145`). -/
inductive SatWitness (N V : Type*)
  /-- Terminal witness `⟨term, (u, v)⟩` for `A → a` via edge `(u, v)`. -/
  | term (u v : V)
  /-- Empty-path witness `⟨eps⟩` for `S → ε` on the diagonal `(u, u)`. -/
  | eps
  /-- Binary split witness `⟨bin, B, C, m⟩` for `A → B C` with midpoint `m`. -/
  | bin (B C : N) (m : V)
deriving DecidableEq, Repr

/-- Saturation index `SatIndex` storing Boolean reachability matrices `M_A`, witness records
`W[A, u, v]`, and insertion timestamps (used for acyclic path extraction and DAG sharing). -/
structure SatIndex (N V : Type*) where
  /-- Boolean matrices `M_A ∈ {0, 1}^{n × n}` encoding `R_A`. -/
  matrix : N → V → V → Bool
  /-- Witness table `W[A, u, v]` for each true entry. -/
  witness : N → V → V → Option (SatWitness N V)
  /-- Strictly increasing insertion timestamp for each true entry. -/
  timestamp : N → V → V → Option ℕ
  /-- Total number of true entries inserted (`|{(A, u, v) : M_A[u, v] = true}|`). -/
  trueCount : ℕ

namespace SatIndex

variable {N V : Type*}

/-- `O(1)` membership query reading `M_S[s, t]` (`main.tex:226`). -/
def query (idx : SatIndex N V) (S : N) (s t : V) : Bool :=
  idx.matrix S s t

/-- Number of Boolean matrix entries stored by `SatIndex`: `|N| · n^2`. -/
def matrixSpace [Fintype N] [Fintype V] (_idx : SatIndex N V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

/-- Number of witness-table slots stored by `SatIndex`: `|N| · n^2`. -/
def witnessSpace [Fintype N] [Fintype V] (_idx : SatIndex N V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

/-- Query step count for `SatIndex.query`: constant `1` table lookup. -/
def querySteps : ℕ := 1

/-- Active triple set `T_{A → B C} = {(i, j, k) ∈ V^3 : M_B[i, j] = 1 ∧ M_C[j, k] = 1}`
from the proof of Theorem 2.2 (`main.tex:237`). -/
def activeTriples [Fintype V] (idx : SatIndex N V) (B C : N) : Finset (V × V × V) :=
  Finset.univ.filter fun t ↦ idx.matrix B t.1 t.2.1 = true ∧ idx.matrix C t.2.1 t.2.2 = true

theorem card_activeTriples_le [Fintype V] (idx : SatIndex N V) (B C : N) :
    (idx.activeTriples B C).card ≤ (Fintype.card V) ^ 3 := by
  calc
    (idx.activeTriples B C).card ≤ (Finset.univ : Finset (V × V × V)).card :=
      Finset.card_le_univ _
    _ = Fintype.card V * (Fintype.card V * Fintype.card V) := by simp [Fintype.card_prod]
    _ = (Fintype.card V) ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]

end SatIndex

/-! ### Algorithm 1: Worklist saturation `SatIndex-Build` (`main.tex:149-189`) -/

/-- Mutable worklist state for Algorithm 1 (`SatIndex-Build`). -/
structure SatWorkState (N V : Type*) where
  /-- Current Boolean reachability matrices `M_A`. -/
  matrix : N → V → V → Bool
  /-- Current witness table `W[A, u, v]`. -/
  witness : N → V → V → Option (SatWitness N V)
  /-- Insertion timestamp for each true entry. -/
  timestamp : N → V → V → Option ℕ
  /-- Next available insertion timestamp (= number of true entries inserted so far). -/
  nextTime : ℕ
  /-- Pending worklist queue `Q`. -/
  queue : List (N × V × V)
  /-- Set of already-dequeued triples `(X, i, j)`. -/
  dequeued : Finset (N × V × V)
  /-- Cumulative elementary operation count. -/
  steps : ℕ

namespace SatWorkState

/-- Initial all-zero state before scanning terminal and epsilon productions. -/
def empty (N V : Type*) : SatWorkState N V where
  matrix _ _ _ := false
  witness _ _ _ := none
  timestamp _ _ _ := none
  nextTime := 0
  queue := []
  dequeued := ∅
  steps := 0

/-- Insert `(A, u, v)` with witness `w` if `M_A[u, v] = false`; otherwise leave unchanged. -/
def insertEntry {N V : Type*} [DecidableEq N] [DecidableEq V] (st : SatWorkState N V)
    (A : N) (u v : V) (w : SatWitness N V) : SatWorkState N V :=
  if st.matrix A u v then st
  else
    { st with
      matrix := fun A' u' v' ↦ if A' = A ∧ u' = u ∧ v' = v then true else st.matrix A' u' v'
      witness := fun A' u' v' ↦
        if A' = A ∧ u' = u ∧ v' = v then some w else st.witness A' u' v'
      timestamp := fun A' u' v' ↦
        if A' = A ∧ u' = u ∧ v' = v then some st.nextTime else st.timestamp A' u' v'
      nextTime := st.nextTime + 1
      queue := st.queue ++ [(A, u, v)] }

/-- Add `k` elementary operations to the step counter. -/
def addSteps {N V : Type*} (st : SatWorkState N V) (k : ℕ) : SatWorkState N V :=
  { st with steps := st.steps + k }

/-- Extract the finished `SatIndex` from a worklist state. -/
def toIndex {N V : Type*} (st : SatWorkState N V) : SatIndex N V where
  matrix := st.matrix
  witness := st.witness
  timestamp := st.timestamp
  trueCount := st.nextTime

end SatWorkState

/-- Insert a list of candidate `(A, u, v, w)` entries while charging `1` step per candidate. -/
private def foldInsert {N V : Type*} [DecidableEq N] [DecidableEq V] (st : SatWorkState N V) :
    List (N × V × V × SatWitness N V) → SatWorkState N V
  | [] => st
  | (A, u, v, w) :: rest => foldInsert ((st.insertEntry A u v w).addSteps 1) rest

/-- Process all binary productions for one dequeued entry `(X, i, j)` (`main.tex:173-185`). -/
private def satStep {V T : Type*} [DecidableEq V] {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (binRules : List (g.NT × g.NT × g.NT)) (verts : List V)
    (st : SatWorkState g.NT V) : SatWorkState g.NT V :=
  match st.queue with
  | [] => st
  | (X, i, j) :: qrest =>
    let st0 : SatWorkState g.NT V :=
      { st with
        queue := qrest
        dequeued := insert (X, i, j) st.dequeued
        steps := st.steps + 1 }
    let leftCands : List (g.NT × V × V × SatWitness g.NT V) :=
      binRules.flatMap fun (A, B, C) ↦
        if X = B then
          (verts.filter fun k ↦ st0.matrix C j k).map fun k ↦
            (A, i, k, SatWitness.bin B C j)
        else []
    let rightCands : List (g.NT × V × V × SatWitness g.NT V) :=
      binRules.flatMap fun (A, B, C) ↦
        if X = C then
          (verts.filter fun h ↦ st0.matrix B h i).map fun h ↦
            (A, h, j, SatWitness.bin B C i)
        else []
    foldInsert (foldInsert st0 leftCands) rightCands

/-- Run `fuel` iterations of the `SatIndex` worklist loop. -/
private def satLoop {V T : Type*} [DecidableEq V] {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (binRules : List (g.NT × g.NT × g.NT)) (verts : List V) :
    ℕ → SatWorkState g.NT V → SatWorkState g.NT V
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else satLoop binRules verts fuel (satStep (g := g) binRules verts st)

/-- Extract the list of terminal rules `(A, a)` from `g.rules`. -/
private noncomputable def cnfTermRules {T : Type*} (g : ContextFreeGrammar T) : List (g.NT × T) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.terminal a] => some (r.input, a)
    | _ => none

/-- Extract the list of binary rules `(A, B, C)` from `g.rules`. -/
private noncomputable def cnfBinRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × g.NT × g.NT) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.nonterminal B, .nonterminal C] => some (r.input, B, C)
    | _ => none

/-- Initialization state of Algorithm 1 after scanning terminal rules and optional `S → ε`. -/
private noncomputable def satInitState {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    SatWorkState g.NT V :=
  let verts := (Finset.univ : Finset V).toList
  let termCands : List (g.NT × V × V × SatWitness g.NT V) :=
    (cnfTermRules g).flatMap fun (A, a) ↦
      (G.edgesWithLabel a).toList.map fun e ↦
        (A, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)
  let st1 := foldInsert (SatWorkState.empty g.NT V) termCands
  let epsCands : List (g.NT × V × V × SatWitness g.NT V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      verts.map fun u ↦ (g.initial, u, u, SatWitness.eps)
    else []
  foldInsert st1 epsCands

/-- Execute Algorithm 1 (`SatIndex-Build`, `main.tex:149-189`) to saturation. -/
noncomputable def satIndexBuildState {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : SatWorkState g.NT V :=
  let verts := (Finset.univ : Finset V).toList
  let fuel := Fintype.card g.NT * (Fintype.card V) ^ 2
  satLoop (g := g) (cnfBinRules g) verts fuel (satInitState G g)

/-- Built `SatIndex` produced by Algorithm 1 (`main.tex:149-189`). -/
noncomputable def satIndexBuild {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : SatIndex g.NT V :=
  (satIndexBuildState G g).toIndex

/-- Total elementary operations executed by Algorithm 1 (`SatIndex-Build`). -/
noncomputable def satIndexBuildSteps {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : ℕ :=
  (satIndexBuildState G g).steps

/-! ### Witness-validity invariant and soundness/completeness proofs -/

/-- Local soundness and timestamp-acyclicity invariant for a `SatIndex`. -/
structure SatIndexValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (idx : SatIndex g.NT V) : Prop where
  /-- Witness exists iff `M_A[u, v] = true`. -/
  witness_isSome_iff : ∀ A u v, (idx.witness A u v).isSome = true ↔ idx.matrix A u v = true
  /-- Timestamp exists iff `M_A[u, v] = true`. -/
  timestamp_isSome_iff : ∀ A u v,
    (idx.timestamp A u v).isSome = true ↔ idx.matrix A u v = true
  /-- Every timestamp is strictly below `trueCount`. -/
  timestamp_lt : ∀ A u v t, idx.timestamp A u v = some t → t < idx.trueCount
  /-- Timestamps are injective on true entries. -/
  timestamp_inj : ∀ A₁ u₁ v₁ A₂ u₂ v₂ t,
    idx.timestamp A₁ u₁ v₁ = some t → idx.timestamp A₂ u₂ v₂ = some t →
    A₁ = A₂ ∧ u₁ = u₂ ∧ v₁ = v₂
  /-- Every timestamp `< trueCount` belongs to some true entry. -/
  exists_of_lt_trueCount : ∀ t < idx.trueCount,
    ∃ A u v, idx.timestamp A u v = some t
  /-- Every stored witness corresponds to a valid CNF derivation step with strictly earlier
  child timestamps. -/
  witness_valid : ∀ A u v w, idx.witness A u v = some w →
    match w with
    | .term u' v' => u' = u ∧ v' = v ∧
        ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
    | .eps => A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
    | .bin B C m =>
        ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules ∧
        idx.matrix B u m = true ∧ idx.matrix C m v = true ∧
        ∀ t tB tC, idx.timestamp A u v = some t →
          idx.timestamp B u m = some tB → idx.timestamp C m v = some tC →
          tB < t ∧ tC < t

private structure SatBaseInv {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : SatWorkState g.NT V) : Prop where
  valid : SatIndexValid G g st.toIndex
  queue_nodup : st.queue.Nodup
  queue_sub : ∀ p ∈ st.queue, st.matrix p.1 p.2.1 p.2.2 = true ∧ p ∉ st.dequeued
  dequeued_sub : ∀ p ∈ st.dequeued, st.matrix p.1 p.2.1 p.2.2 = true
  true_cov : ∀ A u v, st.matrix A u v = true →
    (A, u, v) ∈ st.queue ∨ (A, u, v) ∈ st.dequeued

private def SatBinClosed {V T : Type*} (g : ContextFreeGrammar T)
    (st : SatWorkState g.NT V) : Prop :=
  ∀ A B C i j k,
    ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules →
    (B, i, j) ∈ st.dequeued → (C, j, k) ∈ st.dequeued →
    st.matrix A i k = true

private def CandValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : SatWorkState g.NT V) (A : g.NT) (u v : V) (w : SatWitness g.NT V) : Prop :=
  match w with
  | .term u' v' => u' = u ∧ v' = v ∧
      ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
  | .eps => A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
  | .bin B C m =>
      ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules ∧
      st.matrix B u m = true ∧ st.matrix C m v = true

private theorem satBaseInv_empty {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T) :
    SatBaseInv G g (SatWorkState.empty g.NT V) where
  valid :=
    { witness_isSome_iff := fun _ _ _ ↦ by simp [SatWorkState.empty, SatWorkState.toIndex]
      timestamp_isSome_iff := fun _ _ _ ↦ by simp [SatWorkState.empty, SatWorkState.toIndex]
      timestamp_lt := fun _ _ _ _ h ↦ by cases h
      timestamp_inj := fun _ _ _ _ _ _ _ h ↦ by cases h
      exists_of_lt_trueCount := fun _ h ↦ by simp [SatWorkState.empty, SatWorkState.toIndex] at h
      witness_valid := fun _ _ _ _ h ↦ by cases h }
  queue_nodup := List.nodup_nil
  queue_sub := fun _ h ↦ by cases h
  dequeued_sub := fun _ h ↦ by cases h
  true_cov := fun _ _ _ h ↦ by cases h

private theorem matrix_mono_insertEntry {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (A : N) (u v : V) (w : SatWitness N V)
    {A' : N} {u' v' : V} (hm : st.matrix A' u' v' = true) :
    (st.insertEntry A u v w).matrix A' u' v' = true := by
  unfold SatWorkState.insertEntry; split_ifs <;> simp_all

private theorem matrix_self_insertEntry {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (A : N) (u v : V) (w : SatWitness N V) :
    (st.insertEntry A u v w).matrix A u v = true := by
  unfold SatWorkState.insertEntry; split_ifs with h <;> simp_all

private theorem dequeued_insertEntry {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (A : N) (u v : V) (w : SatWitness N V) :
    (st.insertEntry A u v w).dequeued = st.dequeued := by
  unfold SatWorkState.insertEntry; split_ifs <;> rfl

private theorem satBaseInv_insertEntry {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : SatWorkState g.NT V} (h : SatBaseInv G g st)
    {A : g.NT} {u v : V} {w : SatWitness g.NT V} (hw : CandValid G g st A u v w) :
    SatBaseInv G g (st.insertEntry A u v w) := by
  unfold SatWorkState.insertEntry
  split_ifs with hmat
  · exact h
  · have hfalse : st.matrix A u v = false := Bool.eq_false_iff.mpr hmat
    have hnotq : (A, u, v) ∉ st.queue := fun hmem ↦ by
      have := (h.queue_sub _ hmem).1; simp [hfalse] at this
    have hnotd : (A, u, v) ∉ st.dequeued := fun hmem ↦ by
      have := h.dequeued_sub _ hmem; simp [hfalse] at this
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro A' u' v'; dsimp only [SatWorkState.toIndex]
      split_ifs <;> [simp; exact h.valid.witness_isSome_iff A' u' v']
    · intro A' u' v'; dsimp only [SatWorkState.toIndex]
      split_ifs <;> [simp; exact h.valid.timestamp_isSome_iff A' u' v']
    · intro A' u' v' t ht; dsimp only [SatWorkState.toIndex] at ht ⊢
      split_ifs at ht with heq
      · cases ht; omega
      · exact Nat.lt_succ_of_lt (h.valid.timestamp_lt A' u' v' t ht)
    · intro A₁ u₁ v₁ A₂ u₂ v₂ t h₁ h₂; dsimp only [SatWorkState.toIndex] at h₁ h₂
      split_ifs at h₁ h₂ with heq₁ heq₂ heq₂
      · exact ⟨heq₁.1.trans heq₂.1.symm, heq₁.2.1.trans heq₂.2.1.symm,
          heq₁.2.2.trans heq₂.2.2.symm⟩
      · cases h₁; exact absurd (h.valid.timestamp_lt A₂ u₂ v₂ st.nextTime h₂) (Nat.lt_irrefl _)
      · cases h₂; exact absurd (h.valid.timestamp_lt A₁ u₁ v₁ st.nextTime h₁) (Nat.lt_irrefl _)
      · exact h.valid.timestamp_inj A₁ u₁ v₁ A₂ u₂ v₂ t h₁ h₂
    · intro t ht; dsimp only [SatWorkState.toIndex] at ht ⊢
      by_cases hteq : t = st.nextTime
      · exact ⟨A, u, v, by simp [hteq]⟩
      · obtain ⟨A', u', v', hts⟩ := h.valid.exists_of_lt_trueCount t (by
          change t < st.nextTime; omega)
        have hne : ¬ (A' = A ∧ u' = u ∧ v' = v) := by
          rintro ⟨hA, hu, hv⟩
          have hm' := (h.valid.timestamp_isSome_iff A' u' v').mp (by simp [hts])
          simp [SatWorkState.toIndex, hA, hu, hv, hfalse] at hm'
        refine ⟨A', u', v', ?_⟩
        simp only [hne, ↓reduceIte]
        exact hts
    · intro A' u' v' w' hw'; dsimp only [SatWorkState.toIndex] at hw' ⊢
      split_ifs at hw' with heq
      · rcases heq with ⟨hA, hu, hv⟩; subst hA; subst hu; subst hv; cases hw'
        cases w with
        | term _ _ => exact hw
        | eps => exact hw
        | bin B C m =>
          rcases hw with ⟨hr, hB, hC⟩
          refine ⟨hr, by split_ifs <;> [rfl; exact hB],
            by split_ifs <;> [rfl; exact hC], ?_⟩
          intro t tB tC ht htB htC
          simp only [and_self, ↓reduceIte, Option.some.injEq] at ht; subst ht
          have hneB : ¬ (B = A' ∧ m = v') := by
            rintro ⟨rfl, rfl⟩; simp [hfalse] at hB
          have hneC : ¬ (C = A' ∧ m = u') := by
            rintro ⟨rfl, rfl⟩; simp [hfalse] at hC
          simp only [true_and, hneB, ↓reduceIte] at htB
          simp only [and_true, hneC, ↓reduceIte] at htC
          exact ⟨h.valid.timestamp_lt B u' m tB htB, h.valid.timestamp_lt C m v' tC htC⟩
      · have hv := h.valid.witness_valid A' u' v' w' hw'
        cases w' with
        | term _ _ => exact hv
        | eps => exact hv
        | bin B C m =>
          rcases hv with ⟨hr, hB, hC, hts⟩
          refine ⟨hr, by split_ifs <;> [rfl; exact hB],
            by split_ifs <;> [rfl; exact hC], ?_⟩
          intro t tB tC ht htB htC
          have hneB : ¬ (B = A ∧ u' = u ∧ m = v) := by
            rintro ⟨rfl, rfl, rfl⟩; simp [SatWorkState.toIndex, hfalse] at hB
          have hneC : ¬ (C = A ∧ m = u ∧ v' = v) := by
            rintro ⟨rfl, rfl, rfl⟩; simp [SatWorkState.toIndex, hfalse] at hC
          simp only [heq, ↓reduceIte] at ht
          simp only [hneB, ↓reduceIte] at htB
          simp only [hneC, ↓reduceIte] at htC
          exact hts t tB tC ht htB htC
    · exact List.nodup_append.mpr ⟨h.queue_nodup, List.nodup_singleton _, fun p hp q hq heq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; subst heq; exact hnotq hp⟩
    · intro p hp; dsimp only at hp ⊢
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · rcases h.queue_sub p hp with ⟨hm, hd⟩
        exact ⟨by split_ifs <;> [rfl; exact hm], hd⟩
      · exact ⟨by simp, hnotd⟩
    · intro p hp; dsimp only at hp ⊢
      have hm := h.dequeued_sub p hp
      split_ifs <;> [rfl; exact hm]
    · intro A' u' v' hm; dsimp only at hm ⊢
      split_ifs at hm with heq
      · rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inl (by simp)
      · rcases h.true_cov A' u' v' hm with hq | hd
        · exact Or.inl (List.mem_append_left _ hq)
        · exact Or.inr hd

private theorem candValid_mono_insertEntry {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : SatWorkState g.NT V} {A₀ : g.NT} {u₀ v₀ : V} {w₀ : SatWitness g.NT V}
    {A : g.NT} {u v : V} {w : SatWitness g.NT V} (hc : CandValid G g st A u v w) :
    CandValid G g (st.insertEntry A₀ u₀ v₀ w₀) A u v w := by
  cases w with
  | term _ _ => exact hc
  | eps => exact hc
  | bin B C m =>
    exact ⟨hc.1, matrix_mono_insertEntry st A₀ u₀ v₀ w₀ hc.2.1,
      matrix_mono_insertEntry st A₀ u₀ v₀ w₀ hc.2.2⟩

private theorem matrix_mono_foldInsert {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (l : List (N × V × V × SatWitness N V))
    {A : N} {u v : V} (hm : st.matrix A u v = true) :
    (foldInsert st l).matrix A u v = true := by
  induction l generalizing st with
  | nil => exact hm
  | cons c rest ih =>
    rcases c with ⟨A₀, u₀, v₀, w₀⟩
    exact ih _ (matrix_mono_insertEntry st A₀ u₀ v₀ w₀ hm)

private theorem matrix_mem_foldInsert {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (l : List (N × V × V × SatWitness N V))
    {A : N} {u v : V} {w : SatWitness N V} (hmem : (A, u, v, w) ∈ l) :
    (foldInsert st l).matrix A u v = true := by
  induction l generalizing st with
  | nil => cases hmem
  | cons c rest ih =>
    rcases c with ⟨A₀, u₀, v₀, w₀⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead; exact matrix_mono_foldInsert _ rest (matrix_self_insertEntry st A u v w)
    · exact ih _ htail

private theorem dequeued_foldInsert {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (l : List (N × V × V × SatWitness N V)) :
    (foldInsert st l).dequeued = st.dequeued := by
  induction l generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨A₀, u₀, v₀, w₀⟩; exact (ih _).trans (dequeued_insertEntry st A₀ u₀ v₀ w₀)

private theorem steps_foldInsert {N V : Type*} [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (l : List (N × V × V × SatWitness N V)) :
    (foldInsert st l).steps = st.steps + l.length := by
  induction l generalizing st with
  | nil => simp [foldInsert]
  | cons c rest ih =>
    rcases c with ⟨A₀, u₀, v₀, w₀⟩
    have hstep : ((st.insertEntry A₀ u₀ v₀ w₀).addSteps 1).steps = st.steps + 1 := by
      unfold SatWorkState.addSteps SatWorkState.insertEntry; split_ifs <;> rfl
    simp only [foldInsert, List.length_cons, ih, hstep]; omega

private theorem satBaseInv_addSteps {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {st : SatWorkState g.NT V} (h : SatBaseInv G g st) (k : ℕ) :
    SatBaseInv G g (st.addSteps k) :=
  ⟨h.valid, h.queue_nodup, h.queue_sub, h.dequeued_sub, h.true_cov⟩

private theorem satBaseInv_foldInsert {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : SatWorkState g.NT V} (h : SatBaseInv G g st)
    {l : List (g.NT × V × V × SatWitness g.NT V)}
    (hl : ∀ c ∈ l, CandValid G g st c.1 c.2.1 c.2.2.1 c.2.2.2) :
    SatBaseInv G g (foldInsert st l) := by
  induction l generalizing st with
  | nil => exact h
  | cons c rest ih =>
    rcases c with ⟨A₀, u₀, v₀, w₀⟩
    have h1 := satBaseInv_addSteps
      (satBaseInv_insertEntry h (hl (A₀, u₀, v₀, w₀) List.mem_cons_self)) 1
    refine ih h1 fun c' hc' ↦ ?_
    exact candValid_mono_insertEntry (hl c' (List.mem_cons_of_mem _ hc'))

private theorem mem_cnfTermRules_iff {T : Type*} {g : ContextFreeGrammar T} {A : g.NT} {a : T} :
    (A, a) ∈ cnfTermRules g ↔ ⟨A, [.terminal a]⟩ ∈ g.rules := by
  simp only [cnfTermRules, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨⟨inp, out⟩, hr, hmatch⟩
    match out, hmatch with
    | [.terminal b], hmatch =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩; exact hr
  · intro hr; exact ⟨⟨A, [.terminal a]⟩, hr, rfl⟩

private theorem mem_cnfBinRules_iff {T : Type*} {g : ContextFreeGrammar T} {A B C : g.NT} :
    (A, B, C) ∈ cnfBinRules g ↔ ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules := by
  simp only [cnfBinRules, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨⟨inp, out⟩, hr, hmatch⟩
    match out, hmatch with
    | [.nonterminal B', .nonterminal C'], hmatch =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
      rcases hmatch with ⟨rfl, rfl, rfl⟩; exact hr
  · intro hr; exact ⟨⟨A, [.nonterminal B, .nonterminal C]⟩, hr, rfl⟩

private theorem satStep_preserves {V T : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : SatWorkState g.NT V}
    (hbase : SatBaseInv G g st) (hclosed : SatBinClosed g st) :
    let st' := satStep (g := g) (cnfBinRules g) (Finset.univ : Finset V).toList st
    SatBaseInv G g st' ∧ SatBinClosed g st' ∧
      (∀ A u v, st.matrix A u v = true → st'.matrix A u v = true) := by
  unfold satStep
  cases hq : st.queue with
  | nil => exact ⟨hbase, hclosed, fun _ _ _ hm ↦ hm⟩
  | cons p qrest =>
    rcases p with ⟨X, i, j⟩
    dsimp only
    have hp_true : st.matrix X i j = true := (hbase.queue_sub (X, i, j) (by simp [hq])).1
    have hq_nodup : (X, i, j) ∉ qrest ∧ qrest.Nodup := by
      have hn := hbase.queue_nodup; rw [hq] at hn; exact List.nodup_cons.mp hn
    set st0 : SatWorkState g.NT V :=
      { st with queue := qrest, dequeued := insert (X, i, j) st.dequeued, steps := st.steps + 1 }
    have hst0_base : SatBaseInv G g st0 := by
      refine ⟨hbase.valid, hq_nodup.2, ?_, ?_, ?_⟩
      · intro q hq'
        have hmem : q ∈ st.queue := by rw [hq]; exact List.mem_cons_of_mem _ hq'
        have hne : q ≠ (X, i, j) := fun heq ↦ hq_nodup.1 (heq ▸ hq')
        exact ⟨(hbase.queue_sub q hmem).1, by simp [st0, hne, (hbase.queue_sub q hmem).2]⟩
      · intro q hq'; simp only [st0, Finset.mem_insert] at hq'
        rcases hq' with rfl | hq'
        · exact hp_true
        · exact hbase.dequeued_sub q hq'
      · intro A u v hm
        rcases hbase.true_cov A u v hm with hmem | hmem
        · rw [hq, List.mem_cons] at hmem
          rcases hmem with heq | hmem
          · exact Or.inr (by simp [st0, heq])
          · exact Or.inl hmem
        · exact Or.inr (Finset.mem_insert_of_mem hmem)
    set leftCands : List (g.NT × V × V × SatWitness g.NT V) :=
      (cnfBinRules g).flatMap fun (A, B, C) ↦
        if X = B then
          ((Finset.univ : Finset V).toList.filter fun k ↦ st0.matrix C j k).map fun k ↦
            (A, i, k, SatWitness.bin B C j)
        else []
    set rightCands : List (g.NT × V × V × SatWitness g.NT V) :=
      (cnfBinRules g).flatMap fun (A, B, C) ↦
        if X = C then
          ((Finset.univ : Finset V).toList.filter fun h ↦ st0.matrix B h i).map fun h ↦
            (A, h, j, SatWitness.bin B C i)
        else []
    have hleft_valid : ∀ c ∈ leftCands, CandValid G g st0 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hc; simp only [leftCands, List.mem_flatMap] at hc
      rcases hc with ⟨⟨A, B, C⟩, hrule, hc'⟩
      split_ifs at hc' with hXB
      · subst hXB; simp only [List.mem_map, List.mem_filter] at hc'
        rcases hc' with ⟨k, ⟨-, hCk⟩, rfl⟩
        exact ⟨mem_cnfBinRules_iff.mp hrule, hp_true, hCk⟩
      · cases hc'
    have hst1_base := satBaseInv_foldInsert hst0_base hleft_valid
    have hright_valid : ∀ c ∈ rightCands,
        CandValid G g (foldInsert st0 leftCands) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hc; simp only [rightCands, List.mem_flatMap] at hc
      rcases hc with ⟨⟨A, B, C⟩, hrule, hc'⟩
      split_ifs at hc' with hXC
      · subst hXC; simp only [List.mem_map, List.mem_filter] at hc'
        rcases hc' with ⟨h', ⟨-, hBh⟩, rfl⟩
        exact ⟨mem_cnfBinRules_iff.mp hrule,
          matrix_mono_foldInsert st0 leftCands hBh,
          matrix_mono_foldInsert st0 leftCands hp_true⟩
      · cases hc'
    have hst2_base := satBaseInv_foldInsert hst1_base hright_valid
    have hmono : ∀ A u v, st.matrix A u v = true →
        (foldInsert (foldInsert st0 leftCands) rightCands).matrix A u v = true :=
      fun _ _ _ hm ↦ matrix_mono_foldInsert _ rightCands (matrix_mono_foldInsert st0 leftCands hm)
    have hclosed' : SatBinClosed g (foldInsert (foldInsert st0 leftCands) rightCands) := by
      intro A B C u m v hr hB hC
      rw [dequeued_foldInsert, dequeued_foldInsert] at hB hC
      simp only [st0, Finset.mem_insert] at hB hC
      rcases hB with hBp | hBd
      · rcases Prod.mk.inj hBp with ⟨hBX, hmi⟩
        rcases Prod.mk.inj hmi with ⟨hu, hm⟩
        have hCm : st0.matrix C m v = true := by
          rcases hC with hCp | hCd
          · rcases Prod.mk.inj hCp with ⟨hCX, hmv⟩
            rcases Prod.mk.inj hmv with ⟨hm', hv'⟩
            rw [hCX, hm', hv']; exact hp_true
          · exact hbase.dequeued_sub _ hCd
        have hmem : (A, u, v, SatWitness.bin B C m) ∈ leftCands := by
          simp only [leftCands, List.mem_flatMap]
          refine ⟨(A, B, C), mem_cnfBinRules_iff.mpr hr, ?_⟩
          simp only [hBX.symm, ↓reduceIte, hu, hm]
          exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨by simp, hm ▸ hCm⟩, rfl⟩
        exact matrix_mono_foldInsert _ rightCands (matrix_mem_foldInsert st0 leftCands hmem)
      · rcases hC with hCp | hCd
        · rcases Prod.mk.inj hCp with ⟨hCX, hmv⟩
          rcases Prod.mk.inj hmv with ⟨hm, hv⟩
          have hBm : st0.matrix B u m = true := hbase.dequeued_sub _ hBd
          have hmem : (A, u, v, SatWitness.bin B C m) ∈ rightCands := by
            simp only [rightCands, List.mem_flatMap]
            refine ⟨(A, B, C), mem_cnfBinRules_iff.mpr hr, ?_⟩
            simp only [hCX.symm, ↓reduceIte, hm, hv]
            exact List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨by simp, hm ▸ hBm⟩, rfl⟩
          exact matrix_mem_foldInsert _ rightCands hmem
        · exact hmono A u v (hclosed A B C u m v hr hBd hCd)
    exact ⟨hst2_base, hclosed', hmono⟩

private theorem satStep_dequeued_card {V T : Type*} [Fintype V] [DecidableEq V]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {G : LabeledDigraph V T}
    {st : SatWorkState g.NT V} (hbase : SatBaseInv G g st) (hne : st.queue.isEmpty = false) :
    (satStep (g := g) (cnfBinRules g) (Finset.univ : Finset V).toList st).dequeued.card =
      st.dequeued.card + 1 := by
  unfold satStep
  cases hq : st.queue with
  | nil => simp [hq] at hne
  | cons p qrest =>
    rcases p with ⟨X, i, j⟩; dsimp only
    rw [dequeued_foldInsert, dequeued_foldInsert]
    exact Finset.card_insert_of_notMem (hbase.queue_sub _ (by simp [hq])).2

private theorem satLoop_preserves {V T : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT] :
    ∀ (fuel : ℕ) (st : SatWorkState g.NT V),
      SatBaseInv G g st → SatBinClosed g st →
      Fintype.card g.NT * (Fintype.card V) ^ 2 ≤ fuel + st.dequeued.card →
      let st' := satLoop (g := g) (cnfBinRules g) (Finset.univ : Finset V).toList fuel st
      SatBaseInv G g st' ∧ SatBinClosed g st' ∧ st'.queue = [] ∧
        (∀ A u v, st.matrix A u v = true → st'.matrix A u v = true)
  | 0, st, hbase, hclosed, hfuel => by
    have hq_nil : st.queue = [] := by
      cases hq : st.queue with
      | nil => rfl
      | cons p qrest =>
        have hnotd := (hbase.queue_sub p (by simp [hq])).2
        have hlt : st.dequeued.card < (Finset.univ : Finset (g.NT × V × V)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq ↦ hnotd (heq ▸ Finset.mem_univ p)⟩)
        have huniv : (Finset.univ : Finset (g.NT × V × V)).card =
            Fintype.card g.NT * (Fintype.card V) ^ 2 := by
          simp [Fintype.card_prod, Nat.pow_two]
        omega
    exact ⟨hbase, hclosed, hq_nil, fun _ _ _ hm ↦ hm⟩
  | fuel + 1, st, hbase, hclosed, hfuel => by
    unfold satLoop
    split_ifs with hemp
    · exact ⟨hbase, hclosed, List.isEmpty_iff.mp hemp, fun _ _ _ hm ↦ hm⟩
    · have hne : st.queue.isEmpty = false := Bool.eq_false_iff.mpr hemp
      obtain ⟨hb1, hc1, hm1⟩ := satStep_preserves hbase hclosed
      have hcard := satStep_dequeued_card hbase hne
      obtain ⟨hb2, hc2, hq2, hm2⟩ := satLoop_preserves fuel _ hb1 hc1 (by omega)
      exact ⟨hb2, hc2, hq2, fun A u v hm ↦ hm2 A u v (hm1 A u v hm)⟩

private theorem satInitState_inv {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    SatBaseInv G g (satInitState G g) ∧
    SatBinClosed g (satInitState G g) ∧
    (satInitState G g).dequeued = ∅ ∧
    (∀ A u v a, G.edgeLabel u v = some a → ⟨A, [.terminal a]⟩ ∈ g.rules →
      (satInitState G g).matrix A u v = true) ∧
    (∀ u, ⟨g.initial, []⟩ ∈ g.rules → (satInitState G g).matrix g.initial u u = true) := by
  unfold satInitState; dsimp only
  set termCands : List (g.NT × V × V × SatWitness g.NT V) :=
    (cnfTermRules g).flatMap fun (A, a) ↦
      (G.edgesWithLabel a).toList.map fun e ↦
        (A, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)
  set st1 := foldInsert (SatWorkState.empty g.NT V) termCands
  set epsCands : List (g.NT × V × V × SatWitness g.NT V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      (Finset.univ : Finset V).toList.map fun u ↦ (g.initial, u, u, SatWitness.eps)
    else []
  have hterm_valid : ∀ c ∈ termCands,
      CandValid G g (SatWorkState.empty g.NT V) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc; simp only [termCands, List.mem_flatMap] at hc
    rcases hc with ⟨⟨A, a⟩, hrule, hc'⟩
    simp only [List.mem_map, Finset.mem_toList, LabeledDigraph.mem_edgesWithLabel_iff] at hc'
    rcases hc' with ⟨e, he, rfl⟩
    exact ⟨rfl, rfl, a, he, mem_cnfTermRules_iff.mp hrule⟩
  have hst1_base := satBaseInv_foldInsert (satBaseInv_empty G g) hterm_valid
  have heps_valid : ∀ c ∈ epsCands, CandValid G g st1 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc; simp only [epsCands] at hc
    split_ifs at hc with heps
    · simp only [List.mem_map] at hc; rcases hc with ⟨u, -, rfl⟩; exact ⟨rfl, rfl, heps⟩
    · cases hc
  have hst2_base := satBaseInv_foldInsert hst1_base heps_valid
  have hdeq : (foldInsert st1 epsCands).dequeued = ∅ := by
    rw [dequeued_foldInsert, dequeued_foldInsert]; rfl
  refine ⟨hst2_base, ?_, hdeq, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ hB _; rw [hdeq] at hB; cases hB
  · intro A u v a he hr
    have hmem : (A, u, v, SatWitness.term u v) ∈ termCands := by
      simp only [termCands, List.mem_flatMap]
      refine ⟨(A, a), mem_cnfTermRules_iff.mpr hr, ?_⟩
      simp only [List.mem_map, Finset.mem_toList, LabeledDigraph.mem_edgesWithLabel_iff]
      exact ⟨(u, v), he, rfl⟩
    exact matrix_mono_foldInsert st1 epsCands (matrix_mem_foldInsert _ termCands hmem)
  · intro u heps
    have hmem : (g.initial, u, u, SatWitness.eps) ∈ epsCands := by
      simp only [epsCands, heps, ↓reduceIte, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact ⟨u, rfl⟩
    exact matrix_mem_foldInsert st1 epsCands hmem

/-- `satIndexBuild` produces a valid, witness-coherent, timestamp-acyclic `SatIndex`. -/
theorem satIndexBuild_valid {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    SatIndexValid G g (satIndexBuild G g) := by
  obtain ⟨hb0, hc0, -, -, -⟩ := satInitState_inv G g
  exact (satLoop_preserves (Fintype.card g.NT * (Fintype.card V) ^ 2)
    (satInitState G g) hb0 hc0 (by omega)).1.valid

/-! ### Algorithm 2: Explicit path extraction `ExtractPath` (`main.tex:249-262`) -/

private def satExtractAux {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : SatIndex g.NT V} (hval : SatIndexValid G g idx)
    (t : ℕ) (A : g.NT) (u v : V) (ht : idx.timestamp A u v = some t) :
    { p : LabeledPath G u v × ℕ //
      p.1.trace ∈ nonterminalLanguage g A ∧
      ((⟨g.initial, []⟩ ∈ g.rules →
        ∀ r ∈ g.rules, Symbol.nonterminal g.initial ∉ r.output) →
        (p.1.length = 0 → A = g.initial ∧ ⟨g.initial, []⟩ ∈ g.rules ∧ p.2 = 1) ∧
        (1 ≤ p.1.length → p.2 = 2 * p.1.length - 1)) } := by
  have hm : idx.matrix A u v = true := (hval.timestamp_isSome_iff A u v).mp (by simp [ht])
  have hwSome : (idx.witness A u v).isSome = true := (hval.witness_isSome_iff A u v).mpr hm
  cases hw : idx.witness A u v with
  | none => exact absurd hw (by simp [hw] at hwSome)
  | some w =>
    have hvw := hval.witness_valid A u v w hw
    cases w with
    | term u' v' =>
      cases he : G.edgeLabel u v with
      | none =>
        exfalso
        rcases hvw with ⟨-, -, a, ha, -⟩
        rw [he] at ha; cases ha
      | some a =>
        refine ⟨(LabeledPath.single he, 1), ?_, fun _ ↦
          ⟨fun h0 ↦ by simp [LabeledPath.length_single] at h0,
           fun _ ↦ by simp [LabeledPath.length_single]⟩⟩
        have hr : ⟨A, [.terminal a]⟩ ∈ g.rules := by
          rcases hvw with ⟨-, -, a', ha', hr'⟩
          rw [he] at ha'
          cases ha'; exact hr'
        rw [LabeledPath.trace_single, mem_nonterminalLanguage_iff]
        exact ContextFreeGrammar.Produces.single
          (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | eps =>
      rcases hvw with ⟨rfl, rfl, hr⟩
      refine ⟨(LabeledPath.nil u, 1), ?_, fun _ ↦
        ⟨fun _ ↦ ⟨rfl, hr, rfl⟩,
         fun h1 ↦ by simp [LabeledPath.length_nil] at h1⟩⟩
      rw [LabeledPath.trace_nil, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | bin B C m =>
      rcases hvw with ⟨hr, hB, hC, hts⟩
      have htsB_some : (idx.timestamp B u m).isSome = true :=
        (hval.timestamp_isSome_iff B u m).mpr hB
      have htsC_some : (idx.timestamp C m v).isSome = true :=
        (hval.timestamp_isSome_iff C m v).mpr hC
      cases htB : idx.timestamp B u m with
      | none => exact absurd htB (by simp [htB] at htsB_some)
      | some tB =>
        cases htC : idx.timestamp C m v with
        | none => exact absurd htC (by simp [htC] at htsC_some)
        | some tC =>
          have hlt := hts t tB tC ht htB htC
          have htB_lt : tB < t := hlt.1
          have htC_lt : tC < t := hlt.2
          let res1 := satExtractAux hval tB B u m htB
          let res2 := satExtractAux hval tC C m v htC
          refine ⟨(res1.1.1.append res2.1.1, 1 + res1.1.2 + res2.1.2), ?_, fun hnoS ↦ ⟨?_, ?_⟩⟩
          · rw [LabeledPath.trace_append, mem_nonterminalLanguage_iff, List.map_append]
            have hstep : g.Produces [.nonterminal A] [.nonterminal B, .nonterminal C] :=
              ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
            exact hstep.trans_derives (ContextFreeGrammar.Derives.append
              ((mem_nonterminalLanguage_iff g B _).mp res1.2.1)
              ((mem_nonterminalLanguage_iff g C _).mp res2.2.1))
          · intro h0
            simp only [LabeledPath.length_append] at h0
            obtain ⟨hBi, heps, -⟩ := (res1.2.2 hnoS).1 (by omega)
            exact absurd (by simp [hBi]) (hnoS heps _ hr)
          · intro _
            have hB_pos : 1 ≤ res1.1.1.length := by
              by_contra h0
              obtain ⟨hBi, heps, -⟩ := (res1.2.2 hnoS).1 (by omega)
              exact hnoS heps _ hr (by simp [hBi])
            have hC_pos : 1 ≤ res2.1.1.length := by
              by_contra h0
              obtain ⟨hCi, heps, -⟩ := (res2.2.2 hnoS).1 (by omega)
              exact hnoS heps _ hr (by simp [hCi])
            have h1 := (res1.2.2 hnoS).2 hB_pos
            have h2 := (res2.2.2 hnoS).2 hC_pos
            simp only [LabeledPath.length_append]
            omega
termination_by t

/-- Extract an explicit accepted witness path `π : u ~> v` from a valid `SatIndex`
(`ExtractPath`, Algorithm 2, `main.tex:249-262`). -/
def satExtractPath {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : SatIndex g.NT V} (hval : SatIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) : LabeledPath G u v :=
  let hts := (hval.timestamp_isSome_iff A u v).mpr hm
  (satExtractAux hval ((idx.timestamp A u v).get hts) A u v (Option.some_get hts).symm).1.1

/-- Recursive call count of `satExtractPath`. -/
def satExtractSteps {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : SatIndex g.NT V} (hval : SatIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) : ℕ :=
  let hts := (hval.timestamp_isSome_iff A u v).mpr hm
  (satExtractAux hval ((idx.timestamp A u v).get hts) A u v (Option.some_get hts).symm).1.2

/-- Soundness of Algorithm 2 (`ExtractPath`): the extracted path has trace in `L_G(A)`. -/
theorem satExtractPath_trace_mem {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : SatIndex g.NT V} (hval : SatIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) :
    (satExtractPath hval A u v hm).trace ∈ nonterminalLanguage g A := by
  unfold satExtractPath
  exact (satExtractAux hval _ A u v _).2.1

/-- Output-linear bound on recursive calls of `satExtractPath` when `S` does not appear on
right-hand sides of binary rules whenever `S → ε ∈ P` (including every
`Cslib.ChomskyNormalFormGrammar`): `steps ≤ 2 * |π| + 1`. -/
theorem satExtractSteps_le {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : SatIndex g.NT V} (hval : SatIndexValid G g idx)
    (hnoS : ⟨g.initial, []⟩ ∈ g.rules →
      ∀ r ∈ g.rules, Symbol.nonterminal g.initial ∉ r.output)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) :
    satExtractSteps hval A u v hm ≤ 2 * (satExtractPath hval A u v hm).length + 1 := by
  unfold satExtractSteps satExtractPath
  let hts := (hval.timestamp_isSome_iff A u v).mpr hm
  let res := satExtractAux hval ((idx.timestamp A u v).get hts) A u v (Option.some_get hts).symm
  change res.1.2 ≤ 2 * res.1.1.length + 1
  by_cases h0 : res.1.1.length = 0
  · obtain ⟨-, -, hs⟩ := (res.2.2 hnoS).1 h0; omega
  · have hs := (res.2.2 hnoS).2 (by omega); omega

/-! ### Theorem 2.1: Correctness of `SatIndex` (`thm:sat-correct`, `main.tex:192-221`) -/

/-- **Theorem 2.1 (`thm:sat-correct`, `main.tex:192-221`)**: For any CNF grammar `g` and
labeled directed graph `G`, Algorithm 1 computes the exact nonterminal relations:
`M_A[u, v] = true ↔ (u, v) ∈ R_A` for all `A ∈ N` and `u, v ∈ V`. -/
theorem satIndexBuild_correct {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (hcnf : IsCNF g)
    (A : g.NT) (u v : V) :
    (satIndexBuild G g).matrix A u v = true ↔ (u, v) ∈ nonterminalRel G g A := by
  rw [mem_nonterminalRel_iff]
  constructor
  · intro hm
    have hval := satIndexBuild_valid G g
    exact ⟨satExtractPath hval A u v hm, satExtractPath_trace_mem hval A u v hm⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨hb0, hc0, -, hterm0, heps0⟩ := satInitState_inv G g
    obtain ⟨hbf, hcf, hqf, hmf⟩ :=
      satLoop_preserves (Fintype.card g.NT * (Fintype.card V) ^ 2) (satInitState G g) hb0 hc0
        (by omega)
    change (satIndexBuildState G g).matrix A u v = true
    have hmem_deq : ∀ X x y, (satIndexBuildState G g).matrix X x y = true →
        (X, x, y) ∈ (satIndexBuildState G g).dequeued := by
      intro X x y hm
      rcases hbf.true_cov X x y hm with hq | hd
      · rw [hqf] at hq; cases hq
      · exact hd
    obtain ⟨k, hk⟩ := DerivesIn.of_derives ((mem_nonterminalLanguage_iff g A _).mp hπ)
    suffices hcomp : ∀ (k : ℕ) (A : g.NT) (u v : V) (π : LabeledPath G u v)
        (ws : List (Symbol T g.NT)), ws = π.trace.map .terminal →
        DerivesIn g k [.nonterminal A] ws →
        (satIndexBuildState G g).matrix A u v = true from
      hcomp k A u v π _ rfl hk
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A u v π ws hws hder
      cases hder with
      | refl =>
        cases htr : π.trace with
        | nil => rw [htr] at hws; simp at hws
        | cons a w => rw [htr] at hws; simp at hws
      | @head k' _ mid _ hp hrest =>
        subst hws
        obtain ⟨r, hr, rfl, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
        rcases hcnf.rule hr with ⟨B, C, hout⟩ | ⟨a, hout⟩ | ⟨hinit, hout⟩
        · rw [hout] at hrest
          have hrest' : DerivesIn g k' ([.nonterminal B] ++ [.nonterminal C])
              (π.trace.map .terminal) := hrest
          obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
          obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
          obtain ⟨m, π₁, π₂, h₁, h₂, -⟩ := π.split_of_trace_append htr
          have hB := ih k₁ (by omega) B u m π₁ _ (congrArg _ h₁.symm) hx
          have hC := ih k₂ (by omega) C m v π₂ _ (congrArg _ h₂.symm) hy
          have hr' : ⟨r.input, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules := by
            rcases r with ⟨inp, out⟩; dsimp only at hout ⊢; subst hout; exact hr
          exact hcf r.input B C u m v hr' (hmem_deq B u m hB) (hmem_deq C m v hC)
        · rw [hout] at hrest
          have hmap :=
            (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hrest.to_derives
          have htr : π.trace = [a] :=
            List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
          have he := π.edgeLabel_of_trace_singleton htr
          have hr' : ⟨r.input, [.terminal a]⟩ ∈ g.rules := by
            rcases r with ⟨inp, out⟩; dsimp only at hout ⊢; subst hout; exact hr
          exact hmf r.input u v (hterm0 r.input u v a he hr')
        · rw [hout] at hrest
          have hmap :=
            (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
          have htr : π.trace = [] := List.map_eq_nil_iff.mp hmap
          obtain rfl := π.eq_of_trace_nil htr
          have hr' : ⟨g.initial, []⟩ ∈ g.rules := by
            rcases r with ⟨inp, out⟩; dsimp only at hinit hout ⊢; subst hinit; subst hout; exact hr
          rw [hinit]; exact hmf g.initial u u (heps0 u hr')

/-- Query correctness for `SatIndex.query` (`main.tex:122, 226`). -/
theorem satIndexBuild_query_correct {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (hcnf : IsCNF g) (s t : V) :
    (satIndexBuild G g).query g.initial s t = true ↔ cfrQuery G g s t := by
  rw [SatIndex.query, satIndexBuild_correct G g hcnf g.initial s t,
    cfrQuery_iff_mem_nonterminalRel]

/-! ### Theorem 2.2: Baseline preprocessing, space, and query bounds (`thm:sat-bounds`) -/

private def leftTriples {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (B C : N) : Finset (V × V × V) :=
  Finset.univ.filter fun t ↦ (B, t.1, t.2.1) ∈ st.dequeued ∧ st.matrix C t.2.1 t.2.2 = true

private def rightTriples {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (B C : N) : Finset (V × V × V) :=
  Finset.univ.filter fun t ↦ st.matrix B t.1 t.2.1 = true ∧ (C, t.2.1, t.2.2) ∈ st.dequeued

private noncomputable def binBudget {V T : Type*} [Fintype V] [DecidableEq V]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (st : SatWorkState g.NT V) : ℕ :=
  ((cnfBinRules g).map fun r ↦
    (leftTriples st r.2.1 r.2.2).card + (rightTriples st r.2.1 r.2.2).card).sum

private theorem leftTriples_mono {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    {st₁ st₂ : SatWorkState N V} (hdeq : st₁.dequeued ⊆ st₂.dequeued)
    (hmat : ∀ A u v, st₁.matrix A u v = true → st₂.matrix A u v = true) (B C : N) :
    leftTriples st₁ B C ⊆ leftTriples st₂ B C := by
  intro t ht
  simp only [leftTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨hdeq ht.1, hmat _ _ _ ht.2⟩

private theorem rightTriples_mono {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    {st₁ st₂ : SatWorkState N V} (hdeq : st₁.dequeued ⊆ st₂.dequeued)
    (hmat : ∀ A u v, st₁.matrix A u v = true → st₂.matrix A u v = true) (B C : N) :
    rightTriples st₁ B C ⊆ rightTriples st₂ B C := by
  intro t ht
  simp only [rightTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨hmat _ _ _ ht.1, hdeq ht.2⟩

private theorem binBudget_mono {V T : Type*} [Fintype V] [DecidableEq V]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {st₁ st₂ : SatWorkState g.NT V}
    (hdeq : st₁.dequeued ⊆ st₂.dequeued)
    (hmat : ∀ A u v, st₁.matrix A u v = true → st₂.matrix A u v = true) :
    binBudget g st₁ ≤ binBudget g st₂ :=
  List.sum_le_sum fun r _ ↦
    Nat.add_le_add (Finset.card_le_card (leftTriples_mono hdeq hmat r.2.1 r.2.2))
      (Finset.card_le_card (rightTriples_mono hdeq hmat r.2.1 r.2.2))

private theorem card_leftTriples_insert {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (X B C : N) (i j : V) (hnot : (X, i, j) ∉ st.dequeued) :
    let st0 : SatWorkState N V := { st with dequeued := insert (X, i, j) st.dequeued }
    (leftTriples st B C).card +
      (if X = B then ((Finset.univ : Finset V).filter fun k ↦ st.matrix C j k = true).card
        else 0) ≤
    (leftTriples st0 B C).card := by
  intro st0
  split_ifs with hXB
  · subst hXB
    let S : Finset (V × V × V) :=
      ((Finset.univ : Finset V).filter fun k ↦ st.matrix C j k = true).image fun k ↦ (i, j, k)
    have hcardS : S.card =
        ((Finset.univ : Finset V).filter fun k ↦ st.matrix C j k = true).card :=
      Finset.card_image_of_injective _ fun _ _ heq ↦ by simpa using heq
    have hdisj : Disjoint (leftTriples st X C) S := by
      rw [Finset.disjoint_left]
      intro t ht hS
      simp only [leftTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨_, -, rfl⟩; exact hnot ht.1
    have hsub : leftTriples st X C ∪ S ⊆ leftTriples st0 X C := by
      intro t ht; simp only [Finset.mem_union] at ht
      rcases ht with ht | hS
      · exact leftTriples_mono (st₁ := st) (st₂ := st0)
          (Finset.subset_insert _ _) (fun _ _ _ hm ↦ hm) X C ht
      · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rcases hS with ⟨k, hk, rfl⟩; simp [leftTriples, st0, hk]
    calc
      (leftTriples st X C).card +
          ((Finset.univ : Finset V).filter fun k ↦ st.matrix C j k = true).card
        = (leftTriples st X C).card + S.card := by rw [hcardS]
      _ = (leftTriples st X C ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (leftTriples st0 X C).card := Finset.card_le_card hsub
  · simpa using Finset.card_le_card (leftTriples_mono (st₁ := st) (st₂ := st0)
      (Finset.subset_insert _ _) (fun _ _ _ hm ↦ hm) B C)

private theorem card_rightTriples_insert {N V : Type*} [Fintype V] [DecidableEq N] [DecidableEq V]
    (st : SatWorkState N V) (X B C : N) (i j : V) (hnot : (X, i, j) ∉ st.dequeued) :
    let st0 : SatWorkState N V := { st with dequeued := insert (X, i, j) st.dequeued }
    (rightTriples st B C).card +
      (if X = C then ((Finset.univ : Finset V).filter fun h ↦ st.matrix B h i = true).card
        else 0) ≤
    (rightTriples st0 B C).card := by
  intro st0
  split_ifs with hXC
  · subst hXC
    let S : Finset (V × V × V) :=
      ((Finset.univ : Finset V).filter fun h ↦ st.matrix B h i = true).image fun h ↦ (h, i, j)
    have hcardS : S.card =
        ((Finset.univ : Finset V).filter fun h ↦ st.matrix B h i = true).card :=
      Finset.card_image_of_injective _ fun _ _ heq ↦ by simpa using heq
    have hdisj : Disjoint (rightTriples st B X) S := by
      rw [Finset.disjoint_left]
      intro t ht hS
      simp only [rightTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨_, -, rfl⟩; exact hnot ht.2
    have hsub : rightTriples st B X ∪ S ⊆ rightTriples st0 B X := by
      intro t ht; simp only [Finset.mem_union] at ht
      rcases ht with ht | hS
      · exact rightTriples_mono (st₁ := st) (st₂ := st0)
          (Finset.subset_insert _ _) (fun _ _ _ hm ↦ hm) B X ht
      · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rcases hS with ⟨h, hh, rfl⟩; simp [rightTriples, st0, hh]
    calc
      (rightTriples st B X).card +
          ((Finset.univ : Finset V).filter fun h ↦ st.matrix B h i = true).card
        = (rightTriples st B X).card + S.card := by rw [hcardS]
      _ = (rightTriples st B X ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (rightTriples st0 B X).card := Finset.card_le_card hsub
  · simpa using Finset.card_le_card (rightTriples_mono (st₁ := st) (st₂ := st0)
      (Finset.subset_insert _ _) (fun _ _ _ hm ↦ hm) B C)

private theorem length_filter_toList_univ {V : Type*} [Fintype V] (p : V → Bool) :
    ((Finset.univ : Finset V).toList.filter p).length =
      ((Finset.univ : Finset V).filter fun v ↦ p v = true).card := by
  classical
  have hnd : ((Finset.univ : Finset V).toList.filter p).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext v; simp

private theorem satStep_steps_inv {V T : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {initSteps : ℕ} {st : SatWorkState g.NT V}
    (hbase : SatBaseInv G g st)
    (hsteps : st.steps ≤ initSteps + st.dequeued.card + binBudget g st) :
    let st' := satStep (g := g) (cnfBinRules g) (Finset.univ : Finset V).toList st
    st'.steps ≤ initSteps + st'.dequeued.card + binBudget g st' := by
  unfold satStep
  cases hq : st.queue with
  | nil => exact hsteps
  | cons p qrest =>
    rcases p with ⟨X, i, j⟩; dsimp only
    have hnotd : (X, i, j) ∉ st.dequeued := (hbase.queue_sub _ (by simp [hq])).2
    set st0 : SatWorkState g.NT V :=
      { st with queue := qrest, dequeued := insert (X, i, j) st.dequeued, steps := st.steps + 1 }
    set leftCands : List (g.NT × V × V × SatWitness g.NT V) :=
      (cnfBinRules g).flatMap fun (A, B, C) ↦
        if X = B then
          ((Finset.univ : Finset V).toList.filter fun k ↦ st0.matrix C j k).map fun k ↦
            (A, i, k, SatWitness.bin B C j)
        else []
    set rightCands : List (g.NT × V × V × SatWitness g.NT V) :=
      (cnfBinRules g).flatMap fun (A, B, C) ↦
        if X = C then
          ((Finset.univ : Finset V).toList.filter fun h ↦ st0.matrix B h i).map fun h ↦
            (A, h, j, SatWitness.bin B C i)
        else []
    have hst_steps :
        (foldInsert (foldInsert st0 leftCands) rightCands).steps =
          st.steps + 1 + leftCands.length + rightCands.length := by
      rw [steps_foldInsert, steps_foldInsert]
    have hst_deq :
        (foldInsert (foldInsert st0 leftCands) rightCands).dequeued.card =
          st.dequeued.card + 1 := by
      rw [dequeued_foldInsert, dequeued_foldInsert]; exact Finset.card_insert_of_notMem hnotd
    have hbud_mono : binBudget g st0 ≤
        binBudget g (foldInsert (foldInsert st0 leftCands) rightCands) :=
      binBudget_mono (by simp [dequeued_foldInsert])
        fun _ _ _ hm ↦ matrix_mono_foldInsert _ rightCands (matrix_mono_foldInsert st0 leftCands hm)
    have hleft_len : leftCands.length =
        ((cnfBinRules g).map fun r ↦
          if X = r.2.1 then
            ((Finset.univ : Finset V).filter fun k ↦ st.matrix r.2.2 j k = true).card
          else 0).sum := by
      simp only [leftCands, List.length_flatMap]; congr 1
      apply List.map_congr_left; rintro ⟨A, B, C⟩ -
      split_ifs <;> [rw [List.length_map, length_filter_toList_univ]; rfl]
    have hright_len : rightCands.length =
        ((cnfBinRules g).map fun r ↦
          if X = r.2.2 then
            ((Finset.univ : Finset V).filter fun h ↦ st.matrix r.2.1 h i = true).card
          else 0).sum := by
      simp only [rightCands, List.length_flatMap]; congr 1
      apply List.map_congr_left; rintro ⟨A, B, C⟩ -
      split_ifs <;> [rw [List.length_map, length_filter_toList_univ]; rfl]
    have hbud_inc : binBudget g st + leftCands.length + rightCands.length ≤ binBudget g st0 := by
      rw [binBudget, binBudget, hleft_len, hright_len]
      have hlist : ∀ (l : List (g.NT × g.NT × g.NT)),
          (l.map fun r ↦ (leftTriples st r.2.1 r.2.2).card + (rightTriples st r.2.1 r.2.2).card).sum
          + (l.map fun r ↦
              if X = r.2.1 then
                ((Finset.univ : Finset V).filter fun k ↦ st.matrix r.2.2 j k = true).card
              else 0).sum
          + (l.map fun r ↦
              if X = r.2.2 then
                ((Finset.univ : Finset V).filter fun h ↦ st.matrix r.2.1 h i = true).card
              else 0).sum
          ≤ (l.map fun r ↦
              (leftTriples st0 r.2.1 r.2.2).card + (rightTriples st0 r.2.1 r.2.2).card).sum := by
        intro l
        induction l with
        | nil => simp
        | cons r rest ih =>
          rcases r with ⟨A, B, C⟩; simp only [List.map_cons, List.sum_cons]
          have hL := card_leftTriples_insert st X B C i j hnotd
          have hR := card_rightTriples_insert st X B C i j hnotd
          change (leftTriples st B C).card +
              (if X = B then ((Finset.univ : Finset V).filter fun k ↦ st.matrix C j k = true).card
                else 0) ≤ (leftTriples st0 B C).card at hL
          change (rightTriples st B C).card +
              (if X = C then ((Finset.univ : Finset V).filter fun h ↦ st.matrix B h i = true).card
                else 0) ≤ (rightTriples st0 B C).card at hR
          omega
      exact hlist (cnfBinRules g)
    omega

private theorem satLoop_steps_inv {V T : Type*} [Fintype V] [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT] {initSteps : ℕ} :
    ∀ (fuel : ℕ) (st : SatWorkState g.NT V),
      SatBaseInv G g st → SatBinClosed g st →
      st.steps ≤ initSteps + st.dequeued.card + binBudget g st →
      let st' := satLoop (g := g) (cnfBinRules g) (Finset.univ : Finset V).toList fuel st
      st'.steps ≤ initSteps + st'.dequeued.card + binBudget g st'
  | 0, _, _, _, h => h
  | fuel + 1, st, hbase, hclosed, h => by
    unfold satLoop
    split_ifs with hemp
    · exact h
    · obtain ⟨hb1, hc1, -⟩ := satStep_preserves hbase hclosed
      exact satLoop_steps_inv fuel _ hb1 hc1 (satStep_steps_inv hbase h)

private theorem cnfRules_count_le {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] :
    (cnfTermRules g).length + (cnfBinRules g).length +
      (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) ≤ numProductions g := by
  have hlist : ∀ (l : List (ContextFreeRule T g.NT)),
      (l.filterMap fun r ↦ match r.output with
        | [.terminal a] => some (r.input, a) | _ => none).length
      + (l.filterMap fun r ↦ match r.output with
          | [.nonterminal B, .nonterminal C] => some (r.input, B, C) | _ => none).length
      + (l.filter fun r ↦ decide (r = ⟨g.initial, []⟩)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      rcases r with ⟨inp, out⟩
      match out with
      | [] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons]
        split_ifs <;> (try rw [List.length_cons]) <;> omega
      | [.terminal a] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.nonterminal B, .nonterminal C] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.nonterminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.terminal _, _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.nonterminal _, .terminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | _ :: _ :: _ :: _ =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
  have heps : (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) ≤
      (g.rules.toList.filter fun r ↦ decide (r = ⟨g.initial, []⟩)).length := by
    split_ifs with hr
    · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hr, by simp⟩)
    · exact Nat.zero_le _
  have hbound := hlist g.rules.toList
  rw [Finset.length_toList] at hbound
  exact Nat.le_trans (by unfold cnfTermRules cnfBinRules; omega) hbound

/-- **Theorem 2.2 (`thm:sat-bounds`, `main.tex:223-246`) — Triple-accounting & cubic bound**:
Algorithm 1 runs in time `≤ 3 · |P| · n^3` (with each binary production `A → B C` charged at
most `2 · |T_{A → B C}| ≤ 2 · n^3` operations), uses `|N| · n^2` Boolean matrix entries and
`|N| · n^2` witness slots, and answers queries in `O(1)` (`1` step). -/
theorem satIndexBuild_bounds {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    satIndexBuildSteps G g ≤ 3 * numProductions g * (Fintype.card V) ^ 3 ∧
    (satIndexBuild G g).matrixSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    (satIndexBuild G g).witnessSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    (satIndexBuild G g).trueCount ≤ Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    SatIndex.querySteps = 1 := by
  classical
  obtain ⟨hb0, hc0, -, -, -⟩ := satInitState_inv G g
  have hinit_steps : (satInitState G g).steps ≤
      (cnfTermRules g).length * G.numEdges +
        (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) := by
    unfold satInitState; dsimp only
    rw [steps_foldInsert, steps_foldInsert]
    have h0 : (SatWorkState.empty g.NT V).steps = 0 := rfl
    rw [h0, Nat.zero_add]
    have hterm_len :
        ((cnfTermRules g).flatMap fun x ↦
          (G.edgesWithLabel x.2).toList.map fun e ↦
            (x.1, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)).length ≤
          (cnfTermRules g).length * G.numEdges := by
      rw [List.length_flatMap]
      have hle : ∀ l : List (g.NT × T),
          (l.map fun x ↦ ((G.edgesWithLabel x.2).toList.map
            fun e ↦ (x.1, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)).length).sum ≤
            l.length * G.numEdges := by
        intro l
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_map, Finset.length_toList,
            List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
          have := G.card_edgesWithLabel_le_numEdges x.2; omega
      exact hle (cnfTermRules g)
    have hterm_eq :
        ((cnfTermRules g).flatMap fun (A, a) ↦
          (G.edgesWithLabel a).toList.map fun e ↦
            (A, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)).length =
        ((cnfTermRules g).flatMap fun x ↦
          (G.edgesWithLabel x.2).toList.map fun e ↦
            (x.1, e.1, e.2, SatWitness.term (N := g.NT) e.1 e.2)).length := rfl
    have heps_len :
        (if ⟨g.initial, []⟩ ∈ g.rules then
          (Finset.univ : Finset V).toList.map fun u ↦
            (g.initial, u, u, SatWitness.eps (N := g.NT) (V := V))
        else []).length =
          if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0 := by
      split_ifs <;> simp
    rw [hterm_eq, heps_len]
    omega
  have hstepf := satLoop_steps_inv (initSteps := (satInitState G g).steps)
    (Fintype.card g.NT * (Fintype.card V) ^ 2) (satInitState G g) hb0 hc0 (by omega)
  obtain ⟨hbf, -, -, -⟩ := satLoop_preserves (Fintype.card g.NT * (Fintype.card V) ^ 2)
    (satInitState G g) hb0 hc0 (by omega)
  set stf := satIndexBuildState G g
  change stf.steps ≤ (satInitState G g).steps + stf.dequeued.card + binBudget g stf at hstepf
  have hbud_le : binBudget g stf ≤ 2 * (cnfBinRules g).length * (Fintype.card V) ^ 3 := by
    unfold binBudget
    have hle : ∀ l : List (g.NT × g.NT × g.NT),
        (l.map fun r ↦
          (leftTriples stf r.2.1 r.2.2).card + (rightTriples stf r.2.1 r.2.2).card).sum ≤
          2 * l.length * (Fintype.card V) ^ 3 := by
      intro l
      induction l with
      | nil => simp
      | cons r rest ih =>
        rcases r with ⟨A, B, C⟩; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hLsub : leftTriples stf B C ⊆ stf.toIndex.activeTriples B C := by
          intro t ht
          simp only [leftTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [SatIndex.activeTriples, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hbf.dequeued_sub _ ht.1, ht.2⟩
        have hRsub : rightTriples stf B C ⊆ stf.toIndex.activeTriples B C := by
          intro t ht
          simp only [rightTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [SatIndex.activeTriples, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ht.1, hbf.dequeued_sub _ ht.2⟩
        have hLcard := (Finset.card_le_card hLsub).trans (stf.toIndex.card_activeTriples_le B C)
        have hRcard := (Finset.card_le_card hRsub).trans (stf.toIndex.card_activeTriples_le B C)
        have hmul : 2 * (rest.length + 1) * Fintype.card V ^ 3 =
            2 * rest.length * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
    exact hle (cnfBinRules g)
  have hdeq_le : stf.dequeued.card ≤ numProductions g * (Fintype.card V) ^ 2 := by
    let activeNT : Finset g.NT := g.rules.image ContextFreeRule.input
    have hsub : stf.dequeued ⊆ activeNT ×ˢ (Finset.univ : Finset (V × V)) := by
      intro p hp; rcases p with ⟨A, u, v⟩
      have hm := hbf.dequeued_sub _ hp
      have hwSome : (stf.witness A u v).isSome = true :=
        (hbf.valid.witness_isSome_iff A u v).mpr hm
      cases hw : stf.witness A u v with
      | none => simp [hw] at hwSome
      | some w =>
        have hvw := hbf.valid.witness_valid A u v w hw
        have hA : A ∈ activeNT := by
          simp only [activeNT, Finset.mem_image]
          cases w with
          | term _ _ => rcases hvw with ⟨-, -, a, -, hr⟩; exact ⟨⟨A, [.terminal a]⟩, hr, rfl⟩
          | eps => rcases hvw with ⟨rfl, -, hr⟩; exact ⟨⟨g.initial, []⟩, hr, rfl⟩
          | bin B C _ =>
            rcases hvw with ⟨hr, -, -, -⟩; exact ⟨⟨A, [.nonterminal B, .nonterminal C]⟩, hr, rfl⟩
        exact Finset.mem_product.mpr ⟨hA, Finset.mem_univ _⟩
    calc
      stf.dequeued.card ≤ (activeNT ×ˢ (Finset.univ : Finset (V × V))).card :=
        Finset.card_le_card hsub
      _ = activeNT.card * (Finset.univ : Finset (V × V)).card := Finset.card_product _ _
      _ ≤ numProductions g * (Fintype.card V) ^ 2 := by
        have hcard : activeNT.card ≤ numProductions g := Finset.card_image_le
        have huniv : (Finset.univ : Finset (V × V)).card = (Fintype.card V) ^ 2 := by
          simp [Fintype.card_prod, Nat.pow_two]
        rw [huniv]; exact Nat.mul_le_mul_right _ hcard
  have htrue_le : stf.toIndex.trueCount ≤ Fintype.card g.NT * (Fintype.card V) ^ 2 := by
    let f : Fin stf.toIndex.trueCount → g.NT × V × V := fun t ↦
      let hex := hbf.valid.exists_of_lt_trueCount t.1 t.2
      (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
    have hf : ∀ t : Fin stf.toIndex.trueCount,
        stf.toIndex.timestamp (f t).1 (f t).2.1 (f t).2.2 = some t.1 := fun t ↦
      (hbf.valid.exists_of_lt_trueCount t.1 t.2).choose_spec.choose_spec.choose_spec
    have hinj : Function.Injective f := by
      intro t₁ t₂ heq
      have h1 := hf t₁; rw [heq] at h1
      exact Fin.ext (Option.some.inj (h1.symm.trans (hf t₂)))
    simpa [Fintype.card_prod, Nat.pow_two] using Fintype.card_le_of_injective f hinj
  have hrules := cnfRules_count_le g
  have hsteps_final : satIndexBuildSteps G g ≤ 3 * numProductions g * (Fintype.card V) ^ 3 := by
    change stf.steps ≤ _
    set n := Fintype.card V
    by_cases hn : n = 0
    · have hm0 : G.numEdges = 0 := Nat.eq_zero_of_le_zero (by simpa [n, hn] using G.numEdges_le_sq)
      have hdeq0' : stf.dequeued.card ≤ 0 := by simpa [n, hn] using hdeq_le
      have hbud0 : binBudget g stf ≤ 0 := by simpa [n, hn] using hbud_le
      have hinit0 : (satInitState G g).steps ≤ 0 := by simpa [n, hn, hm0] using hinit_steps
      have : stf.steps ≤ 0 :=
        hstepf.trans (by omega)
      simp [n, hn]; omega
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_le_n3 : n ≤ n ^ 3 := by
        calc
          n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (n * n) := Nat.mul_le_mul_left n (Nat.mul_pos hn1 hn1)
          _ = n ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]
      have hn2_le_n3 : n ^ 2 ≤ n ^ 3 := by
        calc
          n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn1
          _ = n ^ 3 := (Nat.pow_succ n 2).symm
      have hterm_b : (cnfTermRules g).length * G.numEdges ≤ (cnfTermRules g).length * n ^ 3 :=
        Nat.mul_le_mul_left _ (G.numEdges_le_sq.trans hn2_le_n3)
      have heps_b : (if ⟨g.initial, []⟩ ∈ g.rules then n else 0) ≤
          (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) * n ^ 3 := by
        split_ifs <;> simp [hn_le_n3]
      have hdeq_b : stf.dequeued.card ≤ numProductions g * n ^ 3 :=
        hdeq_le.trans (Nat.mul_le_mul_left _ hn2_le_n3)
      have hsum_rules :
          (cnfTermRules g).length * n ^ 3 +
            (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) * n ^ 3 +
            2 * (cnfBinRules g).length * n ^ 3 ≤ 2 * numProductions g * n ^ 3 := by
        have h1 : (cnfTermRules g).length +
            (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) +
            2 * (cnfBinRules g).length ≤ 2 * numProductions g := by omega
        calc
          (cnfTermRules g).length * n ^ 3 +
              (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) * n ^ 3 +
              2 * (cnfBinRules g).length * n ^ 3
            = ((cnfTermRules g).length +
                (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) +
                2 * (cnfBinRules g).length) * n ^ 3 := by rw [Nat.add_mul, Nat.add_mul]
          _ ≤ (2 * numProductions g) * n ^ 3 := Nat.mul_le_mul_right _ h1
          _ = 2 * numProductions g * n ^ 3 := rfl
      calc
        stf.steps ≤ (satInitState G g).steps + stf.dequeued.card + binBudget g stf := hstepf
        _ ≤ ((cnfTermRules g).length * G.numEdges +
              (if ⟨g.initial, []⟩ ∈ g.rules then n else 0)) +
            numProductions g * n ^ 3 + 2 * (cnfBinRules g).length * n ^ 3 := by
          have := hinit_steps; have := hdeq_b; have := hbud_le; omega
        _ ≤ (cnfTermRules g).length * n ^ 3 +
            (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) * n ^ 3 +
            2 * (cnfBinRules g).length * n ^ 3 + numProductions g * n ^ 3 := by
          have := hterm_b; have := heps_b; omega
        _ ≤ 2 * numProductions g * n ^ 3 + numProductions g * n ^ 3 :=
          Nat.add_le_add_right hsum_rules _
        _ = 3 * numProductions g * n ^ 3 := by rw [← Nat.add_mul]; congr 1; omega
  exact ⟨hsteps_final, rfl, rfl, htrue_le, rfl⟩

end Papers.arxiv_2602_23401
