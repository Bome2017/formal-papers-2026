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
public import Mathlib.Data.Fintype.Prod

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Subcubic Linear Reachability Index (`LinIndex`)

This module formalizes Section 3.2 of Alpay & Sarioglu (`arXiv:2602.23401`, `main.tex:344-467`):

- **Definition (`LinWitness`, `LinIndex`)**: terminal-anchored witness records and reachability
  index for grammars in Terminal-Anchored Linear Normal Form (TALNF).
- **Algorithm 3 (`linIndexBuild`, `linIndexBuildSteps`)**: worklist closure over label-partitioned
  in-neighborhoods `In_a(x)` and out-neighborhoods `Out_a(v)`.
- **Explicit witness extraction (`linExtractPath`, `linExtractSteps`)**: output-linear extraction
  (`linExtractSteps ≤ |π| + 1`) producing a valid path whose trace lies in `L_G(A)`.
- **Theorem 3.1 (`thm:lin-correct`, `linIndexBuild_correct`)**: exact soundness and completeness
  `M_A[u, v] = true ↔ (u, v) ∈ nonterminalRel G g A` for every TALNF grammar `g`.
- **Theorem 3.2 (`thm:lin-subcubic`, `linIndexBuild_bounds`, `linIndexBuild_sparse_bound`)**:
  `O(|P| · m · n)` preprocessing time (`≤ 2 · |P| · m · n` whenever `m, n ≥ 1`),
  `|N| · n^2` matrix/witness space, `O(1)` query time, and subcubic
  `≤ 2 · (c + 1) · |P| · n^2` preprocessing on sparse graphs (`m ≤ c · n`).
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### Witness records and `LinIndex` structure (`main.tex:345-427`) -/

/-- Terminal-anchored witness record stored by Algorithm 3
(`LinIndex-Build`, `main.tex:396-421`). -/
inductive LinWitness (N T V : Type*) : Type _
  /-- Base terminal witness `⟨term, (u, v)⟩` for `A → a` and `u -a-> v`. -/
  | term (u v : V)
  /-- Base empty-path witness `⟨eps⟩` for `S → ε` at `(u, u)`. -/
  | eps
  /-- Left-anchored witness `⟨linL, a, (u, x), B⟩` for `A → a B`, `u -a-> x`, `(x, v) ∈ R_B`. -/
  | linL (a : T) (u x : V) (B : N)
  /-- Right-anchored witness `⟨linR, B, a, (v, w)⟩` for `A → B a`, `(u, v) ∈ R_B`, `v -a-> w`. -/
  | linR (B : N) (a : T) (v w : V)
  deriving DecidableEq

/-- The `LinIndex` data structure (`main.tex:345-348`): Boolean reachability matrices `M_A`,
terminal-anchored witness pointers `W`, and discovery timestamps guaranteeing witness acyclicity. -/
@[ext]
structure LinIndex (N T V : Type*) : Type _ where
  /-- Reachability bit matrix `M_A[u, v]`. -/
  matrix : N → V → V → Bool
  /-- First-discovery witness pointer `W[A, u, v]`. -/
  witness : N → V → V → Option (LinWitness N T V)
  /-- Discovery timestamp guaranteeing strict acyclicity of witness references. -/
  timestamp : N → V → V → Option ℕ

namespace LinIndex

/-- `O(1)` reachability query: returns `M_S[s, t]`. -/
def query {N T V : Type*} (idx : LinIndex N T V) (S : N) (s t : V) : Bool :=
  idx.matrix S s t

/-- Elementary query step count for `LinIndex.query` (`O(1)`). -/
@[expose] def querySteps : ℕ := 1

/-- Number of Boolean matrix cells stored by `LinIndex`: `|N| · n^2`. -/
@[expose] def matrixSpace {N T V : Type*} [Fintype N] [Fintype V] (_ : LinIndex N T V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

/-- Number of witness slots stored by `LinIndex`: `|N| · n^2`. -/
@[expose] def witnessSpace {N T V : Type*} [Fintype N] [Fintype V] (_ : LinIndex N T V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

/-- Number `T` of true entries across all reachability matrices `M_A`. -/
noncomputable def trueCount {N T V : Type*} [Fintype N] [Fintype V] (idx : LinIndex N T V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : N × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).card

theorem query_eq_matrix {N T V : Type*} (idx : LinIndex N T V) (S : N) (s t : V) :
    idx.query S s t = idx.matrix S s t := by rfl

theorem trueCount_eq {N T V : Type*} [Fintype N] [Fintype V] (idx : LinIndex N T V) :
    idx.trueCount =
      (Finset.univ.filter fun p : N × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).card := by
  classical
  unfold trueCount
  congr 1

theorem trueCount_le {N T V : Type*} [Fintype N] [Fintype V] (idx : LinIndex N T V) :
    idx.trueCount ≤ Fintype.card N * (Fintype.card V) ^ 2 := by
  classical
  unfold trueCount
  have h1 := Finset.card_filter_le (Finset.univ : Finset (N × V × V))
    (fun p ↦ idx.matrix p.1 p.2.1 p.2.2 = true)
  simpa [Fintype.card_prod, sq, mul_assoc] using h1

end LinIndex

/-! ### Executable Algorithm 3: `LinIndex-Build` (`main.tex:385-428`) -/

private structure LinWorkState (N T V : Type*) : Type _ where
  matrix : N → V → V → Bool
  witness : N → V → V → Option (LinWitness N T V)
  timestamp : N → V → V → Option ℕ
  queue : List (N × V × V)
  dequeued : Finset (N × V × V)
  nextTime : ℕ
  steps : ℕ

private def LinWorkState.toIndex {N T V : Type*} (st : LinWorkState N T V) : LinIndex N T V where
  matrix := st.matrix
  witness := st.witness
  timestamp := st.timestamp

private def LinWorkState.empty (N T V : Type*) : LinWorkState N T V where
  matrix := fun _ _ _ ↦ false
  witness := fun _ _ _ ↦ none
  timestamp := fun _ _ _ ↦ none
  queue := []
  dequeued := ∅
  nextTime := 0
  steps := 0

private def linTryInsert {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (A : N) (u v : V) (w : LinWitness N T V) : LinWorkState N T V :=
  if st.matrix A u v then
    { st with steps := st.steps + 1 }
  else
    { matrix := fun X x y ↦ if X = A ∧ x = u ∧ y = v then true else st.matrix X x y
      witness := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some w else st.witness X x y
      timestamp := fun X x y ↦
        if X = A ∧ x = u ∧ y = v then some st.nextTime else st.timestamp X x y
      queue := st.queue ++ [(A, u, v)]
      dequeued := st.dequeued
      nextTime := st.nextTime + 1
      steps := st.steps + 1 }

private def linFoldInsert {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (cands : List (N × V × V × LinWitness N T V)) :
    LinWorkState N T V :=
  cands.foldl (fun s c ↦ linTryInsert s c.1 c.2.1 c.2.2.1 c.2.2.2) st

private noncomputable def talnfTermRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × T) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.terminal a] => some (r.input, a)
    | _ => none

private noncomputable def talnfLeftRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × T × g.NT) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.terminal a, .nonterminal B] => some (r.input, a, B)
    | _ => none

private noncomputable def talnfRightRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × g.NT × T) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.nonterminal B, .terminal a] => some (r.input, B, a)
    | _ => none

private noncomputable def linInitState {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    LinWorkState g.NT T V :=
  let verts := (Finset.univ : Finset V).toList
  let termCands : List (g.NT × V × V × LinWitness g.NT T V) :=
    (talnfTermRules g).flatMap fun x ↦
      (G.edgesWithLabel x.2).toList.map fun e ↦
        (x.1, e.1, e.2, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
  let st1 := linFoldInsert (LinWorkState.empty g.NT T V) termCands
  let epsCands : List (g.NT × V × V × LinWitness g.NT T V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      verts.map fun u ↦ (g.initial, u, u, LinWitness.eps)
    else []
  linFoldInsert st1 epsCands

private noncomputable def linStep {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (leftRules : List (g.NT × T × g.NT)) (rightRules : List (g.NT × g.NT × T))
    (st : LinWorkState g.NT T V) : LinWorkState g.NT T V :=
  match st.queue with
  | [] => st
  | (B, x, v) :: qrest =>
    let st0 : LinWorkState g.NT T V :=
      { st with queue := qrest, dequeued := insert (B, x, v) st.dequeued, steps := st.steps + 1 }
    let leftCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      leftRules.flatMap fun r ↦
        if B = r.2.2 then
          (G.inNeighbors r.2.1 x).toList.map fun u ↦
            (r.1, u, v, LinWitness.linL r.2.1 u x B)
        else []
    let rightCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      rightRules.flatMap fun r ↦
        if B = r.2.1 then
          (G.outNeighbors r.2.2 v).toList.map fun w ↦
            (r.1, x, w, LinWitness.linR B r.2.2 v w)
        else []
    linFoldInsert (linFoldInsert st0 leftCands) rightCands

private noncomputable def linLoop {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (leftRules : List (g.NT × T × g.NT)) (rightRules : List (g.NT × g.NT × T)) :
    ℕ → LinWorkState g.NT T V → LinWorkState g.NT T V
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else linLoop G leftRules rightRules fuel (linStep G leftRules rightRules st)

/-- Final worklist state of Algorithm 3 (`LinIndex-Build`, `main.tex:385-428`). -/
private noncomputable def linIndexBuildState {V T : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq T] (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : LinWorkState g.NT T V :=
  let fuel := Fintype.card g.NT * (Fintype.card V) ^ 2
  linLoop G (talnfLeftRules g) (talnfRightRules g) fuel (linInitState G g)

/-- Built `LinIndex` produced by Algorithm 3 (`main.tex:385-428`). -/
noncomputable def linIndexBuild {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : LinIndex g.NT T V :=
  (linIndexBuildState G g).toIndex

/-- Total elementary operations executed by Algorithm 3 (`LinIndex-Build`). -/
noncomputable def linIndexBuildSteps {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : ℕ :=
  (linIndexBuildState G g).steps

/-! ### Witness-validity invariant and explicit path extraction -/

/-- Local soundness and timestamp-acyclicity invariant for a `LinIndex`. -/
structure LinIndexValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (idx : LinIndex g.NT T V) : Prop where
  /-- Witness exists iff `M_A[u, v] = true`. -/
  witness_isSome_iff : ∀ A u v, (idx.witness A u v).isSome = true ↔ idx.matrix A u v = true
  /-- Timestamp exists iff `M_A[u, v] = true`. -/
  timestamp_isSome_iff : ∀ A u v, (idx.timestamp A u v).isSome = true ↔ idx.matrix A u v = true
  /-- Every witness matches a valid TALNF production, graph edge, and strictly earlier child. -/
  witness_valid : ∀ A u v w, idx.witness A u v = some w →
    match w with
    | .term u' v' => u' = u ∧ v' = v ∧
        ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
    | .eps => A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
    | .linL a u' x B => u' = u ∧ G.edgeLabel u x = some a ∧
        ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ idx.matrix B x v = true ∧
        ∀ t tB, idx.timestamp A u v = some t → idx.timestamp B x v = some tB → tB < t
    | .linR B a x w' => w' = v ∧ G.edgeLabel x v = some a ∧
        ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧ idx.matrix B u x = true ∧
        ∀ t tB, idx.timestamp A u v = some t → idx.timestamp B u x = some tB → tB < t

private def linExtractAux {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : LinIndex g.NT T V} (hval : LinIndexValid G g idx)
    (t : ℕ) (A : g.NT) (u v : V) (ht : idx.timestamp A u v = some t) :
    { p : LabeledPath G u v × ℕ //
      p.1.trace ∈ nonterminalLanguage g A ∧ p.2 ≤ p.1.length + 1 } := by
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
        refine ⟨(LabeledPath.single he, 1), ?_, by simp [LabeledPath.length_single]⟩
        have hr : ⟨A, [.terminal a]⟩ ∈ g.rules := by
          rcases hvw with ⟨-, -, a', ha', hr'⟩
          rw [he] at ha'; cases ha'; exact hr'
        rw [LabeledPath.trace_single, mem_nonterminalLanguage_iff]
        exact ContextFreeGrammar.Produces.single
          (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | eps =>
      rcases hvw with ⟨rfl, rfl, hr⟩
      refine ⟨(LabeledPath.nil u, 1), ?_, by simp [LabeledPath.length_nil]⟩
      rw [LabeledPath.trace_nil, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | linL a u' x B =>
      rcases hvw with ⟨rfl, he, hr, hB, hts⟩
      have htsB_some : (idx.timestamp B x v).isSome = true :=
        (hval.timestamp_isSome_iff B x v).mpr hB
      cases htB : idx.timestamp B x v with
      | none => exact absurd htB (by simp [htB] at htsB_some)
      | some tB =>
        have htB_lt : tB < t := hts t tB ht htB
        let res := linExtractAux hval tB B x v htB
        refine ⟨(LabeledPath.cons he res.1.1, res.1.2 + 1), ?_, ?_⟩
        · rw [LabeledPath.trace_cons, mem_nonterminalLanguage_iff, List.map_cons]
          have hstep : g.Produces [.nonterminal A] ([.terminal a] ++ [.nonterminal B]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
          exact hstep.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
            ((mem_nonterminalLanguage_iff g B _).mp res.2.1))
        · have hle := res.2.2
          simp only [LabeledPath.length_cons]
          omega
    | linR B a x w' =>
      rcases hvw with ⟨rfl, he, hr, hB, hts⟩
      have htsB_some : (idx.timestamp B u x).isSome = true :=
        (hval.timestamp_isSome_iff B u x).mpr hB
      cases htB : idx.timestamp B u x with
      | none => exact absurd htB (by simp [htB] at htsB_some)
      | some tB =>
        have htB_lt : tB < t := hts t tB ht htB
        let res := linExtractAux hval tB B u x htB
        refine ⟨(res.1.1.snoc he, res.1.2 + 1), ?_, ?_⟩
        · rw [LabeledPath.trace_snoc, mem_nonterminalLanguage_iff, List.map_append]
          have hstep : g.Produces [.nonterminal A] ([.nonterminal B] ++ [.terminal a]) :=
            ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
          exact hstep.trans_derives (ContextFreeGrammar.Derives.append
            ((mem_nonterminalLanguage_iff g B _).mp res.2.1) (.refl _))
        · have hle := res.2.2
          simp only [LabeledPath.length_snoc]
          omega
termination_by t

/-- Extract an explicit accepted witness path `π : u ~> v` from a valid `LinIndex`. -/
def linExtractPath {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : LinIndex g.NT T V} (hval : LinIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) : LabeledPath G u v :=
  let hts := (hval.timestamp_isSome_iff A u v).mpr hm
  (linExtractAux hval ((idx.timestamp A u v).get hts) A u v (Option.some_get hts).symm).1.1

/-- Recursive call count of `linExtractPath`. -/
def linExtractSteps {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : LinIndex g.NT T V} (hval : LinIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) : ℕ :=
  let hts := (hval.timestamp_isSome_iff A u v).mpr hm
  (linExtractAux hval ((idx.timestamp A u v).get hts) A u v (Option.some_get hts).symm).1.2

/-- Soundness of `linExtractPath`: the extracted path has trace in `L_G(A)`. -/
theorem linExtractPath_trace_mem {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : LinIndex g.NT T V} (hval : LinIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) :
    (linExtractPath hval A u v hm).trace ∈ nonterminalLanguage g A := by
  unfold linExtractPath
  exact (linExtractAux hval _ A u v _).2.1

/-- Unconditional output-linear step bound for `linExtractPath`: `steps ≤ |π| + 1`. -/
theorem linExtractSteps_le {V T : Type*} {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {idx : LinIndex g.NT T V} (hval : LinIndexValid G g idx)
    (A : g.NT) (u v : V) (hm : idx.matrix A u v = true) :
    linExtractSteps hval A u v hm ≤ (linExtractPath hval A u v hm).length + 1 := by
  unfold linExtractSteps linExtractPath
  exact (linExtractAux hval _ A u v _).2.2

/-! ### Worklist invariants for Algorithm 3 -/

private structure LinBaseInv {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinWorkState g.NT T V) : Prop where
  valid : LinIndexValid G g st.toIndex
  ts_lt : ∀ A u v t, st.timestamp A u v = some t → t < st.nextTime
  queue_nodup : st.queue.Nodup
  queue_sub : ∀ p ∈ st.queue, st.matrix p.1 p.2.1 p.2.2 = true ∧ p ∉ st.dequeued
  deq_sub : ∀ p ∈ st.dequeued, st.matrix p.1 p.2.1 p.2.2 = true
  true_cov : ∀ A u v, st.matrix A u v = true → (A, u, v) ∈ st.dequeued ∨ (A, u, v) ∈ st.queue

private def LinAnchorClosed {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinWorkState g.NT T V) : Prop :=
  (∀ A a B u x v, ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules →
    G.edgeLabel u x = some a → (B, x, v) ∈ st.dequeued → st.matrix A u v = true) ∧
  (∀ A B a u x v, ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules →
    G.edgeLabel x v = some a → (B, u, x) ∈ st.dequeued → st.matrix A u v = true)

private def LinCandValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinWorkState g.NT T V) (A : g.NT) (u v : V) (w : LinWitness g.NT T V) : Prop :=
  match w with
  | .term u' v' => u' = u ∧ v' = v ∧
      ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
  | .eps => A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
  | .linL a u' x B => u' = u ∧ G.edgeLabel u x = some a ∧
      ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧ st.matrix B x v = true
  | .linR B a x w' => w' = v ∧ G.edgeLabel x v = some a ∧
      ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧ st.matrix B u x = true

private theorem linCandValid_mono {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {st st' : LinWorkState g.NT T V}
    (hm : ∀ A u v, st.matrix A u v = true → st'.matrix A u v = true)
    {A u v w} (h : LinCandValid G g st A u v w) : LinCandValid G g st' A u v w := by
  cases w with
  | term _ _ => exact h
  | eps => exact h
  | linL a u' x B => exact ⟨h.1, h.2.1, h.2.2.1, hm B x v h.2.2.2⟩
  | linR B a x w' => exact ⟨h.1, h.2.1, h.2.2.1, hm B u x h.2.2.2⟩

private theorem linTryInsert_mono {N T V : Type*} [DecidableEq N] [DecidableEq V]
    {st : LinWorkState N T V} {A u v w} {X x y} (hm : st.matrix X x y = true) :
    (linTryInsert st A u v w).matrix X x y = true := by
  unfold linTryInsert
  split_ifs with h1
  · exact hm
  · dsimp only
    split_ifs
    · rfl
    · exact hm

private theorem linTryInsert_self {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (A : N) (u v : V) (w : LinWitness N T V) :
    (linTryInsert st A u v w).matrix A u v = true := by
  unfold linTryInsert
  split_ifs with h
  · exact h
  · simp

private theorem linTryInsert_preserves_base {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinWorkState g.NT T V} {A : g.NT} {u v : V} {w : LinWitness g.NT T V}
    (hb : LinBaseInv G g st) (hw : LinCandValid G g st A u v w) :
    LinBaseInv G g (linTryInsert st A u v w) := by
  unfold linTryInsert
  split_ifs with hm
  · exact ⟨hb.valid, hb.ts_lt, hb.queue_nodup, hb.queue_sub, hb.deq_sub, hb.true_cov⟩
  · have hnotq : (A, u, v) ∉ st.queue := fun hq ↦ by
      have := (hb.queue_sub _ hq).1; rw [this] at hm; simp at hm
    have hnotd : (A, u, v) ∉ st.dequeued := fun hd ↦ by
      have := hb.deq_sub _ hd; rw [this] at hm; simp at hm
    have hval : LinIndexValid G g
        { matrix := fun X x y ↦ if X = A ∧ x = u ∧ y = v then true else st.matrix X x y
          witness := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some w else st.witness X x y
          timestamp := fun X x y ↦
            if X = A ∧ x = u ∧ y = v then some st.nextTime else st.timestamp X x y } := by
      refine ⟨?_, ?_, ?_⟩
      · intro X x y; dsimp only
        by_cases h : X = A ∧ x = u ∧ y = v
        · simp [h]
        · simp only [h, ↓reduceIte]; exact hb.valid.witness_isSome_iff X x y
      · intro X x y; dsimp only
        by_cases h : X = A ∧ x = u ∧ y = v
        · simp [h]
        · simp only [h, ↓reduceIte]; exact hb.valid.timestamp_isSome_iff X x y
      · intro X x y w' hw'; dsimp only at hw'
        split_ifs at hw' with heq
        · rcases heq with ⟨rfl, rfl, rfl⟩
          have hw_eq : w = w' := Option.some.inj hw'
          subst hw_eq
          cases w with
          | term _ _ => exact hw
          | eps => exact hw
          | linL a u' x' B =>
            rcases hw with ⟨rfl, he, hr, hB⟩
            refine ⟨rfl, he, hr, by dsimp only; split_ifs <;> [rfl; exact hB], ?_⟩
            intro t tB ht htB
            dsimp only at ht htB
            simp only [and_self, ↓reduceIte, Option.some.injEq] at ht
            subst ht
            split_ifs at htB with hBeq
            · exfalso
              rcases hBeq with ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hB
              rw [hB] at hm; simp at hm
            · exact hb.ts_lt B x' y tB htB
          | linR B a x' w' =>
            rcases hw with ⟨rfl, he, hr, hB⟩
            refine ⟨rfl, he, hr, by dsimp only; split_ifs <;> [rfl; exact hB], ?_⟩
            intro t tB ht htB
            dsimp only at ht htB
            simp only [and_self, ↓reduceIte, Option.some.injEq] at ht
            subst ht
            split_ifs at htB with hBeq
            · exfalso
              rcases hBeq with ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hB
              rw [hB] at hm; simp at hm
            · exact hb.ts_lt B x x' tB htB
        · have hvw := hb.valid.witness_valid X x y w' hw'
          cases w' with
          | term _ _ => exact hvw
          | eps => exact hvw
          | linL a u' x' B =>
            rcases hvw with ⟨rfl, he, hr, hB, hts⟩
            refine ⟨rfl, he, hr, by dsimp only; split_ifs <;> [rfl; exact hB], ?_⟩
            intro t tB ht htB; dsimp only at ht htB
            simp only [heq, ↓reduceIte] at ht
            split_ifs at htB with hBeq
            · exfalso
              rcases hBeq with ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hB
              change st.matrix A u v = true at hB
              rw [hB] at hm; simp at hm
            · exact hts t tB ht htB
          | linR B a x' w' =>
            rcases hvw with ⟨rfl, he, hr, hB, hts⟩
            refine ⟨rfl, he, hr, by dsimp only; split_ifs <;> [rfl; exact hB], ?_⟩
            intro t tB ht htB; dsimp only at ht htB
            simp only [heq, ↓reduceIte] at ht
            split_ifs at htB with hBeq
            · exfalso
              rcases hBeq with ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hB
              change st.matrix A u v = true at hB
              rw [hB] at hm; simp at hm
            · exact hts t tB ht htB
    refine ⟨hval, ?_, ?_, ?_, ?_, ?_⟩
    · intro X x y t ht; dsimp only at ht ⊢
      split_ifs at ht with heq
      · cases ht; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hb.ts_lt X x y t ht)
    · rw [List.nodup_append]
      exact ⟨hb.queue_nodup, List.nodup_singleton _, fun p hp q hq heq ↦ by
        rw [List.mem_singleton.mp hq] at heq; subst heq; exact hnotq hp⟩
    · intro p hp; dsimp only at hp ⊢
      rcases List.mem_append.mp hp with hq | hs
      · obtain ⟨hm', hd'⟩ := hb.queue_sub p hq
        exact ⟨by split_ifs <;> [rfl; exact hm'], hd'⟩
      · rw [List.mem_singleton.mp hs]; simp [hnotd]
    · intro p hp; dsimp only at hp ⊢
      split_ifs <;> [rfl; exact hb.deq_sub p hp]
    · intro X x y hX; dsimp only at hX ⊢
      split_ifs at hX with heq
      · rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inr (by simp)
      · rcases hb.true_cov X x y hX with hd | hq
        · exact Or.inl hd
        · exact Or.inr (List.mem_append_left _ hq)

private theorem linTryInsert_preserves {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinWorkState g.NT T V} {A : g.NT} {u v : V} {w : LinWitness g.NT T V}
    (hb : LinBaseInv G g st) (hc : LinAnchorClosed G g st) (hw : LinCandValid G g st A u v w) :
    LinBaseInv G g (linTryInsert st A u v w) ∧ LinAnchorClosed G g (linTryInsert st A u v w) := by
  refine ⟨linTryInsert_preserves_base hb hw, ?_⟩
  have hdeq : (linTryInsert st A u v w).dequeued = st.dequeued := by
    unfold linTryInsert; split_ifs <;> rfl
  rw [LinAnchorClosed, hdeq]
  exact ⟨fun X a B x y z hr he hd ↦ linTryInsert_mono (hc.1 X a B x y z hr he hd),
         fun X B a x y z hr he hd ↦ linTryInsert_mono (hc.2 X B a x y z hr he hd)⟩

private theorem linFoldInsert_mono {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (cands : List (N × V × V × LinWitness N T V)) {X x y}
    (hm : st.matrix X x y = true) : (linFoldInsert st cands).matrix X x y = true := by
  induction cands generalizing st with
  | nil => exact hm
  | cons c rest ih => exact ih _ (linTryInsert_mono hm)

private theorem linFoldInsert_mem {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (cands : List (N × V × V × LinWitness N T V))
    {A u v w} (hmem : (A, u, v, w) ∈ cands) :
    (linFoldInsert st cands).matrix A u v = true := by
  induction cands generalizing st with
  | nil => cases hmem
  | cons c rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact linFoldInsert_mono _ rest (linTryInsert_self st A u v w)
    · exact ih _ hrest

private theorem linFoldInsert_dequeued {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (cands : List (N × V × V × LinWitness N T V)) :
    (linFoldInsert st cands).dequeued = st.dequeued := by
  induction cands generalizing st with
  | nil => rfl
  | cons c rest ih =>
    rw [linFoldInsert, List.foldl_cons, ← linFoldInsert, ih]
    unfold linTryInsert; split_ifs <;> rfl

private theorem linFoldInsert_steps {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinWorkState N T V) (cands : List (N × V × V × LinWitness N T V)) :
    (linFoldInsert st cands).steps = st.steps + cands.length := by
  induction cands generalizing st with
  | nil => simp [linFoldInsert]
  | cons c rest ih =>
    rw [linFoldInsert, List.foldl_cons, ← linFoldInsert, ih]
    have h1 : (linTryInsert st c.1 c.2.1 c.2.2.1 c.2.2.2).steps = st.steps + 1 := by
      unfold linTryInsert; split_ifs <;> rfl
    rw [h1, List.length_cons]; omega

private theorem linFoldInsert_preserves_base {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinWorkState g.NT T V} {cands : List (g.NT × V × V × LinWitness g.NT T V)}
    (hb : LinBaseInv G g st)
    (hvalid : ∀ c ∈ cands, LinCandValid G g st c.1 c.2.1 c.2.2.1 c.2.2.2) :
    LinBaseInv G g (linFoldInsert st cands) := by
  induction cands generalizing st with
  | nil => exact hb
  | cons c rest ih =>
    have hb1 := linTryInsert_preserves_base hb (hvalid c List.mem_cons_self)
    exact ih hb1 fun c' hc' ↦
      linCandValid_mono (fun _ _ _ hm ↦ linTryInsert_mono hm)
        (hvalid c' (List.mem_cons_of_mem c hc'))

private theorem linFoldInsert_preserves {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinWorkState g.NT T V} {cands : List (g.NT × V × V × LinWitness g.NT T V)}
    (hb : LinBaseInv G g st) (hc : LinAnchorClosed G g st)
    (hvalid : ∀ c ∈ cands, LinCandValid G g st c.1 c.2.1 c.2.2.1 c.2.2.2) :
    LinBaseInv G g (linFoldInsert st cands) ∧ LinAnchorClosed G g (linFoldInsert st cands) := by
  induction cands generalizing st with
  | nil => exact ⟨hb, hc⟩
  | cons c rest ih =>
    obtain ⟨hb1, hc1⟩ := linTryInsert_preserves hb hc (hvalid c List.mem_cons_self)
    exact ih hb1 hc1 fun c' hc' ↦
      linCandValid_mono (fun _ _ _ hm ↦ linTryInsert_mono hm)
        (hvalid c' (List.mem_cons_of_mem c hc'))

private theorem linInitState_inv {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    LinBaseInv G g (linInitState G g) ∧
    LinAnchorClosed G g (linInitState G g) ∧
    (linInitState G g).dequeued = ∅ ∧
    (∀ A u v a, G.edgeLabel u v = some a → ⟨A, [.terminal a]⟩ ∈ g.rules →
      (linInitState G g).matrix A u v = true) ∧
    (∀ u, ⟨g.initial, []⟩ ∈ g.rules → (linInitState G g).matrix g.initial u u = true) := by
  have hb0 : LinBaseInv G g (LinWorkState.empty g.NT T V) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, List.nodup_nil, ?_, ?_, ?_⟩
    · intro _ _ _; simp [LinWorkState.empty, LinWorkState.toIndex]
    · intro _ _ _; simp [LinWorkState.empty, LinWorkState.toIndex]
    · intro _ _ _ _ hw; cases hw
    · intro _ _ _ _ ht; cases ht
    · intro _ hp; cases hp
    · intro _ hp; exact absurd hp (Finset.notMem_empty _)
    · intro _ _ _ hm; cases hm
  have hc0 : LinAnchorClosed G g (LinWorkState.empty g.NT T V) :=
    ⟨fun _ _ _ _ _ _ _ _ hd ↦ absurd hd (Finset.notMem_empty _),
     fun _ _ _ _ _ _ _ _ hd ↦ absurd hd (Finset.notMem_empty _)⟩
  unfold linInitState; dsimp only
  set termCands : List (g.NT × V × V × LinWitness g.NT T V) :=
    (talnfTermRules g).flatMap fun x ↦
      (G.edgesWithLabel x.2).toList.map fun e ↦
        (x.1, e.1, e.2, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
  set epsCands : List (g.NT × V × V × LinWitness g.NT T V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      (Finset.univ : Finset V).toList.map fun u ↦ (g.initial, u, u, LinWitness.eps)
    else []
  have hterm_val : ∀ c ∈ termCands,
      LinCandValid G g (LinWorkState.empty g.NT T V) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨⟨A, a⟩, hr, hmap⟩
    rcases List.mem_map.mp hmap with ⟨⟨u, v⟩, he, rfl⟩
    have hea : G.edgeLabel u v = some a :=
      (G.mem_edgesWithLabel_iff a (u, v)).mp (Finset.mem_toList.mp he)
    rcases List.mem_filterMap.mp hr with ⟨r, hrmem, hmatch⟩
    have hrg : ⟨A, [.terminal a]⟩ ∈ g.rules := by
      have hrin := Finset.mem_toList.mp hrmem
      rcases r with ⟨inp, out⟩
      match out with
      | [.terminal a'] =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩; exact hrin
      | [] | [.nonterminal _] | _ :: _ :: _ => simp at hmatch
    exact ⟨rfl, rfl, a, hea, hrg⟩
  obtain ⟨hb1, hc1⟩ := linFoldInsert_preserves hb0 hc0 hterm_val
  have heps_val : ∀ c ∈ epsCands,
      LinCandValid G g (linFoldInsert (LinWorkState.empty g.NT T V) termCands)
        c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    dsimp only [epsCands] at hc
    split_ifs at hc with hr
    · rcases List.mem_map.mp hc with ⟨u, -, rfl⟩
      exact ⟨rfl, rfl, hr⟩
    · cases hc
  obtain ⟨hb2, hc2⟩ := linFoldInsert_preserves hb1 hc1 heps_val
  refine ⟨hb2, hc2, ?_, ?_, ?_⟩
  · rw [linFoldInsert_dequeued, linFoldInsert_dequeued]; rfl
  · intro A u v a he hr
    apply linFoldInsert_mono
    apply linFoldInsert_mem (w := LinWitness.term u v)
    refine List.mem_flatMap.mpr ⟨(A, a), ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨⟨A, [.terminal a]⟩, Finset.mem_toList.mpr hr, rfl⟩
    · exact List.mem_map.mpr ⟨(u, v),
        Finset.mem_toList.mpr ((G.mem_edgesWithLabel_iff a (u, v)).mpr he), rfl⟩
  · intro u hr
    apply linFoldInsert_mem (w := LinWitness.eps)
    dsimp only [epsCands]
    simp only [hr, ↓reduceIte]
    exact List.mem_map.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), rfl⟩

private theorem linStep_preserves {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinWorkState g.NT T V} (hb : LinBaseInv G g st) (hc : LinAnchorClosed G g st) :
    let st' := linStep G (talnfLeftRules g) (talnfRightRules g) st
    LinBaseInv G g st' ∧ LinAnchorClosed G g st' ∧
    (∀ A u v, st.matrix A u v = true → st'.matrix A u v = true) ∧
    (st.queue ≠ [] → st'.dequeued.card = st.dequeued.card + 1) := by
  unfold linStep
  cases hq : st.queue with
  | nil => exact ⟨hb, hc, fun _ _ _ h ↦ h, fun h ↦ absurd rfl h⟩
  | cons p qrest =>
    rcases p with ⟨B, x, v⟩; dsimp only
    obtain ⟨hBtrue, hnotd⟩ := hb.queue_sub (B, x, v) (by simp [hq])
    have hnodup_rest : qrest.Nodup ∧ (B, x, v) ∉ qrest := by
      have hn := hb.queue_nodup; rw [hq, List.nodup_cons] at hn; exact ⟨hn.2, hn.1⟩
    set st0 : LinWorkState g.NT T V :=
      { st with queue := qrest, dequeued := insert (B, x, v) st.dequeued, steps := st.steps + 1 }
    have hb0 : LinBaseInv G g st0 := by
      refine ⟨hb.valid, hb.ts_lt, hnodup_rest.1, ?_, ?_, ?_⟩
      · intro q hqm
        obtain ⟨hmq, hnd⟩ := hb.queue_sub q (by rw [hq]; exact List.mem_cons_of_mem _ hqm)
        refine ⟨hmq, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hold
        · exact hnodup_rest.2 hqm
        · exact hnd hold
      · intro q hqm
        rcases Finset.mem_insert.mp hqm with rfl | hold
        · exact hBtrue
        · exact hb.deq_sub q hold
      · intro A u w hA
        rcases hb.true_cov A u w hA with hd | hqm
        · exact Or.inl (Finset.mem_insert_of_mem hd)
        · rw [hq, List.mem_cons] at hqm
          rcases hqm with heq | hr
          · exact Or.inl (by rw [heq]; exact Finset.mem_insert_self _ _)
          · exact Or.inr hr
    set leftCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      (talnfLeftRules g).flatMap fun r ↦
        if B = r.2.2 then
          (G.inNeighbors r.2.1 x).toList.map fun u ↦ (r.1, u, v, LinWitness.linL r.2.1 u x B)
        else []
    set rightCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      (talnfRightRules g).flatMap fun r ↦
        if B = r.2.1 then
          (G.outNeighbors r.2.2 v).toList.map fun w ↦ (r.1, x, w, LinWitness.linR B r.2.2 v w)
        else []
    have hleft_val : ∀ c ∈ leftCands, LinCandValid G g st0 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hcm
      rcases List.mem_flatMap.mp hcm with ⟨⟨A, a, B'⟩, hr, hif⟩
      split_ifs at hif with hBB
      · subst hBB
        rcases List.mem_map.mp hif with ⟨u, hu, rfl⟩
        have he : G.edgeLabel u x = some a :=
          (G.mem_inNeighbors_iff a x u).mp (Finset.mem_toList.mp hu)
        rcases List.mem_filterMap.mp hr with ⟨r, hrmem, hmatch⟩
        have hrg : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules := by
          have hrin := Finset.mem_toList.mp hrmem
          rcases r with ⟨inp, out⟩
          match out with
          | [.terminal a', .nonterminal B''] =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            rcases hmatch with ⟨rfl, rfl, rfl⟩; exact hrin
          | [] | [_] | [.nonterminal _, _] | [.terminal _, .terminal _] | _ :: _ :: _ :: _ =>
            simp at hmatch
        exact ⟨rfl, he, hrg, hBtrue⟩
      · cases hif
    have hright_val : ∀ c ∈ rightCands, LinCandValid G g st0 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hcm
      rcases List.mem_flatMap.mp hcm with ⟨⟨A, B', a⟩, hr, hif⟩
      split_ifs at hif with hBB
      · subst hBB
        rcases List.mem_map.mp hif with ⟨w, hw, rfl⟩
        have he : G.edgeLabel v w = some a :=
          (G.mem_outNeighbors_iff a v w).mp (Finset.mem_toList.mp hw)
        rcases List.mem_filterMap.mp hr with ⟨r, hrmem, hmatch⟩
        have hrg : ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules := by
          have hrin := Finset.mem_toList.mp hrmem
          rcases r with ⟨inp, out⟩
          match out with
          | [.nonterminal B'', .terminal a'] =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            rcases hmatch with ⟨rfl, rfl, rfl⟩; exact hrin
          | [] | [_] | [.terminal _, _] | [.nonterminal _, .nonterminal _] | _ :: _ :: _ :: _ =>
            simp at hmatch
        exact ⟨rfl, he, hrg, hBtrue⟩
      · cases hif
    have hb1 : LinBaseInv G g (linFoldInsert st0 leftCands) :=
      linFoldInsert_preserves_base hb0 hleft_val
    have hb2 : LinBaseInv G g (linFoldInsert (linFoldInsert st0 leftCands) rightCands) :=
      linFoldInsert_preserves_base hb1 fun c hc' ↦
        linCandValid_mono (fun _ _ _ hm ↦ linFoldInsert_mono st0 leftCands hm) (hright_val c hc')
    have hc2 : LinAnchorClosed G g (linFoldInsert (linFoldInsert st0 leftCands) rightCands) := by
      have hdeq : (linFoldInsert (linFoldInsert st0 leftCands) rightCands).dequeued =
          insert (B, x, v) st.dequeued := by
        rw [linFoldInsert_dequeued, linFoldInsert_dequeued]
      rw [LinAnchorClosed, hdeq]
      constructor
      · intro A a B' u x' v' hr he hd
        rcases Finset.mem_insert.mp hd with heq | hold
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          apply linFoldInsert_mono
          apply linFoldInsert_mem (w := LinWitness.linL a u x' B')
          refine List.mem_flatMap.mpr ⟨(A, a, B'), ?_, ?_⟩
          · exact List.mem_filterMap.mpr
              ⟨⟨A, [.terminal a, .nonterminal B']⟩, Finset.mem_toList.mpr hr, rfl⟩
          · simp only [↓reduceIte]
            exact List.mem_map.mpr ⟨u,
              Finset.mem_toList.mpr ((G.mem_inNeighbors_iff a x' u).mpr he), rfl⟩
        · exact linFoldInsert_mono _ rightCands
            (linFoldInsert_mono st0 leftCands (hc.1 A a B' u x' v' hr he hold))
      · intro A B' a u x' v' hr he hd
        rcases Finset.mem_insert.mp hd with heq | hold
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          apply linFoldInsert_mem (w := LinWitness.linR B' a x' v')
          refine List.mem_flatMap.mpr ⟨(A, B', a), ?_, ?_⟩
          · exact List.mem_filterMap.mpr
              ⟨⟨A, [.nonterminal B', .terminal a]⟩, Finset.mem_toList.mpr hr, rfl⟩
          · simp only [↓reduceIte]
            exact List.mem_map.mpr ⟨v',
              Finset.mem_toList.mpr ((G.mem_outNeighbors_iff a x' v').mpr he), rfl⟩
        · exact linFoldInsert_mono _ rightCands
            (linFoldInsert_mono st0 leftCands (hc.2 A B' a u x' v' hr he hold))
    refine ⟨hb2, hc2, ?_, ?_⟩
    · intro A u w hm
      exact linFoldInsert_mono _ rightCands (linFoldInsert_mono st0 leftCands hm)
    · intro _
      rw [linFoldInsert_dequeued, linFoldInsert_dequeued]
      exact Finset.card_insert_of_notMem hnotd

private theorem linLoop_preserves {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT] :
    ∀ (fuel : ℕ) (st : LinWorkState g.NT T V),
      LinBaseInv G g st → LinAnchorClosed G g st →
      Fintype.card g.NT * (Fintype.card V) ^ 2 ≤ st.dequeued.card + fuel →
      let st' := linLoop G (talnfLeftRules g) (talnfRightRules g) fuel st
      LinBaseInv G g st' ∧ LinAnchorClosed G g st' ∧ st'.queue = [] ∧
      (∀ A u v, st.matrix A u v = true → st'.matrix A u v = true)
  | 0, st, hb, hc, hfuel => by
    have hcard_le : st.dequeued.card ≤ Fintype.card g.NT * (Fintype.card V) ^ 2 := by
      have h1 : st.dequeued.card ≤ (Finset.univ : Finset (g.NT × V × V)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simpa [Fintype.card_prod, sq, mul_assoc] using h1
    have hq_nil : st.queue = [] := by
      cases hq : st.queue with
      | nil => rfl
      | cons p rest =>
        exfalso
        have hnotd := (hb.queue_sub p (by simp [hq])).2
        have hlt : st.dequeued.card < (Finset.univ : Finset (g.NT × V × V)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h ↦ hnotd (h ▸ Finset.mem_univ p)⟩)
        simp only [Finset.card_univ, Fintype.card_prod] at hlt
        have : Fintype.card g.NT * (Fintype.card V * Fintype.card V) =
            Fintype.card g.NT * (Fintype.card V) ^ 2 := by ring
        omega
    exact ⟨hb, hc, hq_nil, fun _ _ _ h ↦ h⟩
  | fuel + 1, st, hb, hc, hfuel => by
    unfold linLoop
    split_ifs with hemp
    · exact ⟨hb, hc, List.isEmpty_iff.mp hemp, fun _ _ _ h ↦ h⟩
    · have hne : st.queue ≠ [] := fun h ↦ hemp (List.isEmpty_iff.mpr h)
      obtain ⟨hb1, hc1, hm1, hcard1⟩ := linStep_preserves hb hc
      have hfuel1 : Fintype.card g.NT * (Fintype.card V) ^ 2 ≤
          (linStep G (talnfLeftRules g) (talnfRightRules g) st).dequeued.card + fuel := by
        have := hcard1 hne; omega
      obtain ⟨hbf, hcf, hqf, hmf⟩ := linLoop_preserves fuel _ hb1 hc1 hfuel1
      exact ⟨hbf, hcf, hqf, fun A u v hm ↦ hmf A u v (hm1 A u v hm)⟩

/-- `linIndexBuild` produces a valid, witness-coherent, timestamp-acyclic `LinIndex`. -/
theorem linIndexBuild_valid {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    LinIndexValid G g (linIndexBuild G g) := by
  obtain ⟨hb0, hc0, -, -, -⟩ := linInitState_inv G g
  exact (linLoop_preserves (Fintype.card g.NT * (Fintype.card V) ^ 2)
    (linInitState G g) hb0 hc0 (by omega)).1.valid

/-! ### Theorem 3.1: Correctness of `LinIndex` (`thm:lin-correct`, `main.tex:430-439`) -/

private theorem not_derivesIn_zero_nt_term {T : Type*} {g : ContextFreeGrammar T}
    (A : g.NT) (w : List T) (h : DerivesIn g 0 [.nonterminal A] (w.map .terminal)) : False := by
  generalize hs : [Symbol.nonterminal A] = s at h
  generalize ht : w.map Symbol.terminal = t at h
  cases h
  rw [← hs] at ht
  cases w <;> simp at ht

private theorem derivesIn_succ_elim_lin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    {u v : List (Symbol T g.NT)} (h : DerivesIn g (m + 1) u v) :
    ∃ mid, g.Produces u mid ∧ DerivesIn g m mid v := by
  cases h with
  | head hp hr => exact ⟨_, hp, hr⟩

/-- **Theorem 3.1 (`thm:lin-correct`, `main.tex:430-439`)**: For any TALNF grammar `g` and
labeled directed graph `G`, Algorithm 3 computes the exact nonterminal relations:
`M_A[u, v] = true ↔ (u, v) ∈ nonterminalRel G g A` for all `A ∈ N` and `u, v ∈ V`. -/
theorem linIndexBuild_correct {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (htal : IsTALNF g)
    (A : g.NT) (u v : V) :
    (linIndexBuild G g).matrix A u v = true ↔ (u, v) ∈ nonterminalRel G g A := by
  rw [mem_nonterminalRel_iff]
  constructor
  · intro hm
    have hval := linIndexBuild_valid G g
    exact ⟨linExtractPath hval A u v hm, linExtractPath_trace_mem hval A u v hm⟩
  · rintro ⟨π, hπ⟩
    obtain ⟨hb0, hc0, -, hterm0, heps0⟩ := linInitState_inv G g
    obtain ⟨hbf, hcf, hqf, hmf⟩ := linLoop_preserves
      (Fintype.card g.NT * (Fintype.card V) ^ 2) (linInitState G g) hb0 hc0 (by omega)
    have hmem_deq : ∀ X x y, (linIndexBuildState G g).matrix X x y = true →
        (X, x, y) ∈ (linIndexBuildState G g).dequeued := by
      intro X x y hm
      rcases hbf.true_cov X x y hm with hd | hq
      · exact hd
      · rw [hqf] at hq; cases hq
    obtain ⟨k, hk⟩ := DerivesIn.of_derives ((mem_nonterminalLanguage_iff g A π.trace).mp hπ)
    have hcompl : ∀ k, ∀ (A : g.NT) (u v : V) (π : LabeledPath G u v),
        DerivesIn g k [.nonterminal A] (π.trace.map .terminal) →
        (linIndexBuildState G g).matrix A u v = true := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro A u v π hder
        cases k with
        | zero => exact absurd hder (not_derivesIn_zero_nt_term A π.trace)
        | succ k' =>
          obtain ⟨mid, hp, hrest⟩ := derivesIn_succ_elim_lin hder
          obtain ⟨r, hr, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
          subst hin hout
          rcases htal.rule hr with ⟨a, ho⟩ | ⟨a, B, ho⟩ | ⟨B, a, ho⟩ | ⟨hinit, ho⟩
          · rw [ho] at hrest
            have hmap :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hrest.to_derives
            have htr : π.trace = [a] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
            have he := π.edgeLabel_of_trace_singleton htr
            have hr' : ⟨r.input, [.terminal a]⟩ ∈ g.rules := by
              rcases r with ⟨inp, out⟩; dsimp only at ho; subst ho; exact hr
            exact hmf r.input u v (hterm0 r.input u v a he hr')
          · rw [ho] at hrest
            have hrest' : DerivesIn g k' ([.terminal a] ++ [.nonterminal B])
                (π.trace.map .terminal) := hrest
            obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
            obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
            have hw₁ : w₁ = [a] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h)
                ((ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx.to_derives)
            rw [hw₁, List.singleton_append] at htr
            obtain ⟨m, he, π₂, htr₂, -⟩ := π.split_head_of_trace_cons htr
            have hB := ih k₂ (by omega) B m v π₂ (htr₂.symm ▸ hy)
            have hr' : ⟨r.input, [.terminal a, .nonterminal B]⟩ ∈ g.rules := by
              rcases r with ⟨inp, out⟩; dsimp only at ho; subst ho; exact hr
            exact hcf.1 r.input a B u m v hr' he (hmem_deq B m v hB)
          · rw [ho] at hrest
            have hrest' : DerivesIn g k' ([.nonterminal B] ++ [.terminal a])
                (π.trace.map .terminal) := hrest
            obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hxy⟩ := DerivesIn.append_split hrest'
            obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
            have hw₂ : w₂ = [a] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h)
                ((ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hy.to_derives)
            rw [hw₂] at htr
            obtain ⟨m, ⟨π₁, htr₁, -⟩, he⟩ := π.split_last_of_trace_concat htr
            have hB := ih k₁ (by omega) B u m π₁ (htr₁.symm ▸ hx)
            have hr' : ⟨r.input, [.nonterminal B, .terminal a]⟩ ∈ g.rules := by
              rcases r with ⟨inp, out⟩; dsimp only at ho; subst ho; exact hr
            exact hcf.2 r.input B a u m v hr' he (hmem_deq B u m hB)
          · rw [ho] at hrest
            have hmap :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
            have htr : π.trace = [] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
            obtain rfl := π.eq_of_trace_nil htr
            have hr' : ⟨g.initial, []⟩ ∈ g.rules := by
              rcases r with ⟨inp, out⟩; dsimp only at hinit ho; subst hinit ho; exact hr
            rw [hinit]
            exact hmf g.initial u u (heps0 u hr')
    exact hcompl k A u v π hk

/-- Query correctness corollary for `LinIndex`: `query S s t = true ↔ cfrQuery G g s t`. -/
theorem linIndexBuild_query_correct {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (htal : IsTALNF g) (s t : V) :
    (linIndexBuild G g).query g.initial s t = true ↔ cfrQuery G g s t := by
  rw [LinIndex.query_eq_matrix, linIndexBuild_correct G g htal g.initial s t,
    cfrQuery_iff_mem_nonterminalRel]

/-! ### Theorem 3.2: `O(|P| · m · n)` and sparse `O(|P| · n^2)` bounds (`main.tex:441-467`) -/

private noncomputable def linStepWork {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (p : g.NT × V × V) : ℕ :=
  ((talnfLeftRules g).map fun r ↦ if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0).sum +
  ((talnfRightRules g).map fun r ↦ if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0).sum

private noncomputable def linBudget {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : LinWorkState g.NT T V) : ℕ :=
  ∑ p ∈ st.dequeued, linStepWork G g p

private theorem linTryInsert_trueCount_le {N T V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] [DecidableEq V] (st : LinWorkState N T V)
    (A : N) (u v : V) (w : LinWitness N T V) :
    (linTryInsert st A u v w).toIndex.trueCount ≤ st.toIndex.trueCount + 1 := by
  classical
  unfold linTryInsert LinIndex.trueCount LinWorkState.toIndex
  split_ifs with hm
  · dsimp only; omega
  · dsimp only
    have hsub : (Finset.univ.filter fun p : N × V × V ↦
        (if p.1 = A ∧ p.2.1 = u ∧ p.2.2 = v then true else st.matrix p.1 p.2.1 p.2.2) = true) ⊆
        insert (A, u, v) (Finset.univ.filter fun p : N × V × V ↦
          st.matrix p.1 p.2.1 p.2.2 = true) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_insert, Finset.mem_filter]
      split_ifs at hp' with heq
      · rcases p with ⟨X, x, y⟩; rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
      · exact Or.inr ⟨Finset.mem_univ _, hp'⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private theorem linFoldInsert_trueCount_le {N T V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] [DecidableEq V] (st : LinWorkState N T V)
    (cands : List (N × V × V × LinWitness N T V)) :
    (linFoldInsert st cands).toIndex.trueCount ≤ st.toIndex.trueCount + cands.length := by
  induction cands generalizing st with
  | nil => simp [linFoldInsert]
  | cons c rest ih =>
    rw [linFoldInsert, List.foldl_cons, ← linFoldInsert]
    have h1 := ih (linTryInsert st c.1 c.2.1 c.2.2.1 c.2.2.2)
    have h2 := linTryInsert_trueCount_le st c.1 c.2.1 c.2.2.1 c.2.2.2
    simp only [List.length_cons]
    omega

private theorem linStep_accounting {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT]
    {initSteps : ℕ} {st : LinWorkState g.NT T V}
    (hb : LinBaseInv G g st)
    (hsteps : st.steps ≤ initSteps + st.dequeued.card + linBudget G g st)
    (htrue : st.toIndex.trueCount ≤ initSteps + linBudget G g st) :
    let st' := linStep G (talnfLeftRules g) (talnfRightRules g) st
    st'.steps ≤ initSteps + st'.dequeued.card + linBudget G g st' ∧
    st'.toIndex.trueCount ≤ initSteps + linBudget G g st' := by
  unfold linStep
  cases hq : st.queue with
  | nil => exact ⟨hsteps, htrue⟩
  | cons p qrest =>
    rcases p with ⟨B, x, v⟩; dsimp only
    have hnotd : (B, x, v) ∉ st.dequeued := (hb.queue_sub _ (by simp [hq])).2
    set st0 : LinWorkState g.NT T V :=
      { st with queue := qrest, dequeued := insert (B, x, v) st.dequeued, steps := st.steps + 1 }
    set leftCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      (talnfLeftRules g).flatMap fun r ↦
        if B = r.2.2 then
          (G.inNeighbors r.2.1 x).toList.map fun u ↦ (r.1, u, v, LinWitness.linL r.2.1 u x B)
        else []
    set rightCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      (talnfRightRules g).flatMap fun r ↦
        if B = r.2.1 then
          (G.outNeighbors r.2.2 v).toList.map fun w ↦ (r.1, x, w, LinWitness.linR B r.2.2 v w)
        else []
    have hleft_len : leftCands.length =
        ((talnfLeftRules g).map fun r ↦
          if B = r.2.2 then (G.inNeighbors r.2.1 x).card else 0).sum := by
      simp only [leftCands, List.length_flatMap]; congr 1
      apply List.map_congr_left; rintro ⟨A, a, B'⟩ -
      split_ifs <;> simp
    have hright_len : rightCands.length =
        ((talnfRightRules g).map fun r ↦
          if B = r.2.1 then (G.outNeighbors r.2.2 v).card else 0).sum := by
      simp only [rightCands, List.length_flatMap]; congr 1
      apply List.map_congr_left; rintro ⟨A, B', a⟩ -
      split_ifs <;> simp
    have hbud : linBudget G g (linFoldInsert (linFoldInsert st0 leftCands) rightCands) =
        linBudget G g st + leftCands.length + rightCands.length := by
      have hdeq : (linFoldInsert (linFoldInsert st0 leftCands) rightCands).dequeued =
          insert (B, x, v) st.dequeued := by
        rw [linFoldInsert_dequeued, linFoldInsert_dequeued]
      calc linBudget G g (linFoldInsert (linFoldInsert st0 leftCands) rightCands)
          = ∑ q ∈ insert (B, x, v) st.dequeued, linStepWork G g q := by
              unfold linBudget; rw [hdeq]
        _ = linStepWork G g (B, x, v) + linBudget G g st := Finset.sum_insert hnotd
        _ = linBudget G g st + leftCands.length + rightCands.length := by
              dsimp only [linStepWork]; rw [hleft_len, hright_len]; omega
    have hst_steps : (linFoldInsert (linFoldInsert st0 leftCands) rightCands).steps =
        st.steps + 1 + leftCands.length + rightCands.length := by
      rw [linFoldInsert_steps, linFoldInsert_steps]
    have hst_deq : (linFoldInsert (linFoldInsert st0 leftCands) rightCands).dequeued.card =
        st.dequeued.card + 1 := by
      rw [linFoldInsert_dequeued, linFoldInsert_dequeued]
      exact Finset.card_insert_of_notMem hnotd
    have hst_true :
        (linFoldInsert (linFoldInsert st0 leftCands) rightCands).toIndex.trueCount ≤
          st.toIndex.trueCount + leftCands.length + rightCands.length := by
      have h1 := linFoldInsert_trueCount_le (linFoldInsert st0 leftCands) rightCands
      have h2 := linFoldInsert_trueCount_le st0 leftCands
      have h3 : st0.toIndex.trueCount = st.toIndex.trueCount := rfl
      omega
    omega

private theorem linLoop_accounting {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT]
    {initSteps : ℕ} :
    ∀ (fuel : ℕ) (st : LinWorkState g.NT T V),
      LinBaseInv G g st → LinAnchorClosed G g st →
      st.steps ≤ initSteps + st.dequeued.card + linBudget G g st →
      st.toIndex.trueCount ≤ initSteps + linBudget G g st →
      let st' := linLoop G (talnfLeftRules g) (talnfRightRules g) fuel st
      st'.steps ≤ initSteps + st'.dequeued.card + linBudget G g st' ∧
      st'.toIndex.trueCount ≤ initSteps + linBudget G g st'
  | 0, _, _, _, hs, ht => ⟨hs, ht⟩
  | fuel + 1, st, hb, hc, hs, ht => by
    unfold linLoop
    split_ifs with hemp
    · exact ⟨hs, ht⟩
    · obtain ⟨hb1, hc1, -⟩ := linStep_preserves hb hc
      obtain ⟨hs1, ht1⟩ := linStep_accounting hb hs ht
      exact linLoop_accounting fuel _ hb1 hc1 hs1 ht1

private theorem talnfRules_count_le {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] :
    (talnfTermRules g).length + (talnfLeftRules g).length + (talnfRightRules g).length +
      (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) ≤ numProductions g := by
  have hlist : ∀ (l : List (ContextFreeRule T g.NT)),
      (l.filterMap fun r ↦ match r.output with
        | [.terminal a] => some (r.input, a) | _ => none).length
      + (l.filterMap fun r ↦ match r.output with
        | [.terminal a, .nonterminal B] => some (r.input, a, B) | _ => none).length
      + (l.filterMap fun r ↦ match r.output with
        | [.nonterminal B, .terminal a] => some (r.input, B, a) | _ => none).length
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
      | [.nonterminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.terminal _, .nonterminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.nonterminal _, .terminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.terminal _, .terminal _] =>
        simp only [List.filterMap_cons, List.filter_cons, List.length_cons,
          ContextFreeRule.mk.injEq, List.cons_ne_nil, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega
      | [.nonterminal _, .nonterminal _] =>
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
  exact Nat.le_trans (by unfold talnfTermRules talnfLeftRules talnfRightRules; omega) hbound

private theorem linBudget_le {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [Finite g.NT] [DecidableEq g.NT]
    (st : LinWorkState g.NT T V) :
    linBudget G g st ≤
      ((talnfLeftRules g).length + (talnfRightRules g).length) * G.numEdges * Fintype.card V := by
  have : Fintype g.NT := Fintype.ofFinite g.NT
  unfold linBudget
  have hsub : ∑ p ∈ st.dequeued, linStepWork G g p ≤
      ∑ p : g.NT × V × V, linStepWork G g p :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hL : ∀ l : List (g.NT × T × g.NT),
      (∑ p : g.NT × V × V,
        (l.map fun r ↦ if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0).sum) ≤
        l.length * (G.numEdges * Fintype.card V) := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      rcases r with ⟨A, a, B⟩
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hterm : (∑ p : g.NT × V × V,
          if p.1 = B then (G.inNeighbors a p.2.1).card else 0) ≤
          G.numEdges * Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
          G.sum_card_inNeighbors a]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (G.card_edgesWithLabel_le_numEdges a)
      omega
  have hR : ∀ l : List (g.NT × g.NT × T),
      (∑ p : g.NT × V × V,
        (l.map fun r ↦ if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0).sum) ≤
        l.length * (G.numEdges * Fintype.card V) := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      rcases r with ⟨A, B, a⟩
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hterm : (∑ p : g.NT × V × V,
          if p.1 = B then (G.outNeighbors a p.2.2).card else 0) ≤
          G.numEdges * Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
        rw [Fintype.sum_prod_type]
        simp only [G.sum_card_outNeighbors a, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (G.card_edgesWithLabel_le_numEdges a)
      omega
  have htot : ∑ p : g.NT × V × V, linStepWork G g p ≤
      ((talnfLeftRules g).length + (talnfRightRules g).length) *
        (G.numEdges * Fintype.card V) := by
    unfold linStepWork
    rw [Finset.sum_add_distrib, Nat.add_mul]
    exact Nat.add_le_add (hL (talnfLeftRules g)) (hR (talnfRightRules g))
  have hassoc : ((talnfLeftRules g).length + (talnfRightRules g).length) *
      (G.numEdges * Fintype.card V) =
      ((talnfLeftRules g).length + (talnfRightRules g).length) *
        G.numEdges * Fintype.card V := by ring
  omega

private theorem linIndexBuild_steps_detail {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    linIndexBuildSteps G g ≤
      2 * (talnfTermRules g).length * G.numEdges +
      2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) +
      2 * ((talnfLeftRules g).length + (talnfRightRules g).length) *
        G.numEdges * Fintype.card V := by
  classical
  obtain ⟨hb0, hc0, hdeq0, -, -⟩ := linInitState_inv G g
  have hinit_steps : (linInitState G g).steps ≤
      (talnfTermRules g).length * G.numEdges +
        (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) := by
    unfold linInitState; dsimp only
    rw [linFoldInsert_steps, linFoldInsert_steps]
    have h0 : (LinWorkState.empty g.NT T V).steps = 0 := rfl
    rw [h0, Nat.zero_add]
    have hterm_len :
        ((talnfTermRules g).flatMap fun x ↦
          (G.edgesWithLabel x.2).toList.map fun e ↦
            (x.1, e.1, e.2, LinWitness.term (N := g.NT) (T := T) e.1 e.2)).length ≤
          (talnfTermRules g).length * G.numEdges := by
      rw [List.length_flatMap]
      have hle : ∀ l : List (g.NT × T),
          (l.map fun x ↦ ((G.edgesWithLabel x.2).toList.map
            fun e ↦ (x.1, e.1, e.2, LinWitness.term (N := g.NT) (T := T) e.1 e.2)).length).sum ≤
            l.length * G.numEdges := by
        intro l
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_map, Finset.length_toList,
            List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
          have := G.card_edgesWithLabel_le_numEdges x.2; omega
      exact hle (talnfTermRules g)
    have heps_len :
        (if ⟨g.initial, []⟩ ∈ g.rules then
          (Finset.univ : Finset V).toList.map fun u ↦
            (g.initial, u, u, LinWitness.eps (N := g.NT) (T := T) (V := V))
        else []).length =
          if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0 := by
      split_ifs <;> simp
    rw [heps_len]; omega
  have hinit_true : (linInitState G g).toIndex.trueCount ≤ (linInitState G g).steps := by
    unfold linInitState; dsimp only
    set termCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      (talnfTermRules g).flatMap fun x ↦
        (G.edgesWithLabel x.2).toList.map fun e ↦
          (x.1, e.1, e.2, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
    set epsCands : List (g.NT × V × V × LinWitness g.NT T V) :=
      if ⟨g.initial, []⟩ ∈ g.rules then
        (Finset.univ : Finset V).toList.map fun u ↦ (g.initial, u, u, LinWitness.eps)
      else []
    rw [linFoldInsert_steps, linFoldInsert_steps]
    have h1 := linFoldInsert_trueCount_le
      (linFoldInsert (LinWorkState.empty g.NT T V) termCands) epsCands
    have h2 := linFoldInsert_trueCount_le (LinWorkState.empty g.NT T V) termCands
    have h0 : (LinWorkState.empty g.NT T V).toIndex.trueCount = 0 := by
      simp [LinWorkState.empty, LinWorkState.toIndex, LinIndex.trueCount]
    have hs0 : (LinWorkState.empty g.NT T V).steps = 0 := rfl
    omega
  have hbud0 : linBudget G g (linInitState G g) = 0 := by
    unfold linBudget; rw [hdeq0]; simp
  obtain ⟨hstepsf, htruef⟩ := linLoop_accounting (initSteps := (linInitState G g).steps)
    (Fintype.card g.NT * (Fintype.card V) ^ 2) (linInitState G g) hb0 hc0
    (by omega) (by rw [hbud0]; omega)
  obtain ⟨hbf, -, -, -⟩ := linLoop_preserves (Fintype.card g.NT * (Fintype.card V) ^ 2)
    (linInitState G g) hb0 hc0 (by omega)
  set stf := linIndexBuildState G g
  change stf.steps ≤ (linInitState G g).steps + stf.dequeued.card + linBudget G g stf at hstepsf
  change stf.toIndex.trueCount ≤ (linInitState G g).steps + linBudget G g stf at htruef
  have hdeq_le_true : stf.dequeued.card ≤ stf.toIndex.trueCount := by
    unfold LinIndex.trueCount LinWorkState.toIndex
    refine Finset.card_le_card fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbf.deq_sub p hp⟩
  have hbud_le := linBudget_le G g stf
  change stf.steps ≤ _
  have hrw : 2 * ((talnfTermRules g).length * G.numEdges +
      (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0)) +
      2 * (((talnfLeftRules g).length + (talnfRightRules g).length) *
        G.numEdges * Fintype.card V) =
      2 * (talnfTermRules g).length * G.numEdges +
      2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) +
      2 * ((talnfLeftRules g).length + (talnfRightRules g).length) *
        G.numEdges * Fintype.card V := by ring
  omega

/-- **Theorem 3.2 (`thm:lin-subcubic`, `main.tex:441-467`) — General `O(|P| · m · n)` time &
space bounds**: Algorithm 3 executes in
`≤ 2 · |P| · m · n + 2 · |P| · m + 2 · |P| · n` elementary steps (and `≤ 2 · |P| · m · n`
whenever `m ≥ 1` and `n ≥ 1`), stores `|N| · n^2` matrix cells and `|N| · n^2` witness slots,
and answers queries in `1` step. -/
theorem linIndexBuild_bounds {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    linIndexBuildSteps G g ≤
      2 * numProductions g * G.numEdges * Fintype.card V +
      2 * numProductions g * G.numEdges +
      2 * numProductions g * Fintype.card V ∧
    (linIndexBuild G g).matrixSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    (linIndexBuild G g).witnessSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    (linIndexBuild G g).trueCount ≤ Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    LinIndex.querySteps = 1 := by
  have hd := linIndexBuild_steps_detail G g
  have hcnt := talnfRules_count_le g
  refine ⟨?_, rfl, rfl, (linIndexBuild G g).trueCount_le, rfl⟩
  have h1 : 2 * (talnfTermRules g).length * G.numEdges ≤ 2 * numProductions g * G.numEdges := by
    calc 2 * (talnfTermRules g).length * G.numEdges
        = 2 * ((talnfTermRules g).length * G.numEdges) := by ring
      _ ≤ 2 * (numProductions g * G.numEdges) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
      _ = 2 * numProductions g * G.numEdges := by ring
  have h2 : 2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) ≤
      2 * numProductions g * Fintype.card V := by
    split_ifs with he
    · have hpos : 1 ≤ numProductions g := by
        rw [numProductions_eq_card]; exact Finset.card_pos.mpr ⟨_, he⟩
      calc 2 * Fintype.card V = 2 * 1 * Fintype.card V := by ring
        _ ≤ 2 * numProductions g * Fintype.card V :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpos)
    · simp
  have h3 : 2 * ((talnfLeftRules g).length + (talnfRightRules g).length) *
      G.numEdges * Fintype.card V ≤
      2 * numProductions g * G.numEdges * Fintype.card V := by
    have hle : (talnfLeftRules g).length + (talnfRightRules g).length ≤ numProductions g := by omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle))
  omega

/-- Clean `≤ 2 · |P| · m · n` corollary of Theorem 3.2 whenever `m ≥ 1` and `n ≥ 1`. -/
theorem linIndexBuild_steps_le_mn {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (hm : 1 ≤ G.numEdges) (hn : 1 ≤ Fintype.card V) :
    linIndexBuildSteps G g ≤ 2 * numProductions g * G.numEdges * Fintype.card V := by
  have h := linIndexBuild_steps_detail G g
  have hcnt := talnfRules_count_le g
  set pt := (talnfTermRules g).length
  set pl := (talnfLeftRules g).length
  set pr := (talnfRightRules g).length
  set pe := if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0
  have h1 : 2 * pt * G.numEdges ≤ 2 * (pt * G.numEdges * Fintype.card V) := by
    calc 2 * pt * G.numEdges = 2 * (pt * G.numEdges) := by ring
      _ ≤ 2 * (pt * G.numEdges * Fintype.card V) :=
          Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : 2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) ≤
      2 * (pe * G.numEdges * Fintype.card V) := by
    dsimp only [pe]
    split_ifs
    · calc 2 * Fintype.card V = 2 * (1 * Fintype.card V) := by ring
        _ ≤ 2 * (G.numEdges * Fintype.card V) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm)
        _ = 2 * (1 * G.numEdges * Fintype.card V) := by ring
    · simp
  have h2b : 2 * (pl + pr) * G.numEdges * Fintype.card V =
      2 * ((pl + pr) * G.numEdges * Fintype.card V) := by ring
  have h3 : (pt + pe + (pl + pr)) * G.numEdges * Fintype.card V ≤
      numProductions g * G.numEdges * Fintype.card V :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc linIndexBuildSteps G g
      ≤ 2 * pt * G.numEdges +
        2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) +
        2 * (pl + pr) * G.numEdges * Fintype.card V := h
    _ ≤ 2 * (pt * G.numEdges * Fintype.card V) +
        2 * (pe * G.numEdges * Fintype.card V) +
        2 * ((pl + pr) * G.numEdges * Fintype.card V) := by omega
    _ = 2 * ((pt + pe + (pl + pr)) * G.numEdges * Fintype.card V) := by ring
    _ ≤ 2 * (numProductions g * G.numEdges * Fintype.card V) := Nat.mul_le_mul_left 2 h3
    _ = 2 * numProductions g * G.numEdges * Fintype.card V := by ring

/-- **Theorem 3.2 sparse subcubic corollary (`thm:lin-subcubic`, `main.tex:444,466`)**:
on any sparse graph with `m ≤ c · n` and `n ≥ 1`, Algorithm 3 runs in
`≤ 2 · (c + 1) · |P| · n^2` steps — strictly subcubic (`O(|P| · n^2)`) in `n`. -/
theorem linIndexBuild_sparse_bound {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] {c : ℕ}
    (hsparse : G.numEdges ≤ c * Fintype.card V) (hn : 1 ≤ Fintype.card V) :
    linIndexBuildSteps G g ≤ 2 * (c + 1) * numProductions g * (Fintype.card V) ^ 2 := by
  have h := linIndexBuild_steps_detail G g
  have hcnt := talnfRules_count_le g
  set pt := (talnfTermRules g).length
  set pl := (talnfLeftRules g).length
  set pr := (talnfRightRules g).length
  set pe := if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0
  set n := Fintype.card V
  have hn_sq : n ≤ n ^ 2 := by
    calc n = n * 1 := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hn
      _ = n ^ 2 := by ring
  have h1 : 2 * pt * G.numEdges ≤ 2 * ((c + 1) * pt * n ^ 2) := by
    calc 2 * pt * G.numEdges = 2 * (pt * G.numEdges) := by ring
      _ ≤ 2 * (pt * (c * n)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left pt hsparse)
      _ = 2 * (c * pt * n) := by ring
      _ ≤ 2 * (c * pt * n ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hn_sq)
      _ ≤ 2 * ((c + 1) * pt * n ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ c)))
  have h2 : 2 * (if ⟨g.initial, []⟩ ∈ g.rules then n else 0) ≤ 2 * ((c + 1) * pe * n ^ 2) := by
    dsimp only [pe]
    split_ifs
    · calc 2 * n ≤ 2 * n ^ 2 := Nat.mul_le_mul_left 2 hn_sq
        _ = 2 * (1 * n ^ 2) := by ring
        _ ≤ 2 * ((c + 1) * 1 * n ^ 2) := by
            have : 1 ≤ (c + 1) * 1 := by omega
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ this)
    · simp
  have h3 : 2 * (pl + pr) * G.numEdges * n ≤ 2 * ((c + 1) * (pl + pr) * n ^ 2) := by
    calc 2 * (pl + pr) * G.numEdges * n
        = 2 * ((pl + pr) * G.numEdges * n) := by ring
      _ ≤ 2 * ((pl + pr) * (c * n) * n) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ hsparse))
      _ = 2 * (c * (pl + pr) * n ^ 2) := by ring
      _ ≤ 2 * ((c + 1) * (pl + pr) * n ^ 2) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ c)))
  have h4 : (pt + pe + (pl + pr)) ≤ numProductions g := by omega
  calc linIndexBuildSteps G g
      ≤ 2 * pt * G.numEdges +
        2 * (if ⟨g.initial, []⟩ ∈ g.rules then n else 0) +
        2 * (pl + pr) * G.numEdges * n := h
    _ ≤ 2 * ((c + 1) * pt * n ^ 2) + 2 * ((c + 1) * pe * n ^ 2) +
        2 * ((c + 1) * (pl + pr) * n ^ 2) := by omega
    _ = 2 * (c + 1) * (pt + pe + (pl + pr)) * n ^ 2 := by ring
    _ ≤ 2 * (c + 1) * numProductions g * n ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)

end

end Papers.arxiv_2602_23401

