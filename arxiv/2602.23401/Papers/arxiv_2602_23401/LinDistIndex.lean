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
public import Papers.arxiv_2602_23401.LinIndex

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Distance-Aware Shortest-Path Index for Linear Grammars (`LinDistIndex`, Theorem 5.1)

This module formalizes Section 5 of Alpay & Sarioglu (`arXiv:2602.23401`, `main.tex:573-654`):

- **Definition (`LinDistIndex`, `main.tex:594-597`)**: stores minimum path lengths `D_A[u, v]`
  and shortest-path parent pointers (reusing `LinWitness`).
- **Implicit unweighted dependency graph `H` (`DepEdge`, `IsDist0Source`, `IsDist1Source`,
  `DepReachIn`, `exists_path_len_iff_depReachIn`, `main.tex:607-629`)**: exact correspondence
  between TALNF derivations of length `d` and source-to-`(A, u, v)` walks of distance `d` in `H`.
- **Multi-source BFS (`linDistIndexBuild`, `linDistIndexBuildSteps`, `main.tex:630-649`)**:
  enqueues distance-0 sources (`S → ε`) before distance-1 sources (`A → a`) and relaxes outgoing
  edges in `H` on the fly via `In_a(x)` and `Out_a(v)`.
- **Shortest-witness extraction (`linDistExtractPath`, `linDistExtractSteps`)**: follows parent
  pointers to reconstruct a minimum-length accepted path `π*` (`π*.length = d`,
  `π*.trace ∈ L_G(A)`) in `≤ d + 1` steps (`O(|π*|)`).
- **Theorem 5.1 (`thm:lindist`, `linDistIndexBuild_correct`, `linDistIndexBuild_bounds`,
  `linDistIndexBuild_sparse_bound`)**: exact distance optimality `D_A[u, v] = nonterminalDist`
  and `SP-CFR_H(s, t)` in `O(|P| · m · n)` time (`≤ 2 · (c + 1) · |P| · n^2` for sparse graphs
  `m ≤ c · n`, `n ≥ 1`), `|N| · n^2` space, `O(1)` distance query, and `O(|π*|)` shortest-path
  extraction.
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### `LinDistIndex` structure (`main.tex:594-597`) -/

/-- Distance-aware shortest-path index `LinDistIndex` (`main.tex:594-597`): stores minimum
accepted path lengths `D_A[u, v] ∈ ℕ ∪ {∞}` (`Option ℕ`) and shortest-path parent pointers. -/
@[ext]
structure LinDistIndex (N T V : Type*) : Type _ where
  /-- Minimum accepted path length `D_A[u, v]`, or `none` if unreachable (`∞`). -/
  dist : N → V → V → Option ℕ
  /-- First-discovery shortest-path parent pointer for witness reconstruction. -/
  parent : N → V → V → Option (LinWitness N T V)

namespace LinDistIndex

/-- Distance entry `D_A[u, v]` viewed in `ℕ∞` (`none ↦ ⊤`, `some d ↦ d`). -/
@[expose] def distAsENat {N T V : Type*} (idx : LinDistIndex N T V) (A : N) (u v : V) : ℕ∞ :=
  match idx.dist A u v with
  | some d => (d : ℕ∞)
  | none => ⊤

/-- `O(1)` shortest accepted path distance query `SP-CFR_H(s, t)`. -/
def queryDist {N T V : Type*} (idx : LinDistIndex N T V) (S : N) (s t : V) : ℕ∞ :=
  idx.distAsENat S s t

/-- Elementary query step count for `LinDistIndex.queryDist` (`O(1)`). -/
@[expose] def querySteps : ℕ := 1

/-- Number of distance table entries stored by `LinDistIndex`: `|N| · n^2`. -/
@[expose] def distSpace {N T V : Type*} [Fintype N] [Fintype V] (_ : LinDistIndex N T V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

/-- Number of parent pointer slots stored by `LinDistIndex`: `|N| · n^2`. -/
@[expose] def parentSpace {N T V : Type*} [Fintype N] [Fintype V] (_ : LinDistIndex N T V) : ℕ :=
  Fintype.card N * (Fintype.card V) ^ 2

theorem queryDist_eq_distAsENat {N T V : Type*} (idx : LinDistIndex N T V) (S : N) (s t : V) :
    idx.queryDist S s t = idx.distAsENat S s t := by rfl

end LinDistIndex

/-! ### Implicit unweighted dependency graph `H` (`main.tex:607-629`) -/

/-- Directed unit-weight edge `(B, x, v) → (A, u, v)` or `(B, u, x) → (A, u, v)` in the implicit
dependency graph `H` (`main.tex:608-614`). -/
def DepEdge {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (p q : g.NT × V × V) : Prop :=
  (∃ a : T, ⟨q.1, [.terminal a, .nonterminal p.1]⟩ ∈ g.rules ∧
      G.edgeLabel q.2.1 p.2.1 = some a ∧ q.2.2 = p.2.2) ∨
  (∃ a : T, ⟨q.1, [.nonterminal p.1, .terminal a]⟩ ∈ g.rules ∧
      G.edgeLabel p.2.2 q.2.2 = some a ∧ q.2.1 = p.2.1)

/-- Distance-0 source `(S, u, u)` in `H` when `S → ε ∈ P` (`main.tex:616`). -/
def IsDist0Source {V T : Type*} (g : ContextFreeGrammar T) (p : g.NT × V × V) : Prop :=
  p.1 = g.initial ∧ p.2.1 = p.2.2 ∧ ⟨g.initial, []⟩ ∈ g.rules

/-- Distance-1 source `(A, u, v)` in `H` when `A → a ∈ P` and `u -a-> v` (`main.tex:616`). -/
def IsDist1Source {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (p : g.NT × V × V) : Prop :=
  ∃ a : T, G.edgeLabel p.2.1 p.2.2 = some a ∧ ⟨p.1, [.terminal a]⟩ ∈ g.rules

/-- Reachability at exact distance `d` from a source in the unweighted dependency graph `H`. -/
inductive DepReachIn {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T) :
    ℕ → g.NT × V × V → Prop
  /-- Distance-0 source `(S, u, u)` for `S → ε`. -/
  | zero {p} : IsDist0Source g p → DepReachIn G g 0 p
  /-- Distance-1 source `(A, u, v)` for `A → a` and `u -a-> v`. -/
  | one {p} : IsDist1Source G g p → DepReachIn G g 1 p
  /-- Single unit-weight step along a directed edge `p → q` in `H`. -/
  | step {d p q} : DepReachIn G g d p → DepEdge G g p q → DepReachIn G g (d + 1) q

private theorem eq_of_derivesIn_zero {T : Type*} {g : ContextFreeGrammar T}
    {s t : List (Symbol T g.NT)} (h : DerivesIn g 0 s t) : s = t := by
  cases h; rfl

private theorem derivesIn_talnf_to_depReach {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} (htalnf : IsTALNF g) :
    ∀ (k : ℕ) (A : g.NT) (u v : V) (π : LabeledPath G u v),
      DerivesIn g k [.nonterminal A] (π.trace.map .terminal) →
      DepReachIn G g π.length (A, u, v)
  | 0, A, u, v, π, hk => by
    exfalso
    have heq := eq_of_derivesIn_zero hk
    cases htr : π.trace <;> simp [htr] at heq
  | k + 1, A, u, v, π, hk => by
    cases hk with
    | head hp hrest =>
      obtain ⟨r, hr_mem, hr_in, hr_out⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      subst hr_in hr_out
      rcases htalnf.rule hr_mem with
        ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨B, a, hout⟩ | ⟨hin, hout⟩
      · rw [hout] at hrest
        have hmap :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hrest.to_derives
        have htr : π.trace = [a] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        have he := LabeledPath.edgeLabel_of_trace_singleton π htr
        have hlen : π.length = 1 := by
          have := π.trace_length; rw [htr] at this; simpa using this.symm
        rw [hlen]
        exact .one ⟨a, he, by cases r; dsimp only at hout ⊢; subst hout; exact hr_mem⟩
      · rw [hout] at hrest
        have hrest' : DerivesIn g k ([.terminal a] ++ [.nonterminal B]) (π.trace.map .terminal) :=
          hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        have hs₁_eq : s₁ = [.terminal a] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hs₁.to_derives
        subst hs₁_eq
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hw₁_eq : w₁ = [a] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₁
        subst hw₁_eq
        simp only [List.singleton_append] at htr
        obtain ⟨x, he, π', htr', hlen⟩ := LabeledPath.split_head_of_trace_cons π htr
        have hk₂ : k₂ ≤ k := by omega
        have hB_der : DerivesIn g k₂ [.nonterminal B] (π'.trace.map .terminal) := by
          rw [htr', hw₂]; exact hs₂
        have ih : DepReachIn G g π'.length (B, x, v) := by
          have hsub : k₂ < k + 1 := by omega
          exact derivesIn_talnf_to_depReach htalnf k₂ B x v π' hB_der
        rw [hlen]
        exact .step ih (Or.inl ⟨a, by cases r; dsimp only at hout ⊢; subst hout; exact hr_mem,
          he, rfl⟩)
      · rw [hout] at hrest
        have hrest' : DerivesIn g k ([.nonterminal B] ++ [.terminal a]) (π.trace.map .terminal) :=
          hrest
        obtain ⟨k₁, k₂, s₁, s₂, hkk, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
        have hs₂_eq : s₂ = [.terminal a] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hs₂.to_derives
        subst hs₂_eq
        obtain ⟨w₁, w₂, htr, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h12
        have hw₂_eq : w₂ = [a] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw₂
        subst hw₂_eq
        obtain ⟨x, ⟨π', htr', hlen⟩, he⟩ := LabeledPath.split_last_of_trace_concat π htr
        have hB_der : DerivesIn g k₁ [.nonterminal B] (π'.trace.map .terminal) := by
          rw [htr', hw₁]; exact hs₁
        have ih : DepReachIn G g π'.length (B, u, x) := by
          have hsub : k₁ < k + 1 := by omega
          exact derivesIn_talnf_to_depReach htalnf k₁ B u x π' hB_der
        rw [hlen]
        exact .step ih (Or.inr ⟨a, by cases r; dsimp only at hout ⊢; subst hout; exact hr_mem,
          he, rfl⟩)
      · rw [hout] at hrest
        have hmap :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
        have htr : π.trace = [] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        obtain rfl := LabeledPath.eq_of_trace_nil π htr
        have hlen : π.length = 0 := by
          have := π.trace_length; rw [htr] at this; simpa using this.symm
        rw [hlen]
        exact .zero ⟨hin, rfl, by cases r; dsimp only at hin hout ⊢; subst hin hout; exact hr_mem⟩
termination_by k => k

/-- **Dependency-graph equivalence (`main.tex:618-629`)**: for any TALNF grammar `g`, there is a
path `π : u ~> v` of length `d` with `tr(π) ∈ L_G(A)` iff `(A, u, v)` is reachable at distance
`d` from a source in `H`. -/
theorem exists_path_len_iff_depReachIn {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} (htalnf : IsTALNF g) (d : ℕ) (A : g.NT) (u v : V) :
    (∃ π : LabeledPath G u v, π.length = d ∧ π.trace ∈ nonterminalLanguage g A) ↔
      DepReachIn G g d (A, u, v) := by
  constructor
  · rintro ⟨π, rfl, htr⟩
    obtain ⟨k, hk⟩ := DerivesIn.of_derives ((mem_nonterminalLanguage_iff g A π.trace).mp htr)
    exact derivesIn_talnf_to_depReach htalnf k A u v π hk
  · intro hdep
    suffices ∀ {d : ℕ} {p : g.NT × V × V}, DepReachIn G g d p →
        ∃ π : LabeledPath G p.2.1 p.2.2, π.length = d ∧ π.trace ∈ nonterminalLanguage g p.1 from
      this hdep
    intro d' p h
    induction h with
    | @zero p h0 =>
      rcases p with ⟨A', u', v'⟩
      rcases h0 with ⟨h1, h2, hr⟩
      dsimp only at h1 h2; subst h1 h2
      refine ⟨LabeledPath.nil u', LabeledPath.length_nil u', ?_⟩
      rw [LabeledPath.trace_nil, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | @one p h1 =>
      rcases p with ⟨A', u', v'⟩
      rcases h1 with ⟨a, he, hr⟩
      refine ⟨LabeledPath.single he, LabeledPath.length_single he, ?_⟩
      rw [LabeledPath.trace_single, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | @step d p q _ hedge ih =>
      rcases p with ⟨B', x', y'⟩
      rcases q with ⟨A', u', v'⟩
      obtain ⟨π', hlen', htr'⟩ := ih
      rcases hedge with ⟨a, hr, he, hveq⟩ | ⟨a, hr, he, hueq⟩
      · dsimp only at hveq; subst hveq
        refine ⟨LabeledPath.cons he π', by simp [hlen'], ?_⟩
        rw [LabeledPath.trace_cons, mem_nonterminalLanguage_iff, List.map_cons]
        have hp : g.Produces [.nonterminal A'] ([.terminal a] ++ [.nonterminal B']) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
        exact hp.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
          ((mem_nonterminalLanguage_iff g B' _).mp htr'))
      · dsimp only at hueq; subst hueq
        refine ⟨π'.snoc he, by simp [hlen'], ?_⟩
        rw [LabeledPath.trace_snoc, mem_nonterminalLanguage_iff, List.map_append]
        have hp : g.Produces [.nonterminal A'] ([.nonterminal B'] ++ [.terminal a]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
        exact hp.trans_derives (ContextFreeGrammar.Derives.append
          ((mem_nonterminalLanguage_iff g B' _).mp htr') (.refl _))

/-! ### Executable multi-source BFS (`linDistIndexBuild`, `main.tex:630-649`) -/

private structure LinDistWorkState (N T V : Type*) : Type _ where
  dist : N → V → V → Option ℕ
  parent : N → V → V → Option (LinWitness N T V)
  queue : List (N × V × V)
  dequeued : Finset (N × V × V)
  steps : ℕ

private def LinDistWorkState.toIndex {N T V : Type*} (st : LinDistWorkState N T V) :
    LinDistIndex N T V where
  dist := st.dist
  parent := st.parent

private def LinDistWorkState.empty (N T V : Type*) : LinDistWorkState N T V where
  dist := fun _ _ _ ↦ none
  parent := fun _ _ _ ↦ none
  queue := []
  dequeued := ∅
  steps := 0

private def linDistTryRelax {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinDistWorkState N T V) (A : N) (u v : V) (d : ℕ) (w : LinWitness N T V) :
    LinDistWorkState N T V :=
  if (st.dist A u v).isSome then
    { st with steps := st.steps + 1 }
  else
    { dist := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some d else st.dist X x y
      parent := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some w else st.parent X x y
      queue := st.queue ++ [(A, u, v)]
      dequeued := st.dequeued
      steps := st.steps + 1 }

private def linDistFoldRelax {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinDistWorkState N T V) (cands : List (N × V × V × ℕ × LinWitness N T V)) :
    LinDistWorkState N T V :=
  cands.foldl (fun s c ↦ linDistTryRelax s c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) st

private noncomputable def distTermRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × T) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.terminal a] => some (r.input, a)
    | _ => none

private noncomputable def distLeftRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × T × g.NT) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.terminal a, .nonterminal B] => some (r.input, a, B)
    | _ => none

private noncomputable def distRightRules {T : Type*} (g : ContextFreeGrammar T) :
    List (g.NT × g.NT × T) :=
  g.rules.toList.filterMap fun r ↦
    match r.output with
    | [.nonterminal B, .terminal a] => some (r.input, B, a)
    | _ => none

/-- Multi-source BFS initialization: enqueues distance-0 sources (`S → ε`) strictly before
distance-1 sources (`A → a`) so the FIFO queue starts sorted in non-decreasing distance order. -/
private noncomputable def linDistInitState {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    LinDistWorkState g.NT T V :=
  let verts := (Finset.univ : Finset V).toList
  let epsCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      verts.map fun u ↦ (g.initial, u, u, 0, LinWitness.eps)
    else []
  let st1 := linDistFoldRelax (LinDistWorkState.empty g.NT T V) epsCands
  let termCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
    (distTermRules g).flatMap fun x ↦
      (G.edgesWithLabel x.2).toList.map fun e ↦
        (x.1, e.1, e.2, 1, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
  linDistFoldRelax st1 termCands

private noncomputable def linDistStep {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (leftRules : List (g.NT × T × g.NT)) (rightRules : List (g.NT × g.NT × T))
    (st : LinDistWorkState g.NT T V) : LinDistWorkState g.NT T V :=
  match st.queue with
  | [] => st
  | (B, x, v) :: qrest =>
    let d := (st.dist B x v).getD 0
    let st0 : LinDistWorkState g.NT T V :=
      { st with queue := qrest, dequeued := insert (B, x, v) st.dequeued, steps := st.steps + 1 }
    let leftCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
      leftRules.flatMap fun r ↦
        if B = r.2.2 then
          (G.inNeighbors r.2.1 x).toList.map fun u ↦
            (r.1, u, v, d + 1, LinWitness.linL r.2.1 u x B)
        else []
    let rightCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
      rightRules.flatMap fun r ↦
        if B = r.2.1 then
          (G.outNeighbors r.2.2 v).toList.map fun w ↦
            (r.1, x, w, d + 1, LinWitness.linR B r.2.2 v w)
        else []
    linDistFoldRelax (linDistFoldRelax st0 leftCands) rightCands

private noncomputable def linDistLoop {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (leftRules : List (g.NT × T × g.NT)) (rightRules : List (g.NT × g.NT × T)) :
    ℕ → LinDistWorkState g.NT T V → LinDistWorkState g.NT T V
  | 0, st => st
  | fuel + 1, st =>
    if st.queue.isEmpty then st
    else linDistLoop G leftRules rightRules fuel (linDistStep G leftRules rightRules st)

private noncomputable def linDistBuildState {V T : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq T] (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : LinDistWorkState g.NT T V :=
  let fuel := Fintype.card g.NT * (Fintype.card V) ^ 2
  linDistLoop G (distLeftRules g) (distRightRules g) fuel (linDistInitState G g)

/-- Built `LinDistIndex` produced by multi-source BFS over `H` (`main.tex:630-649`). -/
noncomputable def linDistIndexBuild {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : LinDistIndex g.NT T V :=
  (linDistBuildState G g).toIndex

/-- Total elementary operations executed by `linDistIndexBuild`. -/
noncomputable def linDistIndexBuildSteps {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] : ℕ :=
  (linDistBuildState G g).steps

/-! ### Parent-pointer validity and shortest-path extraction (`main.tex:646-649`) -/

/-- Local soundness invariant for a `LinDistIndex`: every finite distance entry has a valid
parent pointer realizing that exact length. -/
structure LinDistIndexValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (idx : LinDistIndex g.NT T V) : Prop where
  /-- Parent pointer exists iff `D_A[u, v] < ∞`. -/
  parent_isSome_iff : ∀ A u v, (idx.parent A u v).isSome = true ↔ (idx.dist A u v).isSome = true
  /-- Every parent pointer corresponds to a valid TALNF step decrementing distance by `1`. -/
  parent_valid : ∀ A u v d w, idx.dist A u v = some d → idx.parent A u v = some w →
    match w with
    | .term u' v' => d = 1 ∧ u' = u ∧ v' = v ∧
        ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
    | .eps => d = 0 ∧ A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
    | .linL a u' x B => u' = u ∧ G.edgeLabel u x = some a ∧
        ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧
        ∃ dB, idx.dist B x v = some dB ∧ d = dB + 1
    | .linR B a x w' => w' = v ∧ G.edgeLabel x v = some a ∧
        ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧
        ∃ dB, idx.dist B u x = some dB ∧ d = dB + 1

private noncomputable def linDistExtractAux {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) :
    { p : LabeledPath G u v × ℕ //
      p.1.length = d ∧ p.1.trace ∈ nonterminalLanguage g A ∧ p.2 ≤ d + 1 } := by
  have hp_some : (idx.parent A u v).isSome = true :=
    (hval.parent_isSome_iff A u v).mpr (by simp [hd])
  cases hp : idx.parent A u v with
  | none => exact absurd hp (by simp [hp] at hp_some)
  | some w =>
    have hvw := hval.parent_valid A u v d w hd hp
    cases w with
    | term u' v' =>
      have hd1 : d = 1 := hvw.1
      let a : T := Classical.choose hvw.2.2.2
      have ha : G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules :=
        Classical.choose_spec hvw.2.2.2
      refine ⟨(LabeledPath.single ha.1, 1), by rw [LabeledPath.length_single, hd1], ?_, by omega⟩
      rw [LabeledPath.trace_single, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, ha.2, rfl, rfl⟩)
    | eps =>
      obtain ⟨rfl, rfl, rfl, hr⟩ := hvw
      refine ⟨(LabeledPath.nil u, 1), LabeledPath.length_nil u, ?_, by omega⟩
      rw [LabeledPath.trace_nil, mem_nonterminalLanguage_iff]
      exact ContextFreeGrammar.Produces.single
        (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩)
    | linL a u' x B =>
      have he : G.edgeLabel u x = some a := hvw.2.1
      have hr : ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules := hvw.2.2.1
      let dB : ℕ := Classical.choose hvw.2.2.2
      have hdB : idx.dist B x v = some dB ∧ d = dB + 1 := Classical.choose_spec hvw.2.2.2
      have hdB_lt : dB < d := by omega
      let sub := linDistExtractAux hval B x v dB hdB.1
      refine ⟨(LabeledPath.cons he sub.1.1, sub.1.2 + 1), by simp [sub.2.1, hdB.2], ?_, ?_⟩
      · rw [LabeledPath.trace_cons, mem_nonterminalLanguage_iff, List.map_cons]
        have hprod : g.Produces [.nonterminal A] ([.terminal a] ++ [.nonterminal B]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
        exact hprod.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
          ((mem_nonterminalLanguage_iff g B _).mp sub.2.2.1))
      · have := sub.2.2.2; omega
    | linR B a x w' =>
      have he : G.edgeLabel x v = some a := hvw.2.1
      have hr : ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules := hvw.2.2.1
      let dB : ℕ := Classical.choose hvw.2.2.2
      have hdB : idx.dist B u x = some dB ∧ d = dB + 1 := Classical.choose_spec hvw.2.2.2
      have hdB_lt : dB < d := by omega
      let sub := linDistExtractAux hval B u x dB hdB.1
      refine ⟨(sub.1.1.snoc he, sub.1.2 + 1), by simp [sub.2.1, hdB.2], ?_, ?_⟩
      · rw [LabeledPath.trace_snoc, mem_nonterminalLanguage_iff, List.map_append]
        have hprod : g.Produces [.nonterminal A] ([.nonterminal B] ++ [.terminal a]) :=
          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr, rfl, rfl⟩
        exact hprod.trans_derives (ContextFreeGrammar.Derives.append
          ((mem_nonterminalLanguage_iff g B _).mp sub.2.2.1) (.refl _))
      · have := sub.2.2.2; omega
termination_by d

/-- Shortest-witness path extraction for `LinDistIndex` (`main.tex:646-649`): follows parent
pointers to produce a path `π : u ~> v` of exact length `d` with `tr(π) ∈ L_G(A)`. -/
noncomputable def linDistExtractPath {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) : LabeledPath G u v :=
  (linDistExtractAux hval A u v d hd).1.1

/-- Recursive step count of `linDistExtractPath`. -/
noncomputable def linDistExtractSteps {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) : ℕ :=
  (linDistExtractAux hval A u v d hd).1.2

/-- Exact length of the path extracted by `linDistExtractPath`: `|π| = d`. -/
theorem linDistExtractPath_length {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) :
    (linDistExtractPath hval A u v d hd).length = d :=
  (linDistExtractAux hval A u v d hd).2.1

/-- Membership of the extracted shortest path trace in `L_G(A)`. -/
theorem linDistExtractPath_trace_mem {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) :
    (linDistExtractPath hval A u v d hd).trace ∈ nonterminalLanguage g A :=
  (linDistExtractAux hval A u v d hd).2.2.1

/-- Output-linear extraction bound: `linDistExtractSteps ≤ |π*| + 1` (`O(|π*|)`). -/
theorem linDistExtractSteps_le {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {idx : LinDistIndex g.NT T V} (hval : LinDistIndexValid G g idx)
    (A : g.NT) (u v : V) (d : ℕ) (hd : idx.dist A u v = some d) :
    linDistExtractSteps hval A u v d hd ≤ (linDistExtractPath hval A u v d hd).length + 1 := by
  have hlen := linDistExtractPath_length hval A u v d hd
  have hst : linDistExtractSteps hval A u v d hd ≤ d + 1 :=
    (linDistExtractAux hval A u v d hd).2.2.2
  omega

/-! ### BFS invariants, optimality, and `O(|P| · m · n)` step accounting -/

private def dval {N T V : Type*} (st : LinDistWorkState N T V) (p : N × V × V) : ℕ :=
  (st.dist p.1 p.2.1 p.2.2).getD 0

private def DistCandValid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinDistWorkState g.NT T V) (A : g.NT) (u v : V) (d : ℕ)
    (w : LinWitness g.NT T V) : Prop :=
  match w with
  | .term u' v' => d = 1 ∧ u' = u ∧ v' = v ∧
      ∃ a : T, G.edgeLabel u v = some a ∧ ⟨A, [.terminal a]⟩ ∈ g.rules
  | .eps => d = 0 ∧ A = g.initial ∧ u = v ∧ ⟨g.initial, []⟩ ∈ g.rules
  | .linL a u' x B => u' = u ∧ G.edgeLabel u x = some a ∧
      ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules ∧
      ∃ dB, st.dist B x v = some dB ∧ d = dB + 1
  | .linR B a x w' => w' = v ∧ G.edgeLabel x v = some a ∧
      ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules ∧
      ∃ dB, st.dist B u x = some dB ∧ d = dB + 1

private structure BFSBaseInv {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinDistWorkState g.NT T V) : Prop where
  valid : LinDistIndexValid G g st.toIndex
  queue_nodup : st.queue.Nodup
  queue_sub : ∀ p ∈ st.queue, (st.dist p.1 p.2.1 p.2.2).isSome = true ∧ p ∉ st.dequeued
  deq_sub : ∀ p ∈ st.dequeued, (st.dist p.1 p.2.1 p.2.2).isSome = true
  cov : ∀ A u v, (st.dist A u v).isSome = true → (A, u, v) ∈ st.queue ∨ (A, u, v) ∈ st.dequeued
  queue_mono : st.queue.Pairwise (fun p q ↦ dval st p ≤ dval st q)
  deq_le_queue : ∀ p ∈ st.dequeued, ∀ q ∈ st.queue, dval st p ≤ dval st q
  queue_span : ∀ hd, st.queue.head? = some hd → ∀ q ∈ st.queue, dval st q ≤ dval st hd + 1

private def BFSEdgeClosed {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (st : LinDistWorkState g.NT T V) : Prop :=
  ∀ p ∈ st.dequeued, ∀ q, DepEdge G g p q →
    ∃ dq, st.dist q.1 q.2.1 q.2.2 = some dq ∧ dq ≤ dval st p + 1

private def BFSLevelReady {N T V : Type*} (st : LinDistWorkState N T V) (k : ℕ) : Prop :=
  (∀ q ∈ st.queue, dval st q ≤ k) ∧
  (∀ p ∈ st.dequeued, dval st p ≤ k) ∧
  (∀ hd, st.queue.head? = some hd → k ≤ dval st hd + 1)

private theorem distCandValid_mono {V T : Type*} {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} {st₁ st₂ : LinDistWorkState g.NT T V}
    (hmono : ∀ X x y d, st₁.dist X x y = some d → st₂.dist X x y = some d)
    {A : g.NT} {u v : V} {d : ℕ} {w : LinWitness g.NT T V}
    (hc : DistCandValid G g st₁ A u v d w) : DistCandValid G g st₂ A u v d w := by
  cases w with
  | term _ _ => exact hc
  | eps => exact hc
  | linL _ _ _ _ =>
    rcases hc with ⟨h1, h2, h3, dB, hdB, h4⟩
    exact ⟨h1, h2, h3, dB, hmono _ _ _ _ hdB, h4⟩
  | linR _ _ _ _ =>
    rcases hc with ⟨h1, h2, h3, dB, hdB, h4⟩
    exact ⟨h1, h2, h3, dB, hmono _ _ _ _ hdB, h4⟩

private theorem linDistTryRelax_preserves {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {st : LinDistWorkState g.NT T V} {A : g.NT} {u v : V} {k : ℕ} {w : LinWitness g.NT T V}
    (hb : BFSBaseInv G g st) (hlev : BFSLevelReady st k)
    (hc : DistCandValid G g st A u v k w) :
    let st' := linDistTryRelax st A u v k w
    BFSBaseInv G g st' ∧ BFSLevelReady st' k ∧
      (∀ X x y d, st.dist X x y = some d → st'.dist X x y = some d) ∧
      st'.dequeued = st.dequeued ∧
      (∃ d' ≤ k, st'.dist A u v = some d') ∧
      st'.steps = st.steps + 1 := by
  unfold linDistTryRelax
  split_ifs with hsome
  · dsimp only
    cases hd : st.dist A u v with
    | none => simp [hd] at hsome
    | some d0 =>
      have hd0_le : d0 ≤ k := by
        rcases hb.cov A u v hsome with hq | hdeq
        · have := hlev.1 (A, u, v) hq; simpa [dval, hd] using this
        · have := hlev.2.1 (A, u, v) hdeq; simpa [dval, hd] using this
      exact ⟨⟨hb.valid, hb.queue_nodup, hb.queue_sub, hb.deq_sub, hb.cov, hb.queue_mono,
        hb.deq_le_queue, hb.queue_span⟩, hlev, fun _ _ _ _ h ↦ h, rfl, ⟨d0, hd0_le, rfl⟩, rfl⟩
  · dsimp only
    have hnone : st.dist A u v = none := by
      cases h : st.dist A u v with
      | none => rfl
      | some _ => simp [h] at hsome
    have hnotq : (A, u, v) ∉ st.queue := fun hq ↦ by
      have := (hb.queue_sub (A, u, v) hq).1; simp [hnone] at this
    have hnotdeq : (A, u, v) ∉ st.dequeued := fun hdeq ↦ by
      have := hb.deq_sub (A, u, v) hdeq; simp [hnone] at this
    have hmono : ∀ X x y d, st.dist X x y = some d →
        (if X = A ∧ x = u ∧ y = v then some k else st.dist X x y) = some d := by
      intro X x y d hd
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl, rfl⟩; rw [hnone] at hd; cases hd
      · exact hd
    have hdval_old : ∀ p, p ≠ (A, u, v) →
        dval { dist := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some k else st.dist X x y
               parent := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some w else st.parent X x y
               queue := st.queue ++ [(A, u, v)], dequeued := st.dequeued,
               steps := st.steps + 1 } p = dval st p := by
      intro p hne
      rcases p with ⟨X, x, y⟩
      have hne' : ¬ (X = A ∧ x = u ∧ y = v) := fun ⟨h1, h2, h3⟩ ↦
        hne (by subst h1 h2 h3; rfl)
      simp [dval, hne']
    set st' : LinDistWorkState g.NT T V :=
      { dist := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some k else st.dist X x y
        parent := fun X x y ↦ if X = A ∧ x = u ∧ y = v then some w else st.parent X x y
        queue := st.queue ++ [(A, u, v)], dequeued := st.dequeued, steps := st.steps + 1 }
    have hdval_new : dval st' (A, u, v) = k := by simp [st', dval]
    have hval' : LinDistIndexValid G g st'.toIndex := by
      constructor
      · intro X x y
        change (if X = A ∧ x = u ∧ y = v then some w else st.parent X x y).isSome = true ↔
          (if X = A ∧ x = u ∧ y = v then some k else st.dist X x y).isSome = true
        split_ifs
        · simp
        · exact hb.valid.parent_isSome_iff X x y
      · intro X x y d w' hd' hp'
        change (if X = A ∧ x = u ∧ y = v then some k else st.dist X x y) = some d at hd'
        change (if X = A ∧ x = u ∧ y = v then some w else st.parent X x y) = some w' at hp'
        split_ifs at hd' hp' with heq
        · rcases heq with ⟨rfl, rfl, rfl⟩
          have hd_eq := Option.some.inj hd'; subst hd_eq
          have hw_eq := Option.some.inj hp'; subst hw_eq
          exact distCandValid_mono (st₂ := st') hmono hc
        · exact distCandValid_mono (st₂ := st') hmono (hb.valid.parent_valid X x y d w' hd' hp')
    have hq_nodup : st'.queue.Nodup := by
      dsimp only [st']
      rw [List.nodup_append]
      refine ⟨hb.queue_nodup, List.nodup_singleton _, fun p hp q hq heq ↦ ?_⟩
      rw [List.mem_singleton.mp hq] at heq; subst heq; exact hnotq hp
    have hq_sub : ∀ p ∈ st'.queue, (st'.dist p.1 p.2.1 p.2.2).isSome = true ∧ p ∉ st'.dequeued := by
      intro p hp
      rcases List.mem_append.mp hp with hpq | hps
      · obtain ⟨hs, hnd⟩ := hb.queue_sub p hpq
        cases hd : st.dist p.1 p.2.1 p.2.2 with
        | none => simp [hd] at hs
        | some d => exact ⟨by simp [st', hmono _ _ _ _ hd], hnd⟩
      · rw [List.mem_singleton.mp hps]
        exact ⟨by simp [st'], hnotdeq⟩
    have hdeq_sub : ∀ p ∈ st'.dequeued, (st'.dist p.1 p.2.1 p.2.2).isSome = true := by
      intro p hp
      have hs := hb.deq_sub p hp
      cases hd : st.dist p.1 p.2.1 p.2.2 with
      | none => simp [hd] at hs
      | some d => simp [st', hmono _ _ _ _ hd]
    have hcov : ∀ X x y, (st'.dist X x y).isSome = true →
        (X, x, y) ∈ st'.queue ∨ (X, x, y) ∈ st'.dequeued := by
      intro X x y hs
      by_cases heq : X = A ∧ x = u ∧ y = v
      · rcases heq with ⟨rfl, rfl, rfl⟩; exact Or.inl (by simp [st'])
      · simp only [st', heq, ↓reduceIte] at hs
        rcases hb.cov X x y hs with hq | hd
        · exact Or.inl (List.mem_append_left _ hq)
        · exact Or.inr hd
    have hq_mono : st'.queue.Pairwise (fun p q ↦ dval st' p ≤ dval st' q) := by
      dsimp only [st']
      rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · refine hb.queue_mono.imp_of_mem fun {p q} hp hq hle ↦ ?_
        have hne1 : p ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hp)
        have hne2 : q ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hq)
        rw [hdval_old p hne1, hdval_old q hne2]; exact hle
      · intro p hp q hq
        rw [List.mem_singleton.mp hq]
        have hne : p ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hp)
        rw [hdval_old p hne, hdval_new]
        exact hlev.1 p hp
    have hdeq_le : ∀ p ∈ st'.dequeued, ∀ q ∈ st'.queue, dval st' p ≤ dval st' q := by
      intro p hp q hq
      have hnep : p ≠ (A, u, v) := fun h ↦ hnotdeq (h ▸ hp)
      rw [hdval_old p hnep]
      rcases List.mem_append.mp hq with hqq | hqs
      · have hneq : q ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hqq)
        rw [hdval_old q hneq]; exact hb.deq_le_queue p hp q hqq
      · rw [List.mem_singleton.mp hqs, hdval_new]
        exact hlev.2.1 p hp
    have hq_span : ∀ hd, st'.queue.head? = some hd → ∀ q ∈ st'.queue,
        dval st' q ≤ dval st' hd + 1 := by
      intro hd hhd q hq
      cases hstq : st.queue with
      | nil =>
        simp only [st', hstq, List.nil_append, List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        simp only [st', hstq, List.nil_append, List.mem_singleton] at hq
        subst hq; omega
      | cons a l =>
        simp only [st', hstq, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        have ha_mem : a ∈ st.queue := by rw [hstq]; exact List.mem_cons_self
        have hnea : a ≠ (A, u, v) := fun h ↦ hnotq (h ▸ ha_mem)
        rw [hdval_old a hnea]
        rcases List.mem_append.mp hq with hqq | hqs
        · have hneq : q ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hqq)
          rw [hdval_old q hneq]
          exact hb.queue_span a (by simp [hstq]) q hqq
        · rw [List.mem_singleton.mp hqs, hdval_new]
          exact hlev.2.2 a (by simp [hstq])
    have hlev' : BFSLevelReady st' k := by
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hqq | hqs
        · have hneq : q ≠ (A, u, v) := fun h ↦ hnotq (h ▸ hqq)
          rw [hdval_old q hneq]; exact hlev.1 q hqq
        · rw [List.mem_singleton.mp hqs, hdval_new]
      · intro p hp
        have hnep : p ≠ (A, u, v) := fun h ↦ hnotdeq (h ▸ hp)
        rw [hdval_old p hnep]; exact hlev.2.1 p hp
      · intro hd hhd
        cases hstq : st.queue with
        | nil =>
          simp only [st', hstq, List.nil_append, List.head?_cons, Option.some.injEq] at hhd
          subst hhd; rw [hdval_new]; omega
        | cons a l =>
          simp only [st', hstq, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have hnea : a ≠ (A, u, v) := fun h ↦ hnotq (h ▸ (by rw [hstq]; exact List.mem_cons_self))
          rw [hdval_old a hnea]
          exact hlev.2.2 a (by simp [hstq])
    exact ⟨⟨hval', hq_nodup, hq_sub, hdeq_sub, hcov, hq_mono, hdeq_le, hq_span⟩, hlev',
      hmono, rfl, ⟨k, le_rfl, by simp⟩, rfl⟩

private theorem linDistFoldRelax_preserves {V T : Type*} [DecidableEq V]
    {G : LabeledDigraph V T} {g : ContextFreeGrammar T} [DecidableEq g.NT] {k : ℕ} :
    ∀ (cands : List (g.NT × V × V × ℕ × LinWitness g.NT T V)) (st : LinDistWorkState g.NT T V),
      BFSBaseInv G g st → BFSLevelReady st k →
      (∀ c ∈ cands, c.2.2.2.1 = k ∧ DistCandValid G g st c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) →
      let st' := linDistFoldRelax st cands
      BFSBaseInv G g st' ∧ BFSLevelReady st' k ∧
        (∀ X x y d, st.dist X x y = some d → st'.dist X x y = some d) ∧
        st'.dequeued = st.dequeued ∧
        (∀ c ∈ cands, ∃ d' ≤ k, st'.dist c.1 c.2.1 c.2.2.1 = some d') ∧
        st'.steps = st.steps + cands.length
  | [], st, hb, hlev, _ =>
    ⟨hb, hlev, fun _ _ _ _ h ↦ h, rfl, (fun _ h ↦ by cases h), by simp [linDistFoldRelax]⟩
  | c :: rest, st, hb, hlev, hcands => by
    rcases c with ⟨A, u, v, d0, w⟩
    obtain ⟨rfl, hc0⟩ := hcands (A, u, v, d0, w) List.mem_cons_self
    obtain ⟨hb1, hlev1, hmono1, hdeq1, hdone1, hst1⟩ := linDistTryRelax_preserves hb hlev hc0
    have hrest_cands : ∀ c' ∈ rest,
        c'.2.2.2.1 = d0 ∧
        DistCandValid G g (linDistTryRelax st A u v d0 w)
          c'.1 c'.2.1 c'.2.2.1 c'.2.2.2.1 c'.2.2.2.2 := by
      intro c' hc'
      obtain ⟨hk', hcv'⟩ := hcands c' (List.mem_cons_of_mem _ hc')
      exact ⟨hk', distCandValid_mono hmono1 hcv'⟩
    obtain ⟨hbf, hlevf, hmonof, hdeqf, hdonef, hstf⟩ :=
      linDistFoldRelax_preserves rest (linDistTryRelax st A u v d0 w) hb1 hlev1 hrest_cands
    refine ⟨hbf, hlevf, fun X x y d hd ↦ hmonof X x y d (hmono1 X x y d hd),
      hdeqf.trans hdeq1, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hmr
      · obtain ⟨d', hd'le, hd'eq⟩ := hdone1
        exact ⟨d', hd'le, hmonof _ _ _ _ hd'eq⟩
      · exact hdonef c' hmr
    · simp only [linDistFoldRelax, List.foldl_cons, List.length_cons] at hstf ⊢
      rw [hstf, hst1]; omega

private theorem linDistFoldRelax_steps {N T V : Type*} [DecidableEq N] [DecidableEq V]
    (st : LinDistWorkState N T V) (cands : List (N × V × V × ℕ × LinWitness N T V)) :
    (linDistFoldRelax st cands).steps = st.steps + cands.length := by
  induction cands generalizing st with
  | nil => simp [linDistFoldRelax]
  | cons c rest ih =>
    simp only [linDistFoldRelax, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    have h1 : (linDistTryRelax st c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2).steps = st.steps + 1 := by
      unfold linDistTryRelax; split_ifs <;> rfl
    omega

private noncomputable def discoveredCount {N T V : Type*} [Fintype N] [Fintype V]
    (st : LinDistWorkState N T V) : ℕ :=
  (Finset.univ.filter fun p : N × V × V ↦ (st.dist p.1 p.2.1 p.2.2).isSome = true).card

private theorem linDistTryRelax_discovered_le {N T V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] [DecidableEq V] (st : LinDistWorkState N T V) (A : N) (u v : V) (d : ℕ)
    (w : LinWitness N T V) :
    discoveredCount (linDistTryRelax st A u v d w) ≤ discoveredCount st + 1 := by
  unfold linDistTryRelax discoveredCount
  split_ifs
  · exact Nat.le_succ _
  · dsimp only
    have hsub : (Finset.univ.filter fun p : N × V × V ↦
        (if p.1 = A ∧ p.2.1 = u ∧ p.2.2 = v then some d else st.dist p.1 p.2.1 p.2.2).isSome =
          true) ⊆
        insert (A, u, v)
          (Finset.univ.filter fun p : N × V × V ↦ (st.dist p.1 p.2.1 p.2.2).isSome = true) := by
      intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases h : p.1 = A ∧ p.2.1 = u ∧ p.2.2 = v
      · rcases p with ⟨X, x, y⟩; rcases h with ⟨rfl, rfl, rfl⟩; exact Or.inl rfl
      · simp only [h, ↓reduceIte] at hm; exact Or.inr ⟨Finset.mem_univ _, hm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private theorem linDistFoldRelax_discovered_le {N T V : Type*} [Fintype N] [Fintype V]
    [DecidableEq N] [DecidableEq V] (st : LinDistWorkState N T V)
    (cands : List (N × V × V × ℕ × LinWitness N T V)) :
    discoveredCount (linDistFoldRelax st cands) ≤ discoveredCount st + cands.length := by
  induction cands generalizing st with
  | nil => simp [linDistFoldRelax]
  | cons c rest ih =>
    simp only [linDistFoldRelax, List.foldl_cons, List.length_cons] at ih ⊢
    have h1 := linDistTryRelax_discovered_le st c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    have h2 := ih (linDistTryRelax st c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
    omega

private theorem mem_distTermRules_iff {T : Type*} (g : ContextFreeGrammar T) (A : g.NT) (a : T) :
    (A, a) ∈ distTermRules g ↔ ⟨A, [.terminal a]⟩ ∈ g.rules := by
  unfold distTermRules; rw [List.mem_filterMap]; constructor
  · rintro ⟨⟨inp, out⟩, hr, hm⟩
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; exact Finset.mem_toList.mp hr
    · cases hm
  · intro hr; exact ⟨⟨A, [.terminal a]⟩, Finset.mem_toList.mpr hr, by simp⟩

private theorem mem_distLeftRules_iff {T : Type*} (g : ContextFreeGrammar T)
    (A : g.NT) (a : T) (B : g.NT) :
    (A, a, B) ∈ distLeftRules g ↔ ⟨A, [.terminal a, .nonterminal B]⟩ ∈ g.rules := by
  unfold distLeftRules; rw [List.mem_filterMap]; constructor
  · rintro ⟨⟨inp, out⟩, hr, hm⟩
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩; exact Finset.mem_toList.mp hr
    · cases hm
  · intro hr; exact ⟨⟨A, [.terminal a, .nonterminal B]⟩, Finset.mem_toList.mpr hr, by simp⟩

private theorem mem_distRightRules_iff {T : Type*} (g : ContextFreeGrammar T)
    (A B : g.NT) (a : T) :
    (A, B, a) ∈ distRightRules g ↔ ⟨A, [.nonterminal B, .terminal a]⟩ ∈ g.rules := by
  unfold distRightRules; rw [List.mem_filterMap]; constructor
  · rintro ⟨⟨inp, out⟩, hr, hm⟩
    dsimp only at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩; exact Finset.mem_toList.mp hr
    · cases hm
  · intro hr; exact ⟨⟨A, [.nonterminal B, .terminal a]⟩, Finset.mem_toList.mpr hr, by simp⟩

private theorem distRules_count_le {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] :
    (distTermRules g).length + (distLeftRules g).length + (distRightRules g).length +
      (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) ≤ numProductions g := by
  have haux : ∀ l : List (ContextFreeRule T g.NT),
      (l.filterMap fun r ↦ match r.output with
        | [.terminal a] => some (r.input, a) | _ => none).length +
      (l.filterMap fun r ↦ match r.output with
        | [.terminal a, .nonterminal B] => some (r.input, a, B) | _ => none).length +
      (l.filterMap fun r ↦ match r.output with
        | [.nonterminal B, .terminal a] => some (r.input, B, a) | _ => none).length +
      (l.filterMap fun r ↦ if r = ⟨g.initial, []⟩ then some () else none).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      rcases r with ⟨inp, out⟩
      simp only [List.filterMap_cons, List.length_cons]
      rcases out with _ | ⟨s₁, _ | ⟨s₂, _ | _⟩⟩
      · split_ifs <;> simp <;> omega
      · cases s₁ <;> simp <;> omega
      · cases s₁ <;> cases s₂ <;> simp <;> omega
      · simp; omega
  have heps : (if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0) ≤
      (g.rules.toList.filterMap fun r ↦ if r = ⟨g.initial, []⟩ then some () else none).length := by
    split_ifs with h
    · exact List.length_pos_of_mem (a := ())
        (List.mem_filterMap.mpr ⟨⟨g.initial, []⟩, Finset.mem_toList.mpr h, by simp⟩)
    · simp
  have hsum := haux g.rules.toList
  have hlen : g.rules.toList.length = numProductions g := Finset.length_toList g.rules
  unfold distTermRules distLeftRules distRightRules
  omega

private theorem linDistInitState_inv {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    let st := linDistInitState G g
    BFSBaseInv G g st ∧ BFSEdgeClosed G g st ∧ st.dequeued = ∅ ∧
      (∀ p, IsDist0Source g p → st.dist p.1 p.2.1 p.2.2 = some 0) ∧
      (∀ p, IsDist1Source G g p → ∃ d ≤ 1, st.dist p.1 p.2.1 p.2.2 = some d) := by
  unfold linDistInitState
  dsimp only
  set epsCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
    if ⟨g.initial, []⟩ ∈ g.rules then
      (Finset.univ : Finset V).toList.map fun u ↦ (g.initial, u, u, 0, LinWitness.eps)
    else []
  set st1 := linDistFoldRelax (LinDistWorkState.empty g.NT T V) epsCands
  set termCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
    (distTermRules g).flatMap fun x ↦
      (G.edgesWithLabel x.2).toList.map fun e ↦
        (x.1, e.1, e.2, 1, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
  have hb0 : BFSBaseInv G g (LinDistWorkState.empty g.NT T V) :=
    ⟨⟨fun _ _ _ ↦ by simp [LinDistWorkState.toIndex, LinDistWorkState.empty],
      fun _ _ _ _ _ h ↦ by cases h⟩,
     List.nodup_nil, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
     (fun _ _ _ h ↦ by simp [LinDistWorkState.empty] at h),
     List.Pairwise.nil, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  have hlev0 : BFSLevelReady (LinDistWorkState.empty g.NT T V) 0 :=
    ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  have heps_cands : ∀ c ∈ epsCands,
      c.2.2.2.1 = 0 ∧
      DistCandValid G g (LinDistWorkState.empty g.NT T V)
        c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
    intro c hc
    dsimp only [epsCands] at hc
    split_ifs at hc with hr
    · rcases List.mem_map.mp hc with ⟨u, -, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, hr⟩
    · cases hc
  obtain ⟨hb1, hlev1, -, hdeq1, hdone1, -⟩ :=
    linDistFoldRelax_preserves epsCands (LinDistWorkState.empty g.NT T V) hb0 hlev0 heps_cands
  have hlev1_1 : BFSLevelReady st1 1 := by
    refine ⟨fun q hq ↦ by have h0 := hlev1.1 q hq; change dval st1 q ≤ 0 at h0; omega,
      fun p hp ↦ by have h0 := hlev1.2.1 p hp; change dval st1 p ≤ 0 at h0; omega,
      fun hd hhd ↦ by omega⟩
  have hterm_cands : ∀ c ∈ termCands,
      c.2.2.2.1 = 1 ∧ DistCandValid G g st1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨⟨A, a⟩, hr, hce⟩
    rcases List.mem_map.mp hce with ⟨⟨u, v⟩, he, rfl⟩
    have hr' := (mem_distTermRules_iff g A a).mp hr
    have he' := (G.mem_edgesWithLabel_iff a (u, v)).mp (Finset.mem_toList.mp he)
    exact ⟨rfl, rfl, rfl, rfl, a, he', hr'⟩
  obtain ⟨hb2, -, hmono2, hdeq2, hdone2, -⟩ :=
    linDistFoldRelax_preserves termCands st1 hb1 hlev1_1 hterm_cands
  have hdeq_emp : (linDistFoldRelax st1 termCands).dequeued = ∅ := hdeq2.trans hdeq1
  refine ⟨hb2, (fun p hp ↦ by rw [hdeq_emp] at hp; cases hp), hdeq_emp, ?_, ?_⟩
  · intro p ⟨h1, h2, hr⟩
    rcases p with ⟨A, u, v⟩; dsimp only at h1 h2; subst h1 h2
    have hmem : (g.initial, u, u, 0, LinWitness.eps (N := g.NT) (T := T) (V := V)) ∈ epsCands := by
      dsimp only [epsCands]; simp only [hr, ↓reduceIte]
      exact List.mem_map.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), rfl⟩
    obtain ⟨d', hd'le, hd'eq⟩ := hdone1 _ hmem
    have hd0 : d' = 0 := by omega
    subst hd0
    exact hmono2 _ _ _ _ hd'eq
  · intro p ⟨a, he, hr⟩
    rcases p with ⟨A, u, v⟩
    have hmem : (A, u, v, 1, LinWitness.term (N := g.NT) (T := T) u v) ∈ termCands := by
      refine List.mem_flatMap.mpr ⟨(A, a), (mem_distTermRules_iff g A a).mpr hr, ?_⟩
      exact List.mem_map.mpr ⟨(u, v),
        Finset.mem_toList.mpr ((G.mem_edgesWithLabel_iff a (u, v)).mpr he), rfl⟩
    exact hdone2 _ hmem

private noncomputable def distRowWork {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (p : g.NT × V × V) : ℕ :=
  ((distLeftRules g).map fun r ↦ if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0).sum +
  ((distRightRules g).map fun r ↦ if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0).sum

private noncomputable def linDistBudget {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (st : LinDistWorkState g.NT T V) : ℕ :=
  ∑ p ∈ st.dequeued, distRowWork G g p

private theorem linDistStep_preserves {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT]
    {st : LinDistWorkState g.NT T V} (hb : BFSBaseInv G g st) (he : BFSEdgeClosed G g st)
    (hne : st.queue.isEmpty = false) :
    let st' := linDistStep G (distLeftRules g) (distRightRules g) st
    BFSBaseInv G g st' ∧ BFSEdgeClosed G g st' ∧
      (∀ X x y d, st.dist X x y = some d → st'.dist X x y = some d) ∧
      st'.dequeued.card = st.dequeued.card + 1 ∧
      linDistBudget G g st' =
        linDistBudget G g st + (st'.steps - st.steps - 1) ∧
      st'.steps = st.steps + 1 + (st'.steps - st.steps - 1) ∧
      discoveredCount st' ≤ discoveredCount st + (st'.steps - st.steps - 1) := by
  classical
  cases hq : st.queue with
  | nil => simp [hq] at hne
  | cons hd qrest =>
    rcases hd with ⟨B, x, v⟩
    unfold linDistStep
    rw [hq]
    dsimp only
    have hhd_mem : (B, x, v) ∈ st.queue := by rw [hq]; exact List.mem_cons_self
    obtain ⟨hhd_some, hhd_notdeq⟩ := hb.queue_sub (B, x, v) hhd_mem
    cases hdB : st.dist B x v with
    | none => simp [hdB] at hhd_some
    | some d =>
      simp only [Option.getD_some]
      set st0 : LinDistWorkState g.NT T V :=
        { st with queue := qrest, dequeued := insert (B, x, v) st.dequeued, steps := st.steps + 1 }
      have hpair := List.pairwise_cons.mp (hq ▸ hb.queue_mono)
      have hnodup := List.nodup_cons.mp (hq ▸ hb.queue_nodup)
      have hspan_hd : ∀ q ∈ qrest, dval st q ≤ d + 1 := fun q hqm ↦ by
        have := hb.queue_span (B, x, v) (by simp [hq]) q
          (by rw [hq]; exact List.mem_cons_of_mem _ hqm)
        simpa [dval, hdB] using this
      have hb0 : BFSBaseInv G g st0 := by
        refine ⟨hb.valid, hnodup.2, ?_, ?_, ?_, hpair.2, ?_, ?_⟩
        · intro p hp
          obtain ⟨hs, hnd⟩ := hb.queue_sub p (by rw [hq]; exact List.mem_cons_of_mem _ hp)
          refine ⟨hs, fun hmem ↦ ?_⟩
          rcases Finset.mem_insert.mp hmem with rfl | hold
          · exact hnodup.1 hp
          · exact hnd hold
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hold
          · exact hhd_some
          · exact hb.deq_sub p hold
        · intro X y z hs
          rcases hb.cov X y z hs with hqm | hdm
          · rw [hq] at hqm
            rcases List.mem_cons.mp hqm with heq | hqr
            · cases heq; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inl hqr
          · exact Or.inr (Finset.mem_insert_of_mem hdm)
        · intro p hp q hqm
          rcases Finset.mem_insert.mp hp with rfl | hold
          · exact hpair.1 q hqm
          · exact hb.deq_le_queue p hold q (by rw [hq]; exact List.mem_cons_of_mem _ hqm)
        · intro hd' hhd' q hqm
          have hhd'_mem : hd' ∈ qrest := List.mem_of_head? hhd'
          have hd_le_hd' : d ≤ dval st hd' := by
            have := hpair.1 hd' hhd'_mem; simpa [dval, hdB] using this
          have hq_le : dval st q ≤ d + 1 := hspan_hd q hqm
          change dval st q ≤ dval st hd' + 1; omega
      have hlev0 : BFSLevelReady st0 (d + 1) := by
        refine ⟨fun q hqm ↦ hspan_hd q hqm, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hold
          · simp [st0, dval, hdB]
          · have := hb.deq_le_queue p hold (B, x, v) hhd_mem
            change dval st p ≤ d + 1
            simp only [dval, hdB, Option.getD_some] at this ⊢; omega
        · intro hd' hhd'
          have hhd'_mem : hd' ∈ qrest := List.mem_of_head? hhd'
          have := hpair.1 hd' hhd'_mem
          change d + 1 ≤ dval st hd' + 1
          simp only [dval, hdB, Option.getD_some] at this ⊢; omega
      set leftCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
        (distLeftRules g).flatMap fun r ↦
          if B = r.2.2 then
            (G.inNeighbors r.2.1 x).toList.map fun u ↦
              (r.1, u, v, d + 1, LinWitness.linL r.2.1 u x B)
          else []
      set rightCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
        (distRightRules g).flatMap fun r ↦
          if B = r.2.1 then
            (G.outNeighbors r.2.2 v).toList.map fun w ↦
              (r.1, x, w, d + 1, LinWitness.linR B r.2.2 v w)
          else []
      have hleft_cands : ∀ c ∈ leftCands,
          c.2.2.2.1 = d + 1 ∧ DistCandValid G g st0 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨⟨A, a, B'⟩, hr, hcm⟩
        split_ifs at hcm with hBB'
        · subst hBB'
          rcases List.mem_map.mp hcm with ⟨u, hu, rfl⟩
          exact ⟨rfl, rfl, (G.mem_inNeighbors_iff a x u).mp (Finset.mem_toList.mp hu),
            (mem_distLeftRules_iff g A a B).mp hr, d, hdB, rfl⟩
        · cases hcm
      obtain ⟨hb1, hlev1, hmono1, hdeq1, hdone1, hst1⟩ :=
        linDistFoldRelax_preserves leftCands st0 hb0 hlev0 hleft_cands
      set st1 := linDistFoldRelax st0 leftCands
      have hright_cands : ∀ c ∈ rightCands,
          c.2.2.2.1 = d + 1 ∧ DistCandValid G g st1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
        intro c hc
        rcases List.mem_flatMap.mp hc with ⟨⟨A, B', a⟩, hr, hcm⟩
        split_ifs at hcm with hBB'
        · subst hBB'
          rcases List.mem_map.mp hcm with ⟨w, hw, rfl⟩
          exact ⟨rfl, rfl, (G.mem_outNeighbors_iff a v w).mp (Finset.mem_toList.mp hw),
            (mem_distRightRules_iff g A B a).mp hr, d, hmono1 B x v d hdB, rfl⟩
        · cases hcm
      obtain ⟨hb2, -, hmono2, hdeq2, hdone2, hst2⟩ :=
        linDistFoldRelax_preserves rightCands st1 hb1 hlev1 hright_cands
      set st2 := linDistFoldRelax st1 rightCands
      have hmonoTot : ∀ X y z d', st.dist X y z = some d' → st2.dist X y z = some d' :=
        fun X y z d' h ↦ hmono2 X y z d' (hmono1 X y z d' h)
      have hdeq_eq : st2.dequeued = insert (B, x, v) st.dequeued := hdeq2.trans hdeq1
      have he2 : BFSEdgeClosed G g st2 := by
        intro p hp q hdep
        rw [hdeq_eq, Finset.mem_insert] at hp
        rcases hp with rfl | hp_old
        · have hdB2 : st2.dist B x v = some d := hmonoTot B x v d hdB
          have hdval_eq : dval st2 (B, x, v) = d := by simp [dval, hdB2]
          rw [hdval_eq]
          rcases hdep with ⟨a, hr, hedge, hveq⟩ | ⟨a, hr, hedge, hueq⟩
          · rcases q with ⟨A, u, v'⟩; dsimp only at hveq; subst v'
            have hmem : (A, u, v, d + 1, LinWitness.linL a u x B) ∈ leftCands := by
              refine List.mem_flatMap.mpr ⟨(A, a, B), (mem_distLeftRules_iff g A a B).mpr hr, ?_⟩
              simp only [↓reduceIte]
              exact List.mem_map.mpr ⟨u,
                Finset.mem_toList.mpr ((G.mem_inNeighbors_iff a x u).mpr hedge), rfl⟩
            obtain ⟨dq, hdq_le, hdq_eq⟩ := hdone1 _ hmem
            exact ⟨dq, hmono2 _ _ _ _ hdq_eq, hdq_le⟩
          · rcases q with ⟨A, u', w⟩; dsimp only at hueq; subst u'
            have hmem : (A, x, w, d + 1, LinWitness.linR B a v w) ∈ rightCands := by
              refine List.mem_flatMap.mpr ⟨(A, B, a), (mem_distRightRules_iff g A B a).mpr hr, ?_⟩
              simp only [↓reduceIte]
              exact List.mem_map.mpr ⟨w,
                Finset.mem_toList.mpr ((G.mem_outNeighbors_iff a v w).mpr hedge), rfl⟩
            obtain ⟨dq, hdq_le, hdq_eq⟩ := hdone2 _ hmem
            exact ⟨dq, hdq_eq, hdq_le⟩
        · obtain ⟨dq, hdq_eq, hdq_le⟩ := he p hp_old q hdep
          have hp_some := hb.deq_sub p hp_old
          cases hdp : st.dist p.1 p.2.1 p.2.2 with
          | none => simp [hdp] at hp_some
          | some dp =>
            have hdp2 := hmonoTot _ _ _ _ hdp
            exact ⟨dq, hmonoTot _ _ _ _ hdq_eq, by simpa [dval, hdp, hdp2] using hdq_le⟩
      have hleft_len : leftCands.length =
          ((distLeftRules g).map fun r ↦
            if B = r.2.2 then (G.inNeighbors r.2.1 x).card else 0).sum := by
        dsimp only [leftCands]; rw [List.length_flatMap]; congr 1
        refine List.map_congr_left fun r _ ↦ ?_
        split_ifs <;> simp
      have hright_len : rightCands.length =
          ((distRightRules g).map fun r ↦
            if B = r.2.1 then (G.outNeighbors r.2.2 v).card else 0).sum := by
        dsimp only [rightCands]; rw [List.length_flatMap]; congr 1
        refine List.map_congr_left fun r _ ↦ ?_
        split_ifs <;> simp
      have hst_tot : st2.steps = st.steps + 1 + (leftCands.length + rightCands.length) := by
        have : st0.steps = st.steps + 1 := rfl
        omega
      have hbud : linDistBudget G g st2 =
          linDistBudget G g st + (leftCands.length + rightCands.length) := by
        unfold linDistBudget
        rw [hdeq_eq, Finset.sum_insert hhd_notdeq, distRowWork, ← hleft_len, ← hright_len]
        omega
      have hdisc : discoveredCount st2 ≤
          discoveredCount st + (leftCands.length + rightCands.length) := by
        have h1 : discoveredCount st1 ≤ discoveredCount st0 + leftCands.length :=
          linDistFoldRelax_discovered_le st0 leftCands
        have h2 : discoveredCount st2 ≤ discoveredCount st1 + rightCands.length :=
          linDistFoldRelax_discovered_le st1 rightCands
        have h0 : discoveredCount st0 = discoveredCount st := rfl
        omega
      have hcard : st2.dequeued.card = st.dequeued.card + 1 := by
        rw [hdeq_eq, Finset.card_insert_of_notMem hhd_notdeq]
      refine ⟨hb2, he2, hmonoTot, hcard, ?_, ?_, ?_⟩
      · rw [hst_tot]; convert hbud using 2; omega
      · omega
      · rw [hst_tot]; convert hdisc using 2; omega

private theorem linDistLoop_preserves {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) {g : ContextFreeGrammar T} [Fintype g.NT] [DecidableEq g.NT]
    {initSteps : ℕ} :
    ∀ (fuel : ℕ) (st : LinDistWorkState g.NT T V),
      BFSBaseInv G g st → BFSEdgeClosed G g st →
      st.dequeued.card + fuel ≥ Fintype.card g.NT * (Fintype.card V) ^ 2 →
      st.steps ≤ initSteps + st.dequeued.card + linDistBudget G g st →
      discoveredCount st ≤ initSteps + linDistBudget G g st →
      let stf := linDistLoop G (distLeftRules g) (distRightRules g) fuel st
      BFSBaseInv G g stf ∧ BFSEdgeClosed G g stf ∧ stf.queue = [] ∧
        (∀ X x y d, st.dist X x y = some d → stf.dist X x y = some d) ∧
        stf.steps ≤ initSteps + stf.dequeued.card + linDistBudget G g stf ∧
        discoveredCount stf ≤ initSteps + linDistBudget G g stf
  | 0, st, hb, he, hfuel, hst_le, hdisc_le => by
    have hq_empty : st.queue = [] := by
      by_contra hne
      obtain ⟨p, qrest, hq⟩ : ∃ p l, st.queue = p :: l := by
        cases h : st.queue with
        | nil => exact absurd h hne
        | cons p l => exact ⟨p, l, rfl⟩
      have hnotdeq := (hb.queue_sub p (by rw [hq]; exact List.mem_cons_self)).2
      have hcard_lt : st.dequeued.card < Fintype.card (g.NT × V × V) := by
        have h1 : (insert p st.dequeued).card ≤ Fintype.card (g.NT × V × V) := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem hnotdeq] at h1; omega
      simp only [Fintype.card_prod, ← sq] at hcard_lt
      have hmul : Fintype.card g.NT * (Fintype.card V) ^ 2 =
          Fintype.card g.NT * (Fintype.card V * Fintype.card V) := by rw [sq]
      omega
    exact ⟨hb, he, hq_empty, fun _ _ _ _ h ↦ h, hst_le, hdisc_le⟩
  | fuel + 1, st, hb, he, hfuel, hst_le, hdisc_le => by
    unfold linDistLoop
    split_ifs with hemp
    · exact ⟨hb, he, List.isEmpty_iff.mp hemp, fun _ _ _ _ h ↦ h, hst_le, hdisc_le⟩
    · have hne : st.queue.isEmpty = false := by cases h : st.queue.isEmpty <;> simp_all
      obtain ⟨hb1, he1, hmono1, hcard1, hbud1, hst1, hdisc1⟩ :=
        linDistStep_preserves G hb he hne
      have hrec := linDistLoop_preserves G (initSteps := initSteps) fuel
        (linDistStep G (distLeftRules g) (distRightRules g) st) hb1 he1
        (by omega) (by omega) (by omega)
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
        fun X x y d h ↦ hrec.2.2.2.1 X x y d (hmono1 X x y d h),
        hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

private theorem linDistBudget_le {V T : Type*} [Fintype V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T) [Finite g.NT] [DecidableEq g.NT]
    (st : LinDistWorkState g.NT T V) :
    linDistBudget G g st ≤
      ((distLeftRules g).length + (distRightRules g).length) * G.numEdges * Fintype.card V := by
  classical
  have : Fintype g.NT := Fintype.ofFinite g.NT
  have hsub : linDistBudget G g st ≤ ∑ p : g.NT × V × V, distRowWork G g p :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsplit : ∑ p : g.NT × V × V, distRowWork G g p =
      (∑ p : g.NT × V × V, ((distLeftRules g).map fun r ↦
        if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0).sum) +
      (∑ p : g.NT × V × V, ((distRightRules g).map fun r ↦
        if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0).sum) := by
    simp only [distRowWork, Finset.sum_add_distrib]
  have hleft_sum : ∀ l : List (g.NT × T × g.NT),
      (∑ p : g.NT × V × V, (l.map fun r ↦
        if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0).sum) ≤
      l.length * (G.numEdges * Fintype.card V) := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hone : (∑ p : g.NT × V × V,
          if p.1 = r.2.2 then (G.inNeighbors r.2.1 p.2.1).card else 0) ≤
          G.numEdges * Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [← Finset.mul_sum, G.sum_card_inNeighbors, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (G.card_edgesWithLabel_le_numEdges r.2.1)
      omega
  have hright_sum : ∀ l : List (g.NT × g.NT × T),
      (∑ p : g.NT × V × V, (l.map fun r ↦
        if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0).sum) ≤
      l.length * (G.numEdges * Fintype.card V) := by
    intro l
    induction l with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hone : (∑ p : g.NT × V × V,
          if p.1 = r.2.1 then (G.outNeighbors r.2.2 p.2.2).card else 0) ≤
          G.numEdges * Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [G.sum_card_outNeighbors, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (G.card_edgesWithLabel_le_numEdges r.2.2)
      omega
  have hl := hleft_sum (distLeftRules g)
  have hr := hright_sum (distRightRules g)
  have hmul : ((distLeftRules g).length + (distRightRules g).length) * G.numEdges * Fintype.card V =
      (distLeftRules g).length * (G.numEdges * Fintype.card V) +
      (distRightRules g).length * (G.numEdges * Fintype.card V) := by ring
  omega

private theorem linDistBuild_all_inv {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    let stf := linDistBuildState G g
    BFSBaseInv G g stf ∧ BFSEdgeClosed G g stf ∧ stf.queue = [] ∧
      (∀ p, IsDist0Source g p → stf.dist p.1 p.2.1 p.2.2 = some 0) ∧
      (∀ p, IsDist1Source G g p → ∃ d ≤ 1, stf.dist p.1 p.2.1 p.2.2 = some d) ∧
      stf.steps ≤ (linDistInitState G g).steps + stf.dequeued.card + linDistBudget G g stf ∧
      discoveredCount stf ≤ (linDistInitState G g).steps + linDistBudget G g stf := by
  obtain ⟨hb0, he0, hdeq0, h0src, h1src⟩ := linDistInitState_inv G g
  have hbud0 : linDistBudget G g (linDistInitState G g) = 0 := by
    unfold linDistBudget; rw [hdeq0]; simp
  have hinit_disc : discoveredCount (linDistInitState G g) ≤ (linDistInitState G g).steps := by
    unfold linDistInitState; dsimp only
    set epsCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
      if ⟨g.initial, []⟩ ∈ g.rules then
        (Finset.univ : Finset V).toList.map fun u ↦ (g.initial, u, u, 0, LinWitness.eps)
      else []
    set termCands : List (g.NT × V × V × ℕ × LinWitness g.NT T V) :=
      (distTermRules g).flatMap fun x ↦
        (G.edgesWithLabel x.2).toList.map fun e ↦
          (x.1, e.1, e.2, 1, LinWitness.term (N := g.NT) (T := T) e.1 e.2)
    rw [linDistFoldRelax_steps, linDistFoldRelax_steps]
    have h1 := linDistFoldRelax_discovered_le
      (linDistFoldRelax (LinDistWorkState.empty g.NT T V) epsCands) termCands
    have h2 := linDistFoldRelax_discovered_le (LinDistWorkState.empty g.NT T V) epsCands
    have h0 : discoveredCount (LinDistWorkState.empty g.NT T V) = 0 := by
      simp [discoveredCount, LinDistWorkState.empty]
    have hs0 : (LinDistWorkState.empty g.NT T V).steps = 0 := rfl
    omega
  obtain ⟨hbf, hef, hqf, hmonof, hstf, hdiscf⟩ :=
    linDistLoop_preserves G (initSteps := (linDistInitState G g).steps)
      (Fintype.card g.NT * (Fintype.card V) ^ 2) (linDistInitState G g) hb0 he0
      (by omega) (by rw [hbud0]; omega) (by rw [hbud0]; omega)
  refine ⟨hbf, hef, hqf, ?_, ?_, hstf, hdiscf⟩
  · intro p hp; exact hmonof _ _ _ _ (h0src p hp)
  · intro p hp; obtain ⟨d, hdle, hdeq⟩ := h1src p hp; exact ⟨d, hdle, hmonof _ _ _ _ hdeq⟩

/-! ### Theorem 5.1 (`thm:lindist`, `main.tex:602-649`) -/

/-- Parent-pointer validity of the built `LinDistIndex`. -/
theorem linDistIndexBuild_valid {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    LinDistIndexValid G g (linDistIndexBuild G g) :=
  (linDistBuild_all_inv G g).1.valid

/-- **Theorem 5.1 correctness (`thm:lindist`, `main.tex:602-629`)**: for every TALNF grammar `g`,
`linDistIndexBuild G g` computes the exact shortest accepted path distance
`D_A[u, v] = nonterminalDist G g A u v` for all `A, u, v` (and in particular
`queryDist S s t = spCFR G g s t`). -/
theorem linDistIndexBuild_correct {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (htalnf : IsTALNF g)
    (A : g.NT) (u v : V) :
    (linDistIndexBuild G g).distAsENat A u v = nonterminalDist G g A u v := by
  obtain ⟨hbf, hef, hqf, h0src, h1src, -, -⟩ := linDistBuild_all_inv G g
  set stf := linDistBuildState G g
  have hcomp : ∀ {d : ℕ} {p : g.NT × V × V}, DepReachIn G g d p →
      ∃ d' ≤ d, stf.dist p.1 p.2.1 p.2.2 = some d' := by
    intro d p hdep
    induction hdep with
    | zero h0 => exact ⟨0, le_rfl, h0src _ h0⟩
    | one h1 => exact h1src _ h1
    | @step d p₀ q₀ _ hedge ih =>
      obtain ⟨dp, hdp_le, hdp_eq⟩ := ih
      have hp_deq : p₀ ∈ stf.dequeued := by
        rcases hbf.cov p₀.1 p₀.2.1 p₀.2.2 (by simp [hdp_eq]) with hq | hd
        · rw [hqf] at hq; cases hq
        · exact hd
      obtain ⟨dq, hdq_eq, hdq_le⟩ := hef p₀ hp_deq q₀ hedge
      have hdval_p : dval stf p₀ = dp := by simp [dval, hdp_eq]
      rw [hdval_p] at hdq_le
      exact ⟨dq, by omega, hdq_eq⟩
  unfold linDistIndexBuild LinDistWorkState.toIndex LinDistIndex.distAsENat
  dsimp only
  cases hd : stf.dist A u v with
  | none =>
    symm
    by_contra hne
    obtain ⟨π, htr⟩ :=
      (mem_nonterminalRel_iff G g A u v).mp ((nonterminalDist_ne_top_iff G g A u v).mp hne)
    have hdep := (exists_path_len_iff_depReachIn htalnf π.length A u v).mp ⟨π, rfl, htr⟩
    obtain ⟨d', -, hd'eq⟩ := hcomp hdep
    rw [hd] at hd'eq; cases hd'eq
  | some d =>
    have hval := hbf.valid
    have hd' : stf.toIndex.dist A u v = some d := hd
    let π := linDistExtractPath hval A u v d hd'
    have hlen : π.length = d := linDistExtractPath_length hval A u v d hd'
    have htr : π.trace ∈ nonterminalLanguage g A := linDistExtractPath_trace_mem hval A u v d hd'
    have hle_d : nonterminalDist G g A u v ≤ (d : ℕ∞) := by
      rw [← hlen]; exact nonterminalDist_le_of_path π htr
    have hne : nonterminalDist G g A u v ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top d) hle_d
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨π', htr', hlen'⟩ := exists_path_of_nonterminalDist_eq hm.symm
    have hdep := (exists_path_len_iff_depReachIn htalnf m A u v).mp ⟨π', hlen', htr'⟩
    obtain ⟨d', hd'le, hd'eq⟩ := hcomp hdep
    rw [hd] at hd'eq
    have heq := Option.some.inj hd'eq; subst heq
    exact le_antisymm (hm ▸ WithTop.coe_le_coe.mpr hd'le) hle_d

/-- Corollary of Theorem 5.1: `queryDist` equals `spCFR G g s t` for every TALNF grammar `g`. -/
theorem linDistIndexBuild_queryDist_correct {V T : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq T] (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] (htalnf : IsTALNF g) (s t : V) :
    (linDistIndexBuild G g).queryDist g.initial s t = spCFR G g s t := by
  rw [LinDistIndex.queryDist_eq_distAsENat, spCFR_eq_nonterminalDist]
  exact linDistIndexBuild_correct G g htalnf g.initial s t

private theorem linDistIndexBuild_steps_detail {V T : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq T] (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    linDistIndexBuildSteps G g ≤
      2 * (distTermRules g).length * G.numEdges +
      2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) +
      2 * ((distLeftRules g).length + (distRightRules g).length) *
        G.numEdges * Fintype.card V := by
  classical
  obtain ⟨hbf, -, -, -, -, hstf, hdiscf⟩ := linDistBuild_all_inv G g
  have hinit_steps : (linDistInitState G g).steps ≤
      (distTermRules g).length * G.numEdges +
        (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) := by
    unfold linDistInitState; dsimp only
    rw [linDistFoldRelax_steps, linDistFoldRelax_steps]
    have h0 : (LinDistWorkState.empty g.NT T V).steps = 0 := rfl
    rw [h0, Nat.zero_add]
    have hterm_len :
        ((distTermRules g).flatMap fun x ↦
          (G.edgesWithLabel x.2).toList.map fun e ↦
            (x.1, e.1, e.2, 1, LinWitness.term (N := g.NT) (T := T) e.1 e.2)).length ≤
          (distTermRules g).length * G.numEdges := by
      rw [List.length_flatMap]
      have hle : ∀ l : List (g.NT × T),
          (l.map fun x ↦ ((G.edgesWithLabel x.2).toList.map
            fun e ↦ (x.1, e.1, e.2, 1, LinWitness.term (N := g.NT) (T := T) e.1 e.2)).length).sum ≤
            l.length * G.numEdges := by
        intro l
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_map, Finset.length_toList,
            List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
          have := G.card_edgesWithLabel_le_numEdges x.2; omega
      exact hle (distTermRules g)
    have heps_len :
        (if ⟨g.initial, []⟩ ∈ g.rules then
          (Finset.univ : Finset V).toList.map fun u ↦
            (g.initial, u, u, 0, LinWitness.eps (N := g.NT) (T := T) (V := V))
        else []).length =
          if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0 := by
      split_ifs <;> simp
    rw [heps_len]; omega
  set stf := linDistBuildState G g
  have hdeq_le_disc : stf.dequeued.card ≤ discoveredCount stf := by
    unfold discoveredCount
    exact Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbf.deq_sub p hp⟩
  have hbud_le := linDistBudget_le G g stf
  change stf.steps ≤ _
  have hrw : 2 * ((distTermRules g).length * G.numEdges +
      (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0)) +
      2 * (((distLeftRules g).length + (distRightRules g).length) *
        G.numEdges * Fintype.card V) =
      2 * (distTermRules g).length * G.numEdges +
      2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) +
      2 * ((distLeftRules g).length + (distRightRules g).length) *
        G.numEdges * Fintype.card V := by ring
  omega

/-- **Theorem 5.1 general `O(|P| · m · n)` time & space bounds (`thm:lindist`,
`main.tex:602-649`)**: multi-source BFS builds `LinDistIndex` in
`≤ 2 · |P| · m · n + 2 · |P| · m + 2 · |P| · n` steps, stores `|N| · n^2` distances and
`|N| · n^2` parent pointers, and answers distance queries in `1` step. -/
theorem linDistIndexBuild_bounds {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] :
    linDistIndexBuildSteps G g ≤
      2 * numProductions g * G.numEdges * Fintype.card V +
      2 * numProductions g * G.numEdges +
      2 * numProductions g * Fintype.card V ∧
    (linDistIndexBuild G g).distSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    (linDistIndexBuild G g).parentSpace = Fintype.card g.NT * (Fintype.card V) ^ 2 ∧
    LinDistIndex.querySteps = 1 := by
  have hd := linDistIndexBuild_steps_detail G g
  have hcnt := distRules_count_le g
  refine ⟨?_, rfl, rfl, rfl⟩
  have h1 : 2 * (distTermRules g).length * G.numEdges ≤ 2 * numProductions g * G.numEdges :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
  have h2 : 2 * (if ⟨g.initial, []⟩ ∈ g.rules then Fintype.card V else 0) ≤
      2 * numProductions g * Fintype.card V := by
    split_ifs with he
    · have hpos : 1 ≤ numProductions g := Finset.card_pos.mpr ⟨_, he⟩
      have := Nat.mul_le_mul_right (Fintype.card V) (Nat.mul_le_mul_left 2 hpos)
      omega
    · simp
  have h3 : 2 * ((distLeftRules g).length + (distRightRules g).length) *
      G.numEdges * Fintype.card V ≤ 2 * numProductions g * G.numEdges * Fintype.card V :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
  omega

/-- **Theorem 5.1 sparse subcubic bound (`thm:lindist`, `main.tex:602-605,644`)**: for any
TALNF grammar `g` on a sparse graph `m ≤ c · n` (`n ≥ 1`), `LinDistIndex` is built in
`≤ 2 · (c + 1) · |P| · n^2` steps (`O(|P| · n^2)`), `|N| · n^2` space, answers `SP-CFR_H(s, t)`
in `1` step, and extracts an exact shortest witness path `π*` in `≤ |π*| + 1` steps. -/
theorem linDistIndexBuild_sparse_bound {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] {c : ℕ}
    (hsparse : G.numEdges ≤ c * Fintype.card V) (hn : 1 ≤ Fintype.card V) :
    linDistIndexBuildSteps G g ≤ 2 * (c + 1) * numProductions g * (Fintype.card V) ^ 2 := by
  have h := linDistIndexBuild_steps_detail G g
  have hcnt := distRules_count_le g
  set pt := (distTermRules g).length
  set pl := (distLeftRules g).length
  set pr := (distRightRules g).length
  set pe := if ⟨g.initial, []⟩ ∈ g.rules then 1 else 0
  set n := Fintype.card V
  have hn_sq : n ≤ n ^ 2 := by
    have := Nat.mul_le_mul_left n hn; rw [sq, Nat.mul_one] at *; exact this
  have h1 : 2 * pt * G.numEdges ≤ 2 * ((c + 1) * pt * n ^ 2) := by
    have ha := Nat.mul_le_mul_left (2 * pt) hsparse
    have hb := Nat.mul_le_mul_left (2 * pt * c) hn_sq
    have hc := Nat.mul_le_mul_right (2 * pt * n ^ 2) (show c ≤ c + 1 by omega)
    have hmul1 : 2 * pt * (c * n) = 2 * pt * c * n := by ring
    have hmul2 : 2 * pt * c * n ^ 2 = c * (2 * pt * n ^ 2) := by ring
    have hmul3 : (c + 1) * (2 * pt * n ^ 2) = 2 * ((c + 1) * pt * n ^ 2) := by ring
    omega
  have h2 : 2 * (if ⟨g.initial, []⟩ ∈ g.rules then n else 0) ≤ 2 * ((c + 1) * pe * n ^ 2) := by
    dsimp only [pe]; split_ifs
    · have ha := Nat.mul_le_mul_left 2 hn_sq
      have hb := Nat.mul_le_mul_right (2 * n ^ 2) (show 1 ≤ c + 1 by omega)
      have hmul : (c + 1) * (2 * n ^ 2) = 2 * ((c + 1) * 1 * n ^ 2) := by ring
      omega
    · simp
  have h3 : 2 * (pl + pr) * G.numEdges * n ≤ 2 * ((c + 1) * (pl + pr) * n ^ 2) := by
    have ha := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2 * (pl + pr)) hsparse)
    have hb := Nat.mul_le_mul_right (2 * (pl + pr) * n ^ 2) (show c ≤ c + 1 by omega)
    have hmul1 : 2 * (pl + pr) * (c * n) * n = c * (2 * (pl + pr) * n ^ 2) := by ring
    have hmul2 : (c + 1) * (2 * (pl + pr) * n ^ 2) = 2 * ((c + 1) * (pl + pr) * n ^ 2) := by ring
    omega
  have h4 := Nat.mul_le_mul_right (n ^ 2) (Nat.mul_le_mul_left (2 * (c + 1)) (show
    pt + pe + (pl + pr) ≤ numProductions g by omega))
  have hsum : 2 * ((c + 1) * pt * n ^ 2) + 2 * ((c + 1) * pe * n ^ 2) +
      2 * ((c + 1) * (pl + pr) * n ^ 2) = 2 * (c + 1) * (pt + pe + (pl + pr)) * n ^ 2 := by ring
  omega

end

end Papers.arxiv_2602_23401
