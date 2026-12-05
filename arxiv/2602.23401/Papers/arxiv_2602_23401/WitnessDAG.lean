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

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card

/-!
# Hash-Consed Witness DAG (`WitnessDAG`) and SLP Emission (`EmitSLP`)

This module formalizes Definition 4.1, Algorithm 4 (`EmitSLP`), and the DAG extraction and
compression primitives of Sections 4.1–4.2 of Alpay & Sarioglu (`arXiv:2602.23401`,
`main.tex:480-548`):

- `WitnessNode`, `WitnessDAG`: topologically indexed, hash-consed witness DAG (`nodup` +
  `acyclic`), with `intern` and `Eps`-collapsing `smartConcat`.
- Mode (i) explicit path extraction (`WitnessDAG.extractPath`, `WitnessDAG.extractSteps`,
  `WitnessDAG.extractSteps_le`): extracts a valid path `π : src r ~> dst r` in `≤ 2 * |π| + 1`
  steps whenever `NoEpsChild` holds.
- Mode (ii) compressed trace output (`WitnessDAG.emitSLP`, `WitnessDAG.emitSLPSteps`,
  `WitnessDAG.emitSLP_numProductions`, `WitnessDAG.emitSLP_language`): Algorithm 4 emits a
  Mathlib `ContextFreeGrammar T` with `|D_r|` productions whose exact language is the singleton
  `{(dag.extractPath hval r hr).trace}` in `|D_r|` steps.
-/

namespace Papers.arxiv_2602_23401

public section

/-- A node in a shared witness DAG (`main.tex:482-490`): single edge, empty path, or
concatenation of two earlier DAG node indices. -/
inductive WitnessNode (V : Type*) : Type _
  /-- Single directed edge `(u, v)`. -/
  | edge (u v : V)
  /-- Empty path at vertex `u`. -/
  | eps (u : V)
  /-- Concatenation of witness nodes `p` and `q`. -/
  | concat (p q : ℕ)
  deriving DecidableEq

/-- A topologically indexed, hash-consed shared witness DAG (`main.tex:482-495`).
Hash-consing uniqueness is enforced by `nodup`, and acyclicity/topological order by `acyclic`. -/
@[ext]
structure WitnessDAG (V : Type*) : Type _ where
  /-- Table of witness nodes in topological order. -/
  nodes : List (WitnessNode V)
  /-- Hash-consing uniqueness: each distinct node constructor is materialized at most once. -/
  nodup : nodes.Nodup
  /-- Acyclicity / topological order: children of `concat p q` at index `i` satisfy `p, q < i`. -/
  acyclic : ∀ (i : ℕ) (hi : i < nodes.length) (p q : ℕ),
    nodes[i] = .concat p q → p < i ∧ q < i

namespace WitnessDAG

/-- Number of nodes `W` stored in the shared witness DAG. -/
@[expose] def size {V : Type*} (dag : WitnessDAG V) : ℕ :=
  dag.nodes.length

/-- The empty witness DAG (`W = 0`). -/
def empty (V : Type*) : WitnessDAG V where
  nodes := []
  nodup := List.nodup_nil
  acyclic := fun _ hi _ _ _ ↦ absurd hi (Nat.not_lt_zero _)

private def findNode? {V : Type*} [DecidableEq V] (node : WitnessNode V) :
    List (WitnessNode V) → Option ℕ
  | [] => none
  | x :: xs =>
    if x = node then some 0
    else (findNode? node xs).map (· + 1)

private theorem findNode?_some {V : Type*} [DecidableEq V] {node : WitnessNode V} :
    ∀ {l : List (WitnessNode V)} {i : ℕ}, findNode? node l = some i →
      ∃ hi : i < l.length, l[i] = node
  | [], _, h => by cases h
  | x :: xs, i, h => by
    unfold findNode? at h
    split_ifs at h with hxeq
    · have hi : 0 = i := Option.some.inj h
      subst hi
      exact ⟨Nat.zero_lt_succ _, hxeq⟩
    · cases hrec : findNode? node xs with
      | none => rw [hrec] at h; cases h
      | some j =>
        rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hj, hget⟩ := findNode?_some hrec
        exact ⟨Nat.succ_lt_succ hj, hget⟩

private theorem findNode?_none {V : Type*} [DecidableEq V] {node : WitnessNode V} :
    ∀ {l : List (WitnessNode V)}, findNode? node l = none → node ∉ l
  | [], _ => List.not_mem_nil
  | x :: xs, h => by
    unfold findNode? at h
    by_cases hxeq : x = node
    · simp [hxeq] at h
    · simp only [hxeq, ↓reduceIte, Option.map_eq_none_iff] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hxeq rfl
      · exact findNode?_none h hrest

/-- Hash-consing intern operation: returns the existing node index if `node` is already in
`dag`, or appends `node` at index `dag.size` otherwise. -/
def intern {V : Type*} [DecidableEq V] (dag : WitnessDAG V) (node : WitnessNode V)
    (hacyc : ∀ p q, node = .concat p q → p < dag.nodes.length ∧ q < dag.nodes.length) :
    WitnessDAG V × ℕ :=
  match hfind : findNode? node dag.nodes with
  | some idx => (dag, idx)
  | none =>
    let dag' : WitnessDAG V :=
      { nodes := dag.nodes ++ [node]
        nodup := by
          rw [List.nodup_append]
          refine ⟨dag.nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton.mp hy] at hxy
          subst hxy
          exact findNode?_none hfind hx
        acyclic := by
          intro i hi p q hget
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < dag.nodes.length
          · rw [List.getElem_append_left hlt] at hget
            exact dag.acyclic i hlt p q hget
          · have heq : i = dag.nodes.length := by omega
            subst heq
            have hget' : node = .concat p q := by
              simpa [List.getElem_append_right (le_refl _)] using hget
            exact hacyc p q hget' }
    (dag', dag.nodes.length)

/-- Structural specification of `WitnessDAG.intern`: prefix extension, at most 1 new node,
returned index is in bounds and stores `node`, and every new index equals `node`. -/
theorem intern_spec {V : Type*} [DecidableEq V] (dag : WitnessDAG V) (node : WitnessNode V)
    (hacyc : ∀ p q, node = .concat p q → p < dag.nodes.length ∧ q < dag.nodes.length) :
    let res := dag.intern node hacyc
    dag.nodes <+: res.1.nodes ∧
    res.1.size ≤ dag.size + 1 ∧
    (∃ hi : res.2 < res.1.nodes.length, res.1.nodes[res.2] = node) ∧
    (∀ (i : ℕ) (hi : i < res.1.nodes.length), ¬ i < dag.nodes.length → res.1.nodes[i] = node) := by
  unfold intern
  split
  next idx hfind =>
    dsimp only
    obtain ⟨hi, hget⟩ := findNode?_some hfind
    exact ⟨List.prefix_refl _, Nat.le_succ _, ⟨hi, hget⟩, fun _ hi hnot ↦ absurd hi hnot⟩
  next hfind =>
    dsimp only [size]
    refine ⟨List.prefix_append _ _, by simp, ⟨by simp, by simp⟩, ?_⟩
    intro i hi hnot
    rw [List.length_append, List.length_singleton] at hi
    have heq : i = dag.nodes.length := by omega
    subst heq
    simp

/-- No `concat` node has an `eps` child; ensures explicit extraction runs in `≤ 2 · |π| + 1`
steps unconditionally. -/
def NoEpsChild {V : Type*} (dag : WitnessDAG V) : Prop :=
  ∀ (i : ℕ) (hi : i < dag.nodes.length) (p q : ℕ) (heq : dag.nodes[i] = .concat p q),
    (∀ u, dag.nodes[p]'(Nat.lt_trans (dag.acyclic i hi p q heq).1 hi) ≠ .eps u) ∧
    (∀ u, dag.nodes[q]'(Nat.lt_trans (dag.acyclic i hi p q heq).2 hi) ≠ .eps u)

/-- Normalized concatenation: collapses trivial `Eps` children before hash-consing `concat p q`,
preserving both path semantics and `NoEpsChild`. -/
def smartConcat {V : Type*} [DecidableEq V] (dag : WitnessDAG V) (p q : ℕ)
    (hp : p < dag.nodes.length) (hq : q < dag.nodes.length) : WitnessDAG V × ℕ :=
  match dag.nodes[p], dag.nodes[q] with
  | .eps _, _ => (dag, q)
  | _, .eps _ => (dag, p)
  | _, _ => dag.intern (.concat p q) (fun _ _ h ↦ by cases h; exact ⟨hp, hq⟩)

/-- Source vertex denoted by DAG node `i`. -/
def src {V : Type*} (dag : WitnessDAG V) (i : ℕ) (hi : i < dag.nodes.length) : V :=
  match h : dag.nodes[i] with
  | .edge u _ => u
  | .eps u => u
  | .concat p q =>
    have hp_lt : p < i := (dag.acyclic i hi p q h).1
    dag.src p (Nat.lt_trans hp_lt hi)
termination_by i

/-- Target vertex denoted by DAG node `i`. -/
def dst {V : Type*} (dag : WitnessDAG V) (i : ℕ) (hi : i < dag.nodes.length) : V :=
  match h : dag.nodes[i] with
  | .edge _ v => v
  | .eps u => u
  | .concat p q =>
    have hq_lt : q < i := (dag.acyclic i hi p q h).2
    dag.dst q (Nat.lt_trans hq_lt hi)
termination_by i

theorem src_edge {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {u v : V} (hn : dag.nodes[i] = .edge u v) : dag.src i hi = u := by
  rw [src]; split <;> simp_all

theorem src_eps {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {u : V} (hn : dag.nodes[i] = .eps u) : dag.src i hi = u := by
  rw [src]; split <;> simp_all

theorem src_concat {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {p q : ℕ} (hn : dag.nodes[i] = .concat p q) :
    dag.src i hi = dag.src p (Nat.lt_trans (dag.acyclic i hi p q hn).1 hi) := by
  rw [src]; split
  · rename_i _ _ heq; rw [hn] at heq; cases heq
  · rename_i _ heq; rw [hn] at heq; cases heq
  · rename_i p' q' heq
    have hpq : p' = p ∧ q' = q := by
      have := heq.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
    rcases hpq with ⟨rfl, rfl⟩; rfl

theorem dst_edge {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {u v : V} (hn : dag.nodes[i] = .edge u v) : dag.dst i hi = v := by
  rw [dst]; split <;> simp_all

theorem dst_eps {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {u : V} (hn : dag.nodes[i] = .eps u) : dag.dst i hi = u := by
  rw [dst]; split <;> simp_all

theorem dst_concat {V : Type*} {dag : WitnessDAG V} {i : ℕ} (hi : i < dag.nodes.length)
    {p q : ℕ} (hn : dag.nodes[i] = .concat p q) :
    dag.dst i hi = dag.dst q (Nat.lt_trans (dag.acyclic i hi p q hn).2 hi) := by
  rw [dst]; split
  · rename_i _ _ heq; rw [hn] at heq; cases heq
  · rename_i _ heq; rw [hn] at heq; cases heq
  · rename_i p' q' heq
    have hpq : p' = p ∧ q' = q := by
      have := heq.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
    rcases hpq with ⟨rfl, rfl⟩; rfl

/-- Graph-compatibility invariant for a `WitnessDAG`: every `edge u v` exists in `G`, and
every `concat p q` joins matching endpoints (`dst p = src q`). -/
structure Valid {V T : Type*} (G : LabeledDigraph V T) (dag : WitnessDAG V) : Prop where
  /-- Every `edge u v` node denotes an actual directed edge in `G`. -/
  edge_valid : ∀ (i : ℕ) (hi : i < dag.nodes.length) (u v : V),
    dag.nodes[i] = .edge u v → (G.edgeLabel u v).isSome = true
  /-- Every `concat p q` node concatenates compatible endpoints `dst p = src q`. -/
  concat_valid : ∀ (i : ℕ) (hi : i < dag.nodes.length) (p q : ℕ)
    (h : dag.nodes[i] = .concat p q),
    dag.dst p (Nat.lt_trans (dag.acyclic i hi p q h).1 hi) =
      dag.src q (Nat.lt_trans (dag.acyclic i hi p q h).2 hi)

theorem size_empty (V : Type*) : (empty V).size = 0 := by rfl

theorem empty_valid {V T : Type*} (G : LabeledDigraph V T) : (empty V).Valid G := by
  exact ⟨fun _ hi _ _ _ ↦ absurd hi (Nat.not_lt_zero _),
    fun _ hi _ _ _ ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem empty_noEpsChild (V : Type*) : (empty V).NoEpsChild := by
  exact fun _ hi _ _ _ ↦ absurd hi (Nat.not_lt_zero _)

theorem src_prefix {V : Type*} {d₁ d₂ : WitnessDAG V} (hpre : d₁.nodes <+: d₂.nodes) :
    ∀ (i : ℕ) (hi : i < d₁.nodes.length),
      d₂.src i (Nat.lt_of_lt_of_le hi hpre.length_le) = d₁.src i hi
  | i, hi => by
    have hget : d₁.nodes[i] = d₂.nodes[i]'(Nat.lt_of_lt_of_le hi hpre.length_le) :=
      hpre.getElem hi
    match hn : d₁.nodes[i] with
    | .edge u v =>
      rw [src_edge hi hn, src_edge _ (hget.symm.trans hn)]
    | .eps u =>
      rw [src_eps hi hn, src_eps _ (hget.symm.trans hn)]
    | .concat p q =>
      have hp : p < i := (d₁.acyclic i hi p q hn).1
      rw [src_concat hi hn, src_concat _ (hget.symm.trans hn)]
      exact src_prefix hpre p (Nat.lt_trans hp hi)
termination_by i => i

theorem dst_prefix {V : Type*} {d₁ d₂ : WitnessDAG V} (hpre : d₁.nodes <+: d₂.nodes) :
    ∀ (i : ℕ) (hi : i < d₁.nodes.length),
      d₂.dst i (Nat.lt_of_lt_of_le hi hpre.length_le) = d₁.dst i hi
  | i, hi => by
    have hget : d₁.nodes[i] = d₂.nodes[i]'(Nat.lt_of_lt_of_le hi hpre.length_le) :=
      hpre.getElem hi
    match hn : d₁.nodes[i] with
    | .edge u v =>
      rw [dst_edge hi hn, dst_edge _ (hget.symm.trans hn)]
    | .eps u =>
      rw [dst_eps hi hn, dst_eps _ (hget.symm.trans hn)]
    | .concat p q =>
      have hq : q < i := (d₁.acyclic i hi p q hn).2
      rw [dst_concat hi hn, dst_concat _ (hget.symm.trans hn)]
      exact dst_prefix hpre q (Nat.lt_trans hq hi)
termination_by i => i

private def castPath {V T : Type*} {G : LabeledDigraph V T} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (π : LabeledPath G u₁ v₁) : LabeledPath G u₂ v₂ :=
  hu ▸ hv ▸ π

private theorem length_castPath {V T : Type*} {G : LabeledDigraph V T} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (π : LabeledPath G u₁ v₁) :
    (castPath hu hv π).length = π.length := by
  subst hu; subst hv; rfl

private theorem trace_castPath {V T : Type*} {G : LabeledDigraph V T} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (π : LabeledPath G u₁ v₁) :
    (castPath hu hv π).trace = π.trace := by
  subst hu; subst hv; rfl

/-- Mode (i) explicit witness path extracted from DAG node `i` (`main.tex:515-517`). -/
def extractPath {V T : Type*} {G : LabeledDigraph V T} {dag : WitnessDAG V}
    (hval : dag.Valid G) (i : ℕ) (hi : i < dag.nodes.length) :
    LabeledPath G (dag.src i hi) (dag.dst i hi) :=
  match hn : dag.nodes[i] with
  | .edge u v =>
    have hsrc : u = dag.src i hi := (src_edge hi hn).symm
    have hdst : v = dag.dst i hi := (dst_edge hi hn).symm
    have hsome : (G.edgeLabel u v).isSome = true := hval.edge_valid i hi u v hn
    have he : G.edgeLabel u v = some ((G.edgeLabel u v).get hsome) := (Option.some_get hsome).symm
    castPath hsrc hdst (LabeledPath.single he)
  | .eps u =>
    have hsrc : u = dag.src i hi := (src_eps hi hn).symm
    have hdst : u = dag.dst i hi := (dst_eps hi hn).symm
    castPath hsrc hdst (LabeledPath.nil u)
  | .concat p q =>
    have hp_lt : p < i := (dag.acyclic i hi p q hn).1
    have hq_lt : q < i := (dag.acyclic i hi p q hn).2
    have hp : p < dag.nodes.length := Nat.lt_trans hp_lt hi
    have hq : q < dag.nodes.length := Nat.lt_trans hq_lt hi
    have hsrc : dag.src p hp = dag.src i hi := (src_concat hi hn).symm
    have hdst : dag.dst q hq = dag.dst i hi := (dst_concat hi hn).symm
    have hmid : dag.src q hq = dag.dst p hp := (hval.concat_valid i hi p q hn).symm
    castPath hsrc hdst
      ((dag.extractPath hval p hp).append (castPath hmid rfl (dag.extractPath hval q hq)))
termination_by i

/-- Recursive step count of explicit path extraction from DAG node `i`. -/
def extractSteps {V T : Type*} {G : LabeledDigraph V T} {dag : WitnessDAG V}
    (hval : dag.Valid G) (i : ℕ) (hi : i < dag.nodes.length) : ℕ :=
  match hn : dag.nodes[i] with
  | .edge _ _ => 1
  | .eps _ => 1
  | .concat p q =>
    have hp_lt : p < i := (dag.acyclic i hi p q hn).1
    have hq_lt : q < i := (dag.acyclic i hi p q hn).2
    1 + dag.extractSteps hval p (Nat.lt_trans hp_lt hi) +
        dag.extractSteps hval q (Nat.lt_trans hq_lt hi)
termination_by i

private theorem extractPath_steps_inv {V T : Type*} {G : LabeledDigraph V T} {dag : WitnessDAG V}
    (hval : dag.Valid G) (hneps : dag.NoEpsChild) :
    ∀ (i : ℕ) (hi : i < dag.nodes.length),
      ((dag.extractPath hval i hi).length = 0 →
        (∃ u, dag.nodes[i] = .eps u) ∧ dag.extractSteps hval i hi = 1) ∧
      (1 ≤ (dag.extractPath hval i hi).length →
        dag.extractSteps hval i hi = 2 * (dag.extractPath hval i hi).length - 1)
  | i, hi => by
    match hn : dag.nodes[i] with
    | .edge u v =>
      have hlen : (dag.extractPath hval i hi).length = 1 := by
        rw [extractPath]; split
        · rw [length_castPath, LabeledPath.length_single]
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i _ _ h'; rw [hn] at h'; cases h'
      have hst : dag.extractSteps hval i hi = 1 := by
        rw [extractSteps]; split <;> simp_all
      exact ⟨fun h0 ↦ by omega, fun _ ↦ by omega⟩
    | .eps u =>
      have hlen : (dag.extractPath hval i hi).length = 0 := by
        rw [extractPath]; split
        · rename_i _ _ h'; rw [hn] at h'; cases h'
        · rw [length_castPath, LabeledPath.length_nil]
        · rename_i _ _ h'; rw [hn] at h'; cases h'
      have hst : dag.extractSteps hval i hi = 1 := by
        rw [extractSteps]; split <;> simp_all
      exact ⟨fun _ ↦ ⟨⟨u, rfl⟩, hst⟩, fun h1 ↦ by omega⟩
    | .concat p q =>
      have hp_lt : p < i := (dag.acyclic i hi p q hn).1
      have hq_lt : q < i := (dag.acyclic i hi p q hn).2
      have hp : p < dag.nodes.length := Nat.lt_trans hp_lt hi
      have hq : q < dag.nodes.length := Nat.lt_trans hq_lt hi
      have hlen : (dag.extractPath hval i hi).length =
          (dag.extractPath hval p hp).length + (dag.extractPath hval q hq).length := by
        conv_lhs => rw [extractPath]
        split
        · rename_i _ _ h'; rw [hn] at h'; cases h'
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i p' q' h'
          have hpq : p' = p ∧ q' = q := by
            have := h'.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
          rcases hpq with ⟨rfl, rfl⟩
          rw [length_castPath, LabeledPath.length_append, length_castPath]
      have hst : dag.extractSteps hval i hi =
          1 + dag.extractSteps hval p hp + dag.extractSteps hval q hq := by
        conv_lhs => rw [extractSteps]
        split
        · rename_i _ _ h'; rw [hn] at h'; cases h'
        · rename_i _ h'; rw [hn] at h'; cases h'
        · rename_i p' q' h'
          have hpq : p' = p ∧ q' = q := by
            have := h'.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
          rcases hpq with ⟨rfl, rfl⟩; rfl
      have ihp := extractPath_steps_inv hval hneps p hp
      have ihq := extractPath_steps_inv hval hneps q hq
      have hp1 : 1 ≤ (dag.extractPath hval p hp).length := by
        by_contra h0
        obtain ⟨⟨u, heps⟩, -⟩ := ihp.1 (by omega)
        exact (hneps i hi p q hn).1 u heps
      have hq1 : 1 ≤ (dag.extractPath hval q hq).length := by
        by_contra h0
        obtain ⟨⟨u, heps⟩, -⟩ := ihq.1 (by omega)
        exact (hneps i hi p q hn).2 u heps
      have hsp := ihp.2 hp1
      have hsq := ihq.2 hq1
      exact ⟨fun h0 ↦ by omega, fun _ ↦ by omega⟩
termination_by i => i

/-- Mode (i) output-linear extraction bound: for any `NoEpsChild` witness DAG, explicit path
extraction runs in `≤ 2 * |π| + 1` recursive steps (`main.tex:502,515-517`). -/
theorem extractSteps_le {V T : Type*} {G : LabeledDigraph V T} {dag : WitnessDAG V}
    (hval : dag.Valid G) (hneps : dag.NoEpsChild) (i : ℕ) (hi : i < dag.nodes.length) :
    dag.extractSteps hval i hi ≤ 2 * (dag.extractPath hval i hi).length + 1 := by
  have h := extractPath_steps_inv hval hneps i hi
  by_cases h0 : (dag.extractPath hval i hi).length = 0
  · obtain ⟨_, hs⟩ := h.1 h0; omega
  · have hs := h.2 (by omega); omega

theorem trace_extractPath_edge {V T : Type*} {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) {i : ℕ} (hi : i < dag.nodes.length)
    {u v : V} {a : T} (hn : dag.nodes[i] = .edge u v) (he : G.edgeLabel u v = some a) :
    (dag.extractPath hval i hi).trace = [a] := by
  rw [extractPath]
  split
  next u' v' h' =>
    have huv : u = u' ∧ v = v' := by
      have := hn.symm.trans h'; cases this; exact ⟨rfl, rfl⟩
    rcases huv with ⟨rfl, rfl⟩
    have ha : (G.edgeLabel u v).get (hval.edge_valid i hi u v h') = a := by
      have h1 := Option.some_get (hval.edge_valid i hi u v h')
      exact Option.some.inj (h1.trans he)
    rw [trace_castPath, LabeledPath.trace_single, ha]
  next _ h' => rw [hn] at h'; cases h'
  next _ _ h' => rw [hn] at h'; cases h'

theorem trace_extractPath_eps {V T : Type*} {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) {i : ℕ} (hi : i < dag.nodes.length)
    {u : V} (hn : dag.nodes[i] = .eps u) :
    (dag.extractPath hval i hi).trace = [] := by
  rw [extractPath]
  split
  next _ _ h' => rw [hn] at h'; cases h'
  next _ _ => rw [trace_castPath, LabeledPath.trace_nil]
  next _ _ h' => rw [hn] at h'; cases h'

theorem trace_extractPath_concat {V T : Type*} {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) {i : ℕ} (hi : i < dag.nodes.length)
    {p q : ℕ} (hn : dag.nodes[i] = .concat p q) :
    (dag.extractPath hval i hi).trace =
      (dag.extractPath hval p (Nat.lt_trans (dag.acyclic i hi p q hn).1 hi)).trace ++
      (dag.extractPath hval q (Nat.lt_trans (dag.acyclic i hi p q hn).2 hi)).trace := by
  conv_lhs => rw [extractPath]
  split
  next _ _ h' => rw [hn] at h'; cases h'
  next _ h' => rw [hn] at h'; cases h'
  next p' q' h' =>
    have hpq : p' = p ∧ q' = q := by
      have := h'.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
    rcases hpq with ⟨rfl, rfl⟩
    rw [trace_castPath, LabeledPath.trace_append, trace_castPath]

theorem trace_extractPath_prefix {V T : Type*} {G : LabeledDigraph V T}
    {d₁ d₂ : WitnessDAG V} (hval₁ : d₁.Valid G) (hval₂ : d₂.Valid G)
    (hpre : d₁.nodes <+: d₂.nodes) :
    ∀ (i : ℕ) (hi : i < d₁.nodes.length),
      (d₂.extractPath hval₂ i (Nat.lt_of_lt_of_le hi hpre.length_le)).trace =
        (d₁.extractPath hval₁ i hi).trace
  | i, hi => by
    have hget : d₁.nodes[i] = d₂.nodes[i]'(Nat.lt_of_lt_of_le hi hpre.length_le) :=
      hpre.getElem hi
    match hn : d₁.nodes[i] with
    | .edge u v =>
      have hsome := hval₁.edge_valid i hi u v hn
      have he : G.edgeLabel u v = some ((G.edgeLabel u v).get hsome) := (Option.some_get hsome).symm
      rw [trace_extractPath_edge hval₁ hi hn he,
          trace_extractPath_edge hval₂ _ (hget.symm.trans hn) he]
    | .eps u =>
      rw [trace_extractPath_eps hval₁ hi hn,
          trace_extractPath_eps hval₂ _ (hget.symm.trans hn)]
    | .concat p q =>
      have hp : p < i := (d₁.acyclic i hi p q hn).1
      have hq : q < i := (d₁.acyclic i hi p q hn).2
      rw [trace_extractPath_concat hval₁ hi hn,
          trace_extractPath_concat hval₂ _ (hget.symm.trans hn),
          trace_extractPath_prefix hval₁ hval₂ hpre p (Nat.lt_trans hp hi),
          trace_extractPath_prefix hval₁ hval₂ hpre q (Nat.lt_trans hq hi)]
termination_by i => i

/-! ### Preservation theorems for `intern` and `smartConcat` -/

theorem intern_edge_valid {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) (hneps : dag.NoEpsChild)
    {u v : V} {a : T} (he : G.edgeLabel u v = some a) :
    let res := dag.intern (.edge u v) (fun _ _ h ↦ by cases h)
    ∃ (hval' : res.1.Valid G),
      res.1.NoEpsChild ∧ dag.nodes <+: res.1.nodes ∧ res.1.size ≤ dag.size + 1 ∧
      ∃ hr : res.2 < res.1.nodes.length,
        res.1.src res.2 hr = u ∧ res.1.dst res.2 hr = v ∧
        (res.1.extractPath hval' res.2 hr).trace = [a] := by
  obtain ⟨hpre, hsz, ⟨hr, hget⟩, hnew⟩ := dag.intern_spec (.edge u v) (fun _ _ h ↦ by cases h)
  have hval' : (dag.intern (.edge u v) (fun _ _ h ↦ by cases h)).1.Valid G := by
    refine ⟨?_, ?_⟩
    · intro i hi u' v' hn
      by_cases hlt : i < dag.nodes.length
      · exact hval.edge_valid i hlt u' v' ((hpre.getElem hlt).trans hn)
      · have hne := (hnew i hi hlt).symm.trans hn
        cases hne; simp [he]
    · intro i hi p q hn
      by_cases hlt : i < dag.nodes.length
      · have hn₁ := (hpre.getElem hlt).trans hn
        rw [dst_prefix hpre, src_prefix hpre]
        exact hval.concat_valid i hlt p q hn₁
      · have hne := (hnew i hi hlt).symm.trans hn; cases hne
  have hneps' : (dag.intern (.edge u v) (fun _ _ h ↦ by cases h)).1.NoEpsChild := by
    intro i hi p q hn
    by_cases hlt : i < dag.nodes.length
    · have hn₁ := (hpre.getElem hlt).trans hn
      have hp := Nat.lt_trans (dag.acyclic i hlt p q hn₁).1 hlt
      have hq := Nat.lt_trans (dag.acyclic i hlt p q hn₁).2 hlt
      refine ⟨fun w hew ↦ (hneps i hlt p q hn₁).1 w ((hpre.getElem hp).trans hew),
              fun w hew ↦ (hneps i hlt p q hn₁).2 w ((hpre.getElem hq).trans hew)⟩
    · have hne := (hnew i hi hlt).symm.trans hn; cases hne
  refine ⟨hval', hneps', hpre, hsz, hr, src_edge hr hget, dst_edge hr hget,
    trace_extractPath_edge hval' hr hget he⟩

theorem intern_eps_valid {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) (hneps : dag.NoEpsChild) (u : V) :
    let res := dag.intern (.eps u) (fun _ _ h ↦ by cases h)
    ∃ (hval' : res.1.Valid G),
      res.1.NoEpsChild ∧ dag.nodes <+: res.1.nodes ∧ res.1.size ≤ dag.size + 1 ∧
      ∃ hr : res.2 < res.1.nodes.length,
        res.1.src res.2 hr = u ∧ res.1.dst res.2 hr = u ∧
        (res.1.extractPath hval' res.2 hr).trace = [] := by
  obtain ⟨hpre, hsz, ⟨hr, hget⟩, hnew⟩ := dag.intern_spec (.eps u) (fun _ _ h ↦ by cases h)
  have hval' : (dag.intern (.eps u) (fun _ _ h ↦ by cases h)).1.Valid G := by
    refine ⟨?_, ?_⟩
    · intro i hi u' v' hn
      by_cases hlt : i < dag.nodes.length
      · exact hval.edge_valid i hlt u' v' ((hpre.getElem hlt).trans hn)
      · have hne := (hnew i hi hlt).symm.trans hn; cases hne
    · intro i hi p q hn
      by_cases hlt : i < dag.nodes.length
      · have hn₁ := (hpre.getElem hlt).trans hn
        rw [dst_prefix hpre, src_prefix hpre]
        exact hval.concat_valid i hlt p q hn₁
      · have hne := (hnew i hi hlt).symm.trans hn; cases hne
  have hneps' : (dag.intern (.eps u) (fun _ _ h ↦ by cases h)).1.NoEpsChild := by
    intro i hi p q hn
    by_cases hlt : i < dag.nodes.length
    · have hn₁ := (hpre.getElem hlt).trans hn
      have hp := Nat.lt_trans (dag.acyclic i hlt p q hn₁).1 hlt
      have hq := Nat.lt_trans (dag.acyclic i hlt p q hn₁).2 hlt
      refine ⟨fun w hew ↦ (hneps i hlt p q hn₁).1 w ((hpre.getElem hp).trans hew),
              fun w hew ↦ (hneps i hlt p q hn₁).2 w ((hpre.getElem hq).trans hew)⟩
    · have hne := (hnew i hi hlt).symm.trans hn; cases hne
  refine ⟨hval', hneps', hpre, hsz, hr, src_eps hr hget, dst_eps hr hget,
    trace_extractPath_eps hval' hr hget⟩

private theorem intern_concat_valid {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) (hneps : dag.NoEpsChild)
    {p q : ℕ} (hp : p < dag.nodes.length) (hq : q < dag.nodes.length)
    (hmid : dag.dst p hp = dag.src q hq)
    (hp_ne : ∀ u, dag.nodes[p] ≠ .eps u) (hq_ne : ∀ u, dag.nodes[q] ≠ .eps u) :
    let res := dag.intern (.concat p q) (fun _ _ h ↦ by cases h; exact ⟨hp, hq⟩)
    ∃ (hval' : res.1.Valid G),
      res.1.NoEpsChild ∧ dag.nodes <+: res.1.nodes ∧ res.1.size ≤ dag.size + 1 ∧
      ∃ hr : res.2 < res.1.nodes.length,
        res.1.src res.2 hr = dag.src p hp ∧ res.1.dst res.2 hr = dag.dst q hq ∧
        (res.1.extractPath hval' res.2 hr).trace =
          (dag.extractPath hval p hp).trace ++ (dag.extractPath hval q hq).trace := by
  obtain ⟨hpre, hsz, ⟨hr, hget⟩, hnew⟩ := dag.intern_spec (.concat p q)
    (fun _ _ h ↦ by cases h; exact ⟨hp, hq⟩)
  have hval' : (dag.intern (.concat p q) (fun _ _ h ↦ by cases h; exact ⟨hp, hq⟩)).1.Valid G := by
    refine ⟨?_, ?_⟩
    · intro i hi u' v' hn
      by_cases hlt : i < dag.nodes.length
      · exact hval.edge_valid i hlt u' v' ((hpre.getElem hlt).trans hn)
      · have hne := (hnew i hi hlt).symm.trans hn; cases hne
    · intro i hi p' q' hn
      by_cases hlt : i < dag.nodes.length
      · have hn₁ := (hpre.getElem hlt).trans hn
        rw [dst_prefix hpre, src_prefix hpre]
        exact hval.concat_valid i hlt p' q' hn₁
      · have hne := (hnew i hi hlt).symm.trans hn; cases hne
        rw [dst_prefix hpre, src_prefix hpre]; exact hmid
  have hneps' :
      (dag.intern (.concat p q) (fun _ _ h ↦ by cases h; exact ⟨hp, hq⟩)).1.NoEpsChild := by
    intro i hi p' q' hn
    by_cases hlt : i < dag.nodes.length
    · have hn₁ := (hpre.getElem hlt).trans hn
      have hp' := Nat.lt_trans (dag.acyclic i hlt p' q' hn₁).1 hlt
      have hq' := Nat.lt_trans (dag.acyclic i hlt p' q' hn₁).2 hlt
      refine ⟨fun w hew ↦ (hneps i hlt p' q' hn₁).1 w ((hpre.getElem hp').trans hew),
              fun w hew ↦ (hneps i hlt p' q' hn₁).2 w ((hpre.getElem hq').trans hew)⟩
    · have hne := (hnew i hi hlt).symm.trans hn; cases hne
      exact ⟨fun w hew ↦ hp_ne w ((hpre.getElem hp).trans hew),
             fun w hew ↦ hq_ne w ((hpre.getElem hq).trans hew)⟩
  refine ⟨hval', hneps', hpre, hsz, hr, ?_, ?_, ?_⟩
  · rw [src_concat hr hget, src_prefix hpre p hp]
  · rw [dst_concat hr hget, dst_prefix hpre q hq]
  · rw [trace_extractPath_concat hval' hr hget,
        trace_extractPath_prefix hval hval' hpre p hp,
        trace_extractPath_prefix hval hval' hpre q hq]

theorem smartConcat_valid {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) (hneps : dag.NoEpsChild)
    {p q : ℕ} (hp : p < dag.nodes.length) (hq : q < dag.nodes.length)
    (hmid : dag.dst p hp = dag.src q hq) :
    let res := dag.smartConcat p q hp hq
    ∃ (hval' : res.1.Valid G),
      res.1.NoEpsChild ∧ dag.nodes <+: res.1.nodes ∧ res.1.size ≤ dag.size + 1 ∧
      ∃ hr : res.2 < res.1.nodes.length,
        res.1.src res.2 hr = dag.src p hp ∧ res.1.dst res.2 hr = dag.dst q hq ∧
        (res.1.extractPath hval' res.2 hr).trace =
          (dag.extractPath hval p hp).trace ++ (dag.extractPath hval q hq).trace := by
  unfold smartConcat
  split
  next u hnp =>
    have hpsrc : dag.src p hp = u := src_eps hp hnp
    have hpdst : dag.dst p hp = u := dst_eps hp hnp
    have hptr : (dag.extractPath hval p hp).trace = [] := trace_extractPath_eps hval hp hnp
    refine ⟨hval, hneps, List.prefix_refl _, Nat.le_succ _, hq, ?_, rfl, by simp [hptr]⟩
    rw [← hmid, hpdst, hpsrc]
  next u hnq _ =>
    have hqsrc : dag.src q hq = u := src_eps hq hnq
    have hqdst : dag.dst q hq = u := dst_eps hq hnq
    have hqtr : (dag.extractPath hval q hq).trace = [] := trace_extractPath_eps hval hq hnq
    refine ⟨hval, hneps, List.prefix_refl _, Nat.le_succ _, hp, rfl, ?_, by simp [hqtr]⟩
    rw [hmid, hqsrc, hqdst]
  next hnp hnq =>
    exact intern_concat_valid hval hneps hp hq hmid
      (fun u h ↦ hnp u h) (fun u h ↦ hnq u h)

/-! ### Algorithm 4: Compressed trace output (`EmitSLP`, `main.tex:519-543`) -/

/-- The sub-DAG `D_r` of node indices reachable from root `r` (in topological order `≤ r`). -/
def reachableNodes {V : Type*} (dag : WitnessDAG V) (r : ℕ) (hr : r < dag.nodes.length) :
    Finset ℕ :=
  match h : dag.nodes[r] with
  | .edge _ _ => {r}
  | .eps _ => {r}
  | .concat p q =>
    have hp_lt : p < r := (dag.acyclic r hr p q h).1
    have hq_lt : q < r := (dag.acyclic r hr p q h).2
    insert r (dag.reachableNodes p (Nat.lt_trans hp_lt hr) ∪
              dag.reachableNodes q (Nat.lt_trans hq_lt hr))
termination_by r

theorem reachableNodes_edge {V : Type*} {dag : WitnessDAG V} {r : ℕ} (hr : r < dag.nodes.length)
    {u v : V} (hn : dag.nodes[r] = .edge u v) : dag.reachableNodes r hr = {r} := by
  rw [reachableNodes]; split <;> simp_all

theorem reachableNodes_eps {V : Type*} {dag : WitnessDAG V} {r : ℕ} (hr : r < dag.nodes.length)
    {u : V} (hn : dag.nodes[r] = .eps u) : dag.reachableNodes r hr = {r} := by
  rw [reachableNodes]; split <;> simp_all

theorem reachableNodes_concat {V : Type*} {dag : WitnessDAG V} {r : ℕ}
    (hr : r < dag.nodes.length) {p q : ℕ} (hn : dag.nodes[r] = .concat p q) :
    dag.reachableNodes r hr =
      insert r (dag.reachableNodes p (Nat.lt_trans (dag.acyclic r hr p q hn).1 hr) ∪
                dag.reachableNodes q (Nat.lt_trans (dag.acyclic r hr p q hn).2 hr)) := by
  rw [reachableNodes]; split
  · rename_i _ _ heq; rw [hn] at heq; cases heq
  · rename_i _ heq; rw [hn] at heq; cases heq
  · rename_i p' q' heq
    have hpq : p' = p ∧ q' = q := by
      have := heq.symm.trans hn; cases this; exact ⟨rfl, rfl⟩
    rcases hpq with ⟨rfl, rfl⟩; rfl

theorem mem_reachableNodes_self {V : Type*} (dag : WitnessDAG V) (r : ℕ)
    (hr : r < dag.nodes.length) : r ∈ dag.reachableNodes r hr := by
  match hn : dag.nodes[r] with
  | .edge _ _ => rw [reachableNodes_edge hr hn]; simp
  | .eps _ => rw [reachableNodes_eps hr hn]; simp
  | .concat _ _ => rw [reachableNodes_concat hr hn]; simp

theorem reachableNodes_le {V : Type*} (dag : WitnessDAG V) :
    ∀ (r : ℕ) (hr : r < dag.nodes.length) (x : ℕ),
      x ∈ dag.reachableNodes r hr → x ≤ r
  | r, hr, x, hx => by
    match hn : dag.nodes[r] with
    | .edge _ _ =>
      rw [reachableNodes_edge hr hn, Finset.mem_singleton] at hx; omega
    | .eps _ =>
      rw [reachableNodes_eps hr hn, Finset.mem_singleton] at hx; omega
    | .concat p q =>
      have hp : p < r := (dag.acyclic r hr p q hn).1
      have hq : q < r := (dag.acyclic r hr p q hn).2
      rw [reachableNodes_concat hr hn, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxp | hxq
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt
          (reachableNodes_le dag p (Nat.lt_trans hp hr) x hxp) hp)
      · exact le_of_lt (lt_of_le_of_lt
          (reachableNodes_le dag q (Nat.lt_trans hq hr) x hxq) hq)
termination_by r => r

theorem reachableNodes_closed {V : Type*} (dag : WitnessDAG V) :
    ∀ (r : ℕ) (hr : r < dag.nodes.length) (x : ℕ) (hx : x ∈ dag.reachableNodes r hr)
      (p q : ℕ),
      dag.nodes[x]'(Nat.lt_of_le_of_lt (dag.reachableNodes_le r hr x hx) hr) = .concat p q →
      p ∈ dag.reachableNodes r hr ∧ q ∈ dag.reachableNodes r hr
  | r, hr, x, hx, p, q, hget => by
    match hn : dag.nodes[r] with
    | .edge _ _ =>
      rw [reachableNodes_edge hr hn, Finset.mem_singleton] at hx
      subst hx; rw [hn] at hget; cases hget
    | .eps _ =>
      rw [reachableNodes_eps hr hn, Finset.mem_singleton] at hx
      subst hx; rw [hn] at hget; cases hget
    | .concat p₀ q₀ =>
      have hp₀ : p₀ < r := (dag.acyclic r hr p₀ q₀ hn).1
      have hq₀ : q₀ < r := (dag.acyclic r hr p₀ q₀ hn).2
      have hsub_p : dag.reachableNodes p₀ (Nat.lt_trans hp₀ hr) ⊆ dag.reachableNodes r hr := by
        intro z hz; rw [reachableNodes_concat hr hn]; simp [hz]
      have hsub_q : dag.reachableNodes q₀ (Nat.lt_trans hq₀ hr) ⊆ dag.reachableNodes r hr := by
        intro z hz; rw [reachableNodes_concat hr hn]; simp [hz]
      rw [reachableNodes_concat hr hn, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hxp | hxq
      · have heq : p₀ = p ∧ q₀ = q := by
          have := hn.symm.trans hget; cases this; exact ⟨rfl, rfl⟩
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨hsub_p (dag.mem_reachableNodes_self p₀ _),
               hsub_q (dag.mem_reachableNodes_self q₀ _)⟩
      · obtain ⟨hp', hq'⟩ := reachableNodes_closed dag p₀ (Nat.lt_trans hp₀ hr) x hxp p q hget
        exact ⟨hsub_p hp', hsub_p hq'⟩
      · obtain ⟨hp', hq'⟩ := reachableNodes_closed dag q₀ (Nat.lt_trans hq₀ hr) x hxq p q hget
        exact ⟨hsub_q hp', hsub_q hq'⟩
termination_by r => r

private def slpRuleFor {V T : Type*} (G : LabeledDigraph V T) (dag : WitnessDAG V)
    (hval : dag.Valid G) (r : ℕ) (hr : r < dag.nodes.length)
    (x : { x : ℕ // x ∈ dag.reachableNodes r hr }) :
    ContextFreeRule T { x : ℕ // x ∈ dag.reachableNodes r hr } :=
  match hn : dag.nodes[x.1]'(Nat.lt_of_le_of_lt (dag.reachableNodes_le r hr x.1 x.2) hr) with
  | .edge u v =>
    ⟨x, [.terminal ((G.edgeLabel u v).get
      (hval.edge_valid x.1 (Nat.lt_of_le_of_lt (dag.reachableNodes_le r hr x.1 x.2) hr) u v hn))]⟩
  | .eps _ => ⟨x, []⟩
  | .concat p q =>
    ⟨x, [.nonterminal ⟨p, (dag.reachableNodes_closed r hr x.1 x.2 p q hn).1⟩,
         .nonterminal ⟨q, (dag.reachableNodes_closed r hr x.1 x.2 p q hn).2⟩]⟩

/-- **Algorithm 4 (`EmitSLP`, `main.tex:529-543`)**: emits a straight-line program (as a Mathlib
`ContextFreeGrammar T`) over nonterminals `{ x // x ∈ D_r }` generating the exact trace of
root `r`. -/
def emitSLP {V T : Type*} [DecidableEq T] (G : LabeledDigraph V T) (dag : WitnessDAG V)
    (hval : dag.Valid G) (r : ℕ) (hr : r < dag.nodes.length) : ContextFreeGrammar T where
  NT := { x : ℕ // x ∈ dag.reachableNodes r hr }
  initial := ⟨r, dag.mem_reachableNodes_self r hr⟩
  rules := (dag.reachableNodes r hr).attach.image (slpRuleFor G dag hval r hr)

/-- Step count of Algorithm 4 (`EmitSLP`): one rule emitted per node in `D_r`. -/
@[expose] def emitSLPSteps {V : Type*} (dag : WitnessDAG V) (r : ℕ)
    (hr : r < dag.nodes.length) : ℕ :=
  (dag.reachableNodes r hr).card

private theorem slpRuleFor_input {V T : Type*} (G : LabeledDigraph V T) (dag : WitnessDAG V)
    (hval : dag.Valid G) (r : ℕ) (hr : r < dag.nodes.length)
    (x : { x : ℕ // x ∈ dag.reachableNodes r hr }) :
    (slpRuleFor G dag hval r hr x).input = x := by
  dsimp only [slpRuleFor]; split <;> rfl

/-- Exact production count of `emitSLP`: `|P_SLP| = |D_r|`. -/
theorem emitSLP_numProductions {V T : Type*} [DecidableEq T] (G : LabeledDigraph V T)
    (dag : WitnessDAG V) (hval : dag.Valid G) (r : ℕ) (hr : r < dag.nodes.length) :
    numProductions (dag.emitSLP G hval r hr) = (dag.reachableNodes r hr).card := by
  rw [numProductions_eq_card]
  unfold emitSLP
  dsimp only
  rw [Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro x y h
    have := congrArg ContextFreeRule.input h
    rwa [slpRuleFor_input, slpRuleFor_input] at this

private theorem eq_of_derivesIn_zero {T : Type*} {g : ContextFreeGrammar T}
    {s t : List (Symbol T g.NT)} (h : DerivesIn g 0 s t) : s = t := by
  cases h; rfl

private theorem emitSLP_derives_iff {V T : Type*} [DecidableEq T] {G : LabeledDigraph V T}
    {dag : WitnessDAG V} (hval : dag.Valid G) {r : ℕ} (hr : r < dag.nodes.length) :
    ∀ (x : ℕ) (hx : x ∈ dag.reachableNodes r hr) (w : List T),
      (dag.emitSLP G hval r hr).Derives [.nonterminal ⟨x, hx⟩] (w.map .terminal) ↔
        w = (dag.extractPath hval x
          (Nat.lt_of_le_of_lt (dag.reachableNodes_le r hr x hx) hr)).trace
  | x, hx, w => by
    have hxlt : x < dag.nodes.length := Nat.lt_of_le_of_lt (dag.reachableNodes_le r hr x hx) hr
    have hunique : ∀ rule ∈ (dag.emitSLP G hval r hr).rules,
        rule.input = ⟨x, hx⟩ → rule = slpRuleFor G dag hval r hr ⟨x, hx⟩ := by
      intro rule hrm hin
      unfold emitSLP at hrm
      rcases Finset.mem_image.mp hrm with ⟨y, -, rfl⟩
      rw [slpRuleFor_input] at hin
      subst hin; rfl
    have hmem_self : slpRuleFor G dag hval r hr ⟨x, hx⟩ ∈ (dag.emitSLP G hval r hr).rules := by
      unfold emitSLP
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    constructor
    · intro hder
      obtain ⟨k, hk⟩ := DerivesIn.of_derives hder
      cases k with
      | zero =>
        exfalso
        have heq := eq_of_derivesIn_zero hk
        cases w <;> simp at heq
      | succ k' =>
        cases hk with
        | head hp hrest =>
          obtain ⟨rule, hrm, hin, hout⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
          have hreq := hunique rule hrm hin
          subst hreq hout
          dsimp only [slpRuleFor] at hrest
          split at hrest
          next u v hn =>
            have hsome := hval.edge_valid x hxlt u v hn
            set a := (G.edgeLabel u v).get hsome
            have he : G.edgeLabel u v = some a := (Option.some_get hsome).symm
            have hmap :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hrest.to_derives
            have hw : w = [a] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
            rw [hw, trace_extractPath_edge hval hxlt hn he]
          next u hn =>
            have hmap :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hrest.to_derives
            have hw : w = [] :=
              List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
            rw [hw, trace_extractPath_eps hval hxlt hn]
          next p q hn =>
            have hp_lt : p < x := (dag.acyclic x hxlt p q hn).1
            have hq_lt : q < x := (dag.acyclic x hxlt p q hn).2
            have hcl := dag.reachableNodes_closed r hr x hx p q hn
            have hrest' : DerivesIn (dag.emitSLP G hval r hr) k'
                ([.nonterminal ⟨p, hcl.1⟩] ++ [.nonterminal ⟨q, hcl.2⟩])
                (w.map .terminal) := hrest
            obtain ⟨k₁, k₂, s₁, s₂, -, hs₁, hs₂, h12⟩ := DerivesIn.append_split hrest'
            obtain ⟨w₁, w₂, htr, rfl, rfl⟩ := List.map_eq_append_iff.mp h12
            have hw₁ := (emitSLP_derives_iff hval hr p hcl.1 w₁).mp hs₁.to_derives
            have hw₂ := (emitSLP_derives_iff hval hr q hcl.2 w₂).mp hs₂.to_derives
            rw [htr, hw₁, hw₂, trace_extractPath_concat hval hxlt hn]
    · intro hw
      subst hw
      have hp : (dag.emitSLP G hval r hr).Produces [.nonterminal ⟨x, hx⟩]
          (slpRuleFor G dag hval r hr ⟨x, hx⟩).output :=
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨_, hmem_self, slpRuleFor_input G dag hval r hr ⟨x, hx⟩, rfl⟩
      dsimp only [slpRuleFor] at hp
      split at hp
      next u v hn =>
        have hsome := hval.edge_valid x hxlt u v hn
        set a := (G.edgeLabel u v).get hsome
        have he : G.edgeLabel u v = some a := (Option.some_get hsome).symm
        rw [trace_extractPath_edge hval hxlt hn he]
        exact ContextFreeGrammar.Produces.single hp
      next u hn =>
        rw [trace_extractPath_eps hval hxlt hn]
        exact ContextFreeGrammar.Produces.single hp
      next p q hn =>
        have hp_lt : p < x := (dag.acyclic x hxlt p q hn).1
        have hq_lt : q < x := (dag.acyclic x hxlt p q hn).2
        have hcl := dag.reachableNodes_closed r hr x hx p q hn
        have h1 := (emitSLP_derives_iff hval hr p hcl.1 _).mpr rfl
        have h2 := (emitSLP_derives_iff hval hr q hcl.2 _).mpr rfl
        rw [trace_extractPath_concat hval hxlt hn, List.map_append]
        exact hp.trans_derives (ContextFreeGrammar.Derives.append h1 h2)
termination_by x => x

/-- Correctness of Algorithm 4 (`EmitSLP`, `main.tex:524-543`): the emitted straight-line
program generates the exact singleton language `{(dag.extractPath hval r hr).trace}`. -/
theorem emitSLP_language {V T : Type*} [DecidableEq T] (G : LabeledDigraph V T)
    (dag : WitnessDAG V) (hval : dag.Valid G) (r : ℕ) (hr : r < dag.nodes.length) :
    (dag.emitSLP G hval r hr).language = {(dag.extractPath hval r hr).trace} := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (dag.emitSLP G hval r hr).Derives [.nonterminal ⟨r, dag.mem_reachableNodes_self r hr⟩]
    (w.map .terminal) ↔ w = (dag.extractPath hval r hr).trace
  exact emitSLP_derives_iff hval hr r (dag.mem_reachableNodes_self r hr) w

end WitnessDAG

end

end Papers.arxiv_2602_23401
