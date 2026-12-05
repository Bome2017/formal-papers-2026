module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.Defs
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith

/-!
# Encoded graph, elimination-forest, and weighted-matching instances

This file defines the canonical Turing-machine input types and binary encodings used for the
algorithmic theorems of Kratsch (`arXiv:2603.24492`):

* `ElimForestInput` pairs an undirected graph `Cslib.Complexity.UGraphInstance` with a parent
  array `parent : List ℕ` (encoded in binary via `encList encNat`), together with
  `ElimForestInput.IsValid` bridging 1-to-1 to `EliminationForest graph.graph`.
* `WdpmInput` packages an `ElimForestInput`, an edge-weight matrix `weights : List ℕ`, a target
  weight `targetWeight : ℕ`, and a vertex count `targetVerts : ℕ`, all in binary `encNat`.
* Polynomial-time Turing machine certificates (`ComputableInPolyTime`) for reading and constructing
  `Cslib.Complexity.UGraphInstance` values, as well as computing children, roots, ancestor lists,
  back-edge neighbors, and exact elimination-forest depth `tauEst`.

## Main definitions

* `Papers.arxiv_2603_24492.ElimForestInput`, `encElimForestInput`, `ElimForestInput.IsValid`,
  `ElimForestInput.elimForest`, `ElimForestInput.ofElimForest`.
* `Papers.arxiv_2603_24492.WdpmInput`, `encWdpmInput`, `rawEdgeWeight`, `WdpmInput.edgeWeightFn`.
* `Papers.arxiv_2603_24492.parentStep`, `childrenList`, `rootsList`, `ancIterList`,
  `backNeighbors`, `distEst`, `tauEst`.

## Main results

* `Papers.arxiv_2603_24492.ugraphN_polyTime`, `ugraphAdjN_polyTime`, `ugraphBuild_polyTime`:
  polynomial-time accessors and constructor for `Cslib.Complexity.UGraphInstance`.
* `Papers.arxiv_2603_24492.mem_childrenList_iff`, `mem_rootsList_iff`,
  `mem_backNeighbors_iff`, `tauEst_eq_depth`: exact semantic agreement on valid elimination
  forests.
* `Papers.arxiv_2603_24492.childrenList_polyTime`, `rootsList_polyTime`,
  `backNeighbors_polyTime`, `tauEst_polyTime`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-time accessors and constructors for `UGraphInstance` -/

/-- Helper: `idxOf false` on `List.replicate n true ++ false :: rest` equals `n`. -/
private theorem idxOf_false_replicate_true_append_false (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).idxOf false = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide)]
    simpa using congrArg Nat.succ ih

theorem ugraphN_eq_idxOf_false (G : UGraphInstance) :
    G.n = G.encode.idxOf false := by
  change G.n = (List.replicate G.n true ++ false :: adjacencyMatrix G.adj).idxOf false
  exact (idxOf_false_replicate_true_append_false G.n _).symm

/-- Reading the number of vertices `G.n` of an encoded `UGraphInstance` in unary is poly-time. -/
theorem ugraphN_polyTime :
    ComputableInPolyTime (fun G : UGraphInstance => G.n) encUGraph encUnary := by
  have hcode : ComputableInPolyTime (fun G : UGraphInstance => G.encode) encUGraph encBits :=
    of_eq fun _ => rfl
  have hlist : ComputableInPolyTime (fun G : UGraphInstance => G.encode)
      encUGraph (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hcode
  have hidx : ComputableInPolyTime (fun G : UGraphInstance => G.encode.idxOf false)
      encUGraph encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  exact hidx.of_enc_eq fun G => congrArg encUnary (ugraphN_eq_idxOf_false G)

/-- Reading `G.adjN u v` for unary `u, v` from an encoded `UGraphInstance` is poly-time. -/
theorem ugraphAdjN_polyTime :
    ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.1.adjN q.2.1 q.2.2)
      (encPair encUGraph (encPair encUnary encUnary)) encBool := by
  let enc := encPair encUGraph (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.1) enc encUGraph :=
    fst _ _
  have hcode : ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.1.encode) enc encBits :=
    (of_eq (encIn := encUGraph) (encOut := encBits) fun _ => rfl).comp hG
  have hn : ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.1.n) enc encUnary :=
    ugraphN_polyTime.comp hG
  have hu : ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.2.1) enc encUnary :=
    (snd _ _).fst'
  have hv : ComputableInPolyTime (fun q : UGraphInstance × (ℕ × ℕ) => q.2.2) enc encUnary :=
    (snd _ _).snd'
  have hltU := unary_lt' hu hn
  have hltV := unary_lt' hv hn
  have hpos : ComputableInPolyTime
      (fun q : UGraphInstance × (ℕ × ℕ) => q.1.n + 1 + (q.2.1 * q.1.n + q.2.2)) enc encUnary :=
    unary_add.comp ((unary_add.comp (hn.prod (const 1))).prod
      (unary_add.comp ((unary_mul.comp (hu.prod hn)).prod hv)))
  have hbit := bitsGetDWithInput hcode hpos false
  have hfull := bool_and' (bool_and' hltU hltV) hbit
  refine hfull.of_enc_eq fun ⟨G, u, v⟩ => congrArg encBool ?_
  dsimp only [UGraphInstance.adjN]
  by_cases h : u < G.n ∧ v < G.n
  · rw [dite_eq_left h]
    have hget := G.getElem?_encode_matrix h.1 h.2
    rw [List.getD_eq_getElem?_getD, hget]
    simp [h.1, h.2]
  · rw [dite_eq_right h]
    have hbf : (decide (u < G.n) && decide (v < G.n)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [hbf]

/-- Constructing a `UGraphInstance` from a unary vertex count and a poly-time adjacency predicate
is polynomial-time into `encUGraph`. -/
theorem ugraphBuild_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → UGraphInstance} {g : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime (fun x => (f x).n) encIn encUnary)
    (hg : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => g q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encBool)
    (hspec : ∀ x (u v : Fin (f x).n), (f x).adj u v = g x u.1 v.1) :
    ComputableInPolyTime f encIn encUGraph := by
  have hhead : ComputableInPolyTime (fun x => List.replicate (f x).n true) encIn encBits :=
    (bits_encList_polyTime encBool).2.comp (replicate hn (const true))
  have hmatList : ComputableInPolyTime
      (fun x => (List.range (f x).n).flatMap fun u => (List.range (f x).n).map (g x u))
      encIn (encList encBool) := by
    apply flatMapWithInput (range.comp hn)
    apply mapWithInput (range.comp (hn.comp (fst encIn encUnary)))
    exact hg
  have hmatBits : ComputableInPolyTime
      (fun x => (List.range (f x).n).flatMap fun u => (List.range (f x).n).map (g x u))
      encIn encBits :=
    (bits_encList_polyTime encBool).2.comp hmatList
  have hfull : ComputableInPolyTime
      (fun x => List.replicate (f x).n true ++
        (false :: ((List.range (f x).n).flatMap fun u => (List.range (f x).n).map (g x u))))
      encIn encBits :=
    bitsAppend hhead (bitsCons (const false) hmatBits)
  refine hfull.of_enc_eq fun x => ?_
  rw [encUGraph_apply, UGraphInstance.encode, DigraphInstance.encode]
  change List.replicate (f x).n true ++ false :: adjacencyMatrix (f x).adj = _
  rw [adjacencyMatrix_eq_flatMap (f x).adj (g x) (hspec x)]
  rfl

/-- Computable decidability of adjacency for an encoded `UGraphInstance`. -/
@[expose, instance_reducible]
def ugraphDecidableAdj (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (G.adj a b = true))

/-! ### Encoded elimination-forest and weighted-matching instances -/

/-- An undirected graph paired with a parent array `parent : List ℕ` describing an elimination
forest on `Fin graph.n`. -/
@[ext]
structure ElimForestInput where
  /-- Underlying undirected graph on `Fin graph.n`. -/
  graph : UGraphInstance
  /-- Parent array (`parent[v]` is the parent of vertex `v`; roots satisfy `parent[v] = v`). -/
  parent : List ℕ

/-- Canonical binary encoding of `ElimForestInput`. -/
@[expose]
def encElimForestInput : ElimForestInput ↪ List Bool :=
  ⟨fun x => encPair encUGraph (encList encNat) (x.graph, x.parent), by
    rintro ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ h
    have hp := (encPair encUGraph (encList encNat)).injective h
    simp only [Prod.mk.injEq] at hp
    exact ElimForestInput.ext hp.1 hp.2⟩

theorem encElimForestInput_apply (x : ElimForestInput) :
    encElimForestInput x = encPair encUGraph (encList encNat) (x.graph, x.parent) := rfl

theorem elimForestInput_graph_polyTime :
    ComputableInPolyTime (fun x : ElimForestInput => x.graph) encElimForestInput encUGraph :=
  (fst encUGraph (encList encNat)).comp
    (of_eq (encIn := encElimForestInput)
      (encOut := encPair encUGraph (encList encNat)) fun _ => rfl)

theorem elimForestInput_parent_polyTime :
    ComputableInPolyTime (fun x : ElimForestInput => x.parent)
      encElimForestInput (encList encNat) :=
  (snd encUGraph (encList encNat)).comp
    (of_eq (encIn := encElimForestInput)
      (encOut := encPair encUGraph (encList encNat)) fun _ => rfl)

theorem elimForestInput_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → UGraphInstance} {p : γ → List ℕ}
    (hg : ComputableInPolyTime g encIn encUGraph)
    (hp : ComputableInPolyTime p encIn (encList encNat)) :
    ComputableInPolyTime (fun a => ElimForestInput.mk (g a) (p a)) encIn encElimForestInput :=
  (hg.prod hp).of_enc_eq fun _ => rfl

/-- `x : ElimForestInput` is valid iff `x.parent` is a length-`n` parent array encoding an
`EliminationForest x.graph.graph`. -/
@[expose]
def ElimForestInput.IsValid (x : ElimForestInput) : Prop :=
  x.parent.length = x.graph.n ∧
    ∃ T : EliminationForest x.graph.graph,
      ∀ v : Fin x.graph.n, (T.parent v).1 = x.parent.getD v.1 0

/-- Extract the unique `EliminationForest x.graph.graph` from a valid `ElimForestInput`. -/
noncomputable def ElimForestInput.elimForest (x : ElimForestInput) (hx : x.IsValid) :
    EliminationForest x.graph.graph :=
  hx.2.choose

theorem ElimForestInput.elimForest_parent (x : ElimForestInput) (hx : x.IsValid)
    (v : Fin x.graph.n) :
    ((x.elimForest hx).parent v).1 = x.parent.getD v.1 0 :=
  hx.2.choose_spec v

theorem ElimForestInput.elimForest_unique (x : ElimForestInput) (hx : x.IsValid)
    (T : EliminationForest x.graph.graph)
    (hT : ∀ v : Fin x.graph.n, (T.parent v).1 = x.parent.getD v.1 0) :
    T = x.elimForest hx := by
  have hpar : T.toRootedForest.parent = (x.elimForest hx).toRootedForest.parent := by
    funext v
    exact Fin.ext ((hT v).trans (x.elimForest_parent hx v).symm)
  generalize x.elimForest hx = T₂ at hpar ⊢
  rcases T with ⟨⟨p₁, r₁⟩, h₁⟩
  rcases T₂ with ⟨⟨p₂, r₂⟩, h₂⟩
  dsimp only at hpar
  subst hpar
  rfl

/-- Encode any `EliminationForest G.graph` canonically as an `ElimForestInput`. -/
@[expose]
def ElimForestInput.ofElimForest (G : UGraphInstance) (T : EliminationForest G.graph) :
    ElimForestInput where
  graph := G
  parent := (List.range G.n).map fun v => if h : v < G.n then (T.parent ⟨v, h⟩).1 else 0

theorem ElimForestInput.isValid_ofElimForest (G : UGraphInstance)
    (T : EliminationForest G.graph) :
    (ElimForestInput.ofElimForest G T).IsValid := by
  refine ⟨by simp [ofElimForest], T, fun v => ?_⟩
  have hv : v.1 < G.n := v.isLt
  have hlt : v.1 < ((List.range G.n).map fun u =>
      if h : u < G.n then (T.parent ⟨u, h⟩).1 else 0).length := by
    simp [hv]
  simp only [ofElimForest, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem_map, List.getElem_range, hv, ↓reduceDIte, Option.getD_some]
  rfl

theorem ElimForestInput.elimForest_ofElimForest (G : UGraphInstance)
    (T : EliminationForest G.graph) :
    (ElimForestInput.ofElimForest G T).elimForest (isValid_ofElimForest G T) = T := by
  symm
  refine elimForest_unique (ElimForestInput.ofElimForest G T) (isValid_ofElimForest G T) T
    fun v => ?_
  have hv : v.1 < G.n := v.isLt
  have hlt : v.1 < ((List.range G.n).map fun u =>
      if h : u < G.n then (T.parent ⟨u, h⟩).1 else 0).length := by
    simp [hv]
  simp only [ofElimForest, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem_map, List.getElem_range, hv, ↓reduceDIte, Option.getD_some]
  rfl

/-- Input to Theorem `theorem:algorithm:wdpm` (`main.tex:601-604`): graph + elimination forest,
edge-weight matrix, target weight `W`, and target vertex count `ℓ`. -/
@[ext]
structure WdpmInput where
  /-- Graph and elimination forest. -/
  ef : ElimForestInput
  /-- Flat `n × n` edge-weight table (`weights[u * n + v]`). -/
  weights : List ℕ
  /-- Target total edge weight `W`. -/
  targetWeight : ℕ
  /-- Target number of covered vertices `ℓ`. -/
  targetVerts : ℕ

/-- Canonical binary encoding of `WdpmInput`. -/
def encWdpmInput : WdpmInput ↪ List Bool :=
  ⟨fun x => encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))
      (x.ef, (x.weights, (x.targetWeight, x.targetVerts))), by
    rintro ⟨ef₁, w₁, W₁, l₁⟩ ⟨ef₂, w₂, W₂, l₂⟩ h
    have hp := (encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))).injective h
    simp only [Prod.mk.injEq] at hp
    exact WdpmInput.ext hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩

theorem wdpmInput_ef_polyTime :
    ComputableInPolyTime (fun x : WdpmInput => x.ef) encWdpmInput encElimForestInput :=
  (fst _ _).comp (of_eq (encIn := encWdpmInput)
    (encOut := encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))) fun _ => rfl)

theorem wdpmInput_weights_polyTime :
    ComputableInPolyTime (fun x : WdpmInput => x.weights) encWdpmInput (encList encNat) :=
  (snd _ _).fst'.comp (of_eq (encIn := encWdpmInput)
    (encOut := encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))) fun _ => rfl)

theorem wdpmInput_targetWeight_polyTime :
    ComputableInPolyTime (fun x : WdpmInput => x.targetWeight) encWdpmInput encNat :=
  (snd _ _).snd'.fst'.comp (of_eq (encIn := encWdpmInput)
    (encOut := encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))) fun _ => rfl)

theorem wdpmInput_targetVerts_polyTime :
    ComputableInPolyTime (fun x : WdpmInput => x.targetVerts) encWdpmInput encNat :=
  (snd _ _).snd'.snd'.comp (of_eq (encIn := encWdpmInput)
    (encOut := encPair encElimForestInput
      (encPair (encList encNat) (encPair encNat encNat))) fun _ => rfl)

theorem wdpmInput_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ef : γ → ElimForestInput} {w : γ → List ℕ} {W l : γ → ℕ}
    (hef : ComputableInPolyTime ef encIn encElimForestInput)
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hW : ComputableInPolyTime W encIn encNat)
    (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun a => WdpmInput.mk (ef a) (w a) (W a) (l a)) encIn encWdpmInput :=
  (hef.prod (hw.prod (hW.prod hl))).of_enc_eq fun _ => rfl

/-- Symmetric edge weight lookup from a flat `n × n` matrix `weights`. -/
@[expose]
def rawEdgeWeight (n : ℕ) (weights : List ℕ) (u v : ℕ) : ℕ :=
  min (weights.getD (u * n + v) 0) (weights.getD (v * n + u) 0)

theorem rawEdgeWeight_comm (n : ℕ) (weights : List ℕ) (u v : ℕ) :
    rawEdgeWeight n weights u v = rawEdgeWeight n weights v u :=
  Nat.min_comm _ _

/-- Symmetric lookup value of `rawEdgeWeight` when both matrix cells agree. -/
theorem rawEdgeWeight_eq_of_getD_eq {n : ℕ} {weights : List ℕ} {u v c : ℕ}
    (h1 : weights.getD (u * n + v) 0 = c) (h2 : weights.getD (v * n + u) 0 = c) :
    rawEdgeWeight n weights u v = c := by
  unfold rawEdgeWeight
  rw [h1, h2, Nat.min_self]

/-- Induced edge-weight function `Sym2 (Fin n) → ℕ` on the graph of a `WdpmInput`. -/
@[expose]
def WdpmInput.edgeWeightFn (x : WdpmInput) : Sym2 (Fin x.ef.graph.n) → ℕ :=
  Sym2.lift ⟨fun u v => rawEdgeWeight x.ef.graph.n x.weights u.1 v.1,
    fun u v => rawEdgeWeight_comm x.ef.graph.n x.weights u.1 v.1⟩

theorem WdpmInput.edgeWeightFn_mk (x : WdpmInput) (u v : Fin x.ef.graph.n) :
    x.edgeWeightFn s(u, v) = rawEdgeWeight x.ef.graph.n x.weights u.1 v.1 := rfl

/-- `rawEdgeWeight` is polynomial-time into binary `encNat`. -/
theorem rawEdgeWeight_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => rawEdgeWeight q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary)) encNat := by
  let enc := encPair (encPair encUnary (encList encNat)) (encPair encUnary encUnary)
  have hn : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.1.1) enc encUnary :=
    (fst _ _).fst'
  have hw : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.1.2) enc (encList encNat) :=
    (fst _ _).snd'
  have hu : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.2.1) enc encUnary :=
    (snd _ _).fst'
  have hv : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.2.2) enc encUnary :=
    (snd _ _).snd'
  have hi1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.2.1 * q.1.1 + q.2.2)
      enc encUnary := unary_add.comp ((unary_mul.comp (hu.prod hn)).prod hv)
  have hi2 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => q.2.2 * q.1.1 + q.2.1)
      enc encUnary := unary_add.comp ((unary_mul.comp (hv.prod hn)).prod hu)
  have h1 := listGetDWithInput hw hi1 0
  have h2 := listGetDWithInput hw hi2 0
  have hle := binary_le' h1 h2
  refine (hle.ite' h1 h2).of_enc_eq fun q => congrArg encNat ?_
  dsimp only [rawEdgeWeight]
  split_ifs with h
  · exact Nat.min_eq_left (of_decide_eq_true h)
  · exact Nat.min_eq_right (Nat.le_of_not_le (of_decide_eq_false (Bool.eq_false_iff.mpr h)))

/-! ### Elimination-forest navigation in polynomial time -/

/-- Safe parent lookup clamped to `ef.graph.n` (unary output). -/
@[expose]
def parentStep (ef : ElimForestInput) (v : ℕ) : ℕ :=
  min ef.graph.n (ef.parent.getD v 0)

/-- List of children of `v` in `ef`. -/
@[expose]
def childrenList (ef : ElimForestInput) (v : ℕ) : List ℕ :=
  (List.range ef.graph.n).filter fun u => decide (u ≠ v) && (parentStep ef u == v)

/-- List of roots of `ef`. -/
@[expose]
def rootsList (ef : ElimForestInput) : List ℕ :=
  (List.range ef.graph.n).filter fun v => parentStep ef v == v

/-- List of the first `n` iterates `parentStep^[k] v` (`1 ≤ k ≤ n`). -/
@[expose]
def ancIterList (ef : ElimForestInput) (v : ℕ) : List ℕ :=
  ((List.range ef.graph.n).foldl
    (fun (acc : List ℕ × ℕ) _ =>
      let p := parentStep ef acc.2
      (p :: acc.1, p))
    ([], v)).1

/-- List of strict-ancestor neighbors of `v` in `ef.graph` (1-to-1 with `backEdges`). -/
@[expose]
def backNeighbors (ef : ElimForestInput) (v : ℕ) : List ℕ :=
  let ancs := ancIterList ef v
  (List.range ef.graph.n).filter fun u =>
    decide (u ≠ v) && ef.graph.adjN u v && ancs.any (fun a => a == u)

/-- Steps from `v` to the first fixed point of `parentStep` within `n` steps. -/
@[expose]
def distEst (ef : ElimForestInput) (v : ℕ) : ℕ :=
  ((List.range ef.graph.n).foldl
    (fun (acc : ℕ × ℕ) _ =>
      let p := parentStep ef acc.2
      if p == acc.2 then acc else (acc.1 + 1, p))
    (0, v)).1

/-- Estimated depth `τ` of `ef` (`0` if `n = 0`, else `1 + max_{v < n} distEst ef v`). -/
@[expose]
def tauEst (ef : ElimForestInput) : ℕ :=
  if ef.graph.n == 0 then 0
  else 1 + (List.range ef.graph.n).foldl (fun m v => max m (distEst ef v)) 0

/-- An empty graph (`ef.graph.n = 0`) has no children in `childrenList`. -/
theorem childrenList_eq_nil_of_n_eq_zero {ef : ElimForestInput} (hn : ef.graph.n = 0) (v : ℕ) :
    childrenList ef v = [] := by
  simp [childrenList, hn]

/-- An empty graph (`ef.graph.n = 0`) has `tauEst ef = 0`. -/
theorem tauEst_eq_zero_of_n_eq_zero {ef : ElimForestInput} (hn : ef.graph.n = 0) :
    tauEst ef = 0 := by
  simp [tauEst, hn]

/-! #### Exact semantic agreement on valid elimination forests -/

theorem parentStep_eq_parent {ef : ElimForestInput} (hef : ef.IsValid) (v : Fin ef.graph.n) :
    parentStep ef v.1 = ((ef.elimForest hef).parent v).1 := by
  unfold parentStep
  rw [← ef.elimForest_parent hef v]
  exact Nat.min_eq_right (Nat.le_of_lt ((ef.elimForest hef).parent v).isLt)

theorem childrenList_nodup (ef : ElimForestInput) (v : ℕ) : (childrenList ef v).Nodup :=
  (List.nodup_range).filter _

theorem mem_childrenList_iff {ef : ElimForestInput} (hef : ef.IsValid)
    (v : Fin ef.graph.n) (u : ℕ) :
    u ∈ childrenList ef v.1 ↔
      ∃ hu : u < ef.graph.n, (⟨u, hu⟩ : Fin ef.graph.n) ∈ (ef.elimForest hef).children v := by
  simp only [childrenList, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨hu, hne, hpar⟩
    refine ⟨hu, ?_⟩
    rw [RootedForest.mem_children]
    refine ⟨fun h => hne (congrArg Fin.val h), Fin.ext ?_⟩
    rw [← parentStep_eq_parent hef ⟨u, hu⟩]
    exact hpar
  · rintro ⟨hu, hmem⟩
    rw [RootedForest.mem_children] at hmem
    refine ⟨hu, fun h => hmem.1 (Fin.ext h), ?_⟩
    rw [parentStep_eq_parent hef ⟨u, hu⟩, hmem.2]

theorem childrenList_length_le (ef : ElimForestInput) (v : ℕ) :
    (childrenList ef v).length ≤ ef.graph.n := by
  unfold childrenList
  simpa using List.length_filter_le _ (List.range ef.graph.n)

theorem rootsList_nodup (ef : ElimForestInput) : (rootsList ef).Nodup :=
  (List.nodup_range).filter _

theorem rootsList_length_le (ef : ElimForestInput) : (rootsList ef).length ≤ ef.graph.n := by
  unfold rootsList
  simpa using List.length_filter_le _ (List.range ef.graph.n)

theorem mem_rootsList_iff {ef : ElimForestInput} (hef : ef.IsValid) (v : ℕ) :
    v ∈ rootsList ef ↔
      ∃ hv : v < ef.graph.n, (⟨v, hv⟩ : Fin ef.graph.n) ∈ (ef.elimForest hef).roots := by
  simp only [rootsList, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hv, hpar⟩
    refine ⟨hv, ?_⟩
    rw [RootedForest.mem_roots, RootedForest.isRoot_iff]
    apply Fin.ext
    rw [← parentStep_eq_parent hef ⟨v, hv⟩]
    exact hpar
  · rintro ⟨hv, hmem⟩
    rw [RootedForest.mem_roots, RootedForest.isRoot_iff] at hmem
    refine ⟨hv, ?_⟩
    rw [parentStep_eq_parent hef ⟨v, hv⟩, hmem]

/-- Helper: characterizing the foldl in `ancIterList`. -/
private theorem foldl_ancIter (ef : ElimForestInput) (m : ℕ) (acc : List ℕ) (cur : ℕ) :
    (List.range m).foldl
      (fun (a : List ℕ × ℕ) _ => let p := parentStep ef a.2; (p :: a.1, p)) (acc, cur) =
      ((List.range m).reverse.map (fun k => (parentStep ef)^[k + 1] cur) ++ acc,
        (parentStep ef)^[m] cur) := by
  induction m generalizing acc cur with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.cons_append, Function.iterate_succ_apply']

private theorem parentStep_iterate_eq {ef : ElimForestInput} (hef : ef.IsValid)
    (k : ℕ) (v : Fin ef.graph.n) :
    (parentStep ef)^[k] v.1 = (((ef.elimForest hef).parent^[k]) v).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, parentStep_eq_parent hef]

theorem backNeighbors_nodup (ef : ElimForestInput) (v : ℕ) : (backNeighbors ef v).Nodup :=
  (List.nodup_range).filter _

theorem backNeighbors_length_le (ef : ElimForestInput) (v : ℕ) :
    (backNeighbors ef v).length ≤ ef.graph.n := by
  unfold backNeighbors
  simpa using List.length_filter_le _ (List.range ef.graph.n)

theorem mem_backNeighbors_iff {ef : ElimForestInput} (hef : ef.IsValid)
    (v : Fin ef.graph.n) (u : ℕ) :
    u ∈ backNeighbors ef v.1 ↔
      ∃ hu : u < ef.graph.n,
        ef.graph.graph.Adj ⟨u, hu⟩ v ∧
          (⟨u, hu⟩ : Fin ef.graph.n) ∈ (ef.elimForest hef).tailOpen v := by
  simp only [backNeighbors, ancIterList, foldl_ancIter, List.append_nil, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map,
    List.mem_reverse, beq_iff_eq]
  constructor
  · rintro ⟨hu, ⟨hne, hadj⟩, ⟨a, ⟨k, hk, rfl⟩, haeq⟩⟩
    refine ⟨hu, ?_, ?_⟩
    · simp only [UGraphInstance.adjN, hu, v.isLt, and_self, ↓reduceDIte] at hadj
      exact hadj
    · rw [RootedForest.mem_tailOpen]
      refine ⟨fun h => hne (congrArg Fin.val h), ⟨k + 1, ?_⟩⟩
      apply Fin.ext
      rw [← parentStep_iterate_eq hef (k + 1) v]
      exact haeq
  · rintro ⟨hu, hadj, htail⟩
    rw [RootedForest.mem_tailOpen] at htail
    refine ⟨hu, ⟨fun h => htail.1 (Fin.ext h), ?_⟩, ?_⟩
    · simp only [UGraphInstance.adjN, hu, v.isLt, and_self, ↓reduceDIte]
      exact hadj
    · set T := ef.elimForest hef
      have hdist_lt : T.distToRoot v < ef.graph.n := by
        have hlt : T.depthOf v ≤ ef.graph.n := by
          rw [← T.card_tailClosed v]
          simpa [Fintype.card_fin] using Finset.card_le_univ (T.tailClosed v)
        rw [RootedForest.depthOf_eq] at hlt
        omega
      have hd_u : T.distToRoot ⟨u, hu⟩ < T.distToRoot v :=
        htail.2.distToRoot_lt_of_ne htail.1
      let d := T.distToRoot v - T.distToRoot ⟨u, hu⟩
      have hd_pos : 0 < d := by omega
      have hd_lt : d - 1 < ef.graph.n := by omega
      refine ⟨u, ⟨d - 1, hd_lt, ?_⟩, rfl⟩
      rw [Nat.sub_add_cancel hd_pos, parentStep_iterate_eq hef d v]
      exact congrArg Fin.val htail.2.iterate_dist_sub_eq

/-- Helper: `distEst` matches `distToRoot` on any valid elimination forest. -/
private theorem foldl_distEst_eq {ef : ElimForestInput} (hef : ef.IsValid) :
    ∀ (m : ℕ) (v : Fin ef.graph.n) (c : ℕ),
      (List.range m).foldl
        (fun (acc : ℕ × ℕ) _ =>
          let p := parentStep ef acc.2
          if p == acc.2 then acc else (acc.1 + 1, p)) (c, v.1) =
        (c + min m ((ef.elimForest hef).distToRoot v),
          ((ef.elimForest hef).parent^[min m ((ef.elimForest hef).distToRoot v)] v).1) := by
  intro m
  induction m with
  | zero => intro v c; simp
  | succ m ih =>
    intro v c
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih v c]
    set T := ef.elimForest hef
    set d := T.distToRoot v
    by_cases hmd : m < d
    · have hmin1 : min m d = m := Nat.min_eq_left (Nat.le_of_lt hmd)
      have hmin2 : min (m + 1) d = m + 1 := Nat.min_eq_left hmd
      rw [hmin1, hmin2]
      set w := (T.parent^[m]) v
      have hw_notroot : ¬T.IsRoot w := by
        intro hr
        have hle := T.distToRoot_le_of_iterate_eq hr
        omega
      have hp : parentStep ef w.1 = (T.parent w).1 := parentStep_eq_parent hef w
      have hne : (T.parent w).1 ≠ w.1 := fun h => hw_notroot (Fin.ext h)
      have hbeq : (parentStep ef w.1 == w.1) = false := by rw [hp]; simp [hne]
      dsimp only
      rw [hbeq, ite_eq_right Bool.false_ne_true, hp, Nat.add_assoc]
      congr 1
      rw [Function.iterate_succ_apply']
    · have hdm : d ≤ m := Nat.le_of_not_lt hmd
      have hmin1 : min m d = d := Nat.min_eq_right hdm
      have hmin2 : min (m + 1) d = d := Nat.min_eq_right (Nat.le_succ_of_le hdm)
      rw [hmin1, hmin2]
      set w := (T.parent^[d]) v
      have hroot : T.IsRoot w := by
        simpa [w, d, RootedForest.isRoot_iff, RootedForest.rootOf_eq] using T.parent_rootOf v
      have hp : parentStep ef w.1 = w.1 := by
        rw [parentStep_eq_parent hef w, hroot]
      have hbeq : (parentStep ef w.1 == w.1) = true := by simp [hp]
      dsimp only
      rw [hbeq, ite_eq_left rfl]

theorem distEst_eq_distToRoot {ef : ElimForestInput} (hef : ef.IsValid) (v : Fin ef.graph.n) :
    distEst ef v.1 = (ef.elimForest hef).distToRoot v := by
  unfold distEst
  rw [foldl_distEst_eq hef ef.graph.n v 0, Nat.zero_add]
  have hlt : (ef.elimForest hef).distToRoot v < ef.graph.n := by
    have h : (ef.elimForest hef).depthOf v ≤ ef.graph.n := by
      rw [← (ef.elimForest hef).card_tailClosed v]
      simpa [Fintype.card_fin] using Finset.card_le_univ ((ef.elimForest hef).tailClosed v)
    rw [RootedForest.depthOf_eq] at h
    omega
  exact Nat.min_eq_right (Nat.le_of_lt hlt)

theorem distEst_le_n (ef : ElimForestInput) (v : ℕ) : distEst ef v ≤ ef.graph.n := by
  have haux : ∀ m (acc : ℕ × ℕ),
      ((List.range m).foldl
        (fun (a : ℕ × ℕ) _ =>
          let p := parentStep ef a.2
          if p == a.2 then a else (a.1 + 1, p)) acc).1 ≤ acc.1 + m := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ih acc
      dsimp only at h1 ⊢
      split_ifs <;> omega
  simpa [distEst] using haux ef.graph.n (0, v)

theorem tauEst_le_n (ef : ElimForestInput) : tauEst ef ≤ ef.graph.n + 1 := by
  unfold tauEst
  split_ifs
  · omega
  · have haux : ∀ (l : List ℕ) (m : ℕ), m ≤ ef.graph.n →
        l.foldl (fun acc v => max acc (distEst ef v)) m ≤ ef.graph.n := by
      intro l
      induction l with
      | nil => intro m hm; exact hm
      | cons a l ih =>
        intro m hm
        exact ih (max m (distEst ef a)) (max_le hm (distEst_le_n ef a))
    have := haux (List.range ef.graph.n) 0 (Nat.zero_le _)
    omega

theorem tauEst_eq_depth {ef : ElimForestInput} (hef : ef.IsValid) :
    tauEst ef = (ef.elimForest hef).depth := by
  set T := ef.elimForest hef
  unfold tauEst
  by_cases hn : ef.graph.n = 0
  · simp only [hn, beq_self_eq_true, ↓reduceIte]
    symm
    rw [← Nat.le_zero, RootedForest.depth_le_iff]
    intro v
    exact absurd v.isLt (by omega)
  · have hbeq : (ef.graph.n == 0) = false := by simp [hn]
    rw [hbeq, ite_eq_right Bool.false_ne_true]
    have hfold : ∀ (l : List ℕ) (m : ℕ),
        (l.foldl (fun acc v => max acc (distEst ef v)) m) =
          max m (l.foldl (fun acc v => max acc (distEst ef v)) 0) := by
      intro l
      induction l with
      | nil => intro m; simp
      | cons a l ih =>
        intro m
        simp only [List.foldl_cons]
        rw [ih (max m (distEst ef a)), ih (max 0 (distEst ef a))]
        omega
    have hmem_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l →
        distEst ef x ≤ l.foldl (fun acc v => max acc (distEst ef v)) 0 := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_max]
        rw [hfold]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih hx').trans (le_max_right _ _)
    have hle_all : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, distEst ef x ≤ B) →
        l.foldl (fun acc v => max acc (distEst ef v)) 0 ≤ B := by
      intro l B hB
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_max]
        rw [hfold]
        exact max_le (hB a (List.mem_cons_self ..))
          (ih fun x hx => hB x (List.mem_cons_of_mem _ hx))
    apply le_antisymm
    · have hle : (List.range ef.graph.n).foldl (fun acc v => max acc (distEst ef v)) 0 + 1 ≤
          T.depth := by
        have h0 : ∃ v : Fin ef.graph.n, True := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, trivial⟩
        have hbound : (List.range ef.graph.n).foldl (fun acc v => max acc (distEst ef v)) 0 ≤
            T.depth - 1 := by
          refine hle_all _ _ fun x hx => ?_
          have hxlt : x < ef.graph.n := List.mem_range.mp hx
          rw [distEst_eq_distToRoot hef ⟨x, hxlt⟩]
          have hd := T.depthOf_le_depth ⟨x, hxlt⟩
          rw [RootedForest.depthOf_eq] at hd
          change T.distToRoot ⟨x, hxlt⟩ ≤ T.depth - 1
          omega
        have hpos : 1 ≤ T.depth := by
          have hd := T.depthOf_le_depth ⟨0, Nat.pos_of_ne_zero hn⟩
          rw [RootedForest.depthOf_eq] at hd
          omega
        omega
      omega
    · rw [RootedForest.depth_le_iff]
      intro v
      rw [RootedForest.depthOf_eq, ← distEst_eq_distToRoot hef v]
      have h := hmem_le (List.range ef.graph.n) v.1 (List.mem_range.mpr v.isLt)
      omega

/-! #### Polynomial-time certificates for elimination-forest operations -/

theorem parentStep_polyTime :
    ComputableInPolyTime (fun q : ElimForestInput × ℕ => parentStep q.1 q.2)
      (encPair encElimForestInput encUnary) encUnary := by
  let enc := encPair encElimForestInput encUnary
  have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
    fst _ _
  have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hpar := elimForestInput_parent_polyTime.comp hef
  have hget := listGetDWithInput hpar hv 0
  unfold parentStep
  exact binary_min_unary' hn hget

theorem childrenList_polyTime :
    ComputableInPolyTime (fun q : ElimForestInput × ℕ => childrenList q.1 q.2)
      (encPair encElimForestInput encUnary) (encList encUnary) := by
  unfold childrenList
  let enc := encPair encElimForestInput encUnary
  have hn : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1.graph.n) enc encUnary :=
    ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _))
  apply filterWithInput (range.comp hn)
  let enc2 := encPair enc encUnary
  have hq : ComputableInPolyTime (fun p : (ElimForestInput × ℕ) × ℕ => p.1) enc2 enc := fst _ _
  have hu : ComputableInPolyTime (fun p : (ElimForestInput × ℕ) × ℕ => p.2) enc2 encUnary :=
    snd _ _
  have hne := bool_not.comp (unary_beq hu hq.snd')
  have hpar := parentStep_polyTime.comp (hq.fst'.prod hu)
  have heq := unary_beq hpar hq.snd'
  refine (bool_and' hne heq).of_enc_eq fun ⟨⟨ef, v⟩, u⟩ => congrArg encBool ?_
  by_cases h : u = v <;> simp [h]

theorem rootsList_polyTime :
    ComputableInPolyTime rootsList encElimForestInput (encList encUnary) := by
  unfold rootsList
  have hn : ComputableInPolyTime (fun ef : ElimForestInput => ef.graph.n)
      encElimForestInput encUnary :=
    ugraphN_polyTime.comp elimForestInput_graph_polyTime
  apply filterWithInput (range.comp hn)
  exact unary_beq parentStep_polyTime (snd encElimForestInput encUnary)

theorem ancIterList_polyTime :
    ComputableInPolyTime (fun q : ElimForestInput × ℕ => ancIterList q.1 q.2)
      (encPair encElimForestInput encUnary) (encList encUnary) := by
  unfold ancIterList
  let enc := encPair encElimForestInput encUnary
  let encAcc := encPair (encList encUnary) encUnary
  have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
    fst _ _
  have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hstep : ComputableInPolyTime
      (fun r : (ElimForestInput × (List ℕ × ℕ)) × ℕ =>
        let p := parentStep r.1.1 r.1.2.2
        (p :: r.1.2.1, p))
      (encPair (encPair encElimForestInput encAcc) encUnary) encAcc := by
    let encR := encPair (encPair encElimForestInput encAcc) encUnary
    have h1 : ComputableInPolyTime (fun r : (ElimForestInput × (List ℕ × ℕ)) × ℕ => r.1)
        encR (encPair encElimForestInput encAcc) := fst _ _
    have hp := parentStep_polyTime.comp (h1.fst'.prod h1.snd'.snd')
    exact ((cons encUnary).comp (hp.prod h1.snd'.fst')).prod hp
  have hgrowth : ComputableInPolyTime
      (fun q : ElimForestInput × ℕ => 2 * q.1.graph.n + 4) enc encUnary :=
    unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod (const 4))
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encAcc) (encP := encElimForestInput) (encIn := enc)
    (par := Prod.fst) (list := fun q => List.range q.1.graph.n)
    (init := fun q => ([], q.2))
    (step := fun ef a _ => let p := parentStep ef a.2; (p :: a.1, p))
    hef (range.comp hn) ((const []).prod hv) hstep
    (growth := fun q => 5 * q.1.graph.n + 4)
    (by
      have hlen : PolyBounded (fun q : ElimForestInput × ℕ => (enc q).length)
          (fun q => (encUnary q.1.graph.n).length) :=
        hn.polyBounded_length
      have h1 : PolyBounded (fun q : ElimForestInput × ℕ => (enc q).length)
          (fun q => q.1.graph.n) := by
        simpa [encUnary_apply] using hlen
      exact ((PolyBounded.const 5).mul h1).add (.const 4))
    (fun q a _ _ => by
      dsimp only [encAcc]
      simp only [length_encPair, encList_cons, length_frame, encUnary_apply,
        List.length_append, List.length_replicate]
      have hple : parentStep q.1 a.2 ≤ q.1.graph.n := Nat.min_le_left _ _
      omega)
  exact hfold.fst'

theorem backNeighbors_polyTime :
    ComputableInPolyTime (fun q : ElimForestInput × ℕ => backNeighbors q.1 q.2)
      (encPair encElimForestInput encUnary) (encList encUnary) := by
  let enc := encPair encElimForestInput encUnary
  have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
    fst _ _
  have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hpair : ComputableInPolyTime
      (fun q : ElimForestInput × ℕ => (q, ancIterList q.1 q.2))
      enc (encPair enc (encList encUnary)) :=
    id'.prod ancIterList_polyTime
  have hfilt : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List ℕ =>
        (List.range p.1.1.graph.n).filter fun u =>
          decide (u ≠ p.1.2) && p.1.1.graph.adjN u p.1.2 && p.2.any (fun a => a == u))
      (encPair enc (encList encUnary)) (encList encUnary) := by
    let encP := encPair enc (encList encUnary)
    have hq : ComputableInPolyTime (fun p : (ElimForestInput × ℕ) × List ℕ => p.1) encP enc :=
      fst _ _
    have hanc : ComputableInPolyTime (fun p : (ElimForestInput × ℕ) × List ℕ => p.2)
        encP (encList encUnary) := snd _ _
    apply filterWithInput (range.comp (hn.comp hq))
    let enc2 := encPair encP encUnary
    have hp : ComputableInPolyTime (fun r : ((ElimForestInput × ℕ) × List ℕ) × ℕ => r.1)
        enc2 encP := fst _ _
    have hu : ComputableInPolyTime (fun r : ((ElimForestInput × ℕ) × List ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hne : ComputableInPolyTime
        (fun r : ((ElimForestInput × ℕ) × List ℕ) × ℕ => decide (r.2 ≠ r.1.1.2)) enc2 encBool :=
      (bool_not.comp (unary_beq hu (hp.fst'.snd'))).of_enc_eq fun r => congrArg encBool (by
        by_cases h : r.2 = r.1.1.2 <;> simp [h])
    have hadj := ugraphAdjN_polyTime.comp
      ((elimForestInput_graph_polyTime.comp hp.fst'.fst').prod (hu.prod hp.fst'.snd'))
    have hany : ComputableInPolyTime
        (fun r : ((ElimForestInput × ℕ) × List ℕ) × ℕ => r.1.2.any (fun a => a == r.2))
        enc2 encBool :=
      anyWithInput (hanc.comp hp) (unary_beq (snd enc2 encUnary) (hu.comp (fst enc2 encUnary)))
    exact bool_and' (bool_and' hne hadj) hany
  exact (hfilt.comp hpair).of_enc_eq fun _ => rfl

theorem distEst_polyTime :
    ComputableInPolyTime (fun q : ElimForestInput × ℕ => distEst q.1 q.2)
      (encPair encElimForestInput encUnary) encUnary := by
  unfold distEst
  let enc := encPair encElimForestInput encUnary
  let encAcc := encPair encUnary encUnary
  have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
    fst _ _
  have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hstep : ComputableInPolyTime
      (fun r : (ElimForestInput × (ℕ × ℕ)) × ℕ =>
        let p := parentStep r.1.1 r.1.2.2
        if p == r.1.2.2 then r.1.2 else (r.1.2.1 + 1, p))
      (encPair (encPair encElimForestInput encAcc) encUnary) encAcc := by
    let encR := encPair (encPair encElimForestInput encAcc) encUnary
    have h1 : ComputableInPolyTime (fun r : (ElimForestInput × (ℕ × ℕ)) × ℕ => r.1)
        encR (encPair encElimForestInput encAcc) := fst _ _
    have hp := parentStep_polyTime.comp (h1.fst'.prod h1.snd'.snd')
    have hcond := unary_beq hp h1.snd'.snd'
    have hinc := (unary_add.comp (h1.snd'.fst'.prod (const 1))).prod hp
    exact hcond.ite' h1.snd' hinc
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encAcc) (encP := encElimForestInput) (encIn := enc)
    (par := Prod.fst) (list := fun q => List.range q.1.graph.n)
    (init := fun q => (0, q.2))
    (step := fun ef a _ => let p := parentStep ef a.2; if p == a.2 then a else (a.1 + 1, p))
    hef (range.comp hn) ((const 0).prod hv) hstep
    (growth := fun q => q.1.graph.n + 3)
    (by
      have h1 : PolyBounded (fun q : ElimForestInput × ℕ => (enc q).length)
          (fun q => q.1.graph.n) := by
        simpa [encUnary_apply] using hn.polyBounded_length
      exact h1.add (.const 3))
    (fun q a _ _ => by
      dsimp only [encAcc]
      split_ifs
      · omega
      · simp only [length_encPair, encUnary_apply, List.length_replicate]
        have hple : parentStep q.1 a.2 ≤ q.1.graph.n := Nat.min_le_left _ _
        omega)
  exact hfold.fst'

theorem tauEst_polyTime :
    ComputableInPolyTime tauEst encElimForestInput encUnary := by
  unfold tauEst
  have hn : ComputableInPolyTime (fun ef : ElimForestInput => ef.graph.n)
      encElimForestInput encUnary :=
    ugraphN_polyTime.comp elimForestInput_graph_polyTime
  have hzero := unary_beq hn (const 0)
  have hstep : ComputableInPolyTime
      (fun r : (ElimForestInput × ℕ) × ℕ => max r.1.2 (distEst r.1.1 r.2))
      (encPair (encPair encElimForestInput encUnary) encUnary) encUnary := by
    let encR := encPair (encPair encElimForestInput encUnary) encUnary
    have h1 : ComputableInPolyTime (fun r : (ElimForestInput × ℕ) × ℕ => r.1)
        encR (encPair encElimForestInput encUnary) := fst _ _
    have h2 : ComputableInPolyTime (fun r : (ElimForestInput × ℕ) × ℕ => r.2)
        encR encUnary := snd _ _
    exact unary_max.comp (h1.snd'.prod (distEst_polyTime.comp (h1.fst'.prod h2)))
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encElimForestInput) (encIn := encElimForestInput)
    (par := id) (list := fun ef => List.range ef.graph.n)
    (init := fun _ => 0)
    (step := fun ef m v => max m (distEst ef v))
    id' (range.comp hn) (const 0) hstep
    (growth := fun ef => ef.graph.n)
    (by simpa [encUnary_apply] using hn.polyBounded_length)
    (fun ef m v _ => by
      simp only [encUnary_apply, List.length_replicate, id_eq]
      have := distEst_le_n ef v
      omega)
  exact hzero.ite' (const 0) (unary_add.comp ((const 1).prod hfold))

/-! ### Polynomial-time validity checker for `ElimForestInput` -/

/-- Decidable polynomial-time validity checker for `ElimForestInput`: checks parent-array length,
range bounds, root reachability within `n` steps, and ancestor-descendant comparability on edges. -/
@[expose]
def isValidElimForestBool (ef : ElimForestInput) : Bool :=
  let n := ef.graph.n
  (ef.parent.length == n) &&
    ((List.range n).all fun v => decide (ef.parent.getD v 0 < n)) &&
    ((List.range n).all fun v =>
      let w := (ancIterList ef v).headD v
      parentStep ef w == w) &&
    ((List.range n).all fun u =>
      (List.range n).all fun v =>
        !(ef.graph.adjN u v) || (u == v) ||
          (ancIterList ef v).any (fun a => a == u) ||
          (ancIterList ef u).any (fun a => a == v))

private theorem headD_ancIterList_eq (ef : ElimForestInput) {v : ℕ} (hn : 0 < ef.graph.n) :
    (ancIterList ef v).headD v = (parentStep ef)^[ef.graph.n] v := by
  unfold ancIterList
  rw [foldl_ancIter, List.append_nil]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [hm, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, List.headD_cons]

/-- `isValidElimForestBool ef = true` iff `ef.IsValid`. -/
theorem isValidElimForestBool_iff (ef : ElimForestInput) :
    isValidElimForestBool ef = true ↔ ef.IsValid := by
  constructor
  · intro h
    simp only [isValidElimForestBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at h
    rcases h with ⟨⟨⟨hlen, hbound⟩, hroot⟩, hcomp⟩
    refine ⟨hlen, ?_⟩
    let par : Fin ef.graph.n → Fin ef.graph.n := fun v =>
      ⟨ef.parent.getD v.1 0, hbound v.1 v.isLt⟩
    have hpar_eq : ∀ v : Fin ef.graph.n, parentStep ef v.1 = (par v).1 := fun v => by
      unfold parentStep
      exact Nat.min_eq_right (Nat.le_of_lt (hbound v.1 v.isLt))
    have hiter : ∀ k (v : Fin ef.graph.n), (parentStep ef)^[k] v.1 = (par^[k] v).1 := by
      intro k v
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar_eq]
    let rf : RootedForest (Fin ef.graph.n) :=
      { parent := par
        reachesRoot := fun v => by
          have hn : 0 < ef.graph.n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
          have hr := hroot v.1 v.isLt
          rw [headD_ancIterList_eq ef hn, hiter ef.graph.n v, hpar_eq] at hr
          exact ⟨ef.graph.n, Fin.ext hr⟩ }
    refine ⟨{ toRootedForest := rf, adj_comparable := fun {u v} huv => ?_ }, fun _ => rfl⟩
    have hc := hcomp u.1 u.isLt v.1 v.isLt
    have hadj : ef.graph.adjN u.1 v.1 = true := by
      simp only [UGraphInstance.adjN, u.isLt, v.isLt, and_self, ↓reduceDIte]
      exact huv
    rw [hadj] at hc
    rcases hc with ((habs | heq) | ⟨a, ha, haeq⟩) | ⟨a, ha, haeq⟩
    · exact absurd habs (by decide)
    · exact Or.inl ⟨0, (Fin.ext heq).symm⟩
    · simp only [ancIterList, foldl_ancIter, List.append_nil, List.mem_map, List.mem_reverse,
        List.mem_range] at ha
      obtain ⟨k, _, rfl⟩ := ha
      rw [hiter (k + 1) v] at haeq
      exact Or.inl ⟨k + 1, Fin.ext haeq⟩
    · simp only [ancIterList, foldl_ancIter, List.append_nil, List.mem_map, List.mem_reverse,
        List.mem_range] at ha
      obtain ⟨k, _, rfl⟩ := ha
      rw [hiter (k + 1) u] at haeq
      exact Or.inr ⟨k + 1, Fin.ext haeq⟩
  · intro hef
    set T := ef.elimForest hef
    simp only [isValidElimForestBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true]
    refine ⟨⟨⟨hef.1, fun v hv => ?_⟩, fun v hv => ?_⟩, fun u hu v hv => ?_⟩
    · rw [← ef.elimForest_parent hef ⟨v, hv⟩]
      exact (T.parent ⟨v, hv⟩).isLt
    · have hn : 0 < ef.graph.n := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
      rw [headD_ancIterList_eq ef hn, parentStep_iterate_eq hef ef.graph.n ⟨v, hv⟩,
        parentStep_eq_parent hef]
      have hdlt : T.distToRoot ⟨v, hv⟩ < ef.graph.n := by
        have h := T.card_tailClosed ⟨v, hv⟩
        have hle : (T.tailClosed ⟨v, hv⟩).card ≤ ef.graph.n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (T.tailClosed ⟨v, hv⟩)
        rw [h, RootedForest.depthOf_eq] at hle
        omega
      have hroot : T.parent^[ef.graph.n] ⟨v, hv⟩ = T.rootOf ⟨v, hv⟩ := by
        have hsplit : ef.graph.n = (ef.graph.n - T.distToRoot ⟨v, hv⟩) + T.distToRoot ⟨v, hv⟩ := by
          omega
        have hiter_eq : T.parent^[ef.graph.n] ⟨v, hv⟩ =
            T.parent^[ef.graph.n - T.distToRoot ⟨v, hv⟩ + T.distToRoot ⟨v, hv⟩] ⟨v, hv⟩ :=
          congrArg (fun k => T.parent^[k] ⟨v, hv⟩) hsplit
        rw [hiter_eq, Function.iterate_add_apply, ← RootedForest.rootOf_eq]
        exact T.iterate_parent_of_isRoot (T.parent_rootOf ⟨v, hv⟩) _
      rw [hroot, T.parent_rootOf ⟨v, hv⟩]
    · by_cases hadj : ef.graph.adjN u v = true
      · have hg : ef.graph.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
          simp only [UGraphInstance.adjN, hu, hv, and_self, ↓reduceDIte] at hadj
          exact hadj
        by_cases huv : u = v
        · exact Or.inl (Or.inl (Or.inr huv))
        · have hne : (⟨u, hu⟩ : Fin ef.graph.n) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Fin.val h)
          have hdist_lt : ∀ w : Fin ef.graph.n, T.distToRoot w < ef.graph.n := fun w => by
            have h := T.card_tailClosed w
            have hle : (T.tailClosed w).card ≤ ef.graph.n := by
              simpa [Fintype.card_fin] using Finset.card_le_univ (T.tailClosed w)
            rw [h, RootedForest.depthOf_eq] at hle
            omega
          rcases T.adj_comparable hg with hanc | hanc
          · left; right
            have hlt := hanc.distToRoot_lt_of_ne hne
            have hvlt := hdist_lt ⟨v, hv⟩
            let d := T.distToRoot ⟨v, hv⟩ - T.distToRoot ⟨u, hu⟩
            refine ⟨u, ?_, rfl⟩
            simp only [ancIterList, foldl_ancIter, List.append_nil, List.mem_map,
              List.mem_reverse, List.mem_range]
            refine ⟨d - 1, by omega, ?_⟩
            rw [Nat.sub_add_cancel (by omega), parentStep_iterate_eq hef d ⟨v, hv⟩]
            exact congrArg Fin.val hanc.iterate_dist_sub_eq
          · right
            have hlt := hanc.distToRoot_lt_of_ne hne.symm
            have hult := hdist_lt ⟨u, hu⟩
            let d := T.distToRoot ⟨u, hu⟩ - T.distToRoot ⟨v, hv⟩
            refine ⟨v, ?_, rfl⟩
            simp only [ancIterList, foldl_ancIter, List.append_nil, List.mem_map,
              List.mem_reverse, List.mem_range]
            refine ⟨d - 1, by omega, ?_⟩
            rw [Nat.sub_add_cancel (by omega), parentStep_iterate_eq hef d ⟨u, hu⟩]
            exact congrArg Fin.val hanc.iterate_dist_sub_eq
      · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hadj)))

theorem isValidElimForestBool_polyTime :
    ComputableInPolyTime isValidElimForestBool encElimForestInput encBool := by
  unfold isValidElimForestBool
  have hn : ComputableInPolyTime (fun ef : ElimForestInput => ef.graph.n)
      encElimForestInput encUnary :=
    ugraphN_polyTime.comp elimForestInput_graph_polyTime
  have h1 : ComputableInPolyTime (fun ef : ElimForestInput => ef.parent.length == ef.graph.n)
      encElimForestInput encBool :=
    unary_beq ((length_list encNat).comp elimForestInput_parent_polyTime) hn
  have h2 : ComputableInPolyTime
      (fun ef : ElimForestInput =>
        (List.range ef.graph.n).all fun v => decide (ef.parent.getD v 0 < ef.graph.n))
      encElimForestInput encBool := by
    apply allWithInput (range.comp hn)
    let enc := encPair encElimForestInput encUnary
    have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
      fst _ _
    have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
    have hget := listGetDWithInput (elimForestInput_parent_polyTime.comp hef) hv 0
    have hnBin := unary_to_binary.comp (hn.comp hef)
    exact binary_lt' hget hnBin
  have h3 : ComputableInPolyTime
      (fun ef : ElimForestInput =>
        (List.range ef.graph.n).all fun v =>
          let w := (ancIterList ef v).headD v
          parentStep ef w == w)
      encElimForestInput encBool := by
    apply allWithInput (range.comp hn)
    let enc := encPair encElimForestInput encUnary
    have hef : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.1) enc encElimForestInput :=
      fst _ _
    have hv : ComputableInPolyTime (fun q : ElimForestInput × ℕ => q.2) enc encUnary := snd _ _
    have hw := listHeadDWithInput ancIterList_polyTime hv
    exact unary_beq (parentStep_polyTime.comp (hef.prod hw)) hw
  have h4 : ComputableInPolyTime
      (fun ef : ElimForestInput =>
        (List.range ef.graph.n).all fun u =>
          (List.range ef.graph.n).all fun v =>
            !(ef.graph.adjN u v) || (u == v) ||
              (ancIterList ef v).any (fun a => a == u) ||
              (ancIterList ef u).any (fun a => a == v))
      encElimForestInput encBool := by
    apply allWithInput (range.comp hn)
    apply allWithInput (range.comp (hn.comp (fst encElimForestInput encUnary)))
    let enc2 := encPair (encPair encElimForestInput encUnary) encUnary
    have hq : ComputableInPolyTime (fun r : (ElimForestInput × ℕ) × ℕ => r.1)
        enc2 (encPair encElimForestInput encUnary) := fst _ _
    have hv : ComputableInPolyTime (fun r : (ElimForestInput × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hef := hq.fst'
    have hu := hq.snd'
    have hnotAdj := bool_not.comp (ugraphAdjN_polyTime.comp
      ((elimForestInput_graph_polyTime.comp hef).prod (hu.prod hv)))
    have heq := unary_beq hu hv
    have hlistV : ComputableInPolyTime
        (fun r : (ElimForestInput × ℕ) × ℕ => ancIterList r.1.1 r.2) enc2 (encList encUnary) :=
      ancIterList_polyTime.comp (hef.prod hv)
    have htestV : ComputableInPolyTime
        (fun p : ((ElimForestInput × ℕ) × ℕ) × ℕ => p.2 == p.1.1.2)
        (encPair enc2 encUnary) encBool :=
      unary_beq (snd enc2 encUnary) ((fst enc2 encUnary).fst'.snd')
    have hancV : ComputableInPolyTime
        (fun r : (ElimForestInput × ℕ) × ℕ => (ancIterList r.1.1 r.2).any (fun a => a == r.1.2))
        enc2 encBool :=
      anyWithInput hlistV htestV
    have hlistU : ComputableInPolyTime
        (fun r : (ElimForestInput × ℕ) × ℕ => ancIterList r.1.1 r.1.2) enc2 (encList encUnary) :=
      ancIterList_polyTime.comp (hef.prod hu)
    have htestU : ComputableInPolyTime
        (fun p : ((ElimForestInput × ℕ) × ℕ) × ℕ => p.2 == p.1.2)
        (encPair enc2 encUnary) encBool :=
      unary_beq (snd enc2 encUnary) ((fst enc2 encUnary).snd')
    have hancU : ComputableInPolyTime
        (fun r : (ElimForestInput × ℕ) × ℕ => (ancIterList r.1.1 r.1.2).any (fun a => a == r.2))
        enc2 encBool :=
      anyWithInput hlistU htestU
    exact bool_or' (bool_or' (bool_or' hnotAdj heq) hancV) hancU
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

end Papers.arxiv_2603_24492
