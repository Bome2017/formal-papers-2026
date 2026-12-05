module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Rooted GP 2 Host Graphs, Rules, and Operational Semantics

This module formalizes the core operational model of the rooted graph programming language GP 2
used in `arXiv:2601.03897` (Ziad Ismaili Alaoui & Detlef Plump, *Implementing Binary Search Trees
in GP 2 (Extended Abstract)*, GCM 2025 / EPTCS 440, pp. 18–29).

## Main definitions

- `Atom`, `Label`, `NodeMark`, `EdgeMark`, `NodeMarkPat`: GP 2 list labels and node/edge marks.
- `HostGraph`: finite directed labelled marked rooted multigraphs with vertex and edge sets in `ℕ`.
- `RuleNode`, `RuleEdge`, `Cond`, `Rule`, `Match`, `ValidMatch`, `RuleStep`: declarative GP 2
  rule schemas, injective root-preserving premorphisms with DPO dangling-edge check, and rule
  application.
- `Prog`, `Outcome`, `Eval`: big-step GP 2 structural operational semantics (`skip`, `fail`,
  `break`, rules, rule sets, sequential composition, `if`, `try`, and `!` loops) with exact
  rule-attempt step counts and parameterized per-rule matching/application work costs.
- `HostGraph.maxCoreDeg`, `rootedMatchWork`, `totalDegMatchWork`: concrete worst-case
  rooted-matching work models.

## Main results

- `buildPushout_spec`, `RuleApplicable.of_validMatch`: constructive existence of DPO pushouts
  for well-formed GP 2 rules.
- `rootedMatchWork_le`, `totalDegMatchWork_le`: constant-time matching bounds under bounded root
  count and bounded degree.
-/

public section

namespace Papers.arxiv_2601_03897

/-- Atomic values appearing inside GP 2 list labels. -/
public inductive Atom where
  /-- An integer atom. -/
  | int : ℤ → Atom
  /-- A character atom (used for operation tags `'i'`, `'s'`, `'d'`). -/
  | char : Char → Atom
deriving DecidableEq, Repr

/-- A GP 2 list label is a finite list of atoms. -/
public abbrev Label := List Atom

/-- Node marks in GP 2 host graphs. -/
public inductive NodeMark where
  /-- Unmarked node. -/
  | none
  /-- Red-marked node. -/
  | red
  /-- Green-marked node. -/
  | green
  /-- Blue-marked node. -/
  | blue
  /-- Grey-marked node. -/
  | grey
deriving DecidableEq, Repr

/-- Edge marks in GP 2 host graphs. -/
public inductive EdgeMark where
  /-- Unmarked edge. -/
  | none
  /-- Red-marked edge. -/
  | red
  /-- Green-marked edge. -/
  | green
  /-- Blue-marked edge. -/
  | blue
  /-- Dashed edge (used for search results). -/
  | dashed
deriving DecidableEq, Repr

/-- Node mark pattern in GP 2 rules (`any` corresponds to magenta in GP 2 diagrams). -/
public inductive NodeMarkPat where
  /-- Match an exact concrete mark. -/
  | exact : NodeMark → NodeMarkPat
  /-- Match any mark (depicted in magenta in GP 2), preserving the host mark on interface nodes. -/
  | any : NodeMarkPat
deriving DecidableEq, Repr

/-- Whether a node mark pattern matches a host node mark. -/
@[expose] public def NodeMarkPat.matches (pat : NodeMarkPat) (m : NodeMark) : Prop :=
  match pat with
  | .exact m' => m = m'
  | .any => True

/-- Matching an exact mark pattern reduces to equality. -/
@[simp] public theorem NodeMarkPat.matches_exact (m' m : NodeMark) :
    (NodeMarkPat.exact m').matches m ↔ m = m' := Iff.rfl

/-- Matching the wildcard mark pattern `.any` always holds. -/
@[simp] public theorem NodeMarkPat.matches_any (m : NodeMark) :
    NodeMarkPat.any.matches m ↔ True := Iff.rfl

/-- The resulting host mark when applying a RHS mark pattern to an existing (or default) mark. -/
@[expose] public def NodeMarkPat.apply (pat : NodeMarkPat) (orig : NodeMark) : NodeMark :=
  match pat with
  | .exact m' => m'
  | .any => orig

/-- Applying an exact mark pattern overwrites the host mark. -/
@[simp] public theorem NodeMarkPat.apply_exact (m' orig : NodeMark) :
    (NodeMarkPat.exact m').apply orig = m' := rfl

/-- Applying the wildcard mark pattern `.any` preserves the host mark. -/
@[simp] public theorem NodeMarkPat.apply_any (orig : NodeMark) :
    NodeMarkPat.any.apply orig = orig := rfl

/-- Items inside a GP 2 rule label expression. -/
public inductive LabelItem where
  /-- A literal integer atom. -/
  | litInt : ℤ → LabelItem
  /-- A literal character atom. -/
  | litChar : Char → LabelItem
  /-- An integer-typed rule variable. -/
  | intVar : String → LabelItem
  /-- A character-typed rule variable. -/
  | charVar : String → LabelItem
  /-- A list-typed rule variable. -/
  | listVar : String → LabelItem
deriving DecidableEq, Repr

/-- A GP 2 rule label expression is a list of label items concatenated upon evaluation. -/
public abbrev LabelExpr := List LabelItem

/-- Variable assignment for matching a GP 2 rule schema. -/
@[ext] public structure Env where
  /-- Assignment of integer variables. -/
  intVal : String → ℤ
  /-- Assignment of character variables. -/
  charVal : String → Char
  /-- Assignment of list variables. -/
  listVal : String → Label

/-- Default environment mapping every variable to `0`, `'i'`, or `[]`. -/
@[expose] public def Env.default : Env where
  intVal := fun _ ↦ 0
  charVal := fun _ ↦ 'i'
  listVal := fun _ ↦ []

/-- Evaluate a single label item under a variable assignment. -/
@[expose] public def evalLabelItem (env : Env) : LabelItem → Label
  | .litInt n => [.int n]
  | .litChar c => [.char c]
  | .intVar x => [.int (env.intVal x)]
  | .charVar c => [.char (env.charVal c)]
  | .listVar x => env.listVal x

/-- Evaluation of a literal integer label item. -/
@[simp] public theorem evalLabelItem_litInt (env : Env) (n : ℤ) :
    evalLabelItem env (.litInt n) = [.int n] := rfl

/-- Evaluation of a literal character label item. -/
@[simp] public theorem evalLabelItem_litChar (env : Env) (c : Char) :
    evalLabelItem env (.litChar c) = [.char c] := rfl

/-- Evaluation of an integer variable label item. -/
@[simp] public theorem evalLabelItem_intVar (env : Env) (x : String) :
    evalLabelItem env (.intVar x) = [.int (env.intVal x)] := rfl

/-- Evaluation of a character variable label item. -/
@[simp] public theorem evalLabelItem_charVar (env : Env) (c : String) :
    evalLabelItem env (.charVar c) = [.char (env.charVal c)] := rfl

/-- Evaluation of a list variable label item. -/
@[simp] public theorem evalLabelItem_listVar (env : Env) (x : String) :
    evalLabelItem env (.listVar x) = env.listVal x := rfl

/-- Evaluate a GP 2 label expression under a variable assignment. -/
@[expose] public def evalLabelExpr (env : Env) (e : LabelExpr) : Label :=
  e.flatMap (evalLabelItem env)

/-- Evaluation of the empty label expression. -/
@[simp] public theorem evalLabelExpr_nil (env : Env) : evalLabelExpr env [] = [] := rfl

/-- Evaluation of a cons label expression. -/
@[simp] public theorem evalLabelExpr_cons (env : Env) (x : LabelItem) (xs : LabelExpr) :
    evalLabelExpr env (x :: xs) = evalLabelItem env x ++ evalLabelExpr env xs := rfl

/-- A finite directed, labelled, marked, rooted GP 2 host multigraph. -/
@[ext] public structure HostGraph where
  /-- Finite set of vertex identifiers. -/
  nodes : Finset ℕ
  /-- Finite set of edge identifiers. -/
  edges : Finset ℕ
  /-- Source vertex of each edge. -/
  src : ℕ → ℕ
  /-- Target vertex of each edge. -/
  tgt : ℕ → ℕ
  /-- Label assigned to each vertex. -/
  nodeLabel : ℕ → Label
  /-- Mark assigned to each vertex. -/
  nodeMark : ℕ → NodeMark
  /-- Distinguished subset of rooted vertices. -/
  roots : Finset ℕ
  /-- Label assigned to each edge. -/
  edgeLabel : ℕ → Label
  /-- Mark assigned to each edge. -/
  edgeMark : ℕ → EdgeMark
  /-- Every edge source lies in `nodes`. -/
  src_mem : ∀ e ∈ edges, src e ∈ nodes
  /-- Every edge target lies in `nodes`. -/
  tgt_mem : ∀ e ∈ edges, tgt e ∈ nodes
  /-- Every rooted vertex lies in `nodes`. -/
  roots_sub : roots ⊆ nodes

/-- The empty GP 2 host graph. -/
@[expose] public def HostGraph.empty : HostGraph where
  nodes := ∅
  edges := ∅
  src := fun _ ↦ 0
  tgt := fun _ ↦ 0
  nodeLabel := fun _ ↦ []
  nodeMark := fun _ ↦ .none
  roots := ∅
  edgeLabel := fun _ ↦ []
  edgeMark := fun _ ↦ .none
  src_mem := fun _ h ↦ (Finset.notMem_empty _ h).elim
  tgt_mem := fun _ h ↦ (Finset.notMem_empty _ h).elim
  roots_sub := Finset.empty_subset _

/-- Set of outgoing edges from vertex `v`. -/
@[expose] public def HostGraph.outEdges (G : HostGraph) (v : ℕ) : Finset ℕ :=
  G.edges.filter (fun e ↦ G.src e = v)

/-- Set of incoming edges to vertex `v`. -/
@[expose] public def HostGraph.inEdges (G : HostGraph) (v : ℕ) : Finset ℕ :=
  G.edges.filter (fun e ↦ G.tgt e = v)

/-- Out-degree of vertex `v` in `G` (GP 2's `outdeg(v)`). -/
@[expose] public def HostGraph.outDeg (G : HostGraph) (v : ℕ) : ℕ :=
  (G.outEdges v).card

/-- In-degree of vertex `v` in `G` (GP 2's `indeg(v)`). -/
@[expose] public def HostGraph.inDeg (G : HostGraph) (v : ℕ) : ℕ :=
  (G.inEdges v).card

/-- Set of unmarked or red edges incident to `v` (used for mark-partitioned rooted matching). -/
@[expose] public def HostGraph.coreIncidentEdges (G : HostGraph) (v : ℕ) : Finset ℕ :=
  G.edges.filter (fun e ↦
    (G.src e = v ∨ G.tgt e = v) ∧ (G.edgeMark e = .none ∨ G.edgeMark e = .red))

/-- Number of unmarked or red edges incident to `v`. -/
@[expose] public def HostGraph.coreDeg (G : HostGraph) (v : ℕ) : ℕ :=
  (G.coreIncidentEdges v).card

/-- Maximum unmarked/red incident degree across all vertices of `G`. -/
@[expose] public def HostGraph.maxCoreDeg (G : HostGraph) : ℕ :=
  G.nodes.sup G.coreDeg

/-- Set of all edges incident to `v`. -/
@[expose] public def HostGraph.incidentEdges (G : HostGraph) (v : ℕ) : Finset ℕ :=
  G.edges.filter (fun e ↦ G.src e = v ∨ G.tgt e = v)

/-- Total incident edge count of `v` (including dashed edges). -/
@[expose] public def HostGraph.totalDeg (G : HostGraph) (v : ℕ) : ℕ :=
  (G.incidentEdges v).card

/-- Maximum total incident degree across all vertices of `G`. -/
@[expose] public def HostGraph.maxTotalDeg (G : HostGraph) : ℕ :=
  G.nodes.sup G.totalDeg

/-- A fresh vertex identifier strictly above all existing vertex IDs in `G`. -/
@[expose] public def HostGraph.freshNodeId (G : HostGraph) : ℕ :=
  G.nodes.sup id + 1

/-- A fresh edge identifier strictly above all existing edge IDs in `G`. -/
@[expose] public def HostGraph.freshEdgeId (G : HostGraph) : ℕ :=
  G.edges.sup id + 1

/-- `G.freshNodeId` is never in `G.nodes`. -/
public theorem HostGraph.freshNodeId_notMem (G : HostGraph) : G.freshNodeId ∉ G.nodes := by
  intro hmem
  have hle : G.freshNodeId ≤ G.nodes.sup id := Finset.le_sup (f := id) hmem
  dsimp only [HostGraph.freshNodeId] at hle
  omega

/-- `G.freshEdgeId` is never in `G.edges`. -/
public theorem HostGraph.freshEdgeId_notMem (G : HostGraph) : G.freshEdgeId ∉ G.edges := by
  intro hmem
  have hle : G.freshEdgeId ≤ G.edges.sup id := Finset.le_sup (f := id) hmem
  dsimp only [HostGraph.freshEdgeId] at hle
  omega

/-- An offset above `G.freshNodeId` is never in `G.nodes`. -/
public theorem HostGraph.freshNodeId_add_notMem (G : HostGraph) (k : ℕ) :
    G.freshNodeId + k ∉ G.nodes := by
  intro hmem
  have hle : G.freshNodeId + k ≤ G.nodes.sup id := Finset.le_sup (f := id) hmem
  dsimp only [HostGraph.freshNodeId] at hle
  omega

/-- An offset above `G.freshEdgeId` is never in `G.edges`. -/
public theorem HostGraph.freshEdgeId_add_notMem (G : HostGraph) (k : ℕ) :
    G.freshEdgeId + k ∉ G.edges := by
  intro hmem
  have hle : G.freshEdgeId + k ≤ G.edges.sup id := Finset.le_sup (f := id) hmem
  dsimp only [HostGraph.freshEdgeId] at hle
  omega

/-- Membership characterization for `HostGraph.outEdges`. -/
public theorem HostGraph.mem_outEdges (G : HostGraph) (v e : ℕ) :
    e ∈ G.outEdges v ↔ e ∈ G.edges ∧ G.src e = v := by
  simp [HostGraph.outEdges]

/-- `HostGraph.outDeg` equals the cardinality of `HostGraph.outEdges`. -/
public theorem HostGraph.outDeg_eq_card_outEdges (G : HostGraph) (v : ℕ) :
    G.outDeg v = (G.outEdges v).card := rfl

/-- Membership characterization for `HostGraph.coreIncidentEdges`. -/
public theorem HostGraph.mem_coreIncidentEdges (G : HostGraph) (v e : ℕ) :
    e ∈ G.coreIncidentEdges v ↔
      e ∈ G.edges ∧ (G.src e = v ∨ G.tgt e = v) ∧ (G.edgeMark e = .none ∨ G.edgeMark e = .red) := by
  simp [HostGraph.coreIncidentEdges]

/-- Membership characterization for `HostGraph.incidentEdges`. -/
public theorem HostGraph.mem_incidentEdges (G : HostGraph) (v e : ℕ) :
    e ∈ G.incidentEdges v ↔ e ∈ G.edges ∧ (G.src e = v ∨ G.tgt e = v) := by
  simp [HostGraph.incidentEdges]

/-- Characterization of zero out-degree in terms of absence of outgoing edges. -/
public theorem HostGraph.outDeg_eq_zero_iff (G : HostGraph) (v : ℕ) :
    G.outDeg v = 0 ↔ ∀ e ∈ G.edges, G.src e ≠ v := by
  simp only [HostGraph.outDeg, HostGraph.outEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- If `G.coreDeg v ≤ B` for every `v ∈ G.nodes`, then `G.maxCoreDeg ≤ B`. -/
public theorem HostGraph.maxCoreDeg_le (G : HostGraph) (B : ℕ)
    (h : ∀ v ∈ G.nodes, G.coreDeg v ≤ B) : G.maxCoreDeg ≤ B :=
  Finset.sup_le h

/-- If `G.totalDeg v ≤ B` for every `v ∈ G.nodes`, then `G.maxTotalDeg ≤ B`. -/
public theorem HostGraph.maxTotalDeg_le (G : HostGraph) (B : ℕ)
    (h : ∀ v ∈ G.nodes, G.totalDeg v ≤ B) : G.maxTotalDeg ≤ B :=
  Finset.sup_le h

/-- A node inside the LHS or RHS of a GP 2 rule schema. -/
public structure RuleNode where
  /-- Local identifier of the node within the rule schema (shared IDs form the interface `K`). -/
  id : ℕ
  /-- Label expression of the node. -/
  label : LabelExpr
  /-- Mark pattern of the node. -/
  mark : NodeMarkPat
  /-- Whether the node is rooted in this side of the rule. -/
  rooted : Bool
deriving DecidableEq, Repr

/-- An edge inside the LHS or RHS of a GP 2 rule schema. -/
public structure RuleEdge where
  /-- Local identifier of the edge within the rule schema (shared IDs are preserved). -/
  id : ℕ
  /-- Local identifier of the source node. -/
  src : ℕ
  /-- Local identifier of the target node. -/
  tgt : ℕ
  /-- Label expression of the edge. -/
  label : LabelExpr
  /-- Mark of the edge. -/
  mark : EdgeMark
deriving DecidableEq, Repr

/-- Syntactic GP 2 application condition (`where(...)`). -/
public inductive Cond where
  /-- Unconditional rule. -/
  | tt
  /-- Strict less-than comparison on integer variables (`x < y`). -/
  | intLt : String → String → Cond
  /-- Strict greater-than comparison on integer variables (`x > y`). -/
  | intGt : String → String → Cond
  /-- Exact out-degree test on a matched LHS node (`outdeg(id) = k`). -/
  | outdegEq : ℕ → ℕ → Cond
  /-- Conjunction of two conditions. -/
  | and : Cond → Cond → Cond
deriving DecidableEq, Repr

/-- Evaluate a syntactic GP 2 condition against a host graph, environment, and node mapping. -/
@[expose] public def evalCond (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ) : Cond → Prop
  | .tt => True
  | .intLt x y => env.intVal x < env.intVal y
  | .intGt x y => env.intVal x > env.intVal y
  | .outdegEq v k => G.outDeg (nodeMap v) = k
  | .and c₁ c₂ => evalCond G env nodeMap c₁ ∧ evalCond G env nodeMap c₂

/-- Evaluation of the trivial condition `.tt`. -/
@[simp] public theorem evalCond_tt (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ) :
    evalCond G env nodeMap .tt ↔ True := Iff.rfl

/-- Evaluation of a strict less-than integer condition. -/
@[simp] public theorem evalCond_intLt (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ)
    (x y : String) :
    evalCond G env nodeMap (.intLt x y) ↔ env.intVal x < env.intVal y := Iff.rfl

/-- Evaluation of a strict greater-than integer condition. -/
@[simp] public theorem evalCond_intGt (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ)
    (x y : String) :
    evalCond G env nodeMap (.intGt x y) ↔ env.intVal x > env.intVal y := Iff.rfl

/-- Evaluation of an out-degree equality condition. -/
@[simp] public theorem evalCond_outdegEq (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ)
    (v k : ℕ) :
    evalCond G env nodeMap (.outdegEq v k) ↔ G.outDeg (nodeMap v) = k := Iff.rfl

/-- Evaluation of a conjunctive condition. -/
@[simp] public theorem evalCond_and (G : HostGraph) (env : Env) (nodeMap : ℕ → ℕ)
    (c₁ c₂ : Cond) :
    evalCond G env nodeMap (.and c₁ c₂) ↔
      evalCond G env nodeMap c₁ ∧ evalCond G env nodeMap c₂ := Iff.rfl

/-- A declarative GP 2 graph transformation rule schema `(L ← K → R, cond)`. -/
public structure Rule where
  /-- Human-readable name of the rule. -/
  name : String
  /-- Left-hand side nodes. -/
  lhsNodes : List RuleNode
  /-- Left-hand side edges. -/
  lhsEdges : List RuleEdge
  /-- Right-hand side nodes. -/
  rhsNodes : List RuleNode
  /-- Right-hand side edges. -/
  rhsEdges : List RuleEdge
  /-- Application condition (`where(...)`). -/
  cond : Cond := .tt
deriving DecidableEq, Repr

/-- Local IDs of LHS nodes in a rule. -/
@[expose] public def Rule.lhsNodeIds (r : Rule) : List ℕ :=
  r.lhsNodes.map (·.id)

/-- Local IDs of RHS nodes in a rule. -/
@[expose] public def Rule.rhsNodeIds (r : Rule) : List ℕ :=
  r.rhsNodes.map (·.id)

/-- Local IDs of LHS edges in a rule. -/
@[expose] public def Rule.lhsEdgeIds (r : Rule) : List ℕ :=
  r.lhsEdges.map (·.id)

/-- Local IDs of RHS edges in a rule. -/
@[expose] public def Rule.rhsEdgeIds (r : Rule) : List ℕ :=
  r.rhsEdges.map (·.id)

/-- Number of rooted nodes in the LHS of `r`. -/
@[expose] public def Rule.lhsRootCount (r : Rule) : ℕ :=
  (r.lhsNodes.filter (·.rooted)).length

/-- Candidate match data for a GP 2 rule: variable assignment plus node and edge maps. -/
public structure Match where
  /-- Variable assignment instantiating label expressions and conditions. -/
  env : Env
  /-- Map from LHS node IDs to host graph vertex IDs. -/
  nodeMap : ℕ → ℕ
  /-- Map from LHS edge IDs to host graph edge IDs. -/
  edgeMap : ℕ → ℕ

/-- Validity of a GP 2 match `m` for rule `r` in host graph `G`:
injective premorphism preserving sources, targets, labels, marks, and rootedness
(`g(R_L) ⊆ R_G`), satisfying the DPO dangling-edge condition and the rule condition `r.cond`. -/
public structure ValidMatch (r : Rule) (G : HostGraph) (m : Match) : Prop where
  /-- Matched LHS nodes lie in `G.nodes`. -/
  nodeMem : ∀ u ∈ r.lhsNodes, m.nodeMap u.id ∈ G.nodes
  /-- Node matching is injective on LHS nodes. -/
  nodeInj : ∀ u ∈ r.lhsNodes, ∀ v ∈ r.lhsNodes, m.nodeMap u.id = m.nodeMap v.id → u.id = v.id
  /-- Matched node labels agree with evaluated LHS label expressions. -/
  nodeLabel : ∀ u ∈ r.lhsNodes, G.nodeLabel (m.nodeMap u.id) = evalLabelExpr m.env u.label
  /-- Matched node marks satisfy LHS mark patterns. -/
  nodeMark : ∀ u ∈ r.lhsNodes, u.mark.matches (G.nodeMark (m.nodeMap u.id))
  /-- Rooted LHS nodes must match rooted host nodes (`g(R_L) ⊆ R_G`). -/
  nodeRoot : ∀ u ∈ r.lhsNodes, u.rooted = true → m.nodeMap u.id ∈ G.roots
  /-- Matched LHS edges lie in `G.edges`. -/
  edgeMem : ∀ e ∈ r.lhsEdges, m.edgeMap e.id ∈ G.edges
  /-- Edge matching is injective on LHS edges. -/
  edgeInj : ∀ e₁ ∈ r.lhsEdges, ∀ e₂ ∈ r.lhsEdges,
    m.edgeMap e₁.id = m.edgeMap e₂.id → e₁.id = e₂.id
  /-- Edge matching preserves source vertices. -/
  edgeSrc : ∀ e ∈ r.lhsEdges, G.src (m.edgeMap e.id) = m.nodeMap e.src
  /-- Edge matching preserves target vertices. -/
  edgeTgt : ∀ e ∈ r.lhsEdges, G.tgt (m.edgeMap e.id) = m.nodeMap e.tgt
  /-- Matched edge labels agree with evaluated LHS label expressions. -/
  edgeLabel : ∀ e ∈ r.lhsEdges, G.edgeLabel (m.edgeMap e.id) = evalLabelExpr m.env e.label
  /-- Matched edge marks agree with LHS edge marks. -/
  edgeMark : ∀ e ∈ r.lhsEdges, G.edgeMark (m.edgeMap e.id) = e.mark
  /-- DPO dangling-edge condition: every host edge incident to a deleted node is matched in LHS. -/
  dangling : ∀ u ∈ r.lhsNodes, u.id ∉ r.rhsNodeIds →
    ∀ he ∈ G.edges, G.src he = m.nodeMap u.id ∨ G.tgt he = m.nodeMap u.id →
      ∃ re ∈ r.lhsEdges, m.edgeMap re.id = he
  /-- The rule's application condition holds. -/
  cond : evalCond G m.env m.nodeMap r.cond

/-- Fresh-ID allocator for nodes and edges created by a GP 2 rule application. -/
public structure FreshAlloc (r : Rule) (G : HostGraph) where
  /-- Assignment of fresh vertex IDs to newly created RHS nodes (`u.id ∉ r.lhsNodeIds`). -/
  newNode : ℕ → ℕ
  /-- Assignment of fresh edge IDs to newly created RHS edges (`e.id ∉ r.lhsEdgeIds`). -/
  newEdge : ℕ → ℕ
  /-- Fresh vertex IDs do not collide with existing vertices in `G`. -/
  newNode_fresh : ∀ u ∈ r.rhsNodes, u.id ∉ r.lhsNodeIds → newNode u.id ∉ G.nodes
  /-- Fresh vertex IDs are mutually distinct on created RHS nodes. -/
  newNode_inj : ∀ u ∈ r.rhsNodes, u.id ∉ r.lhsNodeIds →
    ∀ v ∈ r.rhsNodes, v.id ∉ r.lhsNodeIds → newNode u.id = newNode v.id → u.id = v.id
  /-- Fresh edge IDs do not collide with existing edges in `G`. -/
  newEdge_fresh : ∀ e ∈ r.rhsEdges, e.id ∉ r.lhsEdgeIds → newEdge e.id ∉ G.edges
  /-- Fresh edge IDs are mutually distinct on created RHS edges. -/
  newEdge_inj : ∀ e₁ ∈ r.rhsEdges, e₁.id ∉ r.lhsEdgeIds →
    ∀ e₂ ∈ r.rhsEdges, e₂.id ∉ r.lhsEdgeIds → newEdge e₁.id = newEdge e₂.id → e₁.id = e₂.id

/-- Membership characterization for `Rule.lhsNodeIds`. -/
public theorem Rule.mem_lhsNodeIds (r : Rule) (i : ℕ) :
    i ∈ r.lhsNodeIds ↔ ∃ u ∈ r.lhsNodes, u.id = i := List.mem_map

/-- Membership characterization for `Rule.rhsNodeIds`. -/
public theorem Rule.mem_rhsNodeIds (r : Rule) (i : ℕ) :
    i ∈ r.rhsNodeIds ↔ ∃ u ∈ r.rhsNodes, u.id = i := List.mem_map

/-- Membership characterization for `Rule.lhsEdgeIds`. -/
public theorem Rule.mem_lhsEdgeIds (r : Rule) (i : ℕ) :
    i ∈ r.lhsEdgeIds ↔ ∃ e ∈ r.lhsEdges, e.id = i := List.mem_map

/-- Membership characterization for `Rule.rhsEdgeIds`. -/
public theorem Rule.mem_rhsEdgeIds (r : Rule) (i : ℕ) :
    i ∈ r.rhsEdgeIds ↔ ∃ e ∈ r.rhsEdges, e.id = i := List.mem_map

/-- Image of a RHS node ID in the pushout graph: interface nodes reuse `m.nodeMap`,
created nodes use `alloc.newNode`. -/
@[expose] public def rhsNodeImg {G : HostGraph} (r : Rule) (m : Match)
    (alloc : FreshAlloc r G) (id : ℕ) : ℕ :=
  if id ∈ r.lhsNodeIds then m.nodeMap id else alloc.newNode id

/-- On an interface node ID, `rhsNodeImg` equals `m.nodeMap id`. -/
@[simp] public theorem rhsNodeImg_of_mem {G : HostGraph} {r : Rule} {m : Match}
    {alloc : FreshAlloc r G} {id : ℕ} (h : id ∈ r.lhsNodeIds) :
    rhsNodeImg r m alloc id = m.nodeMap id := by
  simp only [rhsNodeImg, h, ↓reduceIte]

/-- On a fresh RHS node ID, `rhsNodeImg` equals `alloc.newNode id`. -/
@[simp] public theorem rhsNodeImg_of_notMem {G : HostGraph} {r : Rule} {m : Match}
    {alloc : FreshAlloc r G} {id : ℕ} (h : id ∉ r.lhsNodeIds) :
    rhsNodeImg r m alloc id = alloc.newNode id := by
  simp only [rhsNodeImg, h, ↓reduceIte]

/-- Image of a RHS edge ID in the pushout graph: preserved edges reuse `m.edgeMap`,
created edges use `alloc.newEdge`. -/
@[expose] public def rhsEdgeImg {G : HostGraph} (r : Rule) (m : Match)
    (alloc : FreshAlloc r G) (id : ℕ) : ℕ :=
  if id ∈ r.lhsEdgeIds then m.edgeMap id else alloc.newEdge id

/-- Relation witnessing that host graph `H` is the exact DPO pushout result of applying GP 2 rule
`r` to host graph `G` at valid match `m` with fresh allocation `alloc`. -/
public structure PushoutResult (r : Rule) (G H : HostGraph)
    (m : Match) (alloc : FreshAlloc r G) : Prop where
  /-- Exact vertex set: `G.nodes` minus deleted LHS nodes, union newly created RHS nodes. -/
  nodes_eq : ∀ v, v ∈ H.nodes ↔
    (v ∈ G.nodes ∧ ∀ u ∈ r.lhsNodes, u.id ∉ r.rhsNodeIds → m.nodeMap u.id ≠ v) ∨
    (∃ u ∈ r.rhsNodes, u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = v)
  /-- Exact edge set: `G.edges` minus deleted LHS edges, union newly created RHS edges. -/
  edges_eq : ∀ e, e ∈ H.edges ↔
    (e ∈ G.edges ∧ ∀ re ∈ r.lhsEdges, re.id ∉ r.rhsEdgeIds → m.edgeMap re.id ≠ e) ∨
    (∃ re ∈ r.rhsEdges, re.id ∉ r.lhsEdgeIds ∧ alloc.newEdge re.id = e)
  /-- Interface nodes receive their RHS label, mark (preserving host mark on `any`), and root
  flag (GP 2 rule: rooted in RHS => rooted; unrooted in RHS & rooted in LHS => unrooted;
  unrooted in both => preserved). -/
  interface_node : ∀ uL ∈ r.lhsNodes, ∀ uR ∈ r.rhsNodes, uL.id = uR.id →
    let v := m.nodeMap uL.id
    H.nodeLabel v = evalLabelExpr m.env uR.label ∧
    H.nodeMark v = uR.mark.apply (G.nodeMark v) ∧
    (v ∈ H.roots ↔ if uR.rooted then True else if uL.rooted then False else v ∈ G.roots)
  /-- Created RHS nodes receive their RHS label, mark, and root flag. -/
  created_node : ∀ uR ∈ r.rhsNodes, uR.id ∉ r.lhsNodeIds →
    let v := alloc.newNode uR.id
    H.nodeLabel v = evalLabelExpr m.env uR.label ∧
    H.nodeMark v = uR.mark.apply .none ∧
    (v ∈ H.roots ↔ uR.rooted = true)
  /-- Untouched host nodes preserve label, mark, and root flag. -/
  preserved_node : ∀ v ∈ G.nodes, (∀ u ∈ r.lhsNodes, m.nodeMap u.id ≠ v) →
    H.nodeLabel v = G.nodeLabel v ∧
    H.nodeMark v = G.nodeMark v ∧
    (v ∈ H.roots ↔ v ∈ G.roots)
  /-- Preserved interface edges retain endpoints and receive RHS label and mark. -/
  interface_edge : ∀ eL ∈ r.lhsEdges, ∀ eR ∈ r.rhsEdges, eL.id = eR.id →
    let e := m.edgeMap eL.id
    H.src e = rhsNodeImg r m alloc eR.src ∧
    H.tgt e = rhsNodeImg r m alloc eR.tgt ∧
    H.edgeLabel e = evalLabelExpr m.env eR.label ∧
    H.edgeMark e = eR.mark
  /-- Created RHS edges connect RHS node images with RHS label and mark. -/
  created_edge : ∀ eR ∈ r.rhsEdges, eR.id ∉ r.lhsEdgeIds →
    let e := alloc.newEdge eR.id
    H.src e = rhsNodeImg r m alloc eR.src ∧
    H.tgt e = rhsNodeImg r m alloc eR.tgt ∧
    H.edgeLabel e = evalLabelExpr m.env eR.label ∧
    H.edgeMark e = eR.mark
  /-- Untouched host edges retain source, target, label, and mark. -/
  preserved_edge : ∀ e ∈ G.edges, (∀ re ∈ r.lhsEdges, m.edgeMap re.id ≠ e) →
    H.src e = G.src e ∧ H.tgt e = G.tgt e ∧
    H.edgeLabel e = G.edgeLabel e ∧ H.edgeMark e = G.edgeMark e

/-- Single-step GP 2 rule application: `G ⇒_r H` iff there exist a valid match and fresh
allocation whose DPO pushout result is `H`. -/
@[expose] public def RuleStep (r : Rule) (G H : HostGraph) : Prop :=
  ∃ (m : Match) (alloc : FreshAlloc r G), ValidMatch r G m ∧ PushoutResult r G H m alloc

/-- A rule is applicable to `G` iff some pushout result `H` exists. -/
@[expose] public def RuleApplicable (r : Rule) (G : HostGraph) : Prop :=
  ∃ H, RuleStep r G H

/-- A rule is well-formed when all node/edge IDs on each side are distinct and all RHS edge
endpoints refer to RHS nodes. -/
public structure WellFormedRule (r : Rule) : Prop where
  /-- LHS node IDs have no duplicates. -/
  lhsNodeNodup : r.lhsNodeIds.Nodup
  /-- RHS node IDs have no duplicates. -/
  rhsNodeNodup : r.rhsNodeIds.Nodup
  /-- LHS edge IDs have no duplicates. -/
  lhsEdgeNodup : r.lhsEdgeIds.Nodup
  /-- RHS edge IDs have no duplicates. -/
  rhsEdgeNodup : r.rhsEdgeIds.Nodup
  /-- Every RHS edge source is a RHS node ID. -/
  rhsEdgeSrc : ∀ e ∈ r.rhsEdges, e.src ∈ r.rhsNodeIds
  /-- Every RHS edge target is a RHS node ID. -/
  rhsEdgeTgt : ∀ e ∈ r.rhsEdges, e.tgt ∈ r.rhsNodeIds

/-- Canonical fresh allocation placing newly created nodes above `G.freshNodeId` and newly
created edges above `G.freshEdgeId`. -/
public def canonicalFreshAlloc (r : Rule) (G : HostGraph) : FreshAlloc r G where
  newNode := fun id ↦ G.freshNodeId + id
  newEdge := fun id ↦ G.freshEdgeId + id
  newNode_fresh := fun u _ _ ↦ G.freshNodeId_add_notMem u.id
  newNode_inj := fun _ _ _ _ _ _ h ↦ Nat.add_left_cancel h
  newEdge_fresh := fun e _ _ ↦ G.freshEdgeId_add_notMem e.id
  newEdge_inj := fun _ _ _ _ _ _ h ↦ Nat.add_left_cancel h

private theorem eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) :
    x = y := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd ⟨y, hy', heq.symm⟩ hnd.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd ⟨x, hx', heq⟩ hnd.1
      · exact ih hnd.2 hx' hy'

/-- Constructive pushout graph builder for a well-formed rule `r`, valid match `m`, and fresh
allocation `alloc`. -/
public noncomputable def buildPushout (r : Rule) (G : HostGraph) (m : Match)
    (alloc : FreshAlloc r G) (hwf : WellFormedRule r) (hvm : ValidMatch r G m) : HostGraph := by
  classical
  let delNodes : Finset ℕ :=
    ((r.lhsNodes.filter (fun u ↦ u.id ∉ r.rhsNodeIds)).map (fun u ↦ m.nodeMap u.id)).toFinset
  let addNodes : Finset ℕ :=
    ((r.rhsNodes.filter (fun u ↦ u.id ∉ r.lhsNodeIds)).map (fun u ↦ alloc.newNode u.id)).toFinset
  let newNodes : Finset ℕ := (G.nodes \ delNodes) ∪ addNodes
  let delEdges : Finset ℕ :=
    ((r.lhsEdges.filter (fun e ↦ e.id ∉ r.rhsEdgeIds)).map (fun e ↦ m.edgeMap e.id)).toFinset
  let addEdges : Finset ℕ :=
    ((r.rhsEdges.filter (fun e ↦ e.id ∉ r.lhsEdgeIds)).map (fun e ↦ alloc.newEdge e.id)).toFinset
  let newEdges : Finset ℕ := (G.edges \ delEdges) ∪ addEdges
  let findRhsNodeByHost (v : ℕ) : Option RuleNode :=
    r.rhsNodes.find? (fun uR ↦
      (uR.id ∈ r.lhsNodeIds ∧ m.nodeMap uR.id = v) ∨
      (uR.id ∉ r.lhsNodeIds ∧ alloc.newNode uR.id = v))
  let findLhsNode (id : ℕ) : Option RuleNode := r.lhsNodes.find? (fun uL ↦ uL.id = id)
  let findRhsEdgeByHost (e : ℕ) : Option RuleEdge :=
    r.rhsEdges.find? (fun eR ↦
      (eR.id ∈ r.lhsEdgeIds ∧ m.edgeMap eR.id = e) ∨
      (eR.id ∉ r.lhsEdgeIds ∧ alloc.newEdge eR.id = e))
  have hrhs_mem : ∀ id ∈ r.rhsNodeIds, rhsNodeImg r m alloc id ∈ newNodes := by
    intro id hid
    rcases List.mem_map.mp hid with ⟨uR, huR, rfl⟩
    dsimp only [rhsNodeImg]
    by_cases hl : uR.id ∈ r.lhsNodeIds
    · simp only [hl, ↓reduceIte]
      apply Finset.mem_union_left
      rw [Finset.mem_sdiff]
      rcases List.mem_map.mp hl with ⟨uL, huL, huLid⟩
      refine ⟨huLid ▸ hvm.nodeMem uL huL, ?_⟩
      intro hdel
      simp only [delNodes, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hdel
      rcases hdel with ⟨u', ⟨hu', hnotR⟩, heq⟩
      have heqid := hvm.nodeInj u' hu' uL huL (heq.trans (congrArg m.nodeMap huLid.symm))
      exact hnotR (heqid ▸ huLid ▸ hid)
    · simp only [hl, ↓reduceIte]
      apply Finset.mem_union_right
      simp only [addNodes, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨uR, ⟨huR, hl⟩, rfl⟩
  have hkept_end : ∀ e ∈ newEdges, findRhsEdgeByHost e = none →
      ∀ v, (v = G.src e ∨ v = G.tgt e) → v ∈ newNodes := by
    intro e he hfind v hv
    have heG : e ∈ G.edges := by
      rcases Finset.mem_union.mp he with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).1
      · simp only [addEdges, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at h2
        rcases h2 with ⟨eR, ⟨heR, hnotL⟩, rfl⟩
        have hsome : (findRhsEdgeByHost (alloc.newEdge eR.id)).isSome = true :=
          List.find?_isSome.mpr ⟨eR, heR, by simp [hnotL]⟩
        rw [hfind] at hsome
        cases hsome
    apply Finset.mem_union_left
    rw [Finset.mem_sdiff]
    refine ⟨match hv with | Or.inl h => h ▸ G.src_mem e heG | Or.inr h => h ▸ G.tgt_mem e heG, ?_⟩
    intro hdel
    simp only [delNodes, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hdel
    rcases hdel with ⟨uL, ⟨huL, hnotR⟩, hveq⟩
    have hinc : G.src e = m.nodeMap uL.id ∨ G.tgt e = m.nodeMap uL.id :=
      hv.imp (fun h ↦ h.symm.trans hveq.symm) (fun h ↦ h.symm.trans hveq.symm)
    obtain ⟨re, hre, hre_eq⟩ := hvm.dangling uL huL hnotR e heG hinc
    rcases Finset.mem_union.mp he with h1 | h2
    · have hnotDel := (Finset.mem_sdiff.mp h1).2
      have hinR : re.id ∈ r.rhsEdgeIds := by
        by_contra hnotRe
        apply hnotDel
        simp only [delEdges, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨re, ⟨hre, hnotRe⟩, hre_eq⟩
      rcases List.mem_map.mp hinR with ⟨eR, heR, heRid⟩
      have hsome : (findRhsEdgeByHost e).isSome = true := by
        apply List.find?_isSome.mpr
        refine ⟨eR, heR, ?_⟩
        simp only [decide_eq_true_eq]
        left
        refine ⟨?_, heRid.symm ▸ hre_eq⟩
        exact heRid.symm ▸ List.mem_map.mpr ⟨re, hre, rfl⟩
      rw [hfind] at hsome
      cases hsome
    · simp only [addEdges, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at h2
      rcases h2 with ⟨eR, ⟨heR, hnotL⟩, hEq⟩
      exact alloc.newEdge_fresh eR heR hnotL (hEq ▸ heG)
  refine
    { nodes := newNodes
      edges := newEdges
      src := fun e ↦ match findRhsEdgeByHost e with
        | some eR => rhsNodeImg r m alloc eR.src
        | none => G.src e
      tgt := fun e ↦ match findRhsEdgeByHost e with
        | some eR => rhsNodeImg r m alloc eR.tgt
        | none => G.tgt e
      nodeLabel := fun v ↦ match findRhsNodeByHost v with
        | some uR => evalLabelExpr m.env uR.label
        | none => G.nodeLabel v
      nodeMark := fun v ↦ match findRhsNodeByHost v with
        | some uR =>
          if uR.id ∈ r.lhsNodeIds then uR.mark.apply (G.nodeMark v)
          else uR.mark.apply .none
        | none => G.nodeMark v
      roots := newNodes.filter (fun v ↦ match findRhsNodeByHost v with
        | some uR =>
          if uR.rooted then true
          else match findLhsNode uR.id with
            | some uL => if uL.rooted then false else decide (v ∈ G.roots)
            | none => false
        | none => decide (v ∈ G.roots))
      edgeLabel := fun e ↦ match findRhsEdgeByHost e with
        | some eR => evalLabelExpr m.env eR.label
        | none => G.edgeLabel e
      edgeMark := fun e ↦ match findRhsEdgeByHost e with
        | some eR => eR.mark
        | none => G.edgeMark e
      src_mem := ?_
      tgt_mem := ?_
      roots_sub := Finset.filter_subset _ _ }
  · intro e he
    cases hfind : findRhsEdgeByHost e with
    | some eR => exact hrhs_mem eR.src (hwf.rhsEdgeSrc eR (List.mem_of_find?_eq_some hfind))
    | none => exact hkept_end e he hfind (G.src e) (Or.inl rfl)
  · intro e he
    cases hfind : findRhsEdgeByHost e with
    | some eR => exact hrhs_mem eR.tgt (hwf.rhsEdgeTgt eR (List.mem_of_find?_eq_some hfind))
    | none => exact hkept_end e he hfind (G.tgt e) (Or.inr rfl)

/-- Every well-formed rule `r` with a valid match `m` and fresh allocation `alloc` has a
pushout result (`buildPushout`). -/
public theorem buildPushout_spec (r : Rule) (G : HostGraph) (m : Match)
    (alloc : FreshAlloc r G) (hwf : WellFormedRule r) (hvm : ValidMatch r G m) :
    PushoutResult r G (buildPushout r G m alloc hwf hvm) m alloc := by
  classical
  have huniqNode : ∀ u₁ ∈ r.rhsNodes, ∀ u₂ ∈ r.rhsNodes, u₁.id = u₂.id → u₁ = u₂ :=
    fun _ hu₁ _ hu₂ hid ↦ eq_of_nodup_map hwf.rhsNodeNodup hu₁ hu₂ hid
  have huniqLhsNode : ∀ u₁ ∈ r.lhsNodes, ∀ u₂ ∈ r.lhsNodes, u₁.id = u₂.id → u₁ = u₂ :=
    fun _ hu₁ _ hu₂ hid ↦ eq_of_nodup_map hwf.lhsNodeNodup hu₁ hu₂ hid
  have huniqEdge : ∀ e₁ ∈ r.rhsEdges, ∀ e₂ ∈ r.rhsEdges, e₁.id = e₂.id → e₁ = e₂ :=
    fun _ he₁ _ he₂ hid ↦ eq_of_nodup_map hwf.rhsEdgeNodup he₁ he₂ hid
  have hfindNode_iface : ∀ uL ∈ r.lhsNodes, ∀ uR ∈ r.rhsNodes, uL.id = uR.id →
      r.rhsNodes.find? (fun u ↦
        decide ((u.id ∈ r.lhsNodeIds ∧ m.nodeMap u.id = m.nodeMap uL.id) ∨
          (u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = m.nodeMap uL.id))) = some uR := by
    intro uL huL uR huR hid
    have hsat : decide ((uR.id ∈ r.lhsNodeIds ∧ m.nodeMap uR.id = m.nodeMap uL.id) ∨
        (uR.id ∉ r.lhsNodeIds ∧ alloc.newNode uR.id = m.nodeMap uL.id)) = true := by
      simp [← hid, Rule.lhsNodeIds, List.mem_map.mpr ⟨uL, huL, rfl⟩]
    cases hf : r.rhsNodes.find? (fun u ↦
        decide ((u.id ∈ r.lhsNodeIds ∧ m.nodeMap u.id = m.nodeMap uL.id) ∨
          (u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = m.nodeMap uL.id))) with
    | none =>
      have := List.find?_eq_none.mp hf uR huR
      rw [hsat] at this
      exact absurd rfl this
    | some u' =>
      have hu' : u' ∈ r.rhsNodes := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rcases hp' with ⟨hinL, heq⟩ | ⟨hnotL, heq⟩
      · rcases List.mem_map.mp hinL with ⟨uL', huL', hEqId⟩
        have := hvm.nodeInj uL' huL' uL huL (hEqId.symm ▸ heq)
        exact congrArg some (huniqNode u' hu' uR huR (hEqId.symm.trans (this.trans hid)))
      · exact absurd (heq.symm ▸ hvm.nodeMem uL huL) (alloc.newNode_fresh u' hu' hnotL)
  have hfindNode_new : ∀ uR ∈ r.rhsNodes, uR.id ∉ r.lhsNodeIds →
      r.rhsNodes.find? (fun u ↦
        decide ((u.id ∈ r.lhsNodeIds ∧ m.nodeMap u.id = alloc.newNode uR.id) ∨
          (u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = alloc.newNode uR.id))) = some uR := by
    intro uR huR hnotL
    have hsat : decide ((uR.id ∈ r.lhsNodeIds ∧ m.nodeMap uR.id = alloc.newNode uR.id) ∨
        (uR.id ∉ r.lhsNodeIds ∧ alloc.newNode uR.id = alloc.newNode uR.id)) = true := by
      simp [hnotL]
    cases hf : r.rhsNodes.find? (fun u ↦
        decide ((u.id ∈ r.lhsNodeIds ∧ m.nodeMap u.id = alloc.newNode uR.id) ∨
          (u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = alloc.newNode uR.id))) with
    | none =>
      have := List.find?_eq_none.mp hf uR huR
      rw [hsat] at this
      exact absurd rfl this
    | some u' =>
      have hu' : u' ∈ r.rhsNodes := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rcases hp' with ⟨hinL, heq⟩ | ⟨hnotL', heq⟩
      · rcases List.mem_map.mp hinL with ⟨uL', huL', hEqId⟩
        exact absurd (heq ▸ hEqId ▸ hvm.nodeMem uL' huL') (alloc.newNode_fresh uR huR hnotL)
      · have := alloc.newNode_inj u' hu' hnotL' uR huR hnotL heq
        exact congrArg some (huniqNode u' hu' uR huR this)
  have hfindNode_none : ∀ v ∈ G.nodes, (∀ u ∈ r.lhsNodes, m.nodeMap u.id ≠ v) →
      r.rhsNodes.find? (fun u ↦
        decide ((u.id ∈ r.lhsNodeIds ∧ m.nodeMap u.id = v) ∨
          (u.id ∉ r.lhsNodeIds ∧ alloc.newNode u.id = v))) = none := by
    intro v hv hnot
    apply List.find?_eq_none.mpr
    intro u hu
    simp only [decide_eq_true_eq, not_or, not_and]
    refine ⟨fun hinL heq ↦ ?_, fun hnotL heq ↦ alloc.newNode_fresh u hu hnotL (heq.symm ▸ hv)⟩
    rcases List.mem_map.mp hinL with ⟨uL, huL, hEqId⟩
    exact hnot uL huL (hEqId.symm ▸ heq)
  have hfindLhs_eq : ∀ uL ∈ r.lhsNodes,
      r.lhsNodes.find? (fun u ↦ decide (u.id = uL.id)) = some uL := by
    intro uL huL
    cases hf : r.lhsNodes.find? (fun u ↦ decide (u.id = uL.id)) with
    | none =>
      have := List.find?_eq_none.mp hf uL huL
      simp at this
    | some u' =>
      have hu' := List.mem_of_find?_eq_some hf
      have hid := List.find?_some hf
      simp only [decide_eq_true_eq] at hid
      exact congrArg some (huniqLhsNode u' hu' uL huL hid)
  have hfindLhs_none : ∀ id, id ∉ r.lhsNodeIds →
      r.lhsNodes.find? (fun u ↦ decide (u.id = id)) = none := by
    intro id hnot
    apply List.find?_eq_none.mpr
    intro u hu
    simp only [decide_eq_true_eq]
    intro heq
    exact hnot (List.mem_map.mpr ⟨u, hu, heq⟩)
  have hfindEdge_iface : ∀ eL ∈ r.lhsEdges, ∀ eR ∈ r.rhsEdges, eL.id = eR.id →
      r.rhsEdges.find? (fun e ↦
        decide ((e.id ∈ r.lhsEdgeIds ∧ m.edgeMap e.id = m.edgeMap eL.id) ∨
          (e.id ∉ r.lhsEdgeIds ∧ alloc.newEdge e.id = m.edgeMap eL.id))) = some eR := by
    intro eL heL eR heR hid
    have hsat : decide ((eR.id ∈ r.lhsEdgeIds ∧ m.edgeMap eR.id = m.edgeMap eL.id) ∨
        (eR.id ∉ r.lhsEdgeIds ∧ alloc.newEdge eR.id = m.edgeMap eL.id)) = true := by
      simp [← hid, Rule.lhsEdgeIds, List.mem_map.mpr ⟨eL, heL, rfl⟩]
    cases hf : r.rhsEdges.find? (fun e ↦
        decide ((e.id ∈ r.lhsEdgeIds ∧ m.edgeMap e.id = m.edgeMap eL.id) ∨
          (e.id ∉ r.lhsEdgeIds ∧ alloc.newEdge e.id = m.edgeMap eL.id))) with
    | none =>
      have := List.find?_eq_none.mp hf eR heR
      rw [hsat] at this
      exact absurd rfl this
    | some e' =>
      have he' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rcases hp' with ⟨hinL, heq⟩ | ⟨hnotL, heq⟩
      · rcases List.mem_map.mp hinL with ⟨eL', heL', hEqId⟩
        have := hvm.edgeInj eL' heL' eL heL (hEqId.symm ▸ heq)
        exact congrArg some (huniqEdge e' he' eR heR (hEqId.symm.trans (this.trans hid)))
      · exact absurd (heq.symm ▸ hvm.edgeMem eL heL) (alloc.newEdge_fresh e' he' hnotL)
  have hfindEdge_new : ∀ eR ∈ r.rhsEdges, eR.id ∉ r.lhsEdgeIds →
      r.rhsEdges.find? (fun e ↦
        decide ((e.id ∈ r.lhsEdgeIds ∧ m.edgeMap e.id = alloc.newEdge eR.id) ∨
          (e.id ∉ r.lhsEdgeIds ∧ alloc.newEdge e.id = alloc.newEdge eR.id))) = some eR := by
    intro eR heR hnotL
    have hsat : decide ((eR.id ∈ r.lhsEdgeIds ∧ m.edgeMap eR.id = alloc.newEdge eR.id) ∨
        (eR.id ∉ r.lhsEdgeIds ∧ alloc.newEdge eR.id = alloc.newEdge eR.id)) = true := by
      simp [hnotL]
    cases hf : r.rhsEdges.find? (fun e ↦
        decide ((e.id ∈ r.lhsEdgeIds ∧ m.edgeMap e.id = alloc.newEdge eR.id) ∨
          (e.id ∉ r.lhsEdgeIds ∧ alloc.newEdge e.id = alloc.newEdge eR.id))) with
    | none =>
      have := List.find?_eq_none.mp hf eR heR
      rw [hsat] at this
      exact absurd rfl this
    | some e' =>
      have he' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rcases hp' with ⟨hinL, heq⟩ | ⟨hnotL', heq⟩
      · rcases List.mem_map.mp hinL with ⟨eL', heL', hEqId⟩
        exact absurd (heq ▸ hEqId ▸ hvm.edgeMem eL' heL') (alloc.newEdge_fresh eR heR hnotL)
      · have := alloc.newEdge_inj e' he' hnotL' eR heR hnotL heq
        exact congrArg some (huniqEdge e' he' eR heR this)
  have hfindEdge_none : ∀ e ∈ G.edges, (∀ re ∈ r.lhsEdges, m.edgeMap re.id ≠ e) →
      r.rhsEdges.find? (fun re ↦
        decide ((re.id ∈ r.lhsEdgeIds ∧ m.edgeMap re.id = e) ∨
          (re.id ∉ r.lhsEdgeIds ∧ alloc.newEdge re.id = e))) = none := by
    intro e he hnot
    apply List.find?_eq_none.mpr
    intro re hre
    simp only [decide_eq_true_eq, not_or, not_and]
    refine ⟨fun hinL heq ↦ ?_, fun hnotL heq ↦ alloc.newEdge_fresh re hre hnotL (heq.symm ▸ he)⟩
    rcases List.mem_map.mp hinL with ⟨eL, heL, hEqId⟩
    exact hnot eL heL (hEqId.symm ▸ heq)
  constructor
  · intro v
    simp only [buildPushout, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_assoc, ne_eq]
  · intro e
    simp only [buildPushout, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_assoc, ne_eq]
  · intro uL huL uR huR hid
    have hmemH : m.nodeMap uL.id ∈ (buildPushout r G m alloc hwf hvm).nodes := by
      simp only [buildPushout, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
        List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_imp]
      left
      refine ⟨hvm.nodeMem uL huL, fun u' hu' hnotR heq ↦ ?_⟩
      have := hvm.nodeInj u' hu' uL huL heq
      exact hnotR (this ▸ hid ▸ List.mem_map.mpr ⟨uR, huR, rfl⟩)
    have hf := hfindNode_iface uL huL uR huR hid
    have hfl := hfindLhs_eq uL huL
    have hinL : uR.id ∈ r.lhsNodeIds := hid ▸ List.mem_map.mpr ⟨uL, huL, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildPushout, hf]
    · simp only [buildPushout, hf, hinL, ↓reduceIte]
    · simp only [buildPushout, Finset.mem_filter, hf, ← hid, hfl]
      change (m.nodeMap uL.id ∈ (buildPushout r G m alloc hwf hvm).nodes ∧ _) ↔ _
      rw [and_iff_right hmemH]
      cases uR.rooted <;> cases uL.rooted <;> simp
  · intro uR huR hnotL
    have hmemH : alloc.newNode uR.id ∈ (buildPushout r G m alloc hwf hvm).nodes := by
      simp only [buildPushout, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨uR, ⟨huR, hnotL⟩, rfl⟩
    have hf := hfindNode_new uR huR hnotL
    have hfl := hfindLhs_none uR.id hnotL
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildPushout, hf]
    · simp only [buildPushout, hf, hnotL, ↓reduceIte]
    · simp only [buildPushout, Finset.mem_filter, hf, hfl]
      change (alloc.newNode uR.id ∈ (buildPushout r G m alloc hwf hvm).nodes ∧ _) ↔ _
      rw [and_iff_right hmemH]
      cases uR.rooted <;> simp
  · intro v hv hnot
    have hmemH : v ∈ (buildPushout r G m alloc hwf hvm).nodes := by
      simp only [buildPushout, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
        List.mem_map, List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_imp]
      exact Or.inl ⟨hv, fun u hu _ heq ↦ hnot u hu heq⟩
    have hf := hfindNode_none v hv hnot
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildPushout, hf]
    · simp only [buildPushout, hf]
    · simp only [buildPushout, Finset.mem_filter, hf, decide_eq_true_eq]
      change (v ∈ (buildPushout r G m alloc hwf hvm).nodes ∧ _) ↔ _
      rw [and_iff_right hmemH]
  · intro eL heL eR heR hid
    have hf := hfindEdge_iface eL heL eR heR hid
    simp only [buildPushout, hf, and_self]
  · intro eR heR hnotL
    have hf := hfindEdge_new eR heR hnotL
    simp only [buildPushout, hf, and_self]
  · intro e he hnot
    have hf := hfindEdge_none e he hnot
    simp only [buildPushout, hf, and_self]

/-- A well-formed rule with a valid match is always applicable. -/
public theorem RuleApplicable.of_validMatch {r : Rule} {G : HostGraph} {m : Match}
    (hwf : WellFormedRule r) (hvm : ValidMatch r G m) : RuleApplicable r G :=
  let alloc := canonicalFreshAlloc r G
  ⟨buildPushout r G m alloc hwf hvm, m, alloc, hvm, buildPushout_spec r G m alloc hwf hvm⟩

/-- GP 2 program syntax (Plump 2017; Figure 2 of `arXiv:2601.03897`). -/
public inductive Prog where
  /-- Do-nothing command (`skip`). -/
  | skip
  /-- Always-failing command (`fail`). -/
  | fail
  /-- Exit the innermost enclosing `!` loop (`break`). -/
  | brk
  /-- Single rule call. -/
  | rule : Rule → Prog
  /-- Nondeterministic choice over a finite rule set `{r₁, ..., rₖ}`. -/
  | ruleSet : List Rule → Prog
  /-- Sequential composition `P; Q`. -/
  | seq : Prog → Prog → Prog
  /-- Conditional `if C then P else Q` (discards changes made by `C`). -/
  | ifThenElse : Prog → Prog → Prog → Prog
  /-- Transactional conditional `try C then P else Q` (keeps changes made by `C` on success). -/
  | tryThenElse : Prog → Prog → Prog → Prog
  /-- As-long-as-possible loop `P!`. -/
  | loop : Prog → Prog

/-- Syntactic sugar `try C` (succeeds whether `C` succeeds or fails). -/
@[expose] public def Prog.tryOnly (C : Prog) : Prog :=
  .tryThenElse C .skip .skip

/-- Syntactic sugar `try C else Q`. -/
@[expose] public def Prog.tryElse (C Q : Prog) : Prog :=
  .tryThenElse C .skip Q

/-- Syntactic sugar `try C then P`. -/
@[expose] public def Prog.tryThen (C P : Prog) : Prog :=
  .tryThenElse C P .skip

/-- Outcome of evaluating a GP 2 program on a host graph. -/
public inductive Outcome where
  /-- Normal termination returning a host graph. -/
  | ok : HostGraph → Outcome
  /-- Command failure. -/
  | failed : Outcome
  /-- Loop exit triggered by `break`, carrying the current host graph. -/
  | broken : HostGraph → Outcome

/-- Aggregate matching/application work of attempting a finite rule set `rs` on `G`. -/
@[expose] public def ruleSetCost (cost : HostGraph → Rule → ℕ) (G : HostGraph)
    (rs : List Rule) : ℕ :=
  rs.foldl (fun acc r ↦ acc + cost G r) 0

/-- Big-step GP 2 structural operational semantics parameterized by a per-rule work cost `cost`,
tracking exact rule-attempt steps (`steps`) and total work (`work`). -/
public inductive Eval (cost : HostGraph → Rule → ℕ) :
    Prog → HostGraph → Outcome → ℕ → ℕ → Prop where
  /-- `skip` succeeds with 0 steps and 0 work. -/
  | skip (G : HostGraph) : Eval cost .skip G (.ok G) 0 0
  /-- `fail` fails with 0 steps and 0 work. -/
  | fail (G : HostGraph) : Eval cost .fail G .failed 0 0
  /-- `break` yields `.broken G` with 0 steps and 0 work. -/
  | brk (G : HostGraph) : Eval cost .brk G (.broken G) 0 0
  /-- Successful single-rule application. -/
  | ruleOk {r : Rule} {G H : HostGraph} :
      RuleStep r G H → Eval cost (.rule r) G (.ok H) 1 (cost G r)
  /-- Failed single-rule application (inapplicable rule). -/
  | ruleFail {r : Rule} {G : HostGraph} :
      ¬ RuleApplicable r G → Eval cost (.rule r) G .failed 1 (cost G r)
  /-- Successful rule-set application choosing an applicable rule `r ∈ rs`. -/
  | ruleSetOk {rs : List Rule} {r : Rule} {G H : HostGraph} :
      r ∈ rs → RuleStep r G H → Eval cost (.ruleSet rs) G (.ok H) 1 (ruleSetCost cost G rs)
  /-- Failed rule-set application when no rule in `rs` is applicable. -/
  | ruleSetFail {rs : List Rule} {G : HostGraph} :
      (∀ r ∈ rs, ¬ RuleApplicable r G) →
      Eval cost (.ruleSet rs) G .failed 1 (ruleSetCost cost G rs)
  /-- Sequential composition when the first command succeeds. -/
  | seqOk {P Q : Prog} {G H : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost P G (.ok H) s₁ w₁ → Eval cost Q H res s₂ w₂ →
      Eval cost (.seq P Q) G res (s₁ + s₂) (w₁ + w₂)
  /-- Sequential composition propagating failure. -/
  | seqFail {P Q : Prog} {G : HostGraph} {s w : ℕ} :
      Eval cost P G .failed s w → Eval cost (.seq P Q) G .failed s w
  /-- Sequential composition propagating `break`. -/
  | seqBrk {P Q : Prog} {G H : HostGraph} {s w : ℕ} :
      Eval cost P G (.broken H) s w → Eval cost (.seq P Q) G (.broken H) s w
  /-- `if C then P else Q` when `C` succeeds (discarding `C`'s resulting graph `H`). -/
  | ifOk {C P Q : Prog} {G H : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost C G (.ok H) s₁ w₁ → Eval cost P G res s₂ w₂ →
      Eval cost (.ifThenElse C P Q) G res (s₁ + s₂) (w₁ + w₂)
  /-- `if C then P else Q` when `C` fails. -/
  | ifFail {C P Q : Prog} {G : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost C G .failed s₁ w₁ → Eval cost Q G res s₂ w₂ →
      Eval cost (.ifThenElse C P Q) G res (s₁ + s₂) (w₁ + w₂)
  /-- `if C then P else Q` propagating `break` from `C`. -/
  | ifBrk {C P Q : Prog} {G H : HostGraph} {s w : ℕ} :
      Eval cost C G (.broken H) s w → Eval cost (.ifThenElse C P Q) G (.broken H) s w
  /-- `try C then P else Q` when `C` succeeds (keeping `C`'s resulting graph `H`). -/
  | tryOk {C P Q : Prog} {G H : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost C G (.ok H) s₁ w₁ → Eval cost P H res s₂ w₂ →
      Eval cost (.tryThenElse C P Q) G res (s₁ + s₂) (w₁ + w₂)
  /-- `try C then P else Q` when `C` fails. -/
  | tryFail {C P Q : Prog} {G : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost C G .failed s₁ w₁ → Eval cost Q G res s₂ w₂ →
      Eval cost (.tryThenElse C P Q) G res (s₁ + s₂) (w₁ + w₂)
  /-- `try C then P else Q` propagating `break` from `C`. -/
  | tryBrk {C P Q : Prog} {G H : HostGraph} {s w : ℕ} :
      Eval cost C G (.broken H) s w → Eval cost (.tryThenElse C P Q) G (.broken H) s w
  /-- Loop iteration continuing after body succeeds. -/
  | loopStep {P : Prog} {G H : HostGraph} {res : Outcome} {s₁ w₁ s₂ w₂ : ℕ} :
      Eval cost P G (.ok H) s₁ w₁ → Eval cost (.loop P) H res s₂ w₂ →
      Eval cost (.loop P) G res (s₁ + s₂) (w₁ + w₂)
  /-- Loop terminating normally upon body failure, restoring `G`. -/
  | loopFail {P : Prog} {G : HostGraph} {s w : ℕ} :
      Eval cost P G .failed s w → Eval cost (.loop P) G (.ok G) s w
  /-- Loop terminating normally upon `break`, keeping `H`. -/
  | loopBrk {P : Prog} {G H : HostGraph} {s w : ℕ} :
      Eval cost P G (.broken H) s w → Eval cost (.loop P) G (.ok H) s w

/-- Concrete worst-case rooted-matching and graph-update work bound for applying `r` to `G`
using mark-separated unmarked/red adjacency lists (`G.maxCoreDeg`). -/
@[expose] public def rootedMatchWork (G : HostGraph) (r : Rule) : ℕ :=
  (G.roots.card + 1) ^ r.lhsRootCount * (G.maxCoreDeg + 1) ^ r.lhsNodes.length +
    r.rhsNodes.length + r.rhsEdges.length + 1

/-- Concrete worst-case rooted-matching and graph-update work bound using total vertex degree
`G.maxTotalDeg` (including incoming dashed search edges). -/
@[expose] public def totalDegMatchWork (G : HostGraph) (r : Rule) : ℕ :=
  (G.roots.card + 1) ^ r.lhsRootCount * (G.maxTotalDeg + 1) ^ r.lhsNodes.length +
    r.rhsNodes.length + r.rhsEdges.length + 1

/-- A rule with an empty LHS has `rootedMatchWork` equal to
`r.rhsNodes.length + r.rhsEdges.length + 2`. -/
public theorem rootedMatchWork_of_lhsNodes_nil {G : HostGraph} {r : Rule}
    (h : r.lhsNodes = []) :
    rootedMatchWork G r = r.rhsNodes.length + r.rhsEdges.length + 2 := by
  simp [rootedMatchWork, Rule.lhsRootCount, h]
  omega

/-- Monotonicity of `ruleSetCost` with respect to pointwise bounds on `cost`. -/
public theorem ruleSetCost_le_of_forall {cost : HostGraph → Rule → ℕ} {G : HostGraph}
    {rs : List Rule} {B : ℕ} (h : ∀ r ∈ rs, cost G r ≤ B) :
    ruleSetCost cost G rs ≤ rs.length * B := by
  dsimp only [ruleSetCost]
  have aux : ∀ (l : List Rule) (init : ℕ),
      (∀ r ∈ l, cost G r ≤ B) →
      l.foldl (fun acc r ↦ acc + cost G r) init ≤ init + l.length * B := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons r rs ih =>
      intro init hr
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (init + cost G r) (fun r' hr' ↦ hr r' (List.mem_cons_of_mem _ hr'))
      have h2 := hr r (List.mem_cons_self ..)
      linarith
  simpa using aux rs 0 h

/-- Constant upper bound on `rootedMatchWork` whenever root count, core degree, and rule size
are uniformly bounded. -/
public theorem rootedMatchWork_le {G : HostGraph} {r : Rule} {R D K N M : ℕ}
    (hR : G.roots.card ≤ R) (hD : G.maxCoreDeg ≤ D)
    (hK : r.lhsRootCount ≤ K) (hN : r.lhsNodes.length ≤ N)
    (hM : r.rhsNodes.length + r.rhsEdges.length ≤ M) :
    rootedMatchWork G r ≤ (R + 1) ^ K * (D + 1) ^ N + M + 1 := by
  dsimp only [rootedMatchWork]
  have h1 : (G.roots.card + 1) ^ r.lhsRootCount ≤ (R + 1) ^ K :=
    Nat.pow_le_pow_left (by omega) r.lhsRootCount |>.trans
      (Nat.pow_le_pow_right (by omega) hK)
  have h2 : (G.maxCoreDeg + 1) ^ r.lhsNodes.length ≤ (D + 1) ^ N :=
    Nat.pow_le_pow_left (by omega) r.lhsNodes.length |>.trans
      (Nat.pow_le_pow_right (by omega) hN)
  have h3 := Nat.mul_le_mul h1 h2
  omega

/-- Constant upper bound on `totalDegMatchWork` whenever root count, total degree, and rule size
are uniformly bounded. -/
public theorem totalDegMatchWork_le {G : HostGraph} {r : Rule} {R D K N M : ℕ}
    (hR : G.roots.card ≤ R) (hD : G.maxTotalDeg ≤ D)
    (hK : r.lhsRootCount ≤ K) (hN : r.lhsNodes.length ≤ N)
    (hM : r.rhsNodes.length + r.rhsEdges.length ≤ M) :
    totalDegMatchWork G r ≤ (R + 1) ^ K * (D + 1) ^ N + M + 1 := by
  dsimp only [totalDegMatchWork]
  have h1 : (G.roots.card + 1) ^ r.lhsRootCount ≤ (R + 1) ^ K :=
    Nat.pow_le_pow_left (by omega) r.lhsRootCount |>.trans
      (Nat.pow_le_pow_right (by omega) hK)
  have h2 : (G.maxTotalDeg + 1) ^ r.lhsNodes.length ≤ (D + 1) ^ N :=
    Nat.pow_le_pow_left (by omega) r.lhsNodes.length |>.trans
      (Nat.pow_le_pow_right (by omega) hN)
  have h3 := Nat.mul_le_mul h1 h2
  omega

/-- Every derivation under `cost₁` yields a derivation of the same outcome and step count under
any other work cost model `cost₂`. -/
public theorem Eval.changeCost {cost₁ cost₂ : HostGraph → Rule → ℕ} {P : Prog} {G : HostGraph}
    {res : Outcome} {s w₁ : ℕ} (h : Eval cost₁ P G res s w₁) :
    ∃ w₂, Eval cost₂ P G res s w₂ := by
  induction h with
  | skip G => exact ⟨0, .skip G⟩
  | fail G => exact ⟨0, .fail G⟩
  | brk G => exact ⟨0, .brk G⟩
  | ruleOk hs => exact ⟨cost₂ _ _, .ruleOk hs⟩
  | ruleFail hf => exact ⟨cost₂ _ _, .ruleFail hf⟩
  | ruleSetOk hmem hs => exact ⟨ruleSetCost cost₂ _ _, .ruleSetOk hmem hs⟩
  | ruleSetFail hf => exact ⟨ruleSetCost cost₂ _ _, .ruleSetFail hf⟩
  | seqOk _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .seqOk h₁ h₂⟩
  | seqFail _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .seqFail h⟩
  | seqBrk _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .seqBrk h⟩
  | ifOk _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .ifOk h₁ h₂⟩
  | ifFail _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .ifFail h₁ h₂⟩
  | ifBrk _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .ifBrk h⟩
  | tryOk _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .tryOk h₁ h₂⟩
  | tryFail _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .tryFail h₁ h₂⟩
  | tryBrk _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .tryBrk h⟩
  | loopStep _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, h₁⟩
    rcases ih₂ with ⟨w₂, h₂⟩
    exact ⟨w₁ + w₂, .loopStep h₁ h₂⟩
  | loopFail _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .loopFail h⟩
  | loopBrk _ ih => rcases ih with ⟨w, h⟩; exact ⟨w, .loopBrk h⟩

end Papers.arxiv_2601_03897

end
