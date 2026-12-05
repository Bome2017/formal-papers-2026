module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.Defs
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Binary-Encoded Complexity Instances for Stackelberg Vertex Cover on Trees

This module defines the binary-encoded Turing-machine decision problems and parameters used to
state the formal complexity-class theorems of Dominik Scheder and Johannes Tantow, *Solving
Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`):

* `StackelbergVCTreeInstance` and `StackelbergVCTree`: tree instances with binary integer weights
  and target revenue `target : ℕ`, used for `FPT` parameterized by visibility (`treeVisibility`),
  `P` on LCA trees (`StackelbergVCLCA`), and `FPT` parameterized by maximum fixed-price weight
  (`maxFixedWeight`).
* `StackelbergVCCommitInstance` and `StackelbergVCSingleCommit`: tree instances with a single
  vertex commitment, used for the `NP`-hardness theorem (`NPCommitment`).

## Main definitions

* `Papers.arxiv_2607_16078.weightLookup`.
* `Papers.arxiv_2607_16078.StackelbergVCTreeInstance`, `encStackelbergVCTreeInstance`,
  `StackelbergVCTree`, `treeVisibility`, `StackelbergVCLCA`, `maxFixedWeight`.
* `Papers.arxiv_2607_16078.StackelbergVCCommitInstance`, `encStackelbergVCCommitInstance`,
  `StackelbergVCSingleCommit`.

## Main results

* `Papers.arxiv_2607_16078.weightLookup_le_maxFixedWeight`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-- Look up the integer weight of vertex `v` in an association list `weights`, defaulting to `0`. -/
def weightLookup (weights : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match weights.find? (fun p => p.1 == v) with
  | some (_, w) => w
  | none => 0

theorem weightLookup_eq_of_find? {weights : List (ℕ × ℕ)} {v w : ℕ}
    (h : weights.find? (fun p => p.1 == v) = some (v, w)) :
    weightLookup weights v = w := by
  simp [weightLookup, h]

theorem weightLookup_eq_zero_of_not_mem {weights : List (ℕ × ℕ)} {v : ℕ}
    (h : ∀ p ∈ weights, p.1 ≠ v) :
    weightLookup weights v = 0 := by
  dsimp only [weightLookup]
  cases hf : weights.find? (fun p => p.1 == v) with
  | none => rfl
  | some p =>
    have hp := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    exact absurd (beq_iff_eq.mp hp) (h p hmem)

/-- A binary-encoded instance of the Stackelberg Vertex Cover decision problem on trees:
an explicit finite graph `graph`, list of priceable vertex labels `priceable`, list of
`(vertex, weight)` pairs `weights` (in binary), and binary target revenue `target`. -/
@[ext]
structure StackelbergVCTreeInstance where
  /-- Underlying finite undirected graph. -/
  graph : Graph
  /-- List of priceable vertex labels `P`. -/
  priceable : List ℕ
  /-- Association list of `(vertex, weight)` pairs for fixed-price vertices. -/
  weights : List (ℕ × ℕ)
  /-- Target revenue threshold. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary Turing-machine encoding of `StackelbergVCTreeInstance`. -/
enc_structure encStackelbergVCTreeInstance : StackelbergVCTreeInstance where
  graph : encGraph,
  priceable : (encList encNat),
  weights : (encList (encPair encNat encNat)),
  target : encNat

/-- Priceable vertices of `inst` in its induced vertex subtype `{v // v ∈ inst.graph.vertices}`. -/
def StackelbergVCTreeInstance.toPriceable (inst : StackelbergVCTreeInstance) :
    Finset {v // v ∈ inst.graph.vertices} :=
  Finset.univ.filter (fun v => v.1 ∈ inst.priceable)

@[simp]
theorem StackelbergVCTreeInstance.mem_toPriceable (inst : StackelbergVCTreeInstance)
    (v : {u // u ∈ inst.graph.vertices}) :
    v ∈ inst.toPriceable ↔ v.1 ∈ inst.priceable := by
  simp [StackelbergVCTreeInstance.toPriceable]

/-- Weight function `V → ℝ≥0` of `inst` induced by `inst.weights`. -/
def StackelbergVCTreeInstance.toWeight (inst : StackelbergVCTreeInstance) :
    {v // v ∈ inst.graph.vertices} → ℝ≥0 :=
  fun v => (weightLookup inst.weights v.1 : ℝ≥0)

theorem StackelbergVCTreeInstance.toWeight_apply (inst : StackelbergVCTreeInstance)
    (v : {u // u ∈ inst.graph.vertices}) :
    inst.toWeight v = (weightLookup inst.weights v.1 : ℝ≥0) := by rfl

/-- The decision language **Stackelberg-VC on trees** (with binary integer weights): tree instances
whose optimal Stackelberg revenue is at least `inst.target`. -/
def StackelbergVCTree : Set StackelbergVCTreeInstance :=
  {inst | inst.graph.induced.IsTree ∧
    WithBot.some (inst.target : ℝ≥0∞) ≤
      optRev inst.graph.induced inst.toPriceable inst.toWeight Commitment.empty}

theorem mem_StackelbergVCTree_iff {inst : StackelbergVCTreeInstance} :
    inst ∈ StackelbergVCTree ↔
      inst.graph.induced.IsTree ∧
      WithBot.some (inst.target : ℝ≥0∞) ≤
        optRev inst.graph.induced inst.toPriceable inst.toWeight Commitment.empty := by rfl

/-- The visibility parameter of a `StackelbergVCTreeInstance` (Definition `def:visibility`). -/
noncomputable def treeVisibility (inst : StackelbergVCTreeInstance) : ℕ :=
  visibilityNum inst.graph.induced inst.toPriceable

theorem treeVisibility_eq (inst : StackelbergVCTreeInstance) :
    treeVisibility inst = visibilityNum inst.graph.induced inst.toPriceable := by rfl

/-- The decision language **Stackelberg-VC on LCA trees** (trees of visibility at most `2`). -/
def StackelbergVCLCA : Set StackelbergVCTreeInstance :=
  {inst | inst ∈ StackelbergVCTree ∧ treeVisibility inst ≤ 2}

theorem mem_StackelbergVCLCA_iff {inst : StackelbergVCTreeInstance} :
    inst ∈ StackelbergVCLCA ↔ inst ∈ StackelbergVCTree ∧ treeVisibility inst ≤ 2 := by rfl

/-- Maximum weight among all fixed-price vertices of `inst` (parameter `w_max` of Section 5 and
the abstract). -/
def maxFixedWeight (inst : StackelbergVCTreeInstance) : ℕ :=
  (inst.graph.vertices.filter (fun v => !(inst.priceable.contains v))).foldl
    (fun acc v => max acc (weightLookup inst.weights v)) 0

theorem maxFixedWeight_eq (inst : StackelbergVCTreeInstance) :
    maxFixedWeight inst =
      (inst.graph.vertices.filter (fun v => !(inst.priceable.contains v))).foldl
        (fun acc v => max acc (weightLookup inst.weights v)) 0 := by rfl

private lemma foldl_max_ge_init {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => le_rfl
  | x :: xs, init => (le_max_left init (f x)).trans (foldl_max_ge_init f xs _)

private lemma le_foldl_max_of_mem {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ) {x : α}, x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) init
  | [], _, _, h => nomatch h
  | y :: xs, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact (le_max_right init (f x)).trans (foldl_max_ge_init f xs _)
    · exact le_foldl_max_of_mem f xs _ hxs

/-- Every fixed-price vertex of `inst` has weight bounded by `maxFixedWeight inst`. -/
theorem weightLookup_le_maxFixedWeight (inst : StackelbergVCTreeInstance)
    (v : {u // u ∈ inst.graph.vertices}) (hvF : v ∉ inst.toPriceable) :
    weightLookup inst.weights v.1 ≤ maxFixedWeight inst := by
  have hnotP : v.1 ∉ inst.priceable := by simpa using hvF
  have hmem : v.1 ∈ inst.graph.vertices.filter (fun u => !(inst.priceable.contains u)) := by
    rw [List.mem_filter]
    refine ⟨v.2, ?_⟩
    simp [hnotP]
  exact le_foldl_max_of_mem (weightLookup inst.weights) _ 0 hmem

/-- A binary-encoded instance of Stackelberg Vertex Cover on trees with a single vertex commitment
`(commitVertex, commitBuy)` (Theorem `NPCommitment`, Section 1.2 & Section 5). -/
@[ext]
structure StackelbergVCCommitInstance where
  /-- Underlying finite undirected graph. -/
  graph : Graph
  /-- List of priceable vertex labels `P`. -/
  priceable : List ℕ
  /-- Association list of `(vertex, weight)` pairs for fixed-price vertices. -/
  weights : List (ℕ × ℕ)
  /-- Distinguished vertex carrying the single commitment. -/
  commitVertex : ℕ
  /-- Commitment polarity (`true` for Yes-commitment, `false` for No-commitment). -/
  commitBuy : Bool
  /-- Target revenue threshold. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary Turing-machine encoding of `StackelbergVCCommitInstance`. -/
enc_structure encStackelbergVCCommitInstance : StackelbergVCCommitInstance where
  graph : encGraph,
  priceable : (encList encNat),
  weights : (encList (encPair encNat encNat)),
  commitVertex : encNat,
  commitBuy : encBool,
  target : encNat

/-- Priceable vertices of a single-commitment instance. -/
def StackelbergVCCommitInstance.toPriceable (inst : StackelbergVCCommitInstance) :
    Finset {v // v ∈ inst.graph.vertices} :=
  Finset.univ.filter (fun v => v.1 ∈ inst.priceable)

@[simp]
theorem StackelbergVCCommitInstance.mem_toPriceable (inst : StackelbergVCCommitInstance)
    (v : {u // u ∈ inst.graph.vertices}) :
    v ∈ inst.toPriceable ↔ v.1 ∈ inst.priceable := by
  simp [StackelbergVCCommitInstance.toPriceable]

/-- Weight function `V → ℝ≥0` of a single-commitment instance. -/
def StackelbergVCCommitInstance.toWeight (inst : StackelbergVCCommitInstance) :
    {v // v ∈ inst.graph.vertices} → ℝ≥0 :=
  fun v => (weightLookup inst.weights v.1 : ℝ≥0)

theorem StackelbergVCCommitInstance.toWeight_apply (inst : StackelbergVCCommitInstance)
    (v : {u // u ∈ inst.graph.vertices}) :
    inst.toWeight v = (weightLookup inst.weights v.1 : ℝ≥0) := by rfl

/-- The decision language **Stackelberg-VC on trees with a single commitment** (`NPCommitment`):
tree instances where `commitVertex` is a vertex of `graph` and the optimal revenue under the
single commitment `{commitVertex}` (if `commitBuy = true`) or `{¬commitVertex}` (if `false`) is at
least `target`. -/
def StackelbergVCSingleCommit : Set StackelbergVCCommitInstance :=
  {inst | inst.graph.induced.IsTree ∧
    ∃ hv : inst.commitVertex ∈ inst.graph.vertices,
      WithBot.some (inst.target : ℝ≥0∞) ≤
        optRev inst.graph.induced inst.toPriceable inst.toWeight
          (if inst.commitBuy then Commitment.singletonYes ⟨inst.commitVertex, hv⟩
           else Commitment.singletonNo ⟨inst.commitVertex, hv⟩)}

theorem mem_StackelbergVCSingleCommit_iff {inst : StackelbergVCCommitInstance} :
    inst ∈ StackelbergVCSingleCommit ↔
      inst.graph.induced.IsTree ∧
      ∃ hv : inst.commitVertex ∈ inst.graph.vertices,
        WithBot.some (inst.target : ℝ≥0∞) ≤
          optRev inst.graph.induced inst.toPriceable inst.toWeight
            (if inst.commitBuy then Commitment.singletonYes ⟨inst.commitVertex, hv⟩
             else Commitment.singletonNo ⟨inst.commitVertex, hv⟩) := by rfl

end Papers.arxiv_2607_16078
