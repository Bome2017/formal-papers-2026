module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Induced-Forest Verification and Forbidden Induced Subgraph Recognition

This module formalizes two deterministic polynomial-time graph-recognition primitives under
standard Lean axioms over `SimpleGraph.FinGraph` and its row-major adjacency-matrix encoding
`SimpleGraph.encodeFinGraph`:

1. **Deterministic leaf-peeling acyclicity test on induced subgraphs**: given a finite simple graph
   `I = ⟨n, G⟩ : SimpleGraph.FinGraph` and a vertex-subset bitmask `w : List Bool`, iteratively
   removing all active vertices with fewer than two active neighbors for `n` rounds empties the
   active vertex set if and only if the induced subgraph
   `G.induce {u : Fin n | w.getD u.1 false = true}` is acyclic. This yields deterministic
   polynomial-time acyclicity recognition
   (`Papers.arxiv_2606_26761.inP_acyclicFinGraphLanguage`) and parametric $\mathrm{NP}$-membership
   for induced-forest threshold languages
   (`Papers.arxiv_2606_26761.inNP_exists_inducedAcyclic_card_ge`).
2. **Polynomial-time recognition of finite families of forbidden induced subgraphs**: for every
   fixed finite pattern graph `H : SimpleGraph.FinGraph`, deciding the existence or nonexistence of
   a graph embedding `H.2 ↪g I.2` belongs to $\mathrm{P}$ via bounded multi-index search, and hence
   every graph property defined by a finite list `ℋ : List SimpleGraph.FinGraph` of forbidden
   induced subgraphs belongs to $\mathrm{P}$
   (`Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs`).

## Main declarations

- **Deterministic leaf-peeling & $\mathrm{P}$ / $\mathrm{NP}$ consequences**:
  `Papers.arxiv_2606_26761.computableInPolyTime_numVertices_finGraph`,
  `Papers.arxiv_2606_26761.peelInducedStep`, `Papers.arxiv_2606_26761.peelInducedIter`,
  `Papers.arxiv_2606_26761.decideInducedAcyclicBool`,
  `Papers.arxiv_2606_26761.decideInducedAcyclicBool_eq_true_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_decideInducedAcyclicBool`,
  `Papers.arxiv_2606_26761.inP_acyclicFinGraphLanguage`,
  `Papers.arxiv_2606_26761.inNP_exists_inducedAcyclic_card_ge`.
- **Forbidden induced subgraph recognition in $\mathrm{P}$**:
  `Papers.arxiv_2606_26761.inP_nonempty_embedding_finGraph`,
  `Papers.arxiv_2606_26761.inP_isEmpty_embedding_finGraph`,
  `Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs_finGraph`,
  `Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs`.
- **Concrete non-vacuity witnesses**:
  `Papers.arxiv_2606_26761.path3FinGraph`, `Papers.arxiv_2606_26761.cycle3FinGraph`,
  `Papers.arxiv_2606_26761.path3FinGraph_mem_acyclic`,
  `Papers.arxiv_2606_26761.cycle3FinGraph_not_mem_acyclic`,
  `Papers.arxiv_2606_26761.decideInducedAcyclicBool_path3FinGraph`,
  `Papers.arxiv_2606_26761.decideInducedAcyclicBool_cycle3FinGraph`,
  `Papers.arxiv_2606_26761.exists_mem_and_not_mem_acyclicFinGraph`,
  `Papers.arxiv_2606_26761.isEmpty_embedding_cycle3_path3`,
  `Papers.arxiv_2606_26761.nonempty_embedding_cycle3_cycle3`,
  `Papers.arxiv_2606_26761.exists_mem_and_not_mem_forbiddenInducedSubgraphs`.

## Source correspondence

Adapted from Daniel Iľkovič, *Maximum Forest Number of General Bipartite Graphs: Structural and
Complexity Results*, `arXiv:2606.26761v1`:
- Section 3, proof of the $\mathrm{NP}$-completeness theorem (`main2.tex`, lines 186--194):
  polynomial-time verification of $|S| \ge k$ and acyclicity of the induced subgraph $B[S]$
  (`Papers.arxiv_2606_26761.decideInducedAcyclicBool_eq_true_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_decideInducedAcyclicBool`,
  `Papers.arxiv_2606_26761.inNP_exists_inducedAcyclic_card_ge`).
- Section 5, Conclusions (`main2.tex`, lines 240--242): polynomial-time decidability of properties
  characterized by a finite list of forbidden induced subgraphs
  (`Papers.arxiv_2606_26761.inP_forbiddenInducedSubgraphs`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open Computability

/-! ### Section 1: Local Combinators and Adjacency-Matrix Lookup Helpers -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

/-- Extracting the vertex count `I.1 : ℕ` (in unary) from a finite simple graph
`I : SimpleGraph.FinGraph` via integer square root of the adjacency-matrix bit-length is computable
in polynomial time. -/
theorem computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit
      (fun I : SimpleGraph.FinGraph ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_encodeFinGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

/-! ### Section 2: Deterministic Leaf-Peeling Induced-Subgraph Acyclicity Recognizer -/

/-- Single deterministic leaf-peeling step on a finite graph `I : SimpleGraph.FinGraph` and active
vertex bitmask `A : List Bool`: retains vertex `u < I.1` precisely when `u` is currently active and
has at least two active neighbors in `I`. -/
noncomputable def peelInducedStep (I : SimpleGraph.FinGraph) (A : List Bool) : List Bool :=
  (List.range I.1).map fun u ↦
    A.getD u false &&
      decide (2 ≤ ((List.range I.1).filter fun v ↦
        A.getD v false && (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false).length)

lemma peelInducedStep_def (I : SimpleGraph.FinGraph) (A : List Bool) :
    peelInducedStep I A =
      (List.range I.1).map fun u ↦
        A.getD u false &&
          decide (2 ≤ ((List.range I.1).filter fun v ↦
            A.getD v false && (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false).length) :=
  rfl

@[simp, grind =]
lemma length_peelInducedStep (I : SimpleGraph.FinGraph) (A : List Bool) :
    (peelInducedStep I A).length = I.1 := by
  simp [peelInducedStep_def]

@[simp, grind =]
lemma getElem_peelInducedStep (I : SimpleGraph.FinGraph) (A : List Bool) (u : ℕ)
    (hu : u < (peelInducedStep I A).length) :
    (peelInducedStep I A)[u]'hu =
      (A.getD u false &&
        decide (2 ≤ ((List.range I.1).filter fun v ↦
          A.getD v false && (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false).length)) := by
  simp [peelInducedStep_def]

/-- Entrywise evaluation of `peelInducedStep I A` via `List.getD` at any vertex index `u < I.1`. -/
@[grind =]
lemma getD_peelInducedStep_of_lt (I : SimpleGraph.FinGraph) (A : List Bool) {u : ℕ}
    (hu : u < I.1) :
    (peelInducedStep I A).getD u false =
      (A.getD u false &&
        decide (2 ≤ ((List.range I.1).filter fun v ↦
          A.getD v false && (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false).length)) := by
  simp [peelInducedStep_def, List.getD_eq_getElem?_getD, hu]

/-- `k`-fold bounded unary iteration of `peelInducedStep` starting from the normalized `I.1`-bit
active vertex mask `(List.range I.1).map (fun u ↦ w.getD u false)`. -/
noncomputable def peelInducedIter (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun q ↦ peelInducedStep q.1.1.1 q.2)
    (fun p ↦ (List.range p.1.1).map fun u ↦ p.2.getD u false) (I, w) k

lemma peelInducedIter_def (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) :
    peelInducedIter I w k =
      iterUnary (fun q ↦ peelInducedStep q.1.1.1 q.2)
        (fun p ↦ (List.range p.1.1).map fun u ↦ p.2.getD u false) (I, w) k :=
  rfl

@[simp, grind =]
lemma peelInducedIter_zero (I : SimpleGraph.FinGraph) (w : List Bool) :
    peelInducedIter I w 0 = (List.range I.1).map fun u ↦ w.getD u false := by
  rw [peelInducedIter_def, iterUnary_zero]

@[simp, grind =]
lemma peelInducedIter_succ (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) :
    peelInducedIter I w (k + 1) = peelInducedStep I (peelInducedIter I w k) := by
  rw [peelInducedIter_def, iterUnary_succ, ← peelInducedIter_def]

@[simp, grind =]
lemma length_peelInducedIter (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) :
    (peelInducedIter I w k).length = I.1 := by
  cases k <;> simp

/-- Deterministic Boolean recognizer for acyclicity of the induced subgraph of `p.1` on the vertex
subset `{u : Fin p.1.1 | p.2.getD u.1 false = true}`: runs `peelInducedIter` for `p.1.1` steps and
checks that no active vertices remain. -/
noncomputable def decideInducedAcyclicBool (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  (List.range p.1.1).all fun u ↦ !((peelInducedIter p.1 p.2 p.1.1).getD u false)

lemma decideInducedAcyclicBool_def (p : SimpleGraph.FinGraph × List Bool) :
    decideInducedAcyclicBool p =
      (List.range p.1.1).all fun u ↦ !((peelInducedIter p.1 p.2 p.1.1).getD u false) :=
  rfl

private noncomputable def activeVerts (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) :
    Finset (Fin I.1) :=
  Finset.univ.filter fun u ↦ (peelInducedIter I w k).getD u.1 false = true

private lemma mem_activeVerts_iff (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ)
    (u : Fin I.1) :
    u ∈ activeVerts I w k ↔ (peelInducedIter I w k).getD u.1 false = true := by
  simp [activeVerts]

private lemma coe_activeVerts_zero (I : SimpleGraph.FinGraph) (w : List Bool) :
    (activeVerts I w 0 : Set (Fin I.1)) = {u : Fin I.1 | w.getD u.1 false = true} := by
  ext u
  simp [activeVerts, List.getD_eq_getElem?_getD]

private lemma activeNeighbor_count_eq (I : SimpleGraph.FinGraph) [DecidableRel I.2.Adj]
    (w : List Bool) (k : ℕ) (u : Fin I.1) :
    ((List.range I.1).filter fun v ↦
        (peelInducedIter I w k).getD v false &&
          (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v) false).length =
      ((activeVerts I w k).filter fun v ↦ I.2.Adj u v).card := by
  have hflt :
      ((List.range I.1).filter fun v ↦
          (peelInducedIter I w k).getD v false &&
            (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v) false) =
        (List.range I.1).filter fun v ↦
          if hv : v < I.1 then
            (peelInducedIter I w k).getD (⟨v, hv⟩ : Fin I.1).1 false &&
              (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + (⟨v, hv⟩ : Fin I.1).1) false
          else false := by
    refine List.filter_congr fun v hv ↦ ?_
    simp [List.mem_range.mp hv]
  rw [hflt, count_range_finset_filter I.1 (fun v ↦
    (peelInducedIter I w k).getD v.1 false &&
      (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false)]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeVerts_iff, Bool.and_eq_true]
  rw [encodeFinGraph_getD_entry I u v]
  let _ := Classical.decRel I.2.Adj
  simp

private lemma mem_activeVerts_succ_iff (I : SimpleGraph.FinGraph) [DecidableRel I.2.Adj]
    (w : List Bool) (k : ℕ) (u : Fin I.1) :
    u ∈ activeVerts I w (k + 1) ↔
      u ∈ activeVerts I w k ∧
        2 ≤ ((activeVerts I w k).filter fun v ↦ I.2.Adj u v).card := by
  rw [mem_activeVerts_iff, peelInducedIter_succ, getD_peelInducedStep_of_lt I _ u.2,
    Bool.and_eq_true, decide_eq_true_eq, ← mem_activeVerts_iff, activeNeighbor_count_eq]

private lemma activeVerts_succ_subset (I : SimpleGraph.FinGraph) (w : List Bool) (k : ℕ) :
    activeVerts I w (k + 1) ⊆ activeVerts I w k := by
  classical
  exact fun _ hu ↦ ((mem_activeVerts_succ_iff I w k _).mp hu).1

private lemma activeVerts_subset_zero (I : SimpleGraph.FinGraph) (w : List Bool) :
    ∀ k : ℕ, activeVerts I w k ⊆ activeVerts I w 0
  | 0 => Finset.Subset.refl _
  | k + 1 => (activeVerts_succ_subset I w k).trans (activeVerts_subset_zero I w k)

private lemma induce_degree_eq_filter_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    [DecidableRel (G.induce (S : Set (Fin n))).Adj] [DecidableRel G.Adj]
    {u : Fin n} (hu : u ∈ S) :
    (G.induce (S : Set (Fin n))).degree ⟨u, hu⟩ = (S.filter fun v ↦ G.Adj u v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap :
      ((G.induce (S : Set (Fin n))).neighborFinset ⟨u, hu⟩).map
          ⟨Subtype.val, Subtype.val_injective⟩ =
        S.filter fun v ↦ G.Adj u v := by
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
      SimpleGraph.induce_adj, Subtype.exists, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨a, ha, hadj, heq⟩ ↦ heq ▸ ⟨ha, hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨v, hv, hadj, rfl⟩⟩
  rw [← hmap, Finset.card_map]

private lemma decideInducedAcyclicBool_eq_true_iff_activeVerts_empty (I : SimpleGraph.FinGraph)
    (w : List Bool) :
    decideInducedAcyclicBool (I, w) = true ↔ activeVerts I w I.1 = ∅ := by
  rw [decideInducedAcyclicBool_def, List.all_eq_true, Finset.eq_empty_iff_forall_notMem]
  simp only [List.mem_range, Bool.not_eq_true', mem_activeVerts_iff]
  exact ⟨fun h u ↦ by rw [h u.1 u.2]; decide,
    fun h u hu ↦ Bool.eq_false_iff.mpr (h ⟨u, hu⟩)⟩

/-- Exactness of deterministic leaf-peeling: `decideInducedAcyclicBool (I, w) = true` holds if and
only if the induced subgraph of `I.2` on `{u : Fin I.1 | w.getD u.1 false = true}` is acyclic. -/
@[simp, grind =]
theorem decideInducedAcyclicBool_eq_true_iff (I : SimpleGraph.FinGraph) (w : List Bool) :
    decideInducedAcyclicBool (I, w) = true ↔
      (I.2.induce {u : Fin I.1 | w.getD u.1 false = true}).IsAcyclic := by
  classical
  rw [decideInducedAcyclicBool_eq_true_iff_activeVerts_empty]
  constructor
  · intro hemp v₀ c hc
    have hsupp : ∀ (k : ℕ) (x : {u : Fin I.1 | w.getD u.1 false = true}),
        x ∈ c.support → x.1 ∈ activeVerts I w k := by
      intro k
      induction k with
      | zero =>
        intro x _
        have hx0 : x.1 ∈ (activeVerts I w 0 : Set (Fin I.1)) := by
          rw [coe_activeVerts_zero]; exact x.2
        exact Finset.mem_coe.mp hx0
      | succ k ih =>
        intro x hx
        rw [mem_activeVerts_succ_iff]
        refine ⟨ih x hx, ?_⟩
        let c' := c.rotate x hx
        have hc' : c'.IsCycle := hc.rotate hx
        let y₁ := c'.snd
        let y₂ := c'.penultimate
        have hy₁_adj : I.2.Adj x.1 y₁.1 := c'.adj_snd hc'.not_nil
        have hy₂_adj : I.2.Adj x.1 y₂.1 := (c'.adj_penultimate hc'.not_nil).symm
        have hne_sub : y₁ ≠ y₂ := hc'.snd_ne_penultimate
        have hne : y₁.1 ≠ y₂.1 := fun h ↦ hne_sub (Subtype.ext h)
        have hy₁_mem : y₁ ∈ c.support :=
          (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support 1)
        have hy₂_mem : y₂ ∈ c.support :=
          (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support (c'.length - 1))
        have hsub : ({y₁.1, y₂.1} : Finset (Fin I.1)) ⊆
            (activeVerts I w k).filter fun v ↦ I.2.Adj x.1 v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ih y₁ hy₁_mem, hy₁_adj⟩
          · exact Finset.mem_filter.mpr ⟨ih y₂ hy₂_mem, hy₂_adj⟩
        have hcard2 : ({y₁.1, y₂.1} : Finset (Fin I.1)).card = 2 := Finset.card_pair hne
        exact hcard2 ▸ Finset.card_le_card hsub
    have hv₀ : v₀.1 ∈ activeVerts I w I.1 := hsupp I.1 v₀ c.start_mem_support
    rw [hemp] at hv₀
    exact Finset.notMem_empty v₀.1 hv₀
  · intro hAcyc
    have hcard_le : ∀ k : ℕ, (activeVerts I w k).card ≤ I.1 - k := by
      intro k
      induction k with
      | zero =>
        simpa using (Finset.card_le_univ (activeVerts I w 0))
      | succ k ih =>
        by_cases hne : (activeVerts I w k).Nonempty
        · rcases hne with ⟨u₀, hu₀⟩
          have hsub0 : (activeVerts I w k : Set (Fin I.1)) ⊆
              {u : Fin I.1 | w.getD u.1 false = true} := by
            rw [← coe_activeVerts_zero]
            exact Finset.coe_subset.mpr (activeVerts_subset_zero I w k)
          let emb : I.2.induce (activeVerts I w k : Set (Fin I.1)) ↪g
              I.2.induce {u : Fin I.1 | w.getD u.1 false = true} :=
            { toFun := Set.inclusion hsub0
              inj' := Set.inclusion_injective hsub0
              map_rel_iff' := Iff.rfl }
          have hAcyc_k : (I.2.induce (activeVerts I w k : Set (Fin I.1))).IsAcyclic :=
            hAcyc.embedding emb
          have hNonempty : Nonempty (activeVerts I w k : Set (Fin I.1)) := ⟨⟨u₀, hu₀⟩⟩
          obtain ⟨⟨u, hu⟩, hdeg⟩ := hAcyc_k.exists_degree_le_one
          have hu_in : u ∈ activeVerts I w k := Finset.mem_coe.mp hu
          rw [induce_degree_eq_filter_card I.2 (activeVerts I w k) hu_in] at hdeg
          have hu_out : u ∉ activeVerts I w (k + 1) := by
            rw [mem_activeVerts_succ_iff]
            omega
          have hssub : activeVerts I w (k + 1) ⊂ activeVerts I w k :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨activeVerts_succ_subset I w k, fun heq ↦ hu_out (heq ▸ hu_in)⟩
          have hlt : (activeVerts I w (k + 1)).card < (activeVerts I w k).card :=
            Finset.card_lt_card hssub
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub := activeVerts_succ_subset I w k
          rw [hne, Finset.subset_empty] at hsub
          simp [hsub]
    have h0 : (activeVerts I w I.1).card ≤ 0 := by simpa using hcard_le I.1
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)

/-- `decideInducedAcyclicBool` is computable in deterministic polynomial time over
`encodeProdList SimpleGraph.encodeFinGraph id`. -/
theorem computableInPolyTime_decideInducedAcyclicBool :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool decideInducedAcyclicBool := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let init : SimpleGraph.FinGraph × List Bool → List Bool :=
    fun p ↦ (List.range p.1.1).map fun u ↦ p.2.getD u false
  let step : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ peelInducedStep q.1.1.1 q.2
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    hn.build_bool_list (pgetD (pfst.comp psnd) psnd)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encSU := encodeProdList encS unaryUnit
  let encSUV := encodeProdList encSU unaryUnit
  have hnS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hnSU : ComputableInPolyTime encSU unaryUnit (fun r ↦ r.1.1.1.1.1) :=
    pfst.comp hnS
  have hA_SU : ComputableInPolyTime encSU (id : List Bool → List Bool) (fun r ↦ r.1.2) :=
    pfst.comp psnd
  have hu_SU : ComputableInPolyTime encSU unaryUnit (fun r ↦ r.2) := psnd
  have hnSUV : ComputableInPolyTime encSUV unaryUnit (fun s ↦ s.1.1.1.1.1.1) :=
    pfst.comp hnSU
  have hbitsSUV : ComputableInPolyTime encSUV (id : List Bool → List Bool)
      (fun s ↦ SimpleGraph.encodeFinGraph s.1.1.1.1.1) :=
    ((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp
      computableInPolyTime_encodeFinGraph_bits
  have hA_SUV : ComputableInPolyTime encSUV (id : List Bool → List Bool) (fun s ↦ s.1.1.2) :=
    pfst.comp hA_SU
  have hu_SUV : ComputableInPolyTime encSUV unaryUnit (fun s ↦ s.1.2) :=
    pfst.comp hu_SU
  have hv_SUV : ComputableInPolyTime encSUV unaryUnit (fun s ↦ s.2) := psnd
  have hinnerPred : ComputableInPolyTime encSUV encodeBool
      (fun s ↦ s.1.1.2.getD s.2 false &&
        (SimpleGraph.encodeFinGraph s.1.1.1.1.1).getD
          (s.1.2 * s.1.1.1.1.1.1 + s.2) false) :=
    (pgetD hA_SUV hv_SUV).and (pgetD hbitsSUV (padd (pmul hu_SUV hnSUV) hv_SUV))
  have hcnt : ComputableInPolyTime encSU unaryUnit
      (fun r ↦ ((List.range r.1.1.1.1.1).filter fun v ↦
        r.1.2.getD v false &&
          (SimpleGraph.encodeFinGraph r.1.1.1.1).getD (r.2 * r.1.1.1.1.1 + v) false).length) :=
    hnSU.count_lt hinnerPred
  have hstepBit : ComputableInPolyTime encSU encodeBool
      (fun r ↦ r.1.2.getD r.2 false &&
        decide (2 ≤ ((List.range r.1.1.1.1.1).filter fun v ↦
          r.1.2.getD v false &&
            (SimpleGraph.encodeFinGraph r.1.1.1.1).getD (r.2 * r.1.1.1.1.1 + v) false).length)) :=
    (pgetD hA_SU hu_SU).and (ple (pconst 2) hcnt)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    hnS.build_bool_list hstepBit
  have hiter : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ peelInducedIter p.1 p.2 p.1.1) :=
    hn.iterate_unary hinit hstep Polynomial.X fun ⟨I, w⟩ j _ ↦ by
      change (peelInducedIter I w j).length ≤ Polynomial.X.eval (enc (I, w)).length
      rw [length_peelInducedIter, Polynomial.eval_X]
      dsimp only [enc]
      rw [length_encodeProdList, SimpleGraph.length_encodeFinGraph]
      dsimp only [id_eq]
      have hsq : I.1 ≤ I.1 * I.1 := Nat.le_mul_self I.1
      omega
  exact hn.forall_lt ((pgetD (pfst.comp hiter) psnd).not)

/-- Deciding whether a finite simple graph `I : SimpleGraph.FinGraph` is acyclic (a forest) belongs
to deterministic polynomial time `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_acyclicFinGraphLanguage :
    InP SimpleGraph.encodeFinGraph {I : SimpleGraph.FinGraph | I.2.IsAcyclic} := by
  have hallMask : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun I : SimpleGraph.FinGraph ↦ List.replicate I.1 true) :=
    (computableInPolyTime_numVertices_finGraph.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool
      (fun I : SimpleGraph.FinGraph ↦ decideInducedAcyclicBool (I, List.replicate I.1 true)) :=
    ((computableInPolyTime_id SimpleGraph.encodeFinGraph).prodMk hallMask).comp
      computableInPolyTime_decideInducedAcyclicBool
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, hd⟩
  rw [decideInducedAcyclicBool_eq_true_iff]
  have hset : {u : Fin I.1 | (List.replicate I.1 true).getD u.1 false = true} = Set.univ := by
    ext u
    simp [List.getD_eq_getElem?_getD]
  rw [hset]
  let iso : I.2.induce (Set.univ : Set (Fin I.1)) ≃g I.2 :=
    { toEquiv := Equiv.Set.univ (Fin I.1)
      map_rel_iff' := Iff.rfl }
  exact iso.isAcyclic_iff.symm

/-- Parametric $\mathrm{NP}$-membership for induced-forest threshold languages: for any
polynomial-time graph extractor `g : α → SimpleGraph.FinGraph` and unary threshold `k : α → ℕ`, the
set of instances `x : α` whose graph `g x` admits an induced forest of cardinality at least `k x`
belongs to `InNP ea`. -/
theorem inNP_exists_inducedAcyclic_card_ge
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {g : α → SimpleGraph.FinGraph} {k : α → ℕ}
    (hg : ComputableInPolyTime ea SimpleGraph.encodeFinGraph g)
    (hk : ComputableInPolyTime ea unaryUnit k) :
    InNP ea {x : α | ∃ S : Finset (Fin (g x).1),
      ((g x).2.induce (S : Set (Fin (g x).1))).IsAcyclic ∧ k x ≤ S.card} := by
  rcases hg.exists_output_length_poly with ⟨B, hB⟩
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hgx : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun p : α × List Bool ↦ g p.1) :=
    pfst.comp hg
  have hnx : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ (g p.1).1) :=
    hgx.comp computableInPolyTime_numVertices_finGraph
  have hkx : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ k p.1) :=
    pfst.comp hk
  have hwx : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2) := psnd
  have hcnt : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦
        ((List.range (g p.1).1).filter fun u ↦ p.2.getD u false).length) :=
    hnx.count_lt (pgetD (pfst.comp hwx) psnd)
  have hchkCard : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦
        decide (k p.1 ≤ ((List.range (g p.1).1).filter fun u ↦ p.2.getD u false).length)) :=
    ple hkx hcnt
  have hchkAcyc : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ decideInducedAcyclicBool (g p.1, p.2)) :=
    (hgx.prodMk hwx).comp computableInPolyTime_decideInducedAcyclicBool
  refine inNP_iff.mpr ⟨B, _, hchkCard.and hchkAcyc, fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
    decideInducedAcyclicBool_eq_true_iff]
  constructor
  · rintro ⟨S, hAcyc, hcard⟩
    let w : List Bool := (List.finRange (g x).1).map fun u ↦ decide (u ∈ S)
    have hw_len : w.length ≤ B.eval (ea x).length := by
      have hlen : w.length = (g x).1 := by simp [w]
      have hsq : (g x).1 ≤ (g x).1 * (g x).1 := Nat.le_mul_self (g x).1
      have hout := hB x
      rw [SimpleGraph.length_encodeFinGraph] at hout
      omega
    have hcnt_eq :
        ((List.range (g x).1).filter fun idx ↦ w.getD idx false).length = S.card := by
      have hflt : ((List.range (g x).1).filter fun idx ↦ w.getD idx false) =
          (List.range (g x).1).filter
            (fun idx ↦ if h : idx < (g x).1 then decide (⟨idx, h⟩ ∈ S) else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        have hlt : idx < (g x).1 := List.mem_range.mp hidx
        simp [w, List.getD_eq_getElem?_getD, hlt]
      rw [hflt, count_range_finset_filter (g x).1 (fun u ↦ decide (u ∈ S))]
      congr 1; ext u; simp
    have hset : {u : Fin (g x).1 | w.getD u.1 false = true} = (S : Set (Fin (g x).1)) := by
      ext u
      simp [w, List.getD_eq_getElem?_getD]
    exact ⟨w, hw_len, hcnt_eq ▸ hcard, hset ▸ hAcyc⟩
  · rintro ⟨w, _, hcard, hAcyc⟩
    let S : Finset (Fin (g x).1) := Finset.univ.filter fun u ↦ w.getD u.1 false = true
    have hset : (S : Set (Fin (g x).1)) = {u : Fin (g x).1 | w.getD u.1 false = true} := by
      ext u
      simp [S]
    have hcnt_eq :
        ((List.range (g x).1).filter fun idx ↦ w.getD idx false).length = S.card := by
      have hflt : ((List.range (g x).1).filter fun idx ↦ w.getD idx false) =
          (List.range (g x).1).filter
            (fun idx ↦ if h : idx < (g x).1 then w.getD (⟨idx, h⟩ : Fin (g x).1).1 false
              else false) := by
        refine List.filter_congr fun idx hidx ↦ ?_
        simp [List.mem_range.mp hidx]
      rw [hflt, count_range_finset_filter (g x).1 (fun u ↦ w.getD u.1 false)]
    exact ⟨S, hset ▸ hAcyc, hcard.trans_eq hcnt_eq⟩

/-! ### Section 3: Polynomial-Time Recognition of Finite Forbidden Induced Subgraphs -/

private def NatVec : ℕ → Type
  | 0 => Unit
  | r + 1 => NatVec r × ℕ

private def NatVecΓ : ℕ → Type
  | 0 => Unit
  | r + 1 => NatVecΓ r ⊕ Unit

private instance instFiniteNatVecΓ : ∀ r : ℕ, Finite (NatVecΓ r)
  | 0 => inferInstanceAs (Finite Unit)
  | r + 1 => by
    have := instFiniteNatVecΓ r
    exact inferInstanceAs (Finite (NatVecΓ r ⊕ Unit))

private def encodeNatVec : ∀ r : ℕ, NatVec r → List (NatVecΓ r)
  | 0 => fun _ ↦ []
  | r + 1 => encodeProdList (encodeNatVec r) unaryUnit

private def natVecGet : ∀ r : ℕ, NatVec r → Fin r → ℕ
  | 0, _, i => i.elim0
  | r + 1, t, i => if h : i.1 < r then natVecGet r t.1 ⟨i.1, h⟩ else t.2

private def natVecOfFn : ∀ r : ℕ, (Fin r → ℕ) → NatVec r
  | 0, _ => ()
  | r + 1, f => (natVecOfFn r (fun j ↦ f j.castSucc), f (Fin.last r))

private lemma natVecGet_natVecOfFn : ∀ (r : ℕ) (f : Fin r → ℕ) (i : Fin r),
    natVecGet r (natVecOfFn r f) i = f i
  | 0, _, i => i.elim0
  | r + 1, f, i => by
    dsimp only [natVecGet, natVecOfFn]
    split_ifs with h
    · rw [natVecGet_natVecOfFn r (fun j ↦ f j.castSucc) ⟨i.1, h⟩]
      congr 1
    · congr 1
      exact Fin.ext (by simp; omega)

private lemma computableInPolyTime_natVecGet : ∀ (r : ℕ) (i : Fin r),
    ComputableInPolyTime (encodeNatVec r) unaryUnit (fun t ↦ natVecGet r t i)
  | 0, i => i.elim0
  | r + 1, i => by
    dsimp only [natVecGet, encodeNatVec]
    split_ifs with h
    · exact pfst.comp (computableInPolyTime_natVecGet r ⟨i.1, h⟩)
    · exact psnd

private def natVecAllLt : ∀ r : ℕ, NatVec r → ℕ → Prop
  | 0, _, _ => True
  | r + 1, t, B => natVecAllLt r t.1 B ∧ t.2 < B

private lemma natVecAllLt_iff : ∀ (r : ℕ) (t : NatVec r) (B : ℕ),
    natVecAllLt r t B ↔ ∀ i : Fin r, natVecGet r t i < B
  | 0, _, _ => ⟨fun _ i ↦ i.elim0, fun _ ↦ trivial⟩
  | r + 1, t, B => by
    rw [natVecAllLt, natVecAllLt_iff r t.1 B]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · dsimp only [natVecGet]
      split_ifs with hi
      · exact h1 ⟨i.1, hi⟩
      · exact h2
    · have hj := h j.castSucc
      simpa [natVecGet, j.2] using hj
    · have hr := h (Fin.last r)
      simpa [natVecGet] using hr

private def existsNatVecLt : ∀ (r : ℕ) {α : Type}, (α → ℕ) → (α × NatVec r → Bool) → α → Bool
  | 0, _, _, P, x => P (x, ())
  | r + 1, _, bound, P, x =>
    existsNatVecLt r bound
      (fun q ↦ (List.range (bound q.1)).any fun v ↦ P (q.1, (q.2, v))) x

private lemma existsNatVecLt_eq_true_iff :
    ∀ (r : ℕ) {α : Type} (bound : α → ℕ) (P : α × NatVec r → Bool) (x : α),
      existsNatVecLt r bound P x = true ↔
        ∃ t : NatVec r, natVecAllLt r t (bound x) ∧ P (x, t) = true
  | 0, _, _, P, x =>
    ⟨fun h ↦ ⟨(), trivial, h⟩, fun ⟨t, _, h⟩ ↦ by cases t; exact h⟩
  | r + 1, _, bound, P, x => by
    rw [existsNatVecLt, existsNatVecLt_eq_true_iff r bound]
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨t₀, ht₀, v, hv, hP⟩ ↦ ⟨(t₀, v), ⟨ht₀, hv⟩, hP⟩,
      fun ⟨⟨t₀, v⟩, ⟨ht₀, hv⟩, hP⟩ ↦ ⟨t₀, ht₀, v, hv, hP⟩⟩

private lemma computableInPolyTime_existsNatVecLt :
    ∀ (r : ℕ) {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {bound : α → ℕ}
      {P : α × NatVec r → Bool},
      ComputableInPolyTime ea unaryUnit bound →
      ComputableInPolyTime (encodeProdList ea (encodeNatVec r)) encodeBool P →
      ComputableInPolyTime ea encodeBool (existsNatVecLt r bound P)
  | 0, _, _, _, ea, _, P, _, hP =>
    ((computableInPolyTime_id ea).prodMk (pconst ())).comp hP
  | r + 1, _, _, _, ea, bound, P, hbound, hP => by
    dsimp only [existsNatVecLt]
    refine computableInPolyTime_existsNatVecLt r hbound ?_
    have hreassoc : ComputableInPolyTime
        (encodeProdList (encodeProdList ea (encodeNatVec r)) unaryUnit)
        (encodeProdList ea (encodeNatVec (r + 1)))
        (fun s ↦ (s.1.1, (s.1.2, s.2))) :=
      (pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)
    exact (pfst.comp hbound).exists_lt (hreassoc.comp hP)

private lemma computableInPolyTime_list_all {β βΓ ι : Type} [Finite βΓ] {eb : β → List βΓ}
    (L : List ι) {f : ι → β → Bool}
    (hf : ∀ i ∈ L, ComputableInPolyTime eb encodeBool (f i)) :
    ComputableInPolyTime eb encodeBool (fun y ↦ L.all fun i ↦ f i y) := by
  induction L with
  | nil => exact pconst true
  | cons a as ih =>
    exact ((hf a List.mem_cons_self).and
      (ih fun i hi ↦ hf i (List.mem_cons_of_mem a hi))).of_eq fun _ ↦ rfl

private noncomputable def checkEmbedTuple (H : SimpleGraph.FinGraph)
    (p : SimpleGraph.FinGraph × NatVec H.1) : Bool :=
  let _ := Classical.decRel H.2.Adj
  (List.finRange H.1).all fun i ↦
    (List.finRange H.1).all fun j ↦
      (decide (i = j) || !decide (natVecGet H.1 p.2 i = natVecGet H.1 p.2 j)) &&
        (decide (H.2.Adj i j) ==
          (SimpleGraph.encodeFinGraph p.1).getD
            (natVecGet H.1 p.2 i * p.1.1 + natVecGet H.1 p.2 j) false)

private lemma computableInPolyTime_checkEmbedTuple (H : SimpleGraph.FinGraph) :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (encodeNatVec H.1))
      encodeBool (checkEmbedTuple H) := by
  classical
  let eb := encodeProdList SimpleGraph.encodeFinGraph (encodeNatVec H.1)
  have hnI : ComputableInPolyTime eb unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hbitsI : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp computableInPolyTime_encodeFinGraph_bits
  refine computableInPolyTime_list_all (List.finRange H.1) fun i _ ↦ ?_
  refine computableInPolyTime_list_all (List.finRange H.1) fun j _ ↦ ?_
  have hti : ComputableInPolyTime eb unaryUnit (fun p ↦ natVecGet H.1 p.2 i) :=
    psnd.comp (computableInPolyTime_natVecGet H.1 i)
  have htj : ComputableInPolyTime eb unaryUnit (fun p ↦ natVecGet H.1 p.2 j) :=
    psnd.comp (computableInPolyTime_natVecGet H.1 j)
  have hinj : ComputableInPolyTime eb encodeBool
      (fun p ↦ decide (i = j) || !decide (natVecGet H.1 p.2 i = natVecGet H.1 p.2 j)) :=
    (pconst (decide (i = j))).or (peq hti htj).not
  have hadj : ComputableInPolyTime eb encodeBool
      (fun p ↦ (let _ := Classical.decRel H.2.Adj; decide (H.2.Adj i j)) ==
        (SimpleGraph.encodeFinGraph p.1).getD
          (natVecGet H.1 p.2 i * p.1.1 + natVecGet H.1 p.2 j) false) :=
    (pconst (let _ := Classical.decRel H.2.Adj; decide (H.2.Adj i j))).beq_bool
      (pgetD hbitsI (padd (pmul hti hnI) htj))
  exact hinj.and hadj

/-- For every fixed finite simple graph `H : SimpleGraph.FinGraph`, deciding whether an input
graph `I : SimpleGraph.FinGraph` contains `H` as an induced subgraph (`Nonempty (H.2 ↪g I.2)`)
belongs to deterministic polynomial time `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_nonempty_embedding_finGraph (H : SimpleGraph.FinGraph) :
    InP SimpleGraph.encodeFinGraph {I : SimpleGraph.FinGraph | Nonempty (H.2 ↪g I.2)} := by
  let d : SimpleGraph.FinGraph → Bool :=
    existsNatVecLt H.1 (fun I ↦ I.1) (checkEmbedTuple H)
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool d :=
    computableInPolyTime_existsNatVecLt H.1 computableInPolyTime_numVertices_finGraph
      (computableInPolyTime_checkEmbedTuple H)
  refine inP_iff.mpr ⟨d, fun I ↦ ?_, hd⟩
  dsimp only [d]
  rw [existsNatVecLt_eq_true_iff]
  simp only [Set.mem_ofPred_eq, natVecAllLt_iff]
  constructor
  · rintro ⟨f⟩
    let t := natVecOfFn H.1 fun i ↦ (f i).1
    refine ⟨t, fun i ↦ by rw [natVecGet_natVecOfFn]; exact (f i).2, ?_⟩
    classical
    unfold checkEmbedTuple
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    simp only [t, natVecGet_natVecOfFn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr fun heq ↦ hij (f.injective (Fin.ext heq))
    · rw [encodeFinGraph_getD_entry I (f i) (f j)]
      simp [f.map_adj_iff]
  · rintro ⟨t, hlt, hchk⟩
    classical
    unfold checkEmbedTuple at hchk
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      beq_iff_eq] at hchk
    let f : Fin H.1 → Fin I.1 := fun i ↦ ⟨natVecGet H.1 t i, hlt i⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      have heq : natVecGet H.1 t i = natVecGet H.1 t j := congrArg Fin.val hij
      rcases (hchk i j).1 with h | hne
      · exact h
      · exact (hne heq).elim
    refine ⟨{ toFun := f, inj' := hinj, map_rel_iff' := ?_ }⟩
    intro i j
    have hadj := (hchk i j).2
    have hbit := encodeFinGraph_getD_entry I (f i) (f j)
    dsimp only [f] at hbit
    rw [hbit] at hadj
    simpa [decide_eq_decide] using hadj.symm

/-- For every fixed finite simple graph `H : SimpleGraph.FinGraph`, deciding whether an input
graph `I : SimpleGraph.FinGraph` is `H`-free (`IsEmpty (H.2 ↪g I.2)`) belongs to deterministic
polynomial time `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_isEmpty_embedding_finGraph (H : SimpleGraph.FinGraph) :
    InP SimpleGraph.encodeFinGraph {I : SimpleGraph.FinGraph | IsEmpty (H.2 ↪g I.2)} := by
  have hcompl :
      {I : SimpleGraph.FinGraph | IsEmpty (H.2 ↪g I.2)} =
        {I : SimpleGraph.FinGraph | Nonempty (H.2 ↪g I.2)}ᶜ := by
    ext I
    simp
  rw [hcompl]
  exact (inP_nonempty_embedding_finGraph H).compl

/-- Parametric deterministic polynomial-time recognition of graph properties defined by a finite
list `ℋ : List SimpleGraph.FinGraph` of forbidden induced subgraphs. -/
theorem inP_forbiddenInducedSubgraphs
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {g : α → SimpleGraph.FinGraph}
    (hg : ComputableInPolyTime ea SimpleGraph.encodeFinGraph g)
    (ℋ : List SimpleGraph.FinGraph) :
    InP ea {x : α | ∀ H ∈ ℋ, IsEmpty (H.2 ↪g (g x).2)} := by
  induction ℋ with
  | nil =>
    simpa using InP.univ ea
  | cons H Hs ih =>
    have hH : InP ea {x : α | IsEmpty (H.2 ↪g (g x).2)} :=
      InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨g, hg, fun _ ↦ Iff.rfl⟩)
        (inP_isEmpty_embedding_finGraph H)
    have hset :
        {x : α | ∀ H' ∈ H :: Hs, IsEmpty (H'.2 ↪g (g x).2)} =
          {x : α | IsEmpty (H.2 ↪g (g x).2)} ∩
            {x : α | ∀ H' ∈ Hs, IsEmpty (H'.2 ↪g (g x).2)} := by
      ext x
      simp
    rw [hset]
    exact hH.inter ih

/-- Direct specialization of `inP_forbiddenInducedSubgraphs` to `SimpleGraph.FinGraph` under
`SimpleGraph.encodeFinGraph`. -/
theorem inP_forbiddenInducedSubgraphs_finGraph (ℋ : List SimpleGraph.FinGraph) :
    InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | ∀ H ∈ ℋ, IsEmpty (H.2 ↪g I.2)} :=
  inP_forbiddenInducedSubgraphs (computableInPolyTime_id SimpleGraph.encodeFinGraph) ℋ

/-! ### Section 4: Concrete Positive and Negative Non-Vacuity Witnesses -/

private lemma isAcyclic_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq Fin.val ?_
  intro v u w hvu hvw huv hwv
  rw [SimpleGraph.pathGraph_adj] at hvu hvw
  exact Fin.ext (by omega)

private lemma not_isAcyclic_cycleGraph_add_three (n : ℕ) :
    ¬ (SimpleGraph.cycleGraph (n + 3)).IsAcyclic :=
  fun h ↦ h (SimpleGraph.cycleGraph.cycle n) SimpleGraph.cycleGraph.isCycle_cycle

/-- Concrete acyclic finite graph witness: the 3-vertex path $P_3 = \langle 3, \mathrm{pathGraph}\ 3
\rangle$. -/
def path3FinGraph : SimpleGraph.FinGraph := ⟨3, SimpleGraph.pathGraph 3⟩

lemma path3FinGraph_def : path3FinGraph = ⟨3, SimpleGraph.pathGraph 3⟩ := rfl

/-- Concrete cyclic finite graph witness: the 3-cycle $C_3 = \langle 3, \mathrm{cycleGraph}\ 3
\rangle$. -/
def cycle3FinGraph : SimpleGraph.FinGraph := ⟨3, SimpleGraph.cycleGraph 3⟩

lemma cycle3FinGraph_def : cycle3FinGraph = ⟨3, SimpleGraph.cycleGraph 3⟩ := rfl

/-- `path3FinGraph` belongs to `{I : SimpleGraph.FinGraph | I.2.IsAcyclic}`. -/
theorem path3FinGraph_mem_acyclic :
    path3FinGraph ∈ {I : SimpleGraph.FinGraph | I.2.IsAcyclic} :=
  isAcyclic_pathGraph 3

/-- `cycle3FinGraph` does not belong to `{I : SimpleGraph.FinGraph | I.2.IsAcyclic}`. -/
theorem cycle3FinGraph_not_mem_acyclic :
    cycle3FinGraph ∉ {I : SimpleGraph.FinGraph | I.2.IsAcyclic} :=
  not_isAcyclic_cycleGraph_add_three 0

/-- `decideInducedAcyclicBool` accepts `(path3FinGraph, [true, true, true])`. -/
theorem decideInducedAcyclicBool_path3FinGraph :
    decideInducedAcyclicBool (path3FinGraph, [true, true, true]) = true := by
  rw [decideInducedAcyclicBool_eq_true_iff]
  exact (isAcyclic_pathGraph 3).induce _

/-- `decideInducedAcyclicBool` rejects `(cycle3FinGraph, [true, true, true])`. -/
theorem decideInducedAcyclicBool_cycle3FinGraph :
    decideInducedAcyclicBool (cycle3FinGraph, [true, true, true]) = false := by
  dsimp only [cycle3FinGraph]
  rw [Bool.eq_false_iff, ne_eq, decideInducedAcyclicBool_eq_true_iff]
  have hset : {u : Fin 3 | ([true, true, true] : List Bool).getD u.1 false = true} = Set.univ := by
    ext u
    fin_cases u <;> simp
  rw [hset]
  let iso : (SimpleGraph.cycleGraph 3).induce (Set.univ : Set (Fin 3)) ≃g
      SimpleGraph.cycleGraph 3 :=
    { toEquiv := Equiv.Set.univ (Fin 3)
      map_rel_iff' := Iff.rfl }
  rw [iso.isAcyclic_iff]
  exact not_isAcyclic_cycleGraph_add_three 0

/-- Non-vacuity: `{I : SimpleGraph.FinGraph | I.2.IsAcyclic}` contains both positive and negative
instances. -/
theorem exists_mem_and_not_mem_acyclicFinGraph :
    ∃ I₁ I₂ : SimpleGraph.FinGraph, I₁.2.IsAcyclic ∧ ¬ I₂.2.IsAcyclic :=
  ⟨path3FinGraph, cycle3FinGraph, path3FinGraph_mem_acyclic, cycle3FinGraph_not_mem_acyclic⟩

/-- `path3FinGraph` omits `cycle3FinGraph` as an induced subgraph. -/
theorem isEmpty_embedding_cycle3_path3 : IsEmpty (cycle3FinGraph.2 ↪g path3FinGraph.2) :=
  ⟨fun f ↦ cycle3FinGraph_not_mem_acyclic (path3FinGraph_mem_acyclic.embedding f)⟩

/-- `cycle3FinGraph` embeds into itself as an induced subgraph. -/
theorem nonempty_embedding_cycle3_cycle3 : Nonempty (cycle3FinGraph.2 ↪g cycle3FinGraph.2) :=
  ⟨SimpleGraph.Embedding.refl⟩

/-- Non-vacuity: the forbidden-induced-subgraph language for `[cycle3FinGraph]` contains both
positive and negative instances. -/
theorem exists_mem_and_not_mem_forbiddenInducedSubgraphs :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      (∀ H ∈ [cycle3FinGraph], IsEmpty (H.2 ↪g I₁.2)) ∧
        ¬ (∀ H ∈ [cycle3FinGraph], IsEmpty (H.2 ↪g I₂.2)) :=
  ⟨path3FinGraph, cycle3FinGraph,
    fun H hH ↦ by rcases List.mem_singleton.mp hH with rfl; exact isEmpty_embedding_cycle3_path3,
    fun h ↦ (not_nonempty_iff.mpr (h cycle3FinGraph (by simp)))
      nonempty_embedding_cycle3_cycle3⟩

end Papers.arxiv_2606_26761
