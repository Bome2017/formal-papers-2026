module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingForcing
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Set.Card

/-!
# Problem Definitions and Polynomial-Time Unique Perfect Matching Primitives (`arXiv:2608.18617`)

Formalizes Section 2 problem definitions (`arXiv.tex:119-146`) of Ryoma Aoshima, Takashi Horiyama,
Atsuki Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, and Karin Umebayashi,
*Hardness of Forcing Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3*
(`arXiv:2608.18617`), on `Mathlib`'s `SimpleGraph` and `Cslib.Complexity` decision-problem
encodings, together with polynomial-time decision procedures for unique perfect matchings,
valid perfect-matching edge lists, and bounded maximum degree.

## Main definitions

* `Papers.arxiv_2608_18617.IsForcingSet`, `Papers.arxiv_2608_18617.IsAntiForcingSet`:
  forcing sets and anti-forcing sets of perfect matchings recalled from `PaperLib.SimpleGraph`.
* `Papers.arxiv_2608_18617.ForcingGPMInstance`, `Papers.arxiv_2608_18617.encForcingGPMInstance`:
  encoded instances `(G, M, k)` of `ForcingGPM` and `Anti-ForcingGPM`.
* `Papers.arxiv_2608_18617.ForcingPMInstance`, `Papers.arxiv_2608_18617.encForcingPMInstance`:
  encoded instances `(G, k)` of `ForcingPM` and `Anti-ForcingPM`.
* `Papers.arxiv_2608_18617.ForcingGPM`, `Papers.arxiv_2608_18617.ForcingPM`,
  `Papers.arxiv_2608_18617.AntiForcingGPM`, `Papers.arxiv_2608_18617.AntiForcingPM`, and their
  bipartite maximum-degree-`d` restrictions.
* `Papers.arxiv_2608_18617.decideUniquePerfectMatching`,
  `Papers.arxiv_2608_18617.decideValidPerfectMatching`,
  `Papers.arxiv_2608_18617.decideMaxDegreeLe`: polynomial-time decision primitives.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Recall of forcing and anti-forcing sets on `SimpleGraph` -/

/-- Forcing set of a perfect matching `M` in a simple graph `G` (`arXiv.tex:126`). -/
abbrev IsForcingSet {V : Type*} (G : _root_.SimpleGraph V) (M : G.Subgraph)
    (F : Set (Sym2 V)) : Prop :=
  PaperLib.SimpleGraph.IsForcingSet G M F

/-- Anti-forcing set of a perfect matching `M` in a simple graph `G` (`arXiv.tex:127`). -/
abbrev IsAntiForcingSet {V : Type*} (G : _root_.SimpleGraph V) (M : G.Subgraph)
    (A : Set (Sym2 V)) : Prop :=
  PaperLib.SimpleGraph.IsAntiForcingSet G M A

/-! ### Encoded problem instances -/

/-- An instance `(G, M, k)` of `ForcingGPM` or `Anti-ForcingGPM` (`arXiv.tex:129, 144`). -/
@[ext]
structure ForcingGPMInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The given perfect matching `M`, represented as a list of vertex pairs. -/
  matching : List (ℕ × ℕ)
  /-- The nonnegative integer size bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ForcingGPMInstance` as `(encGraph, Graph.encMatching, encNat)`. -/
enc_structure encForcingGPMInstance : ForcingGPMInstance where
  graph : encGraph,
  matching : Graph.encMatching,
  bound : encNat

/-- An instance `(G, k)` of `ForcingPM` or `Anti-ForcingPM` (`arXiv.tex:130, 145`). -/
@[ext]
structure ForcingPMInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The nonnegative integer size bound `k`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ForcingPMInstance` as `(encGraph, encNat)`. -/
enc_structure encForcingPMInstance : ForcingPMInstance where
  graph : encGraph,
  bound : encNat

/-! ### Subgraph semantics of edge lists and computational languages -/

/-- Spanning subgraph of `G.induced` cut out by an undirected edge list `edges`. -/
def matchingSubgraph (G : Graph) (edges : List (ℕ × ℕ)) : G.induced.Subgraph where
  verts := Set.univ
  Adj u v := G.induced.Adj u v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨hadj, hor⟩ ↦ ⟨hadj.symm, hor.symm⟩⟩

/-- `matchingSubgraph` spans all vertices of `G.induced`. -/
@[simp]
theorem matchingSubgraph_verts (G : Graph) (edges : List (ℕ × ℕ)) :
    (matchingSubgraph G edges).verts = Set.univ := by
  rfl

/-- Adjacency in `matchingSubgraph G edges`. -/
theorem matchingSubgraph_adj {G : Graph} {edges : List (ℕ × ℕ)}
    {u v : { v // v ∈ G.vertices }} :
    (matchingSubgraph G edges).Adj u v ↔
      G.induced.Adj u v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges) :=
  Iff.rfl

/-- Decidability of adjacency in `matchingSubgraph G edges`. -/
instance instDecidableRelMatchingSubgraphAdj (G : Graph) (edges : List (ℕ × ℕ)) :
    DecidableRel (matchingSubgraph G edges).Adj := fun u v ↦ by
  rw [matchingSubgraph_adj]
  infer_instance

/-- Validity of an input edge list `edges` as a perfect matching of `G`: every listed pair is an
edge of `G` between declared vertices, and `matchingSubgraph G edges` is a perfect matching of
`G.induced`. -/
def IsValidPerfectMatchingInput (G : Graph) (edges : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.toSimpleGraph.Adj e.1 e.2) ∧
    (matchingSubgraph G edges).IsPerfectMatching

/-- Explicit characterization of `IsValidPerfectMatchingInput`. -/
theorem isValidPerfectMatchingInput_iff {G : Graph} {edges : List (ℕ × ℕ)} :
    IsValidPerfectMatchingInput G edges ↔
      (∀ e ∈ edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.toSimpleGraph.Adj e.1 e.2) ∧
        (matchingSubgraph G edges).IsPerfectMatching :=
  Iff.rfl

/-- Projection to `(matchingSubgraph G edges).IsPerfectMatching`. -/
theorem IsValidPerfectMatchingInput.isPerfectMatching {G : Graph} {edges : List (ℕ × ℕ)}
    (h : IsValidPerfectMatchingInput G edges) :
    (matchingSubgraph G edges).IsPerfectMatching :=
  h.2

/-- Decision problem `ForcingGPM` (`arXiv.tex:129`): given `(G, M, k)` where `M` is a perfect
matching of `G`, decide whether `M` admits a forcing set of size at most `k`. -/
def ForcingGPM : Set ForcingGPMInstance :=
  { x | IsValidPerfectMatchingInput x.graph x.matching ∧
    ∃ F : Set (Sym2 { v // v ∈ x.graph.vertices }),
      IsForcingSet x.graph.induced (matchingSubgraph x.graph x.matching) F ∧
      F.ncard ≤ x.bound }

/-- Membership characterization for `ForcingGPM`. -/
theorem mem_ForcingGPM_iff {x : ForcingGPMInstance} :
    x ∈ ForcingGPM ↔
      IsValidPerfectMatchingInput x.graph x.matching ∧
        ∃ F : Set (Sym2 { v // v ∈ x.graph.vertices }),
          IsForcingSet x.graph.induced (matchingSubgraph x.graph x.matching) F ∧
          F.ncard ≤ x.bound :=
  Iff.rfl

/-- Decision problem `ForcingPM` (`arXiv.tex:130`): given `(G, k)`, decide whether `G` admits a
perfect matching uniquely determined by a forcing set of size at most `k`. -/
def ForcingPM : Set ForcingPMInstance :=
  { x | ∃ (M : x.graph.induced.Subgraph) (F : Set (Sym2 { v // v ∈ x.graph.vertices })),
      IsForcingSet x.graph.induced M F ∧ F.ncard ≤ x.bound }

/-- Membership characterization for `ForcingPM`. -/
theorem mem_ForcingPM_iff {x : ForcingPMInstance} :
    x ∈ ForcingPM ↔
      ∃ (M : x.graph.induced.Subgraph) (F : Set (Sym2 { v // v ∈ x.graph.vertices })),
        IsForcingSet x.graph.induced M F ∧ F.ncard ≤ x.bound :=
  Iff.rfl

/-- Decision problem `Anti-ForcingGPM` (`arXiv.tex:144`): given `(G, M, k)` where `M` is a perfect
matching of `G`, decide whether `M` admits an anti-forcing set of size at most `k`. -/
def AntiForcingGPM : Set ForcingGPMInstance :=
  { x | IsValidPerfectMatchingInput x.graph x.matching ∧
    ∃ A : Set (Sym2 { v // v ∈ x.graph.vertices }),
      IsAntiForcingSet x.graph.induced (matchingSubgraph x.graph x.matching) A ∧
      A.ncard ≤ x.bound }

/-- Membership characterization for `AntiForcingGPM`. -/
theorem mem_AntiForcingGPM_iff {x : ForcingGPMInstance} :
    x ∈ AntiForcingGPM ↔
      IsValidPerfectMatchingInput x.graph x.matching ∧
        ∃ A : Set (Sym2 { v // v ∈ x.graph.vertices }),
          IsAntiForcingSet x.graph.induced (matchingSubgraph x.graph x.matching) A ∧
          A.ncard ≤ x.bound :=
  Iff.rfl

/-- Decision problem `Anti-ForcingPM` (`arXiv.tex:145`): given `(G, k)`, decide whether `G` admits
a perfect matching uniquely determined by an anti-forcing set of size at most `k`. -/
def AntiForcingPM : Set ForcingPMInstance :=
  { x | ∃ (M : x.graph.induced.Subgraph) (A : Set (Sym2 { v // v ∈ x.graph.vertices })),
      IsAntiForcingSet x.graph.induced M A ∧ A.ncard ≤ x.bound }

/-- Membership characterization for `AntiForcingPM`. -/
theorem mem_AntiForcingPM_iff {x : ForcingPMInstance} :
    x ∈ AntiForcingPM ↔
      ∃ (M : x.graph.induced.Subgraph) (A : Set (Sym2 { v // v ∈ x.graph.vertices })),
        IsAntiForcingSet x.graph.induced M A ∧ A.ncard ≤ x.bound :=
  Iff.rfl

/-- `ForcingGPM` restricted to bipartite graphs of maximum degree at most `d`. -/
def ForcingGPMBipartiteMaxDeg (d : ℕ) : Set ForcingGPMInstance :=
  { x | x ∈ ForcingGPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d }

/-- Membership characterization for `ForcingGPMBipartiteMaxDeg d`. -/
theorem mem_ForcingGPMBipartiteMaxDeg_iff {d : ℕ} {x : ForcingGPMInstance} :
    x ∈ ForcingGPMBipartiteMaxDeg d ↔
      x ∈ ForcingGPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d :=
  Iff.rfl

/-- `Anti-ForcingGPM` restricted to bipartite graphs of maximum degree at most `d`. -/
def AntiForcingGPMBipartiteMaxDeg (d : ℕ) : Set ForcingGPMInstance :=
  { x | x ∈ AntiForcingGPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d }

/-- Membership characterization for `AntiForcingGPMBipartiteMaxDeg d`. -/
theorem mem_AntiForcingGPMBipartiteMaxDeg_iff {d : ℕ} {x : ForcingGPMInstance} :
    x ∈ AntiForcingGPMBipartiteMaxDeg d ↔
      x ∈ AntiForcingGPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d :=
  Iff.rfl

/-- `ForcingPM` restricted to bipartite graphs of maximum degree at most `d`. -/
def ForcingPMBipartiteMaxDeg (d : ℕ) : Set ForcingPMInstance :=
  { x | x ∈ ForcingPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d }

/-- Membership characterization for `ForcingPMBipartiteMaxDeg d`. -/
theorem mem_ForcingPMBipartiteMaxDeg_iff {d : ℕ} {x : ForcingPMInstance} :
    x ∈ ForcingPMBipartiteMaxDeg d ↔
      x ∈ ForcingPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d :=
  Iff.rfl

/-- `Anti-ForcingPM` restricted to bipartite graphs of maximum degree at most `d`. -/
def AntiForcingPMBipartiteMaxDeg (d : ℕ) : Set ForcingPMInstance :=
  { x | x ∈ AntiForcingPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d }

/-- Membership characterization for `AntiForcingPMBipartiteMaxDeg d`. -/
theorem mem_AntiForcingPMBipartiteMaxDeg_iff {d : ℕ} {x : ForcingPMInstance} :
    x ∈ AntiForcingPMBipartiteMaxDeg d ↔
      x ∈ AntiForcingPM ∧ x.graph.induced.IsBipartite ∧ x.graph.induced.maxDegree ≤ d :=
  Iff.rfl

/-! ### Polynomial-time decision primitives on `Cslib.Complexity.Graph` -/

/-- Delete a single undirected edge `e` (in both orientations) from `G`. -/
@[expose]
def deleteUndirEdge (G : Graph) (e : ℕ × ℕ) : Graph :=
  ⟨G.vertices, G.edges.filter fun f ↦ decide (f ≠ e ∧ (f.2, f.1) ≠ e)⟩

/-- Delete a list of undirected edges `es` (in both orientations) from `G`. -/
@[expose]
def deleteUndirEdges (G : Graph) (es : List (ℕ × ℕ)) : Graph :=
  ⟨G.vertices, G.edges.filter fun f ↦ decide (f ∉ es ∧ (f.2, f.1) ∉ es)⟩

/-- Adjacency in `(deleteUndirEdge G e).toSimpleGraph`. -/
theorem toSimpleGraph_deleteUndirEdge_adj {G : Graph} {e : ℕ × ℕ} {u v : ℕ} :
    (deleteUndirEdge G e).toSimpleGraph.Adj u v ↔
      G.toSimpleGraph.Adj u v ∧ (u, v) ≠ e ∧ (v, u) ≠ e := by
  simp only [Graph.toSimpleGraph_adj, deleteUndirEdge, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Adjacency in `(deleteUndirEdges G es).toSimpleGraph`. -/
theorem toSimpleGraph_deleteUndirEdges_adj {G : Graph} {es : List (ℕ × ℕ)} {u v : ℕ} :
    (deleteUndirEdges G es).toSimpleGraph.Adj u v ↔
      G.toSimpleGraph.Adj u v ∧ (u, v) ∉ es ∧ (v, u) ∉ es := by
  simp only [Graph.toSimpleGraph_adj, deleteUndirEdges, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Polynomial-time test deciding whether `G.induced` has a unique perfect matching: compute a
perfect matching `pm` via `G.perfectMatching`, and verify that deleting each edge `e ∈ pm`
eliminates all perfect matchings. -/
def decideUniquePerfectMatching (G : Graph) : Bool :=
  match G.perfectMatching with
  | none => false
  | some pm => pm.all fun e ↦ !(deleteUndirEdge G e).decidePerfectMatching

/-- `deleteUndirEdge` is computable in polynomial time. -/
theorem computableInPolyTime_deleteUndirEdge :
    ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) ↦ deleteUndirEdge p.1 p.2)
      (encPair encGraph (encPair encNat encNat)) encGraph := by
  unfold deleteUndirEdge
  fun_prop

/-- `deleteUndirEdges` is computable in polynomial time. -/
theorem computableInPolyTime_deleteUndirEdges :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) ↦ deleteUndirEdges p.1 p.2)
      (encPair encGraph Graph.encMatching) encGraph := by
  unfold deleteUndirEdges Graph.encMatching
  fun_prop

/-- `decideUniquePerfectMatching` is computable in polynomial time. -/
theorem computableInPolyTime_decideUniquePerfectMatching :
    ComputableInPolyTime decideUniquePerfectMatching encGraph encBool := by
  have hstep : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) ↦ !(deleteUndirEdge p.1 p.2).decidePerfectMatching)
      (encPair encGraph (encPair encNat encNat)) encBool :=
    bool_not.comp (Graph.computableInPolyTime_decidePerfectMatching.comp
      computableInPolyTime_deleteUndirEdge)
  have hall : ComputableInPolyTime
      (fun G : Graph ↦ G.maximumMatching.all fun e ↦
        !(deleteUndirEdge G e).decidePerfectMatching)
      encGraph encBool :=
    allWithInput Graph.computableInPolyTime_maximumMatching hstep
  have heq : decideUniquePerfectMatching = fun G : Graph ↦
      G.decidePerfectMatching &&
        G.maximumMatching.all fun e ↦ !(deleteUndirEdge G e).decidePerfectMatching := by
    funext G
    unfold decideUniquePerfectMatching Graph.decidePerfectMatching
    cases hp : G.perfectMatching with
    | none => rfl
    | some pm =>
      obtain ⟨rfl, -⟩ := Graph.perfectMatching_spec hp
      simp
  rw [heq]
  exact bool_and.comp (Graph.computableInPolyTime_decidePerfectMatching.prod hall)

/-- Correctness of `decideUniquePerfectMatching`: it returns `true` if and only if `G.induced`
admits a unique perfect matching. -/
theorem decideUniquePerfectMatching_eq_true_iff (G : Graph) :
    decideUniquePerfectMatching G = true ↔
      ∃! M : G.induced.Subgraph, M.IsPerfectMatching := by
  unfold decideUniquePerfectMatching
  cases hp : G.perfectMatching with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨M, hM, -⟩
    exact (Graph.perfectMatching_eq_none_iff G).mp hp ⟨M, hM⟩
  | some pm =>
    obtain ⟨rfl, hM₀⟩ := Graph.perfectMatching_spec hp
    simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    constructor
    · intro hall
      refine ⟨G.maximumMatchingSubgraph, hM₀, fun M' hM' ↦ ?_⟩
      refine (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset hM₀ hM' ?_).symm
      intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        have huv : G.maximumMatchingSubgraph.Adj u v := hs
        by_contra hn
        have hn' : ¬ M'.Adj u v := hn
        rcases (Graph.maximumMatchingSubgraph_adj_iff G u v).mp huv with he | he
        · apply hall (u.val, v.val) he
          rw [Graph.decidePerfectMatching_eq_true]
          let N : (deleteUndirEdge G (u.val, v.val)).induced.Subgraph :=
            { verts := Set.univ
              Adj := fun a b ↦ M'.Adj ⟨a.val, a.2⟩ ⟨b.val, b.2⟩
              adj_sub := fun {a b} hab ↦ by
                rw [Graph.induced_adj, toSimpleGraph_deleteUndirEdge_adj]
                refine ⟨M'.adj_sub hab, ?_, ?_⟩
                · intro heq
                  injection heq with h1 h2
                  have ha : (⟨a.val, a.2⟩ : { w // w ∈ G.vertices }) = u := Subtype.ext h1
                  have hb : (⟨b.val, b.2⟩ : { w // w ∈ G.vertices }) = v := Subtype.ext h2
                  exact hn' (ha ▸ hb ▸ hab)
                · intro heq
                  injection heq with h1 h2
                  have hb : (⟨b.val, b.2⟩ : { w // w ∈ G.vertices }) = u := Subtype.ext h1
                  have ha : (⟨a.val, a.2⟩ : { w // w ∈ G.vertices }) = v := Subtype.ext h2
                  exact hn' (M'.adj_symm (ha ▸ hb ▸ hab))
              edge_vert := fun _ ↦ Set.mem_univ _
              symm := ⟨fun _ _ hab ↦ M'.adj_symm hab⟩ }
          refine ⟨N, Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
          obtain ⟨b, hab, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' ⟨a.val, a.2⟩
          exact ⟨⟨b.val, b.2⟩, hab, fun c hac ↦ Subtype.ext (congrArg Subtype.val (huniq _ hac))⟩
        · apply hall (v.val, u.val) he
          rw [Graph.decidePerfectMatching_eq_true]
          let N : (deleteUndirEdge G (v.val, u.val)).induced.Subgraph :=
            { verts := Set.univ
              Adj := fun a b ↦ M'.Adj ⟨a.val, a.2⟩ ⟨b.val, b.2⟩
              adj_sub := fun {a b} hab ↦ by
                rw [Graph.induced_adj, toSimpleGraph_deleteUndirEdge_adj]
                refine ⟨M'.adj_sub hab, ?_, ?_⟩
                · intro heq
                  injection heq with h1 h2
                  have ha : (⟨a.val, a.2⟩ : { w // w ∈ G.vertices }) = v := Subtype.ext h1
                  have hb : (⟨b.val, b.2⟩ : { w // w ∈ G.vertices }) = u := Subtype.ext h2
                  exact hn' (M'.adj_symm (ha ▸ hb ▸ hab))
                · intro heq
                  injection heq with h1 h2
                  have hb : (⟨b.val, b.2⟩ : { w // w ∈ G.vertices }) = v := Subtype.ext h1
                  have ha : (⟨a.val, a.2⟩ : { w // w ∈ G.vertices }) = u := Subtype.ext h2
                  exact hn' (ha ▸ hb ▸ hab)
              edge_vert := fun _ ↦ Set.mem_univ _
              symm := ⟨fun _ _ hab ↦ M'.adj_symm hab⟩ }
          refine ⟨N, Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
          obtain ⟨b, hab, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM' ⟨a.val, a.2⟩
          exact ⟨⟨b.val, b.2⟩, hab, fun c hac ↦ Subtype.ext (congrArg Subtype.val (huniq _ hac))⟩
    · rintro ⟨M_u, _, huniq⟩ e he hdec
      obtain ⟨N, hN⟩ := (Graph.decidePerfectMatching_eq_true _).mp hdec
      obtain ⟨_, _, huV, hvV⟩ := Graph.of_mem_maximumMatching he
      let N' : G.induced.Subgraph :=
        { verts := Set.univ
          Adj := fun a b ↦ N.Adj ⟨a.val, a.2⟩ ⟨b.val, b.2⟩
          adj_sub := fun {a b} hab ↦ by
            have hd := N.adj_sub hab
            rw [Graph.induced_adj, toSimpleGraph_deleteUndirEdge_adj] at hd
            exact hd.1
          edge_vert := fun _ ↦ Set.mem_univ _
          symm := ⟨fun _ _ hab ↦ N.adj_symm hab⟩ }
      have hN' : N'.IsPerfectMatching := by
        rw [Subgraph.isPerfectMatching_iff]
        intro a
        obtain ⟨b, hab, hbu⟩ := Subgraph.isPerfectMatching_iff.mp hN ⟨a.val, a.2⟩
        exact ⟨⟨b.val, b.2⟩, hab, fun c hac ↦ Subtype.ext (congrArg Subtype.val (hbu _ hac))⟩
      have heq : N' = G.maximumMatchingSubgraph :=
        (huniq N' hN').trans (huniq G.maximumMatchingSubgraph hM₀).symm
      have hadj0 : G.maximumMatchingSubgraph.Adj ⟨e.1, huV⟩ ⟨e.2, hvV⟩ :=
        (Graph.maximumMatchingSubgraph_adj_iff G ⟨e.1, huV⟩ ⟨e.2, hvV⟩).mpr (Or.inl he)
      have hadjN' : N'.Adj ⟨e.1, huV⟩ ⟨e.2, hvV⟩ := heq ▸ hadj0
      have hd := N.adj_sub hadjN'
      rw [Graph.induced_adj, toSimpleGraph_deleteUndirEdge_adj] at hd
      exact hd.2.1 (Prod.ext rfl rfl)

/-- Executable test checking `G.induced.maxDegree ≤ d`. -/
def decideMaxDegreeLe (d : ℕ) (G : Graph) : Bool :=
  G.distinctVertices.all fun u ↦
    decide ((G.distinctVertices.filter fun v ↦ G.adjBool u v).length ≤ d)

/-- `decideMaxDegreeLe d` is computable in polynomial time. -/
theorem computableInPolyTime_decideMaxDegreeLe (d : ℕ) :
    ComputableInPolyTime (decideMaxDegreeLe d) encGraph encBool := by
  have hdeg : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (p.1.distinctVertices.filter fun v ↦ p.1.adjBool p.2 v).length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp
      (filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
        (Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)))
  have hle : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ decide ((p.1.distinctVertices.filter fun v ↦ p.1.adjBool p.2 v).length ≤
        d))
      (encPair encGraph encNat) encBool :=
    binary_le' (unary_to_binary.comp hdeg) (const d)
  unfold decideMaxDegreeLe
  exact allWithInput Graph.computableInPolyTime_distinctVertices hle

/-- Correctness of `decideMaxDegreeLe d G`: it returns `true` iff `G.induced.maxDegree ≤ d`. -/
theorem decideMaxDegreeLe_eq_true_iff (d : ℕ) (G : Graph) :
    decideMaxDegreeLe d G = true ↔ G.induced.maxDegree ≤ d := by
  rw [decideMaxDegreeLe, List.all_eq_true]
  have hmax : G.induced.maxDegree ≤ d ↔ ∀ u : { v // v ∈ G.vertices }, G.induced.degree u ≤ d :=
    ⟨fun h u ↦ (G.induced.degree_le_maxDegree u).trans h,
      G.induced.maxDegree_le_of_forall_degree_le d⟩
  rw [hmax]
  have hdeg : ∀ u : { v // v ∈ G.vertices },
      (G.distinctVertices.filter fun v ↦ G.adjBool u.val v).length = G.induced.degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _),
      ← card_neighborFinset_eq_degree]
    let f : { w // w ∈ G.vertices } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have himg : (G.induced.neighborFinset u).map f =
        (G.distinctVertices.filter fun v ↦ G.adjBool u.val v).toFinset := by
      ext v
      simp only [Finset.mem_map, mem_neighborFinset, Graph.induced_adj, List.mem_toFinset,
        List.mem_filter, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hadj, hw⟩ ↦ hw ▸ ⟨w.2, hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩
    rw [← himg, Finset.card_map]
  constructor
  · intro h u
    rw [← hdeg u]
    exact of_decide_eq_true (h u.val ((Graph.mem_distinctVertices).mpr u.2))
  · intro h v hv
    have hv' : v ∈ G.vertices := (Graph.mem_distinctVertices).mp hv
    exact decide_eq_true ((hdeg ⟨v, hv'⟩).trans_le (h ⟨v, hv'⟩))

/-- Executable test checking `IsValidPerfectMatchingInput G edges`. -/
def decideValidPerfectMatching (G : Graph) (edges : List (ℕ × ℕ)) : Bool :=
  edges.all (fun e ↦ decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) && G.adjBool e.1 e.2) &&
    G.distinctVertices.all fun u ↦
      decide ((G.distinctVertices.filter fun v ↦
        G.adjBool u v && (decide ((u, v) ∈ edges) || decide ((v, u) ∈ edges))).length = 1)

/-- `decideValidPerfectMatching` is computable in polynomial time. -/
theorem computableInPolyTime_decideValidPerfectMatching :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) ↦ decideValidPerfectMatching p.1 p.2)
      (encPair encGraph Graph.encMatching) encBool := by
  unfold Graph.encMatching
  have hedge_ok : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        decide (q.2.1 ∈ q.1.1.vertices) && decide (q.2.2 ∈ q.1.1.vertices) &&
          q.1.1.adjBool q.2.1 q.2.2)
      (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
      encBool := by
    have hmem1 : ComputableInPolyTime
        (fun q : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (q.2.1 ∈ q.1.1.vertices))
        (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
        encBool := by
      fun_prop [encGraph_vertices_polyTime]
    have hmem2 : ComputableInPolyTime
        (fun q : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ decide (q.2.2 ∈ q.1.1.vertices))
        (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
        encBool := by
      fun_prop [encGraph_vertices_polyTime]
    have hadj : ComputableInPolyTime
        (fun q : (Graph × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.1.adjBool q.2.1 q.2.2)
        (encPair (encPair encGraph (encList (encPair encNat encNat))) (encPair encNat encNat))
        encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
    exact bool_and.comp ((bool_and.comp (hmem1.prod hmem2)).prod hadj)
  have hall_edges : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ) ↦
        p.2.all fun e ↦ decide (e.1 ∈ p.1.vertices) && decide (e.2 ∈ p.1.vertices) &&
          p.1.adjBool e.1 e.2)
      (encPair encGraph (encList (encPair encNat encNat))) encBool :=
    allWithInput (snd _ _) hedge_ok
  have hpred : ComputableInPolyTime
      (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        r.1.1.1.adjBool r.1.2 r.2 &&
          (decide ((r.1.2, r.2) ∈ r.1.1.2) || decide ((r.2, r.1.2) ∈ r.1.1.2)))
      (encPair (encPair (encPair encGraph (encList (encPair encNat encNat))) encNat) encNat)
      encBool := by
    have hadj : ComputableInPolyTime
        (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.1.adjBool r.1.2 r.2)
        (encPair (encPair (encPair encGraph (encList (encPair encNat encNat))) encNat) encNat)
        encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
    have hmem : ComputableInPolyTime
        (fun r : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          decide ((r.1.2, r.2) ∈ r.1.1.2) || decide ((r.2, r.1.2) ∈ r.1.1.2))
        (encPair (encPair (encPair encGraph (encList (encPair encNat encNat))) encNat) encNat)
        encBool := by
      fun_prop
    exact bool_and.comp (hadj.prod hmem)
  have hlen : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦
        (q.1.1.distinctVertices.filter fun v ↦
          q.1.1.adjBool q.2 v && (decide ((q.2, v) ∈ q.1.2) || decide ((v, q.2) ∈ q.1.2))).length)
      (encPair (encPair encGraph (encList (encPair encNat encNat))) encNat) encUnary :=
    (length_list encNat).comp
      (filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)) hpred)
  have heq1 : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦
        decide ((q.1.1.distinctVertices.filter fun v ↦
          q.1.1.adjBool q.2 v &&
            (decide ((q.2, v) ∈ q.1.2) || decide ((v, q.2) ∈ q.1.2))).length = 1))
      (encPair (encPair encGraph (encList (encPair encNat encNat))) encNat) encBool :=
    decide_eq' (unary_to_binary.comp hlen) (const 1)
  have hall_verts : ComputableInPolyTime
      (fun p : Graph × List (ℕ × ℕ) ↦ p.1.distinctVertices.all fun u ↦
        decide ((p.1.distinctVertices.filter fun v ↦
          p.1.adjBool u v && (decide ((u, v) ∈ p.2) || decide ((v, u) ∈ p.2))).length = 1))
      (encPair encGraph (encList (encPair encNat encNat))) encBool :=
    allWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)) heq1
  unfold decideValidPerfectMatching
  exact bool_and.comp (hall_edges.prod hall_verts)

/-- Correctness of `decideValidPerfectMatching`: it returns `true` iff
`IsValidPerfectMatchingInput G edges`. -/
theorem decideValidPerfectMatching_eq_true_iff (G : Graph) (edges : List (ℕ × ℕ)) :
    decideValidPerfectMatching G edges = true ↔ IsValidPerfectMatchingInput G edges := by
  rw [decideValidPerfectMatching, IsValidPerfectMatchingInput,
    Subgraph.isPerfectMatching_iff_forall_degree]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  refine and_congr (forall₂_congr fun _ _ ↦ and_assoc) ?_
  have hdeg : ∀ u : { v // v ∈ G.vertices },
      (G.distinctVertices.filter fun v ↦
        G.adjBool u.val v &&
          (decide ((u.val, v) ∈ edges) || decide ((v, u.val) ∈ edges))).length =
        (matchingSubgraph G edges).degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _),
      Subgraph.degree]
    let f : { w // w ∈ G.vertices } ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have himg : ((matchingSubgraph G edges).neighborSet u).toFinset.map f =
        (G.distinctVertices.filter fun v ↦
          G.adjBool u.val v &&
            (decide ((u.val, v) ∈ edges) || decide ((v, u.val) ∈ edges))).toFinset := by
      ext v
      simp only [Finset.mem_map, Set.mem_toFinset, Subgraph.mem_neighborSet, matchingSubgraph_adj,
        Graph.induced_adj, List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        Bool.and_eq_true, Graph.adjBool_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hadj, hw⟩ ↦ hw ▸ ⟨w.2, hadj⟩, fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩
    rw [← himg, Finset.card_map]
    exact Set.toFinset_card _
  constructor
  · intro h u
    rw [← hdeg u]
    exact h u.val ((Graph.mem_distinctVertices).mpr u.2)
  · intro h v hv
    have hv' : v ∈ G.vertices := (Graph.mem_distinctVertices).mp hv
    rw [hdeg ⟨v, hv'⟩]
    exact h ⟨v, hv'⟩

end Papers.arxiv_2608_18617
