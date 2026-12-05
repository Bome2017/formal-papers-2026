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

public import Papers.arxiv_2608_18617.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Set.Card

/-!
# Section 3: Edge Subdivision and Reductions from Forcing to Anti-Forcing

Formalizes Section 3.1 (Lemmas 3–5, Theorems 1–2) and Section 3.2 Lemma 6 of `arXiv:2608.18617`:

* `Papers.arxiv_2608_18617.lem_prop_M` (`\label{lem:prop_M}`, `arXiv.tex:184-191`): subdivided
  edge dichotomy for perfect matchings of `G'`.
* `Papers.arxiv_2608_18617.lem_one_to_one` (`\label{lem:one-to-one}`, `arXiv.tex:201-203`):
  bijection between perfect matchings of `G` and perfect matchings of `G'`.
* `Papers.arxiv_2608_18617.lem_replace_A` (`\label{lem:replace_A}`, `arXiv.tex:259-261`):
  compression of anti-forcing sets into `E_mid`.
* `Papers.arxiv_2608_18617.thm_FGPMtoAFGPM_reduction` (`\label{thm:FGPMtoAFGPM_reduction}`,
  `arXiv.tex:287-289`): polynomial-time reduction from `ForcingGPM` to `Anti-ForcingGPM`.
* `Papers.arxiv_2608_18617.thm_FPMtoAFPM_reduction` (`\label{thm:FPMtoAFPM_reduction}`,
  `arXiv.tex:322-324`): polynomial-time reduction from `ForcingPM` to `Anti-ForcingPM`.
* `Papers.arxiv_2608_18617.lem_bipartite` (`\label{lem:bipartite}`, `arXiv.tex:346-349`):
  preservation of bipartiteness and maximum degree `k ≥ 2` under 2-subdivision.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Combinatorial 2-subdivision lemmas (Lemmas 3, 4, 5, and 6) -/

/-- **Lemma 3** (`\label{lem:prop_M}`, `arXiv.tex:184-191`): for any perfect matching `M'` of the
2-subdivision `G' = twoSubdivide G` and any edge `h : G.Adj u v`, either `e^mid ∈ M'` and
`e^u, e^v ∉ M'`, or `e^mid ∉ M'` and `e^u, e^v ∈ M'`, exclusively. -/
theorem lem_prop_M {V : Type*} {G : _root_.SimpleGraph V}
    {M' : (PaperLib.SimpleGraph.twoSubdivide G).Subgraph} (hM' : M'.IsPerfectMatching)
    {u v : V} (h : G.Adj u v) :
    Xor (PaperLib.SimpleGraph.midEdge G h ∈ M'.edgeSet ∧
          PaperLib.SimpleGraph.endEdge G h ∉ M'.edgeSet ∧
          PaperLib.SimpleGraph.endEdge G h.symm ∉ M'.edgeSet)
      (PaperLib.SimpleGraph.midEdge G h ∉ M'.edgeSet ∧
          PaperLib.SimpleGraph.endEdge G h ∈ M'.edgeSet ∧
          PaperLib.SimpleGraph.endEdge G h.symm ∈ M'.edgeSet) :=
  PaperLib.SimpleGraph.twoSubdivide_perfectMatching_dichotomy hM' h

/-- **Lemma 4** (`\label{lem:one-to-one}`, `arXiv.tex:201-203`): one-to-one correspondence between
the perfect matchings of `G` and the perfect matchings of `G' = twoSubdivide G`. -/
def lem_one_to_one {V : Type*} (G : _root_.SimpleGraph V) :
    { M : G.Subgraph // M.IsPerfectMatching } ≃
      { M' : (PaperLib.SimpleGraph.twoSubdivide G).Subgraph // M'.IsPerfectMatching } :=
  PaperLib.SimpleGraph.twoSubdividePerfectMatchingEquiv G

/-- **Lemma 5** (`\label{lem:replace_A}`, `arXiv.tex:259-261`): for any perfect matching `M'` of
`G' = twoSubdivide G` on a finite graph `G` and any anti-forcing set `A` of `M'`, there exists an
anti-forcing set `A'` of `M'` such that `A'.ncard ≤ A.ncard` and `A' ⊆ midEdgeSet G`. -/
theorem lem_replace_A {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {M' : (PaperLib.SimpleGraph.twoSubdivide G).Subgraph}
    {A : Set (Sym2 (PaperLib.SimpleGraph.TwoSubdivideVert G))}
    (hA : IsAntiForcingSet (PaperLib.SimpleGraph.twoSubdivide G) M' A) :
    ∃ A' : Set (Sym2 (PaperLib.SimpleGraph.TwoSubdivideVert G)),
      IsAntiForcingSet (PaperLib.SimpleGraph.twoSubdivide G) M' A' ∧
      A' ⊆ PaperLib.SimpleGraph.midEdgeSet G ∧ A'.ncard ≤ A.ncard :=
  PaperLib.SimpleGraph.exists_isAntiForcingSet_subset_midEdgeSet (Set.toFinite A) hA

/-- **Lemma 6** (`\label{lem:bipartite}`, `arXiv.tex:346-349`): for `k ≥ 2`, if `G` is a bipartite
graph of maximum degree at most `k`, then `twoSubdivide G` is also a bipartite graph of maximum
degree at most `k`. -/
theorem lem_bipartite {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype (PaperLib.SimpleGraph.TwoSubdivideVert G)]
    [DecidableRel (PaperLib.SimpleGraph.twoSubdivide G).Adj]
    {k : ℕ} (hk : 2 ≤ k) (hbip : G.IsBipartite) (hdeg : G.maxDegree ≤ k) :
    (PaperLib.SimpleGraph.twoSubdivide G).IsBipartite ∧
      (PaperLib.SimpleGraph.twoSubdivide G).maxDegree ≤ k :=
  ⟨PaperLib.SimpleGraph.twoSubdivide_isBipartite_iff.mpr hbip,
    PaperLib.SimpleGraph.maxDegree_twoSubdivide_le_of_two_le G hk hdeg⟩

/-- Exact-degree companion to **Lemma 6** (`arXiv.tex:354`): for `k ≥ 2`, if `G` is bipartite with
`G.maxDegree = k`, then `twoSubdivide G` is bipartite with `(twoSubdivide G).maxDegree = k`. -/
theorem lem_bipartite_exact {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype (PaperLib.SimpleGraph.TwoSubdivideVert G)]
    [DecidableRel (PaperLib.SimpleGraph.twoSubdivide G).Adj]
    {k : ℕ} (hk : 2 ≤ k) (hbip : G.IsBipartite) (hdeg : G.maxDegree = k) :
    (PaperLib.SimpleGraph.twoSubdivide G).IsBipartite ∧
      (PaperLib.SimpleGraph.twoSubdivide G).maxDegree = k :=
  ⟨PaperLib.SimpleGraph.twoSubdivide_isBipartite_iff.mpr hbip,
    PaperLib.SimpleGraph.maxDegree_twoSubdivide_eq_of_two_le G hk hdeg⟩

/-! ### Encoded 2-subdivision on `Cslib.Complexity.Graph` -/

/-- Encoded 2-subdivision `G'` of `G : Graph` (`arXiv.tex:173-182`): each declared vertex `v` is
encoded as `3 * v`, and the `i`-th undirected edge `e = (u, v)` of `G.edgeList` introduces the two
subdivision vertices `3 * i + 1` and `3 * i + 2` and the three edges `(3 * u, 3 * i + 1)`,
`(3 * i + 1, 3 * i + 2)`, and `(3 * i + 2, 3 * v)`. -/
def subdivideGraph (G : Graph) : Graph where
  vertices :=
    (G.distinctVertices.map fun v ↦ 3 * v) ++
      ((List.range G.edgeList.length).flatMap fun i ↦ [3 * i + 1, 3 * i + 2])
  edges :=
    (List.range G.edgeList.length).flatMap fun i ↦
      let e := G.edgeList.getD i (0, 0)
      [(3 * e.1, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i + 2, 3 * e.2)]

/-- Encoded lifted matching `φ(M)` in `subdivideGraph G` (`arXiv.tex:208-212`): each edge `e` of
`G.edgeList` appearing in `edges` (in either orientation) contributes its two end edges, and each
remaining edge contributes its middle edge. -/
def subdivideMatching (G : Graph) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range G.edgeList.length).flatMap fun i ↦
    let e := G.edgeList.getD i (0, 0)
    if decide (e ∈ edges ∨ (e.2, e.1) ∈ edges) then
      [(3 * e.1, 3 * i + 1), (3 * i + 2, 3 * e.2)]
    else
      [(3 * i + 1, 3 * i + 2)]

/-- `subdivideGraph` is computable in polynomial time (`O(|V| + |E|)`). -/
theorem computableInPolyTime_subdivideGraph :
    ComputableInPolyTime subdivideGraph encGraph encGraph := by
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.edgeList.length)
      encGraph (encList encUnary) :=
    range.comp ((length_list (encPair encNat encNat)).comp Graph.computableInPolyTime_edgeList)
  have hv1 : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.map fun v ↦ 3 * v)
      encGraph (encList encNat) := by
    refine mapWithInput Graph.computableInPolyTime_distinctVertices ?_
    exact binary_mul' (const 3) (snd encGraph encNat)
  have hv2 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range G.edgeList.length).flatMap fun i ↦ [3 * i + 1, 3 * i + 2])
      encGraph (encList encNat) := by
    refine flatMapWithInput hrange ?_
    have hi : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) (encPair encGraph encUnary) encNat :=
      unary_to_binary.comp (snd encGraph encUnary)
    have h1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * p.2 + 1)
        (encPair encGraph encUnary) encNat :=
      binary_add' (binary_mul' (const 3) hi) (const 1)
    have h2 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * p.2 + 2)
        (encPair encGraph encUnary) encNat :=
      binary_add' (binary_mul' (const 3) hi) (const 2)
    exact h1.cons' (h2.cons' (const []))
  have hverts : ComputableInPolyTime (fun G : Graph ↦ (subdivideGraph G).vertices)
      encGraph (encList encNat) :=
    (listAppend encNat).comp (hv1.prod hv2)
  have hedges : ComputableInPolyTime (fun G : Graph ↦ (subdivideGraph G).edges)
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    have he : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.edgeList.getD p.2 (0, 0))
        (encPair encGraph encUnary) (encPair encNat encNat) :=
      listGetDWithInput (Graph.computableInPolyTime_edgeList.comp (fst encGraph encUnary))
        (snd encGraph encUnary) (0, 0)
    have hi : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) (encPair encGraph encUnary) encNat :=
      unary_to_binary.comp (snd encGraph encUnary)
    have he1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * (p.1.edgeList.getD p.2 (0, 0)).1)
        (encPair encGraph encUnary) encNat :=
      binary_mul' (const 3) ((fst encNat encNat).comp he)
    have he2 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * (p.1.edgeList.getD p.2 (0, 0)).2)
        (encPair encGraph encUnary) encNat :=
      binary_mul' (const 3) ((snd encNat encNat).comp he)
    have hi1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * p.2 + 1)
        (encPair encGraph encUnary) encNat :=
      binary_add' (binary_mul' (const 3) hi) (const 1)
    have hi2 : ComputableInPolyTime (fun p : Graph × ℕ ↦ 3 * p.2 + 2)
        (encPair encGraph encUnary) encNat :=
      binary_add' (binary_mul' (const 3) hi) (const 2)
    exact (he1.prod hi1).cons' ((hi1.prod hi2).cons' ((hi2.prod he2).cons' (const [])))
  exact encGraph_mk_polyTime hverts hedges

/-- `subdivideMatching` is computable in polynomial time. -/
theorem computableInPolyTime_subdivideMatching :
    ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) ↦ subdivideMatching p.1 p.2)
      (encPair encGraph Graph.encMatching) Graph.encMatching := by
  unfold subdivideMatching Graph.encMatching
  let encIn := encPair encGraph (encList (encPair encNat encNat))
  have hrange : ComputableInPolyTime (fun p : Graph × List (ℕ × ℕ) ↦ List.range p.1.edgeList.length)
      encIn (encList encUnary) :=
    range.comp ((length_list (encPair encNat encNat)).comp
      (Graph.computableInPolyTime_edgeList.comp (fst _ _)))
  refine flatMapWithInput hrange ?_
  let encQ := encPair encIn encUnary
  have he : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ q.1.1.edgeList.getD q.2 (0, 0))
      encQ (encPair encNat encNat) :=
    listGetDWithInput (Graph.computableInPolyTime_edgeList.comp ((fst _ _).comp (fst _ _)))
      (snd _ _) (0, 0)
  have hm : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
      encQ (encList (encPair encNat encNat)) :=
    (snd _ _).comp (fst _ _)
  have hmem1 : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ decide (q.1.1.edgeList.getD q.2 (0, 0) ∈ q.1.2))
      encQ encBool :=
    (by fun_prop : ComputableInPolyTime (fun r : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (r.1 ∈ r.2))
      (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp (he.prod hm)
  have he_swap : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦
        ((q.1.1.edgeList.getD q.2 (0, 0)).2, (q.1.1.edgeList.getD q.2 (0, 0)).1))
      encQ (encPair encNat encNat) :=
    ((snd encNat encNat).comp he).prod ((fst encNat encNat).comp he)
  have hmem2 : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦
        decide (((q.1.1.edgeList.getD q.2 (0, 0)).2,
          (q.1.1.edgeList.getD q.2 (0, 0)).1) ∈ q.1.2))
      encQ encBool :=
    (by fun_prop : ComputableInPolyTime (fun r : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (r.1 ∈ r.2))
      (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp
      (he_swap.prod hm)
  have hcond : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦
        decide (q.1.1.edgeList.getD q.2 (0, 0) ∈ q.1.2 ∨
          ((q.1.1.edgeList.getD q.2 (0, 0)).2, (q.1.1.edgeList.getD q.2 (0, 0)).1) ∈ q.1.2))
      encQ encBool :=
    decide_or hmem1 hmem2
  have hi : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ q.2) encQ encNat :=
    unary_to_binary.comp (snd _ _)
  have he1 : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ 3 * (q.1.1.edgeList.getD q.2 (0, 0)).1) encQ encNat :=
    binary_mul' (const 3) ((fst encNat encNat).comp he)
  have he2 : ComputableInPolyTime
      (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ 3 * (q.1.1.edgeList.getD q.2 (0, 0)).2) encQ encNat :=
    binary_mul' (const 3) ((snd encNat encNat).comp he)
  have hi1 : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ 3 * q.2 + 1) encQ encNat :=
    binary_add' (binary_mul' (const 3) hi) (const 1)
  have hi2 : ComputableInPolyTime (fun q : (Graph × List (ℕ × ℕ)) × ℕ ↦ 3 * q.2 + 2) encQ encNat :=
    binary_add' (binary_mul' (const 3) hi) (const 2)
  exact ite' hcond ((he1.prod hi1).cons' ((hi2.prod he2).cons' (const [])))
    ((hi1.prod hi2).cons' (const []))

/-! ### Graph isomorphism `(subdivideGraph G).induced ≃g twoSubdivide G.induced` -/

private theorem sub_congr_edge {V : Type*} {H : _root_.SimpleGraph V} {e₁ e₂ : Sym2 V}
    (h : e₁ = e₂) (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet) (u : V)
    (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) :
    PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := H) e₁ he₁ u hu₁ = .sub e₂ he₂ u hu₂ := by
  subst h
  rfl

private theorem mem_subdivideGraph_vertices {G : Graph} {w : ℕ} :
    w ∈ (subdivideGraph G).vertices ↔
      (∃ v ∈ G.vertices, w = 3 * v) ∨
        ∃ i < G.edgeList.length, w = 3 * i + 1 ∨ w = 3 * i + 2 := by
  simp only [subdivideGraph, List.mem_append, List.mem_map, Graph.mem_distinctVertices,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨i, hi, Or.inl rfl⟩
    · exact Or.inr ⟨i, hi, Or.inr rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨i, hi, Or.inl rfl⟩
    · exact Or.inr ⟨i, hi, Or.inr rfl⟩

private theorem mem_subdivideGraph_edges {G : Graph} {p : ℕ × ℕ} :
    p ∈ (subdivideGraph G).edges ↔
      ∃ i < G.edgeList.length,
        let e := G.edgeList.getD i (0, 0)
        p = (3 * e.1, 3 * i + 1) ∨ p = (3 * i + 1, 3 * i + 2) ∨ p = (3 * i + 2, 3 * e.2) := by
  simp only [subdivideGraph, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

private theorem subdivideGraph_div_mem_vertices {G : Graph} {w : ℕ}
    (hw : w ∈ (subdivideGraph G).vertices) (h0 : w % 3 = 0) :
    w / 3 ∈ G.vertices := by
  rcases mem_subdivideGraph_vertices.mp hw with ⟨v, hv, rfl⟩ | ⟨i, _, rfl | rfl⟩
  · simpa using hv
  · omega
  · omega

private theorem subdivideGraph_div_lt_edgeList {G : Graph} {w : ℕ}
    (hw : w ∈ (subdivideGraph G).vertices) (h0 : w % 3 ≠ 0) :
    w / 3 < G.edgeList.length := by
  rcases mem_subdivideGraph_vertices.mp hw with ⟨v, _, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · omega
  · omega
  · omega

private theorem edgeList_getD_adj {G : Graph} {i : ℕ} (hi : i < G.edgeList.length) :
    let e := G.edgeList.getD i (0, 0)
    ∃ (h1 : e.1 ∈ G.vertices) (h2 : e.2 ∈ G.vertices),
      G.induced.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
  obtain ⟨he_mem, hne, h1, h2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
  exact ⟨h1, h2, (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl he_mem⟩⟩

private def subdivideGraphToVert (G : Graph) (w : { w // w ∈ (subdivideGraph G).vertices }) :
    PaperLib.SimpleGraph.TwoSubdivideVert G.induced :=
  if h0 : w.val % 3 = 0 then
    .orig ⟨w.val / 3, subdivideGraph_div_mem_vertices w.2 h0⟩
  else
    let i := w.val / 3
    have hi : i < G.edgeList.length := subdivideGraph_div_lt_edgeList w.2 h0
    let e := G.edgeList.getD i (0, 0)
    let u : { v // v ∈ G.vertices } :=
      ⟨e.1, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
    let v : { v // v ∈ G.vertices } :=
      ⟨e.2, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩
    have hadj : G.induced.Adj u v := by
      obtain ⟨he_mem, hne, _, _⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
      exact (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne, Or.inl he_mem⟩
    if w.val % 3 = 1 then
      .sub s(u, v) hadj u (Sym2.mem_mk_left u v)
    else
      .sub s(u, v) hadj v (Sym2.mem_mk_right u v)

private theorem subdivideGraphToVert_orig (G : Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    subdivideGraphToVert G ⟨3 * v, mem_subdivideGraph_vertices.mpr (Or.inl ⟨v, hv, rfl⟩)⟩ =
      .orig ⟨v, hv⟩ := by
  have hmod : (3 * v) % 3 = 0 := by omega
  have hdiv : (3 * v) / 3 = v := by omega
  unfold subdivideGraphToVert
  rw [dite_eq_left hmod]
  congr 1
  exact Subtype.ext hdiv

private theorem subdivideGraphToVert_sub1 (G : Graph) {i : ℕ} (hi : i < G.edgeList.length) :
    subdivideGraphToVert G
        ⟨3 * i + 1, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩)⟩ =
      let u : { v // v ∈ G.vertices } :=
        ⟨(G.edgeList.getD i (0, 0)).1, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
      let v : { v // v ∈ G.vertices } :=
        ⟨(G.edgeList.getD i (0, 0)).2, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩
      have hadj : G.induced.Adj u v :=
        (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
          ⟨(Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1,
            Or.inl (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).1⟩
      .sub s(u, v) hadj u (Sym2.mem_mk_left u v) := by
  have hmod0 : (3 * i + 1) % 3 ≠ 0 := by omega
  have hmod1 : (3 * i + 1) % 3 = 1 := by omega
  have hdiv : (3 * i + 1) / 3 = i := by omega
  unfold subdivideGraphToVert
  rw [dite_eq_right hmod0]
  dsimp only
  rw [ite_eq_left hmod1]
  have hgoal : ∀ (u₁ v₁ u₂ v₂ : { v // v ∈ G.vertices }) (ha₁ : G.induced.Adj u₁ v₁)
      (ha₂ : G.induced.Adj u₂ v₂), u₁ = u₂ → v₁ = v₂ →
      PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(u₁, v₁) ha₁ u₁
        (Sym2.mem_mk_left u₁ v₁) = .sub s(u₂, v₂) ha₂ u₂ (Sym2.mem_mk_left u₂ v₂) := by
    rintro u₁ v₁ _ _ ha₁ ha₂ rfl rfl
    rfl
  exact hgoal _ _ _ _ _ _ (Subtype.ext (by simp [hdiv])) (Subtype.ext (by simp [hdiv]))

private theorem subdivideGraphToVert_sub2 (G : Graph) {i : ℕ} (hi : i < G.edgeList.length) :
    subdivideGraphToVert G
        ⟨3 * i + 2, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩ =
      let u : { v // v ∈ G.vertices } :=
        ⟨(G.edgeList.getD i (0, 0)).1, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
      let v : { v // v ∈ G.vertices } :=
        ⟨(G.edgeList.getD i (0, 0)).2, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩
      have hadj : G.induced.Adj u v :=
        (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
          ⟨(Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1,
            Or.inl (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).1⟩
      .sub s(u, v) hadj v (Sym2.mem_mk_right u v) := by
  have hmod0 : (3 * i + 2) % 3 ≠ 0 := by omega
  have hmod1 : (3 * i + 2) % 3 ≠ 1 := by omega
  have hdiv : (3 * i + 2) / 3 = i := by omega
  unfold subdivideGraphToVert
  rw [dite_eq_right hmod0]
  dsimp only
  rw [ite_eq_right hmod1]
  have hgoal : ∀ (u₁ v₁ u₂ v₂ : { v // v ∈ G.vertices }) (ha₁ : G.induced.Adj u₁ v₁)
      (ha₂ : G.induced.Adj u₂ v₂), u₁ = u₂ → v₁ = v₂ →
      PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(u₁, v₁) ha₁ v₁
        (Sym2.mem_mk_right u₁ v₁) = .sub s(u₂, v₂) ha₂ v₂ (Sym2.mem_mk_right u₂ v₂) := by
    rintro u₁ v₁ _ _ ha₁ ha₂ rfl rfl
    rfl
  exact hgoal _ _ _ _ _ _ (Subtype.ext (by simp [hdiv])) (Subtype.ext (by simp [hdiv]))

private theorem bijective_subdivideGraphToVert (G : Graph) :
    Function.Bijective (subdivideGraphToVert G) := by
  constructor
  · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    apply Subtype.ext
    dsimp only
    rcases mem_subdivideGraph_vertices.mp hw₁ with ⟨v₁, hv₁, rfl⟩ | ⟨i₁, hi₁, rfl | rfl⟩ <;>
      rcases mem_subdivideGraph_vertices.mp hw₂ with ⟨v₂, hv₂, rfl⟩ | ⟨i₂, hi₂, rfl | rfl⟩
    · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_orig G hv₂] at heq
      injection heq with h
      have hv := congrArg Subtype.val h
      dsimp only at hv
      omega
    · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_sub1 G hi₂] at heq
      nomatch heq
    · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_sub2 G hi₂] at heq
      nomatch heq
    · rw [subdivideGraphToVert_sub1 G hi₁, subdivideGraphToVert_orig G hv₂] at heq
      nomatch heq
    · rw [subdivideGraphToVert_sub1 G hi₁, subdivideGraphToVert_sub1 G hi₂] at heq
      injection heq with hs hu
      have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
          G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
        · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
      omega
    · rw [subdivideGraphToVert_sub1 G hi₁, subdivideGraphToVert_sub2 G hi₂] at heq
      injection heq with hs hu
      have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
          G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
        · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
      subst hii
      have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi₁)).2.1
      exact (hne (congrArg Subtype.val hu)).elim
    · rw [subdivideGraphToVert_sub2 G hi₁, subdivideGraphToVert_orig G hv₂] at heq
      nomatch heq
    · rw [subdivideGraphToVert_sub2 G hi₁, subdivideGraphToVert_sub1 G hi₂] at heq
      injection heq with hs hu
      have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
          G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
        · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
      subst hii
      have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi₁)).2.1
      exact (hne (congrArg Subtype.val hu).symm).elim
    · rw [subdivideGraphToVert_sub2 G hi₁, subdivideGraphToVert_sub2 G hi₂] at heq
      injection heq with hs _
      have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
          G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
        · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
      omega
  · intro z
    cases z with
    | orig u =>
      exact ⟨⟨3 * u.val, mem_subdivideGraph_vertices.mpr (Or.inl ⟨u.val, u.2, rfl⟩)⟩,
        subdivideGraphToVert_orig G u.2⟩
    | sub s hs u hu =>
      induction s using Sym2.ind with
      | _ a b =>
        have hab : G.induced.Adj a b := hs
        obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj hab
        let a' : { v // v ∈ G.vertices } :=
          ⟨(G.edgeList.getD i (0, 0)).1, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
        let b' : { v // v ∈ G.vertices } :=
          ⟨(G.edgeList.getD i (0, 0)).2, (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩
        rcases hget with h_ab | h_ba
        · have ha : a' = a := Subtype.ext (congrArg Prod.fst h_ab)
          have hb : b' = b := Subtype.ext (congrArg Prod.snd h_ab)
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · refine ⟨⟨3 * i + 1, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩)⟩, ?_⟩
            rw [subdivideGraphToVert_sub1 G hi]
            have hgoal : ∀ (x y : { v // v ∈ G.vertices }) (hxy : G.induced.Adj x y),
                x = u → y = b →
                PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(x, y) hxy x
                  (Sym2.mem_mk_left x y) = .sub s(u, b) hs u hu := by
              rintro _ _ hxy rfl rfl
              rfl
            exact hgoal a' b' _ ha hb
          · refine ⟨⟨3 * i + 2, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩, ?_⟩
            rw [subdivideGraphToVert_sub2 G hi]
            have hgoal : ∀ (x y : { v // v ∈ G.vertices }) (hxy : G.induced.Adj x y),
                x = a → y = u →
                PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(x, y) hxy y
                  (Sym2.mem_mk_right x y) = .sub s(a, u) hs u hu := by
              rintro _ _ hxy rfl rfl
              rfl
            exact hgoal a' b' _ ha hb
        · have ha : a' = b := Subtype.ext (congrArg Prod.fst h_ba)
          have hb : b' = a := Subtype.ext (congrArg Prod.snd h_ba)
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · refine ⟨⟨3 * i + 2, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩, ?_⟩
            rw [subdivideGraphToVert_sub2 G hi]
            have hgoal : ∀ (x y : { v // v ∈ G.vertices }) (he : s(x, y) ∈ G.induced.edgeSet),
                x = b → y = u →
                PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(x, y) he y
                  (Sym2.mem_mk_right x y) = .sub s(u, b) hs u hu := by
              rintro x y he rfl rfl
              exact sub_congr_edge Sym2.eq_swap he hs y (Sym2.mem_mk_right x y) hu
            exact hgoal a' b' _ ha hb
          · refine ⟨⟨3 * i + 1, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩)⟩, ?_⟩
            rw [subdivideGraphToVert_sub1 G hi]
            have hgoal : ∀ (x y : { v // v ∈ G.vertices }) (he : s(x, y) ∈ G.induced.edgeSet),
                x = u → y = a →
                PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(x, y) he x
                  (Sym2.mem_mk_left x y) = .sub s(a, u) hs u hu := by
              rintro x y he rfl rfl
              exact sub_congr_edge Sym2.eq_swap he hs x (Sym2.mem_mk_left x y) hu
            exact hgoal a' b' _ ha hb

private theorem sub_adj_sub_elim {V : Type*} {H : _root_.SimpleGraph V}
    {x y : PaperLib.SimpleGraph.TwoSubdivideVert H}
    (h : PaperLib.SimpleGraph.TwoSubdivideAdj H x y)
    {s₁ : Sym2 V} {he₁ : s₁ ∈ H.edgeSet} {u₁ : V} {hu₁ : u₁ ∈ s₁}
    {s₂ : Sym2 V} {he₂ : s₂ ∈ H.edgeSet} {u₂ : V} {hu₂ : u₂ ∈ s₂}
    (hx : x = .sub s₁ he₁ u₁ hu₁) (hy : y = .sub s₂ he₂ u₂ hu₂) :
    s₁ = s₂ ∧ u₁ ≠ u₂ := by
  cases h with
  | orig_sub _ _ _ _ => nomatch hx
  | sub_orig _ _ _ _ => nomatch hy
  | sub_sub _ _ _ _ _ _ hne =>
    injection hx with hs₁ hv₁
    injection hy with hs₂ hv₂
    exact ⟨hs₁.symm.trans hs₂, hv₁ ▸ hv₂ ▸ hne⟩

/-- Canonical graph isomorphism between the encoded 2-subdivision `(subdivideGraph G).induced` and
the mathematical 2-subdivision `PaperLib.SimpleGraph.twoSubdivide G.induced`. -/
noncomputable def subdivideGraphIso (G : Graph) :
    (subdivideGraph G).induced ≃g PaperLib.SimpleGraph.twoSubdivide G.induced :=
  { Equiv.ofBijective (subdivideGraphToVert G) (bijective_subdivideGraphToVert G) with
    map_rel_iff' := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      change (PaperLib.SimpleGraph.twoSubdivide G.induced).Adj
          (subdivideGraphToVert G ⟨w₁, hw₁⟩) (subdivideGraphToVert G ⟨w₂, hw₂⟩) ↔
        (subdivideGraph G).induced.Adj ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      rw [PaperLib.SimpleGraph.twoSubdivide_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
      dsimp only
      constructor
      · intro hadj
        rcases mem_subdivideGraph_vertices.mp hw₁ with ⟨v₁, hv₁, rfl⟩ | ⟨i₁, hi₁, rfl | rfl⟩ <;>
          rcases mem_subdivideGraph_vertices.mp hw₂ with ⟨v₂, hv₂, rfl⟩ | ⟨i₂, hi₂, rfl | rfl⟩
        · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_orig G hv₂] at hadj
          nomatch hadj
        · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_sub1 G hi₂] at hadj
          cases hadj with
          | orig_sub _ _ _ _ =>
            exact ⟨by omega, Or.inl (mem_subdivideGraph_edges.mpr ⟨i₂, hi₂, Or.inl rfl⟩)⟩
        · rw [subdivideGraphToVert_orig G hv₁, subdivideGraphToVert_sub2 G hi₂] at hadj
          cases hadj with
          | orig_sub _ _ _ _ =>
            exact ⟨by omega, Or.inr (mem_subdivideGraph_edges.mpr ⟨i₂, hi₂, Or.inr (Or.inr rfl)⟩)⟩
        · rw [subdivideGraphToVert_sub1 G hi₁, subdivideGraphToVert_orig G hv₂] at hadj
          cases hadj with
          | sub_orig _ _ _ _ =>
            exact ⟨by omega, Or.inr (mem_subdivideGraph_edges.mpr ⟨i₁, hi₁, Or.inl rfl⟩)⟩
        · obtain ⟨hs_eq, hne⟩ := sub_adj_sub_elim hadj
            (subdivideGraphToVert_sub1 G hi₁) (subdivideGraphToVert_sub1 G hi₂)
          have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
              G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
            · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
          have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
          subst hii
          exact (hne rfl).elim
        · obtain ⟨hs_eq, _⟩ := sub_adj_sub_elim hadj
            (subdivideGraphToVert_sub1 G hi₁) (subdivideGraphToVert_sub2 G hi₂)
          have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
              G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
            · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
          have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
          subst hii
          exact ⟨by omega, Or.inl (mem_subdivideGraph_edges.mpr ⟨i₁, hi₁, Or.inr (Or.inl rfl)⟩)⟩
        · rw [subdivideGraphToVert_sub2 G hi₁, subdivideGraphToVert_orig G hv₂] at hadj
          cases hadj with
          | sub_orig _ _ _ _ =>
            exact ⟨by omega, Or.inl (mem_subdivideGraph_edges.mpr ⟨i₁, hi₁, Or.inr (Or.inr rfl)⟩)⟩
        · obtain ⟨hs_eq, _⟩ := sub_adj_sub_elim hadj
            (subdivideGraphToVert_sub2 G hi₁) (subdivideGraphToVert_sub1 G hi₂)
          have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
              G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
            · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
          have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
          subst hii
          exact ⟨by omega, Or.inr (mem_subdivideGraph_edges.mpr ⟨i₁, hi₁, Or.inr (Or.inl rfl)⟩)⟩
        · obtain ⟨hs_eq, hne⟩ := sub_adj_sub_elim hadj
            (subdivideGraphToVert_sub2 G hi₁) (subdivideGraphToVert_sub2 G hi₂)
          have hp : G.edgeList.getD i₁ (0, 0) = G.edgeList.getD i₂ (0, 0) ∨
              G.edgeList.getD i₁ (0, 0) = (G.edgeList.getD i₂ (0, 0)).swap := by
            rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
            · exact Or.inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
          have hii := Graph.eq_of_getD_edgeList hi₁ hi₂ hp
          subst hii
          exact (hne rfl).elim
      · rintro ⟨_, hmem | hmem⟩
        · obtain ⟨i, hi, hcase⟩ := mem_subdivideGraph_edges.mp hmem
          have he1 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1
          have he2 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2
          have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [subdivideGraphToVert_orig G he1, subdivideGraphToVert_sub1 G hi]
            exact .orig_sub _ _ _ _
          · rw [subdivideGraphToVert_sub1 G hi, subdivideGraphToVert_sub2 G hi]
            exact .sub_sub _ _ _ _ _ _ (fun h ↦ hne (congrArg Subtype.val h))
          · rw [subdivideGraphToVert_sub2 G hi, subdivideGraphToVert_orig G he2]
            exact .sub_orig _ _ _ _
        · obtain ⟨i, hi, hcase⟩ := mem_subdivideGraph_edges.mp hmem
          have he1 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1
          have he2 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2
          have hne := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [subdivideGraphToVert_sub1 G hi, subdivideGraphToVert_orig G he1]
            exact .sub_orig _ _ _ _
          · rw [subdivideGraphToVert_sub2 G hi, subdivideGraphToVert_sub1 G hi]
            exact .sub_sub _ _ _ _ _ _ (fun h ↦ hne (congrArg Subtype.val h).symm)
          · rw [subdivideGraphToVert_orig G he2, subdivideGraphToVert_sub2 G hi]
            exact .orig_sub _ _ _ _ }

@[simp]
private theorem subdivideGraphIso_apply (G : Graph) (w : { w // w ∈ (subdivideGraph G).vertices }) :
    subdivideGraphIso G w = subdivideGraphToVert G w :=
  rfl

/-! ### Lifted matching agreement and validity -/

private theorem mem_subdivideMatching {G : Graph} {edges : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ subdivideMatching G edges ↔
      ∃ i < G.edgeList.length,
        let e := G.edgeList.getD i (0, 0)
        ((e ∈ edges ∨ (e.2, e.1) ∈ edges) ∧
          (p = (3 * e.1, 3 * i + 1) ∨ p = (3 * i + 2, 3 * e.2))) ∨
        (¬ (e ∈ edges ∨ (e.2, e.1) ∈ edges) ∧ p = (3 * i + 1, 3 * i + 2)) := by
  simp only [subdivideMatching, List.mem_flatMap, List.mem_range]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  by_cases hm : G.edgeList.getD i (0, 0) ∈ edges ∨
      ((G.edgeList.getD i (0, 0)).2, (G.edgeList.getD i (0, 0)).1) ∈ edges
  · rw [ite_eq_left (decide_eq_true hm)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h ↦ Or.inl ⟨hm, h⟩, fun h ↦ h.elim And.right fun ⟨hn, _⟩ ↦ (hn hm).elim⟩
  · rw [ite_eq_right (by simpa [decide_eq_true_eq] using hm)]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h ↦ Or.inr ⟨hm, h⟩, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ (hm h1).elim) And.right⟩

private theorem subdivideMatching_subset_edges (G : Graph) (edges : List (ℕ × ℕ)) :
    ∀ p ∈ subdivideMatching G edges, p ∈ (subdivideGraph G).edges := by
  intro p hp
  obtain ⟨i, hi, ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩⟩ := mem_subdivideMatching.mp hp
  · exact mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inl rfl⟩
  · exact mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inr (Or.inr rfl)⟩
  · exact mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inr (Or.inl rfl)⟩

private theorem subdivideMatching_valid_endpoints (G : Graph) (edges : List (ℕ × ℕ)) :
    ∀ p ∈ subdivideMatching G edges,
      p.1 ∈ (subdivideGraph G).vertices ∧ p.2 ∈ (subdivideGraph G).vertices ∧
        (subdivideGraph G).toSimpleGraph.Adj p.1 p.2 := by
  intro p hp
  have hmem := subdivideMatching_subset_edges G edges p hp
  obtain ⟨i, hi, hcase⟩ := mem_subdivideGraph_edges.mp hmem
  have he1 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1
  have he2 := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mem_subdivideGraph_vertices.mpr (Or.inl ⟨_, he1, rfl⟩),
      mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩),
      Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hmem⟩⟩
  · exact ⟨mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩),
      mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩),
      Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hmem⟩⟩
  · exact ⟨mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩),
      mem_subdivideGraph_vertices.mpr (Or.inl ⟨_, he2, rfl⟩),
      Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl hmem⟩⟩

private theorem map_matchingSubgraph_subdivideMatching_eq (G : Graph) (edges : List (ℕ × ℕ)) :
    (matchingSubgraph (subdivideGraph G) (subdivideMatching G edges)).map
        (subdivideGraphIso G).toHom =
      PaperLib.SimpleGraph.twoSubdivideLiftMatching (matchingSubgraph G edges) := by
  ext z₁ z₂
  · simp
  · rw [ ← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet]
    suffices ∀ e' : Sym2 (PaperLib.SimpleGraph.TwoSubdivideVert G.induced),
        e' ∈ ((matchingSubgraph (subdivideGraph G) (subdivideMatching G edges)).map
          (subdivideGraphIso G).toHom).edgeSet ↔
        e' ∈ (PaperLib.SimpleGraph.twoSubdivideLiftMatching (matchingSubgraph G edges)).edgeSet from
      this s(z₁, z₂)
    intro e'
    have hmem_map : ∀ {x y : { w // w ∈ (subdivideGraph G).vertices }},
        s(subdivideGraphIso G x, subdivideGraphIso G y) ∈
          ((matchingSubgraph (subdivideGraph G) (subdivideMatching G edges)).map
            (subdivideGraphIso G).toHom).edgeSet ↔
          (matchingSubgraph (subdivideGraph G) (subdivideMatching G edges)).Adj x y := by
      intro x y
      simp only [Subgraph.mem_edgeSet, Subgraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have hax : a = x := (subdivideGraphIso G).injective ha
        have hby : b = y := (subdivideGraphIso G).injective hb
        exact hax ▸ hby ▸ hab
      · intro hxy
        exact ⟨x, y, hxy, rfl, rfl⟩
    by_cases he'_G : e' ∈ (PaperLib.SimpleGraph.twoSubdivide G.induced).edgeSet
    · rw [PaperLib.SimpleGraph.edgeSet_twoSubdivide_eq, Set.mem_union,
        PaperLib.SimpleGraph.mem_midEdgeSet_iff,
        PaperLib.SimpleGraph.mem_endEdgeSet_iff] at he'_G
      rcases he'_G with ⟨u, v, huv, rfl⟩ | ⟨u, v, huv, rfl⟩
      · obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj huv
        let x1 : { w // w ∈ (subdivideGraph G).vertices } :=
          ⟨3 * i + 1, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩)⟩
        let x2 : { w // w ∈ (subdivideGraph G).vertices } :=
          ⟨3 * i + 2, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩
        have hmid_iso : PaperLib.SimpleGraph.midEdge G.induced huv =
            s(subdivideGraphIso G x1, subdivideGraphIso G x2) := by
          dsimp only [subdivideGraphIso_apply, x1, x2]
          rw [subdivideGraphToVert_sub1 G hi, subdivideGraphToVert_sub2 G hi]
          rcases hget with h_uv | h_vu
          · have hu_eq : (⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :
                { w // w ∈ G.vertices }) = u := Subtype.ext (congrArg Prod.fst h_uv)
            have hv_eq : (⟨(G.edgeList.getD i (0, 0)).2,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :
                { w // w ∈ G.vertices }) = v := Subtype.ext (congrArg Prod.snd h_uv)
            have hgoal : ∀ (a b : { w // w ∈ G.vertices }) (hab : G.induced.Adj a b),
                a = u → b = v →
                s(PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(u, v) huv u
                    (Sym2.mem_mk_left u v),
                  .sub s(u, v) huv v (Sym2.mem_mk_right u v)) =
                s(.sub s(a, b) hab a (Sym2.mem_mk_left a b),
                  .sub s(a, b) hab b (Sym2.mem_mk_right a b)) := by
              rintro _ _ _ rfl rfl; rfl
            exact hgoal _ _ _ hu_eq hv_eq
          · have hu_eq : (⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :
                { w // w ∈ G.vertices }) = v := Subtype.ext (congrArg Prod.fst h_vu)
            have hv_eq : (⟨(G.edgeList.getD i (0, 0)).2,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :
                { w // w ∈ G.vertices }) = u := Subtype.ext (congrArg Prod.snd h_vu)
            have hgoal : ∀ (a b : { w // w ∈ G.vertices }) (he : s(a, b) ∈ G.induced.edgeSet),
                a = v → b = u →
                s(PaperLib.SimpleGraph.TwoSubdivideVert.sub (G := G.induced) s(u, v)
                    ((SimpleGraph.mem_edgeSet G.induced).mpr huv) u
                    (Sym2.mem_mk_left u v),
                  .sub s(u, v) ((SimpleGraph.mem_edgeSet G.induced).mpr huv) v
                    (Sym2.mem_mk_right u v)) =
                s(.sub s(a, b) he a (Sym2.mem_mk_left a b),
                  .sub s(a, b) he b (Sym2.mem_mk_right a b)) := by
              rintro a b he rfl rfl
              rw [Sym2.eq_swap,
                sub_congr_edge Sym2.eq_swap ((SimpleGraph.mem_edgeSet G.induced).mpr huv)
                  he b (Sym2.mem_mk_left b a) (Sym2.mem_mk_right a b),
                sub_congr_edge Sym2.eq_swap ((SimpleGraph.mem_edgeSet G.induced).mpr huv)
                  he a (Sym2.mem_mk_right b a) (Sym2.mem_mk_left a b)]
            exact hgoal _ _ _ hu_eq hv_eq
        rw [PaperLib.SimpleGraph.midEdge_mem_twoSubdivideLiftMatching_iff huv, hmid_iso, hmem_map,
          matchingSubgraph_adj, Subgraph.mem_edgeSet, matchingSubgraph_adj]
        have hadj_x : (subdivideGraph G).induced.Adj x1 x2 :=
          (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
            ⟨by dsimp [x1, x2]; omega,
              Or.inl (mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inr (Or.inl rfl)⟩)⟩
        rw [and_iff_right hadj_x, and_iff_right huv, not_or]
        constructor
        · rintro (hm | hm)
          · obtain ⟨j, hj, ⟨_, h1 | h2⟩ | ⟨hnot, h3⟩⟩ := mem_subdivideMatching.mp hm
            · simp only [x1, x2, Prod.mk.injEq] at h1; omega
            · simp only [x1, x2, Prod.mk.injEq] at h2; omega
            · simp only [x1, x2, Prod.mk.injEq] at h3
              have hij : j = i := by omega
              subst hij
              rcases hget with h_uv | h_vu
              · rw [h_uv] at hnot
                exact ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr h2)⟩
              · rw [h_vu] at hnot
                exact ⟨fun h1 ↦ hnot (Or.inr h1), fun h2 ↦ hnot (Or.inl h2)⟩
          · obtain ⟨j, hj, ⟨_, h1 | h2⟩ | ⟨_, h3⟩⟩ := mem_subdivideMatching.mp hm
            · simp only [x1, x2, Prod.mk.injEq] at h1; omega
            · simp only [x1, x2, Prod.mk.injEq] at h2; omega
            · simp only [x1, x2, Prod.mk.injEq] at h3; omega
        · rintro ⟨hn1, hn2⟩
          left
          refine mem_subdivideMatching.mpr ⟨i, hi, Or.inr ⟨?_, rfl⟩⟩
          rcases hget with h_uv | h_vu
          · rw [h_uv]; exact not_or.mpr ⟨hn1, hn2⟩
          · rw [h_vu]; exact not_or.mpr ⟨hn2, hn1⟩
      · obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj huv
        let xu : { w // w ∈ (subdivideGraph G).vertices } :=
          ⟨3 * u.val, mem_subdivideGraph_vertices.mpr (Or.inl ⟨u.val, u.2, rfl⟩)⟩
        rcases hget with h_uv | h_vu
        · let x1 : { w // w ∈ (subdivideGraph G).vertices } :=
            ⟨3 * i + 1, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩)⟩
          have hend_iso : PaperLib.SimpleGraph.endEdge G.induced huv =
              s(subdivideGraphIso G xu, subdivideGraphIso G x1) := by
            dsimp only [subdivideGraphIso_apply, xu, x1]
            rw [subdivideGraphToVert_orig G u.2, subdivideGraphToVert_sub1 G hi]
            have hu_eq : (⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :
                { w // w ∈ G.vertices }) = u := Subtype.ext (congrArg Prod.fst h_uv)
            have hv_eq : (⟨(G.edgeList.getD i (0, 0)).2,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :
                { w // w ∈ G.vertices }) = v := Subtype.ext (congrArg Prod.snd h_uv)
            have hgoal : ∀ (a b : { w // w ∈ G.vertices }) (he : s(a, b) ∈ G.induced.edgeSet),
                a = u → b = v →
                s(PaperLib.SimpleGraph.TwoSubdivideVert.orig (G := G.induced) u,
                  .sub s(u, v) ((SimpleGraph.mem_edgeSet G.induced).mpr huv) u
                    (Sym2.mem_mk_left u v)) =
                s(.orig u, .sub s(a, b) he a (Sym2.mem_mk_left a b)) := by
              rintro a b _ rfl rfl; rfl
            exact hgoal _ _ _ hu_eq hv_eq
          rw [PaperLib.SimpleGraph.endEdge_mem_twoSubdivideLiftMatching_iff huv, hend_iso,
            hmem_map, matchingSubgraph_adj, Subgraph.mem_edgeSet, matchingSubgraph_adj]
          have hadj_x : (subdivideGraph G).induced.Adj xu x1 :=
            (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
              ⟨by dsimp [xu, x1]; omega,
                Or.inl (mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inl (by
                  dsimp [xu, x1]
                  rw [congrArg Prod.fst h_uv])⟩)⟩
          rw [and_iff_right hadj_x, and_iff_right huv]
          constructor
          · rintro (hm | hm)
            · obtain ⟨j, hj, ⟨hmem_e, h1 | h2⟩ | ⟨_, h3⟩⟩ := mem_subdivideMatching.mp hm
              · simp only [xu, x1, Prod.mk.injEq] at h1
                have hij : j = i := by omega
                subst hij
                rwa [h_uv] at hmem_e
              · simp only [xu, x1, Prod.mk.injEq] at h2; omega
              · simp only [xu, x1, Prod.mk.injEq] at h3; omega
            · obtain ⟨j, hj, ⟨_, h1 | h2⟩ | ⟨_, h3⟩⟩ := mem_subdivideMatching.mp hm
              · simp only [xu, x1, Prod.mk.injEq] at h1; omega
              · simp only [xu, x1, Prod.mk.injEq] at h2; omega
              · simp only [xu, x1, Prod.mk.injEq] at h3; omega
          · intro hm
            left
            refine mem_subdivideMatching.mpr ⟨i, hi, Or.inl ⟨?_, Or.inl ?_⟩⟩
            · rwa [h_uv]
            · dsimp [xu, x1]
              rw [congrArg Prod.fst h_uv]
        · let x2 : { w // w ∈ (subdivideGraph G).vertices } :=
            ⟨3 * i + 2, mem_subdivideGraph_vertices.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩)⟩
          have hend_iso : PaperLib.SimpleGraph.endEdge G.induced huv =
              s(subdivideGraphIso G xu, subdivideGraphIso G x2) := by
            dsimp only [subdivideGraphIso_apply, xu, x2]
            rw [subdivideGraphToVert_orig G u.2, subdivideGraphToVert_sub2 G hi]
            have hu_eq : (⟨(G.edgeList.getD i (0, 0)).1,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :
                { w // w ∈ G.vertices }) = v := Subtype.ext (congrArg Prod.fst h_vu)
            have hv_eq : (⟨(G.edgeList.getD i (0, 0)).2,
                (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2⟩ :
                { w // w ∈ G.vertices }) = u := Subtype.ext (congrArg Prod.snd h_vu)
            have hgoal : ∀ (a b : { w // w ∈ G.vertices }) (he : s(a, b) ∈ G.induced.edgeSet),
                a = v → b = u →
                s(PaperLib.SimpleGraph.TwoSubdivideVert.orig (G := G.induced) u,
                  .sub s(u, v) ((SimpleGraph.mem_edgeSet G.induced).mpr huv) u
                    (Sym2.mem_mk_left u v)) =
                s(.orig u, .sub s(a, b) he b (Sym2.mem_mk_right a b)) := by
              rintro a b he rfl rfl
              rw [sub_congr_edge Sym2.eq_swap ((SimpleGraph.mem_edgeSet G.induced).mpr huv)
                he b (Sym2.mem_mk_left b a) (Sym2.mem_mk_right a b)]
            exact hgoal _ _ _ hu_eq hv_eq
          rw [PaperLib.SimpleGraph.endEdge_mem_twoSubdivideLiftMatching_iff huv, hend_iso,
            hmem_map, matchingSubgraph_adj, Subgraph.mem_edgeSet, matchingSubgraph_adj]
          have hadj_x : (subdivideGraph G).induced.Adj xu x2 :=
            (Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr
              ⟨by dsimp [xu, x2]; omega,
                Or.inr (mem_subdivideGraph_edges.mpr ⟨i, hi, Or.inr (Or.inr (by
                  dsimp [xu, x2]
                  rw [congrArg Prod.snd h_vu]))⟩)⟩
          rw [and_iff_right hadj_x, and_iff_right huv]
          constructor
          · rintro (hm | hm)
            · obtain ⟨j, hj, ⟨_, h1 | h2⟩ | ⟨_, h3⟩⟩ := mem_subdivideMatching.mp hm
              · simp only [xu, x2, Prod.mk.injEq] at h1; omega
              · simp only [xu, x2, Prod.mk.injEq] at h2; omega
              · simp only [xu, x2, Prod.mk.injEq] at h3; omega
            · obtain ⟨j, hj, ⟨hmem_e, h1 | h2⟩ | ⟨_, h3⟩⟩ := mem_subdivideMatching.mp hm
              · simp only [xu, x2, Prod.mk.injEq] at h1; omega
              · simp only [xu, x2, Prod.mk.injEq] at h2
                have hij : j = i := by omega
                subst hij
                rw [h_vu] at hmem_e
                exact hmem_e.symm
              · simp only [xu, x2, Prod.mk.injEq] at h3; omega
          · intro hm
            right
            refine mem_subdivideMatching.mpr ⟨i, hi, Or.inl ⟨?_, Or.inr ?_⟩⟩
            · rw [h_vu]; exact hm.symm
            · dsimp [xu, x2]
              rw [congrArg Prod.snd h_vu]
    · exact iff_of_false
        (fun hm ↦ he'_G (Subgraph.edgeSet_subset _ hm))
        (fun hm ↦ he'_G (Subgraph.edgeSet_subset _ hm))

private theorem isValidPerfectMatchingInput_subdivideMatching {G : Graph} {edges : List (ℕ × ℕ)}
    (hval : IsValidPerfectMatchingInput G edges) :
    IsValidPerfectMatchingInput (subdivideGraph G) (subdivideMatching G edges) := by
  rw [isValidPerfectMatchingInput_iff]
  refine ⟨subdivideMatching_valid_endpoints G edges, ?_⟩
  rw [← PaperLib.SimpleGraph.isPerfectMatching_map_iso (subdivideGraphIso G),
    map_matchingSubgraph_subdivideMatching_eq]
  exact PaperLib.SimpleGraph.isPerfectMatching_twoSubdivideLiftMatching hval.isPerfectMatching

private theorem not_isValidPerfectMatchingInput_selfLoop (G : Graph) :
    ¬ IsValidPerfectMatchingInput G [(0, 0)] := by
  rw [isValidPerfectMatchingInput_iff]
  rintro ⟨he, -⟩
  have h00 := (he (0, 0) (by simp)).2.2
  exact h00.ne rfl

/-! ### Polynomial-time reductions (Theorems 1 and 2, plus bounded-degree restrictions) -/

/-- Polynomial-time transformation from `ForcingGPM` to `Anti-ForcingGPM` (`arXiv.tex:292-295`). -/
def reduceFGPMtoAFGPM (x : ForcingGPMInstance) : ForcingGPMInstance :=
  ⟨subdivideGraph x.graph,
    if decideValidPerfectMatching x.graph x.matching then
      subdivideMatching x.graph x.matching
    else
      [(0, 0)],
    x.bound⟩

/-- Polynomial-time transformation from `ForcingPM` to `Anti-ForcingPM` (`arXiv.tex:327-329`). -/
def reduceFPMtoAFPM (x : ForcingPMInstance) : ForcingPMInstance :=
  ⟨subdivideGraph x.graph, x.bound⟩

@[simp]
theorem reduceFGPMtoAFGPM_graph (x : ForcingGPMInstance) :
    (reduceFGPMtoAFGPM x).graph = subdivideGraph x.graph := by
  rfl

@[simp]
theorem reduceFPMtoAFPM_graph (x : ForcingPMInstance) :
    (reduceFPMtoAFPM x).graph = subdivideGraph x.graph := by
  rfl

private theorem bool_ite_eq_ite {α : Type*} (b : Bool) (t e : α)
    (i₁ i₂ : Decidable (b = true)) :
    @ite α (b = true) i₁ t e = @ite α (b = true) i₂ t e := by
  cases b <;> simp

private theorem step_gm :
    ComputableInPolyTime (fun x : ForcingGPMInstance ↦ (x.graph, x.matching))
      encForcingGPMInstance (encPair encGraph Graph.encMatching) :=
  (encForcingGPMInstance_graph_polyTime id').prod (encForcingGPMInstance_matching_polyTime id')

private theorem step_cond :
    ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ decideValidPerfectMatching x.graph x.matching)
      encForcingGPMInstance encBool :=
  computableInPolyTime_decideValidPerfectMatching.comp step_gm

private theorem step_subM :
    ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ subdivideMatching x.graph x.matching)
      encForcingGPMInstance Graph.encMatching :=
  ComputableInPolyTime.comp'
    (f := fun p : Graph × List (ℕ × ℕ) ↦ subdivideMatching p.1 p.2)
    (g := fun x : ForcingGPMInstance ↦ (x.graph, x.matching))
    computableInPolyTime_subdivideMatching step_gm

private theorem step_c0 :
    ComputableInPolyTime (fun _ : ForcingGPMInstance ↦ ([(0, 0)] : List (ℕ × ℕ)))
      encForcingGPMInstance Graph.encMatching :=
  ((const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance) (encOut := encNat) 0).prod
    (const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance) (encOut := encNat) 0)).cons'
    (const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance)
      (encOut := encList (encPair encNat encNat)) [])

private theorem computableInPolyTime_reduceFGPMtoAFGPM_matching :
    ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        if decideValidPerfectMatching x.graph x.matching then
          subdivideMatching x.graph x.matching
        else
          [(0, 0)])
      encForcingGPMInstance Graph.encMatching := by
  refine of_enc_eq (ite' step_cond step_subM step_c0) fun x ↦ congrArg Graph.encMatching ?_
  exact bool_ite_eq_ite (decideValidPerfectMatching x.graph x.matching) _ _ _ _

/-- `reduceFGPMtoAFGPM` is computable in polynomial time. -/
theorem computableInPolyTime_reduceFGPMtoAFGPM :
    ComputableInPolyTime reduceFGPMtoAFGPM encForcingGPMInstance encForcingGPMInstance :=
  encForcingGPMInstance_mk_polyTime
    (computableInPolyTime_subdivideGraph.comp (encForcingGPMInstance_graph_polyTime id'))
    computableInPolyTime_reduceFGPMtoAFGPM_matching
    (encForcingGPMInstance_bound_polyTime id')

/-- `reduceFPMtoAFPM` is computable in polynomial time. -/
theorem computableInPolyTime_reduceFPMtoAFPM :
    ComputableInPolyTime reduceFPMtoAFPM encForcingPMInstance encForcingPMInstance := by
  unfold reduceFPMtoAFPM
  exact encForcingPMInstance_mk_polyTime
    (computableInPolyTime_subdivideGraph.comp (encForcingPMInstance_graph_polyTime id'))
    (encForcingPMInstance_bound_polyTime id')

/-- Correctness of `reduceFGPMtoAFGPM`: `x ∈ ForcingGPM ↔ reduceFGPMtoAFGPM x ∈ AntiForcingGPM`. -/
theorem reduceFGPMtoAFGPM_mem_iff (x : ForcingGPMInstance) :
    x ∈ ForcingGPM ↔ reduceFGPMtoAFGPM x ∈ AntiForcingGPM := by
  unfold reduceFGPMtoAFGPM
  by_cases hdec : decideValidPerfectMatching x.graph x.matching = true
  · rw [ite_eq_left hdec, mem_ForcingGPM_iff, mem_AntiForcingGPM_iff]
    have hval : IsValidPerfectMatchingInput x.graph x.matching :=
      (decideValidPerfectMatching_eq_true_iff x.graph x.matching).mp hdec
    have hval' : IsValidPerfectMatchingInput (subdivideGraph x.graph)
        (subdivideMatching x.graph x.matching) :=
      isValidPerfectMatchingInput_subdivideMatching hval
    rw [and_iff_right hval, and_iff_right hval']
    let iso := subdivideGraphIso x.graph
    rw [PaperLib.SimpleGraph.exists_isForcingSet_ncard_le_iff_exists_isAntiForcingSet_twoSubdivide
      hval.isPerfectMatching x.bound]
    constructor
    · rintro ⟨A, hA, hAk⟩
      have hmap_back :
          ((PaperLib.SimpleGraph.twoSubdivideLiftMatching
              (matchingSubgraph x.graph x.matching)).map iso.symm.toHom) =
            matchingSubgraph (subdivideGraph x.graph) (subdivideMatching x.graph x.matching) := by
        ext u v
        · simp
        · simp only [Subgraph.map_adj]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            change iso.symm a = u at ha
            change iso.symm b = v at hb
            have ha' : a = iso u := by rw [← ha, iso.apply_symm_apply]
            have hb' : b = iso v := by rw [← hb, iso.apply_symm_apply]
            subst ha' hb'
            rw [← map_matchingSubgraph_subdivideMatching_eq] at hab
            simp only [Subgraph.map_adj] at hab
            rcases hab with ⟨u', v', hu'v', hu', hv'⟩
            exact (iso.injective hu') ▸ (iso.injective hv') ▸ hu'v'
          · intro huv
            refine ⟨iso u, iso v, ?_, iso.symm_apply_apply u, iso.symm_apply_apply v⟩
            rw [← map_matchingSubgraph_subdivideMatching_eq]
            simp only [Subgraph.map_adj]
            exact ⟨u, v, huv, rfl, rfl⟩
      refine ⟨Sym2.map iso.symm '' A, ?_, ?_⟩
      · rw [← hmap_back]
        exact (PaperLib.SimpleGraph.isAntiForcingSet_map_iso iso.symm).mpr hA
      · rw [Set.ncard_image_of_injective A (Sym2.map.injective iso.symm.injective)]
        exact hAk
    · rintro ⟨A', hA', hA'k⟩
      refine ⟨Sym2.map iso '' A', ?_, ?_⟩
      · rw [← map_matchingSubgraph_subdivideMatching_eq]
        exact (PaperLib.SimpleGraph.isAntiForcingSet_map_iso iso).mpr hA'
      · rw [Set.ncard_image_of_injective A' (Sym2.map.injective iso.injective)]
        exact hA'k
  · rw [ite_eq_right hdec, mem_ForcingGPM_iff, mem_AntiForcingGPM_iff]
    have hnval : ¬ IsValidPerfectMatchingInput x.graph x.matching :=
      mt (decideValidPerfectMatching_eq_true_iff x.graph x.matching).mpr hdec
    exact iff_of_false (fun h ↦ hnval h.1)
      (fun h ↦ not_isValidPerfectMatchingInput_selfLoop _ h.1)

/-- Correctness of `reduceFPMtoAFPM`: `x ∈ ForcingPM ↔ reduceFPMtoAFPM x ∈ AntiForcingPM`. -/
theorem reduceFPMtoAFPM_mem_iff (x : ForcingPMInstance) :
    x ∈ ForcingPM ↔ reduceFPMtoAFPM x ∈ AntiForcingPM := by
  rw [mem_ForcingPM_iff, mem_AntiForcingPM_iff]
  dsimp only [reduceFPMtoAFPM]
  let iso := subdivideGraphIso x.graph
  constructor
  · rintro ⟨M, F, hF, hFk⟩
    obtain ⟨A, hA, hAk⟩ :=
      (PaperLib.SimpleGraph.exists_isForcingSet_ncard_le_iff_exists_isAntiForcingSet_twoSubdivide
        hF.isPerfectMatching x.bound).mp ⟨F, hF, hFk⟩
    refine ⟨(PaperLib.SimpleGraph.twoSubdivideLiftMatching M).map iso.symm.toHom,
      Sym2.map iso.symm '' A,
      (PaperLib.SimpleGraph.isAntiForcingSet_map_iso iso.symm).mpr hA, ?_⟩
    rw [Set.ncard_image_of_injective A (Sym2.map.injective iso.symm.injective)]
    exact hAk
  · rintro ⟨M', A', hA', hA'k⟩
    have hA'' : IsAntiForcingSet (PaperLib.SimpleGraph.twoSubdivide x.graph.induced)
        (M'.map iso.toHom) (Sym2.map iso '' A') :=
      (PaperLib.SimpleGraph.isAntiForcingSet_map_iso iso).mpr hA'
    have hcard'' : (Sym2.map iso '' A').ncard ≤ x.bound := by
      rw [Set.ncard_image_of_injective A' (Sym2.map.injective iso.injective)]
      exact hA'k
    have hM'' : (M'.map iso.toHom).IsPerfectMatching := hA''.isPerfectMatching
    let M : x.graph.induced.Subgraph :=
      PaperLib.SimpleGraph.twoSubdivideProjMatching (M'.map iso.toHom)
    have hM : M.IsPerfectMatching :=
      PaperLib.SimpleGraph.isPerfectMatching_twoSubdivideProjMatching hM''
    have hlift : PaperLib.SimpleGraph.twoSubdivideLiftMatching M = M'.map iso.toHom :=
      PaperLib.SimpleGraph.twoSubdivideLiftMatching_twoSubdivideProjMatching hM''
    rw [← hlift] at hA''
    obtain ⟨F, hF, hFk⟩ :=
      (PaperLib.SimpleGraph.exists_isForcingSet_ncard_le_iff_exists_isAntiForcingSet_twoSubdivide
        hM x.bound).mpr ⟨Sym2.map iso '' A', hA'', hcard''⟩
    exact ⟨M, F, hF, hFk⟩

/-- **Theorem 1** (`\label{thm:FGPMtoAFGPM_reduction}`, `arXiv.tex:287-289`): there exists a
polynomial-time reduction from `ForcingGPM` to `Anti-ForcingGPM`. -/
theorem thm_FGPMtoAFGPM_reduction :
    PolyTimeReducible encForcingGPMInstance encForcingGPMInstance ForcingGPM AntiForcingGPM :=
  ⟨reduceFGPMtoAFGPM, computableInPolyTime_reduceFGPMtoAFGPM, reduceFGPMtoAFGPM_mem_iff⟩

/-- **Theorem 2** (`\label{thm:FPMtoAFPM_reduction}`, `arXiv.tex:322-324`): there exists a
polynomial-time reduction from `ForcingPM` to `Anti-ForcingPM`. -/
theorem thm_FPMtoAFPM_reduction :
    PolyTimeReducible encForcingPMInstance encForcingPMInstance ForcingPM AntiForcingPM :=
  ⟨reduceFPMtoAFPM, computableInPolyTime_reduceFPMtoAFPM, reduceFPMtoAFPM_mem_iff⟩

/-! ### Bipartiteness and maximum degree of `subdivideGraph G` -/

/-- `(subdivideGraph G).induced` is bipartite if and only if `G.induced` is bipartite. -/
theorem subdivideGraph_isBipartite_iff (G : Graph) :
    (subdivideGraph G).induced.IsBipartite ↔ G.induced.IsBipartite := by
  constructor
  · rintro ⟨C⟩
    exact PaperLib.SimpleGraph.twoSubdivide_isBipartite_iff.mp
      ⟨C.comp (subdivideGraphIso G).symm.toHom⟩
  · rintro hG
    obtain ⟨C⟩ := PaperLib.SimpleGraph.twoSubdivide_isBipartite_iff.mpr hG
    exact ⟨C.comp (subdivideGraphIso G).toHom⟩

/-- Degree of any vertex in `(subdivideGraph G).induced` equals the cardinality of the
corresponding neighbor set in `twoSubdivide G.induced`. -/
private theorem subdivideGraph_degree_eq_natCard (G : Graph)
    (w : { w // w ∈ (subdivideGraph G).vertices }) :
    (subdivideGraph G).induced.degree w =
      Nat.card ((PaperLib.SimpleGraph.twoSubdivide G.induced).neighborSet
        (subdivideGraphIso G w)) := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨subdivideGraphIso G y, (subdivideGraphIso G).map_rel_iff.mpr hy⟩
      invFun := fun ⟨z, hz⟩ ↦
        ⟨(subdivideGraphIso G).symm z, by
          have hz' : (PaperLib.SimpleGraph.twoSubdivide G.induced).Adj
              (subdivideGraphIso G w) z := hz
          rw [← (subdivideGraphIso G).apply_symm_apply z] at hz'
          exact (subdivideGraphIso G).map_rel_iff.mp hz'⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext ((subdivideGraphIso G).symm_apply_apply y)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext ((subdivideGraphIso G).apply_symm_apply z) }

/-- For `k ≥ 2`, `subdivideGraph G` preserves `maxDegree ≤ k`. -/
theorem subdivideGraph_maxDegree_le {G : Graph} {k : ℕ} (hk : 2 ≤ k)
    (hdeg : G.induced.maxDegree ≤ k) :
    (subdivideGraph G).induced.maxDegree ≤ k := by
  apply (subdivideGraph G).induced.maxDegree_le_of_forall_degree_le
  intro w
  rw [subdivideGraph_degree_eq_natCard G w]
  rcases h : subdivideGraphIso G w with u | ⟨s, hs, u, hu⟩
  · rw [PaperLib.SimpleGraph.natCard_neighborSet_twoSubdivide_orig,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    exact (G.induced.degree_le_maxDegree u).trans hdeg
  · rw [PaperLib.SimpleGraph.natCard_neighborSet_twoSubdivide_sub]
    omega

/-- Conversely, every vertex of `G.induced` embeds with equal degree into `subdivideGraph G`, so
`G.induced.maxDegree ≤ (subdivideGraph G).induced.maxDegree`. -/
theorem maxDegree_le_subdivideGraph (G : Graph) :
    G.induced.maxDegree ≤ (subdivideGraph G).induced.maxDegree := by
  apply G.induced.maxDegree_le_of_forall_degree_le
  intro u
  let wu : { w // w ∈ (subdivideGraph G).vertices } :=
    ⟨3 * u.val, mem_subdivideGraph_vertices.mpr (Or.inl ⟨u.val, u.2, rfl⟩)⟩
  have hiso : subdivideGraphIso G wu = .orig u := subdivideGraphToVert_orig G u.2
  have hdeg_eq : (subdivideGraph G).induced.degree wu = G.induced.degree u := by
    rw [subdivideGraph_degree_eq_natCard G wu, hiso,
      PaperLib.SimpleGraph.natCard_neighborSet_twoSubdivide_orig,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rw [← hdeg_eq]
  exact (subdivideGraph G).induced.degree_le_maxDegree wu

/-- For `k ≥ 2`, if `G.induced.maxDegree = k`, then `(subdivideGraph G).induced.maxDegree = k`. -/
theorem subdivideGraph_maxDegree_eq {G : Graph} {k : ℕ} (hk : 2 ≤ k)
    (hdeg : G.induced.maxDegree = k) :
    (subdivideGraph G).induced.maxDegree = k :=
  le_antisymm (subdivideGraph_maxDegree_le hk hdeg.le)
    (hdeg ▸ maxDegree_le_subdivideGraph G)

/-- For `k ≥ 2`, `ForcingGPM` on bipartite graphs of maximum degree at most `k` reduces in
polynomial time to `Anti-ForcingGPM` on bipartite graphs of maximum degree at most `k`. -/
theorem polyTimeReducible_FGPM_AFGPM_bipartiteMaxDeg {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeReducible encForcingGPMInstance encForcingGPMInstance
      (ForcingGPMBipartiteMaxDeg k) (AntiForcingGPMBipartiteMaxDeg k) := by
  refine ⟨reduceFGPMtoAFGPM, computableInPolyTime_reduceFGPMtoAFGPM, fun x ↦ ?_⟩
  rw [mem_ForcingGPMBipartiteMaxDeg_iff, mem_AntiForcingGPMBipartiteMaxDeg_iff,
    reduceFGPMtoAFGPM_graph, subdivideGraph_isBipartite_iff, reduceFGPMtoAFGPM_mem_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, subdivideGraph_maxDegree_le hk h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (maxDegree_le_subdivideGraph x.graph).trans h3⟩⟩

/-- For `k ≥ 2`, `ForcingPM` on bipartite graphs of maximum degree at most `k` reduces in
polynomial time to `Anti-ForcingPM` on bipartite graphs of maximum degree at most `k`. -/
theorem polyTimeReducible_FPM_AFPM_bipartiteMaxDeg {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeReducible encForcingPMInstance encForcingPMInstance
      (ForcingPMBipartiteMaxDeg k) (AntiForcingPMBipartiteMaxDeg k) := by
  refine ⟨reduceFPMtoAFPM, computableInPolyTime_reduceFPMtoAFPM, fun x ↦ ?_⟩
  rw [mem_ForcingPMBipartiteMaxDeg_iff, mem_AntiForcingPMBipartiteMaxDeg_iff,
    reduceFPMtoAFPM_graph, subdivideGraph_isBipartite_iff, reduceFPMtoAFPM_mem_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, subdivideGraph_maxDegree_le hk h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (maxDegree_le_subdivideGraph x.graph).trans h3⟩⟩

end Papers.arxiv_2608_18617
