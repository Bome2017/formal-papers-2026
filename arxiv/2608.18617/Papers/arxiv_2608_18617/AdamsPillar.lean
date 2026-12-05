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
import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
import CslibFrontier.Computability.Complexity.Problems.Graph.DirectedCycle
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Papers.arxiv_2608_18617.NPMembership
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Card

/-!
# External Literature Pillar 1: Adams–Mahdian–Mahmoodian (2004)

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
cited `NP`-completeness theorem of Adams, Mahdian, and Mahmoodian (2004), *On the forced matching
numbers of bipartite graphs*, *Discrete Math.* **281**, 1–12 (`\cite{adams2004forced}`, cited in the
proof of Theorem 3 at `arXiv.tex:370`):

* `Papers.arxiv_2608_18617.ForcingGPMBipartiteMaxDeg_three_npComplete`:
  `ForcingGPM` restricted to bipartite graphs of maximum degree at most `3` is `NP`-complete.

The proof reduces `Cslib.Complexity.FeedbackVertexSet` (`FeedbackVertexSet_npComplete`) to
`ForcingGPMBipartiteMaxDeg 3` in two stages: first expanding each vertex of a directed graph into
a degree-bounded merge-and-split spine (`expandDirGraph`, with in-degree `≤ 2`, out-degree `≤ 2`,
and no self-loops), and then splitting every directed vertex `z` into a matched pair
`(2 * z, 2 * z + 1)` with cross edges `(2 * u + 1, 2 * v)` for directed arcs `(u, v)`.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Stage 1: Degree-2 loopless grid expansion of directed graphs -/

private def gridIn (n i t : ℕ) : ℕ := 2 * (i * n + t)

private def gridOut (n i t : ℕ) : ℕ := 2 * (i * n + t) + 1

private def expandDirGraph (D : Graph) : Graph :=
  let vs := D.distinctVertices
  let n := vs.length
  let nm1 := vs.tail.length
  let inSpine := (List.range n).flatMap fun i ↦
    (List.range nm1).map fun t ↦ (gridIn n i t, gridIn n i (t + 1))
  let midSpine := (List.range n).map fun i ↦ (gridIn n i nm1, gridOut n i 0)
  let outSpine := (List.range n).flatMap fun i ↦
    (List.range nm1).map fun t ↦ (gridOut n i t, gridOut n i (t + 1))
  let crossArcs := (List.range n).flatMap fun j ↦
    (List.range n).flatMap fun i ↦
      if decide ((vs.getD j 0, vs.getD i 0) ∈ D.edges) then
        [(gridOut n j i, gridIn n i j)]
      else
        []
  { vertices := (List.range n).flatMap fun i ↦
      (List.range n).flatMap fun t ↦ [gridIn n i t, gridOut n i t]
    edges := inSpine ++ midSpine ++ outSpine ++ crossArcs }

private theorem computableInPolyTime_expandDirGraph :
    ComputableInPolyTime expandDirGraph encGraph encGraph := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn_u : ComputableInPolyTime (fun D : Graph ↦ D.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hvs
  have hn_b : ComputableInPolyTime (fun D : Graph ↦ D.distinctVertices.length) encGraph encNat :=
    unary_to_binary.comp hn_u
  have hnm1_u : ComputableInPolyTime (fun D : Graph ↦ D.distinctVertices.tail.length)
      encGraph encUnary :=
    (length_list encNat).comp ((listTail encNat).comp hvs)
  have hnm1_b : ComputableInPolyTime (fun D : Graph ↦ D.distinctVertices.tail.length)
      encGraph encNat :=
    unary_to_binary.comp hnm1_u
  have hrn : ComputableInPolyTime (fun D : Graph ↦ List.range D.distinctVertices.length)
      encGraph (encList encUnary) :=
    range.comp hn_u
  have hrnm1 : ComputableInPolyTime (fun D : Graph ↦ List.range D.distinctVertices.tail.length)
      encGraph (encList encUnary) :=
    range.comp hnm1_u
  have hverts : ComputableInPolyTime (fun D : Graph ↦ (expandDirGraph D).vertices)
      encGraph (encList encNat) := by
    dsimp only [expandDirGraph, gridIn, gridOut]
    refine flatMapWithInput hrn ?_
    refine flatMapWithInput (hrn.comp (fst encGraph encUnary)) ?_
    let encQ := encPair (encPair encGraph encUnary) encUnary
    have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
        encQ encNat := hn_b.comp ((fst _ _).comp (fst _ _))
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have ht : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have hbase : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2))
        encQ encNat :=
      binary_mul' (const 2) (binary_add' (binary_mul' hi hn) ht)
    exact hbase.cons' ((binary_add' hbase (const 1)).cons' (const []))
  have hinSpine : ComputableInPolyTime
      (fun D : Graph ↦ (List.range D.distinctVertices.length).flatMap fun i ↦
        (List.range D.distinctVertices.tail.length).map fun t ↦
          (gridIn D.distinctVertices.length i t, gridIn D.distinctVertices.length i (t + 1)))
      encGraph (encList (encPair encNat encNat)) := by
    dsimp only [gridIn]
    refine flatMapWithInput hrn ?_
    refine mapWithInput (hrnm1.comp (fst encGraph encUnary)) ?_
    let encQ := encPair (encPair encGraph encUnary) encUnary
    have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
        encQ encNat := hn_b.comp ((fst _ _).comp (fst _ _))
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have ht : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have ha : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2))
        encQ encNat :=
      binary_mul' (const 2) (binary_add' (binary_mul' hi hn) ht)
    have hb : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + (q.2 + 1)))
        encQ encNat :=
      binary_mul' (const 2) (binary_add' (binary_mul' hi hn) (binary_add' ht (const 1)))
    exact ha.prod hb
  have hmidSpine : ComputableInPolyTime
      (fun D : Graph ↦ (List.range D.distinctVertices.length).map fun i ↦
        (gridIn D.distinctVertices.length i D.distinctVertices.tail.length,
          gridOut D.distinctVertices.length i 0))
      encGraph (encList (encPair encNat encNat)) := by
    dsimp only [gridIn, gridOut]
    refine mapWithInput hrn ?_
    let encP := encPair encGraph encUnary
    have hn : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.length)
        encP encNat := hn_b.comp (fst _ _)
    have hnm1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.tail.length)
        encP encNat := hnm1_b.comp (fst _ _)
    have hi : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    have ha : ComputableInPolyTime
        (fun p : Graph × ℕ ↦ 2 * (p.2 * p.1.distinctVertices.length +
          p.1.distinctVertices.tail.length))
        encP encNat :=
      binary_mul' (const 2) (binary_add' (binary_mul' hi hn) hnm1)
    have hb : ComputableInPolyTime
        (fun p : Graph × ℕ ↦ 2 * (p.2 * p.1.distinctVertices.length + 0) + 1)
        encP encNat :=
      binary_add' (binary_mul' (const 2) (binary_add' (binary_mul' hi hn) (const 0))) (const 1)
    exact ha.prod hb
  have houtSpine : ComputableInPolyTime
      (fun D : Graph ↦ (List.range D.distinctVertices.length).flatMap fun i ↦
        (List.range D.distinctVertices.tail.length).map fun t ↦
          (gridOut D.distinctVertices.length i t, gridOut D.distinctVertices.length i (t + 1)))
      encGraph (encList (encPair encNat encNat)) := by
    dsimp only [gridOut]
    refine flatMapWithInput hrn ?_
    refine mapWithInput (hrnm1.comp (fst encGraph encUnary)) ?_
    let encQ := encPair (encPair encGraph encUnary) encUnary
    have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
        encQ encNat := hn_b.comp ((fst _ _).comp (fst _ _))
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have ht : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have ha : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2) + 1)
        encQ encNat :=
      binary_add' (binary_mul' (const 2) (binary_add' (binary_mul' hi hn) ht)) (const 1)
    have hb : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + (q.2 + 1)) + 1)
        encQ encNat :=
      binary_add'
        (binary_mul' (const 2) (binary_add' (binary_mul' hi hn) (binary_add' ht (const 1))))
        (const 1)
    exact ha.prod hb
  have hcross : ComputableInPolyTime
      (fun D : Graph ↦ (List.range D.distinctVertices.length).flatMap fun j ↦
        (List.range D.distinctVertices.length).flatMap fun i ↦
          if decide ((D.distinctVertices.getD j 0, D.distinctVertices.getD i 0) ∈ D.edges) then
            [(gridOut D.distinctVertices.length j i, gridIn D.distinctVertices.length i j)]
          else [])
      encGraph (encList (encPair encNat encNat)) := by
    dsimp only [gridIn, gridOut]
    refine flatMapWithInput hrn ?_
    refine flatMapWithInput (hrn.comp (fst encGraph encUnary)) ?_
    let encQ := encPair (encPair encGraph encUnary) encUnary
    have hD : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1) encQ encGraph :=
      (fst _ _).comp (fst _ _)
    have hj_u : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
      (snd _ _).comp (fst _ _)
    have hi_u : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encQ encUnary :=
      snd _ _
    have hvj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0) encQ encNat :=
      listGetDWithInput (hvs.comp hD) hj_u 0
    have hvi : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0) encQ encNat :=
      listGetDWithInput (hvs.comp hD) hi_u 0
    have hmem : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦
          decide ((q.1.1.distinctVertices.getD q.1.2 0, q.1.1.distinctVertices.getD q.2 0) ∈
            q.1.1.edges)) encQ encBool :=
      (by fun_prop : ComputableInPolyTime (fun r : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (r.1 ∈ r.2))
        (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp
        ((hvj.prod hvi).prod (encGraph_edges_polyTime hD))
    have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.length)
        encQ encNat := hn_b.comp hD
    have hj : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
      unary_to_binary.comp hj_u
    have hi : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.2) encQ encNat :=
      unary_to_binary.comp hi_u
    have ha : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2) + 1)
        encQ encNat :=
      binary_add' (binary_mul' (const 2) (binary_add' (binary_mul' hj hn) hi)) (const 1)
    have hb : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ 2 * (q.2 * q.1.1.distinctVertices.length + q.1.2))
        encQ encNat :=
      binary_mul' (const 2) (binary_add' (binary_mul' hi hn) hj)
    exact ite' hmem ((ha.prod hb).cons' (const [])) (const [])
  have hedges : ComputableInPolyTime (fun D : Graph ↦ (expandDirGraph D).edges)
      encGraph (encList (encPair encNat encNat)) := by
    let app := listAppend (encPair encNat encNat)
    exact app.comp ((app.comp ((app.comp (hinSpine.prod hmidSpine)).prod houtSpine)).prod hcross)
  exact encGraph_mk_polyTime hverts hedges

/-! ### Structural properties of `expandDirGraph D` -/

private theorem mem_expandDirGraph_vertices {D : Graph} {z : ℕ} :
    z ∈ (expandDirGraph D).vertices ↔
      let n := D.distinctVertices.length
      ∃ i < n, ∃ t < n, z = gridIn n i t ∨ z = gridOut n i t := by
  simp [expandDirGraph]

private theorem expandDirGraph_vertices_iff_lt {D : Graph} {z : ℕ} :
    z ∈ (expandDirGraph D).vertices ↔
      z < 2 * (D.distinctVertices.length * D.distinctVertices.length) := by
  rw [mem_expandDirGraph_vertices]
  dsimp only [gridIn, gridOut]
  constructor
  · rintro ⟨i, hi, t, ht, rfl | rfl⟩
    · have h1 : (i + 1) * D.distinctVertices.length ≤
          D.distinctVertices.length * D.distinctVertices.length :=
        Nat.mul_le_mul_right _ hi
      have hin : i * D.distinctVertices.length + t <
          D.distinctVertices.length * D.distinctVertices.length := by
        calc i * D.distinctVertices.length + t
          _ < i * D.distinctVertices.length + D.distinctVertices.length := by omega
          _ = (i + 1) * D.distinctVertices.length := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ D.distinctVertices.length * D.distinctVertices.length := h1
      omega
    · have h1 : (i + 1) * D.distinctVertices.length ≤
          D.distinctVertices.length * D.distinctVertices.length :=
        Nat.mul_le_mul_right _ hi
      have hin : i * D.distinctVertices.length + t <
          D.distinctVertices.length * D.distinctVertices.length := by
        calc i * D.distinctVertices.length + t
          _ < i * D.distinctVertices.length + D.distinctVertices.length := by omega
          _ = (i + 1) * D.distinctVertices.length := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ D.distinctVertices.length * D.distinctVertices.length := h1
      omega
  · intro hlt
    have hn_pos : 0 < D.distinctVertices.length := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0] at hlt
      omega
    have hq : z / 2 < D.distinctVertices.length * D.distinctVertices.length := by omega
    refine ⟨(z / 2) / D.distinctVertices.length, (Nat.div_lt_iff_lt_mul hn_pos).mpr hq,
      (z / 2) % D.distinctVertices.length, Nat.mod_lt (z / 2) hn_pos, ?_⟩
    have hdiv : ((z / 2) / D.distinctVertices.length) * D.distinctVertices.length +
        (z / 2) % D.distinctVertices.length = z / 2 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (z / 2) D.distinctVertices.length
    rw [hdiv]
    omega

private theorem mem_expandDirGraph_edges {D : Graph} {e : ℕ × ℕ} :
    e ∈ (expandDirGraph D).edges ↔
      let vs := D.distinctVertices
      let n := vs.length
      (∃ i < n, ∃ t < n - 1, e = (gridIn n i t, gridIn n i (t + 1))) ∨
      (∃ i < n, e = (gridIn n i (n - 1), gridOut n i 0)) ∨
      (∃ i < n, ∃ t < n - 1, e = (gridOut n i t, gridOut n i (t + 1))) ∨
      (∃ j < n, ∃ i < n, (vs.getD j 0, vs.getD i 0) ∈ D.edges ∧
        e = (gridOut n j i, gridIn n i j)) := by
  simp only [expandDirGraph, List.length_tail, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map]
  constructor
  · rintro (((h1 | h2) | h3) | ⟨j, hj, i, hi, h4⟩)
    · obtain ⟨i, hi, t, ht, rfl⟩ := h1
      exact Or.inl ⟨i, hi, t, ht, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, t, ht, rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, t, ht, rfl⟩))
    · by_cases hm : (D.distinctVertices.getD j 0, D.distinctVertices.getD i 0) ∈ D.edges
      · rw [ite_eq_left (decide_eq_true hm), List.mem_singleton] at h4
        exact Or.inr (Or.inr (Or.inr ⟨j, hj, i, hi, hm, h4⟩))
      · rw [ite_eq_right (by simpa [decide_eq_true_eq] using hm)] at h4
        nomatch h4
  · rintro (⟨i, hi, t, ht, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, hm, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, t, ht, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, hi, t, ht, rfl⟩)
    · refine Or.inr ⟨j, hj, i, hi, ?_⟩
      rw [ite_eq_left (decide_eq_true hm)]
      exact List.mem_singleton.mpr rfl

private theorem expandDirGraph_edges_valid {D : Graph} {e : ℕ × ℕ}
    (he : e ∈ (expandDirGraph D).edges) :
    e.1 ≠ e.2 ∧ e.1 ∈ (expandDirGraph D).vertices ∧ e.2 ∈ (expandDirGraph D).vertices := by
  let n := D.distinctVertices.length
  rcases mem_expandDirGraph_edges.mp he with
    ⟨i, hi, t, ht, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, _, rfl⟩
  · exact ⟨by dsimp [gridIn]; omega,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, t, by omega, Or.inl rfl⟩,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, t + 1, by omega, Or.inl rfl⟩⟩
  · exact ⟨by dsimp [gridIn, gridOut]; omega,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, n - 1, by omega, Or.inl rfl⟩,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, 0, hi.trans_le' (Nat.zero_le _), Or.inr rfl⟩⟩
  · exact ⟨by dsimp [gridOut]; omega,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, t, by omega, Or.inr rfl⟩,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, t + 1, by omega, Or.inr rfl⟩⟩
  · exact ⟨by dsimp [gridIn, gridOut]; omega,
      mem_expandDirGraph_vertices.mpr ⟨j, hj, i, hi, Or.inr rfl⟩,
      mem_expandDirGraph_vertices.mpr ⟨i, hi, j, hj, Or.inl rfl⟩⟩

private theorem grid_coord_div {n i t : ℕ} (ht : t < n) :
    (i * n + t) / n = i ∧ (i * n + t) % n = t := by
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-! ### `FeedbackVertexSet` invariance under `expandDirGraph` -/

private theorem expandDirGraph_fvs_iff (D : Graph) (k : ℕ) :
    (⟨D, k⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet ↔
      (⟨expandDirGraph D, k⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet := by
  rw [mem_FeedbackVertexSet_iff, mem_FeedbackVertexSet_iff]
  let vs := D.distinctVertices
  let n := vs.length
  by_cases hn : n = 0
  · have hempD : ∀ v, v ∉ D.vertices := by
      intro v hv
      have hmem : v ∈ vs := Graph.mem_distinctVertices.mpr hv
      have hlen : vs = [] := List.eq_nil_of_length_eq_zero hn
      rw [hlen] at hmem
      nomatch hmem
    have hempE : ∀ z, z ∉ (expandDirGraph D).vertices := by
      intro z hz
      rw [expandDirGraph_vertices_iff_lt] at hz
      change z < 2 * (n * n) at hz
      rw [hn] at hz
      omega
    refine ⟨fun _ ↦ ⟨∅, by simp, Nat.zero_le k, Graph.isDirAcyclic_of_rank (f := fun _ ↦ 0)
      fun u _ huv ↦ (hempE u (Graph.dirAdj_deleteVerts.mp huv).1.1).elim⟩,
      fun _ ↦ ⟨∅, by simp, Nat.zero_le k, Graph.isDirAcyclic_of_rank (f := fun _ ↦ 0)
      fun u _ huv ↦ (hempD u (Graph.dirAdj_deleteVerts.mp huv).1.1).elim⟩⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    constructor
    · rintro ⟨R, hRV, hRcard, hacyc⟩
      obtain ⟨rk, hrk_lt, hrk_step⟩ := Graph.exists_rank_of_isDirAcyclic hacyc
      let Z := (D.deleteVerts R).vertices.toFinset.card
      let M := 2 * n + 2
      let Sidx : Finset ℕ := (Finset.range n).filter fun i ↦ vs.getD i 0 ∈ R
      let R' : Finset ℕ := Sidx.image fun i ↦ gridIn n i (n - 1)
      have hR'V : ∀ z ∈ R', z ∈ (expandDirGraph D).vertices := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        have hi_lt : i < D.distinctVertices.length :=
          Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact mem_expandDirGraph_vertices.mpr ⟨i, hi_lt, n - 1, by dsimp [n, vs]; omega, Or.inl rfl⟩
      have hR'card : R'.card ≤ k := by
        have h1 : R'.card ≤ Sidx.card := Finset.card_image_le
        have h2 : Sidx.card ≤ R.card := by
          refine Finset.card_le_card_of_injOn (fun i ↦ vs.getD i 0)
            (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_
          intro i₁ hi₁ i₂ hi₂ heq
          dsimp only at heq
          have hlt₁ : i₁ < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have hlt₂ : i₂ < vs.length := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          rw [List.getD_eq_getElem vs 0 hlt₁, List.getD_eq_getElem vs 0 hlt₂] at heq
          exact (List.Nodup.getElem_inj_iff D.nodup_distinctVertices).mp heq
        exact (h1.trans h2).trans hRcard
      let F : ℕ → ℕ := fun z ↦
        let i := (z / 2) / n
        let t := (z / 2) % n
        if z % 2 = 1 then
          if vs.getD i 0 ∈ R then t else (rk (vs.getD i 0) + 1) * M + n + t
        else
          if vs.getD i 0 ∈ R then (Z + 1) * M + t else (rk (vs.getD i 0) + 1) * M + t
      have hF_in : ∀ i < n, ∀ t < n,
          F (gridIn n i t) =
            if vs.getD i 0 ∈ R then (Z + 1) * M + t else (rk (vs.getD i 0) + 1) * M + t := by
        intro i _ t ht
        have hpar : (gridIn n i t) % 2 = 0 := by dsimp [gridIn]; omega
        have hhalf : (gridIn n i t) / 2 = i * n + t := by dsimp [gridIn]; omega
        obtain ⟨hd, hm⟩ := grid_coord_div ht
        dsimp only [F]
        rw [hhalf, hd, hm, ite_eq_right (by omega : ¬ (gridIn n i t) % 2 = 1)]
      have hF_out : ∀ i < n, ∀ t < n,
          F (gridOut n i t) =
            if vs.getD i 0 ∈ R then t else (rk (vs.getD i 0) + 1) * M + n + t := by
        intro i _ t ht
        have hpar : (gridOut n i t) % 2 = 1 := by dsimp [gridOut]; omega
        have hhalf : (gridOut n i t) / 2 = i * n + t := by dsimp [gridOut]; omega
        obtain ⟨hd, hm⟩ := grid_coord_div ht
        dsimp only [F]
        rw [hhalf, hd, hm, ite_eq_left hpar]
      refine ⟨R', hR'V, hR'card, Graph.isDirAcyclic_of_rank (f := F) fun x y hxy ↦ ?_⟩
      obtain ⟨⟨_, _, he⟩, hxR', hyR'⟩ := Graph.dirAdj_deleteVerts.mp hxy
      rcases mem_expandDirGraph_edges.mp he with
        ⟨i, hi, t, ht, hpair⟩ | ⟨i, hi, hpair⟩ | ⟨i, hi, t, ht, hpair⟩ |
          ⟨j, hj, i, hi, hdedge, hpair⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        change i < n at hi; change t < n - 1 at ht
        rw [hF_in i hi t (by omega), hF_in i hi (t + 1) (by omega)]
        split_ifs <;> omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        change i < n at hi
        have hnotR : vs.getD i 0 ∉ R := by
          intro hinR
          apply hxR'
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hinR⟩, rfl⟩
        rw [hF_in i hi (n - 1) (by omega), hF_out i hi 0 hn_pos,
          ite_eq_right hnotR, ite_eq_right hnotR]
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        change i < n at hi; change t < n - 1 at ht
        rw [hF_out i hi t (by omega), hF_out i hi (t + 1) (by omega)]
        split_ifs <;> omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        change j < n at hj; change i < n at hi
        rw [hF_out j hj i hi, hF_in i hi j hj]
        by_cases hjR : vs.getD j 0 ∈ R
        · rw [ite_eq_left hjR]
          split_ifs
          · have : 1 * M ≤ (Z + 1) * M := Nat.mul_le_mul_right M (by omega)
            dsimp [M] at this ⊢; omega
          · have : 1 * M ≤ (rk (vs.getD i 0) + 1) * M := Nat.mul_le_mul_right M (by omega)
            dsimp [M] at this ⊢; omega
        · rw [ite_eq_right hjR]
          have hvj_mem : vs.getD j 0 ∈ D.vertices :=
            Graph.mem_distinctVertices.mp (List.getD_eq_getElem vs 0 hj ▸ List.getElem_mem hj)
          have hvi_mem : vs.getD i 0 ∈ D.vertices :=
            Graph.mem_distinctVertices.mp (List.getD_eq_getElem vs 0 hi ▸ List.getElem_mem hi)
          by_cases hiR : vs.getD i 0 ∈ R
          · rw [ite_eq_left hiR]
            have hrk_z : rk (vs.getD j 0) < Z :=
              hrk_lt _ (Graph.mem_deleteVerts_vertices.mpr ⟨hvj_mem, hjR⟩)
            have hmul : (rk (vs.getD j 0) + 2) * M ≤ (Z + 1) * M :=
              Nat.mul_le_mul_right M (by omega)
            dsimp [M] at hmul ⊢
            linarith
          · rw [ite_eq_right hiR]
            have hstep : rk (vs.getD j 0) < rk (vs.getD i 0) :=
              hrk_step _ _ (Graph.dirAdj_deleteVerts.mpr
                ⟨⟨hvj_mem, hvi_mem, hdedge⟩, hjR, hiR⟩)
            have hmul : (rk (vs.getD j 0) + 2) * M ≤ (rk (vs.getD i 0) + 1) * M :=
              Nat.mul_le_mul_right M (by omega)
            dsimp [M] at hmul ⊢
            linarith
    · rintro ⟨R', hR'V, hR'card, hacyc'⟩
      obtain ⟨F, _, hF_step⟩ := Graph.exists_rank_of_isDirAcyclic hacyc'
      let R : Finset ℕ := R'.image fun z ↦ vs.getD ((z / 2) / n) 0
      have hRV : ∀ v ∈ R, v ∈ D.vertices := by
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        have hz_lt := expandDirGraph_vertices_iff_lt.mp (hR'V z hz)
        change z < 2 * (n * n) at hz_lt
        have hidx : (z / 2) / n < n := (Nat.div_lt_iff_lt_mul hn_pos).mpr (by omega)
        exact Graph.mem_distinctVertices.mp
          (List.getD_eq_getElem vs 0 hidx ▸ List.getElem_mem hidx)
      have hRcard : R.card ≤ k := Finset.card_image_le.trans hR'card
      have hblock_free : ∀ {i : ℕ}, i < n → vs.getD i 0 ∉ R →
          ∀ t < n, gridIn n i t ∉ R' ∧ gridOut n i t ∉ R' := by
        intro i _ hnotR t ht
        obtain ⟨hd, _⟩ := grid_coord_div ht
        refine ⟨fun hin ↦ hnotR ?_, fun hout ↦ hnotR ?_⟩
        · refine Finset.mem_image.mpr ⟨gridIn n i t, hin, ?_⟩
          have hh : (gridIn n i t) / 2 = i * n + t := by dsimp [gridIn]; omega
          rw [hh, hd]
        · refine Finset.mem_image.mpr ⟨gridOut n i t, hout, ?_⟩
          have hh : (gridOut n i t) / 2 = i * n + t := by dsimp [gridOut]; omega
          rw [hh, hd]
      have hout_mono : ∀ {j : ℕ} (hj : j < n) (hnotR : vs.getD j 0 ∉ R) (t : ℕ),
          t < n → F (gridOut n j 0) ≤ F (gridOut n j t) := by
        intro j hj hnotR t
        induction t with
        | zero => intro _; exact le_rfl
        | succ t ih =>
          intro hts
          have h1 := ih (by omega)
          have he : (gridOut n j t, gridOut n j (t + 1)) ∈ (expandDirGraph D).edges :=
            mem_expandDirGraph_edges.mpr
              (Or.inr (Or.inr (Or.inl ⟨j, hj, t, by dsimp [n, vs] at hts; omega, rfl⟩)))
          have hstep := hF_step _ _ (Graph.dirAdj_deleteVerts.mpr
            ⟨⟨(expandDirGraph_edges_valid he).2.1, (expandDirGraph_edges_valid he).2.2, he⟩,
              (hblock_free hj hnotR t (by omega)).2,
              (hblock_free hj hnotR (t + 1) hts).2⟩)
          exact h1.trans hstep.le
      have hin_mono : ∀ {i : ℕ} (hi : i < n) (hnotR : vs.getD i 0 ∉ R) (d : ℕ) (j : ℕ),
          j + d < n → F (gridIn n i j) ≤ F (gridIn n i (j + d)) := by
        intro i hi hnotR d
        induction d with
        | zero => intro _ _; simp
        | succ d ih =>
          intro j hjd
          have h1 := ih j (by omega)
          have he : (gridIn n i (j + d), gridIn n i (j + d + 1)) ∈ (expandDirGraph D).edges :=
            mem_expandDirGraph_edges.mpr
              (Or.inl ⟨i, hi, j + d, by dsimp [n, vs] at hjd; omega, rfl⟩)
          have hstep := hF_step _ _ (Graph.dirAdj_deleteVerts.mpr
            ⟨⟨(expandDirGraph_edges_valid he).2.1, (expandDirGraph_edges_valid he).2.2, he⟩,
              (hblock_free hi hnotR (j + d) (by omega)).1,
              (hblock_free hi hnotR (j + d + 1) hjd).1⟩)
          exact h1.trans hstep.le
      let rk : ℕ → ℕ := fun w ↦ F (gridIn n (vs.idxOf w) (n - 1))
      refine ⟨R, hRV, hRcard, Graph.isDirAcyclic_of_rank (f := rk) fun u v huv ↦ ?_⟩
      obtain ⟨⟨huV, hvV, hdedge⟩, huR, hvR⟩ := Graph.dirAdj_deleteVerts.mp huv
      have hu_vs : u ∈ vs := Graph.mem_distinctVertices.mpr huV
      have hv_vs : v ∈ vs := Graph.mem_distinctVertices.mpr hvV
      let j := vs.idxOf u
      let i := vs.idxOf v
      have hj : j < n := List.idxOf_lt_length_of_mem hu_vs
      have hi : i < n := List.idxOf_lt_length_of_mem hv_vs
      have hget_j : vs.getD j 0 = u := by
        rw [List.getD_eq_getElem vs 0 hj, List.getElem_idxOf hj]
      have hget_i : vs.getD i 0 = v := by
        rw [List.getD_eq_getElem vs 0 hi, List.getElem_idxOf hi]
      have hjR : vs.getD j 0 ∉ R := hget_j.symm ▸ huR
      have hiR : vs.getD i 0 ∉ R := hget_i.symm ▸ hvR
      have hmid_e : (gridIn n j (n - 1), gridOut n j 0) ∈ (expandDirGraph D).edges :=
        mem_expandDirGraph_edges.mpr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      have hstep1 : F (gridIn n j (n - 1)) < F (gridOut n j 0) :=
        hF_step _ _ (Graph.dirAdj_deleteVerts.mpr
          ⟨⟨(expandDirGraph_edges_valid hmid_e).2.1, (expandDirGraph_edges_valid hmid_e).2.2,
            hmid_e⟩,
            (hblock_free hj hjR (n - 1) (by omega)).1,
            (hblock_free hj hjR 0 hn_pos).2⟩)
      have hstep2 : F (gridOut n j 0) ≤ F (gridOut n j i) := hout_mono hj hjR i hi
      have hcross_e : (gridOut n j i, gridIn n i j) ∈ (expandDirGraph D).edges :=
        mem_expandDirGraph_edges.mpr
          (Or.inr (Or.inr (Or.inr ⟨j, hj, i, hi, by rwa [hget_j, hget_i], rfl⟩)))
      have hstep3 : F (gridOut n j i) < F (gridIn n i j) :=
        hF_step _ _ (Graph.dirAdj_deleteVerts.mpr
          ⟨⟨(expandDirGraph_edges_valid hcross_e).2.1, (expandDirGraph_edges_valid hcross_e).2.2,
            hcross_e⟩,
            (hblock_free hj hjR i hi).2,
            (hblock_free hi hiR j hj).1⟩)
      have hstep4 : F (gridIn n i j) ≤ F (gridIn n i (n - 1)) := by
        have h := hin_mono hi hiR (n - 1 - j) j (by omega)
        have hsub : j + (n - 1 - j) = n - 1 := by omega
        rwa [hsub] at h
      dsimp only [rk]
      exact ((hstep1.trans_le hstep2).trans hstep3).trans_le hstep4

/-! ### Stage 2: Split-bipartite reduction to `ForcingGPMBipartiteMaxDeg 3` -/

private def dirSplitGraph (D' : Graph) : Graph where
  vertices := D'.vertices.flatMap fun z ↦ [2 * z, 2 * z + 1]
  edges :=
    (D'.vertices.map fun z ↦ (2 * z, 2 * z + 1)) ++
      (D'.edges.map fun e ↦ (2 * e.1 + 1, 2 * e.2))

private def dirSplitMatching (D' : Graph) : List (ℕ × ℕ) :=
  D'.vertices.map fun z ↦ (2 * z, 2 * z + 1)

private def fvsToForcingGPM (x : FeedbackVertexSetInstance) : ForcingGPMInstance :=
  let D' := expandDirGraph x.graph
  ⟨dirSplitGraph D', dirSplitMatching D', x.bound⟩

private theorem computableInPolyTime_fvsToForcingGPM :
    ComputableInPolyTime fvsToForcingGPM encFeedbackVertexSet encForcingGPMInstance := by
  have hD' : ComputableInPolyTime (fun x : FeedbackVertexSetInstance ↦ expandDirGraph x.graph)
      encFeedbackVertexSet encGraph :=
    computableInPolyTime_expandDirGraph.comp (encFeedbackVertexSet_graph_polyTime id')
  have hD'v : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ (expandDirGraph x.graph).vertices)
      encFeedbackVertexSet (encList encNat) :=
    encGraph_vertices_polyTime hD'
  have hD'e : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ (expandDirGraph x.graph).edges)
      encFeedbackVertexSet (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime hD'
  have hverts : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ (dirSplitGraph (expandDirGraph x.graph)).vertices)
      encFeedbackVertexSet (encList encNat) := by
    dsimp only [dirSplitGraph]
    refine flatMapWithInput hD'v ?_
    have hz := snd encFeedbackVertexSet encNat
    have h2z := binary_mul' (const 2) hz
    exact h2z.cons' ((binary_add' h2z (const 1)).cons' (const []))
  have hM0_raw : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ dirSplitMatching (expandDirGraph x.graph))
      encFeedbackVertexSet (encList (encPair encNat encNat)) := by
    dsimp only [dirSplitMatching]
    refine mapWithInput hD'v ?_
    have hz := snd encFeedbackVertexSet encNat
    have h2z := binary_mul' (const 2) hz
    exact h2z.prod (binary_add' h2z (const 1))
  have harcs : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦
        (expandDirGraph x.graph).edges.map fun e ↦ (2 * e.1 + 1, 2 * e.2))
      encFeedbackVertexSet (encList (encPair encNat encNat)) := by
    refine mapWithInput hD'e ?_
    have he := snd encFeedbackVertexSet (encPair encNat encNat)
    have ha := binary_add' (binary_mul' (const 2) ((fst encNat encNat).comp he)) (const 1)
    have hb := binary_mul' (const 2) ((snd encNat encNat).comp he)
    exact ha.prod hb
  have hedges : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ (dirSplitGraph (expandDirGraph x.graph)).edges)
      encFeedbackVertexSet (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (hM0_raw.prod harcs)
  have hG : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ dirSplitGraph (expandDirGraph x.graph))
      encFeedbackVertexSet encGraph :=
    encGraph_mk_polyTime hverts hedges
  have hM0 : ComputableInPolyTime
      (fun x : FeedbackVertexSetInstance ↦ dirSplitMatching (expandDirGraph x.graph))
      encFeedbackVertexSet Graph.encMatching := by
    unfold Graph.encMatching
    exact hM0_raw
  unfold fvsToForcingGPM
  exact encForcingGPMInstance_mk_polyTime hG hM0 (encFeedbackVertexSet_bound_polyTime id')

/-! ### Bipartiteness, maximum degree `≤ 3`, and forcing equivalence of `dirSplitGraph` -/

private theorem mem_dirSplitGraph_vertices {D' : Graph} {w : ℕ} :
    w ∈ (dirSplitGraph D').vertices ↔ w / 2 ∈ D'.vertices := by
  simp only [dirSplitGraph, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨z, hz, rfl | rfl⟩
    · simpa using hz
    · have : (2 * z + 1) / 2 = z := by omega
      rwa [this]
  · intro hz
    refine ⟨w / 2, hz, ?_⟩
    omega

private theorem mem_dirSplitGraph_edges {D' : Graph} {p : ℕ × ℕ} :
    p ∈ (dirSplitGraph D').edges ↔
      (∃ z ∈ D'.vertices, p = (2 * z, 2 * z + 1)) ∨
        ∃ e ∈ D'.edges, p = (2 * e.1 + 1, 2 * e.2) := by
  simp only [dirSplitGraph, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

private theorem dirSplitGraph_adj_iff {D' : Graph} {a b : ℕ} :
    (dirSplitGraph D').toSimpleGraph.Adj a b ↔
      (∃ z ∈ D'.vertices, (a = 2 * z ∧ b = 2 * z + 1) ∨ (a = 2 * z + 1 ∧ b = 2 * z)) ∨
        ∃ e ∈ D'.edges,
          (a = 2 * e.1 + 1 ∧ b = 2 * e.2) ∨ (a = 2 * e.2 ∧ b = 2 * e.1 + 1) := by
  rw [Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rcases mem_dirSplitGraph_edges.mp h1 with ⟨z, hz, hp⟩ | ⟨e, he, hp⟩
      · injection hp with ha hb
        exact Or.inl ⟨z, hz, Or.inl ⟨ha, hb⟩⟩
      · injection hp with ha hb
        exact Or.inr ⟨e, he, Or.inl ⟨ha, hb⟩⟩
    · rcases mem_dirSplitGraph_edges.mp h2 with ⟨z, hz, hp⟩ | ⟨e, he, hp⟩
      · injection hp with hb ha
        exact Or.inl ⟨z, hz, Or.inr ⟨ha, hb⟩⟩
      · injection hp with hb ha
        exact Or.inr ⟨e, he, Or.inr ⟨ha, hb⟩⟩
  · rintro (⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨by omega, Or.inl (mem_dirSplitGraph_edges.mpr (Or.inl ⟨z, hz, rfl⟩))⟩
    · exact ⟨by omega, Or.inr (mem_dirSplitGraph_edges.mpr (Or.inl ⟨z, hz, rfl⟩))⟩
    · exact ⟨by omega, Or.inl (mem_dirSplitGraph_edges.mpr (Or.inr ⟨e, he, rfl⟩))⟩
    · exact ⟨by omega, Or.inr (mem_dirSplitGraph_edges.mpr (Or.inr ⟨e, he, rfl⟩))⟩

private theorem dirSplitGraph_isBipartite (D' : Graph) :
    (dirSplitGraph D').induced.IsBipartite := by
  refine ⟨Coloring.mk (fun u ↦ ⟨u.val % 2, Nat.mod_lt u.val (by omega)⟩) ?_⟩
  intro u v huv
  have hadj := dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp huv)
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  rcases hadj with ⟨z, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨e, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;> omega

private theorem dirSplitGraph_expand_maxDegree_le_three (D : Graph) :
    (dirSplitGraph (expandDirGraph D)).induced.maxDegree ≤ 3 := by
  let D' := expandDirGraph D
  let G := dirSplitGraph D'
  let n := D.distinctVertices.length
  apply G.induced.maxDegree_le_of_forall_degree_le
  intro w
  have hwD' : w.val / 2 ∈ D'.vertices := mem_dirSplitGraph_vertices.mp w.2
  let z := w.val / 2
  obtain ⟨iz, hiz, tz, htz, hz_case⟩ := mem_expandDirGraph_vertices.mp hwD'
  have hcard_le_of_subset : ∀ S : Finset ℕ,
      (∀ y : { v // v ∈ G.vertices }, G.induced.Adj w y → y.val ∈ S) →
      G.induced.degree w ≤ S.card := by
    intro S hsub
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun y hy ↦ hsub y ((mem_neighborFinset G.induced w y).mp hy))
      (fun _ _ _ _ h ↦ Subtype.ext h)
  by_cases hw_par : w.val % 2 = 0
  · have hw_eq : w.val = 2 * z := by dsimp [z]; omega
    rcases hz_case with hz_in | hz_out
    · -- `z = gridIn n iz tz`: incoming arcs in `D'` come only from `gridIn n iz (tz - 1)` and
      -- `gridOut n tz iz`.
      let S : Finset ℕ :=
        {2 * z + 1, 2 * gridIn n iz (tz - 1) + 1, 2 * gridOut n tz iz + 1}
      refine (hcard_le_of_subset S fun y hwy ↦ ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp hwy) with
        ⟨z', _, ⟨ha, hb⟩ | ⟨ha, _⟩⟩ | ⟨e, he, ⟨ha, _⟩ | ⟨ha, hb⟩⟩
      · have : z' = z := by dsimp [z] at *; omega
        exact Or.inl (by dsimp [z] at *; omega)
      · omega
      · omega
      · have he2 : e.2 = gridIn n iz tz := by dsimp [n, z] at *; omega
        rcases mem_expandDirGraph_edges.mp he with
          ⟨i, hi, t, ht, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, t, _, rfl⟩ | ⟨j, hj, i, hi, _, rfl⟩
        · dsimp only [n, gridIn] at *
          have hmul : i * D.distinctVertices.length + (t + 1) =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i) (by omega : t + 1 < D.distinctVertices.length)).1.symm.trans
              (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have ht_eq : t + 1 = tz := by subst hi_eq; omega
          exact Or.inr (Or.inl (by subst hi_eq; omega))
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridIn] at *
          have hmul : i * D.distinctVertices.length + j =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i) hj).1.symm.trans (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have hj_eq : j = tz := by subst hi_eq; omega
          exact Or.inr (Or.inr (by subst hi_eq hj_eq; dsimp [gridOut]; exact hb))
    · -- `z = gridOut n iz tz`: at most one incoming arc in `D'`.
      let pred := if tz = 0 then gridIn n iz (n - 1) else gridOut n iz (tz - 1)
      let S : Finset ℕ := {2 * z + 1, 2 * pred + 1}
      refine (hcard_le_of_subset S fun y hwy ↦ ?_).trans
        ((Finset.card_insert_le _ _).trans (by simp))
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp hwy) with
        ⟨z', _, ⟨ha, hb⟩ | ⟨ha, _⟩⟩ | ⟨e, he, ⟨ha, _⟩ | ⟨ha, hb⟩⟩
      · have : z' = z := by dsimp [z] at *; omega
        exact Or.inl (by dsimp [z] at *; omega)
      · omega
      · omega
      · have he2 : e.2 = gridOut n iz tz := by dsimp [n, z] at *; omega
        rcases mem_expandDirGraph_edges.mp he with
          ⟨i, _, t, _, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, t, ht, rfl⟩ | ⟨j, _, i, _, _, rfl⟩
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridOut] at *
          have hmul : i * D.distinctVertices.length =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz := by
            have h0 : i * D.distinctVertices.length + 0 =
                iz * D.distinctVertices.length + tz := by omega
            exact (grid_coord_div (i := i) (Nat.zero_lt_of_lt hi)).1.symm.trans
              (h0 ▸ (grid_coord_div (i := iz) htz).1)
          have htz0 : tz = 0 := by subst hi_eq; omega
          subst hi_eq htz0
          exact Or.inr (by dsimp [pred, n, gridIn]; exact hb)
        · dsimp only [n, gridOut] at *
          have hmul : i * D.distinctVertices.length + (t + 1) =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i) (by omega : t + 1 < D.distinctVertices.length)).1.symm.trans
              (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have ht_eq : t + 1 = tz := by subst hi_eq; omega
          subst hi_eq
          have htz_ne : tz ≠ 0 := by omega
          exact Or.inr (by
            dsimp [pred, n, gridOut]
            rw [ite_eq_right htz_ne]
            omega)
        · dsimp only [n, gridIn, gridOut] at *; omega
  · have hw_eq : w.val = 2 * z + 1 := by dsimp [z]; omega
    rcases hz_case with hz_in | hz_out
    · -- `z = gridIn n iz tz`: at most one outgoing arc in `D'`.
      let succ := if tz + 1 < n then gridIn n iz (tz + 1) else gridOut n iz 0
      let S : Finset ℕ := {2 * z, 2 * succ}
      refine (hcard_le_of_subset S fun y hwy ↦ ?_).trans
        ((Finset.card_insert_le _ _).trans (by simp))
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp hwy) with
        ⟨z', _, ⟨ha, _⟩ | ⟨ha, hb⟩⟩ | ⟨e, he, ⟨ha, hb⟩ | ⟨ha, _⟩⟩
      · omega
      · have : z' = z := by dsimp [z] at *; omega
        exact Or.inl (by dsimp [z] at *; omega)
      · have he1 : e.1 = gridIn n iz tz := by dsimp [n, z] at *; omega
        rcases mem_expandDirGraph_edges.mp he with
          ⟨i, hi, t, ht, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, _, t, _, rfl⟩ | ⟨j, _, i, _, _, rfl⟩
        · dsimp only [n, gridIn] at *
          have hmul : i * D.distinctVertices.length + t =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i) (by omega : t < D.distinctVertices.length)).1.symm.trans
              (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have ht_eq : t = tz := by subst hi_eq; omega
          subst hi_eq ht_eq
          have hlt : t + 1 < D.distinctVertices.length := by omega
          exact Or.inr (by dsimp [succ, n, gridIn]; rw [ite_eq_left hlt]; exact hb)
        · dsimp only [n, gridIn] at *
          have hmul : i * D.distinctVertices.length + (D.distinctVertices.length - 1) =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i)
              (by omega : D.distinctVertices.length - 1 < D.distinctVertices.length)).1.symm.trans
              (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have htz_eq : tz = D.distinctVertices.length - 1 := by subst hi_eq; omega
          subst hi_eq
          have hnlt : ¬ tz + 1 < D.distinctVertices.length := by omega
          exact Or.inr (by dsimp [succ, n, gridOut]; rw [ite_eq_right hnlt]; exact hb)
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridIn, gridOut] at *; omega
      · omega
    · -- `z = gridOut n iz tz`: outgoing arcs in `D'` go only to `gridOut n iz (tz + 1)` and
      -- `gridIn n tz iz`.
      let S : Finset ℕ :=
        {2 * z, 2 * gridOut n iz (tz + 1), 2 * gridIn n tz iz}
      refine (hcard_le_of_subset S fun y hwy ↦ ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp hwy) with
        ⟨z', _, ⟨ha, _⟩ | ⟨ha, hb⟩⟩ | ⟨e, he, ⟨ha, hb⟩ | ⟨ha, _⟩⟩
      · omega
      · have : z' = z := by dsimp [z] at *; omega
        exact Or.inl (by dsimp [z] at *; omega)
      · have he1 : e.1 = gridOut n iz tz := by dsimp [n, z] at *; omega
        rcases mem_expandDirGraph_edges.mp he with
          ⟨i, _, t, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, _, rfl⟩
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridIn, gridOut] at *; omega
        · dsimp only [n, gridOut] at *
          have hmul : i * D.distinctVertices.length + t =
              iz * D.distinctVertices.length + tz := by omega
          have hi_eq : i = iz :=
            (grid_coord_div (i := i) (by omega : t < D.distinctVertices.length)).1.symm.trans
              (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have ht_eq : t = tz := by subst hi_eq; omega
          subst hi_eq ht_eq
          exact Or.inr (Or.inl hb)
        · dsimp only [n, gridOut] at *
          have hmul : j * D.distinctVertices.length + i =
              iz * D.distinctVertices.length + tz := by omega
          have hj_eq : j = iz :=
            (grid_coord_div (i := j) hi).1.symm.trans (hmul ▸ (grid_coord_div (i := iz) htz).1)
          have hi_eq : i = tz := by subst hj_eq; omega
          subst hj_eq hi_eq
          exact Or.inr (Or.inr hb)
      · omega

private theorem matchingSubgraph_dirSplitMatching_adj {D' : Graph}
    {u v : { w // w ∈ (dirSplitGraph D').vertices }} :
    (matchingSubgraph (dirSplitGraph D') (dirSplitMatching D')).Adj u v ↔
      ∃ z ∈ D'.vertices,
        (u.val = 2 * z ∧ v.val = 2 * z + 1) ∨ (u.val = 2 * z + 1 ∧ v.val = 2 * z) := by
  rw [matchingSubgraph_adj]
  constructor
  · rintro ⟨_, hm | hm⟩
    · simp only [dirSplitMatching, List.mem_map] at hm
      obtain ⟨z, hz, hp⟩ := hm
      injection hp with h1 h2
      exact ⟨z, hz, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · simp only [dirSplitMatching, List.mem_map] at hm
      obtain ⟨z, hz, hp⟩ := hm
      injection hp with h1 h2
      exact ⟨z, hz, Or.inr ⟨h2.symm, h1.symm⟩⟩
  · rintro ⟨z, hz, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · refine ⟨Graph.induced_adj.mpr (dirSplitGraph_adj_iff.mpr (Or.inl ⟨z, hz, Or.inl ⟨hu, hv⟩⟩)),
        Or.inl ?_⟩
      simp only [dirSplitMatching, List.mem_map]
      exact ⟨z, hz, Prod.ext hu.symm hv.symm⟩
    · refine ⟨Graph.induced_adj.mpr (dirSplitGraph_adj_iff.mpr (Or.inl ⟨z, hz, Or.inr ⟨hu, hv⟩⟩)),
        Or.inr ?_⟩
      simp only [dirSplitMatching, List.mem_map]
      exact ⟨z, hz, Prod.ext hv.symm hu.symm⟩

private theorem isValidPerfectMatchingInput_dirSplitMatching (D' : Graph) :
    IsValidPerfectMatchingInput (dirSplitGraph D') (dirSplitMatching D') := by
  rw [isValidPerfectMatchingInput_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [dirSplitMatching, List.mem_map] at he
    obtain ⟨z, hz, rfl⟩ := he
    exact ⟨mem_dirSplitGraph_vertices.mpr (by simpa using hz),
      mem_dirSplitGraph_vertices.mpr (by
        dsimp only
        have hdiv : (2 * z + 1) / 2 = z := by omega
        rwa [hdiv]),
      dirSplitGraph_adj_iff.mpr (Or.inl ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro u
    have hz : u.val / 2 ∈ D'.vertices := mem_dirSplitGraph_vertices.mp u.2
    by_cases hpar : u.val % 2 = 0
    · let mate : { w // w ∈ (dirSplitGraph D').vertices } :=
        ⟨2 * (u.val / 2) + 1,
          mem_dirSplitGraph_vertices.mpr (by
            have hdiv : (2 * (u.val / 2) + 1) / 2 = u.val / 2 := by omega
            rwa [hdiv])⟩
      refine ⟨mate, matchingSubgraph_dirSplitMatching_adj.mpr
        ⟨u.val / 2, hz, Or.inl ⟨by omega, rfl⟩⟩, fun y huy ↦ ?_⟩
      obtain ⟨z', _, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := matchingSubgraph_dirSplitMatching_adj.mp huy
      · exact Subtype.ext (by dsimp [mate]; omega)
      · omega
    · let mate : { w // w ∈ (dirSplitGraph D').vertices } :=
        ⟨2 * (u.val / 2), mem_dirSplitGraph_vertices.mpr (by simpa using hz)⟩
      refine ⟨mate, matchingSubgraph_dirSplitMatching_adj.mpr
        ⟨u.val / 2, hz, Or.inr ⟨by omega, rfl⟩⟩, fun y huy ↦ ?_⟩
      obtain ⟨z', _, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := matchingSubgraph_dirSplitMatching_adj.mp huy
      · omega
      · exact Subtype.ext (by dsimp [mate]; omega)

/-! ### Cycle-flip helper on loopless directed graphs -/

private theorem cycle_edges_of_isDirCycle {H : Graph} {c : List ℕ} (hc : H.IsDirCycle c) :
    c ≠ [] ∧ c.Nodup ∧ (∀ z ∈ c, z ∈ H.vertices) ∧
      ∀ (t : ℕ) (_ : t < c.length),
        (c[t], c[(t + 1) % c.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hc.1))) ∈ H.edges := by
  obtain ⟨hne, hnd, hV, hch⟩ := hc
  refine ⟨hne, hnd, hV, ?_⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [Cycle.chain_coe_cons] at hch
  rw [List.isChain_iff_getElem] at hch
  intro t ht
  have hlen : (a :: (l ++ [a])).length = (a :: l).length + 1 := by simp
  have ht' : t + 1 < (a :: (l ++ [a])).length := by omega
  have hstep := hch t ht'
  have hget1 : (a :: (l ++ [a]))[t]'(by omega) = (a :: l)[t]'ht := by
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [List.getElem_cons_succ]
      exact List.getElem_append_left (by simp at ht; omega)
  have hget2 : (a :: (l ++ [a]))[t + 1]'ht' =
      (a :: l)[(t + 1) % (a :: l).length]'(Nat.mod_lt _ (by simp)) := by
    by_cases hlt : t + 1 < (a :: l).length
    · simp only [Nat.mod_eq_of_lt hlt, List.getElem_cons_succ]
      exact List.getElem_append_left (by simp at hlt; omega)
    · have heq_len : t + 1 = (a :: l).length := by omega
      simp only [heq_len, Nat.mod_self]
      have hl : l.length = t := by simp at heq_len; omega
      simp [hl]
  rwa [hget1, hget2] at hstep

private def nextOnCycle (c : List ℕ) (z : ℕ) : ℕ :=
  if h : z ∈ c then
    c[(c.idxOf z + 1) % c.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else
    z

private def prevOnCycle (c : List ℕ) (z : ℕ) : ℕ :=
  if h : z ∈ c then
    c[(c.idxOf z + c.length - 1) % c.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else
    z

private theorem prevOnCycle_nextOnCycle {c : List ℕ} (hnd : c.Nodup) (z : ℕ) :
    prevOnCycle c (nextOnCycle c z) = z := by
  by_cases hz : z ∈ c
  · have hm : 0 < c.length := List.length_pos_of_mem hz
    have ht : c.idxOf z < c.length := List.idxOf_lt_length_of_mem hz
    have hnext_mem : nextOnCycle c z ∈ c := by
      dsimp only [nextOnCycle]
      rw [dite_eq_left hz]
      exact List.getElem_mem _
    dsimp only [prevOnCycle]
    rw [dite_eq_left hnext_mem]
    have hidx : c.idxOf (nextOnCycle c z) = (c.idxOf z + 1) % c.length := by
      dsimp only [nextOnCycle]
      rw [dite_eq_left hz]
      exact List.Nodup.idxOf_getElem hnd _ _
    have hmod : ((c.idxOf z + 1) % c.length + c.length - 1) % c.length = c.idxOf z := by
      by_cases hlast : c.idxOf z + 1 = c.length
      · have h0 : (c.idxOf z + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
        rw [h0]
        have : 0 + c.length - 1 = c.idxOf z := by omega
        rw [this, Nat.mod_eq_of_lt ht]
      · have hlt : c.idxOf z + 1 < c.length := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : c.idxOf z + 1 + c.length - 1 = c.length + c.idxOf z := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
    simp only [hidx, hmod, List.getElem_idxOf]
  · have hnx : nextOnCycle c z = z := by dsimp [nextOnCycle]; rw [dite_eq_right hz]
    rw [hnx]
    dsimp [prevOnCycle]
    rw [dite_eq_right hz]

private theorem nextOnCycle_prevOnCycle {c : List ℕ} (hnd : c.Nodup) (z : ℕ) :
    nextOnCycle c (prevOnCycle c z) = z := by
  by_cases hz : z ∈ c
  · have hm : 0 < c.length := List.length_pos_of_mem hz
    have ht : c.idxOf z < c.length := List.idxOf_lt_length_of_mem hz
    have hprev_mem : prevOnCycle c z ∈ c := by
      dsimp only [prevOnCycle]
      rw [dite_eq_left hz]
      exact List.getElem_mem _
    dsimp only [nextOnCycle]
    rw [dite_eq_left hprev_mem]
    have hidx : c.idxOf (prevOnCycle c z) = (c.idxOf z + c.length - 1) % c.length := by
      dsimp only [prevOnCycle]
      rw [dite_eq_left hz]
      exact List.Nodup.idxOf_getElem hnd _ _
    have hmod : ((c.idxOf z + c.length - 1) % c.length + 1) % c.length = c.idxOf z := by
      by_cases h0 : c.idxOf z = 0
      · rw [h0]
        have hlt : 0 + c.length - 1 < c.length := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : 0 + c.length - 1 + 1 = c.length := by omega
        rw [this, Nat.mod_self]
      · have heq : c.idxOf z + c.length - 1 = c.length + (c.idxOf z - 1) := by omega
        have hlt : c.idxOf z - 1 < c.length := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        have : c.idxOf z - 1 + 1 = c.idxOf z := by omega
        rw [this, Nat.mod_eq_of_lt ht]
    simp only [hidx, hmod, List.getElem_idxOf]
  · have hpv : prevOnCycle c z = z := by dsimp [prevOnCycle]; rw [dite_eq_right hz]
    rw [hpv]
    dsimp [nextOnCycle]
    rw [dite_eq_right hz]

private theorem dirSplitGraph_forcing_iff_fvs {D' : Graph}
    (hvalid : ∀ e ∈ D'.edges, e.1 ≠ e.2 ∧ e.1 ∈ D'.vertices ∧ e.2 ∈ D'.vertices) (k : ℕ) :
    (⟨D', k⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet ↔
      (⟨dirSplitGraph D', dirSplitMatching D', k⟩ : ForcingGPMInstance) ∈ ForcingGPM := by
  let G := dirSplitGraph D'
  let M₀ := matchingSubgraph G (dirSplitMatching D')
  have hM₀_val : IsValidPerfectMatchingInput G (dirSplitMatching D') :=
    isValidPerfectMatchingInput_dirSplitMatching D'
  have hM₀ : M₀.IsPerfectMatching := hM₀_val.isPerfectMatching
  rw [mem_FeedbackVertexSet_iff, mem_ForcingGPM_iff, and_iff_right hM₀_val]
  have hleft_mem : ∀ {z : ℕ}, z ∈ D'.vertices → 2 * z ∈ G.vertices := fun hz ↦
    mem_dirSplitGraph_vertices.mpr (by simpa using hz)
  have hright_mem : ∀ {z : ℕ}, z ∈ D'.vertices → 2 * z + 1 ∈ G.vertices := fun {z} hz ↦
    mem_dirSplitGraph_vertices.mpr (by
      have h : (2 * z + 1) / 2 = z := by omega
      rwa [h])
  constructor
  · rintro ⟨R, hRV, hRcard, hacyc⟩
    obtain ⟨rk, _, hrk_step⟩ := Graph.exists_rank_of_isDirAcyclic hacyc
    let edgeOf : { z // z ∈ R } → Sym2 { w // w ∈ G.vertices } := fun z ↦
      s(⟨2 * z.val, hleft_mem (hRV z.val z.2)⟩, ⟨2 * z.val + 1, hright_mem (hRV z.val z.2)⟩)
    let F : Set (Sym2 { w // w ∈ G.vertices }) := Set.range edgeOf
    have hF_sub : F ⊆ M₀.edgeSet := by
      rintro _ ⟨⟨z, hz⟩, rfl⟩
      exact matchingSubgraph_dirSplitMatching_adj.mpr ⟨z, hRV z hz, Or.inl ⟨rfl, rfl⟩⟩
    have hF_card : F.ncard ≤ k := by
      have himg : edgeOf '' Set.univ = F := Set.image_univ
      have hle : F.ncard ≤ R.card := by
        rw [← himg]
        exact (Set.ncard_image_le Set.finite_univ).trans (by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe])
      exact hle.trans hRcard
    refine ⟨F, (PaperLib.SimpleGraph.isForcingSet_iff).mpr ⟨hM₀, hF_sub, fun M' hM' hFM' ↦ ?_⟩,
      hF_card⟩
    by_contra hne
    have hex_unmatched : ∃ z : ℕ, ∃ hz : z ∈ D'.vertices,
        ¬ M'.Adj ⟨2 * z, hleft_mem hz⟩ ⟨2 * z + 1, hright_mem hz⟩ := by
      by_contra hall
      push Not at hall
      apply hne
      refine (PaperLib.SimpleGraph.eq_of_isPerfectMatching_of_edgeSet_subset hM₀ hM' ?_).symm
      intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        obtain ⟨z, hz, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := matchingSubgraph_dirSplitMatching_adj.mp hs
        · have hu' : u = ⟨2 * z, hleft_mem hz⟩ := Subtype.ext hu
          have hv' : v = ⟨2 * z + 1, hright_mem hz⟩ := Subtype.ext hv
          exact hu' ▸ hv' ▸ hall z hz
        · have hu' : u = ⟨2 * z + 1, hright_mem hz⟩ := Subtype.ext hu
          have hv' : v = ⟨2 * z, hleft_mem hz⟩ := Subtype.ext hv
          exact hu' ▸ hv' ▸ M'.adj_symm (hall z hz)
    classical
    let S : Finset ℕ := D'.vertices.toFinset.filter fun z ↦
      ∃ hz : z ∈ D'.vertices, ¬ M'.Adj ⟨2 * z, hleft_mem hz⟩ ⟨2 * z + 1, hright_mem hz⟩
    have hSne : S.Nonempty := by
      obtain ⟨z, hz, hnM⟩ := hex_unmatched
      exact ⟨z, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, hz, hnM⟩⟩
    obtain ⟨z, hzS, hz_max⟩ := S.exists_max_image rk hSne
    obtain ⟨_, hzV, hnM_z⟩ := Finset.mem_filter.mp hzS
    have hz_notR : z ∉ R := by
      intro hzR
      have hmemF : edgeOf ⟨z, hzR⟩ ∈ F := ⟨⟨z, hzR⟩, rfl⟩
      exact hnM_z (hFM' hmemF)
    obtain ⟨y, hzy, -⟩ := Subgraph.isPerfectMatching_iff.mp hM' ⟨2 * z + 1, hright_mem hzV⟩
    rcases dirSplitGraph_adj_iff.mp (Graph.induced_adj.mp (M'.adj_sub hzy)) with
      ⟨z', _, ⟨ha, _⟩ | ⟨ha, hb⟩⟩ | ⟨e, he, ⟨ha, hb⟩ | ⟨ha, _⟩⟩
    · dsimp only at ha; omega
    · dsimp only at ha hb
      have hzz' : z' = z := by omega
      subst hzz'
      have hy_eq : y = ⟨2 * z', hleft_mem hzV⟩ := Subtype.ext hb
      exact hnM_z (M'.adj_symm (hy_eq ▸ hzy))
    · dsimp only at ha hb
      have he1 : e.1 = z := by omega
      obtain ⟨hne_e, _, he2V⟩ := hvalid e he
      let w := e.2
      have hzw_ne : z ≠ w := he1 ▸ hne_e
      have hy_eq : y = ⟨2 * w, hleft_mem he2V⟩ := Subtype.ext hb
      have hM'_zw : M'.Adj ⟨2 * w, hleft_mem he2V⟩ ⟨2 * z + 1, hright_mem hzV⟩ :=
        M'.adj_symm (hy_eq ▸ hzy)
      have hnM_w : ¬ M'.Adj ⟨2 * w, hleft_mem he2V⟩ ⟨2 * w + 1, hright_mem he2V⟩ := by
        intro hw_self
        obtain ⟨_, -, huniq_w⟩ := Subgraph.isPerfectMatching_iff.mp hM' ⟨2 * w, hleft_mem he2V⟩
        have heq_r := (huniq_w _ hM'_zw).trans (huniq_w _ hw_self).symm
        have hval := congrArg Subtype.val heq_r
        dsimp only at hval
        omega
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he2V, he2V, hnM_w⟩
      have hw_notR : w ∉ R := by
        intro hwR
        exact hnM_w (hFM' ⟨⟨w, hwR⟩, rfl⟩)
      have hdir : (D'.deleteVerts R).DirAdj z w :=
        Graph.dirAdj_deleteVerts.mpr ⟨⟨hzV, he2V, by dsimp [w]; rwa [← he1]⟩, hz_notR, hw_notR⟩
      have hlt : rk z < rk w := hrk_step z w hdir
      have hle : rk w ≤ rk z := hz_max w hwS
      omega
    · dsimp only at ha; omega
  · rintro ⟨F, hF, hFk⟩
    classical
    let R : Finset ℕ := D'.vertices.toFinset.filter fun z ↦
      ∃ hz : z ∈ D'.vertices,
        s((⟨2 * z, hleft_mem hz⟩ : { w // w ∈ G.vertices }), ⟨2 * z + 1, hright_mem hz⟩) ∈ F
    have hRV : ∀ z ∈ R, z ∈ D'.vertices :=
      fun z hz ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have hRcard : R.card ≤ k := by
      let toF : { z // z ∈ R } → F := fun ⟨z, hz⟩ ↦
        ⟨s(⟨2 * z, hleft_mem (hRV z hz)⟩, ⟨2 * z + 1, hright_mem (hRV z hz)⟩), by
          obtain ⟨_, hzV, hs⟩ := Finset.mem_filter.mp hz
          exact hs⟩
      have hinj : Function.Injective toF := by
        rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
        apply Subtype.ext
        dsimp only
        have hs := congrArg Subtype.val heq
        dsimp only [toF] at hs
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv : 2 * z₁ = 2 * z₂ := congrArg Subtype.val h1; omega
        · have hv : 2 * z₁ = 2 * z₂ + 1 := congrArg Subtype.val h1; omega
      have : Finite F := Set.toFinite F
      have hle := Nat.card_le_card_of_injective toF hinj
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hle
      exact hle.trans hFk
    refine ⟨R, hRV, hRcard, ?_⟩
    by_contra hnacyc
    simp only [Graph.IsDirAcyclic, not_forall, not_not] at hnacyc
    obtain ⟨c, hc⟩ := hnacyc
    obtain ⟨hne_c, hnd_c, hVc, hstep_c⟩ := cycle_edges_of_isDirCycle hc
    have hc_mem_D' : ∀ z ∈ c, z ∈ D'.vertices ∧ z ∉ R :=
      fun z hz ↦ Graph.mem_deleteVerts_vertices.mp (hVc z hz)
    have hnext_edge : ∀ {z : ℕ}, z ∈ c → (z, nextOnCycle c z) ∈ D'.edges := by
      intro z hz
      have ht : c.idxOf z < c.length := List.idxOf_lt_length_of_mem hz
      have he := hstep_c (c.idxOf z) ht
      simp only [List.getElem_idxOf, Graph.deleteVerts_edges] at he
      dsimp only [nextOnCycle]
      rwa [dite_eq_left hz]
    have hadj_alt : ∀ u v : { w // w ∈ G.vertices },
        ((u.val % 2 = 1 ∧ v.val = 2 * nextOnCycle c (u.val / 2)) ∨
          (v.val % 2 = 1 ∧ u.val = 2 * nextOnCycle c (v.val / 2))) →
        G.induced.Adj u v := by
      intro u v hor
      rw [Graph.induced_adj, dirSplitGraph_adj_iff]
      rcases hor with ⟨hupar, hv_eq⟩ | ⟨hvpar, hu_eq⟩
      · let z := u.val / 2
        have hzV : z ∈ D'.vertices := mem_dirSplitGraph_vertices.mp u.2
        have hu_eq : u.val = 2 * z + 1 := by dsimp [z]; omega
        by_cases hzc : z ∈ c
        · exact Or.inr ⟨(z, nextOnCycle c z), hnext_edge hzc, Or.inl ⟨hu_eq, hv_eq⟩⟩
        · have hnx : nextOnCycle c z = z := by dsimp [nextOnCycle]; rw [dite_eq_right hzc]
          exact Or.inl ⟨z, hzV, Or.inr ⟨hu_eq, hv_eq.trans (congrArg (2 * ·) hnx)⟩⟩
      · let z := v.val / 2
        have hzV : z ∈ D'.vertices := mem_dirSplitGraph_vertices.mp v.2
        have hv_eq : v.val = 2 * z + 1 := by dsimp [z]; omega
        by_cases hzc : z ∈ c
        · exact Or.inr ⟨(z, nextOnCycle c z), hnext_edge hzc, Or.inr ⟨hu_eq, hv_eq⟩⟩
        · have hnx : nextOnCycle c z = z := by dsimp [nextOnCycle]; rw [dite_eq_right hzc]
          exact Or.inl ⟨z, hzV, Or.inl ⟨hu_eq.trans (congrArg (2 * ·) hnx), hv_eq⟩⟩
    let M' : G.induced.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦
          (u.val % 2 = 1 ∧ v.val = 2 * nextOnCycle c (u.val / 2)) ∨
            (v.val % 2 = 1 ∧ u.val = 2 * nextOnCycle c (v.val / 2))
        adj_sub := fun {u v} h ↦ hadj_alt u v h
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    have hM'_pm : M'.IsPerfectMatching := by
      rw [Subgraph.isPerfectMatching_iff]
      intro u
      have hzV : u.val / 2 ∈ D'.vertices := mem_dirSplitGraph_vertices.mp u.2
      by_cases hpar : u.val % 2 = 1
      · have hnxV : nextOnCycle c (u.val / 2) ∈ D'.vertices := by
          by_cases hzc : u.val / 2 ∈ c
          · exact (hvalid _ (hnext_edge hzc)).2.2
          · have hnx : nextOnCycle c (u.val / 2) = u.val / 2 := by
              dsimp [nextOnCycle]; rw [dite_eq_right hzc]
            rwa [hnx]
        let mate : { w // w ∈ G.vertices } := ⟨2 * nextOnCycle c (u.val / 2), hleft_mem hnxV⟩
        refine ⟨mate, Or.inl ⟨hpar, rfl⟩, fun y huy ↦ ?_⟩
        rcases huy with ⟨_, hy⟩ | ⟨hypar, hu_eq⟩
        · exact Subtype.ext hy
        · omega
      · have hu_eq : u.val = 2 * (u.val / 2) := by omega
        have hpvV : prevOnCycle c (u.val / 2) ∈ D'.vertices := by
          by_cases hzc : u.val / 2 ∈ c
          · have hpv_mem : prevOnCycle c (u.val / 2) ∈ c := by
              dsimp [prevOnCycle]; rw [dite_eq_left hzc]; exact List.getElem_mem _
            exact (hc_mem_D' _ hpv_mem).1
          · have hpv : prevOnCycle c (u.val / 2) = u.val / 2 := by
              dsimp [prevOnCycle]; rw [dite_eq_right hzc]
            rwa [hpv]
        let mate : { w // w ∈ G.vertices } := ⟨2 * prevOnCycle c (u.val / 2) + 1, hright_mem hpvV⟩
        have hmate_div : mate.val / 2 = prevOnCycle c (u.val / 2) := by dsimp [mate]; omega
        have hmate_par : mate.val % 2 = 1 := by dsimp [mate]; omega
        refine ⟨mate, Or.inr ⟨hmate_par, ?_⟩, fun y huy ↦ ?_⟩
        · rw [hmate_div, nextOnCycle_prevOnCycle hnd_c]
          exact hu_eq
        · rcases huy with ⟨hupar, _⟩ | ⟨hypar, hu_nx⟩
          · exact (hpar hupar).elim
          · apply Subtype.ext
            have hdiv : u.val / 2 = nextOnCycle c (y.val / 2) := by omega
            have hy_div : y.val / 2 = prevOnCycle c (u.val / 2) := by
              rw [hdiv, prevOnCycle_nextOnCycle hnd_c]
            dsimp [mate]
            omega
    have hFM' : F ⊆ M'.edgeSet := by
      intro s hs
      have hsM₀ := hF.subset_edgeSet hs
      induction s using Sym2.ind with
      | _ u v =>
        obtain ⟨z, hzV, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := matchingSubgraph_dirSplitMatching_adj.mp hsM₀
        · have hu' : u = ⟨2 * z, hleft_mem hzV⟩ := Subtype.ext hu
          have hv' : v = ⟨2 * z + 1, hright_mem hzV⟩ := Subtype.ext hv
          subst hu' hv'
          have hzR : z ∈ R := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzV, hzV, hs⟩
          have hzc : z ∉ c := fun h ↦ (hc_mem_D' z h).2 hzR
          have hnx : nextOnCycle c z = z := by dsimp [nextOnCycle]; rw [dite_eq_right hzc]
          exact Or.inr ⟨by dsimp; omega, by
            have : (2 * z + 1) / 2 = z := by omega
            dsimp; rw [this, hnx]⟩
        · have hu' : u = ⟨2 * z + 1, hright_mem hzV⟩ := Subtype.ext hu
          have hv' : v = ⟨2 * z, hleft_mem hzV⟩ := Subtype.ext hv
          subst hu' hv'
          rw [Sym2.eq_swap] at hs
          have hzR : z ∈ R := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzV, hzV, hs⟩
          have hzc : z ∉ c := fun h ↦ (hc_mem_D' z h).2 hzR
          have hnx : nextOnCycle c z = z := by dsimp [nextOnCycle]; rw [dite_eq_right hzc]
          exact Or.inl ⟨by dsimp; omega, by
            have : (2 * z + 1) / 2 = z := by omega
            dsimp; rw [this, hnx]⟩
    have heqM := hF.eq_of_subset hM'_pm hFM'
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil c hne_c
    have haV : a ∈ D'.vertices := (hc_mem_D' a ha).1
    have hM₀_a : M₀.Adj ⟨2 * a + 1, hright_mem haV⟩ ⟨2 * a, hleft_mem haV⟩ :=
      matchingSubgraph_dirSplitMatching_adj.mpr ⟨a, haV, Or.inr ⟨rfl, rfl⟩⟩
    have hM'_a : M'.Adj ⟨2 * a + 1, hright_mem haV⟩ ⟨2 * a, hleft_mem haV⟩ := heqM ▸ hM₀_a
    rcases hM'_a with ⟨_, hnx_eq⟩ | ⟨hpar_even, _⟩
    · dsimp only at hnx_eq
      have hdiv : (2 * a + 1) / 2 = a := by omega
      rw [hdiv] at hnx_eq
      have ha_nx : nextOnCycle c a = a := by omega
      have hne_loop := (hvalid _ (hnext_edge ha)).1
      exact hne_loop ha_nx.symm
    · dsimp only at hpar_even; omega

/-! ### `NP`-completeness of `ForcingGPMBipartiteMaxDeg 3` (Adams–Mahdian–Mahmoodian 2004) -/

private theorem polyTimeReducible_FeedbackVertexSet_ForcingGPMBipartiteMaxDeg_three :
    PolyTimeReducible encFeedbackVertexSet encForcingGPMInstance
      FeedbackVertexSet (ForcingGPMBipartiteMaxDeg 3) := by
  refine ⟨fvsToForcingGPM, computableInPolyTime_fvsToForcingGPM, fun x ↦ ?_⟩
  obtain ⟨D, k⟩ := x
  rw [expandDirGraph_fvs_iff D k]
  unfold fvsToForcingGPM
  rw [mem_ForcingGPMBipartiteMaxDeg_iff,
    and_iff_left (dirSplitGraph_expand_maxDegree_le_three D),
    and_iff_left (dirSplitGraph_isBipartite (expandDirGraph D)),
    dirSplitGraph_forcing_iff_fvs (fun _ he ↦ expandDirGraph_edges_valid he) k]

/-- `ForcingGPM` on bipartite graphs of maximum degree at most `3` is `NP`-hard. -/
theorem ForcingGPMBipartiteMaxDeg_three_npHard :
    NPHard encForcingGPMInstance (ForcingGPMBipartiteMaxDeg 3) :=
  FeedbackVertexSet_npHard.trans
    polyTimeReducible_FeedbackVertexSet_ForcingGPMBipartiteMaxDeg_three

/-- **Adams–Mahdian–Mahmoodian (2004)** (`\cite{adams2004forced}`, `arXiv.tex:370`): `ForcingGPM`
on bipartite graphs of maximum degree at most `3` is `NP`-complete. -/
theorem ForcingGPMBipartiteMaxDeg_three_npComplete :
    NPComplete encForcingGPMInstance (ForcingGPMBipartiteMaxDeg 3) :=
  ⟨ForcingGPMBipartiteMaxDeg_mem_NP 3, ForcingGPMBipartiteMaxDeg_three_npHard⟩

end Papers.arxiv_2608_18617
