module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2602_14915.CubicGadget
public import Papers.arxiv_2602_14915.FourLin
public import Papers.arxiv_2602_14915.Ising
import Papers.arxiv_2602_14915.Amplifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete amplifier tables and the `4-LIN → Cubic MaxCut` reduction

Defines `CleanEdgeList`, concrete bipartite `(2, 3)`-amplifier tables (`AmpSpec`, `exists_ampSpec`,
`AmpTable`), and the executable polynomial-time reduction `fourLinToCubic` used in
`CubicReduction.lean` and `CubicMaxCut.lean` to prove Lemma 1 (`lem:BK`).
-/

public section

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

namespace Papers.arxiv_2602_14915

theorem card_induced_eq_length {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    Fintype.card {v // v ∈ G.vertices} = G.vertices.length := by
  classical
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card := by
    rw [Fintype.card_of_subtype G.vertices.toFinset (fun x => List.mem_toFinset)]
  rw [hcard, List.toFinset_card_of_nodup hnd]

/-! ### General simple-graph-from-edge-list helpers -/

section EdgeListGraph

/-- A clean undirected edge list on a duplicate-free vertex list: every edge connects two distinct
declared vertices, no edge appears twice, and no reversed edge appears. -/
structure CleanEdgeList (G : Cslib.Complexity.Graph) : Prop where
  verts_nodup : G.vertices.Nodup
  edges_nodup : G.edges.Nodup
  endpoints_mem : ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices
  irrefl : ∀ e ∈ G.edges, e.1 ≠ e.2
  no_rev : ∀ e ∈ G.edges, (e.2, e.1) ∉ G.edges

theorem list_nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j h
  have h2 : (l.zipIdx[i.val]'i.isLt).2 = (l.zipIdx[j.val]'j.isLt).2 := congrArg Prod.snd h
  simp only [List.getElem_zipIdx] at h2
  exact Fin.ext (by omega)

theorem list_mem_zipIdx {α : Type*} {l : List α} {p : α × ℕ} (hp : p ∈ l.zipIdx) :
    ∃ h : p.2 < l.length, l[p.2]'h = p.1 := by
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hp
  simp only [zero_add, Nat.sub_zero] at hlt hget
  exact ⟨hlt, hget.symm⟩

theorem list_zipIdx_eq_of_snd_eq {α : Type*} {l : List α} {p1 p2 : α × ℕ}
    (hp1 : p1 ∈ l.zipIdx) (hp2 : p2 ∈ l.zipIdx) (h : p1.2 = p2.2) : p1 = p2 := by
  rcases p1 with ⟨a1, i1⟩
  rcases p2 with ⟨a2, i2⟩
  dsimp only at h
  subst h
  obtain ⟨_, _, hg1⟩ := List.mem_zipIdx hp1
  obtain ⟨_, _, hg2⟩ := List.mem_zipIdx hp2
  exact Prod.ext (hg1.trans hg2.symm) rfl

theorem CleanEdgeList.degree_eq_countP {G : Cslib.Complexity.Graph}
    (hc : CleanEdgeList G) [DecidableRel G.induced.Adj] (u : {v // v ∈ G.vertices}) :
    G.induced.degree u = G.edges.countP (fun e => e.1 == u.1 || e.2 == u.1) := by
  classical
  -- Biject the incident edges in `G.edges` with `G.induced.neighborFinset u`.
  let inc := G.edges.filter fun e => e.1 == u.1 || e.2 == u.1
  have hinc_nd : inc.Nodup := hc.edges_nodup.filter _
  rw [List.countP_eq_length_filter]
  change G.induced.degree u = inc.length
  rw [SimpleGraph.degree, ← List.toFinset_card_of_nodup hinc_nd]
  let other : ℕ × ℕ → ℕ := fun e => if e.1 = u.1 then e.2 else e.1
  refine Finset.card_bij (fun w _ => ?_) ?_ ?_ ?_
  · exact if h : (u.1, w.1) ∈ G.edges then (u.1, w.1) else (w.1, u.1)
  · intro w hw
    have hadj : G.induced.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    have hadj' := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
    rw [List.mem_toFinset, List.mem_filter]
    by_cases h1 : (u.1, w.1) ∈ G.edges
    · simp only [h1, ↓reduceDIte, beq_self_eq_true, Bool.true_or, and_self]
    · simp only [h1, ↓reduceDIte, beq_self_eq_true, Bool.or_true, and_true]
      exact hadj'.2.resolve_left h1
  · intro w1 hw1 w2 hw2 heq
    have ha1' : G.induced.Adj u w1 := (SimpleGraph.mem_neighborFinset _ _ _).1 hw1
    have ha2' : G.induced.Adj u w2 := (SimpleGraph.mem_neighborFinset _ _ _).1 hw2
    have ha1 := Cslib.Complexity.Graph.toSimpleGraph_adj.1 ha1'
    have ha2 := Cslib.Complexity.Graph.toSimpleGraph_adj.1 ha2'
    by_cases h1 : (u.1, w1.1) ∈ G.edges <;> by_cases h2 : (u.1, w2.1) ∈ G.edges
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact Subtype.ext heq.2
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact absurd heq.1 ha2.1
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact absurd heq.1.symm ha1.1
    · simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact Subtype.ext heq.1
  · intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    obtain ⟨heG, hinc⟩ := he
    simp only [Bool.or_eq_true, beq_iff_eq] at hinc
    rcases hinc with h1 | h2
    · have hmem2 : e.2 ∈ G.vertices := (hc.endpoints_mem e heG).2
      have hne : u.1 ≠ e.2 := by rw [← h1]; exact hc.irrefl e heG
      have hpair : (u.1, e.2) ∈ G.edges := by rwa [← h1]
      refine ⟨⟨e.2, hmem2⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ?_, ?_⟩
      · exact Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl hpair⟩
      · simp only [hpair, ↓reduceDIte]; ext <;> [exact h1.symm; rfl]
    · have hmem1 : e.1 ∈ G.vertices := (hc.endpoints_mem e heG).1
      have hne : u.1 ≠ e.1 := by rw [← h2]; exact (hc.irrefl e heG).symm
      have hpair : (e.1, u.1) ∈ G.edges := by rwa [← h2]
      have hnot : (u.1, e.1) ∉ G.edges := by
        intro hrev; exact hc.no_rev (e.1, u.1) hpair hrev
      refine ⟨⟨e.1, hmem1⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ?_, ?_⟩
      · exact Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inr hpair⟩
      · simp only [hnot, ↓reduceDIte]; ext <;> [rfl; exact h2.symm]

theorem CleanEdgeList.cutSize_eq_countP {G : Cslib.Complexity.Graph}
    (hc : CleanEdgeList G) (σ : ℕ → Bool) :
    cutSize G.induced (fun u => σ u.1) = G.edges.countP (fun e => σ e.1 != σ e.2) := by
  classical
  let cutL := G.edges.filter fun e => σ e.1 != σ e.2
  have hnd : cutL.Nodup := hc.edges_nodup.filter _
  rw [List.countP_eq_length_filter]
  change cutSize G.induced (fun u => σ u.1) = cutL.length
  rw [← List.toFinset_card_of_nodup hnd, cutSize_eq, cutEdges_eq]
  symm
  refine Finset.card_bij
    (fun e he =>
      let heG := (List.mem_filter.1 (List.mem_toFinset.1 he)).1
      s(⟨e.1, (hc.endpoints_mem e heG).1⟩, ⟨e.2, (hc.endpoints_mem e heG).2⟩)) ?_ ?_ ?_
  · intro e he
    have hf := List.mem_filter.1 (List.mem_toFinset.1 he)
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, ?_⟩
    · exact Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hc.irrefl e hf.1, Or.inl hf.1⟩
    · simpa [bne_iff_ne] using hf.2
  · intro e1 he1 e2 he2 heq
    have hf1 := List.mem_filter.1 (List.mem_toFinset.1 he1)
    have hf2 := List.mem_filter.1 (List.mem_toFinset.1 he2)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have hrev : (e1.2, e1.1) ∈ G.edges := by
        have hv1 : e1.1 = e2.2 := congrArg Subtype.val h1
        have hv2 : e1.2 = e2.1 := congrArg Subtype.val h2
        rw [hv2, hv1]; exact hf2.1
      exact absurd hrev (hc.no_rev e1 hf1.1)
  · intro s hs
    refine Sym2.ind (fun u v => ?_) s hs
    intro h
    obtain ⟨hE, hne⟩ := Finset.mem_filter.1 h
    have hadj := Cslib.Complexity.Graph.toSimpleGraph_adj.1 (SimpleGraph.mem_edgeFinset.1 hE)
    have hdiff : (σ u.1 != σ v.1) = true := by simpa [bne_iff_ne] using hne
    rcases hadj.2 with h1 | h2
    · refine ⟨(u.1, v.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨h1, hdiff⟩), ?_⟩
      simp
    · have hdiff' : (σ v.1 != σ u.1) = true := by simpa [bne_iff_ne, ne_comm] using hne
      refine ⟨(v.1, u.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨h2, hdiff'⟩), ?_⟩
      simp [Sym2.eq_swap]

end EdgeListGraph

/-! ### Concrete bipartite `(2, 3)`-amplifier table -/

section AmplifierTable

/-- A concrete bipartite `(2, 3)`-amplifier on vertices `0 .. nVerts - 1` with contacts
`0 .. k - 1`,
`12 * k` edges, proper 2-coloring `col` (`false` on contacts), and exact cut upper bound. -/
structure AmpSpec (k : ℕ) where
  /-- Total number of vertices `0 .. nVerts - 1` of the amplifier graph. -/
  nVerts : ℕ
  k_le : k ≤ nVerts
  nVerts_le : nVerts ≤ 9 * k
  /-- Ordered duplicate-free list of undirected edges `(u, v)` with `u < v < nVerts`. -/
  edges : List (ℕ × ℕ)
  edges_ordered : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < nVerts
  edges_nodup : edges.Nodup
  edges_len : edges.length = 12 * k
  deg_contact : ∀ u < k, edges.countP (fun e => e.1 == u || e.2 == u) = 2
  deg_internal : ∀ u, k ≤ u → u < nVerts → edges.countP (fun e => e.1 == u || e.2 == u) = 3
  /-- Proper 2-coloring of the amplifier assigning `false` to every contact vertex `u < k`. -/
  col : ℕ → Bool
  col_proper : ∀ e ∈ edges, col e.1 ≠ col e.2
  col_contact : ∀ u < k, col u = false
  cut_ub : ∀ σ : ℕ → Bool,
    edges.countP (fun e => σ e.1 != σ e.2) +
      min ((List.range k).countP (fun c => σ c == true))
          ((List.range k).countP (fun c => σ c == false)) ≤ 12 * k

theorem AmpSpec.cut_const_color {k : ℕ} (A : AmpSpec k) (x : Bool) :
    A.edges.countP (fun e => (xor x (A.col e.1)) != (xor x (A.col e.2))) = 12 * k := by
  rw [← A.edges_len, List.countP_eq_length]
  intro e he
  have hne := A.col_proper e he
  cases x <;> cases h1 : A.col e.1 <;> cases h2 : A.col e.2 <;> simp_all

theorem exists_ampSpec :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → 3 ∣ k → Nonempty (AmpSpec k) := by
  classical
  obtain ⟨k₀, hk₀, hamp⟩ := exists_bipartite_amplifier
  refine ⟨k₀, hk₀, fun k hk h3 => ?_⟩
  obtain ⟨n, G, _, C, hCcard, hdegC, hdegNC, ⟨colG, hcolG_prop, hcolG_C⟩, hEcard, hexp⟩ :=
    hamp k hk h3
  have hk_le_n : k ≤ n := by
    rw [← hCcard]; exact (Finset.card_le_univ C).trans (by simp)
  -- Handshaking: `2 * 12 * k = ∑ deg = 2 * k + 3 * (n - k)`, so `3 * n = 25 * k ≤ 27 * k`.
  have hn_le : n ≤ 9 * k := by
    have hhs := G.sum_degrees_eq_twice_card_edges
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v => v ∈ C)] at hhs
    have hsum1 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ C), G.degree v = 2 * k := by
      have hf : Finset.univ.filter (fun v : Fin n => v ∈ C) = C := by ext v; simp
      rw [hf, Finset.sum_congr rfl fun v hv => hdegC v hv, Finset.sum_const, smul_eq_mul, hCcard]
      ring
    have hsum2 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ C), G.degree v = 3 * (n - k) := by
      have hcard2 : (Finset.univ.filter (fun v : Fin n => v ∉ C)).card = n - k := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun v : Fin n => v ∈ C)
        have hf : Finset.univ.filter (fun v : Fin n => v ∈ C) = C := by ext v; simp
        rw [hf, hCcard, Finset.card_univ, Fintype.card_fin] at htot
        omega
      rw [Finset.sum_congr rfl fun v hv => hdegNC v (Finset.mem_filter.1 hv).2,
        Finset.sum_const, smul_eq_mul, hcard2]
      ring
    rw [hsum1, hsum2, hEcard] at hhs
    omega
  -- Build a bijection `π : Fin n ≃ Fin n` sending `{u | u.val < k}` onto `C`.
  have hCc_card : Cᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hCcard]
  let eC : Fin k ≃ {v : Fin n // v ∈ C} := (Fintype.equivFinOfCardEq (by simp [hCcard])).symm
  let eCc : Fin (n - k) ≃ {v : Fin n // v ∈ Cᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCc_card])).symm
  let πFun : Fin n → Fin n := fun u =>
    if h : u.val < k then (eC ⟨u.val, h⟩).1 else (eCc ⟨u.val - k, by omega⟩).1
  have hπ_inj : Function.Injective πFun := by
    intro u1 u2 heq
    dsimp only [πFun] at heq
    by_cases h1 : u1.val < k <;> by_cases h2 : u2.val < k
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub := eC.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hsub)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm1 := (eC ⟨u1.val, h1⟩).2
      have hm2 := (eCc ⟨u2.val - k, by omega⟩).2
      rw [heq] at hm1
      exact absurd hm1 (Finset.mem_compl.1 hm2)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm1 := (eCc ⟨u1.val - k, by omega⟩).2
      have hm2 := (eC ⟨u2.val, h2⟩).2
      rw [← heq] at hm2
      exact absurd hm2 (Finset.mem_compl.1 hm1)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub := eCc.injective (Subtype.ext heq)
      have hv : u1.val - k = u2.val - k := congrArg (Fin.val : Fin (n - k) → ℕ) hsub
      exact Fin.ext (by omega)
  let π : Fin n ≃ Fin n := Equiv.ofBijective πFun ((Finite.injective_iff_bijective).1 hπ_inj)
  have hπ_memC : ∀ u : Fin n, π u ∈ C ↔ u.val < k := by
    intro u
    change πFun u ∈ C ↔ u.val < k
    dsimp only [πFun]
    split_ifs with hu
    · exact ⟨fun _ => hu, fun _ => (eC ⟨u.val, hu⟩).2⟩
    · exact ⟨fun h => absurd h (Finset.mem_compl.1 (eCc ⟨u.val - k, by omega⟩).2),
        fun h => absurd h hu⟩
  -- Enumerate all ordered edges `(u, v)` (`u < v < n`) of the relabeled graph.
  let edges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun u =>
      (List.range n).filterMap fun v =>
        if hu : u < n then
          if hv : v < n then
            if u < v ∧ G.Adj (π ⟨u, hu⟩) (π ⟨v, hv⟩) then some (u, v) else none
          else none
        else none
  have hmem_edges : ∀ e : ℕ × ℕ, e ∈ edges ↔
      ∃ hu : e.1 < n, ∃ hv : e.2 < n, e.1 < e.2 ∧ G.Adj (π ⟨e.1, hu⟩) (π ⟨e.2, hv⟩) := by
    intro ⟨u, v⟩
    simp only [edges, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨u', hu', v', hv', hsome⟩
      simp only [hu', hv', ↓reduceDIte] at hsome
      split_ifs at hsome with hcond
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨hu', hv', hcond.1, hcond.2⟩
    · rintro ⟨hu, hv, huv, hadj⟩
      refine ⟨u, hu, v, hv, ?_⟩
      simp only [hu, hv, ↓reduceDIte, huv, hadj, and_self, ↓reduceIte]
  have hedges_ord : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n := by
    intro e he; rcases (hmem_edges e).1 he with ⟨_, hv, huv, _⟩; exact ⟨huv, hv⟩
  have hedges_nd : edges.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun u _ => ?_, ?_⟩
    · refine List.Nodup.filterMap ?_ (List.nodup_range)
      intro v1 v2 e h1 h2
      simp only [Option.mem_def] at h1 h2
      split_ifs at h1
      split_ifs at h2
      simp only [Option.some.injEq] at h1 h2
      exact congrArg Prod.snd (h1.trans h2.symm)
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro u1 u2 _ _ hne e he1 he2
      simp only [List.mem_filterMap] at he1 he2
      rcases he1 with ⟨v1, _, h1⟩; rcases he2 with ⟨v2, _, h2⟩
      split_ifs at h1
      split_ifs at h2
      simp only [Option.some.injEq] at h1 h2
      exact hne (congrArg Prod.fst (h1.trans h2.symm))
  -- Relate `edges` to `G.edgeFinset`, degrees, and cuts.
  let mapEdge : ℕ × ℕ → Sym2 (Fin n) := fun e =>
    if h : e.1 < n ∧ e.2 < n then s(π ⟨e.1, h.1⟩, π ⟨e.2, h.2⟩)
    else s(π ⟨0, by omega⟩, π ⟨0, by omega⟩)
  have hedges_len : edges.length = 12 * k := by
    rw [← hEcard, ← List.toFinset_card_of_nodup hedges_nd]
    refine Finset.card_bij (fun e _ => mapEdge e) ?_ ?_ ?_
    · intro e he
      rcases (hmem_edges e).1 (List.mem_toFinset.1 he) with ⟨hu, hv, _, hadj⟩
      simp only [mapEdge, hu, hv, and_self, ↓reduceDIte, SimpleGraph.mem_edgeFinset]
      exact hadj
    · intro e1 he1 e2 he2 heq
      rcases (hmem_edges e1).1 (List.mem_toFinset.1 he1) with ⟨hu1, hv1, hlt1, _⟩
      rcases (hmem_edges e2).1 (List.mem_toFinset.1 he2) with ⟨hu2, hv2, hlt2, _⟩
      simp only [mapEdge, hu1, hv1, hu2, hv2, and_self, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Fin.val (π.injective h1)) (congrArg Fin.val (π.injective h2))
      · have a1 := congrArg Fin.val (π.injective h1)
        have a2 := congrArg Fin.val (π.injective h2)
        dsimp at a1 a2; omega
    · intro s hs
      refine Sym2.ind (fun a b => ?_) s hs
      intro hab
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.1 hab
      have hne : π.symm a ≠ π.symm b := fun h => hadj.ne (π.symm.injective h)
      have hval_ne : (π.symm a).val ≠ (π.symm b).val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨((π.symm a).val, (π.symm b).val), List.mem_toFinset.2 ((hmem_edges _).2
          ⟨(π.symm a).isLt, (π.symm b).isLt, hlt, by simpa using hadj⟩), ?_⟩
        simp only [mapEdge, Fin.is_lt, and_self, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
      · refine ⟨((π.symm b).val, (π.symm a).val), List.mem_toFinset.2 ((hmem_edges _).2
          ⟨(π.symm b).isLt, (π.symm a).isLt, hgt, by simpa using hadj.symm⟩), ?_⟩
        simp only [mapEdge, Fin.is_lt, and_self, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        exact Sym2.eq_swap
  have hdeg_eq : ∀ u (hu : u < n),
      edges.countP (fun e => e.1 == u || e.2 == u) = G.degree (π ⟨u, hu⟩) := by
    intro u hu
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hedges_nd.filter _),
      SimpleGraph.degree]
    refine Finset.card_bij
      (fun e he =>
        let ho := (hedges_ord e (List.mem_filter.1 (List.mem_toFinset.1 he)).1)
        if e.1 = u then π ⟨e.2, ho.2⟩ else π ⟨e.1, by omega⟩) ?_ ?_ ?_
    · intro e he
      have hf := List.mem_filter.1 (List.mem_toFinset.1 he)
      rcases (hmem_edges e).1 hf.1 with ⟨hu1, hv1, hlt, hadj⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rw [SimpleGraph.mem_neighborFinset]
      split_ifs with h1
      · subst h1; exact hadj
      · have h2 : e.2 = u := hf.2.resolve_left h1
        subst h2; exact hadj.symm
    · intro e1 he1 e2 he2 heq
      have hf1 := List.mem_filter.1 (List.mem_toFinset.1 he1)
      have hf2 := List.mem_filter.1 (List.mem_toFinset.1 he2)
      have ho1 := hedges_ord e1 hf1.1
      have ho2 := hedges_ord e2 hf2.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hf1 hf2
      by_cases h1 : e1.1 = u <;> by_cases h2 : e2.1 = u <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · have := congrArg Fin.val (π.injective heq); dsimp at this; exact Prod.ext (by omega) this
      · have := congrArg Fin.val (π.injective heq); dsimp at this
        have := hf2.2.resolve_left h2; omega
      · have := congrArg Fin.val (π.injective heq); dsimp at this
        have := hf1.2.resolve_left h1; omega
      · have := congrArg Fin.val (π.injective heq); dsimp at this
        have a1 := hf1.2.resolve_left h1; have a2 := hf2.2.resolve_left h2
        exact Prod.ext this (by omega)
    · intro w hw
      have hadj : G.Adj (π ⟨u, hu⟩) w := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      set v := (π.symm w).val
      have hv : v < n := (π.symm w).isLt
      have huv : u ≠ v := by
        intro h; exact hadj.ne (by rw [← π.apply_symm_apply w]; exact congrArg π (Fin.ext h))
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), List.mem_toFinset.2 (List.mem_filter.2
          ⟨(hmem_edges _).2 ⟨hu, hv, hlt, by simpa [v] using hadj⟩, by simp⟩), ?_⟩
        simp [v]
      · refine ⟨(v, u), List.mem_toFinset.2 (List.mem_filter.2
          ⟨(hmem_edges _).2 ⟨hv, hu, hgt, by simpa [v] using hadj.symm⟩, by simp⟩), ?_⟩
        simp [v, huv.symm]
  have hcut_eq : ∀ σ : ℕ → Bool,
      edges.countP (fun e => σ e.1 != σ e.2) = cutSize G (fun w => σ (π.symm w).val) := by
    intro σ
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hedges_nd.filter _),
      cutSize_eq, cutEdges_eq]
    refine Finset.card_bij (fun e _ => mapEdge e) ?_ ?_ ?_
    · intro e he
      have hf := List.mem_filter.1 (List.mem_toFinset.1 he)
      rcases (hmem_edges e).1 hf.1 with ⟨hu, hv, _, hadj⟩
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · simp only [mapEdge, hu, hv, and_self, ↓reduceDIte, SimpleGraph.mem_edgeFinset]; exact hadj
      · simp only [mapEdge, hu, hv, and_self, ↓reduceDIte]
        simpa [bne_iff_ne] using hf.2
    · intro e1 he1 e2 he2 heq
      rcases (hmem_edges e1).1 (List.mem_filter.1 (List.mem_toFinset.1 he1)).1 with
        ⟨hu1, hv1, hlt1, _⟩
      rcases (hmem_edges e2).1 (List.mem_filter.1 (List.mem_toFinset.1 he2)).1 with
        ⟨hu2, hv2, hlt2, _⟩
      simp only [mapEdge, hu1, hv1, hu2, hv2, and_self, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Fin.val (π.injective h1)) (congrArg Fin.val (π.injective h2))
      · have a1 := congrArg Fin.val (π.injective h1)
        have a2 := congrArg Fin.val (π.injective h2)
        dsimp at a1 a2; omega
    · intro s hs
      refine Sym2.ind (fun a b => ?_) s hs
      intro h
      obtain ⟨hE, hne⟩ := Finset.mem_filter.1 h
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.1 hE
      have hne' : σ (π.symm a).val ≠ σ (π.symm b).val := by
        simpa [isCutPair_eq, bne_iff_ne] using hne
      have hval_ne : (π.symm a).val ≠ (π.symm b).val :=
        fun h => hadj.ne (π.symm.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨((π.symm a).val, (π.symm b).val), List.mem_toFinset.2 (List.mem_filter.2
          ⟨(hmem_edges _).2 ⟨(π.symm a).isLt, (π.symm b).isLt, hlt, by simpa using hadj⟩,
           bne_iff_ne.2 hne'⟩), ?_⟩
        simp only [mapEdge, Fin.is_lt, and_self, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
      · refine ⟨((π.symm b).val, (π.symm a).val), List.mem_toFinset.2 (List.mem_filter.2
          ⟨(hmem_edges _).2 ⟨(π.symm b).isLt, (π.symm a).isLt, hgt, by simpa using hadj.symm⟩,
           bne_iff_ne.2 hne'.symm⟩), ?_⟩
        simp only [mapEdge, Fin.is_lt, and_self, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        exact Sym2.eq_swap
  let col : ℕ → Bool := fun u => if h : u < n then colG (π ⟨u, h⟩) else false
  have hcol_prop : ∀ e ∈ edges, col e.1 ≠ col e.2 := by
    intro e he
    rcases (hmem_edges e).1 he with ⟨hu, hv, _, hadj⟩
    simp only [col, hu, hv, ↓reduceDIte]
    exact hcolG_prop _ _ hadj
  have hcol_C : ∀ u < k, col u = false := by
    intro u hu
    have hun : u < n := by omega
    simp only [col, hun, ↓reduceDIte]
    exact hcolG_C _ ((hπ_memC ⟨u, hun⟩).2 hu)
  refine ⟨⟨n, hk_le_n, hn_le, edges, hedges_ord, hedges_nd, hedges_len, ?_, ?_,
    col, hcol_prop, hcol_C, ?_⟩⟩
  · intro u hu
    rw [hdeg_eq u (by omega)]
    exact hdegC _ ((hπ_memC ⟨u, by omega⟩).2 hu)
  · intro u hku hun
    rw [hdeg_eq u hun]
    exact hdegNC _ (by rw [hπ_memC]; dsimp only; omega)
  · intro σ
    -- Dual coloring `τ u := xor (σ u) (col u)` swaps cut/uncut edges and agrees with `σ` on `C`.
    let τ : ℕ → Bool := fun u => xor (σ u) (col u)
    have hsum_cut : edges.countP (fun e => σ e.1 != σ e.2) +
        edges.countP (fun e => τ e.1 != τ e.2) = 12 * k := by
      rw [← hedges_len]
      have hcomp : ∀ e ∈ edges, (τ e.1 != τ e.2) = !(σ e.1 != σ e.2) := by
        intro e he
        have hne : col e.1 ≠ col e.2 := hcol_prop e he
        dsimp only [τ]
        generalize σ e.1 = a, σ e.2 = b, col e.1 = c, col e.2 = d at hne ⊢
        decide +revert
      have h2 : edges.countP (fun e => τ e.1 != τ e.2) =
          edges.countP (fun e => decide ¬(σ e.1 != σ e.2) = true) :=
        List.countP_congr fun e he => by rw [hcomp e he]; simp
      rw [h2, List.length_eq_countP_add_countP (p := fun e => σ e.1 != σ e.2)]
    have hcnt_eq : ∀ b : Bool,
        (List.range k).countP (fun c => σ c == b) =
        (C.filter fun v => (fun w => τ (π.symm w).val) v = b).card := by
      intro b
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij (fun c hc => π ⟨c, by
        have := List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hc)).1; omega⟩) ?_ ?_ ?_
      · intro c hc
        have hf := List.mem_filter.1 (List.mem_toFinset.1 hc)
        have hck : c < k := List.mem_range.1 hf.1
        refine Finset.mem_filter.2 ⟨(hπ_memC ⟨c, by omega⟩).2 hck, ?_⟩
        simp only [Equiv.symm_apply_apply, τ, hcol_C c hck, Bool.xor_false]
        exact beq_iff_eq.1 hf.2
      · intro c1 _ c2 _ h; exact congrArg Fin.val (π.injective h)
      · intro v hv
        obtain ⟨hvC, hτv⟩ := Finset.mem_filter.1 hv
        have hlt : (π.symm v).val < k := by
          have := (hπ_memC (π.symm v)).1 (by simpa using hvC); exact this
        refine ⟨(π.symm v).val, List.mem_toFinset.2 (List.mem_filter.2
          ⟨List.mem_range.2 hlt, beq_iff_eq.2 ?_⟩), by simp⟩
        simpa [τ, hcol_C _ hlt] using hτv
    have hexp' := hexp (fun w => τ (π.symm w).val)
    rw [← hcut_eq τ, ← hcnt_eq true, ← hcnt_eq false] at hexp'
    omega

/-- A fixed finite table of concrete amplifiers for all variable occurrences `1 ≤ d ≤ B`,
using replication factor `T` (`1 ≤ T`). -/
structure AmpTable (B T : ℕ) where
  hB : 1 ≤ B
  hT : 1 ≤ T
  /-- Concrete amplifier specification for each variable occurrence count `1 ≤ d ≤ B`. -/
  spec : ∀ d : ℕ, 1 ≤ d → d ≤ B → AmpSpec (d * T)

/-- Vertex-index stride `9 * B * T + 1` separating amplifier blocks in the reduced cubic graph. -/
@[expose] def AmpTable.stride {B T : ℕ} (_tbl : AmpTable B T) : ℕ :=
  9 * B * T + 1

/-- Explicit formula for `AmpTable.stride`. -/
theorem AmpTable.stride_eq {B T : ℕ} (tbl : AmpTable B T) :
    tbl.stride = 9 * B * T + 1 := rfl

/-- Table of amplifier vertex counts indexed by occurrence count `d ∈ {0, ..., B}`. -/
@[expose] def AmpTable.nVertsList {B T : ℕ} (tbl : AmpTable B T) : List ℕ :=
  (List.range (B + 1)).map fun d =>
    if h : 1 ≤ d ∧ d ≤ B then (tbl.spec d h.1 h.2).nVerts else 0

/-- Table of amplifier edge lists indexed by occurrence count `d ∈ {0, ..., B}`. -/
@[expose] def AmpTable.edgesList {B T : ℕ} (tbl : AmpTable B T) : List (List (ℕ × ℕ)) :=
  (List.range (B + 1)).map fun d =>
    if h : 1 ≤ d ∧ d ≤ B then (tbl.spec d h.1 h.2).edges else []

theorem AmpTable.nVertsList_getD {B T : ℕ} (tbl : AmpTable B T)
    {d : ℕ} (hd1 : 1 ≤ d) (hdB : d ≤ B) :
    tbl.nVertsList.getD d 0 = (tbl.spec d hd1 hdB).nVerts := by
  have hlt : d < tbl.nVertsList.length := by simp [AmpTable.nVertsList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [AmpTable.nVertsList, List.getElem_map]
  have hr : (List.range (B + 1))[d]'(by simp; omega) = d := List.getElem_range _
  have hfun : ∀ m (h : m = d),
      (if h' : 1 ≤ m ∧ m ≤ B then (tbl.spec m h'.1 h'.2).nVerts else 0) =
        (tbl.spec d hd1 hdB).nVerts := by
    rintro _ rfl; simp only [hd1, hdB, and_self, ↓reduceDIte]
  exact hfun _ hr

theorem AmpTable.edgesList_getD {B T : ℕ} (tbl : AmpTable B T)
    {d : ℕ} (hd1 : 1 ≤ d) (hdB : d ≤ B) :
    tbl.edgesList.getD d [] = (tbl.spec d hd1 hdB).edges := by
  have hlt : d < tbl.edgesList.length := by simp [AmpTable.edgesList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [AmpTable.edgesList, List.getElem_map]
  have hr : (List.range (B + 1))[d]'(by simp; omega) = d := List.getElem_range _
  have hfun : ∀ m (h : m = d),
      (if h' : 1 ≤ m ∧ m ≤ B then (tbl.spec m h'.1 h'.2).edges else []) =
        (tbl.spec d hd1 hdB).edges := by
    rintro _ rfl; simp only [hd1, hdB, and_self, ↓reduceDIte]
  exact hfun _ hr

end AmplifierTable

/-! ### Executable polynomial-time reduction `fourLinToCubic` -/

section Reduction

variable {B T : ℕ}

/-- Vertex ID of the `u`-th vertex inside the `vi`-th variable's amplifier (always even). -/
@[expose] def ampVid (stride vi u : ℕ) : ℕ := 2 * (vi * stride + u)

/-- Explicit formula for `ampVid`. -/
theorem ampVid_eq (stride vi u : ℕ) :
    ampVid stride vi u = 2 * (vi * stride + u) := rfl

/-- Vertex ID of the `w`-th internal vertex inside copy `t` of equation `ei`'s gadget
(always odd). -/
@[expose] def eqVid (T ei t w : ℕ) : ℕ := 2 * ((ei * T + t) * 72 + w) + 1

/-- Explicit formula for `eqVid`. -/
theorem eqVid_eq (T ei t w : ℕ) :
    eqVid T ei t w = 2 * ((ei * T + t) * 72 + w) + 1 := rfl

/-- Occurrence index of variable `v` strictly before equation index `ei` in `F`. -/
@[expose] def occBefore (F : CSP Bool ℕ) (ei v : ℕ) : ℕ :=
  (F.take ei).countP fun c => decide (v ∈ c.scope)

/-- Explicit formula for `occBefore`. -/
theorem occBefore_eq (F : CSP Bool ℕ) (ei v : ℕ) :
    occBefore F ei v = (F.take ei).countP fun c => decide (v ∈ c.scope) := rfl

/-- Declared amplifier vertices emitted for all distinct variables of `F`. -/
@[expose] def buildAmpVerts (tbl : AmpTable B T) (F : CSP Bool ℕ) : List ℕ :=
  F.distinctVars.zipIdx.flatMap fun p =>
    let d := F.countP fun c => decide (p.1 ∈ c.scope)
    let nv := tbl.nVertsList.getD d 0
    (List.range nv).map fun u => ampVid tbl.stride p.2 u

/-- Explicit formula for `buildAmpVerts`. -/
theorem buildAmpVerts_eq (tbl : AmpTable B T) (F : CSP Bool ℕ) :
    buildAmpVerts tbl F =
      F.distinctVars.zipIdx.flatMap fun p =>
        let d := F.countP fun c => decide (p.1 ∈ c.scope)
        let nv := tbl.nVertsList.getD d 0
        (List.range nv).map fun u => ampVid tbl.stride p.2 u := rfl

/-- Declared gadget vertices emitted for all `T` copies of all equations in `F`. -/
@[expose] def buildEqVerts (T : ℕ) (F : CSP Bool ℕ) : List ℕ :=
  F.zipIdx.flatMap fun p =>
    (List.range T).flatMap fun t =>
      (List.range (gadgetNumVerts p.1.rel)).map fun w => eqVid T p.2 t w

/-- Explicit formula for `buildEqVerts`. -/
theorem buildEqVerts_eq (T : ℕ) (F : CSP Bool ℕ) :
    buildEqVerts T F =
      F.zipIdx.flatMap fun p =>
        (List.range T).flatMap fun t =>
          (List.range (gadgetNumVerts p.1.rel)).map fun w => eqVid T p.2 t w := rfl

/-- Amplifier edges emitted for all distinct variables of `F`. -/
@[expose] def buildAmpEdges (tbl : AmpTable B T) (F : CSP Bool ℕ) : List (ℕ × ℕ) :=
  F.distinctVars.zipIdx.flatMap fun p =>
    let d := F.countP fun c => decide (p.1 ∈ c.scope)
    let es := tbl.edgesList.getD d []
    es.map fun e => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2)

/-- Explicit formula for `buildAmpEdges`. -/
theorem buildAmpEdges_eq (tbl : AmpTable B T) (F : CSP Bool ℕ) :
    buildAmpEdges tbl F =
      F.distinctVars.zipIdx.flatMap fun p =>
        let d := F.countP fun c => decide (p.1 ∈ c.scope)
        let es := tbl.edgesList.getD d []
        es.map fun e => (ampVid tbl.stride p.2 e.1, ampVid tbl.stride p.2 e.2) := rfl

/-- Internal gadget edges emitted for all `T` copies of all equations in `F`. -/
@[expose] def buildEqIntEdges (T : ℕ) (F : CSP Bool ℕ) : List (ℕ × ℕ) :=
  F.zipIdx.flatMap fun p =>
    (List.range T).flatMap fun t =>
      (gadgetInternalEdges p.1.rel).map fun e =>
        (eqVid T p.2 t e.1, eqVid T p.2 t e.2)

/-- Explicit formula for `buildEqIntEdges`. -/
theorem buildEqIntEdges_eq (T : ℕ) (F : CSP Bool ℕ) :
    buildEqIntEdges T F =
      F.zipIdx.flatMap fun p =>
        (List.range T).flatMap fun t =>
          (gadgetInternalEdges p.1.rel).map fun e =>
            (eqVid T p.2 t e.1, eqVid T p.2 t e.2) := rfl

/-- The 4 external attachment edges for equation `p = (c, ei)`, copy `t`. -/
@[expose] def buildEqExtEdgesCopy (stride T : ℕ) (F : CSP Bool ℕ)
    (c : Constraint Bool ℕ) (ei t : ℕ) : List (ℕ × ℕ) :=
  let vars := F.distinctVars
  let v0 := c.scope.getD 0 0
  let v1 := c.scope.getD 1 0
  let v2 := c.scope.getD 2 0
  let v3 := c.scope.getD 3 0
  [(ampVid stride (vars.idxOf v0) (occBefore F ei v0 * T + t),
    eqVid T ei t (gadgetPort c.rel 0)),
   (ampVid stride (vars.idxOf v1) (occBefore F ei v1 * T + t),
    eqVid T ei t (gadgetPort c.rel 1)),
   (ampVid stride (vars.idxOf v2) (occBefore F ei v2 * T + t),
    eqVid T ei t (gadgetPort c.rel 2)),
   (ampVid stride (vars.idxOf v3) (occBefore F ei v3 * T + t),
    eqVid T ei t (gadgetPort c.rel 3))]

/-- Explicit formula for `buildEqExtEdgesCopy`. -/
theorem buildEqExtEdgesCopy_eq (stride T : ℕ) (F : CSP Bool ℕ)
    (c : Constraint Bool ℕ) (ei t : ℕ) :
    buildEqExtEdgesCopy stride T F c ei t =
      let vars := F.distinctVars
      let v0 := c.scope.getD 0 0
      let v1 := c.scope.getD 1 0
      let v2 := c.scope.getD 2 0
      let v3 := c.scope.getD 3 0
      [(ampVid stride (vars.idxOf v0) (occBefore F ei v0 * T + t),
        eqVid T ei t (gadgetPort c.rel 0)),
       (ampVid stride (vars.idxOf v1) (occBefore F ei v1 * T + t),
        eqVid T ei t (gadgetPort c.rel 1)),
       (ampVid stride (vars.idxOf v2) (occBefore F ei v2 * T + t),
        eqVid T ei t (gadgetPort c.rel 2)),
       (ampVid stride (vars.idxOf v3) (occBefore F ei v3 * T + t),
        eqVid T ei t (gadgetPort c.rel 3))] := rfl

/-- All external attachment edges between amplifiers and equation gadgets. -/
@[expose] def buildEqExtEdges (tbl : AmpTable B T) (F : CSP Bool ℕ) : List (ℕ × ℕ) :=
  F.zipIdx.flatMap fun p =>
    (List.range T).flatMap fun t =>
      buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t

/-- Explicit formula for `buildEqExtEdges`. -/
theorem buildEqExtEdges_eq (tbl : AmpTable B T) (F : CSP Bool ℕ) :
    buildEqExtEdges tbl F =
      F.zipIdx.flatMap fun p =>
        (List.range T).flatMap fun t =>
          buildEqExtEdgesCopy tbl.stride T F p.1 p.2 t := rfl

/-- Base cut value `48 * T * M + T * (97 * M_odd + 102 * M_even)` of `fourLinToCubic`. -/
@[expose] def fourLinBase (T : ℕ) (F : CSP Bool ℕ) : ℕ :=
  48 * T * F.length +
    T * (97 * F.countP (fun c => c.rel) + 102 * F.countP (fun c => !c.rel))

/-- Explicit formula for `fourLinBase`. -/
theorem fourLinBase_eq (T : ℕ) (F : CSP Bool ℕ) :
    fourLinBase T F =
      48 * T * F.length +
        T * (97 * F.countP (fun c => c.rel) + 102 * F.countP (fun c => !c.rel)) := rfl

/-- Executable reduction from `GapBoundedFourLin B (999/1000) (501/1000)` to `GapCubicMaxCut`. -/
@[expose] def fourLinToCubic (tbl : AmpTable B T) (F : CSP Bool ℕ) :
    Cslib.Complexity.Graph × ℕ :=
  let G : Cslib.Complexity.Graph :=
    ⟨buildAmpVerts tbl F ++ buildEqVerts T F,
     buildAmpEdges tbl F ++ buildEqIntEdges T F ++ buildEqExtEdges tbl F⟩
  let K : ℕ := fourLinBase T F - (T * F.length) / 1000
  (G, K)

/-- Explicit formula for `fourLinToCubic`. -/
theorem fourLinToCubic_eq (tbl : AmpTable B T) (F : CSP Bool ℕ) :
    fourLinToCubic tbl F =
      (⟨buildAmpVerts tbl F ++ buildEqVerts T F,
        buildAmpEdges tbl F ++ buildEqIntEdges T F ++ buildEqExtEdges tbl F⟩,
       fourLinBase T F - (T * F.length) / 1000) := rfl

/-! ### Polynomial-time computability of `fourLinToCubic` -/

private theorem computableInPolyTime_ampVid_unary {α : Type} {encIn : α ↪ List Bool}
    (stride : ℕ) {vi u : α → ℕ}
    (hvi : ComputableInPolyTime vi encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => ampVid stride (vi x) (u x)) encIn encNat := by
  unfold ampVid
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_eqVid_unary {α : Type} {encIn : α ↪ List Bool}
    (T : ℕ) {ei t w : α → ℕ}
    (hei : ComputableInPolyTime ei encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => eqVid T (ei x) (t x) (w x)) encIn encNat := by
  unfold eqVid
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_occBefore :
    ComputableInPolyTime (fun p : (CSP Bool ℕ × ℕ) × ℕ => occBefore p.1.1 p.1.2 p.2)
      (encPair (encPair (encCSP encBool encNat) encUnary) encNat) encUnary := by
  unfold occBefore
  refine ComputableInPolyTime.countPWithInput
    (encA := encConstraint encBool encNat)
    (list := fun p : (CSP Bool ℕ × ℕ) × ℕ => p.1.1.take p.1.2)
    (test := fun p (c : Constraint Bool ℕ) => decide (p.2 ∈ c.scope)) ?_ ?_
  · exact ComputableInPolyTime.listTakeWithInput
      (by fun_prop) (by fun_prop)
  · exact ComputableInPolyTime.decide_mem
      (Cslib.Complexity.encConstraint_scope_polyTime (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_varOcc :
    ComputableInPolyTime
      (fun p : CSP Bool ℕ × (ℕ × ℕ) => p.1.countP fun c => decide (p.2.1 ∈ c.scope))
      (encPair (Cslib.Complexity.encCSP encBool encNat) (encPair encNat encUnary)) encUnary := by
  refine ComputableInPolyTime.countPWithInput
    (encA := Cslib.Complexity.encConstraint encBool encNat)
    (list := fun p : CSP Bool ℕ × (ℕ × ℕ) => p.1)
    (test := fun p (c : Constraint Bool ℕ) => decide (p.2.1 ∈ c.scope))
    (ComputableInPolyTime.fst _ _) ?_
  exact ComputableInPolyTime.decide_mem
    (Cslib.Complexity.encConstraint_scope_polyTime (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_buildAmpVerts (tbl : AmpTable B T) :
    ComputableInPolyTime (buildAmpVerts tbl)
      (Cslib.Complexity.encCSP encBool encNat) (encList encNat) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  have hvars : ComputableInPolyTime (fun F : CSP Bool ℕ => F.distinctVars)
      encF (encList encNat) :=
    Cslib.Complexity.CSP.computableInPolyTime_distinctVars encBool encNat
  unfold buildAmpVerts
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encNat encUnary)
    ((ComputableInPolyTime.zipIdx encNat).comp hvars) ?_
  have hnv : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (ℕ × ℕ) =>
        tbl.nVertsList.getD (p.1.countP fun c => decide (p.2.1 ∈ c.scope)) 0)
      (encPair encF (encPair encNat encUnary)) encUnary :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.const _) computableInPolyTime_varOcc 0
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hnv) ?_
  exact computableInPolyTime_ampVid_unary tbl.stride (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_buildEqVerts (T : ℕ) :
    ComputableInPolyTime (buildEqVerts T)
      (Cslib.Complexity.encCSP encBool encNat) (encList encNat) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  let encC := Cslib.Complexity.encConstraint encBool encNat
  unfold buildEqVerts
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encC encUnary)
    ((ComputableInPolyTime.zipIdx encC).comp ComputableInPolyTime.id') ?_
  refine ComputableInPolyTime.flatMapConst (List.range T) fun t _ => ?_
  have hnv : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => gadgetNumVerts p.2.1.rel)
      (encPair encF (encPair encC encUnary)) encUnary := by
    have hrel : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1.rel)
        (encPair encF (encPair encC encUnary)) encBool :=
      Cslib.Complexity.encConstraint_rel_polyTime (by fun_prop)
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encUnary)
      gadgetNumVerts).comp hrel
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hnv) ?_
  exact computableInPolyTime_eqVid_unary T (by fun_prop) (ComputableInPolyTime.const t)
    (by fun_prop)

private theorem computableInPolyTime_buildAmpEdges (tbl : AmpTable B T) :
    ComputableInPolyTime (buildAmpEdges tbl)
      (Cslib.Complexity.encCSP encBool encNat) (encList (encPair encNat encNat)) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  have hvars : ComputableInPolyTime (fun F : CSP Bool ℕ => F.distinctVars)
      encF (encList encNat) :=
    Cslib.Complexity.CSP.computableInPolyTime_distinctVars encBool encNat
  unfold buildAmpEdges
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encNat encUnary)
    ((ComputableInPolyTime.zipIdx encNat).comp hvars) ?_
  have hes : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (ℕ × ℕ) =>
        tbl.edgesList.getD (p.1.countP fun c => decide (p.2.1 ∈ c.scope)) [])
      (encPair encF (encPair encNat encUnary)) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.const _) computableInPolyTime_varOcc []
  refine ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary) hes ?_
  exact (computableInPolyTime_ampVid_unary tbl.stride (by fun_prop) (by fun_prop)).prod
    (computableInPolyTime_ampVid_unary tbl.stride (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_buildEqIntEdges (T : ℕ) :
    ComputableInPolyTime (buildEqIntEdges T)
      (Cslib.Complexity.encCSP encBool encNat) (encList (encPair encNat encNat)) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  let encC := Cslib.Complexity.encConstraint encBool encNat
  unfold buildEqIntEdges
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encC encUnary)
    ((ComputableInPolyTime.zipIdx encC).comp ComputableInPolyTime.id') ?_
  refine ComputableInPolyTime.flatMapConst (List.range T) fun t _ => ?_
  have hes : ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => gadgetInternalEdges p.2.1.rel)
      (encPair encF (encPair encC encUnary)) (encList (encPair encUnary encUnary)) := by
    have hrel : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1.rel)
        (encPair encF (encPair encC encUnary)) encBool :=
      Cslib.Complexity.encConstraint_rel_polyTime (by fun_prop)
    exact (ComputableInPolyTime.of_finite (encIn := encBool)
      (encOut := encList (encPair encUnary encUnary)) gadgetInternalEdges).comp hrel
  refine ComputableInPolyTime.mapWithInput (encA := encPair encUnary encUnary) hes ?_
  exact (computableInPolyTime_eqVid_unary T (by fun_prop) (ComputableInPolyTime.const t)
    (by fun_prop)).prod
    (computableInPolyTime_eqVid_unary T (by fun_prop) (ComputableInPolyTime.const t)
      (by fun_prop))

private theorem computableInPolyTime_buildEqExtEdgesCopy (stride T t : ℕ) :
    ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) =>
        buildEqExtEdgesCopy stride T p.1 p.2.1 p.2.2 t)
      (encPair (Cslib.Complexity.encCSP encBool encNat)
        (encPair (Cslib.Complexity.encConstraint encBool encNat) encUnary))
      (encList (encPair encNat encNat)) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  let encC := Cslib.Complexity.encConstraint encBool encNat
  let encP := encPair encF (encPair encC encUnary)
  have hvars : ComputableInPolyTime (fun F : CSP Bool ℕ => F.distinctVars)
      encF (encList encNat) :=
    Cslib.Complexity.CSP.computableInPolyTime_distinctVars encBool encNat
  have hedge : ∀ j : Fin 4, ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) =>
        let vj := p.2.1.scope.getD j.val 0
        (ampVid stride (p.1.distinctVars.idxOf vj) (occBefore p.1 p.2.2 vj * T + t),
         eqVid T p.2.2 t (gadgetPort p.2.1.rel j)))
      encP (encPair encNat encNat) := by
    intro j
    have hvj : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => p.2.1.scope.getD j.val 0)
        encP encNat :=
      ComputableInPolyTime.listGetDWithInput
        (Cslib.Complexity.encConstraint_scope_polyTime (by fun_prop))
        (ComputableInPolyTime.const j.val) 0
    have hidx : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) =>
          p.1.distinctVars.idxOf (p.2.1.scope.getD j.val 0))
        encP encUnary :=
      ComputableInPolyTime.idxOfWithInput (hvars.comp (ComputableInPolyTime.fst _ _)) hvj
    have hocc : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) =>
          occBefore p.1 p.2.2 (p.2.1.scope.getD j.val 0))
        encP encUnary :=
      computableInPolyTime_occBefore.comp
        (((ComputableInPolyTime.fst _ _).prod (by fun_prop)).prod hvj)
    have hport : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Constraint Bool ℕ × ℕ) => gadgetPort p.2.1.rel j)
        encP encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encUnary)
        (fun b => gadgetPort b j)).comp
        (Cslib.Complexity.encConstraint_rel_polyTime (by fun_prop))
    exact (computableInPolyTime_ampVid_unary stride hidx (by fun_prop)).prod
      (computableInPolyTime_eqVid_unary T (by fun_prop) (ComputableInPolyTime.const t) hport)
  have hcons := ComputableInPolyTime.cons (encPair encNat encNat)
  have hl3 := hcons.comp ((hedge 3).prod (ComputableInPolyTime.const []))
  have hl2 := hcons.comp ((hedge 2).prod hl3)
  have hl1 := hcons.comp ((hedge 1).prod hl2)
  have hl0 := hcons.comp ((hedge 0).prod hl1)
  exact hl0

private theorem computableInPolyTime_buildEqExtEdges (tbl : AmpTable B T) :
    ComputableInPolyTime (buildEqExtEdges tbl)
      (Cslib.Complexity.encCSP encBool encNat) (encList (encPair encNat encNat)) := by
  let encC := Cslib.Complexity.encConstraint encBool encNat
  unfold buildEqExtEdges
  refine ComputableInPolyTime.flatMapWithInput (encA := encPair encC encUnary)
    ((ComputableInPolyTime.zipIdx encC).comp ComputableInPolyTime.id') ?_
  exact ComputableInPolyTime.flatMapConst (List.range T) fun t _ =>
    computableInPolyTime_buildEqExtEdgesCopy tbl.stride T t

theorem computableInPolyTime_fourLinToCubic (tbl : AmpTable B T) :
    ComputableInPolyTime (fourLinToCubic tbl)
      (Cslib.Complexity.encCSP encBool encNat)
      (encPair Cslib.Complexity.encGraph encNat) := by
  let encF := Cslib.Complexity.encCSP encBool encNat
  let encC := Cslib.Complexity.encConstraint encBool encNat
  have hG : ComputableInPolyTime (fun F => (fourLinToCubic tbl F).1) encF
      Cslib.Complexity.encGraph := by
    have hV := (ComputableInPolyTime.listAppend encNat).comp
      ((computableInPolyTime_buildAmpVerts tbl).prod (computableInPolyTime_buildEqVerts T))
    have hE1 := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      ((computableInPolyTime_buildAmpEdges tbl).prod (computableInPolyTime_buildEqIntEdges T))
    have hE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (hE1.prod (computableInPolyTime_buildEqExtEdges tbl))
    exact Cslib.Complexity.encGraph_mk_polyTime hV hE
  have hK : ComputableInPolyTime (fun F => (fourLinToCubic tbl F).2) encF encNat := by
    have hlen : ComputableInPolyTime (fun F : CSP Bool ℕ => F.length) encF encUnary :=
      ComputableInPolyTime.length_list encC
    have hodd : ComputableInPolyTime (fun F : CSP Bool ℕ => F.countP fun c => c.rel)
        encF encUnary :=
      ComputableInPolyTime.countPWithInput (encA := encC) ComputableInPolyTime.id'
        (Cslib.Complexity.encConstraint_rel_polyTime (by fun_prop))
    have heven : ComputableInPolyTime (fun F : CSP Bool ℕ => F.countP fun c => !c.rel)
        encF encUnary :=
      ComputableInPolyTime.countPWithInput (encA := encC) ComputableInPolyTime.id'
        (ComputableInPolyTime.bool_not.comp
          (Cslib.Complexity.encConstraint_rel_polyTime (by fun_prop)))
    have hbase : ComputableInPolyTime (fourLinBase T) encF encUnary := by
      unfold fourLinBase; fun_prop
    have hdiv : ComputableInPolyTime (fun F : CSP Bool ℕ => (T * F.length) / 1000)
        encF encUnary :=
      (ComputableInPolyTime.unary_div_const 1000).comp (by fun_prop)
    have hKu : ComputableInPolyTime (fun F => fourLinBase T F - (T * F.length) / 1000)
        encF encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_to_binary.comp hKu
  exact hG.prod hK

end Reduction

end Papers.arxiv_2602_14915
