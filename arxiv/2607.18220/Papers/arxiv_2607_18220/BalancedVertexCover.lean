module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, "Approximate Envy-Freeness and Pareto Optimality Beyond Additivity",
   arXiv:2607.18220, https://arxiv.org/abs/2607.18220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Balanced Vertex Cover and Polynomial-Time Reduction from Vertex Cover

Formalization of Definition 5.1 (`def:halfvc`) and Conitzer–Sandholm's NP-completeness reduction
cited in Section 5 (`sec:hardness-goods`, `main.tex:314-319`) of `arXiv:2607.18220`
(*Approximate Envy-Freeness and Pareto Optimality Beyond Additivity*).

The reduction from `Cslib.Complexity.VertexCover` produces graphs with an **even** number of
declared vertices (`vcToEvenBVC_even_card`), establishing NP-completeness for both
`BalancedVertexCover` and its even-order restriction `EvenBalancedVertexCover`, which feeds into
the `Exist-EF1+PO` hardness reduction in `Papers.arxiv_2607_18220.Hardness`.

## Main definitions

* `Papers.arxiv_2607_18220.BalancedVertexCover`: graphs on `n` distinct vertices admitting a
  vertex cover of size at most `n / 2` (i.e. `2 * S.card ≤ n`).
* `Papers.arxiv_2607_18220.EvenBalancedVertexCover`: even-order graphs in `BalancedVertexCover`.
* `Papers.arxiv_2607_18220.simpleEdgePairs`: canonical deduplicated list of undirected edges
  `(i, j)` (`i < j`) indexed by positions in `G.distinctVertices`.
* `Papers.arxiv_2607_18220.vcToEvenBVC`: polynomial-time reduction from `VertexCover` to
  `EvenBalancedVertexCover`.

## Main results

* `Papers.arxiv_2607_18220.vcToEvenBVC_even_card`: every output of `vcToEvenBVC` has an even
  number of distinct declared vertices.
* `Papers.arxiv_2607_18220.vcToEvenBVC_mem_iff`: membership equivalence
  `vcToEvenBVC x ∈ EvenBalancedVertexCover ↔ x ∈ VertexCover`.
* `Papers.arxiv_2607_18220.computableInPolyTime_vcToEvenBVC`: polynomial-time computability of
  `vcToEvenBVC`.
* `Papers.arxiv_2607_18220.balancedVertexCover_npComplete`,
  `Papers.arxiv_2607_18220.evenBalancedVertexCover_npComplete`: NP-completeness of
  `BalancedVertexCover` and `EvenBalancedVertexCover`.
-/

public section

namespace Papers.arxiv_2607_18220

open Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Balanced Vertex Cover (Definition 5.1) -/

/-- **Definition 5.1 (`def:halfvc`, `main.tex:314-316`)**: `BalancedVertexCover` is the set of
graphs `G` on `n = G.vertices.toFinset.card` distinct declared vertices admitting a vertex cover
of size at most `n / 2` (equivalently `2 * S.card ≤ n`). -/
@[expose] def BalancedVertexCover : Set Graph :=
  {G | ∃ S : Finset {v // v ∈ G.vertices},
    G.induced.IsVertexCover S ∧ 2 * S.card ≤ G.vertices.toFinset.card}

/-- The restriction of `BalancedVertexCover` to graphs with an even number of distinct declared
vertices. -/
@[expose] def EvenBalancedVertexCover : Set Graph :=
  {G | Even G.vertices.toFinset.card ∧ G ∈ BalancedVertexCover}

/-- Membership characterization of `BalancedVertexCover` in terms of `Finset ℕ`. -/
theorem mem_balancedVertexCover_iff {G : Graph} :
    G ∈ BalancedVertexCover ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        2 * S.card ≤ G.vertices.toFinset.card := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.map (.subtype _),
      fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
      fun u hu v hv huv ↦
        (@hS ⟨u, hu⟩ ⟨v, hv⟩ huv).imp (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
      by rwa [Finset.card_map]⟩
  · rintro ⟨S, hSV, hS, hcard⟩
    have hmap : (S.subtype (· ∈ G.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ G.vertices), fun u v huv ↦ ?_,
      by rw [← Finset.card_map (.subtype _), hmap]; exact hcard⟩
    simpa [Finset.mem_subtype] using hS u.1 u.2 v.1 v.2 huv

/-! ### Canonical deduplicated simple edges indexed by `G.distinctVertices` -/

/-- Canonical deduplicated list of undirected edges `(i, j)` with
`i < j < G.distinctVertices.length` whose endpoints are adjacent in `G`. -/
@[expose] def simpleEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  (List.range V.length).flatMap fun i ↦
    ((List.range V.length).filter fun j ↦
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j ↦ (i, j)

/-- Membership in `simpleEdgePairs G`. -/
theorem mem_simpleEdgePairs_iff {G : Graph} {p : ℕ × ℕ} :
    p ∈ simpleEdgePairs G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  rcases p with ⟨i, j⟩
  simp only [simpleEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, hij.trans hj, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

/-- `simpleEdgePairs G` has no duplicate entries. -/
theorem nodup_simpleEdgePairs (G : Graph) : (simpleEdgePairs G).Nodup := by
  unfold simpleEdgePairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.imp fun hab p hpa hpb ↦ ?_
    simp only [List.mem_map] at hpa hpb
    obtain ⟨_, _, rfl⟩ := hpa
    obtain ⟨_, _, hEq⟩ := hpb
    exact hab (Prod.mk.inj hEq).1.symm

/-- `simpleEdgePairs` is computable in polynomial time with unary edge endpoints. -/
theorem computableInPolyTime_simpleEdgePairs_unary :
    ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold simpleEdgePairs
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hlen : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) := range.comp hlen
  refine flatMapWithInput hrange ?_
  have hrange1 : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ List.range p.1.distinctVertices.length)
      (encPair encGraph encUnary) (encList encUnary) := hrange.comp (fst encGraph encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun j ↦
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput hrange1 ?_
    have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      unary_lt.comp (((snd encGraph encUnary).comp (fst _ _)).prod (snd _ _))
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair encGraph encUnary) encUnary) encGraph :=
      (fst encGraph encUnary).comp (fst _ _)
    have hVq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
        (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := hV.comp hG
    have hu : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hVq ((snd encGraph encUnary).comp (fst _ _)) 0
    have hv : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      listGetDWithInput hVq (snd _ _) 0
    exact bool_and.comp (hlt.prod (Graph.computableInPolyTime_adjBool_comp hG hu hv))
  refine mapWithInput hfilt ?_
  exact ((snd encGraph encUnary).comp (fst _ _)).prod (snd _ _)

/-- `simpleEdgePairs` is computable in polynomial time with binary edge endpoints. -/
theorem computableInPolyTime_simpleEdgePairs :
    ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encNat encNat)) := by
  have hconv : ComputableInPolyTime (fun l : List (ℕ × ℕ) ↦ l.map fun p ↦ (p.1, p.2))
      (encList (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
    refine mapWithInput id' ?_
    exact (unary_to_binary.comp ((fst encUnary encUnary).comp (snd _ _))).prod
      (unary_to_binary.comp ((snd encUnary encUnary).comp (snd _ _)))
  have hid : (fun G ↦ (simpleEdgePairs G).map fun p ↦ (p.1, p.2)) = simpleEdgePairs := by
    funext G; simp
  simpa only [Function.comp_def, hid] using hconv.comp computableInPolyTime_simpleEdgePairs_unary

/-! ### Reduction from `VertexCover` to `EvenBalancedVertexCover` (Conitzer–Sandholm Lemma 1) -/

/-- Complete graph `K₄` on `{0, 1, 2, 3}`, used as a fixed even-order NO-instance of
`BalancedVertexCover` (minimum vertex cover size `3 > 4 / 2`). -/
@[expose] def graphK4 : Graph where
  vertices := [0, 1, 2, 3]
  edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- `graphK4` has `4` distinct declared vertices. -/
theorem graphK4_card : graphK4.vertices.toFinset.card = 4 := by decide

/-- `graphK4` is not in `BalancedVertexCover`. -/
theorem graphK4_not_mem_balancedVertexCover : graphK4 ∉ BalancedVertexCover := by
  rw [mem_balancedVertexCover_iff]
  rintro ⟨S, hSV, hcov, hcard⟩
  rw [graphK4_card] at hcard
  have hsub : S ⊆ {0, 1, 2, 3} := fun v hv ↦ by
    have := hSV v hv
    simp only [graphK4, List.mem_cons, List.not_mem_nil, or_false] at this
    simpa using this
  have hcompl : ({0, 1, 2, 3} \ S).card ≥ 2 := by
    have := Finset.card_sdiff_of_subset hsub
    have h4 : ({0, 1, 2, 3} : Finset ℕ).card = 4 := by decide
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < ({0, 1, 2, 3} \ S).card)
  rw [Finset.mem_sdiff] at hu hv
  have huV : u ∈ graphK4.vertices := by
    simp only [graphK4, List.mem_cons, List.not_mem_nil, or_false]
    simpa using hu.1
  have hvV : v ∈ graphK4.vertices := by
    simp only [graphK4, List.mem_cons, List.not_mem_nil, or_false]
    simpa using hv.1
  have hadj : graphK4.toSimpleGraph.Adj u v := by
    rw [Graph.toSimpleGraph_adj]
    refine ⟨huv, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu.1 with rfl | rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | decide
  exact (hcov u huV v hvV hadj).elim hu.2 hv.2

/-- Edges of a clique on the `c` consecutive vertices `{n, n + 1, ..., n + c - 1}`. -/
@[expose] def cliqueEdges (n c : ℕ) : List (ℕ × ℕ) :=
  (List.range c).flatMap fun a ↦
    ((List.range c).filter fun b ↦ decide (a < b)).map fun b ↦ (n + a, n + b)

private lemma mem_cliqueEdges_iff {n c : ℕ} {p : ℕ × ℕ} :
    p ∈ cliqueEdges n c ↔ ∃ a b, a < b ∧ b < c ∧ p = (n + a, n + b) := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab⟩, rfl⟩
    exact ⟨a, b, hab, hb, rfl⟩
  · rintro ⟨a, b, hab, hb, rfl⟩
    exact ⟨a, hab.trans hb, b, ⟨hb, hab⟩, rfl⟩

/-- Polynomial-time reduction from `VertexCover` to `EvenBalancedVertexCover`:
re-indexes `G` onto `{0, ..., n - 1}` and pads to an even-order graph by adding either
`2k - n` isolated vertices (when `n ≤ 2k ≤ 2n`) or a disjoint clique `K_{n - 2k + 2}`
(when `2k < n`), mapping `k > n` to `graphK4`. -/
@[expose] def vcToEvenBVC (x : VertexCoverInstance) : Graph :=
  let n := x.graph.distinctVertices.length
  let m := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if decide (m = x.k) then
    if decide (n ≤ 2 * m) then
      ⟨List.range (2 * m), simpleEdgePairs x.graph⟩
    else
      let c := n - 2 * m + 2
      ⟨List.range (n + c), simpleEdgePairs x.graph ++ cliqueEdges n c⟩
  else
    graphK4

/-- Every graph produced by `vcToEvenBVC` has an even number of distinct declared vertices. -/
theorem vcToEvenBVC_even_card (x : VertexCoverInstance) :
    Even (vcToEvenBVC x).vertices.toFinset.card := by
  unfold vcToEvenBVC
  dsimp only
  split_ifs with hk hle
  · rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    exact ⟨_, two_mul _⟩
  · rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    simp only [decide_eq_true_eq, not_le] at hle
    refine ⟨x.graph.distinctVertices.length -
      Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse + 1,
      by omega⟩
  · rw [graphK4_card]
    exact ⟨2, rfl⟩

/-- Re-indexing a graph onto `{0, ..., n - 1}` via `simpleEdgePairs` preserves vertex cover
existence of size at most `k`. -/
private lemma exists_cover_simpleEdgePairs_iff (G : Graph) (k : ℕ) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v < G.distinctVertices.length) ∧
      (∀ u < G.distinctVertices.length, ∀ v < G.distinctVertices.length,
        (Graph.mk (List.range G.distinctVertices.length)
          (simpleEdgePairs G)).toSimpleGraph.Adj u v →
        u ∈ S ∨ v ∈ S) ∧ S.card ≤ k) ↔
    (∃ T : Finset ℕ, (∀ v ∈ T, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ T ∨ v ∈ T) ∧
      T.card ≤ k) := by
  set V := G.distinctVertices
  set n := V.length
  have hadj : ∀ u < n, ∀ v < n,
      (Graph.mk (List.range n) (simpleEdgePairs G)).toSimpleGraph.Adj u v ↔
      G.toSimpleGraph.Adj (V.getD u 0) (V.getD v 0) := by
    intro u hu v hv
    rw [Graph.toSimpleGraph_adj]
    simp only [mem_simpleEdgePairs_iff]
    constructor
    · rintro ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      have hne : u ≠ v := fun heq ↦ h.ne (congrArg (fun i ↦ V.getD i 0) heq)
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hv, h⟩
      · exact Or.inr ⟨hgt, hu, h.symm⟩
  have hinj : ∀ a < n, ∀ b < n, V.getD a 0 = V.getD b 0 → a = b := by
    intro a ha b hb heq
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
    exact Fin.val_eq_of_eq
      ((List.nodup_iff_injective_getElem.1 G.nodup_distinctVertices)
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
  constructor
  · rintro ⟨S, hSn, hcov, hcard⟩
    refine ⟨S.image (fun i ↦ V.getD i 0), ?_, ?_, (Finset.card_image_le).trans hcard⟩
    · intro w hw
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hw
      have hi : i < n := hSn i hiS
      rw [List.getD_eq_getElem _ _ hi]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
    · intro u hu v hv huv
      have hu' : u ∈ V := Graph.mem_distinctVertices.2 hu
      have hv' : v ∈ V := Graph.mem_distinctVertices.2 hv
      let iu := V.idxOf u
      let iv := V.idxOf v
      have hiu : iu < n := List.idxOf_lt_length_iff.2 hu'
      have hiv : iv < n := List.idxOf_lt_length_iff.2 hv'
      have hgu : V.getD iu 0 = u := by
        rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_idxOf hiu
      have hgv : V.getD iv 0 = v := by
        rw [List.getD_eq_getElem _ _ hiv]; exact List.getElem_idxOf hiv
      have hadj' : (Graph.mk (List.range n) (simpleEdgePairs G)).toSimpleGraph.Adj iu iv :=
        (hadj iu hiu iv hiv).2 (by rwa [hgu, hgv])
      rcases hcov iu hiu iv hiv hadj' with h1 | h2
      · exact Or.inl (Finset.mem_image.2 ⟨iu, h1, hgu⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨iv, h2, hgv⟩)
  · rintro ⟨T, hTV, hcov, hcard⟩
    let S : Finset ℕ := (Finset.range n).filter fun i ↦ V.getD i 0 ∈ T
    have hcardS : S.card ≤ T.card := by
      have hinjS : Set.InjOn (fun i ↦ V.getD i 0) (S : Set ℕ) := fun a ha b hb hab ↦
        hinj a (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
          b (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) hab
      calc S.card
          = (S.image (fun i ↦ V.getD i 0)).card := (Finset.card_image_of_injOn hinjS).symm
        _ ≤ T.card := Finset.card_le_card fun w hw ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
            exact (Finset.mem_filter.1 hi).2
    refine ⟨S, fun i hi ↦ Finset.mem_range.1 (Finset.mem_filter.1 hi).1, ?_, hcardS.trans hcard⟩
    intro u hu v hv huv
    have huv' : G.toSimpleGraph.Adj (V.getD u 0) (V.getD v 0) := (hadj u hu v hv).1 huv
    have huV : V.getD u 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ hu]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hu)
    have hvV : V.getD v 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ hv]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hv)
    rcases hcov _ huV _ hvV huv' with h1 | h2
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, h2⟩)

/-- **Correctness of Conitzer–Sandholm reduction**: `vcToEvenBVC x ∈ BalancedVertexCover`
if and only if `x ∈ VertexCover`. -/
theorem vcToEvenBVC_mem_balancedVertexCover_iff (x : VertexCoverInstance) :
    vcToEvenBVC x ∈ BalancedVertexCover ↔ x ∈ VertexCover := by
  rcases x with ⟨G, k⟩
  set n := G.distinctVertices.length with hn_def
  have hn_card : G.vertices.toFinset.card = n := G.length_distinctVertices.symm
  have hm_eq : Cslib.BitString.boundedBinaryValue n (encNat k).reverse = min n k := by
    simp only [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  rw [mem_VertexCover_iff_exists_card_le, hn_card]
  unfold vcToEvenBVC
  dsimp only
  rw [← hn_def, hm_eq]
  split_ifs with hmin hle
  · simp only [decide_eq_true_eq, min_eq_right_iff] at hmin
    rw [min_eq_right hmin] at hle ⊢
    simp only [decide_eq_true_eq] at hle
    rw [mem_balancedVertexCover_iff]
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    have hcard_iff : ∀ s : ℕ, 2 * s ≤ 2 * k ↔ s ≤ k := fun s ↦ by omega
    simp only [hcard_iff, List.mem_range]
    rw [← exists_cover_simpleEdgePairs_iff G k, ← hn_def]
    constructor
    · rintro ⟨S, _, hcov, hcard⟩
      refine ⟨hmin, S.filter (· < n), fun v hv ↦ (Finset.mem_filter.1 hv).2, ?_,
        (Finset.card_filter_le _ _).trans hcard⟩
      intro u hu v hv huv
      have hu2 : u < 2 * k := by omega
      have hv2 : v < 2 * k := by omega
      have huv' : (Graph.mk (List.range (2 * k)) (simpleEdgePairs G)).toSimpleGraph.Adj u v := huv
      rcases hcov u hu2 v hv2 huv' with h1 | h2
      · exact Or.inl (Finset.mem_filter.2 ⟨h1, hu⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨h2, hv⟩)
    · rintro ⟨_, S, hSn, hcov, hcard⟩
      refine ⟨S, fun v hv ↦ by have := hSn v hv; omega, ?_, hcard⟩
      intro u _ v _ huv
      have ⟨hne, he⟩ := Graph.toSimpleGraph_adj.1 huv
      have ⟨hu, hv⟩ : u < n ∧ v < n := by
        rcases he with he | he
        · have h := mem_simpleEdgePairs_iff.1 he; exact ⟨h.1.trans h.2.1, h.2.1⟩
        · have h := mem_simpleEdgePairs_iff.1 he; exact ⟨h.2.1, h.1.trans h.2.1⟩
      exact hcov u hu v hv (Graph.toSimpleGraph_adj.2 ⟨hne, he⟩)
  · simp only [decide_eq_true_eq, min_eq_right_iff] at hmin
    rw [min_eq_right hmin] at hle ⊢
    simp only [decide_eq_true_eq, not_le] at hle
    set c := n - 2 * k + 2 with hc_def
    rw [mem_balancedVertexCover_iff]
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    simp only [List.mem_range]
    rw [← exists_cover_simpleEdgePairs_iff G k, ← hn_def]
    constructor
    · rintro ⟨S, hS_lt, hcov, hcard⟩
      let S₁ := S.filter (· < n)
      let S₂ := S.filter (n ≤ ·)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun v h1 h2 ↦ by
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h2).2
        omega
      have hunion : S₁ ∪ S₂ = S := by
        ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hv : v < n
          · exact Or.inl ⟨h, hv⟩
          · exact Or.inr ⟨h, by omega⟩
      have hS₂_card : c - 1 ≤ S₂.card := by
        by_contra hlt
        push Not at hlt
        let cliqueVerts : Finset ℕ := (Finset.range c).image (n + ·)
        have hS₂_sub : S₂ ⊆ cliqueVerts := fun v hv ↦ by
          have hvS := (Finset.mem_filter.1 hv).1
          have hvn := (Finset.mem_filter.1 hv).2
          have hvlt := hS_lt v hvS
          exact Finset.mem_image.2 ⟨v - n, Finset.mem_range.2 (by omega), by omega⟩
        have hcv_card : cliqueVerts.card = c := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h),
            Finset.card_range]
        have hsdiff_card : 1 < (cliqueVerts \ S₂).card := by
          rw [Finset.card_sdiff_of_subset hS₂_sub, hcv_card]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hsdiff_card
        rw [Finset.mem_sdiff] at hu hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu.1
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv.1
        rw [Finset.mem_range] at ha hb
        have hab : a ≠ b := fun h ↦ huv (congrArg (n + ·) h)
        have hadj : (Graph.mk (List.range (n + c))
            (simpleEdgePairs G ++ cliqueEdges n c)).toSimpleGraph.Adj (n + a) (n + b) := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨huv, ?_⟩
          rcases lt_or_gt_of_ne hab with hlt' | hgt'
          · exact Or.inl (List.mem_append_right _ (mem_cliqueEdges_iff.2 ⟨a, b, hlt', hb, rfl⟩))
          · exact Or.inr (List.mem_append_right _ (mem_cliqueEdges_iff.2 ⟨b, a, hgt', ha, rfl⟩))
        rcases hcov (n + a) (by omega) (n + b) (by omega) hadj with h1 | h2
        · exact hu.2 (Finset.mem_filter.2 ⟨h1, by omega⟩)
        · exact hv.2 (Finset.mem_filter.2 ⟨h2, by omega⟩)
      have hS₁_card : S₁.card ≤ k := by
        have hsum : S₁.card + S₂.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        omega
      refine ⟨hmin, S₁, fun v hv ↦ (Finset.mem_filter.1 hv).2, ?_, hS₁_card⟩
      intro u hu v hv huv
      have ⟨hne, he⟩ := Graph.toSimpleGraph_adj.1 huv
      have huv' : (Graph.mk (List.range (n + c))
          (simpleEdgePairs G ++ cliqueEdges n c)).toSimpleGraph.Adj u v :=
        Graph.toSimpleGraph_adj.2 ⟨hne, he.imp (List.mem_append_left _) (List.mem_append_left _)⟩
      rcases hcov u (by omega) v (by omega) huv' with h1 | h2
      · exact Or.inl (Finset.mem_filter.2 ⟨h1, hu⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨h2, hv⟩)
    · rintro ⟨_, S₁, hS₁n, hcov, hcard⟩
      let S₂ : Finset ℕ := (Finset.range (c - 1)).image (n + ·)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun v h1 h2 ↦ by
        have hv1 := hS₁n v h1
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h2
        omega
      have hS₂_card : S₂.card = c - 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h),
          Finset.card_range]
      refine ⟨S₁ ∪ S₂, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_union.1 hv with h1 | h2
        · have := hS₁n v h1; omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h2
          rw [Finset.mem_range] at ha; omega
      · intro u _ v _ huv
        have ⟨hne, he⟩ := Graph.toSimpleGraph_adj.1 huv
        rcases he with he | he
        · rcases List.mem_append.1 he with hbase | hclq
          · have hp := mem_simpleEdgePairs_iff.1 hbase
            have h1 := hcov u (hp.1.trans hp.2.1) v hp.2.1
              (Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl hbase⟩)
            exact h1.imp (Finset.mem_union_left S₂) (Finset.mem_union_left S₂)
          · obtain ⟨a, b, hab, hb, hEq⟩ := mem_cliqueEdges_iff.1 hclq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.2
              ⟨a, Finset.mem_range.2 (by omega), rfl⟩))
        · rcases List.mem_append.1 he with hbase | hclq
          · have hp := mem_simpleEdgePairs_iff.1 hbase
            have h1 := hcov u hp.2.1 v (hp.1.trans hp.2.1)
              (Graph.toSimpleGraph_adj.2 ⟨hne, Or.inr hbase⟩)
            exact h1.imp (Finset.mem_union_left S₂) (Finset.mem_union_left S₂)
          · obtain ⟨a, b, hab, hb, hEq⟩ := mem_cliqueEdges_iff.1 hclq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.2
              ⟨a, Finset.mem_range.2 (by omega), rfl⟩))
      · rw [Finset.card_union_of_disjoint hdisj, hS₂_card]; omega
  · simp only [decide_eq_true_eq, min_eq_right_iff, not_le] at hmin
    exact ⟨fun h ↦ absurd h graphK4_not_mem_balancedVertexCover, fun h ↦ by omega⟩

/-- Correctness of `vcToEvenBVC` for `EvenBalancedVertexCover`. -/
theorem vcToEvenBVC_mem_iff (x : VertexCoverInstance) :
    vcToEvenBVC x ∈ EvenBalancedVertexCover ↔ x ∈ VertexCover :=
  ⟨fun h ↦ (vcToEvenBVC_mem_balancedVertexCover_iff x).1 h.2,
   fun h ↦ ⟨vcToEvenBVC_even_card x, (vcToEvenBVC_mem_balancedVertexCover_iff x).2 h⟩⟩

private lemma computableInPolyTime_listUnaryToBinary :
    ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encNat) := by
  have h : ComputableInPolyTime (fun l : List ℕ ↦ l.map id) (encList encUnary) (encList encNat) :=
    mapWithInput id' (unary_to_binary.comp (snd (encList encUnary) encUnary))
  simpa only [List.map_id] using h

private lemma computableInPolyTime_cliqueEdges :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ cliqueEdges p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
  unfold cliqueEdges
  refine flatMapWithInput (range.comp (snd encUnary encUnary)) ?_
  have hrc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ List.range q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) :=
    range.comp ((snd encUnary encUnary).comp (fst _ _))
  have hfilt : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ (List.range q.1.2).filter fun b ↦ decide (q.2 < b))
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
    refine filterWithInput hrc ?_
    exact unary_lt.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  refine mapWithInput hfilt ?_
  have hn : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (fst encUnary encUnary).comp ((fst _ _).comp (fst _ _))
  have ha : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ ↦ r.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    snd _ _
  exact (unary_to_binary.comp (unary_add' hn ha)).prod (unary_to_binary.comp (unary_add' hn hb))

/-- `vcToEvenBVC` is computable in polynomial time. -/
theorem computableInPolyTime_vcToEvenBVC :
    ComputableInPolyTime vcToEvenBVC encVertexCoverInstance encGraph := by
  unfold vcToEvenBVC
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph)
      encVertexCoverInstance encGraph := by fun_prop
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp (by fun_prop)))
  have hcond1 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse = x.k))
      encVertexCoverInstance encBool :=
    (unary_to_binary.comp hm).decide_eq' (by fun_prop)
  have h2m : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        2 * Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    unary_mul' (const 2) hm
  have hcond2 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        decide (x.graph.distinctVertices.length ≤
          2 * Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.k).reverse))
      encVertexCoverInstance encBool :=
    unary_le.comp (hn.prod h2m)
  have hedge : ComputableInPolyTime (fun x : VertexCoverInstance ↦ simpleEdgePairs x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_simpleEdgePairs.comp hG
  have hbranch1 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        Graph.mk (List.range (2 * Cslib.BitString.boundedBinaryValue
          x.graph.distinctVertices.length (encNat x.k).reverse)) (simpleEdgePairs x.graph))
      encVertexCoverInstance encGraph :=
    encGraph_mk_polyTime (computableInPolyTime_listUnaryToBinary.comp (range.comp h2m)) hedge
  have hc : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.length -
          2 * Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.k).reverse + 2)
      encVertexCoverInstance encUnary :=
    unary_add' (unary_sub' hn h2m) (const 2)
  have hbranch2 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        Graph.mk
          (List.range (x.graph.distinctVertices.length +
            (x.graph.distinctVertices.length -
              2 * Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
                (encNat x.k).reverse + 2)))
          (simpleEdgePairs x.graph ++
            cliqueEdges x.graph.distinctVertices.length
              (x.graph.distinctVertices.length -
                2 * Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
                  (encNat x.k).reverse + 2)))
      encVertexCoverInstance encGraph :=
    encGraph_mk_polyTime
      (computableInPolyTime_listUnaryToBinary.comp (range.comp (unary_add' hn hc)))
      ((listAppend (encPair encNat encNat)).comp
        (hedge.prod (computableInPolyTime_cliqueEdges.comp (hn.prod hc))))
  exact ite hcond1 (ite hcond2 hbranch1 hbranch2) (const graphK4)

/-- Polynomial-time reduction from `VertexCover` to `EvenBalancedVertexCover`. -/
theorem polyTimeReducible_vertexCover_evenBalancedVertexCover :
    PolyTimeReducible encVertexCoverInstance encGraph VertexCover EvenBalancedVertexCover :=
  ⟨vcToEvenBVC, computableInPolyTime_vcToEvenBVC, fun x ↦ (vcToEvenBVC_mem_iff x).symm⟩

/-- Polynomial-time reduction from `VertexCover` to `BalancedVertexCover`. -/
theorem polyTimeReducible_vertexCover_balancedVertexCover :
    PolyTimeReducible encVertexCoverInstance encGraph VertexCover BalancedVertexCover :=
  ⟨vcToEvenBVC, computableInPolyTime_vcToEvenBVC,
    fun x ↦ (vcToEvenBVC_mem_balancedVertexCover_iff x).symm⟩

/-- `EvenBalancedVertexCover` is `NP`-hard. -/
theorem evenBalancedVertexCover_npHard : NPHard encGraph EvenBalancedVertexCover :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_evenBalancedVertexCover

/-- `BalancedVertexCover` is `NP`-hard. -/
theorem balancedVertexCover_npHard : NPHard encGraph BalancedVertexCover :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_balancedVertexCover

/-- Executable parity test on a unary natural `n`, checking whether `∃ k ≤ n, 2 * k = n`. -/
private def isEvenUnary (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun k ↦ decide (2 * k = n)

private lemma isEvenUnary_eq_true_iff {n : ℕ} : isEvenUnary n = true ↔ Even n := by
  simp only [isEvenUnary, List.any_eq_true, List.mem_range, decide_eq_true_eq, Even]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega, by omega⟩

private lemma computableInPolyTime_isEvenUnary :
    ComputableInPolyTime isEvenUnary encUnary encBool := by
  unfold isEvenUnary
  refine anyWithInput (range.comp (unary_add' id' (const 1))) ?_
  have h2k : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * p.2) (encPair encUnary encUnary) encUnary :=
    unary_mul' (const 2) (snd encUnary encUnary)
  have hbeq := unary_beq h2k (fst encUnary encUnary)
  exact hbeq.of_enc_eq fun p ↦ congrArg encBool (Bool.eq_iff_iff.2 (by simp))

/-- Certificate verifier for `BalancedVertexCover`. -/
private def bvcVerifier : Graph × List Bool → Bool :=
  subsetVerifier (fun G ↦ G.vertices) fun y ↦
    decide (2 * y.2.length ≤ y.1.distinctVertices.length) && VertexCover.isCover y.1 y.2

/-- Certificate verifier for `EvenBalancedVertexCover`. -/
private def evenBvcVerifier : Graph × List Bool → Bool :=
  subsetVerifier (fun G ↦ G.vertices) fun y ↦
    isEvenUnary y.1.distinctVertices.length &&
      decide (2 * y.2.length ≤ y.1.distinctVertices.length) && VertexCover.isCover y.1 y.2

/-- `BalancedVertexCover` belongs to `NP`. -/
theorem balancedVertexCover_mem_NP : BalancedVertexCover ∈ NP encGraph := by
  refine ⟨Polynomial.X, bvcVerifier, ?_, ?_⟩
  · refine computableInPolyTime_subsetVerifier (encγ := encNat) (by fun_prop) ?_
    have h2s : ComputableInPolyTime (fun y : Graph × List ℕ ↦ 2 * y.2.length)
        (encPair encGraph (encList encNat)) encUnary :=
      unary_mul' (const 2) ((length_list encNat).comp (snd _ _))
    have hn : ComputableInPolyTime (fun y : Graph × List ℕ ↦ y.1.distinctVertices.length)
        (encPair encGraph (encList encNat)) encUnary :=
      (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
    exact bool_and.comp
      ((unary_le.comp (h2s.prod hn)).prod VertexCover.computableInPolyTime_isCover)
  · have hset : BalancedVertexCover =
        {G | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
          (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
          2 * S.card ≤ G.vertices.toFinset.card} :=
      Set.ext fun _ ↦ mem_balancedVertexCover_iff
    rw [hset]
    refine isVerifier_subsetVerifier
      (fun G ↦ by
        have := G.length_vertices_le_encGraph
        simpa [Polynomial.eval_X] using this)
      fun G l hl _ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, VertexCover.isCover_eq_true_iff,
      List.mem_toFinset, List.toFinset_card_of_nodup hl, Graph.length_distinctVertices, and_comm]

/-- `EvenBalancedVertexCover` belongs to `NP`. -/
theorem evenBalancedVertexCover_mem_NP : EvenBalancedVertexCover ∈ NP encGraph := by
  refine ⟨Polynomial.X, evenBvcVerifier, ?_, ?_⟩
  · refine computableInPolyTime_subsetVerifier (encγ := encNat) (by fun_prop) ?_
    have h2s : ComputableInPolyTime (fun y : Graph × List ℕ ↦ 2 * y.2.length)
        (encPair encGraph (encList encNat)) encUnary :=
      unary_mul' (const 2) ((length_list encNat).comp (snd _ _))
    have hn : ComputableInPolyTime (fun y : Graph × List ℕ ↦ y.1.distinctVertices.length)
        (encPair encGraph (encList encNat)) encUnary :=
      (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
    have hev : ComputableInPolyTime
        (fun y : Graph × List ℕ ↦ isEvenUnary y.1.distinctVertices.length)
        (encPair encGraph (encList encNat)) encBool :=
      computableInPolyTime_isEvenUnary.comp hn
    exact bool_and.comp
      ((bool_and.comp (hev.prod (unary_le.comp (h2s.prod hn)))).prod
        VertexCover.computableInPolyTime_isCover)
  · have hset : EvenBalancedVertexCover =
        {G | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
          Even G.vertices.toFinset.card ∧
          2 * S.card ≤ G.vertices.toFinset.card ∧
          (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)} := by
      ext G
      simp only [EvenBalancedVertexCover, Set.mem_ofPred_eq, mem_balancedVertexCover_iff]
      constructor
      · rintro ⟨hev, S, hSV, hcov, hcard⟩; exact ⟨S, hSV, hev, hcard, hcov⟩
      · rintro ⟨S, hSV, hev, hcard, hcov⟩; exact ⟨hev, S, hSV, hcov, hcard⟩
    rw [hset]
    refine isVerifier_subsetVerifier
      (fun G ↦ by
        have := G.length_vertices_le_encGraph
        simpa [Polynomial.eval_X] using this)
      fun G l hl _ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, isEvenUnary_eq_true_iff,
      VertexCover.isCover_eq_true_iff, List.mem_toFinset, List.toFinset_card_of_nodup hl,
      Graph.length_distinctVertices, and_assoc]

/-- **`BalancedVertexCover` is `NP`-complete** (Conitzer and Sandholm 2006, Lemma 1; cited at
`main.tex:318`). -/
theorem balancedVertexCover_npComplete : NPComplete encGraph BalancedVertexCover :=
  ⟨balancedVertexCover_mem_NP, balancedVertexCover_npHard⟩

/-- **`EvenBalancedVertexCover` is `NP`-complete**: `BalancedVertexCover` remains `NP`-complete
when restricted to graphs with an even number of vertices. -/
theorem evenBalancedVertexCover_npComplete : NPComplete encGraph EvenBalancedVertexCover :=
  ⟨evenBalancedVertexCover_mem_NP, evenBalancedVertexCover_npHard⟩

end Papers.arxiv_2607_18220
