module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Václav Blažej, Jadwiga
   Czyżewska, Michał Pilipczuk, Evangelos Protopapas, "A coarse block-cut tree theorem",
   arXiv:2607.07111v1, https://arxiv.org/abs/2607.07111. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07111.BlockTree

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# The $d$-Coarse Block-Cut Tree Decomposition

This module formalizes the construction and structural validity of the $d$-coarse block-cut tree
decomposition `(T^d_L, β^d_L)` from Section 3 of *A coarse block-cut tree theorem*
(`arXiv:2607.07111v1`), under standard Lean axioms:

1. **Coarse block-cut nodes, tree, and bags**: `Papers.arxiv_2607_07111.CoarseBlockCutNode`,
   `Papers.arxiv_2607_07111.coarseBlockCutTree`, `Papers.arxiv_2607_07111.coarseBlockCutBag`,
   and constructor `@[simp]` characterizations.
2. **Valid tree decomposition and adhesion diameter bound (`obs_valid_decomposition`)**:
   proves that `coarseBlockCutTree G r d` is a tree, `(coarseBlockCutTree G r d,
   coarseBlockCutBag G r d)` is a tree decomposition of `G`, and every adhesion set is contained
   in a `d`-compact block and therefore has extended and `ℕ`-valued weak diameter at most `d`
   (`Papers.arxiv_2607_07111.obs_valid_decomposition`,
   `Papers.arxiv_2607_07111.weakDiam_adhesionSet_le`).
3. **Internal blocks on common-bag tree paths**:
   `Papers.arxiv_2607_07111.isWideBlock_of_mem_internal_path`, showing that every internal block
   on the unique `blockOf G r u`–`blockOf G r v` path in `blockTree G r` is `d`-wide whenever `u`
   and `v` share a bag of `(coarseBlockCutTree G r d, coarseBlockCutBag G r d)`.

## Source correspondence

Corresponds to `notes.tex` (`\label{obs:valid_decomposition}`,
Section 3, lines 48–85).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

section CoarseBlockCutTree

variable {V : Type*}

/-- Nodes of the `d`-coarse block-cut tree of `G` rooted at `r`:
1. `compact B hB` for each `d`-compact block `B`;
2. `edge e he hc` for each edge `e` of `blockTree G r` joining two `d`-compact blocks;
3. `wideComp C` for each connected component `C` of the `d`-wide subgraph of `blockTree G r`. -/
inductive CoarseBlockCutNode (G : SimpleGraph V) (r : V) (d : ℕ) : Type _
  | compact (B : Block G r) (hB : IsCompactBlock G r d B) : CoarseBlockCutNode G r d
  | edge (e : Sym2 (Block G r)) (he : e ∈ (blockTree G r).edgeSet)
      (hc : ∀ B ∈ e, IsCompactBlock G r d B) : CoarseBlockCutNode G r d
  | wideComp
      (C : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent) :
      CoarseBlockCutNode G r d

/-- The `d`-coarse block-cut tree `coarseBlockCutTree G r d` on `CoarseBlockCutNode G r d`. -/
def coarseBlockCutTree (G : SimpleGraph V) (r : V) (d : ℕ) :
    SimpleGraph (CoarseBlockCutNode G r d) where
  Adj
    | .compact B _, .edge e _ _ => B ∈ e
    | .edge e _ _, .compact B _ => B ∈ e
    | .compact B _, .wideComp C =>
        ∃ B' : Block G r, ∃ h : IsWideBlock G r d B',
          ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk ⟨B', h⟩ = C ∧
            (blockTree G r).Adj B B'
    | .wideComp C, .compact B _ =>
        ∃ B' : Block G r, ∃ h : IsWideBlock G r d B',
          ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk ⟨B', h⟩ = C ∧
            (blockTree G r).Adj B B'
    | _, _ => False
  symm := { symm := fun x y h ↦ by cases x <;> cases y <;> simp_all }
  loopless := { irrefl := fun x h ↦ by cases x <;> simp at h }

/-- The bag `coarseBlockCutBag G r d x` assigned to node `x` of `coarseBlockCutTree G r d`. -/
def coarseBlockCutBag (G : SimpleGraph V) (r : V) (d : ℕ) :
    CoarseBlockCutNode G r d → Set V
  | .compact B _ => blockSupport G r B
  | .edge e _ _ => ⋃ B ∈ e, blockSupport G r B
  | .wideComp C =>
      (⋃ B ∈ {B : Block G r | ∃ h : IsWideBlock G r d B,
          ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk ⟨B, h⟩ = C},
        blockSupport G r B) ∪
      (⋃ B ∈ {B : Block G r | IsCompactBlock G r d B ∧ ∃ B' : Block G r,
          ∃ h : IsWideBlock G r d B',
            ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk
              ⟨B', h⟩ = C ∧ (blockTree G r).Adj B B'},
        blockSupport G r B)

/-- Compact block nodes are pairwise nonadjacent in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_not_adj_compact_compact {G : SimpleGraph V} {r : V} {d : ℕ}
    (B₁ : Block G r) (h₁ : IsCompactBlock G r d B₁) (B₂ : Block G r)
    (h₂ : IsCompactBlock G r d B₂) :
    ¬ (coarseBlockCutTree G r d).Adj (.compact B₁ h₁) (.compact B₂ h₂) := id

/-- Adjacency between a compact block node and a compact–compact edge node in
`coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_adj_compact_edge {G : SimpleGraph V} {r : V} {d : ℕ}
    (B : Block G r) (hB : IsCompactBlock G r d B) (e : Sym2 (Block G r))
    (he : e ∈ (blockTree G r).edgeSet) (hc : ∀ B' ∈ e, IsCompactBlock G r d B') :
    (coarseBlockCutTree G r d).Adj (.compact B hB) (.edge e he hc) ↔ B ∈ e := Iff.rfl

/-- Adjacency between a compact–compact edge node and a compact block node in
`coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_adj_edge_compact {G : SimpleGraph V} {r : V} {d : ℕ}
    (e : Sym2 (Block G r)) (he : e ∈ (blockTree G r).edgeSet)
    (hc : ∀ B' ∈ e, IsCompactBlock G r d B') (B : Block G r) (hB : IsCompactBlock G r d B) :
    (coarseBlockCutTree G r d).Adj (.edge e he hc) (.compact B hB) ↔ B ∈ e := Iff.rfl

/-- Adjacency between a compact block node and a wide-component node in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_adj_compact_wideComp {G : SimpleGraph V} {r : V} {d : ℕ}
    (B : Block G r) (hB : IsCompactBlock G r d B)
    (C : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent) :
    (coarseBlockCutTree G r d).Adj (.compact B hB) (.wideComp C) ↔
      ∃ B' : Block G r, ∃ h : IsWideBlock G r d B',
        ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk ⟨B', h⟩ = C ∧
          (blockTree G r).Adj B B' := Iff.rfl

/-- Wide-component nodes are pairwise nonadjacent in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_not_adj_wideComp_wideComp {G : SimpleGraph V} {r : V} {d : ℕ}
    (C₁ C₂ : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent) :
    ¬ (coarseBlockCutTree G r d).Adj (.wideComp C₁) (.wideComp C₂) := id

/-- Wide-component nodes and edge nodes are nonadjacent in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_not_adj_wideComp_edge {G : SimpleGraph V} {r : V} {d : ℕ}
    (C : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent)
    (e : Sym2 (Block G r)) (he : e ∈ (blockTree G r).edgeSet)
    (hc : ∀ B' ∈ e, IsCompactBlock G r d B') :
    ¬ (coarseBlockCutTree G r d).Adj (.wideComp C) (.edge e he hc) := id

/-- Edge nodes and wide-component nodes are nonadjacent in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_not_adj_edge_wideComp {G : SimpleGraph V} {r : V} {d : ℕ}
    (e : Sym2 (Block G r)) (he : e ∈ (blockTree G r).edgeSet)
    (hc : ∀ B' ∈ e, IsCompactBlock G r d B')
    (C : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent) :
    ¬ (coarseBlockCutTree G r d).Adj (.edge e he hc) (.wideComp C) := id

/-- Edge nodes are pairwise nonadjacent in `coarseBlockCutTree`. -/
@[simp] lemma coarseBlockCutTree_not_adj_edge_edge {G : SimpleGraph V} {r : V} {d : ℕ}
    (e₁ : Sym2 (Block G r)) (he₁ : e₁ ∈ (blockTree G r).edgeSet)
    (hc₁ : ∀ B' ∈ e₁, IsCompactBlock G r d B')
    (e₂ : Sym2 (Block G r)) (he₂ : e₂ ∈ (blockTree G r).edgeSet)
    (hc₂ : ∀ B' ∈ e₂, IsCompactBlock G r d B') :
    ¬ (coarseBlockCutTree G r d).Adj (.edge e₁ he₁ hc₁) (.edge e₂ he₂ hc₂) := id

/-- Bag of a compact block node in `coarseBlockCutBag`. -/
@[simp] lemma coarseBlockCutBag_compact {G : SimpleGraph V} {r : V} {d : ℕ}
    (B : Block G r) (hB : IsCompactBlock G r d B) :
    coarseBlockCutBag G r d (.compact B hB) = blockSupport G r B := rfl

/-- Bag of a compact–compact edge node in `coarseBlockCutBag`. -/
@[simp] lemma coarseBlockCutBag_edge {G : SimpleGraph V} {r : V} {d : ℕ}
    (e : Sym2 (Block G r)) (he : e ∈ (blockTree G r).edgeSet)
    (hc : ∀ B' ∈ e, IsCompactBlock G r d B') :
    coarseBlockCutBag G r d (.edge e he hc) = ⋃ B ∈ e, blockSupport G r B := rfl

/-- Bag of a wide-component node in `coarseBlockCutBag`. -/
@[simp] lemma coarseBlockCutBag_wideComp {G : SimpleGraph V} {r : V} {d : ℕ}
    (C : ((blockTree G r).induce {B : Block G r | IsWideBlock G r d B}).ConnectedComponent) :
    coarseBlockCutBag G r d (.wideComp C) =
      (⋃ B ∈ {B : Block G r | ∃ h : IsWideBlock G r d B,
          ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk ⟨B, h⟩ = C},
        blockSupport G r B) ∪
      (⋃ B ∈ {B : Block G r | IsCompactBlock G r d B ∧ ∃ B' : Block G r,
          ∃ h : IsWideBlock G r d B',
            ((blockTree G r).induce {B | IsWideBlock G r d B}).connectedComponentMk
              ⟨B', h⟩ = C ∧ (blockTree G r).Adj B B'},
        blockSupport G r B) := rfl

private abbrev wideSubgraph (G : SimpleGraph V) (r : V) (d : ℕ) :
    SimpleGraph {B : Block G r | IsWideBlock G r d B} :=
  (blockTree G r).induce {B : Block G r | IsWideBlock G r d B}

private def nodeBlocks {G : SimpleGraph V} {r : V} {d : ℕ} :
    CoarseBlockCutNode G r d → Set (Block G r)
  | .compact B _ => {B}
  | .edge e _ _ => {B : Block G r | B ∈ e}
  | .wideComp C =>
      {B : Block G r | ∃ h : IsWideBlock G r d B,
        (wideSubgraph G r d).connectedComponentMk ⟨B, h⟩ = C} ∪
      {B : Block G r | IsCompactBlock G r d B ∧ ∃ B' : Block G r,
        ∃ h : IsWideBlock G r d B',
          (wideSubgraph G r d).connectedComponentMk ⟨B', h⟩ = C ∧
            (blockTree G r).Adj B B'}

private lemma coarseBlockCutBag_eq_biUnion {G : SimpleGraph V} {r : V} {d : ℕ}
    (x : CoarseBlockCutNode G r d) :
    coarseBlockCutBag G r d x = ⋃ B ∈ nodeBlocks x, blockSupport G r B := by
  cases x with
  | compact _ _ | edge _ _ _ => simp [coarseBlockCutBag, nodeBlocks]
  | wideComp _ =>
    dsimp only [coarseBlockCutBag, nodeBlocks]
    rw [Set.biUnion_union]

private lemma mem_coarseBlockCutBag_iff {G : SimpleGraph V} {r : V} {d : ℕ}
    {x : CoarseBlockCutNode G r d} {v : V} :
    v ∈ coarseBlockCutBag G r d x ↔ blockOf G r v ∈ nodeBlocks x := by
  rw [coarseBlockCutBag_eq_biUnion, Set.mem_iUnion₂]
  exact ⟨fun ⟨B, hB, hv⟩ ↦ (mem_blockSupport_iff.mp hv) ▸ hB, fun h ↦ ⟨blockOf G r v, h, rfl⟩⟩

private lemma eq_of_blockTree_adj_le {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B B₁ B₂ : Block G r} (h₁ : (blockTree G r).Adj B B₁) (h₂ : (blockTree G r).Adj B B₂)
    (hl₁ : blockLayer G r B₁ ≤ blockLayer G r B)
    (hl₂ : blockLayer G r B₂ ≤ blockLayer G r B) : B₁ = B₂ := by
  rcases (blockTree_adj_iff_parent hconn).mp h₁ with ⟨_, rfl⟩ | ⟨hne₁, rfl⟩
  · rcases (blockTree_adj_iff_parent hconn).mp h₂ with ⟨_, rfl⟩ | ⟨hne₂, rfl⟩
    · rfl
    · have := blockLayer_parentBlock hconn hne₂
      have hpos : 0 < blockLayer G r B₂ :=
        Nat.pos_of_ne_zero fun h0 ↦ hne₂ (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
      omega
  · have := blockLayer_parentBlock hconn hne₁
    have hpos : 0 < blockLayer G r B₁ :=
      Nat.pos_of_ne_zero fun h0 ↦ hne₁ (eq_rootBlock_of_blockLayer_eq_zero hconn h0)
    omega

private lemma internal_lt_max_of_isPath {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B₁ B₂ : Block G r} {p : (blockTree G r).Walk B₁ B₂} (hp : p.IsPath)
    {k : ℕ} (hk0 : 0 < k) (hklen : k < p.length) :
    blockLayer G r (p.getVert k) < max (blockLayer G r B₁) (blockLayer G r B₂) := by
  by_contra hle
  push Not at hle
  let S : Finset ℕ := Finset.range (p.length + 1)
  have h0S : 0 ∈ S := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  obtain ⟨m, hmS, hm_max⟩ :=
    S.exists_max_image (fun i ↦ blockLayer G r (p.getVert i)) ⟨0, h0S⟩
  have hm_le : m ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmS)
  have hex_int : ∃ n : ℕ, 0 < n ∧ n < p.length ∧
      ∀ i ≤ p.length, blockLayer G r (p.getVert i) ≤ blockLayer G r (p.getVert n) := by
    by_cases hm0 : m = 0
    · refine ⟨k, hk0, hklen, fun i hi ↦ (hm_max i (Finset.mem_range.mpr (by omega))).trans ?_⟩
      rw [hm0, Walk.getVert_zero]
      exact (le_max_left _ _).trans hle
    · by_cases hmlen : m = p.length
      · refine ⟨k, hk0, hklen, fun i hi ↦ (hm_max i (Finset.mem_range.mpr (by omega))).trans ?_⟩
        rw [hmlen, Walk.getVert_length]
        exact (le_max_right _ _).trans hle
      · exact ⟨m, Nat.pos_of_ne_zero hm0, Nat.lt_of_le_of_ne hm_le hmlen,
          fun i hi ↦ hm_max i (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨n, hn0, hnlen, hn_max⟩ := hex_int
  have hadj1 : (blockTree G r).Adj (p.getVert n) (p.getVert (n - 1)) := by
    have h := p.adj_getVert_succ (by omega : n - 1 < p.length)
    rw [show (n - 1) + 1 = n by omega] at h
    exact h.symm
  have hadj2 : (blockTree G r).Adj (p.getVert n) (p.getVert (n + 1)) :=
    p.adj_getVert_succ hnlen
  have heq : p.getVert (n - 1) = p.getVert (n + 1) :=
    eq_of_blockTree_adj_le hconn hadj1 hadj2 (hn_max (n - 1) (by omega))
      (hn_max (n + 1) (by omega))
  have hinj := hp.getVert_injOn (by omega : n - 1 ≤ p.length) (by omega : n + 1 ≤ p.length) heq
  omega

private lemma lt_blockLayer_of_isPath_ge {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {B₁ B₂ : Block G r} {p : (blockTree G r).Walk B₁ B₂} (hp : p.IsPath)
    (hne : B₁ ≠ B₂) (hge : ∀ B ∈ p.support, blockLayer G r B₁ ≤ blockLayer G r B) :
    blockLayer G r B₁ < blockLayer G r B₂ := by
  rcases Nat.lt_trichotomy p.length 1 with h0 | h1 | hgt
  · exact absurd (Walk.eq_of_length_eq_zero (p := p) (by omega)) hne
  · have hadj : (blockTree G r).Adj B₁ B₂ := by
      have h := p.adj_getVert_succ (by omega : 0 < p.length)
      rwa [Walk.getVert_zero, show 0 + 1 = p.length by omega, Walk.getVert_length] at h
    have h2 := hge B₂ p.end_mem_support
    rcases blockLayer_diff_eq_one_of_blockTree_adj hadj with h | h <;> omega
  · have hadj : (blockTree G r).Adj B₁ (p.getVert 1) := by
      have h := p.adj_getVert_succ (by omega : 0 < p.length)
      rwa [Walk.getVert_zero, zero_add] at h
    have h1_ge := hge (p.getVert 1) (p.getVert_mem_support 1)
    have h1_eq : blockLayer G r (p.getVert 1) = blockLayer G r B₁ + 1 := by
      rcases blockLayer_diff_eq_one_of_blockTree_adj hadj with h | h <;> omega
    have hlt := internal_lt_max_of_isPath hconn hp (by omega : 0 < 1) hgt
    omega

private lemma exists_wideLayer {G : SimpleGraph V} {r : V} {d : ℕ}
    (C : (wideSubgraph G r d).ConnectedComponent) :
    ∃ n : ℕ, ∃ B : Block G r, ∃ h : IsWideBlock G r d B,
      (wideSubgraph G r d).connectedComponentMk ⟨B, h⟩ = C ∧ blockLayer G r B = n := by
  obtain ⟨⟨B, h⟩, hC⟩ := C.exists_rep
  exact ⟨blockLayer G r B, B, h, hC, rfl⟩

private noncomputable def wideCompMinLayer {G : SimpleGraph V} {r : V} {d : ℕ}
    (C : (wideSubgraph G r d).ConnectedComponent) : ℕ := by
  classical
  exact Nat.find (exists_wideLayer C)

private lemma wideCompMinLayer_spec {G : SimpleGraph V} (hconn : G.Connected) {r : V} {d : ℕ}
    (C : (wideSubgraph G r d).ConnectedComponent) :
    ∃ W₀ : Block G r, ∃ hW₀ : IsWideBlock G r d W₀,
      (wideSubgraph G r d).connectedComponentMk ⟨W₀, hW₀⟩ = C ∧
      blockLayer G r W₀ = wideCompMinLayer C ∧
      ∀ W : Block G r, ∀ hW : IsWideBlock G r d W,
        (wideSubgraph G r d).connectedComponentMk ⟨W, hW⟩ = C →
        wideCompMinLayer C ≤ blockLayer G r W ∧
        (W ≠ W₀ → wideCompMinLayer C < blockLayer G r W) := by
  classical
  have hdef : wideCompMinLayer C = Nat.find (exists_wideLayer C) := rfl
  obtain ⟨W₀, hW₀, hC₀, hL₀⟩ := Nat.find_spec (exists_wideLayer C)
  rw [← hdef] at hL₀
  refine ⟨W₀, hW₀, hC₀, hL₀, fun W hW hC ↦ ?_⟩
  have hle : wideCompMinLayer C ≤ blockLayer G r W := by
    rw [hdef]
    exact Nat.find_min' (exists_wideLayer C) ⟨W, hW, hC, rfl⟩
  refine ⟨hle, fun hne ↦ ?_⟩
  obtain ⟨q, hq⟩ := (ConnectedComponent.eq.mp (hC₀.trans hC.symm)).exists_isPath
  let ι : wideSubgraph G r d ↪g blockTree G r := SimpleGraph.Embedding.induce _
  have hge : ∀ B ∈ (q.map ι.toHom).support, blockLayer G r W₀ ≤ blockLayer G r B := by
    intro B hB
    rw [Walk.support_map, List.mem_map] at hB
    obtain ⟨z, hz, rfl⟩ := hB
    have hcz : (wideSubgraph G r d).connectedComponentMk z = C :=
      (ConnectedComponent.eq.mpr (q.reachable_of_mem_support q.start_mem_support hz)).symm.trans hC₀
    rw [hL₀, hdef]
    exact Nat.find_min' (exists_wideLayer C) ⟨z.1, z.2, hcz, rfl⟩
  have hlt := lt_blockLayer_of_isPath_ge hconn (hq.map ι.injective) hne.symm hge
  change blockLayer G r W₀ < blockLayer G r W at hlt
  omega

private lemma wideComp_compact_neighbor_aux {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {d : ℕ} {C : (wideSubgraph G r d).ConnectedComponent}
    {W₀ W B : Block G r} (hW₀ : IsWideBlock G r d W₀) (hB : IsCompactBlock G r d B)
    (hW : IsWideBlock G r d W) (hC₀ : (wideSubgraph G r d).connectedComponentMk ⟨W₀, hW₀⟩ = C)
    (hC : (wideSubgraph G r d).connectedComponentMk ⟨W, hW⟩ = C)
    (hadj : (blockTree G r).Adj B W) (hne : W ≠ W₀) :
    blockLayer G r W < max (blockLayer G r W₀) (blockLayer G r B) := by
  classical
  obtain ⟨q, hq⟩ := (ConnectedComponent.eq.mp (hC₀.trans hC.symm)).exists_isPath
  let ι : wideSubgraph G r d ↪g blockTree G r := SimpleGraph.Embedding.induce _
  let q' : (blockTree G r).Walk W₀ W := q.map ι.toHom
  have hB_notMem : B ∉ q'.support := by
    change B ∉ (q.map ι.toHom).support
    rw [Walk.support_map, List.mem_map]
    rintro ⟨z, _, rfl⟩
    exact z.2 hB
  have hpath : (q'.concat hadj.symm).IsPath := (hq.map ι.injective).concat hB_notMem hadj.symm
  have hq'_pos : 0 < q'.length := by
    by_contra h0
    exact hne (Walk.eq_of_length_eq_zero (p := q') (by omega)).symm
  have hlt := internal_lt_max_of_isPath hconn hpath hq'_pos (by rw [Walk.length_concat]; omega)
  have hget : (q'.concat hadj.symm).getVert q'.length = W := by
    rw [Walk.concat_eq_append, Walk.getVert_append]
    split_ifs <;> simp_all
  rwa [hget] at hlt

private lemma wideComp_compact_neighbor_le {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {d : ℕ} {C : (wideSubgraph G r d).ConnectedComponent}
    {B W : Block G r} (hB : IsCompactBlock G r d B) (hW : IsWideBlock G r d W)
    (hC : (wideSubgraph G r d).connectedComponentMk ⟨W, hW⟩ = C)
    (hadj : (blockTree G r).Adj B W) (hle : blockLayer G r B ≤ wideCompMinLayer C) :
    B = parentBlock G hconn r (Classical.choose (wideCompMinLayer_spec hconn C)) := by
  set W₀ := Classical.choose (wideCompMinLayer_spec hconn C)
  obtain ⟨hW₀, hC₀, hL₀, hmin⟩ := Classical.choose_spec (wideCompMinLayer_spec hconn C)
  have hL₀' : blockLayer G r W₀ = wideCompMinLayer C := hL₀
  have hWW₀ : W = W₀ := by
    by_contra hne
    have hltW := (hmin W hW hC).2 hne
    have hlt := wideComp_compact_neighbor_aux hconn hW₀ hB hW hC₀ hC hadj hne
    omega
  subst hWW₀
  have hdiff := blockLayer_diff_eq_one_of_blockTree_adj hadj
  exact (parentBlock_eq_of_adj hconn hadj.symm (by omega)).symm

private lemma wideComp_compact_neighbor_gt {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {d : ℕ} {C : (wideSubgraph G r d).ConnectedComponent}
    {B W : Block G r} (hB : IsCompactBlock G r d B) (hW : IsWideBlock G r d W)
    (hC : (wideSubgraph G r d).connectedComponentMk ⟨W, hW⟩ = C)
    (hadj : (blockTree G r).Adj B W) (hlt : wideCompMinLayer C < blockLayer G r B) :
    blockLayer G r W ≤ blockLayer G r B := by
  by_contra hgt
  push Not at hgt
  obtain ⟨W₀, hW₀, hC₀, hL₀, _⟩ := wideCompMinLayer_spec hconn C
  have hne : W ≠ W₀ := by rintro rfl; omega
  have hlt_max := wideComp_compact_neighbor_aux hconn hW₀ hB hW hC₀ hC hadj hne
  omega

private noncomputable def edgeMinLayer (G : SimpleGraph V) (r : V) : Sym2 (Block G r) → ℕ :=
  Sym2.lift ⟨fun B₁ B₂ ↦ min (blockLayer G r B₁) (blockLayer G r B₂), fun _ _ ↦ min_comm _ _⟩

private noncomputable def nodeHeight (G : SimpleGraph V) (r : V) (d : ℕ) :
    CoarseBlockCutNode G r d → ℕ
  | .compact B _ => 2 * blockLayer G r B
  | .edge e _ _ => 2 * edgeMinLayer G r e + 1
  | .wideComp C => 2 * wideCompMinLayer C + 1

private lemma eq_of_coarseBlockCutTree_adj_le {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} {d : ℕ} {x y₁ y₂ : CoarseBlockCutNode G r d}
    (h₁ : (coarseBlockCutTree G r d).Adj x y₁) (h₂ : (coarseBlockCutTree G r d).Adj x y₂)
    (hl₁ : nodeHeight G r d y₁ ≤ nodeHeight G r d x)
    (hl₂ : nodeHeight G r d y₂ ≤ nodeHeight G r d x) : y₁ = y₂ := by
  cases x with
  | compact B hB =>
    have extract : ∀ y : CoarseBlockCutNode G r d,
        (coarseBlockCutTree G r d).Adj (.compact B hB) y →
        nodeHeight G r d y ≤ nodeHeight G r d (.compact B hB) →
        ∃ N : Block G r, (blockTree G r).Adj B N ∧ blockLayer G r N ≤ blockLayer G r B ∧
          ((∃ he hc, y = .edge s(B, N) he hc) ∨
            (∃ C : (wideSubgraph G r d).ConnectedComponent, ∃ hN : IsWideBlock G r d N,
              (wideSubgraph G r d).connectedComponentMk ⟨N, hN⟩ = C ∧ y = .wideComp C)) := by
      intro y hy hly
      cases y with
      | compact B' hB' => exact False.elim hy
      | edge e he hc =>
        induction e using Sym2.ind with
        | _ A₁ A₂ =>
          have hadjA : (blockTree G r).Adj A₁ A₂ := he
          simp only [coarseBlockCutTree, Sym2.mem_iff] at hy
          simp only [nodeHeight, edgeMinLayer, Sym2.lift_mk] at hly
          rcases hy with rfl | rfl
          · refine ⟨A₂, hadjA, by omega, Or.inl ⟨he, hc, rfl⟩⟩
          · refine ⟨A₁, hadjA.symm, by omega, Or.inl ⟨?_, ?_, ?_⟩⟩
            · rw [Sym2.eq_swap]; exact he
            · intro Z hZ; rw [Sym2.eq_swap] at hZ; exact hc Z hZ
            · congr 1; exact Sym2.eq_swap
      | wideComp C =>
        obtain ⟨W, hW, hC, hadjW⟩ := hy
        simp only [nodeHeight] at hly
        exact ⟨W, hadjW, wideComp_compact_neighbor_gt hconn hB hW hC hadjW (by omega),
          Or.inr ⟨C, hW, hC, rfl⟩⟩
    obtain ⟨N₁, hadj₁, hle₁, tag₁⟩ := extract y₁ h₁ hl₁
    obtain ⟨N₂, hadj₂, hle₂, tag₂⟩ := extract y₂ h₂ hl₂
    have hN : N₁ = N₂ := eq_of_blockTree_adj_le hconn hadj₁ hadj₂ hle₁ hle₂
    rcases tag₁ with ⟨he₁, hc₁, rfl⟩ | ⟨C₁, hW₁, hC₁, rfl⟩ <;>
      rcases tag₂ with ⟨he₂, hc₂, rfl⟩ | ⟨C₂, hW₂, hC₂, rfl⟩
    · subst hN; rfl
    · subst hN; exact False.elim (hW₂ (hc₁ N₁ (by simp)))
    · subst hN; exact False.elim (hW₁ (hc₂ N₁ (by simp)))
    · subst hN; congr 1; exact hC₁.symm.trans hC₂
  | edge e he hc =>
    induction e using Sym2.ind with
    | _ A₁ A₂ =>
      have hadjA : (blockTree G r).Adj A₁ A₂ := he
      have hdiff := blockLayer_diff_eq_one_of_blockTree_adj hadjA
      cases y₁ with
      | edge _ _ _ => exact False.elim h₁
      | wideComp _ => exact False.elim h₁
      | compact B₁ hB₁ =>
        cases y₂ with
        | edge _ _ _ => exact False.elim h₂
        | wideComp _ => exact False.elim h₂
        | compact B₂ hB₂ =>
          simp only [coarseBlockCutTree, Sym2.mem_iff] at h₁ h₂
          simp only [nodeHeight, edgeMinLayer, Sym2.lift_mk] at hl₁ hl₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> first | rfl | (exfalso; omega)
  | wideComp C =>
    cases y₁ with
    | edge _ _ _ => exact False.elim h₁
    | wideComp _ => exact False.elim h₁
    | compact B₁ hB₁ =>
      cases y₂ with
      | edge _ _ _ => exact False.elim h₂
      | wideComp _ => exact False.elim h₂
      | compact B₂ hB₂ =>
        obtain ⟨W₁, hW₁, hC₁, hadj₁⟩ := h₁
        obtain ⟨W₂, hW₂, hC₂, hadj₂⟩ := h₂
        simp only [nodeHeight] at hl₁ hl₂
        have hb₁ := wideComp_compact_neighbor_le hconn hB₁ hW₁ hC₁ hadj₁ (by omega)
        have hb₂ := wideComp_compact_neighbor_le hconn hB₂ hW₂ hC₂ hadj₂ (by omega)
        have heqB := hb₁.trans hb₂.symm
        subst heqB; rfl

private lemma coarseBlockCutTree_isTree (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    (d : ℕ) : (coarseBlockCutTree G r d).IsTree := by
  classical
  refine ⟨?_, SimpleGraph.isAcyclic_of_forall_adj_le_eq (nodeHeight G r d)
    (fun _ _ _ h₁ h₂ hl₁ hl₂ ↦ eq_of_coarseBlockCutTree_adj_le hconn h₁ h₂ hl₁ hl₂)⟩
  let nodeOfBlock : Block G r → CoarseBlockCutNode G r d := fun B ↦
    if h : IsCompactBlock G r d B then .compact B h
    else .wideComp ((wideSubgraph G r d).connectedComponentMk ⟨B, h⟩)
  have hnode_c : ∀ {B} (h : IsCompactBlock G r d B), nodeOfBlock B = .compact B h := fun h ↦ by
    simp only [nodeOfBlock]
    split_ifs
    rfl
  have hnode_w : ∀ {B} (h : IsWideBlock G r d B),
      nodeOfBlock B = .wideComp ((wideSubgraph G r d).connectedComponentMk ⟨B, h⟩) :=
    fun h ↦ by
      simp only [nodeOfBlock]
      split_ifs with hc
      · exact False.elim (h hc)
      · rfl
  have hstep : ∀ {B₁ B₂ : Block G r}, (blockTree G r).Adj B₁ B₂ →
      (coarseBlockCutTree G r d).Reachable (nodeOfBlock B₁) (nodeOfBlock B₂) := by
    intro B₁ B₂ hadj
    by_cases h₁ : IsCompactBlock G r d B₁ <;> by_cases h₂ : IsCompactBlock G r d B₂
    · rw [hnode_c h₁, hnode_c h₂]
      let e : Sym2 (Block G r) := s(B₁, B₂)
      have hc : ∀ B ∈ e, IsCompactBlock G r d B := fun B hB ↦ by
        rcases Sym2.mem_iff.mp hB with rfl | rfl <;> assumption
      have hadj1 : (coarseBlockCutTree G r d).Adj (.compact B₁ h₁) (.edge e hadj hc) :=
        Sym2.mem_mk_left B₁ B₂
      have hadj2 : (coarseBlockCutTree G r d).Adj (.edge e hadj hc) (.compact B₂ h₂) :=
        Sym2.mem_mk_right B₁ B₂
      exact hadj1.reachable.trans hadj2.reachable
    · rw [hnode_c h₁, hnode_w h₂]
      exact Adj.reachable ⟨B₂, h₂, rfl, hadj⟩
    · rw [hnode_w h₁, hnode_c h₂]
      exact Adj.reachable ⟨B₁, h₁, rfl, hadj.symm⟩
    · rw [hnode_w h₁, hnode_w h₂]
      have hadjW : (wideSubgraph G r d).Adj ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ := hadj
      rw [ConnectedComponent.connectedComponentMk_eq_of_adj hadjW]
  have hblk_reach : ∀ B₁ B₂ : Block G r,
      (coarseBlockCutTree G r d).Reachable (nodeOfBlock B₁) (nodeOfBlock B₂) := by
    intro B₁ B₂
    obtain ⟨p⟩ := (blockTree_isTree G hconn r).connected B₁ B₂
    induction p with
    | nil => exact Reachable.rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hnode_reach : ∀ x : CoarseBlockCutNode G r d,
      ∃ B : Block G r, (coarseBlockCutTree G r d).Reachable x (nodeOfBlock B) := by
    intro x
    cases x with
    | compact B hB => exact ⟨B, by rw [hnode_c hB]⟩
    | edge e he hc =>
      induction e using Sym2.ind with
      | _ B₁ B₂ =>
        have h₁ := hc B₁ (Sym2.mem_mk_left B₁ B₂)
        have hadj : (coarseBlockCutTree G r d).Adj (.edge s(B₁, B₂) he hc) (.compact B₁ h₁) :=
          Sym2.mem_mk_left B₁ B₂
        exact ⟨B₁, by rw [hnode_c h₁]; exact hadj.reachable⟩
    | wideComp C =>
      obtain ⟨⟨B, hB⟩, hC⟩ := C.exists_rep
      have hC' : (wideSubgraph G r d).connectedComponentMk ⟨B, hB⟩ = C := hC
      exact ⟨B, by rw [hnode_w hB, hC']⟩
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_,
    ⟨.compact (rootBlock G r) (isCompactBlock_rootBlock G hconn r d)⟩⟩
  obtain ⟨Bx, hx⟩ := hnode_reach x
  obtain ⟨By, hy⟩ := hnode_reach y
  exact hx.trans ((hblk_reach Bx By).trans hy.symm)

/-- `(coarseBlockCutTree G r d, coarseBlockCutBag G r d)` is a valid tree decomposition of `G`,
and every adhesion set has extended weak diameter at most `d`. -/
theorem obs_valid_decomposition (G : SimpleGraph V) (hconn : G.Connected) (r : V) (d : ℕ) :
    G.IsTreeDecomposition (coarseBlockCutTree G r d) (coarseBlockCutBag G r d) ∧
      ∀ ⦃x y : CoarseBlockCutNode G r d⦄, (coarseBlockCutTree G r d).Adj x y →
        weakEdiam G (adhesionSet (coarseBlockCutBag G r d) s(x, y)) ≤ d := by
  refine ⟨⟨coarseBlockCutTree_isTree G hconn r d, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, mem_coarseBlockCutBag_iff, Set.mem_univ, iff_true]
    by_cases h : IsCompactBlock G r d (blockOf G r v)
    · exact ⟨.compact (blockOf G r v) h, rfl⟩
    · exact ⟨.wideComp ((wideSubgraph G r d).connectedComponentMk ⟨blockOf G r v, h⟩),
        Or.inl ⟨h, rfl⟩⟩
  · intro u v hadj
    by_cases heq : blockOf G r u = blockOf G r v
    · by_cases h : IsCompactBlock G r d (blockOf G r u)
      · refine ⟨.compact (blockOf G r u) h, mem_coarseBlockCutBag_iff.mpr rfl,
          mem_coarseBlockCutBag_iff.mpr heq.symm⟩
      · refine ⟨.wideComp ((wideSubgraph G r d).connectedComponentMk ⟨blockOf G r u, h⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inl ⟨h, rfl⟩), ?_⟩
        rw [mem_coarseBlockCutBag_iff, ← heq]
        exact Or.inl ⟨h, rfl⟩
    · have hadj_blk : (blockTree G r).Adj (blockOf G r u) (blockOf G r v) :=
        ⟨heq, u, rfl, v, rfl, hadj⟩
      by_cases hu : IsCompactBlock G r d (blockOf G r u) <;>
        by_cases hv : IsCompactBlock G r d (blockOf G r v)
      · let e : Sym2 (Block G r) := s(blockOf G r u, blockOf G r v)
        have hc : ∀ B ∈ e, IsCompactBlock G r d B := fun B hB ↦ by
          rcases Sym2.mem_iff.mp hB with rfl | rfl <;> assumption
        refine ⟨.edge e hadj_blk hc, mem_coarseBlockCutBag_iff.mpr (Sym2.mem_mk_left _ _),
          mem_coarseBlockCutBag_iff.mpr (Sym2.mem_mk_right _ _)⟩
      · refine ⟨.wideComp ((wideSubgraph G r d).connectedComponentMk ⟨blockOf G r v, hv⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inr ⟨hu, blockOf G r v, hv, rfl, hadj_blk⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inl ⟨hv, rfl⟩)⟩
      · refine ⟨.wideComp ((wideSubgraph G r d).connectedComponentMk ⟨blockOf G r u, hu⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inl ⟨hu, rfl⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inr ⟨hv, blockOf G r u, hu, rfl, hadj_blk.symm⟩)⟩
      · have hadjW : (wideSubgraph G r d).Adj ⟨blockOf G r u, hu⟩ ⟨blockOf G r v, hv⟩ :=
          hadj_blk
        have hcomp : (wideSubgraph G r d).connectedComponentMk ⟨blockOf G r u, hu⟩ =
            (wideSubgraph G r d).connectedComponentMk ⟨blockOf G r v, hv⟩ :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hadjW
        refine ⟨.wideComp ((wideSubgraph G r d).connectedComponentMk ⟨blockOf G r u, hu⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inl ⟨hu, rfl⟩),
          mem_coarseBlockCutBag_iff.mpr (Or.inl ⟨hv, hcomp.symm⟩)⟩
  · intro v
    by_cases h : IsCompactBlock G r d (blockOf G r v)
    · have hroot_mem : (.compact (blockOf G r v) h : CoarseBlockCutNode G r d) ∈
          {x | v ∈ coarseBlockCutBag G r d x} :=
        (mem_coarseBlockCutBag_iff (x := .compact (blockOf G r v) h)).mpr (by simp [nodeBlocks])
      let rootNode : {x : CoarseBlockCutNode G r d | v ∈ coarseBlockCutBag G r d x} :=
        ⟨.compact (blockOf G r v) h, hroot_mem⟩
      have hsub : ∀ x : {x : CoarseBlockCutNode G r d | v ∈ coarseBlockCutBag G r d x},
          ((coarseBlockCutTree G r d).induce {x | v ∈ coarseBlockCutBag G r d x}).Reachable
            x rootNode := by
        rintro ⟨x, hx⟩
        change v ∈ coarseBlockCutBag G r d x at hx
        rw [mem_coarseBlockCutBag_iff] at hx
        cases x with
        | compact B' hB' =>
          simp only [nodeBlocks, Set.mem_singleton_iff] at hx
          subst hx; exact Reachable.rfl
        | edge e he hc => exact Adj.reachable hx
        | wideComp C =>
          rcases hx with ⟨hw, _⟩ | ⟨_, B', hB', hC, hadj⟩
          · exact False.elim (hw h)
          · exact Adj.reachable ⟨B', hB', hC, hadj⟩
      intro x y
      exact (hsub x).trans (hsub y).symm
    · have hsub : ∀ x y : {x : CoarseBlockCutNode G r d | v ∈ coarseBlockCutBag G r d x},
          x = y := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        change v ∈ coarseBlockCutBag G r d x at hx
        change v ∈ coarseBlockCutBag G r d y at hy
        rw [mem_coarseBlockCutBag_iff] at hx hy
        cases x with
        | compact B' hB' =>
          simp only [nodeBlocks, Set.mem_singleton_iff] at hx
          exact False.elim (h (hx ▸ hB'))
        | edge e he hc => exact False.elim (h (hc _ hx))
        | wideComp Cx =>
          rcases hx with ⟨_, rfl⟩ | ⟨hc, _⟩
          · cases y with
            | compact B' hB' =>
              simp only [nodeBlocks, Set.mem_singleton_iff] at hy
              exact False.elim (h (hy ▸ hB'))
            | edge e he hc => exact False.elim (h (hc _ hy))
            | wideComp Cy =>
              rcases hy with ⟨_, rfl⟩ | ⟨hc, _⟩
              · rfl
              · exact False.elim (h hc)
          · exact False.elim (h hc)
      intro x y
      rw [hsub x y]
  · intro x y hadj
    have hex : ∃ B : Block G r, IsCompactBlock G r d B ∧
        adhesionSet (coarseBlockCutBag G r d) s(x, y) ⊆ blockSupport G r B := by
      rw [adhesionSet_mk]
      cases x with
      | compact B hB => exact ⟨B, hB, fun _ hv ↦ hv.1⟩
      | edge _ _ _ =>
        cases y with
        | compact B hB => exact ⟨B, hB, fun _ hv ↦ hv.2⟩
        | edge _ _ _ => exact False.elim hadj
        | wideComp _ => exact False.elim hadj
      | wideComp _ =>
        cases y with
        | compact B hB => exact ⟨B, hB, fun _ hv ↦ hv.2⟩
        | edge _ _ _ => exact False.elim hadj
        | wideComp _ => exact False.elim hadj
    obtain ⟨B, hB, hsub⟩ := hex
    exact (weakEdiam_mono hsub).trans hB

/-- Every adhesion set of `(coarseBlockCutTree G r d, coarseBlockCutBag G r d)` has `ℕ`-valued
weak diameter at most `d`. -/
theorem weakDiam_adhesionSet_le (G : SimpleGraph V) (hconn : G.Connected) (r : V) (d : ℕ)
    {x y : CoarseBlockCutNode G r d} (hadj : (coarseBlockCutTree G r d).Adj x y) :
    weakDiam G (adhesionSet (coarseBlockCutBag G r d) s(x, y)) ≤ d := by
  have hed : weakEdiam G (adhesionSet (coarseBlockCutBag G r d) s(x, y)) ≤ d :=
    (obs_valid_decomposition G hconn r d).2 hadj
  have hne : weakEdiam G (adhesionSet (coarseBlockCutBag G r d) s(x, y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed
  rw [← Nat.cast_le (α := ℕ∞), weakDiam_def, ENat.natCast_toNat hne]
  exact hed

private lemma nodeBlocks_preconnected {G : SimpleGraph V} {r : V} {d : ℕ}
    (x : CoarseBlockCutNode G r d) :
    ((blockTree G r).induce (nodeBlocks x)).Preconnected := by
  cases x with
  | compact B hB =>
    rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
    simp only [nodeBlocks, Set.mem_singleton_iff] at h₁ h₂
    subst h₁ h₂; exact Reachable.rfl
  | edge e he hc =>
    induction e using Sym2.ind with
    | _ A₁ A₂ =>
      have hadj : (blockTree G r).Adj A₁ A₂ := he
      rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
      simp only [nodeBlocks, Set.mem_ofPred_eq, Sym2.mem_iff] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        first | exact Reachable.rfl | exact Adj.reachable hadj | exact Adj.reachable hadj.symm
  | wideComp C =>
    have hwide_reach : ∀ {a b : {B : Block G r | IsWideBlock G r d B}},
        (wideSubgraph G r d).Walk a b →
        ∀ (ha : (wideSubgraph G r d).connectedComponentMk a = C)
          (hb : (wideSubgraph G r d).connectedComponentMk b = C),
        ((blockTree G r).induce (nodeBlocks (.wideComp C))).Reachable
          ⟨a.1, Or.inl ⟨a.2, ha⟩⟩ ⟨b.1, Or.inl ⟨b.2, hb⟩⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact Reachable.rfl
      | @cons a a' b hadj q ih =>
        intro ha hb
        have ha' : (wideSubgraph G r d).connectedComponentMk a' = C :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans ha
        exact (Adj.reachable (G := (blockTree G r).induce (nodeBlocks (.wideComp C)))
          (u := ⟨a.1, Or.inl ⟨a.2, ha⟩⟩) (v := ⟨a'.1, Or.inl ⟨a'.2, ha'⟩⟩) hadj).trans
          (ih ha' hb)
    obtain ⟨⟨W₀, hW₀⟩, hC₀⟩ := C.exists_rep
    have hreach0 : ∀ z : {B : Block G r | B ∈ nodeBlocks (.wideComp C)},
        ((blockTree G r).induce (nodeBlocks (.wideComp C))).Reachable
          ⟨W₀, Or.inl ⟨hW₀, hC₀⟩⟩ z := by
      rintro ⟨B, hz⟩
      rcases hz with ⟨hB, hC⟩ | ⟨hc, W, hW, hC, hadj⟩
      · obtain ⟨q⟩ := ConnectedComponent.eq.mp (hC₀.trans hC.symm)
        exact hwide_reach q hC₀ hC
      · obtain ⟨q⟩ := ConnectedComponent.eq.mp (hC₀.trans hC.symm)
        exact (hwide_reach q hC₀ hC).trans
          (Adj.reachable (G := (blockTree G r).induce (nodeBlocks (.wideComp C))) hadj.symm)
    intro z₁ z₂
    exact (hreach0 z₁).symm.trans (hreach0 z₂)

private lemma compact_adj_nodeBlocks_unique {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} {d : ℕ} {C : (wideSubgraph G r d).ConnectedComponent}
    {B N₁ N₂ : Block G r} (hB : IsCompactBlock G r d B)
    (hN₁ : N₁ ∈ nodeBlocks (.wideComp C)) (hN₂ : N₂ ∈ nodeBlocks (.wideComp C))
    (hadj₁ : (blockTree G r).Adj B N₁) (hadj₂ : (blockTree G r).Adj B N₂) :
    N₁ = N₂ := by
  have hex : ∀ N : Block G r, N ∈ nodeBlocks (.wideComp C) →
      ∃ W : Block G r, ∃ hW : IsWideBlock G r d W,
        (wideSubgraph G r d).connectedComponentMk ⟨W, hW⟩ = C ∧
        (N = W ∨ (IsCompactBlock G r d N ∧ (blockTree G r).Adj N W)) := by
    intro N hN
    rcases hN with ⟨hW, hC⟩ | ⟨hc, W, hW, hC, hadjNW⟩
    · exact ⟨N, hW, hC, Or.inl rfl⟩
    · exact ⟨W, hW, hC, Or.inr ⟨hc, hadjNW⟩⟩
  obtain ⟨W₁, hW₁, hC₁, hrel₁⟩ := hex N₁ hN₁
  obtain ⟨W₂, hW₂, hC₂, hrel₂⟩ := hex N₂ hN₂
  obtain ⟨q, hq⟩ := (ConnectedComponent.eq.mp (hC₁.trans hC₂.symm)).exists_isPath
  let ι : wideSubgraph G r d ↪g blockTree G r := SimpleGraph.Embedding.induce _
  let q' : (blockTree G r).Walk W₁ W₂ := q.map ι.toHom
  have hq' : q'.IsPath := hq.map ι.injective
  have hwide_q' : ∀ Z ∈ q'.support, IsWideBlock G r d Z := by
    intro Z hZ
    change Z ∈ (q.map ι.toHom).support at hZ
    rw [Walk.support_map, List.mem_map] at hZ
    obtain ⟨z, _, rfl⟩ := hZ
    exact z.2
  have hnotB : B ∉ q'.support := fun h ↦ hwide_q' B h hB
  have hP₁ : ∃ P₁ : (blockTree G r).Walk B W₂, P₁.IsPath ∧ P₁.snd = N₁ := by
    rcases hrel₁ with rfl | ⟨hc₁, hNW₁⟩
    · exact ⟨Walk.cons hadj₁ q', ⟨hq'.cons hnotB, Walk.getVert_zero q'⟩⟩
    · have hnotN : N₁ ∉ q'.support := fun h ↦ hwide_q' N₁ h hc₁
      have hnotB₁ : B ∉ (Walk.cons hNW₁ q').support := by
        rw [Walk.support_cons, List.mem_cons]
        rintro (rfl | h)
        · exact hadj₁.ne rfl
        · exact hnotB h
      exact ⟨Walk.cons hadj₁ (Walk.cons hNW₁ q'),
        ⟨(hq'.cons hnotN).cons hnotB₁, Walk.getVert_zero (Walk.cons hNW₁ q')⟩⟩
  have hP₂ : ∃ P₂ : (blockTree G r).Walk B W₂, P₂.IsPath ∧ P₂.snd = N₂ := by
    rcases hrel₂ with rfl | ⟨_, hNW₂⟩
    · exact ⟨hadj₂.toWalk, hadj₂.isPath_toWalk, rfl⟩
    · have hBW₂ : B ≠ W₂ := fun h ↦ hW₂ (h ▸ hB)
      have hnotB₂ : B ∉ hNW₂.toWalk.support := by
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact hadj₂.ne rfl
        · exact hBW₂ rfl
      exact ⟨Walk.cons hadj₂ hNW₂.toWalk, hNW₂.isPath_toWalk.cons hnotB₂, rfl⟩
  obtain ⟨P₁, hP₁', hPsnd₁⟩ := hP₁
  obtain ⟨P₂, hP₂', hPsnd₂⟩ := hP₂
  have heq_walk : P₁ = P₂ :=
    Subtype.mk.inj ((blockTree_isTree G hconn r).isAcyclic.subsingleton_path B W₂ |>.elim
      ⟨P₁, hP₁'⟩ ⟨P₂, hP₂'⟩)
  rw [← hPsnd₁, ← hPsnd₂, heq_walk]

private lemma false_of_sublist_pair {α : Type*} {a b : α} {L : List α}
    (hnd : L.Nodup) (hab : List.Sublist [a, b] L) (hba : List.Sublist [b, a] L) : False := by
  induction L with
  | nil => cases hab
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases hab with
    | cons _ hab' =>
      cases hba with
      | cons _ hba' => exact ih hnd.2 hab' hba'
      | cons_cons _ hba' => exact hnd.1 (hab'.subset (by simp))
    | cons_cons _ hab' =>
      cases hba with
      | cons _ hba' => exact hnd.1 (hba'.subset (by simp))
      | cons_cons _ hba' => exact hnd.1 (hab'.subset (by simp))

/-- Every strictly internal block `B'` on the unique `blockOf G r u`–`blockOf G r v` path in
`blockTree G r` for vertices `u, v` in a common bag `coarseBlockCutBag G r d x` is `d`-wide. -/
theorem isWideBlock_of_mem_internal_path {G : SimpleGraph V} (hconn : G.Connected)
    {r : V} {d : ℕ} {x : CoarseBlockCutNode G r d} {u v : V}
    (hu : u ∈ coarseBlockCutBag G r d x) (hv : v ∈ coarseBlockCutBag G r d x)
    {p : (blockTree G r).Walk (blockOf G r u) (blockOf G r v)} (hp : p.IsPath)
    {B' : Block G r} (hmem : B' ∈ p.support)
    (hne_u : B' ≠ blockOf G r u) (hne_v : B' ≠ blockOf G r v) :
    IsWideBlock G r d B' := by
  have hu_nb : blockOf G r u ∈ nodeBlocks x := mem_coarseBlockCutBag_iff.mp hu
  have hv_nb : blockOf G r v ∈ nodeBlocks x := mem_coarseBlockCutBag_iff.mp hv
  have hclosed : ∀ Z ∈ p.support, Z ∈ nodeBlocks x :=
    (blockTree_isTree G hconn r).preconnected_induce_iff_forall_isPath_subset.mp
      (nodeBlocks_preconnected x) hu_nb hv_nb hp
  have hB'_nb : B' ∈ nodeBlocks x := hclosed B' hmem
  have hne_uv : blockOf G r u ≠ blockOf G r v := by
    have hself : ∀ {A C : Block G r}, A = C →
        ∀ (q : (blockTree G r).Walk A C), q.IsPath → B' ∈ q.support → B' ≠ A → False := by
      rintro A _ rfl q hq hqmem hqne
      have hnil : q = Walk.nil :=
        Subtype.mk.inj ((blockTree_isTree G hconn r).isAcyclic.subsingleton_path A A |>.elim
          ⟨q, hq⟩ ⟨Walk.nil, Walk.IsPath.nil⟩)
      rw [hnil, Walk.support_nil, List.mem_singleton] at hqmem
      exact hqne hqmem
    exact fun heq ↦ hself heq p hp hmem hne_u
  obtain ⟨I, hsupp, _, _, hadj_I⟩ := hp.exists_support_eq_cons_append hne_uv
  have hB'_I : B' ∈ I := by
    rw [hsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with rfl | hI | rfl
    · exact False.elim (hne_u rfl)
    · exact hI
    · exact False.elim (hne_v rfl)
  obtain ⟨⟨N₁, hadj₁, hsub₁⟩, ⟨N₂, hadj₂, hsub₂⟩⟩ := hadj_I B' hB'_I
  have hN₁_nb : N₁ ∈ nodeBlocks x := hclosed N₁ (hsub₁.subset List.mem_cons_self)
  have hN₂_nb : N₂ ∈ nodeBlocks x :=
    hclosed N₂ (hsub₂.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hne_N : N₁ ≠ N₂ := by
    rintro rfl
    exact false_of_sublist_pair hp.support_nodup hsub₁ hsub₂
  by_contra hnot_wide
  have hcomp : IsCompactBlock G r d B' := not_not.mp hnot_wide
  cases x with
  | compact B _ =>
    simp only [nodeBlocks, Set.mem_singleton_iff] at hB'_nb hu_nb
    exact hne_u (hB'_nb.trans hu_nb.symm)
  | edge e he hc =>
    induction e using Sym2.ind with
    | _ A₁ A₂ =>
      simp only [nodeBlocks, Set.mem_ofPred_eq, Sym2.mem_iff] at hB'_nb hN₁_nb hN₂_nb
      rcases hB'_nb with rfl | rfl <;> rcases hN₁_nb with rfl | rfl <;>
        rcases hN₂_nb with rfl | rfl <;>
        first | exact hne_N rfl | exact hadj₁.ne rfl | exact hadj₂.ne rfl
  | wideComp C =>
    exact hne_N (compact_adj_nodeBlocks_unique hconn hcomp hN₁_nb hN₂_nb hadj₁.symm hadj₂)

end CoarseBlockCutTree

end Papers.arxiv_2607_07111
