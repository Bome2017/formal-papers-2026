module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nika Salia, Casey Tompkins, "A note on the
   extremal number of Berge-$C_4$", arXiv:2606.07126 (v1), https://arxiv.org/abs/2606.07126.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07126.Defs

import Mathlib.Data.Nat.Choose.Basic

/-!
# Three-Vertex Paths, Cross-Block Paths, Rare 4-Cycles, and Good Paths

This module formalizes the path and cycle carriers and counting invariants from Section 2 of
N. Salia and C. Tompkins, *"A note on the extremal number of Berge-$C_4$"* (`arXiv:2606.07126v1`)
under standard Lean axioms: $3$-vertex paths and $P$, cross-block paths and $Q$, endpoint pairs
$\mathcal{D}$ and $D$, $4$-cycles and rare $4$-cycles in the $2$-shadow $G = \partial H$, and good
vs. non-good $3$-vertex paths.

## Main declarations

- **Three-vertex paths & $P$**: `Papers.arxiv_2606_07126.ThreePath`,
  `Papers.arxiv_2606_07126.ThreePath.verts`, `Papers.arxiv_2606_07126.threePaths`,
  `Papers.arxiv_2606_07126.pathCount`, `Papers.arxiv_2606_07126.card_threePaths_eq_pathCount`.
- **Cross-block paths, $Q$, $\mathcal{D}$ & $D$**:
  `Papers.arxiv_2606_07126.ThreePath.IsCrossBlock`,
  `Papers.arxiv_2606_07126.crossBlockPaths`, `Papers.arxiv_2606_07126.crossBlockPathCount`,
  `Papers.arxiv_2606_07126.card_crossBlockPaths_eq_crossBlockPathCount`,
  `Papers.arxiv_2606_07126.crossBlockEndpointPairs`,
  `Papers.arxiv_2606_07126.crossBlockEndpointCard`.
- **Four-cycles, rare $4$-cycles & good paths**:
  `Papers.arxiv_2606_07126.FourCycle`, `Papers.arxiv_2606_07126.FourCycle.verts`,
  `Papers.arxiv_2606_07126.FourCycle.ofVertices`,
  `Papers.arxiv_2606_07126.FourCycle.ofPathAndVert`,
  `Papers.arxiv_2606_07126.FourCycle.exists_vertices`, `Papers.arxiv_2606_07126.fourCycles`,
  `Papers.arxiv_2606_07126.FourCycle.IsRare`, `Papers.arxiv_2606_07126.rareFourCycles`,
  `Papers.arxiv_2606_07126.ThreePath.IsGood`, `Papers.arxiv_2606_07126.goodPaths`,
  `Papers.arxiv_2606_07126.nonGoodPaths`,
  `Papers.arxiv_2606_07126.card_goodPaths_add_card_nonGoodPaths`.

## Source correspondence

- `main.tex` (`arXiv:2606.07126v1`):
  - Lines 136–143 ($P$, $Q$, $3$-vertex paths, and cross-block paths): `ThreePath`, `threePaths`,
    `pathCount`, `card_threePaths_eq_pathCount`, `ThreePath.IsCrossBlock`, `crossBlockPaths`,
    `crossBlockPathCount`, `card_crossBlockPaths_eq_crossBlockPathCount`.
  - Lines 144–145 (rare $4$-cycles and good $3$-vertex paths): `FourCycle`,
    `FourCycle.ofPathAndVert`, `FourCycle.exists_vertices`, `FourCycle.IsRare`,
    `rareFourCycles`, `ThreePath.IsGood`, `ThreePath.isGood_iff_not_exists_vert`, `goodPaths`,
    `nonGoodPaths`.
  - Line 213 ($\mathcal{D}$ and $D = |\mathcal{D}|$): `crossBlockEndpointPairs`,
    `crossBlockEndpointCard`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph TauCeti
open TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_07126

/-! ### Three-vertex paths in $G = \partial H$ and total count $P$ -/

section ThreePaths

/-- An unoriented $3$-vertex path $xyz$ in the $2$-shadow $G = \partial H$, uniquely determined by
its middle vertex `mid` ($y$) and its `2`-element finset of endpoints `endpoints` ($\{x, z\}$). -/
@[ext]
structure ThreePath {r : ℕ} {V : Type*} (H : UniformHypergraph r V) where
  /-- The middle vertex of the $3$-vertex path. -/
  mid : V
  /-- The unordered pair of endpoint vertices of the $3$-vertex path. -/
  endpoints : Finset V
  /-- The endpoint set has cardinality `2`. -/
  card_endpoints : #endpoints = 2
  /-- Both endpoints are adjacent to `mid` in $G = \partial H$. -/
  adj_endpoints : ∀ x ∈ endpoints, H.primalGraph.Adj mid x

instance instDecidableEqThreePath {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : DecidableEq (ThreePath H) :=
  fun p₁ p₂ ↦ decidable_of_iff (p₁.mid = p₂.mid ∧ p₁.endpoints = p₂.endpoints)
    ⟨fun ⟨h₁, h₂⟩ ↦ ThreePath.ext h₁ h₂, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩

lemma ThreePath.mid_notMem_endpoints {r : ℕ} {V : Type*} {H : UniformHypergraph r V}
    (p : ThreePath H) : p.mid ∉ p.endpoints :=
  fun hm ↦ (p.adj_endpoints p.mid hm).ne rfl

/-- The `3`-element finset $\{x, y, z\}$ of vertices of a $3$-vertex path `p`. -/
def ThreePath.verts {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (p : ThreePath H) : Finset V :=
  insert p.mid p.endpoints

lemma ThreePath.verts_def {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (p : ThreePath H) : p.verts = insert p.mid p.endpoints := by rfl

@[simp, grind =]
lemma ThreePath.mem_verts_iff {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {p : ThreePath H} {v : V} : v ∈ p.verts ↔ v = p.mid ∨ v ∈ p.endpoints := by
  rw [ThreePath.verts_def, mem_insert]

@[simp]
lemma ThreePath.card_verts {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (p : ThreePath H) : #p.verts = 3 := by
  rw [ThreePath.verts_def, card_insert_of_notMem p.mid_notMem_endpoints, p.card_endpoints]

/-- Construct a `ThreePath H` from distinct endpoints `x ≠ z` adjacent to `y` in $\partial H$. -/
def ThreePath.ofTriple {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (x y z : V) (hxz : x ≠ z) (hxy : H.primalGraph.Adj y x) (hzy : H.primalGraph.Adj y z) :
    ThreePath H where
  mid := y
  endpoints := {x, z}
  card_endpoints := card_pair hxz
  adj_endpoints u hu := by
    rcases mem_insert.mp hu with rfl | hu
    · exact hxy
    · rw [mem_singleton.mp hu]; exact hzy

@[simp]
lemma ThreePath.ofTriple_mid {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (x y z : V) (hxz : x ≠ z) (hxy : H.primalGraph.Adj y x) (hzy : H.primalGraph.Adj y z) :
    (ThreePath.ofTriple x y z hxz hxy hzy).mid = y := by rfl

@[simp]
lemma ThreePath.ofTriple_endpoints {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (x y z : V) (hxz : x ≠ z)
    (hxy : H.primalGraph.Adj y x) (hzy : H.primalGraph.Adj y z) :
    (ThreePath.ofTriple x y z hxz hxy hzy).endpoints = {x, z} := by rfl

/-- The finset of all $3$-vertex paths in $G = \partial H$ on a finite vertex type `V`. -/
def threePaths {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : Finset (ThreePath H) :=
  (univ : Finset V).biUnion fun v ↦
    ((H.primalGraph.neighborFinset v).powersetCard 2).attach.map
      ⟨fun ep ↦ ⟨v, ep.1, (mem_powersetCard.mp ep.2).2,
        fun x hx ↦ (H.primalGraph.mem_neighborFinset v x).mp ((mem_powersetCard.mp ep.2).1 hx)⟩,
      fun a b h ↦ Subtype.ext (by injection h)⟩

@[simp]
lemma mem_threePaths {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (p : ThreePath H) : p ∈ threePaths H := by
  rw [threePaths, mem_biUnion]
  have hsub : p.endpoints ⊆ H.primalGraph.neighborFinset p.mid :=
    fun x hx ↦ (H.primalGraph.mem_neighborFinset p.mid x).mpr (p.adj_endpoints x hx)
  refine ⟨p.mid, mem_univ _, mem_map.mpr ⟨⟨p.endpoints,
    mem_powersetCard.mpr ⟨hsub, p.card_endpoints⟩⟩, mem_attach _ _, ?_⟩⟩
  ext <;> rfl

instance instFintypeThreePath {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : Fintype (ThreePath H) where
  elems := threePaths H
  complete := mem_threePaths

/-- Total $3$-vertex path sum $P = \sum_v \binom{d_s(v)}{2}$. -/
def pathCount {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : ℕ :=
  ∑ v : V, (shadowDegree H v).choose 2

lemma pathCount_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    pathCount H = ∑ v : V, (shadowDegree H v).choose 2 := by rfl

/-- $P$ equals the total number of $3$-vertex paths in $G = \partial H$. -/
theorem card_threePaths_eq_pathCount {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    #(threePaths H) = pathCount H := by
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint fun v ↦
      ((H.primalGraph.neighborFinset v).powersetCard 2).attach.map
        ⟨fun ep ↦ (⟨v, ep.1, (mem_powersetCard.mp ep.2).2,
          fun x hx ↦ (H.primalGraph.mem_neighborFinset v x).mp
            ((mem_powersetCard.mp ep.2).1 hx)⟩ : ThreePath H),
        fun a b h ↦ Subtype.ext (by injection h)⟩ := by
    intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hp₂ with ⟨_, _, hEq⟩
    exact hne (congrArg ThreePath.mid hEq).symm
  rw [threePaths, card_biUnion hdisj, pathCount_def]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [card_map, card_attach, card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree,
    shadowDegree_def]

end ThreePaths

/-! ### Cross-block paths, $Q$, $\mathcal{D}$, and $D$ -/

section CrossBlock

/-- A $3$-vertex path `p` in $G = \partial H$ is a **cross-block path** if its two shadow edges lie
in the $2$-shadows of distinct blocks of `H`. -/
def ThreePath.IsCrossBlock {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (p : ThreePath H) : Prop :=
  ∃ B₁ B₂ : Block H, B₁ ≠ B₂ ∧
    ∃ x ∈ p.endpoints, ∃ y ∈ p.endpoints, x ≠ y ∧
      B₁.shadowGraph.Adj p.mid x ∧ B₂.shadowGraph.Adj p.mid y

lemma ThreePath.isCrossBlock_def {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (p : ThreePath H) :
    p.IsCrossBlock = ∃ B₁ B₂ : Block H, B₁ ≠ B₂ ∧
      ∃ x ∈ p.endpoints, ∃ y ∈ p.endpoints, x ≠ y ∧
        B₁.shadowGraph.Adj p.mid x ∧ B₂.shadowGraph.Adj p.mid y := by rfl

@[simp, grind =]
lemma ThreePath.isCrossBlock_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {p : ThreePath H} :
    p.IsCrossBlock ↔ ∃ B₁ B₂ : Block H, B₁ ≠ B₂ ∧
      ∃ x ∈ p.endpoints, ∃ y ∈ p.endpoints, x ≠ y ∧
        B₁.shadowGraph.Adj p.mid x ∧ B₂.shadowGraph.Adj p.mid y := by rfl

noncomputable instance instDecidablePredIsCrossBlock {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidablePred (ThreePath.IsCrossBlock (H := H)) :=
  fun _ ↦ Classical.dec _

/-- The finset of all cross-block $3$-vertex paths in $G = \partial H$. -/
noncomputable def crossBlockPaths {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (ThreePath H) :=
  (threePaths H).filter ThreePath.IsCrossBlock

lemma crossBlockPaths_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    crossBlockPaths H = (threePaths H).filter ThreePath.IsCrossBlock := by rfl

@[simp, grind =]
lemma mem_crossBlockPaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {p : ThreePath H} :
    p ∈ crossBlockPaths H ↔ p.IsCrossBlock := by
  simp [crossBlockPaths_def]

/-- Cross-block sum $Q = \sum_v \sum_{\{B_1, B_2\} \in \binom{\mathcal{B}(v)}{2}} a_{B_1}(v)
a_{B_2}(v)$. -/
noncomputable def crossBlockPathCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : ℕ :=
  ∑ v : V, ∑ pair ∈ (blocksContaining H v).powersetCard 2, ∏ B ∈ pair, B.neighborCard v

lemma crossBlockPathCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    crossBlockPathCount H =
      ∑ v : V, ∑ pair ∈ (blocksContaining H v).powersetCard 2,
        ∏ B ∈ pair, B.neighborCard v := by rfl

/-- $Q$ counts precisely the cross-block $3$-vertex paths in $G = \partial H$. -/
theorem card_crossBlockPaths_eq_crossBlockPathCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    #(crossBlockPaths H) = crossBlockPathCount H := by
  have hpart : #(crossBlockPaths H) =
      ∑ v : V, #((crossBlockPaths H).filter fun p ↦ p.mid = v) := by
    rw [← card_biUnion]
    · congr 1; ext p; simp
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      exact (mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2
  rw [hpart, crossBlockPathCount_def]
  refine sum_congr rfl fun v _ ↦ ?_
  let pairsAt := (blocksContaining H v).powersetCard 2
  let pathsForPair : Finset (Block H) → Finset (ThreePath H) := fun pair ↦
    (crossBlockPaths H).filter fun p ↦
      p.mid = v ∧
      p.endpoints.attach.image (fun x ↦
        (existsUnique_block_shadowGraph_adj (p.adj_endpoints x.1 x.2)).choose) = pair
  have hbi : (crossBlockPaths H).filter (fun p ↦ p.mid = v) =
      pairsAt.biUnion pathsForPair := by
    ext p
    simp only [mem_filter, mem_biUnion, mem_crossBlockPaths_iff, pathsForPair, pairsAt,
      mem_powersetCard]
    constructor
    · rintro ⟨hcb, rfl⟩
      rcases ThreePath.isCrossBlock_iff.mp hcb with
        ⟨B₁, B₂, hBne, x, hx, y, hy, hxy, hadj₁, hadj₂⟩
      have hep : p.endpoints = {x, y} :=
        (eq_of_subset_of_card_le
          (fun z hz ↦ by
            rcases mem_insert.mp hz with rfl | hz
            · exact hx
            · exact mem_singleton.mp hz ▸ hy)
          (by rw [card_pair hxy, p.card_endpoints])).symm
      let img := p.endpoints.attach.image (fun z ↦
        (existsUnique_block_shadowGraph_adj (p.adj_endpoints z.1 z.2)).choose)
      have hxB₁ : (existsUnique_block_shadowGraph_adj (p.adj_endpoints x hx)).choose = B₁ :=
        ((existsUnique_block_shadowGraph_adj (p.adj_endpoints x hx)).choose_spec.2 B₁ hadj₁).symm
      have hyB₂ : (existsUnique_block_shadowGraph_adj (p.adj_endpoints y hy)).choose = B₂ :=
        ((existsUnique_block_shadowGraph_adj (p.adj_endpoints y hy)).choose_spec.2 B₂ hadj₂).symm
      have himg_eq : img = {B₁, B₂} := by
        ext B
        simp only [img, mem_image, mem_attach, true_and, Subtype.exists, mem_insert, mem_singleton]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hep] at hz
          rcases mem_insert.mp hz with rfl | hz
          · exact Or.inl hxB₁
          · have hzy := mem_singleton.mp hz; subst hzy; exact Or.inr hyB₂
        · rintro (rfl | rfl)
          · exact ⟨x, hx, hxB₁⟩
          · exact ⟨y, hy, hyB₂⟩
      have hB₁_mem : B₁ ∈ blocksContaining H p.mid := by
        rcases Block.shadowGraph_adj.mp hadj₁ with ⟨_, e, he, hme, _⟩
        exact mem_blocksContaining_iff.mpr (Block.mem_verts_iff.mpr ⟨e, he, hme⟩)
      have hB₂_mem : B₂ ∈ blocksContaining H p.mid := by
        rcases Block.shadowGraph_adj.mp hadj₂ with ⟨_, e, he, hme, _⟩
        exact mem_blocksContaining_iff.mpr (Block.mem_verts_iff.mpr ⟨e, he, hme⟩)
      refine ⟨{B₁, B₂}, ⟨?_, card_pair hBne⟩, hcb, rfl, himg_eq⟩
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact hB₁_mem
      · rw [mem_singleton.mp hB]; exact hB₂_mem
    · rintro ⟨pair, _, hcb, rfl, _⟩
      exact ⟨hcb, rfl⟩
  have hdisj_pair : (pairsAt : Set (Finset (Block H))).PairwiseDisjoint pathsForPair := by
    intro pr₁ _ pr₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    exact (mem_filter.mp hp₁).2.2.symm.trans (mem_filter.mp hp₂).2.2
  rw [hbi, card_biUnion hdisj_pair]
  refine sum_congr rfl fun pair hpair ↦ ?_
  rcases mem_powersetCard.mp hpair with ⟨hpair_sub, hpair_card⟩
  rcases card_eq_two.mp hpair_card with ⟨B₁, B₂, hBne, rfl⟩
  rw [prod_pair hBne, Block.neighborCard_def, Block.neighborCard_def, ← card_product]
  have hB₁_in : B₁ ∈ blocksContaining H v := hpair_sub (mem_insert_self B₁ {B₂})
  have hB₂_in : B₂ ∈ blocksContaining H v :=
    hpair_sub (mem_insert_of_mem (mem_singleton_self B₂))
  have hdisj_nb : Disjoint (B₁.neighborhood v) (B₂.neighborhood v) :=
    pairwiseDisjoint_block_neighborhood H v hB₁_in hB₂_in hBne
  refine (card_bij (fun xy hxy ↦ ?_) ?_ ?_ ?_).symm
  · exact ThreePath.ofTriple xy.1 v xy.2
      (fun hEq ↦ Finset.disjoint_left.mp hdisj_nb (mem_product.mp hxy).1
        (hEq ▸ (mem_product.mp hxy).2))
      (by
        rcases Block.shadowGraph_adj.mp (Block.mem_neighborhood_iff.mp (mem_product.mp hxy).1) with
          ⟨hne, e, he, hve, hxe⟩
        exact primalGraph_adj.mpr ⟨hne, e, B₁.edges_subset he, hve, hxe⟩)
      (by
        rcases Block.shadowGraph_adj.mp (Block.mem_neighborhood_iff.mp (mem_product.mp hxy).2) with
          ⟨hne, e, he, hve, hye⟩
        exact primalGraph_adj.mpr ⟨hne, e, B₂.edges_subset he, hve, hye⟩)
  · intro xy hxy
    rcases mem_product.mp hxy with ⟨hx₁, hy₂⟩
    have hadj₁ : B₁.shadowGraph.Adj v xy.1 := Block.mem_neighborhood_iff.mp hx₁
    have hadj₂ : B₂.shadowGraph.Adj v xy.2 := Block.mem_neighborhood_iff.mp hy₂
    have hxy_ne : xy.1 ≠ xy.2 :=
      fun hEq ↦ Finset.disjoint_left.mp hdisj_nb hx₁ (hEq ▸ hy₂)
    let p₀ := ThreePath.ofTriple xy.1 v xy.2 hxy_ne
      (by
        rcases Block.shadowGraph_adj.mp hadj₁ with ⟨hne, e, he, hve, hxe⟩
        exact primalGraph_adj.mpr ⟨hne, e, B₁.edges_subset he, hve, hxe⟩)
      (by
        rcases Block.shadowGraph_adj.mp hadj₂ with ⟨hne, e, he, hve, hye⟩
        exact primalGraph_adj.mpr ⟨hne, e, B₂.edges_subset he, hve, hye⟩)
    have hcb : p₀.IsCrossBlock :=
      ⟨B₁, B₂, hBne, xy.1, by simp [p₀], xy.2, by simp [p₀], hxy_ne, hadj₁, hadj₂⟩
    refine mem_filter.mpr ⟨mem_crossBlockPaths_iff.mpr hcb, rfl, ?_⟩
    ext B
    simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_insert, mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z = xy.1 ∨ z = xy.2 := by simpa [p₀] using hz
      rcases hz' with rfl | rfl
      · exact Or.inl
          ((existsUnique_block_shadowGraph_adj (p₀.adj_endpoints xy.1 hz)).choose_spec.2 B₁
            hadj₁).symm
      · exact Or.inr
          ((existsUnique_block_shadowGraph_adj (p₀.adj_endpoints xy.2 hz)).choose_spec.2 B₂
            hadj₂).symm
    · rintro (hB | hB)
      · subst hB
        have hz : xy.1 ∈ p₀.endpoints := by simp [p₀]
        exact ⟨xy.1, hz,
          ((existsUnique_block_shadowGraph_adj (p₀.adj_endpoints xy.1 hz)).choose_spec.2 B
            hadj₁).symm⟩
      · subst hB
        have hz : xy.2 ∈ p₀.endpoints := by simp [p₀]
        exact ⟨xy.2, hz,
          ((existsUnique_block_shadowGraph_adj (p₀.adj_endpoints xy.2 hz)).choose_spec.2 B
            hadj₂).symm⟩
  · intro a ha b hb hEq
    have hpairEq : ({a.1, a.2} : Finset V) = {b.1, b.2} :=
      congrArg ThreePath.endpoints hEq
    have ha1_in : a.1 ∈ ({b.1, b.2} : Finset V) := hpairEq ▸ mem_insert_self a.1 {a.2}
    have hb1_in : b.1 ∈ ({a.1, a.2} : Finset V) := hpairEq.symm ▸ mem_insert_self b.1 {b.2}
    have ha1_ne_b2 : a.1 ≠ b.2 := fun h ↦
      Finset.disjoint_left.mp hdisj_nb (mem_product.mp ha).1 (h ▸ (mem_product.mp hb).2)
    have ha1_eq : a.1 = b.1 := by
      rcases mem_insert.mp ha1_in with h | h
      · exact h
      · exact absurd (mem_singleton.mp h) ha1_ne_b2
    have ha2_in : a.2 ∈ ({b.1, b.2} : Finset V) :=
      hpairEq ▸ mem_insert_of_mem (mem_singleton_self a.2)
    have ha2_ne_b1 : a.2 ≠ b.1 := fun h ↦
      Finset.disjoint_left.mp hdisj_nb (h ▸ (mem_product.mp hb).1) (mem_product.mp ha).2
    have ha2_eq : a.2 = b.2 := by
      rcases mem_insert.mp ha2_in with h | h
      · exact absurd h ha2_ne_b1
      · exact mem_singleton.mp h
    exact Prod.ext ha1_eq ha2_eq
  · intro p hp
    rcases mem_filter.mp hp with ⟨_, hp_mid, hp_img⟩
    subst hp_mid
    have hB₁_mem : B₁ ∈ p.endpoints.attach.image (fun z ↦
        (existsUnique_block_shadowGraph_adj (p.adj_endpoints z.1 z.2)).choose) :=
      hp_img ▸ mem_insert_self B₁ {B₂}
    have hB₂_mem : B₂ ∈ p.endpoints.attach.image (fun z ↦
        (existsUnique_block_shadowGraph_adj (p.adj_endpoints z.1 z.2)).choose) :=
      hp_img ▸ mem_insert_of_mem (mem_singleton_self B₂)
    rcases mem_image.mp hB₁_mem with ⟨⟨x, hx⟩, _, hxB₁⟩
    rcases mem_image.mp hB₂_mem with ⟨⟨y, hy⟩, _, hyB₂⟩
    have hadj₁ : B₁.shadowGraph.Adj p.mid x :=
      hxB₁ ▸ (existsUnique_block_shadowGraph_adj (p.adj_endpoints x hx)).choose_spec.1
    have hadj₂ : B₂.shadowGraph.Adj p.mid y :=
      hyB₂ ▸ (existsUnique_block_shadowGraph_adj (p.adj_endpoints y hy)).choose_spec.1
    have hxy_ne : x ≠ y := fun hEq ↦ by
      subst hEq
      exact hBne (hxB₁.symm.trans hyB₂)
    have hep : p.endpoints = {x, y} :=
      (eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hz
          · exact hx
          · rw [mem_singleton.mp hz]; exact hy)
        (by rw [card_pair hxy_ne, p.card_endpoints])).symm
    refine ⟨(x, y), mem_product.mpr ⟨Block.mem_neighborhood_iff.mpr hadj₁,
      Block.mem_neighborhood_iff.mpr hadj₂⟩, ?_⟩
    ext
    · rfl
    · simp [hep]

/-- The finset $\mathcal{D}$ of unordered endpoint pairs $\{x, y\}$ of cross-block paths. -/
noncomputable def crossBlockEndpointPairs {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (Finset V) :=
  (crossBlockPaths H).image ThreePath.endpoints

lemma crossBlockEndpointPairs_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    crossBlockEndpointPairs H = (crossBlockPaths H).image ThreePath.endpoints := by rfl

@[simp, grind =]
lemma mem_crossBlockEndpointPairs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {ep : Finset V} :
    ep ∈ crossBlockEndpointPairs H ↔ ∃ p : ThreePath H, p.IsCrossBlock ∧ p.endpoints = ep := by
  simp [crossBlockEndpointPairs_def]

lemma crossBlockEndpointPairs_subset_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    crossBlockEndpointPairs H ⊆ (univ : Finset V).powersetCard 2 := by
  intro ep hep
  rcases mem_crossBlockEndpointPairs_iff.mp hep with ⟨p, _, rfl⟩
  exact mem_powersetCard.mpr ⟨subset_univ _, p.card_endpoints⟩

/-- The cardinality $D = |\mathcal{D}|$ of cross-block endpoint pairs. -/
noncomputable def crossBlockEndpointCard {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : ℕ :=
  #(crossBlockEndpointPairs H)

lemma crossBlockEndpointCard_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    crossBlockEndpointCard H = #(crossBlockEndpointPairs H) := by rfl

end CrossBlock

/-! ### Unoriented $4$-cycles, rare $4$-cycles, and good $3$-vertex paths -/

section FourCyclesAndGoodPaths

/-- An unoriented $4$-cycle $x_1 x_2 x_3 x_4 x_1$ in $G = \partial H$, canonically represented by
its `2`-element finset `diagonals = {{x₁, x₃}, {x₂, x₄}}` of disjoint opposite vertex pairs such
that every vertex in one pair is adjacent in $G$ to every vertex in the other pair. -/
@[ext]
structure FourCycle {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) where
  /-- The unordered pair of opposite-vertex (diagonal) `2`-subsets of the $4$-cycle. -/
  diagonals : Finset (Finset V)
  /-- A $4$-cycle has exactly two diagonal pairs. -/
  card_diagonals : #diagonals = 2
  /-- Each diagonal pair has cardinality `2`. -/
  card_mem_diagonals : ∀ d ∈ diagonals, #d = 2
  /-- Distinct diagonal pairs are disjoint. -/
  disjoint_diagonals : ∀ d₁ ∈ diagonals, ∀ d₂ ∈ diagonals, d₁ ≠ d₂ → Disjoint d₁ d₂
  /-- Every cross-pair between the two diagonals is an edge of $G = \partial H$. -/
  adj_across : ∀ d₁ ∈ diagonals, ∀ d₂ ∈ diagonals, d₁ ≠ d₂ →
    ∀ u ∈ d₁, ∀ v ∈ d₂, H.primalGraph.Adj u v

instance instDecidableEqFourCycle {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : DecidableEq (FourCycle H) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.diagonals = C₂.diagonals) FourCycle.ext_iff.symm

/-- The `4`-element vertex finset $\{x_1, x_2, x_3, x_4\}$ of a $4$-cycle `C`. -/
def FourCycle.verts {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (C : FourCycle H) : Finset V :=
  C.diagonals.biUnion id

lemma FourCycle.verts_def {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (C : FourCycle H) : C.verts = C.diagonals.biUnion id := by rfl

@[simp, grind =]
lemma FourCycle.mem_verts_iff {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    {C : FourCycle H} {v : V} : v ∈ C.verts ↔ ∃ d ∈ C.diagonals, v ∈ d := by
  simp [FourCycle.verts_def]

@[simp]
lemma FourCycle.card_verts {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (C : FourCycle H) : #C.verts = 4 := by
  rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
  have hd₁ : #d₁ = 2 := C.card_mem_diagonals d₁ (hd_eq ▸ mem_insert_self d₁ {d₂})
  have hd₂ : #d₂ = 2 := C.card_mem_diagonals d₂ (hd_eq ▸ mem_insert_of_mem (mem_singleton_self d₂))
  have hdisj : Disjoint d₁ d₂ := C.disjoint_diagonals d₁ (hd_eq ▸ mem_insert_self d₁ {d₂})
    d₂ (hd_eq ▸ mem_insert_of_mem (mem_singleton_self d₂)) hne
  simp only [FourCycle.verts_def, hd_eq, biUnion_insert, singleton_biUnion, id_eq]
  rw [card_union_of_disjoint hdisj, hd₁, hd₂]

/-- Construct the $4$-cycle $x_1 x_2 x_3 x_4 x_1$ in $G = \partial H$ from four pairwise distinct
vertices and four cycle edges. -/
def FourCycle.ofVertices {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (x₁ x₂ x₃ x₄ : V)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha12 : H.primalGraph.Adj x₁ x₂) (ha23 : H.primalGraph.Adj x₂ x₃)
    (ha34 : H.primalGraph.Adj x₃ x₄) (ha41 : H.primalGraph.Adj x₄ x₁) :
    FourCycle H where
  diagonals := {{x₁, x₃}, {x₂, x₄}}
  card_diagonals := card_pair fun hEq ↦ h12 (by
    have hx₁ : x₁ ∈ ({x₂, x₄} : Finset V) := hEq ▸ mem_insert_self x₁ {x₃}
    rcases mem_insert.mp hx₁ with rfl | hx₁
    · rfl
    · exact absurd (mem_singleton.mp hx₁) h14)
  card_mem_diagonals d hd := by
    rcases mem_insert.mp hd with rfl | hd
    · exact card_pair h13
    · rw [mem_singleton.mp hd]; exact card_pair h24
  disjoint_diagonals d₁ hd₁ d₂ hd₂ hne := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases mem_insert.mp hd₁ with rfl | hd₁ <;> rcases mem_insert.mp hd₂ with rfl | hd₂
    · exact hne rfl
    · rw [mem_singleton.mp hd₂] at hz₂
      rcases mem_insert.mp hz₁ with rfl | hz₁ <;> rcases mem_insert.mp hz₂ with rfl | hz₂
      · exact h12 rfl
      · exact h14 (mem_singleton.mp hz₂)
      · exact h23 (mem_singleton.mp hz₁)
      · exact h34 ((mem_singleton.mp hz₁).symm.trans (mem_singleton.mp hz₂))
    · rw [mem_singleton.mp hd₁] at hz₁
      rcases mem_insert.mp hz₁ with rfl | hz₁ <;> rcases mem_insert.mp hz₂ with rfl | hz₂
      · exact h12 rfl
      · exact h23 (mem_singleton.mp hz₂)
      · exact h14 (mem_singleton.mp hz₁)
      · exact h34 ((mem_singleton.mp hz₂).symm.trans (mem_singleton.mp hz₁))
    · exact hne ((mem_singleton.mp hd₁).trans (mem_singleton.mp hd₂).symm)
  adj_across d₁ hd₁ d₂ hd₂ hne u hu v hv := by
    rcases mem_insert.mp hd₁ with rfl | hd₁ <;> rcases mem_insert.mp hd₂ with rfl | hd₂
    · exact absurd rfl hne
    · rw [mem_singleton.mp hd₂] at hv
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact ha12
      · rw [mem_singleton.mp hv]; exact ha41.symm
      · rw [mem_singleton.mp hu]; exact ha23.symm
      · rw [mem_singleton.mp hu, mem_singleton.mp hv]; exact ha34
    · rw [mem_singleton.mp hd₁] at hu
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact ha12.symm
      · rw [mem_singleton.mp hv]; exact ha23
      · rw [mem_singleton.mp hu]; exact ha41
      · rw [mem_singleton.mp hu, mem_singleton.mp hv]; exact ha34.symm
    · exact absurd ((mem_singleton.mp hd₁).trans (mem_singleton.mp hd₂).symm) hne

@[simp]
lemma FourCycle.ofVertices_diagonals {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (x₁ x₂ x₃ x₄ : V)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha12 : H.primalGraph.Adj x₁ x₂) (ha23 : H.primalGraph.Adj x₂ x₃)
    (ha34 : H.primalGraph.Adj x₃ x₄) (ha41 : H.primalGraph.Adj x₄ x₁) :
    (FourCycle.ofVertices x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 ha12 ha23 ha34 ha41).diagonals =
      {{x₁, x₃}, {x₂, x₄}} := by rfl

@[simp]
lemma FourCycle.ofVertices_verts {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (x₁ x₂ x₃ x₄ : V)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha12 : H.primalGraph.Adj x₁ x₂) (ha23 : H.primalGraph.Adj x₂ x₃)
    (ha34 : H.primalGraph.Adj x₃ x₄) (ha41 : H.primalGraph.Adj x₄ x₁) :
    (FourCycle.ofVertices x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 ha12 ha23 ha34 ha41).verts =
      {x₁, x₂, x₃, x₄} := by
  ext z
  simp [FourCycle.verts_def, or_left_comm]

/-- Construct a $4$-cycle in $G = \partial H$ by closing a $3$-vertex path `p` with a vertex
`w ∉ p.verts` adjacent in $G$ to both endpoints of `p`. -/
def FourCycle.ofPathAndVert {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (p : ThreePath H) (w : V) (hw : w ∉ p.verts)
    (hadj : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u) : FourCycle H where
  diagonals := {p.endpoints, {p.mid, w}}
  card_diagonals := card_pair fun hEq ↦ p.mid_notMem_endpoints
    (hEq ▸ mem_insert_self p.mid {w})
  card_mem_diagonals d hd := by
    rcases mem_insert.mp hd with rfl | hd
    · exact p.card_endpoints
    · rw [mem_singleton.mp hd]
      exact card_pair fun hmw ↦ hw (ThreePath.mem_verts_iff.mpr (Or.inl hmw.symm))
  disjoint_diagonals d₁ hd₁ d₂ hd₂ hne := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases mem_insert.mp hd₁ with rfl | hd₁ <;> rcases mem_insert.mp hd₂ with rfl | hd₂
    · exact hne rfl
    · rw [mem_singleton.mp hd₂] at hz₂
      rcases mem_insert.mp hz₂ with rfl | hz₂
      · exact p.mid_notMem_endpoints hz₁
      · rw [mem_singleton.mp hz₂] at hz₁
        exact hw (ThreePath.mem_verts_iff.mpr (Or.inr hz₁))
    · rw [mem_singleton.mp hd₁] at hz₁
      rcases mem_insert.mp hz₁ with rfl | hz₁
      · exact p.mid_notMem_endpoints hz₂
      · rw [mem_singleton.mp hz₁] at hz₂
        exact hw (ThreePath.mem_verts_iff.mpr (Or.inr hz₂))
    · exact hne ((mem_singleton.mp hd₁).trans (mem_singleton.mp hd₂).symm)
  adj_across d₁ hd₁ d₂ hd₂ hne u hu v hv := by
    rcases mem_insert.mp hd₁ with rfl | hd₁ <;> rcases mem_insert.mp hd₂ with rfl | hd₂
    · exact absurd rfl hne
    · rw [mem_singleton.mp hd₂] at hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (p.adj_endpoints u hu).symm
      · rw [mem_singleton.mp hv]; exact (hadj u hu).symm
    · rw [mem_singleton.mp hd₁] at hu
      rcases mem_insert.mp hu with rfl | hu
      · exact p.adj_endpoints v hv
      · rw [mem_singleton.mp hu]; exact hadj v hv
    · exact absurd ((mem_singleton.mp hd₁).trans (mem_singleton.mp hd₂).symm) hne

@[simp]
lemma FourCycle.ofPathAndVert_diagonals {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (p : ThreePath H) (w : V) (hw : w ∉ p.verts)
    (hadj : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u) :
    (FourCycle.ofPathAndVert p w hw hadj).diagonals = {p.endpoints, {p.mid, w}} := by rfl

@[simp]
lemma FourCycle.ofPathAndVert_verts {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (p : ThreePath H) (w : V) (hw : w ∉ p.verts)
    (hadj : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u) :
    (FourCycle.ofPathAndVert p w hw hadj).verts = insert w p.verts := by
  ext z
  simp only [FourCycle.mem_verts_iff, FourCycle.ofPathAndVert_diagonals, mem_insert,
    mem_singleton, ThreePath.mem_verts_iff, exists_eq_or_imp, exists_eq_left]
  tauto

/-- Every `FourCycle H` arises as `FourCycle.ofVertices x₁ x₂ x₃ x₄` for four pairwise distinct
vertices forming a $4$-cycle in $G = \partial H$. -/
theorem FourCycle.exists_vertices {r : ℕ} {V : Type*} [DecidableEq V] {H : UniformHypergraph r V}
    (C : FourCycle H) :
    ∃ (x₁ x₂ x₃ x₄ : V) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
      (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
      (ha12 : H.primalGraph.Adj x₁ x₂) (ha23 : H.primalGraph.Adj x₂ x₃)
      (ha34 : H.primalGraph.Adj x₃ x₄) (ha41 : H.primalGraph.Adj x₄ x₁),
      C = FourCycle.ofVertices x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 ha12 ha23 ha34 ha41 := by
  rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
  have hd₁_in : d₁ ∈ C.diagonals := hd_eq ▸ mem_insert_self d₁ {d₂}
  have hd₂_in : d₂ ∈ C.diagonals := hd_eq ▸ mem_insert_of_mem (mem_singleton_self d₂)
  rcases card_eq_two.mp (C.card_mem_diagonals d₁ hd₁_in) with ⟨x₁, x₃, h13, rfl⟩
  rcases card_eq_two.mp (C.card_mem_diagonals d₂ hd₂_in) with ⟨x₂, x₄, h24, rfl⟩
  have hdisj := C.disjoint_diagonals {x₁, x₃} hd₁_in {x₂, x₄} hd₂_in hne
  have h12 : x₁ ≠ x₂ := fun h ↦ by
    subst h; exact (Finset.disjoint_left.mp hdisj) (a := x₁) (by simp) (by simp)
  have h14 : x₁ ≠ x₄ := fun h ↦ by
    subst h; exact (Finset.disjoint_left.mp hdisj) (a := x₁) (by simp) (by simp)
  have h23 : x₂ ≠ x₃ := fun h ↦ by
    subst h; exact (Finset.disjoint_left.mp hdisj) (a := x₂) (by simp) (by simp)
  have h34 : x₃ ≠ x₄ := fun h ↦ by
    subst h; exact (Finset.disjoint_left.mp hdisj) (a := x₃) (by simp) (by simp)
  have ha12 := C.adj_across {x₁, x₃} hd₁_in {x₂, x₄} hd₂_in hne
    x₁ (mem_insert_self _ _) x₂ (mem_insert_self _ _)
  have ha23 := (C.adj_across {x₁, x₃} hd₁_in {x₂, x₄} hd₂_in hne
    x₃ (mem_insert_of_mem (mem_singleton_self _)) x₂ (mem_insert_self _ _)).symm
  have ha34 := C.adj_across {x₁, x₃} hd₁_in {x₂, x₄} hd₂_in hne
    x₃ (mem_insert_of_mem (mem_singleton_self _)) x₄ (mem_insert_of_mem (mem_singleton_self _))
  have ha41 := (C.adj_across {x₁, x₃} hd₁_in {x₂, x₄} hd₂_in hne
    x₁ (mem_insert_self _ _) x₄ (mem_insert_of_mem (mem_singleton_self _))).symm
  exact ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, ha12, ha23, ha34, ha41,
    FourCycle.ext hd_eq⟩

/-- The finset of all $4$-cycles in $G = \partial H$ on a finite vertex type `V`. -/
noncomputable def fourCycles {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : Finset (FourCycle H) := by
  classical
  exact ((((univ : Finset V).powersetCard 2).powersetCard 2).filter fun ds ↦
    #ds = 2 ∧ (∀ d ∈ ds, #d = 2) ∧
    (∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁ ≠ d₂ → Disjoint d₁ d₂) ∧
    (∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁ ≠ d₂ → ∀ u ∈ d₁, ∀ v ∈ d₂, H.primalGraph.Adj u v)).attach.map
    ⟨fun ds ↦ ⟨ds.1, (mem_filter.mp ds.2).2.1, (mem_filter.mp ds.2).2.2.1,
      (mem_filter.mp ds.2).2.2.2.1, (mem_filter.mp ds.2).2.2.2.2⟩,
    fun a b h ↦ Subtype.ext (congrArg FourCycle.diagonals h)⟩

@[simp]
lemma mem_fourCycles {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (C : FourCycle H) : C ∈ fourCycles H := by
  classical
  rw [fourCycles, mem_map]
  have hsub : C.diagonals ⊆ (univ : Finset V).powersetCard 2 :=
    fun d hd ↦ mem_powersetCard.mpr ⟨subset_univ _, C.card_mem_diagonals d hd⟩
  refine ⟨⟨C.diagonals, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, C.card_diagonals⟩,
    C.card_diagonals, C.card_mem_diagonals, C.disjoint_diagonals, C.adj_across⟩⟩,
    mem_attach _ _, FourCycle.ext rfl⟩

noncomputable instance instFintypeFourCycle {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : Fintype (FourCycle H) where
  elems := fourCycles H
  complete := mem_fourCycles

/-- A $4$-cycle `C` in $G = \partial H$ is **rare** if the induced hypergraph
`H.induce C.verts` ($H[\{x_1, x_2, x_3, x_4\}]$) contains no two distinct hyperedges sharing
either diagonal pair of `C`. -/
def FourCycle.IsRare {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : FourCycle H) : Prop :=
  ¬ ∃ d ∈ C.diagonals, ∃ e₁ ∈ (H.induce C.verts).edges,
    ∃ e₂ ∈ (H.induce C.verts).edges, e₁ ≠ e₂ ∧ d ⊆ e₁ ∧ d ⊆ e₂

lemma FourCycle.isRare_def {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (C : FourCycle H) :
    C.IsRare = ¬ ∃ d ∈ C.diagonals, ∃ e₁ ∈ (H.induce C.verts).edges,
      ∃ e₂ ∈ (H.induce C.verts).edges, e₁ ≠ e₂ ∧ d ⊆ e₁ ∧ d ⊆ e₂ := by rfl

@[simp, grind =]
lemma FourCycle.isRare_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {C : FourCycle H} :
    C.IsRare ↔ ¬ ∃ d ∈ C.diagonals, ∃ e₁ ∈ (H.induce C.verts).edges,
      ∃ e₂ ∈ (H.induce C.verts).edges, e₁ ≠ e₂ ∧ d ⊆ e₁ ∧ d ⊆ e₂ := by rfl

instance instDecidablePredIsRare {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) :
    DecidablePred (FourCycle.IsRare (H := H)) :=
  fun C ↦ by
    rw [FourCycle.isRare_iff]
    infer_instance

/-- The finset of all rare $4$-cycles in $G = \partial H$. -/
noncomputable def rareFourCycles {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (FourCycle H) :=
  (fourCycles H).filter FourCycle.IsRare

lemma rareFourCycles_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    rareFourCycles H = (fourCycles H).filter FourCycle.IsRare := by rfl

@[simp, grind =]
lemma mem_rareFourCycles_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {C : FourCycle H} :
    C ∈ rareFourCycles H ↔ C.IsRare := by
  simp [rareFourCycles_def]

/-- A $3$-vertex path $xyz$ (`p : ThreePath H`) in $G = \partial H$ is **good** if
`{x, y, z} ∉ H.edges` and `p` does not lie in any rare $4$-cycle $wxyzw$ of $G$. -/
def ThreePath.IsGood {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (p : ThreePath H) : Prop :=
  p.verts ∉ H.edges ∧
    ¬ ∃ C : FourCycle H, C.IsRare ∧ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts

lemma ThreePath.isGood_def {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (p : ThreePath H) :
    p.IsGood = (p.verts ∉ H.edges ∧
      ¬ ∃ C : FourCycle H, C.IsRare ∧ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts) := by rfl

@[simp, grind =]
lemma ThreePath.isGood_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {p : ThreePath H} :
    p.IsGood ↔ p.verts ∉ H.edges ∧
      ¬ ∃ C : FourCycle H, C.IsRare ∧ p.endpoints ∈ C.diagonals ∧ p.mid ∈ C.verts := by rfl

/-- Vertex-level equivalence of `ThreePath.IsGood`: `p` is good iff `p.verts ∉ H.edges` and there
is no fourth vertex `w ∉ p.verts` adjacent in $G$ to both endpoints of `p` such that the resulting
$4$-cycle $wxyzw$ is rare. -/
theorem ThreePath.isGood_iff_not_exists_vert {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {p : ThreePath H} :
    p.IsGood ↔ p.verts ∉ H.edges ∧
      ¬ ∃ (w : V) (hw : w ∉ p.verts) (hadj : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u),
        (FourCycle.ofPathAndVert p w hw hadj).IsRare := by
  rw [ThreePath.isGood_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨C, hrare, hep, hmid⟩
    rcases card_eq_two.mp C.card_diagonals with ⟨d₁, d₂, hne, hd_eq⟩
    have hep_or : p.endpoints = d₁ ∨ p.endpoints = d₂ := by
      simpa [hd_eq] using hep
    have haux : ∀ (q : Finset V), C.diagonals = {p.endpoints, q} → p.endpoints ≠ q →
        ∃ (w : V) (hw : w ∉ p.verts) (hadj : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u),
          (FourCycle.ofPathAndVert p w hw hadj).IsRare := by
      intro q hC_eq hne_q
      have hq_in : q ∈ C.diagonals := hC_eq ▸ mem_insert_of_mem (mem_singleton_self q)
      have hmid_q : p.mid ∈ q := by
        rcases FourCycle.mem_verts_iff.mp hmid with ⟨d, hd, hmd⟩
        rw [hC_eq] at hd
        rcases mem_insert.mp hd with rfl | hd
        · exact absurd hmd p.mid_notMem_endpoints
        · rwa [mem_singleton.mp hd] at hmd
      have hq_card : #q = 2 := C.card_mem_diagonals q hq_in
      have hw_card : #(q.erase p.mid) = 1 := by rw [card_erase_of_mem hmid_q, hq_card]
      rcases card_eq_one.mp hw_card with ⟨w, hw_eq⟩
      have hw_mem_q : w ∈ q := by
        have : w ∈ q.erase p.mid := hw_eq ▸ mem_singleton_self w
        exact (mem_erase.mp this).2
      have hw_ne_mid : w ≠ p.mid := by
        have : w ∈ q.erase p.mid := hw_eq ▸ mem_singleton_self w
        exact (mem_erase.mp this).1
      have hq_pair : q = {p.mid, w} := by
        ext z
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hz
          by_cases hzm : z = p.mid
          · exact Or.inl hzm
          · have : z ∈ q.erase p.mid := mem_erase.mpr ⟨hzm, hz⟩
            exact Or.inr (mem_singleton.mp (hw_eq ▸ this))
        · rintro (rfl | rfl)
          · exact hmid_q
          · exact hw_mem_q
      have hdisj_pq : Disjoint p.endpoints q :=
        C.disjoint_diagonals p.endpoints hep q hq_in hne_q
      have hw_not_verts : w ∉ p.verts := by
        rw [ThreePath.mem_verts_iff, not_or]
        exact ⟨hw_ne_mid, fun hw_ep ↦ Finset.disjoint_left.mp hdisj_pq hw_ep hw_mem_q⟩
      have hadj_w : ∀ u ∈ p.endpoints, H.primalGraph.Adj w u :=
        fun u hu ↦ C.adj_across q hq_in p.endpoints hep hne_q.symm w hw_mem_q u hu
      refine ⟨w, hw_not_verts, hadj_w, ?_⟩
      convert hrare using 1
      exact FourCycle.ext (by simp [hC_eq, hq_pair])
    rcases hep_or with rfl | rfl
    · exact haux d₂ hd_eq hne
    · exact haux d₁ (hd_eq.trans (pair_comm d₁ p.endpoints)) hne.symm
  · rintro ⟨w, hw, hadj, hrare⟩
    refine ⟨_, hrare, mem_insert_self _ _, ?_⟩
    exact FourCycle.mem_verts_iff.mpr
      ⟨{p.mid, w}, mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩

noncomputable instance instDecidablePredIsGood {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) : DecidablePred (ThreePath.IsGood (H := H)) :=
  fun _ ↦ Classical.dec _

/-- The finset of all good $3$-vertex paths in $G = \partial H$. -/
noncomputable def goodPaths {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (ThreePath H) :=
  (threePaths H).filter ThreePath.IsGood

lemma goodPaths_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    goodPaths H = (threePaths H).filter ThreePath.IsGood := by rfl

@[simp, grind =]
lemma mem_goodPaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {p : ThreePath H} :
    p ∈ goodPaths H ↔ p.IsGood := by
  simp [goodPaths_def]

/-- The finset of all non-good $3$-vertex paths in $G = \partial H$. -/
noncomputable def nonGoodPaths {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : Finset (ThreePath H) :=
  (threePaths H).filter (fun p ↦ ¬ p.IsGood)

lemma nonGoodPaths_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    nonGoodPaths H = (threePaths H).filter (fun p ↦ ¬ p.IsGood) := by rfl

@[simp, grind =]
lemma mem_nonGoodPaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {p : ThreePath H} :
    p ∈ nonGoodPaths H ↔ ¬ p.IsGood := by
  simp [nonGoodPaths_def]

/-- Partition identity `#(goodPaths H) + #(nonGoodPaths H) = pathCount H`. -/
theorem card_goodPaths_add_card_nonGoodPaths {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    #(goodPaths H) + #(nonGoodPaths H) = pathCount H := by
  rw [goodPaths_def, nonGoodPaths_def, Finset.card_filter_add_card_filter_not,
    card_threePaths_eq_pathCount]

end FourCyclesAndGoodPaths

end Papers.arxiv_2606_07126
