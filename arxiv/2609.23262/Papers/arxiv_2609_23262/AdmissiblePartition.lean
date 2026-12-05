module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Gutin, Y. Hao, Y. Zhou, "An
   $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity", arXiv:2609.23262,
   https://arxiv.org/abs/2609.23262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2609_23262.Preliminaries

/-!
# Minimum Admissible Partitions and Attachment Compatibility

This module formalizes admissible vertex partitions, minimum admissible partitions, multi-part
partition merging, chosen spanning bipartite $k$-connected part graphs and bipartitions, boundary
matchings for non-singleton parts, initial attachment edge sets, and inter-part compatibility edge
bounds for G. Gutin, Y. Hao, and Y. Zhou, *An $O(k\log(n/k))$ Bound on Spanning Bipartite
Connectivity* (`arXiv:2609.23262`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23262.IsAdmissiblePartition` and
  `Papers.arxiv_2609_23262.IsMinAdmissiblePartition`: admissible partitions of `V` (each part is
  a singleton or has cardinality at least `d` and admits a spanning bipartite $k$-vertex-connected
  subgraph) and admissible partitions minimizing the number of parts.
* `Papers.arxiv_2609_23262.exists_isMinAdmissiblePartition`: existence of a minimum admissible
  partition, witnessed via the discrete singleton partition `⊥`.
* `Papers.arxiv_2609_23262.partOf`, `part_nonempty`, `one_le_card_part`,
  `exists_eq_singleton_of_card_eq_one`, `disjoint_parts_of_ne`, `existsUnique_part_mem`,
  `biUnion_univ_parts`, `card_biUnion_parts`, and `sum_card_parts_eq_card`: part-membership and
  cardinality API for `↥P.parts`.
* `Papers.arxiv_2609_23262.replaceParts`: merges a nonempty subset `W` of parts of a partition
  into their union, reducing the part count by `|W| - 1` (`card_parts_replaceParts`) and yielding
  minimality contradiction lemmas
  (`not_hasSpanningBipartiteKConnected_biUnion_of_isMinAdmissiblePartition`,
  `not_hasSpanningBipartiteKConnected_union_of_isMinAdmissiblePartition`).
* `Papers.arxiv_2609_23262.partGraph`, `Papers.arxiv_2609_23262.leftPart`, and
  `Papers.arxiv_2609_23262.rightPart`: chosen spanning bipartite $k$-connected subgraph $H_i$ and
  proper bipartition $(A_i, B_i)$ on each part $V_i$ (with $H_i = \bot$, $A_i = \varnothing$, and
  $B_i = V_i$ on singleton parts).
* `Papers.arxiv_2609_23262.exists_boundary_matching_of_isMinAdmissiblePartition` and
  `Papers.arxiv_2609_23262.exists_subgraph_boundary_matching_of_isMinAdmissiblePartition`: when
  $|\mathcal{P}| \ge 2$ and $G$ is $(d + 2k - 3)$-vertex-connected, every non-singleton part admits
  a boundary matching of size $d$ into its complement.
* `Papers.arxiv_2609_23262.attachmentEdges`: initial attachment edge set $S_i$ of size $d$ for
  non-singleton parts and equal to the full incident star of $v_i$ for singleton parts $\{v_i\}$.
* `Papers.arxiv_2609_23262.compatEdgesP`, `Papers.arxiv_2609_23262.compatEdgesQ`,
  `Papers.arxiv_2609_23262.compatCountP`, `Papers.arxiv_2609_23262.compatCountQ`, and
  `Papers.arxiv_2609_23262.compatCount_le_sub_one`: compatibility classes and counts $p_{ij}$ and
  $q_{ij}$ between distinct parts, their partition identity summing to $|S_i|$, singleton neighbor
  identities, and the upper bound $p_{ij}, q_{ij} \le k - 1$.

## Source correspondence

* Section 3 (lines 111–116): admissible and minimum admissible partitions
  (`IsAdmissiblePartition`, `IsMinAdmissiblePartition`, `isAdmissiblePartition_bot`,
  `exists_isMinAdmissiblePartition`, `replaceParts`), chosen part subgraphs $H_i$ (`partGraph`),
  and bipartitions $(A_i, B_i)$ (`leftPart`, `rightPart`).
* Section 3, Lemma 3.1 (`\label{lem:boundary}`, lines 117–128):
  `exists_boundary_matching_of_isMinAdmissiblePartition` and
  `exists_subgraph_boundary_matching_of_isMinAdmissiblePartition`.
* Section 3, initial attachment sets $S_i$ and eq. (2) (`\label{eq:initial-sizes}`, lines 130–140):
  `attachmentEdges`, `card_attachmentEdges_of_one_lt`, `card_attachmentEdges_of_singleton`, and
  `le_card_attachmentEdges_of_card_eq_one`.
* Section 3, compatibility counts $p_{ij}, q_{ij}$ and Lemma 3.2 (`\label{lem:compatibility}`,
  lines 142–163): `compatEdgesP`, `compatEdgesQ`, `compatCountP`, `compatCountQ`,
  `sum_compatCount_eq_card_attachmentEdges`, `compatCountP_eq_card_filter_of_singleton`,
  `compatCountQ_eq_card_filter_of_singleton`, and `compatCount_le_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23262

/-! ### Admissible and minimum admissible partitions -/

/-- A finite partition `P` of `Finset.univ : Finset V` is admissible with respect to `(G, k, d)` if
every part `U ∈ P.parts` is either a singleton or has at least `d` vertices and induces a subgraph
containing a spanning bipartite `k`-vertex-connected subgraph. -/
@[expose]
def IsAdmissiblePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ U ∈ P.parts, U.card = 1 ∨
    (d ≤ U.card ∧ HasSpanningBipartiteKConnected (G.induce (U : Set V)) k)

/-- Definitional unfolding of `IsAdmissiblePartition`. -/
theorem isAdmissiblePartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) (P : Finpartition (Finset.univ : Finset V)) :
    IsAdmissiblePartition G k d P =
      (∀ U ∈ P.parts, U.card = 1 ∨
        (d ≤ U.card ∧ HasSpanningBipartiteKConnected (G.induce (U : Set V)) k)) := by
  rfl

/-- Characterization of `IsAdmissiblePartition` on the parts of `P`. -/
@[simp, grind =]
theorem isAdmissiblePartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)} :
    IsAdmissiblePartition G k d P ↔
      ∀ U ∈ P.parts, U.card = 1 ∨
        (d ≤ U.card ∧ HasSpanningBipartiteKConnected (G.induce (U : Set V)) k) := by
  rfl

/-- A partition `P` of `Finset.univ : Finset V` is a minimum admissible partition if it is
admissible and has at most as many parts as every other admissible partition. -/
@[expose]
def IsMinAdmissiblePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsAdmissiblePartition G k d P ∧
    ∀ P' : Finpartition (Finset.univ : Finset V),
      IsAdmissiblePartition G k d P' → P.parts.card ≤ P'.parts.card

/-- Definitional unfolding of `IsMinAdmissiblePartition`. -/
theorem isMinAdmissiblePartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) (P : Finpartition (Finset.univ : Finset V)) :
    IsMinAdmissiblePartition G k d P =
      (IsAdmissiblePartition G k d P ∧
        ∀ P' : Finpartition (Finset.univ : Finset V),
          IsAdmissiblePartition G k d P' → P.parts.card ≤ P'.parts.card) := by
  rfl

/-- Characterization of `IsMinAdmissiblePartition` via admissibility and part-count minimality. -/
@[simp, grind =]
theorem isMinAdmissiblePartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)} :
    IsMinAdmissiblePartition G k d P ↔
      IsAdmissiblePartition G k d P ∧
        ∀ P' : Finpartition (Finset.univ : Finset V),
          IsAdmissiblePartition G k d P' → P.parts.card ≤ P'.parts.card := by
  rfl

/-- The discrete partition `⊥` into singletons is admissible for all `G`, `k`, and `d`. -/
theorem isAdmissiblePartition_bot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) :
    IsAdmissiblePartition G k d (⊥ : Finpartition (Finset.univ : Finset V)) := by
  intro U hU
  obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.mp hU
  exact Or.inl (Finset.card_singleton v)

/-- Every finite simple graph admits a minimum admissible partition for any parameters `k` and
`d`. -/
theorem exists_isMinAdmissiblePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k d : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset V), IsMinAdmissiblePartition G k d P := by
  let S : Set ℕ := {m : ℕ | ∃ P : Finpartition (Finset.univ : Finset V),
    IsAdmissiblePartition G k d P ∧ P.parts.card = m}
  have hS : S.Nonempty := ⟨(⊥ : Finpartition (Finset.univ : Finset V)).parts.card,
    ⊥, isAdmissiblePartition_bot G k d, rfl⟩
  obtain ⟨P, hPadm, hPcard⟩ := Nat.sInf_mem hS
  exact ⟨P, hPadm, fun P' hP' ↦ hPcard ▸ Nat.sInf_le ⟨P', hP', rfl⟩⟩

/-! ### Basic API for partition parts -/

/-- Every part of a `Finpartition` of `Finset.univ` is nonempty. -/
theorem part_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) :
    i.1.Nonempty :=
  P.nonempty_of_mem_parts i.2

/-- Every part of a `Finpartition` of `Finset.univ` has cardinality at least `1`. -/
theorem one_le_card_part {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) :
    1 ≤ i.1.card :=
  Finset.card_pos.mpr (part_nonempty P i)

/-- Every part of an admissible partition either has size `1` or has size at least `d`. -/
theorem card_part_eq_one_or_le_of_isAdmissiblePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    i.1.card = 1 ∨ d ≤ i.1.card :=
  (hP i.1 i.2).imp_right And.left

/-- A finset of cardinality `1` is a singleton `{v}`. -/
theorem exists_eq_singleton_of_card_eq_one {V : Type*} {U : Finset V} (hU : U.card = 1) :
    ∃ v : V, U = {v} :=
  Finset.card_eq_one.mp hU

/-- Distinct parts of a partition `P` are disjoint. -/
theorem disjoint_parts_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {i j : ↥P.parts} (hij : i ≠ j) :
    Disjoint i.1 j.1 :=
  P.disjoint i.2 j.2 (Subtype.coe_ne_coe.mpr hij)

/-- Every vertex `v : V` belongs to a unique part `i : ↥P.parts` of `P`. -/
theorem existsUnique_part_mem {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    ∃! i : ↥P.parts, v ∈ i.1 := by
  refine ⟨⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩, P.mem_part (Finset.mem_univ v), ?_⟩
  intro j hj
  exact Subtype.ext (P.part_eq_of_mem j.2 hj).symm

/-- The unique part `i : ↥P.parts` containing a vertex `v : V`. -/
def partOf {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (v : V) : ↥P.parts :=
  ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩

/-- Every vertex belongs to its containing part `partOf P v`. -/
@[simp]
theorem mem_partOf {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    v ∈ (partOf P v).1 := by
  exact P.mem_part (Finset.mem_univ v)

/-- `partOf P v = i` holds if and only if `v ∈ i.1`. -/
@[simp]
theorem partOf_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} {v : V} {i : ↥P.parts} :
    partOf P v = i ↔ v ∈ i.1 := by
  exact ⟨fun h ↦ h ▸ mem_partOf P v, fun hv ↦ Subtype.ext (P.part_eq_of_mem i.2 hv)⟩

/-- The union of all attached parts of `P` is `Finset.univ`. -/
private theorem biUnion_attach_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    P.parts.attach.biUnion Subtype.val = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨partOf P v, mem_partOf P v⟩⟩

/-- The union of all parts indexed by `↥P.parts` is `Finset.univ`. -/
theorem biUnion_univ_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    (Finset.univ : Finset ↥P.parts).biUnion Subtype.val = Finset.univ := by
  rw [Finset.univ_eq_attach, biUnion_attach_parts]

/-- The cardinality of the union of a subset `W` of parts equals the sum of their cardinalities. -/
theorem card_biUnion_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (W : Finset ↥P.parts) :
    (W.biUnion Subtype.val).card = ∑ i ∈ W, i.1.card :=
  Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_parts_of_ne hij

/-- The cardinalities of all parts in `↥P.parts` sum to `Fintype.card V`. -/
theorem sum_card_parts_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    ∑ i : ↥P.parts, i.1.card = Fintype.card V := by
  rw [← card_biUnion_parts P Finset.univ, biUnion_univ_parts, Finset.card_univ]

/-- In an admissible partition, if the union of a family `W` of parts has fewer than `d` vertices,
then every part in `W` is a singleton. -/
theorem card_part_eq_one_of_card_biUnion_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {W : Finset ↥P.parts}
    (hlt : (W.biUnion Subtype.val).card < d) {i : ↥P.parts} (hi : i ∈ W) :
    i.1.card = 1 := by
  have hle : i.1.card ≤ (W.biUnion Subtype.val).card :=
    Finset.card_le_card (Finset.subset_biUnion_of_mem Subtype.val hi)
  exact (card_part_eq_one_or_le_of_isAdmissiblePartition hP i).resolve_right (by omega)

/-! ### Merging a subset of parts (`replaceParts`) -/

/-- Given a partition `P` of `Finset.univ` and a nonempty subset `W` of its parts, `replaceParts`
replaces the parts in `W` by their single union `W.biUnion Subtype.val`. -/
def replaceParts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (W : Finset ↥P.parts) (hW : W.Nonempty) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique
    ((P.parts \ W.image Subtype.val) ∪ {W.biUnion Subtype.val})
    (fun p _ ↦ Finset.subset_univ p)
    (fun v _ ↦ by
      let i : ↥P.parts := partOf P v
      have hvi : v ∈ i.1 := mem_partOf P v
      by_cases hiW : i ∈ W
      · refine ⟨W.biUnion Subtype.val, ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
          Finset.mem_biUnion.mpr ⟨i, hiW, hvi⟩⟩, ?_⟩
        rintro t ⟨ht, hvt⟩
        rcases Finset.mem_union.mp ht with ht_sdiff | ht_sing
        · obtain ⟨htP, htnotW⟩ := Finset.mem_sdiff.mp ht_sdiff
          have hti : t = i.1 := P.eq_of_mem_parts htP i.2 hvt hvi
          exact (htnotW (hti ▸ Finset.mem_image_of_mem Subtype.val hiW)).elim
        · exact Finset.mem_singleton.mp ht_sing
      · have hi_sdiff : i.1 ∈ P.parts \ W.image Subtype.val := by
          refine Finset.mem_sdiff.mpr ⟨i.2, fun himg ↦ ?_⟩
          obtain ⟨j, hjW, hji⟩ := Finset.mem_image.mp himg
          exact hiW (Subtype.ext hji ▸ hjW)
        refine ⟨i.1, ⟨Finset.mem_union_left _ hi_sdiff, hvi⟩, ?_⟩
        rintro t ⟨ht, hvt⟩
        rcases Finset.mem_union.mp ht with ht_sdiff | ht_sing
        · exact P.eq_of_mem_parts (Finset.mem_sdiff.mp ht_sdiff).1 i.2 hvt hvi
        · rw [Finset.mem_singleton.mp ht_sing] at hvt
          obtain ⟨j, hjW, hvj⟩ := Finset.mem_biUnion.mp hvt
          have hji : j = i := Subtype.ext (P.eq_of_mem_parts j.2 i.2 hvj hvi)
          exact (hiW (hji ▸ hjW)).elim)
    (fun hempty ↦ by
      rcases Finset.mem_union.mp hempty with h_sdiff | h_sing
      · exact P.empty_notMem_parts (Finset.mem_sdiff.mp h_sdiff).1
      · obtain ⟨i₀, hi₀W⟩ := hW
        obtain ⟨x, hx⟩ := part_nonempty P i₀
        have hx_mem : x ∈ W.biUnion Subtype.val := Finset.mem_biUnion.mpr ⟨i₀, hi₀W, hx⟩
        rw [← Finset.mem_singleton.mp h_sing] at hx_mem
        exact Finset.notMem_empty x hx_mem)

/-- Explicit formula for the parts of `replaceParts P W hW`. -/
@[simp, grind =]
theorem parts_replaceParts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (W : Finset ↥P.parts) (hW : W.Nonempty) :
    (replaceParts P W hW).parts = (P.parts \ W.image Subtype.val) ∪ {W.biUnion Subtype.val} := by
  rfl

/-- Merging `W` into a single part satisfies
`|(replaceParts P W hW).parts| + |W| = |P.parts| + 1`. -/
theorem card_parts_replaceParts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (W : Finset ↥P.parts) (hW : W.Nonempty) :
    (replaceParts P W hW).parts.card + W.card = P.parts.card + 1 := by
  rw [parts_replaceParts]
  have hnotMem : W.biUnion Subtype.val ∉ P.parts \ W.image Subtype.val := by
    intro hmem
    obtain ⟨hPmem, hnotImg⟩ := Finset.mem_sdiff.mp hmem
    obtain ⟨i₀, hi₀W⟩ := hW
    obtain ⟨x, hx⟩ := part_nonempty P i₀
    have hxU : x ∈ W.biUnion Subtype.val := Finset.mem_biUnion.mpr ⟨i₀, hi₀W, hx⟩
    have heq : W.biUnion Subtype.val = i₀.1 := P.eq_of_mem_parts hPmem i₀.2 hxU hx
    exact hnotImg (heq ▸ Finset.mem_image_of_mem Subtype.val hi₀W)
  have hsub : W.image Subtype.val ⊆ P.parts := by
    intro U hU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
    exact i.2
  have hcard_union :
      ((P.parts \ W.image Subtype.val) ∪ {W.biUnion Subtype.val}).card =
        (P.parts \ W.image Subtype.val).card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnotMem),
      Finset.card_singleton]
  have hcard_sdiff : (P.parts \ W.image Subtype.val).card + W.card = P.parts.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rwa [Finset.card_image_of_injective W Subtype.val_injective] at h
  omega

/-- Merging at least two parts strictly reduces the number of parts in the partition. -/
theorem card_parts_replaceParts_lt {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {W : Finset ↥P.parts} (hW : W.Nonempty)
    (hW2 : 2 ≤ W.card) :
    (replaceParts P W hW).parts.card < P.parts.card := by
  have hcard := card_parts_replaceParts P W hW
  omega

/-- If `P` is admissible and the union of `W` has at least `d` vertices and supports a spanning
bipartite `k`-vertex-connected subgraph, then `replaceParts P W hW` is also admissible. -/
theorem isAdmissiblePartition_replaceParts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {W : Finset ↥P.parts} (hW : W.Nonempty)
    (hd : d ≤ (W.biUnion Subtype.val).card)
    (hspan : HasSpanningBipartiteKConnected
      (G.induce ((W.biUnion Subtype.val : Finset V) : Set V)) k) :
    IsAdmissiblePartition G k d (replaceParts P W hW) := by
  intro U hU
  rw [parts_replaceParts] at hU
  rcases Finset.mem_union.mp hU with h_sdiff | h_sing
  · exact hP U (Finset.mem_sdiff.mp h_sdiff).1
  · rw [Finset.mem_singleton.mp h_sing]
    exact Or.inr ⟨hd, hspan⟩

/-- In a minimum admissible partition `P`, the union of any family `W` of at least two parts with
total cardinality at least `d` cannot admit a spanning bipartite `k`-vertex-connected subgraph. -/
theorem not_hasSpanningBipartiteKConnected_biUnion_of_isMinAdmissiblePartition
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k d : ℕ}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsMinAdmissiblePartition G k d P)
    {W : Finset ↥P.parts} (hW2 : 2 ≤ W.card) (hd : d ≤ (W.biUnion Subtype.val).card) :
    ¬ HasSpanningBipartiteKConnected
      (G.induce ((W.biUnion Subtype.val : Finset V) : Set V)) k := by
  intro hspan
  have hW : W.Nonempty := Finset.card_pos.mp (by omega)
  have hadm := isAdmissiblePartition_replaceParts hP.1 hW hd hspan
  have hmin := hP.2 (replaceParts P W hW) hadm
  have hlt := card_parts_replaceParts_lt P hW hW2
  omega

/-- Two-part minimality obstruction: in a minimum admissible partition `P`, the union of any two
distinct parts `i ≠ j` with `d ≤ (i.1 ∪ j.1).card` cannot admit a spanning bipartite
`k`-vertex-connected subgraph. -/
theorem not_hasSpanningBipartiteKConnected_union_of_isMinAdmissiblePartition
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k d : ℕ}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsMinAdmissiblePartition G k d P)
    {i j : ↥P.parts} (hij : i ≠ j) (hd : d ≤ (i.1 ∪ j.1).card) :
    ¬ HasSpanningBipartiteKConnected (G.induce ((i.1 ∪ j.1 : Finset V) : Set V)) k := by
  let W : Finset ↥P.parts := {i, j}
  have hW2 : 2 ≤ W.card := by rw [Finset.card_pair hij]
  have hbiUnion : W.biUnion Subtype.val = i.1 ∪ j.1 := by
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
  rw [← hbiUnion] at hd ⊢
  exact not_hasSpanningBipartiteKConnected_biUnion_of_isMinAdmissiblePartition hP hW2 hd

/-! ### Chosen part subgraphs $H_i$ and proper bipartitions $(A_i, B_i)$ -/

private theorem exists_partGraph_of_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (h1 : i.1.card ≠ 1) :
    ∃ H : SimpleGraph ↥(i.1 : Set V),
      H ≤ G.induce (i.1 : Set V) ∧ H.IsBipartite ∧ H.IsVertexConnected k :=
  hasSpanningBipartiteKConnected_iff.mp ((hP i.1 i.2).resolve_left h1).2

/-- Chosen spanning subgraph $H_i$ on part $V_i$: the edgeless graph `⊥` when $|V_i| = 1$, and a
chosen spanning bipartite `k`-vertex-connected subgraph of `G[V_i]` when $|V_i| > 1$. -/
noncomputable def partGraph {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) : SimpleGraph ↥(i.1 : Set V) :=
  if h1 : i.1.card = 1 then ⊥ else (exists_partGraph_of_ne_one hP h1).choose

/-- Every chosen part graph `partGraph hP i` is a spanning subgraph of `G.induce (i.1 : Set V)`. -/
theorem partGraph_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    partGraph hP i ≤ G.induce (i.1 : Set V) := by
  dsimp only [partGraph]
  split_ifs with h1
  · exact bot_le
  · exact (exists_partGraph_of_ne_one hP h1).choose_spec.1

/-- On a singleton part (`i.1.card = 1`), `partGraph hP i` is `⊥`. -/
theorem partGraph_eq_bot_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (h1 : i.1.card = 1) :
    partGraph hP i = ⊥ := by
  dsimp only [partGraph]
  split_ifs
  rfl

/-- Every chosen part graph `partGraph hP i` is bipartite. -/
theorem partGraph_isBipartite {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    (partGraph hP i).IsBipartite := by
  dsimp only [partGraph]
  split_ifs with h1
  · exact SimpleGraph.IsBipartite.bot _
  · exact (exists_partGraph_of_ne_one hP h1).choose_spec.2.1

/-- On a non-singleton part (`1 < i.1.card`), `partGraph hP i` is `k`-vertex-connected. -/
theorem partGraph_isVertexConnected_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (hgt : 1 < i.1.card) :
    (partGraph hP i).IsVertexConnected k := by
  dsimp only [partGraph]
  split_ifs with h1
  · omega
  · exact (exists_partGraph_of_ne_one hP h1).choose_spec.2.2

/-- Every non-singleton part (`1 < i.1.card`) of an admissible partition has size at least `d`. -/
theorem card_part_ge_of_one_lt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (hgt : 1 < i.1.card) :
    d ≤ i.1.card := by
  rcases hP i.1 i.2 with h1 | ⟨hd, -⟩
  · omega
  · exact hd

/-- Chosen proper `2`-coloring of `partGraph hP i`, shared by `leftPart` and `rightPart`. -/
private noncomputable def partColoring {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    (partGraph hP i).Coloring (Fin 2) :=
  (partGraph_isBipartite hP i).some

/-- First bipartition class $A_i$ of part $V_i$: empty if $|V_i| = 1$, and color class `0` of the
chosen 2-coloring of `partGraph hP i` if $|V_i| > 1$. -/
noncomputable def leftPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) : Finset V :=
  if i.1.card = 1 then ∅
  else i.1.filter fun v ↦ if hv : v ∈ i.1 then partColoring hP i ⟨v, hv⟩ = 0 else False

/-- Second bipartition class $B_i$ of part $V_i$: all of $V_i$ if $|V_i| = 1$, and color class `1`
of the chosen 2-coloring of `partGraph hP i` if $|V_i| > 1$. -/
noncomputable def rightPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) : Finset V :=
  if i.1.card = 1 then i.1
  else i.1.filter fun v ↦ if hv : v ∈ i.1 then partColoring hP i ⟨v, hv⟩ = 1 else False

/-- On a singleton part (`i.1.card = 1`), `leftPart hP i = ∅`. -/
theorem leftPart_eq_empty_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (h1 : i.1.card = 1) :
    leftPart hP i = ∅ := by
  dsimp only [leftPart]
  split_ifs
  rfl

/-- On a singleton part (`i.1.card = 1`), `rightPart hP i = i.1`. -/
theorem rightPart_eq_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) {i : ↥P.parts} (h1 : i.1.card = 1) :
    rightPart hP i = i.1 := by
  dsimp only [rightPart]
  split_ifs
  rfl

/-- `leftPart hP i` is always a subset of `i.1`. -/
theorem leftPart_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    leftPart hP i ⊆ i.1 := by
  dsimp only [leftPart]
  split_ifs
  · exact Finset.empty_subset _
  · exact Finset.filter_subset _ _

/-- `rightPart hP i` is always a subset of `i.1`. -/
theorem rightPart_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    rightPart hP i ⊆ i.1 := by
  dsimp only [rightPart]
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.filter_subset _ _

/-- The classes `leftPart hP i` and `rightPart hP i` are disjoint for every part `i`. -/
theorem disjoint_leftPart_rightPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    Disjoint (leftPart hP i) (rightPart hP i) := by
  dsimp only [leftPart, rightPart]
  split_ifs with h1
  · exact Finset.disjoint_empty_left _
  · rw [Finset.disjoint_left]
    intro v hvL hvR
    obtain ⟨hv, hc0⟩ := Finset.mem_filter.mp hvL
    obtain ⟨-, hc1⟩ := Finset.mem_filter.mp hvR
    simp only [hv, ↓reduceDIte] at hc0 hc1
    rw [hc0] at hc1
    exact Fin.zero_ne_one hc1

/-- The classes `leftPart hP i` and `rightPart hP i` cover `i.1` for every part `i`. -/
theorem leftPart_union_rightPart {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    leftPart hP i ∪ rightPart hP i = i.1 := by
  dsimp only [leftPart, rightPart]
  split_ifs with h1
  · exact Finset.empty_union _
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    simp only [hv, ↓reduceDIte, true_and]
    match hcol : partColoring hP i ⟨v, hv⟩ with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr rfl

/-- Every edge of `partGraph hP i` connects `leftPart hP i` to `rightPart hP i`. -/
theorem partGraph_adj_mem_leftPart_rightPart {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsAdmissiblePartition G k d P) (i : ↥P.parts) :
    ∀ ⦃x y : ↥(i.1 : Set V)⦄, (partGraph hP i).Adj x y →
      ((x : V) ∈ leftPart hP i ∧ (y : V) ∈ rightPart hP i) ∨
        ((x : V) ∈ rightPart hP i ∧ (y : V) ∈ leftPart hP i) := by
  intro x y hadj
  by_cases h1 : i.1.card = 1
  · rw [partGraph_eq_bot_of_card_eq_one hP h1] at hadj
    exact hadj.elim
  · have hne : partColoring hP i x ≠ partColoring hP i y := (partColoring hP i).valid hadj
    have hx : (x : V) ∈ i.1 := x.2
    have hy : (y : V) ∈ i.1 := y.2
    dsimp only [leftPart, rightPart]
    split_ifs
    simp only [Finset.mem_filter, hx, hy, ↓reduceDIte, true_and]
    change (partColoring hP i x = 0 ∧ partColoring hP i y = 1) ∨
      (partColoring hP i x = 1 ∧ partColoring hP i y = 0)
    match hcx : partColoring hP i x, hcy : partColoring hP i y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hne (by rw [hcx, hcy])).elim
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl ⟨rfl, rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr ⟨rfl, rfl⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hne (by rw [hcx, hcy])).elim

/-! ### Boundary matchings for non-singleton parts -/

/-- If `C` covers all edges of `G` between `U` and `Uᶜ`, then no walk in `G - C` can start in `U`
and end outside `U`. -/
private theorem walk_mem_of_isVertexCover_between_compl {V : Type*} {G : SimpleGraph V}
    {U C : Finset V}
    (hcover : (G.between (U : Set V) ((U : Set V)ᶜ)).IsVertexCover (C : Set V))
    {x y : ↥((C : Set V)ᶜ)} (p : (G.induce (C : Set V)ᶜ).Walk x y) (hx : x.1 ∈ U) :
    y.1 ∈ U := by
  induction p with
  | nil => exact hx
  | @cons u z w hadj rest ih =>
    apply ih
    by_contra hzU
    rcases (isVertexCover_between_compl_iff.mp hcover) u.1 hx z.1 hzU hadj with huC | hzC
    · exact u.2 huC
    · exact z.2 hzC

/-- If $k \ge 2$, $d \ge 2k$, $\mathcal{P}$ is a minimum admissible partition with at least two
parts, and $G$ is $(d + 2k - 3)$-vertex-connected, then every non-singleton part $V_i$ admits a
matching $S$ of $d$ pairwise vertex-disjoint edges in $E_G(V_i, V(G) \setminus V_i)$. -/
theorem exists_boundary_matching_of_isMinAdmissiblePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) (hi : 1 < i.1.card) :
    ∃ S : Finset (Sym2 V), S.card = d ∧ (∀ e ∈ S, e ∈ G.edgeSet) ∧
      (∀ e ∈ S, ∃ u ∈ i.1, ∃ w ∈ Finset.univ \ i.1, e = s(u, w)) ∧
      ∀ ⦃e₁⦄, e₁ ∈ S → ∀ ⦃e₂⦄, e₂ ∈ S → ∀ ⦃x⦄, x ∈ e₁ → x ∈ e₂ → e₁ = e₂ := by
  classical
  have hdi : d ≤ i.1.card := card_part_ge_of_one_lt hP.1 hi
  rcases exists_boundary_matching_or_cover G i.1 hdi with
      ⟨S, hScard, hSG, hSend, hSdisj⟩ | ⟨C, hClt, hcover⟩
  · exact ⟨S, hScard, fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hSG he), hSend, hSdisj⟩
  exfalso
  let Ubar : Finset V := Finset.univ \ i.1
  obtain ⟨u₀, hu₀U, hu₀C⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := C) (t := i.1) (by omega)
  have hCconn : (G.induce (C : Set V)ᶜ).Connected :=
    ((isVertexConnected_iff_card_and_induce_connected G (by omega)).mp hconn).2 C (by omega)
  have hUbar_sub : Ubar ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨p⟩ := hCconn.preconnected ⟨u₀, hu₀C⟩ ⟨w, hwC⟩
    exact (Finset.mem_sdiff.mp hw).2 (walk_mem_of_isVertexCover_between_compl hcover p hu₀U)
  have hUbar_lt : Ubar.card < d := (Finset.card_le_card hUbar_sub).trans_lt hClt
  obtain ⟨j, -, hij'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i} : Finset ↥P.parts)) (t := Finset.univ)
    (by rw [Finset.card_singleton, Finset.card_univ, Fintype.card_coe]; omega)
  have hij : j ≠ i := Finset.notMem_singleton.mp hij'
  have hj_sub : j.1 ⊆ Ubar := fun x hxj ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp (disjoint_parts_of_ne hij) hxj⟩
  have hj_lt : j.1.card < d := (Finset.card_le_card hj_sub).trans_lt hUbar_lt
  have hj_one : j.1.card = 1 :=
    (card_part_eq_one_or_le_of_isAdmissiblePartition hP.1 j).resolve_right (by omega)
  obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one hj_one
  have hv_Ubar : v ∈ Ubar := hj_sub (hv ▸ Finset.mem_singleton_self v)
  have hv_not_i : v ∉ i.1 := (Finset.mem_sdiff.mp hv_Ubar).2
  have hv_i_le : (i.1.filter (G.Adj v ·)).card ≤ 2 * k - 2 := by
    by_contra! hgt
    have hcard_union :
        (i.1.filter (G.Adj v ·)).card ≤
          ((leftPart hP.1 i).filter (G.Adj v ·)).card +
            ((rightPart hP.1 i).filter (G.Adj v ·)).card := by
      conv_lhs => rw [← leftPart_union_rightPart hP.1 i, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hkAB : k ≤ ((leftPart hP.1 i).filter (G.Adj v ·)).card ∨
        k ≤ ((rightPart hP.1 i).filter (G.Adj v ·)).card := by omega
    have hspan := hasSpanningBipartiteKConnected_finset_insert_of_neighbors
      (partGraph_le hP.1 i) (partGraph_isVertexConnected_of_one_lt hP.1 hi)
      (disjoint_leftPart_rightPart hP.1 i) (leftPart_union_rightPart hP.1 i)
      (partGraph_adj_mem_leftPart_rightPart hP.1 i) hv_not_i hkAB
    have hins_eq : insert v i.1 = i.1 ∪ j.1 := by
      rw [hv, Finset.union_comm, Finset.singleton_union]
    rw [hins_eq] at hspan
    have hd_ij : d ≤ (i.1 ∪ j.1).card :=
      hdi.trans (Finset.card_le_card Finset.subset_union_left)
    exact not_hasSpanningBipartiteKConnected_union_of_isMinAdmissiblePartition
      hP hij.symm hd_ij hspan
  have hN_sub : G.neighborFinset v ⊆ i.1.filter (G.Adj v ·) ∪ Ubar.erase v := by
    intro x hx
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    by_cases hxi : x ∈ i.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxi, hadj⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxi⟩⟩)
  have hdeg_le : G.degree v ≤ (i.1.filter (G.Adj v ·)).card + (Ubar.erase v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hN_sub).trans (Finset.card_union_le _ _)
  have herase_card : (Ubar.erase v).card = Ubar.card - 1 := Finset.card_erase_of_mem hv_Ubar
  have hUbar_pos : 1 ≤ Ubar.card := Finset.card_pos.mpr ⟨v, hv_Ubar⟩
  have hdeg_ge : d + 2 * k - 3 ≤ G.degree v :=
    le_degree_of_isVertexConnected (by omega) hconn v
  omega

/-- Subgraph formulation of the boundary matching existence theorem: under the same hypotheses,
`G` contains a matching subgraph `M` of size at least `d` with all edges crossing between `i.1` and
`(i.1 : Set V)ᶜ`. -/
theorem exists_subgraph_boundary_matching_of_isMinAdmissiblePartition
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k d : ℕ}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) (hi : 1 < i.1.card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (d : ℕ∞) ≤ M.edgeSet.encard ∧
      M.edgeSet ⊆ (G.between (i.1 : Set V) ((i.1 : Set V)ᶜ)).edgeSet := by
  obtain ⟨S, hScard, hSedge, hSend, hSdisj⟩ :=
    exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ S, v ∈ e}
      Adj u v := s(u, v) ∈ S
      adj_sub := fun huv ↦ hSedge _ huv
      edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
      symm.symm := fun u v huv ↦ by rwa [Sym2.eq_swap] }
  have hMedgeSet : M.edgeSet = (S : Set (Sym2 V)) := Set.ext (Sym2.ind fun _ _ ↦ Iff.rfl)
  have hMuniq : ∀ {v w₁ w₂ : V}, s(v, w₁) ∈ S → s(v, w₂) ∈ S → w₁ = w₂ := fun h₁ h₂ ↦ by
    have heq := hSdisj h₁ h₂ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((hSedge _ h₁).ne rfl).elim
  have hMmatch : M.IsMatching := by
    rintro v ⟨e, heS, hve⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, heS, fun _ hy ↦ hMuniq hy heS⟩
    · have heS' : s(v, a) ∈ S := by rwa [Sym2.eq_swap]
      exact ⟨a, heS', fun _ hy ↦ hMuniq hy heS'⟩
  refine ⟨M, hMmatch, ?_, ?_⟩
  · rw [hMedgeSet, Set.encard_coe_eq_coe_finsetCard, hScard]
  · intro e he
    have heS : e ∈ S := Finset.mem_coe.mp (hMedgeSet ▸ he)
    obtain ⟨u, hu, w, hw, rfl⟩ := hSend e heS
    exact ⟨hSedge _ heS, Or.inl ⟨hu, (Finset.mem_sdiff.mp hw).2⟩⟩

/-! ### Initial attachment edge sets $S_i$ -/

/-- Initial attachment edge set $S_i$ for part $V_i$: a chosen boundary matching of size $d$ when
$|V_i| > 1$, and the full set of edges of $G$ incident with the unique vertex of $V_i$ when
$|V_i| = 1$. -/
noncomputable def attachmentEdges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) : Finset (Sym2 V) :=
  if hi : 1 < i.1.card then
    (exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi).choose
  else
    (Set.toFinite {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ u ∈ i.1, u ∈ e}).toFinset

/-- Every attachment edge in `attachmentEdges` belongs to `G.edgeSet`. -/
theorem attachmentEdges_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) :
    ∀ e ∈ attachmentEdges hk hd hP ht hconn i, e ∈ G.edgeSet := by
  intro e he
  dsimp only [attachmentEdges] at he
  split_ifs at he with hi
  · exact (exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi).choose_spec
      |>.2.1 e he
  · exact ((Set.Finite.mem_toFinset _).mp he).1

/-- Every attachment edge in `attachmentEdges` has one endpoint in `i.1` and one endpoint in
`Finset.univ \ i.1`. -/
theorem attachmentEdges_endpoints {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) :
    ∀ e ∈ attachmentEdges hk hd hP ht hconn i,
      ∃ u ∈ i.1, ∃ w ∈ Finset.univ \ i.1, e = s(u, w) := by
  intro e he
  dsimp only [attachmentEdges] at he
  split_ifs at he with hi
  · exact (exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi).choose_spec
      |>.2.2.1 e he
  · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
    have hi1 : i.1.card = 1 := by omega
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one hi1
    obtain ⟨heG, u, hui, hue⟩ := (Set.Finite.mem_toFinset _).mp he
    have huv : u = v := Finset.mem_singleton.mp (hv ▸ hui)
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := heG
    rcases Sym2.mem_iff.mp hue with hua | hub
    · refine ⟨a, hua ▸ hui, b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
      rw [hv, Finset.mem_singleton, ← huv, hua]
      exact hadj.ne.symm
    · refine ⟨b, hub ▸ hui, a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩, Sym2.eq_swap⟩
      rw [hv, Finset.mem_singleton, ← huv, hub]
      exact hadj.ne

/-- For any non-singleton part (`1 < i.1.card`), `attachmentEdges` has cardinality `d`. -/
theorem card_attachmentEdges_of_one_lt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} (hi : 1 < i.1.card) :
    (attachmentEdges hk hd hP ht hconn i).card = d := by
  dsimp only [attachmentEdges]
  split_ifs
  exact (exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi).choose_spec.1

/-- For any non-singleton part (`1 < i.1.card`), the edges of `attachmentEdges` are pairwise
vertex-disjoint. -/
theorem attachmentEdges_disjoint_of_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} (hi : 1 < i.1.card) :
    ∀ ⦃e₁⦄, e₁ ∈ attachmentEdges hk hd hP ht hconn i →
      ∀ ⦃e₂⦄, e₂ ∈ attachmentEdges hk hd hP ht hconn i →
        ∀ ⦃x⦄, x ∈ e₁ → x ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ x hx₁ hx₂
  dsimp only [attachmentEdges] at he₁ he₂
  split_ifs at he₁ he₂
  exact (exists_boundary_matching_of_isMinAdmissiblePartition hk hd hP ht hconn i hi).choose_spec
    |>.2.2.2 he₁ he₂ hx₁ hx₂

/-- For a singleton part `i.1 = {v}`, `attachmentEdges` consists precisely of the edges of `G`
incident with `v`. -/
theorem mem_attachmentEdges_iff_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} {v : V} (hv : i.1 = {v}) (e : Sym2 V) :
    e ∈ attachmentEdges hk hd hP ht hconn i ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  have hi_not : ¬ 1 < i.1.card := by rw [hv, Finset.card_singleton]; omega
  dsimp only [attachmentEdges]
  split_ifs
  simp [Set.Finite.mem_toFinset, hv]

private theorem sym2_mk_left_injective {V : Type*} (v : V) :
    Function.Injective (fun w : V ↦ s(v, w)) := by
  intro w₁ w₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨-, hw⟩ | ⟨hvw₂, hw₁v⟩
  · exact hw
  · exact hw₁v.trans hvw₂

/-- For a singleton part `i.1 = {v}`, `attachmentEdges` has cardinality equal to `G.degree v`. -/
theorem card_attachmentEdges_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} {v : V} (hv : i.1 = {v}) [Fintype (G.neighborSet v)] :
    (attachmentEdges hk hd hP ht hconn i).card = G.degree v := by
  have himg : (G.neighborFinset v).image (fun w ↦ s(v, w)) =
      attachmentEdges hk hd hP ht hconn i := by
    ext e
    rw [Finset.mem_image, mem_attachmentEdges_iff_of_singleton hk hd hP ht hconn hv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(G.mem_neighborFinset v w).mp hw, Sym2.mem_mk_left v w⟩
    · rintro ⟨heG, hve⟩
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := heG
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset v b).mpr hadj, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩
  rw [← himg, Finset.card_image_of_injective _ (sym2_mk_left_injective v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- If `G` is `s`-vertex-connected and `i` is a singleton part (`i.1.card = 1`), then
`s ≤ (attachmentEdges ... i).card`. -/
theorem le_card_attachmentEdges_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {s : ℕ} (hs : G.IsVertexConnected s) {i : ↥P.parts} (hi : i.1.card = 1) :
    s ≤ (attachmentEdges hk hd hP ht hconn i).card := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact Nat.zero_le _
  · classical
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one hi
    rw [card_attachmentEdges_of_singleton hk hd hP ht hconn hv]
    exact le_degree_of_isVertexConnected hs_pos hs v

/-! ### Compatibility edge classes and counts $p_{ij}$, $q_{ij}$ -/

/-- Compatibility edge class $S_i \cap (E_G(A_i, B_j) \cup E_G(B_i, A_j))$ of attachment edges from
part `i` to part `j`. -/
noncomputable def compatEdgesP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) : Finset (Sym2 V) :=
  (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
    (∃ a ∈ leftPart hP.1 i, ∃ b ∈ rightPart hP.1 j, e = s(a, b)) ∨
      (∃ b ∈ rightPart hP.1 i, ∃ a ∈ leftPart hP.1 j, e = s(b, a))

/-- Definitional unfolding of `compatEdgesP`. -/
theorem compatEdgesP_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatEdgesP hk hd hP ht hconn i j =
      (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
        (∃ a ∈ leftPart hP.1 i, ∃ b ∈ rightPart hP.1 j, e = s(a, b)) ∨
          (∃ b ∈ rightPart hP.1 i, ∃ a ∈ leftPart hP.1 j, e = s(b, a)) := by
  rfl

/-- Membership characterization for `compatEdgesP`. -/
@[simp, grind =]
theorem mem_compatEdgesP_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {i j : ↥P.parts} {e : Sym2 V} :
    e ∈ compatEdgesP hk hd hP ht hconn i j ↔
      e ∈ attachmentEdges hk hd hP ht hconn i ∧
        ((∃ a ∈ leftPart hP.1 i, ∃ b ∈ rightPart hP.1 j, e = s(a, b)) ∨
          (∃ b ∈ rightPart hP.1 i, ∃ a ∈ leftPart hP.1 j, e = s(b, a))) := by
  exact Finset.mem_filter

/-- Compatibility edge class $S_i \cap (E_G(A_i, A_j) \cup E_G(B_i, B_j))$ of attachment edges from
part `i` to part `j`. -/
noncomputable def compatEdgesQ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) : Finset (Sym2 V) :=
  (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
    (∃ a ∈ leftPart hP.1 i, ∃ a' ∈ leftPart hP.1 j, e = s(a, a')) ∨
      (∃ b ∈ rightPart hP.1 i, ∃ b' ∈ rightPart hP.1 j, e = s(b, b'))

/-- Definitional unfolding of `compatEdgesQ`. -/
theorem compatEdgesQ_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatEdgesQ hk hd hP ht hconn i j =
      (attachmentEdges hk hd hP ht hconn i).filter fun e ↦
        (∃ a ∈ leftPart hP.1 i, ∃ a' ∈ leftPart hP.1 j, e = s(a, a')) ∨
          (∃ b ∈ rightPart hP.1 i, ∃ b' ∈ rightPart hP.1 j, e = s(b, b')) := by
  rfl

/-- Membership characterization for `compatEdgesQ`. -/
@[simp, grind =]
theorem mem_compatEdgesQ_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    {hk : 2 ≤ k} {hd : 2 * k ≤ d} {hP : IsMinAdmissiblePartition G k d P}
    {ht : 2 ≤ P.parts.card} {hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ)}
    {i j : ↥P.parts} {e : Sym2 V} :
    e ∈ compatEdgesQ hk hd hP ht hconn i j ↔
      e ∈ attachmentEdges hk hd hP ht hconn i ∧
        ((∃ a ∈ leftPart hP.1 i, ∃ a' ∈ leftPart hP.1 j, e = s(a, a')) ∨
          (∃ b ∈ rightPart hP.1 i, ∃ b' ∈ rightPart hP.1 j, e = s(b, b'))) := by
  exact Finset.mem_filter

/-- Compatibility edge count $p_{ij} = |S_i \cap (E_G(A_i, B_j) \cup E_G(B_i, A_j))|$. -/
noncomputable def compatCountP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) : ℕ :=
  (compatEdgesP hk hd hP ht hconn i j).card

/-- Definitional unfolding of `compatCountP`. -/
theorem compatCountP_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatCountP hk hd hP ht hconn i j = (compatEdgesP hk hd hP ht hconn i j).card := by
  rfl

/-- Compatibility edge count $q_{ij} = |S_i \cap (E_G(A_i, A_j) \cup E_G(B_i, B_j))|$. -/
noncomputable def compatCountQ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) : ℕ :=
  (compatEdgesQ hk hd hP ht hconn i j).card

/-- Definitional unfolding of `compatCountQ`. -/
theorem compatCountQ_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatCountQ hk hd hP ht hconn i j = (compatEdgesQ hk hd hP ht hconn i j).card := by
  rfl

/-- `compatEdgesP` is a subset of `attachmentEdges`. -/
theorem compatEdgesP_subset_attachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatEdgesP hk hd hP ht hconn i j ⊆ attachmentEdges hk hd hP ht hconn i := by
  exact Finset.filter_subset _ _

/-- `compatEdgesQ` is a subset of `attachmentEdges`. -/
theorem compatEdgesQ_subset_attachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatEdgesQ hk hd hP ht hconn i j ⊆ attachmentEdges hk hd hP ht hconn i := by
  exact Finset.filter_subset _ _

private theorem sym2_eq_of_disjoint {V : Type*} {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂)
    {u₁ w₁ u₂ w₂ : V} (hu₁ : u₁ ∈ U₁) (hw₂ : w₂ ∈ U₂) (heq : s(u₁, w₁) = s(u₂, w₂)) :
    u₁ = u₂ ∧ w₁ = w₂ := by
  rcases Sym2.eq_iff.mp heq with h | ⟨huw, -⟩
  · exact h
  · exact (Finset.disjoint_left.mp hdisj hu₁ (huw ▸ hw₂)).elim

/-- For distinct parts `i ≠ j`, the compatibility classes `compatEdgesP` and `compatEdgesQ` are
disjoint. -/
theorem disjoint_compatEdgesP_compatEdgesQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i j : ↥P.parts} (hij : i ≠ j) :
    Disjoint (compatEdgesP hk hd hP ht hconn i j) (compatEdgesQ hk hd hP ht hconn i j) := by
  rw [Finset.disjoint_left]
  intro e heP heQ
  have hdisj_ij : Disjoint i.1 j.1 := disjoint_parts_of_ne hij
  have hdisj_i : Disjoint (leftPart hP.1 i) (rightPart hP.1 i) := disjoint_leftPart_rightPart hP.1 i
  have hdisj_j : Disjoint (leftPart hP.1 j) (rightPart hP.1 j) := disjoint_leftPart_rightPart hP.1 j
  obtain ⟨-, hP_cases⟩ := mem_compatEdgesP_iff.mp heP
  obtain ⟨-, hQ_cases⟩ := mem_compatEdgesQ_iff.mp heQ
  rcases hP_cases with ⟨u₁, hu₁A, w₁, hw₁B, rfl⟩ | ⟨u₁, hu₁B, w₁, hw₁A, rfl⟩
  · rcases hQ_cases with ⟨u₂, _, w₂, hw₂A, heq⟩ | ⟨u₂, hu₂B, w₂, hw₂B, heq⟩
    · obtain ⟨-, rfl⟩ := sym2_eq_of_disjoint hdisj_ij
        (leftPart_subset hP.1 i hu₁A) (leftPart_subset hP.1 j hw₂A) heq
      exact Finset.disjoint_left.mp hdisj_j hw₂A hw₁B
    · obtain ⟨rfl, -⟩ := sym2_eq_of_disjoint hdisj_ij
        (leftPart_subset hP.1 i hu₁A) (rightPart_subset hP.1 j hw₂B) heq
      exact Finset.disjoint_left.mp hdisj_i hu₁A hu₂B
  · rcases hQ_cases with ⟨u₂, hu₂A, w₂, hw₂A, heq⟩ | ⟨u₂, _, w₂, hw₂B, heq⟩
    · obtain ⟨rfl, -⟩ := sym2_eq_of_disjoint hdisj_ij
        (rightPart_subset hP.1 i hu₁B) (leftPart_subset hP.1 j hw₂A) heq
      exact Finset.disjoint_left.mp hdisj_i hu₂A hu₁B
    · obtain ⟨-, rfl⟩ := sym2_eq_of_disjoint hdisj_ij
        (rightPart_subset hP.1 i hu₁B) (rightPart_subset hP.1 j hw₂B) heq
      exact Finset.disjoint_left.mp hdisj_j hw₁A hw₂B

/-- The union of `compatEdgesP` and `compatEdgesQ` is the set of all attachment edges of `i` whose
other endpoint lies in `j.1`. -/
theorem compatEdgesP_union_compatEdgesQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i j : ↥P.parts) :
    compatEdgesP hk hd hP ht hconn i j ∪ compatEdgesQ hk hd hP ht hconn i j =
      (attachmentEdges hk hd hP ht hconn i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w)) := by
  ext e
  simp only [Finset.mem_union, mem_compatEdgesP_iff, mem_compatEdgesQ_iff, Finset.mem_filter]
  constructor
  · rintro (⟨he, ⟨u, hu, w, hw, rfl⟩ | ⟨u, hu, w, hw, rfl⟩⟩ |
        ⟨he, ⟨u, hu, w, hw, rfl⟩ | ⟨u, hu, w, hw, rfl⟩⟩)
    · exact ⟨he, u, leftPart_subset hP.1 i hu, w, rightPart_subset hP.1 j hw, rfl⟩
    · exact ⟨he, u, rightPart_subset hP.1 i hu, w, leftPart_subset hP.1 j hw, rfl⟩
    · exact ⟨he, u, leftPart_subset hP.1 i hu, w, leftPart_subset hP.1 j hw, rfl⟩
    · exact ⟨he, u, rightPart_subset hP.1 i hu, w, rightPart_subset hP.1 j hw, rfl⟩
  · rintro ⟨he, u, hui, w, hwj, rfl⟩
    rw [← leftPart_union_rightPart hP.1 i, Finset.mem_union] at hui
    rw [← leftPart_union_rightPart hP.1 j, Finset.mem_union] at hwj
    rcases hui with huA | huB <;> rcases hwj with hwA | hwB
    · exact Or.inr ⟨he, Or.inl ⟨u, huA, w, hwA, rfl⟩⟩
    · exact Or.inl ⟨he, Or.inl ⟨u, huA, w, hwB, rfl⟩⟩
    · exact Or.inl ⟨he, Or.inr ⟨u, huB, w, hwA, rfl⟩⟩
    · exact Or.inr ⟨he, Or.inr ⟨u, huB, w, hwB, rfl⟩⟩

/-- For distinct parts `i ≠ j`, `p_{ij} + q_{ij}` equals the number of attachment edges of `i`
entering `j.1`. -/
theorem compatCountP_add_compatCountQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i j : ↥P.parts} (hij : i ≠ j) :
    compatCountP hk hd hP ht hconn i j + compatCountQ hk hd hP ht hconn i j =
      ((attachmentEdges hk hd hP ht hconn i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))).card := by
  rw [compatCountP, compatCountQ,
    ← Finset.card_union_of_disjoint (disjoint_compatEdgesP_compatEdgesQ hk hd hP ht hconn hij),
    compatEdgesP_union_compatEdgesQ]

/-- Partition identity: summing $p_{ij} + q_{ij}$ over all $j \ne i$ recovers $|S_i|$. -/
theorem sum_compatCount_eq_card_attachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) :
    ∑ j ∈ Finset.univ.erase i,
      (compatCountP hk hd hP ht hconn i j + compatCountQ hk hd hP ht hconn i j) =
        (attachmentEdges hk hd hP ht hconn i).card := by
  let S := attachmentEdges hk hd hP ht hconn i
  let E : ↥P.parts → Finset (Sym2 V) := fun j ↦
    S.filter (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))
  have hcongr : ∀ j ∈ Finset.univ.erase i,
      compatCountP hk hd hP ht hconn i j + compatCountQ hk hd hP ht hconn i j = (E j).card := by
    intro j hj
    exact compatCountP_add_compatCountQ hk hd hP ht hconn (Finset.ne_of_mem_erase hj).symm
  rw [Finset.sum_congr rfl hcongr]
  have hdisj : ((Finset.univ.erase i : Finset ↥P.parts) : Set ↥P.parts).PairwiseDisjoint E := by
    intro j₁ hj₁ j₂ _ hj₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨-, u₁, _, w₁, hw₁, rfl⟩ := Finset.mem_filter.mp he₁
    obtain ⟨-, u₂, hu₂, w₂, hw₂, heq⟩ := Finset.mem_filter.mp he₂
    have hij₁ : i ≠ j₁ := (Finset.ne_of_mem_erase hj₁).symm
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨-, hw₁u₂⟩
    · exact Finset.disjoint_left.mp (disjoint_parts_of_ne hj₁₂) hw₁ hw₂
    · exact Finset.disjoint_left.mp (disjoint_parts_of_ne hij₁) hu₂ (hw₁u₂ ▸ hw₁)
  have hbiUnion : (Finset.univ.erase i).biUnion E = S := by
    ext e
    simp only [E, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter]
    refine ⟨fun ⟨_, _, heS, _⟩ ↦ heS, fun heS ↦ ?_⟩
    obtain ⟨u, hui, w, hw_sdiff, rfl⟩ := attachmentEdges_endpoints hk hd hP ht hconn i e heS
    have hwi : w ∉ i.1 := (Finset.mem_sdiff.mp hw_sdiff).2
    let j : ↥P.parts := partOf P w
    have hwj : w ∈ j.1 := mem_partOf P w
    have hji : j ≠ i := fun h ↦ hwi (h ▸ hwj)
    exact ⟨j, hji, heS, u, hui, w, hwj, rfl⟩
  rw [← Finset.card_biUnion hdisj, hbiUnion]

/-- For a singleton part `i.1 = {v}`, `compatCountP` counts the neighbors of `v` in
`leftPart hP.1 j`. -/
theorem compatCountP_eq_card_filter_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} (j : ↥P.parts) {v : V} (hv : i.1 = {v}) :
    compatCountP hk hd hP ht hconn i j = ((leftPart hP.1 j).filter (G.Adj v ·)).card := by
  have hi1 : i.1.card = 1 := by rw [hv, Finset.card_singleton]
  have hA : leftPart hP.1 i = ∅ := leftPart_eq_empty_of_card_eq_one hP.1 hi1
  have hB : rightPart hP.1 i = {v} := hv ▸ rightPart_eq_of_card_eq_one hP.1 hi1
  have himg : ((leftPart hP.1 j).filter (G.Adj v ·)).image (fun a ↦ s(v, a)) =
      compatEdgesP hk hd hP ht hconn i j := by
    ext e
    rw [Finset.mem_image, mem_compatEdgesP_iff,
      mem_attachmentEdges_iff_of_singleton hk hd hP ht hconn hv, hA, hB]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨haA, hadj⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨hadj, Sym2.mem_mk_left v a⟩, Or.inr ⟨v, Finset.mem_singleton_self v, a, haA, rfl⟩⟩
    · rintro ⟨⟨heG, -⟩, ⟨a, ha, -⟩ | ⟨b, hb, a, haA, rfl⟩⟩
      · exact (Finset.notMem_empty a ha).elim
      · rw [Finset.mem_singleton.mp hb] at heG ⊢
        exact ⟨a, Finset.mem_filter.mpr ⟨haA, heG⟩, rfl⟩
  rw [compatCountP, ← himg, Finset.card_image_of_injective _ (sym2_mk_left_injective v)]

/-- For a singleton part `i.1 = {v}`, `compatCountQ` counts the neighbors of `v` in
`rightPart hP.1 j`. -/
theorem compatCountQ_eq_card_filter_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k d : ℕ}
    {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i : ↥P.parts} (j : ↥P.parts) {v : V} (hv : i.1 = {v}) :
    compatCountQ hk hd hP ht hconn i j = ((rightPart hP.1 j).filter (G.Adj v ·)).card := by
  have hi1 : i.1.card = 1 := by rw [hv, Finset.card_singleton]
  have hA : leftPart hP.1 i = ∅ := leftPart_eq_empty_of_card_eq_one hP.1 hi1
  have hB : rightPart hP.1 i = {v} := hv ▸ rightPart_eq_of_card_eq_one hP.1 hi1
  have himg : ((rightPart hP.1 j).filter (G.Adj v ·)).image (fun b ↦ s(v, b)) =
      compatEdgesQ hk hd hP ht hconn i j := by
    ext e
    rw [Finset.mem_image, mem_compatEdgesQ_iff,
      mem_attachmentEdges_iff_of_singleton hk hd hP ht hconn hv, hA, hB]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨hbB, hadj⟩ := Finset.mem_filter.mp hb
      exact ⟨⟨hadj, Sym2.mem_mk_left v b⟩, Or.inr ⟨v, Finset.mem_singleton_self v, b, hbB, rfl⟩⟩
    · rintro ⟨⟨heG, -⟩, ⟨a, ha, -⟩ | ⟨b, hb, b', hbB, rfl⟩⟩
      · exact (Finset.notMem_empty a ha).elim
      · rw [Finset.mem_singleton.mp hb] at heG ⊢
        exact ⟨b', Finset.mem_filter.mpr ⟨hbB, heG⟩, rfl⟩
  rw [compatCountQ, ← himg, Finset.card_image_of_injective _ (sym2_mk_left_injective v)]

/-! ### Compatibility upper bounds -/

/-- At most one attachment edge of `i` can enter a singleton part `j`. -/
private theorem card_attachmentEdges_filter_le_one_of_card_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) {j : ↥P.parts} (hj1 : j.1.card = 1) :
    ((attachmentEdges hk hd hP ht hconn i).filter
      (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))).card ≤ 1 := by
  obtain ⟨w, hw⟩ := exists_eq_singleton_of_card_eq_one hj1
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  obtain ⟨he₁S, u₁, hu₁, w₁, hw₁, rfl⟩ := Finset.mem_filter.mp he₁
  obtain ⟨he₂S, u₂, hu₂, w₂, hw₂, rfl⟩ := Finset.mem_filter.mp he₂
  rw [hw, Finset.mem_singleton] at hw₁ hw₂
  rw [hw₁] at he₁S ⊢
  rw [hw₂] at he₂S ⊢
  by_cases hi : 1 < i.1.card
  · exact attachmentEdges_disjoint_of_one_lt hk hd hP ht hconn hi he₁S he₂S
      (Sym2.mem_mk_right u₁ w) (Sym2.mem_mk_right u₂ w)
  · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
    obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one (by omega : i.1.card = 1)
    rw [hv, Finset.mem_singleton] at hu₁ hu₂
    rw [hu₁, hu₂]

/-- In a minimum admissible partition with at least two parts, every pair of distinct parts `i ≠ j`
satisfies `compatCountP ... i j ≤ k - 1` and `compatCountQ ... i j ≤ k - 1`. -/
theorem compatCount_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i j : ↥P.parts} (hij : i ≠ j) :
    compatCountP hk hd hP ht hconn i j ≤ k - 1 ∧
      compatCountQ hk hd hP ht hconn i j ≤ k - 1 := by
  suffices hnot :
      ¬ (k ≤ compatCountP hk hd hP ht hconn i j ∨ k ≤ compatCountQ hk hd hP ht hconn i j) by
    omega
  by_cases hj : 1 < j.1.card
  · classical
    have hdj : d ≤ j.1.card := card_part_ge_of_one_lt hP.1 hj
    have hd_ij : d ≤ (i.1 ∪ j.1).card :=
      hdj.trans (Finset.card_le_card Finset.subset_union_right)
    intro hge
    apply not_hasSpanningBipartiteKConnected_union_of_isMinAdmissiblePartition hP hij hd_ij
    by_cases hi : 1 < i.1.card
    · rcases hge with hkP | hkQ
      · refine hasSpanningBipartiteKConnected_finset_union_of_matching
          (disjoint_parts_of_ne hij)
          (partGraph_le hP.1 i) (partGraph_isVertexConnected_of_one_lt hP.1 hi)
          (partGraph_le hP.1 j) (partGraph_isVertexConnected_of_one_lt hP.1 hj)
          (disjoint_leftPart_rightPart hP.1 i) (leftPart_union_rightPart hP.1 i)
          (partGraph_adj_mem_leftPart_rightPart hP.1 i)
          (disjoint_leftPart_rightPart hP.1 j) (leftPart_union_rightPart hP.1 j)
          (partGraph_adj_mem_leftPart_rightPart hP.1 j)
          (M := compatEdgesP hk hd hP ht hconn i j)
          (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
            (attachmentEdges_mem_edgeSet hk hd hP ht hconn i e
              (compatEdgesP_subset_attachmentEdges hk hd hP ht hconn i j he)))
          hkP
          (fun e₁ he₁ e₂ he₂ x hx₁ hx₂ ↦
            attachmentEdges_disjoint_of_one_lt hk hd hP ht hconn hi
              (compatEdgesP_subset_attachmentEdges hk hd hP ht hconn i j he₁)
              (compatEdgesP_subset_attachmentEdges hk hd hP ht hconn i j he₂) hx₁ hx₂)
          (Or.inl fun e he ↦ (mem_compatEdgesP_iff.mp he).2)
      · refine hasSpanningBipartiteKConnected_finset_union_of_matching
          (disjoint_parts_of_ne hij)
          (partGraph_le hP.1 i) (partGraph_isVertexConnected_of_one_lt hP.1 hi)
          (partGraph_le hP.1 j) (partGraph_isVertexConnected_of_one_lt hP.1 hj)
          (disjoint_leftPart_rightPart hP.1 i) (leftPart_union_rightPart hP.1 i)
          (partGraph_adj_mem_leftPart_rightPart hP.1 i)
          (disjoint_leftPart_rightPart hP.1 j) (leftPart_union_rightPart hP.1 j)
          (partGraph_adj_mem_leftPart_rightPart hP.1 j)
          (M := compatEdgesQ hk hd hP ht hconn i j)
          (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
            (attachmentEdges_mem_edgeSet hk hd hP ht hconn i e
              (compatEdgesQ_subset_attachmentEdges hk hd hP ht hconn i j he)))
          hkQ
          (fun e₁ he₁ e₂ he₂ x hx₁ hx₂ ↦
            attachmentEdges_disjoint_of_one_lt hk hd hP ht hconn hi
              (compatEdgesQ_subset_attachmentEdges hk hd hP ht hconn i j he₁)
              (compatEdgesQ_subset_attachmentEdges hk hd hP ht hconn i j he₂) hx₁ hx₂)
          (Or.inr fun e he ↦ (mem_compatEdgesQ_iff.mp he).2)
    · have hi_ge : 1 ≤ i.1.card := one_le_card_part P i
      obtain ⟨v, hv⟩ := exists_eq_singleton_of_card_eq_one (by omega : i.1.card = 1)
      have hv_not_j : v ∉ j.1 :=
        Finset.disjoint_left.mp (disjoint_parts_of_ne hij) (hv ▸ Finset.mem_singleton_self v)
      rw [compatCountP_eq_card_filter_of_singleton hk hd hP ht hconn j hv,
        compatCountQ_eq_card_filter_of_singleton hk hd hP ht hconn j hv] at hge
      have hspan := hasSpanningBipartiteKConnected_finset_insert_of_neighbors
        (partGraph_le hP.1 j) (partGraph_isVertexConnected_of_one_lt hP.1 hj)
        (disjoint_leftPart_rightPart hP.1 j) (leftPart_union_rightPart hP.1 j)
        (partGraph_adj_mem_leftPart_rightPart hP.1 j) hv_not_j hge
      rwa [← Finset.singleton_union, ← hv] at hspan
  · have hj_ge : 1 ≤ j.1.card := one_le_card_part P j
    have hj1 : j.1.card = 1 := by omega
    have hsum := compatCountP_add_compatCountQ hk hd hP ht hconn hij
    have hle1 := card_attachmentEdges_filter_le_one_of_card_eq_one hk hd hP ht hconn i hj1
    omega

/-- Projection of `compatCount_le_sub_one`: $p_{ij} \le k - 1$ for distinct parts $i \ne j$. -/
theorem compatCountP_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i j : ↥P.parts} (hij : i ≠ j) :
    compatCountP hk hd hP ht hconn i j ≤ k - 1 :=
  (compatCount_le_sub_one hk hd hP ht hconn hij).1

/-- Projection of `compatCount_le_sub_one`: $q_{ij} \le k - 1$ for distinct parts $i \ne j$. -/
theorem compatCountQ_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    {i j : ↥P.parts} (hij : i ≠ j) :
    compatCountQ hk hd hP ht hconn i j ≤ k - 1 :=
  (compatCount_le_sub_one hk hd hP ht hconn hij).2

end Papers.arxiv_2609_23262
