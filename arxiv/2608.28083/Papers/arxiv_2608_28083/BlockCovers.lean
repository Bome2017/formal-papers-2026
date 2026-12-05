module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import Papers.arxiv_2608_28083.CIMatchings
public import Papers.arxiv_2608_28083.Cycles
public import Papers.arxiv_2608_28083.GraphFamilies
public import Papers.arxiv_2608_28083.IndepAndMatching
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Block Stars, Maximal Cliques of Block Graphs, and Clique-Cover Algorithm

This module formalizes the first part of Section 5 (`Block.tex`, lines 1–70) of
`arXiv:2608.28083`:
- **Vertex join and block stars** (`\label{prop:BS}`): `vertexJoin`, `IsBlockStar`,
  `IsBlockStar.isBlockGraph`, `isBlockStar_vertexJoin_disjointCliques`, `diagNu_blockStar`, and
  `diagFThreshold_blockStar`.
- **Free vertices, whiskers, and block-graph structure**: `IsFreeVertex`, `IsWhiskerEdge`,
  `IsWhiskerFree`, the hereditary block-clique lemma `isBlock_isClique_induce`, and the
  equivalence between blocks and maximal cliques in finite block graphs
  (`isBlock_iff_maximal_isClique_of_isBlockGraph`).
- **Block clique-cover algorithm** (`\label{pro:algopartblockgraph}` and Corollary 5.3):
  `blockCliqueCoverStep`, `blockCliqueCover`, correctness `isCliqueMatching_blockCliqueCover` /
  `cliqueMatchingVerts_blockCliqueCover`,
  `cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree`, and
  `diagFThreshold_of_isBlockGraph_atMostOneWhisker`.

## Source correspondence

- `Block.tex` (lines 3–24, `\label{prop:BS}`): `vertexJoin`, `IsBlockStar`, `whiskerTipCount`,
  `diagNu_blockStar`, `diagFThreshold_blockStar`, `isBlockStar_vertexJoin_disjointCliques`.
- `Block.tex` (lines 30–60, `\label{pro:algopartblockgraph}`): `blockCliqueCoverStep`,
  `blockCliqueCover`, `cliqueMatchingVerts_blockCliqueCover`.
- `Block.tex` (lines 61–70, Corollary 5.3):
  `cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree`,
  `diagNu_of_isBlockGraph_atMostOneWhisker`, `diagFThreshold_of_isBlockGraph_atMostOneWhisker`.

## Notes

- `Block.tex` (lines 11–20, `\label{prop:BS}` and lines 61–66, Corollary 5.3): both statements
  tacitly assume $n \ge 2$ (`2 ≤ Fintype.card V`), matching `Block.tex` lines 7–9 where `v` has
  neighbors (on $K_1$, $c_{K_1}(\mathfrak{m}) = 2$).
- `Block.tex` (line 42, `\label{pro:algopartblockgraph}`): `blockCliqueCoverStep` threads the
  remaining unvisited block set $\mathcal{F}' \setminus \{H\}$ cleanly across recursive calls.
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Vertex Join and Block Stars (`\label{prop:BS}`) -/

section BlockStars

/-- The vertex join $v \ast H$ (`Block.tex:3`), adding a universal apex `none` adjacent to every
vertex `some x` of `H`. -/
@[expose] def vertexJoin {V : Type*} (H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => H.Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    exacts [False.elim h, trivial, trivial, h.symm]⟩
  loopless := ⟨by
    rintro (_ | a) h
    exacts [h, H.ne_of_adj h rfl]⟩

theorem not_vertexJoin_adj_none_none {V : Type*} (H : SimpleGraph V) :
    ¬ (vertexJoin H).Adj none none := id

@[simp]
theorem vertexJoin_adj_none_some {V : Type*} (H : SimpleGraph V) (x : V) :
    (vertexJoin H).Adj none (some x) := trivial

@[simp]
theorem vertexJoin_adj_some_none {V : Type*} (H : SimpleGraph V) (x : V) :
    (vertexJoin H).Adj (some x) none := trivial

@[simp, grind =]
theorem vertexJoin_adj_some_some {V : Type*} (H : SimpleGraph V) (x y : V) :
    (vertexJoin H).Adj (some x) (some y) ↔ H.Adj x y := Iff.rfl

/-- A graph `G` is a *block star* centered at `v` (`Block.tex:5-9`) if `v` is adjacent to every
other vertex and every connected component of `G.induce ({v}ᶜ : Set V)` is a clique. -/
@[expose] def IsBlockStar {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  (∀ w : V, w ≠ v → G.Adj v w) ∧
    ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
      (G.induce ({v}ᶜ : Set V)).IsClique C.supp

theorem isBlockStar_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsBlockStar G v ↔
      (∀ w : V, w ≠ v → G.Adj v w) ∧
        ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
          (G.induce ({v}ᶜ : Set V)).IsClique C.supp := Iff.rfl

@[simp, grind =]
theorem isBlockStar_iff {V : Type*} (G : SimpleGraph V) (v : V) :
    IsBlockStar G v ↔
      (∀ w : V, w ≠ v → G.Adj v w) ∧
        ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
          (G.induce ({v}ᶜ : Set V)).IsClique C.supp := Iff.rfl

theorem IsBlockStar.adj_of_ne {V : Type*} {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) {w : V} (hw : w ≠ v) : G.Adj v w :=
  hG.1 w hw

theorem IsBlockStar.isClique_supp {V : Type*} {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    (G.induce ({v}ᶜ : Set V)).IsClique C.supp :=
  hG.2 C

/-- A simple graph `G` is a *block graph* if it is connected and every block of `G` is a clique. -/
@[expose] def IsBlockGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B

theorem IsBlockGraph.connected {V : Type*} {G : SimpleGraph V} (hG : IsBlockGraph G) :
    G.Connected := hG.1

theorem IsBlockGraph.isClique_of_isBlock {V : Type*} {G : SimpleGraph V} (hG : IsBlockGraph G)
    {B : Set V} (hB : G.IsBlock B) : G.IsClique B := hG.2 B hB

/-- Every block star is a block graph (`IsBlockGraph`). -/
theorem IsBlockStar.isBlockGraph {V : Type*} {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) : IsBlockGraph G := by
  refine ⟨{ preconnected := fun x y ↦ ?_, nonempty := ⟨v⟩ }, fun B hB x hx y hy hxy ↦ ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      by_cases hyv : y = x
      · exact hyv ▸ .refl _
      · exact (hG.adj_of_ne hyv).reachable
    · by_cases hyv : y = v
      · subst hyv; exact (hG.adj_of_ne hxv).symm.reachable
      · exact (hG.adj_of_ne hxv).symm.reachable.trans (hG.adj_of_ne hyv).reachable
  · by_cases hxv : x = v
    · subst hxv; exact hG.adj_of_ne hxy.symm
    · by_cases hyv : y = v
      · subst hyv; exact (hG.adj_of_ne hxv).symm
      · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne hB.connected
          hB.not_isCutVertex hx hy hxv hyv
        let q := p.induce ({v}ᶜ : Set V) fun z hz ↦ (hp z hz).2
        have hcomp : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩ =
            (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨y, hyv⟩ :=
          SimpleGraph.ConnectedComponent.sound ⟨q⟩
        let C := (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hxv⟩
        have hmem_x : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ C.supp :=
          SimpleGraph.ConnectedComponent.mem_supp_iff C _ |>.mpr rfl
        have hmem_y : (⟨y, hyv⟩ : ({v}ᶜ : Set V)) ∈ C.supp :=
          SimpleGraph.ConnectedComponent.mem_supp_iff C _ |>.mpr hcomp.symm
        exact hG.isClique_supp C hmem_x hmem_y (fun h ↦ hxy (congrArg Subtype.val h))

/-- Number `s` of isolated vertices (whisker tips) of `G \ {v}` (`Block.tex:7-9`). -/
@[expose] noncomputable def whiskerTipCount {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    ℕ :=
  let _ := Classical.decPred fun w : V ↦ w ≠ v ∧ G.neighborSet w = {v}
  (Finset.univ.filter fun w : V ↦ w ≠ v ∧ G.neighborSet w = {v}).card

theorem whiskerTipCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    whiskerTipCount G v =
      let _ := Classical.decPred fun w : V ↦ w ≠ v ∧ G.neighborSet w = {v}
      (Finset.univ.filter fun w : V ↦ w ≠ v ∧ G.neighborSet w = {v}).card := rfl

private theorem isBlockStar_component_mem_iff {V : Type*} {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) (x : ({v}ᶜ : Set V)) :
    G.neighborSet x.1 = {v} ↔
      ((G.induce ({v}ᶜ : Set V)).connectedComponentMk x).supp.Subsingleton := by
  constructor
  · intro hnbr y hy z hz
    have heq_y : y = x := by
      by_contra hyx
      have hadj := hG.isClique_supp _
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hy (Ne.symm hyx)
      have hy_mem : y.1 ∈ G.neighborSet x.1 := hadj
      rw [hnbr, Set.mem_singleton_iff] at hy_mem
      exact y.2 hy_mem
    have heq_z : z = x := by
      by_contra hzx
      have hadj := hG.isClique_supp _
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hz (Ne.symm hzx)
      have hz_mem : z.1 ∈ G.neighborSet x.1 := hadj
      rw [hnbr, Set.mem_singleton_iff] at hz_mem
      exact z.2 hz_mem
    exact heq_y.trans heq_z.symm
  · intro hsub
    ext w
    rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · intro hadj
      by_contra hwv
      have hadj' : (G.induce ({v}ᶜ : Set V)).Adj x ⟨w, hwv⟩ := hadj
      have hmem : (⟨w, hwv⟩ : ({v}ᶜ : Set V)) ∈
          ((G.induce ({v}ᶜ : Set V)).connectedComponentMk x).supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.sound hadj'.reachable.symm)
      have heq := hsub hmem ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl)
      exact hadj.ne (congrArg Subtype.val heq).symm
    · rintro rfl
      exact (hG.adj_of_ne x.2).symm

/-- **Proposition (`\label{prop:BS}`, `diagNu` form)**: for a finite block star `G` centered at
`v` with `2 ≤ Fintype.card V` and `s = whiskerTipCount G v`,
`diagNu G K k = (if s = 0 then Fintype.card V else Fintype.card V + s - 1) * (k - 1)`. -/
theorem diagNu_blockStar {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) (hcard : 2 ≤ Fintype.card V) (K : Type*) [CommRing K]
    [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k =
      (if whiskerTipCount G v = 0 then Fintype.card V
       else Fintype.card V + whiskerTipCount G v - 1) * (k - 1) := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let _ : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let compFin (C : H.ConnectedComponent) : Finset V :=
    (Finset.univ.filter fun x : ({v}ᶜ : Set V) ↦ x ∈ C.supp).map
      ⟨Subtype.val, Subtype.coe_injective⟩
  have hcomp_mem : ∀ C x, x ∈ compFin C ↔ ∃ hx : x ≠ v, (⟨x, hx⟩ : ({v}ᶜ : Set V)) ∈ C.supp := by
    intro C x
    simp only [compFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨hax ▸ a.2, hax ▸ ha⟩, fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩
  have hcomp_clique : ∀ C, G.IsClique (compFin C : Set V) := by
    intro C x hx y hy hxy
    rw [Finset.mem_coe, hcomp_mem] at hx hy
    obtain ⟨hx', hcx⟩ := hx
    obtain ⟨hy', hcy⟩ := hy
    exact hG.isClique_supp C hcx hcy (fun h ↦ hxy (congrArg Subtype.val h))
  have hcomp_disj :
      ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → Disjoint (compFin C₁) (compFin C₂) := by
    intro C₁ C₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [hcomp_mem] at hx₁ hx₂
    obtain ⟨hx', hc₁⟩ := hx₁; obtain ⟨_, hc₂⟩ := hx₂
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hc₁ hc₂
    exact hc₁.symm.trans hc₂
  have hcomp_ne : ∀ C : H.ConnectedComponent, (compFin C).Nonempty := fun C ↦ by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨x.1, (hcomp_mem C x.1).mpr ⟨x.2, hx⟩⟩
  have hcomp_subsingleton_iff : ∀ C : H.ConnectedComponent,
      (compFin C).card = 1 ↔ C.supp.Subsingleton := fun C ↦ by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩ x hx y hy
      have hax : a = x.1 := by
        have := (Finset.ext_iff.mp ha x.1).mp ((hcomp_mem C x.1).mpr ⟨x.2, hx⟩)
        exact (Finset.mem_singleton.mp this).symm
      have hay : a = y.1 := by
        have := (Finset.ext_iff.mp ha y.1).mp ((hcomp_mem C y.1).mpr ⟨y.2, hy⟩)
        exact (Finset.mem_singleton.mp this).symm
      exact Subtype.ext (hax.symm.trans hay)
    · intro hsub
      obtain ⟨x, hx⟩ := C.nonempty_supp
      refine ⟨x.1, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
      · rw [hcomp_mem] at hy
        obtain ⟨hy', hcy⟩ := hy
        rw [Finset.mem_singleton]
        exact congrArg Subtype.val (hsub hcy hx)
      · rw [Finset.mem_singleton.mp hy]
        exact (hcomp_mem C x.1).mpr ⟨x.2, hx⟩
  let tips : Finset V := Finset.univ.filter fun w : V ↦ w ≠ v ∧ G.neighborSet w = {v}
  have htips_card : tips.card = whiskerTipCount G v := by
    rw [whiskerTipCount_def]
    congr 1; ext w; simp [tips]
  have htips_mem : ∀ w : V, w ∈ tips ↔
      ∃ hx : w ≠ v, (H.connectedComponentMk ⟨w, hx⟩).supp.Subsingleton := fun w ↦ by
    simp only [tips, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hw, hnbr⟩ ↦ ⟨hw, (isBlockStar_component_mem_iff hG ⟨w, hw⟩).mp hnbr⟩,
      fun ⟨hw, hsub⟩ ↦ ⟨hw, (isBlockStar_component_mem_iff hG ⟨w, hw⟩).mpr hsub⟩⟩
  let bigComps : Finset H.ConnectedComponent := Finset.univ.filter fun C ↦ 2 ≤ (compFin C).card
  let B_big : Finset (Finset V) := bigComps.image compFin
  have hB_big : IsCliqueMatching G B_big := by
    refine ⟨fun K hK ↦ ?_, fun K₁ hK₁ K₂ hK₂ hne ↦ ?_⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
      exact ⟨hcomp_clique C, (Finset.mem_filter.mp hC).2⟩
    · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hK₁
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hK₂
      exact hcomp_disj C₁ C₂ (fun h ↦ hne (congrArg compFin h))
  have hv_not_big : v ∉ cliqueMatchingVerts B_big := by
    rw [mem_cliqueMatchingVerts]
    rintro ⟨K, hK, hvK⟩
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hK
    exact ((hcomp_mem C v).mp hvK).1 rfl
  have hpart_vert : ∀ w : V, w ∈ cliqueMatchingVerts B_big ↔ w ≠ v ∧ w ∉ tips := fun w ↦ by
    rw [mem_cliqueMatchingVerts]
    constructor
    · rintro ⟨K, hK, hwK⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
      have hcard2 : 2 ≤ (compFin C).card := (Finset.mem_filter.mp hC).2
      rw [hcomp_mem] at hwK
      obtain ⟨hwv, hwC⟩ := hwK
      refine ⟨hwv, fun hwtip ↦ ?_⟩
      obtain ⟨_, hsub⟩ := (htips_mem w).mp hwtip
      have hCeq : H.connectedComponentMk ⟨w, hwv⟩ = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hwC
      have h1 : (compFin C).card = 1 := (hcomp_subsingleton_iff C).mpr (hCeq ▸ hsub)
      omega
    · rintro ⟨hwv, hwnot⟩
      let C := H.connectedComponentMk ⟨w, hwv⟩
      refine ⟨compFin C,
        Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
        (hcomp_mem C w).mpr ⟨hwv, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr rfl⟩⟩
      have hnpos : 1 ≤ (compFin C).card := Finset.card_pos.mpr (hcomp_ne C)
      have hne1 : (compFin C).card ≠ 1 := fun h1 ↦ hwnot <| (htips_mem w).mpr
        ⟨hwv, (hcomp_subsingleton_iff C).mp h1⟩
      omega
  have hdisj_tips_big : Disjoint tips (cliqueMatchingVerts B_big) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ((hpart_vert w).mp hw2).2 hw1
  have hv_not_tips : v ∉ tips := fun hv ↦ (htips_mem v).mp hv |>.1 rfl
  have huniv_eq : (Finset.univ : Finset V) = insert v (tips ∪ cliqueMatchingVerts B_big) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, hpart_vert w, true_iff]
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right; by_cases hwt : w ∈ tips <;> simp [hwv, hwt]
  have hcard_split : Fintype.card V = 1 + tips.card + cliqueMatchingSize B_big := by
    have hv_not_union : v ∉ tips ∪ cliqueMatchingVerts B_big := by
      simp [hv_not_tips, hv_not_big]
    calc
      Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ = 1 + (tips ∪ cliqueMatchingVerts B_big).card := by
        rw [huniv_eq, Finset.card_insert_of_notMem hv_not_union]; omega
      _ = 1 + tips.card + cliqueMatchingSize B_big := by
        have hsz : cliqueMatchingSize B_big = (cliqueMatchingVerts B_big).card := rfl
        rw [hsz, Finset.card_union_of_disjoint hdisj_tips_big]; omega
  rw [← htips_card]
  split_ifs with hs0
  · have htips_emp : tips = ∅ := Finset.card_eq_zero.mp hs0
    have hcomp_exist : bigComps.Nonempty := by
      have : ∃ w : V, w ≠ v := by
        by_contra hno
        push Not at hno
        have hsub : Subsingleton V := ⟨fun a b ↦ (hno a).trans (hno b).symm⟩
        have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨w, hw⟩ := this
      have hwnot : w ∉ tips := by simp [htips_emp]
      obtain ⟨K, hK, hwK⟩ := mem_cliqueMatchingVerts.mp ((hpart_vert w).mpr ⟨hw, hwnot⟩)
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
      exact ⟨C, hC⟩
    obtain ⟨C₀, hC₀⟩ := hcomp_exist
    let K₀ := insert v (compFin C₀)
    have hK₀_clique : G.IsClique (K₀ : Set V) := by
      intro x hx y hy hxy
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hG.adj_of_ne hxy.symm
      · exact (hG.adj_of_ne hxy).symm
      · exact hcomp_clique C₀ hx hy hxy
    have hK₀_card : 2 ≤ K₀.card := by
      have hv_not : v ∉ compFin C₀ := fun hv ↦ ((hcomp_mem C₀ v).mp hv).1 rfl
      rw [Finset.card_insert_of_notMem hv_not]
      have := (Finset.mem_filter.mp hC₀).2
      omega
    have hdisj_erase : Disjoint K₀ (cliqueMatchingVerts (B_big.erase (compFin C₀))) := by
      refine Finset.disjoint_left.mpr fun x hxK hxB ↦ ?_
      rw [mem_cliqueMatchingVerts] at hxB
      obtain ⟨K', hK', hxK'⟩ := hxB
      have hK'ne : K' ≠ compFin C₀ := Finset.ne_of_mem_erase hK'
      obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hK')
      rw [Finset.mem_insert] at hxK
      rcases hxK with hxv | hxC₀
      · exact ((hcomp_mem C' v).mp (hxv ▸ hxK')).1 rfl
      · exact Finset.disjoint_left.mp (hcomp_disj C₀ C' (fun h ↦ hK'ne (congrArg compFin h.symm)))
          hxC₀ hxK'
    have hB' : IsCliqueMatching G (insert K₀ (B_big.erase (compFin C₀))) :=
      (hB_big.erase (compFin C₀)).insert hK₀_clique hK₀_card hdisj_erase
    have hverts' : cliqueMatchingVerts (insert K₀ (B_big.erase (compFin C₀))) = Finset.univ := by
      ext w
      simp only [Finset.mem_univ, iff_true, cliqueMatchingVerts_insert, Finset.mem_union]
      by_cases hwv : w = v
      · left; simp [K₀, hwv]
      · by_cases hwC₀ : w ∈ compFin C₀
        · left; exact Finset.mem_insert_of_mem hwC₀
        · right
          have hwnot : w ∉ tips := by simp [htips_emp]
          obtain ⟨K, hK, hwK⟩ := mem_cliqueMatchingVerts.mp ((hpart_vert w).mpr ⟨hwv, hwnot⟩)
          exact mem_cliqueMatchingVerts.mpr ⟨K, Finset.mem_erase.mpr ⟨fun h ↦ hwC₀ (h ▸ hwK), hK⟩,
            hwK⟩
    let P := CIMatching.ofCliqueMatching G hB'
    have hPb : P.bVal = Fintype.card V := by
      change (cliqueMatchingVerts (insert K₀ (B_big.erase (compFin C₀)))).card = Fintype.card V
      rw [hverts', Finset.card_univ]
    have hup := diagNu_le_two_mul_card_sub_bVal P K hk
    rw [hPb] at hup
    have harith : 2 * Fintype.card V - Fintype.card V = Fintype.card V := by omega
    rw [harith] at hup
    exact le_antisymm hup (card_mul_pred_le_diagNu G K hk)
  · have htips_ne : tips.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
    obtain ⟨w₁, hw₁⟩ := htips_ne
    have htips_indep : G.IsIndepSet (tips : Set V) := by
      intro x hx y hy hxy hadj
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hy_mem : y ∈ G.neighborSet x := hadj
      rw [hx'.2, Set.mem_singleton_iff] at hy_mem
      exact hy'.1 hy_mem
    have hno_edge : ∀ a ∈ tips, ∀ b ∈ cliqueMatchingVerts B_big, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have ha' := (Finset.mem_filter.mp ha).2
      have hb_mem : b ∈ G.neighborSet a := hadj
      rw [ha'.2, Set.mem_singleton_iff] at hb_mem
      exact hv_not_big (hb_mem ▸ hb)
    let P : CIMatching G :=
      { A := tips
        B := B_big
        indep := htips_indep
        cliqueMatching := hB_big
        no_edge := hno_edge }
    have hlow := two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk
    have hPa : P.aVal = tips.card := rfl
    have hPb : P.bVal = cliqueMatchingSize B_big := rfl
    have hlow_eq : 2 * P.aVal + P.bVal = Fintype.card V + tips.card - 1 := by
      rw [hPa, hPb]; omega
    rw [hlow_eq] at hlow
    have hdisj_pair : Disjoint ({v, w₁} : Finset V) (cliqueMatchingVerts B_big) := by
      refine Finset.disjoint_left.mpr fun x hx hxB ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv_not_big hxB
      · exact Finset.disjoint_left.mp hdisj_tips_big hw₁ hxB
    have hw₁_ne : w₁ ≠ v := (Finset.mem_filter.mp hw₁).2.1
    have hadj_vw₁ : G.Adj v w₁ := hG.adj_of_ne hw₁_ne
    have hpair_clique : G.IsClique (({v, w₁} : Finset V) : Set V) := by
      intro x hx y hy hxy
      rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [(hxy rfl).elim, hadj_vw₁, hadj_vw₁.symm, (hxy rfl).elim]
    have hB' : IsCliqueMatching G (insert {v, w₁} B_big) :=
      hB_big.insert hpair_clique (by rw [Finset.card_pair hadj_vw₁.ne]) hdisj_pair
    let P' := CIMatching.ofCliqueMatching G hB'
    have hup := diagNu_le_two_mul_card_sub_bVal P' K hk
    have hP'b : P'.bVal = 2 + cliqueMatchingSize B_big := by
      rw [CIMatching.bVal_ofCliqueMatching, cliqueMatchingSize_insert hdisj_pair,
        Finset.card_pair hadj_vw₁.ne]
    have hpos_tips : 1 ≤ tips.card := Finset.card_pos.mpr ⟨w₁, hw₁⟩
    have hup_eq : 2 * Fintype.card V - P'.bVal = Fintype.card V + tips.card - 1 := by
      rw [hP'b]; omega
    rw [hup_eq] at hup
    exact le_antisymm hup hlow

/-- **Proposition (`\label{prop:BS}`)**: for a finite block star `G` centered at `v` with
`2 ≤ Fintype.card V` and `s = whiskerTipCount G v`,
`diagFThreshold G K = if s = 0 then Fintype.card V else ((Fintype.card V + s - 1 : ℕ) : ℝ)`. -/
theorem diagFThreshold_blockStar {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hG : IsBlockStar G v) (hcard : 2 ≤ Fintype.card V) (K : Type*) [CommRing K]
    [Nontrivial K] :
    diagFThreshold G K =
      if whiskerTipCount G v = 0 then (Fintype.card V : ℝ)
      else ((Fintype.card V + whiskerTipCount G v - 1 : ℕ) : ℝ) := by
  split_ifs with hs
  · refine diagFThreshold_eq_of_diagNu_eq G K fun hk ↦ ?_
    rw [diagNu_blockStar hG hcard K hk, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
  · refine diagFThreshold_eq_of_diagNu_eq G K fun hk ↦ ?_
    rw [diagNu_blockStar hG hcard K hk, ite_eq_right_iff.mpr fun h ↦ (hs h).elim]

/-- Disjoint union of complete graphs `Fin (n i)` (`i : ι`) together with `s` isolated vertices,
realized on `(Σ i : ι, Fin (n i)) ⊕ Fin s`. -/
@[expose] def disjointCliquesWithIsolated {ι : Type*} (n : ι → ℕ) (s : ℕ) :
    SimpleGraph ((Σ i : ι, Fin (n i)) ⊕ Fin s) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inl q => p.1 = q.1 ∧ p ≠ q
    | _, _ => False
  symm := ⟨by
    rintro (p | a) (q | b) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h⟩
  loopless := ⟨by
    rintro (p | a) h
    · exact h.2 rfl
    · exact h⟩

@[simp]
theorem disjointCliquesWithIsolated_adj_inl {ι : Type*} {n : ι → ℕ} {s : ℕ}
    {p q : Σ i : ι, Fin (n i)} :
    (disjointCliquesWithIsolated n s).Adj (Sum.inl p) (Sum.inl q) ↔ p.1 = q.1 ∧ p ≠ q :=
  Iff.rfl

@[simp]
theorem not_disjointCliquesWithIsolated_adj_inr_left {ι : Type*} {n : ι → ℕ} {s : ℕ}
    (a : Fin s) (y : (Σ i : ι, Fin (n i)) ⊕ Fin s) :
    ¬ (disjointCliquesWithIsolated n s).Adj (Sum.inr a) y := by
  cases y <;> simp [disjointCliquesWithIsolated]

@[simp]
theorem not_disjointCliquesWithIsolated_adj_inr_right {ι : Type*} {n : ι → ℕ} {s : ℕ}
    (x : (Σ i : ι, Fin (n i)) ⊕ Fin s) (b : Fin s) :
    ¬ (disjointCliquesWithIsolated n s).Adj x (Sum.inr b) := by
  cases x <;> simp [disjointCliquesWithIsolated]

/-- Joining an apex `none` to a disjoint union of cliques `K_{n_i}` and `s` isolated vertices
(`disjointCliquesWithIsolated n s`) produces a block star (`IsBlockStar`) and a block graph
(`IsBlockGraph`), with `whiskerTipCount = s` whenever `∀ i, 2 ≤ n i`. -/
theorem isBlockStar_vertexJoin_disjointCliques {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i : ι, 2 ≤ n i) (s : ℕ) :
    let G := vertexJoin (disjointCliquesWithIsolated n s)
    IsBlockStar G none ∧ IsBlockGraph G ∧ whiskerTipCount G none = s := by
  classical
  intro G
  let H₀ := disjointCliquesWithIsolated n s
  have hstar : IsBlockStar G none := by
    refine ⟨fun w hw ↦ ?_, fun C x hx y hy hxy ↦ ?_⟩
    · cases w with
      | none => exact (hw rfl).elim
      | some _ => simp [G]
    · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact
        (((SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C y).mp hy).symm)
      have hreach_H₀ : ∀ {a b : ({none}ᶜ : Set (Option ((Σ i : ι, Fin (n i)) ⊕ Fin s)))}
          (q : (G.induce ({none}ᶜ : Set _)).Walk a b),
          ∀ u v : (Σ i : ι, Fin (n i)) ⊕ Fin s,
            a.1 = some u → b.1 = some v → H₀.Reachable u v := by
        intro a b q
        induction q with
        | nil =>
          intro u v ha hb
          have : u = v := Option.some.inj (ha.symm.trans hb)
          subst this; exact .refl _
        | @cons a c b hac _ ih =>
          intro u v ha hb
          rcases hc : c.1 with _ | w
          · exact (c.2 (by simp [hc])).elim
          · have hadj : H₀.Adj u w := by
              have hac' : G.Adj a.1 c.1 := hac
              rw [ha, hc, vertexJoin_adj_some_some] at hac'
              exact hac'
            exact hadj.reachable.trans (ih w v hc hb)
      rcases ha : x.1 with _ | u
      · exact (x.2 (by simp [ha])).elim
      · rcases hb : y.1 with _ | v
        · exact (y.2 (by simp [hb])).elim
        · have huv : H₀.Reachable u v := hreach_H₀ p u v ha hb
          have hwalk_same : ∀ {a b : (Σ i : ι, Fin (n i)) ⊕ Fin s} (q : H₀.Walk a b),
              a = b ∨ ∃ p q' : Σ i : ι, Fin (n i),
                p.1 = q'.1 ∧ a = Sum.inl p ∧ b = Sum.inl q' := by
            intro a b q
            induction q with
            | nil => exact Or.inl rfl
            | @cons a c b hac _ ih =>
              rcases a with p₁ | a' <;> rcases c with p₂ | c'
              · obtain ⟨hp12, _⟩ := hac
                rcases ih with rfl | ⟨q₁, q₂, hq12, h₁, h₂⟩
                · exact Or.inr ⟨p₁, p₂, hp12, rfl, rfl⟩
                · have : p₂ = q₁ := Sum.inl.inj h₁
                  subst this
                  exact Or.inr ⟨p₁, q₂, hp12.trans hq12, rfl, h₂⟩
              · simp [H₀] at hac
              · simp [H₀] at hac
              · simp [H₀] at hac
          obtain ⟨q⟩ := huv
          rcases hwalk_same q with rfl | ⟨p₁, p₂, hp12, rfl, rfl⟩
          · exact (hxy (Subtype.ext (ha.trans hb.symm))).elim
          · have hne : p₁ ≠ p₂ := fun heq ↦
              hxy (Subtype.ext (ha.trans (by subst heq; exact hb.symm)))
            change G.Adj x.1 y.1
            rw [ha, hb, vertexJoin_adj_some_some]
            exact ⟨hp12, hne⟩
  refine ⟨hstar, hstar.isBlockGraph, ?_⟩
  rw [whiskerTipCount_def]
  let p := fun w : Option ((Σ i : ι, Fin (n i)) ⊕ Fin s) ↦ w ≠ none ∧ G.neighborSet w = {none}
  let _ : DecidablePred p := Classical.decPred p
  have hfilt : (Finset.univ.filter p) =
      (Finset.univ : Finset (Fin s)).image (fun j ↦ some (Sum.inr j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, p]
    constructor
    · rintro ⟨hw, hnbr⟩
      rcases w with _ | (⟨i, a⟩ | j)
      · exact (hw rfl).elim
      · have hex : ∃ b : Fin (n i), b ≠ a := by
          have : 1 < n i := by have := hn i; omega
          have hnt : Nontrivial (Fin (n i)) := Fin.nontrivial_iff_two_le.mpr (hn i)
          exact exists_ne a
        obtain ⟨b, hba⟩ := hex
        have hadj : G.Adj (some (Sum.inl ⟨i, a⟩)) (some (Sum.inl ⟨i, b⟩)) := by
          rw [vertexJoin_adj_some_some]
          exact ⟨rfl, fun h ↦ hba (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm⟩
        have hmem : (some (Sum.inl ⟨i, b⟩) : Option ((Σ i : ι, Fin (n i)) ⊕ Fin s)) ∈
            G.neighborSet (some (Sum.inl ⟨i, a⟩)) := hadj
        rw [hnbr, Set.mem_singleton_iff] at hmem
        cases hmem
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨by simp, ?_⟩
      ext z
      rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      rcases z with _ | (q | k)
      · simp [G]
      · simp [G]
      · simp [G]
  convert congrArg Finset.card hfilt
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ Sum.inr.inj (Option.some.inj h)),
    Finset.card_fin]

end BlockStars

/-! ### 2. Free Vertices, Whiskers, and Maximal Cliques of Block Graphs -/

section BlockStructure

/-- A vertex `w` is a *free vertex* (leaf) if its neighborhood is a singleton `{v}`. -/
@[expose] def IsFreeVertex {V : Type*} (G : SimpleGraph V) (w : V) : Prop :=
  ∃ v : V, G.neighborSet w = {v}

theorem isFreeVertex_def {V : Type*} (G : SimpleGraph V) (w : V) :
    IsFreeVertex G w ↔ ∃ v : V, G.neighborSet w = {v} := Iff.rfl

@[simp, grind =]
theorem isFreeVertex_iff {V : Type*} (G : SimpleGraph V) (w : V) :
    IsFreeVertex G w ↔ ∃ v : V, G.neighborSet w = {v} := Iff.rfl

theorem isFreeVertex_iff_degree_eq_one {V : Type*} {G : SimpleGraph V} (w : V)
    [Fintype (G.neighborSet w)] :
    IsFreeVertex G w ↔ G.degree w = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    exact (neighborSet_eq_singleton_iff_degree_eq_one_and_adj.mp hv).1
  · intro hdeg
    obtain ⟨v, hadj, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    exact ⟨v, neighborSet_eq_singleton_iff_degree_eq_one_and_adj.mpr ⟨hdeg, hadj⟩⟩

/-- If `G.neighborSet u = {v}`, then `{u, v}` is a block of `G`. -/
theorem isBlock_pair_of_neighborSet_eq_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.neighborSet u = {v}) : G.IsBlock ({u, v} : Set V) := by
  have hadj : G.Adj u v := by
    rw [← SimpleGraph.mem_neighborSet, hu]
    exact Set.mem_singleton v
  rw [SimpleGraph.isBlock_iff]
  refine ⟨G.induce_pair_connected_of_adj hadj, G.not_isCutVertex_induce_pair u v, ?_⟩
  intro C hconn hcut huvC
  refine Set.Subset.antisymm huvC fun w hwC ↦ ?_
  by_contra hwuv
  have hwu : w ≠ u := fun h ↦ hwuv (by simp [h])
  have hwv : w ≠ v := fun h ↦ hwuv (by simp [h])
  let uC : C := ⟨u, huvC (by simp)⟩
  let vC : C := ⟨v, huvC (by simp)⟩
  let wC : C := ⟨w, hwC⟩
  have huv_ne : uC ≠ vC := fun h ↦ hadj.ne (congrArg Subtype.val h)
  have hwv_ne : wC ≠ vC := fun h ↦ hwv (congrArg Subtype.val h)
  obtain ⟨p, hp⟩ := (hconn.preconnected uC wC).exists_walk_notMem_support_of_not_isCutVertex
    (hcut vC) huv_ne hwv_ne
  have hnotNil : ¬ p.Nil :=
    SimpleGraph.Walk.not_nil_of_ne (fun h ↦ hwu (congrArg Subtype.val h).symm)
  have hadj_snd : (G.induce C).Adj uC p.snd := p.adj_snd hnotNil
  have hsnd_mem : (p.snd : V) ∈ G.neighborSet u := hadj_snd
  rw [hu, Set.mem_singleton_iff] at hsnd_mem
  have hsnd_eq : p.snd = vC := Subtype.ext hsnd_mem
  exact hp (hsnd_eq ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnotNil))

/-- An edge `e` is a *whisker edge* of `G` if one of its endpoints is a free vertex whose
unique neighbor is the other endpoint. -/
@[expose] def IsWhiskerEdge {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ G.neighborSet u = {v}

theorem isWhiskerEdge_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    IsWhiskerEdge G e ↔ e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ G.neighborSet u = {v} :=
  Iff.rfl

@[simp, grind =]
theorem isWhiskerEdge_iff {V : Type*} (G : SimpleGraph V) (e : Sym2 V) :
    IsWhiskerEdge G e ↔ e ∈ G.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ G.neighborSet u = {v} :=
  Iff.rfl

/-- A graph `G` is *whisker-free* if it has no free vertex (no vertex of degree `1`). -/
@[expose] def IsWhiskerFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ w : V, ¬ IsFreeVertex G w

theorem isWhiskerFree_def {V : Type*} (G : SimpleGraph V) :
    IsWhiskerFree G ↔ ∀ w : V, ¬ IsFreeVertex G w := Iff.rfl

@[simp, grind =]
theorem isWhiskerFree_iff {V : Type*} (G : SimpleGraph V) :
    IsWhiskerFree G ↔ ∀ w : V, ¬ IsFreeVertex G w := Iff.rfl

theorem isWhiskerFree_iff_forall_degree_ne_one {V : Type*} (G : SimpleGraph V)
    [∀ w : V, Fintype (G.neighborSet w)] :
    IsWhiskerFree G ↔ ∀ w : V, G.degree w ≠ 1 := by
  simp only [isWhiskerFree_iff, isFreeVertex_iff_degree_eq_one]

private theorem iso_not_isCutVertex_of_forall {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : ∀ x : V, ¬ G.IsCutVertex x) (y : W) :
    ¬ H.IsCutVertex y := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hay, hby, ⟨p⟩, hall⟩
  let x := e.symm y
  have hax : e.symm a ≠ x := e.symm.injective.ne hay
  have hbx : e.symm b ≠ x := e.symm.injective.ne hby
  have hreach : G.Reachable (e.symm a) (e.symm b) := (p.map e.symm.toHom).reachable
  obtain ⟨q, hq⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex (hG x) hax hbx
  have hy := hall ((q.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b))
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have hzx : z = x := (e.symm_apply_apply z).symm.trans (congrArg e.symm hzy)
  exact hq (hzx ▸ hz)

/-- **Hereditary block-forest property**: if every block of a finite graph `G` is a clique, then
for every vertex subset `S : Set V`, every block of `G.induce S` is also a clique. -/
theorem isBlock_isClique_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ∀ B : Set V, G.IsBlock B → G.IsClique B) (S : Set V) :
    ∀ C : Set S, (G.induce S).IsBlock C → (G.induce S).IsClique C := by
  intro C hC
  let C' : Set V := Subtype.val '' C
  let equiv : C ≃ C' := Equiv.Set.image Subtype.val C Subtype.val_injective
  let e : (G.induce S).induce C ≃g G.induce C' :=
    { toEquiv := equiv
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hconn : (G.induce C').Connected := e.connected_iff.mp hC.connected
  have hcut : ∀ x : C', ¬ (G.induce C').IsCutVertex x :=
    iso_not_isCutVertex_of_forall e hC.not_isCutVertex
  obtain ⟨B, hB, hCB⟩ := SimpleGraph.exists_isBlock_superset hconn hcut
  have hBclique : G.IsClique B := hG B hB
  intro x hx y hy hxy
  exact hBclique (hCB ⟨x, hx, rfl⟩) (hCB ⟨y, hy, rfl⟩) (fun h ↦ hxy (Subtype.ext h))

private theorem isClique_not_isCutVertex_induce {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : G.IsClique C) (x : C) : ¬ (G.induce C).IsCutVertex x := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hax, hbx, -, hall⟩
  by_cases hab : a = b
  · subst hab
    have hx := hall SimpleGraph.Walk.nil
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hax hx.symm
  · have hadj : (G.induce C).Adj a b := hC a.2 b.2 (fun h ↦ hab (Subtype.ext h))
    have hx := hall (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · exact hax h.symm
    · exact hbx h.symm

private theorem isClique_connected_induce {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : G.IsClique C) (hne : C.Nonempty) : (G.induce C).Connected := by
  let _ : Nonempty C := ⟨⟨hne.some, hne.some_mem⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ .refl _
  · exact (show (G.induce C).Adj x y from hC x.2 y.2 (fun h ↦ hxy (Subtype.ext h))).reachable

/-- In a finite block graph `G` with `2 ≤ Fintype.card V`, every block has cardinality at least
`2`. -/
theorem two_le_ncard_of_isBlock_of_isBlockGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V) {B : Set V} (hB : G.IsBlock B) :
    2 ≤ B.ncard := by
  obtain ⟨v, hvB⟩ := hB.nonempty
  have hnotiso : ¬ G.IsIsolated v := by
    intro hiso
    have : ∃ w : V, w ≠ v := by
      by_contra hno; push Not at hno
      have h1 : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ (hno a).trans (hno b).symm⟩
      omega
    obtain ⟨w, hwv⟩ := this
    exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hwv
      hiso.neighborSet_eq_empty (hG.connected w v)
  have hnt : B.Nontrivial := hB.nontrivial_of_not_isIsolated hvB hnotiso
  exact (Set.one_lt_ncard_iff_nontrivial.mpr hnt)

/-- In a finite block graph `G` with `2 ≤ Fintype.card V`, the blocks of `G` are precisely the
maximal cliques of `G`. -/
theorem isBlock_iff_maximal_isClique_of_isBlockGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V) {B : Set V} :
    G.IsBlock B ↔ Maximal G.IsClique B := by
  constructor
  · intro hB
    refine ⟨hG.isClique_of_isBlock hB, fun C hC hBC ↦ ?_⟩
    have hCne : C.Nonempty := hB.nonempty.mono hBC
    exact (hB.eq_of_subset (isClique_connected_induce hC hCne)
      (isClique_not_isCutVertex_induce hC) hBC).symm.subset
  · intro hmax
    have hBne : B.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hnt : Nonempty V := by
        have : 0 < Fintype.card V := by omega
        exact Fintype.card_pos_iff.mp this
      obtain ⟨v⟩ := hnt
      have hsing : G.IsClique ({v} : Set V) := Set.subsingleton_singleton.pairwise _
      have hsub := hmax.le_of_ge hsing (Set.empty_subset _)
      exact (Set.singleton_ne_empty v) (Set.subset_empty_iff.mp hsub)
    obtain ⟨C, hC, hBC⟩ := SimpleGraph.exists_isBlock_superset
      (isClique_connected_induce hmax.prop hBne) (isClique_not_isCutVertex_induce hmax.prop)
    have hCB : C ⊆ B := hmax.le_of_ge (hG.isClique_of_isBlock hC) hBC
    have heq : B = C := Set.Subset.antisymm hBC hCB
    exact heq ▸ hC

end BlockStructure

/-! ### 3. Block Clique-Cover Algorithm (`\label{pro:algopartblockgraph}`) and Corollary 5.3 -/

section BlockCliqueCoverAlgorithm

/-- Finset of all blocks of a finite simple graph `G`. -/
@[expose] noncomputable def blockFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  let _ := Classical.decPred fun B : Finset V ↦ G.IsBlock (B : Set V)
  Finset.univ.filter fun B : Finset V ↦ G.IsBlock (B : Set V)

@[simp, grind =]
theorem mem_blockFinsets {V : Type*} [Fintype V] {G : SimpleGraph V} {B : Finset V} :
    B ∈ blockFinsets G ↔ G.IsBlock (B : Set V) := by
  let _ := Classical.decPred fun B : Finset V ↦ G.IsBlock (B : Set V)
  change B ∈ (Finset.univ : Finset (Finset V)).filter (fun B : Finset V ↦ G.IsBlock (B : Set V)) ↔ _
  simp

mutual
private noncomputable def blockCliqueCoverStepAux {V : Type*} [DecidableEq V]
    (F : Finset V) (unvisited : Finset (Finset V)) (P : Finset (Finset V)) :
    { st : Finset (Finset V) × Finset (Finset V) // st.2 ⊆ unvisited } :=
  let F' := F \ cliqueMatchingVerts P
  let P₁ := if 2 ≤ F'.card then insert F' P else P
  let children := (unvisited.filter fun H ↦ (H ∩ F').Nonempty).toList
  blockCliqueCoverLoopAux children P₁ unvisited
termination_by (unvisited.card, 1, 0)
decreasing_by exact Prod.Lex.right _ (Prod.Lex.left _ _ (by decide))

private noncomputable def blockCliqueCoverLoopAux {V : Type*} [DecidableEq V]
    (children : List (Finset V)) (P unvisited : Finset (Finset V)) :
    { st : Finset (Finset V) × Finset (Finset V) // st.2 ⊆ unvisited } :=
  match children with
  | [] => ⟨(P, unvisited), Finset.Subset.rfl⟩
  | H :: rest =>
    if H ∈ unvisited then
      let res := blockCliqueCoverStepAux H (unvisited.erase H) P
      let res2 := blockCliqueCoverLoopAux rest res.1.1 res.1.2
      ⟨res2.1, res2.2.trans (res.2.trans (Finset.erase_subset H unvisited))⟩
    else
      blockCliqueCoverLoopAux rest P unvisited
termination_by (unvisited.card, 0, children.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem (by assumption))
  · exact Prod.Lex.left _ _ (Nat.lt_of_le_of_lt (Finset.card_le_card res.2)
      (Finset.card_erase_lt_of_mem (by assumption)))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- Recursive clique-cover step `add_P` (`\label{pro:algopartblockgraph}`, `Block.tex:38-43`),
returning `(P_out, unvisited_out)`. -/
noncomputable def blockCliqueCoverStep {V : Type*}
    (F : Finset V) (unvisited : Finset (Finset V)) (P : Finset (Finset V)) :
    Finset (Finset V) × Finset (Finset V) :=
  let _ := Classical.decEq V
  (blockCliqueCoverStepAux F unvisited P).1

/-- Full clique-cover algorithm (`\label{pro:algopartblockgraph}`, `Block.tex:32-34`), starting
at block `F₁` with `unvisited = (blockFinsets G).erase F₁` and `P = ∅`. -/
noncomputable def blockCliqueCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (F₁ : Finset V) : Finset (Finset V) :=
  let _ := Classical.decEq V
  (blockCliqueCoverStep F₁ ((blockFinsets G).erase F₁) ∅).1

private noncomputable def setToFin {V : Type*} [Fintype V] (s : Set V) : Finset V :=
  let _ := Classical.decPred (· ∈ s)
  Finset.univ.filter (· ∈ s)

private theorem coe_setToFin {V : Type*} [Fintype V] (s : Set V) : (setToFin s : Set V) = s := by
  classical
  ext x
  change x ∈ (@Finset.univ V _).filter (· ∈ s) ↔ x ∈ s
  simp

private theorem setToFin_coe {V : Type*} [Fintype V] (A : Finset V) :
    setToFin (A : Set V) = A := by
  rw [← Finset.coe_inj, coe_setToFin]

private def PathClosed {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset (Finset V)) :
    Prop :=
  ∀ (A₁ A₂ B : G.BlockVertex),
    setToFin A₁.1 ∈ S → setToFin A₂.1 ∈ S →
      ∀ p : G.blockCutGraph.Walk (.inl A₁) (.inl A₂), p.IsPath →
        (.inl B : G.BlockCutVertex) ∈ p.support → setToFin B.1 ∈ S

private theorem pathClosed_inter_subsingleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Finset V)} (hS : PathClosed G S)
    {F : Finset V} (hFB : F ∈ blockFinsets G) (hFnot : F ∉ S)
    {A₁ A₂ : Finset V} (hA₁ : A₁ ∈ S) (hA₁B : A₁ ∈ blockFinsets G)
    (hA₂ : A₂ ∈ S) (hA₂B : A₂ ∈ blockFinsets G)
    {x₁ x₂ : V} (hx₁F : x₁ ∈ F) (hx₁A : x₁ ∈ A₁) (hx₂F : x₂ ∈ F) (hx₂A : x₂ ∈ A₂) :
    x₁ = x₂ := by
  by_contra hne
  let bF : G.BlockVertex := ⟨(F : Set V), mem_blockFinsets.mp hFB⟩
  let bA₁ : G.BlockVertex := ⟨(A₁ : Set V), mem_blockFinsets.mp hA₁B⟩
  let bA₂ : G.BlockVertex := ⟨(A₂ : Set V), mem_blockFinsets.mp hA₂B⟩
  have hFA₁ : F ≠ A₁ := fun h ↦ hFnot (h ▸ hA₁)
  have hFA₂ : F ≠ A₂ := fun h ↦ hFnot (h ▸ hA₂)
  have hFA₁_set : (F : Set V) ≠ (A₁ : Set V) := fun h ↦ hFA₁ (Finset.coe_inj.mp h)
  have hFA₂_set : (F : Set V) ≠ (A₂ : Set V) := fun h ↦ hFA₂ (Finset.coe_inj.mp h)
  have hx₁A₂ : x₁ ∉ A₂ := fun hx ↦
    hne (bF.2.inter_subsingleton bA₂.2 hFA₂_set ⟨hx₁F, hx⟩ ⟨hx₂F, hx₂A⟩)
  have hA₁A₂ : A₁ ≠ A₂ := fun h ↦ hx₁A₂ (h ▸ hx₁A)
  let c₁ : G.CutVertex := ⟨x₁, bF.2.isCutVertex_of_ne bA₁.2 hFA₁_set hx₁F hx₁A⟩
  let c₂ : G.CutVertex := ⟨x₂, bF.2.isCutVertex_of_ne bA₂.2 hFA₂_set hx₂F hx₂A⟩
  have hadj₁ : G.blockCutGraph.Adj (.inl bA₁) (.inr c₁) :=
    (G.blockCutGraph_adj_block_cutVertex bA₁ c₁).mpr hx₁A
  have hadj₂ : G.blockCutGraph.Adj (.inr c₁) (.inl bF) :=
    (G.blockCutGraph_adj_cutVertex_block c₁ bF).mpr hx₁F
  have hadj₃ : G.blockCutGraph.Adj (.inl bF) (.inr c₂) :=
    (G.blockCutGraph_adj_block_cutVertex bF c₂).mpr hx₂F
  have hadj₄ : G.blockCutGraph.Adj (.inr c₂) (.inl bA₂) :=
    (G.blockCutGraph_adj_cutVertex_block c₂ bA₂).mpr hx₂A
  let w : G.blockCutGraph.Walk (.inl bA₁) (.inl bA₂) :=
    .cons hadj₁ (.cons hadj₂ (.cons hadj₃ (.cons hadj₄ .nil)))
  have hw_path : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hb1F : bA₁ ≠ bF := fun h ↦ hFA₁_set (congrArg Subtype.val h).symm
    have hb2F : bF ≠ bA₂ := fun h ↦ hFA₂_set (congrArg Subtype.val h)
    have hb12 : bA₁ ≠ bA₂ := fun h ↦ hA₁A₂ (Finset.coe_inj.mp (congrArg Subtype.val h))
    have hc12 : c₁ ≠ c₂ := fun h ↦ hne (congrArg Subtype.val h)
    simp [w, hb1F, hb2F, hb12, hc12]
  have hin := hS bA₁ bA₂ bF (by rwa [setToFin_coe]) (by rwa [setToFin_coe]) w hw_path (by simp [w])
  rw [setToFin_coe] at hin
  exact hFnot hin

private theorem pathClosed_insert_of_share {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset (Finset V)} (hS : PathClosed G S)
    {F H : Finset V} (hFS : F ∈ S) (hFB : F ∈ blockFinsets G)
    (hHB : H ∈ blockFinsets G) (hHnot : H ∉ S) {x : V} (hxH : x ∈ H) (hxF : x ∈ F) :
    PathClosed G (insert H S) := by
  classical
  have hT : G.blockCutGraph.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hconn
  have hHF : H ≠ F := fun h ↦ hHnot (h ▸ hFS)
  have hHF_set : (H : Set V) ≠ (F : Set V) := fun h ↦ hHF (Finset.coe_inj.mp h)
  let bH : G.BlockVertex := ⟨(H : Set V), mem_blockFinsets.mp hHB⟩
  let bF : G.BlockVertex := ⟨(F : Set V), mem_blockFinsets.mp hFB⟩
  let c : G.CutVertex := ⟨x, bH.2.isCutVertex_of_ne bF.2 hHF_set hxH hxF⟩
  have hstep : ∀ (A₂ : G.BlockVertex), setToFin A₂.1 ∈ S →
      ∀ (B : G.BlockVertex) (p : G.blockCutGraph.Walk (.inl bH) (.inl A₂)), p.IsPath →
        (.inl B : G.BlockCutVertex) ∈ p.support → setToFin B.1 ∈ insert H S := by
    intro A₂ hA₂ B p hp hB
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath (.inl bF) (.inl A₂)
    have hadj₁ : G.blockCutGraph.Adj (.inl bH) (.inr c) :=
      (G.blockCutGraph_adj_block_cutVertex bH c).mpr hxH
    have hadj₂ : G.blockCutGraph.Adj (.inr c) (.inl bF) :=
      (G.blockCutGraph_adj_cutVertex_block c bF).mpr hxF
    let w : G.blockCutGraph.Walk (.inl bH) (.inl A₂) := .cons hadj₁ (.cons hadj₂ q)
    let wP := w.toPath
    have hpeq : p = wP.1 :=
      congrArg Subtype.val (hT.isAcyclic.subsingleton_path (.inl bH) (.inl A₂) |>.elim ⟨p, hp⟩ wP)
    rw [hpeq] at hB
    have hmem_w := w.support_toPath_subset_support hB
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem_w
    rcases hmem_w with h1 | h2 | h3
    · have : B = bH := Sum.inl.inj h1
      rw [this, setToFin_coe]
      exact Finset.mem_insert_self H S
    · cases h2
    · exact Finset.mem_insert_of_mem (hS bF A₂ B (by rwa [setToFin_coe]) hA₂ q hq h3)
  intro A₁ A₂ B hA₁ hA₂ p hp hB
  rcases Finset.mem_insert.mp hA₁ with h1 | h1 <;> rcases Finset.mem_insert.mp hA₂ with h2 | h2
  · have hb1 : A₁ = bH := Subtype.ext (by rw [← coe_setToFin A₁.1, h1])
    have hb2 : A₂ = bH := Subtype.ext (by rw [← coe_setToFin A₂.1, h2])
    subst hb1 hb2
    have hpeq : p = .nil :=
      congrArg Subtype.val (hT.isAcyclic.subsingleton_path (.inl bH) (.inl bH) |>.elim
        ⟨p, hp⟩ ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩)
    rw [hpeq, SimpleGraph.Walk.support_nil, List.mem_singleton] at hB
    have : B = bH := Sum.inl.inj hB
    rw [this, setToFin_coe]
    exact Finset.mem_insert_self H S
  · have hb1 : A₁ = bH := Subtype.ext (by rw [← coe_setToFin A₁.1, h1])
    subst hb1; exact hstep A₂ h2 B p hp hB
  · have hb2 : A₂ = bH := Subtype.ext (by rw [← coe_setToFin A₂.1, h2])
    subst hb2
    have hB' : (.inl B : G.BlockCutVertex) ∈ p.reverse.support := by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hstep A₁ h1 B p.reverse hp.reverse hB'
  · exact Finset.mem_insert_of_mem (hS A₁ A₂ B h1 h2 p hp hB)

private theorem exists_adj_block_of_ssubset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset (Finset V)} (hSsub : S ⊆ blockFinsets G)
    {F₁ D : Finset V} (hF₁ : F₁ ∈ S) (hDB : D ∈ blockFinsets G) (hDnot : D ∉ S) :
    ∃ B ∈ S, ∃ D' ∈ blockFinsets G \ S, (B ∩ D').Nonempty := by
  let bF₁ : G.BlockVertex := ⟨(F₁ : Set V), mem_blockFinsets.mp (hSsub hF₁)⟩
  let bD : G.BlockVertex := ⟨(D : Set V), mem_blockFinsets.mp hDB⟩
  obtain ⟨w⟩ := (SimpleGraph.blockCutGraph_isTree_iff.mpr hconn).connected.preconnected
    (.inl bF₁) (.inl bD)
  have key : ∀ {u v : G.BlockCutVertex} (q : G.blockCutGraph.Walk u v), v = .inl bD →
      (∀ A : G.BlockVertex, u = .inl A → setToFin A.1 ∈ S) →
      (∀ c : G.CutVertex, u = .inr c → ∃ B ∈ S, (c : V) ∈ B) →
      ∃ B ∈ S, ∃ D' ∈ blockFinsets G \ S, (B ∩ D').Nonempty := by
    intro u v q
    induction q with
    | nil =>
      intro hv hu _
      have hin := hu bD hv
      rw [setToFin_coe] at hin
      exact (hDnot hin).elim
    | @cons x y z hxy q' ih =>
      intro hz hxB hxC
      subst hz
      rcases x with A | c <;> rcases y with A' | c'
      · simp at hxy
      · refine ih rfl (fun _ h ↦ by cases h) (fun d hd ↦ ?_)
        have hcd : c' = d := Sum.inr.inj hd
        subst hcd
        refine ⟨setToFin A.1, hxB A rfl, ?_⟩
        have hcA : (c'.1 : V) ∈ A.1 := (G.blockCutGraph_adj_block_cutVertex A c').mp hxy
        rwa [← coe_setToFin A.1] at hcA
      · by_cases hA' : setToFin A'.1 ∈ S
        · exact ih rfl (fun _ h ↦ by obtain rfl : _ = A' := Sum.inl.inj h.symm; exact hA')
            (fun _ h ↦ by cases h)
        · obtain ⟨B, hBS, hcB⟩ := hxC c rfl
          have hA'B : setToFin A'.1 ∈ blockFinsets G := by
            rw [mem_blockFinsets, coe_setToFin]; exact A'.2
          refine ⟨B, hBS, setToFin A'.1, Finset.mem_sdiff.mpr ⟨hA'B, hA'⟩, c.1,
            Finset.mem_inter.mpr ⟨hcB, ?_⟩⟩
          have hcA' : (c.1 : V) ∈ A'.1 := (G.blockCutGraph_adj_cutVertex_block c A').mp hxy
          rwa [← coe_setToFin A'.1] at hcA'
      · simp at hxy
  exact key w rfl
    (fun _ h ↦ by obtain rfl := Sum.inl.inj h.symm; simpa [bF₁, setToFin_coe] using hF₁)
    (fun _ h ↦ by cases h)

private structure StepPre {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F₁ F : Finset V) (unv P : Finset (Finset V)) : Prop where
  F_mem : F ∈ blockFinsets G
  unv_sub : unv ⊆ blockFinsets G
  F_notMem : F ∉ unv
  F₁_notMem : F₁ ∉ unv
  vis_closed : PathClosed G (blockFinsets G \ unv)
  prev_closed : PathClosed G ((blockFinsets G \ unv).erase F)
  matching : IsCliqueMatching G P
  cliques_sub : ∀ C ∈ P, ∃ A ∈ (blockFinsets G \ unv).erase F, C ⊆ A
  root_empty : F = F₁ → P = ∅

private structure StepPost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset V) (unv P P_out unv_out : Finset (Finset V)) : Prop where
  unv_sub : unv_out ⊆ unv
  P_sub : P ⊆ P_out
  vis_closed : PathClosed G (blockFinsets G \ unv_out)
  matching : IsCliqueMatching G P_out
  cliques_sub : ∀ C ∈ P_out, ∃ A ∈ blockFinsets G \ unv_out, C ⊆ A
  F_covered : F ⊆ cliqueMatchingVerts P_out
  visited_covered : ∀ D ∈ unv \ unv_out, D ⊆ cliqueMatchingVerts P_out
  new_disj : ∀ C ∈ P_out, C ∉ P → ∀ D ∈ unv_out, Disjoint C D

private lemma blockCliqueCoverLoop_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsBlockGraph G)
    {F₁ : Finset V} (N : ℕ)
    (hIH : ∀ (H : Finset V) (unv' P' : Finset (Finset V)),
      unv'.card < N → StepPre G F₁ H unv' P' →
      StepPost G H unv' P' (blockCliqueCoverStepAux H unv' P').1.1
        (blockCliqueCoverStepAux H unv' P').1.2)
    (F F' : Finset V) (children : List (Finset V)) (P unv : Finset (Finset V))
    (hunv_le : unv.card ≤ N) (hunv_sub : unv ⊆ blockFinsets G) (hF₁_not : F₁ ∉ unv)
    (hF_vis : F ∈ blockFinsets G \ unv) (hclosed : PathClosed G (blockFinsets G \ unv))
    (hP : IsCliqueMatching G P) (hP_sub : ∀ C ∈ P, ∃ A ∈ blockFinsets G \ unv, C ⊆ A)
    (hchildren_share : ∀ H ∈ children, (H ∩ F).Nonempty)
    (hchildren_sup : ∀ D ∈ unv, (D ∩ F').Nonempty → D ∈ children) :
    let res := blockCliqueCoverLoopAux children P unv
    let P_out := res.1.1
    let unv_out := res.1.2
    unv_out ⊆ unv ∧ P ⊆ P_out ∧ PathClosed G (blockFinsets G \ unv_out) ∧
      IsCliqueMatching G P_out ∧ (∀ C ∈ P_out, ∃ A ∈ blockFinsets G \ unv_out, C ⊆ A) ∧
      (∀ D ∈ unv \ unv_out, D ⊆ cliqueMatchingVerts P_out) ∧
      (∀ C ∈ P_out, C ∉ P → ∀ D ∈ unv_out, Disjoint C D) ∧
      (∀ D ∈ unv_out, D ∉ children) := by
  induction children generalizing P unv with
  | nil =>
    simp only [blockCliqueCoverLoopAux.eq_1]
    refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, hclosed, hP, hP_sub, ?_, ?_, ?_⟩
    · intro D hD; simp at hD
    · intro C hC hnot; exact (hnot hC).elim
    · intro D _ hmem; simp at hmem
  | cons H rest ih =>
    simp only [blockCliqueCoverLoopAux]
    split_ifs with hmem
    · have hH_mem : H ∈ blockFinsets G := hunv_sub hmem
      have hH_not_vis : H ∉ blockFinsets G \ unv := fun h ↦ (Finset.mem_sdiff.mp h).2 hmem
      have hH_ne_F₁ : H ≠ F₁ := fun h ↦ hF₁_not (h ▸ hmem)
      obtain ⟨x, hxHF⟩ := hchildren_share H List.mem_cons_self
      rw [Finset.mem_inter] at hxHF
      have hvis_eq : blockFinsets G \ unv.erase H = insert H (blockFinsets G \ unv) := by
        ext A; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; constructor
        · rintro ⟨hAB, hAne⟩
          by_cases hAH : A = H; exacts [Or.inl hAH, Or.inr ⟨hAB, fun hAu ↦ hAne ⟨hAH, hAu⟩⟩]
        · rintro (rfl | ⟨hAB, hAn⟩)
          exacts [⟨hH_mem, fun h ↦ h.1 rfl⟩, ⟨hAB, fun h ↦ hAn h.2⟩]
      have hprev_eq : (blockFinsets G \ unv.erase H).erase H = blockFinsets G \ unv := by
        rw [hvis_eq, Finset.erase_insert hH_not_vis]
      have hpreH : StepPre G F₁ H (unv.erase H) P :=
        { F_mem := hH_mem, unv_sub := (Finset.erase_subset H unv).trans hunv_sub
          F_notMem := Finset.notMem_erase H unv
          F₁_notMem := fun h ↦ hF₁_not (Finset.mem_of_mem_erase h)
          vis_closed := by
            rw [hvis_eq]
            exact pathClosed_insert_of_share hG.connected hclosed hF_vis
              (Finset.mem_sdiff.mp hF_vis).1 hH_mem hH_not_vis hxHF.1 hxHF.2
          prev_closed := by rw [hprev_eq]; exact hclosed
          matching := hP, cliques_sub := by rw [hprev_eq]; exact hP_sub
          root_empty := fun h ↦ (hH_ne_F₁ h).elim }
      have hlt : (unv.erase H).card < N :=
        Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem hmem) hunv_le
      have hstep := hIH H (unv.erase H) P hlt hpreH
      let res := blockCliqueCoverStepAux H (unv.erase H) P
      have hrest := ih res.1.1 res.1.2
        (Nat.le_trans (Finset.card_le_card (hstep.unv_sub.trans (Finset.erase_subset H unv)))
          hunv_le)
        (hstep.unv_sub.trans ((Finset.erase_subset H unv).trans hunv_sub))
        (fun h ↦ hF₁_not (Finset.erase_subset H unv (hstep.unv_sub h)))
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hF_vis).1,
          fun h ↦ (Finset.mem_sdiff.mp hF_vis).2 (Finset.erase_subset H unv (hstep.unv_sub h))⟩)
        hstep.vis_closed hstep.matching hstep.cliques_sub
        (fun D hD ↦ hchildren_share D (List.mem_cons_of_mem H hD))
        (fun D hD hDF' ↦ by
          have hDe := hstep.unv_sub hD
          rcases List.mem_cons.mp
              (hchildren_sup D (Finset.mem_of_mem_erase hDe) hDF') with rfl | hDr
          exacts [(Finset.notMem_erase D unv hDe).elim, hDr])
      dsimp only at hrest ⊢
      rcases hrest with ⟨hunv2, hP2, hcl2, hm2, hcsub2, hcov2, hdisj2, hnot2⟩
      refine ⟨hunv2.trans (hstep.unv_sub.trans (Finset.erase_subset H unv)), hstep.P_sub.trans hP2,
        hcl2, hm2, hcsub2, ?_, ?_, ?_⟩
      · intro D hD; rw [Finset.mem_sdiff] at hD
        by_cases hDH : D = H
        · subst hDH; exact Finset.Subset.trans hstep.F_covered (cliqueMatchingVerts_mono hP2)
        · by_cases hD1 : D ∈ res.1.2
          · exact hcov2 D (Finset.mem_sdiff.mpr ⟨hD1, hD.2⟩)
          · exact Finset.Subset.trans (hstep.visited_covered D
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hDH, hD.1⟩, hD1⟩))
              (cliqueMatchingVerts_mono hP2)
      · intro C hC hCnotP D hD
        by_cases hCP1 : C ∈ res.1.1
        exacts [hstep.new_disj C hCP1 hCnotP D (hunv2 hD), hdisj2 C hC hCP1 D hD]
      · intro D hD hDmem; rcases List.mem_cons.mp hDmem with rfl | hDr
        exacts [Finset.notMem_erase D unv (hstep.unv_sub (hunv2 hD)), hnot2 D hD hDr]
    · have hrest := ih P unv hunv_le hunv_sub hF₁_not hF_vis hclosed hP hP_sub
        (fun D hD ↦ hchildren_share D (List.mem_cons_of_mem H hD))
        (fun D hD hDF' ↦ by
          rcases List.mem_cons.mp (hchildren_sup D hD hDF') with rfl | hDr
          exacts [(hmem hD).elim, hDr])
      rcases hrest with ⟨hunv2, hP2, hcl2, hm2, hcsub2, hcov2, hdisj2, hnot2⟩
      refine ⟨hunv2, hP2, hcl2, hm2, hcsub2, hcov2, hdisj2, fun D hD hDmem ↦ ?_⟩
      rcases List.mem_cons.mp hDmem with rfl | hDr
      exacts [hmem (hunv2 hD), hnot2 D hD hDr]

private theorem blockCliqueCoverStep_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁B : F₁ ∈ blockFinsets G)
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁)
    (N : ℕ) (F : Finset V) (unv P : Finset (Finset V)) (hunv_le : unv.card ≤ N)
    (hpre : StepPre G F₁ F unv P) :
    StepPost G F unv P (blockCliqueCoverStepAux F unv P).1.1
      (blockCliqueCoverStepAux F unv P).1.2 := by
  induction N using Nat.strong_induction_on generalizing F unv P with | ind N ih =>
  have hIH : ∀ (H : Finset V) (unv' P' : Finset (Finset V)),
      unv'.card < N → StepPre G F₁ H unv' P' →
      StepPost G H unv' P' (blockCliqueCoverStepAux H unv' P').1.1
        (blockCliqueCoverStepAux H unv' P').1.2 :=
    fun H unv' P' hlt hpre' ↦ ih unv'.card hlt H unv' P' le_rfl hpre'
  rw [blockCliqueCoverStepAux.eq_1]
  let F' := F \ cliqueMatchingVerts P
  let P₁ := if 2 ≤ F'.card then insert F' P else P
  let children := (unv.filter fun H ↦ (H ∩ F').Nonempty).toList
  have hF_two : 2 ≤ F.card := by
    simpa only [Set.ncard_coe_finset] using
      two_le_ncard_of_isBlock_of_isBlockGraph hG hcard (mem_blockFinsets.mp hpre.F_mem)
  have hF_clique : G.IsClique (F : Set V) :=
    hG.isClique_of_isBlock (mem_blockFinsets.mp hpre.F_mem)
  have hinter_sub : ∀ x₁ ∈ F ∩ cliqueMatchingVerts P, ∀ x₂ ∈ F ∩ cliqueMatchingVerts P,
      x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂; rw [Finset.mem_inter, mem_cliqueMatchingVerts] at hx₁ hx₂
    obtain ⟨hx₁F, C₁, hC₁, hx₁C⟩ := hx₁; obtain ⟨hx₂F, C₂, hC₂, hx₂C⟩ := hx₂
    obtain ⟨A₁, hA₁, hCA₁⟩ := hpre.cliques_sub C₁ hC₁
    obtain ⟨A₂, hA₂, hCA₂⟩ := hpre.cliques_sub C₂ hC₂
    exact pathClosed_inter_subsingleton hpre.prev_closed hpre.F_mem (Finset.notMem_erase _ _)
      hA₁ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA₁).2).1
      hA₂ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA₂).2).1
      hx₁F (hCA₁ hx₁C) hx₂F (hCA₂ hx₂C)
  have hinter_le : (F ∩ cliqueMatchingVerts P).card ≤ 1 := Finset.card_le_one.mpr hinter_sub
  have hcard_split : F'.card + (F ∩ cliqueMatchingVerts P).card = F.card :=
    Finset.card_sdiff_add_card_inter F (cliqueMatchingVerts P)
  have hP₁ : IsCliqueMatching G P₁ := by
    dsimp only [P₁]; split_ifs with h2
    · exact hpre.matching.insert (hF_clique.subset Finset.sdiff_subset) h2 Finset.sdiff_disjoint
    · exact hpre.matching
  have hP₁_sub : ∀ C ∈ P₁, ∃ A ∈ blockFinsets G \ unv, C ⊆ A := by
    intro C hC; dsimp only [P₁] at hC; split_ifs at hC with h2
    · rcases Finset.mem_insert.mp hC with rfl | hCP
      · exact ⟨F, Finset.mem_sdiff.mpr ⟨hpre.F_mem, hpre.F_notMem⟩, Finset.sdiff_subset⟩
      · obtain ⟨A, hA, hCA⟩ := hpre.cliques_sub C hCP; exact ⟨A, Finset.mem_of_mem_erase hA, hCA⟩
    · obtain ⟨A, hA, hCA⟩ := hpre.cliques_sub C hC; exact ⟨A, Finset.mem_of_mem_erase hA, hCA⟩
  have hchildren_share : ∀ H ∈ children, (H ∩ F).Nonempty := fun H hH ↦ by
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hH)).2
    rw [Finset.mem_inter] at hx; exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.sdiff_subset hx.2⟩⟩
  have hchildren_sup : ∀ D ∈ unv, (D ∩ F').Nonempty → D ∈ children := fun D hD hDF' ↦
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hD, hDF'⟩)
  have hloop := blockCliqueCoverLoop_spec hG N hIH F F' children P₁ unv
    hunv_le hpre.unv_sub hpre.F₁_notMem (Finset.mem_sdiff.mpr ⟨hpre.F_mem, hpre.F_notMem⟩)
    hpre.vis_closed hP₁ hP₁_sub hchildren_share hchildren_sup
  dsimp only at hloop
  rcases hloop with ⟨hunv_out, hP₁_out, hcl_out, hm_out, hcsub_out, hcov_out, hdisj_out, hnot_out⟩
  have hF_cov : F ⊆ cliqueMatchingVerts (blockCliqueCoverLoopAux children P₁ unv).1.1 := by
    intro z hzF
    by_cases hzP : z ∈ cliqueMatchingVerts P
    · have hPP₁ : P ⊆ P₁ := by
        dsimp only [P₁]; split_ifs; exacts [Finset.subset_insert _ _, Finset.Subset.rfl]
      exact cliqueMatchingVerts_mono (hPP₁.trans hP₁_out) hzP
    · have hzF' : z ∈ F' := Finset.mem_sdiff.mpr ⟨hzF, hzP⟩
      by_cases h2 : 2 ≤ F'.card
      · have hF'P₁ : F' ∈ P₁ := by
          simp only [P₁, h2, ↓reduceIte]; exact Finset.mem_insert_self _ _
        exact mem_cliqueMatchingVerts.mpr ⟨F', hP₁_out hF'P₁, hzF'⟩
      · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by omega : F'.card = 1)
        have hzu : z = u := Finset.mem_singleton.mp (hu_eq ▸ hzF'); subst hzu
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 1 ≤ (F ∩ cliqueMatchingVerts P).card)
        have hc_mem := Finset.mem_inter.mp hc
        have hcu : c ≠ z := fun h ↦ hzP (h ▸ hc_mem.2)
        have hnotFree : ¬ IsFreeVertex G z := by
          rintro ⟨v, hv⟩
          have hsub_pair : ∀ A ∈ blockFinsets G, z ∈ A → A ⊆ {z, v} := fun A hAB hzA x hx ↦ by
            by_cases hxz : x = z
            · simp [hxz]
            · have hx_mem : x ∈ G.neighborSet z :=
                (hG.isClique_of_isBlock (mem_blockFinsets.mp hAB)) hzA hx (Ne.symm hxz)
              rw [hv, Set.mem_singleton_iff] at hx_mem; simp [hx_mem]
          have hF₁_two : 2 ≤ F₁.card := by
            simpa only [Set.ncard_coe_finset] using
              two_le_ncard_of_isBlock_of_isBlockGraph hG hcard (mem_blockFinsets.mp hF₁B)
          have hpair_le : ({z, v} : Finset V).card ≤ 2 := Finset.card_le_two
          have hFeq : F = {z, v} :=
            Finset.eq_of_subset_of_card_le (hsub_pair F hpre.F_mem hzF) (by omega)
          have hF₁eq : F₁ = {z, v} :=
            Finset.eq_of_subset_of_card_le (hsub_pair F₁ hF₁B (hfree z ⟨v, hv⟩)) (by omega)
          have hPemp := hpre.root_empty (hFeq.trans hF₁eq.symm)
          simp [F', hPemp] at h2; omega
        have hadj_zc : G.Adj z c := hF_clique hzF hc_mem.1 hcu.symm
        have hex_w : ∃ w : V, G.Adj z w ∧ w ≠ c := by
          by_contra hno; push Not at hno; apply hnotFree; refine ⟨c, Set.ext fun w ↦ ?_⟩
          rw [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
          exact ⟨fun h ↦ hno w h, fun h ↦ h ▸ hadj_zc⟩
        obtain ⟨w, hadj_zw, hwc⟩ := hex_w
        have hw_not_F : w ∉ F := fun hwF ↦ by
          by_cases hwP : w ∈ cliqueMatchingVerts P
          · exact hwc (hinter_sub w (Finset.mem_inter.mpr ⟨hwF, hwP⟩) c hc)
          · have hwF' : w ∈ F' := Finset.mem_sdiff.mpr ⟨hwF, hwP⟩
            rw [hu_eq, Finset.mem_singleton] at hwF'; exact hadj_zw.ne hwF'.symm
        obtain ⟨H_set, hHB, hzwH⟩ := hadj_zw.exists_isBlock_superset_pair
        let H := setToFin H_set
        have hHB_fin : H ∈ blockFinsets G := by rw [mem_blockFinsets, coe_setToFin]; exact hHB
        have hzH : z ∈ H := by rw [← Finset.mem_coe, coe_setToFin]; exact hzwH (Set.mem_insert _ _)
        have hwH : w ∈ H := by
          rw [← Finset.mem_coe, coe_setToFin]
          exact hzwH (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hH_unv : H ∈ unv := by
          by_contra hHnot
          obtain ⟨C, hCP, hcC⟩ := mem_cliqueMatchingVerts.mp hc_mem.2
          obtain ⟨A, hA, hCA⟩ := hpre.cliques_sub C hCP
          exact hcu.symm (pathClosed_inter_subsingleton hpre.prev_closed hpre.F_mem
            (Finset.notMem_erase _ _)
            (Finset.mem_erase.mpr ⟨fun h ↦ hw_not_F (h ▸ hwH),
              Finset.mem_sdiff.mpr ⟨hHB_fin, hHnot⟩⟩)
            hHB_fin hA (Finset.mem_sdiff.mp (Finset.mem_erase.mp hA).2).1
            hzF hzH hc_mem.1 (hCA hcC))
        have hH_child := hchildren_sup H hH_unv ⟨z, Finset.mem_inter.mpr ⟨hzH, hzF'⟩⟩
        exact hcov_out H (Finset.mem_sdiff.mpr ⟨hH_unv, fun h ↦ hnot_out H h hH_child⟩) hzH
  refine
    { unv_sub := hunv_out
      P_sub := (by
        have hPP₁ : P ⊆ P₁ := by
          dsimp only [P₁]; split_ifs; exacts [Finset.subset_insert _ _, Finset.Subset.rfl]
        exact hPP₁.trans hP₁_out)
      vis_closed := hcl_out, matching := hm_out, cliques_sub := hcsub_out
      F_covered := hF_cov, visited_covered := hcov_out
      new_disj := fun C hC hCnotP D hD ↦ by
        have hdisjF' : Disjoint F' D := Finset.disjoint_left.mpr fun z hzF' hzD ↦
          hnot_out D hD (hchildren_sup D (hunv_out hD) ⟨z, Finset.mem_inter.mpr ⟨hzD, hzF'⟩⟩)
        by_cases hCP₁ : C ∈ P₁
        · dsimp only [P₁] at hCP₁; split_ifs at hCP₁ with h2
          · rcases Finset.mem_insert.mp hCP₁ with rfl | hCP
            exacts [hdisjF', (hCnotP hCP).elim]
          · exact (hCnotP hCP₁).elim
        · exact hdisj_out C hC hCP₁ D hD }

private theorem blockCliqueCover_post {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁B : G.IsBlock (F₁ : Set V))
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁) :
    IsCliqueMatching G (blockCliqueCover G F₁) ∧
      cliqueMatchingVerts (blockCliqueCover G F₁) = Finset.univ := by
  let _ := Classical.decEq V
  have hF₁_mem : F₁ ∈ blockFinsets G := mem_blockFinsets.mpr hF₁B
  let unv := (blockFinsets G).erase F₁
  have hvis_eq : blockFinsets G \ unv = {F₁} := by
    ext A; simp only [unv, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]; constructor
    · rintro ⟨hAB, hne⟩; by_contra hne'; exact hne ⟨hne', hAB⟩
    · rintro rfl; exact ⟨hF₁_mem, fun h ↦ h.1 rfl⟩
  have hvis_closed : PathClosed G (blockFinsets G \ unv) := by
    rw [hvis_eq]; intro A₁ A₂ B h₁ h₂ p hp hB
    rw [Finset.mem_singleton] at h₁ h₂
    have hb12 : A₁ = A₂ := Subtype.ext (by rw [← coe_setToFin A₁.1, ← coe_setToFin A₂.1, h₁, h₂])
    subst hb12
    have hT := SimpleGraph.blockCutGraph_isTree_iff.mpr hG.connected
    have hpeq : p = .nil := congrArg Subtype.val
      (hT.isAcyclic.subsingleton_path (.inl A₁) (.inl A₁) |>.elim ⟨p, hp⟩ ⟨.nil, .nil⟩)
    rw [hpeq, SimpleGraph.Walk.support_nil, List.mem_singleton] at hB
    rw [Sum.inl.inj hB, h₁]; exact Finset.mem_singleton_self _
  have hprev_closed : PathClosed G ((blockFinsets G \ unv).erase F₁) := by
    rw [hvis_eq, Finset.erase_singleton]; intro A₁ _ _ h₁; simp at h₁
  have hpre : StepPre G F₁ F₁ unv ∅ :=
    { F_mem := hF₁_mem, unv_sub := Finset.erase_subset F₁ (blockFinsets G)
      F_notMem := Finset.notMem_erase F₁ (blockFinsets G)
      F₁_notMem := Finset.notMem_erase F₁ (blockFinsets G)
      vis_closed := hvis_closed, prev_closed := hprev_closed
      matching := isCliqueMatching_empty G, cliques_sub := fun C hC ↦ by simp at hC
      root_empty := fun _ ↦ rfl }
  have hstep := blockCliqueCoverStep_spec hG hcard hF₁_mem hfree unv.card F₁ unv ∅ le_rfl hpre
  change StepPost G F₁ unv ∅ (blockCliqueCoverStep F₁ unv ∅).1
    (blockCliqueCoverStep F₁ unv ∅).2 at hstep
  have hunv_emp : (blockCliqueCoverStep F₁ unv ∅).2 = ∅ := by
    by_contra hne
    obtain ⟨D, hD⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hF₁S : F₁ ∈ blockFinsets G \ (blockCliqueCoverStep F₁ unv ∅).2 := Finset.mem_sdiff.mpr
      ⟨hF₁_mem, fun h ↦ Finset.notMem_erase F₁ (blockFinsets G) (hstep.unv_sub h)⟩
    obtain ⟨B, hBS, D', hD'S, x, hx⟩ := exists_adj_block_of_ssubset hG.connected Finset.sdiff_subset
      hF₁S (Finset.erase_subset _ _ (hstep.unv_sub hD)) (fun h ↦ (Finset.mem_sdiff.mp h).2 hD)
    rw [Finset.mem_inter] at hx
    have hD'_out : D' ∈ (blockCliqueCoverStep F₁ unv ∅).2 := by
      rw [Finset.mem_sdiff] at hD'S; by_contra hnot
      exact hD'S.2 (Finset.mem_sdiff.mpr ⟨hD'S.1, hnot⟩)
    have hB_cov : B ⊆ cliqueMatchingVerts (blockCliqueCoverStep F₁ unv ∅).1 := by
      rw [Finset.mem_sdiff] at hBS
      by_cases hBunv : B ∈ unv
      · exact hstep.visited_covered B (Finset.mem_sdiff.mpr ⟨hBunv, hBS.2⟩)
      · have hBF₁ : B = F₁ := by
          have hmem : B ∈ blockFinsets G \ unv := Finset.mem_sdiff.mpr ⟨hBS.1, hBunv⟩
          rwa [hvis_eq, Finset.mem_singleton] at hmem
        exact hBF₁ ▸ hstep.F_covered
    obtain ⟨C, hCP, hxC⟩ := mem_cliqueMatchingVerts.mp (hB_cov hx.1)
    exact Finset.disjoint_left.mp (hstep.new_disj C hCP (by simp) D' hD'_out) hxC hx.2
  refine ⟨hstep.matching, Finset.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
  obtain ⟨B_set, hBB, hvB⟩ := SimpleGraph.exists_isBlock_mem G v
  let B := setToFin B_set
  have hBB_fin : B ∈ blockFinsets G := by rw [mem_blockFinsets, coe_setToFin]; exact hBB
  have hvB_fin : v ∈ B := by rw [← Finset.mem_coe, coe_setToFin]; exact hvB
  by_cases hBF₁ : B = F₁
  · exact hstep.F_covered (hBF₁ ▸ hvB_fin)
  · exact hstep.visited_covered B
      (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hBF₁, hBB_fin⟩, by rw [hunv_emp]; simp⟩)
      hvB_fin

/-- **Proposition (`\label{pro:algopartblockgraph}`)**: if `G` is a finite block graph with
`2 ≤ Fintype.card V` and `F₁` is a block of `G` containing every free vertex of `G`, then
`blockCliqueCover G F₁` is a valid clique matching of `G`. -/
theorem isCliqueMatching_blockCliqueCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁ : G.IsBlock (F₁ : Set V))
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁) :
    IsCliqueMatching G (blockCliqueCover G F₁) :=
  (blockCliqueCover_post hG hcard hF₁ hfree).1

/-- **Proposition (`\label{pro:algopartblockgraph}`, full vertex coverage)**: in the setting of
`isCliqueMatching_blockCliqueCover`, `blockCliqueCover G F₁` covers all vertices of `G`. -/
theorem cliqueMatchingVerts_blockCliqueCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁ : G.IsBlock (F₁ : Set V))
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁) :
    cliqueMatchingVerts (blockCliqueCover G F₁) = Finset.univ :=
  (blockCliqueCover_post hG hcard hF₁ hfree).2

/-- Size and optimality of `blockCliqueCover G F₁`. -/
theorem cliqueMatchingSize_blockCliqueCover {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁ : G.IsBlock (F₁ : Set V))
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁) :
    cliqueMatchingSize (blockCliqueCover G F₁) = Fintype.card V := by
  change (cliqueMatchingVerts (blockCliqueCover G F₁)).card = Fintype.card V
  rw [cliqueMatchingVerts_blockCliqueCover hG hcard hF₁ hfree, Finset.card_univ]

/-- Any finite block graph with `2 ≤ Fintype.card V` having a block containing all free vertices
satisfies `cliqueMatchingNumber G = Fintype.card V`. -/
theorem cliqueMatchingNumber_eq_card_of_isBlockGraph_freeVerts_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    {F₁ : Finset V} (hF₁ : G.IsBlock (F₁ : Set V))
    (hfree : ∀ w : V, IsFreeVertex G w → w ∈ F₁) :
    cliqueMatchingNumber G = Fintype.card V :=
  le_antisymm (cliqueMatchingNumber_le_card G)
    ((cliqueMatchingSize_blockCliqueCover hG hcard hF₁ hfree) ▸
      cliqueMatchingSize_le_cliqueMatchingNumber
        (isCliqueMatching_blockCliqueCover hG hcard hF₁ hfree))

private theorem diagNu_of_cliqueMatchingNumber_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hb : cliqueMatchingNumber G = Fintype.card V)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) := by
  obtain ⟨B, hB, hBc⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  rw [hb] at hBc
  let P := CIMatching.ofCliqueMatching G hB
  refine le_antisymm ?_ (card_mul_pred_le_diagNu G K hk)
  have hup := diagNu_le_two_mul_card_sub_bVal P K hk
  have hPb : P.bVal = Fintype.card V := by
    change cliqueMatchingSize B = Fintype.card V
    exact hBc
  rw [hPb] at hup
  have hsub : 2 * Fintype.card V - Fintype.card V = Fintype.card V := by omega
  rwa [hsub] at hup

/-- **Corollary 5.3 (whisker-free `b(G)`)**: a finite whisker-free block graph with
`2 ≤ Fintype.card V` satisfies `cliqueMatchingNumber G = Fintype.card V`. -/
theorem cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    (hwf : IsWhiskerFree G) :
    cliqueMatchingNumber G = Fintype.card V := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨B, hB, -⟩ := SimpleGraph.exists_isBlock_mem G v
  exact cliqueMatchingNumber_eq_card_of_isBlockGraph_freeVerts_mem hG hcard
    (by rw [coe_setToFin]; exact hB) (fun w hw ↦ (hwf w hw).elim)

/-- **Corollary 5.3 (whisker-free `diagNu`)**: a finite whisker-free block graph with
`2 ≤ Fintype.card V` satisfies `diagNu G K k = Fintype.card V * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_of_isBlockGraph_whiskerFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V) (hwf : IsWhiskerFree G)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) :=
  diagNu_of_cliqueMatchingNumber_eq_card
    (cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree hG hcard hwf) K hk

/-- **Corollary 5.3 (whisker-free `diagFThreshold`)**: a finite whisker-free block graph with
`2 ≤ Fintype.card V` satisfies `diagFThreshold G K = Fintype.card V`. -/
theorem diagFThreshold_of_isBlockGraph_whiskerFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V) (hwf : IsWhiskerFree G)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_of_isBlockGraph_whiskerFree hG hcard hwf K hk)

/-- **Corollary 5.3 (at most one whisker `b(G)`)**: a finite block graph with
`2 ≤ Fintype.card V` and at most one whisker edge satisfies
`cliqueMatchingNumber G = Fintype.card V`. -/
theorem cliqueMatchingNumber_of_isBlockGraph_atMostOneWhisker {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    (hwhi : ∀ e₁ e₂ : Sym2 V, IsWhiskerEdge G e₁ → IsWhiskerEdge G e₂ → e₁ = e₂) :
    cliqueMatchingNumber G = Fintype.card V := by
  classical
  by_cases hwf : IsWhiskerFree G
  · exact cliqueMatchingNumber_eq_card_of_isBlockGraph_whiskerFree hG hcard hwf
  · simp only [IsWhiskerFree, not_forall, not_not] at hwf
    obtain ⟨u, v, huv⟩ := hwf
    have hadj : G.Adj u v := by rw [← SimpleGraph.mem_neighborSet, huv]; exact Set.mem_singleton v
    have he₁ : IsWhiskerEdge G s(u, v) := ⟨hadj, u, v, rfl, huv⟩
    have hB : G.IsBlock (({u, v} : Finset V) : Set V) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        isBlock_pair_of_neighborSet_eq_singleton huv
    refine cliqueMatchingNumber_eq_card_of_isBlockGraph_freeVerts_mem hG hcard hB (fun w hw ↦ ?_)
    obtain ⟨z, hz⟩ := hw
    have hadj_wz : G.Adj w z := by rw [← SimpleGraph.mem_neighborSet, hz]; exact Set.mem_singleton z
    have he₂ : IsWhiskerEdge G s(w, z) := ⟨hadj_wz, w, z, rfl, hz⟩
    have hmem : w ∈ s(u, v) := (hwhi s(w, z) s(u, v) he₂ he₁) ▸ (by simp)
    rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp

/-- **Corollary 5.3 (at most one whisker `diagNu`)**: a finite block graph with
`2 ≤ Fintype.card V` and at most one whisker edge satisfies
`diagNu G K k = Fintype.card V * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_of_isBlockGraph_atMostOneWhisker {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    (hwhi : ∀ e₁ e₂ : Sym2 V, IsWhiskerEdge G e₁ → IsWhiskerEdge G e₂ → e₁ = e₂)
    (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = Fintype.card V * (k - 1) :=
  diagNu_of_cliqueMatchingNumber_eq_card
    (cliqueMatchingNumber_of_isBlockGraph_atMostOneWhisker hG hcard hwhi) K hk

/-- **Corollary 5.3 (at most one whisker `diagFThreshold`)**: a finite block graph with
`2 ≤ Fintype.card V` and at most one whisker edge satisfies
`diagFThreshold G K = Fintype.card V`. -/
theorem diagFThreshold_of_isBlockGraph_atMostOneWhisker {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsBlockGraph G) (hcard : 2 ≤ Fintype.card V)
    (hwhi : ∀ e₁ e₂ : Sym2 V, IsWhiskerEdge G e₁ → IsWhiskerEdge G e₂ → e₁ = e₂)
    (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (Fintype.card V : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K
    (fun hk ↦ diagNu_of_isBlockGraph_atMostOneWhisker hG hcard hwhi K hk)

end BlockCliqueCoverAlgorithm

end Papers.arxiv_2608_28083
