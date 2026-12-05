module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Gwenaël Joret, Piotr
   Micek, Martin Milanič, Michał Pilipczuk, "Tree decompositions whose trees are subgraphs: An
   application of Simon's factorization", arXiv:2602.24270 (v1),
   https://arxiv.org/abs/2602.24270. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.SimonFactorization
public import Papers.arxiv_2602_24270.InterfaceGraph
public import Papers.arxiv_2602_24270.Abstraction
public import Papers.arxiv_2602_24270.ForestDecomposition

/-!
# Boundary-Edge Gluing Counterexamples

Constructs two counterexamples on canonical `SubInterfaceGraph`, `InterfaceGraph`, and
`Abstraction` carriers under standard Lean axioms for intermediate gluing steps of
`\label{lem:technical}` in `arXiv:2602.24270v1`:

1. **Binary factorization** (`k = 3`, `Fin 3`): compatible basic `binaryLeftGraph`,
   `binaryRightGraph` with `X = ∅ ⊆ L₁`, `X₁ = ∅`, `X₂ = R₁ ∩ L₂`, `complexity (G_i - X_i) = 0`,
   and `|N_{G - X}(V(G₂) - X₂)| = 0`, yet `complexity (G - X) = 1`.
2. **Unranked idempotent factorization** (`k = 2`, `n = 2`, `Fin 6`): compatible basic
   `unrankedSeq` sharing idempotent `unrankedAbstraction` (`A * A = A`) with width-`0` suitable
   forest decompositions `(⊥, {·})` and `M₀ = ∅`, where `unrankedClaimBag` of
   `\label{claim:suitable-forest-decompostition}` omits `{2, 3}`.

## Main declarations
* `binaryLeftGraph`, `binaryRightGraph`, `binaryGlued`, `areCompatible_binaryCounterexample`,
  `complexity_glue_binaryCounterexample_sdiff_empty`,
  `not_complexity_glue_le_binaryCounterexample`, `exists_binary_gluing_complexity_counterexample`.
* `unrankedFirstGraph`, `unrankedSecondGraph`, `unrankedSeq`, `unrankedAbstraction`,
  `isIdempotentElem_unrankedAbstraction`, `unrankedGlued`, `unrankedCrossEdgeSet`,
  `unrankedClaimBag`, `not_isForestDecomposition_unrankedClaimBag`,
  `not_isSuitableForestDecomposition_unrankedClaimBag`,
  `exists_unranked_gluing_decomposition_counterexample`.

## Source correspondence
`main.tex` (`arXiv:2602.24270v1`): `\label{lem:technical}`,
`\label{claim:suitable-forest-decompostition}`.

## Formalization Notes
Documents two intermediate gluing discrepancies in `\label{lem:technical}` of `arXiv:2602.24270v1`
from edges of `E(G_i)` (`i ≥ 2`) inside `X_i = R_{i-1} ∩ L_i`: `(G - X)[V(G₁) - X₁]` can contain
edges on `X₂ \ X₁` absent from `G₁ - X₁`, and an edge of `E(G_i)` in `X_i \ L₁ ⊆ V_{i-1}` need not
lie in `E(G_{i-1} - X_{i-1})` or in any bag `W_{i-1, x} ⊆ W_x`.
-/

public section
namespace Papers.arxiv_2602_24270
open SimpleGraph

private lemma fin2_eq_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with | ⟨0, _⟩ => exact .inl rfl | ⟨1, _⟩ => exact .inr rfl | ⟨_ + 2, h⟩ => omega
private lemma fin3_eq_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact .inl rfl | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr rfl) | ⟨_ + 3, h⟩ => omega
private lemma fin6_eq_or (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  match i with
  | ⟨0, _⟩ => exact .inl rfl | ⟨1, _⟩ => exact .inr (.inl rfl)
  | ⟨2, _⟩ => exact .inr (.inr (.inl rfl)) | ⟨3, _⟩ => exact .inr (.inr (.inr (.inl rfl)))
  | ⟨4, _⟩ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | ⟨5, _⟩ => exact .inr (.inr (.inr (.inr (.inr rfl)))) | ⟨_ + 6, h⟩ => omega
private lemma fromEdgeSet_singleton_adj {V : Type*} {a b u v : V} (hab : a ≠ b) :
    (SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun ⟨rfl, rfl⟩ ↦ hab) (fun ⟨rfl, rfl⟩ ↦ hab.symm)⟩⟩
private lemma isSuitableForestDecompositionOfWidthLe_zero_of_eq_bot {α : Type*}
    {G : SimpleGraph α} (hG : G = ⊥) :
    IsSuitableForestDecompositionOfWidthLe G ⊥ (fun x ↦ {x}) 0 := by
  subst hG; rw [isSuitableForestDecompositionOfWidthLe_iff, isSuitableForestDecomposition_iff,
    isForestDecomposition_iff]
  refine ⟨⟨⟨isAcyclic_bot, Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, rfl⟩,
    fun _ _ h ↦ h.elim, fun u ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_⟩, bot_le, fun _ ↦ rfl⟩,
    fun x ↦ ⟨Set.finite_singleton x, (Set.ncard_singleton x).le⟩⟩
  have h12 : (⟨x₁, hx₁⟩ : {x : α | u ∈ ({x} : Set α)}) = ⟨x₂, hx₂⟩ :=
    Subtype.ext ((Set.mem_singleton_iff.mp hx₁).symm.trans (Set.mem_singleton_iff.mp hx₂))
  exact h12 ▸ Reachable.refl _
private lemma complexity_eq_zero_of_eq_bot {α : Type*} [Finite α] {G : SimpleGraph α}
    (hG : G = ⊥) : complexity G = 0 :=
  Nat.le_zero.mp <| complexity_le_iff.mpr
    ⟨⊥, fun x ↦ {x}, isSuitableForestDecompositionOfWidthLe_zero_of_eq_bot hG⟩
private lemma not_isForestDecomposition_of_adj_of_ncard_le_one {α β : Type*}
    {G : SimpleGraph α} {F : SimpleGraph β} {W : β → Set α} {u v : α} (hadj : G.Adj u v)
    (hW : ∀ x : β, (W x).Finite ∧ (W x).ncard ≤ 1) : ¬ IsForestDecomposition G F W := fun hFD ↦ by
  obtain ⟨x, hu, hv⟩ := hFD.exists_bag_of_adj hadj
  have hpair := Set.ncard_le_ncard (Set.pair_subset_iff.mpr ⟨hu, hv⟩) (hW x).1
  rw [Set.ncard_pair hadj.ne] at hpair; exact absurd (hpair.trans (hW x).2) (by omega)
private lemma one_le_complexity_of_adj {α : Type*} [Finite α] {G : SimpleGraph α} {u v : α}
    (hadj : G.Adj u v) : 1 ≤ complexity G := by
  by_contra hlt
  obtain ⟨F, W, hFW⟩ := complexity_le_iff.mp (Nat.le_zero.mpr (by omega : complexity G = 0))
  obtain ⟨hsuit, hbags⟩ := isSuitableForestDecompositionOfWidthLe_iff.mp hFW
  exact not_isForestDecomposition_of_adj_of_ncard_le_one hadj hbags hsuit.isForestDecomposition
private lemma represents_evalInterfaceWord_of_of_isBasic {k : ℕ} {U : Type*} [Finite U]
    {𝔾 : SubInterfaceGraph k U} (hB : 𝔾.toInterfaceGraph.IsBasic) :
    𝔾.toInterfaceGraph.Represents
      (evalInterfaceWord (FreeSemigroup.of 𝔾.toInterfaceGraph.abstraction)) := by
  rw [InterfaceGraph.represents_iff, evalInterfaceWord_of, InterfaceGraph.abstraction_val,
    InterfaceGraph.abstractionClass_eq_isoClass_of_isBasic hB]

/-! ### Counterexample 1: Binary Factorization Intermediate Gluing Inequality -/

private lemma fin3_mem_all (u : Fin 3) : u ∈ ({0, 1, 2} : Set (Fin 3)) := by
  rcases fin3_eq_or u with rfl | rfl | rfl <;> simp
/-- Edgeless basic `3`-interface graph on `Fin 3` (`L = {0}`, `R = {1, 2}`). -/
def binaryLeftGraph : SubInterfaceGraph 3 (Fin 3) where
  verts := {0, 1, 2}; graph := ⊥; adj_mem_verts _ _ h := h.elim; label x := x.1
  leftSet := {0}; rightSet := {1, 2}
  leftSet_subset _ _ := fin3_mem_all _; rightSet_subset _ _ := fin3_mem_all _
  injOn_leftSet _ _ _ _ h := h; injOn_rightSet _ _ _ _ h := h
/-- Basic `3`-interface graph on `Fin 3` (`verts = {1, 2}`, edge `{1, 2}`, `R = ∅`). -/
def binaryRightGraph : SubInterfaceGraph 3 (Fin 3) where
  verts := {1, 2}; graph := SimpleGraph.fromEdgeSet {s(1, 2)}
  adj_mem_verts _ _ h := by
    rcases (fromEdgeSet_singleton_adj (by decide : (1 : Fin 3) ≠ 2)).mp h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  label x := x.1; leftSet := {1, 2}; rightSet := ∅
  leftSet_subset := subset_rfl; rightSet_subset := Set.empty_subset _
  injOn_leftSet _ _ _ _ h := h; injOn_rightSet _ _ _ _ h := h
/-- `binaryLeftGraph` is a basic `3`-interface graph. -/
theorem isBasic_binaryLeftGraph : binaryLeftGraph.toInterfaceGraph.IsBasic := by
  rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall]; rintro ⟨u, _⟩
  simp only [Set.mem_union, SubInterfaceGraph.mem_toInterfaceGraph_leftSet,
    SubInterfaceGraph.mem_toInterfaceGraph_rightSet]
  rcases fin3_eq_or u with rfl | rfl | rfl <;> simp [binaryLeftGraph]
/-- `binaryRightGraph` is a basic `3`-interface graph. -/
theorem isBasic_binaryRightGraph : binaryRightGraph.toInterfaceGraph.IsBasic := by
  rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall]
  exact fun ⟨_, hu⟩ ↦ .inl ((SubInterfaceGraph.mem_toInterfaceGraph_leftSet _ _).mpr hu)
/-- Compatibility of `binaryLeftGraph` and `binaryRightGraph` in `Fin 3`. -/
theorem areCompatible_binaryCounterexample : AreCompatible binaryLeftGraph binaryRightGraph := by
  rw [areCompatible_iff]; refine ⟨?_, ?_, fun _ _ _ ↦ rfl⟩ <;>
    { ext u; rcases fin3_eq_or u with rfl | rfl | rfl <;>
        simp [binaryLeftGraph, binaryRightGraph] }
/-- Glued `3`-interface graph `binaryLeftGraph ⊕ binaryRightGraph` on `Fin 3`. -/
noncomputable abbrev binaryGlued : SubInterfaceGraph 3 (Fin 3) :=
  binaryLeftGraph.glue binaryRightGraph areCompatible_binaryCounterexample
/-- `binaryLeftGraph`, `binaryRightGraph`, and `binaryGlued` represent `of A₁`, `of A₂`, and
`of A₁ * of A₂` (a binary Simon factorization of height `2`). -/
theorem glue_binaryCounterexample_represents :
    let A₁ := binaryLeftGraph.toInterfaceGraph.abstraction
    let A₂ := binaryRightGraph.toInterfaceGraph.abstraction
    let w := FreeSemigroup.of A₁ * FreeSemigroup.of A₂
    binaryLeftGraph.toInterfaceGraph.Represents (evalInterfaceWord (FreeSemigroup.of A₁)) ∧
      binaryRightGraph.toInterfaceGraph.Represents (evalInterfaceWord (FreeSemigroup.of A₂)) ∧
      binaryGlued.toInterfaceGraph.Represents (evalInterfaceWord w) ∧
      FreeSemigroup.IsBinaryFactorization w (FreeSemigroup.of A₁) (FreeSemigroup.of A₂) ∧
      w.factorizationHeight = 2 := by
  have h₁ := represents_evalInterfaceWord_of_of_isBasic isBasic_binaryLeftGraph
  have h₂ := represents_evalInterfaceWord_of_of_isBasic isBasic_binaryRightGraph
  refine ⟨h₁, h₂, ?_, FreeSemigroup.isBinaryFactorization_iff.mpr rfl,
    FreeSemigroup.factorizationHeight_of_mul_of _ _⟩
  rw [evalInterfaceWord_mul]
  exact SubInterfaceGraph.glue_represents areCompatible_binaryCounterexample h₁ h₂
/-- Complexity of `G₁ - X₁` for `X₁ = ∅` on `binaryLeftGraph` equals `0`. -/
theorem complexity_binaryLeftGraph_sdiff_empty :
    complexity (binaryLeftGraph.graph.induce (binaryLeftGraph.verts \ ∅)) = 0 :=
  complexity_eq_zero_of_eq_bot (eq_bot_iff_forall_not_adj.mpr fun _ _ h ↦ h)
/-- Complexity of `G₂ - X₂` for `X₂ = R₁ ∩ L₂` on `binaryRightGraph` equals `0`. -/
theorem complexity_binaryRightGraph_sdiff_inter :
    complexity (binaryRightGraph.graph.induce
      (binaryRightGraph.verts \ (binaryLeftGraph.rightSet ∩ binaryRightGraph.leftSet))) = 0 :=
  have : IsEmpty ↑(binaryRightGraph.verts \
      (binaryLeftGraph.rightSet ∩ binaryRightGraph.leftSet)) :=
    ⟨fun ⟨_, hu⟩ ↦ hu.2 ⟨by simpa [binaryLeftGraph, binaryRightGraph] using hu.1, hu.1⟩⟩
  complexity_of_isEmpty _
/-- External neighborhood size `|N_{G - X}(V(G₂) - X₂)|` for `X = ∅` and `X₂ = R₁ ∩ L₂` is `0`. -/
theorem ncard_externalNeighborSet_binaryCounterexample :
    (externalNeighborSet (binaryGlued.graph.induce (binaryGlued.verts \ ∅))
      {z | z.1 ∈ binaryRightGraph.verts \
        (binaryLeftGraph.rightSet ∩ binaryRightGraph.leftSet)}).ncard = 0 := by
  have hset : ({z : ↑(binaryGlued.verts \ ∅) | z.1 ∈ binaryRightGraph.verts \
        (binaryLeftGraph.rightSet ∩ binaryRightGraph.leftSet)} : Set _) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hu ↦
      hu.2 ⟨by simpa [binaryLeftGraph, binaryRightGraph] using hu.1, hu.1⟩
  rw [hset, externalNeighborSet_empty, Set.ncard_empty]
/-- Complexity of `G - X` for `G = binaryGlued` and `X = ∅` equals `1`. -/
theorem complexity_glue_binaryCounterexample_sdiff_empty :
    complexity (binaryGlued.graph.induce (binaryGlued.verts \ ∅)) = 1 := by
  set G := binaryGlued.graph.induce (binaryGlued.verts \ ∅)
  have hmem (u : Fin 3) : u ∈ binaryGlued.verts \ ∅ := by
    rw [SubInterfaceGraph.glue_verts]; exact ⟨.inl (fin3_mem_all u), Set.notMem_empty u⟩
  let v₁ : ↑(binaryGlued.verts \ ∅) := ⟨1, hmem 1⟩
  let v₂ : ↑(binaryGlued.verts \ ∅) := ⟨2, hmem 2⟩
  have hadj₁₂ : G.Adj v₁ v₂ := by
    simp only [G, binaryGlued, induce_adj, SubInterfaceGraph.glue_graph, sup_adj]
    exact .inr ((fromEdgeSet_singleton_adj (by decide : (1 : Fin 3) ≠ 2)).mpr (.inl ⟨rfl, rfl⟩))
  have hbot : G.induce ({v₁} : Set ↑(binaryGlued.verts \ ∅))ᶜ = ⊥ := by
    rw [eq_bot_iff_forall_not_adj]; rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
    have hadj' : binaryGlued.graph.Adj a.1 b.1 := hadj
    rw [SubInterfaceGraph.glue_graph, sup_adj] at hadj'
    exact hadj'.elim id fun hR ↦ ((fromEdgeSet_singleton_adj (by decide : (1 : Fin 3) ≠ 2)).mp
      hR).elim (fun ⟨h1, _⟩ ↦ ha (Set.mem_singleton_iff.mpr (Subtype.ext h1)))
      (fun ⟨_, h1⟩ ↦ hb (Set.mem_singleton_iff.mpr (Subtype.ext h1)))
  have hb := complexity_le_complexity_induce_compl_add G {v₁}
  rw [complexity_eq_zero_of_eq_bot hbot, Set.ncard_singleton] at hb
  exact le_antisymm (by omega) (one_le_complexity_of_adj hadj₁₂)
/-- For `binaryGlued`, `X = ∅ ⊆ L₁`, `X₁ = ∅`, and `X₂ = R₁ ∩ L₂`, `V(G₁) - X₁` and `V(G₂) - X₂`
form a binary near partition of `V(G) - X`, yet
`complexity (G - X) ≤ max_i (complexity (G_i - X_i)) + |N_{G - X}(V(G₂) - X₂)|` fails. -/
theorem not_complexity_glue_le_binaryCounterexample :
    let X : Set (Fin 3) := ∅
    let X₂ := binaryLeftGraph.rightSet ∩ binaryRightGraph.leftSet
    let G := binaryGlued.graph.induce (binaryGlued.verts \ X)
    X ⊆ binaryLeftGraph.leftSet ∧
      IsBinaryNearPartition {z : ↑(binaryGlued.verts \ X) | z.1 ∈ binaryLeftGraph.verts \ X}
        {z : ↑(binaryGlued.verts \ X) | z.1 ∈ binaryRightGraph.verts \ X₂} ∧
      ¬ (complexity G ≤
          max (complexity (binaryLeftGraph.graph.induce (binaryLeftGraph.verts \ X)))
            (complexity (binaryRightGraph.graph.induce (binaryRightGraph.verts \ X₂))) +
          (externalNeighborSet G {z | z.1 ∈ binaryRightGraph.verts \ X₂}).ncard) := by
  refine ⟨Set.empty_subset _, isBinaryNearPartition_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun ⟨_, _⟩ _ hu₂ ↦
      hu₂.2 ⟨by simpa [binaryLeftGraph, binaryRightGraph] using hu₂.1, hu₂.1⟩
  · exact Set.eq_univ_of_forall fun ⟨u, _⟩ ↦ .inl ⟨fin3_mem_all u, Set.notMem_empty u⟩
  · rw [complexity_glue_binaryCounterexample_sdiff_empty, complexity_binaryLeftGraph_sdiff_empty,
      complexity_binaryRightGraph_sdiff_inter, ncard_externalNeighborSet_binaryCounterexample]
    omega
/-- Self-contained existence of two compatible basic `3`-interface graphs on `Fin 3` refuting the
intermediate binary gluing complexity inequality for `X = ∅ ⊆ L₁`. -/
theorem exists_binary_gluing_complexity_counterexample :
    ∃ (𝔾₁ 𝔾₂ : SubInterfaceGraph 3 (Fin 3)) (hcomp : AreCompatible 𝔾₁ 𝔾₂)
      (A₁ A₂ : Abstraction 3) (X : Set (Fin 3)),
      let 𝔾 := 𝔾₁.glue 𝔾₂ hcomp; let X₂ := 𝔾₁.rightSet ∩ 𝔾₂.leftSet
      𝔾₁.toInterfaceGraph.IsBasic ∧ 𝔾₂.toInterfaceGraph.IsBasic ∧
      𝔾.toInterfaceGraph.Represents
        (evalInterfaceWord (FreeSemigroup.of A₁ * FreeSemigroup.of A₂)) ∧ X ⊆ 𝔾₁.leftSet ∧
      complexity (𝔾.graph.induce (𝔾.verts \ X)) >
        max (complexity (𝔾₁.graph.induce (𝔾₁.verts \ X)))
          (complexity (𝔾₂.graph.induce (𝔾₂.verts \ X₂))) +
        (externalNeighborSet (𝔾.graph.induce (𝔾.verts \ X)) {z | z.1 ∈ 𝔾₂.verts \ X₂}).ncard := by
  refine ⟨binaryLeftGraph, binaryRightGraph, areCompatible_binaryCounterexample, _, _, ∅,
    isBasic_binaryLeftGraph, isBasic_binaryRightGraph,
    glue_binaryCounterexample_represents.2.2.1, Set.empty_subset _, ?_⟩
  rw [complexity_glue_binaryCounterexample_sdiff_empty, complexity_binaryLeftGraph_sdiff_empty,
    complexity_binaryRightGraph_sdiff_inter, ncard_externalNeighborSet_binaryCounterexample]
  omega

/-! ### Counterexample 2: Unranked Idempotent Factorization Bag Construction -/

private def parityLabel (u : Fin 6) : Fin 2 := ⟨u.1 % 2, Nat.mod_lt u.1 (by decide)⟩
private def mkAdjPairGraph (a b c d : Fin 6) (hab : a ≠ b)
    (hl : parityLabel a ≠ parityLabel b) (hr : parityLabel c ≠ parityLabel d) :
    SubInterfaceGraph 2 (Fin 6) where
  verts := {a, b, c, d}; graph := SimpleGraph.fromEdgeSet {s(a, b)}
  adj_mem_verts _ _ hadj := by
    rcases (fromEdgeSet_singleton_adj hab).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  label x := parityLabel x.1; leftSet := {a, b}; rightSet := {c, d}
  leftSet_subset _ hu := by rcases hu with rfl | rfl <;> simp
  rightSet_subset _ hu := by rcases hu with rfl | rfl <;> simp
  injOn_leftSet _ hu _ hv h := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | rfl | exact absurd h hl | exact absurd h.symm hl
  injOn_rightSet _ hu _ hv h := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | rfl | exact absurd h hr | exact absurd h.symm hr

/-- Basic `2`-interface graph on `Fin 6` (`verts = {0, 1, 2, 3}`, edge `{0, 1}`, `L = {0, 1}`,
`R = {2, 3}`, parity labels). -/
def unrankedFirstGraph : SubInterfaceGraph 2 (Fin 6) :=
  mkAdjPairGraph 0 1 2 3 (by decide) (by decide) (by decide)
/-- Basic `2`-interface graph on `Fin 6` (`verts = {2, 3, 4, 5}`, edge `{2, 3}`, `L = {2, 3}`,
`R = {4, 5}`, parity labels). -/
def unrankedSecondGraph : SubInterfaceGraph 2 (Fin 6) :=
  mkAdjPairGraph 2 3 4 5 (by decide) (by decide) (by decide)
private def mkConcreteIso (H : SubInterfaceGraph 2 (Fin 6)) (f g : Fin 6 → Fin 6)
    (h : ∀ u : Fin 6,
      (u ∈ unrankedFirstGraph.verts → f u ∈ H.verts ∧ g (f u) = u ∧
        (f u ∈ H.leftSet ↔ u ∈ unrankedFirstGraph.leftSet) ∧
        (f u ∈ H.rightSet ↔ u ∈ unrankedFirstGraph.rightSet)) ∧
      (u ∈ H.verts → g u ∈ unrankedFirstGraph.verts ∧ f (g u) = u) ∧
      (∀ hu : u ∈ unrankedFirstGraph.verts, ∀ hfu : f u ∈ H.verts,
        H.label ⟨f u, hfu⟩ = unrankedFirstGraph.label ⟨u, hu⟩) ∧
      (∀ v : Fin 6, u ∈ unrankedFirstGraph.verts → v ∈ unrankedFirstGraph.verts →
        (H.graph.Adj (f u) (f v) ↔ unrankedFirstGraph.graph.Adj u v))) :
    InterfaceIso unrankedFirstGraph.toInterfaceGraph H.toInterfaceGraph where
  toEquiv := ⟨fun ⟨u, hu⟩ ↦ ⟨f u, (h u).1 hu |>.1⟩, fun ⟨v, hv⟩ ↦ ⟨g v, (h v).2.1 hv |>.1⟩,
    fun ⟨u, hu⟩ ↦ Subtype.ext ((h u).1 hu |>.2.1),
    fun ⟨v, hv⟩ ↦ Subtype.ext ((h v).2.1 hv |>.2)⟩
  map_adj_iff {x y} := by simp [(h x.1).2.2.2 y.1 x.2 y.2]
  map_label x := by simp [(h x.1).2.2.1 x.2]
  mem_leftSet_iff x := by simp [(h x.1).1 x.2 |>.2.2.1]
  mem_rightSet_iff x := by simp [(h x.1).1 x.2 |>.2.2.2]
/-- Two-element sequence `(unrankedFirstGraph, unrankedSecondGraph)` in `Fin 6`. -/
def unrankedSeq (i : Fin 2) : SubInterfaceGraph 2 (Fin 6) :=
  if i = 0 then unrankedFirstGraph else unrankedSecondGraph
@[simp] theorem unrankedSeq_zero : unrankedSeq 0 = unrankedFirstGraph := by simp [unrankedSeq]
@[simp] theorem unrankedSeq_one : unrankedSeq 1 = unrankedSecondGraph := by simp [unrankedSeq]
/-- Shared abstraction `A : Abstraction 2` of the terms of `unrankedSeq`. -/
noncomputable abbrev unrankedAbstraction : Abstraction 2 :=
  (unrankedSeq 0).toInterfaceGraph.abstraction
/-- Both interface graphs in `unrankedSeq` are basic. -/
theorem isBasic_unrankedSeq (i : Fin 2) : (unrankedSeq i).toInterfaceGraph.IsBasic := by
  rcases fin2_eq_or i with rfl | rfl <;>
    { rw [InterfaceGraph.isBasic_iff, Set.eq_univ_iff_forall]; rintro ⟨u, hu⟩
      simp only [unrankedSeq_zero, unrankedSeq_one, Set.mem_union,
        SubInterfaceGraph.mem_toInterfaceGraph_leftSet,
        SubInterfaceGraph.mem_toInterfaceGraph_rightSet] at hu ⊢
      rcases fin6_eq_or u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph] at hu ⊢ }
/-- Binary compatibility of `unrankedSeq 0` and `unrankedSeq 1`. -/
theorem areCompatible_unrankedSeq : AreCompatible (unrankedSeq 0) (unrankedSeq 1) := by
  have himg (G : SubInterfaceGraph 2 (Fin 6)) (S : Set (Fin 6)) (h2S : 2 ∈ S) (h2V : 2 ∈ G.verts)
      (h2L : G.label ⟨2, h2V⟩ = 0) (h3S : 3 ∈ S) (h3V : 3 ∈ G.verts)
      (h3L : G.label ⟨3, h3V⟩ = 1) : G.labelImage S = Set.univ :=
    Set.eq_univ_of_forall fun α ↦ SubInterfaceGraph.mem_labelImage_iff.mpr <|
      (fin2_eq_or α).elim (fun h ↦ h ▸ ⟨2, h2S, h2V, h2L⟩) (fun h ↦ h ▸ ⟨3, h3S, h3V, h3L⟩)
  have h1 := himg unrankedFirstGraph unrankedFirstGraph.rightSet
    (by simp [unrankedFirstGraph, mkAdjPairGraph])
    (by simp [unrankedFirstGraph, mkAdjPairGraph]) (by decide)
    (by simp [unrankedFirstGraph, mkAdjPairGraph])
    (by simp [unrankedFirstGraph, mkAdjPairGraph]) (by decide)
  have h2 := himg unrankedSecondGraph unrankedSecondGraph.leftSet
    (by simp [unrankedSecondGraph, mkAdjPairGraph])
    (by simp [unrankedSecondGraph, mkAdjPairGraph]) (by decide)
    (by simp [unrankedSecondGraph, mkAdjPairGraph])
    (by simp [unrankedSecondGraph, mkAdjPairGraph]) (by decide)
  rw [unrankedSeq_zero, unrankedSeq_one, areCompatible_iff]; dsimp only; rw [h1, h2]
  refine ⟨?_, ?_, fun _ _ _ ↦ rfl⟩ <;>
    { ext u; rcases fin6_eq_or u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph] }
/-- Sequence compatibility of `unrankedSeq`. -/
theorem isCompatibleSeq_unrankedSeq : IsCompatibleSeq unrankedSeq :=
  isCompatibleSeq_two_iff.mpr areCompatible_unrankedSeq
/-- Glued `2`-interface graph `foldGlue unrankedSeq` on `Fin 6`. -/
noncomputable abbrev unrankedGlued : SubInterfaceGraph 2 (Fin 6) :=
  foldGlue unrankedSeq (Nat.le_add_left 1 1) isCompatibleSeq_unrankedSeq
private def unrankedShiftIso :
    InterfaceIso unrankedFirstGraph.toInterfaceGraph unrankedSecondGraph.toInterfaceGraph :=
  mkConcreteIso unrankedSecondGraph
    (fun u ↦ if u = 0 then 2 else if u = 1 then 3 else if u = 2 then 4 else 5)
    (fun v ↦ if v = 2 then 0 else if v = 3 then 1 else if v = 4 then 2 else 3) fun u ↦ by
    rcases fin6_eq_or u with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph],
        by simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph],
        by simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph, parityLabel], fun v ↦ by
          rcases fin6_eq_or v with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph]⟩
/-- Every term of `unrankedSeq` has abstraction `unrankedAbstraction`. -/
theorem abstraction_unrankedSeq (i : Fin 2) :
    (unrankedSeq i).toInterfaceGraph.abstraction = unrankedAbstraction := by
  rcases fin2_eq_or i with rfl | rfl
  · rfl
  · rw [unrankedSeq_one, unrankedAbstraction, unrankedSeq_zero]
    exact unrankedShiftIso.symm.abstraction_eq
private def unrankedTorsoTarget : SubInterfaceGraph 2 (Fin 6) :=
  mkAdjPairGraph 0 1 4 5 (by decide) (by decide) (by decide)
private def unrankedTorsoTargetIso :
    InterfaceIso unrankedFirstGraph.toInterfaceGraph unrankedTorsoTarget.toInterfaceGraph :=
  mkConcreteIso unrankedTorsoTarget
    (fun u ↦ if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 4 else 5)
    (fun v ↦ if v = 0 then 0 else if v = 1 then 1 else if v = 4 then 2 else 3) fun u ↦ by
    rcases fin6_eq_or u with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp [unrankedFirstGraph, unrankedTorsoTarget, mkAdjPairGraph],
        by simp [unrankedFirstGraph, unrankedTorsoTarget, mkAdjPairGraph],
        by simp [unrankedFirstGraph, unrankedTorsoTarget, mkAdjPairGraph, parityLabel], fun v ↦ by
          rcases fin6_eq_or v with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [unrankedFirstGraph, unrankedTorsoTarget, mkAdjPairGraph]⟩
private lemma glued_torsoBasic_eq :
    ((unrankedSeq 0).glue (unrankedSeq 1) areCompatible_unrankedSeq).torsoBasic =
      unrankedTorsoTarget := by
  apply SubInterfaceGraph.ext_of_eq
  · ext u; rw [SubInterfaceGraph.torsoBasic_verts, SubInterfaceGraph.glue_leftSet,
      SubInterfaceGraph.glue_rightSet, unrankedSeq_zero, unrankedSeq_one]
    rcases fin6_eq_or u with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [unrankedFirstGraph, unrankedSecondGraph, unrankedTorsoTarget, mkAdjPairGraph]
  · ext u v; rw [SubInterfaceGraph.torsoBasic_graph, SubInterfaceGraph.glue_graph,
      SubInterfaceGraph.glue_leftSet, SubInterfaceGraph.glue_rightSet, unrankedSeq_zero,
      unrankedSeq_one]; dsimp only [unrankedTorsoTarget, mkAdjPairGraph]
    rw [fromEdgeSet_singleton_adj (by decide : (0 : Fin 6) ≠ 1)]
    refine ⟨fun hadj ↦ ?_, fun h ↦ adj_ambientTorsoGraph_of_adj
      (.inl ((fromEdgeSet_singleton_adj (by decide : (0 : Fin 6) ≠ 1)).mpr h))
      (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [unrankedFirstGraph, mkAdjPairGraph])
      (by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [unrankedFirstGraph, mkAdjPairGraph])⟩
    obtain ⟨hne, huX, hvX, p, _⟩ := ambientTorsoGraph_adj_iff_exists_walk.mp hadj
    have mem01 {z w : Fin 6} (hz : z ∈ unrankedFirstGraph.leftSet ∪ unrankedSecondGraph.rightSet)
        (hzw : (unrankedFirstGraph.graph ⊔ unrankedSecondGraph.graph).Adj z w) :
        z = 0 ∨ z = 1 := by
      simp only [sup_adj, unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph,
        fromEdgeSet_singleton_adj (by decide : (0 : Fin 6) ≠ 1),
        fromEdgeSet_singleton_adj (by decide : (2 : Fin 6) ≠ 3)] at hzw
      rcases fin6_eq_or z with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph]
    have hu01 : u = 0 ∨ u = 1 := by
      cases p with | nil => exact absurd rfl hne | cons h _ => exact mem01 huX h
    have hv01 : v = 0 ∨ v = 1 := by
      cases p.reverse with | nil => exact absurd rfl hne | cons h _ => exact mem01 hvX h
    rcases hu01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;>
      first | exact absurd rfl hne | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
  · intro u h₁ h₂
    have hL := @SubInterfaceGraph.glue_label_left 2 _ _ _ areCompatible_unrankedSeq
    have hR := @SubInterfaceGraph.glue_label_right 2 _ _ _ areCompatible_unrankedSeq
    have huG : u ∈ ((unrankedSeq 0).glue (unrankedSeq 1) areCompatible_unrankedSeq).verts := by
      rw [SubInterfaceGraph.glue_verts, unrankedSeq_zero, unrankedSeq_one]
      rcases (by simpa [unrankedTorsoTarget, mkAdjPairGraph] using h₂ :
        u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5) with rfl | rfl | rfl | rfl <;>
        simp [unrankedFirstGraph, unrankedSecondGraph, mkAdjPairGraph]
    rw [SubInterfaceGraph.torsoBasic_label _ u h₁ huG]
    rcases (by simpa [unrankedTorsoTarget, mkAdjPairGraph] using h₂ :
      u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5) with rfl | rfl | rfl | rfl
    · exact hL (by simp [unrankedFirstGraph, mkAdjPairGraph]) huG
    · exact hL (by simp [unrankedFirstGraph, mkAdjPairGraph]) huG
    · exact hR (by simp [unrankedSecondGraph, mkAdjPairGraph]) huG
    · exact hR (by simp [unrankedSecondGraph, mkAdjPairGraph]) huG
  · rw [SubInterfaceGraph.torsoBasic_leftSet, SubInterfaceGraph.glue_leftSet, unrankedSeq_zero]
    rfl
  · rw [SubInterfaceGraph.torsoBasic_rightSet, SubInterfaceGraph.glue_rightSet, unrankedSeq_one]
    rfl
/-- `unrankedAbstraction` is idempotent (`A * A = A`) in `Semigroup (Abstraction 2)`. -/
theorem isIdempotentElem_unrankedAbstraction : IsIdempotentElem unrankedAbstraction := by
  change unrankedAbstraction * unrankedAbstraction = unrankedAbstraction; apply Abstraction.ext
  have hval₀ : unrankedAbstraction.val = (unrankedSeq 0).toInterfaceGraph.isoClass := by
    rw [unrankedAbstraction, InterfaceGraph.abstraction_val,
      InterfaceGraph.abstractionClass_eq_isoClass_of_isBasic (isBasic_unrankedSeq 0)]
  have hval₁ : unrankedAbstraction.val = (unrankedSeq 1).toInterfaceGraph.isoClass := by
    rw [← abstraction_unrankedSeq 1, InterfaceGraph.abstraction_val,
      InterfaceGraph.abstractionClass_eq_isoClass_of_isBasic (isBasic_unrankedSeq 1)]
  have htorso : ((unrankedSeq 0).glue (unrankedSeq 1)
      areCompatible_unrankedSeq).torsoBasic.toInterfaceGraph.isoClass =
      unrankedTorsoTarget.toInterfaceGraph.isoClass :=
    congrArg (fun H : SubInterfaceGraph 2 (Fin 6) ↦ H.toInterfaceGraph.isoClass)
      glued_torsoBasic_eq
  rw [Abstraction.mul_val, congrArg₂ (· * ·) hval₀ hval₁,
    InterfaceClass.mul_eq_of_compatible areCompatible_unrankedSeq,
    InterfaceClass.abstraction_isoClass, ← SubInterfaceGraph.torsoBasic_toInterfaceGraph_isoClass,
    htorso, hval₀, show (unrankedSeq 0).toInterfaceGraph.isoClass =
      unrankedFirstGraph.toInterfaceGraph.isoClass by rw [unrankedSeq_zero]]
  exact InterfaceGraph.isoClass_eq_iff.mpr ⟨unrankedTorsoTargetIso.symm⟩
/-- Each term of `unrankedSeq` represents `evalInterfaceWord (FreeSemigroup.of A)`, and
`unrankedGlued` represents `evalInterfaceWord (of A * of A)` (unranked of Simon height `2`). -/
theorem unrankedGlued_represents :
    let A := unrankedAbstraction
    let w := FreeSemigroup.of A * FreeSemigroup.of A
    let F := FreeSemigroup.of (FreeSemigroup.of A) * FreeSemigroup.of (FreeSemigroup.of A)
    (∀ i : Fin 2, (unrankedSeq i).toInterfaceGraph.Represents
        (evalInterfaceWord (FreeSemigroup.of A))) ∧
      unrankedGlued.toInterfaceGraph.Represents (evalInterfaceWord w) ∧
      FreeSemigroup.IsUnrankedFactorization w F ∧ w.factorizationHeight = 2 := by
  have hseq (i : Fin 2) : (unrankedSeq i).toInterfaceGraph.Represents
      (evalInterfaceWord (FreeSemigroup.of unrankedAbstraction)) :=
    abstraction_unrankedSeq i ▸ represents_evalInterfaceWord_of_of_isBasic (isBasic_unrankedSeq i)
  refine ⟨hseq, ?_, ?_, FreeSemigroup.factorizationHeight_of_mul_of _ _⟩
  · rw [unrankedGlued, foldGlue_two unrankedSeq isCompatibleSeq_unrankedSeq,
      evalInterfaceWord_mul]
    exact SubInterfaceGraph.glue_represents areCompatible_unrankedSeq (hseq 0) (hseq 1)
  · rw [FreeSemigroup.isUnrankedFactorization_iff]
    refine ⟨by simp, by simp, unrankedAbstraction, isIdempotentElem_unrankedAbstraction, ?_⟩
    intro u hu; simp only [FreeSemigroup.head_mul, FreeSemigroup.tail_mul, FreeSemigroup.of_head,
      FreeSemigroup.of_tail, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp
/-- Both `G₀ - X₀` (`X₀ = L₀`) and `G₁ - X₁` (`X₁ = R₀ ∩ L₁`) in `unrankedSeq` equal `⊥`, so
`(⊥, x ↦ {x})` is a minimum-width (`width = 0`) suitable forest decomposition of each. -/
theorem isSuitableForestDecompositionOfWidthLe_unranked_factors :
    let G₀ := (unrankedSeq 0).graph.induce ((unrankedSeq 0).verts \ (unrankedSeq 0).leftSet)
    let G₁ := (unrankedSeq 1).graph.induce
      ((unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet))
    G₀ = ⊥ ∧ G₁ = ⊥ ∧ IsSuitableForestDecompositionOfWidthLe G₀ ⊥ (fun x ↦ {x}) 0 ∧
      IsSuitableForestDecompositionOfWidthLe G₁ ⊥ (fun x ↦ {x}) 0 ∧
      complexity G₀ = 0 ∧ complexity G₁ = 0 := by
  have hbot_of {a b : Fin 6} (hab : a ≠ b) {S X : Set (Fin 6)} (ha : a ∈ X) :
      (SimpleGraph.fromEdgeSet {s(a, b)}).induce (S \ X) = ⊥ := by
    rw [eq_bot_iff_forall_not_adj]; rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    rcases (fromEdgeSet_singleton_adj hab).mp hadj with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu.2 ha
    · exact hv.2 ha
  have hG₀ : (unrankedSeq 0).graph.induce ((unrankedSeq 0).verts \ (unrankedSeq 0).leftSet) = ⊥ :=
    hbot_of (by decide) (by simp [unrankedFirstGraph, mkAdjPairGraph])
  have hG₁ : (unrankedSeq 1).graph.induce
      ((unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet)) = ⊥ :=
    hbot_of (by decide) ⟨by simp [unrankedFirstGraph, mkAdjPairGraph],
      by simp [unrankedSecondGraph, mkAdjPairGraph]⟩
  exact ⟨hG₀, hG₁, isSuitableForestDecompositionOfWidthLe_zero_of_eq_bot hG₀,
    isSuitableForestDecompositionOfWidthLe_zero_of_eq_bot hG₁,
    complexity_eq_zero_of_eq_bot hG₀, complexity_eq_zero_of_eq_bot hG₁⟩
/-- Set of `V₀`--`V₁` cross-edges in `unrankedGlued - L₀`. -/
noncomputable abbrev unrankedCrossEdgeSet :
    Set (Sym2 ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet)) :=
  {e | e ∈ (unrankedGlued.graph.induce (unrankedGlued.verts \ (unrankedSeq 0).leftSet)).edgeSet ∧
    ∃ u v, e = s(u, v) ∧ u.1 ∈ (unrankedSeq 0).verts \ (unrankedSeq 0).leftSet ∧
      v.1 ∈ (unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet)}
/-- There are no `V₀`--`V₁` cross-edges in `unrankedGlued - L₀`, so `∅` is the unique
forest-forming subset `M₀ ⊆ unrankedCrossEdgeSet`. -/
theorem unrankedCrossEdgeSet_eq_empty :
    unrankedCrossEdgeSet = ∅ ∧
      ∀ M₀ : Set (Sym2 ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet)),
        (M₀ ⊆ unrankedCrossEdgeSet ∧ (SimpleGraph.fromEdgeSet M₀).IsAcyclic) ↔ M₀ = ∅ := by
  have hempty : unrankedCrossEdgeSet = ∅ := by
    ext e; simp only [unrankedCrossEdgeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨he, ⟨u, _⟩, ⟨v, _⟩, rfl, _, hv⟩
    have hadj : unrankedGlued.graph.Adj u v := he
    rw [unrankedGlued, foldGlue_graph_adj, Fin.exists_fin_two] at hadj
    rcases hadj with h0 | h1
    · rcases (fromEdgeSet_singleton_adj (by decide : (0 : Fin 6) ≠ 1)).mp h0 with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hv.1 (by simp [unrankedSecondGraph, mkAdjPairGraph])
    · rcases (fromEdgeSet_singleton_adj (by decide : (2 : Fin 6) ≠ 3)).mp h1 with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact hv.2 ⟨by simp [unrankedFirstGraph, mkAdjPairGraph],
          by simp [unrankedSecondGraph, mkAdjPairGraph]⟩
  refine ⟨hempty, fun M₀ ↦ ⟨fun h ↦ Set.eq_empty_of_subset h.1 hempty, fun h ↦ ?_⟩⟩
  subst h; exact ⟨Set.empty_subset _, by rw [fromEdgeSet_empty]; exact isAcyclic_bot⟩
private lemma mem_unranked_V₁_of_not_mem_V₀ (x : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet))
    (hx₀ : x.1 ∉ (unrankedSeq 0).verts \ (unrankedSeq 0).leftSet) :
    x.1 ∈ (unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet) := by
  rcases x with ⟨u, hu_verts, hx_not_L₀⟩
  rw [unrankedGlued, foldGlue_verts, Set.mem_iUnion, Fin.exists_fin_two] at hu_verts
  exact hu_verts.elim (fun h0 ↦ absurd ⟨h0, hx_not_L₀⟩ hx₀) fun h1 ↦
    ⟨h1, fun hinter ↦ hx₀ ⟨(unrankedSeq 0).rightSet_subset hinter.1, hx_not_L₀⟩⟩
/-- `V₀ = V(G₀) \ L₀` and `V₁ = V(G₁) \ (R₀ ∩ L₁)` form a binary near partition of
`V(unrankedGlued) \ L₀`. -/
theorem isBinaryNearPartition_unranked_parts :
    let V₀ := (unrankedSeq 0).verts \ (unrankedSeq 0).leftSet
    let V₁ := (unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet)
    IsBinaryNearPartition {z : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet) | z.1 ∈ V₀}
      {z : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet) | z.1 ∈ V₁} := by
  rw [isBinaryNearPartition_iff]
  refine ⟨Set.disjoint_left.mpr fun z hz₀ hz₁ ↦ hz₁.2 ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · exact areCompatible_unrankedSeq.verts_inter_eq_right_inter_left ▸ ⟨hz₀.1, hz₁.1⟩
  · by_cases hx₀ : x.1 ∈ (unrankedSeq 0).verts \ (unrankedSeq 0).leftSet
    · exact .inl hx₀
    · exact .inr (mem_unranked_V₁_of_not_mem_V₀ x hx₀)
/-- Bag assignment `W_x` on `V(unrankedGlued) \ L₀` given by the literal component-union formula
for `n = 2`, starting from `(F₀ = ⊥, z ↦ {z})`, `(F₁ = ⊥, z ↦ {z})`, and `M₀ = ∅`. -/
noncomputable def unrankedClaimBag (x : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet)) :
    Set ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet) := by
  classical
  let V₀ := (unrankedSeq 0).verts \ (unrankedSeq 0).leftSet
  let V₁ := (unrankedSeq 1).verts \ ((unrankedSeq 0).rightSet ∩ (unrankedSeq 1).leftSet)
  let R := {y : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet) |
    (⊥ ⊔ SimpleGraph.fromEdgeSet ∅ : SimpleGraph _).Reachable x y ∧
      y.1 ∈ (unrankedSeq 0).rightSet}
  exact if hx₀ : x.1 ∈ V₀ then {y | ∃ hy : y.1 ∈ V₀, ⟨y.1, hy⟩ ∈ ({⟨x.1, hx₀⟩} : Set V₀)} ∪ R
  else {y | ∃ hy : y.1 ∈ V₁,
    ⟨y.1, hy⟩ ∈ ({⟨x.1, mem_unranked_V₁_of_not_mem_V₀ x hx₀⟩} : Set V₁)} ∪ R
/-- Every bag `unrankedClaimBag x` evaluates to the singleton `{x}`. -/
@[simp] theorem unrankedClaimBag_eq_singleton
    (x : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet)) : unrankedClaimBag x = {x} := by
  classical
  have hbot (y) : ((⊥ ⊔ SimpleGraph.fromEdgeSet ∅ : SimpleGraph _).Reachable x y) ↔ x = y := by
    rw [fromEdgeSet_empty, sup_bot_eq]; refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ .refl _⟩
    cases p with | nil => rfl | cons hadj _ => exact hadj.elim
  ext y; dsimp only [unrankedClaimBag]; split_ifs with hx₀
  · simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq, hbot]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hyx⟩ ↦ Subtype.ext hyx) (fun ⟨hxy, _⟩ ↦ hxy.symm),
      fun h ↦ .inl ⟨h ▸ hx₀, congrArg Subtype.val h⟩⟩
  · have hx₁ := mem_unranked_V₁_of_not_mem_V₀ x hx₀
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq, hbot]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hyx⟩ ↦ Subtype.ext hyx) (fun ⟨hxy, _⟩ ↦ hxy.symm),
      fun h ↦ .inl ⟨h ▸ hx₁, congrArg Subtype.val h⟩⟩
/-- Vertices `2` and `3` belong to `V(unrankedGlued) \ L₀` and are adjacent in
`unrankedGlued - L₀`, yet no bag `unrankedClaimBag x` contains both `2` and `3`. -/
theorem adj_two_three_and_no_bag_covers_unranked :
    let G := unrankedGlued.graph.induce (unrankedGlued.verts \ (unrankedSeq 0).leftSet)
    ∃ u₂ u₃ : ↑(unrankedGlued.verts \ (unrankedSeq 0).leftSet), u₂.1 = 2 ∧ u₃.1 = 3 ∧
      G.Adj u₂ u₃ ∧ ∀ x, ¬ (u₂ ∈ unrankedClaimBag x ∧ u₃ ∈ unrankedClaimBag x) := by
  have hmem (u : Fin 6) (hu2 : u ∈ unrankedSecondGraph.verts)
      (hu0 : u ∉ unrankedFirstGraph.leftSet) :
      u ∈ unrankedGlued.verts \ (unrankedSeq 0).leftSet := by
    rw [unrankedGlued, foldGlue_verts, unrankedSeq_zero]; exact ⟨Set.mem_iUnion.mpr ⟨1, hu2⟩, hu0⟩
  refine ⟨⟨2, hmem 2 (by simp [unrankedSecondGraph, mkAdjPairGraph])
      (by simp [unrankedFirstGraph, mkAdjPairGraph])⟩,
    ⟨3, hmem 3 (by simp [unrankedSecondGraph, mkAdjPairGraph])
      (by simp [unrankedFirstGraph, mkAdjPairGraph])⟩, rfl, rfl, ?_, fun x ⟨hu₂, hu₃⟩ ↦ ?_⟩
  · change unrankedGlued.graph.Adj 2 3; rw [unrankedGlued, foldGlue_graph_adj]
    exact ⟨1, (fromEdgeSet_singleton_adj (by decide : (2 : Fin 6) ≠ 3)).mpr (.inl ⟨rfl, rfl⟩)⟩
  · rw [unrankedClaimBag_eq_singleton, Set.mem_singleton_iff] at hu₂ hu₃
    have h23 : (2 : Fin 6) = 3 := congrArg Subtype.val (hu₂.trans hu₃.symm)
    exact absurd h23 (by decide)
/-- The pair `(F = ⊥, unrankedClaimBag)` is not a forest decomposition of `unrankedGlued - L₀`. -/
theorem not_isForestDecomposition_unrankedClaimBag :
    ¬ IsForestDecomposition
      (unrankedGlued.graph.induce (unrankedGlued.verts \ (unrankedSeq 0).leftSet))
      ⊥ unrankedClaimBag := by
  obtain ⟨u₂, u₃, -, -, hadj, _⟩ := adj_two_three_and_no_bag_covers_unranked
  refine not_isForestDecomposition_of_adj_of_ncard_le_one hadj fun x ↦ ?_
  rw [unrankedClaimBag_eq_singleton]; exact ⟨Set.finite_singleton x, (Set.ncard_singleton x).le⟩
/-- `(F = ⊥, unrankedClaimBag)` is not a suitable forest decomposition of `unrankedGlued - L₀`. -/
theorem not_isSuitableForestDecomposition_unrankedClaimBag :
    ¬ IsSuitableForestDecomposition
      (unrankedGlued.graph.induce (unrankedGlued.verts \ (unrankedSeq 0).leftSet))
      ⊥ unrankedClaimBag :=
  fun h ↦ not_isForestDecomposition_unrankedClaimBag h.isForestDecomposition
/-- Self-contained summary of the unranked idempotent factorization counterexample on `Fin 6`. -/
theorem exists_unranked_gluing_decomposition_counterexample :
    ∃ (𝔾 : Fin 2 → SubInterfaceGraph 2 (Fin 6)) (hcomp : IsCompatibleSeq 𝔾) (A : Abstraction 2),
      let 𝔾' := foldGlue 𝔾 (Nat.le_add_left 1 1) hcomp
      let G := 𝔾'.graph.induce (𝔾'.verts \ (𝔾 0).leftSet)
      let G₀ := (𝔾 0).graph.induce ((𝔾 0).verts \ (𝔾 0).leftSet)
      let G₁ := (𝔾 1).graph.induce ((𝔾 1).verts \ ((𝔾 0).rightSet ∩ (𝔾 1).leftSet))
      IsIdempotentElem A ∧
      (∀ i : Fin 2, (𝔾 i).toInterfaceGraph.IsBasic ∧ (𝔾 i).toInterfaceGraph.abstraction = A ∧
        (𝔾 i).toInterfaceGraph.Represents (evalInterfaceWord (FreeSemigroup.of A))) ∧
      IsSuitableForestDecompositionOfWidthLe G₀ ⊥ (fun x ↦ {x}) 0 ∧
      IsSuitableForestDecompositionOfWidthLe G₁ ⊥ (fun x ↦ {x}) 0 ∧
      ¬ IsForestDecomposition G ⊥ (fun x ↦ {x}) ∧
      ¬ IsSuitableForestDecomposition G ⊥ (fun x ↦ {x}) := by
  have hfac := isSuitableForestDecompositionOfWidthLe_unranked_factors
  have hNF : ¬ IsForestDecomposition
      (unrankedGlued.graph.induce (unrankedGlued.verts \ (unrankedSeq 0).leftSet))
      ⊥ (fun x ↦ {x}) :=
    (funext unrankedClaimBag_eq_singleton) ▸ not_isForestDecomposition_unrankedClaimBag
  exact ⟨unrankedSeq, isCompatibleSeq_unrankedSeq, unrankedAbstraction,
    isIdempotentElem_unrankedAbstraction,
    fun i ↦ ⟨isBasic_unrankedSeq i, abstraction_unrankedSeq i, unrankedGlued_represents.1 i⟩,
    hfac.2.2.1, hfac.2.2.2.1, hNF, fun h ↦ hNF h.isForestDecomposition⟩

end Papers.arxiv_2602_24270
