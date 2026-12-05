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

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

/-!
# Forest Decompositions, Graph Complexity, and Nice Path Decompositions

Formalizes forest decompositions, suitable forest decompositions, graph complexity `cmp(G)`,
near-partition and vertex-deletion complexity bounds, nice path decompositions, and
interval-supergraph bag colorings from `arXiv:2602.24270v1` under standard Lean axioms.

## Main declarations
* `IsForestDecomposition`, `IsForestDecompositionOfWidthLe`, `IsSuitableForestDecomposition`,
  `IsSuitableForestDecompositionOfWidthLe`, `exists_isAcyclic_le_and_reachable`, `complexity`,
  `IsSuitableForestDecomposition.reachable_iff`, `IsSuitableForestDecomposition.connected`,
  `IsSuitableForestDecompositionOfWidthLe.isTreeDecompositionOfWidthLe`.
* `IsNearPartition`, `IsBinaryNearPartition`, `externalNeighborSet`,
  `complexity_le_max_add_ncard_externalNeighborSet`, `complexity_le_complexity_induce_compl_add`,
  `IsNicePathDecomposition`, `subset_or_subset_of_isNicePathDecomposition`,
  `exists_isNicePathDecomposition_of_hasPathwidthLe`, `bagCliqueSupergraph`,
  `isIntervalGraph_bagCliqueSupergraph`, `cliqueNum_bagCliqueSupergraph_le`,
  `exists_injOn_bag_coloring_of_isPathDecomposition`.

## Source correspondence
`main.tex` (`arXiv:2602.24270v1`): `\label{sec:prelim}`, and `\label{thm:main_intro}` preamble.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2602_24270
open SimpleGraph Function PaperLib.Combinatorics.IntervalGraph
variable {V V' I ι : Type*}

/-- `(F, W)` is a *forest decomposition* of `G` (acyclic `F`, bag cover, fiber connectivity). -/
def IsForestDecomposition (G : SimpleGraph V) (F : SimpleGraph I) (W : I → Set V) : Prop :=
  F.IsAcyclic ∧ (⋃ x, W x) = Set.univ ∧ (∀ ⦃u v : V⦄, G.Adj u v → ∃ x : I, u ∈ W x ∧ v ∈ W x) ∧
    (∀ u : V, (F.induce {x : I | u ∈ W x}).Preconnected)
/-- Definitional expansion of `IsForestDecomposition`. -/
theorem isForestDecomposition_def (G : SimpleGraph V) (F : SimpleGraph I) (W : I → Set V) :
    IsForestDecomposition G F W = (F.IsAcyclic ∧ (⋃ x, W x) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ x : I, u ∈ W x ∧ v ∈ W x) ∧
      (∀ u : V, (F.induce {x : I | u ∈ W x}).Preconnected)) := by rfl
/-- Characterization of `IsForestDecomposition`. -/
@[simp, grind =] theorem isForestDecomposition_iff {G : SimpleGraph V} {F : SimpleGraph I}
    {W : I → Set V} : IsForestDecomposition G F W ↔ F.IsAcyclic ∧ (⋃ x, W x) = Set.univ ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∃ x : I, u ∈ W x ∧ v ∈ W x) ∧
      (∀ u : V, (F.induce {x : I | u ∈ W x}).Preconnected) := by rfl
section ForestAPI
variable {G : SimpleGraph V} {F : SimpleGraph I} {W : I → Set V} {w w₁ w₂ : ℕ}
/-- The indexing graph `F` of a forest decomposition is acyclic. -/
theorem IsForestDecomposition.isAcyclic (h : IsForestDecomposition G F W) : F.IsAcyclic := h.1
/-- The bags of a forest decomposition cover `Set.univ`. -/
theorem IsForestDecomposition.iUnion_eq_univ (h : IsForestDecomposition G F W) :
    (⋃ x, W x) = Set.univ := h.2.1
/-- Every vertex `u : V` belongs to at least one bag of a forest decomposition. -/
theorem IsForestDecomposition.exists_mem_of_vertex (h : IsForestDecomposition G F W) (u : V) :
    ∃ x : I, u ∈ W x := Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ u)
/-- Every edge of `G` has both endpoints in a common bag of a forest decomposition. -/
theorem IsForestDecomposition.exists_bag_of_adj (h : IsForestDecomposition G F W) {u v : V}
    (hadj : G.Adj u v) : ∃ x : I, u ∈ W x ∧ v ∈ W x := h.2.2.1 hadj
/-- Every vertex fiber `{x : I | u ∈ W x}` induces a preconnected subgraph of `F`. -/
theorem IsForestDecomposition.preconnected_fiber (h : IsForestDecomposition G F W) (u : V) :
    (F.induce {x : I | u ∈ W x}).Preconnected := h.2.2.2 u
/-- When `F` is connected, any forest decomposition `(F, W)` of `G` is a tree decomposition. -/
theorem IsForestDecomposition.isTreeDecomposition (h : IsForestDecomposition G F W)
    (hconn : F.Connected) : G.IsTreeDecomposition F W :=
  isTreeDecomposition_iff.mpr ⟨⟨hconn, h.isAcyclic⟩, h.iUnion_eq_univ,
    fun _ _ hadj ↦ h.exists_bag_of_adj hadj, h.preconnected_fiber⟩
/-- `(F, W)` is a forest decomposition of `G` *of width `≤ w`* (`(W x).ncard ≤ w + 1`). -/
def IsForestDecompositionOfWidthLe (G : SimpleGraph V) (F : SimpleGraph I) (W : I → Set V)
    (w : ℕ) : Prop := IsForestDecomposition G F W ∧ ∀ x : I, (W x).Finite ∧ (W x).ncard ≤ w + 1
/-- Definitional expansion of `IsForestDecompositionOfWidthLe`. -/
theorem isForestDecompositionOfWidthLe_def (G : SimpleGraph V) (F : SimpleGraph I) (W : I → Set V)
    (w : ℕ) : IsForestDecompositionOfWidthLe G F W w =
      (IsForestDecomposition G F W ∧ ∀ x : I, (W x).Finite ∧ (W x).ncard ≤ w + 1) := by rfl
/-- Characterization of `IsForestDecompositionOfWidthLe`. -/
@[simp, grind =] theorem isForestDecompositionOfWidthLe_iff :
    IsForestDecompositionOfWidthLe G F W w ↔
      IsForestDecomposition G F W ∧ ∀ x : I, (W x).Finite ∧ (W x).ncard ≤ w + 1 := by rfl
/-- Underlying forest decomposition of `IsForestDecompositionOfWidthLe`. -/
theorem IsForestDecompositionOfWidthLe.isForestDecomposition
    (h : IsForestDecompositionOfWidthLe G F W w) : IsForestDecomposition G F W := h.1
/-- Width monotonicity of `IsForestDecompositionOfWidthLe`. -/
theorem IsForestDecompositionOfWidthLe.mono (h : IsForestDecompositionOfWidthLe G F W w₁)
    (hw : w₁ ≤ w₂) : IsForestDecompositionOfWidthLe G F W w₂ :=
  ⟨h.1, fun x ↦ ⟨(h.2 x).1, (h.2 x).2.trans (by omega)⟩⟩
/-- When `F` is connected, `IsForestDecompositionOfWidthLe` promotes to tree decomposition. -/
theorem IsForestDecompositionOfWidthLe.isTreeDecompositionOfWidthLe
    (h : IsForestDecompositionOfWidthLe G F W w) (hconn : F.Connected) :
    G.IsTreeDecompositionOfWidthLe F W w :=
  isTreeDecompositionOfWidthLe_iff.mpr ⟨h.1.isTreeDecomposition hconn, h.2⟩
end ForestAPI
/-- A forest decomposition `(F, W)` of `G` on `V` is *suitable* if `F ≤ G` and `∀ u, u ∈ W u`. -/
def IsSuitableForestDecomposition (G F : SimpleGraph V) (W : V → Set V) : Prop :=
  IsForestDecomposition G F W ∧ F ≤ G ∧ ∀ u : V, u ∈ W u
/-- Definitional expansion of `IsSuitableForestDecomposition`. -/
theorem isSuitableForestDecomposition_def (G F : SimpleGraph V) (W : V → Set V) :
    IsSuitableForestDecomposition G F W =
      (IsForestDecomposition G F W ∧ F ≤ G ∧ ∀ u : V, u ∈ W u) := by rfl
/-- Characterization of `IsSuitableForestDecomposition`. -/
@[simp, grind =] theorem isSuitableForestDecomposition_iff {G F : SimpleGraph V} {W : V → Set V} :
    IsSuitableForestDecomposition G F W ↔
      IsForestDecomposition G F W ∧ F ≤ G ∧ ∀ u : V, u ∈ W u := by rfl
section SuitableAPI
variable {G F : SimpleGraph V} {G' : SimpleGraph V'} {W : V → Set V} {w w₁ w₂ : ℕ}
/-- Underlying forest decomposition of `IsSuitableForestDecomposition`. -/
theorem IsSuitableForestDecomposition.isForestDecomposition
    (h : IsSuitableForestDecomposition G F W) : IsForestDecomposition G F W := h.1
/-- The indexing forest `F` of a suitable forest decomposition is a spanning subgraph of `G`. -/
theorem IsSuitableForestDecomposition.le (h : IsSuitableForestDecomposition G F W) :
    F ≤ G := h.2.1
/-- Every vertex belongs to its own bag in a suitable forest decomposition. -/
theorem IsSuitableForestDecomposition.mem_self (h : IsSuitableForestDecomposition G F W) (u : V) :
    u ∈ W u := h.2.2 u
/-- Transport of a suitable forest decomposition along a graph isomorphism `e : G ≃g G'`. -/
theorem IsSuitableForestDecomposition.map_iso (h : IsSuitableForestDecomposition G F W)
    (e : G ≃g G') :
    IsSuitableForestDecomposition G' (F.comap e.symm) (fun x ↦ e '' W (e.symm x)) := by
  let eF : F.comap e.symm ≃g F := { toEquiv := e.symm.toEquiv, map_rel_iff' := Iff.rfl }
  have hself (x : V') : x ∈ e '' W (e.symm x) :=
    ⟨e.symm x, h.mem_self (e.symm x), e.apply_symm_apply x⟩
  refine ⟨⟨eF.isAcyclic_iff.mpr h.1.isAcyclic,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hself x⟩, fun u v hadj ↦ ?_, ?_⟩,
    fun _ _ hadj ↦ e.symm.map_adj_iff.mp (h.le hadj), hself⟩
  · obtain ⟨z, hu, hv⟩ := h.1.exists_bag_of_adj (e.symm.map_adj_iff.mpr hadj)
    refine ⟨e z, ?_, ?_⟩ <;> dsimp only <;> rw [e.symm_apply_apply]
    exacts [⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩]
  · intro u ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    have hm {x : V'} (hx : u ∈ e '' W (e.symm x)) : e.symm u ∈ W (e.symm x) := by
      rcases hx with ⟨_, hw, rfl⟩; rwa [e.symm_apply_apply]
    obtain ⟨p⟩ := h.1.preconnected_fiber (e.symm u) ⟨e.symm x₁, hm hx₁⟩ ⟨e.symm x₂, hm hx₂⟩
    let φ : F.induce {z : V | e.symm u ∈ W z} →g
        (F.comap e.symm).induce {z' : V' | u ∈ e '' W (e.symm z')} :=
      ⟨fun z ↦ ⟨e z.1, by simpa using ⟨e.symm u, z.2, e.apply_symm_apply u⟩⟩,
        fun hadj ↦ by change F.Adj (e.symm (e _)) (e.symm (e _)); simpa using hadj⟩
    exact ⟨(p.map φ).copy (Subtype.ext (e.apply_symm_apply x₁))
      (Subtype.ext (e.apply_symm_apply x₂))⟩
/-- `(F, W)` is a *suitable forest decomposition of width `≤ w`* (`(W x).ncard ≤ w + 1`). -/
def IsSuitableForestDecompositionOfWidthLe (G F : SimpleGraph V) (W : V → Set V) (w : ℕ) : Prop :=
  IsSuitableForestDecomposition G F W ∧ ∀ x : V, (W x).Finite ∧ (W x).ncard ≤ w + 1
/-- Definitional expansion of `IsSuitableForestDecompositionOfWidthLe`. -/
theorem isSuitableForestDecompositionOfWidthLe_def (G F : SimpleGraph V) (W : V → Set V) (w : ℕ) :
    IsSuitableForestDecompositionOfWidthLe G F W w = (IsSuitableForestDecomposition G F W ∧
      ∀ x : V, (W x).Finite ∧ (W x).ncard ≤ w + 1) := by rfl
/-- Characterization of `IsSuitableForestDecompositionOfWidthLe`. -/
@[simp, grind =] theorem isSuitableForestDecompositionOfWidthLe_iff :
    IsSuitableForestDecompositionOfWidthLe G F W w ↔
      IsSuitableForestDecomposition G F W ∧ ∀ x : V, (W x).Finite ∧ (W x).ncard ≤ w + 1 := by rfl
/-- Underlying suitable forest decomposition of `IsSuitableForestDecompositionOfWidthLe`. -/
theorem IsSuitableForestDecompositionOfWidthLe.isSuitableForestDecomposition
    (h : IsSuitableForestDecompositionOfWidthLe G F W w) :
    IsSuitableForestDecomposition G F W := h.1
/-- Underlying bounded-width forest decomposition of `IsSuitableForestDecompositionOfWidthLe`. -/
theorem IsSuitableForestDecompositionOfWidthLe.isForestDecompositionOfWidthLe
    (h : IsSuitableForestDecompositionOfWidthLe G F W w) :
    IsForestDecompositionOfWidthLe G F W w := ⟨h.1.isForestDecomposition, h.2⟩
/-- Width monotonicity of `IsSuitableForestDecompositionOfWidthLe`. -/
theorem IsSuitableForestDecompositionOfWidthLe.mono
    (h : IsSuitableForestDecompositionOfWidthLe G F W w₁) (hw : w₁ ≤ w₂) :
    IsSuitableForestDecompositionOfWidthLe G F W w₂ :=
  ⟨h.1, fun x ↦ ⟨(h.2 x).1, (h.2 x).2.trans (by omega)⟩⟩
/-- Transport of `IsSuitableForestDecompositionOfWidthLe` along `e : G ≃g G'`. -/
theorem IsSuitableForestDecompositionOfWidthLe.map_iso
    (h : IsSuitableForestDecompositionOfWidthLe G F W w) (e : G ≃g G') :
    IsSuitableForestDecompositionOfWidthLe G' (F.comap e.symm) (fun x ↦ e '' W (e.symm x)) w :=
  ⟨h.1.map_iso e, fun x ↦ ⟨(h.2 (e.symm x)).1.image e,
    (Set.ncard_image_of_injective _ e.injective).symm ▸ (h.2 (e.symm x)).2⟩⟩
end SuitableAPI
private lemma reachable_of_mem_walk_support {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u v) (hw : w ∈ p.support) : F.Reachable u w := by
  induction p with
  | nil => rcases List.mem_singleton.mp hw with rfl; exact .refl _
  | cons hadj _ ih =>
    exact (List.mem_cons.mp hw).elim (· ▸ .refl _) fun h ↦ hadj.reachable.trans (ih h)
private lemma preconnected_induce_reachable (F : SimpleGraph V) (u : V) :
    (F.induce {x : V | F.Reachable x u}).Preconnected := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦
  let ⟨p⟩ := hx.trans hy.symm
  ⟨p.induce {z : V | F.Reachable z u}
    fun _ hz ↦ (reachable_of_mem_walk_support p hz).symm.trans hx⟩
/-- Every acyclic `H₀ ≤ G` extends to an acyclic `F ≤ G` preserving reachability. -/
theorem exists_isAcyclic_le_and_reachable {H₀ G : SimpleGraph V} (hle : H₀ ≤ G)
    (hacyc : H₀.IsAcyclic) : ∃ F : SimpleGraph V, H₀ ≤ F ∧ F ≤ G ∧ F.IsAcyclic ∧
      ∀ u v : V, G.Reachable u v → F.Reachable u v :=
  let ⟨F, hH₀F, hFG, hFacyc, hreach⟩ :=
    G.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hle hacyc
  ⟨F, hH₀F, hFG, hFacyc, fun _ _ huv ↦ hreach ▸ huv⟩
/-- Every finite simple graph `G` admits a suitable forest decomposition of width `≤ |V| - 1`. -/
theorem exists_isSuitableForestDecompositionOfWidthLe_natCard_sub_one [Finite V]
    (G : SimpleGraph V) : ∃ (F : SimpleGraph V) (W : V → Set V),
      IsSuitableForestDecompositionOfWidthLe G F W (Nat.card V - 1) := by
  obtain ⟨F, -, hFG, hFacyc, hreach⟩ :=
    exists_isAcyclic_le_and_reachable (bot_le : ⊥ ≤ G) isAcyclic_bot
  refine ⟨F, fun x ↦ {u : V | F.Reachable x u},
    ⟨⟨hFacyc, Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, .refl u⟩,
      fun u v hadj ↦ ⟨u, .refl u, hreach u v hadj.reachable⟩,
      fun u ↦ preconnected_induce_reachable F u⟩, hFG, fun u ↦ .refl u⟩,
    fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hle := Set.ncard_le_ncard (Set.subset_univ {u : V | F.Reachable x u})
  rw [Set.ncard_univ] at hle; dsimp only; omega
/-- *Complexity* `complexity G` (`cmp(G)`): minimum width of a suitable forest decomposition. -/
@[nolint unusedArguments] noncomputable def complexity [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ F W, IsSuitableForestDecompositionOfWidthLe G F W w}
/-- Definitional expansion of `complexity`. -/
@[nolint unusedArguments] theorem complexity_def [Finite V] (G : SimpleGraph V) :
    complexity G = sInf {w : ℕ | ∃ F W, IsSuitableForestDecompositionOfWidthLe G F W w} := by rfl
/-- Every finite graph `G` has a suitable forest decomposition of width `complexity G`. -/
theorem exists_isSuitableForestDecompositionOfWidthLe_complexity [Finite V] (G : SimpleGraph V) :
    ∃ F W, IsSuitableForestDecompositionOfWidthLe G F W (complexity G) :=
  Nat.sInf_mem (s := {w : ℕ | ∃ F W, IsSuitableForestDecompositionOfWidthLe G F W w})
    ⟨Nat.card V - 1, exists_isSuitableForestDecompositionOfWidthLe_natCard_sub_one G⟩
/-- `complexity G ≤ w` iff `G` admits a suitable forest decomposition of width at most `w`. -/
@[simp, grind =] theorem complexity_le_iff [Finite V] {G : SimpleGraph V} {w : ℕ} :
    complexity G ≤ w ↔ ∃ F W, IsSuitableForestDecompositionOfWidthLe G F W w :=
  ⟨fun hw ↦ let ⟨F, W, hFW⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity G
    ⟨F, W, hFW.mono hw⟩, fun hw ↦ Nat.sInf_le hw⟩
/-- The complexity of a graph on an empty vertex type is `0`. -/
@[simp] theorem complexity_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : complexity G = 0 :=
  Nat.le_zero.mp <| complexity_le_iff.mpr
    ⟨⊥, isEmptyElim, ⟨⟨isAcyclic_bot, by ext v; exact isEmptyElim v, fun u ↦ isEmptyElim u,
      isEmptyElim⟩, bot_le, isEmptyElim⟩, isEmptyElim⟩
/-- Every finite simple graph `G` satisfies `complexity G ≤ Nat.card V - 1`. -/
theorem complexity_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    complexity G ≤ Nat.card V - 1 :=
  complexity_le_iff.mpr (exists_isSuitableForestDecompositionOfWidthLe_natCard_sub_one G)
/-- Graph isomorphism invariance of `complexity`. -/
theorem Iso.complexity_eq [Finite V] [Finite V'] {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : G ≃g H) : complexity G = complexity H := by
  obtain ⟨_, _, hH⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity H
  obtain ⟨_, _, hG⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity G
  exact le_antisymm (complexity_le_iff.mpr ⟨_, _, hH.map_iso e.symm⟩)
    (complexity_le_iff.mpr ⟨_, _, hG.map_iso e⟩)
/-- In any suitable forest decomposition `(F, W)` of `G`, `F.Reachable u v ↔ G.Reachable u v`. -/
theorem IsSuitableForestDecomposition.reachable_iff {G F : SimpleGraph V} {W : V → Set V}
    (h : IsSuitableForestDecomposition G F W) {u v : V} : F.Reachable u v ↔ G.Reachable u v := by
  have step_adj {a b : V} (hadj : G.Adj a b) : F.Reachable a b := by
    obtain ⟨x, hxa, hxb⟩ := h.1.exists_bag_of_adj hadj
    exact ((h.1.preconnected_fiber a ⟨a, h.mem_self a⟩ ⟨x, hxa⟩).map ⟨Subtype.val, id⟩).trans
      ((h.1.preconnected_fiber b ⟨x, hxb⟩ ⟨b, h.mem_self b⟩).map ⟨Subtype.val, id⟩)
  refine ⟨Reachable.mono h.le, fun hreach ↦ ?_⟩
  obtain ⟨p⟩ := hreach; induction p with
  | nil => exact .refl _
  | cons hadj _ ih => exact (step_adj hadj).trans ih
/-- On a connected graph `G`, the forest `F` of any suitable forest decomposition is connected. -/
theorem IsSuitableForestDecomposition.connected {G F : SimpleGraph V} {W : V → Set V}
    (hG : G.Connected) (h : IsSuitableForestDecomposition G F W) : F.Connected :=
  (connected_iff _).mpr ⟨fun u v ↦ h.reachable_iff.mpr (hG u v), hG.nonempty⟩
/-- On connected `G`, a width-`≤ w` suitable forest decomposition yields a tree decomposition. -/
theorem IsSuitableForestDecompositionOfWidthLe.isTreeDecompositionOfWidthLe {G F : SimpleGraph V}
    {W : V → Set V} {w : ℕ} (hG : G.Connected)
    (h : IsSuitableForestDecompositionOfWidthLe G F W w) :
    F ≤ G ∧ F.IsTree ∧ G.IsTreeDecompositionOfWidthLe F W w ∧ ∀ v : V, v ∈ W v :=
  let hconn : F.Connected := h.1.connected hG
  ⟨h.1.le, ⟨hconn, h.1.1.isAcyclic⟩,
    h.isForestDecompositionOfWidthLe.isTreeDecompositionOfWidthLe hconn, h.1.mem_self⟩
/-- `P : ι → Set V` is a *near partition* of `V` if its parts are disjoint and cover `V`. -/
def IsNearPartition (P : ι → Set V) : Prop := Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ
/-- Definitional expansion of `IsNearPartition`. -/
theorem isNearPartition_def (P : ι → Set V) :
    IsNearPartition P = (Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ) := by rfl
/-- Characterization of `IsNearPartition`. -/
@[simp, grind =] theorem isNearPartition_iff {P : ι → Set V} :
    IsNearPartition P ↔ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ := by rfl
/-- `A, B : Set V` form a *binary near partition* if `Disjoint A B` and `A ∪ B = Set.univ`. -/
def IsBinaryNearPartition (A B : Set V) : Prop := Disjoint A B ∧ A ∪ B = Set.univ
/-- Definitional expansion of `IsBinaryNearPartition`. -/
theorem isBinaryNearPartition_def (A B : Set V) :
    IsBinaryNearPartition A B = (Disjoint A B ∧ A ∪ B = Set.univ) := by rfl
/-- Characterization of `IsBinaryNearPartition`. -/
@[simp, grind =] theorem isBinaryNearPartition_iff {A B : Set V} :
    IsBinaryNearPartition A B ↔ Disjoint A B ∧ A ∪ B = Set.univ := by rfl
/-- Symmetry of `IsBinaryNearPartition`. -/
theorem IsBinaryNearPartition.symm {A B : Set V} (h : IsBinaryNearPartition A B) :
    IsBinaryNearPartition B A := ⟨h.1.symm, Set.union_comm A B ▸ h.2⟩
/-- Any subset `X` and its complement `Xᶜ` form a binary near partition of `V`. -/
theorem isBinaryNearPartition_compl_right (X : Set V) : IsBinaryNearPartition X Xᶜ :=
  ⟨disjoint_compl_right, Set.union_compl_self X⟩
/-- The *external neighborhood* `N_G(X)` of vertices outside `X` adjacent to `X` in `G`. -/
def externalNeighborSet (G : SimpleGraph V) (X : Set V) : Set V :=
  {u : V | u ∉ X ∧ ∃ v ∈ X, G.Adj u v}
/-- Definitional expansion of `externalNeighborSet`. -/
theorem externalNeighborSet_def (G : SimpleGraph V) (X : Set V) :
    externalNeighborSet G X = {u : V | u ∉ X ∧ ∃ v ∈ X, G.Adj u v} := by rfl
/-- Membership characterization for `externalNeighborSet`. -/
@[simp, grind =] theorem mem_externalNeighborSet_iff {G : SimpleGraph V} {X : Set V} {u : V} :
    u ∈ externalNeighborSet G X ↔ u ∉ X ∧ ∃ v ∈ X, G.Adj u v := by rfl
/-- The external neighborhood of the empty set is empty. -/
@[simp] theorem externalNeighborSet_empty (G : SimpleGraph V) : externalNeighborSet G ∅ = ∅ := by
  ext u; simp
private def liftInduceGraph {S : Set V} (H : SimpleGraph S) : SimpleGraph V :=
  ⟨fun x y ↦ ∃ (hx : x ∈ S) (hy : y ∈ S), H.Adj ⟨x, hx⟩ ⟨y, hy⟩,
    ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩,
    ⟨fun _ ⟨_, _, hadj⟩ ↦ H.loopless.irrefl _ hadj⟩⟩
private lemma isAcyclic_sup_liftInduceGraph {A B : Set V} (hd : Disjoint A B)
    {FA : SimpleGraph A} {FB : SimpleGraph B} (hFA : FA.IsAcyclic) (hFB : FB.IsAcyclic) :
    (liftInduceGraph FA ⊔ liftInduceGraph FB).IsAcyclic := by
  have no_cyc {S T : Set V} (hdST : Disjoint S T) {FS : SimpleGraph S} {FT : SimpleGraph T}
      (hFS : FS.IsAcyclic) {v : V} (hv : v ∈ S)
      (c : (liftInduceGraph FS ⊔ liftInduceGraph FT).Walk v v) (hc : c.IsCycle) : False := by
    have hsub : ∀ {x y : V} (p : (liftInduceGraph FS ⊔ liftInduceGraph FT).Walk x y),
        x ∈ S → ∀ z ∈ p.support, z ∈ S := by
      intro x y p; induction p with
      | nil => intro hx _ hz; rcases List.mem_singleton.mp hz with rfl; exact hx
      | cons hadj _ ih =>
        exact fun hx z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hx)
          (ih (hadj.elim (fun ⟨_, hb, _⟩ ↦ hb) fun ⟨ha, _, _⟩ ↦ (hdST.le_bot ⟨hx, ha⟩).elim) z)
    let ψ : (liftInduceGraph FS ⊔ liftInduceGraph FT).induce S →g FS := ⟨id, fun {z _} h ↦
      h.elim (fun ⟨_, _, h1⟩ ↦ h1) fun ⟨hT, _, _⟩ ↦ (hdST.le_bot ⟨z.2, hT⟩).elim⟩
    exact hFS ((c.induce S (hsub c hv)).map ψ)
      ((Walk.IsCycle.of_map ((Walk.map_induce c (hsub c hv)).symm ▸ hc)).map injective_id)
  intro v c hc; by_cases hvA : v ∈ A
  · exact no_cyc hd hFA hvA c hc
  · have hvB : v ∈ B := (c.adj_snd hc.not_nil).elim
      (fun ⟨hvA', _, _⟩ ↦ (hvA hvA').elim) fun ⟨hvB', _, _⟩ ↦ hvB'
    let e : liftInduceGraph FA ⊔ liftInduceGraph FB ≃g liftInduceGraph FB ⊔ liftInduceGraph FA :=
      { toEquiv := Equiv.refl V, map_rel_iff' := or_comm }
    exact no_cyc hd.symm hFB hvB (c.map e.toHom) (hc.map e.injective)
private theorem exists_suitable_of_binaryNearPartition (G : SimpleGraph V) {A B : Set V}
    (hAB : IsBinaryNearPartition A B) {FA : SimpleGraph A} {WA : A → Set A}
    (hA : IsSuitableForestDecomposition (G.induce A) FA WA) {FB : SimpleGraph B}
    {WB : B → Set B} (hB : IsSuitableForestDecomposition (G.induce B) FB WB) :
    ∃ (F : SimpleGraph V) (W : V → Set V), IsSuitableForestDecomposition G F W ∧
      (∀ (x : V) (hx : x ∈ A), W x ⊆ Subtype.val '' WA ⟨x, hx⟩ ∪ externalNeighborSet G B ∧
        W x ⊆ A) ∧
      (∀ (x : V) (hx : x ∈ B), W x ⊆ Subtype.val '' WB ⟨x, hx⟩ ∪ externalNeighborSet G B) := by
  classical
  have hmemB {x : V} (hx : x ∉ A) : x ∈ B :=
    (hAB.2.symm ▸ Set.mem_univ x : x ∈ A ∪ B).elim (fun h ↦ (hx h).elim) id
  have hext_sub_A : externalNeighborSet G B ⊆ A := fun u hu ↦
    (hAB.2.symm ▸ Set.mem_univ u : u ∈ A ∪ B).elim id fun h ↦ (hu.1 h).elim
  have hH₀G : liftInduceGraph FA ⊔ liftInduceGraph FB ≤ G :=
    sup_le (fun _ _ ⟨_, _, hadj⟩ ↦ hA.le hadj) (fun _ _ ⟨_, _, hadj⟩ ↦ hB.le hadj)
  obtain ⟨F, hH₀F, hFG, hFacyc, hreach⟩ := exists_isAcyclic_le_and_reachable hH₀G
    (isAcyclic_sup_liftInduceGraph hAB.1 hA.1.isAcyclic hB.1.isAcyclic)
  have hFA_F : liftInduceGraph FA ≤ F := le_sup_left.trans hH₀F
  have hFB_F : liftInduceGraph FB ≤ F := le_sup_right.trans hH₀F
  let C : V → Set V := fun x ↦ {w ∈ externalNeighborSet G B | F.Reachable x w}
  let W : V → Set V := fun x ↦
    if hx : x ∈ A then Subtype.val '' WA ⟨x, hx⟩ ∪ C x else Subtype.val '' WB ⟨x, hmemB hx⟩ ∪ C x
  have hself (u : V) : u ∈ W u := by
    by_cases hu : u ∈ A <;> simp only [W, hu, ↓reduceDIte]
    exacts [.inl ⟨⟨u, hu⟩, hA.mem_self ⟨u, hu⟩, rfl⟩,
      .inl ⟨⟨u, hmemB hu⟩, hB.mem_self ⟨u, hmemB hu⟩, rfl⟩]
  refine ⟨F, W, ⟨⟨hFacyc, Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, hself u⟩,
    ?_, ?_⟩, hFG, hself⟩, ?_, ?_⟩
  · intro u v hadj; by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · obtain ⟨z, hzu, hzv⟩ := hA.1.exists_bag_of_adj (u := ⟨u, huA⟩) (v := ⟨v, hvA⟩) hadj
      refine ⟨z.1, ?_, ?_⟩ <;> simp only [W, z.2, ↓reduceDIte]
      exacts [.inl ⟨⟨u, huA⟩, hzu, rfl⟩, .inl ⟨⟨v, hvA⟩, hzv, rfl⟩]
    · refine ⟨v, ?_, hself v⟩; simp only [W, hvA, ↓reduceDIte]
      exact .inr ⟨⟨Set.disjoint_left.mp hAB.1 huA, v, hmemB hvA, hadj⟩,
        hreach v u hadj.symm.reachable⟩
    · refine ⟨u, hself u, ?_⟩; simp only [W, huA, ↓reduceDIte]
      exact .inr ⟨⟨Set.disjoint_left.mp hAB.1 hvA, u, hmemB huA, hadj.symm⟩,
        hreach u v hadj.reachable⟩
    · obtain ⟨z, hzu, hzv⟩ :=
        hB.1.exists_bag_of_adj (u := ⟨u, hmemB huA⟩) (v := ⟨v, hmemB hvA⟩) hadj
      have hz_notA : z.1 ∉ A := Set.disjoint_right.mp hAB.1 z.2
      refine ⟨z.1, ?_, ?_⟩ <;> simp only [W, hz_notA, ↓reduceDIte]
      exacts [.inl ⟨⟨u, hmemB huA⟩, hzu, rfl⟩, .inl ⟨⟨v, hmemB hvA⟩, hzv, rfl⟩]
  · intro u; by_cases hu_ext : u ∈ externalNeighborSet G B
    · have hset : {x : V | u ∈ W x} = {x : V | F.Reachable x u} := by
        ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun hux ↦ ?_, fun hrx ↦ ?_⟩
        · by_cases hx : x ∈ A <;>
              simp only [W, hx, ↓reduceDIte, Set.mem_union, Set.mem_image] at hux
          · rcases hux with ⟨y, hy, rfl⟩ | ⟨_, hrx⟩
            · obtain ⟨p⟩ := hA.1.preconnected_fiber y ⟨⟨x, hx⟩, hy⟩ ⟨y, hA.mem_self y⟩
              exact ⟨p.map ⟨fun z ↦ z.1.1, fun {z₁ z₂} h ↦ hFA_F ⟨z₁.1.2, z₂.1.2, h⟩⟩⟩
            · exact hrx
          · exact hux.elim (fun ⟨y, _, hyu⟩ ↦ (hu_ext.1 (hyu ▸ y.2)).elim) And.right
        · by_cases hx : x ∈ A <;> simp only [W, hx, ↓reduceDIte] <;> exact .inr ⟨hu_ext, hrx⟩
      rw [hset]; exact preconnected_induce_reachable F u
    · have pre_sub {S : Set V} {FS : SimpleGraph S} {WS : S → Set S}
          (hFS : liftInduceGraph FS ≤ F)
          (hS : IsSuitableForestDecomposition (G.induce S) FS WS) (y : S)
          (hm : {x : V | y.1 ∈ W x} = {x : V | ∃ hx : x ∈ S, y ∈ WS ⟨x, hx⟩}) :
          (F.induce {x : V | y.1 ∈ W x}).Preconnected := by
        rw [hm]; rintro ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        obtain ⟨p⟩ := hS.1.preconnected_fiber y ⟨⟨x₁, hx₁⟩, h₁⟩ ⟨⟨x₂, hx₂⟩, h₂⟩
        let φ : FS.induce {z : S | y ∈ WS z} →g F.induce {x : V | ∃ hx : x ∈ S, y ∈ WS ⟨x, hx⟩} :=
          ⟨fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, fun {z₁ z₂} h ↦ hFS ⟨z₁.1.2, z₂.1.2, h⟩⟩
        exact ⟨p.map φ⟩
      by_cases huA : u ∈ A
      · refine pre_sub hFA_F hA ⟨u, huA⟩ ?_
        ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun hux ↦ ?_, fun ⟨hx, hux⟩ ↦ ?_⟩
        · by_cases hx : x ∈ A <;>
              simp only [W, hx, ↓reduceDIte, Set.mem_union, Set.mem_image] at hux
          · exact hux.elim (fun ⟨y, hy, e⟩ ↦ ⟨hx, (Subtype.ext e : y = ⟨u, huA⟩) ▸ hy⟩)
              fun hC ↦ (hu_ext hC.1).elim
          · exact hux.elim (fun ⟨y, _, e⟩ ↦ (Set.disjoint_left.mp hAB.1 huA (e ▸ y.2)).elim)
              fun hC ↦ (hu_ext hC.1).elim
        · simp only [W, hx, ↓reduceDIte]; exact .inl ⟨⟨u, huA⟩, hux, rfl⟩
      · have huB : u ∈ B := hmemB huA
        refine pre_sub hFB_F hB ⟨u, huB⟩ ?_
        ext x; simp only [Set.mem_ofPred_eq]; refine ⟨fun hux ↦ ?_, fun ⟨hxB, hux⟩ ↦ ?_⟩
        · by_cases hx : x ∈ A <;>
              simp only [W, hx, ↓reduceDIte, Set.mem_union, Set.mem_image] at hux
          · exact hux.elim (fun ⟨y, _, e⟩ ↦ (huA (e ▸ y.2)).elim) fun hC ↦ (hu_ext hC.1).elim
          · exact hux.elim (fun ⟨y, hy, e⟩ ↦ ⟨hmemB hx, (Subtype.ext e : y = ⟨u, huB⟩) ▸ hy⟩)
              fun hC ↦ (hu_ext hC.1).elim
        · simp only [W, Set.disjoint_right.mp hAB.1 hxB, ↓reduceDIte]
          exact .inl ⟨⟨u, huB⟩, hux, rfl⟩
  · intro x hx; simp only [W, hx, ↓reduceDIte]
    exact ⟨Set.union_subset_union_right _ fun _ hw ↦ hw.1,
      fun u hu ↦ hu.elim (fun ⟨y, _, hyu⟩ ↦ hyu ▸ y.2) fun ⟨hu_ext, _⟩ ↦ hext_sub_A hu_ext⟩
  · intro x hx; simp only [W, Set.disjoint_right.mp hAB.1 hx, ↓reduceDIte]
    exact Set.union_subset_union_right _ fun _ hw ↦ hw.1
/-- Binary near-partition subadditivity of `complexity` (`cmp(G)`). -/
theorem complexity_le_max_add_ncard_externalNeighborSet [Finite V] (G : SimpleGraph V)
    {A B : Set V} (hAB : IsBinaryNearPartition A B) :
    complexity G ≤ max (complexity (G.induce A)) (complexity (G.induce B)) +
      (externalNeighborSet G B).ncard := by
  obtain ⟨FA, WA, hFA⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity (G.induce A)
  obtain ⟨FB, WB, hFB⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity (G.induce B)
  obtain ⟨F, W, hsuit, hsubA, hsubB⟩ := exists_suitable_of_binaryNearPartition G hAB hFA.1 hFB.1
  have hcard_img {S : Set V} (T : Set S) :
      (Subtype.val '' T ∪ externalNeighborSet G B).ncard ≤
        T.ncard + (externalNeighborSet G B).ncard :=
    (Set.ncard_union_le _ _).trans_eq
      (by rw [Set.ncard_image_of_injective _ Subtype.coe_injective])
  rw [complexity_le_iff]; refine ⟨F, W, hsuit, fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  by_cases hxA : x ∈ A
  · have := (Set.ncard_le_ncard (hsubA x hxA).1).trans
      ((hcard_img _).trans (Nat.add_le_add_right (hFA.2 ⟨x, hxA⟩).2 _))
    have := le_max_left (complexity (G.induce A)) (complexity (G.induce B)); omega
  · have hxB : x ∈ B := (hAB.2.symm ▸ Set.mem_univ x : x ∈ A ∪ B).elim (fun h ↦ (hxA h).elim) id
    have := (Set.ncard_le_ncard (hsubB x hxB)).trans
      ((hcard_img _).trans (Nat.add_le_add_right (hFB.2 ⟨x, hxB⟩).2 _))
    have := le_max_right (complexity (G.induce A)) (complexity (G.induce B)); omega
/-- Vertex-deletion bound `complexity G ≤ complexity (G.induce Xᶜ) + X.ncard`. -/
theorem complexity_le_complexity_induce_compl_add [Finite V] (G : SimpleGraph V) (X : Set V) :
    complexity G ≤ complexity (G.induce Xᶜ) + X.ncard := by
  obtain ⟨FA, WA, hFA⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity (G.induce X)
  obtain ⟨FB, WB, hFB⟩ := exists_isSuitableForestDecompositionOfWidthLe_complexity (G.induce Xᶜ)
  obtain ⟨F, W, hsuit, hsubA, hsubB⟩ :=
    exists_suitable_of_binaryNearPartition G (isBinaryNearPartition_compl_right X) hFA.1 hFB.1
  rw [complexity_le_iff]; refine ⟨F, W, hsuit, fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  by_cases hxX : x ∈ X
  · have := Set.ncard_le_ncard (hsubA x hxX).2; omega
  · have hcard_ext : (externalNeighborSet G Xᶜ).ncard ≤ X.ncard :=
      Set.ncard_le_ncard fun _ hu ↦ by_contra fun hnot ↦ hu.1 hnot
    have hbound : (W x).ncard ≤ (complexity (G.induce Xᶜ) + 1) + X.ncard := by
      refine (Set.ncard_le_ncard (hsubB x hxX)).trans ((Set.ncard_union_le _ _).trans ?_)
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective]
      exact Nat.add_le_add (hFB.2 ⟨x, hxX⟩).2 hcard_ext
    omega
/-- A path decomposition `W` of `G` is *nice* if consecutive bags have `symmDiff` of size `1`. -/
def IsNicePathDecomposition (G : SimpleGraph V) {m : ℕ} (W : Fin m → Set V) : Prop :=
  G.IsPathDecomposition W ∧ ∀ (i : ℕ) (hi : i + 1 < m),
    (symmDiff (W ⟨i, Nat.lt_of_succ_lt hi⟩) (W ⟨i + 1, hi⟩)).ncard = 1
/-- Definitional expansion of `IsNicePathDecomposition`. -/
theorem isNicePathDecomposition_def (G : SimpleGraph V) {m : ℕ} (W : Fin m → Set V) :
    IsNicePathDecomposition G W = (G.IsPathDecomposition W ∧ ∀ (i : ℕ) (hi : i + 1 < m),
      (symmDiff (W ⟨i, Nat.lt_of_succ_lt hi⟩) (W ⟨i + 1, hi⟩)).ncard = 1) := by rfl
/-- Characterization of `IsNicePathDecomposition`. -/
@[simp, grind =] theorem isNicePathDecomposition_iff {G : SimpleGraph V} {m : ℕ}
    {W : Fin m → Set V} : IsNicePathDecomposition G W ↔ G.IsPathDecomposition W ∧
      ∀ (i : ℕ) (hi : i + 1 < m),
        (symmDiff (W ⟨i, Nat.lt_of_succ_lt hi⟩) (W ⟨i + 1, hi⟩)).ncard = 1 := by rfl
/-- Underlying path decomposition of a nice path decomposition. -/
theorem IsNicePathDecomposition.isPathDecomposition {G : SimpleGraph V} {m : ℕ}
    {W : Fin m → Set V} (h : IsNicePathDecomposition G W) : G.IsPathDecomposition W := h.1
/-- Consecutive bags of a nice path decomposition are comparable under inclusion (`⊆` or `⊇`). -/
theorem subset_or_subset_of_isNicePathDecomposition {G : SimpleGraph V} {m : ℕ}
    {W : Fin m → Set V} (h : IsNicePathDecomposition G W) {i : ℕ} (hi : i + 1 < m) :
    W ⟨i, Nat.lt_of_succ_lt hi⟩ ⊆ W ⟨i + 1, hi⟩ ∨
      W ⟨i + 1, hi⟩ ⊆ W ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (h.2 i hi)
  by_contra! hnot
  obtain ⟨x, hx0, hnx1⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y, hy1, hny0⟩ := Set.not_subset.mp hnot.2
  have hxa : x = a := Set.mem_singleton_iff.mp (ha ▸ Set.mem_symmDiff.mpr (.inl ⟨hx0, hnx1⟩))
  have hya : y = a := Set.mem_singleton_iff.mp (ha ▸ Set.mem_symmDiff.mpr (.inr ⟨hy1, hny0⟩))
  exact hnx1 (hxa.trans hya.symm ▸ hy1)
private lemma exists_mid_bag [Finite V] {A B : Set V} {w : ℕ}
    (hA : A.ncard ≤ w + 1) (hB : B.ncard ≤ w + 1) (hd : 2 ≤ (symmDiff A B).ncard) :
    ∃ M : Set V, M.ncard ≤ w + 1 ∧ A ∩ B ⊆ M ∧ M ⊆ A ∪ B ∧
      (symmDiff A M).ncard = 1 ∧ (symmDiff M B).ncard + 1 = (symmDiff A B).ncard := by
  classical
  by_cases hAB : (A \ B).Nonempty
  · obtain ⟨x, hxA, hnxB⟩ := hAB
    have h1 : symmDiff A (A \ {x}) = {x} := by
      ext z; by_cases z = x <;> simp_all [Set.mem_symmDiff]
    have h2 : insert x (symmDiff (A \ {x}) B) = symmDiff A B := by
      ext z; by_cases z = x <;> simp_all [Set.mem_symmDiff]
    have h3 : x ∉ symmDiff (A \ {x}) B := by simp [Set.mem_symmDiff, hnxB]
    exact ⟨A \ {x}, (Set.ncard_le_ncard Set.sdiff_subset).trans hA,
      fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, fun e ↦ hnxB (Set.mem_singleton_iff.mp e ▸ h₂)⟩,
      Set.sdiff_subset.trans Set.subset_union_left, by rw [h1, Set.ncard_singleton],
      by rw [← h2, Set.ncard_insert_of_notMem h3 (Set.toFinite _)]⟩
  · have hsub : A ⊆ B := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hAB)
    have hBA : symmDiff A B = B \ A := by
      rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hsub, Set.empty_union]
    obtain ⟨y, hyB, hnyA⟩ : (B \ A).Nonempty := hBA ▸ Set.nonempty_of_ncard_ne_zero (by omega)
    have h1 : symmDiff A (insert y A) = {y} := by
      ext z; by_cases z = y <;> simp_all [Set.mem_symmDiff]
    have h2 : insert y (symmDiff (insert y A) B) = symmDiff A B := by
      ext z; have := @hsub z; by_cases z = y <;> simp_all [Set.mem_symmDiff]
    have h3 : y ∉ symmDiff (insert y A) B := by simp [Set.mem_symmDiff, hyB]
    exact ⟨insert y A, (Set.ncard_le_ncard (Set.insert_subset hyB hsub)).trans hB,
      Set.inter_subset_left.trans (Set.subset_insert y A),
      (Set.insert_subset hyB hsub).trans Set.subset_union_right, by rw [h1, Set.ncard_singleton],
      by rw [← h2, Set.ncard_insert_of_notMem h3 (Set.toFinite _)]⟩
private def ListInterp : List (Set V) → Prop
  | [] | [_] => True
  | A :: B :: rest => (∀ X ∈ rest, A ∩ X ⊆ B) ∧ ListInterp (B :: rest)
private def ListStepsOne : List (Set V) → Prop
  | [] | [_] => True
  | A :: B :: rest => (symmDiff A B).ncard = 1 ∧ ListStepsOne (B :: rest)
private lemma listInterp_of_getElem : ∀ (L : List (Set V)),
    (∀ ⦃i j l : ℕ⦄ (hi : i < L.length) (hj : j < L.length) (hl : l < L.length),
      i ≤ j → j ≤ l → L[i] ∩ L[l] ⊆ L[j]) → ListInterp L
  | [], _ | [_], _ => trivial
  | A :: B :: rest, h =>
    ⟨fun X hX ↦ let ⟨k, hk, heq⟩ := List.getElem_of_mem hX; heq ▸ h (i := 0) (j := 1) (l := k + 2)
      (by simp) (by simp) (by simp only [List.length_cons]; omega) (by omega) (by omega),
     listInterp_of_getElem (B :: rest) fun {i j l} hi hj hl hij hjl ↦ by
      simp only [List.length_cons] at hi hj hl
      exact h (i := i + 1) (j := j + 1) (l := l + 1) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (by omega) (by omega)⟩
private lemma getElem_of_listInterp : ∀ {L : List (Set V)}, ListInterp L →
    ∀ ⦃i j l : ℕ⦄ (hi : i < L.length) (hj : j < L.length) (hl : l < L.length),
      i ≤ j → j ≤ l → L[i] ∩ L[l] ⊆ L[j]
  | [], _, _, _, _, hi, _, _, _, _ => by simp at hi
  | [_], _, i, j, _, hi, hj, _, _, _ => by
    simp only [List.length_singleton] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := (by omega); exact Set.inter_subset_left
  | A :: B :: rest, ⟨hAB, hrest⟩, i, j, l, hi, hj, hl, hij, hjl => by
    simp only [List.length_cons] at hi hj hl
    rcases j with _ | j
    · obtain rfl : i = 0 := (by omega); exact Set.inter_subset_left
    · rcases l with _ | l
      · omega
      · rcases i with _ | i
        · rcases l with _ | l
          · obtain rfl : j = 0 := (by omega); exact Set.inter_subset_right
          · have hlB : A ∩ rest[l]'(by omega) ⊆ B := hAB _ (List.getElem_mem _)
            exact fun x ⟨hxA, hxl⟩ ↦ getElem_of_listInterp hrest (i := 0) (j := j) (l := l + 1)
              (by simp) (by simp only [List.length_cons]; omega)
              (by simp only [List.length_cons]; omega) (by omega) (by omega) ⟨hlB ⟨hxA, hxl⟩, hxl⟩
        · exact getElem_of_listInterp hrest (i := i) (j := j) (l := l)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega) (by omega) (by omega)
private lemma listStepsOne_getElem {L : List (Set V)} (h : ListStepsOne L) :
    ∀ (i : ℕ) (hi : i + 1 < L.length),
      (symmDiff (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)).ncard = 1 := by
  induction L with
  | nil => intro _ hi; simp at hi
  | cons A rest ih =>
    rcases rest with _ | ⟨B, rest'⟩
    · intro _ hi; simp at hi
    · rintro (_ | i) hi <;> [exact h.1; exact ih h.2 i (by simpa using hi)]
private lemma cons_nice [Finite V] {w : ℕ} {B : Set V} {rest : List (Set V)}
    (hB : B.ncard ≤ w + 1) (hcard : ∀ X ∈ rest, X.ncard ≤ w + 1)
    (hint : ListInterp (B :: rest)) (hsteps : ListStepsOne (B :: rest)) :
    ∀ (d : ℕ) (A : Set V), (symmDiff A B).ncard = d → A.ncard ≤ w + 1 →
      (∀ X ∈ rest, A ∩ X ⊆ B) →
      ∃ tail : List (Set V), (∀ X ∈ B :: rest, X ∈ A :: tail) ∧
        (∀ Y ∈ A :: tail, Y ∈ rest ∨ Y ⊆ A ∪ B) ∧ (∀ Y ∈ A :: tail, Y.ncard ≤ w + 1) ∧
        ListInterp (A :: tail) ∧ ListStepsOne (A :: tail) := by
  intro d; induction d with
  | zero =>
    intro A hd hA _
    have hAB : A = B := symmDiff_eq_bot.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hd)
    subst hAB; exact ⟨rest, fun _ h ↦ h,
      fun _ hY ↦ (List.mem_cons.mp hY).elim (fun e ↦ .inr (e ▸ Set.subset_union_left)) .inl,
      fun Y hY ↦ (List.mem_cons.mp hY).elim (· ▸ hA) (hcard Y), hint, hsteps⟩
  | succ d ih =>
    intro A hd hA hAX; rcases d with _ | d
    · refine ⟨B :: rest, fun _ ↦ List.mem_cons_of_mem A, fun Y hY ↦ ?_, ?_, ⟨hAX, hint⟩,
        ⟨hd, hsteps⟩⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        exacts [.inr Set.subset_union_left,
          (List.mem_cons.mp hY').elim (fun e ↦ .inr (e ▸ Set.subset_union_right)) .inl]
      · intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'
        exacts [hA, (List.mem_cons.mp hY').elim (· ▸ hB) (hcard Y)]
    · obtain ⟨M, hM, hlo, hhi, hAM, hMB⟩ := exists_mid_bag hA hB (by omega)
      have hMX : ∀ X ∈ rest, M ∩ X ⊆ B := fun X hX x ⟨hxM, hxX⟩ ↦
        (hhi hxM).elim (fun hxA ↦ hAX X hX ⟨hxA, hxX⟩) id
      obtain ⟨tail, hsub, hcov, hcard', hint', hsteps'⟩ := ih M (by omega) hM hMX
      refine ⟨M :: tail, fun X hX ↦ List.mem_cons_of_mem A (hsub X hX), fun Y hY ↦ ?_,
        fun Y hY ↦ (List.mem_cons.mp hY).elim (· ▸ hA) (hcard' Y), ⟨?_, hint'⟩, ⟨hAM, hsteps'⟩⟩
      · rcases List.mem_cons.mp hY with rfl | hY'
        exacts [.inr Set.subset_union_left, (hcov Y hY').elim .inl fun hsubMB ↦
          .inr (hsubMB.trans (Set.union_subset hhi Set.subset_union_right))]
      · intro Y hY x ⟨hxA, hxY⟩
        exact (hcov Y (List.mem_cons_of_mem M hY)).elim
          (fun hYr ↦ hlo ⟨hxA, hAX Y hYr ⟨hxA, hxY⟩⟩)
          fun hYMB ↦ (hYMB hxY).elim id fun hxB ↦ hlo ⟨hxA, hxB⟩
private lemma nicify_list [Finite V] {w : ℕ} :
    ∀ (A : Set V) (rest : List (Set V)),
      (∀ X ∈ A :: rest, X.ncard ≤ w + 1) → ListInterp (A :: rest) →
      ∃ tail : List (Set V), (∀ X ∈ A :: rest, X ∈ A :: tail) ∧
        (∀ Y ∈ A :: tail, ∀ x ∈ Y, ∃ X ∈ A :: rest, x ∈ X) ∧
        (∀ Y ∈ A :: tail, Y.ncard ≤ w + 1) ∧ ListInterp (A :: tail) ∧ ListStepsOne (A :: tail)
  | A, [], hcard, _ => ⟨[], fun _ h ↦ h, fun Y hY x hx ↦ ⟨Y, hY, hx⟩, hcard, trivial, trivial⟩
  | A, B :: rest, hcard, ⟨hAX, hrest⟩ => by
    obtain ⟨tail', hsub', hcov', hcard', hint', hsteps'⟩ :=
      nicify_list B rest (fun X hX ↦ hcard X (List.mem_cons_of_mem A hX)) hrest
    have hAY : ∀ Y ∈ tail', A ∩ Y ⊆ B := fun Y hY x ⟨hxA, hxY⟩ ↦ by
      obtain ⟨X, hX, hxX⟩ := hcov' Y (List.mem_cons_of_mem B hY) x hxY
      exact (List.mem_cons.mp hX).elim (fun e ↦ e ▸ hxX) fun hXr ↦ hAX X hXr ⟨hxA, hxX⟩
    obtain ⟨tail'', hsub'', hcov'', hcard'', hint'', hsteps''⟩ :=
      cons_nice (hcard' B List.mem_cons_self) (fun Y hY ↦ hcard' Y (List.mem_cons_of_mem B hY))
        hint' hsteps' _ A rfl (hcard A List.mem_cons_self) hAY
    refine ⟨tail'', fun X hX ↦ (List.mem_cons.mp hX).elim (fun e ↦ e ▸ List.mem_cons_self)
      fun hX' ↦ hsub'' X (hsub' X hX'), fun Y hY x hxY ↦ ?_, hcard'', hint'', hsteps''⟩
    rcases hcov'' Y hY with hYt | hYAB
    · obtain ⟨X, hX, hxX⟩ := hcov' Y (List.mem_cons_of_mem B hYt) x hxY
      exact ⟨X, List.mem_cons_of_mem A hX, hxX⟩
    · exact (hYAB hxY).elim (fun hxA ↦ ⟨A, List.mem_cons_self, hxA⟩)
        fun hxB ↦ ⟨B, List.mem_cons_of_mem A List.mem_cons_self, hxB⟩
/-- Finite nonempty graphs with `G.HasPathwidthLe w` admit nice path decompositions (`2 ≤ m`). -/
theorem exists_isNicePathDecomposition_of_hasPathwidthLe [Finite V] [Nonempty V]
    {G : SimpleGraph V} {w : ℕ} (h : G.HasPathwidthLe w) :
    ∃ (m : ℕ) (W : Fin m → Set V),
      2 ≤ m ∧ IsNicePathDecomposition G W ∧ ∀ i : Fin m, (W i).ncard ≤ w + 1 := by
  obtain ⟨m₀, W₀, hpd₀, hbags₀⟩ := h
  have hm₀ : m₀ ≠ 0 := by have := hpd₀.one_le; omega
  rcases hL₀ : List.ofFn W₀ with _ | ⟨A, rest⟩
  · exact (hm₀ (List.ofFn_eq_nil_iff.mp hL₀)).elim
  have hcard₀ : ∀ X ∈ A :: rest, X.ncard ≤ w + 1 := fun _ hX ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hL₀.symm ▸ hX); exact (hbags₀ i).2
  have hint₀ : ListInterp (A :: rest) := by
    rw [← hL₀]; refine listInterp_of_getElem _ fun {i j l} hi hj hl hij hjl ↦ ?_
    simp only [List.length_ofFn, List.getElem_ofFn] at hi hj hl ⊢
    exact hpd₀.inter_subset_of_le (Fin.le_def.mpr hij) (Fin.le_def.mpr hjl)
  obtain ⟨tail, hsub, _, hcard, hint, hsteps⟩ := nicify_list A rest hcard₀ hint₀
  obtain ⟨L, h2, hsubL, hcardL, hintL, hstepsL⟩ :
      ∃ L : List (Set V), 2 ≤ L.length ∧ (∀ X ∈ A :: rest, X ∈ L) ∧
        (∀ Y ∈ L, Y.ncard ≤ w + 1) ∧ ListInterp L ∧ ListStepsOne L := by
    rcases tail with _ | ⟨B, tail'⟩
    · have hA_eq (j : Fin m₀) : W₀ j = A :=
        List.mem_singleton.mp (hsub (W₀ j) (hL₀ ▸ List.mem_ofFn.mpr ⟨j, rfl⟩))
      have hA_univ : A = Set.univ := Set.eq_univ_of_forall fun v ↦
        let ⟨j, hj⟩ := hpd₀.exists_mem_of_vertex v; hA_eq j ▸ hj
      subst hA_univ; obtain ⟨v₀⟩ := ‹Nonempty V›
      have hsd : symmDiff Set.univ (Set.univ \ {v₀}) = {v₀} := by
        ext z; by_cases z = v₀ <;> simp_all [Set.mem_symmDiff]
      have hc0 : (Set.univ : Set V).ncard ≤ w + 1 := hcard _ List.mem_cons_self
      exact ⟨[Set.univ, Set.univ \ {v₀}], by simp,
        fun X hX ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp (hsub X hX))),
        fun Y hY ↦ (List.mem_cons.mp hY).elim (· ▸ hc0) fun h' ↦
          (List.mem_singleton.mp h') ▸ (Set.ncard_le_ncard Set.sdiff_subset).trans hc0,
        ⟨by simp, trivial⟩, ⟨by rw [hsd, Set.ncard_singleton], trivial⟩⟩
    · exact ⟨A :: B :: tail', by simp, hsub, hcard, hint, hsteps⟩
  let W₂ : Fin L.length → Set V := fun i ↦ L[i.val]
  have hmemL (j : Fin m₀) : ∃ i : Fin L.length, W₀ j = W₂ i := by
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (hsubL (W₀ j) (hL₀ ▸ List.mem_ofFn.mpr ⟨j, rfl⟩))
    exact ⟨⟨k, hk⟩, heq.symm⟩
  refine ⟨L.length, W₂, h2, ⟨⟨by omega, ?_, ?_, fun _ _ _ hij hjl ↦
    getElem_of_listInterp hintL _ _ _ (Fin.le_def.mp hij) (Fin.le_def.mp hjl)⟩,
    fun i hi ↦ listStepsOne_getElem hstepsL i hi⟩, fun i ↦ hcardL _ (List.getElem_mem _)⟩
  · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨j, hj⟩ := hpd₀.exists_mem_of_vertex v; obtain ⟨i, hi⟩ := hmemL j; exact ⟨i, hi ▸ hj⟩
  · intro u v hadj; obtain ⟨j, hu, hv⟩ := hpd₀.exists_bag_of_adj hadj
    obtain ⟨i, hi⟩ := hmemL j; exact ⟨i, hi ▸ hu, hi ▸ hv⟩
/-- The *bag-clique supergraph* `G^+` making distinct co-bag vertices adjacent. -/
def bagCliqueSupergraph {m : ℕ} (W : Fin m → Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : Fin m, u ∈ W i ∧ v ∈ W i
  symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Definitional expansion of `bagCliqueSupergraph`. -/
theorem bagCliqueSupergraph_def {m : ℕ} (W : Fin m → Set V) : bagCliqueSupergraph W =
    { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin m, u ∈ W i ∧ v ∈ W i
      symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl
/-- Adjacency characterization for `bagCliqueSupergraph`. -/
@[simp, grind =] theorem bagCliqueSupergraph_adj {m : ℕ} {W : Fin m → Set V} {u v : V} :
    (bagCliqueSupergraph W).Adj u v ↔ u ≠ v ∧ ∃ i : Fin m, u ∈ W i ∧ v ∈ W i := by rfl
/-- Any path decomposition `W` of `G` is also a path decomposition of `bagCliqueSupergraph W`. -/
theorem isPathDecomposition_bagCliqueSupergraph {G : SimpleGraph V} {m : ℕ} {W : Fin m → Set V}
    (hpd : G.IsPathDecomposition W) : (bagCliqueSupergraph W).IsPathDecomposition W :=
  ⟨hpd.one_le, hpd.iUnion_eq_univ, fun _ _ hadj ↦ hadj.2,
    fun _ _ _ hij hjl ↦ hpd.inter_subset_of_le hij hjl⟩
/-- For any path decomposition `W` of `G`, `bagCliqueSupergraph W` is an interval graph. -/
theorem isIntervalGraph_bagCliqueSupergraph {G : SimpleGraph V} {m : ℕ} {W : Fin m → Set V}
    (hpd : G.IsPathDecomposition W) : IsIntervalGraph (bagCliqueSupergraph W) := by
  classical
  let S : V → Finset (Fin m) := fun v ↦ Finset.univ.filter (fun i ↦ v ∈ W i)
  have hS (v : V) : (S v).Nonempty :=
    let ⟨i, hi⟩ := hpd.exists_mem_of_vertex v; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a : V → Fin m := fun v ↦ (S v).min' (hS v)
  let l : V → ℝ := fun v ↦ ((a v).val : ℝ)
  let r : V → ℝ := fun v ↦ (((S v).max' (hS v)).val : ℝ)
  have cast_le {x y : Fin m} (h : x ≤ y) : (x.val : ℝ) ≤ y.val :=
    Nat.cast_le.mpr (Fin.le_def.mp h)
  have memS {v : V} {i : Fin m} : i ∈ S v ↔ v ∈ W i := by simp [S]
  refine IsClosedIntervalRepr.isIntervalGraph (l := l) (r := r) ?_
  rw [isClosedIntervalRepr_iff_max_le_min]
  refine ⟨fun v ↦ cast_le ((S v).min'_le _ ((S v).max'_mem (hS v))),
    fun u v hne ↦ ⟨fun ⟨_, i, hu, hv⟩ ↦ ?_, fun hle ↦ ⟨hne, ?_⟩⟩⟩
  · exact (max_le (cast_le ((S u).min'_le i (memS.mpr hu)))
      (cast_le ((S v).min'_le i (memS.mpr hv)))).trans
      (le_min (cast_le ((S u).le_max' i (memS.mpr hu))) (cast_le ((S v).le_max' i (memS.mpr hv))))
  · let i : Fin m := max (a u) (a v)
    have hl_eq : max (l u) (l v) = (i.val : ℝ) := by
      rcases le_total (a u) (a v) with huv | hvu
      · rw [max_eq_right (cast_le huv)]; simp only [i, max_eq_right huv]
      · rw [max_eq_left (cast_le hvu)]; simp only [i, max_eq_left hvu]
    rw [hl_eq, le_min_iff] at hle
    exact ⟨i, hpd.inter_subset_of_le (le_max_left _ _) (Fin.le_def.mpr (Nat.cast_le.mp hle.1))
      ⟨memS.mp ((S u).min'_mem (hS u)), memS.mp ((S u).max'_mem (hS u))⟩,
      hpd.inter_subset_of_le (le_max_right _ _) (Fin.le_def.mpr (Nat.cast_le.mp hle.2))
      ⟨memS.mp ((S v).min'_mem (hS v)), memS.mp ((S v).max'_mem (hS v))⟩⟩
/-- When every bag `W i` has `ncard ≤ k`, `(bagCliqueSupergraph W).cliqueNum ≤ k`. -/
theorem cliqueNum_bagCliqueSupergraph_le [Finite V] {G : SimpleGraph V} {m : ℕ}
    {W : Fin m → Set V} {k : ℕ} (hpd : G.IsPathDecomposition W)
    (hcard : ∀ i : Fin m, (W i).ncard ≤ k) : (bagCliqueSupergraph W).cliqueNum ≤ k := by
  have htd : (bagCliqueSupergraph W).IsTreeDecomposition (pathGraph m) W :=
    isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp
      (isPathDecomposition_bagCliqueSupergraph hpd)
  obtain ⟨s, hs⟩ := (bagCliqueSupergraph W).exists_isNClique_cliqueNum
  obtain ⟨i, hsub⟩ := htd.exists_subset_bag_of_isClique s.finite_toSet hs.isClique
  have hle : ((s : Set V)).ncard ≤ (W i).ncard := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, hs.card_eq] at hle; exact hle.trans (hcard i)
/-- Path decompositions with `(W i).ncard ≤ k` admit `φ : V → Fin k` injective on every bag. -/
theorem exists_injOn_bag_coloring_of_isPathDecomposition [Finite V] {G : SimpleGraph V} {m : ℕ}
    {W : Fin m → Set V} {k : ℕ} (hpd : G.IsPathDecomposition W)
    (hcard : ∀ i : Fin m, (W i).ncard ≤ k) : ∃ φ : V → Fin k, ∀ i : Fin m, Set.InjOn φ (W i) := by
  have hchr : (bagCliqueSupergraph W).chromaticNumber ≤ k := by
    rw [(isIntervalGraph_bagCliqueSupergraph hpd).chromaticNumber_eq_cliqueNum]
    exact Nat.cast_le.mpr (cliqueNum_bagCliqueSupergraph_le hpd hcard)
  obtain ⟨C⟩ := chromaticNumber_le_iff_colorable.mp hchr
  exact ⟨C, fun i _ hu _ hv heq ↦ by_contra fun hne ↦ C.valid ⟨hne, i, hu, hv⟩ heq⟩
end Papers.arxiv_2602_24270
