module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Jin, Yuping Gao, "Conflict-free
   chromatic index of bipartite graphs", arXiv:2604.24183, https://arxiv.org/abs/2604.24183.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# $Y$-Dominating Sets and Private Neighbors in Bipartite Graphs

This module formalizes Subsection 2.1 (`\label{subsec:pre}`) of Jin and Gao (`arXiv:2604.24183`),
developing $Y$-dominating sets, minimal $Y$-dominating sets, private neighbor sets, and the
private-neighbor matching lemma (`\label{lem:private-neighbor}`) for bipartite simple graphs
`SimpleGraph.IsBipartiteWith G X Y`.

## Main declarations

- `Papers.arxiv_2604_24183.IsYDominating`: a subset `D ⊆ X` with open neighborhood `N(D) = Y`.
- `Papers.arxiv_2604_24183.IsMinimalYDominating`: a $Y$-dominating set `D` such that `D \ {x}`
  is not $Y$-dominating for every `x ∈ D`.
- `Papers.arxiv_2604_24183.privateNeighborSet`: the set `P(x)` of private neighbors of `x`
  with respect to `D`.
- `Papers.arxiv_2604_24183.isMinimalYDominating_iff_forall_privateNeighborSet_nonempty`,
  `Papers.arxiv_2604_24183.privateNeighborSet_pairwise_disjoint`,
  `Papers.arxiv_2604_24183.exists_isMatching_induce_privateNeighborSet`,
  `Papers.arxiv_2604_24183.exists_isMatching_covering_minimalYDominating`, and
  `Papers.arxiv_2604_24183.lem_private_neighbor`: the three parts of the private-neighbor lemma
  together with an ambient matching covering `D`.

## Source correspondence

- `arxiv.tex`: Subsection `\label{subsec:pre}` (lines 185–209),
  including the definitions of $Y$-dominating set, minimal $Y$-dominating set, and private
  neighbor set $P(x)$, and Lemma `\label{lem:private-neighbor}` (parts (i), (ii), (iii)).
-/

public section

namespace Papers.arxiv_2604_24183

open SimpleGraph

section YDominating

variable {V : Type*}

/-- For a bipartite graph `G` with bipartition `(X, Y)`, a subset `D ⊆ X` is a
**$Y$-dominating set** if its open neighborhood `N(D)` equals `Y`. -/
def IsYDominating (G : SimpleGraph V) (X Y D : Set V) : Prop :=
  D ⊆ X ∧ G.setNeighborSet D = Y

/-- Characterization of `IsYDominating`. -/
@[simp, grind =]
theorem isYDominating_iff (G : SimpleGraph V) (X Y D : Set V) :
    IsYDominating G X Y D ↔ D ⊆ X ∧ G.setNeighborSet D = Y :=
  Iff.rfl

/-- Definitional equality for `IsYDominating`. -/
theorem isYDominating_def (G : SimpleGraph V) (X Y D : Set V) :
    IsYDominating G X Y D = (D ⊆ X ∧ G.setNeighborSet D = Y) :=
  propext (isYDominating_iff G X Y D)

/-- In a bipartite graph `(X, Y)`, a subset `D ⊆ X` is $Y$-dominating iff every vertex in `Y`
is adjacent to at least one vertex in `D`. -/
theorem isYDominating_iff_forall_mem {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) :
    IsYDominating G X Y D ↔ D ⊆ X ∧ ∀ y ∈ Y, ∃ x ∈ D, G.Adj x y := by
  rw [isYDominating_iff]
  refine and_congr_right fun hDX ↦ ⟨fun hN y hy ↦ ?_, fun hall ↦ Set.ext fun y ↦ ?_⟩
  · exact (G.mem_setNeighborSet D y).mp (hN.symm ▸ hy)
  · rw [G.mem_setNeighborSet]
    exact ⟨fun ⟨x, hx, hadj⟩ ↦ hG.mem_of_mem_adj (hDX hx) hadj, hall y⟩

/-- In a bipartite graph `(X, Y)` without isolated vertices, the left part `X` is itself a
$Y$-dominating set. -/
theorem isYDominating_left_of_hasNoIsolatedVertices {G : SimpleGraph V} {X Y : Set V}
    (hG : G.IsBipartiteWith X Y) (hiso : G.HasNoIsolatedVertices) :
    IsYDominating G X Y X := by
  refine (isYDominating_iff_forall_mem hG).mpr ⟨Set.Subset.rfl, fun y hy ↦ ?_⟩
  obtain ⟨x, hadj⟩ := hiso y
  exact ⟨x, hG.mem_of_mem_adj' hy hadj.symm, hadj.symm⟩

/-- A $Y$-dominating set `D` is **minimal** if removing any single vertex `x ∈ D` destroys
the $Y$-dominating property. -/
def IsMinimalYDominating (G : SimpleGraph V) (X Y D : Set V) : Prop :=
  IsYDominating G X Y D ∧ ∀ x ∈ D, ¬ IsYDominating G X Y (D \ {x})

/-- Characterization of `IsMinimalYDominating`. -/
@[simp, grind =]
theorem isMinimalYDominating_iff (G : SimpleGraph V) (X Y D : Set V) :
    IsMinimalYDominating G X Y D ↔
      IsYDominating G X Y D ∧ ∀ x ∈ D, ¬ IsYDominating G X Y (D \ {x}) :=
  Iff.rfl

/-- Definitional equality for `IsMinimalYDominating`. -/
theorem isMinimalYDominating_def (G : SimpleGraph V) (X Y D : Set V) :
    IsMinimalYDominating G X Y D =
      (IsYDominating G X Y D ∧ ∀ x ∈ D, ¬ IsYDominating G X Y (D \ {x})) :=
  propext (isMinimalYDominating_iff G X Y D)

/-- Every $Y$-dominating set `D₀` in a finite graph contains a minimal $Y$-dominating
subset `D`. -/
theorem exists_isMinimalYDominating_of_finite [Finite V] {G : SimpleGraph V} {X Y D₀ : Set V}
    (hD₀ : IsYDominating G X Y D₀) :
    ∃ D ⊆ D₀, IsMinimalYDominating G X Y D := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let candidates : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ IsYDominating G X Y (S : Set V) ∧ (S : Set V) ⊆ D₀
  have hne : candidates.Nonempty := by
    refine ⟨D₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [Set.coe_toFinset] using hD₀
    · simp [Set.coe_toFinset]
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image candidates Finset.card hne
  obtain ⟨_, hS_dom, hS_sub⟩ := Finset.mem_filter.mp hS_mem
  refine ⟨(S : Set V), hS_sub, hS_dom, fun x hx hdel ↦ ?_⟩
  have hxS : x ∈ S := Finset.mem_coe.mp hx
  have hS'_mem : S.erase x ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa [Finset.coe_erase] using hdel
    · rw [Finset.coe_erase]
      exact Set.sdiff_subset.trans hS_sub
  have hle : S.card ≤ (S.erase x).card := hS_min (S.erase x) hS'_mem
  exact Nat.not_lt_of_ge hle (Finset.card_erase_lt_of_mem hxS)

/-- Every finite bipartite graph `(X, Y)` without isolated vertices admits a minimal
$Y$-dominating set. -/
theorem exists_isMinimalYDominating_of_hasNoIsolatedVertices [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hG : G.IsBipartiteWith X Y) (hiso : G.HasNoIsolatedVertices) :
    ∃ D, IsMinimalYDominating G X Y D := by
  obtain ⟨D, _, hmin⟩ :=
    exists_isMinimalYDominating_of_finite (isYDominating_left_of_hasNoIsolatedVertices hG hiso)
  exact ⟨D, hmin⟩

end YDominating

section PrivateNeighbor

variable {V : Type*}

/-- The **private neighbor set** `P(x)` of a vertex `x` with respect to `D` in `G`:
all neighbors `y` of `x` whose neighborhood within `D` is the singleton `{x}`. -/
def privateNeighborSet (G : SimpleGraph V) (D : Set V) (x : V) : Set V :=
  {y ∈ G.neighborSet x | G.neighborSet y ∩ D = {x}}

/-- Membership characterization for `privateNeighborSet`. -/
@[simp, grind =]
theorem mem_privateNeighborSet_iff (G : SimpleGraph V) (D : Set V) (x y : V) :
    y ∈ privateNeighborSet G D x ↔ G.Adj x y ∧ G.neighborSet y ∩ D = {x} :=
  Iff.rfl

/-- Definitional equality for `privateNeighborSet`. -/
theorem privateNeighborSet_def (G : SimpleGraph V) (D : Set V) (x : V) :
    privateNeighborSet G D x = {y ∈ G.neighborSet x | G.neighborSet y ∩ D = {x}} :=
  Set.ext fun y ↦ mem_privateNeighborSet_iff G D x y

/-- If `y` is a private neighbor of `x` with respect to `D`, then `x ∈ D`. -/
theorem mem_of_mem_privateNeighborSet {G : SimpleGraph V} {D : Set V} {x y : V}
    (hy : y ∈ privateNeighborSet G D x) : x ∈ D := by
  have hx : x ∈ G.neighborSet y ∩ D := by
    rw [((mem_privateNeighborSet_iff G D x y).mp hy).2]
    exact Set.mem_singleton x
  exact hx.2

/-- Elementwise adjacency characterization of private neighbors for `x ∈ D`. -/
theorem mem_privateNeighborSet_iff_adj_forall (G : SimpleGraph V) {D : Set V} {x : V}
    (hx : x ∈ D) (y : V) :
    y ∈ privateNeighborSet G D x ↔ G.Adj x y ∧ ∀ x' ∈ D, G.Adj y x' ↔ x' = x := by
  rw [mem_privateNeighborSet_iff]
  refine and_congr_right fun hadj ↦ ⟨fun hinter x' hx' ↦ ?_, fun hall ↦ Set.ext fun x' ↦ ?_⟩
  · have hmem : x' ∈ G.neighborSet y ∩ D ↔ x' ∈ ({x} : Set V) := by rw [hinter]
    simpa [hx'] using hmem
  · simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hadj', hx'⟩ ↦ (hall x' hx').mp hadj',
      fun hx' ↦ ⟨hx' ▸ hadj.symm, hx' ▸ hx⟩⟩

/-- In a bipartite graph `(X, Y)`, every private neighbor of `x ∈ D ⊆ X` lies in `Y`. -/
theorem privateNeighborSet_subset_right {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hDX : D ⊆ X) {x : V} (hx : x ∈ D) :
    privateNeighborSet G D x ⊆ Y := by
  intro y hy
  exact hG.mem_of_mem_adj (hDX hx) ((mem_privateNeighborSet_iff G D x y).mp hy).1

/-- Part (i) of the private-neighbor lemma (`\label{lem:private-neighbor}`):
a $Y$-dominating set `D` is minimal iff every `x ∈ D` has at least one private neighbor. -/
theorem isMinimalYDominating_iff_forall_privateNeighborSet_nonempty {G : SimpleGraph V}
    {X Y D : Set V} (hG : G.IsBipartiteWith X Y) (hD : IsYDominating G X Y D) :
    IsMinimalYDominating G X Y D ↔ ∀ x ∈ D, (privateNeighborSet G D x).Nonempty := by
  obtain ⟨hDX, hND⟩ := (isYDominating_iff G X Y D).mp hD
  rw [isMinimalYDominating_iff]
  refine ⟨fun ⟨_, hmin⟩ x hx ↦ ?_, fun hpriv ↦ ⟨hD, fun x hx hdel ↦ ?_⟩⟩
  · have hnot : G.setNeighborSet (D \ {x}) ≠ Y := fun heq ↦
      hmin x hx ((isYDominating_iff G X Y (D \ {x})).mpr ⟨Set.sdiff_subset.trans hDX, heq⟩)
    have hsub : G.setNeighborSet (D \ {x}) ⊆ Y := by
      rw [← hND]
      intro y hy
      obtain ⟨x', hx', hadj⟩ := (G.mem_setNeighborSet (D \ {x}) y).mp hy
      exact (G.mem_setNeighborSet D y).mpr ⟨x', hx'.1, hadj⟩
    obtain ⟨y, hyY, hy_not⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne hsub hnot)
    obtain ⟨x₀, hx₀D, hadj₀⟩ := (G.mem_setNeighborSet D y).mp (hND.symm ▸ hyY)
    have hx₀_eq : x₀ = x := by
      by_contra hne
      exact hy_not ((G.mem_setNeighborSet (D \ {x}) y).mpr ⟨x₀, ⟨hx₀D, hne⟩, hadj₀⟩)
    subst hx₀_eq
    refine ⟨y, (mem_privateNeighborSet_iff_adj_forall G hx₀D y).mpr ⟨hadj₀, fun x' hx'D ↦ ?_⟩⟩
    refine ⟨fun hadj' ↦ ?_, fun hx' ↦ hx' ▸ hadj₀.symm⟩
    by_contra hne
    exact hy_not ((G.mem_setNeighborSet (D \ {x₀}) y).mpr ⟨x', ⟨hx'D, hne⟩, hadj'.symm⟩)
  · obtain ⟨y, hy⟩ := hpriv x hx
    obtain ⟨hadj, hall⟩ := (mem_privateNeighborSet_iff_adj_forall G hx y).mp hy
    have hyY : y ∈ Y := hG.mem_of_mem_adj (hDX hx) hadj
    obtain ⟨_, hNdel⟩ := (isYDominating_iff G X Y (D \ {x})).mp hdel
    obtain ⟨x', hx'del, hadj'⟩ := (G.mem_setNeighborSet (D \ {x}) y).mp (hNdel.symm ▸ hyY)
    exact hx'del.2 ((hall x' hx'del.1).mp hadj'.symm)

/-- Part (ii) of the private-neighbor lemma (`\label{lem:private-neighbor}`):
if `D` is a minimal $Y$-dominating set, then `{P(x) : x ∈ D}` consists of nonempty, pairwise
disjoint subsets of `Y`. -/
theorem privateNeighborSet_pairwise_disjoint {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hmin : IsMinimalYDominating G X Y D) :
    (∀ x ∈ D, (privateNeighborSet G D x).Nonempty ∧ privateNeighborSet G D x ⊆ Y) ∧
      D.PairwiseDisjoint (privateNeighborSet G D) := by
  have hne := (isMinimalYDominating_iff_forall_privateNeighborSet_nonempty hG hmin.1).mp hmin
  have hDX : D ⊆ X := ((isYDominating_iff G X Y D).mp hmin.1).1
  refine ⟨fun x hx ↦ ⟨hne x hx, privateNeighborSet_subset_right hG hDX hx⟩, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hne₁₂
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  obtain ⟨hadj₁, hinter₁⟩ := (mem_privateNeighborSet_iff G D x₁ y).mp hy₁
  obtain ⟨_, hinter₂⟩ := (mem_privateNeighborSet_iff G D x₂ y).mp hy₂
  have hx₁_mem : x₁ ∈ G.neighborSet y ∩ D := ⟨hadj₁.symm, hx₁⟩
  rw [hinter₂, Set.mem_singleton_iff] at hx₁_mem
  exact hne₁₂ hx₁_mem

/-- Ambient matching covering `D` built from private neighbors of a minimal $Y$-dominating set. -/
theorem exists_isMatching_covering_minimalYDominating {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hmin : IsMinimalYDominating G X Y D) :
    ∃ M : G.Subgraph,
      M.IsMatching ∧
      D ⊆ M.verts ∧
      M.verts ⊆ D ∪ ⋃ x ∈ D, privateNeighborSet G D x ∧
      ∀ ⦃x y : V⦄, M.Adj x y →
        (x ∈ D ∧ y ∈ privateNeighborSet G D x) ∨ (y ∈ D ∧ x ∈ privateNeighborSet G D y) := by
  obtain ⟨hprops, hdisj⟩ := privateNeighborSet_pairwise_disjoint hG hmin
  have hDX : D ⊆ X := ((isYDominating_iff G X Y D).mp hmin.1).1
  choose p hp using fun u : D ↦ (hprops u.1 u.2).1
  have hp_inj : Function.Injective p := by
    intro u v huv
    by_contra hne
    have hne_val : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
    have hmem : p u ∈ privateNeighborSet G D u.1 ∩ privateNeighborSet G D v.1 :=
      ⟨hp u, huv ▸ hp v⟩
    exact Set.disjoint_left.mp (hdisj u.2 v.2 hne_val) hmem.1 hmem.2
  have hp_not_mem_D : ∀ u : D, p u ∉ D := by
    intro u hmem
    have hpY : p u ∈ Y := (hprops u.1 u.2).2 (hp u)
    exact Set.disjoint_left.mp hG.disjoint (hDX hmem) hpY
  let M : G.Subgraph := {
    verts := D ∪ Set.range p
    Adj := fun u v ↦ (∃ hu : u ∈ D, p ⟨u, hu⟩ = v) ∨ (∃ hv : v ∈ D, p ⟨v, hv⟩ = u)
    adj_sub := by
      rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact ((mem_privateNeighborSet_iff G D u (p ⟨u, hu⟩)).mp (hp ⟨u, hu⟩)).1
      · exact (((mem_privateNeighborSet_iff G D v (p ⟨v, hv⟩)).mp (hp ⟨v, hv⟩)).1).symm
    edge_vert := by
      rintro u v (⟨hu, _⟩ | ⟨hv, rfl⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨⟨v, hv⟩, rfl⟩
    symm := by
      refine ⟨fun u v h ↦ ?_⟩
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu with huD | ⟨w, rfl⟩
    · refine ⟨p ⟨u, huD⟩, Or.inl ⟨huD, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hyD, hyp⟩)
      · rfl
      · exact False.elim (hp_not_mem_D ⟨y, hyD⟩ (hyp ▸ huD))
    · refine ⟨w.1, Or.inr ⟨w.2, rfl⟩, ?_⟩
      rintro y (⟨huD, _⟩ | ⟨hyD, hyp⟩)
      · exact False.elim (hp_not_mem_D w huD)
      · exact congrArg Subtype.val (hp_inj hyp)
  · intro x hx
    exact Or.inl hx
  · rintro z (hzD | ⟨u, rfl⟩)
    · exact Or.inl hzD
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨u.1, u.2, hp u⟩)
  · rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact Or.inl ⟨hx, hp ⟨x, hx⟩⟩
    · exact Or.inr ⟨hy, hp ⟨y, hy⟩⟩

/-- Part (iii) of the private-neighbor lemma (`\label{lem:private-neighbor}`):
if `D` is minimal and `P = ⋃ x ∈ D, P(x)`, then `G[D ∪ P]` admits a matching covering `D`. -/
theorem exists_isMatching_induce_privateNeighborSet {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hmin : IsMinimalYDominating G X Y D) :
    let P := ⋃ x ∈ D, privateNeighborSet G D x
    ∃ M : (G.induce (D ∪ P)).Subgraph,
      M.IsMatching ∧ ∀ x ∈ D, ∃ hx : x ∈ D ∪ P, ⟨x, hx⟩ ∈ M.verts := by
  intro P
  obtain ⟨M₀, hM₀_match, hD_sub, hM₀_sub, _⟩ :=
    exists_isMatching_covering_minimalYDominating hG hmin
  let M : (G.induce (D ∪ P)).Subgraph := {
    verts := {u : (D ∪ P : Set V) | u.1 ∈ M₀.verts}
    Adj := fun u v ↦ M₀.Adj u.1 v.1
    adj_sub := fun hadj ↦ M₀.adj_sub hadj
    edge_vert := fun hadj ↦ M₀.edge_vert hadj
    symm := ⟨fun _ _ hadj ↦ hadj.symm⟩
  }
  refine ⟨M, ?_, fun x hx ↦ ⟨Or.inl hx, hD_sub hx⟩⟩
  intro u hu
  obtain ⟨w, hw_adj, hw_uniq⟩ := hM₀_match hu
  have hw_mem : w ∈ D ∪ P := hM₀_sub (M₀.edge_vert hw_adj.symm)
  refine ⟨⟨w, hw_mem⟩, hw_adj, fun y hy ↦ Subtype.ext (hw_uniq y.1 hy)⟩

/-- Combined private-neighbor characterization and matching existence for a $Y$-dominating set `D`
in a bipartite graph `(X, Y)`: (i) `D` is minimal if and only if every `x ∈ D` has a nonempty
private neighbor set `P(x)`; (ii) if `D` is minimal, `{P(x) : x ∈ D}` consists of nonempty,
pairwise disjoint subsets of `Y`; and (iii) if `D` is minimal and `P = ⋃ x ∈ D, P(x)`, then
`G[D ∪ P]` admits a matching covering `D`. -/
theorem lem_private_neighbor {G : SimpleGraph V} {X Y D : Set V}
    (hG : G.IsBipartiteWith X Y) (hD : IsYDominating G X Y D) :
    (IsMinimalYDominating G X Y D ↔
      ∀ x ∈ D, (privateNeighborSet G D x).Nonempty) ∧
    (IsMinimalYDominating G X Y D →
      (∀ x ∈ D, (privateNeighborSet G D x).Nonempty ∧ privateNeighborSet G D x ⊆ Y) ∧
        D.PairwiseDisjoint (privateNeighborSet G D)) ∧
    (IsMinimalYDominating G X Y D →
      let P := ⋃ x ∈ D, privateNeighborSet G D x
      ∃ M : (G.induce (D ∪ P)).Subgraph,
        M.IsMatching ∧ ∀ x ∈ D, ∃ hx : x ∈ D ∪ P, ⟨x, hx⟩ ∈ M.verts) :=
  ⟨isMinimalYDominating_iff_forall_privateNeighborSet_nonempty hG hD,
    privateNeighborSet_pairwise_disjoint hG,
    exists_isMatching_induce_privateNeighborSet hG⟩

end PrivateNeighbor

end Papers.arxiv_2604_24183
