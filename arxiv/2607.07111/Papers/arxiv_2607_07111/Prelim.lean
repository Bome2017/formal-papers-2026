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

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessMenger
public import PaperLib.Combinatorics.GraphMinor.TorsoGluing
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

/-!
# Preliminaries for the Coarse Block-Cut Tree Theorem

This module formalizes the graph-theoretic preliminaries from Section 2 of *A coarse block-cut
tree theorem* (`arXiv:2607.07111v1`) on top of canonical `SimpleGraph.Separates`,
`SimpleGraph.IsTreeDecomposition`, and `SimpleGraph.adhesionSet` carriers:

1. **Vertex separation bridges**: `Papers.arxiv_2607_07111.separates_iff_forall_walk` and
   `Papers.arxiv_2607_07111.separates_nonempty_of_connected` for `SimpleGraph.Separates`.
2. **Distances, neighborhoods, and weak diameter**: `Papers.arxiv_2607_07111.distToSet`,
   `Papers.arxiv_2607_07111.distSets`, `Papers.arxiv_2607_07111.openNeighborSet`,
   `Papers.arxiv_2607_07111.closedBallSet`, `Papers.arxiv_2607_07111.weakEdiam`, and
   `Papers.arxiv_2607_07111.weakDiam`.
3. **$\mathsf{BFS}$-layering**: `Papers.arxiv_2607_07111.bfsLayer`, establishing layer
   decomposition, predecessor adjacency, and unit layer step bounds across edges.

## Main declarations

* `Papers.arxiv_2607_07111.separates_iff_forall_walk`,
  `Papers.arxiv_2607_07111.separates_nonempty_of_connected`.
* `Papers.arxiv_2607_07111.distToSet`, `Papers.arxiv_2607_07111.distSets`,
  `Papers.arxiv_2607_07111.openNeighborSet`, `Papers.arxiv_2607_07111.closedBallSet`,
  `Papers.arxiv_2607_07111.weakEdiam`, `Papers.arxiv_2607_07111.weakDiam`.
* `Papers.arxiv_2607_07111.bfsLayer`, `Papers.arxiv_2607_07111.exists_adj_prev_bfsLayer`,
  `Papers.arxiv_2607_07111.bfsLayer_adj_abs_diff_le_one`,
  `Papers.arxiv_2607_07111.iUnion_bfsLayer_eq_univ`.

## Source correspondence

Corresponds to `prelim.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07111

open SimpleGraph

/-! ### 1. Vertex Separation in `G - S` -/

section Separation

variable {V : Type*}

/-- `S` separates `u` and `v` in `G` (`G.Separates S u v`) if and only if `u, v ∉ S` and every
`u`–`v` walk in `G` meets `S`. -/
theorem separates_iff_forall_walk {G : SimpleGraph V} {S : Set V} {u v : V} :
    G.Separates S u v ↔ u ∉ S ∧ v ∉ S ∧ ∀ p : G.Walk u v, ∃ w ∈ p.support, w ∈ S := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.exists_mem_support⟩,
    fun ⟨hu, hv, hall⟩ ↦ ⟨hu, hv, fun ⟨q⟩ ↦ ?_⟩⟩
  let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  obtain ⟨w, hw, hwS⟩ := hall (q.map ι)
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨z, _, rfl⟩ := hw
  exact z.2 hwS

/-- In a connected graph `G`, any vertex subset `S` separating `u` from `v` is nonempty. -/
theorem separates_nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} {u v : V} (h : G.Separates S u v) : S.Nonempty := by
  obtain ⟨p⟩ := hconn u v
  obtain ⟨w, _, hwS⟩ := h.exists_mem_support p
  exact ⟨w, hwS⟩

end Separation

/-! ### 2. Set Distances, Neighborhoods, and Weak Diameter -/

section MetricAndDiameter

variable {V : Type*}

/-- Natural-number distance from vertex `x` to vertex set `S` (`(G.edistToSet x S).toNat`). -/
noncomputable def distToSet (G : SimpleGraph V) (x : V) (S : Set V) : ℕ :=
  (G.edistToSet x S).toNat

/-- Definitional expansion of `distToSet`. -/
lemma distToSet_def (G : SimpleGraph V) (x : V) (S : Set V) :
    distToSet G x S = (G.edistToSet x S).toNat := rfl

/-- Natural-number distance between vertex sets `A` and `B` (`(G.edistSets A B).toNat`). -/
noncomputable def distSets (G : SimpleGraph V) (A B : Set V) : ℕ :=
  (G.edistSets A B).toNat

/-- Definitional expansion of `distSets`. -/
lemma distSets_def (G : SimpleGraph V) (A B : Set V) :
    distSets G A B = (G.edistSets A B).toNat := rfl

/-- Strict lower bound on `G.edistToSet x S` in terms of pointwise distances to elements of `S`. -/
theorem lt_edistToSet_iff_forall {G : SimpleGraph V} {x : V} {S : Set V} {k : ℕ} :
    (k : ℕ∞) < G.edistToSet x S ↔ ∀ s ∈ S, (k : ℕ∞) < G.edist x s := by
  have hcast : ∀ a : ℕ∞, (k : ℕ∞) < a ↔ ((k + 1 : ℕ) : ℕ∞) ≤ a := by
    intro a
    cases a with
    | top => simp
    | coe m => exact Nat.cast_lt.trans (Nat.succ_le_iff.symm.trans Nat.cast_le.symm)
  rw [hcast, le_edistToSet_iff]
  exact forall₂_congr fun s _ ↦ (hcast (G.edist x s)).symm

/-- Strict lower bound on `G.edistSets A B` in terms of pointwise distances. -/
theorem lt_edistSets_iff_forall {G : SimpleGraph V} {A B : Set V} {k : ℕ} :
    (k : ℕ∞) < G.edistSets A B ↔ ∀ a ∈ A, ∀ b ∈ B, (k : ℕ∞) < G.edist a b := by
  have hcast : ∀ a : ℕ∞, (k : ℕ∞) < a ↔ ((k + 1 : ℕ) : ℕ∞) ≤ a := by
    intro a
    cases a with
    | top => simp
    | coe m => exact Nat.cast_lt.trans (Nat.succ_le_iff.symm.trans Nat.cast_le.symm)
  rw [hcast, le_edistSets_iff]
  exact forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ (hcast (G.edist a b)).symm

private lemma connected_edist_ne_top {G : SimpleGraph V} (hconn : G.Connected) (x y : V) :
    G.edist x y ≠ ⊤ := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist x y
  rw [← hp]
  exact ENat.natCast_ne_top p.length

/-- In a connected graph, `G.edistToSet x S ≠ ⊤` whenever `S.Nonempty`. -/
lemma edistToSet_ne_top_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (x : V) {S : Set V} (hS : S.Nonempty) : G.edistToSet x S ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hS
  exact ne_top_of_le_ne_top (connected_edist_ne_top hconn x y) (edistToSet_le_of_mem hy)

/-- In a connected graph, `(distToSet G x S : ℕ∞) = G.edistToSet x S` whenever `S.Nonempty`. -/
lemma coe_distToSet_eq_edistToSet {G : SimpleGraph V} (hconn : G.Connected)
    (x : V) {S : Set V} (hS : S.Nonempty) :
    (distToSet G x S : ℕ∞) = G.edistToSet x S :=
  ENat.natCast_toNat (edistToSet_ne_top_of_connected hconn x hS)

/-- Equivalence between strict `ℕ` and `ℕ∞` lower bounds on `distToSet` when `S.Nonempty`. -/
theorem lt_distToSet_iff_edistToSet {G : SimpleGraph V} (hconn : G.Connected)
    (x : V) {S : Set V} (hS : S.Nonempty) {k : ℕ} :
    k < distToSet G x S ↔ (k : ℕ∞) < G.edistToSet x S := by
  rw [← Nat.cast_lt (α := ℕ∞), coe_distToSet_eq_edistToSet hconn x hS]

/-- In a connected graph, `G.edistSets A B ≠ ⊤` whenever `A.Nonempty` and `B.Nonempty`. -/
lemma edistSets_ne_top_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) : G.edistSets A B ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ne_top_of_le_ne_top (connected_edist_ne_top hconn a b)
    (iInf₂_le_of_le a ha (iInf₂_le b hb))

/-- In a connected graph, `(distSets G A B : ℕ∞) = G.edistSets A B` whenever `A, B` are nonempty.
-/
lemma coe_distSets_eq_edistSets {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    (distSets G A B : ℕ∞) = G.edistSets A B :=
  ENat.natCast_toNat (edistSets_ne_top_of_connected hconn hA hB)

/-- Equivalence between strict `ℕ` and `ℕ∞` lower bounds on `distSets` for nonempty sets. -/
theorem lt_distSets_iff_edistSets {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ} :
    k < distSets G A B ↔ (k : ℕ∞) < G.edistSets A B := by
  rw [← Nat.cast_lt (α := ℕ∞), coe_distSets_eq_edistSets hconn hA hB]

/-- Strict lower bound on `G.edistSets S {u, v}` splits into strict lower bounds from `u` and
`v`. -/
theorem lt_edistSets_pair_iff {G : SimpleGraph V} {S : Set V} {u v : V} {k : ℕ} :
    (k : ℕ∞) < G.edistSets S {u, v} ↔
      (k : ℕ∞) < G.edistToSet u S ∧ (k : ℕ∞) < G.edistToSet v S := by
  simp only [lt_edistSets_iff_forall, lt_edistToSet_iff_forall, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨fun s hs ↦ edist_comm (u := u) (v := s) ▸ h s hs u (Or.inl rfl),
      fun s hs ↦ edist_comm (u := v) (v := s) ▸ h s hs v (Or.inr rfl)⟩
  · rintro ⟨hu, hv⟩ s hs x (rfl | rfl)
    · exact edist_comm (u := s) (v := x) ▸ hu s hs
    · exact edist_comm (u := s) (v := x) ▸ hv s hs

/-- The open neighborhood `N(A) = (⋃ u ∈ A, N(u)) \ A` of a vertex subset `A ⊆ V`. -/
def openNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  (⋃ u ∈ A, G.neighborSet u) \ A

/-- Definitional expansion of `openNeighborSet`. -/
lemma openNeighborSet_def (G : SimpleGraph V) (A : Set V) :
    openNeighborSet G A = (⋃ u ∈ A, G.neighborSet u) \ A := rfl

/-- Membership characterization of `openNeighborSet`. -/
@[simp, grind =]
lemma mem_openNeighborSet_iff {G : SimpleGraph V} {A : Set V} {v : V} :
    v ∈ openNeighborSet G A ↔ (∃ u ∈ A, G.Adj u v) ∧ v ∉ A := by
  simp [openNeighborSet]

/-- The distance-`d` closed neighborhood `N^d[A] = ⋃ v ∈ A, N^d[v]` of a vertex subset `A ⊆ V`.
-/
def closedBallSet (G : SimpleGraph V) (A : Set V) (d : ℕ) : Set V :=
  ⋃ v ∈ A, G.metricBall v d

/-- Definitional expansion of `closedBallSet`. -/
lemma closedBallSet_def (G : SimpleGraph V) (A : Set V) (d : ℕ) :
    closedBallSet G A d = ⋃ v ∈ A, G.metricBall v d := rfl

/-- Membership characterization of `closedBallSet`. -/
@[simp, grind =]
lemma mem_closedBallSet_iff {G : SimpleGraph V} {A : Set V} {d : ℕ} {u : V} :
    u ∈ closedBallSet G A d ↔ ∃ v ∈ A, G.edist v u ≤ d := by
  simp [closedBallSet]

/-- Closed `d`-neighborhood of a singleton `{v}` equals `G.metricBall v d`. -/
@[simp]
lemma closedBallSet_singleton (G : SimpleGraph V) (v : V) (d : ℕ) :
    closedBallSet G {v} d = G.metricBall v d := by
  ext u
  simp

/-- The extended weak diameter `⨆ u ∈ S, ⨆ v ∈ S, G.edist u v` of `S ⊆ V` in `G`. -/
noncomputable def weakEdiam (G : SimpleGraph V) (S : Set V) : ℕ∞ :=
  ⨆ u ∈ S, ⨆ v ∈ S, G.edist u v

/-- Definitional expansion of `weakEdiam`. -/
lemma weakEdiam_def (G : SimpleGraph V) (S : Set V) :
    weakEdiam G S = ⨆ u ∈ S, ⨆ v ∈ S, G.edist u v := rfl

/-- Upper-bound characterization of `weakEdiam`. -/
@[simp, grind =]
lemma weakEdiam_le_iff {G : SimpleGraph V} {S : Set V} {d : ℕ∞} :
    weakEdiam G S ≤ d ↔ ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≤ d := by
  simp [weakEdiam]

/-- The `ℕ`-valued weak diameter `(weakEdiam G S).toNat` of `S ⊆ V` in `G`. -/
noncomputable def weakDiam (G : SimpleGraph V) (S : Set V) : ℕ :=
  (weakEdiam G S).toNat

/-- Definitional expansion of `weakDiam`. -/
lemma weakDiam_def (G : SimpleGraph V) (S : Set V) :
    weakDiam G S = (weakEdiam G S).toNat := rfl

/-- The empty set has extended weak diameter `0`. -/
@[simp]
lemma weakEdiam_empty (G : SimpleGraph V) : weakEdiam G ∅ = 0 := by
  simp [weakEdiam]

/-- Any singleton has extended weak diameter `0`. -/
@[simp]
lemma weakEdiam_singleton (G : SimpleGraph V) (v : V) : weakEdiam G {v} = 0 := by
  simp [weakEdiam]

/-- Extended weak diameter is monotone under set inclusion. -/
theorem weakEdiam_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    weakEdiam G S ≤ weakEdiam G T :=
  weakEdiam_le_iff.mpr fun _ hu _ hv ↦
    le_iSup₂_of_le _ (hST hu) (le_iSup₂_of_le _ (hST hv) le_rfl)

/-- On a connected graph, any finite subset `S` has finite `weakEdiam`. -/
lemma weakEdiam_ne_top_of_connected_finite {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Finite) : weakEdiam G S ≠ ⊤ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · let Fs : Finset V := hS.toFinset
    have hFs : Fs.Nonempty := hS.toFinset_nonempty.mpr hne
    obtain ⟨u, hu, hu_max⟩ := Fs.exists_max_image (fun x ↦ ⨆ y ∈ S, G.edist x y) hFs
    obtain ⟨v, hv, hv_max⟩ := Fs.exists_max_image (fun y ↦ G.edist u y) hFs
    have hinner : (⨆ y ∈ S, G.edist u y) ≤ G.edist u v :=
      iSup₂_le fun y hy ↦ hv_max y (hS.mem_toFinset.mpr hy)
    have houter : weakEdiam G S ≤ G.edist u v :=
      (weakEdiam_le_iff.mpr fun x hx y hy ↦
        (le_iSup₂_of_le y hy le_rfl).trans (hu_max x (hS.mem_toFinset.mpr hx))).trans hinner
    exact ne_top_of_le_ne_top (connected_edist_ne_top hconn u v) houter

/-- On a connected graph, `(weakDiam G S : ℕ∞) = weakEdiam G S` for finite `S`. -/
lemma coe_weakDiam_eq_weakEdiam {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Finite) : (weakDiam G S : ℕ∞) = weakEdiam G S :=
  ENat.natCast_toNat (weakEdiam_ne_top_of_connected_finite hconn hS)

/-- On a connected graph, `weakDiam G S ≤ d ↔ weakEdiam G S ≤ d` for finite `S`. -/
theorem weakDiam_le_iff_weakEdiam {G : SimpleGraph V} (hconn : G.Connected)
    {S : Set V} (hS : S.Finite) {d : ℕ} :
    weakDiam G S ≤ d ↔ weakEdiam G S ≤ d := by
  rw [← Nat.cast_le (α := ℕ∞), coe_weakDiam_eq_weakEdiam hconn hS]

end MetricAndDiameter

/-! ### 3. $\mathsf{BFS}$-Layering -/

section BfsLayering

variable {V : Type*}

/-- The `i`-th $\mathsf{BFS}$ layer `L_i = {u ∈ V | G.edistToSet u A = i}` of `G` from `A`. -/
def bfsLayer (G : SimpleGraph V) (A : Set V) (i : ℕ) : Set V :=
  {u : V | G.edistToSet u A = i}

/-- Definitional expansion of `bfsLayer`. -/
lemma bfsLayer_def (G : SimpleGraph V) (A : Set V) (i : ℕ) :
    bfsLayer G A i = {u : V | G.edistToSet u A = i} := rfl

/-- Membership characterization of `bfsLayer`. -/
@[simp, grind =]
lemma mem_bfsLayer_iff {G : SimpleGraph V} {A : Set V} {i : ℕ} {u : V} :
    u ∈ bfsLayer G A i ↔ G.edistToSet u A = i := Iff.rfl

/-- Layer `0` of the $\mathsf{BFS}$-layering from `A` equals `A`. -/
@[simp]
lemma bfsLayer_zero (G : SimpleGraph V) (A : Set V) : bfsLayer G A 0 = A := by
  ext u
  simp only [mem_bfsLayer_iff, Nat.cast_zero]
  constructor
  · intro h
    by_contra hu
    have h1 : (1 : ℕ∞) ≤ G.edistToSet u A := le_edistToSet_iff.mpr fun y hy ↦
      Order.one_le_iff_pos.mpr (G.edist_pos_of_ne (fun heq ↦ hu (heq ▸ hy)))
    rw [h] at h1
    exact absurd h1 (by decide)
  · intro hu
    exact nonpos_iff_eq_zero.mp
      ((edistToSet_le_of_mem (G := G) (x := u) (y := u) hu).trans_eq G.edist_self)

/-- Distinct $\mathsf{BFS}$ layers are pairwise disjoint. -/
theorem bfsLayer_disjoint (G : SimpleGraph V) (A : Set V) :
    Pairwise fun i j ↦ Disjoint (bfsLayer G A i) (bfsLayer G A j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  rw [mem_bfsLayer_iff] at hui huj
  exact hij (Nat.cast_injective (hui.symm.trans huj))

private lemma exists_mem_edist_le_of_edistToSet_eq {G : SimpleGraph V} {u : V} {A : Set V}
    {m : ℕ} (h : G.edistToSet u A = m) : ∃ y ∈ A, G.edist u y ≤ m := by
  by_contra hno
  push Not at hno
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ G.edistToSet u A := le_edistToSet_iff.mpr fun y hy ↦ by
    have hlt := hno y hy
    cases huy : G.edist u y with
    | top => exact le_top
    | coe k =>
      rw [huy] at hlt
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
  have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ m := h ▸ h1
  exact absurd (Nat.cast_le.mp h2) (Nat.not_succ_le_self m)

private lemma exists_adj_of_edist_eq_succ {G : SimpleGraph V} {u y : V} {m : ℕ}
    (h : G.edist u y = ((m + 1 : ℕ) : ℕ∞)) : ∃ v : V, G.Adj u v ∧ G.edist v y = m := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  cases p with
  | nil => simp at hp
  | @cons _ v _ hadj q =>
    rw [Walk.length_cons] at hp
    have hqm : q.length = m := by omega
    have hvy_le : G.edist v y ≤ m := hqm ▸ q.edist_le
    have huy_le : G.edist u y ≤ G.edist v y + 1 := calc
      G.edist u y ≤ G.edist u v + G.edist v y := G.edist_triangle
      _ = 1 + G.edist v y := by rw [edist_eq_one_iff_adj.mpr hadj]
      _ = G.edist v y + 1 := add_comm _ _
    have hm_le : (m : ℕ∞) ≤ G.edist v y := by
      cases hvy : G.edist v y with
      | top => exact le_top
      | coe k =>
        have h' : ((m + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := calc
          ((m + 1 : ℕ) : ℕ∞) = G.edist u y := h.symm
          _ ≤ G.edist v y + 1 := huy_le
          _ = (k : ℕ∞) + 1 := by rw [hvy]
          _ = ((k + 1 : ℕ) : ℕ∞) := (Nat.cast_add k 1).symm
        exact Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp (Nat.cast_le.mp h'))
    exact ⟨v, hadj, le_antisymm hvy_le hm_le⟩

/-- Every vertex in layer `i + 1` is adjacent to at least one vertex in layer `i`. -/
theorem exists_adj_prev_bfsLayer {G : SimpleGraph V} {A : Set V} {i : ℕ} {u : V}
    (hu : u ∈ bfsLayer G A (i + 1)) : ∃ v ∈ bfsLayer G A i, G.Adj u v := by
  rw [mem_bfsLayer_iff] at hu
  obtain ⟨y, hyA, hy_le⟩ := exists_mem_edist_le_of_edistToSet_eq hu
  have huy : G.edist u y = ((i + 1 : ℕ) : ℕ∞) :=
    le_antisymm hy_le (hu ▸ edistToSet_le_of_mem hyA)
  obtain ⟨v, hadj, hvy⟩ := exists_adj_of_edist_eq_succ huy
  refine ⟨v, mem_bfsLayer_iff.mpr (le_antisymm (hvy ▸ edistToSet_le_of_mem hyA) ?_), hadj⟩
  rw [le_edistToSet_iff]
  intro z hzA
  by_contra hlt
  push Not at hlt
  have huv_le : G.edist u z ≤ 1 + G.edist v z := calc
    G.edist u z ≤ G.edist u v + G.edist v z := G.edist_triangle
    _ = 1 + G.edist v z := by rw [edist_eq_one_iff_adj.mpr hadj]
  have huz_le : G.edist u z ≤ i := by
    cases hvz : G.edist v z with
    | top => rw [hvz] at hlt; exact absurd hlt not_top_lt
    | coe k =>
      rw [hvz] at huv_le hlt
      have hk : k < i := Nat.cast_lt.mp hlt
      have h1k : (1 : ℕ∞) + k = ((k + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
      exact huv_le.trans (h1k ▸ Nat.cast_le.mpr hk)
  have hbad : ((i + 1 : ℕ) : ℕ∞) ≤ i := hu ▸ (edistToSet_le_of_mem hzA).trans huz_le
  exact absurd (Nat.cast_le.mp hbad) (Nat.not_succ_le_self i)

/-- If `u ∈ L_i` and `v ∈ L_j` are adjacent in `G`, then `|i - j| ≤ 1`. -/
theorem bfsLayer_adj_abs_diff_le_one {G : SimpleGraph V} {A : Set V} {i j : ℕ} {u v : V}
    (hadj : G.Adj u v) (hu : u ∈ bfsLayer G A i) (hv : v ∈ bfsLayer G A j) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [mem_bfsLayer_iff] at hu hv
  have hstep : ∀ {a b : V} {m n : ℕ}, G.Adj a b → G.edistToSet a A = m →
      G.edistToSet b A = n → m ≤ n + 1 := by
    intro a b m n hab ha hb
    obtain ⟨y, hyA, hy_le⟩ := exists_mem_edist_le_of_edistToSet_eq hb
    have hay : G.edist a y ≤ ((n + 1 : ℕ) : ℕ∞) := calc
      G.edist a y ≤ G.edist a b + G.edist b y := G.edist_triangle
      _ ≤ 1 + (n : ℕ∞) := add_le_add (le_of_eq (edist_eq_one_iff_adj.mpr hab)) hy_le
      _ = ((n + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact Nat.cast_le.mp (ha ▸ (edistToSet_le_of_mem hyA).trans hay)
  exact ⟨hstep hadj hu hv, hstep hadj.symm hv hu⟩

/-- Layer `i + 1` equals `N^{i+1}[A] \ N^i[A]`. -/
theorem bfsLayer_eq_closedBallSet_sdiff (G : SimpleGraph V) (A : Set V)
    (i : ℕ) : bfsLayer G A (i + 1) = closedBallSet G A (i + 1) \ closedBallSet G A i := by
  ext u
  simp only [mem_bfsLayer_iff, Set.mem_sdiff, mem_closedBallSet_iff, not_exists, not_and, not_le]
  constructor
  · intro hu
    obtain ⟨y, hyA, hy_le⟩ := exists_mem_edist_le_of_edistToSet_eq hu
    refine ⟨⟨y, hyA, edist_comm (u := y) (v := u) ▸ hy_le⟩, fun z hzA ↦ ?_⟩
    rw [edist_comm]
    exact lt_edistToSet_iff_forall.mp (hu ▸ Nat.cast_lt.mpr (Nat.lt_succ_self i)) z hzA
  · rintro ⟨⟨y, hyA, hy_le⟩, hgt⟩
    have h1 : G.edistToSet u A ≤ ((i + 1 : ℕ) : ℕ∞) :=
      (edistToSet_le_of_mem hyA).trans (edist_comm (u := y) (v := u) ▸ hy_le)
    have h2 : ((i + 1 : ℕ) : ℕ∞) ≤ G.edistToSet u A :=
      le_edistToSet_iff.mpr fun z hzA ↦ by
        have hlt := edist_comm (u := z) (v := u) ▸ hgt z hzA
        cases huz : G.edist u z with
        | top => exact le_top
        | coe m =>
          rw [huz] at hlt
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
    exact le_antisymm h1 h2

/-- Layer `i + 1` equals `N(L_i) \ ⋃ j < i, L_j`. -/
theorem bfsLayer_succ_eq_openNeighborSet (G : SimpleGraph V) (A : Set V) (i : ℕ) :
    bfsLayer G A (i + 1) = openNeighborSet G (bfsLayer G A i) \ ⋃ j < i, bfsLayer G A j := by
  ext u
  simp only [Set.mem_sdiff, mem_openNeighborSet_iff, Set.mem_iUnion, exists_prop, not_exists,
    not_and]
  constructor
  · intro hu
    obtain ⟨v, hv, huv⟩ := exists_adj_prev_bfsLayer hu
    refine ⟨⟨⟨v, hv, huv.symm⟩, fun hui ↦ ?_⟩, fun j _ huj ↦ ?_⟩
    · exact Set.disjoint_left.mp (bfsLayer_disjoint G A (by omega : i + 1 ≠ i)) hu hui
    · exact Set.disjoint_left.mp (bfsLayer_disjoint G A (by omega : i + 1 ≠ j)) hu huj
  · rintro ⟨⟨⟨v, hv, huv⟩, hni⟩, hnj⟩
    rw [mem_bfsLayer_iff] at hv ⊢
    obtain ⟨y, hyA, hy_le⟩ := exists_mem_edist_le_of_edistToSet_eq hv
    have huy : G.edist u y ≤ ((i + 1 : ℕ) : ℕ∞) := calc
      G.edist u y ≤ G.edist u v + G.edist v y := G.edist_triangle
      _ ≤ 1 + (i : ℕ∞) := add_le_add (le_of_eq (edist_eq_one_iff_adj.mpr huv.symm)) hy_le
      _ = ((i + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    have hle : G.edistToSet u A ≤ ((i + 1 : ℕ) : ℕ∞) :=
      (edistToSet_le_of_mem hyA).trans huy
    have hne_top : G.edistToSet u A ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (i + 1)) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hm_le : m ≤ i + 1 := Nat.cast_le.mp (hm.symm ▸ hle)
    have hum : u ∈ bfsLayer G A m := mem_bfsLayer_iff.mpr hm.symm
    have hne_i : m ≠ i := fun hmi ↦ hni (hmi ▸ hum)
    have hnlt : ¬ m < i := fun hlt ↦ hnj m hlt hum
    have hmeq : m = i + 1 := by omega
    exact hmeq ▸ hm.symm

/-- In a connected graph `G`, the $\mathsf{BFS}$ layers from any nonempty subset `A` cover `V`. -/
theorem iUnion_bfsLayer_eq_univ {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} (hA : A.Nonempty) : (⋃ i : ℕ, bfsLayer G A i) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, mem_bfsLayer_iff, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (edistToSet_ne_top_of_connected hconn u hA)
  exact ⟨m, hm.symm⟩

end BfsLayering

end Papers.arxiv_2607_07111
