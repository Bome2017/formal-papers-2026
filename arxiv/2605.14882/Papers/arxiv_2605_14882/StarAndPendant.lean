module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.HypertreeBasics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Stars, Pendant Edges, and Degree Isomorphism Invariance

This module formalizes vertex-degree invariance under hypergraph isomorphism (`Iso.degree_eq`),
canonical `k`-stars `kStar k m` (`𝒮_m^{(k)}`) and their uniqueness characterization
`isKStarWithCenter_iff_exists_iso`, and pendant edges `IsPendantEdge k H e`, together with shared
finite-cardinality and `2`-uniformity utilities in Lean with standard axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Preliminaries**: `Iso.degree_eq`, `equivFin_of_ncard`, `equivFin_of_card`, `boolEquivFinTwo`,
  `eq_pair_of_isUniform_two`, `isLinear_of_isUniform_two`, `exists_mem_edgeSet_of_mem_vertexSet`.
- **Stars & pendant edges**: `kStarEdge`, `kStar`, `kStarCenter`, `kStar_order`, `kStar_size`,
  `isUniform_kStar`, `isKGraph_kStar`, `kStar_degree_inr`, `kStar_degree_center`, `isKTree_kStar`,
  `isKStarWithCenter_iff_exists_iso`, `IsPendantEdge`, `Iso.isPendantEdge_iff`,
  `isPendantEdge_kStarEdge`, `forall_isPendantEdge_kStar`, `ncard_pendantEdges_at_center_kStar`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 4 (lines 1370–1382): definitions of the `k`-star
  `\mathcal{S}_m^{(k)}` and pendant edges.

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section Preliminaries

variable {V V₁ V₂ : Type*}

/-- Hypergraph isomorphisms preserve vertex degrees. -/
theorem Iso.degree_eq {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H) (v : V(G)) :
    H.degree (φ.apply v) = G.degree v := by
  have heq : H.incEdges (φ.apply v) = φ.mapSet '' G.incEdges v := by
    ext f; simp only [mem_incEdges_iff, Set.mem_image]
    constructor
    · rintro ⟨hfE, hvf⟩
      refine ⟨φ.symm.mapSet f, ⟨φ.symm_mapSet_mem_edgeSet hfE, ?_⟩,
        φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hfE)⟩
      have hmem := (φ.symm.apply_mem_mapSet_iff (u := φ.toEquiv v) (s := f)).mpr
        (by simpa [Iso.apply_def] using hvf)
      simpa using hmem
    · rintro ⟨e, ⟨heE, hve⟩, rfl⟩
      exact ⟨φ.mapSet_mem_edgeSet heE, φ.apply_mem_mapSet_iff.mpr hve⟩
  have hinj : Set.InjOn φ.mapSet (G.incEdges v) := fun e₁ he₁ e₂ he₂ heq' ↦ by
    rw [← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₁.1),
      ← φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₂.1), heq']
  rw [degree_def, degree_def, heq, hinj.ncard_image]

/-- Existence of a bijection `↥s ≃ Fin n` for a finite set `s` with `s.ncard = n`. -/
theorem equivFin_of_ncard {α : Type*} {s : Set α} (hs : s.Finite) {n : ℕ}
    (hn : s.ncard = n) : Nonempty (↥s ≃ Fin n) := by
  have : Finite ↥s := hs.to_subtype
  exact ⟨Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hn])⟩

/-- Existence of a bijection `α ≃ Fin n` for a finite type `α` with `Nat.card α = n`. -/
theorem equivFin_of_card {α : Type*} [Finite α] {n : ℕ} (h : Nat.card α = n) :
    Nonempty (α ≃ Fin n) := ⟨Finite.equivFinOfCardEq h⟩

/-- Canonical equivalence between `Bool` and `Fin 2`. -/
@[nolint defsWithUnderscore]
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := cond b 1 0
  invFun i := decide (i.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Any hyperedge of a `2`-uniform hypergraph containing distinct vertices `a ≠ b` equals
`{a, b}`. -/
theorem eq_pair_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2) {e : Set V}
    (he : e ∈ E(H)) {a b : V} (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : e = {a, b} :=
  (Set.eq_of_subset_of_ncard_le (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    (by rw [hu.ncard_eq he, Set.ncard_pair hab]) (hu.finite_of_mem he)).symm

/-- Every `2`-uniform hypergraph is linear. -/
theorem isLinear_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2) : H.IsLinear := by
  rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne x hx y hy; by_contra hxy
  exact hne ((eq_pair_of_isUniform_two hu he₁ hx.1 hy.1 hxy).trans
    (eq_pair_of_isUniform_two hu he₂ hx.2 hy.2 hxy).symm)

/-- In a connected hypergraph with at least one nonempty hyperedge, every vertex lies in some
hyperedge. -/
theorem exists_mem_edgeSet_of_mem_vertexSet {H : Hypergraph V} (hconn : H.IsConnected)
    (hne_e : H.HasNonemptyEdges) (hne : E(H).Nonempty) {x : V} (hx : x ∈ V(H)) :
    ∃ e ∈ E(H), x ∈ e := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u₀, hu₀⟩ := hne_e e₀ he₀
  obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hconn).2 hx
    (H.mem_vertexSet_of_mem_edgeSet he₀ hu₀)
  cases w with
  | nil _ => exact ⟨e₀, he₀, hu₀⟩
  | cons e he hx' _ _ _ => exact ⟨e, he, hx'⟩

end Preliminaries

section StarsAndPendantEdges

variable {V V₁ V₂ : Type*}

/-- The `i`-th hyperedge of `kStar k m`, consisting of `Sum.inl ()` and `k - 1` leaves
`Sum.inr (i, j)`. -/
@[nolint defsWithUnderscore]
def kStarEdge (k m : ℕ) (i : Fin m) : Set (Unit ⊕ (Fin m × Fin (k - 1))) :=
  insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (i, j)}

lemma kStarEdge_def (k m : ℕ) (i : Fin m) :
    kStarEdge k m i = insert (Sum.inl ()) {p | ∃ j : Fin (k - 1), p = Sum.inr (i, j)} := by rfl

@[simp] theorem mem_kStarEdge_inl (k m : ℕ) (i : Fin m) :
    Sum.inl () ∈ kStarEdge k m i := by rw [kStarEdge_def]; exact Set.mem_insert _ _

@[simp, grind =] theorem mem_kStarEdge_inr (k m : ℕ) (i i' : Fin m) (j : Fin (k - 1)) :
    Sum.inr (i', j) ∈ kStarEdge k m i ↔ i' = i := by
  rw [kStarEdge_def]; simp [eq_comm]

theorem kStarEdge_injective {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Function.Injective (kStarEdge k m) := by
  intro i₁ i₂ heq
  have hmem : Sum.inr (i₁, ⟨0, by omega⟩) ∈ kStarEdge k m i₂ :=
    heq ▸ (mem_kStarEdge_inr k m i₁ i₁ _).mpr rfl
  exact (mem_kStarEdge_inr k m i₂ i₁ _).mp hmem

/-- The `k`-star `𝒮_m^{(k)}` with `m` hyperedges sharing center `Sum.inl ()`. -/
@[nolint defsWithUnderscore]
def kStar (k m : ℕ) : Hypergraph (Unit ⊕ (Fin m × Fin (k - 1))) where
  vertexSet := Set.univ
  edgeSet := Set.range (kStarEdge k m)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma kStar_def (k m : ℕ) :
    V(kStar k m) = Set.univ ∧ E(kStar k m) = Set.range (kStarEdge k m) := ⟨by rfl, by rfl⟩

@[simp] theorem kStar_vertexSet (k m : ℕ) : V(kStar k m) = Set.univ := by rfl
@[simp] theorem kStar_edgeSet (k m : ℕ) : E(kStar k m) = Set.range (kStarEdge k m) := by rfl

@[grind =] theorem mem_kStar_edgeSet_iff {k m : ℕ}
    {e : Set (Unit ⊕ (Fin m × Fin (k - 1)))} :
    e ∈ E(kStar k m) ↔ ∃ i : Fin m, kStarEdge k m i = e := by rw [kStar_edgeSet]; rfl

/-- The canonical center vertex `Sum.inl ()` of `kStar k m`. -/
@[nolint defsWithUnderscore]
def kStarCenter (k m : ℕ) : Unit ⊕ (Fin m × Fin (k - 1)) := Sum.inl ()

lemma kStar_center_def (k m : ℕ) : kStarCenter k m = Sum.inl () := by rfl

theorem kStar_center_mem_vertexSet (k m : ℕ) : kStarCenter k m ∈ V(kStar k m) :=
  Set.mem_univ _

@[simp] theorem kStar_center_mem_kStarEdge (k m : ℕ) (i : Fin m) :
    kStarCenter k m ∈ kStarEdge k m i := by rw [kStar_center_def]; exact mem_kStarEdge_inl k m i

/-- Order of `kStar k m`: `(k - 1) * m + 1`. -/
@[simp] theorem kStar_order (k m : ℕ) : (kStar k m).order = (k - 1) * m + 1 := by
  rw [order_def, kStar_vertexSet, Set.ncard_univ, Nat.card_sum, Nat.card_unique,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]
  ring

/-- Size of `kStar k m` for `2 ≤ k`: `m`. -/
@[simp] theorem kStar_size {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : (kStar k m).size = m := by
  rw [size_def, kStar_edgeSet, Set.ncard_range_of_injective (kStarEdge_injective hk m),
    Nat.card_fin]

private lemma finite_and_ncard_kStar_leaves (k m : ℕ) (i : Fin m) :
    {p : Unit ⊕ (Fin m × Fin (k - 1)) | ∃ j : Fin (k - 1), p = Sum.inr (i, j)}.Finite ∧
      {p : Unit ⊕ (Fin m × Fin (k - 1)) |
        ∃ j : Fin (k - 1), p = Sum.inr (i, j)}.ncard = k - 1 := by
  let g : Fin (k - 1) → Unit ⊕ (Fin m × Fin (k - 1)) := fun j ↦ Sum.inr (i, j)
  have hg : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr_injective h)).2
  have heq : {p | ∃ j : Fin (k - 1), p = Sum.inr (i, j)} = g '' Set.univ := by
    ext p; simp [g, eq_comm]
  rw [heq]; exact ⟨Set.finite_univ.image g,
    (Set.ncard_image_of_injective Set.univ hg).trans (by simp [Set.ncard_univ])⟩

/-- For `1 ≤ k`, `kStar k m` is `k`-uniform. -/
theorem isUniform_kStar {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (kStar k m).IsUniform k := by
  rw [isUniform_def]; rintro _ hi
  obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp hi
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_kStar_leaves k m i
  refine ⟨by rw [kStarEdge_def]; exact hfin.insert _, ?_⟩
  rw [kStarEdge_def, Set.ncard_insert_of_notMem (by rintro ⟨_, h⟩; cases h) hfin, hcard]
  omega

/-- For `1 ≤ k`, `kStar k m` is a `k`-graph. -/
theorem isKGraph_kStar {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : IsKGraph k (kStar k m) :=
  isKGraph_iff.mpr ⟨by rw [kStar_vertexSet]; exact Set.finite_univ, isUniform_kStar hk m⟩

/-- Every leaf `Sum.inr (i, j)` of `kStar k m` has degree `1`. -/
@[simp] theorem kStar_degree_inr (k m : ℕ) (i : Fin m) (j : Fin (k - 1)) :
    (kStar k m).degree (Sum.inr (i, j)) = 1 := by
  have heq : (kStar k m).incEdges (Sum.inr (i, j)) = {kStarEdge k m i} := by
    ext f; rw [mem_incEdges_iff, mem_kStar_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨i, rfl⟩, (mem_kStarEdge_inr k m i i j).mpr rfl⟩⟩
    rintro ⟨⟨i', rfl⟩, hmem⟩
    rw [(mem_kStarEdge_inr k m i' i j).mp hmem]
  rw [degree_def, heq, Set.ncard_singleton]

/-- The center `kStarCenter k m` of `kStar k m` (`2 ≤ k`) has degree `m`. -/
@[simp] theorem kStar_degree_center {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (kStar k m).degree (kStarCenter k m) = m := by
  have heq : (kStar k m).incEdges (kStarCenter k m) = E(kStar k m) := by
    ext e; simp only [mem_incEdges_iff, mem_kStar_edgeSet_iff, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩; exact kStar_center_mem_kStarEdge k m i
  rw [degree_def, heq, ← size_def, kStar_size hk m]

/-- For `2 ≤ k`, `kStar k m` is a `k`-tree. -/
theorem isKTree_kStar {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : IsKTree k (kStar k m) := by
  have hconn : (kStar k m).IsConnected := by
    refine ⟨⟨kStarCenter k m, kStar_center_mem_vertexSet k m⟩, fun x _ y _ ↦ ?_⟩
    have hreach_c : ∀ z : Unit ⊕ (Fin m × Fin (k - 1)),
        (kStar k m).VertReachable (kStarCenter k m) z := by
      rintro (⟨⟩ | ⟨i, j⟩)
      · rw [kStar_center_def]; exact VertReachable.refl (Set.mem_univ _)
      · exact VertReachable.of_mem_edgeSet (mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩)
          (kStar_center_mem_kStarEdge k m i) ((mem_kStarEdge_inr k m i i j).mpr rfl)
    exact (hreach_c x).symm.trans (hreach_c y)
  have hne : (kStar k m).HasNonemptyEdges := fun _ he ↦ by
    obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he
    exact ⟨Sum.inl (), mem_kStarEdge_inl k m i⟩
  have hacyc : (kStar k m).IsAcyclic := by
    intro u w hw
    cases w with
    | nil _ => simp at hw
    | @cons _ v _ _ _ _ _ huv p =>
      have hu2 := two_le_degree_of_mem_isCycle_vertices (by simp) hw List.mem_cons_self
      have hv2 := two_le_degree_of_mem_isCycle_vertices (by simp) hw
        (List.mem_cons_of_mem _ p.start_mem_vertices)
      rcases u with ⟨⟩ | ⟨i, j⟩
      · rcases v with ⟨⟩ | ⟨i', j'⟩
        · exact huv rfl
        · rw [kStar_degree_inr] at hv2; omega
      · rw [kStar_degree_inr] at hu2; omega
  exact isKTree_iff.mpr ⟨isKGraph_kStar (by omega) m, hconn, hne, hacyc⟩

/-- A `k`-tree `T` (`2 ≤ k`) with vertex `v ∈ V(T)` has `v` in every hyperedge iff `T` is
isomorphic to `kStar k T.size` sending `v` to `kStarCenter k T.size`. -/
theorem isKStarWithCenter_iff_exists_iso {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} {v : V}
    (hv : v ∈ V(T)) :
    (IsKTree k T ∧ ∀ e ∈ E(T), v ∈ e) ↔
      ∃ φ : T.Iso (kStar k T.size), (φ.toEquiv ⟨v, hv⟩).1 = kStarCenter k T.size := by
  classical
  constructor
  · rintro ⟨hT, hv_all⟩
    obtain ⟨edgeEquiv⟩ := equivFin_of_ncard hT.isKGraph.finite_edgeSet (size_def T).symm
    have hleaf_card : ∀ e : E(T), (e.1 \ {v}).Finite ∧ (e.1 \ {v}).ncard = k - 1 := fun e ↦ by
      have hef := hT.isKGraph.isUniform.finite_of_mem e.2
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr (hv_all e.1 e.2)) hef
      rw [Set.ncard_singleton, hT.isKGraph.isUniform.ncard_eq e.2] at hadd
      exact ⟨hef.sdiff, by omega⟩
    let leafEquiv : ∀ e : E(T), ↥(e.1 \ {v}) ≃ Fin (k - 1) :=
      fun e ↦ Classical.choice (equivFin_of_ncard (hleaf_card e).1 (hleaf_card e).2)
    let toFun : V(kStar k T.size) → V(T) := fun p ↦ match p.1 with
      | Sum.inl () => ⟨v, hv⟩
      | Sum.inr (i, j) =>
        let e := edgeEquiv.symm i
        ⟨((leafEquiv e).symm j).1, T.mem_vertexSet_of_mem_edgeSet e.2 ((leafEquiv e).symm j).2.1⟩
    have hinj : Function.Injective toFun := fun ⟨p₁, _⟩ ⟨p₂, _⟩ heq ↦ by
      rcases p₁ with ⟨⟩ | ⟨i₁, j₁⟩ <;> rcases p₂ with ⟨⟩ | ⟨i₂, j₂⟩
      · rfl
      · exact (((leafEquiv (edgeEquiv.symm i₂)).symm j₂).2.2 (congrArg Subtype.val heq).symm).elim
      · exact (((leafEquiv (edgeEquiv.symm i₁)).symm j₁).2.2 (congrArg Subtype.val heq)).elim
      · have hval : ((leafEquiv (edgeEquiv.symm i₁)).symm j₁).1 =
            ((leafEquiv (edgeEquiv.symm i₂)).symm j₂).1 := congrArg Subtype.val heq
        have he12 : edgeEquiv.symm i₁ = edgeEquiv.symm i₂ := by_contra fun hne ↦ by
          have hne' : (edgeEquiv.symm i₁).1 ≠ (edgeEquiv.symm i₂).1 := fun h ↦ hne (Subtype.ext h)
          exact ((leafEquiv _).symm j₁).2.2 (hT.isLinear.inter_subsingleton (edgeEquiv.symm i₁).2
            (edgeEquiv.symm i₂).2 hne' ⟨((leafEquiv _).symm j₁).2.1,
              hval ▸ ((leafEquiv _).symm j₂).2.1⟩ ⟨hv_all _ (edgeEquiv.symm i₁).2,
              hv_all _ (edgeEquiv.symm i₂).2⟩)
        obtain rfl : i₁ = i₂ := edgeEquiv.symm.injective he12
        exact Subtype.ext (congrArg
          (fun j ↦ (Sum.inr (i₁, j) : Unit ⊕ (Fin T.size × Fin (k - 1))))
          ((leafEquiv (edgeEquiv.symm i₁)).symm.injective (Subtype.ext hval)))
    let _ : Finite V(kStar k T.size) := Set.finite_univ.to_subtype
    let _ : Finite V(T) := hT.isKGraph.finite_vertexSet.to_subtype
    let _ : Fintype V(kStar k T.size) := Fintype.ofFinite _
    let _ : Fintype V(T) := Fintype.ofFinite _
    have hcard : Fintype.card V(kStar k T.size) = Fintype.card V(T) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← order_def, ← order_def,
        kStar_order, hT.order_eq_mul_size_add_one (by omega)]
    let eqv : V(kStar k T.size) ≃ V(T) :=
      Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)
    have hmap : ∀ i : Fin T.size,
        Hypergraph.mapSet eqv (kStarEdge k T.size i) = (edgeEquiv.symm i).1 := fun i ↦ by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
        (hT.isKGraph.isUniform.finite_of_mem (edgeEquiv.symm i).2)
      · intro x hx; obtain ⟨⟨p, _⟩, hp, rfl⟩ := (Hypergraph.mem_mapSet_iff eqv).mp hx
        rcases p with ⟨⟩ | ⟨i', j'⟩
        · exact hv_all _ (edgeEquiv.symm i).2
        · obtain rfl : i' = i := (mem_kStarEdge_inr k T.size i i' j').mp hp
          exact ((leafEquiv (edgeEquiv.symm i')).symm j').2.1
      · rw [ncard_mapSet eqv (Set.subset_univ _),
          (isUniform_kStar (by omega) T.size).ncard_eq (mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩),
          hT.isKGraph.isUniform.ncard_eq (edgeEquiv.symm i).2]
    let φ : (kStar k T.size).Iso T := Iso.ofBijectiveEdges eqv
      (fun e he ↦ by
        obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he; rw [hmap i]; exact (edgeEquiv.symm i).2)
      (fun e he ↦ by
        let i := edgeEquiv ⟨e, he⟩
        rw [show e = Hypergraph.mapSet eqv (kStarEdge k T.size i) by rw [hmap i]; simp [i],
          Hypergraph.mapSet_symm_mapSet eqv (Set.subset_univ _)]
        exact mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩)
    refine ⟨φ.symm, ?_⟩
    change (eqv.symm ⟨v, hv⟩).1 = kStarCenter k T.size
    have hv_eq : eqv ⟨Sum.inl (), Set.mem_univ _⟩ = ⟨v, hv⟩ := rfl
    rw [← hv_eq, eqv.symm_apply_apply, kStar_center_def]
  · rintro ⟨φ, hcenter⟩
    have hT : IsKTree k T := (Iso.isKTree_iff φ).mpr (isKTree_kStar hk T.size)
    refine ⟨hT, fun e he ↦ ?_⟩
    have hfe : φ.mapSet e ∈ E(kStar k T.size) := φ.mapSet_mem_edgeSet he
    obtain ⟨i, hi⟩ := mem_kStar_edgeSet_iff.mp hfe
    have hmem : (φ.toEquiv ⟨v, hv⟩ : Unit ⊕ (Fin T.size × Fin (k - 1))) ∈ φ.mapSet e := by
      rw [← hi, hcenter, kStar_center_def]; exact mem_kStarEdge_inl _ _ i
    exact φ.apply_mem_mapSet_iff.mp hmem

/-- An edge `e ∈ E(H)` is a *pendant edge* of `H` if it contains at least `k - 1` vertices of
degree `1` in `H`. -/
@[nolint defsWithUnderscore]
def IsPendantEdge (k : ℕ) (H : Hypergraph V) (e : Set V) : Prop :=
  e ∈ E(H) ∧ k - 1 ≤ {v ∈ e | H.degree v = 1}.ncard

lemma isPendantEdge_def (k : ℕ) (H : Hypergraph V) (e : Set V) :
    IsPendantEdge k H e ↔ e ∈ E(H) ∧ k - 1 ≤ {v ∈ e | H.degree v = 1}.ncard := Iff.rfl

@[simp, grind =] theorem isPendantEdge_iff {k : ℕ} {H : Hypergraph V} {e : Set V} :
    IsPendantEdge k H e ↔ e ∈ E(H) ∧ k - 1 ≤ {v ∈ e | H.degree v = 1}.ncard := Iff.rfl

/-- Hypergraph isomorphisms preserve pendant edges for subsets `e ⊆ V(G)`. -/
theorem Iso.isPendantEdge_iff {k : ℕ} {G : Hypergraph V₁} {H : Hypergraph V₂} (φ : G.Iso H)
    {e : Set V₁} (heV : e ⊆ V(G)) :
    IsPendantEdge k G e ↔ IsPendantEdge k H (φ.mapSet e) := by
  have heq_set : {w ∈ φ.mapSet e | H.degree w = 1} =
      Hypergraph.mapSet φ.toEquiv {v ∈ e | G.degree v = 1} := by
    ext w; simp only [Set.mem_ofPred_eq, Hypergraph.mem_mapSet_iff, φ.mem_mapSet_iff]
    constructor
    · rintro ⟨⟨hwH, hv_e⟩, hdeg⟩
      refine ⟨φ.toEquiv.symm ⟨w, hwH⟩, ⟨hv_e, ?_⟩,
        congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hwH⟩)⟩
      have hde := Iso.degree_eq φ (φ.toEquiv.symm ⟨w, hwH⟩)
      simp only [Iso.apply_def, Equiv.apply_symm_apply] at hde
      exact hde.symm.trans hdeg
    · rintro ⟨x, ⟨hxe, hdeg⟩, rfl⟩
      refine ⟨⟨(φ.toEquiv x).2, by simpa using hxe⟩, ?_⟩
      exact (Iso.degree_eq φ x).trans hdeg
  rw [isPendantEdge_def, isPendantEdge_def, φ.mapSet_mem_edgeSet_iff' heV, heq_set,
    ncard_mapSet φ.toEquiv (s := {v ∈ e | G.degree v = 1}) (fun _ hv ↦ heV hv.1)]

/-- Every edge of `kStar k m` (`2 ≤ k`) is a pendant edge. -/
theorem isPendantEdge_kStarEdge {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (i : Fin m) :
    IsPendantEdge k (kStar k m) (kStarEdge k m i) := by
  refine isPendantEdge_iff.mpr ⟨mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩, ?_⟩
  have hsub : {p : Unit ⊕ (Fin m × Fin (k - 1)) | ∃ j : Fin (k - 1), p = Sum.inr (i, j)} ⊆
      {p ∈ kStarEdge k m i | (kStar k m).degree p = 1} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(mem_kStarEdge_inr k m i i j).mpr rfl, kStar_degree_inr k m i j⟩
  obtain ⟨_, hcard⟩ := finite_and_ncard_kStar_leaves k m i
  have hk1 : 1 ≤ k := by omega
  have hfin_e := (isUniform_kStar hk1 m).finite_of_mem (mem_kStar_edgeSet_iff.mpr ⟨i, rfl⟩)
  calc k - 1
      = {p : Unit ⊕ (Fin m × Fin (k - 1)) | ∃ j : Fin (k - 1), p = Sum.inr (i, j)}.ncard :=
        hcard.symm
    _ ≤ {p ∈ kStarEdge k m i | (kStar k m).degree p = 1}.ncard :=
        Set.ncard_le_ncard hsub (hfin_e.subset fun _ ⟨h, _⟩ ↦ h)

/-- Every hyperedge of `kStar k m` (`2 ≤ k`) is a pendant edge. -/
theorem forall_isPendantEdge_kStar {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    {e : Set (Unit ⊕ (Fin m × Fin (k - 1)))} (he : e ∈ E(kStar k m)) :
    IsPendantEdge k (kStar k m) e := by
  obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he; exact isPendantEdge_kStarEdge hk m i

/-- `kStar k m` (`2 ≤ k`) has `m` pendant edges containing `kStarCenter k m`. -/
theorem ncard_pendantEdges_at_center_kStar {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    {e ∈ E(kStar k m) | IsPendantEdge k (kStar k m) e ∧ kStarCenter k m ∈ e}.ncard = m := by
  have heq : {e ∈ E(kStar k m) | IsPendantEdge k (kStar k m) e ∧ kStarCenter k m ∈ e} =
      E(kStar k m) := by
    ext e; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro he; obtain ⟨i, rfl⟩ := mem_kStar_edgeSet_iff.mp he
    exact ⟨isPendantEdge_kStarEdge hk m i, kStar_center_mem_kStarEdge k m i⟩
  rw [heq, ← size_def, kStar_size hk m]

end StarsAndPendantEdges

end Papers.arxiv_2605_14882
