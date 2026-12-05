module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, "A Hypergraph Tutte Polynomial", arXiv:2607.16334,
   https://arxiv.org/abs/2607.16334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16334.Hypergraph
public import Papers.arxiv_2607_16334.KPolymatroidTutte
public import TauCeti.Combinatorics.RibbonGraph.BranchPoints
public import TauCeti.GroupTheory.Perm.SwapFactors
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Ring

/-!
# The Hypergraph Tutte Polynomial `T_HG`

This module formalizes Section 2 (`sec: hypertutte`) of Berrekkal, Ellis-Monaghan, and Moody
(`arXiv:2607.16334v1`) under standard Lean axioms, working over `Hypergraph V E` and
`TauCeti.BipartiteRibbonGraph`:

## Main declarations
- `Hypergraph.subHypergraph`: spanning subhypergraph `H|_A = (V, A ∩ E(H))`.
- `Hypergraph.order_add_card_le_subDeg_add_compCount`,
  `Hypergraph.order_sub_compCount_le_subDeg_sub_card`: nonnegativity of the `(y - 1)`-exponent
  `d(A) - |A| - v(H) + κ(A) ≥ 0` whenever every hyperedge in `A` is nonempty.
- `Hypergraph.nullity`, `hyperTuttePoly`, `eval₂_hyperTuttePoly`: the hypergraph Tutte polynomial
  `T_HG(H; x, y)` in `MvPolynomial (Fin 2) ℤ` and its ring evaluation (`def: HyperTutte`).
- `hyperTuttePoly_of_isUniform_two`: graph specialization of `T_HG` on `2`-uniform hypergraphs.
- `hyperTuttePoly_delete_contract`: deletion-contraction recurrence (`thm:dc-THG`).
- `hyperTuttePoly_disjointUnion`, `hyperTuttePoly_vertexJoin`: multiplicativity over `H₁ ∪ H₂` and
  `H₁ * H₂`.
- `toHypergraph`, `planarDual`, `IsPlanarHypermap`, `hyperTuttePoly_planarDual`,
  `eval₂_hyperTuttePoly_planarDual`: planar hypermap vertex-face duality `T_HG(H; x, y) =
  T_HG(H^*; y, x)`.
- `planarThetaHypermap`, `planarThetaHypermap_nonvacuity`: concrete non-vacuity witness with a
  hyperedge of degree `3`.

## Source correspondence
- `def: HyperTutte`: `hyperTuttePoly`, `eval₂_hyperTuttePoly`,
  `Hypergraph.order_add_card_le_subDeg_add_compCount`, `hyperTuttePoly_of_isUniform_two`.
- `thm:dc-THG`: `hyperTuttePoly_delete_contract`, `hyperTuttePoly_delete_contract_of_hasDegGtOne`.
- Multiplicativity (`sec: hypertutte`): `hyperTuttePoly_disjointUnion`, `hyperTuttePoly_vertexJoin`.
- Planar duality (`sec: hypertutte`): `toHypergraph`, `planarDual`, `IsPlanarHypermap`,
  `hyperTuttePoly_planarDual`, `eval₂_hyperTuttePoly_planarDual`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Spanning Subhypergraph and Exponent Nonnegativity -/

namespace Hypergraph

section SubHypergraph

universe u v
variable {V : Type u} {E : Type v}

/-- The spanning subhypergraph `H|_A = (V, A ∩ E(H))` keeping `H.verts` unchanged and restricting
active hyperedges to `A`. -/
noncomputable def subHypergraph (H : Hypergraph V E) (A : Finset E) : Hypergraph V E where
  verts := H.verts
  edges := @Finset.filter E (· ∈ A) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ A) (Classical.dec _) (H.inc e) 0
  inc_subset_verts e he v hv := by
    classical
    have he' : e ∈ H.edges ∧ e ∈ A :=
      (@Finset.mem_filter E (· ∈ A) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ A)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ (h he'.2).elim] at hv
    exact H.inc_subset_verts he'.1 hv
  inc_eq_zero_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ A)) inferInstance]
    by_cases heA : e ∈ A
    · rw [ite_eq_left_iff.mpr fun h ↦ (h heA).elim]
      exact H.inc_eq_zero_of_notMem fun heE ↦
        he ((@Finset.mem_filter E (· ∈ A) (Classical.decPred _) H.edges e).mpr ⟨heE, heA⟩)
    · exact ite_eq_right_iff.mpr fun h ↦ (heA h).elim

@[simp] lemma subHypergraph_verts (H : Hypergraph V E) (A : Finset E) :
    (H.subHypergraph A).verts = H.verts := rfl

@[simp] lemma mem_subHypergraph_edges_iff {H : Hypergraph V E} {A : Finset E} {e : E} :
    e ∈ (H.subHypergraph A).edges ↔ e ∈ H.edges ∧ e ∈ A :=
  @Finset.mem_filter E (· ∈ A) (Classical.decPred _) H.edges e

lemma subHypergraph_edges_of_subset {H : Hypergraph V E} {A : Finset E} (hA : A ⊆ H.edges) :
    (H.subHypergraph A).edges = A := by
  ext e; simp only [mem_subHypergraph_edges_iff, and_iff_right_iff_imp]; exact fun he ↦ hA he

@[simp] lemma subHypergraph_inc_of_mem {H : Hypergraph V E} {A : Finset E} {e : E} (he : e ∈ A) :
    (H.subHypergraph A).inc e = H.inc e := by
  classical
  change @ite _ (e ∈ A) (Classical.dec _) (H.inc e) 0 = H.inc e
  rw [Subsingleton.elim (Classical.dec (e ∈ A)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ (h he).elim]

@[simp] lemma subHypergraph_inc_of_notMem {H : Hypergraph V E} {A : Finset E} {e : E}
    (he : e ∉ A) : (H.subHypergraph A).inc e = 0 := by
  classical
  change @ite _ (e ∈ A) (Classical.dec _) (H.inc e) 0 = 0
  rw [Subsingleton.elim (Classical.dec (e ∈ A)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (he h).elim]

@[simp] lemma subHypergraph_edgeDeg_of_mem {H : Hypergraph V E} {A : Finset E} {e : E}
    (he : e ∈ A) : (H.subHypergraph A).edgeDeg e = H.edgeDeg e := by
  rw [edgeDeg_def, subHypergraph_inc_of_mem he, edgeDeg_def]

@[simp] lemma subHypergraph_order (H : Hypergraph V E) (A : Finset E) :
    (H.subHypergraph A).order = H.order := rfl

lemma subHypergraph_size_of_subset {H : Hypergraph V E} {A : Finset E} (hA : A ⊆ H.edges) :
    (H.subHypergraph A).size = A.card := by
  rw [size_def, subHypergraph_edges_of_subset hA]

lemma subHypergraph_subDeg {H : Hypergraph V E} {A B : Finset E} (hBA : B ⊆ A) :
    (H.subHypergraph A).subDeg B = H.subDeg B :=
  Finset.sum_congr rfl fun _ he ↦ subHypergraph_edgeDeg_of_mem (hBA he)

lemma subHypergraph_isUniform {H : Hypergraph V E} {k : ℕ} (h : H.IsUniform k) (A : Finset E) :
    (H.subHypergraph A).IsUniform k := fun e he ↦ by
  obtain ⟨heE, heA⟩ := mem_subHypergraph_edges_iff.mp he
  rw [subHypergraph_edgeDeg_of_mem heA]; exact h e heE

lemma subHypergraph_hasDegGtOne {H : Hypergraph V E} (h : H.HasDegGtOne) (A : Finset E) :
    (H.subHypergraph A).HasDegGtOne := fun e he ↦ by
  obtain ⟨heE, heA⟩ := mem_subHypergraph_edges_iff.mp he
  rw [subHypergraph_edgeDeg_of_mem heA]; exact h e heE

lemma subHypergraph_hasNonemptyEdges {H : Hypergraph V E} (h : H.HasNonemptyEdges)
    (A : Finset E) : (H.subHypergraph A).HasNonemptyEdges := fun e he ↦ by
  obtain ⟨heE, heA⟩ := mem_subHypergraph_edges_iff.mp he
  rw [subHypergraph_edgeDeg_of_mem heA]; exact h e heE

lemma subHypergraph_compCount_of_subset {H : Hypergraph V E} {A B : Finset E} (hBA : B ⊆ A) :
    (H.subHypergraph A).compCount B = H.compCount B := by
  have hsub : (H.subHypergraph A).toMultiHypergraph.edgeSub (B : Set E) =
      H.toMultiHypergraph.edgeSub (B : Set E) := by
    refine _root_.Hypergraph.ext rfl ?_
    ext s
    simp only [MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges, Set.mem_image,
      Set.mem_inter_iff, Finset.mem_coe, mem_subHypergraph_edges_iff]
    refine exists_congr fun e ↦ ⟨fun ⟨⟨heB, heE, heA⟩, hs⟩ ↦
      ⟨⟨heB, heE⟩, by rw [← hs]; ext v; simp [subHypergraph_inc_of_mem heA]⟩,
      fun ⟨⟨heB, heE⟩, hs⟩ ↦
      ⟨⟨heB, heE, hBA heB⟩, by rw [← hs]; ext v; simp [subHypergraph_inc_of_mem (hBA heB)]⟩⟩
  simp only [compCount_def, MultiHypergraph.edgeCompCount_def, hsub]

@[simp] lemma subHypergraph_totalCompCount (H : Hypergraph V E) (A : Finset E) :
    (H.subHypergraph A).totalCompCount = H.compCount A := by
  have hsub : (H.subHypergraph A).toMultiHypergraph.edgeSub
        ((H.subHypergraph A).edges : Set E) = H.toMultiHypergraph.edgeSub (A : Set E) := by
    refine _root_.Hypergraph.ext rfl ?_
    ext s
    simp only [MultiHypergraph.edgeSub_edgeSet, toMultiHypergraph_edges, Set.mem_image,
      Set.mem_inter_iff, Finset.mem_coe, mem_subHypergraph_edges_iff]
    refine exists_congr fun e ↦ ⟨fun ⟨⟨⟨heE, heA⟩, _⟩, hs⟩ ↦
      ⟨⟨heA, heE⟩, by rw [← hs]; ext v; simp [subHypergraph_inc_of_mem heA]⟩,
      fun ⟨⟨heA, heE⟩, hs⟩ ↦
      ⟨⟨⟨heE, heA⟩, ⟨heE, heA⟩⟩, by rw [← hs]; ext v; simp [subHypergraph_inc_of_mem heA]⟩⟩
  simp only [totalCompCount_def, compCount_def, MultiHypergraph.edgeCompCount_def, hsub]

/-- Component count of `(H / e)|_A` equals `κ_H(insert e A)` for `e ∉ A`. -/
lemma contractEdge_compCount_insert [DecidableEq E] {H : Hypergraph V E} {e : E} {A : Finset E}
    (he : e ∉ A) : (H.contractEdge e).compCount A = H.compCount (insert e A) := by
  rw [contractEdge_compCount he, compCount_def, Finset.coe_insert]

private lemma order_add_size_le_subDeg_edges_add_totalCompCount :
    ∀ (n : ℕ) {W : Type u} (H : Hypergraph W E),
      H.size = n → H.HasNonemptyEdges → H.order + H.size ≤ H.subDeg H.edges + H.totalCompCount
  | 0, _, H, hn, _ => by
      have hE : H.edges = ∅ := Finset.card_eq_zero.mp hn
      rw [hE, totalCompCount_def, hE, subDeg_empty, compCount_empty, hn]; omega
  | n + 1, _, H, hn, hH => by
      classical
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [← size_def, hn]; omega)
      have hsz1 := H.contractEdge_size he
      have hsz : (H.contractEdge e).size = n := by omega
      have ih := order_add_size_le_subDeg_edges_add_totalCompCount n (H.contractEdge e) hsz
        (H.contractEdge_hasNonemptyEdges hH e)
      have hord := H.contractEdge_order_add_distinctDeg he
        (H.one_le_distinctDeg_of_one_le_edgeDeg (hH e he))
      have hd_le := H.distinctDeg_le_edgeDeg e
      have hcomp := H.contractEdge_totalCompCount he
      have hEdges : (H.contractEdge e).edges = H.edges.erase e := by
        ext f; simp [mem_contractEdge_edges_iff]
      have hdeg : (H.contractEdge e).subDeg (H.contractEdge e).edges + H.edgeDeg e =
          H.subDeg H.edges := by
        rw [subDeg_def, subDeg_def, hEdges, Finset.sum_congr rfl fun f hf ↦
          H.contractEdge_edgeDeg_of_ne (Finset.ne_of_mem_erase hf), Finset.sum_erase_add _ _ he]
      omega

/-- Exponent nonnegativity for `T_HG`: whenever `A ⊆ E(H)` and every hyperedge `e ∈ A` has
`1 ≤ d(e)`, we have `v(H) + |A| ≤ d(A) + κ_H(A)`. -/
theorem order_add_card_le_subDeg_add_compCount_of_forall {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) :
    H.order + A.card ≤ H.subDeg A + H.compCount A := by
  have hH' : (H.subHypergraph A).HasNonemptyEdges := fun e he ↦ by
    obtain ⟨_, heA⟩ := mem_subHypergraph_edges_iff.mp he
    rw [subHypergraph_edgeDeg_of_mem heA]; exact hne e heA
  have h := order_add_size_le_subDeg_edges_add_totalCompCount (H.subHypergraph A).size
    (H.subHypergraph A) rfl hH'
  rwa [subHypergraph_order, subHypergraph_size_of_subset hA,
    subHypergraph_edges_of_subset hA, subHypergraph_subDeg Finset.Subset.rfl,
    subHypergraph_totalCompCount] at h

/-- Exponent nonnegativity under `HasNonemptyEdges`: for every `A ⊆ E(H)`,
`v(H) + |A| ≤ d(A) + κ_H(A)`. -/
theorem order_add_card_le_subDeg_add_compCount {H : Hypergraph V E} (hH : H.HasNonemptyEdges)
    {A : Finset E} (hA : A ⊆ H.edges) :
    H.order + A.card ≤ H.subDeg A + H.compCount A :=
  H.order_add_card_le_subDeg_add_compCount_of_forall hA fun e he ↦ hH e (hA he)

lemma card_le_subDeg_of_forall {H : Hypergraph V E} {A : Finset E}
    (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) : A.card ≤ H.subDeg A := by
  simpa [subDeg_def] using Finset.card_nsmul_le_sum A _ 1 hne

/-- Subtracted form `v(H) - κ_H(A) ≤ d(A) - |A|` when every hyperedge in `A ⊆ E(H)` has
`1 ≤ d(e)`. -/
theorem order_sub_compCount_le_subDeg_sub_card {H : Hypergraph V E} {A : Finset E}
    (hA : A ⊆ H.edges) (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) :
    H.order - H.compCount A ≤ H.subDeg A - A.card := by
  have h1 := H.order_add_card_le_subDeg_add_compCount_of_forall hA hne
  have h2 := H.compCount_le_order A
  have h3 := H.card_le_subDeg_of_forall hne
  omega

/-- The `(y - 1)`-exponent `d(A) + κ_H(A) - (v(H) + |A|)` of `A ⊆ E(H)` in `T_HG`. -/
noncomputable def nullity (H : Hypergraph V E) (A : Finset E) : ℕ :=
  H.subDeg A + H.compCount A - (H.order + A.card)

lemma nullity_def (H : Hypergraph V E) (A : Finset E) :
    H.nullity A = H.subDeg A + H.compCount A - (H.order + A.card) := rfl

lemma nullity_cast_int {H : Hypergraph V E} {A : Finset E} (hA : A ⊆ H.edges)
    (hne : ∀ e ∈ A, 1 ≤ H.edgeDeg e) :
    (H.nullity A : ℤ) = (H.subDeg A : ℤ) - A.card - H.order + H.compCount A := by
  have := H.order_add_card_le_subDeg_add_compCount_of_forall hA hne
  rw [nullity_def]; omega

lemma subDeg_eq_mul_card_of_isUniform {H : Hypergraph V E} {k : ℕ} (hH : H.IsUniform k)
    {A : Finset E} (hA : A ⊆ H.edges) : H.subDeg A = k * A.card := by
  rw [subDeg_def, Finset.sum_congr rfl fun e he ↦ hH e (hA he), Finset.sum_const, smul_eq_mul,
    mul_comm]

end SubHypergraph

end Hypergraph

/-! ### 2. Hypergraph Tutte Polynomial, Deletion-Contraction, and Multiplicativity -/

section HyperTuttePoly

universe u v u₁ v₁ u₂ v₂
variable {V : Type u} {E : Type v} {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂}

/-- The hypergraph Tutte polynomial (`def: HyperTutte`):
`T_HG(H; x, y) = ∑ A ⊆ E(H), (x - 1)^(κ(A) - κ(H)) * (y - 1)^(d(A) - |A| - v(H) + κ(A))`. -/
noncomputable def hyperTuttePoly (H : Hypergraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ H.edges.powerset,
    (X₂ - 1) ^ (H.compCount A - H.totalCompCount) *
      (Y₂ - 1) ^ (H.subDeg A + H.compCount A - (H.order + A.card))

lemma hyperTuttePoly_def (H : Hypergraph V E) :
    hyperTuttePoly H = ∑ A ∈ H.edges.powerset,
      (X₂ - 1) ^ (H.compCount A - H.totalCompCount) *
        (Y₂ - 1) ^ (H.subDeg A + H.compCount A - (H.order + A.card)) := rfl

/-- On an edgeless hypergraph (`E(H) = ∅`), `T_HG(H; x, y) = 1` regardless of `v(H)`. -/
lemma hyperTuttePoly_of_edges_eq_empty {H : Hypergraph V E} (hE : H.edges = ∅) :
    hyperTuttePoly H = 1 := by
  rw [hyperTuttePoly_def, Hypergraph.totalCompCount_def, hE]; simp

/-- Evaluation of `T_HG(H; x, y)` in any commutative ring `R` at `(x, y)`. -/
lemma eval₂_hyperTuttePoly {R : Type*} [CommRing R] (H : Hypergraph V E) (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y] (hyperTuttePoly H) =
      ∑ A ∈ H.edges.powerset,
        (x - 1) ^ (H.compCount A - H.totalCompCount) *
          (y - 1) ^ (H.subDeg A + H.compCount A - (H.order + A.card)) := by
  rw [hyperTuttePoly_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y]) (∑ A ∈ H.edges.powerset, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by simp

/-- On a `2`-uniform hypergraph, `d(A) = 2 |A|` and `T_HG` coincides with the classical graph
Tutte polynomial `∑ A ⊆ E(H), (x - 1)^(κ(A) - κ(H)) * (y - 1)^(κ(A) + |A| - v(H))`. -/
theorem hyperTuttePoly_of_isUniform_two {H : Hypergraph V E} (hH : H.IsUniform 2) :
    hyperTuttePoly H = ∑ A ∈ H.edges.powerset,
      (X₂ - 1) ^ (H.compCount A - H.totalCompCount) *
        (Y₂ - 1) ^ (H.compCount A + A.card - H.order) := by
  rw [hyperTuttePoly_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hd := H.subDeg_eq_mul_card_of_isUniform hH (Finset.mem_powerset.mp hA)
  congr 2; omega

/-- Deletion-contraction recurrence (`thm:dc-THG`) for the hypergraph Tutte polynomial `T_HG`:
for any hypergraph `H` with nonempty hyperedges and any `e ∈ E(H)`,
`T_HG(H; x, y) = (x - 1)^Δ(e) * T_HG(H \ e; x, y) + (y - 1)^m(e) * T_HG(H / e; x, y)`. -/
theorem hyperTuttePoly_delete_contract {H : Hypergraph V E} (hH : H.HasNonemptyEdges) {e : E}
    (he : e ∈ H.edges) :
    hyperTuttePoly H =
      (X₂ - 1) ^ H.delta e * hyperTuttePoly (H.deleteEdge e) +
        (Y₂ - 1) ^ H.multiplicity e * hyperTuttePoly (H.contractEdge e) := by
  classical
  have hdel_edges : (H.deleteEdge e).edges = H.edges.erase e := by
    ext f; simp [Hypergraph.mem_deleteEdge_edges_iff]
  have hcon_edges : (H.contractEdge e).edges = H.edges.erase e := by
    ext f; simp [Hypergraph.mem_contractEdge_edges_iff]
  have hpow : H.edges.powerset =
      (H.edges.erase e).powerset ∪ ((H.edges.erase e).powerset.image (insert e)) := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · by_cases heA : e ∈ A
      · exact Or.inr ⟨A.erase e, fun x hx ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hA (Finset.mem_erase.mp hx).2⟩, Finset.insert_erase heA⟩
      · exact Or.inl fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ heA (h ▸ hx), hA hx⟩
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact hA.trans (Finset.erase_subset e H.edges)
      · exact Finset.insert_subset_iff.mpr ⟨he, hB.trans (Finset.erase_subset e H.edges)⟩
  have hdisj : Disjoint (H.edges.erase e).powerset
      ((H.edges.erase e).powerset.image (insert e)) := Finset.disjoint_left.mpr fun A hA hAim ↦ by
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAim
    exact (Finset.notMem_erase e H.edges) (Finset.mem_powerset.mp hA (Finset.mem_insert_self e B))
  have hinj : Set.InjOn (insert e) ((H.edges.erase e).powerset : Set (Finset E)) := by
    rintro B₁ hB₁ B₂ hB₂ hEq
    have he₁ : e ∉ B₁ := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB₁ h)
    have he₂ : e ∉ B₂ := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB₂ h)
    simpa [Finset.erase_insert he₁, Finset.erase_insert he₂] using
      congrArg (fun S : Finset E ↦ S.erase e) hEq
  rw [hyperTuttePoly_def, hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  · rw [hyperTuttePoly_def, hdel_edges, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE' : A ⊆ (H.deleteEdge e).edges := hdel_edges ▸ Finset.mem_powerset.mp hA
    have heA : e ∉ A := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hA h)
    have hcompA : (H.deleteEdge e).compCount A = H.compCount A := H.deleteEdge_compCount heA
    have hdegA : (H.deleteEdge e).subDeg A = H.subDeg A :=
      Finset.sum_congr rfl fun f hf ↦ H.deleteEdge_edgeDeg_of_ne (fun h ↦ heA (h ▸ hf))
    have hle1 := H.delta_add_totalCompCount e
    have hle2 := (H.deleteEdge e).totalCompCount_le_compCount hAE'
    have hexpX : H.compCount A - H.totalCompCount =
        H.delta e + ((H.deleteEdge e).compCount A - (H.deleteEdge e).totalCompCount) := by omega
    rw [hexpX, pow_add, ← hdegA, ← hcompA, ← H.deleteEdge_order e, mul_assoc]
  · rw [hyperTuttePoly_def, hcon_edges, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hBE' : B ⊆ (H.contractEdge e).edges := hcon_edges ▸ Finset.mem_powerset.mp hB
    have heB : e ∉ B := fun h ↦ Finset.notMem_erase e H.edges (Finset.mem_powerset.mp hB h)
    have hcompB : (H.contractEdge e).compCount B = H.compCount (insert e B) :=
      H.contractEdge_compCount_insert heB
    have htot := H.contractEdge_totalCompCount he
    have hdegB : (H.contractEdge e).subDeg B = H.subDeg B :=
      Finset.sum_congr rfl fun f hf ↦ H.contractEdge_edgeDeg_of_ne (fun h ↦ heB (h ▸ hf))
    have hord := H.contractEdge_order_add_distinctDeg he
      (H.one_le_distinctDeg_of_one_le_edgeDeg (hH e he))
    have hmult := H.multiplicity_add_distinctDeg e
    have hnonneg := (H.contractEdge e).order_add_card_le_subDeg_add_compCount
      (H.contractEdge_hasNonemptyEdges hH e) hBE'
    have hd_ins : H.subDeg (insert e B) = H.edgeDeg e + H.subDeg B := H.subDeg_insert heB
    have hc_ins : (insert e B).card = B.card + 1 := Finset.card_insert_of_notMem heB
    have hexpY : H.subDeg (insert e B) + H.compCount (insert e B) -
          (H.order + (insert e B).card) =
        H.multiplicity e +
          ((H.contractEdge e).subDeg B + (H.contractEdge e).compCount B -
            ((H.contractEdge e).order + B.card)) := by omega
    rw [hexpY, ← hcompB, ← htot, pow_add]; ring

/-- Deletion-contraction recurrence specialized to the standing assumption `d(e) > 1`. -/
theorem hyperTuttePoly_delete_contract_of_hasDegGtOne {H : Hypergraph V E} (hH : H.HasDegGtOne)
    {e : E} (he : e ∈ H.edges) :
    hyperTuttePoly H =
      (X₂ - 1) ^ H.delta e * hyperTuttePoly (H.deleteEdge e) +
        (Y₂ - 1) ^ H.multiplicity e * hyperTuttePoly (H.contractEdge e) :=
  hyperTuttePoly_delete_contract hH.hasNonemptyEdges he

private lemma sum_powerset_disjSum {R : Type*} [AddCommMonoid R] (S₁ : Finset E₁) (S₂ : Finset E₂)
    (f : Finset (E₁ ⊕ E₂) → R) :
    ∑ A ∈ (S₁.disjSum S₂).powerset, f A =
      ∑ p ∈ S₁.powerset ×ˢ S₂.powerset, f (p.1.disjSum p.2) := by
  symm
  refine Finset.sum_nbij (fun p : Finset E₁ × Finset E₂ ↦ p.1.disjSum p.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.disjSum_mono hp.1 hp.2
  · rintro ⟨A₁, A₂⟩ _ ⟨B₁, B₂⟩ _ hEq
    have hs := congrArg Hypergraph.splitEdges hEq
    rwa [Hypergraph.splitEdges_disjSum, Hypergraph.splitEdges_disjSum] at hs
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_powerset] at hA
    refine ⟨Hypergraph.splitEdges A, ?_, Hypergraph.disjSum_splitEdges A⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro e₁ he₁
      have hinl : Sum.inl e₁ ∈ (Hypergraph.splitEdges A).1.disjSum (Hypergraph.splitEdges A).2 :=
        Finset.inl_mem_disjSum.mpr he₁
      rw [Hypergraph.disjSum_splitEdges] at hinl
      exact Finset.inl_mem_disjSum.mp (hA hinl)
    · intro e₂ he₂
      have hinr : Sum.inr e₂ ∈ (Hypergraph.splitEdges A).1.disjSum (Hypergraph.splitEdges A).2 :=
        Finset.inr_mem_disjSum.mpr he₂
      rw [Hypergraph.disjSum_splitEdges] at hinr
      exact Finset.inr_mem_disjSum.mp (hA hinr)

/-- Multiplicativity of `T_HG` over disjoint unions `H₁ ∪ H₂`. -/
theorem hyperTuttePoly_disjointUnion {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges) :
    hyperTuttePoly (H₁.disjointUnion H₂) = hyperTuttePoly H₁ * hyperTuttePoly H₂ := by
  rw [hyperTuttePoly_def, hyperTuttePoly_def, hyperTuttePoly_def, Hypergraph.disjointUnion_edges,
    sum_powerset_disjSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl ?_
  rintro ⟨A₁, A₂⟩ hp
  simp only [Finset.mem_product, Finset.mem_powerset] at hp
  dsimp only
  have hk₁ := H₁.totalCompCount_le_compCount hp.1
  have hk₂ := H₂.totalCompCount_le_compCount hp.2
  have hn₁ := H₁.order_add_card_le_subDeg_add_compCount h₁ hp.1
  have hn₂ := H₂.order_add_card_le_subDeg_add_compCount h₂ hp.2
  rw [Hypergraph.disjointUnion_compCount, Hypergraph.disjointUnion_totalCompCount,
    Hypergraph.disjointUnion_subDeg, Hypergraph.disjointUnion_order, Finset.card_disjSum]
  have hx : H₁.compCount A₁ + H₂.compCount A₂ - (H₁.totalCompCount + H₂.totalCompCount) =
      (H₁.compCount A₁ - H₁.totalCompCount) + (H₂.compCount A₂ - H₂.totalCompCount) := by omega
  have hy : H₁.subDeg A₁ + H₂.subDeg A₂ + (H₁.compCount A₁ + H₂.compCount A₂) -
        (H₁.order + H₂.order + (A₁.card + A₂.card)) =
      (H₁.subDeg A₁ + H₁.compCount A₁ - (H₁.order + A₁.card)) +
        (H₂.subDeg A₂ + H₂.compCount A₂ - (H₂.order + A₂.card)) := by omega
  rw [hx, hy, pow_add, pow_add]; ring

/-- Multiplicativity of `T_HG` over one-vertex joins `H₁ * H₂` identifying `v₁ ∈ V(H₁)` with
`v₂ ∈ V(H₂)`. -/
theorem hyperTuttePoly_vertexJoin {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h₁ : H₁.HasNonemptyEdges) (h₂ : H₂.HasNonemptyEdges)
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) :
    hyperTuttePoly (H₁.vertexJoin H₂ v₁ v₂) = hyperTuttePoly H₁ * hyperTuttePoly H₂ := by
  rw [hyperTuttePoly_def, hyperTuttePoly_def, hyperTuttePoly_def, Hypergraph.vertexJoin_edges,
    sum_powerset_disjSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl ?_
  rintro ⟨A₁, A₂⟩ hp
  simp only [Finset.mem_product, Finset.mem_powerset] at hp
  dsimp only
  have hk₁ := H₁.totalCompCount_le_compCount hp.1
  have hk₂ := H₂.totalCompCount_le_compCount hp.2
  have hn₁ := H₁.order_add_card_le_subDeg_add_compCount h₁ hp.1
  have hn₂ := H₂.order_add_card_le_subDeg_add_compCount h₂ hp.2
  have hcomp := Hypergraph.vertexJoin_compCount hv₁ hv₂ hp.1 hp.2
  have htot := Hypergraph.vertexJoin_totalCompCount hv₁ hv₂
  have hord := Hypergraph.vertexJoin_order_add_one hv₁ hv₂
  rw [Hypergraph.vertexJoin_subDeg, Finset.card_disjSum]
  have hx : (H₁.vertexJoin H₂ v₁ v₂).compCount (A₁.disjSum A₂) -
        (H₁.vertexJoin H₂ v₁ v₂).totalCompCount =
      (H₁.compCount A₁ - H₁.totalCompCount) + (H₂.compCount A₂ - H₂.totalCompCount) := by omega
  have hy : H₁.subDeg A₁ + H₂.subDeg A₂ +
        (H₁.vertexJoin H₂ v₁ v₂).compCount (A₁.disjSum A₂) -
        ((H₁.vertexJoin H₂ v₁ v₂).order + (A₁.card + A₂.card)) =
      (H₁.subDeg A₁ + H₁.compCount A₁ - (H₁.order + A₁.card)) +
        (H₂.subDeg A₂ + H₂.compCount A₂ - (H₂.order + A₂.card)) := by omega
  rw [hx, hy, pow_add, pow_add]; ring

end HyperTuttePoly

/-! ### 3. Planar Hypermap Representation and Vertex-Face Duality -/

section PlanarDuality

universe u

/-- Underlying multiset hypergraph `H(Γ)` of a finite bipartite ribbon graph (hypermap) `Γ`,
with black vertices `Γ.B` as hypervertices, white vertices `Γ.W` as hyperedges, and darts `Γ.E`
recording vertex-hyperedge incidences with multiplicity. -/
def toHypergraph (Γ : TauCeti.BipartiteRibbonGraph.{u}) : Hypergraph Γ.B Γ.W where
  verts := Finset.univ
  edges := Finset.univ
  inc w := (Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d = w)).val.map Γ.blackEnd
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_zero_of_notMem w hw := (hw (Finset.mem_univ w)).elim

@[simp] lemma toHypergraph_verts (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).verts = Finset.univ := rfl

@[simp] lemma toHypergraph_edges (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).edges = Finset.univ := rfl

@[simp] lemma toHypergraph_order (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).order = Fintype.card Γ.B := Finset.card_univ

@[simp] lemma toHypergraph_size (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).size = Fintype.card Γ.W := Finset.card_univ

lemma mem_toHypergraph_inc_iff (Γ : TauCeti.BipartiteRibbonGraph.{u}) (w : Γ.W) (b : Γ.B) :
    b ∈ (toHypergraph Γ).inc w ↔ ∃ d : Γ.E, Γ.whiteEnd d = w ∧ Γ.blackEnd d = b := by
  simp [toHypergraph]

@[simp] lemma toHypergraph_edgeDeg (Γ : TauCeti.BipartiteRibbonGraph.{u}) (w : Γ.W) :
    (toHypergraph Γ).edgeDeg w = Γ.whiteDegree w := by
  rw [Hypergraph.edgeDeg_def, toHypergraph, Multiset.card_map, ← Finset.card_def,
    Γ.whiteDegree_def, Fintype.card_subtype]

lemma toHypergraph_hasNonemptyEdges (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).HasNonemptyEdges := fun w _ ↦ by
  rw [toHypergraph_edgeDeg]; exact Γ.whiteDegree_pos w

lemma toHypergraph_subDeg (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W) :
    (toHypergraph Γ).subDeg A = (Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d ∈ A)).card := by
  have hbi : Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d ∈ A) =
      A.biUnion (fun w ↦ Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d = w)) := by ext d; simp
  have hdisj : (A : Set Γ.W).PairwiseDisjoint
      (fun w ↦ Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d = w)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hd₁ hd₂ ↦
      hne ((Finset.mem_filter.mp hd₁).2.symm.trans (Finset.mem_filter.mp hd₂).2)
  rw [hbi, Finset.card_biUnion hdisj, Hypergraph.subDeg_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [toHypergraph_edgeDeg, Γ.whiteDegree_def, Fintype.card_subtype]

/-- Vertex-face dual `Γ^*` of a hypermap `Γ`, exchanging hypervertices (`Γ.B`) with faces while
preserving the hyperedge index set `Γ.W` and its white incidence and rotation structure
(definitionally equal to `Γ.swap01.swap1Inf.swap01`). -/
noncomputable abbrev planarDual (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    TauCeti.BipartiteRibbonGraph.{u} where
  E := Γ.E
  B := Γ.swap01.Face
  W := Γ.W
  fintypeE := Γ.fintypeE
  fintypeB := inferInstance
  fintypeW := Γ.fintypeW
  decidableEqE := Γ.decidableEqE
  decidableEqB := Classical.decEq _
  decidableEqW := Γ.decidableEqW
  blackEnd := Γ.swap01.swap1Inf.whiteEnd
  whiteEnd := Γ.whiteEnd
  rotB := Γ.swap01.swap1Inf.rotW
  rotW := Γ.rotW
  blackEnd_surjective := Γ.swap01.swap1Inf.whiteEnd_surjective
  whiteEnd_surjective := Γ.whiteEnd_surjective
  isCycleOn_rotB := Γ.swap01.swap1Inf.isCycleOn_rotW
  isCycleOn_rotW := Γ.isCycleOn_rotW

lemma planarDual_eq_swap (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    planarDual Γ = Γ.swap01.swap1Inf.swap01 := rfl

lemma planarDual_rotB_eq (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (planarDual Γ).rotB = Γ.facePerm := by
  change Γ.rotB⁻¹ * (Γ.rotB * Γ.rotW)⁻¹ * Γ.rotB = (Γ.rotW * Γ.rotB)⁻¹
  rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

@[simp] lemma planarDual_eulerChar (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (planarDual Γ).eulerChar = Γ.eulerChar := by
  rw [planarDual_eq_swap]; simp

lemma card_planarDual_B (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    Fintype.card (planarDual Γ).B = Γ.faceCount := by
  have hχ := Γ.eulerChar_swap01
  rw [Γ.swap01.eulerChar_def, Γ.eulerChar_def, Γ.swap01.faceCount_def] at hχ
  change (Fintype.card Γ.W : ℤ) + Fintype.card Γ.B + Fintype.card Γ.swap01.Face -
      Fintype.card Γ.E =
    Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount - Fintype.card Γ.E at hχ
  change Fintype.card Γ.swap01.Face = Γ.faceCount
  omega

private lemma planarDual_rotationGroup_eq (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (planarDual Γ).rotationGroup = Γ.rotationGroup := by
  rw [← (planarDual Γ).closure_pair_eq_rotationGroup, ← Γ.closure_pair_eq_rotationGroup,
    planarDual_rotB_eq]
  change Subgroup.closure {Γ.facePerm, Γ.rotW} = Subgroup.closure {Γ.rotB, Γ.rotW}
  apply le_antisymm <;> rw [Subgroup.closure_le] <;> rintro g (rfl | rfl)
  · rw [Γ.facePerm_def]
    exact inv_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp)
  · have hrotB : Γ.rotB = Γ.rotW⁻¹ * Γ.facePerm⁻¹ := by rw [Γ.facePerm_def]; group
    rw [hrotB]
    exact mul_mem (inv_mem (Subgroup.subset_closure (by simp)))
      (inv_mem (Subgroup.subset_closure (by simp)))
  · exact Subgroup.subset_closure (by simp)

lemma card_planarDual_connectedComponent (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    Fintype.card (planarDual Γ).ConnectedComponent = Fintype.card Γ.ConnectedComponent := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact congrArg (fun H : Subgroup (Equiv.Perm Γ.E) ↦
    Nat.card (MulAction.orbitRel.Quotient H Γ.E)) (planarDual_rotationGroup_eq Γ)

/-- Planarity of a finite bipartite ribbon graph (hypermap): every connected component has
spherical Euler characteristic `2`, i.e., `χ(Γ) = 2 * |π₀(Γ)|`. -/
def IsPlanarHypermap (Γ : TauCeti.BipartiteRibbonGraph.{u}) : Prop :=
  Γ.eulerChar = 2 * (Fintype.card Γ.ConnectedComponent : ℤ)

lemma isPlanarHypermap_def (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    IsPlanarHypermap Γ ↔ Γ.eulerChar = 2 * (Fintype.card Γ.ConnectedComponent : ℤ) := Iff.rfl

/-- On a connected hypermap, `IsPlanarHypermap` is equivalent to combinatorial genus zero. -/
theorem isPlanarHypermap_iff_genus_eq_zero {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hconn : Γ.IsConnected) : IsPlanarHypermap Γ ↔ Γ.genus = 0 := by
  have hc := Γ.isConnected_iff_card_connectedComponent_eq_one.mp hconn
  have hg := hconn.two_sub_two_mul_genus
  rw [isPlanarHypermap_def, hc]; omega

lemma IsPlanarHypermap.planarDual {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hΓ : IsPlanarHypermap Γ) : IsPlanarHypermap (planarDual Γ) := by
  rw [isPlanarHypermap_def, planarDual_eulerChar, card_planarDual_connectedComponent]; exact hΓ

private def restrictPerm {D : Type u} (ρ : Equiv.Perm D) (p : D → Prop) [DecidablePred p]
    (hp : ∀ x, p (ρ x) ↔ p x) : Equiv.Perm D where
  toFun x := if p x then ρ x else x
  invFun x := if p x then ρ.symm x else x
  left_inv x := by
    by_cases hx : p x
    · have hρx : p (ρ x) := (hp x).mpr hx
      simp only [hx, hρx, ↓reduceIte, Equiv.symm_apply_apply]
    · simp only [hx, ↓reduceIte]
  right_inv x := by
    by_cases hx : p x
    · have hρx : p (ρ.symm x) := (hp (ρ.symm x)).mp (by simpa using hx)
      simp only [hx, hρx, ↓reduceIte, Equiv.apply_symm_apply]
    · simp only [hx, ↓reduceIte]

private lemma euler_eq_restrictPerm :
    ∀ (m : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (ρ τ : Equiv.Perm D) (p : D → Prop)
      [DecidablePred p] (hp : ∀ x, p (ρ x) ↔ p x),
      (Finset.univ.filter (fun x : D ↦ ¬ p x ∧ ρ x ≠ x)).card ≤ m →
      TauCeti.orbitCount ρ + TauCeti.orbitCount τ + TauCeti.orbitCount (τ * ρ) =
        Nat.card D + 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {ρ, τ}) D) →
      TauCeti.orbitCount (restrictPerm ρ p hp) + TauCeti.orbitCount τ +
          TauCeti.orbitCount (τ * restrictPerm ρ p hp) =
        Nat.card D +
          2 * Nat.card
            (MulAction.orbitRel.Quotient (Subgroup.closure {restrictPerm ρ p hp, τ}) D)
  | m, D, _, _, ρ, τ, p, _, hp, hle, h => by
      rcases (Finset.univ.filter (fun x : D ↦ ¬ p x ∧ ρ x ≠ x)).eq_empty_or_nonempty with
        hempty | ⟨a, ha_mem⟩
      · have heq : restrictPerm ρ p hp = ρ := by
          ext x; change (if p x then ρ x else x) = ρ x
          by_cases hx : p x
          · simp [hx]
          · simp only [hx, ↓reduceIte]; by_contra hne
            have hmem : x ∈ Finset.univ.filter (fun z : D ↦ ¬ p z ∧ ρ z ≠ z) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, Ne.symm hne⟩
            rw [hempty] at hmem; exact Finset.notMem_empty x hmem
        rwa [heq]
      · cases m with
        | zero => have := Finset.card_pos.mpr ⟨a, ha_mem⟩; omega
        | succ m =>
          obtain ⟨-, ha_np, ha_ne⟩ := Finset.mem_filter.mp ha_mem
          let b := ρ a
          have hb_np : ¬ p b := fun hb ↦ ha_np ((hp a).mp hb)
          have hsc : ρ.SameCycle a b := ⟨1, by simp [b]⟩
          let ρ' := Equiv.swap a b * ρ
          have h' := TauCeti.orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq
            hsc h
          have hp_eq : ∀ x, p x → ρ' x = ρ x := fun x hx ↦ by
            have hρx : p (ρ x) := (hp x).mpr hx
            exact Equiv.swap_apply_of_ne_of_ne (fun hc ↦ ha_np (hc ▸ hρx))
              (fun hc ↦ hb_np (hc ▸ hρx))
          have hp' : ∀ x, p (ρ' x) ↔ p x := fun x ↦ by
            by_cases hx : p x
            · rw [hp_eq x hx, hp x]
            · refine ⟨fun hcon ↦ ?_, fun hcon ↦ (hx hcon).elim⟩
              have hnpx : ¬ p (ρ x) := fun hr ↦ hx ((hp x).mp hr)
              change p (Equiv.swap a b (ρ x)) at hcon
              rcases eq_or_ne (ρ x) a with hxa | hxa
              · rw [hxa, Equiv.swap_apply_left] at hcon; exact (hb_np hcon).elim
              · rcases eq_or_ne (ρ x) b with hxb | hxb
                · rw [hxb, Equiv.swap_apply_right] at hcon; exact (ha_np hcon).elim
                · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hcon; exact (hnpx hcon).elim
          have hrest : restrictPerm ρ' p hp' = restrictPerm ρ p hp := by
            ext x; change (if p x then ρ' x else x) = (if p x then ρ x else x)
            by_cases hx : p x <;> simp [hx, hp_eq x]
          have hssub : Finset.univ.filter (fun x : D ↦ ¬ p x ∧ ρ' x ≠ x) ⊂
              Finset.univ.filter (fun x : D ↦ ¬ p x ∧ ρ x ≠ x) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨a, ha_mem,
                fun ha' ↦ (Finset.mem_filter.mp ha').2.2 (Equiv.swap_apply_right a b)⟩
            · intro x hx
              obtain ⟨-, hx_np, hx_ne'⟩ := Finset.mem_filter.mp hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_np, fun hfix ↦ hx_ne' ?_⟩
              have hxa : x ≠ a := fun hc ↦ ha_ne (hc ▸ hfix)
              have hxb : x ≠ b := fun hc ↦ ha_ne (ρ.injective (by simpa [b, ← hc] using hfix))
              change Equiv.swap a b (ρ x) = x
              rw [hfix, Equiv.swap_apply_of_ne_of_ne hxa hxb]
          have hlt := Finset.card_lt_card hssub
          rw [← hrest]
          exact euler_eq_restrictPerm m ρ' τ p hp' (by omega) h'

private def rotWSub (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W) : Equiv.Perm Γ.E :=
  restrictPerm Γ.rotW (fun d ↦ Γ.whiteEnd d ∈ A) (by simp)

private lemma rotWSub_apply (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W) (d : Γ.E) :
    rotWSub Γ A d = if Γ.whiteEnd d ∈ A then Γ.rotW d else d := rfl

private lemma whiteEnd_rotWSub (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W)
    (d : Γ.E) : Γ.whiteEnd (rotWSub Γ A d) = Γ.whiteEnd d := by
  rw [rotWSub_apply]; split_ifs <;> simp

private lemma rotWSub_pow_of_mem (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W) :
    ∀ (n : ℕ) {d : Γ.E}, Γ.whiteEnd d ∈ A → ((rotWSub Γ A) ^ n) d = (Γ.rotW ^ n) d
  | 0, _, _ => rfl
  | n + 1, d, hd => by
      have ih := rotWSub_pow_of_mem Γ A n hd
      have hwn : ∀ k : ℕ, Γ.whiteEnd ((Γ.rotW ^ k) d) = Γ.whiteEnd d := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, Γ.whiteEnd_rotW, ihk]
      rw [pow_succ', Equiv.Perm.mul_apply, ih, rotWSub_apply, hwn n,
        ite_eq_left_iff.mpr fun h ↦ (h hd).elim, pow_succ', Equiv.Perm.mul_apply]

private lemma rotWSub_sameCycle_of_whiteEnd_eq (Γ : TauCeti.BipartiteRibbonGraph.{u})
    {A : Finset Γ.W} {d₁ d₂ : Γ.E} (hd₁ : Γ.whiteEnd d₁ ∈ A)
    (hw : Γ.whiteEnd d₁ = Γ.whiteEnd d₂) : (rotWSub Γ A).SameCycle d₁ d₂ := by
  obtain ⟨n, hn⟩ := (Γ.isCycleOn_rotW (Γ.whiteEnd d₁)).exists_pow_eq' (Set.toFinite _) rfl hw.symm
  exact ⟨n, by simpa [zpow_natCast, rotWSub_pow_of_mem Γ A n hd₁] using hn⟩

private lemma orbitCount_rotB (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    TauCeti.orbitCount Γ.rotB = Fintype.card Γ.B := by
  rw [TauCeti.orbitCount_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift Γ.blackEnd fun _ _ h ↦ Γ.blackEnd_eq_blackEnd_iff.mpr h) ⟨?_, ?_⟩)
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (Γ.blackEnd_eq_blackEnd_iff.mp h)
  · intro b; obtain ⟨d, rfl⟩ := Γ.blackEnd_surjective b; exact ⟨Quotient.mk _ d, rfl⟩

private lemma orbitCount_rotW (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    TauCeti.orbitCount Γ.rotW = Fintype.card Γ.W := by
  rw [TauCeti.orbitCount_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift Γ.whiteEnd fun _ _ h ↦ Γ.whiteEnd_eq_whiteEnd_iff.mpr h) ⟨?_, ?_⟩)
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (Γ.whiteEnd_eq_whiteEnd_iff.mp h)
  · intro w; obtain ⟨d, rfl⟩ := Γ.whiteEnd_surjective w; exact ⟨Quotient.mk _ d, rfl⟩

private lemma orbitCount_rotWSub_add_subDeg (Γ : TauCeti.BipartiteRibbonGraph.{u})
    (A : Finset Γ.W) :
    TauCeti.orbitCount (rotWSub Γ A) + (toHypergraph Γ).subDeg A = A.card + Fintype.card Γ.E := by
  let σ := rotWSub Γ A
  let f : Γ.E → {w : Γ.W // w ∈ A} ⊕ {d : Γ.E // Γ.whiteEnd d ∉ A} := fun d ↦
    if h : Γ.whiteEnd d ∈ A then Sum.inl ⟨Γ.whiteEnd d, h⟩ else Sum.inr ⟨d, h⟩
  have hf_sc : ∀ d₁ d₂ : Γ.E, σ.SameCycle d₁ d₂ → f d₁ = f d₂ := by
    intro d₁ d₂ hsc
    have hw : Γ.whiteEnd d₁ = Γ.whiteEnd d₂ := hsc.apply_eq_of_apply_eq (whiteEnd_rotWSub Γ A)
    by_cases h₁ : Γ.whiteEnd d₁ ∈ A
    · have h₂ : Γ.whiteEnd d₂ ∈ A := hw ▸ h₁
      simp [f, h₂, hw]
    · have hfix : Function.IsFixedPt σ d₁ := by simp [Function.IsFixedPt, σ, rotWSub_apply, h₁]
      have hd := (hsc.eq_of_left hfix).symm
      subst hd; rfl
  let φ : Quotient (Equiv.Perm.SameCycle.setoid σ) →
      {w : Γ.W // w ∈ A} ⊕ {d : Γ.E // Γ.whiteEnd d ∉ A} := Quotient.lift f hf_sc
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ h ↦ ?_, ?_⟩
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      change f d₁ = f d₂ at h
      by_cases h₁ : Γ.whiteEnd d₁ ∈ A <;> by_cases h₂ : Γ.whiteEnd d₂ ∈ A
      · simp only [f, h₁, h₂, dite_true, Sum.inl.injEq, Subtype.mk.injEq] at h
        exact Quotient.sound (rotWSub_sameCycle_of_whiteEnd_eq Γ h₁ h)
      · simp [f, h₁, h₂] at h
      · simp [f, h₁, h₂] at h
      · simp only [f, h₁, h₂, dite_false, Sum.inr.injEq, Subtype.mk.injEq] at h
        subst h; rfl
    · rintro (⟨w, hw⟩ | ⟨d, hd⟩)
      · obtain ⟨d, rfl⟩ := Γ.whiteEnd_surjective w
        exact ⟨Quotient.mk _ d, by simp [φ, f, hw]⟩
      · exact ⟨Quotient.mk _ d, by simp [φ, f, hd]⟩
  have horb : TauCeti.orbitCount σ =
      A.card + (Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d ∉ A)).card := by
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij),
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Γ.E))
    (fun d : Γ.E ↦ Γ.whiteEnd d ∈ A)
  rw [Finset.card_univ] at hpart
  rw [horb, toHypergraph_subDeg]; omega

private lemma card_orbitRel_rotWSub_eq_compCount (Γ : TauCeti.BipartiteRibbonGraph.{u})
    (A : Finset Γ.W) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {rotWSub Γ A, Γ.rotB}) Γ.E) =
      (toHypergraph Γ).compCount A := by
  classical
  let H := toHypergraph Γ
  let K := Subgroup.closure {rotWSub Γ A, Γ.rotB}
  let G := H.toMultiHypergraph.edgeSub (A : Set Γ.W)
  have hE_G : G.edgeSet = (fun w : Γ.W ↦ (H.support w : Set Γ.B)) '' (A : Set Γ.W) := by
    rw [MultiHypergraph.edgeSub_edgeSet, H.toMultiHypergraph_edges, toHypergraph_edges]; simp
  let φ₀ : Γ.E → G.components := fun d ↦
    ⟨G.componentOf (Γ.blackEnd d), G.componentOf_mem_components (by simp [G, H])⟩
  let S : Subgroup (Equiv.Perm Γ.E) :=
    { carrier := {g | ∀ d, φ₀ (g d) = φ₀ d}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {g h} hg hh d ↦ (hg (h d)).trans (hh d)
      inv_mem' := fun {g} hg d ↦ by simpa using (hg (g⁻¹ d)).symm }
  have hKS : K ≤ S := by
    rw [Subgroup.closure_le]; rintro g (rfl | rfl) d
    · by_cases hd : Γ.whiteEnd d ∈ A
      · apply Subtype.ext
        rw [rotWSub_apply, ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
        have hwG : (H.support (Γ.whiteEnd d) : Set Γ.B) ∈ G.edgeSet :=
          hE_G ▸ ⟨Γ.whiteEnd d, hd, rfl⟩
        have hb₁ : Γ.blackEnd d ∈ (H.support (Γ.whiteEnd d) : Set Γ.B) := by
          rw [Finset.mem_coe, H.mem_support_iff, mem_toHypergraph_inc_iff]; exact ⟨d, rfl, rfl⟩
        have hb₂ : Γ.blackEnd (Γ.rotW d) ∈ (H.support (Γ.whiteEnd d) : Set Γ.B) := by
          rw [Finset.mem_coe, H.mem_support_iff, mem_toHypergraph_inc_iff]
          exact ⟨Γ.rotW d, Γ.whiteEnd_rotW d, rfl⟩
        exact (G.componentOf_eq_componentOf_iff (by simp [G, H])).mpr
          (_root_.Hypergraph.VertReachable.of_mem_edgeSet hwG hb₂ hb₁)
      · rw [rotWSub_apply, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    · apply Subtype.ext; simp [φ₀]
  let φ : MulAction.orbitRel.Quotient K Γ.E → G.components :=
    Quotient.lift φ₀ fun d₁ d₂ hab ↦ by
      obtain ⟨g, rfl⟩ := (show d₁ ∈ MulAction.orbit K d₂ from hab); exact hKS g.2 d₂
  have horb_black : ∀ {d₁ d₂ : Γ.E}, Γ.blackEnd d₁ = Γ.blackEnd d₂ →
      Quotient.mk (MulAction.orbitRel K Γ.E) d₁ = Quotient.mk _ d₂ := fun hb ↦ by
    obtain ⟨k, rfl⟩ := Γ.blackEnd_eq_blackEnd_iff.mp hb
    have hmem : Γ.rotB ^ k ∈ K := zpow_mem (Subgroup.subset_closure (by simp)) k
    exact (Quotient.sound (show (Γ.rotB ^ k) _ ∈ MulAction.orbit K _ from ⟨⟨_, hmem⟩, rfl⟩)).symm
  have horb_white : ∀ {d₁ d₂ : Γ.E}, Γ.whiteEnd d₁ ∈ A → Γ.whiteEnd d₁ = Γ.whiteEnd d₂ →
      Quotient.mk (MulAction.orbitRel K Γ.E) d₁ = Quotient.mk _ d₂ := fun hd₁ hw ↦ by
    obtain ⟨k, rfl⟩ := rotWSub_sameCycle_of_whiteEnd_eq Γ hd₁ hw
    have hmem : (rotWSub Γ A) ^ k ∈ K := zpow_mem (Subgroup.subset_closure (by simp)) k
    exact (Quotient.sound (show ((rotWSub Γ A) ^ k) _ ∈ MulAction.orbit K _ from
      ⟨⟨_, hmem⟩, rfl⟩)).symm
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    obtain ⟨-, -, hrel⟩ :=
      (G.componentOf_eq_componentOf_iff (by simp [G, H])).mp (congrArg Subtype.val h)
    have hgen : ∀ {b₁ b₂ : Γ.B}, Relation.ReflTransGen G.Adj b₁ b₂ →
        ∀ e₁ e₂ : Γ.E, Γ.blackEnd e₁ = b₁ → Γ.blackEnd e₂ = b₂ →
        Quotient.mk (MulAction.orbitRel K Γ.E) e₁ = Quotient.mk _ e₂ := by
      intro b₁ b₂ hrel; induction hrel with
      | refl => exact fun e₁ e₂ he₁ he₂ ↦ horb_black (he₁.trans he₂.symm)
      | @tail x y _ hadj ih =>
        intro e₁ e₂ he₁ he₂
        rw [_root_.Hypergraph.Adj, hE_G] at hadj
        obtain ⟨_, ⟨w, hwA, rfl⟩, hx, hy⟩ := hadj
        rw [Finset.mem_coe, H.mem_support_iff, mem_toHypergraph_inc_iff] at hx hy
        obtain ⟨c₁, hc₁w, hc₁b⟩ := hx; obtain ⟨c₂, hc₂w, hc₂b⟩ := hy
        exact (ih e₁ c₁ he₁ hc₁b).trans
          ((horb_white (hc₁w ▸ hwA) (hc₁w.trans hc₂w.symm)).trans
            (horb_black (hc₂b.trans he₂.symm)))
    exact hgen hrel d₁ d₂ rfl rfl
  have hsurj : Function.Surjective φ := fun ⟨C, hC⟩ ↦ by
    obtain ⟨b, _, rfl⟩ := G.mem_components_iff.mp hC
    obtain ⟨d, rfl⟩ := Γ.blackEnd_surjective b
    exact ⟨Quotient.mk _ d, rfl⟩
  rw [Hypergraph.compCount_def, MultiHypergraph.edgeCompCount_def,
    _root_.Hypergraph.componentCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

lemma toHypergraph_totalCompCount (Γ : TauCeti.BipartiteRibbonGraph.{u}) :
    (toHypergraph Γ).totalCompCount = Fintype.card Γ.ConnectedComponent := by
  have huniv : rotWSub Γ Finset.univ = Γ.rotW := by ext d; simp [rotWSub_apply]
  rw [Hypergraph.totalCompCount_def, toHypergraph_edges,
    ← card_orbitRel_rotWSub_eq_compCount Γ Finset.univ, huniv, Set.pair_comm,
    Γ.closure_pair_eq_rotationGroup, Nat.card_eq_fintype_card]

private lemma planar_subset_euler_eq {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hΓ : IsPlanarHypermap Γ) (A : Finset Γ.W) :
    A.card + (toHypergraph Γ).order + TauCeti.orbitCount (Γ.rotB * rotWSub Γ A) =
      2 * (toHypergraph Γ).compCount A + (toHypergraph Γ).subDeg A := by
  have hface : TauCeti.orbitCount (Γ.rotB * Γ.rotW) = Γ.faceCount := by
    rw [TauCeti.orbitCount_mul_comm, ← Equiv.Perm.orbitCount_inv, ← Γ.facePerm_def,
      TauCeti.orbitCount_def, Nat.card_eq_fintype_card, Γ.faceCount_def]
  have hplan : TauCeti.orbitCount Γ.rotW + TauCeti.orbitCount Γ.rotB +
        TauCeti.orbitCount (Γ.rotB * Γ.rotW) =
      Nat.card Γ.E +
        2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {Γ.rotW, Γ.rotB}) Γ.E) := by
    have hχ := hΓ
    rw [isPlanarHypermap_def, Γ.eulerChar_def] at hχ
    rw [orbitCount_rotW, orbitCount_rotB, hface, Nat.card_eq_fintype_card, Set.pair_comm,
      Γ.closure_pair_eq_rotationGroup, Nat.card_eq_fintype_card]
    change Fintype.card Γ.W + Fintype.card Γ.B + Γ.faceCount =
      Fintype.card Γ.E + 2 * Fintype.card Γ.ConnectedComponent
    omega
  have heul := euler_eq_restrictPerm
    (Finset.univ.filter (fun x : Γ.E ↦ ¬ (Γ.whiteEnd x ∈ A) ∧ Γ.rotW x ≠ x)).card
    Γ.rotW Γ.rotB (fun d ↦ Γ.whiteEnd d ∈ A) (by simp) le_rfl hplan
  change TauCeti.orbitCount (rotWSub Γ A) + TauCeti.orbitCount Γ.rotB +
        TauCeti.orbitCount (Γ.rotB * rotWSub Γ A) =
      Nat.card Γ.E +
        2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {rotWSub Γ A, Γ.rotB}) Γ.E)
    at heul
  rw [orbitCount_rotB, ← toHypergraph_order, Nat.card_eq_fintype_card,
    card_orbitRel_rotWSub_eq_compCount] at heul
  have horb := orbitCount_rotWSub_add_subDeg Γ A
  omega

private lemma rotWSub_compl_mul_rotWSub (Γ : TauCeti.BipartiteRibbonGraph.{u}) (A : Finset Γ.W) :
    rotWSub Γ (Finset.univ \ A) * rotWSub Γ A = Γ.rotW := by
  ext d; simp only [Equiv.Perm.mul_apply, rotWSub_apply]
  by_cases hd : Γ.whiteEnd d ∈ A <;> simp [hd]

private lemma orbitCount_dual_rotB_mul_rotWSub (Γ : TauCeti.BipartiteRibbonGraph.{u})
    (B : Finset Γ.W) :
    TauCeti.orbitCount ((planarDual Γ).rotB *
        rotWSub (planarDual Γ) (B : Finset (planarDual Γ).W)) =
      TauCeti.orbitCount (Γ.rotB * rotWSub Γ (Finset.univ \ B)) := by
  have hB : B = Finset.univ \ (Finset.univ \ B) :=
    (Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)).symm
  have hrotWSub : (rotWSub (planarDual Γ) (B : Finset (planarDual Γ).W) : Equiv.Perm Γ.E) =
      rotWSub Γ (Finset.univ \ (Finset.univ \ B)) := by
    rw [← hB]; rfl
  change TauCeti.orbitCount (((planarDual Γ).rotB : Equiv.Perm Γ.E) *
      (rotWSub (planarDual Γ) (B : Finset (planarDual Γ).W) : Equiv.Perm Γ.E)) =
    TauCeti.orbitCount (Γ.rotB * rotWSub Γ (Finset.univ \ B))
  rw [planarDual_rotB_eq, hrotWSub, TauCeti.orbitCount_mul_comm Γ.facePerm, Γ.facePerm_def,
    ← rotWSub_compl_mul_rotWSub Γ (Finset.univ \ B)]
  have hconj : rotWSub Γ (Finset.univ \ (Finset.univ \ B)) *
        (rotWSub Γ (Finset.univ \ (Finset.univ \ B)) * rotWSub Γ (Finset.univ \ B) * Γ.rotB)⁻¹ =
      rotWSub Γ (Finset.univ \ (Finset.univ \ B)) * (rotWSub Γ (Finset.univ \ B) * Γ.rotB)⁻¹ *
        (rotWSub Γ (Finset.univ \ (Finset.univ \ B)))⁻¹ := by group
  rw [hconj, TauCeti.orbitCount_conj, Equiv.Perm.orbitCount_inv, TauCeti.orbitCount_mul_comm]

private lemma planarDual_exponents_eq {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hΓ : IsPlanarHypermap Γ) (B : Finset Γ.W) :
    (toHypergraph (planarDual Γ)).subDeg (B : Finset (planarDual Γ).W) +
        (toHypergraph (planarDual Γ)).compCount (B : Finset (planarDual Γ).W) -
        ((toHypergraph (planarDual Γ)).order + B.card) =
      (toHypergraph Γ).compCount (Finset.univ \ B) - (toHypergraph Γ).totalCompCount ∧
    (toHypergraph (planarDual Γ)).compCount (B : Finset (planarDual Γ).W) -
        (toHypergraph (planarDual Γ)).totalCompCount =
      (toHypergraph Γ).subDeg (Finset.univ \ B) + (toHypergraph Γ).compCount (Finset.univ \ B) -
        ((toHypergraph Γ).order + (Finset.univ \ B).card) := by
  have he1 := planar_subset_euler_eq hΓ (Finset.univ \ B)
  have he2 := planar_subset_euler_eq hΓ.planarDual B
  rw [orbitCount_dual_rotB_mul_rotWSub Γ B] at he2
  have hχ := hΓ
  rw [isPlanarHypermap_def, Γ.eulerChar_def, ← card_planarDual_B, ← toHypergraph_order,
    ← toHypergraph_order (planarDual Γ), ← toHypergraph_totalCompCount] at hχ
  have htot_eq : (toHypergraph (planarDual Γ)).totalCompCount =
      (toHypergraph Γ).totalCompCount := by
    rw [toHypergraph_totalCompCount, toHypergraph_totalCompCount,
      card_planarDual_connectedComponent]
  have hcard_sum : (Finset.univ \ B).card + B.card = Fintype.card Γ.W := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rwa [Finset.card_univ] at hc
  have hdeg_eq : (toHypergraph (planarDual Γ)).subDeg B = (toHypergraph Γ).subDeg B := by
    rw [toHypergraph_subDeg, toHypergraph_subDeg]
  have hdeg_sum : (toHypergraph Γ).subDeg (Finset.univ \ B) +
      (toHypergraph (planarDual Γ)).subDeg B = Fintype.card Γ.E := by
    rw [hdeg_eq, toHypergraph_subDeg, toHypergraph_subDeg]
    have hfilt : Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d ∈ Finset.univ \ B) =
        Finset.univ.filter (fun d : Γ.E ↦ Γ.whiteEnd d ∉ B) := by ext d; simp
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Γ.E))
      (fun d : Γ.E ↦ Γ.whiteEnd d ∈ B)
    rw [Finset.card_univ] at hpart
    rw [hfilt]; omega
  have hk₁ := (toHypergraph Γ).totalCompCount_le_compCount (Finset.subset_univ (Finset.univ \ B))
  have hk₂ := (toHypergraph (planarDual Γ)).totalCompCount_le_compCount (Finset.subset_univ B)
  have hn₁ := (toHypergraph Γ).order_add_card_le_subDeg_add_compCount
    (toHypergraph_hasNonemptyEdges Γ) (Finset.subset_univ (Finset.univ \ B))
  have hn₂ := (toHypergraph (planarDual Γ)).order_add_card_le_subDeg_add_compCount
    (toHypergraph_hasNonemptyEdges (planarDual Γ)) (Finset.subset_univ B)
  omega

/-- Planar hypermap vertex-face duality for `T_HG`: for any planar hypermap `Γ`,
`T_HG(H(Γ); x, y) = T_HG(H(Γ^*); y, x)`. -/
theorem hyperTuttePoly_planarDual {Γ : TauCeti.BipartiteRibbonGraph.{u}}
    (hΓ : IsPlanarHypermap Γ) :
    hyperTuttePoly (toHypergraph Γ) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (hyperTuttePoly (toHypergraph (planarDual Γ))) := by
  rw [hyperTuttePoly_def, hyperTuttePoly_def, map_sum, toHypergraph_edges, toHypergraph_edges]
  change ∑ A ∈ (Finset.univ : Finset Γ.W).powerset, _ =
    ∑ B ∈ (Finset.univ : Finset Γ.W).powerset,
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
        ((X₂ - 1) ^ ((toHypergraph (planarDual Γ)).compCount
            (B : Finset (planarDual Γ).W) -
            (toHypergraph (planarDual Γ)).totalCompCount) *
          (Y₂ - 1) ^ ((toHypergraph (planarDual Γ)).subDeg
            (B : Finset (planarDual Γ).W) +
            (toHypergraph (planarDual Γ)).compCount (B : Finset (planarDual Γ).W) -
              ((toHypergraph (planarDual Γ)).order + B.card)))
  have hswap0 : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) X₂ = Y₂ := by simp
  have hswap1 : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) Y₂ = X₂ := by simp
  symm
  refine Finset.sum_nbij (fun B : Finset Γ.W ↦ Finset.univ \ B) ?_ ?_ ?_ ?_
  · intro B _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro B₁ _ B₂ _ hEq
    have hs := congrArg (fun S : Finset Γ.W ↦ Finset.univ \ S) hEq
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ B₁),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ B₂)] using hs
  · intro A _
    exact ⟨Finset.univ \ A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.subset_univ _)),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)⟩
  · intro B _
    obtain ⟨hexpX, hexpY⟩ := planarDual_exponents_eq hΓ B
    simp only [map_mul, map_pow, map_sub, map_one, hswap0, hswap1]
    rw [hexpX, hexpY, mul_comm]

/-- Ring-evaluation form of planar hypermap vertex-face duality:
`T_HG(H(Γ); x, y) = T_HG(H(Γ^*); y, x)`. -/
theorem eval₂_hyperTuttePoly_planarDual {R : Type*} [CommRing R]
    {Γ : TauCeti.BipartiteRibbonGraph.{u}} (hΓ : IsPlanarHypermap Γ) (x y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![x, y] (hyperTuttePoly (toHypergraph Γ)) =
      MvPolynomial.eval₂ (Int.castRingHom R) ![y, x]
        (hyperTuttePoly (toHypergraph (planarDual Γ))) := by
  rw [hyperTuttePoly_planarDual hΓ, MvPolynomial.eval₂_rename]
  congr 1; ext i; fin_cases i <;> rfl

end PlanarDuality

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Explicit degree-`5` planar hypermap on `3` black vertices (`(0 3)(1 4)(2)`) and `2` hyperedges
(`(0 1 2)` of degree `3` and `(3 4)` of degree `2`), with `2` faces (`(0 4 2)` and `(1 3)`). -/
def planarThetaHypermap : TauCeti.BipartiteRibbonGraph :=
  (TauCeti.PermutationTriple.ofTwo
    (Equiv.swap (0 : Fin 5) 3 * Equiv.swap 1 4)
    (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1 * Equiv.swap 3 4)).ribbonGraph

/-- Joint non-vacuity check: `planarThetaHypermap` is a connected planar hypermap whose
associated hypergraph has `3` vertices, `2` hyperedges, satisfies the standing hypothesis
`HasDegGtOne`, contains a hyperedge of degree `3`, and satisfies both deletion-contraction and
planar duality non-trivially. -/
theorem planarThetaHypermap_nonvacuity :
    IsPlanarHypermap planarThetaHypermap ∧
      (toHypergraph planarThetaHypermap).order = 3 ∧
      (toHypergraph planarThetaHypermap).size = 2 ∧
      (toHypergraph planarThetaHypermap).HasDegGtOne ∧
      (∃ e ∈ (toHypergraph planarThetaHypermap).edges,
        3 ≤ (toHypergraph planarThetaHypermap).edgeDeg e) ∧
      hyperTuttePoly (toHypergraph planarThetaHypermap) =
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (hyperTuttePoly (toHypergraph (planarDual planarThetaHypermap))) := by
  let σ0 : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 4
  let σ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 4
  have hχ : planarThetaHypermap.eulerChar = 2 := by decide
  have hconn : planarThetaHypermap.IsConnected := by
    rw [planarThetaHypermap, TauCeti.PermutationTriple.isConnected_ribbonGraph,
      TauCeti.PermutationTriple.isConnected_iff]
    refine ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
    have h0 := TauCeti.PermutationTriple.σ0_mem_monodromyGroup
      (TauCeti.PermutationTriple.ofTwo σ0 σ1)
    have h1 := TauCeti.PermutationTriple.σ1_mem_monodromyGroup
      (TauCeti.PermutationTriple.ofTwo σ0 σ1)
    have reach0 : ∀ z : Fin 5, z ∈ MulAction.orbit
        (TauCeti.PermutationTriple.ofTwo σ0 σ1).monodromyGroup (0 : Fin 5) := by
      intro z; fin_cases z
      · exact ⟨1, rfl⟩
      · exact ⟨⟨σ1, h1⟩, show σ1 0 = 1 by decide⟩
      · exact ⟨⟨σ1 * σ1, mul_mem h1 h1⟩, show (σ1 * σ1) 0 = 2 by decide⟩
      · exact ⟨⟨σ0, h0⟩, show σ0 0 = 3 by decide⟩
      · exact ⟨⟨σ0 * σ1, mul_mem h0 h1⟩, show (σ0 * σ1) 0 = 4 by decide⟩
    change y ∈ MulAction.orbit _ x
    rw [MulAction.orbit_eq_iff.mpr (reach0 x)]
    exact reach0 y
  have hplan : IsPlanarHypermap planarThetaHypermap :=
    (isPlanarHypermap_iff_genus_eq_zero hconn).mpr (by
      rw [TauCeti.BipartiteRibbonGraph.genus_def, hχ]; decide)
  have hord : (toHypergraph planarThetaHypermap).order = 3 := by rw [toHypergraph_order]; decide
  have hsz : (toHypergraph planarThetaHypermap).size = 2 := by rw [toHypergraph_size]; decide
  have hgt1 : (toHypergraph planarThetaHypermap).HasDegGtOne := by
    intro w _
    change 1 < Multiset.card ((Finset.univ.filter
      (fun d : planarThetaHypermap.E ↦ planarThetaHypermap.whiteEnd d = w)).val.map
      planarThetaHypermap.blackEnd)
    revert w; decide
  have hdeg3 : ∃ e ∈ (toHypergraph planarThetaHypermap).edges,
      3 ≤ (toHypergraph planarThetaHypermap).edgeDeg e := by
    let e0 : planarThetaHypermap.W :=
      planarThetaHypermap.whiteEnd (0 : Fin 5)
    refine ⟨e0, Finset.mem_univ _, ?_⟩
    change 3 ≤ Multiset.card ((Finset.univ.filter (fun d : planarThetaHypermap.E ↦
      planarThetaHypermap.whiteEnd d =
        planarThetaHypermap.whiteEnd (0 : Fin 5))).val.map
      planarThetaHypermap.blackEnd)
    decide
  exact ⟨hplan, hord, hsz, hgt1, hdeg3, hyperTuttePoly_planarDual hplan⟩

end NonVacuity

end Papers.arxiv_2607_16334
