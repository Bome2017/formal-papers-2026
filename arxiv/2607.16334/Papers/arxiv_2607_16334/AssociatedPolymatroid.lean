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

public import Papers.arxiv_2607_16334.HyperTutte

/-!
# Hypergraphs as Polymatroids and Distinguishing Power of Invariants

This module formalizes Subsection 4.1 (`sec: Hypergraphs`) and the invariant-comparison relations
(`def: dist power` in Section 5.2) of Berrekkal, Ellis-Monaghan, and Moody (`arXiv:2607.16334v1`)
under standard Lean axioms:

## Main declarations
- `Hypergraph.associatedPolymatroid`: the associated polymatroid `P_H` on `E(H)` with rank
  `r(A) = v(H) - κ_H(A)`.
- `Hypergraph.associatedPolymatroid_deleteEdge`, `Hypergraph.associatedPolymatroid_contractEdge`,
  `Hypergraph.associatedPolymatroid_contractEdge_iso`: deletion-contraction compatibility between
  hypergraphs and their associated polymatroids (`prop: hyper-poly-bridge`).
- `Hypergraph.associatedPolymatroid_subHypergraph`,
  `Hypergraph.associatedPolymatroid_disjointUnion`,
  `Hypergraph.associatedPolymatroid_vertexJoin`: restriction, disjoint-union, and vertex-join
  compatibility with `Polymatroid.restrict` and `Polymatroid.sum`.
- `minorClosed_associatedPolymatroid`: minor-closure of `{P_H : H ∈ 𝓗}` for any minor-closed
  hypergraph class `𝓗`.
- `Hypergraph.isKPolymatroid_associatedPolymatroid`,
  `hyperTuttePoly_eq_kPolyTutte_of_isUniform`: `(k + 1)`-uniform hypergraphs induce
  `k`-polymatroids and satisfy `T_HG(H; x, y) = T_k(P_H; x, y)` (`THG2`).
- `Hypergraph.totalDeg`, `Hypergraph.globalParams`, `Hypergraph.SameGlobalParams`: global
  hypergraph parameters `(v(H), κ(H), e(H), d(H))`.
- `LessDistinguishing`, `EquallyDistinguishing`, `Incomparable`, `LessDistinguishingOn`,
  `EquallyDistinguishingOn`, `IncomparableOn`: distinguishing-power order and incomparability on
  hypergraph invariants (`def: dist power`).

## Source correspondence
- `prop: hyper-poly-bridge` (Section 4.1): `Hypergraph.associatedPolymatroid`,
  `Hypergraph.associatedPolymatroid_deleteEdge`, `Hypergraph.associatedPolymatroid_contractEdge`,
  `Hypergraph.associatedPolymatroid_contractEdge_iso`.
- Minor-closed corollary (Section 4.1, line 1316): `minorClosed_associatedPolymatroid`.
- Uniform specialization `T_HG(H; x, y) = T_k(P_H; x, y)` (Section 4.1, lines 1321–1338):
  `Hypergraph.isKPolymatroid_associatedPolymatroid`, `hyperTuttePoly_eq_kPolyTutte_of_isUniform`.
- `def: dist power` (Section 5.2): `LessDistinguishing`, `EquallyDistinguishing`, `Incomparable`,
  `LessDistinguishingOn`, `EquallyDistinguishingOn`, `IncomparableOn`, `incomparable_iff`,
  `incomparableOn_iff`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_16334

open scoped BigOperators Finset

/-! ### 1. Associated Polymatroid `P_H` and Minor Compatibility -/

namespace Hypergraph

section AssociatedPolymatroid

universe u v u₁ v₁ u₂ v₂
variable {V : Type u} {E : Type v} {V₁ : Type u₁} {E₁ : Type v₁} {V₂ : Type u₂} {E₂ : Type v₂}

/-- The associated polymatroid `P_H` of a hypergraph `H = (V, E)` on groundset `E(H)`, with rank
function `r(A) = v(H) - κ_H(A)` realized via `H.toMultiHypergraph.toPolymatroid`. -/
noncomputable def associatedPolymatroid (H : Hypergraph V E) : Polymatroid E :=
  H.toMultiHypergraph.toPolymatroid

lemma associatedPolymatroid_def (H : Hypergraph V E) :
    H.associatedPolymatroid = H.toMultiHypergraph.toPolymatroid := by rfl

@[simp] lemma associatedPolymatroid_ground (H : Hypergraph V E) :
    H.associatedPolymatroid.E = (H.edges : Set E) := by
  rw [associatedPolymatroid_def, MultiHypergraph.toPolymatroid_ground, toMultiHypergraph_edges]

@[simp] lemma groundFinset_associatedPolymatroid (H : Hypergraph V E) :
    groundFinset H.associatedPolymatroid = H.edges := by
  ext e; simp

lemma card_ground_associatedPolymatroid (H : Hypergraph V E) :
    H.associatedPolymatroid.E.ncard = H.size := by
  rw [← card_groundFinset, groundFinset_associatedPolymatroid, size_def]

@[simp] lemma associatedPolymatroid_rk (H : Hypergraph V E) (A : Finset E) :
    H.associatedPolymatroid.rk (A : Set E) = H.order - H.compCount A := by
  rw [associatedPolymatroid_def, MultiHypergraph.toPolymatroid_rk, toMultiHypergraph_verts,
    order_def, compCount_def]

lemma associatedPolymatroid_rk_set (H : Hypergraph V E) (S : Set E) :
    H.associatedPolymatroid.rk S = H.order - H.toMultiHypergraph.edgeCompCount S := by
  rw [associatedPolymatroid_def, MultiHypergraph.toPolymatroid_rk, toMultiHypergraph_verts,
    order_def]

@[simp] lemma associatedPolymatroid_r (H : Hypergraph V E) :
    H.associatedPolymatroid.r = H.order - H.totalCompCount := by
  rw [associatedPolymatroid_def, MultiHypergraph.toPolymatroid_r, toMultiHypergraph_verts,
    toMultiHypergraph_edges, order_def, totalCompCount_def, compCount_def]

lemma associatedPolymatroid_rk_singleton {H : Hypergraph V E} {e : E} (he : e ∈ H.edges) :
    H.associatedPolymatroid.rk {e} = H.distinctDeg e - 1 := by
  rw [associatedPolymatroid_def,
    MultiHypergraph.toPolymatroid_rk_singleton_of_mem (by simpa using he),
    toMultiHypergraph_inc, distinctDeg_def]

/-- Deletion compatibility (`prop: hyper-poly-bridge`, deletion part):
`P_{H \ e} = P_H \ {e}`. -/
@[simp] theorem associatedPolymatroid_deleteEdge (H : Hypergraph V E) (e : E) :
    (H.deleteEdge e).associatedPolymatroid = H.associatedPolymatroid.delete {e} := by
  rw [associatedPolymatroid_def, associatedPolymatroid_def, deleteEdge_toMultiHypergraph,
    MultiHypergraph.deleteEdge_toPolymatroid]

private lemma toPolymatroid_contract_congr {r₁ r₂ : V → V → Prop} (hr : r₁ = r₂)
    (M : MultiHypergraph V E) (e : E) :
    ((M.contract (Quot.mk r₁)).deleteEdge e).toPolymatroid =
      ((M.contract (Quot.mk r₂)).deleteEdge e).toPolymatroid := by
  subst hr; rfl

/-- Contraction compatibility (`prop: hyper-poly-bridge`, equality on ground type `E`):
`P_{H / e} = P_H / {e}`. -/
@[simp] theorem associatedPolymatroid_contractEdge (H : Hypergraph V E) (e : E) :
    (H.contractEdge e).associatedPolymatroid = H.associatedPolymatroid.contract {e} := by
  have hrel : H.contractRel e = H.toMultiHypergraph.contractRel e := by
    ext u v; simp [contractRel_def, MultiHypergraph.contractRel_def]
  rw [associatedPolymatroid_def, contractEdge_toMultiHypergraph,
    toPolymatroid_contract_congr hrel, ← MultiHypergraph.contractEdge_def,
    MultiHypergraph.contractEdge_toPolymatroid, ← associatedPolymatroid_def]

/-- Explicit polymatroid isomorphism `P_{H / e} ≅ P_H / {e}` (`prop: hyper-poly-bridge`). -/
noncomputable def associatedPolymatroid_contractEdge_iso (H : Hypergraph V E) (e : E) :
    (H.contractEdge e).associatedPolymatroid.Iso (H.associatedPolymatroid.contract {e}) :=
  H.associatedPolymatroid_contractEdge e ▸ Polymatroid.Iso.refl _

/-- Existence of a polymatroid isomorphism `P_{H / e} ≅ P_H / {e}` (`prop: hyper-poly-bridge`). -/
theorem associatedPolymatroid_contractEdge_isIso (H : Hypergraph V E) (e : E) :
    (H.contractEdge e).associatedPolymatroid.IsIso (H.associatedPolymatroid.contract {e}) :=
  ⟨H.associatedPolymatroid_contractEdge_iso e⟩

/-- Spanning-subhypergraph compatibility: `P_{H|_A} = P_H|_A`. -/
@[simp] theorem associatedPolymatroid_subHypergraph (H : Hypergraph V E) (A : Finset E) :
    (H.subHypergraph A).associatedPolymatroid = H.associatedPolymatroid.restrict (A : Set E) := by
  refine Polymatroid.ext ?_ fun X hX ↦ ?_
  · ext e; simp
  · rw [associatedPolymatroid_ground] at hX
    have hfin : X.Finite := (H.subHypergraph A).edges.finite_toSet.subset hX
    let B : Finset E := hfin.toFinset
    have hXB : (B : Set E) = X := hfin.coe_toFinset
    have hBA : B ⊆ A := fun e he ↦
      (mem_subHypergraph_edges_iff.mp (hX (hXB ▸ he))).2
    have hXsub : X ⊆ H.associatedPolymatroid.E ∩ (A : Set E) := fun e he ↦ by
      obtain ⟨heE, heA⟩ := mem_subHypergraph_edges_iff.mp (hX he)
      exact ⟨by simpa using heE, heA⟩
    rw [← hXB, associatedPolymatroid_rk, subHypergraph_order,
      subHypergraph_compCount_of_subset hBA,
      Polymatroid.restrict_rk_of_subset _ (hXB.symm ▸ hXsub), associatedPolymatroid_rk]

/-- Type parameter compatibility: `Δ_{P_H}(e) = Δ_H(e)`. -/
@[simp] lemma polyDelta_associatedPolymatroid (H : Hypergraph V E) (e : E) :
    polyDelta H.associatedPolymatroid e = H.delta e := by
  rw [polyDelta_def, ← associatedPolymatroid_deleteEdge, associatedPolymatroid_r,
    associatedPolymatroid_r, deleteEdge_order, delta_def]
  have h1 := H.compCount_le_order H.edges
  have h2 := (H.deleteEdge e).compCount_le_order (H.deleteEdge e).edges
  have h3 := H.totalCompCount_le_deleteEdge_totalCompCount e
  rw [← totalCompCount_def] at h1 h2
  rw [deleteEdge_order] at h2
  omega

/-- Associated polymatroid of a `(k + 1)`-uniform hypergraph is a `k`-polymatroid. -/
theorem isKPolymatroid_associatedPolymatroid {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) : H.associatedPolymatroid.IsKPolymatroid k := by
  intro e he
  have he' : e ∈ H.edges := by simpa using he
  rw [associatedPolymatroid_rk_singleton he']
  have hd : H.distinctDeg e ≤ k + 1 := hH e he' ▸ H.distinctDeg_le_edgeDeg e
  omega

/-- Multiplicity parameter compatibility on a `(k + 1)`-uniform hypergraph: for `e ∈ E(H)`,
`m_{P_H}(e) = m_H(e) = (k + 1) - v(e)`. -/
lemma polyMult_associatedPolymatroid {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) {e : E} (he : e ∈ H.edges) :
    polyMult k H.associatedPolymatroid e = H.multiplicity e := by
  rw [polyMult_def, associatedPolymatroid_rk_singleton he, multiplicity_def, hH e he]
  have hv1 : 1 ≤ H.distinctDeg e :=
    H.one_le_distinctDeg_of_one_le_edgeDeg (by rw [hH e he]; omega)
  have hvk : H.distinctDeg e ≤ k + 1 := hH e he ▸ H.distinctDeg_le_edgeDeg e
  omega

/-- Disjoint-union compatibility: `P_{H₁ ∪ H₂} = P_{H₁} ⊕ P_{H₂}`. -/
@[simp] theorem associatedPolymatroid_disjointUnion (H₁ : Hypergraph V₁ E₁)
    (H₂ : Hypergraph V₂ E₂) :
    (H₁.disjointUnion H₂).associatedPolymatroid =
      H₁.associatedPolymatroid.sum H₂.associatedPolymatroid := by
  refine Polymatroid.ext ?_ fun X hX ↦ ?_
  · ext e; cases e <;> simp
  · rw [associatedPolymatroid_ground] at hX
    have hfin : X.Finite := (H₁.disjointUnion H₂).edges.finite_toSet.subset hX
    let A : Finset (E₁ ⊕ E₂) := hfin.toFinset
    have hXA : (A : Set (E₁ ⊕ E₂)) = X := hfin.coe_toFinset
    let A₁ := (splitEdges A).1
    let A₂ := (splitEdges A).2
    have hsplit : A₁.disjSum A₂ = A := disjSum_splitEdges A
    have hpre1 : Sum.inl ⁻¹' X = (A₁ : Set E₁) := by
      rw [← hXA, ← hsplit]; ext e₁; simp
    have hpre2 : Sum.inr ⁻¹' X = (A₂ : Set E₂) := by
      rw [← hXA, ← hsplit]; ext e₂; simp
    rw [Polymatroid.sum_rk, hpre1, hpre2, ← hXA, ← hsplit, associatedPolymatroid_rk,
      associatedPolymatroid_rk, associatedPolymatroid_rk, disjointUnion_order,
      disjointUnion_compCount]
    have hle1 := H₁.compCount_le_order A₁
    have hle2 := H₂.compCount_le_order A₂
    omega

/-- One-vertex-join compatibility: for `v₁ ∈ V(H₁)` and `v₂ ∈ V(H₂)`,
`P_{H₁ * H₂} = P_{H₁} ⊕ P_{H₂}`. -/
@[simp] theorem associatedPolymatroid_vertexJoin {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    {v₁ : V₁} {v₂ : V₂} (hv₁ : v₁ ∈ H₁.verts) (hv₂ : v₂ ∈ H₂.verts) :
    (H₁.vertexJoin H₂ v₁ v₂).associatedPolymatroid =
      H₁.associatedPolymatroid.sum H₂.associatedPolymatroid := by
  refine Polymatroid.ext ?_ fun X hX ↦ ?_
  · ext e; cases e <;> simp
  · rw [associatedPolymatroid_ground] at hX
    have hfin : X.Finite := (H₁.vertexJoin H₂ v₁ v₂).edges.finite_toSet.subset hX
    let A : Finset (E₁ ⊕ E₂) := hfin.toFinset
    have hXA : (A : Set (E₁ ⊕ E₂)) = X := hfin.coe_toFinset
    let A₁ := (splitEdges A).1
    let A₂ := (splitEdges A).2
    have hsplit : A₁.disjSum A₂ = A := disjSum_splitEdges A
    have hA₁ : A₁ ⊆ H₁.edges := fun e₁ he₁ ↦ by
      have hin : Sum.inl e₁ ∈ (H₁.vertexJoin H₂ v₁ v₂).edges :=
        hX (by rw [← hXA, ← hsplit]; exact Finset.inl_mem_disjSum.mpr he₁)
      simpa using hin
    have hA₂ : A₂ ⊆ H₂.edges := fun e₂ he₂ ↦ by
      have hin : Sum.inr e₂ ∈ (H₁.vertexJoin H₂ v₁ v₂).edges :=
        hX (by rw [← hXA, ← hsplit]; exact Finset.inr_mem_disjSum.mpr he₂)
      simpa using hin
    have hpre1 : Sum.inl ⁻¹' X = (A₁ : Set E₁) := by
      rw [← hXA, ← hsplit]; ext e₁; simp
    have hpre2 : Sum.inr ⁻¹' X = (A₂ : Set E₂) := by
      rw [← hXA, ← hsplit]; ext e₂; simp
    rw [Polymatroid.sum_rk, hpre1, hpre2, ← hXA, ← hsplit, associatedPolymatroid_rk,
      associatedPolymatroid_rk, associatedPolymatroid_rk]
    have hord := vertexJoin_order_add_one hv₁ hv₂
    have hcomp := vertexJoin_compCount hv₁ hv₂ hA₁ hA₂
    have hle1 := H₁.compCount_le_order A₁
    have hle2 := H₂.compCount_le_order A₂
    omega

/-- Total degree `d(H) = ∑ e ∈ E(H), d(e)` of a hypergraph `H`. -/
def totalDeg (H : Hypergraph V E) : ℕ := H.subDeg H.edges

lemma totalDeg_def (H : Hypergraph V E) : H.totalDeg = H.subDeg H.edges := by rfl

/-- The 4-tuple of global parameters `(v(H), κ(H), e(H), d(H))` of a hypergraph `H`. -/
noncomputable def globalParams (H : Hypergraph V E) : ℕ × ℕ × ℕ × ℕ :=
  (H.order, H.totalCompCount, H.size, H.totalDeg)

lemma globalParams_def (H : Hypergraph V E) :
    H.globalParams = (H.order, H.totalCompCount, H.size, H.totalDeg) := by rfl

/-- Two hypergraphs share the same global parameters if they have the same number of vertices,
connected components, hyperedges, and total degree. -/
def SameGlobalParams (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) : Prop :=
  H₁.order = H₂.order ∧ H₁.totalCompCount = H₂.totalCompCount ∧
    H₁.size = H₂.size ∧ H₁.totalDeg = H₂.totalDeg

@[simp] lemma sameGlobalParams_iff (H₁ : Hypergraph V₁ E₁) (H₂ : Hypergraph V₂ E₂) :
    H₁.SameGlobalParams H₂ ↔
      H₁.order = H₂.order ∧ H₁.totalCompCount = H₂.totalCompCount ∧
        H₁.size = H₂.size ∧ H₁.totalDeg = H₂.totalDeg := by rfl

lemma SameGlobalParams.globalParams_eq {H₁ : Hypergraph V₁ E₁} {H₂ : Hypergraph V₂ E₂}
    (h : H₁.SameGlobalParams H₂) : H₁.globalParams = H₂.globalParams := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [globalParams_def, globalParams_def, h1, h2, h3, h4]

end AssociatedPolymatroid

end Hypergraph

/-! ### 2. Minor-Closed Classes and Uniform Tutte Specialization -/

section BridgeTheorems

universe u v
variable {V : Type u} {E : Type v}

private lemma exists_delete_finset {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hdel : ∀ {W : Type u} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e)) :
    ∀ (D : Finset E) {W : Type u} (H : Hypergraph W E),
      C H → (D : Set E) ⊆ (H.edges : Set E) →
      ∃ (W' : Type u) (H' : Hypergraph W' E),
        C H' ∧ H'.associatedPolymatroid = H.associatedPolymatroid.delete (D : Set E) := by
  intro D
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro W H hCH _
    exact ⟨W, H, hCH, by simp⟩
  | @insert e D he ih =>
    intro W H hCH hsub
    have heE : e ∈ H.edges := hsub (Finset.mem_insert_self e D)
    have hD_sub : (D : Set E) ⊆ ((H.deleteEdge e).edges : Set E) := fun f hf ↦ by
      have hfE : f ∈ H.edges := hsub (Finset.mem_insert_of_mem hf)
      have hne : f ≠ e := fun hEq ↦ he (hEq ▸ hf)
      exact Hypergraph.mem_deleteEdge_edges_iff.mpr ⟨hne, hfE⟩
    obtain ⟨W', H', hCH', hEq⟩ := ih (H.deleteEdge e) (hdel hCH e heE) hD_sub
    refine ⟨W', H', hCH', ?_⟩
    rw [hEq, H.associatedPolymatroid_deleteEdge e, Polymatroid.delete_delete, Finset.coe_insert,
      Set.insert_eq, Set.union_comm]

private lemma exists_contract_finset {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hcon : ∀ {W : Type u} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e)) :
    ∀ (S : Finset E) {W : Type u} (H : Hypergraph W E),
      C H → (S : Set E) ⊆ (H.edges : Set E) →
      ∃ (W' : Type u) (H' : Hypergraph W' E),
        C H' ∧ H'.associatedPolymatroid = H.associatedPolymatroid.contract (S : Set E) := by
  intro S
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro W H hCH _
    exact ⟨W, H, hCH, by simp⟩
  | @insert e S he ih =>
    intro W H hCH hsub
    have heE : e ∈ H.edges := hsub (Finset.mem_insert_self e S)
    have hS_sub : (S : Set E) ⊆ ((H.contractEdge e).edges : Set E) := fun f hf ↦ by
      have hfE : f ∈ H.edges := hsub (Finset.mem_insert_of_mem hf)
      have hne : f ≠ e := fun hEq ↦ he (hEq ▸ hf)
      exact Hypergraph.mem_contractEdge_edges_iff.mpr ⟨hne, hfE⟩
    obtain ⟨W', H', hCH', hEq⟩ := ih (H.contractEdge e) (hcon hCH e heE) hS_sub
    refine ⟨W', H', hCH', ?_⟩
    rw [hEq, H.associatedPolymatroid_contractEdge e, Polymatroid.contract_contract,
      Finset.coe_insert, Set.insert_eq, Set.union_comm]

/-- If `C` is a class of hypergraphs closed under single-hyperedge deletion and contraction, then
its associated polymatroid class `{P_H : H ∈ C}` is minor-closed under `Polymatroid.IsMinor`. -/
theorem minorClosed_associatedPolymatroid {C : ∀ {W : Type u}, Hypergraph W E → Prop}
    (hdel : ∀ {W : Type u} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.deleteEdge e))
    (hcon : ∀ {W : Type u} {H : Hypergraph W E}, C H → ∀ e ∈ H.edges, C (H.contractEdge e))
    {P Q : Polymatroid E}
    (hP : ∃ (W : Type u) (H : Hypergraph W E), C H ∧ H.associatedPolymatroid = P)
    (hQP : Q.IsMinor P) :
    ∃ (W' : Type u) (H' : Hypergraph W' E), C H' ∧ H'.associatedPolymatroid = Q := by
  obtain ⟨W, H, hCH, rfl⟩ := hP
  obtain ⟨S, D, hSE, hDE, hdisj, rfl⟩ := hQP
  rw [H.associatedPolymatroid_ground] at hSE hDE
  have hDfin : D.Finite := H.edges.finite_toSet.subset hDE
  have hSfin : S.Finite := H.edges.finite_toSet.subset hSE
  obtain ⟨W₁, H₁, hCH₁, hEq₁⟩ :=
    exists_delete_finset hdel hDfin.toFinset H hCH (by simpa using hDE)
  rw [hDfin.coe_toFinset] at hEq₁
  have hS_sub₁ : S ⊆ (H₁.edges : Set E) := by
    rw [← H₁.associatedPolymatroid_ground, hEq₁, Polymatroid.delete_ground,
      H.associatedPolymatroid_ground]
    exact fun e he ↦ ⟨hSE he, Set.disjoint_left.mp hdisj he⟩
  obtain ⟨W₂, H₂, hCH₂, hEq₂⟩ :=
    exists_contract_finset hcon hSfin.toFinset H₁ hCH₁ (by simpa using hS_sub₁)
  rw [hSfin.coe_toFinset, hEq₁] at hEq₂
  exact ⟨W₂, H₂, hCH₂, hEq₂⟩

/-- On a `(k + 1)`-uniform hypergraph `H`, the hypergraph Tutte polynomial `T_HG(H; x, y)` agrees
with the `k`-polymatroid Tutte polynomial `T_k(P_H; x, y)` of the associated polymatroid `P_H`. -/
theorem hyperTuttePoly_eq_kPolyTutte_of_isUniform {k : ℕ} {H : Hypergraph V E}
    (hH : H.IsUniform (k + 1)) :
    hyperTuttePoly H = kPolyTutte k H.associatedPolymatroid := by
  rw [hyperTuttePoly_def, kPolyTutte_def, H.groundFinset_associatedPolymatroid,
    H.associatedPolymatroid_r]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : A ⊆ H.edges := Finset.mem_powerset.mp hA
  have hdeg := H.subDeg_eq_mul_card_of_isUniform hH hAE
  have hkA := H.totalCompCount_le_compCount hAE
  have hordA := H.compCount_le_order A
  have hnonneg := H.order_add_card_le_subDeg_add_compCount_of_forall hAE fun e he ↦ by
    rw [hH e (hAE he)]; omega
  rw [H.associatedPolymatroid_rk A, hdeg]
  have hx : H.compCount A - H.totalCompCount =
      (H.order - H.totalCompCount) - (H.order - H.compCount A) := by omega
  have hy : (k + 1) * A.card + H.compCount A - (H.order + A.card) =
      k * A.card - (H.order - H.compCount A) := by
    rw [Nat.add_mul, one_mul]; omega
  rw [hx, hy]

end BridgeTheorems

/-! ### 3. Distinguishing Power of Invariants (`def: dist power`) -/

section DistinguishingPower

variable {α β₁ β₂ : Type*}

/-- `F₁` is less distinguishing than `F₂` on `α` if `F₂ x = F₂ y` implies `F₁ x = F₁ y` for all
`x, y : α`. -/
def LessDistinguishing (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  ∀ ⦃x y : α⦄, F₂ x = F₂ y → F₁ x = F₁ y

@[simp] lemma lessDistinguishing_iff (F₁ : α → β₁) (F₂ : α → β₂) :
    LessDistinguishing F₁ F₂ ↔ ∀ ⦃x y : α⦄, F₂ x = F₂ y → F₁ x = F₁ y := by rfl

/-- `F₁` and `F₂` are equally distinguishing if each is less distinguishing than the other. -/
def EquallyDistinguishing (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  LessDistinguishing F₁ F₂ ∧ LessDistinguishing F₂ F₁

@[simp] lemma equallyDistinguishing_iff (F₁ : α → β₁) (F₂ : α → β₂) :
    EquallyDistinguishing F₁ F₂ ↔ LessDistinguishing F₁ F₂ ∧ LessDistinguishing F₂ F₁ := by rfl

/-- `F₁` and `F₂` are incomparable in distinguishing power if neither is less distinguishing than
the other. -/
def Incomparable (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  ¬ LessDistinguishing F₁ F₂ ∧ ¬ LessDistinguishing F₂ F₁

@[simp] lemma incomparable_iff_not (F₁ : α → β₁) (F₂ : α → β₂) :
    Incomparable F₁ F₂ ↔ ¬ LessDistinguishing F₁ F₂ ∧ ¬ LessDistinguishing F₂ F₁ := by rfl

/-- Equivalent witness characterization of `Incomparable F₁ F₂` (`def: dist power`, line 1939). -/
theorem incomparable_iff (F₁ : α → β₁) (F₂ : α → β₂) :
    Incomparable F₁ F₂ ↔
      (∃ x₁ x₂ : α, F₁ x₁ = F₁ x₂ ∧ F₂ x₁ ≠ F₂ x₂) ∧
        (∃ x₃ x₄ : α, F₂ x₃ = F₂ x₄ ∧ F₁ x₃ ≠ F₁ x₄) := by
  rw [incomparable_iff_not, lessDistinguishing_iff, lessDistinguishing_iff, and_comm]
  push Not
  rfl

/-- `F₁` is less distinguishing than `F₂` restricted to a subset `S : Set α`. -/
def LessDistinguishingOn (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → F₂ x = F₂ y → F₁ x = F₁ y

@[simp] lemma lessDistinguishingOn_iff (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) :
    LessDistinguishingOn S F₁ F₂ ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → F₂ x = F₂ y → F₁ x = F₁ y := by rfl

/-- `F₁` and `F₂` are equally distinguishing on `S : Set α`. -/
def EquallyDistinguishingOn (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  LessDistinguishingOn S F₁ F₂ ∧ LessDistinguishingOn S F₂ F₁

@[simp] lemma equallyDistinguishingOn_iff (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) :
    EquallyDistinguishingOn S F₁ F₂ ↔
      LessDistinguishingOn S F₁ F₂ ∧ LessDistinguishingOn S F₂ F₁ := by rfl

/-- `F₁` and `F₂` are incomparable in distinguishing power on `S : Set α`. -/
def IncomparableOn (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) : Prop :=
  ¬ LessDistinguishingOn S F₁ F₂ ∧ ¬ LessDistinguishingOn S F₂ F₁

@[simp] lemma incomparableOn_iff_not (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) :
    IncomparableOn S F₁ F₂ ↔
      ¬ LessDistinguishingOn S F₁ F₂ ∧ ¬ LessDistinguishingOn S F₂ F₁ := by rfl

/-- Equivalent witness characterization of `IncomparableOn S F₁ F₂`. -/
theorem incomparableOn_iff (S : Set α) (F₁ : α → β₁) (F₂ : α → β₂) :
    IncomparableOn S F₁ F₂ ↔
      (∃ x₁ ∈ S, ∃ x₂ ∈ S, F₁ x₁ = F₁ x₂ ∧ F₂ x₁ ≠ F₂ x₂) ∧
        (∃ x₃ ∈ S, ∃ x₄ ∈ S, F₂ x₃ = F₂ x₄ ∧ F₁ x₃ ≠ F₁ x₄) := by
  rw [incomparableOn_iff_not, lessDistinguishingOn_iff, lessDistinguishingOn_iff, and_comm]
  push Not
  rfl

lemma IncomparableOn.mono {S T : Set α} (hST : S ⊆ T) {F₁ : α → β₁} {F₂ : α → β₂}
    (h : IncomparableOn S F₁ F₂) : IncomparableOn T F₁ F₂ := by
  rw [incomparableOn_iff] at h ⊢
  rcases h with ⟨⟨x₁, hx₁, x₂, hx₂, heq₁, hne₁⟩, ⟨x₃, hx₃, x₄, hx₄, heq₂, hne₂⟩⟩
  exact ⟨⟨x₁, hST hx₁, x₂, hST hx₂, heq₁, hne₁⟩, ⟨x₃, hST hx₃, x₄, hST hx₄, heq₂, hne₂⟩⟩

lemma IncomparableOn.incomparable {S : Set α} {F₁ : α → β₁} {F₂ : α → β₂}
    (h : IncomparableOn S F₁ F₂) : Incomparable F₁ F₂ := by
  rw [incomparableOn_iff] at h
  rw [incomparable_iff]
  rcases h with ⟨⟨x₁, _, x₂, _, heq₁, hne₁⟩, ⟨x₃, _, x₄, _, heq₂, hne₂⟩⟩
  exact ⟨⟨x₁, x₂, heq₁, hne₁⟩, ⟨x₃, x₄, heq₂, hne₂⟩⟩

end DistinguishingPower

end Papers.arxiv_2607_16334
