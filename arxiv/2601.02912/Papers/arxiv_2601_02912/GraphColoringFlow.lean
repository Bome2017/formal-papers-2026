module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.GraphIncidence
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Submatrix Rank Identities, Group Colorings, and Nowhere-Zero Nonhomogeneous Flows

Establishes `r([M_G^T]_S) = r(G|S)` and `r(M_S) = |E(G)| - m(G - S)`, `(A, w)`-group
colorings, nowhere-zero nonhomogeneous `(A, b)`-flows, and `Fin`/`ZMod q` arrangement-complement
bridges for Section 4 (`\label{Sec4}`, lines 1007--1150) of Ying Cao and Houshan Fu,
*Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`). All
declarations live strictly inside `Papers.arxiv_2601_02912`.

## Main declarations

* `rank_incidenceTransposeSubmatrix_map` (`_rat`, `_real`), `finrank_ker_flowTruncMatrix_map`,
  `rank_flowTruncMatrix_map` (`_rat`, `_real`) (lines 1057--1060, 1113--1117).
* `IsGroupColoring`, `groupColoringSet`, `isGroupColoring_zero_iff`,
  `not_isGroupColoring_of_isLoopAt`, `mem_groupColoringSet_iff_mulVec`
  (`\label{Coloring-Complement}`, lines 1026--1027, 1043--1054).
* `IsNonhomogFlow`, `IsNowhereZeroNonhomogFlow`, `nowhereZeroFlowSet`, `IsNonhomogFlow.sum_eq_zero`,
  `isNonhomogFlow_iff_mulVec`, `mem_nowhereZeroFlowSet_iff_mulVec` (lines 1028--1033, 1103--1112).
* `equivFinVertex`, `equivFinEdge`, `signedIncidenceFinMatrix`, `groupColoringSetEquivFin`,
  `nowhereZeroFlowSetEquivFin`.

## Formalization Notes

None.
-/

public section

open Finset Set Matrix
open scoped Graph Matrix

universe u v

namespace Papers.arxiv_2601_02912

/-! ### 1. Submatrix Rank Identities -/

section SubmatrixRank

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma mem_ker_incidenceTransposeSubmatrix_iff [Fintype V(G)] {K : Type*} [CommRing K]
    (o : G.Orientation) (S : Finset E(G)) (x : V(G) → K) :
    x ∈ LinearMap.ker ((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → K)).mulVecLin ↔
      ∀ e : S, x (o.head e.1) = x (o.tail e.1) := by
  rw [LinearMap.mem_ker, funext_iff]; simp [sub_eq_zero]

private lemma eq_on_reachable_of_mem_ker {K : Type*} (o : G.Orientation)
    {S : Finset E(G)} {x : V(G) → K} (hx : ∀ e : S, x (o.head e.1) = x (o.tail e.1))
    {u w : V(spanningSubgraph G S)} (hr : (spanningSubgraph G S).toSimpleGraph.Reachable u w) :
    x ⟨u.1, vertexSet_spanningSubgraph G S ▸ u.2⟩ =
      x ⟨w.1, vertexSet_spanningSubgraph G S ▸ w.2⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    refine (?_ : x ⟨a.1, vertexSet_spanningSubgraph G S ▸ a.2⟩ =
        x ⟨b.1, vertexSet_spanningSubgraph G S ▸ b.2⟩).trans ih
    obtain ⟨-, f, hf⟩ := hadj
    obtain ⟨⟨e, heS, rfl⟩, hlink⟩ := (spanningSubgraph_isLink G S f a.1 b.1).mp hf
    rcases (o.isLink e).eq_and_eq_or_eq_and_eq hlink with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hta : o.tail e = ⟨a.1, vertexSet_spanningSubgraph G S ▸ a.2⟩ := Subtype.ext ht
      have hhb : o.head e = ⟨b.1, vertexSet_spanningSubgraph G S ▸ b.2⟩ := Subtype.ext hh
      rw [← hta, ← hhb, (hx ⟨e, heS⟩).symm]
    · have htb : o.tail e = ⟨b.1, vertexSet_spanningSubgraph G S ▸ b.2⟩ := Subtype.ext ht
      have hha : o.head e = ⟨a.1, vertexSet_spanningSubgraph G S ▸ a.2⟩ := Subtype.ext hh
      rw [← hha, ← htb, hx ⟨e, heS⟩]

private noncomputable def kerIncidenceTransposeEquiv [Fintype V(G)] (K : Type*) [CommRing K]
    (o : G.Orientation) (S : Finset E(G)) :
    LinearMap.ker ((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → K)).mulVecLin ≃ₗ[K]
      ((spanningSubgraph G S).toSimpleGraph.ConnectedComponent → K) where
  toFun x := SimpleGraph.ConnectedComponent.lift
    (fun u ↦ x.1 ⟨u.1, vertexSet_spanningSubgraph G S ▸ u.2⟩)
    fun u w p _ ↦ eq_on_reachable_of_mem_ker o
      ((mem_ker_incidenceTransposeSubmatrix_iff o S x.1).mp x.2) p.reachable
  invFun y := ⟨fun v ↦ y ((spanningSubgraph G S).toSimpleGraph.connectedComponentMk
      ⟨v.1, (vertexSet_spanningSubgraph G S).symm ▸ v.2⟩), by
    rw [mem_ker_incidenceTransposeSubmatrix_iff]; intro e
    by_cases hne : o.tail e.1 = o.head e.1
    · rw [hne]
    · congr 1
      refine SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
        ⟨fun h ↦ hne (Subtype.ext (congrArg Subtype.val h).symm), e.1.1, ?_⟩)
      rw [spanningSubgraph_isLink_coe]; exact ⟨e.2, (o.isLink e.1).symm⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := funext (SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl)
  map_add' _ _ := funext (SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl)
  map_smul' _ _ := funext (SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl)

/-- Over any field `K`, the rank of `[M_Gᵀ]_S` equals the graphic rank `r(G|S)`. -/
theorem rank_incidenceTransposeSubmatrix_map [Fintype V(G)] (K : Type*) [Field K]
    (o : G.Orientation) (S : Finset E(G)) :
    ((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → K)).rank = rankSubgraph G S := by
  let A := (incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → K)
  have : Finite (spanningSubgraph G S).toSimpleGraph.ConnectedComponent :=
    Finite.of_surjective _ fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩
  let _ := Fintype.ofFinite (spanningSubgraph G S).toSimpleGraph.ConnectedComponent
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K] at hrn
  have hker : Module.finrank K (LinearMap.ker A.mulVecLin) =
      (spanningSubgraph G S).componentCount := by
    rw [(kerIncidenceTransposeEquiv K o S).finrank_eq, Module.finrank_fintype_fun_eq_card K,
      (spanningSubgraph G S).componentCount_eq_natCard_toSimpleGraph, Nat.card_eq_fintype_card]
  have hle := componentCount_spanningSubgraph_le_card G S
  change Module.finrank K (LinearMap.range A.mulVecLin) = _
  rw [rankSubgraph_def G S]; omega

/-- Over `ℚ`, the rank of `[M_Gᵀ]_S` equals `rankSubgraph G S` (`r([M_G^T]_S) = r(G|S)`). -/
@[simp] theorem rank_incidenceTransposeSubmatrix_rat [Fintype V(G)] (o : G.Orientation)
    (S : Finset E(G)) : ((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → ℚ)).rank =
    rankSubgraph G S := rank_incidenceTransposeSubmatrix_map ℚ o S

/-- Over `ℝ`, the rank of `[M_Gᵀ]_S` equals `rankSubgraph G S` (`r([M_G^T]_S) = r(G|S)`). -/
@[simp] theorem rank_incidenceTransposeSubmatrix_real [Fintype V(G)] (o : G.Orientation)
    (S : Finset E(G)) : ((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → ℝ)).rank =
    rankSubgraph G S := rank_incidenceTransposeSubmatrix_map ℝ o S

private noncomputable def kerFlowTruncEquiv [Fintype E(G)] [DecidableEq E(G)] (K : Type*)
    [CommRing K] (o : G.Orientation) (S : Finset E(G)) :
    LinearMap.ker
      (((incidenceTransposeSubmatrix o (Finset.univ \ S)).map
        (Int.cast : ℤ → K))ᵀ).mulVecLin ≃ₗ[K]
    LinearMap.ker ((flowTruncMatrix o S).map (Int.cast : ℤ → K)).mulVecLin := by
  let S' : Finset E(G) := Finset.univ \ S
  let B : Matrix V(G) S' K := ((incidenceTransposeSubmatrix o S').map (Int.cast : ℤ → K))ᵀ
  let MS : Matrix (V(G) ⊕ S) E(G) K := (flowTruncMatrix o S).map (Int.cast : ℤ → K)
  let extFun : (S' → K) → (E(G) → K) := fun g e ↦ if he : e ∈ S' then g ⟨e, he⟩ else 0
  have hmul_inl : ∀ (g : S' → K) (v : V(G)), (MS *ᵥ extFun g) (Sum.inl v) = (B *ᵥ g) v :=
    fun g v ↦ by
    simp only [MS, B, mulVec, dotProduct, Matrix.map_apply, flowTruncMatrix_inl, transpose_apply,
      incidenceTransposeSubmatrix_apply, extFun]
    rw [← Finset.sum_subset (Finset.subset_univ S') (fun e _ he ↦ by simp [he]),
      ← Finset.sum_attach S']
    exact Finset.sum_congr rfl fun e _ ↦ by simp [e.2]
  have hmul_inr : ∀ (g : S' → K) (e : S), (MS *ᵥ extFun g) (Sum.inr e) = 0 := fun g e ↦ by
    have henot : e.1 ∉ S' := by simp [S', e.2]
    simp only [MS, mulVec, dotProduct, Matrix.map_apply, flowTruncMatrix_inr, Int.cast_ite,
      Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, extFun, henot, ↓reduceDIte]
  have hmem_MS : ∀ f : E(G) → K,
      f ∈ LinearMap.ker MS.mulVecLin ↔
        (∀ v : V(G), ∑ e : E(G), (signedIncidenceMatrix o v e : K) * f e = 0) ∧
          ∀ e : S, f e.1 = 0 := fun f ↦ by
    rw [LinearMap.mem_ker, funext_iff, Sum.forall]; simp [MS, mulVec, dotProduct]
  have h_ext : ∀ f : E(G) → K, (∀ e : S, f e.1 = 0) → extFun (fun e : S' ↦ f e.1) = f :=
    fun f hfs ↦ funext fun e ↦ by
      dsimp only [extFun]; split_ifs with he
      · rfl
      · exact (hfs ⟨e, by simpa [S'] using he⟩).symm
  exact
    { toFun := fun g ↦ ⟨extFun g.1, by
        rw [LinearMap.mem_ker]; ext k; cases k with
        | inl v =>
          rw [mulVecLin_apply, Pi.zero_apply, hmul_inl]
          exact congrFun (LinearMap.mem_ker.mp g.2) v
        | inr e => rw [mulVecLin_apply, Pi.zero_apply, hmul_inr]⟩
      invFun := fun f ↦ ⟨fun e : S' ↦ f.1 e.1, by
        obtain ⟨hfv, hfs⟩ := (hmem_MS f.1).mp f.2
        rw [LinearMap.mem_ker]; ext v
        rw [mulVecLin_apply, Pi.zero_apply, ← hmul_inl, h_ext f.1 hfs]
        simpa [MS, mulVec, dotProduct] using hfv v⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp [extFun])
      right_inv := fun f ↦ Subtype.ext (h_ext f.1 ((hmem_MS f.1).mp f.2).2)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun e ↦ by dsimp [extFun]; split_ifs <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun e ↦ by dsimp [extFun]; split_ifs <;> simp) }

/-- Over any field `K`, the kernel dimension of `M_S = [M_G; I_S]` equals `nullityDelete G S`. -/
theorem finrank_ker_flowTruncMatrix_map [Fintype V(G)] [Fintype E(G)] (K : Type*) [Field K]
    (o : G.Orientation) (S : Finset E(G)) :
    Module.finrank K (LinearMap.ker ((flowTruncMatrix o S).map (Int.cast : ℤ → K)).mulVecLin) =
      nullityDelete G S := by
  classical
  let S' : Finset E(G) := Finset.univ \ S
  let B : Matrix V(G) S' K := ((incidenceTransposeSubmatrix o S').map (Int.cast : ℤ → K))ᵀ
  have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K, Fintype.card_coe] at hrn
  have hBrank : Module.finrank K (LinearMap.range B.mulVecLin) = rankSubgraph G S' := by
    change B.rank = rankSubgraph G S'
    rw [Matrix.rank_transpose, rank_incidenceTransposeSubmatrix_map K o S']
  rw [hBrank] at hrn
  rw [(kerFlowTruncEquiv K o S).symm.finrank_eq, nullityDelete_eq_nullitySubgraph_sdiff G S,
    nullitySubgraph_def]
  exact Nat.eq_sub_of_add_eq' hrn

/-- Over any field `K`, the rank of `M_S = [M_G; I_S]` equals `|E(G)| - m(G - S)`. -/
theorem rank_flowTruncMatrix_map [Fintype V(G)] [Fintype E(G)] (K : Type*) [Field K]
    (o : G.Orientation) (S : Finset E(G)) :
    ((flowTruncMatrix o S).map (Int.cast : ℤ → K)).rank =
      Fintype.card E(G) - nullityDelete G S := by
  let MS := (flowTruncMatrix o S).map (Int.cast : ℤ → K)
  have hrn := LinearMap.finrank_range_add_finrank_ker MS.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card K, finrank_ker_flowTruncMatrix_map K o S] at hrn
  change Module.finrank K (LinearMap.range MS.mulVecLin) = _; omega

/-- Over `ℚ`, the rank of `M_S = [M_G; I_S]` equals `|E(G)| - m(G - S)`. -/
@[simp] theorem rank_flowTruncMatrix_rat [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (S : Finset E(G)) : ((flowTruncMatrix o S).map (Int.cast : ℤ → ℚ)).rank =
    Fintype.card E(G) - nullityDelete G S := rank_flowTruncMatrix_map ℚ o S

/-- Over `ℝ`, the rank of `M_S = [M_G; I_S]` equals `|E(G)| - m(G - S)`. -/
@[simp] theorem rank_flowTruncMatrix_real [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (S : Finset E(G)) : ((flowTruncMatrix o S).map (Int.cast : ℤ → ℝ)).rank =
    Fintype.card E(G) - nullityDelete G S := rank_flowTruncMatrix_map ℝ o S

end SubmatrixRank

/-! ### 2. Group Colorings and Nowhere-Zero Nonhomogeneous Flows -/

section GroupColorings

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A vertex assignment `c : V(G) → A` valued in an additive group `A` is an `(A, w)`-coloring
under `o : G.Orientation` if `c (o.head e) - c (o.tail e) ≠ w e` for every edge `e : E(G)`. -/
def IsGroupColoring {A : Type*} [AddGroup A] (o : G.Orientation) (w : E(G) → A)
    (c : V(G) → A) : Prop := ∀ e : E(G), c (o.head e) - c (o.tail e) ≠ w e

theorem isGroupColoring_def {A : Type*} [AddGroup A] (o : G.Orientation) (w : E(G) → A)
    (c : V(G) → A) : IsGroupColoring o w c ↔ ∀ e : E(G), c (o.head e) - c (o.tail e) ≠ w e := by
  rw [IsGroupColoring]

/-- The set `C(G, w; A)` of all `(A, w)`-group colorings of `G` under orientation `o`. -/
def groupColoringSet {A : Type*} [AddGroup A] (o : G.Orientation) (w : E(G) → A) :
    Set (V(G) → A) := {c | IsGroupColoring o w c}

theorem groupColoringSet_def {A : Type*} [AddGroup A] (o : G.Orientation) (w : E(G) → A) :
    groupColoringSet o w = {c | IsGroupColoring o w c} := by rw [groupColoringSet]

@[simp, grind =] theorem mem_groupColoringSet_iff {A : Type*} [AddGroup A] (o : G.Orientation)
    (w : E(G) → A) (c : V(G) → A) : c ∈ groupColoringSet o w ↔ IsGroupColoring o w c := by
  rw [groupColoringSet_def]; rfl

/-- When `w = 0`, `(A, 0)`-group colorings reduce to ordinary proper `A`-colorings
(`c (o.head e) ≠ c (o.tail e)` for every edge `e`). -/
@[simp] theorem isGroupColoring_zero_iff {A : Type*} [AddGroup A] (o : G.Orientation)
    (c : V(G) → A) : IsGroupColoring o 0 c ↔ ∀ e : E(G), c (o.head e) ≠ c (o.tail e) := by
  simp [isGroupColoring_def, sub_ne_zero]

/-- Characterization of `(A, 0)`-group colorings directly via `G.IsLink`, independent of edge
directions. -/
theorem isGroupColoring_zero_iff_forall_isLink {A : Type*} [AddGroup A] (o : G.Orientation)
    (c : V(G) → A) :
    IsGroupColoring o 0 c ↔ ∀ (e : β) (u v : V(G)), G.IsLink e u.1 v.1 → c u ≠ c v := by
  rw [isGroupColoring_zero_iff]
  refine ⟨fun hc e u v hlink ↦ ?_, fun hc e ↦ hc e.1 (o.head e) (o.tail e) (o.isLink e).symm⟩
  let e₀ : E(G) := ⟨e, hlink.edge_mem⟩
  rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hlink with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact Subtype.ext ht ▸ Subtype.ext hh ▸ (hc e₀).symm
  · exact Subtype.ext ht ▸ Subtype.ext hh ▸ hc e₀

/-- Loop obstruction: if `e` is a loop at `v` with `w e = 0`, no `(A, w)`-group coloring exists. -/
theorem not_isGroupColoring_of_isLoopAt {A : Type*} [AddGroup A] (o : G.Orientation)
    {w : E(G) → A} {e : E(G)} {v : α} (hl : G.IsLoopAt e.1 v) (hw : w e = 0) (c : V(G) → A) :
    ¬ IsGroupColoring o w c := fun hc ↦ by
  have hv : (o.tail e).1 = v := (o.tail_inc e).eq_or_eq_of_isLink hl |>.elim id id
  have hth : o.tail e = o.head e := (o.tail_eq_head_iff_isLoopAt e).mpr (hv.symm ▸ hl)
  exact hc e (by rw [hth, sub_self, hw])

/-- Loop obstruction: if `G` has a loop `e` with `w e = 0`, then `groupColoringSet o w = ∅`. -/
theorem groupColoringSet_eq_empty_of_isLoopAt {A : Type*} [AddGroup A] (o : G.Orientation)
    {w : E(G) → A} {e : E(G)} {v : α} (hl : G.IsLoopAt e.1 v) (hw : w e = 0) :
    groupColoringSet o w = ∅ :=
  Set.eq_empty_of_forall_notMem (not_isGroupColoring_of_isLoopAt o hl hw)

/-- Affinographic arrangement complement characterization of `groupColoringSet o w`:
`c ∈ groupColoringSet o w` iff `((M_G.map Int.cast)ᵀ *ᵥ c) e ≠ w e` for every `e : E(G)`. -/
theorem mem_groupColoringSet_iff_mulVec [Fintype V(G)] {R : Type*} [CommRing R]
    (o : G.Orientation) (w : E(G) → R) (c : V(G) → R) : c ∈ groupColoringSet o w ↔
      ∀ e : E(G), (((signedIncidenceMatrix o).map (Int.cast : ℤ → R))ᵀ *ᵥ c) e ≠ w e := by
  simp [isGroupColoring_def]

end GroupColorings

section NonhomogFlowsFinite

variable {α : Type u} {β : Type v} {G : Graph α β} [Finite E(G)]

/-- An edge assignment `f : E(G) → A` is a nonhomogeneous `(A, b)`-flow under `o : G.Orientation`
if `o.boundary f v = b v` at every vertex `v : V(G)`. -/
def IsNonhomogFlow {A : Type*} [AddCommGroup A] (o : G.Orientation) (b : V(G) → A)
    (f : E(G) → A) : Prop := ∀ v : V(G), o.boundary f v = b v

theorem isNonhomogFlow_def {A : Type*} [AddCommGroup A] (o : G.Orientation) (b : V(G) → A)
    (f : E(G) → A) : IsNonhomogFlow o b f ↔ ∀ v : V(G), o.boundary f v = b v := by
  rw [IsNonhomogFlow]

/-- When `b = 0`, `IsNonhomogFlow o 0 f` reduces to `o.IsFlow f`. -/
@[simp] theorem isNonhomogFlow_zero_iff {A : Type*} [AddCommGroup A] (o : G.Orientation)
    (f : E(G) → A) : IsNonhomogFlow o 0 f ↔ o.IsFlow f := o.isFlow_def f |>.symm

@[simp] theorem isNonhomogFlow_transportFlow_iff {A : Type*} [AddCommGroup A]
    (o₁ o₂ : G.Orientation) (b : V(G) → A) (f : E(G) → A) :
    IsNonhomogFlow o₂ b (o₁.transportFlow o₂ f) ↔ IsNonhomogFlow o₁ b f := by
  simp [isNonhomogFlow_def]

/-- Any nonhomogeneous `(A, b)`-flow on a finite-vertex multigraph satisfies `∑ v, b v = 0`. -/
theorem IsNonhomogFlow.sum_eq_zero [Fintype V(G)] {A : Type*} [AddCommGroup A]
    {o : G.Orientation} {b : V(G) → A} {f : E(G) → A} (hf : IsNonhomogFlow o b f) :
    ∑ v : V(G), b v = 0 := by
  rw [isNonhomogFlow_def] at hf; simp_rw [← hf]; exact o.sum_boundary_eq_zero f

/-- An edge assignment `f : E(G) → A` is a nowhere-zero nonhomogeneous `(A, b)`-flow under `o`
if it is an `(A, b)`-flow with `f e ≠ 0` for every edge `e : E(G)`. -/
def IsNowhereZeroNonhomogFlow {A : Type*} [AddCommGroup A] (o : G.Orientation) (b : V(G) → A)
    (f : E(G) → A) : Prop := IsNonhomogFlow o b f ∧ ∀ e : E(G), f e ≠ 0

theorem isNowhereZeroNonhomogFlow_def {A : Type*} [AddCommGroup A] (o : G.Orientation)
    (b : V(G) → A) (f : E(G) → A) :
    IsNowhereZeroNonhomogFlow o b f ↔ IsNonhomogFlow o b f ∧ ∀ e : E(G), f e ≠ 0 := by
  rw [IsNowhereZeroNonhomogFlow]

/-- When `b = 0`, nowhere-zero nonhomogeneous flows coincide with classical nowhere-zero flows
(`Graph.Orientation.IsNowhereZeroFlow`). -/
@[simp] theorem isNowhereZeroNonhomogFlow_zero_iff {A : Type*} [AddCommGroup A]
    (o : G.Orientation) (f : E(G) → A) :
    IsNowhereZeroNonhomogFlow o 0 f ↔ o.IsNowhereZeroFlow f := by
  rw [isNowhereZeroNonhomogFlow_def, o.isNowhereZeroFlow_def, isNonhomogFlow_zero_iff]

@[simp] theorem isNowhereZeroNonhomogFlow_transportFlow_iff {A : Type*} [AddCommGroup A]
    (o₁ o₂ : G.Orientation) (b : V(G) → A) (f : E(G) → A) :
    IsNowhereZeroNonhomogFlow o₂ b (o₁.transportFlow o₂ f) ↔ IsNowhereZeroNonhomogFlow o₁ b f := by
  simp [isNowhereZeroNonhomogFlow_def]

/-- The set `F*(G, b; A)` of all nowhere-zero nonhomogeneous `(A, b)`-flows of `G` under `o`. -/
def nowhereZeroFlowSet {A : Type*} [AddCommGroup A] (o : G.Orientation) (b : V(G) → A) :
    Set (E(G) → A) := {f | IsNowhereZeroNonhomogFlow o b f}

theorem nowhereZeroFlowSet_def {A : Type*} [AddCommGroup A] (o : G.Orientation) (b : V(G) → A) :
    nowhereZeroFlowSet o b = {f | IsNowhereZeroNonhomogFlow o b f} := by rw [nowhereZeroFlowSet]

@[simp, grind =] theorem mem_nowhereZeroFlowSet_iff {A : Type*} [AddCommGroup A]
    (o : G.Orientation) (b : V(G) → A) (f : E(G) → A) :
    f ∈ nowhereZeroFlowSet o b ↔ IsNowhereZeroNonhomogFlow o b f := by
  rw [nowhereZeroFlowSet_def]; rfl

end NonhomogFlowsFinite

section NonhomogFlowsMatrix

variable {α : Type u} {β : Type v} {G : Graph α β} [Fintype E(G)]

/-- Matrix-equation characterization of nonhomogeneous `(R, b)`-flows over a commutative ring `R`:
`IsNonhomogFlow o b f ↔ (M_G.map Int.cast) *ᵥ f = b`. -/
theorem isNonhomogFlow_iff_mulVec {R : Type*} [CommRing R] (o : G.Orientation) (b : V(G) → R)
    (f : E(G) → R) :
    IsNonhomogFlow o b f ↔ (signedIncidenceMatrix o).map (Int.cast : ℤ → R) *ᵥ f = b := by
  rw [isNonhomogFlow_def, funext_iff]; simp

/-- Truncated coordinate-arrangement complement characterization of `nowhereZeroFlowSet o b`:
`f ∈ nowhereZeroFlowSet o b ↔ (M_G.map Int.cast) *ᵥ f = b ∧ ∀ e : E(G), f e ≠ 0`. -/
theorem mem_nowhereZeroFlowSet_iff_mulVec {R : Type*} [CommRing R] (o : G.Orientation)
    (b : V(G) → R) (f : E(G) → R) : f ∈ nowhereZeroFlowSet o b ↔
      (signedIncidenceMatrix o).map (Int.cast : ℤ → R) *ᵥ f = b ∧ ∀ e : E(G), f e ≠ 0 := by
  rw [mem_nowhereZeroFlowSet_iff, isNowhereZeroNonhomogFlow_def, isNonhomogFlow_iff_mulVec]

end NonhomogFlowsMatrix

/-! ### 3. `Fin`-Reindexing and `ZMod q` Arrangement-Complement Bridges -/

section FinReindexingAndZMod

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Chosen equivalence `V(G) ≃ Fin |V(G)|` on a finite-vertex multigraph. -/
noncomputable def equivFinVertex (G : Graph α β) [Fintype V(G)] :
    V(G) ≃ Fin (Fintype.card V(G)) := Fintype.equivFin V(G)

/-- Chosen equivalence `E(G) ≃ Fin |E(G)|` on a finite-edge multigraph. -/
noncomputable def equivFinEdge (G : Graph α β) [Fintype E(G)] :
    E(G) ≃ Fin (Fintype.card E(G)) := Fintype.equivFin E(G)

/-- Function-space equivalence `(V(G) → A) ≃ (Fin |V(G)| → A)` induced by `equivFinVertex`. -/
noncomputable def vertexFunEquivFin (G : Graph α β) [Fintype V(G)] (A : Type*) :
    (V(G) → A) ≃ (Fin (Fintype.card V(G)) → A) :=
  Equiv.arrowCongr (equivFinVertex G) (Equiv.refl A)

@[simp, grind =] theorem vertexFunEquivFin_apply (G : Graph α β) [Fintype V(G)] (A : Type*)
    (c : V(G) → A) (i : Fin (Fintype.card V(G))) :
    vertexFunEquivFin G A c i = c ((equivFinVertex G).symm i) := by rw [vertexFunEquivFin]; rfl

@[simp, grind =] theorem vertexFunEquivFin_symm_apply (G : Graph α β) [Fintype V(G)]
    (A : Type*) (x : Fin (Fintype.card V(G)) → A) (v : V(G)) :
    (vertexFunEquivFin G A).symm x v = x (equivFinVertex G v) := by rw [vertexFunEquivFin]; rfl

/-- Function-space equivalence `(E(G) → A) ≃ (Fin |E(G)| → A)` induced by `equivFinEdge`. -/
noncomputable def edgeFunEquivFin (G : Graph α β) [Fintype E(G)] (A : Type*) :
    (E(G) → A) ≃ (Fin (Fintype.card E(G)) → A) :=
  Equiv.arrowCongr (equivFinEdge G) (Equiv.refl A)

@[simp, grind =] theorem edgeFunEquivFin_apply (G : Graph α β) [Fintype E(G)] (A : Type*)
    (f : E(G) → A) (j : Fin (Fintype.card E(G))) :
    edgeFunEquivFin G A f j = f ((equivFinEdge G).symm j) := by rw [edgeFunEquivFin]; rfl

@[simp, grind =] theorem edgeFunEquivFin_symm_apply (G : Graph α β) [Fintype E(G)]
    (A : Type*) (y : Fin (Fintype.card E(G)) → A) (e : E(G)) :
    (edgeFunEquivFin G A).symm y e = y (equivFinEdge G e) := by rw [edgeFunEquivFin]; rfl

/-- The `|V(G)| × |E(G)|` integer signed incidence matrix obtained by reindexing
`signedIncidenceMatrix o` via `equivFinVertex G` and `equivFinEdge G`. -/
noncomputable def signedIncidenceFinMatrix [Fintype V(G)] [Fintype E(G)] (o : G.Orientation) :
    Matrix (Fin (Fintype.card V(G))) (Fin (Fintype.card E(G))) ℤ :=
  (signedIncidenceMatrix o).reindex (equivFinVertex G) (equivFinEdge G)

theorem signedIncidenceFinMatrix_def [Fintype V(G)] [Fintype E(G)] (o : G.Orientation) :
    signedIncidenceFinMatrix o =
      (signedIncidenceMatrix o).reindex (equivFinVertex G) (equivFinEdge G) := by
  rw [signedIncidenceFinMatrix]

@[simp, grind =] theorem signedIncidenceFinMatrix_apply [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (i : Fin (Fintype.card V(G))) (j : Fin (Fintype.card E(G))) :
    signedIncidenceFinMatrix o i j =
      signedIncidenceMatrix o ((equivFinVertex G).symm i) ((equivFinEdge G).symm j) := by
  rw [signedIncidenceFinMatrix_def]; rfl

/-- `signedIncidenceFinMatrix o` is totally unimodular. -/
theorem signedIncidenceFinMatrix_isTotallyUnimodular [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) : (signedIncidenceFinMatrix o).IsTotallyUnimodular := by
  rw [signedIncidenceFinMatrix_def]
  exact (signedIncidenceMatrix_isTotallyUnimodular o).submatrix _ _

/-- `(signedIncidenceFinMatrix o)ᵀ` is totally unimodular. -/
theorem signedIncidenceFinMatrix_transpose_isTotallyUnimodular [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) : (signedIncidenceFinMatrix o)ᵀ.IsTotallyUnimodular :=
  (signedIncidenceFinMatrix_isTotallyUnimodular o).transpose

theorem signedIncidenceFinMatrix_transpose_mulVec_eq [Fintype V(G)] [Fintype E(G)]
    {R : Type*} [Ring R] (o : G.Orientation) (x : Fin (Fintype.card V(G)) → R)
    (j : Fin (Fintype.card E(G))) :
    (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → R))ᵀ *ᵥ x) j =
      (((signedIncidenceMatrix o).map (Int.cast : ℤ → R))ᵀ *ᵥ
        ((vertexFunEquivFin G R).symm x)) ((equivFinEdge G).symm j) := by
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply,
    signedIncidenceFinMatrix_apply, vertexFunEquivFin_symm_apply]
  exact Fintype.sum_equiv (equivFinVertex G).symm _ _ fun _ ↦ by simp

@[simp] theorem signedIncidenceFinMatrix_transpose_mulVec_apply [Fintype V(G)] [Fintype E(G)]
    {R : Type*} [Ring R] (o : G.Orientation) (x : Fin (Fintype.card V(G)) → R)
    (j : Fin (Fintype.card E(G))) :
    (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → R))ᵀ *ᵥ x) j =
      x (equivFinVertex G (o.head ((equivFinEdge G).symm j))) -
        x (equivFinVertex G (o.tail ((equivFinEdge G).symm j))) := by
  rw [signedIncidenceFinMatrix_transpose_mulVec_eq, signedIncidenceMatrix_transpose_mulVec_apply,
    vertexFunEquivFin_symm_apply, vertexFunEquivFin_symm_apply]

theorem signedIncidenceFinMatrix_mulVec_eq [Fintype V(G)] [Fintype E(G)]
    {R : Type*} [Ring R] (o : G.Orientation) (f : Fin (Fintype.card E(G)) → R)
    (i : Fin (Fintype.card V(G))) :
    ((signedIncidenceFinMatrix o).map (Int.cast : ℤ → R) *ᵥ f) i =
      ((signedIncidenceMatrix o).map (Int.cast : ℤ → R) *ᵥ
        ((edgeFunEquivFin G R).symm f)) ((equivFinVertex G).symm i) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, signedIncidenceFinMatrix_apply,
    edgeFunEquivFin_symm_apply]
  exact Fintype.sum_equiv (equivFinEdge G).symm _ _ fun _ ↦ by simp

private noncomputable def finEdgeSubsetEquiv [Fintype E(G)]
    (J : Finset (Fin (Fintype.card E(G)))) : J ≃ (J.map (equivFinEdge G).symm.toEmbedding) where
  toFun j := ⟨(equivFinEdge G).symm j.1, Finset.mem_map_of_mem _ j.2⟩
  invFun e := ⟨equivFinEdge G e.1, by
    obtain ⟨j, hj, hje⟩ := Finset.mem_map.mp e.2; simpa [← hje] using hj⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- Rank of the row submatrix of `(signedIncidenceFinMatrix o)ᵀ` indexed by `J`. -/
theorem rank_signedIncidenceFinMatrix_transpose_submatrix_map [Fintype V(G)] [Fintype E(G)]
    (K : Type*) [Field K] (o : G.Orientation) (J : Finset (Fin (Fintype.card E(G)))) :
    (((signedIncidenceFinMatrix o)ᵀ.submatrix (fun j : J ↦ j.1) id).map
        (Int.cast : ℤ → K)).rank =
      rankSubgraph G (J.map (equivFinEdge G).symm.toEmbedding) := by
  let S := J.map (equivFinEdge G).symm.toEmbedding
  have heq : (signedIncidenceFinMatrix o)ᵀ.submatrix (fun j : J ↦ j.1) id =
      (incidenceTransposeSubmatrix o S).reindex (finEdgeSubsetEquiv J).symm
        (equivFinVertex G) := by ext j i; simp [finEdgeSubsetEquiv]
  rw [heq]
  change (((incidenceTransposeSubmatrix o S).map (Int.cast : ℤ → K)).reindex _ _).rank = _
  rw [Matrix.rank_reindex, rank_incidenceTransposeSubmatrix_map]

private lemma flowTruncFinMatrix_eq_reindex [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (J : Finset (Fin (Fintype.card E(G)))) :
    Matrix.fromRows (signedIncidenceFinMatrix o)
      ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
        (fun j : J ↦ j.1) id) =
      (flowTruncMatrix o (J.map (equivFinEdge G).symm.toEmbedding)).reindex
        (Equiv.sumCongr (equivFinVertex G) (finEdgeSubsetEquiv J).symm) (equivFinEdge G) := by
  classical ext r c; rcases r with _ | _ <;> simp [Matrix.one_apply, finEdgeSubsetEquiv]

/-- The `Fin`-indexed flow-truncation matrix `[M_{G,fin}; I_J]` is totally unimodular. -/
theorem flowTruncFinMatrix_isTotallyUnimodular [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (J : Finset (Fin (Fintype.card E(G)))) :
    (Matrix.fromRows (signedIncidenceFinMatrix o)
      ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
        (fun j : J ↦ j.1) id)).IsTotallyUnimodular := by
  rw [flowTruncFinMatrix_eq_reindex]; exact (flowTruncMatrix_isTotallyUnimodular o _).submatrix _ _

/-- Rank of `[M_{G,fin}; I_J]` over a field `K` (`|E(G)| - nullityDelete`). -/
theorem rank_flowTruncFinMatrix_map [Fintype V(G)] [Fintype E(G)] (K : Type*) [Field K]
    (o : G.Orientation) (J : Finset (Fin (Fintype.card E(G)))) :
    ((Matrix.fromRows (signedIncidenceFinMatrix o)
      ((1 : Matrix (Fin (Fintype.card E(G))) (Fin (Fintype.card E(G))) ℤ).submatrix
        (fun j : J ↦ j.1) id)).map (Int.cast : ℤ → K)).rank =
      Fintype.card E(G) - nullityDelete G (J.map (equivFinEdge G).symm.toEmbedding) := by
  rw [flowTruncFinMatrix_eq_reindex]
  change (((flowTruncMatrix o _).map (Int.cast : ℤ → K)).reindex _ _).rank = _
  rw [Matrix.rank_reindex, rank_flowTruncMatrix_map]

/-- Transferring `groupColoringSet o w` over `ZMod q` to `Fin |V(G)| → ZMod q`. -/
theorem mem_groupColoringSet_fin_iff [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (q : ℕ) (w : E(G) → ZMod q) (x : Fin (Fintype.card V(G)) → ZMod q) :
    (vertexFunEquivFin G (ZMod q)).symm x ∈ groupColoringSet o w ↔
      ∀ j : Fin (Fintype.card E(G)),
        (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q))ᵀ *ᵥ x) j ≠
          edgeFunEquivFin G (ZMod q) w j := by
  rw [mem_groupColoringSet_iff_mulVec]
  refine ⟨fun hx j ↦ ?_, fun hx e ↦ ?_⟩
  · simpa [signedIncidenceFinMatrix_transpose_mulVec_eq, edgeFunEquivFin_apply] using
      hx ((equivFinEdge G).symm j)
  · simpa [signedIncidenceFinMatrix_transpose_mulVec_eq, edgeFunEquivFin_apply] using
      hx (equivFinEdge G e)

/-- Image of `groupColoringSet o w` under `vertexFunEquivFin G (ZMod q)`. -/
theorem image_vertexFunEquivFin_groupColoringSet [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (q : ℕ) (w : E(G) → ZMod q) :
    vertexFunEquivFin G (ZMod q) '' groupColoringSet o w =
      {x : Fin (Fintype.card V(G)) → ZMod q |
        ∀ j : Fin (Fintype.card E(G)),
          (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q))ᵀ *ᵥ x) j ≠
            edgeFunEquivFin G (ZMod q) w j} := by
  ext x; rw [Equiv.image_eq_preimage_symm]; exact mem_groupColoringSet_fin_iff o q w x

/-- Equivalence between `groupColoringSet o w` and the `ZMod q` arrangement on `Fin |V(G)|`. -/
noncomputable def groupColoringSetEquivFin [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (q : ℕ) (w : E(G) → ZMod q) :
    groupColoringSet o w ≃
      {x : Fin (Fintype.card V(G)) → ZMod q |
        ∀ j : Fin (Fintype.card E(G)),
          (((signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q))ᵀ *ᵥ x) j ≠
            edgeFunEquivFin G (ZMod q) w j} :=
  (Equiv.Set.image (vertexFunEquivFin G (ZMod q)) (groupColoringSet o w)
    (vertexFunEquivFin G (ZMod q)).injective).trans
    (Equiv.cast (congrArg Set.Elem (image_vertexFunEquivFin_groupColoringSet o q w)))

/-- Transferring `nowhereZeroFlowSet o b` over `ZMod q` to `Fin |E(G)| → ZMod q`. -/
theorem mem_nowhereZeroFlowSet_fin_iff [Fintype V(G)] [Fintype E(G)] (o : G.Orientation)
    (q : ℕ) (b : V(G) → ZMod q) (f : Fin (Fintype.card E(G)) → ZMod q) :
    (edgeFunEquivFin G (ZMod q)).symm f ∈ nowhereZeroFlowSet o b ↔
      (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q) *ᵥ f =
          vertexFunEquivFin G (ZMod q) b ∧
        ∀ j : Fin (Fintype.card E(G)), f j ≠ 0 := by
  rw [mem_nowhereZeroFlowSet_iff_mulVec]
  refine and_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
    ⟨fun h j ↦ ?_, fun h e ↦ ?_⟩
  · rw [signedIncidenceFinMatrix_mulVec_eq, h, vertexFunEquivFin_apply]
  · simpa [signedIncidenceFinMatrix_mulVec_eq, vertexFunEquivFin_apply] using
      congrFun h (equivFinVertex G v)
  · simpa [edgeFunEquivFin_symm_apply] using h ((equivFinEdge G).symm j)
  · simpa [edgeFunEquivFin_symm_apply] using h (equivFinEdge G e)

/-- Image of `nowhereZeroFlowSet o b` under `edgeFunEquivFin G (ZMod q)`. -/
theorem image_edgeFunEquivFin_nowhereZeroFlowSet [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (q : ℕ) (b : V(G) → ZMod q) :
    edgeFunEquivFin G (ZMod q) '' nowhereZeroFlowSet o b =
      {f : Fin (Fintype.card E(G)) → ZMod q |
        (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q) *ᵥ f =
            vertexFunEquivFin G (ZMod q) b ∧
          ∀ j : Fin (Fintype.card E(G)), f j ≠ 0} := by
  ext f; rw [Equiv.image_eq_preimage_symm]; exact mem_nowhereZeroFlowSet_fin_iff o q b f

/-- Equivalence between `nowhereZeroFlowSet o b` and the `ZMod q` arrangement on `Fin |E(G)|`. -/
noncomputable def nowhereZeroFlowSetEquivFin [Fintype V(G)] [Fintype E(G)]
    (o : G.Orientation) (q : ℕ) (b : V(G) → ZMod q) :
    nowhereZeroFlowSet o b ≃
      {f : Fin (Fintype.card E(G)) → ZMod q |
        (signedIncidenceFinMatrix o).map (Int.cast : ℤ → ZMod q) *ᵥ f =
            vertexFunEquivFin G (ZMod q) b ∧
          ∀ j : Fin (Fintype.card E(G)), f j ≠ 0} :=
  (Equiv.Set.image (edgeFunEquivFin G (ZMod q)) (nowhereZeroFlowSet o b)
    (edgeFunEquivFin G (ZMod q)).injective).trans
    (Equiv.cast (congrArg Set.Elem (image_edgeFunEquivFin_nowhereZeroFlowSet o q b)))

end FinReindexingAndZMod

end Papers.arxiv_2601_02912
