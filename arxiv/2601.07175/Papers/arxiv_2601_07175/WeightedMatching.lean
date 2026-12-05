module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Weighted and Equivariant Perfect Matchings

This module develops general graph-theoretic infrastructure (under standard Lean axioms) for
perfect matchings induced by involutions, total edge weights, pointwise cost optimality and
uniqueness, and equivariance under group actions.

## Main definitions

* `Papers.arxiv_2601_07175.matchingOfInvol`: The spanning subgraph of `G` pairing each vertex `v`
  with `σ v` for an involution `σ` whose orbits are edges of `G`.
* `Papers.arxiv_2601_07175.partnerOf`: The unique partner map associated with a perfect
  matching `M`.
* `Papers.arxiv_2601_07175.matchingCost`: Total edge weight of a subgraph `M` under a symmetric
  weight function `w : V → V → ℕ`.
* `Papers.arxiv_2601_07175.IsEquivariantMatching`: Invariance of `M.Adj` under a group action of
  `K` on `V`.

## Main results

* `Papers.arxiv_2601_07175.two_mul_matchingCost_eq_sum`: Twice the total weight of a perfect
  matching equals the vertex sum of `w v (partnerOf hM v)`.
* `Papers.arxiv_2601_07175.matchingCost_le_of_pointwise_le`: Pointwise optimality of an
  involution-induced matching among admissible perfect matchings.
* `Papers.arxiv_2601_07175.eq_matchingOfInvol_of_pointwise_lt`: Uniqueness of the optimal
  matching under strict pointwise inequality away from `σ v`.
* `Papers.arxiv_2601_07175.isEquivariantMatching_iff_partnerOf`: Characterization of
  equivariance via commutation of `partnerOf` with the group action.

## Source correspondence

Formalizes the matching cost (, Section 4.2) and equivariance framework
supporting Theorems 4.4 and 4.11 of Radisic (`arXiv:2601.07175v3`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-- The spanning subgraph of `G` pairing each vertex `v` with `σ v` for an involution `σ`
whose orbits are edges of `G`. -/
def matchingOfInvol {V : Type*} (G : SimpleGraph V) (σ : V → V)
    (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) : Subgraph G where
  verts := Set.univ
  Adj u v := v = σ u
  adj_sub huv := huv ▸ h_adj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ huv => (huv ▸ h_invol _).symm⟩

/-- Every vertex belongs to `matchingOfInvol G σ h_invol h_adj`. -/
@[simp]
theorem matchingOfInvol_verts {V : Type*} (G : SimpleGraph V) (σ : V → V)
    (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) :
    (matchingOfInvol G σ h_invol h_adj).verts = Set.univ :=
  rfl

/-- Two vertices `u` and `v` are adjacent in `matchingOfInvol G σ h_invol h_adj` if and only
if `v = σ u`. -/
@[simp]
theorem matchingOfInvol_adj {V : Type*} (G : SimpleGraph V) (σ : V → V)
    (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) (u v : V) :
    (matchingOfInvol G σ h_invol h_adj).Adj u v ↔ v = σ u :=
  Iff.rfl

/-- The subgraph `matchingOfInvol G σ h_invol h_adj` is a perfect matching of `G`. -/
theorem matchingOfInvol_isPerfectMatching {V : Type*} (G : SimpleGraph V) (σ : V → V)
    (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) :
    (matchingOfInvol G σ h_invol h_adj).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨σ v, rfl, fun _ hw => hw⟩

/-- The unique partner matched to `v` in a perfect matching `M` of `G`. -/
noncomputable def partnerOf {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) (v : V) : V :=
  (hM.1 (hM.2 v)).choose

/-- Every vertex `v` is adjacent in `M` to `partnerOf hM v`. -/
theorem partnerOf_spec {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) (v : V) : M.Adj v (partnerOf hM v) :=
  (hM.1 (hM.2 v)).choose_spec.1

/-- If `u` and `v` are adjacent in a perfect matching `M`, then `partnerOf hM u = v`. -/
theorem partnerOf_unique {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) {u v : V} (huv : M.Adj u v) : partnerOf hM u = v :=
  ((hM.1 (hM.2 u)).choose_spec.2 v huv).symm

/-- The partner map `partnerOf hM` of a perfect matching `M` is an involution. -/
theorem partnerOf_involutive {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) : Function.Involutive (partnerOf hM) :=
  fun v => partnerOf_unique hM (partnerOf_spec hM v).symm

/-- No vertex is its own partner in a perfect matching `M`. -/
theorem partnerOf_ne_self {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) (v : V) : partnerOf hM v ≠ v :=
  (partnerOf_spec hM v).ne.symm

/-- Reconstructing the matching from `partnerOf hM` recovers `M`. -/
theorem matchingOfInvol_partnerOf {V : Type*} {G : SimpleGraph V} {M : Subgraph G}
    (hM : M.IsPerfectMatching) :
    matchingOfInvol G (partnerOf hM) (partnerOf_involutive hM)
      (fun v => M.adj_sub (partnerOf_spec hM v)) = M := by
  refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
  · simp [hM.2 v]
  · exact ⟨fun h => h ▸ partnerOf_spec hM u, fun h => (partnerOf_unique hM h).symm⟩

/-- Two perfect matchings `M₁` and `M₂` of `G` with identical partner maps are equal. -/
theorem eq_of_partnerOf_eq {V : Type*} {G : SimpleGraph V} {M₁ M₂ : Subgraph G}
    (hM₁ : M₁.IsPerfectMatching) (hM₂ : M₂.IsPerfectMatching)
    (h : ∀ v, partnerOf hM₁ v = partnerOf hM₂ v) : M₁ = M₂ := by
  refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
  · simp [hM₁.2 v, hM₂.2 v]
  · constructor
    · intro huv
      have h1 : partnerOf hM₂ u = v := (h u).symm.trans (partnerOf_unique hM₁ huv)
      exact h1 ▸ partnerOf_spec hM₂ u
    · intro huv
      have h2 : partnerOf hM₁ u = v := (h u).trans (partnerOf_unique hM₂ huv)
      exact h2 ▸ partnerOf_spec hM₁ u

/-- The partner of `v` in `matchingOfInvol G σ h_invol h_adj` is `σ v`. -/
@[simp]
theorem partnerOf_matchingOfInvol {V : Type*} (G : SimpleGraph V) (σ : V → V)
    (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) (v : V) :
    partnerOf (matchingOfInvol_isPerfectMatching G σ h_invol h_adj) v = σ v :=
  partnerOf_unique (matchingOfInvol_isPerfectMatching G σ h_invol h_adj) rfl

/-- Total weight of a subgraph `M` under a symmetric weight function `w : V → V → ℕ`,
summed over all undirected edges of `M`. -/
noncomputable def matchingCost {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u) (M : Subgraph G) : ℕ := by
  classical
  exact ∑ e ∈ M.spanningCoe.edgeFinset, Sym2.lift ⟨w, hw⟩ e

/-- Definitional unfolding of `matchingCost` for any `Fintype` instance on
`M.spanningCoe.edgeSet`. -/
theorem matchingCost_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u) (M : Subgraph G)
    [Fintype M.spanningCoe.edgeSet] :
    matchingCost w hw M = ∑ e ∈ M.spanningCoe.edgeFinset, Sym2.lift ⟨w, hw⟩ e := by
  have h : matchingCost w hw M =
      ∑ e ∈ @SimpleGraph.edgeFinset V M.spanningCoe
        (@SimpleGraph.fintypeEdgeSet V M.spanningCoe Sym2.instFintype
          (Classical.decRel M.spanningCoe.Adj)),
        Sym2.lift ⟨w, hw⟩ e :=
    rfl
  rw [h]
  congr!

/-- Twice the number of edges in a perfect matching `M` equals the number of vertices of `G`. -/
theorem two_mul_card_edgeFinset_of_isPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} [Fintype M.spanningCoe.edgeSet]
    (hM : M.IsPerfectMatching) :
    2 * M.spanningCoe.edgeFinset.card = Fintype.card V := by
  classical
  have hdeg : ∀ v : V, M.spanningCoe.degree v = 1 := by
    intro v
    rw [degree_eq_one_iff_existsUnique_adj]
    exact Subgraph.isPerfectMatching_iff.mp hM v
  have hsum := M.spanningCoe.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  convert hsum.symm

/-- Twice the total weight of a perfect matching `M` equals the vertex sum of
`w v (partnerOf hM v)`. -/
theorem two_mul_matchingCost_eq_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    {M : Subgraph G} (hM : M.IsPerfectMatching) :
    2 * matchingCost w hw M = ∑ v : V, w v (partnerOf hM v) := by
  classical
  rw [matchingCost_def]
  let eDart : V ≃ M.spanningCoe.Dart :=
    { toFun := fun v => ⟨(v, partnerOf hM v), partnerOf_spec hM v⟩
      invFun := fun d => d.fst
      left_inv := fun _ => rfl
      right_inv := fun d => Dart.ext _ _ (Prod.ext rfl (partnerOf_unique hM d.adj)) }
  have h1 : (∑ v : V, w v (partnerOf hM v)) =
      ∑ d : M.spanningCoe.Dart, Sym2.lift ⟨w, hw⟩ d.edge := by
    refine Fintype.sum_equiv eDart _ _ fun v => ?_
    rfl
  rw [h1]
  have hmaps : ∀ d ∈ (Finset.univ : Finset M.spanningCoe.Dart),
      d.edge ∈ M.spanningCoe.edgeFinset := fun d _ =>
    M.spanningCoe.mem_edgeFinset.mpr d.edge_mem
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hcard : (Finset.univ.filter (fun d : M.spanningCoe.Dart => d.edge = e)).card = 2 :=
    M.spanningCoe.dart_edge_fiber_card e (M.spanningCoe.mem_edgeFinset.mp he)
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : M.spanningCoe.Dart => d.edge = e),
      Sym2.lift ⟨w, hw⟩ d.edge =
      ∑ _ ∈ Finset.univ.filter (fun d : M.spanningCoe.Dart => d.edge = e),
        Sym2.lift ⟨w, hw⟩ e := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, Finset.sum_const, hcard, smul_eq_mul]

/-- Twice the total weight of `matchingOfInvol G σ h_invol h_adj` equals `∑ v : V, w v (σ v)`. -/
theorem matchingCost_matchingOfInvol {V : Type*} [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (σ : V → V) (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v)) :
    2 * matchingCost w hw (matchingOfInvol G σ h_invol h_adj) = ∑ v : V, w v (σ v) := by
  rw [two_mul_matchingCost_eq_sum w hw (matchingOfInvol_isPerfectMatching G σ h_invol h_adj)]
  simp only [partnerOf_matchingOfInvol]

/-- Pointwise optimality: if `σ` is an involution whose pairs achieve minimum `w`-weight among all
distinct `P`-admissible partners, then `matchingOfInvol G σ h_invol h_adj` minimizes `matchingCost`
among all perfect matchings `M` whose edges satisfy `P`. -/
theorem matchingCost_le_of_pointwise_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (σ : V → V) (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v))
    (P : V → V → Prop) (h_le : ∀ v u, u ≠ v → P v u → w v (σ v) ≤ w v u)
    {M : Subgraph G} (hM : M.IsPerfectMatching) (hMP : ∀ u v, M.Adj u v → P u v) :
    matchingCost w hw (matchingOfInvol G σ h_invol h_adj) ≤ matchingCost w hw M := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
  rw [matchingCost_matchingOfInvol, two_mul_matchingCost_eq_sum w hw hM]
  refine Finset.sum_le_sum fun v _ => ?_
  exact h_le v (partnerOf hM v) (partnerOf_ne_self hM v) (hMP v _ (partnerOf_spec hM v))

/-- Pointwise uniqueness: under the hypotheses of pointwise optimality, if every `P`-admissible
partner `u ∉ {v, σ v}` has strictly larger weight `w v (σ v) < w v u`, then any `P`-admissible
perfect matching `M` with cost at most that of `matchingOfInvol G σ h_invol h_adj` equals it. -/
theorem eq_matchingOfInvol_of_pointwise_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℕ) (hw : ∀ u v, w u v = w v u)
    (σ : V → V) (h_invol : Function.Involutive σ) (h_adj : ∀ v, G.Adj v (σ v))
    (P : V → V → Prop) (h_le : ∀ v u, u ≠ v → P v u → w v (σ v) ≤ w v u)
    (h_lt : ∀ v u, u ≠ v → u ≠ σ v → P v u → w v (σ v) < w v u)
    {M : Subgraph G} (hM : M.IsPerfectMatching) (hMP : ∀ u v, M.Adj u v → P u v)
    (h_cost : matchingCost w hw M ≤ matchingCost w hw (matchingOfInvol G σ h_invol h_adj)) :
    M = matchingOfInvol G σ h_invol h_adj := by
  have h_pt : ∀ v ∈ (Finset.univ : Finset V), w v (σ v) ≤ w v (partnerOf hM v) :=
    fun v _ => h_le v (partnerOf hM v) (partnerOf_ne_self hM v) (hMP v _ (partnerOf_spec hM v))
  have h_sum_le : ∑ v : V, w v (partnerOf hM v) ≤ ∑ v : V, w v (σ v) := by
    rw [← two_mul_matchingCost_eq_sum w hw hM, ← matchingCost_matchingOfInvol w hw σ h_invol h_adj]
    exact Nat.mul_le_mul_left 2 h_cost
  have h_sum_eq : ∑ v : V, w v (σ v) = ∑ v : V, w v (partnerOf hM v) :=
    le_antisymm (Finset.sum_le_sum h_pt) h_sum_le
  have h_pt_eq : ∀ v : V, w v (σ v) = w v (partnerOf hM v) :=
    fun v => (Finset.sum_eq_sum_iff_of_le h_pt).mp h_sum_eq v (Finset.mem_univ v)
  refine eq_of_partnerOf_eq hM (matchingOfInvol_isPerfectMatching G σ h_invol h_adj) fun v => ?_
  rw [partnerOf_matchingOfInvol]
  by_contra hne
  have heq : w v (σ v) = w v (partnerOf hM v) := h_pt_eq v
  have hstrict : w v (σ v) < w v (partnerOf hM v) :=
    h_lt v (partnerOf hM v) (partnerOf_ne_self hM v) hne (hMP v _ (partnerOf_spec hM v))
  omega

/-- A subgraph `M` of `G` is `K`-equivariant for a group action of `K` on `V` if `M.Adj` is
invariant under the diagonal action of every `g : K`. -/
def IsEquivariantMatching {V : Type*} (K : Type*) [Group K] [MulAction K V]
    {G : SimpleGraph V} (M : Subgraph G) : Prop :=
  ∀ (g : K) (u v : V), M.Adj (g • u) (g • v) ↔ M.Adj u v

/-- Definitional characterization of `IsEquivariantMatching`. -/
theorem isEquivariantMatching_def {V : Type*} (K : Type*) [Group K] [MulAction K V]
    {G : SimpleGraph V} (M : Subgraph G) :
    IsEquivariantMatching K M ↔ ∀ (g : K) (u v : V), M.Adj (g • u) (g • v) ↔ M.Adj u v :=
  Iff.rfl

/-- A perfect matching `M` is `K`-equivariant if and only if its partner map `partnerOf hM`
commutes with the `K`-action on `V`. -/
theorem isEquivariantMatching_iff_partnerOf {V : Type*} (K : Type*) [Group K] [MulAction K V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsPerfectMatching) :
    IsEquivariantMatching K M ↔
      ∀ (g : K) (v : V), partnerOf hM (g • v) = g • partnerOf hM v := by
  constructor
  · intro h_eq g v
    exact partnerOf_unique hM ((h_eq g v (partnerOf hM v)).mpr (partnerOf_spec hM v))
  · intro h_comm g u v
    have hadj : ∀ x y : V, M.Adj x y ↔ y = partnerOf hM x :=
      fun x y => ⟨fun h => (partnerOf_unique hM h).symm, fun h => h ▸ partnerOf_spec hM x⟩
    rw [hadj (g • u) (g • v), hadj u v, h_comm g u]
    exact ⟨fun h => by simpa using congrArg (g⁻¹ • ·) h, fun h => congrArg (g • ·) h⟩

/-- If `σ` commutes with the `K`-action on `V`, then `matchingOfInvol G σ h_invol h_adj` is
`K`-equivariant. -/
theorem isEquivariantMatching_matchingOfInvol {V : Type*} (K : Type*) [Group K] [MulAction K V]
    (G : SimpleGraph V) (σ : V → V) (h_invol : Function.Involutive σ)
    (h_adj : ∀ v, G.Adj v (σ v)) (h_comm : ∀ (g : K) (v : V), σ (g • v) = g • σ v) :
    IsEquivariantMatching K (matchingOfInvol G σ h_invol h_adj) := by
  rw [isEquivariantMatching_iff_partnerOf K (matchingOfInvol_isPerfectMatching G σ h_invol h_adj)]
  intro g v
  simp [h_comm]

end Papers.arxiv_2601_07175
