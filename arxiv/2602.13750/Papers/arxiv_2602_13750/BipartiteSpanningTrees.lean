module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Ge and Yamin Yu, "The bipartite analogue of a classical spanning tree enumeration formula,
Boolean functions, and their applications to counting odd spanning trees", arXiv:2602.13750v1,
https://arxiv.org/abs/2602.13750v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_13750.SpanningTreeDegrees
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Degree-Prescribed Spanning Trees of Complete Bipartite Graphs and Fiedler–Sedláček

This module formalizes the bipartite degree-sequence formula and Fiedler–Sedláček enumeration
from Section 3 of Jun Ge and Yamin Yu, *The bipartite analogue of a classical spanning tree
enumeration formula, Boolean functions, and their applications to counting odd spanning trees*
(`odd_spanning_tree.tex`, arXiv:2602.13750):

1. **Degree-prescribed spanning trees of `K_{m,n}`**: the bipartite analogue of Moon's formula
   proved by induction on `Fintype.card A + Fintype.card B` via leaf deletion and attachment
   (`Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_succ`,
   `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq`,
   `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_div`, and
   `Fin` variants).
2. **Fiedler–Sedláček formula**: summing over all valid degree sequences yields
   `m ^ (n - 1) * n ^ (m - 1)`
   (`Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph`,
   `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin`), together with
   concrete evaluations and non-vacuity witnesses.

All public degree statements use `(T.neighborSet v).ncard` so no decidability instances appear in
public signatures.

## Main declarations

- `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_succ`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_div`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_fin_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_fin_degree_eq_div`
- `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin`
- `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin_two_two`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin_two_three`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin_three_three`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_fin_two_three_degrees`,
  `Papers.«arxiv-2602.13750».exists_spanningTree_completeBipartiteGraph_fin_two_three_degrees`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeGraph_fin_four_path_degrees`

## Source correspondence

Source file: `odd_spanning_tree.tex` (Section 3).

- `\label{Kmn-degree}` (bipartite degree-sequence formula for $K_{m,n}$):
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_succ`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_degree_eq_div`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_fin_degree_eq`,
  `Papers.«arxiv-2602.13750».natCard_spanningTree_completeBipartiteGraph_fin_degree_eq_div`.
- Theorem `\cite{FS}` (Fiedler–Sedláček formula $\tau(K_{m,n}) = m^{n-1} n^{m-1}$):
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph`,
  `Papers.«arxiv-2602.13750».spanningTreeCount_completeBipartiteGraph_fin`.
-/

public section

open SimpleGraph
open scoped Nat

namespace Papers.arxiv_2602_13750

/-! ### 1. Degree-Prescribed Spanning Trees of `K_{m,n}` -/

section CompleteBipartiteDegree

private lemma isTree_map_equiv {V W : Type*} (e : V ≃ W) {T : SimpleGraph V} (hT : T.IsTree) :
    (T.map e.toEmbedding).IsTree :=
  (Iso.map e T).isTree_iff.mp hT

private lemma map_equiv_le_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (T : SimpleGraph V) :
    T.map e.toEquiv.toEmbedding ≤ G' ↔ T ≤ G := by
  rw [map_le_iff_le_comap]
  refine ⟨fun h u v huv ↦ e.map_adj_iff.mp (h huv),
    fun h u v huv ↦ e.map_adj_iff.mpr (h huv)⟩

private lemma map_toEmbedding_symm_map {V W : Type*} (e : V ≃ W) (T : SimpleGraph V) :
    (T.map e.toEmbedding).map e.symm.toEmbedding = T := by
  rw [map_map, show (⇑e.symm.toEmbedding ∘ ⇑e.toEmbedding) = id from funext e.symm_apply_apply,
    map_id]

private lemma ncard_neighborSet_map_equiv {V W : Type*} (e : V ≃ W) (T : SimpleGraph V) (v : V) :
    ((T.map e.toEmbedding).neighborSet (e v)).ncard = (T.neighborSet v).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr ((Iso.map e T).mapNeighborSet v)).symm

private lemma natCard_spanningTree_completeBipartiteGraph_congr
    {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') (a' : A' → ℕ) (b' : B' → ℕ) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a' (eA u)) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b' (eB v))} =
      Nat.card {T' : SimpleGraph (A' ⊕ B') //
        T' ≤ completeBipartiteGraph A' B' ∧ T'.IsTree ∧
        (∀ u', (T'.neighborSet (Sum.inl u')).ncard = a' u') ∧
        (∀ v', (T'.neighborSet (Sum.inr v')).ncard = b' v')} := by
  let iso := completeBipartiteGraphCongr eA eB
  let fwd : {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a' (eA u)) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b' (eB v))} →
      {T' : SimpleGraph (A' ⊕ B') // T' ≤ completeBipartiteGraph A' B' ∧ T'.IsTree ∧
        (∀ u', (T'.neighborSet (Sum.inl u')).ncard = a' u') ∧
        (∀ v', (T'.neighborSet (Sum.inr v')).ncard = b' v')} :=
    fun ⟨T, hle, hT, ha, hb⟩ ↦
      ⟨T.map iso.toEquiv.toEmbedding, (map_equiv_le_iff iso T).mpr hle,
        isTree_map_equiv iso.toEquiv hT,
        fun u' ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.toEquiv T (Sum.inl (eA.symm u'))
          have h2 : iso.toEquiv (Sum.inl (eA.symm u')) = Sum.inl u' := by
            simp [iso, completeBipartiteGraphCongr]
          rw [h2] at h1
          rw [h1, ha (eA.symm u'), eA.apply_symm_apply],
        fun v' ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.toEquiv T (Sum.inr (eB.symm v'))
          have h2 : iso.toEquiv (Sum.inr (eB.symm v')) = Sum.inr v' := by
            simp [iso, completeBipartiteGraphCongr]
          rw [h2] at h1
          rw [h1, hb (eB.symm v'), eB.apply_symm_apply]⟩
  let bwd : {T' : SimpleGraph (A' ⊕ B') // T' ≤ completeBipartiteGraph A' B' ∧ T'.IsTree ∧
        (∀ u', (T'.neighborSet (Sum.inl u')).ncard = a' u') ∧
        (∀ v', (T'.neighborSet (Sum.inr v')).ncard = b' v')} →
      {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a' (eA u)) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b' (eB v))} :=
    fun ⟨T', hle', hT', ha', hb'⟩ ↦
      ⟨T'.map iso.symm.toEquiv.toEmbedding, (map_equiv_le_iff iso.symm T').mpr hle',
        isTree_map_equiv iso.symm.toEquiv hT',
        fun u ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.symm.toEquiv T' (Sum.inl (eA u))
          have h2 : iso.symm.toEquiv (Sum.inl (eA u)) = Sum.inl u := by
            simp [iso, completeBipartiteGraphCongr]
          rw [h2] at h1
          rw [h1, ha' (eA u)],
        fun v ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.symm.toEquiv T' (Sum.inr (eB v))
          have h2 : iso.symm.toEquiv (Sum.inr (eB v)) = Sum.inr v := by
            simp [iso, completeBipartiteGraphCongr]
          rw [h2] at h1
          rw [h1, hb' (eB v)]⟩
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨T, _, _, _, _⟩ ↦ Subtype.ext (map_toEmbedding_symm_map iso.toEquiv T)
      right_inv := fun ⟨T', _, _, _, _⟩ ↦
        Subtype.ext (map_toEmbedding_symm_map iso.symm.toEquiv T') }

private lemma natCard_spanningTree_completeBipartiteGraph_comm
    {A B : Type*} (a : A → ℕ) (b : B → ℕ) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} =
      Nat.card {T' : SimpleGraph (B ⊕ A) //
        T' ≤ completeBipartiteGraph B A ∧ T'.IsTree ∧
        (∀ v, (T'.neighborSet (Sum.inl v)).ncard = b v) ∧
        (∀ u, (T'.neighborSet (Sum.inr u)).ncard = a u)} := by
  let iso : completeBipartiteGraph A B ≃g completeBipartiteGraph B A :=
    { toEquiv := Equiv.sumComm A B
      map_rel_iff' := by
        intro x y
        rcases x with x | x <;> rcases y with y | y <;> simp }
  let fwd : {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} →
      {T' : SimpleGraph (B ⊕ A) // T' ≤ completeBipartiteGraph B A ∧ T'.IsTree ∧
        (∀ v, (T'.neighborSet (Sum.inl v)).ncard = b v) ∧
        (∀ u, (T'.neighborSet (Sum.inr u)).ncard = a u)} :=
    fun ⟨T, hle, hT, ha, hb⟩ ↦
      ⟨T.map iso.toEquiv.toEmbedding, (map_equiv_le_iff iso T).mpr hle,
        isTree_map_equiv iso.toEquiv hT,
        fun v ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.toEquiv T (Sum.inr v)
          simpa [iso] using h1.trans (hb v),
        fun u ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.toEquiv T (Sum.inl u)
          simpa [iso] using h1.trans (ha u)⟩
  let bwd : {T' : SimpleGraph (B ⊕ A) // T' ≤ completeBipartiteGraph B A ∧ T'.IsTree ∧
        (∀ v, (T'.neighborSet (Sum.inl v)).ncard = b v) ∧
        (∀ u, (T'.neighborSet (Sum.inr u)).ncard = a u)} →
      {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} :=
    fun ⟨T', hle', hT', hb', ha'⟩ ↦
      ⟨T'.map iso.symm.toEquiv.toEmbedding, (map_equiv_le_iff iso.symm T').mpr hle',
        isTree_map_equiv iso.symm.toEquiv hT',
        fun u ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.symm.toEquiv T' (Sum.inr u)
          simpa [iso] using h1.trans (ha' u),
        fun v ↦ by
          have h1 := ncard_neighborSet_map_equiv iso.symm.toEquiv T' (Sum.inl v)
          simpa [iso] using h1.trans (hb' v)⟩
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨T, _, _, _, _⟩ ↦ Subtype.ext (map_toEmbedding_symm_map iso.toEquiv T)
      right_inv := fun ⟨T', _, _, _, _⟩ ↦
        Subtype.ext (map_toEmbedding_symm_map iso.symm.toEquiv T') }

private lemma natCard_spanningTree_completeBipartiteGraph_degree_eq_succ_base
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (hA : Fintype.card A = 1) (f : A → ℕ) (g : B → ℕ)
    (hf : ∑ u, f u = Fintype.card B - 1) (hg : ∑ v, g v = 0) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} =
      Nat.multinomial Finset.univ f * Nat.multinomial Finset.univ g := by
  classical
  have _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hAne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀⟩ := hAne
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have _ : Nontrivial (A ⊕ B) := ⟨⟨Sum.inl u₀, Sum.inr b₀, Sum.inl_ne_inr⟩⟩
  have hg0 : ∀ v : B, g v = 0 := fun v ↦
    Finset.sum_eq_zero_iff.mp hg v (Finset.mem_univ v)
  have hmult_f : Nat.multinomial Finset.univ f = 1 := by
    have huniv : (Finset.univ : Finset A) = {u₀} :=
      (Finset.eq_univ_of_forall fun u ↦ Finset.mem_singleton.mpr (Subsingleton.elim u u₀)).symm
    rw [huniv, Nat.multinomial_singleton]
  have hmult_g : Nat.multinomial Finset.univ g = 1 := by
    simp [Nat.multinomial, hg0]
  have hstar : completeBipartiteGraph A B = starGraph (Sum.inl u₀) := by
    ext x y
    rw [starGraph_adj]
    rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
      subst hu
      simp
    · have hu : u₁ = u₀ := Subsingleton.elim u₁ u₀
      subst hu
      simp
    · have hu : u₂ = u₀ := Subsingleton.elim u₂ u₀
      subst hu
      simp
    · simp
  have hK_tree : (completeBipartiteGraph A B).IsTree := by
    rw [hstar]
    exact isTree_starGraph (Sum.inl u₀)
  have hK_left : ∀ u : A,
      ((completeBipartiteGraph A B).neighborSet (Sum.inl u)).ncard = f u + 1 := by
    intro u
    have hN : (completeBipartiteGraph A B).neighborSet (Sum.inl u) = Set.range Sum.inr := by
      ext z
      rcases z with u' | v <;> simp
    have hfu : f u = Fintype.card B - 1 := by
      have huniv : (Finset.univ : Finset A) = {u} :=
        (Finset.eq_univ_of_forall fun x ↦ Finset.mem_singleton.mpr (Subsingleton.elim x u)).symm
      rw [huniv, Finset.sum_singleton] at hf
      exact hf
    have hBpos : 1 ≤ Fintype.card B := Fintype.card_pos
    rw [hN, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, hfu]
    omega
  have hK_right : ∀ v : B,
      ((completeBipartiteGraph A B).neighborSet (Sum.inr v)).ncard = g v + 1 := by
    intro v
    have hN : (completeBipartiteGraph A B).neighborSet (Sum.inr v) = {Sum.inl u₀} := by
      ext z
      rcases z with u | v'
      · simp [Subsingleton.elim u u₀]
      · simp
    rw [hN, Set.ncard_singleton, hg0 v]
  have hunique : ∀ T : SimpleGraph (A ⊕ B),
      T ≤ completeBipartiteGraph A B → T.IsTree → T = completeBipartiteGraph A B := by
    intro T hle hT
    refine le_antisymm hle fun x y hxy ↦ ?_
    rcases x with u | v <;> rcases y with u' | v'
    · simp at hxy
    · obtain ⟨z, hz⟩ : (T.neighborSet (Sum.inr v')).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (hT.pos_ncard_neighborSet (Sum.inr v'))
      have hzK := hle hz
      rcases z with u'' | v''
      · have hu'' : u'' = u := Subsingleton.elim u'' u
        rw [← hu'']
        exact hz.symm
      · simp at hzK
    · obtain ⟨z, hz⟩ : (T.neighborSet (Sum.inr v)).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (hT.pos_ncard_neighborSet (Sum.inr v))
      have hzK := hle hz
      rcases z with u'' | v''
      · have hu'' : u'' = u' := Subsingleton.elim u'' u'
        rw [← hu'']
        exact hz
      · simp at hzK
    · simp at hxy
  let instUnique : Unique {T : SimpleGraph (A ⊕ B) //
      T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
      (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
      (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} :=
    { default := ⟨completeBipartiteGraph A B, le_rfl, hK_tree, hK_left, hK_right⟩
      uniq := fun ⟨T, hle, hT, _, _⟩ ↦ Subtype.ext (hunique T hle hT) }
  rw [Nat.card_unique, hmult_f, hmult_g, mul_one]

private def eSumCompl {A B : Type*} (u₀ : A) :
    ({x : A // x ≠ u₀} ⊕ B) ≃ {z : A ⊕ B // z ≠ Sum.inl u₀} where
  toFun
    | Sum.inl x => ⟨Sum.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
    | Sum.inr y => ⟨Sum.inr y, Sum.inr_ne_inl⟩
  invFun
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩
    | ⟨Sum.inr y, _⟩ => Sum.inr y
  left_inv z := by rcases z with ⟨x, hx⟩ | y <;> rfl
  right_inv z := by rcases z with ⟨x | y, h⟩ <;> rfl

@[simp]
private lemma eSumCompl_inl_val {A B : Type*} (u₀ : A) (x : {x : A // x ≠ u₀}) :
    (eSumCompl (B := B) u₀ (Sum.inl x)).1 = Sum.inl x.1 :=
  rfl

@[simp]
private lemma eSumCompl_inr_val {A B : Type*} (u₀ : A) (y : B) :
    (eSumCompl (A := A) u₀ (Sum.inr y)).1 = Sum.inr y :=
  rfl

private lemma completeBipartiteGraph_adj_eSumCompl {A B : Type*} (u₀ : A)
    (p q : {x : A // x ≠ u₀} ⊕ B) :
    (completeBipartiteGraph A B).Adj (eSumCompl u₀ p).1 (eSumCompl u₀ q).1 ↔
      (completeBipartiteGraph {x : A // x ≠ u₀} B).Adj p q := by
  rcases p with x | y <;> rcases q with x' | y' <;> simp

private lemma map_eSumCompl_comap {A B : Type*} (u₀ : A)
    (T' : SimpleGraph {z : A ⊕ B // z ≠ Sum.inl u₀}) :
    (T'.comap (eSumCompl u₀).toEmbedding).map (eSumCompl u₀).toEmbedding = T' := by
  rw [← comap_symm, comap_comap]
  convert comap_id
  funext p
  exact (eSumCompl u₀).apply_symm_apply p

private def attachLeafBipartiteDegreeFiberEquiv {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] {u₀ : A} (f : A → ℕ) (g : B → ℕ) (hu₀ : f u₀ = 0)
    (w : {w : B // 0 < g w}) :
    {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        T.neighborSet (Sum.inl u₀) = {Sum.inr w.1} ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} ≃
      {T'' : SimpleGraph ({x : A // x ≠ u₀} ⊕ B) //
        T'' ≤ completeBipartiteGraph {x : A // x ≠ u₀} B ∧ T''.IsTree ∧
        (∀ u, (T''.neighborSet (Sum.inl u)).ncard = f u.1 + 1) ∧
        (∀ v, (T''.neighborSet (Sum.inr v)).ncard =
          Function.update g w.1 (g w.1 - 1) v + 1)} := by
  let e : ({x : A // x ≠ u₀} ⊕ B) ≃ {z : A ⊕ B // z ≠ Sum.inl u₀} := eSumCompl u₀
  let gw := Function.update g w.1 (g w.1 - 1)
  have hgw_self : gw w.1 + 1 = g w.1 := by
    dsimp only [gw]
    rw [Function.update_self]
    exact Nat.sub_add_cancel w.2
  have hle_iff : ∀ T'' : SimpleGraph ({x : A // x ≠ u₀} ⊕ B),
      attachLeaf (Sum.inl u₀) (Sum.inr w.1) (T''.map e.toEmbedding) ≤
          completeBipartiteGraph A B ↔
        T'' ≤ completeBipartiteGraph {x : A // x ≠ u₀} B := by
    intro T''
    constructor
    · intro hle p q hpq
      rw [← completeBipartiteGraph_adj_eSumCompl u₀ p q]
      apply hle
      rw [attachLeaf_adj]
      refine Or.inl ⟨(e p).2, (e q).2, ?_⟩
      rw [map_adj]
      exact ⟨p, q, hpq, Subtype.ext rfl, Subtype.ext rfl⟩
    · intro hle p q hpq
      rw [attachLeaf_adj] at hpq
      rcases hpq with ⟨hp, hq, hmap⟩ | ⟨hs, _⟩
      · rw [map_adj] at hmap
        obtain ⟨p', q', hpq', hp', hq'⟩ := hmap
        have hpe : p = (e p').1 := (congrArg Subtype.val hp').symm
        have hqe : q = (e q').1 := (congrArg Subtype.val hq').symm
        rw [hpe, hqe]
        exact (completeBipartiteGraph_adj_eSumCompl u₀ p' q').mpr (hle hpq')
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hdeg_iff : ∀ T'' : SimpleGraph ({x : A // x ≠ u₀} ⊕ B),
      ((∀ u, ((attachLeaf (Sum.inl u₀) (Sum.inr w.1)
          (T''.map e.toEmbedding)).neighborSet (Sum.inl u)).ncard = f u + 1) ∧
        (∀ v, ((attachLeaf (Sum.inl u₀) (Sum.inr w.1)
          (T''.map e.toEmbedding)).neighborSet (Sum.inr v)).ncard = g v + 1)) ↔
        ((∀ u : {x : A // x ≠ u₀}, (T''.neighborSet (Sum.inl u)).ncard = f u.1 + 1) ∧
          (∀ v : B, (T''.neighborSet (Sum.inr v)).ncard = gw v + 1)) := by
    intro T''
    let T' := T''.map e.toEmbedding
    constructor
    · rintro ⟨hu, hv⟩
      refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
      · have hne_u : (Sum.inl u.1 : A ⊕ B) ≠ Sum.inl u₀ := fun h ↦ u.2 (Sum.inl.inj h)
        have hnc := ncard_neighborSet_attachLeaf_of_ne (w := Sum.inr w.1) T' hne_u Sum.inl_ne_inr
        have hm := ncard_neighborSet_map_equiv e T'' (Sum.inl u)
        have heq : (⟨Sum.inl u.1, hne_u⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) = e (Sum.inl u) :=
          Subtype.ext rfl
        rw [heq, hm] at hnc
        rw [← hnc]
        exact hu u.1
      · by_cases hvw : v = w.1
        · rw [hvw]
          have hnc := ncard_neighborSet_attachLeaf_target (w := Sum.inr w.1) Sum.inr_ne_inl T'
          have hm := ncard_neighborSet_map_equiv e T'' (Sum.inr w.1)
          have heq : (⟨Sum.inr w.1, Sum.inr_ne_inl⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) =
              e (Sum.inr w.1) := Subtype.ext rfl
          rw [heq, hm] at hnc
          have hv1 := hv w.1
          rw [hnc] at hv1
          omega
        · have hne_w : (Sum.inr v : A ⊕ B) ≠ Sum.inr w.1 := fun h ↦ hvw (Sum.inr.inj h)
          have hnc := ncard_neighborSet_attachLeaf_of_ne T' Sum.inr_ne_inl hne_w
          have hm := ncard_neighborSet_map_equiv e T'' (Sum.inr v)
          have heq : (⟨Sum.inr v, Sum.inr_ne_inl⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) =
              e (Sum.inr v) := Subtype.ext rfl
          rw [heq, hm] at hnc
          have hupd : gw v = g v := Function.update_of_ne hvw _ _
          rw [hupd, ← hnc]
          exact hv v
    · rintro ⟨hu, hv⟩
      refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
      · by_cases huu : u = u₀
        · subst huu
          rw [ncard_neighborSet_attachLeaf_self Sum.inr_ne_inl T', hu₀]
        · have hne_u : (Sum.inl u : A ⊕ B) ≠ Sum.inl u₀ := fun h ↦ huu (Sum.inl.inj h)
          have hnc := ncard_neighborSet_attachLeaf_of_ne (w := Sum.inr w.1) T' hne_u Sum.inl_ne_inr
          have hm := ncard_neighborSet_map_equiv e T'' (Sum.inl ⟨u, huu⟩)
          have heq : (⟨Sum.inl u, hne_u⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) =
              e (Sum.inl ⟨u, huu⟩) := Subtype.ext rfl
          rw [heq, hm] at hnc
          rw [hnc]
          exact hu ⟨u, huu⟩
      · by_cases hvw : v = w.1
        · rw [hvw]
          rw [ncard_neighborSet_attachLeaf_target Sum.inr_ne_inl T']
          have hm := ncard_neighborSet_map_equiv e T'' (Sum.inr w.1)
          have heq : (⟨Sum.inr w.1, Sum.inr_ne_inl⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) =
              e (Sum.inr w.1) := Subtype.ext rfl
          rw [heq, hm, hv w.1, hgw_self]
        · have hne_w : (Sum.inr v : A ⊕ B) ≠ Sum.inr w.1 := fun h ↦ hvw (Sum.inr.inj h)
          rw [ncard_neighborSet_attachLeaf_of_ne T' Sum.inr_ne_inl hne_w]
          have hm := ncard_neighborSet_map_equiv e T'' (Sum.inr v)
          have heq : (⟨Sum.inr v, Sum.inr_ne_inl⟩ : {z : A ⊕ B // z ≠ Sum.inl u₀}) =
              e (Sum.inr v) := Subtype.ext rfl
          rw [heq, hm, hv v]
          dsimp only [gw]
          rw [Function.update_of_ne hvw]
  exact
    { toFun := fun ⟨T, hle, hT, hN, hf, hg⟩ ↦
        let T' : SimpleGraph {z : A ⊕ B // z ≠ Sum.inl u₀} := T.induce {Sum.inl u₀}ᶜ
        let T'' := T'.comap e.toEmbedding
        have hback : T''.map e.toEmbedding = T' := map_eSumCompl_comap u₀ T'
        have hTfull : attachLeaf (Sum.inl u₀) (Sum.inr w.1) (T''.map e.toEmbedding) = T := by
          rw [hback]
          exact attachLeaf_induce_compl_singleton hN
        ⟨T'', (hle_iff T'').mp (hTfull.symm ▸ hle),
          (Iso.comap e T').isTree_iff.mpr
            (hT.induce_compl_singleton_of_neighborSet_eq_singleton hN),
          ((hdeg_iff T'').mp ⟨by simp_rw [hTfull]; exact hf, by simp_rw [hTfull]; exact hg⟩).1,
          ((hdeg_iff T'').mp ⟨by simp_rw [hTfull]; exact hf, by simp_rw [hTfull]; exact hg⟩).2⟩
      invFun := fun ⟨T'', hle'', hT'', hf'', hg''⟩ ↦
        ⟨attachLeaf (Sum.inl u₀) (Sum.inr w.1) (T''.map e.toEmbedding),
          (hle_iff T'').mpr hle'',
          (isTree_map_equiv e hT'').attachLeaf Sum.inr_ne_inl,
          neighborSet_attachLeaf_self Sum.inr_ne_inl (T''.map e.toEmbedding),
          ((hdeg_iff T'').mpr ⟨hf'', hg''⟩).1,
          ((hdeg_iff T'').mpr ⟨hf'', hg''⟩).2⟩
      left_inv := fun ⟨T, _, _, hN, _, _⟩ ↦ Subtype.ext <| by
        let T' : SimpleGraph {z : A ⊕ B // z ≠ Sum.inl u₀} := T.induce {Sum.inl u₀}ᶜ
        change attachLeaf (Sum.inl u₀) (Sum.inr w.1)
          ((T'.comap e.toEmbedding).map e.toEmbedding) = T
        rw [map_eSumCompl_comap u₀ T']
        exact attachLeaf_induce_compl_singleton hN
      right_inv := fun ⟨T'', _, _, _, _⟩ ↦ Subtype.ext <| by
        change ((attachLeaf (Sum.inl u₀) (Sum.inr w.1)
          (T''.map e.toEmbedding)).induce {Sum.inl u₀}ᶜ).comap e.toEmbedding = T''
        rw [induce_compl_singleton_attachLeaf, comap_map_eq] }

private lemma sum_compl_singleton_eq {A : Type*} [Fintype A] [DecidableEq A]
    {u₀ : A} {f : A → ℕ} (hu₀ : f u₀ = 0) :
    ∑ x : {x : A // x ≠ u₀}, f x.1 = ∑ u : A, f u := by
  have h1 : f u₀ + ∑ x ∈ Finset.univ.erase u₀, f x = ∑ u : A, f u :=
    Finset.add_sum_erase Finset.univ f (Finset.mem_univ u₀)
  rw [hu₀, zero_add] at h1
  rw [← h1]
  exact Finset.sum_bij (fun (x : {x : A // x ≠ u₀}) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma multinomial_compl_singleton {A : Type*} [Fintype A] [DecidableEq A]
    {u₀ : A} {f : A → ℕ} (hu₀ : f u₀ = 0) :
    Nat.multinomial Finset.univ (fun x : {x : A // x ≠ u₀} ↦ f x.1) =
      Nat.multinomial Finset.univ f := by
  have hprod : ∏ x : {x : A // x ≠ u₀}, (f x.1)! = ∏ u : A, (f u)! := by
    have h1 : (f u₀)! * ∏ u ∈ Finset.univ.erase u₀, (f u)! = ∏ u : A, (f u)! :=
      Finset.mul_prod_erase Finset.univ (fun u ↦ (f u)!) (Finset.mem_univ u₀)
    rw [hu₀, Nat.factorial_zero, one_mul] at h1
    rw [← h1]
    exact Finset.prod_bij (fun (x : {x : A // x ≠ u₀}) _ ↦ x.1)
      (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  simp only [Nat.multinomial, sum_compl_singleton_eq hu₀, hprod]

private lemma sum_update_eq_sub_one {B : Type*} [Fintype B] [DecidableEq B]
    {g : B → ℕ} (w : {w : B // 0 < g w}) :
    ∑ v : B, Function.update g w.1 (g w.1 - 1) v = (∑ v : B, g v) - 1 := by
  let gw := Function.update g w.1 (g w.1 - 1)
  have hupd : gw w.1 + ∑ v ∈ Finset.univ.erase w.1, gw v = ∑ v : B, gw v :=
    Finset.add_sum_erase Finset.univ gw (Finset.mem_univ w.1)
  have horig : g w.1 + ∑ v ∈ Finset.univ.erase w.1, g v = ∑ v : B, g v :=
    Finset.add_sum_erase Finset.univ g (Finset.mem_univ w.1)
  have herase : ∑ v ∈ Finset.univ.erase w.1, gw v = ∑ v ∈ Finset.univ.erase w.1, g v :=
    Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  have hself : gw w.1 + 1 = g w.1 := by
    dsimp only [gw]
    rw [Function.update_self]
    exact Nat.sub_add_cancel w.2
  change ∑ v : B, gw v = (∑ v : B, g v) - 1
  omega

private lemma sum_multinomial_update {B : Type*} [Fintype B] [DecidableEq B]
    {g : B → ℕ} (hgpos : 1 ≤ ∑ v : B, g v) :
    ∑ w : {w : B // 0 < g w}, Nat.multinomial Finset.univ (Function.update g w.1 (g w.1 - 1)) =
      Nat.multinomial Finset.univ g := by
  let gw (w : {w : B // 0 < g w}) := Function.update g w.1 (g w.1 - 1)
  have hprod_pos : 0 < ∏ v : B, (g v)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hprod_pos ?_
  rw [Finset.mul_sum, Nat.multinomial_spec Finset.univ g]
  have hterm : ∀ w : {w : B // 0 < g w},
      (∏ v : B, (g v)!) * Nat.multinomial Finset.univ (gw w) =
        g w.1 * ((∑ v : B, g v) - 1)! := by
    intro w
    have hfac : ∏ v : B, (g v)! = g w.1 * ∏ v : B, (gw w v)! := by
      have hp1 : (g w.1)! * ∏ v ∈ Finset.univ.erase w.1, (g v)! = ∏ v : B, (g v)! :=
        Finset.mul_prod_erase Finset.univ (fun v ↦ (g v)!) (Finset.mem_univ w.1)
      have hp2 : (gw w w.1)! * ∏ v ∈ Finset.univ.erase w.1, (gw w v)! = ∏ v : B, (gw w v)! :=
        Finset.mul_prod_erase Finset.univ (fun v ↦ (gw w v)!) (Finset.mem_univ w.1)
      have herase : ∏ v ∈ Finset.univ.erase w.1, (gw w v)! =
          ∏ v ∈ Finset.univ.erase w.1, (g v)! :=
        Finset.prod_congr rfl fun v hv ↦
          congrArg Nat.factorial (Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _)
      have hself_fac : (g w.1)! = g w.1 * (gw w w.1)! := by
        have hupd : gw w w.1 = g w.1 - 1 := Function.update_self w.1 _ _
        have hw_eq : g w.1 = (g w.1 - 1) + 1 := (Nat.sub_add_cancel w.2).symm
        rw [hupd]
        conv_lhs => rw [hw_eq, Nat.factorial_succ, ← hw_eq]
      rw [← hp1, ← hp2, herase, hself_fac, mul_assoc]
    rw [hfac, mul_assoc, Nat.multinomial_spec Finset.univ (gw w), sum_update_eq_sub_one w]
  change ∑ w : {w : B // 0 < g w}, (∏ v : B, (g v)!) * Nat.multinomial Finset.univ (gw w) = _
  simp_rw [hterm]
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : B ↦ 0 < g w)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun w ↦ g w * ((∑ v : B, g v) - 1)!)]
  have hsub : ∑ v ∈ Finset.univ.filter (fun w : B ↦ 0 < g w), g v * ((∑ x : B, g x) - 1)! =
      ∑ v : B, g v * ((∑ x : B, g x) - 1)! := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
    rw [Finset.mem_filter] at hv
    have hgv0 : g v = 0 := by
      have hnot : ¬ (0 < g v) := fun hp ↦ hv ⟨Finset.mem_univ v, hp⟩
      omega
    rw [hgv0, zero_mul]
  rw [hsub, ← Finset.sum_mul, show (∑ v : B, g v) = ((∑ v : B, g v) - 1) + 1 by omega,
    Nat.factorial_succ]
  simp

private lemma exists_zero_left_or_right {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (f : A → ℕ) (g : B → ℕ)
    (hf : ∑ u, f u = Fintype.card B - 1) (hg : ∑ v, g v = Fintype.card A - 1) :
    (∃ u₀ : A, f u₀ = 0) ∨ (∃ v₀ : B, g v₀ = 0) := by
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos
  by_contra! h
  have hle1 : ∑ _u : A, 1 ≤ ∑ u : A, f u :=
    Finset.sum_le_sum fun u _ ↦ Nat.pos_of_ne_zero (h.1 u)
  have hle2 : ∑ _v : B, 1 ≤ ∑ v : B, g v :=
    Finset.sum_le_sum fun v _ ↦ Nat.pos_of_ne_zero (h.2 v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hf] at hle1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hg] at hle2
  omega

private lemma natCard_spanningTree_completeBipartiteGraph_degree_eq_succ_aux :
    ∀ k : ℕ, ∀ {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
      Fintype.card A + Fintype.card B = k →
      ∀ (f : A → ℕ) (g : B → ℕ),
        ∑ u, f u = Fintype.card B - 1 →
        ∑ v, g v = Fintype.card A - 1 →
        Nat.card {T : SimpleGraph (A ⊕ B) //
            T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
            (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
            (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} =
          Nat.multinomial Finset.univ f * Nat.multinomial Finset.univ g := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B _ _ _ _ hk f g hf hg
    by_cases hA1 : Fintype.card A = 1
    · rw [hA1, Nat.sub_self] at hg
      exact natCard_spanningTree_completeBipartiteGraph_degree_eq_succ_base hA1 f g hf hg
    · by_cases hB1 : Fintype.card B = 1
      · rw [hB1, Nat.sub_self] at hf
        rw [natCard_spanningTree_completeBipartiteGraph_comm, mul_comm]
        exact natCard_spanningTree_completeBipartiteGraph_degree_eq_succ_base hB1 g f hg hf
      · have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
        have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
        have hA2 : 2 ≤ Fintype.card A := by omega
        have hB2 : 2 ≤ Fintype.card B := by omega
        have stepLeft : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y],
            Fintype.card X + Fintype.card Y = k →
            2 ≤ Fintype.card X → 2 ≤ Fintype.card Y →
            ∀ (p : X → ℕ) (q : Y → ℕ),
              ∑ x, p x = Fintype.card Y - 1 → ∑ y, q y = Fintype.card X - 1 →
              ∀ x₀ : X, p x₀ = 0 →
              Nat.card {T : SimpleGraph (X ⊕ Y) //
                  T ≤ completeBipartiteGraph X Y ∧ T.IsTree ∧
                  (∀ x, (T.neighborSet (Sum.inl x)).ncard = p x + 1) ∧
                  (∀ y, (T.neighborSet (Sum.inr y)).ncard = q y + 1)} =
                Nat.multinomial Finset.univ p * Nat.multinomial Finset.univ q := by
          intro X Y _ _ _ _ hXY hX2 hY2 p q hp hq x₀ hx₀
          classical
          let Cand := {w : Y // 0 < q w}
          let Target := {T : SimpleGraph (X ⊕ Y) //
            T ≤ completeBipartiteGraph X Y ∧ T.IsTree ∧
            (∀ x, (T.neighborSet (Sum.inl x)).ncard = p x + 1) ∧
            (∀ y, (T.neighborSet (Sum.inr y)).ncard = q y + 1)}
          let Fiber (w : Cand) := {T : SimpleGraph (X ⊕ Y) //
            T ≤ completeBipartiteGraph X Y ∧ T.IsTree ∧
            T.neighborSet (Sum.inl x₀) = {Sum.inr w.1} ∧
            (∀ x, (T.neighborSet (Sum.inl x)).ncard = p x + 1) ∧
            (∀ y, (T.neighborSet (Sum.inr y)).ncard = q y + 1)}
          have hsplit : (Σ w : Cand, Fiber w) ≃ Target := by
            refine Equiv.ofBijective
              (fun z ↦ ⟨z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.2⟩) ⟨?_, ?_⟩
            · rintro ⟨w₁, T₁, _, _, hN₁, _⟩ ⟨w₂, T₂, _, _, hN₂, _⟩ heq
              have hTeq : T₁ = T₂ := congrArg Subtype.val heq
              subst hTeq
              have hweq : w₁ = w₂ := Subtype.ext <| Sum.inr.inj <|
                Set.singleton_eq_singleton_iff.mp (hN₁.symm.trans hN₂)
              subst hweq
              rfl
            · rintro ⟨T, hle, hT, hpT, hqT⟩
              have hnc1 : (T.neighborSet (Sum.inl x₀)).ncard = 1 := by rw [hpT x₀, hx₀]
              obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hnc1
              have hadj : T.Adj (Sum.inl x₀) z := by
                rw [← mem_neighborSet, hz]
                exact Set.mem_singleton z
              have hadjK := hle hadj
              rcases z with x' | w
              · simp at hadjK
              · have hcard3 : 3 ≤ Nat.card (X ⊕ Y) := by
                  rw [Nat.card_eq_fintype_card, Fintype.card_sum]
                  omega
                have h2le := hT.two_le_ncard_neighborSet_of_ncard_neighborSet_eq_one
                  hcard3 hnc1 hadj
                have hqw : 0 < q w := by
                  have := hqT w
                  omega
                exact ⟨⟨⟨w, hqw⟩, ⟨T, hle, hT, hz, hpT, hqT⟩⟩, rfl⟩
          let _ : Unique {x : X // x = x₀} :=
            { default := ⟨x₀, rfl⟩
              uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
          have hcard_compl : Fintype.card {x : X // x ≠ x₀} = Fintype.card X - 1 := by
            rw [Fintype.card_subtype_compl, @Fintype.card_unique {x : X // x = x₀} _ _]
          have _ : Nonempty {x : X // x ≠ x₀} := Fintype.card_pos_iff.mp (by omega)
          have hlt : Fintype.card {x : X // x ≠ x₀} + Fintype.card Y < k := by omega
          have hfib_card : ∀ w : Cand,
              Nat.card (Fiber w) =
                Nat.multinomial Finset.univ (fun x : {x : X // x ≠ x₀} ↦ p x.1) *
                  Nat.multinomial Finset.univ (Function.update q w.1 (q w.1 - 1)) := by
            intro w
            rw [Nat.card_congr (attachLeafBipartiteDegreeFiberEquiv p q hx₀ w)]
            exact ih (Fintype.card {x : X // x ≠ x₀} + Fintype.card Y) hlt rfl
              (fun x : {x : X // x ≠ x₀} ↦ p x.1) (Function.update q w.1 (q w.1 - 1))
              ((sum_compl_singleton_eq hx₀).trans hp)
              (by rw [sum_update_eq_sub_one w, hq, hcard_compl])
          rw [← Nat.card_congr hsplit, Nat.card_sigma]
          simp_rw [hfib_card, ← Finset.mul_sum, multinomial_compl_singleton hx₀]
          dsimp only [Cand]
          rw [sum_multinomial_update (by omega : 1 ≤ ∑ y : Y, q y)]
        rcases exists_zero_left_or_right f g hf hg with ⟨u₀, hu₀⟩ | ⟨v₀, hv₀⟩
        · exact stepLeft hk hA2 hB2 f g hf hg u₀ hu₀
        · rw [natCard_spanningTree_completeBipartiteGraph_comm, mul_comm]
          exact stepLeft (by omega) hB2 hA2 g f hg hf v₀ hv₀

private lemma multinomial_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℕ) :
    Nat.multinomial Finset.univ (fun a ↦ f (e a)) = Nat.multinomial Finset.univ f := by
  have hsum : ∑ a : α, f (e a) = ∑ b : β, f b :=
    Fintype.sum_equiv e (fun a ↦ f (e a)) f fun _ ↦ rfl
  have hprod : ∏ a : α, (f (e a))! = ∏ b : β, (f b)! :=
    Fintype.prod_equiv e (fun a ↦ (f (e a))!) (fun b ↦ (f b)!) fun _ ↦ rfl
  simp only [Nat.multinomial, hsum, hprod]

/-- **Bipartite degree-sequence formula (`Nat.card` shifted form).** On finite nonempty parts `A`
and `B`, the number of spanning trees `T ≤ completeBipartiteGraph A B` with
`(T.neighborSet (Sum.inl u)).ncard = f u + 1` and `(T.neighborSet (Sum.inr v)).ncard = g v + 1`
equals `Nat.multinomial Finset.univ f * Nat.multinomial Finset.univ g` when
`∑ u, f u = Fintype.card B - 1` and `∑ v, g v = Fintype.card A - 1`, and `0` otherwise. -/
theorem natCard_spanningTree_completeBipartiteGraph_degree_eq_succ
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → ℕ) (g : B → ℕ) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} =
      if ∑ u, f u = Fintype.card B - 1 ∧ ∑ v, g v = Fintype.card A - 1 then
        Nat.multinomial Finset.univ f * Nat.multinomial Finset.univ g
      else 0 := by
  split_ifs with hsum
  · classical
    let eA := Fintype.equivFin A
    let eB := Fintype.equivFin B
    let f' : Fin (Fintype.card A) → ℕ := fun i ↦ f (eA.symm i)
    let g' : Fin (Fintype.card B) → ℕ := fun j ↦ g (eB.symm j)
    have _ : Nonempty (Fin (Fintype.card A)) := ⟨eA (Classical.arbitrary A)⟩
    have _ : Nonempty (Fin (Fintype.card B)) := ⟨eB (Classical.arbitrary B)⟩
    have hcongr := natCard_spanningTree_completeBipartiteGraph_congr
      eA eB (fun i ↦ f' i + 1) (fun j ↦ g' j + 1)
    have hf_eq : ∀ u, f' (eA u) = f u := fun u ↦ by simp [f']
    have hg_eq : ∀ v, g' (eB v) = g v := fun v ↦ by simp [g']
    simp_rw [hf_eq, hg_eq] at hcongr
    have hf' : ∑ i, f' i = Fintype.card (Fin (Fintype.card B)) - 1 := by
      rw [Fintype.card_fin, ← hsum.1]
      exact (Fintype.sum_equiv eA f (fun i ↦ f (eA.symm i)) fun _ ↦ by simp).symm
    have hg' : ∑ j, g' j = Fintype.card (Fin (Fintype.card A)) - 1 := by
      rw [Fintype.card_fin, ← hsum.2]
      exact (Fintype.sum_equiv eB g (fun j ↦ g (eB.symm j)) fun _ ↦ by simp).symm
    rw [hcongr, natCard_spanningTree_completeBipartiteGraph_degree_eq_succ_aux
      (Fintype.card (Fin (Fintype.card A)) + Fintype.card (Fin (Fintype.card B))) rfl f' g' hf' hg']
    have hmf := multinomial_equiv eA f'
    have hmg := multinomial_equiv eB g'
    simp_rw [hf_eq] at hmf
    simp_rw [hg_eq] at hmg
    rw [hmf, hmg]
  · have _ : IsEmpty {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = f u + 1) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = g v + 1)} :=
      ⟨fun ⟨T, hle, hT, hfT, hgT⟩ ↦ hsum ⟨by
        have hs := IsTree.sum_ncard_neighborSet_left_sub_one hT hle
        have hcongr : ∑ u : A, ((T.neighborSet (Sum.inl u)).ncard - 1) = ∑ u : A, f u :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hfT u]; rfl
        exact hcongr ▸ hs, by
        have hs := IsTree.sum_ncard_neighborSet_right_sub_one hT hle
        have hcongr : ∑ v : B, ((T.neighborSet (Sum.inr v)).ncard - 1) = ∑ v : B, g v :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hgT v]; rfl
        exact hcongr ▸ hs⟩⟩
    exact Nat.card_of_isEmpty

private lemma sum_bipartite_sub_one_eq {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (a : A → ℕ) (b : B → ℕ)
    (ha : ∀ u, 1 ≤ a u) (hb : ∀ v, 1 ≤ b v)
    (hsa : ∑ u, a u = Fintype.card A + Fintype.card B - 1)
    (hsb : ∑ v, b v = Fintype.card A + Fintype.card B - 1) :
    ∑ u : A, (a u - 1) = Fintype.card B - 1 ∧ ∑ v : B, (b v - 1) = Fintype.card A - 1 := by
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_tsub_distrib Finset.univ (fun u _ ↦ ha u),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsa]
    omega
  · rw [Finset.sum_tsub_distrib Finset.univ (fun v _ ↦ hb v),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsb]
    omega

/-- **Bipartite degree-sequence formula (`Nat.card` multinomial form).** On finite nonempty parts
`A` and `B`, for positive degree assignments `a : A → ℕ` and `b : B → ℕ` with
`∑ u, a u = Fintype.card A + Fintype.card B - 1` and
`∑ v, b v = Fintype.card A + Fintype.card B - 1`, the number of spanning trees of
`completeBipartiteGraph A B` realizing degrees `a` on `A` and `b` on `B` equals
`Nat.multinomial Finset.univ (fun u ↦ a u - 1) * Nat.multinomial Finset.univ (fun v ↦ b v - 1)`. -/
theorem natCard_spanningTree_completeBipartiteGraph_degree_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → ℕ) (b : B → ℕ) (ha : ∀ u, 1 ≤ a u) (hb : ∀ v, 1 ≤ b v)
    (hsa : ∑ u, a u = Fintype.card A + Fintype.card B - 1)
    (hsb : ∑ v, b v = Fintype.card A + Fintype.card B - 1) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} =
      Nat.multinomial Finset.univ (fun u ↦ a u - 1) *
        Nat.multinomial Finset.univ (fun v ↦ b v - 1) := by
  have heq : {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} ≃
      {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = (a u - 1) + 1) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = (b v - 1) + 1)} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr (forall_congr' fun u ↦ by rw [Nat.sub_add_cancel (ha u)])
        (forall_congr' fun v ↦ by rw [Nat.sub_add_cancel (hb v)])
  rw [Nat.card_congr heq, natCard_spanningTree_completeBipartiteGraph_degree_eq_succ,
    ite_eq_left_iff.mpr fun h ↦ absurd (sum_bipartite_sub_one_eq a b ha hb hsa hsb) h]

/-- **Bipartite degree-sequence formula (factorial-division form).** -/
theorem natCard_spanningTree_completeBipartiteGraph_degree_eq_div
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → ℕ) (b : B → ℕ) (ha : ∀ u, 1 ≤ a u) (hb : ∀ v, 1 ≤ b v)
    (hsa : ∑ u, a u = Fintype.card A + Fintype.card B - 1)
    (hsb : ∑ v, b v = Fintype.card A + Fintype.card B - 1) :
    Nat.card {T : SimpleGraph (A ⊕ B) //
        T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
        (∀ u, (T.neighborSet (Sum.inl u)).ncard = a u) ∧
        (∀ v, (T.neighborSet (Sum.inr v)).ncard = b v)} =
      (Fintype.card A - 1)! * (Fintype.card B - 1)! /
        ((∏ u : A, (a u - 1)!) * ∏ v : B, (b v - 1)!) := by
  have hsub := sum_bipartite_sub_one_eq a b ha hb hsa hsb
  let P₁ := ∏ u : A, (a u - 1)!
  let P₂ := ∏ v : B, (b v - 1)!
  let M₁ := Nat.multinomial Finset.univ (fun u : A ↦ a u - 1)
  let M₂ := Nat.multinomial Finset.univ (fun v : B ↦ b v - 1)
  have hpos : 0 < P₁ * P₂ := Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  have hspec₁ : P₁ * M₁ = (Fintype.card B - 1)! := by
    rw [← hsub.1]
    exact Nat.multinomial_spec Finset.univ (fun u : A ↦ a u - 1)
  have hspec₂ : P₂ * M₂ = (Fintype.card A - 1)! := by
    rw [← hsub.2]
    exact Nat.multinomial_spec Finset.univ (fun v : B ↦ b v - 1)
  have hmul : (P₁ * P₂) * (M₁ * M₂) = (Fintype.card A - 1)! * (Fintype.card B - 1)! := by
    calc (P₁ * P₂) * (M₁ * M₂) = (P₂ * M₂) * (P₁ * M₁) := by ring
      _ = (Fintype.card A - 1)! * (Fintype.card B - 1)! := by rw [hspec₂, hspec₁]
  rw [natCard_spanningTree_completeBipartiteGraph_degree_eq a b ha hb hsa hsb]
  change M₁ * M₂ = _
  rw [← Nat.mul_div_cancel_left (M₁ * M₂) hpos, hmul]

/-- Specialization to `Fin m` and `Fin n` of the multinomial bipartite degree-sequence formula. -/
theorem natCard_spanningTree_completeBipartiteGraph_fin_degree_eq
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hsa : ∑ i, a i = m + n - 1) (hsb : ∑ j, b j = m + n - 1) :
    Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) //
        T ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ T.IsTree ∧
        (∀ i, (T.neighborSet (Sum.inl i)).ncard = a i) ∧
        (∀ j, (T.neighborSet (Sum.inr j)).ncard = b j)} =
      Nat.multinomial Finset.univ (fun i ↦ a i - 1) *
        Nat.multinomial Finset.univ (fun j ↦ b j - 1) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact natCard_spanningTree_completeBipartiteGraph_degree_eq a b ha hb
    (by simpa [Fintype.card_fin] using hsa) (by simpa [Fintype.card_fin] using hsb)

/-- Specialization to `Fin m` and `Fin n` of the factorial-division bipartite degree-sequence
formula. -/
theorem natCard_spanningTree_completeBipartiteGraph_fin_degree_eq_div
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin m → ℕ) (b : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (hsa : ∑ i, a i = m + n - 1) (hsb : ∑ j, b j = m + n - 1) :
    Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) //
        T ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ T.IsTree ∧
        (∀ i, (T.neighborSet (Sum.inl i)).ncard = a i) ∧
        (∀ j, (T.neighborSet (Sum.inr j)).ncard = b j)} =
      (m - 1)! * (n - 1)! / ((∏ i : Fin m, (a i - 1)!) * ∏ j : Fin n, (b j - 1)!) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using
    natCard_spanningTree_completeBipartiteGraph_degree_eq_div a b ha hb
      (by simpa [Fintype.card_fin] using hsa) (by simpa [Fintype.card_fin] using hsb)

end CompleteBipartiteDegree

/-! ### 2. Fiedler–Sedláček Formula -/

section FiedlerSedlacek

/-- **Fiedler–Sedláček formula.** For finite nonempty vertex types `A` and `B`, the number of
spanning trees of `completeBipartiteGraph A B` equals
`(Fintype.card A) ^ (Fintype.card B - 1) * (Fintype.card B) ^ (Fintype.card A - 1)`. -/
theorem spanningTreeCount_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    spanningTreeCount (completeBipartiteGraph A B) =
      (Fintype.card A) ^ (Fintype.card B - 1) * (Fintype.card B) ^ (Fintype.card A - 1) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have _ : Nontrivial (A ⊕ B) := ⟨⟨Sum.inl a₀, Sum.inr b₀, Sum.inl_ne_inr⟩⟩
  let AntiA := ↥(Finset.piAntidiag (Finset.univ : Finset A) (Fintype.card B - 1))
  let AntiB := ↥(Finset.piAntidiag (Finset.univ : Finset B) (Fintype.card A - 1))
  let degMap : {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree} →
      AntiA × AntiB :=
    fun ⟨T, hle, hT⟩ ↦
      (⟨fun u ↦ (T.neighborSet (Sum.inl u)).ncard - 1,
          Finset.mem_piAntidiag.mpr
            ⟨IsTree.sum_ncard_neighborSet_left_sub_one hT hle, fun _ _ ↦ Finset.mem_univ _⟩⟩,
       ⟨fun v ↦ (T.neighborSet (Sum.inr v)).ncard - 1,
          Finset.mem_piAntidiag.mpr
            ⟨IsTree.sum_ncard_neighborSet_right_sub_one hT hle, fun _ _ ↦ Finset.mem_univ _⟩⟩)
  have hfib : ∀ p : AntiA × AntiB,
      {T : {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree} //
          degMap T = p} ≃
        {T : SimpleGraph (A ⊕ B) //
          T ≤ completeBipartiteGraph A B ∧ T.IsTree ∧
          (∀ u, (T.neighborSet (Sum.inl u)).ncard = p.1.1 u + 1) ∧
          (∀ v, (T.neighborSet (Sum.inr v)).ncard = p.2.1 v + 1)} := by
    intro p
    exact
      { toFun := fun ⟨⟨T, hle, hT⟩, hmap⟩ ↦ ⟨T, hle, hT, fun u ↦ by
          have hu : (T.neighborSet (Sum.inl u)).ncard - 1 = p.1.1 u :=
            congrFun (congrArg Subtype.val (congrArg Prod.fst hmap)) u
          have hpos := hT.pos_ncard_neighborSet (Sum.inl u)
          omega, fun v ↦ by
          have hv : (T.neighborSet (Sum.inr v)).ncard - 1 = p.2.1 v :=
            congrFun (congrArg Subtype.val (congrArg Prod.snd hmap)) v
          have hpos := hT.pos_ncard_neighborSet (Sum.inr v)
          omega⟩
        invFun := fun ⟨T, hle, hT, hf, hg⟩ ↦ ⟨⟨T, hle, hT⟩, Prod.ext
          (Subtype.ext <| funext fun u ↦ by dsimp only [degMap]; rw [hf u]; rfl)
          (Subtype.ext <| funext fun v ↦ by dsimp only [degMap]; rw [hg v]; rfl)⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  have hfib_card : ∀ p : AntiA × AntiB,
      Nat.card {T : {T : SimpleGraph (A ⊕ B) // T ≤ completeBipartiteGraph A B ∧ T.IsTree} //
          degMap T = p} =
        Nat.multinomial Finset.univ p.1.1 * Nat.multinomial Finset.univ p.2.1 := by
    intro p
    rw [Nat.card_congr (hfib p), natCard_spanningTree_completeBipartiteGraph_degree_eq_succ,
      ite_eq_left_iff.mpr fun h ↦
        absurd ⟨(Finset.mem_piAntidiag.mp p.1.2).1, (Finset.mem_piAntidiag.mp p.2.2).1⟩ h]
  rw [spanningTreeCount_def, ← Nat.card_congr (Equiv.sigmaFiberEquiv degMap), Nat.card_sigma]
  simp_rw [hfib_card, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset A) (Fintype.card B - 1))
      (fun f ↦ Nat.multinomial Finset.univ f),
    Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset B) (Fintype.card A - 1))
      (fun g ↦ Nat.multinomial Finset.univ g)]
  have hmultA := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset A)
    (fun _ : A ↦ (1 : ℕ)) (Fintype.card B - 1)
  have hmultB := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset B)
    (fun _ : B ↦ (1 : ℕ)) (Fintype.card A - 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one, Nat.cast_id] at hmultA hmultB
  rw [← hmultA, ← hmultB]

/-- Specialization of the Fiedler–Sedláček formula to `Fin m` and `Fin n` for `1 ≤ m` and
`1 ≤ n`. -/
theorem spanningTreeCount_completeBipartiteGraph_fin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    spanningTreeCount (completeBipartiteGraph (Fin m) (Fin n)) = m ^ (n - 1) * n ^ (m - 1) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using
    spanningTreeCount_completeBipartiteGraph (A := Fin m) (B := Fin n)

end FiedlerSedlacek

/-! ### 3. Concrete Evaluations and Non-Vacuity Witnesses -/

section Witnesses

/-- `K_{2,2}` has `2 ^ 1 * 2 ^ 1 = 4` spanning trees. -/
theorem spanningTreeCount_completeBipartiteGraph_fin_two_two :
    spanningTreeCount (completeBipartiteGraph (Fin 2) (Fin 2)) = 4 := by
  rw [spanningTreeCount_completeBipartiteGraph_fin (by decide) (by decide)]
  norm_num

/-- `K_{2,3}` has `2 ^ 2 * 3 ^ 1 = 12` spanning trees. -/
theorem spanningTreeCount_completeBipartiteGraph_fin_two_three :
    spanningTreeCount (completeBipartiteGraph (Fin 2) (Fin 3)) = 12 := by
  rw [spanningTreeCount_completeBipartiteGraph_fin (by decide) (by decide)]
  norm_num

/-- `K_{3,3}` has `3 ^ 2 * 3 ^ 2 = 81` spanning trees. -/
theorem spanningTreeCount_completeBipartiteGraph_fin_three_three :
    spanningTreeCount (completeBipartiteGraph (Fin 3) (Fin 3)) = 81 := by
  rw [spanningTreeCount_completeBipartiteGraph_fin (by decide) (by decide)]
  norm_num

/-- Prescribed-degree witness on `K_{2,3}`: there are `2` spanning trees of
`completeBipartiteGraph (Fin 2) (Fin 3)` with left degrees `![2, 2]` and right degrees
`![2, 1, 1]`. -/
theorem natCard_spanningTree_completeBipartiteGraph_fin_two_three_degrees :
    Nat.card {T : SimpleGraph (Fin 2 ⊕ Fin 3) //
        T ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ T.IsTree ∧
        (∀ i, (T.neighborSet (Sum.inl i)).ncard = ![2, 2] i) ∧
        (∀ j, (T.neighborSet (Sum.inr j)).ncard = ![2, 1, 1] j)} = 2 := by
  rw [natCard_spanningTree_completeBipartiteGraph_fin_degree_eq (by decide) (by decide)
    ![2, 2] ![2, 1, 1] (fun i ↦ by fin_cases i <;> decide) (fun j ↦ by fin_cases j <;> decide)
    (by rw [Fin.sum_univ_two]; decide) (by rw [Fin.sum_univ_three]; decide)]
  rw [Nat.multinomial, Nat.multinomial, Fin.sum_univ_two, Fin.prod_univ_two,
    Fin.sum_univ_three, Fin.prod_univ_three]
  decide

/-- Intended-domain non-vacuity witness: there exists a spanning tree of `K_{2,3}` realizing
left degrees `![2, 2]` and right degrees `![2, 1, 1]`. -/
theorem exists_spanningTree_completeBipartiteGraph_fin_two_three_degrees :
    ∃ T : SimpleGraph (Fin 2 ⊕ Fin 3),
      T ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ T.IsTree ∧
      (∀ i, (T.neighborSet (Sum.inl i)).ncard = ![2, 2] i) ∧
      (∀ j, (T.neighborSet (Sum.inr j)).ncard = ![2, 1, 1] j) := by
  have hpos : 0 < Nat.card {T : SimpleGraph (Fin 2 ⊕ Fin 3) //
      T ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ T.IsTree ∧
      (∀ i, (T.neighborSet (Sum.inl i)).ncard = ![2, 2] i) ∧
      (∀ j, (T.neighborSet (Sum.inr j)).ncard = ![2, 1, 1] j)} := by
    rw [natCard_spanningTree_completeBipartiteGraph_fin_two_three_degrees]
    decide
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨T, hT⟩

/-- Prescribed-degree witness on `K_4`: there are `2` spanning trees of `completeGraph (Fin 4)`
with degree sequence `![1, 1, 2, 2]`. -/
theorem natCard_spanningTree_completeGraph_fin_four_path_degrees :
    Nat.card {T : SimpleGraph (Fin 4) // T ≤ completeGraph (Fin 4) ∧ T.IsTree ∧
        ∀ i, (T.neighborSet i).ncard = ![1, 1, 2, 2] i} = 2 := by
  rw [natCard_spanningTree_completeGraph_fin_degree_eq (by decide) ![1, 1, 2, 2]
    (fun i ↦ by fin_cases i <;> decide) (by rw [Fin.sum_univ_four]; decide)]
  rw [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four]
  decide

end Witnesses

end Papers.arxiv_2602_13750
