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

public import Papers.arxiv_2605_14882.WalkTree

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Order

/-!
# Matching–Spectral Root Equality and Subhypergraph Strictness

This module proves the matching polynomial recurrence relating a `k`-graph `H` to its `k`-walk-tree
`T(H, ≺, u)` (`matchingPoly_walkTree_identity`), derives Theorem 2.4 (`λ(H) = ρ(T(H, ≺, u))` and
simplicity of `λ(H)` for every connected `k`-graph `H`), and proves Lemma 3.3 (strict and
non-strict subhypergraph monotonicity of `λ`), all under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_14882`:
- **Theorem 2.4**: `matchingPoly_walkTree_identity`,
  `eval_deleteVert_matchingPoly_pos_at_walkTree_spectralRadius`,
  `largestMatchingRoot_deleteVert_lt_spectralRadius_walkTree`,
  `IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius`,
  `IsConnected.eval_matchingPoly_largestMatchingRoot`,
  `IsConnected.eval_deleteVert_matchingPoly_pos`,
  `IsConnected.eval_derivative_matchingPoly_pos`,
  `IsConnected.rootMultiplicity_largestMatchingRoot`.
- **Lemma 3.3**: `IsConnected.largestMatchingRoot_le_of_isSubhypergraph`,
  `IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph`,
  `IsConnected.largestMatchingRoot_eq_iff_of_isSubhypergraph`,
  `not_literal_lemma_3_3_unguarded`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 2.3, Theorem 2.4 (lines 996–999) and Section 3, Lemma 3.3
  (lines 1147–1152).

## Formalization notes

- On `Hypergraph V`, the empty hypergraph `⊥` (`V(⊥) = ∅`) is a subhypergraph of the
  isolated-vertex connected `k`-graph `trivialOn {()}` (`V = {()}`, `E = ∅`), and both have
  `largestMatchingRoot k = 0` (`not_literal_lemma_3_3_unguarded`). Accordingly,
  `IsConnected.largestMatchingRoot_eq_iff_of_isSubhypergraph` includes the sharp non-degeneracy
  guard `V(G).Nonempty ∨ E(H).Nonempty`; see `README.md`.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

/-! ### Section 2: Matching polynomial identity and Theorem 2.4 (`λ(H) = ρ(T(H, lt, u))`) -/

section WalkTreeSpectralTheorem

variable {V : Type*}

private noncomputable def isoDeleteVertOfIso {V₁ V₂ : Type*} {G₁ : Hypergraph V₁}
    {G₂ : Hypergraph V₂} (φ : G₁.Iso G₂) {v₁ : V₁} (hv₁ : v₁ ∈ V(G₁)) {v₂ : V₂}
    (hv₂ : (φ.toEquiv ⟨v₁, hv₁⟩).1 = v₂) : (deleteVert G₁ v₁).Iso (deleteVert G₂ v₂) := by
  have hv₁_ne : ∀ x : V₁, x ∈ V(deleteVert G₁ v₁) → x ∈ V(G₁) ∧ x ≠ v₁ := by
    simp [deleteVert_vertexSet]
  have hv₂_ne : ∀ y : V₂, y ∈ V(deleteVert G₂ v₂) → y ∈ V(G₂) ∧ y ≠ v₂ := by
    simp [deleteVert_vertexSet]
  let toFun : V(deleteVert G₁ v₁) → V(deleteVert G₂ v₂) := fun x ↦
    ⟨(φ.toEquiv ⟨x.1, (hv₁_ne x.1 x.2).1⟩).1, by
      rw [deleteVert_vertexSet]
      exact ⟨(φ.toEquiv ⟨x.1, (hv₁_ne x.1 x.2).1⟩).2, fun h ↦ (hv₁_ne x.1 x.2).2
        (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext (h.trans hv₂.symm))))⟩⟩
  let invFun : V(deleteVert G₂ v₂) → V(deleteVert G₁ v₁) := fun y ↦
    ⟨(φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩).1, by
      rw [deleteVert_vertexSet]
      refine ⟨(φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩).2, fun h ↦ (hv₂_ne y.1 y.2).2 ?_⟩
      have h1 : φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩ = ⟨v₁, hv₁⟩ := Subtype.ext h
      simpa [hv₂] using congrArg (fun z ↦ (φ.toEquiv z).1) h1⟩
  let eqv : V(deleteVert G₁ v₁) ≃ V(deleteVert G₂ v₂) :=
    ⟨toFun, invFun, fun _ ↦ Subtype.ext (by simp [toFun, invFun]),
      fun _ ↦ Subtype.ext (by simp [toFun, invFun])⟩
  have hmap_sub : ∀ {s : Set V₁}, s ⊆ V(deleteVert G₁ v₁) →
      Hypergraph.mapSet eqv s = φ.mapSet s := fun {s} hs ↦ by
    ext y; simp only [Hypergraph.mem_mapSet_iff, φ.mem_mapSet_iff]
    refine ⟨fun ⟨x, hxs, hxy⟩ ↦ ⟨hxy ▸ (φ.toEquiv ⟨x.1, (hv₁_ne x.1 x.2).1⟩).2, ?_⟩,
      fun ⟨hy, hsy⟩ ↦ ?_⟩
    · have hsub : φ.toEquiv.symm ⟨y, hxy ▸ (φ.toEquiv ⟨x.1, (hv₁_ne x.1 x.2).1⟩).2⟩ =
          ⟨x.1, (hv₁_ne x.1 x.2).1⟩ := φ.toEquiv.symm_apply_eq.mpr (Subtype.ext hxy.symm)
      simpa [hsub] using hxs
    · have hyne : y ≠ v₂ := fun heq ↦ by
        subst heq
        have h1 : ⟨v₁, hv₁⟩ = φ.toEquiv.symm ⟨y, hy⟩ :=
          (φ.toEquiv.symm_apply_eq.mpr (Subtype.ext hv₂.symm)).symm
        exact (hv₁_ne v₁ (hs (by simpa [← h1] using hsy))).2 rfl
      refine ⟨invFun ⟨y, by rw [deleteVert_vertexSet]; exact ⟨hy, hyne⟩⟩, hsy, ?_⟩
      change (φ.toEquiv ⟨(φ.toEquiv.symm ⟨y, hy⟩).1, _⟩).1 = y; simp
  have hsymm_sub : ∀ {t : Set V₂}, t ⊆ V(deleteVert G₂ v₂) →
      Hypergraph.mapSet eqv.symm t = φ.symm.mapSet t := fun {t} ht ↦ by
    ext x; simp only [Hypergraph.mem_mapSet_iff, φ.symm.mem_mapSet_iff]
    refine ⟨fun ⟨y, hyt, hyx⟩ ↦ ⟨hyx ▸ (φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩).2, ?_⟩,
      fun ⟨hx, htx⟩ ↦ ?_⟩
    · have : φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩ =
          ⟨x, hyx ▸ (φ.toEquiv.symm ⟨y.1, (hv₂_ne y.1 y.2).1⟩).2⟩ := Subtype.ext hyx
      have hsub := congrArg φ.toEquiv this
      rw [Equiv.apply_symm_apply] at hsub; simpa [← hsub] using hyt
    · have hxne : x ≠ v₁ := fun heq ↦ by
        subst heq; exact (hv₂_ne v₂ (ht (by simpa [← hv₂] using htx))).2 rfl
      refine ⟨toFun ⟨x, by rw [deleteVert_vertexSet]; exact ⟨hx, hxne⟩⟩, htx, ?_⟩
      change (φ.toEquiv.symm ⟨(φ.toEquiv ⟨x, hx⟩).1, _⟩).1 = x; simp
  refine Iso.ofBijectiveEdges eqv (fun e he ↦ ?_) (fun f hf ↦ ?_)
  · rw [hmap_sub ((deleteVert G₁ v₁).subset_vertexSet_of_mem_edgeSet he)]
    obtain ⟨heG, hv₁_not⟩ := mem_deleteVert_edgeSet_iff.mp he
    refine mem_deleteVert_edgeSet_iff.mpr ⟨φ.mapSet_mem_edgeSet heG, fun hv₂_mem ↦ ?_⟩
    rw [φ.mem_mapSet_iff] at hv₂_mem; obtain ⟨hv₂G, hmem⟩ := hv₂_mem
    have h1 : φ.toEquiv.symm ⟨v₂, hv₂G⟩ = ⟨v₁, hv₁⟩ :=
      φ.toEquiv.symm_apply_eq.mpr (Subtype.ext hv₂.symm)
    exact hv₁_not (by simpa [h1] using hmem)
  · rw [hsymm_sub ((deleteVert G₂ v₂).subset_vertexSet_of_mem_edgeSet hf)]
    obtain ⟨hfG, hv₂_not⟩ := mem_deleteVert_edgeSet_iff.mp hf
    refine mem_deleteVert_edgeSet_iff.mpr ⟨φ.symm_mapSet_mem_edgeSet hfG, fun hv₁_mem ↦ ?_⟩
    rw [φ.symm.mem_mapSet_iff] at hv₁_mem; obtain ⟨_, hmem⟩ := hv₁_mem
    exact hv₂_not (by simpa [hv₂] using hmem)

private lemma mem_walkTree_nil {H : Hypergraph V} (lt : V → V → Prop) {u : V} (hu : u ∈ V(H)) :
    [] ∈ V(walkTree H lt u) :=
  mem_walkTree_vertexSet_iff.mpr (isConflictFreeSeq_nil_iff.mpr hu)

private lemma walkTreeEdge_nil_mem {H : Hypergraph V} (lt : V → V → Prop) {u : V} (hu : u ∈ V(H))
    {e : Set V} (he : e ∈ H.incEdges u) : walkTreeEdge u [] e ∈ E(walkTree H lt u) :=
  mem_walkTree_edgeSet_iff.mpr ⟨[], e, isConflictFreeSeq_nil_iff.mpr hu,
    by rw [walkSeqEnd_nil]; exact he, by rw [walkSeqForbidden_nil]; exact disjoint_bot_right, rfl⟩

private lemma walkTree_incEdges_nil_bij {H : Hypergraph V} (lt : V → V → Prop) {u : V}
    (hu : u ∈ V(H)) : ∀ f, f ∈ (walkTree H lt u).incEdges [] ↔
      ∃ e ∈ H.incEdges u, f = walkTreeEdge u [] e := fun f ↦ by
  simp only [mem_incEdges_iff, mem_walkTree_edgeSet_iff]
  constructor
  · rintro ⟨⟨P₀, e, _, he, _, rfl⟩, hmem⟩
    have hP₀ : P₀ = [] := by
      rcases mem_walkTreeEdge_iff.mp hmem with rfl | ⟨_, _, hcons⟩
      · rfl
      · simp at hcons
    subst hP₀; rw [walkSeqEnd_nil] at he; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨[], e, isConflictFreeSeq_nil_iff.mpr hu, by rw [walkSeqEnd_nil]; exact he,
      by rw [walkSeqForbidden_nil]; exact disjoint_bot_right, rfl⟩,
      mem_walkTreeEdge_iff.mpr (Or.inl rfl)⟩

private lemma walkTree_edgeChildren_nil_bij {H : Hypergraph V} (hVfin : V(H).Finite)
    (lt : V → V → Prop) {u : V} (hTfin : V(walkTree H lt u).Finite) {e : Set V}
    (he : e ∈ H.incEdges u) (hf : walkTreeEdge u [] e ∈ E(walkTree H lt u)) :
    ∀ c, c ∈ edgeChildrenFinset hTfin [] (walkTreeEdge u [] e) ↔
      ∃ w ∈ edgeChildrenFinset hVfin u e, c = [(e, w)] := fun c ↦ by
  rw [mem_edgeChildrenFinset_iff_of_mem_edgeSet hf]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_walkTreeEdge_iff,
    mem_edgeChildrenFinset_iff_of_mem_edgeSet he.1, walkSeqEnd_nil]
  constructor
  · rintro ⟨rfl | ⟨w, hw, rfl⟩, hcne⟩
    · exact (hcne rfl).elim
    · exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨Or.inr ⟨w, hw, rfl⟩, by simp⟩

private lemma induce_sdiff_deleteVert_eq {H : Hypergraph V} (S : Set V) (w : V) :
    deleteVert (H.induce (V(H) \ S)) w = H.induce (V(H) \ insert w S) := by
  ext x
  · simp only [deleteVert_vertexSet, induce_vertexSet, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  · simp only [mem_deleteVert_edgeSet_iff, mem_induce_edgeSet_iff, Set.subset_sdiff,
      Set.disjoint_insert_right]; tauto

private lemma order_induce_sdiff_lt {H : Hypergraph V} (hfin : V(H).Finite) {S : Set V}
    {u : V} (huV : u ∈ V(H)) (huS : u ∈ S) : (H.induce (V(H) \ S)).order < H.order := by
  rw [order_def, order_def, induce_vertexSet]
  exact Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hsub ↦ (hsub huV).2.2 huS⟩ hfin

private lemma matchingPoly_walkTree_step_aux {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (ih : ∀ K : Hypergraph V, IsKGraph k K → K.order < H.order → ∀ w ∈ V(K),
      matchingPoly k (deleteVert K w) * matchingPoly k (walkTree K lt w) =
        matchingPoly k K * matchingPoly k (deleteVert (walkTree K lt w) []))
    {u : V} (hu : u ∈ V(H)) {e : Set V} (he : e ∈ H.incEdges u) :
    ∀ (tail pre : List V), (pre ++ tail).Pairwise lt →
      (∀ x ∈ pre ++ tail, x ∈ e \ {u}) → (∀ x ∈ e \ {u}, x ∈ pre ++ tail) →
      matchingPoly k (deleteEdgeVerts H e) *
          (tail.map fun w ↦
            matchingPoly k (walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w)).prod =
        matchingPoly k (H.induce (V(H) \ ({u} ∪ {x | x ∈ pre}))) *
          (tail.map fun w ↦
            matchingPoly k (deleteVert
              (walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w) [])).prod
  | [], pre, _, hmem₁, hmem₂ => by
    have hS : ({u} ∪ {x | x ∈ pre}) = e := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ he.2) fun hx ↦ (hmem₁ x (by simpa using hx)).1,
        fun hx ↦ by_cases (fun hxu : x = u ↦ Or.inl hxu)
          fun hxu ↦ Or.inr (by simpa using hmem₂ x ⟨hx, hxu⟩)⟩
    rw [hS, ← deleteEdgeVerts_def]; simp
  | w :: rest, pre, hpair, hmem₁, hmem₂ => by
    have hpair' : ((pre ++ [w]) ++ rest).Pairwise lt := by simpa [List.append_assoc] using hpair
    have hmem₁' : ∀ x ∈ (pre ++ [w]) ++ rest, x ∈ e \ {u} := by
      simpa [List.append_assoc] using hmem₁
    have hmem₂' : ∀ x ∈ e \ {u}, x ∈ (pre ++ [w]) ++ rest := by
      simpa [List.append_assoc] using hmem₂
    have hrest := matchingPoly_walkTree_step_aux hk hH ih hu he rest (pre ++ [w])
      hpair' hmem₁' hmem₂'
    have hstep_eq : ({u} ∪ {x | x ∈ pre}) = stepForbidden lt u e w := by
      ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        mem_stepForbidden_iff, Set.mem_sdiff, Set.mem_insert_iff]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · have hx_eu := hmem₁ x (List.mem_append_left _ hx)
          have hlt := (List.pairwise_append.mp hpair).2.2 x hx w List.mem_cons_self
          exact Or.inr ⟨⟨hx_eu.1, not_or.mpr ⟨hx_eu.2, fun heq ↦ irrefl_of lt w (heq ▸ hlt)⟩⟩, hlt⟩
      · rintro (rfl | ⟨⟨hxe, hxuw⟩, hlt⟩)
        · exact Or.inl rfl
        · rcases List.mem_append.mp (hmem₂ x ⟨hxe, fun hxu ↦ hxuw (Or.inl hxu)⟩) with
            hxp | hxw_rest
          · exact Or.inr hxp
          · rcases List.mem_cons.mp hxw_rest with rfl | hxr
            · exact (hxuw (Or.inr rfl)).elim
            · have hlt' := (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 x hxr
              exact (asymm_of lt hlt hlt').elim
    have hS_next : ({u} ∪ {x | x ∈ pre ++ [w]}) = insert w (stepForbidden lt u e w) := by
      rw [← hstep_eq]; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_append,
        List.mem_singleton, Set.mem_insert_iff]
      tauto
    let Hw := H.induce (V(H) \ stepForbidden lt u e w)
    have hHw : IsKGraph k Hw := hH.of_isSubhypergraph (H.isSubhypergraph_induce _)
    have hHw_ord : Hw.order < H.order :=
      order_induce_sdiff_lt hH.finite_vertexSet hu (mem_stepForbidden_iff.mpr (Or.inl rfl))
    have hw_eu : w ∈ e \ {u} := hmem₁ w (List.mem_append_right _ List.mem_cons_self)
    have hw_not_forb : w ∉ stepForbidden lt u e w := fun hm ↦ by
      rcases mem_stepForbidden_iff.mp hm with hwu | ⟨⟨_, hnot⟩, _⟩
      exacts [hw_eu.2 hwu, hnot (Or.inr rfl)]
    have hw_mem : w ∈ V(Hw) := by
      have hwH := H.mem_vertexSet_of_mem_edgeSet he.1 hw_eu.1
      rw [induce_vertexSet]; exact ⟨hwH, hwH, hw_not_forb⟩
    have hih_w := ih Hw hHw hHw_ord w hw_mem
    have hnext_eq : H.induce (V(H) \ ({u} ∪ {x | x ∈ pre ++ [w]})) = deleteVert Hw w := by
      rw [hS_next, ← induce_sdiff_deleteVert_eq]
    rw [hnext_eq] at hrest; rw [hstep_eq]
    simp only [List.map_cons, List.prod_cons]
    let P₁ := (rest.map fun z ↦
      matchingPoly k (walkTree (H.induce (V(H) \ stepForbidden lt u e z)) lt z)).prod
    let P₂ := (rest.map fun z ↦
      matchingPoly k (deleteVert
        (walkTree (H.induce (V(H) \ stepForbidden lt u e z)) lt z) [])).prod
    change matchingPoly k (deleteEdgeVerts H e) * (matchingPoly k (walkTree Hw lt w) * P₁) =
      matchingPoly k Hw * (matchingPoly k (deleteVert (walkTree Hw lt w) []) * P₂)
    have hne : matchingPoly k (deleteVert Hw w) ≠ 0 := matchingPoly_ne_zero (by omega) _
    apply mul_left_cancel₀ hne
    calc matchingPoly k (deleteVert Hw w) *
            (matchingPoly k (deleteEdgeVerts H e) * (matchingPoly k (walkTree Hw lt w) * P₁))
        = (matchingPoly k (deleteEdgeVerts H e) * P₁) *
            (matchingPoly k (deleteVert Hw w) * matchingPoly k (walkTree Hw lt w)) := by ring
      _ = (matchingPoly k (deleteVert Hw w) * P₂) *
            (matchingPoly k Hw * matchingPoly k (deleteVert (walkTree Hw lt w) [])) := by
            rw [hrest, hih_w]
      _ = matchingPoly k (deleteVert Hw w) *
            (matchingPoly k Hw * (matchingPoly k (deleteVert (walkTree Hw lt w) []) * P₂)) := by
            ring

/-- Matching polynomial identity for the `k`-walk-tree: for `2 ≤ k`, any `k`-graph `H`, strict
total order `lt` on `V`, and `u ∈ V(H)`,
`μ(H - u, x) * μ(T(H, lt, u), x) = μ(H, x) * μ(T(H, lt, u) - [], x)`. -/
theorem matchingPoly_walkTree_identity {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u : V} (hu : u ∈ V(H)) :
    matchingPoly k (deleteVert H u) * matchingPoly k (walkTree H lt u) =
      matchingPoly k H * matchingPoly k (deleteVert (walkTree H lt u) []) := by
  classical
  suffices ∀ n : ℕ, ∀ H : Hypergraph V, IsKGraph k H → H.order = n → ∀ u ∈ V(H),
      matchingPoly k (deleteVert H u) * matchingPoly k (walkTree H lt u) =
        matchingPoly k H * matchingPoly k (deleteVert (walkTree H lt u) []) from
    this H.order H hH rfl u hu
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH hsz u hu
    let T := walkTree H lt u
    have hT := walkTree_isKTree hk hH (lt := lt) hu
    have huT : [] ∈ V(T) := mem_walkTree_nil lt hu
    have hrecH := matchingPoly_eq_X_mul_deleteVert_sub_sum_incEdges (by omega) hH hu
    have hrecT := matchingPoly_eq_X_mul_deleteVert_sub_sum_incEdges (by omega) hT.isKGraph huT
    have hih_sub : ∀ K : Hypergraph V, IsKGraph k K → K.order < H.order → ∀ w ∈ V(K),
        matchingPoly k (deleteVert K w) * matchingPoly k (walkTree K lt w) =
          matchingPoly k K * matchingPoly k (deleteVert (walkTree K lt w) []) :=
      fun K hK hord w hw ↦ ih K.order (hsz ▸ hord) K hK rfl w hw
    let r : V → V → Prop := fun x y ↦ lt x y ∨ x = y
    have : IsTrans V r := ⟨fun a b c hab hbc ↦ by
      rcases hab with hab | rfl <;> rcases hbc with hbc | rfl
      exacts [Or.inl (trans_of lt hab hbc), Or.inl hab, Or.inl hbc, Or.inr rfl]⟩
    have : Std.Antisymm r := ⟨fun a b hab hba ↦ by
      rcases hab with hab | rfl
      · rcases hba with hba | rfl
        exacts [(asymm_of lt hab hba).elim, rfl]
      · rfl⟩
    have : Std.Total r := ⟨fun a b ↦ by
      rcases trichotomous_of lt a b with h | rfl | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr rfl), Or.inr (Or.inl h)]⟩
    let incH := (H.finite_incEdges hH.finite_vertexSet u).toFinset
    let incT := (T.finite_incEdges hT.isKGraph.finite_vertexSet []).toFinset
    have hincT_eq : incT = incH.image (walkTreeEdge u []) := by
      ext f; simp only [incT, incH, Set.Finite.mem_toFinset, Finset.mem_image]
      exact (walkTree_incEdges_nil_bij lt hu f).trans
        ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
    have hinj_edge : Set.InjOn (walkTreeEdge u []) (incH : Set (Set V)) := by
      intro e₁ he₁ e₂ he₂ heq
      have hne₁ : (e₁ \ {walkSeqEnd u []}).Nonempty := by
        rw [walkSeqEnd_nil]
        exact exists_sdiff_singleton_nonempty hk hH.isUniform
          ((Set.Finite.mem_toFinset _).mp he₁).1 u
      have hne₂ : (e₂ \ {walkSeqEnd u []}).Nonempty := by
        rw [walkSeqEnd_nil]
        exact exists_sdiff_singleton_nonempty hk hH.isUniform
          ((Set.Finite.mem_toFinset _).mp he₂).1 u
      exact (walkTreeEdge_injective_of_nonempty hne₁ hne₂ heq).2
    have hterm : ∀ e ∈ incH,
        matchingPoly k (deleteVert H u) * matchingPoly k (deleteEdgeVerts T (walkTreeEdge u [] e)) =
          matchingPoly k (deleteEdgeVerts H e) * matchingPoly k (deleteVert T []) := by
      intro e he
      have he_inc : e ∈ H.incEdges u := (Set.Finite.mem_toFinset _).mp he
      have hf_inc : walkTreeEdge u [] e ∈ T.incEdges [] :=
        (walkTree_incEdges_nil_bij lt hu _).mpr ⟨e, he_inc, rfl⟩
      have hf_mem : walkTreeEdge u [] e ∈ incT := (Set.Finite.mem_toFinset _).mpr hf_inc
      let chH := edgeChildrenFinset hH.finite_vertexSet u e
      let chT := edgeChildrenFinset hT.isKGraph.finite_vertexSet [] (walkTreeEdge u [] e)
      let L := chH.sort r
      have hL_pair : L.Pairwise lt := by
        have hpw : L.Pairwise r := Finset.pairwise_sort chH r
        have hnd : L.Nodup := Finset.sort_nodup chH r
        generalize L = l at hpw hnd ⊢
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a t ihL =>
          rw [List.pairwise_cons] at hpw ⊢; rw [List.nodup_cons] at hnd
          exact ⟨fun b hb ↦ (hpw.1 b hb).resolve_right (fun heq ↦ hnd.1 (heq ▸ hb)),
            ihL hpw.2 hnd.2⟩
      have hL_mem : ∀ x, x ∈ L ↔ x ∈ e \ {u} := fun x ↦ by
        simp only [L, Finset.mem_sort, chH, mem_edgeChildrenFinset_iff_of_mem_edgeSet he_inc.1]
      have haux := matchingPoly_walkTree_step_aux hk hH hih_sub hu he_inc L [] hL_pair
        (fun x hx ↦ (hL_mem x).mp hx) (fun x hx ↦ (hL_mem x).mpr hx)
      have hS0 : H.induce (V(H) \ ({u} ∪ {x | x ∈ ([] : List V)})) = deleteVert H u := by
        rw [deleteVert_def]; congr 1; ext x; simp
      rw [hS0] at haux
      have hprod_list : ∀ {l : List V} (hnd : l.Nodup) (g : V → Polynomial ℝ),
          (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
        intro l hnd g; induction l with
        | nil => simp
        | cons a t ihl =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
          rw [Finset.prod_insert (by simpa using hnd.1), ihl hnd.2]
      have hL_toFinset : L.toFinset = chH := Finset.sort_toFinset chH r
      have hprod_bij : ∀ (g₁ : V → Polynomial ℝ) (g₂ : List (Set V × V) → Polynomial ℝ),
          (∀ w (hw : w ∈ e \ {u}), g₁ w = g₂ [(e, w)]) →
          (L.map g₁).prod = ∏ c ∈ chT, g₂ c := fun g₁ g₂ hfg ↦ by
        rw [hprod_list (Finset.sort_nodup chH r), hL_toFinset]
        refine Finset.prod_bij (fun w _ ↦ [(e, w)])
          (fun w hw ↦ (walkTree_edgeChildren_nil_bij hH.finite_vertexSet lt
            hT.isKGraph.finite_vertexSet he_inc hf_inc.1 _).mpr ⟨w, hw, rfl⟩)
          (fun _ _ _ _ h ↦ (Prod.mk.inj (List.cons.inj h).1).2)
          (fun c hc ↦ let ⟨w, hw, h⟩ := (walkTree_edgeChildren_nil_bij hH.finite_vertexSet lt
            hT.isKGraph.finite_vertexSet he_inc hf_inc.1 c).mp hc; ⟨w, hw, h.symm⟩)
          fun w hw ↦ hfg w ((mem_edgeChildrenFinset_iff_of_mem_edgeSet he_inc.1).mp hw)
      have hprod1 := hprod_bij _ (fun c ↦ matchingPoly k (childTree T [] (walkTreeEdge u [] e) c))
        fun w hw ↦ Iso.matchingPoly_eq (childTreeWalkTreeIso hk hH (lt := lt) hu he_inc hw)
      have hprod2 := hprod_bij _
        (fun c ↦ matchingPoly k (deleteVert (childTree T [] (walkTreeEdge u [] e) c) c))
        fun w hw ↦ by
          have hnil : [] ∈ V(walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w) := by
            rw [mem_walkTree_vertexSet_iff, isConflictFreeSeq_nil_iff, induce_vertexSet]
            have hwH := H.mem_vertexSet_of_mem_edgeSet he_inc.1 hw.1
            refine ⟨hwH, hwH, fun hm ↦ ?_⟩
            rcases mem_stepForbidden_iff.mp hm with hwu | ⟨⟨_, hnot⟩, _⟩
            exacts [hw.2 hwu, hnot (Or.inr rfl)]
          exact Iso.matchingPoly_eq
            (isoDeleteVertOfIso (childTreeWalkTreeIso hk hH (lt := lt) hu he_inc hw) hnil
              (by rw [childTreeWalkTreeIso_toEquiv_apply]; rfl))
      rw [hprod1, hprod2] at haux
      let A : Polynomial ℝ := ∏ f' ∈ incT.erase (walkTreeEdge u [] e),
        ∏ c' ∈ edgeChildrenFinset hT.isKGraph.finite_vertexSet [] f',
          matchingPoly k (childTree T [] f' c')
      have hT_delV : matchingPoly k (deleteVert T []) =
          A * ∏ c ∈ chT, matchingPoly k (childTree T [] (walkTreeEdge u [] e) c) := by
        rw [hT.matchingPoly_deleteVert_eq_prod_childTree hk huT, ← Finset.prod_erase_mul _ _ hf_mem]
      rw [hT.matchingPoly_deleteEdgeVerts_eq_prod_childTree hk huT hf_inc, hT_delV]
      let Pdel := ∏ c ∈ chT, matchingPoly k (deleteVert (childTree T [] (walkTreeEdge u [] e) c) c)
      let Pch := ∏ c ∈ chT, matchingPoly k (childTree T [] (walkTreeEdge u [] e) c)
      change matchingPoly k (deleteVert H u) * (A * Pdel) =
        matchingPoly k (deleteEdgeVerts H e) * (A * Pch)
      calc matchingPoly k (deleteVert H u) * (A * Pdel)
          = A * (matchingPoly k (deleteVert H u) * Pdel) := by ring
        _ = A * (matchingPoly k (deleteEdgeVerts H e) * Pch) := by rw [← haux]
        _ = matchingPoly k (deleteEdgeVerts H e) * (A * Pch) := by ring
    have hsum_eq : matchingPoly k (deleteVert H u) *
          (∑ f ∈ incT, matchingPoly k (deleteEdgeVerts T f)) =
        (∑ e ∈ incH, matchingPoly k (deleteEdgeVerts H e)) * matchingPoly k (deleteVert T []) := by
      rw [hincT_eq, Finset.sum_image hinj_edge, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl hterm
    rw [hrecT, hrecH, mul_sub, sub_mul, ← mul_assoc, hsum_eq]; ring

private lemma exists_incEdge_of_kGraph_isConnected {k : ℕ} (hk : 1 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hConn : H.IsConnected) (hE : E(H).Nonempty) {u : V} (hu : u ∈ V(H)) :
    (H.incEdges u).Nonempty := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨z, hz⟩ := hH.hasNonemptyEdges hk e he
  by_cases hue : u ∈ e
  · exact ⟨e, he, hue⟩
  · obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp
      (hConn.2 hu (H.mem_vertexSet_of_mem_edgeSet he hz))
    cases w with
    | nil _ => exact (hue hz).elim
    | cons f hf huf _ _ _ => exact ⟨f, hf, huf⟩

private lemma isConnected_induce_componentOf' {G : Hypergraph V} {x : V} (hx : x ∈ V(G)) :
    (G.induce (G.componentOf x)).IsConnected := by
  let C := G.componentOf x
  have hxC : x ∈ V(G.induce C) := ⟨hx, G.mem_componentOf_self hx⟩
  have hreach : ∀ {y : V}, y ∈ V(G.induce C) → (G.induce C).VertReachable x y := by
    intro y hy
    have hrel := (mem_componentOf_iff.mp hy.2).2.2
    clear hy
    induction hrel with
    | refl => exact VertReachable.refl hxC
    | @tail a b _ hadj ih =>
      obtain ⟨f, hf, ha, hb⟩ := hadj
      have haC : G.VertReachable x a := mem_componentOf_iff.mp ih.mem_right.2
      have hfC : f ⊆ C := fun z hz ↦
        mem_componentOf_iff.mpr (haC.trans (VertReachable.of_mem_edgeSet hf ha hz))
      exact ih.trans (VertReachable.of_mem_edgeSet (H := G.induce C) ⟨hf, hfC⟩ ha hb)
  exact ⟨⟨x, hxC⟩, fun u hu v hv ↦ (hreach hu).symm.trans (hreach hv)⟩

private lemma split_component_unionDisjoint {G : Hypergraph V} (x : V) :
    G = unionDisjoint (G.induce (G.componentOf x)) (G.induce (V(G) \ G.componentOf x)) := by
  let C := G.componentOf x
  ext y
  · simp only [unionDisjoint_vertexSet, induce_vertexSet, Set.mem_union, Set.mem_inter_iff,
      Set.mem_sdiff]
    exact ⟨fun hy ↦ (em (y ∈ C)).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, ⟨hy, h⟩⟩),
      fun h ↦ h.elim And.left And.left⟩
  · simp only [unionDisjoint_edgeSet, mem_induce_edgeSet_iff, Set.mem_union, Set.subset_sdiff]
    constructor
    · intro hy
      by_cases hmeet : (y ∩ C).Nonempty
      · obtain ⟨a, ha, haC⟩ := hmeet
        exact Or.inl ⟨hy, fun b hb ↦ mem_componentOf_iff.mpr
          ((mem_componentOf_iff.mp haC).trans (VertReachable.of_mem_edgeSet hy ha hb))⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hmeet
        exact Or.inr ⟨hy, G.subset_vertexSet_of_mem_edgeSet hy,
          Set.disjoint_iff_inter_eq_empty.mpr hmeet⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy

private lemma components_induce_sdiff_subset {G : Hypergraph V} (C : Set V)
    (hC : C ∈ G.components) : (G.induce (V(G) \ C)).components ⊆ G.components := by
  rintro D ⟨y, hy, rfl⟩
  have hy_G : y ∈ V(G) := hy.1
  have hy_notC : y ∉ C := hy.2.2
  refine ⟨y, hy_G, ?_⟩
  ext z; simp only [mem_componentOf_iff]
  constructor
  · intro hyz
    have hyC_eq : ∀ {w : V}, G.VertReachable y w → w ∉ C := fun hyw hwC ↦ by
      have hC_eq : G.componentOf y = C :=
        (G.componentOf_eq_componentOf_iff hy_G).mpr hyw
          |>.trans (G.componentOf_eq_of_mem_components hC hwC)
      exact hy_notC (hC_eq ▸ G.mem_componentOf_self hy_G)
    have hrel := hyz.2.2
    clear hyz
    induction hrel with
    | refl => exact VertReachable.refl hy
    | @tail a b _ hadj ih =>
      obtain ⟨f, hf, ha, hb⟩ := hadj
      have hya : G.VertReachable y a := ih.of_isSubhypergraph (G.isSubhypergraph_induce _)
      have hf_sub : f ⊆ V(G) \ C := Set.subset_sdiff.mpr ⟨G.subset_vertexSet_of_mem_edgeSet hf,
        Set.disjoint_left.mpr fun w hwf hwC ↦
          hyC_eq (hya.trans (VertReachable.of_mem_edgeSet hf ha hwf)) hwC⟩
      exact ih.trans (VertReachable.of_mem_edgeSet (H := G.induce (V(G) \ C)) ⟨hf, hf_sub⟩ ha hb)
  · exact fun h ↦ h.of_isSubhypergraph (G.isSubhypergraph_induce _)

private lemma largestMatchingRoot_lt_of_forall_component_lt {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) : ∀ n : ℕ, ∀ G : Hypergraph V, IsKGraph k G → G.order = n →
      (∀ C ∈ G.components, largestMatchingRoot k (G.induce C) < M) →
      largestMatchingRoot k G < M := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG hsz hcomp
    by_cases hne : V(G).Nonempty
    · obtain ⟨x, hx⟩ := hne
      let C := G.componentOf x
      let G₁ := G.induce C
      let G₂ := G.induce (V(G) \ C)
      have hG_eq := split_component_unionDisjoint (G := G) x
      have hG₁ : IsKGraph k G₁ := hG.of_isSubhypergraph (G.isSubhypergraph_induce _)
      have hG₂ : IsKGraph k G₂ := hG.of_isSubhypergraph (G.isSubhypergraph_induce _)
      have hdisj : Disjoint V(G₁) V(G₂) := by
        rw [Set.disjoint_left]; intro z hz₁ hz₂; exact hz₂.2.2 hz₁.2
      have hmax : largestMatchingRoot k G =
          max (largestMatchingRoot k G₁) (largestMatchingRoot k G₂) := by
        conv_lhs => rw [hG_eq]
        exact largestMatchingRoot_unionDisjoint hk hG₁ hG₂ hdisj
      have h1 : largestMatchingRoot k G₁ < M := hcomp C (G.componentOf_mem_components hx)
      have hord₂ : G₂.order < G.order :=
        order_induce_sdiff_lt hG.finite_vertexSet hx (G.mem_componentOf_self hx)
      have h2 : largestMatchingRoot k G₂ < M := by
        refine ih G₂.order (hsz ▸ hord₂) G₂ hG₂ rfl fun D hD ↦ ?_
        have hDG := components_induce_sdiff_subset C (G.componentOf_mem_components hx) hD
        have hsub_D := (G.induce (V(G) \ C)).subset_vertexSet_of_mem_components hD
          |>.trans Set.inter_subset_right
        have heq_ind : G₂.induce D = G.induce D := by
          ext y
          · simp only [G₂, induce_vertexSet, Set.mem_inter_iff]; tauto
          · simp only [G₂, mem_induce_edgeSet_iff]; exact ⟨fun ⟨⟨h, _⟩, hd⟩ ↦ ⟨h, hd⟩,
              fun ⟨h, hd⟩ ↦ ⟨⟨h, hd.trans hsub_D⟩, hd⟩⟩
        rw [heq_ind]; exact hcomp D hDG
      rw [hmax]; exact max_lt h1 h2
    · rw [largestMatchingRoot_of_order_eq_zero k
        ((Set.ncard_eq_zero hG.finite_vertexSet).mpr (Set.not_nonempty_iff_eq_empty.mp hne))]
      exact hM

private lemma largestMatchingRoot_eq_zero_of_edgeless {k : ℕ} {H : Hypergraph V}
    (hE : E(H) = ∅) : largestMatchingRoot k H = 0 := by
  refine le_antisymm ?_ (largestMatchingRoot_nonneg k H)
  rw [largestMatchingRoot_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨z, hz, rfl⟩
  by_cases h0 : H.order = 0
  · rw [matchingPoly_of_order_eq_zero k h0, map_one] at hz; simp at hz
  · rw [matchingPoly_edgeless k hE, map_pow, aeval_X, pow_eq_zero_iff h0] at hz
    simp [hz]

private lemma exists_incEdge_mem_comp {H : Hypergraph V} (hConn : H.IsConnected) {u : V}
    (hu : u ∈ V(H)) {C : Set V} (hC : C ∈ (deleteVert H u).components) :
    ∃ e ∈ H.incEdges u, (e ∩ C).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hC
  have hxH : x ∈ V(H) := (isSubhypergraph_deleteVert H u).1 hx
  obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp (hConn.2 hxH hu)
  have key : ∀ {a b : V} (q : H.Walk a b), u = b → a ∈ (deleteVert H u).componentOf x →
      ∃ e ∈ H.incEdges u, (e ∩ (deleteVert H u).componentOf x).Nonempty := by
    intro a b q
    induction q with
    | nil _ =>
      rintro rfl huC
      have hu_del := (deleteVert H u).componentOf_subset_vertexSet x huC
      rw [deleteVert_vertexSet] at hu_del; exact (hu_del.2 rfl).elim
    | @cons a b c e he ha hb _ r ih =>
      rintro rfl haC
      by_cases hue : u ∈ e
      · exact ⟨e, ⟨he, hue⟩, ⟨a, ha, haC⟩⟩
      · refine ih rfl ?_
        rw [mem_componentOf_iff] at haC ⊢
        exact haC.trans (VertReachable.of_mem_edgeSet (H := deleteVert H u)
          (mem_deleteVert_edgeSet_iff.mpr ⟨he, hue⟩) ha hb)
  exact key w rfl ((deleteVert H u).mem_componentOf_self hx)

private lemma exists_min_lt_finset {V : Type*} (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (s : Finset V) (hs : s.Nonempty) : ∃ w₀ ∈ s, ∀ y ∈ s, ¬ lt y w₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]; exact irrefl_of lt a⟩
    · obtain ⟨w₁, hw₁, hmin⟩ := ih ht
      rcases trichotomous_of lt a w₁ with hlt | rfl | hgt
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        exacts [irrefl_of lt y, fun hy_lt ↦ hmin y hyt (trans_of lt hy_lt hlt)]
      · refine ⟨a, Finset.mem_insert_of_mem hw₁, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        exacts [irrefl_of lt y, hmin y hyt]
      · refine ⟨w₁, Finset.mem_insert_of_mem hw₁, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        exacts [asymm_of lt hgt, hmin y hyt]

private theorem walkTree_spectral_core {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, ∀ {H : Hypergraph V}, IsKGraph k H → H.IsConnected → H.order = n →
      ∀ {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u : V}, u ∈ V(H) →
        (0 < (matchingPoly k (deleteVert H u)).eval
          (hypergraphSpectralRadius k (walkTree H lt u))) ∧
        (E(H).Nonempty →
          largestMatchingRoot k (deleteVert H u) < hypergraphSpectralRadius k (walkTree H lt u)) ∧
        largestMatchingRoot k H = hypergraphSpectralRadius k (walkTree H lt u) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH hConn hsz lt _ u hu
    let T := walkTree H lt u
    have hT := walkTree_isKTree hk hH (lt := lt) hu
    have huT : [] ∈ V(T) := mem_walkTree_nil lt hu
    by_cases hE : E(H).Nonempty
    · obtain ⟨e₁, he₁⟩ := exists_incEdge_of_kGraph_isConnected (by omega) hH hConn hE hu
      have hET : E(T).Nonempty := ⟨walkTreeEdge u [] e₁, walkTreeEdge_nil_mem lt hu he₁⟩
      have hρ_pos : 0 < hypergraphSpectralRadius k T :=
        hypergraphSpectralRadius_pos_of_edgeSet_nonempty hk hT.isKGraph.finite_vertexSet
          hT.isKGraph.isUniform hET
      have hdel_lt : largestMatchingRoot k (deleteVert H u) < hypergraphSpectralRadius k T := by
        refine largestMatchingRoot_lt_of_forall_component_lt (by omega) hρ_pos _ (deleteVert H u)
          (hH.deleteVert u) rfl fun C hC ↦ ?_
        let K := (deleteVert H u).induce C
        have hK_conn : K.IsConnected := by
          obtain ⟨x, hx, rfl⟩ := hC; exact isConnected_induce_componentOf' hx
        have hK : IsKGraph k K :=
          (hH.deleteVert u).of_isSubhypergraph ((deleteVert H u).isSubhypergraph_induce C)
        by_cases hEK : E(K).Nonempty
        · have hC_sub_H : C ⊆ V(H) \ {u} := by
            obtain ⟨x, hx, rfl⟩ := hC
            exact ((deleteVert H u).componentOf_subset_vertexSet x).trans
              (by rw [deleteVert_vertexSet])
          have hV_K : V(K) = C := by
            rw [induce_vertexSet,
              Set.inter_eq_right.mpr (by rw [deleteVert_vertexSet]; exact hC_sub_H)]
          have hK_ord : K.order < H.order := by
            rw [order_def, order_def, hV_K]
            refine Set.ncard_lt_ncard ⟨hC_sub_H.trans Set.sdiff_subset, fun hsub ↦ ?_⟩
              hH.finite_vertexSet
            exact (hC_sub_H (hsub hu)).2 rfl
          let Bset : Set V := {w ∈ V(K) | ∃ e ∈ H.incEdges u, w ∈ e}
          have hB_ne : Bset.Nonempty := by
            obtain ⟨e, he, w, hwe, hwC⟩ := exists_incEdge_mem_comp hConn hu hC
            exact ⟨w, hV_K ▸ hwC, e, he, hwe⟩
          have hB_fin : Bset.Finite := hK.finite_vertexSet.subset fun _ h ↦ h.1
          obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
            exists_min_lt_finset lt hB_fin.toFinset (hB_fin.toFinset_nonempty.mpr hB_ne)
          obtain ⟨hw₀K, e₀, he₀, hw₀_e₀⟩ := hB_fin.mem_toFinset.mp hw₀_mem
          have hw₀_diff : w₀ ∈ e₀ \ {u} := ⟨hw₀_e₀, (hC_sub_H (hV_K ▸ hw₀K)).2⟩
          have hdisj_forb : Disjoint V(K) (stepForbidden lt u e₀ w₀) := by
            rw [Set.disjoint_left]; intro y hyK hyF
            rcases mem_stepForbidden_iff.mp hyF with rfl | ⟨⟨hye₀, _⟩, hlt⟩
            · exact (hC_sub_H (hV_K ▸ hyK)).2 rfl
            · exact hw₀_min y (hB_fin.mem_toFinset.mpr ⟨hyK, e₀, he₀, hye₀⟩) hlt
          let H' := H.induce (V(H) \ stepForbidden lt u e₀ w₀)
          have hK_sub_H' : K.IsSubhypergraph H' := by
            have hK_sub_H : K.IsSubhypergraph H :=
              ((deleteVert H u).isSubhypergraph_induce C).trans (isSubhypergraph_deleteVert H u)
            refine ⟨Set.subset_inter hK_sub_H.1 (Set.subset_sdiff.mpr ⟨hK_sub_H.1, hdisj_forb⟩),
              fun f hf ↦ ?_⟩
            exact ⟨hK_sub_H.2 hf, Set.subset_sdiff.mpr
              ⟨H.subset_vertexSet_of_mem_edgeSet (hK_sub_H.2 hf),
                hdisj_forb.mono_left (K.subset_vertexSet_of_mem_edgeSet hf)⟩⟩
          have hK_eq := (ih K.order (hsz ▸ hK_ord) hK hK_conn rfl (lt := lt) hw₀K).2.2
          have hmono : hypergraphSpectralRadius k (walkTree K lt w₀) ≤
              hypergraphSpectralRadius k (walkTree H' lt w₀) :=
            hypergraphSpectralRadius_mono hk (walkTree_finite_vertexSet
              (hH.of_isSubhypergraph (H.isSubhypergraph_induce _)).finite_vertexSet lt w₀)
              (walkTree_isSubhypergraph_of_isSubhypergraph lt w₀ hK_sub_H')
          let f₀ := walkTreeEdge u [] e₀
          have hf₀_inc : f₀ ∈ T.incEdges [] :=
            ⟨walkTreeEdge_nil_mem lt hu he₀, mem_walkTreeEdge_iff.mpr (Or.inl rfl)⟩
          have hw₀_Tdiff : [(e₀, w₀)] ∈ f₀ \ {[]} :=
            ⟨mem_walkTreeEdge_iff.mpr (Or.inr ⟨w₀, by rw [walkSeqEnd_nil]; exact hw₀_diff, rfl⟩),
              fun h ↦ by simp at h⟩
          have hiso := childTreeWalkTreeIso hk hH (lt := lt) hu he₀ hw₀_diff
          have hlt_child : hypergraphSpectralRadius k (childTree T [] f₀ [(e₀, w₀)]) <
              hypergraphSpectralRadius k T :=
            hypergraphSpectralRadius_lt_of_isSubhypergraph_ne hk hT.isKGraph.finite_vertexSet
              hT.isKGraph.isUniform hT.isConnected hET (hT.isSubhypergraph_childTree [] f₀ _)
              fun heq ↦ Nat.lt_irrefl _ (heq ▸ hT.childTree_size_lt hk hf₀_inc hw₀_Tdiff)
          rw [hK_eq]
          exact hmono.trans_lt (Iso.hypergraphSpectralRadius_eq k hiso ▸ hlt_child)
        · rw [Set.not_nonempty_iff_eq_empty] at hEK
          rw [largestMatchingRoot_eq_zero_of_edgeless hEK]; exact hρ_pos
      have heval_pos : 0 < (matchingPoly k (deleteVert H u)).eval (hypergraphSpectralRadius k T) :=
        eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega) hdel_lt
      have heval_H : (matchingPoly k H).eval (hypergraphSpectralRadius k T) = 0 := by
        have hid := congrArg (Polynomial.eval (hypergraphSpectralRadius k (walkTree H lt u)))
          (matchingPoly_walkTree_identity hk hH (lt := lt) hu)
        simp only [eval_mul, eval_matchingPoly_at_spectralRadius hk hT, mul_zero] at hid
        exact (mul_eq_zero.mp hid.symm).resolve_right
          (eval_deleteVert_matchingPoly_pos_at_spectralRadius hk hT huT).ne'
      have hρ_le : hypergraphSpectralRadius k T ≤ largestMatchingRoot k H := by
        have := abs_le_largestMatchingRoot_of_eval_eq_zero (by omega) heval_H
        rwa [abs_of_nonneg (hypergraphSpectralRadius_nonneg k T)] at this
      have hle_ρ : largestMatchingRoot k H ≤ hypergraphSpectralRadius k T := by
        by_contra hlt; push Not at hlt
        obtain ⟨z, hz, hznorm⟩ :=
          exists_complex_root_norm_eq_largestMatchingRoot (by omega) hH hConn.1
        have hT_ne : Polynomial.aeval z (matchingPoly k T) ≠ 0 := fun h0 ↦
          not_le_of_gt (hznorm.symm ▸ hlt)
            (norm_le_hypergraphSpectralRadius_of_aeval_matchingPoly_eq_zero hk hT h0)
        have hid := congrArg (Polynomial.aeval z)
          (matchingPoly_walkTree_identity hk hH (lt := lt) hu)
        simp only [map_mul, hz, zero_mul] at hid
        have hle_del := norm_le_largestMatchingRoot_of_aeval_eq_zero (by omega)
          ((mul_eq_zero.mp hid).resolve_right hT_ne)
        linarith
      exact ⟨heval_pos, fun _ ↦ hdel_lt, le_antisymm hle_ρ hρ_le⟩
    · have hE0 : E(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      have hV_sing : V(H) = {u} := Set.ext fun x ↦ by
        simp only [Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hu⟩
        cases (hConn.2 hu hx).2.2 with
        | refl => rfl
        | tail _ hadj => obtain ⟨_, he, _⟩ := hadj; rw [hE0] at he; exact he.elim
      have hdel_bot : deleteVert H u = ⊥ := by
        ext x
        · simp [deleteVert_vertexSet, hV_sing]
        · simp [mem_deleteVert_edgeSet_iff, hE0]
      have hET0 : E(T) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ by
        rcases mem_walkTree_edgeSet_iff.mp hf with ⟨_, _, _, he, _, _⟩
        have he1 := he.1; rw [hE0] at he1; exact he1
      refine ⟨?_, fun hne ↦ (hE hne).elim,
        (largestMatchingRoot_eq_zero_of_edgeless hE0).trans
          (hypergraphSpectralRadius_eq_zero_of_edgeSet_empty k hET0).symm⟩
      rw [hdel_bot, matchingPoly_bot, eval_one]; exact zero_lt_one

/-- For `2 ≤ k`, any finite connected `k`-graph `H`, strict total order `lt` on `V`, and
`u ∈ V(H)`, `matchingPoly k (deleteVert H u)` is strictly positive at
`hypergraphSpectralRadius k (walkTree H lt u)`. -/
theorem eval_deleteVert_matchingPoly_pos_at_walkTree_spectralRadius {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {u : V} (hu : u ∈ V(H)) :
    0 < (matchingPoly k (deleteVert H u)).eval (hypergraphSpectralRadius k (walkTree H lt u)) :=
  (walkTree_spectral_core hk H.order hH hConn rfl hu).1

/-- For `2 ≤ k`, any finite connected `k`-graph `H` with `E(H).Nonempty`, strict total order `lt`
on `V`, and `u ∈ V(H)`, `largestMatchingRoot k (deleteVert H u) < hypergraphSpectralRadius k
(walkTree H lt u)`. -/
theorem largestMatchingRoot_deleteVert_lt_spectralRadius_walkTree {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) (hE : E(H).Nonempty)
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] {u : V} (hu : u ∈ V(H)) :
    largestMatchingRoot k (deleteVert H u) < hypergraphSpectralRadius k (walkTree H lt u) :=
  (walkTree_spectral_core hk H.order hH hConn rfl hu).2.1 hE

/-- For `2 ≤ k`, any finite connected `k`-graph `H`, strict total order `lt` on `V`, and
`u ∈ V(H)`, `largestMatchingRoot k H = hypergraphSpectralRadius k (walkTree H lt u)`. -/
theorem IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {u : V} (hu : u ∈ V(H)) :
    largestMatchingRoot k H = hypergraphSpectralRadius k (walkTree H lt u) :=
  (walkTree_spectral_core hk H.order hH hConn rfl hu).2.2

/-- `largestMatchingRoot k H` is a root of `matchingPoly k H` for every finite connected
`k`-graph `H` (`2 ≤ k`). -/
theorem IsConnected.eval_matchingPoly_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) :
    (matchingPoly k H).eval (largestMatchingRoot k H) = 0 := by
  obtain ⟨u, hu⟩ := hConn.1
  have : IsStrictTotalOrder V WellOrderingRel := inferInstance
  have hT := walkTree_isKTree hk hH (lt := WellOrderingRel) hu
  have heq := IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH hConn
    (lt := WellOrderingRel) hu
  rw [heq]
  have hid := congrArg (Polynomial.eval (hypergraphSpectralRadius k (walkTree H WellOrderingRel u)))
    (matchingPoly_walkTree_identity hk hH (lt := WellOrderingRel) hu)
  simp only [eval_mul, eval_matchingPoly_at_spectralRadius hk hT, mul_zero] at hid
  exact (mul_eq_zero.mp hid.symm).resolve_right
    (eval_deleteVert_matchingPoly_pos_at_spectralRadius hk hT (mem_walkTree_nil _ hu)).ne'

/-- For every finite connected `k`-graph `H` (`2 ≤ k`) and every `v ∈ V(H)`,
`matchingPoly k (deleteVert H v)` is strictly positive at `largestMatchingRoot k H`. -/
theorem IsConnected.eval_deleteVert_matchingPoly_pos {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) {v : V} (hv : v ∈ V(H)) :
    0 < (matchingPoly k (deleteVert H v)).eval (largestMatchingRoot k H) := by
  have : IsStrictTotalOrder V WellOrderingRel := inferInstance
  rw [IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH hConn
    (lt := WellOrderingRel) hv]
  exact eval_deleteVert_matchingPoly_pos_at_walkTree_spectralRadius hk hH hConn hv

/-- For every finite connected `k`-graph `H` (`2 ≤ k`), the derivative of `matchingPoly k H` is
strictly positive at `largestMatchingRoot k H`. -/
theorem IsConnected.eval_derivative_matchingPoly_pos {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) :
    0 < (Polynomial.derivative (matchingPoly k H)).eval (largestMatchingRoot k H) := by
  rw [derivative_matchingPoly_eq_sum_deleteVert (by omega) hH]
  change 0 < (Polynomial.evalRingHom (largestMatchingRoot k H)) _
  rw [map_sum]
  obtain ⟨u, hu⟩ := hConn.1
  exact Finset.sum_pos
    (fun _ hv ↦ IsConnected.eval_deleteVert_matchingPoly_pos hk hH hConn
      ((Set.Finite.mem_toFinset _).mp hv))
    ⟨u, (Set.Finite.mem_toFinset _).mpr hu⟩

/-- Simplicity of the largest matching root: for every finite connected `k`-graph `H` (`2 ≤ k`),
`largestMatchingRoot k H` is a simple root of `matchingPoly k H`. -/
theorem IsConnected.rootMultiplicity_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) :
    (matchingPoly k H).rootMultiplicity (largestMatchingRoot k H) = 1 := by
  let p := matchingPoly k H; let r := largestMatchingRoot k H
  have hpos : 1 ≤ p.rootMultiplicity r := (Polynomial.rootMultiplicity_pos
    (matchingPoly_ne_zero (by omega) H)).mpr
    (IsConnected.eval_matchingPoly_largestMatchingRoot hk hH hConn)
  have hnot : ¬ 2 ≤ p.rootMultiplicity r := fun hle ↦ by
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow _ hle) (Polynomial.pow_rootMultiplicity_dvd p r)
    have hderiv : (Polynomial.derivative p).eval r = 0 := by
      rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]; simp [pow_two]
    linarith [IsConnected.eval_derivative_matchingPoly_pos hk hH hConn]
  change p.rootMultiplicity r = 1; omega

end WalkTreeSpectralTheorem

/-! ### Section 3: Lemma 3.3 (Subhypergraph monotonicity of `largestMatchingRoot`) -/

section SubhypergraphLargestMatchingRoot

variable {V : Type*}

private lemma exists_boundary_edge_of_isSubhypergraph_ne {k : ℕ} (hk : 2 ≤ k)
    {K H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected)
    (hK_ne : V(K).Nonempty) (hsub : K.IsSubhypergraph H) (hne : K ≠ H) :
    ∃ u ∈ V(K), ∃ e ∈ E(H) \ E(K), u ∈ e := by
  by_cases hVeq : V(K) = V(H)
  · obtain ⟨e, heH, heK⟩ := Set.exists_of_ssubset
      (ssubset_iff_subset_ne.mpr ⟨hsub.2, fun hE ↦ hne (Hypergraph.ext hVeq hE)⟩)
    obtain ⟨u, hue⟩ := hH.hasNonemptyEdges (by omega) e heH
    exact ⟨u, hVeq ▸ H.mem_vertexSet_of_mem_edgeSet heH hue, e, ⟨heH, heK⟩, hue⟩
  · obtain ⟨b, hbH, hbK⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub.1, hVeq⟩)
    obtain ⟨a, haK⟩ := hK_ne
    obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp (hConn.2 (hsub.1 haK) hbH)
    have key : ∀ {x y : V} (q : H.Walk x y), x ∈ V(K) → y ∉ V(K) →
        ∃ u ∈ V(K), ∃ e ∈ E(H) \ E(K), u ∈ e := fun q ↦ by
      induction q with
      | nil _ => exact fun hK hnotK ↦ (hnotK hK).elim
      | @cons x y _ e he hx hy _ _ ih =>
        intro hxK hznotK
        by_cases hyK : y ∈ V(K)
        · exact ih hyK hznotK
        · exact ⟨x, hxK, e, ⟨he, fun heK ↦ hyK (K.mem_vertexSet_of_mem_edgeSet heK hy)⟩, hx⟩
    exact key w haK hbK

/-- Strict subhypergraph monotonicity: if `2 ≤ k`, `H` is a finite connected `k`-graph with
`E(H).Nonempty`, and `G` is a proper subhypergraph of `H`, then
`largestMatchingRoot k G < largestMatchingRoot k H`. -/
theorem IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph {k : ℕ} (hk : 2 ≤ k)
    {G H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) (hE : E(H).Nonempty)
    (hsub : G.IsSubhypergraph H) (hne : G ≠ H) :
    largestMatchingRoot k G < largestMatchingRoot k H := by
  have : IsStrictTotalOrder V WellOrderingRel := inferInstance
  obtain ⟨u₀, hu₀⟩ := hConn.1
  have hLamH_pos : 0 < largestMatchingRoot k H := by
    rw [IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH hConn
      (lt := WellOrderingRel) hu₀]
    obtain ⟨e₀, he₀⟩ := exists_incEdge_of_kGraph_isConnected (by omega) hH hConn hE hu₀
    have hT := walkTree_isKTree hk hH (lt := WellOrderingRel) hu₀
    exact hypergraphSpectralRadius_pos_of_edgeSet_nonempty hk hT.isKGraph.finite_vertexSet
      hT.isKGraph.isUniform ⟨walkTreeEdge u₀ [] e₀, walkTreeEdge_nil_mem WellOrderingRel hu₀ he₀⟩
  refine largestMatchingRoot_lt_of_forall_component_lt (by omega) hLamH_pos _ G
    (hH.of_isSubhypergraph hsub) rfl fun C hC ↦ ?_
  let K := G.induce C
  have hK_sub_G : K.IsSubhypergraph G := G.isSubhypergraph_induce C
  have hK_sub_H : K.IsSubhypergraph H := hK_sub_G.trans hsub
  have hK : IsKGraph k K := hH.of_isSubhypergraph hK_sub_H
  have hK_conn : K.IsConnected := by
    obtain ⟨x, hx, rfl⟩ := hC; exact isConnected_induce_componentOf' hx
  have hK_ne : K ≠ H := fun heq ↦ hne (Hypergraph.ext
    (Set.Subset.antisymm hsub.1 (heq ▸ hK_sub_G.1))
    (Set.Subset.antisymm hsub.2 (heq ▸ hK_sub_G.2)))
  obtain ⟨u, huK, e, he_diff, hue⟩ :=
    exists_boundary_edge_of_isSubhypergraph_ne hk hH hConn hK_conn.1 hK_sub_H hK_ne
  rw [IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hK hK_conn
      (lt := WellOrderingRel) huK,
    IsConnected.largestMatchingRoot_eq_walkTree_spectralRadius hk hH hConn
      (lt := WellOrderingRel) (hK_sub_H.1 huK)]
  have hTH := walkTree_isKTree hk hH (lt := WellOrderingRel) (hK_sub_H.1 huK)
  have hET : E(walkTree H WellOrderingRel u).Nonempty :=
    ⟨walkTreeEdge u [] e, walkTreeEdge_nil_mem WellOrderingRel (hK_sub_H.1 huK) ⟨he_diff.1, hue⟩⟩
  exact hypergraphSpectralRadius_lt_of_isSubhypergraph_ne hk hTH.isKGraph.finite_vertexSet
    hTH.isKGraph.isUniform hTH.isConnected hET
    (walkTree_isSubhypergraph_of_isSubhypergraph WellOrderingRel u hK_sub_H)
    (walkTree_ne_of_exists_incEdge_notMem hk hH.isUniform hK_sub_H WellOrderingRel
      ⟨e, he_diff, hue⟩)

/-- Non-strict subhypergraph monotonicity: if `2 ≤ k`, `H` is a finite connected `k`-graph, and `G`
is a subhypergraph of `H`, then `largestMatchingRoot k G ≤ largestMatchingRoot k H`. -/
theorem IsConnected.largestMatchingRoot_le_of_isSubhypergraph {k : ℕ} (hk : 2 ≤ k)
    {G H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected)
    (hsub : G.IsSubhypergraph H) : largestMatchingRoot k G ≤ largestMatchingRoot k H := by
  by_cases heq : G = H
  · subst heq; exact le_rfl
  · by_cases hE : E(H).Nonempty
    · exact (IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph
        hk hH hConn hE hsub heq).le
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      have hEG : E(G) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        have := hsub.2 he; rw [hE] at this; exact this
      rw [largestMatchingRoot_eq_zero_of_edgeless hEG,
        largestMatchingRoot_eq_zero_of_edgeless hE]

/-- Equality characterization for subhypergraphs: if `2 ≤ k`, `H` is a finite connected `k`-graph,
`G` is a subhypergraph of `H`, and `V(G).Nonempty ∨ E(H).Nonempty`, then
`largestMatchingRoot k G = largestMatchingRoot k H ↔ G = H`. -/
theorem IsConnected.largestMatchingRoot_eq_iff_of_isSubhypergraph {k : ℕ} (hk : 2 ≤ k)
    {G H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected)
    (hne : V(G).Nonempty ∨ E(H).Nonempty) (hsub : G.IsSubhypergraph H) :
    largestMatchingRoot k G = largestMatchingRoot k H ↔ G = H := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩
  by_cases hE : E(H).Nonempty
  · by_contra hne_GH
    exact (IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph
      hk hH hConn hE hsub hne_GH).ne heq
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    obtain ⟨u, huG⟩ := hne.resolve_right (by simp [hE])
    have hV_sing : V(H) = {u} := Set.ext fun x ↦ by
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hsub.1 huG⟩
      have hrel := (hConn.2 (hsub.1 huG) hx).2.2
      cases hrel with
      | refl => rfl
      | tail _ hadj => obtain ⟨_, he, _⟩ := hadj; rw [hE] at he; exact he.elim
    have hVG_eq : V(G) = V(H) := Set.Subset.antisymm hsub.1 fun x hx ↦ by
      rw [hV_sing, Set.mem_singleton_iff] at hx; exact hx ▸ huG
    have hEG_eq : E(G) = E(H) := Set.Subset.antisymm hsub.2 (hE ▸ Set.empty_subset _)
    exact Hypergraph.ext hVG_eq hEG_eq

/-- Refutation of the unguarded equality characterization in Lemma 3.3 when `V(G) = ∅` and
`E(H) = ∅`: for `H = trivialOn {()}` (a connected `k`-graph on one vertex with no edges) and
`G = ⊥`, we have `G.IsSubhypergraph H` and `λ(G) = 0 = λ(H)`, yet `G ≠ H`. -/
theorem not_literal_lemma_3_3_unguarded :
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ (G H : Hypergraph Unit),
        IsKGraph k H → H.IsConnected → G.IsSubhypergraph H →
        (largestMatchingRoot k G = largestMatchingRoot k H ↔ G = H)) := by
  intro hall
  let H : Hypergraph Unit := trivialOn ({()} : Set Unit)
  have hH : IsKGraph 2 H := isKGraph_trivialOn 2 (Set.finite_singleton ())
  have hConn : H.IsConnected := by
    rw [isConnected_iff_exists_walk]
    exact ⟨⟨(), rfl⟩, fun u hu v _ ↦ by
      have hu' : u = () := hu
      have hv' : v = () := ‹_›
      subst hu' hv'; exact ⟨Walk.nil hu⟩⟩
  have hsub : (⊥ : Hypergraph Unit).IsSubhypergraph H := ⟨Set.empty_subset _, Set.empty_subset _⟩
  have hlamG : largestMatchingRoot 2 (⊥ : Hypergraph Unit) = 0 := largestMatchingRoot_bot 2
  have hlamH : largestMatchingRoot 2 H = 0 := by
    have hpoly : matchingPoly 2 H = (Polynomial.X : Polynomial ℝ) := by
      rw [matchingPoly_edgeless 2 (trivialOn_edgeSet _), order_def, trivialOn_vertexSet,
        Set.ncard_singleton, pow_one]
    rw [largestMatchingRoot_def, hpoly]
    have hset : {t : ℝ | ∃ z : ℂ, Polynomial.aeval z (Polynomial.X : Polynomial ℝ) = 0 ∧ ‖z‖ = t} =
        {0} := by
      ext t; simp [eq_comm]
    rw [hset, csSup_singleton]
  have heq := (hall 2 le_rfl ⊥ H hH hConn hsub).mp (hlamG.trans hlamH.symm)
  have hmem : () ∈ V((⊥ : Hypergraph Unit)) := heq ▸ (Set.mem_singleton () : () ∈ V(H))
  exact hmem

end SubhypergraphLargestMatchingRoot


end Papers.arxiv_2605_14882
