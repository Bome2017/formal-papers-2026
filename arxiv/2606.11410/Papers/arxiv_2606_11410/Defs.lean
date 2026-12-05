module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Unbalanced Trees, Greedy Embeddings, Burr's Lower Bound, and Extremal Tree Families

Foundational definitions, greedy embedding helpers, Ramsey baselines, and extremal tree families
for Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- **Unbalanced trees & supremum**: `IsUnbalancedTree` (`_def`, `_iff`, `iso_isUnbalancedTree_iff`,
  `isTree`, `card_eq`, `fintypeCard_eq`, `pos_right`, `eq_zero_one_or_one_le`,
  `bipartite_eq_or_swap`, `eq_or_swap`, `eq_of_lt`), `unbalancedTreeRamseySup` (`_def`,
  `_bddAbove`, `_le`, `edgeRamseyNumber₂_le_unbalancedTreeRamseySup`,
  `unbalancedTreeRamseySup_eq_sSup_fintype`), `iso_edgeRamseyNumber₂_eq`.
- **Peeling & embeddings**: `exists_induce_minDegree_ge_of_card_lt_edgeFinset`,
  `exists_copy_of_le_minDegree_of_isAcyclic`, `exists_copy_of_le_minDegree_of_isTree`,
  `exists_copy_into_bipartite`.
- **Baselines**: `edgeRamseyNumber₂_le_four_mul_card`, `unbalancedTree_upper_O`,
  `burr_lower_bound`.
- **Tree families**: `leafAttachedStar`, `derangedStar`, `doubleStarPathTree` with tree, degree,
  bipartition, `IsUnbalancedTree`, and `maxDegree` theorems.

## Source correspondence

- Section 1 (`lines 64–75`): `IsUnbalancedTree`, `unbalancedTreeRamseySup`,
  `burr_lower_bound`.
- Section 2.1 (`\label{dfn:deranged-stars}`, `lines 130–141`):
  `leafAttachedStar`, `derangedStar`, `doubleStarPathTree`.
- Section 3 (`Footnote 1`, `line 237`): `unbalancedTree_upper_O` and greedy embedding lemmas.

## Formalization Notes

In `RamseyUnbalancedTrees.tex`:
- On `line 75`, `\min(2t_2 - 1, 2t_1 + t_2 - 1)` is a prose typo for `\max`.
- On `line 140`, `Δ(T(ℓ, m, k, s)) = max(ℓ + 1, s + 1, k + 1, 2)` requires `1 ≤ m` (or `k ≤ 1`);
  for `m = 0 ∨ k = 0`, the true maximum degree is `max (max (ℓ + 1) (s + 1)) 2`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Unbalanced Trees and Unique Bipartitions -/

section UnbalancedTree

variable {W W' : Type*} {T : SimpleGraph W} {T' : SimpleGraph W'}

/-- A `(t₁, t₂)`-tree: a tree admitting a covering disjoint bipartition of sizes `t₁ ≤ t₂`. -/
def IsUnbalancedTree (T : SimpleGraph W) (t₁ t₂ : ℕ) : Prop :=
  T.IsTree ∧ ∃ I₁ I₂ : Set W, T.IsBipartiteWith I₁ I₂ ∧ I₁ ∪ I₂ = Set.univ ∧
    Disjoint I₁ I₂ ∧ I₁.ncard = t₁ ∧ I₂.ncard = t₂ ∧ t₁ ≤ t₂

/-- Definitional expansion of `IsUnbalancedTree`. -/
theorem isUnbalancedTree_def (T : SimpleGraph W) (t₁ t₂ : ℕ) :
    IsUnbalancedTree T t₁ t₂ = (T.IsTree ∧ ∃ I₁ I₂ : Set W, T.IsBipartiteWith I₁ I₂ ∧
      I₁ ∪ I₂ = Set.univ ∧ Disjoint I₁ I₂ ∧ I₁.ncard = t₁ ∧ I₂.ncard = t₂ ∧ t₁ ≤ t₂) := rfl

/-- Logical characterization of `IsUnbalancedTree`. -/
@[simp, grind =] theorem isUnbalancedTree_iff {t₁ t₂ : ℕ} :
    IsUnbalancedTree T t₁ t₂ ↔ T.IsTree ∧ ∃ I₁ I₂ : Set W, T.IsBipartiteWith I₁ I₂ ∧
      I₁ ∪ I₂ = Set.univ ∧ Disjoint I₁ I₂ ∧ I₁.ncard = t₁ ∧ I₂.ncard = t₂ ∧ t₁ ≤ t₂ := Iff.rfl

private lemma IsUnbalancedTree.mono_iso (e : T ≃g T') {t₁ t₂ : ℕ}
    (h : IsUnbalancedTree T t₁ t₂) : IsUnbalancedTree T' t₁ t₂ := by
  rcases h with ⟨ht, I₁, I₂, hbip, hcov, hdisj, hc₁, hc₂, hle⟩
  refine ⟨e.isTree_iff.mp ht, e '' I₁, e '' I₂, ⟨(Set.disjoint_image_iff e.injective).mpr hdisj,
    fun {u v} huv ↦ ?_⟩, by rw [← Set.image_union, hcov, Set.image_univ_of_surjective
      e.surjective], (Set.disjoint_image_iff e.injective).mpr hdisj,
    by rw [Set.ncard_image_of_injective _ e.injective, hc₁],
    by rw [Set.ncard_image_of_injective _ e.injective, hc₂], hle⟩
  rcases hbip.mem_of_adj ((e.symm.map_rel_iff).mpr huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · exact Or.inr ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩

/-- Graph isomorphisms preserve `IsUnbalancedTree`. -/
theorem iso_isUnbalancedTree_iff (e : T ≃g T') {t₁ t₂ : ℕ} :
    IsUnbalancedTree T t₁ t₂ ↔ IsUnbalancedTree T' t₁ t₂ :=
  ⟨IsUnbalancedTree.mono_iso e, IsUnbalancedTree.mono_iso e.symm⟩

/-- Underlying tree property extracted from `IsUnbalancedTree`. -/
theorem IsUnbalancedTree.isTree {t₁ t₂ : ℕ} (h : IsUnbalancedTree T t₁ t₂) : T.IsTree := h.1

/-- A finite `(t₁, t₂)`-tree has `Nat.card W = t₁ + t₂`. -/
theorem IsUnbalancedTree.card_eq [Finite W] {t₁ t₂ : ℕ} (h : IsUnbalancedTree T t₁ t₂) :
    Nat.card W = t₁ + t₂ := by
  rcases h with ⟨_, I₁, I₂, _, hcov, hdisj, hc₁, hc₂, _⟩
  rw [← Set.ncard_univ, ← hcov, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hc₁, hc₂]

/-- A finite `(t₁, t₂)`-tree has `Fintype.card W = t₁ + t₂`. -/
theorem IsUnbalancedTree.fintypeCard_eq [Fintype W] {t₁ t₂ : ℕ} (h : IsUnbalancedTree T t₁ t₂) :
    Fintype.card W = t₁ + t₂ := by rw [← Nat.card_eq_fintype_card, h.card_eq]

/-- In any finite `(t₁, t₂)`-tree, the larger bipartition class has size at least `1`. -/
theorem IsUnbalancedTree.pos_right [Finite W] {t₁ t₂ : ℕ} (h : IsUnbalancedTree T t₁ t₂) :
    1 ≤ t₂ := by
  have : Nonempty W := h.isTree.connected.nonempty; have hpos : 0 < Nat.card W := Nat.card_pos
  have hcard := h.card_eq; have hle := h.2.choose_spec.choose_spec.2.2.2.2.2; omega

/-- Every finite `(t₁, t₂)`-tree is either the singleton tree `(0, 1)` or has `1 ≤ t₁ ≤ t₂`. -/
theorem IsUnbalancedTree.eq_zero_one_or_one_le [Finite W] {t₁ t₂ : ℕ}
    (h : IsUnbalancedTree T t₁ t₂) : (t₁ = 0 ∧ t₂ = 1) ∨ (1 ≤ t₁ ∧ t₁ ≤ t₂) := by
  have hcard := h.card_eq; rcases h with ⟨ht, I₁, I₂, hbip, _, _, hc₁, _, hle⟩
  by_cases h0 : t₁ = 0
  · left; have hI₁ : I₁ = ∅ := (Set.ncard_eq_zero (Set.toFinite I₁)).mp (hc₁.trans h0)
    have hbot : T = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ by
      have hadj := hbip.mem_of_adj huv; rw [hI₁] at hadj; simp at hadj
    have hsub : Subsingleton W := ⟨fun u v ↦ by
      obtain ⟨p⟩ := ht.connected u v
      cases p with | nil => rfl | cons hadj _ => rw [hbot] at hadj; exact False.elim hadj⟩
    have : Unique W := ⟨⟨ht.connected.nonempty.some⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have hcard1 : Nat.card W = 1 := Nat.card_unique; omega
  · exact Or.inr ⟨Nat.pos_of_ne_zero h0, hle⟩

private lemma eq_compl_of_union_eq_univ_disjoint {A₁ A₂ : Set W}
    (hcov : A₁ ∪ A₂ = Set.univ) (hdisj : Disjoint A₁ A₂) : A₂ = A₁ᶜ :=
  Set.ext fun v ↦ ⟨fun hv hv₁ ↦ Set.disjoint_left.mp hdisj hv₁ hv,
    fun hv ↦ (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv⟩

/-- Any two covering bipartitions of a tree agree up to swapping their two parts. -/
theorem bipartite_eq_or_swap (hT : T.IsTree) {I₁ I₂ J₁ J₂ : Set W}
    (hI : T.IsBipartiteWith I₁ I₂) (hIcov : I₁ ∪ I₂ = Set.univ)
    (hJ : T.IsBipartiteWith J₁ J₂) (hJcov : J₁ ∪ J₂ = Set.univ) :
    (I₁ = J₁ ∧ I₂ = J₂) ∨ (I₁ = J₂ ∧ I₂ = J₁) := by
  classical
  have hI₂ := eq_compl_of_union_eq_univ_disjoint hIcov hI.disjoint
  have hJ₂ := eq_compl_of_union_eq_univ_disjoint hJcov hJ.disjoint
  obtain ⟨w₀⟩ := hT.connected.nonempty
  have hadj : ∀ {u v : W}, T.Adj u v → ((u ∈ I₁ ↔ u ∈ J₁) ↔ (v ∈ I₁ ↔ v ∈ J₁)) := by
    intro u v huv
    rcases hI.mem_of_adj huv with ⟨huI, hvI⟩ | ⟨huI, hvI⟩ <;>
      rcases hJ.mem_of_adj huv with ⟨huJ, hvJ⟩ | ⟨huJ, hvJ⟩
    · have hvI' := Set.disjoint_right.mp hI.disjoint hvI
      have hvJ' := Set.disjoint_right.mp hJ.disjoint hvJ
      simp [huI, hvI', huJ, hvJ']
    · have hvI' := Set.disjoint_right.mp hI.disjoint hvI
      have huJ' := Set.disjoint_right.mp hJ.disjoint huJ
      simp [huI, hvI', huJ', hvJ]
    · have huI' := Set.disjoint_right.mp hI.disjoint huI
      have hvJ' := Set.disjoint_right.mp hJ.disjoint hvJ
      simp [huI', hvI, huJ, hvJ']
    · have huI' := Set.disjoint_right.mp hI.disjoint huI
      have huJ' := Set.disjoint_right.mp hJ.disjoint huJ
      simp [huI', hvI, huJ', hvJ]
  have hwalk : ∀ u : W, (u ∈ I₁ ↔ u ∈ J₁) ↔ (w₀ ∈ I₁ ↔ w₀ ∈ J₁) := fun u ↦ by
    obtain ⟨p⟩ := hT.connected u w₀
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hadj h).trans ih
  by_cases h0 : w₀ ∈ I₁ ↔ w₀ ∈ J₁
  · have heq : I₁ = J₁ := Set.ext fun u ↦ (hwalk u).mpr h0
    exact Or.inl ⟨heq, by rw [hI₂, hJ₂, heq]⟩
  · have hnot : ∀ u : W, ¬ (u ∈ I₁ ↔ u ∈ J₁) := fun u h ↦ h0 ((hwalk u).mp h)
    have heq : I₁ = J₁ᶜ := Set.ext fun u ↦
      ⟨fun huI huJ ↦ hnot u ⟨fun _ ↦ huJ, fun _ ↦ huI⟩, fun huJ ↦ by
        by_contra huI
        exact hnot u ⟨fun h ↦ False.elim (huI h), fun h ↦ False.elim (huJ h)⟩⟩
    exact Or.inr ⟨heq.trans hJ₂.symm, by rw [hI₂, heq, compl_compl]⟩

/-- Any two covering bipartitions of a `(t₁, t₂)`-tree agree up to swapping their parts. -/
theorem IsUnbalancedTree.eq_or_swap {t₁ t₂ : ℕ} (h : IsUnbalancedTree T t₁ t₂)
    {I₁ I₂ J₁ J₂ : Set W} (hI : T.IsBipartiteWith I₁ I₂) (hIcov : I₁ ∪ I₂ = Set.univ)
    (hJ : T.IsBipartiteWith J₁ J₂) (hJcov : J₁ ∪ J₂ = Set.univ) :
    (I₁ = J₁ ∧ I₂ = J₂) ∨ (I₁ = J₂ ∧ I₂ = J₁) :=
  bipartite_eq_or_swap h.isTree hI hIcov hJ hJcov

/-- When `t₁ < t₂`, the two parts of a finite `(t₁, t₂)`-tree are uniquely determined in order. -/
theorem IsUnbalancedTree.eq_of_lt {t₁ t₂ : ℕ} (hT : T.IsTree) (hlt : t₁ < t₂)
    {I₁ I₂ J₁ J₂ : Set W} (hI : T.IsBipartiteWith I₁ I₂) (hIcov : I₁ ∪ I₂ = Set.univ)
    (hIc₁ : I₁.ncard = t₁) (hIc₂ : I₂.ncard = t₂) (hJ : T.IsBipartiteWith J₁ J₂)
    (hJcov : J₁ ∪ J₂ = Set.univ) (hJc₁ : J₁.ncard = t₁) (hJc₂ : J₂.ncard = t₂) :
    I₁ = J₁ ∧ I₂ = J₂ := by
  rcases bipartite_eq_or_swap hT hI hIcov hJ hJcov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

end UnbalancedTree

/-! ### 2. Greedy Tree Embedding and Min-Degree Peeling Helpers -/

section GreedyEmbedding

private lemma card_edgeFinset_induce_le_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    #(G.induce (S : Set V)).edgeFinset ≤
      #(G.induce ((S.erase v : Finset V) : Set V)).edgeFinset +
        (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  classical
  let H := G.induce (S : Set V); let H' := G.induce ((S.erase v : Finset V) : Set V)
  let incl : H' →g H := ⟨fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun h ↦ h⟩
  let mapped := H'.edgeFinset.image (Sym2.map incl)
  have hsub : H.edgeFinset ⊆ mapped ∪ H.incidenceFinset ⟨v, hv⟩ := fun e he ↦ by
    by_cases hve : (⟨v, hv⟩ : (S : Set V)) ∈ e
    · exact Finset.mem_union_right mapped (H.mem_incidenceFinset.mpr ⟨H.mem_edgeFinset.mp he, hve⟩)
    · induction e using Sym2.inductionOn with | hf x y =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(⟨x.1, Finset.mem_erase.mpr
        ⟨fun h ↦ hve (Sym2.mem_iff.mpr (Or.inl (Subtype.ext h.symm))), x.2⟩⟩, ⟨y.1,
        Finset.mem_erase.mpr ⟨fun h ↦ hve (Sym2.mem_iff.mpr (Or.inr (Subtype.ext h.symm))),
        y.2⟩⟩), H'.mem_edgeFinset.mpr (H.mem_edgeFinset.mp he), by simp [incl]⟩)
  calc #H.edgeFinset ≤ #(mapped ∪ H.incidenceFinset ⟨v, hv⟩) := Finset.card_le_card hsub
    _ ≤ #mapped + #(H.incidenceFinset ⟨v, hv⟩) := Finset.card_union_le _ _
    _ ≤ #H'.edgeFinset + H.degree ⟨v, hv⟩ := by
        rw [H.card_incidenceFinset_eq_degree]; exact Nat.add_le_add_right Finset.card_image_le _

private lemma exists_induce_minDegree_ge_aux {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      (k - 1) * S.card < #(G.induce (S : Set V)).edgeFinset →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ k ≤ (G.induce (T : Set V)).minDegree := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro S hcard hedge
    classical
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
      have hbot : G.induce ((∅ : Finset V) : Set V) = ⊥ :=
        eq_bot_iff_forall_not_adj.mpr fun a ↦ False.elim (by simpa using a.2)
      simp [hbot] at hedge
    have : Nonempty (S : Set V) := hSne.to_subtype
    by_cases hmin : k ≤ (G.induce (S : Set V)).minDegree
    · exact ⟨S, Finset.Subset.rfl, hSne, hmin⟩
    · push Not at hmin; obtain ⟨v, hv_deg⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
      let S' : Finset V := S.erase v.1
      have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one v.2
      have hstep := card_edgeFinset_induce_le_erase_add_degree G v.2
      change #(G.induce (S : Set V)).edgeFinset ≤
        #(G.induce (S' : Set V)).edgeFinset + (G.induce (S : Set V)).degree v at hstep
      have hmul : (k - 1) * S.card = (k - 1) * S'.card + (k - 1) := by
        rw [← hS'card, Nat.mul_add, Nat.mul_one]
      obtain ⟨T, hTS', hTne, hTmin⟩ := ih S'.card (by omega) S' rfl (by omega)
      exact ⟨T, hTS'.trans (Finset.erase_subset v.1 S), hTne, hTmin⟩

/-- If `1 ≤ k` and `(k - 1) * Fintype.card V < G.edgeFinset.card`, then `G` admits a nonempty
induced subgraph `G.induce S` of minimum degree at least `k`. -/
theorem exists_induce_minDegree_ge_of_card_lt_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (_hk : 1 ≤ k)
    (hlt : (k - 1) * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ k ≤ (G.induce (S : Set V)).minDegree := by
  classical
  let hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hlt' : (k - 1) * (Finset.univ : Finset V).card <
      #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset := by
    rw [hiso.card_edgeFinset_eq, Finset.card_univ]; exact hlt
  obtain ⟨S, _, hSne, hSmin⟩ :=
    exists_induce_minDegree_ge_aux G (Finset.univ : Finset V).card Finset.univ rfl hlt'
  exact ⟨S, hSne, hSmin⟩

private lemma exists_map_of_isOneDegenerateOrder {W V : Type*} [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] :
    ∀ S : List W, S.Nodup → List.IsOneDegenerateOrder T.Adj S → S.length ≤ G.minDegree + 1 →
      ∃ f : W → V, Set.InjOn f {w | w ∈ S} ∧
        ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → G.Adj (f x) (f y) := by
  intro S; induction S using List.reverseRecOn with
  | nil => exact fun _ _ _ ↦ ⟨fun _ ↦ Classical.arbitrary V, by simp, fun _ hx ↦ by simp at hx⟩
  | append_singleton P z ih =>
    intro hnd hord hlen
    classical
    obtain ⟨hPnd, -, hdisj⟩ := List.nodup_append.mp hnd
    have hzP : z ∉ P := fun h ↦ hdisj z h z (by simp) rfl
    have hPlen : P.length ≤ G.minDegree := by
      have hlen' : (P ++ [z]).length = P.length + 1 := by simp
      omega
    obtain ⟨f, hinj, hadj⟩ := ih hPnd hord.of_append_singleton (hPlen.trans (Nat.le_succ _))
    let used : Finset V := P.toFinset.image f
    have hused_card : used.card ≤ P.length :=
      Finset.card_image_le.trans_eq (List.toFinset_card_of_nodup hPnd)
    have hex_v : ∃ v : V, v ∉ used ∧ ∀ u ∈ P, T.Adj z u → G.Adj (f u) v := by
      by_cases hex : ∃ u ∈ P, T.Adj z u
      · obtain ⟨u, huP, hzu⟩ := hex; let nbr := G.neighborFinset (f u)
        have hfu_mem : f u ∈ used := Finset.mem_image_of_mem f (List.mem_toFinset.mpr huP)
        have hinter : nbr ∩ used ⊆ used.erase (f u) := fun x hx ↦ by
          have hxnbr : x ∈ G.neighborFinset (f u) := (Finset.mem_inter.mp hx).1
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ G.notMem_neighborFinset_self (f u) (h ▸ hxnbr), (Finset.mem_inter.mp hx).2⟩
        have hlt_card : (nbr ∩ used).card < nbr.card := by
          have hpos : 1 ≤ used.card := Finset.card_pos.mpr ⟨f u, hfu_mem⟩
          have h1 := (Finset.card_le_card hinter).trans_eq (Finset.card_erase_of_mem hfu_mem)
          have h2 : P.length ≤ nbr.card := hPlen.trans ((G.minDegree_le_degree (f u)).trans_eq
            (G.card_neighborFinset_eq_degree (f u)).symm)
          omega
        obtain ⟨v, hvnbr, hvused⟩ := Finset.not_subset.mp fun hsub ↦ by
          rw [Finset.inter_eq_left.mpr hsub] at hlt_card; exact lt_irrefl _ hlt_card
        refine ⟨v, hvused, fun x hxP hzx ↦ ?_⟩
        obtain rfl := hord.last x hxP u huP hzx hzu; exact (G.mem_neighborFinset (f x) v).mp hvnbr
      · push Not at hex
        have hlt_univ : used.card < Fintype.card V :=
          Nat.lt_of_le_of_lt (hused_card.trans hPlen) G.minDegree_lt_card
        obtain ⟨v, _, hvused⟩ := Finset.not_subset.mp fun hsub : (Finset.univ : Finset V) ⊆ used ↦
          by have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
        exact ⟨v, hvused, fun u hu hzu ↦ False.elim (hex u hu hzu)⟩
    obtain ⟨v, hvused, hvadj⟩ := hex_v; let f' : W → V := fun w ↦ if w = z then v else f w
    have hf'P : ∀ w ∈ P, f' w = f w := fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hzP (h ▸ hw))
    have hf'z : f' z = v := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    refine ⟨f', fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxP | hx_eq <;> rcases hy with hyP | hy_eq
      · rw [hf'P x hxP, hf'P y hyP] at hxy; exact hinj hxP hyP hxy
      · subst hy_eq; rw [hf'P x hxP, hf'z] at hxy
        exact False.elim (hvused (hxy ▸ Finset.mem_image_of_mem f (List.mem_toFinset.mpr hxP)))
      · subst hx_eq; rw [hf'z, hf'P y hyP] at hxy
        exact False.elim (hvused (hxy.symm ▸ Finset.mem_image_of_mem f (List.mem_toFinset.mpr hyP)))
      · exact hx_eq.trans hy_eq.symm
    · simp only [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxP | hx_eq <;> rcases hy with hyP | hy_eq
      · rw [hf'P x hxP, hf'P y hyP]; exact hadj x hxP y hyP hxy
      · subst hy_eq; rw [hf'P x hxP, hf'z]; exact hvadj x hxP hxy.symm
      · subst hx_eq; rw [hf'z, hf'P y hyP]; exact (hvadj y hyP hxy).symm
      · subst hx_eq; subst hy_eq; exact False.elim (T.loopless.irrefl _ hxy)

/-- Any finite forest `T` on at most `G.minDegree + 1` vertices embeds as a copy in `G`. -/
theorem exists_copy_of_le_minDegree_of_isAcyclic {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hT : T.IsAcyclic) (hle : Fintype.card W ≤ G.minDegree + 1) : T ⊑ G := by
  classical
  let l₀ : List W := (Finset.univ : Finset W).toList; have hl₀ : l₀.Nodup := Finset.nodup_toList _
  obtain ⟨S, hperm, hord⟩ := List.exists_perm_isOneDegenerateOrder hl₀ (hT.induce _)
  have hall : ∀ w : W, w ∈ S := fun w ↦ hperm.symm.subset (by simp [l₀])
  have hSlen : S.length = Fintype.card W := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  obtain ⟨f, hinj, hadj⟩ :=
    exists_map_of_isOneDegenerateOrder S (hperm.nodup_iff.mpr hl₀) hord (hSlen ▸ hle)
  exact ⟨⟨⟨f, fun {x y} hxy ↦ hadj x (hall x) y (hall y) hxy⟩,
    fun x y hxy ↦ hinj (hall x) (hall y) hxy⟩⟩

/-- Any finite tree `T` on at most `G.minDegree + 1` vertices embeds as a copy in `G`. -/
theorem exists_copy_of_le_minDegree_of_isTree {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hT : T.IsTree) (hle : Fintype.card W ≤ G.minDegree + 1) : T ⊑ G :=
  exists_copy_of_le_minDegree_of_isAcyclic hT.isAcyclic hle

private lemma exists_bipartite_step {W V : Type*} [Finite W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set W} (hBip : T.IsBipartiteWith X Y) (hT : T.IsTree)
    {AX BY : Finset V} (hAXne : AX.Nonempty)
    (hAX : ∀ a ∈ AX, Y.ncard ≤ (G.neighborFinset a ∩ BY).card)
    (hBY : ∀ b ∈ BY, X.ncard ≤ (G.neighborFinset b ∩ AX).card)
    {P : List W} {z : W} (hzP : z ∉ P) (hord : List.IsOneDegenerateOrder T.Adj (P ++ [z]))
    (hzX : z ∈ X) {f : W → V} (hfBY : ∀ w ∈ P, w ∈ Y → f w ∈ BY) :
    ∃ v : V, v ∈ AX ∧ (∀ w ∈ P, w ∈ X → f w ≠ v) ∧
      ∀ u ∈ P, T.Adj z u → G.Adj (f u) v := by
  classical
  have := Fintype.ofFinite W; let used : Finset V := (P.toFinset.filter (· ∈ X)).image f
  have hused_lt : used.card < X.ncard := by
    have hz_mem : z ∈ X.toFinset := Set.mem_toFinset.mpr hzX
    have hpos : 1 ≤ X.toFinset.card := Finset.card_pos.mpr ⟨z, hz_mem⟩
    have hsub : P.toFinset.filter (· ∈ X) ⊆ X.toFinset.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hzP (h ▸ List.mem_toFinset.mp (Finset.mem_filter.mp hx).1),
        Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2⟩
    calc used.card ≤ (P.toFinset.filter (· ∈ X)).card := Finset.card_image_le
      _ ≤ (X.toFinset.erase z).card := Finset.card_le_card hsub
      _ = X.toFinset.card - 1 := Finset.card_erase_of_mem hz_mem
      _ < X.toFinset.card := by omega
      _ = X.ncard := (Set.ncard_eq_toFinset_card' X).symm
  have hnot_mem : ∀ v ∉ used, ∀ w ∈ P, w ∈ X → f w ≠ v := fun v hv w hw hwX hfw ↦
    hv (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw, hwX⟩, hfw⟩)
  by_cases hex : ∃ u ∈ P, T.Adj z u
  · obtain ⟨u, huP, hzu⟩ := hex; let cand : Finset V := G.neighborFinset (f u) ∩ AX
    have hlt_cand : used.card < cand.card :=
      hused_lt.trans_le (hBY (f u) (hfBY u huP (hBip.mem_of_mem_adj hzX hzu)))
    obtain ⟨v, hvcand, hvused⟩ := Finset.not_subset.mp fun hsub : cand ⊆ used ↦ by
      have := Finset.card_le_card hsub; omega
    refine ⟨v, (Finset.mem_inter.mp hvcand).2, hnot_mem v hvused, fun x hxP hzx ↦ ?_⟩
    obtain rfl := hord.last x hxP u huP hzx hzu
    exact (G.mem_neighborFinset (f x) v).mp (Finset.mem_inter.mp hvcand).1
  · push Not at hex
    by_cases hYne : Y.Nonempty
    · obtain ⟨w₂, hw₂⟩ := hYne
      have hYpos : 1 ≤ Y.ncard := by
        rw [Set.ncard_eq_toFinset_card']; exact Finset.card_pos.mpr ⟨w₂, by simpa using hw₂⟩
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (hYpos.trans (hAX hAXne.choose hAXne.choose_spec))
      have hAX_ge : X.ncard ≤ AX.card :=
        (hBY b₀ (Finset.mem_inter.mp hb₀).2).trans (Finset.card_le_card Finset.inter_subset_right)
      obtain ⟨v, hvAX, hvused⟩ := Finset.not_subset.mp fun hsub : AX ⊆ used ↦ by
        have := Finset.card_le_card hsub; omega
      exact ⟨v, hvAX, hnot_mem v hvused, fun u hu hzu ↦ False.elim (hex u hu hzu)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hYne
      have hbot : T = ⊥ := eq_bot_iff_forall_not_adj.mpr fun a b hab ↦ by
        rcases hBip.mem_of_adj hab with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [hYne] at h
      have hsubW : Subsingleton W := ⟨fun a b ↦ by
        obtain ⟨p⟩ := hT.connected a b
        cases p with | nil => rfl | cons hadj _ => rw [hbot] at hadj; exact False.elim hadj⟩
      have hPempty : P = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦
        hzP (Subsingleton.elim w z ▸ hw)
      exact ⟨hAXne.choose, hAXne.choose_spec, fun w hw _ _ ↦ False.elim (by simp [hPempty] at hw),
        fun u hu _ ↦ False.elim (by simp [hPempty] at hu)⟩

private lemma exists_bipartite_map_of_isOneDegenerateOrder {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq V] {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hT : T.IsTree) (hcov : I₁ ∪ I₂ = Set.univ)
    {A B : Finset V} (hdisj : Disjoint A B) (hAne : A.Nonempty)
    (hA : ∀ a ∈ A, I₂.ncard ≤ (G.neighborFinset a ∩ B).card)
    (hB : ∀ b ∈ B, I₁.ncard ≤ (G.neighborFinset b ∩ A).card) :
    ∀ S : List W, S.Nodup → List.IsOneDegenerateOrder T.Adj S →
      ∃ f : W → V, Set.InjOn f {w | w ∈ S} ∧
        (∀ w ∈ S, w ∈ I₁ → f w ∈ A) ∧ (∀ w ∈ S, w ∈ I₂ → f w ∈ B) ∧
        ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → G.Adj (f x) (f y) := by
  intro S; induction S using List.reverseRecOn with
  | nil => exact fun _ _ ↦ ⟨fun _ ↦ hAne.choose, by simp, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | append_singleton P z ih =>
    intro hnd hord
    classical
    obtain ⟨hPnd, -, hdisjL⟩ := List.nodup_append.mp hnd
    have hzP : z ∉ P := fun h ↦ hdisjL z h z (by simp) rfl
    obtain ⟨f, hinj, hfA, hfB, hadj⟩ := ih hPnd hord.of_append_singleton
    have hstep : ∃ v : V, (z ∈ I₁ → v ∈ A ∧ ∀ w ∈ P, w ∈ I₁ → f w ≠ v) ∧
        (z ∈ I₂ → v ∈ B ∧ ∀ w ∈ P, w ∈ I₂ → f w ≠ v) ∧
        (∀ u ∈ P, T.Adj z u → G.Adj (f u) v) := by
      rcases Set.eq_univ_iff_forall.mp hcov z with hz₁ | hz₂
      · obtain ⟨v, hvA, hvused, hvadj⟩ :=
          exists_bipartite_step hBip hT hAne hA hB hzP hord hz₁ hfB
        exact ⟨v, fun _ ↦ ⟨hvA, hvused⟩, fun hz₂ ↦ False.elim (Set.disjoint_left.mp
          hBip.disjoint hz₁ hz₂), hvadj⟩
      · have hI₂pos : 1 ≤ I₂.ncard := by
          have := Fintype.ofFinite W
          rw [Set.ncard_eq_toFinset_card']; exact Finset.card_pos.mpr ⟨z, by simpa using hz₂⟩
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (hI₂pos.trans (hA hAne.choose hAne.choose_spec))
        obtain ⟨v, hvB, hvused, hvadj⟩ := exists_bipartite_step hBip.symm hT
          ⟨b₀, (Finset.mem_inter.mp hb₀).2⟩ hB hA hzP hord hz₂ hfA
        exact ⟨v, fun hz₁ ↦ False.elim (Set.disjoint_left.mp hBip.disjoint hz₁ hz₂),
          fun _ ↦ ⟨hvB, hvused⟩, hvadj⟩
    obtain ⟨v, hvA, hvB, hvadj⟩ := hstep; let f' : W → V := fun w ↦ if w = z then v else f w
    have hf'P : ∀ w ∈ P, f' w = f w := fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hzP (h ▸ hw))
    have hf'z : f' z = v := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    have hf'A : ∀ w ∈ P ++ [z], w ∈ I₁ → f' w ∈ A := fun w hw hwI ↦ by
      rcases List.mem_append.mp hw with hwP | hwz
      · rw [hf'P w hwP]; exact hfA w hwP hwI
      · rw [List.mem_singleton.mp hwz, hf'z]; exact (hvA (List.mem_singleton.mp hwz ▸ hwI)).1
    have hf'B : ∀ w ∈ P ++ [z], w ∈ I₂ → f' w ∈ B := fun w hw hwI ↦ by
      rcases List.mem_append.mp hw with hwP | hwz
      · rw [hf'P w hwP]; exact hfB w hwP hwI
      · rw [List.mem_singleton.mp hwz, hf'z]; exact (hvB (List.mem_singleton.mp hwz ▸ hwI)).1
    have hinj_side : ∀ x ∈ P, f x = v → False := fun x hxP hfx ↦ by
      rcases Set.eq_univ_iff_forall.mp hcov z with hz₁ | hz₂
      · exact (hvA hz₁).2 x hxP ((Set.eq_univ_iff_forall.mp hcov x).resolve_right fun hx₂ ↦
          Finset.disjoint_left.mp hdisj (hvA hz₁).1 (hfx ▸ hfB x hxP hx₂)) hfx
      · exact (hvB hz₂).2 x hxP ((Set.eq_univ_iff_forall.mp hcov x).resolve_left fun hx₁ ↦
          Finset.disjoint_left.mp hdisj (hfA x hxP hx₁) (hfx ▸ (hvB hz₂).1)) hfx
    refine ⟨f', fun x hx y hy hxy ↦ ?_, hf'A, hf'B, fun x hx y hy hxy ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxP | hx_eq <;> rcases hy with hyP | hy_eq
      · rw [hf'P x hxP, hf'P y hyP] at hxy; exact hinj hxP hyP hxy
      · subst hy_eq; rw [hf'P x hxP, hf'z] at hxy; exact False.elim (hinj_side x hxP hxy)
      · subst hx_eq; rw [hf'z, hf'P y hyP] at hxy; exact False.elim (hinj_side y hyP hxy.symm)
      · exact hx_eq.trans hy_eq.symm
    · simp only [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxP | hx_eq <;> rcases hy with hyP | hy_eq
      · rw [hf'P x hxP, hf'P y hyP]; exact hadj x hxP y hyP hxy
      · subst hy_eq; rw [hf'P x hxP, hf'z]; exact hvadj x hxP hxy.symm
      · subst hx_eq; rw [hf'z, hf'P y hyP]; exact (hvadj y hyP hxy).symm
      · subst hx_eq; subst hy_eq; exact False.elim (T.loopless.irrefl _ hxy)

/-- Bipartite greedy embedding for finite trees: if `T` has covering bipartition `(I₁, I₂)` and
disjoint sets `A, B : Finset V` in `G` with `A.Nonempty` satisfy `I₂.ncard ≤ #(N(a) ∩ B)` for
`a ∈ A` and `I₁.ncard ≤ #(N(b) ∩ A)` for `b ∈ B`, then some `f : T.Copy G` maps `I₁ → A` and
`I₂ → B`. -/
theorem exists_copy_into_bipartite {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq V] {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hT : T.IsTree)
    (hcov : I₁ ∪ I₂ = Set.univ) {A B : Finset V} (hdisj : Disjoint A B) (hAne : A.Nonempty)
    (hA : ∀ a ∈ A, I₂.ncard ≤ (G.neighborFinset a ∩ B).card)
    (hB : ∀ b ∈ B, I₁.ncard ≤ (G.neighborFinset b ∩ A).card) :
    ∃ f : T.Copy G, (∀ w ∈ I₁, f w ∈ A) ∧ (∀ w ∈ I₂, f w ∈ B) := by
  classical
  have := Fintype.ofFinite W
  let l₀ : List W := (Finset.univ : Finset W).toList; have hl₀ : l₀.Nodup := Finset.nodup_toList _
  obtain ⟨S, hperm, hord⟩ := List.exists_perm_isOneDegenerateOrder hl₀ (hT.isAcyclic.induce _)
  have hall : ∀ w : W, w ∈ S := fun w ↦ hperm.symm.subset (by simp [l₀])
  obtain ⟨f, hinj, hfA, hfB, hadj⟩ := exists_bipartite_map_of_isOneDegenerateOrder
    hBip hT hcov hdisj hAne hA hB S (hperm.nodup_iff.mpr hl₀) hord
  exact ⟨⟨⟨f, fun {x y} hxy ↦ hadj x (hall x) y (hall y) hxy⟩,
    fun x y hxy ↦ hinj (hall x) (hall y) hxy⟩,
    fun w hw ↦ hfA w (hall w) hw, fun w hw ↦ hfB w (hall w) hw⟩

end GreedyEmbedding

/-! ### 3. Ramsey Upper and Lower Baselines and Supremum -/

section RamseyBaselines

/-- For any finite tree `T`, `edgeRamseyNumber₂ T T ≤ 4 * Fintype.card W`. -/
theorem edgeRamseyNumber₂_le_four_mul_card {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) : edgeRamseyNumber₂ T T ≤ 4 * Fintype.card W := by
  classical
  rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]; intro C
  let t : ℕ := Fintype.card W; have ht_pos : 1 ≤ t := Fintype.card_pos_iff.mpr hT.connected.nonempty
  let N : ℕ := 4 * t; let G₀ := C.labelGraph 0; let G₁ := C.labelGraph 1
  have hdisj : Disjoint G₀.edgeFinset G₁.edgeFinset := by
    rw [disjoint_edgeFinset]
    exact EdgeLabeling.pairwise_disjoint_labelGraph (by decide : (0 : Fin 2) ≠ 1)
  have hunion : G₀.edgeFinset ∪ G₁.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    ext e; simp only [Finset.mem_union, mem_edgeFinset]
    refine ⟨fun h ↦ h.elim (fun h₀ ↦ edgeSet_mono (EdgeLabeling.labelGraph_le C) h₀)
      (fun h₁ ↦ edgeSet_mono (EdgeLabeling.labelGraph_le C) h₁), fun he ↦ ?_⟩
    induction e using Sym2.inductionOn with | hf u v =>
    by_cases hC : C ⟨s(u, v), he⟩ = 0
    · exact Or.inl ((EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hC⟩)
    · exact Or.inr ((EdgeLabeling.labelGraph_adj u v).mpr ⟨he, by omega⟩)
  have hsum : G₀.edgeFinset.card + G₁.edgeFinset.card = N.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hchoose : 2 * ((t - 1) * N) < N.choose 2 := by
    have hmul : 2 * (N.choose 2) = N * (N - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have hlt_mul : 4 * ((t - 1) * N) < N * (N - 1) := by
      rw [← mul_assoc, Nat.mul_comm N (N - 1)]
      exact Nat.mul_lt_mul_of_pos_right (by omega : 4 * (t - 1) < N - 1) (by omega : 0 < N)
    omega
  have hcases : (t - 1) * Fintype.card (Fin N) < G₀.edgeFinset.card ∨
      (t - 1) * Fintype.card (Fin N) < G₁.edgeFinset.card := by rw [Fintype.card_fin]; omega
  rcases hcases with h0 | h1
  · obtain ⟨S, hSne, hSmin⟩ := exists_induce_minDegree_ge_of_card_lt_edgeFinset G₀ ht_pos h0
    have : Nonempty (S : Set (Fin N)) := hSne.to_subtype
    exact Or.inl <| (exists_copy_of_le_minDegree_of_isTree hT (hSmin.trans (Nat.le_succ _))).trans
      (Embedding.induce (G := C.labelGraph 0) (S : Set (Fin N))).isContained
  · obtain ⟨S, hSne, hSmin⟩ := exists_induce_minDegree_ge_of_card_lt_edgeFinset G₁ ht_pos h1
    have : Nonempty (S : Set (Fin N)) := hSne.to_subtype
    exact Or.inr <| (exists_copy_of_le_minDegree_of_isTree hT (hSmin.trans (Nat.le_succ _))).trans
      (Embedding.induce (G := C.labelGraph 1) (S : Set (Fin N))).isContained

/-- Every finite `(t₁, t₂)`-tree `T` satisfies `edgeRamseyNumber₂ T T ≤ 4 * (t₁ + t₂)`. -/
theorem unbalancedTree_upper_O {W : Type*} [Finite W] {T : SimpleGraph W} {t₁ t₂ : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) : edgeRamseyNumber₂ T T ≤ 4 * (t₁ + t₂) := by
  have := Fintype.ofFinite W
  simpa [hT.fintypeCard_eq] using edgeRamseyNumber₂_le_four_mul_card hT.isTree

/-- Graph isomorphisms preserve two-color graph Ramsey numbers. -/
theorem iso_edgeRamseyNumber₂_eq {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'}
    {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'} (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    edgeRamseyNumber₂ H₀ H₁ = edgeRamseyNumber₂ H₀' H₁' := by
  simp only [edgeRamseyNumber₂_def]; congr 1; ext N; exact isEdgeRamsey₂_iff_of_target_iso e₀ e₁

/-- The maximum diagonal two-color Ramsey number over all `(t₁, t₂)`-trees on `Fin (t₁ + t₂)`. -/
noncomputable def unbalancedTreeRamseySup (t₁ t₂ : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ T : SimpleGraph (Fin (t₁ + t₂)),
    IsUnbalancedTree T t₁ t₂ ∧ edgeRamseyNumber₂ T T = n }

/-- Definitional expansion of `unbalancedTreeRamseySup`. -/
theorem unbalancedTreeRamseySup_def (t₁ t₂ : ℕ) :
    unbalancedTreeRamseySup t₁ t₂ = sSup { n : ℕ | ∃ T : SimpleGraph (Fin (t₁ + t₂)),
      IsUnbalancedTree T t₁ t₂ ∧ edgeRamseyNumber₂ T T = n } := rfl

/-- Boundedness of the `(t₁, t₂)`-tree Ramsey set by `4 * (t₁ + t₂)`. -/
theorem unbalancedTreeRamseySup_bddAbove (t₁ t₂ : ℕ) :
    BddAbove { n : ℕ | ∃ T : SimpleGraph (Fin (t₁ + t₂)),
      IsUnbalancedTree T t₁ t₂ ∧ edgeRamseyNumber₂ T T = n } :=
  ⟨4 * (t₁ + t₂), fun _ ⟨_, hT, hn⟩ ↦ hn ▸ unbalancedTree_upper_O hT⟩

/-- Universal upper bound `unbalancedTreeRamseySup t₁ t₂ ≤ 4 * (t₁ + t₂)`. -/
theorem unbalancedTreeRamseySup_le (t₁ t₂ : ℕ) :
    unbalancedTreeRamseySup t₁ t₂ ≤ 4 * (t₁ + t₂) :=
  csSup_le' fun _ ⟨_, hT, hn⟩ ↦ hn ▸ unbalancedTree_upper_O hT

/-- Every finite `(t₁, t₂)`-tree `T` satisfies
`edgeRamseyNumber₂ T T ≤ unbalancedTreeRamseySup t₁ t₂`. -/
theorem edgeRamseyNumber₂_le_unbalancedTreeRamseySup {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) :
    edgeRamseyNumber₂ T T ≤ unbalancedTreeRamseySup t₁ t₂ := by
  have := Fintype.ofFinite W
  let e : W ≃ Fin (t₁ + t₂) := Fintype.equivFinOfCardEq hT.fintypeCard_eq
  let T' : SimpleGraph (Fin (t₁ + t₂)) := T.comap e.symm
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := fun {x y} ↦ by simp [T'] }
  rw [iso_edgeRamseyNumber₂_eq iso iso, unbalancedTreeRamseySup_def]
  exact le_csSup (unbalancedTreeRamseySup_bddAbove t₁ t₂)
    ⟨T', (iso_isUnbalancedTree_iff iso).mp hT, rfl⟩

/-- Equivalence of the `Fin (t₁ + t₂)` Ramsey set and the arbitrary-`[Fintype W]` Ramsey set for
`(t₁, t₂)`-trees. -/
theorem unbalancedTreeRamseySup_eq_sSup_fintype (t₁ t₂ : ℕ) :
    unbalancedTreeRamseySup t₁ t₂ =
      sSup { n : ℕ | ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W),
        IsUnbalancedTree T t₁ t₂ ∧ edgeRamseyNumber₂ T T = n } := by
  rw [unbalancedTreeRamseySup_def]; congr 1; ext n
  refine ⟨fun ⟨T, hT, hn⟩ ↦ ⟨Fin (t₁ + t₂), inferInstance, T, hT, hn⟩,
    fun ⟨W, _, T, hT, hn⟩ ↦ ?_⟩
  let e : W ≃ Fin (t₁ + t₂) := Fintype.equivFinOfCardEq hT.fintypeCard_eq
  let T' : SimpleGraph (Fin (t₁ + t₂)) := T.comap e.symm
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := fun {x y} ↦ by simp [T'] }
  exact ⟨T', (iso_isUnbalancedTree_iff iso).mp hT, (iso_edgeRamseyNumber₂_eq iso iso).symm.trans hn⟩

private lemma ncard_image_univ_fin {α : Type*} {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) : (f '' Set.univ).ncard = n := by
  rw [Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_image_univ_fin {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) : (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma not_isEdgeRamsey₂_disjoint_cliques {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ a b : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ha_lt : a < t₁ + t₂) (hb_lt : b < t₁ + t₂)
    (hred : ¬ ((t₁ ≤ a ∧ t₂ ≤ b) ∨ (t₁ ≤ b ∧ t₂ ≤ a))) :
    ¬ (⊤ : SimpleGraph (Fin (a + b))).IsEdgeRamsey₂ T T := by
  classical
  have := Fintype.ofFinite W
  have hiso : (⊤ : SimpleGraph (Fin a ⊕ Fin b)) ≃g (⊤ : SimpleGraph (Fin (a + b))) :=
    Iso.completeGraph finSumFinEquiv
  rw [← hiso.isEdgeRamsey₂_iff, isEdgeRamsey₂_iff]; push Not
  let C : (⊤ : SimpleGraph (Fin a ⊕ Fin b)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u.isLeft = v.isLeft then 0 else 1) fun u v _ ↦ by
      simp only [eq_comm]
  refine ⟨C, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · obtain ⟨w₀⟩ := hT.isTree.connected.nonempty
    have hconst : ∀ w : W, (f w).isLeft = (f w₀).isLeft := fun w ↦ by
      obtain ⟨p⟩ := hT.isTree.connected w w₀
      induction p with | nil => rfl | @cons x y _ hadj _ ih =>
        have hcol := ((EdgeLabeling.labelGraph_adj (f x) (f y)).mp (f.toHom.map_adj hadj)).2
        change (if (f x).isLeft = (f y).isLeft then (0 : Fin 2) else 1) = 0 at hcol
        exact (by by_contra hne; simp [hne] at hcol : (f x).isLeft = (f y).isLeft).trans ih
    have hcard_eq : Fintype.card W = t₁ + t₂ := hT.fintypeCard_eq
    have hside : ∀ {k : ℕ} (g : Fin k → Fin a ⊕ Fin b),
        (∀ w, ∃ i, f w = g i) → k < t₁ + t₂ → False := fun g hinj hlt ↦ by
      have hle := Fintype.card_le_of_injective (fun w ↦ (hinj w).choose) fun x y hxy ↦
        f.injective (by
          change (f x : Fin a ⊕ Fin b) = f y
          calc (f x : Fin a ⊕ Fin b) = g (hinj x).choose := (hinj x).choose_spec
            _ = g (hinj y).choose := congrArg g hxy
            _ = f y := ((hinj y).choose_spec).symm)
      rw [Fintype.card_fin, hcard_eq] at hle; omega
    by_cases hL : (f w₀).isLeft = true
    · exact hside Sum.inl (fun w ↦ by
        rcases hfw : f w with i | j
        · exact ⟨i, rfl⟩
        · have hc := hconst w; rw [hfw, hL] at hc; simp at hc) ha_lt
    · exact hside Sum.inr (fun w ↦ by
        rcases hfw : f w with i | j
        · have hc := hconst w; rw [hfw, Bool.eq_false_iff.mpr hL] at hc; simp at hc
        · exact ⟨j, rfl⟩) hb_lt
  · let P₁ : Set (Fin a ⊕ Fin b) := {v | v.isLeft}; let P₂ : Set (Fin a ⊕ Fin b) := {v | v.isRight}
    have hPdisj : Disjoint P₁ P₂ :=
      Set.disjoint_left.mpr fun v h1 h2 ↦ by cases v <;> simp_all [P₁, P₂]
    have hPcov : P₁ ∪ P₂ = Set.univ := by ext v; cases v <;> simp [P₁, P₂]
    have hPbip : (C.labelGraph 1).IsBipartiteWith P₁ P₂ := ⟨hPdisj, fun {u v} huv ↦ by
      obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
      change (if u.isLeft = v.isLeft then (0 : Fin 2) else 1) = 1 at hcol
      have hdiff : u.isLeft ≠ v.isLeft := fun heq ↦ by simp [heq] at hcol
      cases u <;> cases v <;> simp_all [P₁, P₂]⟩
    have hP₁_card : P₁.ncard = a := by
      have heq : P₁ = Sum.inl '' Set.univ := by ext v; cases v <;> simp [P₁]
      rw [heq]; exact ncard_image_univ_fin Sum.inl Sum.inl_injective
    have hP₂_card : P₂.ncard = b := by
      have heq : P₂ = Sum.inr '' Set.univ := by ext v; cases v <;> simp [P₂]
      rw [heq]; exact ncard_image_univ_fin Sum.inr Sum.inr_injective
    have hJ_le : ∀ {P : Set (Fin a ⊕ Fin b)} {n : ℕ}, P.ncard = n → (f ⁻¹' P).ncard ≤ n :=
      fun hP ↦ hP ▸ (Set.ncard_image_of_injective _ f.injective).symm.trans_le
        (Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _))
    rcases hT with ⟨ht, I₁, I₂, hIbip, hIcov, _, hc₁, hc₂, _⟩
    rcases bipartite_eq_or_swap ht hIbip hIcov ⟨hPdisj.preimage f, fun {u v} huv ↦
      hPbip.mem_of_adj (f.toHom.map_adj huv)⟩ (by rw [← Set.preimage_union, hPcov,
      Set.preimage_univ]) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hred (Or.inl ⟨hc₁ ▸ hJ_le hP₁_card, hc₂ ▸ hJ_le hP₂_card⟩)
    · exact hred (Or.inr ⟨hc₁ ▸ hJ_le hP₂_card, hc₂ ▸ hJ_le hP₁_card⟩)

/-- **Burr's lower bound**: for every finite `(t₁, t₂)`-tree `T`,
`max (2 * t₂ - 1) (2 * t₁ + t₂ - 1) ≤ edgeRamseyNumber₂ T T`. -/
theorem burr_lower_bound {W : Type*} [Finite W] {T : SimpleGraph W} {t₁ t₂ : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) :
    max (2 * t₂ - 1) (2 * t₁ + t₂ - 1) ≤ edgeRamseyNumber₂ T T := by
  have ht₂ := hT.pos_right; have hle := hT.2.choose_spec.choose_spec.2.2.2.2.2
  refine max_le ?_ ?_
  · have hlt : (t₂ - 1) + (t₂ - 1) < edgeRamseyNumber₂ T T := by
      rw [← not_le, edgeRamseyNumber₂_le_iff]
      exact not_isEdgeRamsey₂_disjoint_cliques hT (by omega) (by omega) (by omega)
    omega
  · rcases hT.eq_zero_one_or_one_le with ⟨rfl, rfl⟩ | ⟨ht₁, _⟩
    · omega
    · have hlt : (t₁ - 1) + (t₁ + t₂ - 1) < edgeRamseyNumber₂ T T := by
        rw [← not_le, edgeRamseyNumber₂_le_iff]
        exact not_isEdgeRamsey₂_disjoint_cliques hT (by omega) (by omega) (by omega)
      omega

end RamseyBaselines

/-! ### 4. Leaf-Attached Stars, Deranged Stars, and Double-Star-Path Trees -/

section TreeFamilies

private lemma degree_eq_succ_of_neighborFinset_eq_insert_image {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {v w₀ : V} {n : ℕ}
    (g : Fin n → V) (hg : Function.Injective g) (hw : ∀ i, g i ≠ w₀)
    (hnbr : G.neighborFinset v = insert w₀ (Finset.univ.image g)) : G.degree v = n + 1 := by
  rw [← card_neighborFinset_eq_degree, hnbr,
    Finset.card_insert_of_notMem (fun h ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp h; hw i hi),
    card_image_univ_fin g hg]

private lemma degree_eq_one_of_neighborFinset_eq_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} (hnbr : G.neighborFinset v = {w}) :
    G.degree v = 1 := by rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]

/-- `leafAttachedStar ℓ c` is an `ℓ`-star rooted at `.inl ()` with `c i` pendant leaves
attached to each neighbor `.inr (.inl i)`. -/
def leafAttachedStar (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    SimpleGraph (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))) where
  Adj
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => True
    | .inr (.inl i), .inr (.inr p) => i = p.1
    | .inr (.inr p), .inr (.inl i) => p.1 = i
    | _, _ => False
  symm.symm
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => id
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => Eq.symm
    | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inl _), .inr (.inl _)
    | .inr (.inr _), .inl _ | .inr (.inr _), .inr (.inr _) => id
  loopless.irrefl | .inl _ | .inr (.inl _) | .inr (.inr _) => False.elim

/-- Decidable adjacency instance for `SimpleGraph.leafAttachedStar`. -/
instance instDecidableRelLeafAttachedStarAdj (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    DecidableRel (leafAttachedStar ℓ c).Adj
  | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inl _), .inr (.inl _)
  | .inr (.inr _), .inl _ | .inr (.inr _), .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => inferInstanceAs (Decidable True)
  | .inr (.inl i), .inr (.inr p) => inferInstanceAs (Decidable (i = p.1))
  | .inr (.inr p), .inr (.inl i) => inferInstanceAs (Decidable (p.1 = i))

@[grind =] lemma leafAttachedStar_adj_inl_inl {ℓ : ℕ} {c : Fin ℓ → ℕ} (u v : Unit) :
    (leafAttachedStar ℓ c).Adj (.inl u) (.inl v) ↔ False := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inl_inr_inl {ℓ : ℕ} {c : Fin ℓ → ℕ} (u : Unit)
    (i : Fin ℓ) : (leafAttachedStar ℓ c).Adj (.inl u) (.inr (.inl i)) ↔ True := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inl_inr_inr {ℓ : ℕ} {c : Fin ℓ → ℕ} (u : Unit)
    (p : Σ i : Fin ℓ, Fin (c i)) :
    (leafAttachedStar ℓ c).Adj (.inl u) (.inr (.inr p)) ↔ False := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inl_inl {ℓ : ℕ} {c : Fin ℓ → ℕ} (i : Fin ℓ)
    (u : Unit) : (leafAttachedStar ℓ c).Adj (.inr (.inl i)) (.inl u) ↔ True := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inl_inr_inl {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (i j : Fin ℓ) : (leafAttachedStar ℓ c).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ False := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inl_inr_inr {ℓ : ℕ} {c : Fin ℓ → ℕ} (i : Fin ℓ)
    (p : Σ j : Fin ℓ, Fin (c j)) :
    (leafAttachedStar ℓ c).Adj (.inr (.inl i)) (.inr (.inr p)) ↔ i = p.1 := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inr_inl {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (p : Σ i : Fin ℓ, Fin (c i)) (u : Unit) :
    (leafAttachedStar ℓ c).Adj (.inr (.inr p)) (.inl u) ↔ False := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inr_inr_inl {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (p : Σ j : Fin ℓ, Fin (c j)) (i : Fin ℓ) :
    (leafAttachedStar ℓ c).Adj (.inr (.inr p)) (.inr (.inl i)) ↔ p.1 = i := Iff.rfl
@[simp, grind =] lemma leafAttachedStar_adj_inr_inr_inr_inr {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (p q : Σ i : Fin ℓ, Fin (c i)) :
    (leafAttachedStar ℓ c).Adj (.inr (.inr p)) (.inr (.inr q)) ↔ False := Iff.rfl

/-- Every `SimpleGraph.leafAttachedStar ℓ c` is a tree. -/
theorem isTree_leafAttachedStar (ℓ : ℕ) (c : Fin ℓ → ℕ) : (leafAttachedStar ℓ c).IsTree := by
  have hr : ∀ x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i)),
      (leafAttachedStar ℓ c).Reachable x (.inl ())
    | .inl () => .refl _ | .inr (.inl _) => Adj.reachable (by simp)
    | .inr (.inr ⟨i, _⟩) => (Adj.reachable (by simp : (leafAttachedStar ℓ c).Adj
        (.inr (.inr ⟨i, _⟩)) (.inr (.inl i)))).trans (Adj.reachable (by simp))
  refine ⟨⟨fun x y ↦ (hr x).trans (hr y).symm⟩, isAcyclic_of_forall_adj_le_eq
    (fun x ↦ match x with | .inl _ => (0 : ℕ) | .inr (.inl _) => 1 | .inr (.inr _) => 2) ?_⟩
  intro v u w hvu hvw hfu hfw; rcases v with ⟨⟩ | (i | p) <;>
    rcases u with ⟨⟩ | (i₁ | p₁) <;> rcases w with ⟨⟩ | (i₂ | p₂) <;> simp_all

/-- The root `.inl ()` of `leafAttachedStar ℓ c` has degree `ℓ`. -/
theorem degree_leafAttachedStar_root (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    (leafAttachedStar ℓ c).degree (.inl ()) = ℓ := by
  let g : Fin ℓ → Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i)) := fun i ↦ .inr (.inl i)
  have hnbr : (leafAttachedStar ℓ c).neighborFinset (.inl ()) = Finset.univ.image g := by
    ext x; rcases x with ⟨⟩ | (i | p) <;> simp [g]
  rw [← card_neighborFinset_eq_degree, hnbr]
  exact card_image_univ_fin g (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))

/-- A level-1 vertex `.inr (.inl i)` of `leafAttachedStar ℓ c` has degree `c i + 1`. -/
theorem degree_leafAttachedStar_mid (ℓ : ℕ) (c : Fin ℓ → ℕ) (i : Fin ℓ) :
    (leafAttachedStar ℓ c).degree (.inr (.inl i)) = c i + 1 := by
  let g : Fin (c i) → Unit ⊕ Fin ℓ ⊕ (Σ j : Fin ℓ, Fin (c j)) := fun k ↦ .inr (.inr ⟨i, k⟩)
  refine degree_eq_succ_of_neighborFinset_eq_insert_image (w₀ := .inl ()) g
    (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2)
    (fun _ h ↦ by cases h) (by
      ext x; rcases x with ⟨⟩ | (i' | ⟨j, k⟩) <;> simp only [mem_neighborFinset,
        leafAttachedStar_adj_inr_inl_inl, leafAttachedStar_adj_inr_inl_inr_inl,
        leafAttachedStar_adj_inr_inl_inr_inr, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, g, reduceCtorEq]
      · simp
      · simp
      · refine ⟨fun h ↦ Or.inr ⟨h ▸ k, by subst h; rfl⟩, fun h ↦ ?_⟩
        rcases h with h | ⟨k', hk'⟩
        · cases h
        · exact (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj hk'))).1)

/-- Every attached leaf `.inr (.inr p)` of `leafAttachedStar ℓ c` has degree `1`. -/
theorem degree_leafAttachedStar_leaf (ℓ : ℕ) (c : Fin ℓ → ℕ) (p : Σ i : Fin ℓ, Fin (c i)) :
    (leafAttachedStar ℓ c).degree (.inr (.inr p)) = 1 :=
  degree_eq_one_of_neighborFinset_eq_singleton (w := .inr (.inl p.1))
    (by ext x; rcases x with ⟨⟩ | (i | q) <;> simp [eq_comm])

/-- Canonical first bipartition part `{.inl ()} ∪ {.inr (.inr _)}` of `leafAttachedStar ℓ c`. -/
def leafAttachedStarPart₁ (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    Set (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))) :=
  {x | match x with | .inl _ | .inr (.inr _) => True | .inr (.inl _) => False}

/-- Canonical second bipartition part `{.inr (.inl _)}` of `leafAttachedStar ℓ c`. -/
def leafAttachedStarPart₂ (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    Set (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))) :=
  {x | match x with | .inl _ | .inr (.inr _) => False | .inr (.inl _) => True}

@[simp, grind =] lemma mem_leafAttachedStarPart₁_iff {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))) :
    x ∈ leafAttachedStarPart₁ ℓ c ↔ match x with | .inr (.inl _) => False | _ => True := by
  rcases x with ⟨⟩ | (i | p) <;> rfl

@[simp, grind =] lemma mem_leafAttachedStarPart₂_iff {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))) :
    x ∈ leafAttachedStarPart₂ ℓ c ↔ match x with | .inr (.inl _) => True | _ => False := by
  rcases x with ⟨⟩ | (i | p) <;> rfl

/-- Canonical covering bipartition of `leafAttachedStar ℓ c`. -/
theorem isBipartiteWith_leafAttachedStar (ℓ : ℕ) (c : Fin ℓ → ℕ) :
    (leafAttachedStar ℓ c).IsBipartiteWith (leafAttachedStarPart₁ ℓ c)
      (leafAttachedStarPart₂ ℓ c) ∧ leafAttachedStarPart₁ ℓ c ∪ leafAttachedStarPart₂ ℓ c =
      Set.univ ∧ Disjoint (leafAttachedStarPart₁ ℓ c) (leafAttachedStarPart₂ ℓ c) ∧
      (leafAttachedStarPart₁ ℓ c).ncard = 1 + ∑ i : Fin ℓ, c i ∧
      (leafAttachedStarPart₂ ℓ c).ncard = ℓ := by
  have hdisj : Disjoint (leafAttachedStarPart₁ ℓ c) (leafAttachedStarPart₂ ℓ c) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by rcases x with ⟨⟩ | (i | p) <;> simp_all
  refine ⟨⟨hdisj, fun {u v} huv ↦ by rcases u with ⟨⟩ | (i | p) <;>
    rcases v with ⟨⟩ | (j | q) <;> simp_all⟩, by ext x; rcases x with ⟨⟩ | (i | p) <;> simp,
    hdisj, ?_, ?_⟩
  · have heq : leafAttachedStarPart₁ ℓ c =
        insert (.inl ()) ((fun p : Σ i : Fin ℓ, Fin (c i) ↦ .inr (.inr p)) '' Set.univ) := by
      ext x; rcases x with ⟨⟩ | (i | p) <;> simp
    rw [heq, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _
      (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [Fintype.card_fin]; omega
  · have heq : leafAttachedStarPart₂ ℓ c = (fun i : Fin ℓ ↦ .inr (.inl i)) '' Set.univ := by
      ext x; rcases x with ⟨⟩ | (i | p) <;> simp
    rw [heq]; exact ncard_image_univ_fin _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))

/-- Whenever `1 + ∑ i, c i ≤ ℓ`, `leafAttachedStar ℓ c` is a `(1 + ∑ i, c i, ℓ)`-tree. -/
theorem isUnbalancedTree_leafAttachedStar {ℓ : ℕ} {c : Fin ℓ → ℕ}
    (hle : 1 + ∑ i : Fin ℓ, c i ≤ ℓ) :
    IsUnbalancedTree (leafAttachedStar ℓ c) (1 + ∑ i : Fin ℓ, c i) ℓ := by
  obtain ⟨hbip, hcov, hdisj, hc₁, hc₂⟩ := isBipartiteWith_leafAttachedStar ℓ c
  exact ⟨isTree_leafAttachedStar ℓ c, _, _, hbip, hcov, hdisj, hc₁, hc₂, hle⟩

/-- The `(ℓ, m, k)`-deranged star: an `ℓ`-star with `k` leaves attached to each of the first `m`
neighbors of the root vertex. -/
def derangedStar (ℓ m k : ℕ) :
    SimpleGraph (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) :=
  leafAttachedStar ℓ (fun i ↦ if i.1 < m then k else 0)

/-- Definitional expansion of `derangedStar`. -/
theorem derangedStar_def (ℓ m k : ℕ) :
    derangedStar ℓ m k = leafAttachedStar ℓ (fun i ↦ if i.1 < m then k else 0) := rfl

/-- Decidable adjacency instance for `derangedStar`. -/
instance instDecidableRelDerangedStarAdj (ℓ m k : ℕ) : DecidableRel (derangedStar ℓ m k).Adj :=
  instDecidableRelLeafAttachedStarAdj ℓ (fun i ↦ if i.1 < m then k else 0)

@[simp, grind =] lemma derangedStar_adj_iff (ℓ m k : ℕ)
    {x y : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))} :
    (derangedStar ℓ m k).Adj x y ↔
      (leafAttachedStar ℓ (fun i ↦ if i.1 < m then k else 0)).Adj x y := Iff.rfl

/-- Every deranged star `derangedStar ℓ m k` is a tree. -/
theorem isTree_derangedStar (ℓ m k : ℕ) : (derangedStar ℓ m k).IsTree :=
  isTree_leafAttachedStar ℓ _

/-- The root `.inl ()` of `derangedStar ℓ m k` has degree `ℓ`. -/
theorem degree_derangedStar_root (ℓ m k : ℕ) : (derangedStar ℓ m k).degree (.inl ()) = ℓ :=
  degree_leafAttachedStar_root ℓ _

/-- Any neighbor `.inr (.inl i)` of the root with `i.1 < m` has degree `k + 1`. -/
theorem degree_derangedStar_mid_of_lt {ℓ m k : ℕ} {i : Fin ℓ} (hi : i.1 < m) :
    (derangedStar ℓ m k).degree (.inr (.inl i)) = k + 1 := by
  change (leafAttachedStar ℓ (fun j ↦ if j.1 < m then k else 0)).degree (.inr (.inl i)) = k + 1
  rw [degree_leafAttachedStar_mid, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]

/-- Any neighbor `.inr (.inl i)` of the root with `m ≤ i.1` has degree `1`. -/
theorem degree_derangedStar_mid_of_le {ℓ m k : ℕ} {i : Fin ℓ} (hi : m ≤ i.1) :
    (derangedStar ℓ m k).degree (.inr (.inl i)) = 1 := by
  change (leafAttachedStar ℓ (fun j ↦ if j.1 < m then k else 0)).degree (.inr (.inl i)) = 1
  rw [degree_leafAttachedStar_mid, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_lt.mpr hi h))]

/-- Every attached leaf `.inr (.inr p)` of `derangedStar ℓ m k` has degree `1`. -/
theorem degree_derangedStar_leaf (ℓ m k : ℕ)
    (p : Σ i : Fin ℓ, Fin (if i.1 < m then k else 0)) :
    (derangedStar ℓ m k).degree (.inr (.inr p)) = 1 := degree_leafAttachedStar_leaf ℓ _ p

private lemma sum_ite_lt_fin {ℓ m k : ℕ} (hmℓ : m ≤ ℓ) :
    (∑ i : Fin ℓ, if i.1 < m then k else 0) = m * k := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  have heq : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < m) =
      Finset.univ.map (Fin.castLEEmb hmℓ) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Vertex cardinality of `derangedStar ℓ m k` when `m ≤ ℓ`: `ℓ + m * k + 1`. -/
theorem card_derangedStar {ℓ m k : ℕ} (hmℓ : m ≤ ℓ) :
    Fintype.card (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) =
      ℓ + m * k + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_sigma]
  simp_rw [Fintype.card_fin, sum_ite_lt_fin hmℓ]; omega

/-- Canonical covering bipartition of `derangedStar ℓ m k` when `m ≤ ℓ`. -/
theorem isBipartiteWith_derangedStar {ℓ m k : ℕ} (hmℓ : m ≤ ℓ) :
    (derangedStar ℓ m k).IsBipartiteWith
        (leafAttachedStarPart₁ ℓ (fun i ↦ if i.1 < m then k else 0))
        (leafAttachedStarPart₂ ℓ (fun i ↦ if i.1 < m then k else 0)) ∧
      leafAttachedStarPart₁ ℓ (fun i ↦ if i.1 < m then k else 0) ∪
        leafAttachedStarPart₂ ℓ (fun i ↦ if i.1 < m then k else 0) = Set.univ ∧
      Disjoint (leafAttachedStarPart₁ ℓ (fun i ↦ if i.1 < m then k else 0))
        (leafAttachedStarPart₂ ℓ (fun i ↦ if i.1 < m then k else 0)) ∧
      (leafAttachedStarPart₁ ℓ (fun i ↦ if i.1 < m then k else 0)).ncard = m * k + 1 ∧
      (leafAttachedStarPart₂ ℓ (fun i ↦ if i.1 < m then k else 0)).ncard = ℓ := by
  obtain ⟨hbip, hcov, hdisj, hc₁, hc₂⟩ :=
    isBipartiteWith_leafAttachedStar ℓ (fun i ↦ if i.1 < m then k else 0)
  rw [sum_ite_lt_fin hmℓ, add_comm 1 (m * k)] at hc₁
  exact ⟨hbip, hcov, hdisj, hc₁, hc₂⟩

/-- Whenever `m ≤ ℓ` and `m * k + 1 ≤ ℓ`, `derangedStar ℓ m k` is an `(m * k + 1, ℓ)`-tree. -/
theorem isUnbalancedTree_derangedStar {ℓ m k : ℕ} (hmℓ : m ≤ ℓ) (hle : m * k + 1 ≤ ℓ) :
    IsUnbalancedTree (derangedStar ℓ m k) (m * k + 1) ℓ := by
  obtain ⟨hbip, hcov, hdisj, hc₁, hc₂⟩ := isBipartiteWith_derangedStar (k := k) hmℓ
  exact ⟨isTree_derangedStar ℓ m k, _, _, hbip, hcov, hdisj, hc₁, hc₂, hle⟩

/-- The tree `T(ℓ, m, k, s)` obtained by joining the root `some (.inl (.inl ()))` of
`derangedStar ℓ m k` and the root `some (.inr (.inl ()))` of an `s`-star through a fresh bridge
vertex `none`. -/
def doubleStarPathTree (ℓ m k s : ℕ) :
    SimpleGraph (Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
      (Unit ⊕ Fin s))) where
  Adj
    | none, some (.inl x) | some (.inl x), none => x = .inl ()
    | none, some (.inr y) | some (.inr y), none => y = .inl ()
    | some (.inl x), some (.inl y) => (derangedStar ℓ m k).Adj x y
    | some (.inr x), some (.inr y) => (starGraph (.inl () : Unit ⊕ Fin s)).Adj x y
    | _, _ => False
  symm.symm
    | none, some (.inl _) | some (.inl _), none | none, some (.inr _) | some (.inr _), none => id
    | some (.inl _), some (.inl _) => fun h ↦ (derangedStar ℓ m k).adj_symm h
    | some (.inr _), some (.inr _) => fun h ↦ (starGraph (.inl () : Unit ⊕ Fin s)).adj_symm h
    | none, none | some (.inl _), some (.inr _) | some (.inr _), some (.inl _) => id
  loopless.irrefl
    | none => False.elim
    | some (.inl x) => (derangedStar ℓ m k).loopless.irrefl x
    | some (.inr x) => (starGraph (.inl () : Unit ⊕ Fin s)).loopless.irrefl x

/-- Decidable adjacency instance for `doubleStarPathTree`. -/
instance instDecidableRelDoubleStarPathTreeAdj (ℓ m k s : ℕ) :
    DecidableRel (doubleStarPathTree ℓ m k s).Adj
  | none, none | some (.inl _), some (.inr _) | some (.inr _), some (.inl _) =>
      inferInstanceAs (Decidable False)
  | none, some (.inl x) | some (.inl x), none => inferInstanceAs (Decidable (x = .inl ()))
  | none, some (.inr y) | some (.inr y), none => inferInstanceAs (Decidable (y = .inl ()))
  | some (.inl x), some (.inl y) => inferInstanceAs (Decidable ((derangedStar ℓ m k).Adj x y))
  | some (.inr x), some (.inr y) =>
      inferInstanceAs (Decidable ((starGraph (.inl () : Unit ⊕ Fin s)).Adj x y))

@[grind =] lemma doubleStarPathTree_adj_none_none {ℓ m k s : ℕ} :
    (doubleStarPathTree ℓ m k s).Adj none none ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_none_inl {ℓ m k s : ℕ}
    (x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) :
    (doubleStarPathTree ℓ m k s).Adj none (some (.inl x)) ↔ x = .inl () := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inl_none {ℓ m k s : ℕ}
    (x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inl x)) none ↔ x = .inl () := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_none_inr {ℓ m k s : ℕ} (y : Unit ⊕ Fin s) :
    (doubleStarPathTree ℓ m k s).Adj none (some (.inr y)) ↔ y = .inl () := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inr_none {ℓ m k s : ℕ} (y : Unit ⊕ Fin s) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inr y)) none ↔ y = .inl () := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inl_inl {ℓ m k s : ℕ}
    (x y : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inl x)) (some (.inl y)) ↔
      (derangedStar ℓ m k).Adj x y := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inr_inr {ℓ m k s : ℕ} (x y : Unit ⊕ Fin s) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inr x)) (some (.inr y)) ↔
      (starGraph (.inl () : Unit ⊕ Fin s)).Adj x y := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inl_inr {ℓ m k s : ℕ}
    (x : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) (y : Unit ⊕ Fin s) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inl x)) (some (.inr y)) ↔ False := Iff.rfl
@[simp, grind =] lemma doubleStarPathTree_adj_inr_inl {ℓ m k s : ℕ} (x : Unit ⊕ Fin s)
    (y : Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) :
    (doubleStarPathTree ℓ m k s).Adj (some (.inr x)) (some (.inl y)) ↔ False := Iff.rfl

/-- Every `doubleStarPathTree ℓ m k s` is a tree. -/
theorem isTree_doubleStarPathTree (ℓ m k s : ℕ) : (doubleStarPathTree ℓ m k s).IsTree := by
  have hr : ∀ v, (doubleStarPathTree ℓ m k s).Reachable v none
    | none => .refl _ | some (.inl (.inl _)) | some (.inr (.inl _)) => Adj.reachable (by simp)
    | some (.inl (.inr (.inl i))) => (Adj.reachable (by simp : (doubleStarPathTree ℓ m k s).Adj
        (some (.inl (.inr (.inl i)))) (some (.inl (.inl ()))))).trans (Adj.reachable (by simp))
    | some (.inl (.inr (.inr ⟨i, j⟩))) => (Adj.reachable (by simp :
        (doubleStarPathTree ℓ m k s).Adj (some (.inl (.inr (.inr ⟨i, j⟩))))
          (some (.inl (.inr (.inl i)))))).trans ((Adj.reachable (by simp :
        (doubleStarPathTree ℓ m k s).Adj (some (.inl (.inr (.inl i))))
          (some (.inl (.inl ()))))).trans (Adj.reachable (by simp)))
    | some (.inr (.inr j)) => (Adj.reachable (by simp : (doubleStarPathTree ℓ m k s).Adj
        (some (.inr (.inr j))) (some (.inr (.inl ()))))).trans (Adj.reachable (by simp))
  refine ⟨⟨fun x y ↦ (hr x).trans (hr y).symm⟩, isAcyclic_of_forall_adj_le_eq
    (fun v ↦ match v with
      | none => (0 : ℕ) | some (.inl (.inl _)) | some (.inr (.inl _)) => 1
      | some (.inl (.inr (.inl _))) | some (.inr (.inr _)) => 2
      | some (.inl (.inr (.inr _))) => 3) ?_⟩
  intro v u w hvu hvw hfu hfw; rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;>
    rcases u with _ | ((⟨⟩ | (i₁ | p₁)) | (⟨⟩ | j₁)) <;>
    rcases w with _ | ((⟨⟩ | (i₂ | p₂)) | (⟨⟩ | j₂)) <;> simp_all

/-- The bridge vertex `none` of `doubleStarPathTree ℓ m k s` has degree `2`. -/
theorem degree_doubleStarPathTree_bridge (ℓ m k s : ℕ) :
    (doubleStarPathTree ℓ m k s).degree none = 2 := by
  have hnbr : (doubleStarPathTree ℓ m k s).neighborFinset none =
      {some (.inl (.inl ())), some (.inr (.inl ()))} := by
    ext x; rcases x with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair (by simp)]

/-- The left root `some (.inl (.inl ()))` of `doubleStarPathTree ℓ m k s` has degree `ℓ + 1`. -/
theorem degree_doubleStarPathTree_leftRoot (ℓ m k s : ℕ) :
    (doubleStarPathTree ℓ m k s).degree (some (.inl (.inl ()))) = ℓ + 1 := by
  let V := Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
    (Unit ⊕ Fin s))
  let g : Fin ℓ → V := fun i ↦ some (.inl (.inr (.inl i)))
  exact degree_eq_succ_of_neighborFinset_eq_insert_image (w₀ := (none : V)) g
    (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Option.some.inj h))))
    (fun _ h ↦ by cases h) (by ext x; rcases x with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp [g])

/-- The right root `some (.inr (.inl ()))` of `doubleStarPathTree ℓ m k s` has degree `s + 1`. -/
theorem degree_doubleStarPathTree_rightRoot (ℓ m k s : ℕ) :
    (doubleStarPathTree ℓ m k s).degree (some (.inr (.inl ()))) = s + 1 := by
  let V := Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
    (Unit ⊕ Fin s))
  let g : Fin s → V := fun j ↦ some (.inr (.inr j))
  exact degree_eq_succ_of_neighborFinset_eq_insert_image (w₀ := (none : V)) g
    (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))
    (fun _ h ↦ by cases h) (by ext x; rcases x with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp [g])

/-- A level-1 vertex `some (.inl (.inr (.inl i)))` of `doubleStarPathTree ℓ m k s` has degree
`if i.1 < m then k + 1 else 1`. -/
theorem degree_doubleStarPathTree_mid (ℓ m k s : ℕ) (i : Fin ℓ) :
    (doubleStarPathTree ℓ m k s).degree (some (.inl (.inr (.inl i)))) =
      if i.1 < m then k + 1 else 1 := by
  let V := Option ((Unit ⊕ Fin ℓ ⊕ (Σ j : Fin ℓ, Fin (if j.1 < m then k else 0))) ⊕
    (Unit ⊕ Fin s))
  let g : Fin (if i.1 < m then k else 0) → V := fun r ↦ some (.inl (.inr (.inr ⟨i, r⟩)))
  have hdeg := degree_eq_succ_of_neighborFinset_eq_insert_image
    (G := doubleStarPathTree ℓ m k s) (v := some (.inl (.inr (.inl i))))
    (w₀ := (some (.inl (.inl ())) : V)) g
    (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj
      (Option.some.inj h))))).2)
    (fun _ h ↦ by cases h) (by
      ext x; rcases x with _ | ((⟨⟩ | (i' | ⟨j, r⟩)) | (⟨⟩ | j'))
      · simp [g]
      · simp [g]
      · simp [g]
      · simp only [mem_neighborFinset, doubleStarPathTree_adj_inl_inl, derangedStar_adj_iff,
          leafAttachedStar_adj_inr_inl_inr_inr, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, g]
        refine ⟨fun h ↦ Or.inr ⟨h ▸ r, by subst h; rfl⟩, fun h ↦ ?_⟩
        rcases h with h | ⟨r', hr'⟩
        · cases h
        · exact (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj
            (Option.some.inj hr'))))).1
      · simp [g]
      · simp [g])
  rw [hdeg]; split_ifs <;> omega

/-- Every deranged-star leaf `some (.inl (.inr (.inr p)))` has degree `1`. -/
theorem degree_doubleStarPathTree_leftLeaf (ℓ m k s : ℕ)
    (p : Σ i : Fin ℓ, Fin (if i.1 < m then k else 0)) :
    (doubleStarPathTree ℓ m k s).degree (some (.inl (.inr (.inr p)))) = 1 :=
  degree_eq_one_of_neighborFinset_eq_singleton (w := some (.inl (.inr (.inl p.1))))
    (by ext x; rcases x with _ | ((⟨⟩ | (i | q)) | (⟨⟩ | j)) <;> simp [eq_comm])

/-- Every `s`-star leaf `some (.inr (.inr j))` has degree `1`. -/
theorem degree_doubleStarPathTree_rightLeaf (ℓ m k s : ℕ) (j : Fin s) :
    (doubleStarPathTree ℓ m k s).degree (some (.inr (.inr j))) = 1 :=
  degree_eq_one_of_neighborFinset_eq_singleton (w := some (.inr (.inl ())))
    (by ext x; rcases x with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j')) <;> simp [eq_comm])

/-- The union of the neighborhoods of `r₁` and `r₂` in `doubleStarPathTree ℓ m k s` has
cardinality `ℓ + s + 1`. -/
theorem card_union_neighborFinset_doubleStarPathTree_roots (ℓ m k s : ℕ) :
    ((doubleStarPathTree ℓ m k s).neighborFinset (some (.inl (.inl ()))) ∪
      (doubleStarPathTree ℓ m k s).neighborFinset (some (.inr (.inl ())))).card = ℓ + s + 1 := by
  let V := Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
    (Unit ⊕ Fin s))
  let gL : Fin ℓ → V := fun i ↦ some (.inl (.inr (.inl i)))
  let gR : Fin s → V := fun j ↦ some (.inr (.inr j))
  have hdisj : Disjoint (Finset.univ.image gL) (Finset.univ.image gR) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp h2; dsimp [gL, gR] at h; cases h
  have hunion : (doubleStarPathTree ℓ m k s).neighborFinset (some (.inl (.inl ()))) ∪
      (doubleStarPathTree ℓ m k s).neighborFinset (some (.inr (.inl ()))) =
      insert none (Finset.univ.image gL ∪ Finset.univ.image gR) := by
    ext x; rcases x with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp [gL, gR]
  rw [hunion, Finset.card_insert_of_notMem (by simp [gL, gR]),
    Finset.card_union_of_disjoint hdisj, card_image_univ_fin gL (fun _ _ h ↦
      Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Option.some.inj h)))),
    card_image_univ_fin gR (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))]

/-- Canonical first bipartition part of `doubleStarPathTree ℓ m k s`. -/
def doubleStarPathTreePart₁ (ℓ m k s : ℕ) :
    Set (Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
      (Unit ⊕ Fin s))) :=
  {v | match v with
    | some (.inl (.inl _)) | some (.inl (.inr (.inr _))) | some (.inr (.inl _)) => True
    | none | some (.inl (.inr (.inl _))) | some (.inr (.inr _)) => False}

/-- Canonical second bipartition part of `doubleStarPathTree ℓ m k s`. -/
def doubleStarPathTreePart₂ (ℓ m k s : ℕ) :
    Set (Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
      (Unit ⊕ Fin s))) :=
  {v | match v with
    | none | some (.inl (.inr (.inl _))) | some (.inr (.inr _)) => True
    | some (.inl (.inl _)) | some (.inl (.inr (.inr _))) | some (.inr (.inl _)) => False}

@[simp, grind =] lemma mem_doubleStarPathTreePart₁_iff {ℓ m k s : ℕ}
    (v : Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
      (Unit ⊕ Fin s))) :
    v ∈ doubleStarPathTreePart₁ ℓ m k s ↔ match v with
      | some (.inl (.inl _)) | some (.inl (.inr (.inr _))) | some (.inr (.inl _)) => True
      | _ => False := by rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> rfl

@[simp, grind =] lemma mem_doubleStarPathTreePart₂_iff {ℓ m k s : ℕ}
    (v : Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
      (Unit ⊕ Fin s))) :
    v ∈ doubleStarPathTreePart₂ ℓ m k s ↔ match v with
      | none | some (.inl (.inr (.inl _))) | some (.inr (.inr _)) => True
      | _ => False := by rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> rfl

/-- Canonical covering bipartition of `doubleStarPathTree ℓ m k s` when `m ≤ ℓ`. -/
theorem isBipartiteWith_doubleStarPathTree {ℓ m k s : ℕ} (hmℓ : m ≤ ℓ) :
    (doubleStarPathTree ℓ m k s).IsBipartiteWith
        (doubleStarPathTreePart₁ ℓ m k s) (doubleStarPathTreePart₂ ℓ m k s) ∧
      doubleStarPathTreePart₁ ℓ m k s ∪ doubleStarPathTreePart₂ ℓ m k s = Set.univ ∧
      Disjoint (doubleStarPathTreePart₁ ℓ m k s) (doubleStarPathTreePart₂ ℓ m k s) ∧
      (doubleStarPathTreePart₁ ℓ m k s).ncard = m * k + 2 ∧
      (doubleStarPathTreePart₂ ℓ m k s).ncard = ℓ + s + 1 := by
  let V := Option ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕
    (Unit ⊕ Fin s))
  have hdisj : Disjoint (doubleStarPathTreePart₁ ℓ m k s) (doubleStarPathTreePart₂ ℓ m k s) :=
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp_all
  refine ⟨⟨hdisj, fun {u v} huv ↦ by rcases u with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;>
      rcases v with _ | ((⟨⟩ | (i' | p')) | (⟨⟩ | j')) <;> simp_all⟩,
    by ext v; rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp, hdisj, ?_, ?_⟩
  · let S : Set V := (fun p : Σ i : Fin ℓ, Fin (if i.1 < m then k else 0) ↦
      some (.inl (.inr (.inr p)))) '' Set.univ
    have heq : doubleStarPathTreePart₁ ℓ m k s =
        insert (some (.inl (.inl ()))) (insert (some (.inr (.inl ()))) S) := by
      ext v; rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp [S]
    have hcS : S.ncard = m * k := by
      rw [Set.ncard_image_of_injective _ (fun _ _ h ↦
        Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Option.some.inj h)))),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [Fintype.card_fin]; exact sum_ite_lt_fin hmℓ
    rw [heq, Set.ncard_insert_of_notMem (by simp [S]),
      Set.ncard_insert_of_notMem (by simp [S]), hcS]
  · let SL : Set V := (fun i : Fin ℓ ↦ some (.inl (.inr (.inl i)))) '' Set.univ
    let SR : Set V := (fun j : Fin s ↦ some (.inr (.inr j))) '' Set.univ
    have heq : doubleStarPathTreePart₂ ℓ m k s = insert none (SL ∪ SR) := by
      ext v; rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j)) <;> simp [SL, SR]
    have hdisjLR : Disjoint SL SR := Set.disjoint_left.mpr fun x ⟨i, _, h1⟩ ⟨j, _, h2⟩ ↦ by
      rw [← h1] at h2; cases h2
    rw [heq, Set.ncard_insert_of_notMem (by simp [SL, SR]),
      Set.ncard_union_eq hdisjLR (Set.toFinite _) (Set.toFinite _),
      ncard_image_univ_fin _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inl.inj
        (Option.some.inj h)))),
      ncard_image_univ_fin _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Option.some.inj h)))]

/-- Whenever `m ≤ ℓ` and `m * k + 2 ≤ ℓ + s + 1`, `doubleStarPathTree ℓ m k s` is an
`(m * k + 2, ℓ + s + 1)`-tree. -/
theorem isUnbalancedTree_doubleStarPathTree {ℓ m k s : ℕ} (hmℓ : m ≤ ℓ)
    (hle : m * k + 2 ≤ ℓ + s + 1) :
    IsUnbalancedTree (doubleStarPathTree ℓ m k s) (m * k + 2) (ℓ + s + 1) := by
  obtain ⟨hbip, hcov, hdisj, hc₁, hc₂⟩ := isBipartiteWith_doubleStarPathTree (k := k) (s := s) hmℓ
  exact ⟨isTree_doubleStarPathTree ℓ m k s, _, _, hbip, hcov, hdisj, hc₁, hc₂, hle⟩

private lemma max_base_le_maxDegree_doubleStarPathTree (ℓ m k s : ℕ) :
    max (max (ℓ + 1) (s + 1)) 2 ≤ (doubleStarPathTree ℓ m k s).maxDegree := by
  have h1 := (doubleStarPathTree ℓ m k s).degree_le_maxDegree (some (.inl (.inl ())))
  have h2 := (doubleStarPathTree ℓ m k s).degree_le_maxDegree (some (.inr (.inl ())))
  have h3 := (doubleStarPathTree ℓ m k s).degree_le_maxDegree none
  rw [degree_doubleStarPathTree_leftRoot] at h1
  rw [degree_doubleStarPathTree_rightRoot] at h2
  rw [degree_doubleStarPathTree_bridge] at h3; omega

/-- Unconditional upper bound on the maximum degree of `doubleStarPathTree ℓ m k s`:
`maxDegree ≤ max (max (ℓ + 1) (s + 1)) (max (k + 1) 2)`. -/
theorem maxDegree_doubleStarPathTree_le (ℓ m k s : ℕ) :
    (doubleStarPathTree ℓ m k s).maxDegree ≤ max (max (ℓ + 1) (s + 1)) (max (k + 1) 2) := by
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j))
  · rw [degree_doubleStarPathTree_bridge]; omega
  · rw [degree_doubleStarPathTree_leftRoot]; omega
  · rw [degree_doubleStarPathTree_mid]; split_ifs <;> omega
  · rw [degree_doubleStarPathTree_leftLeaf]; omega
  · rw [degree_doubleStarPathTree_rightRoot]; omega
  · rw [degree_doubleStarPathTree_rightLeaf]; omega

/-- Exact maximum degree of `doubleStarPathTree ℓ m k s` when `1 ≤ m` and `m ≤ ℓ`:
`max (max (ℓ + 1) (s + 1)) (max (k + 1) 2)`. -/
theorem maxDegree_doubleStarPathTree {ℓ m k s : ℕ} (hm : 1 ≤ m) (hmℓ : m ≤ ℓ) :
    (doubleStarPathTree ℓ m k s).maxDegree = max (max (ℓ + 1) (s + 1)) (max (k + 1) 2) := by
  refine le_antisymm (maxDegree_doubleStarPathTree_le ℓ m k s) ?_
  have hbase := max_base_le_maxDegree_doubleStarPathTree ℓ m k s
  let i₀ : Fin ℓ := ⟨0, Nat.lt_of_lt_of_le hm hmℓ⟩; have hi₀ : i₀.1 < m := hm
  have hdeg := (doubleStarPathTree ℓ m k s).degree_le_maxDegree (some (.inl (.inr (.inl i₀))))
  rw [degree_doubleStarPathTree_mid, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi₀))] at hdeg
  omega

/-- Exact maximum degree of `doubleStarPathTree ℓ m k s` when `m = 0 ∨ k = 0`:
`max (max (ℓ + 1) (s + 1)) 2`. -/
theorem maxDegree_doubleStarPathTree_of_zero {ℓ m k s : ℕ} (hz : m = 0 ∨ k = 0) :
    (doubleStarPathTree ℓ m k s).maxDegree = max (max (ℓ + 1) (s + 1)) 2 := by
  refine le_antisymm ?_ (max_base_le_maxDegree_doubleStarPathTree ℓ m k s)
  refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  rcases v with _ | ((⟨⟩ | (i | p)) | (⟨⟩ | j))
  · rw [degree_doubleStarPathTree_bridge]; omega
  · rw [degree_doubleStarPathTree_leftRoot]; omega
  · rw [degree_doubleStarPathTree_mid]; rcases hz with rfl | rfl <;> [simp; split_ifs <;> omega]
  · rw [degree_doubleStarPathTree_leftLeaf]; omega
  · rw [degree_doubleStarPathTree_rightRoot]; omega
  · rw [degree_doubleStarPathTree_rightLeaf]; omega

end TreeFamilies

end Papers.arxiv_2606_11410
