module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongtang Shi, "A cubic
   refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs",
   arXiv:2606.08401, https://arxiv.org/abs/2606.08401. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.HamiltonConnected

/-!
# Fixed-Threshold Vertex-Cut Decomposition

This module formalizes Lemma 3.1 (`lem:decomp`) of Ai and Shi (`arXiv:2606.08401`): any finite
undirected graph $G$ with $\alpha(G) \le a$ and any threshold $B \in \mathbb{N}$ admit a separator
set $S \subseteq V(G)$ and vertex-disjoint nonempty induced subgraphs $F_1, \dots, F_t$ covering
$V(G) \setminus S$ such that $t \le a$, $\sum_{i=1}^t \alpha(F_i) \le a$, $|S| \le (t - 1)B$,
and every $F_i$ is either complete or satisfies $\kappa(F_i) > B$.

We also provide the direct specialization to the $2$-cycle graph $G(D)$ of a finite digraph $D$.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_08401

open Finset

private theorem indepNum_pos_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.indepNum := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : G.IsIndepSet (({v} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  simpa using h1.card_le_indepNum

private theorem indepNum_induce_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.induce ((Finset.univ : Finset V) : Set V)).indepNum = G.indepNum := by
  classical
  have hle₁ : (G.induce ((Finset.univ : Finset V) : Set V)).indepNum ≤ G.indepNum := by
    obtain ⟨I, hI⟩ :=
      (G.induce ((Finset.univ : Finset V) : Set V)).exists_isNIndepSet_indepNum
    let emb : {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} ↪ V :=
      ⟨Subtype.val, Subtype.val_injective⟩
    have hindep : G.IsIndepSet ((I.map emb : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      have hne : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
      exact hI.isIndepSet hx' hy' hne
    simpa [Finset.card_map, hI.card_eq] using hindep.card_le_indepNum
  have hle₂ : G.indepNum ≤ (G.induce ((Finset.univ : Finset V) : Set V)).indepNum := by
    obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    let emb : V ↪ {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} :=
      ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, fun _ _ h ↦ by simpa using h⟩
    have hindep :
        (G.induce ((Finset.univ : Finset V) : Set V)).IsIndepSet ((I.map emb : Finset _) : Set _) :=
      by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      have hne : x' ≠ y' := fun h ↦ hxy (congrArg emb h)
      exact hI.isIndepSet hx' hy' hne
    simpa [Finset.card_map, hI.card_eq] using hindep.card_le_indepNum
  exact le_antisymm hle₁ hle₂

private theorem indepNum_add_indepNum_le_of_no_edges {V : Type*} {G : SimpleGraph V}
    {U U₁ U₂ : Finset V} (hU₁ : U₁ ⊆ U) (hU₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hno : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v) :
    (G.induce (U₁ : Set V)).indepNum + (G.induce (U₂ : Set V)).indepNum ≤
      (G.induce (U : Set V)).indepNum := by
  classical
  obtain ⟨I₁, hI₁⟩ := (G.induce (U₁ : Set V)).exists_isNIndepSet_indepNum
  obtain ⟨I₂, hI₂⟩ := (G.induce (U₂ : Set V)).exists_isNIndepSet_indepNum
  let f₁ : {v : V // v ∈ (U₁ : Set V)} ↪ {v : V // v ∈ (U : Set V)} :=
    ⟨fun x ↦ ⟨x.1, hU₁ x.2⟩, fun a b h ↦ by
      cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h⟩
  let f₂ : {v : V // v ∈ (U₂ : Set V)} ↪ {v : V // v ∈ (U : Set V)} :=
    ⟨fun x ↦ ⟨x.1, hU₂ x.2⟩, fun a b h ↦ by
      cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h⟩
  let J₁ := I₁.map f₁
  let J₂ := I₂.map f₂
  have hdisjJ : Disjoint J₁ J₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [J₁, J₂, Finset.mem_map] at hx₁ hx₂
    obtain ⟨a, _, rfl⟩ := hx₁
    obtain ⟨b, _, hb⟩ := hx₂
    have hval : b.1 = a.1 := by simpa [f₁, f₂] using hb
    exact Finset.disjoint_left.mp hdisj a.2 (hval ▸ b.2)
  have hcard : (J₁ ∪ J₂).card =
      (G.induce (U₁ : Set V)).indepNum + (G.induce (U₂ : Set V)).indepNum := by
    rw [Finset.card_union_of_disjoint hdisjJ, Finset.card_map, Finset.card_map,
      hI₁.card_eq, hI₂.card_eq]
  have hindep : (G.induce (U : Set V)).IsIndepSet ((J₁ ∪ J₂ : Finset _) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, J₁, J₂, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have hab : a ≠ b := fun h ↦ hxy (congrArg f₁ h)
      exact hI₁.isIndepSet ha hb hab
    · exact hno a.1 a.2 b.1 b.2
    · exact fun hadj ↦ hno b.1 b.2 a.1 a.2 hadj.symm
    · have hab : a ≠ b := fun h ↦ hxy (congrArg f₂ h)
      exact hI₂.isIndepSet ha hb hab
  rw [← hcard]
  exact hindep.card_le_indepNum

private theorem sum_finSumFinEquiv {α : Type*} [AddCommMonoid α] {t₁ t₂ : ℕ}
    (f : Fin t₁ → α) (g : Fin t₂ → α) :
    (∑ i : Fin (t₁ + t₂), Sum.elim f g (finSumFinEquiv.symm i)) =
      (∑ i₁ : Fin t₁, f i₁) + (∑ i₂ : Fin t₂, g i₂) := by
  calc
    (∑ i : Fin (t₁ + t₂), Sum.elim f g (finSumFinEquiv.symm i)) =
        ∑ x : Fin t₁ ⊕ Fin t₂, Sum.elim f g x :=
      Fintype.sum_equiv finSumFinEquiv.symm _ _ fun _ ↦ rfl
    _ = (∑ i₁ : Fin t₁, f i₁) + (∑ i₂ : Fin t₂, g i₂) := Fintype.sum_sum_type _

private theorem combine_decompositions {V : Type*} {G : SimpleGraph V} {B : ℕ}
    {U R U₁ U₂ S₁ S₂ : Finset V} {t₁ t₂ : ℕ} {P₁ : Fin t₁ → Finset V} {P₂ : Fin t₂ → Finset V}
    (hR_sub : R ⊆ U) (hU₁_sub : U₁ ⊆ U) (hU₂_sub : U₂ ⊆ U) (hR_card : R.card ≤ B)
    (hdisjR₁ : Disjoint R U₁) (hdisjR₂ : Disjoint R U₂) (hdisj₁₂ : Disjoint U₁ U₂)
    (hcover : ∀ v ∈ U, v ∈ R ∨ v ∈ U₁ ∨ v ∈ U₂) (hno : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v)
    (hS₁_sub : S₁ ⊆ U₁) (hP₁_sub : ∀ i, P₁ i ⊆ U₁) (hP₁_ne : ∀ i, (P₁ i).Nonempty)
    (hP₁_pw : Pairwise fun i j ↦ Disjoint (P₁ i) (P₁ j)) (hP₁_disj : ∀ i, Disjoint (P₁ i) S₁)
    (hcov₁ : ∀ v ∈ U₁, v ∈ S₁ ∨ ∃ i, v ∈ P₁ i) (ht₁ : 1 ≤ t₁)
    (hsum₁ : (∑ i : Fin t₁, (G.induce (P₁ i : Set V)).indepNum) ≤ (G.induce (U₁ : Set V)).indepNum)
    (hS₁_card : S₁.card ≤ (t₁ - 1) * B)
    (hgood₁ : ∀ i : Fin t₁, G.induce (P₁ i : Set V) = ⊤ ∨
      (B : ℕ∞) < (G.induce (P₁ i : Set V)).vertexConnectivity)
    (hS₂_sub : S₂ ⊆ U₂) (hP₂_sub : ∀ i, P₂ i ⊆ U₂) (hP₂_ne : ∀ i, (P₂ i).Nonempty)
    (hP₂_pw : Pairwise fun i j ↦ Disjoint (P₂ i) (P₂ j)) (hP₂_disj : ∀ i, Disjoint (P₂ i) S₂)
    (hcov₂ : ∀ v ∈ U₂, v ∈ S₂ ∨ ∃ i, v ∈ P₂ i) (ht₂ : 1 ≤ t₂)
    (hsum₂ : (∑ i : Fin t₂, (G.induce (P₂ i : Set V)).indepNum) ≤ (G.induce (U₂ : Set V)).indepNum)
    (hS₂_card : S₂.card ≤ (t₂ - 1) * B)
    (hgood₂ : ∀ i : Fin t₂, G.induce (P₂ i : Set V) = ⊤ ∨
      (B : ℕ∞) < (G.induce (P₂ i : Set V)).vertexConnectivity) :
    ∃ (S : Finset V) (t : ℕ) (P : Fin t → Finset V),
      S ⊆ U ∧
      (∀ i, P i ⊆ U) ∧
      (∀ i, (P i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ i, Disjoint (P i) S) ∧
      (∀ v ∈ U, v ∈ S ∨ ∃ i, v ∈ P i) ∧
      1 ≤ t ∧
      (∑ i : Fin t, (G.induce (P i : Set V)).indepNum) ≤ (G.induce (U : Set V)).indepNum ∧
      S.card ≤ (t - 1) * B ∧
      ∀ i : Fin t,
        G.induce (P i : Set V) = ⊤ ∨
          (B : ℕ∞) < (G.induce (P i : Set V)).vertexConnectivity := by
  classical
  let S : Finset V := R ∪ S₁ ∪ S₂
  let P : Fin (t₁ + t₂) → Finset V := fun i ↦ Sum.elim P₁ P₂ (finSumFinEquiv.symm i)
  refine ⟨S, t₁ + t₂, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      (Finset.union_subset hR_sub (hS₁_sub.trans hU₁_sub)) (hS₂_sub.trans hU₂_sub)
  · intro i
    cases h : finSumFinEquiv.symm i with
    | inl i₁ => simpa only [P, h, Sum.elim_inl] using (hP₁_sub i₁).trans hU₁_sub
    | inr i₂ => simpa only [P, h, Sum.elim_inr] using (hP₂_sub i₂).trans hU₂_sub
  · intro i
    cases h : finSumFinEquiv.symm i with
    | inl i₁ => simpa only [P, h, Sum.elim_inl] using hP₁_ne i₁
    | inr i₂ => simpa only [P, h, Sum.elim_inr] using hP₂_ne i₂
  · intro i j hij
    have hij' : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
      fun h ↦ hij (finSumFinEquiv.symm.injective h)
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ =>
        have hne₁ : i₁ ≠ j₁ := fun h ↦ hij' (by rw [hi, hj, h])
        simpa only [P, hi, hj, Sum.elim_inl] using hP₁_pw hne₁
      | inr j₂ =>
        simpa only [P, hi, hj, Sum.elim_inl, Sum.elim_inr] using
          hdisj₁₂.mono (hP₁_sub i₁) (hP₂_sub j₂)
    | inr i₂ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ =>
        simpa only [P, hi, hj, Sum.elim_inl, Sum.elim_inr] using
          hdisj₁₂.symm.mono (hP₂_sub i₂) (hP₁_sub j₁)
      | inr j₂ =>
        have hne₂ : i₂ ≠ j₂ := fun h ↦ hij' (by rw [hi, hj, h])
        simpa only [P, hi, hj, Sum.elim_inr] using hP₂_pw hne₂
  · intro i
    cases h : finSumFinEquiv.symm i with
    | inl i₁ =>
      simp only [P, h, Sum.elim_inl, S]
      refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hdisjR₁.symm.mono_left (hP₁_sub i₁)
      · exact hP₁_disj i₁
      · exact hdisj₁₂.mono (hP₁_sub i₁) hS₂_sub
    | inr i₂ =>
      simp only [P, h, Sum.elim_inr, S]
      refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hdisjR₂.symm.mono_left (hP₂_sub i₂)
      · exact hdisj₁₂.symm.mono (hP₂_sub i₂) hS₁_sub
      · exact hP₂_disj i₂
  · intro v hv
    rcases hcover v hv with hvR | hv₁ | hv₂
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hvR))
    · rcases hcov₁ v hv₁ with hvS₁ | ⟨i₁, hi₁⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hvS₁))
      · refine Or.inr ⟨finSumFinEquiv (Sum.inl i₁), ?_⟩
        simpa only [P, Equiv.symm_apply_apply, Sum.elim_inl] using hi₁
    · rcases hcov₂ v hv₂ with hvS₂ | ⟨i₂, hi₂⟩
      · exact Or.inl (Finset.mem_union_right _ hvS₂)
      · refine Or.inr ⟨finSumFinEquiv (Sum.inr i₂), ?_⟩
        simpa only [P, Equiv.symm_apply_apply, Sum.elim_inr] using hi₂
  · omega
  · have hterm : ∀ i : Fin (t₁ + t₂),
        (G.induce (P i : Set V)).indepNum =
          Sum.elim (fun i₁ ↦ (G.induce (P₁ i₁ : Set V)).indepNum)
            (fun i₂ ↦ (G.induce (P₂ i₂ : Set V)).indepNum) (finSumFinEquiv.symm i) := by
      intro i
      change (G.induce ((Sum.elim P₁ P₂ (finSumFinEquiv.symm i) : Finset V) : Set V)).indepNum = _
      cases finSumFinEquiv.symm i <;> rfl
    have hsplit :
        (∑ i : Fin (t₁ + t₂), (G.induce (P i : Set V)).indepNum) =
          (∑ i₁ : Fin t₁, (G.induce (P₁ i₁ : Set V)).indepNum) +
          (∑ i₂ : Fin t₂, (G.induce (P₂ i₂ : Set V)).indepNum) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      exact sum_finSumFinEquiv _ _
    rw [hsplit]
    exact (Nat.add_le_add hsum₁ hsum₂).trans
      (indepNum_add_indepNum_le_of_no_edges hU₁_sub hU₂_sub hdisj₁₂ hno)
  · have hcardS : S.card ≤ R.card + S₁.card + S₂.card := by
      calc (R ∪ S₁ ∪ S₂).card ≤ (R ∪ S₁).card + S₂.card := Finset.card_union_le _ _
        _ ≤ R.card + S₁.card + S₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcoeff : 1 + (t₁ - 1) + (t₂ - 1) = t₁ + t₂ - 1 := by omega
    calc S.card ≤ R.card + S₁.card + S₂.card := hcardS
      _ ≤ B + (t₁ - 1) * B + (t₂ - 1) * B :=
        Nat.add_le_add (Nat.add_le_add hR_card hS₁_card) hS₂_card
      _ = 1 * B + (t₁ - 1) * B + (t₂ - 1) * B := by rw [one_mul]
      _ = (1 + (t₁ - 1) + (t₂ - 1)) * B := by rw [add_mul, add_mul]
      _ = (t₁ + t₂ - 1) * B := by rw [hcoeff]
  · intro i
    change G.induce ((Sum.elim P₁ P₂ (finSumFinEquiv.symm i) : Finset V) : Set V) = ⊤ ∨
      (B : ℕ∞) <
        (G.induce ((Sum.elim P₁ P₂ (finSumFinEquiv.symm i) : Finset V) : Set V)).vertexConnectivity
    cases finSumFinEquiv.symm i with
    | inl i₁ => exact hgood₁ i₁
    | inr i₂ => exact hgood₂ i₂

private theorem fixed_threshold_decomposition_finset {V : Type*} {G : SimpleGraph V} {B : ℕ}
    (U : Finset V) (hU : U.Nonempty) :
    ∃ (S : Finset V) (t : ℕ) (P : Fin t → Finset V),
      S ⊆ U ∧
      (∀ i, P i ⊆ U) ∧
      (∀ i, (P i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ i, Disjoint (P i) S) ∧
      (∀ v ∈ U, v ∈ S ∨ ∃ i, v ∈ P i) ∧
      1 ≤ t ∧
      (∑ i : Fin t, (G.induce (P i : Set V)).indepNum) ≤ (G.induce (U : Set V)).indepNum ∧
      S.card ≤ (t - 1) * B ∧
      ∀ i : Fin t,
        G.induce (P i : Set V) = ⊤ ∨
          (B : ℕ∞) < (G.induce (P i : Set V)).vertexConnectivity := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    classical
    by_cases hgood :
        G.induce (U : Set V) = ⊤ ∨ (B : ℕ∞) < (G.induce (U : Set V)).vertexConnectivity
    · refine ⟨∅, 1, fun _ ↦ U, Finset.empty_subset U, fun _ ↦ Subset.rfl, fun _ ↦ hU, ?_, ?_,
        ?_, le_rfl, ?_, ?_, fun _ ↦ hgood⟩
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
      · intro _
        exact Finset.disjoint_empty_right U
      · intro v hv
        exact Or.inr ⟨0, hv⟩
      · simp
      · simp
    · push Not at hgood
      obtain ⟨hne, hκ⟩ := hgood
      obtain ⟨R', U₁', U₂', hR'card, hU₁'ne, hU₂'ne, hdisjR₁', hdisjR₂', hdisj₁₂',
        hcover', hno'⟩ :=
        SimpleGraph.exists_vertexCut_of_ne_top_of_vertexConnectivity_le hne hκ
      let emb : {v : V // v ∈ (U : Set V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let R : Finset V := R'.map emb
      let U₁ : Finset V := U₁'.map emb
      let U₂ : Finset V := U₂'.map emb
      have hR_sub : R ⊆ U := fun _ hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
      have hU₁_sub : U₁ ⊆ U := fun _ hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
      have hU₂_sub : U₂ ⊆ U := fun _ hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
      have hR_card : R.card ≤ B := by simpa only [R, Finset.card_map] using hR'card
      have hU₁_ne : U₁.Nonempty := hU₁'ne.map
      have hU₂_ne : U₂.Nonempty := hU₂'ne.map
      have hdisj_map : ∀ {A B' : Finset {v : V // v ∈ (U : Set V)}},
          Disjoint A B' → Disjoint (A.map emb) (B'.map emb) := by
        intro A B' hAB
        rw [Finset.disjoint_left]
        intro v hvA hvB
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hvA
        obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hvB
        exact Finset.disjoint_left.mp hAB ha (emb.injective hba ▸ hb)
      have hdisjR₁ : Disjoint R U₁ := hdisj_map hdisjR₁'
      have hdisjR₂ : Disjoint R U₂ := hdisj_map hdisjR₂'
      have hdisj₁₂ : Disjoint U₁ U₂ := hdisj_map hdisj₁₂'
      have hcover : ∀ v ∈ U, v ∈ R ∨ v ∈ U₁ ∨ v ∈ U₂ := by
        intro v hv
        have hmem : (⟨v, hv⟩ : {x : V // x ∈ (U : Set V)}) ∈ R' ∪ U₁' ∪ U₂' := by
          rw [hcover']
          exact Finset.mem_univ _
        simp only [Finset.mem_union] at hmem
        rcases hmem with (h | h) | h
        · exact Or.inl (Finset.mem_map.mpr ⟨⟨v, hv⟩, h, rfl⟩)
        · exact Or.inr (Or.inl (Finset.mem_map.mpr ⟨⟨v, hv⟩, h, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_map.mpr ⟨⟨v, hv⟩, h, rfl⟩))
      have hno : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.Adj u v := by
        intro u hu v hv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        exact hno' u' hu' v' hv'
      have hsum_le : U₁.card + U₂.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hdisj₁₂]
        exact Finset.card_le_card (Finset.union_subset hU₁_sub hU₂_sub)
      have hU₁_lt : U₁.card < n := by
        have hpos : 0 < U₂.card := hU₂_ne.card_pos
        omega
      have hU₂_lt : U₂.card < n := by
        have hpos : 0 < U₁.card := hU₁_ne.card_pos
        omega
      obtain ⟨S₁, t₁, P₁, hS₁_sub, hP₁_sub, hP₁_ne, hP₁_pw, hP₁_disj, hcov₁, ht₁, hsum₁,
        hS₁_card, hgood₁⟩ := ih U₁.card hU₁_lt U₁ hU₁_ne rfl
      obtain ⟨S₂, t₂, P₂, hS₂_sub, hP₂_sub, hP₂_ne, hP₂_pw, hP₂_disj, hcov₂, ht₂, hsum₂,
        hS₂_card, hgood₂⟩ := ih U₂.card hU₂_lt U₂ hU₂_ne rfl
      exact combine_decompositions hR_sub hU₁_sub hU₂_sub hR_card hdisjR₁ hdisjR₂ hdisj₁₂
        hcover hno hS₁_sub hP₁_sub hP₁_ne hP₁_pw hP₁_disj hcov₁ ht₁ hsum₁ hS₁_card hgood₁
        hS₂_sub hP₂_sub hP₂_ne hP₂_pw hP₂_disj hcov₂ ht₂ hsum₂ hS₂_card hgood₂

/-- Every finite simple graph `G` with independence number at most `a` and any threshold `B`
admits a separator set `S` and pairwise disjoint nonempty induced subgraphs `P i` covering the
complement of `S`, with `t ≤ a`, sum of independence numbers at most `a`, `S.card ≤ (t - 1) * B`,
and each piece either complete or having vertex-connectivity strictly greater than `B`. -/
theorem lemma_3_1_fixed_threshold_decomposition
    {V : Type*} [Finite V] {G : SimpleGraph V} {a B : ℕ}
    (hα : G.indepNum ≤ a) :
    ∃ (S : Finset V) (t : ℕ) (P : Fin t → Finset V),
      (∀ i, (P i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ i, Disjoint (P i) S) ∧
      (∀ v : V, v ∈ S ∨ ∃ i, v ∈ P i) ∧
      (Nonempty V → 1 ≤ t) ∧
      t ≤ a ∧
      (∑ i : Fin t, (G.induce (P i : Set V)).indepNum) ≤ a ∧
      S.card ≤ (t - 1) * B ∧
      ∀ i : Fin t,
        G.induce (P i : Set V) = ⊤ ∨
          (B : ℕ∞) < (G.induce (P i : Set V)).vertexConnectivity := by
  by_cases hne : Nonempty V
  · have := Fintype.ofFinite V
    obtain ⟨S, t, P, _, _, hP_ne, hP_pw, hP_disj, hcov, ht, hsum, hScard, hgood⟩ :=
      fixed_threshold_decomposition_finset (G := G) (B := B)
        (U := (Finset.univ : Finset V)) Finset.univ_nonempty
    have hsum_le_a : (∑ i : Fin t, (G.induce (P i : Set V)).indepNum) ≤ a := by
      rw [indepNum_induce_univ] at hsum
      exact hsum.trans hα
    have ht_le_a : t ≤ a := by
      have hones : t ≤ ∑ i : Fin t, (G.induce (P i : Set V)).indepNum := by
        calc t = ∑ _ : Fin t, 1 := by simp
          _ ≤ ∑ i : Fin t, (G.induce (P i : Set V)).indepNum := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨v, hv⟩ := hP_ne i
            have : Nonempty {x : V // x ∈ (P i : Set V)} := ⟨⟨v, hv⟩⟩
            exact indepNum_pos_of_nonempty (G.induce (P i : Set V))
      exact hones.trans hsum_le_a
    exact ⟨S, t, P, hP_ne, hP_pw, hP_disj, fun v ↦ hcov v (Finset.mem_univ v),
      fun _ ↦ ht, ht_le_a, hsum_le_a, hScard, hgood⟩
  · refine ⟨∅, 0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun v ↦ False.elim (hne ⟨v⟩), fun h ↦ False.elim (hne h), Nat.zero_le a, by simp,
      by simp, fun i ↦ i.elim0⟩

/-- Specialization of the fixed-threshold decomposition to the $2$-cycle graph of a finite digraph
`D` with `D.alphaTwo ≤ a`, expressing the independence-number sum and connectivity bounds in
digraph terms. -/
theorem exists_decomposition_two_cycle_graph
    {V : Type*} [Finite V] {D : Digraph V} {a B : ℕ}
    (hα : D.alphaTwo ≤ a) :
    ∃ (S : Finset V) (t : ℕ) (P : Fin t → Finset V),
      (∀ i, (P i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (∀ i, Disjoint (P i) S) ∧
      (∀ v : V, v ∈ S ∨ ∃ i, v ∈ P i) ∧
      (Nonempty V → 1 ≤ t) ∧
      t ≤ a ∧
      (∑ i : Fin t, (D.induce (P i : Set V)).alphaTwo) ≤ a ∧
      S.card ≤ (t - 1) * B ∧
      ∀ i : Fin t,
        D.toSimpleGraphStrict.induce (P i : Set V) = ⊤ ∨
          (B : ℕ∞) <
            TauCeti.vertexStrongConnectivity
              (D.toSimpleGraphStrict.induce (P i : Set V)).toDigraph.AdjHom := by
  rw [Digraph.alphaTwo_def] at hα
  obtain ⟨S, t, P, hP_ne, hP_pw, hP_disj, hcov, ht, ht_le, hsum, hScard, hgood⟩ :=
    lemma_3_1_fixed_threshold_decomposition (G := D.toSimpleGraphStrict) (B := B) hα
  refine ⟨S, t, P, hP_ne, hP_pw, hP_disj, hcov, ht, ht_le, ?_, hScard, ?_⟩
  · simpa only [Digraph.alphaTwo_induce] using hsum
  · intro i
    simpa only [SimpleGraph.vertexStrongConnectivity_toDigraph] using hgood i

end Papers.arxiv_2606_08401
