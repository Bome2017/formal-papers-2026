/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Preliminaries

/-!
# Equality Characterization for Kelmans Shift Sequences (Lemma 3.5)

This module proves Lemma 3.5 (`lemma-equality-shift`, `Main.tex:223-246`) of Guo, Pan, Li, and
Chen, *Signless Laplacian spectral conditions for rainbow matchings in a collection of bipartite
graphs* (`arXiv:2608.26712`, v2), under standard Lean axioms: if a graph `G'` obtained from `G` by
a finite sequence of Kelmans shifts has a unique nontrivial connected component and satisfies
`0 < q(G) = q(G')`, then `G ≃g G'`.
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix
open scoped Papers.arxiv_2608_26712

public section

/-- A finite sequence of Kelmans / $(x, y)$-shifts does not decrease the signless Laplacian
spectral radius. -/
theorem reflTransGen_kelmansShiftStep_signlessLapSpectralRadius_le {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hseq : Relation.ReflTransGen KelmansShiftStep G G') :
    G.signlessLapSpectralRadius ≤ G'.signlessLapSpectralRadius := by
  classical
  suffices h : ∀ {A B : SimpleGraph V}, Relation.ReflTransGen KelmansShiftStep A B →
      ∀ [DecidableRel A.Adj] [DecidableRel B.Adj],
        A.signlessLapSpectralRadius ≤ B.signlessLapSpectralRadius from h hseq
  intro A B hAB
  induction hAB using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _
    exact le_of_eq (SimpleGraph.signlessLapSpectralRadius_congr _ _)
  | head hstep _ ih =>
    intro _ _
    cases hstep with
    | shift _ => exact (signlessLapSpectralRadius_le_kelmans _ _ _).trans ih

private theorem signlessLapSpectralRadius_sum_bot_left {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph W)).Adj] :
    (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius = G.signlessLapSpectralRadius := by
  classical
  have hge :
      G.signlessLapSpectralRadius ≤ (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius := by
    let f : G →g G ⊕g (⊥ : SimpleGraph W) :=
      { toFun := Sum.inl
        map_rel' := fun h ↦ by simpa [SimpleGraph.sum_adj_inl] using h }
    exact SimpleGraph.Hom.signlessLapSpectralRadius_le_of_injective f Sum.inl_injective
  have hle :
      (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
    rcases isEmpty_or_nonempty (V ⊕ W) with hE | hNE
    · rw [SimpleGraph.signlessLapSpectralRadius_isEmpty]
      exact SimpleGraph.signlessLapSpectralRadius_nonneg G
    · obtain ⟨v, _, hv_norm, hv_eig⟩ :=
        SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
          (G ⊕g (⊥ : SimpleGraph W))
      let v₁ : V → ℝ := fun x ↦ v (.inl x)
      have hquad : v ⬝ᵥ ((G ⊕g (⊥ : SimpleGraph W)).signlessLapMatrix ℝ *ᵥ v) =
          v₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v₁) := by
        rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec,
          SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
        congr 1
        simp only [Fintype.sum_sum_type, SimpleGraph.sum_adj, SimpleGraph.bot_adj,
          ite_false, Finset.sum_const_zero, add_zero, v₁]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs <;> rfl
      have hnorm : v₁ ⬝ᵥ v₁ ≤ 1 := by
        rw [← hv_norm]
        simp only [dotProduct, Fintype.sum_sum_type, v₁]
        have hnn : 0 ≤ ∑ w : W, v (.inr w) * v (.inr w) :=
          Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (v (.inr w))
        linarith
      calc (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius
          = (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius * (v ⬝ᵥ v) := by
            rw [hv_norm, mul_one]
        _ = v ⬝ᵥ ((G ⊕g (⊥ : SimpleGraph W)).signlessLapMatrix ℝ *ᵥ v) := by
            rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
        _ = v₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v₁) := hquad
        _ ≤ G.signlessLapSpectralRadius * (v₁ ⬝ᵥ v₁) :=
            SimpleGraph.signlessLapSpectralRadius_dotProduct_mulVec_le G v₁
        _ ≤ G.signlessLapSpectralRadius * 1 :=
            mul_le_mul_of_nonneg_left hnorm (SimpleGraph.signlessLapSpectralRadius_nonneg G)
        _ = G.signlessLapSpectralRadius := mul_one _
  exact le_antisymm hle hge

private def sumBotIsoOfEdgesSubset {V : Type*} (H : SimpleGraph V) (W : Set V)
    [DecidablePred (· ∈ W)] (hW : ∀ u v : V, H.Adj u v → u ∈ W ∧ v ∈ W) :
    (H.induce W) ⊕g (⊥ : SimpleGraph (Wᶜ : Set V)) ≃g H where
  toEquiv := Equiv.Set.sumCompl W
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · simp only [Equiv.Set.sumCompl_apply_inl, SimpleGraph.sum_adj_inl, SimpleGraph.induce_adj]
    · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
      exact ⟨fun hadj ↦ False.elim (v.2 (hW u.1 v.1 hadj).2), fun h ↦ by simp at h⟩
    · simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
      exact ⟨fun hadj ↦ False.elim (u.2 (hW u.1 v.1 hadj).1), fun h ↦ by simp at h⟩
    · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, Equiv.Set.sumCompl_apply_inr]
      exact ⟨fun hadj ↦ False.elim (u.2 (hW u.1 v.1 hadj).1), fun h ↦ h.elim⟩

private theorem signlessLapSpectralRadius_eq_of_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    (h : G₁ = G₂) :
    G₁.signlessLapSpectralRadius = G₂.signlessLapSpectralRadius := by
  subst h
  exact SimpleGraph.signlessLapSpectralRadius_congr d₁ d₂

private theorem induce_signlessLapSpectralRadius_eq_of_eq {V : Type*}
    (G : SimpleGraph V) {S₁ S₂ : Set V} [f₁ : Fintype S₁] [f₂ : Fintype S₂]
    [d₁ : DecidableRel (G.induce S₁).Adj] [d₂ : DecidableRel (G.induce S₂).Adj] (hS : S₁ = S₂) :
    (G.induce S₁).signlessLapSpectralRadius = (G.induce S₂).signlessLapSpectralRadius := by
  subst hS
  have hf : f₁ = f₂ := Subsingleton.elim _ _
  subst hf
  exact SimpleGraph.signlessLapSpectralRadius_congr d₁ d₂

private theorem signlessLapSpectralRadius_induce_eq_of_edges_subset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Set V) [Fintype W]
    [DecidableRel (H.induce W).Adj] (hW : ∀ u v : V, H.Adj u v → u ∈ W ∧ v ∈ W) :
    (H.induce W).signlessLapSpectralRadius = H.signlessLapSpectralRadius := by
  classical
  have e := sumBotIsoOfEdgesSubset H W hW
  rw [← e.signlessLapSpectralRadius_eq, signlessLapSpectralRadius_sum_bot_left]

private theorem mem_of_reachable_of_adj_closed {V : Type*} {H : SimpleGraph V} {W : Set V}
    (hclosed : ∀ u v : V, H.Adj u v → u ∈ W → v ∈ W) {a b : V}
    (hr : H.Reachable a b) (ha : a ∈ W) : b ∈ W := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ _ hadj ha)

private theorem dotProduct_extend_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (C : F.ConnectedComponent)
    [DecidablePred (· ∈ C.supp)] [Fintype C.supp] [DecidableRel (F.induce C.supp).Adj]
    (v₀ : C.supp → ℝ) :
    let z : V → ℝ := fun v ↦ if hv : v ∈ C.supp then v₀ ⟨v, hv⟩ else 0
    z ⬝ᵥ z = v₀ ⬝ᵥ v₀ ∧
      z ⬝ᵥ (F.signlessLapMatrix ℝ *ᵥ z) =
        v₀ ⬝ᵥ ((F.induce C.supp).signlessLapMatrix ℝ *ᵥ v₀) := by
  intro z
  have hz_in : ∀ u : C.supp, z u.1 = v₀ u := fun ⟨u, hu⟩ ↦ by simp only [z, hu, ↓reduceDIte]
  have hz_out : ∀ u : (C.suppᶜ : Set V), z u.1 = 0 :=
    fun ⟨u, hu⟩ ↦ by dsimp only [z]; rw [dite_eq_right hu]
  refine ⟨?_, ?_⟩
  · simp only [dotProduct]
    rw [← Fintype.sum_equiv (Equiv.Set.sumCompl C.supp)
      (fun x ↦ z (Equiv.Set.sumCompl C.supp x) * z (Equiv.Set.sumCompl C.supp x))
      (fun v ↦ z v * z v) (fun _ ↦ rfl), Fintype.sum_sum_type]
    have h1 : (∑ u : C.supp,
        z (Equiv.Set.sumCompl C.supp (.inl u)) *
          z (Equiv.Set.sumCompl C.supp (.inl u))) = ∑ u : C.supp, v₀ u * v₀ u :=
      Finset.sum_congr rfl fun u _ ↦ by simp only [Equiv.Set.sumCompl_apply_inl, hz_in u]
    have h2 : (∑ u : (C.suppᶜ : Set V),
        z (Equiv.Set.sumCompl C.supp (.inr u)) *
          z (Equiv.Set.sumCompl C.supp (.inr u))) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp only [Equiv.Set.sumCompl_apply_inr, hz_out u, mul_zero]
    rw [h1, h2, add_zero]
  · rw [F.dotProduct_signlessLapMatrix_mulVec,
      (F.induce C.supp).dotProduct_signlessLapMatrix_mulVec]
    congr 1
    let g : V → V → ℝ := fun i j ↦ if F.Adj i j then (z i + z j) ^ 2 else 0
    change ∑ i : V, ∑ j : V, g i j =
      ∑ i : C.supp, ∑ j : C.supp,
        if (F.induce C.supp).Adj i j then (v₀ i + v₀ j) ^ 2 else 0
    have houter : (∑ i : V, ∑ j : V, g i j) =
        ∑ x : C.supp ⊕ (C.suppᶜ : Set V), ∑ j : V, g (Equiv.Set.sumCompl C.supp x) j :=
      (Fintype.sum_equiv (Equiv.Set.sumCompl C.supp) _ _ (fun _ ↦ rfl)).symm
    rw [houter, Fintype.sum_sum_type]
    have hin_zero : (∑ i : (C.suppᶜ : Set V),
        ∑ j : V, g (Equiv.Set.sumCompl C.supp (.inr i)) j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Equiv.Set.sumCompl_apply_inr, g]
      split_ifs with hij
      · have hj_not : j ∉ C.supp := fun hj ↦ i.2 (C.mem_supp_of_adj_mem_supp hj hij.symm)
        have hi0 : z i.1 = 0 := by
          dsimp only [z]
          rw [dite_eq_right i.2]
        have hj0 : z j = 0 := by simp only [z, hj_not, ↓reduceDIte]
        rw [hi0, hj0]
        norm_num
      · rfl
    rw [hin_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (∑ j : V, g (Equiv.Set.sumCompl C.supp (.inl i)) j) =
        ∑ y : C.supp ⊕ (C.suppᶜ : Set V), g i.1 (Equiv.Set.sumCompl C.supp y) :=
      (Fintype.sum_equiv (Equiv.Set.sumCompl C.supp) _ _ (fun _ ↦ rfl)).symm
    rw [hinner, Fintype.sum_sum_type]
    have hj_zero : (∑ j : (C.suppᶜ : Set V),
        g i.1 (Equiv.Set.sumCompl C.supp (.inr j))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Equiv.Set.sumCompl_apply_inr, g]
      split_ifs with hij
      · exact False.elim (j.2 (C.mem_supp_of_adj_mem_supp i.2 hij))
      · rfl
    rw [hj_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.Set.sumCompl_apply_inl, g, hz_in i, hz_in j]
    by_cases hadj : F.Adj i.1 j.1 <;>
      simp only [SimpleGraph.induce_adj, hadj, ↓reduceIte]

private theorem sum_ite_kelmans_pointwise {V α : Type*} [DecidableEq V] [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} [DecidableRel (G.kelmans x y).Adj]
    (hxy : x ≠ y) (f : V → V → α) (S : Finset V)
    (hmem : ∀ z, z ∈ S ↔ G.Adj y z ∧ z ≠ x ∧ ¬ G.Adj x z)
    (hxS : x ∉ S) (hyS : y ∉ S) (i j : V) :
    (if (G.kelmans x y).Adj i j then f i j else 0) +
      (if i = y ∧ j ∈ S then f y j else 0) +
      (if j = y ∧ i ∈ S then f i y else 0) =
    (if G.Adj i j then f i j else 0) +
      (if i = x ∧ j ∈ S then f x j else 0) +
      (if j = x ∧ i ∈ S then f i x else 0) := by
  by_cases h1 : i = x ∧ j ∈ S
  · rcases h1 with ⟨hi_eq, hj⟩
    subst i
    have hj' := (hmem j).mp hj
    have hnotG : ¬ G.Adj x j := hj'.2.2
    have hK : (G.kelmans x y).Adj x j := by
      rw [SimpleGraph.kelmans_adj]
      exact Or.inr (Or.inl ⟨rfl, hj'⟩)
    have h2 : ¬ (j = x ∧ x ∈ S) := fun h ↦ hxS h.2
    have h4 : ¬ (j = y ∧ x ∈ S) := fun h ↦ hxS h.2
    simp only [hK, hnotG, h2, h4, hxy, hj, true_and, false_and, ↓reduceIte, add_zero, zero_add]
  · by_cases h2 : j = x ∧ i ∈ S
    · rcases h2 with ⟨hj_eq, hi⟩
      subst j
      have hi' := (hmem i).mp hi
      have hnotG : ¬ G.Adj i x := fun h ↦ hi'.2.2 h.symm
      have hK : (G.kelmans x y).Adj i x := by
        rw [SimpleGraph.kelmans_adj]
        exact Or.inr (Or.inr ⟨rfl, hi'⟩)
      have h3 : ¬ (i = y ∧ x ∈ S) := fun h ↦ hxS h.2
      simp only [hK, hnotG, h1, h3, hxy, hi, true_and, false_and, ↓reduceIte, add_zero, zero_add]
    · by_cases h3 : i = y ∧ j ∈ S
      · rcases h3 with ⟨hi_eq, hj⟩
        subst i
        have hj' := (hmem j).mp hj
        have hG : G.Adj y j := hj'.1
        have hnotK : ¬ (G.kelmans x y).Adj y j := by
          rw [SimpleGraph.kelmans_adj]
          rintro (⟨_, hdel⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩)
          · exact hdel (Or.inl ⟨rfl, hj'⟩)
          · exact hxy hEq.symm
          · exact hxS (hEq ▸ hj)
        have h4 : ¬ (j = y ∧ y ∈ S) := fun h ↦ hyS h.2
        simp only [hG, hnotK, h2, h4, Ne.symm hxy, hj, true_and, false_and, ↓reduceIte,
          add_zero, zero_add]
      · by_cases h4 : j = y ∧ i ∈ S
        · rcases h4 with ⟨hj_eq, hi⟩
          subst j
          have hi' := (hmem i).mp hi
          have hG : G.Adj i y := hi'.1.symm
          have hnotK : ¬ (G.kelmans x y).Adj i y := by
            rw [SimpleGraph.kelmans_adj]
            rintro (⟨_, hdel⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩)
            · exact hdel (Or.inr ⟨rfl, hi'⟩)
            · exact hxS (hEq ▸ hi)
            · exact hxy hEq.symm
          simp only [hG, hnotK, h1, h3, Ne.symm hxy, hi, true_and, false_and, ↓reduceIte,
            add_zero, zero_add]
        · have hiff : (G.kelmans x y).Adj i j ↔ G.Adj i j := by
            rw [SimpleGraph.kelmans_adj]
            constructor
            · rintro (⟨hG, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact hG
              · exact (h1 ⟨rfl, (hmem j).mpr h⟩).elim
              · exact (h2 ⟨rfl, (hmem i).mpr h⟩).elim
            · intro hG
              left
              refine ⟨hG, ?_⟩
              rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact h3 ⟨rfl, (hmem j).mpr h⟩
              · exact h4 ⟨rfl, (hmem i).mpr h⟩
          simp only [hiff, h1, h2, h3, h4, ↓reduceIte]

private theorem sum_ite_kelmans_eq {V α : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid α] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    [DecidableRel (G.kelmans x y).Adj] (f : V → V → α) (hf : ∀ u v, f u v = f v u) :
    (∑ i : V, ∑ j : V, if (G.kelmans x y).Adj i j then f i j else 0) +
        ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), (f y z + f y z) =
      (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) +
        ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x), (f x z + f x z) := by
  let S : Finset V := G.neighborFinset y \ insert x (G.neighborFinset x)
  have hmem : ∀ z, z ∈ S ↔ G.Adj y z ∧ z ≠ x ∧ ¬ G.Adj x z := by
    intro z
    simp [S, SimpleGraph.mem_neighborFinset]
  have hxS : x ∉ S := fun h ↦ ((hmem x).mp h).2.1 rfl
  have hyS : y ∉ S := fun h ↦ G.loopless.irrefl y ((hmem y).mp h).1
  by_cases hxy : x = y
  · subst hxy
    have hSempty : S = ∅ := by
      ext z
      simp only [hmem, Finset.notMem_empty, iff_false]
      rintro ⟨h1, _, h3⟩
      exact h3 h1
    change _ + ∑ z ∈ S, _ = _ + ∑ z ∈ S, _
    simp only [hSempty, SimpleGraph.kelmans_self]
  · have hsum :
        (∑ i : V, ∑ j : V,
          ((if (G.kelmans x y).Adj i j then f i j else 0) +
            (if i = y ∧ j ∈ S then f y j else 0) +
            (if j = y ∧ i ∈ S then f i y else 0))) =
        (∑ i : V, ∑ j : V,
          ((if G.Adj i j then f i j else 0) +
            (if i = x ∧ j ∈ S then f x j else 0) +
            (if j = x ∧ i ∈ S then f i x else 0))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        sum_ite_kelmans_pointwise G hxy f S hmem hxS hyS i j
    simp only [Finset.sum_add_distrib] at hsum
    have s1 : (∑ i : V, ∑ j : V, if i = x ∧ j ∈ S then f x j else 0) = ∑ z ∈ S, f x z := by
      simp [ite_and, Finset.sum_ite_eq']
    have s2 : (∑ i : V, ∑ j : V, if j = x ∧ i ∈ S then f i x else 0) = ∑ z ∈ S, f x z := by
      rw [Finset.sum_comm]
      simp [ite_and, Finset.sum_ite_eq', hf]
    have s3 : (∑ i : V, ∑ j : V, if i = y ∧ j ∈ S then f y j else 0) = ∑ z ∈ S, f y z := by
      simp [ite_and, Finset.sum_ite_eq']
    have s4 : (∑ i : V, ∑ j : V, if j = y ∧ i ∈ S then f i y else 0) = ∑ z ∈ S, f y z := by
      rw [Finset.sum_comm]
      simp [ite_and, Finset.sum_ite_eq', hf]
    rw [s1, s2, s3, s4] at hsum
    change _ + ∑ z ∈ S, (f y z + f y z) = _ + ∑ z ∈ S, (f x z + f x z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc, ← add_assoc]
    exact hsum

private theorem dotProduct_signlessLapMatrix_kelmans_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) [DecidableRel (G.kelmans x y).Adj]
    (v : V → ℝ) :
    v ⬝ᵥ ((G.kelmans x y).signlessLapMatrix ℝ *ᵥ v) - v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
      ∑ z ∈ G.neighborFinset y \ insert x (G.neighborFinset x),
        ((v x + v z) ^ 2 - (v y + v z) ^ 2) := by
  rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec,
    SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
  have hsum := sum_ite_kelmans_eq G x y (fun i j ↦ (v i + v j) ^ 2) (fun i j ↦ by ring)
  simp only [← two_mul, ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib]
  linarith

private theorem signlessLapSpectralRadius_lt_kelmans_of_component_disjoint {V : Type*}
    [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] {a b : V}
    [DecidableRel (F.kelmans a b).Adj] [Fintype (F.connectedComponentMk a).supp]
    [DecidableRel (F.induce (F.connectedComponentMk a).supp).Adj]
    (hnot : ¬ F.Reachable a b) (hb_ne : (F.neighborSet b).Nonempty)
    (ha_eig : (F.induce (F.connectedComponentMk a).supp).signlessLapSpectralRadius =
      F.signlessLapSpectralRadius) :
    F.signlessLapSpectralRadius < (F.kelmans a b).signlessLapSpectralRadius := by
  classical
  let C : F.ConnectedComponent := F.connectedComponentMk a
  have hC_conn : (F.induce C.supp).Connected := C.connected_toSimpleGraph
  obtain ⟨v₀, hv₀_pos, hv₀_unit, hv₀_eig⟩ :=
    hC_conn.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  let z : V → ℝ := fun v ↦ if hv : v ∈ C.supp then v₀ ⟨v, hv⟩ else 0
  obtain ⟨hz_dot, hz_quad⟩ := dotProduct_extend_connectedComponent F C v₀
  have hz_unit : z ⬝ᵥ z = 1 := hz_dot.trans hv₀_unit
  have hz_ray : z ⬝ᵥ (F.signlessLapMatrix ℝ *ᵥ z) = F.signlessLapSpectralRadius := by
    rw [hz_quad, hv₀_eig, dotProduct_smul, smul_eq_mul, hv₀_unit, mul_one]
    exact (induce_signlessLapSpectralRadius_eq_of_eq F rfl).trans ha_eig
  let S : Finset V := F.neighborFinset b \ insert a (F.neighborFinset a)
  have hS_ne : S.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hb_ne
    refine ⟨w₀, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw₀, ?_⟩⟩
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    rintro (rfl | haw₀)
    · exact hnot hw₀.symm.reachable
    · exact hnot (haw₀.reachable.trans hw₀.symm.reachable)
  have hz_b : z b = 0 := by
    have hb_not : b ∉ C.supp := fun hb ↦
      hnot (SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb)).symm
    dsimp only [z]
    rw [dite_eq_right hb_not]
  have ha_mem : a ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hz_a_pos : 0 < z a := by
    have hza : z a = v₀ ⟨a, ha_mem⟩ := by
      dsimp only [z]
      rw [dite_eq_left ha_mem]
    rw [hza]
    exact hv₀_pos ⟨a, ha_mem⟩
  have hz_w : ∀ w ∈ S, z w = 0 := fun w hw ↦ by
    have hbw : F.Adj b w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw).1
    have hw_not : w ∉ C.supp := fun hwC ↦
      hnot ((SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hwC)).symm.trans
        hbw.symm.reachable)
    dsimp only [z]
    rw [dite_eq_right hw_not]
  have hsub :
      z ⬝ᵥ ((F.kelmans a b).signlessLapMatrix ℝ *ᵥ z) - z ⬝ᵥ (F.signlessLapMatrix ℝ *ᵥ z) =
        ∑ _w ∈ S, z a ^ 2 := by
    rw [dotProduct_signlessLapMatrix_kelmans_sub]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hz_w w hw, hz_b]
    ring
  have hdiff_pos : 0 < ∑ _w ∈ S, z a ^ 2 :=
    Finset.sum_pos (fun _ _ ↦ sq_pos_of_pos hz_a_pos) hS_ne
  have hupper : z ⬝ᵥ ((F.kelmans a b).signlessLapMatrix ℝ *ᵥ z) ≤
      (F.kelmans a b).signlessLapSpectralRadius * (z ⬝ᵥ z) :=
    (F.kelmans a b).signlessLapSpectralRadius_dotProduct_mulVec_le z
  rw [hz_unit, mul_one] at hupper
  linarith

private theorem iso_kelmans_of_unique_nontrivial_component_reachable {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {x y z₀ : V} [DecidableRel (F.kelmans x y).Adj]
    (hF'xz₀ : (F.kelmans x y).Adj x z₀)
    (hunique2 : ∀ u₁ v₁ u₂ v₂ : V, (F.kelmans x y).Adj u₁ v₁ → (F.kelmans x y).Adj u₂ v₂ →
      (F.kelmans x y).Reachable u₁ u₂)
    (heq : F.signlessLapSpectralRadius = (F.kelmans x y).signlessLapSpectralRadius)
    (hreach : F.Reachable x y) :
    Nonempty (F ≃g F.kelmans x y) := by
  classical
  let F' := F.kelmans x y
  let W : Set V := (F.connectedComponentMk x).supp
  have hxW : x ∈ W := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hyW : y ∈ W :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm)
  have hW_F_closed : ∀ u v : V, F.Adj u v → u ∈ W → v ∈ W := fun u v huv hu ↦
    (F.connectedComponentMk x).mem_supp_of_adj_mem_supp hu huv
  have hW_F'_closed : ∀ u v : V, F'.Adj u v → u ∈ W → v ∈ W := by
    intro u v huv hu
    change (F.kelmans x y).Adj u v at huv
    rw [SimpleGraph.kelmans_adj] at huv
    rcases huv with ⟨hFuv, _⟩ | ⟨_, hyvz, _, _⟩ | ⟨rfl, _, _, _⟩
    · exact hW_F_closed u v hFuv hu
    · exact hW_F_closed y v hyvz hyW
    · exact hxW
  have hW_F' : ∀ u v : V, F'.Adj u v → u ∈ W ∧ v ∈ W := fun u v huv ↦
    ⟨mem_of_reachable_of_adj_closed hW_F'_closed (hunique2 u v x z₀ huv hF'xz₀).symm hxW,
      mem_of_reachable_of_adj_closed hW_F'_closed
        (hunique2 v u x z₀ huv.symm hF'xz₀).symm hxW⟩
  have hW_F : ∀ u v : V, F.Adj u v → u ∈ W ∧ v ∈ W := by
    intro u v huv
    by_cases hu : u ∈ W
    · exact ⟨hu, hW_F_closed u v huv hu⟩
    · have hv : v ∉ W := fun hvW ↦ hu (hW_F_closed v u huv.symm hvW)
      have hux : u ≠ x := fun h ↦ hu (h ▸ hxW)
      have huy : u ≠ y := fun h ↦ hu (h ▸ hyW)
      have hvx : v ≠ x := fun h ↦ hv (h ▸ hxW)
      have hvy : v ≠ y := fun h ↦ hv (h ▸ hyW)
      have hF'uv : F'.Adj u v := (F.kelmans_adj_of_ne hux huy hvx hvy).mpr huv
      exact absurd (hW_F' u v hF'uv).1 hu
  let xW : W := ⟨x, hxW⟩
  let yW : W := ⟨y, hyW⟩
  have hind_eq : (F.induce W).kelmans xW yW = F'.induce W := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [F', xW, yW, SimpleGraph.induce_adj, SimpleGraph.kelmans_adj, ne_eq,
      Subtype.mk.injEq]
  have hspecW : (F.induce W).signlessLapSpectralRadius =
      ((F.induce W).kelmans xW yW).signlessLapSpectralRadius := by
    rw [signlessLapSpectralRadius_induce_eq_of_edges_subset F W hW_F, heq]
    change F'.signlessLapSpectralRadius =
      ((F.induce W).kelmans xW yW).signlessLapSpectralRadius
    rw [← signlessLapSpectralRadius_induce_eq_of_edges_subset F' W hW_F']
    exact signlessLapSpectralRadius_eq_of_eq hind_eq.symm
  have hC_conn : (F.induce W).Connected :=
    (F.connectedComponentMk x).connected_toSimpleGraph
  have hexW : Nonempty (F.induce W ≃g (F.induce W).kelmans xW yW) := by
    by_contra hnot
    have hlt := signlessLapSpectralRadius_lt_kelmans_of_not_iso hC_conn hnot
    exact absurd hspecW (ne_of_lt hlt)
  obtain ⟨eW⟩ := hexW
  let eW' : F.induce W ≃g F'.induce W :=
    { toEquiv := eW.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h := eW.map_rel_iff (a := a) (b := b)
        exact (iff_of_eq (congrArg (fun K : SimpleGraph W ↦ K.Adj (eW a) (eW b))
          hind_eq)).symm.trans h }
  exact ⟨(sumBotIsoOfEdgesSubset F W hW_F).symm.trans
    ((eW'.sumCongr SimpleGraph.Iso.refl).trans (sumBotIsoOfEdgesSubset F' W hW_F'))⟩

private theorem iso_kelmans_of_unique_nontrivial_component_not_reachable {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {x y z₀ : V} [DecidableRel (F.kelmans x y).Adj]
    (hyz₀ : F.Adj y z₀) (hF'xz₀ : (F.kelmans x y).Adj x z₀)
    (hunique2 : ∀ u₁ v₁ u₂ v₂ : V, (F.kelmans x y).Adj u₁ v₁ → (F.kelmans x y).Adj u₂ v₂ →
      (F.kelmans x y).Reachable u₁ u₂)
    (heq : F.signlessLapSpectralRadius = (F.kelmans x y).signlessLapSpectralRadius)
    (hpos : 0 < (F.kelmans x y).signlessLapSpectralRadius)
    (hreach : ¬ F.Reachable x y) :
    Nonempty (F ≃g F.kelmans x y) := by
  classical
  let F' := F.kelmans x y
  by_cases hx_iso : F.neighborSet x = ∅
  · have hyx : F.kelmans y x = F :=
      (F.kelmans_eq_self_iff y x).mpr (by simp only [hx_iso, Set.empty_subset])
    exact ⟨{ toEquiv := (F.kelmansSymmIso y x).toEquiv
             map_rel_iff' := fun {a b} ↦ by
               have h := (F.kelmansSymmIso y x).map_rel_iff (a := a) (b := b)
               exact h.trans (iff_of_eq (congrArg (fun K : SimpleGraph V ↦ K.Adj a b) hyx)) }⟩
  · have hx_ne : (F.neighborSet x).Nonempty := Set.nonempty_iff_ne_empty.mpr hx_iso
    have hy_ne : (F.neighborSet y).Nonempty := ⟨z₀, hyz₀⟩
    let Dx : Set V := {v : V | F.Reachable x v}
    let Dy : Set V := {v : V | F.Reachable y v}
    let D : Set V := Dx ∪ Dy
    have hxD : x ∈ D := Or.inl (SimpleGraph.Reachable.refl x)
    have hyD : y ∈ D := Or.inr (SimpleGraph.Reachable.refl y)
    have hD_F_closed : ∀ u v : V, F.Adj u v → u ∈ D → v ∈ D := by
      intro u v huv hu
      rcases hu with hu | hu
      · exact Or.inl (hu.trans huv.reachable)
      · exact Or.inr (hu.trans huv.reachable)
    have hD_F'_closed : ∀ u v : V, F'.Adj u v → u ∈ D → v ∈ D := by
      intro u v huv hu
      change (F.kelmans x y).Adj u v at huv
      rw [SimpleGraph.kelmans_adj] at huv
      rcases huv with ⟨hFuv, _⟩ | ⟨_, hyvz, _, _⟩ | ⟨rfl, _, _, _⟩
      · exact hD_F_closed u v hFuv hu
      · exact hD_F_closed y v hyvz hyD
      · exact hxD
    have hD_F' : ∀ u v : V, F'.Adj u v → u ∈ D ∧ v ∈ D := fun u v huv ↦
      ⟨mem_of_reachable_of_adj_closed hD_F'_closed (hunique2 u v x z₀ huv hF'xz₀).symm hxD,
        mem_of_reachable_of_adj_closed hD_F'_closed
          (hunique2 v u x z₀ huv.symm hF'xz₀).symm hxD⟩
    have hD_F : ∀ u v : V, F.Adj u v → u ∈ D ∧ v ∈ D := by
      intro u v huv
      by_cases hu : u ∈ D
      · exact ⟨hu, hD_F_closed u v huv hu⟩
      · have hv : v ∉ D := fun hvD ↦ hu (hD_F_closed v u huv.symm hvD)
        have hux : u ≠ x := fun h ↦ hu (h ▸ hxD)
        have huy : u ≠ y := fun h ↦ hu (h ▸ hyD)
        have hvx : v ≠ x := fun h ↦ hv (h ▸ hxD)
        have hvy : v ≠ y := fun h ↦ hv (h ▸ hyD)
        have hF'uv : F'.Adj u v := (F.kelmans_adj_of_ne hux huy hvx hvy).mpr huv
        exact absurd (hD_F' u v hF'uv).1 hu
    have : Nonempty V := ⟨x⟩
    obtain ⟨C, _, hC_eq⟩ := F.exists_connectedComponent_signlessLapSpectralRadius_eq
    have hF_pos : 0 < F.signlessLapSpectralRadius := heq ▸ hpos
    have hC_edge : ∃ a b : C.supp, (F.induce C.supp).Adj a b := by
      by_contra hno
      push Not at hno
      have hbot : F.induce C.supp = ⊥ := by
        ext a b
        simp only [SimpleGraph.bot_adj, iff_false]
        exact hno a b
      have h0 : (F.induce C.supp).signlessLapSpectralRadius = 0 :=
        (signlessLapSpectralRadius_eq_of_eq hbot).trans SimpleGraph.signlessLapSpectralRadius_bot
      have h0' : F.signlessLapSpectralRadius = 0 :=
        hC_eq.symm.trans ((induce_signlessLapSpectralRadius_eq_of_eq F rfl).trans h0)
      exact absurd h0' hF_pos.ne'
    obtain ⟨a, b, hab⟩ := hC_edge
    have haD : a.1 ∈ D := (hD_F a.1 b.1 hab).1
    rcases haD with haDx | haDy
    · have hCx : C = F.connectedComponentMk x := by
        have haC : F.connectedComponentMk a.1 = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
        have hax : F.connectedComponentMk a.1 = F.connectedComponentMk x :=
          SimpleGraph.ConnectedComponent.eq.mpr haDx.symm
        exact haC.symm.trans hax
      have hCx_eq : (F.induce (F.connectedComponentMk x).supp).signlessLapSpectralRadius =
          F.signlessLapSpectralRadius :=
        (induce_signlessLapSpectralRadius_eq_of_eq F
          (congrArg SimpleGraph.ConnectedComponent.supp hCx.symm)).trans hC_eq
      have hlt :=
        signlessLapSpectralRadius_lt_kelmans_of_component_disjoint F hreach hy_ne hCx_eq
      exact absurd heq (ne_of_lt hlt)
    · have hCy : C = F.connectedComponentMk y := by
        have haC : F.connectedComponentMk a.1 = C :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
        have hay : F.connectedComponentMk a.1 = F.connectedComponentMk y :=
          SimpleGraph.ConnectedComponent.eq.mpr haDy.symm
        exact haC.symm.trans hay
      have hCy_eq : (F.induce (F.connectedComponentMk y).supp).signlessLapSpectralRadius =
          F.signlessLapSpectralRadius :=
        (induce_signlessLapSpectralRadius_eq_of_eq F
          (congrArg SimpleGraph.ConnectedComponent.supp hCy.symm)).trans hC_eq
      have hlt := signlessLapSpectralRadius_lt_kelmans_of_component_disjoint F
        (fun h ↦ hreach h.symm) hx_ne hCy_eq
      rw [(F.kelmansSymmIso x y).signlessLapSpectralRadius_eq] at heq
      exact absurd heq (ne_of_lt hlt)

private theorem iso_kelmans_of_unique_nontrivial_component {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {x y : V} (_hxy : x ≠ y)
    [DecidableRel (F.kelmans x y).Adj]
    (hunique : (∃ u v : V, (F.kelmans x y).Adj u v) ∧
      ∀ u₁ v₁ u₂ v₂ : V, (F.kelmans x y).Adj u₁ v₁ → (F.kelmans x y).Adj u₂ v₂ →
        (F.kelmans x y).Reachable u₁ u₂)
    (heq : F.signlessLapSpectralRadius = (F.kelmans x y).signlessLapSpectralRadius)
    (hpos : 0 < (F.kelmans x y).signlessLapSpectralRadius) :
    Nonempty (F ≃g F.kelmans x y) := by
  classical
  let S : Finset V := F.neighborFinset y \ insert x (F.neighborFinset x)
  by_cases hS : S = ∅
  · have hsub : F.neighborSet y ⊆ insert x (F.neighborSet x) := by
      intro z hz
      by_contra hnotmem
      have hzS : z ∈ S := by
        simp only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert]
        exact ⟨hz, by simpa only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet] using hnotmem⟩
      rw [hS] at hzS
      exact Finset.notMem_empty z hzS
    have hkeq : F.kelmans x y = F := (F.kelmans_eq_self_iff x y).mpr hsub
    exact ⟨{ toEquiv := Equiv.refl V
             map_rel_iff' := fun {a b} ↦ by simp only [Equiv.refl_apply, hkeq] }⟩
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨z₀, hz₀⟩ := hS_ne
    have hz₀_mem : F.Adj y z₀ ∧ z₀ ≠ x ∧ ¬ F.Adj x z₀ := by
      simpa only [S, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        not_or] using hz₀
    have hF'xz₀ : (F.kelmans x y).Adj x z₀ := by
      rw [SimpleGraph.kelmans_adj]
      exact Or.inr (Or.inl ⟨rfl, hz₀_mem⟩)
    by_cases hreach : F.Reachable x y
    · exact iso_kelmans_of_unique_nontrivial_component_reachable F hF'xz₀ hunique.2 heq hreach
    · exact iso_kelmans_of_unique_nontrivial_component_not_reachable F hz₀_mem.1 hF'xz₀
        hunique.2 heq hpos hreach

/-- If a graph `G'` obtained from `G` by a finite sequence of Kelmans / $(x, y)$-shifts has a
unique nontrivial connected component and satisfies `0 < q(G) = q(G')`, then `G` and `G'` are
isomorphic (`Main.tex`, Lemma 3.5, `lemma-equality-shift`). -/
theorem iso_of_shiftSeq_of_unique_nontrivial_component {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hseq : Relation.ReflTransGen KelmansShiftStep G G')
    (hunique : (∃ u v : V, G'.Adj u v) ∧
      ∀ u₁ v₁ u₂ v₂ : V, G'.Adj u₁ v₁ → G'.Adj u₂ v₂ → G'.Reachable u₁ u₂)
    (heq : G.signlessLapSpectralRadius = G'.signlessLapSpectralRadius)
    (hpos : 0 < G'.signlessLapSpectralRadius) :
    Nonempty (G ≃g G') := by
  classical
  suffices h : ∀ {A : SimpleGraph V}, Relation.ReflTransGen KelmansShiftStep A G' →
      ∀ [DecidableRel A.Adj],
        A.signlessLapSpectralRadius = G'.signlessLapSpectralRadius →
        Nonempty (A ≃g G') from h hseq heq
  intro A hAG'
  induction hAG' using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _
    exact ⟨SimpleGraph.Iso.refl⟩
  | @head A₀ _ hstep hrest ih =>
    clear A
    intro _ hAeq
    cases hstep with
    | shift hxy =>
      rename_i x y
      have hAB_le :
          A₀.signlessLapSpectralRadius ≤ (A₀.kelmans x y).signlessLapSpectralRadius :=
        signlessLapSpectralRadius_le_kelmans A₀ x y
      have hBG'_le := reflTransGen_kelmansShiftStep_signlessLapSpectralRadius_le hrest
      have hBeq : (A₀.kelmans x y).signlessLapSpectralRadius = G'.signlessLapSpectralRadius :=
        le_antisymm hBG'_le (hAeq ▸ hAB_le)
      obtain ⟨eBG'⟩ := ih hBeq
      have huniqueB : (∃ u v : V, (A₀.kelmans x y).Adj u v) ∧
          ∀ u₁ v₁ u₂ v₂ : V, (A₀.kelmans x y).Adj u₁ v₁ → (A₀.kelmans x y).Adj u₂ v₂ →
            (A₀.kelmans x y).Reachable u₁ u₂ := by
        refine ⟨?_, ?_⟩
        · obtain ⟨u, v, huv⟩ := hunique.1
          exact ⟨eBG'.symm u, eBG'.symm v, eBG'.symm.map_rel_iff.mpr huv⟩
        · intro u₁ v₁ u₂ v₂ h₁ h₂
          exact eBG'.reachable_iff.mp (hunique.2 _ _ _ _
            (eBG'.map_rel_iff.mpr h₁) (eBG'.map_rel_iff.mpr h₂))
      have hAB_eq : A₀.signlessLapSpectralRadius = (A₀.kelmans x y).signlessLapSpectralRadius :=
        hAeq.trans hBeq.symm
      have hBpos : 0 < (A₀.kelmans x y).signlessLapSpectralRadius := hBeq ▸ hpos
      obtain ⟨eAB⟩ := iso_kelmans_of_unique_nontrivial_component A₀ hxy huniqueB hAB_eq hBpos
      exact ⟨eAB.trans eBG'⟩

end

end Papers.arxiv_2608_26712
