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

public import Papers.arxiv_2606_11410.CommonLemmaNoncenterClaim

/-!
# Approximate Extremal Partition for Non-Centered Unbalanced Trees

Formalization of **Case 2** (`lines 397–441`) of Lemma `\label{commonlem}` in Shagnik Das,
Bruce Reed, and Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?*
(`arXiv:2606.11410`), building on the Claim 3.5 dense bipartite partition in
`CommonLemmaNoncenterClaim`.

## Main declarations

- `exists_isApproxExtremalPartition_of_no_center`: Case 2 of Lemma `\label{commonlem}`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{commonlem}`, Case 2 (`lines 397–441`):
    `exists_isApproxExtremalPartition_of_no_center`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 4. Centripetal Component-Splitting Exclusions (`lines 420–433`) -/

section CentripetalExclusions

private lemma exists_star_copy_of_split {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (s : W) {N_C N_D : Set W}
    (hunion : N_C ∪ N_D = T.neighborSet s) (hdisjN : Disjoint N_C N_D)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' : Finset (Fin n)} (hdisjCD : Disjoint C' D') {u : Fin n}
    (hNC_le : N_C.ncard ≤ (H.neighborFinset u ∩ C').card)
    (hND_le : N_D.ncard ≤ (H.neighborFinset u ∩ D').card) :
    ∃ φ₀ : (T.induce (insert s (T.neighborSet s))).Copy H,
      φ₀ ⟨s, Set.mem_insert s _⟩ = u ∧
      (∀ y : ↥(insert s (T.neighborSet s)), y.1 ∈ N_C → φ₀ y ∈ C'.erase u) ∧
      (∀ y : ↥(insert s (T.neighborSet s)), y.1 ∈ N_D → φ₀ y ∈ D'.erase u) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨FC, hFC_sub, hFC_card⟩ := Finset.exists_subset_card_eq hNC_le
  obtain ⟨FD, hFD_sub, hFD_card⟩ := Finset.exists_subset_card_eq hND_le
  let eC : N_C ≃ FC :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hFC_card])).trans
      (Finset.equivFinOfCardEq rfl).symm
  let eD : N_D ≃ FD :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hFD_card])).trans
      (Finset.equivFinOfCardEq rfl).symm
  have hu_not_FC : u ∉ FC := fun h ↦
    H.notMem_neighborFinset_self u (Finset.mem_inter.mp (hFC_sub h)).1
  have hu_not_FD : u ∉ FD := fun h ↦
    H.notMem_neighborFinset_self u (Finset.mem_inter.mp (hFD_sub h)).1
  have hdisj_F : Disjoint FC FD :=
    hdisjCD.mono (hFC_sub.trans Finset.inter_subset_right) (hFD_sub.trans Finset.inter_subset_right)
  let f₀ : ↥(insert s (T.neighborSet s)) → Fin n := fun x ↦
    if x.1 = s then u
    else if hC : x.1 ∈ N_C then (eC ⟨x.1, hC⟩).1
    else if hD : x.1 ∈ N_D then (eD ⟨x.1, hD⟩).1
    else u
  have hf₀_C : ∀ {x : ↥(insert s (T.neighborSet s))} (hxC : x.1 ∈ N_C),
      f₀ x = (eC ⟨x.1, hxC⟩).1 := fun {x} hxC ↦ by
    have hxs : x.1 ≠ s := fun h ↦ by
      have hmem : x.1 ∈ T.neighborSet s := Set.mem_of_mem_of_subset (Or.inl hxC) hunion.le
      rw [mem_neighborSet, h] at hmem; exact T.loopless.irrefl s hmem
    simp [f₀, hxs, hxC]
  have hf₀_D : ∀ {x : ↥(insert s (T.neighborSet s))} (hxD : x.1 ∈ N_D),
      f₀ x = (eD ⟨x.1, hxD⟩).1 := fun {x} hxD ↦ by
    have hxs : x.1 ≠ s := fun h ↦ by
      have hmem : x.1 ∈ T.neighborSet s := Set.mem_of_mem_of_subset (Or.inr hxD) hunion.le
      rw [mem_neighborSet, h] at hmem; exact T.loopless.irrefl s hmem
    have hxC : x.1 ∉ N_C := Set.disjoint_right.mp hdisjN hxD
    simp [f₀, hxs, hxC, hxD]
  have hf₀_inj : Function.Injective f₀ := fun x y heq ↦ by
    have hcases : ∀ z : ↥(insert s (T.neighborSet s)), z.1 = s ∨ z.1 ∈ N_C ∨ z.1 ∈ N_D := fun z ↦
      (Set.mem_insert_iff.mp z.2).imp_right fun hzN ↦ (hunion.symm ▸ hzN : z.1 ∈ N_C ∪ N_D)
    rcases hcases x with hxs | hxC | hxD <;> rcases hcases y with hys | hyC | hyD
    · exact Subtype.ext (hxs.trans hys.symm)
    · simp only [f₀, hxs, ↓reduceIte, hf₀_C hyC] at heq
      exact False.elim (hu_not_FC (heq ▸ (eC _).2))
    · simp only [f₀, hxs, ↓reduceIte, hf₀_D hyD] at heq
      exact False.elim (hu_not_FD (heq ▸ (eD _).2))
    · simp only [f₀, hys, ↓reduceIte, hf₀_C hxC] at heq
      exact False.elim (hu_not_FC (heq.symm ▸ (eC _).2))
    · rw [hf₀_C hxC, hf₀_C hyC] at heq
      exact Subtype.ext (Subtype.mk.inj (eC.injective (Subtype.ext heq)))
    · rw [hf₀_C hxC, hf₀_D hyD] at heq
      exact False.elim (Finset.disjoint_left.mp hdisj_F (eC _).2 (heq ▸ (eD _).2))
    · simp only [f₀, hys, ↓reduceIte, hf₀_D hxD] at heq
      exact False.elim (hu_not_FD (heq.symm ▸ (eD _).2))
    · rw [hf₀_D hxD, hf₀_C hyC] at heq
      exact False.elim (Finset.disjoint_left.mp hdisj_F (eC _).2 (heq.symm ▸ (eD _).2))
    · rw [hf₀_D hxD, hf₀_D hyD] at heq
      exact Subtype.ext (Subtype.mk.inj (eD.injective (Subtype.ext heq)))
  have hf₀_nbr : ∀ y (hy : y ∈ T.neighborSet s), H.Adj u (f₀ ⟨y, Set.mem_insert_of_mem s hy⟩) :=
    fun y hy ↦ (hunion.symm ▸ hy : y ∈ N_C ∪ N_D).elim
      (fun hyC ↦ (hf₀_C (x := ⟨y, Set.mem_insert_of_mem s hy⟩) hyC).symm ▸
        (H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hFC_sub (eC ⟨y, hyC⟩).2)).1)
      fun hyD ↦ (hf₀_D (x := ⟨y, Set.mem_insert_of_mem s hy⟩) hyD).symm ▸
        (H.mem_neighborFinset u _).mp (Finset.mem_inter.mp (hFD_sub (eD ⟨y, hyD⟩).2)).1
  have hf₀_adj : ∀ {x y : ↥(insert s (T.neighborSet s))},
      (T.induce (insert s (T.neighborSet s))).Adj x y → H.Adj (f₀ x) (f₀ y) := fun {x y} hxy ↦ by
    have hxyT : T.Adj x.1 y.1 := hxy
    rcases Set.mem_insert_iff.mp x.2 with hxs | hxN <;>
      rcases Set.mem_insert_iff.mp y.2 with hys | hyN
    · rw [hxs, hys] at hxyT; exact False.elim (T.loopless.irrefl s hxyT)
    · rw [show x = ⟨s, Set.mem_insert s _⟩ from Subtype.ext hxs]
      simp only [f₀, ↓reduceIte]; exact hf₀_nbr y.1 hyN
    · rw [show y = ⟨s, Set.mem_insert s _⟩ from Subtype.ext hys]
      simp only [f₀, ↓reduceIte]; exact (hf₀_nbr x.1 hxN).symm
    · have hxAdj : T.Adj s x.1 := hxN
      have hyAdj : T.Adj s y.1 := hyN
      have hp1 : (Walk.cons hxAdj .nil).IsPath := by simp [hxAdj.ne]
      have hp2 : (Walk.cons hyAdj (Walk.cons hxyT.symm .nil)).IsPath := by
        simp [hyAdj.ne, hxyT.symm.ne, hxAdj.ne]
      have hlen := congrArg Walk.length (Subtype.mk.inj
        ((hT.isAcyclic.subsingleton_path s x.1).elim ⟨_, hp1⟩ ⟨_, hp2⟩)); simp at hlen
  refine ⟨⟨⟨f₀, hf₀_adj⟩, hf₀_inj⟩, by simp [f₀], fun y hyC ↦ ?_, fun y hyD ↦ ?_⟩
  · change f₀ y ∈ C'.erase u; rw [hf₀_C hyC]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hu_not_FC (h ▸ (eC _).2),
      (Finset.mem_inter.mp (hFC_sub (eC _).2)).2⟩
  · change f₀ y ∈ D'.erase u; rw [hf₀_D hyD]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hu_not_FD (h ▸ (eD _).2),
      (Finset.mem_inter.mp (hFD_sub (eD _).2)).2⟩

private structure CentroidDecomp {W : Type*} (T : SimpleGraph W) (I₂ : Set W) (t₁ t₂ : ℕ) where
  s : W
  𝒜 : Set W
  ℬ : Set W
  𝒮 : Set W
  h𝒜_sub : 𝒜 ⊆ T.neighborSet s
  hℬ_sub : ℬ ⊆ T.neighborSet s
  h𝒮_sub : 𝒮 ⊆ T.neighborSet s
  h𝒜_nonsing : ∀ y ∈ 𝒜, 2 ≤ (T.bridgeReachSet y s).ncard
  hℬ_nonsing : ∀ y ∈ ℬ, 2 ≤ (T.bridgeReachSet y s).ncard
  hunion : 𝒜 ∪ (ℬ ∪ 𝒮) = T.neighborSet s
  hdisj_𝒜 : Disjoint 𝒜 (ℬ ∪ 𝒮)
  hdisj_ℬ𝒮 : Disjoint ℬ 𝒮
  h𝒜_I₂ : ((t₂ : ℝ) - 2 * (t₁ : ℝ)) / 4 ≤ ((⋃ y ∈ 𝒜, T.bridgeReachSet y s ∩ I₂).ncard : ℝ)
  hℬ_I₂ : ((t₂ : ℝ) - 2 * (t₁ : ℝ)) / 4 ≤ ((⋃ y ∈ ℬ, T.bridgeReachSet y s ∩ I₂).ncard : ℝ)
  h𝒮_sing : ∀ y ∈ 𝒮, T.bridgeReachSet y s = {y}
  h𝒮_leaf : ∀ y ∈ 𝒮, T.IsLeaf y

private noncomputable def mkCentroidDecomp {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) : CentroidDecomp T I₂ t₁ t₂ := by
  have := Fintype.ofFinite W; let s := centroidRoot hT.isTree
  have hs_cent : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2 := fun y hy ↦ by
    have h1 := centroidRoot_spec hT.isTree hy; rwa [hT.fintypeCard_eq] at h1
  let hpart := noncenter_component_partition hT ht₁ h500 hBip hc₁ hc₂ hno_center hs_cent
  let 𝒜 := hpart.choose; let ℬ := hpart.choose_spec.choose
  have hspec := hpart.choose_spec.choose_spec
  let 𝒮 : Set W := {y ∈ T.neighborSet s | (T.bridgeReachSet y s).ncard < 2}
  have h𝒜_mem : ∀ y ∈ 𝒜, y ∈ T.neighborSet s ∧ 2 ≤ (T.bridgeReachSet y s).ncard := fun y hy ↦ by
    have h1 : y ∈ 𝒜 ∪ ℬ := Or.inl hy; rwa [hspec.1] at h1
  have hℬ_mem : ∀ y ∈ ℬ, y ∈ T.neighborSet s ∧ 2 ≤ (T.bridgeReachSet y s).ncard := fun y hy ↦ by
    have h1 : y ∈ 𝒜 ∪ ℬ := Or.inr hy; rwa [hspec.1] at h1
  have hunion : 𝒜 ∪ (ℬ ∪ 𝒮) = T.neighborSet s := by
    rw [← Set.union_assoc, hspec.1]; ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, 𝒮]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ (le_or_gt 2 (T.bridgeReachSet y s).ncard).elim
      (fun h2 ↦ Or.inl ⟨hy, h2⟩) (fun hlt ↦ Or.inr ⟨hy, hlt⟩)⟩
  have hdisj_𝒜 : Disjoint 𝒜 (ℬ ∪ 𝒮) := Set.disjoint_union_right.mpr
    ⟨hspec.2.1, Set.disjoint_left.mpr fun y hy𝒜 hy𝒮 ↦ by
      have := (h𝒜_mem y hy𝒜).2; have := hy𝒮.2; omega⟩
  have hdisj_ℬ𝒮 : Disjoint ℬ 𝒮 := Set.disjoint_left.mpr fun y hyℬ hy𝒮 ↦ by
    have := (hℬ_mem y hyℬ).2; have := hy𝒮.2; omega
  have h𝒮_sing : ∀ y ∈ 𝒮, T.bridgeReachSet y s = {y} := fun y hy ↦ by
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, T.self_mem_bridgeReachSet y s⟩; have := hy.2
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (by omega : (T.bridgeReachSet y s).ncard = 1)
    exact (Set.mem_singleton_iff.mp (hz ▸ T.self_mem_bridgeReachSet y s)) ▸ hz
  have h𝒮_leaf : ∀ y ∈ 𝒮, T.IsLeaf y := fun y hy ↦ ⟨s, hy.1.symm, fun z hyz ↦ by_contra fun hzs ↦ by
    have hz_reach : z ∈ T.bridgeReachSet y s := by
      rw [mem_bridgeReachSet]; refine Adj.reachable (deleteEdges_adj.mpr ⟨hyz, fun heq ↦ ?_⟩)
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hzs'⟩ | ⟨_, hzy⟩
      · exact hzs hzs'
      · exact hyz.ne hzy.symm
    rw [h𝒮_sing y hy, Set.mem_singleton_iff] at hz_reach; exact hyz.ne hz_reach.symm⟩
  exact ⟨s, 𝒜, ℬ, 𝒮, fun y hy ↦ (h𝒜_mem y hy).1, fun y hy ↦ (hℬ_mem y hy).1, fun _ hy ↦ hy.1,
    fun y hy ↦ (h𝒜_mem y hy).2, fun y hy ↦ (hℬ_mem y hy).2, hunion, hdisj_𝒜, hdisj_ℬ𝒮,
    hspec.2.2.1, hspec.2.2.2, h𝒮_sing, h𝒮_leaf⟩

private lemma CentroidDecomp.bridge_props {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {I₂ : Set W} {t₁ t₂ : ℕ} (d : CentroidDecomp T I₂ t₁ t₂) :
    let S₀ := insert d.s (T.neighborSet d.s)
    let UA := ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s; let UB := ⋃ y ∈ d.ℬ, T.bridgeReachSet y d.s
    Disjoint UA UB ∧ (∀ w ∉ S₀, (w ∈ UA ∧ w ∉ UB) ∨ (w ∈ UB ∧ w ∉ UA)) ∧ (UA ∩ S₀ = d.𝒜) ∧
    (∀ {p w : W}, T.Adj p w → w ∉ S₀ →
      (p ∈ S₀ → (p ∈ d.𝒜 ∧ w ∈ UA) ∨ (p ∈ d.ℬ ∧ w ∈ UB)) ∧ (p ∉ S₀ → (p ∈ UA ↔ w ∈ UA))) := by
  intro S₀ UA UB
  have hdisj : Disjoint UA UB := Set.disjoint_left.mpr fun w hwA hwB ↦ by
    simp only [UA, UB, Set.mem_iUnion, exists_prop] at hwA hwB
    obtain ⟨y₁, hy₁, hwy₁⟩ := hwA; obtain ⟨y₂, hy₂, hwy₂⟩ := hwB
    have hne : y₁ ≠ y₂ := fun h ↦
      Set.disjoint_left.mp (Set.disjoint_union_right.mp d.hdisj_𝒜).1 hy₁ (h ▸ hy₂)
    exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet d.s
      (i := ⟨y₁, d.h𝒜_sub hy₁⟩) (j := ⟨y₂, d.hℬ_sub hy₂⟩)
      (fun h ↦ hne (Subtype.mk.inj h))) hwy₁ hwy₂
  have hcompl : ∀ w ∉ S₀, (w ∈ UA ∧ w ∉ UB) ∨ (w ∈ UB ∧ w ∉ UA) := fun w hw ↦ by
    have hw_univ : w ∈ ({d.s}ᶜ : Set W) := fun h ↦ hw (Set.mem_insert_iff.mpr (Or.inl h))
    rw [← hT.biUnion_bridgeReachSet_neighborSet d.s] at hw_univ
    simp only [Set.mem_iUnion, mem_neighborSet] at hw_univ; obtain ⟨y, hsy, hwy⟩ := hw_univ
    rcases (d.hunion.symm ▸ hsy : y ∈ d.𝒜 ∪ (d.ℬ ∪ d.𝒮)) with hy𝒜 | hyℬ | hy𝒮
    · exact Or.inl ⟨Set.mem_biUnion hy𝒜 hwy, fun hwB ↦
        Set.disjoint_left.mp hdisj (Set.mem_biUnion hy𝒜 hwy) hwB⟩
    · exact Or.inr ⟨Set.mem_biUnion hyℬ hwy, fun hwA ↦
        Set.disjoint_left.mp hdisj hwA (Set.mem_biUnion hyℬ hwy)⟩
    · rw [d.h𝒮_sing y hy𝒮, Set.mem_singleton_iff] at hwy
      exact False.elim (hw (Set.mem_insert_of_mem d.s (hwy ▸ hsy)))
  have hUA_S₀ : UA ∩ S₀ = d.𝒜 := by
    ext w; simp only [UA, S₀, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_insert_iff,
      mem_neighborSet]
    refine ⟨fun ⟨⟨y, hy𝒜, hwy⟩, hws⟩ ↦ ?_, fun hw𝒜 ↦
      ⟨⟨w, hw𝒜, T.self_mem_bridgeReachSet w d.s⟩, Or.inr (d.h𝒜_sub hw𝒜)⟩⟩
    rcases hws with rfl | hsw
    · exact False.elim ((hT.isBridge_of_adj (d.h𝒜_sub hy𝒜)).notMem_bridgeReachSet_swap hwy)
    · exact (by_contra fun hne ↦ Set.disjoint_left.mp
        (hT.pairwise_disjoint_bridgeReachSet_neighborSet d.s (i := ⟨w, hsw⟩)
          (j := ⟨y, d.h𝒜_sub hy𝒜⟩) (fun h ↦ hne (Subtype.mk.inj h)))
        (T.self_mem_bridgeReachSet w d.s) hwy : w = y) ▸ hy𝒜
  refine ⟨hdisj, hcompl, hUA_S₀, fun {p w} hpw hwS₀ ↦ ?_⟩
  have hws : w ≠ d.s := fun h ↦ hwS₀ (Set.mem_insert_iff.mpr (Or.inl h))
  have hdel_adj : ∀ {y : W}, p ≠ d.s → (T.deleteEdges {s(y, d.s)}).Adj p w := fun hps ↦
    deleteEdges_adj.mpr ⟨hpw, fun heq ↦
      (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq)).elim (fun h ↦ hws h.2) (fun h ↦ hps h.1)⟩
  refine ⟨fun hpS₀ ↦ ?_, fun hp_not_S₀ ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hpS₀ with rfl | hpN
    · exact False.elim (hwS₀ (Set.mem_insert_of_mem d.s hpw))
    · have hw_reach : w ∈ T.bridgeReachSet p d.s := mem_bridgeReachSet.mpr
        (Adj.reachable (hdel_adj fun h ↦ T.loopless.irrefl d.s (h ▸ hpN)))
      rcases (d.hunion.symm ▸ hpN : p ∈ d.𝒜 ∪ (d.ℬ ∪ d.𝒮)) with hp𝒜 | hpℬ | hp𝒮
      · exact Or.inl ⟨hp𝒜, Set.mem_biUnion hp𝒜 hw_reach⟩
      · exact Or.inr ⟨hpℬ, Set.mem_biUnion hpℬ hw_reach⟩
      · rw [d.h𝒮_sing p hp𝒮, Set.mem_singleton_iff] at hw_reach
        exact False.elim (hwS₀ (Set.mem_insert_of_mem d.s (hw_reach ▸ hpN)))
  · have hps : p ≠ d.s := fun h ↦ hp_not_S₀ (Set.mem_insert_iff.mpr (Or.inl h))
    have hsame : ∀ y ∈ T.neighborSet d.s,
        p ∈ T.bridgeReachSet y d.s ↔ w ∈ T.bridgeReachSet y d.s := fun _ _ ↦ by
      rw [mem_bridgeReachSet, mem_bridgeReachSet]
      exact ⟨fun h ↦ h.trans (Adj.reachable (hdel_adj hps)),
        fun h ↦ h.trans (Adj.reachable (hdel_adj hps).symm)⟩
    simp only [UA, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨y, hy, hpy⟩ ↦ ⟨y, hy, (hsame y (d.h𝒜_sub hy)).mp hpy⟩,
      fun ⟨y, hy, hwy⟩ ↦ ⟨y, hy, (hsame y (d.h𝒜_sub hy)).mpr hwy⟩⟩

private lemma CentroidDecomp.ncard_bounds {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) (d : CentroidDecomp T I₂ t₁ t₂) :
    (((⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s) ∩ I₂).ncard : ℝ) ≤
      (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ) ∧
    (d.s ∈ I₁ → d.𝒜.ncard ≤ t₁ ∧ ((d.ℬ ∪ d.𝒮).ncard : ℝ) ≤ (t₂ : ℝ) / 3) ∧
    (d.s ∈ I₂ → d.𝒜.ncard ≤ t₁ ∧ (d.ℬ ∪ d.𝒮).ncard ≤ t₁) := by
  classical
  have := Fintype.ofFinite W
  let UA := ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s; let UB := ⋃ y ∈ d.ℬ, T.bridgeReachSet y d.s
  have hdisj_AB : Disjoint (UA ∩ I₂) (UB ∩ I₂) :=
    (d.bridge_props hT.isTree).1.mono Set.inter_subset_left Set.inter_subset_left
  have hsum_I₂ : ((UA ∩ I₂).ncard : ℝ) + ((UB ∩ I₂).ncard : ℝ) ≤ (t₂ : ℝ) := by
    exact_mod_cast (by
      rw [← Set.ncard_union_eq hdisj_AB (Set.toFinite _) (Set.toFinite _), ← hc₂]
      exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite I₂) : (UA ∩ I₂).ncard + (UB ∩ I₂).ncard ≤ t₂)
  have hUB_eq : (⋃ y ∈ d.ℬ, T.bridgeReachSet y d.s ∩ I₂) = UB ∩ I₂ := by
    ext w; simp only [UB, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]; tauto
  have hA_I₂_le : ((UA ∩ I₂).ncard : ℝ) ≤ (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ) := by
    have := d.hℬ_I₂; rw [hUB_eq] at this; linarith
  refine ⟨hA_I₂_le, fun hs₁ ↦ ?_, fun hs₂ ↦ ?_⟩
  · have hnonsing_le : ∀ {X : Set W}, X ⊆ T.neighborSet d.s →
        (∀ y ∈ X, 2 ≤ (T.bridgeReachSet y d.s).ncard) → X.ncard ≤ t₁ := fun {X} hX_sub hX2 ↦ by
      have hw_ex : ∀ y : X, ∃ w : W, T.Adj y.1 w ∧ w ≠ d.s := fun y ↦ by_contra fun hnone ↦ by
        push Not at hnone
        have hsing : T.bridgeReachSet y.1 d.s = {y.1} := by
          ext z; simp only [mem_bridgeReachSet, Set.mem_singleton_iff]
          refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ Reachable.refl _⟩
          cases p with
          | nil => rfl
          | @cons _ u _ hadj _ =>
            obtain ⟨hyw, hdel⟩ := deleteEdges_adj.mp hadj
            exact False.elim (hdel (by rw [hnone u hyw, Sym2.eq_swap]; rfl))
        have := hX2 y.1 y.2; rw [hsing, Set.ncard_singleton] at this; omega
      let f : X → W := fun y ↦ (hw_ex y).choose
      have hf_reach : ∀ y : X, f y ∈ T.bridgeReachSet y.1 d.s := fun y ↦ by
        rw [mem_bridgeReachSet]
        refine Adj.reachable (deleteEdges_adj.mpr ⟨(hw_ex y).choose_spec.1, fun heq ↦ ?_⟩)
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hws⟩ | ⟨_, hwy⟩
        · exact (hw_ex y).choose_spec.2 hws
        · exact (hw_ex y).choose_spec.1.ne hwy.symm
      have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet d.s
          (i := ⟨y₁.1, hX_sub y₁.2⟩) (j := ⟨y₂.1, hX_sub y₂.2⟩)
          (fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)))) (hf_reach y₁) (heq ▸ hf_reach y₂)
      rw [← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective hf_inj, ← hc₁]
      exact Set.ncard_le_ncard (fun _ ⟨y, hy⟩ ↦ hy ▸ hBip.symm.mem_of_mem_adj
        (hBip.mem_of_mem_adj hs₁ (hX_sub y.2)) (hw_ex y).choose_spec.1) (Set.toFinite I₁)
    have hℬ_r : (d.ℬ.ncard : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr (hnonsing_le d.hℬ_sub d.hℬ_nonsing)
    have h𝒮_sub_leaves : d.𝒮 ⊆ {y : W | y ∈ T.neighborSet d.s ∧ T.IsLeaf y ∧ y ∈ I₂} :=
      fun y hy ↦ ⟨d.h𝒮_sub hy, d.h𝒮_leaf y hy, hBip.mem_of_mem_adj hs₁ (d.h𝒮_sub hy)⟩
    have h𝒮_le : (d.𝒮.ncard : ℝ) ≤ (t₂ : ℝ) / 4 :=
      (Nat.cast_le.mpr (Set.ncard_le_ncard h𝒮_sub_leaves (Set.toFinite _))).trans
        (le_of_not_gt ((isTreeCenter_iff (T := T) (I₂ := I₂) (t₂ := t₂) (c := d.s)).mp.mt
          (hno_center d.s)))
    have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have hunion_le : ((d.ℬ ∪ d.𝒮).ncard : ℝ) ≤ (d.ℬ.ncard : ℝ) + (d.𝒮.ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le d.ℬ d.𝒮
    exact ⟨hnonsing_le d.h𝒜_sub d.h𝒜_nonsing, by linarith⟩
  · have hN_le : (T.neighborSet d.s).ncard ≤ t₁ :=
      (Set.ncard_le_ncard (fun y hy ↦ hBip.symm.mem_of_mem_adj hs₂ hy)
        (Set.toFinite I₁)).trans_eq hc₁
    exact ⟨(Set.ncard_le_ncard d.h𝒜_sub (Set.toFinite _)).trans hN_le,
      (Set.ncard_le_ncard (Set.union_subset d.hℬ_sub d.h𝒮_sub) (Set.toFinite _)).trans hN_le⟩

private lemma exists_extend_centroid_target {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    {I₁ I₂ : Set W} (hc₁ : I₁.ncard = t₁)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' : Finset (Fin n)} (hdisj : Disjoint C' D') {u : Fin n}
    (d : CentroidDecomp T I₂ t₁ t₂)
    {N_C N_D J_C J_D : Set W}
    (hNC_ND_union : N_C ∪ N_D = T.neighborSet d.s) (hNC_ND_disj : Disjoint N_C N_D)
    (hNC_le : N_C.ncard ≤ (H.neighborFinset u ∩ C').card)
    (hND_le : N_D.ncard ≤ (H.neighborFinset u ∩ D').card)
    (hJC_le : (J_C.ncard : ℝ) ≤ (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ))
    (hJD_le : (J_D.ncard : ℝ) ≤ (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ))
    (hNC_sub : N_C ⊆ J_C ∪ I₁) (hND_sub : N_D ⊆ J_D ∪ I₁)
    (toD : W → Prop) [DecidablePred toD]
    (h_not_toD : ∀ w ∉ insert d.s (T.neighborSet d.s), ¬ toD w → w ∈ J_C ∪ I₁)
    (h_toD : ∀ w ∉ insert d.s (T.neighborSet d.s), toD w → w ∈ J_D ∪ I₁)
    (hstep : ∀ w ∉ insert d.s (T.neighborSet d.s), ∀ p : W, T.Adj p w →
      ∀ (φ₀ : (T.induce (insert d.s (T.neighborSet d.s))).Copy H),
        φ₀ ⟨d.s, Set.mem_insert d.s _⟩ = u →
        (∀ y : ↥(insert d.s (T.neighborSet d.s)), y.1 ∈ N_C → φ₀ y ∈ C'.erase u) →
        (∀ y : ↥(insert d.s (T.neighborSet d.s)), y.1 ∈ N_D → φ₀ y ∈ D'.erase u) →
        ∀ u_p : Fin n, (∀ hp : p ∈ insert d.s (T.neighborSet d.s), u_p = φ₀ ⟨p, hp⟩) →
        (p ∉ insert d.s (T.neighborSet d.s) →
          u_p ∈ if toD p then ((D'.erase u : Finset (Fin n)) : Set (Fin n))
            else ((C'.erase u : Finset (Fin n)) : Set (Fin n))) →
        (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
          ((H.neighborSet u_p ∩ (if toD w then ((D'.erase u : Finset (Fin n)) : Set (Fin n))
            else ((C'.erase u : Finset (Fin n)) : Set (Fin n)))).ncard : ℝ)) :
    T ⊑ H := by
  classical
  have := Fintype.ofFinite W
  let S₀ : Set W := insert d.s (T.neighborSet d.s)
  have hS₀_tree : (T.induce S₀).IsTree :=
    IsTree.isTree_induce_insert_subset_neighborSet hT.isTree d.s Set.Subset.rfl
  have huniv_tree : (T.induce (Set.univ : Set W)).IsTree :=
    SimpleGraph.Iso.isTree_iff (⟨⟨Subtype.val, fun w ↦ ⟨w, Set.mem_univ w⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :
      T.induce (Set.univ : Set W) ≃g T) |>.mpr hT.isTree
  obtain ⟨φ₀, hφ₀_s, hφ₀_C, hφ₀_D⟩ :=
    exists_star_copy_of_split hT.isTree d.s hNC_ND_union hNC_ND_disj H hdisj hNC_le hND_le
  let C_er : Set (Fin n) := ((C'.erase u : Finset (Fin n)) : Set (Fin n))
  let D_er : Set (Fin n) := ((D'.erase u : Finset (Fin n)) : Set (Fin n))
  let target : W → Set (Fin n) := fun w ↦ if toD w then D_er else C_er
  have hdisj_er : Disjoint C_er D_er :=
    Finset.disjoint_coe.mpr (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  have hs_not_er : ∀ {X : Finset (Fin n)} (x : S₀),
      φ₀ x ∈ ((X.erase u : Finset (Fin n)) : Set (Fin n)) → x.1 ∈ N_C ∪ N_D := fun x hxX ↦
    hNC_ND_union.symm ▸ (Set.mem_insert_iff.mp x.2).resolve_left fun h ↦ by
      rw [show x = ⟨d.s, Set.mem_insert d.s _⟩ from Subtype.ext h, hφ₀_s] at hxX; simp at hxX
  have hside : ∀ {X_er : Set (Fin n)} {N_X J_X : Set W},
      (∀ x : S₀, φ₀ x ∈ X_er → x.1 ∈ N_X) → N_X ⊆ J_X ∪ I₁ →
      (∀ w ∉ S₀, ¬ Disjoint (target w) X_er → w ∈ J_X ∪ I₁) →
      (J_X.ncard : ℝ) ≤ (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ) →
      ({x : S₀ | φ₀ x ∈ X_er}.ncard : ℝ) +
        ({x ∈ (Set.univ \ S₀) | ¬ Disjoint (target x) X_er}.ncard : ℝ) ≤
        (3 / 4 : ℝ) * (t₂ : ℝ) + (3 / 2 : ℝ) * (t₁ : ℝ) := by
    intro X_er N_X J_X hNX hNX_sub htgt_X hJX
    let B₀ : Set W := Subtype.val '' {x : S₀ | φ₀ x ∈ X_er}
    let B₁ : Set W := {x ∈ (Set.univ \ S₀) | ¬ Disjoint (target x) X_er}
    have hdisj_B : Disjoint B₀ B₁ :=
      Set.disjoint_left.mpr fun _ ⟨x, _, hxw⟩ hw₁ ↦ hw₁.1.2 (hxw ▸ x.2)
    have hnat : {x : S₀ | φ₀ x ∈ X_er}.ncard + B₁.ncard ≤ J_X.ncard + t₁ := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; change B₀.ncard + B₁.ncard ≤ _
      rw [← Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _), ← hc₁]
      refine (Set.ncard_le_ncard (Set.union_subset ?_ ?_) (Set.toFinite _)).trans
        (Set.ncard_union_le _ _)
      · rintro w ⟨x, hx, rfl⟩; exact hNX_sub (hNX x hx)
      · rintro w ⟨⟨_, hwS₀⟩, hnd⟩; exact htgt_X w hwS₀ hnd
    have hnat_r : ({x : S₀ | φ₀ x ∈ X_er}.ncard : ℝ) + (B₁.ncard : ℝ) ≤
        (J_X.ncard : ℝ) + (t₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hS₀_C_le := hside (X_er := C_er) (N_X := N_C) (J_X := J_C)
    (fun x hxC ↦ (hs_not_er x hxC).resolve_right fun hxND ↦
      Set.disjoint_left.mp hdisj_er hxC (hφ₀_D x hxND)) hNC_sub
    (fun w hwS₀ hnd ↦ h_not_toD w hwS₀ fun hD ↦
      hnd (by simp only [target, hD, ↓reduceIte]; exact hdisj_er.symm)) hJC_le
  have hS₀_D_le := hside (X_er := D_er) (N_X := N_D) (J_X := J_D)
    (fun x hxD ↦ (hs_not_er x hxD).resolve_left fun hxNC ↦
      Set.disjoint_left.mp hdisj_er (hφ₀_C x hxNC) hxD) hND_sub
    (fun w hwS₀ hnd ↦ h_toD w hwS₀ (by_contra fun hnD ↦
      hnd (by simp only [target, hnD, ↓reduceIte]; exact hdisj_er))) hJD_le
  obtain ⟨ψ, _, _⟩ := exists_extend_forest_copy_greedy hT.isTree hS₀_tree huniv_tree
    (Set.subset_univ S₀) φ₀ target (fun w ⟨_, hwS₀⟩ p _ hpw u_p hu₀ hu_not ↦ by
      have hoverlap_le :
          ({x ∈ (Set.univ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard : ℝ) ≤
          ({x ∈ (Set.univ \ S₀) | ¬ Disjoint (target x) (target w)}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1.1, hx.2⟩) (Set.toFinite _))
      have hRHS := hstep w hwS₀ p hpw φ₀ hφ₀_s hφ₀_C hφ₀_D u_p hu₀ hu_not
      have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
      refine (Nat.cast_lt (α := ℝ)).mp ?_; rw [Nat.cast_add]
      by_cases hwD : toD w
      · have htw : target w = D_er := by simp [target, hwD]
        rw [htw] at hoverlap_le ⊢
        have hR : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
            ((H.neighborSet u_p ∩ D_er).ncard : ℝ) := by simpa [D_er, hwD] using hRHS
        dsimp only [D_er] at hS₀_D_le; linarith
      · have htw : target w = C_er := by simp [target, hwD]
        rw [htw] at hoverlap_le ⊢
        have hR : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
            ((H.neighborSet u_p ∩ C_er).ncard : ℝ) := by simpa [C_er, hwD] using hRHS
        dsimp only [C_er] at hS₀_C_le; linarith)
  exact ⟨⟨⟨fun w ↦ ψ ⟨w, Set.mem_univ w⟩, fun h ↦ ψ.toHom.map_rel h⟩,
    fun _ _ h ↦ congrArg Subtype.val (ψ.injective h)⟩⟩

private lemma card_erased_inter_ge {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {X : Finset (Fin n)} {u v : Fin n}
    (hv : (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((H.neighborFinset v ∩ X).card : ℝ)) :
    (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborSet v ∩ ((X.erase u : Finset (Fin n)) : Set (Fin n))).ncard : ℝ) := by
  have hsub : H.neighborFinset v ∩ X ⊆ insert u (H.neighborFinset v ∩ X.erase u) := fun z hz ↦ by
    obtain ⟨hzv, hzX⟩ := Finset.mem_inter.mp hz
    by_cases hzu : z = u
    · exact Finset.mem_insert.mpr (Or.inl hzu)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzX⟩⟩)
  have hcard : ((H.neighborFinset v ∩ X).card : ℝ) ≤
      1 + ((H.neighborFinset v ∩ X.erase u).card : ℝ) := by
    have := Finset.card_le_card hsub
    have := Finset.card_insert_le u (H.neighborFinset v ∩ X.erase u)
    exact_mod_cast (by omega :
      (H.neighborFinset v ∩ X).card ≤ 1 + (H.neighborFinset v ∩ X.erase u).card)
  have heq : ((H.neighborFinset v ∩ X.erase u : Finset (Fin n)) : Set (Fin n)) =
      H.neighborSet v ∩ ((X.erase u : Finset (Fin n)) : Set (Fin n)) := by ext z; simp
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  rw [← heq, Set.ncard_coe_finset]; linarith

private lemma CentroidDecomp.compl_I₂_le {W : Type*} [Finite W] {T : SimpleGraph W}
    {I₂ : Set W} {t₁ t₂ : ℕ} (hc₂ : I₂.ncard = t₂) (d : CentroidDecomp T I₂ t₁ t₂) :
    ((I₂ \ ((⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s) ∩ I₂)).ncard : ℝ) ≤
      (3 / 4 : ℝ) * (t₂ : ℝ) + (1 / 2 : ℝ) * (t₁ : ℝ) := by
  let UA := ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s
  have h1 := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_right : UA ∩ I₂ ⊆ I₂) (Set.toFinite I₂)
  rw [hc₂] at h1
  have h1r : ((I₂ \ (UA ∩ I₂)).ncard : ℝ) + ((UA ∩ I₂).ncard : ℝ) = (t₂ : ℝ) := by exact_mod_cast h1
  have hUA_eq : (⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s ∩ I₂) = UA ∩ I₂ := by
    ext w; simp only [UA, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]; tauto
  have h𝒜_I₂ := d.h𝒜_I₂; rw [hUA_eq] at h𝒜_I₂; linarith

private lemma CentroidDecomp.notMem_UA_of_mem_BS {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {I₂ : Set W} {t₁ t₂ : ℕ} (d : CentroidDecomp T I₂ t₁ t₂) {z : W}
    (hz : z ∈ d.ℬ ∪ d.𝒮) : z ∉ ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s := fun hzA ↦
  Set.disjoint_left.mp d.hdisj_𝒜
    ((d.bridge_props hT).2.2.1 ▸ ⟨hzA, Set.mem_insert_of_mem d.s
      ((Set.union_subset d.hℬ_sub d.h𝒮_sub) hz)⟩) hz

private lemma not_bipartite_split_of_no_center {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (H₁ : SimpleGraph (Fin n)) [DecidableRel H₁.Adj] (hnoH₁ : ¬ (T ⊑ H₁))
    (C' D' : Finset (Fin n)) (hdisj : Disjoint C' D')
    (hC'deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset x ∩ D').card : ℝ))
    (hD'deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset y ∩ C').card : ℝ))
    (u : Fin n) :
    ¬ ((t₁ : ℝ) ≤ ((H₁.neighborFinset u ∩ C').card : ℝ) ∧
       (t₂ : ℝ) / 3 ≤ ((H₁.neighborFinset u ∩ D').card : ℝ)) := by classical
  rintro ⟨huC, huD⟩
  let d := mkCentroidDecomp hT ht₁ h500 hBip hc₁ hc₂ hno_center
  let S₀ : Set W := insert d.s (T.neighborSet d.s)
  let UA : Set W := ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s
  obtain ⟨hdisj_AB, _, _, hstep_bridge⟩ := d.bridge_props hT.isTree
  obtain ⟨hA_I₂_le, hs₁_bds, hs₂_bds⟩ := d.ncard_bounds hT h500 hBip hc₁ hc₂ hno_center
  let toD : W → Prop := fun w ↦ ¬ (w ∈ UA ↔ w ∈ I₂)
  have hiff_opp : ∀ {P1 Q1 P2 Q2 : Prop},
      (P1 ↔ P2) → (Q1 ↔ ¬ Q2) → ((P1 ↔ Q1) ↔ ¬ (P2 ↔ Q2)) := fun hP hQ ↦ by tauto
  have hnot_toD_mem : ∀ w, ¬ toD w → w ∈ (UA ∩ I₂) ∪ I₁ := fun w hn ↦
    (Set.eq_univ_iff_forall.mp hcov w).elim Or.inr fun hw₂ ↦
      Or.inl ⟨(Classical.not_not.mp hn).mpr hw₂, hw₂⟩
  have htoD_mem : ∀ w, toD w → w ∈ (I₂ \ (UA ∩ I₂)) ∪ I₁ := fun w hD ↦
    (Set.eq_univ_iff_forall.mp hcov w).elim Or.inr fun hw₂ ↦
      Or.inl ⟨hw₂, fun hmem ↦ hD ⟨fun _ ↦ hw₂, fun _ ↦ hmem.1⟩⟩
  have hrun : ∀ {N_C N_D : Set W}, N_C ∪ N_D = T.neighborSet d.s → Disjoint N_C N_D →
      N_C.ncard ≤ (H₁.neighborFinset u ∩ C').card →
      N_D.ncard ≤ (H₁.neighborFinset u ∩ D').card →
      (∀ z ∈ N_C, ¬ toD z) → (∀ z ∈ N_D, toD z) → False := by
    intro N_C N_D hNC_ND hNC_disj hNC_le hND_le hNC_par hND_par
    refine hnoH₁ (exists_extend_centroid_target hT ht₁ hc₁ H₁ hdisj d hNC_ND hNC_disj
      hNC_le hND_le hA_I₂_le (d.compl_I₂_le hc₂)
      (fun z hz ↦ hnot_toD_mem z (hNC_par z hz)) (fun z hz ↦ htoD_mem z (hND_par z hz))
      toD (fun w _ ↦ hnot_toD_mem w) (fun w _ ↦ htoD_mem w)
      (fun w hwS₀ p hpw φ₀ _ hφ₀_C hφ₀_D u_p hu₀ hu_not ↦ ?_))
    have hadj_I₂ : p ∈ I₂ ↔ w ∉ I₂ :=
      ⟨fun hp₂ hw₂ ↦ Set.disjoint_left.mp hBip.disjoint (hBip.symm.mem_of_mem_adj hp₂ hpw) hw₂,
       fun hw₂ ↦ hBip.mem_of_mem_adj
         ((Set.eq_univ_iff_forall.mp hcov w).resolve_right hw₂) hpw.symm⟩
    have hp_par : ¬ toD p ↔ toD w := by
      dsimp only [toD]; rw [Classical.not_not]
      by_cases hpS₀ : p ∈ S₀
      · rcases (hstep_bridge hpw hwS₀).1 hpS₀ with ⟨hp𝒜, hwA⟩ | ⟨hpℬ, hwB⟩
        · exact hiff_opp
            (iff_of_true (Set.mem_biUnion hp𝒜 (T.self_mem_bridgeReachSet p d.s)) hwA) hadj_I₂
        · exact hiff_opp (iff_of_false (d.notMem_UA_of_mem_BS hT.isTree (Or.inl hpℬ))
            (fun hwA ↦ Set.disjoint_left.mp hdisj_AB hwA hwB)) hadj_I₂
      · exact hiff_opp ((hstep_bridge hpw hwS₀).2 hpS₀) hadj_I₂
    have hside : (u_p ∈ C'.erase u ∧ toD w) ∨ (u_p ∈ D'.erase u ∧ ¬ toD w) := by
      by_cases hpS₀ : p ∈ S₀
      · have hps : p ≠ d.s := fun h ↦ hwS₀ (Set.mem_insert_of_mem d.s (h ▸ hpw))
        rcases (hNC_ND.symm ▸ (Set.mem_insert_iff.mp hpS₀).resolve_left hps :
            p ∈ N_C ∪ N_D) with hpC | hpD
        · exact Or.inl ⟨hu₀ hpS₀ ▸ hφ₀_C ⟨p, hpS₀⟩ hpC, hp_par.mp (hNC_par p hpC)⟩
        · exact Or.inr ⟨hu₀ hpS₀ ▸ hφ₀_D ⟨p, hpS₀⟩ hpD,
            fun htw ↦ hND_par p hpD (Classical.not_not.mp (hp_par.mpr htw))⟩
      · have hmem := hu_not hpS₀
        by_cases hpD : toD p
        · simp only [hpD, ↓reduceIte] at hmem
          exact Or.inr ⟨hmem, fun htw ↦ hpD (Classical.not_not.mp (hp_par.mpr htw))⟩
        · simp only [hpD, ↓reduceIte] at hmem
          exact Or.inl ⟨hmem, hp_par.mp hpD⟩
    rcases hside with ⟨hupC, htwD⟩ | ⟨hupD, htwC⟩
    · simpa [htwD] using card_erased_inter_ge ht₁ H₁ (hC'deg u_p (Finset.mem_of_mem_erase hupC))
    · simpa [htwC] using card_erased_inter_ge ht₁ H₁ (hD'deg u_p (Finset.mem_of_mem_erase hupD))
  rcases Set.eq_univ_iff_forall.mp hcov d.s with hs₁ | hs₂
  · exact hrun d.hunion d.hdisj_𝒜
      (Nat.cast_le.mp ((Nat.cast_le.mpr (hs₁_bds hs₁).1).trans huC))
      (Nat.cast_le.mp ((hs₁_bds hs₁).2.trans huD))
      (fun z hz ↦ Classical.not_not.mpr (iff_of_true
        (Set.mem_biUnion hz (T.self_mem_bridgeReachSet z d.s))
        (hBip.mem_of_mem_adj hs₁ (d.h𝒜_sub hz))))
      (fun z hz hiff ↦ d.notMem_UA_of_mem_BS hT.isTree hz
        (hiff.mpr (hBip.mem_of_mem_adj hs₁ (Set.union_subset d.hℬ_sub d.h𝒮_sub hz))))
  · have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
    have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    have h𝒜_r : (d.𝒜.ncard : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast (hs₂_bds hs₂).1
    exact hrun (Set.union_comm _ _ ▸ d.hunion) d.hdisj_𝒜.symm
      (Nat.cast_le.mp ((Nat.cast_le.mpr (hs₂_bds hs₂).2).trans huC))
      (Nat.cast_le.mp (by linarith : (d.𝒜.ncard : ℝ) ≤ ((H₁.neighborFinset u ∩ D').card : ℝ)))
      (fun z hz ↦ Classical.not_not.mpr (iff_of_false (d.notMem_UA_of_mem_BS hT.isTree hz)
        (Set.disjoint_left.mp hBip.disjoint
          (hBip.symm.mem_of_mem_adj hs₂ (Set.union_subset d.hℬ_sub d.h𝒮_sub hz)))))
      (fun z hz hiff ↦ Set.disjoint_left.mp hBip.disjoint
        (hBip.symm.mem_of_mem_adj hs₂ (d.h𝒜_sub hz))
        (hiff.mp (Set.mem_biUnion hz (T.self_mem_bridgeReachSet z d.s))))

private lemma not_clique_split_of_no_center {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (H₁ : SimpleGraph (Fin n)) [DecidableRel H₁ᶜ.Adj] (hnoH₁c : ¬ (T ⊑ H₁ᶜ))
    (C' D' : Finset (Fin n)) (hdisj : Disjoint C' D')
    (hC'min : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset x ∩ C').card : ℝ))
    (hD'min : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset y ∩ D').card : ℝ))
    (u : Fin n) :
    ¬ ((t₂ : ℝ) / 3 ≤ ((H₁ᶜ.neighborFinset u ∩ C').card : ℝ) ∧
       (t₁ : ℝ) ≤ ((H₁ᶜ.neighborFinset u ∩ D').card : ℝ)) := by classical
  rintro ⟨huC, huD⟩
  let d := mkCentroidDecomp hT ht₁ h500 hBip hc₁ hc₂ hno_center
  let S₀ : Set W := insert d.s (T.neighborSet d.s)
  let UA : Set W := ⋃ y ∈ d.𝒜, T.bridgeReachSet y d.s
  obtain ⟨hdisj_AB, _, _, hstep_bridge⟩ := d.bridge_props hT.isTree
  obtain ⟨hA_I₂_le, hs₁_bds, hs₂_bds⟩ := d.ncard_bounds hT h500 hBip hc₁ hc₂ hno_center
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have hNC_le : ((d.ℬ ∪ d.𝒮).ncard : ℝ) ≤ (t₂ : ℝ) / 3 :=
    (Set.eq_univ_iff_forall.mp hcov d.s).elim (fun h ↦ (hs₁_bds h).2) fun h ↦ by
      have : ((d.ℬ ∪ d.𝒮).ncard : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast (hs₂_bds h).2
      linarith
  have hND_le : d.𝒜.ncard ≤ t₁ :=
    (Set.eq_univ_iff_forall.mp hcov d.s).elim (fun h ↦ (hs₁_bds h).1) fun h ↦ (hs₂_bds h).1
  exact hnoH₁c (exists_extend_centroid_target hT ht₁ hc₁ H₁ᶜ hdisj d
    (Set.union_comm _ _ ▸ d.hunion) d.hdisj_𝒜.symm
    (Nat.cast_le.mp (hNC_le.trans huC)) (Nat.cast_le.mp ((Nat.cast_le.mpr hND_le).trans huD))
    (d.compl_I₂_le hc₂) hA_I₂_le
    (fun z hz ↦ (Set.eq_univ_iff_forall.mp hcov z).elim Or.inr fun hz₂ ↦
      Or.inl ⟨hz₂, fun hmem ↦ d.notMem_UA_of_mem_BS hT.isTree hz hmem.1⟩)
    (fun z hz ↦ (Set.eq_univ_iff_forall.mp hcov z).elim Or.inr fun hz₂ ↦
      Or.inl ⟨Set.mem_biUnion hz (T.self_mem_bridgeReachSet z d.s), hz₂⟩)
    (fun w ↦ w ∈ UA)
    (fun w _ hwA ↦ (Set.eq_univ_iff_forall.mp hcov w).elim Or.inr
      fun hw₂ ↦ Or.inl ⟨hw₂, fun hmem ↦ hwA hmem.1⟩)
    (fun w _ hwA ↦ (Set.eq_univ_iff_forall.mp hcov w).elim Or.inr fun hw₂ ↦ Or.inl ⟨hwA, hw₂⟩)
    (fun w hwS₀ p hpw φ₀ _ hφ₀_C hφ₀_D u_p hu₀ hu_not ↦ by
      have hsame_side : (u_p ∈ C'.erase u ∧ w ∉ UA) ∨ (u_p ∈ D'.erase u ∧ w ∈ UA) := by
        by_cases hpS₀ : p ∈ S₀
        · rcases (hstep_bridge hpw hwS₀).1 hpS₀ with ⟨hp𝒜, hwA⟩ | ⟨hpℬ, hwB⟩
          · exact Or.inr ⟨hu₀ hpS₀ ▸ hφ₀_D ⟨p, hpS₀⟩ hp𝒜, hwA⟩
          · exact Or.inl ⟨hu₀ hpS₀ ▸ hφ₀_C ⟨p, hpS₀⟩ (Or.inl hpℬ),
              fun hwA ↦ Set.disjoint_left.mp hdisj_AB hwA hwB⟩
        · have hsame := (hstep_bridge hpw hwS₀).2 hpS₀
          have hmem := hu_not hpS₀
          by_cases hpA : p ∈ UA
          · simp only [hpA, ↓reduceIte] at hmem; exact Or.inr ⟨hmem, hsame.mp hpA⟩
          · simp only [hpA, ↓reduceIte] at hmem
            exact Or.inl ⟨hmem, fun hwA ↦ hpA (hsame.mpr hwA)⟩
      rcases hsame_side with ⟨hupC, hwA⟩ | ⟨hupD, hwA⟩
      · simpa [hwA] using card_erased_inter_ge ht₁ H₁ᶜ (hC'min u_p (Finset.mem_of_mem_erase hupC))
      · simpa [hwA] using card_erased_inter_ge ht₁ H₁ᶜ (hD'min u_p (Finset.mem_of_mem_erase hupD))))

end CentripetalExclusions

/-! ### 5. Refinement to Approximate Extremal Partition (`lines 434–441`) -/

section FinalRefinement

private lemma exists_isApproxExtremalPartition_of_dense_bipartite {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) (hn_lo : 2 * t₂ - 1 ≤ n)
    (H₁ : SimpleGraph (Fin n)) [DecidableRel H₁.Adj]
    (hnoH₁ : ¬ (T ⊑ H₁)) (hnoH₁c : ¬ (T ⊑ H₁ᶜ))
    {C' D' : Finset (Fin n)} (hdisj : Disjoint C' D')
    (hC'card : (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (C'.card : ℝ))
    (hD'card : (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (D'.card : ℝ))
    (hC'deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset x ∩ D').card : ℝ))
    (hD'deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset y ∩ C').card : ℝ)) :
    ∃ C D : Finset (Fin n), IsApproxExtremalPartition H₁ᶜ t₁ C D ∧ C.card ≤ D.card := by classical
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hno_bip := not_bipartite_split_of_no_center hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center H₁ hnoH₁
  have hno_clq := not_clique_split_of_no_center hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center H₁ hnoH₁c
  have hH₁cc : ∀ z : Fin n, (H₁ᶜ)ᶜ.neighborFinset z = H₁.neighborFinset z := fun z ↦ by ext w; simp
  have hC'3 : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset x ∩ D').card : ℝ) := fun x hx ↦ by have := hC'deg x hx; linarith
  have hD'3 : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset y ∩ C').card : ℝ) := fun y hy ↦ by have := hD'deg y hy; linarith
  have hmax_of_no_bip : ∀ {X Y : Finset (Fin n)}, Disjoint X Y →
      (∀ x ∈ X, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((H₁.neighborFinset x ∩ Y).card : ℝ)) →
      (∀ y ∈ Y, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((H₁.neighborFinset y ∩ X).card : ℝ)) →
      ∀ x ∈ X, (H₁.neighborFinset x ∩ X).card < t₁ := fun hXY hX hY x hx ↦ by_contra fun hge ↦
    hno_bip _ _ hXY hX hY x ⟨Nat.cast_le.mpr (not_lt.mp hge), by have := hX x hx; linarith⟩
  have herase_r : ∀ (X : Finset (Fin n)) (z : Fin n),
      (X.card : ℝ) ≤ ((X.erase z).card : ℝ) + 1 := fun X z ↦ by
    have := Finset.pred_card_le_card_erase (s := X) (a := z)
    exact_mod_cast (by omega : X.card ≤ (X.erase z).card + 1)
  have hcompl_deg : ∀ {X : Finset (Fin n)} {H : SimpleGraph (Fin n)}
      [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj],
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (X.card : ℝ) →
      ∀ z : Fin n, (H.neighborFinset z ∩ X).card < t₁ →
        (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset z ∩ X).card : ℝ) := by
    intro X H _ _ hX z hz
    have h1r : ((X.erase z).card : ℝ) ≤
        ((H.neighborFinset z ∩ X).card : ℝ) + ((Hᶜ.neighborFinset z ∩ X).card : ℝ) := by
      exact_mod_cast card_subset_le_neighborFinset_add_compl H X z
    have h2 := herase_r X z
    have hzr : ((H.neighborFinset z ∩ X).card : ℝ) + 1 ≤ (t₁ : ℝ) :=
      by exact_mod_cast (by omega : (H.neighborFinset z ∩ X).card + 1 ≤ t₁)
    linarith
  have hC'min : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset x ∩ C').card : ℝ) :=
    fun x hx ↦ hcompl_deg hC'card x (hmax_of_no_bip hdisj hC'3 hD'3 x hx)
  have hD'min : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset y ∩ D').card : ℝ) :=
    fun y hy ↦ hcompl_deg hD'card y (hmax_of_no_bip hdisj.symm hD'3 hC'3 y hy)
  have hhalf_side : ∀ {X : Finset (Fin n)},
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (X.card : ℝ) → ∀ u : Fin n,
        (t₂ : ℝ) / 3 ≤ ((H₁.neighborFinset u ∩ X).card : ℝ) ∨
        (t₂ : ℝ) / 3 ≤ ((H₁ᶜ.neighborFinset u ∩ X).card : ℝ) := by
    intro X hX u
    have h1r : ((X.erase u).card : ℝ) ≤
        ((H₁.neighborFinset u ∩ X).card : ℝ) + ((H₁ᶜ.neighborFinset u ∩ X).card : ℝ) := by
      exact_mod_cast card_subset_le_neighborFinset_add_compl H₁ X u
    have h2 := herase_r X u
    exact (le_total ((t₂ : ℝ) / 3) ((H₁.neighborFinset u ∩ X).card : ℝ)).elim Or.inl
      fun h ↦ Or.inr (by linarith)
  have hu_dich : ∀ u : Fin n,
      ((H₁ᶜ.neighborFinset u ∩ D').card < t₁ ∧ (H₁.neighborFinset u ∩ C').card < t₁) ∨
      ((H₁ᶜ.neighborFinset u ∩ C').card < t₁ ∧ (H₁.neighborFinset u ∩ D').card < t₁) := fun u ↦ by
    rcases hhalf_side hC'card u with huC | huCc <;> rcases hhalf_side hD'card u with huD | huDc
    · exact False.elim (hno_bip C' D' hdisj hC'3 hD'3 u ⟨by linarith, huD⟩)
    · exact Or.inr ⟨by_contra fun hge ↦ hno_clq D' C' hdisj.symm hD'min hC'min u
        ⟨huDc, Nat.cast_le.mpr (not_lt.mp hge)⟩,
        by_contra fun hge ↦ hno_bip D' C' hdisj.symm hD'3 hC'3 u
          ⟨Nat.cast_le.mpr (not_lt.mp hge), huC⟩⟩
    · exact Or.inl ⟨by_contra fun hge ↦ hno_clq C' D' hdisj hC'min hD'min u
        ⟨huCc, Nat.cast_le.mpr (not_lt.mp hge)⟩,
        by_contra fun hge ↦ hno_bip C' D' hdisj hC'3 hD'3 u
          ⟨Nat.cast_le.mpr (not_lt.mp hge), huD⟩⟩
    · exact False.elim (hno_clq C' D' hdisj hC'min hD'min u ⟨huCc, by linarith⟩)
  let C : Finset (Fin n) := Finset.univ.filter fun u ↦ (H₁ᶜ.neighborFinset u ∩ D').card < t₁
  let D : Finset (Fin n) := Finset.univ \ C
  have hdisjCD : Disjoint C D := Finset.disjoint_sdiff
  have hcovCD : C ∪ D = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
  have hC'C : C' ⊆ C := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    by_contra fun hge ↦ hno_clq C' D' hdisj hC'min hD'min x
      ⟨by have := hC'min x hx; linarith, Nat.cast_le.mpr (not_lt.mp hge)⟩⟩
  have hD'D : D' ⊆ D := fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyC ↦ by
    have : ((H₁ᶜ.neighborFinset y ∩ D').card : ℝ) < (t₁ : ℝ) :=
      Nat.cast_lt.mpr (Finset.mem_filter.mp hyC).2
    have := hD'min y hy; linarith⟩
  have hCcard : (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (C.card : ℝ) :=
    hC'card.trans (Nat.cast_le.mpr (Finset.card_le_card hC'C))
  have hDcard : (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (D.card : ℝ) :=
    hD'card.trans (Nat.cast_le.mpr (Finset.card_le_card hD'D))
  have hy_notC : ∀ {y}, y ∈ D → ¬ ((H₁ᶜ.neighborFinset y ∩ D').card < t₁) := fun {y} hy hlt ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
  have hCD_deg : ∀ x ∈ C, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset x ∩ D).card : ℝ) := fun x hx ↦ by
    have h1 := hcompl_deg hD'card x (Finset.mem_filter.mp hx).2; rw [hH₁cc] at h1
    exact h1.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hD'D)))
  have hDC_deg : ∀ y ∈ D, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁.neighborFinset y ∩ C).card : ℝ) := fun y hy ↦ by
    have h1 := hcompl_deg hC'card y ((hu_dich y).resolve_left fun h ↦ hy_notC hy h.1).1
    rw [hH₁cc] at h1
    exact h1.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hC'C)))
  have hCC_min : ∀ x ∈ C, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset x ∩ C).card : ℝ) := fun x hx ↦ by
    have hD_lt := ((hu_dich x).resolve_right fun h ↦ by
      have hD'x := hcompl_deg hD'card x (Finset.mem_filter.mp hx).2; rw [hH₁cc] at hD'x
      have : ((H₁.neighborFinset x ∩ D').card : ℝ) < (t₁ : ℝ) := Nat.cast_lt.mpr h.2
      linarith).2
    exact (hcompl_deg hC'card x hD_lt).trans
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hC'C)))
  have hDD_min : ∀ y ∈ D, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤
      ((H₁ᶜ.neighborFinset y ∩ D).card : ℝ) := fun y hy ↦
    (hcompl_deg hD'card y ((hu_dich y).resolve_left fun h ↦ hy_notC hy h.1).2).trans
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hD'D)))
  have hc_max_of_no_clq : ∀ {X Y : Finset (Fin n)}, Disjoint X Y →
      (∀ x ∈ X, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((H₁ᶜ.neighborFinset x ∩ X).card : ℝ)) →
      (∀ y ∈ Y, (3 / 4 : ℝ) * (t₂ : ℝ) + 3 * (t₁ : ℝ) ≤ ((H₁ᶜ.neighborFinset y ∩ Y).card : ℝ)) →
      ∀ x ∈ X, (H₁ᶜ.neighborFinset x ∩ Y).card < t₁ := fun hXY hX hY x hx ↦ by_contra fun hge ↦
    hno_clq _ _ hXY hX hY x ⟨by have := hX x hx; linarith, Nat.cast_le.mpr (not_lt.mp hge)⟩
  have hCD_c_max := hc_max_of_no_clq hdisjCD hCC_min hDD_min
  have hDC_c_max := hc_max_of_no_clq hdisjCD.symm hDD_min hCC_min
  have hcross_ge : ∀ {X Y : Finset (Fin n)}, Disjoint X Y →
      ∀ x ∈ X, (H₁ᶜ.neighborFinset x ∩ Y).card < t₁ →
      Y.card - (t₁ - 1) ≤ (H₁.neighborFinset x ∩ Y).card := fun {X Y} hdisjXY x hx hlt ↦ by
    have hsub : Y ⊆ (H₁.neighborFinset x ∩ Y) ∪ (H₁ᶜ.neighborFinset x ∩ Y) := fun y hy ↦
      (em (H₁.Adj x y)).elim
        (fun h ↦ Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(H₁.mem_neighborFinset x y).mpr h, hy⟩))
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨(H₁ᶜ.mem_neighborFinset x y).mpr
            ⟨fun e ↦ Finset.disjoint_left.mp hdisjXY hx (e ▸ hy), h⟩, hy⟩))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hside_le : ∀ {X Y : Finset (Fin n)}, Disjoint X Y →
      (3 / 4 : ℝ) * (t₂ : ℝ) + 4 * (t₁ : ℝ) ≤ (X.card : ℝ) →
      (∀ x ∈ X, (H₁ᶜ.neighborFinset x ∩ Y).card < t₁) →
      (∀ y ∈ Y, (H₁ᶜ.neighborFinset y ∩ X).card < t₁) →
      Y.card ≤ n / 2 + t₁ := fun {X Y} hdisjXY hX hXY hYX ↦ by_contra fun hgt ↦ by
    push Not at hgt
    have hX_big : 2 * t₁ ≤ X.card := by exact_mod_cast (by linarith : 2 * (t₁ : ℝ) ≤ (X.card : ℝ))
    refine hnoH₁ ⟨(exists_copy_into_bipartite hBip hT.isTree hcov hdisjXY
      (Finset.card_pos.mp (by omega : 0 < X.card))
      (fun x hx ↦ by have := hcross_ge hdisjXY x hx (hXY x hx); omega)
      (fun y hy ↦ by have := hcross_ge hdisjXY.symm y hy (hYX y hy); omega)).choose⟩
  have hCD_sum : C.card + D.card = n := by
    rw [← Finset.card_union_of_disjoint hdisjCD, hcovCD, Finset.card_univ, Fintype.card_fin]
  have hC_hi := hside_le hdisjCD.symm hDcard hDC_c_max hCD_c_max
  have hD_hi := hside_le hdisjCD hCcard hCD_c_max hDC_c_max
  have hpart_side : ∀ {X Y : Finset (Fin n)}, Disjoint X Y → X.card + Y.card = n →
      X.card ≤ n / 2 + t₁ → Y.card ≤ n / 2 + t₁ →
      ∀ v ∈ X, (H₁ᶜ.neighborFinset v ∩ Y).card < t₁ → (H₁.neighborFinset v ∩ X).card < t₁ →
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (((H₁ᶜ)ᶜ.neighborFinset v ∩ Y).card : ℝ) ∧
        (H₁ᶜ.neighborFinset v ∩ Y).card ≤ t₁ ∧
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((H₁ᶜ.neighborFinset v ∩ X).card : ℝ) :=
    fun {X Y} hdisjXY hsum hX_hi hY_hi v hv hXY_c hXX_max ↦ by
      rw [hH₁cc]
      have hY_lo : (n : ℝ) ≤ 2 * (Y.card : ℝ) + 2 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * Y.card + 2 * t₁)
      have hX_lo : (n : ℝ) ≤ 2 * (X.card : ℝ) + 2 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : n ≤ 2 * X.card + 2 * t₁)
      have hcr : (Y.card : ℝ) ≤ ((H₁.neighborFinset v ∩ Y).card : ℝ) + (t₁ : ℝ) := by
        have := hcross_ge hdisjXY v hv hXY_c
        exact_mod_cast (by omega : Y.card ≤ (H₁.neighborFinset v ∩ Y).card + t₁)
      have := herase_r X v
      have : ((X.erase v).card : ℝ) ≤ ((H₁.neighborFinset v ∩ X).card : ℝ) +
          ((H₁ᶜ.neighborFinset v ∩ X).card : ℝ) := by
        exact_mod_cast card_subset_le_neighborFinset_add_compl H₁ X v
      have : ((H₁.neighborFinset v ∩ X).card : ℝ) + 1 ≤ (t₁ : ℝ) := by
        exact_mod_cast (by omega : (H₁.neighborFinset v ∩ X).card + 1 ≤ t₁)
      exact ⟨by linarith, hXY_c.le, by linarith⟩
  have hpart : IsApproxExtremalPartition H₁ᶜ t₁ C D :=
    isApproxExtremalPartition_of H₁ᶜ hdisjCD hcovCD
      (fun v hv ↦ hpart_side hdisjCD hCD_sum hC_hi hD_hi v hv
        (hCD_c_max v hv) (hmax_of_no_bip hdisjCD hCD_deg hDC_deg v hv))
      (fun v hv ↦ hpart_side hdisjCD.symm (Nat.add_comm _ _ ▸ hCD_sum) hD_hi hC_hi v hv
        (hDC_c_max v hv) (hmax_of_no_bip hdisjCD.symm hDC_deg hCD_deg v hv))
  exact (le_total C.card D.card).elim (fun h ↦ ⟨C, D, hpart, h⟩) fun h ↦ ⟨D, C, hpart.symm, h⟩

end FinalRefinement

private lemma exists_delete_high_degree_full_bounds {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (hn : 2 * t₂ - 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (hnoB : ¬ (T ⊑ G)) (hnoR : ¬ (T ⊑ Gᶜ)) :
    ∃ Z : Finset (Fin n), Z.card ≤ 4 * t₁ - 2 ∧
      (∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
        ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
            ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
          ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
            (n : ℝ) / 2 + 2 * (t₁ : ℝ)) ∧
        ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
            ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
          ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
            (n : ℝ) / 2 + 2 * (t₁ : ℝ))) ∧
      (∀ v ∉ Z, (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (Gᶜ.degree v : ℝ)) := by
  let Z₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ≤ (G.degree v : ℝ)
  let Z₂ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ≤ (Gᶜ.degree v : ℝ)
  let Z := Z₁ ∪ Z₂
  have hZ₁ : Z₁.card ≤ 2 * t₁ - 1 :=
    Nat.le_sub_one_of_lt (card_high_degree_half_lt_of_not_copy hT ht₁ hn G hnoB)
  have hZ₂ : Z₂.card ≤ 2 * t₁ - 1 :=
    Nat.le_sub_one_of_lt (card_high_degree_half_lt_of_not_copy hT ht₁ hn Gᶜ hnoR)
  have hZcard : Z.card ≤ 4 * t₁ - 2 := by
    have := Finset.card_union_le Z₁ Z₂; change (Z₁ ∪ Z₂).card ≤ 4 * t₁ - 2; omega
  have hdeg_sum : ∀ v : Fin n, G.degree v + Gᶜ.degree v = n - 1 := fun v ↦ by
    have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr
      fun u h1 h2 ↦ ((Gᶜ.mem_neighborFinset v u).mp h2).2 ((G.mem_neighborFinset v u).mp h1)
    have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
      ext u; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (fun hG ↦ hG.ne.symm) (fun hGc ↦ hGc.1.symm),
        fun hne ↦ (em (G.Adj v u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
    rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hbound : ∀ (H K : SimpleGraph (Fin n)) [DecidableRel H.Adj] [DecidableRel K.Adj]
      (_ : ∀ w : Fin n, H.degree w + K.degree w = n - 1)
      (v : ((Zᶜ : Finset (Fin n)) : Set (Fin n))),
      (K.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 →
      (H.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 →
      ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
          ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
          (n : ℝ) / 2 + 2 * (t₁ : ℝ)) ∧
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (H.degree v.1 : ℝ) := fun H K _ _ hsum v hvK hvH ↦ by
    let H' := H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))
    have hbij : H'.degree v = (H.neighborFinset v.1 \ Z).card := by
      rw [← H'.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro x hx; exact Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset v.1 x.1).mpr
          ((H'.mem_neighborFinset v x).mp hx), Finset.mem_compl.mp (Finset.mem_coe.mp x.2)⟩
      · intro y hy; obtain ⟨hyH, hyZ⟩ := Finset.mem_sdiff.mp hy
        exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_compl.mpr hyZ)⟩,
          (H'.mem_neighborFinset v _).mpr ((H.mem_neighborFinset v.1 y).mp hyH), rfl⟩
    have hlo : H.degree v.1 - Z.card ≤ H'.degree v := by
      rw [hbij]; have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset v.1) Z
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.neighborFinset v.1)
        (s₂ := Z)); rw [H.card_neighborFinset_eq_degree] at h1; omega
    have hhi : H'.degree v ≤ H.degree v.1 := by
      rw [hbij, ← H.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.sdiff_subset
    have hK_int : (2 * (K.degree v.1 : ℤ)) < (n : ℤ) + 4 * (t₁ : ℤ) - 1 := by
      exact_mod_cast (by linarith : (2 * (K.degree v.1 : ℝ)) < (n : ℝ) + 4 * (t₁ : ℝ) - 1)
    have hdeg_lo : n ≤ 2 * H.degree v.1 + 4 * t₁ := by
      have := hsum v.1; have := hT.pos_right; omega
    have hZ_real : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2 := by
      have h' : (Z.card : ℝ) + 2 ≤ 4 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : Z.card + 2 ≤ 4 * t₁)
      linarith
    have hdeg_lo_real : (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (H.degree v.1 : ℝ) := by
      have h' : (n : ℝ) ≤ 2 * (H.degree v.1 : ℝ) + 4 * (t₁ : ℝ) := by exact_mod_cast hdeg_lo
      linarith
    have hlo_real : (H.degree v.1 : ℝ) - (Z.card : ℝ) ≤ (H'.degree v : ℝ) := by
      have h2 : (H.degree v.1 : ℝ) ≤ (H'.degree v : ℝ) + (Z.card : ℝ) := by
        exact_mod_cast (by omega : H.degree v.1 ≤ H'.degree v + Z.card)
      linarith
    have hhi_real : (H'.degree v : ℝ) ≤ (H.degree v.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨⟨by linarith, by linarith⟩, hdeg_lo_real⟩
  have hnotZ : ∀ v ∉ Z, (G.degree v : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ∧
      (Gᶜ.degree v : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 := fun v hv ↦
    ⟨lt_of_not_ge fun h ↦
        hv (Finset.mem_union_left Z₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
     lt_of_not_ge fun h ↦
        hv (Finset.mem_union_right Z₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
  refine ⟨Z, hZcard, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨hv1, hv2⟩ := hnotZ v.1 (Finset.mem_compl.mp (Finset.mem_coe.mp v.2))
    exact ⟨(hbound G Gᶜ hdeg_sum v hv2 hv1).1,
      (hbound Gᶜ G (fun w ↦ by rw [add_comm]; exact hdeg_sum w) v hv1 hv2).1⟩
  · obtain ⟨hv1, hv2⟩ := hnotZ v hv
    exact (hbound Gᶜ G (fun w ↦ by rw [add_comm]; exact hdeg_sum w)
      ⟨v, Finset.mem_coe.mpr (Finset.mem_compl.mpr hv)⟩ hv1 hv2).2

/-- **Lemma 3.4, Case 2 (`lines 373–441`)**: if `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
`500 * t₁ ≤ t₂`) with no center in `I₁`, `2 * t₂ - 1 ≤ n ≤ 2.01 * t₂`, and neither `G` nor
`Gᶜ` contains a copy of `T`, then either `G` or `Gᶜ` admits an approximate extremal partition
`(C, D)` at parameter `t₁` with `C.card ≤ D.card`. -/
theorem exists_isApproxExtremalPartition_of_no_center {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno_center : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (G : SimpleGraph (Fin n)) (hnoB : ¬ (T ⊑ G)) (hnoR : ¬ (T ⊑ Gᶜ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition G t₁ C D ∧ C.card ≤ D.card) ∨
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition Gᶜ t₁ C D ∧ C.card ≤ D.card) := by classical
  obtain ⟨Z, hZcard, hZdeg, hZdeg_full⟩ :=
    exists_delete_high_degree_full_bounds hT ht₁ hn_lo G hnoB hnoR
  obtain ⟨v, hvZ, hv_bad⟩ := exists_claim35_vertex hT ht₁ h500 hBip hcov hc₁ hc₂ hno_center
    hn_lo G hnoR hZcard (fun u ↦ (hZdeg u).2.1) hZdeg_full
  obtain ⟨H₁, _, hH₁_cases, C', D', hdisj, hC'card, hD'card, hC'deg, hD'deg⟩ :=
    exists_dense_bipartite_of_claim35 G ht₁ h500 hn_lo hn_hi hZcard hZdeg hvZ hv_bad
  have hnbr_eq : ∀ {A B : SimpleGraph (Fin n)} [DecidableRel A.Adj] [DecidableRel B.Adj],
      A = B → ∀ x : Fin n, A.neighborFinset x = B.neighborFinset x := fun h x ↦ by
    subst h; ext y; simp [mem_neighborFinset]
  rcases hH₁_cases with hH₁ | hH₁
  · simp only [hnbr_eq hH₁] at hC'deg hD'deg
    exact Or.inr (exists_isApproxExtremalPartition_of_dense_bipartite hT ht₁ h500
      hBip hcov hc₁ hc₂ hno_center hn_lo G hnoB hnoR hdisj hC'card hD'card hC'deg hD'deg)
  · simp only [hnbr_eq hH₁] at hC'deg hD'deg
    obtain ⟨C, D, hpart, hle⟩ := exists_isApproxExtremalPartition_of_dense_bipartite hT ht₁ h500
      hBip hcov hc₁ hc₂ hno_center hn_lo Gᶜ hnoR (by simpa using hnoB)
      hdisj hC'card hD'card hC'deg hD'deg
    exact Or.inl ⟨C, D, by simpa using hpart, hle⟩

end Papers.arxiv_2606_11410
