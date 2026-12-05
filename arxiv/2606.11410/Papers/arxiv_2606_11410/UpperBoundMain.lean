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

public import Papers.arxiv_2606_11410.UpperBoundMainCenterAux

/-!
# Upper Bound on Ramsey Numbers of Unbalanced Trees (Proposition 3.1)

Formalization of Section 3.2 (`Proposition \ref{mainlem}`, lines 239–241 and lines 443–507) of
Shagnik Das, Bruce Reed, and Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?*
(`arXiv:2606.11410`).

## Main declarations

- `exists_copy_of_center_of_approxExtremalPartition`:
  Case 2 (`lines 468–507`), embedding `T` into `G` when `T` has a center `c` via the `≥ m` and
  `< m` blue-neighbor branches.
- `exists_copy_of_approxExtremalPartition_large_D`:
  direct embedding when `2 * t₂ + 5 * t₁ ≤ n` (covering `1 ≤ t₁ ≤ 15` at `n = ⌊2.01 * t₂⌋₊`).
- `exists_monochromatic_copy_of_approxExtremalPartition`:
  combined conclusion `T ⊑ G ∨ T ⊑ Gᶜ` for Proposition 3.1 from an approximate extremal partition.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Proposition `\ref{mainlem}` (`lines 239–241`, `lines 443–507`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

section CaseCenter

private lemma exists_extend_one_bridgeReachSet {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : T.IsTree) {c : W} {𝒜 : Set W}
    (h𝒜 : 𝒜 ⊆ nonSingletonRoots T c)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C D : Finset (Fin n)} (hpart_disj : Disjoint C D)
    (hDdeg : ∀ y ∈ D, t₂ - 2 * t₁ ≤ (G.neighborFinset y ∩ D).card)
    {v x_next : Fin n} (hvC : v ∈ C) (hx_next_NC : x_next ∈ G.neighborFinset v ∩ C)
    (st : CenterBranchState T c 𝒜 G C D v)
    {y_next : W} (hy_next_root : y_next ∈ nonSingletonRoots T c)
    (hy_next_not_𝒜 : y_next ∉ 𝒜) (hy_next_not_ℬ : y_next ∉ st.ℬ)
    {used_D : Finset (Fin n)} (hused_D_card : used_D.card < t₁)
    (hND_used : G.neighborFinset v ∩ D ⊆ used_D)
    (hφ_non_used : ∀ z : st.S_ℬ, z.1 ∉ insert c (𝒜 ∪ st.ℬ) → st.φ_ℬ z ∈ used_D)
    (hx_next_not_rng : x_next ∉ Set.range st.φ_ℬ)
    (hx_next_deg : (T.bridgeReachSet y_next c).ncard - 1 ≤
      (G.neighborFinset x_next ∩ (D \ used_D)).card)
    (hneed_le : (T.bridgeReachSet y_next c).ncard - 1 ≤ t₂ - 3 * t₁) :
    ∃ st' : CenterBranchState T c 𝒜 G C D v,
      st'.ℬ = insert y_next st.ℬ ∧
      (∀ hsub : st.S_ℬ ⊆ st'.S_ℬ, ∀ z : st.S_ℬ, z.1 ∉ insert c (𝒜 ∪ st.ℬ) →
        st'.φ_ℬ ⟨z.1, hsub z.2⟩ = st.φ_ℬ z) ∧
      (∀ z : st'.S_ℬ, z.1 ∉ st.S_ℬ → z.1 ≠ y_next → st'.φ_ℬ z ∈ D \ used_D) := by
  classical
  have := Fintype.ofFinite W
  let ℬ' : Set W := insert y_next st.ℬ
  let S_ℬ' : Set W := insert c (𝒜 ∪ ⋃ y ∈ ℬ', T.bridgeReachSet y c)
  have hSℬ_sub' : st.S_ℬ ⊆ S_ℬ' := fun w hw ↦ by
    have hw' : w ∈ insert c (𝒜 ∪ ⋃ y ∈ st.ℬ, T.bridgeReachSet y c) := st.hSℬ_eq ▸ hw
    rcases Set.mem_insert_iff.mp hw' with hwc | hw𝒜 | hwℬ
    · rw [hwc]; exact Set.mem_insert c _
    · exact Set.mem_insert_of_mem c (Or.inl hw𝒜)
    · simp only [Set.mem_iUnion, exists_prop] at hwℬ
      obtain ⟨y', hy'ℬ, hwy'⟩ := hwℬ
      exact Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion
        (Set.mem_insert_of_mem y_next hy'ℬ) hwy'))
  have hy_next_not_Sℬ : y_next ∉ st.S_ℬ := by
    rw [st.hSℬ_eq]; rintro (hyc | hy𝒜 | hyℬ)
    · rw [hyc] at hy_next_root; exact T.loopless.irrefl c hy_next_root.1
    · exact hy_next_not_𝒜 hy𝒜
    · simp only [Set.mem_iUnion, exists_prop] at hyℬ
      obtain ⟨y', hy'ℬ, hy_mem⟩ := hyℬ
      exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
        hy_next_root.1 (st.hℬ_roots hy'ℬ).1 fun h ↦ hy_next_not_ℬ (h ▸ hy'ℬ))
        (T.self_mem_bridgeReachSet y_next c) hy_mem
  have hy_next_uniq : ∀ q ∈ st.S_ℬ, T.Adj q y_next → q = c := by
    intro q hq hqy; by_contra hqc
    have hq' : q ∈ insert c (𝒜 ∪ ⋃ y ∈ st.ℬ, T.bridgeReachSet y c) := st.hSℬ_eq ▸ hq
    rcases Set.mem_insert_iff.mp hq' with rfl | hq𝒜 | hqℬ
    · exact hqc rfl
    · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
        hy_next_root.1 (h𝒜 hq𝒜).1 fun h ↦ hy_next_not_𝒜 (h ▸ hq𝒜))
        (T.self_mem_bridgeReachSet y_next c)
        (by
          rw [mem_bridgeReachSet]
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hqy, fun heq ↦ ?_⟩)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨h2', _⟩
          · exact hy_next_root.1.ne h1'.symm
          · exact hqc h2')
    · simp only [Set.mem_iUnion, exists_prop] at hqℬ
      obtain ⟨y', hy'ℬ, hqy'⟩ := hqℬ
      have hy_in_y' : y_next ∈ T.bridgeReachSet y' c := by
        rw [mem_bridgeReachSet] at hqy' ⊢
        refine hqy'.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hqy, fun heq ↦ ?_⟩))
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h1'⟩ | ⟨h2', _⟩
        · exact hy_next_root.1.ne h1'.symm
        · exact hqc h2'
      exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
        hy_next_root.1 (st.hℬ_roots hy'ℬ).1 fun h ↦ hy_next_not_ℬ (h ▸ hy'ℬ))
        (T.self_mem_bridgeReachSet y_next c) hy_in_y'
  obtain ⟨φ_1, hφ1_ext, hφ1_y⟩ := Copy.exists_extend_insert hy_next_not_Sℬ
    (st.hSℬ_eq ▸ Set.mem_insert c _) hy_next_uniq st.φ_ℬ hx_next_not_rng
    (st.hφ_c.symm ▸ (G.mem_neighborFinset v x_next).mp (Finset.mem_inter.mp hx_next_NC).1)
  let S_ℬ1 : Set W := insert y_next st.S_ℬ
  have hSℬ_tree : (T.induce st.S_ℬ).IsTree := st.hSℬ_eq ▸ isTree_insert_union_bridgeReachSet
    hT c (fun y hy ↦ (h𝒜 hy).1) (fun y hy ↦ (st.hℬ_roots hy).1)
  have hSℬ1_tree : (T.induce S_ℬ1).IsTree := by
    refine ⟨⟨fun ⟨x, hx⟩ ⟨z, hz⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
    have hrc : ∀ u (hu : u ∈ S_ℬ1), (T.induce S_ℬ1).Reachable
        ⟨c, Set.mem_insert_of_mem y_next (st.hSℬ_eq ▸ Set.mem_insert c _)⟩ ⟨u, hu⟩ := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | huS
      · exact Adj.reachable hy_next_root.1
      · exact (hSℬ_tree.connected ⟨c, st.hSℬ_eq ▸ Set.mem_insert c _⟩ ⟨u, huS⟩).map
          (⟨fun w ↦ ⟨w.1, Set.mem_insert_of_mem y_next w.2⟩, fun h ↦ h⟩ :
            T.induce st.S_ℬ →g T.induce S_ℬ1)
    exact (hrc x hx).symm.trans (hrc z hz)
  have hSℬ'_tree : (T.induce S_ℬ').IsTree := isTree_insert_union_bridgeReachSet
    hT c (fun y hy ↦ (h𝒜 hy).1)
    (fun y hy ↦ hy.elim (fun h ↦ h ▸ hy_next_root.1) (fun h ↦ (st.hℬ_roots h).1))
  have hSℬ1_sub : S_ℬ1 ⊆ S_ℬ' := fun w hw ↦ by
    rcases Set.mem_insert_iff.mp hw with hwy | hwS
    · rw [hwy]
      exact Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion
        (Set.mem_insert y_next st.ℬ) (T.self_mem_bridgeReachSet y_next c)))
    · exact hSℬ_sub' hwS
  let D_free : Finset (Fin n) := D \ used_D
  let need : ℕ := (T.bridgeReachSet y_next c).ncard - 1
  let target_next : W → Set (Fin n) := fun w ↦
    if T.Adj y_next w then ((G.neighborFinset x_next ∩ D_free : Finset (Fin n)) : Set (Fin n))
    else (D_free : Set (Fin n))
  obtain ⟨φ_ℬ', hφℬ'_ext, hφℬ'_t⟩ := exists_extend_subtree_copy_from_root_greedy hT
    (Set.mem_insert y_next st.S_ℬ) hSℬ1_tree hSℬ'_tree hSℬ1_sub φ_1 target_next
    (fun w ⟨hwS', hw_not1⟩ p hpS' hpw hno_yw u hu₀ hu_not ↦ by
      have hwB : w ∈ T.bridgeReachSet y_next c \ {y_next} := by
        rcases Set.mem_insert_iff.mp hwS' with hwc | hw𝒜 | hwℬ
        · rw [hwc] at hw_not1
          exact False.elim (hw_not1 (Set.mem_insert_of_mem y_next
            (st.hSℬ_eq ▸ Set.mem_insert c _)))
        · exact False.elim (hw_not1 (Set.mem_insert_of_mem y_next
            (st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inl hw𝒜))))
        · simp only [Set.mem_iUnion, exists_prop] at hwℬ
          obtain ⟨y', hy'ℬ, hwy'⟩ := hwℬ
          rcases Set.mem_insert_iff.mp hy'ℬ with hy'y | hy'old
          · exact ⟨hy'y ▸ hwy', fun h ↦ hw_not1 (h ▸ Set.mem_insert y_next st.S_ℬ)⟩
          · exact False.elim (hw_not1 (Set.mem_insert_of_mem y_next
              (st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion hy'old hwy')))))
      have hLHS : {x : S_ℬ1 | φ_1 x ∈ target_next w}.ncard +
          {x ∈ (S_ℬ' \ S_ℬ1) \ {w} | ¬ Disjoint (target_next x) (target_next w)}.ncard < need := by
        have h0 : {x : S_ℬ1 | φ_1 x ∈ target_next w}.ncard = 0 := by
          have : {x : S_ℬ1 | φ_1 x ∈ target_next w} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
              have hsub_Dfree : target_next w ⊆ (D_free : Set (Fin n)) := by
                dsimp [target_next]; split_ifs
                exacts [Finset.coe_subset.mpr Finset.inter_subset_right, Set.Subset.refl _]
              have hxDf : φ_1 x ∈ D_free := hsub_Dfree hx
              dsimp only [D_free] at hxDf
              rcases Set.mem_insert_iff.mp x.2 with hxy | hxS
              · have heq : φ_1 x = x_next := (congrArg φ_1 (Subtype.ext hxy)).trans hφ1_y
                rw [heq] at hxDf
                exact Finset.disjoint_left.mp hpart_disj
                  (Finset.mem_inter.mp hx_next_NC).2 (Finset.mem_sdiff.mp hxDf).1
              · rw [hφ1_ext ⟨x.1, hxS⟩] at hxDf
                by_cases hxc : x.1 = c
                · have heqc : st.φ_ℬ ⟨x.1, hxS⟩ = v :=
                    (congrArg st.φ_ℬ (Subtype.ext hxc)).trans st.hφ_c
                  rw [heqc] at hxDf
                  exact Finset.disjoint_left.mp hpart_disj hvC (Finset.mem_sdiff.mp hxDf).1
                · by_cases hx𝒜 : x.1 ∈ 𝒜
                  · exact (Finset.mem_sdiff.mp hxDf).2 (hND_used (st.hφ_𝒜 x.1 hx𝒜))
                  · by_cases hxℬ : x.1 ∈ st.ℬ
                    · exact Finset.disjoint_left.mp hpart_disj
                        (Finset.mem_inter.mp (st.hφ_ℬ x.1 hxℬ)).2 (Finset.mem_sdiff.mp hxDf).1
                    · have hxin : x.1 ∉ insert c (𝒜 ∪ st.ℬ) := by
                        simp only [Set.mem_insert_iff, Set.mem_union]; tauto
                      exact (Finset.mem_sdiff.mp hxDf).2 (hφ_non_used ⟨x.1, hxS⟩ hxin)
          rw [this, Set.ncard_empty]
        have hsub_B : {x ∈ (S_ℬ' \ S_ℬ1) \ {w} | ¬ Disjoint (target_next x) (target_next w)} ⊆
            (T.bridgeReachSet y_next c \ {y_next}) \ {w} := by
          intro x hx; refine ⟨?_, hx.1.2⟩
          rcases Set.mem_insert_iff.mp hx.1.1.1 with hxc | hx𝒜 | hxℬ
          · rw [hxc] at hx
            exact False.elim (hx.1.1.2 (Set.mem_insert_of_mem y_next
              (st.hSℬ_eq ▸ Set.mem_insert c _)))
          · exact False.elim (hx.1.1.2 (Set.mem_insert_of_mem y_next
              (st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inl hx𝒜))))
          · simp only [Set.mem_iUnion, exists_prop] at hxℬ
            obtain ⟨y', hy'ℬ, hxy'⟩ := hxℬ
            rcases Set.mem_insert_iff.mp hy'ℬ with hy'y | hy'old
            · exact ⟨hy'y ▸ hxy', fun h ↦ hx.1.1.2 (h ▸ Set.mem_insert y_next st.S_ℬ)⟩
            · exact False.elim (hx.1.1.2 (Set.mem_insert_of_mem y_next
                (st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion hy'old hxy')))))
        have hsdiff := ncard_sdiff_singleton_of_mem hwB
        have h1 := bridgeReachSet_sdiff_singleton_ncard T y_next c
        have hle := Set.ncard_le_ncard hsub_B (Set.toFinite _)
        omega
      by_cases hpy : p = y_next
      · have hu_eq : u = x_next :=
          (hu₀ (hpy ▸ Set.mem_insert y_next st.S_ℬ)).trans
            ((congrArg φ_1 (Subtype.ext hpy)).trans hφ1_y)
        have hyw : T.Adj y_next w := hpy ▸ hpw
        have hRHS : need ≤ (G.neighborSet u ∩ target_next w).ncard := by
          have hsub_u : ((G.neighborFinset x_next ∩ D_free : Finset (Fin n)) : Set (Fin n)) ⊆
              G.neighborSet u ∩ target_next w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            refine ⟨hu_eq ▸ hz.1, ?_⟩; simpa [target_next, hyw] using hz
          exact hx_next_deg.trans
            (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
        dsimp only [S_ℬ1] at hLHS; omega
      · have hp_in_B := mem_bridgeReachSet_of_adj_of_ne hT hy_next_root.1 hwB hpw hpy
        have hp_not_1 : p ∉ S_ℬ1 := by
          rintro (rfl | hpS)
          · exact hpy rfl
          · have hpS' : p ∈ insert c (𝒜 ∪ ⋃ y ∈ st.ℬ, T.bridgeReachSet y c) := st.hSℬ_eq ▸ hpS
            rcases Set.mem_insert_iff.mp hpS' with hpc | hp𝒜 | hpℬ
            · exact (hT.isBridge_of_adj hy_next_root.1).notMem_bridgeReachSet_swap
                (hpc ▸ hp_in_B.1)
            · exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
                hy_next_root.1 (h𝒜 hp𝒜).1 fun h ↦ hy_next_not_𝒜 (h ▸ hp𝒜))
                hp_in_B.1 (T.self_mem_bridgeReachSet p c)
            · simp only [Set.mem_iUnion, exists_prop] at hpℬ
              obtain ⟨y', hy'ℬ, hpy'⟩ := hpℬ
              exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne_root hT
                hy_next_root.1 (st.hℬ_roots hy'ℬ).1 fun h ↦ hy_next_not_ℬ (h ▸ hy'ℬ))
                hp_in_B.1 hpy'
        have huDf : u ∈ D_free := by
          have hu_mem := hu_not hp_not_1
          by_cases hyp : T.Adj y_next p
          · simp only [target_next, hyp, ↓reduceIte, Finset.mem_coe] at hu_mem
            exact (Finset.mem_inter.mp hu_mem).2
          · simpa [target_next, hyp] using hu_mem
        have hRHS : t₂ - 3 * t₁ ≤ (G.neighborSet u ∩ target_next w).ncard := by
          have huD : u ∈ D := (Finset.mem_sdiff.mp huDf).1
          have hnyw : ¬ T.Adj y_next w := hno_yw hpy
          have hsub_u : ((G.neighborFinset u ∩ D_free : Finset (Fin n)) : Set (Fin n)) ⊆
              G.neighborSet u ∩ target_next w := fun z hz ↦ by
            simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hz
            refine ⟨hz.1, ?_⟩
            simp only [target_next, hnyw, ↓reduceIte, Finset.mem_coe]; exact hz.2
          have h1 := hDdeg u huD
          have hsub2 : (G.neighborFinset u ∩ D) \ used_D ⊆ G.neighborFinset u ∩ D_free :=
            fun z hz ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_inter, D_free] at hz ⊢
              exact ⟨hz.1.1, hz.1.2, hz.2⟩
          have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ D) used_D
          have hinter := Finset.card_le_card
            (Finset.inter_subset_right (s₁ := G.neighborFinset u ∩ D) (s₂ := used_D))
          have hle := Finset.card_le_card hsub2
          have hused_le : used_D.card ≤ t₁ := Nat.le_of_lt hused_D_card
          exact (by omega : t₂ - 3 * t₁ ≤ (G.neighborFinset u ∩ D_free).card).trans
            (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_u (Set.toFinite _))
        dsimp only [S_ℬ1] at hLHS; omega)
  have hφℬ'_old : ∀ z : st.S_ℬ, φ_ℬ' ⟨z.1, hSℬ_sub' z.2⟩ = st.φ_ℬ z := fun z ↦ by
    rw [hφℬ'_ext ⟨z.1, Set.mem_insert_of_mem y_next z.2⟩]; exact hφ1_ext z
  have hφℬ'_new : ∀ z : S_ℬ', z.1 ∉ st.S_ℬ → z.1 ≠ y_next → φ_ℬ' z ∈ D \ used_D := by
    intro z hzS hzy
    have hz1 : z.1 ∉ S_ℬ1 := by simp [S_ℬ1, hzy, hzS]
    have hzt := hφℬ'_t z hz1
    have hsub_Dfree : target_next z.1 ⊆ (D_free : Set (Fin n)) := by
      dsimp [target_next]; split_ifs
      exacts [Finset.coe_subset.mpr Finset.inter_subset_right, Set.Subset.refl _]
    exact hsub_Dfree hzt
  refine ⟨⟨ℬ', S_ℬ', φ_ℬ', Set.insert_subset hy_next_root st.hℬ_roots,
    Set.disjoint_insert_right.mpr ⟨hy_next_not_𝒜, st.hdisj𝒜ℬ⟩, rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_,
    hφℬ'_new⟩
  · rw [hφℬ'_old ⟨c, st.hSℬ_eq ▸ Set.mem_insert c _⟩, st.hφ_c]
  · intro y hy𝒜
    rw [hφℬ'_old ⟨y, st.hSℬ_eq ▸ Set.mem_insert_of_mem c (Or.inl hy𝒜)⟩]; exact st.hφ_𝒜 y hy𝒜
  · intro y hyℬ'
    rcases Set.mem_insert_iff.mp hyℬ' with hy_eq | hyℬ
    · have hy_sub : (⟨y, Set.mem_insert_of_mem c (Or.inr (Set.mem_biUnion hyℬ'
          (T.self_mem_bridgeReachSet y c)))⟩ : S_ℬ') =
          ⟨y_next, hSℬ1_sub (Set.mem_insert y_next st.S_ℬ)⟩ := Subtype.ext hy_eq
      rw [hy_sub, hφℬ'_ext ⟨y_next, Set.mem_insert y_next st.S_ℬ⟩, hφ1_y]; exact hx_next_NC
    · have hyS : y ∈ st.S_ℬ := st.hSℬ_eq ▸ Set.mem_insert_of_mem c
        (Or.inr (Set.mem_biUnion hyℬ (T.self_mem_bridgeReachSet y c)))
      rw [hφℬ'_old ⟨y, hyS⟩]; exact st.hφ_ℬ y hyℬ
  · intro z hz_not
    by_cases hzS : z.1 ∈ st.S_ℬ
    · rw [show φ_ℬ' z = st.φ_ℬ ⟨z.1, hzS⟩ from hφℬ'_old ⟨z.1, hzS⟩]
      have hz_old : z.1 ∉ insert c (𝒜 ∪ st.ℬ) := fun h ↦ hz_not (by
        rcases Set.mem_insert_iff.mp h with hzc | h𝒜 | hℬ
        · rw [hzc]; exact Set.mem_insert c _
        · exact Set.mem_insert_of_mem c (Or.inl h𝒜)
        · exact Set.mem_insert_of_mem c (Or.inr (Set.mem_insert_of_mem _ hℬ)))
      exact st.hφ_non ⟨z.1, hzS⟩ hz_old
    · have hzy : z.1 ≠ y_next := fun h ↦
        hz_not (h ▸ Set.mem_insert_of_mem c (Or.inr (Set.mem_insert _ _)))
      have hzDf := hφℬ'_new z hzS hzy
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDf).1,
        fun hND ↦ (Finset.mem_sdiff.mp hzDf).2 (hND_used hND)⟩
  · intro _ z _; exact hφℬ'_old z

private lemma exists_select_cross_nbr_in_NC {n t₁ t₂ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {C D : Finset (Fin n)} (_hdisj : Disjoint C D)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hDdeg : ∀ y ∈ D, (G.neighborFinset y ∩ C).card ≤ t₁)
    {v : Fin n} (hv_min : ∀ x ∈ C, (G.neighborFinset v ∩ D).card ≤ (G.neighborFinset x ∩ D).card)
    (hk_lo : (5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ) ≤ ((G.neighborFinset v ∩ D).card : ℝ))
    {used_C used_D : Finset (Fin n)} (hused_D_sub : used_D ⊆ D) (hused_D_card : used_D.card < t₁)
    (hNCav_card : t₂ - 3 * t₁ ≤ ((G.neighborFinset v ∩ C) \ used_C).card)
    {need : ℕ} (hneed_lt : 100 * need < (G.neighborFinset v ∩ D).card) :
    ∃ x ∈ (G.neighborFinset v ∩ C) \ used_C, need ≤ (G.neighborFinset x ∩ (D \ used_D)).card := by
  by_contra hno_x; push Not at hno_x
  let k_D : ℕ := (G.neighborFinset v ∩ D).card
  let N_C_av := (G.neighborFinset v ∩ C) \ used_C
  have hsum_used : ∑ x ∈ C, (G.neighborFinset x ∩ used_D).card < t₁ ^ 2 := by
    rw [sum_card_neighborFinset_inter_comm G C used_D]
    calc ∑ u ∈ used_D, (G.neighborFinset u ∩ C).card
        ≤ ∑ _u ∈ used_D, t₁ := Finset.sum_le_sum fun u hu ↦ hDdeg u (hused_D_sub hu)
      _ = used_D.card * t₁ := by simp
      _ < t₁ * t₁ := Nat.mul_lt_mul_of_pos_right hused_D_card ht₁
      _ = t₁ ^ 2 := (sq t₁).symm
  have heach_x : ∀ x ∈ N_C_av,
      (99 / 100 : ℝ) * (k_D : ℝ) ≤ ((G.neighborFinset x ∩ used_D).card : ℝ) := by
    intro x hx
    have hxC : x ∈ C := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
    have hsub : G.neighborFinset x ∩ D ⊆
        (G.neighborFinset x ∩ used_D) ∪ (G.neighborFinset x ∩ (D \ used_D)) := by
      intro u hu; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
      by_cases huD : u ∈ used_D
      exacts [Or.inl ⟨hu.1, huD⟩, Or.inr ⟨hu.1, hu.2, huD⟩]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hlt_need := hno_x x hx
    have h1 : (k_D : ℝ) ≤ ((G.neighborFinset x ∩ used_D).card : ℝ) +
        ((G.neighborFinset x ∩ (D \ used_D)).card : ℝ) := by
      exact_mod_cast ((hv_min x hxC).trans hle)
    have h2 : (100 : ℝ) * ((G.neighborFinset x ∩ (D \ used_D)).card : ℝ) ≤ (k_D : ℝ) := by
      exact_mod_cast (show 100 * (G.neighborFinset x ∩ (D \ used_D)).card ≤ k_D by omega)
    linarith
  have hsum_low : (N_C_av.card : ℝ) * ((99 / 100 : ℝ) * (k_D : ℝ)) < (t₁ : ℝ) ^ 2 := by
    calc (N_C_av.card : ℝ) * ((99 / 100 : ℝ) * (k_D : ℝ))
        = ∑ _x ∈ N_C_av, ((99 / 100 : ℝ) * (k_D : ℝ)) := by simp
      _ ≤ ∑ x ∈ N_C_av, ((G.neighborFinset x ∩ used_D).card : ℝ) := Finset.sum_le_sum heach_x
      _ ≤ ∑ x ∈ C, ((G.neighborFinset x ∩ used_D).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset.trans Finset.inter_subset_right) fun _ _ _ ↦ Nat.cast_nonneg _
      _ < (t₁ : ℝ) ^ 2 := by exact_mod_cast hsum_used
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hNCav_nat : t₂ ≤ N_C_av.card + 3 * t₁ := by dsimp only [N_C_av] at hNCav_card ⊢; omega
  have hNCav_r : (t₂ : ℝ) ≤ (N_C_av.card : ℝ) + 3 * (t₁ : ℝ) := by exact_mod_cast hNCav_nat
  have hprod : ((497 / 500 : ℝ) * (t₂ : ℝ)) *
      ((99 / 100 : ℝ) * ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ))) ≤
      (N_C_av.card : ℝ) * ((99 / 100 : ℝ) * (k_D : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hsimp : ((497 / 500 : ℝ) * (t₂ : ℝ)) *
      ((99 / 100 : ℝ) * ((5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ))) =
      (246015 / 200000 : ℝ) * (t₁ : ℝ) ^ 2 := by field_simp; ring
  have ht₁_sq_pos : (0 : ℝ) < (t₁ : ℝ) ^ 2 := by positivity
  linarith

private lemma exists_copy_of_center_of_cross_lt_m {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card)
    (hlt_m : ∀ x ∈ C, (G.neighborFinset x ∩ D).card < (nonSingletonRoots T c).ncard) :
    T ⊑ G := by
  classical
  have := Fintype.ofFinite W
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  have hsum := partition_card_sum hpart.1 hpart.2.1
  have hD_real := partition_D_card_ge hsum hCD_le hn_lo
  obtain ⟨hCdeg, hDdeg, hCcard⟩ := approx_part_degrees hpart hCD_le hT.pos_right hn_lo
  have hGc_max : Gᶜ.maxDegree < t₂ := hmax
  have hx_ND_ge : ∀ x ∈ C,
      (5 / 4 : ℝ) * (t₁ : ℝ) ^ 2 / (t₂ : ℝ) ≤ ((G.neighborFinset x ∩ D).card : ℝ) ∧
      10 * Real.sqrt (t₁ : ℝ) ≤ ((G.neighborFinset x ∩ D).card : ℝ) := by
    intro x hx
    have hsplit := card_compl_neighborFinset_inter_add G hpart.1 hx
    have hGc_le : (Gᶜ.neighborFinset x ∩ D).card ≤ t₂ - 1 := by
      have h1 := Finset.card_le_card (Finset.inter_subset_left
        (s₁ := Gᶜ.neighborFinset x) (s₂ := D))
      rw [Gᶜ.card_neighborFinset_eq_degree] at h1
      have h2 : Gᶜ.degree x < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree x) hGc_max
      omega
    have hD_sub_r : (D.card : ℝ) ≤ ((G.neighborFinset x ∩ D).card : ℝ) + (t₂ : ℝ) := by
      exact_mod_cast (by omega : D.card ≤ (G.neighborFinset x ∩ D).card + t₂)
    exact ⟨le_trans (le_max_left _ _) (by linarith), le_trans (le_max_right _ _) (by linarith)⟩
  obtain ⟨v, hvC, hv_min⟩ := Finset.exists_min_image C
    (fun u ↦ (G.neighborFinset u ∩ D).card) (Finset.card_pos.mp (by omega : 0 < C.card))
  let N_D : Finset (Fin n) := G.neighborFinset v ∩ D
  let N_C : Finset (Fin n) := G.neighborFinset v ∩ C
  let k_D : ℕ := N_D.card
  let m : ℕ := (nonSingletonRoots T c).ncard
  have hk_lt_m : k_D < m := hlt_m v hvC
  have hm_lt_t₁ : m < t₁ := nonSingletonRoots_ncard_lt hT ht₁ hBip hc₁ hc_I₁
  have hk_bounds := hx_ND_ge v hvC
  have hk_sq : 100 * t₁ ≤ k_D ^ 2 := by
    have h1 : (100 : ℝ) * (t₁ : ℝ) ≤ (k_D : ℝ) ^ 2 := by
      have hsq : Real.sqrt (t₁ : ℝ) ^ 2 = (t₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t₁)
      nlinarith [hk_bounds.2, Real.sqrt_nonneg (t₁ : ℝ)]
    exact_mod_cast h1
  have hk_ge_10 : 10 ≤ k_D := by nlinarith
  let e_m : Fin m ≃ nonSingletonRoots T c :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  let w_fn : Fin m → ℕ := fun i ↦ (T.bridgeReachSet (e_m i).1 c).ncard
  obtain ⟨σ_sort, hσ_anti⟩ := exists_antitone_fin_equiv w_fn
  let r : Fin m ≃ nonSingletonRoots T c := σ_sort.trans e_m
  have hr_anti : Antitone (fun i : Fin m ↦ (T.bridgeReachSet (r i).1 c).ncard) := hσ_anti
  let 𝒜 : Set W := {y : W | ∃ i : Fin m, i.1 < k_D ∧ (r i).1 = y}
  have h𝒜_sub : 𝒜 ⊆ nonSingletonRoots T c := by rintro y ⟨i, _, rfl⟩; exact (r i).2
  have h𝒜_ncard : 𝒜.ncard = k_D := by
    let f : Fin k_D → W := fun j ↦ (r ⟨j.1, by omega⟩).1
    have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
      have heq_fin : (⟨j₁.1, by omega⟩ : Fin m) = ⟨j₂.1, by omega⟩ := r.injective (Subtype.ext h)
      exact Fin.ext (congrArg (fun x : Fin m ↦ x.1) heq_fin)
    have himg : Set.range f = 𝒜 := Set.ext fun y ↦
      ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, j.2, hj⟩, fun ⟨i, hi, hy⟩ ↦ ⟨⟨i.1, hi⟩, hy⟩⟩
    rw [← himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  let e_ND : Fin k_D ≃ N_D := (Fintype.equivFinOfCardEq (by simp [k_D])).symm
  let S_init : Set W := insert c 𝒜
  have hc_not_𝒜 : c ∉ 𝒜 := by
    rintro ⟨i, _, h⟩; have hadj := (r i).2.1; rw [h] at hadj; exact T.loopless.irrefl c hadj
  have hS_init_tree : (T.induce S_init).IsTree :=
    IsTree.isTree_induce_insert_subset_neighborSet hT.isTree c fun y hy ↦ (h𝒜_sub hy).1
  let idxOf𝒜 : ∀ y : W, y ∈ 𝒜 → Fin k_D := fun y (hy : y ∈ 𝒜) ↦
    let i := r.symm ⟨y, h𝒜_sub hy⟩
    have hi_lt : i.1 < k_D := by
      obtain ⟨j, hj_lt, hj_eq⟩ := id hy
      have hj_eq' : (r j).1 = (r i).1 :=
        hj_eq.trans (congrArg Subtype.val (r.apply_symm_apply ⟨y, h𝒜_sub hy⟩)).symm
      exact (r.injective (Subtype.ext hj_eq')) ▸ hj_lt
    ⟨i.1, hi_lt⟩
  have hidxOf𝒜_inj : ∀ {y₁ y₂ : W} (hy₁ : y₁ ∈ 𝒜) (hy₂ : y₂ ∈ 𝒜),
      idxOf𝒜 y₁ hy₁ = idxOf𝒜 y₂ hy₂ → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂ h
    have h1 : (r.symm ⟨y₁, h𝒜_sub hy₁⟩).1 = (r.symm ⟨y₂, h𝒜_sub hy₂⟩).1 :=
      congrArg (fun z : Fin k_D ↦ z.1) h
    exact congrArg Subtype.val (r.symm.injective (Fin.ext h1))
  let φ_init_fun : S_init → Fin n := fun x ↦
    if hxc : x.1 = c then v
    else (e_ND (idxOf𝒜 x.1 ((Set.mem_insert_iff.mp x.2).resolve_left hxc))).1
  have hφ_init_inj : Function.Injective φ_init_fun := by
    intro x y heq
    by_cases hxc : x.1 = c <;> by_cases hyc : y.1 = c
    · exact Subtype.ext (hxc.trans hyc.symm)
    · simp only [φ_init_fun, hxc, hyc, ↓reduceDIte] at heq
      exact False.elim (G.notMem_neighborFinset_self v
        (heq ▸ (Finset.mem_inter.mp (e_ND _).2).1))
    · simp only [φ_init_fun, hxc, hyc, ↓reduceDIte] at heq
      exact False.elim (G.notMem_neighborFinset_self v
        (heq.symm ▸ (Finset.mem_inter.mp (e_ND _).2).1))
    · simp only [φ_init_fun, hxc, hyc, ↓reduceDIte] at heq
      exact Subtype.ext (hidxOf𝒜_inj ((Set.mem_insert_iff.mp x.2).resolve_left hxc)
        ((Set.mem_insert_iff.mp y.2).resolve_left hyc) (e_ND.injective (Subtype.ext heq)))
  have hφ_init_adj : ∀ {x y : S_init}, (T.induce S_init).Adj x y →
      G.Adj (φ_init_fun x) (φ_init_fun y) := by
    intro x y hxy
    by_cases hxc : x.1 = c
    · have hyc : y.1 ≠ c := fun h ↦ by
        have hxy' : T.Adj x.1 y.1 := hxy; rw [hxc, h] at hxy'; exact T.loopless.irrefl c hxy'
      simp only [φ_init_fun, hxc, hyc, ↓reduceDIte]
      exact (G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (e_ND _).2).1
    · by_cases hyc : y.1 = c
      · simp only [φ_init_fun, hxc, hyc, ↓reduceDIte]
        exact ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp (e_ND _).2).1).symm
      · have hx𝒜 := (Set.mem_insert_iff.mp x.2).resolve_left hxc
        have hy𝒜 := (Set.mem_insert_iff.mp y.2).resolve_left hyc
        rcases hBip.mem_of_adj hxy with ⟨hx₁, _⟩ | ⟨_, hy₁⟩
        · exact False.elim (Set.disjoint_left.mp hBip.disjoint hx₁
            (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub hx𝒜).1))
        · exact False.elim (Set.disjoint_left.mp hBip.disjoint hy₁
            (hBip.mem_of_mem_adj hc_I₁ (h𝒜_sub hy𝒜).1))
  let φ_init : (T.induce S_init).Copy G := ⟨⟨φ_init_fun, hφ_init_adj⟩, hφ_init_inj⟩
  have hφ_init_c : φ_init ⟨c, Set.mem_insert c _⟩ = v := by
    change φ_init_fun ⟨c, Set.mem_insert c _⟩ = v; simp [φ_init_fun]
  have hφ_init_𝒜 : ∀ y (hy : y ∈ 𝒜), φ_init ⟨y, Set.mem_insert_of_mem c hy⟩ ∈ N_D := by
    intro y hy; change φ_init_fun ⟨y, Set.mem_insert_of_mem c hy⟩ ∈ N_D
    have hyc : y ≠ c := fun h ↦ hc_not_𝒜 (h ▸ hy)
    simp only [φ_init_fun, hyc, ↓reduceDIte]; exact (e_ND _).2
  let R_𝒜 : ℕ := ∑ j : Fin k_D, ((T.bridgeReachSet (r ⟨j.1, by omega⟩).1 c).ncard - 1)
  let T_𝒜 : Set W := insert c (⋃ y ∈ 𝒜, T.bridgeReachSet y c)
  have hT𝒜_tree : (T.induce T_𝒜).IsTree := by
    have h_eq : insert c (∅ ∪ ⋃ y ∈ 𝒜, T.bridgeReachSet y c) = T_𝒜 := by simp [T_𝒜]
    rw [← h_eq]
    exact isTree_insert_union_bridgeReachSet hT.isTree c (Set.empty_subset _)
      (fun y hy ↦ (h𝒜_sub hy).1)
  have hS_init_sub_T𝒜 : S_init ⊆ T_𝒜 := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with hxc | hx𝒜
    · rw [hxc]; exact Set.mem_insert c _
    · exact Set.mem_insert_of_mem c (Set.mem_biUnion hx𝒜 (T.self_mem_bridgeReachSet x c))
  have hT𝒜_sdiff_card : (T_𝒜 \ S_init).ncard = R_𝒜 := by
    have hdisj_emp : Disjoint (∅ : Set W) 𝒜 := Set.disjoint_left.mpr fun _ h ↦ False.elim h
    have h1 := ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (Set.empty_subset _)
      (fun y hy ↦ (h𝒜_sub hy).1) hdisj_emp
    have h2 : insert c (∅ ∪ ⋃ y ∈ 𝒜, T.bridgeReachSet y c) \ insert c (∅ ∪ 𝒜) = T_𝒜 \ S_init := by
      simp [T_𝒜, S_init]
    rw [h2] at h1; rw [h1]
    refine Finset.sum_bij (fun (y : W) (hy : y ∈ 𝒜.toFinset) ↦
        (⟨(r.symm ⟨y, h𝒜_sub (Set.mem_toFinset.mp hy)⟩).1, by
          obtain ⟨i, hi, rfl⟩ := Set.mem_toFinset.mp hy
          have h_eq := congrArg Subtype.val (r.apply_symm_apply ⟨(r i).1, (r i).2⟩)
          have h_idx := congrArg Fin.val (r.injective (Subtype.ext h_eq))
          omega⟩ : Fin k_D))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ h ↦ by
        have h' : r.symm ⟨y₁, h𝒜_sub (Set.mem_toFinset.mp hy₁)⟩ =
            r.symm ⟨y₂, h𝒜_sub (Set.mem_toFinset.mp hy₂)⟩ :=
          Fin.ext (congrArg (Fin.val : Fin k_D → ℕ) h)
        exact congrArg Subtype.val (r.symm.injective h'))
      (fun j _ ↦ ⟨(r ⟨j.1, j.2.trans hk_lt_m⟩).1,
        Set.mem_toFinset.mpr ⟨⟨j.1, j.2.trans hk_lt_m⟩, j.2, rfl⟩,
        Fin.ext (congrArg (Fin.val : Fin m → ℕ)
          (r.symm_apply_apply (⟨j.1, j.2.trans hk_lt_m⟩ : Fin m)))⟩)
      (fun y hy ↦ by
        have hy' := Set.mem_toFinset.mp hy
        rw [show (⟨(r.symm ⟨y, h𝒜_sub hy'⟩).1, _⟩ : Fin m) = r.symm ⟨y, h𝒜_sub hy'⟩ from
          Fin.ext rfl, congrArg Subtype.val (r.apply_symm_apply ⟨y, h𝒜_sub hy'⟩)])
  have hUD_minDeg : ∀ u ∈ D, t₂ - 3 * t₁ ≤ (G.neighborFinset u ∩ (D \ N_D)).card := by
    intro u hu
    have h1 := (hDdeg u hu).2.2
    have h2 : N_D.card ≤ t₁ := (hCdeg v hvC).2.1
    have hsub : (G.neighborFinset u ∩ D) \ N_D ⊆ G.neighborFinset u ∩ (D \ N_D) := fun z hz ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hz ⊢; exact ⟨hz.1.1, hz.1.2, hz.2⟩
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ D) N_D
    have hinter := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := G.neighborFinset u ∩ D) (s₂ := N_D))
    have hle := Finset.card_le_card hsub; omega
  have hinit_non : ∀ z : S_init, z.1 ∉ insert c (𝒜 ∪ ∅) → φ_init z ∈ D \ N_D := fun z hz ↦
    False.elim (hz (by
      have hz' : z.1 ∈ insert c 𝒜 := z.2
      rcases Set.mem_insert_iff.mp hz' with h1 | h2
      · rw [h1]; exact Set.mem_insert c _
      · exact Set.mem_insert_of_mem c (Or.inl h2)))
  let initSt : CenterBranchState T c 𝒜 G C D v :=
    ⟨∅, S_init, φ_init, Set.empty_subset _, Set.disjoint_right.mpr fun _ h ↦ False.elim h,
      by simp [S_init], hφ_init_c, hφ_init_𝒜, fun _ hy ↦ False.elim hy, hinit_non⟩
  by_cases hR𝒜_ge : t₁ - 1 ≤ R_𝒜
  · obtain ⟨S_chain, _, hScm, hSc_tree, hSc_lo, hSc_hi, hSc_card, _⟩ :=
      subtree_growth_chain_props hT.isTree hS_init_tree hT𝒜_tree hS_init_sub_T𝒜
    have hT𝒜_sdiff_eq : T_𝒜.ncard - S_init.ncard = R_𝒜 := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hS_init_sub_T𝒜 (Set.toFinite T_𝒜); omega
    have ht₁_le_diff : t₁ - 1 ≤ T_𝒜.ncard - S_init.ncard := hT𝒜_sdiff_eq ▸ hR𝒜_ge
    let S₀ : Set W := S_chain (t₁ - 1)
    have hS₀_lo : S_init ⊆ S₀ := hSc_lo (t₁ - 1) ht₁_le_diff
    have hS₀_card_eq : S₀.ncard = S_init.ncard + (t₁ - 1) := hSc_card (t₁ - 1) ht₁_le_diff
    have hS_init_card : S_init.ncard = 1 + k_D := by
      rw [Set.ncard_insert_of_notMem hc_not_𝒜 (Set.toFinite 𝒜), h𝒜_ncard, add_comm]
    have hAnon_card : t₁ - 1 ≤ (S₀ \ insert c (𝒜 ∪ initSt.ℬ)).ncard := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hS₀_lo (Set.toFinite S₀)
      simpa [initSt, S_init] using (show t₁ - 1 ≤ (S₀ \ S_init).ncard by omega)
    exact extend_with_T𝒜_and_finish hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo G hmax
      hpart hCD_le hvC h𝒜_sub initSt hS₀_lo (fun w hw ↦ Or.inr (hSc_hi (t₁ - 1) ht₁_le_diff hw))
      (hSc_tree (t₁ - 1) ht₁_le_diff) (by omega) hAnon_card hUD_minDeg
  · push Not at hR𝒜_ge
    have hrem_small : ∀ i : Fin m, k_D ≤ i.1 →
        100 * ((T.bridgeReachSet (r i).1 c).ncard - 1) < k_D := by
      intro i hi
      have hle : k_D * ((T.bridgeReachSet (r i).1 c).ncard - 1) ≤ R_𝒜 := by
        calc k_D * ((T.bridgeReachSet (r i).1 c).ncard - 1)
            = ∑ _j : Fin k_D, ((T.bridgeReachSet (r i).1 c).ncard - 1) := by simp
          _ ≤ R_𝒜 := Finset.sum_le_sum fun j _ ↦ by
              have hle_fin : (⟨j.1, j.2.trans hk_lt_m⟩ : Fin m) ≤ i :=
                Fin.le_def.mpr (j.2.le.trans hi)
              have hanti_j := hr_anti hle_fin
              dsimp only at hanti_j; omega
      by_contra hge; push Not at hge
      have hsq_le : k_D ^ 2 ≤ 100 * R_𝒜 := by nlinarith
      omega
    have hrem_total : t₁ - 1 ≤ R_𝒜 + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1),
        ((T.bridgeReachSet (r i).1 c).ncard - 1) := by
      have htot_non : t₁ - 1 ≤ ∑ i : Fin m, ((T.bridgeReachSet (r i).1 c).ncard - 1) := by
        let bFin : Fin m → Finset W := fun i ↦ (T.bridgeReachSet (r i).1 c \ {(r i).1}).toFinset
        have hdisj_b : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) bFin := by
          intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_toFinset]
          exact (disjoint_bridgeReachSet_of_ne_root hT.isTree (r i₁).2.1 (r i₂).2.1
            (fun h ↦ hne (r.injective (Subtype.ext h)))).mono Set.sdiff_subset Set.sdiff_subset
        have hI₁_sub : (I₁ \ {c}).toFinset ⊆ Finset.univ.biUnion bFin := by
          intro z hz
          obtain ⟨hzI₁, hzc⟩ := Set.mem_toFinset.mp hz
          have hzc' : z ∈ ({c}ᶜ : Set W) := hzc
          rw [← hT.isTree.biUnion_bridgeReachSet_neighborSet c] at hzc'
          simp only [Set.mem_iUnion, mem_neighborSet] at hzc'
          obtain ⟨y, hcy, hzy⟩ := hzc'
          have hy_ne_z : y ≠ z := fun h ↦ Set.disjoint_left.mp hBip.disjoint hzI₁
            (h ▸ hBip.mem_of_mem_adj hc_I₁ hcy)
          have hyK : y ∈ nonSingletonRoots T c := by
            refine ⟨hcy, ?_⟩
            have hsub : ({y, z} : Set W) ⊆ T.bridgeReachSet y c := fun u hu ↦ by
              rcases Set.mem_insert_iff.mp hu with h1 | h2
              · rw [h1]; exact T.self_mem_bridgeReachSet y c
              · rw [Set.mem_singleton_iff.mp h2]; exact hzy
            have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
            rwa [Set.ncard_pair hy_ne_z] at h2
          let i := r.symm ⟨y, hyK⟩
          have hri : (r i).1 = y := congrArg Subtype.val (r.apply_symm_apply ⟨y, hyK⟩)
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Set.mem_toFinset.mpr ⟨hri ▸ hzy, fun h ↦ hy_ne_z (hri ▸ h.symm)⟩⟩
        have hcard_I₁ : t₁ - 1 ≤ (Finset.univ.biUnion bFin : Finset W).card := by
          have hsdiff := ncard_sdiff_singleton_of_mem hc_I₁
          rw [hc₁, Set.ncard_eq_toFinset_card'] at hsdiff
          exact (by omega : t₁ - 1 ≤ (I₁ \ {c}).toFinset.card).trans (Finset.card_le_card hI₁_sub)
        rw [Finset.card_biUnion hdisj_b] at hcard_I₁
        refine hcard_I₁.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        dsimp only [bFin]; rw [← Set.ncard_eq_toFinset_card', bridgeReachSet_sdiff_singleton_ncard]
      have hsplit_sum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun i : Fin m ↦ k_D ≤ i.1) (fun i : Fin m ↦ (T.bridgeReachSet (r i).1 c).ncard - 1)
      have hhead_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ k_D ≤ i.1),
          ((T.bridgeReachSet (r i).1 c).ncard - 1) = R_𝒜 := by
        refine Finset.sum_bij
          (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ k_D ≤ i.1)) ↦
            (⟨i.1, by simp at hi; omega⟩ : Fin k_D))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k_D → ℕ) h))
          (fun j _ ↦ ⟨⟨j.1, j.2.trans hk_lt_m⟩, by simp, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [← hsplit_sum, hhead_eq] at htot_non; omega
    let StepState (j : ℕ) : Prop :=
      ∃ st : CenterBranchState T c 𝒜 G C D v,
        st.ℬ ⊆ {y : W | ∃ i : Fin m, k_D ≤ i.1 ∧ i.1 < k_D + j ∧ (r i).1 = y} ∧
        ((t₁ - 1 ≤ R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard ∧
            R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard < 2 * t₁) ∨
          (R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard =
            R_𝒜 + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1 ∧ i.1 < k_D + j),
              ((T.bridgeReachSet (r i).1 c).ncard - 1) ∧
           R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard < t₁ - 1))
    have hloop : ∀ j ≤ m - k_D, StepState j := by
      intro j; induction j with
      | zero =>
        intro _
        refine ⟨initSt, by simp [initSt], Or.inr ?_⟩
        have hemp : (initSt.S_ℬ \ insert c (𝒜 ∪ initSt.ℬ)).ncard = 0 := by simp [initSt, S_init]
        rw [hemp]; exact ⟨by simp, by omega⟩
      | succ j ih =>
        intro hj
        obtain ⟨st, hℬ_sub, hprog⟩ := ih (by omega)
        rcases hprog with hdone | ⟨hsum_eq, halready⟩
        · exact ⟨st, fun y hy ↦ by
              obtain ⟨i, hi1, hi2, rfl⟩ := hℬ_sub hy; exact ⟨i, hi1, by omega, rfl⟩,
            Or.inl hdone⟩
        · let idx_next : Fin m := ⟨k_D + j, by omega⟩
          let y_next : W := (r idx_next).1
          have hy_next_root : y_next ∈ nonSingletonRoots T c := (r idx_next).2
          have hy_next_not_𝒜 : y_next ∉ 𝒜 := by
            rintro ⟨i, hi_lt, heq⟩
            have hval : i.1 = k_D + j := congrArg Fin.val (r.injective (Subtype.ext heq))
            omega
          have hy_next_not_ℬ : y_next ∉ st.ℬ := fun hy ↦ by
            obtain ⟨i', _, hi2, heq⟩ := hℬ_sub hy
            have hval : i'.1 = k_D + j := congrArg Fin.val (r.injective (Subtype.ext heq))
            omega
          let used_D : Finset (Fin n) := N_D ∪ Finset.univ.biUnion fun z : st.S_ℬ ↦
            if z.1 ∈ insert c (𝒜 ∪ st.ℬ) then ∅ else {st.φ_ℬ z}
          have hused_D_sub : used_D ⊆ D := by
            intro u hu
            rcases Finset.mem_union.mp hu with huND | huNon
            · exact (Finset.mem_inter.mp huND).2
            · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at huNon
              obtain ⟨z, hz⟩ := huNon; split_ifs at hz with hzin
              · simp at hz
              · rw [Finset.mem_singleton] at hz
                exact (Finset.mem_sdiff.mp (hz ▸ st.hφ_non z hzin)).1
          have hused_D_card : used_D.card < t₁ := by
            have hsub_img : used_D ⊆ N_D ∪
                (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).toFinset.image (fun w ↦
                  if hw : w ∈ st.S_ℬ then st.φ_ℬ ⟨w, hw⟩ else v) := by
              intro u hu
              rcases Finset.mem_union.mp hu with huND | huNon
              · exact Finset.mem_union_left _ huND
              · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at huNon
                obtain ⟨z, hz⟩ := huNon; split_ifs at hz with hzin
                · simp at hz
                · rw [Finset.mem_singleton] at hz
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.1,
                    Set.mem_toFinset.mpr ⟨z.2, hzin⟩, ?_⟩)
                  simp only [z.2, ↓reduceDIte]; exact hz.symm
            have himg_le : ((st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).toFinset.image (fun w ↦
                if hw : w ∈ st.S_ℬ then st.φ_ℬ ⟨w, hw⟩ else v)).card ≤
                (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard := by
              rw [Set.ncard_eq_toFinset_card']; exact Finset.card_image_le
            have hcard_le : used_D.card ≤ k_D + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard :=
              (Finset.card_le_card hsub_img).trans ((Finset.card_union_le _ _).trans (by omega))
            have hk_le_R𝒜 : k_D ≤ R_𝒜 := by
              calc k_D = ∑ _j : Fin k_D, 1 := by simp
                _ ≤ R_𝒜 := Finset.sum_le_sum fun j _ ↦ by
                    have h2 := (r ⟨j.1, by omega⟩).2.2; omega
            omega
          let used_C : Finset (Fin n) := Finset.univ.image (fun z : st.S_ℬ ↦ st.φ_ℬ z)
          let need : ℕ := (T.bridgeReachSet y_next c).ncard - 1
          have hneed_lt : 100 * need < k_D := hrem_small idx_next (by dsimp only [idx_next]; omega)
          have hex_x : ∃ x ∈ N_C \ used_C, need ≤ (G.neighborFinset x ∩ (D \ used_D)).card := by
            have hNCav_card : t₂ - 3 * t₁ ≤ (N_C \ used_C).card := by
              have hused_C_in_N_C : (used_C ∩ N_C).card < t₁ := by
                have hsub : used_C ∩ N_C ⊆ st.ℬ.toFinset.image (fun y ↦
                    if hy : y ∈ st.S_ℬ then st.φ_ℬ ⟨y, hy⟩ else v) := by
                  intro u hu
                  obtain ⟨huC, huNC⟩ := Finset.mem_inter.mp hu
                  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp huC
                  by_cases hzc : z.1 = c
                  · have h_eq : st.φ_ℬ z = v := (congrArg st.φ_ℬ (Subtype.ext hzc)).trans st.hφ_c
                    exact False.elim (G.notMem_neighborFinset_self v
                      (Finset.mem_inter.mp (h_eq ▸ huNC)).1)
                  · by_cases hz𝒜 : z.1 ∈ 𝒜
                    · have h_eq := st.hφ_𝒜 z.1 hz𝒜
                      exact False.elim (Finset.disjoint_left.mp hpart.1
                        (Finset.mem_inter.mp huNC).2 (Finset.mem_inter.mp h_eq).2)
                    · by_cases hzℬ : z.1 ∈ st.ℬ
                      · refine Finset.mem_image.mpr ⟨z.1, Set.mem_toFinset.mpr hzℬ, ?_⟩
                        simp only [z.2, ↓reduceDIte]
                      · have hzin : z.1 ∉ insert c (𝒜 ∪ st.ℬ) := by
                          simp only [Set.mem_insert_iff, Set.mem_union]; tauto
                        exact False.elim (Finset.disjoint_left.mp hpart.1
                          (Finset.mem_inter.mp huNC).2
                          (Finset.mem_sdiff.mp (st.hφ_non z hzin)).1)
                have hℬ_card : st.ℬ.toFinset.card < t₁ := by
                  rw [← Set.ncard_eq_toFinset_card']
                  exact (Set.ncard_le_ncard st.hℬ_roots (Set.toFinite _)).trans_lt hm_lt_t₁
                exact (Finset.card_le_card hsub).trans_lt (Finset.card_image_le.trans_lt hℬ_card)
              have h1' : t₂ - 2 * t₁ ≤ N_C.card := (hCdeg v hvC).2.2
              have hsplit := Finset.card_sdiff_add_card_inter N_C used_C
              rw [Finset.inter_comm] at hsplit
              have h2 : t₂ - 2 * t₁ - t₁ ≤ (N_C \ used_C).card := by
                have : N_C.card ≤ (N_C \ used_C).card + t₁ := by linarith [hsplit, hused_C_in_N_C]
                exact (Nat.sub_le_sub_right h1' t₁).trans (Nat.sub_le_of_le_add this)
              exact (show t₂ - 3 * t₁ ≤ t₂ - 2 * t₁ - t₁ by
                rw [Nat.sub_sub, show 2 * t₁ + t₁ = 3 * t₁ by ring]).trans h2
            exact exists_select_cross_nbr_in_NC G hpart.1 ht₁ h500
              (fun y hy ↦ (hDdeg y hy).2.1) hv_min hk_bounds.1
              hused_D_sub hused_D_card hNCav_card hneed_lt
          obtain ⟨x_next, hx_next_av, hx_next_deg⟩ := hex_x
          obtain ⟨hx_next_NC, hx_next_not_used⟩ := Finset.mem_sdiff.mp hx_next_av
          have hφ_non_used : ∀ z : st.S_ℬ, z.1 ∉ insert c (𝒜 ∪ st.ℬ) → st.φ_ℬ z ∈ used_D := by
            intro z hz
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, ?_⟩)
            simp [hz]
          obtain ⟨st', hℬ'_eq, _, _⟩ :=
            exists_extend_one_bridgeReachSet hT.isTree h𝒜_sub G hpart.1
              (fun y hy ↦ (hDdeg y hy).2.2) hvC hx_next_NC st
              hy_next_root hy_next_not_𝒜 hy_next_not_ℬ hused_D_card
              Finset.subset_union_left hφ_non_used
              (fun ⟨z, hz⟩ ↦ hx_next_not_used (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩))
              hx_next_deg (by omega)
          have hdiff_new : (st'.S_ℬ \ insert c (𝒜 ∪ st'.ℬ)).ncard =
              (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard + need := by
            rw [st.hSℬ_eq, st'.hSℬ_eq,
              ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (fun y hy ↦ (h𝒜_sub hy).1)
                (fun y hy ↦ (st.hℬ_roots hy).1) st.hdisj𝒜ℬ,
              ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (fun y hy ↦ (h𝒜_sub hy).1)
                (fun y hy ↦ (st'.hℬ_roots hy).1) st'.hdisj𝒜ℬ]
            have hℬ'_fin : st'.ℬ.toFinset = insert y_next st.ℬ.toFinset := by
              ext w; simp [hℬ'_eq]
            rw [hℬ'_fin, Finset.sum_insert (by simp [hy_next_not_ℬ])]
            dsimp only [need]; omega
          have hsum_new : R_𝒜 + (st'.S_ℬ \ insert c (𝒜 ∪ st'.ℬ)).ncard =
              R_𝒜 + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1 ∧ i.1 < k_D + (j + 1)),
                ((T.bridgeReachSet (r i).1 c).ncard - 1) := by
            have hfilt_eq : Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1 ∧ i.1 < k_D + (j + 1)) =
                insert idx_next
                  (Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1 ∧ i.1 < k_D + j)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                idx_next, Fin.ext_iff]; omega
            rw [hfilt_eq, Finset.sum_insert (by simp [idx_next])]
            dsimp only [need, y_next] at hdiff_new; omega
          refine ⟨st', fun y hy ↦ ?_, ?_⟩
          · rw [hℬ'_eq] at hy
            rcases Set.mem_insert_iff.mp hy with rfl | hyℬ
            · exact ⟨idx_next, by simp [idx_next], by simp [idx_next], rfl⟩
            · obtain ⟨i, hi1, hi2, rfl⟩ := hℬ_sub hyℬ; exact ⟨i, hi1, by omega, rfl⟩
          · by_cases hnow : t₁ - 1 ≤ R_𝒜 + (st'.S_ℬ \ insert c (𝒜 ∪ st'.ℬ)).ncard
            · exact Or.inl ⟨hnow, by omega⟩
            · exact Or.inr ⟨hsum_new, by omega⟩
    obtain ⟨st, _, hprog⟩ := hloop (m - k_D) le_rfl
    have hbounds : t₁ - 1 ≤ R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard ∧
        R_𝒜 + (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard < 2 * t₁ := by
      rcases hprog with hdone | ⟨hsum_eq, halready⟩
      · exact hdone
      · have hfilt_all : Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1 ∧ i.1 < k_D + (m - k_D)) =
            Finset.univ.filter (fun i : Fin m ↦ k_D ≤ i.1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt_all] at hsum_eq
        omega
    let S₀ : Set W := st.S_ℬ ∪ T_𝒜
    have hS₀_eq_union : S₀ = insert c ((𝒜 ∪ st.ℬ) ∪ ⋃ y ∈ 𝒜 ∪ st.ℬ, T.bridgeReachSet y c) := by
      ext w; simp only [S₀, T_𝒜, st.hSℬ_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion,
        exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ((rfl | hw𝒜 | ⟨y, hyℬ, hwy⟩) | (rfl | ⟨y, hy𝒜, hwy⟩))
        exacts [Or.inl rfl, Or.inr (Or.inl (Or.inl hw𝒜)), Or.inr (Or.inr ⟨y, Or.inr hyℬ, hwy⟩),
          Or.inl rfl, Or.inr (Or.inr ⟨y, Or.inl hy𝒜, hwy⟩)]
      · rintro (rfl | (hw𝒜 | hwℬ) | ⟨y, hy𝒜 | hyℬ, hwy⟩)
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl hw𝒜)),
          Or.inl (Or.inr (Or.inr ⟨w, hwℬ, T.self_mem_bridgeReachSet w c⟩)),
          Or.inr (Or.inr ⟨y, hy𝒜, hwy⟩), Or.inl (Or.inr (Or.inr ⟨y, hyℬ, hwy⟩))]
    have hS₀_tree : (T.induce S₀).IsTree :=
      hS₀_eq_union ▸ isTree_insert_union_bridgeReachSet hT.isTree c
        (fun y hy ↦ hy.elim (fun h ↦ (h𝒜_sub h).1) (fun h ↦ (st.hℬ_roots h).1))
        (fun y hy ↦ hy.elim (fun h ↦ (h𝒜_sub h).1) (fun h ↦ (st.hℬ_roots h).1))
    have hS₀_sdiff_card : (S₀ \ insert c (𝒜 ∪ st.ℬ)).ncard =
        (st.S_ℬ \ insert c (𝒜 ∪ st.ℬ)).ncard + R_𝒜 := by
      have hdisj_emp : Disjoint (∅ : Set W) (𝒜 ∪ st.ℬ) :=
        Set.disjoint_left.mpr fun _ h ↦ False.elim h
      have h1 := ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (ℬ := 𝒜 ∪ st.ℬ)
        (Set.empty_subset _)
        (fun y hy ↦ Or.elim hy (fun h ↦ (h𝒜_sub h).1) (fun h ↦ (st.hℬ_roots h).1)) hdisj_emp
      have h2 : insert c (∅ ∪ ⋃ y ∈ 𝒜 ∪ st.ℬ, T.bridgeReachSet y c) \ insert c (∅ ∪ (𝒜 ∪ st.ℬ)) =
          S₀ \ insert c (𝒜 ∪ st.ℬ) := by
        rw [hS₀_eq_union, Set.empty_union, Set.empty_union]; ext w
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_union]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim Or.inl (fun h ↦ Or.inr (Or.inr h)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
        rcases h1 with h | h | h
        exacts [Or.inl h, False.elim (h2 (Or.inr h)), Or.inr h]
      rw [h2] at h1; rw [h1]
      have h3 := ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (fun y hy ↦ (h𝒜_sub hy).1)
        (fun y hy ↦ (st.hℬ_roots hy).1) st.hdisj𝒜ℬ
      rw [← st.hSℬ_eq] at h3; rw [h3]
      have h𝒜ℬ_fin : (𝒜 ∪ st.ℬ).toFinset = st.ℬ.toFinset ∪ 𝒜.toFinset := by ext w; simp [or_comm]
      have hdisj_fin : Disjoint st.ℬ.toFinset 𝒜.toFinset :=
        Set.disjoint_toFinset.mpr st.hdisj𝒜ℬ.symm
      rw [h𝒜ℬ_fin, Finset.sum_union hdisj_fin, add_left_cancel_iff, ← hT𝒜_sdiff_card]
      have hdisj_emp' : Disjoint (∅ : Set W) 𝒜 := Set.disjoint_left.mpr fun _ h ↦ False.elim h
      have h4 := ncard_sdiff_insert_union_bridgeReachSet hT.isTree c (Set.empty_subset _)
        (fun y hy ↦ (h𝒜_sub hy).1) hdisj_emp'
      have h5 : insert c (∅ ∪ ⋃ y ∈ 𝒜, T.bridgeReachSet y c) \ insert c (∅ ∪ 𝒜) = T_𝒜 \ S_init := by
        simp [T_𝒜, S_init]
      rwa [h5, eq_comm] at h4
    have hS₀_card : S₀.ncard ≤ 3 * t₁ := by
      have hS₀_lo : insert c (𝒜 ∪ st.ℬ) ⊆ S₀ := by
        rw [hS₀_eq_union]; intro w hw
        rcases Set.mem_insert_iff.mp hw with hwc | hw𝒜ℬ
        exacts [Or.inl hwc, Or.inr (Or.inl hw𝒜ℬ)]
      have h𝒜ℬ_lt : (𝒜 ∪ st.ℬ).ncard < t₁ :=
        (Set.ncard_le_ncard (Set.union_subset h𝒜_sub st.hℬ_roots) (Set.toFinite _)).trans_lt
          hm_lt_t₁
      have h1 : (insert c (𝒜 ∪ st.ℬ)).ncard ≤ (𝒜 ∪ st.ℬ).ncard + 1 :=
        Set.ncard_insert_le c (𝒜 ∪ st.ℬ)
      have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hS₀_lo (Set.toFinite S₀)
      omega
    have hAnon_card : t₁ - 1 ≤ (S₀ \ insert c (𝒜 ∪ st.ℬ)).ncard := by omega
    exact extend_with_T𝒜_and_finish hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_lo G hmax
      hpart hCD_le hvC h𝒜_sub st Set.subset_union_left
      Set.Subset.rfl hS₀_tree hS₀_card hAnon_card hUD_minDeg

/-- **Proposition 3.1, Case 2 (`lines 468–507`)**: if `T` is a `(t₁, t₂)`-tree (`1 ≤ t₁`,
`500 * t₁ ≤ t₂`) with a center `c ∈ I₁`, `2 * t₂ + max(5 * t₁² / (2 * t₂), 20 * √t₁) ≤ n`,
`Gᶜ.maxDegree < t₂`, and `(C, D)` is an approximate extremal partition for `G` with
`C.card ≤ D.card`, then `T ⊑ G`. -/
theorem exists_copy_of_center_of_approxExtremalPartition {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) (hmax : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) :
    T ⊑ G := by
  classical
  obtain ⟨hCdeg, hDdeg, _⟩ := approx_part_degrees hpart hCD_le hT.pos_right hn_lo
  by_cases hex_ge : ∃ v ∈ C, (nonSingletonRoots T c).ncard ≤ (G.neighborFinset v ∩ D).card
  · obtain ⟨v, hvC, hm_le⟩ := hex_ge
    have hn_ge : 2 * t₂ + 1 ≤ n := by
      have hsq : (1 : ℝ) ≤ Real.sqrt (t₁ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ht₁)
      have hmax_ge : (1 : ℝ) ≤ max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) :=
        le_max_of_le_right (by linarith)
      exact_mod_cast (show 2 * (t₂ : ℝ) + 1 ≤ (n : ℝ) by linarith)
    exact exists_copy_of_center_of_cross_ge_m hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hn_ge
      G hmax hpart.1 (fun x hx ↦ (hDdeg x hx).2.2) (fun u hu ↦ (hCdeg u hu).2.1) hvC hm_le
  · push Not at hex_ge
    exact exists_copy_of_center_of_cross_lt_m hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
      hn_lo G hmax hpart hCD_le hex_ge

end CaseCenter

/-! ### 4. Large-`D` Regime (`1 ≤ t₁ ≤ 15`) and Combined Proposition 3.1 (`lines 239–241`) -/

section MainProp

/-- When `2 * t₂ + 5 * t₁ ≤ n` (covering `1 ≤ t₁ ≤ 15` at `n = ⌊(201 / 100) * t₂⌋₊`),
`|D| ≥ t₂ + 3 * t₁` and any `(t₁, t₂)`-tree `T` embeds into `G` or `Gᶜ` directly from an
approximate extremal partition `(C, D)` with `C.card ≤ D.card` (requiring `Gᶜ.maxDegree < t₂`
when `T` has a center). -/
theorem exists_copy_of_approxExtremalPartition_large_D {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hn_ge : 2 * t₂ + 5 * t₁ ≤ n) (G : SimpleGraph (Fin n))
    (hmax : (∃ c : W, IsTreeCenter T I₂ t₂ c) → ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  classical
  have := Fintype.ofFinite W
  have hsum := partition_card_sum hpart.1 hpart.2.1
  have h2t₂ : 2 * t₂ + 5 * t₁ ≤ C.card + D.card := by omega
  have hD_ge : t₂ + 2 * t₁ + 1 ≤ D.card := by omega
  have hnat_of_real : ∀ k : ℕ, (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (k : ℝ) → t₂ ≤ k := by
    intro k hk
    have h2 : n ≤ 2 * k + 4 * t₁ := by
      exact_mod_cast (show (n : ℝ) ≤ 2 * (k : ℝ) + 4 * (t₁ : ℝ) by linarith)
    omega
  rw [isApproxExtremalPartition_iff] at hpart
  have hCdeg : ∀ x ∈ C, t₂ ≤ (Gᶜ.neighborFinset x ∩ D).card ∧
      (G.neighborFinset x ∩ D).card ≤ t₁ ∧ t₂ ≤ (G.neighborFinset x ∩ C).card := fun x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := hpart.2.2.1 x hx
    exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  have hDdeg : ∀ y ∈ D, t₂ ≤ (Gᶜ.neighborFinset y ∩ C).card ∧
      (G.neighborFinset y ∩ C).card ≤ t₁ ∧ t₂ ≤ (G.neighborFinset y ∩ D).card := fun y hy ↦ by
    obtain ⟨h1, h2, h3⟩ := hpart.2.2.2 y hy
    exact ⟨hnat_of_real _ h1, h2, hnat_of_real _ h3⟩
  have hC_pos : 0 < C.card := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    have h1 := (hDdeg y₀ hy₀).1
    have h2 := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := Gᶜ.neighborFinset y₀) (s₂ := C))
    omega
  by_cases hex_c : ∃ c : W, IsTreeCenter T I₂ t₂ c
  · obtain ⟨c, hc_center⟩ := hex_c
    have hmax' : ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂ := hmax ⟨c, hc_center⟩
    have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
    obtain ⟨v, hvC⟩ := Finset.card_pos.mp hC_pos
    have hGc_max : Gᶜ.maxDegree < t₂ := hmax'
    have hsplit := card_compl_neighborFinset_inter_add G hpart.1 hvC
    have hGc_le : (Gᶜ.neighborFinset v ∩ D).card ≤ t₂ - 1 := by
      have h1 := Finset.card_le_card
        (Finset.inter_subset_left (s₁ := Gᶜ.neighborFinset v) (s₂ := D))
      rw [Gᶜ.card_neighborFinset_eq_degree] at h1
      have h2 : Gᶜ.degree v < t₂ := lt_of_le_of_lt (Gᶜ.degree_le_maxDegree v) hGc_max
      omega
    have hm_lt : (nonSingletonRoots T c).ncard < t₁ :=
      nonSingletonRoots_ncard_lt hT ht₁ hBip hc₁ hc_I₁
    exact Or.inl (exists_copy_of_center_of_cross_ge_m hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
      (by omega) G hmax' hpart.1 (fun x hx ↦ (hDdeg x hx).2.2.trans' (Nat.sub_le t₂ (2 * t₁)))
      (fun u hu ↦ (hCdeg u hu).2.1) hvC (by omega))
  · refine Or.inr ?_
    obtain ⟨φ_b, _, _⟩ := exists_copy_into_bipartite hBip hT.isTree hcov
      hpart.1 (Finset.card_pos.mp hC_pos)
      (fun x hx ↦ hc₂ ▸ (hCdeg x hx).1)
      (fun y hy ↦ hc₁ ▸ (by have := (hDdeg y hy).1; omega))
    exact ⟨φ_b⟩

/-- **Proposition 3.1 (`Proposition \ref{mainlem}`, lines 239–241 and lines 443–507)**:
for `1 ≤ t₁`, `500 * t₁ ≤ t₂`, `2 * t₂ + max(5 * t₁² / (2 * t₂), 20 * √t₁) ≤ n`,
`Gᶜ.maxDegree < t₂` whenever `T` has a center, and an approximate extremal partition `(C, D)`
of `G` with `C.card ≤ D.card`, every `(t₁, t₂)`-tree `T` embeds into `G` or `Gᶜ`. -/
theorem exists_monochromatic_copy_of_approxExtremalPartition {W : Type*} [Finite W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hn_lo : 2 * (t₂ : ℝ) +
      max (5 * (t₁ : ℝ) ^ 2 / (2 * (t₂ : ℝ))) (20 * Real.sqrt (t₁ : ℝ)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n))
    (hmax : (∃ c : W, IsTreeCenter T I₂ t₂ c) → ∀ [DecidableRel Gᶜ.Adj], Gᶜ.maxDegree < t₂)
    {C D : Finset (Fin n)} (hpart : IsApproxExtremalPartition G t₁ C D) (hCD_le : C.card ≤ D.card) :
    T ⊑ G ∨ T ⊑ Gᶜ := by
  by_cases hex_c : ∃ c : W, IsTreeCenter T I₂ t₂ c
  · obtain ⟨c, hc_center⟩ := hex_c
    exact Or.inl (exists_copy_of_center_of_approxExtremalPartition hT ht₁ h500 hBip hcov hc₁ hc₂
      hc_center hn_lo G (hmax ⟨c, hc_center⟩) hpart hCD_le)
  · push Not at hex_c
    exact Or.inr (exists_copy_compl_of_no_center_of_approxExtremalPartition hT ht₁ h500 hBip hcov
      hc₁ hc₂ hex_c hn_lo G hpart hCD_le)

end MainProp

end Papers.arxiv_2606_11410
