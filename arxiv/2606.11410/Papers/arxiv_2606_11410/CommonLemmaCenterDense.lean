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

public import Papers.arxiv_2606_11410.CommonLemmaCenterBranch

/-!
# Dense-Half and High-Degree Center Embeddings (`Lemma \ref{commonlem}`, Case 1)

Intermediate center-embedding and dense-half extraction lemmas for **Case 1** (`lines 323–370`)
of Lemma `\label{commonlem}` in Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- `exists_isApproxExtremalPartition_of_dense_halves`
- `exists_isApproxExtremalPartition_of_sparse_cross`
- `exists_isApproxExtremalPartition_of_center_of_highDeg`
- `exists_copy_of_center_and_outside_Y₀_dense`

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{commonlem}`, Case 1 (`lines 332–370`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph


section DenseHalves

private lemma exists_copy_of_compl_large_split {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C D : Finset (Fin n)} (hdisj : Disjoint C D) (hcovCD : C ∪ D = Finset.univ)
    (hCD_compl : ∀ x ∈ C, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset x ∩ D).card : ℝ))
    (hDC_compl : ∀ y ∈ D, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset y ∩ C).card : ℝ))
    {v : Fin n} (hv_deg : t₂ ≤ Hᶜ.degree v)
    (hv_compl_C : (Hᶜ.neighborFinset v ∩ C).card < t₁) :
    T ⊑ Hᶜ := by
  classical
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, hc_not_L, hLc_tree, _, hI₁_diff, hI₂_diff, hL_I₂_sum⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hvC : v ∈ C := by
    by_contra hnvC
    have hvD : v ∈ D := (Finset.mem_union.mp (hcovCD ▸ Finset.mem_univ v)).resolve_left hnvC
    have h1 := hDC_compl v hvD
    have h2 : ((Hᶜ.neighborFinset v ∩ C).card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hv_compl_C.le
    linarith
  let φ₀ : (T.induce ({c} : Set W)).Copy Hᶜ := singletonCopy c v
  let A_target : Set (Fin n) := ((H.neighborFinset v ∩ C : Finset (Fin n)) : Set (Fin n))
  let target : W → Set (Fin n) := fun x ↦ if x ∈ I₁ then A_target else (D : Set (Fin n))
  have hv_not_A : v ∉ A_target := fun h ↦ H.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1
  have hdisj_AB : Disjoint A_target (D : Set (Fin n)) := Finset.disjoint_coe.mpr
    (hdisj.mono Finset.inter_subset_right Finset.Subset.rfl)
  obtain ⟨φ, hφ_S₀, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree
    (isTree_induce_singleton hT.isTree c) hLc_tree
    (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target
    (fun x ⟨hxLc, hxc⟩ p _ hpx u hu₀ hu_not ↦ by
      rcases Set.eq_univ_iff_forall.mp hcov x with hx₁ | hx₂
      · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hx₁ hpx.symm
        have hpc : p ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂
        have huD : u ∈ D := by
          simpa [target, Set.disjoint_right.mp hBip.disjoint hp₂] using hu_not hpc
        have h0 : {z : ({c} : Set W) | φ₀ z ∈ target x}.ncard = 0 := by
          have hemp : {z : ({c} : Set W) | φ₀ z ∈ target x} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
              change φ₀ z ∈ target x at hz; simp only [target, hx₁, ↓reduceIte] at hz
              exact hv_not_A hz
          rw [hemp, Set.ncard_empty]
        have h1_sub : {z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
            (I₁ \ {c}) \ {x} := fun z hz ↦
          ⟨⟨(Set.eq_univ_iff_forall.mp hcov z).resolve_right fun hz₂ ↦ hz.2 (by
              simp only [target, hx₁, Set.disjoint_right.mp hBip.disjoint hz₂, ↓reduceIte]
              exact hdisj_AB.symm),
            hz.1.1.2⟩, hz.1.2⟩
        have h1_le : {z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
            t₁ - 2 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr (show x ∈ I₁ \ {c} from ⟨hx₁, hxc⟩))
            (Set.toFinite (I₁ \ {c}))
          rw [Set.ncard_singleton, hI₁_diff] at hs
          exact (Set.ncard_le_ncard h1_sub (Set.toFinite _)).trans (by omega)
        have hsub_nbr :
            ((((Hᶜ.neighborFinset u ∩ C) \ Hᶜ.neighborFinset v).erase v : Finset (Fin n)) :
              Set (Fin n)) ⊆ Hᶜ.neighborSet u ∩ target x := by
          intro z hz
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter,
            mem_neighborFinset, Set.mem_inter_iff, mem_neighborSet, target, hx₁, ↓reduceIte,
            A_target] at hz ⊢
          refine ⟨hz.2.1.1, ?_, hz.2.1.2⟩
          by_contra hnv
          exact hz.2.2 ⟨hz.1.symm, hnv⟩
        have hcard_nbr : (Hᶜ.neighborFinset u ∩ C).card ≤
            (Hᶜ.neighborSet u ∩ target x).ncard + (Hᶜ.neighborFinset v ∩ C).card + 1 := by
          have h1 : ((Hᶜ.neighborFinset u ∩ C) \ Hᶜ.neighborFinset v).card - 1 ≤
              (((Hᶜ.neighborFinset u ∩ C) \ Hᶜ.neighborFinset v).erase v).card :=
            Finset.pred_card_le_card_erase
          have hs := Finset.card_sdiff_add_card_inter (Hᶜ.neighborFinset u ∩ C)
            (Hᶜ.neighborFinset v)
          have hinter := Finset.card_le_card (fun z hz ↦ by
            simp only [Finset.mem_inter] at hz ⊢; exact ⟨hz.2, hz.1.2⟩ :
            (Hᶜ.neighborFinset u ∩ C) ∩ Hᶜ.neighborFinset v ⊆ Hᶜ.neighborFinset v ∩ C)
          have h3 : (((Hᶜ.neighborFinset u ∩ C) \ Hᶜ.neighborFinset v).erase v).card ≤
              (Hᶜ.neighborSet u ∩ target x).ncard := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub_nbr (Set.toFinite _)
          omega
        have hdeg_u := hDC_compl u huD
        have hvC_r : ((Hᶜ.neighborFinset v ∩ C).card : ℝ) ≤ (t₁ : ℝ) :=
          Nat.cast_le.mpr hv_compl_C.le
        have hcard_r : ((Hᶜ.neighborFinset u ∩ C).card : ℝ) ≤
            ((Hᶜ.neighborSet u ∩ target x).ncard : ℝ) +
            ((Hᶜ.neighborFinset v ∩ C).card : ℝ) + 1 := by exact_mod_cast hcard_nbr
        have h1_r :
            ({z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard : ℝ) ≤
            (t₁ : ℝ) := (Nat.cast_le.mpr h1_le).trans (Nat.cast_le.mpr (Nat.sub_le t₁ 2))
        have hgoal_r : (0 : ℝ) +
            ({z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard : ℝ) <
            ((Hᶜ.neighborSet u ∩ target x).ncard : ℝ) := by linarith
        rw [h0]; exact_mod_cast hgoal_r
      · have hnx₁ : x ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hx₂
        have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hx₂ hpx.symm
        have h0 : {z : ({c} : Set W) | φ₀ z ∈ target x}.ncard = 0 := by
          have hemp : {z : ({c} : Set W) | φ₀ z ∈ target x} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
              change φ₀ z ∈ target x at hz
              simp only [target, hnx₁, ↓reduceIte, Finset.mem_coe] at hz
              exact Finset.disjoint_left.mp hdisj hvC hz
          rw [hemp, Set.ncard_empty]
        have h1_sub : {z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
            (I₂ \ L) \ {x} := fun z hz ↦
          ⟨⟨(Set.eq_univ_iff_forall.mp hcov z).resolve_left fun hz₁ ↦ by
              apply hz.2; simp only [target, hnx₁, hz₁, ↓reduceIte]; exact hdisj_AB,
            hz.1.1.1⟩, hz.1.2⟩
        have h1_le : {z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
            t₁ - 2 := by
          have hs := Set.ncard_sdiff_add_ncard_of_subset
            (Set.singleton_subset_iff.mpr (show x ∈ I₂ \ L from ⟨hx₂, hxLc⟩))
            (Set.toFinite (I₂ \ L))
          rw [Set.ncard_singleton] at hs
          change ((I₂ \ L) \ {x}).ncard + 1 = (I₂ \ treeLeavesInPart₂ T I₂).ncard at hs
          exact (Set.ncard_le_ncard h1_sub (Set.toFinite _)).trans (by omega)
        have hRHS : (Hᶜ.neighborFinset u ∩ D).card ≤ (Hᶜ.neighborSet u ∩ target x).ncard := by
          have heq : Hᶜ.neighborSet u ∩ target x =
              (((Hᶜ.neighborFinset u ∩ D : Finset (Fin n)) : Set (Fin n))) := by
            ext z; simp [target, hnx₁, mem_neighborSet]
          rw [heq, Set.ncard_coe_finset]
        by_cases hpc : p = c
        · have hu_eq : u = v := hu₀ (Set.mem_singleton_iff.mpr hpc)
          have hunion : Hᶜ.neighborFinset v =
              (Hᶜ.neighborFinset v ∩ C) ∪ (Hᶜ.neighborFinset v ∩ D) := by
            ext z; simp only [Finset.mem_union, Finset.mem_inter]
            have := Finset.mem_union.mp (hcovCD ▸ Finset.mem_univ z); tauto
          have hcard_u : Hᶜ.degree v ≤
              (Hᶜ.neighborFinset v ∩ C).card + (Hᶜ.neighborFinset v ∩ D).card := by
            rw [← Hᶜ.card_neighborFinset_eq_degree]
            exact (congrArg Finset.card hunion).trans_le (Finset.card_union_le _ _)
          have hvC_le : (Hᶜ.neighborFinset v ∩ C).card ≤ t₁ := hv_compl_C.le
          have hRHS_v : (Hᶜ.neighborFinset v ∩ D).card ≤ (Hᶜ.neighborSet u ∩ target x).ncard :=
            hu_eq ▸ hRHS
          change {z ∈ ((treeLeavesInPart₂ T I₂)ᶜ \ {c}) \ {x} |
            ¬ Disjoint (target z) (target x)}.ncard ≤ t₁ - 2 at h1_le
          omega
        · have huC : u ∈ C := by
            have hm := hu_not hpc
            simp only [target, hp₁, ↓reduceIte, A_target, Finset.mem_coe, Finset.mem_inter] at hm
            exact hm.2
          have hdeg_u := hCD_compl u huC
          have hcard_r : ((Hᶜ.neighborFinset u ∩ D).card : ℝ) ≤
              ((Hᶜ.neighborSet u ∩ target x).ncard : ℝ) := Nat.cast_le.mpr hRHS
          have h1_r :
              ({z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard : ℝ) ≤
              (t₁ : ℝ) := (Nat.cast_le.mpr h1_le).trans (Nat.cast_le.mpr (Nat.sub_le t₁ 2))
          have hgoal_r : (0 : ℝ) +
              ({z ∈ ((Lᶜ : Set W) \ {c}) \ {x} | ¬ Disjoint (target z) (target x)}.ncard : ℝ) <
              ((Hᶜ.neighborSet u ∩ target x).ncard : ℝ) := by linarith
          rw [h0]; exact_mod_cast hgoal_r)
  refine ⟨((exists_extend_tree_copy_of_hall hBip Set.Subset.rfl φ).mpr ?_).choose⟩
  rintro ⟨L', hL'sub, _, hlt⟩
  let U : Set (Fin n) := {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ Hᶜ.Adj (φ p) z}
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
    let M : Finset (Fin n) := Hᶜ.neighborFinset v
    have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦
      ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩,
        (hφ_S₀ ⟨c, rfl⟩).symm ▸ (Hᶜ.mem_neighborFinset v z).mp hz⟩
    have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' (I₂ \ L) := by
      rintro x ⟨_, hxM⟩
      have hxM' : φ x ∈ Hᶜ.neighborFinset v := hxM
      rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
      · by_cases hxc : x.1 = c
        · have hfxv : φ x = v := (congrArg φ (Subtype.ext hxc)).trans (hφ_S₀ ⟨c, rfl⟩)
          exact False.elim (Hᶜ.notMem_neighborFinset_self v (hfxv ▸ hxM'))
        · have hm := hφ_t x hxc
          simp only [target, hx₁, ↓reduceIte, A_target, Finset.mem_coe, Finset.mem_inter] at hm
          exact False.elim (((Hᶜ.mem_neighborFinset v (φ x)).mp hxM').2
            ((H.mem_neighborFinset v (φ x)).mp hm.1))
      · exact ⟨hx₂, x.2⟩
    have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ L).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard (by rintro y ⟨x, hx, rfl⟩; exact hpre_M hx) (Set.toFinite _)
    have hL'_le : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
    have hM_card : t₂ ≤ M.card := (Hᶜ.card_neighborFinset_eq_degree v).symm ▸ hv_deg
    change L'.ncard ≤ (treeLeavesInPart₂ T I₂).ncard at hL'_le
    change (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard at hpre_M_card
    exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt
  · exact center_hall_noncenter_obstruction' hT ht₁ hBip hcov hc₁ hc₂ hc_center L rfl φ
      hL'sub h_c (fun p hp₁ hpc _ ↦ by
        have hm := hφ_t p hpc
        simp only [target, hp₁, ↓reduceIte, A_target, Finset.mem_coe, Finset.mem_inter] at hm
        have hsub : ((Hᶜ.neighborFinset (φ p) ∩ D : Finset (Fin n)) : Set (Fin n)) ⊆
            Hᶜ.neighborSet (φ p) := fun z hz ↦
          (Hᶜ.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz).1
        exact (hCD_compl (φ p) hm.2).trans
          (Nat.cast_le.mpr (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _)))) hlt

private lemma degree_le_inter_add_inter_add_rest {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {C' D' : Finset (Fin n)} (hdisj' : Disjoint C' D') (x : Fin n) :
    H.degree x ≤
      (H.neighborFinset x ∩ C').card + (H.neighborFinset x ∩ D').card +
        (n - C'.card - D'.card) := by
  have hsub : H.neighborFinset x ⊆
      (H.neighborFinset x ∩ C') ∪ (H.neighborFinset x ∩ D') ∪ (Finset.univ \ (C' ∪ D')) := by
    intro z hz
    by_cases hzC : z ∈ C'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzC⟩))
    · by_cases hzD : z ∈ D'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzD⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, fun h ↦ (Finset.mem_union.mp h).elim hzC hzD⟩)
  have hc1 := (H.card_neighborFinset_eq_degree x).symm.le.trans
    ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
  have hc4 : (Finset.univ \ (C' ∪ D')).card = n - C'.card - D'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_union_of_disjoint hdisj']
    omega
  omega

private lemma ncard_neighborSet_le_of_pred_le_degree {W : Type*} [Fintype W] {T : SimpleGraph W}
    {t₂ n : ℕ} {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {v : Fin n} (hv_deg : t₂ - 1 ≤ H.degree v) (hv_compl : Hᶜ.degree v < t₂) :
    (T.neighborSet c).ncard ≤ H.degree v := by
  classical
  have hc_le_t₂ : (T.neighborSet c).ncard ≤ t₂ :=
    (Set.ncard_le_ncard (fun _ hw ↦ hBip.mem_of_mem_adj (hc_center.mem_part₁ hBip hcov) hw)
      (Set.toFinite I₂)).trans_eq hc₂
  rcases eq_or_lt_of_le hv_deg with heq | hlt
  · have hdeg_sum := degree_add_degree_compl H v
    have hHc_ge : t₂ - 1 ≤ Hᶜ.degree v := by omega
    rcases eq_or_lt_of_le hHc_ge with heqc | hltc
    · have hmax := hn_deg (by omega : n = 2 * t₂ - 1)
      rw [T.ncard_neighborSet]; have := T.degree_le_maxDegree c; omega
    · omega
  · omega

private lemma side_compl_ge_of_dense_halves {n t₁ t₂ : ℕ} (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' : Finset (Fin n)} (hdisj' : Disjoint C' D')
    (hC'_min : (n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (C'.card : ℝ))
    (hD'_min : (n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (D'.card : ℝ))
    (h_compl_split : ∀ v : Fin n, t₂ ≤ Hᶜ.degree v →
      (Hᶜ.neighborFinset v ∩ C').card < t₁ ∨ (Hᶜ.neighborFinset v ∩ D').card < t₁)
    (h_clq_split : ∀ v : Fin n, t₂ - 1 ≤ H.degree v → Hᶜ.degree v < t₂ →
      (H.neighborFinset v ∩ C').card < t₁ ∨ (H.neighborFinset v ∩ D').card < t₁)
    {x : Fin n} (hx_le : (H.neighborFinset x ∩ D').card ≤ (H.neighborFinset x ∩ C').card) :
    (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset x ∩ D').card : ℝ) := by
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hn_r : 2 * (t₂ : ℝ) - 1 ≤ (n : ℝ) := by
    have : 2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
    linarith
  have hCD'_sum_le : C'.card + D'.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj']
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hdeg_sum := degree_add_degree_compl H x
  have hdisj_H : ((H.neighborFinset x ∩ C').card : ℝ) +
      ((H.neighborFinset x ∩ D').card : ℝ) ≤ (H.degree x : ℝ) := by
    have h1 : (H.neighborFinset x ∩ C').card + (H.neighborFinset x ∩ D').card ≤ H.degree x := by
      rw [← Finset.card_union_of_disjoint
        (hdisj'.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    exact_mod_cast h1
  have herD_r : (D'.card : ℝ) - 1 ≤ (((D'.erase x).card : ℕ) : ℝ) := by
    have : (D'.card : ℝ) ≤ (((D'.erase x).card : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by have := Finset.pred_card_le_card_erase (s := D') (a := x); omega :
        D'.card ≤ (D'.erase x).card + 1)
    linarith
  have hsumD_r : ((H.neighborFinset x ∩ D').card : ℝ) +
      ((Hᶜ.neighborFinset x ∩ D').card : ℝ) = (((D'.erase x).card : ℕ) : ℝ) := by
    exact_mod_cast card_neighborFinset_inter_add_compl H x D'
  have hsum_r : (C'.card : ℝ) + (D'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hCD'_sum_le
  have hx_r : ((H.neighborFinset x ∩ D').card : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ) := Nat.cast_le.mpr hx_le
  by_cases hHc_big : t₂ ≤ Hᶜ.degree x
  · have hHc_r : (t₂ : ℝ) ≤ (Hᶜ.degree x : ℝ) := Nat.cast_le.mpr hHc_big
    have hdeg_sum_r : (H.degree x : ℝ) + (Hᶜ.degree x : ℝ) = (n : ℝ) - 1 := by
      have : (H.degree x : ℝ) + (Hᶜ.degree x : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (by
          have h1 := degree_add_degree_compl H x
          have h2 : 1 ≤ n := x.pos
          omega : H.degree x + Hᶜ.degree x + 1 = n)
      linarith
    have hHc_split := degree_le_inter_add_inter_add_rest Hᶜ hdisj' x
    have h1 : t₂ + C'.card + D'.card ≤
        (Hᶜ.neighborFinset x ∩ C').card + (Hᶜ.neighborFinset x ∩ D').card + n := by
      have := hHc_split; omega
    have h_r : (t₂ : ℝ) + (C'.card : ℝ) + (D'.card : ℝ) ≤
        ((Hᶜ.neighborFinset x ∩ C').card : ℝ) + ((Hᶜ.neighborFinset x ∩ D').card : ℝ) +
        (n : ℝ) := by exact_mod_cast h1
    rcases h_compl_split x hHc_big with hltC | hltD
    · have : ((Hᶜ.neighborFinset x ∩ C').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hltC.le
      linarith
    · have hsumC_r : ((H.neighborFinset x ∩ C').card : ℝ) +
          ((Hᶜ.neighborFinset x ∩ C').card : ℝ) ≤ (C'.card : ℝ) := by
        exact_mod_cast (by
          have := card_neighborFinset_inter_add_compl H x C'
          have := Finset.card_erase_le (s := C') (a := x)
          omega : (H.neighborFinset x ∩ C').card + (Hᶜ.neighborFinset x ∩ C').card ≤ C'.card)
      have : ((Hᶜ.neighborFinset x ∩ D').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hltD.le
      linarith
  · push Not at hHc_big
    rcases h_clq_split x (by omega : t₂ - 1 ≤ H.degree x) hHc_big with hltC | hltD
    · have : ((H.neighborFinset x ∩ C').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hltC.le
      linarith
    · have : ((H.neighborFinset x ∩ D').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hltD.le
      linarith

/-- Upgrades two disjoint almost-spanning sets `C', D'` that are each dense in `H` and
cross-dense in `Hᶜ` into a balanced approximate extremal partition `(C, D)` with
`#C ≤ #D` and `Δ(Hᶜ) < t₂`. -/
lemma exists_isApproxExtremalPartition_of_dense_halves {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    {C' D' : Finset (Fin n)} (hdisj' : Disjoint C' D')
    (hCD'_compl : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset x ∩ D').card : ℝ))
    (hDC'_compl : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset y ∩ C').card : ℝ))
    (hCC'_deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ))
    (hDD'_deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset y ∩ D').card : ℝ))
    (hC'_min : (n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (C'.card : ℝ))
    (hD'_min : (n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (D'.card : ℝ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  classical
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hn_r : 2 * (t₂ : ℝ) - 1 ≤ (n : ℝ) := by
    have : 2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
    linarith
  have hCD'_sum_le : C'.card + D'.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj']
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum_r : (C'.card : ℝ) + (D'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hCD'_sum_le
  have h_compl_split : ∀ v : Fin n, t₂ ≤ Hᶜ.degree v →
      (Hᶜ.neighborFinset v ∩ C').card < t₁ ∨ (Hᶜ.neighborFinset v ∩ D').card < t₁ := by
    intro v hv_deg; by_contra hboth; push Not at hboth
    exact hnoHc (exists_copy_of_center_bipartite_split hT ht₁ h500 hBip hcov hc₁ hc₂
      hc_center Hᶜ hdisj' hCD'_compl hDC'_compl hv_deg hboth.1 hboth.2)
  have h_clq_split : ∀ v : Fin n, t₂ - 1 ≤ H.degree v → Hᶜ.degree v < t₂ →
      (H.neighborFinset v ∩ C').card < t₁ ∨ (H.neighborFinset v ∩ D').card < t₁ := by
    intro v hv_deg hv_compl; by_contra hboth; push Not at hboth
    exact hnoH (exists_copy_of_center_clique_split hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center H hdisj'
      hCC'_deg hDD'_deg hv_deg
      (ncard_neighborSet_le_of_pred_le_degree hBip hcov hc₂ hc_center hn_lo hn_deg H
        hv_deg hv_compl)
      hboth.1 hboth.2)
  let C : Finset (Fin n) := Finset.univ.filter
    (fun v ↦ (H.neighborFinset v ∩ D').card < (H.neighborFinset v ∩ C').card)
  let D : Finset (Fin n) := Finset.univ \ C
  have hdisjCD : Disjoint C D := Finset.disjoint_sdiff
  have hcovCD : C ∪ D = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
  have hC'_sub : C' ⊆ C := fun v hv ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ v, ?_⟩
    have h1 := hCC'_deg v hv; have h2 := hCD'_compl v hv
    have hC'_ge : ((H.neighborFinset v ∩ C').card : ℝ) ≤ (C'.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have h3 : ((H.neighborFinset v ∩ D').card : ℝ) +
        ((Hᶜ.neighborFinset v ∩ D').card : ℝ) = (((D'.erase v).card : ℕ) : ℝ) := by
      exact_mod_cast card_neighborFinset_inter_add_compl H v D'
    have h4 : (((D'.erase v).card : ℕ) : ℝ) ≤ (D'.card : ℝ) := Nat.cast_le.mpr Finset.card_erase_le
    exact_mod_cast (by linarith : ((H.neighborFinset v ∩ D').card : ℝ) <
      ((H.neighborFinset v ∩ C').card : ℝ))
  have hD'_sub : D' ⊆ D := fun v hv ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter]; refine ⟨Finset.mem_univ v, fun ⟨_, hlt⟩ ↦ ?_⟩
    have h1 := hDD'_deg v hv; have h2 := hDC'_compl v hv
    have hD'_ge : ((H.neighborFinset v ∩ D').card : ℝ) ≤ (D'.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have h3 : ((H.neighborFinset v ∩ C').card : ℝ) +
        ((Hᶜ.neighborFinset v ∩ C').card : ℝ) = (((C'.erase v).card : ℕ) : ℝ) := by
      exact_mod_cast card_neighborFinset_inter_add_compl H v C'
    have h4 : (((C'.erase v).card : ℕ) : ℝ) ≤ (C'.card : ℝ) := Nat.cast_le.mpr Finset.card_erase_le
    have hlt_r : ((H.neighborFinset v ∩ D').card : ℝ) <
        ((H.neighborFinset v ∩ C').card : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hCD_compl : ∀ x ∈ C, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset x ∩ D).card : ℝ) := fun x hx ↦
    (side_compl_ge_of_dense_halves h500 hn_lo H hdisj' hC'_min hD'_min
      h_compl_split h_clq_split (Finset.mem_filter.mp hx).2.le).trans
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hD'_sub)))
  have hDC_compl : ∀ y ∈ D, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset y ∩ C).card : ℝ) := fun y hy ↦ by
    have hy' : (H.neighborFinset y ∩ C').card ≤ (H.neighborFinset y ∩ D').card := by
      have := (Finset.mem_sdiff.mp hy).2
      rw [Finset.mem_filter] at this; push Not at this; exact this (Finset.mem_univ y)
    exact (side_compl_ge_of_dense_halves h500 hn_lo H hdisj'.symm
      hD'_min hC'_min
      (fun v hv ↦ (h_compl_split v hv).symm)
      (fun v hv hvc ↦ (h_clq_split v hv hvc).symm) hy').trans
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hC'_sub)))
  have hHc_deg_lt : ∀ v : Fin n, Hᶜ.degree v < t₂ := by
    intro v; by_contra hge; push Not at hge
    have hsplit_CD : (Hᶜ.neighborFinset v ∩ C).card < t₁ ∨ (Hᶜ.neighborFinset v ∩ D).card < t₁ := by
      by_contra hboth; push Not at hboth
      exact hnoHc (exists_copy_of_center_bipartite_split hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center Hᶜ hdisjCD hCD_compl hDC_compl hge hboth.1 hboth.2)
    rcases Finset.mem_union.mp (hcovCD ▸ Finset.mem_univ v) with hvC | hvD
    · have hvD_big : t₁ ≤ (Hᶜ.neighborFinset v ∩ D).card := by
        have := hCD_compl v hvC
        exact_mod_cast (by linarith : (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset v ∩ D).card : ℝ))
      exact hnoHc (exists_copy_of_compl_large_split hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center H hdisjCD hcovCD hCD_compl hDC_compl hge
        (hsplit_CD.resolve_right (not_lt.mpr hvD_big)))
    · have hvC_big : t₁ ≤ (Hᶜ.neighborFinset v ∩ C).card := by
        have := hDC_compl v hvD
        exact_mod_cast (by linarith : (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset v ∩ C).card : ℝ))
      exact hnoHc (exists_copy_of_compl_large_split hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center H hdisjCD.symm (Finset.union_comm C D ▸ hcovCD) hDC_compl hCD_compl hge
        (hsplit_CD.resolve_left (not_lt.mpr hvC_big)))
  have hCC_deg : ∀ x ∈ C, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C).card : ℝ) := fun x hx ↦ by
    have hx' := (Finset.mem_filter.mp hx).2
    have hdeg_sum := degree_add_degree_compl H x; have hHc_x := hHc_deg_lt x
    have hD'_lt : (H.neighborFinset x ∩ D').card < t₁ := by
      rcases h_clq_split x (by omega : t₂ - 1 ≤ H.degree x) hHc_x with h | h <;> omega
    have hH_split := degree_le_inter_add_inter_add_rest H hdisj' x
    have h1 := Finset.card_le_card
      (Finset.inter_subset_inter_left (s := H.neighborFinset x) hC'_sub)
    have h_r : (t₂ : ℝ) + (C'.card : ℝ) + (D'.card : ℝ) ≤
        ((H.neighborFinset x ∩ C).card : ℝ) + ((H.neighborFinset x ∩ D').card : ℝ) +
        (n : ℝ) + 1 := by exact_mod_cast (by omega : t₂ + C'.card + D'.card ≤
      (H.neighborFinset x ∩ C).card + (H.neighborFinset x ∩ D').card + n + 1)
    have hD'_r : ((H.neighborFinset x ∩ D').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hD'_lt.le
    linarith
  have hDD_deg : ∀ y ∈ D, (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset y ∩ D).card : ℝ) := fun y hy ↦ by
    have hy' : (H.neighborFinset y ∩ C').card ≤ (H.neighborFinset y ∩ D').card := by
      have := (Finset.mem_sdiff.mp hy).2
      rw [Finset.mem_filter] at this; push Not at this; exact this (Finset.mem_univ y)
    have hdeg_sum := degree_add_degree_compl H y; have hHc_y := hHc_deg_lt y
    have hC'_lt : (H.neighborFinset y ∩ C').card < t₁ := by
      rcases h_clq_split y (by omega : t₂ - 1 ≤ H.degree y) hHc_y with h | h <;> omega
    have hH_split := degree_le_inter_add_inter_add_rest H hdisj' y
    have h1 := Finset.card_le_card
      (Finset.inter_subset_inter_left (s := H.neighborFinset y) hD'_sub)
    have h_r : (t₂ : ℝ) + (C'.card : ℝ) + (D'.card : ℝ) ≤
        ((H.neighborFinset y ∩ C').card : ℝ) + ((H.neighborFinset y ∩ D).card : ℝ) +
        (n : ℝ) + 1 := by exact_mod_cast (by omega : t₂ + C'.card + D'.card ≤
      (H.neighborFinset y ∩ C').card + (H.neighborFinset y ∩ D).card + n + 1)
    have hC'_r : ((H.neighborFinset y ∩ C').card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hC'_lt.le
    linarith
  have h_cross_le :
      (∀ v ∈ C, (H.neighborFinset v ∩ D).card ≤ t₁) ∧
      (∀ v ∈ D, (H.neighborFinset v ∩ C).card ≤ t₁) := by
    have hsplit_H : ∀ v : Fin n,
        (H.neighborFinset v ∩ C).card < t₁ ∨ (H.neighborFinset v ∩ D).card < t₁ := by
      intro v; have hdeg_sum := degree_add_degree_compl H v; have hHc_v := hHc_deg_lt v
      have hv_deg : t₂ - 1 ≤ H.degree v := by omega
      by_contra hboth; push Not at hboth
      exact hnoH (exists_copy_of_center_clique_split hT ht₁ h500 hBip hcov hc₁ hc₂
        hc_center H hdisjCD hCC_deg hDD_deg hv_deg
        (ncard_neighborSet_le_of_pred_le_degree hBip hcov hc₂ hc_center hn_lo hn_deg H
          hv_deg hHc_v)
        hboth.1 hboth.2)
    refine ⟨fun v hvC ↦ ?_, fun v hvD ↦ ?_⟩
    · have hvC_big : t₁ ≤ (H.neighborFinset v ∩ C).card := by
        have := hCC_deg v hvC
        exact_mod_cast (by linarith : (t₁ : ℝ) ≤ ((H.neighborFinset v ∩ C).card : ℝ))
      exact ((hsplit_H v).resolve_left (not_lt.mpr hvC_big)).le
    · have hvD_big : t₁ ≤ (H.neighborFinset v ∩ D).card := by
        have := hDD_deg v hvD
        exact_mod_cast (by linarith : (t₁ : ℝ) ≤ ((H.neighborFinset v ∩ D).card : ℝ))
      exact ((hsplit_H v).resolve_right (not_lt.mpr hvD_big)).le
  have hCD_sum : C.card + D.card = n := by
    rw [← Finset.card_union_of_disjoint hdisjCD, hcovCD, Finset.card_univ, Fintype.card_fin]
  have hCD'_pos : 0 < C'.card + D'.card := by
    have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    exact_mod_cast (by linarith : (0 : ℝ) < (C'.card : ℝ) + (D'.card : ℝ))
  have hC_ne : C.Nonempty := by
    rcases Nat.eq_zero_or_pos C'.card with h0 | hpos
    · have hD'_pos : 0 < D'.card := by omega
      obtain ⟨y, hyD'⟩ := Finset.card_pos.mp hD'_pos
      have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
      have h1 := hDC'_compl y hyD'
      have hpos_r : (0 : ℝ) < ((Hᶜ.neighborFinset y ∩ C').card : ℝ) := by linarith
      have hpos_n : 0 < (Hᶜ.neighborFinset y ∩ C').card := by exact_mod_cast hpos_r
      exact (Finset.card_pos.mp (hpos_n.trans_le
        (Finset.card_le_card Finset.inter_subset_right))).mono hC'_sub
    · exact (Finset.card_pos.mp hpos).mono hC'_sub
  have hD_ne : D.Nonempty := by
    rcases Nat.eq_zero_or_pos D'.card with h0 | hpos
    · have hC'_pos : 0 < C'.card := by omega
      obtain ⟨x, hxC'⟩ := Finset.card_pos.mp hC'_pos
      have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
      have h1 := hCD'_compl x hxC'
      have hpos_r : (0 : ℝ) < ((Hᶜ.neighborFinset x ∩ D').card : ℝ) := by linarith
      have hpos_n : 0 < (Hᶜ.neighborFinset x ∩ D').card := by exact_mod_cast hpos_r
      exact (Finset.card_pos.mp (hpos_n.trans_le
        (Finset.card_le_card Finset.inter_subset_right))).mono hD'_sub
    · exact (Finset.card_pos.mp hpos).mono hD'_sub
  have hD_le : D.card ≤ t₂ + t₁ - 1 := by
    obtain ⟨v₀, hv₀C⟩ := hC_ne
    have h1 := card_neighborFinset_inter_add_compl H v₀ D
    rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisjCD hv₀C)] at h1
    have h2 := (Finset.card_le_card Finset.inter_subset_left :
      (Hᶜ.neighborFinset v₀ ∩ D).card ≤ (Hᶜ.neighborFinset v₀).card).trans_eq
      (Hᶜ.card_neighborFinset_eq_degree v₀)
    have h3 := hHc_deg_lt v₀; have h4 := h_cross_le.1 v₀ hv₀C; omega
  have hC_le : C.card ≤ t₂ + t₁ - 1 := by
    obtain ⟨v₀, hv₀D⟩ := hD_ne
    have h1 := card_neighborFinset_inter_add_compl H v₀ C
    rw [Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hdisjCD hv₀D)] at h1
    have h2 := (Finset.card_le_card Finset.inter_subset_left :
      (Hᶜ.neighborFinset v₀ ∩ C).card ≤ (Hᶜ.neighborFinset v₀).card).trans_eq
      (Hᶜ.card_neighborFinset_eq_degree v₀)
    have h3 := hHc_deg_lt v₀; have h4 := h_cross_le.2 v₀ hv₀D; omega
  have hside_bounds : ∀ {A_s B_s : Finset (Fin n)}, Disjoint A_s B_s → A_s.card + B_s.card = n →
      A_s.card ≤ t₂ + t₁ - 1 → B_s.card ≤ t₂ + t₁ - 1 →
      ∀ v ∈ A_s, (H.neighborFinset v ∩ B_s).card ≤ t₁ →
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset v ∩ B_s).card : ℝ) ∧
      (H.neighborFinset v ∩ B_s).card ≤ t₁ ∧
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((H.neighborFinset v ∩ A_s).card : ℝ) := by
    intro A_s B_s hdisjAB hsumAB hAle hBle v hvA hcross
    have h1 := card_neighborFinset_inter_add_compl H v B_s
    rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisjAB hvA)] at h1
    have h2 := card_neighborFinset_inter_add_compl H v A_s
    have her : A_s.card - 1 ≤ (A_s.erase v).card := Finset.pred_card_le_card_erase
    have h3 : (Hᶜ.neighborFinset v ∩ A_s).card + (Hᶜ.neighborFinset v ∩ B_s).card ≤
        Hᶜ.degree v := by
      rw [← Finset.card_union_of_disjoint
        (hdisjAB.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Hᶜ.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)
    have h4 := hHc_deg_lt v
    have hA_r : (A_s.card : ℝ) + 1 ≤ (t₂ : ℝ) + (t₁ : ℝ) := by
      exact_mod_cast (by omega : A_s.card + 1 ≤ t₂ + t₁)
    have hB_r : (B_s.card : ℝ) + 1 ≤ (t₂ : ℝ) + (t₁ : ℝ) := by
      exact_mod_cast (by omega : B_s.card + 1 ≤ t₂ + t₁)
    have hAB_r : (A_s.card : ℝ) + (B_s.card : ℝ) = (n : ℝ) := by exact_mod_cast hsumAB
    have hcross_r : ((H.neighborFinset v ∩ B_s).card : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr hcross
    have h1_r : ((H.neighborFinset v ∩ B_s).card : ℝ) +
        ((Hᶜ.neighborFinset v ∩ B_s).card : ℝ) = (B_s.card : ℝ) := by exact_mod_cast h1
    have h_int_r : (n : ℝ) ≤ ((H.neighborFinset v ∩ A_s).card : ℝ) + (t₂ : ℝ) + (t₁ : ℝ) := by
      exact_mod_cast (by omega : n ≤ (H.neighborFinset v ∩ A_s).card + t₂ + t₁)
    exact ⟨by linarith, hcross, by linarith⟩
  have hpart : IsApproxExtremalPartition H t₁ C D :=
    isApproxExtremalPartition_of H hdisjCD hcovCD
      (fun v hvC ↦ hside_bounds hdisjCD hCD_sum hC_le hD_le v hvC (h_cross_le.1 v hvC))
      (fun v hvD ↦ hside_bounds hdisjCD.symm (add_comm C.card D.card ▸ hCD_sum) hD_le hC_le
        v hvD (h_cross_le.2 v hvD))
  have hmaxHc : ∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂ := by
    intro _
    rw [SimpleGraph.maxDegree, WithBot.unbotD_lt_iff (fun _ ↦ by omega)]
    cases hmax : (Finset.image (fun v ↦ Hᶜ.degree v) Finset.univ).max with
    | bot => exact WithBot.bot_lt_coe t₂
    | coe m =>
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max hmax)
      refine WithBot.coe_lt_coe.mpr ?_; rw [← hv]; convert hHc_deg_lt v
  rcases le_total C.card D.card with hle | hge
  · exact ⟨C, D, hpart, hle, hmaxHc⟩
  · exact ⟨D, C, hpart.symm, hge, hmaxHc⟩

end DenseHalves

/-! ### 4. Main Case 1 Proof (`Lemma \ref{commonlem}`, Case 1) -/

section Main

/-- Rewrites the degree of a vertex `v ∈ Zᶜ` in `H.induce Zᶜ` as `#(H.neighborFinset v \ Z)`. -/
lemma induce_compl_degree_eq_card_sdiff {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (Z : Finset (Fin n))
    (v : ((Zᶜ : Finset (Fin n)) : Set (Fin n))) :
    (H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v =
      (H.neighborFinset v.1 \ Z).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1; ext z
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_coe, Finset.mem_compl,
    exists_and_left, exists_prop, exists_eq_right_right, Finset.mem_sdiff]

private lemma dense_halves_from_sparse_bip {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    (hn_lo : 2 * t₂ - 1 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z X₀ Y₀ C' D' : Finset (Fin n)} {v₀ : Fin n}
    (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_H : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_Hc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Hᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hdisjXY : Disjoint X₀ Y₀)
    (hXY_sub : X₀ ∪ Y₀ ⊆ (Zᶜ : Finset (Fin n)))
    (hcovXY : ∀ z ∈ (Zᶜ : Finset (Fin n)), z ≠ v₀ → z ∈ X₀ ∪ Y₀)
    (hX₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (X₀.card : ℝ))
    (hY₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (Y₀.card : ℝ))
    (hC'sub : C' ⊆ X₀) (hD'sub : D' ⊆ Y₀)
    {K : ℝ} (hK_le : K ≤ (1 / 15 : ℝ) * (t₂ : ℝ))
    (hdel : ((X₀.card - C'.card : ℕ) : ℝ) + ((Y₀.card - D'.card : ℕ) : ℝ) < K)
    (hcross : ∀ x ∈ C', ((H.neighborFinset x ∩ D').card : ℝ) < K) :
    ((n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (C'.card : ℝ)) ∧
    (∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ)) ∧
    (∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((Hᶜ.neighborFinset x ∩ D').card : ℝ)) := by
  classical
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have hn_r : 2 * (t₂ : ℝ) - 1 ≤ (n : ℝ) := by
    have : 2 * (t₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t₂ ≤ n + 1)
    linarith
  have hZ_r : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) := by
    exact_mod_cast (hZcard.trans (Nat.sub_le (4 * t₁) 2))
  have hXY_sum : X₀.card + Y₀.card + Z.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisjXY]
    have h1 := Finset.card_le_card hXY_sub
    rw [Finset.card_compl, Fintype.card_fin] at h1
    have h2 : Z.card ≤ n := (Finset.card_le_univ Z).trans_eq (Fintype.card_fin n)
    omega
  have hXY_r : (X₀.card : ℝ) + (Y₀.card : ℝ) + (Z.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXY_sum
  have hC'le : C'.card ≤ X₀.card := Finset.card_le_card hC'sub
  have hD'le : D'.card ≤ Y₀.card := Finset.card_le_card hD'sub
  have hdelX_r : (X₀.card : ℝ) - (C'.card : ℝ) ≤ K := by
    have h1 : (X₀.card : ℝ) - (C'.card : ℝ) = ((X₀.card - C'.card : ℕ) : ℝ) :=
      (Nat.cast_sub hC'le).symm
    have h2 : (0 : ℝ) ≤ ((Y₀.card - D'.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdelY_r : (Y₀.card : ℝ) - (D'.card : ℝ) ≤ K := by
    have h1 : (Y₀.card : ℝ) - (D'.card : ℝ) = ((Y₀.card - D'.card : ℕ) : ℝ) :=
      (Nat.cast_sub hD'le).symm
    have h2 : (0 : ℝ) ≤ ((X₀.card - C'.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hC'_size : (n : ℝ) / 2 - (1 / 10 : ℝ) * (t₂ : ℝ) - 6 * (t₁ : ℝ) + 2 ≤ (C'.card : ℝ) := by
    linarith
  have hnbr_bound : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (x : Fin n),
      (G'.neighborFinset x \ Z).card ≤
        (G'.neighborFinset x ∩ X₀).card + (G'.neighborFinset x ∩ D').card +
          (Y₀.card - D'.card) + 1 := fun G' _ x ↦ by
    have hsub : G'.neighborFinset x \ Z ⊆
        (G'.neighborFinset x ∩ X₀) ∪ (G'.neighborFinset x ∩ D') ∪ (Y₀ \ D') ∪ {v₀} := by
      intro z hz; obtain ⟨hzN, hzZ⟩ := Finset.mem_sdiff.mp hz
      by_cases hzv : z = v₀
      · subst hzv; simp
      · rcases Finset.mem_union.mp (hcovXY z (Finset.mem_compl.mpr hzZ) hzv) with hzX | hzY
        · simp [hzN, hzX]
        · by_cases hzD : z ∈ D' <;> simp [hzN, hzY, hzD]
    have hc := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          _))
    rw [Finset.card_sdiff_of_subset hD'sub, Finset.card_singleton] at hc; exact hc
  refine ⟨hC'_size, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxX₀ : x ∈ X₀ := hC'sub hx
    have hxZc : x ∈ ((Zᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.mem_coe.mpr (hXY_sub (Finset.mem_union_left Y₀ hxX₀))
    have hdegH := hZdeg_H ⟨x, hxZc⟩; rw [induce_compl_degree_eq_card_sdiff] at hdegH
    have hX_split : (H.neighborFinset x ∩ X₀).card ≤
        (H.neighborFinset x ∩ C').card + (X₀.card - C'.card) := by
      have hsub : H.neighborFinset x ∩ X₀ ⊆ (H.neighborFinset x ∩ C') ∪ (X₀ \ C') := by
        intro z hz; obtain ⟨hzN, hzX⟩ := Finset.mem_inter.mp hz
        by_cases hzC : z ∈ C' <;> simp [hzN, hzX, hzC]
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rwa [Finset.card_sdiff_of_subset hC'sub] at hc
    have hsplit_r : ((H.neighborFinset x \ Z).card : ℝ) ≤
        ((H.neighborFinset x ∩ C').card : ℝ) + ((X₀.card - C'.card : ℕ) : ℝ) +
        ((H.neighborFinset x ∩ D').card : ℝ) + ((Y₀.card - D'.card : ℕ) : ℝ) + 1 := by
      exact_mod_cast (hnbr_bound H x).trans (by omega)
    have hxD'_lt := hcross x hx
    linarith
  · have hxX₀ : x ∈ X₀ := hC'sub hx
    have hxZc : x ∈ ((Zᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Finset.mem_coe.mpr (hXY_sub (Finset.mem_union_left Y₀ hxX₀))
    have hdegH := hZdeg_H ⟨x, hxZc⟩; rw [induce_compl_degree_eq_card_sdiff] at hdegH
    have hdegHc := hZdeg_Hc ⟨x, hxZc⟩; rw [induce_compl_degree_eq_card_sdiff] at hdegHc
    have hX_split := card_neighborFinset_inter_add_compl H x X₀
    rw [Finset.card_erase_of_mem hxX₀] at hX_split
    have hH_b := hnbr_bound H x; have hHc_b := hnbr_bound Hᶜ x
    have hX₀_pos : 1 ≤ X₀.card := Finset.card_pos.mpr ⟨x, hxX₀⟩
    have hsum_r : ((H.neighborFinset x \ Z).card : ℝ) + ((Hᶜ.neighborFinset x \ Z).card : ℝ) + 1 ≤
        (X₀.card : ℝ) + ((H.neighborFinset x ∩ D').card : ℝ) +
        ((Hᶜ.neighborFinset x ∩ D').card : ℝ) + 2 * ((Y₀.card - D'.card : ℕ) : ℝ) + 2 := by
      exact_mod_cast
        (by omega : (H.neighborFinset x \ Z).card + (Hᶜ.neighborFinset x \ Z).card + 1 ≤
          X₀.card + (H.neighborFinset x ∩ D').card + (Hᶜ.neighborFinset x ∩ D').card +
          2 * (Y₀.card - D'.card) + 2)
    have hxD'_lt := hcross x hx
    linarith

/-- Extracts an approximate extremal partition when the bipartite edge count between `X₀` and
`Y₀` is strictly below `2.01 * t₁ * t₂`, cleaning both halves to dense halves. -/
lemma exists_isApproxExtremalPartition_of_sparse_cross {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_H : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_Hc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Hᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    {v₀ : Fin n}
    (hX₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ ((H.neighborFinset v₀ \ Z).card : ℝ))
    (hY₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ ((Hᶜ.neighborFinset v₀ \ Z).card : ℝ))
    (hsparse : ∑ x ∈ H.neighborFinset v₀ \ Z,
      ((H.neighborFinset x ∩ (Hᶜ.neighborFinset v₀ \ Z)).card : ℝ) <
      (201 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ)) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  classical
  let X₀ := H.neighborFinset v₀ \ Z; let Y₀ := Hᶜ.neighborFinset v₀ \ Z
  have hdisjXY : Disjoint X₀ Y₀ :=
    (disjoint_neighborFinset_compl H v₀).mono Finset.sdiff_subset Finset.sdiff_subset
  have hXY_sub : X₀ ∪ Y₀ ⊆ (Zᶜ : Finset (Fin n)) := fun z hz ↦
    Finset.mem_compl.mpr ((Finset.mem_union.mp hz).elim
      (fun h ↦ (Finset.mem_sdiff.mp h).2) (fun h ↦ (Finset.mem_sdiff.mp h).2))
  have hcovXY : ∀ z ∈ (Zᶜ : Finset (Fin n)), z ≠ v₀ → z ∈ X₀ ∪ Y₀ := fun z hzZc hzv ↦ by
    have hzZ : z ∉ Z := Finset.mem_compl.mp hzZc
    simp only [X₀, Y₀, Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset, compl_adj]
    by_cases hadj : H.Adj v₀ z
    · exact Or.inl ⟨hadj, hzZ⟩
    · exact Or.inr ⟨⟨hzv.symm, hadj⟩, hzZ⟩
  have ht₁r : (1 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by linarith
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hpos : 0 < (202 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := by positivity
  let K : ℝ := Real.sqrt ((202 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ))
  have hK_sq : K ^ 2 = (202 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ) := Real.sq_sqrt hpos.le
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hpos
  have hK_le : K ≤ (1 / 15 : ℝ) * (t₂ : ℝ) := by
    nlinarith only [hK_sq, sq_nonneg (K - (1 / 15 : ℝ) * (t₂ : ℝ)), h500r, ht₁r]
  obtain ⟨C', hC'sub, D', hD'sub, hdel, hC'D'_lt, hD'C'_lt⟩ :=
    exists_bipartite_maxDeg_lt_after_delete H hK_pos (by linarith)
  have h1 := dense_halves_from_sparse_bip ht₁ h500 hn_lo H hZcard hZdeg_H hZdeg_Hc
    hdisjXY hXY_sub hcovXY hX₀_ge hY₀_ge hC'sub hD'sub hK_le hdel hC'D'_lt
  have h2 := dense_halves_from_sparse_bip ht₁ h500 hn_lo H hZcard hZdeg_H hZdeg_Hc
    hdisjXY.symm (Finset.union_comm X₀ Y₀ ▸ hXY_sub)
    (fun z hz hzv ↦ Finset.union_comm X₀ Y₀ ▸ hcovXY z hz hzv) hY₀_ge hX₀_ge hD'sub hC'sub
    hK_le (add_comm ((X₀.card - C'.card : ℕ) : ℝ) _ ▸ hdel) hD'C'_lt
  exact exists_isApproxExtremalPartition_of_dense_halves hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
    hn_lo hn_hi hn_deg H hnoH hnoHc (hdisjXY.mono hC'sub hD'sub) h1.2.2 h2.2.2 h1.2.1 h2.2.1
    h1.1 h2.1

/-- Extracts an approximate extremal partition when some vertex `v₀ ∉ Z` has `H.degree v₀ ≥ t₂`. -/
lemma exists_isApproxExtremalPartition_of_center_of_highDeg {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_lo : 2 * t₂ - 1 ≤ n) (hn_hi : (n : ℝ) ≤ (201 / 100 : ℝ) * (t₂ : ℝ))
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnoH : ¬ (T ⊑ H)) (hnoHc : ¬ (T ⊑ Hᶜ))
    {Z : Finset (Fin n)} (hZcard : Z.card ≤ 4 * t₁ - 2)
    (hZdeg_H : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hZdeg_Hc : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((Hᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    {v₀ : Fin n} (hv₀Z : v₀ ∉ Z) (hv₀_deg : t₂ ≤ H.degree v₀) :
    (∃ C D : Finset (Fin n), IsApproxExtremalPartition H t₁ C D ∧ C.card ≤ D.card ∧
      (∀ [DecidableRel Hᶜ.Adj], Hᶜ.maxDegree < t₂)) := by
  classical
  let X₀ := H.neighborFinset v₀ \ Z; let Y₀ := Hᶜ.neighborFinset v₀ \ Z
  have hv₀Zc : v₀ ∈ ((Zᶜ : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finset.mem_compl.mpr hv₀Z)
  have hX₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (X₀.card : ℝ) := by
    have h := hZdeg_H ⟨v₀, hv₀Zc⟩; rw [induce_compl_degree_eq_card_sdiff] at h; linarith
  have hY₀_ge : (n : ℝ) / 2 - 10 * (t₁ : ℝ) ≤ (Y₀.card : ℝ) := by
    have h := hZdeg_Hc ⟨v₀, hv₀Zc⟩; rw [induce_compl_degree_eq_card_sdiff] at h; linarith
  rcases lt_or_ge (∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ))
    ((201 / 100 : ℝ) * (t₁ : ℝ) * (t₂ : ℝ)) with hsparse | hdense
  · exact exists_isApproxExtremalPartition_of_sparse_cross hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
      hn_lo hn_hi hn_deg H hnoH hnoHc hZcard hZdeg_H hZdeg_Hc hX₀_ge hY₀_ge hsparse
  · have hdisjXY : Disjoint X₀ Y₀ :=
      (disjoint_neighborFinset_compl H v₀).mono Finset.sdiff_subset Finset.sdiff_subset
    have hXY_le : X₀.card + Y₀.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisjXY]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    obtain ⟨A, hAsub, B, hBsub, hAne, hBne, hAdeg, hBdeg, _⟩ :=
      exists_bipartite_core_of_sum_gt H ht₁
        (sum_gt_of_sum_real_ge ht₁ h500 hXY_le hn_hi hdense)
    exact False.elim (hnoH (exists_copy_of_center_and_bipartite_core_large hT ht₁ h500 hBip hcov
      hc₁ hc₂ hc_center hn_lo H hZdeg_H hv₀_deg hAsub hBsub hAne hBne hAdeg hBdeg))

/-- Embeds a centered `(t₁, t₂)`-tree `T` into `H` on `n = 2 * t₂ - 1` vertices (`Δ(T) < t₂`)
when `H.degree v₀ = t₂ - 1` and `Y₀` contains a dense subset `U₀` disjoint from `B` with a
vertex `w' ∈ U₀` having an `H`-neighbor in `A` and `|N_H(v₀) ∪ N_H(w')| ≥ t₂ + 2 * t₁`. -/
lemma exists_copy_of_center_and_outside_Y₀_dense {W : Type*} [Fintype W]
    {T : SimpleGraph W} {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁)
    (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    (hcov : I₁ ∪ I₂ = Set.univ) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (hn_deg : ∀ [DecidableRel T.Adj], n = 2 * t₂ - 1 → T.maxDegree < t₂)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {Z A B U₀ : Finset (Fin n)} {v₀ w' : Fin n}
    (hZdeg : ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ))
    (hv₀_eq : H.degree v₀ = t₂ - 1) (hn_eq : n = 2 * t₂ - 1)
    (hAsub : A ⊆ H.neighborFinset v₀ \ Z) (hBsub : B ⊆ Hᶜ.neighborFinset v₀ \ Z)
    (hBne : B.Nonempty)
    (hAdeg : ∀ a ∈ A, t₁ ≤ (H.neighborFinset a ∩ B).card)
    (hBdeg : ∀ b ∈ B, t₁ ≤ (H.neighborFinset b ∩ A).card)
    (hU₀_sub_Y₀ : U₀ ⊆ Hᶜ.neighborFinset v₀ \ Z) (hdisj_BU₀ : Disjoint B U₀)
    (hw'U : w' ∈ U₀)
    (hU_deg : ∀ y ∈ U₀, 2 * t₁ + 3 ≤ (H.neighborFinset y ∩ U₀).card)
    (hw'_A : ∃ a₀ ∈ A, H.Adj w' a₀)
    (hw'_union : t₂ + 2 * t₁ ≤ (H.neighborFinset v₀ ∪ H.neighborFinset w').card) :
    T ⊑ H := by
  classical
  have hdisj_AU₀ : Disjoint A U₀ := Finset.disjoint_left.mpr fun z hzA hzU ↦
    ((Hᶜ.mem_neighborFinset v₀ z).mp (Finset.mem_sdiff.mp (hU₀_sub_Y₀ hzU)).1).2
      ((H.mem_neighborFinset v₀ z).mp (Finset.mem_sdiff.mp (hAsub hzA)).1)
  let L := treeLeavesInPart₂ T I₂
  obtain ⟨hc_I₁, hc_not_L, hLc_tree, hLc_card, hI₁_diff, hI₂_diff, hL_I₂_sum⟩ :=
    center_nonLeaf_setup hT ht₁ hBip hcov hc₁ hc₂ hc_center
  have hmaxT : T.maxDegree < t₂ := hn_deg hn_eq
  have hNc_le : (T.neighborSet c).ncard ≤ t₂ - 1 := by
    rw [T.ncard_neighborSet]; have := T.degree_le_maxDegree c; omega
  obtain ⟨a₀, ha₀A, hwa₀⟩ := hw'_A
  rcases exists_noncenter_leaf_parent_or_deep_branch hT hBip hcov hc₂ hc_center hNc_le with
    ⟨ℓ₁, hℓ₁L, hncℓ₁, hall_leaf⟩ | ⟨p₂, ⟨hp₂_I₂L, hncp₂⟩, _, _, _, _⟩
  · exact exists_copy_of_center_and_noncenter_leaf_parent hT ht₁ h500 hBip hcov hc₁ hc₂
      hc_center (by omega) H hZdeg hv₀_eq hAsub hBsub hBne (hU₀_sub_Y₀ hw'U)
      ⟨a₀, ha₀A, hwa₀⟩ hw'_union hAdeg hBdeg hℓ₁L hncℓ₁ hall_leaf
  · have hp₂_ne_c : p₂ ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂_I₂L.1
    obtain ⟨r, ⟨hr_ch, hp₂_sec_r⟩, _⟩ :=
      (hT.isTree.mem_sector_ne_iff_existsUnique_child).mp
        ⟨hT.isTree.isAncestor_root c p₂, hp₂_ne_c⟩
    have hr_adj : T.Adj c r := hr_ch.adj
    have hr_ne_c : r ≠ c := hr_ch.ne.symm
    have hr_I₂ : r ∈ I₂ := hBip.mem_of_mem_adj hc_I₁ hr_adj
    have hp₂_ne_r : p₂ ≠ r := fun h ↦ hncp₂ (h ▸ hr_adj)
    have hr_not_L : r ∉ L := fun hrL ↦ by
      obtain ⟨w_ch, ⟨hw_ch, _⟩, _⟩ :=
        (hT.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hp₂_sec_r, hp₂_ne_r⟩
      exact hw_ch.ne_root (hrL.1.eq_of_adj hw_ch.adj hr_adj.symm)
    obtain ⟨u₁', ⟨hu₁'_ch, hp₂_sec_u⟩, _⟩ :=
      (hT.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hp₂_sec_r, hp₂_ne_r⟩
    have hu₁'_adj : T.Adj r u₁' := hu₁'_ch.adj
    have hu₁'_ne_r : u₁' ≠ r := hu₁'_ch.ne.symm
    have hu₁'_I₁ : u₁' ∈ I₁ := hBip.symm.mem_of_mem_adj hr_I₂ hu₁'_adj
    have hu₁'_ne_c : u₁' ≠ c := hu₁'_ch.ne_root
    have hu₁'_not_L : u₁' ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hu₁'_I₁ h.2
    let Sub : Set W := hT.isTree.sector c u₁'
    have hc_not_Sub : c ∉ Sub := fun hc ↦
      hu₁'_ne_c (hT.isTree.isAncestor_root_iff.mp hc)
    have hr_not_Sub : r ∉ Sub := hT.isTree.notMem_sector_of_isChild hu₁'_ch
    have hu₁'_in_Sub : u₁' ∈ Sub := hT.isTree.self_mem_sector c u₁'
    have hp₂_in_Sub : p₂ ∈ Sub := hp₂_sec_u
    have hp₂_ne_u₁' : p₂ ≠ u₁' := fun h ↦
      Set.disjoint_left.mp hBip.disjoint (h ▸ hu₁'_I₁) hp₂_I₂L.1
    let S₀ : Set W := {c, r, u₁'}
    have hS₀_sub : S₀ ⊆ (Lᶜ : Set W) := by
      intro z hz
      simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hS₀_tree : (T.induce S₀).IsTree := by
      refine ⟨⟨fun x y ↦ ?_⟩, hT.isTree.isAcyclic.induce _⟩
      have hrc : ∀ z : S₀, (T.induce S₀).Reachable ⟨r, Or.inr (Or.inl rfl)⟩ z := fun z ↦ by
        rcases z with ⟨z, hz⟩
        simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact Adj.reachable hr_adj.symm
        · exact Reachable.refl _
        · exact Adj.reachable hu₁'_adj
      exact (hrc x).symm.trans (hrc y)
    let f₀ : W → Fin n := fun z ↦ if z = c then v₀ else if z = r then a₀ else w'
    have hf₀_c : f₀ c = v₀ := by simp [f₀]
    have hf₀_r : f₀ r = a₀ := by simp [f₀, hr_ne_c]
    have hf₀_u : f₀ u₁' = w' := by simp [f₀, hu₁'_ne_c, hu₁'_ne_r]
    let φ₀ : (T.induce S₀).Copy H := by
      refine ⟨⟨fun x ↦ f₀ x.1, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ Subtype.ext ?_⟩
      · rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        change T.Adj x y at hxy; change H.Adj (f₀ x) (f₀ y)
        simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
        · exact False.elim (T.loopless.irrefl c hxy)
        · rw [hf₀_c, hf₀_r]
          exact (H.mem_neighborFinset v₀ a₀).mp (Finset.mem_sdiff.mp (hAsub ha₀A)).1
        · exact False.elim (Set.disjoint_left.mp hBip.disjoint hu₁'_I₁
            (hBip.mem_of_mem_adj hc_I₁ hxy))
        · rw [hf₀_r, hf₀_c]
          exact ((H.mem_neighborFinset v₀ a₀).mp (Finset.mem_sdiff.mp (hAsub ha₀A)).1).symm
        · exact False.elim (T.loopless.irrefl r hxy)
        · rw [hf₀_r, hf₀_u]; exact hwa₀.symm
        · exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁
            (hBip.mem_of_mem_adj hu₁'_I₁ hxy))
        · rw [hf₀_u, hf₀_r]; exact hwa₀
        · exact False.elim (T.loopless.irrefl u₁' hxy)
      · have hva₀ : v₀ ≠ a₀ := H.ne_of_adj ((H.mem_neighborFinset v₀ a₀).mp
          (Finset.mem_sdiff.mp (hAsub ha₀A)).1)
        have hvw' : v₀ ≠ w' := fun h ↦
          Hᶜ.notMem_neighborFinset_self v₀ (h ▸ (Finset.mem_sdiff.mp (hU₀_sub_Y₀ hw'U)).1)
        have ha₀w' : a₀ ≠ w' := (H.ne_of_adj hwa₀).symm
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
        change f₀ x = f₀ y at heq; change x = y
        simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at heq ⊢
        · rw [hf₀_c, hf₀_r] at heq; exact False.elim (hva₀ heq)
        · rw [hf₀_c, hf₀_u] at heq; exact False.elim (hvw' heq)
        · rw [hf₀_r, hf₀_c] at heq; exact False.elim (hva₀ heq.symm)
        · rw [hf₀_r, hf₀_u] at heq; exact False.elim (ha₀w' heq)
        · rw [hf₀_u, hf₀_c] at heq; exact False.elim (hvw' heq.symm)
        · rw [hf₀_u, hf₀_r] at heq; exact False.elim (ha₀w' heq.symm)
    have hdisj_AB : Disjoint A B :=
      (disjoint_neighborFinset_compl H v₀).mono
        (hAsub.trans Finset.sdiff_subset) (hBsub.trans Finset.sdiff_subset)
    let target : W → Set (Fin n) := fun x ↦
      if x ∈ Sub then (U₀ : Set (Fin n))
      else if x ∈ I₁ then (B : Set (Fin n)) else (A : Set (Fin n))
    have hSub_adj_iff : ∀ {x p : W}, x ∈ (Lᶜ : Set W) \ S₀ → p ∈ (Lᶜ : Set W) → T.Adj p x →
        (x ∈ Sub ↔ p ∈ Sub) := by
      intro x p ⟨_, hxS₀⟩ _ hpx
      have hxu₁' : x ≠ u₁' := fun h ↦ hxS₀ (Or.inr (Or.inr h))
      rcases hT.isTree.adj_iff_isChild_or_isChild.mp hpx with hch | hch
      · have hpar := hT.isTree.isAncestor_treeParent_of_isChild hch
        change hT.isTree.IsAncestor c u₁' x ↔ hT.isTree.IsAncestor c u₁' p
        rw [hT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hch.ne_root, hpar]
        exact ⟨fun h ↦ h.resolve_left hxu₁'.symm, Or.inr⟩
      · have hpar := hT.isTree.isAncestor_treeParent_of_isChild hch
        have hpu₁' : p ≠ u₁' := fun hp ↦
          hxS₀ (Or.inr (Or.inl (hpar.symm.trans
            (hp ▸ hT.isTree.isAncestor_treeParent_of_isChild hu₁'_ch))))
        change hT.isTree.IsAncestor c u₁' x ↔ hT.isTree.IsAncestor c u₁' p
        rw [hT.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hch.ne_root, hpar]
        exact ⟨Or.inr, fun h ↦ h.resolve_left hpu₁'.symm⟩
    obtain ⟨φ, hφ_S₀, hφ_t⟩ := exists_extend_forest_copy_greedy hT.isTree hS₀_tree hLc_tree
      hS₀_sub φ₀ target
      (fun x ⟨hxLc, hxS₀⟩ p hpLc hpx u hu₀ hu_not ↦ by
        by_cases hxSub : x ∈ Sub
        · have h1_le : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
              2 * t₁ - 2 := by
            have hs := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxLc)
              (Set.toFinite (Lᶜ : Set W))
            rw [Set.ncard_singleton] at hs
            change ((Lᶜ : Set W) \ {x}).ncard + 1 = (treeLeavesInPart₂ T I₂)ᶜ.ncard at hs
            have hsub1 : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
                (Lᶜ : Set W) \ {x} := fun z hz ↦ ⟨hz.1.1.1, hz.1.2⟩
            exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
          have hpSub : p ∈ Sub := (hSub_adj_iff ⟨hxLc, hxS₀⟩ hpLc hpx).mp hxSub
          have huU₀ : u ∈ U₀ := by
            by_cases hpS₀ : p ∈ S₀
            · simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS₀
              rcases hpS₀ with rfl | rfl | rfl
              · exact False.elim (hc_not_Sub hpSub)
              · exact False.elim (hr_not_Sub hpSub)
              · exact ((hu₀ (Or.inr (Or.inr rfl))).trans hf₀_u) ▸ hw'U
            · simpa [target, hpSub] using hu_not hpS₀
          have h0_le : {z : S₀ | φ₀ z ∈ target x}.ncard ≤ 1 := by
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            have hsub0 : Subtype.val '' {z : S₀ | φ₀ z ∈ target x} ⊆ ({u₁'} : Set W) := by
              rintro _ ⟨⟨z, hzS₀⟩, hz, rfl⟩
              change f₀ z ∈ target x at hz
              simp only [target, hxSub, ↓reduceIte, Finset.mem_coe] at hz
              simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS₀
              rcases hzS₀ with rfl | rfl | rfl
              · rw [hf₀_c] at hz
                exact False.elim (Hᶜ.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp
                  (hU₀_sub_Y₀ hz)).1)
              · rw [hf₀_r] at hz
                exact False.elim (Finset.disjoint_left.mp hdisj_AU₀ ha₀A hz)
              · exact Set.mem_singleton _
            exact (Set.ncard_le_ncard hsub0 (Set.toFinite _)).trans (by simp)
          have hRHS : (H.neighborFinset u ∩ U₀).card ≤ (H.neighborSet u ∩ target x).ncard := by
            have heq : H.neighborSet u ∩ target x =
                (((H.neighborFinset u ∩ U₀ : Finset (Fin n)) : Set (Fin n))) := by
              ext z; simp [target, hxSub, mem_neighborSet]
            rw [heq, Set.ncard_coe_finset]
          have hdeg_u := hU_deg u huU₀; dsimp only [L] at h1_le
          have := h1_le; have := h0_le; omega
        · have hp_not_Sub : p ∉ Sub := fun h ↦ hxSub ((hSub_adj_iff ⟨hxLc, hxS₀⟩ hpLc hpx).mpr h)
          rcases Set.eq_univ_iff_forall.mp hcov x with hx₁ | hx₂
          · have h0 : {z : S₀ | φ₀ z ∈ target x}.ncard = 0 := by
              have hempty : {z : S₀ | φ₀ z ∈ target x} = ∅ :=
                Set.eq_empty_iff_forall_notMem.mpr fun ⟨z, hzS₀⟩ hz ↦ by
                  change f₀ z ∈ target x at hz
                  simp only [target, hxSub, hx₁, ↓reduceIte, Finset.mem_coe] at hz
                  simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS₀
                  rcases hzS₀ with rfl | rfl | rfl
                  · rw [hf₀_c] at hz
                    exact Hᶜ.notMem_neighborFinset_self v₀ (Finset.mem_sdiff.mp (hBsub hz)).1
                  · rw [hf₀_r] at hz
                    exact Finset.disjoint_left.mp hdisj_AB ha₀A hz
                  · rw [hf₀_u] at hz
                    exact Finset.disjoint_right.mp hdisj_BU₀ hw'U hz
              rw [hempty, Set.ncard_empty]
            have h1_le : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
                t₁ - 2 := by
              have hsub1 : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
                  (I₁ \ {c}) \ {x} := fun z hz ↦ by
                refine ⟨⟨?_, fun hzc ↦ hz.1.1.2 (Or.inl hzc)⟩, hz.1.2⟩
                by_contra hz₁
                apply hz.2
                simp only [target, hxSub, hx₁, hz₁, ↓reduceIte]
                split_ifs with hzSub
                · exact Finset.disjoint_coe.mpr hdisj_BU₀.symm
                · exact Finset.disjoint_coe.mpr hdisj_AB
              have hs := Set.ncard_sdiff_add_ncard_of_subset
                (Set.singleton_subset_iff.mpr
                  (show x ∈ I₁ \ {c} from ⟨hx₁, fun hxc ↦ hxS₀ (Or.inl hxc)⟩))
                (Set.toFinite (I₁ \ {c}))
              rw [Set.ncard_singleton] at hs
              exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
            have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hx₁ hpx.symm
            have huA : u ∈ A := by
              by_cases hpS₀ : p ∈ S₀
              · simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS₀
                rcases hpS₀ with rfl | rfl | rfl
                · exact False.elim (Set.disjoint_left.mp hBip.disjoint hc_I₁ hp₂)
                · exact ((hu₀ (Or.inr (Or.inl rfl))).trans hf₀_r) ▸ ha₀A
                · exact False.elim (Set.disjoint_left.mp hBip.disjoint hu₁'_I₁ hp₂)
              · simpa [target, hp_not_Sub, Set.disjoint_right.mp hBip.disjoint hp₂] using
                  hu_not hpS₀
            have hRHS : (H.neighborFinset u ∩ B).card ≤ (H.neighborSet u ∩ target x).ncard := by
              have heq : H.neighborSet u ∩ target x =
                  (((H.neighborFinset u ∩ B : Finset (Fin n)) : Set (Fin n))) := by
                ext z; simp [target, hxSub, hx₁, mem_neighborSet]
              rw [heq, Set.ncard_coe_finset]
            have hdeg_u := hAdeg u huA; dsimp only [L] at h1_le
            have := h1_le; have := h0; omega
          · have hnx₁ : x ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hx₂
            have h0_le : {z : S₀ | φ₀ z ∈ target x}.ncard ≤ 1 := by
              rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
              have hsub0 : Subtype.val '' {z : S₀ | φ₀ z ∈ target x} ⊆ ({r} : Set W) := by
                rintro _ ⟨⟨z, hzS₀⟩, hz, rfl⟩
                change f₀ z ∈ target x at hz
                simp only [target, hxSub, hnx₁, ↓reduceIte, Finset.mem_coe] at hz
                simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS₀
                rcases hzS₀ with rfl | rfl | rfl
                · rw [hf₀_c] at hz
                  exact False.elim (H.notMem_neighborFinset_self v₀
                    (Finset.mem_sdiff.mp (hAsub hz)).1)
                · exact Set.mem_singleton _
                · rw [hf₀_u] at hz
                  exact False.elim (Finset.disjoint_right.mp hdisj_AU₀ hw'U hz)
              exact (Set.ncard_le_ncard hsub0 (Set.toFinite _)).trans (by simp)
            have hr_IL : r ∈ I₂ \ L := ⟨hr_I₂, hr_not_L⟩
            have hs1 := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr hr_IL) (Set.toFinite (I₂ \ L))
            rw [Set.ncard_singleton] at hs1
            have hp₂_ILr : p₂ ∈ (I₂ \ L) \ {r} := ⟨hp₂_I₂L, hp₂_ne_r⟩
            have hpos_ILr : 1 ≤ ((I₂ \ L) \ {r}).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨p₂, hp₂_ILr⟩
            change ((I₂ \ L) \ {r}).ncard + 1 = (I₂ \ treeLeavesInPart₂ T I₂).ncard at hs1
            have h1_le : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)}.ncard ≤
                t₁ - 3 := by
              have hsub1 : {z ∈ ((Lᶜ : Set W) \ S₀) \ {x} | ¬ Disjoint (target z) (target x)} ⊆
                  ((I₂ \ L) \ {r}) \ {x} := fun z hz ↦ by
                have hzI₂ : z ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov z).resolve_left fun hz₁ ↦ by
                  apply hz.2
                  simp only [target, hxSub, hnx₁, hz₁, ↓reduceIte]
                  split_ifs with hzSub
                  · exact Finset.disjoint_coe.mpr hdisj_AU₀.symm
                  · exact Finset.disjoint_coe.mpr hdisj_AB.symm
                exact ⟨⟨⟨hzI₂, hz.1.1.1⟩, fun hzr ↦ hz.1.1.2 (Or.inr (Or.inl hzr))⟩, hz.1.2⟩
              have hx_ILr : x ∈ (I₂ \ L) \ {r} :=
                ⟨⟨hx₂, hxLc⟩, fun hxr ↦ hxS₀ (Or.inr (Or.inl hxr))⟩
              have hs2 := Set.ncard_sdiff_add_ncard_of_subset
                (Set.singleton_subset_iff.mpr hx_ILr) (Set.toFinite ((I₂ \ L) \ {r}))
              rw [Set.ncard_singleton] at hs2
              exact (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by omega)
            have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hx₂ hpx.symm
            have hRHS : t₁ ≤ (H.neighborSet u ∩ target x).ncard := by
              by_cases hpS₀ : p ∈ S₀
              · simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS₀
                rcases hpS₀ with rfl | rfl | rfl
                · have heq_u : u = v₀ := (hu₀ (Or.inl rfl)).trans hf₀_c
                  have heq : H.neighborSet u ∩ target x =
                      ((A : Finset (Fin n)) : Set (Fin n)) := by
                    ext z; simp only [Set.mem_inter_iff, mem_neighborSet, target, hxSub, hnx₁,
                      ↓reduceIte, Finset.mem_coe, heq_u]
                    exact ⟨fun h ↦ h.2, fun hzA ↦ ⟨(H.mem_neighborFinset v₀ z).mp
                      (Finset.mem_sdiff.mp (hAsub hzA)).1, hzA⟩⟩
                  rw [heq, Set.ncard_coe_finset]
                  obtain ⟨b₀, hb₀B⟩ := hBne
                  exact (hBdeg b₀ hb₀B).trans (Finset.card_le_card Finset.inter_subset_right)
                · exact False.elim (Set.disjoint_left.mp hBip.disjoint hp₁ hr_I₂)
                · exact False.elim (hp_not_Sub hu₁'_in_Sub)
              · have hm := hu_not hpS₀
                simp only [target, hp_not_Sub, hp₁, ↓reduceIte, Finset.mem_coe] at hm
                have heq : H.neighborSet u ∩ target x =
                    (((H.neighborFinset u ∩ A : Finset (Fin n)) : Set (Fin n))) := by
                  ext z; simp [target, hxSub, hnx₁, mem_neighborSet]
                rw [heq, Set.ncard_coe_finset]; exact hBdeg u hm
            dsimp only [L] at h1_le
            have := hI₂_diff; have := hs1; have := hpos_ILr
            have := h1_le; have := h0_le; omega)
    refine ⟨((exists_extend_tree_copy_of_hall hBip Set.Subset.rfl φ).mpr ?_).choose⟩
    rintro ⟨L', hL'sub, _, hlt⟩
    let U : Set (Fin n) :=
      {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
    by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
    · obtain ⟨ℓ₀, hℓ₀L', hℓ₀c⟩ := h_c
      let M : Finset (Fin n) := H.neighborFinset v₀
      have hφ_c : φ ⟨c, hc_not_L⟩ = v₀ := (hφ_S₀ ⟨c, Or.inl rfl⟩).trans hf₀_c
      have hM_sub_U : (M : Set (Fin n)) ⊆ U := fun z hz ↦
        ⟨⟨c, hc_not_L⟩, ⟨ℓ₀, hℓ₀L', hℓ₀c⟩, hφ_c ▸ (H.mem_neighborFinset v₀ z).mp hz⟩
      have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' ((I₂ \ L) \ {p₂}) := by
        rintro x ⟨_, hxM⟩
        have hxM' : φ x ∈ H.neighborFinset v₀ := hxM
        rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
        · by_cases hxc : x.1 = c
          · exact False.elim (H.notMem_neighborFinset_self v₀
              (((congrArg φ (Subtype.ext hxc)).trans hφ_c) ▸ hxM'))
          · have hfY : φ x ∈ Hᶜ.neighborFinset v₀ \ Z := by
              by_cases hxS₀ : x.1 ∈ S₀
              · simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS₀
                rcases hxS₀ with h1 | h2 | h3
                · exact False.elim (hxc h1)
                · exact False.elim (Set.disjoint_left.mp hBip.disjoint hx₁ (h2 ▸ hr_I₂))
                · have hfx : φ x = w' := (congrArg φ (Subtype.ext h3)).trans
                    ((hφ_S₀ ⟨u₁', Or.inr (Or.inr rfl)⟩).trans hf₀_u)
                  exact hfx ▸ hU₀_sub_Y₀ hw'U
              · have hm := hφ_t x hxS₀; simp only [target] at hm
                split_ifs at hm with hxSub; exacts [hU₀_sub_Y₀ hm, hBsub hm]
            exact False.elim (((Hᶜ.mem_neighborFinset v₀ _).mp
              (Finset.mem_sdiff.mp hfY).1).2 ((H.mem_neighborFinset v₀ _).mp hxM'))
        · refine ⟨⟨hx₂, x.2⟩, fun hxp₂ ↦ ?_⟩
          have hp₂_not_S₀ : p₂ ∉ S₀ := by
            simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff]
            rintro (rfl | rfl | rfl)
            exacts [hp₂_ne_c rfl, hp₂_ne_r rfl, hp₂_ne_u₁' rfl]
          have hm := hφ_t ⟨p₂, hp₂_I₂L.2⟩ hp₂_not_S₀
          simp only [target, hp₂_in_Sub, ↓reduceIte, Finset.mem_coe] at hm
          have hφx : φ x = φ ⟨p₂, hp₂_I₂L.2⟩ := congrArg φ (Subtype.ext hxp₂)
          exact ((Hᶜ.mem_neighborFinset v₀ _).mp
            (Finset.mem_sdiff.mp (hU₀_sub_Y₀ hm)).1).2
            ((H.mem_neighborFinset v₀ _).mp (hφx ▸ hxM'))
      have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ L).ncard - 1 := by
        have hs := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hp₂_I₂L) (Set.toFinite (I₂ \ L))
        rw [Set.ncard_singleton] at hs
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        have himg : Subtype.val '' (φ ⁻¹' (U ∩ M)) ⊆ (I₂ \ L) \ {p₂} := by
          rintro y ⟨x, hx, rfl⟩; exact hpre_M hx
        change ((I₂ \ L) \ {p₂}).ncard + 1 = (I₂ \ treeLeavesInPart₂ T I₂).ncard at hs
        exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans
          (by change _ ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard - 1; omega)
      have hL'_le : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
      have hM_card : M.card = t₂ - 1 := (H.card_neighborFinset_eq_degree v₀).trans hv₀_eq
      have ht₂_pos : 1 ≤ t₂ := by omega
      have hp₂_pos : 1 ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨p₂, hp₂_I₂L⟩
      change L'.ncard ≤ (treeLeavesInPart₂ T I₂).ncard at hL'_le
      change (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ treeLeavesInPart₂ T I₂).ncard - 1 at hpre_M_card
      have := hL_I₂_sum; have := hpre_M_card; have := hL'_le; have := hM_card
      exact not_lt.mpr (hall_bound_of_subset_U φ φ.injective hM_sub_U (by omega)) hlt
    · change L' ⊆ treeLeavesInPart₂ T I₂ at hL'sub
      exact center_hall_noncenter_obstruction_ZCompl hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center
        (by omega) H hZdeg φ hL'sub h_c (fun p hp₁ hpc _ ↦ by
          have hfY : φ p ∈ Hᶜ.neighborFinset v₀ \ Z := by
            by_cases hpS₀ : p.1 ∈ S₀
            · simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hpS₀
              rcases hpS₀ with h1 | h2 | h3
              · exact False.elim (hpc h1)
              · exact False.elim (Set.disjoint_left.mp hBip.disjoint hp₁ (h2 ▸ hr_I₂))
              · have hfp : φ p = w' := (congrArg φ (Subtype.ext h3)).trans
                  ((hφ_S₀ ⟨u₁', Or.inr (Or.inr rfl)⟩).trans hf₀_u)
                exact hfp ▸ hU₀_sub_Y₀ hw'U
            · have hm := hφ_t p hpS₀; simp only [target] at hm
              split_ifs at hm with hpSub; exacts [hU₀_sub_Y₀ hm, hBsub hm]
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hfY).2) hlt

end Main

end Papers.arxiv_2606_11410
