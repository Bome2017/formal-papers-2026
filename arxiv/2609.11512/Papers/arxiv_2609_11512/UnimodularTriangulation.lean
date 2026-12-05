module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.FlagTriangulation

/-!
# Lattice Unimodularity of the Regular Flag Triangulation of $P_n^{\mathrm{even}}$

This module proves that `evenSortRegularTriangulation n` is unimodular with respect to the
homogenized vertex lattice `evenParityHomogenizedLattice n` and proves the full regular unimodular
flag triangulation result for `evenParityPolytope n`, under standard Lean axioms:

1. **Facet basis unimodularity (`zspan_facet_eq_evenParityHomogenizedLattice`)**:
   For every facet $s$ of `evenSortRegularTriangulation n`, the $\mathbb{Z}$-span of its
   homogenized vertices $\{(\chi_A, 1) : \chi_A \in s\}$ equals the full homogenized vertex
   lattice `evenParityHomogenizedLattice n`.
2. **Face saturation (`saturated_of_mem_evenSortRegularTriangulation`,
   `intCast_of_mem_evenParityHomogenizedLattice_of_mem_span_real`)**:
   Every face of `evenSortRegularTriangulation n` is saturated in `evenParityHomogenizedLattice n`,
   and every real combination of face vertices lying in `evenParityHomogenizedLattice n` has
   integer coefficients.
3. **Full polyhedral consequence (`parityPolytope_has_regular_unimodular_flag_triangulation`)**:
   Combines space coverage, vertex equality, regular lower-face structure, flagness, facet lattice
   generation, face saturation, and squarefree quadratic initial ideal generation for
   $\mathrm{in}_\prec(I_{C_n})$.

## Main declarations

* `Papers.arxiv_2609_11512.zspan_facet_eq_evenParityHomogenizedLattice`.
* `Papers.arxiv_2609_11512.saturated_of_mem_evenSortRegularTriangulation`,
  `Papers.arxiv_2609_11512.intCast_of_mem_evenParityHomogenizedLattice_of_mem_span_real`.
* `Papers.arxiv_2609_11512.parityPolytope_has_regular_unimodular_flag_triangulation`.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`cor:triangulation`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11512

open MvPolynomial

/-- Every facet of `evenSortRegularTriangulation n` generates the full homogenized vertex lattice
`evenParityHomogenizedLattice n` over $\mathbb{Z}$ (forming a $\mathbb{Z}$-basis). -/
theorem zspan_facet_eq_evenParityHomogenizedLattice (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs : s ∈ (evenSortRegularTriangulation n).facets) :
    Submodule.span ℤ
        (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s }) =
      evenParityHomogenizedLattice n := by
  classical
  let F : Set (EvenSubset n) := { A : EvenSubset n | evenParityVertex n A ∈ s }
  let L_F : Submodule ℤ ((Fin n → ℤ) × ℤ) := Submodule.span ℤ (homEvenParityVertex n '' F)
  have hs_face : s ∈ (evenSortRegularTriangulation n).faces := hs.1
  have hreg : IsRegularLowerFace n s := isRegular_evenSortRegularTriangulation n hs_face
  obtain ⟨_, ψ, c, hle, heq⟩ := (isRegularLowerFace_iff s).mp hreg
  let H' : EvenSubset n → ℝ := fun B ↦ (subsetWeightH n B : ℝ) - (ψ (evenParityVertex n B) + c)
  have hH'_nonneg : ∀ B : EvenSubset n, 0 ≤ H' B := fun B ↦ sub_nonneg.mpr (hle B)
  have hH'_zero_iff : ∀ B : EvenSubset n, B ∈ F ↔ H' B = 0 := fun B ↦ by
    change evenParityVertex n B ∈ s ↔ (subsetWeightH n B : ℝ) - (ψ (evenParityVertex n B) + c) = 0
    rw [heq B, sub_eq_zero, eq_comm]
  have hF_sorted : IsPairwiseEvenSortedSubset F :=
    pairwiseEvenSorted_of_mem_evenSortRegularTriangulation n hs_face
  have hF_max : ∀ B : EvenSubset n, B ∉ F → ∃ A ∈ F, ¬ IsEvenSorted A B := by
    intro B hBF
    by_contra hall
    push Not at hall
    let Ffin : Finset (EvenSubset n) :=
      Finset.univ.filter fun A : EvenSubset n ↦ evenParityVertex n A ∈ s
    have hFfin_mem : ∀ A : EvenSubset n, A ∈ Ffin ↔ A ∈ F := fun A ↦ by
      simp [Ffin, F]
    let F' : Finset (EvenSubset n) := insert B Ffin
    have hF'_sorted : IsPairwiseEvenSortedSubset (F' : Set (EvenSubset n)) := by
      rw [isPairwiseEvenSortedSubset_iff]
      intro X hX Y hY
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX) with rfl | hXF
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with rfl | hYF
        · exact isEvenSorted_self _
        · exact isEvenSorted_symm (hall Y ((hFfin_mem Y).mp hYF))
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with rfl | hYF
        · exact hall X ((hFfin_mem X).mp hXF)
        · exact (isPairwiseEvenSortedSubset_iff _).mp hF_sorted
            X ((hFfin_mem X).mp hXF) Y ((hFfin_mem Y).mp hYF)
    have hs'_face : F'.image (evenParityVertex n) ∈ (evenSortRegularTriangulation n).faces :=
      mem_faces_of_pairwiseEvenSorted (Finset.insert_nonempty B Ffin) hF'_sorted
    have hs_sub_s' : s ⊆ F'.image (evenParityVertex n) := by
      intro y hy
      have hyV := hreg.subset hy
      rw [evenParityVertexSet_def] at hyV
      obtain ⟨A, rfl⟩ := hyV
      exact Finset.mem_image.mpr
        ⟨A, Finset.mem_insert_of_mem ((hFfin_mem A).mpr hy), rfl⟩
    have hs_eq_s' : s = F'.image (evenParityVertex n) := hs.2 hs'_face hs_sub_s'
    have hyB : evenParityVertex n B ∈ s := by
      rw [hs_eq_s']
      exact Finset.mem_image.mpr ⟨B, Finset.mem_insert_self B Ffin, rfl⟩
    exact hBF hyB
  let rank : EvenSubset n → ℕ := fun B ↦
    (Finset.univ.filter fun X : EvenSubset n ↦ H' X < H' B).card
  have hmem_L_F : ∀ (k : ℕ) (B : EvenSubset n), rank B = k →
      homEvenParityVertex n B ∈ L_F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro B hrk
      by_cases hBF : B ∈ F
      · exact Submodule.subset_span ⟨B, hBF, rfl⟩
      · obtain ⟨A, hAF, hAB⟩ := hF_max B hBF
        let A' := (evenSortPair A B).1
        let B' := (evenSortPair A B).2
        have hchar : homEvenParityVertex n A' + homEvenParityVertex n B' =
            homEvenParityVertex n A + homEvenParityVertex n B := by
          refine Prod.ext (funext fun i ↦ ?_) (by simp)
          have hi := DFunLike.congr_fun (charVec_evenSortPair_add A B) i
          simp only [Finsupp.add_apply, charVec_apply] at hi
          simp only [Prod.fst_add, Pi.add_apply, homEvenParityVertex_apply]
          split_ifs at hi ⊢ <;> omega
        have hB_eq : homEvenParityVertex n B =
            homEvenParityVertex n A' + homEvenParityVertex n B' - homEvenParityVertex n A := by
          rw [hchar]; abel
        have hlin : (ψ (evenParityVertex n A') + c) + (ψ (evenParityVertex n B') + c) =
            (ψ (evenParityVertex n A) + c) + (ψ (evenParityVertex n B) + c) := by
          have hvec : evenParityVertex n A' + evenParityVertex n B' =
              evenParityVertex n A + evenParityVertex n B := by
            ext i
            have hi := DFunLike.congr_fun (charVec_evenSortPair_add A B) i
            simp only [Finsupp.add_apply, charVec_apply] at hi
            simp only [Pi.add_apply, evenParityVertex_apply]
            split_ifs at hi ⊢ <;> first | omega | norm_num at hi ⊢
          rw [← add_assoc, ← add_assoc]
          have h1 : ψ (evenParityVertex n A') + ψ (evenParityVertex n B') =
              ψ (evenParityVertex n A) + ψ (evenParityVertex n B) := by
            rw [← map_add, hvec, map_add]
          linarith
        have hwt_lt : (subsetWeightH n A' : ℝ) + (subsetWeightH n B' : ℝ) <
            (subsetWeightH n A : ℝ) + (subsetWeightH n B : ℝ) := by
          exact_mod_cast evenSort_unique_minimizer_H hAB
        have hHA : H' A = 0 := (hH'_zero_iff A).mp hAF
        have hH'_lt : H' A' + H' B' < H' B := by
          dsimp only [H'] at hHA ⊢
          linarith
        have hA'_lt : H' A' < H' B := by linarith [hH'_nonneg B']
        have hB'_lt : H' B' < H' B := by linarith [hH'_nonneg A']
        have hrank_lt : ∀ X : EvenSubset n, H' X < H' B → rank X < k := by
          intro X hXB
          rw [← hrk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro Y hY
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
            exact hY.trans hXB
          · intro heq
            have hmem : X ∈ Finset.univ.filter fun Y : EvenSubset n ↦ H' Y < H' B :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXB⟩
            rw [← heq] at hmem
            exact (lt_irrefl _) (Finset.mem_filter.mp hmem).2
        have hmA' : homEvenParityVertex n A' ∈ L_F := ih (rank A') (hrank_lt A' hA'_lt) A' rfl
        have hmB' : homEvenParityVertex n B' ∈ L_F := ih (rank B') (hrank_lt B' hB'_lt) B' rfl
        have hmA : homEvenParityVertex n A ∈ L_F := Submodule.subset_span ⟨A, hAF, rfl⟩
        rw [hB_eq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ hmA' hmB') hmA
  apply le_antisymm
  · rw [evenParityHomogenizedLattice_def]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  · rw [evenParityHomogenizedLattice_def, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    exact hmem_L_F (rank B) B rfl

private theorem exists_facet_superset {n : ℕ} {s : Finset (Fin n → ℝ)}
    (hs : s ∈ (evenSortRegularTriangulation n).faces) :
    ∃ t ∈ (evenSortRegularTriangulation n).facets, s ⊆ t := by
  classical
  let V : Finset (Fin n → ℝ) := Finset.univ.image (evenParityVertex n)
  let C : Finset (Finset (Fin n → ℝ)) :=
    V.powerset.filter fun t ↦ t ∈ (evenSortRegularTriangulation n).faces ∧ s ⊆ t
  have hs_V : s ∈ V.powerset := by
    rw [Finset.mem_powerset]
    intro y hy
    have hyV := (isRegular_evenSortRegularTriangulation n hs).subset hy
    rw [evenParityVertexSet_def] at hyV
    obtain ⟨A, rfl⟩ := hyV
    exact Finset.mem_image.mpr ⟨A, Finset.mem_univ A, rfl⟩
  have hC_ne : C.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs_V, hs, Finset.Subset.rfl⟩⟩
  obtain ⟨t, htC, ht_max⟩ := Finset.exists_max_image C Finset.card hC_ne
  have ht_prop := Finset.mem_filter.mp htC
  refine ⟨t, ⟨ht_prop.2.1, fun u hu htu ↦ ?_⟩, ht_prop.2.2⟩
  have hu_V : u ∈ V.powerset := by
    rw [Finset.mem_powerset]
    intro y hy
    have hyV := (isRegular_evenSortRegularTriangulation n hu).subset hy
    rw [evenParityVertexSet_def] at hyV
    obtain ⟨A, rfl⟩ := hyV
    exact Finset.mem_image.mpr ⟨A, Finset.mem_univ A, rfl⟩
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu_V, hu, ht_prop.2.2.trans htu⟩
  have hle : u.card ≤ t.card := ht_max u huC
  exact Finset.eq_of_subset_of_card_le htu hle

private theorem exists_fun_of_mem_span_homEvenParityVertex {n : ℕ} {S : Set (EvenSubset n)}
    {w : (Fin n → ℤ) × ℤ}
    (hw : w ∈ Submodule.span ℤ (homEvenParityVertex n '' S)) :
    ∃ z : EvenSubset n → ℤ,
      (∀ A : EvenSubset n, A ∉ S → z A = 0) ∧
      ∑ A : EvenSubset n, z A • homEvenParityVertex n A = w := by
  classical
  rw [Submodule.mem_span_image_iff_exists_fun] at hw
  obtain ⟨t, htS, c, hc_sum⟩ := hw
  refine ⟨fun A ↦ if h : A ∈ t then c ⟨A, h⟩ else 0, fun A hAS ↦ ?_, ?_⟩
  · exact dite_eq_right fun hAt ↦ hAS (htS hAt)
  · rw [← hc_sum]
    have hsub : ∑ A : EvenSubset n,
        (if h : A ∈ t then c ⟨A, h⟩ else 0) • homEvenParityVertex n A =
        ∑ A ∈ t, (if h : A ∈ t then c ⟨A, h⟩ else 0) • homEvenParityVertex n A :=
      (Finset.sum_subset (Finset.subset_univ t) fun A _ hAt ↦ by
        rw [dite_eq_right hAt, zero_smul]).symm
    refine hsub.trans (Finset.sum_bij (fun A hA ↦ ⟨A, hA⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun A _ ↦ ⟨A.1, A.2, rfl⟩)
      (fun A hA ↦ by rw [dite_eq_left hA]))

/-- Every face of `evenSortRegularTriangulation n` is **saturated** in
`evenParityHomogenizedLattice n`: if an element of `evenParityHomogenizedLattice n` has a nonzero
integer multiple in the $\mathbb{Z}$-span of the face vertices, it already lies in that
$\mathbb{Z}$-span. -/
theorem saturated_of_mem_evenSortRegularTriangulation (n : ℕ) {s : Finset (Fin n → ℝ)}
    (hs : s ∈ (evenSortRegularTriangulation n).faces) {v : (Fin n → ℤ) × ℤ}
    (hv : v ∈ evenParityHomogenizedLattice n) {k : ℤ} (hk : k ≠ 0)
    (hkv : k • v ∈ Submodule.span ℤ
      (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s })) :
    v ∈ Submodule.span ℤ
      (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s }) := by
  classical
  let F : Set (EvenSubset n) := { A : EvenSubset n | evenParityVertex n A ∈ s }
  obtain ⟨t, ht_facet, hst⟩ := exists_facet_superset hs
  let G : Set (EvenSubset n) := { A : EvenSubset n | evenParityVertex n A ∈ t }
  have hFG : F ⊆ G := fun A hA ↦ hst hA
  have hG_sorted : IsPairwiseEvenSortedSubset G :=
    pairwiseEvenSorted_of_mem_evenSortRegularTriangulation n ht_facet.1
  have hG_span : Submodule.span ℤ (homEvenParityVertex n '' G) = evenParityHomogenizedLattice n :=
    zspan_facet_eq_evenParityHomogenizedLattice n ht_facet
  have hv_G : v ∈ Submodule.span ℤ (homEvenParityVertex n '' G) := hG_span.symm ▸ hv
  obtain ⟨z, hz_supp, hz_sum⟩ := exists_fun_of_mem_span_homEvenParityVertex hv_G
  obtain ⟨c, hc_supp, hc_sum⟩ := exists_fun_of_mem_span_homEvenParityVertex hkv
  let d : G → ℚ := fun A ↦ (k : ℚ) * (z A.1 : ℚ) - (c A.1 : ℚ)
  have hd_vec : ∀ i : Fin n, ∑ A : G, d A * (charVec A.1.1 i : ℚ) = 0 := by
    intro i
    have hkv_i := congrFun (congrArg Prod.fst hc_sum) i
    have hz_i := congrFun (congrArg Prod.fst hz_sum) i
    have h1 : k * v.1 i = (k • v).1 i := rfl
    rw [← hz_i, ← hkv_i] at h1
    simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, homEvenParityVertex_apply] at h1
    have hk_cast : (∑ A : EvenSubset n,
          (k : ℚ) * (z A : ℚ) * (if i ∈ A.1 then (1 : ℚ) else 0)) =
        ∑ A : EvenSubset n, (c A : ℚ) * (if i ∈ A.1 then (1 : ℚ) else 0) := by
      have h1q : (∑ A : EvenSubset n, (k : ℚ) * ((z A : ℚ) * (if i ∈ A.1 then 1 else 0))) =
          ∑ A : EvenSubset n, (c A : ℚ) * (if i ∈ A.1 then 1 else 0) := by
        exact_mod_cast h1
      simpa only [mul_assoc] using h1q
    have hsum_G : (∑ A : G, d A * (charVec A.1.1 i : ℚ)) =
        ∑ A : EvenSubset n, ((k : ℚ) * (z A : ℚ) - (c A : ℚ)) *
          (if i ∈ A.1 then (1 : ℚ) else 0) := by
      have hbij : (∑ A : G, d A * (charVec A.1.1 i : ℚ)) =
          ∑ A ∈ Finset.univ.filter (fun A : EvenSubset n ↦ A ∈ G),
            ((k : ℚ) * (z A : ℚ) - (c A : ℚ)) * (if i ∈ A.1 then (1 : ℚ) else 0) :=
        Finset.sum_bij (fun A _ ↦ A.1)
          (fun A _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ A.1, A.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun A hA ↦ ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun A _ ↦ by simp [d, charVec_apply])
      refine hbij.trans (Finset.sum_subset (Finset.filter_subset _ _) fun A _ hAG ↦ ?_)
      have hnotG : A ∉ G := fun h ↦ hAG (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
      have hz0 := hz_supp A hnotG
      have hc0 := hc_supp A fun hF ↦ hnotG (hFG hF)
      simp [hz0, hc0]
    rw [hsum_G]
    have hsub2 := sub_eq_zero.mpr hk_cast
    simp only [← Finset.sum_sub_distrib, ← sub_mul] at hsub2
    exact hsub2
  have hd_sum : ∑ A : G, d A = 0 := by
    have hkv_2 := congrArg Prod.snd hc_sum
    have hz_2 := congrArg Prod.snd hz_sum
    have h1 : k * v.2 = (k • v).2 := rfl
    rw [← hz_2, ← hkv_2] at h1
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Finset.mul_sum,
      homEvenParityVertex_apply, mul_one] at h1
    have h1q : ∑ A : EvenSubset n, (k : ℚ) * (z A : ℚ) = ∑ A : EvenSubset n, (c A : ℚ) := by
      exact_mod_cast h1
    have hsub : (∑ A : EvenSubset n, ((k : ℚ) * (z A : ℚ) - (c A : ℚ))) = 0 := by
      have := sub_eq_zero.mpr h1q
      rwa [← Finset.sum_sub_distrib] at this
    have hsum_G : (∑ A : G, d A) =
        ∑ A : EvenSubset n, ((k : ℚ) * (z A : ℚ) - (c A : ℚ)) := by
      have hbij : (∑ A : G, d A) =
          ∑ A ∈ Finset.univ.filter (fun A : EvenSubset n ↦ A ∈ G),
            ((k : ℚ) * (z A : ℚ) - (c A : ℚ)) :=
        Finset.sum_bij (fun A _ ↦ A.1)
          (fun A _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ A.1, A.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun A hA ↦ ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      refine hbij.trans (Finset.sum_subset (Finset.filter_subset _ _) fun A _ hAG ↦ ?_)
      have hnotG : A ∉ G := fun h ↦ hAG (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
      have hz0 := hz_supp A hnotG
      have hc0 := hc_supp A fun hF ↦ hnotG (hFG hF)
      simp [hz0, hc0]
    rw [hsum_G]
    exact hsub
  have hd0 : d = 0 :=
    linearIndependent_evenCharVec_rat_of_pairwiseEvenSorted hG_sorted hd_vec hd_sum
  have hz_supp_F : ∀ A : EvenSubset n, A ∉ F → z A = 0 := by
    intro A hAF
    by_cases hAG : A ∈ G
    · have h0 : d ⟨A, hAG⟩ = 0 := congrFun hd0 ⟨A, hAG⟩
      have hc0 : c A = 0 := hc_supp A hAF
      have hkz : (k : ℚ) * (z A : ℚ) = 0 := by
        dsimp only [d] at h0
        rw [hc0, Int.cast_zero, sub_zero] at h0
        exact h0
      have hk_q : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact Int.cast_injective (α := ℚ) ((mul_eq_zero.mp hkz).resolve_left hk_q)
    · exact hz_supp A hAG
  rw [← hz_sum]
  refine Submodule.sum_mem _ fun A _ ↦ ?_
  by_cases hAF : A ∈ F
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hAF, rfl⟩)
  · simp [hz_supp_F A hAF]

/-- Any real linear combination of homogenized face vertices $\{(\chi_A, 1) : A \in F\}$ of a face
of `evenSortRegularTriangulation n` that lies in `evenParityHomogenizedLattice n` has integer
coefficients. -/
theorem intCast_of_mem_evenParityHomogenizedLattice_of_mem_span_real (n : ℕ)
    {s : Finset (Fin n → ℝ)} (hs : s ∈ (evenSortRegularTriangulation n).faces)
    {v : (Fin n → ℤ) × ℤ} (hv : v ∈ evenParityHomogenizedLattice n)
    {w : { A : EvenSubset n | evenParityVertex n A ∈ s } → ℝ}
    (hw_vec : ∑ A : { A : EvenSubset n | evenParityVertex n A ∈ s },
      w A • evenParityVertex n A.1 = fun i ↦ (v.1 i : ℝ))
    (hw_sum : ∑ A : { A : EvenSubset n | evenParityVertex n A ∈ s }, w A = (v.2 : ℝ)) :
    ∃ z : { A : EvenSubset n | evenParityVertex n A ∈ s } → ℤ,
      (∀ A : { A : EvenSubset n | evenParityVertex n A ∈ s }, w A = (z A : ℝ)) ∧
      v = ∑ A : { A : EvenSubset n | evenParityVertex n A ∈ s },
        z A • homEvenParityVertex n A.1 := by
  classical
  let F : Set (EvenSubset n) := { A : EvenSubset n | evenParityVertex n A ∈ s }
  have hF_sorted : IsPairwiseEvenSortedSubset F :=
    pairwiseEvenSorted_of_mem_evenSortRegularTriangulation n hs
  have hw_vec_rat : ∑ A : F, w A • evenParityVertex n A.1 = fun i ↦ (((v.1 i : ℚ)) : ℝ) := by
    simpa only [Rat.cast_intCast] using hw_vec
  have hw_sum_rat : ∑ A : F, w A = (((v.2 : ℚ)) : ℝ) := by
    simpa only [Rat.cast_intCast] using hw_sum
  obtain ⟨q, hw_q, hq_vec, hq_sum⟩ :=
    eq_ratCast_of_mem_span_evenParityVertex hF_sorted hw_vec_rat hw_sum_rat
  let D : ℤ := ∏ A : F, ((q A).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun A _ ↦ Int.natCast_pos.mpr (q A).den_pos
  let m : F → ℤ := fun A ↦ (q A).num * (D / ((q A).den : ℤ))
  have hm_cast : ∀ A : F, (m A : ℚ) = (D : ℚ) * q A := by
    intro A
    have hden_dvd : ((q A).den : ℤ) ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ A)
    have hd_ne : ((q A).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q A).den_ne_zero
    obtain ⟨r, hr⟩ := hden_dvd
    have hdiv_int : D / ((q A).den : ℤ) = r := by
      rw [hr]
      exact Int.mul_ediv_cancel_left r (Int.natCast_ne_zero.mpr (q A).den_ne_zero)
    have hdiv : ((D / ((q A).den : ℤ) : ℤ) : ℚ) = (D : ℚ) / ((q A).den : ℚ) := by
      rw [hdiv_int]
      have hr_q : (D : ℚ) = ((q A).den : ℚ) * (r : ℚ) := by exact_mod_cast hr
      rw [hr_q]
      field_simp [hd_ne]
    dsimp only [m]
    push_cast
    rw [hdiv]
    calc ((q A).num : ℚ) * ((D : ℚ) / ((q A).den : ℚ))
        = (D : ℚ) * (((q A).num : ℚ) / ((q A).den : ℚ)) := by ring
      _ = (D : ℚ) * q A := by rw [Rat.num_div_den]
  have hDv_eq : D • v = ∑ A : F, m A • homEvenParityVertex n A.1 := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · apply Int.cast_injective (α := ℚ)
      have h1 : ((D • v).1 i : ℚ) = (D : ℚ) * (v.1 i : ℚ) := by
        change ((D * v.1 i : ℤ) : ℚ) = _
        push_cast; rfl
      rw [h1, ← hq_vec i, Finset.mul_sum]
      simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        homEvenParityVertex_apply, charVec_apply, Int.cast_sum, Int.cast_mul, apply_ite,
        Int.cast_one, Int.cast_zero, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hm_cast A, mul_assoc]
      split_ifs <;> ring
    · apply Int.cast_injective (α := ℚ)
      have h1 : ((D • v).2 : ℚ) = (D : ℚ) * (v.2 : ℚ) := by
        change ((D * v.2 : ℤ) : ℚ) = _
        push_cast; rfl
      rw [h1, ← hq_sum, Finset.mul_sum]
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, homEvenParityVertex_apply, mul_one,
        Int.cast_sum]
      exact Finset.sum_congr rfl fun A _ ↦ (hm_cast A).symm
  have hDv_mem : D • v ∈ Submodule.span ℤ (homEvenParityVertex n '' F) := by
    rw [hDv_eq]
    exact Submodule.sum_mem _ fun A _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨A.1, A.2, rfl⟩)
  have hv_mem := saturated_of_mem_evenSortRegularTriangulation n hs hv hD_pos.ne' hDv_mem
  obtain ⟨g, hg_supp, hg_sum⟩ := exists_fun_of_mem_span_homEvenParityVertex hv_mem
  let z : F → ℤ := fun A ↦ g A.1
  have hv_eq : v = ∑ A : F, z A • homEvenParityVertex n A.1 := by
    rw [← hg_sum]
    have hsub : ∑ A : EvenSubset n, g A • homEvenParityVertex n A =
        ∑ A ∈ Finset.univ.filter (fun A : EvenSubset n ↦ A ∈ F),
          g A • homEvenParityVertex n A :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun A _ hAF ↦ by
        have hnotF : A ∉ F := fun h ↦ hAF (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
        simp [hg_supp A hnotF]).symm
    rw [hsub]
    refine Finset.sum_bij (fun A hA ↦ ⟨A, (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun A _ ↦ ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ A.1, A.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hqz : (fun A : F ↦ q A - (z A : ℚ)) = 0 := by
    refine linearIndependent_evenCharVec_rat_of_pairwiseEvenSorted hF_sorted ?_ ?_
    · intro i
      have hv_i : (v.1 i : ℚ) = ∑ A : F, (z A : ℚ) * (charVec A.1.1 i : ℚ) := by
        have hi := congrFun (congrArg Prod.fst hv_eq) i
        simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          homEvenParityVertex_apply] at hi
        have := congrArg (Int.cast : ℤ → ℚ) hi
        simpa [charVec_apply, Int.cast_sum, Int.cast_mul, apply_ite, Int.cast_one, Int.cast_zero,
          Nat.cast_one, Nat.cast_zero] using this
      simp_rw [sub_mul, Finset.sum_sub_distrib, hq_vec i, ← hv_i, sub_self]
    · have hv_2 : (v.2 : ℚ) = ∑ A : F, (z A : ℚ) := by
        have h2 := congrArg Prod.snd hv_eq
        simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, homEvenParityVertex_apply,
          mul_one] at h2
        have := congrArg (Int.cast : ℤ → ℚ) h2
        simpa [Int.cast_sum] using this
      simp_rw [Finset.sum_sub_distrib, hq_sum, ← hv_2, sub_self]
  refine ⟨z, fun A ↦ ?_, hv_eq⟩
  have hqA : q A = (z A : ℚ) := sub_eq_zero.mp (congrFun hqz A)
  rw [hw_q A, hqA, Rat.cast_intCast]

/-- For every $n \ge 1$ (including all $n \ge 3$), the parity polytope `evenParityPolytope n`
admits a regular unimodular flag triangulation with respect to the homogenized vertex lattice
`evenParityHomogenizedLattice n`, arising from the squarefree quadratic initial ideal
$\mathrm{in}_\prec(I_{C_n})$. -/
theorem parityPolytope_has_regular_unimodular_flag_triangulation (K : Type*) [Field K]
    {n : ℕ} (hn : 1 ≤ n) :
    (evenSortRegularTriangulation n).space = evenParityPolytope n ∧
    (evenSortRegularTriangulation n).vertices = evenParityVertexSet n ∧
    (∀ s ∈ (evenSortRegularTriangulation n).faces,
      IsRegularLowerFace n s ∧
      IsPairwiseEvenSortedSubset { A : EvenSubset n | evenParityVertex n A ∈ s }) ∧
    (∀ s : Finset (Fin n → ℝ), s.Nonempty →
      (s : Set (Fin n → ℝ)) ⊆ (evenSortRegularTriangulation n).vertices →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        ({x, y} : Finset (Fin n → ℝ)) ∈ (evenSortRegularTriangulation n).faces) →
      s ∈ (evenSortRegularTriangulation n).faces) ∧
    (∀ s ∈ (evenSortRegularTriangulation n).facets,
      Submodule.span ℤ
          (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s }) =
        evenParityHomogenizedLattice n) ∧
    (∀ s ∈ (evenSortRegularTriangulation n).faces, ∀ v ∈ evenParityHomogenizedLattice n,
      ∀ k : ℤ, k ≠ 0 →
      k • v ∈ Submodule.span ℤ
        (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s }) →
      v ∈ Submodule.span ℤ
        (homEvenParityVertex n '' { A : EvenSubset n | evenParityVertex n A ∈ s })) ∧
    (∀ m₀ : MonomialOrder (EvenSubset n),
      ∃ G : Finset (MvPolynomial (EvenSubset n) K),
        Ideal.span (G : Set (MvPolynomial (EvenSubset n) K)) = cycleLeadingIdeal K n m₀ ∧
        ∀ m ∈ G, ∃ u : EvenSubset n →₀ ℕ,
          m = monomial u 1 ∧ IsSquarefreeMonomial u ∧ u.sum (fun _ c ↦ c) = 2) :=
  ⟨evenSortRegularTriangulation_space_eq n,
    vertices_evenSortRegularTriangulation n,
    fun _ hs ↦ ⟨isRegular_evenSortRegularTriangulation n hs,
      pairwiseEvenSorted_of_mem_evenSortRegularTriangulation n hs⟩,
    fun _ hs_ne hs_sub hpairs ↦ isFlag_evenSortRegularTriangulation n hs_ne hs_sub hpairs,
    fun _ hs ↦ zspan_facet_eq_evenParityHomogenizedLattice n hs,
    fun _ hs _ hv _ hk hkv ↦ saturated_of_mem_evenSortRegularTriangulation n hs hv hk hkv,
    fun m₀ ↦
      let ⟨G, _, hspan, hsq⟩ := exists_squarefree_quadratic_generators_leadingIdeal K hn m₀
      ⟨G, hspan, hsq⟩⟩

end Papers.arxiv_2609_11512
