module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.NormalFormCharacterization
public import Papers.arxiv_2602_18440.SignatureProperties

/-!
# Classification and Enumeration of Maximal Equidistant Spacings

This module completes Subsection 2.7 of Michael Puthawala, *Maximal Equidistant Spacings*
(`arXiv:2602.18440v1`) under standard Lean axioms: the equivalence between spacing isometry and
signature equality, surjectivity onto maximal valid signatures, quotient-level bijections between
isometry classes of maximal equidistant spacings and compatible signatures, the `(0, [2, 1, 1])`
cross-dimension overlap witness, low-dimensional enumerations in $\mathbb{R}^0$–$\mathbb{R}^3$,
partition-function counting formulas, and explicit `n = 0, 4, 5` discrepancy witnesses.

## Main declarations

* `EquidistantSpacing.IsMaximalNonCoinciding.exists_areSpacingIsometric_signature_eq_sortedSig`:
  non-inner swap normalizing any non-coinciding maximal spacing via `AreSpacingIsometric` so its
  `signature` equals its `sortedSignature`.
* `EquidistantSpacing.IsMaximal.areInnerSpacingIsometric_iff_signature_eq`,
  `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_sortedSignature_eq`,
  `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_signature_eq_of_le_three`: Theorem 2.7.6 /
  `\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}`.
* `Papers.arxiv_2602_18440.signature_surjOn_maximalSpacingsEq`,
  `Papers.arxiv_2602_18440.signature_surjOn_maximalSpacingsNeq`: Corollary
  `\label{cor:signatures-of-mps}` surjectivity.
* `MaxSpacingEqIsoClass.signature`, `MaxSpacingNeqInnerIsoClass.signature`,
  `MaxSpacingInnerIsoClass.signature`, `MaxSpacingIsoClass.sortedSignature`,
  `MaxSpacingNeqIsoClass.sortedSignature`: well-defined quotient maps.
* `Papers.arxiv_2602_18440.maxSpacingEqIsoClassEquiv`,
  `Papers.arxiv_2602_18440.maxSpacingNeqInnerIsoClassEquiv`,
  `Papers.arxiv_2602_18440.maxSpacingNeqIsoClassEquiv`,
  `Papers.arxiv_2602_18440.maxSpacingInnerIsoClassEquiv`,
  `Papers.arxiv_2602_18440.maxSpacingIsoClassEquiv`,
  `Papers.arxiv_2602_18440.sigmaMaxSpacingEqIsoClassEquiv`,
  `sigmaMaxSpacingNeqInnerIsoClassEquiv`: four-part bijection theorem and overlap witness
  `exists_coinciding_3_4_and_nonCoinciding_3_5_same_signature`.
* `Papers.arxiv_2602_18440.natCard_sigmaMaxSpacingEqIsoClass`,
  `Papers.arxiv_2602_18440.natCard_sigmaMaxSpacingNeqInnerIsoClass`,
  `Papers.arxiv_2602_18440.natCard_sigmaMaxSpacingNeqInnerIsoClass_of_le_three`,
  `Papers.arxiv_2602_18440.natCard_sigmaMaxSpacingInnerIsoClass_of_le_three`,
  `Papers.arxiv_2602_18440.natCard_sigmaMaxSpacingIsoClass_le_three`: exact partition counting
  and `n = 0, 4, 5` discrepancy witnesses.

## Source correspondence

* `\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}`:
  `EquidistantSpacing.IsMaximal.areInnerSpacingIsometric_iff_signature_eq`,
  `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_sortedSignature_eq`,
  `EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_signature_eq_of_le_three`,
  `EquidistantSpacing.CentersCoincide.areSpacingIsometric_iff_signature_eq`.
* `\label{cor:signatures-of-mps}`:
  `signature_surjOn_maximalSpacingsEq`, `signature_surjOn_maximalSpacingsNeq`,
  `sortedSignature_surjOn_maximalSpacingsNeq`.
* `\label{prop:sig-as-a-map-on-iso-classes-of-mps}`:
  `MaxSpacingEqIsoClass.signature`, `MaxSpacingNeqInnerIsoClass.signature`,
  `MaxSpacingInnerIsoClass.signature`, `MaxSpacingIsoClass.sortedSignature`,
  `MaxSpacingNeqIsoClass.sortedSignature`, `exists_same_maxSpacingNeqIsoClass_signature_ne`.
* `\label{thm:sig-is-a-bijection-on-maximal-equidistant-spacings}`:
  `maxSpacingEqIsoClassEquiv`, `maxSpacingNeqInnerIsoClassEquiv`, `maxSpacingNeqIsoClassEquiv`,
  `maxSpacingInnerIsoClassEquiv`, `maxSpacingIsoClassEquiv`, `sigmaMaxSpacingEqIsoClassEquiv`,
  `sigmaMaxSpacingNeqInnerIsoClassEquiv`, `sigmaMaxSpacingNeqIsoClassEquiv`.
* `\label{rmk:hat-s-neq-and-hat-s-eq-overlap}`:
  `exists_coinciding_3_4_and_nonCoinciding_3_5_same_signature`.
* `\label{examp:enumeration-of-equidistant-spacings-in-r-3}`,
  `\label{prop:counting-maximal-equidistant-spacings}`:
  `sigmaMaxSpacingEqIsoClassDimEquiv`, `sigmaMaxSpacingNeqInnerIsoClassDimEquiv`,
  `sigmaMaxSpacingInnerIsoClassDimEquiv`, `sigmaMaxSpacingNeqIsoClassDimEquiv`,
  `sigmaMaxSpacingIsoClassDimEquiv`,
  `natCard_sigmaMaxSpacingEqIsoClass`, `natCard_sigmaMaxSpacingNeqInnerIsoClass`,
  `natCard_sigmaMaxSpacingNeqInnerIsoClass_of_le_three`,
  `natCard_sigmaMaxSpacingInnerIsoClass_of_le_three`, `natCard_sigmaMaxSpacingIsoClass_le_three`,
  `natCard_maxSpacing_dim_zero_eq_and_ne`, `natCard_maxSpacing_dim_four`,
  `natCard_sigmaMaxSpacingNeqIsoClass_five_lt`.

## Formalization Notes

* In `\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}` and
  `\label{thm:sig-is-a-bijection-on-maximal-equidistant-spacings}` (`arXiv:2602.18440v1`),
  preserving the inner class gives an exact bijection for `AreInnerSpacingIsometric` onto
  `maxValidSignaturesNeq I n` in all dimensions, whereas under unrestricted `AreSpacingIsometric`
  two distinct non-coinciding signatures in `n ≥ 4` (e.g. `(1, [1, 2])` and `(1, [2, 1])`) collapse
  to the same isomorphism class (`exists_same_maxSpacingNeqIsoClass_signature_ne`), so the exact
  invariant is `sortedSignature`.
* In `\label{prop:counting-maximal-equidistant-spacings}` (`arXiv:2602.18440v1`), the geometric
  quotient counts match the partition formulas for `1 ≤ n` (coinciding) and `n ≤ 3` (all cases),
  whereas at `n = 0` `Nat.card (Σ I, MaxSpacingEqIsoClass I 0) = 1 ≠ 1 + p(0) = 2`, at `n = 4`
  `Nat.card (Σ I, MaxSpacingNeqInnerIsoClass I 4) = 7 ≠ 6` and
  `Nat.card (Σ I, MaxSpacingInnerIsoClass I 4) = 13 ≠ 12`, and at `n = 5` even the
  unrestricted quotient `Nat.card (Σ I, MaxSpacingNeqIsoClass I 5)` falls strictly below
  `∑_{i=1}^{4} p(i) = 11` because `p = [1, 1, 1, 1]` exceeds `n + 2 - t = 3`.
-/

public section

noncomputable section

open Finset Function Module
open scoped EuclideanSpace

namespace Papers.arxiv_2602_18440

local notation:max "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Inner-Swap Reduction and Main Classification Theorem -/

private lemma signature_eq_sortedSignature_of_inner_max {I n : ℕ}
    {W : EquidistantSpacing I n} (hW : W.IsMaximalNonCoinciding) {iw : Fin I}
    (hiw : W.IsInnerClass iw)
    (hmax : ∀ j : Fin I, 0 < Module.finrank ℝ (W.classDirection j) →
      Module.finrank ℝ (W.classDirection j) ≤ Module.finrank ℝ (W.classDirection iw)) :
    W.signature = W.sortedSignature := by
  refine (W.signature_eq_sortedSignature_iff_isFullySorted).mpr ?_
  rw [SpacingSignature.isFullySorted_iff, hW.signature_posDims_of_isInnerClass hiw]
  refine List.pairwise_cons.mpr ⟨fun d hd ↦ ?_, ?_⟩
  · rw [Multiset.mem_sort, Multiset.mem_map] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    exact hmax j (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2.2
  · have hdrop := W.signature.tail_sorted
    rw [hW.signature_posDims_of_isInnerClass hiw, List.drop_succ_cons, List.drop_zero] at hdrop
    exact hdrop

/-- Every non-coinciding maximal spacing `Z` is spacing-isometric (`AreSpacingIsometric`, using at
most one inner-outer swap) to a non-coinciding maximal spacing `Z'` whose `signature` equals
`Z.sortedSignature`. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.exists_areSpacingIsometric_signature_eq_sortedSig
    {I n : ℕ} {Z : EquidistantSpacing I n} (hZ : Z.IsMaximalNonCoinciding) :
    ∃ Z' : EquidistantSpacing I n,
      Z'.IsMaximalNonCoinciding ∧ AreSpacingIsometric Z Z' ∧ Z'.signature = Z.sortedSignature := by
  classical
  obtain ⟨i_in, hi_in, _⟩ := hZ.existsUnique_isInnerClass
  have hri_pos : 0 < Z.radius i_in :=
    lt_trans (by positivity) (hZ.sqrt_two_div_two_lt_radius_of_isInnerClass hi_in)
  have hi_fin : 0 < Module.finrank ℝ (Z.classDirection i_in) :=
    (Z.radius_pos_iff_finrank_classDirection_pos i_in).mp hri_pos
  let S : Finset (Fin I) := Finset.univ.filter fun j : Fin I ↦
    0 < Module.finrank ℝ (Z.classDirection j)
  have hS_ne : S.Nonempty := ⟨i_in, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_fin⟩⟩
  obtain ⟨j_max, hj_mem, hj_max⟩ :=
    Finset.exists_max_image S (fun j ↦ Module.finrank ℝ (Z.classDirection j)) hS_ne
  have hj_fin : 0 < Module.finrank ℝ (Z.classDirection j_max) := (Finset.mem_filter.mp hj_mem).2
  have hj_rad : 0 < Z.radius j_max :=
    (Z.radius_pos_iff_finrank_classDirection_pos j_max).mpr hj_fin
  by_cases hij : j_max = i_in
  · refine ⟨Z, hZ, AreSpacingIsometric.refl Z,
      signature_eq_sortedSignature_of_inner_max hZ hi_in fun k hk ↦ ?_⟩
    rw [← hij]
    exact hj_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  · let σ : Fin I ≃ Fin I := Equiv.swap i_in j_max
    let r' : Fin I → ℝ := fun i ↦ Z.radius (σ i)
    let c' : Fin I → Euc n := fun i ↦ Z.center (σ i)
    have hr' : ∀ i : Fin I, r' i ∈ Set.Icc 0 1 := fun i ↦ Z.radius_mem_Icc (σ i)
    have hc' : ∀ i j : Fin I, i ≠ j → ‖c' i - c' j‖ ^ 2 = 1 - r' i ^ 2 - r' j ^ 2 :=
      fun i j hne ↦ Z.norm_center_sub_center_sq (σ.injective.ne hne)
    have hdim' : ∀ i : Fin I, 0 < r' i ↔ 0 < Module.finrank ℝ (Z.classDirection i) := fun i ↦ by
      by_cases hii : i = i_in
      · dsimp only [r', σ]
        rw [hii, Equiv.swap_apply_left]
        exact ⟨fun _ ↦ hi_fin, fun _ ↦ hj_rad⟩
      · by_cases hij' : i = j_max
        · dsimp only [r', σ]
          rw [hij', Equiv.swap_apply_right]
          exact ⟨fun _ ↦ hj_fin, fun _ ↦ hri_pos⟩
        · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hii hij'
          dsimp only [r']
          rw [hσi]
          exact Z.radius_pos_iff_finrank_classDirection_pos i
    have hrng : Set.range c' = Set.range Z.center := σ.surjective.range_comp Z.center
    have hVc' : ∀ i : Fin I, Z.classDirection i ⟂ vectorSpan ℝ (Set.range c') := fun i ↦ by
      rw [hrng, ← Z.centersDirection_eq_vectorSpan]
      exact Z.classDirection_ortho_centersDirection i
    have hc'_iff : ∀ i j : Fin I, Z.center i = Z.center j ↔ c' i = c' j := fun i j ↦
      ⟨fun h ↦ by rw [hZ.center_injective h],
        fun h ↦ by rw [σ.injective (hZ.center_injective h)]⟩
    let δ : Fin I → ℝ := fun i ↦
      if i = i_in then Z.radius j_max / Z.radius i_in
      else if i = j_max then Z.radius i_in / Z.radius j_max else 1
    have hδ_pos : ∀ i : Fin I, 0 < δ i := fun i ↦ by
      dsimp only [δ]; split_ifs
      · exact div_pos hj_rad hri_pos
      · exact div_pos hri_pos hj_rad
      · exact zero_lt_one
    have hδ_rad : ∀ i : Fin I, δ i * Z.radius i = r' i := fun i ↦ by
      dsimp only [δ, r']
      by_cases hii : i = i_in
      · subst hii
        rw [ite_eq_left rfl, Equiv.swap_apply_left]
        exact div_mul_cancel₀ _ hri_pos.ne'
      · rw [ite_eq_right hii]
        by_cases hij' : i = j_max
        · subst hij'
          rw [ite_eq_left rfl, Equiv.swap_apply_right]
          exact div_mul_cancel₀ _ hj_rad.ne'
        · rw [ite_eq_right hij', one_mul, Equiv.swap_apply_of_ne_of_ne hii hij']
    have hZo : Pairwise (fun a b : Fin I ↦ Z.classDirection a ⟂ Z.classDirection b) :=
      fun _ _ hne ↦ Z.classDirection_ortho hne
    let Z' := constructSpacing Z.one_le r' hr' c' Z.classDirection hc' hdim' hZo hVc'
    have hiso : IsSquashStretchIsoBy Z Z' (mkSquashStretchMap Z c' δ) :=
      hZ.1.isSquashStretchIsoBy_constructSpacing r' hr' c' hc' hdim' hVc' hc'_iff δ hδ_pos hδ_rad
    have hZ' : Z'.IsMaximalNonCoinciding := hiso.isMaximalNonCoinciding_iff.mpr hZ
    have hZ'_cen : ∀ k : Fin I, Z'.center k = Z.center (σ k) := fun k ↦
      constructSpacing_center Z.one_le r' hr' c' Z.classDirection hc' hdim' hZo hVc' k
    have hj_inner : Z'.IsInnerClass j_max := by
      rw [EquidistantSpacing.isInnerClass_iff]
      have hcj : Z'.center j_max = Z.center i_in := by
        rw [hZ'_cen j_max]
        change Z.center (Equiv.swap i_in j_max j_max) = Z.center i_in
        rw [Equiv.swap_apply_right]
      have himg : Z'.center '' ({j_max}ᶜ : Set (Fin I)) =
          Z.center '' ({i_in}ᶜ : Set (Fin I)) := by
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨k, hkj, hkx⟩ ↦ ⟨σ k, fun hki ↦ hkj ?_, ?_⟩,
          fun ⟨k, hki, hkx⟩ ↦ ⟨σ k, fun hkj ↦ hki ?_, ?_⟩⟩
        · have := congrArg σ hki; simpa [σ] using this
        · rw [← hkx, hZ'_cen k]
        · have := congrArg σ hkj; simpa [σ] using this
        · rw [← hkx, hZ'_cen (σ k)]; dsimp only [σ]; simp
      rw [hcj, himg]
      exact EquidistantSpacing.isInnerClass_iff.mp hi_in
    have hZ'_fr : ∀ k : Fin I, Module.finrank ℝ (Z'.classDirection k) =
        Module.finrank ℝ (Z.classDirection k) := fun k ↦ by
      rw [show Z'.classDirection k = Z.classDirection k from
        constructSpacing_classDirection Z.one_le r' hr' c' Z.classDirection hc' hdim' hZo hVc' k]
    have hZ'_sig : Z'.signature = Z'.sortedSignature :=
      signature_eq_sortedSignature_of_inner_max hZ' hj_inner fun k hk ↦ by
        rw [hZ'_fr k, hZ'_fr j_max]
        exact hj_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hZ'_fr k) ▸ hk⟩)
    have hss : AreSpacingIsometric Z Z' :=
      AreSpacingIsometric.of_squashStretchIsomorphic ⟨_, hiso⟩
    exact ⟨Z', hZ', hss, hZ'_sig.trans hss.sortedSignature_eq.symm⟩

/-- Theorem 2.7.6 (`\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}`,
inner-preserving form): two maximal equidistant spacings `Y, Y' : EquidistantSpacing I n` are
inner-preserving spacing-isometric iff `Y.signature = Y'.signature`. -/
theorem EquidistantSpacing.IsMaximal.areInnerSpacingIsometric_iff_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hY' : Y'.IsMaximal) :
    AreInnerSpacingIsometric Y Y' ↔ Y.signature = Y'.signature := by
  refine ⟨hY.signature_eq_of_areInnerSpacingIsometric, fun hsig ↦ ?_⟩
  have hc_iff := hY.centersCoincide_iff_of_signature_eq hY' hsig
  by_cases hc : Y.CentersCoincide
  · have hYc : Y.IsMaximalCoinciding := ⟨hY, hc⟩
    have hY'c : Y'.IsMaximalCoinciding := ⟨hY', hc_iff.mp hc⟩
    by_cases hI3 : 3 ≤ I
    · obtain ⟨U, σ, _, hY'eq⟩ :=
        exists_properRigid_permute_of_coinciding_three_le_signature_eq hYc hY'c hI3 hsig
      rw [hY'eq]
      exact (AreInnerSpacingIsometric.of_mapAffineIsometryEquiv Y U).trans
        (AreInnerSpacingIsometric.of_permuteClasses _ σ)
    · exact areInnerSpacingIsometric_of_coinciding_le_two_signature_eq hYc hY'c (by omega) hsig
  · exact areInnerSpacingIsometric_of_nonCoinciding_signature_eq ⟨hY, hc⟩ ⟨hY', mt hc_iff.mpr hc⟩
      hsig

/-- On coinciding-center maximal equidistant spacings, unrestricted `AreSpacingIsometric` holds iff
`Y.signature = Y'.signature`. -/
theorem EquidistantSpacing.CentersCoincide.areSpacingIsometric_iff_signature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hY' : Y'.IsMaximal)
    (hc : Y.CentersCoincide) : AreSpacingIsometric Y Y' ↔ Y.signature = Y'.signature := by
  rw [hc.areSpacingIsometric_iff_inner]
  exact hY.areInnerSpacingIsometric_iff_signature_eq hY'

/-- Theorem 2.7.6 (`\label{thm:maximal-equidistant-spacings-are-isometric-iff-same-signature}`,
general unrestricted form): two maximal equidistant spacings `Y, Y' : EquidistantSpacing I n` are
`AreSpacingIsometric` iff `Y.sortedSignature = Y'.sortedSignature`. -/
theorem EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_sortedSignature_eq {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hY' : Y'.IsMaximal) :
    AreSpacingIsometric Y Y' ↔ Y.sortedSignature = Y'.sortedSignature := by
  refine ⟨AreSpacingIsometric.sortedSignature_eq, fun hsort ↦ ?_⟩
  have hc_iff : Y.CentersCoincide ↔ Y'.CentersCoincide := by
    rw [hY.centersCoincide_iff_sortedSignature_dimSum_eq,
      hY'.centersCoincide_iff_sortedSignature_dimSum_eq, hsort]
  by_cases hc : Y.CentersCoincide
  · have hc' : Y'.CentersCoincide := hc_iff.mp hc
    have hsig : Y.signature = Y'.signature := by
      rwa [hc.signature_eq_sortedSignature, hc'.signature_eq_sortedSignature]
    exact (hc.areSpacingIsometric_iff_signature_eq hY hY').mpr hsig
  · have hc' : ¬ Y'.CentersCoincide := mt hc_iff.mpr hc
    obtain ⟨Z, hZ, hYZ, hZsig⟩ :=
      EquidistantSpacing.IsMaximalNonCoinciding.exists_areSpacingIsometric_signature_eq_sortedSig
        ⟨hY, hc⟩
    obtain ⟨Z', hZ', hY'Z', hZ'sig⟩ :=
      EquidistantSpacing.IsMaximalNonCoinciding.exists_areSpacingIsometric_signature_eq_sortedSig
        ⟨hY', hc'⟩
    have hZsig_eq : Z.signature = Z'.signature := hZsig.trans (hsort.trans hZ'sig.symm)
    have hZZ' : AreSpacingIsometric Z Z' :=
      ((hZ.1.areInnerSpacingIsometric_iff_signature_eq hZ'.1).mpr hZsig_eq).to_areSpacingIsometric
    exact hYZ.trans (hZZ'.trans hY'Z'.symm)

/-- Theorem 2.7.6 in ambient dimension `n ≤ 3`: two maximal equidistant spacings in `ℝ^n` (`n ≤ 3`)
are `AreSpacingIsometric` iff `Y.signature = Y'.signature`. -/
theorem EquidistantSpacing.IsMaximal.areSpacingIsometric_iff_signature_eq_of_le_three {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hY' : Y'.IsMaximal) (hn : n ≤ 3) :
    AreSpacingIsometric Y Y' ↔ Y.signature = Y'.signature := by
  rw [hY.areSpacingIsometric_iff_sortedSignature_eq hY',
    ← (Y.signature_eq_sortedSignature_iff_isFullySorted).mpr
      (hY.signature_isFullySorted_of_le_three hn),
    ← (Y'.signature_eq_sortedSignature_iff_isFullySorted).mpr
      (hY'.signature_isFullySorted_of_le_three hn)]

/-! ### Section 2: Quotient Representatives, Surjectivity, and Classification Bijections -/

private lemma exists_rep_maxSpacingInner {I n : ℕ} (q : MaxSpacingInnerIsoClass I n) :
    ∃ Y : {Y : EquidistantSpacing I n // Y.IsMaximal}, MaxSpacingInnerIsoClass.mk Y = q :=
  Quotient.exists_rep (s := maxSpacingInnerIsoSetoid I n) q

private lemma exists_rep_maxSpacingEq {I n : ℕ} (q : MaxSpacingEqIsoClass I n) :
    ∃ Y : {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding},
      MaxSpacingEqIsoClass.mk Y = q :=
  Quotient.exists_rep (s := maxSpacingEqIsoSetoid I n) q

private lemma exists_rep_maxSpacingNeqInner {I n : ℕ} (q : MaxSpacingNeqInnerIsoClass I n) :
    ∃ Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding},
      MaxSpacingNeqInnerIsoClass.mk Y = q :=
  Quotient.exists_rep (s := maxSpacingNeqInnerIsoSetoid I n) q

private lemma exists_rep_maxSpacing {I n : ℕ} (q : MaxSpacingIsoClass I n) :
    ∃ Y : {Y : EquidistantSpacing I n // Y.IsMaximal}, MaxSpacingIsoClass.mk Y = q :=
  Quotient.exists_rep (s := maxSpacingIsoSetoid I n) q

private lemma exists_rep_maxSpacingNeq {I n : ℕ} (q : MaxSpacingNeqIsoClass I n) :
    ∃ Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding},
      MaxSpacingNeqIsoClass.mk Y = q :=
  Quotient.exists_rep (s := maxSpacingNeqIsoSetoid I n) q

private def repMaxSpacingInner {I n : ℕ} (q : MaxSpacingInnerIsoClass I n) :
    {Y : EquidistantSpacing I n // Y.IsMaximal} :=
  (exists_rep_maxSpacingInner q).choose

private lemma mk_repMaxSpacingInner {I n : ℕ} (q : MaxSpacingInnerIsoClass I n) :
    MaxSpacingInnerIsoClass.mk (repMaxSpacingInner q) = q :=
  (exists_rep_maxSpacingInner q).choose_spec

private def repMaxSpacingEq {I n : ℕ} (q : MaxSpacingEqIsoClass I n) :
    {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding} :=
  (exists_rep_maxSpacingEq q).choose

private lemma mk_repMaxSpacingEq {I n : ℕ} (q : MaxSpacingEqIsoClass I n) :
    MaxSpacingEqIsoClass.mk (repMaxSpacingEq q) = q :=
  (exists_rep_maxSpacingEq q).choose_spec

private def repMaxSpacingNeqInner {I n : ℕ} (q : MaxSpacingNeqInnerIsoClass I n) :
    {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding} :=
  (exists_rep_maxSpacingNeqInner q).choose

private lemma mk_repMaxSpacingNeqInner {I n : ℕ} (q : MaxSpacingNeqInnerIsoClass I n) :
    MaxSpacingNeqInnerIsoClass.mk (repMaxSpacingNeqInner q) = q :=
  (exists_rep_maxSpacingNeqInner q).choose_spec

private def repMaxSpacing {I n : ℕ} (q : MaxSpacingIsoClass I n) :
    {Y : EquidistantSpacing I n // Y.IsMaximal} :=
  (exists_rep_maxSpacing q).choose

private lemma mk_repMaxSpacing {I n : ℕ} (q : MaxSpacingIsoClass I n) :
    MaxSpacingIsoClass.mk (repMaxSpacing q) = q :=
  (exists_rep_maxSpacing q).choose_spec

private def repMaxSpacingNeq {I n : ℕ} (q : MaxSpacingNeqIsoClass I n) :
    {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding} :=
  (exists_rep_maxSpacingNeq q).choose

private lemma mk_repMaxSpacingNeq {I n : ℕ} (q : MaxSpacingNeqIsoClass I n) :
    MaxSpacingNeqIsoClass.mk (repMaxSpacingNeq q) = q :=
  (exists_rep_maxSpacingNeq q).choose_spec

/-- Corollary 2.7.11(5): `EquidistantSpacing.signature` restricts to a surjection from
`{Y : EquidistantSpacing I n | Y.IsMaximalCoinciding}` onto `maxValidSignaturesEq I n`. -/
theorem signature_surjOn_maximalSpacingsEq (I n : ℕ) :
    Set.SurjOn (EquidistantSpacing.signature (I := I) (n := n))
      {Y : EquidistantSpacing I n | Y.IsMaximalCoinciding} (maxValidSignaturesEq I n) := by
  intro s hs
  obtain ⟨Y, hY, _, hsig⟩ := exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq hs
  exact ⟨Y, hY, hsig⟩

/-- Corollary 2.7.11(4): `EquidistantSpacing.signature` restricts to a surjection from
`{Y : EquidistantSpacing I n | Y.IsMaximalNonCoinciding}` onto `maxValidSignaturesNeq I n`. -/
theorem signature_surjOn_maximalSpacingsNeq (I n : ℕ) :
    Set.SurjOn (EquidistantSpacing.signature (I := I) (n := n))
      {Y : EquidistantSpacing I n | Y.IsMaximalNonCoinciding} (maxValidSignaturesNeq I n) := by
  intro s hs
  obtain ⟨Y, hY, _, hsig⟩ := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hs
  exact ⟨Y, hY, hsig⟩

/-- Unrestricted `sortedSignature` restricts to a surjection from
`{Y : EquidistantSpacing I n | Y.IsMaximalNonCoinciding}` onto fully sorted signatures in
`maxValidSignaturesNeq I n`. -/
theorem sortedSignature_surjOn_maximalSpacingsNeq (I n : ℕ) :
    Set.SurjOn (EquidistantSpacing.sortedSignature (I := I) (n := n))
      {Y : EquidistantSpacing I n | Y.IsMaximalNonCoinciding}
      {s : SpacingSignature | s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted} := by
  rintro s ⟨hs, hsort⟩
  obtain ⟨Y, hY, _, hsig⟩ := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hs
  refine ⟨Y, hY, ?_⟩
  rwa [← (Y.signature_eq_sortedSignature_iff_isFullySorted).mpr (hsig ▸ hsort)]

/-- Well-defined `signature` map on `MaxSpacingInnerIsoClass I n`, landing in `validSignatures I n`
(Proposition 2.7.12). -/
def MaxSpacingInnerIsoClass.signature {I n : ℕ}
    (q : MaxSpacingInnerIsoClass I n) : validSignatures I n :=
  ⟨(repMaxSpacingInner q).1.signature, (repMaxSpacingInner q).2.signature_mem_validSignatures⟩

@[simp] theorem MaxSpacingInnerIsoClass.signature_mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximal}) :
    (MaxSpacingInnerIsoClass.signature (MaxSpacingInnerIsoClass.mk Y) : SpacingSignature) =
      Y.1.signature :=
  (repMaxSpacingInner (MaxSpacingInnerIsoClass.mk Y)).2.signature_eq_of_areInnerSpacingIsometric
    (MaxSpacingInnerIsoClass.mk_eq_mk_iff.mp
      (mk_repMaxSpacingInner (MaxSpacingInnerIsoClass.mk Y)))

/-- Well-defined `signature` map on `MaxSpacingEqIsoClass I n`, landing in
`maxValidSignaturesEq I n` (Proposition 2.7.12). -/
def MaxSpacingEqIsoClass.signature {I n : ℕ}
    (q : MaxSpacingEqIsoClass I n) : maxValidSignaturesEq I n :=
  ⟨(repMaxSpacingEq q).1.signature, (repMaxSpacingEq q).2.signature_mem_maxValidSignaturesEq⟩

@[simp] theorem MaxSpacingEqIsoClass.signature_mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalCoinciding}) :
    (MaxSpacingEqIsoClass.signature (MaxSpacingEqIsoClass.mk Y) : SpacingSignature) =
      Y.1.signature :=
  (repMaxSpacingEq (MaxSpacingEqIsoClass.mk Y)).2.2.signature_eq_of_areSpacingIsometric
    (MaxSpacingEqIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingEq (MaxSpacingEqIsoClass.mk Y)))

/-- Well-defined `signature` map on `MaxSpacingNeqInnerIsoClass I n`, landing in
`maxValidSignaturesNeq I n` (Proposition 2.7.12). -/
def MaxSpacingNeqInnerIsoClass.signature {I n : ℕ}
    (q : MaxSpacingNeqInnerIsoClass I n) : maxValidSignaturesNeq I n :=
  ⟨(repMaxSpacingNeqInner q).1.signature,
    (repMaxSpacingNeqInner q).2.signature_mem_maxValidSignaturesNeq⟩

@[simp] theorem MaxSpacingNeqInnerIsoClass.signature_mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}) :
    (MaxSpacingNeqInnerIsoClass.signature (MaxSpacingNeqInnerIsoClass.mk Y) : SpacingSignature) =
      Y.1.signature :=
  (repMaxSpacingNeqInner
    (MaxSpacingNeqInnerIsoClass.mk Y)).2.1.signature_eq_of_areInnerSpacingIsometric
      (MaxSpacingNeqInnerIsoClass.mk_eq_mk_iff.mp
        (mk_repMaxSpacingNeqInner (MaxSpacingNeqInnerIsoClass.mk Y)))

/-- Well-defined `sortedSignature` map on `MaxSpacingIsoClass I n` (Proposition 2.7.12). -/
def MaxSpacingIsoClass.sortedSignature {I n : ℕ}
    (q : MaxSpacingIsoClass I n) : SpacingSignature :=
  (repMaxSpacing q).1.sortedSignature

@[simp] theorem MaxSpacingIsoClass.sortedSignature_mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximal}) :
    MaxSpacingIsoClass.sortedSignature (MaxSpacingIsoClass.mk Y) = Y.1.sortedSignature :=
  (MaxSpacingIsoClass.mk_eq_mk_iff.mp
    (mk_repMaxSpacing (MaxSpacingIsoClass.mk Y))).sortedSignature_eq

/-- Well-defined `sortedSignature` map on `MaxSpacingNeqIsoClass I n`, landing in fully sorted
signatures of `maxValidSignaturesNeq I n`. -/
def MaxSpacingNeqIsoClass.sortedSignature {I n : ℕ}
    (q : MaxSpacingNeqIsoClass I n) :
      {s : SpacingSignature // s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted} :=
  ⟨(repMaxSpacingNeq q).1.sortedSignature, by
    obtain ⟨Z, hZ, _, hZsig⟩ :=
      (repMaxSpacingNeq q).2.exists_areSpacingIsometric_signature_eq_sortedSig
    exact ⟨hZsig ▸ hZ.signature_mem_maxValidSignaturesNeq,
      (repMaxSpacingNeq q).1.sortedSignature_isFullySorted⟩⟩

@[simp] theorem MaxSpacingNeqIsoClass.sortedSignature_mk {I n : ℕ}
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}) :
    (MaxSpacingNeqIsoClass.sortedSignature (MaxSpacingNeqIsoClass.mk Y) : SpacingSignature) =
      Y.1.sortedSignature :=
  (MaxSpacingNeqIsoClass.mk_eq_mk_iff.mp
    (mk_repMaxSpacingNeq (MaxSpacingNeqIsoClass.mk Y))).sortedSignature_eq

/-- Well-defined `signature` map on `MaxSpacingNeqIsoClass I n` when `n ≤ 3`. -/
def MaxSpacingNeqIsoClass.signatureOfLeThree {I n : ℕ} (_hn : n ≤ 3)
    (q : MaxSpacingNeqIsoClass I n) : maxValidSignaturesNeq I n :=
  ⟨(repMaxSpacingNeq q).1.signature, (repMaxSpacingNeq q).2.signature_mem_maxValidSignaturesNeq⟩

@[simp] theorem MaxSpacingNeqIsoClass.signatureOfLeThree_mk {I n : ℕ} (hn : n ≤ 3)
    (Y : {Y : EquidistantSpacing I n // Y.IsMaximalNonCoinciding}) :
    (MaxSpacingNeqIsoClass.signatureOfLeThree hn (MaxSpacingNeqIsoClass.mk Y) :
      SpacingSignature) = Y.1.signature :=
  (repMaxSpacingNeq
    (MaxSpacingNeqIsoClass.mk Y)).2.1.signature_eq_of_areSpacingIsometric_of_le_three
    hn (MaxSpacingNeqIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingNeq (MaxSpacingNeqIsoClass.mk Y)))

/-- Witness showing that `signature` itself does not descend to `MaxSpacingNeqIsoClass 3 4`: two
4D non-coinciding maximal spacings represent the same element of `MaxSpacingNeqIsoClass 3 4` while
having distinct signatures `(1, [1, 2])` and `(1, [2, 1])`. -/
theorem exists_same_maxSpacingNeqIsoClass_signature_ne :
    ∃ Y₁ Y₂ : {Y : EquidistantSpacing 3 4 // Y.IsMaximalNonCoinciding},
      MaxSpacingNeqIsoClass.mk Y₁ = MaxSpacingNeqIsoClass.mk Y₂ ∧
      Y₁.1.signature ≠ Y₂.1.signature := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hiso, _, hne⟩ := exists_areSpacingIsometric_not_areInnerSpacingIsometric
  exact ⟨⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩, MaxSpacingNeqIsoClass.mk_eq_mk_iff.mpr hiso, hne⟩

/-- Theorem 2.7.13(1): `MaxSpacingEqIsoClass.signature` is a bijection
`MaxSpacingEqIsoClass I n ≃ maxValidSignaturesEq I n`. -/
def maxSpacingEqIsoClassEquiv (I n : ℕ) : MaxSpacingEqIsoClass I n ≃ maxValidSignaturesEq I n :=
  Equiv.ofBijective MaxSpacingEqIsoClass.signature
    ⟨fun a b hab ↦ by
        rw [← mk_repMaxSpacingEq a, ← mk_repMaxSpacingEq b]
        rw [← mk_repMaxSpacingEq a, ← mk_repMaxSpacingEq b] at hab
        have hsig : (repMaxSpacingEq a).1.signature = (repMaxSpacingEq b).1.signature := by
          simpa using congrArg Subtype.val hab
        exact MaxSpacingEqIsoClass.mk_eq_mk_iff.mpr
          (((repMaxSpacingEq a).2.2.areSpacingIsometric_iff_signature_eq
            (repMaxSpacingEq a).2.1 (repMaxSpacingEq b).2.1).mpr hsig),
      fun ⟨s, hs⟩ ↦ by
        have h := exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq hs
        refine ⟨MaxSpacingEqIsoClass.mk ⟨h.choose, h.choose_spec.1⟩, Subtype.ext ?_⟩
        rw [MaxSpacingEqIsoClass.signature_mk, h.choose_spec.2.2]⟩

@[simp] theorem maxSpacingEqIsoClassEquiv_apply {I n : ℕ} (q : MaxSpacingEqIsoClass I n) :
    maxSpacingEqIsoClassEquiv I n q = MaxSpacingEqIsoClass.signature q := by
  change Equiv.ofBijective MaxSpacingEqIsoClass.signature _ q = _
  rfl

/-- Theorem 2.7.13(2) (inner-preserving form): `MaxSpacingNeqInnerIsoClass.signature` is a
bijection `MaxSpacingNeqInnerIsoClass I n ≃ maxValidSignaturesNeq I n`. -/
def maxSpacingNeqInnerIsoClassEquiv (I n : ℕ) :
    MaxSpacingNeqInnerIsoClass I n ≃ maxValidSignaturesNeq I n :=
  Equiv.ofBijective MaxSpacingNeqInnerIsoClass.signature
    ⟨fun a b hab ↦ by
        rw [← mk_repMaxSpacingNeqInner a, ← mk_repMaxSpacingNeqInner b]
        rw [← mk_repMaxSpacingNeqInner a, ← mk_repMaxSpacingNeqInner b] at hab
        have hsig :
            (repMaxSpacingNeqInner a).1.signature = (repMaxSpacingNeqInner b).1.signature := by
          simpa using congrArg Subtype.val hab
        exact MaxSpacingNeqInnerIsoClass.mk_eq_mk_iff.mpr
          (((repMaxSpacingNeqInner a).2.1.areInnerSpacingIsometric_iff_signature_eq
            (repMaxSpacingNeqInner b).2.1).mpr hsig),
      fun ⟨s, hs⟩ ↦ by
        have h := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hs
        refine ⟨MaxSpacingNeqInnerIsoClass.mk ⟨h.choose, h.choose_spec.1⟩, Subtype.ext ?_⟩
        rw [MaxSpacingNeqInnerIsoClass.signature_mk, h.choose_spec.2.2]⟩

@[simp] theorem maxSpacingNeqInnerIsoClassEquiv_apply {I n : ℕ}
    (q : MaxSpacingNeqInnerIsoClass I n) :
    maxSpacingNeqInnerIsoClassEquiv I n q = MaxSpacingNeqInnerIsoClass.signature q := by
  change Equiv.ofBijective MaxSpacingNeqInnerIsoClass.signature _ q = _
  rfl

/-- Theorem 2.7.13(2) (unrestricted `AreSpacingIsometric` form):
`MaxSpacingNeqIsoClass.sortedSignature` is a bijection onto fully sorted signatures in
`maxValidSignaturesNeq I n`. -/
def maxSpacingNeqIsoClassEquiv (I n : ℕ) :
    MaxSpacingNeqIsoClass I n ≃
      {s : SpacingSignature // s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted} :=
  Equiv.ofBijective MaxSpacingNeqIsoClass.sortedSignature
    ⟨fun a b hab ↦ by
        rw [← mk_repMaxSpacingNeq a, ← mk_repMaxSpacingNeq b]
        rw [← mk_repMaxSpacingNeq a, ← mk_repMaxSpacingNeq b] at hab
        have hsig :
            (repMaxSpacingNeq a).1.sortedSignature = (repMaxSpacingNeq b).1.sortedSignature := by
          simpa using congrArg Subtype.val hab
        exact MaxSpacingNeqIsoClass.mk_eq_mk_iff.mpr
          (((repMaxSpacingNeq a).2.1.areSpacingIsometric_iff_sortedSignature_eq
            (repMaxSpacingNeq b).2.1).mpr hsig),
      fun ⟨s, hs, hsort⟩ ↦ by
        have h := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hs
        refine ⟨MaxSpacingNeqIsoClass.mk ⟨h.choose, h.choose_spec.1⟩, Subtype.ext ?_⟩
        rw [MaxSpacingNeqIsoClass.sortedSignature_mk,
          (h.choose.signature_eq_sortedSignature_iff_isFullySorted).mpr
            (by rw [h.choose_spec.2.2]; exact hsort) |>.symm,
          h.choose_spec.2.2]⟩

@[simp] theorem maxSpacingNeqIsoClassEquiv_apply {I n : ℕ} (q : MaxSpacingNeqIsoClass I n) :
    maxSpacingNeqIsoClassEquiv I n q = MaxSpacingNeqIsoClass.sortedSignature q := by
  change Equiv.ofBijective MaxSpacingNeqIsoClass.sortedSignature _ q = _
  rfl

/-- For `n ≤ 3`, `MaxSpacingNeqIsoClass.signatureOfLeThree` is a bijection
`MaxSpacingNeqIsoClass I n ≃ maxValidSignaturesNeq I n`. -/
def maxSpacingNeqIsoClassEquivOfLeThree {I n : ℕ} (hn : n ≤ 3) :
    MaxSpacingNeqIsoClass I n ≃ maxValidSignaturesNeq I n :=
  Equiv.ofBijective (MaxSpacingNeqIsoClass.signatureOfLeThree hn)
    ⟨fun a b hab ↦ by
        rw [← mk_repMaxSpacingNeq a, ← mk_repMaxSpacingNeq b]
        rw [← mk_repMaxSpacingNeq a, ← mk_repMaxSpacingNeq b] at hab
        have hsig : (repMaxSpacingNeq a).1.signature = (repMaxSpacingNeq b).1.signature := by
          simpa using congrArg Subtype.val hab
        exact MaxSpacingNeqIsoClass.mk_eq_mk_iff.mpr
          (((repMaxSpacingNeq a).2.1.areSpacingIsometric_iff_signature_eq_of_le_three
            (repMaxSpacingNeq b).2.1 hn).mpr hsig),
      fun ⟨s, hs⟩ ↦ by
        have h := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hs
        refine ⟨MaxSpacingNeqIsoClass.mk ⟨h.choose, h.choose_spec.1⟩, Subtype.ext ?_⟩
        rw [MaxSpacingNeqIsoClass.signatureOfLeThree_mk, h.choose_spec.2.2]⟩

private def maxSpacingInnerSplit {I n : ℕ} :
    MaxSpacingInnerIsoClass I n ≃ MaxSpacingEqIsoClass I n ⊕ MaxSpacingNeqInnerIsoClass I n where
  toFun q := by
    classical
    let Y := repMaxSpacingInner q
    exact if hc : Y.1.CentersCoincide then
      Sum.inl (MaxSpacingEqIsoClass.mk ⟨Y.1, Y.2, hc⟩)
    else Sum.inr (MaxSpacingNeqInnerIsoClass.mk ⟨Y.1, Y.2, hc⟩)
  invFun := Sum.elim
    (fun q ↦ let Y := repMaxSpacingEq q; MaxSpacingInnerIsoClass.mk ⟨Y.1, Y.2.1⟩)
    (fun q ↦ let Y := repMaxSpacingNeqInner q; MaxSpacingInnerIsoClass.mk ⟨Y.1, Y.2.1⟩)
  left_inv q := by
    classical
    dsimp only
    split_ifs with hc
    · rw [Sum.elim_inl]
      set Yc := repMaxSpacingEq (MaxSpacingEqIsoClass.mk ⟨(repMaxSpacingInner q).1,
        (repMaxSpacingInner q).2, hc⟩)
      have hiso : AreSpacingIsometric Yc.1 (repMaxSpacingInner q).1 :=
        MaxSpacingEqIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingEq _)
      have hinner : AreInnerSpacingIsometric Yc.1 (repMaxSpacingInner q).1 :=
        Yc.2.2.areSpacingIsometric_iff_inner.mp hiso
      exact (MaxSpacingInnerIsoClass.mk_eq_mk_iff.mpr hinner).trans (mk_repMaxSpacingInner q)
    · rw [Sum.elim_inr]
      set Ync := repMaxSpacingNeqInner (MaxSpacingNeqInnerIsoClass.mk ⟨(repMaxSpacingInner q).1,
        (repMaxSpacingInner q).2, hc⟩)
      have hinner : AreInnerSpacingIsometric Ync.1 (repMaxSpacingInner q).1 :=
        MaxSpacingNeqInnerIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingNeqInner _)
      exact (MaxSpacingInnerIsoClass.mk_eq_mk_iff.mpr hinner).trans (mk_repMaxSpacingInner q)
  right_inv s := by
    classical
    rcases s with q | q
    · dsimp only
      rw [Sum.elim_inl]
      set Yi := repMaxSpacingInner (MaxSpacingInnerIsoClass.mk ⟨(repMaxSpacingEq q).1,
        (repMaxSpacingEq q).2.1⟩)
      have hinner : AreInnerSpacingIsometric Yi.1 (repMaxSpacingEq q).1 :=
        MaxSpacingInnerIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingInner _)
      have hc : Yi.1.CentersCoincide :=
        hinner.to_areSpacingIsometric.centersCoincide_iff.mpr (repMaxSpacingEq q).2.2
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact congrArg Sum.inl
        ((MaxSpacingEqIsoClass.mk_eq_mk_iff.mpr hinner.to_areSpacingIsometric).trans
          (mk_repMaxSpacingEq q))
    · dsimp only
      rw [Sum.elim_inr]
      set Yi := repMaxSpacingInner (MaxSpacingInnerIsoClass.mk ⟨(repMaxSpacingNeqInner q).1,
        (repMaxSpacingNeqInner q).2.1⟩)
      have hinner : AreInnerSpacingIsometric Yi.1 (repMaxSpacingNeqInner q).1 :=
        MaxSpacingInnerIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingInner _)
      have hnc : ¬ Yi.1.CentersCoincide := fun h ↦
        (repMaxSpacingNeqInner q).2.2 (hinner.to_areSpacingIsometric.centersCoincide_iff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false hnc)]
      exact congrArg Sum.inr
        ((MaxSpacingNeqInnerIsoClass.mk_eq_mk_iff.mpr hinner).trans (mk_repMaxSpacingNeqInner q))

private def maxSpacingSplit {I n : ℕ} :
    MaxSpacingIsoClass I n ≃ MaxSpacingEqIsoClass I n ⊕ MaxSpacingNeqIsoClass I n where
  toFun q := by
    classical
    let Y := repMaxSpacing q
    exact if hc : Y.1.CentersCoincide then
      Sum.inl (MaxSpacingEqIsoClass.mk ⟨Y.1, Y.2, hc⟩)
    else Sum.inr (MaxSpacingNeqIsoClass.mk ⟨Y.1, Y.2, hc⟩)
  invFun := Sum.elim
    (fun q ↦ let Y := repMaxSpacingEq q; MaxSpacingIsoClass.mk ⟨Y.1, Y.2.1⟩)
    (fun q ↦ let Y := repMaxSpacingNeq q; MaxSpacingIsoClass.mk ⟨Y.1, Y.2.1⟩)
  left_inv q := by
    classical
    dsimp only
    split_ifs with hc
    · rw [Sum.elim_inl]
      set Yc := repMaxSpacingEq (MaxSpacingEqIsoClass.mk ⟨(repMaxSpacing q).1,
        (repMaxSpacing q).2, hc⟩)
      have hiso : AreSpacingIsometric Yc.1 (repMaxSpacing q).1 :=
        MaxSpacingEqIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingEq _)
      exact (MaxSpacingIsoClass.mk_eq_mk_iff.mpr hiso).trans (mk_repMaxSpacing q)
    · rw [Sum.elim_inr]
      set Ync := repMaxSpacingNeq (MaxSpacingNeqIsoClass.mk ⟨(repMaxSpacing q).1,
        (repMaxSpacing q).2, hc⟩)
      have hiso : AreSpacingIsometric Ync.1 (repMaxSpacing q).1 :=
        MaxSpacingNeqIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacingNeq _)
      exact (MaxSpacingIsoClass.mk_eq_mk_iff.mpr hiso).trans (mk_repMaxSpacing q)
  right_inv s := by
    classical
    rcases s with q | q
    · dsimp only
      rw [Sum.elim_inl]
      set Yi := repMaxSpacing (MaxSpacingIsoClass.mk ⟨(repMaxSpacingEq q).1,
        (repMaxSpacingEq q).2.1⟩)
      have hiso : AreSpacingIsometric Yi.1 (repMaxSpacingEq q).1 :=
        MaxSpacingIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacing _)
      have hc : Yi.1.CentersCoincide := hiso.centersCoincide_iff.mpr (repMaxSpacingEq q).2.2
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact congrArg Sum.inl
        ((MaxSpacingEqIsoClass.mk_eq_mk_iff.mpr hiso).trans (mk_repMaxSpacingEq q))
    · dsimp only
      rw [Sum.elim_inr]
      set Yi := repMaxSpacing (MaxSpacingIsoClass.mk ⟨(repMaxSpacingNeq q).1,
        (repMaxSpacingNeq q).2.1⟩)
      have hiso : AreSpacingIsometric Yi.1 (repMaxSpacingNeq q).1 :=
        MaxSpacingIsoClass.mk_eq_mk_iff.mp (mk_repMaxSpacing _)
      have hnc : ¬ Yi.1.CentersCoincide := fun h ↦
        (repMaxSpacingNeq q).2.2 (hiso.centersCoincide_iff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false hnc)]
      exact congrArg Sum.inr
        ((MaxSpacingNeqIsoClass.mk_eq_mk_iff.mpr hiso).trans (mk_repMaxSpacingNeq q))

/-- Partition-and-signature equivalence at fixed `(I, n)` under `AreInnerSpacingIsometric`:
`MaxSpacingInnerIsoClass I n ≃ maxValidSignaturesEq I n ⊕ maxValidSignaturesNeq I n`. -/
def maxSpacingInnerIsoClassEquiv (I n : ℕ) :
    MaxSpacingInnerIsoClass I n ≃ maxValidSignaturesEq I n ⊕ maxValidSignaturesNeq I n :=
  maxSpacingInnerSplit.trans
    (Equiv.sumCongr (maxSpacingEqIsoClassEquiv I n) (maxSpacingNeqInnerIsoClassEquiv I n))

/-- Partition-and-signature equivalence at fixed `(I, n)` under unrestricted
`AreSpacingIsometric`. -/
def maxSpacingIsoClassEquiv (I n : ℕ) :
    MaxSpacingIsoClass I n ≃
      maxValidSignaturesEq I n ⊕
        {s : SpacingSignature // s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted} :=
  maxSpacingSplit.trans
    (Equiv.sumCongr (maxSpacingEqIsoClassEquiv I n) (maxSpacingNeqIsoClassEquiv I n))

/-- Partition-and-signature equivalence at fixed `(I, n)` when `n ≤ 3`. -/
def maxSpacingIsoClassEquivOfLeThree {I n : ℕ} (hn : n ≤ 3) :
    MaxSpacingIsoClass I n ≃ maxValidSignaturesEq I n ⊕ maxValidSignaturesNeq I n :=
  maxSpacingSplit.trans
    (Equiv.sumCongr (maxSpacingEqIsoClassEquiv I n) (maxSpacingNeqIsoClassEquivOfLeThree hn))

private lemma sigma_prod_symm_eq {F : ℕ → ℕ → Type} {S : ℕ → ℕ → Set SpacingSignature}
    (e : ∀ I n, F I n ≃ S I n) {I n I' n' : ℕ} (hI : I = I') (hn : n = n')
    (q : F I n) (h' : (e I n q).1 ∈ S I' n') :
    (⟨(I', n'), (e I' n').symm ⟨(e I n q).1, h'⟩⟩ : Σ p : ℕ × ℕ, F p.1 p.2) = ⟨(I, n), q⟩ := by
  subst hI; subst hn; simp

private lemma sigma_nat_symm_eq {F : ℕ → Type} {S : ℕ → Set SpacingSignature}
    (e : ∀ I, F I ≃ S I) {I I' : ℕ} (hI : I = I')
    (q : F I) (h' : (e I q).1 ∈ S I') :
    (⟨I', (e I').symm ⟨(e I q).1, h'⟩⟩ : Σ I : ℕ, F I) = ⟨I, q⟩ := by
  subst hI; simp

private lemma sigma_nat_symm_sorted_eq {F : ℕ → Type} {S : ℕ → Set SpacingSignature}
    (e : ∀ I, F I ≃ {s : SpacingSignature // s ∈ S I ∧ s.IsFullySorted})
    {I I' : ℕ} (hI : I = I') (q : F I) (h' : (e I q).1 ∈ S I') :
    (⟨I', (e I').symm ⟨(e I q).1, h', (e I q).2.2⟩⟩ : Σ I : ℕ, F I) = ⟨I, q⟩ := by
  subst hI; simp

/-- Theorem 2.7.13(3): global bijection across all `(I, n)` for coinciding-center maximal
equidistant spacings modulo spacing isometry. -/
def sigmaMaxSpacingEqIsoClassEquiv :
    (Σ p : ℕ × ℕ, MaxSpacingEqIsoClass p.1 p.2) ≃
      {s : SpacingSignature // ∃ I n, s ∈ maxValidSignaturesEq I n} where
  toFun x :=
    let res := maxSpacingEqIsoClassEquiv x.1.1 x.1.2 x.2
    ⟨res.1, x.1.1, x.1.2, res.2⟩
  invFun s :=
    let I := s.2.choose
    let n := s.2.choose_spec.choose
    let hs := s.2.choose_spec.choose_spec
    ⟨(I, n), (maxSpacingEqIsoClassEquiv I n).symm ⟨s.1, hs⟩⟩
  left_inv x := by
    rcases x with ⟨⟨I, n⟩, q⟩
    dsimp only
    have hs : ∃ I' n', (maxSpacingEqIsoClassEquiv I n q).1 ∈ maxValidSignaturesEq I' n' :=
      ⟨I, n, (maxSpacingEqIsoClassEquiv I n q).2⟩
    have hEq := eq_of_mem_maxValidSignaturesEq (maxSpacingEqIsoClassEquiv I n q).2
      hs.choose_spec.choose_spec
    exact sigma_prod_symm_eq maxSpacingEqIsoClassEquiv hEq.1 hEq.2 q _
  right_inv s := by
    rcases s with ⟨s, hs⟩
    dsimp only
    ext1
    simp

/-- Theorem 2.7.13(4) (inner-preserving form): global bijection across all `(I, n)` for
non-coinciding maximal spacings modulo `AreInnerSpacingIsometric`. -/
def sigmaMaxSpacingNeqInnerIsoClassEquiv :
    (Σ p : ℕ × ℕ, MaxSpacingNeqInnerIsoClass p.1 p.2) ≃
      {s : SpacingSignature // ∃ I n, s ∈ maxValidSignaturesNeq I n} where
  toFun x :=
    let res := maxSpacingNeqInnerIsoClassEquiv x.1.1 x.1.2 x.2
    ⟨res.1, x.1.1, x.1.2, res.2⟩
  invFun s :=
    let I := s.2.choose
    let n := s.2.choose_spec.choose
    let hs := s.2.choose_spec.choose_spec
    ⟨(I, n), (maxSpacingNeqInnerIsoClassEquiv I n).symm ⟨s.1, hs⟩⟩
  left_inv x := by
    rcases x with ⟨⟨I, n⟩, q⟩
    dsimp only
    have hs : ∃ I' n', (maxSpacingNeqInnerIsoClassEquiv I n q).1 ∈ maxValidSignaturesNeq I' n' :=
      ⟨I, n, (maxSpacingNeqInnerIsoClassEquiv I n q).2⟩
    have hEq := eq_of_mem_maxValidSignaturesNeq (maxSpacingNeqInnerIsoClassEquiv I n q).2
      hs.choose_spec.choose_spec
    exact sigma_prod_symm_eq maxSpacingNeqInnerIsoClassEquiv hEq.1 hEq.2 q _
  right_inv s := by
    rcases s with ⟨s, hs⟩
    dsimp only
    ext1
    simp

/-- Theorem 2.7.13(4) (unrestricted `AreSpacingIsometric` form): global bijection across all
`(I, n)` onto fully sorted non-coinciding maximal signatures. -/
def sigmaMaxSpacingNeqIsoClassEquiv :
    (Σ p : ℕ × ℕ, MaxSpacingNeqIsoClass p.1 p.2) ≃
      {s : SpacingSignature // ∃ I n, s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted} where
  toFun x :=
    let res := maxSpacingNeqIsoClassEquiv x.1.1 x.1.2 x.2
    ⟨res.1, x.1.1, x.1.2, res.2⟩
  invFun s :=
    let I := s.2.choose
    let n := s.2.choose_spec.choose
    let hs := s.2.choose_spec.choose_spec
    ⟨(I, n), (maxSpacingNeqIsoClassEquiv I n).symm ⟨s.1, hs⟩⟩
  left_inv x := by
    rcases x with ⟨⟨I, n⟩, q⟩
    dsimp only
    have hs : ∃ I' n', (maxSpacingNeqIsoClassEquiv I n q).1 ∈ maxValidSignaturesNeq I' n' ∧
        (maxSpacingNeqIsoClassEquiv I n q).1.IsFullySorted :=
      ⟨I, n, (maxSpacingNeqIsoClassEquiv I n q).2⟩
    have hEq := eq_of_mem_maxValidSignaturesNeq (maxSpacingNeqIsoClassEquiv I n q).2.1
      hs.choose_spec.choose_spec.1
    exact sigma_prod_symm_eq
      (S := fun I n ↦ {s : SpacingSignature | s ∈ maxValidSignaturesNeq I n ∧ s.IsFullySorted})
      maxSpacingNeqIsoClassEquiv hEq.1 hEq.2 q _
  right_inv s := by
    rcases s with ⟨s, hs⟩
    dsimp only
    ext1
    simp

/-- Geometric witness for Remark 2.7.14:
`sig0_211 = (0, [2, 1, 1])` is realized by both a coinciding-center maximal spacing in
`EquidistantSpacing 3 4` and a non-coinciding maximal spacing in `EquidistantSpacing 3 5`. -/
theorem exists_coinciding_3_4_and_nonCoinciding_3_5_same_signature :
    ∃ (Y₁ : EquidistantSpacing 3 4) (Y₂ : EquidistantSpacing 3 5),
      Y₁.IsMaximalCoinciding ∧
      Y₂.IsMaximalNonCoinciding ∧
      Y₁.signature = sig0_211 ∧
      Y₂.signature = sig0_211 := by
  obtain ⟨heq, hneq⟩ := sig0_211_mem_eq_and_neq
  obtain ⟨Y₁, hY₁, -, hsig₁⟩ := exists_isMaximalCoinciding_of_mem_maxValidSignaturesEq heq
  obtain ⟨Y₂, hY₂, -, hsig₂⟩ := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hneq
  exact ⟨Y₁, Y₂, hY₁, hY₂, hsig₁, hsig₂⟩

/-! ### Section 3: Ambient-Dimension Quotients, Enumerations, and Partition Counting -/

private def equivFinsetUnion {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : (A ⊕ B) ≃ (A ∪ B : Finset α) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left B x.2⟩)
    (fun x ↦ ⟨x.1, Finset.mem_union_right A x.2⟩)
  invFun x :=
    if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  left_inv s := by
    rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
    · simp [ha]
    · have hna : b ∉ A := (Finset.disjoint_right.mp h) hb
      simp [hna]
  right_inv x := by
    dsimp only
    split_ifs with hx
    · rfl
    · rfl

private def equivFinsetEq {α : Type*} {A B : Finset α} (h : A = B) : A ≃ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension-`n` bijection for coinciding-center maximal spacings onto
`finsetAllMaxSignaturesEqInDim n`. -/
def sigmaMaxSpacingEqIsoClassDimEquiv (n : ℕ) :
    (Σ I : ℕ, MaxSpacingEqIsoClass I n) ≃ finsetAllMaxSignaturesEqInDim n where
  toFun x :=
    let res := maxSpacingEqIsoClassEquiv x.1 n x.2
    ⟨res.1, mem_finsetAllMaxSignaturesEqInDim_iff.mpr ⟨x.1, res.2⟩⟩
  invFun s :=
    let hs := mem_finsetAllMaxSignaturesEqInDim_iff.mp s.2
    let I := hs.choose
    ⟨I, (maxSpacingEqIsoClassEquiv I n).symm ⟨s.1, hs.choose_spec⟩⟩
  left_inv x := by
    rcases x with ⟨I, q⟩
    dsimp only
    have hs : ∃ I', (maxSpacingEqIsoClassEquiv I n q).1 ∈ maxValidSignaturesEq I' n :=
      ⟨I, (maxSpacingEqIsoClassEquiv I n q).2⟩
    have hI := (eq_of_mem_maxValidSignaturesEq (maxSpacingEqIsoClassEquiv I n q).2
      hs.choose_spec).1
    exact sigma_nat_symm_eq (fun I ↦ maxSpacingEqIsoClassEquiv I n) hI q _
  right_inv s := by rcases s with ⟨s, hs⟩; ext1; simp

/-- Dimension-`n` bijection for non-coinciding maximal spacings modulo `AreInnerSpacingIsometric`
onto `finsetAllMaxSignaturesNeqInDim n`. -/
def sigmaMaxSpacingNeqInnerIsoClassDimEquiv (n : ℕ) :
    (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I n) ≃ finsetAllMaxSignaturesNeqInDim n where
  toFun x :=
    let res := maxSpacingNeqInnerIsoClassEquiv x.1 n x.2
    ⟨res.1, mem_finsetAllMaxSignaturesNeqInDim_iff.mpr ⟨x.1, res.2⟩⟩
  invFun s :=
    let hs := mem_finsetAllMaxSignaturesNeqInDim_iff.mp s.2
    let I := hs.choose
    ⟨I, (maxSpacingNeqInnerIsoClassEquiv I n).symm ⟨s.1, hs.choose_spec⟩⟩
  left_inv x := by
    rcases x with ⟨I, q⟩
    dsimp only
    have hs : ∃ I', (maxSpacingNeqInnerIsoClassEquiv I n q).1 ∈ maxValidSignaturesNeq I' n :=
      ⟨I, (maxSpacingNeqInnerIsoClassEquiv I n q).2⟩
    have hI := (eq_of_mem_maxValidSignaturesNeq (maxSpacingNeqInnerIsoClassEquiv I n q).2
      hs.choose_spec).1
    exact sigma_nat_symm_eq (fun I ↦ maxSpacingNeqInnerIsoClassEquiv I n) hI q _
  right_inv s := by rcases s with ⟨s, hs⟩; ext1; simp

/-- Dimension-`n` bijection for all maximal spacings modulo `AreInnerSpacingIsometric` onto
`finsetAllMaxSignaturesInDim n`. -/
def sigmaMaxSpacingInnerIsoClassDimEquiv (n : ℕ) :
    (Σ I : ℕ, MaxSpacingInnerIsoClass I n) ≃ finsetAllMaxSignaturesInDim n :=
  (((Equiv.sigmaCongrRight fun _ ↦ maxSpacingInnerSplit).trans
    (Equiv.sigmaSumDistrib _ _)).trans
    ((Equiv.sumCongr (sigmaMaxSpacingEqIsoClassDimEquiv n)
      (sigmaMaxSpacingNeqInnerIsoClassDimEquiv n)).trans
      (equivFinsetUnion (disjoint_finsetAllMaxSignaturesEqInDim_neq n)))).trans
    (equivFinsetEq (by ext s; simp))

/-- Dimension-`n` bijection for non-coinciding maximal spacings modulo unrestricted
`AreSpacingIsometric` onto fully sorted signatures in `finsetAllMaxSignaturesNeqInDim n`. -/
def sigmaMaxSpacingNeqIsoClassDimEquiv (n : ℕ) :
    (Σ I : ℕ, MaxSpacingNeqIsoClass I n) ≃
      ((finsetAllMaxSignaturesNeqInDim n).filter SpacingSignature.IsFullySorted :
        Finset SpacingSignature) where
  toFun x :=
    let res := maxSpacingNeqIsoClassEquiv x.1 n x.2
    ⟨res.1, Finset.mem_filter.mpr
      ⟨mem_finsetAllMaxSignaturesNeqInDim_iff.mpr ⟨x.1, res.2.1⟩, res.2.2⟩⟩
  invFun s :=
    let hm := Finset.mem_filter.mp s.2
    let hs := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hm.1
    let I := hs.choose
    ⟨I, (maxSpacingNeqIsoClassEquiv I n).symm ⟨s.1, hs.choose_spec, hm.2⟩⟩
  left_inv x := by
    rcases x with ⟨I, q⟩
    dsimp only
    have hs : ∃ I', (maxSpacingNeqIsoClassEquiv I n q).1 ∈ maxValidSignaturesNeq I' n :=
      ⟨I, (maxSpacingNeqIsoClassEquiv I n q).2.1⟩
    have hI := (eq_of_mem_maxValidSignaturesNeq (maxSpacingNeqIsoClassEquiv I n q).2.1
      hs.choose_spec).1
    exact sigma_nat_symm_sorted_eq (fun I ↦ maxSpacingNeqIsoClassEquiv I n) hI q hs.choose_spec
  right_inv s := by rcases s with ⟨s, hs⟩; ext1; simp

/-- Dimension-`n` bijection for all maximal spacings modulo unrestricted `AreSpacingIsometric`. -/
def sigmaMaxSpacingIsoClassDimEquiv (n : ℕ) :
    (Σ I : ℕ, MaxSpacingIsoClass I n) ≃
      (finsetAllMaxSignaturesEqInDim n ∪
        (finsetAllMaxSignaturesNeqInDim n).filter SpacingSignature.IsFullySorted :
        Finset SpacingSignature) :=
  ((Equiv.sigmaCongrRight fun _ ↦ maxSpacingSplit).trans
    (Equiv.sigmaSumDistrib _ _)).trans
    ((Equiv.sumCongr (sigmaMaxSpacingEqIsoClassDimEquiv n)
      (sigmaMaxSpacingNeqIsoClassDimEquiv n)).trans
      (equivFinsetUnion
        ((disjoint_finsetAllMaxSignaturesEqInDim_neq n).mono_right
          (Finset.filter_subset _ _))))

/-- For `n ≤ 3`, unrestricted `MaxSpacingNeqIsoClass` bijects with
`finsetAllMaxSignaturesNeqInDim n`. -/
def sigmaMaxSpacingNeqIsoClassDimEquivOfLeThree {n : ℕ} (hn : n ≤ 3) :
    (Σ I : ℕ, MaxSpacingNeqIsoClass I n) ≃ finsetAllMaxSignaturesNeqInDim n :=
  (sigmaMaxSpacingNeqIsoClassDimEquiv n).trans (equivFinsetEq (by
    apply Finset.filter_true_of_mem; intro s hs
    obtain ⟨I, hmem⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hs
    obtain ⟨Y, hY, _, rfl⟩ := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hmem
    exact hY.1.signature_isFullySorted_of_le_three hn))

/-- For `n ≤ 3`, unrestricted `MaxSpacingIsoClass` bijects with `finsetAllMaxSignaturesInDim n`. -/
def sigmaMaxSpacingIsoClassDimEquivOfLeThree {n : ℕ} (hn : n ≤ 3) :
    (Σ I : ℕ, MaxSpacingIsoClass I n) ≃ finsetAllMaxSignaturesInDim n :=
  (sigmaMaxSpacingIsoClassDimEquiv n).trans (equivFinsetEq (by
    have hfilt : (finsetAllMaxSignaturesNeqInDim n).filter SpacingSignature.IsFullySorted =
        finsetAllMaxSignaturesNeqInDim n := by
      apply Finset.filter_true_of_mem; intro s hs
      obtain ⟨I, hmem⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hs
      obtain ⟨Y, hY, _, rfl⟩ := exists_isMaximalNonCoinciding_of_mem_maxValidSignaturesNeq hmem
      exact hY.1.signature_isFullySorted_of_le_three hn
    rw [hfilt]
    ext s
    simp))

theorem finite_sigmaMaxSpacingEqIsoClass (n : ℕ) :
    Finite (Σ I : ℕ, MaxSpacingEqIsoClass I n) :=
  (sigmaMaxSpacingEqIsoClassDimEquiv n).finite_iff.mpr inferInstance

theorem finite_sigmaMaxSpacingNeqInnerIsoClass (n : ℕ) :
    Finite (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I n) :=
  (sigmaMaxSpacingNeqInnerIsoClassDimEquiv n).finite_iff.mpr inferInstance

theorem finite_sigmaMaxSpacingInnerIsoClass (n : ℕ) :
    Finite (Σ I : ℕ, MaxSpacingInnerIsoClass I n) :=
  (sigmaMaxSpacingInnerIsoClassDimEquiv n).finite_iff.mpr inferInstance

theorem finite_sigmaMaxSpacingNeqIsoClass (n : ℕ) :
    Finite (Σ I : ℕ, MaxSpacingNeqIsoClass I n) :=
  (sigmaMaxSpacingNeqIsoClassDimEquiv n).finite_iff.mpr inferInstance

theorem finite_sigmaMaxSpacingIsoClass (n : ℕ) :
    Finite (Σ I : ℕ, MaxSpacingIsoClass I n) :=
  (sigmaMaxSpacingIsoClassDimEquiv n).finite_iff.mpr inferInstance

/-- Exact count of coinciding-center maximal spacing isomorphism classes in `ℝ^n` in terms of
`finsetAllMaxSignaturesEqInDim n`. -/
theorem natCard_sigmaMaxSpacingEqIsoClass_eq_card (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I n) = (finsetAllMaxSignaturesEqInDim n).card := by
  rw [Nat.card_congr (sigmaMaxSpacingEqIsoClassDimEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Exact count of non-coinciding maximal spacing `AreInnerSpacingIsometric` classes in `ℝ^n` in
terms of `finsetAllMaxSignaturesNeqInDim n`. -/
theorem natCard_sigmaMaxSpacingNeqInnerIsoClass_eq_card (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I n) =
      (finsetAllMaxSignaturesNeqInDim n).card := by
  rw [Nat.card_congr (sigmaMaxSpacingNeqInnerIsoClassDimEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Exact count of all maximal spacing `AreInnerSpacingIsometric` classes in `ℝ^n` in terms of
`finsetAllMaxSignaturesInDim n`. -/
theorem natCard_sigmaMaxSpacingInnerIsoClass_eq_card (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingInnerIsoClass I n) = (finsetAllMaxSignaturesInDim n).card := by
  rw [Nat.card_congr (sigmaMaxSpacingInnerIsoClassDimEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Exact count of non-coinciding maximal spacing `AreSpacingIsometric` classes in `ℝ^n`. -/
theorem natCard_sigmaMaxSpacingNeqIsoClass_eq_card (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I n) =
      ((finsetAllMaxSignaturesNeqInDim n).filter SpacingSignature.IsFullySorted).card := by
  rw [Nat.card_congr (sigmaMaxSpacingNeqIsoClassDimEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Exact count of all maximal spacing `AreSpacingIsometric` classes in `ℝ^n`. -/
theorem natCard_sigmaMaxSpacingIsoClass_eq_card (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingIsoClass I n) =
      (finsetAllMaxSignaturesEqInDim n ∪
        (finsetAllMaxSignaturesNeqInDim n).filter SpacingSignature.IsFullySorted).card := by
  rw [Nat.card_congr (sigmaMaxSpacingIsoClassDimEquiv n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Proposition 2.7.16(1) for `1 ≤ n`: the number of coinciding-center maximal spacing isometry
classes in `ℝ^n` equals `1 + Fintype.card (Nat.Partition n)`. -/
theorem natCard_sigmaMaxSpacingEqIsoClass {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I n) = 1 + Fintype.card (Nat.Partition n) := by
  rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card, card_finsetAllMaxSignaturesEqInDim hn]

/-- Exact geometric formula for Proposition 2.7.16(2) (`AreInnerSpacingIsometric`): valid for all
`n : ℕ`. -/
theorem natCard_sigmaMaxSpacingNeqInnerIsoClass (n : ℕ) :
    Nat.card (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I n) =
      ∑ t ∈ Finset.range n, ∑ p : Nat.Partition t, ((n + 1 - t) - max 2 p.parts.card) := by
  rw [natCard_sigmaMaxSpacingNeqInnerIsoClass_eq_card, card_finsetAllMaxSignaturesNeqInDim]

/-- Proposition 2.7.16(2) for `n ≤ 3`: the number of non-coinciding maximal spacing isometry
classes in `ℝ^n` equals `∑ i ∈ Finset.Icc 1 (n - 1), Fintype.card (Nat.Partition i)`. -/
theorem natCard_sigmaMaxSpacingNeqInnerIsoClass_of_le_three {n : ℕ} (hn : n ≤ 3) :
    Nat.card (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I n) =
      ∑ i ∈ Finset.Icc 1 (n - 1), Fintype.card (Nat.Partition i) := by
  rw [natCard_sigmaMaxSpacingNeqInnerIsoClass_eq_card,
    card_finsetAllMaxSignaturesNeqInDim_of_le_three hn]

/-- Proposition 2.7.16(3) for `n ≤ 3`: the total number of maximal spacing isometry classes in
`ℝ^n` (`n ≤ 3`) equals `∑ i ∈ Finset.Icc 0 n, Fintype.card (Nat.Partition i)`. -/
theorem natCard_sigmaMaxSpacingInnerIsoClass_of_le_three {n : ℕ} (hn : n ≤ 3) :
    Nat.card (Σ I : ℕ, MaxSpacingInnerIsoClass I n) =
      ∑ i ∈ Finset.Icc 0 n, Fintype.card (Nat.Partition i) := by
  rw [natCard_sigmaMaxSpacingInnerIsoClass_eq_card,
    card_finsetAllMaxSignaturesInDim_of_le_three hn]

/-- Exact counts of maximal equidistant spacing isomorphism classes in `ℝ^0`, `ℝ^1`, `ℝ^2`, and
`ℝ^3` (`Example 2.7.15`): `(1, 0, 1)`, `(2, 0, 2)`, `(3, 1, 4)`, `(4, 3, 7)`, matching both
`AreSpacingIsometric` and `AreInnerSpacingIsometric` for `n ≤ 3`. -/
theorem natCard_sigmaMaxSpacingIsoClass_le_three :
    (Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 0) = 1 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 0) = 0 ∧
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 0) = 1) ∧
    (Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 1) = 2 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 1) = 0 ∧
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 1) = 2) ∧
    (Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 2) = 3 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 2) = 1 ∧
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 2) = 4) ∧
    (Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 3) = 4 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 3) = 3 ∧
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 3) = 7) := by
  have hneq : ∀ n : ℕ, n ≤ 3 →
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I n) =
        (finsetAllMaxSignaturesNeqInDim n).card := fun n hn ↦ by
    rw [Nat.card_congr (sigmaMaxSpacingNeqIsoClassDimEquivOfLeThree hn), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have htot : ∀ n : ℕ, n ≤ 3 →
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I n) =
        (finsetAllMaxSignaturesInDim n).card := fun n hn ↦ by
    rw [Nat.card_congr (sigmaMaxSpacingIsoClassDimEquivOfLeThree hn), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card]; exact card_maxSignatures_dim_zero.1
  · rw [hneq 0 (by decide)]; exact card_maxSignatures_dim_zero.2.1
  · rw [htot 0 (by decide)]; exact card_maxSignatures_dim_zero.2.2
  · rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card]; exact card_maxSignatures_dim_one.1
  · rw [hneq 1 (by decide)]; exact card_maxSignatures_dim_one.2.1
  · rw [htot 1 (by decide)]; exact card_maxSignatures_dim_one.2.2
  · rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card]; exact card_maxSignatures_dim_two.1
  · rw [hneq 2 (by decide)]; exact card_maxSignatures_dim_two.2.1
  · rw [htot 2 (by decide)]; exact card_maxSignatures_dim_two.2.2
  · rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card]; exact card_maxSignatures_dim_three.1
  · rw [hneq 3 (by decide)]; exact card_maxSignatures_dim_three.2.1
  · rw [htot 3 (by decide)]; exact card_maxSignatures_dim_three.2.2

/-- Geometric `n = 0` discrepancy witness for Proposition 2.7.16(1): there is `1` coinciding
maximal spacing isomorphism class in `ℝ^0`, whereas `1 + Fintype.card (Nat.Partition 0) = 2`. -/
theorem natCard_maxSpacing_dim_zero_eq_and_ne :
    Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 0) = 1 ∧
      Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 0) ≠ 1 + Fintype.card (Nat.Partition 0) := by
  rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card]
  exact ⟨card_allMaxSignaturesEqInDim_zero_ne_one_add_partition.1,
    card_allMaxSignaturesEqInDim_zero_ne_one_add_partition.2.2⟩

/-- Geometric `n = 4` counting evaluation and discrepancy witness for Proposition 2.7.16(2)–(3):
under `AreInnerSpacingIsometric`, there are `7` non-coinciding classes and `13` total classes in
`ℝ^4` (strictly exceeding `p(1)+p(2)+p(3) = 6` and `∑_{i=0}^4 p(i) = 12`), whereas under
unrestricted `AreSpacingIsometric` `(1, [1, 2])` and `(1, [2, 1])` merge, giving `6` and `12`. -/
theorem natCard_maxSpacing_dim_four :
    Nat.card (Σ I : ℕ, MaxSpacingEqIsoClass I 4) = 6 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I 4) = 7 ∧
      Nat.card (Σ I : ℕ, MaxSpacingInnerIsoClass I 4) = 13 ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqInnerIsoClass I 4) ≠
        ∑ i ∈ Finset.Icc 1 3, Fintype.card (Nat.Partition i) ∧
      Nat.card (Σ I : ℕ, MaxSpacingInnerIsoClass I 4) ≠
        ∑ i ∈ Finset.Icc 0 4, Fintype.card (Nat.Partition i) ∧
      Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 4) = 6 ∧
      Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 4) = 12 := by
  have h12_mem : sig1_12 ∈ finsetAllMaxSignaturesNeqInDim 4 := by
    rw [finsetAllMaxSignaturesNeqInDim_four]
    simp only [Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff, sig1_12_zeroCount,
      sig1_12_posDims]
    decide
  have h12_not_sort : ¬ sig1_12.IsFullySorted := by
    rw [SpacingSignature.isFullySorted_iff, sig1_12_posDims]; decide
  have hfilter_erase :
      (finsetAllMaxSignaturesNeqInDim 4).filter SpacingSignature.IsFullySorted =
        (finsetAllMaxSignaturesNeqInDim 4).erase sig1_12 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hs, hsort⟩
      exact ⟨fun h ↦ h12_not_sort (h ▸ hsort), hs⟩
    · rintro ⟨hne, hs⟩
      refine ⟨hs, ?_⟩
      rw [finsetAllMaxSignaturesNeqInDim_four] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton, SpacingSignature.ext_iff] at hs
      rcases hs with ⟨h0, hd⟩ | ⟨h0, hd⟩ | ⟨h0, hd⟩ | ⟨h0, hd⟩ | ⟨h0, hd⟩ |
          ⟨h0, hd⟩ | ⟨h0, hd⟩ <;>
        rw [SpacingSignature.isFullySorted_iff, hd] <;> try decide
      exfalso; exact hne (SpacingSignature.ext (by simp [h0]) (by simp [hd]))
  have hneq_iso : Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 4) = 6 := by
    rw [natCard_sigmaMaxSpacingNeqIsoClass_eq_card, hfilter_erase,
      Finset.card_erase_of_mem h12_mem, card_maxSignatures_dim_four.2.1]
  have htot_iso : Nat.card (Σ I : ℕ, MaxSpacingIsoClass I 4) = 12 := by
    rw [natCard_sigmaMaxSpacingIsoClass_eq_card, Finset.card_union_of_disjoint
      ((disjoint_finsetAllMaxSignaturesEqInDim_neq 4).mono_right (Finset.filter_subset _ _)),
      card_maxSignatures_dim_four.1, hfilter_erase, Finset.card_erase_of_mem h12_mem,
      card_maxSignatures_dim_four.2.1]
  rw [natCard_sigmaMaxSpacingEqIsoClass_eq_card, natCard_sigmaMaxSpacingNeqInnerIsoClass_eq_card,
    natCard_sigmaMaxSpacingInnerIsoClass_eq_card]
  exact ⟨card_maxSignatures_dim_four.1, card_maxSignatures_dim_four.2.1,
    card_maxSignatures_dim_four.2.2, card_finsetAllMaxSignaturesNeqInDim_four_ne_sum_partition.2.2,
    card_finsetAllMaxSignaturesInDim_four_ne_sum_partition.2.2, hneq_iso, htot_iso⟩

private lemma card_partition_le_fullySorted_five_aux :
    ((Finset.Icc 1 4).biUnion
      (fun i ↦ (Finset.univ : Finset (Nat.Partition i)).image sigOfPartition)).card =
      ∑ i ∈ Finset.Icc 1 4, Fintype.card (Nat.Partition i) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinj : Function.Injective (sigOfPartition (N := i)) :=
      fun p q h ↦ (sigOfPartitionEmb i).injective h
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  · intro i _ j _ hij
    change Disjoint ((Finset.univ : Finset (Nat.Partition i)).image sigOfPartition)
      ((Finset.univ : Finset (Nat.Partition j)).image sigOfPartition)
    rw [Finset.disjoint_left]
    intro s hi hj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi hj
    obtain ⟨p, rfl⟩ := hi
    obtain ⟨q, hq⟩ := hj
    have hd1 : (sigOfPartition p).dimSum = i := by
      simp [SpacingSignature.dimSum_def, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    have hd2 : (sigOfPartition q).dimSum = j := by
      simp [SpacingSignature.dimSum_def, ← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
    rw [← hq] at hd1; exact hij (hd1.symm.trans hd2)

/-- Geometric `n = 5` discrepancy witness showing that even under unrestricted
`AreSpacingIsometric` (`MaxSpacingNeqIsoClass`), the partition sum `∑_{i=1}^{n-1} p(i)`
overcounts because `[1, 1, 1, 1]` (`dimSum = 4, posCount = 4`) has `classCount + dimSum ≥ 8 > 7`.
-/
theorem natCard_sigmaMaxSpacingNeqIsoClass_five_lt :
    Nat.card (Σ I : ℕ, MaxSpacingNeqIsoClass I 5) <
      ∑ i ∈ Finset.Icc 1 4, Fintype.card (Nat.Partition i) := by
  rw [natCard_sigmaMaxSpacingNeqIsoClass_eq_card]
  let S : Finset SpacingSignature := (Finset.Icc 1 4).biUnion
    (fun i ↦ (Finset.univ : Finset (Nat.Partition i)).image sigOfPartition)
  let zeroify : SpacingSignature → SpacingSignature := fun s ↦
    ⟨0, s.posDims, s.pos_of_mem, s.tail_sorted⟩
  have hzero_inj : Set.InjOn zeroify
      (((finsetAllMaxSignaturesNeqInDim 5).filter SpacingSignature.IsFullySorted : Finset _) :
        Set SpacingSignature) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    obtain ⟨Ia, ha_mem⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp ha'
    obtain ⟨Ib, hb_mem⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hb'
    have hpd : a.posDims = b.posDims := by
      simpa [zeroify] using congrArg SpacingSignature.posDims heq
    have ha_sum := ha_mem.2.2.2
    have hb_sum := hb_mem.2.2.2
    have hca : a.classCount = a.zeroCount + a.posDims.length := a.classCount_def
    have hcb : b.classCount = b.zeroCount + b.posDims.length := b.classCount_def
    have hda : a.dimSum = a.posDims.sum := a.dimSum_def
    have hdb : b.dimSum = b.posDims.sum := b.dimSum_def
    apply SpacingSignature.ext _ hpd
    rw [hpd] at hca hda
    omega
  have himg_ssub :
      (((finsetAllMaxSignaturesNeqInDim 5).filter SpacingSignature.IsFullySorted).image
        zeroify) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_image, Finset.mem_filter, mem_finsetAllMaxSignaturesNeqInDim_iff] at hz
      obtain ⟨s, ⟨⟨I, hs⟩, hsort⟩, rfl⟩ := hz
      obtain ⟨hpos, hcls, hI, hsum⟩ := hs
      have hdim_lo : 1 ≤ s.dimSum := hpos.trans s.posCount_le_dimSum
      have hdim_hi : s.dimSum ≤ 4 := by
        have := s.classCount_def; omega
      let p : Nat.Partition s.dimSum :=
        { parts := (s.posDims : Multiset ℕ)
          parts_pos := fun hx ↦ s.pos_of_mem _ (Multiset.mem_coe.mp hx)
          parts_sum := by simp [SpacingSignature.dimSum_def] }
      refine Finset.mem_biUnion.mpr ⟨s.dimSum, Finset.mem_Icc.mpr ⟨hdim_lo, hdim_hi⟩,
        Finset.mem_image.mpr ⟨p, Finset.mem_univ p, ?_⟩⟩
      refine SpacingSignature.ext rfl ?_
      rw [sigOfPartition_posDims]
      exact List.Perm.eq_of_pairwise
        (fun a b _ _ hab hba ↦ le_antisymm hba hab)
        (Multiset.pairwise_sort p.parts (· ≥ ·))
        (s.isFullySorted_iff.mp hsort)
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq p.parts (· ≥ ·)))
    · let p₁ : Nat.Partition 4 :=
        { parts := ([1, 1, 1, 1] : List ℕ)
          parts_pos := by simp
          parts_sum := rfl }
      have hp₁_mem : sigOfPartition p₁ ∈ S :=
        Finset.mem_biUnion.mpr ⟨4, by decide, Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, rfl⟩⟩
      rw [← heq, Finset.mem_image] at hp₁_mem
      obtain ⟨s, hs, hseq⟩ := hp₁_mem
      have hs_mem := (Finset.mem_filter.mp hs).1
      obtain ⟨I, _, hcls, _, hsum⟩ := mem_finsetAllMaxSignaturesNeqInDim_iff.mp hs_mem
      have hpd : s.posDims = (sigOfPartition p₁).posDims := by
        simpa [zeroify] using congrArg SpacingSignature.posDims hseq
      have hlen : s.posDims.length = 4 := by
        rw [hpd, sigOfPartition_posDims, Multiset.length_sort]
        rfl
      have hdsum : s.dimSum = 4 := by
        rw [SpacingSignature.dimSum_def, hpd, sigOfPartition_posDims, ← Multiset.sum_coe,
          Multiset.sort_eq]
        rfl
      have := s.classCount_def
      omega
  rw [← Finset.card_image_of_injOn hzero_inj, ← card_partition_le_fullySorted_five_aux]
  exact Finset.card_lt_card himg_ssub

end Papers.arxiv_2602_18440

end

