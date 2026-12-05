module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18440.CanonicalRealization

/-!
# Properties and Isometry Invariance of Spacing Signatures

This module formalizes isometry invariance of signatures, signature-sum determination of
coinciding centers, combinatorial constraints on signatures of maximal equidistant spacings, and
membership in the valid and maximal signature sets from Subsection 2.7 of Michael Puthawala,
*Maximal Equidistant Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.AreSpacingIsometric.posDimMultiset_eq`,
  `Papers.arxiv_2602_18440.AreSpacingIsometric.sortedSignature_eq`: invariance of positive class
  dimension multisets and fully-sorted signatures under `AreSpacingIsometric`.
* `EquidistantSpacing.CentersCoincide.signature_eq_of_areSpacingIsometric`,
  `EquidistantSpacing.IsMaximal.signature_eq_of_areInnerSpacingIsometric`,
  `Papers.arxiv_2602_18440.AreInnerSpacingIsometric.signature_eq`,
  `EquidistantSpacing.IsMaximal.signature_eq_of_areSpacingIsometric_of_le_three`: invariance of
  `signature` under `AreInnerSpacingIsometric`, under `AreSpacingIsometric` when centers coincide
  or `n ≤ 3`, and 4D separation witnessing `AreSpacingIsometric` vs. `AreInnerSpacingIsometric`.
* `EquidistantSpacing.IsMaximal.centersCoincide_iff_signature_dimSum_eq`,
  `EquidistantSpacing.IsMaximal.centersCoincide_iff_sortedSignature_dimSum_eq`: signature-sum
  determination of coinciding centers (`Y.CentersCoincide ↔ Y.signature.dimSum = n`).
* `EquidistantSpacing.IsMaximal.one_le_signature_posCount`,
  `EquidistantSpacing.IsMaximalCoinciding.signature_properties`,
  `EquidistantSpacing.IsMaximalNonCoinciding.signature_properties`,
  `EquidistantSpacing.IsMaximal.signature_properties`,
  `EquidistantSpacing.IsMaximalCoinciding.signature_mem_maxValidSignaturesEq`,
  `EquidistantSpacing.IsMaximalNonCoinciding.signature_mem_maxValidSignaturesNeq`,
  `EquidistantSpacing.IsMaximal.signature_mem_validSignatures`: properties of signatures of
  maximal equidistant spacings, membership in `maxValidSignaturesEq` / `maxValidSignaturesNeq` /
  `validSignatures`, the `(I, n) = (1, 1)` sharpness witness for `m + k = 1`, and the equilateral
  triangle witness showing maximality is required for `validSignatures` in general.

## Source correspondence

* `\label{lem:signatures-are-invariant-under-isometries}`:
  `AreSpacingIsometric.sortedSignature_eq`,
  `EquidistantSpacing.IsMaximal.signature_eq_of_areInnerSpacingIsometric`,
  `AreInnerSpacingIsometric.signature_eq`,
  `EquidistantSpacing.CentersCoincide.signature_eq_of_areSpacingIsometric`,
  `EquidistantSpacing.IsMaximal.signature_eq_of_areSpacingIsometric_of_le_three`,
  `exists_areSpacingIsometric_not_areInnerSpacingIsometric`.
* `\label{prop:determination-of-coinciding-centers-from-signature}`:
  `EquidistantSpacing.centersCoincide_of_signature_dimSum_eq`,
  `EquidistantSpacing.IsMaximal.centersCoincide_iff_signature_dimSum_eq`,
  `EquidistantSpacing.IsMaximal.centersCoincide_iff_sortedSignature_dimSum_eq`.
* `\label{prop:properties-of-signatures}`, `\label{cor:signatures-of-mps}` (membership parts):
  `EquidistantSpacing.IsMaximal.one_le_signature_posCount`,
  `EquidistantSpacing.signature_zeroCount_add_posCount`,
  `EquidistantSpacing.IsMaximalCoinciding.signature_properties`,
  `EquidistantSpacing.IsMaximalNonCoinciding.signature_properties`,
  `EquidistantSpacing.IsMaximal.signature_properties`,
  `EquidistantSpacing.IsMaximalCoinciding.signature_mem_maxValidSignaturesEq`,
  `EquidistantSpacing.IsMaximalNonCoinciding.signature_mem_maxValidSignaturesNeq`,
  `EquidistantSpacing.IsMaximal.signature_mem_validSignatures`,
  `exists_isMaximalCoinciding_one_one_signature`,
  `exists_equilateralTriangle_signature_notMem_validSignatures`.

## Formalization Notes

* In `\label{lem:signatures-are-invariant-under-isometries}` (`arXiv:2602.18440v1`), unrestricted
  spacing isometries (`AreSpacingIsometric`) preserve `sortedSignature`, and preserve `signature`
  when centers coincide or `n ≤ 3`, whereas when `n ≥ 4` a non-inner squash-and-stretch
  isomorphism can swap the inner class with an outer class of different dimension
  (`exists_areSpacingIsometric_not_areInnerSpacingIsometric`), so invariance of `signature` in all
  dimensions requires `AreInnerSpacingIsometric`.
* In `\label{prop:properties-of-signatures}` part 3 (`arXiv:2602.18440v1`, line 2024), the claimed
  inequality `m + k ≥ 2` for coinciding-center maximal spacings fails at `I = 1`, even for `1 ≤ n`:
  the single-class maximal coinciding spacing in `ℝ^1` has signature `(0, [1])` with `m + k = 1`
  (`exists_isMaximalCoinciding_one_one_signature`).
-/

public section

noncomputable section

open Finset Function Module

namespace Papers.arxiv_2602_18440

/-! ### Private Combinatorial Helpers -/

private lemma map_filter_val_of_equiv {I : ℕ} (S₁ S₂ : Finset (Fin I)) (σ : Fin I ≃ Fin I)
    {d₁ d₂ : Fin I → ℕ} (hS : ∀ i : Fin I, i ∈ S₂ ↔ σ i ∈ S₁) (hd : ∀ i, d₂ i = d₁ (σ i)) :
    S₁.val.map d₁ = S₂.val.map d₂ := by
  have hmap : S₂.map σ.toEmbedding = S₁ := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hS y).mp hy,
      fun hx ↦ ⟨σ.symm x, (hS (σ.symm x)).mpr (by simpa using hx), σ.apply_symm_apply x⟩⟩
  rw [← hmap, Finset.map_val, Equiv.coe_toEmbedding, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ (hd i).symm

private lemma eq_of_perm_of_pairwise_ge_sig :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], l₂, hp, _, _ => (hp.nil_eq).symm ▸ rfl
  | a :: as, [], hp, _, _ => absurd hp.symm.nil_eq.symm (List.cons_ne_nil a as)
  | a :: as, b :: bs, hp, h₁, h₂ => by
    obtain ⟨ha_ge, has⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb_ge, hbs⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      have ha_mem : a ∈ b :: bs := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: as := hp.symm.subset List.mem_cons_self
      have hba : a ≤ b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · exact le_rfl
        · exact hb_ge a ha'
      have hab' : b ≤ a := by
        rcases List.mem_cons.mp hb_mem with rfl | hb'
        · exact le_rfl
        · exact ha_ge b hb'
      omega
    subst hab
    exact congrArg (a :: ·) (eq_of_perm_of_pairwise_ge_sig hp.cons_inv has hbs)

/-! ### Section 1: Invariance of Signatures Under Isometries (Lemma 2.7.2) -/

/-- Positive-dimension multiset `posDimMultiset` is invariant under `AreSpacingIsometric`. -/
theorem AreSpacingIsometric.posDimMultiset_eq {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSpacingIsometric Y Y') : Y.posDimMultiset = Y'.posDimMultiset := by
  induction h with
  | rel A B hstep =>
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | ⟨f, hf⟩
    · have hEq := isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU
      subst hEq
      simp only [EquidistantSpacing.posDimMultiset_def,
        EquidistantSpacing.finrank_classDirection_mapAffineIsometryEquiv]
    · rw [EquidistantSpacing.posDimMultiset_def, EquidistantSpacing.posDimMultiset_def]
      exact map_filter_val_of_equiv _ _ σ
        (fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [A.permuteClasses_classDirection])
        (fun i ↦ by rw [A.permuteClasses_classDirection])
    · rw [EquidistantSpacing.posDimMultiset_def, EquidistantSpacing.posDimMultiset_def]
      have hcd : ∀ i, Module.finrank ℝ (A.classDirection i) =
          Module.finrank ℝ (B.classDirection i) := fun i ↦ by rw [hf.classDirection_eq i]
      simp_rw [hcd]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Fully-sorted signature `sortedSignature` is invariant under unrestricted `AreSpacingIsometric`.
-/
theorem AreSpacingIsometric.sortedSignature_eq {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (h : AreSpacingIsometric Y Y') : Y.sortedSignature = Y'.sortedSignature := by
  apply SpacingSignature.ext
  · rw [Y.sortedSignature_zeroCount, Y'.sortedSignature_zeroCount,
      Y.zeroDimCount_eq_card_radius_eq_zero, Y'.zeroDimCount_eq_card_radius_eq_zero]
    exact h.card_radius_eq_zero
  · rw [Y.sortedSignature_posDims, Y'.sortedSignature_posDims, h.posDimMultiset_eq]

/-- On coinciding-center spacings, `signature` is invariant under `AreSpacingIsometric`. -/
theorem EquidistantSpacing.CentersCoincide.signature_eq_of_areSpacingIsometric {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hc : Y.CentersCoincide) (h : AreSpacingIsometric Y Y') :
    Y.signature = Y'.signature := by
  have hc' : Y'.CentersCoincide := h.centersCoincide_iff.mp hc
  rw [hc.signature_eq_sortedSignature, hc'.signature_eq_sortedSignature]
  exact h.sortedSignature_eq

private lemma signature_eq_of_innerSpacingIsoStep {I n : ℕ} {A B : EquidistantSpacing I n}
    (hA : A.IsMaximal) (hstep : InnerSpacingIsoStep A B) : A.signature = B.signature := by
  have hAB : AreInnerSpacingIsometric A B := Relation.EqvGen.rel _ _ hstep
  have hABs : AreSpacingIsometric A B := hAB.to_areSpacingIsometric
  by_cases hc : A.CentersCoincide
  · exact hc.signature_eq_of_areSpacingIsometric hABs
  · have hAnc : A.IsMaximalNonCoinciding := ⟨hA, hc⟩
    have hBnc : B.IsMaximalNonCoinciding := hABs.isMaximalNonCoinciding_iff.mp hAnc
    obtain ⟨i₀, hi₀, -⟩ := hAnc.existsUnique_isInnerClass
    rcases hstep with ⟨U, hU⟩ | ⟨σ, rfl⟩ | ⟨f, hf, hinn⟩
    · have hEq : A = B.mapAffineIsometryEquiv U :=
        isTriviallyIsomorphicBy_iff_eq_mapAffineIsometryEquiv.mp hU
      have hi₀' : B.IsInnerClass i₀ := by
        rwa [hEq, B.mapAffineIsometryEquiv_isInnerClass_iff U i₀] at hi₀
      apply SpacingSignature.ext
      · rw [A.signature_zeroCount, B.signature_zeroCount,
          A.zeroDimCount_eq_card_radius_eq_zero, B.zeroDimCount_eq_card_radius_eq_zero]
        exact hABs.card_radius_eq_zero
      · rw [hAnc.signature_posDims_of_isInnerClass hi₀, hBnc.signature_posDims_of_isInnerClass hi₀']
        subst hEq
        simp only [EquidistantSpacing.finrank_classDirection_mapAffineIsometryEquiv]
    · have hj₀ : (A.permuteClasses σ).IsInnerClass (σ.symm i₀) := by
        rw [A.permuteClasses_isInnerClass_iff σ (σ.symm i₀), σ.apply_symm_apply]
        exact hi₀
      apply SpacingSignature.ext
      · rw [A.signature_zeroCount, (A.permuteClasses σ).signature_zeroCount,
          A.zeroDimCount_eq_card_radius_eq_zero,
          (A.permuteClasses σ).zeroDimCount_eq_card_radius_eq_zero]
        exact hABs.card_radius_eq_zero
      · rw [hAnc.signature_posDims_of_isInnerClass hi₀,
          hBnc.signature_posDims_of_isInnerClass hj₀,
          A.permuteClasses_classDirection σ (σ.symm i₀), σ.apply_symm_apply]
        congr 2
        refine map_filter_val_of_equiv _ _ σ (fun j ↦ ?_)
          (fun j ↦ by rw [A.permuteClasses_classDirection])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [A.permuteClasses_classDirection]
        refine and_congr ?_ Iff.rfl
        exact ⟨fun hne hσ ↦ hne (by rw [← hσ, σ.symm_apply_apply]),
          fun hne heq ↦ hne (by rw [heq, σ.apply_symm_apply])⟩
    · have hi₀' : B.IsInnerClass i₀ := (hinn i₀).mp hi₀
      apply SpacingSignature.ext
      · rw [A.signature_zeroCount, B.signature_zeroCount,
          A.zeroDimCount_eq_card_radius_eq_zero, B.zeroDimCount_eq_card_radius_eq_zero]
        exact hABs.card_radius_eq_zero
      · rw [hAnc.signature_posDims_of_isInnerClass hi₀, hBnc.signature_posDims_of_isInnerClass hi₀']
        have hcd : ∀ i, Module.finrank ℝ (A.classDirection i) =
            Module.finrank ℝ (B.classDirection i) := fun i ↦ by rw [hf.classDirection_eq i]
        simp_rw [hcd]

/-- On maximal equidistant spacings, `signature` is invariant under inner-preserving spacing
isometries (`AreInnerSpacingIsometric`). -/
theorem EquidistantSpacing.IsMaximal.signature_eq_of_areInnerSpacingIsometric {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (h : AreInnerSpacingIsometric Y Y') :
    Y.signature = Y'.signature := by
  have haux : ∀ A B : EquidistantSpacing I n, AreInnerSpacingIsometric A B →
      A.IsMaximal → A.signature = B.signature := by
    intro A B hAB
    induction hAB with
    | rel X Z hstep => exact fun hX ↦ signature_eq_of_innerSpacingIsoStep hX hstep
    | refl => exact fun _ ↦ rfl
    | symm X Z hXZ ih =>
      exact fun hZ ↦
        (ih ((AreInnerSpacingIsometric.to_areSpacingIsometric hXZ).isMaximal_iff.mpr hZ)).symm
    | trans X W Z hXW _ ih₁ ih₂ =>
      exact fun hX ↦
        (ih₁ hX).trans
          (ih₂ ((AreInnerSpacingIsometric.to_areSpacingIsometric hXW).isMaximal_iff.mp hX))
  exact haux Y Y' h hY

/-- Alias of `EquidistantSpacing.IsMaximal.signature_eq_of_areInnerSpacingIsometric` in dot
notation on `AreInnerSpacingIsometric`. -/
theorem AreInnerSpacingIsometric.signature_eq {I n : ℕ} {Y Y' : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (h : AreInnerSpacingIsometric Y Y') : Y.signature = Y'.signature :=
  hY.signature_eq_of_areInnerSpacingIsometric h

/-- Every signature with `dimSum ≤ 2` is fully sorted (`d_1 ≥ d_2 ≥ ... ≥ d_k`). -/
theorem SpacingSignature.isFullySorted_of_dimSum_le_two {s : SpacingSignature}
    (hs : s.dimSum ≤ 2) : s.IsFullySorted := by
  rw [SpacingSignature.isFullySorted_iff]
  rcases hpd : s.posDims with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have ha : 1 ≤ a := s.pos_of_mem a (by simp [hpd])
    have hb : 1 ≤ b := s.pos_of_mem b (by simp [hpd])
    have hsum : a + b + t.sum ≤ 2 := by
      simpa [SpacingSignature.dimSum_def, hpd, add_assoc] using hs
    have ht0 : t = [] := by
      by_contra hne
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hc : 1 ≤ c := s.pos_of_mem c (by simp [hpd])
      simp only [List.sum_cons] at hsum
      omega
    subst ht0
    have hab : a = 1 ∧ b = 1 := by simp only [List.sum_nil, add_zero] at hsum; omega
    simp [hab.1, hab.2]

/-- `Y.signature = Y.sortedSignature` if and only if `Y.signature.IsFullySorted`. -/
theorem EquidistantSpacing.signature_eq_sortedSignature_iff_isFullySorted {I n : ℕ}
    (Y : EquidistantSpacing I n) :
    Y.signature = Y.sortedSignature ↔ Y.signature.IsFullySorted := by
  refine ⟨fun h ↦ h ▸ Y.sortedSignature_isFullySorted, fun hsort ↦ ?_⟩
  apply SpacingSignature.ext
  · rw [Y.signature_zeroCount, Y.sortedSignature_zeroCount]
  · exact eq_of_perm_of_pairwise_ge_sig Y.signature_posDims_perm_sortedSignature
      (Y.signature.isFullySorted_iff.mp hsort)
      (Y.sortedSignature.isFullySorted_iff.mp Y.sortedSignature_isFullySorted)

/-- In ambient dimension `n ≤ 3`, the signature of every maximal equidistant spacing is fully
sorted. -/
theorem EquidistantSpacing.IsMaximal.signature_isFullySorted_of_le_three {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (hn : n ≤ 3) :
    Y.signature.IsFullySorted := by
  by_cases hc : Y.CentersCoincide
  · rw [hc.signature_eq_sortedSignature]
    exact Y.sortedSignature_isFullySorted
  · have hYnc : Y.IsMaximalNonCoinciding := ⟨hY, hc⟩
    have hI3 := hYnc.three_le
    have hfin := hYnc.finrank_centersDirection
    have htot := hY.finrank_centersDirection_add_sum_finrank_classDirection
    have hdim : Y.signature.dimSum ≤ 2 := by
      rw [Y.signature_dimSum]
      omega
    exact SpacingSignature.isFullySorted_of_dimSum_le_two hdim

/-- In ambient dimension `n ≤ 3`, `signature` is invariant under unrestricted
`AreSpacingIsometric` on maximal equidistant spacings. -/
theorem EquidistantSpacing.IsMaximal.signature_eq_of_areSpacingIsometric_of_le_three {I n : ℕ}
    {Y Y' : EquidistantSpacing I n} (hY : Y.IsMaximal) (hn : n ≤ 3)
    (h : AreSpacingIsometric Y Y') : Y.signature = Y'.signature := by
  have hY' : Y'.IsMaximal := h.isMaximal_iff.mp hY
  have heq1 := (Y.signature_eq_sortedSignature_iff_isFullySorted).mpr
    (hY.signature_isFullySorted_of_le_three hn)
  have heq2 := (Y'.signature_eq_sortedSignature_iff_isFullySorted).mpr
    (hY'.signature_isFullySorted_of_le_three hn)
  rw [heq1, heq2]
  exact h.sortedSignature_eq

/-- In dimension `4`, `AreInnerSpacingIsometric` is strictly finer than `AreSpacingIsometric`:
there exist non-coinciding maximal spacings in `ℝ^4` that are `AreSpacingIsometric` (with
signatures `(1, [1, 2])` and `(1, [2, 1])`) yet fail `AreInnerSpacingIsometric`. -/
theorem exists_areSpacingIsometric_not_areInnerSpacingIsometric :
    ∃ Y₁ Y₂ : EquidistantSpacing 3 4,
      Y₁.IsMaximalNonCoinciding ∧
      Y₂.IsMaximalNonCoinciding ∧
      AreSpacingIsometric Y₁ Y₂ ∧
      ¬ AreInnerSpacingIsometric Y₁ Y₂ ∧
      Y₁.signature ≠ Y₂.signature := by
  obtain ⟨Y₁, Y₂, hY₁, hY₂, -, -, -, hiso, -, -, hne⟩ := exists_squashStretchIso_signature_ne
  exact ⟨Y₁, Y₂, hY₁, hY₂, hiso, fun hinner ↦ hne (hY₁.1.signature_eq_of_areInnerSpacingIsometric
    hinner), hne⟩

/-! ### Section 2: Determination of Coinciding Centers from Signature (Proposition 2.7.3) -/

/-- If `Y.signature.dimSum = n` (even without maximality), all centers of `Y` coincide. -/
theorem EquidistantSpacing.centersCoincide_of_signature_dimSum_eq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hdim : Y.signature.dimSum = n) : Y.CentersCoincide := by
  rw [Y.centersCoincide_iff_finrank_centersDirection_eq_zero]
  have hle := Y.finrank_centersDirection_add_sum_finrank_classDirection_le
  rw [← Y.signature_dimSum, hdim] at hle
  omega

/-- Proposition 2.7.3: a maximal equidistant spacing `Y` in `ℝ^n` has coinciding centers if and
only if `Y.signature.dimSum = n`. -/
theorem EquidistantSpacing.IsMaximal.centersCoincide_iff_signature_dimSum_eq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Y.CentersCoincide ↔ Y.signature.dimSum = n := by
  rw [Y.centersCoincide_iff_finrank_centersDirection_eq_zero]
  have htot := hY.finrank_centersDirection_add_sum_finrank_classDirection
  rw [← Y.signature_dimSum] at htot
  omega

/-- Proposition 2.7.3 (`sortedSignature` variant): for a maximal equidistant spacing `Y`,
`Y.CentersCoincide ↔ Y.sortedSignature.dimSum = n`. -/
theorem EquidistantSpacing.IsMaximal.centersCoincide_iff_sortedSignature_dimSum_eq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Y.CentersCoincide ↔ Y.sortedSignature.dimSum = n := by
  rw [hY.centersCoincide_iff_signature_dimSum_eq, Y.signature_dimSum, Y.sortedSignature_dimSum]

/-- On maximal equidistant spacings, `Y.IsMaximalCoinciding ↔ Y.signature.dimSum = n`. -/
theorem EquidistantSpacing.IsMaximal.isMaximalCoinciding_iff_signature_dimSum_eq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Y.IsMaximalCoinciding ↔ Y.signature.dimSum = n := by
  rw [EquidistantSpacing.isMaximalCoinciding_iff, and_iff_right hY,
    hY.centersCoincide_iff_signature_dimSum_eq]

/-- On maximal equidistant spacings, `¬ Y.CentersCoincide ↔ Y.signature.dimSum < n`. -/
theorem EquidistantSpacing.IsMaximal.not_centersCoincide_iff_signature_dimSum_lt {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    ¬ Y.CentersCoincide ↔ Y.signature.dimSum < n := by
  rw [hY.centersCoincide_iff_signature_dimSum_eq]
  have htot := hY.finrank_centersDirection_add_sum_finrank_classDirection
  rw [← Y.signature_dimSum] at htot
  omega

/-! ### Section 3: Properties of Signatures and Valid Signature Membership (Proposition 2.7.8) -/

/-- For every equidistant spacing `Y` with `I` classes,
`Y.signature.zeroCount + Y.signature.posCount = I`. -/
theorem EquidistantSpacing.signature_zeroCount_add_posCount {I n : ℕ}
    (Y : EquidistantSpacing I n) : Y.signature.zeroCount + Y.signature.posCount = I := by
  rw [← Y.signature.classCount_eq_zeroCount_add_posCount, Y.signature_classCount]

/-- Proposition 2.7.8(1): every maximal equidistant spacing in `ℝ^n` with `1 ≤ n` has at least one
positive-radius class (`1 ≤ Y.signature.posCount`). -/
theorem EquidistantSpacing.IsMaximal.one_le_signature_posCount {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) (hn : 1 ≤ n) :
    1 ≤ Y.signature.posCount := by
  obtain ⟨i, hi⟩ := hY.exists_radius_pos hn
  rw [Y.signature_posCount]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- In any coinciding-center equidistant spacing, at most one class can have radius `0`
(`Y.signature.zeroCount ≤ 1`). -/
theorem EquidistantSpacing.CentersCoincide.signature_zeroCount_le_one {I n : ℕ}
    {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide) : Y.signature.zeroCount ≤ 1 := by
  rw [Y.signature_zeroCount, Y.zeroDimCount_eq_card_radius_eq_zero]
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hab
  have hnorm := Y.norm_center_sub_center_sq hab
  rw [hc a b, sub_self, norm_zero, ha, hb] at hnorm
  norm_num at hnorm

/-- In any coinciding-center equidistant spacing with `3 ≤ I`, every class has positive radius
(`Y.signature.zeroCount = 0`). -/
theorem EquidistantSpacing.CentersCoincide.signature_zeroCount_eq_zero_of_three_le {I n : ℕ}
    {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide) (hI : 3 ≤ I) :
    Y.signature.zeroCount = 0 := by
  rw [Y.signature_zeroCount, Y.zeroDimCount_eq_card_radius_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i _
  rw [hc.radius_eq_sqrt_two_div_two hI i]
  positivity

/-- In any coinciding-center equidistant spacing, either `Y.signature.zeroCount = 0` or
`Y.signature.zeroCount = 1 ∧ I ≤ 2`. -/
theorem EquidistantSpacing.CentersCoincide.signature_zeroCount_eq_zero_or_eq_one_and_le_two
    {I n : ℕ} {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide) :
    Y.signature.zeroCount = 0 ∨ (Y.signature.zeroCount = 1 ∧ I ≤ 2) := by
  by_cases hI : 3 ≤ I
  · exact Or.inl (hc.signature_zeroCount_eq_zero_of_three_le hI)
  · have hle1 := hc.signature_zeroCount_le_one
    omega

/-- Combined signature properties for a coinciding-center maximal equidistant spacing. -/
theorem EquidistantSpacing.IsMaximalCoinciding.signature_properties {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalCoinciding) :
    Y.signature.dimSum = n ∧
      Y.signature.IsFullySorted ∧
      1 ≤ Y.signature.classCount ∧
      (Y.signature.zeroCount = 0 ∨ (Y.signature.zeroCount = 1 ∧ I ≤ 2)) :=
  ⟨hY.1.centersCoincide_iff_signature_dimSum_eq.mp hY.2,
    hY.2.signature_eq_sortedSignature ▸ Y.sortedSignature_isFullySorted,
    Y.signature_classCount.symm ▸ Y.one_le,
    hY.2.signature_zeroCount_eq_zero_or_eq_one_and_le_two⟩

/-- Every non-coinciding maximal equidistant spacing satisfies `3 ≤ Y.signature.classCount`. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.three_le_signature_classCount {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    3 ≤ Y.signature.classCount :=
  Y.signature_classCount.symm ▸ hY.three_le

/-- Every non-coinciding maximal equidistant spacing has at least one positive-radius class
(`1 ≤ Y.signature.posCount`). -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.one_le_signature_posCount {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    1 ≤ Y.signature.posCount := by
  have hI3 := hY.three_le
  have hfin := hY.finrank_centersDirection
  have htot := hY.1.finrank_centersDirection_add_sum_finrank_classDirection
  exact hY.1.one_le_signature_posCount (by omega)

/-- Every non-coinciding maximal equidistant spacing satisfies
`Y.signature.classCount + Y.signature.dimSum = n + 2`. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.signature_classCount_add_dimSum {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    Y.signature.classCount + Y.signature.dimSum = n + 2 := by
  have hI3 := hY.three_le
  have hfin := hY.finrank_centersDirection
  have htot := hY.1.finrank_centersDirection_add_sum_finrank_classDirection
  rw [Y.signature_classCount, Y.signature_dimSum]
  omega

/-- Combined signature properties for a non-coinciding maximal equidistant spacing. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.signature_properties {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    3 ≤ Y.signature.classCount ∧
      1 ≤ Y.signature.posCount ∧
      Y.signature.classCount + Y.signature.dimSum = n + 2 :=
  ⟨hY.three_le_signature_classCount, hY.one_le_signature_posCount,
    hY.signature_classCount_add_dimSum⟩

/-- Proposition 2.7.8: signature properties for any maximal equidistant spacing `Y` in `ℝ^n` with
`1 ≤ n` (`1 ≤ posCount`, `zeroCount + posCount = I`, coinciding-center conditions without the false
`m + k ≥ 2` claim, and non-coinciding conditions). -/
theorem EquidistantSpacing.IsMaximal.signature_properties {I n : ℕ} {Y : EquidistantSpacing I n}
    (hY : Y.IsMaximal) (hn : 1 ≤ n) :
    1 ≤ Y.signature.posCount ∧
      Y.signature.zeroCount + Y.signature.posCount = I ∧
      (Y.CentersCoincide →
        Y.signature.dimSum = n ∧
          1 ≤ Y.signature.classCount ∧
          (I = 2 → Y.signature.zeroCount ≤ 1) ∧
          (3 ≤ I → Y.signature.zeroCount = 0)) ∧
      (¬ Y.CentersCoincide →
        3 ≤ Y.signature.classCount ∧
          Y.signature.classCount + Y.signature.dimSum = n + 2) := by
  refine ⟨hY.one_le_signature_posCount hn, Y.signature_zeroCount_add_posCount, fun hc ↦ ?_,
    fun hnc ↦ ?_⟩
  · have hprop := (EquidistantSpacing.IsMaximalCoinciding.signature_properties ⟨hY, hc⟩)
    exact ⟨hprop.1, hprop.2.2.1, fun _ ↦ hc.signature_zeroCount_le_one,
      hc.signature_zeroCount_eq_zero_of_three_le⟩
  · have hprop := (EquidistantSpacing.IsMaximalNonCoinciding.signature_properties ⟨hY, hnc⟩)
    exact ⟨hprop.1, hprop.2.2⟩

/-- The signature of every coinciding-center maximal equidistant spacing in `(I, n)` belongs to
`maxValidSignaturesEq I n`. -/
theorem EquidistantSpacing.IsMaximalCoinciding.signature_mem_maxValidSignaturesEq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalCoinciding) :
    Y.signature ∈ maxValidSignaturesEq I n := by
  obtain ⟨hdim, hsort, -, hzero⟩ := hY.signature_properties
  exact (mem_maxValidSignaturesEq_iff).mpr
    ⟨hsort, Y.signature_classCount, Y.one_le, hdim, hzero⟩

/-- The signature of every non-coinciding maximal equidistant spacing in `(I, n)` belongs to
`maxValidSignaturesNeq I n`. -/
theorem EquidistantSpacing.IsMaximalNonCoinciding.signature_mem_maxValidSignaturesNeq {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximalNonCoinciding) :
    Y.signature ∈ maxValidSignaturesNeq I n := by
  obtain ⟨hcls, hpos, hsum⟩ := hY.signature_properties
  have hI3 : 3 ≤ I := hY.three_le
  exact (mem_maxValidSignaturesNeq_iff).mpr ⟨hpos, Y.signature_classCount, by omega, hsum⟩

/-- The signature of every maximal equidistant spacing in `(I, n)` belongs to
`validSignatures I n`. -/
theorem EquidistantSpacing.IsMaximal.signature_mem_validSignatures {I n : ℕ}
    {Y : EquidistantSpacing I n} (hY : Y.IsMaximal) :
    Y.signature ∈ validSignatures I n := by
  by_cases hc : Y.CentersCoincide
  · exact maxValidSignaturesEq_subset_validSignatures I n
      (EquidistantSpacing.IsMaximalCoinciding.signature_mem_maxValidSignaturesEq ⟨hY, hc⟩)
  · exact maxValidSignaturesNeq_subset_validSignatures I n
      (EquidistantSpacing.IsMaximalNonCoinciding.signature_mem_maxValidSignaturesNeq ⟨hY, hc⟩)

/-- The signature of every coinciding-center equidistant spacing in `(I, n)` (even without
maximality) belongs to `validSignatures I n`. -/
theorem EquidistantSpacing.CentersCoincide.signature_mem_validSignatures {I n : ℕ}
    {Y : EquidistantSpacing I n} (hc : Y.CentersCoincide) :
    Y.signature ∈ validSignatures I n := by
  refine (mem_validSignatures_iff).mpr ⟨Y.signature_classCount.le, Or.inl ⟨?_, ?_⟩⟩
  · have hle := Y.finrank_centersDirection_add_sum_finrank_classDirection_le
    rw [← Y.signature_dimSum] at hle
    omega
  · simpa only [Y.signature_classCount] using hc.signature_zeroCount_eq_zero_or_eq_one_and_le_two

/-- Counterexample to the claimed `m + k ≥ 2` bound in Proposition 2.7.8(3): the `1`-class
maximal coinciding spacing in `ℝ^1` (`S^0_{1/2}(0)`) has signature `(0, [1])` with
`classCount = 1 < 2`. -/
theorem exists_isMaximalCoinciding_one_one_signature :
    ∃ Y : EquidistantSpacing 1 1,
      Y.IsMaximalCoinciding ∧
      Y.signature.zeroCount = 0 ∧
      Y.signature.posDims = [1] ∧
      Y.signature.classCount = 1 ∧
      Y.signature.classCount < 2 := by
  let s : SpacingSignature := ⟨0, [1], by decide, by decide⟩
  let Y : EquidistantSpacing 1 1 := realizeSignatureEqZero s rfl (by decide) (by decide)
  have hmax : Y.IsMaximalCoinciding :=
    realizeSignatureEqZero_isMaximalCoinciding s rfl (by decide) (by decide)
  have hsig : Y.signature = s := realizeSignatureEqZero_signature s rfl (by decide) (by decide)
  exact ⟨Y, hmax, by simp [hsig, s], by simp [hsig, s], by simp [hsig, s], by simp [hsig, s]⟩

/-- Witness showing maximality is required for `Y.signature ∈ validSignatures I n` when centers do
not coincide: the non-maximal equilateral triangle spacing in `EquidistantSpacing 3 2` has
signature `(3, []) ∉ validSignatures 3 2`. -/
theorem exists_equilateralTriangle_signature_notMem_validSignatures :
    ∃ Y : EquidistantSpacing 3 2,
      ¬ Y.CentersCoincide ∧
      Y.signature.zeroCount = 3 ∧
      Y.signature.posCount = 0 ∧
      Y.signature ∉ validSignatures 3 2 := by
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2]]
  have hr_mem : ∀ _ : Fin 3, (0 : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let Y : EquidistantSpacing 3 2 := constructSpacing (by decide) (fun _ ↦ 0) hr_mem c (fun _ ↦ ⊥)
    (fun i j hij ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        dsimp only [c, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.sub_apply]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
    (fun _ ↦ by simp) (fun _ _ _ ↦ Submodule.isOrtho_bot_left)
    (fun _ ↦ Submodule.isOrtho_bot_left)
  have hfr : ∀ i : Fin 3, Module.finrank ℝ (Y.classDirection i) = 0 := fun i ↦ by
    have hcd : Y.classDirection i = ⊥ := constructSpacing_classDirection _ _ _ _ _ _ _ _ _ i
    rw [hcd, finrank_bot]
  have hnc : ¬ Y.CentersCoincide := fun hc ↦ by
    have h01 := hc 0 1
    have hc0 : Y.center 0 = c 0 := constructSpacing_center _ _ _ _ _ _ _ _ _ 0
    have hc1 : Y.center 1 = c 1 := constructSpacing_center _ _ _ _ _ _ _ _ _ 1
    rw [hc0, hc1] at h01
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
    simp [c] at h0
  have hz : Y.signature.zeroCount = 3 := by
    rw [Y.signature_zeroCount, EquidistantSpacing.zeroDimCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦
        Module.finrank ℝ (Y.classDirection i) = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ ↦ hfr i
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hp : Y.signature.posCount = 0 := by
    have htot := Y.signature_zeroCount_add_posCount
    omega
  refine ⟨Y, hnc, hz, hp, ?_⟩
  rw [mem_validSignatures_iff]
  omega

end Papers.arxiv_2602_18440

end
