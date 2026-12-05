module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.MainPolyLemma
public import Papers.arxiv_2606_15627.StripMarkers

/-!
# Polyhedral Division with Normal Tracking, Oblique Face Shadows, and Package Geometry

Euclidean polyhedral geometry lemmas bridging `MainPolyLemma` and `StripMarkers` to the inductive
constructions of Section 4 in Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary Generating
Sets* (`arXiv:2606.15627`):

1. **Normal-tracked polyhedron division**: `exists_polyhedron_division_with_normals` refines
   `exists_polyhedron_division` (for all `L ≥ 0`) so every piece carries an explicit half-space
   representation whose normals belong to a negation-closed integer set `W`.
2. **Oblique face shadows and shadow division**: `obliqueShadow` and
   `exists_face_shadow_division` decompose a rectangular face `F` modulo the oblique shadows of
   `(n - 1)`-dimensional constant-coordinate polyhedra into at most `2 ^ (W_fin.card * L)`
   `(n - 1)`-dimensional polyhedra with normals in `W_fin`, each containing a dense subset outside
   all shadows.
3. **Extension containment, package normal tracking, and extension dimension**:
   `mem_polyExtension_of_dist_le`, `polyPackage_isNDimLeMHedron_normals`, and
   `polyExtension_isNDimLeMHedron_of_normals`.
4. **Line-face crossing and package coordinate / $\ell^\infty$ bounds**:
   `exists_face_cross_of_mem_rectHull`, `polyPackage_coord_diam_le`, and
   `polyPackage_linf_dist_le_rectHull`.

## Main declarations

- `Papers.arxiv_2606_15627.exists_polyhedron_division_with_normals`: normal-tracked polyhedron
  division for `L ≥ 0`.
- `Papers.arxiv_2606_15627.obliqueShadow`,
  `Papers.arxiv_2606_15627.exists_face_shadow_division`: oblique line-crossing shadows on
  rectangular faces and their normal-tracked polyhedral decomposition.
- `Papers.arxiv_2606_15627.mem_polyExtension_of_dist_le`: Euclidean distance containment in
  `polyExtension`.
- `Papers.arxiv_2606_15627.polyPackage_isNDimLeMHedron_normals`: normal-tracked deduplication
  of `polyPackage` onto `A_fin`.
- `Papers.arxiv_2606_15627.polyExtension_isNDimLeMHedron_of_normals`: dimension and normal
  preservation under bounded outward `polyExtension`.
- `Papers.arxiv_2606_15627.exists_face_cross_of_mem_rectHull`: every lattice line through a
  point of `rectHull R` crosses a coordinate face of `R`.
- `Papers.arxiv_2606_15627.polyPackage_coord_diam_le`,
  `Papers.arxiv_2606_15627.polyPackage_linf_dist_le_rectHull`: coordinate diameter and
  $\ell^\infty$ distance-to-rectangle bounds for `polyPackage`.

## Source correspondence

- `SMLAG.tex` (Section 2.3 and Section 4, lines 301–357 and
  832–960): normal-tracked polyhedron division, oblique face shadows, package normal tracking,
  and rectangle face crossings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Metric Filter Topology Descriptive
open scoped RealInnerProductSpace ENNReal BigOperators

private lemma inner_single_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i (1 : ℝ) x

/-! ### 1. Normal-Tracked Polyhedron Division -/

section NormalDivision

private lemma dense_compl_hyperplane {n : ℕ} (h : HalfSpaceSpec n) : Dense h.hyperplaneᶜ := by
  rw [Metric.dense_iff]
  intro x r hr
  by_contra h_empty
  have hsub : Metric.ball x r ⊆ h.hyperplane := fun y hy ↦ by
    by_contra hyc
    exact h_empty ⟨y, hy, hyc⟩
  have hx_int : x ∈ interior h.hyperplane :=
    interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)
  rw [h.interior_hyperplane] at hx_int
  exact hx_int

private lemma isOpen_and_dense_iInter_fin {X : Type*} [TopologicalSpace X] {q : ℕ}
    (S : Fin q → Set X) (hS : ∀ j : Fin q, IsOpen (S j) ∧ Dense (S j)) :
    IsOpen (⋂ j : Fin q, S j) ∧ Dense (⋂ j : Fin q, S j) := by
  induction q with
  | zero => simp [isOpen_univ, dense_univ]
  | succ q ih =>
    have heq : (⋂ j : Fin (q + 1), S j) =
        (⋂ j : Fin q, S j.castSucc) ∩ S (Fin.last q) := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ']
    rw [heq]
    obtain ⟨ho, hd⟩ := ih (fun j ↦ S j.castSucc) fun j ↦ hS j.castSucc
    exact ⟨ho.inter (hS (Fin.last q)).1, hd.inter_of_isOpen_left (hS (Fin.last q)).2 ho⟩

private lemma dense_iInter_compl_hyperplane {n q : ℕ} (specs : Fin q → HalfSpaceSpec n) :
    Dense (⋂ j : Fin q, (specs j).hyperplaneᶜ) :=
  (isOpen_and_dense_iInter_fin (fun j ↦ (specs j).hyperplaneᶜ) fun j ↦
    ⟨(specs j).isClosed_hyperplane.isOpen_compl, dense_compl_hyperplane (specs j)⟩).2

private lemma mem_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X] {A U : Set X} {x : X}
    (hxA : x ∈ closure A) (hU : IsOpen U) (hxU : x ∈ U) : x ∈ closure (A ∩ U) := by
  rw [_root_.mem_closure_iff] at hxA ⊢
  intro o ho hxo
  obtain ⟨y, ⟨hyo, hyU⟩, hyA⟩ := hxA (o ∩ U) (ho.inter hU) ⟨hxo, hxU⟩
  exact ⟨y, hyo, hyA, hyU⟩

private lemma division_step_with_normals {n p q : ℕ}
    {W : Set (Fin n → ℤ)} (hW_neg : ∀ u ∈ W, -u ∈ W)
    {specsR : Fin p → HalfSpaceSpec n}
    (hR_norm : ∀ j : Fin p, ∃ u ∈ W, (specsR j).normal = intToEuclid u)
    (hR : IsNDimLeMHedron p (polyhedronOfSpecs specsR))
    {specsT : Fin q → HalfSpaceSpec n}
    (hT_norm : ∀ j : Fin q, ∃ u ∈ W, (specsT j).normal = intToEuclid u)
    (_ : IsNDimLeMHedron q (polyhedronOfSpecs specsT)) :
    ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒯.card ≤ 2 ^ q ∧
      (𝒯 : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
      (∀ T ∈ 𝒯, ∃ specsQ : Fin (p + q) → HalfSpaceSpec n,
        T = polyhedronOfSpecs specsQ ∧
        IsNDimLeMHedron (p + q) T ∧
        ∀ j : Fin (p + q), ∃ u ∈ W, (specsQ j).normal = intToEuclid u) ∧
      (⋃ T ∈ 𝒯, T) = closure (polyhedronOfSpecs specsR \ polyhedronOfSpecs specsT) ∧
      (∀ T ∈ 𝒯, T ⊆ polyhedronOfSpecs specsR) ∧
      (∀ T ∈ 𝒯, Disjoint (interior T) (polyhedronOfSpecs specsT)) := by
  classical
  have hR_bd : Bornology.IsBounded (polyhedronOfSpecs specsR) := hR.isBounded
  let pieceSpecs : (Fin q → Bool) → Fin (p + q) → HalfSpaceSpec n := fun ε ↦
    Fin.append specsR (fun j ↦ if ε j then specsT j else (specsT j).neg)
  let piece : (Fin q → Bool) → Set (EuclideanSpace ℝ (Fin n)) := fun ε ↦
    polyhedronOfSpecs (pieceSpecs ε)
  have hpiece_norm : ∀ ε j, ∃ u ∈ W, (pieceSpecs ε j).normal = intToEuclid u := fun ε j ↦ by
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa [pieceSpecs] using hR_norm j₁
    · obtain ⟨u, huW, hu⟩ := hT_norm j₂
      by_cases hεj : ε j₂
      · exact ⟨u, huW, by simp [pieceSpecs, hεj, hu]⟩
      · exact ⟨-u, hW_neg u huW, by simp [pieceSpecs, hεj, hu]⟩
  have hpiece_sub_R : ∀ ε, polyhedronOfSpecs (pieceSpecs ε) ⊆ polyhedronOfSpecs specsR :=
    fun ε x hx ↦ by dsimp only [pieceSpecs] at hx; rw [← polyhedronOfSpecs_inter] at hx; exact hx.1
  have hpiece_eq : ∀ ε, polyhedronOfSpecs (pieceSpecs ε) = polyhedronOfSpecs specsR ∩
      ⋂ j : Fin q, (if ε j then specsT j else (specsT j).neg).toSet := fun ε ↦ by
    dsimp only [pieceSpecs]; rw [← polyhedronOfSpecs_inter, polyhedronOfSpecs_def,
      polyhedronOfSpecs_def]
  let masks : Finset (Fin q → Bool) :=
    Finset.univ.filter fun ε ↦ ε ≠ (fun _ ↦ true) ∧ (interior (piece ε)).Nonempty
  let 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))) := masks.image piece
  refine ⟨𝒯, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 𝒯.card ≤ masks.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin q → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ q := by simp
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨ε₁, _, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨ε₂, _, rfl⟩
    have hε_ne : ε₁ ≠ ε₂ := fun h ↦ hne (congrArg piece h)
    have hex : ∃ j : Fin q, ε₁ j ≠ ε₂ j := by
      by_contra hall; push Not at hall; exact hε_ne (funext hall)
    obtain ⟨j, hj⟩ := hex
    change Disjoint (interior (polyhedronOfSpecs (pieceSpecs ε₁)))
      (interior (polyhedronOfSpecs (pieceSpecs ε₂)))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [hpiece_eq ε₁, interior_inter] at hx₁
    rw [hpiece_eq ε₂, interior_inter] at hx₂
    have h1 : x ∈ interior (if ε₁ j then specsT j else (specsT j).neg).toSet :=
      interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx₁.2
    have h2 : x ∈ (if ε₂ j then specsT j else (specsT j).neg).toSet :=
      mem_iInter.mp (interior_subset hx₂.2) j
    cases hε₁j : ε₁ j <;> cases hε₂j : ε₂ j
    · exact hj (hε₁j.trans hε₂j.symm)
    · simp only [hε₁j, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
        HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
        Set.mem_ofPred_eq] at h1
      simp only [hε₂j, ↓reduceIte, HalfSpaceSpec.mem_toSet] at h2
      linarith
    · simp only [hε₁j, ↓reduceIte, HalfSpaceSpec.interior_toSet, Set.mem_ofPred_eq] at h1
      simp only [hε₂j, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.mem_neg_toSet] at h2
      linarith
    · exact hj (hε₁j.trans hε₂j.symm)
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
    have hint : (interior (piece ε)).Nonempty := (Finset.mem_filter.mp hε).2.2
    refine ⟨pieceSpecs ε, rfl, ?_, hpiece_norm ε⟩
    exact isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_iff.mpr
      ⟨hint.mono interior_subset, hR_bd.subset (hpiece_sub_R ε), pieceSpecs ε, rfl⟩, hint⟩
  · refine Subset.antisymm ?_ ?_
    · rw [Set.iUnion₂_subset_iff]
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
      have hne_true : ε ≠ (fun _ ↦ true) := (Finset.mem_filter.mp hε).2.1
      have hint : (interior (piece ε)).Nonempty := (Finset.mem_filter.mp hε).2.2
      have hNDim : IsNDimLeMHedron (p + q) (piece ε) :=
        isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_iff.mpr
          ⟨hint.mono interior_subset, hR_bd.subset (hpiece_sub_R ε), pieceSpecs ε, rfl⟩, hint⟩
      rw [← hNDim.closure_interior_eq]
      apply closure_mono
      intro x hx
      refine ⟨hpiece_sub_R ε (interior_subset hx), ?_⟩
      have hex : ∃ j : Fin q, ε j = false := by
        by_contra hall; push Not at hall
        exact hne_true (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
      obtain ⟨j, hj⟩ := hex
      change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε)) at hx
      rw [hpiece_eq ε, interior_inter] at hx
      have hxi : x ∈ interior (if ε j then specsT j else (specsT j).neg).toSet :=
        interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx.2
      simp only [hj, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
        HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
        Set.mem_ofPred_eq] at hxi
      intro hxT₀; linarith [mem_polyhedronOfSpecs.mp hxT₀ j]
    · let U : Set (EuclideanSpace ℝ (Fin n)) :=
        interior (polyhedronOfSpecs specsR) ∩ (polyhedronOfSpecs specsT)ᶜ
      let D : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j : Fin q, (specsT j).hyperplaneᶜ
      have hU_open : IsOpen U :=
        isOpen_interior.inter (isClosed_polyhedronOfSpecs specsT).isOpen_compl
      have hD_dense : Dense D := dense_iInter_compl_hyperplane specsT
      have hUD_sub : U ∩ D ⊆ ⋃ T ∈ 𝒯, T := by
        rintro x ⟨⟨hxR, hxnotT⟩, hxD⟩
        have hxnotT' : ∃ j₀ : Fin q, 0 < ⟪x - (specsT j₀).point, (specsT j₀).normal⟫ := by
          by_contra hall; push Not at hall
          exact hxnotT (mem_polyhedronOfSpecs.mpr hall)
        let ε : Fin q → Bool := fun j ↦ decide (⟪x - (specsT j).point, (specsT j).normal⟫ < 0)
        have hε_ne : ε ≠ (fun _ ↦ true) := by
          obtain ⟨j₀, hj₀⟩ := hxnotT'
          intro hEq
          have := congrFun hEq j₀
          simp only [ε, decide_eq_true_eq] at this
          linarith
        have hx_int : x ∈ interior (piece ε) := by
          change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε))
          dsimp only [pieceSpecs]
          rw [← polyhedronOfSpecs_inter, interior_inter, interior_polyhedronOfSpecs]
          refine ⟨by simpa [interior_polyhedronOfSpecs] using hxR, ?_⟩
          rw [interior_polyhedronOfSpecs]
          intro j
          have hne0 : ⟪x - (specsT j).point, (specsT j).normal⟫ ≠ 0 := by
            simpa [D, HalfSpaceSpec.mem_hyperplane] using mem_iInter.mp hxD j
          by_cases hlt : ⟪x - (specsT j).point, (specsT j).normal⟫ < 0
          · simp [ε, hlt]
          · have hgt : 0 < ⟪x - (specsT j).point, (specsT j).normal⟫ :=
              lt_of_le_of_ne (not_lt.mp hlt) hne0.symm
            simpa [ε, hlt, HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal,
              inner_neg_right, neg_neg] using hgt
        have hε_mask : ε ∈ masks := Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hε_ne, ⟨x, hx_int⟩⟩
        exact Set.mem_biUnion (Finset.mem_image_of_mem piece hε_mask) (interior_subset hx_int)
      have hU_clos : IsClosed (⋃ T ∈ 𝒯, T) :=
        𝒯.finite_toSet.isClosed_biUnion fun T hT ↦ by
          rcases Finset.mem_image.mp hT with ⟨ε, _, rfl⟩
          exact isClosed_polyhedronOfSpecs _
      have hU_sub_clos : U ⊆ ⋃ T ∈ 𝒯, T := fun x hxU ↦ by
        rw [← hU_clos.closure_eq, Metric.mem_closure_iff]
        intro r hr
        obtain ⟨y, hy⟩ := hD_dense.inter_open_nonempty (U ∩ Metric.ball x r)
          (hU_open.inter Metric.isOpen_ball) ⟨x, hxU, Metric.mem_ball_self hr⟩
        exact ⟨y, hUD_sub ⟨hy.1.1, hy.2⟩, by simpa [Metric.mem_ball, dist_comm] using hy.1.2⟩
      have hdiff_sub : polyhedronOfSpecs specsR \ polyhedronOfSpecs specsT ⊆ closure U := by
        rintro x ⟨hxR, hxnotT⟩
        rw [← hR.closure_interior_eq] at hxR
        exact mem_closure_inter_of_isOpen hxR
          (isClosed_polyhedronOfSpecs specsT).isOpen_compl hxnotT
      exact closure_minimal (hdiff_sub.trans (closure_minimal hU_sub_clos hU_clos)) hU_clos
  · intro T hT; rcases Finset.mem_image.mp hT with ⟨ε, _, rfl⟩; exact hpiece_sub_R ε
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨ε, hε, rfl⟩
    have hne_true : ε ≠ (fun _ ↦ true) := (Finset.mem_filter.mp hε).2.1
    have hex : ∃ j : Fin q, ε j = false := by
      by_contra hall; push Not at hall
      exact hne_true (funext fun j ↦ Bool.eq_true_of_not_eq_false (hall j))
    obtain ⟨j, hj⟩ := hex
    rw [Set.disjoint_left]
    intro x hx hxT₀
    change x ∈ interior (polyhedronOfSpecs (pieceSpecs ε)) at hx
    rw [hpiece_eq ε, interior_inter] at hx
    have hxi : x ∈ interior (if ε j then specsT j else (specsT j).neg).toSet :=
      interior_mono (fun y hy ↦ mem_iInter.mp hy j) hx.2
    simp only [hj, Bool.false_eq_true, ↓reduceIte, HalfSpaceSpec.interior_toSet,
      HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, inner_neg_right, Left.neg_neg_iff,
      Set.mem_ofPred_eq] at hxi
    linarith [mem_polyhedronOfSpecs.mp hxT₀ j]

/-- **Normal-tracked polyhedron division lemma**: for `n ≥ 1`, `L, p, q ≥ 0`, a negation-closed
set `W ⊆ ℤ^n`, an `n`-dimensional `≤ p`-hedron `R` defined by `specsR` with normals in `W`, and
`L` `n`-dimensional `≤ q`-hedra defined by `specsS ℓ` with normals in `W`, there exists a finite
collection `𝒯` of at most `2 ^ (q * L)` pairwise interior-disjoint `n`-dimensional
`≤ (p + q * L)`-hedra, each represented by `p + q * L` half-spaces with normals in `W`, whose
union equals `closure (R \ ⋃ ℓ, S ℓ)`. -/
theorem exists_polyhedron_division_with_normals {n L p q : ℕ} (_ : 1 ≤ n)
    {W : Set (Fin n → ℤ)} (hW_neg : ∀ u ∈ W, -u ∈ W)
    {specsR : Fin p → HalfSpaceSpec n}
    (hR_norm : ∀ j : Fin p, ∃ u ∈ W, (specsR j).normal = intToEuclid u)
    (hR : IsNDimLeMHedron p (polyhedronOfSpecs specsR))
    {specsS : Fin L → Fin q → HalfSpaceSpec n}
    (hS_norm : ∀ (ℓ : Fin L) (j : Fin q), ∃ u ∈ W, (specsS ℓ j).normal = intToEuclid u)
    (hS : ∀ ℓ : Fin L, IsNDimLeMHedron q (polyhedronOfSpecs (specsS ℓ))) :
    ∃ 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒯.card ≤ 2 ^ (q * L) ∧
      (𝒯 : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
      (∀ T ∈ 𝒯, ∃ specsT : Fin (p + q * L) → HalfSpaceSpec n,
        T = polyhedronOfSpecs specsT ∧
        IsNDimLeMHedron (p + q * L) T ∧
        ∀ j : Fin (p + q * L), ∃ u ∈ W, (specsT j).normal = intToEuclid u) ∧
      (⋃ T ∈ 𝒯, T) =
        closure (polyhedronOfSpecs specsR \ ⋃ ℓ : Fin L, polyhedronOfSpecs (specsS ℓ)) ∧
      (∀ T ∈ 𝒯, T ⊆ polyhedronOfSpecs specsR) ∧
      (∀ T ∈ 𝒯, Disjoint (interior T) (⋃ ℓ : Fin L, polyhedronOfSpecs (specsS ℓ))) := by
  classical
  induction L with
  | zero =>
    refine ⟨{polyhedronOfSpecs specsR}, by simp, by simp, ?_, ?_, ?_, by simp⟩
    · intro T hT
      rw [Finset.mem_singleton.mp hT]
      let specsT : Fin (p + q * 0) → HalfSpaceSpec n := fun j ↦ specsR (j.cast (by omega))
      have hEq : polyhedronOfSpecs specsR = polyhedronOfSpecs specsT := by
        ext x; simp only [mem_polyhedronOfSpecs, specsT]
        exact ⟨fun hx j ↦ hx _, fun hx j ↦ by simpa using hx (j.cast (by omega))⟩
      refine ⟨specsT, hEq, ?_, fun j ↦ hR_norm (j.cast (by omega))⟩
      simpa [Nat.add_zero] using hR
    · simp [hR.isClosed.closure_eq]
    · intro T hT; simp [Finset.mem_singleton.mp hT]
  | succ L ih =>
    let specsS' : Fin L → Fin q → HalfSpaceSpec n := fun ℓ ↦ specsS ℓ.castSucc
    let T₀ : Set (EuclideanSpace ℝ (Fin n)) := polyhedronOfSpecs (specsS (Fin.last L))
    obtain ⟨𝒯', hcard', hdisj', hspecs', hunion', hsub', hdisjS'⟩ :=
      ih (fun ℓ j ↦ hS_norm ℓ.castSucc j) (fun ℓ ↦ hS ℓ.castSucc)
    have hsplit : ∀ P ∈ 𝒯', ∃ 𝒯_P : Finset (Set (EuclideanSpace ℝ (Fin n))),
        𝒯_P.card ≤ 2 ^ q ∧
        (𝒯_P : Set (Set (EuclideanSpace ℝ (Fin n)))).PairwiseDisjoint interior ∧
        (∀ Q ∈ 𝒯_P, ∃ specsQ : Fin (p + q * L + q) → HalfSpaceSpec n,
          Q = polyhedronOfSpecs specsQ ∧
          IsNDimLeMHedron (p + q * L + q) Q ∧
          ∀ j : Fin (p + q * L + q), ∃ u ∈ W, (specsQ j).normal = intToEuclid u) ∧
        (⋃ Q ∈ 𝒯_P, Q) = closure (P \ T₀) ∧
        (∀ Q ∈ 𝒯_P, Q ⊆ P) ∧
        (∀ Q ∈ 𝒯_P, Disjoint (interior Q) T₀) := by
      intro P hP
      obtain ⟨specsP, rfl, hP_ndim, hP_norm⟩ := hspecs' P hP
      exact division_step_with_normals hW_neg hP_norm hP_ndim
        (hS_norm (Fin.last L)) (hS (Fin.last L))
    choose 𝒯_P hP_card hP_disj hP_specs hP_union hP_sub hP_disjT₀ using hsplit
    let 𝒯 : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
      𝒯'.biUnion fun P ↦ if hP : P ∈ 𝒯' then 𝒯_P P hP else ∅
    have hmem_𝒯 : ∀ Q, Q ∈ 𝒯 ↔ ∃ P, ∃ hP : P ∈ 𝒯', Q ∈ 𝒯_P P hP := fun Q ↦ by
      simp only [𝒯, Finset.mem_biUnion]
      constructor
      · rintro ⟨P, hP, hQ⟩; simp only [hP, dite_true] at hQ; exact ⟨P, hP, hQ⟩
      · rintro ⟨P, hP, hQ⟩; exact ⟨P, hP, by simpa only [hP, dite_true] using hQ⟩
    have hunion_S : (⋃ ℓ : Fin (L + 1), polyhedronOfSpecs (specsS ℓ)) =
        (⋃ ℓ : Fin L, polyhedronOfSpecs (specsS' ℓ)) ∪ T₀ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ', specsS', T₀]
    refine ⟨𝒯, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc 𝒯.card ≤ ∑ P ∈ 𝒯', (if hP : P ∈ 𝒯' then 𝒯_P P hP else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ 𝒯', 2 ^ q := Finset.sum_le_sum fun P hP ↦ by
            simp only [hP, dite_true]; exact hP_card P hP
        _ = 𝒯'.card * 2 ^ q := by simp
        _ ≤ 2 ^ (q * L) * 2 ^ q := Nat.mul_le_mul_right _ hcard'
        _ = 2 ^ (q * (L + 1)) := by rw [← pow_add, mul_add, mul_one]
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      obtain ⟨P₁, hP₁, hQ₁P⟩ := (hmem_𝒯 Q₁).mp hQ₁
      obtain ⟨P₂, hP₂, hQ₂P⟩ := (hmem_𝒯 Q₂).mp hQ₂
      by_cases hPeq : P₁ = P₂
      · subst hPeq; exact hP_disj P₁ hP₁ hQ₁P hQ₂P hne
      · exact (hdisj' hP₁ hP₂ hPeq).mono (interior_mono (hP_sub P₁ hP₁ Q₁ hQ₁P))
          (interior_mono (hP_sub P₂ hP₂ Q₂ hQ₂P))
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      obtain ⟨specsQ, rfl, hQ_ndim, hQ_norm⟩ := hP_specs P hP Q hQP
      let specsQ' : Fin (p + q * (L + 1)) → HalfSpaceSpec n :=
        fun j ↦ specsQ (j.cast (by ring))
      have hEq : polyhedronOfSpecs specsQ = polyhedronOfSpecs specsQ' := by
        ext x; simp only [mem_polyhedronOfSpecs, specsQ']
        refine ⟨fun hx j ↦ hx _, fun hx j ↦ ?_⟩
        have hj_eq : j = (j.cast (by ring : p + q * L + q = p + q * (L + 1))).cast
            (by ring : p + q * (L + 1) = p + q * L + q) := Fin.ext rfl
        rw [hj_eq]
        exact hx (j.cast (by ring))
      have hQ'_ndim : IsNDimLeMHedron (p + q * (L + 1)) (polyhedronOfSpecs specsQ) := by
        have hmul : p + q * (L + 1) = p + q * L + q := by ring
        rw [hmul]; exact hQ_ndim
      exact ⟨specsQ', hEq, hQ'_ndim, fun j ↦ hQ_norm (j.cast (by ring))⟩
    · have h𝒯_clos : IsClosed (⋃ Q ∈ 𝒯, Q) :=
        𝒯.finite_toSet.isClosed_biUnion fun Q hQ ↦ by
          obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
          obtain ⟨_, rfl, hQ_ndim, _⟩ := hP_specs P hP Q hQP
          exact hQ_ndim.isClosed
      refine Subset.antisymm ?_ ?_
      · rw [Set.iUnion₂_subset_iff]
        intro Q hQ
        obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
        have hQ_sub : Q ⊆ closure (P \ T₀) := by
          rw [← hP_union P hP]; exact fun _ hx ↦ Set.mem_biUnion hQP hx
        have hP_sdiff : P \ T₀ ⊆
            closure (polyhedronOfSpecs specsR \ (⋃ ℓ : Fin L, polyhedronOfSpecs (specsS' ℓ)) ∩
              T₀ᶜ) := by
          rintro x ⟨hxP, hxnotT₀⟩
          have hx_clos : x ∈ closure (polyhedronOfSpecs specsR \
              ⋃ ℓ : Fin L, polyhedronOfSpecs (specsS' ℓ)) := by
            rw [← hunion']; exact Set.mem_biUnion hP hxP
          exact mem_closure_inter_of_isOpen hx_clos
            (hS (Fin.last L)).isClosed.isOpen_compl hxnotT₀
        have h_eq : polyhedronOfSpecs specsR \ (⋃ ℓ : Fin L, polyhedronOfSpecs (specsS' ℓ)) ∩
            T₀ᶜ = polyhedronOfSpecs specsR \ ⋃ ℓ : Fin (L + 1), polyhedronOfSpecs (specsS ℓ) := by
          rw [hunion_S]; ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
            Set.mem_union]; tauto
        rw [h_eq] at hP_sdiff
        exact hQ_sub.trans (closure_minimal hP_sdiff isClosed_closure)
      · apply closure_minimal _ h𝒯_clos
        rintro x ⟨hxR, hxnotS⟩
        rw [hunion_S, Set.mem_union, not_or] at hxnotS
        have hx_clos : x ∈ closure (polyhedronOfSpecs specsR \
            ⋃ ℓ : Fin L, polyhedronOfSpecs (specsS' ℓ)) := subset_closure ⟨hxR, hxnotS.1⟩
        rw [← hunion'] at hx_clos
        obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hx_clos
        have hx_P_clos : x ∈ closure (P \ T₀) := subset_closure ⟨hxP, hxnotS.2⟩
        rw [← hP_union P hP] at hx_P_clos
        obtain ⟨Q, hQP, hxQ⟩ := Set.mem_iUnion₂.mp hx_P_clos
        exact Set.mem_biUnion ((hmem_𝒯 Q).mpr ⟨P, hP, hQP⟩) hxQ
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      exact (hP_sub P hP Q hQP).trans (hsub' P hP)
    · intro Q hQ
      obtain ⟨P, hP, hQP⟩ := (hmem_𝒯 Q).mp hQ
      rw [hunion_S, Set.disjoint_union_right]
      exact ⟨(hdisjS' P hP).mono_left (interior_mono (hP_sub P hP Q hQP)), hP_disjT₀ P hP Q hQP⟩

end NormalDivision

/-! ### 2. Oblique Face Shadows and Face Shadow Division -/

section ObliqueFaceShadows

/-- The oblique shadow on a face `F` cast by `B` along the integer direction `v`: the set of
points `x ∈ F` whose line `x + ℝ • intToEuclid v` intersects `B`. -/
def obliqueShadow {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (v : Fin n → ℤ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ F | Crosses B (intToEuclid v) x}

lemma obliqueShadow_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (v : Fin n → ℤ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    obliqueShadow F v B = {x ∈ F | Crosses B (intToEuclid v) x} := by
  unfold obliqueShadow; rfl

@[simp, grind =] lemma mem_obliqueShadow_iff {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {v : Fin n → ℤ} {B : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ obliqueShadow F v B ↔ x ∈ F ∧ Crosses B (intToEuclid v) x := Iff.rfl

private def projCoord {d : ℕ} (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ x (i.succAbove j))

private def liftCoord {d : ℕ} (i : Fin (d + 1)) (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (i.insertNth c (fun j : Fin d ↦ y j))

private def liftLin {d : ℕ} (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := WithLp.toLp 2 (i.insertNth (0 : ℝ) (fun j : Fin d ↦ y j))
  map_add' _ _ := by
    ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp
  map_smul' _ _ := by
    ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp

private def projVec {d : ℕ} (i : Fin (d + 1)) (w : Fin (d + 1) → ℤ) : Fin d → ℤ :=
  fun j : Fin d ↦ w (i.succAbove j)

@[simp] private lemma projCoord_apply {d : ℕ} (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    projCoord i x j = x (i.succAbove j) := rfl

@[simp] private lemma liftCoord_apply_same {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    liftCoord i c y i = c := by
  simp [liftCoord]

@[simp] private lemma liftCoord_apply_succAbove {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    liftCoord i c y (i.succAbove j) = y j := by
  simp [liftCoord]

@[simp] private lemma projCoord_liftCoord {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    projCoord i (liftCoord i c y) = y := by
  ext j; simp

private lemma liftCoord_projCoord {d : ℕ} (i : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin (d + 1))} {c : ℝ} (hx : x i = c) :
    liftCoord i c (projCoord i x) = x := by
  ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp [hx]

private lemma continuous_liftCoord {d : ℕ} (i : Fin (d + 1)) (c : ℝ) :
    Continuous (liftCoord i c) := by
  have heq : liftCoord i c = (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm ∘
      fun y : EuclideanSpace ℝ (Fin d) ↦ i.insertNth c (fun j : Fin d ↦ y j) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simpa using continuous_const
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j

private lemma liftLin_injective {d : ℕ} (i : Fin (d + 1)) :
    Function.Injective (liftLin i) := by
  intro y₁ y₂ h
  ext j
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (i.succAbove j)) h
  simpa [liftLin] using h1

private lemma liftCoord_sub_liftCoord {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    liftCoord i c y₁ - liftCoord i c y₂ = liftLin i (y₁ - y₂) := by
  ext k; refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp [liftLin]

private lemma finrank_vectorSpan_liftCoord_image {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (vectorSpan ℝ (liftCoord i c '' S)) =
      Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (liftCoord i c '' S) = (vectorSpan ℝ S).map (liftLin i) := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1; ext z
    simp only [Set.mem_image, Set.mem_vsub]
    constructor
    · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨y₁ -ᵥ y₂, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, (liftCoord_sub_liftCoord i c y₁ y₂).symm⟩
    · rintro ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨liftCoord i c y₁, ⟨y₁, hy₁, rfl⟩, liftCoord i c y₂, ⟨y₂, hy₂, rfl⟩,
        liftCoord_sub_liftCoord i c y₁ y₂⟩
  rw [hmap]
  exact ((vectorSpan ℝ S).equivMapOfInjective (liftLin i) (liftLin_injective i)).finrank_eq.symm

private lemma inner_intToEuclid_split {d : ℕ} (i : Fin (d + 1))
    (z : EuclideanSpace ℝ (Fin (d + 1))) (w : Fin (d + 1) → ℤ) :
    ⟪z, intToEuclid w⟫ =
      z i * (w i : ℝ) + ⟪projCoord i z, intToEuclid (projVec i w)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, intToEuclid_apply]
  rw [Fin.sum_univ_succAbove _ i, mul_comm (w i : ℝ) (z i)]
  congr 1

private lemma projVec_neg {d : ℕ} (i : Fin (d + 1)) (w : Fin (d + 1) → ℤ) :
    projVec i (-w) = -projVec i w := by
  ext j; simp [projVec]

private lemma projVec_stdBasisVec_succAbove {d : ℕ} (i : Fin (d + 1)) (j : Fin d) :
    projVec i (Combinatorics.Grid.stdBasisVec (d + 1) (i.succAbove j)) =
      Combinatorics.Grid.stdBasisVec d j := by
  ext j'
  simp only [projVec, Combinatorics.Grid.stdBasisVec_apply]
  by_cases h : j' = j
  · subst h; simp
  · have h' : i.succAbove j' ≠ i.succAbove j := fun heq ↦ h ((Fin.succAbove_right_inj).mp heq)
    simp [h, h']

private noncomputable def rectBoxSpecs {d : ℕ} (R₀ : Combinatorics.Grid.GenIntRect d) :
    Fin (d + d) → HalfSpaceSpec d :=
  Fin.append
    (fun j : Fin d ↦
      { point := (R₀.upper j : ℝ) • EuclideanSpace.single j (1 : ℝ)
        normal := intToEuclid (Combinatorics.Grid.stdBasisVec d j)
        normal_ne := by rw [intToEuclid_stdBasisVec]; simp })
    (fun j : Fin d ↦
      { point := (R₀.lower j : ℝ) • EuclideanSpace.single j (1 : ℝ)
        normal := intToEuclid (-Combinatorics.Grid.stdBasisVec d j)
        normal_ne := by rw [intToEuclid_neg, intToEuclid_stdBasisVec]; simp })

private lemma rectHull_eq_polyhedronOfSpecs_rectBoxSpecs {d : ℕ}
    (R₀ : Combinatorics.Grid.GenIntRect d) :
    rectHull R₀ = polyhedronOfSpecs (rectBoxSpecs R₀) := by
  ext y
  simp only [rectBoxSpecs, mem_rectHull_iff, mem_polyhedronOfSpecs, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right, intToEuclid_neg, intToEuclid_stdBasisVec,
    inner_sub_left, inner_neg_right, inner_single_one, real_inner_smul_left,
    PiLp.single_eq_same, mul_one, sub_nonpos]
  exact ⟨fun hy ↦ ⟨fun j ↦ (hy j).2, fun j ↦ neg_le_neg_iff.mpr (hy j).1⟩,
    fun ⟨h1, h2⟩ j ↦ ⟨neg_le_neg_iff.mp (h2 j), h1 j⟩⟩

private lemma isNDimLeMHedron_rectBoxSpecs {d : ℕ}
    {R₀ : Combinatorics.Grid.GenIntRect d} (hR₀ : R₀.IsNondegen) :
    IsNDimLeMHedron (d + d) (polyhedronOfSpecs (rectBoxSpecs R₀)) := by
  rw [← rectHull_eq_polyhedronOfSpecs_rectBoxSpecs R₀, ← two_mul]
  exact isNDimLeMHedron_rectHull hR₀

private lemma rectBoxSpecs_normal_mem {d : ℕ} (R₀ : Combinatorics.Grid.GenIntRect d)
    {W_proj : Finset (Fin d → ℤ)} (hW_proj_neg : ∀ u ∈ W_proj, -u ∈ W_proj)
    (hW_proj_basis : ∀ j : Fin d, Combinatorics.Grid.stdBasisVec d j ∈ W_proj)
    (r : Fin (d + d)) :
    ∃ u ∈ W_proj, (rectBoxSpecs R₀ r).normal = intToEuclid u :=
  Fin.addCases
    (fun j ↦ ⟨Combinatorics.Grid.stdBasisVec d j, hW_proj_basis j, by
      simp [rectBoxSpecs]⟩)
    (fun j ↦ ⟨-Combinatorics.Grid.stdBasisVec d j, hW_proj_neg _ (hW_proj_basis j), by
      simp only [rectBoxSpecs, Fin.append_right, intToEuclid_neg, intToEuclid_stdBasisVec]⟩)
    r

private lemma shadow_proj_dedup_specs {d m_B : ℕ} (hd : 1 ≤ d)
    (R₀ : Combinatorics.Grid.GenIntRect d)
    (i : Fin (d + 1)) (c c_B : ℝ)
    {v : Fin (d + 1) → ℤ}
    {W_fin : Finset (Fin (d + 1) → ℤ)}
    {W_proj : Finset (Fin d → ℤ)} (hW_proj_0 : (0 : Fin d → ℤ) ∉ W_proj)
    (hW_proj_neg : ∀ u ∈ W_proj, -u ∈ W_proj)
    (hW_proj_basis : ∀ j : Fin d, Combinatorics.Grid.stdBasisVec d j ∈ W_proj)
    (hW_proj_mem : ∀ w ∈ W_fin, projVec i w ≠ 0 → projVec i w ∈ W_proj)
    (specs_B : Fin m_B → HalfSpaceSpec (d + 1))
    (hB_norm : ∀ r : Fin m_B, ∃ u ∈ W_fin, (specs_B r).normal = intToEuclid u)
    (S₀ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₀_char : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∈ S₀ ↔ y ∈ rectHull R₀ ∧ liftCoord i c y + ((c_B - c) / (v i : ℝ)) • intToEuclid v ∈
        polyhedronOfSpecs specs_B)
    (hint : (interior S₀).Nonempty) :
    IsNDimLeMHedron W_proj.card S₀ ∧
      ∃ specs_out : Fin W_proj.card → HalfSpaceSpec d,
        S₀ = polyhedronOfSpecs specs_out ∧
        ∀ r : Fin W_proj.card, ∃ u ∈ W_proj, (specs_out r).normal = intToEuclid u := by
  classical
  let a_B : ℝ := (c_B - c) / (v i : ℝ)
  let p_shift : Fin m_B → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun r ↦ (specs_B r).point - a_B • intToEuclid v
  let w_of : Fin m_B → Fin (d + 1) → ℤ := fun r ↦ (hB_norm r).choose
  have hw_of : ∀ r, w_of r ∈ W_fin ∧ (specs_B r).normal = intToEuclid (w_of r) :=
    fun r ↦ (hB_norm r).choose_spec
  let α : Fin m_B → ℝ := fun r ↦ (c - p_shift r i) * (w_of r i : ℝ)
  have hmem_S₀ : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ S₀ ↔
      y ∈ rectHull R₀ ∧ ∀ r : Fin m_B, α r + ⟪y - projCoord i (p_shift r),
        intToEuclid (projVec i (w_of r))⟫ ≤ 0 := fun y ↦ by
    rw [hS₀_char y, mem_polyhedronOfSpecs]
    refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
    have hproj_sub : projCoord i (liftCoord i c y - p_shift r) = y - projCoord i (p_shift r) := by
      ext j; simp
    rw [(hw_of r).2, show liftCoord i c y + a_B • intToEuclid v - (specs_B r).point =
      liftCoord i c y - p_shift r by simp only [p_shift]; abel, inner_intToEuclid_split i,
      PiLp.sub_apply, liftCoord_apply_same, hproj_sub]
  obtain ⟨y₀, hy₀_int⟩ := hint
  have hy₀_mem := (hmem_S₀ y₀).mp (interior_subset hy₀_int)
  let fallbackSpec : HalfSpaceSpec d := rectBoxSpecs R₀ ⟨0, by omega⟩
  let liftHalf : Fin m_B → HalfSpaceSpec d := fun r ↦
    if hu : projVec i (w_of r) = 0 then fallbackSpec else
      let u := projVec i (w_of r)
      { point := projCoord i (p_shift r) - (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u
        normal := intToEuclid u
        normal_ne := fun h0 ↦ hu (intToEuclid_eq_zero_iff.mp h0) }
  have hS₀_eq_poly : S₀ = polyhedronOfSpecs (Fin.append (rectBoxSpecs R₀) liftHalf) := by
    ext y
    rw [hmem_S₀ y, rectHull_eq_polyhedronOfSpecs_rectBoxSpecs R₀,
      ← polyhedronOfSpecs_inter (rectBoxSpecs R₀) liftHalf, Set.mem_inter_iff]
    refine and_congr_right fun hyF₀ ↦ ?_
    rw [mem_polyhedronOfSpecs]
    constructor
    · intro hall r
      by_cases hu : projVec i (w_of r) = 0
      · simp only [liftHalf, hu, dite_true, fallbackSpec]
        exact mem_polyhedronOfSpecs.mp hyF₀ ⟨0, by omega⟩
      · simp only [liftHalf, hu, dite_false]
        let u := projVec i (w_of r)
        have hu_norm_ne : ‖intToEuclid u‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ hu (intToEuclid_eq_zero_iff.mp h0))
        have hcalc : ⟪y - (projCoord i (p_shift r) -
            (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u), intToEuclid u⟫ =
            α r + ⟪y - projCoord i (p_shift r), intToEuclid u⟫ := by
          rw [show y - (projCoord i (p_shift r) - (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u) =
            (y - projCoord i (p_shift r)) + (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u by abel,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hu_norm_ne, add_comm]
        rw [hcalc]
        exact hall r
    · intro hall r
      by_cases hu : projVec i (w_of r) = 0
      · have := hy₀_mem.2 r
        simpa [hu] using this
      · have hr := hall r
        simp only [liftHalf, hu, dite_false] at hr
        let u := projVec i (w_of r)
        have hu_norm_ne : ‖intToEuclid u‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ hu (intToEuclid_eq_zero_iff.mp h0))
        have hcalc : ⟪y - (projCoord i (p_shift r) -
            (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u), intToEuclid u⟫ =
            α r + ⟪y - projCoord i (p_shift r), intToEuclid u⟫ := by
          rw [show y - (projCoord i (p_shift r) - (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u) =
            (y - projCoord i (p_shift r)) + (α r / ‖intToEuclid u‖ ^ 2) • intToEuclid u by abel,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hu_norm_ne, add_comm]
        rwa [hcalc] at hr
  have hall_norm : ∀ k : Fin (d + d + m_B),
      ∃ u ∈ W_proj, (Fin.append (rectBoxSpecs R₀) liftHalf k).normal = intToEuclid u := by
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_)
    · simpa only [Fin.append_left] using rectBoxSpecs_normal_mem R₀ hW_proj_neg hW_proj_basis r₁
    · by_cases hu : projVec i (w_of r₂) = 0
      · simp only [Fin.append_right, liftHalf, hu, dite_true, fallbackSpec]
        exact rectBoxSpecs_normal_mem R₀ hW_proj_neg hW_proj_basis ⟨0, by omega⟩
      · simp only [Fin.append_right, liftHalf, hu, dite_false]
        exact ⟨projVec i (w_of r₂), hW_proj_mem (w_of r₂) (hw_of r₂).1 hu, rfl⟩
  have hW_proj_ne : W_proj.Nonempty := ⟨Combinatorics.Grid.stdBasisVec d ⟨0, hd⟩, hW_proj_basis _⟩
  have hS₀_bd : Bornology.IsBounded S₀ :=
    (isCompact_rectHull R₀).isBounded.subset fun y hy ↦ ((hmem_S₀ y).mp hy).1
  have hS₀_ndim : Module.finrank ℝ (vectorSpan ℝ S₀) = d :=
    (isNDimLeMHedron_iff.mp (isNDimLeMHedron_iff_nonempty_interior_aux.mpr ⟨isLeMHedron_iff.mpr
      ⟨⟨y₀, interior_subset hy₀_int⟩, hS₀_bd, Fin.append (rectBoxSpecs R₀) liftHalf, hS₀_eq_poly⟩,
      ⟨y₀, hy₀_int⟩⟩)).2
  have hint_poly :
      (interior (polyhedronOfSpecs (Fin.append (rectBoxSpecs R₀) liftHalf))).Nonempty := by
    rw [← hS₀_eq_poly]; exact ⟨y₀, hy₀_int⟩
  have hbd_poly : Bornology.IsBounded (polyhedronOfSpecs (Fin.append (rectBoxSpecs R₀) liftHalf)) :=
    by rw [← hS₀_eq_poly]; exact hS₀_bd
  have hndim_poly : Module.finrank ℝ
      (vectorSpan ℝ (polyhedronOfSpecs (Fin.append (rectBoxSpecs R₀) liftHalf))) = d := by
    rw [← hS₀_eq_poly]; exact hS₀_ndim
  obtain ⟨hndim_dedup, specs_dedup, hEq_dedup, hnorm_dedup⟩ :=
    isNDimLeMHedron_of_normals_subset hW_proj_ne hW_proj_0 hall_norm
      (hint_poly.mono interior_subset) hbd_poly hndim_poly
  refine ⟨?_, specs_dedup, hS₀_eq_poly.trans hEq_dedup, hnorm_dedup⟩
  rw [hS₀_eq_poly]; exact hndim_dedup

private lemma lift_polyhedron_piece {d m₀ : ℕ}
    (R : Combinatorics.Grid.GenIntRect (d + 1))
    (i : Fin (d + 1)) (c : ℝ)
    {W_fin : Finset (Fin (d + 1) → ℤ)} (hW_neg : ∀ u ∈ W_fin, -u ∈ W_fin)
    (hW_basis : ∀ k : Fin (d + 1), Combinatorics.Grid.stdBasisVec (d + 1) k ∈ W_fin)
    {W_proj : Finset (Fin d → ℤ)}
    (hW_proj_cert : ∀ u ∈ W_proj, ∃ w ∈ W_fin, projVec i w = u)
    {F : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hF_sub : F ⊆ rectHull R)
    (hF_eq_lift : F = liftCoord i c '' rectHull (R.dropCoord i))
    {T₀ : Set (EuclideanSpace ℝ (Fin d))} {specs_T₀ : Fin m₀ → HalfSpaceSpec d}
    (hT₀_eq : T₀ = polyhedronOfSpecs specs_T₀)
    (hT₀_ndim : IsNDimLeMHedron m₀ T₀)
    (hT₀_sub : T₀ ⊆ rectHull (R.dropCoord i))
    (hT₀_norm : ∀ j : Fin m₀, ∃ u ∈ W_proj, (specs_T₀ j).normal = intToEuclid u) :
    IsPolyhedronDim d (liftCoord i c '' T₀) ∧
      liftCoord i c '' T₀ ⊆ F ∧
      (∀ x ∈ liftCoord i c '' T₀, x i = c) ∧
      ∃ (m_O : ℕ) (specs_O : Fin m_O → HalfSpaceSpec (d + 1)),
        liftCoord i c '' T₀ = polyhedronOfSpecs specs_O ∧
        ∀ r : Fin m_O, ∃ u ∈ W_fin, (specs_O r).normal = intToEuclid u := by
  classical
  have hO_coord : ∀ x ∈ liftCoord i c '' T₀, x i = c := by
    rintro _ ⟨y, _, rfl⟩; exact liftCoord_apply_same i c y
  have hO_sub_F : liftCoord i c '' T₀ ⊆ F := by
    rw [hF_eq_lift]; exact Set.image_mono hT₀_sub
  have hO_ne : (liftCoord i c '' T₀).Nonempty := hT₀_ndim.nonempty.image _
  have hO_bd : Bornology.IsBounded (liftCoord i c '' T₀) :=
    ((isCompact_rectHull R).isBounded).subset fun x hx ↦ hF_sub (hO_sub_F hx)
  have hO_dim : Module.finrank ℝ (vectorSpan ℝ (liftCoord i c '' T₀)) = d := by
    rw [finrank_vectorSpan_liftCoord_image]; exact (isNDimLeMHedron_iff.mp hT₀_ndim).2
  let wCert : Fin m₀ → Fin (d + 1) → ℤ := fun k ↦
    (hW_proj_cert _ (hT₀_norm k).choose_spec.1).choose
  have hwCert : ∀ k, wCert k ∈ W_fin ∧
      (specs_T₀ k).normal = intToEuclid (projVec i (wCert k)) := fun k ↦ by
    have hcert := (hW_proj_cert _ (hT₀_norm k).choose_spec.1).choose_spec
    exact ⟨hcert.1, by rw [(hT₀_norm k).choose_spec.2, hcert.2]⟩
  let liftSpec : Fin m₀ → HalfSpaceSpec (d + 1) := fun k ↦
    { point := liftCoord i c (specs_T₀ k).point
      normal := intToEuclid (wCert k)
      normal_ne := fun h0 ↦ (specs_T₀ k).normal_ne (by
        rw [(hwCert k).2, intToEuclid_eq_zero_iff.mp h0]
        ext j; simp [projVec]) }
  let e_i := Combinatorics.Grid.stdBasisVec (d + 1) i
  let hiSpec_i : HalfSpaceSpec (d + 1) :=
    { point := c • EuclideanSpace.single i (1 : ℝ)
      normal := intToEuclid e_i
      normal_ne := by rw [intToEuclid_stdBasisVec]; simp }
  let loSpec_i : HalfSpaceSpec (d + 1) := hiSpec_i.neg
  let specs_O : Fin (m₀ + 2) → HalfSpaceSpec (d + 1) :=
    Fin.snoc (Fin.snoc liftSpec hiSpec_i) loSpec_i
  have hO_eq_poly : liftCoord i c '' T₀ = polyhedronOfSpecs specs_O := by
    ext x
    rw [mem_polyhedronOfSpecs, Fin.forall_fin_succ', Fin.forall_fin_succ']
    simp only [specs_O, Fin.snoc_castSucc, Fin.snoc_last, liftSpec, hiSpec_i, loSpec_i, e_i,
      HalfSpaceSpec.neg_point, HalfSpaceSpec.neg_normal, intToEuclid_stdBasisVec,
      inner_neg_right, neg_nonpos]
    constructor
    · rintro ⟨y, hyT₀, rfl⟩
      rw [hT₀_eq, mem_polyhedronOfSpecs] at hyT₀
      refine ⟨⟨fun k ↦ ?_, ?_⟩, ?_⟩
      · have hsplit := inner_intToEuclid_split i
          (liftCoord i c y - liftCoord i c (specs_T₀ k).point) (wCert k)
        simp only [PiLp.sub_apply, liftCoord_apply_same, sub_self, zero_mul, zero_add] at hsplit
        have hproj : projCoord i (liftCoord i c y - liftCoord i c (specs_T₀ k).point) =
            y - (specs_T₀ k).point := by ext j; simp
        rw [hsplit, hproj, ← (hwCert k).2]
        exact hyT₀ k
      · simp [inner_sub_left, inner_single_one, real_inner_smul_left]
      · simp [inner_sub_left, inner_single_one, real_inner_smul_left]
    · rintro ⟨⟨hk, hle1⟩, hle2⟩
      simp only [inner_sub_left, inner_single_one, real_inner_smul_left, PiLp.single_eq_same,
        mul_one, sub_nonpos] at hle1 hle2
      have hxi : x i = c := le_antisymm hle1 (sub_nonneg.mp hle2)
      refine ⟨projCoord i x, ?_, liftCoord_projCoord i hxi⟩
      rw [hT₀_eq, mem_polyhedronOfSpecs]
      intro k
      have hkk := hk k
      have hsplit := inner_intToEuclid_split i
        (x - liftCoord i c (specs_T₀ k).point) (wCert k)
      simp only [PiLp.sub_apply, hxi, liftCoord_apply_same, sub_self, zero_mul, zero_add]
        at hsplit
      have hproj : projCoord i (x - liftCoord i c (specs_T₀ k).point) =
          projCoord i x - (specs_T₀ k).point := by ext j; simp
      rw [hsplit, hproj, ← (hwCert k).2] at hkk
      exact hkk
  have hO_norms : ∀ r : Fin (m₀ + 2), ∃ u ∈ W_fin, (specs_O r).normal = intToEuclid u :=
    Fin.lastCases ⟨-e_i, hW_neg e_i (hW_basis i), by simp [specs_O, loSpec_i, hiSpec_i]⟩
      (Fin.lastCases ⟨e_i, hW_basis i, by simp [specs_O, hiSpec_i]⟩
        fun k ↦ ⟨wCert k, (hwCert k).1, by simp [specs_O, liftSpec]⟩)
  exact ⟨isPolyhedronDim_iff.mpr
      ⟨⟨_, isLeMHedron_iff.mpr ⟨hO_ne, hO_bd, specs_O, hO_eq_poly⟩⟩, hO_dim⟩,
    hO_sub_F, hO_coord, m₀ + 2, specs_O, hO_eq_poly, hO_norms⟩

private lemma exists_face_shadow_division_succ {d L : ℕ} (hd : 1 ≤ d)
    (R : Combinatorics.Grid.GenIntRect (d + 1)) (hR : R.IsNondegen)
    (i : Fin (d + 1)) (c : ℝ) (hc : c = (R.lower i : ℝ) ∨ c = (R.upper i : ℝ))
    {v : Fin (d + 1) → ℤ} (hvi : v i ≠ 0)
    {W_fin : Finset (Fin (d + 1) → ℤ)} (hW_neg : ∀ u ∈ W_fin, -u ∈ W_fin)
    (hW_basis : ∀ k : Fin (d + 1), Combinatorics.Grid.stdBasisVec (d + 1) k ∈ W_fin)
    {B : Fin L → Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hB_dim : ∀ ℓ : Fin L, IsPolyhedronDim d (B ℓ))
    (hB_coord : ∀ ℓ : Fin L, ∃ c_ℓ : ℝ, ∀ x ∈ B ℓ, x i = c_ℓ)
    (hB_specs : ∀ ℓ : Fin L, ∃ (m_ℓ : ℕ) (specs_ℓ : Fin m_ℓ → HalfSpaceSpec (d + 1)),
      B ℓ = polyhedronOfSpecs specs_ℓ ∧
      ∀ r : Fin m_ℓ, ∃ u ∈ W_fin, (specs_ℓ r).normal = intToEuclid u) :
    let F : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x ∈ rectHull R | x i = c}
    ∃ 𝒪 : Finset (Set (EuclideanSpace ℝ (Fin (d + 1)))),
      𝒪.card ≤ 2 ^ (W_fin.card * L) ∧
      (∀ O ∈ 𝒪, IsPolyhedronDim d O ∧ O ⊆ F ∧ (∀ x ∈ O, x i = c) ∧
        ∃ (m_O : ℕ) (specs_O : Fin m_O → HalfSpaceSpec (d + 1)),
          O = polyhedronOfSpecs specs_O ∧
          ∀ r : Fin m_O, ∃ u ∈ W_fin, (specs_O r).normal = intToEuclid u) ∧
      F \ (⋃ ℓ : Fin L, obliqueShadow F v (B ℓ)) ⊆ ⋃ O ∈ 𝒪, O ∧
      ∀ O ∈ 𝒪, O ⊆ closure (O \ ⋃ ℓ : Fin L, obliqueShadow F v (B ℓ)) := by
  classical
  intro F
  let R₀ : Combinatorics.Grid.GenIntRect d := R.dropCoord i
  have hR₀ : R₀.IsNondegen := fun j ↦ hR (i.succAbove j)
  let F₀ : Set (EuclideanSpace ℝ (Fin d)) := rectHull R₀
  have hF_iff : ∀ x, x ∈ F ↔ x i = c ∧ projCoord i x ∈ F₀ := fun x ↦ by
    simp only [F, F₀, R₀, Set.mem_ofPred_eq, mem_rectHull_iff,
      Combinatorics.Grid.GenIntRect.dropCoord_lower,
      Combinatorics.Grid.GenIntRect.dropCoord_upper, projCoord_apply]
    refine ⟨fun ⟨hxR, hxi⟩ ↦ ⟨hxi, fun j ↦ hxR (i.succAbove j)⟩, fun ⟨hxi, hyR⟩ ↦ ⟨fun k ↦ ?_, hxi⟩⟩
    refine Fin.succAboveCases i ?_ (fun j ↦ hyR j) k
    rcases hc with rfl | rfl
    · exact ⟨hxi.ge, hxi.le.trans (Int.cast_le.mpr (R.le i))⟩
    · exact ⟨(Int.cast_le.mpr (R.le i)).trans hxi.ge, hxi.le⟩
  have hF_eq_lift : F = liftCoord i c '' F₀ := by
    ext x
    refine ⟨fun hx ↦ ⟨projCoord i x, (hF_iff x).mp hx |>.2,
      liftCoord_projCoord i ((hF_iff x).mp hx).1⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (hF_iff _).mpr ⟨liftCoord_apply_same i c y, by simpa using hy⟩
  let W_proj : Finset (Fin d → ℤ) := (W_fin.image (projVec i)).erase 0
  have hW_proj_card : W_proj.card ≤ W_fin.card :=
    (Finset.card_erase_le).trans Finset.card_image_le
  have hW_proj_0 : (0 : Fin d → ℤ) ∉ W_proj := Finset.notMem_erase _ _
  have hW_proj_neg : ∀ u ∈ W_proj, -u ∈ W_proj := by
    intro u hu
    obtain ⟨hu0, hu_img⟩ := Finset.mem_erase.mp hu
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hu_img
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hu0,
      Finset.mem_image.mpr ⟨-w, hW_neg w hwW, projVec_neg i w⟩⟩
  have hW_proj_cert : ∀ u ∈ W_proj, ∃ w ∈ W_fin, projVec i w = u := by
    intro u hu
    obtain ⟨w, hwW, hw⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hu)
    exact ⟨w, hwW, hw⟩
  have hW_proj_basis : ∀ j : Fin d, Combinatorics.Grid.stdBasisVec d j ∈ W_proj := by
    intro j
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr
      ⟨Combinatorics.Grid.stdBasisVec (d + 1) (i.succAbove j),
        hW_basis (i.succAbove j), projVec_stdBasisVec_succAbove i j⟩⟩
    intro h0
    have := congrFun h0 j
    simp at this
  have hW_proj_mem : ∀ w ∈ W_fin, projVec i w ≠ 0 → projVec i w ∈ W_proj :=
    fun w hw h0 ↦ Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  let S₀ : Fin L → Set (EuclideanSpace ℝ (Fin d)) := fun ℓ ↦
    projCoord i '' obliqueShadow F v (B ℓ)
  have hS₀_iff : ∀ (ℓ : Fin L) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ S₀ ℓ ↔ liftCoord i c y ∈ obliqueShadow F v (B ℓ) := fun ℓ y ↦ by
    refine ⟨?_, fun hy ↦ ⟨liftCoord i c y, hy, projCoord_liftCoord i c y⟩⟩
    rintro ⟨x, hx, rfl⟩
    rwa [liftCoord_projCoord i hx.1.2]
  have hS₀_char : ∀ (ℓ : Fin L) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ S₀ ℓ ↔ y ∈ F₀ ∧ liftCoord i c y +
        (((hB_coord ℓ).choose - c) / (v i : ℝ)) • intToEuclid v ∈ B ℓ := by
    intro ℓ y
    rw [hS₀_iff, mem_obliqueShadow_iff, hF_iff, liftCoord_apply_same, projCoord_liftCoord]
    simp only [true_and, crosses_iff]
    refine and_congr_right fun _ ↦ ⟨?_, fun hmem ↦ ⟨((hB_coord ℓ).choose - c) / (v i : ℝ), hmem⟩⟩
    rintro ⟨a, ha⟩
    have hcoord := (hB_coord ℓ).choose_spec _ ha
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, liftCoord_apply_same,
      intToEuclid_apply] at hcoord
    have ha_eq : a = ((hB_coord ℓ).choose - c) / (v i : ℝ) :=
      eq_div_of_mul_eq (Int.cast_ne_zero.mpr hvi) (by linarith)
    rwa [ha_eq] at ha
  have hS₀_closed : ∀ ℓ : Fin L, IsClosed (S₀ ℓ) := fun ℓ ↦ by
    have heq : S₀ ℓ = F₀ ∩ (fun y ↦ liftCoord i c y +
        (((hB_coord ℓ).choose - c) / (v i : ℝ)) • intToEuclid v) ⁻¹' B ℓ := by
      ext y; exact hS₀_char ℓ y
    rw [heq]
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        liftCoord i c y + (((hB_coord ℓ).choose - c) / (v i : ℝ)) • intToEuclid v) :=
      (continuous_liftCoord i c).add continuous_const
    exact (isClosed_rectHull R₀).inter ((hB_dim ℓ).isClosed.preimage hcont)
  have hS₀_poly : ∀ ℓ : Fin L, (interior (S₀ ℓ)).Nonempty →
      IsNDimLeMHedron W_proj.card (S₀ ℓ) ∧
      ∃ specs_ℓ : Fin W_proj.card → HalfSpaceSpec d,
        S₀ ℓ = polyhedronOfSpecs specs_ℓ ∧
        ∀ r : Fin W_proj.card, ∃ u ∈ W_proj, (specs_ℓ r).normal = intToEuclid u := by
    intro ℓ hint
    obtain ⟨m_ℓ, specs_B, hB_eq, hB_norm⟩ := hB_specs ℓ
    exact shadow_proj_dedup_specs hd R₀ i c (hB_coord ℓ).choose (v := v) hW_proj_0 hW_proj_neg
      hW_proj_basis hW_proj_mem specs_B hB_norm (S₀ ℓ)
      (fun y ↦ by simp only [hS₀_char ℓ y, hB_eq]; rfl) hint
  let good : Finset (Fin L) := Finset.univ.filter fun ℓ ↦ (interior (S₀ ℓ)).Nonempty
  let L' : ℕ := good.card
  let e : Fin L' ≃ good := good.equivFin.symm
  have hgood_spec : ∀ k : Fin L',
      IsNDimLeMHedron W_proj.card (S₀ (e k).1) ∧
      ∃ specs_k : Fin W_proj.card → HalfSpaceSpec d,
        S₀ (e k).1 = polyhedronOfSpecs specs_k ∧
        ∀ r : Fin W_proj.card, ∃ u ∈ W_proj, (specs_k r).normal = intToEuclid u :=
    fun k ↦ hS₀_poly (e k).1 (Finset.mem_filter.mp (e k).2).2
  let specsS' : Fin L' → Fin W_proj.card → HalfSpaceSpec d :=
    fun k ↦ (hgood_spec k).2.choose
  have hspecsS'_eq : ∀ k : Fin L', S₀ (e k).1 = polyhedronOfSpecs (specsS' k) :=
    fun k ↦ (hgood_spec k).2.choose_spec.1
  have hspecsS'_norm : ∀ (k : Fin L') (r : Fin W_proj.card),
      ∃ u ∈ W_proj, (specsS' k r).normal = intToEuclid u :=
    fun k ↦ (hgood_spec k).2.choose_spec.2
  have hspecsS'_ndim : ∀ k : Fin L',
      IsNDimLeMHedron W_proj.card (polyhedronOfSpecs (specsS' k)) :=
    fun k ↦ hspecsS'_eq k ▸ (hgood_spec k).1
  obtain ⟨𝒯₀, h𝒯₀_card, _, h𝒯₀_specs, h𝒯₀_union, h𝒯₀_sub, h𝒯₀_disj⟩ :=
    exists_polyhedron_division_with_normals hd hW_proj_neg
      (rectBoxSpecs_normal_mem R₀ hW_proj_neg hW_proj_basis)
      (isNDimLeMHedron_rectBoxSpecs hR₀) hspecsS'_norm hspecsS'_ndim
  let liftSet : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    fun T₀ ↦ liftCoord i c '' T₀
  let 𝒪 : Finset (Set (EuclideanSpace ℝ (Fin (d + 1)))) := 𝒯₀.image liftSet
  refine ⟨𝒪, ?_, ?_, ?_, ?_⟩
  · have hL'_le : L' ≤ L := by simpa [L'] using Finset.card_le_univ good
    calc 𝒪.card ≤ 𝒯₀.card := Finset.card_image_le
      _ ≤ 2 ^ (W_proj.card * L') := h𝒯₀_card
      _ ≤ 2 ^ (W_fin.card * L) := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul hW_proj_card hL'_le)
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨T₀, hT₀, rfl⟩
    obtain ⟨specs_T₀, hT₀_eq, hT₀_ndim, hT₀_norm⟩ := h𝒯₀_specs T₀ hT₀
    have hT₀_sub_F₀ : T₀ ⊆ F₀ := by
      dsimp only [F₀]
      rw [rectHull_eq_polyhedronOfSpecs_rectBoxSpecs R₀]
      exact h𝒯₀_sub T₀ hT₀
    exact lift_polyhedron_piece R i c hW_neg hW_basis hW_proj_cert
      (fun (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ F) ↦ hx.1)
      hF_eq_lift hT₀_eq hT₀_ndim hT₀_sub_F₀ hT₀_norm
  · rintro x ⟨hxF, hxnot⟩
    let y : EuclideanSpace ℝ (Fin d) := projCoord i x
    have hyF₀ : y ∈ polyhedronOfSpecs (rectBoxSpecs R₀) :=
      rectHull_eq_polyhedronOfSpecs_rectBoxSpecs R₀ ▸ ((hF_iff x).mp hxF).2
    have hynot : y ∉ ⋃ k : Fin L', polyhedronOfSpecs (specsS' k) := by
      rw [Set.mem_iUnion]; rintro ⟨k, hyk⟩
      rw [← hspecsS'_eq k, hS₀_iff, liftCoord_projCoord i ((hF_iff x).mp hxF).1] at hyk
      exact hxnot (Set.mem_iUnion.mpr ⟨(e k).1, hyk⟩)
    have hy_clos : y ∈ closure (polyhedronOfSpecs (rectBoxSpecs R₀) \
        ⋃ k : Fin L', polyhedronOfSpecs (specsS' k)) := subset_closure ⟨hyF₀, hynot⟩
    rw [← h𝒯₀_union] at hy_clos
    obtain ⟨T₀, hT₀, hyT₀⟩ := Set.mem_iUnion₂.mp hy_clos
    exact Set.mem_biUnion (Finset.mem_image_of_mem liftSet hT₀)
      ⟨y, hyT₀, liftCoord_projCoord i ((hF_iff x).mp hxF).1⟩
  · intro O hO
    rcases Finset.mem_image.mp hO with ⟨T₀, hT₀, rfl⟩
    obtain ⟨_, _, hT₀_ndim, _⟩ := h𝒯₀_specs T₀ hT₀
    let badSet : Fin L → Set (EuclideanSpace ℝ (Fin d)) := fun ℓ ↦
      if ℓ ∈ good then Set.univ else (S₀ ℓ)ᶜ
    have hbad_open_dense : ∀ ℓ : Fin L, IsOpen (badSet ℓ) ∧ Dense (badSet ℓ) := fun ℓ ↦ by
      dsimp only [badSet]
      by_cases hℓ : ℓ ∈ good
      · simp [hℓ, isOpen_univ, dense_univ]
      · simp only [hℓ, ↓reduceIte]
        have hint_empty : interior (S₀ ℓ) = ∅ := by
          rw [← Set.not_nonempty_iff_eq_empty]
          exact fun hint ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hint⟩)
        refine ⟨(hS₀_closed ℓ).isOpen_compl, ?_⟩
        rw [dense_iff_closure_eq, ← compl_empty, ← hint_empty,
          interior_eq_compl_closure_compl, compl_compl]
    obtain ⟨_, hU_dense⟩ := isOpen_and_dense_iInter_fin badSet hbad_open_dense
    let U_bad : Set (EuclideanSpace ℝ (Fin d)) := ⋂ ℓ : Fin L, badSet ℓ
    have hint_sub_clos : interior T₀ ⊆ closure (T₀ \ ⋃ ℓ : Fin L, S₀ ℓ) := by
      intro y hy_int
      have hy_clos : y ∈ closure (interior T₀ ∩ U_bad) := by
        rw [Set.inter_comm]
        exact mem_closure_inter_of_isOpen (hU_dense.closure_eq ▸ Set.mem_univ y)
          isOpen_interior hy_int
      refine closure_mono ?_ hy_clos
      rintro z ⟨hz_int, hz_bad⟩
      refine ⟨interior_subset hz_int, ?_⟩
      rw [Set.mem_iUnion]
      rintro ⟨ℓ, hzℓ⟩
      by_cases hℓ : ℓ ∈ good
      · have hd := h𝒯₀_disj T₀ hT₀
        rw [Set.disjoint_left] at hd
        apply hd hz_int
        rw [Set.mem_iUnion]
        refine ⟨e.symm ⟨ℓ, hℓ⟩, ?_⟩
        rw [← hspecsS'_eq, Equiv.apply_symm_apply]
        exact hzℓ
      · have hzℓ' := mem_iInter.mp hz_bad ℓ
        simp only [badSet, hℓ, ↓reduceIte, Set.mem_compl_iff] at hzℓ'
        exact hzℓ' hzℓ
    have hT₀_sub_clos : T₀ ⊆ closure (T₀ \ ⋃ ℓ : Fin L, S₀ ℓ) :=
      calc T₀ = closure (interior T₀) := hT₀_ndim.closure_interior_eq.symm
        _ ⊆ closure (T₀ \ ⋃ ℓ : Fin L, S₀ ℓ) := closure_minimal hint_sub_clos isClosed_closure
    calc liftSet T₀ ⊆ liftSet (closure (T₀ \ ⋃ ℓ : Fin L, S₀ ℓ)) :=
          Set.image_mono hT₀_sub_clos
      _ ⊆ closure (liftSet (T₀ \ ⋃ ℓ : Fin L, S₀ ℓ)) :=
          image_closure_subset_closure_image (continuous_liftCoord i c)
      _ ⊆ closure (liftSet T₀ \ ⋃ ℓ : Fin L, obliqueShadow F v (B ℓ)) := by
          apply closure_mono
          rintro _ ⟨y, ⟨hyT₀, hynot⟩, rfl⟩
          refine ⟨⟨y, hyT₀, rfl⟩, ?_⟩
          rw [Set.mem_iUnion]
          rintro ⟨ℓ, hmem⟩
          exact hynot (Set.mem_iUnion.mpr ⟨ℓ, (hS₀_iff ℓ y).mpr hmem⟩)

/-- **Face shadow division lemma**: for `n ≥ 2`, a nondegenerate integer rectangle `R`, a
coordinate face `F = {x ∈ rectHull R | x i = c}` (`c = R.lower i` or `c = R.upper i`), a
direction `v` with `v i ≠ 0`, a finite negation-closed integer set `W_fin` (`0 ∉ W_fin`,
containing all standard basis vectors), and `L` `(n - 1)`-dimensional constant-coordinate
polyhedra `B ℓ` with normals in `W_fin`, there exists a finite family `𝒪` of at most
`2 ^ (W_fin.card * L)` `(n - 1)`-dimensional polyhedra inside `F` with normals in `W_fin`
covering `F \ ⋃ ℓ, obliqueShadow F v (B ℓ)` such that each `O ∈ 𝒪` has a dense subset outside
all shadows. -/
theorem exists_face_shadow_division {n L : ℕ} (hn : 2 ≤ n)
    (R : Combinatorics.Grid.GenIntRect n) (hR : R.IsNondegen)
    (i : Fin n) (c : ℝ) (hc : c = (R.lower i : ℝ) ∨ c = (R.upper i : ℝ))
    {v : Fin n → ℤ} (hvi : v i ≠ 0)
    {W_fin : Finset (Fin n → ℤ)} (hW_neg : ∀ u ∈ W_fin, -u ∈ W_fin)
    (hW_basis : ∀ j : Fin n, Combinatorics.Grid.stdBasisVec n j ∈ W_fin)
    {B : Fin L → Set (EuclideanSpace ℝ (Fin n))}
    (hB_dim : ∀ ℓ : Fin L, IsPolyhedronDim (n - 1) (B ℓ))
    (hB_coord : ∀ ℓ : Fin L, ∃ c_ℓ : ℝ, ∀ x ∈ B ℓ, x i = c_ℓ)
    (hB_specs : ∀ ℓ : Fin L, ∃ (m_ℓ : ℕ) (specs_ℓ : Fin m_ℓ → HalfSpaceSpec n),
      B ℓ = polyhedronOfSpecs specs_ℓ ∧
      ∀ r : Fin m_ℓ, ∃ u ∈ W_fin, (specs_ℓ r).normal = intToEuclid u) :
    let F : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ rectHull R | x i = c}
    ∃ 𝒪 : Finset (Set (EuclideanSpace ℝ (Fin n))),
      𝒪.card ≤ 2 ^ (W_fin.card * L) ∧
      (∀ O ∈ 𝒪, IsPolyhedronDim (n - 1) O ∧ O ⊆ F ∧ (∀ x ∈ O, x i = c) ∧
        ∃ (m_O : ℕ) (specs_O : Fin m_O → HalfSpaceSpec n),
          O = polyhedronOfSpecs specs_O ∧
          ∀ r : Fin m_O, ∃ u ∈ W_fin, (specs_O r).normal = intToEuclid u) ∧
      F \ (⋃ ℓ : Fin L, obliqueShadow F v (B ℓ)) ⊆ ⋃ O ∈ 𝒪, O ∧
      ∀ O ∈ 𝒪, O ⊆ closure (O \ ⋃ ℓ : Fin L, obliqueShadow F v (B ℓ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact exists_face_shadow_division_succ (by omega : 1 ≤ d) R hR i c hc hvi hW_neg
    hW_basis hB_dim hB_coord hB_specs

end ObliqueFaceShadows

/-! ### 3. Extension Containment, Package Normals, and Extension Dimension -/

section ExtensionAndPackageNormals

/-- Any point within Euclidean distance `δ` of `polyhedronOfSpecs specs` belongs to
`polyExtension δ specs`. -/
theorem mem_polyExtension_of_dist_le {m n : ℕ} {specs : Fin m → HalfSpaceSpec n}
    {x y : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hy : y ∈ polyhedronOfSpecs specs) (hxy : dist x y ≤ δ) :
    x ∈ polyExtension δ specs := by
  rw [mem_polyExtension]
  intro j
  have h1 : ⟪x - y, (specs j).normal⟫ ≤ δ * ‖(specs j).normal‖ :=
    (real_inner_le_norm (x - y) (specs j).normal).trans
      (mul_le_mul_of_nonneg_right (dist_eq_norm x y ▸ hxy) (norm_nonneg _))
  have h2 : ⟪y - (specs j).point, (specs j).normal⟫ ≤ 0 := mem_polyhedronOfSpecs.mp hy j
  have hsplit : ⟪x - (specs j).point, (specs j).normal⟫ =
      ⟪x - y, (specs j).normal⟫ + ⟪y - (specs j).point, (specs j).normal⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  linarith

/-- Normal-tracked deduplication of `polyPackage`: for `n ≥ 1`, `H > 0`, and an
`(n - 1)`-dimensional polyhedron `B = polyhedronOfSpecs specs_B` lying in `{x | x i = c}` with
normals in `W`, `polyPackage B (intToEuclid v) i H` (`v i ≠ 0`) is an `n`-dimensional
`≤ A_fin.card`-hedron admitting a representation of length `A_fin.card` whose normals belong to
both `A_fin` and `{±e_i} ∪ candidatePrimitiveNormals {v} (W ∪ {±e_i})`. -/
theorem polyPackage_isNDimLeMHedron_normals {m_B n : ℕ} (hn : 1 ≤ n) (i : Fin n) (c : ℝ)
    {specs_B : Fin m_B → HalfSpaceSpec n} {W : Set (Fin n → ℤ)}
    (hW : ∀ r : Fin m_B, ∃ w ∈ W, (specs_B r).normal = intToEuclid w)
    (hB_dim : IsPolyhedronDim (n - 1) (polyhedronOfSpecs specs_B))
    (hB_coord : ∀ x ∈ polyhedronOfSpecs specs_B, x i = c)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) {H : ℝ} (hH : 0 < H)
    {A_fin : Finset (Fin n → ℤ)} (_ : (0 : Fin n → ℤ) ∉ A_fin)
    (he_pos : Combinatorics.Grid.stdBasisVec n i ∈ A_fin)
    (he_neg : -Combinatorics.Grid.stdBasisVec n i ∈ A_fin)
    (hcand_sub : candidatePrimitiveNormals {v}
      (W ∪ {Combinatorics.Grid.stdBasisVec n i, -Combinatorics.Grid.stdBasisVec n i}) ⊆
      (A_fin : Set (Fin n → ℤ))) :
    let P := polyPackage (polyhedronOfSpecs specs_B) (intToEuclid v) i H
    IsNDimLeMHedron A_fin.card P ∧
      ∃ specs : Fin A_fin.card → HalfSpaceSpec n,
        P = polyhedronOfSpecs specs ∧
        (∀ j : Fin A_fin.card, ∃ u ∈ A_fin, (specs j).normal = intToEuclid u) ∧
        (∀ j : Fin A_fin.card, ∃ u : Fin n → ℤ,
          (specs j).normal = intToEuclid u ∧
          (u = Combinatorics.Grid.stdBasisVec n i ∨
            u = -Combinatorics.Grid.stdBasisVec n i ∨
            u ∈ candidatePrimitiveNormals {v}
              (W ∪ {Combinatorics.Grid.stdBasisVec n i,
                -Combinatorics.Grid.stdBasisVec n i}))) := by
  intro P
  obtain ⟨specs_P, hP_eq, hP_ndim, hP_norms⟩ :=
    polyPackage_eq_polyhedronOfSpecs hn i c hW hB_dim hB_coord hvi hH
  have hP_in_A : ∀ r : Fin (m_B + 2), ∃ u ∈ A_fin, (specs_P r).normal = intToEuclid u := by
    intro r
    obtain ⟨u, hu_eq, h1 | h2 | h3⟩ := hP_norms r
    · exact ⟨u, h1 ▸ he_pos, hu_eq⟩
    · exact ⟨u, h2 ▸ he_neg, hu_eq⟩
    · exact ⟨u, hcand_sub h3, hu_eq⟩
  classical
  let e : Fin A_fin.card ≃ A_fin := A_fin.equivFin.symm
  let S : (Fin n → ℤ) → Finset (Fin (m_B + 2)) := fun u ↦
    Finset.univ.filter fun r : Fin (m_B + 2) ↦ (specs_P r).normal = intToEuclid u
  let pick : (Fin n → ℤ) → Fin (m_B + 2) := fun u ↦
    if hS : (S u).Nonempty then
      (Finset.exists_min_image (S u) (fun r ↦ ⟪(specs_P r).point, intToEuclid u⟫) hS).choose
    else ⟨0, by omega⟩
  let specs : Fin A_fin.card → HalfSpaceSpec n := fun j ↦ specs_P (pick (e j).1)
  have hdedup_eq : polyhedronOfSpecs specs_P = polyhedronOfSpecs specs := by
    ext x; simp only [mem_polyhedronOfSpecs]
    refine ⟨fun hx j ↦ hx _, fun hx r ↦ ?_⟩
    obtain ⟨u, huA, hur⟩ := hP_in_A r
    have hS_ne : (S u).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩⟩
    have hspec :=
      (Finset.exists_min_image (S u) (fun r ↦ ⟪(specs_P r).point, intToEuclid u⟫) hS_ne).choose_spec
    have hxj := hx (e.symm ⟨u, huA⟩)
    dsimp only [specs, pick] at hxj
    rw [Equiv.apply_symm_apply, dite_eq_left hS_ne, (Finset.mem_filter.mp hspec.1).2,
      inner_sub_left, sub_nonpos] at hxj
    rw [hur, inner_sub_left, sub_nonpos]
    exact hxj.trans (hspec.2 r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩))
  have hP_eq_specs : P = polyhedronOfSpecs specs := hP_eq.trans hdedup_eq
  have hP_ndim_card : IsNDimLeMHedron A_fin.card P :=
    isNDimLeMHedron_iff.mpr
      ⟨isLeMHedron_iff.mpr ⟨hP_ndim.nonempty, hP_ndim.isBounded, specs, hP_eq_specs⟩,
        (isNDimLeMHedron_iff.mp hP_ndim).2⟩
  exact ⟨hP_ndim_card, specs, hP_eq_specs,
    fun j ↦ hP_in_A (pick (e j).1), fun j ↦ hP_norms (pick (e j).1)⟩

/-- If `P = polyhedronOfSpecs specs` is an `n`-dimensional `≤ m`-hedron, `δ > 0`, and
`polyExtension δ specs` lies within Euclidean distance `R_bd` of `P`, then `polyExtension δ specs`
is an `n`-dimensional `≤ m`-hedron defined by `(fun j ↦ (specs j).translateOutward δ)` with the
exact same normals as `specs`. -/
theorem polyExtension_isNDimLeMHedron_of_normals {m n : ℕ}
    {specs : Fin m → HalfSpaceSpec n}
    (hP : IsNDimLeMHedron m (polyhedronOfSpecs specs))
    {δ R_bd : ℝ} (hδ : 0 < δ)
    (hbd_ext : polyExtension δ specs ⊆ {x | ∃ y ∈ polyhedronOfSpecs specs, dist x y ≤ R_bd}) :
    IsNDimLeMHedron m (polyExtension δ specs) ∧
      polyExtension δ specs = polyhedronOfSpecs (fun j ↦ (specs j).translateOutward δ) ∧
      ∀ j : Fin m, ((specs j).translateOutward δ).normal = (specs j).normal := by
  have hsub : polyhedronOfSpecs specs ⊆ polyExtension δ specs :=
    polyhedronOfSpecs_subset_polyExtension hδ.le specs
  have hne : (polyExtension δ specs).Nonempty := hP.nonempty.mono hsub
  have hbd : Bornology.IsBounded (polyExtension δ specs) := by
    obtain ⟨R₀, hR₀⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hP.isBounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨R_bd + R₀, fun x hx ↦ ?_⟩
    obtain ⟨y, hyP, hxy⟩ := hbd_ext hx
    have hyR₀ : dist y 0 ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hyP
    rw [Metric.mem_closedBall]
    exact (dist_triangle x y 0).trans (add_le_add hxy hyR₀)
  have hPdim : Module.finrank ℝ (vectorSpan ℝ (polyhedronOfSpecs specs)) = n :=
    (isNDimLeMHedron_iff.mp hP).2
  have hdim : Module.finrank ℝ (vectorSpan ℝ (polyExtension δ specs)) = n := by
    apply le_antisymm
    · exact (Submodule.finrank_le _).trans (by simp)
    · calc n = Module.finrank ℝ (vectorSpan ℝ (polyhedronOfSpecs specs)) := hPdim.symm
        _ ≤ Module.finrank ℝ (vectorSpan ℝ (polyExtension δ specs)) :=
            Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have heq := polyExtension_eq_polyhedronOfSpecs δ specs
  exact ⟨isNDimLeMHedron_iff.mpr ⟨isLeMHedron_iff.mpr ⟨hne, hbd, _, heq⟩, hdim⟩,
    heq, fun j ↦ HalfSpaceSpec.translateOutward_normal δ (specs j)⟩

end ExtensionAndPackageNormals

/-! ### 4. Line-Face Crossing and Package Diameter / $\ell^\infty$ Bounds -/

section FaceCrossAndPackageBounds

/-- Every nonzero integer line `x + ℝ • intToEuclid v` through a point `x ∈ rectHull R` crosses
either the upper or lower face of `R` in some coordinate `i` with `v i ≠ 0`. -/
theorem exists_face_cross_of_mem_rectHull {n : ℕ} (_ : 1 ≤ n)
    (R : Combinatorics.Grid.GenIntRect n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rectHull R)
    {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ i : Fin n, v i ≠ 0 ∧
      (Crosses (rectUpperFaceHull R i) (intToEuclid v) x ∨
        Crosses (rectLowerFaceHull R i) (intToEuclid v) x) := by
  rw [mem_rectHull_iff] at hx
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ v j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let exitTime : Fin n → ℝ := fun j ↦
    if 0 < v j then ((R.upper j : ℝ) - x j) / (v j : ℝ)
    else ((R.lower j : ℝ) - x j) / (v j : ℝ)
  have hexit_nonneg : ∀ j ∈ S, 0 ≤ exitTime j := by
    intro j hj
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    dsimp only [exitTime]
    split_ifs with hpos
    · have hvj_pos : (0 : ℝ) < (v j : ℝ) := Int.cast_pos.mpr hpos
      exact div_nonneg (sub_nonneg.mpr (hx j).2) hvj_pos.le
    · have hneg : (v j : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hvj)
      rw [← neg_div_neg_eq]
      exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (hx j).1)) (neg_nonneg.mpr hneg.le)
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image S exitTime hS
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  let t : ℝ := exitTime i₀
  have ht0 : 0 ≤ t := hexit_nonneg i₀ hi₀S
  have hx_shift_in : x + t • intToEuclid v ∈ rectHull R := by
    rw [mem_rectHull_iff]
    intro j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply]
    by_cases hvj : v j = 0
    · simp [hvj, (hx j).1, (hx j).2]
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
      have htj : t ≤ exitTime j := hi₀_min j hjS
      dsimp only [exitTime] at htj
      split_ifs at htj with hpos
      · have hvj_pos : (0 : ℝ) < (v j : ℝ) := Int.cast_pos.mpr hpos
        have hmul_le : t * (v j : ℝ) ≤ (R.upper j : ℝ) - x j :=
          (le_div_iff₀ hvj_pos).mp htj
        have hmul_nonneg : 0 ≤ t * (v j : ℝ) := mul_nonneg ht0 hvj_pos.le
        exact ⟨by linarith [(hx j).1], by linarith⟩
      · have hvj_neg : (v j : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hpos) hvj)
        have hmul_ge : (R.lower j : ℝ) - x j ≤ t * (v j : ℝ) :=
          (le_div_iff_of_neg hvj_neg).mp htj
        have hmul_nonpos : t * (v j : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hvj_neg.le
        exact ⟨by linarith, by linarith [(hx j).2]⟩
  refine ⟨i₀, hvi₀, ?_⟩
  dsimp only [t, exitTime] at hx_shift_in ⊢
  by_cases hpos : 0 < v i₀
  · left
    rw [crosses_iff]
    refine ⟨((R.upper i₀ : ℝ) - x i₀) / (v i₀ : ℝ), mem_rectUpperFaceHull_iff.mpr ⟨?_, ?_⟩⟩
    · simpa [t, exitTime, hpos] using hx_shift_in
    · have hv_ne : (v i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvi₀
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply]
      rw [div_mul_cancel₀ _ hv_ne]
      ring
  · right
    rw [crosses_iff]
    refine ⟨((R.lower i₀ : ℝ) - x i₀) / (v i₀ : ℝ), mem_rectLowerFaceHull_iff.mpr ⟨?_, ?_⟩⟩
    · simpa [t, exitTime, hpos] using hx_shift_in
    · have hv_ne : (v i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvi₀
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply]
      rw [div_mul_cancel₀ _ hv_ne]
      ring

private lemma isBounded_coord_image_local {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) (i : Fin n) :
    Bornology.IsBounded ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) '' S) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hS
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (PiLp.norm_apply_le y i).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy)

private lemma one_le_abs_int_cast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa using h2

/-- Coordinate diameter bound for `polyPackage`: along any coordinate `i'`, the diameter of
`polyPackage B (intToEuclid v) i H` exceeds that of `B` by at most `H * ‖v‖_∞`. -/
theorem polyPackage_coord_diam_le {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (_ : B.Nonempty) (hB_bd : Bornology.IsBounded B)
    {i : Fin n} {c : ℝ} (_ : ∀ y ∈ B, y i = c)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) {H : ℝ} (hH : 0 ≤ H) (i' : Fin n) :
    Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') ''
        polyPackage B (intToEuclid v) i H) ≤
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' B) +
        H * (intVecSupNorm v : ℝ) := by
  refine Metric.diam_le_of_forall_dist_le
    (add_nonneg Metric.diam_nonneg (mul_nonneg hH (Nat.cast_nonneg _))) ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  rw [mem_polyPackage] at hx₁ hx₂
  obtain ⟨t₁, ⟨ht₁0, ht₁H⟩, b₁, hb₁, rfl⟩ := hx₁
  obtain ⟨t₂, ⟨ht₂0, ht₂H⟩, b₂, hb₂, rfl⟩ := hx₂
  have hvi_abs : (1 : ℝ) ≤ |(intToEuclid v) i| := by
    rw [intToEuclid_apply]; exact one_le_abs_int_cast hvi
  have ht_diff : |t₁ - t₂| ≤ H := by
    rw [abs_le]
    have hdiv_le : H / |(intToEuclid v) i| ≤ H :=
      div_le_self hH hvi_abs
    exact ⟨by linarith, by linarith⟩
  have hvi'_abs : |(intToEuclid v) i'| ≤ (intVecSupNorm v : ℝ) := by
    rw [intToEuclid_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (natAbs_le_intVecSupNorm v i')
  have hb_dist : |b₁ i' - b₂ i'| ≤
      Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' B) := by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (isBounded_coord_image_local hB_bd i')
      ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
  rw [Real.dist_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsplit : (b₁ i' + t₁ * (intToEuclid v) i') - (b₂ i' + t₂ * (intToEuclid v) i') =
      (b₁ i' - b₂ i') + (t₁ - t₂) * (intToEuclid v) i' := by ring
  rw [hsplit]
  calc |(b₁ i' - b₂ i') + (t₁ - t₂) * (intToEuclid v) i'|
      ≤ |b₁ i' - b₂ i'| + |(t₁ - t₂) * (intToEuclid v) i'| := abs_add_le _ _
    _ = |b₁ i' - b₂ i'| + |t₁ - t₂| * |(intToEuclid v) i'| := by rw [abs_mul]
    _ ≤ Metric.diam ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i') '' B) +
          H * (intVecSupNorm v : ℝ) :=
        add_le_add hb_dist (mul_le_mul ht_diff hvi'_abs (abs_nonneg _) hH)

/-- If a shifted package `P = polyPackage ((· + a • intToEuclid v) '' B) (intToEuclid v) i H`
over a constant-coordinate base `B ⊆ rectHull R` stays within `[R.lower i, R.upper i]` in
coordinate `i`, then every point of `P` is within $\ell^\infty$-distance
`‖v‖_∞ * (R.upper i - R.lower i)` of `rectHull R`. -/
theorem polyPackage_linf_dist_le_rectHull {n : ℕ}
    (R : Combinatorics.Grid.GenIntRect n)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_sub : B ⊆ rectHull R)
    {i : Fin n} {c : ℝ} (_ : ∀ y ∈ B, y i = c)
    {v : Fin n → ℤ} (hvi : v i ≠ 0) (a : ℤ) (H : ℝ)
    (hP_strip : ∀ x ∈ polyPackage ((fun y ↦ y + (a : ℝ) • intToEuclid v) '' B)
      (intToEuclid v) i H, (R.lower i : ℝ) ≤ x i ∧ x i ≤ (R.upper i : ℝ)) :
    ∀ x ∈ polyPackage ((fun y ↦ y + (a : ℝ) • intToEuclid v) '' B) (intToEuclid v) i H,
      ∃ y ∈ rectHull R, ∀ i' : Fin n,
        |x i' - y i'| ≤ (intVecSupNorm v : ℝ) * ((R.upper i : ℝ) - (R.lower i : ℝ)) := by
  intro x hx
  have hx_strip := hP_strip x hx
  rw [mem_polyPackage] at hx
  obtain ⟨t, _, b', ⟨b, hbB, rfl⟩, rfl⟩ := hx
  have hbR : b ∈ rectHull R := hB_sub hbB
  have hbR_coord := mem_rectHull_iff.mp hbR
  let s : ℝ := (a : ℝ) + t
  have hx_eq : b + (a : ℝ) • intToEuclid v + t • intToEuclid v = b + s • intToEuclid v := by
    simp only [s, add_smul, add_assoc]
  rw [hx_eq] at hx_strip ⊢
  have hcoord_i : |(b + s • intToEuclid v) i - b i| ≤
      (R.upper i : ℝ) - (R.lower i : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith [hx_strip.1, (hbR_coord i).2], by linarith [hx_strip.2, (hbR_coord i).1]⟩
  have hs_abs : |s| ≤ (R.upper i : ℝ) - (R.lower i : ℝ) := by
    have hvi_abs : (1 : ℝ) ≤ |(v i : ℝ)| := one_le_abs_int_cast hvi
    have hprod : |s| * |(v i : ℝ)| ≤ (R.upper i : ℝ) - (R.lower i : ℝ) := by
      rw [← abs_mul]
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply] using hcoord_i
    exact (le_mul_of_one_le_right (abs_nonneg s) hvi_abs).trans hprod
  refine ⟨b, hbR, fun i' ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
    intToEuclid_apply, abs_mul]
  have hvi'_abs : |(v i' : ℝ)| ≤ (intVecSupNorm v : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (natAbs_le_intVecSupNorm v i')
  rw [mul_comm]
  exact mul_le_mul hvi'_abs hs_abs (abs_nonneg s) (Nat.cast_nonneg _)

end FaceCrossAndPackageBounds

end Papers.arxiv_2606_15627
