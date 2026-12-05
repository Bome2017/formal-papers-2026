module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.SupportFormula

/-!
# Integrality and Calculus of Support Values and Directional Lattice Width

This module establishes integrality of support values, normalized mixed areas, normalized areas,
and directional lattice widths on nonempty planar lattice polygons, together with translation,
Minkowski linearity, monotonicity, segment width, unimodular-affine pullback formulas, and lattice
face/primitive-normal helpers from Sections 2 and 4 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `IsLatticePolygon.exists_int_eq_supportVal`, `IsLatticePolygon.exists_nat_eq_normMixedArea`,
  `IsLatticePolygon.exists_nat_eq_normVol2`, `IsLatticePolygon.one_le_normVol2_of_not_isLatticeSeg`,
  `IsLatticePolygon.exists_nat_eq_dirLatticeWidth`: integrality and positive lower bounds.
- `supportVal_latticePolytope`, `dirLatticeWidth_latticePolytope`: explicit `sup'` formulas.
- `supportVal_vadd`, `dirWidth_vadd`, `dirLatticeWidth_latticeTranslate`, `dirWidth_neg`,
  `dirLatticeWidth_neg`, `dirWidth_singleton`, `supportVal_add_smul`, `dirWidth_add_smul`,
  `dirWidth_mono`, `supportVal_segment`, `dirLatticeWidth_latticeSeg`,
  `dirLatticeWidth_image_unimodularAffine`, `dirLatticeWidth_image_unimodularAffine_transpose_inv`:
  invariance, linearity, and monotonicity of directional width.
- `outerSupportFace_latticePolytope_eq`, `nontrivial_latticePolytope_iff`,
  `int_gcd_eq_of_isPrimitiveVec`, `int_prim_eq_or_neg_of_det_zero`: shared lattice-face helpers.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 2: `IsLatticePolygon.exists_nat_eq_normMixedArea`,
  `IsLatticePolygon.exists_nat_eq_normVol2`, `IsLatticePolygon.exists_nat_eq_dirLatticeWidth`.
- Section 4: `dirLatticeWidth_image_unimodularAffine`,
  `dirLatticeWidth_image_unimodularAffine_transpose_inv`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Integrality of support values, mixed areas, areas, and lattice widths -/

/-- The inner product image of any bounded subset of `ℝ²` along `u` is bounded above. -/
theorem bddAbove_inner_image {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded P) (u : EuclideanSpace ℝ (Fin 2)) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' P) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨R * ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc inner ℝ x u ≤ |inner ℝ x u| := le_abs_self _
    _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
    _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right
        (by simpa [mem_closedBall_zero_iff] using hR hx) (norm_nonneg u)

/-- Inner product of two embedded planar integer vectors. -/
theorem inner_intToEuclidean_fin2 (z u : Fin 2 → ℤ) :
    inner ℝ (AlgebraicGeometry.intToEuclidean 2 z) (AlgebraicGeometry.intToEuclidean 2 u) =
      ((z 0 * u 0 + z 1 * u 1 : ℤ) : ℝ) := by
  rw [AlgebraicGeometry.inner_intToEuclidean, Fin.sum_univ_two]

/-- Support values of a nonempty lattice polygon along integer directions are integers. -/
theorem supportVal_latticePolytope {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (u : Fin 2 → ℤ) :
    supportVal (AlgebraicGeometry.latticePolytope S) (AlgebraicGeometry.intToEuclidean 2 u) =
      ((S.sup' hS (fun z ↦ z 0 * u 0 + z 1 * u 1) : ℤ) : ℝ) := by
  let M : ℤ := S.sup' hS (fun z ↦ z 0 * u 0 + z 1 * u 1)
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := S.exists_mem_eq_sup' hS (fun z ↦ z 0 * u 0 + z 1 * u 1)
  have hP_ne : (AlgebraicGeometry.latticePolytope S).Nonempty :=
    ⟨AlgebraicGeometry.intToEuclidean 2 z₀,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope hz₀⟩
  have himg_ne : ((fun x : EuclideanSpace ℝ (Fin 2) ↦
      inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u)) ''
      AlgebraicGeometry.latticePolytope S).Nonempty := hP_ne.image _
  have himg_bdd := bddAbove_inner_image (AlgebraicGeometry.isBounded_latticePolytope S)
    (AlgebraicGeometry.intToEuclidean 2 u)
  rw [supportVal_def]
  refine le_antisymm (csSup_le himg_ne ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [AlgebraicGeometry.latticePolytope_def] at hx
    change x ∈ {y : EuclideanSpace ℝ (Fin 2) |
      inner ℝ y (AlgebraicGeometry.intToEuclidean 2 u) ≤ (M : ℝ)}
    refine convexHull_min ?_ (fun a ha b hb s t hs ht hst ↦ ?_) hx
    · rintro _ ⟨z, hz, rfl⟩
      rw [Set.mem_ofPred_eq, inner_intToEuclidean_fin2]
      exact_mod_cast Finset.le_sup' (fun z ↦ z 0 * u 0 + z 1 * u 1) hz
    · simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ha hb ⊢
      calc s * inner ℝ a (AlgebraicGeometry.intToEuclidean 2 u) +
            t * inner ℝ b (AlgebraicGeometry.intToEuclidean 2 u)
          ≤ s * (M : ℝ) + t * (M : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
        _ = (M : ℝ) := by rw [← add_mul, hst, one_mul]
  · refine le_csSup himg_bdd ⟨AlgebraicGeometry.intToEuclidean 2 z₀,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope hz₀, ?_⟩
    dsimp only
    rw [inner_intToEuclidean_fin2, ← hz₀_eq]

/-- Support values of a nonempty lattice polygon along integer directions are integers. -/
theorem IsLatticePolygon.exists_int_eq_supportVal {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (u : Fin 2 → ℤ) :
    ∃ m : ℤ, supportVal P (AlgebraicGeometry.intToEuclidean 2 u) = (m : ℝ) := by
  rw [isLatticePolygon_iff] at hP
  obtain ⟨⟨S, rfl⟩, hne⟩ := hP
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, AlgebraicGeometry.latticePolytope_empty] at hne
    exact Set.not_nonempty_empty hne
  exact ⟨S.sup' hS (fun z ↦ z 0 * u 0 + z 1 * u 1), supportVal_latticePolytope hS u⟩

/-- The normalized mixed area of two nonempty lattice polygons is a non-negative integer. -/
theorem IsLatticePolygon.exists_nat_eq_normMixedArea {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    ∃ m : ℕ, normMixedArea P Q = (m : ℝ) := by
  classical
  have hterm : ∀ u : Fin 2 → ℤ, ∃ k : ℤ,
      supportVal P (AlgebraicGeometry.intToEuclidean 2 u) *
        (latticeSegLength (outerSupportFace Q u) : ℝ) = (k : ℝ) := by
    intro u
    obtain ⟨m, hm⟩ := hP.exists_int_eq_supportVal u
    refine ⟨m * (latticeSegLength (outerSupportFace Q u) : ℤ), ?_⟩
    rw [hm]; push_cast; rfl
  choose c hc using hterm
  have hsum : normMixedArea P Q =
      ((∑ u ∈ primitiveOuterNormals Q, c u : ℤ) : ℝ) := by
    rw [normMixedArea_eq_sum_supportVal_mul_latticeSegLength_latticePolygon hP hQ]
    push_cast
    exact Finset.sum_congr rfl fun u _ ↦ hc u
  have hnonneg : 0 ≤ ∑ u ∈ primitiveOuterNormals Q, c u := by
    have hr := hP.normMixedArea_nonneg hQ
    rw [hsum] at hr
    exact_mod_cast hr
  have hcoe : ((∑ u ∈ primitiveOuterNormals Q, c u : ℤ) : ℝ) =
      (((∑ u ∈ primitiveOuterNormals Q, c u).toNat : ℕ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm
  exact ⟨(∑ u ∈ primitiveOuterNormals Q, c u).toNat, by rw [hsum, hcoe]⟩

/-- The normalized area of a nonempty lattice polygon is a non-negative integer. -/
theorem IsLatticePolygon.exists_nat_eq_normVol2 {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) : ∃ m : ℕ, normVol2 P = (m : ℝ) := by
  rw [← hP.normMixedArea_self]
  exact hP.exists_nat_eq_normMixedArea hP

/-- A nonempty lattice polygon that is not a lattice segment has normalized area at least `1`. -/
theorem IsLatticePolygon.one_le_normVol2_of_not_isLatticeSeg
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (hnot : ¬ IsLatticeSeg P) :
    1 ≤ normVol2 P := by
  obtain ⟨m, hm⟩ := hP.exists_nat_eq_normVol2
  have hm0 : m ≠ 0 := by
    intro h; subst h; simp only [Nat.cast_zero] at hm
    exact hnot (hP.eq_latticeSeg_of_normVol2_eq_zero hm)
  rw [hm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0

/-- Directional lattice width of a nonempty lattice polygon is a non-negative integer. -/
theorem IsLatticePolygon.exists_nat_eq_dirLatticeWidth {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (u : Fin 2 → ℤ) :
    ∃ w : ℕ, dirLatticeWidth u P = (w : ℝ) := by
  obtain ⟨a, ha⟩ := hP.exists_int_eq_supportVal u
  obtain ⟨b, hb⟩ := hP.exists_int_eq_supportVal (-u)
  have hwidth : dirLatticeWidth u P = ((a + b : ℤ) : ℝ) := by
    rw [dirLatticeWidth_def, dirWidth_def, ← map_neg (AlgebraicGeometry.intToEuclidean 2) u,
      ha, hb]
    push_cast; rfl
  obtain ⟨x, hx⟩ := hP.nonempty
  have h1 : inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u) ≤
      supportVal P (AlgebraicGeometry.intToEuclidean 2 u) := by
    rw [supportVal_def]
    exact le_csSup (bddAbove_inner_image hP.isBounded _) ⟨x, hx, rfl⟩
  have h2 : inner ℝ x (-AlgebraicGeometry.intToEuclidean 2 u) ≤
      supportVal P (-AlgebraicGeometry.intToEuclidean 2 u) := by
    rw [supportVal_def]
    exact le_csSup (bddAbove_inner_image hP.isBounded _) ⟨x, hx, rfl⟩
  have hnonneg_real : 0 ≤ dirLatticeWidth u P := by
    rw [dirLatticeWidth_def, dirWidth_def]
    linarith [show inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u) +
      inner ℝ x (-AlgebraicGeometry.intToEuclidean 2 u) = 0 by simp [inner_neg_right]]
  have hnonneg : 0 ≤ a + b := by
    rw [hwidth] at hnonneg_real
    exact_mod_cast hnonneg_real
  have hcoe : ((a + b : ℤ) : ℝ) = (((a + b).toNat : ℕ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm
  exact ⟨(a + b).toNat, by rw [hwidth, hcoe]⟩

/-- Direct computation of `dirLatticeWidth u (latticePolytope S)` via `sup'`. -/
theorem dirLatticeWidth_latticePolytope {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (u : Fin 2 → ℤ) :
    dirLatticeWidth u (AlgebraicGeometry.latticePolytope S) =
      (((S.sup' hS (fun z ↦ z 0 * u 0 + z 1 * u 1) +
        S.sup' hS (fun z ↦ z 0 * (-u 0) + z 1 * (-u 1)) : ℤ) : ℝ)) := by
  rw [dirLatticeWidth_def, dirWidth_def, ← map_neg (AlgebraicGeometry.intToEuclidean 2) u,
    supportVal_latticePolytope hS u, supportVal_latticePolytope hS (-u)]
  push_cast; rfl

/-! ### Support-value and directional-width invariance and linearity -/

/-- Support value shifts linearly under translation. -/
theorem supportVal_vadd (v : EuclideanSpace ℝ (Fin 2)) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hbdd : Bornology.IsBounded P) (u : EuclideanSpace ℝ (Fin 2)) :
    supportVal (v +ᵥ P) u = supportVal P u + inner ℝ v u := by
  have himg_ne : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' P).Nonempty := hP.image _
  have himg_v_ne : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' (v +ᵥ P)).Nonempty :=
    (hP.vadd_set).image _
  have himg_bdd := bddAbove_inner_image hbdd u
  rw [supportVal_def, supportVal_def]
  refine le_antisymm (csSup_le himg_v_ne ?_) ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only
    rw [vadd_eq_add, inner_add_left, add_comm (inner ℝ v u)]
    exact add_le_add (le_csSup himg_bdd ⟨x, hx, rfl⟩) le_rfl
  · rw [← le_sub_iff_add_le]
    refine csSup_le himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le]
    have hbdd_v : BddAbove ((fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y u) '' (v +ᵥ P)) := by
      refine ⟨sSup ((fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y u) '' P) + inner ℝ v u, ?_⟩
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      dsimp only
      rw [vadd_eq_add, inner_add_left, add_comm (inner ℝ v u)]
      exact add_le_add (le_csSup himg_bdd ⟨y, hy, rfl⟩) le_rfl
    calc inner ℝ x u + inner ℝ v u = inner ℝ (v +ᵥ x) u := by
          rw [vadd_eq_add, inner_add_left, add_comm]
      _ ≤ sSup ((fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ y u) '' (v +ᵥ P)) :=
          le_csSup hbdd_v ⟨v +ᵥ x, Set.vadd_mem_vadd_set hx, rfl⟩

/-- Directional width is translation-invariant. -/
theorem dirWidth_vadd (v : EuclideanSpace ℝ (Fin 2)) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hbdd : Bornology.IsBounded P) (u : EuclideanSpace ℝ (Fin 2)) :
    dirWidth u (v +ᵥ P) = dirWidth u P := by
  rw [dirWidth_def, dirWidth_def, supportVal_vadd v hP hbdd u, supportVal_vadd v hP hbdd (-u),
    inner_neg_right]
  ring

/-- Directional lattice width is invariant under lattice translations. -/
theorem dirLatticeWidth_latticeTranslate (u : Fin 2 → ℤ)
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P)
    (hPQ : IsLatticeTranslate P Q) :
    dirLatticeWidth u Q = dirLatticeWidth u P := by
  rw [isLatticeTranslate_iff] at hPQ
  rcases hPQ with ⟨b, rfl⟩
  rw [dirLatticeWidth_def, dirLatticeWidth_def]
  exact dirWidth_vadd _ hP.nonempty hP.isBounded _

/-- Directional width is symmetric under negation of direction. -/
theorem dirWidth_neg (u : EuclideanSpace ℝ (Fin 2)) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    dirWidth (-u) P = dirWidth u P := by
  rw [dirWidth_def, dirWidth_def, neg_neg, add_comm]

/-- Directional lattice width is symmetric under negation of direction. -/
theorem dirLatticeWidth_neg (u : Fin 2 → ℤ) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    dirLatticeWidth (-u) P = dirLatticeWidth u P := by
  rw [dirLatticeWidth_def, dirLatticeWidth_def, map_neg]; exact dirWidth_neg _ _

/-- Directional width of a singleton is zero. -/
@[simp]
theorem dirWidth_singleton (u x : EuclideanSpace ℝ (Fin 2)) : dirWidth u ({x} : Set _) = 0 := by
  rw [dirWidth_def, supportVal_def, supportVal_def, Set.image_singleton, Set.image_singleton,
    csSup_singleton, csSup_singleton, inner_neg_right, add_neg_cancel]

/-- Support value is Minkowski-linear on convex bodies. -/
theorem supportVal_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) :
    supportVal ((a • K + b • L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) u =
      a * supportVal (K : Set _) u + b * supportVal (L : Set _) u := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u := by fun_prop
  obtain ⟨x₀, hx₀, hx₀_max⟩ := K.isCompact.exists_isMaxOn K.nonempty hcont.continuousOn
  obtain ⟨y₀, hy₀, hy₀_max⟩ := L.isCompact.exists_isMaxOn L.nonempty hcont.continuousOn
  have hKx : supportVal (K : Set _) u = inner ℝ x₀ u := by
    rw [supportVal_def]
    refine le_antisymm (csSup_le (K.nonempty.image _) ?_)
      (le_csSup (bddAbove_inner_image K.isBounded u) ⟨x₀, hx₀, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx
  have hLy : supportVal (L : Set _) u = inner ℝ y₀ u := by
    rw [supportVal_def]
    refine le_antisymm (csSup_le (L.nonempty.image _) ?_)
      (le_csSup (bddAbove_inner_image L.isBounded u) ⟨y₀, hy₀, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩; exact hy₀_max hy
  rw [hKx, hLy, ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, supportVal_def]
  have hne : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z u) ''
      (a • (K : Set _) + b • (L : Set _))).Nonempty :=
    ⟨inner ℝ (a • x₀ + b • y₀) u, a • x₀ + b • y₀,
      Set.add_mem_add (Set.smul_mem_smul_set hx₀) (Set.smul_mem_smul_set hy₀), rfl⟩
  have hbdd : BddAbove ((fun z : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ z u) ''
      (a • (K : Set _) + b • (L : Set _))) := by
    refine ⟨a * inner ℝ x₀ u + b * inner ℝ y₀ u, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    simp only [inner_add_left, real_inner_smul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₀_max hx) ha)
      (mul_le_mul_of_nonneg_left (hy₀_max hy) hb)
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    simp only [inner_add_left, real_inner_smul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₀_max hx) ha)
      (mul_le_mul_of_nonneg_left (hy₀_max hy) hb)
  · refine le_csSup hbdd ⟨a • x₀ + b • y₀,
      Set.add_mem_add (Set.smul_mem_smul_set hx₀) (Set.smul_mem_smul_set hy₀), ?_⟩
    simp only [inner_add_left, real_inner_smul_left]

/-- Directional width is Minkowski-linear on convex bodies. -/
theorem dirWidth_add_smul (u : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    dirWidth u ((a • K + b • L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      a * dirWidth u (K : Set _) + b * dirWidth u (L : Set _) := by
  rw [dirWidth_def, dirWidth_def, dirWidth_def, supportVal_add_smul ha hb,
    supportVal_add_smul ha hb]
  ring

/-- Directional width is monotone under set inclusion. -/
theorem dirWidth_mono (u : EuclideanSpace ℝ (Fin 2)) {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hQbdd : Bornology.IsBounded Q) (hPQ : P ⊆ Q) :
    dirWidth u P ≤ dirWidth u Q := by
  rw [dirWidth_def, dirWidth_def, supportVal_def, supportVal_def, supportVal_def, supportVal_def]
  exact add_le_add
    (csSup_le_csSup (bddAbove_inner_image hQbdd u) (hP.image _) (Set.image_mono hPQ))
    (csSup_le_csSup (bddAbove_inner_image hQbdd (-u)) (hP.image _) (Set.image_mono hPQ))

/-- Support value of a closed line segment equals the maximum on its endpoints. -/
theorem supportVal_segment (a b u : EuclideanSpace ℝ (Fin 2)) :
    supportVal (segment ℝ a b) u = max (inner ℝ a u) (inner ℝ b u) := by
  rw [supportVal_def]
  have hseg_ne : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' segment ℝ a b).Nonempty :=
    ⟨_, a, left_mem_segment ℝ a b, rfl⟩
  have hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x u) '' segment ℝ a b) := by
    refine ⟨max (inner ℝ a u) (inner ℝ b u), ?_⟩
    rintro _ ⟨x, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
    simp only [inner_add_left, real_inner_smul_left]
    calc s * inner ℝ a u + t * inner ℝ b u
        ≤ s * max (inner ℝ a u) (inner ℝ b u) + t * max (inner ℝ a u) (inner ℝ b u) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = max (inner ℝ a u) (inner ℝ b u) := by rw [← add_mul, hst, one_mul]
  refine le_antisymm (csSup_le hseg_ne ?_) (max_le (le_csSup hbdd ⟨a, left_mem_segment ℝ a b, rfl⟩)
    (le_csSup hbdd ⟨b, right_mem_segment ℝ a b, rfl⟩))
  rintro _ ⟨x, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
  simp only [inner_add_left, real_inner_smul_left]
  calc s * inner ℝ a u + t * inner ℝ b u
      ≤ s * max (inner ℝ a u) (inner ℝ b u) + t * max (inner ℝ a u) (inner ℝ b u) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    _ = max (inner ℝ a u) (inner ℝ b u) := by rw [← add_mul, hst, one_mul]

/-- Directional lattice width of a lattice segment `latticeSeg a b`. -/
theorem dirLatticeWidth_latticeSeg (u a b : Fin 2 → ℤ) :
    dirLatticeWidth u (latticeSeg a b) =
      |(((b 0 - a 0) * u 0 + (b 1 - a 1) * u 1 : ℤ) : ℝ)| := by
  rw [dirLatticeWidth_def, dirWidth_def, latticeSeg_def, supportVal_segment, supportVal_segment]
  simp only [inner_neg_right, inner_intToEuclidean_fin2]
  rcases le_total ((a 0 * u 0 + a 1 * u 1 : ℤ) : ℝ) ((b 0 * u 0 + b 1 * u 1 : ℤ) : ℝ) with
      h | h
  · rw [max_eq_right h, max_eq_left (neg_le_neg h), abs_of_nonneg (by push_cast at h ⊢; linarith)]
    push_cast; ring
  · rw [max_eq_left h, max_eq_right (neg_le_neg h), abs_of_nonpos (by push_cast at h ⊢; linarith)]
    push_cast; ring

private lemma inner_unimodularLinear_intToEuclidean (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℤ) :
    inner ℝ (unimodularLinear A x) (AlgebraicGeometry.intToEuclidean 2 u) =
      inner ℝ x (AlgebraicGeometry.intToEuclidean 2
        ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ u)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    unimodularLinear_apply, ← Matrix.toEuclideanCLM_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_two, Matrix.map_apply, AlgebraicGeometry.intToEuclidean_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  push_cast; ring

/-- Directional lattice width pulls back by transpose under affine unimodular maps. -/
theorem dirLatticeWidth_image_unimodularAffine (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (b u : Fin 2 → ℤ) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) (hbdd : Bornology.IsBounded P) :
    dirLatticeWidth u (unimodularAffine A b '' P) =
      dirLatticeWidth ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ u) P := by
  have hP_img : (unimodularAffine A b '' P).Nonempty := hP.image _
  have hP_img_bdd : Bornology.IsBounded (unimodularAffine A b '' P) := by
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) ((A : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := ‖T‖ * R + ‖AlgebraicGeometry.intToEuclidean 2 b‖)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, unimodularAffine_apply]
    have hnormT : ‖unimodularLinear A x‖ ≤ ‖T‖ * ‖x‖ := by
      rw [unimodularLinear_apply, ← Matrix.toEuclideanCLM_apply]
      exact T.le_opNorm x
    calc ‖unimodularLinear A x + AlgebraicGeometry.intToEuclidean 2 b‖
        ≤ ‖unimodularLinear A x‖ + ‖AlgebraicGeometry.intToEuclidean 2 b‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖x‖ + ‖AlgebraicGeometry.intToEuclidean 2 b‖ := add_le_add hnormT le_rfl
      _ ≤ ‖T‖ * R + ‖AlgebraicGeometry.intToEuclidean 2 b‖ := by
          have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
          exact add_le_add (mul_le_mul_of_nonneg_left hxR (norm_nonneg T)) le_rfl
  have hsupp : ∀ v : Fin 2 → ℤ,
      supportVal (unimodularAffine A b '' P) (AlgebraicGeometry.intToEuclidean 2 v) =
        supportVal P (AlgebraicGeometry.intToEuclidean 2
          ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ v)) +
          inner ℝ (AlgebraicGeometry.intToEuclidean 2 b)
            (AlgebraicGeometry.intToEuclidean 2 v) := by
    intro v
    have hbdd_im := bddAbove_inner_image hP_img_bdd (AlgebraicGeometry.intToEuclidean 2 v)
    have hbdd_P := bddAbove_inner_image hbdd
      (AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ v))
    rw [supportVal_def, supportVal_def]
    refine le_antisymm (csSup_le (hP_img.image _) ?_) ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [unimodularAffine_apply, inner_add_left, inner_unimodularLinear_intToEuclidean]
      exact add_le_add (le_csSup hbdd_P ⟨x, hx, rfl⟩) le_rfl
    · rw [← le_sub_iff_add_le]
      refine csSup_le (hP.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [le_sub_iff_add_le]
      calc inner ℝ x (AlgebraicGeometry.intToEuclidean 2 ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ v)) +
            inner ℝ (AlgebraicGeometry.intToEuclidean 2 b) (AlgebraicGeometry.intToEuclidean 2 v)
          = inner ℝ (unimodularAffine A b x) (AlgebraicGeometry.intToEuclidean 2 v) := by
            rw [unimodularAffine_apply, inner_add_left, inner_unimodularLinear_intToEuclidean]
        _ ≤ sSup ((fun y : EuclideanSpace ℝ (Fin 2) ↦
              inner ℝ y (AlgebraicGeometry.intToEuclidean 2 v)) '' (unimodularAffine A b '' P)) :=
            le_csSup hbdd_im ⟨unimodularAffine A b x, ⟨x, hx, rfl⟩, rfl⟩
  rw [dirLatticeWidth_def, dirWidth_def, dirLatticeWidth_def, dirWidth_def,
    ← map_neg (AlgebraicGeometry.intToEuclidean 2) u,
    ← map_neg (AlgebraicGeometry.intToEuclidean 2) ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ u),
    hsupp u, hsupp (-u), Matrix.mulVec_neg, map_neg, map_neg, inner_neg_right]
  ring

/-- Unimodular invariance of directional lattice width with inverse-transpose direction. -/
theorem dirLatticeWidth_image_unimodularAffine_transpose_inv
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (b u : Fin 2 → ℤ)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty) (hbdd : Bornology.IsBounded P) :
    dirLatticeWidth (((LatticePolytope.transposeGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *ᵥ u)
        (unimodularAffine A b '' P) =
      dirLatticeWidth u P := by
  rw [dirLatticeWidth_image_unimodularAffine A b _ hP hbdd]
  have hmul : (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ
      (((LatticePolytope.transposeGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← LatticePolytope.coe_transposeGL A, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [hmul]

/-! ### Outer support faces and primitive planar vector helpers -/

/-- Outer support face of `latticePolytope S` along integer direction `u`. -/
theorem outerSupportFace_latticePolytope_eq {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty)
    (u : Fin 2 → ℤ) :
    outerSupportFace (AlgebraicGeometry.latticePolytope S) u =
      AlgebraicGeometry.latticePolytope
        (S.filter fun z ↦ z 0 * u 0 + z 1 * u 1 = S.sup' hS (fun w ↦ w 0 * u 0 + w 1 * u 1)) := by
  classical
  let P := AlgebraicGeometry.latticePolytope S
  have hP := isLatticePolygon_latticePolytope hS
  let Pb := hP.toConvexBody
  let M : ℤ := S.sup' hS (fun w ↦ w 0 * u 0 + w 1 * u 1)
  have hsupp : Pb.innerSupportFun (AlgebraicGeometry.intToEuclidean 2 u) = (M : ℝ) := by
    rw [← supportVal_coe_convexBody, hP.coe_toConvexBody]
    exact supportVal_latticePolytope hS u
  have hface := Convex.isFace_supportFaceSet P (AlgebraicGeometry.intToEuclidean 2 u)
  rw [outerSupportFace_def]
  apply Set.Subset.antisymm
  · rw [hface.eq_convexHull_extremePoints hP.isPolytope]
    change convexHull ℝ (P.extremePoints ℝ ∩ Convex.supportFaceSet P _) ⊆
      AlgebraicGeometry.latticePolytope _
    rw [AlgebraicGeometry.latticePolytope_def]
    refine convexHull_mono ?_
    rintro x ⟨hx_ext, hx_face⟩
    have hx_inner : inner ℝ x (AlgebraicGeometry.intToEuclidean 2 u) = (M : ℝ) := by
      rw [← hsupp]
      exact (Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun Pb
        (AlgebraicGeometry.intToEuclidean 2 u) x).mp (hP.coe_toConvexBody.symm ▸ hx_face) |>.2
    dsimp only [P] at hx_ext
    rw [AlgebraicGeometry.latticePolytope_def] at hx_ext
    rcases extremePoints_convexHull_subset hx_ext with ⟨z, hz, rfl⟩
    rw [Finset.mem_coe] at hz
    refine ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, ?_⟩), rfl⟩
    rw [inner_intToEuclidean_fin2] at hx_inner
    exact_mod_cast hx_inner
  · rw [AlgebraicGeometry.latticePolytope_def]
    refine convexHull_min ?_ (Convex.convex_supportFaceSet hP.convex _)
    rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hz
    rw [← hP.coe_toConvexBody, Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun]
    exact ⟨by
        change AlgebraicGeometry.intToEuclidean 2 z ∈ (hP.toConvexBody : Set _)
        rw [hP.coe_toConvexBody]
        exact AlgebraicGeometry.intToEuclidean_mem_latticePolytope hz.1,
      by rw [hsupp, inner_intToEuclidean_fin2, hz.2]⟩

/-- Nontriviality criterion for `latticePolytope T`. -/
theorem nontrivial_latticePolytope_iff {T : Finset (Fin 2 → ℤ)} :
    (AlgebraicGeometry.latticePolytope T).Nontrivial ↔ ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  constructor
  · intro hnt
    by_contra hnone
    push Not at hnone
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [AlgebraicGeometry.latticePolytope_empty] at hnt
      obtain ⟨x, hx, _, _, _⟩ := hnt
      exact hx
    · obtain ⟨a, ha⟩ := hT
      have hTeq : T = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hnone b hb a ha⟩
      rw [hTeq, AlgebraicGeometry.latticePolytope_singleton] at hnt
      obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      exact hxy (by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy])
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨AlgebraicGeometry.intToEuclidean 2 a,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope ha,
      AlgebraicGeometry.intToEuclidean 2 b,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope hb,
      fun h ↦ hab (AlgebraicGeometry.intToEuclidean_injective 2 h)⟩

/-- A primitive planar vector has coprime coordinates. -/
theorem int_gcd_eq_of_isPrimitiveVec {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u) :
    (u 0).gcd (u 1) = 1 := by
  have hp := LatticePolytope.isPrimitiveVec_iff.mp hu
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.gcd_insert, Finset.gcd_singleton] at hp
  simp only [normalize_apply, normUnit_eq_one, Units.val_one, mul_one] at hp
  rw [Int.gcd_def]
  exact (show GCDMonoid.gcd (u 0).natAbs (u 1).natAbs =
    (u 0).natAbs.gcd (u 1).natAbs from rfl).symm.trans hp

/-- Two primitive planar vectors with zero determinant coincide up to sign. -/
theorem int_prim_eq_or_neg_of_det_zero {u v : Fin 2 → ℤ}
    (hu : LatticePolytope.IsPrimitiveVec u) (hv : LatticePolytope.IsPrimitiveVec v)
    (hdet : u 0 * v 1 - u 1 * v 0 = 0) : v = u ∨ v = -u := by
  have hgcd : (u 0).gcd (u 1) = 1 := int_gcd_eq_of_isPrimitiveVec hu
  have hbez := Int.gcd_eq_gcd_ab (u 0) (u 1)
  rw [hgcd, Int.natCast_one] at hbez
  let a := (u 0).gcdA (u 1)
  let b := (u 0).gcdB (u 1)
  let k : ℤ := v 0 * a + v 1 * b
  have hvu : v = k • u := by
    ext i
    fin_cases i
    · have h0 : v 0 = (v 0 * a + v 1 * b) * u 0 := by
        calc v 0 = v 0 * (u 0 * a + u 1 * b) := by rw [← hbez, mul_one]
          _ = (v 0 * a + v 1 * b) * u 0 + (u 0 * v 1 - u 1 * v 0) * (-b) := by ring
          _ = (v 0 * a + v 1 * b) * u 0 := by rw [hdet]; ring
      simpa [k, smul_eq_mul] using h0
    · have h1 : v 1 = (v 0 * a + v 1 * b) * u 1 := by
        calc v 1 = v 1 * (u 0 * a + u 1 * b) := by rw [← hbez, mul_one]
          _ = (v 0 * a + v 1 * b) * u 1 + (u 0 * v 1 - u 1 * v 0) * a := by ring
          _ = (v 0 * a + v 1 * b) * u 1 := by rw [hdet]; ring
      simpa [k, smul_eq_mul] using h1
  rcases hv.eq_one_or_neg_one_of_eq_smul hvu with hk | hk <;> [left; right] <;>
    simpa [hk] using hvu

end Papers.arxiv_2602_16104
