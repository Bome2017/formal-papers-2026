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

public import Papers.arxiv_2602_16104.Preliminaries

/-!
# Direction Invariance, Continuous Diagram, and Arithmetic Gap

This module formalizes the first half of Section 4 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`): unimodular direction invariance of the discrete diagram,
the continuous diagram characterization for planar convex bodies, and the arithmetic lower-bound
gap on nonzero normalized mixed areas.

## Main declarations

- `dirLatticeWidth_zero_imp_normMixedArea_zero`: vanishing of mixed area when both directional
  lattice widths vanish along a nonzero integer direction.
- `discreteDiagram_eq_e2`, `discreteDiagram_eq_of_isPrimitiveVec`,
  `diagramSection_eq_of_isPrimitiveVec`, `diagramSection_comm`: unimodular direction invariance and
  symmetry of the discrete diagram $\Phi$ and its sections $\Phi_{w_1, w_2}$.
- `continuousDiagram_eq`: characterization of the continuous diagram for planar convex bodies.
- `prop_4_2_diagram_gap`, `normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le`: arithmetic
  lower-bound gap on nonzero normalized mixed areas and small-mixed-area segment dichotomy.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 4: `discreteDiagram_eq_e2`, `discreteDiagram_eq_of_isPrimitiveVec`,
  `diagramSection_eq_of_isPrimitiveVec`, `dirLatticeWidth_zero_imp_normMixedArea_zero`.
- Section 4, Remark 4.1: `continuousDiagram_eq`.
- Section 4: `prop_4_2_diagram_gap`,
  `normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le`.

## Formalization Notes

None in this module (see `DiscreteDiagramSemigroup.lean` and `README.md#formalization-notes` for
Proposition 4.3).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Lattice-polygon, directional-width, and primitive-vector helpers -/

private lemma dirWidth_nonneg {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Nonempty)
    (hbdd : Bornology.IsBounded P) (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dirWidth u P := by
  obtain ⟨x, hx⟩ := hP
  have h1 : inner ℝ x u ≤ supportVal P u := by
    rw [supportVal_def]
    exact le_csSup (bddAbove_inner_image hbdd u) ⟨x, hx, rfl⟩
  have h2 : inner ℝ x (-u) ≤ supportVal P (-u) := by
    rw [supportVal_def]
    exact le_csSup (bddAbove_inner_image hbdd (-u)) ⟨x, hx, rfl⟩
  rw [dirWidth_def]
  linarith [show inner ℝ x u + inner ℝ x (-u) = 0 by simp [inner_neg_right]]

private lemma vectorSpan_le_orthogonal_of_dirWidth_zero
    {u : EuclideanSpace ℝ (Fin 2)} (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hKu : dirWidth u (K : Set _) = 0) :
    vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 2))) ≤ (ℝ ∙ u)ᗮ := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hbdd_u := bddAbove_inner_image K.isBounded u
  have hbdd_nu := bddAbove_inner_image K.isBounded (-u)
  have hxu : inner ℝ x u ≤ supportVal (K : Set _) u := by
    rw [supportVal_def]; exact le_csSup hbdd_u ⟨x, hx, rfl⟩
  have hyu : inner ℝ y u ≤ supportVal (K : Set _) u := by
    rw [supportVal_def]; exact le_csSup hbdd_u ⟨y, hy, rfl⟩
  have hxnu : -inner ℝ x u ≤ supportVal (K : Set _) (-u) := by
    rw [← inner_neg_right, supportVal_def]; exact le_csSup hbdd_nu ⟨x, hx, rfl⟩
  have hynu : -inner ℝ y u ≤ supportVal (K : Set _) (-u) := by
    rw [← inner_neg_right, supportVal_def]; exact le_csSup hbdd_nu ⟨y, hy, rfl⟩
  rw [dirWidth_def] at hKu
  have hxy : inner ℝ x u = inner ℝ y u := by linarith
  change inner ℝ (x - y) u = 0
  rw [inner_sub_left, hxy, sub_self]

private lemma dirWidth_zero_imp_normMixedArea_zero
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hKu : dirWidth u (K : Set _) = 0) (hLu : dirWidth u (L : Set _) = 0) :
    normMixedArea (K : Set _) (L : Set _) = 0 := by
  rw [normMixedArea_def]
  let Ks : Set (EuclideanSpace ℝ (Fin 2)) := K
  let Ls : Set (EuclideanSpace ℝ (Fin 2)) := L
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![Ks, Ls] i) = Ks + Ls := by
    rw [Fin.sum_univ_two]; rfl
  have hle : vectorSpan ℝ (Ks + Ls) ≤ (ℝ ∙ u)ᗮ := by
    rw [Convex.vectorSpan_add_eq_sup K.nonempty L.nonempty]
    exact sup_le (vectorSpan_le_orthogonal_of_dirWidth_zero K hKu)
      (vectorSpan_le_orthogonal_of_dirWidth_zero L hLu)
  have horth_rank : Module.finrank ℝ (ℝ ∙ u)ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h1
    omega
  have hlt : Module.finrank ℝ (vectorSpan ℝ (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      ![Ks, Ls] i)) < (Finset.univ : Finset (Fin 2)).card := by
    rw [hsum, Finset.card_univ, Fintype.card_fin]
    exact (Submodule.finrank_mono hle).trans_lt (by omega)
  rw [Convex.mixedVolume_eq_zero_of_finrank_lt_card ![Ks, Ls]
    (fun i ↦ by fin_cases i <;> [exact K.nonempty; exact L.nonempty])
    (fun i ↦ by fin_cases i <;> [exact K.isCompact; exact L.isCompact])
    (fun i ↦ by fin_cases i <;> [exact K.convex; exact L.convex]) hlt, mul_zero]

private lemma exists_gl_transpose_mulVec_eq_e2 {u : Fin 2 → ℤ}
    (hu : LatticePolytope.IsPrimitiveVec u) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ u = ![0, 1] := by
  have hgcd : (u 0).gcd (u 1) = 1 := int_gcd_eq_of_isPrimitiveVec hu
  have hbez := Int.gcd_eq_gcd_ab (u 0) (u 1)
  rw [hgcd, Int.natCast_one] at hbez
  let a := (u 0).gcdA (u 1)
  let b := (u 0).gcdB (u 1)
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then u 1 else a)
    else (if j = 0 then -u 0 else b)
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change u 1 * b - a * (-u 0) = 1
    linarith
  obtain ⟨A, hA⟩ := LatticePolytope.exists_gl_of_abs_det_eq_one (Or.inl hdet)
  refine ⟨A, ?_⟩
  rw [hA]
  ext i
  fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  · ring
  · linarith

private lemma IsLatticePolygon.vadd_intToEuclidean {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (b : Fin 2 → ℤ) :
    IsLatticePolygon (AlgebraicGeometry.intToEuclidean 2 b +ᵥ P) := by
  have heq : AlgebraicGeometry.intToEuclidean 2 b +ᵥ P = unimodularAffine 1 b '' P := by
    ext y
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, unimodularAffine_apply,
      unimodularLinear_one]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [add_comm] using hxy⟩⟩
  rw [heq]
  exact hP.image_unimodularAffine 1 b

/-! ### Direction invariance and zero-width vanishing -/

/-- If two nonempty lattice polygons both have zero directional lattice width along a nonzero
integer vector `u`, then their normalized mixed area vanishes. -/
theorem dirLatticeWidth_zero_imp_normMixedArea_zero
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P)
    (hQ : IsLatticePolygon Q) {u : Fin 2 → ℤ} (hu : u ≠ 0)
    (hPu : dirLatticeWidth u P = 0) (hQu : dirLatticeWidth u Q = 0) :
    normMixedArea P Q = 0 := by
  have huE : AlgebraicGeometry.intToEuclidean 2 u ≠ 0 := by
    simpa [AlgebraicGeometry.intToEuclidean_eq_zero_iff] using hu
  rw [dirLatticeWidth_def, ← hP.coe_toConvexBody] at hPu
  rw [dirLatticeWidth_def, ← hQ.coe_toConvexBody] at hQu
  simpa [hP.coe_toConvexBody, hQ.coe_toConvexBody] using
    dirWidth_zero_imp_normMixedArea_zero huE hP.toConvexBody hQ.toConvexBody hPu hQu

/-- The discrete diagram along any primitive integer vector `u` coincides with the discrete
diagram along `e₂ = ![0, 1]`. -/
theorem discreteDiagram_eq_e2 {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u) :
    discreteDiagram u = discreteDiagram ![0, 1] := by
  obtain ⟨A, hA⟩ := exists_gl_transpose_mulVec_eq_e2 hu
  have hAinv : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ
      ![0, 1] = u := by
    rw [← hA, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]
  ext t
  simp only [mem_discreteDiagram_iff]
  constructor
  · rintro ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
    refine ⟨unimodularAffine A⁻¹ 0 '' P, unimodularAffine A⁻¹ 0 '' Q,
      hP.image_unimodularAffine A⁻¹ 0, hQ.image_unimodularAffine A⁻¹ 0, ?_, ?_, ?_⟩
    · rw [dirLatticeWidth_image_unimodularAffine A⁻¹ 0 ![0, 1] hP.nonempty hP.isBounded,
        hAinv, hw1]
    · rw [normMixedArea_image_unimodularAffine, hv]
    · rw [dirLatticeWidth_image_unimodularAffine A⁻¹ 0 ![0, 1] hQ.nonempty hQ.isBounded,
        hAinv, hw2]
  · rintro ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
    refine ⟨unimodularAffine A 0 '' P, unimodularAffine A 0 '' Q,
      hP.image_unimodularAffine A 0, hQ.image_unimodularAffine A 0, ?_, ?_, ?_⟩
    · rw [dirLatticeWidth_image_unimodularAffine A 0 u hP.nonempty hP.isBounded, hA, hw1]
    · rw [normMixedArea_image_unimodularAffine, hv]
    · rw [dirLatticeWidth_image_unimodularAffine A 0 u hQ.nonempty hQ.isBounded, hA, hw2]

/-- The discrete diagram is independent of the choice of primitive direction `u`. -/
theorem discreteDiagram_eq_of_isPrimitiveVec {u u' : Fin 2 → ℤ}
    (hu : LatticePolytope.IsPrimitiveVec u) (hu' : LatticePolytope.IsPrimitiveVec u') :
    discreteDiagram u = discreteDiagram u' :=
  (discreteDiagram_eq_e2 hu).trans (discreteDiagram_eq_e2 hu').symm

/-- Every section `diagramSection u w₁ w₂` is independent of the choice of primitive direction
`u`. -/
theorem diagramSection_eq_of_isPrimitiveVec {u u' : Fin 2 → ℤ}
    (hu : LatticePolytope.IsPrimitiveVec u) (hu' : LatticePolytope.IsPrimitiveVec u')
    (w₁ w₂ : ℕ) :
    diagramSection u w₁ w₂ = diagramSection u' w₁ w₂ := by
  rw [diagramSection_def, diagramSection_def, discreteDiagram_eq_of_isPrimitiveVec hu hu']

/-- Symmetry of the discrete diagram section in `(w₁, w₂)`. -/
theorem diagramSection_comm (u : Fin 2 → ℤ) (w₁ w₂ : ℕ) :
    diagramSection u w₁ w₂ = diagramSection u w₂ w₁ := by
  ext v
  simp only [mem_diagramSection_iff, mem_discreteDiagram_iff]
  constructor <;> rintro ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
  · exact ⟨Q, P, hQ, hP, hw2, hv.trans (normMixedArea_comm P Q), hw1⟩
  · exact ⟨Q, P, hQ, hP, hw2, hv.trans (normMixedArea_comm P Q), hw1⟩

/-! ### Continuous diagram -/

private noncomputable def convexBodySegment (a b : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := segment ℝ a b
  convex' := convex_segment a b
  isCompact' := by
    rw [← convexHull_pair]
    exact ((Set.toFinite {a, b}).isCompact_convexHull ℝ)
  nonempty' := ⟨a, left_mem_segment ℝ a b⟩

private lemma exists_convexBody_segment_pair_of_pos_right
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) {w₁ v w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hv : 0 ≤ v) (hw₂ : 0 < w₂) :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      dirWidth u (K : Set _) = w₁ ∧
        normMixedArea (K : Set _) (L : Set _) = v ∧
        dirWidth u (L : Set _) = w₂ := by
  let nu : ℝ := ‖u‖ ^ 2
  have hnu_pos : 0 < nu := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = nu := by
    have h1 : ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    dsimp only [nu]
    linarith
  let e_u : EuclideanSpace ℝ (Fin 2) := nu⁻¹ • u
  have heu_inner : inner ℝ e_u u = 1 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ hnu_pos.ne'
  let e_perp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have heperp_inner : inner ℝ e_perp u = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e_perp, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let x : EuclideanSpace ℝ (Fin 2) := (v / w₂) • e_perp + w₁ • e_u
  let y : EuclideanSpace ℝ (Fin 2) := w₂ • e_u
  have hxu : inner ℝ x u = w₁ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, heperp_inner, heu_inner]
    ring
  have hyu : inner ℝ y u = w₂ := by
    rw [real_inner_smul_left, heu_inner, mul_one]
  refine ⟨convexBodySegment 0 x, convexBodySegment 0 y, ?_, ?_, ?_⟩
  · change dirWidth u (segment ℝ 0 x) = w₁
    rw [dirWidth_def, supportVal_segment, supportVal_segment, inner_neg_right, inner_neg_right,
      inner_zero_left, neg_zero, hxu, max_eq_right hw₁, max_eq_left (neg_nonpos.mpr hw₁),
      add_zero]
  · change normMixedArea (segment ℝ 0 x) (segment ℝ 0 y) = v
    rw [normMixedArea_segment_zero]
    have hdet : x 0 * y 1 - x 1 * y 0 = -v := by
      have hx0 : x 0 = (v / w₂) * (-u 1) + w₁ * (nu⁻¹ * u 0) := by
        simp [x, e_perp, e_u]
      have hx1 : x 1 = (v / w₂) * u 0 + w₁ * (nu⁻¹ * u 1) := by
        simp [x, e_perp, e_u]
      have hy0 : y 0 = w₂ * (nu⁻¹ * u 0) := by simp [y, e_u]
      have hy1 : y 1 = w₂ * (nu⁻¹ * u 1) := by simp [y, e_u]
      rw [hx0, hx1, hy0, hy1]
      calc ((v / w₂) * (-u 1) + w₁ * (nu⁻¹ * u 0)) * (w₂ * (nu⁻¹ * u 1)) -
            ((v / w₂) * u 0 + w₁ * (nu⁻¹ * u 1)) * (w₂ * (nu⁻¹ * u 0))
          = -(v / w₂ * w₂) * (nu⁻¹ * (u 0 ^ 2 + u 1 ^ 2)) := by ring
        _ = -v := by
            rw [div_mul_cancel₀ _ hw₂.ne', hu_sq, inv_mul_cancel₀ hnu_pos.ne', mul_one]
    rw [hdet, abs_neg, abs_of_nonneg hv]
  · change dirWidth u (segment ℝ 0 y) = w₂
    rw [dirWidth_def, supportVal_segment, supportVal_segment, inner_neg_right, inner_neg_right,
      inner_zero_left, neg_zero, hyu, max_eq_right hw₂.le, max_eq_left (neg_nonpos.mpr hw₂.le),
      add_zero]

/-- Characterization of the continuous diagram of directional widths and normalized mixed area
for planar convex bodies along any nonzero direction `u`. -/
theorem continuousDiagram_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    continuousDiagram u =
      {t : ℝ × ℝ × ℝ |
        0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2 ∧ (t.1 = 0 ∧ t.2.2 = 0 → t.2.1 = 0)} := by
  ext ⟨w₁, v, w₂⟩
  simp only [mem_continuousDiagram_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, L, heq⟩
    have hw1 : w₁ = dirWidth u (K : Set _) := congrArg Prod.fst heq
    have hv : v = normMixedArea (K : Set _) (L : Set _) :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
    have hw2 : w₂ = dirWidth u (L : Set _) :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
    refine ⟨hw1 ▸ dirWidth_nonneg K.nonempty K.isBounded u,
      hv ▸ normMixedArea_nonneg K L,
      hw2 ▸ dirWidth_nonneg L.nonempty L.isBounded u, ?_⟩
    rintro ⟨hw1_0, hw2_0⟩
    rw [hv]
    exact dirWidth_zero_imp_normMixedArea_zero hu K L (hw1 ▸ hw1_0) (hw2 ▸ hw2_0)
  · rintro ⟨hw₁, hv, hw₂, hzero⟩
    by_cases hboth : w₁ = 0 ∧ w₂ = 0
    · rcases hboth with ⟨rfl, rfl⟩
      have hv0 : v = 0 := hzero ⟨rfl, rfl⟩
      subst hv0
      refine ⟨0, 0, ?_⟩
      have h0coe : ((0 : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
        rw [ConvexBody.coe_zero, Set.singleton_zero]
      have hmv0 : normMixedArea ({0} : Set (EuclideanSpace ℝ (Fin 2)))
          ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [← h0coe]
        exact (normMixedArea_eq_zero_iff 0 0).mpr (Or.inl ⟨0, h0coe⟩)
      rw [h0coe, dirWidth_singleton, hmv0]
    · by_cases hw₂_pos : 0 < w₂
      · obtain ⟨K, L, hK, hKL, hL⟩ :=
          exists_convexBody_segment_pair_of_pos_right hu hw₁ hv hw₂_pos
        exact ⟨K, L, by rw [hK, hKL, hL]⟩
      · have hw₂_0 : w₂ = 0 := le_antisymm (not_lt.mp hw₂_pos) hw₂
        have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (fun h ↦ hboth ⟨h.symm, hw₂_0⟩)
        obtain ⟨K, L, hK, hKL, hL⟩ :=
          exists_convexBody_segment_pair_of_pos_right hu hw₂ hv hw₁_pos
        exact ⟨L, K, by rw [hL, normMixedArea_comm, hKL, hK]⟩

/-! ### Arithmetic gap on mixed area -/

private lemma exists_latticeSeg_of_dirLatticeWidth_e2 {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) {w : ℕ} (hw : (w : ℝ) = dirLatticeWidth ![0, 1] P) :
    ∃ (b : Fin 2 → ℤ) (xP : ℤ),
      latticeSeg 0 ![xP, (w : ℤ)] ⊆ AlgebraicGeometry.intToEuclidean 2 b +ᵥ P := by
  classical
  rw [isLatticePolygon_iff] at hP
  obtain ⟨⟨S, rfl⟩, hPne⟩ := hP
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, AlgebraicGeometry.latticePolytope_empty] at hPne
    exact Set.not_nonempty_empty hPne
  obtain ⟨z_max, hz_max, hmax_eq⟩ := S.exists_mem_eq_sup' hS (fun z : Fin 2 → ℤ ↦ z 1)
  obtain ⟨z_min, hz_min, hmin_eq⟩ := S.exists_mem_eq_inf' hS (fun z : Fin 2 → ℤ ↦ z 1)
  have hsup1 : S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * (![0, 1] : Fin 2 → ℤ) 0 +
      z 1 * (![0, 1] : Fin 2 → ℤ) 1) = z_max 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add]
    exact hmax_eq
  have hsup2 : S.sup' hS (fun z : Fin 2 → ℤ ↦ z 0 * (-(![0, 1] : Fin 2 → ℤ) 0) +
      z 1 * (-(![0, 1] : Fin 2 → ℤ) 1)) = -z_min 1 := by
    let g : (Fin 2 → ℤ) → ℤ := fun z ↦ z 0 * (-(![0, 1] : Fin 2 → ℤ) 0) +
      z 1 * (-(![0, 1] : Fin 2 → ℤ) 1)
    change S.sup' hS g = -z_min 1
    refine le_antisymm (Finset.sup'_le _ _ fun z hz ↦ ?_) ?_
    · have hle := Finset.inf'_le (fun y : Fin 2 → ℤ ↦ y 1) hz
      rw [hmin_eq] at hle
      have hgz : g z = -z 1 := by simp [g]
      linarith
    · have hge := Finset.le_sup' g hz_min
      have hgz : g z_min = -z_min 1 := by simp [g]
      linarith
  have hw_eq : (w : ℤ) = z_max 1 - z_min 1 := by
    rw [dirLatticeWidth_latticePolytope hS ![0, 1], hsup1, hsup2] at hw
    have hw' : ((w : ℤ) : ℝ) = ((z_max 1 + -z_min 1 : ℤ) : ℝ) := by simpa using hw
    linarith [show (w : ℤ) = z_max 1 + -z_min 1 from Int.cast_injective hw']
  let P' := AlgebraicGeometry.intToEuclidean 2 (-z_min) +ᵥ AlgebraicGeometry.latticePolytope S
  have hP'_conv : Convex ℝ P' := (AlgebraicGeometry.convex_latticePolytope S).vadd _
  have h0_mem : AlgebraicGeometry.intToEuclidean 2 (0 : Fin 2 → ℤ) ∈ P' := by
    refine ⟨AlgebraicGeometry.intToEuclidean 2 z_min,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope hz_min, ?_⟩
    simp [vadd_eq_add]
  have h1_mem : AlgebraicGeometry.intToEuclidean 2 ![z_max 0 - z_min 0, (w : ℤ)] ∈ P' := by
    refine ⟨AlgebraicGeometry.intToEuclidean 2 z_max,
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope hz_max, ?_⟩
    simp only [vadd_eq_add, ← map_add]
    congr 1
    ext i
    fin_cases i
    · simp [sub_eq_add_neg, add_comm]
    · simp [hw_eq, sub_eq_add_neg, add_comm]
  refine ⟨-z_min, z_max 0 - z_min 0, ?_⟩
  rw [latticeSeg_def]
  exact hP'_conv.segment_subset h0_mem h1_mem

private lemma isLatticeSeg_of_vadd_intToEuclidean {P : Set (EuclideanSpace ℝ (Fin 2))}
    (b : Fin 2 → ℤ) (h : IsLatticeSeg (AlgebraicGeometry.intToEuclidean 2 b +ᵥ P)) :
    IsLatticeSeg P := by
  obtain ⟨c₁, c₂, hc⟩ := isLatticeSeg_iff.mp h
  refine isLatticeSeg_iff.mpr ⟨c₁ - b, c₂ - b, ?_⟩
  ext x
  have hvadd : x ∈ P ↔ AlgebraicGeometry.intToEuclidean 2 b +ᵥ x ∈
      AlgebraicGeometry.intToEuclidean 2 b +ᵥ P :=
    ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦
      (by simpa [vadd_eq_add] using hyx : y = x) ▸ hy⟩
  rw [hvadd, hc, latticeSeg_def, latticeSeg_def, segment_eq_image, segment_eq_image]
  simp only [Set.mem_image, Set.mem_Icc, vadd_eq_add, map_sub]
  constructor
  · rintro ⟨t, ht, htx⟩
    refine ⟨t, ht, ?_⟩
    have hid : (1 - t) • AlgebraicGeometry.intToEuclidean 2 b +
        t • AlgebraicGeometry.intToEuclidean 2 b = AlgebraicGeometry.intToEuclidean 2 b := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [smul_sub, smul_sub, sub_add_sub_comm, hid, htx, add_sub_cancel_left]
  · rintro ⟨t, ht, htx⟩
    refine ⟨t, ht, ?_⟩
    have hid : (1 - t) • AlgebraicGeometry.intToEuclidean 2 b +
        t • AlgebraicGeometry.intToEuclidean 2 b = AlgebraicGeometry.intToEuclidean 2 b := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - t) • AlgebraicGeometry.intToEuclidean 2 c₁ +
          t • AlgebraicGeometry.intToEuclidean 2 c₂
        = ((1 - t) • (AlgebraicGeometry.intToEuclidean 2 c₁ -
              AlgebraicGeometry.intToEuclidean 2 b) +
            t • (AlgebraicGeometry.intToEuclidean 2 c₂ - AlgebraicGeometry.intToEuclidean 2 b)) +
          ((1 - t) • AlgebraicGeometry.intToEuclidean 2 b +
            t • AlgebraicGeometry.intToEuclidean 2 b) := by
          rw [smul_sub, smul_sub]; abel
      _ = x + AlgebraicGeometry.intToEuclidean 2 b := by rw [htx, hid]
      _ = AlgebraicGeometry.intToEuclidean 2 b + x := add_comm _ _

/-- Strong dichotomy from the proof of Proposition 4.2 in direction `e₂`:
when `0 < v < gcd w₁ w₂`, either `P` is a lattice segment with `w₁ / gcd w₁ w₂ ≤ v`, or
`w₂ / gcd w₁ w₂ ≤ v`. -/
theorem normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q)
    {w₁ w₂ v : ℕ} (hw₁_pos : 0 < w₁) (hw₂_pos : 0 < w₂)
    (hw₁ : (w₁ : ℝ) = dirLatticeWidth ![0, 1] P)
    (hw₂ : (w₂ : ℝ) = dirLatticeWidth ![0, 1] Q)
    (hv : (v : ℝ) = normMixedArea P Q)
    (hv_pos : 0 < v) (hv_lt_d : v < Nat.gcd w₁ w₂) :
    (IsLatticeSeg P ∧ w₁ / Nat.gcd w₁ w₂ ≤ v) ∨ (w₂ / Nat.gcd w₁ w₂ ≤ v) := by
  set d := Nat.gcd w₁ w₂
  obtain ⟨bP, xP, hIP_sub⟩ := exists_latticeSeg_of_dirLatticeWidth_e2 hP hw₁
  obtain ⟨bQ, xQ, hIQ_sub⟩ := exists_latticeSeg_of_dirLatticeWidth_e2 hQ hw₂
  let P' := AlgebraicGeometry.intToEuclidean 2 bP +ᵥ P
  let Q' := AlgebraicGeometry.intToEuclidean 2 bQ +ᵥ Q
  have hP' : IsLatticePolygon P' := hP.vadd_intToEuclidean bP
  have hQ' : IsLatticePolygon Q' := hQ.vadd_intToEuclidean bQ
  have hv' : normMixedArea P' Q' = (v : ℝ) := by
    rw [normMixedArea_vadd, ← hv]
  have hIP_lat : IsLatticePolygon (latticeSeg 0 ![xP, (w₁ : ℤ)]) := isLatticePolygon_latticeSeg _ _
  have hIQ_lat : IsLatticePolygon (latticeSeg 0 ![xQ, (w₂ : ℤ)]) := isLatticePolygon_latticeSeg _ _
  have hmono_seg : normMixedArea (latticeSeg 0 ![xP, (w₁ : ℤ)])
      (latticeSeg 0 ![xQ, (w₂ : ℤ)]) ≤ (v : ℝ) := by
    rw [← hv', ← hIP_lat.coe_toConvexBody, ← hIQ_lat.coe_toConvexBody,
      ← hP'.coe_toConvexBody, ← hQ'.coe_toConvexBody]
    exact normMixedArea_mono (by simpa using hIP_sub) (by simpa using hIQ_sub)
  rw [normMixedArea_latticeSeg_zero] at hmono_seg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmono_seg
  let Δ : ℤ := xP * (w₂ : ℤ) - (w₁ : ℤ) * xQ
  have hΔ_le : Δ.natAbs ≤ v := by
    have hcast : ((Δ.natAbs : ℕ) : ℝ) = |((xP * (w₂ : ℤ) - (w₁ : ℤ) * xQ : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [Int.cast_sub, Int.cast_mul] at hcast
    rw [← hcast] at hmono_seg
    exact_mod_cast hmono_seg
  have hd_dvd_Δ : d ∣ Δ.natAbs := by
    rw [← Int.natCast_dvd]
    have hd1 : (d : ℤ) ∣ (w₁ : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_left w₁ w₂)
    have hd2 : (d : ℤ) ∣ (w₂ : ℤ) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right w₁ w₂)
    exact dvd_sub (dvd_mul_of_dvd_right hd2 xP) (dvd_mul_of_dvd_left hd1 xQ)
  have hΔ_zero : Δ = 0 := by
    by_contra hΔ_ne
    have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hle : d ≤ Δ.natAbs := Nat.le_of_dvd hpos hd_dvd_Δ
    omega
  have hx_eq : xP * (w₂ : ℤ) = (w₁ : ℤ) * xQ := sub_eq_zero.mp hΔ_zero
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left w₂ hw₁_pos
  have hcop : Nat.Coprime (w₁ / d) (w₂ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hw1_eq : (w₁ : ℤ) = ((w₁ / d : ℕ) : ℤ) * (d : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left w₁ w₂)]
  have hw2_eq : (w₂ : ℤ) = ((w₂ / d : ℕ) : ℤ) * (d : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right w₁ w₂)]
  have hw₁_div_dvd : (w₁ / d) ∣ Int.gcd xP (w₁ : ℤ) := by
    refine Nat.dvd_gcd ?_ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left w₁ w₂))
    have hmul_abs : xP.natAbs * (w₂ / d) = (w₁ / d) * xQ.natAbs := by
      have hdiv_d : xP * ((w₂ / d : ℕ) : ℤ) = ((w₁ / d : ℕ) : ℤ) * xQ := by
        have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        apply mul_right_cancel₀ hd_ne
        calc xP * ((w₂ / d : ℕ) : ℤ) * (d : ℤ)
            = xP * (((w₂ / d : ℕ) : ℤ) * (d : ℤ)) := by ring
          _ = xP * (w₂ : ℤ) := by rw [← hw2_eq]
          _ = (w₁ : ℤ) * xQ := hx_eq
          _ = (((w₁ / d : ℕ) : ℤ) * (d : ℤ)) * xQ := by rw [hw1_eq]
          _ = ((w₁ / d : ℕ) : ℤ) * xQ * (d : ℤ) := by ring
      have habs := congrArg Int.natAbs hdiv_d
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
    exact hcop.dvd_of_dvd_mul_right ⟨xQ.natAbs, hmul_abs⟩
  have hw₂_div_dvd : (w₂ / d) ∣ Int.gcd xQ (w₂ : ℤ) := by
    refine Nat.dvd_gcd ?_ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right w₁ w₂))
    have hmul_abs : xQ.natAbs * (w₁ / d) = (w₂ / d) * xP.natAbs := by
      have hdiv_d : xQ * ((w₁ / d : ℕ) : ℤ) = ((w₂ / d : ℕ) : ℤ) * xP := by
        have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        apply mul_right_cancel₀ hd_ne
        calc xQ * ((w₁ / d : ℕ) : ℤ) * (d : ℤ)
            = xQ * (((w₁ / d : ℕ) : ℤ) * (d : ℤ)) := by ring
          _ = xQ * (w₁ : ℤ) := by rw [← hw1_eq]
          _ = (w₂ : ℤ) * xP := by linarith
          _ = (((w₂ / d : ℕ) : ℤ) * (d : ℤ)) * xP := by rw [hw2_eq]
          _ = ((w₂ / d : ℕ) : ℤ) * xP * (d : ℤ) := by ring
      have habs := congrArg Int.natAbs hdiv_d
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using habs
    exact hcop.symm.dvd_of_dvd_mul_right ⟨xP.natAbs, hmul_abs⟩
  let nQ : Fin 2 → ℤ := ![-(w₂ : ℤ), xQ]
  have hnQ_ne : nQ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    simp only [nQ, Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at h1
    have : w₂ = 0 := by exact_mod_cast h1
    omega
  obtain ⟨gQ, uQ, hgQ_pos, huQ, hnQ_eq, _⟩ := LatticePolytope.exists_primitiveVec_direction hnQ_ne
  have hgQ_gcd : gQ = Int.gcd xQ (w₂ : ℤ) := by
    have h0 : -(w₂ : ℤ) = (gQ : ℤ) * uQ 0 := by simpa [nQ] using congrFun hnQ_eq 0
    have h1 : xQ = (gQ : ℤ) * uQ 1 := by simpa [nQ] using congrFun hnQ_eq 1
    have hgcd_n : Int.gcd (-(w₂ : ℤ)) xQ = gQ := by
      rw [h0, h1, Int.gcd_mul_left, Int.natAbs_natCast, int_gcd_eq_of_isPrimitiveVec huQ,
        mul_one]
    rw [← hgcd_n, Int.gcd_comm, Int.gcd_neg]
  have horth_Q : (xQ - 0) * uQ 0 + ((w₂ : ℤ) - 0) * uQ 1 = 0 := by
    have h0 : -(w₂ : ℤ) = (gQ : ℤ) * uQ 0 := by simpa [nQ] using congrFun hnQ_eq 0
    have h1 : xQ = (gQ : ℤ) * uQ 1 := by simpa [nQ] using congrFun hnQ_eq 1
    have hgQ_ne : (gQ : ℤ) ≠ 0 := by exact_mod_cast hgQ_pos.ne'
    apply mul_left_cancel₀ hgQ_ne
    calc (gQ : ℤ) * ((xQ - 0) * uQ 0 + ((w₂ : ℤ) - 0) * uQ 1)
        = xQ * ((gQ : ℤ) * uQ 0) + (w₂ : ℤ) * ((gQ : ℤ) * uQ 1) := by ring
      _ = xQ * (-(w₂ : ℤ)) + (w₂ : ℤ) * xQ := by rw [← h0, ← h1]
      _ = 0 := by ring
  have horth_P : (xP - 0) * uQ 0 + ((w₁ : ℤ) - 0) * uQ 1 = 0 := by
    have h0 : -(w₂ : ℤ) = (gQ : ℤ) * uQ 0 := by simpa [nQ] using congrFun hnQ_eq 0
    have h1 : xQ = (gQ : ℤ) * uQ 1 := by simpa [nQ] using congrFun hnQ_eq 1
    have hgQ_ne : (gQ : ℤ) ≠ 0 := by exact_mod_cast hgQ_pos.ne'
    apply mul_left_cancel₀ hgQ_ne
    calc (gQ : ℤ) * ((xP - 0) * uQ 0 + ((w₁ : ℤ) - 0) * uQ 1)
        = xP * ((gQ : ℤ) * uQ 0) + (w₁ : ℤ) * ((gQ : ℤ) * uQ 1) := by ring
      _ = xP * (-(w₂ : ℤ)) + (w₁ : ℤ) * xQ := by rw [← h0, ← h1]
      _ = 0 := by linarith
  by_cases hwP_zero : dirLatticeWidth uQ P' = 0
  · left
    have hvol0 : normVol2 P' = 0 := by
      rw [← hP'.normMixedArea_self]
      exact dirLatticeWidth_zero_imp_normMixedArea_zero hP' hP' huQ.ne_zero hwP_zero hwP_zero
    have hPseg : IsLatticeSeg P :=
      isLatticeSeg_of_vadd_intToEuclidean bP (hP'.eq_latticeSeg_of_normVol2_eq_zero hvol0)
    have hwQ_ne : dirLatticeWidth uQ Q' ≠ 0 := by
      intro hwQ_zero
      have hmv0 := dirLatticeWidth_zero_imp_normMixedArea_zero hP' hQ' huQ.ne_zero
        hwP_zero hwQ_zero
      rw [hv'] at hmv0
      exact hv_pos.ne' (by exact_mod_cast hmv0)
    obtain ⟨kQ, hkQ⟩ := hQ'.exists_nat_eq_dirLatticeWidth uQ
    have hkQ_pos : 1 ≤ kQ := by
      have hk0 : kQ ≠ 0 := fun h ↦ hwQ_ne (by rw [hkQ, h, Nat.cast_zero])
      omega
    have hmono := normMixedArea_mono_right hQ'.toConvexBody
      (L := hIP_lat.toConvexBody) (L' := hP'.toConvexBody)
      (by simpa [hIP_lat.coe_toConvexBody, hP'.coe_toConvexBody] using hIP_sub)
    rw [hQ'.coe_toConvexBody, hIP_lat.coe_toConvexBody, hP'.coe_toConvexBody,
      normMixedArea_latticePolygon_latticeSeg hQ' huQ horth_P,
      latticeSegLength_latticeSeg, hkQ, normMixedArea_comm Q' P', hv'] at hmono
    simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hmono
    have hgP_pos : 0 < Int.gcd xP (w₁ : ℤ) := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have := Int.gcd_eq_zero_iff.mp h0
      omega
    have hle1 : (Int.gcd xP (w₁ : ℤ) : ℝ) ≤ (kQ : ℝ) * (Int.gcd xP (w₁ : ℤ) : ℝ) := by
      have hkR : (1 : ℝ) ≤ (kQ : ℝ) := by exact_mod_cast hkQ_pos
      nlinarith [Nat.cast_nonneg (α := ℝ) (Int.gcd xP (w₁ : ℤ))]
    have hle_v : Int.gcd xP (w₁ : ℤ) ≤ v := by exact_mod_cast hle1.trans hmono
    exact ⟨hPseg, (Nat.le_of_dvd hgP_pos hw₁_div_dvd).trans hle_v⟩
  · right
    obtain ⟨kP, hkP⟩ := hP'.exists_nat_eq_dirLatticeWidth uQ
    have hkP_pos : 1 ≤ kP := by
      have hk0 : kP ≠ 0 := fun h ↦ hwP_zero (by rw [hkP, h, Nat.cast_zero])
      omega
    have hmono := normMixedArea_mono_right hP'.toConvexBody
      (L := hIQ_lat.toConvexBody) (L' := hQ'.toConvexBody)
      (by simpa [hIQ_lat.coe_toConvexBody, hQ'.coe_toConvexBody] using hIQ_sub)
    rw [hP'.coe_toConvexBody, hIQ_lat.coe_toConvexBody, hQ'.coe_toConvexBody,
      normMixedArea_latticePolygon_latticeSeg hP' huQ horth_Q,
      latticeSegLength_latticeSeg, hkP, hv'] at hmono
    simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hmono
    have hle1 : (Int.gcd xQ (w₂ : ℤ) : ℝ) ≤ (kP : ℝ) * (Int.gcd xQ (w₂ : ℤ) : ℝ) := by
      have hkR : (1 : ℝ) ≤ (kP : ℝ) := by exact_mod_cast hkP_pos
      nlinarith [Nat.cast_nonneg (α := ℝ) (Int.gcd xQ (w₂ : ℤ))]
    have hle_v : Int.gcd xQ (w₂ : ℤ) ≤ v := by exact_mod_cast hle1.trans hmono
    exact (Nat.le_of_dvd (hgQ_gcd ▸ hgQ_pos) hw₂_div_dvd).trans hle_v

private lemma prop_4_2_diagram_gap_e2 {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q)
    {w₁ w₂ v : ℕ} (hw₁_pos : 0 < w₁) (hw₂_pos : 0 < w₂)
    (hw₁ : (w₁ : ℝ) = dirLatticeWidth ![0, 1] P)
    (hw₂ : (w₂ : ℝ) = dirLatticeWidth ![0, 1] Q)
    (hv : (v : ℝ) = normMixedArea P Q) :
    v = 0 ∨
      min (Nat.gcd w₁ w₂) (min (w₁ / Nat.gcd w₁ w₂) (w₂ / Nat.gcd w₁ w₂)) ≤ v := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · exact Or.inl rfl
  right
  have hv_pos : 0 < v := Nat.pos_of_ne_zero hv_ne
  by_cases hvd : Nat.gcd w₁ w₂ ≤ v
  · exact (min_le_left _ _).trans hvd
  rcases normMixedArea_lt_gcd_e2_imp_isLatticeSeg_or_div_le hP hQ hw₁_pos hw₂_pos hw₁ hw₂ hv
      hv_pos (lt_of_not_ge hvd) with ⟨_, hle⟩ | hle
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans hle)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans hle)

/-- Arithmetic gap on normalized mixed area: for any nonempty lattice polygons `P, Q` with
directional lattice widths `w₁, w₂` along a primitive vector `u` and normalized mixed area `v`,
either `v = 0` or `min {d, w₁ / d, w₂ / d} ≤ v` where `d = gcd(w₁, w₂)`. -/
theorem prop_4_2_diagram_gap {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q)
    {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    {w₁ w₂ v : ℕ}
    (hw₁ : (w₁ : ℝ) = dirLatticeWidth u P)
    (hw₂ : (w₂ : ℝ) = dirLatticeWidth u Q)
    (hv : (v : ℝ) = normMixedArea P Q) :
    v = 0 ∨
      min (Nat.gcd w₁ w₂) (min (w₁ / Nat.gcd w₁ w₂) (w₂ / Nat.gcd w₁ w₂)) ≤ v := by
  rcases eq_or_ne w₁ 0 with rfl | hw₁_ne
  · right; simp
  rcases eq_or_ne w₂ 0 with rfl | hw₂_ne
  · right; simp
  obtain ⟨A, hA⟩ := exists_gl_transpose_mulVec_eq_e2 hu
  have hAinv : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *ᵥ
      ![0, 1] = u := by
    rw [← hA, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]
  let P₁ := unimodularAffine A⁻¹ 0 '' P
  let Q₁ := unimodularAffine A⁻¹ 0 '' Q
  have hP₁ : IsLatticePolygon P₁ := hP.image_unimodularAffine A⁻¹ 0
  have hQ₁ : IsLatticePolygon Q₁ := hQ.image_unimodularAffine A⁻¹ 0
  have hw₁' : (w₁ : ℝ) = dirLatticeWidth ![0, 1] P₁ := by
    rw [dirLatticeWidth_image_unimodularAffine A⁻¹ 0 ![0, 1] hP.nonempty hP.isBounded, hAinv, hw₁]
  have hw₂' : (w₂ : ℝ) = dirLatticeWidth ![0, 1] Q₁ := by
    rw [dirLatticeWidth_image_unimodularAffine A⁻¹ 0 ![0, 1] hQ.nonempty hQ.isBounded, hAinv, hw₂]
  have hv' : (v : ℝ) = normMixedArea P₁ Q₁ := by
    rw [normMixedArea_image_unimodularAffine, hv]
  exact prop_4_2_diagram_gap_e2 hP₁ hQ₁ (Nat.pos_of_ne_zero hw₁_ne) (Nat.pos_of_ne_zero hw₂_ne)
    hw₁' hw₂' hv'

end Papers.arxiv_2602_16104
