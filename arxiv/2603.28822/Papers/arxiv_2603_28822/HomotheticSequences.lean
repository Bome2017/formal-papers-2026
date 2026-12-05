module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.Defs
import Papers.arxiv_2603_28822.InellipseConstructions
import Papers.arxiv_2603_28822.OrthicFoundations

/-!
# Homothetic Sequences of Circumscribed Central Conics

Formalizes Section 4 of `arXiv:2603.28822v1` under standard Lean axioms:
* `\label{eq:4.2}`: `homothety_comp`, `isFocus_mapHomothety_iff`, `isCircumscribed_mapHomothety`.
* `\label{thm:4.1}`: `anticomplementary_circumscribed_homothety`, `medial_circumscribed_homothety`.
* `\label{cor:4.1}` (repaired): `anticomplementarySeq_circumscribed_homothety`,
  `medialSeq_circumscribed_homothety`, `exists_cor_4_1_unscaled_counterexample`.

## Source correspondence
* `main.tex` (`arXiv:2603.28822v1`): Section 4.

## Formalization Notes
* `\label{cor:4.1}`: omits the `1/3` factor and swaps/flips coefficients in the iterated foci.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace

section HomotheticSequences

private lemma homothety_sub (P : Plane) (k : ℝ) (p q : Plane) :
    AffineMap.homothety P k p - AffineMap.homothety P k q = k • (p - q) := by
  ext i; simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; ring

private lemma mapHomothety_quadForm (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) :
    (D.mapHomothety P k hk).quadForm = (k ^ 2)⁻¹ • D.quadForm := by
  let D₀ : CentralConic :=
    { center := AffineMap.homothety P k D.center, quadForm := (k ^ 2)⁻¹ • D.quadForm
      isSymm := D.isSymm.smul _
      det_ne_zero := by
        rw [det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 2 hk))) D.det_ne_zero
      exists_pos := by
        obtain ⟨v, hv⟩ := D.exists_pos; refine ⟨v, ?_⟩
        rw [quadEval2_def] at hv ⊢; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hk)) hv }
  have hloc : (D.mapHomothety P k hk).locus = D₀.locus := by
    rw [D.mapHomothety_locus P k hk]; ext q
    simp only [Set.mem_image, CentralConic.mem_locus_iff, D₀]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [homothety_sub, quadEval2_def, WithLp.ofLp_smul, smul_mulVec, mulVec_smul,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [quadEval2_def] at hp; rw [hp]; field_simp [hk]
    · intro hq; refine ⟨AffineMap.homothety P k⁻¹ q, ?_, ?_⟩
      · have hs : AffineMap.homothety P k⁻¹ q - D.center =
            k⁻¹ • (q - AffineMap.homothety P k D.center) := by
          ext i; simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; field_simp [hk]; ring
        rw [hs, quadEval2_def, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]
        rw [quadEval2_def, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
        rw [← hq]; ring
      · ext i; simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; field_simp [hk]; ring
  rw [CentralConic.ext_locus hloc]

private lemma mapHomothety_invQuadForm (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) :
    (D.mapHomothety P k hk).invQuadForm = (k ^ 2) • D.invQuadForm := by
  rw [CentralConic.invQuadForm_def, mapHomothety_quadForm P k hk D]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hk), one_smul,
    D.mul_invQuadForm]

/-- Image of a focus under a nonzero homothety `H_{P, k}` is a focus of `D.mapHomothety P k hk`. -/
theorem isFocus_mapHomothety_iff (P : Plane) (k : ℝ) (hk : k ≠ 0) (D : CentralConic) (F : Plane) :
    (D.mapHomothety P k hk).IsFocus (AffineMap.homothety P k F) ↔ D.IsFocus F := by
  rw [CentralConic.isFocus_iff, CentralConic.isFocus_iff, CentralConic.mapHomothety_center,
    mapHomothety_invQuadForm P k hk D]
  have hs (i : Fin 2) :
      AffineMap.homothety P k F i - AffineMap.homothety P k D.center i = k * (F i - D.center i) :=
    congr_arg (fun v : Plane ↦ v i) (homothety_sub P k F D.center)
  rw [hs 0, hs 1]; simp only [Matrix.smul_apply, smul_eq_mul]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨mul_left_cancel₀ hk2 (by nlinarith), mul_left_cancel₀ hk2 (by nlinarith)⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma isTangent_mapHomothety (P : Plane) (k : ℝ) (hk : k ≠ 0) {D : CentralConic}
    {L : AffineSubspace ℝ Plane} (hL : D.IsTangent L) :
    (D.mapHomothety P k hk).IsTangent (L.map (AffineMap.homothety P k)) := by
  rw [CentralConic.isTangent_iff] at hL ⊢; rcases hL with ⟨p, hp⟩
  rw [CentralConic.isTangentAt_def] at hp; rcases hp with ⟨hpD, hpL, hfin, horth⟩
  let h := AffineMap.homothety P k; refine ⟨h p, ?_⟩; rw [CentralConic.isTangentAt_def]
  have hdir : (L.map h).direction = L.direction := by
    rw [AffineSubspace.map_direction]
    have hlin (v : Plane) : h.linear v = k • v := by
      have h0 : h (v +ᵥ (0 : Plane)) -ᵥ h (0 : Plane) = h.linear v := by rw [h.map_vadd, vadd_vsub]
      rw [← h0, vadd_eq_add, add_zero, vsub_eq_sub, homothety_sub, sub_zero]
    ext v; simp only [Submodule.mem_map]
    exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hlin u ▸ L.direction.smul_mem k hu,
      fun hv ↦ ⟨k⁻¹ • v, L.direction.smul_mem k⁻¹ hv, by
        rw [hlin, smul_smul, mul_inv_cancel₀ hk, one_smul]⟩⟩
  refine ⟨(D.mapHomothety_locus P k hk).symm ▸ ⟨p, hpD, rfl⟩,
    AffineSubspace.mem_map.mpr ⟨p, hpL, rfl⟩, hdir ▸ hfin, ?_⟩
  rintro y ⟨x, hxL, rfl⟩
  rw [show WithLp.ofLp (h x - h p) = k • WithLp.ofLp (x - p) by
      rw [homothety_sub, WithLp.ofLp_smul],
    show WithLp.ofLp (h p - (D.mapHomothety P k hk).center) = k • WithLp.ofLp (p - D.center) by
      rw [CentralConic.mapHomothety_center, homothety_sub, WithLp.ofLp_smul],
    mapHomothety_quadForm P k hk D, smul_mulVec, mulVec_smul, smul_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, horth x hxL, mul_zero, mul_zero]

private lemma isCircumscribed_homothety_points {T T' : Affine.Triangle ℝ Plane} (P : Plane) (k : ℝ)
    (hk : k ≠ 0) (hpts : ∀ i : Fin 3, T'.points i = AffineMap.homothety P k (T.points i))
    {D : CentralConic} (hsub : IsCircumscribed T D) :
    IsCircumscribed T' (D.mapHomothety P k hk) := by
  rw [isCircumscribed_iff] at hsub ⊢; intro i
  have hsid : sideline T' i = (sideline T i).map (AffineMap.homothety P k) := by
    rw [sideline_def, sideline_def, AffineSubspace.map_span, Set.image_image]
    congr 1; ext q; simp only [Set.mem_image]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, hpts j ▸ h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (hpts j).symm ▸ h⟩⟩
  rw [hsid]; exact isTangent_mapHomothety P k hk (hsub i)

/-- Composition of two homotheties with the same center. -/
theorem homothety_comp (P : Plane) (k₁ k₂ : ℝ) (X : Plane) :
    AffineMap.homothety P k₁ (AffineMap.homothety P k₂ X) = AffineMap.homothety P (k₁ * k₂) X := by
  ext i; simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; ring

/-- Circumscription is preserved under any nonzero homothety `H_{P, k}`. -/
theorem isCircumscribed_mapHomothety (P : Plane) (k : ℝ) (hk : k ≠ 0)
    {T : Affine.Triangle ℝ Plane} {D : CentralConic} (hsub : IsCircumscribed T D) :
    IsCircumscribed (T.map (AffineMap.homothety P k)
        (fun _ _ h ↦ (AffineMap.homothety_inj P hk).mp h))
      (D.mapHomothety P k hk) :=
  isCircumscribed_homothety_points P k hk (fun _ ↦ rfl) hsub

theorem homothety_centroid_circumcenter_eq (T : Affine.Triangle ℝ Plane) (k : ℝ) :
    AffineMap.homothety T.centroid k T.circumcenter =
      ((2 + k) / 3 : ℝ) • T.circumcenter + ((1 - k) / 3 : ℝ) • T.orthocenter := by
  rw [AffineMap.homothety_apply, centroid_eq_euler_combination T, vsub_eq_sub, vadd_eq_add]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem homothety_centroid_orthocenter_eq (T : Affine.Triangle ℝ Plane) (k : ℝ) :
    AffineMap.homothety T.centroid k T.orthocenter =
      ((2 - 2 * k) / 3 : ℝ) • T.circumcenter + ((1 + 2 * k) / 3 : ℝ) • T.orthocenter := by
  rw [AffineMap.homothety_apply, centroid_eq_euler_combination T, vsub_eq_sub, vadd_eq_add]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Anticomplementary triangle homothety (`k = -2`): `anticomplementaryTriangle T` circumscribes
`D.mapHomothety T.centroid (-2)` with foci `T.orthocenter` and `deLongchampsPoint T`. -/
theorem anticomplementary_circumscribed_homothety {T : Affine.Triangle ℝ Plane} {D : CentralConic}
    (hsub : IsCircumscribed T D) (hO : D.IsFocus T.circumcenter)
    (hH : D.IsFocus T.orthocenter) :
    let hk : (-2 : ℝ) ≠ 0 := by norm_num
    let D' := D.mapHomothety T.centroid (-2 : ℝ) hk
    IsCircumscribed (anticomplementaryTriangle T) D' ∧
      D'.IsFocus T.orthocenter ∧ D'.IsFocus (deLongchampsPoint T) := by
  intro hk D'
  have hH_eq : AffineMap.homothety T.centroid (-2 : ℝ) T.circumcenter = T.orthocenter := by
    rw [homothety_centroid_circumcenter_eq]; ext i; simp [smul_eq_mul]; ring
  have hL_eq : AffineMap.homothety T.centroid (-2 : ℝ) T.orthocenter = deLongchampsPoint T := by
    rw [homothety_centroid_orthocenter_eq, deLongchampsPoint_def, Equiv.pointReflection_apply]
    ext i; simp [vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
  exact ⟨isCircumscribed_homothety_points T.centroid (-2 : ℝ) hk
      (anticomplementaryTriangle_points T) hsub,
    hH_eq ▸ (isFocus_mapHomothety_iff T.centroid (-2 : ℝ) hk D T.circumcenter).mpr hO,
    hL_eq ▸ (isFocus_mapHomothety_iff T.centroid (-2 : ℝ) hk D T.orthocenter).mpr hH⟩

/-- Medial triangle homothety (`k = -1/2`): `medialTriangle T` circumscribes
`D.mapHomothety T.centroid (-1/2)` with foci `T.circumcenter` and `ninePointCenter T`. -/
theorem medial_circumscribed_homothety {T : Affine.Triangle ℝ Plane} {D : CentralConic}
    (hsub : IsCircumscribed T D) (hO : D.IsFocus T.circumcenter)
    (hH : D.IsFocus T.orthocenter) :
    let hk : (-1 / 2 : ℝ) ≠ 0 := by norm_num
    let D' := D.mapHomothety T.centroid (-1 / 2 : ℝ) hk
    IsCircumscribed (medialTriangle T) D' ∧
      D'.IsFocus T.circumcenter ∧ D'.IsFocus (ninePointCenter T) := by
  intro hk D'
  have hN_eq : AffineMap.homothety T.centroid (-1 / 2 : ℝ) T.circumcenter = ninePointCenter T := by
    rw [homothety_centroid_circumcenter_eq, ninePointCenter_def, midpoint_eq_smul_add]
    ext i; simp [smul_eq_mul, invOf_eq_inv]; ring
  have hO_eq : AffineMap.homothety T.centroid (-1 / 2 : ℝ) T.orthocenter = T.circumcenter := by
    rw [homothety_centroid_orthocenter_eq]; ext i; simp [smul_eq_mul]; ring
  exact ⟨isCircumscribed_homothety_points T.centroid (-1 / 2 : ℝ) hk (medialTriangle_points T) hsub,
    hO_eq ▸ (isFocus_mapHomothety_iff T.centroid (-1 / 2 : ℝ) hk D T.orthocenter).mpr hH,
    hN_eq ▸ (isFocus_mapHomothety_iff T.centroid (-1 / 2 : ℝ) hk D T.circumcenter).mpr hO⟩

theorem anticomplementarySeq_zero_points (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (anticomplementarySeq T 0).points i = T.points i := by
  rw [anticomplementarySeq_points, pow_zero, AffineMap.homothety_one, AffineMap.id_apply]

theorem anticomplementarySeq_succ_points (T : Affine.Triangle ℝ Plane) (n : ℕ) (i : Fin 3) :
    (anticomplementarySeq T (n + 1)).points i =
      AffineMap.homothety T.centroid (-2 : ℝ) ((anticomplementarySeq T n).points i) := by
  rw [anticomplementarySeq_points, anticomplementarySeq_points, homothety_comp, pow_succ']

theorem medialSeq_zero_points (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (medialSeq T 0).points i = T.points i := by
  rw [medialSeq_points, pow_zero, AffineMap.homothety_one, AffineMap.id_apply]

theorem medialSeq_succ_points (T : Affine.Triangle ℝ Plane) (n : ℕ) (i : Fin 3) :
    (medialSeq T (n + 1)).points i =
      AffineMap.homothety T.centroid (-1 / 2 : ℝ) ((medialSeq T n).points i) := by
  rw [medialSeq_points, medialSeq_points, homothety_comp, pow_succ']

/-- Repaired iterated anticomplementary sequence: for `k = (-2)^n`, `anticomplementarySeq T n`
circumscribes `D.mapHomothety T.centroid k` with foci
`((2 + k) / 3) • O + ((1 - k) / 3) • H` and `((2 - 2k) / 3) • O + ((1 + 2k) / 3) • H`. -/
theorem anticomplementarySeq_circumscribed_homothety {T : Affine.Triangle ℝ Plane}
    {D : CentralConic} (hsub : IsCircumscribed T D) (hO : D.IsFocus T.circumcenter)
    (hH : D.IsFocus T.orthocenter) (n : ℕ) :
    let k : ℝ := (-2 : ℝ) ^ n; let hk : k ≠ 0 := pow_ne_zero n (by norm_num)
    let D' := D.mapHomothety T.centroid k hk
    IsCircumscribed (anticomplementarySeq T n) D' ∧
      D'.IsFocus (((2 + k) / 3 : ℝ) • T.circumcenter + ((1 - k) / 3 : ℝ) • T.orthocenter) ∧
      D'.IsFocus
        (((2 - 2 * k) / 3 : ℝ) • T.circumcenter + ((1 + 2 * k) / 3 : ℝ) • T.orthocenter) := by
  intro k hk D'
  refine ⟨isCircumscribed_homothety_points T.centroid k hk (anticomplementarySeq_points T n) hsub,
    ?_, ?_⟩
  · rw [← homothety_centroid_circumcenter_eq T k]
    exact (isFocus_mapHomothety_iff T.centroid k hk D T.circumcenter).mpr hO
  · rw [← homothety_centroid_orthocenter_eq T k]
    exact (isFocus_mapHomothety_iff T.centroid k hk D T.orthocenter).mpr hH

/-- Repaired iterated medial sequence: for `k = (-1/2)^n`, `medialSeq T n` circumscribes
`D.mapHomothety T.centroid k` with foci
`((2 + k) / 3) • O + ((1 - k) / 3) • H` and `((2 - 2k) / 3) • O + ((1 + 2k) / 3) • H`. -/
theorem medialSeq_circumscribed_homothety {T : Affine.Triangle ℝ Plane} {D : CentralConic}
    (hsub : IsCircumscribed T D) (hO : D.IsFocus T.circumcenter)
    (hH : D.IsFocus T.orthocenter) (n : ℕ) :
    let k : ℝ := (-1 / 2 : ℝ) ^ n; let hk : k ≠ 0 := pow_ne_zero n (by norm_num)
    let D' := D.mapHomothety T.centroid k hk
    IsCircumscribed (medialSeq T n) D' ∧
      D'.IsFocus (((2 + k) / 3 : ℝ) • T.circumcenter + ((1 - k) / 3 : ℝ) • T.orthocenter) ∧
      D'.IsFocus
        (((2 - 2 * k) / 3 : ℝ) • T.circumcenter + ((1 + 2 * k) / 3 : ℝ) • T.orthocenter) := by
  intro k hk D'
  refine ⟨isCircumscribed_homothety_points T.centroid k hk (medialSeq_points T n) hsub, ?_, ?_⟩
  · rw [← homothety_centroid_circumcenter_eq T k]
    exact (isFocus_mapHomothety_iff T.centroid k hk D T.circumcenter).mpr hO
  · rw [← homothety_centroid_orthocenter_eq T k]
    exact (isFocus_mapHomothety_iff T.centroid k hk D T.orthocenter).mpr hH

private lemma dist_eq_one_of_sq {p c : Plane} (h : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = 1) :
    dist p c = 1 := by nlinarith [dist_sq_plane_eq p c, dist_nonneg (x := p) (y := c)]

private noncomputable def unitCircleTriangle (c p₀ p₁ p₂ : Plane)
    (hp₀ : (p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2 = 1)
    (hp₁ : (p₁ 0 - c 0) ^ 2 + (p₁ 1 - c 1) ^ 2 = 1)
    (hp₂ : (p₂ 0 - c 0) ^ 2 + (p₂ 1 - c 1) ^ 2 = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) : Affine.Triangle ℝ Plane :=
  ⟨![p₀, p₁, p₂], affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (dist_eq_one_of_sq hp₀) (dist_eq_one_of_sq hp₁)
      (dist_eq_one_of_sq hp₂) h01 h02 h12)⟩

private lemma unitCircleTriangle_circumsphere (c p₀ p₁ p₂ : Plane)
    (hp₀ : (p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2 = 1)
    (hp₁ : (p₁ 0 - c 0) ^ 2 + (p₁ 1 - c 1) ^ 2 = 1)
    (hp₂ : (p₂ 0 - c 0) ^ 2 + (p₂ 1 - c 1) ^ 2 = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    let T := unitCircleTriangle c p₀ p₁ p₂ hp₀ hp₁ hp₂ h01 h02 h12
    T.circumcenter = c ∧ T.circumradius = 1 := by
  intro T; let S : EuclideanGeometry.Sphere Plane := ⟨c, 1⟩
  have hsub : Set.range T.points ⊆ (S : Set Plane) := by
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact EuclideanGeometry.mem_sphere.mpr (dist_eq_one_of_sq (by assumption))
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top ℝ Plane S.center
  have hcirc := (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ hx ↦ hsub hx⟩).symm
  exact ⟨by simpa [Affine.Simplex.circumsphere_center] using congr_arg Sphere.center hcirc,
    by simpa [Affine.Simplex.circumsphere_radius] using congr_arg Sphere.radius hcirc⟩

/-- Concrete acute triangle witnessing that all four unscaled source expressions
`(2 + (-2)^n)O + H`, `2O + (1 + (-2)^n)H`, `(2 + (-1/2)^n)O + H`, and
`2O + (-1 + (-1/2)^n)H` fail to be foci of the homothetic conics. -/
theorem exists_cor_4_1_unscaled_counterexample :
    ∃ (T : Affine.Triangle ℝ Plane) (D : CentralConic),
      IsCircumscribed T D ∧ D.IsFocus T.circumcenter ∧ D.IsFocus T.orthocenter ∧
      ¬ (D.mapHomothety T.centroid ((-2 : ℝ) ^ 0) (pow_ne_zero 0 (by norm_num))).IsFocus
          ((2 + (-2 : ℝ) ^ 0) • T.circumcenter + T.orthocenter) ∧
      ¬ (D.mapHomothety T.centroid ((-2 : ℝ) ^ 0) (pow_ne_zero 0 (by norm_num))).IsFocus
          (2 • T.circumcenter + (1 + (-2 : ℝ) ^ 0) • T.orthocenter) ∧
      ¬ (D.mapHomothety T.centroid ((-1 / 2 : ℝ) ^ 1) (pow_ne_zero 1 (by norm_num))).IsFocus
          ((2 + (-1 / 2 : ℝ) ^ 1) • T.circumcenter + T.orthocenter) ∧
      ¬ (D.mapHomothety T.centroid ((-1 / 2 : ℝ) ^ 1) (pow_ne_zero 1 (by norm_num))).IsFocus
          (2 • T.circumcenter + (-1 + (-1 / 2 : ℝ) ^ 1) • T.orthocenter) := by
  let c := pt 1 0; let p₀ := pt (8 / 5) (4 / 5); let p₁ := pt (2 / 5) (4 / 5); let p₂ := pt 1 (-1)
  let T := unitCircleTriangle c p₀ p₁ p₂ (by simp [c, p₀]; norm_num) (by simp [c, p₁]; norm_num)
    (by simp [c, p₂]) (fun h ↦ by have := congr_arg (· 0) h; simp [p₀, p₁] at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp [p₀, p₂] at this; norm_num at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp [p₁, p₂] at this; norm_num at this)
  obtain ⟨hO, hR⟩ := unitCircleTriangle_circumsphere c p₀ p₁ p₂ _ _ _ _ _ _
  have hH : T.orthocenter = pt 1 (3 / 5) := by
    have hs := orthocenter_sub_circumcenter_eq T; rw [hO] at hs
    ext i; have hi := congr_arg (fun p : Plane ↦ p i) hs
    change T.orthocenter i - c i = (T.points 0 i - c i) + (T.points 1 i - c i) +
      (T.points 2 i - c i) at hi
    fin_cases i <;> simp [T, unitCircleTriangle, c, p₀, p₁, p₂] at hi ⊢ <;> linarith
  have hac : IsAcuteTriangle T := by
    rw [isAcuteTriangle_iff_dist_orthocenter, hO, hH, hR]
    have hsq : dist c (pt 1 (3 / 5)) ^ 2 < 1 ^ 2 := by
      rw [dist_sq_plane_eq]; simp only [c, pt_apply_zero, pt_apply_one]; norm_num
    nlinarith [dist_nonneg (x := c) (y := pt 1 (3 / 5))]
  have hob := hac.isOblique; let D := circumcenterOrthocenterConic T hob
  have hsub := circumcenterOrthocenterConic_isCircumscribed hob
    (ninePointCenter_not_mem_sideline_of_isAcute hac)
  have hDO := circumcenterOrthocenterConic_isFocus_circumcenter T hob
  have hDH := circumcenterOrthocenterConic_isFocus_orthocenter T hob
  have hfx {k : ℝ} (hk : k ≠ 0) {F : Plane} (hF : (D.mapHomothety T.centroid k hk).IsFocus F) :
      F 0 = 1 := by
    have h1 := (isFocus_mapHomothety_iff T.centroid k hk D T.circumcenter).mpr hDO
    have h2 := (isFocus_mapHomothety_iff T.centroid k hk D T.orthocenter).mpr hDH
    have hne : AffineMap.homothety T.centroid k T.circumcenter ≠
        AffineMap.homothety T.centroid k T.orthocenter := fun heq ↦ by
      have hy := congr_arg (· 1) heq
      rw [homothety_centroid_circumcenter_eq, homothety_centroid_orthocenter_eq, hO, hH] at hy
      simp only [c, PiLp.add_apply, PiLp.smul_apply, pt_apply_one, smul_eq_mul] at hy
      exact hk (by linarith)
    rcases (CentralConic.isFocus_iff_eq_or_pointReflection h1).mp h2 with hr | hr
    · exact absurd hr.symm hne
    · have hF12 : F = AffineMap.homothety T.centroid k T.circumcenter ∨
          F = AffineMap.homothety T.centroid k T.orthocenter := by
        rwa [CentralConic.isFocus_iff_eq_or_pointReflection h1, ← hr] at hF
      rcases hF12 with rfl | rfl
      · rw [homothety_centroid_circumcenter_eq, hO, hH]; simp [c, smul_eq_mul]; ring
      · rw [homothety_centroid_orthocenter_eq, hO, hH]; simp [c, smul_eq_mul]; ring
  refine ⟨T, D, hsub, hDO, hDH, ?_, ?_, ?_, ?_⟩ <;> intro hf <;>
    have hx := hfx _ hf <;> rw [hO, hH] at hx <;>
    simp only [c, pt_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx <;>
    norm_num at hx

end HomotheticSequences

end Papers.arxiv_2603_28822
