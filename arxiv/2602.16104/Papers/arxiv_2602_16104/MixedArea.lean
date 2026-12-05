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

public import Papers.arxiv_2602_16104.Defs
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import PaperLib.Geometry.Convex.MixedVolume.Polynomial

import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate

/-!
# Properties of Normalized Mixed Area, Polarization, and Minkowski's Inequality

This module establishes the fundamental properties `(a)`–`(e)` of `normVol2` and `normMixedArea`
on planar convex bodies and lattice polygons, together with normalization on `stdSimplex2` and
`unitSquare2`, the volume polynomial expansion (`1.3`), the polarization identities (`1.1`) and
(`2.2`), and Minkowski's inequality (`1.4`), formalizing Sections 1 and 2 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `normVol2_nonneg`, `normMixedArea_nonneg`, `normMixedArea_comm`, `normMixedArea_self`,
  `normVol2_stdSimplex2`, `normVol2_unitSquare2`: basic identities and normalization.
- `volumeReal_add_smul`, `normVol2_add_smul`, `mixedVolume_eq_volumeReal_sub`,
  `normMixedArea_eq_normVol2_sub`, `normVol2_mul_le_normMixedArea_sq`: volume polynomial
  expansion (`1.3`), polarization (`1.1`, `2.2`), and Minkowski's inequality (`1.4`).
- `normMixedArea_mono`, `normMixedArea_vadd`, `normMixedArea_image_unimodularAffine`,
  `normMixedArea_add_smul_left`, `normMixedArea_add_smul_right`: properties `(a)`–`(e)`.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 1:
  `mixedVolume_eq_volumeReal_sub`, `volumeReal_add_smul`, `normVol2_add_smul`,
  `normVol2_mul_le_normMixedArea_sq`.
- Section 2 (`\label{e:polarization-2}`, properties (a)–(e)): `normVol2_stdSimplex2`,
  `normMixedArea_eq_normVol2_sub`, `normMixedArea_mono`, `normMixedArea_vadd`,
  `normMixedArea_image_unimodularAffine`, `normMixedArea_add_smul_left`,
  `normMixedArea_add_smul_right`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Basic properties, normalization, polarization, and Minkowski inequality -/

private lemma fin2_pair_eq_if {α : Type*} (a b : α) :
    (fun i : Fin 2 ↦ if (i : ℕ) < 1 then a else b) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

private lemma fin2_const_eq_if {α : Type*} (a b : α) :
    (fun i : Fin 2 ↦ if (i : ℕ) < 2 then a else b) = fun _ : Fin 2 ↦ a := by
  funext i
  fin_cases i <;> rfl

/-- Normalized area `normVol2` is non-negative for every set in `ℝ²`. -/
theorem normVol2_nonneg (P : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ normVol2 P := by
  rw [normVol2_def]
  exact mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg

/-- Normalized area of a singleton is zero. -/
theorem normVol2_singleton (x : EuclideanSpace ℝ (Fin 2)) : normVol2 ({x} : Set _) = 0 := by
  rw [normVol2_def, Measure.real, measure_singleton]
  simp

/-- Normalized area of the standard 2-simplex `Δ₂` equals `1`. -/
theorem normVol2_stdSimplex2 : normVol2 stdSimplex2 = 1 := by
  rw [normVol2_def, stdSimplex2_def, AlgebraicGeometry.latticePolytope_def,
    Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, ← SimplexSpline.triArea_eq_volume_real_convexHull,
    SimplexSpline.triArea_def, SimplexSpline.signedArea_def]
  have h0 : (AlgebraicGeometry.intToEuclidean 2 ![0, 0]) 0 = 0 := by simp
  have h1 : (AlgebraicGeometry.intToEuclidean 2 ![0, 0]) 1 = 0 := by simp
  have h2 : (AlgebraicGeometry.intToEuclidean 2 ![1, 0]) 0 = 1 := by simp
  have h3 : (AlgebraicGeometry.intToEuclidean 2 ![1, 0]) 1 = 0 := by simp
  have h4 : (AlgebraicGeometry.intToEuclidean 2 ![0, 1]) 0 = 0 := by simp
  have h5 : (AlgebraicGeometry.intToEuclidean 2 ![0, 1]) 1 = 1 := by simp
  rw [h0, h1, h2, h3, h4, h5]
  norm_num

/-- Normalized area of the standard unit square equals `2`. -/
theorem normVol2_unitSquare2 : normVol2 unitSquare2 = 2 := by
  have hbox : unitSquare2 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} := by
    rw [unitSquare2_def, AlgebraicGeometry.latticePolytope_def]
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [AlgebraicGeometry.intToEuclidean_apply]
      · intro a ha b hb u v hu hv huv
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at ha hb ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · intro x ⟨hx0, hx1⟩
      let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
        {AlgebraicGeometry.intToEuclidean 2 ![0, 0],
         AlgebraicGeometry.intToEuclidean 2 ![1, 0],
         AlgebraicGeometry.intToEuclidean 2 ![0, 1],
         AlgebraicGeometry.intToEuclidean 2 ![1, 1]}
      have hsub : (S : Set _) = AlgebraicGeometry.intToEuclidean 2 ''
          ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) := by
        ext y
        simp [S]
      rw [← hsub]
      let p00 := AlgebraicGeometry.intToEuclidean 2 ![0, 0]
      let p10 := AlgebraicGeometry.intToEuclidean 2 ![1, 0]
      let p01 := AlgebraicGeometry.intToEuclidean 2 ![0, 1]
      let p11 := AlgebraicGeometry.intToEuclidean 2 ![1, 1]
      have hx_eq : x = ((1 - x 0) * (1 - x 1)) • p00 + (x 0 * (1 - x 1)) • p10 +
          ((1 - x 0) * x 1) • p01 + (x 0 * x 1) • p11 := by
        ext i
        fin_cases i <;> simp [p00, p10, p01, p11] <;> ring
      rw [hx_eq]
      have hconv := convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
      have hp00 : p00 ∈ convexHull ℝ (S : Set _) :=
        subset_convexHull ℝ _ (by simp [S, p00])
      have hp10 : p10 ∈ convexHull ℝ (S : Set _) :=
        subset_convexHull ℝ _ (by simp [S, p10])
      have hp01 : p01 ∈ convexHull ℝ (S : Set _) :=
        subset_convexHull ℝ _ (by simp [S, p01])
      have hp11 : p11 ∈ convexHull ℝ (S : Set _) :=
        subset_convexHull ℝ _ (by simp [S, p11])
      have ha : (1 - x 0) • p00 + x 0 • p10 ∈ convexHull ℝ (S : Set _) :=
        hconv hp00 hp10 (sub_nonneg.mpr hx0.2) hx0.1 (by ring)
      have hb : (1 - x 0) • p01 + x 0 • p11 ∈ convexHull ℝ (S : Set _) :=
        hconv hp01 hp11 (sub_nonneg.mpr hx0.2) hx0.1 (by ring)
      have hc := hconv ha hb (sub_nonneg.mpr hx1.2) hx1.1 (by ring)
      convert hc using 1
      ext i
      fin_cases i <;> simp [p00, p10, p01, p11] <;> ring
  rw [normVol2_def, hbox]
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 1} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
      MeasurableEquiv.toLp_symm_apply, Fin.forall_fin_two]
  have hvol : volume.real {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 1} =
      1 := by
    rw [Measure.real, hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv]
    change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1)).toReal = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  rw [hvol]
  norm_num

/-- Symmetry of normalized mixed area: `V(P, Q) = V(Q, P)`. -/
theorem normMixedArea_comm (P Q : Set (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea P Q = normMixedArea Q P := by
  rw [normMixedArea_def, normMixedArea_def]
  have heq : ![Q, P] = ![P, Q] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [heq, Convex.mixedVolume_comp_equiv]

/-- Normalized mixed area with oneself equals normalized area: `V(K, K) = Vol₂(K)`. -/
theorem normMixedArea_self (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
      (K : Set (EuclideanSpace ℝ (Fin 2))) = normVol2 (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : ![(K : Set (EuclideanSpace ℝ (Fin 2))), (K : Set (EuclideanSpace ℝ (Fin 2)))] =
      fun _ : Fin 2 ↦ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    funext i; fin_cases i <;> rfl
  rw [normMixedArea_def, normVol2_def, heq, Convex.mixedVolume_const]

/-- Normalized mixed area with oneself equals normalized area for nonempty lattice polygons. -/
theorem IsLatticePolygon.normMixedArea_self {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) : normMixedArea P P = normVol2 P := by
  simpa using Papers.arxiv_2602_16104.normMixedArea_self hP.toConvexBody

/-- Volume polynomial expansion `(1.3)` for `volume.real (x₁ • K₁ + x₂ • K₂)`. -/
theorem volumeReal_add_smul (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    volume.real ((x₁ • K + x₂ • L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) * x₁ ^ 2 +
        2 * Convex.mixedVolume
          ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] *
          x₁ * x₂ +
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) * x₂ ^ 2 := by
  rw [Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair K L hx₁ hx₂,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Convex.mixedVolumePair_zero K L, Convex.mixedVolumePair_def, fin2_pair_eq_if,
    Convex.mixedVolumePair_def, fin2_const_eq_if, Convex.mixedVolume_const]
  norm_num
  ring

/-- Normalized volume polynomial expansion `(1.3)` for `normVol2 (x₁ • K + x₂ • L)`. -/
theorem normVol2_add_smul (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    normVol2 ((x₁ • K + x₂ • L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      normVol2 (K : Set (EuclideanSpace ℝ (Fin 2))) * x₁ ^ 2 +
        2 * normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) * x₁ * x₂ +
        normVol2 (L : Set (EuclideanSpace ℝ (Fin 2))) * x₂ ^ 2 := by
  rw [normVol2_def, normVol2_def, normVol2_def, normMixedArea_def,
    volumeReal_add_smul K L hx₁ hx₂]
  ring

/-- Normalized area of Minkowski sum: `Vol₂(K + L) = Vol₂(K) + 2 V(K, L) + Vol₂(L)`. -/
theorem normVol2_add (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normVol2 ((K : Set (EuclideanSpace ℝ (Fin 2))) + (L : Set (EuclideanSpace ℝ (Fin 2)))) =
      normVol2 (K : Set (EuclideanSpace ℝ (Fin 2))) +
        2 * normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) +
        normVol2 (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h := normVol2_add_smul K L zero_le_one zero_le_one
  simp only [one_smul, ConvexBody.coe_add, one_pow, mul_one] at h
  linarith

/-- Polarization formula `(1.1)` for usual mixed area. -/
theorem mixedVolume_eq_volumeReal_sub (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Convex.mixedVolume
        ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] =
      (volume.real ((K : Set (EuclideanSpace ℝ (Fin 2))) +
          (L : Set (EuclideanSpace ℝ (Fin 2)))) -
        volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) -
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) / 2 := by
  have h := volumeReal_add_smul K L zero_le_one zero_le_one
  simp only [one_smul, ConvexBody.coe_add, one_pow, mul_one] at h
  linarith

/-- Polarization formula `(2.2)` for normalized mixed area:
`V(K, L) = (Vol₂(K + L) - Vol₂(K) - Vol₂(L)) / 2`. -/
theorem normMixedArea_eq_normVol2_sub (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2))) =
      (normVol2 ((K : Set (EuclideanSpace ℝ (Fin 2))) +
          (L : Set (EuclideanSpace ℝ (Fin 2)))) -
        normVol2 (K : Set (EuclideanSpace ℝ (Fin 2))) -
        normVol2 (L : Set (EuclideanSpace ℝ (Fin 2)))) / 2 := by
  linarith [normVol2_add K L]

/-- Property `(a)`: normalized mixed area is non-negative. -/
theorem normMixedArea_nonneg (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_def]
  have h := Convex.mixedVolume_nonneg ![K, L]
  have heq : (fun i : Fin 2 ↦ ((![K, L] i : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2)))) =
      ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at h
  linarith

/-- Property `(a)` for nonempty lattice polygons. -/
theorem IsLatticePolygon.normMixedArea_nonneg {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) : 0 ≤ normMixedArea P Q := by
  simpa using Papers.arxiv_2602_16104.normMixedArea_nonneg hP.toConvexBody hQ.toConvexBody

/-- Normalized area is monotone under set inclusion. -/
theorem normVol2_mono {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hPQ : P ⊆ Q)
    (hQ : volume Q ≠ ∞ := by finiteness) : normVol2 P ≤ normVol2 Q := by
  rw [normVol2_def, normVol2_def]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hPQ hQ) (by norm_num)

/-- Property `(b)` (left): normalized mixed area is monotone in its first argument. -/
theorem normMixedArea_mono_left {K K' : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K' : Set (EuclideanSpace ℝ (Fin 2)))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
      normMixedArea (K' : Set (EuclideanSpace ℝ (Fin 2)))
        (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_def, normMixedArea_def]
  have h := Convex.mixedVolume_mono K K' ![K, L] 0 hK
  have h1 : Function.update (fun j : Fin 2 ↦ ((![K, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 (K : Set (EuclideanSpace ℝ (Fin 2))) =
      ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update (fun j : Fin 2 ↦ ((![K, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 (K' : Set (EuclideanSpace ℝ (Fin 2))) =
      ![(K' : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2] at h
  linarith

/-- Property `(b)` (right): normalized mixed area is monotone in its second argument. -/
theorem normMixedArea_mono_right (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {L L' : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (L' : Set (EuclideanSpace ℝ (Fin 2)))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
      normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
        (L' : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_comm (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))),
    normMixedArea_comm (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L' : Set (EuclideanSpace ℝ (Fin 2)))]
  exact normMixedArea_mono_left K hL

/-- Property `(b)`: joint monotonicity of normalized mixed area. -/
theorem normMixedArea_mono {K K' L L' : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (K' : Set (EuclideanSpace ℝ (Fin 2))))
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (L' : Set (EuclideanSpace ℝ (Fin 2)))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2))) (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
      normMixedArea (K' : Set (EuclideanSpace ℝ (Fin 2)))
        (L' : Set (EuclideanSpace ℝ (Fin 2))) :=
  (normMixedArea_mono_left L hK).trans (normMixedArea_mono_right K' hL)

/-- Translation invariance of normalized area. -/
theorem normVol2_vadd (v : EuclideanSpace ℝ (Fin 2)) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    normVol2 (v +ᵥ P) = normVol2 P := by
  rw [normVol2_def, normVol2_def, Measure.real, measure_vadd, ← Measure.real]

/-- Property `(c)`: invariance of normalized mixed area under independent translations. -/
theorem normMixedArea_vadd (v w : EuclideanSpace ℝ (Fin 2))
    (P Q : Set (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (v +ᵥ P) (w +ᵥ Q) = normMixedArea P Q := by
  rw [normMixedArea_def, normMixedArea_def]
  have h := Convex.mixedVolume_vadd ![v, w] ![P, Q]
  have heq : (fun i : Fin 2 ↦ ![v, w] i +ᵥ ![P, Q] i) = ![v +ᵥ P, w +ᵥ Q] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at h
  rw [h]

/-- Property `(c)` for independent lattice translations. -/
theorem normMixedArea_latticeTranslate {P P' Q Q' : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticeTranslate P P') (hQ : IsLatticeTranslate Q Q') :
    normMixedArea P' Q' = normMixedArea P Q := by
  rw [isLatticeTranslate_iff] at hP hQ
  rcases hP with ⟨a, rfl⟩
  rcases hQ with ⟨b, rfl⟩
  exact normMixedArea_vadd _ _ P Q

/-- Linear map scaling of normalized area. -/
theorem normVol2_image_linearMap
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (P : Set (EuclideanSpace ℝ (Fin 2))) :
    normVol2 (T '' P) = |LinearMap.det T| * normVol2 P := by
  rw [normVol2_def, normVol2_def, Measure.real, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real]
  ring

/-- Linear map scaling of normalized mixed area. -/
theorem normMixedArea_image_linearMap
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (P Q : Set (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (T '' P) (T '' Q) = |LinearMap.det T| * normMixedArea P Q := by
  rw [normMixedArea_def, normMixedArea_def]
  have h := Convex.mixedVolume_image_linearMap T ![P, Q]
  have heq : (fun i : Fin 2 ↦ T '' ![P, Q] i) = ![T '' P, T '' Q] := by
    funext i; fin_cases i <;> rfl
  rw [heq] at h
  rw [h]
  ring

/-- Unimodular affine invariance of normalized area. -/
theorem normVol2_image_unimodularAffine (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (b : Fin 2 → ℤ) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    normVol2 (unimodularAffine A b '' P) = normVol2 P := by
  have himg : unimodularAffine A b '' P =
      AlgebraicGeometry.intToEuclidean 2 b +ᵥ
        ((unimodularLinear A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' P) := by
    ext x
    simp only [Set.mem_image, unimodularAffine_apply, Set.mem_vadd_set, vadd_eq_add,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨unimodularLinear A y, ⟨y, hy, rfl⟩,
        by simpa [add_comm] using hyx⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, by simpa [add_comm] using hyx⟩⟩
  rw [himg, normVol2_vadd, normVol2_image_linearMap, abs_det_unimodularLinear, one_mul]

/-- Property `(d)`: invariance of normalized mixed area under simultaneous affine unimodular
maps. -/
theorem normMixedArea_image_unimodularAffine (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (b : Fin 2 → ℤ) (P Q : Set (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (unimodularAffine A b '' P) (unimodularAffine A b '' Q) = normMixedArea P Q := by
  have himg : ∀ R : Set (EuclideanSpace ℝ (Fin 2)), unimodularAffine A b '' R =
      AlgebraicGeometry.intToEuclidean 2 b +ᵥ
        ((unimodularLinear A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) '' R) := fun R ↦ by
    ext x
    simp only [Set.mem_image, unimodularAffine_apply, Set.mem_vadd_set, vadd_eq_add,
      LinearEquiv.coe_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨unimodularLinear A y, ⟨y, hy, rfl⟩,
        by simpa [add_comm] using hyx⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, by simpa [add_comm] using hyx⟩⟩
  rw [himg P, himg Q, normMixedArea_vadd, normMixedArea_image_linearMap,
    abs_det_unimodularLinear, one_mul]

/-- Property `(e)` (additivity, left): `V(K₁ + K₂, L) = V(K₁, L) + V(K₂, L)`. -/
theorem normMixedArea_add_left (K₁ K₂ L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea ((K₁ : Set (EuclideanSpace ℝ (Fin 2))) +
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
      (L : Set (EuclideanSpace ℝ (Fin 2))) =
      normMixedArea (K₁ : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) +
        normMixedArea (K₂ : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_def, normMixedArea_def, normMixedArea_def]
  let A := K₁
  have h := Convex.mixedVolume_update_add ![A, L] 0 K₁ K₂
  have h0 : Function.update (fun j : Fin 2 ↦ ((![A, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 ((K₁ + K₂ : ConvexBody _) : Set _) =
      ![((K₁ : Set (EuclideanSpace ℝ (Fin 2))) + (K₂ : Set (EuclideanSpace ℝ (Fin 2)))),
        (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> simp
  have h1 : Function.update (fun j : Fin 2 ↦ ((![A, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 (K₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      ![(K₁ : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> simp
  have h2 : Function.update (fun j : Fin 2 ↦ ((![A, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 (K₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      ![(K₂ : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1, h2] at h
  rw [h]
  ring

/-- Property `(e)` (scaling, left): `V(c • K, L) = c * V(K, L)` for `0 ≤ c`. -/
theorem normMixedArea_smul_left {c : ℝ} (hc : 0 ≤ c)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (c • (K : Set (EuclideanSpace ℝ (Fin 2))))
        (L : Set (EuclideanSpace ℝ (Fin 2))) =
      c * normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
        (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_def, normMixedArea_def]
  have h := Convex.mixedVolume_update_smul ![K, L] 0 hc
  simp only [Matrix.cons_val_zero] at h
  have h0 : Function.update (fun j : Fin 2 ↦ ((![K, L] j : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 ((c • K : ConvexBody _) : Set _) =
      ![c • (K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> simp
  have h1 : (fun j : Fin 2 ↦ ((![K, L] j : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2)))) =
      ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> simp
  rw [h0, h1] at h
  rw [h]
  ring

/-- Property `(e)` (left Minkowski linearity). -/
theorem normMixedArea_add_smul_left {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (K₁ K₂ L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (lam • (K₁ : Set (EuclideanSpace ℝ (Fin 2))) +
        mu • (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
      (L : Set (EuclideanSpace ℝ (Fin 2))) =
      lam * normMixedArea (K₁ : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) +
        mu * normMixedArea (K₂ : Set (EuclideanSpace ℝ (Fin 2)))
          (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← ConvexBody.coe_smul, ← ConvexBody.coe_smul,
    normMixedArea_add_left (lam • K₁) (mu • K₂) L,
    ConvexBody.coe_smul, ConvexBody.coe_smul,
    normMixedArea_smul_left hlam K₁ L, normMixedArea_smul_left hmu K₂ L]

/-- Property `(e)` (right Minkowski linearity). -/
theorem normMixedArea_add_smul_right {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (K L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
      (lam • (L₁ : Set (EuclideanSpace ℝ (Fin 2))) +
        mu • (L₂ : Set (EuclideanSpace ℝ (Fin 2)))) =
      lam * normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
          (L₁ : Set (EuclideanSpace ℝ (Fin 2))) +
        mu * normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
          (L₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [normMixedArea_comm (K : Set (EuclideanSpace ℝ (Fin 2))) _,
    normMixedArea_add_smul_left hlam hmu L₁ L₂ K,
    normMixedArea_comm (L₁ : Set (EuclideanSpace ℝ (Fin 2))) _,
    normMixedArea_comm (L₂ : Set (EuclideanSpace ℝ (Fin 2))) _]

private lemma convexBody_mixedVolume_eq {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.mixedVolume K =
      Convex.mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [ConvexBody.mixedVolume_def, Convex.mixedVolume_def, one_div]
  exact congrArg _ (Finset.sum_congr rfl fun I _ ↦ by rw [Convex.coe_finset_sum_convexBody])

/-- Minkowski's inequality `(1.4)` for planar convex bodies:
`Vol₂(K) * Vol₂(L) ≤ V(K, L)²`. -/
theorem normVol2_mul_le_normMixedArea_sq (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    normVol2 (K : Set (EuclideanSpace ℝ (Fin 2))) *
        normVol2 (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
      normMixedArea (K : Set (EuclideanSpace ℝ (Fin 2)))
        (L : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
  let emptyA : Fin 0 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := Fin.elim0
  have h := ConvexBody.mixedVolume_cons_sq_ge_mul K L emptyA
  have hK : (Fin.cons K (Fin.cons K emptyA) : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ K := by funext i; fin_cases i <;> rfl
  have hL : (Fin.cons L (Fin.cons L emptyA) : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ L := by funext i; fin_cases i <;> rfl
  have hKL : (Fin.cons K (Fin.cons L emptyA) : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2))) =
      ![K, L] := by funext i; fin_cases i <;> rfl
  rw [hK, hL, hKL, convexBody_mixedVolume_eq, convexBody_mixedVolume_eq,
    convexBody_mixedVolume_eq] at h
  have hK' : (fun i : Fin 2 ↦ ((![K, L] i : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2)))) =
      ![(K : Set (EuclideanSpace ℝ (Fin 2))), (L : Set (EuclideanSpace ℝ (Fin 2)))] := by
    funext i; fin_cases i <;> rfl
  rw [hK', Convex.mixedVolume_const, Convex.mixedVolume_const] at h
  rw [normVol2_def, normVol2_def, normMixedArea_def]
  nlinarith

/-- Minkowski's inequality `(1.4)` for nonempty lattice polygons. -/
theorem IsLatticePolygon.normVol2_mul_le_normMixedArea_sq
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    normVol2 P * normVol2 Q ≤ normMixedArea P Q ^ 2 := by
  simpa using Papers.arxiv_2602_16104.normVol2_mul_le_normMixedArea_sq
    hP.toConvexBody hQ.toConvexBody

end Papers.arxiv_2602_16104
