module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "A centerpoint
   theorem for three planar convex bodies", arXiv:2609.32953v1, https://arxiv.org/abs/2609.32953v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Papers.arxiv_2609_32953.Defs

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import TauCeti.Geometry.Convex.FullSimplex
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sharpness of the `2 / 9` Centerpoint Constant (`arXiv:2609.32953`)

This module formalizes the sharpness construction in §1 of Hongyu Cheng and Amitabh Basu,
*"A centerpoint theorem for three planar convex bodies"* (`arXiv:2609.32953`).

For `0 < ε < 1 / 3`, let `Δ ⊆ ℝ²` be a triangle of area `(1 - ε) / 2` (a scaled copy of
`TauCeti.fullSimplex 2`), let `A 1 = A 2 = Δ`, and let `A 0` be the homothetic copy of `Δ`
about its centroid of area `ε`. Then `∑ i, |A i| = 1`, `(1 / 2) • (A 0 + A 2) ⊆ A 1`, every
point of `{0} × A 0` has halfspace depth at most `ε`, every point of `S = ⋃ i, {i} × A i`
has halfspace depth at most `2 / 9 + 7 * ε / 9`, and `C = convexHull ℝ S` satisfies
`C ∩ (ℤ × ℝ²) = S`, showing sharpness for both the three-slice theorem and the mixed-integer
centerpoint bound.

## Main declarations

- `Papers.«arxiv-2609.32953».threeSlice_sharpness`: sharpness of the `2 / 9` halfspace-depth
  constant for three planar convex bodies (`§1`, p. 2).
- `Papers.«arxiv-2609.32953».threeSlice_mixedInt_sharpness`: sharpness of the `2 / 9`
  mixed-integer constant via `C = convexHull ℝ S` (`§1`, p. 2).

## Source correspondence

- `three_slice_manuscript.tex` (`\label{sec:intro}`, p. 2):
  sharpness construction (`threeSlice_sharpness`, `threeSlice_mixedInt_sharpness`).
-/

public section

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2609_32953

private noncomputable def centroidBase : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3]

private lemma centroidBase_mem_fullSimplex : centroidBase ∈ TauCeti.fullSimplex 2 := by
  rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, by change (1 / 3 : ℝ) + 1 / 3 ≤ 1; norm_num⟩
  fin_cases i <;> (change (0 : ℝ) ≤ 1 / 3; norm_num)

private noncomputable def scaledTriangle (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Real.sqrt (1 - ε) • TauCeti.fullSimplex 2

private noncomputable def homotheticTriangle (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((1 - Real.sqrt (2 * ε / (1 - ε))) • (Real.sqrt (1 - ε) • centroidBase)) +ᵥ
    (Real.sqrt (2 * ε / (1 - ε)) • scaledTriangle ε)

private lemma centroid_mem_scaledTriangle (ε : ℝ) :
    Real.sqrt (1 - ε) • centroidBase ∈ scaledTriangle ε :=
  Set.smul_mem_smul_set centroidBase_mem_fullSimplex

private lemma centroid_mem_homotheticTriangle (ε : ℝ) :
    Real.sqrt (1 - ε) • centroidBase ∈ homotheticTriangle ε := by
  let lam := Real.sqrt (2 * ε / (1 - ε))
  let b := Real.sqrt (1 - ε) • centroidBase
  refine ⟨lam • b, Set.smul_mem_smul_set (centroid_mem_scaledTriangle ε), ?_⟩
  change (1 - lam) • b + lam • b = b
  rw [← add_smul, sub_add_cancel, one_smul]

private lemma homotheticTriangle_subset_scaledTriangle {ε : ℝ} (hε1 : ε < 1 / 3) :
    homotheticTriangle ε ⊆ scaledTriangle ε := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  let lam := Real.sqrt (2 * ε / (1 - ε))
  let b := Real.sqrt (1 - ε) • centroidBase
  have h1ε : 0 < 1 - ε := by linarith
  have hlam1 : lam ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one h1ε).mpr (by linarith))
  change (1 - lam) • b + lam • x ∈ scaledTriangle ε
  exact (TauCeti.convex_fullSimplex 2).smul _ (centroid_mem_scaledTriangle ε) hx
    (sub_nonneg.mpr hlam1) (Real.sqrt_nonneg _) (sub_add_cancel 1 lam)

private lemma volume_real_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r)
    (T : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (r • T) = r ^ 2 * volume.real T := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hr T, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
  rfl

private lemma volume_real_scaledTriangle {ε : ℝ} (hε1 : ε < 1 / 3) :
    volume.real (scaledTriangle ε) = (1 - ε) / 2 := by
  have h1ε : 0 ≤ 1 - ε := by linarith
  rw [scaledTriangle, volume_real_smul_of_nonneg (Real.sqrt_nonneg _) _,
    Real.sq_sqrt h1ε, TauCeti.volume_real_fullSimplex 2]
  have hfac : ((Nat.factorial 2 : ℝ)⁻¹) = 1 / 2 := by norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma volume_real_homotheticTriangle {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    volume.real (homotheticTriangle ε) = ε := by
  have h1ε : 0 < 1 - ε := by linarith
  have hratio : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) h1ε.le
  rw [homotheticTriangle, Measure.real, measure_vadd]
  change volume.real (Real.sqrt (2 * ε / (1 - ε)) • scaledTriangle ε) = ε
  rw [volume_real_smul_of_nonneg (Real.sqrt_nonneg _) _, Real.sq_sqrt hratio,
    volume_real_scaledTriangle hε1]
  have hne : 1 - ε ≠ 0 := h1ε.ne'
  field_simp

private noncomputable def sharpnessBodies (ε : ℝ) :
    Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 2))
  | 0 => ⟨homotheticTriangle ε, ((TauCeti.convex_fullSimplex 2).smul _ |>.smul _).vadd _,
      ((TauCeti.isCompact_fullSimplex 2).smul _ |>.smul _).vadd _,
      ⟨_, centroid_mem_homotheticTriangle ε⟩⟩
  | 1 => ⟨scaledTriangle ε, (TauCeti.convex_fullSimplex 2).smul _,
      (TauCeti.isCompact_fullSimplex 2).smul _, ⟨_, centroid_mem_scaledTriangle ε⟩⟩
  | 2 => ⟨scaledTriangle ε, (TauCeti.convex_fullSimplex 2).smul _,
      (TauCeti.isCompact_fullSimplex 2).smul _, ⟨_, centroid_mem_scaledTriangle ε⟩⟩

private lemma sharpnessBodies_measure_ne_top (ε : ℝ) (i : Fin 3) :
    volume (sharpnessBodies ε i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
  (sharpnessBodies ε i).isCompact.measure_lt_top.ne

private lemma sharpnessBodies_volume_sum {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (∑ i : Fin 3, volume.real (sharpnessBodies ε i : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  rw [Fin.sum_univ_three]
  change volume.real (homotheticTriangle ε) + volume.real (scaledTriangle ε) +
    volume.real (scaledTriangle ε) = 1
  rw [volume_real_homotheticTriangle hε0 hε1, volume_real_scaledTriangle hε1]; ring

private lemma sharpnessBodies_midpoint {ε : ℝ} (hε1 : ε < 1 / 3) :
    (1 / 2 : ℝ) • ((sharpnessBodies ε 0 : Set (EuclideanSpace ℝ (Fin 2))) +
      (sharpnessBodies ε 2 : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      (sharpnessBodies ε 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  change (1 / 2 : ℝ) • (x + y) ∈ scaledTriangle ε
  rw [smul_add]
  exact (TauCeti.convex_fullSimplex 2).smul _
    (homotheticTriangle_subset_scaledTriangle hε1 hx) hy
    (by norm_num) (by norm_num) (by norm_num)

private lemma inner_fin2 (n p : EuclideanSpace ℝ (Fin 2)) :
    ⟪n, p⟫ = n 0 * p 0 + n 1 * p 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]; ring

private lemma volume_real_involutive_affine_image
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hLL : L.comp L = LinearMap.id)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hinv : Function.Involutive g)
    (hvadd : ∀ p v : EuclideanSpace ℝ (Fin 2), g (v +ᵥ p) = L v +ᵥ g p)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (g '' S) = volume.real S := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInvolutive L fun x ↦ LinearMap.congr_fun hLL x
  let f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := g, invFun := g, left_inv := hinv, right_inv := hinv,
      linear := eL, map_vadd' := hvadd }
  have hdet : |LinearMap.det (f.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))| = 1 := by
    refine (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp ?_
    rw [sq_abs, sq, ← LinearMap.det_comp]
    change LinearMap.det (L.comp L) = 1 ^ 2; rw [hLL, LinearMap.det_id, one_pow]
  change (volume (f '' S)).toReal = volume.real S
  rw [Measure.addHaar_image_affineEquiv volume f S, hdet, ENNReal.ofReal_one, one_mul]; rfl

private lemma volume_real_vertex_swap_cut : ∀ j : Fin 2,
    volume.real {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q j} = 2 / 9
  | ⟨0, _⟩ => by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q ↦ WithLp.toLp 2 ![-q 0 - q 1, q 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![1 - q 0 - q 1, q 1]
    have hset : {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 0} =
        g '' ((2 / 3 : ℝ) • TauCeti.fullSimplex 2) := by
      ext p; simp only [mem_ofPred_eq, TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two, mem_image,
        mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      constructor
      · rintro ⟨⟨hp0, hpsum⟩, hpcut⟩
        have hp1' : 0 ≤ p 1 := hp0 1
        refine ⟨g p, ⟨fun i ↦ ?_, ?_⟩, by ext i; fin_cases i <;> simp [g]; ring⟩
        · fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, g]
          · change 0 ≤ (2 / 3 : ℝ)⁻¹ * (1 - p 0 - p 1); linarith
          · change 0 ≤ (2 / 3 : ℝ)⁻¹ * p 1; linarith
        · simp only [PiLp.smul_apply, smul_eq_mul, g]
          change (2 / 3 : ℝ)⁻¹ * (1 - p 0 - p 1) + (2 / 3 : ℝ)⁻¹ * p 1 ≤ 1; linarith
      · rintro ⟨q, ⟨hq0, hqsum⟩, rfl⟩
        have hq0' : 0 ≤ q 0 := by
          have := hq0 0; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
        have hq1' : 0 ≤ q 1 := by
          have := hq0 1; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
        simp only [PiLp.smul_apply, smul_eq_mul] at hqsum
        refine ⟨⟨fun i ↦ ?_, by change (1 - q 0 - q 1) + q 1 ≤ 1; linarith⟩,
          by change 1 / 3 ≤ 1 - q 0 - q 1; linarith⟩
        fin_cases i
        · change 0 ≤ 1 - q 0 - q 1; linarith
        · change 0 ≤ q 1; exact hq1'
    change volume.real {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 0} = 2 / 9
    rw [hset, volume_real_involutive_affine_image L
      (by ext x i; fin_cases i <;> simp [L]) g
      (fun q ↦ by ext i; fin_cases i <;> simp [g]; ring)
      (fun p v ↦ by ext i; fin_cases i <;> simp [g, L]; ring),
      volume_real_smul_of_nonneg (by norm_num) _, TauCeti.volume_real_fullSimplex 2]
    norm_num [Nat.factorial]
  | ⟨1, _⟩ => by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q ↦ WithLp.toLp 2 ![q 0, -q 0 - q 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q 0, 1 - q 0 - q 1]
    have hset : {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 1} =
        g '' ((2 / 3 : ℝ) • TauCeti.fullSimplex 2) := by
      ext p; simp only [mem_ofPred_eq, TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two, mem_image,
        mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      constructor
      · rintro ⟨⟨hp0, hpsum⟩, hpcut⟩
        have hp0' : 0 ≤ p 0 := hp0 0
        refine ⟨g p, ⟨fun i ↦ ?_, ?_⟩, by ext i; fin_cases i <;> simp [g]⟩
        · fin_cases i <;> simp only [PiLp.smul_apply, smul_eq_mul, g]
          · change 0 ≤ (2 / 3 : ℝ)⁻¹ * p 0; linarith
          · change 0 ≤ (2 / 3 : ℝ)⁻¹ * (1 - p 0 - p 1); linarith
        · simp only [PiLp.smul_apply, smul_eq_mul, g]
          change (2 / 3 : ℝ)⁻¹ * p 0 + (2 / 3 : ℝ)⁻¹ * (1 - p 0 - p 1) ≤ 1; linarith
      · rintro ⟨q, ⟨hq0, hqsum⟩, rfl⟩
        have hq0' : 0 ≤ q 0 := by
          have := hq0 0; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
        have hq1' : 0 ≤ q 1 := by
          have := hq0 1; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
        simp only [PiLp.smul_apply, smul_eq_mul] at hqsum
        refine ⟨⟨fun i ↦ ?_, by change q 0 + (1 - q 0 - q 1) ≤ 1; linarith⟩,
          by change 1 / 3 ≤ 1 - q 0 - q 1; linarith⟩
        fin_cases i
        · change 0 ≤ q 0; exact hq0'
        · change 0 ≤ 1 - q 0 - q 1; linarith
    change volume.real {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 1} = 2 / 9
    rw [hset, volume_real_involutive_affine_image L
      (by ext x i; fin_cases i <;> simp [L]) g
      (fun q ↦ by ext i; fin_cases i <;> simp [g])
      (fun p v ↦ by ext i; fin_cases i <;> simp [g, L]; ring),
      volume_real_smul_of_nonneg (by norm_num) _, TauCeti.volume_real_fullSimplex 2]
    norm_num [Nat.factorial]

private lemma exists_cut_fullSimplex (u : EuclideanSpace ℝ (Fin 2))
    (hu : u ∈ TauCeti.fullSimplex 2) :
    ∃ (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      n ≠ 0 ∧ ⟪n, u⟫ ≤ c ∧
      (∀ q ∈ TauCeti.fullSimplex 2, -2 ≤ ⟪n, q⟫ - c) ∧
      volume.real {q ∈ TauCeti.fullSimplex 2 | ⟪n, q⟫ ≤ c} = 2 / 9 := by
  rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hu
  rcases hu with ⟨hu0, husum⟩
  have htri : 1 / 3 ≤ 1 - u 0 - u 1 ∨ 1 / 3 ≤ u 0 ∨ 1 / 3 ≤ u 1 := by
    by_contra h; push Not at h; linarith
  rcases htri with h0 | h1 | h2
  · refine ⟨WithLp.toLp 2 ![1, 1], 2 / 3, ?_, ?_, ?_, ?_⟩
    · intro hn; have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hn; simp at h0'
    · rw [inner_fin2]; change 1 * u 0 + 1 * u 1 ≤ 2 / 3; linarith
    · intro q hq; rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hq
      rw [inner_fin2]; change -2 ≤ 1 * q 0 + 1 * q 1 - 2 / 3; linarith [hq.1 0, hq.1 1]
    · have hset : {q ∈ TauCeti.fullSimplex 2 | ⟪WithLp.toLp 2 ![1, 1], q⟫ ≤ 2 / 3} =
          (2 / 3 : ℝ) • TauCeti.fullSimplex 2 := by
        ext q
        simp only [mem_ofPred_eq, inner_fin2, TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two,
          mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 / 3 : ℝ) ≠ 0)]
        change ((∀ i, 0 ≤ q i) ∧ q 0 + q 1 ≤ 1) ∧ 1 * q 0 + 1 * q 1 ≤ 2 / 3 ↔
          (∀ i, 0 ≤ ((2 / 3 : ℝ)⁻¹ • q) i) ∧ ((2 / 3 : ℝ)⁻¹ • q) 0 + ((2 / 3 : ℝ)⁻¹ • q) 1 ≤ 1
        constructor
        · rintro ⟨⟨hq0, _⟩, hqcut⟩
          exact ⟨fun i ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (by norm_num) (hq0 i),
            by simp only [PiLp.smul_apply, smul_eq_mul]; linarith⟩
        · rintro ⟨hq0, hqsum⟩
          have hq0' : 0 ≤ q 0 := by
            have := hq0 0; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
          have hq1' : 0 ≤ q 1 := by
            have := hq0 1; simp only [PiLp.smul_apply, smul_eq_mul] at this; linarith
          simp only [PiLp.smul_apply, smul_eq_mul] at hqsum
          exact ⟨⟨fun i ↦ by fin_cases i <;> assumption, by linarith⟩, by linarith⟩
      rw [hset, volume_real_smul_of_nonneg (by norm_num) _, TauCeti.volume_real_fullSimplex 2]
      norm_num [Nat.factorial]
  · refine ⟨WithLp.toLp 2 ![-1, 0], -1 / 3, ?_, ?_, ?_, ?_⟩
    · intro hn; have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hn; simp at h0'
    · rw [inner_fin2]; change (-1) * u 0 + 0 * u 1 ≤ -1 / 3; linarith
    · intro q hq; rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hq
      rw [inner_fin2]; change -2 ≤ (-1) * q 0 + 0 * q 1 - (-1 / 3); linarith [hq.1 1, hq.2]
    · have hset : {q ∈ TauCeti.fullSimplex 2 | ⟪WithLp.toLp 2 ![-1, 0], q⟫ ≤ -1 / 3} =
          {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 0} := by
        ext q; simp only [mem_ofPred_eq, inner_fin2]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by change (-1) * q 0 + 0 * q 1 ≤ -1 / 3 at h; linarith,
           fun h ↦ by change (-1) * q 0 + 0 * q 1 ≤ -1 / 3; linarith⟩
      rw [hset, volume_real_vertex_swap_cut 0]
  · refine ⟨WithLp.toLp 2 ![0, -1], -1 / 3, ?_, ?_, ?_, ?_⟩
    · intro hn; have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hn; simp at h1'
    · rw [inner_fin2]; change 0 * u 0 + (-1) * u 1 ≤ -1 / 3; linarith
    · intro q hq; rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hq
      rw [inner_fin2]; change -2 ≤ 0 * q 0 + (-1) * q 1 - (-1 / 3); linarith [hq.1 0, hq.2]
    · have hset : {q ∈ TauCeti.fullSimplex 2 | ⟪WithLp.toLp 2 ![0, -1], q⟫ ≤ -1 / 3} =
          {q ∈ TauCeti.fullSimplex 2 | 1 / 3 ≤ q 1} := by
        ext q; simp only [mem_ofPred_eq, inner_fin2]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by change 0 * q 0 + (-1) * q 1 ≤ -1 / 3 at h; linarith,
           fun h ↦ by change 0 * q 0 + (-1) * q 1 ≤ -1 / 3; linarith⟩
      rw [hset, volume_real_vertex_swap_cut 1]

private lemma sliceMass_half_le_zero_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    sliceMass (fun i ↦ (sharpnessBodies ε i : Set _))
      {p | ⟪sliceEmbed 1 0, p⟫ ≤ 1 / 2} = ε := by
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (sharpnessBodies ε i : Set _)
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {p | ⟪sliceEmbed 1 0, p⟫ ≤ 1 / 2}
  rw [sliceMass_eq_sum A (sharpnessBodies_measure_ne_top ε) H, Fin.sum_univ_three]
  have h0 : A 0 ∩ sliceFiber H ((0 : Fin 3) : ℝ) = A 0 := by
    ext p; simp only [mem_inter_iff, mem_sliceFiber_iff, and_iff_left_iff_imp]
    intro _; change ⟪sliceEmbed 1 0, sliceEmbed ((0 : Fin 3) : ℝ) p⟫ ≤ 1 / 2
    rw [inner_sliceEmbed]; norm_num
  have h1 : A 1 ∩ sliceFiber H ((1 : Fin 3) : ℝ) = ∅ := by
    ext p; simp only [mem_inter_iff, mem_sliceFiber_iff, mem_empty_iff_false, iff_false, not_and]
    intro _; change ¬ ⟪sliceEmbed 1 0, sliceEmbed ((1 : Fin 3) : ℝ) p⟫ ≤ 1 / 2
    rw [inner_sliceEmbed]; norm_num
  have h2 : A 2 ∩ sliceFiber H ((2 : Fin 3) : ℝ) = ∅ := by
    ext p; simp only [mem_inter_iff, mem_sliceFiber_iff, mem_empty_iff_false, iff_false, not_and]
    intro _; change ¬ ⟪sliceEmbed 1 0, sliceEmbed ((2 : Fin 3) : ℝ) p⟫ ≤ 1 / 2
    rw [inner_sliceEmbed]; norm_num
  rw [h0, h1, h2, measureReal_empty, add_zero, add_zero]
  exact volume_real_homotheticTriangle hε0 hε1

private lemma sharpnessBodies_depth_zero_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {x : EuclideanSpace ℝ (Fin 2)} :
    halfspaceDepth (threeSliceSet (fun i ↦ (sharpnessBodies ε i : Set _)))
      (sliceEmbed 0 x) ≤ ε := by
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {p | ⟪sliceEmbed 1 0, p⟫ ≤ 1 / 2}
  have hH : IsClosedHalfspace H :=
    (isClosedHalfspace_def H).mpr ⟨sliceEmbed 1 0, 1 / 2, by simp, rfl⟩
  have hxH : sliceEmbed 0 x ∈ H := by
    change ⟪sliceEmbed 1 0, sliceEmbed 0 x⟫ ≤ 1 / 2; rw [inner_sliceEmbed]; norm_num
  exact (halfspaceDepth_threeSliceSet_le_of_mem _ hH hxH).trans
    (sliceMass_half_le_zero_eq hε0 hε1).le

private lemma tilted_halfspace_sliceMass_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {z₀ z₁ : Fin 3} (hz : z₀ = 1 ∧ z₁ = 2 ∨ z₀ = 2 ∧ z₁ = 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ scaledTriangle ε) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 3)),
      IsClosedHalfspace H ∧ sliceEmbed (z₀ : ℝ) x ∈ H ∧
        sliceMass (fun i ↦ (sharpnessBodies ε i : Set _)) H ≤ 2 / 9 + 7 * ε / 9 := by
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (sharpnessBodies ε i : Set _)
  have h1ε : 0 < 1 - ε := by linarith
  let s := Real.sqrt (1 - ε)
  have hs : 0 < s := Real.sqrt_pos.mpr h1ε
  rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
  obtain ⟨n, c, hn, hnu, hnbd, hvol⟩ := exists_cut_fullSimplex u hu
  let sgn : ℝ := if z₀ = 1 then 3 * s else -3 * s
  let v : EuclideanSpace ℝ (Fin 3) := sliceEmbed sgn n
  have hv : v ≠ 0 := fun h0 ↦ hn ((sliceEmbed_eq_zero.mp h0).2)
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {p | ⟪v, p⟫ ≤ sgn * (z₀ : ℝ) + s * c}
  refine ⟨H, (isClosedHalfspace_def H).mpr ⟨v, sgn * (z₀ : ℝ) + s * c, hv, rfl⟩, ?_, ?_⟩
  · change ⟪sliceEmbed sgn n, sliceEmbed (z₀ : ℝ) (s • u)⟫ ≤ sgn * (z₀ : ℝ) + s * c
    rw [inner_sliceEmbed, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left hnu hs.le]
  · rw [sliceMass_eq_sum A (sharpnessBodies_measure_ne_top ε) H, Fin.sum_univ_three]
    have h0le : volume.real (A 0 ∩ sliceFiber H ((0 : Fin 3) : ℝ)) ≤ ε :=
      (measureReal_mono inter_subset_left (sharpnessBodies_measure_ne_top ε 0)).trans
        (volume_real_homotheticTriangle hε0 hε1).le
    have hcut_vol : volume.real (s • {q ∈ TauCeti.fullSimplex 2 | ⟪n, q⟫ ≤ c}) =
        2 / 9 - 2 * ε / 9 := by
      rw [volume_real_smul_of_nonneg hs.le _, hvol, Real.sq_sqrt h1ε.le]; ring
    have hsame (k : Fin 3) (hk : A k = scaledTriangle ε) (hkz : k = z₀) :
        A k ∩ sliceFiber H (k : ℝ) = s • {q ∈ TauCeti.fullSimplex 2 | ⟪n, q⟫ ≤ c} := by
      subst hkz; ext p; simp only [mem_inter_iff, mem_sliceFiber_iff, hk]
      change p ∈ s • TauCeti.fullSimplex 2 ∧
        ⟪sliceEmbed sgn n, sliceEmbed (k : ℝ) p⟫ ≤ sgn * (k : ℝ) + s * c ↔
        p ∈ s • {q ∈ TauCeti.fullSimplex 2 | ⟪n, q⟫ ≤ c}
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hpH⟩
        rw [inner_sliceEmbed, real_inner_smul_right] at hpH
        exact ⟨q, ⟨hq, (mul_le_mul_iff_right₀ hs).mp (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hnq⟩, rfl⟩
        refine ⟨⟨q, hq, rfl⟩, ?_⟩
        rw [inner_sliceEmbed, real_inner_smul_right]
        linarith [mul_le_mul_of_nonneg_left hnq hs.le]
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2eq : A 2 ∩ sliceFiber H ((2 : Fin 3) : ℝ) = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_sliceFiber_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨q, hq, rfl⟩ hpH
        change ⟪sliceEmbed (3 * s) n, sliceEmbed ((2 : Fin 3) : ℝ) (s • q)⟫ ≤
          3 * s * ((1 : Fin 3) : ℝ) + s * c at hpH
        rw [inner_sliceEmbed, real_inner_smul_right] at hpH
        have hbd := hnbd q hq
        have hmul : -2 * s ≤ s * ⟪n, q⟫ - s * c := by nlinarith
        norm_num at hpH; linarith
      rw [hsame 1 rfl rfl, hcut_vol, h2eq, measureReal_empty, add_zero]; linarith
    · have h1eq : A 1 ∩ sliceFiber H ((1 : Fin 3) : ℝ) = ∅ := by
        ext p
        simp only [mem_inter_iff, mem_sliceFiber_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨q, hq, rfl⟩ hpH
        change ⟪sliceEmbed (-3 * s) n, sliceEmbed ((1 : Fin 3) : ℝ) (s • q)⟫ ≤
          (-3 * s) * ((2 : Fin 3) : ℝ) + s * c at hpH
        rw [inner_sliceEmbed, real_inner_smul_right] at hpH
        have hbd := hnbd q hq
        have hmul : -2 * s ≤ s * ⟪n, q⟫ - s * c := by nlinarith
        norm_num at hpH; linarith
      rw [h1eq, hsame 2 rfl rfl, hcut_vol, measureReal_empty, add_zero]; linarith

private lemma sharpnessBodies_exists_halfspace_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ threeSliceSet (fun i ↦ (sharpnessBodies ε i : Set _))) :
    ∃ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H ∧ y ∈ H ∧
      sliceMass (fun i ↦ (sharpnessBodies ε i : Set _)) H ≤ 2 / 9 + 7 * ε / 9 := by
  rcases (mem_threeSliceSet_iff _ y).mp hy with ⟨i, x, hx, rfl⟩
  fin_cases i
  · refine ⟨{p | ⟪sliceEmbed 1 0, p⟫ ≤ 1 / 2},
      (isClosedHalfspace_def _).mpr ⟨sliceEmbed 1 0, 1 / 2, by simp, rfl⟩, ?_, ?_⟩
    · change ⟪sliceEmbed 1 0, sliceEmbed ((0 : Fin 3) : ℝ) x⟫ ≤ 1 / 2
      rw [inner_sliceEmbed]; norm_num
    · rw [sliceMass_half_le_zero_eq hε0 hε1]; linarith
  · exact tilted_halfspace_sliceMass_le hε0 hε1 (Or.inl ⟨rfl, rfl⟩) hx
  · exact tilted_halfspace_sliceMass_le hε0 hε1 (Or.inr ⟨rfl, rfl⟩) hx

/-- **Sharpness of the `2 / 9` constant for three planar convex bodies** (`§1`, p. 2):
for every `0 < ε < 1 / 3`, there exist planar convex bodies `A : Fin 3 → ConvexBody (ℝ²)`
satisfying `∑ i, |A i| = 1` and `(1 / 2) • (A 0 + A 2) ⊆ A 1` such that:
1. every `x ∈ A 0` has `halfspaceDepth S (sliceEmbed 0 x) ≤ ε`, and
2. every `y ∈ S` has `halfspaceDepth S y ≤ 2 / 9 + 7 * ε / 9`. -/
theorem threeSlice_sharpness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (∑ i : Fin 3, volume.real (A i : Set (EuclideanSpace ℝ (Fin 2)))) = 1 ∧
      (1 / 2 : ℝ) • ((A 0 : Set (EuclideanSpace ℝ (Fin 2))) +
        (A 2 : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ (A 1 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x ∈ (A 0 : Set (EuclideanSpace ℝ (Fin 2))),
        halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2)))))
          (sliceEmbed 0 x) ≤ ε) ∧
      (∀ y ∈ threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2)))),
        halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2))))) y ≤
          2 / 9 + 7 * ε / 9) := by
  refine ⟨sharpnessBodies ε, sharpnessBodies_volume_sum hε0 hε1,
    sharpnessBodies_midpoint hε1,
    fun _ _ ↦ sharpnessBodies_depth_zero_le hε0 hε1,
    fun y hy ↦ ?_⟩
  obtain ⟨H, hH, hyH, hmass⟩ := sharpnessBodies_exists_halfspace_le hε0 hε1 hy
  exact (halfspaceDepth_threeSliceSet_le_of_mem _ hH hyH).trans hmass

private noncomputable def convexCombMap :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)
  | (t, x₀, x₁, x₂) =>
      (1 - t 0 - t 1) • sliceEmbed 0 x₀ + t 0 • sliceEmbed 1 x₁ + t 1 • sliceEmbed 2 x₂

private lemma convexCombMap_eq (t x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    convexCombMap (t, x₀, x₁, x₂) =
      sliceEmbed (t 0 + 2 * t 1) ((1 - t 0 - t 1) • x₀ + t 0 • x₁ + t 1 • x₂) := by
  rw [convexCombMap, ← sliceEmbed_smul, ← sliceEmbed_smul, ← sliceEmbed_smul,
    ← sliceEmbed_add, ← sliceEmbed_add]
  congr 1; ring

private lemma continuous_convexCombMap : Continuous convexCombMap := by
  unfold convexCombMap
  let P := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  have hproj (i : Fin 2) : Continuous fun p : P ↦ p.1 i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_fst
  have hx0 : Continuous fun p : P ↦ sliceEmbed 0 p.2.1 :=
    (continuous_sliceEmbed 0).comp (continuous_fst.comp continuous_snd)
  have hx1 : Continuous fun p : P ↦ sliceEmbed 1 p.2.2.1 :=
    (continuous_sliceEmbed 1).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hx2 : Continuous fun p : P ↦ sliceEmbed 2 p.2.2.2 :=
    (continuous_sliceEmbed 2).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact (((continuous_const.sub (hproj 0)).sub (hproj 1)).smul hx0).add
    ((hproj 0).smul hx1) |>.add ((hproj 1).smul hx2)

private lemma convexHull_threeSliceSet_eq (ε : ℝ) :
    convexHull ℝ (threeSliceSet (fun i ↦ (sharpnessBodies ε i : Set _))) =
      convexCombMap '' (TauCeti.fullSimplex 2 ×ˢ
        (sharpnessBodies ε 0 : Set _) ×ˢ
        (sharpnessBodies ε 1 : Set _) ×ˢ
        (sharpnessBodies ε 2 : Set _)) := by
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (sharpnessBodies ε i : Set _)
  let D := TauCeti.fullSimplex 2 ×ˢ A 0 ×ˢ A 1 ×ˢ A 2
  have hconvD : Convex ℝ (convexCombMap '' D) := by
    rintro _ ⟨⟨t, x₀, x₁, x₂⟩, ⟨ht, hx₀, hx₁, hx₂⟩, rfl⟩
      _ ⟨⟨s, y₀, y₁, y₂⟩, ⟨hs, hy₀, hy₁, hy₂⟩, rfl⟩ a b ha hb hab
    have hts : a • t + b • s ∈ TauCeti.fullSimplex 2 :=
      TauCeti.convex_fullSimplex 2 ht hs ha hb hab
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at ht hs
    have ht0 : 0 ≤ 1 - t 0 - t 1 := by linarith [ht.2]
    have hs0 : 0 ≤ 1 - s 0 - s 1 := by linarith [hs.2]
    let t' := a • t + b • s
    have pick (u v d : EuclideanSpace ℝ (Fin 2)) {K : Set (EuclideanSpace ℝ (Fin 2))}
        (hK : Convex ℝ K) (hu : u ∈ K) (hv : v ∈ K) (hd : d ∈ K)
        (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
        ∃ z ∈ K, (α + β) • z = α • u + β • v := by
      by_cases h0 : α + β = 0
      · have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        exact ⟨d, hd, by simp [hα0, hβ0]⟩
      · have hpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm h0)
        refine ⟨(α / (α + β)) • u + (β / (α + β)) • v,
          hK hu hv (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) ?_, ?_⟩
        · rw [← add_div, div_self hpos.ne']
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne']
    let c₀ := Real.sqrt (1 - ε) • centroidBase
    obtain ⟨z₀, hz₀, hzeq₀⟩ := pick x₀ y₀ c₀ (sharpnessBodies ε 0).convex
      hx₀ hy₀ (centroid_mem_homotheticTriangle ε) (a * (1 - t 0 - t 1)) (b * (1 - s 0 - s 1))
      (mul_nonneg ha ht0) (mul_nonneg hb hs0)
    obtain ⟨z₁, hz₁, hzeq₁⟩ := pick x₁ y₁ c₀ (sharpnessBodies ε 1).convex
      hx₁ hy₁ (centroid_mem_scaledTriangle ε) (a * t 0) (b * s 0)
      (mul_nonneg ha (ht.1 0)) (mul_nonneg hb (hs.1 0))
    obtain ⟨z₂, hz₂, hzeq₂⟩ := pick x₂ y₂ c₀ (sharpnessBodies ε 2).convex
      hx₂ hy₂ (centroid_mem_scaledTriangle ε) (a * t 1) (b * s 1)
      (mul_nonneg ha (ht.1 1)) (mul_nonneg hb (hs.1 1))
    refine ⟨(t', z₀, z₁, z₂), ⟨hts, hz₀, hz₁, hz₂⟩, ?_⟩
    have hw0_eq : 1 - t' 0 - t' 1 = a * (1 - t 0 - t 1) + b * (1 - s 0 - s 1) := by
      simp only [t', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have hw1_eq : t' 0 = a * t 0 + b * s 0 := by simp [t']
    have hw2_eq : t' 1 = a * t 1 + b * s 1 := by simp [t']
    have hemb (r α β : ℝ) (z x y : EuclideanSpace ℝ (Fin 2))
        (hz : (α + β) • z = α • x + β • y) :
        (α + β) • sliceEmbed r z = α • sliceEmbed r x + β • sliceEmbed r y := by
      rw [← sliceEmbed_smul, hz, ← sliceEmbed_smul, ← sliceEmbed_smul, ← sliceEmbed_add]
      congr 1; ring
    rw [convexCombMap, hw0_eq, hw1_eq, hw2_eq,
      hemb 0 _ _ z₀ x₀ y₀ hzeq₀, hemb 1 _ _ z₁ x₁ y₁ hzeq₁, hemb 2 _ _ z₂ x₂ y₂ hzeq₂]
    simp only [convexCombMap, smul_add, smul_smul]; abel
  have hSsub : threeSliceSet A ⊆ convexCombMap '' D := by
    intro y hy
    rcases (mem_threeSliceSet_iff A y).mp hy with ⟨i, x, hx, rfl⟩
    let c₀ := Real.sqrt (1 - ε) • centroidBase
    have hc₀ : c₀ ∈ A 0 := centroid_mem_homotheticTriangle ε
    have hc₁ : c₀ ∈ A 1 := centroid_mem_scaledTriangle ε
    have hc₂ : c₀ ∈ A 2 := centroid_mem_scaledTriangle ε
    fin_cases i
    · refine ⟨(0, x, c₀, c₀), ⟨TauCeti.zero_mem_fullSimplex 2, hx, hc₁, hc₂⟩, ?_⟩
      simp [convexCombMap]
    · refine ⟨(WithLp.toLp 2 ![1, 0], c₀, x, c₀), ⟨?_, hc₀, hx, hc₂⟩, ?_⟩
      · rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
        exact ⟨fun k ↦ by fin_cases k <;> norm_num, by norm_num⟩
      · simp [convexCombMap]
    · refine ⟨(WithLp.toLp 2 ![0, 1], c₀, c₀, x), ⟨?_, hc₀, hc₁, hx⟩, ?_⟩
      · rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
        exact ⟨fun k ↦ by fin_cases k <;> norm_num, by norm_num⟩
      · simp [convexCombMap]
  refine Subset.antisymm (convexHull_min hSsub hconvD) ?_
  rintro _ ⟨⟨t, x₀, x₁, x₂⟩, ⟨ht, hx₀, hx₁, hx₂⟩, rfl⟩
  change t ∈ TauCeti.fullSimplex 2 at ht
  rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at ht
  have ht0 : 0 ≤ 1 - t 0 - t 1 := by linarith [ht.2]
  have hy0 : sliceEmbed 0 x₀ ∈ convexHull ℝ (threeSliceSet A) :=
    subset_convexHull ℝ _ ((mem_threeSliceSet_iff A _).mpr ⟨0, x₀, hx₀, by norm_num⟩)
  have hy1 : sliceEmbed 1 x₁ ∈ convexHull ℝ (threeSliceSet A) :=
    subset_convexHull ℝ _ ((mem_threeSliceSet_iff A _).mpr ⟨1, x₁, hx₁, by norm_num⟩)
  have hy2 : sliceEmbed 2 x₂ ∈ convexHull ℝ (threeSliceSet A) :=
    subset_convexHull ℝ _ ((mem_threeSliceSet_iff A _).mpr ⟨2, x₂, hx₂, by norm_num⟩)
  by_cases h12 : t 0 + t 1 = 0
  · have h1 : t 0 = 0 := by linarith [ht.1 0, ht.1 1]
    have h2 : t 1 = 0 := by linarith [ht.1 0, ht.1 1]
    simpa [convexCombMap, h1, h2] using hy0
  · have hpos : 0 < t 0 + t 1 := lt_of_le_of_ne (add_nonneg (ht.1 0) (ht.1 1)) (Ne.symm h12)
    have hcomb12 := convex_convexHull ℝ _ hy1 hy2
      (div_nonneg (ht.1 0) hpos.le) (div_nonneg (ht.1 1) hpos.le)
      (by rw [← add_div, div_self hpos.ne'])
    have hcomb := convex_convexHull ℝ _ hy0 hcomb12 ht0 hpos.le (by ring)
    simpa [convexCombMap, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne', add_assoc] using hcomb

private lemma sliceFiber_convexHull_eq {ε : ℝ} (hε1 : ε < 1 / 3) (z : ℤ) :
    sliceFiber (convexHull ℝ (threeSliceSet (fun i ↦ (sharpnessBodies ε i : Set _)))) (z : ℝ) =
      sliceFiber (threeSliceSet (fun i ↦ (sharpnessBodies ε i : Set _))) (z : ℝ) := by
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (sharpnessBodies ε i : Set _)
  ext x
  constructor
  · intro hx
    rw [mem_sliceFiber_iff, convexHull_threeSliceSet_eq ε] at hx
    rcases hx with ⟨⟨t, x₀, x₁, x₂⟩, ⟨ht, hx₀, hx₁, hx₂⟩, hfeq⟩
    change t ∈ TauCeti.fullSimplex 2 at ht
    change x₀ ∈ A 0 at hx₀; change x₁ ∈ A 1 at hx₁; change x₂ ∈ A 2 at hx₂
    rw [convexCombMap_eq, sliceEmbed_inj] at hfeq
    rcases hfeq with ⟨hz, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at ht
    have ht0 : 0 ≤ 1 - t 0 - t 1 := by linarith [ht.2]
    have hz_int : z = 0 ∨ z = 1 ∨ z = 2 := by
      have h0' : (0 : ℤ) ≤ z := by exact_mod_cast (by linarith [ht.1 0, ht.1 1] : (0 : ℝ) ≤ z)
      have h2' : z ≤ 2 := by exact_mod_cast (by linarith [ht.1 0, ht.1 1] : (z : ℝ) ≤ 2)
      omega
    rcases hz_int with rfl | rfl | rfl
    · have ht1z : t 0 = 0 := by norm_num at hz; linarith [ht.1 0, ht.1 1]
      have ht2z : t 1 = 0 := by norm_num at hz; linarith [ht.1 0, ht.1 1]
      rw [ht1z, ht2z, sub_zero, sub_zero, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact (mem_sliceFiber_iff _ _ _).mpr
        ((mem_threeSliceSet_iff A _).mpr ⟨0, x₀, hx₀, by norm_num⟩)
    · have ht02 : 1 - t 0 - t 1 = t 1 := by norm_num at hz; linarith
      have ht1eq : t 0 = 1 - 2 * t 1 := by norm_num at hz; linarith
      have hmid : (1 / 2 : ℝ) • (x₀ + x₂) ∈ A 1 :=
        sharpnessBodies_midpoint hε1 ⟨x₀ + x₂, ⟨x₀, hx₀, x₂, hx₂, rfl⟩, rfl⟩
      have hcomb : (1 - t 0 - t 1) • x₀ + t 0 • x₁ + t 1 • x₂ =
          (2 * t 1) • ((1 / 2 : ℝ) • (x₀ + x₂)) + (1 - 2 * t 1) • x₁ := by
        rw [ht02, ht1eq]; ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hx_mem : (1 - t 0 - t 1) • x₀ + t 0 • x₁ + t 1 • x₂ ∈ A 1 := by
        rw [hcomb]
        exact (sharpnessBodies ε 1).convex hmid hx₁
          (by linarith [ht.1 1]) (by linarith [ht.1 0]) (by ring)
      exact (mem_sliceFiber_iff _ _ _).mpr
        ((mem_threeSliceSet_iff A _).mpr ⟨1, _, hx_mem, by norm_num⟩)
    · have ht0z : 1 - t 0 - t 1 = 0 := by norm_num at hz; linarith [ht.1 0, ht.1 1]
      have ht1z : t 0 = 0 := by norm_num at hz; linarith [ht.1 0, ht.1 1]
      have ht2z : t 1 = 1 := by norm_num at hz; linarith [ht.1 0, ht.1 1]
      rw [ht0z, ht1z, ht2z, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      exact (mem_sliceFiber_iff _ _ _).mpr
        ((mem_threeSliceSet_iff A _).mpr ⟨2, x₂, hx₂, by norm_num⟩)
  · intro hx
    rw [mem_sliceFiber_iff] at hx ⊢
    exact subset_convexHull ℝ _ hx

/-- **Sharpness of the `2 / 9` mixed-integer constant** (`§1`, p. 2):
for every `0 < ε < 1 / 3`, setting `C = convexHull ℝ S` for the homothetic-triangle configuration
yields a compact convex set `C ⊆ ℝ³` whose integer slices have positive area for exactly three
integers (`z = 0, 1, 2`), satisfying `mixedIntVolume C = 1`, and such that for every `y ∈ C` with
`y 0 ∈ ℤ`, there exists a closed halfspace `H` containing `y` with
`mixedIntVolume (C ∩ H) ≤ (2 / 9 + 7 * ε / 9) * mixedIntVolume C`. -/
theorem threeSlice_mixedInt_sharpness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact C ∧ Convex ℝ C ∧
      {z : ℤ | 0 < volume.real (sliceFiber C (z : ℝ))}.ncard = 3 ∧
      mixedIntVolume C = 1 ∧
      (∀ y ∈ C, (∃ z : ℤ, y 0 = (z : ℝ)) →
        ∃ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H ∧ y ∈ H ∧
          mixedIntVolume (C ∩ H) ≤ (2 / 9 + 7 * ε / 9) * mixedIntVolume C) := by
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (sharpnessBodies ε i : Set _)
  let S := threeSliceSet A
  let C := convexHull ℝ S
  have hCvol : mixedIntVolume C = 1 := by
    have h1 : mixedIntVolume C = mixedIntVolume S := by
      simp only [mixedIntVolume_def, mixedIntVolumeENN_def]
      congr 1; refine tsum_congr fun k ↦ ?_
      change volume (sliceFiber (convexHull ℝ (threeSliceSet A)) (k : ℝ)) =
        volume (sliceFiber (threeSliceSet A) (k : ℝ))
      rw [sliceFiber_convexHull_eq hε1 k]
    rw [h1, mixedIntVolume_threeSliceSet A (sharpnessBodies_measure_ne_top ε)]
    exact sharpnessBodies_volume_sum hε0 hε1
  refine ⟨C, ?_, convex_convexHull ℝ S, ?_, hCvol, ?_⟩
  · change IsCompact (convexHull ℝ (threeSliceSet A))
    rw [convexHull_threeSliceSet_eq ε]
    exact ((TauCeti.isCompact_fullSimplex 2).prod
      ((sharpnessBodies ε 0).isCompact.prod
        ((sharpnessBodies ε 1).isCompact.prod (sharpnessBodies ε 2).isCompact))).image
      continuous_convexCombMap
  · have hpos_set : {z : ℤ | 0 < volume.real (sliceFiber C (z : ℝ))} =
        (({0, 1, 2} : Finset ℤ) : Set ℤ) := by
      ext z
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      change 0 < volume.real (sliceFiber (convexHull ℝ (threeSliceSet A)) (z : ℝ)) ↔
        z = 0 ∨ z = 1 ∨ z = 2
      rw [sliceFiber_convexHull_eq hε1 z]
      constructor
      · intro hz; by_contra hout
        rw [sliceFiber_threeSliceSet_int_eq_empty A (by omega), measureReal_empty] at hz
        exact lt_irrefl 0 hz
      · rintro (rfl | rfl | rfl)
        · rw [show ((0 : ℤ) : ℝ) = ((0 : Fin 3) : ℝ) by norm_num, sliceFiber_threeSliceSet_fin]
          exact (volume_real_homotheticTriangle hε0 hε1).symm ▸ hε0
        · rw [show ((1 : ℤ) : ℝ) = ((1 : Fin 3) : ℝ) by norm_num, sliceFiber_threeSliceSet_fin]
          change 0 < volume.real (scaledTriangle ε)
          rw [volume_real_scaledTriangle hε1]; linarith
        · rw [show ((2 : ℤ) : ℝ) = ((2 : Fin 3) : ℝ) by norm_num, sliceFiber_threeSliceSet_fin]
          change 0 < volume.real (scaledTriangle ε)
          rw [volume_real_scaledTriangle hε1]; linarith
    rw [hpos_set, Set.ncard_coe_finset]; decide
  · intro y hyC ⟨z, hz⟩
    have hyS : y ∈ S := by
      have hy_fib : TauCeti.euclideanHalfSpaceBoundaryProj 2 y ∈
          sliceFiber (convexHull ℝ (threeSliceSet A)) (z : ℝ) := by
        rw [mem_sliceFiber_iff, ← hz, sliceEmbed_surj]; exact hyC
      rw [sliceFiber_convexHull_eq hε1 z, mem_sliceFiber_iff, ← hz, sliceEmbed_surj] at hy_fib
      exact hy_fib
    obtain ⟨H, hH, hyH, hmass⟩ := sharpnessBodies_exists_halfspace_le hε0 hε1 hyS
    have hCH : mixedIntVolume (C ∩ H) = sliceMass A H := by
      rw [sliceMass_def]; simp only [mixedIntVolume_def, mixedIntVolumeENN_def]
      congr 1; refine tsum_congr fun k ↦ ?_
      change volume (sliceFiber (convexHull ℝ (threeSliceSet A) ∩ H) (k : ℝ)) =
        volume (sliceFiber (threeSliceSet A ∩ H) (k : ℝ))
      rw [sliceFiber_inter, sliceFiber_inter, sliceFiber_convexHull_eq hε1 k]
    exact ⟨H, hH, hyH, by rw [hCH, hCvol, mul_one]; exact hmass⟩

end Papers.arxiv_2609_32953
