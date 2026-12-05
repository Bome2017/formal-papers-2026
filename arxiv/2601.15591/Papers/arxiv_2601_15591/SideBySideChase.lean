module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric L. Grinberg, Mehmet Z. Orhon, "A Wild
   Steiner-Lehmus Chase", arXiv:2601.15591 (v1), https://arxiv.org/abs/2601.15591, DOI:
   https://doi.org/10.1080/00255572.2025.2594896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15591.InternalBisector
public import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Side-by-Side Law-of-Sines Comparison for the Steiner–Lehmus Theorem

This module formalizes the geometric construction and Law-of-Sines chase of Section 3 of
Grinberg and Orhon (`arXiv:2601.15591v1`):
1. Bisecting `∠ B A C = 2α` by segment `AF` of length `ℓ` divides `△ A B C` into the `ℓ`-upper
   triangle `△ A F C` and `ℓ`-lower triangle `△ A F B` with `∠ A F B = γ + α =: γ'` and
   `sin γ' / c = sin (2β) / ℓ`.
2. Bisecting `∠ A B C = 2β` by segment `BE` of length `ℓ'` produces the `ℓ'`-lower triangle
   `△ A E B`. Reflecting across the perpendicular bisector of `AB` (sending `B ↦ A`, `A ↦ B`,
   `E ↦ E'`) places a congruent copy `△ B A E'` alongside `△ A B C` with `dist A E' = ℓ'`,
   `∠ B A E' = β`, and `∠ A B E' = 2α`.
3. Marking the angle `2β + δ` (where `δ = α - β`) from `BA` at vertex `B` intersects segment
   `A E'` at a point `D` with `∠ A D B = γ'`, `dist A D = (sin (2β + δ) / sin (2β)) * ℓ`, and
   `ℓ < dist A D < ℓ'`.

## Main declarations

- `Papers.arxiv_2601_15591.reflectedBisectorFoot`: the image `E'` of `internalBisectorFoot B A C`
  under reflection across `AffineSubspace.perpBisector A B`.
- `Papers.arxiv_2601_15591.comparisonPoint`: the point `D` on `A E'` subtending angle
  `2β + δ` with `BA` at `B`.
- `Papers.arxiv_2601_15591.angle_upper_bisector_add_gammaPrime_eq_pi`,
  `Papers.arxiv_2601_15591.angle_lower_add_upper_bisector_eq_pi`,
  `Papers.arxiv_2601_15591.angle_lower_bisector_eq_gammaPrime`: supplementary-angle derivation
  showing `∠ A F B = γ + α = γ'`.
- `Papers.arxiv_2601_15591.law_of_sines_lower_triangle`: `sin γ' / dist A B = sin (2β) / ℓ`.
- `Papers.arxiv_2601_15591.angle_comparisonPoint_upper`: `∠ D B E' = δ = α - β`.
- `Papers.arxiv_2601_15591.existsUnique_comparisonPoint`: unique existence of `D` on `A E'`
  subtending angle `2β + δ` with `BA` at `B`.
- `Papers.arxiv_2601_15591.law_of_sines_comparison_triangle`:
  `sin γ' / dist A B = sin (2β + δ) / dist A D`.
- `Papers.arxiv_2601_15591.dist_comparisonPoint_eq`:
  `dist A D = (sin (2β + δ) / sin (2β)) * ℓ`.
- `Papers.arxiv_2601_15591.internalBisectorLength_lt_dist_comparisonPoint`,
  `Papers.arxiv_2601_15591.dist_comparisonPoint_lt_internalBisectorLength`:
  `ℓ < dist A D` and `dist A D < ℓ'`.

## Source correspondence

- Compiled source `2023_08_21_steiner_lehmus_-grinberg_orhon.tex`
  (`arXiv:2601.15591v1`), Section 3 (`Proving The Steiner-Lehmus Theorem.`), lines 144–253,
  and Figures 1, 2, mini, and 3 (`1st_triangle.pdf`, `2nd_triangle.pdf`,
  `mini_flipped_triangle.pdf`, `3rd_triangle.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_15591

open scoped EuclideanGeometry
open Real

section SideBySideChase

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- The vertex `E'` obtained from the internal angle bisector foot `E` of `∠ A B C` on `AC`
by reflecting the `ℓ'`-lower triangle `△ A E B` across the perpendicular bisector of `AB`
(sending `B ↦ A`, `A ↦ B`, and `E ↦ E'`). -/
noncomputable def reflectedBisectorFoot (A B C : P) : P :=
  EuclideanGeometry.reflection (AffineSubspace.perpBisector A B) (internalBisectorFoot B A C)

/-- Unfolding formula for `reflectedBisectorFoot`. -/
theorem reflectedBisectorFoot_def (A B C : P) :
    reflectedBisectorFoot A B C =
      EuclideanGeometry.reflection (AffineSubspace.perpBisector A B)
        (internalBisectorFoot B A C) := by
  rfl

/-- The comparison point `D` on segment `A E'` obtained by marking angle
`2β + δ` from `BA` at vertex `B` (where `α = ∠ B A C / 2`, `β = ∠ A B C / 2`, and
`δ = α - β`). -/
noncomputable def comparisonPoint (A B C : P) : P :=
  angleDividingPoint B A (reflectedBisectorFoot A B C)
    (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2))
    (∠ B A C / 2 - ∠ A B C / 2)

/-- Unfolding formula for `comparisonPoint`. -/
theorem comparisonPoint_def (A B C : P) :
    comparisonPoint A B C =
      angleDividingPoint B A (reflectedBisectorFoot A B C)
        (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2))
        (∠ B A C / 2 - ∠ A B C / 2) := by
  rfl

private lemma not_collinear_perm_BAC {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, A, C} : Set P) := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {B, A, C} := by
    ext x
    simp [or_left_comm]
  rwa [hset]

private lemma not_collinear_perm_ACB {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, C, B} : Set P) := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {A, C, B} := by
    ext x
    simp [or_comm]
  rwa [hset]

private lemma ne_AB_of_not_collinear {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    A ≠ B := by
  intro h
  apply hABC
  rw [h, Set.insert_idem]
  exact collinear_pair ℝ B C

private lemma angle_eq_of_sameRay_right {p₁ p₂ p₃ p₄ : P}
    (hray : SameRay ℝ (p₃ -ᵥ p₂) (p₄ -ᵥ p₂)) (h₃ : p₃ ≠ p₂) (h₄ : p₄ ≠ p₂) :
    ∠ p₁ p₂ p₃ = ∠ p₁ p₂ p₄ := by
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, heq⟩
  · exact absurd (vsub_eq_zero_iff_eq.mp h0) h₃
  · exact absurd (vsub_eq_zero_iff_eq.mp h0) h₄
  · have h1 := InnerProductGeometry.angle_smul_right_of_pos (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) hr₁
    have h2 := InnerProductGeometry.angle_smul_right_of_pos (p₁ -ᵥ p₂) (p₄ -ᵥ p₂) hr₂
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, ← h1, ← h2, heq]

/-- The sum of the interior angles of `△ A B C` equals `π`. -/
theorem angle_sum_eq_pi {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A C + ∠ A B C + ∠ A C B = π := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C (ne_AB_of_not_collinear hABC).symm
  rw [EuclideanGeometry.angle_comm B C A, EuclideanGeometry.angle_comm C A B] at h
  linarith

/-- Setting `α = ∠ B A C / 2`, `β = ∠ A B C / 2`, `γ = ∠ A C B`, and `γ' = γ + α`, we have
`γ' + α + 2β = π`. -/
theorem gammaPrime_add_alpha_add_two_beta_eq_pi {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    (∠ A C B + ∠ B A C / 2) + ∠ B A C / 2 + 2 * (∠ A B C / 2) = π := by
  have hsum := angle_sum_eq_pi hABC
  linarith

/-- When `∠ A B C < ∠ B A C`, the angle `2β + δ = α + β` satisfies `0 < 2β < 2β + δ < π / 2`
(it cannot be obtuse because `2α + 2β + γ = π` with `γ > 0`). -/
theorem two_beta_add_delta_bounds {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    0 < 2 * (∠ A B C / 2) ∧
      2 * (∠ A B C / 2) < 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) ∧
      2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) < π / 2 := by
  have hB_pos : 0 < ∠ A B C := EuclideanGeometry.angle_pos_of_not_collinear hABC
  have hC_pos : 0 < ∠ A C B :=
    EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_perm_ACB hABC)
  have hsum := angle_sum_eq_pi hABC
  refine ⟨by linarith, by linarith, by linarith⟩

/-- In the `ℓ`-upper triangle `△ A F C` of Figure 1, the angle `∠ A F C` where the internal
angle bisector `AF` meets `BC` is supplementary to `γ' = ∠ A C B + ∠ B A C / 2`. -/
theorem angle_upper_bisector_add_gammaPrime_eq_pi {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ A (internalBisectorFoot A B C) C + (∠ A C B + ∠ B A C / 2) = π := by
  set F := internalBisectorFoot A B C
  have hF_sbtw : Sbtw ℝ B F C := sbtw_internalBisectorFoot hABC
  have hFC : F ≠ C := internalBisectorFoot_ne_right hABC
  have hBC : B ≠ C := hF_sbtw.left_ne_right
  have hsum_upper : ∠ F C A + ∠ C A F + ∠ A F C = π :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hFC.symm
  have hFCA : ∠ F C A = ∠ A C B := by
    rw [EuclideanGeometry.angle_comm F C A]
    exact angle_eq_of_sameRay_right hF_sbtw.symm.wbtw.sameRay_vsub_left hFC hBC
  have hCAF : ∠ C A F = ∠ B A C / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_internalBisectorFoot_right hABC
  linarith

/-- In Figure 1, the adjacent angles `∠ A F B` and `∠ A F C` formed where the internal angle
bisector `AF` meets `BC` are supplementary (`∠ A F B + ∠ A F C = π`). -/
theorem angle_lower_add_upper_bisector_eq_pi {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ A (internalBisectorFoot A B C) B + ∠ A (internalBisectorFoot A B C) C = π := by
  set F := internalBisectorFoot A B C
  have hBFC_pi : ∠ B F C = π := (sbtw_internalBisectorFoot hABC).angle₁₂₃_eq_pi
  have hpi := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A -ᵥ F) hBFC_pi
  rw [EuclideanGeometry.angle_comm A F B, EuclideanGeometry.angle_comm A F C]
  exact hpi

/-- In Figure 1, the angle `∠ A F B` where the internal angle bisector `AF` of `∠ B A C` meets
`BC` equals `γ' = ∠ A C B + ∠ B A C / 2`. -/
theorem angle_lower_bisector_eq_gammaPrime {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ A (internalBisectorFoot A B C) B = ∠ A C B + ∠ B A C / 2 := by
  have h1 := angle_upper_bisector_add_gammaPrime_eq_pi hABC
  have h2 := angle_lower_add_upper_bisector_eq_pi hABC
  linarith

/-- In the `ℓ`-lower triangle `△ A F B` of Figure 1, the Law of Sines yields
`sin γ' / dist A B = sin (2β) / ℓ`. -/
theorem law_of_sines_lower_triangle {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    Real.sin (∠ A C B + ∠ B A C / 2) / dist A B =
      Real.sin (2 * (∠ A B C / 2)) / internalBisectorLength A B C := by
  set F := internalBisectorFoot A B C
  have hFA : F ≠ A := internalBisectorFoot_ne_apex hABC
  have hAB : A ≠ B := ne_AB_of_not_collinear hABC
  have hFB : F ≠ B := internalBisectorFoot_ne_left hABC
  have hCB : C ≠ B := (sbtw_internalBisectorFoot hABC).left_ne_right.symm
  have hlos := EuclideanGeometry.sin_angle_div_dist_eq_sin_angle_div_dist (P := P)
    (p₁ := B) (p₂ := F) (p₃ := A) hFA hAB
  have hBFA : ∠ B F A = ∠ A C B + ∠ B A C / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_lower_bisector_eq_gammaPrime hABC
  have hABF : ∠ A B F = 2 * (∠ A B C / 2) := by
    rw [angle_eq_of_sameRay_right
      (sbtw_internalBisectorFoot hABC).wbtw.sameRay_vsub_left hFB hCB]
    ring
  rw [hBFA, hABF, dist_comm F A] at hlos
  rw [internalBisectorLength_def]
  exact hlos

/-- Reflecting across the perpendicular bisector of `AB` preserves the length of the second
internal bisector: `dist A E' = ℓ'`. -/
theorem dist_reflectedBisectorFoot_eq (A B C : P) :
    dist A (reflectedBisectorFoot A B C) = internalBisectorLength B A C := by
  let σ := EuclideanGeometry.reflection (AffineSubspace.perpBisector A B)
  have hB : σ B = A := EuclideanGeometry.reflection_perpBisector_right B A
  calc
    dist A (reflectedBisectorFoot A B C)
        = dist (σ B) (σ (internalBisectorFoot B A C)) := by rw [hB]; rfl
    _ = dist B (internalBisectorFoot B A C) := σ.isometry.dist_eq B (internalBisectorFoot B A C)
    _ = internalBisectorLength B A C := (internalBisectorLength_def B A C).symm

/-- In Figure 3, the transported angle at `A` satisfies `∠ B A E' = β = ∠ A B C / 2`. -/
theorem angle_base_reflectedBisectorFoot {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A (reflectedBisectorFoot A B C) = ∠ A B C / 2 := by
  let σ := EuclideanGeometry.reflection (AffineSubspace.perpBisector A B)
  have hA : σ A = B := EuclideanGeometry.reflection_perpBisector_left A B
  have hB : σ B = A := EuclideanGeometry.reflection_perpBisector_right B A
  calc
    ∠ B A (reflectedBisectorFoot A B C)
        = ∠ (σ A) (σ B) (σ (internalBisectorFoot B A C)) := by rw [hA, hB]; rfl
    _ = ∠ A B (internalBisectorFoot B A C) :=
          σ.toAffineIsometry.angle_map A B (internalBisectorFoot B A C)
    _ = ∠ A B C / 2 := angle_internalBisectorFoot_left (not_collinear_perm_BAC hABC)

/-- In Figure 3, the transported angle at `B` satisfies `∠ A B E' = 2α = 2 * (∠ B A C / 2)`. -/
theorem angle_other_reflectedBisectorFoot {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ A B (reflectedBisectorFoot A B C) = 2 * (∠ B A C / 2) := by
  let σ := EuclideanGeometry.reflection (AffineSubspace.perpBisector A B)
  have hA : σ A = B := EuclideanGeometry.reflection_perpBisector_left A B
  have hB : σ B = A := EuclideanGeometry.reflection_perpBisector_right B A
  have hBAC : ¬Collinear ℝ ({B, A, C} : Set P) := not_collinear_perm_BAC hABC
  have hE : Sbtw ℝ A (internalBisectorFoot B A C) C := sbtw_internalBisectorFoot hBAC
  have hEA : internalBisectorFoot B A C ≠ A := internalBisectorFoot_ne_left hBAC
  have hCA : C ≠ A := hE.left_ne_right.symm
  have hBAE : ∠ B A (internalBisectorFoot B A C) = ∠ B A C :=
    angle_eq_of_sameRay_right hE.wbtw.sameRay_vsub_left hEA hCA
  calc
    ∠ A B (reflectedBisectorFoot A B C)
        = ∠ (σ B) (σ A) (σ (internalBisectorFoot B A C)) := by rw [hA, hB]; rfl
    _ = ∠ B A (internalBisectorFoot B A C) :=
          σ.toAffineIsometry.angle_map B A (internalBisectorFoot B A C)
    _ = ∠ B A C := hBAE
    _ = 2 * (∠ B A C / 2) := by ring

/-- The reflected triangle vertices `B, A, E'` are non-collinear. -/
theorem not_collinear_reflectedBisectorFoot {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, A, reflectedBisectorFoot A B C} : Set P) := by
  have hBAC : ¬Collinear ℝ ({B, A, C} : Set P) := not_collinear_perm_BAC hABC
  have hang_eq := angle_other_reflectedBisectorFoot hABC
  have hpos : 0 < ∠ B A C := EuclideanGeometry.angle_pos_of_not_collinear hBAC
  have hlt : ∠ B A C < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hBAC
  have hAB_ne : A ≠ B := ne_AB_of_not_collinear hABC
  have hE'_ne_B : reflectedBisectorFoot A B C ≠ B := by
    intro h
    let σ := EuclideanGeometry.reflection (AffineSubspace.perpBisector A B)
    have hE_eq_A : internalBisectorFoot B A C = A :=
      σ.injective (h.trans (EuclideanGeometry.reflection_perpBisector_left A B).symm)
    exact (sbtw_internalBisectorFoot hBAC).ne_left hE_eq_A
  intro hcol
  have hcol' : Collinear ℝ ({A, B, reflectedBisectorFoot A B C} : Set P) := by
    have hset : ({B, A, reflectedBisectorFoot A B C} : Set P) =
        {A, B, reflectedBisectorFoot A B C} := by
      ext x
      simp [or_left_comm]
    rwa [← hset]
  rcases EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp hcol' with
    hAB | hBE' | h0 | hpi
  · exact hAB_ne hAB
  · exact hE'_ne_B hBE'
  · linarith
  · linarith

/-- When `∠ A B C < ∠ B A C`, the comparison point `D` lies strictly between `A` and `E'`. -/
theorem sbtw_comparisonPoint {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    Sbtw ℝ A (comparisonPoint A B C) (reflectedBisectorFoot A B C) := by
  have hBAE' := not_collinear_reflectedBisectorFoot hABC
  have hdiff_pos : 0 < ∠ B A C / 2 - ∠ A B C / 2 := by linarith
  have h2b_pos : 0 < 2 * (∠ A B C / 2) := by
    have := EuclideanGeometry.angle_pos_of_not_collinear hABC
    linarith
  have hsum :
      (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) + (∠ B A C / 2 - ∠ A B C / 2) =
        ∠ A B (reflectedBisectorFoot A B C) := by
    rw [angle_other_reflectedBisectorFoot hABC]
    ring
  exact sbtw_angleDividingPoint hBAE' (by linarith) hdiff_pos hsum

/-- In Figure 3, the marked angle `∠ A B D` equals `2β + δ`. -/
theorem angle_base_comparisonPoint {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    ∠ A B (comparisonPoint A B C) =
      2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) := by
  have hBAE' := not_collinear_reflectedBisectorFoot hABC
  have hdiff_pos : 0 < ∠ B A C / 2 - ∠ A B C / 2 := by linarith
  have h2b_pos : 0 < 2 * (∠ A B C / 2) := by
    have := EuclideanGeometry.angle_pos_of_not_collinear hABC
    linarith
  have hsum :
      (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) + (∠ B A C / 2 - ∠ A B C / 2) =
        ∠ A B (reflectedBisectorFoot A B C) := by
    rw [angle_other_reflectedBisectorFoot hABC]
    ring
  rw [comparisonPoint_def]
  exact angle_angleDividingPoint_left hBAE' (by linarith) hdiff_pos hsum

/-- In Figure 3, the remaining upper angle `∠ D B E'` equals `δ = α - β`. -/
theorem angle_comparisonPoint_upper {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    ∠ (comparisonPoint A B C) B (reflectedBisectorFoot A B C) =
      ∠ B A C / 2 - ∠ A B C / 2 := by
  have hBAE' := not_collinear_reflectedBisectorFoot hABC
  have hdiff_pos : 0 < ∠ B A C / 2 - ∠ A B C / 2 := by linarith
  have h2b_pos : 0 < 2 * (∠ A B C / 2) := by
    have := EuclideanGeometry.angle_pos_of_not_collinear hABC
    linarith
  have hθ₁ : 0 < 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) := by linarith
  have hsum :
      (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) + (∠ B A C / 2 - ∠ A B C / 2) =
        ∠ A B (reflectedBisectorFoot A B C) := by
    rw [angle_other_reflectedBisectorFoot hABC]
    ring
  rw [comparisonPoint_def]
  exact angle_angleDividingPoint_right hBAE' hθ₁ hdiff_pos hsum

/-- For non-collinear `A, B, C` with `∠ A B C < ∠ B A C`, there exists a unique point `D`
strictly between `A` and `E'` such that `∠ A B D = 2β + δ`. -/
theorem existsUnique_comparisonPoint {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    ∃! D : P, Sbtw ℝ A D (reflectedBisectorFoot A B C) ∧
      ∠ A B D = 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) := by
  have hBAE' := not_collinear_reflectedBisectorFoot hABC
  have hdiff_pos : 0 < ∠ B A C / 2 - ∠ A B C / 2 := by linarith
  have h2b_pos : 0 < 2 * (∠ A B C / 2) := by
    have := EuclideanGeometry.angle_pos_of_not_collinear hABC
    linarith
  have hθ₁ : 0 < 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) := by linarith
  have hsum :
      (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) + (∠ B A C / 2 - ∠ A B C / 2) =
        ∠ A B (reflectedBisectorFoot A B C) := by
    rw [angle_other_reflectedBisectorFoot hABC]
    ring
  exact existsUnique_angleDividingPoint hBAE' hθ₁ hdiff_pos hsum

/-- In Figure 3, the angle `∠ x = ∠ A D B` is supplementary to `β + (2β + δ) = α + 2β`,
hence equals `γ' = ∠ A C B + ∠ B A C / 2`. -/
theorem angle_comparisonPoint_eq_gammaPrime {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hlt : ∠ A B C < ∠ B A C) :
    ∠ A (comparisonPoint A B C) B = ∠ A C B + ∠ B A C / 2 := by
  set D := comparisonPoint A B C
  set E' := reflectedBisectorFoot A B C
  have hD_sbtw : Sbtw ℝ A D E' := sbtw_comparisonPoint hABC hlt
  have hDA : D ≠ A := hD_sbtw.ne_left
  have hE'A : E' ≠ A := hD_sbtw.left_ne_right.symm
  have hsum_ADB : ∠ B A D + ∠ A D B + ∠ D B A = π :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi D (ne_AB_of_not_collinear hABC)
  have hBAD : ∠ B A D = ∠ A B C / 2 := by
    rw [angle_eq_of_sameRay_right hD_sbtw.wbtw.sameRay_vsub_left hDA hE'A]
    exact angle_base_reflectedBisectorFoot hABC
  have hDBA : ∠ D B A = 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_base_comparisonPoint hABC hlt
  have hsum_ABC := angle_sum_eq_pi hABC
  linarith

/-- In Figure 3, applying the Law of Sines to `△ A D B` yields
`sin γ' / dist A B = sin (2β + δ) / dist A D`. -/
theorem law_of_sines_comparison_triangle {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hlt : ∠ A B C < ∠ B A C) :
    Real.sin (∠ A C B + ∠ B A C / 2) / dist A B =
      Real.sin (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) /
        dist A (comparisonPoint A B C) := by
  set D := comparisonPoint A B C
  have hD_sbtw : Sbtw ℝ A D (reflectedBisectorFoot A B C) := sbtw_comparisonPoint hABC hlt
  have hDA : D ≠ A := hD_sbtw.ne_left
  have hAB : A ≠ B := ne_AB_of_not_collinear hABC
  have hlos := EuclideanGeometry.sin_angle_div_dist_eq_sin_angle_div_dist (P := P)
    (p₁ := B) (p₂ := D) (p₃ := A) hDA hAB
  have hBDA : ∠ B D A = ∠ A C B + ∠ B A C / 2 := by
    rw [EuclideanGeometry.angle_comm]
    exact angle_comparisonPoint_eq_gammaPrime hABC hlt
  have hABD : ∠ A B D = 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) :=
    angle_base_comparisonPoint hABC hlt
  rw [hBDA, hABD, dist_comm D A] at hlos
  exact hlos

/-- Equation (1) of Grinberg and Orhon:
`dist A D = (sin (2β + δ) / sin (2β)) * ℓ`. -/
theorem dist_comparisonPoint_eq {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hlt : ∠ A B C < ∠ B A C) :
    dist A (comparisonPoint A B C) =
      (Real.sin (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) /
        Real.sin (2 * (∠ A B C / 2))) * internalBisectorLength A B C := by
  have h1 := law_of_sines_lower_triangle hABC
  have h2 := law_of_sines_comparison_triangle hABC hlt
  have hcomb :
      Real.sin (2 * (∠ A B C / 2)) / internalBisectorLength A B C =
        Real.sin (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) /
          dist A (comparisonPoint A B C) :=
    h1.symm.trans h2
  have ha1 : 2 * (∠ A B C / 2) = ∠ A B C := by ring
  have ha2 :
      2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) =
        (2 * ∠ A B C + (∠ B A C - ∠ A B C)) / 2 := by ring
  have hB_pos : 0 < ∠ A B C := EuclideanGeometry.angle_pos_of_not_collinear hABC
  have hB_lt : ∠ A B C < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hABC
  have hsin2b : Real.sin (2 * (∠ A B C / 2)) ≠ 0 := by
    rw [ha1]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hB_pos hB_lt)
  have hAD_ne : dist A (comparisonPoint A B C) ≠ 0 :=
    ne_of_gt (dist_pos.mpr (sbtw_comparisonPoint hABC hlt).left_ne)
  have hℓ_ne : internalBisectorLength A B C ≠ 0 :=
    ne_of_gt (internalBisectorLength_pos hABC)
  field_simp [hsin2b, hAD_ne, hℓ_ne] at hcomb
  rw [div_mul_eq_mul_div, eq_div_iff hsin2b, ha2, ha1]
  linarith

/-- Since `0 < 2β < 2β + δ < π / 2` and `sin` is strictly increasing on `[0, π / 2]`,
Equation (1) yields `ℓ < dist A D`. -/
theorem internalBisectorLength_lt_dist_comparisonPoint {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hlt : ∠ A B C < ∠ B A C) :
    internalBisectorLength A B C < dist A (comparisonPoint A B C) := by
  obtain ⟨h0, hlt1, hlt2⟩ := two_beta_add_delta_bounds hABC hlt
  have hmem1 : 2 * (∠ A B C / 2) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith, by linarith⟩
  have hmem2 : 2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith, le_of_lt hlt2⟩
  have hsin_lt :
      Real.sin (2 * (∠ A B C / 2)) <
        Real.sin (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) :=
    Real.strictMonoOn_sin hmem1 hmem2 hlt1
  have hsin_pos : 0 < Real.sin (2 * (∠ A B C / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hratio :
      1 < Real.sin (2 * (∠ A B C / 2) + (∠ B A C / 2 - ∠ A B C / 2)) /
        Real.sin (2 * (∠ A B C / 2)) :=
    (one_lt_div hsin_pos).mpr hsin_lt
  rw [dist_comparisonPoint_eq hABC hlt]
  exact lt_mul_of_one_lt_left (internalBisectorLength_pos hABC) hratio

/-- Because `D` lies strictly between `A` and `E'` (`Sbtw ℝ A D E'`) and `dist A E' = ℓ'`,
we have `dist A D < ℓ'`. -/
theorem dist_comparisonPoint_lt_internalBisectorLength {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hlt : ∠ A B C < ∠ B A C) :
    dist A (comparisonPoint A B C) < internalBisectorLength B A C := by
  have hD := sbtw_comparisonPoint hABC hlt
  have hadd :
      dist A (comparisonPoint A B C) +
        dist (comparisonPoint A B C) (reflectedBisectorFoot A B C) =
      dist A (reflectedBisectorFoot A B C) :=
    Wbtw.dist_add_dist hD.wbtw
  have hpos : 0 < dist (comparisonPoint A B C) (reflectedBisectorFoot A B C) :=
    dist_pos.mpr hD.ne_right
  rw [dist_reflectedBisectorFoot_eq] at hadd
  linarith

end SideBySideChase

end Papers.arxiv_2601_15591
